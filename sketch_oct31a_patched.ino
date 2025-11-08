// Whysl (M5StickC Plus2) — stable UI, fixed M1/M2, no flicker, queued cmds, state machine

#include <M5StickCPlus2.h>
#include <BLEDevice.h>
#include <BLEServer.h>
#include <BLEUtils.h>
#include <BLE2902.h>
#include <Preferences.h>
#include <string.h>
#include <math.h>
extern "C" {
#include "esp_heap_caps.h"
}

// ---------- Audio / ADPCM ----------
struct AdpcmState {
  int predictor;
  int index;
};
uint8_t adpcm_encode_nibble(int16_t s, AdpcmState& st);
void adpcm_encode_frame(const int16_t* in, uint8_t* out, AdpcmState& st);

static const int SR = 16000, CHUNK = 256, FRAME_BYTES = CHUNK / 2, DUR5_S = 5;
static const int RING_SEC = 30, NSAMP_RING = SR * RING_SEC, NSAMP5 = SR * DUR5_S;

// ---------- Modes and op-state ----------
enum RecMode : uint8_t { MODE_LAST5_ON_PRESS = 1,
                         MODE_NEXT5_AFTER_PRESS = 2,
                         MODE_HOLD_TO_RECORD = 3,
                         MODE_CONTINUOUS = 4 };
enum class Op : uint8_t { IDLE = 0,
                          SENDING_LAST5 = 1,
                          CAPTURING_NEXT5 = 2,
                          SENDING_NEXT5 = 3,
                          STREAMING = 4 };
volatile RecMode gMode = MODE_LAST5_ON_PRESS;
volatile Op op = Op::IDLE;
volatile bool gConnected = false, gRecActive = false;

// ---------- Buffers ----------
int16_t *ringBuf = nullptr, *sendBuf = nullptr, *nextBuf = nullptr;
volatile int widx = 0;
volatile bool ringFull = false;
int16_t cap16[CHUNK];
uint8_t adpcmFrame[FRAME_BYTES];

// ---------- BLE ----------
#define SERVICE_UUID "6e400001-b5a3-f393-e0a9-e50e24dcca9e"
#define CHARACTERISTIC_UUID_RX "6e400002-b5a3-f393-e0a9-e50e24dcca9e"
#define CHARACTERISTIC_UUID_TX "6e400003-b5a3-f393-e0a9-e50e24dcca9e"
BLEServer* gServer = nullptr;
BLECharacteristic *gTx = nullptr, *gRx = nullptr;

// ---------- Timing ----------
uint64_t lastSendUs = 0, lastCaptureUs = 0, bootUs = 0;
const uint32_t FRAME_PERIOD_US = (uint32_t)((1000000ULL * CHUNK) / SR);
static uint16_t pktSeq = 0;
static int stream_ridx = 0;
AdpcmState stStream{ 0, 0 };
uint32_t packetsSent = 0, streamingUnderruns = 0;
uint32_t lastActivityMs = 0;

// ---------- Next5 (forward capture) ----------
bool next5_capturing = false;
size_t next5_samples = 0;

// ---------- Preferences ----------
Preferences prefs;

// ---------- Simple conditioning ----------
static int32_t hp_x1 = 0, hp_y1 = 0, lp_y1 = 0;
static const int32_t HP_A_Q15 = 31278, LP_ONE_MINUS_B_Q15 = 30250;

// ---------- Battery ----------
float batEMA = -1.f;
int batShown = 0;
bool chgShown = false;
uint32_t lastBatReadMs = 0;
const uint32_t BAT_READ_MS = 7000;

inline int batPctRaw() {
  int lvl = M5.Power.getBatteryLevel();
  if (lvl > 0 && lvl <= 100) return lvl;
  float mv = M5.Power.getBatteryVoltage();
  if (mv <= 0) return 0;
  float v = mv > 1000 ? mv / 1000.f : mv;
  const float V0 = 3.50f, V1 = 4.20f;
  int pct = (int)lroundf((v - V0) * 100.f / (V1 - V0));
  if (pct < 0) pct = 0;
  if (pct > 100) pct = 100;
  return pct;
}
inline bool isCharging() {
  return M5.Power.isCharging();
}

void batTick() {
  uint32_t now = millis();
  if (now - lastBatReadMs < BAT_READ_MS) return;
  lastBatReadMs = now;
  int p = batPctRaw();
  if (batEMA < 0) batEMA = p;
  batEMA = 0.85f * batEMA + 0.15f * p;
  batShown = (int)(batEMA + 0.5f);
  chgShown = isCharging();
}


// ---------- UI (no flicker, white header + black body, battery shown) ----------
SemaphoreHandle_t lcdM;
uint8_t currentBright = 0;
bool lcdSleeping = false;
const uint32_t SLEEP_AFTER_MS = 120000;

static const uint16_t COL_BG = 0x0000;    // black main area
static const uint16_t COL_TXT = 0xFFFF;   // white text
static const uint16_t COL_BAR = 0xFFFF;   // white top bar
static const uint16_t COL_BLUE = 0x001F;  // Whysl blue
static const uint16_t COL_DIM = 0x8410;   // dark gray lines
static const uint16_t COL_GRN = 0x07E0, COL_RED = 0xF800, COL_BLU = 0x001F, COL_YEL = 0xFFE0;

inline void setBrightness(uint8_t b) {
  if (b != currentBright) {
    currentBright = b;
    M5.Lcd.setBrightness(b);
  }
}

static uint8_t s_lastCircle = 255;
static bool s_conn = false;  // last connection state
static uint8_t s_mode = 0;   // last mode shown

enum CircleColor : uint8_t { C_ON = 0,
                             C_CONNECTED = 1,
                             C_RECORDING = 2 };
static inline uint8_t circleId() {
  if (op != Op::IDLE) return C_RECORDING;
  if (gConnected) return C_CONNECTED;
  return C_ON;
}
static inline uint16_t circleClr(uint8_t id) {
  return id == C_RECORDING ? COL_RED : id == C_CONNECTED ? COL_GRN
                                                         : COL_BLU;
}

void ui_header_once() {
  xSemaphoreTake(lcdM, portMAX_DELAY);
  // top bar white
  M5.Lcd.fillRect(0, 0, M5.Lcd.width(), 24, COL_BAR);
  // title “Whysl” in blue
  M5.Lcd.setTextColor(COL_BLUE, COL_BAR);
  M5.Lcd.setTextSize(2);
  M5.Lcd.setCursor(4, 4);
  M5.Lcd.print("Whysl");
  // separator
  M5.Lcd.drawLine(0, 24, M5.Lcd.width(), 24, COL_DIM);
  // rest of screen black
  M5.Lcd.fillRect(0, 25, M5.Lcd.width(), M5.Lcd.height() - 25, COL_BG);
  xSemaphoreGive(lcdM);
}

// bottom widgets, include battery
void ui_bottom_status_patch() {
  bool connNow = gConnected;
  if (connNow == s_conn && s_mode == (uint8_t)gMode && s_lastCircle == circleId()) return;

  const int y = M5.Lcd.height() - 18;
  xSemaphoreTake(lcdM, portMAX_DELAY);
  M5.Lcd.fillRect(0, y, M5.Lcd.width(), 18, COL_BG);
  M5.Lcd.setTextColor(COL_TXT, COL_BG);
  M5.Lcd.setTextSize(1);
  M5.Lcd.setCursor(4, y + 4);
  if (connNow) {
    M5.Lcd.printf("Conn M%d  %d%%%s", (int)gMode, batShown, chgShown ? "*" : " ");
  } else {
    M5.Lcd.printf("Disc  %d%%%s", batShown, chgShown ? "*" : " ");
  }
  // right: status circle
  int r = 10, cx = M5.Lcd.width() - r - 6, cy = y + 9;
  uint8_t id = circleId();
  M5.Lcd.fillCircle(cx, cy, r, COL_BG);
  M5.Lcd.fillCircle(cx, cy, r, circleClr(id));
  M5.Lcd.drawCircle(cx, cy, r, COL_TXT);
  xSemaphoreGive(lcdM);

  s_conn = connNow;
  s_mode = (uint8_t)gMode;
  s_lastCircle = id;
}

// center text area (black bg, white text)
static String lastL1, lastL2;
void ui_center_lines(const String& l1, const String& l2) {
  if (l1 == lastL1 && l2 == lastL2) return;
  xSemaphoreTake(lcdM, portMAX_DELAY);
  const int top = 26, bottom = M5.Lcd.height() - 20;
  M5.Lcd.fillRect(0, top, M5.Lcd.width(), bottom - top, COL_BG);
  M5.Lcd.setTextColor(COL_TXT, COL_BG);
  M5.Lcd.setTextSize(2);
  M5.Lcd.setCursor(4, 34);
  M5.Lcd.print(l1);
  M5.Lcd.setCursor(4, 58);
  M5.Lcd.print(l2);
  xSemaphoreGive(lcdM);
  lastL1 = l1;
  lastL2 = l2;
}

int lastPct = -1;
void ui_progress_patch(int pct, const char* label) {
  if (pct == lastPct) {
    ui_bottom_status_patch();
    return;
  }
  const int x0 = 6, y0 = 86, H = 14, W = M5.Lcd.width() - 12;
  int filled = (W * pct) / 100;
  xSemaphoreTake(lcdM, portMAX_DELAY);
  M5.Lcd.fillRect(0, 70, M5.Lcd.width(), 60, COL_BG);
  M5.Lcd.setTextColor(COL_TXT, COL_BG);
  M5.Lcd.setTextSize(2);
  M5.Lcd.setCursor(4, 70);
  M5.Lcd.printf("%s %3d%%", label, pct);
  M5.Lcd.drawRect(x0, y0, W, H, COL_DIM);
  if (filled > 2) M5.Lcd.fillRect(x0 + 1, y0 + 1, filled - 2, H - 2, COL_GRN);
  xSemaphoreGive(lcdM);
  lastPct = pct;
  ui_bottom_status_patch();
}

void toast(const char* msg, uint16_t color = COL_BLUE) {
  const int y = M5.Lcd.height() - 18;
  xSemaphoreTake(lcdM, portMAX_DELAY);
  M5.Lcd.fillRect(4, y + 2, M5.Lcd.width() - 40, 14, COL_BG);
  M5.Lcd.setTextColor(color, COL_BG);
  M5.Lcd.setTextSize(1);
  M5.Lcd.setCursor(4, y + 4);
  M5.Lcd.print(msg);
  xSemaphoreGive(lcdM);
}

void ui_recDot() {
  static bool last = false;
  bool now = (op != Op::IDLE);
  if (now == last) {
    ui_bottom_status_patch();
    return;
  }
  int r = 3, x = 68, y = M5.Lcd.height() - 9;
  xSemaphoreTake(lcdM, portMAX_DELAY);
  if (now) {
    M5.Lcd.fillCircle(x, y, r, COL_RED);
  } else {
    M5.Lcd.fillRect(x - 4, y - 4, 10, 10, COL_BG);
  }
  xSemaphoreGive(lcdM);
  last = now;
  ui_bottom_status_patch();
}

// ---------- BLE helpers ----------
void bleSendText(const String& s) {
  if (!gConnected) return;
  gTx->setValue((uint8_t*)s.c_str(), s.length());
  gTx->notify();
  delay(1);
}
static inline String upperTrim(const String& in) {
  String s = in;
  s.trim();
  for (size_t i = 0; i < s.length(); ++i) s.setCharAt(i, toupper((int)s[i]));
  return s;
}

// ---------- Command queue ----------
struct Cmd {
  char text[48];
};
QueueHandle_t cmdQ;

// ---------- ADPCM ----------
static const int stepTable[89] = { 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 28, 31, 34, 37, 41, 45, 50, 55, 60, 66, 73, 80, 88, 97, 107, 118, 130, 143, 157, 173, 190, 209, 230, 253, 279, 307, 337, 371, 408, 449, 494, 544, 598, 658, 724, 796, 876, 963, 1060, 1166, 1282, 1411, 1552, 1707, 1878, 2066, 2272, 2499, 2749, 3024, 3327, 3660, 4026, 4428, 4871, 5358, 5894, 6484, 7132, 7845, 8630, 9493, 10442, 11487, 12635, 13899, 15289, 16818, 18500, 20350, 22385, 24623, 27086, 29794, 32767 };
static const int indexTable[16] = { -1, -1, -1, -1, 2, 4, 6, 8, -1, -1, -1, -1, 2, 4, 6, 8 };
uint8_t adpcm_encode_nibble(int16_t sample, AdpcmState& st) {
  int step = stepTable[st.index], diff = sample - st.predictor;
  uint8_t code = 0;
  if (diff < 0) {
    code |= 8;
    diff = -diff;
  }
  int t = step;
  if (diff >= t) {
    code |= 4;
    diff -= t;
  }
  t >>= 1;
  if (diff >= t) {
    code |= 2;
    diff -= t;
  }
  t >>= 1;
  if (diff >= t) { code |= 1; }
  int delta = 0;
  if (code & 4) delta += step;
  if (code & 2) delta += step >> 1;
  if (code & 1) delta += step >> 2;
  delta += step >> 3;
  if (code & 8) st.predictor -= delta;
  else st.predictor += delta;
  if (st.predictor > 32767) st.predictor = 32767;
  if (st.predictor < -32768) st.predictor = -32768;
  st.index += indexTable[code & 0xF];
  if (st.index < 0) st.index = 0;
  if (st.index > 88) st.index = 88;
  return code & 0xF;
}
void adpcm_encode_frame(const int16_t* in, uint8_t* out, AdpcmState& st) {
  for (int i = 0; i < FRAME_BYTES; i++) {
    uint8_t lo = adpcm_encode_nibble(in[2 * i + 0], st);
    uint8_t hi = adpcm_encode_nibble(in[2 * i + 1], st);
    out[i] = (uint8_t)((hi << 4) | lo);
  }
}

// ---------- Streaming one frame ----------
bool streamOne() {
  int avail = (widx - stream_ridx + NSAMP_RING) % NSAMP_RING;
  if (avail < CHUNK) {
    streamingUnderruns++;
    return false;
  }
  int16_t tmp[CHUNK];
  noInterrupts();
  for (int i = 0; i < CHUNK; i++) tmp[i] = ringBuf[(stream_ridx + i) % NSAMP_RING];
  stream_ridx = (stream_ridx + CHUNK) % NSAMP_RING;
  interrupts();
  adpcm_encode_frame(tmp, adpcmFrame, stStream);
  static uint8_t pkt[2 + FRAME_BYTES];
  pkt[0] = (uint8_t)(pktSeq & 0xFF);
  pkt[1] = (uint8_t)(pktSeq >> 8);
  memcpy(pkt + 2, adpcmFrame, FRAME_BYTES);
  if (gConnected) {
    gTx->setValue(pkt, 2 + FRAME_BYTES);
    gTx->notify();
    packetsSent++;
  }
  pktSeq++;
  return true;
}

// ---------- Send job ----------
struct SendJob {
  const int16_t* buf;
  uint32_t frames, i;
  AdpcmState st;
  bool active;
} sendJob{ nullptr, 0, 0, { 0, 0 }, false };
void startSend(const int16_t* b, uint32_t frames, const char* note) {
  sendJob = { b, frames, 0, { 0, 0 }, true };
  pktSeq = 0;
  packetsSent = 0;
  if (!gConnected) { sendJob.active = false; op = Op::IDLE; return; }
  if (gConnected) {
    bleSendText(note);
    bleSendText("HDR:SR=16000,DEPTH=ADPCM,STREAM=0,CHUNK=256,FRAME=128,PRED=0,INDEX=0,B=" + String(frames * FRAME_BYTES) + ",P=" + String(frames) + ",PAYLOAD=128");
  }
  ui_progress_patch(0, "Send");
}
void sendTick() {
  if (!sendJob.active) return;
  adpcm_encode_frame(&sendJob.buf[sendJob.i * CHUNK], adpcmFrame, sendJob.st);
  static uint8_t pkt[2 + FRAME_BYTES];
  pkt[0] = (uint8_t)(pktSeq & 0xFF);
  pkt[1] = (uint8_t)(pktSeq >> 8);
  memcpy(pkt + 2, adpcmFrame, FRAME_BYTES);
  if (gConnected) {
    gTx->setValue(pkt, 2 + FRAME_BYTES);
    gTx->notify();
    packetsSent++;
  }
  pktSeq++;
  sendJob.i++;
  if ((sendJob.i & 0x07) == 0) ui_progress_patch((int)((100UL * sendJob.i) / sendJob.frames), "Send");
  if (sendJob.i >= sendJob.frames) {
    sendJob.active = false;
    if (gConnected) bleSendText("END");
    op = Op::IDLE;
    gRecActive = false;
    ui_center_lines("Done", "");
    toast("Send complete", COL_GRN);
    ui_bottom_status_patch();
  }
}

// ---------- Universal stop ----------
void stopAll(const char* reason) {
  gRecActive = false;
  sendJob.active = false;
  // do NOT cancel CAPTURING_NEXT5 on button release; only STOP from BLE
  if (op == Op::STREAMING || op == Op::SENDING_LAST5 || op == Op::SENDING_NEXT5) op = Op::IDLE;
  pktSeq = 0;
  if (gConnected) {
    bleSendText(String("STOPPED: ") + reason);
    bleSendText("END");
  }
  ui_center_lines("Stopped", "");
  ui_bottom_status_patch();
}

// ---------- Capture tick (also handles Next5 forward capture) ----------
void captureTick() {
  uint64_t now = micros();
  if (now - lastCaptureUs < FRAME_PERIOD_US) return;
  lastCaptureUs = now;
  bool ok = M5.Mic.record(cap16, CHUNK, SR, false);
  if (!ok) {
    for (int i = 0; i < CHUNK; i++) cap16[i] = 0;
  }
  for (int i = 0; i < CHUNK; i++) {
    int32_t x = cap16[i];
    int32_t hp_incr = x - hp_x1 + hp_y1;
    int32_t yhp = (int32_t)(((int64_t)HP_A_Q15 * hp_incr) >> 15);
    hp_x1 = x;
    hp_y1 = yhp;
    int32_t err = yhp - lp_y1;
    lp_y1 += (int32_t)(((int64_t)LP_ONE_MINUS_B_Q15 * err) >> 15);
    int32_t h = lp_y1 >> 1;
    if (h > 32767) h = 32767;
    if (h < -32768) h = -32768;
    ringBuf[widx] = (int16_t)h;
    if (++widx >= NSAMP_RING) {
      widx = 0;
      ringFull = true;
    }
    if (next5_capturing && next5_samples < NSAMP5) {
      nextBuf[next5_samples++] = (int16_t)h;
      if (next5_samples >= NSAMP5) {
        next5_capturing = false;
        op = Op::SENDING_NEXT5;
        gRecActive = true;
        bleSendText("NOTE NEXT5 SEND");
        startSend(nextBuf, NSAMP5 / CHUNK, "HDR:BEGIN NEXT5");
      }
    }
  }
}

// ---------- BLE status/help ----------
void bleStatus() {
  String s = "STATUS mode=" + String((int)gMode) + " op=" + String((int)op) + " rec=" + String(gRecActive ? 1 : 0)
             + " batt=" + String(batShown) + " chg=" + String(chgShown ? 1 : 0)
             + " sent=" + String(packetsSent) + " underrun=" + String(streamingUnderruns);
  bleSendText(s);
}
void bleHelp() {
  bleSendText("CMDS: GET_STATUS, GET_MODE, SET_MODE n[1..4], SEND5, TRIGGER, HOLD_START, HOLD_STOP, START, STOP, PING, HELP");
}

// ---------- Commands ----------

void applyCommand(const char* cstr) {
  String cmd = cstr;
  lastActivityMs = millis();
  if (lcdSleeping) {
    M5.Lcd.wakeup();
    setBrightness(46);
    lcdSleeping = false;
  }

  if (cmd == "HELP") {
    bleHelp();
    return;
  }
  if (cmd.startsWith("SET_MODE")) {
    if (op != Op::IDLE) stopAll("mode change");
    int sp = cmd.indexOf(' ');
    if (sp > 0) {
      int m = cmd.substring(sp + 1).toInt();
      if (m >= 1 && m <= 4) {
        gMode = (RecMode)m;
        prefs.putUChar("mode", (uint8_t)gMode);
        packetsSent = streamingUnderruns = 0;
        bleSendText("MODE " + String((int)gMode) + " OK");
        bleStatus();
        ui_center_lines("Mode M" + String((int)gMode), "Press A");
        ui_bottom_status_patch();
      } else bleSendText("ERR BAD_ARG");
    } else bleSendText("ERR BAD_ARG");
    return;
  }
  if (cmd == "GET_MODE") {
    bleSendText("MODE " + String((int)gMode));
    return;
  }
  if (cmd == "GET_STATUS") {
    batTick();
    bleStatus();
    return;
  }
  if (cmd == "PING") {
    bleSendText("PONG");
    return;
  }

  if (cmd == "STOP" || cmd == "HOLD_STOP") {
    // STOP cancels any op including CAPTURING_NEXT5
    next5_capturing = false;
    next5_samples = 0;
    op = Op::IDLE;
    stopAll("client");
    bleSendText("OK");
    return;
  }

  auto busy = [&]() {
    if (op != Op::IDLE) {
      bleSendText("ERR BUSY");
      toast("Busy", COL_YEL);
      return true;
    }
    return false;
  };

  if (cmd == "SEND5") {
    if (!gConnected) {
      bleSendText("ERR NOT_CONNECTED");
      toast("Not connected", COL_YEL);
      return;
    }
    if (busy()) return;
    // require at least 5 s since boot or last reset and enough buffered samples
    if ((micros() - bootUs) < (uint64_t)DUR5_S * 1000000ULL || (!ringFull && widx < NSAMP5)) {
      toast("Priming 5s...", COL_YEL);
      bleSendText("ERR NOT_READY");
      return;
    }
    // snapshot last 5s
    int start = (widx - NSAMP5 + NSAMP_RING) % NSAMP_RING;
    int first = min(NSAMP5, NSAMP_RING - start);
    memcpy(sendBuf, &ringBuf[start], first * sizeof(int16_t));
    memcpy(sendBuf + first, ringBuf, (NSAMP5 - first) * sizeof(int16_t));
    op = Op::SENDING_LAST5;
    gRecActive = true;
    bleSendText("NOTE LAST5 SEND");
    startSend(sendBuf, NSAMP5 / CHUNK, "HDR:BEGIN LAST5");
    ui_center_lines("Sending last 5s", "");
    ui_bottom_status_patch();
    return;
  }

  if (cmd == "TRIGGER") {
    if (!gConnected) {
      bleSendText("ERR NOT_CONNECTED");
      toast("Not connected", COL_YEL);
      return;
    }

    if (busy()) return;
    if (gMode != MODE_NEXT5_AFTER_PRESS) {
      bleSendText("ERR BAD_STATE");
      toast("Set M2 first", COL_YEL);
      return;
    }
    next5_capturing = true;
    next5_samples = 0;
    op = Op::CAPTURING_NEXT5;
    gRecActive = true;
    bleSendText("NOTE NEXT5 BEGIN");
    ui_center_lines("Capturing 5s", "");
    toast("Capturing next 5s", COL_BLUE);
    ui_bottom_status_patch();
    return;
  }

  if (cmd == "HOLD_START") {
    if (!gConnected) {
      bleSendText("ERR NOT_CONNECTED");
      toast("Not connected", COL_YEL);
      return;
    }

    if (busy()) return;
    if (gMode != MODE_HOLD_TO_RECORD) {
      bleSendText("ERR BAD_STATE");
      toast("Set M3 first", COL_YEL);
      return;
    }
    stStream = { 0, 0 };
    pktSeq = 0;
    stream_ridx = widx;
    op = Op::STREAMING;
    gRecActive = true;
    bleSendText("NOTE HOLD BEGIN");
    bleSendText("STREAM BEGIN");
    bleSendText("HDR:SR=16000,DEPTH=ADPCM,STREAM=1,CHUNK=256,FRAME=128,PRED=0,INDEX=0,PAYLOAD=128");
    ui_center_lines("Streaming", "Hold A to stop");
    ui_bottom_status_patch();
    return;
  }

  if (cmd == "START") {
    if (!gConnected) {
      bleSendText("ERR NOT_CONNECTED");
      toast("Not connected", COL_YEL);
      return;
    }

    if (busy()) return;
    if (gMode != MODE_CONTINUOUS) {
      bleSendText("ERR BAD_STATE");
      toast("Set M4 first", COL_YEL);
      return;
    }
    stStream = { 0, 0 };
    pktSeq = 0;
    stream_ridx = widx;
    op = Op::STREAMING;
    gRecActive = true;
    bleSendText("OK");
    bleSendText("STREAM BEGIN");
    bleSendText("HDR:SR=16000,DEPTH=ADPCM,STREAM=1,CHUNK=256,FRAME=128,PRED=0,INDEX=0,PAYLOAD=128");
    ui_center_lines("Streaming", "A to stop");
    ui_bottom_status_patch();
    return;
  }

  bleSendText("ERR BAD_CMD");
  bleHelp();
}

// ---------- BLE callbacks ----------
class MyRxCallbacks : public BLECharacteristicCallbacks {
  void onWrite(BLECharacteristic* c) override {
    auto v = c->getValue();  // std::string
    String up = upperTrim(String(v.c_str()));
    if (!up.length()) return;
    Cmd cmd;
    memset(&cmd, 0, sizeof(cmd));
    size_t n = min(sizeof(cmd.text) - 1, (size_t)up.length());
    memcpy(cmd.text, up.c_str(), n);
    xQueueSend(cmdQ, &cmd, 0);
    lastActivityMs = millis();
    if (lcdSleeping) {
      M5.Lcd.wakeup();
      setBrightness(46);
      lcdSleeping = false;
    }
  }
};
struct MyServerCB : public BLEServerCallbacks {
  void onConnect(BLEServer*) override {
    gConnected = true;
    bleSendText("STREAM READY PAYLOAD 128");
    batTick();
    bleStatus();
    lastActivityMs = millis();
    if (lcdSleeping) {
      M5.Lcd.wakeup();
      setBrightness(46);
      lcdSleeping = false;
    }
    ui_center_lines("Mode M" + String((int)gMode), "Press A");
    ui_bottom_status_patch();
  }
  void onDisconnect(BLEServer*) override {
    gConnected = false;
    next5_capturing = false;
    next5_samples = 0;
    sendJob.active = false;
    op = Op::IDLE;
    gServer->getAdvertising()->start();
    ui_center_lines("Disconnected", "");
    ui_bottom_status_patch();
  }
};

// ---------- Setup / Loop ----------
void setup() {
  M5.begin();
  Serial.begin(115200);
  delay(100);
  M5.Lcd.setRotation(3);
  setBrightness(46);
  lcdM = xSemaphoreCreateMutex();
  // Force an initial battery sample so UI doesn't show 0%
  int p0 = batPctRaw();
  batEMA = p0;
  batShown = (int)(batEMA + 0.5f);
  chgShown = isCharging();
  lastBatReadMs = 0;  // allow normal ticking to resume
  delay(20);
  p0 = batPctRaw();
  batEMA = 0.5f * batEMA + 0.5f * p0;
  batShown = (int)(batEMA + 0.5f);
  ui_header_once();
  ui_center_lines("Initializing", "");

  lastActivityMs = millis();
  bootUs = micros();

  if (!psramFound()) {
    xSemaphoreTake(lcdM, portMAX_DELAY);
    M5.Lcd.setTextColor(COL_RED, COL_BG);
    M5.Lcd.setCursor(4, 34);
    M5.Lcd.setTextSize(2);
    M5.Lcd.print("No PSRAM");
    xSemaphoreGive(lcdM);
    while (true) delay(1000);
  }

  prefs.begin("whysl", false);
  gMode = (RecMode)prefs.getUChar("mode", (uint8_t)MODE_LAST5_ON_PRESS);

  ringBuf = (int16_t*)heap_caps_malloc(NSAMP_RING * sizeof(int16_t), MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT);
  sendBuf = (int16_t*)heap_caps_malloc(NSAMP5 * sizeof(int16_t), MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT);
  nextBuf = (int16_t*)heap_caps_malloc(NSAMP5 * sizeof(int16_t), MALLOC_CAP_SPIRAM | MALLOC_CAP_8BIT);
  if (!ringBuf || !sendBuf || !nextBuf) {
    xSemaphoreTake(lcdM, portMAX_DELAY);
    M5.Lcd.setTextColor(COL_RED, COL_BG);
    M5.Lcd.setCursor(4, 34);
    M5.Lcd.setTextSize(2);
    M5.Lcd.print("PSRAM fail");
    xSemaphoreGive(lcdM);
    while (true) delay(1000);
  }

  if (!M5.Mic.begin()) {
    xSemaphoreTake(lcdM, portMAX_DELAY);
    M5.Lcd.setTextColor(COL_RED, COL_BG);
    M5.Lcd.setCursor(4, 34);
    M5.Lcd.setTextSize(2);
    M5.Lcd.print("Mic fail");
    xSemaphoreGive(lcdM);
    while (true) delay(1000);
  }

  BLEDevice::init("Whysl");
  gServer = BLEDevice::createServer();
  gServer->setCallbacks(new MyServerCB());
  BLEService* svc = gServer->createService(SERVICE_UUID);
  gTx = svc->createCharacteristic(CHARACTERISTIC_UUID_TX, BLECharacteristic::PROPERTY_NOTIFY | BLECharacteristic::PROPERTY_INDICATE);
  gTx->addDescriptor(new BLE2902());
  gRx = svc->createCharacteristic(CHARACTERISTIC_UUID_RX, BLECharacteristic::PROPERTY_WRITE | BLECharacteristic::PROPERTY_WRITE_NR);
  gRx->setCallbacks(new MyRxCallbacks());
  svc->start();
  gServer->getAdvertising()->start();

  cmdQ = xQueueCreate(12, sizeof(Cmd));
  batTick();
  ui_center_lines("Mode M" + String((int)gMode), "Press A");
  ui_bottom_status_patch();
}

void loop() {
  M5.update();
  uint32_t nowMs = millis();
  batTick();
  ui_bottom_status_patch();
  // Button A pressed → act per mode
  if (M5.BtnA.wasPressed()) {
    if (!gConnected) {
      toast("Connect app first", COL_YEL);
      return;
    }
    lastActivityMs = nowMs;
    if (lcdSleeping) {
      M5.Lcd.wakeup();
      setBrightness(46);
      lcdSleeping = false;
    }
    Cmd c;
    memset(&c, 0, sizeof(c));
    if (gMode == MODE_LAST5_ON_PRESS) strcpy(c.text, "SEND5");
    else if (gMode == MODE_NEXT5_AFTER_PRESS) strcpy(c.text, "TRIGGER");
    else if (gMode == MODE_HOLD_TO_RECORD) strcpy(c.text, "HOLD_START");
    else if (gMode == MODE_CONTINUOUS) strcpy(c.text, "START");
    if (c.text[0]) xQueueSend(cmdQ, &c, 0);
  }
  // Button A release → stop only if streaming or sending; do NOT abort M2 capture
  if (M5.BtnA.wasReleased()) {
    if (op == Op::STREAMING || op == Op::SENDING_LAST5 || op == Op::SENDING_NEXT5) {
      stopAll("BtnA");
    }
  }

  // Sleep policy
  bool active = (op != Op::IDLE);
  bool inactive = (nowMs - lastActivityMs) > SLEEP_AFTER_MS;
  if (inactive && !lcdSleeping && !active) {
    setBrightness(0);
    M5.Lcd.sleep();
    lcdSleeping = true;
  }

  // Drain command queue
  Cmd in;
  while (xQueueReceive(cmdQ, &in, 0) == pdTRUE) applyCommand(in.text);

  // Audio path
  captureTick();

  // Streaming tick
  if (op == Op::STREAMING) {
    uint64_t now = micros();
    if (now - lastSendUs >= FRAME_PERIOD_US) {
      lastSendUs = now;
      streamOne();
    }
    ui_recDot();
  }

  // Send jobs
  if (op == Op::SENDING_LAST5 || op == Op::SENDING_NEXT5) sendTick();

  // Lightweight patches only
  ui_bottom_status_patch();

  delay(1);
}
