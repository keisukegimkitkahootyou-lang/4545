
/*
 * 高精度時計 (Multi-Color Mode) -- Nintendo 3DS port
 * 元ネタ: 時計-52.html
 *
 *   上画面 : 日付 / デジタル or アナログ時計 / タイマー表示 / ステータス
 *   下画面 : タイマー操作(テンキー付き) / カラーピッカー
 *
 * 物理ボタン
 *   A      START / STOP (Enter)        B      RESET (Esc)
 *   十字   上 +10SEC 下 -10SEC 右 +1MIN 左 -1MIN
 *   X      ANALOG / DIGITAL            Y      FONT
 *   L      COLOR                       R      TIMER パネル開閉
 *   START  終了
 *   (COLOR画面: A=APPLY B=CANCEL L/R=CLOCK/TIMER切替)
 *
 * 必要: libctru, citro2d / citro3d
 * 音: sdmc:/3ds/dspfirm.cdc があれば鳴る (無くても動作)
 */

#include <3ds.h>
#include <citro2d.h>

#include <ctype.h>
#include <math.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>

#define PI_F 3.14159265358979f

#define SAVE_DIR  "sdmc:/3ds/clock3ds"
#define SAVE_PATH "sdmc:/3ds/clock3ds/timer.dat"
#define UNIX_EPOCH_OFFSET_MS 2208988800000LL

/* ------------------------------------------------------------------ */
/*  色                                                                  */
/* ------------------------------------------------------------------ */
enum {
    COL_BG        = 0x0d1117,
    COL_CARD      = 0x161b22,
    COL_BORDER    = 0x30363d,
    COL_MUTED     = 0x8b949e,
    COL_DIM       = 0x6e7681,
    COL_BTN       = 0x21262d,
    COL_BTNTXT    = 0xc9d1d9,
    COL_RED       = 0xa31d1d,
    COL_ALARMBG   = 0x3e1f1f,
    COL_FOCUSBG   = 0x1f242c,
    COL_DEF_CLOCK = 0x58a6ff,
    COL_DEF_TIMER = 0xff7b72
};

static const u32 PRESETS[12] = {
    0x58a6ff, 0xff7b72, 0x56d364, 0xe3b341,
    0xbc8cff, 0x39c5bb, 0xffffff, 0xff79c6,
    0xffb86c, 0x50fa7b, 0xf1fa8c, 0x8be9fd
};
static const u32 RAINBOW_STOPS[7] = {
    0xff5858, 0xffbd4a, 0x56d364, 0x39c5bb, 0x58a6ff, 0xbc8cff, 0xff79c6
};

static u32 rgbc(u32 rgb, float a)
{
    int ai = (int)(a * 255.0f + 0.5f);
    if (ai < 0) ai = 0;
    if (ai > 255) ai = 255;
    return C2D_Color32((rgb >> 16) & 0xFF, (rgb >> 8) & 0xFF, rgb & 0xFF, ai);
}
#define C(rgb) rgbc((rgb), 1.0f)

static u32 mixRGB(u32 a, u32 b, float t)
{
    float ar = (a >> 16) & 255, ag = (a >> 8) & 255, ab = a & 255;
    float br = (b >> 16) & 255, bg = (b >> 8) & 255, bb = b & 255;
    u32 r = (u32)(ar + (br - ar) * t + 0.5f);
    u32 g = (u32)(ag + (bg - ag) * t + 0.5f);
    u32 bl = (u32)(ab + (bb - ab) * t + 0.5f);
    return (r << 16) | (g << 8) | bl;
}

static bool isLightColor(u32 rgb)
{
    u32 r = (rgb >> 16) & 255, g = (rgb >> 8) & 255, b = rgb & 255;
    return (r * 299 + g * 587 + b * 114) / 1000 > 128;
}

static void rgb2hsv(u32 rgb, float *H, float *S, float *V)
{
    float r = ((rgb >> 16) & 255) / 255.0f;
    float g = ((rgb >> 8) & 255) / 255.0f;
    float b = (rgb & 255) / 255.0f;
    float mx = fmaxf(r, fmaxf(g, b)), mn = fminf(r, fminf(g, b));
    float d = mx - mn, h = 0.0f;
    if (d > 0.0f) {
        if (mx == r)      h = fmodf((g - b) / d, 6.0f);
        else if (mx == g) h = (b - r) / d + 2.0f;
        else              h = (r - g) / d + 4.0f;
        h *= 60.0f;
        if (h < 0.0f) h += 360.0f;
    }
    *H = h;
    *S = mx > 0.0f ? d / mx : 0.0f;
    *V = mx;
}

static u32 hsv2rgb(float h, float s, float v)
{
    static const float n[3] = { 5.0f, 3.0f, 1.0f };
    float f[3];
    h = fmodf(h, 360.0f);
    if (h < 0.0f) h += 360.0f;
    for (int i = 0; i < 3; i++) {
        float k = fmodf(n[i] + h / 60.0f, 6.0f);
        float m = fminf(fminf(k, 4.0f - k), 1.0f);
        if (m < 0.0f) m = 0.0f;
        f[i] = v - v * s * m;
    }
    return ((u32)(f[0] * 255.0f + 0.5f) << 16) |
           ((u32)(f[1] * 255.0f + 0.5f) << 8) |
            (u32)(f[2] * 255.0f + 0.5f);
}

/* ------------------------------------------------------------------ */
/*  グローバル状態                                                      */
/* ------------------------------------------------------------------ */
typedef struct { float x, y, w, h; } Rect;
static inline bool inRect(Rect r, float px, float py)
{
    return px >= r.x && px < r.x + r.w && py >= r.y && py < r.y + r.h;
}

static C3D_RenderTarget *gTop, *gBot;
static C2D_TextBuf gTextBuf;     /* 毎フレーム clear */
static C2D_TextBuf gGlyphBuf;    /* 数字グリフ固定キャッシュ */
static C2D_Text gGlyphT[12];     /* 0-9 : . */
static float gGlyphW[12];
static float gBaseLH = 30.0f;

static bool gTouching = false;
static int gTx = 0, gTy = 0;

/* 時刻 */
static s64 gTimeOffsetMs = 0;
static char gSyncText[16] = "SYNC: ...";

/* テーマ */
static u32 gClockRGB = COL_DEF_CLOCK;
static u32 gTimerRGB = COL_DEF_TIMER;
static bool gRainbow = false;
static char gThemeName[16] = "BLUE";

static const char *FONT_NAMES[5] = { "MONO", "ORBIT", "VT323", "MAJOR", "COURIER" };
static int gFontIdx = 0;
static bool gAnalog = false;
static bool gPanelOpen = true;

/* タイマー */
static bool gTimerRunning = false;
static bool gAlarmActive = false;
static s64 gTimerDuration = 0, gTimerRemaining = 0, gTimerTarget = 0;
static char gInput[8] = "";
static int gInputLen = 0;
static bool gTimerFocused = false;
static u64 gNextBeepMs = 0;

/* ローディング */
static bool gLoadActive = true;
static double gLoadDismissTs = 0.0;

/* カラーモーダル */
static bool gModalOpen = false;
static int gModalTarget = 0;            /* 0 clock / 1 timer */
static u32 gPending[2];
static bool gEdited[2];
static float gPickH[2], gPickS[2], gPickV[2];
static bool gDragWheel = false, gDragSlider = false;

/* レイアウト(下画面) */
static Rect rToggle[4], rTimerBox, rKey[12];
static Rect rPlus1m, rPlus10s, rMinus1m, rMinus10s, rReset, rStart;
static Rect rTabClock, rTabTimer, rSlider, rSliderHit, rSwatch, rHex;
static Rect rRainbow, rMReset, rMResetWide, rCancel, rApply;
static float gPresetX[12], gPresetY[12];
#define WHEEL_CX 78.0f
#define WHEEL_CY 92.0f
#define WHEEL_R  56.0f

static void initLayout(void)
{
    for (int i = 0; i < 4; i++) rToggle[i] = (Rect){ 8.0f + 76.0f * i, 10.0f, 76.0f, 22.0f };
    rTimerBox = (Rect){ 10.0f, 44.0f, 300.0f, 36.0f };
    for (int r = 0; r < 4; r++)
        for (int c = 0; c < 3; c++)
            rKey[r * 3 + c] = (Rect){ 10.0f + 52.0f * c, 102.0f + 32.0f * r, 48.0f, 28.0f };
    rPlus1m   = (Rect){ 172.0f, 102.0f, 67.0f, 28.0f };
    rPlus10s  = (Rect){ 243.0f, 102.0f, 67.0f, 28.0f };
    rMinus1m  = (Rect){ 172.0f, 134.0f, 67.0f, 28.0f };
    rMinus10s = (Rect){ 243.0f, 134.0f, 67.0f, 28.0f };
    rReset    = (Rect){ 172.0f, 166.0f, 138.0f, 28.0f };
    rStart    = (Rect){ 172.0f, 198.0f, 138.0f, 28.0f };

    rTabClock = (Rect){ 6.0f, 6.0f, 152.0f, 22.0f };
    rTabTimer = (Rect){ 162.0f, 6.0f, 152.0f, 22.0f };
    rSlider   = (Rect){ 16.0f, 156.0f, 124.0f, 12.0f };
    rSliderHit= (Rect){ 8.0f, 146.0f, 140.0f, 32.0f };
    rSwatch   = (Rect){ 160.0f, 148.0f, 26.0f, 26.0f };
    rHex      = (Rect){ 192.0f, 148.0f, 122.0f, 26.0f };
    rRainbow  = (Rect){ 6.0f, 182.0f, 152.0f, 24.0f };
    rMReset   = (Rect){ 162.0f, 182.0f, 152.0f, 24.0f };
    rMResetWide = (Rect){ 6.0f, 182.0f, 308.0f, 24.0f };
    rCancel   = (Rect){ 6.0f, 210.0f, 152.0f, 24.0f };
    rApply    = (Rect){ 162.0f, 210.0f, 152.0f, 24.0f };
    for (int i = 0; i < 12; i++) {
        gPresetX[i] = 182.0f + 34.0f * (i % 4);
        gPresetY[i] = 46.0f + 30.0f * (i / 4);
    }
}

/* ------------------------------------------------------------------ */
/*  時刻                                                                */
/* ------------------------------------------------------------------ */
static s64 rawNowMs(void)   { return (s64)osGetTime() - UNIX_EPOCH_OFFSET_MS; }
static s64 clockNowMs(void) { return rawNowMs() + gTimeOffsetMs; }

static s64 daysFromCivil(int y, int m, int d)
{
    y -= (m <= 2);
    int era = (y >= 0 ? y : y - 399) / 400;
    int yoe = y - era * 400;
    int mp = (m > 2) ? (m - 3) : (m + 9);
    int doy = (153 * mp + 2) / 5 + d - 1;
    int doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    return (s64)era * 146097 + doe - 719468;
}

/* ------------------------------------------------------------------ */
/*  サーバー時刻同期 (別スレッド / worldtimeapi.org)                    */
/* ------------------------------------------------------------------ */
static volatile int gSyncState = 0;      /* 0 実行中 1 成功 2 失敗 */
static volatile s64 gSyncOffset = 0;
static Thread gSyncThread = NULL;

static bool parseDatetime(const char *body, s64 *wallMs)
{
    const char *p = strstr(body, "\"datetime\"");
    if (!p) return false;
    p = strchr(p + 10, ':');
    if (!p) return false;
    p = strchr(p, '"');
    if (!p) return false;
    p++;
    int Y, M, D, h, m, s;
    if (sscanf(p, "%4d-%2d-%2dT%2d:%2d:%2d", &Y, &M, &D, &h, &m, &s) != 6) return false;
    int ms = 0;
    if (strlen(p) > 19 && p[19] == '.') {
        const char *q = p + 20;
        int mul = 100;
        while (*q >= '0' && *q <= '9') {
            if (mul > 0) { ms += (*q - '0') * mul; mul /= 10; }
            q++;
        }
    }
    *wallMs = (daysFromCivil(Y, M, D) * 86400LL + h * 3600 + m * 60 + s) * 1000LL + ms;
    return true;
}

static bool fetchTime(char *body, u32 cap, u64 *tSend, u64 *tRecv)
{
    char url[512];
    strncpy(url, "http://worldtimeapi.org/api/ip", sizeof(url) - 1);
    url[sizeof(url) - 1] = 0;

    for (int redirects = 0; redirects < 4; redirects++) {
        httpcContext ctx;
        Result rc = httpcOpenContext(&ctx, HTTPC_METHOD_GET, url, 1);
        if (R_FAILED(rc)) return false;
        httpcSetSSLOpt(&ctx, SSLCOPT_DisableVerify);
        httpcAddRequestHeaderField(&ctx, "User-Agent", "3ds-clock/1.0");

        *tSend = osGetTime();
        rc = httpcBeginRequest(&ctx);
        if (R_FAILED(rc)) { httpcCloseContext(&ctx); return false; }

        u32 status = 0;
        rc = httpcGetResponseStatusCode(&ctx, &status);
        if (R_FAILED(rc)) { httpcCloseContext(&ctx); return false; }

        if (status == 301 || status == 302 || status == 303 || status == 307 || status == 308) {
            char loc[512];
            memset(loc, 0, sizeof(loc));
            rc = httpcGetResponseHeader(&ctx, "Location", loc, sizeof(loc));
            httpcCloseContext(&ctx);
            if (R_FAILED(rc) || !loc[0]) return false;
            strncpy(url, loc, sizeof(url) - 1);
            url[sizeof(url) - 1] = 0;
            continue;
        }
        if (status != 200) { httpcCloseContext(&ctx); return false; }

        u32 got = 0;
        rc = httpcDownloadData(&ctx, (u8 *)body, cap - 1, &got);
        *tRecv = osGetTime();
        httpcCloseContext(&ctx);
        if (R_FAILED(rc) && rc != (Result)HTTPC_RESULTCODE_DOWNLOADPENDING) return false;
        body[got] = 0;
        return true;
    }
    return false;
}

static void syncThreadFunc(void *arg)
{
    (void)arg;
    bool ok = false;
    if (R_SUCCEEDED(httpcInit(0))) {
        char body[2048];
        u64 t0 = 0, t1 = 0;
        s64 serverWall = 0;
        if (fetchTime(body, sizeof(body), &t0, &t1) && parseDatetime(body, &serverWall)) {
            /* 往復の中間点を「サーバーが時刻を返した瞬間」とみなす */
            s64 localMid = (s64)((t0 + t1) / 2) - UNIX_EPOCH_OFFSET_MS;
            gSyncOffset = serverWall - localMid;
            ok = true;
        }
        httpcExit();
    }
    __sync_synchronize();
    gSyncState = ok ? 1 : 2;
}

static void startSync(void)
{
    s32 prio = 0;
    svcGetThreadPriority(&prio, CUR_THREAD_HANDLE);
    gSyncThread = threadCreate(syncThreadFunc, NULL, 32 * 1024, prio - 1, -2, false);
    if (!gSyncThread) gSyncState = 2;
}

/* ------------------------------------------------------------------ */
/*  サウンド (1500Hz サイン, 0.3秒で減衰 / 0.5秒ごと)                   */
/* ------------------------------------------------------------------ */
#define BEEP_RATE    32000
#define BEEP_SAMPLES (BEEP_RATE * 3 / 10)
static bool gAudioOK = false;
static s16 *gBeepData = NULL;
static ndspWaveBuf gBeepWave;

static void audioInit(void)
{
    if (R_FAILED(ndspInit())) return;
    ndspSetOutputMode(NDSP_OUTPUT_STEREO);
    ndspChnSetInterp(0, NDSP_INTERP_LINEAR);
    ndspChnSetRate(0, (float)BEEP_RATE);
    ndspChnSetFormat(0, NDSP_FORMAT_MONO_PCM16);
    float mix[12];
    memset(mix, 0, sizeof(mix));
    mix[0] = 1.0f;
    mix[1] = 1.0f;
    ndspChnSetMix(0, mix);

    gBeepData = (s16 *)linearAlloc(BEEP_SAMPLES * sizeof(s16));
    if (!gBeepData) { ndspExit(); return; }
    for (int i = 0; i < BEEP_SAMPLES; i++) {
        float t = (float)i / (float)BEEP_RATE;
        float gain = 0.5f * powf(0.01f, t / 0.3f);
        gBeepData[i] = (s16)(sinf(2.0f * PI_F * 1500.0f * t) * gain * 32767.0f);
    }
    DSP_FlushDataCache(gBeepData, BEEP_SAMPLES * sizeof(s16));
    memset(&gBeepWave, 0, sizeof(gBeepWave));
    gBeepWave.data_vaddr = gBeepData;
    gBeepWave.nsamples = BEEP_SAMPLES;
    gBeepWave.looping = false;
    gBeepWave.status = NDSP_WBUF_DONE;
    gAudioOK = true;
}

static void playBeep(void)
{
    if (!gAudioOK) return;
    if (gBeepWave.status == NDSP_WBUF_DONE || gBeepWave.status == NDSP_WBUF_FREE)
        ndspChnWaveBufAdd(0, &gBeepWave);
}

/* ------------------------------------------------------------------ */
/*  テキスト描画ヘルパ                                                  */
/* ------------------------------------------------------------------ */
enum { AL_L = 0, AL_C = 1, AL_R = 2 };
#define TXT_CY 0.47f

static void initText(void)
{
    gTextBuf = C2D_TextBufNew(4096);
    gGlyphBuf = C2D_TextBufNew(64);
    const char *chars = "0123456789:.";
    for (int i = 0; i < 12; i++) {
        char s[2] = { chars[i], 0 };
        C2D_TextParse(&gGlyphT[i], gGlyphBuf, s);
        C2D_TextOptimize(&gGlyphT[i]);
        float w = 0, h = 0;
        C2D_TextGetDimensions(&gGlyphT[i], 1.0f, 1.0f, &w, &h);
        gGlyphW[i] = w;
        if (i == 0 && h > 1.0f) gBaseLH = h;
    }
}

/* lineH = 行の高さ(px) */
static float measureText(const char *s, float lineH)
{
    C2D_Text t;
    C2D_TextParse(&t, gTextBuf, s);
    float sc = lineH / gBaseLH, w = 0, h = 0;
    C2D_TextGetDimensions(&t, sc, sc, &w, &h);
    return w;
}

static float drawText(const char *s, float x, float y, float lineH, u32 color, int align)
{
    C2D_Text t;
    C2D_TextParse(&t, gTextBuf, s);
    C2D_TextOptimize(&t);
    float sc = lineH / gBaseLH, w = 0, h = 0;
    C2D_TextGetDimensions(&t, sc, sc, &w, &h);
    float px = x;
    if (align == AL_C) px = x - w * 0.5f;
    else if (align == AL_R) px = x - w;
    C2D_DrawText(&t, C2D_WithColor, px, y, 0.0f, sc, sc, color);
    return w;
}

/* 中心(cx,cy)に置く */
static void drawTextCC(const char *s, float cx, float cy, float lineH, u32 color)
{
    drawText(s, cx, cy - lineH * TXT_CY, lineH, color, AL_C);
}

/* ------------------------------------------------------------------ */
/*  図形ヘルパ                                                          */
/* ------------------------------------------------------------------ */
static void fillRound(float x, float y, float w, float h, float r, u32 col)
{
    if (r > w * 0.5f) r = w * 0.5f;
    if (r > h * 0.5f) r = h * 0.5f;
    if (r < 0.5f) { C2D_DrawRectSolid(x, y, 0, w, h, col); return; }
    C2D_DrawRectSolid(x + r, y, 0, w - 2 * r, h, col);
    C2D_DrawRectSolid(x, y + r, 0, r, h - 2 * r, col);
    C2D_DrawRectSolid(x + w - r, y + r, 0, r, h - 2 * r, col);
    C2D_DrawCircleSolid(x + r, y + r, 0, r, col);
    C2D_DrawCircleSolid(x + w - r, y + r, 0, r, col);
    C2D_DrawCircleSolid(x + r, y + h - r, 0, r, col);
    C2D_DrawCircleSolid(x + w - r, y + h - r, 0, r, col);
}

static void boxRound(Rect r, float rad, u32 fillRGB, u32 borderRGB)
{
    fillRound(r.x, r.y, r.w, r.h, rad, C(borderRGB));
    fillRound(r.x + 1, r.y + 1, r.w - 2, r.h - 2, rad - 1, C(fillRGB));
}

static void drawRainbowRect(float x, float y, float w, float h)
{
    float sw = w / 6.0f;
    for (int i = 0; i < 6; i++)
        C2D_DrawRectangle(x + sw * i, y, 0, sw + 0.5f, h,
                          C(RAINBOW_STOPS[i]), C(RAINBOW_STOPS[i + 1]),
                          C(RAINBOW_STOPS[i]), C(RAINBOW_STOPS[i + 1]));
}

static void drawButton(Rect r, const char *label, u32 bg, u32 fg, u32 border, bool pressed, float lineH)
{
    u32 b = pressed ? mixRGB(bg, 0xffffff, 0.14f) : bg;
    boxRound(r, 6.0f, b, border);
    drawTextCC(label, r.x + r.w * 0.5f, r.y + r.h * 0.5f, lineH, C(fg));
}

static bool pressedOn(Rect r) { return gTouching && inRect(r, (float)gTx, (float)gTy); }

/* ------------------------------------------------------------------ */
/*  フォント (5種): 数字セルを自前描画                                  */
/*    0 MONO    : システムフォント                                      */
/*    1 ORBIT   : 太い7セグ                                             */
/*    2 VT323   : 5x7ドットマトリクス                                    */
/*    3 MAJOR   : 細線7セグ                                             */
/*    4 COURIER : システムフォント(太字)                                */
/* ------------------------------------------------------------------ */
static const u8 SEG_MASK[10] = { 0x3F, 0x06, 0x5B, 0x4F, 0x66, 0x6D, 0x7D, 0x07, 0x7F, 0x6F };
static const u8 DOT5x7[10][7] = {
    { 0x0E, 0x11, 0x13, 0x15, 0x19, 0x11, 0x0E },
    { 0x04, 0x0C, 0x04, 0x04, 0x04, 0x04, 0x0E },
    { 0x0E, 0x11, 0x01, 0x02, 0x04, 0x08, 0x1F },
    { 0x1E, 0x01, 0x01, 0x0E, 0x01, 0x01, 0x1E },
    { 0x02, 0x06, 0x0A, 0x12, 0x1F, 0x02, 0x02 },
    { 0x1F, 0x10, 0x1E, 0x01, 0x01, 0x11, 0x0E },
    { 0x06, 0x08, 0x10, 0x1E, 0x11, 0x11, 0x0E },
    { 0x1F, 0x01, 0x02, 0x04, 0x08, 0x08, 0x08 },
    { 0x0E, 0x11, 0x11, 0x0E, 0x11, 0x11, 0x0E },
    { 0x0E, 0x11, 0x11, 0x0F, 0x01, 0x02, 0x0C }
};

static int glyphIndex(char c)
{
    if (c >= '0' && c <= '9') return c - '0';
    if (c == ':') return 10;
    return 11;
}

static void cellMetrics(int fi, float h, float *digW, float *colW, float *dotW)
{
    switch (fi) {
    case 1:  *digW = 0.74f * h; *colW = 0.34f * h; *dotW = 0.30f * h; break;
    case 3:  *digW = 0.76f * h; *colW = 0.34f * h; *dotW = 0.30f * h; break;
    case 2: {
        float p = floorf(h / 7.0f);
        if (p < 2.0f) p = 2.0f;
        *digW = 6.0f * p; *colW = 3.0f * p; *dotW = 3.0f * p;
        break;
    }
    default: {
        float sc = (h * 1.42f) / gBaseLH, mx = 0.0f;
        for (int i = 0; i < 10; i++) mx = fmaxf(mx, gGlyphW[i]);
        *digW = mx * sc * 1.04f;
        *colW = gGlyphW[10] * sc * 1.1f;
        *dotW = gGlyphW[11] * sc * 1.2f;
        break;
    }
    }
}

static float strWidth(int fi, const char *s, float h)
{
    float dW, cW, pW, w = 0;
    cellMetrics(fi, h, &dW, &cW, &pW);
    for (; *s; s++) w += (*s == ':') ? cW : (*s == '.') ? pW : dW;
    return w;
}

static void sysGlyph(char ch, float cx, float yTop, float h, u32 rgb, float alpha, float glow, bool bold)
{
    static const float off[12][3] = {
        {  3, 0, 1 }, { -3, 0, 1 }, { 0,  3, 1 }, { 0, -3, 1 },
        {  2, 2, 1 }, { -2, 2, 1 }, { 2, -2, 1 }, { -2, -2, 1 },
        {  6, 0, 0.5f }, { -6, 0, 0.5f }, { 0, 6, 0.5f }, { 0, -6, 0.5f }
    };
    int gi = glyphIndex(ch);
    float lineH = h * 1.42f;
    float sc = lineH / gBaseLH, gw = 0, gh = 0;
    C2D_TextGetDimensions(&gGlyphT[gi], sc, sc, &gw, &gh);
    float x = cx - gw * 0.5f;
    float y = yTop + h * 0.5f - lineH * 0.45f;
    if (glow > 0.0f) {
        for (int i = 0; i < 12; i++)
            C2D_DrawText(&gGlyphT[gi], C2D_WithColor, x + off[i][0], y + off[i][1], 0.0f, sc, sc,
                         rgbc(rgb, glow * 0.07f * off[i][2] * alpha));
    }
    u32 col = rgbc(rgb, alpha);
    C2D_DrawText(&gGlyphT[gi], C2D_WithColor, x, y, 0.0f, sc, sc, col);
    if (bold) C2D_DrawText(&gGlyphT[gi], C2D_WithColor, x + 1.0f, y, 0.0f, sc, sc, col);
}

static void segH(int pass, float x1, float x2, float yc, float t, float gt, u32 c)
{
    if (pass == 0) { C2D_DrawLine(x1, yc, c, x2, yc, c, gt, 0); return; }
    float hh = t * 0.5f, len = x2 - x1;
    if (len <= 0.0f) return;
    float rw = len - t;
    if (rw > 0.0f) C2D_DrawRectSolid(x1 + hh, yc - hh, 0, rw, t, c);
    C2D_DrawTriangle(x1, yc, c, x1 + hh, yc - hh, c, x1 + hh, yc + hh, c, 0);
    C2D_DrawTriangle(x2, yc, c, x2 - hh, yc - hh, c, x2 - hh, yc + hh, c, 0);
}

static void segV(int pass, float xc, float y1, float y2, float t, float gt, u32 c)
{
    if (pass == 0) 
