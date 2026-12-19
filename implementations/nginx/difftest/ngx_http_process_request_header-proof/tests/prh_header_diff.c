#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    int        server_len;
    int        vs_ok;
    int        ac0;
    int        ac1;
    int        has_host;
    uint64_t   http_version;
    int        has_cl;
    uint8_t    cl_buf[32];
    size_t     cl_len;
    int64_t    init_cl_n;
    int        has_te;
    uint8_t    te_buf[32];
    size_t     te_len;
    unsigned   init_chunked;
    unsigned   connection_type;
    int        has_ka;
    uint8_t    ka_buf[32];
    size_t     ka_len;
    int64_t    init_ka_n;
    uint64_t   method;
} prh_case_t;

typedef struct {
    int64_t    ret;
    int64_t    content_length_n;
    unsigned   chunked;
    int64_t    keep_alive_n;
    int        vs_called;
    int        fin_called;
    int64_t    fin_status;
    int        log_called;
} prh_result_t;

extern void orig_run_case(const prh_case_t *tc, prh_result_t *out);
extern void new_run_case(const prh_case_t *tc, prh_result_t *out);

static uint64_t rng_state = 1;
static uint64_t xorshift64(void) {
    uint64_t x = rng_state;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    rng_state = x;
    return x;
}

static void check_case(const char *label, const prh_case_t *tc) {
    prh_result_t a, b;
    memset(&a, 0, sizeof(a));
    memset(&b, 0, sizeof(b));
    orig_run_case(tc, &a);
    new_run_case(tc, &b);
    if (memcmp(&a, &b, sizeof(prh_result_t)) != 0) {
        fprintf(stderr,
                "MISMATCH on %s:\n"
                "  orig: ret=%lld cl_n=%lld chunked=%u ka_n=%lld vs=%d fin=%d(%lld) log=%d\n"
                "  new : ret=%lld cl_n=%lld chunked=%u ka_n=%lld vs=%d fin=%d(%lld) log=%d\n",
                label,
                (long long)a.ret, (long long)a.content_length_n, a.chunked,
                (long long)a.keep_alive_n, a.vs_called, a.fin_called,
                (long long)a.fin_status, a.log_called,
                (long long)b.ret, (long long)b.content_length_n, b.chunked,
                (long long)b.keep_alive_n, b.vs_called, b.fin_called,
                (long long)b.fin_status, b.log_called);
        exit(1);
    }
}

static void set_str(uint8_t *dst, size_t *len, const char *s) {
    size_t n = strlen(s);
    memcpy(dst, s, n);
    *len = n;
}

static void run_edge_cases(void) {
    prh_case_t tc;

    /* 1. server.len == 0, vs fails */
    memset(&tc, 0, sizeof(tc));
    tc.server_len = 0; tc.vs_ok = 0; tc.has_host = 1; tc.http_version = 1001;
    tc.init_cl_n = -1; tc.init_ka_n = -1; tc.method = 2;
    check_case("vs_fail", &tc);

    /* 2. server.len == 0, vs succeeds and flips allow_connect 0 -> 1 on CONNECT */
    tc.vs_ok = 1; tc.ac0 = 0; tc.ac1 = 1; tc.method = 0x10000;
    check_case("vs_ok_connect_allowed", &tc);

    /* 3. HTTP/1.1 missing Host -> 400 */
    memset(&tc, 0, sizeof(tc));
    tc.server_len = 5; tc.has_host = 0; tc.http_version = 1001;
    tc.init_cl_n = -1; tc.init_ka_n = -1; tc.method = 2;
    check_case("http11_no_host", &tc);

    /* 4. HTTP/1.0 missing Host -> OK */
    tc.http_version = 1000;
    check_case("http10_no_host", &tc);

    /* 5. Content-Length valid / invalid / overflow */
    const char *cl_vals[] = {
        "", "0", "42", "9223372036854775807", "9223372036854775808",
        "-1", "12a", " 5", "000123"
    };
    for (size_t i = 0; i < sizeof(cl_vals) / sizeof(cl_vals[0]); i++) {
        memset(&tc, 0, sizeof(tc));
        tc.server_len = 5; tc.has_host = 1; tc.http_version = 1001;
        tc.has_cl = 1; set_str(tc.cl_buf, &tc.cl_len, cl_vals[i]);
        tc.init_cl_n = -1; tc.init_ka_n = -1; tc.method = 2;
        check_case("content_length", &tc);
    }

    /* 6. Transfer-Encoding edge cases */
    const char *te_vals[] = {
        "chunked", "CHUNKED", "ChUnKeD", "gzip", "gzip, chunked",
        "chunked, gzip", "", "chunked ", "chunked1", "chunke"
    };
    for (size_t i = 0; i < sizeof(te_vals) / sizeof(te_vals[0]); i++) {
        for (int ver = 1000; ver <= 1001; ver++) {
            for (int cl = 0; cl <= 1; cl++) {
                memset(&tc, 0, sizeof(tc));
                tc.server_len = 5; tc.has_host = 1; tc.http_version = (uint64_t)ver;
                tc.has_te = 1; set_str(tc.te_buf, &tc.te_len, te_vals[i]);
                tc.has_cl = cl; if (cl) set_str(tc.cl_buf, &tc.cl_len, "5");
                tc.init_cl_n = -1; tc.init_ka_n = -1; tc.method = 2;
                check_case("transfer_encoding", &tc);
            }
        }
    }

    /* 7. CONNECT edge cases (incl. Content-Length: 0 allowed) */
    for (int ver = 1000; ver <= 1002; ver++) {
        for (int ac = 0; ac <= 1; ac++) {
            for (int cl_mode = 0; cl_mode <= 2; cl_mode++) {
                memset(&tc, 0, sizeof(tc));
                tc.server_len = 5; tc.has_host = 1; tc.http_version = (uint64_t)ver;
                tc.ac0 = ac; tc.ac1 = ac; tc.method = 0x10000;
                tc.init_cl_n = -1; tc.init_ka_n = -1;
                if (cl_mode == 1) { tc.has_cl = 1; set_str(tc.cl_buf, &tc.cl_len, "0"); }
                if (cl_mode == 2) { tc.has_cl = 1; set_str(tc.cl_buf, &tc.cl_len, "10"); }
                check_case("connect", &tc);
            }
        }
    }

    /* 8. CONNECT with chunked -> 400 */
    memset(&tc, 0, sizeof(tc));
    tc.server_len = 5; tc.has_host = 1; tc.http_version = 1001;
    tc.ac0 = 1; tc.ac1 = 1; tc.method = 0x10000;
    tc.has_te = 1; set_str(tc.te_buf, &tc.te_len, "chunked");
    tc.init_cl_n = -1; tc.init_ka_n = -1;
    check_case("connect_chunked", &tc);

    /* 9. TRACE -> 405 */
    memset(&tc, 0, sizeof(tc));
    tc.server_len = 5; tc.has_host = 1; tc.http_version = 1001;
    tc.init_cl_n = -1; tc.init_ka_n = -1; tc.method = 0x8000;
    check_case("trace", &tc);

    /* 10. Keep-Alive valid & invalid */
    for (unsigned ct = 0; ct <= 3; ct++) {
        const char *ka_vals[] = {"60", "abc", "", "9223372036854775808"};
        for (size_t i = 0; i < 4; i++) {
            memset(&tc, 0, sizeof(tc));
            tc.server_len = 5; tc.has_host = 1; tc.http_version = 1001;
            tc.connection_type = ct; tc.has_ka = 1;
            set_str(tc.ka_buf, &tc.ka_len, ka_vals[i]);
            tc.init_cl_n = -1; tc.init_ka_n = -1; tc.method = 2;
            check_case("keep_alive", &tc);
        }
    }
}

static void gen_num_str(uint8_t *buf, size_t *len) {
    uint64_t r = xorshift64();
    switch (r % 8) {
    case 0: set_str(buf, len, ""); break;
    case 1: set_str(buf, len, "0"); break;
    case 2: set_str(buf, len, "9223372036854775807"); break;
    case 3: set_str(buf, len, "9223372036854775808"); break;
    case 4: set_str(buf, len, "-1"); break;
    case 5: set_str(buf, len, "123abc"); break;
    default: {
        size_t n = (size_t)(xorshift64() % 22);
        for (size_t i = 0; i < n; i++) {
            uint64_t c = xorshift64();
            buf[i] = (c % 10 == 0) ? (uint8_t)(c & 0xff) : (uint8_t)('0' + (c % 10));
        }
        *len = n;
        break;
    }
    }
}

static void gen_te_str(uint8_t *buf, size_t *len) {
    uint64_t r = xorshift64();
    switch (r % 7) {
    case 0: set_str(buf, len, "chunked"); break;
    case 1: {
        const char *base = "chunked";
        for (int i = 0; i < 7; i++) {
            buf[i] = (uint8_t)((xorshift64() & 1) ? (base[i] - 32) : base[i]);
        }
        *len = 7;
        break;
    }
    case 2: set_str(buf, len, "gzip"); break;
    case 3: set_str(buf, len, "gzip, chunked"); break;
    case 4: set_str(buf, len, "chunked, gzip"); break;
    case 5: set_str(buf, len, ""); break;
    default: {
        size_t n = (size_t)(xorshift64() % 16);
        for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)(xorshift64() & 0xff);
        *len = n;
        break;
    }
    }
}

int main(int argc, char **argv) {
    unsigned long ncases = (argc > 1) ? strtoul(argv[1], NULL, 10) : 200000UL;
    rng_state = (argc > 2) ? strtoull(argv[2], NULL, 10) : 1ULL;
    if (rng_state == 0) rng_state = 1;

    run_edge_cases();

    const uint64_t vers[] = {9, 1000, 1001, 2000, 3000};
    const uint64_t methods[] = {0x0002, 0x0004, 0x0008, 0x8000, 0x10000};

    for (unsigned long i = 0; i < ncases; i++) {
        prh_case_t tc;
        memset(&tc, 0, sizeof(tc));
        tc.server_len = (int)(xorshift64() % 3 == 0 ? 0 : 1 + (xorshift64() % 16));
        tc.vs_ok = (int)(xorshift64() % 4 != 0);
        tc.ac0 = (int)(xorshift64() & 1);
        tc.ac1 = (int)(xorshift64() & 1);
        tc.has_host = (int)(xorshift64() % 5 != 0);
        tc.http_version = vers[xorshift64() % 5];
        tc.has_cl = (int)(xorshift64() % 3 == 0);
        if (tc.has_cl) gen_num_str(tc.cl_buf, &tc.cl_len);
        tc.init_cl_n = (xorshift64() % 3 == 0) ? -1 : (int64_t)(xorshift64() % 10);
        tc.has_te = (int)(xorshift64() % 3 == 0);
        if (tc.has_te) gen_te_str(tc.te_buf, &tc.te_len);
        tc.init_chunked = (unsigned)(xorshift64() % 8 == 0);
        tc.connection_type = (unsigned)(xorshift64() % 4);
        tc.has_ka = (int)(xorshift64() % 3 == 0);
        if (tc.has_ka) gen_num_str(tc.ka_buf, &tc.ka_len);
        tc.init_ka_n = (xorshift64() & 1) ? -1 : (int64_t)(xorshift64() % 120);
        tc.method = methods[xorshift64() % 5];
        check_case("random", &tc);
    }

    printf("PASS: all edge cases + %lu random cases matched (seed=%llu)\n",
           ncases, (unsigned long long)(argc > 2 ? strtoull(argv[2], NULL, 10) : 1ULL));
    return 0;
}
