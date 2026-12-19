/* HAND-WRITTEN (not generated): ngx_http_parse_header_line from nginx-1.31.10
 * src/http/ngx_http_parse.c (identical in 1.31.9), restructured for VST,
 * which cannot verify `goto`.
 *
 * Differences from the original, and nothing else:
 *   1. `goto done;` (5 times) became `JUMP_DONE;` and `goto header_done;`
 *      (twice) became `JUMP_HEADER_DONE;`.  These macros are the code after
 *      the `done:` / `header_done:` labels, which ends in `return`, inlined.
 *   2. The two labels and the code after them are gone.
 *   3. `default: break;` added to the inner switch of `case sw_value`, which
 *      has no default.  Same behaviour; VST's rule for `switch` does not let
 *      control fall off the end of a switch body.
 * scripts/parse_header_difftest.sh compares this function with the verbatim
 * original.
 *
 * Shim (LP64, as in ngx_config.h / ngx_string.h / ngx_hash.h / ngx_buf.h /
 * ngx_http_request.h):
 *   - ngx_buf_t and ngx_http_request_t keep only the fields this function
 *     uses; struct tags added; the upstream is opaque.
 *   - `unsigned invalid_header:1` is a plain `unsigned`: VST does not support
 *     bitfields.  The function only stores 0 and 1 into it.
 *   - strncmp is declared, not defined (specified, not verified). */
typedef unsigned long   size_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;

int strncmp(const char *s1, const char *s2, size_t n);

#define NGX_OK                          0
#define NGX_AGAIN                      -2
#define NGX_HTTP_PARSE_HEADER_DONE      1
#define NGX_HTTP_PARSE_INVALID_HEADER  14
#define NGX_HTTP_LC_HEADER_LEN         32
#define LF     (u_char) '\n'
#define CR     (u_char) '\r'
#define ngx_hash(key, c)        ((ngx_uint_t) key * 31 + c)
#define ngx_strncmp(s1, s2, n)  strncmp((const char *) s1, (const char *) s2, n)

typedef struct ngx_buf_s {
    u_char          *pos;
    u_char          *last;
} ngx_buf_t;

typedef struct ngx_http_upstream_s  ngx_http_upstream_t;

typedef struct ngx_http_request_s {
    ngx_http_upstream_t  *upstream;
    unsigned              invalid_header;      /* :1 in nginx */
    ngx_uint_t            state;
    ngx_uint_t            header_hash;
    ngx_uint_t            lowcase_index;
    u_char                lowcase_header[NGX_HTTP_LC_HEADER_LEN];
    u_char               *header_name_start;
    u_char               *header_name_end;
    u_char               *header_start;
    u_char               *header_end;
} ngx_http_request_t;

/* the code after the `done:` label */
#define JUMP_DONE                                                             \
    {                                                                         \
    b->pos = p + 1;                                                           \
    r->state = sw_start;                                                      \
    r->header_hash = hash;                                                    \
    r->lowcase_index = i;                                                     \
                                                                              \
    return NGX_OK;                                                            \
    }

/* the code after the `header_done:` label */
#define JUMP_HEADER_DONE                                                      \
    {                                                                         \
    b->pos = p + 1;                                                           \
    r->state = sw_start;                                                      \
                                                                              \
    return NGX_HTTP_PARSE_HEADER_DONE;                                        \
    }

ngx_int_t
ngx_http_parse_header_line(ngx_http_request_t *r, ngx_buf_t *b,
    ngx_uint_t allow_underscores)
{
    u_char      c, ch, *p;
    ngx_uint_t  hash, i;
    enum {
        sw_start = 0,
        sw_name,
        sw_space_before_value,
        sw_value,
        sw_space_after_value,
        sw_ignore_line,
        sw_almost_done,
        sw_header_almost_done
    } state;

    /* the last '\0' is not needed because string is zero terminated */

    static u_char  lowcase[] =
        "\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0"
        "\0\0\0\0\0\0\0\0\0\0\0\0\0-\0\0" "0123456789\0\0\0\0\0\0"
        "\0abcdefghijklmnopqrstuvwxyz\0\0\0\0\0"
        "\0abcdefghijklmnopqrstuvwxyz\0\0\0\0\0"
        "\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0"
        "\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0"
        "\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0"
        "\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0";

    state = r->state;
    hash = r->header_hash;
    i = r->lowcase_index;

    for (p = b->pos; p < b->last; p++) {
        ch = *p;

        switch (state) {

        /* first char */
        case sw_start:
            r->header_name_start = p;
            r->invalid_header = 0;

            switch (ch) {
            case CR:
                r->header_end = p;
                state = sw_header_almost_done;
                break;
            case LF:
                r->header_end = p;
                JUMP_HEADER_DONE;
            default:
                state = sw_name;

                c = lowcase[ch];

                if (c) {
                    hash = ngx_hash(0, c);
                    r->lowcase_header[0] = c;
                    i = 1;
                    break;
                }

                if (ch == '_') {
                    if (allow_underscores) {
                        hash = ngx_hash(0, ch);
                        r->lowcase_header[0] = ch;
                        i = 1;

                    } else {
                        hash = 0;
                        i = 0;
                        r->invalid_header = 1;
                    }

                    break;
                }

                if (ch <= 0x20 || ch == 0x7f || ch == ':') {
                    r->header_end = p;
                    return NGX_HTTP_PARSE_INVALID_HEADER;
                }

                hash = 0;
                i = 0;
                r->invalid_header = 1;

                break;

            }
            break;

        /* header name */
        case sw_name:
            c = lowcase[ch];

            if (c) {
                hash = ngx_hash(hash, c);
                r->lowcase_header[i++] = c;
                i &= (NGX_HTTP_LC_HEADER_LEN - 1);
                break;
            }

            if (ch == '_') {
                if (allow_underscores) {
                    hash = ngx_hash(hash, ch);
                    r->lowcase_header[i++] = ch;
                    i &= (NGX_HTTP_LC_HEADER_LEN - 1);

                } else {
                    r->invalid_header = 1;
                }

                break;
            }

            if (ch == ':') {
                r->header_name_end = p;
                state = sw_space_before_value;
                break;
            }

            /* IIS may send the duplicate "HTTP/1.1 ..." lines */
            if (ch == '/'
                && r->upstream
                && p - r->header_name_start == 4
                && ngx_strncmp(r->header_name_start, "HTTP", 4) == 0)
            {
                state = sw_ignore_line;
                break;
            }

            if (ch <= 0x20 || ch == 0x7f) {
                r->header_end = p;
                return NGX_HTTP_PARSE_INVALID_HEADER;
            }

            r->invalid_header = 1;

            break;

        /* space* before header value */
        case sw_space_before_value:
            switch (ch) {
            case ' ':
                break;
            case CR:
                r->header_start = p;
                r->header_end = p;
                state = sw_almost_done;
                break;
            case LF:
                r->header_start = p;
                r->header_end = p;
                JUMP_DONE;
            case '\0':
                r->header_end = p;
                return NGX_HTTP_PARSE_INVALID_HEADER;
            default:
                r->header_start = p;
                state = sw_value;
                break;
            }
            break;

        /* header value */
        case sw_value:
            switch (ch) {
            case ' ':
                r->header_end = p;
                state = sw_space_after_value;
                break;
            case CR:
                r->header_end = p;
                state = sw_almost_done;
                break;
            case LF:
                r->header_end = p;
                JUMP_DONE;
            case '\0':
                r->header_end = p;
                return NGX_HTTP_PARSE_INVALID_HEADER;
            default:                                /* added, see header */
                break;
            }
            break;

        /* space* before end of header line */
        case sw_space_after_value:
            switch (ch) {
            case ' ':
                break;
            case CR:
                state = sw_almost_done;
                break;
            case LF:
                JUMP_DONE;
            case '\0':
                r->header_end = p;
                return NGX_HTTP_PARSE_INVALID_HEADER;
            default:
                state = sw_value;
                break;
            }
            break;

        /* ignore header line */
        case sw_ignore_line:
            switch (ch) {
            case LF:
                state = sw_start;
                break;
            default:
                break;
            }
            break;

        /* end of header line */
        case sw_almost_done:
            switch (ch) {
            case LF:
                JUMP_DONE;
            case CR:
                break;
            default:
                return NGX_HTTP_PARSE_INVALID_HEADER;
            }
            break;

        /* end of header */
        case sw_header_almost_done:
            switch (ch) {
            case LF:
                JUMP_HEADER_DONE;
            default:
                return NGX_HTTP_PARSE_INVALID_HEADER;
            }
        }
    }

    b->pos = p;
    r->state = state;
    r->header_hash = hash;
    r->lowcase_index = i;

    return NGX_AGAIN;
}
