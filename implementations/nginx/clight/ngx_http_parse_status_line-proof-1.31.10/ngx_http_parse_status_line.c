/* HAND-WRITTEN (not generated): ngx_http_parse_status_line from nginx-1.31.10
 * src/http/ngx_http_parse.c (the function and ngx_http_status_t are identical
 * in 1.31.0-1.31.10), restructured for VST, which cannot verify `goto`.
 *
 * Differences from the original, and nothing else:
 *   1. `goto done;` (3 times) became `JUMP_DONE;`, the code after the `done:`
 *      label (which ends in `return`) inlined.  The label and the code after
 *      it are gone.
 *   2. `default: break;` added to the inner switch of `case sw_status_text`,
 *      which has no default.  Same behaviour; VST's rule for `switch` does
 *      not let control fall off the end of a switch body.
 * scripts/status_line_difftest.sh compares this function with the verbatim
 * original.
 *
 * Shim (LP64, as in ngx_config.h / ngx_buf.h / ngx_http.h /
 * ngx_http_request.h):
 *   - ngx_buf_t and ngx_http_request_t keep only the fields this function
 *     uses, in their original order; struct tag added to ngx_http_status_t.
 *   - `unsigned http_minor:16; unsigned http_major:16;` are `unsigned short`:
 *     VST does not support bitfields.  A 16-bit unsigned bitfield and an
 *     unsigned short are both promoted to int when read and truncated to 16
 *     bits when written. */
typedef unsigned long   size_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;

#define NULL            ((void *) 0)
#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_AGAIN      -2
#define LF     (u_char) '\n'
#define CR     (u_char) '\r'

typedef struct ngx_buf_s {
    u_char          *pos;
    u_char          *last;
} ngx_buf_t;

typedef struct ngx_http_request_s {
    ngx_uint_t            state;
    unsigned short        http_minor;          /* unsigned :16 in nginx */
    unsigned short        http_major;          /* unsigned :16 in nginx */
} ngx_http_request_t;

typedef struct ngx_http_status_s {
    ngx_uint_t           http_version;
    ngx_uint_t           code;
    ngx_uint_t           count;
    u_char              *line_start;
    u_char              *start;
    u_char              *end;
} ngx_http_status_t;

/* the code after the `done:` label */
#define JUMP_DONE                                                             \
    {                                                                         \
    b->pos = p + 1;                                                           \
                                                                              \
    if (status->end == NULL) {                                                \
        status->end = p;                                                      \
    }                                                                         \
                                                                              \
    status->http_version = r->http_major * 1000 + r->http_minor;              \
    r->state = sw_start;                                                      \
                                                                              \
    return NGX_OK;                                                            \
    }

ngx_int_t
ngx_http_parse_status_line(ngx_http_request_t *r, ngx_buf_t *b,
    ngx_http_status_t *status)
{
    u_char   ch;
    u_char  *p;
    enum {
        sw_start = 0,
        sw_H,
        sw_HT,
        sw_HTT,
        sw_HTTP,
        sw_first_major_digit,
        sw_major_digit,
        sw_first_minor_digit,
        sw_minor_digit,
        sw_status,
        sw_space_after_status,
        sw_status_text,
        sw_almost_done
    } state;

    state = r->state;

    for (p = b->pos; p < b->last; p++) {
        ch = *p;

        switch (state) {

        /* "HTTP/" */
        case sw_start:
            status->line_start = p;

            switch (ch) {
            case 'H':
                state = sw_H;
                break;
            default:
                return NGX_ERROR;
            }
            break;

        case sw_H:
            switch (ch) {
            case 'T':
                state = sw_HT;
                break;
            default:
                return NGX_ERROR;
            }
            break;

        case sw_HT:
            switch (ch) {
            case 'T':
                state = sw_HTT;
                break;
            default:
                return NGX_ERROR;
            }
            break;

        case sw_HTT:
            switch (ch) {
            case 'P':
                state = sw_HTTP;
                break;
            default:
                return NGX_ERROR;
            }
            break;

        case sw_HTTP:
            switch (ch) {
            case '/':
                state = sw_first_major_digit;
                break;
            default:
                return NGX_ERROR;
            }
            break;

        /* the first digit of major HTTP version */
        case sw_first_major_digit:
            if (ch < '1' || ch > '9') {
                return NGX_ERROR;
            }

            r->http_major = ch - '0';
            state = sw_major_digit;
            break;

        /* the major HTTP version or dot */
        case sw_major_digit:
            if (ch == '.') {
                state = sw_first_minor_digit;
                break;
            }

            if (ch < '0' || ch > '9') {
                return NGX_ERROR;
            }

            if (r->http_major > 99) {
                return NGX_ERROR;
            }

            r->http_major = r->http_major * 10 + (ch - '0');
            break;

        /* the first digit of minor HTTP version */
        case sw_first_minor_digit:
            if (ch < '0' || ch > '9') {
                return NGX_ERROR;
            }

            r->http_minor = ch - '0';
            state = sw_minor_digit;
            break;

        /* the minor HTTP version or the end of the request line */
        case sw_minor_digit:
            if (ch == ' ') {
                state = sw_status;
                break;
            }

            if (ch < '0' || ch > '9') {
                return NGX_ERROR;
            }

            if (r->http_minor > 99) {
                return NGX_ERROR;
            }

            r->http_minor = r->http_minor * 10 + (ch - '0');
            break;

        /* HTTP status code */
        case sw_status:
            if (ch == ' ') {
                break;
            }

            if (ch < '0' || ch > '9') {
                return NGX_ERROR;
            }

            status->code = status->code * 10 + (ch - '0');

            if (++status->count == 3) {
                state = sw_space_after_status;
                status->start = p - 2;
            }

            break;

        /* space or end of line */
        case sw_space_after_status:
            switch (ch) {
            case ' ':
                state = sw_status_text;
                break;
            case '.':                    /* IIS may send 403.1, 403.2, etc */
                state = sw_status_text;
                break;
            case CR:
                state = sw_almost_done;
                break;
            case LF:
                JUMP_DONE;
            default:
                return NGX_ERROR;
            }
            break;

        /* any text until end of line */
        case sw_status_text:
            switch (ch) {
            case CR:
                state = sw_almost_done;

                break;
            case LF:
                JUMP_DONE;
            default:
                break;
            }
            break;

        /* end of status line */
        case sw_almost_done:
            status->end = p - 1;
            switch (ch) {
            case LF:
                JUMP_DONE;
            default:
                return NGX_ERROR;
            }
        }
    }

    b->pos = p;
    r->state = state;

    return NGX_AGAIN;
}
