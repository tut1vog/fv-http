/* HAND-WRITTEN (not generated): ngx_http_parse_chunked from nginx-1.30.6
 * src/http/ngx_http_parse.c, restructured for VST, which cannot verify `goto`.
 *
 * Differences from the original, and nothing else:
 *   1. `goto data;` (in `case sw_chunk_data`) became `break;`, and the loop
 *      body ends with `if (rc == NGX_OK) { break; }`.  rc is NGX_OK only
 *      after that case, so the loop is left at the same byte, with pos not
 *      incremented, and the code after it is the code after `data:`.
 *   2. `goto done;` (twice) became `JUMP_DONE;`, the code after the `done:`
 *      label (which ends in `return`) inlined.
 *   3. `goto invalid;` became `return NGX_ERROR;` (the code after
 *      `invalid:`).  The three labels are gone.
 *   4. `default: break;` added to the switches without a default (the two
 *      on `state` and four on `ch`), and `break;` after the last statement
 *      of the `default:` in `case sw_trailer`.  Same behaviour; VST's rule
 *      for `switch` does not let control fall off the end of a switch body.
 *   5. The ngx_log_debug2 call is dropped: it only logs, and is empty
 *      without --with-debug.
 * scripts/parse_chunked_difftest.sh compares this function with the
 * verbatim original.
 *
 * Shim (LP64, as in ngx_config.h / ngx_buf.h / ngx_http.h):
 *   - ngx_buf_t keeps only pos and last (its first two fields);
 *     ngx_http_request_t is opaque (r is only used by the log call). */
typedef unsigned long   size_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;
typedef long            off_t;

#define NGX_OK          0
#define NGX_ERROR      -1
#define NGX_AGAIN      -2
#define NGX_DONE       -4
#define NGX_MAX_OFF_T_VALUE  9223372036854775807L
#define LF     (u_char) '\n'
#define CR     (u_char) '\r'

typedef struct ngx_buf_s {
    u_char          *pos;
    u_char          *last;
} ngx_buf_t;

typedef struct ngx_http_request_s  ngx_http_request_t;

typedef struct ngx_http_chunked_s {
    ngx_uint_t           state;
    off_t                size;
    off_t                length;
} ngx_http_chunked_t;

/* the code after the `done:` label */
#define JUMP_DONE                                                             \
    {                                                                         \
    ctx->state = 0;                                                           \
    b->pos = pos + 1;                                                         \
                                                                              \
    return NGX_DONE;                                                          \
    }

ngx_int_t
ngx_http_parse_chunked(ngx_http_request_t *r, ngx_buf_t *b,
    ngx_http_chunked_t *ctx, ngx_uint_t keep_trailers)
{
    u_char     *pos, ch, c;
    ngx_int_t   rc;
    enum {
        sw_chunk_start = 0,
        sw_chunk_size,
        sw_chunk_extension,
        sw_chunk_extension_almost_done,
        sw_chunk_data,
        sw_after_data,
        sw_after_data_almost_done,
        sw_last_chunk_extension,
        sw_last_chunk_extension_almost_done,
        sw_trailer,
        sw_trailer_almost_done,
        sw_trailer_header,
        sw_trailer_header_almost_done
    } state;

    state = ctx->state;

    if (state == sw_chunk_data && ctx->size == 0) {
        state = sw_after_data;
    }

    rc = NGX_AGAIN;

    for (pos = b->pos; pos < b->last; pos++) {

        ch = *pos;

        switch (state) {

        case sw_chunk_start:
            if (ch >= '0' && ch <= '9') {
                state = sw_chunk_size;
                ctx->size = ch - '0';
                break;
            }

            c = (u_char) (ch | 0x20);

            if (c >= 'a' && c <= 'f') {
                state = sw_chunk_size;
                ctx->size = c - 'a' + 10;
                break;
            }

            return NGX_ERROR;

        case sw_chunk_size:
            if (ctx->size > NGX_MAX_OFF_T_VALUE / 16) {
                return NGX_ERROR;
            }

            if (ch >= '0' && ch <= '9') {
                ctx->size = ctx->size * 16 + (ch - '0');
                break;
            }

            c = (u_char) (ch | 0x20);

            if (c >= 'a' && c <= 'f') {
                ctx->size = ctx->size * 16 + (c - 'a' + 10);
                break;
            }

            if (ctx->size == 0) {

                switch (ch) {
                case CR:
                    state = sw_last_chunk_extension_almost_done;
                    break;
                case ';':
                case ' ':
                case '\t':
                    state = sw_last_chunk_extension;
                    break;
                default:
                    return NGX_ERROR;
                }

                break;
            }

            switch (ch) {
            case CR:
                state = sw_chunk_extension_almost_done;
                break;
            case ';':
            case ' ':
            case '\t':
                state = sw_chunk_extension;
                break;
            default:
                return NGX_ERROR;
            }

            break;

        case sw_chunk_extension:
            switch (ch) {
            case CR:
                state = sw_chunk_extension_almost_done;
                break;
            case LF:
                return NGX_ERROR;
            default:
                break;
            }
            break;

        case sw_chunk_extension_almost_done:
            if (ch == LF) {
                state = sw_chunk_data;
                break;
            }
            return NGX_ERROR;

        case sw_chunk_data:
            rc = NGX_OK;
            break;

        case sw_after_data:
            switch (ch) {
            case CR:
                state = sw_after_data_almost_done;
                break;
            default:
                return NGX_ERROR;
            }
            break;

        case sw_after_data_almost_done:
            if (ch == LF) {
                state = sw_chunk_start;
                break;
            }
            return NGX_ERROR;

        case sw_last_chunk_extension:
            switch (ch) {
            case CR:
                state = sw_last_chunk_extension_almost_done;
                break;
            case LF:
                return NGX_ERROR;
            default:
                break;
            }
            break;

        case sw_last_chunk_extension_almost_done:
            if (ch == LF) {
                if (keep_trailers) {
                    JUMP_DONE;
                }
                state = sw_trailer;
                break;
            }
            return NGX_ERROR;

        case sw_trailer:
            switch (ch) {
            case CR:
                state = sw_trailer_almost_done;
                break;
            case LF:
                return NGX_ERROR;
            default:
                state = sw_trailer_header;
                break;
            }
            break;

        case sw_trailer_almost_done:
            if (ch == LF) {
                JUMP_DONE;
            }
            return NGX_ERROR;

        case sw_trailer_header:
            switch (ch) {
            case CR:
                state = sw_trailer_header_almost_done;
                break;
            case LF:
                return NGX_ERROR;
            default:
                break;
            }
            break;

        case sw_trailer_header_almost_done:
            if (ch == LF) {
                state = sw_trailer;
                break;
            }
            return NGX_ERROR;

        default:
            break;
        }

        if (rc == NGX_OK) {
            break;
        }
    }

    ctx->state = state;
    b->pos = pos;

    if (ctx->size > NGX_MAX_OFF_T_VALUE - 9) {
        return NGX_ERROR;
    }

    switch (state) {

    case sw_chunk_start:
        ctx->length = 5 /* "0" CRLF CRLF */;
        break;
    case sw_chunk_size:
        ctx->length = 2 /* CRLF */
                      + (ctx->size ? ctx->size + 7 /* CRLF "0" CRLF CRLF */
                                   : 2 /* CRLF */);
        break;
    case sw_chunk_extension:
        ctx->length = 2 /* CRLF */ + ctx->size + 7 /* CRLF "0" CRLF CRLF */;
        break;
    case sw_chunk_extension_almost_done:
        ctx->length = 1 /* LF */ + ctx->size + 7 /* CRLF "0" CRLF CRLF */;
        break;
    case sw_chunk_data:
        ctx->length = ctx->size + 7 /* CRLF "0" CRLF CRLF */;
        break;
    case sw_after_data:
        ctx->length = 7 /* CRLF "0" CRLF CRLF */;
        break;
    case sw_after_data_almost_done:
        ctx->length = 6 /* LF "0" CRLF CRLF */;
        break;
    case sw_last_chunk_extension:
        ctx->length = 4 /* CRLF CRLF */;
        break;
    case sw_last_chunk_extension_almost_done:
        ctx->length = 3 /* LF CRLF */;
        break;
    case sw_trailer:
        ctx->length = 2 /* CRLF */;
        break;
    case sw_trailer_almost_done:
        ctx->length = 1 /* LF */;
        break;
    case sw_trailer_header:
        ctx->length = 4 /* CRLF CRLF */;
        break;
    case sw_trailer_header_almost_done:
        ctx->length = 3 /* LF CRLF */;
        break;
    default:
        break;
    }

    return rc;
}
