/* Prelude for the verbatim extract of http_parse_cont_len_header from
 * HAProxy v3.5.0 (commit cf7df90c), src/http.c.
 *
 * Everything below this prelude is copied byte for byte by
 * scripts/extract.py (mode "clen").  Each item here stands in for an
 * HAProxy header and is part of the TCB (README):
 *
 * - likely/unlikely: compiler.h:347-348's fallback, as in prelude.h.
 * - struct ist: include/import/ist.h:132-135 (the two fields, in order).
 * - ULLONG_MAX: <limits.h>.
 * - HTTP_FLG_* and HTTP_IS_LWS: http-t.h, verbatim, as in prelude.h.
 * - http_harden(flag): http.h:133-146 returns 1 exactly when <flag> is in
 *   the rules of the active hardening profile.  The function is called
 *   with HTTP_HRD_REJ_CL_LEAD_ZERO and HTTP_HRD_REJ_CL_DUP, both in the
 *   "untrusted" profile (http-t.h, HTTP_HRD_UNTRUSTED_DEFAULT), which is
 *   the profile fv-http models (HapHeaders.rej_cl_lead_zero and
 *   rej_cl_dup are true).  Here it is the constant 1.  The counters the
 *   macro updates are only statistics.
 */
#include <stddef.h>
#include <stdint.h>
#include <limits.h>

#define likely(x) (x)
#define unlikely(x) (x)

struct ist {
	char  *ptr;
	size_t len;
};

#define HTTP_FLG_CTL  0x01
#define HTTP_FLG_SEP  0x02
#define HTTP_FLG_LWS  0x04
#define HTTP_FLG_SPHT 0x08
#define HTTP_FLG_CRLF 0x10
#define HTTP_FLG_TOK  0x20
#define HTTP_FLG_VER  0x40
#define HTTP_FLG_DIG  0x80

#define HTTP_IS_LWS(x)       (http_char_classes[(uint8_t)(x)] & HTTP_FLG_LWS)

#define http_harden(flag) 1

