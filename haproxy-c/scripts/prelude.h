/* Prelude for the verbatim extract of HAProxy v3.5.0 (commit cf7df90c).
 *
 * Everything below this prelude is copied byte for byte by
 * scripts/extract.py.  The prelude stands in for the HAProxy headers that
 * the copied definitions need; each item is part of the TCB (README).
 *
 * - likely/unlikely: compiler.h's own fallback for compilers without
 *   __builtin_expect (compiler.h:347-348).  __builtin_expect only carries a
 *   branch hint, so this does not change the meaning of the code.
 * - forceinline: compiler.h:172's fallback, "inline".
 * - __builtin_constant_p: CompCert has no such builtin.  It is used once, in
 *   b_peek_ofs, to skip the wrap test when ofs is the constant 0; 0 here
 *   makes the test always run, which computes the same value whenever
 *   head < size (a buffer invariant, in every precondition below).
 * - struct buffer: buf-t.h:34-39, verbatim.
 * - HTTP_FLG_* and HTTP_IS_*: http-t.h:44-58, verbatim.
 * - trash: chunk.h declares it THREAD_LOCAL; thread-local storage is out of
 *   scope (single thread).
 * - b_slow_realign_ofs: defined in src/buf.c, not verified here: it is an
 *   assumed function specification (theories/Verif/Specs.v).
 */
#include <stddef.h>
#include <stdint.h>
typedef long ssize_t;

#define likely(x) (x)
#define unlikely(x) (x)
#define forceinline inline
#define __builtin_constant_p(x) 0

struct buffer {
	size_t size;                /* buffer size in bytes */
	char  *area;                /* points to <size> bytes */
	size_t data;                /* amount of data after head including wrapping */
	size_t head;                /* start offset of remaining data relative to area */
};

#define HTTP_FLG_CTL  0x01
#define HTTP_FLG_SEP  0x02
#define HTTP_FLG_LWS  0x04
#define HTTP_FLG_SPHT 0x08
#define HTTP_FLG_CRLF 0x10
#define HTTP_FLG_TOK  0x20
#define HTTP_FLG_VER  0x40
#define HTTP_FLG_DIG  0x80

#define HTTP_IS_CTL(x)       (http_char_classes[(uint8_t)(x)] & HTTP_FLG_CTL)
#define HTTP_IS_SEP(x)       (http_char_classes[(uint8_t)(x)] & HTTP_FLG_SEP)
#define HTTP_IS_LWS(x)       (http_char_classes[(uint8_t)(x)] & HTTP_FLG_LWS)
#define HTTP_IS_SPHT(x)      (http_char_classes[(uint8_t)(x)] & HTTP_FLG_SPHT)
#define HTTP_IS_CRLF(x)      (http_char_classes[(uint8_t)(x)] & HTTP_FLG_CRLF)
#define HTTP_IS_TOKEN(x)     (http_char_classes[(uint8_t)(x)] & HTTP_FLG_TOK)
#define HTTP_IS_VER_TOKEN(x) (http_char_classes[(uint8_t)(x)] & HTTP_FLG_VER)
#define HTTP_IS_DIGIT(x)     (http_char_classes[(uint8_t)(x)] & HTTP_FLG_DIG)

extern struct buffer trash;
void b_slow_realign_ofs(struct buffer *b, char *swap, size_t ofs);

