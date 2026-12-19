/* Prelude for the verbatim extract of h1_headers_to_hdr_list and its callees
 * from HAProxy v3.5.0 (commit cf7df90c).
 *
 * Everything below this prelude is copied byte for byte by
 * scripts/extract_h1.py.  Each item here stands in for an HAProxy or libc
 * header and is part of the TCB (README, "H1"):
 *
 * - likely/unlikely, ALREADY_CHECKED, COUNT, THREAD_LOCAL, __maybe_unused:
 *   compiler.h's fallbacks; COUNT only feeds debug counters.
 * - HA_UNALIGNED_LE and HA_UNALIGNED_LE64 are left undefined, so the
 *   portable byte-by-byte loops are the ones compiled (as on targets where
 *   compiler.h does not define them).
 * - ist(str): ist.h:153's statement expression, for a string literal: the
 *   pointer and strlen of the literal, which is sizeof - 1.  IST_NULL:
 *   ist.h:141 as a call of ist2 (CompCert has no statement expressions).
 * - http_harden(flag): http.h:133's statement expression as a function
 *   with the same body (without COUNT); it reads and writes the global
 *   http_hdng_chk exactly as the macro does.
 * - islower, isupper, isdigit, isalpha, isalnum: <ctype.h> in the "C"
 *   locale; memset: <string.h>, as a byte loop.
 * - struct global: only the two fields the parser reads (global-t.h:165-166).
 * - ssize_t, uint, uchar, ulong: <sys/types.h> and HAProxy's typedefs.
 */
#include <stddef.h>
#include <stdint.h>
#include <limits.h>

typedef long ssize_t;
typedef unsigned int uint;
typedef unsigned char uchar;
typedef unsigned long ulong;

#define likely(x) (x)
#define unlikely(x) (x)
#define ALREADY_CHECKED(p) do { } while (0)
#define COUNT(x) do { } while (0)
#define THREAD_LOCAL
#define __maybe_unused

static int islower(int c) { return c >= 'a' && c <= 'z'; }
static int isupper(int c) { return c >= 'A' && c <= 'Z'; }
static int tolower(int c) { return isupper(c) ? c - 'A' + 'a' : c; }
static int isdigit(int c) { return c >= '0' && c <= '9'; }
static int isalpha(int c) { return islower(c) || isupper(c); }
static int isalnum(int c) { return isalpha(c) || isdigit(c); }
static void *memset(void *s, int c, size_t n)
{
	unsigned char *p = s;
	size_t i;
	for (i = 0; i < n; i++)
		p[i] = (unsigned char)c;
	return s;
}

struct global {
	uint acc_hreq_vio;
	uint acc_hres_vio;
};
struct global global;

#define ist(str) ist2((str), sizeof(str) - 1)
#define IST_NULL ist2(0, 0)
#define http_harden(flag) http_harden_fn(flag)
