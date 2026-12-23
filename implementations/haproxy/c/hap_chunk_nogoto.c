/* GOTO-FREE COPY of c/hap_chunk.c, made by scripts/mk_nogoto.py.
 * Prelude for the verbatim extract of HAProxy v3.5.0 (commit cf7df90c).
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
 *
 * For the body functions of src/h1_htx.c:
 * - struct h1m: h1.h:132-142, with [state] declared unsigned char: the enum
 *   is __attribute__((packed)) upstream, which CompCert does not have, and
 *   its values are 0 to 31, so gcc gives it one byte.  The constants are
 *   h1.h:34-78 and h1.h:81-92, those used here.
 * - struct htx: htx-t.h:268-286; the array of blocks at its end is left out
 *   (no code here reads it, and only pointers to the struct are used).
 *   HTX_FL_PARSING_ERROR: htx-t.h:179.  enum htx_blk_type: only the two
 *   values passed on (htx-t.h:204-217).  struct htx_blk: two 32-bit words
 *   (htx-t.h:221-225); only its size is used, so its bit-fields are one word.
 * - __fallthrough: compiler.h's fallback, empty.
 * - htx_used_space, htx_set_eom, buf_room_for_htx_data (htx.h),
 *   h1_copy_msg_data, h1_parse_full_contig_chunks (src/h1_htx.c): not
 *   verified here, assumed function specifications
 *   (theories/Verif/BodySpecs.v).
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

#define __fallthrough

#define H1_MSG_CHUNK_SIZE 26
#define H1_MSG_DATA       27
#define H1_MSG_CHUNK_CRLF 28
#define H1_MSG_TRAILERS   29
#define H1_MSG_DONE       30
#define H1_MSG_TUNNEL     31

#define H1_MF_CLEN              0x00000001 // content-length present
#define H1_MF_CHNK              0x00000002 // chunk present (as last encoding), exclusive with c-l
#define H1_MF_XFER_LEN          0x00000100 // message xfer size can be determined

struct h1m {
	unsigned char state;        // H1 message state (H1_MSG_*)
	/* 24 bits available here */
	uint32_t flags;             // H1 message flags (H1_MF_*)
	uint64_t curr_len;          // content-length or last chunk length
	uint64_t body_len;          // total known size of the body length
	uint32_t next;              // next byte to parse, relative to buffer's head
	unsigned int err_code;      // the HTTP status code corresponding to the error, if it can be specified (0: unset)
	int err_pos;                // position in the byte stream of the first error (H1 or H2)
	int err_state;              // state where the first error was met (H1 or H2)
};

#define HTX_FL_PARSING_ERROR     0x00000001 /* Set when a parsing error occurred */

enum htx_blk_type { HTX_BLK_DATA = 4, HTX_BLK_RAW_DATA = 7 };

struct htx_blk {
	uint32_t flags_addr;
	uint32_t info;
};

struct htx {
	uint32_t size;
	uint32_t data;
	uint32_t hdrs_data;
	int32_t tail;
	int32_t head;
	int32_t first;

	uint32_t tail_addr;
	uint32_t head_addr;
	uint32_t end_addr;

	uint32_t flags;  /* HTX_FL_* */
};

uint32_t htx_used_space(const struct htx *htx);
int htx_set_eom(struct htx *htx);
size_t buf_room_for_htx_data(const struct buffer *buf);
size_t h1_copy_msg_data(struct htx **dsthtx, struct buffer *srcbuf, size_t ofs,
			size_t count, size_t max, struct buffer *htxbuf,
			enum htx_blk_type type);
size_t h1_parse_full_contig_chunks(struct h1m *h1m, struct htx **dsthtx,
				   struct buffer *srcbuf, size_t ofs, size_t *max,
				   struct buffer *htxbuf);


/* src/http.c:33-162, verbatim */
const unsigned char http_char_classes[256] = {
	[  0] = HTTP_FLG_CTL,
	[  1] = HTTP_FLG_CTL,
	[  2] = HTTP_FLG_CTL,
	[  3] = HTTP_FLG_CTL,
	[  4] = HTTP_FLG_CTL,
	[  5] = HTTP_FLG_CTL,
	[  6] = HTTP_FLG_CTL,
	[  7] = HTTP_FLG_CTL,
	[  8] = HTTP_FLG_CTL,
	[  9] = HTTP_FLG_SPHT | HTTP_FLG_LWS | HTTP_FLG_SEP | HTTP_FLG_CTL,
	[ 10] = HTTP_FLG_CRLF | HTTP_FLG_LWS | HTTP_FLG_CTL,
	[ 11] = HTTP_FLG_CTL,
	[ 12] = HTTP_FLG_CTL,
	[ 13] = HTTP_FLG_CRLF | HTTP_FLG_LWS | HTTP_FLG_CTL,
	[ 14] = HTTP_FLG_CTL,
	[ 15] = HTTP_FLG_CTL,
	[ 16] = HTTP_FLG_CTL,
	[ 17] = HTTP_FLG_CTL,
	[ 18] = HTTP_FLG_CTL,
	[ 19] = HTTP_FLG_CTL,
	[ 20] = HTTP_FLG_CTL,
	[ 21] = HTTP_FLG_CTL,
	[ 22] = HTTP_FLG_CTL,
	[ 23] = HTTP_FLG_CTL,
	[ 24] = HTTP_FLG_CTL,
	[ 25] = HTTP_FLG_CTL,
	[ 26] = HTTP_FLG_CTL,
	[ 27] = HTTP_FLG_CTL,
	[ 28] = HTTP_FLG_CTL,
	[ 29] = HTTP_FLG_CTL,
	[ 30] = HTTP_FLG_CTL,
	[ 31] = HTTP_FLG_CTL,
	[' '] = HTTP_FLG_SPHT | HTTP_FLG_LWS | HTTP_FLG_SEP,
	['!'] = HTTP_FLG_TOK,
	['"'] = HTTP_FLG_SEP,
	['#'] = HTTP_FLG_TOK,
	['$'] = HTTP_FLG_TOK,
	['%'] = HTTP_FLG_TOK,
	['&'] = HTTP_FLG_TOK,
	[ 39] = HTTP_FLG_TOK,
	['('] = HTTP_FLG_SEP,
	[')'] = HTTP_FLG_SEP,
	['*'] = HTTP_FLG_TOK,
	['+'] = HTTP_FLG_TOK,
	[','] = HTTP_FLG_SEP,
	['-'] = HTTP_FLG_TOK,
	['.'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['/'] = HTTP_FLG_SEP | HTTP_FLG_VER,
	['0'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['1'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['2'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['3'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['4'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['5'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['6'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['7'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['8'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	['9'] = HTTP_FLG_TOK | HTTP_FLG_VER | HTTP_FLG_DIG,
	[':'] = HTTP_FLG_SEP,
	[';'] = HTTP_FLG_SEP,
	['<'] = HTTP_FLG_SEP,
	['='] = HTTP_FLG_SEP,
	['>'] = HTTP_FLG_SEP,
	['?'] = HTTP_FLG_SEP,
	['@'] = HTTP_FLG_SEP,
	['A'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['B'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['C'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['D'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['E'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['F'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['G'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['H'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['I'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['J'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['K'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['L'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['M'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['N'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['O'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['P'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['Q'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['R'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['S'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['T'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['U'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['V'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['W'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['X'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['Y'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['Z'] = HTTP_FLG_TOK | HTTP_FLG_VER,
	['['] = HTTP_FLG_SEP,
	[ 92] = HTTP_FLG_SEP,
	[']'] = HTTP_FLG_SEP,
	['^'] = HTTP_FLG_TOK,
	['_'] = HTTP_FLG_TOK,
	['`'] = HTTP_FLG_TOK,
	['a'] = HTTP_FLG_TOK,
	['b'] = HTTP_FLG_TOK,
	['c'] = HTTP_FLG_TOK,
	['d'] = HTTP_FLG_TOK,
	['e'] = HTTP_FLG_TOK,
	['f'] = HTTP_FLG_TOK,
	['g'] = HTTP_FLG_TOK,
	['h'] = HTTP_FLG_TOK,
	['i'] = HTTP_FLG_TOK,
	['j'] = HTTP_FLG_TOK,
	['k'] = HTTP_FLG_TOK,
	['l'] = HTTP_FLG_TOK,
	['m'] = HTTP_FLG_TOK,
	['n'] = HTTP_FLG_TOK,
	['o'] = HTTP_FLG_TOK,
	['p'] = HTTP_FLG_TOK,
	['q'] = HTTP_FLG_TOK,
	['r'] = HTTP_FLG_TOK,
	['s'] = HTTP_FLG_TOK,
	['t'] = HTTP_FLG_TOK,
	['u'] = HTTP_FLG_TOK,
	['v'] = HTTP_FLG_TOK,
	['w'] = HTTP_FLG_TOK,
	['x'] = HTTP_FLG_TOK,
	['y'] = HTTP_FLG_TOK,
	['z'] = HTTP_FLG_TOK,
	['{'] = HTTP_FLG_SEP,
	['|'] = HTTP_FLG_TOK,
	['}'] = HTTP_FLG_SEP,
	['~'] = HTTP_FLG_TOK,
	[127] = HTTP_FLG_CTL,
};

/* include/haproxy/intops.h:500-509, verbatim */
static inline int hex2i(int c)
{
	if ((unsigned char)(c -= '0') > 9) {
		if ((unsigned char)(c -= 'A' - '0') > 5 &&
			      (unsigned char)(c -= 'a' - 'A') > 5)
			c = -11;
		c += 10;
	}
	return c;
}

/* include/haproxy/buf.h:78-81, verbatim */
static inline char *b_orig(const struct buffer *b)
{
	return b->area;
}

/* include/haproxy/buf.h:92-95, verbatim */
static inline char *b_wrap(const struct buffer *b)
{
	return b->area + b->size;
}

/* include/haproxy/buf.h:98-101, verbatim */
static inline size_t b_data(const struct buffer *b)
{
	return b->data;
}

/* include/haproxy/buf.h:172-175, verbatim */
static inline size_t __b_peek_ofs(const struct buffer *b, size_t ofs)
{
	return b->head + ofs;
}

/* include/haproxy/buf.h:177-180, verbatim */
static inline char *__b_peek(const struct buffer *b, size_t ofs)
{
	return b_orig(b) + __b_peek_ofs(b, ofs);
}

/* include/haproxy/buf.h:182-191, verbatim */
static inline size_t b_peek_ofs(const struct buffer *b, size_t ofs)
{
	size_t ret = __b_peek_ofs(b, ofs);

	if (likely(!__builtin_constant_p(ofs) || ofs))
		if (ret >= b->size)
			ret -= b->size;

	return ret;
}

/* include/haproxy/buf.h:193-196, verbatim */
static inline char *b_peek(const struct buffer *b, size_t ofs)
{
	return b_orig(b) + b_peek_ofs(b, ofs);
}

/* include/haproxy/h1.h:223-250, verbatim */
static inline int h1_skip_chunk_crlf(const struct buffer *buf, int start, int stop)
{
	const char *ptr = b_peek(buf, start);
	int bytes = 1;

	if (stop <= start)
		return 0;

	if (unlikely(*ptr != '\r')) // negative position to stop
		return ptr - __b_peek(buf, stop);

	/* NB: we'll check data availability at the end. It's not a
	 * problem because whatever we match first will be checked
	 * against the correct length.
	 */
	bytes++;
	ptr++;
	if (ptr >= b_wrap(buf))
		ptr = b_orig(buf);

	if (bytes > stop - start)
		return 0;

	if (*ptr != '\n') // negative position to stop
		return ptr - __b_peek(buf, stop);

	return bytes;
}

/* include/haproxy/h1.h:275-408, verbatim */
static forceinline ssize_t h1_parse_chunk_ext(const char *end, ssize_t ridx)
{
	int quote = 0;
	int equal = 0;
	int bws = 0;

	while (1) {
		if (likely(end[ridx] == '\r')) {
			/* CR, the CRLF is checked by the caller */
			if (unlikely(bws || equal || quote)) {
				/* BWS or equal or quote before the end */
				return -ridx;
			}
			return ridx;
		}
		else if (likely(end[ridx] == ';')) {
			int backslash = 0;
			int token = 0;

			/* chunk extension, ends at next CRLF */
			if (!++ridx)
				return 0;

			/* skip second BWS (before name) */
			bws = 0;
			while (unlikely(HTTP_IS_SPHT(end[ridx]))) {
				bws = 1;
				if (!++ridx)
					return 0;
			}

			/* token */
			token = 0;
			while (HTTP_IS_TOKEN(end[ridx])) {
				token = 1;
				if (!++ridx)
					return 0;
			}

			if (!token) // empty name
				return -ridx;

			/* BWS before '=' */
			bws = 0;
			while (unlikely(HTTP_IS_SPHT(end[ridx]))) {
				bws = 1;
				if (!++ridx)
					return 0;
			}

			/* if not '=', must be another ext or CR. Pending
			 * bws will be handled there.
			 */
			if (end[ridx] != '=')
				continue;

			if (!++ridx)
				return 0;

			/* We have a value; it must be a non-empty token
			 * or quoted string after BWS.
			 */
			equal = 1;

			/* BWS after '=' */
			bws = 0;
			while (unlikely(HTTP_IS_SPHT(end[ridx]))) {
				bws = 1;
				if (!++ridx)
					return 0;
			}

			if (HTTP_IS_TOKEN(end[ridx])) {
				token = 1;
				bws = equal = 0;
				do {
					if (!++ridx)
						return 0;
				} while (HTTP_IS_TOKEN(end[ridx]));

				/* we have a token, the rest will be validated
				 * with the next ext or the CR. bws is zero in
				 * this case.
				 */
				equal = 0;
				continue;
			}

			/* not a token ? must be a quoted string then */
			if (end[ridx] != '"')
				return -ridx;

			if (!++ridx)
				return 0;

			quote = 1;
			bws = 0;
			while (!HTTP_IS_CTL(end[ridx]) || HTTP_IS_SPHT(end[ridx])) {
				if (backslash)
					backslash = 0; // escaped char
				else if (end[ridx] == '"') { // end of quoted-pair
					quote = 0;
					if (!++ridx)
						return 0;
					break;
				}
				else if (quote && end[ridx] == '\\')
					backslash = 1;
				if (!++ridx)
					return 0;
			}

			/* closing quote met, here we must have CR, BWS or ';',
			 * ready for another run.
			 */
			equal = 0;
			continue;
		}
		else if (unlikely(HTTP_IS_SPHT(end[ridx]))) {
			/* Skip spaces; they're only allowed before the ';' */
			bws = 1;
			do {
				if (!++ridx)
					return 0;
			} while (HTTP_IS_SPHT(end[ridx]));
		}
		else {
			/* all other characters are unexpected, especially LF alone */
			return -ridx;
		}
	}
}

/* include/haproxy/h1.h:427-508, verbatim */
/* Goto-free copy (not upstream): the code between "restart:" and
 * "need_more:" of h1_parse_chunk_size, with each jump turned into a return:
 *   goto need_more -> return 0;
 *   goto error     -> *pridx = ridx; return -1;
 *   the success path -> *pridx = ridx; *pchunk = chunk; return 1;
 */
static inline int h1_chunk_size_line(const char *end, ssize_t avail, ssize_t *pridx, uint64_t *pchunk)
{
	ssize_t ridx;
	uint64_t chunk;

	ridx = -avail;
	chunk = 0;

	/* The chunk size is in the following form, though we are only
	 * interested in the size and CRLF :
	 *    1*HEXDIGIT *[ BWS ';' extensions ] CRLF
	 */
	while (1) {
		int c;

		if (!ridx)
			return 0;
		c = hex2i(end[ridx]);
		if (c < 0) /* not a hex digit anymore */
			break;
		chunk = (chunk << 4) + c;
		if (unlikely(chunk & 0xF0000000000000ULL)) {
			/* Don't get more than 13 hexa-digit (2^52 - 1) to never fed possibly
			 * bogus values from languages that use floats for their integers
			 */
			*pridx = ridx;
			return -1;
		}
		++ridx;
	}

	/* empty size not allowed */
	if (unlikely(ridx == -avail)) {
		*pridx = ridx;
		return -1;
	}

	/* Anything but a CR must be chunk extensions */
	if (unlikely(end[ridx] != '\r')) {
		ssize_t ext = h1_parse_chunk_ext(end, ridx);

		if (!ext)
			return 0;
		if (ext > 0) {
			ridx = -ext;
			*pridx = ridx;
			return -1;
		}
		ridx = ext;
	}

	/* we now have a CR, it must be followed by a LF */
	if (!++ridx)
		return 0;
	if (end[ridx] != '\n') {
		*pridx = ridx;
		return -1;
	}
	++ridx;

	*pridx = ridx;
	*pchunk = chunk;
	return 1;
}

/* Goto-free copy of h1_parse_chunk_size: "restart:" is the head of the loop;
 * the helper's outcome selects the success path, "error:" or "need_more:".
 */
static inline int h1_parse_chunk_size(struct buffer *buf, int start, int stop, uint64_t *res)
{
	const char *end;
	ssize_t ridx, avail;
	uint64_t chunk;
	int wraps;
	int st;

	while (1) {
		/* <avail> contiguous bytes are present before <end> */
		avail = stop - start;
		wraps = avail > b_wrap(buf) - b_peek(buf, start);
		if (wraps)
			avail = b_wrap(buf) - b_peek(buf, start);
		end = b_peek(buf, start) + avail;

		st = h1_chunk_size_line(end, avail, &ridx, &chunk);
		if (st > 0) {
			/* OK we found our CRLF and now end[ridx] is the next byte */
			*res = chunk;
			return avail + ridx;
		}
		if (st < 0) {
			/* error: */
			*res = 0; // just to stop gcc's -Wuninitialized warning :-(
			/* position relative to <stop>: bytes left from the faulty char */
			return ridx - (stop - start - avail);
		}
		/* need_more: */
		if (!wraps)
			return 0;
		/* the line crosses the buffer's end, realign and retry */
		b_slow_realign_ofs(buf, trash.area, 0);
	}
}

/* src/h1_htx.c:631-704, verbatim */
/* Goto-free copy (not upstream) of h1_parse_chunk: the switch on h1m->state,
 * its fall-through and "goto new_chunk" become a variable <step> that names
 * the part to run next (2: H1_MSG_DATA, 1: H1_MSG_CHUNK_CRLF, 0: leave the
 * switch); each "break" that leaves the switch leaves its part.
 */
static size_t h1_parse_chunk(struct h1m *h1m, struct htx **dsthtx,
			     struct buffer *srcbuf, size_t ofs, size_t *max,
			     struct buffer *htxbuf)
{
	uint64_t chksz;
	size_t sz, used, lmax, total = 0;
	int ret = 0;
	int step;

	lmax = *max;
	if (h1m->state == H1_MSG_DATA)
		step = 2;
	else if (h1m->state == H1_MSG_CHUNK_CRLF)
		step = 1;
	else if (h1m->state == H1_MSG_CHUNK_SIZE) {
		step = 0;
		ret = h1_parse_chunk_size(srcbuf, ofs, b_data(srcbuf), &chksz);
		if (ret > 0) {
			h1m->state = ((!chksz) ? H1_MSG_TRAILERS : H1_MSG_DATA);
			h1m->curr_len  = chksz;
			h1m->body_len += chksz;
			ofs += ret;
			total += ret;

			if (h1m->curr_len) {
				h1m->state = H1_MSG_DATA;
				step = 2;
			}
			else
				h1m->state = H1_MSG_TRAILERS;
		}
	}
	else {
		/* unexpected */
		step = 0;
		ret = -1;
	}

	if (step == 2) {
		step = 0;
		used = htx_used_space(*dsthtx);
		if (!(b_data(srcbuf) == ofs || lmax <= sizeof(struct htx_blk))) {
			sz =  b_data(srcbuf) - ofs;
			if (unlikely(sz > h1m->curr_len))
				sz = h1m->curr_len;
			sz = h1_copy_msg_data(dsthtx, srcbuf, ofs, sz, lmax, htxbuf, HTX_BLK_DATA);
			lmax -= htx_used_space(*dsthtx) - used;
			ofs += sz;
			total += sz;
			h1m->curr_len -= sz;
			if (!h1m->curr_len) {
				h1m->state = H1_MSG_CHUNK_CRLF;
				step = 1;
			}
		}
	}

	if (step == 1) {
		ret = h1_skip_chunk_crlf(srcbuf, ofs, b_data(srcbuf));
		if (ret > 0) {
			ofs += ret;
			total += ret;

			/* Don't parse next chunk to try to handle contiguous chunks if possible */
			h1m->state = H1_MSG_CHUNK_SIZE;
		}
	}

	if (ret < 0) {
		(*dsthtx)->flags |= HTX_FL_PARSING_ERROR;
		h1m->err_state = h1m->state;
		h1m->err_pos = ofs;
		total = 0;
	}

	*max = lmax;
	return total;
}

/* src/h1_htx.c:894-940, verbatim */
static size_t h1_parse_msg_chunks(struct h1m *h1m, struct htx **dsthtx,
			 struct buffer *srcbuf, size_t ofs, size_t max,
			 struct buffer *htxbuf)
{
	size_t ret, total = 0;

	while (ofs < b_data(srcbuf)) {
		ret = 0;

		/* First parse full contiguous chunks. It is only possible if we
		 * are waiting for the next chunk size.
		 */
		if (h1m->state == H1_MSG_CHUNK_SIZE) {
			ret = h1_parse_full_contig_chunks(h1m, dsthtx, srcbuf, ofs, &max, htxbuf);
			/* exit on error */
			if (!ret && (*dsthtx)->flags & HTX_FL_PARSING_ERROR) {
				total = 0;
				break;
			}
			/* or let a chance to parse remaining data */
			total += ret;
			ofs   += ret;
			ret = 0;
		}

		/* If some data remains, try to parse it using the generic
		 * function handling incomplete chunks and split chunks
		 * because of a wrapping buffer.
		 */
		if (h1m->state < H1_MSG_TRAILERS && ofs < b_data(srcbuf)) {
			ret = h1_parse_chunk(h1m, dsthtx, srcbuf, ofs, &max, htxbuf);
			total += ret;
			ofs   += ret;
		}

		/* nothing more was parsed or parsing was stopped on incomplete
		 * chunk, we can exit, handling parsing error if necessary.
		 */
		if (!ret || h1m->state != H1_MSG_CHUNK_SIZE) {
			if ((*dsthtx)->flags & HTX_FL_PARSING_ERROR)
				total = 0;
			break;
		}
	}

	return total;
}

/* src/h1_htx.c:947-1008, verbatim */
size_t h1_parse_msg_data(struct h1m *h1m, struct htx **dsthtx,
			 struct buffer *srcbuf, size_t ofs, size_t max,
			 struct buffer *htxbuf)
{
	size_t sz, total = 0;

	if (b_data(srcbuf) == ofs)
		return 0;

	if (h1m->flags & H1_MF_CLEN) {
		/* content-length: read only h2m->body_len */
		sz = b_data(srcbuf) - ofs;
		if (unlikely(sz > h1m->curr_len))
			sz = h1m->curr_len;
		sz = h1_copy_msg_data(dsthtx, srcbuf, ofs, sz, max, htxbuf, HTX_BLK_DATA);
		h1m->curr_len -= sz;
		total += sz;
		if (!h1m->curr_len) {
			h1m->state = H1_MSG_DONE;
			htx_set_eom(*dsthtx);
		}
	}
	else if (h1m->flags & H1_MF_CHNK) {
		/* te:chunked : parse chunks */
		sz = h1_parse_msg_chunks(h1m, dsthtx, srcbuf, ofs, max, htxbuf);

		/* Incomplete chunk-size line. If the input buffer only
		 * contains it and is full, which is detected by it being full
		 * and the offset to be zero, it's an error because the line is
		 * too large to be handled by the parser. Report a parsing
		 * error rather than retrying forever on the same data.
		 */
		if (!sz && !ofs && h1m->state == H1_MSG_CHUNK_SIZE &&
		    !buf_room_for_htx_data(srcbuf)) {
			(*dsthtx)->flags |= HTX_FL_PARSING_ERROR;
			h1m->err_state = h1m->state;
			h1m->err_pos = ofs;
			return 0;
		}
		total += sz;
	}
	else if (h1m->flags & H1_MF_XFER_LEN) {
		/* XFER_LEN is set but not CLEN nor CHNK, it means there is no
		 * body. Switch the message in DONE state
		 */
		h1m->state = H1_MSG_DONE;
		htx_set_eom(*dsthtx);
	}
	else {
		/* no content length, read till SHUTW. In TUNNEL state, these
		 * data are tunneled data. They must not be mixed with HTTP
		 * data, so a dedicated block type is used for them.
		 */
		sz = b_data(srcbuf) - ofs;
		sz = h1_copy_msg_data(dsthtx, srcbuf, ofs, sz, max, htxbuf,
				      (h1m->state == H1_MSG_TUNNEL ? HTX_BLK_RAW_DATA : HTX_BLK_DATA));
		total += sz;
		h1m->body_len += sz;
	}

	return total;
}

/* Epilogue (not upstream): the definitions above are static inline and never
 * called in this file, so clightgen would drop them.  Taking their addresses
 * here keeps them in the Clight program; it does not change their code. */
int (*const hap_keep_parse_chunk_size)(struct buffer *, int, int, uint64_t *) = h1_parse_chunk_size;
int (*const hap_keep_skip_chunk_crlf)(const struct buffer *, int, int) = h1_skip_chunk_crlf;
ssize_t (*const hap_keep_parse_chunk_ext)(const char *, ssize_t) = h1_parse_chunk_ext;
