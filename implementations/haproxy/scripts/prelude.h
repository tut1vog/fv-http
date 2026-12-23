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

