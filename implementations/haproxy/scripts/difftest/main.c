/* Differential test: original (with goto) vs goto-free copy.
 * Usage: difftest N SEED   (exit 1 on the first mismatch)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef long ssize_t;
struct buffer { size_t size; char *area; size_t data; size_t head; };
int size_O(struct buffer *, int, int, uint64_t *);
int size_N(struct buffer *, int, int, uint64_t *);
ssize_t ext_O(const char *, ssize_t);
ssize_t ext_N(const char *, ssize_t);

/* The structures of scripts/prelude.h, for h1_parse_chunk. */
struct h1m { unsigned char state; uint32_t flags; uint64_t curr_len, body_len; uint32_t next; unsigned int err_code; int err_pos, err_state; };
struct htx { uint32_t size, data, hdrs_data; int32_t tail, head, first; uint32_t tail_addr, head_addr, end_addr, flags; };
size_t chunk_O(struct h1m *, struct htx **, struct buffer *, size_t, size_t *);
size_t chunk_N(struct h1m *, struct htx **, struct buffer *, size_t, size_t *);

/* The functions of HTX that h1_parse_chunk calls, as a sink: [data] counts
 * the octets of the message and 8 for a block, [sink] holds the payload. */
static char sink[128];
static size_t nsink;
uint32_t htx_used_space(const struct htx *htx) { return htx->data; }
int htx_set_eom(struct htx *htx) { (void)htx; return 1; }
size_t buf_room_for_htx_data(const struct buffer *b) { (void)b; return 0; }
size_t h1_copy_msg_data(struct htx **dst, struct buffer *b, size_t ofs, size_t count, size_t max, struct buffer *htxbuf, int type)
{
	size_t k = max > 8 ? max - 8 : 0;
	(void)htxbuf; (void)type;
	if (k > count) k = count;
	for (size_t i = 0; i < k; i++) sink[nsink++] = b->area[(b->head + ofs + i) % b->size];
	(*dst)->data += k + 8;
	return k;
}
size_t h1_parse_full_contig_chunks(struct h1m *h1m, struct htx **dst, struct buffer *b, size_t ofs, size_t *max, struct buffer *htxbuf)
{ (void)h1m; (void)dst; (void)b; (void)ofs; (void)max; (void)htxbuf; return 0; }

static char trash_area[4096];
struct buffer trash = { 4096, trash_area, 0, 0 };

/* src/buf.c's b_slow_realign_ofs, restated on logical contents. */
void b_slow_realign_ofs(struct buffer *b, char *swap, size_t ofs)
{
	for (size_t i = 0; i < b->data; i++)
		swap[i] = b->area[(b->head + i) % b->size];
	for (size_t i = 0; i < b->data; i++)
		b->area[(ofs + i) % b->size] = swap[i];
	b->head = ofs;
}

static const char alpha[] = "0123456789abcdefABCDEFgGxz;;;===\"\"\\  \t\r\r\n\n!#~,()@\x01\x7f\x80\xff\x0b";
static unsigned char pick(void)
{
	int r = rand() % 100;
	if (r < 35) return "0123456789abcdefABCDEF"[rand() % 22];
	if (r < 97) return alpha[rand() % (sizeof(alpha) - 1)];
	return rand() & 0xff;
}

static void logical(const struct buffer *b, char *out)
{
	for (size_t i = 0; i < b->data; i++)
		out[i] = b->area[(b->head + i) % b->size];
}

/* h1_parse_chunk from a random state, with a chunk of the state's part
 * often well formed.  Every field of the parser, the HTX counters, the
 * payload, the room left and the buffer are compared. */
static long parts[4];
static int chunk_case(long it)
{
	size_t size = 1 + rand() % 40;
	char a1[64], a2[64], s1[128], s2[128];
	struct buffer b1 = { size, a1, rand() % (size + 1), rand() % size }, b2;
	static const unsigned char states[] = { 26, 26, 27, 27, 28, 29, 25 };
	struct h1m m1, m2;
	struct htx x1, x2, *p1 = &x1, *p2 = &x2;
	size_t ofs, mx1 = rand() % 60, mx2 = mx1, r1, r2, n1;

	memset(&m1, 0, sizeof m1); memset(&x1, 0, sizeof x1);
	m1.state = states[rand() % 7];
	m1.curr_len = m1.state == 27 ? 1 + rand() % 12 : 0;
	if (rand() % 50 == 0) m1.curr_len = 0;
	m1.body_len = rand(); m1.flags = 2; m1.err_pos = -1; m1.err_state = 0;
	for (size_t i = 0; i < size; i++) a1[i] = pick();
	ofs = rand() % (b1.data + 1);
	if (rand() % 3) {
		char f[40]; size_t L = 0, d = m1.curr_len;
		if (m1.state == 26) { d = rand() % 8; f[L++] = '0' + d; if (rand() % 3 == 0) { f[L++] = ';'; f[L++] = 'x'; } f[L++] = '\r'; f[L++] = '\n'; }
		for (size_t i = 0; i < d; i++) f[L++] = 'a' + i;
		if (m1.state != 26 || d) { f[L++] = '\r'; f[L++] = '\n'; }
		for (size_t i = 0; i < L && ofs + i < b1.data; i++) a1[(b1.head + ofs + i) % size] = f[i];
	}
	memcpy(a2, a1, size); b2 = b1; b2.area = a2; m2 = m1; x2 = x1;
	memset(sink, 0, sizeof sink); nsink = 0;
	r1 = chunk_O(&m1, &p1, &b1, ofs, &mx1); memcpy(s1, sink, sizeof sink); n1 = nsink;
	memset(sink, 0, sizeof sink); nsink = 0;
	r2 = chunk_N(&m2, &p2, &b2, ofs, &mx2); memcpy(s2, sink, sizeof sink);
	parts[x1.flags & 1 ? 3 : m1.state == 26 ? 0 : m1.state == 27 ? 1 : 2]++;
	if (r1 != r2 || mx1 != mx2 || n1 != nsink || memcmp(s1, s2, sizeof s1) || memcmp(a1, a2, size) ||
	    b1.head != b2.head || b1.data != b2.data || m1.state != m2.state || m1.flags != m2.flags ||
	    m1.curr_len != m2.curr_len || m1.body_len != m2.body_len || m1.next != m2.next || m1.err_code != m2.err_code ||
	    m1.err_pos != m2.err_pos || m1.err_state != m2.err_state || memcmp(&x1, &x2, sizeof x1)) {
		printf("MISMATCH chunk it=%ld: %zu/%zu state %d/%d\n", it, r1, r2, m1.state, m2.state);
		return 1;
	}
	return 0;
}

int main(int argc, char **argv)
{
	long n = atol(argv[1]);
	srand(atoi(argv[2]));
	long wraps = 0, oks = 0, errs = 0, mores = 0;
	for (long it = 0; it < n; it++) {
		size_t size = 1 + rand() % 40;
		char area1[64], area2[64], l1[64], l2[64];
		struct buffer b1 = { size, area1, rand() % (size + 1), rand() % size };
		for (size_t i = 0; i < size; i++) area1[i] = pick();
		/* sometimes a well-formed line */
		if (rand() % 3 == 0) {
			const char *forms[] = { "1a\r\n", "0\r\n", "3;x=y\r\n", "f ;a=\"b\\\"c\"\r\n",
			    "10000000000000\r\n", "fffffffffffff\r\n", "2;a;b=c \r\n", "1;a =  b ; c\r\n", "a\n" };
			const char *f = forms[rand() % 9];
			size_t L = strlen(f);
			if (L <= size) { b1.data = L + rand() % (size - L + 1); for (size_t i = 0; i < L; i++) area1[(b1.head + i) % size] = f[i]; }
		}
		memcpy(area2, area1, size);
		struct buffer b2 = b1; b2.area = area2;
		int start = b1.data ? rand() % (b1.data + 1) : 0;
		int stop = start + (b1.data - start ? rand() % (b1.data - start + 1) : 0);
		if (rand() % 2) stop = b1.data;
		uint64_t r1 = 7, r2 = 7;
		int x1 = size_O(&b1, start, stop, &r1);
		int x2 = size_N(&b2, start, stop, &r2);
		logical(&b1, l1); logical(&b2, l2);
		if ((b1.head + start) % size + (stop - start) > size) wraps++;
		if (x1 > 0) oks++; else if (x1 < 0) errs++; else mores++;
		if (x1 != x2 || r1 != r2 || b1.head != b2.head || b1.data != b2.data ||
		    memcmp(l1, l2, b1.data) || (b1.head == 0 && memcmp(area1, area2, size))) {
			printf("MISMATCH size it=%ld: %d/%d res %llu/%llu\n", it, x1, x2,
			       (unsigned long long)r1, (unsigned long long)r2);
			return 1;
		}
		/* the extension scanner alone, on contiguous memory */
		char ebuf[40]; size_t k = 1 + rand() % 30;
		for (size_t i = 0; i < k; i++) ebuf[i] = pick();
		if (ebuf[0] == '\r') ebuf[0] = ';';
		ssize_t e1 = ext_O(ebuf + k, -(ssize_t)k), e2 = ext_N(ebuf + k, -(ssize_t)k);
		if (e1 != e2) { printf("MISMATCH ext it=%ld: %ld/%ld\n", it, e1, e2); return 1; }
		if (chunk_case(it)) return 1;
	}
	printf("%ld cases, 0 mismatches (accepted %ld, rejected %ld, need more %ld; %ld lines crossing the wrap)\n",
	       n, oks, errs, mores, wraps);
	printf("h1_parse_chunk: 0 mismatches (left at a size line %ld, in data %ld, elsewhere %ld, error %ld)\n",
	       parts[0], parts[1], parts[2], parts[3]);
	return 0;
}
