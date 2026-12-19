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
	}
	printf("%ld cases, 0 mismatches (accepted %ld, rejected %ld, need more %ld; %ld lines crossing the wrap)\n",
	       n, oks, errs, mores, wraps);
	return 0;
}
