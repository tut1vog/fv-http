/* Differential test of http_parse_cont_len_header: original (with goto and
 * the struct copy) vs the goto-free copy.  Each value sits in a malloc'd
 * block of exactly its length, so ASan catches any read past it.
 * Usage: difftest_clen N SEED   (exit 1 on the first mismatch)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct ist { char *ptr; size_t len; };
int clen_O(struct ist *, unsigned long long *, int);
int clen_N(struct ist *, unsigned long long *, int);

static const char *pieces[] = {
	"0", "1", "9", "00", "01", "10", "42", "007", " ", "\t", "\r", "\n", ",", ", ",
	"18446744073709551615", "18446744073709551616", "1844674407370955161",
	"18446744073709551620", "99999999999999999999", "a", "+", "-", "x", "\x01", "\xff",
};

int main(int argc, char **argv)
{
	long n = argc > 1 ? atol(argv[1]) : 1000000;
	srand(argc > 2 ? atoi(argv[2]) : 1);
	for (long t = 0; t < n; t++) {
		char tmp[256];
		size_t len = 0;
		int k = rand() % 7;
		for (int i = 0; i < k; i++) {
			const char *p = pieces[rand() % (sizeof(pieces) / sizeof(*pieces))];
			size_t l = strlen(p);
			if (len + l > sizeof(tmp)) break;
			memcpy(tmp + len, p, l); len += l;
		}
		char *buf = malloc(len ? len : 1);
		memcpy(buf, tmp, len);
		int nf = rand() % 2;
		unsigned long long prev = rand() % 3 ? (unsigned long long)(rand() % 50) : ~0ULL;
		struct ist vo = { buf, len }, vn = { buf, len };
		unsigned long long bo = prev, bn = prev;
		int ro = clen_O(&vo, &bo, nf), rn = clen_N(&vn, &bn, nf);
		if (ro != rn || vo.ptr != vn.ptr || vo.len != vn.len || bo != bn) {
			printf("MISMATCH case %ld: \"%.*s\" nf=%d: %d/%d\n", t, (int)len, tmp, nf, ro, rn);
			free(buf);
			return 1;
		}
		free(buf);
	}
	printf("difftest_clen: %ld cases, 0 mismatches\n", n);
	return 0;
}
