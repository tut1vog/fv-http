/* HAND-WRITTEN (not generated): ngx_hash_find from nginx-1.30.6
 * src/core/ngx_hash.c, restructured for VST, which cannot verify `goto`.
 *
 * Differences from the original, and nothing else:
 *   1. `if (len != (size_t) elt->len) goto next;`  became  `if (len == (size_t) elt->len) { ... }`
 *   2. `if (name[i] != elt->name[i]) goto next;`    became  `break;` plus `if (i == len)` before the return
 *   3. the `next:` label is gone; the `#if 0` debug block is dropped.
 * scripts/hash_find_difftest.sh compares this function with the verbatim original.
 *
 * Shim (LP64, as in ngx_config.h / ngx_hash.h):
 *   - ngx_hash_elt_t keeps nginx's `u_char name[1]` (struct hack); struct tags added.
 *   - ngx_align_ptr(p, sizeof(void *)) calls ngx_align_ptr8, which is specified, not verified:
 *     CompCert gives no meaning to `&` on a pointer cast to an integer. */
typedef unsigned long   size_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef unsigned short  u_short;
typedef uintptr_t       ngx_uint_t;
#define NULL            ((void *) 0)

typedef struct ngx_hash_elt_s {
    void             *value;
    u_short           len;
    u_char            name[1];
} ngx_hash_elt_t;

typedef struct ngx_hash_s {
    ngx_hash_elt_t  **buckets;
    ngx_uint_t        size;
} ngx_hash_t;

u_char *ngx_align_ptr8(u_char *p);
#define ngx_align_ptr(p, a)  ngx_align_ptr8((u_char *) (p))

void *
ngx_hash_find(ngx_hash_t *hash, ngx_uint_t key, u_char *name, size_t len)
{
    ngx_uint_t       i;
    ngx_hash_elt_t  *elt;

    elt = hash->buckets[key % hash->size];

    if (elt == NULL) {
        return NULL;
    }

    while (elt->value) {
        if (len == (size_t) elt->len) {

            for (i = 0; i < len; i++) {
                if (name[i] != elt->name[i]) {
                    break;
                }
            }

            if (i == len) {
                return elt->value;
            }
        }

        elt = (ngx_hash_elt_t *) ngx_align_ptr(&elt->name[0] + elt->len,
                                               sizeof(void *));
        continue;
    }

    return NULL;
}
