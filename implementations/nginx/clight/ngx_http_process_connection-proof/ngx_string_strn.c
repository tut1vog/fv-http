/* HAND-WRITTEN (not generated): ngx_strstrn and ngx_strcasestrn from
 * nginx-1.31.10 src/core/ngx_string.c:731-775, verbatim, with an LP64 shim
 * for VST:
 *   - the typedefs of ngx_config.h / ngx_core.h (LP64);
 *   - ngx_strncmp(s1, s2, n) is the macro of ngx_string.h:53,
 *     strncmp((const char *) s1, (const char *) s2, n), written out here as
 *     the macro expands;
 *   - strncmp and ngx_strncasecmp are declared, not defined (specified,
 *     not verified).
 * The bodies are byte for byte those of the release (checked by
 * scripts/header_handlers_difftest.sh, which also runs them against the
 * release's under ASan and UBSan). */
typedef unsigned long   size_t;
typedef long            intptr_t;
typedef unsigned long   uintptr_t;
typedef unsigned char   u_char;
typedef intptr_t        ngx_int_t;
typedef uintptr_t       ngx_uint_t;

#define NULL            ((void *) 0)

int strncmp(const char *s1, const char *s2, size_t n);
ngx_int_t ngx_strncasecmp(u_char *s1, u_char *s2, size_t n);

#define ngx_strncmp(s1, s2, n)  strncmp((const char *) s1, (const char *) s2, n)


u_char *
ngx_strstrn(u_char *s1, char *s2, size_t n)
{
    u_char  c1, c2;

    c2 = *(u_char *) s2++;

    do {
        do {
            c1 = *s1++;

            if (c1 == 0) {
                return NULL;
            }

        } while (c1 != c2);

    } while (ngx_strncmp(s1, (u_char *) s2, n) != 0);

    return --s1;
}


u_char *
ngx_strcasestrn(u_char *s1, char *s2, size_t n)
{
    ngx_uint_t  c1, c2;

    c2 = (ngx_uint_t) *s2++;
    c2 = (c2 >= 'A' && c2 <= 'Z') ? (c2 | 0x20) : c2;

    do {
        do {
            c1 = (ngx_uint_t) *s1++;

            if (c1 == 0) {
                return NULL;
            }

            c1 = (c1 >= 'A' && c1 <= 'Z') ? (c1 | 0x20) : c1;

        } while (c1 != c2);

    } while (ngx_strncasecmp(s1, (u_char *) s2, n) != 0);

    return --s1;
}
