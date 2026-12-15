/* Curl_verify_header from curl 8.24.0, lib/http.c:3697-3725 (tag
 * curl-8_24_0, commit e84766b6; sha256 of http.c
 * 75db5b8be11640c69d312171e9a2a836cd54365caed09263e00d63d6143dd2eb).
 * The function body is copied verbatim.  Around it:
 *  - struct Curl_easy and struct SingleRequest are cut down to the one
 *    field the function reads (data->req.headerline, an int as in
 *    lib/request.h:94);
 *  - failf only writes to the error buffer and the verbose log; here it
 *    does nothing;
 *  - CURLE_OK is 0 and CURLE_WEIRD_SERVER_REPLY is 8 (include/curl/curl.h);
 *  - memchr is the C library's; a plain loop with the C standard's
 *    meaning for the three bytes it is called with (NUL, CR and ':', all
 *    below 0x80, so comparing as char or as unsigned char is the same) is
 *    given here, and its proof is part of verif_verify_header.v.
 *
 * Copyright (C) Daniel Stenberg, <daniel@haxx.se>, et al.
 * SPDX-License-Identifier: curl
 */

#include <stddef.h>

typedef int CURLcode;
#define CURLE_OK 0
#define CURLE_WEIRD_SERVER_REPLY 8

struct SingleRequest { int headerline; };
struct Curl_easy { struct SingleRequest req; };

#define failf(data, msg) do { } while(0)

void *memchr(const void *s, int c, size_t n)
{
  const char *p = (const char *)s;
  size_t i;
  for(i = 0; i < n; i++) {
    if(p[i] == (char)c)
      return (void *)(p + i);
  }
  return NULL;
}

CURLcode Curl_verify_header(struct Curl_easy *data,
                            const char *hd, size_t hdlen)
{
  struct SingleRequest *k = &data->req;
  const char *nul = memchr(hd, '\0', hdlen);
  const char *cr = memchr(hd, '\r', nul ? (size_t)(nul - hd) : hdlen);
  /* CR may only precede the LF, nothing else */
  if(cr && ((size_t)(cr - hd) < hdlen - 2)) {
    failf(data, "Carriage return found in header");
    return CURLE_WEIRD_SERVER_REPLY;
  }
  if(nul) {
    /* this is bad, bail out */
    failf(data, "NUL byte in header");
    return CURLE_WEIRD_SERVER_REPLY;
  }
  if(k->headerline < 2)
    /* the first "header" is the status-line and it has no colon */
    return CURLE_OK;
  if(((hd[0] == ' ') || (hd[0] == '\t')) && k->headerline > 2)
    /* line folding, cannot happen on line 2 */
    ;
  else if(!memchr(hd, ':', hdlen)) {
    /* this is bad, bail out */
    failf(data, "Header without colon");
    return CURLE_WEIRD_SERVER_REPLY;
  }
  return CURLE_OK;
}
