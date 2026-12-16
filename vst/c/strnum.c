/* str_num_base and the helpers the HTTP/1 reader calls around it, from
 * curl 8.24.0 lib/curlx/strparse.c (tag curl-8_24_0, commit e84766b6):
 * str_num_base (161-216), curlx_str_number (220-223), curlx_str_hex
 * (228-231), curlx_str_numblanks (245-249), curlx_str_single (143-150),
 * curlx_str_newline (254-262) and curlx_str_passblanks (335-339), with
 * the declarations they use from strparse.h, curl_ctype.h and
 * curl_setup.h.  Function bodies and the table are copied
 * verbatim; DEBUGASSERT is compiled out, as in a release build, and
 * curl_off_t is a 64-bit long long as on every 64-bit target.
 *
 * Copyright (C) Daniel Stenberg, <daniel@haxx.se>, et al.
 * SPDX-License-Identifier: curl
 */

typedef long long curl_off_t;
#define CURL_OFF_T_MAX 0x7FFFFFFFFFFFFFFF

#define ISBLANK(x)  (((x) == ' ') || ((x) == '\t'))
#define ISNEWLINE(x)    (((x) == '\n') || (x) == '\r')

#define DEBUGASSERT(x) do { } while(0)
#define STRE_OK       0
#define STRE_BYTE     5
#define STRE_NEWLINE  6
#define STRE_OVERFLOW 7
#define STRE_NO_NUM   8

#define curlx_hexval(x) (unsigned char)(curlx_hexasciitable[(x) - '0'] & 0x0f)

#define valid_digit(x, m) \
  (((x) >= '0') && ((x) <= (m)) && curlx_hexasciitable[(x) - '0'])

/* We use 16 for the zero index (and the necessary bitwise AND in the loop)
   to be able to have a non-zero value there to make valid_digit() able to
   use the info */
const unsigned char curlx_hexasciitable[] = {
  16, 1, 2, 3, 4, 5, 6, 7, 8, 9, /* 0x30: 0 - 9 */
  0, 0, 0, 0, 0, 0, 0,
  10, 11, 12, 13, 14, 15,        /* 0x41: A - F */
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  10, 11, 12, 13, 14, 15         /* 0x61: a - f */
};

/* no support for 0x prefix nor leading spaces */
static int str_num_base(const char **linep, curl_off_t *nump, curl_off_t max,
                        int base) /* 8, 10 or 16, nothing else */
{
  curl_off_t num = 0;
  const char *p;
  int m = (base == 10) ? '9' :   /* the largest digit possible */
    (base == 16) ? 'f' : '7';
  DEBUGASSERT(linep && *linep && nump);
  DEBUGASSERT((base == 8) || (base == 10) || (base == 16));
  DEBUGASSERT(max >= 0); /* mostly to catch SIZE_MAX, which is too large */
  *nump = 0;
  p = *linep;
  if(!valid_digit(*p, m))
    return STRE_NO_NUM;
  if(max < base) {
    /* special-case low max scenario because check needs to be different */
    do {
      int n = curlx_hexval(*p++);
      num = (num * base) + n;
      if(num > max)
        return STRE_OVERFLOW;
    } while(valid_digit(*p, m));
  }
  else {
    curl_off_t cutoff = (max - (base - 1)) / base;
    while(valid_digit(*p, m)) {
      if(num <= cutoff)
        num = (num * base) + curlx_hexval(*p++);
      else {
        int n = curlx_hexval(*p++);
        if(num > ((max - n) / base))
          return STRE_OVERFLOW;
        num = (num * base) + n;
      }
    }
  }
  *nump = num;
  *linep = p;
  return STRE_OK;
}

/* The two callers that read HTTP framing: Content-Length
 * (curlx_str_numblanks, after the blanks) and the chunk size. */
int curlx_str_number(const char **linep, curl_off_t *nump, curl_off_t max)
{
  return str_num_base(linep, nump, max, 10);
}

int curlx_str_hex(const char **linep, curl_off_t *nump, curl_off_t max)
{
  return str_num_base(linep, nump, max, 16);
}

int curlx_str_single(const char **linep, char byte)
{
  DEBUGASSERT(linep && *linep);
  if(**linep != byte)
    return STRE_BYTE;
  (*linep)++; /* move over it */
  return STRE_OK;
}

int curlx_str_newline(const char **linep)
{
  DEBUGASSERT(linep && *linep);
  if(ISNEWLINE(**linep)) {
    (*linep)++;
    return STRE_OK; /* yessir */
  }
  return STRE_NEWLINE;
}

void curlx_str_passblanks(const char **linep)
{
  while(ISBLANK(**linep))
    (*linep)++; /* move over it */
}

int curlx_str_numblanks(const char **str, curl_off_t *num)
{
  curlx_str_passblanks(str);
  return curlx_str_number(str, num, CURL_OFF_T_MAX);
}

/* The Content-Length value loop of http_header_c, lib/http.c:3086-3087
 * and 3097-3133, copied verbatim into a function of its own that starts
 * where http_header_c has found "Content-Length:" (v points right after
 * the colon, into the NUL-terminated header line).  Around it:
 *  - struct Curl_easy, SingleRequest, UserDefined and connectdata are cut
 *    down to the fields the loop uses (lib/request.h:76-77,
 *    lib/urldata.h:900, the close bit of urldata.h:182);
 *  - streamclose is Curl_conncontrol(conn, CONNCTRL_STREAM_CLOSE)
 *    (connect.c), which on a connection that is not multiplexed, as an
 *    HTTP/1.1 one never is, sets conn->bits.close;
 *  - failf and infof only write to the error buffer and the log;
 *  - CURLE_OK, CURLE_WEIRD_SERVER_REPLY and CURLE_FILESIZE_EXCEEDED are
 *    0, 8 and 63 (include/curl/curl.h). */
typedef int CURLcode;
#define CURLE_OK 0
#define CURLE_WEIRD_SERVER_REPLY 8
#define CURLE_FILESIZE_EXCEEDED 63

struct connectdata { unsigned char close; };
struct SingleRequest { curl_off_t size; curl_off_t maxdownload; };
struct UserDefined { curl_off_t max_filesize; };
struct Curl_easy {
  struct connectdata *conn;
  struct SingleRequest req;
  struct UserDefined set;
};

#define streamclose(x) ((x)->close = 1)
#define failf(data, msg) do { } while(0)
#define infof(data, msg) do { } while(0)

CURLcode http_header_c_cl(struct Curl_easy *data, const char *v)
{
  struct connectdata *conn = data->conn;
  struct SingleRequest *k = &data->req;
  if(v) {
    do {
      curl_off_t contentlength;
      int offt = curlx_str_numblanks(&v, &contentlength);

      if(offt == STRE_OVERFLOW) {
        /* out of range */
        if(data->set.max_filesize) {
          failf(data, "Maximum file size exceeded");
          return CURLE_FILESIZE_EXCEEDED;
        }
        streamclose(conn);
        infof(data, "Overflow Content-Length: value");
        return CURLE_OK;
      }
      else {
        if((offt == STRE_OK) &&
           ((k->size == -1) || /* not set to something before */
            (k->size == contentlength))) { /* or the same value */

          k->size = contentlength;
          curlx_str_passblanks(&v);

          /* on a comma, loop and get the next instead */
          if(!curlx_str_single(&v, ','))
            continue;

          if(!curlx_str_newline(&v)) {
            k->maxdownload = k->size;
            return CURLE_OK;
          }
        }
        /* negative, different value or rubbish - bad HTTP */
        failf(data, "Invalid Content-Length: value");
        return CURLE_WEIRD_SERVER_REPLY;
      }
    } while(1);
  }
  return CURLE_OK;
}
