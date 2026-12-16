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

#include <stddef.h>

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
 *    down to the fields this file uses (lib/request.h:76-77 and 94,
 *    lib/urldata.h:900 and 1071, the close bit of urldata.h:182; the
 *    bit fields are unsigned chars here);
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
struct SingleRequest { curl_off_t size; curl_off_t maxdownload; int headerline; };
struct UserDefined { curl_off_t max_filesize; unsigned char http_te_skip; };
struct Curl_easy {
  struct connectdata *conn;
  struct SingleRequest req;
  struct UserDefined set;
};

#define streamclose(x) ((x)->close = 1)
#define failf(...) do { } while(0)
#define infof(...) do { } while(0)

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

/* Curl_verify_header, lib/http.c:3697-3725, verbatim.  memchr is the C
 * library's; a plain loop with the C standard's meaning for the three
 * bytes it is called with (NUL, CR and ':', all below 0x80, so comparing
 * as char or as unsigned char is the same) is given here, and its proof
 * is part of verif_verify_header.v. */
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

/* The chunked decoder: httpchunk_readwrite (lib/http_chunks.c:108-375),
 * Curl_httpchunk_reset (85-94) and Curl_httpchunk_read (398-404), the
 * entry that calls the decoder without a next writer, verbatim, with
 * curlx_dyn_reset, curlx_dyn_ptr and curlx_dyn_len (lib/curlx/dynbuf.c:
 * 128-136, 243-249 and 279-285) and curlx_sotouz (lib/curlx/warnless.c:
 * 142-146), also verbatim.  Around them:
 *  - struct Curl_chunker, ChunkyState and CHUNKcode are those of
 *    lib/http_chunks.h:40-104 (comments shortened); the two bit fields
 *    are unsigned chars;
 *  - struct dynbuf is that of lib/curlx/dynbuf.h:27-35 in a release
 *    build, DYN_H1_TRAILER is dynbuf.h:75;
 *  - curlx_dyn_addn (dynbuf.c:166, which reallocs), Curl_cwriter_write,
 *    Curl_client_write (the writer chain to the application) and
 *    Curl_bump_headersize (the header size limit) are only declared: the
 *    proof gives them specs (proofs/verif_chunk.v);
 *  - CURL_TRC_WRITE is the definition of a build without verbose
 *    tracing (lib/curl_trc.h:229-232), failf writes only to the error
 *    buffer and is empty here; CLIENTWRITE_* are lib/sendf.h:43-49;
 *  - CURLE_OUT_OF_MEMORY, CURLE_RECV_ERROR and CURLE_TOO_LARGE are 27,
 *    56 and 100 (include/curl/curl.h). */
typedef unsigned char bool;
#define FALSE 0
#define CURLE_OUT_OF_MEMORY 27
#define CURLE_RECV_ERROR 56
#define CURLE_TOO_LARGE 100
#define CURL_MASK_USIZE_T ((size_t)~0)
#define CURL_CSTRLEN(x) (sizeof(x) - 1)
#define STRCONST(x) x, CURL_CSTRLEN(x)
#define CLIENTWRITE_BODY    (1 << 0) /* non-meta information, BODY */
#define CLIENTWRITE_HEADER  (1 << 2) /* meta information, HEADER */
#define CLIENTWRITE_CONNECT (1 << 4) /* a CONNECT related HEADER */
#define CLIENTWRITE_TRAILER (1 << 6) /* a trailer HEADER */
#define ISDIGIT(x)  (((x) >= '0') && ((x) <= '9'))
#define ISLOWHEXALPHA(x) (((x) >= 'a') && ((x) <= 'f'))
#define ISUPHEXALPHA(x)  (((x) >= 'A') && ((x) <= 'F'))
#define ISXDIGIT(x) (ISDIGIT(x) || ISLOWHEXALPHA(x) || ISUPHEXALPHA(x))
#define CURL_TRC_WRITE(data, ...) \
  do {                            \
    (void)(data);                 \
  } while(0)

struct dynbuf {
  char *bufr;    /* point to a null-terminated allocated buffer */
  size_t leng;   /* number of bytes *EXCLUDING* the null-terminator */
  size_t allc;   /* size of the current allocation */
  size_t toobig; /* size limit for the buffer */
};
#define DYN_H1_TRAILER      4096

#define CHUNK_MAXNUM_LEN 17

typedef enum {
  CHUNK_HEX,
  CHUNK_LF,
  CHUNK_DATA,
  CHUNK_POSTLF,
  CHUNK_STOP,
  CHUNK_TRAILER,
  CHUNK_TRAILER_CR,
  CHUNK_TRAILER_POSTCR,
  CHUNK_DONE,
  CHUNK_FAILED
} ChunkyState;

typedef enum {
  CHUNKE_OK = 0,
  CHUNKE_TOO_LONG_HEX = 1,
  CHUNKE_ILLEGAL_HEX,
  CHUNKE_BAD_CHUNK,
  CHUNKE_BAD_ENCODING,
  CHUNKE_OUT_OF_MEMORY,
  CHUNKE_PASSTHRU_ERROR,
  CHUNKE_TRAILER_LIMIT
} CHUNKcode;

struct Curl_chunker {
  curl_off_t datasize;
  ChunkyState state;
  CHUNKcode last_code;
  struct dynbuf trailer; /* for chunked-encoded trailer */
  unsigned char hexindex;
  char hexbuffer[CHUNK_MAXNUM_LEN + 1]; /* +1 for null-terminator */
  unsigned char ignore_body; /* never write response body data */
  unsigned char in_connect; /* this is a CONNECT response body */
};

struct Curl_cwriter;
CURLcode curlx_dyn_addn(struct dynbuf *s, const void *mem, size_t len);
CURLcode Curl_cwriter_write(struct Curl_easy *data,
                            struct Curl_cwriter *writer, int type,
                            const char *buf, size_t nbytes);
CURLcode Curl_client_write(struct Curl_easy *data, int type, const char *buf,
                           size_t blen);
CURLcode Curl_bump_headersize(struct Curl_easy *data,
                              size_t delta,
                              bool connect_only);

void curlx_dyn_reset(struct dynbuf *s)
{
  DEBUGASSERT(s);
  DEBUGASSERT(s->init == DYNINIT);
  DEBUGASSERT(!s->leng || s->bufr);
  if(s->leng)
    s->bufr[0] = 0;
  s->leng = 0;
}

char *curlx_dyn_ptr(const struct dynbuf *s)
{
  DEBUGASSERT(s);
  DEBUGASSERT(s->init == DYNINIT);
  DEBUGASSERT(!s->leng || s->bufr);
  return s->bufr;
}

size_t curlx_dyn_len(const struct dynbuf *s)
{
  DEBUGASSERT(s);
  DEBUGASSERT(s->init == DYNINIT);
  DEBUGASSERT(!s->leng || s->bufr);
  return s->leng;
}

size_t curlx_sotouz(curl_off_t sonum)
{
  DEBUGASSERT(sonum >= 0);
  return (size_t)(sonum & (curl_off_t)CURL_MASK_USIZE_T);
}

void Curl_httpchunk_reset(struct Curl_easy *data, struct Curl_chunker *ch,
                          bool ignore_body)
{
  (void)data;
  ch->hexindex = 0;      /* start at 0 */
  ch->state = CHUNK_HEX; /* we get hex first! */
  ch->last_code = CHUNKE_OK;
  curlx_dyn_reset(&ch->trailer);
  ch->ignore_body = ignore_body;
}

static CURLcode httpchunk_readwrite(struct Curl_easy *data,
                                    struct Curl_chunker *ch,
                                    struct Curl_cwriter *cw_next,
                                    const char *buf, size_t blen,
                                    size_t *pconsumed)
{
  CURLcode result = CURLE_OK;
  size_t piece;

  *pconsumed = 0; /* nothing's written yet */
  /* first check terminal states that will not progress anywhere */
  if(ch->state == CHUNK_DONE)
    return CURLE_OK;
  if(ch->state == CHUNK_FAILED)
    return CURLE_RECV_ERROR;

  /* the original data is written to the client, but we go on with the
     chunk read process, to properly calculate the content length */
  if(data->set.http_te_skip && !ch->ignore_body) {
    if(cw_next)
      result = Curl_cwriter_write(data, cw_next, CLIENTWRITE_BODY, buf, blen);
    else
      result = Curl_client_write(data, CLIENTWRITE_BODY, buf, blen);
    if(result) {
      ch->state = CHUNK_FAILED;
      ch->last_code = CHUNKE_PASSTHRU_ERROR;
      return result;
    }
  }

  while(blen) {
    switch(ch->state) {
    case CHUNK_HEX:
      if(ISXDIGIT(*buf)) {
        if(ch->hexindex >= CHUNK_MAXNUM_LEN) {
          failf(data, "chunk hex-length longer than %d", CHUNK_MAXNUM_LEN);
          ch->state = CHUNK_FAILED;
          ch->last_code = CHUNKE_TOO_LONG_HEX; /* longer than we support */
          return CURLE_RECV_ERROR;
        }
        ch->hexbuffer[ch->hexindex++] = *buf;
        buf++;
        blen--;
        (*pconsumed)++;
      }
      else {
        const char *p;
        if(ch->hexindex == 0) {
          /* This is illegal data, we received junk where we expected
             a hexadecimal digit. */
          failf(data, "chunk hex-length char not a hex digit: 0x%x",
                (unsigned int)*buf);
          ch->state = CHUNK_FAILED;
          ch->last_code = CHUNKE_ILLEGAL_HEX;
          return CURLE_RECV_ERROR;
        }
        /* blen and buf are unmodified */
        ch->hexbuffer[ch->hexindex] = 0;
        p = &ch->hexbuffer[0];
        if(curlx_str_hex(&p, &ch->datasize, CURL_OFF_T_MAX)) {
          failf(data, "invalid chunk size: '%s'", ch->hexbuffer);
          ch->state = CHUNK_FAILED;
          ch->last_code = CHUNKE_ILLEGAL_HEX;
          return CURLE_RECV_ERROR;
        }
        ch->state = CHUNK_LF; /* now wait for the CRLF */
      }
      break;

    case CHUNK_LF:
      /* waiting for the LF after a chunk size */
      if(*buf == 0x0a) {
        /* we are now expecting data to come, unless size was zero! */
        if(ch->datasize == 0) {
          ch->state = CHUNK_TRAILER; /* now check for trailers */
        }
        else {
          ch->state = CHUNK_DATA;
          CURL_TRC_WRITE(data, "http_chunked, chunk start of %"
                         FMT_OFF_T " bytes", ch->datasize);
        }
      }

      buf++;
      blen--;
      (*pconsumed)++;
      break;

    case CHUNK_DATA:
      /* We expect 'datasize' of data. We have 'blen' right now, it can be
         more or less than 'datasize'. Get the smallest piece. */
      piece = blen;
      if(ch->datasize < (curl_off_t)blen)
        piece = curlx_sotouz(ch->datasize);

      /* Write the data portion available */
      if(!data->set.http_te_skip && !ch->ignore_body) {
        if(cw_next)
          result = Curl_cwriter_write(data, cw_next, CLIENTWRITE_BODY,
                                      buf, piece);
        else
          result = Curl_client_write(data, CLIENTWRITE_BODY, buf, piece);
        if(result) {
          ch->state = CHUNK_FAILED;
          ch->last_code = CHUNKE_PASSTHRU_ERROR;
          return result;
        }
      }

      *pconsumed += piece;
      ch->datasize -= piece; /* decrease amount left to expect */
      buf += piece;    /* move read pointer forward */
      blen -= piece;   /* decrease space left in this round */
      CURL_TRC_WRITE(data, "http_chunked, write %zu body bytes, %"
                     FMT_OFF_T " bytes in chunk remain",
                     piece, ch->datasize);

      if(ch->datasize == 0)
        /* end of data this round, we now expect a trailing CRLF */
        ch->state = CHUNK_POSTLF;
      break;

    case CHUNK_POSTLF:
      if(*buf == 0x0a) {
        /* The last one before we go back to hex state and start all over. */
        Curl_httpchunk_reset(data, ch, (bool)ch->ignore_body);
      }
      else if(*buf != 0x0d) {
        ch->state = CHUNK_FAILED;
        ch->last_code = CHUNKE_BAD_CHUNK;
        return CURLE_RECV_ERROR;
      }
      buf++;
      blen--;
      (*pconsumed)++;
      break;

    case CHUNK_TRAILER:
      if((*buf == 0x0d) || (*buf == 0x0a)) {
        const char *tr = curlx_dyn_ptr(&ch->trailer);
        /* this is the end of a trailer, but if the trailer was zero bytes
           there was no trailer and we move on */

        if(tr) {
          size_t trlen;
          result = curlx_dyn_addn(&ch->trailer, STRCONST("\x0d\x0a"));
          if(result) {
            ch->state = CHUNK_FAILED;
            ch->last_code = CHUNKE_OUT_OF_MEMORY;
            return result;
          }
          tr = curlx_dyn_ptr(&ch->trailer);
          trlen = curlx_dyn_len(&ch->trailer);

          /* a trailer is delivered to the client as a header, so it must pass
             the same checks as a regular response header */
          result = Curl_verify_header(data, tr, trlen);
          if(result) {
            ch->state = CHUNK_FAILED;
            ch->last_code = CHUNKE_BAD_CHUNK;
            return result;
          }

          if(!data->set.http_te_skip) {
            int hd_type = CLIENTWRITE_HEADER | CLIENTWRITE_TRAILER;
            if(ch->in_connect)
              hd_type |= CLIENTWRITE_CONNECT;
            if(cw_next)
              result = Curl_cwriter_write(data, cw_next, hd_type, tr, trlen);
            else
              result = Curl_client_write(data, hd_type, tr, trlen);
            CURL_TRC_WRITE(data, "wrote trailer '%s'", tr);
            if(result) {
              ch->state = CHUNK_FAILED;
              ch->last_code = CHUNKE_PASSTHRU_ERROR;
              return result;
            }
            result = Curl_bump_headersize(data, trlen, FALSE);
            if(result) {
              ch->state = CHUNK_FAILED;
              ch->last_code = CHUNKE_TRAILER_LIMIT;
              return result;
            }
          }
          curlx_dyn_reset(&ch->trailer);
          ch->state = CHUNK_TRAILER_CR;
          if(*buf == 0x0a)
            /* already on the LF */
            break;
        }
        else {
          /* no trailer, we are on the final CRLF pair */
          ch->state = CHUNK_TRAILER_POSTCR;
          break; /* do not advance the pointer */
        }
      }
      else {
        result = curlx_dyn_addn(&ch->trailer, buf, 1);
        if(result) {
          ch->state = CHUNK_FAILED;
          ch->last_code = CHUNKE_OUT_OF_MEMORY;
          return result;
        }
      }
      buf++;
      blen--;
      (*pconsumed)++;
      break;

    case CHUNK_TRAILER_CR:
      if(*buf == 0x0a) {
        ch->state = CHUNK_TRAILER_POSTCR;
        buf++;
        blen--;
        (*pconsumed)++;
      }
      else {
        ch->state = CHUNK_FAILED;
        ch->last_code = CHUNKE_BAD_CHUNK;
        return CURLE_RECV_ERROR;
      }
      break;

    case CHUNK_TRAILER_POSTCR:
      /* We enter this state when a CR should arrive so we expect to
         have to first pass a CR before we wait for LF */
      if((*buf != 0x0d) && (*buf != 0x0a)) {
        /* not a CR then it must be another header in the trailer */
        ch->state = CHUNK_TRAILER;
        break;
      }
      if(*buf == 0x0d) {
        /* skip if CR */
        buf++;
        blen--;
        (*pconsumed)++;
      }
      /* now wait for the final LF */
      ch->state = CHUNK_STOP;
      break;

    case CHUNK_STOP:
      if(*buf == 0x0a) {
        blen--;
        (*pconsumed)++;
        /* Record the length of any data left in the end of the buffer
           even if there is no more chunks to read */
        ch->datasize = blen;
        ch->state = CHUNK_DONE;
        CURL_TRC_WRITE(data, "http_chunk, response complete");
        return CURLE_OK;
      }
      else {
        ch->state = CHUNK_FAILED;
        ch->last_code = CHUNKE_BAD_CHUNK;
        CURL_TRC_WRITE(data, "http_chunk error, expected 0x0a, seeing 0x%ux",
                       (unsigned int)*buf);
        return CURLE_RECV_ERROR;
      }
    case CHUNK_DONE:
      return CURLE_OK;

    case CHUNK_FAILED:
      return CURLE_RECV_ERROR;
    }
  }
  return CURLE_OK;
}


CURLcode Curl_httpchunk_read(struct Curl_easy *data,
                             struct Curl_chunker *ch,
                             char *buf, size_t blen,
                             size_t *pconsumed)
{
  return httpchunk_readwrite(data, ch, NULL, buf, blen, pconsumed);
}
