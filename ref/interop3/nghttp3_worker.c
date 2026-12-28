/* nghttp3 behind the line protocol of `ref-http quic-worker`: events come on
   stdin, actions go to stdout, and there are no sockets. Acceptance only.

   nghttp3_worker server AUTHORITY [ROOM WAIT]
   nghttp3_worker client AUTHORITY JOBS [ROOM WAIT] */
#include <nghttp3/nghttp3.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define STREAMS 256
#define PATH 2048

struct stream {
  char method[16], path[PATH], what[32];
  uint8_t *in, *out;
  size_t in_len, out_len, out_off;
  int status, over;
};

static struct stream streams[STREAMS];
static nghttp3_conn *conn;
static int server, jobs, closed;
static uint8_t input[1 << 24];

static struct stream *at(int64_t id) {
  if (id % 4 || id / 4 >= STREAMS)
    abort();
  return &streams[id / 4];
}

/* Every line may go into the dynamic table. */
static nghttp3_nv line(const char *name, const char *value) {
  return (nghttp3_nv){(uint8_t *)name, (uint8_t *)value, strlen(name), strlen(value), NGHTTP3_NV_FLAG_TRY_INDEX};
}

static nghttp3_ssize read_out(nghttp3_conn *c, int64_t id, nghttp3_vec *vec, size_t n, uint32_t *flags, void *u, void *su) {
  struct stream *s = at(id);
  size_t k = s->out_len - s->out_off;
  if (k > 5000)
    k = 5000;
  vec[0] = (nghttp3_vec){s->out + s->out_off, k};
  s->out_off += k;
  if (s->out_off == s->out_len)
    *flags |= NGHTTP3_DATA_FLAG_EOF;
  return k ? 1 : 0;
}

static const nghttp3_data_reader reader = {read_out};

static void finish(struct stream *s, const char *what, unsigned long n) {
  if (!s->over)
    snprintf(s->what, sizeof s->what, "%s=%lu", what, n);
  s->over = 1;
}

static void answer(int64_t id) {
  struct stream *s = at(id);
  const char *status = "200";
  int head = !strcmp(s->method, "HEAD");
  char len[32], n[32];
  if (head || !strcmp(s->method, "GET")) {
    s->out = (uint8_t *)"REF";
    s->out_len = 3;
  } else if (!strcmp(s->method, "POST")) {
    s->out = s->in;
    s->out_len = s->in_len;
  } else {
    status = "405";
  }
  snprintf(len, sizeof len, "%zu", s->out_len);
  snprintf(n, sizeof n, "n%d", (int)(id / 4 % 3));
  const char *value = "a value that is worth a line in the table";
  nghttp3_nv lines[] = {line(":status", status), line("content-length", len), line("x-interop-long-name", value), line("x-n", n),
                        line("x-interop-long-name", value)};
  if (nghttp3_conn_submit_response(conn, id, lines, 5, head || !s->out_len ? NULL : &reader))
    abort();
}

static int on_data(nghttp3_conn *c, int64_t id, const uint8_t *data, size_t n, void *u, void *su) {
  struct stream *s = at(id);
  s->in = realloc(s->in, s->in_len + n + 1);
  memcpy(s->in + s->in_len, data, n);
  s->in_len += n;
  return 0;
}

static int on_line(nghttp3_conn *c, int64_t id, int32_t token, nghttp3_rcbuf *name, nghttp3_rcbuf *value, uint8_t flags, void *u, void *su) {
  struct stream *s = at(id);
  char text[PATH];
  snprintf(text, sizeof text, "%s", (char *)nghttp3_rcbuf_get_buf(value).base);
  if (token == NGHTTP3_QPACK_TOKEN__STATUS)
    s->status = atoi(text);
  if (token == NGHTTP3_QPACK_TOKEN__METHOD)
    snprintf(s->method, sizeof s->method, "%s", text);
  if (token == NGHTTP3_QPACK_TOKEN__PATH)
    snprintf(s->path, sizeof s->path, "%s", text);
  return 0;
}

static int on_end(nghttp3_conn *c, int64_t id, void *u, void *su) {
  if (server)
    answer(id);
  else
    finish(at(id), "status", at(id)->status);
  return 0;
}

static int on_stop(nghttp3_conn *c, int64_t id, uint64_t code, void *u, void *su) {
  printf("quit %ld %lu\n", (long)id, (unsigned long)code);
  finish(at(id), "malformed", code);
  return 0;
}

static int on_reset(nghttp3_conn *c, int64_t id, uint64_t code, void *u, void *su) {
  printf("drop %ld %lu\n", (long)id, (unsigned long)code);
  return 0;
}

static void check(nghttp3_ssize r) {
  if (r >= 0 || closed)
    return;
  fprintf(stderr, "nghttp3: %s\n", nghttp3_strerror(r));
  printf("close %lu\n", (unsigned long)nghttp3_err_infer_quic_app_error_code(r));
  closed = 1;
}

static void write_all(void) {
  while (!closed) {
    nghttp3_vec vec[16];
    int64_t id = -1;
    int fin = 0;
    size_t n = 0;
    nghttp3_ssize k = nghttp3_conn_writev_stream(conn, &id, &fin, vec, 16);
    check(k);
    if (k < 0 || id == -1)
      break;
    for (int i = 0; i < k; i++)
      n += vec[i].len;
    if (n || fin)
      printf("send %ld %d %zu\n", (long)id, fin, n);
    for (int i = 0; i < k; i++)
      fwrite(vec[i].base, 1, vec[i].len, stdout);
    check(nghttp3_conn_add_write_offset(conn, id, n));
    check(nghttp3_conn_add_ack_offset(conn, id, n));
  }
  if (server || closed)
    return;
  for (int i = 0; i < jobs; i++)
    if (!streams[i].over)
      return;
  for (int i = 0; i < jobs; i++) {
    printf("give %d %s %zu\n", 4 * i, streams[i].what, streams[i].in_len);
    fwrite(streams[i].in, 1, streams[i].in_len, stdout);
  }
  printf("given\nclose 256\n");
  closed = 1;
}

static void begin(const char *authority) {
  int control = server ? 3 : 2;
  check(nghttp3_conn_bind_control_stream(conn, control));
  check(nghttp3_conn_bind_qpack_streams(conn, control + 4, control + 8));
  for (int i = 0; i < jobs; i++) {
    struct stream *s = &streams[i];
    char len[32], n[32];
    snprintf(len, sizeof len, "%zu", s->out_len);
    snprintf(n, sizeof n, "n%d", i % 3);
    nghttp3_nv lines[] = {line(":method", s->method), line(":scheme", "https"), line(":authority", authority), line(":path", s->path),
                          line("user-agent", "independent/1.0 (interoperability)"), line("x-n", n), line("content-length", len)};
    check(nghttp3_conn_submit_request(conn, 4 * i, lines, s->out_len ? 7 : 6, s->out_len ? &reader : NULL, NULL));
  }
}

static void need(size_t n) {
  if (n > sizeof input || fread(input, 1, n, stdin) != n)
    exit(1);
}

int main(int argc, char **argv) {
  char text[4096], word[16];
  int next = 3;
  if (argc < 3)
    return 2;
  server = !strcmp(argv[1], "server");
  if (!server)
    jobs = atoi(argv[next++]);
  if (jobs > STREAMS)
    return 2;
  nghttp3_settings settings;
  nghttp3_settings_default(&settings);
  if (next + 1 < argc) {
    settings.qpack_max_dtable_capacity = atoi(argv[next]);
    settings.qpack_blocked_streams = atoi(argv[next + 1]);
  }
  nghttp3_callbacks calls = {.recv_data = on_data, .recv_header = on_line, .end_stream = on_end, .stop_sending = on_stop, .reset_stream = on_reset};
  const nghttp3_mem *mem = nghttp3_mem_default();
  if (server ? nghttp3_conn_server_new(&conn, &calls, &settings, mem, NULL) : nghttp3_conn_client_new(&conn, &calls, &settings, mem, NULL))
    return 2;
  if (server)
    nghttp3_conn_set_max_client_streams_bidi(conn, STREAMS);
  for (int i = 0; i < jobs; i++) {
    struct stream *s = &streams[i];
    if (!fgets(text, sizeof text, stdin) || sscanf(text, "job %15s %2047s %zu", s->method, s->path, &s->out_len) != 3)
      return 2;
    need(s->out_len);
    s->out = malloc(s->out_len + 1);
    memcpy(s->out, input, s->out_len);
  }
  while (fgets(text, sizeof text, stdin)) {
    long id = 0;
    int fin = 0;
    size_t n = 0;
    unsigned long code = 0;
    sscanf(text, "%15s", word);
    if (!strcmp(word, "begin")) {
      sscanf(text, "begin %zu", &n);
      need(n);
      begin(argv[2]);
    } else if (!strcmp(word, "came")) {
      sscanf(text, "came %ld %d %zu", &id, &fin, &n);
      need(n);
      if (!closed)
        check(nghttp3_conn_read_stream(conn, id, input, n, fin));
    } else if (!strcmp(word, "reset") && !closed) {
      sscanf(text, "reset %ld %lu", &id, &code);
      check(nghttp3_conn_shutdown_stream_read(conn, id));
      at(id)->in_len = at(id)->over ? at(id)->in_len : 0;
      finish(at(id), "reset", code);
    } else if (!strcmp(word, "stopped") && !closed) {
      sscanf(text, "stopped %ld %lu", &id, &code);
      nghttp3_conn_shutdown_stream_write(conn, id);
    } else if (!strcmp(word, "leave") && !closed) {
      check(nghttp3_conn_shutdown(conn));
    } else if (!strcmp(word, "ends")) {
      closed = 1;
    }
    write_all();
    printf("end\n");
    fflush(stdout);
  }
  return 0;
}
