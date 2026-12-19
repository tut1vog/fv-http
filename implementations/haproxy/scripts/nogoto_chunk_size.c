/* Goto-free copy (not upstream): the code between "restart:" and
 * "need_more:" of h1_parse_chunk_size, with each jump turned into a return:
 *   goto need_more -> return 0;
 *   goto error     -> *pridx = ridx; return -1;
 *   the success path -> *pridx = ridx; *pchunk = chunk; return 1;
 */
static inline int h1_chunk_size_line(const char *end, ssize_t avail, ssize_t *pridx, uint64_t *pchunk)
{
	ssize_t ridx;
	uint64_t chunk;

	ridx = -avail;
	chunk = 0;

	/* The chunk size is in the following form, though we are only
	 * interested in the size and CRLF :
	 *    1*HEXDIGIT *[ BWS ';' extensions ] CRLF
	 */
	while (1) {
		int c;

		if (!ridx)
			return 0;
		c = hex2i(end[ridx]);
		if (c < 0) /* not a hex digit anymore */
			break;
		chunk = (chunk << 4) + c;
		if (unlikely(chunk & 0xF0000000000000ULL)) {
			/* Don't get more than 13 hexa-digit (2^52 - 1) to never fed possibly
			 * bogus values from languages that use floats for their integers
			 */
			*pridx = ridx;
			return -1;
		}
		++ridx;
	}

	/* empty size not allowed */
	if (unlikely(ridx == -avail)) {
		*pridx = ridx;
		return -1;
	}

	/* Anything but a CR must be chunk extensions */
	if (unlikely(end[ridx] != '\r')) {
		ssize_t ext = h1_parse_chunk_ext(end, ridx);

		if (!ext)
			return 0;
		if (ext > 0) {
			ridx = -ext;
			*pridx = ridx;
			return -1;
		}
		ridx = ext;
	}

	/* we now have a CR, it must be followed by a LF */
	if (!++ridx)
		return 0;
	if (end[ridx] != '\n') {
		*pridx = ridx;
		return -1;
	}
	++ridx;

	*pridx = ridx;
	*pchunk = chunk;
	return 1;
}

/* Goto-free copy of h1_parse_chunk_size: "restart:" is the head of the loop;
 * the helper's outcome selects the success path, "error:" or "need_more:".
 */
static inline int h1_parse_chunk_size(struct buffer *buf, int start, int stop, uint64_t *res)
{
	const char *end;
	ssize_t ridx, avail;
	uint64_t chunk;
	int wraps;
	int st;

	while (1) {
		/* <avail> contiguous bytes are present before <end> */
		avail = stop - start;
		wraps = avail > b_wrap(buf) - b_peek(buf, start);
		if (wraps)
			avail = b_wrap(buf) - b_peek(buf, start);
		end = b_peek(buf, start) + avail;

		st = h1_chunk_size_line(end, avail, &ridx, &chunk);
		if (st > 0) {
			/* OK we found our CRLF and now end[ridx] is the next byte */
			*res = chunk;
			return avail + ridx;
		}
		if (st < 0) {
			/* error: */
			*res = 0; // just to stop gcc's -Wuninitialized warning :-(
			/* position relative to <stop>: bytes left from the faulty char */
			return ridx - (stop - start - avail);
		}
		/* need_more: */
		if (!wraps)
			return 0;
		/* the line crosses the buffer's end, realign and retry */
		b_slow_realign_ofs(buf, trash.area, 0);
	}
}
