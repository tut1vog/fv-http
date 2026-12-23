/* Goto-free copy (not upstream) of h1_parse_chunk: the switch on h1m->state,
 * its fall-through and "goto new_chunk" become a variable <step> that names
 * the part to run next (2: H1_MSG_DATA, 1: H1_MSG_CHUNK_CRLF, 0: leave the
 * switch); each "break" that leaves the switch leaves its part.
 */
static size_t h1_parse_chunk(struct h1m *h1m, struct htx **dsthtx,
			     struct buffer *srcbuf, size_t ofs, size_t *max,
			     struct buffer *htxbuf)
{
	uint64_t chksz;
	size_t sz, used, lmax, total = 0;
	int ret = 0;
	int step;

	lmax = *max;
	if (h1m->state == H1_MSG_DATA)
		step = 2;
	else if (h1m->state == H1_MSG_CHUNK_CRLF)
		step = 1;
	else if (h1m->state == H1_MSG_CHUNK_SIZE) {
		step = 0;
		ret = h1_parse_chunk_size(srcbuf, ofs, b_data(srcbuf), &chksz);
		if (ret > 0) {
			h1m->state = ((!chksz) ? H1_MSG_TRAILERS : H1_MSG_DATA);
			h1m->curr_len  = chksz;
			h1m->body_len += chksz;
			ofs += ret;
			total += ret;

			if (h1m->curr_len) {
				h1m->state = H1_MSG_DATA;
				step = 2;
			}
			else
				h1m->state = H1_MSG_TRAILERS;
		}
	}
	else {
		/* unexpected */
		step = 0;
		ret = -1;
	}

	if (step == 2) {
		step = 0;
		used = htx_used_space(*dsthtx);
		if (!(b_data(srcbuf) == ofs || lmax <= sizeof(struct htx_blk))) {
			sz =  b_data(srcbuf) - ofs;
			if (unlikely(sz > h1m->curr_len))
				sz = h1m->curr_len;
			sz = h1_copy_msg_data(dsthtx, srcbuf, ofs, sz, lmax, htxbuf, HTX_BLK_DATA);
			lmax -= htx_used_space(*dsthtx) - used;
			ofs += sz;
			total += sz;
			h1m->curr_len -= sz;
			if (!h1m->curr_len) {
				h1m->state = H1_MSG_CHUNK_CRLF;
				step = 1;
			}
		}
	}

	if (step == 1) {
		ret = h1_skip_chunk_crlf(srcbuf, ofs, b_data(srcbuf));
		if (ret > 0) {
			ofs += ret;
			total += ret;

			/* Don't parse next chunk to try to handle contiguous chunks if possible */
			h1m->state = H1_MSG_CHUNK_SIZE;
		}
	}

	if (ret < 0) {
		(*dsthtx)->flags |= HTX_FL_PARSING_ERROR;
		h1m->err_state = h1m->state;
		h1m->err_pos = ofs;
		total = 0;
	}

	*max = lmax;
	return total;
}
