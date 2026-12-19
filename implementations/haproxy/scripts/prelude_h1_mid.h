/* (prelude, continued) http.c:391 defines http_hdng_chk with the GNU empty
 * initializer "= { }", which CompCert rejects; its value at the call is a
 * hypothesis of the proof, so the initializer does not matter. */
struct http_hdng_chk http_hdng_chk;

/* http.h:133-146 as a function: */
static int http_harden_fn(uint32_t flag)
{
	uint32_t _flag = (flag);
	int _ret = 0;
	if (unlikely((http_hdng_chk.rules | ~http_hdng_chk.found) & _flag)) {
		http_hdng_chk.found |= _flag;
		if (http_hdng_chk.rules & _flag) {
			http_hdng_chk.fixed |= _flag;
			_ret = 1;
		}
	}
	return _ret;
}
