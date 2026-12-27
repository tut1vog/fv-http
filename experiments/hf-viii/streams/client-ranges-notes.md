# Range client

SessionClient supplies the request counter, complete wire replies, error behavior,
private /item copy and trailer views. Track exact GET /file numbers through
informational replies until final status. Forward accepted caller fields unchanged.
ClientReq.if_range_ok requires Range and forbids weak If-Range. HFPartial.IfRangeOk
further requires a held strong tag or a strong date with no tag. The caller
supplies the held tag, possibly stale, and has no date-only validator for
/file. Reject dates, weak or malformed tags (Conditional.etagc and read_etag),
repeated validators and missing or repeated Range locally before allocating
a request. Require GET with If-Range per HFPartial.RangeAsk. Leave /clock
unchanged. The caller chooses range syntax and order, including negative tests. No
automatic validator, selection or retry. No joining, reuse or cache. The parts
dict is a record of observations under the requested API.

* Client206.client_part, Range.parse_content_range and crange_valid,
  HFReceive.placed, Holds206, LegalPart and HFPartial.Learns guide extraction.
  Require one satisfied byte Content-Range per piece and exact inclusive
  payload size. Reject differing known totals within one response, a check
  beyond per-piece placement. CRSatU is formally placeable but the API gives
  no unknown-size sentinel. Require numeric sizes for this known-size service.
  Limit positions and sizes to 64 significant decimal digits locally.
* Origin.resp_206_parts, part_bytes, multipart_body and HFMultipart.BoundaryOk,
  MultiBody, Enclosed, Apart and PartFor guide the binary envelope. Require
  no outer Content-Range on multipart, one unquoted alphanumeric boundary
  parameter of length 1 through 70, no preamble or epilogue and no folded
  part fields. Accept delimiter padding and optional terminal CRLF. Case is
  significant in the boundary. Use the existing client field-line parser.
  No general MIME grammar, other parameters, transfer decoding or nested
  media processing. A general implementation would need the wider media
  profile and its rules for unsupported encodings and malformed input.
* Holds206 is a response relation. It does not certify request correspondence
  or verify bytes against the true resource. Preserve wire order without
  checking requested intervals, validators, part media metadata or overlap
  consistency. A single part in a multipart body is extractable. No server
  state inferred from PUT or prior responses.
* Neither the interface nor the placement relation specifies an API result on
  failed extraction. Record an empty list atomically for malformed or unsupported
  GET /file 206, preserving the entire ordinary reply. Transport errors still
  follow SessionClient. No observations on other paths, methods or statuses.
  The contract does not define 206 on methods other than GET.

Run python3 -B client_ranges_selftest.py for fragmented synthetic events in
all three versions, mixed with /item, /clock, trace and malformed responses.
