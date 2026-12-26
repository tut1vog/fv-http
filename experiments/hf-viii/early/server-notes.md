# Origin decisions

Sources are the Origin and common interface in INTERFACE.md and the supplied
HFH3SessionEarly.v. HFH2Early.v uses the same level and marker definitions.
The caller supplies the early bit corresponding to `early`, including mixed
delivery. No transport or application work occurs here.

* `flag`, `marked`, `invalid_mark`, `origin_response`, and `marked_reject`
  make any occurrence significant. An unsafe marked request gets 425 even
  after this handshake. An ordinary unmarked request always proceeds.
* `origin_action`, `same_decision`, and `late_delivery` constrain local early
  receipt. Before completion, act with configuration, agreement and replay
  safety. After completion require protection on other instances, even when
  the request would have qualified before completion. If immediate action
  is unavailable, wait only if completion can allow action.
* `acceptance` and `no_selective_accept` apply to the flight. With no load
  exception supplied, reject under load and produce no HTTP decisions.
  Otherwise accept and decide every request in order, including errors.

## Policy choices and open questions

The predicates constrain permitted outcomes without defining a unique
scheduler. In particular `origin_action` omits `processable` and
`origin_response` only mandates rejection for unsafe marked requests.
For unmarked local early data I treat replay safety as necessary to act
before completion, and completion plus peer protection as sufficient to
remove local replay risk. This allows an unsafe unmarked request to wait.
Whether configuration alone should imply safety when these inputs disagree
is unspecified. The interface supplies no reason to return 425 on an
ordinary unmarked request or to accept under load. A wait counts as a
disposition pending resubmission under the interface.
