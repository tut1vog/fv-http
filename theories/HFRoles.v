(** * HF-III-H2, part 0: roles, apart (IV478; RFC 9110 §3.7, §7.2, §7.6.1, §7.6.3; RFC 9112 §3.2, §9.3)

    IV478 asked HF to keep apart three things that one [proxy] record and
    one boolean had carried together:
    - [endpt]: the end a party is on a connection, client or server
      ([HFClientConn] and [HFServerConn] are the two ends);
    - [ikind]: what the party is in the chain: an origin server, a proxy
      or a gateway (§3.7);
    - [mdir]: which way the message goes: a request or a response.

    [HFServerConn.k_proxy] is the second, at the server end only: whether
    that server is a proxy ([is_proxy]).  It decides the rules that RFC
    9112 §9.3 and RFC 9110 §10.1.1 give a "proxy" (no persistent
    connection with an HTTP/1.0 client, the proxy's 100-continue duties).
    A gateway is an origin server to its client (§3.7), so its server end
    has [k_proxy = false] ([server_proxy]).

    [Duty k d]: what an intermediary owes when it forwards a message of
    direction [d], by its kind [k]: a proxy [HFProxy.FwdReq] and
    [HFProxy.FwdResp]; a gateway [HFRole.GwReq] (the duties of every
    intermediary, and towards the next server a user agent's) and
    [HFRole.GwResp].  An origin server forwards nothing.  Via has two
    strengths: every intermediary signs a request ([requests_signed]); a
    proxy signs every response, and a gateway may leave one unsigned
    ([responses_signed], [gateway_may_not_sign]).

    Host named by Connection (IV478, [fq_host_gone]), apart in four
    statements:
    1. the input: [HostNamed q]: a request in origin-form whose Connection
       names Host.  Host is a field for every recipient (RFC 9112 §3.2
       asks a client to send it in every HTTP/1.1 request), so naming it as
       a connection option is the sender's fault (RFC 9110 §7.6.1: a sender
       MUST NOT send a connection option for a field meant for all
       recipients);
    2. the cleaning: an intermediary removes what Connection names
       (§7.6.1): a proxy's forwarded request has no Host from the client
       ([fq_host_gone]);
    3. whether it may then be sent: not as a proxy's: what is left has no
       Host and is not a valid HTTP/1.1 request ([host_gone_invalid]), so
       no forwarding of a proxy's both complies and is valid
       ([proxy_host_named_unsent]): it answers on its own;
    4. a source of its own: a gateway sends as a user agent, with the Host
       of the request it makes ([gateway_host]); a proxy has none, as the
       target has no authority.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Proxy Conditional ClientReq HFContext HFClient HFProxy HFRole HFServerConn.
Import ListNotations.

Inductive endpt := AtClient | AtServer.
Inductive ikind := IOrigin | IProxy | IGateway.
Inductive mdir := MReq | MResp.

Definition is_proxy (k : ikind) : bool := match k with IProxy => true | _ => false end.

(** The server end of a party of kind [k] with configuration [c]. *)
Definition ServerOf (k : ikind) (c : scfg) : Prop := k_proxy c = is_proxy k.
Theorem server_proxy c : ServerOf IGateway c \/ ServerOf IOrigin c -> k_proxy c = false.
Proof. intros [E|E]; exact E. Qed.

(** What an intermediary owes for one message it forwards, by its kind and
    the message's direction.  [cl]: what it is held to as a user agent
    towards the next server, for a gateway; [m]: the request's method, for
    a response. *)
Definition Duty (k : ikind) (d : mdir) (lv : level) (px : proxy) (cl : client) (m : bytes) : (request * request) -> (response * response) -> Prop :=
  fun qq rr =>
  match k, d with
  | IProxy, MReq => FwdReq lv px (fst qq) (snd qq)
  | IProxy, MResp => FwdResp lv px m (fst rr) (snd rr)
  | IGateway, MReq => GwReq lv px cl (fst qq) (snd qq)
  | IGateway, MResp => GwResp lv px m (fst rr) (snd rr)
  | IOrigin, _ => False
  end.

(** Every intermediary signs a request with Via (§7.6.3). *)
Theorem requests_signed k lv px cl m q q' rr : Duty k MReq lv px cl m (q, q') rr ->
  ViaOk lv (req_version q) px (req_fields q) (req_fields q').
Proof.
  destruct k; cbn [Duty fst snd]; [intros []| |].
  - intros F. exact (in_via _ _ _ _ (proxy_inter _ _ _ _ F)).
  - intros G. exact (in_via _ _ _ _ (gq_inter _ _ _ _ _ G)).
Qed.
(** A proxy signs every response; a gateway need not (§7.6.3). *)
Theorem responses_signed lv px cl m qq r r' : Duty IProxy MResp lv px cl m qq (r, r') -> field_values s_via_n (rsp_fields r') <> [].
Proof. exact (proxy_signs lv px m r r'). Qed.
Theorem gateway_may_not_sign lv px cl qq : exists r r', Duty IGateway MResp lv px cl s_GET qq (r, r') /\ field_values s_via_n (rsp_fields r') = [] /\
  ~ Duty IProxy MResp lv px cl s_GET qq (r, r').
Proof. destruct (gateway_unsigned lv px) as (r & r' & G & V & N). exists r, r'. auto. Qed.
(** What a proxy forwards a gateway may, if a user agent could have sent it. *)
Theorem proxy_gateway_req lv px cl m q q' rr : Duty IProxy MReq lv px cl m (q, q') rr -> ClientReq lv cl q' -> Duty IGateway MReq lv px cl m (q, q') rr.
Proof. exact (gateway_as_proxy lv px cl q q'). Qed.
Theorem proxy_gateway_resp lv px cl m qq r r' : Duty IProxy MResp lv px cl m qq (r, r') -> Duty IGateway MResp lv px cl m qq (r, r').
Proof. exact (gateway_resp_as_proxy lv px m r r'). Qed.

(** ** Host named by Connection *)
Definition HostNamed (q : request) : Prop := uri_authority (req_target q) = None /\ In s_host (conn_options (req_fields q)).

(** 2 and 3: cleaned, a proxy's request has no Host, and is no valid
    HTTP/1.1 request. *)
Theorem host_gone_invalid lv px q q' : FwdReq lv px q q' -> HostNamed q ->
  field_values s_host (req_fields q') = [] /\ host_ok (snd (req_version q')) (req_fields q') = false.
Proof.
  intros F [A N]. pose proof (fq_host_gone _ _ _ _ F A N) as E. split; [exact E|].
  rewrite (fq_version _ _ _ _ F). unfold host_ok. rewrite E. reflexivity.
Qed.
Corollary proxy_host_named_unsent lv px q : HostNamed q -> ~ exists q', FwdReq lv px q q' /\ host_ok (snd (req_version q')) (req_fields q') = true.
Proof. intros H (q' & F & Ok). rewrite (proj2 (host_gone_invalid _ _ _ _ F H)) in Ok. discriminate Ok. Qed.
(** 4: a gateway asks as a user agent, with one Host of its own request. *)
Theorem gateway_host lv px cl q q' : GwReq lv px cl q q' -> exists h, field_values s_host (req_fields q') = [h].
Proof.
  intros G. destruct (gq_agent _ _ _ _ _ G) as (Ok & _). pose proof (ser_ok_host_one _ (client_ok_ser _ Ok)) as L.
  destruct (field_values s_host (req_fields q')) as [|h [|? ?]]; cbn in L; try discriminate L. exists h. reflexivity.
Qed.
