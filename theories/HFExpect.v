(** * HF-III-E, Expect and early responses (HF131 to HF140; RFC 9110 §10.1.1, §15.2; RFC 9112 §9.3, §9.5)

    One exchange, both ends, in time.  The client writes its request
    piece by piece and may hold the content back after the header section
    until it sees a 100 (Continue) or gives up waiting; the server
    receives what was written, acts on the header section as soon as it
    has it, decides interim and final responses, and writes them piece by
    piece; the client receives and reads them.  Either side may stop or
    close at any time.

    Each of the events the review asks to keep apart is a property of a
    state ([HeadSent], [HeadIn], [BodyBegun], [BodySent], [BodyIn],
    [Decided], [Written], [Received], [Stopped], [Ended]), and a step
    changes one thing at a time, so that one run shows them one after
    the other.

    - [XStep]: the steps, with what each side must or may do;
    - [xrun_inv]: on every run what was received was written, what the
      client read is what the server decided ([received_decided]), the
      responses decided are interim ones and at most one final, in that
      order ([decided_group]: a [HFDuplex.Wrote] group, as in HF-III-D);
    - [held_until]: a client that waits sends no content before it has a
      100, a final response, or has given up waiting;
    - [owed_answered]: a server that had the header section of an
      expecting request bare goes on only with a 100 or a final response
      decided: another 1xx does not do, nor does content that came later
      ([due_kept]); its final response then rests on the header section
      alone ([X_final], [x_by]);
    - [next_kept]: a server that keeps the connection after its final
      response has read all of the request (RFC 9112 §9.3), and the
      request and the responses let the connection persist (§9.6);
    - [no_1xx_old], [continue_first]: no 1xx, 101 included, to HTTP/1.0;
      a 100 before a 101;
    - [Settled]: what a finished exchange owes (no waiting for ever, a
      final response after a 100, reading what came, closing after a
      response that closes), kept apart from what each step allows;
      [settle_any]: every prefix can be finished;
    - [CompliantXRun]: the plan, the client's request ([ClientReq]), its
      waiting ([WaitOk]) and the run, together. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Server ClientReq HFContext HFClient HFProxy HFRequestFields HFOctets HFServerRead HFClientRead HFPersist HFDuplex HFGiven HFMulti.
Import ListNotations.

(** ** The request the client means to send

    [x_hd] is its header section and [x_bd] what follows it: the request
    is [x_hd ++ x_bd]. *)
Record xplan := mkPlan { x_q : request; x_hd : bytes; x_bd : bytes; x_cl : bool }.
Definition x_all (p : xplan) : bytes := x_hd p ++ x_bd p.
Definition PlanOk (p : xplan) : Prop :=
  ReqOctets strict (x_all p) (x_q p) (x_cl p) /\ x_hd p <> [] /\
  exists fs, forall z, Head strict (x_hd p ++ z) (req_method (x_q p), req_target (x_q p), req_version (x_q p)) fs z.
(** Three things are kept apart.  [follows]: octets of the message come
    after the header section, as its framing says (a Content-Length that
    is not 0, or chunked coding, even of empty content); [has_content]:
    the content itself is not empty; the framing is [HFOctets.req_kind].
    Content needs octets ([content_follows]); octets do not need content
    (chunked coding of nothing).  What a server owes is decided by what
    follows: a client that waits holds those octets back. *)
Definition follows (p : xplan) : bool := negb (is_nil (x_bd p)).
Definition has_content (p : xplan) : bool := negb (is_nil (req_body (x_q p))).

(** ** Both ends *)
Record xst := mkX {
  cw : bytes;        (* the client has written *)
  c_hold : bool;     (* it holds the content back *)
  c_timed : bool;    (* it gave up waiting *)
  c_stop : bool;     (* it sends no more *)
  c_shut : bool;     (* it closed the connection *)
  cr : bytes;        (* it has received *)
  cc : bytes;        (* it has read, of what it received *)
  got : list response;
  sr : bytes;        (* the server has received *)
  s_go : bool;       (* it acted on the header section *)
  dec : list (response * bytes);   (* the responses it decided, with their texts *)
  sw : bytes;        (* it has written *)
  s_shut : bool;     (* it closed *)
  s_next : bool;     (* it is done with this exchange and keeps the connection *)
  s_bare : bool      (* it once had the header section and nothing after it *)
}.
Definition texts (d : list (response * bytes)) : bytes := concat (map snd d).
Definition final_of (d : list (response * bytes)) : bool := existsb (fun e => negb (interim (rsp_status (fst e)))) d.
Definition final_got (l : list response) : bool := existsb (fun r => negb (interim (rsp_status r))) l.
Definition is_100 (r : response) : bool := Nat.eqb (rsp_status r) 100.
(** The status class 1xx, 101 included; [Response.interim] leaves 101 out,
    since after it the connection is no longer HTTP/1.1. *)
Definition is_1xx (st : nat) : bool := (100 <=? st) && (st <? 200).

(** [x_by b r]: having received the octets [b] of the request, the
    application may answer with the final response [r].  It is the
    application's, as [By] is in HF-II-D's [HeadAct].  [x_relay]: the
    server is a proxy that forwards (HF-F83); the final responses it
    decides are then not all its own, and what they rest on is stated
    where the proxy is ([HFProxyRun]): for an origin server ([x_relay]
    false) it is stated here. *)
Record xcfg := mkXcfg { x_lv : level; x_ro : rrole; x_wt : waiting; x_by : bytes -> response -> Prop; x_relay : bool }.
Definition xinit (c : xcfg) : xst := mkX [] (wt_waits (x_wt c)) false false false [] [] [] [] false [] [] false false false.

(** What answers an expectation: a 100, or a final response; another 1xx
    (a 103, say) does not.  [Due]: the server owes that answer, for it had
    the header section of a request that expects 100-continue and nothing
    after it: waiting for the content after that does not discharge it. *)
Definition Answered (d : list (response * bytes)) : Prop := exists e, In e d /\ (is_100 (fst e) = true \/ interim (rsp_status (fst e)) = false).
Definition Due (p : xplan) (s : xst) : Prop := Owed (x_q p) (follows p) /\ s_bare s = true.

(** The events, each a fact about a state. *)
Definition HeadSent (p : xplan) (s : xst) : Prop := Starts (x_hd p) (cw s).
Definition HeadIn (p : xplan) (s : xst) : Prop := Starts (x_hd p) (sr s).
Definition BodyBegun (p : xplan) (s : xst) : Prop := length (x_hd p) < length (cw s).
Definition BodySent (p : xplan) (s : xst) : Prop := cw s = x_all p.
Definition BodyIn (p : xplan) (s : xst) : Prop := sr s = x_all p.
Definition Decided (s : xst) (i : nat) : Prop := i < length (dec s).
Definition Written (s : xst) (i : nat) : Prop := i < length (dec s) /\ Starts (texts (firstn (S i) (dec s))) (sw s).
Definition Received (s : xst) (i : nat) : Prop := i < length (got s).
(** The writing of the i-th response has begun. *)
Definition Begun (s : xst) (i : nat) : Prop := i < length (dec s) /\ length (texts (firstn i (dec s))) < length (sw s).
Definition ClosingSeen (s : xst) : Prop := exists r, In r (got s) /\ interim (rsp_status r) = false /\ says_close (rsp_fields r) = true.
Definition Stopped (s : xst) : Prop := c_stop s = true \/ c_shut s = true \/ s_shut s = true.
Definition Ended (s : xst) : Prop := c_shut s = true /\ s_shut s = true.

Section Steps.
Variable c : xcfg.
Variable p : xplan.
Let q := x_q p.
Let m := req_method (x_q p).

Inductive XStep (s : xst) : xst -> Prop :=
(** The client writes the next octets of its request; holding the
    content back, only of the header section.  At the SHOULD level it
    writes no more once it has read a final response that closes the
    connection (RFC 9112 §9.5). *)
| X_write v : c_stop s = false -> c_shut s = false -> v <> [] -> Starts (cw s ++ v) (x_all p) ->
    (c_hold s = true -> length (cw s ++ v) <= length (x_hd p)) -> (x_lv c = Should -> ~ ClosingSeen s) ->
    XStep s (mkX (cw s ++ v) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
(** It stops holding back: the server answered, ... *)
| X_go : c_hold s = true -> (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) ->
    XStep s (mkX (cw s) false (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
(** ... or it waited long enough, by its own clock (RFC 9110 §10.1.1:
    it need not wait any particular time). *)
| X_timeout : c_hold s = true -> wt_forever (x_wt c) = false ->
    XStep s (mkX (cw s) false true (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
| X_stop : XStep s (mkX (cw s) (c_hold s) (c_timed s) true (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
| X_cshut : XStep s (mkX (cw s) (c_hold s) (c_timed s) true true (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
(** Octets of the server arrive. *)
| X_crecv v : c_shut s = false -> v <> [] -> Starts (cr s ++ v) (sw s) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s ++ v) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
(** The client reads the next response from what it received and not yet
    read; it reads every 1xx before the final one (RFC 9110 §15.2). *)
| X_read r y x' k : c_shut s = false -> final_got (got s) = false -> cr s = cc s ++ y ++ x' ->
    ClientSays (x_ro c) EOpen m (y ++ x') (CRead r x' k) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s ++ y) (got s ++ [r]) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
(** Octets of the client arrive.  If they make up exactly the header
    section, the server has had it bare. *)
| X_srecv v : v <> [] -> Starts (sr s ++ v) (cw s) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s ++ v) (s_go s) (dec s) (sw s) (s_shut s) (s_next s)
      (s_bare s || Nat.eqb (length (sr s ++ v)) (length (x_hd p))))
(** With the whole header section, the server decides an interim
    response: never to an HTTP/1.0 client, never one that closes.  Only a
    100 lets it go on: another 1xx answers nothing. *)
| X_interim r t k : HeadIn p s -> s_shut s = false -> final_of (dec s) = false -> 1 <= snd (req_version q) ->
    interim (rsp_status r) = true -> says_close (rsp_fields r) = false -> RspOctets rstrict m t r k ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s || is_100 r) (dec s ++ [(r, t)]) (sw s) (s_shut s) (s_next s) (s_bare s))
(** ... or its final response, at any time once it has the header
    section, whether or not the content has come, as the application
    may on what has come ([x_by]); owing an answer it has not given, on
    the method, the target and the header section alone (RFC 9110
    §10.1.1).  Both are an origin server's: a proxy's are in
    [HFProxyRun.PStep].  A 101 only to HTTP/1.1 and a request that offers an
    upgrade, and after a 100 if the request expects one (RFC 9110 §7.8). *)
| X_final r t k : HeadIn p s -> s_shut s = false -> final_of (dec s) = false -> interim (rsp_status r) = false ->
    (rsp_status r = 101 -> 1 <= snd (req_version q) /\ offers_upgrade q = true /\ (expects q = true -> exists e, In e (dec s) /\ is_100 (fst e) = true)) ->
    (x_relay c = false -> x_by c (sr s) r) -> (x_relay c = false -> Due p s -> ~ Answered (dec s) -> x_by c (x_hd p) r) ->
    RspOctets rstrict m t r k ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) true (dec s ++ [(r, t)]) (sw s) (s_shut s) (s_next s) (s_bare s))
(** ... or it goes on reading without a response: not if it owes an
    answer to an expectation, unless content came with the header
    section, before the server had it bare (RFC 9110 §10.1.1). *)
| X_readon : HeadIn p s -> s_go s = false -> (~ Owed q (follows p) \/ (s_bare s = false /\ length (x_hd p) < length (sr s))) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) true (dec s) (sw s) (s_shut s) (s_next s) (s_bare s))
(** It writes the next octets of what it decided. *)
| X_swrite v : s_shut s = false -> v <> [] -> Starts (sw s ++ v) (texts (dec s)) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s ++ v) (s_shut s) (s_next s) (s_bare s))
| X_sshut : XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) true (s_next s) (s_bare s))
(** It is done with the exchange and keeps the connection: its final
    response is all written, it has read the whole request (RFC 9112
    §9.3), the request lets the connection persist (HF-III-C's
    [ReqPersists]), and the responses leave it open: as a group of
    HF-III-D their connection is [CKeep], so none says "close" and none
    is a 101 (RFC 9112 §9.6, RFC 9110 §15.2.2). *)
| X_next : s_shut s = false -> s_go s = true -> final_of (dec s) = true -> sw s = texts (dec s) -> sr s = x_all p ->
    ReqPersists false q -> Wrote m (offers_upgrade q) (map fst (dec s)) (texts (dec s)) false CKeep ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) true (s_bare s)).
End Steps.

Inductive XRun (c : xcfg) (p : xplan) (s : xst) : xst -> Prop :=
| XR_here : XRun c p s s
| XR_step s1 s2 : XRun c p s s1 -> XStep c p s1 s2 -> XRun c p s s2.
Lemma xrun_one c p s s' : XStep c p s s' -> XRun c p s s'.
Proof. intros H. exact (XR_step _ _ _ _ _ (XR_here _ _ _) H). Qed.
Lemma xrun_trans c p s1 s2 s3 : XRun c p s1 s2 -> XRun c p s2 s3 -> XRun c p s1 s3.
Proof. intros H. induction 1 as [|s3 s4 _ IH S1]; [exact H|exact (XR_step _ _ _ _ _ IH S1)]. Qed.

(** ** What the server decided *)
Inductive DecOk (m : bytes) (up : bool) : list (response * bytes) -> Prop :=
| DO_nil : DecOk m up []
| DO_interim l r t k : DecOk m up l -> final_of l = false -> RspOctets rstrict m t r k -> interim (rsp_status r) = true -> says_close (rsp_fields r) = false ->
    DecOk m up (l ++ [(r, t)])
| DO_final l r t k : DecOk m up l -> final_of l = false -> RspOctets rstrict m t r k -> interim (rsp_status r) = false -> (rsp_status r = 101 -> up = true) ->
    DecOk m up (l ++ [(r, t)]).

Lemma texts_app l l' : texts (l ++ l') = texts l ++ texts l'.
Proof. unfold texts. rewrite map_app, concat_app. reflexivity. Qed.
Lemma texts_one r t : texts [(r, t)] = t.
Proof. unfold texts. cbn. apply app_nil_r. Qed.
Lemma final_of_snoc l r t : final_of (l ++ [(r, t)]) = final_of l || negb (interim (rsp_status r)).
Proof. unfold final_of. rewrite existsb_app. cbn. rewrite orb_false_r. reflexivity. Qed.
Lemma decok_itext m up d : DecOk m up d -> final_of d = false -> IText m (map fst d) (texts d).
Proof.
  induction 1 as [|l r t k D IH F U I N|l r t k D IH F U I Up]; intros G; [constructor| |].
  - rewrite map_app, texts_app, texts_one. exact (IT_snoc _ _ _ r t k (IH F) U I N).
  - rewrite final_of_snoc, F, I in G. discriminate G.
Qed.
Lemma decok_each m up d e : DecOk m up d -> In e d -> exists k, RspOctets rstrict m (snd e) (fst e) k.
Proof.
  induction 1 as [|l r t k D IH F U I N|l r t k D IH F U I Up]; [intros []| |]; intros X; apply in_app_or in X as [X|[<-|[]]]; auto; exists k; exact U.
Qed.

(** HF136, HF140: the responses decided for the request, once there is a
    final one, are one group as HF-III-D has it: interim ones that do not
    close, then the final one, and their texts in that order. *)
Theorem decided_group m up d : DecOk m up d -> final_of d = true -> exists k, Wrote m up (map fst d) (texts d) false k.
Proof.
  induction 1 as [|l r t k D IH F U I N|l r t k D IH F U I Up]; intros G; [discriminate G| |].
  - rewrite final_of_snoc, F, I in G. discriminate G.
  - exists k. rewrite map_app, texts_app, texts_one. exact (itext_wrote _ _ _ _ _ _ _ _ (decok_itext _ _ _ D F) (W_final _ _ r t k U I Up)).
Qed.

(** ** What holds on every run *)
Lemma starts_app (a b z : bytes) : Starts a b -> Starts a (b ++ z).
Proof. intros (t & ->). exists (t ++ z). symmetry. apply app_assoc. Qed.
Lemma starts_trans (a b d : bytes) : Starts a b -> Starts b d -> Starts a d.
Proof. intros (t & ->) (t' & ->). exists (t ++ t'). symmetry. apply app_assoc. Qed.
Lemma starts_len (a b : bytes) : Starts a b -> length a <= length b.
Proof. intros (t & ->). rewrite length_app. lia. Qed.
Lemma starts_refl (a : bytes) : Starts a a.
Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma starts_nil (a : bytes) : Starts [] a.
Proof. exists a. reflexivity. Qed.
Lemma texts_firstn_le d i n : i <= n -> Starts (texts (firstn i d)) (texts (firstn n d)).
Proof.
  intros L. rewrite <- (firstn_skipn i (firstn n d)), firstn_firstn, Nat.min_l by exact L. rewrite texts_app. exists (texts (skipn i (firstn n d))). reflexivity.
Qed.

Lemma answered_app d l : Answered d -> Answered (d ++ l).
Proof. intros (e & I & P). exists e. split; [apply in_or_app; left; exact I|exact P]. Qed.
Lemma one_xx_final st : is_1xx st = true -> interim st = false -> st = 101.
Proof. unfold is_1xx, interim. intros A B. rewrite A in B. cbn in B. destruct (st =? 101) eqn:E; [apply Nat.eqb_eq; exact E|discriminate B]. Qed.
Lemma first100_snoc (d : list (response * bytes)) x (B : Prop) :
  (forall j e, nth_error d j = Some e -> rsp_status (fst e) = 101 -> B -> exists i e', i < j /\ nth_error d i = Some e' /\ is_100 (fst e') = true) ->
  (rsp_status (fst x) = 101 -> B -> exists e', In e' d /\ is_100 (fst e') = true) ->
  forall j e, nth_error (d ++ [x]) j = Some e -> rsp_status (fst e) = 101 -> B -> exists i e', i < j /\ nth_error (d ++ [x]) i = Some e' /\ is_100 (fst e') = true.
Proof.
  intros H1 H2 j e N S Bx. destruct (Nat.lt_ge_cases j (length d)) as [L|L].
  - rewrite nth_error_app1 in N by exact L. destruct (H1 j e N S Bx) as (i & e' & Li & Ni & Pi). exists i, e'. split; [exact Li|]. rewrite nth_error_app1 by lia. split; [exact Ni|exact Pi].
  - rewrite nth_error_app2 in N by exact L. destruct (j - length d) as [|n] eqn:Ej; [|destruct n; discriminate N]. cbn in N. injection N as <-.
    destruct (H2 S Bx) as (e' & I & P). apply In_nth_error in I as (i & Ni). assert (Li : i < length d) by (apply nth_error_Some; congruence).
    exists i, e'. split; [lia|]. rewrite nth_error_app1 by exact Li. split; [exact Ni|exact P].
Qed.
Lemma rsp101_tunnel rp m u r k : RspOctets rp m u r k -> rsp_status r = 101 -> k = CTunnel.
Proof.
  intros U S. destruct (U false) as [_ H]. specialize (H []). inversion H as [x maj minor st rs fs x1 body tr x' c0 c1 Hh Hm Hb Hc]; subst. cbn in S. subst st.
  apply rsp_kind_reads in Hb as (_ & _ & T). unfold rsp_kind, tunnel in T. rewrite orb_true_r in T. pose proof (proj2 T eq_refl) as E. rewrite E in Hc. exact Hc.
Qed.
Lemma wrote_101 m up ws w k r : Wrote m up ws w false k -> In r ws -> rsp_status r = 101 -> k = CTunnel.
Proof.
  remember false as d eqn:Ed. intros H. revert Ed. induction H as [r0 u k U I0 _|r0 u|r0 u k0 ws w d k U I0 _ _ IH]; intros Ed X S.
  - destruct X as [<-|[]]. exact (rsp101_tunnel _ _ _ _ _ U S).
  - discriminate Ed.
  - destruct X as [<-|X]; [rewrite S in I0; discriminate I0|exact (IH Ed X S)].
Qed.
Lemma rspoctets_nonempty rp m u r k : RspOctets rp m u r k -> u <> [].
Proof. intros U. exact (proj1 (U false)). Qed.

Record XInv (c : xcfg) (p : xplan) (s : xst) : Prop := {
  xi_req : Starts (sr s) (cw s) /\ Starts (cw s) (x_all p);
  xi_rsp : Starts (sw s) (texts (dec s)) /\ Starts (cr s) (sw s) /\ Starts (cc s) (cr s);
  xi_read : length (got s) <= length (dec s) /\ cc s = texts (firstn (length (got s)) (dec s)) /\
    Forall2 rsp_sim (firstn (length (got s)) (map fst (dec s))) (got s);
  xi_hold : c_hold s = true -> length (cw s) <= length (x_hd p);
  xi_why : wt_waits (x_wt c) = true -> c_hold s = false -> (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) \/ c_timed s = true;
  xi_head : (dec s <> [] \/ s_go s = true) -> HeadIn p s;
  xi_dec : DecOk (req_method (x_q p)) (offers_upgrade (x_q p)) (dec s);
  xi_owed : s_go s = true -> Answered (dec s) \/ ~ Owed (x_q p) (follows p) \/ (s_bare s = false /\ length (x_hd p) < length (sr s));
  xi_old : snd (req_version (x_q p)) = 0 -> forall e, In e (dec s) -> is_1xx (rsp_status (fst e)) = false;
  xi_101 : forall j e, nth_error (dec s) j = Some e -> rsp_status (fst e) = 101 -> expects (x_q p) = true ->
    exists i e', i < j /\ nth_error (dec s) i = Some e' /\ is_100 (fst e') = true;
  xi_next : s_next s = true -> sr s = x_all p /\ final_of (dec s) = true /\ sw s = texts (dec s) /\ ReqPersists false (x_q p) /\
    Wrote (req_method (x_q p)) (offers_upgrade (x_q p)) (map fst (dec s)) (texts (dec s)) false CKeep
}.

Lemma xinv_init c p : XInv c p (xinit c).
Proof.
  split; cbn [cw sr sw cr cc got dec c_hold c_timed s_go s_next s_bare xinit].
  all: try solve [split; [apply starts_nil|apply starts_nil]|split; [apply starts_nil|split; apply starts_nil]|split; [cbn; lia|split; [reflexivity|constructor]]
    |intros; cbn; lia|intros H X; rewrite H in X; discriminate X|intros [X|X]; [contradiction|discriminate X]|intros X; discriminate X|constructor|intros _ _ []|intros _ []
    |intros j e X; destruct j; discriminate X].
Qed.

Ltac xproj := cbn [cw c_hold c_timed c_stop c_shut cr cc got sr s_go dec sw s_shut s_next s_bare] in *.

Lemma read_step c p s r y x' k : XInv c p s -> cr s = cc s ++ y ++ x' -> ClientSays (x_ro c) EOpen (req_method (x_q p)) (y ++ x') (CRead r x' k) ->
  exists e, nth_error (dec s) (length (got s)) = Some e /\ snd e = y /\ rsp_sim (fst e) r.
Proof.
  intros I E Hr. destruct (xi_rsp _ _ _ I) as ((z1 & Ew) & (z2 & Ec) & _). destruct (xi_read _ _ _ I) as (Ln & Cc & _).
  set (n := length (got s)) in *.
  assert (T : texts (skipn n (dec s)) = y ++ x' ++ (z2 ++ z1)).
  { pose proof (firstn_skipn n (dec s)) as F. apply (f_equal texts) in F. rewrite texts_app, <- Cc, Ew, Ec, E in F. rewrite <- !app_assoc in F. apply app_inv_head in F. rewrite <- F. reflexivity. }
  destruct (skipn n (dec s)) as [|e rest] eqn:Sk.
  - exfalso. cbn in T. symmetry in T. apply app_eq_nil in T as [Ey T]. apply app_eq_nil in T as [Ex _]. subst. inversion Hr as [? ? ? R| | | | |]; subst. exact (resp_nonempty _ _ _ _ _ _ R).
  - assert (Ne : nth_error (dec s) n = Some e).
    { rewrite <- (firstn_skipn n (dec s)), Sk, nth_error_app2; rewrite length_firstn, Nat.min_l by lia; [rewrite Nat.sub_diag; reflexivity|lia]. }
    destruct (decok_each _ _ _ e (xi_dec _ _ _ I) (nth_error_In _ _ Ne)) as (k0 & U).
    unfold texts in T. cbn [map concat] in T. fold (texts rest) in T. rewrite app_assoc in T.
    destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U T Hr) as (V & Z & u' & Eu).
    assert (Ey : u' = y) by (symmetry; exact (app_inv_tail _ _ _ Eu)). subst u'.
    exists e. split; [exact Ne|]. split; [|exact V]. rewrite Z, <- app_assoc in T. exact (app_inv_tail _ _ _ T).
Qed.

Lemma xstep_inv c p s s' : XInv c p s -> XStep c p s s' -> XInv c p s'.
Proof.
  intros I H. destruct I as [[R1 R2] [W1 [W2 W3]] [D1 [D2 D3]] Ho Hw Hh Hd Hy Hl H101 Hn].
  destruct H as [v Cs Cx Nv Sv Hv Sh|Hc Ex|Hc Fv| | |v Cx Nv Sv|r y x' k Cx Fg E Hr|v Nv Sv|r t k Hi Sx Fd V I0 N0 U|r t k Hi Sx Fd I0 U01 B1 B2 U|Hi G0 Ow|v Sx Nv Sv| |Sx G0 Fd Ew Ea Pq Wk]; xproj.
  - (* write *) split; xproj; auto. split; [exact (starts_app _ _ _ R1)|exact Sv].
  - split; xproj; auto; try solve [intros X; discriminate X|intros _ _; left; exact Ex].
  - split; xproj; auto; try solve [intros X; discriminate X|intros _ _; right; reflexivity].
  - split; xproj; auto; try solve [split; auto].
  - split; xproj; auto; try solve [split; auto].
  - split; xproj; auto. split; [exact W1|split; [exact Sv|exact (starts_app _ _ _ W3)]].
  - (* read *)
    assert (I : XInv c p s) by (split; auto; split; auto).
    destruct (read_step _ _ _ _ _ _ _ I E Hr) as ((r0 & t0) & Ne & Et & V). cbn [fst snd] in *. subst t0.
    assert (Lt : length (got s) < length (dec s)) by (apply nth_error_Some; congruence).
    split; xproj; auto.
    + split; [exact W1|split; [exact W2|]]. rewrite E, app_assoc. exists x'. reflexivity.
    + rewrite length_app. cbn [length]. replace (length (got s) + 1) with (S (length (got s))) by lia. split; [lia|split].
      * rewrite (firstn_S_nth _ _ _ Ne), texts_app, texts_one, D2. reflexivity.
      * assert (Nm : nth_error (map fst (dec s)) (length (got s)) = Some r0) by (rewrite nth_error_map, Ne; reflexivity).
        rewrite (firstn_S_nth _ _ _ Nm). apply Forall2_app; [exact D3|constructor; [exact V|constructor]].
    + intros Wt Hc. destruct (Hw Wt Hc) as [(r1 & I1 & P1)|T]; [left; exists r1; split; [apply in_or_app; left; exact I1|exact P1]|right; exact T].
  - (* the server receives *) split; xproj; auto; try solve [intros X; unfold HeadIn in *; xproj; exact (starts_app _ _ _ (Hh X))].
    + intros X. destruct (Hy X) as [Y|[Y|[Y1 Y2]]]; [left; exact Y|right; left; exact Y|right; right]. rewrite Y1. cbn [orb]. rewrite length_app.
      split; [apply Nat.eqb_neq; lia|lia].
    + intros X. destruct (Hn X) as [Ea _]. exfalso. destruct Sv as (z & Ez). destruct R2 as (z' & Ez'). rewrite Ez, Ea in Ez'.
      apply (f_equal (@length _)) in Ez'. rewrite !length_app in Ez'. destruct v; [contradiction|cbn in Ez'; lia].
  - (* interim *) split; xproj; auto.
    all: try solve [split; [rewrite texts_app; exact (starts_app _ _ _ W1)|auto]
      |rewrite length_app; split; [lia|]; rewrite firstn_app_le by lia; split; [exact D2|]; rewrite map_app, firstn_app_le by (rewrite length_map; lia); exact D3
      |exact (DO_interim _ _ _ r t k Hd Fd U I0 N0)
      |intros _; exact Hi
      |intros Z e X; apply in_app_or in X as [X|[<-|[]]]; [exact (Hl Z e X)|cbn in *; lia]
      |intros X; destruct (Hn X) as [_ [F _]]; rewrite F in Fd; discriminate Fd].
    + intros X. destruct (is_100 r) eqn:E1.
      * left. exists (r, t). split; [apply in_or_app; right; left; reflexivity|left; exact E1].
      * rewrite orb_false_r in X. destruct (Hy X) as [Y|Y]; [left; exact (answered_app _ _ Y)|right; exact Y].
    + apply first100_snoc; [exact H101|]. cbn [fst]. intros S1. rewrite S1 in I0. discriminate I0.
  - (* final *) split; xproj; auto.
    all: try solve [split; [rewrite texts_app; exact (starts_app _ _ _ W1)|auto]
      |rewrite length_app; split; [lia|]; rewrite firstn_app_le by lia; split; [exact D2|]; rewrite map_app, firstn_app_le by (rewrite length_map; lia); exact D3
      |exact (DO_final _ _ _ r t k Hd Fd U I0 (fun X => proj1 (proj2 (U01 X))))
      |intros _; exact Hi
      |intros X; destruct (Hn X) as [_ [F _]]; rewrite F in Fd; discriminate Fd].
    + intros _. left. exists (r, t). split; [apply in_or_app; right; left; reflexivity|right; exact I0].
    + intros Z e X. apply in_app_or in X as [X|[<-|[]]]; [exact (Hl Z e X)|]. cbn [fst]. destruct (is_1xx (rsp_status r)) eqn:E1; [|reflexivity].
      pose proof (proj1 (U01 (one_xx_final _ E1 I0))) as L. lia.
    + apply first100_snoc; [exact H101|]. cbn [fst]. intros S1 Ex. exact (proj2 (proj2 (U01 S1)) Ex).
  - (* read on *) split; xproj; auto; try solve [intros _; exact Hi|intros _; right; exact Ow].
  - split; xproj; auto; try solve [split; [exact Sv|split; [exact (starts_trans _ _ _ W2 (starts_app _ _ _ (starts_refl _)))|exact W3]]].
    intros X. destruct (Hn X) as (_ & _ & Ew & _). exfalso. rewrite Ew in Sv. apply starts_len in Sv. rewrite length_app in Sv. destruct v; [contradiction|cbn in Sv; lia].
  - split; xproj; auto.
  - split; xproj; auto; try solve [intros _; repeat split; assumption].
Qed.

Theorem xrun_inv c p s : XRun c p (xinit c) s -> XInv c p s.
Proof. induction 1 as [|s1 s2 _ IH H]; [apply xinv_init|exact (xstep_inv _ _ _ _ IH H)]. Qed.

(** ** The events come in order *)
Section Run.
Variables (c : xcfg) (p : xplan) (s : xst).
Hypothesis R : XRun c p (xinit c) s.
Let I := xrun_inv c p s R.

(** Received, the header section was sent; all of the request received,
    all of it was sent. *)
Theorem head_in_sent : HeadIn p s -> HeadSent p s.
Proof. intros H. exact (starts_trans _ _ _ H (proj1 (xi_req _ _ _ I))). Qed.
Theorem body_in_sent : BodyIn p s -> BodySent p s.
Proof.
  unfold BodyIn, BodySent. intros E. destruct (xi_req _ _ _ I) as [A B]. rewrite E in A.
  pose proof (starts_len _ _ A) as L1. pose proof (starts_len _ _ B) as L2. destruct A as (z & Ez). rewrite Ez, length_app in L2.
  destruct z; [rewrite app_nil_r in Ez; exact Ez|cbn in L2; lia].
Qed.
(** A response is decided only once the header section is in. *)
Theorem decided_head i : Decided s i -> HeadIn p s.
Proof. intros L. apply (xi_head _ _ _ I). left. intros E. unfold Decided in L. rewrite E in L. cbn in L. lia. Qed.
(** Received, it was written; written, its writing had begun; begun, it
    was decided.  Deciding a response and sending it are two events. *)
Theorem received_written i : Received s i -> Written s i.
Proof.
  intros L. unfold Received in L. destruct (xi_read _ _ _ I) as (Ln & Cc & _). destruct (xi_rsp _ _ _ I) as (_ & A & B).
  split; [unfold Decided; lia|]. refine (starts_trans _ _ _ (texts_firstn_le _ (S i) (length (got s)) ltac:(lia)) _). rewrite <- Cc. exact (starts_trans _ _ _ B A).
Qed.
Theorem written_begun i : Written s i -> Begun s i.
Proof.
  intros [L W]. split; [exact L|]. destruct (nth_error (dec s) i) as [[r0 t0]|] eqn:Ne; [|apply nth_error_None in Ne; lia].
  rewrite (firstn_S_nth _ _ _ Ne), texts_app, texts_one in W. apply starts_len in W. rewrite length_app in W.
  destruct (decok_each _ _ _ (r0, t0) (xi_dec _ _ _ I) (nth_error_In _ _ Ne)) as (k & U). apply rspoctets_nonempty in U. cbn [snd] in U. destruct t0; [contradiction|cbn in W; lia].
Qed.
Theorem begun_decided i : Begun s i -> Decided s i.
Proof. intros [L _]. exact L. Qed.
Theorem written_decided i : Written s i -> Decided s i.
Proof. intros [L _]. exact L. Qed.
(** Responses go out in the order decided: the i-th is written before
    any later one. *)
Theorem written_before i j : Written s j -> i <= j -> Written s i.
Proof. intros [L W] Le. split; [lia|]. exact (starts_trans _ _ _ (texts_firstn_le _ (S i) (S j) ltac:(lia)) W). Qed.
(** HF136, HF140: what the client read is, response by response and
    octet by octet, what the server decided and wrote, in order: its i-th
    read response is the i-th decided one (up to how the fields are
    written), and it consumed exactly their texts. *)
Theorem received_decided : Forall2 rsp_sim (firstn (length (got s)) (map fst (dec s))) (got s) /\ cc s = texts (firstn (length (got s)) (dec s)) /\ Starts (cc s) (sw s).
Proof. destruct (xi_read _ _ _ I) as (_ & A & B). destruct (xi_rsp _ _ _ I) as (_ & C & D). split; [exact B|split; [exact A|exact (starts_trans _ _ _ D C)]]. Qed.
Theorem decided_one_group : final_of (dec s) = true -> exists k, Wrote (req_method (x_q p)) (offers_upgrade (x_q p)) (map fst (dec s)) (texts (dec s)) false k.
Proof. exact (decided_group _ _ _ (xi_dec _ _ _ I)). Qed.

(** ** The client and the expectation (HF132, HF134, HF135)

    A client that waits sends none of the content until it has a 100 or
    a final response, or it gave up waiting. *)
Theorem held_until : wt_waits (x_wt c) = true -> BodyBegun p s ->
  (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) \/ c_timed s = true.
Proof.
  intros Wt B. apply (xi_why _ _ _ I Wt). destruct (c_hold s) eqn:H; [|reflexivity]. pose proof (xi_hold _ _ _ I H). unfold BodyBegun in B. lia.
Qed.
(** At the SHOULD level a client that waits CAN stop waiting at every
    point: one step does it.  That it does is not this theorem: it is the
    clause of [Settled] (RFC 9110 §10.1.1, "SHOULD NOT wait for an
    indefinite period"). *)
Theorem wait_ends lv q w : WaitOk lv q w -> lv = Should -> x_wt c = w -> c_hold s = true -> exists s', XStep c p s s' /\ c_hold s' = false.
Proof. intros [_ F] V E H. eexists. split; [apply X_timeout; [exact H|rewrite E; exact (F V)]|reflexivity]. Qed.

(** ** The server and the expectation (HF133)

    A server that had the header section of an expecting request bare
    goes past it only with a 100 or a final response decided: another
    1xx does not do, and the content coming later does not either (RFC
    9110 §10.1.1: it does not wait for the content). *)
Theorem owed_answered : s_go s = true -> Due p s -> Answered (dec s).
Proof.
  intros G [O B]. destruct (xi_owed _ _ _ I G) as [A|[N|[B' _]]]; [exact A|contradiction|congruence].
Qed.
Theorem other_interim_alone : Due p s -> (forall e, In e (dec s) -> is_100 (fst e) = false /\ interim (rsp_status (fst e)) = true) -> s_go s = false.
Proof.
  intros D H. destruct (s_go s) eqn:G; [|reflexivity]. destruct (owed_answered G D) as (e & X & [P|P]); destruct (H e X) as [A B]; congruence.
Qed.
(** Without it, the server only reads on when content came with the
    header section. *)
Theorem readon_early : s_go s = true -> Owed (x_q p) (follows p) -> ~ Answered (dec s) -> s_bare s = false /\ length (x_hd p) < length (sr s).
Proof. intros G O N. destruct (xi_owed _ _ _ I G) as [A|[X|X]]; [contradiction|contradiction|exact X]. Qed.
(** No 1xx at all, 101 included, to an HTTP/1.0 client (RFC 9110 §15.2). *)
Theorem no_1xx_old : snd (req_version (x_q p)) = 0 -> forall e, In e (dec s) -> is_1xx (rsp_status (fst e)) = false.
Proof. exact (xi_old _ _ _ I). Qed.
(** A 100 before a 101, as decided and as written, to a request that
    expects one (RFC 9110 §7.8). *)
Theorem continue_first j e : nth_error (dec s) j = Some e -> rsp_status (fst e) = 101 -> expects (x_q p) = true ->
  exists i e', i < j /\ nth_error (dec s) i = Some e' /\ is_100 (fst e') = true /\ (Written s j -> Written s i).
Proof.
  intros N S X. destruct (xi_101 _ _ _ I j e N S X) as (i & e' & L & Ni & P). exists i, e'. split; [exact L|split; [exact Ni|split; [exact P|]]].
  intros W. exact (written_before i j W ltac:(lia)).
Qed.

(** ** After the final response (HF137 to HF139)

    A server that keeps the connection has read all of the request, and
    so all of it was sent, has written all of its responses, and did so
    only where HF-III-C lets the connection persist: the request lets it,
    no response says "close", none switches (RFC 9112 §9.3, §9.6). *)
Theorem next_kept : s_next s = true ->
  BodyIn p s /\ BodySent p s /\ final_of (dec s) = true /\ sw s = texts (dec s) /\
  ReqPersists false (x_q p) /\ says_close (req_fields (x_q p)) = false /\
  (forall e, In e (dec s) -> says_close (rsp_fields (fst e)) = false /\ rsp_status (fst e) <> 101).
Proof.
  intros X. destruct (xi_next _ _ _ I X) as (A & F & W & P & Wk). split; [exact A|split; [exact (body_in_sent A)|]].
  split; [exact F|split; [exact W|split; [exact P|split; [exact (persists_close _ _ _ _ P)|]]]].
  intros e Ie. assert (Im : In (fst e) (map fst (dec s))) by (apply in_map; exact Ie). split.
  - destruct (says_close (rsp_fields (fst e))) eqn:C; [|reflexivity]. destruct (wrote_says_close _ _ _ _ _ _ _ Wk Im C eq_refl).
  - intros S. pose proof (wrote_101 _ _ _ _ _ _ Wk Im S) as T. discriminate T.
Qed.
Theorem next_needs_all : s_next s = true -> BodyIn p s /\ BodySent p s /\ final_of (dec s) = true.
Proof. intros X. destruct (next_kept X) as (A & B & F & _). auto. Qed.
(** The reverse cases: a request with "close", a response with "close",
    a switch: the server does not go on to another exchange. *)
Theorem close_req_no_next : says_close (req_fields (x_q p)) = true -> s_next s = false.
Proof. intros C. destruct (s_next s) eqn:X; [|reflexivity]. destruct (next_kept X) as (_ & _ & _ & _ & _ & C' & _). congruence. Qed.
Theorem close_rsp_no_next e : In e (dec s) -> says_close (rsp_fields (fst e)) = true -> s_next s = false.
Proof. intros Ie C. destruct (s_next s) eqn:X; [|reflexivity]. destruct (next_kept X) as (_ & _ & _ & _ & _ & _ & H). destruct (H e Ie) as [C' _]. congruence. Qed.
Theorem switch_no_next e : In e (dec s) -> rsp_status (fst e) = 101 -> s_next s = false.
Proof. intros Ie S. destruct (s_next s) eqn:X; [|reflexivity]. destruct (next_kept X) as (_ & _ & _ & _ & _ & _ & H). destruct (H e Ie) as [_ N]. contradiction. Qed.
(** So a client that stopped before the end leaves the server no way but
    to close. *)
Theorem stopped_no_next s' : XStep c p s s' -> c_stop s = true -> ~ BodySent p s -> s_next s = false -> s_next s' = true -> False.
Proof.
  intros H St Nb Nn Nx. inversion H; subst; cbn [s_next] in *; try congruence. apply Nb. exact (body_in_sent ltac:(assumption)).
Qed.
End Run.

(** ** What stays (HF138, HF139): stopping and closing hold across steps *)
Lemma stop_step c p s s' : XStep c p s s' -> c_stop s = true -> c_stop s' = true /\ cw s' = cw s.
Proof. intros H S. destruct H; cbn [c_stop cw]; auto; congruence. Qed.
Lemma cshut_step c p s s' : XStep c p s s' -> c_shut s = true -> c_shut s' = true /\ cw s' = cw s /\ cc s' = cc s /\ got s' = got s.
Proof. intros H S. destruct H; cbn [c_shut cw cc got]; auto; congruence. Qed.
Lemma sshut_step c p s s' : XStep c p s s' -> s_shut s = true -> s_shut s' = true /\ dec s' = dec s /\ sw s' = sw s /\ s_next s' = s_next s.
Proof. intros H S. destruct H; cbn [s_shut dec sw s_next]; auto; congruence. Qed.
Lemma got_step c p s s' : XStep c p s s' -> exists l, got s' = got s ++ l.
Proof. intros H. destruct H; cbn [got]; solve [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity]. Qed.
Lemma bare_step c p s s' : XStep c p s s' -> s_bare s = true -> s_bare s' = true.
Proof. intros H B. destruct H; cbn [s_bare]; rewrite ?B; reflexivity. Qed.

Theorem stop_kept c p s s' : XRun c p s s' -> c_stop s = true -> c_stop s' = true /\ cw s' = cw s.
Proof. intros H S. induction H as [|s1 s2 _ IH H]; [auto|]. destruct IH as [A B]. destruct (stop_step _ _ _ _ H A) as [C D]. split; congruence. Qed.
Theorem cshut_kept c p s s' : XRun c p s s' -> c_shut s = true -> c_shut s' = true /\ cw s' = cw s /\ cc s' = cc s /\ got s' = got s.
Proof. intros H S. induction H as [|s1 s2 _ IH H]; [auto|]. destruct IH as (A & B & C & D). destruct (cshut_step _ _ _ _ H A) as (A' & B' & C' & D'). repeat split; congruence. Qed.
Theorem sshut_kept c p s s' : XRun c p s s' -> s_shut s = true -> s_shut s' = true /\ dec s' = dec s /\ sw s' = sw s /\ s_next s' = s_next s.
Proof. intros H S. induction H as [|s1 s2 _ IH H]; [auto|]. destruct IH as (A & B & C & D). destruct (sshut_step _ _ _ _ H A) as (A' & B' & C' & D'). repeat split; congruence. Qed.
(** Once the server had the header section bare, it owes the answer for
    the rest of the run: content coming later does not lift it. *)
Theorem due_kept c p s s' : XRun c p s s' -> Due p s -> Due p s'.
Proof. intros H [O B]. split; [exact O|]. induction H as [|s1 s2 _ IH H]; [exact B|exact (bare_step _ _ _ _ H IH)]. Qed.
Lemma closing_seen_step c p s s' : XStep c p s s' -> ClosingSeen s -> ClosingSeen s'.
Proof. intros H (r & X & A & B). destruct (got_step _ _ _ _ H) as (l & E). exists r. split; [rewrite E; apply in_or_app; left; exact X|auto]. Qed.

(** At the SHOULD level, a client that read a final response which
    closes the connection writes nothing more of its request (RFC 9112
    §9.5), in the next step and in all later ones. *)
Theorem closing_stops c p s s' : x_lv c = Should -> ClosingSeen s -> XStep c p s s' -> cw s' = cw s.
Proof. intros V C H. destruct H; cbn [cw]; try reflexivity. exfalso. match goal with X : x_lv c = Should -> ~ ClosingSeen s |- _ => exact (X V C) end. Qed.
Theorem closing_kept c p s s' : x_lv c = Should -> ClosingSeen s -> XRun c p s s' -> cw s' = cw s.
Proof.
  intros V C H. assert (K : ClosingSeen s' /\ cw s' = cw s); [|exact (proj2 K)].
  induction H as [|s1 s2 _ IH H]; [auto|]. destruct IH as [C1 E1]. split; [exact (closing_seen_step _ _ _ _ H C1)|rewrite (closing_stops _ _ _ _ V C1 H); exact E1].
Qed.
(** A client that stopped short: the server never goes on to another
    exchange, however the run goes on. *)
Theorem stopped_never_next c p s s' : XRun c p (xinit c) s -> c_stop s = true -> ~ BodySent p s -> XRun c p s s' -> s_next s' = false.
Proof.
  intros R0 St Nb H. destruct (s_next s') eqn:X; [|reflexivity]. exfalso. apply Nb.
  destruct (next_kept _ _ _ (xrun_trans _ _ _ _ _ R0 H) X) as (_ & B & _). unfold BodySent in *. rewrite <- (proj2 (stop_kept _ _ _ _ H St)). exact B.
Qed.
(** The client may read at any time, while it writes or holds back: it
    can watch for an error response (RFC 9112 §9.5).  That it does is the
    clause of [Settled] that it reads all that came. *)
Theorem read_any_time c p s r y x' k : c_shut s = false -> final_got (got s) = false -> cr s = cc s ++ y ++ x' ->
  ClientSays (x_ro c) EOpen (req_method (x_q p)) (y ++ x') (CRead r x' k) -> exists s', XStep c p s s' /\ got s' = got s ++ [r].
Proof. intros A B E Hr. eexists. split; [exact (X_read c p s r y x' k A B E Hr)|reflexivity]. Qed.

(** ** The server's first move is one of HF-II-D's (HF133)

    When an origin server goes past the header section, what it does is a
    [HeadAct] of an origin server: a final response the application may
    give on what has come, a 100, or reading on where that is allowed;
    [early] is "content came with the header section". *)
Theorem first_act c p s s' : x_relay c = false -> XStep c p s s' -> s_go s = false -> s_go s' = true ->
  HeadIn p s /\ exists a, HeadAct (x_lv c) None false (negb (s_bare s) && (length (x_hd p) <? length (sr s))) (follows p)
    (fun r0 => exists r, mkResp (rsp_status r) (rsp_fields r) (rsp_body r) = r0 /\ x_by c (sr s) r) (x_q p) a.
Proof.
  intros Og H G G'. destruct H as [| | | | | | | |r t k Hi Sx Fd V I0 N0 U|r t k Hi Sx Fd I0 U01 B1 B2 U|Hi G0 Ow| | |]; cbn [s_go] in G'; try congruence.
  - split; [exact Hi|]. exists Continue. apply HA_continue; [exact V|intros px X; discriminate X].
  - split; [exact Hi|]. eexists. apply HA_final. exists r. split; [reflexivity|exact (B1 Og)].
  - split; [exact Hi|]. exists ReadOn. apply HA_read; [reflexivity|]. destruct Ow as [N|[B L]]; [left; exact N|right]. rewrite B. cbn. apply Nat.ltb_lt. exact L.
Qed.

(** ** A finished exchange (HF138, HF139; RFC 9110 §10.1.1, RFC 9112 §9.5)

    Without a clock, "does not wait for ever", "sends a final response
    after the 100", "watches for an error response" and "closes" are not
    facts of every finite run: a run may stop anywhere, and every prefix
    of a legal run is legal.  They are facts of the state an execution
    ends in, and [Settled] states them: the external contract that each
    side, given time, does what it owes.
    - the client closed, or sent all and read a final response;
    - the server closed, or went on to another exchange;
    - the client does not hold back for ever (§10.1.1 #206);
    - the server wrote all it decided, unless it closed;
    - after a 100, a final response, unless it closed (#210);
    - an answer it owed, unless it closed (#212, #213);
    - the client read all the server wrote, unless it closed (§9.5 #114);
    - having read a response that closes, the client closed (#115). *)
Definition Settled (c : xcfg) (p : xplan) (s : xst) : Prop :=
  (c_shut s = true \/ (BodySent p s /\ final_got (got s) = true)) /\
  (s_shut s = true \/ s_next s = true) /\
  (c_hold s = false \/ c_shut s = true) /\
  (s_shut s = false -> sw s = texts (dec s)) /\
  ((exists e, In e (dec s) /\ is_100 (fst e) = true) -> final_of (dec s) = true \/ s_shut s = true) /\
  (Due p s -> Answered (dec s) \/ s_shut s = true) /\
  (c_shut s = false -> cc s = sw s) /\
  (x_lv c = Should -> ClosingSeen s -> c_shut s = true).
(** The contract can always be met: from any state, closing both ends
    settles the exchange.  So it rules out no prefix. *)
Theorem settle_any c p s : exists s', XRun c p s s' /\ Settled c p s'.
Proof.
  set (s1 := mkX (cw s) (c_hold s) (c_timed s) true true (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s) (s_bare s)).
  set (s2 := mkX (cw s) (c_hold s) (c_timed s) true true (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) true (s_next s) (s_bare s)).
  exists s2. split; [exact (XR_step _ _ _ _ _ (xrun_one _ _ _ _ (X_cshut c p s)) (X_sshut c p s1))|].
  unfold Settled. cbn [c_shut s_shut c_hold s2]. repeat split; auto; intros; try discriminate; auto.
Qed.
(** A planned close: the final response says "close" (RFC 9110 §10.1.1
    #211: an early final response says whether the server will close).
    A server that closed without saying so closed abruptly, as RFC 9112
    §9.5 lets it; the two are told apart.  After a planned close, a
    settled server has closed. *)
Definition Planned (s : xst) : Prop := exists e, In e (dec s) /\ interim (rsp_status (fst e)) = false /\ says_close (rsp_fields (fst e)) = true.
Definition Abrupt (s : xst) : Prop := s_shut s = true /\ ~ Planned s.
Theorem planned_closes c p s : XRun c p (xinit c) s -> Planned s -> Settled c p s -> s_shut s = true.
Proof.
  intros R0 (e & Ie & _ & C) (_ & [S|N] & _); [exact S|]. rewrite (close_rsp_no_next _ _ _ R0 e Ie C) in N. discriminate N.
Qed.

(** ** The request (HF132, HF140) *)

(** Content needs octets after the header section. *)
Theorem content_follows p : PlanOk p -> req_body (x_q p) <> [] -> follows p = true.
Proof.
  destruct p as [q hd bd cl]. unfold follows, x_all. cbn [x_q x_hd x_bd x_cl]. intros [[_ O] [_ (fs & Hd)]] N.
  destruct bd as [|b bd]; [exfalso|reflexivity]. apply N. specialize (O []). rewrite !app_nil_r in O.
  inversion O as [x m t maj minor fs' x1 body tr x' forced cl' Hh _ _ _ _ Hb _]; subst. match goal with E : _ = x_q _ |- _ => cbn [x_q] in E; subst q end. cbn [req_body].
  specialize (Hd []). rewrite app_nil_r in Hd. cbn in Hd. unfold x_all in Hh. cbn [x_hd x_bd] in Hh. rewrite ?app_nil_r in Hh. destruct (head_one _ _ _ _ _ _ _ _ Hh Hd) as (_ & _ & E). subst x1.
  apply req_kind_reads in Hb. destruct (req_kind m fs'); cbn [ReadsAs] in Hb.
  - exact (proj1 Hb).
  - apply chunked_cut in Hb as (u & E & U & _). rewrite app_nil_r in E. symmetry in E. contradiction.
  - destruct Hb as (E & _). symmetry in E. apply app_eq_nil in E. exact (proj1 E).
  - exact (proj1 Hb).
  - exact (proj1 Hb).
  - contradiction.
Qed.
(** All the request, as written, is the request (HF140: the text that
    HF-III-C puts on the connection). *)
Theorem sent_request p s : PlanOk p -> BodySent p s -> ReqOctets strict (cw s) (x_q p) (x_cl p).
Proof. intros [O _] E. unfold BodySent in E. rewrite E. exact O. Qed.

(** ** One entry for a compliant run (HF-F80)

    The plan is a request, the client may send it ([HFClient.ClientReq]),
    its waiting is as HF-II-D allows ([WaitOk]), and the run is one of
    [XStep]: the server's duties are in its steps ([X_interim], [X_final],
    [X_readon], [X_next]) and [first_act]. *)
Definition CompliantXRun (k : client) (c : xcfg) (p : xplan) (s : xst) : Prop :=
  PlanOk p /\ ClientReq (x_lv c) k (x_q p) /\ WaitOk (x_lv c) (x_q p) (x_wt c) /\ XRun c p (xinit c) s.
Section Compliant.
Variables (k : client) (c : xcfg) (p : xplan) (s : xst).
Hypothesis C : CompliantXRun k c p s.
(** A client that waits asked for 100-continue. *)
Theorem compliant_waits : wt_waits (x_wt c) = true -> expects (x_q p) = true.
Proof. destruct C as (_ & _ & [W _] & _). exact W. Qed.
(** A request that asks for 100-continue has content, and octets after
    its header section; from HTTP/1.1 on the server owes an answer. *)
Theorem compliant_content : expects (x_q p) = true -> req_body (x_q p) <> [] /\ follows p = true.
Proof.
  destruct C as (Pk & (O & _) & _ & _). intros W.
  assert (N : req_body (x_q p) <> []).
  { intros N. unfold client_ok in O. cbv zeta in O. rewrite !andb_true_iff in O. destruct O as [[_ O] _]. unfold expects in W. rewrite W, N in O. discriminate O. }
  split; [exact N|exact (content_follows p Pk N)].
Qed.
Theorem compliant_owed : expects (x_q p) = true -> 1 <= snd (req_version (x_q p)) -> Owed (x_q p) (follows p).
Proof. intros W V. split; [exact W|split; [exact V|exact (proj2 (compliant_content W))]]. Qed.
(** Until it stops waiting, it sends no content. *)
Theorem compliant_held : wt_waits (x_wt c) = true -> BodyBegun p s ->
  (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) \/ c_timed s = true.
Proof. destruct C as (_ & _ & _ & R0). exact (held_until c p s R0). Qed.
End Compliant.

(** ** An origin server's entry (HF-F84-R1)

    [CompliantXRun] does not say who the server is.  An origin server
    decides its own final responses: [x_relay] is false, and each final
    response rests, as [x_by] has it, on octets it had received, the
    whole header section at least.  A server that forwards is held to
    that by the composition it is part of ([HFProxyRun]). *)
Definition CompliantOriginRun (k : client) (c : xcfg) (p : xplan) (s : xst) : Prop :=
  CompliantXRun k c p s /\ x_relay c = false.
Theorem origin_basis c p s : XRun c p (xinit c) s -> x_relay c = false ->
  forall e, In e (dec s) -> interim (rsp_status (fst e)) = false -> exists b, Starts (x_hd p) b /\ Starts b (sr s) /\ x_by c b (fst e).
Proof.
  intros R O. induction R as [|s1 s2 R1 IH H]; intros e Ie If; [destruct Ie|].
  assert (Gr : Starts (sr s1) (sr s2)) by (destruct H; cbn [sr]; solve [apply starts_refl|exists v; reflexivity]).
  assert (Old : In e (dec s1) -> exists b, Starts (x_hd p) b /\ Starts b (sr s2) /\ x_by c b (fst e)).
  { intros I1. destruct (IH e I1 If) as (b & A & B & C). exists b. split; [exact A|split; [exact (starts_trans _ _ _ B Gr)|exact C]]. }
  clear IH Gr. revert Ie Old.
  destruct H as [| | | | | | | |r t k Hi Sx Fd V I0 N0 U|r t k Hi Sx Fd I0 U01 B1 B2 U|Hi G0 Ow| | |]; cbn [dec sr]; intros Ie Old; try exact (Old Ie).
  - apply in_app_or in Ie as [I1|[<-|[]]]; [exact (Old I1)|]. cbn [fst] in If. congruence.
  - apply in_app_or in Ie as [I1|[<-|[]]]; [exact (Old I1)|]. exists (sr s1). split; [exact Hi|split; [apply starts_refl|exact (B1 O)]].
Qed.
Theorem compliant_origin_basis k c p s : CompliantOriginRun k c p s ->
  forall e, In e (dec s) -> interim (rsp_status (fst e)) = false -> exists b, Starts (x_hd p) b /\ Starts b (sr s) /\ x_by c b (fst e).
Proof. intros ((_ & _ & _ & R) & O). exact (origin_basis _ _ _ R O). Qed.
