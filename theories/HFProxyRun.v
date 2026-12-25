(** * HF-III-F, the proxy as it runs (HF141 to HF150; RFC 9110 §7.6, §10.1.1, §15.2; RFC 9112 §9.3, §9.6)

    One proxy between two connections.  Downstream, a client and the
    proxy as its server; upstream, the proxy as a client and the next
    server.  Each connection is an exchange of HF-III-E ([HFExpect.XStep]),
    with its own ends, its own closing and its own reuse; the proxy is
    what ties them:
    - [P_up]: it writes upstream the request it forwards, a request that
      [HFProxy.FwdReq] relates to the one it receives, once it has that
      one's header section, and never content it has not received
      ([Causal]); it may begin before the downstream request is all in;
    - [P_forward], [P_drop]: it forwards the responses it reads upstream,
      each as [HFProxy.FwdResp] lets it, in their order, dropping only the
      1xx that [FwdAll] lets it drop;
    - [P_local]: it answers on its own: an error that [HFStatus.ErrorOk]
      allows (a 407 with a challenge for the proxy, [HFAccess.Challenged];
      a 502), or a 100 when it believes the next server HTTP/1.0 only
      (RFC 9110 §10.1.1); owing an answer to an expectation and not having
      forwarded the header section, a final response of its own on the
      header section alone; never leaving an interim response read
      upstream unhandled behind it;
    - [P_serve]: its other moves as the downstream server: writing,
      closing, and going on to the next request where a proxy may keep
      the connection ([HFPersist.ReqPersists true]).

    [proxy_runs]: both connections are runs of HF-III-E, so all that is
    proven there holds of each; downstream the proxy is a server that
    forwards ([x_relay]), held to its own duties, not an origin server's.
    [proxy_fwd_mix]: once the upstream exchange is over and every
    response handled, the forwarded responses are what [FwdAll] lets the
    proxy make of the next server's, the others its own.
    [proxy_due_met]: owing an answer to an expectation, it forwarded the
    header section or answered finally on it alone ([ProxyMet]); a 100 is
    not that.  [handled_kept]: once it answered finally downstream, every
    interim response read upstream before was handled.  [causal_kept]:
    what the proxy has sent upstream carries no content it has not
    received.  [CompliantPRun]: both sides' duties carried over, and
    [compliant_down], [compliant_up] project them.  Responses are
    forwarded whole: their content is not streamed (HF-R5). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Server HFContext HFStatus HFProxy HFRequestFields HFOctets HFServerRead HFClientRead HFDecode HFPersist HFDuplex HFGiven HFMulti HFExpect HFClient HFAuth HFAccess.
Import ListNotations.

(** ** The proxy and its two connections *)
Record pcfg := mkPcfg {
  p_px : proxy;
  p_old : bool;                    (* it believes the next server to be HTTP/1.0 only *)
  p_facts : facts;                 (* what its own error responses rest on *)
  p_local : response -> Prop;      (* the responses of its own it is configured to give *)
  p_guard : guard;                 (* how it judges the credentials it is given (HFAccess) *)
  p_dn : xcfg;                     (* downstream: the client, and the proxy as server *)
  p_up : xcfg                      (* upstream: the proxy as client, and the next server *)
}.
(** [src]: for each response decided downstream, the upstream response it
    forwards ([Some i]), or none: the proxy's own.  [fwd]: how many of
    the upstream responses the proxy has handled.  [seen]: how many it
    had read upstream when it decided the final response downstream
    (HF-F86): the order of two events, with no clock. *)
Record pst := mkPS { dn : xst; up : xst; src : list (option nat); fwd : nat; seen : nat }.
Definition pinit (k : pcfg) : pst := mkPS (xinit (p_dn k)) (xinit (p_up k)) [] 0 0.
(** What makes a proxy owe an answer to an expectation (RFC 9110
    §10.1.1, HF-F83-R1): the whole header section of a request that
    expects 100-continue and has content to follow.  Unlike an origin
    server's [Due], it does not ask that the header section came bare:
    content that came with it does not excuse a proxy. *)
Definition ProxyDue (p : xplan) (s : xst) : Prop := Owed (x_q p) (follows p) /\ HeadIn p s.
Definition seen_after (s : pst) (r : response) : nat := if interim (rsp_status r) then seen s else length (got (up s)).

(** A step of one side of a connection leaves the other's untouched. *)
Definition ServerSame (d d' : xst) : Prop := dec d' = dec d /\ sw d' = sw d /\ s_shut d' = s_shut d /\ s_next d' = s_next d /\ s_go d' = s_go d.
Definition ClientSame (u u' : xst) : Prop :=
  cw u' = cw u /\ c_hold u' = c_hold u /\ c_timed u' = c_timed u /\ c_stop u' = c_stop u /\ c_shut u' = c_shut u /\ cc u' = cc u /\ got u' = got u.

(** The content that octets of a plan carry, as far as a recipient may
    know it ([HFDecode.decoded], [decoded_iff]): what follows the header
    section, decoded if chunked. *)
Definition kind_of (q : request) : kind := req_kind (req_method q) (req_fields q).
Definition carried (p : xplan) (w : bytes) : bytes :=
  let b := skipn (length (x_hd p)) w in
  match kind_of (x_q p) with KChunks => decoded b | KCount | KClosing => b | _ => [] end.
(** What the proxy may write upstream: only with the downstream header
    section in, and, unless it transforms content (§7.7), no content it
    has not received.  [Causal] is a condition of the step that writes
    ([P_up]); [causal_kept] is that it holds of every state after.  A
    proxy that transforms content is held to the header section alone:
    what its content is, and when it may send it, is the
    transformation's, not stated here (HF-F87). *)
Definition Causal (k : pcfg) (p1 p2 : xplan) (d u : xst) : Prop :=
  HeadIn p1 d /\ (px_transforms (p_px k) = false -> Starts (carried p2 (cw u)) (carried p1 (sr d))).
(** A response of its own: as configured; a 100 only when it believes
    the next server HTTP/1.0 only; an error as [ErrorOk] has it; a 407
    as [HFAccess.Challenged] has it at the proxy: with a challenge that
    applies to the proxy and the request (RFC 9110 §15.5.8, §11.7.1,
    HF-F85). *)
Definition LocalOk (k : pcfg) (p1 : xplan) (r : response) : Prop :=
  p_local k r /\ (rsp_status r = 100 -> p_old k = true) /\
  (400 <= rsp_status r < 600 -> ErrorOk (x_lv (p_dn k)) (p_facts k) (x_q p1) (to_resp r)) /\
  (rsp_status r = 407 -> Challenged (x_lv (p_dn k)) at_proxy (p_guard k) (x_q p1) (to_resp r)).

Section Steps.
Variables (k : pcfg) (p1 p2 : xplan).
Let lv := x_lv (p_dn k).
Let px := p_px k.
Let m := req_method (x_q p1).

Inductive PStep (s : pst) : pst -> Prop :=
(** The client, and the network downstream. *)
| P_client d' : XStep (p_dn k) p1 (dn s) d' -> ServerSame (dn s) d' -> PStep s (mkPS d' (up s) (src s) (fwd s) (seen s))
(** The next server, and the network upstream. *)
| P_origin u' : XStep (p_up k) p2 (up s) u' -> ClientSame (up s) u' -> PStep s (mkPS (dn s) u' (src s) (fwd s) (seen s))
(** The proxy as a client: writing the forwarded request, holding back,
    reading responses, closing. *)
| P_up u' : XStep (p_up k) p2 (up s) u' -> ServerSame (up s) u' -> (cw u' <> cw (up s) -> Causal k p1 p2 (dn s) u') ->
    PStep s (mkPS (dn s) u' (src s) (fwd s) (seen s))
(** The proxy as a server, deciding nothing: writing, reading on,
    closing, going on to the next request. *)
| P_serve d' : XStep (p_dn k) p1 (dn s) d' -> ClientSame (dn s) d' -> dec d' = dec (dn s) ->
    (s_next (dn s) = false -> s_next d' = true -> ReqPersists true (x_q p1)) -> PStep s (mkPS d' (up s) (src s) (fwd s) (seen s))
(** It forwards the next response it read upstream.  Its final response
    rests on what the next server decided, not on the header section the
    proxy received: as a server that forwards ([x_relay]), it is not held
    to an origin server's [x_by] (HF-F83). *)
| P_forward d' r r' t : nth_error (got (up s)) (fwd s) = Some r -> FwdResp lv px m r r' ->
    XStep (p_dn k) p1 (dn s) d' -> dec d' = dec (dn s) ++ [(r', t)] ->
    PStep s (mkPS d' (up s) (src s ++ [Some (fwd s)]) (S (fwd s)) (seen_after s r'))
(** It drops it: a 1xx to an HTTP/1.0 client, or a 100 it asked for
    itself (RFC 9110 §15.2). *)
| P_drop r : nth_error (got (up s)) (fwd s) = Some r -> interim (rsp_status r) = true ->
    snd (req_version (x_q p1)) = 0 \/ (proxy_asked (x_q p1) (x_q p2) = true /\ rsp_status r = 100) ->
    PStep s (mkPS (dn s) (up s) (src s) (S (fwd s)) (seen s))
(** It answers on its own.  A final response of its own rests on what
    it received ([x_by]); owing an answer to an expectation and not
    having forwarded the header section, on the header section alone:
    a proxy either answers on that, or forwards it (RFC 9110 §10.1.1,
    HF-F83).  A 100 of its own changes neither: the duty stays.  And it
    does not leave behind an interim response it has read upstream and
    not yet handled: it forwards or drops it first (§15.2, HF-F86). *)
| P_local d' r t : LocalOk k p1 r -> XStep (p_dn k) p1 (dn s) d' -> dec d' = dec (dn s) ++ [(r, t)] ->
    (interim (rsp_status r) = false -> x_by (p_dn k) (sr (dn s)) r) ->
    (interim (rsp_status r) = false -> ProxyDue p1 (dn s) -> ~ HeadSent p2 (up s) -> x_by (p_dn k) (x_hd p1) r) ->
    (interim (rsp_status r) = false -> forall r0, nth_error (got (up s)) (fwd s) = Some r0 -> interim (rsp_status r0) = false) ->
    PStep s (mkPS d' (up s) (src s ++ [None]) (fwd s) (seen_after s r)).
End Steps.

Inductive PRun (k : pcfg) (p1 p2 : xplan) (s : pst) : pst -> Prop :=
| PR_here : PRun k p1 p2 s s
| PR_step s1 s2 : PRun k p1 p2 s s1 -> PStep k p1 p2 s1 s2 -> PRun k p1 p2 s s2.
Lemma prun_one k p1 p2 s s' : PStep k p1 p2 s s' -> PRun k p1 p2 s s'.
Proof. intros H. exact (PR_step _ _ _ _ _ _ (PR_here _ _ _ _) H). Qed.
Lemma prun_trans k p1 p2 s1 s2 s3 : PRun k p1 p2 s1 s2 -> PRun k p1 p2 s2 s3 -> PRun k p1 p2 s1 s3.
Proof. intros H. induction 1 as [|s3 s4 _ IH S1]; [exact H|exact (PR_step _ _ _ _ _ _ IH S1)]. Qed.

(** ** What was forwarded

    [FwdSeq l l']: the upstream responses [l], handled in order, gave the
    forwarded responses [l']; [FwdAll] is its finished form. *)
Inductive FwdSeq (lv : level) (px : proxy) (minor : nat) (asked : bool) (m : bytes) : list response -> list response -> Prop :=
| FS_nil : FwdSeq lv px minor asked m [] []
| FS_fwd l l' r r' : FwdSeq lv px minor asked m l l' -> FwdResp lv px m r r' -> (interim (rsp_status r) = true -> 1 <= minor) ->
    FwdSeq lv px minor asked m (l ++ [r]) (l' ++ [r'])
| FS_drop l l' r : FwdSeq lv px minor asked m l l' -> interim (rsp_status r) = true -> minor = 0 \/ (asked = true /\ rsp_status r = 100) ->
    FwdSeq lv px minor asked m (l ++ [r]) l'.
Fixpoint forwarded (d : list (response * bytes)) (o : list (option nat)) : list response :=
  match d, o with
  | e :: d', Some _ :: o' => fst e :: forwarded d' o'
  | _ :: d', None :: o' => forwarded d' o'
  | _, _ => []
  end.
Lemma forwarded_snoc d o e x : length d = length o -> forwarded (d ++ [e]) (o ++ [x]) = forwarded d o ++ match x with Some _ => [fst e] | None => [] end.
Proof.
  revert o. induction d as [|e0 d IH]; intros [|x0 o] L; cbn in L; try discriminate L; [destruct x; reflexivity|].
  injection L as L. cbn [app forwarded]. destruct x0; rewrite (IH o L); reflexivity.
Qed.

(** The status of a response FwdResp makes is its own, but for a 203 in
    place of a 200: interim or not, the same. *)
Lemma fwd_interim lv px m r r' : FwdResp lv px m r r' -> interim (rsp_status r') = interim (rsp_status r).
Proof. intros F. destruct (fr_status _ _ _ _ _ F) as [E|(_ & E & E')]; rewrite ?E, ?E'; reflexivity. Qed.
(** What a step that decides a response needed. *)
Lemma decides c p s s' r t : XStep c p s s' -> dec s' = dec s ++ [(r, t)] ->
  (interim (rsp_status r) = true -> 1 <= snd (req_version (x_q p))) /\ s_shut s = false.
Proof.
  intros H E. destruct H; cbn [dec] in E;
    try solve [exfalso; apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia].
  - apply app_inv_head in E. injection E as -> ->. split; [intros _; assumption|assumption].
  - apply app_inv_head in E. injection E as -> ->. split; [intros X; congruence|assumption].
Qed.

(** ** On every run *)
Record PInv (k : pcfg) (p1 p2 : xplan) (s : pst) : Prop := {
  pi_dn : XRun (p_dn k) p1 (xinit (p_dn k)) (dn s);
  pi_up : XRun (p_up k) p2 (xinit (p_up k)) (up s);
  pi_src : length (src s) = length (dec (dn s));
  pi_fwd : fwd s <= length (got (up s));
  pi_seq : FwdSeq (x_lv (p_dn k)) (p_px k) (snd (req_version (x_q p1))) (proxy_asked (x_q p1) (x_q p2)) (req_method (x_q p1))
             (firstn (fwd s) (got (up s))) (forwarded (dec (dn s)) (src s));
  pi_local : forall j e, nth_error (dec (dn s)) j = Some e -> nth_error (src s) j = Some None -> LocalOk k p1 (fst e);
  pi_causal : cw (up s) <> [] -> Causal k p1 p2 (dn s) (up s);
  pi_next : s_next (dn s) = true -> ReqPersists true (x_q p1)
}.

Lemma got_step c p s s' : XStep c p s s' -> exists l, got s' = got s ++ l.
Proof. intros H. destruct H; cbn [got]; solve [exists []; rewrite app_nil_r; reflexivity|eexists; reflexivity]. Qed.
Lemma firstn_more {A} n (l l' : list A) : n <= length l -> firstn n (l ++ l') = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. cbn. apply app_nil_r. Qed.
Lemma carried_more p w y : Starts (carried p w) (carried p (w ++ y)).
Proof.
  unfold carried. assert (S : exists z, skipn (length (x_hd p)) (w ++ y) = skipn (length (x_hd p)) w ++ z).
  { destruct (Nat.le_gt_cases (length (x_hd p)) (length w)) as [L|L].
    - exists y. rewrite skipn_app. replace (length (x_hd p) - length w) with 0 by lia. reflexivity.
    - exists (skipn (length (x_hd p)) (w ++ y)). assert (Z : skipn (length (x_hd p)) w = []) by (apply skipn_all_iff; lia). rewrite Z. reflexivity. }
  destruct S as (z & ->). destruct (kind_of (x_q p)); try exact (starts_refl _); try (exists z; reflexivity).
  set (b := skipn (length (x_hd p)) w).
  assert (D : Decodes b (decoded b)) by (apply (proj2 (decoded_iff b (decoded b))); exists []; symmetry; apply app_nil_r).
  destruct (proj1 (decoded_iff (b ++ z) (decoded b)) (decodes_more _ _ z D)) as (t & E). exists t. exact E.
Qed.

Lemma pinv_init k p1 p2 : PInv k p1 p2 (pinit k).
Proof.
  split; cbn [dn up src fwd pinit]; try solve [apply XR_here|reflexivity|cbn; lia|constructor|intros j e X; destruct j; discriminate X|intros X; contradiction X; reflexivity|intros X; discriminate X].
Qed.

Lemma pstep_inv k p1 p2 s s' : PInv k p1 p2 s -> PStep k p1 p2 s s' -> PInv k p1 p2 s'.
Proof.
  intros [Rd Ru Ls Lf Sq Lo Ca Nx] H.
  destruct H as [d' X (E1 & E2 & E3 & E4 & E5)|u' X (E1 & E2 & E3 & E4 & E5 & E6 & E7)|u' X (E1 & E2 & E3 & E4 & E5) C|d' X (E1 & E2 & E3 & E4 & E5 & E6 & E7) Ed Np
    |d' r r' t Nr F X Ed|r Nr I0 Dr|d' r t L X Ed _ _ _]; cbn [dn up src fwd].
  - split; cbn [dn up src fwd]; try rewrite E1; auto; [exact (XR_step _ _ _ _ _ Rd X)| |].
    + intros N. destruct (Ca N) as [Hi Cs]. split.
      * unfold HeadIn in *. destruct X; cbn [sr]; try exact Hi. exact (starts_app _ _ _ Hi).
      * intros T. refine (starts_trans _ _ _ (Cs T) _). destruct X; cbn [sr]; try exact (starts_refl _). apply carried_more.
    + intros Y. rewrite E4 in Y. exact (Nx Y).
  - split; cbn [dn up src fwd]; try solve [exact (XR_step _ _ _ _ _ Ru X)|auto|rewrite E7; auto
      |intros N; unfold Causal; rewrite E1 in *; exact (Ca N)].
  - split; cbn [dn up src fwd]; auto; [exact (XR_step _ _ _ _ _ Ru X)| | |].
    + destruct (got_step _ _ _ _ X) as (l & El). rewrite El, length_app. lia.
    + destruct (got_step _ _ _ _ X) as (l & El). rewrite El, firstn_more by exact Lf. exact Sq.
    + intros N. destruct (list_eq_dec byte_eq_dec (cw u') (cw (up s))) as [Q|Q]; [unfold Causal; rewrite Q; rewrite Q in N; exact (Ca N)|exact (C Q)].
  - split; cbn [dn up src fwd]; try rewrite Ed; auto; [exact (XR_step _ _ _ _ _ Rd X)| |].
    + intros N. destruct (Ca N) as [Hi Cs]. split; [unfold HeadIn in *; destruct X; cbn [sr]; try exact Hi; exact (starts_app _ _ _ Hi)|].
      intros T. refine (starts_trans _ _ _ (Cs T) _). destruct X; cbn [sr]; try exact (starts_refl _). apply carried_more.
    + intros Y. destruct (s_next (dn s)) eqn:N0; [exact (Nx eq_refl)|exact (Np eq_refl Y)].
  - destruct (decides _ _ _ _ _ _ X Ed) as [V _].
    assert (Lf' : fwd s < length (got (up s))) by (apply nth_error_Some; congruence).
    split; cbn [dn up src fwd]; try solve [auto|exact (XR_step _ _ _ _ _ Rd X)|rewrite Ed, !length_app, Ls; reflexivity|lia].
    + rewrite (firstn_S_nth _ _ _ Nr), Ed, (forwarded_snoc _ _ _ _ (eq_sym Ls)). cbn [fst].
      apply FS_fwd; [exact Sq|exact F|]. intros I1. rewrite <- (fwd_interim _ _ _ _ _ F) in I1. exact (V I1).
    + intros j e Ne Ns. rewrite Ed in Ne. destruct (Nat.lt_ge_cases j (length (dec (dn s)))) as [J|J].
      * rewrite nth_error_app1 in Ne by exact J. rewrite nth_error_app1 in Ns by lia. exact (Lo j e Ne Ns).
      * rewrite nth_error_app2 in Ns by lia. destruct (j - length (src s)) as [|n]; [discriminate Ns|destruct n; discriminate Ns].
    + intros N. destruct (Ca N) as [Hi Cs]. split; [unfold HeadIn in *; destruct X; cbn [sr]; try exact Hi; exact (starts_app _ _ _ Hi)|].
      intros T. refine (starts_trans _ _ _ (Cs T) _). destruct X; cbn [sr]; try exact (starts_refl _). apply carried_more.
    + intros Y. apply Nx. destruct X; cbn [dec s_next] in *; try exact Y;
        exfalso; apply (f_equal (@length _)) in Ed; rewrite length_app in Ed; cbn in Ed; lia.
  - assert (Lf' : fwd s < length (got (up s))) by (apply nth_error_Some; congruence).
    split; cbn [dn up src fwd]; try solve [auto|lia]. rewrite (firstn_S_nth _ _ _ Nr). apply FS_drop; [exact Sq|exact I0|exact Dr].
  - split; cbn [dn up src fwd]; try solve [auto|exact (XR_step _ _ _ _ _ Rd X)|rewrite Ed, !length_app, Ls; reflexivity].
    + rewrite Ed, (forwarded_snoc _ _ _ _ (eq_sym Ls)), app_nil_r. exact Sq.
    + intros j e Ne Ns. rewrite Ed in Ne. destruct (Nat.lt_ge_cases j (length (dec (dn s)))) as [J|J].
      * rewrite nth_error_app1 in Ne by exact J. rewrite nth_error_app1 in Ns by lia. exact (Lo j e Ne Ns).
      * rewrite nth_error_app2 in Ne by exact J. destruct (j - length (dec (dn s))) as [|n]; [|destruct n; discriminate Ne]. cbn in Ne. injection Ne as <-. exact L.
    + intros N. destruct (Ca N) as [Hi Cs]. split; [unfold HeadIn in *; destruct X; cbn [sr]; try exact Hi; exact (starts_app _ _ _ Hi)|].
      intros T. refine (starts_trans _ _ _ (Cs T) _). destruct X; cbn [sr]; try exact (starts_refl _). apply carried_more.
    + intros Y. apply Nx. destruct X; cbn [dec s_next] in *; try exact Y;
        exfalso; apply (f_equal (@length _)) in Ed; rewrite length_app in Ed; cbn in Ed; lia.
Qed.

Theorem prun_inv k p1 p2 s : PRun k p1 p2 (pinit k) s -> PInv k p1 p2 s.
Proof. induction 1 as [|s1 s2 _ IH H]; [apply pinv_init|exact (pstep_inv _ _ _ _ _ IH H)]. Qed.

(** ** Each connection is an exchange of HF-III-E (HF142, HF149) *)
Theorem proxy_runs k p1 p2 s : PRun k p1 p2 (pinit k) s ->
  XRun (p_dn k) p1 (xinit (p_dn k)) (dn s) /\ XRun (p_up k) p2 (xinit (p_up k)) (up s).
Proof. intros R. destruct (prun_inv _ _ _ _ R) as [A B _ _ _ _ _ _]. auto. Qed.

(** ** What the proxy forwards upstream (HF143, HF144)

    It writes upstream only once it has the downstream header section,
    and the content it has sent is a beginning of the content it
    received; it may write the header section and some content before
    the downstream request is all in ([HFProxyRunEx.stream_up]). *)
Theorem causal_kept k p1 p2 s : PRun k p1 p2 (pinit k) s -> cw (up s) <> [] ->
  HeadIn p1 (dn s) /\ (px_transforms (p_px k) = false -> Starts (carried p2 (cw (up s))) (carried p1 (sr (dn s)))).
Proof. intros R N. exact (pi_causal _ _ _ _ (prun_inv _ _ _ _ R) N). Qed.

(** The content carried by the whole of a plan is its content. *)
Theorem carried_whole p : PlanOk p -> carried p (x_all p) = req_body (x_q p).
Proof.
  destruct p as [q hd bd cl]. unfold carried, x_all in *. cbn [x_q x_hd x_bd x_cl] in *. intros [[_ O] [_ (fs & Hd)]].
  rewrite skipn_app. assert (Z : skipn (length hd) hd = []) by (apply skipn_all_iff; lia). rewrite Z, Nat.sub_diag. cbn [app skipn].
  specialize (O []). rewrite app_nil_r in O.
  inversion O as [x m t maj minor fs' x1 body tr x' forced cl' Hh _ _ _ _ Hb _]; subst.
  match goal with E : _ = x_q _ |- _ => cbn [x_q] in E; subst q end. cbn [req_body req_method req_fields] in *.
  specialize (Hd bd). cbn in Hd. destruct (head_one _ _ _ _ _ _ _ _ Hh Hd) as (_ & _ & E). subst x1.
  apply req_kind_reads in Hb. unfold kind_of. cbn [req_method req_fields]. destruct (req_kind m fs'); cbn [ReadsAs] in Hb.
  - symmetry. exact (proj1 Hb).
  - pose proof (decodes_whole _ _ _ _ _ Hb) as D. apply decoded_iff in D as (t1 & E1).
    assert (D2 : Decodes bd (decoded bd)) by (apply (proj2 (decoded_iff bd (decoded bd))); exists []; symmetry; apply app_nil_r).
    destruct (decodes_bound _ _ _ _ _ _ D2 Hb) as (t2 & E2). rewrite E2 in E1. rewrite <- app_assoc in E1.
    assert (L : length (decoded bd) = length (decoded bd ++ t2 ++ t1)) by (rewrite <- E1; reflexivity). rewrite !length_app in L.
    destruct t2; [rewrite app_nil_r in E2; symmetry; exact E2|cbn in L; lia].
  - destruct Hb as (E & _). rewrite app_nil_r in E. exact E.
  - symmetry. exact (proj1 Hb).
  - symmetry. exact (proj1 Hb).
  - contradiction.
Qed.
(** So a proxy that does not transform content finishes sending the
    request only once it has received all of the content. *)
Theorem sent_all_received k p1 p2 s : PRun k p1 p2 (pinit k) s -> PlanOk p2 -> FwdReq (x_lv (p_dn k)) (p_px k) (x_q p1) (x_q p2) ->
  px_transforms (p_px k) = false -> BodySent p2 (up s) -> Starts (req_body (x_q p1)) (carried p1 (sr (dn s))).
Proof.
  intros R P F T B. unfold BodySent in B. assert (N : cw (up s) <> []) by (rewrite B; destruct P as (_ & Nh & _); unfold x_all; intros E; apply app_eq_nil in E; tauto).
  destruct (causal_kept _ _ _ _ R N) as [_ C]. specialize (C T). rewrite B, (carried_whole _ P), (fq_body _ _ _ _ F T) in C. exact C.
Qed.

(** ** What the proxy forwards downstream (HF145, HF149) *)
Lemma got_shape c p s : XRun c p (xinit c) s -> forall l1 r l2, got s = l1 ++ r :: l2 -> interim (rsp_status r) = false -> l2 = [].
Proof.
  induction 1 as [|s1 s2 _ IH H]; intros l1 r l2 E I0; [destruct l1; discriminate E|].
  destruct H; cbn [got] in E; try exact (IH _ _ _ E I0).
  destruct l2 as [|r1 l2] using rev_ind; [reflexivity|]. exfalso. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _].
  match goal with F : final_got (got s1) = false |- _ => rewrite E in F; unfold final_got in F; rewrite existsb_app in F; cbn in F; rewrite I0 in F; cbn in F; rewrite orb_true_r in F; discriminate F end.
Qed.
Lemma seq_all lv px minor asked m l l' : FwdSeq lv px minor asked m l l' -> Forall (fun r => interim (rsp_status r) = true) l ->
  forall rs rs', FwdAll lv px minor asked m rs rs' -> FwdAll lv px minor asked m (l ++ rs) (l' ++ rs').
Proof.
  induction 1 as [|l l' r r' S IH F V|l l' r S IH I0 D]; intros A rs rs' G; [exact G| |].
  - apply Forall_app in A as [A1 A2]. inversion A2 as [|? ? I0 _]; subst. rewrite <- !app_assoc. apply IH; [exact A1|]. cbn. exact (FA_interim _ _ _ _ _ _ _ _ _ I0 (V I0) F G).
  - apply Forall_app in A as [A1 _]. rewrite <- !app_assoc. apply IH; [exact A1|]. cbn. exact (FA_dropped _ _ _ _ _ _ _ _ I0 D G).
Qed.
Lemma seq_last lv px minor asked m L L' : FwdSeq lv px minor asked m L L' -> forall l r, L = l ++ [r] ->
  (exists l' r', L' = l' ++ [r'] /\ FwdSeq lv px minor asked m l l' /\ FwdResp lv px m r r') \/ (interim (rsp_status r) = true /\ FwdSeq lv px minor asked m l L').
Proof.
  intros H l0 r0 E. destruct H as [|l l' r r' S F V|l l' r S I0 D]; [destruct l0; discriminate E| |];
    apply app_inj_tail in E as [<- <-]; [left; exists l', r'; auto|right; auto].
Qed.
Lemma forwarded_all d o : length d = length o -> ~ In None o -> forwarded d o = map fst d.
Proof.
  revert o. induction d as [|e d IH]; intros [|x o] L N; cbn in L; try discriminate L; [reflexivity|]. injection L as L.
  destruct x as [i|]; [|destruct N; left; reflexivity]. cbn. f_equal. apply IH; [exact L|intros X; apply N; right; exact X].
Qed.
(** ** The proxy's own responses (HF146, HF147) *)
Lemma forwarded_in d o j e i : nth_error d j = Some e -> nth_error o j = Some (Some i) -> In (fst e) (forwarded d o).
Proof.
  revert o j. induction d as [|e0 d IH]; intros [|x o] [|j] Ne No; cbn in Ne, No; try discriminate.
  - injection Ne as Ee. injection No as Ex. subst. left. reflexivity.
  - destruct x; [right|]; exact (IH o j Ne No).
Qed.
Lemma seq_from lv px minor asked m l l' : FwdSeq lv px minor asked m l l' -> forall r', In r' l' -> exists r, In r l /\ FwdResp lv px m r r'.
Proof.
  induction 1 as [|l l' r r' S IH F V|l l' r S IH I0 D]; intros x X; [destruct X| |].
  - apply in_app_or in X as [X|[<-|[]]]; [destruct (IH x X) as (r0 & I1 & F1); exists r0; split; [apply in_or_app; left; exact I1|exact F1]|].
    exists r. split; [apply in_or_app; right; left; reflexivity|exact F].
  - destruct (IH x X) as (r0 & I1 & F1). exists r0. split; [apply in_or_app; left; exact I1|exact F1].
Qed.
Lemma in_firstn {A} n (l : list A) x : In x (firstn n l) -> In x l.
Proof. intros X. rewrite <- (firstn_skipn n l). apply in_or_app. left. exact X. Qed.
(** Every response the client is given is either forwarded from one the
    next server sent, as [FwdResp] lets the proxy, or the proxy's own. *)
Theorem given_source k p1 p2 s j e : PRun k p1 p2 (pinit k) s -> nth_error (dec (dn s)) j = Some e ->
  LocalOk k p1 (fst e) \/ exists r, In r (got (up s)) /\ FwdResp (x_lv (p_dn k)) (p_px k) (req_method (x_q p1)) r (fst e).
Proof.
  intros R Ne. destruct (prun_inv _ _ _ _ R) as [_ _ Ls Lf Sq Lo _ _].
  destruct (nth_error (src s) j) as [[i|]|] eqn:Ns.
  - right. destruct (seq_from _ _ _ _ _ _ _ Sq _ (forwarded_in _ _ _ _ _ Ne Ns)) as (r & X & F). exists r. split; [|exact F].
    exact (in_firstn _ _ _ X).
  - left. exact (Lo j e Ne Ns).
  - exfalso. apply nth_error_None in Ns. assert (j < length (dec (dn s))) by (apply nth_error_Some; congruence). lia.
Qed.
(** A 100 the client gets came from the next server, or the proxy
    believed that server HTTP/1.0 only (RFC 9110 §10.1.1). *)
Theorem continue_source k p1 p2 s j e : PRun k p1 p2 (pinit k) s -> nth_error (dec (dn s)) j = Some e -> rsp_status (fst e) = 100 ->
  p_old k = true \/ exists r, In r (got (up s)) /\ rsp_status r = 100 /\ FwdResp (x_lv (p_dn k)) (p_px k) (req_method (x_q p1)) r (fst e).
Proof.
  intros R Ne S. destruct (given_source _ _ _ _ _ _ R Ne) as [(_ & L & _ & _)|(r & X & F)]; [left; exact (L S)|right].
  exists r. split; [exact X|split; [|exact F]]. destruct (fr_status _ _ _ _ _ F) as [E|(_ & _ & E)]; congruence.
Qed.
(** A 407 of its own names how to authenticate to it, and only a proxy
    gives one (RFC 9110 §15.5.8, [HFStatus.ErrorOk]). *)
Theorem local_407 k p1 r : LocalOk k p1 r -> rsp_status r = 407 ->
  nonempty_list s_proxy_auth (to_resp r) /\ f_kind (p_facts k) = KProxy.
Proof.
  intros (_ & _ & E & _) S. destruct (E ltac:(rewrite S; lia)) as (_ & H & F & _). unfold to_resp in *. cbn [status] in *. rewrite S in H, F.
  destruct F as (_ & _ & _ & F & _). split; [exact (F eq_refl)|]. exact (proj2 H).
Qed.

(** ** The two connections end each in its own way (HF148) *)
(** Downstream, the proxy goes on to another request only where a proxy
    may keep the connection: never with an HTTP/1.0 client (RFC 9112
    §9.3); and, as any server, with all of the request read and all of
    its response written. *)
Theorem down_next k p1 p2 s : PRun k p1 p2 (pinit k) s -> s_next (dn s) = true ->
  ReqPersists true (x_q p1) /\ 1 <= snd (req_version (x_q p1)) /\ BodyIn p1 (dn s) /\ sw (dn s) = texts (dec (dn s)).
Proof.
  intros R X. destruct (prun_inv _ _ _ _ R) as [Rd _ _ _ _ _ _ Nx]. pose proof (Nx X) as P. split; [exact P|].
  split; [unfold ReqPersists in P; destruct (snd (req_version (x_q p1))) eqn:V; [try rewrite V in P; pose proof (proxy_10_closes _ _ P) as Z; discriminate Z|lia]|].
  destruct (next_kept _ _ _ Rd X) as (A & _ & _ & W & _). auto.
Qed.
(** Upstream, the next server's going on is its own: as any server's. *)
Theorem up_next k p1 p2 s : PRun k p1 p2 (pinit k) s -> s_next (up s) = true ->
  BodyIn p2 (up s) /\ ReqPersists false (x_q p2) /\ (forall e, In e (dec (up s)) -> says_close (rsp_fields (fst e)) = false /\ rsp_status (fst e) <> 101).
Proof.
  intros R X. destruct (proxy_runs _ _ _ _ R) as [_ Ru]. destruct (next_kept _ _ _ Ru X) as (A & _ & _ & _ & P & _ & H). auto.
Qed.


(** ** The proxy's own duties, on every run (HF-F83, HF-F86)

    [Handled]: every interim response it had read upstream when it
    decided the final response downstream, it handled: forwarded, or
    dropped as [P_drop] lets it (RFC 9110 §15.2).  [ProxyMet]: what a
    proxy owes a request that expects 100-continue (§10.1.1): it
    forwarded the header section, or answered with a final response of
    its own on the header section alone.  A 100, its own or forwarded,
    is neither: [Answered], an origin server's measure, is not the
    proxy's. *)
Definition Handled (s : pst) : Prop :=
  forall i r, i < seen s -> nth_error (got (up s)) i = Some r -> interim (rsp_status r) = true -> i < fwd s.
Definition ProxyMet (k : pcfg) (p1 p2 : xplan) (s : pst) : Prop :=
  HeadSent p2 (up s) \/ exists j e, nth_error (dec (dn s)) j = Some e /\ nth_error (src s) j = Some None /\
    interim (rsp_status (fst e)) = false /\ x_by (p_dn k) (x_hd p1) (fst e).

Record PDuty (k : pcfg) (p1 p2 : xplan) (s : pst) : Prop := {
  pd_le : seen s <= length (got (up s));
  pd_seen : final_of (dec (dn s)) = true -> Handled s;
  pd_head : forall j e, nth_error (dec (dn s)) j = Some e -> nth_error (src s) j = Some None -> interim (rsp_status (fst e)) = false ->
    ProxyDue p1 (dn s) -> ~ HeadSent p2 (up s) -> x_by (p_dn k) (x_hd p1) (fst e)
}.

Lemma starts_dec (a b : bytes) : {Starts a b} + {~ Starts a b}.
Proof.
  destruct (list_eq_dec byte_eq_dec (firstn (length a) b) a) as [E|E].
  - left. exists (skipn (length a) b). rewrite <- (firstn_skipn (length a) b) at 1. rewrite E. reflexivity.
  - right. intros (z & ->). apply E. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. apply app_nil_r.
Qed.
(** A step that decides a response had the header section, an open
    exchange, and leaves "bare" as it was. *)
Lemma decides_more c p s s' r t : XStep c p s s' -> dec s' = dec s ++ [(r, t)] ->
  final_of (dec s) = false /\ HeadIn p s /\ s_bare s' = s_bare s.
Proof.
  intros H E. destruct H; cbn [dec s_bare] in *;
    try solve [exfalso; apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia|auto].
Qed.
(** Once the header section is in, "bare" no longer changes. *)
Lemma bare_fixed c p s s' : XStep c p s s' -> HeadIn p s -> s_bare s' = s_bare s.
Proof.
  intros H Hi. destruct H; cbn [s_bare]; try reflexivity. apply starts_len in Hi.
  destruct (Nat.eqb_spec (length (sr s ++ v)) (length (x_hd p))) as [L|_]; [|apply orb_false_r].
  rewrite length_app in L. destruct v; [contradiction|cbn in L; lia].
Qed.
Lemma cw_grows c p s s' : XStep c p s s' -> Starts (cw s) (cw s').
Proof. intros H. destruct H; cbn [cw]; solve [exists v; reflexivity|apply starts_refl]. Qed.
(** After a final response, the next server sends nothing more. *)
Lemma got_last c p s n r : XRun c p (xinit c) s -> nth_error (got s) n = Some r -> interim (rsp_status r) = false -> length (got s) = S n.
Proof.
  intros R N I0. destruct (nth_error_split _ _ N) as (l1 & l2 & E & L). rewrite (got_shape _ _ _ R _ _ _ E I0) in E.
  rewrite E, length_app. cbn. lia.
Qed.
Lemma due_back c p d d' : XStep c p d d' -> HeadIn p d -> Due p d' -> Due p d.
Proof. intros H Hi [O B]. split; [exact O|]. rewrite (bare_fixed _ _ _ _ H Hi) in B. exact B. Qed.
Lemma sent_back p2 u u' : Starts (cw u) (cw u') -> ~ HeadSent p2 u' -> ~ HeadSent p2 u.
Proof. intros S N Hs. apply N. exact (starts_trans _ _ _ Hs S). Qed.
Lemma nth_snoc_lt {A} (l : list A) x j : j < length l -> nth_error (l ++ [x]) j = nth_error l j.
Proof. intros J. apply nth_error_app1. exact J. Qed.
Lemma nth_snoc_eq {A} (l : list A) x j y : nth_error (l ++ [x]) j = Some y -> j < length l \/ (j = length l /\ y = x).
Proof.
  intros N. destruct (Nat.lt_ge_cases j (length l)) as [J|J]; [left; exact J|right].
  rewrite nth_error_app2 in N by exact J. destruct (j - length l) eqn:D; [|destruct n; discriminate N]. cbn in N. injection N as <-. split; [lia|reflexivity].
Qed.

Lemma pduty_init k p1 p2 : PDuty k p1 p2 (pinit k).
Proof.
  split; cbn [dn up src fwd seen pinit xinit got dec]; [lia|intros X; discriminate X|intros j e Ne; destruct j; discriminate Ne].
Qed.

Lemma pstep_duty k p1 p2 s s' : PInv k p1 p2 s -> PDuty k p1 p2 s -> PStep k p1 p2 s s' -> PDuty k p1 p2 s'.
Proof.
  intros Iv [Le Sn Hd] H. unfold Handled in *. pose proof (xrun_inv _ _ _ (pi_dn _ _ _ _ Iv)) as XI. pose proof (pi_src _ _ _ _ Iv) as Ls.
  assert (HeadOf : forall j e, nth_error (dec (dn s)) j = Some e -> HeadIn p1 (dn s)).
  { intros j e Ne. apply (xi_head _ _ _ XI). left. intros E. rewrite E in Ne. destruct j; discriminate Ne. }
  destruct H as [d' X (E1 & E2 & E3 & E4 & E5)|u' X (E1 & E2 & E3 & E4 & E5 & E6 & E7)|u' X (E1 & E2 & E3 & E4 & E5) C|d' X (E1 & E2 & E3 & E4 & E5 & E6 & E7) Ed Np
    |d' r r' t Nr F X Ed|r Nr I0 Dr|d' r t L X Ed B1 B2 B3]; cbn [dn up src fwd seen].
  - split; unfold Handled; cbn [dn up src fwd seen]; [exact Le|rewrite E1; exact Sn|].
    intros j e Ne Ns If Du Nh. rewrite E1 in Ne. exact (Hd j e Ne Ns If (conj (proj1 Du) (HeadOf j e Ne)) Nh).
  - split; unfold Handled; cbn [dn up src fwd seen]; [rewrite E7; exact Le|intros Fo i r0 J Nr; rewrite E7 in Nr; exact (Sn Fo i r0 J Nr)|].
    intros j e Ne Ns If Du Nh. apply (Hd j e Ne Ns If Du). intros Hs. apply Nh. unfold HeadSent in *. rewrite E1. exact Hs.
  - destruct (got_step _ _ _ _ X) as (l & El). split; unfold Handled; cbn [dn up src fwd seen].
    + rewrite El, length_app. lia.
    + intros Fo i r0 J Nr. rewrite El, nth_error_app1 in Nr by lia. exact (Sn Fo i r0 J Nr).
    + intros j e Ne Ns If Du Nh. exact (Hd j e Ne Ns If Du (sent_back _ _ _ (cw_grows _ _ _ _ X) Nh)).
  - split; unfold Handled; cbn [dn up src fwd seen]; [exact Le|rewrite Ed; exact Sn|].
    intros j e Ne Ns If Du Nh. rewrite Ed in Ne. exact (Hd j e Ne Ns If (conj (proj1 Du) (HeadOf j e Ne)) Nh).
  - destruct (decides_more _ _ _ _ _ _ X Ed) as (Fo0 & Hi & Bs).
    assert (Lf : fwd s < length (got (up s))) by (apply nth_error_Some; congruence).
    split; unfold Handled; cbn [dn up src fwd seen]; unfold seen_after.
    + destruct (interim (rsp_status r')); lia.
    + intros Fo. rewrite Ed, final_of_snoc, Fo0 in Fo. cbn in Fo. apply negb_true_iff in Fo. rewrite Fo.
      rewrite (fwd_interim _ _ _ _ _ F) in Fo. rewrite (got_last _ _ _ _ _ (pi_up _ _ _ _ Iv) Nr Fo).
      intros i r0 J _ _. cbn [fwd seen]. lia.
    + intros j e Ne Ns If Du Nh. rewrite Ed in Ne. destruct (nth_snoc_eq _ _ _ _ Ne) as [J|(J & _)].
      * rewrite nth_snoc_lt in Ne by exact J. rewrite nth_snoc_lt in Ns by lia.
        exact (Hd j e Ne Ns If (conj (proj1 Du) Hi) Nh).
      * rewrite <- Ls in J. subst j. rewrite nth_error_app2 in Ns by lia. rewrite Nat.sub_diag in Ns. discriminate Ns.
  - split; unfold Handled; cbn [dn up src fwd seen]; [exact Le|intros Fo i r0 J Nr' I1; specialize (Sn Fo i r0 J Nr' I1); cbn [fwd] in Sn; lia|exact Hd].
  - destruct (decides_more _ _ _ _ _ _ X Ed) as (Fo0 & Hi & Bs).
    split; unfold Handled; cbn [dn up src fwd seen]; unfold seen_after.
    + destruct (interim (rsp_status r)); lia.
    + intros Fo. rewrite Ed, final_of_snoc, Fo0 in Fo. cbn in Fo. apply negb_true_iff in Fo. rewrite Fo.
      intros i r0 J Nr I1. cbn [fwd]. destruct (Nat.lt_ge_cases i (fwd s)) as [Q|Q]; [exact Q|exfalso].
      destruct (nth_error (got (up s)) (fwd s)) as [r1|] eqn:N1; [|apply nth_error_None in N1; lia].
      pose proof (B3 Fo r1 eq_refl) as I2. pose proof (got_last _ _ _ _ _ (pi_up _ _ _ _ Iv) N1 I2) as L1.
      assert (i = fwd s) by lia. subst i. rewrite N1 in Nr. injection Nr as <-. congruence.
    + intros j e Ne Ns If Du Nh. rewrite Ed in Ne.
      assert (Du0 : ProxyDue p1 (dn s)) by (exact (conj (proj1 Du) Hi)).
      destruct (nth_snoc_eq _ _ _ _ Ne) as [J|(J & ->)].
      * rewrite nth_snoc_lt in Ne by exact J. rewrite nth_snoc_lt in Ns by lia. exact (Hd j e Ne Ns If Du0 Nh).
      * cbn [fst] in *. exact (B2 If Du0 Nh).
Qed.
Theorem prun_duty k p1 p2 s : PRun k p1 p2 (pinit k) s -> PDuty k p1 p2 s.
Proof.
  induction 1 as [|s1 s2 R1 IH H]; [apply pduty_init|]. exact (pstep_duty _ _ _ _ _ (prun_inv _ _ _ _ R1) IH H).
Qed.

(** Once it decided a final response downstream, every interim response
    it had read upstream before was handled; closing after does not
    undo it (HF-F86). *)
Theorem handled_kept k p1 p2 s : PRun k p1 p2 (pinit k) s -> final_of (dec (dn s)) = true -> Handled s.
Proof. intros R. exact (pd_seen _ _ _ _ (prun_duty _ _ _ _ R)). Qed.
(** Owing an answer and not having forwarded the header section, a final
    response of its own rests on the header section alone (HF-F83). *)
Theorem local_head_basis k p1 p2 s j e : PRun k p1 p2 (pinit k) s -> nth_error (dec (dn s)) j = Some e -> nth_error (src s) j = Some None ->
  interim (rsp_status (fst e)) = false -> ProxyDue p1 (dn s) -> ~ HeadSent p2 (up s) -> x_by (p_dn k) (x_hd p1) (fst e).
Proof. intros R. exact (pd_head _ _ _ _ (prun_duty _ _ _ _ R) j e). Qed.
(** A response forwarded from upstream: the header section went out. *)
Theorem forwarded_head k p1 p2 s j e i : PRun k p1 p2 (pinit k) s -> nth_error (dec (dn s)) j = Some e -> nth_error (src s) j = Some (Some i) ->
  HeadSent p2 (up s).
Proof.
  intros R Ne Ns. destruct (prun_inv _ _ _ _ R) as [_ Ru _ _ Sq _ _ _].
  destruct (seq_from _ _ _ _ _ _ _ Sq _ (forwarded_in _ _ _ _ _ Ne Ns)) as (r & X & _). apply in_firstn in X.
  assert (Rc : Received (up s) 0) by (unfold Received; destruct (got (up s)); [destruct X|cbn; lia]).
  exact (head_in_sent _ _ _ Ru (decided_head _ _ _ Ru 0 (written_decided _ 0 (received_written _ _ _ Ru 0 Rc)))).
Qed.
(** The proxy owes an answer whenever it has the header section: an
    origin server's trigger is one case of it, and how much content came
    with the header section, or after it, changes nothing (HF-F83-R1). *)
Theorem due_proxy_due p s : HeadIn p s -> Due p s -> ProxyDue p s.
Proof. intros H [O _]. exact (conj O H). Qed.
Theorem proxy_due_any p d d' : ProxyDue p d -> HeadIn p d' -> ProxyDue p d'.
Proof. intros [O _] H. exact (conj O H). Qed.
(** It stays owed for the rest of the run. *)
Theorem proxy_due_kept k p1 p2 s s' : PRun k p1 p2 s s' -> ProxyDue p1 (dn s) -> ProxyDue p1 (dn s').
Proof.
  induction 1 as [|s1 s2 _ IH H]; [auto|]. intros D. destruct (IH D) as [O Hi]. split; [exact O|].
  destruct H as [d' X _|u' _ _|u' _ _ _|d' X _ _ _|d' r r' t _ _ X _|r _ _ _|d' r t _ X _ _ _ _]; cbn [dn]; try exact Hi;
    unfold HeadIn in *; destruct X; cbn [sr]; try exact Hi; exact (starts_app _ _ _ Hi).
Qed.
(** On a settled downstream exchange, the proxy met its duty to an
    expectation, or closed (HF-F83): when the header section came bare,
    as the origin server's contract has it; in general, [PSettled] asks
    for it on [ProxyDue]. *)
Theorem proxy_due_met k p1 p2 s : PRun k p1 p2 (pinit k) s -> Settled (p_dn k) p1 (dn s) -> Due p1 (dn s) ->
  ProxyMet k p1 p2 s \/ s_shut (dn s) = true.
Proof.
  intros R (_ & _ & _ & _ & S5 & S6 & _) Du. destruct (S6 Du) as [(e & Ie & A)|Sh]; [|right; exact Sh].
  assert (Fin : (exists e, In e (dec (dn s)) /\ interim (rsp_status (fst e)) = false) \/ s_shut (dn s) = true).
  { destruct A as [A|A]; [|left; exists e; auto]. destruct (S5 (ex_intro _ e (conj Ie A))) as [Fo|Sh]; [left|right; exact Sh].
    unfold final_of in Fo. apply existsb_exists in Fo as (e' & I' & N'). exists e'. split; [exact I'|apply negb_true_iff; exact N']. }
  destruct Fin as [(e' & Ie' & If)|Sh]; [left|right; exact Sh].
  destruct (In_nth_error _ _ Ie') as (j & Ne). pose proof (pi_src _ _ _ _ (prun_inv _ _ _ _ R)) as Ls.
  destruct (nth_error (src s) j) as [[i|]|] eqn:Ns.
  - left. exact (forwarded_head _ _ _ _ _ _ _ R Ne Ns).
  - destruct (starts_dec (x_hd p2) (cw (up s))) as [Hs|Nh]; [left; exact Hs|right].
    assert (Hdn : HeadIn p1 (dn s)).
    { apply (xi_head _ _ _ (xrun_inv _ _ _ (proj1 (proxy_runs _ _ _ _ R)))). left. intros E. rewrite E in Ie'. destruct Ie'. }
    exists j, e'. split; [exact Ne|split; [exact Ns|split; [exact If|exact (local_head_basis _ _ _ _ _ _ R Ne Ns If (conj (proj1 Du) Hdn) Nh)]]].
  - exfalso. apply nth_error_None in Ns. assert (j < length (dec (dn s))) by (apply nth_error_Some; congruence). lia.
Qed.

(** Responses of its own and forwarded ones, mixed (HF-F86): once the
    next server's exchange is over and the proxy handled every response,
    the forwarded ones are what [FwdAll] lets it make of the next
    server's, and the others are its own, each as [LocalOk] has it. *)
Theorem proxy_fwd_mix k p1 p2 s : PRun k p1 p2 (pinit k) s -> fwd s = length (got (up s)) -> final_got (got (up s)) = true ->
  FwdAll (x_lv (p_dn k)) (p_px k) (snd (req_version (x_q p1))) (proxy_asked (x_q p1) (x_q p2)) (req_method (x_q p1)) (got (up s)) (forwarded (dec (dn s)) (src s)) /\
  (forall j e, nth_error (dec (dn s)) j = Some e -> nth_error (src s) j = Some None -> LocalOk k p1 (fst e)).
Proof.
  intros R Fw Fg. destruct (prun_inv _ _ _ _ R) as [Rd Ru Ls _ Sq Lo _ _]. split; [|exact Lo].
  rewrite Fw, firstn_all in Sq.
  unfold final_got in Fg. apply existsb_exists in Fg as (rf & If & Pf). apply negb_true_iff in Pf.
  apply in_split in If as (l1 & l2 & El). rewrite (got_shape _ _ _ Ru _ _ _ El Pf) in El.
  rewrite El in *. destruct (seq_last _ _ _ _ _ _ _ Sq l1 rf eq_refl) as [(l' & r' & E' & S1 & F1)|[I0 _]]; [|congruence].
  rewrite E'. apply seq_all; [exact S1| |exact (FA_final _ _ _ _ _ _ _ Pf F1)].
  apply Forall_forall. intros x X. destruct (interim (rsp_status x)) eqn:Ix; [reflexivity|]. exfalso.
  apply in_split in X as (a & b & Eab). rewrite Eab, <- app_assoc in El. cbn in El.
  pose proof (got_shape _ _ _ Ru a x (b ++ [rf]) El Ix) as Z. destruct b; discriminate Z.
Qed.
(** With none of its own, the client got what [FwdAll] lets the proxy
    make of the next server's responses (HF-I-D's relation, now of a
    running proxy). *)
Theorem proxy_fwd_all k p1 p2 s : PRun k p1 p2 (pinit k) s -> fwd s = length (got (up s)) -> final_got (got (up s)) = true -> ~ In None (src s) ->
  FwdAll (x_lv (p_dn k)) (p_px k) (snd (req_version (x_q p1))) (proxy_asked (x_q p1) (x_q p2)) (req_method (x_q p1)) (got (up s)) (map fst (dec (dn s))).
Proof.
  intros R Fw Fg Nn. destruct (proxy_fwd_mix _ _ _ _ R Fw Fg) as [A _].
  rewrite (forwarded_all _ _ (eq_sym (pi_src _ _ _ _ (prun_inv _ _ _ _ R))) Nn) in A. exact A.
Qed.

(** A 407 of its own carries a challenge that applies to the proxy and
    the request (RFC 9110 §15.5.8, HF-F85), and is given only to a
    request whose credentials the proxy found lacking (§11.7.1). *)
Theorem local_407_auth k p1 r : LocalOk k p1 r -> rsp_status r = 407 ->
  (exists c, In c (read_challenges (values s_proxy_auth (to_resp r))) /\ gd_fits (p_guard k) (x_q p1) c) /\ Lacks (gd_judge (p_guard k) (x_q p1)).
Proof.
  intros (_ & _ & _ & C) S. pose proof (C S) as Ch. split; [exact (challenge_applies _ at_proxy _ _ _ Ch S)|exact (cd_only _ _ _ _ _ Ch S)].
Qed.

(** ** A finished proxy exchange

    Each connection is settled as HF-III-E has it, the upstream one
    unless it was never used (an upstream connection used and then
    closed is settled as any is); owing an answer to an expectation, the
    proxy met its own duty ([ProxyMet]), not an origin server's, or
    closed; and once it gave a final response downstream, it had handled
    every interim response read upstream before, whether or not it
    closed after: only an exchange broken off before a final response is
    freed of it (HF-F86). *)
Definition PSettled (k : pcfg) (p1 p2 : xplan) (s : pst) : Prop :=
  Settled (p_dn k) p1 (dn s) /\ (up s = xinit (p_up k) \/ Settled (p_up k) p2 (up s)) /\
  (ProxyDue p1 (dn s) -> ProxyMet k p1 p2 s \/ s_shut (dn s) = true) /\
  (final_of (dec (dn s)) = true -> Handled s).
Lemma shut_settled c p s : c_shut s = true -> s_shut s = true -> Settled c p s.
Proof. intros A B. unfold Settled. rewrite A, B. repeat split; auto; intros; try discriminate; auto. Qed.
(** Every run can be finished: closing the four ends settles it. *)
Theorem psettle_any k p1 p2 s : PRun k p1 p2 (pinit k) s -> exists s', PRun k p1 p2 s s' /\ PSettled k p1 p2 s'.
Proof.
  intros R0. destruct s as [d u o n w].
  set (d1 := mkX (cw d) (c_hold d) (c_timed d) true true (cr d) (cc d) (got d) (sr d) (s_go d) (dec d) (sw d) (s_shut d) (s_next d) (s_bare d)).
  set (d2 := mkX (cw d) (c_hold d) (c_timed d) true true (cr d) (cc d) (got d) (sr d) (s_go d) (dec d) (sw d) true (s_next d) (s_bare d)).
  set (u1 := mkX (cw u) (c_hold u) (c_timed u) true true (cr u) (cc u) (got u) (sr u) (s_go u) (dec u) (sw u) (s_shut u) (s_next u) (s_bare u)).
  set (u2 := mkX (cw u) (c_hold u) (c_timed u) true true (cr u) (cc u) (got u) (sr u) (s_go u) (dec u) (sw u) true (s_next u) (s_bare u)).
  assert (S1 : PStep k p1 p2 (mkPS d u o n w) (mkPS d1 u o n w)) by (exact (P_client k p1 p2 (mkPS d u o n w) d1 (X_cshut (p_dn k) p1 d) ltac:(repeat split))).
  assert (S2 : PStep k p1 p2 (mkPS d1 u o n w) (mkPS d2 u o n w))
    by (exact (P_serve k p1 p2 (mkPS d1 u o n w) d2 (X_sshut (p_dn k) p1 d1) ltac:(repeat split) eq_refl ltac:(intros A B; cbn in A, B; congruence))).
  assert (S3 : PStep k p1 p2 (mkPS d2 u o n w) (mkPS d2 u1 o n w))
    by (exact (P_up k p1 p2 (mkPS d2 u o n w) u1 (X_cshut (p_up k) p2 u) ltac:(repeat split) ltac:(intros X; contradiction X; reflexivity))).
  assert (S4 : PStep k p1 p2 (mkPS d2 u1 o n w) (mkPS d2 u2 o n w)) by (exact (P_origin k p1 p2 (mkPS d2 u1 o n w) u2 (X_sshut (p_up k) p2 u1) ltac:(repeat split))).
  assert (R : PRun k p1 p2 (mkPS d u o n w) (mkPS d2 u2 o n w))
    by (exact (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (PR_step _ _ _ _ _ _ (prun_one _ _ _ _ _ S1) S2) S3) S4)).
  exists (mkPS d2 u2 o n w). split; [exact R|].
  split; [apply shut_settled; reflexivity|split; [right; apply shut_settled; reflexivity|]].
  split; [intros _; right; reflexivity|exact (handled_kept _ _ _ _ (prun_trans _ _ _ _ _ _ R0 R))].
Qed.

(** ** One entry (HF149, HF150, HF-F84)

    What each side of the composition owes, carried over:
    - downstream, the client's: the request is one it may send
      ([ClientReq]) and its waiting is as HF-II-D allows ([WaitOk]), as
      in [CompliantXRun]; the proxy there is a server that forwards
      ([x_relay]);
    - upstream, the proxy's, once it used the connection: the request it
      sends is a plan, one [FwdReq] makes of the request it received (in
      place of [ClientReq]: a proxy forwards what it is given, it does not
      compose its own), with waiting as [WaitOk] allows; it reads the
      responses as a proxy ([RoleProxy]), at the same level; the next
      server is an origin server ([x_relay] false, HF-F84-R1): a chain of
      proxies is a composition of [PRun]s, not one whose next server is
      free of [x_by].
    A proxy that never used its upstream connection owes no request
    there: [HFProxyRunEx.local_refusal_e]. *)
Definition UpOk (k : pcfg) (p1 p2 : xplan) : Prop :=
  PlanOk p2 /\ FwdReq (x_lv (p_dn k)) (p_px k) (x_q p1) (x_q p2) /\ WaitOk (x_lv (p_up k)) (x_q p2) (x_wt (p_up k)).
Definition CompliantPRun (kc : client) (k : pcfg) (p1 p2 : xplan) (s : pst) : Prop :=
  PlanOk p1 /\ ClientReq (x_lv (p_dn k)) kc (x_q p1) /\ WaitOk (x_lv (p_dn k)) (x_q p1) (x_wt (p_dn k)) /\
  x_relay (p_dn k) = true /\ x_relay (p_up k) = false /\ x_ro (p_up k) = RoleProxy /\ x_lv (p_up k) = x_lv (p_dn k) /\
  (cw (up s) <> [] -> UpOk k p1 p2) /\ PRun k p1 p2 (pinit k) s.
(** The downstream exchange is one of [CompliantXRun]. *)
Theorem compliant_down kc k p1 p2 s : CompliantPRun kc k p1 p2 s -> CompliantXRun kc (p_dn k) p1 (dn s).
Proof. intros (P & C & W & _ & _ & _ & _ & _ & R). split; [exact P|split; [exact C|split; [exact W|exact (proj1 (proxy_runs _ _ _ _ R))]]]. Qed.
(** The upstream one, once used, is an exchange of HF-III-E with the
    proxy as a client that forwards. *)
Theorem compliant_up kc k p1 p2 s : CompliantPRun kc k p1 p2 s -> cw (up s) <> [] ->
  UpOk k p1 p2 /\ x_ro (p_up k) = RoleProxy /\ x_lv (p_up k) = x_lv (p_dn k) /\ XRun (p_up k) p2 (xinit (p_up k)) (up s).
Proof. intros (_ & _ & _ & _ & _ & Ro & Lv & U & R) N. split; [exact (U N)|split; [exact Ro|split; [exact Lv|exact (proj2 (proxy_runs _ _ _ _ R))]]]. Qed.
(** All the request the proxy wrote upstream is the forwarded request,
    and that is one [FwdReq] makes of the request it received. *)
Theorem proxy_request kc k p1 p2 s : CompliantPRun kc k p1 p2 s -> cw (up s) <> [] -> BodySent p2 (up s) ->
  ReqOctets strict (cw (up s)) (x_q p2) (x_cl p2) /\ FwdReq (x_lv (p_dn k)) (p_px k) (x_q p1) (x_q p2).
Proof. intros C N B. destruct (compliant_up _ _ _ _ _ C N) as ((P2 & F & _) & _). split; [exact (sent_request _ _ P2 B)|exact F]. Qed.
(** The next server's final responses rest on octets of the forwarded
    request it had received, the whole header section at least, as its
    [x_by] has it (HF-F84-R1). *)
Theorem upstream_basis kc k p1 p2 s : CompliantPRun kc k p1 p2 s ->
  forall e, In e (dec (up s)) -> interim (rsp_status (fst e)) = false ->
  exists b, Starts (x_hd p2) b /\ Starts b (sr (up s)) /\ x_by (p_up k) b (fst e).
Proof. intros (_ & _ & _ & _ & O & _ & _ & _ & R). exact (origin_basis _ _ _ (proj2 (proxy_runs _ _ _ _ R)) O). Qed.
