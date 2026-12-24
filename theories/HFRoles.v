(** * HF-II-F, the three roles (HF100, draft; RFC 9110 as a whole)

    HF-I to HF-II-E state the duties one subject at a time.  Here they are
    put together by who has them, for a client, an origin server and a
    proxy, and for one whole round.  Nothing is defined twice: each field
    of these records is a relation of the module named beside it.

    - [ClientRole]: what a request has to keep;
    - [OriginRole]: the exchange of a server that negotiates and guards
      its resources: [HFAccess.AuthExchange] of [HFNegotiated.negotiated],
      with [HFNegotiated.Shows], and the message that carries the answer;
    - [ProxyRole]: what is forwarded either way;
    - [DirectRound], [ProxyRound]: the roles in one round, with the
      readers between them; [round_direct], [round_relay]: they are trips
      of HF-I-C and HF-I-D, so all that is proved of those holds;
    - [origin_exists], [direct_exists], [proxy_exists]: all duties can be
      kept at once, at the SHOULD level;
    - [ex_round]: one such round, through a proxy.

    A draft: caches (HF-IV), the framing and the connections of HTTP/1.1
    (HF-III) and the other versions will add to it.  A proxy that answers
    by itself ([HFAccess.ProxyStep]) is not in [ProxyRole]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache CacheMore Origin Server Proxy ClientReq SenderRules Client206
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFClient HFAgent HFUri HFResource HFTargetUri HFVia HFSyntax HFProxy HFTurn HFReceive HFField HFPartial HFExact HFRelay HFTrip HFCheck HFGenerate HFMedia HFRepr HFValidator
  HFAuth HFAccess HFRequestFields HFResponseFields HFAccept HFVary HFNegotiate HFNegotiated HFSwitch.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The client *)
Record ClientRole (lv : level) (c : client) (u : about_client) (control au : bool) (q : request) : Prop := mkClientRole {
  cl_context : RequestContext lv c u q;                 (* §7.1, §9.3, §10.1, §11: HFClient, HFTargetUri, HFRequestFields, HFAuth *)
  cl_language : LanguageAsked control (req_fields q);    (* §12.5.4: HFNegotiated *)
  cl_lines : LinesOk (std au) (req_fields q);            (* §5.3: HFField *)
  cl_upgrade : field_values s_upgrade (req_fields q) = [] \/ exists ps, UpgradeSent ps (field_values s_upgrade (req_fields q))   (* §7.8: HFSwitch *)
}.

(** ** The origin server

    [Passes]: the guard has nothing against the request.

    [al]: the methods the resource supports; [ad], [need]: what it wants
    to tell of its software; [k]: its clock. *)
Definition Passes (g : guard) (q : request) : Prop := gd_judge g q = HFAccess.Open \/ gd_judge g q = Accepted.
Section Origin.
Context {St : Type} (A : app St) (C : coders) (N : negotiator (St := St)) (g : guard) (U : upgrades) (k : clock) (ad need : part -> Prop) (au : bool).
Record OriginRole (L : local) (lv : level) (s : St) (q : request) (s' : St) (r : resp) (w : response) : Prop := mkOriginRole {
  og_exchange : AuthExchange (negotiated A N) g L lv (s, q) q (s', q) r;   (* §9, §11, §13, §14, §15: HFExchange, HFAccess *)
  og_shows : Subject A N s q -> Passes g q \/ ~ In (status r) [401; 403; 404] -> Shows A C N lv s q r;   (* §8, §12: HFNegotiated; but not for a refusal by the guard *)
  og_context : ResponseContext lv (l_year L) (a_allow A s (a_target A q)) ad need r;   (* §10.2, §11: HFResponseFields *)
  og_writes : Writes r w;                                          (* the message: HFReceive *)
  og_sendable : server_ok q [w] = true;                            (* Server *)
  og_upgrade : UpgradeOk U q (to_resp w);                          (* §7.8, §15.5.22: HFSwitch *)
  og_date : OriginDate lv k (rsp_status w) (rsp_fields w);         (* §6.6.1: HFGenerate *)
  og_lines : LinesOk (std au) (rsp_fields w)                       (* §5.3 *)
}.
Definition OD : app (St * request) := guarded (negotiated A N) g.
(** The entry is also one of the exchange of HF-I. *)
Theorem origin_exchange L lv s q s' r w : OriginRole L lv s q s' r w -> Exchange OD L lv (s, q) q (s', q) r.
Proof. intros H. exact (proj1 (og_exchange _ _ _ _ _ _ _ H)). Qed.

(** *** All of it at once *)
Definition context_names : list bytes := [s_proxy_auth; s_allow; s_location; s_retry_after; s_server].
Lemma quiet_context lv y al r l : Challenges true l (values s_www_auth r) -> (forall n, In n context_names -> values n r = []) -> ResponseContext lv y al ad need r.
Proof.
  intros CH Q. constructor.
  - intros pl [-> | ->]; [exists l; exact CH|]. exists []. cbn [at_proxy pl_asks]. rewrite Q by (cbn; tauto). apply no_challenges.
  - left. apply Q. cbn. tauto.
  - left. apply Q. cbn. tauto.
  - left. apply Q. cbn. tauto.
  - left. apply Q. cbn. tauto.
Qed.
(** What is left once there is an answer: the message. *)
Lemma origin_message L lv s q s' r : obeys Should lv -> ClockOk k -> AuthExchange (negotiated A N) g L Should (s, q) q (s', q) r -> AuthExchange (negotiated A N) g L lv (s, q) q (s', q) r ->
  (Subject A N s q -> Passes g q \/ ~ In (status r) [401; 403; 404] -> Shows A C N lv s q r) -> ResponseContext lv (l_year L) (a_allow A s (a_target A q)) ad need r ->
  Wire r -> LinesOk (std au) (rfields r) -> OriginRole L lv s q s' r (write_stamped k (req_method q) r).
Proof.
  intros O CK XS X SH CX WR LO. pose proof (proj1 XS) as E.
  assert (ND : values s_date r = []) by (apply WR; cbn; auto 9).
  assert (E' : field_values s_date (rsp_fields (write (req_method q) r)) = []) by (rewrite write_others by discriminate; exact ND).
  constructor; try assumption.
  - exact (stamped_writes k _ r ND).
  - change (server_ok q ([] ++ [write_stamped k (req_method q) r]) = true). apply single_ok; [|exact (exchange_final _ _ _ _ _ _ _ E)].
    apply stamped_ok; [exact CK|]. apply write_one_ok; [exact (exchange_framed _ _ _ _ _ _ _ E)|exact (exchange_final _ _ _ _ _ _ _ E)|exact (exchange_required _ _ _ _ _ _ _ E)|exact (wire_sendable q r WR)].
  - pose proof (exchange_final _ _ _ _ _ _ _ E) as F. apply upgrade_ignored; cbn [to_resp status write_stamped rsp_status]; [lia|apply WR|].
    unfold values. cbn [to_resp rfields]. destruct (stamped_writes k (req_method q) r ND) as (_ & _ & _ & V & _). rewrite V by discriminate. apply WR. cbn. auto 9.
  - apply (origin_date_obeys Should lv); [exact O|]. exact (stamp_ok k (status r) _ CK E').
  - apply stamp_lines; [exact E'|apply write_lines; exact LO].
Qed.
Lemma refusal_quiet l m : l <> [] -> Forall chal_ok l -> LinesOk (std au) (rfields (HFAccess.refusal 401 l m)) /\ (forall n, In n context_names -> values n (HFAccess.refusal 401 l m) = []).
Proof.
  intros _ _. split.
  - intros n H. exfalso. change (field_values n (rfields (HFAccess.refusal 401 l m))) with (values n (HFAccess.refusal 401 l m)) in H. rewrite refusal_values in H. destruct (_ && _); cbn in H; lia.
  - intros n I. rewrite refusal_values. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.
Lemma one_line (x : bytes) (f : list field) n : (exists w, f = [(x, w)]) \/ f = [] -> length (field_values n f) <= if bytes_eqb (lower x) n then 1 else 0.
Proof. intros [(w & ->)| ->]; [|destruct (bytes_eqb _ _); cbn; lia]. unfold field_values. cbn [filter fst]. destruct (bytes_eqb _ _); cbn; lia. Qed.
Lemma answer_lines s q m : LinesOk (std au) (rfields (answer A N s q m)).
Proof.
  assert (V : LinesOk (std au) (vary_field (ng_names N s (a_target A q)))) by (intros n H; exfalso; destruct (ng_names N s (a_target A q)) as [|x l]; [cbn in H; lia|]; pose proof (one_line (B "Vary") (vary_field (x :: l)) n (or_introl (ex_intro _ _ eq_refl))) as X; destruct (bytes_eqb _ n); lia).
  unfold answer. destruct (ng_sel N s q) as [v| |]; [|exact V..]. cbn [rfields shown p_fields].
  intros n H. exfalso. unfold describe in H. rewrite !fv_app, !length_app in H. set (a := vr_about v) in *.
  pose proof (one_line (B "Content-Type") (ctype_field (ab_type a)) n ltac:(destruct (ab_type a); [left; eexists; reflexivity|right; reflexivity])) as L1.
  pose proof (one_line (B "Content-Encoding") (encoding_field (ab_codings a)) n ltac:(destruct (ab_codings a); [right; reflexivity|left; eexists; reflexivity])) as L2.
  pose proof (one_line (B "Content-Language") (lang_field (ab_langs a)) n ltac:(destruct (ab_langs a); [right; reflexivity|left; eexists; reflexivity])) as L3.
  pose proof (one_line s_etag (tag_stamp (ab_tag a)) n ltac:(destruct (ab_tag a) as [[? ?]|]; [left; eexists; reflexivity|right; reflexivity])) as L4.
  pose proof (one_line s_last_modified (lm_stamp (sent_at (ng_clock N s)) (ab_assigned a) (ab_changed a)) n ltac:(unfold lm_stamp; destruct (ab_changed a); [|right; reflexivity]; destruct (sent_at _); [left; eexists; reflexivity|]; destruct (ab_assigned a); [left; eexists; reflexivity|right; reflexivity])) as L5.
  pose proof (one_line (B "Vary") (vary_field (ng_names N s (a_target A q))) n ltac:(destruct (ng_names N s (a_target A q)); [right; reflexivity|left; eexists; reflexivity])) as L6.
  assert (T : (if bytes_eqb (lower (B "Content-Type")) n then 1 else 0) + ((if bytes_eqb (lower (B "Content-Encoding")) n then 1 else 0) + ((if bytes_eqb (lower (B "Content-Language")) n then 1 else 0) + ((if bytes_eqb (lower s_etag) n then 1 else 0) + ((if bytes_eqb (lower s_last_modified) n then 1 else 0) + (if bytes_eqb (lower (B "Vary")) n then 1 else 0))))) <= 1).
  { repeat match goal with |- context [bytes_eqb ?x n] => let E := fresh in destruct (bytes_eqb x n) eqn:E; [apply bytes_eqb_eq in E; subst n|] end; vm_compute; lia. }
  lia.
Qed.
Variable target_bare : forall q, a_target A (bare q) = a_target A q.
Variable target_get : forall q, a_target A (as_get q) = a_target A q.
(** The server is ready for the request: it is for a negotiated resource,
    without conditions or a range.  With them there is the exchange of
    [HFNegotiated.serve_exists]. *)
Record Ready (s : St) (q : request) : Prop := mkReady {
  rd_subject : Subject A N s q;
  rd_open : HFNegotiated.Open A s q;
  rd_listed : ng_sel N s q = Listed -> a_preferred A s (checked (bare q)) = false;
  rd_plain : forall n, In n bare_names -> field_values n (req_fields q) = []
}.
Theorem origin_exists L s q : ServerOk A -> NegotiatorOk A C N Should -> GuardOk g -> ClockOk k -> gd_judge g q <> Inadequate -> (forall p a, exists b, a_side A p a b) -> Ready s q ->
  exists n s' r w, OriginRole (with_pre n L) Should s q s' r w /\ Wire r.
Proof.
  intros SV K [J G] CK NI SD [SJ OP LI PL]. destruct (SD (bare q) s) as (s' & D). assert (OB : obeys Should Should) by (cbn; auto).
  assert (Z : Passes g q \/ Lacks (gd_judge g q)) by (unfold Passes; destruct (gd_judge g q); cbn; tauto). destruct Z as [V|V].
  - destruct (serve_plain A C N target_bare target_get SV L s q s' K SJ OP LI PL D) as [[X SH] WR]. set (r := answer A N s q (req_method q)) in *.
    assert (Q : forall n, ~ In n [s_ctype; s_ce; s_cl; s_etag; s_last_modified; s_vary] -> values n r = []) by (intros n; apply answer_none).
    assert (WA : values s_www_auth r = []) by (apply Q; intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I).
    assert (AX : AuthExchange (negotiated A N) g (with_pre (status r) L) Should (s, q) q (s', q) r).
    { apply auth_passes; [exact V|exact X| |exists []; rewrite WA; apply no_challenges]. unfold r, answer. destruct (ng_sel N s q); discriminate. }
    exists (status r), s', r, (write_stamped k (req_method q) r). split; [|exact WR]. apply origin_message; auto; [|exact (answer_lines s q _)].
    apply (quiet_context _ _ _ _ []); [rewrite WA; apply no_challenges|]. intros n I. apply Q. intros I'. cbn in I. repeat (destruct I as [<-|I]; [vm_compute in I'; repeat (destruct I' as [I'|I']; [discriminate I'|]); exact I'|]). destruct I.
  - destruct (G q V) as (l & c & F & I & FT). assert (N0 : l <> []) by (intros ->; exact I). destruct (refusal_quiet l (req_method q) N0 F) as [RL RQ].
    destruct (guard_answers (negotiated A N) g L (s, q) (s', q) q 401 l SV N0 F (ex_intro _ c (conj I FT)) (conj D eq_refl) (J q) (or_introl (conj eq_refl V))) as [X CH].
    exists 401, s', (HFAccess.refusal 401 l (req_method q)), (write_stamped k (req_method q) (HFAccess.refusal 401 l (req_method q))). split; [|exact (refusal_wire l _ N0 F)]. apply origin_message; auto.
    + split; assumption.
    + split; assumption.
    + intros _ [P|P]; [exfalso; destruct P as [P|P]; rewrite P in V; cbn in V; intuition discriminate|exfalso; apply P; left; reflexivity].
    + apply (quiet_context _ _ _ _ l); [|exact RQ]. rewrite refusal_values. exact (proj1 (proj2 (challenges_written l F))).
    + exact (refusal_wire l _ N0 F).
Qed.
End Origin.

(** ** The proxy

    [gp]: what it asks for itself; [coop]: it shares credentials with the
    next proxies.  From the request [q1] it has read it makes [q2]; from
    the answers [ws] to that, [ws']. *)
Record ProxyRole (lv : level) (px : proxy) (gp : guard) (coop : bool) (q1 q2 : request) (ws ws' : list response) : Prop := mkProxyRole {
  pr_step : ProxyStep lv px gp coop q1 (inl q2);     (* §7.6, §7.7, §11.7: HFProxy.FwdReq, with LoopOk *)
  pr_sendable : ser_ok q2 = true;                    (* H1Ser *)
  pr_answers : FwdAll lv px (snd (req_version q1)) (proxy_asked q1 q2) (req_method q1) ws ws';   (* §7.6, §7.7, §15.2: HFProxy *)
  pr_message : server_ok q1 ws' = true
}.
Lemma step_forward lv px gp coop q1 q2 : ProxyStep lv px gp coop q1 (inl q2) -> FwdReq lv px q1 q2.
Proof. intros H. inversion H; subst. assumption. Qed.

(** ** One round *)
Section Rounds.
Context {St : Type} (A : app St) (C : coders) (N : negotiator (St := St)) (g gp : guard) (U : upgrades) (k : clock) (ad need : part -> Prop) (au : bool).
Abbreviation Origin := (OriginRole A C N g U k ad need au).
Abbreviation D := (OD A N g).
Inductive DirectRound (L : local) (lv : level) (c : client) (u : about_client) (control : bool) (p : Profile) (rp : RProfile) (s : St) (q q' : request) (s' : St) (r : resp) (seen : list response) : Prop :=
| DR w : ClientRole lv c u control au q -> Reads p q q' -> req_sim q q' -> Origin L lv s q' s' r w -> Sees rp q [w] seen -> DirectRound L lv c u control p rp s q q' s' r seen.
Inductive ProxyRound (L : local) (lv : level) (c : client) (u : about_client) (control : bool) (px : proxy) (coop : bool) (p1 p2 : Profile) (rp1 rp2 : RProfile) (s : St) (q q1 q2 q3 : request) (s' : St) (r : resp) (seen : list response) : Prop :=
| PR w ws ws' : ClientRole lv c u control au q -> c_direct c = false -> Reads p1 q q1 -> req_sim q q1 -> ProxyRole lv px gp coop q1 q2 ws ws' -> Reads p2 q2 q3 -> req_sim q2 q3 ->
    Origin L lv s q3 s' r w -> Sees rp1 q2 [w] ws -> Sees rp2 q ws' seen -> ProxyRound L lv c u control px coop p1 p2 rp1 rp2 s q q1 q2 q3 s' r seen.
Theorem round_direct L lv c u control p rp s q q' s' r seen : DirectRound L lv c u control p rp s q q' s' r seen -> DirectVia D L lv c p rp (s, q') q q' [] (s', q') r seen.
Proof. intros [w CL R S OR V]. apply D_trip with (w := w); [exact (rc_client _ _ _ _ (cl_context _ _ _ _ _ _ CL))|exact R|exact S|exact (origin_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OR)|apply OR|apply OR|exact V]. Qed.
Theorem round_relay L lv c u control px coop p1 p2 rp1 rp2 s q q1 q2 q3 s' r seen : ProxyRound L lv c u control px coop p1 p2 rp1 rp2 s q q1 q2 q3 s' r seen ->
  RelayVia D L lv c px p1 p2 rp1 rp2 (s, q3) q q1 q2 q3 [] (s', q3) r seen.
Proof.
  intros [w ws ws' CL DI R1 S1 [PS SO FA SO'] R2 S2 OR V1 V2]. apply R_trip with (w := w) (ws2 := ws) (ws3 := ws'); try assumption;
    [exact (rc_client _ _ _ _ (cl_context _ _ _ _ _ _ CL))|exact (step_forward _ _ _ _ _ _ PS)|exact (origin_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OR)|apply OR|apply OR].
Qed.

(** All roles can be kept at once. *)
Variable target_bare : forall q, a_target A (bare q) = a_target A q.
Variable target_get : forall q, a_target A (as_get q) = a_target A q.
Hypotheses (SV : ServerOk A) (K : NegotiatorOk A C N Should) (G : GuardOk g) (CK : ClockOk k) (SD : forall p a, exists b, a_side A p a b).
Theorem direct_exists L c u control p rp s q : ClientRole Should c u control au q -> gd_judge g q <> Inadequate -> Ready A N s q ->
  exists n s' r seen, DirectRound (with_pre n L) Should c u control p rp s q q s' r seen.
Proof.
  intros CL NI RD. destruct (origin_exists A C N g U k ad need au target_bare target_get L s q SV K G CK NI SD RD) as (n & s' & r & w & OR & WR). pose proof (rc_client _ _ _ _ (cl_context _ _ _ _ _ _ CL)) as CQ.
  assert (SM : req_sim q q) by (repeat split; apply fs_sim_refl). destruct (server_seen rp q q [w] SM (og_sendable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OR)) as (seen & V & _).
  exists n, s', r, seen. apply DR with (w := w); [exact CL|exact (reads_self p q (client_ok_ser _ (proj1 CQ)))|exact SM|exact OR|exact V].
Qed.
Theorem proxy_exists L c u control px p1 p2 rp1 rp2 s q q2 : ClientRole Should c u control au q -> c_direct c = false -> PxFields px -> relay_req px q = Some q2 -> gd_judge gp q = HFAccess.Open ->
  gd_judge g q2 <> Inadequate -> Ready A N s q2 -> exists n s' r seen, ProxyRound (with_pre n L) Should c u control px false p1 p2 rp1 rp2 s q q q2 q2 s' r seen.
Proof.
  intros CL DI PF RQ GP NI RD. destruct (origin_exists A C N g U k ad need au target_bare target_get L s q2 SV K G CK NI SD RD) as (n & s' & r & w & OR & WR). pose proof (rc_client _ _ _ _ (cl_context _ _ _ _ _ _ CL)) as CQ.
  assert (SM : forall x, req_sim x x) by (intros x; repeat split; apply fs_sim_refl). pose proof (relay_req_ok _ _ _ (proj1 PF) RQ) as FQ. pose proof (relay_req_ser _ _ _ RQ) as O2.
  pose proof (origin_exchange _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OR) as X. pose proof (exchange_final _ _ _ _ _ _ _ X) as FI. pose proof (exchange_framed _ _ _ _ _ _ _ X) as FR. pose proof (og_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OR) as WW.
  pose proof (og_sendable _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ OR) as OS. assert (OK : one_ok q2 w = true) by (unfold server_ok in OS; cbn [forallb] in OS; rewrite !andb_true_iff in OS; tauto).
  assert (M : req_method q = req_method q2) by (symmetry; exact (fq_method _ _ _ _ FQ)). pose proof WW as (_ & WS & WB & _).
  assert (NI2 : interim (rsp_status w) = false) by (unfold interim; apply andb_false_iff; left; apply andb_false_iff; right; apply Nat.ltb_ge; rewrite WS; exact (proj1 FI)).
  destruct (relay_resp_some px q q2 r w PF M WW OK FI (proj2 (proj2 (proj2 WR))) (wire_sendable q2 r WR)) as (w3 & RR & OK3).
  { intros m _. rewrite (wire_options r WR). intros []. }
  { unfold values. rewrite (proj1 (proj2 (proj2 WR))) by (cbn; auto 9). reflexivity. }
  assert (FRS : FwdResp Should px (req_method q) w w3) by (apply relay_resp_ok; [exact (proj1 PF)|rewrite M, WS, WB; intros Y; exact (fr_empty _ _ FR (or_introl Y))|exact RR]).
  assert (ST3 : rsp_status w3 = status r).
  { clear - RR WS. unfold relay_resp in RR. cbv zeta in RR. match type of RR with (if ?b then _ else _) = _ => destruct b end; [|discriminate RR]. destruct (px_clock px) as [[y now]|]; injection RR as <-; exact WS. }
  assert (SO3 : server_ok q [w3] = true) by (apply (single_ok q w3 OK3); rewrite ST3; exact FI).
  destruct (server_seen rp2 q q [w3] (SM q) SO3) as (seen & V3 & _).
  assert (V2 : Sees rp1 q2 [w] [w]).
  { intros eof y. pose proof (one_ok_rser _ _ OK) as RO. apply exchange_ser; [cbn [shape_ok]; rewrite NI2; reflexivity|cbn; rewrite RO; reflexivity|].
    cbn [forallb]. replace (rsp_status w =? 101) with false; [rewrite orb_true_r; reflexivity|]. symmetry. apply Nat.eqb_neq. rewrite WS. lia. }
  exists n, s', r, seen. apply PR with (w := w) (ws := [w]) (ws' := [w3]); try assumption; try apply SM.
  - exact (reads_self p1 q (client_ok_ser _ (proj1 CQ))).
  - constructor; [|exact O2|apply FA_final; assumption|exact SO3]. apply PS_forward; [exact FQ|left; exact GP|intros Y; contradiction].
  - exact (reads_self p2 q2 O2).
Qed.
End Rounds.

(** ** One round, through a proxy

    A GET for "http://h.example/" with preferences, credentials and a
    From, by a proxy that asks for nothing, to the server of
    [HFNegotiated.ex_n] behind the guard [HFAccess.door]. *)
Definition no_upgrades : upgrades := mkUpgrades (fun _ => []) (fun _ => 0) (fun _ _ => True) (fun _ => false).
Definition open_guard : guard := mkGuard (fun _ => HFAccess.Open) (fun _ _ => True).
Definition far_c : client := mkClient false (fun _ _ => false) (fun _ => false).
Definition far_u (Mailbox : bytes -> Prop) : about_client :=
  mkAboutClient Mailbox (mkSender false (Some (B "a@b.example"))) NoUri ToProxy false (parse_ref (B "http://h.example/")) (mkIn None false None) false (fun _ => False) (fun _ => True) (mkWaiting false false).
Definition far_q : request := with_wishes ex_p1 (mkRequest s_GET (B "http://h.example/") (1, 1)
  [(B "Host", B "h.example"); (B "From", B "a@b.example"); (B "User-Agent", B "x/1.0 (y)"); (B "Authorization", chal_text [key_c])] [] []).
Lemma far_client (Mailbox : bytes -> Prop) : Mailbox (B "a@b.example") -> ClientRole Should far_c (far_u Mailbox) true true far_q.
Proof.
  intros M. constructor; [constructor|discriminate|apply lines_ok_iff; vm_compute; reflexivity|left; vm_compute; reflexivity].
  - split; [vm_compute; reflexivity|]. split; [intros _ _ X; destruct (X eq_refl)|]. split; [discriminate|]. split; [discriminate|]. left. vm_compute. reflexivity.
  - split; [|discriminate]. constructor; [exists false; apply http_uri_ok_iff; vm_compute; reflexivity| |discriminate]. exists (B "http"), (B "h.example"). repeat split; vm_compute; reflexivity.
  - exists []. split; [exists []; split; [reflexivity|constructor]|split; [constructor|right; constructor]].
  - split; [discriminate|reflexivity].
  - split; [right; exists (B "a@b.example"); split; [vm_compute; reflexivity|exact M]|]. split; [discriminate|]. intros _ X. discriminate X.
  - exact (referer_silent Should NoUri _).
  - exists []. split; [exists []; split; [reflexivity|constructor]|split; [constructor|right; constructor]].
  - split; [|intros _ _ X; vm_compute in X; discriminate X]. right. exists (B "x/1.0 (y)"), [Product (B "x") (Some (B "1.0")); Note (B "(y)")]. split; [vm_compute; reflexivity|]. split; [|split; [repeat constructor; intros []|intros _; repeat constructor]].
    assert (CM : Comment (B "(y)")) by (exists [x79]; split; [apply (In_text x79 []); [apply matchb_spec; reflexivity|constructor]|reflexivity]).
    refine (software_written (B "x") (Some (B "1.0")) [Note (B "(y)")] _). constructor; [split; apply matchb_spec; reflexivity|constructor; [exact CM|constructor]].
  - intros pl [->| ->]; [right|left; vm_compute; reflexivity]. exists key_c, (chal_text [key_c]). split; [vm_compute; reflexivity|exact (proj1 (creds_written key_c key_ok))].
Qed.
(** What the proxy makes of it. *)
Definition near_q : request := mkRequest s_GET [x2f] (1, 1)
  ([(B "Host", B "h.example"); (B "From", B "a@b.example"); (B "User-Agent", B "x/1.0 (y)"); (B "Authorization", chal_text [key_c])] ++ ask_fields ex_p1 ++ [(s_via, B "1.1 p")]) [] [].
Lemma near_made : relay_req (ex_px false) far_q = Some near_q.
Proof. vm_compute. reflexivity. Qed.
(** The variant with the best weights arrives, and the origin server had
    let the request pass. *)
Theorem ex_round (Mailbox : bytes -> Prop) L p1 p2 rp1 rp2 : Mailbox (B "a@b.example") ->
  exists n s' r seen, ProxyRound toy toy_coders (ex_n true) door open_guard no_upgrades NoClock (fun _ => False) (fun _ => True) true (with_pre n L) Should far_c (far_u Mailbox) true (ex_px false) false p1 p2 rp1 rp2 toy_s far_q far_q near_q near_q s' r seen /\
    gd_judge door near_q = Accepted /\ ng_sel (ex_n true) toy_s near_q = Chosen ex_co.
Proof.
  intros M. assert (V : gd_judge door near_q = Accepted) by (vm_compute; reflexivity). assert (S0 : ng_sel (ex_n true) toy_s near_q = Chosen ex_co) by (vm_compute; reflexivity).
  assert (RD : Ready toy (ex_n true) toy_s near_q).
  { constructor.
    - split; [reflexivity|vm_compute; discriminate].
    - split; [reflexivity|split; [reflexivity|cbn; tauto]].
    - rewrite S0. discriminate.
    - intros n I. cbn in I. repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]). destruct I. }
  destruct (proxy_exists toy toy_coders (ex_n true) door open_guard no_upgrades NoClock (fun _ => False) (fun _ => True) true (fun _ => eq_refl) (fun _ => eq_refl) (ok_server toy toy_ok) (ex_ok true) door_guard I toy_side
    L far_c (far_u Mailbox) true (ex_px false) p1 p2 rp1 rp2 toy_s far_q near_q (far_client Mailbox M) eq_refl ex_px_fields near_made eq_refl ltac:(rewrite V; discriminate) RD) as (n & s' & r & seen & X).
  exists n, s', r, seen. split; [exact X|]. split; [exact V|exact S0].
Qed.
