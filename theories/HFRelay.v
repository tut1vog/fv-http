(** * HF-I-D, client to proxy to origin and back (HF39)

    [Relay]: the client sends [q]; one proxy reads it, forwards it as
    [HFProxy.FwdReq] lets it; the origin server reads that and answers by
    [HFExchange.Exchange], after interim responses of its own; the proxy
    reads and forwards all of them ([FwdAll]); the client reads what
    arrives.  Four messages on two connections, each read by a recipient
    of any profile.

    [relay_sees]: the client ends up with the origin's answer.
    [relay_complete]: for a request the proxy can forward and an answer of
    the origin that can cross it, the trip can be completed.  One request, one proxy: connections that are
    reused, pipelining, pools and streaming are HF-III's. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Prefix Response H1Ser RSer Proxy LastHop Conditional Range Cache Origin Server
  ClientReq HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFProxy HFReceive.
Import ListNotations.

Section Relay.
Context {St : Type} (A : app St) (L : local).

(** The messages between: [q1] as the proxy received the request, [q2] as
    it forwarded it, [q3] as the origin received it, [ls] the origin's
    interim responses.  A 100 stays with the proxy only if [q2] expects it
    and [q1] did not ([proxy_asked]). *)
Inductive RelayVia (lv : level) (c : client) (px : proxy) (p1 p2 : Profile) (rp1 rp2 : RProfile) (s : St) (q q1 q2 q3 : request)
  (ls : list response) (s' : St) (r : resp) (seen : list response) : Prop :=
| R_trip w ws2 ws3 :
    ClientReq lv c q -> c_direct c = false ->
    Reads p1 q q1 -> req_sim q q1 ->                               (* client to proxy *)
    FwdReq lv px q1 q2 -> ser_ok q2 = true ->
    Reads p2 q2 q3 -> req_sim q2 q3 ->                             (* proxy to origin *)
    Exchange A L lv s q3 s' r -> Writes r w -> server_ok q3 (ls ++ [w]) = true ->
    Sees rp1 q2 (ls ++ [w]) ws2 ->                                 (* origin to proxy *)
    FwdAll lv px (snd (req_version q1)) (proxy_asked q1 q2) (req_method q1) ws2 ws3 -> server_ok q1 ws3 = true ->
    Sees rp2 q ws3 seen ->                                         (* proxy to client *)
    RelayVia lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen.
Definition Relay (lv : level) (c : client) (px : proxy) (p1 p2 : Profile) (rp1 rp2 : RProfile) (s : St) (q : request)
  (s' : St) (r : resp) (seen : list response) : Prop :=
  exists q1 q2 q3 ls, RelayVia lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen.

(** What the origin server is asked is what the client asked: the method,
    and the content unless the proxy transforms. *)
Theorem relay_asks lv c px p1 p2 rp1 rp2 s q s' r seen : Relay lv c px p1 p2 rp1 rp2 s q s' r seen ->
  exists q3, Exchange A L lv s q3 s' r /\ req_method q3 = req_method q /\ req_target q3 = next_target px q /\
    (px_transforms px = false -> req_body q3 = req_body q).
Proof.
  intros (q1 & q2 & q3 & ls & [w ws2 ws3 _ _ _ S1 F _ _ S2 X _ _ _ _ _ _]). exists q3. split; [exact X|].
  destruct S1 as (M1 & T1 & _ & _ & B1 & _). destruct S2 as (M2 & T2 & _ & _ & B2 & _). destruct F.
  split; [congruence|]. split; [rewrite <- T2, fq_target; unfold next_target; rewrite M1, T1; reflexivity|].
  intros N. specialize (fq_body N). congruence.
Qed.

(** So a safe request stays safe through a proxy. *)
Theorem relay_safe lv c px p1 p2 rp1 rp2 s q s' r seen : Relay lv c px p1 p2 rp1 rp2 s q s' r seen ->
  is_safe (req_method q) = true -> exists s1 k, Same A s s1 /\ a_side A k s1 s'.
Proof.
  intros R Z. destruct (relay_asks _ _ _ _ _ _ _ _ _ _ _ _ R) as (q3 & X & M & _). rewrite <- M in Z.
  exact (safe_exchange A L lv s q3 s' r Z X).
Qed.

(** Options read from fields that differ in runs of spaces only. *)
Lemma options_sim n fs fs' : ~ In SP n -> fs_sim fs fs' -> In n (conn_options fs) -> In n (conn_options fs').
Proof.
  intros N F I. apply (field_values_sim s_connection) in F. unfold conn_options in *.
  assert (E : map sq (map lower (list_elems (field_values s_connection fs))) = map sq (map lower (list_elems (field_values s_connection fs')))).
  { assert (G : forall l, map sq (map lower l) = map lower (map sq l)) by (intros l; rewrite !map_map; apply map_ext; intros u; apply sq_lower).
    rewrite !G, <- !list_elems_sq, F. reflexivity. }
  apply (in_map sq) in I. rewrite E in I. apply in_map_iff in I as (v & V & I).
  rewrite (sq_eq_nosp n n v N (eq_sym V) eq_refl) in I. exact I.
Qed.

Lemma sims_trans l1 l2 l3 : Forall2 rsp_sim l1 l2 -> Forall2 rsp_sim l2 l3 -> Forall2 rsp_sim l1 l3.
Proof.
  intros H. revert l3. induction H as [|a b l l' H _ IH]; intros l3 K; inversion K; subst; constructor; eauto using rsp_sim_trans.
Qed.
Lemma sees_sim q q' rp ws seen : req_sim q q' -> server_ok q' ws = true -> Sees rp q ws seen -> Forall2 rsp_sim ws seen.
Proof.
  intros S K V. destruct (server_seen rp q q' ws S K) as (seen' & V' & F). exact (sims_trans _ _ _ F (sees_unique _ _ _ _ _ _ V' V)).
Qed.
Lemma sims_last l a seen : Forall2 rsp_sim (l ++ [a]) seen -> exists l' b, seen = l' ++ [b] /\ rsp_sim a b /\ length l' = length l.
Proof.
  intros H. apply Forall2_app_inv_l in H as (l' & fl & F1 & F2 & ->). inversion F2 as [|? b ? ? H H0]; subst. inversion H0; subst.
  exists l', b. split; [reflexivity|]. split; [exact H|]. symmetry. exact (Forall2_length F1).
Qed.

(** §7.6, §7.7: the client sees the origin's answer: its status, its
    content unless the proxy transforms, and the values of every field
    meant for all recipients, up to runs of spaces. *)
Theorem relay_sees lv c px p1 p2 rp1 rp2 s q s' r seen : Relay lv c px p1 p2 rp1 rp2 s q s' r seen ->
  exists f, final_of seen = Some f /\
    (rsp_status f = status r \/ (px_transforms px = true /\ status r = 200 /\ rsp_status f = 203)) /\
    (px_transforms px = false \/ no_transform (rsp_fields f) = true /\ px_blocks px s_cache_control = false /\
       ~ In s_cache_control (conn_options (rfields r)) -> rsp_body f = rbody r) /\
    forall n, ~ In SP n -> EndToEnd px remade_resp (conn_options (rfields r)) n \/ (In n untouched /\ ~ In n (conn_options (rfields r))) ->
      map sq (field_values n (rsp_fields f)) = map sq (values n r).
Proof.
  intros (q1 & q2 & q3 & ls & [w ws2 ws3 _ _ _ S1 _ _ _ S2 _ (_ & W1 & W2 & W3 & _) K V2 FA K3 V3]).
  pose proof (sees_sim _ _ _ _ _ S2 K V2) as F2. destruct (sims_last _ _ _ F2) as (l2 & a & -> & (_ & A1 & _ & A2 & A3 & _) & _).
  destruct (fwd_all_final _ _ _ _ _ _ _ FA) as (l & a0 & l' & a' & E1 & -> & FR & _).
  apply app_inj_tail in E1 as [_ <-].
  destruct (sims_last _ _ _ (sees_sim _ _ _ _ _ S1 K3 V3)) as (l3 & f & -> & (_ & B1 & _ & B2 & B3 & _) & _).
  exists f. split; [apply last_app|]. destruct FR.
  assert (CO : forall n, ~ In SP n -> In n (conn_options (rsp_fields a)) -> In n (conn_options (rfields r))).
  { intros n N I. apply (options_sim n _ _ N (fs_sim_sym _ _ A2)) in I. unfold conn_options in *. rewrite (W3 s_connection) in I by discriminate. exact I. }
  assert (FV : forall n, ~ In SP n -> EndToEnd px remade_resp (conn_options (rfields r)) n \/ (In n untouched /\ ~ In n (conn_options (rfields r))) ->
      map sq (field_values n (rsp_fields f)) = map sq (values n r)).
  { intros n N H. assert (N1 : n <> s_content_length).
    { destruct H as [(_ & _ & R & _)|[I _]]; intros ->; [apply R; cbn; tauto|]. cbn in I.
      repeat (destruct I as [I|I]; [discriminate I|]). exact I. }
    assert (N2 : n <> s_date).
    { destruct H as [(_ & _ & R & _)|[I _]]; intros ->; [apply R; cbn; tauto|]. cbn in I.
      repeat (destruct I as [I|I]; [discriminate I|]). exact I. }
    unfold values. rewrite <- (W3 n N1 N2), (field_values_sim n _ _ A2), <- (field_values_sim n _ _ B2). f_equal.
    destruct H as [(O & H1 & H2 & H3)|[I O]].
    - apply fr_fields. split; [intros X; exact (O (CO n N X))|auto].
    - apply fr_untouched; [exact I|]. intros X. exact (O (CO n N X)). }
  split; [destruct fr_status as [X|(X & Y & Z)]; [left; congruence|right; repeat split; congruence]|]. split; [|exact FV].
  intros H. enough (rsp_body a' = rsp_body a) by congruence. destruct fr_body as [X|[X Y]]; [exact X|].
  destruct H as [H|(H & BL & O)]; [congruence|]. exfalso. rewrite <- not_true_iff_false in Y. apply Y. clear Y.
  assert (N : ~ In SP s_cache_control) by (intros I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I).
  assert (EE : EndToEnd px remade_resp (conn_options (rsp_fields a)) s_cache_control).
  { split; [intros I; exact (O (CO _ N I))|]. split; [|split; [|exact BL]]; intros I; cbn in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I. }
  pose proof (fr_fields _ EE) as FC. pose proof (field_values_sim s_cache_control _ _ B2) as SC. rewrite FC in SC.
  unfold no_transform in *. apply mem_In in H. apply mem_In. apply in_map_iff in H as (e & E & I). apply in_map_iff.
  apply (in_map sq) in I. rewrite <- list_elems_sq, <- SC, list_elems_sq in I. apply in_map_iff in I as (e' & E' & I').
  exists e'. split; [|exact I'].
  assert (NS : ~ In SP s_no_transform) by (intros X0; cbn in X0; repeat (destruct X0 as [X0|X0]; [discriminate X0|]); exact X0).
  apply (sq_eq_nosp s_no_transform (lower e) (lower e') NS); [|exact E]. rewrite !sq_lower. congruence.
Qed.

Lemma sims_status l l' : Forall2 rsp_sim l l' -> map rsp_status l' = map rsp_status l.
Proof. induction 1 as [|a b l l' H _ IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal. symmetry. apply H. Qed.

(** §15.2: an HTTP/1.1 client sees the interim responses the origin sent,
    code by code; only if the proxy itself asked for a 100 may 100s be
    missing.  An HTTP/1.0 client sees the final answer alone. *)
Theorem relay_interim lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen : RelayVia lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen ->
  (1 <= snd (req_version q) -> filter (passed_on (proxy_asked q1 q2)) (map rsp_status seen) = filter (passed_on (proxy_asked q1 q2)) (map rsp_status ls)) /\
  (snd (req_version q) = 0 -> length seen = 1).
Proof.
  intros [w ws2 ws3 _ _ _ S1 _ _ _ S2 X (_ & W1 & _) K V2 FA K3 V3].
  pose proof (sees_sim _ _ _ _ _ S2 K V2) as F2. pose proof (sees_sim _ _ _ _ _ S1 K3 V3) as F3.
  assert (V : req_version q1 = req_version q) by (symmetry; apply S1). split.
  - intros N. rewrite <- V in N. rewrite (sims_status _ _ F3), (interim_codes _ _ _ _ _ _ _ N FA), (sims_status _ _ F2), map_app, filter_app.
    cbn [map filter]. replace (passed_on _ (rsp_status w)) with false; [apply app_nil_r|]. symmetry. unfold passed_on. apply andb_false_iff. left.
    pose proof (exchange_final _ _ _ _ _ _ _ X) as FI. unfold interim. apply andb_false_iff. left. apply andb_false_iff. right. apply Nat.ltb_ge. lia.
  - intros Z. rewrite V, Z in FA. rewrite <- (Forall2_length F3). exact (interim_none_to_10 _ _ _ _ _ _ FA).
Qed.
(** So nothing is missing behind a proxy that makes no Expect of its own. *)
Corollary relay_interim_all lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen : RelayVia lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen ->
  px_blocks px s_expect = false -> px_gen px s_expect = [] -> 1 <= snd (req_version q) ->
  filter interim (map rsp_status seen) = filter interim (map rsp_status ls).
Proof.
  intros R B G N. pose proof (proj1 (relay_interim _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R) N) as H. destruct R as [w ws2 ws3 _ _ _ _ F _ _ _ _ _ _ _ _ _ _].
  rewrite (never_asked _ _ _ _ F B G) in H. rewrite <- !(filter_ext (passed_on false) interim) by (intros n; apply andb_true_r). exact H.
Qed.
End Relay.

(** ** The proxy can do it *)

(** What it writes itself is legal; for a given proxy both are checked by
    computation. *)
Definition PxFields (px : proxy) : Prop :=
  NameOk px /\ field_ok (s_via, via_value (1, 1) (px_name px)) = true /\
  match px_clock px with Some (_, now) => field_ok (s_Date, imf_render now) = true | None => True end.

Example ex_px_fields : PxFields (ex_px false).
Proof. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|exact I]]. Qed.

Lemma forallb_kept (P : field -> bool) opts fs : forallb P fs = true -> forallb P (kept opts fs) = true.
Proof. intros H. apply forallb_forall. intros f I. apply filter_In in I as [I _]. rewrite forallb_forall in H. exact (H f I). Qed.
Lemma forallb_filter (P : field -> bool) g fs : forallb P fs = true -> forallb P (filter g fs) = true.
Proof. intros H. apply forallb_forall. intros f I. apply filter_In in I as [I _]. rewrite forallb_forall in H. exact (H f I). Qed.

Lemma rframe_same m r r' : rsp_status r = rsp_status r' -> rsp_body r = rsp_body r' ->
  field_values s_content_length (rsp_fields r) = field_values s_content_length (rsp_fields r') -> rframe_ok m r = rframe_ok m r'.
Proof. unfold rframe_ok, cl_fwd_ok, cl_ok. intros -> -> ->. reflexivity. Qed.

(** An answer the origin can send ([Sendable]) the proxy can forward,
    unless it is a 426, whose Upgrade is for one hop, or names a field its
    status requires as a connection option. *)
Theorem relay_resp_some px q1 q3 r w : PxFields px -> req_method q1 = req_method q3 ->
  Writes r w -> one_ok q3 w = true -> 200 <= status r < 600 -> status r <> 426 -> Sendable q3 r ->
  (forall n, In n [s_allow; s_www_auth; s_proxy_auth] -> ~ In n (conn_options (rfields r))) ->
  forallb full_line (values s_via_n r) = true ->
  exists w', relay_resp px (req_method q1) w = Some w' /\ one_ok q1 w' = true.
Proof.
  intros (NK & VO & DO) ME (W1 & W2 & W3 & W4 & _) OK SR N426 SN OPT VB. rewrite ME. set (m := req_method q3) in *.
  pose proof (one_ok_rser _ _ OK) as RO. fold m in RO.
  assert (SL : sender_lists_ok (rsp_fields w) = true) by (exact (one_ok_sender_lists _ _ OK)).
  assert (RF : required_fields (rsp_status w) (rsp_fields w) = true) by (exact (one_ok_required _ _ OK)).
  assert (R205 : negb (rsp_status w =? 205) || is_nil (rsp_body w) = true).
  { unfold one_ok in OK. rewrite !andb_true_iff in OK. apply OK. }
  unfold rser_ok in RO. rewrite !andb_true_iff in RO.
  destruct RO as [[[[[[[[[_ _] R3] R4] R5] R6] R7] R8] _] R10]. apply Nat.leb_le in R3. apply Nat.ltb_lt in R4.
  assert (TE0 : field_values s_transfer_encoding (rsp_fields w) = []) by (rewrite W4 by discriminate; apply (sn_te _ _ SN)).
  assert (TP : te_plain (rsp_fields w) = true) by (unfold te_plain; rewrite TE0; reflexivity).
  assert (FO : forallb field_ok (rfwd_fields (px_name px) m w) = true).
  { unfold rfwd_fields. rewrite !forallb_app, forallb_kept by exact R7. rewrite W1. cbn [forallb]. rewrite VO. cbn [andb].
    destruct (bodiless _ _); [destruct (no_cl _ _); [reflexivity|apply forallb_filter; exact R7]|].
    cbn [forallb]. rewrite cl_field_ok. reflexivity. }
  assert (CF : bodiless m (rsp_status w) = true -> cl_fwd_ok (rsp_fields w) = true).
  { intros B. unfold rframe_ok in R10. rewrite B in R10. rewrite !andb_true_iff in R10. apply R10. }
  assert (RW : rser_ok m (rfwd (px_name px) m w) = true) by (apply rfwd_ser_ok; auto).
  set (w' := match px_clock px with Some (y, now) => rfwd_dated y now (px_name px) m w | None => rfwd (px_name px) m w end).
  assert (X : rsp_version w' = (1, 1) /\ rsp_status w' = rsp_status w /\ rsp_body w' = rsp_body (rfwd (px_name px) m w) /\
              (forall n, n <> s_date -> field_values n (rsp_fields w') = field_values n (rfwd_fields (px_name px) m w)) /\
              rser_ok m w' = true /\
              (no_empty_elems (rfwd_fields (px_name px) m w) = true -> no_empty_elems (rsp_fields w') = true)).
  { subst w'. destruct (px_clock px) as [[y now]|]; [|repeat (split; [auto; fail|]); auto].
    assert (OT : forall n, n <> s_date -> field_values n (add_date y now (rfwd_fields (px_name px) m w)) = field_values n (rfwd_fields (px_name px) m w))
      by (intros n N; apply add_date_other; exact N).
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact OT|]. split.
    - unfold rser_ok in *. cbn [rfwd_dated rfwd rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers] in *.
      rewrite !andb_true_iff in RW. destruct RW as [[[[RW1 RW2] RW3] RW4] RW5].
      rewrite !andb_true_iff. repeat split; try tauto.
      + unfold add_date. destruct (date_field _ _ _); [exact RW2|]. rewrite forallb_app, forallb_filter by exact RW2. cbn [forallb].
        rewrite DO. reflexivity.
      + rewrite OT by discriminate. exact RW3.
      + rewrite <- RW5. apply rframe_same; [reflexivity|reflexivity|]. cbn [rsp_fields]. apply OT. discriminate.
    - intros NE. cbn [rfwd_dated rsp_fields]. unfold add_date. cbn [rfwd rsp_fields].
      destruct (date_field _ _ _) eqn:DF; [exact NE|]. unfold no_empty_elems in *. rewrite forallb_forall in NE |- *. intros n I.
      assert (N : n <> s_date) by (cbn in I; repeat (destruct I as [<-|I]; [discriminate|]); destruct I).
      specialize (OT n N). unfold add_date in OT. rewrite DF in OT. cbn [rfwd rsp_fields] in OT. rewrite OT. exact (NE n I). }
  destruct X as (X1 & X2 & X3 & X4 & X5 & X6).
  assert (NE : no_empty_elems (rfwd_fields (px_name px) m w) = true).
  { unfold sender_lists_ok in SL. apply andb_true_iff in SL as [SL _]. unfold no_empty_elems in *. rewrite forallb_forall in SL |- *.
    intros n I. rewrite rfwd_values. specialize (SL n I).
    assert (NC : bytes_eqb s_content_length n = false) by (cbn in I; repeat (destruct I as [<-|I]; [reflexivity|]); destruct I).
    rewrite NC, app_nil_r. destruct (bytes_eqb s_via_n n) eqn:EV.
    2:{ rewrite app_nil_r. destruct (hop _ _); [reflexivity|exact SL]. }
    apply bytes_eqb_eq in EV. subst n. unfold list_lines_ok. apply orb_true_iff. left. rewrite forallb_app. apply andb_true_iff. split.
    { destruct (hop _ _); [reflexivity|]. rewrite W4 by discriminate. exact VB. }
    cbn [forallb]. rewrite andb_true_r. unfold full_line.
    pose proof (via_elem (rsp_version w) (px_name px) NK) as VE. unfold list_elems in VE. cbn [flat_map] in VE. rewrite app_nil_r in VE.
    apply forallb_forall. intros u J. destruct (trim u) as [|b t] eqn:T; [|reflexivity]. exfalso. revert u J T.
    assert (SP1 : split_list (via_value (rsp_version w) (px_name px)) = [via_value (rsp_version w) (px_name px)]).
    { apply split_no_sep. unfold via_value. apply Forall_app. destruct (digit_byte_ok (fst (rsp_version w))) as [A1 _].
      destruct (digit_byte_ok (snd (rsp_version w))) as [A2 _]. split; [repeat constructor; auto|].
      apply (alpha_ok_sound no_sep token); [reflexivity|]. apply matchb_spec. exact NK. }
    rewrite SP1 in *. cbn [map filter] in VE. intros u [<-|[]] T. rewrite T in VE. discriminate VE. }
  assert (HP : forall n, In n [s_allow; s_www_auth; s_proxy_auth] -> field_values n (rsp_fields w') = field_values n (rsp_fields w)).
  { intros n I. assert (O : ~ In n (conn_options (rsp_fields w))).
    { unfold conn_options. rewrite (W4 s_connection) by discriminate. exact (OPT n I). }
    assert (N : n <> s_date /\ n <> s_via_n /\ n <> s_content_length /\
                ~ In n [s_connection; s_keep_alive_n; s_proxy_connection; s_te_n; s_transfer_encoding; s_upgrade; s_content_length]).
    { cbn [In] in I. repeat (destruct I as [<-|I]; [repeat (split; [discriminate|]); intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J|]). destruct I. }
    destruct N as (N1 & N2 & N3 & N4). rewrite X4 by exact N1.
    rewrite rfwd_values, (eqb_neq s_via_n n (not_eq_sym N2)), (eqb_neq s_content_length n (not_eq_sym N3)).
    replace (hop (conn_options (rsp_fields w)) n) with false; [apply app_nil_r|]. symmetry. apply not_true_iff_false. rewrite hop_spec. tauto. }
  exists w'. split.
  - unfold relay_resp. cbv zeta. fold w'. rewrite TP, X5, R205, W1. reflexivity.
  - unfold one_ok. cbv zeta. rewrite ME. fold m. rewrite X5, X2, W2.
    assert (EU : elems_lower s_upgrade (rsp_fields w') = []) by (unfold elems_lower; rewrite (X4 s_upgrade), rfwd_fields_no_upgrade by discriminate; reflexivity).
    rewrite EU. cbn [is_nil_list].
    replace (is_1xx (status r)) with false by (symmetry; unfold is_1xx; apply andb_false_iff; right; apply Nat.ltb_ge; lia).
    replace (status r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (status r =? 426) with false by (symmetry; apply Nat.eqb_neq; exact N426). cbn [negb orb andb].
    replace (required_fields (status r) (rsp_fields w')) with true.
    2: { rewrite W2 in RF. symmetry. unfold required_fields in *. rewrite (HP s_allow), (HP s_www_auth), (HP s_proxy_auth) by (cbn; tauto). exact RF. }
    replace (sender_lists_ok (rsp_fields w')) with true.
    2: { symmetry. unfold sender_lists_ok in *. apply andb_true_iff in SL as [_ SL]. rewrite (X6 NE). cbn [andb]. unfold cc_delta_ok in *.
         rewrite (X4 sl_cache_control), rfwd_values by discriminate. change (bytes_eqb s_via_n sl_cache_control) with false.
         change (bytes_eqb s_content_length sl_cache_control) with false. rewrite app_nil_r. destruct (hop _ _); [reflexivity|exact SL]. }
    destruct (Nat.eqb_spec (status r) 205) as [E|_]; [|reflexivity]. rewrite X3. unfold rfwd. cbn [rsp_body].
    rewrite W2, E in R205. cbn in R205. destruct (bodiless _ _); [reflexivity|]. rewrite R205. reflexivity.
Qed.

(** One final answer is a whole exchange. *)
Lemma single_ok q w : one_ok q w = true -> 200 <= rsp_status w < 600 -> server_ok q ([] ++ [w]) = true.
Proof.
  intros K F. unfold server_ok. cbn [List.app shape_ok forallb existsb]. rewrite K.
  replace (interim (rsp_status w)) with false.
  2: { symmetry. unfold interim. apply andb_false_iff. left. apply andb_false_iff. right. apply Nat.ltb_ge. lia. }
  replace (rsp_status w =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [negb andb orb]. rewrite !andb_false_r. reflexivity.
Qed.

Lemma reads_exists p q : ser_ok q = true -> exists q', Reads p q q' /\ req_sim q q'.
Proof.
  intros O. destruct (ser_all_profiles p q [] O) as (q' & c' & E & S). exists q'. split; [|exact S].
  intros y. exists c'. rewrite app_nil_r in E. exact (spec_prefix_accept p (ser q) y q' [] c' E).
Qed.

(** The way to the origin. *)
Theorem relay_reaches c px p1 p2 q : ClientReq Should c q -> PxFields px ->
  (forall q1, req_sim q q1 -> exists q2, relay_req px q1 = Some q2) ->
  exists q1 q2 q3, Reads p1 q q1 /\ req_sim q q1 /\ relay_req px q1 = Some q2 /\ Reads p2 q2 q3 /\ req_sim q2 q3 /\ req_method q3 = req_method q.
Proof.
  intros C PF H1. destruct (reads_exists p1 q (client_ok_ser _ (proj1 C))) as (q1 & R1 & S1). destruct (H1 q1 S1) as (q2 & F).
  destruct (reads_exists p2 q2 (relay_req_ser _ _ _ F)) as (q3 & R2 & S2). exists q1, q2, q3. repeat (split; [assumption|]).
  rewrite <- (proj1 S2), (fq_method _ _ _ _ (relay_req_ok _ _ _ (proj1 PF) F)). symmetry. apply S1.
Qed.

(** And back: whichever answer the origin chooses for the request that
    reached it, if its fields are legal and it can cross the proxy
    ([relay_resp_some]), the trip can end with it, all parties obeying
    every SHOULD. *)
Theorem relay_complete {St} (A : app St) (L : local) c px p1 p2 rp1 rp2 s q q1 q2 q3 s' r w :
  ClientReq Should c q -> c_direct c = false -> PxFields px ->
  Reads p1 q q1 -> req_sim q q1 -> relay_req px q1 = Some q2 -> Reads p2 q2 q3 -> req_sim q2 q3 ->
  Exchange A L Should s q3 s' r -> Writes r w -> one_ok q3 w = true -> Sendable q3 r -> status r <> 426 ->
  (forall n, In n [s_allow; s_www_auth; s_proxy_auth] -> ~ In n (conn_options (rfields r))) ->
  forallb full_line (values s_via_n r) = true ->
  exists w3 seen, relay_resp px (req_method q1) w = Some w3 /\ Sees rp2 q [w3] seen /\ RelayVia A L Should c px p1 p2 rp1 rp2 s q q1 q2 q3 [] s' r seen.
Proof.
  intros C D PF R1 S1 F R2 S2 X WW OK SN N4 OP VB.
  pose proof (relay_req_ok _ _ _ (proj1 PF) F) as FQ. pose proof (relay_req_ser _ _ _ F) as O2.
  assert (M31 : req_method q3 = req_method q1) by (rewrite <- (proj1 S2); exact (fq_method _ _ _ _ FQ)).
  pose proof (exchange_framed _ _ _ _ _ _ _ X) as FR. pose proof (exchange_final _ _ _ _ _ _ _ X) as FI.
  pose proof WW as (_ & WS & WB & _).
  destruct (relay_resp_some px q1 q3 r w PF (eq_sym M31) WW OK FI N4 SN OP VB) as (w3 & RR & OK3).
  assert (BL : bodiless (req_method q1) (rsp_status w) = true -> rsp_body w = []).
  { rewrite <- M31, WS, WB. intros B. exact (fr_empty _ _ FR (or_introl B)). }
  pose proof (relay_resp_ok px (req_method q1) w w3 (proj1 PF) BL RR) as FRS.
  assert (ST3 : rsp_status w3 = status r).
  { clear - RR WS. unfold relay_resp in RR. cbv zeta in RR.
    match type of RR with (if ?b then _ else _) = _ => destruct b end; [|discriminate RR].
    destruct (px_clock px) as [[y now]|]; injection RR as <-; exact WS. }
  assert (SO : server_ok q3 ([] ++ [w]) = true) by (apply single_ok; [exact OK|rewrite WS; exact FI]).
  assert (SO3 : server_ok q1 ([] ++ [w3]) = true) by (apply single_ok; [exact OK3|rewrite ST3; exact FI]).
  destruct (server_seen rp2 q q1 _ S1 SO3) as (seen & V3 & _). exists w3, seen. split; [exact RR|]. split; [exact V3|].
  (* the proxy may read exactly what was written *)
  assert (V2' : Sees rp1 q2 ([] ++ [w]) [w]).
  { intros eof y. pose proof (offers_sim _ _ S2) as OS. rewrite (proj1 S2), OS. pose proof (one_ok_rser _ _ OK) as RO.
    apply exchange_ser; [|cbn; rewrite RO; reflexivity|].
    - cbn [shape_ok]. apply negb_true_iff. unfold interim. apply andb_false_iff. left. apply andb_false_iff. right. apply Nat.ltb_ge. rewrite WS. exact (proj1 FI).
    - cbn [forallb]. replace (rsp_status w =? 101) with false; [rewrite orb_true_r; reflexivity|]. symmetry. apply Nat.eqb_neq. rewrite WS. lia. }
  apply R_trip with (w := w) (ws2 := [w]) (ws3 := [w3]); try assumption.
  - apply FA_final; [|exact FRS]. unfold interim. apply andb_false_iff. left. apply andb_false_iff. right. apply Nat.ltb_ge. rewrite WS. exact (proj1 FI).
Qed.
