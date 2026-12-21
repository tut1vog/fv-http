(** * PS-IV-D1 (PS131–PS140): protocol translation guarantees

    Protocol Security branch, phase PS-IV-D1 ([docs/ps-v14.md]).  A
    translation is read as
      source message [m : M_s] --T--> bytes [B_t] --R_t--> target message,
    and a guarantee as
      [Dom m -> Rd (T m ++ y) = Some (m', rest) -> rest = y /\ R m m'],
    with the translator's input domain [Dom], the remaining bytes [y] of
    the target connection and the target reader [Rd] all explicit.
    Nothing in [DowngradeAgree], [H2Trans], [PSCross] or [PSCompose] is
    redefined; the translator is [H2Trans.serialize], the domain is
    [DowngradeAgree.h1_ok], the target reader is [Exec.spec] through
    [PSCross.h1_read].

    - PS132 [TGuar], [TReal]: the guarantee and its realisability.
      PS133 [tguar_conj]: a guarantee for a conjunction of relations is
      exactly the guarantees for each, so the four integrities (boundary,
      content, semantics, identity) can be evaluated one by one;
      [tguar_dom]: restricting the domain keeps a guarantee.
    - PS134 [h2_h1_guar], [h2_h1_real], [h2_h1_content]: HTTP/2 to
      HTTP/1.1 at [BfClFromData], for every back-end profile.
    - PS135 [h3_h1_guar]: HTTP/3 to HTTP/1.1, through
      [PSCross.h3_sub_h2]; the domain is the HTTP/3-acceptable messages.
    - PS136 [target_origin_verbatim], [target_checked_vchar],
      [target_absolute_differs], [sp_path_contract]: target conversion
      is a relation fixed by the translator profile, equality to [:path]
      only for origin form with an unchanged path.
    - PS137 [h1_host_single], [h2_h1_host]: with [:authority] present,
      the translator writes exactly one Host value, the [:authority];
      the back end reads one Host value equal to it up to [sq].
    - PS138 [fwd_src], [fwd_src_sound], [fwd_src_sorted],
      [h2_h1_positional]: back-end request [k] is the translation of the
      [k]-th forwarded stream, whose index in the connection is given by
      a strictly increasing source map.
    - PS139 [trans_hop], [trans_hop_integ], [trans_hop_complete],
      [trans_then]: the translate-then-read hop as a [PSCompose.Integ]
      hop with complete delivery, composed with any downstream hop by
      [PSCompose.integ_comp].
    - PS140: [docs/ps-v14.md] matrix.  [h2_h1_nonempty]: the premises
      hold for a strict-profile message.

    No axioms, no funext. *)

From Stdlib Require Import List Bool Arith Lia Sorting.Sorted.
From FvHttp Require Import Bytes Grammar Spec SpRun Stream H2Msg.
From FvHttp Require Exec Downgrade H2Trans DowngradeAgree PSCross PSCompose IPCompose H3Msg.
Import ListNotations.

(** ** PS132: the guarantee shape *)

Section Shape.
Context {Ms Mt : Type}.

Definition TGuar (Dom : Ms -> Prop) (T : Ms -> bytes) (Rd : bytes -> option (Mt * bytes))
    (R : Ms -> Mt -> Prop) : Prop :=
  forall m y mt rest, Dom m -> Rd (T m ++ y) = Some (mt, rest) -> rest = y /\ R m mt.

(** Realisability: on the domain the target reader does accept, and
    stops at the following bytes.  Without it [TGuar] can hold vacuously. *)
Definition TReal (Dom : Ms -> Prop) (T : Ms -> bytes) (Rd : bytes -> option (Mt * bytes)) : Prop :=
  forall m y, Dom m -> exists mt, Rd (T m ++ y) = Some (mt, y).

(** ** PS133: integrities one by one *)

Theorem tguar_conj Dom T Rd (R1 R2 : Ms -> Mt -> Prop) :
  TGuar Dom T Rd (fun m mt => R1 m mt /\ R2 m mt) <-> TGuar Dom T Rd R1 /\ TGuar Dom T Rd R2.
Proof.
  split.
  - intros G. split; intros m y mt rest D E; destruct (G m y mt rest D E) as (Er & A & B); auto.
  - intros [G1 G2] m y mt rest D E.
    destruct (G1 m y mt rest D E) as (Er & A). destruct (G2 m y mt rest D E) as (_ & B). auto.
Qed.

Theorem tguar_dom (Dom Dom' : Ms -> Prop) T Rd R :
  (forall m, Dom' m -> Dom m) -> TGuar Dom T Rd R -> TGuar Dom' T Rd R.
Proof. intros S G m y mt rest D. apply G, S, D. Qed.

End Shape.

(** ** PS134: HTTP/2 to HTTP/1.1 *)

(** The target reader: [PSCross.h1_read] without the close flag. *)
Definition rd_h1 (b : Profile) (x : bytes) : option (request * bytes) :=
  match PSCross.h1_read b x with Some (r, rest, _) => Some (r, rest) | None => None end.

Definition DomH2 (t : H2Trans.tprofile) (q : h2req) : Prop := DowngradeAgree.h1_ok t q = true.

Definition RelH2 (t : H2Trans.tprofile) (q : h2req) (r : request) : Prop :=
  req_sim (DowngradeAgree.h1_req t q) r.

Lemma rd_h1_spec b t q y :
  H2Trans.tp_body t = Downgrade.BfClFromData -> DomH2 t q ->
  exists r, rd_h1 b (H2Trans.serialize t q ++ y) = Some (r, y) /\ RelH2 t q r.
Proof.
  intros Hb Hd. destruct (DowngradeAgree.from_data_reads_one b t q y Hb Hd) as (r & E & S).
  exists r. unfold rd_h1, PSCross.h1_read. rewrite E. auto.
Qed.

(** Boundary and content together, for every back-end profile [b] and
    every following bytes [y]. *)
Theorem h2_h1_guar b t :
  H2Trans.tp_body t = Downgrade.BfClFromData ->
  TGuar (DomH2 t) (H2Trans.serialize t) (rd_h1 b) (RelH2 t).
Proof.
  intros Hb q y r rest D E. destruct (rd_h1_spec b t q y Hb D) as (r' & E' & S).
  rewrite E in E'. injection E' as -> ->. auto.
Qed.

Theorem h2_h1_real b t :
  H2Trans.tp_body t = Downgrade.BfClFromData -> TReal (DomH2 t) (H2Trans.serialize t) (rd_h1 b).
Proof. intros Hb q y D. destruct (rd_h1_spec b t q y Hb D) as (r & E & _). eauto. Qed.

(** What [RelH2] equates: method and content with the source; the
    target is the translator's conversion; version 1.1; no trailer
    section (trailers are discarded or merged into the header section
    by the translator profile); the fields only up to [fs_sim]. *)
Theorem h2_h1_content b t q y r rest :
  H2Trans.tp_body t = Downgrade.BfClFromData -> DomH2 t q ->
  rd_h1 b (H2Trans.serialize t q ++ y) = Some (r, rest) ->
  rest = y /\ req_method r = q_method q /\ req_body r = q_body q /\
  req_target r = H2Trans.target t q /\ req_version r = (1, 1) /\ req_trailers r = [] /\
  fs_sim (DowngradeAgree.h1_fields t q) (req_fields r).
Proof.
  intros Hb D E. destruct (h2_h1_guar b t Hb q y r rest D E) as (-> & Em & Et & Ev & Ef & Ebd & Etr).
  cbn in Em, Et, Ev, Ef, Ebd, Etr. inversion Etr. auto 10.
Qed.

(** ** PS135: HTTP/3 to HTTP/1.1 *)

Definition RealH3 (q : h2req) : Prop := exists p i, PSCross.h3_read p i = Some q.

(** The HTTP/3 domain lies inside the HTTP/2 one ([PSCross.h3_sub_h2]);
    the translator and the target reader are the same. *)
Theorem h3_h1_guar b t :
  H2Trans.tp_body t = Downgrade.BfClFromData ->
  TGuar (fun q => RealH3 q /\ DomH2 t q) (H2Trans.serialize t) (rd_h1 b) (fun q r =>
    PSCross.RealH2 q /\ RelH2 t q r).
Proof.
  intros Hb q y r rest (Hr & D) E. destruct (h2_h1_guar b t Hb q y r rest D E) as (-> & S).
  split; [reflexivity|]. split; [|exact S].
  destruct Hr as (p & i & Hi). exists p, i. exact (PSCross.h3_sub_h2 p i q Hi).
Qed.

(** ** PS136: target conversion *)

Theorem target_origin_verbatim t q :
  H2Trans.tp_target t = Downgrade.TfOrigin -> H2Trans.tp_path t = Downgrade.RVerbatim ->
  H2Trans.target t q = q_path q.
Proof. intros Ht Hp. unfold H2Trans.target, H2Trans.reencode. rewrite Ht, Hp. reflexivity. Qed.

Definition vchar_nosp (b : byte) : bool := in_range 33 126 b && negb (byte_eqb b SP).

(** Re-encoding changes nothing on a path of visible characters without
    space: in origin form the checked translator also keeps [:path]. *)
Theorem target_checked_vchar t q :
  H2Trans.tp_target t = Downgrade.TfOrigin -> forallb vchar_nosp (q_path q) = true ->
  H2Trans.target t q = q_path q.
Proof.
  intros Ht Hv. unfold H2Trans.target. rewrite Ht. unfold H2Trans.reencode.
  destruct (H2Trans.tp_path t); [reflexivity|].
  induction (q_path q) as [|c p IH]; [reflexivity|].
  cbn in Hv |- *. apply andb_prop in Hv as [Hc Hp]. unfold vchar_nosp in Hc. rewrite Hc.
  cbn. f_equal. exact (IH Hp).
Qed.

Definition t_abs : H2Trans.tprofile :=
  H2Trans.mkTProfile Downgrade.TfAbsolute Downgrade.RVerbatim Downgrade.TrDiscard
    Downgrade.BfClFromData Downgrade.CfNone Downgrade.TeDrop.

Definition t_chk : H2Trans.tprofile :=
  H2Trans.mkTProfile Downgrade.TfOrigin Downgrade.RChecked Downgrade.TrDiscard
    Downgrade.BfClFromData Downgrade.CfNone Downgrade.TeDrop.

(** In absolute form the target is a conversion, not [:path]: a message
    of the strict profile, in the domain, read by every back end. *)
Theorem target_absolute_differs :
  exists q, accept p_strict fl_get [] [] = Some q /\ DomH2 t_abs q /\
    H2Trans.target t_abs q <> q_path q.
Proof.
  destruct (accept p_strict fl_get [] []) as [q|] eqn:E; [|vm_compute in E; discriminate].
  exists q. split; [reflexivity|]. vm_compute in E. injection E as <-.
  split; [vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.

(** The path re-encoding is part of the translator's contract: the
    loose profile accepts a [:path] with a space; the verbatim translator
    is outside its domain on it (it refuses the message), the checked
    translator is inside and rewrites the target. *)
Theorem sp_path_contract :
  exists q, accept p_loose fl_sp_path [] [] = Some q /\
    ~ DomH2 H2Trans.t_base q /\ DomH2 t_chk q /\ H2Trans.target t_chk q <> q_path q.
Proof.
  destruct (accept p_loose fl_sp_path [] []) as [q|] eqn:E; [|vm_compute in E; discriminate].
  exists q. split; [reflexivity|]. vm_compute in E. injection E as <-.
  split; [unfold DomH2; vm_compute; discriminate|].
  split; [vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.

(** ** PS137: the Host field *)

(** Translator side: with [:authority] present, the HTTP/1.1 rendering
    in the domain has exactly one Host value (names compared after
    lower-casing), the [:authority]. *)
Theorem h1_host_single t q a :
  DomH2 t q -> q_authority q = Some a ->
  field_values s_host (req_fields (DowngradeAgree.h1_req t q)) = [a].
Proof.
  intros D Ha. unfold DomH2, DowngradeAgree.h1_ok, H1Ser.ser_ok in D.
  repeat (apply andb_prop in D as [D ?]).
  match goal with H : host_ok 1 _ = true |- _ => rename H into Hh end.
  unfold host_ok in Hh. apply andb_prop in Hh as [Hh _]. apply andb_prop in Hh as [Hk _].
  apply Nat.leb_le in Hk.
  cbn [req_fields DowngradeAgree.h1_req] in Hk |- *.
  unfold DowngradeAgree.h1_fields, DowngradeAgree.host_fields_of in Hk |- *. rewrite Ha in Hk |- *.
  unfold field_values in Hk |- *. cbn [app filter] in Hk |- *.
  assert (Hl : bytes_eqb (Bytes.lower (fst (H2Trans.s_host, a))) s_host = true) by (vm_compute; reflexivity).
  rewrite Hl in Hk |- *. cbn [map snd length] in Hk |- *.
  match goal with |- _ :: ?l = _ => destruct l end; [reflexivity|]. cbn in Hk. lia.
Qed.

Lemma fs_sim_values n fs fs' :
  fs_sim fs fs' -> Forall2 (fun v v' => sq v = sq v') (field_values n fs) (field_values n fs').
Proof.
  induction 1 as [|f f' fs fs' (En & Ev) _ IH]; [constructor|].
  unfold field_values in *. cbn. rewrite En.
  destruct (bytes_eqb (Bytes.lower (fst f')) n); cbn; [constructor|]; auto.
Qed.

(** Target side: the back end reads exactly one Host value, equal to
    [:authority] up to [sq] (the normalisation [req_sim] uses). *)
Theorem h2_h1_host b t q y r rest a :
  H2Trans.tp_body t = Downgrade.BfClFromData -> DomH2 t q -> q_authority q = Some a ->
  rd_h1 b (H2Trans.serialize t q ++ y) = Some (r, rest) ->
  exists v, field_values s_host (req_fields r) = [v] /\ sq v = sq a.
Proof.
  intros Hb D Ha E. destruct (h2_h1_guar b t Hb q y r rest D E) as (_ & _ & _ & _ & Ef & _).
  pose proof (fs_sim_values s_host _ _ Ef) as F. rewrite (h1_host_single t q a D Ha) in F.
  inversion F as [|a' v ? l' Hv Hn]; subst. inversion Hn; subst. eauto.
Qed.

(** ** PS138: identity correspondence on a connection *)

(** The connection index of each forwarded stream. *)
Fixpoint fwd_src (acc : DowngradeAgree.acceptor) (t : H2Trans.tprofile) (w : DowngradeAgree.fconn) (i : nat)
  : list nat :=
  match w with
  | [] => []
  | (fs, d, tr) :: w' =>
      match acc fs d tr with
      | Some q => if DowngradeAgree.fwd_ok t q then i :: fwd_src acc t w' (S i) else fwd_src acc t w' (S i)
      | None => fwd_src acc t w' (S i)
      end
  end.

(** Source soundness: the [k]-th forwarded stream is stream [j] of the
    connection, accepted as that message, and the source map has the
    length of the forwarded list. *)
Theorem fwd_src_sound acc t w :
  length (fwd_src acc t w 0) = length (DowngradeAgree.forwarded acc t w) /\
  forall k j q, nth_error (fwd_src acc t w 0) k = Some j ->
    nth_error (DowngradeAgree.forwarded acc t w) k = Some q ->
    exists fs d tr, nth_error w j = Some (fs, d, tr) /\ acc fs d tr = Some q.
Proof.
  enough (G : forall i, length (fwd_src acc t w i) = length (DowngradeAgree.forwarded acc t w) /\
    forall k j q, nth_error (fwd_src acc t w i) k = Some j ->
      nth_error (DowngradeAgree.forwarded acc t w) k = Some q ->
      i <= j /\ exists fs d tr, nth_error w (j - i) = Some (fs, d, tr) /\ acc fs d tr = Some q).
  { destruct (G 0) as (L & Hs). split; [exact L|]. intros k j q A B.
    destruct (Hs k j q A B) as (_ & X). rewrite Nat.sub_0_r in X. exact X. }
  induction w as [|((fs, d), tr) w IH]; intros i; [split; [reflexivity|intros [|k]; discriminate]|].
  cbn [fwd_src DowngradeAgree.forwarded].
  destruct (acc fs d tr) as [q0|] eqn:Ea; [destruct (DowngradeAgree.fwd_ok t q0)|].
  - destruct (IH (S i)) as (L & Hs). split; [cbn; f_equal; exact L|].
    intros [|k] j q A B.
    + cbn in A, B. injection A as <-. injection B as <-. split; [lia|].
      rewrite Nat.sub_diag. exists fs, d, tr. split; [reflexivity|exact Ea].
    + cbn in A, B. destruct (Hs k j q A B) as (Le & X). split; [lia|].
      replace (j - i) with (S (j - S i)) by lia. exact X.
  - destruct (IH (S i)) as (L & Hs). split; [exact L|]. intros k j q A B.
    destruct (Hs k j q A B) as (Le & X). split; [lia|]. replace (j - i) with (S (j - S i)) by lia. exact X.
  - destruct (IH (S i)) as (L & Hs). split; [exact L|]. intros k j q A B.
    destruct (Hs k j q A B) as (Le & X). split; [lia|]. replace (j - i) with (S (j - S i)) by lia. exact X.
Qed.

Lemma fwd_src_ge acc t w : forall i, Forall (fun j => i <= j) (fwd_src acc t w i).
Proof.
  induction w as [|((fs, d), tr) w IH]; intros i; [constructor|]. cbn.
  pose proof (IH (S i)) as H. assert (H' : Forall (fun j => i <= j) (fwd_src acc t w (S i))).
  { eapply Forall_impl; [|exact H]. cbn. lia. }
  destruct (acc fs d tr); [destruct (DowngradeAgree.fwd_ok t h)|]; auto.
Qed.

(** Injectivity: the source map is strictly increasing, so no stream is
    the source of two back-end requests, and the order is kept. *)
Theorem fwd_src_sorted acc t w : forall i, StronglySorted lt (fwd_src acc t w i).
Proof.
  induction w as [|((fs, d), tr) w IH]; intros i; [constructor|]. cbn.
  destruct (acc fs d tr); [destruct (DowngradeAgree.fwd_ok t h)|]; auto.
  constructor; [apply IH|]. eapply Forall_impl; [|exact (fwd_src_ge acc t w (S i))]. cbn. lia.
Qed.

(** Back-end request [k] is the translation of forwarded stream [k]
    (up to [req_sim]), and there are as many as forwarded streams.  The
    HTTP/1.1 connection carries no stream id: identity there is the
    position, and [fwd_src] maps it back to the connection. *)
Theorem h2_h1_positional (acc : mprofile -> DowngradeAgree.acceptor) (mp : Downgrade.XProfile -> mprofile) d w :
  Downgrade.d_front d (Downgrade.XT Downgrade.TBodyFraming) = @Downgrade.Rfc (Downgrade.XT Downgrade.TBodyFraming) Downgrade.BfClFromData ->
  let t := DowngradeAgree.tprof (Downgrade.d_front d) in
  let fw := DowngradeAgree.forwarded (acc (mp (Downgrade.d_front d))) t w in
  let rs := fst (stream (Downgrade.d_back d) (flat_map (H2Trans.serialize t) fw)) in
  length rs = length fw /\
  forall k r, nth_error rs k = Some r -> exists q, nth_error fw k = Some q /\ RelH2 t q r.
Proof.
  intros Hb t fw rs.
  assert (Hs : flat_map (H2Trans.serialize t) fw = flat_map DowngradeAgree.ser_sp (map (DowngradeAgree.h1_req t) fw)).
  { assert (Ht : H2Trans.tp_body t = Downgrade.BfClFromData) by exact (DowngradeAgree.tprof_body _ Hb).
    clear rs. induction fw as [|q fw IH]; [reflexivity|]. cbn. rewrite IH.
    rewrite (DowngradeAgree.serialize_from_data t q Ht). reflexivity. }
  pose proof (DowngradeAgree.trans_agree_of acc mp d Hb w _ eq_refl) as F.
  rewrite DowngradeAgree.serialize_all_flat in F. fold t fw in F. rewrite <- Hs in F. fold rs in F.
  split.
  - rewrite <- (length_map (DowngradeAgree.h1_req t) fw). symmetry. exact (Forall2_length F).
  - clearbody rs. clear Hs. revert rs F. induction fw as [|q fw IH]; intros rs F k r E.
    + inversion F; subst. destruct k; discriminate.
    + inversion F as [|? r0 ? rs' S F']; subst. destruct k as [|k].
      * cbn in E. injection E as <-. exists q. auto.
      * cbn in E. destruct (IH rs' F' k r E) as (q' & A & B). exists q'. auto.
Qed.

(** ** PS139: the translate-then-read hop *)

Definition trans_hop (b : Profile) (t : H2Trans.tprofile) : PSCompose.hop h2req request :=
  fun qs => fst (stream b (flat_map (H2Trans.serialize t) qs)).

Definition FwdW (t : H2Trans.tprofile) (q : h2req) : Prop := DowngradeAgree.fwd_ok t q = true.

Lemma trans_hop_forall2 b t qs :
  H2Trans.tp_body t = Downgrade.BfClFromData -> Forall (FwdW t) qs ->
  Forall2 (fun r q => RelH2 t q r) (trans_hop b t qs) qs.
Proof.
  intros Hb H. unfold trans_hop.
  assert (Hs : flat_map (H2Trans.serialize t) qs = flat_map DowngradeAgree.ser_sp (map (DowngradeAgree.h1_req t) qs)).
  { clear H. induction qs as [|q qs IH]; [reflexivity|]. cbn. rewrite IH.
    rewrite (DowngradeAgree.serialize_from_data t q Hb). reflexivity. }
  rewrite Hs. assert (F : Forall2 req_sim (map (DowngradeAgree.h1_req t) qs)
    (fst (stream b (flat_map DowngradeAgree.ser_sp (map (DowngradeAgree.h1_req t) qs))))).
  { apply DowngradeAgree.stream_clean. apply Forall_map. eapply Forall_impl; [|exact H]. intros q Hq. exact Hq. }
  revert F. generalize (fst (stream b (flat_map DowngradeAgree.ser_sp (map (DowngradeAgree.h1_req t) qs)))).
  clear Hs H. induction qs as [|q qs IH]; intros l F; inversion F; subst; constructor; auto.
Qed.

(** [PSCompose.Integ] on the forwarded class, with the whole list
    delivered ([PrefixR] at full length). *)
Theorem trans_hop_integ b t :
  H2Trans.tp_body t = Downgrade.BfClFromData ->
  PSCompose.Integ (FwdW t) (fun r q => RelH2 t q r) (trans_hop b t).
Proof.
  intros Hb qs H. exists (length qs). split; [lia|]. rewrite firstn_all.
  exact (trans_hop_forall2 b t qs Hb H).
Qed.

Theorem trans_hop_complete b t qs :
  H2Trans.tp_body t = Downgrade.BfClFromData -> Forall (FwdW t) qs ->
  length (trans_hop b t qs) = length qs.
Proof. intros Hb H. exact (Forall2_length (trans_hop_forall2 b t qs Hb H)). Qed.

(** Composition with a downstream hop on HTTP/1.1 requests: the
    downstream write class [W2] must contain every back-end reading of
    a forwarded message (the [PSCompose.Outputs] premise of
    [integ_comp]). *)
Theorem trans_then {O} b t (W2 : request -> Prop) (R2 : O -> request -> Prop) (h2 : PSCompose.hop request O) :
  H2Trans.tp_body t = Downgrade.BfClFromData ->
  (forall q r, FwdW t q -> RelH2 t q r -> W2 r) ->
  PSCompose.Integ W2 R2 h2 ->
  PSCompose.Integ (FwdW t) (IPCompose.comp R2 (fun r q => RelH2 t q r)) (fun qs => h2 (trans_hop b t qs)).
Proof.
  intros Hb Hw I2. apply (PSCompose.integ_comp (FwdW t) W2); [exact (trans_hop_integ b t Hb)| |exact I2].
  intros qs H. pose proof (trans_hop_forall2 b t qs Hb H) as F. clear I2.
  induction F as [|r q rs qs' S _ IH]; constructor; inversion H; subst; eauto.
Qed.

(** ** PS140: non-empty *)

Theorem h2_h1_nonempty b :
  exists q r, accept p_strict fl_get [] [] = Some q /\ FwdW H2Trans.t_base q /\
    rd_h1 b (H2Trans.serialize H2Trans.t_base q) = Some (r, []) /\ RelH2 H2Trans.t_base q r /\
    H2Trans.target H2Trans.t_base q = q_path q.
Proof.
  destruct (accept p_strict fl_get [] []) as [q|] eqn:E; [|vm_compute in E; discriminate].
  vm_compute in E. injection E as <-.
  assert (D : FwdW H2Trans.t_base (mkH2Req [x47; x45; x54] [x68; x74; x74; x70] (Some [x61]) [x2f] [] [] []))
    by (vm_compute; reflexivity).
  destruct (rd_h1_spec b H2Trans.t_base _ [] eq_refl (proj1 (andb_prop _ _ D))) as (r & Er & S).
  rewrite app_nil_r in Er. exists (mkH2Req [x47; x45; x54] [x68; x74; x74; x70] (Some [x61]) [x2f] [] [] []), r. split; [reflexivity|]. split; [exact D|]. split; [exact Er|].
  split; [exact S|]. reflexivity.
Qed.
