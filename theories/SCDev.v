(** * SC25, SC26 (file SCDev): the reverse direction on compliant MDEV, and
      what SD 1.0 lacks to give SD_pair

    - SC25 ([sp_sd10sys], [mdev_reverse_fails]): SC-II had SD 1.0 of the
      system [w_sp] / [cl0_all] only on connections of one to three
      writes and four reads.  It holds on every connection and for every
      number of reads: after the first take the strict parser is left
      with a space, followed by nothing (it waits) or by a request (it
      rejects, whatever follows: [Prefix.spec_prefix_reject]).  With
      [SCSub.sp_not_pair]: on MDEV with writes in [qw_ok_ctl], SD 1.0
      does not give SD_pair.  The implication of [SCSub.mdev_pair_sd10]
      is strict there.
    - SC26 ([sd10_content]): SD 1.0 gives SD_pair under two conditions on
      a take that starts at a write: it does not end before the write
      does ([Covers]), and, if it ends exactly there, it reports the
      write's view ([EndView]).  Neither can be dropped
      ([covers_needed], [endview_needed]).
    - [mdev_pair_iff]: on compliant MDEV, [EndView] always holds and
      SD_pair is equivalent to SD 1.0 plus [Covers], to [Covers] alone,
      and to "the reader's ends are the first ends of the writes"
      ([EndsPrefix]): what SD_pair adds to SD 1.0 there is that the last
      take is complete.

    No new axioms. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Sound Complete Prefix Main ReqFwd ReqFwdDev
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDCore HSDomain SCHS SCPair SCCount SCSub SCChar.
From FvHttp Require CompStream Refine TSCand TSL2B BodyDev.
Import ListNotations.

(** ** SC25: the system-level statement *)

Lemma sp_first y : be_sp (qw_bytes w_sp ++ y) = Some (qw_m w_sp, qw_t w_sp, [], x20 :: y).
Proof.
  unfold be_sp, BodyDev.be_xspec.
  destruct (spec strict (qw_bytes w_sp)) as [r rest c| |] eqn:E; [|vm_compute in E; discriminate E|vm_compute in E; discriminate E].
  rewrite (spec_prefix_accept _ _ y _ _ _ E). vm_compute in E. injection E as <- <- <-. reflexivity.
Qed.

Lemma sp_stuck ws : Forall (fun w => w = w_sp) ws -> be_sp (x20 :: qstream ws) = None.
Proof.
  intros H. unfold be_sp, BodyDev.be_xspec. destruct H as [|w ws -> _]; [vm_compute; reflexivity|].
  rewrite qstream_cons. change (x20 :: qw_bytes w_sp ++ qstream ws) with ((x20 :: qw_bytes w_sp) ++ qstream ws).
  destruct (spec strict (x20 :: qw_bytes w_sp)) as [r rest c|s|] eqn:E;
    [vm_compute in E; discriminate E| |vm_compute in E; discriminate E].
  rewrite (spec_prefix_reject _ _ (qstream ws) _ E). reflexivity.
Qed.

Theorem sp_sd10sys : SD10sys (fun w => w = w_sp) be_sp.
Proof.
  intros fuel ws Hws. apply sd10_iff_pos, sd10_aligned. unfold pi_ends.
  destruct fuel as [|f]; [split; [cbn; lia|split; intros j Lj; cbn in Lj; lia]|].
  destruct Hws as [|w ws -> Hws].
  - replace (rends be_sp (S f) 0 (qstream [])) with (@nil nat) by reflexivity.
    split; [cbn; lia|split; intros j Lj; cbn in Lj; lia].
  - rewrite qstream_cons. cbn [rends]. rewrite sp_first.
    replace (rends be_sp f _ (x20 :: qstream ws)) with (@nil nat)
      by (destruct f; [reflexivity|cbn [rends]; rewrite (sp_stuck ws Hws); reflexivity]).
    cbn [cums length]. rewrite length_app. split; [cbn; lia|]. split.
    + intros j Lj. cbn in Lj. lia.
    + intros [|j] Lj; [|cbn in Lj; lia]. cbn [nth length]. lia.
Qed.

(** SC25: on MDEV with compliant writes the implication does not
    reverse. *)
Theorem mdev_reverse_fails : exists (F : qwrite -> Prop) d q, (forall w, F w -> qw_ok_ctl w) /\
  SD10sys F (BodyDev.be_xspec d q) /\ ~ TSCand.SD TSCand.MDEV (TSCand.sys TSCand.MDEV (F, d, q)).
Proof.
  exists (fun w => w = w_sp), BodyDev.cl0_all, strict. split; [intros w ->; exact w_sp_ok|].
  split; [exact sp_sd10sys|exact sp_not_pair].
Qed.

(** ** SC26: SD 1.0 and what else *)

(** A take that starts at a write of a connection of [F]. *)
Definition TakeAt (F : qwrite -> Prop) (be : backend) (w : qwrite) (ws : list qwrite) m t b r : Prop :=
  F w /\ Forall F ws /\ be (qw_bytes w ++ qstream ws) = Some (m, t, b, r).

(** It does not end before the write ends. *)
Definition Covers (F : qwrite -> Prop) (be : backend) : Prop :=
  forall w ws m t b r, TakeAt F be w ws m t b r -> length r <= length (qstream ws).

(** If it ends exactly there, it reports the write's view. *)
Definition EndView (F : qwrite -> Prop) (be : backend) : Prop :=
  forall w ws m t b r, TakeAt F be w ws m t b r -> r = qstream ws -> (m, t, b) = qw_view w.

Definition EndsPrefix (F : qwrite -> Prop) (be : backend) : Prop :=
  forall fuel ws, Forall F ws -> exists k, k <= length ws /\ pi_ends ws be fuel = firstn k (cums 0 ws).

Lemma suf_same x y z : Suf x z -> Suf x y -> length z = length y -> z = y.
Proof.
  intros (u & ->) (v & E) L.
  assert (K : length u = length v) by (apply (f_equal (@length _)) in E; rewrite !length_app in E; lia).
  apply (f_equal (skipn (length u))) in E. rewrite skipn_app, skipn_all, Nat.sub_diag in E.
  rewrite K, skipn_app, skipn_all, Nat.sub_diag in E. exact E.
Qed.

(** SD 1.0 on one read bounds the first take from above. *)
Lemma sd10_first F be w ws m t b r : SD10sys F be -> TakeAt F be w ws m t b r ->
  length (qw_bytes w ++ qstream ws) - length r <= length (qw_bytes w).
Proof.
  intros S (Hw & Hws & E). pose proof (S 1 (w :: ws) (Forall_cons _ Hw Hws)) as A.
  apply sd10_iff_pos, sd10_aligned in A. destruct A as (_ & _ & Le).
  unfold pi_ends in Le. rewrite qstream_cons in Le. cbn [rends] in Le. rewrite E in Le.
  specialize (Le 0 ltac:(cbn; lia)). cbn [nth cums] in Le. lia.
Qed.

Lemma covers_exact F be w ws m t b r : BeSuf be -> SD10sys F be -> Covers F be ->
  TakeAt F be w ws m t b r -> r = qstream ws.
Proof.
  intros B S C T. pose proof (sd10_first _ _ _ _ _ _ _ _ S T) as L1. pose proof (C _ _ _ _ _ _ T) as L2.
  destruct T as (_ & _ & E). rewrite length_app in L1.
  apply (suf_same (qw_bytes w ++ qstream ws)); [exact (B _ _ _ _ _ E)|exists (qw_bytes w); reflexivity|].
  pose proof (qw_bytes_nonempty w). lia.
Qed.

(** SC-O9: the conditions under which SD 1.0 gives SD_pair. *)
Theorem sd10_content F be : BeSuf be -> SD10sys F be -> Covers F be -> EndView F be -> TSCand.SD_pair (F, be).
Proof.
  intros B S C V fuel. unfold Refine.obs_prefix, Refine.observed, Refine.forwarded. cbn [fst snd].
  induction fuel as [|f IH]; intros ws Hws; [exists 0; split; [lia|reflexivity]|].
  cbn [be_stream]. destruct (be (qstream ws)) as [[[[m t] b] r]|] eqn:E; [|exists 0; split; [lia|reflexivity]].
  destruct Hws as [|w ws Hw Hws].
  - exfalso. pose proof (proj1 (noexcess_iff F be) (sd10_noexcess F be S) 1 [] (Forall_nil _)) as L.
    cbn [be_stream] in L. rewrite E in L. cbn in L. lia.
  - rewrite qstream_cons in E. assert (T : TakeAt F be w ws m t b r) by (split; [exact Hw|split; [exact Hws|exact E]]).
    pose proof (covers_exact F be w ws m t b r B S C T) as R. pose proof (V _ _ _ _ _ _ T R) as Ev.
    subst r. destruct (IH ws Hws) as (k & Lk & Ek). exists (Datatypes.S k).
    split; [cbn; lia|]. cbn [map firstn]. rewrite Ev, Ek. reflexivity.
Qed.

(** ** Each condition is needed *)

Lemma relabel_suf : BeSuf be_relabel.
Proof.
  intros x m t b r E. unfold be_relabel in E.
  destruct (be_spec strict x) as [[[[m0 t0] b0] r0]|] eqn:Eb; [|discriminate E].
  injection E as _ _ _ <-. exact (be_spec_suf _ _ _ _ _ _ Eb).
Qed.

Theorem endview_needed : exists F be, BeSuf be /\ SD10sys F be /\ Covers F be /\ ~ TSCand.SD_pair (F, be).
Proof.
  exists (fun w => w = w_get), be_relabel. destruct noexcess_not_srcview as (_ & S & V).
  split; [exact relabel_suf|]. split; [exact S|]. split.
  - intros w ws m t b r (-> & _ & E). unfold be_relabel in E.
    destruct (faithful_ctl_spec strict) as [_ Hf]. specialize (Hf w_get (qstream ws) w_get_ctl).
    destruct (be_spec strict (qw_bytes w_get ++ qstream ws)) as [[[[m0 t0] b0] r0]|]; [|discriminate E].
    injection E as _ _ _ <-. destruct Hf as (_ & _ & _ & ->). lia.
  - intros P. apply V. intros fuel ws Hws. apply pairx_srcview, P, Hws.
Qed.

(** ** Deviating back ends *)

Lemma xspec_suf d q : BeSuf (BodyDev.be_xspec d q).
Proof.
  intros x m t b r E. destruct (BodyDev.be_xspec_sound _ _ _ _ _ _ _ E) as (rq & c & X & _).
  inversion X as [x0 m0 t0 maj minor fs x1 body tr x' forced close Hh Hmaj Ht Hho Hco Hb Hcl]; subst.
  unfold BodyDev.XReqBody in Hb. destruct (BodyDev.skips d m0 t0 fs) eqn:Es.
  - destruct Hb as (_ & _ & -> & _). exact (head_suf _ _ _ _ _ Hh).
  - eapply req_suf. econstructor; eauto.
Qed.

(** On compliant writes a deviating back end either stops at the end of
    the write with the right view, or leaves the whole content. *)
Lemma xspec_take d q w y m t b r : qw_ok_ctl w -> BodyDev.be_xspec d q (qw_bytes w ++ y) = Some (m, t, b, r) ->
  ((m, t, b) = qw_view w /\ r = y) \/ (b = [] /\ qw_body w <> [] /\ r = qw_body w ++ y).
Proof.
  intros Hw E. destruct (faithful_ctl_spec q) as [_ Hf]. specialize (Hf w y Hw).
  unfold be_spec in Hf. unfold BodyDev.be_xspec in E.
  destruct (spec q (qw_bytes w ++ y)) as [rq rest c| |]; try discriminate E.
  destruct Hf as (Hm & Ht & Hb & ->). unfold qw_view.
  destruct (BodyDev.skips _ _ _ _); injection E as <- <- <- <-.
  - rewrite Hm, Ht, Hb. destruct (qw_body w) as [|x l]; [left; auto|right].
    split; [reflexivity|]. split; [discriminate|reflexivity].
  - left. rewrite Hm, Ht, Hb. auto.
Qed.

Lemma xspec_endview (F : qwrite -> Prop) d q : (forall w, F w -> qw_ok_ctl w) -> EndView F (BodyDev.be_xspec d q).
Proof.
  intros HF w ws m t b r (Hw & _ & E) R. destruct (xspec_take _ _ _ _ _ _ _ _ (HF w Hw) E) as [[V _]|(_ & N & R')]; [exact V|].
  exfalso. apply N. rewrite R in R'. apply (f_equal (@length _)) in R'. rewrite length_app in R'.
  apply length_zero_iff_nil. lia.
Qed.

(** SC25/SC26 together: on compliant MDEV, what SD_pair says. *)
Theorem mdev_pair_iff (F : qwrite -> Prop) d q : (forall w, F w -> qw_ok_ctl w) ->
  let be := BodyDev.be_xspec d q in
  (TSCand.SD_pair (F, be) <-> SD10sys F be /\ Covers F be) /\
  (TSCand.SD_pair (F, be) <-> Covers F be) /\
  (TSCand.SD_pair (F, be) <-> EndsPrefix F be).
Proof.
  intros HF be.
  assert (T : ViewTight F be) by (intros w y m t b r Hw; exact (xspec_tight d q w y m t b r (HF w Hw))).
  assert (PC : TSCand.SD_pair (F, be) -> Covers F be).
  { intros P w ws m t b r (Hw & Hws & E). destruct (P 1 (w :: ws) (Forall_cons _ Hw Hws)) as (k & _ & Ek).
    unfold Refine.observed, Refine.forwarded in Ek. rewrite qstream_cons in Ek. cbn [be_stream snd] in Ek.
    rewrite E in Ek. destruct k as [|k]; [discriminate Ek|]. cbn [map firstn] in Ek.
    pose proof (f_equal (@hd _ (m, t, b)) Ek) as Ev. cbn [hd] in Ev.
    rewrite (T w (qstream ws) m t b r Hw E Ev). lia. }
  assert (CP : Covers F be -> TSCand.SD_pair (F, be)).
  { intros C fuel. unfold Refine.obs_prefix, Refine.observed, Refine.forwarded. cbn [fst snd].
    induction fuel as [|f IH]; intros ws Hws; [exists 0; split; [lia|reflexivity]|].
    cbn [be_stream]. destruct (be (qstream ws)) as [[[[m t] b] r]|] eqn:E; [|exists 0; split; [lia|reflexivity]].
    destruct Hws as [|w ws Hw Hws].
    - exfalso. unfold be, BodyDev.be_xspec in E. cbn [qstream flat_map] in E. rewrite spec_nil in E. discriminate E.
    - rewrite qstream_cons in E. destruct (xspec_take _ _ _ _ _ _ _ _ (HF w Hw) E) as [[V ->]|(_ & N & R)].
      + destruct (IH ws Hws) as (k & Lk & Ek). exists (Datatypes.S k). split; [cbn; lia|].
        cbn [map firstn]. rewrite V, Ek. reflexivity.
      + exfalso. pose proof (C w ws m t b r (conj Hw (conj Hws E))) as L. apply N, length_zero_iff_nil.
        rewrite R, length_app in L. lia. }
  assert (PS : TSCand.SD_pair (F, be) -> SD10sys F be) by exact (tight_pair_sd10 F be T).
  assert (PE : TSCand.SD_pair (F, be) -> EndsPrefix F be).
  { intros P fuel ws Hws. destruct (P fuel ws Hws) as (k & Lk & E).
    unfold Refine.observed, Refine.forwarded in *. rewrite length_map in Lk. rewrite firstn_map in E.
    exists k. split; [exact Lk|]. exact (tight_rends F be T fuel ws 0 k Hws E). }
  assert (EC : EndsPrefix F be -> Covers F be).
  { intros P w ws m t b r (Hw & Hws & E). destruct (P 1 (w :: ws) (Forall_cons _ Hw Hws)) as (k & _ & Ek).
    unfold pi_ends in Ek. rewrite qstream_cons in Ek. cbn [rends] in Ek. rewrite E in Ek.
    destruct k as [|k]; [discriminate Ek|]. cbn [cums firstn] in Ek. injection Ek as Ek _.
    rewrite length_app in Ek. pose proof (qw_bytes_nonempty w). lia. }
  tauto.
Qed.

(** Without [Covers]: the system of SC25. *)
Theorem covers_needed : exists F be, BeSuf be /\ SD10sys F be /\ EndView F be /\ ~ TSCand.SD_pair (F, be).
Proof.
  exists (fun w => w = w_sp), be_sp. split; [apply xspec_suf|]. split; [exact sp_sd10sys|].
  split; [|exact sp_not_pair]. apply xspec_endview. intros w ->. exact w_sp_ok.
Qed.

(** SC24 on this system: the exact count and SD 1.0 on one write, yet the
    ends differ. *)
Theorem exact_sd10_not_ends :
  TSL2B.Exact (be_mr be_sp) 4 (qstream [w_sp]) 1 /\ SD10 [w_sp] be_sp 4 /\ pi_ends [w_sp] be_sp 4 <> cums 0 [w_sp].
Proof.
  split; [vm_compute; reflexivity|]. split; [apply sp_sd10sys; repeat constructor|]. vm_compute. discriminate.
Qed.
