(** * R01: the joint input model refines the frame-assembly semantics

    [H2Chain.in_run] reads a connection's frames one at a time, as the
    joint run sees them, each with whether its stream accepted it.
    [H2Wire.glue] is the independent assembly of a frame sequence into
    units: a field block from a HEADERS frame and the CONTINUATION
    frames up to END_HEADERS, a DATA payload, or another frame.
    [u_run] gives the units a meaning of their own: a field block is
    decoded by HPACK, in arrival order (RFC 9113 §4.3), and becomes the
    stream's header section, or its trailer section if it already has
    one; a DATA payload is appended to the stream's content.

    For every sequence that [glue] assembles (with or without pad
    verification):
    - [in_run_glue]: when every frame was accepted, [in_run] and
      [u_run] fail together, end in the same HPACK state, and give every
      stream the same header section, content and trailer section;
    - [in_run_ok_hst]: whichever frames the streams accepted, [in_run]
      and [u_run] fail together and end in the same HPACK state.  This
      needs [H2Chain.in_frame] to keep assembling the field block of a
      rejected frame ([keep_blk]);
    - [in_run_ok_blk]: the block assembly itself does not depend on
      which frames were accepted;
    - [glue_split_witness]: a field block split over a rejected HEADERS
      frame and a CONTINUATION frame.  The Z06 reading of a rejected
      frame ([in_run_z06], which kept the stream's input whole, the
      block being assembled included) decodes the CONTINUATION payload
      alone and fails, while [glue], [u_run] and [in_run] decode the
      whole block;
    - [hreach_glue]: on every reachable state of the joint run whose
      frames [glue] assembles, the run's HPACK state is [u_run]'s, and
      if every frame was accepted, so are the streams' inputs. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes H2Chain H2Run.
From Stdlib Require String.
From FvHttp Require H2Wire Hpack.
Import String.StringSyntax.
Import ListNotations.

Definition orel {A B} (R : A -> B -> Prop) (o1 : option A) (o2 : option B) : Prop :=
  match o1, o2 with
  | Some a, Some b => R a b
  | None, None => True
  | _, _ => False
  end.

Lemma orel_trans {A B C} (R1 : A -> B -> Prop) (R2 : B -> C -> Prop) (R3 : A -> C -> Prop) :
  (forall a b c, R1 a b -> R2 b c -> R3 a c) ->
  forall x y z, orel R1 x y -> orel R2 y z -> orel R3 x z.
Proof. intros T [a|] [b|] [c|]; cbn; eauto; contradiction. Qed.

Definition fields_eq (I J : nat -> sin) : Prop :=
  forall s, i_fs (I s) = i_fs (J s) /\ i_data (I s) = i_data (J s) /\ i_tr (I s) = i_tr (J s).

Definition blk_eq (I J : nat -> sin) : Prop := forall s, i_blk (I s) = i_blk (J s).

(** Same HPACK state, same stream inputs (the block being assembled
    aside). *)
Definition Rf (a b : Hpack.hstate * (nat -> sin)) : Prop := fst a = fst b /\ fields_eq (snd a) (snd b).

(** Same HPACK state, same blocks being assembled. *)
Definition Bq (a b : Hpack.hstate * (nat -> sin)) : Prop := fst a = fst b /\ blk_eq (snd a) (snd b).

Lemma fields_eq_refl I : fields_eq I I.
Proof. intros s; auto. Qed.

Lemma fields_eq_trans I J K : fields_eq I J -> fields_eq J K -> fields_eq I K.
Proof. intros A B s. destruct (A s) as (? & ? & ?), (B s) as (? & ? & ?). repeat split; congruence. Qed.

Lemma Rf_trans a b c : Rf a b -> Rf b c -> Rf a c.
Proof. intros [E1 F1] [E2 F2]. split; [congruence|exact (fields_eq_trans _ _ _ F1 F2)]. Qed.

Lemma Bq_trans a b c : Bq a b -> Bq b c -> Bq a c.
Proof. intros [E1 F1] [E2 F2]. split; [congruence|intros s; rewrite F1; apply F2]. Qed.

Lemma fields_eq_upd I J s x y :
  fields_eq I J -> i_fs x = i_fs y -> i_data x = i_data y -> i_tr x = i_tr y ->
  fields_eq (upd_in I s x) (upd_in J s y).
Proof. intros F A B C s'. unfold upd_in. destruct (Nat.eqb s' s); auto. Qed.

Lemma blk_eq_upd I J s x y :
  blk_eq I J -> i_blk x = i_blk y -> blk_eq (upd_in I s x) (upd_in J s y).
Proof. intros F A s'. unfold upd_in. destruct (Nat.eqb s' s); auto. Qed.

Lemma upd_in_same I s x : upd_in I s x s = x.
Proof. unfold upd_in. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_in_ne I s s' x : s' <> s -> upd_in I s x s' = I s'.
Proof. intros Ne. unfold upd_in. apply Nat.eqb_neq in Ne. rewrite Ne. reflexivity. Qed.

(** Pad verification can only reject. *)
Lemma strip_pad_false v p pl d : H2Wire.strip_pad v p pl = Some d -> H2Wire.strip_pad false p pl = Some d.
Proof.
  unfold H2Wire.strip_pad. destruct p; [|auto].
  destruct pl as [|n rest]; [discriminate|].
  destruct (length rest <? bnat n); [discriminate|].
  destruct (H2Wire.take (length rest - bnat n) rest) as [[c pad]|]; [|discriminate].
  intros H. destruct (v && negb (H2Wire.all_zero pad)); [discriminate|exact H].
Qed.

Lemma strip_headers_false v fl pl r : H2Wire.strip_headers v fl pl = Some r -> H2Wire.strip_headers false fl pl = Some r.
Proof.
  unfold H2Wire.strip_headers. destruct (H2Wire.strip_pad v _ pl) as [a|] eqn:E; [|discriminate].
  rewrite (strip_pad_false _ _ _ _ E). auto.
Qed.

Lemma in_run_app2 hp st l1 l2 :
  in_run hp st (l1 ++ l2) = match in_run hp st l1 with Some st' => in_run hp st' l2 | None => None end.
Proof.
  revert st. induction l1 as [|[f o] l1 IH]; intros st; cbn; [reflexivity|].
  destruct (in_frame hp (fst st) (snd st) f o); [apply IH|reflexivity].
Qed.

Lemma in_frame_true hp h I f : in_frame hp h I f true = in_frame0 hp h I f.
Proof. unfold in_frame. destruct (in_frame0 hp h I f) as [[a b]|]; reflexivity. Qed.

Lemma in_frame0_other hp h I f h1 I1 s :
  in_frame0 hp h I f = Some (h1, I1) -> s <> H2Wire.f_sid f -> I1 s = I s.
Proof.
  intros E Ne. apply Nat.eqb_neq in Ne. unfold in_frame0, close_blk in E.
  destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS).
  - destruct (H2Wire.strip_headers _ _ _) as [frag|]; [|discriminate].
    destruct (H2Wire.has_flag _ H2Wire.FL_END_HEADERS).
    + destruct (Hpack.hdecode_st _ _ _) as [[fs h2]|]; [|discriminate].
      injection E as _ <-. unfold upd_in. rewrite Ne. reflexivity.
    + injection E as _ <-. unfold upd_in. rewrite Ne. reflexivity.
  - destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION).
    + destruct (H2Wire.has_flag _ H2Wire.FL_END_HEADERS).
      * destruct (Hpack.hdecode_st _ _ _) as [[fs h2]|]; [|discriminate].
        injection E as _ <-. unfold upd_in. rewrite Ne. reflexivity.
      * injection E as _ <-. unfold upd_in. rewrite Ne. reflexivity.
    + destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA).
      * destruct (H2Wire.strip_pad _ _ _) as [d|]; [|discriminate].
        injection E as _ <-. unfold upd_in. rewrite Ne. reflexivity.
      * injection E as _ <-. reflexivity.
Qed.

Section Glue.
  Variable hp : Hpack.hprofile.

  (** ** The meaning of the assembled units *)
  Definition u_step (st : Hpack.hstate * (nat -> sin)) (u : H2Wire.unit_) : option (Hpack.hstate * (nat -> sin)) :=
    match st with
    | (hst, M) =>
      match u with
      | H2Wire.UBlock b =>
          match Hpack.hdecode_st hp hst (H2Wire.b_raw b) with
          | None => None
          | Some (fs, hst') =>
              let x := M (H2Wire.b_sid b) in
              Some (hst', upd_in M (H2Wire.b_sid b)
                     (match i_fs x with
                      | None => SIn (i_blk x) (Some fs) (i_data x) (i_tr x)
                      | Some _ => SIn (i_blk x) (i_fs x) (i_data x) (Some fs)
                      end))
          end
      | H2Wire.UData s d _ =>
          let x := M s in Some (hst, upd_in M s (SIn (i_blk x) (i_fs x) (i_data x ++ [d]) (i_tr x)))
      | H2Wire.UOther _ _ => Some (hst, M)
      end
    end.

  Fixpoint u_run (st : Hpack.hstate * (nat -> sin)) (us : list H2Wire.unit_) : option (Hpack.hstate * (nat -> sin)) :=
    match us with
    | [] => Some st
    | u :: us' => match u_step st u with Some st' => u_run st' us' | None => None end
    end.

  Definition all_ok (fs : list H2Wire.frame) : list (H2Wire.frame * bool) := map (fun f => (f, true)) fs.

  (** A completed field block, read by the joint model, against the
      unit's meaning. *)
  Lemma close_u h I J b :
    fields_eq I J ->
    orel Rf (close_blk hp h I (H2Wire.b_sid b) (H2Wire.b_raw b) true) (u_step (h, J) (H2Wire.UBlock b)).
  Proof.
    intros F. unfold close_blk. cbn.
    destruct (Hpack.hdecode_st hp h (H2Wire.b_raw b)) as [[fs h']|]; cbn; [|trivial].
    split; [reflexivity|]. destruct (F (H2Wire.b_sid b)) as (A & B & C).
    rewrite <- A. destruct (i_fs (I (H2Wire.b_sid b))); apply fields_eq_upd; cbn; auto.
  Qed.

  Lemma close_blk_fields h I J s raw :
    fields_eq I J -> orel Rf (close_blk hp h I s raw true) (close_blk hp h J s raw true).
  Proof.
    intros F. unfold close_blk. destruct (Hpack.hdecode_st hp h raw) as [[fs h']|]; cbn; [|trivial].
    split; [reflexivity|]. destruct (F s) as (A & B & C).
    rewrite <- A. destruct (i_fs (I s)); apply fields_eq_upd; cbn; auto.
  Qed.

  Lemma in_frame0_cont h I f :
    H2Wire.f_type f = H2Wire.FT_CONTINUATION ->
    in_frame0 hp h I f = close_blk hp h I (H2Wire.f_sid f) (i_blk (I (H2Wire.f_sid f)) ++ H2Wire.f_payload f)
                           (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS).
  Proof. intros E. unfold in_frame0. rewrite E. reflexivity. Qed.

  (** The CONTINUATION frames that [glue] collects, read one at a time,
      decode the block [glue] assembles. *)
  Lemma cont_run s acc fs raw rest :
    H2Wire.continuation s acc fs = Some (raw, rest) ->
    exists pre, fs = pre ++ rest /\
      forall h I, i_blk (I s) = acc -> orel Rf (in_run hp (h, I) (all_ok pre)) (close_blk hp h I s raw true).
  Proof.
    revert acc. induction fs as [|f fs IH]; intros acc H; [discriminate|].
    cbn [H2Wire.continuation] in H.
    destruct (negb (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION) || negb (Nat.eqb (H2Wire.f_sid f) s)) eqn:Ec;
      [discriminate|].
    apply orb_false_iff in Ec as [E1 E2]. apply negb_false_iff, Nat.eqb_eq in E1, E2.
    destruct (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS) eqn:Eh.
    - injection H as <- <-. exists [f]. split; [reflexivity|]. intros h I Hb.
      cbn [all_ok map in_run fst snd]. rewrite in_frame_true, in_frame0_cont, Eh, E2, Hb by exact E1.
      destruct (close_blk hp h I s (acc ++ H2Wire.f_payload f) true) as [[h1 I1]|]; cbn; [|trivial].
      split; [reflexivity|apply fields_eq_refl].
    - destruct (IH _ H) as (pre & Ep & Hr). exists (f :: pre). split; [rewrite Ep; reflexivity|].
      intros h I Hb. cbn [all_ok map in_run fst snd]. rewrite in_frame_true, in_frame0_cont, Eh, E2, Hb by exact E1.
      cbn [close_blk fst snd].
      set (I1 := upd_in I s (SIn (acc ++ H2Wire.f_payload f) (i_fs (I s)) (i_data (I s)) (i_tr (I s)))).
      assert (B1 : i_blk (I1 s) = acc ++ H2Wire.f_payload f) by (unfold I1, upd_in; rewrite Nat.eqb_refl; reflexivity).
      eapply orel_trans; [exact Rf_trans|exact (Hr h I1 B1)|].
      apply close_blk_fields. intros s'. unfold I1, upd_in. destruct (Nat.eqb_spec s' s) as [->|_]; cbn; auto.
  Qed.

  Ltac obind H :=
    match goal with
    | |- orel _ (match ?o1 with Some _ => _ | None => None end) (match ?o2 with Some _ => _ | None => None end) =>
        destruct o1 as [[?h1 ?I1]|]; destruct o2 as [[?h2 ?J1]|]; cbn in H; try contradiction; [|trivial]
    end.

  (** ** Theorem (b): all frames accepted *)
  Theorem in_run_glue_fuel v fuel : forall fs us,
    H2Wire.glue_fuel v fuel fs = H2Wire.GOk us ->
    forall h I J, fields_eq I J -> orel Rf (in_run hp (h, I) (all_ok fs)) (u_run (h, J) us).
  Proof.
    induction fuel as [|fuel IH]; intros fs us H h I J F; [discriminate|].
    destruct fs as [|f fs].
    - injection H as <-. cbn. split; [reflexivity|exact F].
    - cbn [H2Wire.glue_fuel] in H. cbn [all_ok map in_run fst snd]. rewrite in_frame_true.
      destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS) eqn:Et.
      + destruct (H2Wire.strip_headers v (H2Wire.f_flags f) (H2Wire.f_payload f)) as [raw0|] eqn:Es; [|discriminate].
        assert (E0 : in_frame0 hp h I f = close_blk hp h I (H2Wire.f_sid f) raw0
                       (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS))
          by (unfold in_frame0; rewrite Et, (strip_headers_false _ _ _ _ Es); reflexivity).
        rewrite E0.
        destruct (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS) eqn:Ee.
        * destruct (H2Wire.glue_fuel v fuel fs) as [us'| |] eqn:Eg; try discriminate. injection H as <-.
          cbn [u_run].
          pose proof (close_u h I J (H2Wire.mkBlock (H2Wire.f_sid f) raw0 (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_STREAM)) F) as C.
          cbn [H2Wire.b_sid H2Wire.b_raw] in C. obind C.
          destruct C as [Eh F1]. cbn in Eh, F1. subst. exact (IH _ _ Eg _ _ _ F1).
        * destruct (H2Wire.continuation (H2Wire.f_sid f) raw0 fs) as [[raw rest]|] eqn:Ec; [|discriminate].
          destruct (H2Wire.glue_fuel v fuel rest) as [us'| |] eqn:Eg; try discriminate. injection H as <-.
          destruct (cont_run _ _ _ _ _ Ec) as (pre & -> & Hr).
          cbn [close_blk fst snd u_run]. unfold all_ok. rewrite map_app, in_run_app2. fold (all_ok pre). fold (all_ok rest).
          set (I1 := upd_in I (H2Wire.f_sid f) (SIn raw0 (i_fs (I (H2Wire.f_sid f))) (i_data (I (H2Wire.f_sid f))) (i_tr (I (H2Wire.f_sid f))))).
          assert (B1 : i_blk (I1 (H2Wire.f_sid f)) = raw0) by (unfold I1, upd_in; rewrite Nat.eqb_refl; reflexivity).
          assert (F1 : fields_eq I1 J).
          { eapply fields_eq_trans; [|exact F]. intros s'. unfold I1, upd_in.
            destruct (Nat.eqb_spec s' (H2Wire.f_sid f)) as [->|_]; cbn; auto. }
          pose proof (orel_trans _ _ _ Rf_trans _ _ _ (Hr h I1 B1)
                        (close_u h I1 J (H2Wire.mkBlock (H2Wire.f_sid f) raw (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_STREAM)) F1)) as C.
          obind C. destruct C as [Eh F2]. cbn in Eh, F2. rewrite Eh. exact (IH _ _ Eg _ _ _ F2).
      + destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION) eqn:Ec; [discriminate|].
        destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA) eqn:Ed.
        * destruct (H2Wire.strip_pad v _ (H2Wire.f_payload f)) as [d|] eqn:Ep; [|discriminate].
          destruct (H2Wire.glue_fuel v fuel fs) as [us'| |] eqn:Eg; try discriminate. injection H as <-.
          unfold in_frame0. rewrite Et, Ec, Ed, (strip_pad_false _ _ _ _ Ep). cbn [u_run u_step fst snd].
          apply IH with (1 := Eg). apply fields_eq_upd; cbn; [exact F|apply F|f_equal; apply F|apply F].
        * destruct (H2Wire.glue_fuel v fuel fs) as [us'| |] eqn:Eg; try discriminate. injection H as <-.
          unfold in_frame0. rewrite Et, Ec, Ed. cbn [u_run u_step fst snd]. exact (IH _ _ Eg _ _ _ F).
  Qed.

  Theorem in_run_glue v fs us h I :
    H2Wire.glue v fs = H2Wire.GOk us -> orel Rf (in_run hp (h, I) (all_ok fs)) (u_run (h, I) us).
  Proof. intros H. exact (in_run_glue_fuel v _ fs us H h I I (fields_eq_refl I)). Qed.

  (** ** Theorem (a): any acceptance flags *)
  Lemma close_blk_blk h I J s raw e :
    blk_eq I J -> orel Bq (close_blk hp h I s raw e) (close_blk hp h J s raw e).
  Proof.
    intros B. unfold close_blk. destruct e.
    - destruct (Hpack.hdecode_st hp h raw) as [[fs h']|]; cbn; [|trivial]. split; [reflexivity|].
      apply blk_eq_upd; [exact B|]. destruct (i_fs (I s)), (i_fs (J s)); reflexivity.
    - cbn. split; [reflexivity|]. apply blk_eq_upd; [exact B|reflexivity].
  Qed.

  Lemma in_frame0_blk h I J f : blk_eq I J -> orel Bq (in_frame0 hp h I f) (in_frame0 hp h J f).
  Proof.
    intros B. unfold in_frame0.
    destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS).
    - destruct (H2Wire.strip_headers _ _ _) as [frag|]; [apply close_blk_blk, B|exact Logic.I].
    - destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION).
      + rewrite (B (H2Wire.f_sid f)). apply close_blk_blk, B.
      + destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA).
        * destruct (H2Wire.strip_pad _ _ _) as [d|]; cbn; [|exact Logic.I].
          split; [reflexivity|]. apply blk_eq_upd; [exact B|apply B].
        * cbn. split; [reflexivity|exact B].
  Qed.

  Lemma in_frame_blk h I f ok : orel Bq (in_frame hp h I f ok) (in_frame0 hp h I f).
  Proof.
    unfold in_frame. destruct (in_frame0 hp h I f) as [[h1 I1]|] eqn:E; cbn; [|exact Logic.I].
    split; [reflexivity|]. destruct ok; [intros s; reflexivity|].
    intros s. cbn [snd]. unfold keep_blk. destruct (Nat.eq_dec s (H2Wire.f_sid f)) as [->|Ne].
    - rewrite upd_in_same. reflexivity.
    - rewrite (upd_in_ne _ _ _ _ Ne), (in_frame0_other _ _ _ _ _ _ _ E Ne). reflexivity.
  Qed.

  (** The block assembly and the HPACK state are those of the run in
      which every frame was accepted. *)
  Theorem in_run_ok_blk fs oks h I J :
    length oks = length fs -> blk_eq I J ->
    orel Bq (in_run hp (h, I) (combine fs oks)) (in_run hp (h, J) (all_ok fs)).
  Proof.
    revert oks h I J. induction fs as [|f fs IH]; intros [|o oks] h I J L B; cbn in L; try discriminate.
    - cbn. split; [reflexivity|exact B].
    - cbn [combine all_ok map in_run fst snd]. rewrite in_frame_true.
      pose proof (orel_trans _ _ _ Bq_trans _ _ _ (in_frame_blk h I f o) (in_frame0_blk h I J f B)) as C.
      obind C. destruct C as [Eh B1]. cbn in Eh, B1. subst.
      apply IH; [lia|exact B1].
  Qed.

  Theorem in_run_ok_hst v fs us oks h I :
    H2Wire.glue v fs = H2Wire.GOk us -> length oks = length fs ->
    orel (fun a b => fst a = fst b) (in_run hp (h, I) (combine fs oks)) (u_run (h, I) us).
  Proof.
    intros G L.
    exact (orel_trans _ _ _ (fun a b c (X : Bq a b) (Y : Rf b c) => eq_trans (proj1 X) (proj1 Y)) _ _ _
             (in_run_ok_blk fs oks h I I L (fun s => eq_refl)) (in_run_glue v fs us h I G)).
  Qed.
End Glue.

Lemma combine_split_fs {A B} (l : list (A * B)) : combine (map fst l) (map snd l) = l.
Proof. induction l as [|[a b] l IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma all_ok_fst (l : list (H2Wire.frame * bool)) : forallb snd l = true -> all_ok (map fst l) = l.
Proof.
  unfold all_ok. induction l as [|[f o] l IH]; cbn; intros Ok; [reflexivity|].
  apply andb_true_iff in Ok as [-> Ok]. rewrite IH by exact Ok. reflexivity.
Qed.

(** ** On the joint run *)
Theorem hreach_glue p r limit early hostv buffering part hp ch wb mr2 S v us :
  HReach p r limit early hostv buffering part hp ch wb mr2 S ->
  H2Wire.glue v (map fst (h_fr S)) = H2Wire.GOk us ->
  exists J, u_run hp (in0 hp) us = Some (h_hp S, J) /\
    (forallb snd (h_fr S) = true -> fields_eq (h_in S) J).
Proof.
  intros H G. destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (Ei & _).
  pose proof (in_run_ok_hst hp v _ us (map snd (h_fr S)) (fst (in0 hp)) (snd (in0 hp)) G
                ltac:(rewrite !length_map; reflexivity)) as A.
  rewrite combine_split_fs in A. cbn [fst snd in0] in A. unfold in0 in Ei. rewrite Ei in A.
  unfold in0. destruct (u_run hp _ us) as [[h1 J]|] eqn:Eu; cbn in A; [|contradiction].
  exists J. split; [rewrite A; reflexivity|].
  intros Ok.
  assert (Ea : all_ok (map fst (h_fr S)) = h_fr S) by exact (all_ok_fst _ Ok).
  pose proof (in_run_glue hp v _ us (Hpack.hstate0 hp) (fun _ => sin0) G) as B.
  rewrite Ea, Ei, Eu in B. exact (proj2 B).
Qed.

(** ** The Z06 reading of a rejected frame loses the block *)
Section Z06.
  Variable hp : Hpack.hprofile.

  Definition in_frame_z06 (hst : Hpack.hstate) (I : nat -> sin) (f : H2Wire.frame) (ok : bool)
    : option (Hpack.hstate * (nat -> sin)) :=
    match in_frame0 hp hst I f with
    | Some (hst', I') => Some (hst', if ok then I' else I)
    | None => None
    end.

  Fixpoint in_run_z06 (st : Hpack.hstate * (nat -> sin)) (fs : list (H2Wire.frame * bool)) : option (Hpack.hstate * (nat -> sin)) :=
    match fs with
    | [] => Some st
    | (f, ok) :: fs' => match in_frame_z06 (fst st) (snd st) f ok with Some st' => in_run_z06 st' fs' | None => None end
    end.
End Z06.

(** One field block, ["x-k: v"] with incremental indexing, split after
    its second octet. *)
Local Open Scope string_scope.
Definition blk_split : bytes := lit_ix "x-k" "v".
Local Close Scope string_scope.
Definition f_hsplit := H2Wire.mkFrame H2Wire.FT_HEADERS 0 1 (firstn 2 blk_split).
Definition f_csplit := H2Wire.mkFrame H2Wire.FT_CONTINUATION H2Wire.FL_END_HEADERS 1 (skipn 2 blk_split).

Definition us_split : list H2Wire.unit_ := [H2Wire.UBlock (H2Wire.mkBlock 1 blk_split false)].
Definition fr_split : list (H2Wire.frame * bool) := [(f_hsplit, false); (f_csplit, false)].

Theorem glue_split_witness :
  (H2Wire.glue true (map fst fr_split) = H2Wire.GOk us_split) /\
  (exists z : Hpack.hstate * (nat -> sin), (u_run Hpack.p_std (in0 Hpack.p_std) us_split = Some z) /\
     (option_map fst (in_run Hpack.p_std (in0 Hpack.p_std) fr_split) = Some (fst z)) /\
     (fst z <> Hpack.hstate0 Hpack.p_std)) /\
  (in_run_z06 Hpack.p_std (in0 Hpack.p_std) fr_split = None).
Proof.
  split; [vm_compute; reflexivity|]. split; [|vm_compute; reflexivity].
  eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.
