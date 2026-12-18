(** * Y05: store and forward, the cross-protocol statements

    [H2Chain] and [H3Chain] take the forwarding profile [early] as a
    parameter and their correspondence theorems hold for both.  Here
    [early = false] is fixed, and the conclusion says what store and
    forward adds: at the moment of the commit the whole request had
    arrived and was accepted, and what the back end committed is what
    arrived then.

    - [h2_chain_store_forward]: the back end's i-th request is stream
      [s]'s; there is a prefix of the run's frames (the frames up to the
      commit) after which [s] is opened, committed, its peer half ended
      (END_STREAM received), its field block complete, and it is not
      reset; the stream's input [x] is what those frames give
      ([in_run]); nginx's section reader accepted the header section
      decoded from them ([h2_req]); the back end's request is
      [R_h2]-related to it, with content exactly the DATA payloads of
      those frames; distinct commits have distinct streams.
    - [h3_chain_store_forward]: the back end's i-th request is stream
      [s]'s, committed with the QPACK state [c0] and the bytes [x] of that
      moment; [s] was in Data Recvd and the RFC message layer accepted
      [x] at [c0] ([InstIdent.RequestAccepted]), the bytes are still the
      stream's at the end of the run, and the final QPACK state gives the
      same request ([QpackH3.h3_qpack_final_stable]); the back end's
      request is [R_h2]-related to nginx's reading of [x] at [c0];
      distinct commits have distinct streams.

    Both are stated with the bytes nginx sends ([ReqFwdSp.qw_bytes_sp])
    and an RFC back end of any profile.  Early forwarding is not covered:
    there a commit has a header section and possibly part of the content
    ([InstIdent.h3x_commit_header]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  CrossId DownOrder NgxPolicy NgxH2Pair ChainTrace H2Chain H3Chain.
From FvHttp Require H2State H2Wire H2Msg NgxH2 NgxH3 H3Wire H3Msg QpackH3 Qpack H1Ser Abnf Hpack ReqFwdSp.
Import ListNotations.

(** ** The HTTP/2 bookkeeping is a function of the run's frames *)
Section Run.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).

  Lemma h2_run_app c al en hb rs cm fs f :
    h2_run p r limit early c al en hb rs cm (fs ++ [f]) =
    match h2_run p r limit early c al en hb rs cm fs with
    | Some (c1, al1, en1, hb1, rs1, cm1) => h2_run p r limit early c1 al1 en1 hb1 rs1 cm1 [f]
    | None => None
    end.
  Proof.
    revert c al en hb rs cm. induction fs as [|g fs IH]; intros c al en hb rs cm; [reflexivity|].
    cbn [app h2_run]. destruct (H2State.conn_recv p r limit c g) as [c0|s e c0|e]; [apply IH|apply IH|reflexivity].
  Qed.

  Lemma h2_run_one c al en hb rs cm f res c' :
    H2State.conn_recv p r limit c f = res -> survives res c' ->
    h2_run p r limit early c al en hb rs cm [f] =
    Some (c', al ++ opened_by c c' f, en ++ ended_by c c' f, hb_next hb f res, rs ++ reset_by f res,
          cm ++ committed_by early c' (en ++ ended_by c c' f) (hb_next hb f res) (rs ++ reset_by f res) cm f).
  Proof. intros Er Sv. cbn [h2_run]. rewrite Er. destruct res as [c0|s e c0|e]; cbn in Sv; [subst; reflexivity|subst; reflexivity|contradiction]. Qed.
End Run.

Section H2SF.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variables (hp : Hpack.hprofile) (ch : nat -> bool) (wb : qwrite -> bytes) (mr2 : mreader request byte).

  Abbreviation HR := (HReach p r limit early hostv buffering part hp ch wb mr2).

  Theorem hreach_run S : HR S ->
    h2_run p r limit early H2State.conn0 [] [] [] [] [] (map fst (h_fr S)) = Some (h_c S, h_al S, h_en S, h_hb S, h_rs S, h_cm S).
  Proof.
    induction 1 as [|S S' _ IH St]; [reflexivity|].
    inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_fr h_c h_al h_en h_hb h_rs h_cm];
      [|exact IH].
    rewrite map_app; cbn [map fst]; rewrite h2_run_app, IH. exact (h2_run_one _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Sv).
  Qed.

  (** Every commit in the log: the frames up to it, the bookkeeping they
      give and the commit conditions at that moment, and the input. *)
  Theorem hreach_commit_log S : HR S ->
    forall i s x, nth_error (h_log S) i = Some (s, x) ->
      exists k c al en hb rs cm hst I, k <= length (h_fr S) /\
        h2_run p r limit early H2State.conn0 [] [] [] [] [] (map fst (firstn k (h_fr S))) = Some (c, al, en, hb, rs, cm) /\
        In s cm /\ In s al /\ (early = false -> In s en) /\ ~ In s hb /\ ~ In s rs /\
        in_run hp (in0 hp) (firstn k (h_fr S)) = Some (hst, I) /\ x = I s.
  Proof.
    intros H. induction H as [|S S' H IH St].
    - intros i s x E. destruct i; discriminate E.
    - pose proof (hreach_run S H) as Rn. destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (Ein & _).
      destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S H) as (Hf & _).
      pose proof Hf as R2. apply h2f_h2 in R2.
      inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst;
        cbn [h_fr h_hp h_in h_log h_cm h_c h_al h_en h_hb h_rs]; [|exact IH].
      intros i s x E. destruct (Nat.lt_ge_cases i (length (h_log S))) as [Li|Li];
        [rewrite nth_error_app1 in E by exact Li|rewrite nth_error_app2 in E by exact Li].
      + destruct (IH i s x E) as (k & c & al & en & hb & rs & cm & hst & I & Lk & Ek & R).
        exists k, c, al, en, hb, rs, cm, hst, I. split; [rewrite length_app; lia|].
        rewrite firstn_app, (proj2 (Nat.sub_0_le k (length (h_fr S))) Lk), firstn_O, app_nil_r. auto.
      + apply nth_error_In in E. apply in_map_iff in E as (s0 & Eq & Is). injection Eq as E1 E2. subst.
        destruct (h2_commit_step _ _ _ _ _ _ _ _ _ _ _ _ _ s R2 eq_refl Sv Is) as (_ & Ia & Ie & Nh & Nr & _).
        eexists (length (h_fr S ++ [(f, ok_of (H2State.conn_recv p r limit (h_c S) f))])), c', _, _, _, _, _, hst', I'.
        rewrite firstn_all. split; [lia|]. split; [rewrite map_app; cbn [map fst]; rewrite h2_run_app, Rn; exact (h2_run_one _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Sv)|].
        split; [apply in_or_app; right; exact Is|]. split; [exact Ia|]. split; [exact Ie|]. split; [exact Nh|].
        split; [exact Nr|]. split; [rewrite in_run_app, Ein; exact Ei|reflexivity].
  Qed.
End H2SF.

Theorem h2_chain_store_forward p r limit hostv buffering part hp ch q S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  HReach p r limit false hostv buffering part hp ch ReqFwdSp.qw_bytes_sp (spec_full_mr q) S -> rt_ok (h_ws S) ->
  (forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
     exists s x k c al en hb rs cm hst I rin,
       nth_error (h_cm S) i = Some s /\ nth_error (h_log S) i = Some (s, x) /\ k <= length (h_fr S) /\
       h2_run p r limit false H2State.conn0 [] [] [] [] [] (map fst (firstn k (h_fr S))) = Some (c, al, en, hb, rs, cm) /\
       In s cm /\ In s al /\ In s en /\ ~ In s hb /\ ~ In s rs /\
       in_run hp (in0 hp) (firstn k (h_fr S)) = Some (hst, I) /\ x = I s /\
       h2_req x = Some rin /\ R_h2 hostv rin a /\ req_body a = concat (i_data x)) /\
  (forall i j, i < length (s_got _ _ _ (h_s2 S)) -> j < length (s_got _ _ _ (h_s2 S)) ->
     nth i (h_cm S) 0 = nth j (h_cm S) 0 -> i = j).
Proof.
  intros Hh Hp H Rt. destruct (h2_chain_corresp_sp p r limit false hostv buffering part hp ch q S Hh Hp H Rt) as [C Inj].
  split; [|exact Inj].
  intros i a Ea. destruct (C i a Ea) as (s & w & x & rin & Es & _ & El & _ & _ & Er & Hr).
  destruct (hreach_commit_log _ _ _ _ _ _ _ _ _ _ _ S H i s x El)
    as (k & c & al & en & hb & rs & cm & hst & I & Lk & Ek & Ic & Ia & Ie & Nh & Nr & Ei & Ex).
  destruct (h2_commit_body_exact _ _ _ _ _ _ _ _ _ Hh Hp _ (spec_full_mr q) (spec_full_tr_ws_sp q) (spec_full_stable q)
              S H Rt i a Ea) as (s' & x' & El' & _ & Eb).
  rewrite El in El'. injection El' as <- <-.
  exists s, x, k, c, al, en, hb, rs, cm, hst, I, rin. repeat split; auto.
Qed.

(** ** HTTP/3 *)
Theorem h3_chain_store_forward lim reject mp qpf sget promised hostv buffering part q t0 S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  J3Reach lim false reject mp qpf sget promised hostv buffering part ReqFwdSp.qw_bytes_sp (spec_full_mr q) t0 S ->
  rt_ok (t_ws (j_h3 S)) ->
  (forall i a, nth_error (s_got _ _ _ (j_s2 S)) i = Some a ->
     exists s c0 x rin rq, nth_error (t_cm (j_h3 S)) i = Some s /\ nth_error (t_log (j_h3 S)) i = Some (s, c0, x) /\
       In s (h3_opened (t_n (j_h3 S))) /\ In s (t_dr (j_h3 S)) /\
       H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c0) mp true x = H3Msg.OAccept rq /\
       x = t_rb (j_h3 S) s /\
       H3Msg.h3_outcome_q reject (QpackH3.dq_conn s (t_c (j_h3 S))) mp true x = H3Msg.OAccept rq /\
       H3Req reject c0 s x rin /\ R_h2 hostv rin a) /\
  (forall i j, i < length (s_got _ _ _ (j_s2 S)) -> j < length (s_got _ _ _ (j_s2 S)) ->
     nth i (t_cm (j_h3 S)) 0 = nth j (t_cm (j_h3 S)) 0 -> i = j).
Proof.
  intros Hh Hp H Rt. destruct (h3_chain_corresp_sp _ _ _ _ _ _ _ _ _ _ q t0 S Hh Hp H Rt) as [C Inj].
  split; [|exact Inj].
  intros i a Ea. destruct (C i a Ea) as (s & w & c0 & x & rin & Es & _ & El & _ & Io & Hr & R).
  destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S H) as (Hf & _). unfold H3XFs in Hf.
  pose proof (h3xf_h3x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as Hx.
  destruct (h3x_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx) as (_ & _ & I3).
  destruct (I3 s c0 x (nth_error_In _ _ El)) as (_ & (evs & Ev) & Idr & (rq & Acc) & Ex).
  exists s, c0, x, rin, rq. split; [exact Es|]. split; [exact El|]. split; [exact Io|]. split; [exact Idr|].
  split; [exact Acc|]. split; [exact Ex|].
  split; [|split; [exact Hr|exact R]].
  rewrite (QpackH3.h3_qpack_final_stable reject mp qpf sget promised s c0 evs _ true x Ev ltac:(rewrite Acc; discriminate)).
  exact Acc.
Qed.

(** ** Z06: the commit and the final state agree *)

Lemma upd_in_other I s x s' : s' <> s -> upd_in I s x s' = I s'.
Proof. intros H. unfold upd_in. destruct (Nat.eqb s' s) eqn:E; [apply Nat.eqb_eq in E; contradiction|reflexivity]. Qed.

Lemma upd_in_same I s x : upd_in I s x s = x.
Proof. unfold upd_in. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma close_blk_keeps hp hst I s blk endh hst' I' :
  close_blk hp hst I s blk endh = Some (hst', I') -> i_fs (I s) <> None ->
  (forall s', s' <> s -> I' s' = I s') /\ i_fs (I' s) = i_fs (I s) /\ i_data (I' s) = i_data (I s).
Proof.
  unfold close_blk. intros E N. destruct endh.
  - destruct (Hpack.hdecode_st hp hst blk) as [[fs h]|]; [|discriminate]. injection E as <- <-.
    split; [intros s' H; apply upd_in_other, H|]. rewrite upd_in_same.
    destruct (i_fs (I s)) eqn:F; [|contradiction]. split; reflexivity.
  - injection E as <- <-. split; [intros s' H; apply upd_in_other, H|]. rewrite upd_in_same. split; reflexivity.
Qed.

(** A frame changes only its own stream's input; on a stream whose header
    section is decoded, only DATA (content) or a new HEADERS changes the
    section or the content. *)
Lemma in_frame0_keeps hp hst I f hst' I' s :
  in_frame0 hp hst I f = Some (hst', I') ->
  (s <> H2Wire.f_sid f -> I' s = I s) /\
  (s = H2Wire.f_sid f -> i_fs (I s) <> None -> H2Wire.f_type f <> H2Wire.FT_DATA -> H2Wire.f_type f <> H2Wire.FT_HEADERS ->
     i_fs (I' s) = i_fs (I s) /\ i_data (I' s) = i_data (I s)).
Proof.
  unfold in_frame0. intros E.
  destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS) eqn:Eh.
  - destruct (H2Wire.strip_headers _ _ _) as [frag|]; [|discriminate].
    split.
    + intros Ne. unfold close_blk in E. destruct (H2Wire.has_flag _ _).
      * destruct (Hpack.hdecode_st _ _ _) as [[fs h]|]; [|discriminate]. injection E as <- <-. apply upd_in_other, Ne.
      * injection E as <- <-. apply upd_in_other, Ne.
    + intros _ _ _ Nh. apply Nat.eqb_eq in Eh. contradiction.
  - destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION) eqn:Ec.
    + split.
      * intros Ne. unfold close_blk in E. destruct (H2Wire.has_flag _ _).
        -- destruct (Hpack.hdecode_st _ _ _) as [[fs h]|]; [|discriminate]. injection E as <- <-. apply upd_in_other, Ne.
        -- injection E as <- <-. apply upd_in_other, Ne.
      * intros -> N _ _. destruct (close_blk_keeps _ _ _ _ _ _ _ _ E N) as (_ & A & B). auto.
    + destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA) eqn:Ed.
      * destruct (H2Wire.strip_pad _ _ _) as [d|]; [|discriminate]. injection E as <- <-.
        split; [intros Ne; apply upd_in_other, Ne|]. intros _ _ Nd. apply Nat.eqb_eq in Ed. contradiction.
      * injection E as <- <-. split; [reflexivity|]. auto.
Qed.

(** On a stream whose peer half has ended, a DATA or HEADERS frame is
    not accepted by the stream when "closed" is strict (RFC 9113 §5.1:
    STREAM_CLOSED in half-closed (remote), and in closed). *)
Lemma rended_no_content p r limit c f :
  rended (H2State.lookup_state (H2State.c_streams c) (H2Wire.f_sid f)) = true -> H2State.sp_closed_strict p = true ->
  (H2Wire.f_type f = H2Wire.FT_DATA \/ H2Wire.f_type f = H2Wire.FT_HEADERS) ->
  ok_of (H2State.conn_recv p r limit c f) = false.
Proof.
  intros Hr Hs Ht. unfold H2State.conn_recv. cbv zeta.
  destruct (H2State.lookup_state (H2State.c_streams c) (H2Wire.f_sid f)) eqn:Es; cbn in Hr; try discriminate Hr;
    destruct Ht as [E|E]; rewrite E; cbn;
    (destruct (Nat.eqb (H2Wire.f_sid f) 0); [reflexivity|]); cbn;
    unfold H2State.recv_step; rewrite E; cbn; try rewrite Hs;
    unfold H2State.apply_escalation; destruct (H2State.sp_escalate p); reflexivity.
Qed.

Lemma forall2_in_l {A B} (R : A -> B -> Prop) l m a :
  Forall2 R l m -> In a l -> exists b, R a b.
Proof. induction 1; intros []; subst; eauto. Qed.

Section Final.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat).
  Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variables (hp : Hpack.hprofile) (ch : nat -> bool) (wb : qwrite -> bytes) (mr2 : mreader request byte).
  Hypothesis Hstrict : H2State.sp_closed_strict p = true.

  Abbreviation HR := (HReach p r limit false hostv buffering part hp ch wb mr2).

  (** Z06 (HTTP/2): in store and forward, with "closed" strict, the
      header section and the content a commit logged are the stream's
      header section and content at every later state of the run: what
      the back end got is what the stream ends up with. *)
  Theorem h2_commit_final S : HR S ->
    forall s x, In (s, x) (h_log S) ->
      i_fs (h_in S s) = i_fs x /\ i_data (h_in S s) = i_data x /\ i_fs x <> None.
  Proof.
    intros H. induction H as [|S S' H IH St]; [intros s x []|].
    inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_log h_in]; [|exact IH].
    intros s x Ix. apply in_app_or in Ix as [Ix|Ix].
    - destruct (IH s x Ix) as (A & B & N).
      destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (_ & Em & _).
      destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S H) as (Hf & _).
      pose proof Hf as R2. apply h2f_h2 in R2.
      assert (Ic : In s (h_cm S)) by (rewrite <- Em; apply in_map_iff; exists (s, x); auto).
      pose proof R2 as R3. eapply h2_committed_opened_ended in R3; [|exact Ic]. destruct R3 as (_ & Ie). specialize (Ie eq_refl).
      pose proof R2 as R4. apply h2_inv in R4. destruct R4 as (_ & _ & J3). pose proof (J3 s Ie) as Rd.
      unfold in_frame in Ei. destruct (in_frame0 hp (h_hp S) (h_in S) f) as [[h1 I1]|] eqn:E0; [|discriminate].
      injection Ei as <- <-.
      destruct (ok_of (H2State.conn_recv p r limit (h_c S) f)) eqn:Ok;
        [|unfold keep_blk, upd_in; destruct (Nat.eqb_spec s (H2Wire.f_sid f)) as [<-|_]; cbn; auto].
      destruct (in_frame0_keeps _ _ _ _ _ _ s E0) as [K1 K2].
      destruct (Nat.eq_dec s (H2Wire.f_sid f)) as [Es|Ne]; [|rewrite (K1 Ne); auto].
      assert (Nd : H2Wire.f_type f <> H2Wire.FT_DATA /\ H2Wire.f_type f <> H2Wire.FT_HEADERS).
      { split; intros Et; rewrite (rended_no_content p r limit (h_c S) f ltac:(rewrite <- Es; exact Rd) Hstrict
                                   ltac:(auto)) in Ok; discriminate Ok. }
      assert (N2 : i_fs (h_in S s) <> None) by (rewrite A; exact N). destruct (K2 Es N2 (proj1 Nd) (proj2 Nd)) as [F1 F2]. rewrite F1, F2. auto.
    - apply in_map_iff in Ix as (s0 & Eq & Is). injection Eq as E1 E2. subst s x.
      split; [reflexivity|]. split; [reflexivity|].
      destruct (forall2_in_l _ _ _ _ Fw Is) as (w & Ht). unfold h2tr in Ht. intros Hn. rewrite Hn in Ht. exact Ht.
  Qed.
End Final.

(** Z06 (HTTP/3): in store and forward, a logged commit's bytes are the
    stream's receive buffer at every later state, the stream stays in
    Data Recvd, and the final QPACK state gives the same accepted
    request as the commit-time state.  No [rt_ok] premise is needed. *)
Theorem h3_commit_final lim reject mp qpf sget promised hostv buffering part wb mr2 t0 S :
  J3Reach lim false reject mp qpf sget promised hostv buffering part wb mr2 t0 S ->
  forall s c0 x, In (s, c0, x) (t_log (j_h3 S)) ->
    x = t_rb (j_h3 S) s /\ In s (t_dr (j_h3 S)) /\
    exists rq, H3Msg.h3_outcome_q reject (QpackH3.dq_conn s c0) mp true x = H3Msg.OAccept rq /\
               H3Msg.h3_outcome_q reject (QpackH3.dq_conn s (t_c (j_h3 S))) mp true x = H3Msg.OAccept rq.
Proof.
  intros H s c0 x Il.
  destruct (j3reach_h3xf _ _ _ _ _ _ _ _ _ _ _ _ _ S H) as (Hf & _). unfold H3XFs in Hf.
  pose proof (h3xf_h3x _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hf) as Hx.
  destruct (h3x_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hx) as (_ & _ & I3).
  destruct (I3 s c0 x Il) as (_ & (evs & Ev) & Idr & (rq & Acc) & Ex).
  split; [exact Ex|]. split; [exact Idr|]. exists rq. split; [exact Acc|].
  rewrite (QpackH3.h3_qpack_final_stable reject mp qpf sget promised s c0 evs _ true x Ev ltac:(rewrite Acc; discriminate)).
  exact Acc.
Qed.
