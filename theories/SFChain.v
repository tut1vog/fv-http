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
    h2_run p r limit early H2State.conn0 [] [] [] [] [] (h_fr S) = Some (h_c S, h_al S, h_en S, h_hb S, h_rs S, h_cm S).
  Proof.
    induction 1 as [|S S' _ IH St]; [reflexivity|].
    inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst; cbn [h_fr h_c h_al h_en h_hb h_rs h_cm];
      [|exact IH].
    rewrite h2_run_app, IH. exact (h2_run_one _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Sv).
  Qed.

  (** Every commit in the log: the frames up to it, the bookkeeping they
      give and the commit conditions at that moment, and the input. *)
  Theorem hreach_commit_log S : HR S ->
    forall i s x, nth_error (h_log S) i = Some (s, x) ->
      exists k c al en hb rs cm hst I, k <= length (h_fr S) /\
        h2_run p r limit early H2State.conn0 [] [] [] [] [] (firstn k (h_fr S)) = Some (c, al, en, hb, rs, cm) /\
        In s cm /\ In s al /\ (early = false -> In s en) /\ ~ In s hb /\ ~ In s rs /\
        in_run hp (in0 hp) (firstn k (h_fr S)) = Some (hst, I) /\ x = I s.
  Proof.
    intros H. induction H as [|S S' H IH St].
    - intros i s x E. destruct i; discriminate E.
    - pose proof (hreach_run S H) as Rn. destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (Ein & _).
      destruct (hreach_h2f _ _ _ _ _ _ _ _ _ _ _ S H) as (Hf & _).
      pose proof (h2f_h2 _ _ _ _ _ _ _ _ _ _ _ _ Hf) as R2.
      inversion St as [S0 f res c' hst' I' nw Er Sv Ei Fw Fc | S0 e s2' Be S2]; subst;
        cbn [h_fr h_hp h_in h_log h_cm h_c h_al h_en h_hb h_rs]; [|exact IH].
      intros i s x E. destruct (Nat.lt_ge_cases i (length (h_log S))) as [Li|Li];
        [rewrite nth_error_app1 in E by exact Li|rewrite nth_error_app2 in E by exact Li].
      + destruct (IH i s x E) as (k & c & al & en & hb & rs & cm & hst & I & Lk & Ek & R).
        exists k, c, al, en, hb, rs, cm, hst, I. split; [rewrite length_app; lia|].
        rewrite firstn_app, (proj2 (Nat.sub_0_le k (length (h_fr S))) Lk), firstn_O, app_nil_r. auto.
      + apply nth_error_In in E. apply in_map_iff in E as (s0 & Eq & Is). injection Eq as E1 E2. subst.
        destruct (h2_commit_step _ _ _ _ _ _ _ _ _ _ _ _ _ s R2 eq_refl Sv Is) as (_ & Ia & Ie & Nh & Nr & _).
        eexists (length (h_fr S ++ [f])), c', _, _, _, _, _, hst', I'.
        rewrite firstn_all. split; [lia|]. split; [rewrite h2_run_app, Rn; exact (h2_run_one _ _ _ _ _ _ _ _ _ _ _ _ _ eq_refl Sv)|].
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
       h2_run p r limit false H2State.conn0 [] [] [] [] [] (firstn k (h_fr S)) = Some (c, al, en, hb, rs, cm) /\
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
