(** * IV83-IV90: what the caller's steps give

    [IVNgxCaller] is the caller of one request, one step at a time.  This
    file proves what its runs keep from one call to the next, and that a
    finished run is a run from bytes [IVNgxSemObs.WRun] with the same
    observation.

    - IV83 [line_continuity], [lobs_continuity], [host_continuity],
      [target_continuity]: whatever the reads, the NGX_AGAIN returns and the
      buffer moves were, the call that ended the line is one call on the
      stream and one call on its buffer; the pointers in the request name
      in that buffer the bytes that they name in the stream;
    - IV84 [hi_start], [from_start]: the header loop starts on that buffer
      at that position;
    - IV85 [caller_order]: the callees are called in one order: the Host
      check, one lookup (and handler) for each stored line in the order of
      the lines, the header processing, the close decision;
    - IV86 [prh_input], IV87 [body_source], IV88 [close_source]: what the
      header processing, the body and the close decision read, as functions
      of the stream and of the stored lines;
    - IV89 [caller_refines]: for every run of the caller that is done there
      is a run [WRun] on the same stream whose result agrees with it
      ([Agrees], defined on the program's state);
    - IV90 [line_cases], [head_cases], [chunk_cases], [caller_progress]: no
      answer of a parser is left out, and a caller that is not done has a
      step;
    - IV-F20 [cut_where], [cut_line_waits], [done_outcome]: a run that
      ended with no result of the semantics was at a point where [may_cut]
      allows it; in the request line, the parser had no answer on the
      bytes read; and [Done] is a complete request or a refusal, the
      malformed chunked body apart;
    - [pieces_example]: a request that begins with an empty line, read in
      five pieces, with its line moved to a new buffer.

    [Agrees] observes with [IVNgxSemObs.obs].  That is one choice: a
    candidate that needs another observation can define it from the states
    of [CStep], from [JRun] or from the contracts.

    No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require SpecRequestLine SpecRequestLineProps SpecProcessLine SpecProcessLineMove SpecProcessLineOk SpecHeadersIn SpecHostCheck SpecPrhHeader SpecPrhCall SpecKeepalive SpecTarget.
From NginxFV Require SpecLineCaller SpecHeader SpecHeaderCaller SpecChunked SpecBodyCaller.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs.
From FvNgxBridge Require Import IVNgxCaller.
Import ListNotations.
Local Open Scope Z_scope.

Module MV := NginxFV.SpecProcessLineMove.
Module PL := NginxFV.SpecProcessLine.

Local Abbreviation pl s := (RL.parse s 0 RL.fresh).
Local Abbreviation blen := PL.blen.

(** ** Lists *)

Lemma skipn_all_z (l : list Z) n : blen l <= n -> skipn (Z.to_nat n) l = [].
Proof. intros H. apply skipn_all2. unfold blen in H. lia. Qed.

Lemma skipn_app_z d (l m : list Z) : 0 <= d <= blen l -> skipn (Z.to_nat d) (l ++ m) = skipn (Z.to_nat d) l ++ m.
Proof. intros H. rewrite skipn_app. unfold blen in H. replace (Z.to_nat d - length l)%nat with 0%nat by lia. reflexivity. Qed.

Lemma skipn_plus a b (l : list Z) : 0 <= a -> 0 <= b -> skipn (Z.to_nat b) (skipn (Z.to_nat a) l) = skipn (Z.to_nat (a + b)) l.
Proof. intros A B. rewrite skipn_skipn. f_equal. lia. Qed.

Lemma blen_app (l m : list Z) : blen (l ++ m) = blen l + blen m.
Proof. unfold blen. rewrite length_app. lia. Qed.

Lemma blen_skip d (l : list Z) : 0 <= d <= blen l -> blen (skipn (Z.to_nat d) l) = blen l - d.
Proof. unfold blen. intros H. rewrite length_skipn. lia. Qed.

Lemma blen_pos (l : list Z) : 0 <= blen l.
Proof. unfold blen. lia. Qed.

Lemma isb_skipn n l : Forall ST.isb l -> Forall ST.isb (skipn n l).
Proof. intros H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. apply H. Qed.

(** ** IV83: the request line, across reads and buffers *)

(** A call that does not return NGX_AGAIN returns the same with more
    bytes behind. *)
Lemma parse_ext w z : RL.r_rc (pl w) <> RL.NGX_AGAIN -> pl (w ++ z) = pl w.
Proof.
  intros Na. unfold RL.parse in *. cbn [Z.to_nat skipn] in *.
  rewrite RL.run_app, RL.run_app_buf; [|lia|cbn; lia|unfold RL.mok; cbn; intros X; discriminate X].
  destruct (RL.run w 0 w RL.fresh) eqn:E; [exfalso; apply Na; reflexivity|reflexivity|reflexivity].
Qed.

Lemma star_p0 c c' : CL.LStar c c' -> CL.c_p0 c = 0 -> CL.c_p0 c' = 0.
Proof. induction 1 as [c|c c1 c2 X _ IH]; intros H; [exact H|]. apply IH. destruct X; cbn; [exact H|exact H|reflexivity|reflexivity]. Qed.

(** The loop of [ngx_http_process_request_line], from the start of the
    stream, is at a call that ends the line at [k]. *)
Definition Line (c : CL.cfg) (k ver : Z) : Prop :=
  (exists w1, CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c) /\
  RL.r_rc (line_call c) = RL.NGX_OK /\ RL.r_pos (line_call c) = Some k /\ RL.r_version (line_call c) = Some ver.

Section Line.
  Variables (c : CL.cfg) (k ver : Z) (z : list Z).
  Hypothesis B : Forall ST.isb (CL.c_w c ++ z).
  Hypothesis L : Line c k ver.
  Local Abbreviation w := (CL.c_w c ++ z).
  Local Abbreviation m := (RL.r_st (line_call c)).
  Local Abbreviation m' := (RL.r_st (pl w)).

  Lemma buf_bytes : Forall ST.isb (CL.cbuf c).
  Proof. apply Forall_app in B as [B1 _]. unfold CL.cbuf. apply isb_skipn. exact B1. Qed.

  (** The call that ends the line, after any reads and moves, is one call
      on the whole stream: the same code and version, the end of the line
      at the same byte, and the same pointers, moved by the buffer's
      offset.  It is also one call on the buffer it was made in. *)
  Theorem line_continuity :
    RL.r_rc (pl w) = RL.NGX_OK /\ RL.r_version (pl w) = Some ver /\ RL.r_pos (pl w) = Some (CL.c_d c + k) /\
    m = MV.shift (CL.c_d c) m' /\ line_call c = pl (CL.cbuf c) /\
    0 <= CL.c_d c <= blen (CL.c_w c) /\ 0 <= k <= blen (CL.cbuf c).
  Proof.
    destruct L as ([w1 St] & Rc & Ps & Vr).
    assert (H0 : 0 <= 0 <= blen w1) by (unfold blen; lia).
    assert (Na : RL.r_rc (line_call c) <> RL.NGX_AGAIN) by (rewrite Rc; discriminate).
    destruct (CL.line_caller 0 w1 c H0 St Na) as (E1 & E2 & E3). cbv zeta in E1, E2, E3.
    pose proof (CL.line_caller_state 0 w1 c H0 St Na) as E4. fold (line_call c) in E1, E2, E3, E4.
    pose proof (CL.inv_star 0 _ _ (CL.inv_init 0 w1 H0) St) as I.
    rewrite parse_ext by (rewrite <- E1; exact Na). change NginxFV.SpecRequestLine.parse with RL.parse in *. change NginxFV.SpecRequestLine.fresh with RL.fresh in *.
    split; [congruence|]. split; [congruence|]. split; [rewrite E3, Ps; cbn [option_map]; f_equal; lia|]. split; [exact E4|].
    pose proof (CL.line_buffer 0 c I) as LB. fold (line_call c) in LB. rewrite (star_p0 _ _ St eq_refl) in LB.
    assert (Lb : line_call c = pl (CL.cbuf c)).
    { rewrite LB. apply NginxFV.SpecProcessLineOk.parse_fresh_rs. split; [lia|].
      destruct (Z.eq_dec (blen (CL.cbuf c)) 0) as [N|N]; [|pose proof (blen_pos (CL.cbuf c)); unfold blen in *; lia].
      exfalso. apply Na. rewrite LB. unfold blen in N. destruct (CL.cbuf c); [reflexivity|cbn [length] in N; lia]. }
    split; [exact Lb|]. split; [exact (proj1 I)|].
    rewrite Lb in Ps. unfold RL.parse in Ps. cbn [Z.to_nat skipn] in Ps. pose proof (RL.run_pos (CL.cbuf c) 0 (CL.cbuf c) RL.fresh) as P.
    destruct (RL.run (CL.cbuf c) 0 (CL.cbuf c) RL.fresh) as [k' s|k' s|rc s]; cbn [RL.finish RL.r_pos] in Ps; [injection Ps as <-|injection Ps as <-|discriminate Ps]; unfold blen; lia.
  Qed.

  (** An interval of the buffer is the same interval of the stream. *)
  Lemma seg_buf i j : 0 <= i <= j -> j <= blen (CL.cbuf c) -> PL.seg w (i + CL.c_d c) (j + CL.c_d c) = PL.seg (CL.cbuf c) i j.
  Proof.
    intros I J. pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 line_continuity)))))) as D.
    unfold CL.cbuf in *. rewrite blen_skip in J by exact D. rewrite CL.seg_skipn by lia. rewrite (Z.add_comm i), (Z.add_comm j).
    symmetry. apply PL.seg_prefix; [lia|lia|rewrite blen_app; pose proof (blen_pos z); lia|].
    symmetry. apply PL.firstn_app_le. unfold blen in *. lia.
  Qed.

  Lemma ptr_back p i : p = MV.pshift (CL.c_d c) i -> forall x, p = RL.PAt x -> i = RL.PAt (x + CL.c_d c).
  Proof. intros -> x E. exact (ST.pshift_inv _ _ _ E). Qed.

  (** What the observation of the request line reads through the request's
      pointers, from the buffer, is what stands in the stream. *)
  Theorem lobs_continuity t : lobs_of (CL.cbuf c) m ver t = lobs_of w m' ver t.
  Proof.
    destruct line_continuity as (_ & _ & _ & E & Lb & D & _).
    assert (Rb : RL.r_rc (pl (CL.cbuf c)) = RL.NGX_OK) by (rewrite <- Lb; apply L).
    assert (H0 : 0 <= 0 <= SpecRequestLineProps.blen (CL.cbuf c)) by (unfold SpecRequestLineProps.blen; lia).
    destruct (SpecRequestLineProps.ok_line _ buf_bytes 0 H0 Rb) as (k0 & a & e & u & v & ver0 & H). cbv zeta in H.
    destruct H as (_ & _ & R1 & _ & _ & H1 & H2 & H3 & H4 & _ & _ & _ & _ & H5 & H6 & H7 & _).
    change NginxFV.SpecRequestLine.parse with RL.parse in *. change NginxFV.SpecRequestLine.fresh with RL.fresh in *.
    change NginxFV.SpecRequestLine.r_st with RL.r_st in *.
    rewrite <- Lb in H1, H2, H5, H6. change SpecRequestLineProps.blen with blen in R1.
    unfold lobs_of. f_equal; [rewrite E; reflexivity| |].
    - unfold method_bytes. rewrite H1, H2.
      rewrite (ptr_back _ (RL.s_rs m') (f_equal RL.s_rs E) _ H1), (ptr_back _ (RL.s_me m') (f_equal RL.s_me E) _ H2).
      replace (e + CL.c_d c + 1) with (e + 1 + CL.c_d c) by lia. symmetry. apply seg_buf; lia.
    - unfold ST.uri_bytes. change NginxFV.SpecRequestLine.s_us with RL.s_us. change NginxFV.SpecRequestLine.s_ue with RL.s_ue. rewrite H5, H6.
      rewrite (ptr_back _ (RL.s_us m') (f_equal RL.s_us E) _ H5), (ptr_back _ (RL.s_ue m') (f_equal RL.s_ue E) _ H6).
      symmetry. apply seg_buf; lia.
  Qed.

  (** The Host check on the buffer is the Host check on the stream. *)
  Theorem host_continuity V b : HK.HostP V (CL.cbuf c) m b -> HK.HostP V w m' b.
  Proof.
    destruct line_continuity as (_ & _ & _ & E & _ & D & _).
    assert (Nul : forall p, MV.pshift (CL.c_d c) p = RL.PNull -> p = RL.PNull) by (intros [| |x] X; try discriminate X; reflexivity).
    intros [[N|N]|hs he b' H1 H2 R1 R2 H3].
    - apply HK.HpNone. left. apply Nul. rewrite <- N, E. reflexivity.
    - apply HK.HpNone. right. apply Nul. rewrite <- N, E. reflexivity.
    - eapply HK.HpSome; [exact (ptr_back _ (RL.s_hs m') (f_equal RL.s_hs E) _ H1)|exact (ptr_back _ (RL.s_he m') (f_equal RL.s_he E) _ H2)|lia| |].
      + unfold CL.cbuf in R2. change NginxFV.SpecProcessLine.blen with blen in *. rewrite blen_skip in R2 by exact D. rewrite blen_app. pose proof (blen_pos z). lia.
      + rewrite seg_buf by assumption. exact H3.
  Qed.

  (** The target between the request's pointers is there, and is the
      stream's. *)
  Theorem target_continuity :
    (exists f a e, ST.Span m f a e) /\
    forall f a e, ST.Span m f a e -> ST.TargetP w (PL.seg (CL.cbuf c) a e).
  Proof.
    pose proof line_continuity as (_ & _ & _ & _ & Lb & _). pose proof L as ([w1 St] & Rc & _).
    split.
    - assert (Rb : RL.r_rc (pl (CL.cbuf c)) = RL.NGX_OK) by (rewrite <- Lb; exact Rc).
      destruct (ST.target_end _ buf_bytes Rb) as (f & a & e & Sp & _). exists f, a, e. rewrite Lb. exact Sp.
    - intros f a e Sp. assert (T : ST.TargetP (CL.c_w c) (PL.seg (CL.cbuf c) a e)).
      { apply (ST.target_caller w1 c _ St). split; [apply Forall_app in B; apply B|]. split; [exact Rc|]. exists f, a, e. split; [exact Sp|reflexivity]. }
      destruct T as (f' & T1 & T2 & T3). exists f'. split; [exact B|]. change NginxFV.SpecRequestLine.parse with RL.parse in *. change NginxFV.SpecRequestLine.fresh with RL.fresh in *.
      assert (X : pl w = pl (CL.c_w c)) by (apply parse_ext; rewrite T2; discriminate). rewrite X. split; [exact T2|].
      destruct T3 as (a' & e' & Sp' & Et). exists a', e'. split; [exact Sp'|]. rewrite Et.
      destruct (ST.target_end _ T1 T2) as (f2 & a2 & e2 & Sp2 & ((A0 & _) & A & _) & Le & _).
      destruct (ST.span_det _ _ _ _ _ _ _ Sp' Sp2) as (_ & -> & ->). change NginxFV.SpecProcessLine.blen with blen in *.
      apply PL.seg_prefix; [lia|lia|rewrite blen_app; pose proof (blen_pos z); lia|]. symmetry. apply PL.firstn_app_le. unfold blen in *. lia.
  Qed.
End Line.

(** ** IV84, IV85: the header loop, on the same stream *)

(** Between two steps of the loop: the buffer is a suffix of the stream,
    [b->pos] is in it, and the parser is at the start of a line, or inside
    the line that starts at [h_p0] with the fields of that line set. *)
Definition HI (h : HSC.hcfg) : Prop :=
  0 <= HSC.h_d h <= blen (HSC.h_w h) /\ 0 <= HSC.h_p0 h <= HSC.h_pos h /\ HSC.h_pos h <= blen (HSC.hbuf h) /\
  HSC.trk (HSC.h_p0 h) (HSC.h_pos h) (HSC.h_m h) /\
  ((HD.st (HSC.h_m h) = HD.SStart /\ HSC.h_pos h = HSC.h_p0 h) \/ (HSC.NS (HSC.h_m h) /\ HD.hns (HSC.h_m h) = Some (HSC.h_p0 h))).

Lemma head_call_run h : HI h ->
  match head_call h with
  | HD.OAgain m => HSC.trk (HSC.h_p0 h) (blen (HSC.hbuf h)) m
  | HD.ODone k m => HSC.h_pos h <= k < blen (HSC.hbuf h) /\ HSC.FieldsIn (HSC.h_p0 h) k m
  | HD.OHDone k _ => HSC.h_pos h <= k < blen (HSC.hbuf h)
  | HD.OInval _ => True
  end.
Proof.
  intros (D & P0 & Pb & T & _). unfold head_call, HD.parse.
  pose proof (HSC.run_trk (HSC.hbuf h) (skipn (Z.to_nat (HSC.h_pos h)) (HSC.hbuf h)) (HSC.h_p0 h) (HSC.h_pos h) (HSC.h_m h) (proj2 P0) T) as R.
  change NginxFV.SpecHeader.run with HD.run in R.
  assert (Ln : HSC.h_pos h + Z.of_nat (length (skipn (Z.to_nat (HSC.h_pos h)) (HSC.hbuf h))) = blen (HSC.hbuf h)) by (rewrite length_skipn; unfold blen in *; lia).
  rewrite Ln in R. destruct (HD.run _ _ _ _ _ _); exact R.
Qed.

Lemma hi_step h h' : HI h -> HSC.HStep h h' -> HI h' /\ exists more, HSC.h_w h' = HSC.h_w h ++ more.
Proof.
  intros I X. pose proof I as (D & P0 & Pb & T & Q). pose proof (head_call_run h I) as R. unfold head_call in R.
  assert (Lb : blen (HSC.hbuf h) = blen (HSC.h_w h) - HSC.h_d h) by (apply blen_skip; exact D).
  destruct X as [c more|c m1 A|c Pf Q0|c a Pf Q0 Ha|c k m1 A F]; unfold HI; cbn [HSC.h_w HSC.h_d HSC.h_p0 HSC.h_pos HSC.h_m HSC.hbuf] in *.
  - split; [|exists more; reflexivity]. pose proof (blen_pos more). split; [rewrite blen_app; lia|]. split; [exact P0|].
    split; [|split; [exact T|exact Q]]. unfold HSC.hbuf in *. cbn [HSC.h_w HSC.h_d]. rewrite skipn_app_z, blen_app by exact D. lia.
  - split; [|exists []; rewrite app_nil_r; reflexivity]. change NginxFV.SpecHeader.parse with HD.parse in A. rewrite A in R.
    change (HSC.blen (HSC.hbuf c)) with (blen (HSC.hbuf c)). split; [exact D|]. split; [lia|]. split; [unfold HSC.hbuf; cbn; lia|]. split; [exact R|].
    unfold HD.parse in A. destruct Q as [[Q1 Q2]|[Q1 Q2]].
    + destruct (HSC.run_start _ _ _ _ _ Q1 A) as [[El ->]|[N1 H1]].
      * left. split; [exact Q1|]. assert (Ln : length (skipn (Z.to_nat (HSC.h_pos c)) (HSC.hbuf c)) = 0%nat) by (rewrite El; reflexivity).
        rewrite length_skipn in Ln. unfold blen in *. lia.
      * right. split; [exact N1|]. rewrite <- Q2. exact H1.
    + destruct (HSC.run_ns _ _ _ _ _ Q1 A) as (N1 & H1). right. split; [exact N1|]. rewrite <- Q2. exact H1.
  - split; [|exists []; rewrite app_nil_r; reflexivity]. change (HSC.blen (HSC.hbuf c)) with (blen (HSC.hbuf c)) in Pf. split; [lia|]. split; [lia|]. split; [apply blen_pos|].
    split; [exact (HSC.trk_start 0 0 _ Q0)|]. left. split; [exact Q0|reflexivity].
  - split; [|exists []; rewrite app_nil_r; reflexivity]. change (HSC.blen (HSC.hbuf c)) with (blen (HSC.hbuf c)) in Pf.
    destruct Q as [[Q1 _]|[Q1 Q2]]; [contradiction|]. rewrite Ha in Q2. injection Q2 as ->.
    split; [lia|]. split; [lia|]. split; [unfold HSC.hbuf; cbn [HSC.h_w HSC.h_d]; rewrite blen_skip by lia; lia|].
    split; [pose proof (HSC.trk_shift (HSC.h_p0 c) _ _ _ T) as T'; rewrite Z.sub_diag in T'; exact T'|].
    right. split; [exact (HSC.ns_shift _ _ Q1)|]. cbn [HSC.shiftm HD.hns HSC.oshift]. rewrite Ha. cbn [option_map HSC.oshift]. f_equal. lia.
  - split; [|exists []; rewrite app_nil_r; reflexivity]. change NginxFV.SpecHeader.parse with HD.parse in A. rewrite A in R. destruct R as [R _]. split; [exact D|]. split; [lia|].
    split; [unfold HSC.hbuf in *; cbn [HSC.h_w HSC.h_d]; lia|]. split; [exact (HSC.trk_start _ _ HD.fresh eq_refl)|]. left. split; reflexivity.
Qed.

(** The loop seen from the start of the header reader's buffer: the
    stream without its first [D] bytes. *)
Definition from (D : Z) (h : HSC.hcfg) : HSC.hcfg :=
  HSC.HC (skipn (Z.to_nat D) (HSC.h_w h)) (HSC.h_d h - D) (HSC.h_p0 h) (HSC.h_pos h) (HSC.h_m h) (HSC.h_n h) (HSC.h_fs h).

Lemma from_buf D h : 0 <= D <= HSC.h_d h -> HSC.hbuf (from D h) = HSC.hbuf h.
Proof. intros H. unfold HSC.hbuf, from. cbn [HSC.h_w HSC.h_d]. rewrite skipn_plus by lia. do 2 f_equal. lia. Qed.

Lemma from_step D h h' : 0 <= D <= HSC.h_d h -> HI h -> HSC.HStep h h' -> HSC.HStep (from D h) (from D h') /\ D <= HSC.h_d h'.
Proof.
  intros HD0 I X. pose proof I as (D0 & P0 & Pb & T & Q). pose proof (from_buf D h HD0) as Eb.
  destruct X as [c more|c m1 A|c Pf Q0|c a Pf Q0 Ha|c k m1 A F]; cbn [HSC.h_d]; rewrite <- ?Eb in *.
  - split; [|lia]. unfold from. cbn [HSC.h_w HSC.h_d HSC.h_p0 HSC.h_pos HSC.h_m HSC.h_n HSC.h_fs]. rewrite skipn_app_z by lia. exact (HSC.HRead (from D c) more).
  - split; [|lia]. exact (HSC.HAgain (from D c) m1 A).
  - split; [|lia]. match goal with |- _ _ ?x => replace x with (HSC.HC (HSC.h_w (from D c)) (HSC.h_d (from D c) + HSC.h_pos (from D c)) 0 0 (HSC.h_m (from D c)) (HSC.h_n (from D c)) (HSC.h_fs (from D c))) end.
    + exact (HSC.HClear (from D c) Pf Q0).
    + unfold from. cbn. f_equal. lia.
  - destruct Q as [[Q1 _]|[_ Q2]]; [contradiction|]. rewrite Ha in Q2. injection Q2 as ->. split; [|lia].
    match goal with |- _ _ ?x => replace x with (HSC.HC (HSC.h_w (from D c)) (HSC.h_d (from D c) + HSC.h_p0 c) 0 (HSC.h_pos (from D c) - HSC.h_p0 c) (HSC.shiftm (HSC.h_p0 c) (HSC.h_m (from D c))) (HSC.h_n (from D c)) (HSC.h_fs (from D c))) end.
    + exact (HSC.HMove (from D c) _ Pf Q0 Ha).
    + unfold from. cbn. f_equal. lia.
  - split; [|lia]. exact (HSC.HLine (from D c) k m1 A F).
Qed.

Theorem from_star D h h' : HSC.HStar h h' -> 0 <= D <= HSC.h_d h -> HI h ->
  HSC.HStar (from D h) (from D h') /\ D <= HSC.h_d h' /\ HI h' /\ exists more, HSC.h_w h' = HSC.h_w h ++ more.
Proof.
  induction 1 as [h|h h1 h2 X _ IH]; intros HD0 I.
  - split; [constructor|]. split; [lia|]. split; [exact I|]. exists []. rewrite app_nil_r. reflexivity.
  - destruct (from_step D h h1 HD0 I X) as [Y L1]. destruct (hi_step h h1 I X) as [I1 [m1 E1]].
    destruct (IH (conj (proj1 HD0) L1) I1) as (Z1 & L2 & I2 & m2 & E2). split; [econstructor; eassumption|]. split; [exact L2|]. split; [exact I2|].
    exists (m1 ++ m2). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** The header loop starts where the line ended. *)
Lemma hi_start c k : 0 <= CL.c_d c <= blen (CL.c_w c) -> 0 <= k <= blen (CL.cbuf c) -> HI (head_of c k).
Proof.
  intros D K0. unfold HI, head_of. cbn [HSC.h_w HSC.h_d HSC.h_p0 HSC.h_pos HSC.h_m]. split; [exact D|]. split; [lia|]. split; [apply K0|].
  split; [exact (HSC.trk_start _ _ HD.fresh eq_refl)|]. left. split; reflexivity.
Qed.

Lemma from_start c k : from (CL.c_d c) (head_of c k) = head_start c k.
Proof. unfold from, head_of, head_start, CL.cbuf. cbn. rewrite Z.sub_diag. reflexivity. Qed.

(** ** IV87: the body, on the same stream *)

Definition fromL (D : Z) (c : BSC.lcfg) : BSC.lcfg := BSC.LC (skipn (Z.to_nat D) (BSC.l_w c)) (BSC.l_d c - D) (BSC.l_p c) (BSC.l_rest c) (BSC.l_out c).
Definition fromK (D : Z) (c : BSC.kcfg) : BSC.kcfg := BSC.KC (skipn (Z.to_nat D) (BSC.k_w c)) (BSC.k_d c - D) (BSC.k_p c) (BSC.k_q c) (BSC.k_sz c) (BSC.k_out c).

Definition LI (c : BSC.lcfg) : Prop := 0 <= BSC.l_d c <= blen (BSC.l_w c) /\ 0 <= BSC.l_p c <= blen (BSC.lbuf c).
Definition KI (c : BSC.kcfg) : Prop := 0 <= BSC.k_d c <= blen (BSC.k_w c) /\ 0 <= BSC.k_p c <= blen (BSC.kbuf c).

Lemma fromL_buf D c : 0 <= D <= BSC.l_d c -> BSC.lbuf (fromL D c) = BSC.lbuf c.
Proof. intros H. unfold BSC.lbuf, fromL. cbn [BSC.l_w BSC.l_d]. rewrite skipn_plus by lia. do 2 f_equal. lia. Qed.
Lemma fromK_buf D c : 0 <= D <= BSC.k_d c -> BSC.kbuf (fromK D c) = BSC.kbuf c.
Proof. intros H. unfold BSC.kbuf, fromK. cbn [BSC.k_w BSC.k_d]. rewrite skipn_plus by lia. do 2 f_equal. lia. Qed.

Lemma chunk_pos kt l : forall k q sz rc k' q' sz', BC.run kt k l q sz = BC.OEnd rc k' q' sz' -> k <= k' <= k + Z.of_nat (length l).
Proof.
  induction l as [|b l IH]; intros k q sz rc k' q' sz' E; cbn [BC.run length] in *; [injection E as _ <- _ _; lia|].
  destruct (BC.step kt q sz b); try discriminate E; [specialize (IH _ _ _ _ _ _ _ E); lia|injection E as _ <- _ _; lia].
Qed.
Lemma chunk_rc kt l : forall k q sz rc k' q' sz', BC.run kt k l q sz = BC.OEnd rc k' q' sz' -> rc = BC.NGX_AGAIN \/ rc = BC.NGX_OK.
Proof.
  induction l as [|b l IH]; intros k q sz rc k' q' sz' E; cbn [BC.run] in *; [injection E as <- _ _ _; auto|].
  destruct (BC.step kt q sz b); try discriminate E; [exact (IH _ _ _ _ _ _ _ E)|injection E as <- _ _ _; auto].
Qed.
Lemma chunk_done_pos kt l : forall k q sz k' sz', BC.run kt k l q sz = BC.ODone k' sz' -> k <= k' < k + Z.of_nat (length l).
Proof.
  induction l as [|b l IH]; intros k q sz k' sz' E; cbn [BC.run length] in *; [discriminate E|].
  destruct (BC.step kt q sz b); try discriminate E; [specialize (IH _ _ _ _ _ E); lia|injection E as <- _; lia].
Qed.

Lemma fromL_step D c c' : 0 <= D <= BSC.l_d c -> LI c -> BSC.LStep c c' ->
  BSC.LStep (fromL D c) (fromL D c') /\ D <= BSC.l_d c' /\ LI c' /\ exists more, BSC.l_w c' = BSC.l_w c ++ more.
Proof.
  intros HD0 (D0 & P0) X. pose proof (fromL_buf D c HD0) as Eb. assert (Lb : blen (BSC.lbuf c) = blen (BSC.l_w c) - BSC.l_d c) by (apply blen_skip; exact D0).
  destruct X as [c more|c t R T|c Pf]; unfold LI; cbn [BSC.l_w BSC.l_d BSC.l_p].
  - split; [unfold fromL; cbn; rewrite skipn_app_z by lia; exact (BSC.LRead (fromL D c) more)|]. split; [lia|]. pose proof (blen_pos more).
    split; [|exists more; reflexivity]. unfold BSC.lbuf in *. cbn [BSC.l_w BSC.l_d]. rewrite skipn_app_z, !blen_app by exact D0. lia.
  - change (BSC.blen (BSC.lbuf c)) with (blen (BSC.lbuf c)) in T.
    split; [|split; [lia|split; [unfold BSC.lbuf in *; cbn [BSC.l_w BSC.l_d]; lia|exists []; rewrite app_nil_r; reflexivity]]].
    rewrite <- Eb in T |- *. exact (BSC.LTake (fromL D c) t R T).
  - change (BSC.blen (BSC.lbuf c)) with (blen (BSC.lbuf c)) in Pf.
    split; [|split; [lia|split; [split; [lia|split; [lia|apply blen_pos]]|exists []; rewrite app_nil_r; reflexivity]]].
    match goal with |- _ _ ?x => replace x with (BSC.LC (BSC.l_w (fromL D c)) (BSC.l_d (fromL D c) + BSC.l_p (fromL D c)) 0 (BSC.l_rest (fromL D c)) (BSC.l_out (fromL D c))) end.
    + apply BSC.LReset. rewrite Eb. exact Pf.
    + unfold fromL. cbn. f_equal. lia.
Qed.

Lemma fromK_step D c c' : 0 <= D <= BSC.k_d c -> KI c -> BSC.KStep c c' ->
  BSC.KStep (fromK D c) (fromK D c') /\ D <= BSC.k_d c' /\ KI c' /\ exists more, BSC.k_w c' = BSC.k_w c ++ more.
Proof.
  intros HD0 (D0 & P0) X. pose proof (fromK_buf D c HD0) as Eb. assert (Lb : blen (BSC.kbuf c) = blen (BSC.k_w c) - BSC.k_d c) by (apply blen_skip; exact D0).
  assert (Ec : BSC.kcall (fromK D c) = BSC.kcall c) by (unfold BSC.kcall; rewrite Eb; reflexivity).
  assert (Nm : forall k, BSC.k_p c <= k <= BSC.k_p c + Z.of_nat (length (skipn (Z.to_nat (BSC.k_p c)) (BSC.kbuf c))) -> 0 <= k <= blen (BSC.kbuf c))
    by (intros k; rewrite length_skipn; unfold blen in *; lia).
  destruct X as [c more Bm|c k q1 sz1 A|c k q1 sz1 A|c t Q R T|c Pf]; unfold KI; cbn [BSC.k_w BSC.k_d BSC.k_p].
  - split; [unfold fromK; cbn; rewrite skipn_app_z by lia; exact (BSC.KRead (fromK D c) more Bm)|]. split; [lia|]. pose proof (blen_pos more).
    split; [|exists more; reflexivity]. unfold BSC.kbuf in *. cbn [BSC.k_w BSC.k_d]. rewrite skipn_app_z, !blen_app by exact D0. lia.
  - split; [apply (BSC.KAgain (fromK D c)); rewrite Ec; exact A|]. split; [lia|]. split; [|exists []; rewrite app_nil_r; reflexivity].
    split; [exact D0|]. exact (Nm _ (chunk_pos _ _ _ _ _ _ _ _ _ A)).
  - split; [apply (BSC.KData (fromK D c)); rewrite Ec; exact A|]. split; [lia|]. split; [|exists []; rewrite app_nil_r; reflexivity].
    split; [exact D0|]. exact (Nm _ (chunk_pos _ _ _ _ _ _ _ _ _ A)).
  - change (BSC.blen (BSC.kbuf c)) with (blen (BSC.kbuf c)) in T.
    split; [|split; [lia|split; [unfold BSC.kbuf in *; cbn [BSC.k_w BSC.k_d]; lia|exists []; rewrite app_nil_r; reflexivity]]].
    rewrite <- Eb in T |- *. exact (BSC.KTake (fromK D c) t Q R T).
  - change (BSC.blen (BSC.kbuf c)) with (blen (BSC.kbuf c)) in Pf.
    split; [|split; [lia|split; [split; [lia|split; [lia|apply blen_pos]]|exists []; rewrite app_nil_r; reflexivity]]].
    match goal with |- _ _ ?x => replace x with (BSC.KC (BSC.k_w (fromK D c)) (BSC.k_d (fromK D c) + BSC.k_p (fromK D c)) 0 (BSC.k_q (fromK D c)) (BSC.k_sz (fromK D c)) (BSC.k_out (fromK D c))) end.
    + apply BSC.KReset. rewrite Eb. exact Pf.
    + unfold fromK. cbn. f_equal. lia.
Qed.

(** ** The state at each phase *)

Section Inv.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.

  Local Abbreviation Step := (CStep C V Call Disp PCall KR).
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).

  (** In the header loop at [h]: the line ended at [k] in the buffer of
      [c]; the Host check accepted; the loop ran from there; the lines
      stored are the ones handled, in order, on the fields of a new
      request; the request [q] has the line as the parser left it, and
      nothing but the header fields has changed since. *)
  Record Heading (c : CL.cfg) (k ver : Z) (h : HSC.hcfg) (q : Q.req) (ls : list S.line) : Prop := mkHeading {
    hg_line : Line c k ver;
    hg_ver : 1000 <= ver;
    hg_host : HK.HostP V (CL.cbuf c) (RL.r_st (line_call c)) true;
    hg_loop : HSC.HStar (head_of c k) h;
    hg_ls : ls = HSC.h_fs h;
    hg_lines : S.Lines Call Disp ls S.hst0 (Some (Q.rq_hin q));
    hg_req : q = Q.mkReq (CL.cbuf c) (RL.r_st (line_call c)) ver (Q.rq_srv q) (Q.rq_hin q) (-1) 0 (-1) 0 }.

  (** The header processing answered [o] on such a request and left [q]. *)
  Definition Headed (h : HSC.hcfg) (kh : Z) (q : Q.req) (ls : list S.line) : Prop :=
    exists c k ver m q3 o, Heading c k ver h q3 ls /\ head_call h = HD.OHDone kh m /\ Q.PrhStep C PCall q3 o q /\ P.out_ret o = P.NGX_OK.
  Definition ClosedH (h : HSC.hcfg) (kh : Z) (q : Q.req) (ls : list S.line) : Prop :=
    exists q4 r, Headed h kh q4 ls /\ KR (Q.ka_of q4) r /\ q = with_keep q4 r.

  Definition before (ls : list S.line) : list call := CaHost true :: map CaHand ls.

  Definition At (s : cst) : Prop :=
    let q := c_rq s in let ls := c_ls s in let tr := c_tr s in
    match c_ph s with
    | PLine c => (exists w1, CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c) /\ Q.Fresh q /\ ls = [] /\ tr = []
    | PHost c k => exists ver q0, Line c k ver /\ Q.Fresh q0 /\ q = Q.with_line q0 (CL.cbuf c) (RL.r_st (line_call c)) ver /\ ls = [] /\ tr = []
    | PHead h => exists c k ver, Heading c k ver h q ls /\ tr = before ls
    | PPrh h kh => exists c k ver m, Heading c k ver h q ls /\ head_call h = HD.OHDone kh m /\ tr = before ls
    | PClose h kh => Headed h kh q ls /\ tr = before ls ++ [CaPrh]
    | PLen c => exists h kh, ClosedH h kh q ls /\ Q.rq_ch q <> 1 /\ 0 <= Q.rq_cl q /\
        BSC.LStarB (BSC.LC (HSC.h_w h) (HSC.h_d h) (kh + 1) (Q.rq_cl q) []) c /\ tr = before ls ++ [CaPrh; CaClose]
    | PChunk c => exists h kh, ClosedH h kh q ls /\ Q.rq_ch q = 1 /\
        BSC.KStar (BSC.KC (HSC.h_w h) (HSC.h_d h) (kh + 1) BC.CStart 0 []) c /\ tr = before ls ++ [CaPrh; CaClose]
    | PEnd _ => True
    end.

  Lemma heading_step c k ver h h' q ls : Heading c k ver h q ls -> HSC.HStep h h' -> HSC.h_fs h' = HSC.h_fs h -> Heading c k ver h' q ls.
  Proof.
    intros [A1 A2 A3 A4 A5 A6 A7] X E. split; try assumption; [|congruence]. exact (HSC.hstar_trans _ _ _ A4 (HSC.hstar_one _ _ X)).
  Qed.

  Lemma head_same h h' : HSC.HStep h h' -> HSC.h_n h' = HSC.h_n h -> HSC.h_fs h' = HSC.h_fs h.
  Proof. intros X. destruct X; cbn [HSC.h_n HSC.h_fs]; intros E; try reflexivity. exfalso. lia. Qed.

  Lemma lines_snoc ls h h' l x : S.Lines Call Disp ls h (Some h') -> S.Handle1 Call Disp l h' x ->
    S.Lines Call Disp (ls ++ [l]) h x.
  Proof.
    intros A B. refine (S.lines_app Call Disp ls [l] h h' x A _). destruct x as [x|]; [|constructor; exact B].
    econstructor; [exact B|constructor].
  Qed.

  Lemma before_snoc ls l : before (ls ++ [l]) = before ls ++ [CaHand l].
  Proof. unfold before. rewrite map_app. reflexivity. Qed.

  Theorem at_step s s' : At s -> Step s s' -> At s'.
  Proof.
    intros I X. destruct X as
      [c c' q ls tr X|c q ls tr N1 N2|c k ver q ls tr Rc Ps Vr|c k q ls tr H|c k q n ls tr H W|c k q n ls tr H W
      |h h' q ls tr X N|h k m q ls tr Dn F E|h k m l x n q ls tr Dn F E Hd|h k m l q ls tr Dn F E Hd|h m q ls tr Iv|h k m q ls tr Dn
      |h k q x o ls tr R En Pc Rt|h k q x o ls tr R En Pc Rt|h k q r ls tr Kr|c c' q ls tr X|c q ls tr Z0|c c' q ls tr X|c kb sz q ls tr Dn|c sz q ls tr Iv|p q ls tr N];
      unfold At in I |- *; cbn [c_ph c_rq c_ls c_tr] in I |- *; try exact Logic.I.
    - destruct I as ([w1 St] & A). split; [exists w1; exact (CL.lstar_trans _ _ _ St (CL.LS1 _ _ _ X (CL.LS0 _)))|exact A].
    - destruct I as (St & F & E1 & E2). exists ver, q. split; [split; [exact St|auto]|]. auto.
    - destruct I as (ver & q0 & L & F & -> & -> & ->). exists c, k, ver. split; [|reflexivity]. destruct F as [F1 F2 F3 F4 F5 F6].
      split; [exact L|exact W|exact H|constructor|reflexivity|cbn; rewrite F1; constructor|]. unfold Q.with_srv, Q.with_line. cbn. now rewrite F1, F3, F4, F5, F6.
    - destruct I as (c & k & ver & I & Et). exists c, k, ver. split; [exact (heading_step _ _ _ _ _ _ _ I X (head_same _ _ X N))|exact Et].
    - destruct I as (c & k1 & ver & I & Et). exists c, k1, ver. split; [|exact Et]. apply (heading_step _ _ _ _ _ _ _ I (HSC.HLine h k m Dn F)).
      cbn [HSC.h_fs]. rewrite E. apply app_nil_r.
    - destruct I as (c & k1 & ver & I & ->). exists c, k1, ver. split; [|symmetry; apply before_snoc]. destruct I as [A1 A2 A3 A4 A5 A6 A7].
      split; try assumption; [exact (HSC.hstar_trans _ _ _ A4 (HSC.hstar_one _ _ (HSC.HLine h k m Dn F)))|unfold next_line; cbn [HSC.h_fs]; rewrite E, A5; reflexivity|exact (lines_snoc _ _ _ _ _ A6 Hd)|].
      rewrite A7. reflexivity.
    - destruct I as (c & k1 & ver & I & Et). exists c, k1, ver, m. auto.
    - destruct I as (c & k1 & ver & m & I & Dn & ->). split; [|reflexivity]. exists c, k1, ver, m, q, o. split; [exact I|]. split; [exact Dn|]. split; [|exact Rt].
      exists x. auto.
    - destruct I as (I & ->). assert (Cl : ClosedH h k (with_keep q r) ls) by (exists q, r; auto).
      assert (Tr : (before ls ++ [CaPrh]) ++ [CaClose] = before ls ++ [CaPrh; CaClose]) by (rewrite <- app_assoc; reflexivity).
      unfold body_of. destruct (Z.eqb_spec (Q.rq_ch q) 1) as [Ch|Ch]; [exists h, k; split; [exact Cl|]; split; [exact Ch|]; split; [constructor|exact Tr]|].
      destruct (Z.ltb_spec (Q.rq_cl q) 0) as [N|N]; [exact Logic.I|]. exists h, k. split; [exact Cl|]. split; [exact Ch|]. split; [exact N|]. split; [constructor|exact Tr].
    - destruct I as (h & k & A1 & A2 & A3 & A4 & A5). exists h, k. split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [exact (BSC.lstarb_trans _ _ _ A4 (BSC.lstarb_one _ _ X))|exact A5].
    - destruct I as (h & k & A1 & A2 & A4 & A5). exists h, k. split; [exact A1|]. split; [exact A2|]. split; [exact (BSC.kstar_trans _ _ _ A4 (BSC.kstar_one _ _ X))|exact A5].
  Qed.

  Lemma at_star s s' : Star s s' -> At s -> At s'.
  Proof. induction 1 as [s|s s1 s2 X _ IH]; intros I; [exact I|]. apply IH. exact (at_step _ _ I X). Qed.

  Lemma at_start w1 q0 : Q.Fresh q0 -> At (start w1 q0).
  Proof. intros F. split; [exists w1; constructor|]. auto. Qed.

  (** The last step of a caller that is done. *)
  Lemma star_last s s' : Star s s' -> is_end (c_ph s) = false -> is_end (c_ph s') = true ->
    exists s1, Star s s1 /\ is_end (c_ph s1) = false /\ Step s1 s'.
  Proof.
    induction 1 as [s|s s1 s2 X Y IH]; intros E0 E1; [congruence|]. destruct (is_end (c_ph s1)) eqn:E.
    - assert (Q1 : s2 = s1).
      { inversion Y as [|? s3 ? X' _]; subst; [reflexivity|]. exfalso. destruct s1 as [p q ls tr]. cbn [c_ph] in E. destruct p; try discriminate E.
        exact (end_stuck C V Call Disp PCall KR _ _ _ _ _ X'). }
      subst s2. exists s. split; [constructor|]. auto.
    - destruct (IH eq_refl E1) as (s3 & Y1 & E3 & X3). exists s3. split; [exact (CS1 _ _ _ _ _ _ _ _ _ X Y1)|]. auto.
  Qed.

  Theorem run_last w s : CallerRun C V Call Disp PCall KR w s -> is_end (c_ph s) = true ->
    exists s1, At s1 /\ is_end (c_ph s1) = false /\ Step s1 s.
  Proof.
    intros (w1 & q0 & F & St & _) E. destruct (star_last _ _ St eq_refl E) as (s1 & S1 & E1 & X). exists s1. split; [|auto].
    exact (at_star _ _ S1 (at_start w1 q0 F)).
  Qed.

  (** IV85: the callees are called in one order: the Host check, each
      stored line in turn, the header processing, the keep-alive
      decision; a caller that stopped early made the first of these
      calls; one that accepted made them all. *)
  Theorem caller_order w s : CallerRun C V Call Disp PCall KR w s ->
    ((exists r, before (c_ls s) ++ [CaPrh; CaClose] = c_tr s ++ r) \/ c_tr s = [CaHost false]) /\
    match c_ph s with PEnd (EAcc _ _ _) => c_tr s = before (c_ls s) ++ [CaPrh; CaClose] | _ => True end.
  Proof.
    intros R.
    assert (G : forall s, At s -> is_end (c_ph s) = false -> exists r, before (c_ls s) ++ [CaPrh; CaClose] = c_tr s ++ r).
    { clear. intros [p q ls tr] I E. unfold At in I. cbn [c_ph c_rq c_ls c_tr] in *. destruct p; try discriminate E.
      - destruct I as (_ & _ & -> & ->). eexists. reflexivity.
      - destruct I as (? & ? & _ & _ & _ & -> & ->). eexists. reflexivity.
      - destruct I as (? & ? & ? & _ & ->). eexists. reflexivity.
      - destruct I as (? & ? & ? & ? & _ & _ & ->). eexists. reflexivity.
      - destruct I as (_ & ->). exists [CaClose]. rewrite <- app_assoc. reflexivity.
      - destruct I as (? & ? & _ & _ & _ & _ & ->). exists []. rewrite app_nil_r. reflexivity.
      - destruct I as (? & ? & _ & _ & _ & ->). exists []. rewrite app_nil_r. reflexivity. }
    destruct (is_end (c_ph s)) eqn:E.
    - destruct (run_last w s R E) as (s1 & I & E1 & X). pose proof (G s1 I E1) as G1.
      destruct X; unfold At in I; cbn [c_ph c_rq c_ls c_tr is_end] in *; try discriminate E;
        try (split; [left; exact G1|exact Logic.I]).
      + split; [|exact Logic.I]. right. destruct I as (? & ? & _ & _ & _ & _ & ->). reflexivity.
      + split; [|exact Logic.I]. destruct I as (? & ? & _ & _ & _ & -> & ->). left. eexists. reflexivity.
      + split; [|exact Logic.I]. destruct I as (? & ? & ? & _ & ->). left. exists [CaPrh; CaClose]. rewrite before_snoc. reflexivity.
      + split; [|exact Logic.I]. destruct I as (? & ? & ? & ? & _ & _ & ->). left. exists [CaClose]. rewrite <- app_assoc. reflexivity.
      + destruct I as (_ & ->).
        assert (T : (before ls ++ [CaPrh]) ++ [CaClose] = before ls ++ [CaPrh; CaClose]) by (rewrite <- app_assoc; reflexivity). rewrite T.
        split; [left; exists []; rewrite app_nil_r; reflexivity|]. destruct (body_of q h k) as [| | | | | | |[]]; reflexivity || exact Logic.I.
      + destruct I as (? & ? & _ & _ & _ & _ & ->). split; [left; exists []; rewrite app_nil_r; reflexivity|reflexivity].
      + destruct I as (? & ? & _ & _ & _ & ->). split; [left; exists []; rewrite app_nil_r; reflexivity|reflexivity].
    - destruct R as (w1 & q0 & F & St & _). destruct (G s (at_star _ _ St (at_start w1 q0 F)) E) as [r0 G1]. split; [left; exists r0; exact G1|].
      destruct (c_ph s); try exact Logic.I. discriminate E.
  Qed.
End Inv.

(** ** The loops on the stream *)

Lemma stream_eq W1 m1 m2 z D1 D2 : 0 <= D1 <= blen W1 -> D1 <= D2 <= blen (W1 ++ m1) ->
  firstn (Z.to_nat D1) W1 ++ firstn (Z.to_nat (D2 - D1)) (skipn (Z.to_nat D1) (W1 ++ m1)) ++ skipn (Z.to_nat D2) ((W1 ++ m1) ++ m2) ++ z = ((W1 ++ m1) ++ m2) ++ z.
Proof.
  intros A B. rewrite <- (PL.firstn_app_le (Z.to_nat D1) W1 m1) by (unfold blen in A; lia).
  rewrite <- (app_assoc (W1 ++ m1) m2 z). assert (Bx : D1 <= blen (W1 ++ m1)) by lia. generalize dependent (W1 ++ m1). intros X B Bx.
  assert (E : X = firstn (Z.to_nat D1) X ++ firstn (Z.to_nat (D2 - D1)) (skipn (Z.to_nat D1) X) ++ skipn (Z.to_nat D2) X).
  { replace (skipn (Z.to_nat D2) X) with (skipn (Z.to_nat (D2 - D1)) (skipn (Z.to_nat D1) X)) by (rewrite skipn_plus by lia; do 2 f_equal; lia).
    rewrite firstn_skipn, firstn_skipn. reflexivity. }
  rewrite (skipn_app_z D2 X m2) by lia. transitivity ((firstn (Z.to_nat D1) X ++ firstn (Z.to_nat (D2 - D1)) (skipn (Z.to_nat D1) X) ++ skipn (Z.to_nat D2) X) ++ m2 ++ z).
  - rewrite !app_assoc. reflexivity.
  - rewrite <- E. reflexivity.
Qed.

(** The header loop on the stream, as [WRun] has it. *)
Lemma loop_stream c k ver h : Line c k ver -> HSC.HStar (head_of c k) h ->
  HSC.HStar (head_start c k) (from (CL.c_d c) h) /\ HSC.hbuf (from (CL.c_d c) h) = HSC.hbuf h /\
  0 <= CL.c_d c <= blen (CL.c_w c) /\ CL.c_d c <= HSC.h_d h <= blen (HSC.h_w h) /\ HI h /\ (exists m1, HSC.h_w h = CL.c_w c ++ m1) /\
  (forall m2 z, stream c (from (CL.c_d c) h) (skipn (Z.to_nat (HSC.h_d h)) (HSC.h_w h ++ m2)) z = (HSC.h_w h ++ m2) ++ z).
Proof.
  intros L St. destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & _ & D & K0).
  destruct (from_star (CL.c_d c) _ _ St) as (S1 & D1 & I & m1 & E); [cbn [head_of HSC.h_d]; lia|exact (hi_start c k D K0)|].
  rewrite from_start in S1. split; [exact S1|]. split; [apply from_buf; lia|]. split; [exact D|]. split; [split; [exact D1|apply I]|]. split; [exact I|].
  split; [exists m1; exact E|]. intros m2 z. assert (D2 : CL.c_d c <= HSC.h_d h <= blen (HSC.h_w h)) by (split; [exact D1|apply I]).
  unfold stream, from. cbn [HSC.h_w HSC.h_d]. rewrite E in *. exact (stream_eq (CL.c_w c) m1 m2 z (CL.c_d c) (HSC.h_d h) D D2).
Qed.

Lemma bodyL_star D c c' : BSC.LStarB c c' -> 0 <= D <= BSC.l_d c -> LI c ->
  BSC.LStarB (fromL D c) (fromL D c') /\ D <= BSC.l_d c' /\ LI c' /\ exists more, BSC.l_w c' = BSC.l_w c ++ more.
Proof.
  induction 1 as [c|c c1 c2 X _ IH]; intros HD0 I; [split; [constructor|]; split; [lia|]; split; [exact I|]; exists []; rewrite app_nil_r; reflexivity|].
  destruct (fromL_step D c c1 HD0 I X) as (Y & L1 & I1 & m1 & E1). destruct (IH (conj (proj1 HD0) L1) I1) as (Z1 & L2 & I2 & m2 & E2).
  split; [econstructor; eassumption|]. split; [exact L2|]. split; [exact I2|]. exists (m1 ++ m2). rewrite E2, E1, app_assoc. reflexivity.
Qed.
Lemma bodyK_star D c c' : BSC.KStar c c' -> 0 <= D <= BSC.k_d c -> KI c ->
  BSC.KStar (fromK D c) (fromK D c') /\ D <= BSC.k_d c' /\ KI c' /\ exists more, BSC.k_w c' = BSC.k_w c ++ more.
Proof.
  induction 1 as [c|c c1 c2 X _ IH]; intros HD0 I; [split; [constructor|]; split; [lia|]; split; [exact I|]; exists []; rewrite app_nil_r; reflexivity|].
  destruct (fromK_step D c c1 HD0 I X) as (Y & L1 & I1 & m1 & E1). destruct (IH (conj (proj1 HD0) L1) I1) as (Z1 & L2 & I2 & m2 & E2).
  split; [econstructor; eassumption|]. split; [exact L2|]. split; [exact I2|]. exists (m1 ++ m2). rewrite E2, E1, app_assoc. reflexivity.
Qed.

(** The empty line ends inside the buffer. *)
Lemma empty_in h kh m : HI h -> head_call h = HD.OHDone kh m -> 0 <= kh + 1 <= blen (HSC.hbuf h).
Proof. intros I E. pose proof (head_call_run h I) as R. rewrite E in R. destruct I as (_ & P0 & _). lia. Qed.

Lemma heading_hi V Call Disp c k ver h q ls : Heading V Call Disp c k ver h q ls -> HI h.
Proof. intros [L _ _ St _ _ _]. exact (proj1 (proj2 (proj2 (proj2 (proj2 (loop_stream c k ver h L St)))))). Qed.

(** ** IV86, IV88: what the header processing and the close decision read *)

Section Sources.
  Variable on : S.guard -> bool.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.
  Hypothesis HC : HandlerContracts on Call Disp.

  Local Abbreviation Run := (CallerRun C V Call Disp PCall KR).

  (** What a request holds after the header loop: the parser's fields of
      the line on the stream, and the handlers' fields as the function of
      the lines stored. *)
  Lemma heading_fields c k ver h q ls z : Heading V Call Disp c k ver h q ls -> let w := CL.c_w c ++ z in
    RL.r_version (pl w) = Some ver /\ Q.rq_ver q = ver /\ Q.rq_method q = RL.s_method (RL.r_st (pl w)) /\
    lines_fun on ls S.hst0 = Some (Q.rq_hin q) /\ Q.rq_cl q = -1 /\ Q.rq_ch q = 0 /\ Q.rq_ka q = -1 /\ Q.rq_keep q = 0.
  Proof.
    intros [L _ _ _ _ Ls Eq] w. destruct (line_continuity c k ver z L) as (_ & Vr & _ & E & _).
    split; [exact Vr|]. split; [rewrite Eq; reflexivity|]. split; [rewrite Eq; unfold Q.rq_method; cbn [Q.rq_p]; rewrite E; reflexivity|].
    split; [symmetry; exact (lines_are_fun on Call Disp HC _ _ _ Ls)|]. rewrite Eq. auto.
  Qed.

  (** IV86: when the empty line was read, the request holds what
      [ngx_http_process_request_header] is called on: version and method
      of the line in the stream, the fields of the lines stored,
      [content_length_n], [keep_alive_n] and [chunked] as a new request has
      them.  A record of the call is fixed by it, but for the two answers
      of the configuration. *)
  Theorem prh_input w s h k : Run w s -> c_ph s = PPrh h k ->
    let q := c_rq s in
    RL.r_version (pl w) = Some (Q.rq_ver q) /\ 1000 <= Q.rq_ver q /\ Q.rq_method q = RL.s_method (RL.r_st (pl w)) /\
    c_ls s = HSC.h_fs h /\ lines_fun on (c_ls s) S.hst0 = Some (Q.rq_hin q) /\ Q.rq_cl q = -1 /\ Q.rq_ch q = 0 /\ Q.rq_ka q = -1 /\
    forall x, Q.Rec q x -> x = rec_of q (P.in_vs_ok x) (P.in_allow_connect x).
  Proof.
    intros (w1 & q0 & F & St & z & Ew) E q. pose proof (at_star _ _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ w1 q0 F)) as I.
    destruct s as [p q' ls tr]. cbn [c_ph c_rq c_ls c_tr] in *. subst p. unfold At in I. cbn [c_ph c_rq c_ls c_tr got] in I, Ew. destruct I as (c & k1 & ver & m & Hg & _).
    destruct (loop_stream c k1 ver h (hg_line _ _ _ _ _ _ _ _ _ Hg) (hg_loop _ _ _ _ _ _ _ _ _ Hg)) as (_ & _ & _ & _ & _ & (m1 & Em) & _).
    rewrite Em, <- app_assoc in Ew. rewrite Ew. destruct (heading_fields c k1 ver h q' ls (m1 ++ z) Hg) as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & _).
    subst q. rewrite A2. split; [exact A1|]. split; [exact (hg_ver _ _ _ _ _ _ _ _ _ Hg)|]. split; [exact A3|]. split; [exact (hg_ls _ _ _ _ _ _ _ _ _ Hg)|].
    split; [exact A4|]. split; [exact A5|]. split; [exact A6|]. split; [exact A7|]. intros x R. exact (rec_det _ _ R).
  Qed.

  (** IV88: [ngx_http_handler] is called on the method and version of the
      line in the stream, the [connection_type] of the lines stored, and
      [r->keepalive] of a new request; after an accepted request
      [r->keepalive] is its decision on them. *)
  Theorem close_source w s W pos out : KeepaliveOf KR -> Run w s -> c_ph s = PEnd (EAcc W pos out) ->
    exists ver hin, RL.r_version (pl w) = Some ver /\ lines_fun on (c_ls s) S.hst0 = Some hin /\
      Q.rq_keep (c_rq s) = K.handler_keepalive (K.mkKaIn (RL.s_method (RL.r_st (pl w))) (S.ctype hin) ver 0).
  Proof.
    intros HK R E.
    assert (G : forall h kh q4 r ls m z', Headed C V Call Disp PCall h kh q4 ls -> KR (Q.ka_of q4) r -> w = (HSC.h_w h ++ m) ++ z' ->
      exists ver hin, RL.r_version (pl w) = Some ver /\ lines_fun on ls S.hst0 = Some hin /\
        r = K.handler_keepalive (K.mkKaIn (RL.s_method (RL.r_st (pl w))) (S.ctype hin) ver 0)).
    { intros h kh q4 r ls m z' (c & k & ver & m0 & q3 & o & Hg & _ & (x & _ & _ & _ & ->) & _) Kr Ew.
      destruct (loop_stream c k ver h (hg_line _ _ _ _ _ _ _ _ _ Hg) (hg_loop _ _ _ _ _ _ _ _ _ Hg)) as (_ & _ & _ & _ & _ & (m1 & Em) & _).
      rewrite Em, <- !app_assoc in Ew. rewrite Ew. destruct (heading_fields c k ver h q3 ls (m1 ++ m ++ z') Hg) as (A1 & A2 & A3 & A4 & _ & _ & _ & A8).
      exists ver, (Q.rq_hin q3). split; [exact A1|]. split; [exact A4|]. rewrite (HK _ _ Kr). unfold Q.ka_of. cbn [Q.with_prh Q.rq_hin Q.rq_ver Q.rq_keep].
      rewrite A2, A8, <- A3. reflexivity. }
    pose proof R as (_ & _ & _ & _ & z & Ew). assert (E0 : is_end (c_ph s) = true) by (rewrite E; reflexivity).
    destruct (run_last _ _ _ _ _ _ w s R E0) as (s1 & I & E1 & X). rewrite E in Ew.
    destruct X; cbn [c_ph] in E; try discriminate E; unfold At in I; cbn [c_ph c_rq c_ls c_tr got] in I, Ew |- *.
    - destruct I as (Hd & _). apply (G h k q r ls [] z Hd H). rewrite app_nil_r. revert E Ew. unfold body_of. destruct (Q.rq_ch q =? 1); [discriminate|]. destruct (Q.rq_cl q <? 0); [|discriminate].
      injection 1 as <- _ _. exact (fun e => e).
    - injection E as <- _ _. destruct I as (h & kh & (q4 & r & Hd & Kr & ->) & _ & _ & Sb & _).
      assert (Gr : exists m, BSC.l_w c = HSC.h_w h ++ m).
      { clear -Sb. remember (BSC.LC _ _ _ _ _) as c0 eqn:E. replace (HSC.h_w h) with (BSC.l_w c0) by (rewrite E; reflexivity). clear E.
        induction Sb as [c|c c1 c2 X _ (m2 & IH)]; [exists []; rewrite app_nil_r; reflexivity|]. rewrite IH. destruct X; cbn [BSC.l_w]; [exists (more ++ m2); rewrite app_assoc; reflexivity|exists m2; reflexivity|exists m2; reflexivity]. }
      destruct Gr as (m & Em). rewrite Em in Ew. exact (G h kh q4 r ls m z Hd Kr Ew).
    - injection E as <- _ _. destruct I as (h & kh & (q4 & r & Hd & Kr & ->) & _ & Sb & _).
      assert (Gr : exists m, BSC.k_w c = HSC.h_w h ++ m).
      { clear -Sb. remember (BSC.KC _ _ _ _ _ _) as c0 eqn:E. replace (HSC.h_w h) with (BSC.k_w c0) by (rewrite E; reflexivity). clear E.
        induction Sb as [c|c c1 c2 X _ (m2 & IH)]; [exists []; rewrite app_nil_r; reflexivity|]. rewrite IH. destruct X; cbn [BSC.k_w]; [exists (more ++ m2); rewrite app_assoc; reflexivity| | | |]; exists m2; reflexivity. }
      destruct Gr as (m & Em). rewrite Em in Ew. exact (G h kh q4 r ls m z Hd Kr Ew).
  Qed.

  (** IV87: where the body comes from.  It starts in the stream at the
      byte after the empty line, [p0].  Without a body the next request
      starts there; with a length [n] the body is the [n] bytes from
      there; chunked, the body filter ran from there, and stopped behind
      it, inside what was read. *)
  Definition LenAt (w : list Z) (p0 n : Z) (c : BSC.lcfg) : Prop :=
    LI c /\ p0 <= BSC.l_d c + BSC.l_p c /\ 0 <= BSC.l_rest c /\ BSC.l_rest c = n - (BSC.l_d c + BSC.l_p c - p0) /\
    BSC.l_out c = PL.seg (BSC.l_w c) p0 (BSC.l_d c + BSC.l_p c).

  Lemma len_step w p0 n c c' : 0 <= p0 -> LenAt w p0 n c -> BSC.LStep c c' -> LenAt w p0 n c'.
  Proof.
    intros P0 (I & A & B & E & O) X. pose proof I as (D & Pp). pose proof (fromL_step 0 c c' ltac:(lia) I X) as (_ & _ & I' & _).
    assert (Lb : blen (BSC.lbuf c) = blen (BSC.l_w c) - BSC.l_d c) by (apply blen_skip; exact D).
    split; [exact I'|]. destruct X as [c more|c t R T|c Pf]; cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out].
    - split; [exact A|]. split; [exact B|]. split; [exact E|]. rewrite O. apply PL.seg_prefix; [lia|change PL.blen with blen; lia|rewrite blen_app; pose proof (blen_pos more); lia|].
      symmetry. apply PL.firstn_app_le. unfold blen in *. lia.
    - split; [lia|]. split; [lia|]. split; [lia|]. rewrite O. unfold BSC.lbuf. change BSC.seg with PL.seg. rewrite CL.seg_skipn by lia.
      replace (BSC.l_d c + (BSC.l_p c + t)) with (BSC.l_d c + BSC.l_p c + t) by lia. symmetry. apply CL.seg_split; lia.
    - rewrite Z.add_0_r. auto.
  Qed.

  Theorem body_source w s W pos out : Run w s -> c_ph s = PEnd (EAcc W pos out) ->
    exists p0, 0 <= p0 <= pos /\ pos <= blen W /\
      (exists h k m, head_call h = HD.OHDone k m /\ c_ls s = HSC.h_fs h /\ p0 = HSC.h_d h + (k + 1) /\ exists r, W = HSC.h_w h ++ r) /\
      match bdec_of (Q.rq_cl (c_rq s)) (Q.rq_ch (c_rq s)) with
      | BdNone => out = [] /\ pos = p0
      | BdLength n => out = PL.seg w p0 (p0 + n) /\ pos = p0 + n
      | BdChunked => p0 < pos
      end.
  Proof.
    intros R E. pose proof R as (_ & _ & _ & _ & z & Ew). assert (E0 : is_end (c_ph s) = true) by (rewrite E; reflexivity).
    destruct (run_last _ _ _ _ _ _ w s R E0) as (s1 & I & E1 & X). rewrite E in Ew.
    destruct X; cbn [c_ph] in E; try discriminate E; unfold At in I; cbn [c_ph c_rq c_ls c_tr got] in I, Ew |- *.
    - destruct I as ((c & k1 & ver & m & q3 & o & Hg & Dl & _) & _). revert E. unfold body_of, bdec_of, with_keep. cbn [Q.rq_ch Q.rq_cl].
      destruct (Q.rq_ch q =? 1); [discriminate|]. destruct (Q.rq_cl q <? 0); [|discriminate]. injection 1 as <- <- <-.
      pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek. destruct Hi as (D & _).
      assert (Lb : blen (HSC.hbuf h) = blen (HSC.h_w h) - HSC.h_d h) by (apply blen_skip; exact D).
      exists (HSC.h_d h + (k + 1)). split; [lia|]. split; [lia|]. split; [|auto]. exists h, k, m. split; [exact Dl|]. split; [exact (hg_ls _ _ _ _ _ _ _ _ _ Hg)|]. split; [reflexivity|]. exists []. rewrite app_nil_r. reflexivity.
    - injection E as <- <- <-. destruct I as (h & kh & (q4 & r & (c1 & k1 & ver & m & q3 & o & Hg & Dl & _) & _ & ->) & Ch & Cl & Sb & _).
      pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek. destruct Hi as (D & _).
      assert (I0 : LenAt w (HSC.h_d h + (kh + 1)) (Q.rq_cl q4) (BSC.LC (HSC.h_w h) (HSC.h_d h) (kh + 1) (Q.rq_cl q4) [])).
      { split; [split; [exact D|exact Ek]|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out with_keep Q.rq_cl] in *. split; [lia|]. split; [exact Cl|]. split; [lia|]. unfold PL.seg. rewrite Z.sub_diag. reflexivity. }
      cbn [with_keep Q.rq_cl Q.rq_ch] in *.
      assert (G : LenAt w (HSC.h_d h + (kh + 1)) (Q.rq_cl q4) c /\ exists r, BSC.l_w c = HSC.h_w h ++ r).
      { split; [clear -Sb I0 D Ek; induction Sb as [c|c c1 c2 X _ IH]; [exact I0|]; apply IH; apply (len_step _ _ _ c); [lia|exact I0|exact X]|].
        destruct (bodyL_star 0 _ _ Sb) as (_ & _ & _ & r0 & Er); [cbn; lia|split; [exact D|exact Ek]|]. exists r0. exact Er. }
      destruct G as ((I2 & A & _ & Er & O) & Gr). destruct I2 as (D2 & P2).
      assert (Lb : blen (BSC.lbuf c) = blen (BSC.l_w c) - BSC.l_d c) by (apply blen_skip; exact D2).
      exists (HSC.h_d h + (kh + 1)). split; [lia|]. split; [lia|]. split; [exists h, kh, m; split; [exact Dl|]; split; [exact (hg_ls _ _ _ _ _ _ _ _ _ Hg)|]; split; [reflexivity|exact Gr]|].
      unfold bdec_of. rewrite (proj2 (Z.eqb_neq _ _) Ch), (proj2 (Z.ltb_ge _ _) Cl). split; [|lia].
      rewrite O. replace (HSC.h_d h + (kh + 1) + Q.rq_cl q4) with (BSC.l_d c + BSC.l_p c) by lia. rewrite Ew.
      apply PL.seg_prefix; [lia|change PL.blen with blen; lia|rewrite blen_app; pose proof (blen_pos z); lia|]. symmetry. apply PL.firstn_app_le. unfold blen in *. lia.
    - injection E as <- <- <-. destruct I as (h & kh & (q4 & r & (c1 & k1 & ver & m & q3 & o & Hg & Dl & _) & _ & ->) & Ch & Sb & _).
      pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek. destruct Hi as (D & _).
      cbn [with_keep Q.rq_cl Q.rq_ch] in *.
      assert (Mn : HSC.h_d h + (kh + 1) <= BSC.k_d c + BSC.k_p c /\ KI c /\ exists r, BSC.k_w c = HSC.h_w h ++ r).
      { destruct (bodyK_star 0 _ _ Sb) as (_ & _ & I2 & r0 & Er); [cbn; lia|split; [exact D|exact Ek]|]. split; [|split; [exact I2|exists r0; exact Er]].
        assert (G : forall c c', BSC.KStar c c' -> BSC.k_d c + BSC.k_p c <= BSC.k_d c' + BSC.k_p c').
        { clear. induction 1 as [c|c c1 c2 X _ IH]; [lia|]. destruct X as [c more|c k q1 sz1 A|c k q1 sz1 A|c t Q R T|c Pf]; cbn [BSC.k_d BSC.k_p] in IH; try lia;
            pose proof (chunk_pos _ _ _ _ _ _ _ _ _ A); lia. }
        exact (G _ _ Sb). }
      destruct Mn as (Mn & (D2 & P2) & Gr). unfold BSC.kcall in H. pose proof (chunk_done_pos _ _ _ _ _ _ _ H) as Kb. rewrite length_skipn in Kb.
      assert (Lb : blen (BSC.kbuf c) = blen (BSC.k_w c) - BSC.k_d c) by (apply blen_skip; exact D2). unfold blen in Kb, Lb, P2, D2 |- *.
      exists (HSC.h_d h + (kh + 1)). split; [lia|]. split; [lia|]. split; [exists h, kh, m; split; [exact Dl|]; split; [exact (hg_ls _ _ _ _ _ _ _ _ _ Hg)|]; split; [reflexivity|exact Gr]|].
      unfold bdec_of. rewrite Ch, Z.eqb_refl. lia.
  Qed.
End Sources.

(** ** IV90: no answer of a parser is left out *)

(** The request-line parser: NGX_AGAIN, or NGX_OK with the end of the line
    and a version, or an error code. *)
Theorem line_cases c : RL.r_rc (line_call c) = RL.NGX_AGAIN \/
  (RL.r_rc (line_call c) = RL.NGX_OK /\ exists k ver, RL.r_pos (line_call c) = Some k /\ RL.r_version (line_call c) = Some ver) \/
  (RL.r_rc (line_call c) <> RL.NGX_AGAIN /\ RL.r_rc (line_call c) <> RL.NGX_OK).
Proof.
  unfold line_call, RL.parse. destruct (RL.run _ _ _ _) as [k s|k s|rc s] eqn:E; cbn [RL.finish RL.r_rc RL.r_pos RL.r_version].
  - left. reflexivity.
  - right. destruct (_ && _)%bool; [right; split; discriminate|left; split; [reflexivity|]; do 2 eexists; split; reflexivity].
  - right. right. apply RL.run_err_rc in E. unfold RL.NGX_AGAIN, RL.NGX_OK. lia.
Qed.

(** The header-line parser, in the loop: a line that ends has its name,
    its value and [invalid_header] set, so it is one stored line or a
    skipped one. *)
Theorem head_cases h : HI h ->
  (exists m, head_call h = HD.OAgain m) \/ (exists m, head_call h = HD.OInval m) \/ (exists k m, head_call h = HD.OHDone k m) \/
  (exists k m, head_call h = HD.ODone k m /\ HSC.Fields m /\ (HSC.field (HSC.hbuf h) m = [] \/ exists l, HSC.field (HSC.hbuf h) m = [l])).
Proof.
  intros I. pose proof (head_call_run h I) as R. destruct (head_call h) as [m|k m|k m|m] eqn:E; [left; eauto| |right; right; left; eauto|right; left; eauto].
  right. right. right. exists k, m. split; [reflexivity|]. destruct R as [_ F]. split; [exact (HSC.FieldsIn_Fields _ _ _ F)|].
  unfold HSC.field. destruct (HD.hns m), (HD.hne m), (HD.hvs m), (HD.hve m), (HD.inv m) as [v|]; auto. destruct (v =? 0); eauto.
Qed.

(** The chunk parser: NGX_AGAIN, NGX_OK at data, the end, or an error. *)
Theorem chunk_cases c : (exists k q sz, BSC.kcall c = BC.OEnd BC.NGX_AGAIN k q sz) \/ (exists k q sz, BSC.kcall c = BC.OEnd BC.NGX_OK k q sz) \/
  (exists k sz, BSC.kcall c = BC.ODone k sz) \/ (exists sz, BSC.kcall c = BC.OInval sz).
Proof.
  destruct (BSC.kcall c) as [rc k q sz|k sz|sz] eqn:E; [|right; right; left; do 2 eexists; reflexivity|right; right; right; eexists; reflexivity]. destruct (chunk_rc _ _ _ _ _ _ _ _ _ E) as [-> | ->]; [left|right; left]; do 3 eexists; reflexivity.
Qed.

Section Progress.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.

  (** The callee that comes next answers. *)
  Definition Answers (s : cst) : Prop :=
    let q := c_rq s in
    match c_ph s with
    | PHost _ _ => exists b, HK.HostP V (Q.rq_line q) (Q.rq_p q) b
    | PHead h => forall k m l, head_call h = HD.ODone k m -> HSC.field (HSC.hbuf h) m = [l] -> exists o, S.Handle1 Call Disp l (Q.rq_hin q) o
    | PPrh _ _ => exists x o, Q.Rec q x /\ Q.Env C x /\ PCall x o
    | PClose _ _ => exists r, KR (Q.ka_of q) r
    | _ => True
    end.

  (** Without a read and without being cut off, a caller that is not done
      goes on, or waits for the bytes of a body with a length. *)
  Theorem caller_progress w s : CallerRun C V Call Disp PCall KR w s -> is_end (c_ph s) = false -> Answers s ->
    (exists c, c_ph s = PLen c /\ 0 < BSC.l_rest c /\ BSC.l_p c = blen (BSC.lbuf c)) \/
    exists s', CStep C V Call Disp PCall KR s s' /\ got (c_ph s') = got (c_ph s) /\ match c_ph s' with PEnd (EEarly _ _) => False | _ => True end.
  Proof.
    intros (w1 & q0 & F & St & _) E A. pose proof (at_star _ _ _ _ _ _ _ _ St (at_start C V Call Disp PCall KR w1 q0 F)) as I. clear St F.
    destruct s as [p q ls tr]. unfold Answers in A. unfold At in I. cbn [c_ph c_rq c_ls c_tr] in *.
    destruct p as [c|c k|h|h k|h k|c|c|e]; try discriminate E.
    - right. destruct (line_cases c) as [Rc|[(Rc & k & ver & Ps & Vr)|[N1 N2]]].
      + eexists. split; [apply SLine; exact (CL.LAgain c Rc)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SLineOk _ _ _ _ _ _ c k ver q ls tr Rc Ps Vr)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SLineErr _ _ _ _ _ _ c q ls tr N1 N2)|]. split; [reflexivity|exact Logic.I].
    - right. destruct A as [[|] H]; [destruct (Z_lt_ge_dec (Q.rq_ver q) 1000) as [W|W]|].
      + eexists. split; [exact (SHost09 _ _ _ _ _ _ c k q 0 ls tr H W)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SHostOk _ _ _ _ _ _ c k q 0 ls tr H (Z.ge_le _ _ W))|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SHostNo _ _ _ _ _ _ c k q ls tr H)|]. split; [reflexivity|exact Logic.I].
    - right. destruct I as (c & k & ver & Hg & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi.
      destruct (head_cases h Hi) as [(m & H)|[(m & H)|[(k0 & m & H)|(k0 & m & H & Fm & [Ef|(l & Ef)])]]].
      + eexists. split; [apply SHead; [exact (HSC.HAgain h m H)|reflexivity]|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SInval _ _ _ _ _ _ h m q ls tr H)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SEmpty _ _ _ _ _ _ h k0 m q ls tr H)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SSkip _ _ _ _ _ _ h k0 m q ls tr H Fm Ef)|]. split; [reflexivity|exact Logic.I].
      + destruct (A k0 m l H Ef) as [[x|] Hd]; eexists; (split; [first [exact (SStore _ _ _ _ _ _ h k0 m l x 0 q ls tr H Fm Ef Hd)|exact (SRefuse _ _ _ _ _ _ h k0 m l q ls tr H Fm Ef Hd)]|]; split; [reflexivity|exact Logic.I]).
    - right. destruct A as (x & o & A1 & A2 & A3). destruct (Z.eq_dec (P.out_ret o) P.NGX_OK) as [N|N]; eexists;
        (split; [first [exact (SPrhOk _ _ _ _ _ _ h k q x o ls tr A1 A2 A3 N)|exact (SPrhNo _ _ _ _ _ _ h k q x o ls tr A1 A2 A3 N)]|]; split; [reflexivity|exact Logic.I]).
    - right. destruct A as [r H]. eexists. split; [exact (SClose _ _ _ _ _ _ h k q r ls tr H)|]. cbn [c_ph]. unfold body_of.
      destruct (Q.rq_ch q =? 1); [split; [reflexivity|exact Logic.I]|]. destruct (Q.rq_cl q <? 0); split; try reflexivity; exact Logic.I.
    - destruct I as (h & kh & (q4 & r & (c1 & k1 & ver & m & q3 & o & Hg & Dl & _) & _ & Eq) & _ & Cl & Sb & _).
      pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek. destruct Hi as (D & _).
      destruct (bodyL_star 0 _ _ Sb) as (_ & _ & (_ & P2) & _); [cbn; lia|split; [exact D|exact Ek]|].
      assert (R0 : 0 <= BSC.l_rest c).
      { clear -Sb Cl. remember (BSC.LC _ _ _ _ _) as c0 eqn:E. assert (R : 0 <= BSC.l_rest c0) by (rewrite E; exact Cl). clear E Cl.
        induction Sb as [c|c c1 c2 X _ IH]; [exact R|]. apply IH. destruct X; cbn [BSC.l_rest]; lia. }
      destruct (Z.eq_dec (BSC.l_rest c) 0) as [N|N]; [right; eexists; split; [exact (SLenEnd _ _ _ _ _ _ c q ls tr N)|]; split; [reflexivity|exact Logic.I]|].
      destruct (Z.eq_dec (BSC.l_p c) (blen (BSC.lbuf c))) as [Pf|Pf]; [left; exists c; split; [reflexivity|]; split; [lia|exact Pf]|].
      right. eexists. split; [apply SLen; apply (BSC.LTake c 1); [lia|change (BSC.blen (BSC.lbuf c)) with (blen (BSC.lbuf c)); lia]|]. split; [reflexivity|exact Logic.I].
    - right. destruct (chunk_cases c) as [(k & q1 & sz & H)|[(k & q1 & sz & H)|[(k & sz & H)|(sz & H)]]].
      + eexists. split; [apply SChunk; exact (BSC.KAgain c _ _ _ H)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [apply SChunk; exact (BSC.KData c _ _ _ H)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SChunkEnd _ _ _ _ _ _ c k sz q ls tr H)|]. split; [reflexivity|exact Logic.I].
      + eexists. split; [exact (SChunkBad _ _ _ _ _ _ c sz q ls tr H)|]. split; [reflexivity|exact Logic.I].
  Qed.
End Progress.

(** ** IV-F20: where a request can end with no result *)

(** The return code of a call of the loop is the one of a call on all the
    bytes read, NGX_AGAIN included ([CL.line_stream] has the other codes). *)
Lemma line_rc_stream c : CL.Inv 0 c -> RL.r_rc (line_call c) = RL.r_rc (pl (CL.c_w c)).
Proof.
  intros I. destruct (Z.eq_dec (RL.r_rc (line_call c)) RL.NGX_AGAIN) as [Rc|Na]; [|exact (proj1 (CL.line_stream 0 c I Na))].
  pose proof I as (D & Rr & Ho & y & B). pose proof (CL.reach_bound _ _ _ _ _ Rr) as (P1 & P2).
  revert Rc. unfold line_call. rewrite (CL.line_buffer 0 c I). unfold RL.parse.
  assert (Es : skipn (Z.to_nat (CL.c_p0 c)) (CL.cbuf c) = skipn (Z.to_nat (CL.c_d c + CL.c_p0 c)) (CL.c_w c)) by (unfold CL.cbuf; apply CL.skipn_skipn_z; lia).
  rewrite Es. intros Rc.
  assert (Eo : skipn (Z.to_nat 0) (CL.c_w c) = PL.seg (CL.c_w c) 0 (CL.c_d c + CL.c_p0 c) ++ skipn (Z.to_nat (CL.c_d c + CL.c_p0 c)) (CL.c_w c))
    by (apply PL.skipn_seg; change PL.blen with blen in *; pose proof (blen_skip (CL.c_d c) (CL.c_w c) D); unfold CL.cbuf in P2; lia).
  rewrite Eo, RL.run_app. rewrite B.
  destruct (skipn (Z.to_nat (CL.c_d c + CL.c_p0 c)) (CL.c_w c)) as [|b l]; [exact Rc|]. rewrite Rc. symmetry. rewrite <- Rc.
  rewrite (MV.run_start_any _ _ _ (CL.c_x c) (MV.pshift (CL.c_d c) y)) by discriminate.
  unfold CL.cbuf. rewrite CL.run_stream by lia. symmetry. apply CL.finish_shift_rc.
Qed.

Section Cut.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.
  Local Abbreviation Run := (CallerRun C V Call Disp PCall KR).

  Theorem cut_where w s W y : Run w s -> c_ph s = PEnd (EEarly W y) ->
    exists s1, At C V Call Disp PCall KR s1 /\ may_cut (c_ph s1) y /\ W = got (c_ph s1) /\ c_rq s1 = c_rq s /\ c_ls s1 = c_ls s /\ c_tr s1 = c_tr s.
  Proof.
    intros R E. destruct (run_last _ _ _ _ _ _ w s R) as (s1 & I & _ & X); [rewrite E; reflexivity|]. exists s1. split; [exact I|].
    destruct X; cbn [c_ph c_rq c_ls c_tr] in *; try discriminate E.
    - exfalso. revert E. unfold body_of. destruct (_ =? 1); [discriminate|]. destruct (_ <? 0); discriminate.
    - injection E as <- <-. auto 10.
  Qed.

  (** Cut off by a failed read or by the buffers' size before any callee
      was called: the parser has no answer on the bytes that were read.
      So a line that is complete, or that it refuses, does not end so. *)
  Theorem cut_line_waits w s W y : Run w s -> c_ph s = PEnd (EEarly W y) -> c_tr s = [] -> y = CutRead \/ y = CutCap ->
    RL.r_rc (pl W) = RL.NGX_AGAIN.
  Proof.
    intros R E T Y. destruct (cut_where w s W y R E) as (s1 & I & M & -> & _ & _ & T1). rewrite T in T1.
    destruct s1 as [p q ls tr]. unfold At in I. cbn [c_ph c_rq c_ls c_tr] in *. subst tr.
    destruct p as [c|c k|h|h k|h k|c|c|e]; cbn [may_cut] in M; try contradiction.
    - destruct I as ((w1 & St) & _). destruct M as [Rc _]. cbn [got].
      assert (H0 : 0 <= 0 <= blen w1) by (unfold blen; lia).
      rewrite <- (line_rc_stream c (CL.inv_star 0 _ _ (CL.inv_init 0 w1 H0) St)). exact Rc.
    - exfalso. destruct Y as [-> | ->]; intuition discriminate.
    - destruct I as (? & ? & ? & _ & X). discriminate X.
    - destruct I as (? & ? & ? & ? & _ & _ & X). discriminate X.
    - destruct I as (_ & X). exfalso. exact (app_cons_not_nil _ _ _ X).
    - exfalso. destruct Y as [-> | ->]; discriminate M.
    - exfalso. destruct Y as [-> | ->]; discriminate M.
  Qed.
End Cut.

(** ** IV89: the caller refines the runs from bytes *)

(** What a finished caller shows, read from the program's state: the
    result of the callee that ended the request; for an accepted request
    the line through the request's pointers into its buffer, the header
    lines it stored, the fields it holds, [r->keepalive], the body it
    took, and the bytes of [w] it did not consume.  No stage and no
    reference occurs in it. *)
Definition LineShown (q : Q.req) (l : lobs) : Prop :=
  exists f a e, ST.Span (Q.rq_p q) f a e /\ l = lobs_of (Q.rq_line q) (Q.rq_p q) (Q.rq_ver q) (PL.seg (Q.rq_line q) a e).

Definition Agrees (w : list Z) (s : cst) (r : result) : Prop :=
  let q := c_rq s in
  match c_ph s with
  | PEnd (ELine _ rc) => r = RsLine rc
  | PEnd (EHost _) => r = RsHost
  | PEnd (E09 _) => exists l, LineShown q l /\ r = RsAcc09 l
  | PEnd (EHeader _) => r = RsHeader
  | PEnd (EHand _) => r = RsHand
  | PEnd (EPrh _ o) => r = RsPrh (P.finalized_status (filter SpecPrhCall.is_fin (P.out_events o)))
  | PEnd (EAcc _ pos out) => exists l, LineShown q l /\
      r = RsAcc (mkObs l (c_ls s) (Q.first (Q.rq_hin q) "host"%string) (Q.first (Q.rq_hin q) "content_length"%string)
                   (Q.first (Q.rq_hin q) "transfer_encoding"%string) (S.ctype (Q.rq_hin q)) (Q.rq_cl q) (Q.rq_ch q)
                   (bdec_of (Q.rq_cl q) (Q.rq_ch q)) (Q.rq_keep q =? 0)) out (skipn (Z.to_nat pos) w)
  | _ => False
  end.

(** The caller is done, and with a result of the semantics: not cut off
    from outside, and not by a malformed chunked body, which [WRun] has no
    result for. *)
Definition Done (s : cst) : Prop :=
  match c_ph s with PEnd (EEarly _ _ | EBody _) => False | PEnd _ => True | _ => False end.

(** [Done] is a complete request or a refusal, the malformed chunked body
    apart (IV-F20). *)
Theorem done_outcome s : Done s <-> exists e, c_ph s = PEnd e /\ (outcome_of e = OComplete \/ outcome_of e = ORefused) /\ forall W, e <> EBody W.
Proof.
  unfold Done. split.
  - destruct (c_ph s) as [| | | | | | |e]; try contradiction. intros H. exists e. split; [reflexivity|].
    destruct e; try contradiction; (split; [cbn; auto|intros W X; discriminate X]).
  - intros (e & -> & O & N). destruct e as [| | | | | |W| |W []]; try exact Logic.I; [exact (N W eq_refl)|..]; cbn in O; destruct O; discriminate.
Qed.

Section Refine.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable TgtR : list Z -> list Z -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.

  Local Abbreviation WR := (WRun C Q.any_srv V Call Disp PCall TgtR KR).
  Local Abbreviation JR := (Q.JRun C Q.any_srv V Call Disp PCall TgtR KR).

  (** The request [q] of the caller, with the line where it stands in the
      stream: what a run of the stages on [w] holds at that point. *)
  Definition on_stream (w : list Z) (q : Q.req) : Q.req :=
    Q.mkReq w (RL.r_st (pl w)) (Q.rq_ver q) (Q.rq_srv q) (Q.rq_hin q) (Q.rq_cl q) (Q.rq_ch q) (Q.rq_ka q) (Q.rq_keep q).

  Section Stream.
  Variables (c : CL.cfg) (k ver : Z) (z : list Z).
  Local Abbreviation w := (CL.c_w c ++ z).
  Hypothesis B : Forall ST.isb w.
  Hypothesis L : Line c k ver.
  Definition q1 : Q.req := Q.with_line fresh_req w (RL.r_st (pl w)) ver.

  Lemma fresh_req_ok : Q.Fresh fresh_req.
  Proof. split; reflexivity. Qed.

  Lemma line_step : Q.LineStep w fresh_req q1.
  Proof. destruct (line_continuity c k ver z L) as (E1 & E2 & _). exists ver. auto. Qed.

  Lemma host_done n b : HK.HostP V (CL.cbuf c) (RL.r_st (line_call c)) b ->
    Q.HostStep Q.any_srv V q1 (if b then Some (Q.with_srv q1 n) else None).
  Proof. intros H. exists b, n. split; [exact (host_continuity c k ver z L V b H)|]. split; [intros _; exact Logic.I|reflexivity]. Qed.

  Lemma head_step ls h n : S.Lines Call Disp ls S.hst0 h ->
    Q.HeadStep Q.any_srv Call Disp ls (Q.with_srv q1 n) (option_map (fun h => Q.with_srv (Q.with_hin (Q.with_srv q1 n) h) n) h).
  Proof. intros H. exists h, n. split; [exact H|]. split; [intros ? _; exact Logic.I|reflexivity]. Qed.

  Lemma shown q t : Q.rq_line q = CL.cbuf c -> Q.rq_p q = RL.r_st (line_call c) -> Q.rq_ver q = ver -> (exists t', TgtR w t') -> TargetMarks TgtR ->
    (exists f a e, ST.Span (Q.rq_p q) f a e /\ t = PL.seg (Q.rq_line q) a e) -> TgtR w t /\ LineShown q (lobs_of w (RL.r_st (pl w)) ver t).
  Proof.
    intros E1 E2 E3 [t' T] M (f & a & e & Sp & ->). rewrite E1. rewrite E2 in Sp.
    pose proof (proj2 (target_continuity c k ver z B L) f a e Sp) as T1. pose proof (ST.target_det _ _ _ (M _ _ T) T1) as ->. split; [exact T|].
    exists f, a, e. rewrite E1, E2, E3. split; [exact Sp|]. symmetry. exact (lobs_continuity c k ver z B L _).
  Qed.

  Lemma shown_ex q : Q.rq_line q = CL.cbuf c -> Q.rq_p q = RL.r_st (line_call c) -> exists t f a e, ST.Span (Q.rq_p q) f a e /\ t = PL.seg (Q.rq_line q) a e.
  Proof. intros E1 E2. destruct (proj1 (target_continuity c k ver z B L)) as (f & a & e & Sp). rewrite E1, E2. eexists. exists f, a, e. split; [exact Sp|reflexivity]. Qed.

  (** The record of the header processing is the same on both. *)
  Lemma prh_stream q3 o q4 : Q.rq_p q3 = RL.r_st (line_call c) -> Q.PrhStep C PCall q3 o q4 -> Q.PrhStep C PCall (on_stream w q3) o (on_stream w q4).
  Proof.
    intros E (x & R & En & Pc & ->). exists x. split; [|split; [exact En|split; [exact Pc|reflexivity]]]. destruct R as [R1 R2 R3 R4 R5 R6 R7 R8 R9 R10 R11].
    split; try assumption. rewrite R11. unfold Q.rq_method. rewrite E. destruct (line_continuity c k ver z L) as (_ & _ & _ & -> & _). reflexivity.
  Qed.
  End Stream.

  Lemma heading_stream c k ver h q ls z : Heading V Call Disp c k ver h q ls ->
    on_stream (CL.c_w c ++ z) q = Q.with_srv (Q.with_hin (Q.with_srv (q1 c ver z) (Q.rq_srv q)) (Q.rq_hin q)) (Q.rq_srv q).
  Proof.
    intros [_ _ _ _ _ _ Eq]. pose proof (f_equal Q.rq_ver Eq) as E1. pose proof (f_equal Q.rq_cl Eq) as E2. pose proof (f_equal Q.rq_ch Eq) as E3.
    pose proof (f_equal Q.rq_ka Eq) as E4. pose proof (f_equal Q.rq_keep Eq) as E5. cbn in E1, E2, E3, E4, E5.
    unfold on_stream. rewrite E1, E2, E3, E4, E5. reflexivity.
  Qed.

  (** An accepted request, for a body that ran on the same stream. *)
  Lemma accepts c k ver h kh m q3 o q r ls m2 z pos out : Heading V Call Disp c k ver h q3 ls -> head_call h = HD.OHDone kh m ->
    Q.PrhStep C PCall q3 o q -> P.out_ret o = P.NGX_OK -> KR (Q.ka_of q) r -> HSC.h_d h <= pos ->
    BodyRun (Q.rq_cl q) (Q.rq_ch q) (HSC.hbuf h) (kh + 1) (skipn (Z.to_nat (HSC.h_d h)) (HSC.h_w h ++ m2)) out (pos - HSC.h_d h) ->
    let w := (HSC.h_w h ++ m2) ++ z in
    Forall ST.isb w -> TargetMarks TgtR -> (RL.r_rc (pl w) = RL.NGX_OK -> exists t, TgtR w t) ->
    exists res, WR w res /\ Agrees w (St (PEnd (EAcc (HSC.h_w h ++ m2) pos out)) (with_keep q r) ls []) res.
  Proof.
    intros Hg Dl Pr Rt Kr Lp Bd w Bw TM TT. unfold Agrees. cbn [c_ph c_rq c_ls].
    pose proof (fun z => heading_stream _ _ _ _ _ _ z Hg) as Hs. destruct Hg as [L W H St -> Ls Eq]. pose proof L as ([w1 S1] & Rc & Ps & _).
    destruct (loop_stream c k ver _ L St) as (S2 & Eb & D1 & D2 & I & (m1 & Em) & Str).
    assert (Es : w = CL.c_w c ++ (m1 ++ m2 ++ z)) by (unfold w; rewrite Em, !app_assoc; reflexivity).
    assert (E3 : Q.rq_line q3 = CL.cbuf c /\ Q.rq_p q3 = RL.r_st (line_call c) /\ Q.rq_ver q3 = ver) by (rewrite Eq; auto).
    assert (E4 : Q.rq_line q = Q.rq_line q3 /\ Q.rq_p q = Q.rq_p q3 /\ Q.rq_ver q = Q.rq_ver q3) by (destruct Pr as (x & _ & _ & _ & ->); auto).
    destruct E3 as (A1 & A2 & A3). destruct E4 as (A4 & A5 & A6). rewrite A1 in A4. rewrite A2 in A5. rewrite A3 in A6.
    rewrite Es in Bw, TT. destruct (shown_ex c k ver _ Bw L (with_keep q r) A4 A5) as [t T].
    destruct (shown c k ver _ Bw L (with_keep q r) t A4 A5 A6 (TT (proj1 (line_continuity c k ver _ L))) TM T) as [Tt Sh].
    rewrite <- Es in Tt, Sh. eexists. split; [|eexists; split; [exact Sh|reflexivity]].
    assert (J : JR w (HSC.h_fs h) (Q.Acc (on_stream w q) t o (r =? 0))).
    { rewrite Es. apply (Q.JAcc C Q.any_srv V Call Disp PCall TgtR KR _ _ _ _ _ _ o _ _ r fresh_req_ok (line_step c k ver _ L) W (host_done c k ver _ L (Q.rq_srv q3) true H) (head_step c ver _ _ (Some _) (Q.rq_srv q3) Ls)).
      - pose proof (prh_stream c k ver (m1 ++ m2 ++ z) L _ _ _ A2 Pr) as X. rewrite (Hs (m1 ++ m2 ++ z)) in X. exact X.
      - exact Rt.
      - rewrite <- Es. exact Tt.
      - replace (Q.ka_of _) with (Q.ka_of q); [exact Kr|]. unfold Q.ka_of, Q.rq_method. cbn [on_stream Q.rq_p Q.rq_hin Q.rq_ver Q.rq_keep]. rewrite A5.
        destruct (line_continuity c k ver (m1 ++ m2 ++ z) L) as (_ & _ & _ & -> & _). reflexivity. }
    assert (X : WR w (view w (HSC.h_fs (from (CL.c_d c) h)) (Q.Acc (on_stream w q) t o (r =? 0)) out (skipn (Z.to_nat (pos - HSC.h_d h)) (skipn (Z.to_nat (HSC.h_d h)) (HSC.h_w h ++ m2) ++ z)))).
    { apply (WAcc C Q.any_srv V Call Disp PCall TgtR KR w w1 c k _ kh m _ out (pos - HSC.h_d h) z _ t o _ S1 Rc Ps S2).
      - unfold IVNgxSemObs.head_call. rewrite Eb. exact Dl.
      - symmetry. exact (Str m2 z).
      - exact J.
      - rewrite Eb. exact Bd. }
    replace (skipn (Z.to_nat (pos - _)) _) with (skipn (Z.to_nat pos) w) in X.
    - cbn [view obs_of on_stream Q.rq_line Q.rq_p Q.rq_ver Q.rq_hin Q.rq_cl Q.rq_ch from HSC.h_fs] in X. rewrite <- A6. exact X.
    - unfold w. rewrite <- skipn_app_z by (split; [lia|]; rewrite blen_app; pose proof (blen_pos m2); lia). rewrite skipn_plus by lia. do 2 f_equal. lia.
  Qed.

  (** IV89. *)
  Theorem caller_refines w s : CallerRun C V Call Disp PCall KR w s -> Done s ->
    Forall ST.isb w -> TargetMarks TgtR -> (RL.r_rc (pl w) = RL.NGX_OK -> exists t, TgtR w t) ->
    exists r, WR w r /\ Agrees w s r.
  Proof.
    intros R Dn Bw TM TT. pose proof R as (_ & _ & _ & _ & z & Ew).
    assert (E : is_end (c_ph s) = true) by (unfold Done in Dn; destruct (c_ph s); try contradiction; reflexivity).
    destruct (run_last _ _ _ _ _ _ w s R E) as (s1 & I & E1 & X). clear R E.
    destruct X as
      [c c' q ls tr X|c q ls tr N1 N2|c k ver q ls tr Rc Ps Vr|c k q ls tr H|c k q n ls tr H W|c k q n ls tr H W
      |h h' q ls tr X N|h k m q ls tr Dl F E|h k m l x n q ls tr Dl F E Hd|h k m l q ls tr Dl F E Hd|h m q ls tr Iv|h k m q ls tr Dl
      |h k q x o ls tr Rx En Pc Rt|h k q x o ls tr Rx En Pc Rt|h k q r ls tr Kr|c c' q ls tr X|c q ls tr Z0|c c' q ls tr X|c kb sz q ls tr Kd|c sz q ls tr Iv|p q ls tr N];
      try contradiction Dn; unfold At in I; unfold Agrees; cbn [c_ph c_rq c_ls c_tr got is_end] in I, Ew |- *; clear E1.
    - destruct I as ([w1 St] & _). exists (RsLine (RL.r_rc (line_call c))). split; [|reflexivity].
      exact (WLine _ _ _ _ _ _ _ _ w w1 c z St N1 N2 Ew).
    - destruct I as (ver & q0 & L & F & -> & -> & ->). subst w. exists RsHost. split; [|reflexivity]. pose proof L as ([w1 St] & Rc & _).
      apply (WHead09 C Q.any_srv V Call Disp PCall TgtR KR _ w1 c z Q.RefHost St Rc eq_refl); [|left; reflexivity].
      exact (Q.JHost _ _ _ _ _ _ _ _ _ _ _ _ fresh_req_ok (line_step c k ver z L) (host_done c k ver z L 0 false H)).
    - destruct I as (ver & q0 & L & F & -> & -> & ->). subst w. pose proof L as ([w1 St] & Rc & _).
      set (q := Q.with_srv _ n). destruct (shown_ex c k ver z Bw L q eq_refl eq_refl) as [t T].
      destruct (shown c k ver z Bw L q t eq_refl eq_refl eq_refl (TT (proj1 (line_continuity c k ver z L))) TM T) as [Tt Sh].
      eexists. split; [|eexists; split; [exact Sh|reflexivity]].
      replace (RsAcc09 _) with (view (CL.c_w c ++ z) [] (Q.Acc09 t) [] []) by (cbn [view]; destruct (line_continuity c k ver z L) as (_ & -> & _); reflexivity).
      apply (WHead09 C Q.any_srv V Call Disp PCall TgtR KR _ w1 c z (Q.Acc09 t) St Rc eq_refl); [|right; exists t; reflexivity].
      exact (Q.JAcc09 _ _ _ _ _ _ _ _ _ _ _ _ _ t fresh_req_ok (line_step c k ver z L) W (host_done c k ver z L n true H) Tt).
    - (* a handler refuses *)
      destruct I as (c & k1 & ver & [L W H St -> Ls Eq] & _). exists RsHand. split; [|reflexivity]. pose proof L as ([w1 S1] & Rc & Ps & _).
      assert (St' : HSC.HStar (head_of c k1) (next_line h k m)) by exact (HSC.hstar_trans _ _ _ St (HSC.hstar_one _ _ (HSC.HLine h k m Dl F))).
      destruct (loop_stream c k1 ver _ L St') as (S2 & Eb & D1 & D2 & I & (m1 & Em) & Str). cbn [next_line HSC.h_w HSC.h_d] in Em, D2.
      assert (Es : w = CL.c_w c ++ (m1 ++ z)) by (rewrite Ew, Em, app_assoc; reflexivity).
      assert (Ef : HSC.h_fs (from (CL.c_d c) (next_line h k m)) = HSC.h_fs h ++ [l]) by (cbn [from next_line HSC.h_fs]; rewrite E; reflexivity).
      apply (WHand C Q.any_srv V Call Disp PCall TgtR KR w w1 c k1 _ z S1 Rc Ps S2).
      + rewrite Eb, Ew. symmetry. pose proof (Str [] z) as X. rewrite app_nil_r in X. exact X.
      + rewrite Ef, Es. rewrite Es in Bw. apply (Q.JHand C Q.any_srv V Call Disp PCall TgtR KR _ _ _ _ _ fresh_req_ok (line_step c k1 ver _ L) W (host_done c k1 ver _ L 0 true H)).
        exact (head_step c ver _ _ None 0 (lines_snoc Call Disp _ _ _ _ _ Ls Hd)).
    - (* an invalid header line *)
      destruct I as (c & k1 & ver & [L W H St -> Ls Eq] & _). exists RsHeader. split; [|reflexivity]. pose proof L as ([w1 S1] & Rc & Ps & _).
      destruct (loop_stream c k1 ver _ L St) as (S2 & Eb & D1 & D2 & I & (m1 & Em) & Str).
      assert (Es : w = CL.c_w c ++ (m1 ++ z)) by (rewrite Ew, Em, app_assoc; reflexivity).
      apply (WHeader C Q.any_srv V Call Disp PCall TgtR KR w w1 c k1 _ m z fresh_req (q1 c ver (m1 ++ z)) (Q.with_srv (q1 c ver (m1 ++ z)) 0)
        (Q.with_srv (Q.with_hin (Q.with_srv (q1 c ver (m1 ++ z)) 0) (Q.rq_hin q)) 0) S1 Rc Ps S2).
      + unfold IVNgxSemObs.head_call. rewrite Eb. exact Iv.
      + rewrite Eb, Ew. symmetry. pose proof (Str [] z) as X. rewrite app_nil_r in X. exact X.
      + exact fresh_req_ok.
      + rewrite Es. exact (line_step c k1 ver _ L).
      + exact W.
      + exact (host_done c k1 ver _ L 0 true H).
      + exact (head_step c ver _ _ (Some _) 0 Ls).
    - (* the header processing refuses *)
      destruct I as (c & k1 & ver & m & Hg & Dl & _). pose proof (fun z => heading_stream _ _ _ _ _ _ z Hg) as Hs. destruct Hg as [L W H St -> Ls Eq]. eexists. split; [|reflexivity]. pose proof L as ([w1 S1] & Rc & Ps & _).
      destruct (loop_stream c k1 ver _ L St) as (S2 & Eb & D1 & D2 & I & (m1 & Em) & Str).
      assert (Es : w = CL.c_w c ++ (m1 ++ z)) by (rewrite Ew, Em, app_assoc; reflexivity).
      apply (WPrh C Q.any_srv V Call Disp PCall TgtR KR w w1 c k1 _ k m z o S1 Rc Ps S2).
      + unfold IVNgxSemObs.head_call. rewrite Eb. exact Dl.
      + rewrite Eb, Ew. symmetry. pose proof (Str [] z) as X. rewrite app_nil_r in X. exact X.
      + cbn [from HSC.h_fs]. rewrite Es.
        apply (Q.JPrh C Q.any_srv V Call Disp PCall TgtR KR _ _ _ _ _ _ o (on_stream (CL.c_w c ++ m1 ++ z) (Q.with_prh q o)) fresh_req_ok (line_step c k1 ver _ L) W (host_done c k1 ver _ L (Q.rq_srv q) true H) (head_step c ver _ _ (Some _) (Q.rq_srv q) Ls)); [|exact Rt].
        assert (Pr : Q.PrhStep C PCall q o (Q.with_prh q o)) by (exists x; auto).
        apply (prh_stream c k1 ver (m1 ++ z) L) in Pr; [|rewrite Eq; reflexivity]. rewrite (Hs (m1 ++ z)) in Pr. exact Pr.
    - (* accepted, no body *)
      destruct I as ((c & k1 & ver & m & q3 & o & Hg & Dl & Pr & Rt) & _). unfold body_of in Dn, Ew |- *.
      destruct (Z.eqb_spec (Q.rq_ch q) 1) as [Ch|Ch]; [contradiction Dn|]. destruct (Z.ltb_spec (Q.rq_cl q) 0) as [Cl|Cl]; [|contradiction Dn].
      cbn [c_ph got] in Ew. rewrite <- (app_nil_r (HSC.h_w h)) in Ew. subst w. pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek.
      apply (accepts c k1 ver h k m q3 o q r ls [] z _ [] Hg Dl Pr Rt Kr); try assumption; [lia|].
      replace (HSC.h_d h + (k + 1) - HSC.h_d h) with (k + 1) by lia. rewrite app_nil_r. exact (BRNone _ _ _ _ Ch Cl).
    - (* accepted, Content-Length *)
      destruct I as (h & kh & (q4 & r & (c1 & k1 & ver & m & q3 & o & Hg & Dl & Pr & Rt) & Kr & ->) & Ch & Cl & Sb & _).
      pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek.
      destruct (bodyL_star (HSC.h_d h) _ _ Sb) as (Sb' & D3 & _ & m2 & Em); [cbn; destruct Hi as (Hi & _); lia|split; [apply Hi|exact Ek]|].
      cbn [BSC.l_w] in Em. rewrite Em in Ew. subst w.
      apply (accepts c1 k1 ver h kh m q3 o q4 r ls m2 z _ _ Hg Dl Pr Rt Kr); try assumption.
      + destruct (bodyL_star (HSC.h_d h) _ _ Sb) as (_ & _ & (_ & P3) & _); [cbn; destruct Hi as (Hi & _); lia|split; [apply Hi|exact Ek]|]. lia.
      + replace (BSC.l_d c + BSC.l_p c - HSC.h_d h) with (BSC.l_d (fromL (HSC.h_d h) c) + BSC.l_p (fromL (HSC.h_d h) c)) by (cbn; lia).
        rewrite <- Em. unfold fromL in Sb' at 1. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out] in Sb'. rewrite Z.sub_diag in Sb'.
        exact (BRLength _ _ _ _ (fromL (HSC.h_d h) c) Ch Cl Sb' Z0).
    - (* accepted, chunked *)
      destruct I as (h & kh & (q4 & r & (c1 & k1 & ver & m & q3 & o & Hg & Dl & Pr & Rt) & Kr & ->) & Ch & Sb & _).
      pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek.
      destruct (bodyK_star (HSC.h_d h) _ _ Sb) as (Sb' & D3 & KI3 & m2 & Em); [cbn; destruct Hi as (Hi & _); lia|split; [apply Hi|exact Ek]|].
      cbn [BSC.k_w] in Em. rewrite Em in Ew. subst w.
      assert (Kb : BSC.k_p c <= kb) by (unfold BSC.kcall in Kd; apply (chunk_done_pos _ _ _ _ _ _ _ Kd)). destruct KI3 as (_ & P3).
      apply (accepts c1 k1 ver h kh m q3 o q4 r ls m2 z _ _ Hg Dl Pr Rt Kr); try assumption; [lia|].
      replace (BSC.k_d c + kb + 1 - HSC.h_d h) with (BSC.k_d (fromK (HSC.h_d h) c) + kb + 1) by (cbn; lia).
      rewrite <- Em. unfold fromK in Sb' at 1. cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out] in Sb'. rewrite Z.sub_diag in Sb'.
      apply (BRChunked _ _ _ _ (fromK (HSC.h_d h) c) kb sz Ch); [|exact Sb'|unfold BSC.kcall; rewrite fromK_buf by (destruct Hi as (Hi & _); lia); exact Kd].
      apply Forall_app in Bw as [Bw _]. apply Forall_app in Bw as [Bw _]. exact (isb_skipn _ _ Bw).
  Qed.
End Refine.

(** ** A run that is not empty *)

Lemma phase_norm C V Call Disp PCall KR p p' q ls tr s : p = p' -> CStar C V Call Disp PCall KR (St p' q ls tr) s -> CStar C V Call Disp PCall KR (St p q ls tr) s.
Proof. intros ->. exact (fun H => H). Qed.
Local Ltac norm := match goal with |- CStar _ _ _ _ _ _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (phase_norm _ _ _ _ _ _ p p'); [vm_compute; reflexivity|] end.

Lemma g_prh_step h k q ls tr : Q.Rec q (rec_of q true 0) -> P.out_ret (P.spec_process_request_header (rec_of q true 0)) = P.NGX_OK ->
  CStep Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep (St (PPrh h k) q ls tr)
    (St (PClose h k) (Q.with_prh q (P.spec_process_request_header (rec_of q true 0))) ls (tr ++ [CaPrh])).
Proof. intros R O. eapply SPrhOk; [exact R|split; intros _; reflexivity|reflexivity|exact O]. Qed.

(** [ex_post] after an empty line, which nginx skips. *)
Definition ex_lead : list Z := RL.str crlf ++ ex_post.
Local Abbreviation part i j := (PL.seg ex_lead i j).

(** Read in five pieces: the line up to its URI, then a full buffer: the
    line is moved to the start of a large one; the rest of the line with
    half a header line; the rest of the header with the first byte of the
    body; the last byte of the body with the next request's bytes. *)
Theorem pieces_example :
  exists s, CallerRun Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep ex_lead s /\ Done s /\
    (exists W, c_ph s = PEnd (EAcc W 60 (RL.str "hi"%string)) /\ c_ls s = ob_fields ex_post_obs) /\
    WRun Q.conf_default Q.any_srv gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep ex_lead (RsAcc ex_post_obs (RL.str "hi"%string) (RL.str "GET"%string)).
Proof.
  assert (R : exists s, CallerRun Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh gKeep ex_lead s /\
    exists W q ls tr, s = St (PEnd (EAcc W 60 (RL.str "hi"%string))) q ls tr /\ ls = ob_fields ex_post_obs /\
      (forall r, Agrees ex_lead s r -> r = RsAcc ex_post_obs (RL.str "hi"%string) (RL.str "GET"%string))).
  { eexists. split.
    - exists (part 0 14), (Q.mkReq [] RL.fresh 0 0 S.hst0 (-1) 0 (-1) 0). split; [vm_compute; repeat split|]. split.
      { eapply CS1; [apply SLine; apply CL.LAgain; vm_compute; reflexivity|].
      norm; eapply CS1; [apply SLine; apply (CL.LMove _ 2); [vm_compute; reflexivity|vm_compute; discriminate|vm_compute; reflexivity]|].
      norm; eapply CS1; [apply SLine; apply (CL.LRead _ (part 14 32))|].
      norm; eapply CS1; [eapply SLineOk; vm_compute; reflexivity|].
      norm; eapply CS1; [eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|vm_compute; discriminate]|].
      norm; eapply CS1; [apply SHead; [eapply HSC.HAgain; vm_compute; reflexivity|reflexivity]|].
      norm; eapply CS1; [apply SHead; [apply (HSC.HRead _ (part 32 59))|reflexivity]|].
      norm; eapply CS1; [eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]]|].
      norm; eapply CS1; [eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]]|].
      norm; eapply CS1; [eapply SEmpty; vm_compute; reflexivity|].
      norm; eapply CS1; [apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]|].
      norm; eapply CS1; [eapply SClose; reflexivity|].
      norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 1); vm_compute; [split; [reflexivity|discriminate]|discriminate]|].
      norm; eapply CS1; [apply SLen; apply BSC.LReset; vm_compute; reflexivity|].
      norm; eapply CS1; [apply SLen; apply (BSC.LRead _ (part 59 61))|].
      norm; eapply CS1; [apply SLen; apply (BSC.LTake _ 1); vm_compute; [split; [reflexivity|discriminate]|discriminate]|].
      norm; eapply CS1; [apply SLenEnd; vm_compute; reflexivity|]. norm. apply CS0. }
      exists (RL.str "ET"%string). vm_compute. reflexivity.
    - do 4 eexists. split; [reflexivity|]. split; [vm_compute; reflexivity|].
      intros r (l & (f & a & e & Sp & ->) & ->).
      assert (X : a = 5 /\ e = 15).
      { edestruct ST.span_det as (_ & X & Y); [exact Sp|eapply ST.SpAbsPath; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity|reflexivity]|]. split; assumption. }
      destruct X as [-> ->]. vm_compute. reflexivity. }
  destruct R as (s & R & W & q & ls & tr & -> & Els & Ag). exists (St (PEnd (EAcc W 60 (RL.str "hi"%string))) q ls tr). split; [exact R|]. split; [exact I|].
  split; [exists W; split; [reflexivity|exact Els]|].
  assert (B : Forall ST.isb ex_lead) by (apply ST.all_isb; vm_compute; reflexivity).
  destruct (caller_refines Q.conf_default gHost (gCall 1001) (gDisp gT) gPrh ST.TargetP gKeep ex_lead _ R I B (fun _ _ H => H)) as (r & Wr & A).
  - intros H. exists (ST.target_history ex_lead). exact (ST.target_total _ B H).
  - rewrite (Ag _ A) in Wr. exact Wr.
Qed.
