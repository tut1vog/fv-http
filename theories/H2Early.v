(** * F3, F4: HTTP/2 -> nginx (early forwarding) -> HTTP/1.1

    nginx with [proxy_request_buffering off]: once a stream's header
    section is complete, nginx starts the upstream request and sends the
    content as DATA frames arrive, chunked (the request has no
    Content-Length and the stream had not ended when the header section
    was processed), one chunk per DATA frame.  The upstream request is
    finished when the stream's peer half ends; if the stream is reset
    first, nginx closes the upstream connection.  One upstream
    connection: while a stream is being forwarded, other streams wait.

    - [ew_of x]: nginx's request for a stream whose input so far is [x]
      (chunks: the DATA payloads of [x]); [pend w]: its bytes without the
      last chunk.  [ew_shape]: for a fixed header section the bytes are
      [Hd ++ chunks ++ last-chunk], so what was sent so far is a prefix
      of every later version (F3).
    - [EStep]/[EReach]: the joint system.  Hop 2 is [StreamTrace]'s: a
      started request is pending ([part2]), finished at END_STREAM
      ([done2]), aborted with the connection on a reset ([abort2]).
    - [ereach_treach]: hop 2 is a [StreamTrace.TReach] run (given
      [rt_ok] of the started requests, as in [H2Chain]).
    - [early_corresp]: the back end's i-th request is the i-th finished
      stream's: that stream's peer half ended, the request nginx read off
      its whole input is [R_h2]-related to the back end's, and distinct
      commits have distinct streams.  A stream reset while pending is
      never committed by the back end ([StreamTrace.stream_safe]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair ReqFwdSp FwdSer CompSpec CompStream CompRefine CompTrace
  InstIdent InstH1 NgxPolicy NgxH2Pair H2Chain H2Glue StreamTrace.
From FvHttp Require H2State H2Wire H2Msg NgxH2 H1Ser Abnf Hpack.
Import ListNotations.

Definition lastc : bytes := Byte.x30 :: H1Ser.CRLF_b ++ H1Ser.CRLF_b.
Definition pend (w : qwrite) : bytes := firstn (length (qw_bytes_sp w) - length lastc) (qw_bytes_sp w).

Definition ew_of (hostv : bytes) (x : sin) : option qwrite :=
  match i_fs x with
  | Some hs => ngx_v2_fwd NgxH2.ngx_h2_section hostv false (fun _ => i_data x) hs true (concat (i_data x))
  | None => None
  end.

Lemma ew_shape hostv x w : ew_of hostv x = Some w ->
  exists Hd, qw_bytes_sp w = Hd ++ flat_map (chunk1 hex) (i_data x) ++ lastc /\
    forall x' w', i_fs x' = i_fs x -> ew_of hostv x' = Some w' ->
      qw_m w' = qw_m w /\ qw_t w' = qw_t w /\ qw_bytes_sp w' = Hd ++ flat_map (chunk1 hex) (i_data x') ++ lastc.
Proof.
  unfold ew_of, ngx_v2_fwd. destruct (i_fs x) as [hs|] eqn:Ef; [|discriminate].
  destruct (NgxH2.ngx_h2_section hs) as [[ps kept]|] eqn:Es; [|discriminate].
  destruct (H2Msg.ps_method ps) as [m|] eqn:Em; [|discriminate].
  destruct (H2Msg.ps_path ps) as [t|] eqn:Et; [|discriminate].
  intros E. injection E as <-.
  exists (m ++ SP :: t ++ SP :: H1Ser.s_HTTP11 ++ H1Ser.CRLF_b ++
          flat_map ser_field_sp (host_hdr hostv :: te_hdr :: drop_names ngx_req_hidden kept) ++ H1Ser.CRLF_b).
  split.
  - unfold ngx_fwd, qw_bytes_sp, qser_sp, qpayload, chunk_enc, lastc. cbn [andb negb qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    repeat progress (cbn [app]; rewrite <- ?app_assoc). reflexivity.
  - intros x' w' Ef' E'. rewrite Ef' in E'. rewrite Es, Em, Et in E'. injection E' as <-.
    unfold ngx_fwd, qw_bytes_sp, qser_sp, qpayload, chunk_enc, lastc. cbn [andb negb qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    split; [reflexivity|]. split; [reflexivity|].
    repeat progress (cbn [app]; rewrite <- ?app_assoc). reflexivity.
Qed.

Lemma firstn_app_len (a b : bytes) : firstn (length a) (a ++ b) = a.
Proof. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity. Qed.

Lemma pend_shape (Hd y : bytes) w : qw_bytes_sp w = Hd ++ y ++ lastc -> pend w = Hd ++ y.
Proof.
  unfold pend. intros E. rewrite E, app_assoc.
  replace (length ((Hd ++ y) ++ lastc) - length lastc) with (length (Hd ++ y)) by (rewrite !length_app; lia).
  apply firstn_app_len.
Qed.

Lemma ew_front hostv x w :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> ew_of hostv x = Some w -> ngx_h2_front w.
Proof.
  unfold ew_of. intros Hh E. destruct (i_fs x) as [hs|]; [|discriminate].
  exists hostv, false, (fun _ => i_data x), hs, true, (concat (i_data x)).
  split; [exact E|]. split; [exact Hh|]. intros _. reflexivity.
Qed.

(** A frame leaves a stream's header section alone once it is there,
    and adds at most one DATA payload to its content. *)
Lemma in_frame_cur hp hst I f ok hst' I' s :
  in_frame hp hst I f ok = Some (hst', I') -> i_fs (I s) <> None ->
  i_fs (I' s) = i_fs (I s) /\ (i_data (I' s) = i_data (I s) \/ exists d, i_data (I' s) = i_data (I s) ++ [d]).
Proof.
  unfold in_frame. destruct (in_frame0 hp hst I f) as [[h1 I1]|] eqn:E0; [|discriminate].
  intros E N. injection E as <- <-.
  destruct ok; [|unfold keep_blk, upd_in; destruct (Nat.eqb_spec s (H2Wire.f_sid f)) as [->|]; cbn; auto].
  unfold in_frame0 in E0.
  assert (Cb : forall hst0 blk endh h2 I2, close_blk hp hst0 I (H2Wire.f_sid f) blk endh = Some (h2, I2) ->
                 i_fs (I2 s) = i_fs (I s) /\ i_data (I2 s) = i_data (I s)).
  { intros hst0 blk endh h2 I2 Ec. unfold close_blk in Ec. unfold upd_in in Ec.
    destruct endh.
    - destruct (Hpack.hdecode_st hp hst0 blk) as [[fs h]|]; [|discriminate]. injection Ec as <- <-.
      destruct (Nat.eqb_spec s (H2Wire.f_sid f)) as [->|]; [|auto].
      destruct (i_fs (I (H2Wire.f_sid f))); [cbn; auto|contradiction].
    - injection Ec as <- <-. destruct (Nat.eqb_spec s (H2Wire.f_sid f)) as [->|]; cbn; auto. }
  destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS).
  - destruct (H2Wire.strip_headers _ _ _) as [frag|]; [|discriminate].
    destruct (Cb _ _ _ _ _ E0) as [A B]. auto.
  - destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION).
    + destruct (Cb _ _ _ _ _ E0) as [A B]. auto.
    + destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA).
      * destruct (H2Wire.strip_pad _ _ _) as [d|]; [|discriminate]. injection E0 as <- <-. unfold upd_in.
        destruct (Nat.eqb_spec s (H2Wire.f_sid f)) as [->|]; cbn; [|auto].
        split; [reflexivity|right; exists d; reflexivity].
      * injection E0 as <- <-. auto.
Qed.

Section Early.
  Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat).
  Variables (hostv : bytes) (hp : Hpack.hprofile).
  Variable mr2 : mreader request byte.

  Abbreviation st2 := (CompTrace.st byte qwrite request).
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok_ws_rt mr2).

  Record ej := EJ {
    e_c : H2State.conn; e_hp : Hpack.hstate; e_in : nat -> sin; e_fr : list (H2Wire.frame * bool);
    e_en : list nat; e_rs : list nat;     (** peer half ended; reset *)
    e_cm : list nat;                      (** streams nginx started forwarding *)
    e_cur : option nat;                   (** the stream being forwarded *)
    e_done : list (nat * sin);            (** finished streams and their whole input *)
    e_heads : list qwrite;                (** each started request, as first sent *)
    e_s2 : st2 }.

  Definition part2 (s2 : st2) (y : bytes) : st2 :=
    St _ _ _ (s_fwd _ _ _ s2) y false (s_dlv _ _ _ s2) (s_got _ _ _ s2) (s_pos _ _ _ s2) (s_bclosed _ _ _ s2).
  Definition done2 (s2 : st2) (w : qwrite) : st2 :=
    St _ _ _ (s_fwd _ _ _ s2 ++ [w]) [] false (s_dlv _ _ _ s2) (s_got _ _ _ s2) (s_pos _ _ _ s2) (s_bclosed _ _ _ s2).
  Definition abort2 (s2 : st2) : st2 :=
    St _ _ _ (s_fwd _ _ _ s2) (s_tail _ _ _ s2) true (s_dlv _ _ _ s2) (s_got _ _ _ s2) (s_pos _ _ _ s2) (s_bclosed _ _ _ s2).

  Definition fr_upd (S : ej) (c' : H2State.conn) (hst' : Hpack.hstate) (I' : nat -> sin) (f : H2Wire.frame)
    (res : H2State.conn_step_result) (cur : option nat) (done : list (nat * sin)) (s2 : st2) : ej :=
    EJ c' hst' I' (e_fr S ++ [(f, ok_of res)]) (e_en S ++ ended_by (e_c S) c' f) (e_rs S ++ reset_by f res)
       (e_cm S) cur done (e_heads S) s2.

  Inductive EStep : ej -> ej -> Prop :=
  | EFrameOther S f res c' hst' I' :
      H2State.conn_recv p r limit (e_c S) f = res -> survives res c' ->
      in_frame hp (e_hp S) (e_in S) f (ok_of res) = Some (hst', I') ->
      e_cur S <> Some (H2Wire.f_sid f) ->
      EStep S (fr_upd S c' hst' I' f res (e_cur S) (e_done S) (e_s2 S))
  | EFrameMore S f res c' hst' I' s w :
      H2State.conn_recv p r limit (e_c S) f = res -> survives res c' ->
      in_frame hp (e_hp S) (e_in S) f (ok_of res) = Some (hst', I') ->
      e_cur S = Some s -> H2Wire.f_sid f = s -> ~ In s (reset_by f res) -> ~ In s (ended_by (e_c S) c' f) ->
      ew_of hostv (I' s) = Some w -> s_fclosed _ _ _ (e_s2 S) = false ->
      EStep S (fr_upd S c' hst' I' f res (Some s) (e_done S) (part2 (e_s2 S) (pend w)))
  | EFrameEnd S f res c' hst' I' s w :
      H2State.conn_recv p r limit (e_c S) f = res -> survives res c' ->
      in_frame hp (e_hp S) (e_in S) f (ok_of res) = Some (hst', I') ->
      e_cur S = Some s -> H2Wire.f_sid f = s -> ~ In s (reset_by f res) -> In s (ended_by (e_c S) c' f) ->
      ew_of hostv (I' s) = Some w -> s_fclosed _ _ _ (e_s2 S) = false ->
      EStep S (fr_upd S c' hst' I' f res None (e_done S ++ [(s, I' s)]) (done2 (e_s2 S) w))
  | EFrameReset S f res c' hst' I' s :
      H2State.conn_recv p r limit (e_c S) f = res -> survives res c' ->
      in_frame hp (e_hp S) (e_in S) f (ok_of res) = Some (hst', I') ->
      e_cur S = Some s -> H2Wire.f_sid f = s -> In s (reset_by f res) ->
      EStep S (fr_upd S c' hst' I' f res None (e_done S) (abort2 (e_s2 S)))
  | ECommit S s w :
      e_cur S = None -> ~ In s (e_cm S) -> ~ In s (e_rs S) -> ~ In s (e_en S) ->
      ew_of hostv (e_in S s) = Some w -> s_fclosed _ _ _ (e_s2 S) = false ->
      EStep S (EJ (e_c S) (e_hp S) (e_in S) (e_fr S) (e_en S) (e_rs S) (e_cm S ++ [s]) (Some s) (e_done S)
                  (e_heads S ++ [w]) (part2 (e_s2 S) (pend w)))
  | ECommitWhole S s w :
      e_cur S = None -> ~ In s (e_cm S) -> ~ In s (e_rs S) -> In s (e_en S) ->
      ew_of hostv (e_in S s) = Some w -> s_fclosed _ _ _ (e_s2 S) = false ->
      EStep S (EJ (e_c S) (e_hp S) (e_in S) (e_fr S) (e_en S) (e_rs S) (e_cm S ++ [s]) None (e_done S ++ [(s, e_in S s)])
                  (e_heads S ++ [w]) (done2 (e_s2 S) w))
  | EBack S e s2' : back_e qwrite e -> Step2 (e_s2 S) e s2' ->
      EStep S (EJ (e_c S) (e_hp S) (e_in S) (e_fr S) (e_en S) (e_rs S) (e_cm S) (e_cur S) (e_done S) (e_heads S) s2').

  Definition einit : ej := EJ H2State.conn0 (Hpack.hstate0 hp) (fun _ => sin0) [] [] [] [] None [] [] (init _ _ _).

  Inductive EReach : ej -> Prop :=
  | ER0 : EReach einit
  | ERS S S' : EReach S -> EStep S S' -> EReach S'.

  (** ** The invariant *)
  Definition EI (S : ej) : Prop :=
    Forall2 (fun d w => ew_of hostv (snd d) = Some w) (e_done S) (s_fwd _ _ _ (e_s2 S)) /\
    NoDup (map fst (e_done S)) /\
    Forall (fun d => In (fst d) (e_cm S) /\ In (fst d) (e_en S)) (e_done S) /\
    match e_cur S with
    | Some s => In s (e_cm S) /\ ~ In s (map fst (e_done S)) /\ s_fclosed _ _ _ (e_s2 S) = false /\
        exists w h, ew_of hostv (e_in S s) = Some w /\ In h (e_heads S) /\ qw_m h = qw_m w /\ qw_t h = qw_t w /\
          s_tail _ _ _ (e_s2 S) = pend w
    | None => s_tail _ _ _ (e_s2 S) = [] \/ s_fclosed _ _ _ (e_s2 S) = true
    end.

  Lemma back_keeps s e s' : StreamTrace.back_e qwrite e -> Step2 s e s' ->
    s_fwd _ _ _ s' = s_fwd _ _ _ s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
  Proof. intros B St. destruct St; cbn in B; try contradiction; cbn; auto. Qed.

  Lemma in_frame_other' hst I f ok hst' I' s :
    in_frame hp hst I f ok = Some (hst', I') -> s <> H2Wire.f_sid f -> I' s = I s.
  Proof.
    unfold in_frame. destruct (in_frame0 hp hst I f) as [[h1 I1]|] eqn:E0; [|discriminate].
    intros E Ne. injection E as <- <-. destruct ok; [exact (in_frame0_other _ _ _ _ _ _ _ E0 Ne)|].
    unfold keep_blk. apply upd_in_ne, Ne.
  Qed.

  (** What nginx has sent of the current stream's request is a prefix of
      what it sends after the next frame of that stream. *)
  Lemma ew_next hst I f ok hst' I' s w w' :
    in_frame hp hst I f ok = Some (hst', I') -> ew_of hostv (I s) = Some w -> ew_of hostv (I' s) = Some w' ->
    qw_m w' = qw_m w /\ qw_t w' = qw_t w /\ is_prefix byte (pend w) (pend w') /\ is_prefix byte (pend w) (qw_bytes_sp w').
  Proof.
    intros Ei Ew Ew'.
    assert (N : i_fs (I s) <> None) by (unfold ew_of in Ew; intros E; rewrite E in Ew; discriminate).
    destruct (in_frame_cur _ _ _ _ _ _ _ s Ei N) as [Ef Ed].
    destruct (ew_shape _ _ _ Ew) as (Hd & B & K).
    destruct (K _ _ Ef Ew') as (Em & Et & B').
    rewrite (pend_shape _ _ _ B), (pend_shape _ _ _ B'), B'.
    split; [exact Em|]. split; [exact Et|].
    destruct Ed as [Ed|(d & Ed)]; rewrite Ed.
    - split; [exists []; rewrite app_nil_r; reflexivity|exists lastc; rewrite app_assoc; reflexivity].
    - rewrite flat_map_app. split.
      + exists (flat_map (chunk1 hex) [d]). rewrite !app_assoc. reflexivity.
      + exists (flat_map (chunk1 hex) [d] ++ lastc). rewrite !app_assoc. reflexivity.
  Qed.

  Lemma einv_init : EI einit.
  Proof.
    unfold EI, einit. cbn. split; [constructor|]. split; [constructor|]. split; [constructor|]. left; reflexivity.
  Qed.

  Lemma forall_mono_cm_en (l : list (nat * sin)) cm en cm' en' :
    (forall s, In s cm -> In s cm') -> (forall s, In s en -> In s en') ->
    Forall (fun d => In (fst d) cm /\ In (fst d) en) l -> Forall (fun d => In (fst d) cm' /\ In (fst d) en') l.
  Proof. intros A B F. eapply Forall_impl; [|exact F]. intros d [X Y]. auto. Qed.

  Theorem einv_step S S' : EI S -> EStep S S' -> EI S'.
  Proof.
    intros (I1 & I2 & I3 & I4) St.
    destruct St as [S f res c' hst' I' Er Sv Ei Nc
                   |S f res c' hst' I' s w Er Sv Ei Ec Es Nr Ne Ew Fc
                   |S f res c' hst' I' s w Er Sv Ei Ec Es Nr Ne Ew Fc
                   |S f res c' hst' I' s Er Sv Ei Ec Es Nr
                   |S s w Ec Nm Nr Ne Ew Fc
                   |S s w Ec Nm Nr Ne Ew Fc
                   |S e s2' B St2];
      unfold EI, fr_upd, part2, done2, abort2 in *; cbn [e_c e_hp e_in e_fr e_en e_rs e_cm e_cur e_done e_heads e_s2
        s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed] in *.
    - (* a frame of another stream *)
      split; [exact I1|]. split; [exact I2|].
      split; [eapply forall_mono_cm_en; [| |exact I3]; auto using in_or_app|].
      destruct (e_cur S) as [s|]; [|exact I4].
      destruct I4 as (Hc & Hd & Hf & w & h & Ew & Hh & Hm & Ht & Htl).
      assert (Ne : s <> H2Wire.f_sid f) by (intros E; apply Nc; rewrite E; reflexivity).
      rewrite (in_frame_other' _ _ _ _ _ _ _ Ei Ne).
      split; [exact Hc|]. split; [exact Hd|]. split; [exact Hf|]. exists w, h. auto.
    - (* a frame of the current stream: more content *)
      rewrite Ec in I4. destruct I4 as (Hc & Hd & Hf & w0 & h & Ew0 & Hh & Hm & Ht & Htl).
      split; [exact I1|]. split; [exact I2|].
      split; [eapply forall_mono_cm_en; [| |exact I3]; auto using in_or_app|].
      destruct (ew_next _ _ _ _ _ _ _ _ _ Ei Ew0 Ew) as (Em & Et & _ & _).
      split; [exact Hc|]. split; [exact Hd|]. split; [reflexivity|].
      exists w, h. split; [exact Ew|]. split; [exact Hh|]. split; [congruence|]. split; [congruence|reflexivity].
    - (* END_STREAM on the current stream *)
      rewrite Ec in I4. destruct I4 as (Hc & Hd & Hf & w0 & h & Ew0 & Hh & Hm & Ht & Htl).
      split; [apply Forall2_app; [exact I1|constructor; [exact Ew|constructor]]|].
      split; [rewrite map_app; apply NoDup_app; [exact I2|constructor; [intros []|constructor]|];
              intros x X1 X2; cbn in X2; destruct X2 as [<-|[]]; contradiction|].
      split; [apply Forall_app; split;
              [eapply forall_mono_cm_en; [| |exact I3]; auto using in_or_app
              |constructor; [cbn; split; [exact Hc|apply in_or_app; right; exact Ne]|constructor]]|].
      left; reflexivity.
    - (* the current stream is reset *)
      split; [exact I1|]. split; [exact I2|].
      split; [eapply forall_mono_cm_en; [| |exact I3]; auto using in_or_app|].
      right; reflexivity.
    - (* nginx starts forwarding a stream *)
      assert (Nd : ~ In s (map fst (e_done S))).
      { intros X. apply in_map_iff in X as ([s0 x] & E & X). cbn in E. subst s0.
        apply Nm. exact (proj1 (proj1 (Forall_forall _ _) I3 _ X)). }
      split; [exact I1|]. split; [exact I2|].
      split; [eapply forall_mono_cm_en; [| |exact I3]; auto using in_or_app|].
      split; [apply in_or_app; right; left; reflexivity|].
      split; [exact Nd|]. split; [reflexivity|].
      exists w, w. split; [exact Ew|]. split; [apply in_or_app; right; left; reflexivity|]. auto.
    - (* nginx forwards a stream that has already ended, whole *)
      assert (Nd : ~ In s (map fst (e_done S))).
      { intros X. apply in_map_iff in X as ([s0 x] & E & X). cbn in E. subst s0.
        apply Nm. exact (proj1 (proj1 (Forall_forall _ _) I3 _ X)). }
      rewrite Ec in I4. destruct I4 as [Tl|Fc']; [|rewrite Fc' in Fc; discriminate].
      split; [apply Forall2_app; [exact I1|constructor; [exact Ew|constructor]]|].
      split; [rewrite map_app; apply NoDup_app; [exact I2|constructor; [intros []|constructor]|];
              intros x X1 X2; cbn in X2; destruct X2 as [<-|[]]; contradiction|].
      split; [apply Forall_app; split;
              [eapply forall_mono_cm_en; [| |exact I3]; auto using in_or_app
              |constructor; [cbn; split; [apply in_or_app; right; left; reflexivity|exact Ne]|constructor]]|].
      left; reflexivity.
    - destruct (back_keeps _ _ _ B St2) as (F1 & F2 & F3). rewrite F1, F2, F3. auto.
  Qed.


  Theorem ereach_inv S : EReach S -> EI S.
  Proof. induction 1 as [|S S' _ IH St]; [exact einv_init|exact (einv_step _ _ IH St)]. Qed.

  Lemma heads_grow S S' : EStep S S' -> exists l, e_heads S' = e_heads S ++ l.
  Proof. intros St. destruct St; cbn; first [exists []; rewrite app_nil_r; reflexivity | eexists; reflexivity]. Qed.

  Hypothesis Hh : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.

  Lemma ew_P x w h heads :
    ew_of hostv x = Some w -> In h heads -> rt_ok heads -> qw_m h = qw_m w -> qw_t h = qw_t w -> qw_ok_ws_rt w.
  Proof.
    intros Ew Ih Rt Em Et. split; [exact (ngx_h2_front_ws _ (ew_front _ _ _ Hh Ew))|].
    pose proof (proj1 (Forall_forall _ _) Rt h Ih) as R. cbn in R. unfold rt_target in R.
    rewrite <- Em, <- Et. exact R.
  Qed.

  Lemma pend_lt x w : ew_of hostv x = Some w -> length (qw_bytes_sp w) - length lastc < length (qw_bytes_sp w).
  Proof.
    intros Ew. destruct (ew_shape _ _ _ Ew) as (Hd & B & _). rewrite B, !length_app. cbn. lia.
  Qed.

  Abbreviation TR := (TReach byte qwrite request qw_bytes_sp qw_ok_ws_rt mr2).

  (** F3: hop 2 of the joint run is an early-forwarding run
      ([StreamTrace]): every byte nginx sends while a stream is open
      begins the request it will finish as. *)
  Theorem ereach_treach S : EReach S -> rt_ok (e_heads S) -> TR (e_s2 S).
  Proof.
    induction 1 as [|S S' H IH St]; intros Rt; [apply TR0|].
    destruct (heads_grow _ _ St) as (l & El).
    assert (Rt0 : rt_ok (e_heads S)) by (unfold rt_ok in *; rewrite El in Rt; apply Forall_app in Rt; exact (proj1 Rt)).
    specialize (IH Rt0). pose proof (ereach_inv S H) as (I1 & I2 & I3 & I4).
    destruct St as [S f res c' hst' I' Er Sv Ei Nc
                   |S f res c' hst' I' s w Er Sv Ei Ec Es Nr Ne Ew Fc
                   |S f res c' hst' I' s w Er Sv Ei Ec Es Nr Ne Ew Fc
                   |S f res c' hst' I' s Er Sv Ei Ec Es Nr
                   |S s w Ec Nm Nr Ne Ew Fc
                   |S s w Ec Nm Nr Ne Ew Fc
                   |S e s2' B St2];
      cbn [fr_upd e_s2 e_heads] in *.
    - exact IH.
    - rewrite Ec in I4. destruct I4 as (_ & _ & _ & w0 & h & Ew0 & Hi & Hm & Ht & Htl).
      destruct (ew_next _ _ _ _ _ _ _ _ _ Ei Ew0 Ew) as (Em & Et & Pre & _).
      eapply TRS; [exact IH|].
      exact (TPart _ _ _ _ _ _ (e_s2 S) w (length (qw_bytes_sp w) - length lastc)
               (ew_P _ _ _ _ Ew Hi Rt0 ltac:(congruence) ltac:(congruence)) Fc (pend_lt _ _ Ew)
               ltac:(rewrite Htl; exact Pre)).
    - rewrite Ec in I4. destruct I4 as (_ & _ & _ & w0 & h & Ew0 & Hi & Hm & Ht & Htl).
      destruct (ew_next _ _ _ _ _ _ _ _ _ Ei Ew0 Ew) as (Em & Et & _ & Pre).
      eapply TRS; [exact IH|].
      exact (TDone _ _ _ _ _ _ (e_s2 S) w (ew_P _ _ _ _ Ew Hi Rt0 ltac:(congruence) ltac:(congruence)) Fc
               ltac:(rewrite Htl; exact Pre)).
    - rewrite Ec in I4. destruct I4 as (_ & _ & Fc & _).
      eapply TRS; [exact IH|]. exact (TAbort _ _ _ _ _ _ (e_s2 S) Fc).
    - rewrite Ec in I4. destruct I4 as [Tl|Fc']; [|rewrite Fc' in Fc; discriminate].
      assert (Hi : In w (e_heads S ++ [w])) by (apply in_or_app; right; left; reflexivity).
      eapply TRS; [exact IH|].
      exact (TPart _ _ _ _ _ _ (e_s2 S) w (length (qw_bytes_sp w) - length lastc)
               (ew_P _ _ _ _ Ew Hi Rt eq_refl eq_refl) Fc (pend_lt _ _ Ew)
               ltac:(rewrite Tl; exists (firstn (length (qw_bytes_sp w) - length lastc) (qw_bytes_sp w)); reflexivity)).
    - rewrite Ec in I4. destruct I4 as [Tl|Fc']; [|rewrite Fc' in Fc; discriminate].
      assert (Hi : In w (e_heads S ++ [w])) by (apply in_or_app; right; left; reflexivity).
      eapply TRS; [exact IH|].
      exact (TDone _ _ _ _ _ _ (e_s2 S) w (ew_P _ _ _ _ Ew Hi Rt eq_refl eq_refl) Fc
               ltac:(rewrite Tl; exists (qw_bytes_sp w); reflexivity)).
    - eapply TRS; [exact IH|]. exact (TBack _ _ _ _ _ _ (e_s2 S) e s2' B St2).
  Qed.

  Lemma ew_policy x w : ew_of hostv x = Some w -> exists rin, h2_req x = Some rin /\ NgxPolicy hostv rin (qw_full w).
  Proof.
    unfold ew_of, h2_req, ngx_v2_fwd. destruct (i_fs x) as [hs|]; [|discriminate].
    destruct (NgxH2.ngx_h2_section hs) as [[ps kept]|]; [|discriminate].
    destruct (H2Msg.ps_method ps) as [m|]; [|discriminate]. destruct (H2Msg.ps_path ps) as [t|]; [|discriminate].
    intros E. injection E as <-. eexists. split; [reflexivity|]. apply ngx_fwd_policy.
  Qed.

  Lemma f2_nth {X Y} (Pr : X -> Y -> Prop) l1 l2 i b :
    Forall2 Pr l1 l2 -> nth_error l2 i = Some b -> exists a, nth_error l1 i = Some a /\ Pr a b.
  Proof.
    intros F. revert i. induction F as [|a0 b0 l1 l2 Hp F IH]; intros [|i] E; cbn in E; try discriminate.
    - injection E as <-. exists a0. split; [reflexivity|exact Hp].
    - exact (IH i E).
  Qed.

  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full_ws req_sim qw_ok_ws_rt mr2.
  Hypothesis Hs2 : accept_stable mr2.

  (** F4: the back end's i-th request is the i-th finished stream's:
      that stream was started by nginx, its peer half ended, and the
      request nginx read off the stream's whole input is [R_h2]-related
      to the back end's; distinct back-end requests have distinct
      streams.  Bytes of a stream that never finished (reset while
      pending) are never taken as a request. *)
  Theorem early_corresp S : EReach S -> rt_ok (e_heads S) ->
    (forall i a, nth_error (s_got _ _ _ (e_s2 S)) i = Some a ->
       exists s x rin, nth_error (e_done S) i = Some (s, x) /\ In s (e_cm S) /\ In s (e_en S) /\
         h2_req x = Some rin /\ R_h2 hostv rin a) /\
    NoDup (map fst (e_done S)) /\
    length (s_got _ _ _ (e_s2 S)) <= length (e_done S).
  Proof.
    intros H Rt. pose proof (ereach_treach S H Rt) as T.
    destruct (stream_safe _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ T) as (_ & P & _).
    destruct (ereach_inv S H) as (I1 & I2 & I3 & _).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    split; [|split; [exact I2|rewrite (Forall2_length I1); exact Lg]].
    intros i a Ea. destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ P) i a Ea) as (v & Ev & Hs).
    apply nth_error_firstn_some in Ev. rewrite nth_error_map in Ev.
    destruct (nth_error (s_fwd _ _ _ (e_s2 S)) i) as [w|] eqn:Ew; [|discriminate Ev]. injection Ev as <-.
    destruct (f2_nth _ _ _ _ _ I1 Ew) as ([s x] & Ed & Hw). cbn in Hw.
    destruct (ew_policy _ _ Hw) as (rin & Er & Pol).
    pose proof (proj1 (Forall_forall _ _) I3 _ (nth_error_In _ _ Ed)) as [Ic Ie]. cbn in Ic, Ie.
    exists s, x, rin. split; [exact Ed|]. split; [exact Ic|]. split; [exact Ie|]. split; [exact Er|].
    exists (qw_full w). split; [exact Pol|exact Hs].
  Qed.
End Early.
