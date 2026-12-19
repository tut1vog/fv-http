(** * ngx_http_process_request_line: the loop as the caller state machine

    The contract ([process_line_spec]) says what the function does by the
    relation [Run S m E fin] over VST states ([xs]): [S] is [*r] and
    [r->header_in] at the top of the loop, [m] the model state its parser
    fields stand for.  [SpecLineCaller] is the same loop as a pure state
    machine over the client's byte stream ([cfg], [LStep]).  This file
    shows that every [Run] is simulated by finitely many [LStep]s.

    The representation [LRepS c S s] says where the pure state is in the
    VST state, and nothing more: [b->pos] is [c_pos]; the bytes [s] in
    [[start, last)] are the buffer [cbuf c]; the parser state is [c_m]
    (the index [m] of [Run]).  It is read off the contract's own
    relations, not chosen by hand:

    - [rd_proj]: a read that returned bytes ([RD], [0 < n]) is [LRead] of
      the new bytes, or nothing when the buffer still had bytes;
    - [again_proj]: the parser returning NGX_AGAIN ([parse_pre],
      [parse_upd]) is [LAgain];
    - [al_proj]: ngx_http_alloc_large_header_buffer returning NGX_OK
      ([AL], with [al_ok]) is [LClear] or [LMove] (relocP and [shift]
      agree because [request_start] is the model's);
    - [run_proj]: the whole loop, with what is left at the last caller
      state ([Last]): the handler returned (the request kept, its parser
      fields still standing for [c_m]), the parser returned NGX_OK and
      [Ok] went on, a parse error, or a full buffer;
    - [run_headers]: when the events hand the request to
      ngx_http_process_request_headers ([EvHeaders Sh]), the call that
      ended the line returned NGX_OK at a caller state reached by
      [LStep]s, its version is at least HTTP/1.0, and [Sh]'s buffer is
      that caller state's buffer with [b->pos] where the parse left it;
    - [run_headers_stream]: with [SpecLineCaller.line_caller], the same
      code, version and position as one call of the parser on the whole
      stream from the start of the request. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import VerifLib SpecHost SpecRequestLine SpecProcessLine
  SpecProcessLineMove SpecProcessLineOk.
From NginxFV Require Import ngx_http_process_request_line Verif_process_line_defs
  Verif_process_line_lemmas.
From NginxFV Require Import SpecLineCaller.

(** ** Lists *)

Lemma ubyte_inv (s : list byte) :
  map (fun v => match v with Vint i => Byte.repr (Int.unsigned i) | _ => Byte.zero end)
      (map Vubyte s) = s.
Proof.
  induction s as [|b s IH]; [reflexivity|]. cbn [map]. f_equal; [|exact IH].
  unfold Vubyte. pose proof (Byte.unsigned_range_2 b) as Hb. change Byte.max_unsigned with 255 in Hb.
  rewrite Int.unsigned_repr by rep_lia. apply Byte.repr_unsigned.
Qed.

Lemma ubyte_inj (s1 s2 : list byte) : map Vubyte s1 = map Vubyte s2 -> s1 = s2.
Proof. intro E. rewrite <- (ubyte_inv s1), <- (ubyte_inv s2), E. reflexivity. Qed.

Lemma ubyte_len (cts : list val) (s : list byte) :
  sublist 0 (Zlength s) cts = map Vubyte s -> Zlength s <= Zlength cts.
Proof.
  intro H. apply (f_equal (@Zlength val)) in H. rewrite Zlength_map in H.
  unfold sublist in H. rewrite skipn_O in H. rewrite !Zlength_correct in *.
  rewrite length_firstn in H. rewrite Nat2Z.id in H. lia.
Qed.

Lemma blen_skipn_z d (w : list Z) : 0 <= d <= blen w -> blen (skipn (Z.to_nat d) w) = blen w - d.
Proof. intros H. unfold blen in *. rewrite length_skipn. lia. Qed.

Lemma cbuf_read c more : 0 <= c_d c <= blen (c_w c) ->
  skipn (Z.to_nat (c_d c)) (c_w c ++ more) = cbuf c ++ more.
Proof.
  intros H. unfold cbuf. rewrite skipn_app.
  replace (Z.to_nat (c_d c) - length (c_w c))%nat with 0%nat by (unfold blen in H; lia).
  reflexivity.
Qed.

Lemma skipn_bytes_sub (s : list byte) a : 0 <= a <= Zlength s ->
  skipn (Z.to_nat a) (bytes s) = bytes (sublist a (Zlength s) s).
Proof.
  intros H. rewrite sublist_skip by lia. unfold bytes. rewrite skipn_map. reflexivity.
Qed.

(** ** Where the pure state is in the VST state *)

Definition LRepS (c : cfg) (S : xs) (s : list byte) : Prop :=
  let q := x_q S in
  c_pos c = q_pos q /\ 0 <= q_pos q <= q_last q /\ q_last q <= x_cap S <= Int64.max_signed /\
  flag (q_rdy q) /\ 0 <= c_d c <= blen (c_w c) /\
  cbuf c = bytes s /\ Zlength s = q_last q /\ sublist 0 (Zlength s) (q_cts q) = map Vubyte s.

Definition LRep (c : cfg) (S : xs) : Prop := exists s, LRepS c S s.

(** What the contract gives at the top of the loop gives the
    representation, for any stream whose suffix is the buffer. *)
Lemma line_inv_rep S s p0 x m o w d :
  line_inv S s p0 x m o -> 0 <= d <= blen w -> skipn (Z.to_nat d) w = bytes s ->
  LRepS (Cfg w d p0 x (q_pos (x_q S)) m) S s.
Proof.
  intros ((Hp & Hl & Hc & Hz) & Hcap & Hs & Hpre & HR & HP & _ & _ & _ & _ & Fe & Fr & Ft & _) Hd Hw.
  unfold LRepS, cbuf; cbn [c_pos c_d c_w]. repeat split; auto; lia.
Qed.

Lemma res_eq c S s m : LRepS c S s -> c_m c = m ->
  res_of s (q_pos (x_q S)) m = parse (cbuf c) (c_pos c) (c_m c).
Proof. intros (Hcp & _ & _ & _ & _ & Hb & _) Hm. unfold res_of. rewrite Hb, Hcp, Hm. reflexivity. Qed.

Definition nohdr (E : list ev) : Prop := forall Sh, ~ In (EvHeaders Sh) E.

Lemma nohdr_app E1 E2 : nohdr E1 -> nohdr E2 -> nohdr (E1 ++ E2).
Proof. intros H1 H2 Sh Hin. apply in_app_or in Hin. destruct Hin; [exact (H1 Sh H) | exact (H2 Sh H)]. Qed.

Lemma nohdr_logif lv e : (forall Sh, e <> EvHeaders Sh) -> nohdr (logif lv e).
Proof.
  intros He Sh Hin. unfold logif in Hin. destruct (7 <=? lv); cbn [In] in Hin; [|exact Hin].
  destruct Hin as [D|[]]. exact (He Sh D).
Qed.

Lemma nohdr_one e : (forall Sh, e <> EvHeaders Sh) -> nohdr [e].
Proof. intros He Sh [D|[]]. exact (He Sh D). Qed.

(** ** The read ([RD]) *)

Section Read.
Variables (t : Z) (rm ra : val) (F : fx).

(** A read that returned bytes: [LRead] of the bytes it appended (none
    when the buffer had bytes left). *)
Lemma rd_proj c S s n E S1 s1 m o :
  RD t rm ra F S n E S1 -> 0 < n -> LRepS c S s -> parse_pre S1 s1 m o ->
  nohdr E /\ exists c1, LStar c c1 /\ LRepS c1 S1 s1 /\ c_m c1 = c_m c.
Proof.
  intros (q' & -> & PP & PR & PA & PC & PRes & FL & RNG) Hn
         (Hcp & Hpl & Hcap & Fr & Hd & Hb & Hsl & Hsub) (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  cbn [x_q x_cap with_q] in *.
  destruct (FL ltac:(unfold NGX_ERROR; lia)) as (_ & Fr' & _).
  destruct (Z.lt_ge_cases (q_pos (x_q S)) (q_last (x_q S))) as [Hlt | Hge].
  - (* the buffer had bytes *)
    destruct (PP Hlt) as (_ & -> & ->).
    assert (Es : s1 = s).
    { apply ubyte_inj. rewrite <- P6, <- Hsub. f_equal. lia. }
    subst s1. split; [intros Sh []|].
    exists c. split; [apply LS0|]. split; [|reflexivity].
    unfold LRepS; cbn [x_q x_cap with_q]. repeat split; auto; lia.
  - assert (Heq : q_pos (x_q S) = q_last (x_q S)) by lia.
    destruct Fr as [R0 | R1].
    + exfalso.
      destruct (PA Heq [] (x_q S) E (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl)
        as (rc & _ & Hr & _).
      destruct (rc =? NGX_OK); unfold NGX_AGAIN, NGX_ERROR in Hr; lia.
    + destruct (PR Heq R1) as (k & out & rdy & ts & rest & HE & Hk).
      destruct (RNG Heq R1 k out rdy ts rest HE) as [Na | [Ne | Nz]].
      * subst k. exfalso.
        destruct (PA Heq [EvRecv (rbuf S) (rsize S) NGX_AGAIN out rdy ts]
                    (after_recv (x_q S) out rdy ts) rest) as (rc & _ & Hr & _).
        { right. split; auto. exists out, rdy, ts. auto. }
        { exact HE. }
        destruct (rc =? NGX_OK); unfold NGX_AGAIN, NGX_ERROR in Hr; lia.
      * exfalso. destruct (PC Heq R1 k out rdy ts rest HE (or_intror Ne)) as (Hr & _).
        unfold NGX_ERROR in Hr. lia.
      * destruct (Z.eq_dec k 0) as [K0 | K0].
        { exfalso. destruct (PC Heq R1 k out rdy ts rest HE (or_introl K0)) as (Hr & _).
          unfold NGX_ERROR in Hr. lia. }
        destruct (Hk ltac:(lia)) as (Hr & Hrest & Hfit & Hq' & Hpref & bs & Hbs).
        subst q' rest E. cbn [q_cts q_last q_pos q_err q_rdy q_ts q_act] in *.
        split; [apply nohdr_one; intros Sh D; discriminate D|].
        (* the bytes before are those of the buffer *)
        assert (A : sublist 0 (Zlength s) s1 = s).
        { apply ubyte_inj. rewrite <- sublist_map, <- P6, sublist_sublist00 by (pose proof (Zlength_nonneg s); lia).
          rewrite Hsl, Hpref, <- Hsl. exact Hsub. }
        assert (Es : s1 = s ++ sublist (Zlength s) (Zlength s1) s1).
        { rewrite <- A at 1. rewrite <- sublist_split by (pose proof (Zlength_nonneg s); lia).
          rewrite sublist_same by lia. reflexivity. }
        set (more := bytes (sublist (Zlength s) (Zlength s1) s1)).
        exists (Cfg (c_w c ++ more) (c_d c) (c_p0 c) (c_x c) (c_pos c) (c_m c)).
        split; [exact (LS1 _ _ _ (LRead c more) (LS0 _))|]. split; [|reflexivity].
        unfold LRepS, cbuf; cbn [x_q x_cap with_q c_w c_d c_pos q_pos q_last q_rdy q_cts].
        rewrite (cbuf_read c more Hd).
        assert (Lw : blen (c_w c) <= blen (c_w c ++ more)) by (unfold blen; rewrite length_app; lia).
        repeat split; try assumption; try lia.
        rewrite Hb. subst more. rewrite <- bytes_app, <- Es. reflexivity.
Qed.

(** A read that returned NGX_AGAIN: the handler returns with the buffer
    as it was. *)
Lemma rd_again c S s E S1 :
  RD t rm ra F S NGX_AGAIN E S1 -> LRepS c S s -> LRepS c S1 s.
Proof.
  intros (q' & -> & PP & PR & PA & PC & PRes & FL & RNG) (Hcp & Hpl & Hcap & Fr & Hd & Hb & Hsl & Hsub).
  cbn [x_q x_cap with_q] in *.
  destruct (FL ltac:(unfold NGX_AGAIN, NGX_ERROR; lia)) as (_ & Fr' & _).
  pose proof (ubyte_len _ _ Hsub) as Hlen.
  assert (Hq' : q_pos q' = q_pos (x_q S) /\ q_last q' = q_last (x_q S) /\
                sublist 0 (q_last (x_q S)) (q_cts q') = sublist 0 (q_last (x_q S)) (q_cts (x_q S))).
  { destruct (Z.lt_ge_cases (q_pos (x_q S)) (q_last (x_q S))) as [Hlt | Hge].
    { destruct (PP Hlt) as (Hr & _ & _). unfold NGX_AGAIN in Hr. lia. }
    assert (Heq : q_pos (x_q S) = q_last (x_q S)) by lia.
    assert (Hok : forall rc, NGX_AGAIN = (if rc =? NGX_OK then NGX_AGAIN else NGX_ERROR) -> rc = NGX_OK).
    { intros rc Hr. destruct (Z.eqb_spec rc NGX_OK); auto. unfold NGX_AGAIN, NGX_ERROR in *. lia. }
    destruct Fr as [R0 | R1].
    - destruct (PA Heq [] (x_q S) E (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl)
        as (rc & _ & Hr & Hq).
      rewrite (Hq (Hok rc Hr)). unfold set_ts; cbn [q_pos q_last q_cts]. auto.
    - destruct (PR Heq R1) as (n & out & rdy & ts & rest & HE & Hn).
      destruct (RNG Heq R1 n out rdy ts rest HE) as [Na | [Ne | Nz]].
      + subst n.
        destruct (PA Heq [EvRecv (rbuf S) (rsize S) NGX_AGAIN out rdy ts]
                    (after_recv (x_q S) out rdy ts) rest) as (rc & _ & Hr & Hq).
        { right. split; auto. exists out, rdy, ts. auto. }
        { exact HE. }
        rewrite (Hq (Hok rc Hr)). unfold set_ts, after_recv; cbn [q_pos q_last q_cts].
        split; [reflexivity|]. split; [reflexivity|].
        rewrite sublist0_app1 by (rewrite Zlength_sublist; lia).
        rewrite sublist_sublist00 by lia. reflexivity.
      + exfalso. destruct (PC Heq R1 n out rdy ts rest HE (or_intror Ne)) as (Hr & _).
        unfold NGX_AGAIN, NGX_ERROR in *. lia.
      + destruct (Z.eq_dec n 0) as [N0 | N0].
        { exfalso. destruct (PC Heq R1 n out rdy ts rest HE (or_introl N0)) as (Hr & _).
          unfold NGX_AGAIN, NGX_ERROR in *. lia. }
        exfalso. destruct (Hn ltac:(lia)) as (Hr & _). unfold NGX_AGAIN in *. lia. }
  destruct Hq' as (Q1 & Q2 & Q3).
  unfold LRepS; cbn [x_q x_cap with_q]. rewrite Q1, Q2.
  repeat split; try assumption; try lia. rewrite Hsl, Q3, <- Hsl. exact Hsub.
Qed.

(** A read that returned NGX_AGAIN or NGX_ERROR records no hand-over to
    the header handler. *)
Lemma rd_stop_nohdr S res E S1 :
  RD t rm ra F S res E S1 -> res = NGX_AGAIN \/ res = NGX_ERROR ->
  0 <= q_pos (x_q S) <= q_last (x_q S) -> flag (q_rdy (x_q S)) -> nohdr E.
Proof.
  intros (q' & -> & PP & PR & PA & PC & PRes & FL & RNG) Hres Hpl Fr.
  assert (Rest : forall rc, nohdr ((if q_ts (x_q S) =? 0 then [EvAddTimer t] else []) ++
              [EvHandleRead 0 rc] ++
              (if rc =? NGX_OK then [] else [EvClose 500 (with_q S (set_ts 1 (x_q S)))]))).
  { intros rc. apply nohdr_app; [destruct (q_ts (x_q S) =? 0); [apply nohdr_one; discriminate | intros Sh []]|].
    apply nohdr_app; [apply nohdr_one; discriminate|].
    destruct (rc =? NGX_OK); [intros Sh []|apply nohdr_one; discriminate]. }
  destruct (Z.lt_ge_cases (q_pos (x_q S)) (q_last (x_q S))) as [Hlt | Hge].
  { destruct (PP Hlt) as (Hr & _ & _). unfold NGX_AGAIN, NGX_ERROR in Hres. lia. }
  assert (Heq : q_pos (x_q S) = q_last (x_q S)) by lia.
  destruct Fr as [R0 | R1].
  - destruct (PA Heq [] (x_q S) E (or_introl (conj R0 (conj eq_refl eq_refl))) eq_refl)
      as (rc & Hr & _).
    cbn [app] in Hr. rewrite Hr. exact (Rest rc).
  - destruct (PR Heq R1) as (n & out & rdy & ts & rest & HE & Hn).
    subst E. apply (nohdr_app [_] rest); [apply nohdr_one; discriminate|].
    destruct (RNG Heq R1 n out rdy ts rest eq_refl) as [Na | [Ne | Nz]].
    + subst n.
      destruct (PA Heq [EvRecv (rbuf S) (rsize S) NGX_AGAIN out rdy ts]
                  (after_recv (x_q S) out rdy ts) rest) as (rc & Hr & _).
      { right. split; auto. exists out, rdy, ts. auto. }
      { reflexivity. }
      rewrite Hr. apply nohdr_app; [destruct (q_ts (after_recv (x_q S) out rdy ts) =? 0);
                                     [apply nohdr_one; discriminate | intros Sh []]|].
      apply nohdr_app; [apply nohdr_one; discriminate|].
      destruct (rc =? NGX_OK); [intros Sh []|apply nohdr_one; discriminate].
    + destruct (PC Heq R1 n out rdy ts rest eq_refl (or_intror Ne)) as (_ & Hr).
      rewrite Hr. apply nohdr_app; [|apply nohdr_one; discriminate].
      destruct (andb (n =? 0) (7 <=? f_lvl F)); [apply nohdr_one; discriminate | intros Sh []].
    + destruct (Z.eq_dec n 0) as [N0 | N0].
      * destruct (PC Heq R1 n out rdy ts rest eq_refl (or_introl N0)) as (_ & Hr).
        rewrite Hr. apply nohdr_app; [|apply nohdr_one; discriminate].
        destruct (andb (n =? 0) (7 <=? f_lvl F)); [apply nohdr_one; discriminate | intros Sh []].
      * exfalso. destruct (Hn ltac:(lia)) as (Hr & _).
        unfold NGX_AGAIN, NGX_ERROR in Hres. lia.
Qed.

End Read.

(** ** The parse that returns NGX_AGAIN *)

Lemma parse_again_pos bs pos m : 0 <= pos <= blen bs -> r_rc (parse bs pos m) = NGX_AGAIN ->
  r_pos (parse bs pos m) = Some (blen bs) /\
  r_state (parse bs pos m) = Some (sst_code (s_q (r_st (parse bs pos m)))).
Proof.
  intros Hp A. unfold parse in *. destruct (rc_again _ _ _ _ A) as (k' & m' & E). rewrite E.
  cbn [finish r_pos r_state r_st]. split; [|reflexivity].
  pose proof (run_pos bs pos (skipn (Z.to_nat pos) bs) m) as P. rewrite E, length_skipn in P.
  assert (Z.of_nat (Z.to_nat pos) = pos) by (apply Z2Nat.id; lia).
  unfold blen in *. f_equal. lia.
Qed.

Lemma parse_upd_q S s m o :
  x_q (parse_upd S s m o) =
  RQ (q_err (x_q S)) (q_rdy (x_q S)) (q_ts (x_q S)) (q_act (x_q S))
     (pos_after (q_pos (x_q S)) (res_of s (q_pos (x_q S)) m)) (q_last (x_q S))
     (sublist 0 (q_last (x_q S)) (q_cts (x_q S)) ++ Zrepeat Vundef (x_cap S - q_last (x_q S))).
Proof. reflexivity. Qed.

Lemma again_proj c S1 s1 m o :
  LRepS c S1 s1 -> c_m c = m -> parse_pre S1 s1 m o ->
  r_rc (res_of s1 (q_pos (x_q S1)) m) = NGX_AGAIN ->
  let c2 := Cfg (c_w c) (c_d c) (c_p0 c) (c_x c) (blen (cbuf c))
                (r_st (parse (cbuf c) (c_pos c) (c_m c))) in
  LStep c c2 /\ LRepS c2 (parse_upd S1 s1 m o) s1 /\
  c_m c2 = r_st (res_of s1 (q_pos (x_q S1)) m) /\ c_pos c2 = blen (cbuf c2) /\
  q_pos (x_q (parse_upd S1 s1 m o)) = Zlength s1 /\
  p_state (x_P (parse_upd S1 s1 m o)) = vl (sst_code (s_q (c_m c2))).
Proof.
  intros Rp Hm PP A c2.
  pose proof (res_eq _ _ _ _ Rp Hm) as Er.
  pose proof Rp as (Hcp & Hpl & Hcap & Fr & Hd & Hb & Hsl & Hsub).
  pose proof PP as (P1 & P2 & P3 & P4 & P5 & P6 & P7).
  pose proof (ubyte_len _ _ Hsub) as Hlen.
  assert (Hr : 0 <= c_pos c <= blen (cbuf c)) by (rewrite Hb, blen_bytes; lia).
  rewrite Er in A.
  destruct (parse_again_pos _ _ _ Hr A) as (Rpos0 & Rst).
  assert (Rpos : r_pos (parse (cbuf c) (c_pos c) (c_m c)) = Some (Zlength s1))
    by (rewrite Rpos0, Hb, blen_bytes; reflexivity).
  assert (Hc2 : c_m c2 = r_st (res_of s1 (q_pos (x_q S1)) m)) by (rewrite Er; reflexivity).
  assert (Hq2 : q_pos (x_q (parse_upd S1 s1 m o)) = Zlength s1).
  { rewrite parse_upd_q. cbn [q_pos]. unfold pos_after. rewrite Er, Rpos. reflexivity. }
  split; [apply LAgain; exact A|].
  split.
  { assert (Bc2 : cbuf c2 = cbuf c) by reflexivity.
    unfold LRepS. rewrite Hq2, parse_upd_q, Bc2. cbn [q_pos q_last q_cts q_rdy x_cap parse_upd].
    change (c_pos c2) with (blen (cbuf c)). change (c_d c2) with (c_d c).
    change (c_w c2) with (c_w c). rewrite Hb, blen_bytes.
    repeat split; try assumption; try lia.
    rewrite sublist0_app1 by (rewrite Zlength_sublist; lia).
    rewrite sublist_sublist00 by lia. exact Hsub. }
  split; [exact Hc2|].
  split; [reflexivity|].
  split; [exact Hq2|].
  rewrite Hc2. unfold parse_upd; cbn [x_P pf_rep p_state]. unfold opt_l.
  rewrite <- (res_eq _ _ _ _ Rp Hm) in Rst. rewrite Rst. reflexivity.
Qed.

(** ** ngx_http_alloc_large_header_buffer returning NGX_OK *)

Lemma al_proj c2 S2 s1 m' S3 :
  LRepS c2 S2 s1 -> c_m c2 = m' -> c_pos c2 = blen (cbuf c2) ->
  p_state (x_P S2) = vl (sst_code (s_q m')) ->
  AL S2 NGX_OK S3 -> al_ok S2 m' ->
  exists c3, LStep c2 c3 /\ LRep c3 S3 /\ c_m c3 = al_st m'.
Proof.
  intros Rp Hm Hfull Hst (A0 & A1) (Hb & Hal).
  pose proof Rp as (Hcp & Hpl & Hcap & Fr & Hd & Hbuf & Hsl & Hsub).
  assert (Lb : blen (cbuf c2) = blen (c_w c2) - c_d c2) by (apply blen_skipn_z; lia).
  assert (Hpos : c_pos c2 = Zlength s1) by (rewrite Hfull, Hbuf, blen_bytes; reflexivity).
  destruct (eq_dec (p_state (x_P S2)) (vl 0)) as [E0 | E0].
  - (* emptied (post-crlf) *)
    destruct (A0 E0) as [_ ->].
    assert (Q : s_q m' = QStart) by (apply state0; rewrite <- Hst; exact E0).
    exists (Cfg (c_w c2) (c_d c2 + c_pos c2) 0 (s_rs (c_m c2)) 0 (c_m c2)).
    split; [apply LClear; [exact Hfull | rewrite Hm; exact Q]|].
    split; [|cbn [c_m]; rewrite Hm; unfold al_st; rewrite Q; reflexivity].
    exists []. unfold LRepS, with_q, cbuf; cbn [x_q x_cap q_pos q_last q_cts q_rdy c_pos c_w c_d].
    assert (Ew : skipn (Z.to_nat (c_d c2 + c_pos c2)) (c_w c2) = []).
    { apply skipn_all2. unfold blen in *. lia. }
    rewrite Ew. repeat split; try assumption; try lia.
  - (* moved (post-copy, post-relocate) *)
    assert (Q : s_q m' <> QStart) by (intro Q; apply E0; rewrite Hst, Q; reflexivity).
    destruct Hal as [Q' | (a & Ea & Hrs & Har)]; [contradiction|].
    destruct (A1 E0) as [[D _] | [[D _] | [_ (a' & hb' & st' & cap' & cts' & P' & Ha & Ha2 & Hcap3 & Hz & Hsub3 & Hrel & ->)]]];
      try (unfold NGX_OK, NGX_DECLINED, NGX_ERROR in D; lia).
    assert (a' = a).
    { apply (offset_inj (x_st S2)); [exact Hb| |congruence].
      assert (Int64.max_signed = 9223372036854775807) by reflexivity.
      change Ptrofs.modulus with 18446744073709551616. lia. }
    subst a'.
    exists (Cfg (c_w c2) (c_d c2 + a) 0 PNull (c_pos c2 - a) (shift a (c_m c2))).
    split; [apply LMove; [exact Hfull | rewrite Hm; exact Q | rewrite Hm; exact Ea]|].
    split.
    + exists (sublist a (Zlength s1) s1).
      unfold LRepS, cbuf; cbn [x_q x_cap q_pos q_last q_cts q_rdy c_pos c_w c_d].
      assert (Esk : skipn (Z.to_nat (c_d c2 + a)) (c_w c2) = skipn (Z.to_nat a) (cbuf c2)).
      { unfold cbuf. rewrite skipn_skipn. f_equal. lia. }
      rewrite Esk, Hbuf, skipn_bytes_sub by lia.
      rewrite Zlength_sublist by lia.
      repeat split; try assumption; try lia.
      replace (Zlength s1 - a) with (q_pos (x_q S2) - a) by lia. rewrite Hsub3.
      rewrite <- Hcp, Hpos.
      replace (sublist a (Zlength s1) (q_cts (x_q S2)))
        with (sublist a (Zlength s1) (sublist 0 (Zlength s1) (q_cts (x_q S2)))).
      * rewrite Hsub, sublist_map. reflexivity.
      * rewrite sublist_sublist by lia. f_equal; lia.
    + cbn [c_m]. rewrite Hm. unfold al_st. rewrite Ea.
      destruct (s_q m'); try reflexivity; exfalso; apply Q; reflexivity.
Qed.

(** ** The loop *)

Section Proj.
Variables (t : Z) (rm ra : val) (F : fx) (gv : globals).

(** What is left at the last caller state [c] of a [Run]. *)
Inductive Last (c : cfg) : list ev -> option xs -> Prop :=
  | last_stop E fin :
      (* the read returned NGX_AGAIN (the request kept, still standing for
         [c_m c]) or NGX_ERROR *)
      nohdr E ->
      (forall S', fin = Some S' -> LRep c S' /\ exists s p0 x o, line_inv S' s p0 x (c_m c) o) ->
      Last c E fin
  | last_ok S1 s o E2 fin :
      (* the line: NGX_OK, then [Ok] *)
      LRepS c S1 s -> parse_pre S1 s (c_m c) o ->
      r_rc (parse (cbuf c) (c_pos c) (c_m c)) = NGX_OK ->
      Ok F gv (parse_upd S1 s (c_m c) o) (r_st (parse (cbuf c) (c_pos c) (c_m c)))
         (match r_version (parse (cbuf c) (c_pos c) (c_m c)) with Some v => v | None => 0 end)
         E2 fin ->
      Last c E2 fin
  | last_err E :
      (* a parse error *)
      r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_OK ->
      r_rc (parse (cbuf c) (c_pos c) (c_m c)) <> NGX_AGAIN -> nohdr E -> Last c E None
  | last_full S1 s E :
      (* NGX_AGAIN on a full buffer: too long, or no memory *)
      LRepS c S1 s -> r_rc (parse (cbuf c) (c_pos c) (c_m c)) = NGX_AGAIN ->
      Zlength s = x_cap S1 -> nohdr E -> Last c E None.

Theorem run_proj S m E fin : Run t rm ra F gv S m E fin ->
  forall c, LRep c S -> c_m c = m ->
  exists c' Ep Et, LStar c c' /\ E = Ep ++ Et /\ nohdr Ep /\ Last c' Et fin.
Proof.
  induction 1 as
    [S m res E S' HRD Hres HLI
    |S m n E1 S1 s o E2 fin HRD Hn PP Eok HOk
    |S m n E1 S1 s o rc HRD Hn PP Erc Nok Na
    |S m n E1 S1 s o E2 fin HRD Hn PP Ea Hnf HRn IH
    |S m n E1 S1 s o S3 HRD Hn PP Ea Hf HAL
    |S m n E1 S1 s o HRD Hn PP Ea Hf HAL
    |S m n E1 S1 s o S3 E2 fin HRD Hn PP Ea Hf HAL Hal HRn IH];
    intros c (s0 & Rp) Hm.
  - (* the read returned NGX_AGAIN or NGX_ERROR *)
    pose proof Rp as (_ & Hpl & _ & Fr & _).
    exists c, [], E. split; [apply LS0|]. split; [reflexivity|]. split; [intros Sh []|].
    apply last_stop; [exact (rd_stop_nohdr t rm ra F S res E S' HRD Hres Hpl Fr)|].
    intros S'' Hf. destruct Hres as [-> | ->]; cbn in Hf; [|discriminate Hf].
    injection Hf as <-. split; [exists s0; exact (rd_again t rm ra F c S s0 E S' HRD Rp)|].
    rewrite Hm. exact (HLI eq_refl).
  - (* NGX_OK *)
    destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1).
    rewrite Hm in M1. pose proof (res_eq _ _ _ _ R1 M1) as Er.
    exists c1, E1, E2. split; [exact L1|]. split; [reflexivity|]. split; [exact NH|].
    rewrite <- M1 in PP, HOk, Eok, Er. rewrite Er in Eok, HOk.
    exact (last_ok c1 S1 s o E2 fin R1 PP Eok HOk).
  - (* a parse error *)
    destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1).
    rewrite Hm in M1. pose proof (res_eq _ _ _ _ R1 M1) as Er.
    exists c1, E1; eexists. split; [exact L1|]. split; [reflexivity|]. split; [exact NH|].
    rewrite Er in Erc. subst rc.
    apply last_err; [exact Nok | exact Na|].
    apply nohdr_app; [apply nohdr_logif; discriminate | apply nohdr_one; discriminate].
  - (* NGX_AGAIN, room left *)
    destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1).
    rewrite Hm in M1.
    destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (St & R2 & M2 & _).
    destruct (IH _ (ex_intro _ s R2) M2) as (c' & Ep & Et & L' & -> & NH' & La).
    exists c', (E1 ++ Ep), Et. split; [exact (lstar_trans _ _ _ L1 (LS1 _ _ _ St L'))|].
    split; [rewrite app_assoc; reflexivity|]. split; [exact (nohdr_app _ _ NH NH')|]. exact La.
  - (* no memory *)
    destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1).
    rewrite Hm in M1. pose proof (res_eq _ _ _ _ R1 M1) as Er.
    destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (_ & _ & _ & _ & Hq2 & _).
    exists c1, E1; eexists. split; [exact L1|]. split; [reflexivity|]. split; [exact NH|].
    apply (last_full c1 S1 s); [exact R1 | rewrite <- Er; exact Ea | rewrite <- Hq2; exact Hf|].
    apply nohdr_one; discriminate.
  - (* too long *)
    destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1).
    rewrite Hm in M1. pose proof (res_eq _ _ _ _ R1 M1) as Er.
    destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (_ & _ & _ & _ & Hq2 & _).
    exists c1, E1; eexists. split; [exact L1|]. split; [reflexivity|]. split; [exact NH|].
    apply (last_full c1 S1 s); [exact R1 | rewrite <- Er; exact Ea | rewrite <- Hq2; exact Hf|].
    apply nohdr_app; [apply nohdr_logif; discriminate | apply nohdr_one; discriminate].
  - (* the buffer emptied or the line moved *)
    destruct (rd_proj t rm ra F c S s0 n E1 S1 s m o HRD Hn Rp PP) as (NH & c1 & L1 & R1 & M1).
    rewrite Hm in M1.
    destruct (again_proj c1 S1 s m o R1 M1 PP Ea) as (St & R2 & M2 & Pf & _ & Pst).
    rewrite M2 in Pst.
    destruct (al_proj _ _ _ _ _ R2 M2 Pf Pst HAL Hal) as (c3 & St3 & R3 & M3).
    destruct (IH c3 R3 M3) as (c' & Ep & Et & L' & -> & NH' & La).
    exists c', (E1 ++ Ep), Et.
    split; [exact (lstar_trans _ _ _ L1 (LS1 _ _ _ St (LS1 _ _ _ St3 L')))|].
    split; [rewrite app_assoc; reflexivity|]. split; [exact (nohdr_app _ _ NH NH')|]. exact La.
Qed.

(** ** The hand-over to ngx_http_process_request_headers *)

Definition qsame (S S' : xs) : Prop :=
  q_pos (x_q S') = q_pos (x_q S) /\ q_last (x_q S') = q_last (x_q S) /\
  q_cts (x_q S') = q_cts (x_q S).

Lemma next_hdr S ver E fin Sh : Next F gv S ver E fin -> In (EvHeaders Sh) E ->
  1000 <= ver /\ qsame S Sh.
Proof.
  intros H Hin. destruct H; cbn [In] in Hin.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[D|[]]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]. injection D as <-. split; [assumption|].
    split; [reflexivity|]. split; reflexivity.
Qed.

Lemma host_hdr S m ver E fin Sh : Host F gv S m ver E fin -> In (EvHeaders Sh) E ->
  1000 <= ver /\ qsame S Sh.
Proof.
  intros H Hin. destruct H.
  - eapply next_hdr; eassumption.
  - exfalso. apply in_app_or in Hin. destruct Hin as [Hin|Hin].
    + assert (N : nohdr (logif (f_lvl F) (EvLog 7 0 (gv ___stringlit_6))))
        by (apply nohdr_logif; intros ? D; discriminate D).
      exact (N Sh Hin).
    + destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|Hin]; [discriminate D|].
    exact (next_hdr _ _ _ _ _ H4 Hin).
Qed.

Lemma ok_q S m qu pl ux ars :
  qsame S (schema_set (with_uri (line_set S m) qu pl ux ars) m).
Proof. unfold schema_set. destruct (s_se m); repeat split; reflexivity. Qed.

Lemma ok_hdr S m ver E fin Sh : Ok F gv S m ver E fin -> In (EvHeaders Sh) E ->
  1000 <= ver /\ qsame S Sh.
Proof.
  intros H Hin. destruct H as [rc Hrc | qu pl ux ars E fin HH].
  - destruct Hin as [D|[]]; discriminate D.
  - destruct Hin as [D|Hin]; [discriminate D|].
    destruct (host_hdr _ _ _ _ _ _ HH Hin) as (Hv & Q1 & Q2 & Q3).
    destruct (ok_q S m qu pl ux ars) as (O1 & O2 & O3).
    split; [exact Hv|]. unfold qsame. rewrite Q1, Q2, Q3. auto.
Qed.

(** The events hand [Sh] to the header handler: the line ended with
    NGX_OK at a caller state [c'] reached by [LStep]s, HTTP/1.0 or later,
    and [Sh]'s buffer is the caller's buffer with [b->pos] where the parse
    left it. *)
Theorem run_headers S m E fin c Sh : Run t rm ra F gv S m E fin ->
  LRep c S -> c_m c = m -> In (EvHeaders Sh) E ->
  exists c' s, LStar c c' /\ cbuf c' = bytes s /\
    let R := parse (cbuf c') (c_pos c') (c_m c') in
    r_rc R = NGX_OK /\ 1000 <= (match r_version R with Some v => v | None => 0 end) /\
    q_pos (x_q Sh) = pos_after (c_pos c') R /\ q_last (x_q Sh) = Zlength s /\
    sublist 0 (Zlength s) (q_cts (x_q Sh)) = map Vubyte s.
Proof.
  intros HR Rp Hm Hin.
  destruct (run_proj S m E fin HR c Rp Hm) as (c' & Ep & Et & L & -> & NH & La).
  apply in_app_or in Hin. destruct Hin as [Hin|Hin]; [destruct (NH Sh Hin)|].
  destruct La as [E' fin' NH' _ | S1 s o E2 fin' R1 PP Eok HOk | E' _ _ NH' | S1 s E' _ _ _ NH'];
    try destruct (NH' Sh Hin).
  destruct (ok_hdr _ _ _ _ _ _ HOk Hin) as (Hv & Q1 & Q2 & Q3).
  pose proof R1 as (Hcp & Hpl & Hcap & Fr & Hd & Hb & Hsl & Hsub).
  pose proof (ubyte_len _ _ Hsub) as Hlen.
  exists c', s. split; [exact L|]. split; [exact Hb|]. cbv zeta.
  split; [exact Eok|]. split; [exact Hv|].
  rewrite Q1, Q2, Q3, parse_upd_q. cbn [q_pos q_last q_cts].
  split; [rewrite <- Hcp; unfold res_of; rewrite <- Hb; reflexivity|].
  split; [lia|].
  rewrite sublist0_app1 by (rewrite Zlength_sublist; lia).
  rewrite sublist_sublist00 by lia. exact Hsub.
Qed.

(** From the start of a request at offset [p0] of the bytes [s0] in the
    buffer (the contract's precondition with a fresh parser state): the
    call that handed the request over returned the code and version of one
    call on the whole stream [w] the client sent, and [b->pos] stands at
    the same byte of it ([SpecLineCaller.line_caller]). *)
Theorem run_headers_stream S0 s0 p0 o E fin Sh :
  line_inv S0 s0 p0 PNull fresh o -> q_pos (x_q S0) = p0 ->
  Run t rm ra F gv S0 fresh E fin -> In (EvHeaders Sh) E ->
  exists c' s,
    LStar (Cfg (bytes s0) 0 p0 PNull p0 fresh) c' /\ cbuf c' = bytes s /\
    let R := parse (cbuf c') (c_pos c') (c_m c') in
    let G := parse (c_w c') p0 fresh in
    r_rc G = NGX_OK /\ r_rc R = NGX_OK /\
    1000 <= (match r_version G with Some v => v | None => 0 end) /\ r_version R = r_version G /\
    r_pos G = option_map (fun k => k + c_d c') (r_pos R) /\
    q_pos (x_q Sh) = pos_after (c_pos c') R /\ q_last (x_q Sh) = Zlength s /\
    sublist 0 (Zlength s) (q_cts (x_q Sh)) = map Vubyte s.
Proof.
  intros LI Hp HR Hin.
  assert (Hd : 0 <= 0 <= blen (bytes s0)) by (unfold blen; lia).
  pose proof (line_inv_rep S0 s0 p0 PNull fresh o (bytes s0) 0 LI Hd eq_refl) as Rp.
  rewrite Hp in Rp.
  destruct (run_headers S0 fresh E fin _ Sh HR (ex_intro _ s0 Rp) eq_refl Hin)
    as (c' & s & L & Hb & Eok & Hv & Hq).
  assert (Hp0 : 0 <= p0 <= blen (bytes s0)).
  { pose proof LI as (_ & _ & _ & _ & HRc & _). pose proof HRc as (H1 & H2 & _). lia. }
  assert (Na : r_rc (parse (cbuf c') (c_pos c') (c_m c')) <> NGX_AGAIN)
    by (rewrite Eok; unfold NGX_OK, NGX_AGAIN; lia).
  destruct (line_caller p0 (bytes s0) c' Hp0 L Na) as (E1 & E2 & E3). cbv zeta in E1, E2, E3.
  exists c', s. split; [exact L|]. split; [exact Hb|]. cbv zeta.
  rewrite <- E1, <- E2. split; [exact Eok|]. split; [exact Eok|]. split; [exact Hv|].
  split; [reflexivity|]. split; [exact E3|]. exact Hq.
Qed.

End Proj.
