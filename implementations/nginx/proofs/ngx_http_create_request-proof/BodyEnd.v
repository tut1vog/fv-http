(** * From the end of the body to the next request (IV241-IV249)

    Two places in the life of one request on a kept connection:

    - A: the header is parsed, and the body has not been touched:
      [BodyEntry], at the call of [ngx_http_discard_request_body(r)].  The
      buffer [r->header_in] holds [w], and [pos] is behind the first [h]
      bytes, the ones that the parser consumed;
    - B: the request is over: [Handoff.KeepEntry], at the call of
      [ngx_http_set_keepalive(r)].  The buffer holds [w'], and [pos] is
      behind [k] bytes.

    [Unread ge m r u]: the C expressions [r->header_in->pos] and
    [r->header_in->last] enclose the bytes [u].  It is a function of the
    memory ([unread_det]), so it compares buffers that begin at different
    places, or that are different buffers.

    - [body_left]: after the call at A, [Unread] is [skipn (h + Z.to_nat cl) w];
    - [body_handoff]: if the places that [Unread] reads are then unchanged
      up to B ([Held]), [skipn k w' = skipn (h + Z.to_nat cl) w] there;
    - [body_next]: so the next request reads [skipn (h + Z.to_nat cl) w];
    - [copy_left], [copy_handoff], [copy_next]: the same for a body read
      into a buffer of its own, from the call of
      [ngx_http_copy_pipelined_header(r, buf)] on.

    The equation itself is in no premise.  [Held] is one across stages: the
    control path between the two calls is not verified. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem InitRun CreateRun Cells KeepRun Handoff Walk BodyRun CopyRun.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What is unread (IV244) *)

Definition from_req (ge : genv) (m : mem) (r : val) (a : expr) (v : val) : Prop := eval_expr ge empty_env (PTree.set _r r (PTree.empty val)) m a v.
Definition e_hb : expr := Efield (Ederef (Etempvar _r (tptr treq)) treq) _header_in (tptr tbuf).
Definition e_hbuf (f : ident) : expr := Efield (Ederef e_hb tbuf) f (tptr tuchar).

Definition Unread (ge : genv) (m : mem) (r : val) (u : list Z) : Prop :=
  exists b op ol, from_req ge m r (e_hbuf _pos) (Vptr b op) /\ from_req ge m r (e_hbuf _last) (Vptr b ol) /\
    Ptrofs.unsigned ol = Ptrofs.unsigned op + Z.of_nat (length u) /\ Bytes m b (Ptrofs.unsigned op) u.

Lemma bytes_det m b o : forall w w', length w = length w' -> Bytes m b o w -> Bytes m b o w' -> w = w'.
Proof.
  intros w w' Len B B'. apply nth_error_ext. intros j. destruct (nth_error w j) as [z|] eqn:N.
  - destruct (nth_error w' j) as [z'|] eqn:N'; [|apply nth_error_None in N'; assert (nth_error w j <> None) as H by congruence; apply nth_error_Some in H; lia].
    destruct (B _ _ N) as [Rz Lz]. destruct (B' _ _ N') as [Rz' Lz']. assert (X : Int.repr z = Int.repr z') by congruence. f_equal.
    apply (f_equal Int.unsigned) in X. rewrite !Int.unsigned_repr in X by (change Int.max_unsigned with 4294967295; lia). exact X.
  - apply nth_error_None in N. symmetry. apply nth_error_None. lia.
Qed.
Lemma unread_det ge m r u u' : Unread ge m r u -> Unread ge m r u' -> u = u'.
Proof.
  intros (b & op & ol & P & L & E & B) (b' & op' & ol' & P' & L' & E' & B').
  pose proof (expr_det _ _ _ _ _ _ _ P P') as X. injection X as <- <-. pose proof (expr_det _ _ _ _ _ _ _ L L') as X. injection X as <-.
  apply (bytes_det m b (Ptrofs.unsigned op)); [lia|exact B|exact B'].
Qed.

(** The places that [Unread] reads: [r->header_in], [pos] and [last] of that
    buffer, the bytes between them. *)
Definition reads (ge : genv) (m : mem) (r : val) (b : block) (z : Z) : Prop :=
  inr (rgo r 96 8) b z \/ (exists hb, from_req ge m r e_hb hb /\ inr (rg hb 16) b z) \/
  exists op ol, from_req ge m r (e_hbuf _pos) (Vptr b op) /\ from_req ge m r (e_hbuf _last) (Vptr b ol) /\ Ptrofs.unsigned op <= z < Ptrofs.unsigned ol.
(** [m1] and [m2] agree there, in contents and permissions.  This compares
    two memories; that nothing was written in between is not said. *)
Definition Held (ge : genv) (r : val) (m1 m2 : mem) : Prop := Mem.unchanged_on (reads ge m1 r) m1 m2.

(** The same by regions. *)
Record Placed (m : mem) (r hb : val) (b : block) (op : ptrofs) (u : list Z) : Prop := mkPlaced {
  pl_r : fits_in r 1344; pl_b : fits_in hb 80;
  pl_len : Ptrofs.unsigned op + Z.of_nat (length u) <= Ptrofs.max_unsigned;
  pl_hin : Facts m (rg r 1344) [(96, Mint64, is hb)];
  pl_ends : Facts m (rg hb 80) [(0, Mint64, is (Vptr b op)); (8, Mint64, is (Vptr b (Ptrofs.repr (Ptrofs.unsigned op + Z.of_nat (length u)))))];
  pl_bytes : Bytes m b (Ptrofs.unsigned op) u }.

Section End.
  Variable ge : genv.
  Hypothesis Cv : genv_cenv ge = cenv.

  Lemma placed_exprs m r hb b op u : Placed m r hb b op u -> from_req ge m r e_hb hb /\ from_req ge m r (e_hbuf _pos) (Vptr b op) /\
    from_req ge m r (e_hbuf _last) (Vptr b (Ptrofs.repr (Ptrofs.unsigned op + Z.of_nat (length u)))).
  Proof.
    intros [Fr Fb _ Hr Hb _]. destruct r as [| | | | |br o]; try contradiction. destruct hb as [| | | | |bu ou]; try contradiction.
    assert (E0 : eval_expr ge empty_env (PTree.set _r (Vptr br o) (PTree.empty val)) m (Etempvar _r (tptr treq)) (Vptr br o)) by (apply eval_Etempvar; apply PTree.gss).
    assert (E1 : from_req ge m (Vptr br o) e_hb (Vptr bu ou)).
    { eapply field_read; [exact E0|..]; [reflexivity|rewrite (foff_ce _ Cv); vm_compute; reflexivity|reflexivity|exact Fr|exact Hr|left; reflexivity]. }
    split; [exact E1|]. split.
    - eapply field_read; [exact E1|..]; [reflexivity|rewrite (foff_ce _ Cv); vm_compute; reflexivity|reflexivity|exact Fb|exact Hb|left; reflexivity].
    - eapply field_read; [exact E1|..]; [reflexivity|rewrite (foff_ce _ Cv); vm_compute; reflexivity|reflexivity|exact Fb|exact Hb|right; left; reflexivity].
  Qed.
  Lemma placed_unread m r hb b op u : Placed m r hb b op u -> Unread ge m r u.
  Proof.
    intros P. destruct (placed_exprs _ _ _ _ _ _ P) as (_ & E1 & E2). eexists b, op, _. split; [exact E1|]. split; [exact E2|]. split; [|exact (pl_bytes _ _ _ _ _ _ P)].
    pose proof (pl_len _ _ _ _ _ _ P). pose proof (Ptrofs.unsigned_range op). apply Ptrofs.unsigned_repr. lia.
  Qed.

  Lemma fact_kept (P : block -> Z -> Prop) m m' v n d ch Q : Mem.unchanged_on P m m' -> (forall b z, inr (rgo v d (size_chunk ch)) b z -> P b z) -> fits_in v n ->
    holds m (rg v n) (d, ch, Q) -> holds m' (rg v n) (d, ch, Q).
  Proof.
    intros Un In Ft H. destruct v as [| | | | |b o]; try contradiction. cbn in *. destruct H as (D0 & D1 & w & Ld & Qw). split; [exact D0|]. split; [exact D1|]. exists w. split; [|exact Qw].
    eapply Mem.load_unchanged_on; [exact Un| |exact Ld]. intros i Hi. apply In. lia.
  Qed.
  Lemma placed_kept m m' r hb b op u : Placed m r hb b op u -> Held ge r m m' -> Placed m' r hb b op u.
  Proof.
    intros P Un. destruct (placed_exprs _ _ _ _ _ _ P) as (E0 & E1 & E2). destruct P as [Fr Fb Ln Hr Hb By]. unfold Held in Un. split; [exact Fr|exact Fb|exact Ln| | |].
    - constructor; [|constructor]. eapply fact_kept; [exact Un| |exact Fr|exact (Forall_inv Hr)]. intros b0 z H. left. exact H.
    - constructor; [|constructor; [|constructor]].
      + eapply fact_kept; [exact Un| |exact Fb|exact (Forall_inv Hb)]. intros b0 z H. right; left. exists hb. split; [exact E0|]. destruct hb; cbn in *; lia.
      + eapply fact_kept; [exact Un| |exact Fb|exact (Forall_inv (Forall_inv_tail Hb))]. intros b0 z H. right; left. exists hb. split; [exact E0|]. destruct hb; cbn in *; lia.
    - intros i z N. destruct (By _ _ N) as [Rz Lz]. split; [exact Rz|]. eapply Mem.load_unchanged_on; [exact Un| |exact Lz]. intros j Hj. right; right. do 2 eexists. split; [exact E1|]. split; [exact E2|].
      assert (i < length u)%nat by (apply nth_error_Some; congruence). pose proof (Ptrofs.unsigned_range op). rewrite Ptrofs.unsigned_repr by lia. cbn in Hj. lia.
  Qed.
End End.

Lemma bytes_skip m b os w : Forall (fun z => 0 <= z < 256) w -> Facts m (rg (Vptr b os) (Z.of_nat (length w))) (bytes_from 0 (map Int.repr w)) ->
  forall k, Bytes m b (Ptrofs.unsigned os + Z.of_nat k) (skipn k w).
Proof.
  intros Hb F k i z N. rewrite nth_skip in N. split; [rewrite Forall_forall in Hb; apply Hb; exact (nth_error_In _ _ N)|].
  pose proof (map_nth_error Int.repr _ _ N) as N'. apply (bytes_facts _ 0) in N'. unfold Facts in F. rewrite Forall_forall in F. specialize (F _ N'). cbn in F.
  destruct F as (_ & _ & v' & Ld & X). unfold is in X. subst v'. rewrite <- Ld. f_equal. lia.
Qed.

(** ** At B *)

Lemma keep_placed ge ready own m r c rev w k : KeepEntry ge ready own m r c rev w k -> exists hb b op, Placed m r hb b op (skipn k w).
Proof.
  intros [(n & bb & os & op & ol & busy & ex & T & -> & -> & -> & Ft & Fq & Hp & Hl & Pa & Tl & D & Rd & HS) Lf Hb].
  exists (n_b n), bb, op. rewrite Forall_forall in HS. unfold ws0 in HS.
  assert (Hr : own m (rg (n_r n) 1344) /\ Facts m (rg (n_r n) 1344) [(8, Mint64, is (n_c n)); (1096, Mint64, is (n_hc n)); (96, Mint64, is (n_b n))]) by (apply (HS (c_old n)); cbn; tauto).
  assert (Hf : own m (rg (n_b n) 80) /\ Facts m (rg (n_b n) 80) [(0, Mint64, is (Vptr bb op)); (8, Mint64, is (Vptr bb ol))]).
  { assert (X : own m (rg (n_b n) 80) /\ Facts m (rg (n_b n) 80) ((0, Mint64, is (Vptr bb op)) :: (8, Mint64, is (Vptr bb ol)) :: n_bx n))
      by (apply (HS (rg (n_b n) 80, (0, Mint64, is (Vptr bb op)) :: (8, Mint64, is (Vptr bb ol)) :: n_bx n)); unfold c_buf; cbn [app In c_head]; tauto).
    destruct X as [Xo Xf]. split; [exact Xo|]. inv Xf. inv H2. repeat constructor; assumption. }
  assert (Hy : own m (rg (Vptr bb os) (Z.of_nat (length (map Int.repr w)))) /\ Facts m (rg (Vptr bb os) (Z.of_nat (length (map Int.repr w)))) (bytes_from 0 (map Int.repr w))).
  { apply (HS (rg (Vptr bb os) (Z.of_nat (length (map Int.repr w))), bytes_from 0 (map Int.repr w))). unfold c_buf. cbn [app In c_head]. tauto. }
  rewrite length_map in Hy. pose proof (Ptrofs.unsigned_range_2 ol). assert (Eo : Ptrofs.repr (Ptrofs.unsigned op + Z.of_nat (length (skipn k w))) = ol).
  { rewrite length_skipn. replace (Ptrofs.unsigned op + Z.of_nat (length w - k)) with (Ptrofs.unsigned ol) by lia. apply Ptrofs.repr_unsigned. }
  split; [exact (ft_r _ Ft)|exact (ft_b _ Ft)|rewrite length_skipn; lia| |rewrite Eo; exact (proj2 Hf)|rewrite Hp; exact (bytes_skip _ _ _ _ Hb (proj2 Hy) k)].
  constructor; [|constructor]. exact (Forall_inv (Forall_inv_tail (Forall_inv_tail (proj2 Hr)))).
Qed.

(** ** At A, for a body that is in the buffer (IV245) *)

(** The request [r] is a main request without [Transfer-Encoding: chunked]
    and without [Expect], its body has not been read or discarded, and
    [content_length_n] is [cl].  [r->header_in] holds [w]; the parser
    consumed [h] bytes; the body, if there is one, is in the buffer. *)
Record BodyEntry (own : mem -> region -> Prop) (m : mem) (r : val) (w : list Z) (h : nat) (cl : Z) : Prop := mkBodyEntry {
  be_state : exists y op, r = y_r y /\ y_w y = map Int.repr w /\ YFits y /\ Ptrofs.unsigned (y_os y) + Z.of_nat (length w) = Ptrofs.unsigned (y_ol y) /\
    Ptrofs.unsigned op = Ptrofs.unsigned (y_os y) + Z.of_nat h /\ Dj (map fst (cells y cl op)) /\ Forall (fun x => own m (fst x) /\ Facts m (fst x) (snd x)) (cells y cl op);
  be_body : Int64.min_signed <= cl /\ Z.of_nat h + Z.max 0 cl <= Z.of_nat (length w) <= Int64.max_signed;
  be_bytes : Forall (fun z => 0 <= z < 256) w }.

Section Body.
  Variable ge : genv.
  Variables create palloc pcalloc destroy : fundef.
  Hypothesis U : Unit ge create palloc pcalloc destroy.
  Variable A : Alloc ge create palloc pcalloc.
  Local Notation own := (own _ _ _ _ A).
  Local Notation ready := (ready _ _ _ _ A).

  Section Discard.
    Variable dtimer : fundef.
    Hypothesis Bf : BodyFns ge own dtimer.

    Lemma discard_placed m r w h cl v m' : BodyEntry own m r w h cl -> returns ge (Internal f_ngx_http_discard_request_body) [r] m v m' ->
      v = Vlong Int64.zero /\ exists hb b op, Placed m' r hb b op (skipn (h + Z.to_nat cl) w).
    Proof.
      intros [(y & op & -> & Hw & Fy & Hol & Hop & D & HS) [Lo Len] Hb] (K & CK & R).
      set (n := Ptrofs.unsigned (y_ol y) - Ptrofs.unsigned op).
      assert (P : v = Vlong Int64.zero /\ Cells.St ge create palloc pcalloc A (fun _ => True) (cells y (Z.min 0 cl) (past op cl)) m').
      { revert v m' R. apply (posted ge K _ (Callstate (Internal f_ngx_http_discard_request_body) [y_r y] K m)). intros TR.
        eapply (discard_runs y ge create palloc pcalloc destroy U A dtimer Bf Fy op n cl); [subst n; lia|subst n; lia|subst n; lia|exact Lo|subst n; lia|exact CK|exact D|split; [exact I|exact HS]]. }
      destruct P as [-> S1]. split; [reflexivity|]. exists (y_b y), (y_bb y), (past op cl). clear HS R.
      pose proof (proj2 (st_nth _ _ _ _ _ _ _ _ 0 _ _ S1 eq_refl)) as Hr. pose proof (proj2 (st_nth _ _ _ _ _ _ _ _ 4 _ _ S1 eq_refl)) as Hf. pose proof (proj2 (st_nth _ _ _ _ _ _ _ _ 5 _ _ S1 eq_refl)) as Hy.
      rewrite Hw, length_map in Hy. pose proof (Ptrofs.unsigned_range_2 (y_ol y)). pose proof (Ptrofs.unsigned_range op).
      assert (Ep : Ptrofs.unsigned (past op cl) = Ptrofs.unsigned (y_os y) + Z.of_nat (h + Z.to_nat cl)) by (unfold past; rewrite Ptrofs.unsigned_repr; lia).
      split; [exact (yf_r _ Fy)|exact (yf_b _ Fy)|rewrite Ep, length_skipn; lia| | |].
      - constructor; [|constructor]. unfold Facts in Hr. rewrite Forall_forall in Hr. apply Hr. unfold y_req. cbn [In]. tauto.
      - replace (Ptrofs.repr (Ptrofs.unsigned (past op cl) + Z.of_nat (length (skipn (h + Z.to_nat cl) w)))) with (y_ol y); [exact Hf|].
        rewrite Ep, length_skipn. rewrite <- (Ptrofs.repr_unsigned (y_ol y)). f_equal. lia.
      - rewrite Ep. exact (bytes_skip _ _ _ _ Hb Hy _).
    Qed.

    Theorem body_left m r w h cl v m' : BodyEntry own m r w h cl -> returns ge (Internal f_ngx_http_discard_request_body) [r] m v m' ->
      v = Vlong Int64.zero /\ Unread ge m' r (skipn (h + Z.to_nat cl) w).
    Proof. intros En R. destruct (discard_placed _ _ _ _ _ _ _ En R) as (-> & hb & b & op & P). split; [reflexivity|]. exact (placed_unread _ (un_cenv _ _ _ _ _ U) _ _ _ _ _ _ P). Qed.

    (** The bytes behind the request are the bytes that keepalive finds. *)
    Theorem body_handoff m0 r w h cl v m1 m2 c rev w' k : BodyEntry own m0 r w h cl -> returns ge (Internal f_ngx_http_discard_request_body) [r] m0 v m1 ->
      Held ge r m1 m2 -> KeepEntry ge ready own m2 r c rev w' k -> skipn k w' = skipn (h + Z.to_nat cl) w.
    Proof.
      intros En R Un Ke. pose proof (un_cenv _ _ _ _ _ U) as Cv. destruct (discard_placed _ _ _ _ _ _ _ En R) as (_ & hb & b & op & P).
      destruct (keep_placed _ _ _ _ _ _ _ _ _ Ke) as (hb' & b' & op' & P'). apply (unread_det ge m2 r); [exact (placed_unread _ Cv _ _ _ _ _ _ P')|].
      exact (placed_unread _ Cv _ _ _ _ _ _ (placed_kept _ Cv _ _ _ _ _ _ _ P Un)).
    Qed.
  End Discard.

  (** ** For a body read into a buffer of its own (IV246-IV248) *)

  Local Notation zs := (map Int.repr).
  (** At the call of [ngx_http_copy_pipelined_header(r, buf)]:
      [r->header_in] still holds the unread bytes [z], [buf] the bytes [u]
      behind the body.  [CE_none]: [buf] is [r->header_in], or it is used
      up.  Otherwise there is room for [u] behind [z]; or [z] is empty, and
      the next buffer is the first of [hc->free], or a new one. *)
  Inductive CopyEntry (m : mem) (r buf : val) (z : list Z) : list Z -> Prop :=
  | CE_none hb b op bs sp sl : Placed m r hb b op z -> own m (rg r 1344) -> own m (rg buf 80) -> fits_in buf 80 ->
      Facts m (rg buf 80) [(0, Mint64, is (Vptr bs sp)); (8, Mint64, is (Vptr bs sl))] -> buf = hb \/ sp = sl -> CopyEntry m r buf z []
  | CE_room u bs sp sl hin hb hp hl he room X : fits_in r 1344 -> fits_in buf 80 -> 0 < Z.of_nat (length u) <= Int64.max_signed ->
      let ws := (rg r 1344, [(96, Mint64, is hin)]) :: (rg hin 80, [(0, Mint64, is (Vptr hb hp)); (8, Mint64, is (Vptr hb hl)); (40, Mint64, is (Vptr hb he))]) ::
        (rg buf 80, [(0, Mint64, is (Vptr bs sp)); (8, Mint64, is (Vptr bs sl))]) :: (rg (Vptr hb hp) (Z.of_nat (length (zs z)) + room), bytes_from 0 (zs z)) ::
        (rg (Vptr bs sp) (Z.of_nat (length (zs u))), bytes_from 0 (zs u)) :: X in
      Dj (map fst ws) -> St ge create palloc pcalloc A (fun _ => True) ws m -> fits_in hin 80 -> fits_in (Vptr hb hp) (Z.of_nat (length z) + room) ->
      Ptrofs.unsigned hl = Ptrofs.unsigned hp + Z.of_nat (length z) -> Ptrofs.unsigned he = Ptrofs.unsigned hl + room -> Ptrofs.unsigned sl = Ptrofs.unsigned sp + Z.of_nat (length u) ->
      Z.of_nat (length u) <= room <= Int64.max_signed -> CopyEntry m r buf z u
  | CE_free u bs sp sl hin hb hl he room b bf fp fe cap hc cl X : z = [] -> fits_in r 1344 -> fits_in buf 80 -> 0 < Z.of_nat (length u) <= Int64.max_signed ->
      let ws := (rg r 1344, [(96, Mint64, is hin); (1096, Mint64, is hc)]) :: (rg b 80, [(0, Mint64, is (Vptr bf fp)); (8, Mint64, is (Vptr bf fp)); (40, Mint64, is (Vptr bf fe))]) ::
        (rg buf 80, [(0, Mint64, is (Vptr bs sp)); (8, Mint64, is (Vptr bs sl))]) :: (rg (Vptr bf fp) cap, []) :: (rg (Vptr bs sp) (Z.of_nat (length (zs u))), bytes_from 0 (zs u)) ::
        (rg hc 56, [(32, Mint64, is cl)]) :: (rg cl 16, [(0, Mint64, is b)]) :: (rg hin 80, [(8, Mint64, is (Vptr hb hl)); (40, Mint64, is (Vptr hb he))]) :: X in
      Dj (map fst ws) -> St ge create palloc pcalloc A (fun _ => True) ws m -> Facts m (rg hin 80) [(0, Mint64, is (Vptr hb hl))] -> fits_in hin 80 -> fits_in b 80 -> fits_in (Vptr bf fp) cap -> fits_in hc 56 -> fits_in cl 16 ->
      Ptrofs.unsigned he = Ptrofs.unsigned hl + room -> Ptrofs.unsigned sl = Ptrofs.unsigned sp + Z.of_nat (length u) -> 0 <= room < Z.of_nat (length u) -> Ptrofs.unsigned fe = Ptrofs.unsigned fp + cap ->
      0 <= cap <= Int64.max_signed -> CopyEntry m r buf z u
  | CE_new u bs sp sl hin hb hl he room hc c bp op bv ov bq ix cf sz X : z = [] -> fits_in r 1344 -> fits_in buf 80 -> 0 < Z.of_nat (length u) <= Int64.max_signed ->
      let ws := (rg r 1344, [(96, Mint64, is hin); (1096, Mint64, is hc); (32, Mint64, is (Vptr bv ov)); (8, Mint64, is c)]) :: (rg buf 80, [(0, Mint64, is (Vptr bs sp)); (8, Mint64, is (Vptr bs sl))]) ::
        (rg (Vptr bs sp) (Z.of_nat (length (zs u))), bytes_from 0 (zs u)) :: (rg hc 56, [(32, Mint64, is Vnullptr)]) :: (rg hin 80, [(8, Mint64, is (Vptr hb hl)); (40, Mint64, is (Vptr hb he))]) ::
        conf_cells c bp op bv ov bq ix cf sz ++ X in
      Dj (map fst ws) -> St ge create palloc pcalloc A (fun m => pool _ _ _ _ A m (Vptr bp op)) ws m -> Facts m (rg hin 80) [(0, Mint64, is (Vptr hb hl))] ->
      fits_in hin 80 -> fits_in hc 56 -> fits_in c 224 -> fits_in cf 184 -> fits_in (Vptr bp op) 80 ->
      fits_in (Vptr bv (Ptrofs.add ov (Ptrofs.mul (Ptrofs.repr 8) (Ptrofs.of_int64 ix)))) 8 -> Genv.find_symbol ge _ngx_http_core_module = Some bq ->
      Ptrofs.unsigned he = Ptrofs.unsigned hl + room -> Ptrofs.unsigned sl = Ptrofs.unsigned sp + Z.of_nat (length u) -> 0 <= room < Z.of_nat (length u) -> 0 <= sz <= Int64.max_signed -> CopyEntry m r buf z u.

  Lemma holds_placed r b bd dp N u X m : Forall (fun z => 0 <= z < 256) u -> fits_in r 1344 -> fits_in b 80 -> fits_in (Vptr bd dp) N -> Z.of_nat (length u) <= N ->
    St ge create palloc pcalloc A (fun _ => True) (Holds r b bd dp N (zs u) ++ X) m -> Placed m r b bd dp u.
  Proof.
    intros Hb Fr Fb Fd HN S1. unfold Holds in S1. cbn [app] in S1.
    pose proof (proj2 (st_nth _ _ _ _ _ _ _ _ 0 _ _ S1 eq_refl)) as Hr. pose proof (proj2 (st_nth _ _ _ _ _ _ _ _ 1 _ _ S1 eq_refl)) as Hf. pose proof (proj2 (st_nth _ _ _ _ _ _ _ _ 2 _ _ S1 eq_refl)) as Hy.
    rewrite length_map in Hf. cbn [fits_in] in Fd. split; [exact Fr|exact Fb|lia|exact Hr|exact Hf|].
    replace (Ptrofs.unsigned dp) with (Ptrofs.unsigned dp + Z.of_nat 0) by lia. apply (bytes_skip m bd dp u Hb).
    unfold Facts in *. rewrite Forall_forall in *. intros g Ig. destruct (bytes_at _ _ _ Ig) as (j & x & N0 & ->). specialize (Hy _ Ig). cbn in Hy |- *. destruct Hy as (D0 & _ & Ld).
    split; [exact D0|]. split; [|exact Ld]. assert (j < length (zs u))%nat by (apply nth_error_Some; congruence). rewrite length_map in *. lia.
  Qed.

  Section Copied.
    Variable memcpy : fundef.
    Hypothesis Cf : CopyFns ge own memcpy.

    Lemma copy_placed m r buf z u v m' : CopyEntry m r buf z u -> Forall (fun x => 0 <= x < 256) (z ++ u) -> returns ge (Internal f_ngx_http_copy_pipelined_header) [r; buf] m v m' ->
      v = Vlong (Int64.repr (-1)) \/ (v = Vlong Int64.zero /\ exists hb b op, Placed m' r hb b op (z ++ u)).
    Proof.
      intros En Hb (K & CK & R). destruct En.
      - right. assert (P : v = Vlong Int64.zero /\ m' = m) .
        { revert v m' R. apply (posted ge K _ (Callstate (Internal f_ngx_http_copy_pipelined_header) [r; buf] K m)). intros TR.
          eapply (nothing_runs ge create palloc pcalloc destroy U A r buf bs (pl_r _ _ _ _ _ _ H) H2 hb); [exact CK| |exact H1|exact H3|exact (pl_b _ _ _ _ _ _ H)|exact H4].
          split; [exact I|]. constructor; [|constructor]. split; [exact H0|exact (pl_hin _ _ _ _ _ _ H)]. }
        destruct P as [-> ->]. split; [reflexivity|]. rewrite app_nil_r. eauto.
      - right. rewrite <- (length_map Int.repr) in H1. assert (P : v = Vlong Int64.zero /\ St ge create palloc pcalloc A (fun _ => True) (Holds r hin hb hp (Z.of_nat (length (zs z)) + room) (zs z ++ zs u) ++ X) m').
        { revert v m' R. apply (posted ge K _ (Callstate (Internal f_ngx_http_copy_pipelined_header) [r; buf] K m)). intros TR.
          eapply (room_runs ge create palloc pcalloc destroy U A memcpy Cf r buf bs sp (zs u) H H0 H1); try eassumption; rewrite ?length_map; try eassumption; pose proof (Ptrofs.unsigned_range_2 sl); lia. }
        destruct P as [-> S1]. split; [reflexivity|]. exists hin, hb, hp. rewrite <- map_app in S1. eapply holds_placed; [exact Hb|exact H|exact H4| | |exact S1]; rewrite length_map; [exact H5|rewrite length_app; lia].
      - subst z. rewrite <- (length_map Int.repr) in H2. assert (P : Moved ge create palloc pcalloc A r (zs u) b bf fp cap hc cl ((rg hin 80, []) :: X) v m').
        { revert v m' R. apply (posted ge K _ (Callstate (Internal f_ngx_http_copy_pipelined_header) [r; buf] K m)). intros TR.
          eapply (free_runs ge create palloc pcalloc destroy U A memcpy Cf r buf bs sp (zs u) H0 H1 H2); try eassumption; rewrite ?length_map; try eassumption; pose proof (Ptrofs.unsigned_range_2 sl); lia. }
        destruct P as [->|(-> & L & S1)]; [left; reflexivity|right]. split; [reflexivity|]. exists b, bf, fp. eapply holds_placed; [exact Hb|exact H0|exact H7|exact H8| |exact S1]. rewrite length_map in L. exact L.
      - subst z. rewrite <- (length_map Int.repr) in H2. assert (P : exists b bf fp cl, (v = Vlong Int64.zero -> fits_in b 80 /\ fits_in (Vptr bf fp) sz) /\ Moved ge create palloc pcalloc A r (zs u) b bf fp sz hc cl [] v m').
        { revert v m' R. apply (posted ge K _ (Callstate (Internal f_ngx_http_copy_pipelined_header) [r; buf] K m)). intros TR.
          eapply (new_runs ge create palloc pcalloc destroy U A memcpy Cf r buf bs sp (zs u) H0 H1 H2); try eassumption; rewrite ?length_map; try eassumption; pose proof (Ptrofs.unsigned_range_2 sl); lia. }
        destruct P as (b & bf & fp & cl & Ft & [->|(-> & L & S1)]); [left; reflexivity|right]. destruct (Ft eq_refl) as [Fb Fd]. split; [reflexivity|]. exists b, bf, fp.
        eapply holds_placed; [exact Hb|exact H0|exact Fb|exact Fd| |exact S1]. rewrite length_map in L. exact L.
    Qed.

    Theorem copy_left m r buf z u v m' : CopyEntry m r buf z u -> Forall (fun x => 0 <= x < 256) (z ++ u) -> returns ge (Internal f_ngx_http_copy_pipelined_header) [r; buf] m v m' ->
      v = Vlong (Int64.repr (-1)) \/ (v = Vlong Int64.zero /\ Unread ge m' r (z ++ u)).
    Proof. intros En Hb R. destruct (copy_placed _ _ _ _ _ _ _ En Hb R) as [->|(-> & hb & b & op & P)]; [left; reflexivity|right]. split; [reflexivity|]. exact (placed_unread _ (un_cenv _ _ _ _ _ U) _ _ _ _ _ _ P). Qed.

    Theorem copy_handoff m0 r buf z u m1 m2 c rev w' k : CopyEntry m0 r buf z u -> Forall (fun x => 0 <= x < 256) (z ++ u) ->
      returns ge (Internal f_ngx_http_copy_pipelined_header) [r; buf] m0 (Vlong Int64.zero) m1 -> Held ge r m1 m2 -> KeepEntry ge ready own m2 r c rev w' k -> skipn k w' = z ++ u.
    Proof.
      intros En Hb R Un Ke. pose proof (un_cenv _ _ _ _ _ U) as Cv. destruct (copy_placed _ _ _ _ _ _ _ En Hb R) as [X|(_ & hb & b & op & P)]; [discriminate X|].
      destruct (keep_placed _ _ _ _ _ _ _ _ _ Ke) as (hb' & b' & op' & P'). apply (unread_det ge m2 r); [exact (placed_unread _ Cv _ _ _ _ _ _ P')|].
      exact (placed_unread _ Cv _ _ _ _ _ _ (placed_kept _ Cv _ _ _ _ _ _ _ P Un)).
    Qed.
  End Copied.
End Body.

(** ** The next request (IV249) *)

(** From A to the return of keepalive: the next request reads the bytes
    behind the header and the body, and the fields of a new request. *)
Theorem body_next ge create palloc pcalloc destroy freq rdev dtimer close (A : Alloc ge create palloc pcalloc) m0 r w h cl v m1 m2 c rev w' k l v3 m3 :
  Unit ge create palloc pcalloc destroy -> Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close -> BodyFns ge (own _ _ _ _ A) dtimer ->
  BodyEntry (own _ _ _ _ A) m0 r w h cl -> returns ge (Internal f_ngx_http_discard_request_body) [r] m0 v m1 -> Held ge r m1 m2 ->
  KeepEntry ge (ready _ _ _ _ A) (own _ _ _ _ A) m2 r c rev w' k -> execution ge (Internal f_ngx_http_set_keepalive) [r] m2 l v3 m3 ->
  Closes ge close c l m3 \/ NextEntry ge m3 rev (skipn (h + Z.to_nat cl) w) SI.new_request.
Proof.
  intros U Ce Bf En R Un Ke X. rewrite <- (body_handoff _ _ _ _ _ U A _ Bf _ _ _ _ _ _ _ _ _ _ _ _ En R Un Ke).
  exact (keep_handoff _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ U Ce Ke X).
Qed.

Theorem copy_next ge create palloc pcalloc destroy freq rdev dtimer close memcpy (A : Alloc ge create palloc pcalloc) m0 r buf z u m1 m2 c rev w' k l v3 m3 :
  Unit ge create palloc pcalloc destroy -> Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close -> CopyFns ge (own _ _ _ _ A) memcpy ->
  CopyEntry ge create palloc pcalloc A m0 r buf z u -> Forall (fun x => 0 <= x < 256) (z ++ u) -> returns ge (Internal f_ngx_http_copy_pipelined_header) [r; buf] m0 (Vlong Int64.zero) m1 -> Held ge r m1 m2 ->
  KeepEntry ge (ready _ _ _ _ A) (own _ _ _ _ A) m2 r c rev w' k -> execution ge (Internal f_ngx_http_set_keepalive) [r] m2 l v3 m3 ->
  Closes ge close c l m3 \/ NextEntry ge m3 rev (z ++ u) SI.new_request.
Proof.
  intros U Ce Cf En Hb R Un Ke X. rewrite <- (copy_handoff _ _ _ _ _ U A _ Cf _ _ _ _ _ _ _ _ _ _ _ En Hb R Un Ke).
  exact (keep_handoff _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ U Ce Ke X).
Qed.
