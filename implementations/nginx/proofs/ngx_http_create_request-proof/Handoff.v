(** * The next request reads the bytes that the last one left (IV231-IV239)

    [KeepRun] walks [ngx_http_set_keepalive].  Here its result is stated by
    what C expressions read, at two places:

    - [KeepEntry], at the call: [r] is the request that ends, the buffer
      [r->header_in] holds the bytes [w] and [pos] is behind the first [k];
      either it is the connection's own buffer [c->buffer], or a large one,
      the buffer of a link of [hc->busy] ([Path]);
    - [NextEntry], at the return: what [ngx_http_process_request_line(rev)],
      now the handler of [rev], reads first: [c = rev->data], [r = c->data],
      the bytes from [r->header_in->pos] to [r->header_in->last], and the
      fields of [r].

    [keep_handoff]: for one execution that returns, given by the states [l]
    that it goes through: in [l], [ngx_http_close_connection(c)] was called,
    and the memory at the end is the one with which that call returned
    ([Closes]); or the next request reads [skipn k w] and the fields of a
    new request.  [Closes] is about the call.  What the function does, and
    whether the peer sees a closed connection, is not said: it has no
    contract here.
    [hand_model]: the second case as a relation of [SpecHandoff]. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem InitRun CreateRun Cells KeepRun.
From NginxFV Require SpecRequestInit SpecHandoff.
Import ListNotations.
Local Open Scope Z_scope.
Module SH := NginxFV.SpecHandoff.

(** ** The state at the call *)

(** Which buffer [r->header_in] is: [busy] is [hc->busy], [ex] the regions
    that this adds, [T] any others. *)
Inductive Path (n : Names) (T : list cell) : val -> list cell -> Prop :=
| P_own : n_cb n = n_b n -> Path n T Vnullptr T
| P_large all : links n T all -> seen n all all [] -> n_cb n <> n_b n -> fits_in (n_cb n) 0 -> Path n T (nx all) (exl n T [] [] all).

Record KeepEntry (ge : genv) (ready : mem -> Prop) (own : mem -> region -> Prop) (m : mem) (r c rev : val) (w : list Z) (k : nat) : Prop := mkKeep {
  ke_state : exists n bb os op ol busy ex T,
    r = n_r n /\ c = n_c n /\ rev = n_rev n /\ Fits n /\ Genv.find_symbol ge _ngx_posted_events = Some (n_bq n) /\
    Ptrofs.unsigned op = Ptrofs.unsigned os + Z.of_nat k /\ Ptrofs.unsigned ol = Ptrofs.unsigned os + Z.of_nat (length w) /\
    Path n T busy ex /\ Tail n T /\ Dj (map fst (ws0 n bb os op ol (map Int.repr w) busy ex)) /\
    ready m /\ Forall (fun x => own m (fst x) /\ Facts m (fst x) (snd x)) (ws0 n bb os op ol (map Int.repr w) busy ex);
  ke_left : (k < length w)%nat;
  ke_bytes : Forall (fun z => 0 <= z < 256) w }.

(** ** What the next handler reads *)

Definition e_c : expr := Ecast (Efield (Ederef (Etempvar _rev (tptr tev)) tev) _data (tptr tvoid)) (tptr tconn).
Definition e_r : expr := Ecast (Efield (Ederef e_c tconn) _data (tptr tvoid)) (tptr treq).
Definition e_hin : expr := Efield (Ederef e_r treq) _header_in (tptr tbuf).
Definition e_buf (f : ident) : expr := Efield (Ederef e_hin tbuf) f (tptr tuchar).
Definition from_rev (ge : genv) (m : mem) (rev : val) (a : expr) (v : val) : Prop :=
  eval_expr ge empty_env (PTree.set _rev rev (PTree.empty val)) m a v.
Definition Bytes (m : mem) (b : block) (o : Z) (w : list Z) : Prop :=
  forall i z, nth_error w i = Some z -> 0 <= z < 256 /\ Mem.load Mint8unsigned m b (o + Z.of_nat i) = Some (Vint (Int.repr z)).

Record NextEntry (ge : genv) (m : mem) (rev : val) (rest : list Z) (i : SI.req_init) : Prop := mkNext {
  ne_handler : exists bh, Genv.find_symbol ge _ngx_http_process_request_line = Some bh /\
    from_rev ge m rev (Efield (Ederef (Etempvar _rev (tptr tev)) tev) _handler (tptr (Tfunction (tptr tev :: nil) tvoid cc_default))) (Vptr bh Ptrofs.zero);
  ne_init : exists b o, from_rev ge m rev e_r (Vptr b o) /\ ReqInit ge m b o i;
  ne_bytes : exists b op ol, from_rev ge m rev (e_buf _pos) (Vptr b op) /\ from_rev ge m rev (e_buf _last) (Vptr b ol) /\
    Ptrofs.unsigned ol = Ptrofs.unsigned op + Z.of_nat (length rest) /\ Bytes m b (Ptrofs.unsigned op) rest }.

Lemma from_rev_det ge m rev a v w : from_rev ge m rev a v -> from_rev ge m rev a w -> v = w.
Proof. intros X Y. exact (expr_det _ _ _ _ _ _ _ X Y). Qed.

(** The bytes are a function of the memory. *)
Lemma next_det ge m rev rest rest' i i' : NextEntry ge m rev rest i -> NextEntry ge m rev rest' i' -> SI.ri_set i' = [] -> rest = rest' /\ i = i'.
Proof.
  intros [_ (b & o & R & Q) (bb & op & ol & P & L & E & B)] [_ (b' & o' & R' & Q') (bb' & op' & ol' & P' & L' & E' & B')] S.
  pose proof (from_rev_det _ _ _ _ _ _ R R') as X. injection X as <- <-. pose proof (from_rev_det _ _ _ _ _ _ P P') as X. injection X as <- <-.
  pose proof (from_rev_det _ _ _ _ _ _ L L') as X. injection X as <-. split; [|exact (req_init_det _ _ _ _ _ _ Q Q' S)].
  assert (Len : length rest = length rest') by lia. apply nth_error_ext. intros j.
  destruct (nth_error rest j) as [z|] eqn:N.
  - destruct (nth_error rest' j) as [z'|] eqn:N'; [|apply nth_error_None in N'; assert (nth_error rest j <> None) as H by congruence; apply nth_error_Some in H; lia].
    destruct (B _ _ N) as [Rz Lz]. destruct (B' _ _ N') as [Rz' Lz']. assert (X : Int.repr z = Int.repr z') by congruence. f_equal.
    apply (f_equal Int.unsigned) in X. rewrite !Int.unsigned_repr in X by (change Int.max_unsigned with 4294967295; lia). exact X.
  - apply nth_error_None in N. symmetry. apply nth_error_None. lia.
Qed.

Section Read.
  Variable ge : genv.
  Hypothesis Ce : genv_cenv ge = cenv.
  Variable m : mem.

  (** [x->f] read through an expression for [x]. *)
  Lemma field_read le a sid at' f t d b o n L ch v : eval_expr ge empty_env le m a (Vptr b o) -> typeof a = tptr (Tstruct sid at') ->
    foff ge sid f = Some (d, Full) -> access_mode t = By_value ch -> fits_in (Vptr b o) n -> Facts m (rg (Vptr b o) n) L -> In (d, ch, is v) L ->
    eval_expr ge empty_env le m (Efield (Ederef a (Tstruct sid at')) f t) v.
  Proof.
    intros Ea Ta Fo Am Ft F I. unfold Facts in F. rewrite Forall_forall in F. specialize (F _ I). cbn [rg holds] in F. cbn [fits_in] in Ft. destruct F as (D0 & D1 & v' & Ld & X). unfold is in X. subst v'.
    pose proof (size_chunk_pos ch). pose proof (Ptrofs.unsigned_range o).
    unfold foff in Fo. destruct ((genv_cenv ge) ! sid) as [co|] eqn:Co; [|discriminate]. destruct (co_su co) eqn:Su; [|discriminate].
    destruct (field_offset ge f (co_members co)) as [r0|] eqn:Fd; [|discriminate]. injection Fo as ->.
    eapply eval_Elvalue.
    - eapply eval_Efield_struct; [|reflexivity|exact Co|exact Fd]. eapply eval_Elvalue; [apply eval_Ederef; exact Ea|]. apply deref_loc_copy. reflexivity.
    - cbn [typeof]. eapply deref_loc_value; [exact Am|]. unfold Mem.loadv. rewrite (ofs_add _ _ n) by lia.
      change Ptrofs.max_unsigned with (Ptrofs.modulus - 1) in Ft. rewrite zle_true by lia. exact Ld.
  Qed.
  Lemma ptr_cast le a b o t s : eval_expr ge empty_env le m a (Vptr b o) -> typeof a = tptr t -> eval_expr ge empty_env le m (Ecast a (tptr s)) (Vptr b o).
  Proof. intros H T. eapply eval_Ecast; [exact H|]. rewrite T. reflexivity. Qed.
End Read.

Lemma bytes_facts : forall w j i z, nth_error w i = Some z -> In (j + Z.of_nat i, Mint8unsigned, is (Vint z)) (bytes_from j w).
Proof.
  induction w as [|x w IH]; intros j i z H; [destruct i; discriminate|]. destruct i; cbn in H |- *.
  - injection H as ->. left. rewrite Z.add_0_r. reflexivity.
  - right. replace (j + Z.pos (Pos.of_succ_nat i)) with (j + 1 + Z.of_nat i) by lia. exact (IH _ _ _ H).
Qed.

Lemma nth_skip {X} k : forall (l : list X) i, nth_error (skipn k l) i = nth_error l (k + i).
Proof. induction k as [|k IH]; intros l i; [reflexivity|]. destruct l; [destruct i; reflexivity|]. exact (IH l i). Qed.

(** ** The result (IV235-IV237) *)

(** The execution [l] called [ngx_http_close_connection(c)], which returned
    with [m']. *)
Definition Closes (ge : genv) (close : fundef) (c : val) (l : list state) (m' : mem) : Prop := @Enters ge l close [c] m'.

Theorem keep_handoff ge create palloc pcalloc destroy freq rdev dtimer close (A : Alloc ge create palloc pcalloc) m r c rev w k l v m' :
  Unit ge create palloc pcalloc destroy -> Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close ->
  KeepEntry ge (ready _ _ _ _ A) (own _ _ _ _ A) m r c rev w k ->
  execution ge (Internal f_ngx_http_set_keepalive) [r] m l v m' ->
  Closes ge close c l m' \/ NextEntry ge m' rev (skipn k w) SI.new_request.
Proof.
  intros U Ce [(n & bb & os & op & ol & busy & ex & T & -> & -> & -> & Ft & Fq & Hp & Hl & Pa & Tl & D & HS) Lf Hb] (K & CK & R).
  assert (Lt : Ptrofs.ltu op ol = true) by (unfold Ptrofs.ltu; apply zlt_true; lia).
  assert (Pk : forall TR : RunTo.Run, Picks ge create palloc pcalloc A close n bb os op ol (map Int.repr w) ex busy).
  { intros TR. destruct Pa as [Eb|all La Sn Nb Fcb]; [eapply pick_own; eassumption|eapply pick_large; eassumption]. }
  destruct (keep_runs _ _ _ _ _ U A _ _ _ _ Ce _ _ _ _ _ _ Ft Fq Lt _ _ _ _ CK D HS (Pk l) _ _ (ran_all _ _ _ _ _ _ R)) as [Cl|(br & o & bh & Fr & Fh & _ & Hd)]; [left; exact Cl|right].
  destruct Ft as [_ Fc _ _ Fb _ Fv _ _]. pose proof (un_cenv _ _ _ _ _ U) as Cv.
  unfold c_done, c_buf in Hd. cbn [app] in Hd.
  inversion Hd as [|? ? [_ Hr] Hd1]; subst. inversion Hd1 as [|? ? [_ Hc] Hd2]; subst. inversion Hd2 as [|? ? [_ Hbf] Hd3]; subst. inversion Hd3 as [|? ? [_ Hby] Hd4]; subst. inversion Hd4 as [|? ? [_ Hrv] _]; subst.
  cbn [fst snd] in *. clear Hd Hd1 Hd2 Hd3 Hd4 R.
  destruct (n_rev n) as [| | | | |bv ov] eqn:Erev; try contradiction. destruct (n_c n) as [| | | | |bc oc] eqn:Ec; try contradiction. destruct (n_b n) as [| | | | |bu ou] eqn:Eb; try contradiction.
  set (le := PTree.set _rev (Vptr bv ov) (PTree.empty val)).
  assert (E0 : eval_expr ge empty_env le m' (Etempvar _rev (tptr tev)) (Vptr bv ov)) by (apply eval_Etempvar; apply PTree.gss).
  Ltac fld Cv := first [reflexivity|rewrite (foff_ce _ Cv); vm_compute; reflexivity|eassumption|cbn [In]; repeat first [left; reflexivity|right]].
  assert (E1 : eval_expr ge empty_env le m' e_c (Vptr bc oc)).
  { eapply ptr_cast; [|reflexivity]. eapply field_read; [exact E0|..]; fld Cv. }
  assert (E2 : eval_expr ge empty_env le m' e_r (Vptr br o)).
  { eapply ptr_cast; [|reflexivity]. eapply field_read; [exact E1|..]; fld Cv. }
  assert (E3 : eval_expr ge empty_env le m' e_hin (Vptr bu ou)).
  { eapply field_read; [exact E2|..]; [| | |exact Fr|exact Hr|]; try fld Cv. }
  split.
  - exists bh. split; [exact Fh|]. eapply field_read; [exact E0|..]; fld Cv.
  - exists br, o. split; [exact E2|]. apply (init_reads _ _ _ _ Cv Fr). exact (Forall_inv_tail Hr).
  - exists bb, op, ol. split; [eapply field_read; [exact E3|..]; fld Cv|]. split; [eapply field_read; [exact E3|..]; fld Cv|].
    split; [rewrite length_skipn; lia|]. intros i z N. rewrite nth_skip in N. split.
    + rewrite Forall_forall in Hb. apply Hb. exact (nth_error_In _ _ N).
    + pose proof (map_nth_error Int.repr _ _ N) as N'. apply (bytes_facts _ 0) in N'. unfold Facts in Hby. rewrite Forall_forall in Hby. specialize (Hby _ N'). cbn in Hby.
      destruct Hby as (_ & _ & v' & Ld & X). unfold is in X. subst v'. rewrite <- Ld. f_equal. lia.
Qed.

(** ** As a relation of the model (IV239) *)

(** A call of [ngx_http_set_keepalive] in a program with this unit's
    functions, over callees that meet [Alloc] and [Callees], returned, and
    its execution [l] is not one that ends with a call of
    [ngx_http_close_connection(c)] ([Closes]); [h] is what its two ends
    read. *)
Definition HandRun (ge : genv) (h : SH.handoff) : Prop :=
  exists create palloc pcalloc destroy freq rdev dtimer close (A : Alloc ge create palloc pcalloc) m r c rev l v m',
    Unit ge create palloc pcalloc destroy /\ Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close /\
    KeepEntry ge (ready _ _ _ _ A) (own _ _ _ _ A) m r c rev (SH.hd_before h) (SH.hd_used h) /\
    execution ge (Internal f_ngx_http_set_keepalive) [r] m l v m' /\ ~ Closes ge close c l m' /\
    NextEntry ge m' rev (SH.hd_next h) (SH.hd_init h).

Theorem hand_model ge h : HandRun ge h -> SH.handed h.
Proof.
  intros (cr & pa & pc & de & fr & rd & ti & cl & A & m & r & c & rev & l & v & m' & U & Ce & En & R & N & X).
  destruct (keep_handoff _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ U Ce En R) as [C|Y]; [destruct (N C)|].
  exact (next_det _ _ _ _ _ _ _ X Y eq_refl).
Qed.
