(** * IV16: what every execution of [ngx_http_handler] leaves in [r->keepalive]

    - [handler_runs]: from a memory that represents the request ([ReqRep]),
      the function reaches its call of [ngx_http_core_run_phases] through
      steps with no external event, and there [r->keepalive] reads
      [SpecKeepalive.handler_keepalive] of the fields.  The later writes
      ([lingering_close] and [gzip_vary] are bits of the same 32-bit units,
      [phase_handler], [write_event_handler]) are part of the run and are
      shown not to change it;
    - [ka_run_model]: hence, [ClightDet.quiet_first_call], every execution
      does: [KaRun ge i k] implies [k = handler_keepalive i];
    - [ka_run_total]: and [KaRun] has an answer on every represented
      request. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight.
From compcert Require Import Clightdefs.
From NginxFV Require Import ngx_http_handler_extract ClightDet KaDefs.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Bitfields *)

Lemma ext_ins_same p c n : 0 <= p < 32 -> 0 <= n <= 1 ->
  Int.unsigned_bitfield_extract p 1 (Int.bitfield_insert p 1 c (Int.repr n)) = Int.repr n.
Proof.
  intros Hp Hn. change 32 with Int.zwordsize in Hp. apply Int.same_bits_eq. intros i Hi.
  rewrite Int.bits_unsigned_bitfield_extract by lia.
  destruct (zlt i 1) as [L|L].
  - rewrite Int.bits_bitfield_insert by lia. destruct (zle p (i + p)); [|lia]. destruct (zlt (i + p) (p + 1)); [|lia]. cbn. f_equal. lia.
  - rewrite Int.testbit_repr by lia. assert (n = 0 \/ n = 1) as [-> | ->] by lia.
    + rewrite Z.testbit_0_l. reflexivity.
    + destruct i as [|q|q]; try lia. destruct q; try lia; reflexivity.
Qed.

Lemma ext_ins_other p q c n : 0 <= p < 32 -> 0 <= q < 32 -> p <> q ->
  Int.unsigned_bitfield_extract q 1 (Int.bitfield_insert p 1 c n) = Int.unsigned_bitfield_extract q 1 c.
Proof.
  intros Hp Hq N. change 32 with Int.zwordsize in Hp, Hq. apply Int.same_bits_eq. intros i Hi.
  rewrite !Int.bits_unsigned_bitfield_extract by lia.
  destruct (zlt i 1) as [L|L]; [|reflexivity].
  rewrite Int.bits_bitfield_insert by lia.
  destruct (zle p (i + q)), (zlt (i + q) (p + 1)); cbn; try reflexivity. lia.
Qed.

Lemma ext1_range p c : 0 <= p < 32 -> 0 <= Int.unsigned (Int.unsigned_bitfield_extract p 1 c) <= 1.
Proof.
  intros Hp. unfold Int.unsigned_bitfield_extract.
  pose proof (Int.zero_ext_range 1 (Int.shru c (Int.repr p)) ltac:(change Int.zwordsize with 32; lia)) as H.
  change (two_p 1) with 2 in H. lia.
Qed.

(** ** Memory inside [*r] *)
Section Req.
  Variables (b : block) (o : ptrofs).
  Hypothesis Al : (8 | Ptrofs.unsigned o).
  Hypothesis Ft : Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned.

  Definition at_ (d : Z) : val := Vptr b (Ptrofs.add o (Ptrofs.repr d)).
  Definition Wr (m : mem) : Prop := Mem.range_perm m b (Ptrofs.unsigned o) (Ptrofs.unsigned o + 1344) Cur Writable.

  Lemma at_ofs d : 0 <= d <= 1344 -> Ptrofs.unsigned (Ptrofs.add o (Ptrofs.repr d)) = Ptrofs.unsigned o + d.
  Proof.
    intros H. pose proof (Ptrofs.unsigned_range o). unfold Ptrofs.add.
    rewrite (Ptrofs.unsigned_repr d) by lia. apply Ptrofs.unsigned_repr. lia.
  Qed.

  (** A store at offset [d] succeeds, is read back, changes no other field
      and keeps the region writable. *)
  Lemma wr_store m ch d v : Wr m -> 0 <= d -> d + size_chunk ch <= 1344 -> (align_chunk ch | d) -> (align_chunk ch | 8) ->
    exists m', Mem.storev ch m (at_ d) v = Some m' /\ Wr m' /\
      Mem.loadv ch m' (at_ d) = Some (Val.load_result ch v) /\
      (forall ch' d', 0 <= d' -> d' + size_chunk ch' <= 1344 -> d' + size_chunk ch' <= d \/ d + size_chunk ch <= d' ->
         Mem.loadv ch' m' (at_ d') = Mem.loadv ch' m (at_ d')).
  Proof.
    intros W D0 D1 A A8. pose proof (size_chunk_pos ch) as Sc.
    assert (V : Mem.valid_access m ch b (Ptrofs.unsigned o + d) Writable).
    { split.
      - intros x Hx. apply W. lia.
      - apply Z.divide_add_r; [|exact A]. eapply Z.divide_trans; eassumption. }
    destruct (Mem.valid_access_store m ch b _ v V) as [m' St]. exists m'.
    assert (Mx : Ptrofs.max_unsigned = Ptrofs.modulus - 1) by reflexivity.
    unfold at_, Mem.storev, Mem.loadv. rewrite !(at_ofs d) by lia. rewrite !(zle_true _ (Ptrofs.unsigned o + d + size_chunk ch)) by lia.
    split; [exact St|]. split; [|split].
    - intros x Hx. eapply Mem.perm_store_1; [exact St|]. apply W. exact Hx.
    - exact (Mem.load_store_same _ _ _ _ _ _ St).
    - intros ch' d' E0 E1 Dj. pose proof (size_chunk_pos ch'). rewrite (at_ofs d') by lia.
      rewrite !zle_true by lia.
      apply (Mem.load_store_other _ _ _ _ _ _ St). right. lia.
  Qed.

  (** A store in another block changes nothing in [*r]. *)
  Lemma other_store m ch bl ol v m' : Mem.store ch m bl ol v = Some m' -> bl <> b -> Wr m ->
    Wr m' /\ (forall ch' d, Mem.loadv ch' m' (at_ d) = Mem.loadv ch' m (at_ d)).
  Proof.
    intros St N W. split.
    - intros x Hx. eapply Mem.perm_store_1; [exact St|]. apply W. exact Hx.
    - intros ch' d. unfold at_, Mem.loadv. destruct (zle _ _); [|reflexivity].
      apply (Mem.load_store_other _ _ _ _ _ _ St). left. congruence.
  Qed.
End Req.

(** ** Evaluating the fields of [r] *)
Definition mem_of (id : ident) : members := match cenv ! id with Some c => co_members c | None => nil end.

(** Computed once: the composites, without unfolding them again. *)
Definition is_some {A} (x : option A) : bool := match x with Some _ => true | None => false end.
Lemma cenv_look id : is_some (cenv ! id) = true -> exists co, cenv ! id = Some co /\ co_members co = mem_of id.
Proof. unfold mem_of. destruct (cenv ! id) as [co|]; [eauto|discriminate]. Qed.
Lemma look_req : exists co, cenv ! _ngx_http_request_s = Some co /\ co_members co = mem_of _ngx_http_request_s.
Proof. apply cenv_look. vm_compute. reflexivity. Qed.
Lemma look_hin : exists co, cenv ! _ngx_http_headers_in_t_s = Some co /\ co_members co = mem_of _ngx_http_headers_in_t_s.
Proof. apply cenv_look. vm_compute. reflexivity. Qed.
Lemma look_conn : exists co, cenv ! _ngx_connection_s = Some co /\ co_members co = mem_of _ngx_connection_s.
Proof. apply cenv_look. vm_compute. reflexivity. Qed.
Lemma look_log : exists co, cenv ! _ngx_log_s = Some co /\ co_members co = mem_of _ngx_log_s.
Proof. apply cenv_look. vm_compute. reflexivity. Qed.
Global Opaque cenv.

Section Run.
  Variable ge : genv.
  Variable fd : fundef.
  Hypothesis U : Unit ge fd.
  Variables (b : block) (o : ptrofs).
  Hypothesis Al : (8 | Ptrofs.unsigned o).
  Hypothesis Ft : Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned.

  Notation "'at' d" := (at_ b o d) (at level 9, d at level 8).
  Definition rin (le : temp_env) : Prop := le ! _r = Some (Vptr b o).

  Lemma fo f m : field_offset ge f m = field_offset cenv f m.
  Proof. rewrite <- (un_cenv ge fd U). reflexivity. Qed.

  Lemma lv_r e le m f ty d bf : rin le -> field_offset cenv f (mem_of _ngx_http_request_s) = Errors.OK (d, bf) ->
    eval_lvalue ge e le m (r_ f ty) b (Ptrofs.add o (Ptrofs.repr d)) bf.
  Proof.
    intros R F. destruct look_req as (co & Lk & Mb). unfold r_. eapply eval_Efield_struct with (co := co); [|reflexivity| |].
    - eapply eval_Elvalue; [apply eval_Ederef, eval_Etempvar; exact R|]. apply deref_loc_copy. reflexivity.
    - rewrite (un_cenv ge fd U). exact Lk.
    - rewrite fo, Mb. exact F.
  Qed.

  Lemma lv_hin e le m f ty d bf : rin le -> field_offset cenv f (mem_of _ngx_http_headers_in_t_s) = Errors.OK (d, bf) ->
    0 <= d <= 1000 -> eval_lvalue ge e le m (r_hin f ty) b (Ptrofs.add o (Ptrofs.repr (104 + d))) bf.
  Proof.
    intros R F D.
    replace (Ptrofs.repr (104 + d)) with (Ptrofs.add (Ptrofs.repr 104) (Ptrofs.repr d))
      by (unfold Ptrofs.add; rewrite !Ptrofs.unsigned_repr by (change Ptrofs.max_unsigned with 18446744073709551615; lia); reflexivity).
    destruct look_hin as (co & Lk & Mb). rewrite <- Ptrofs.add_assoc. unfold r_hin. eapply eval_Efield_struct with (co := co); [|reflexivity| |].
    - eapply eval_Elvalue; [apply lv_r with (bf := Full); [exact R|vm_compute; reflexivity]|].
      apply deref_loc_copy. reflexivity.
    - rewrite (un_cenv ge fd U). exact Lk.
    - rewrite fo, Mb. exact F.
  Qed.

  (** Scalars and bits, both ways: the C expression against the load. *)
  Lemma ev_val e le m a d ch v : access_mode (typeof a) = By_value ch ->
    eval_lvalue ge e le m a b (Ptrofs.add o (Ptrofs.repr d)) Full ->
    Mem.loadv ch m (at d) = Some v -> eval_expr ge e le m a v.
  Proof. intros A L M. eapply eval_Elvalue; [exact L|]. eapply deref_loc_value; eassumption. Qed.

  Lemma ev_bits e le m a d p w c : typeof a = tint -> 0 <= p -> 0 < w < 32 -> p + w <= 32 ->
    eval_lvalue ge e le m a b (Ptrofs.add o (Ptrofs.repr d)) (Bits I32 Unsigned p w) ->
    Mem.loadv Mint32 m (at d) = Some (Vint c) ->
    eval_expr ge e le m a (Vint (Int.unsigned_bitfield_extract p w c)).
  Proof.
    intros T P W PW L M. eapply eval_Elvalue; [exact L|]. rewrite T. apply deref_loc_bitfield.
    apply (load_bitfield_intro I32 Signed noattr Unsigned p w m _ c); cbn [bitsize_intsize bitsize_carrier]; try lia; [|exact M].
    destruct (zlt w 32); [reflexivity|lia].
  Qed.

  Lemma inv_val e le m a d ch v : access_mode (typeof a) = By_value ch ->
    eval_lvalue ge e le m a b (Ptrofs.add o (Ptrofs.repr d)) Full ->
    eval_expr ge e le m a v -> Mem.loadv ch m (at d) = Some v.
  Proof.
    intros A L E. inversion E; subst; try (inversion L; fail).
    match goal with D : deref_loc _ _ ?l ?p' ?g _, H : eval_lvalue _ _ _ _ _ ?l ?p' ?g |- _ =>
      destruct (lvalue_det _ _ _ _ _ _ _ _ _ _ _ L H) as (X1 & X2 & X3); clear H; subst l p' g end.
    match goal with H : deref_loc _ _ _ _ _ _ |- _ => inversion H; subst; unfold at_; congruence end.
  Qed.

  Lemma inv_bits e le m a d p w n :
    eval_lvalue ge e le m a b (Ptrofs.add o (Ptrofs.repr d)) (Bits I32 Unsigned p w) ->
    eval_expr ge e le m a (Vint n) ->
    exists c, Mem.loadv Mint32 m (at d) = Some (Vint c) /\ n = Int.unsigned_bitfield_extract p w c.
  Proof.
    intros L E. inversion E; subst; try (inversion L; fail).
    match goal with D : deref_loc _ _ ?l ?p' ?g _, H : eval_lvalue _ _ _ _ _ ?l ?p' ?g |- _ =>
      destruct (lvalue_det _ _ _ _ _ _ _ _ _ _ _ L H) as (X1 & X2 & X3); clear H; subst l p' g end.
    match goal with H : deref_loc _ _ _ _ _ _ |- _ => inversion H; subst end.
    match goal with H : load_bitfield _ _ _ _ _ _ _ _ |- _ => inversion H; subst end.
    eexists. split; [eassumption|reflexivity].
  Qed.

  (** ** Steps, backwards *)
  Variable k : Z.                    (* the value [r->keepalive] must have at the call *)
  Hypothesis Kr : 0 <= k <= 1.
  Notation F := f_ngx_http_handler.
  Notation E := empty_env.

  Definition ka_is (m : mem) : Prop :=
    exists c, Mem.loadv Mint32 m (at 1148) = Some (Vint c) /\ Int.unsigned_bitfield_extract 1 1 c = Int.repr k.

  Definition G (s : state) : Prop :=
    exists K1 m1, quiet_path ge fd s (Callstate fd [Vptr b o] K1 m1) /\ ka_is m1.

  Lemma g_step f s K e le m s' : quiet (State f s K e le m) ->
    step2 ge (State f s K e le m) E0 s' -> G s' -> G (State f s K e le m).
  Proof.
    intros Q St (K1 & m1 & P & R). exists K1, m1. split; [|exact R].
    eapply QP_step; [exact Q|intros C; exact C|exact St|exact P].
  Qed.

  Lemma g_seq s1 s2 K e le m : G (State F s1 (Kseq s2 K) e le m) -> G (State F (Ssequence s1 s2) K e le m).
  Proof. apply g_step; [exact I|apply step_seq]. Qed.
  Lemma g_skip s K e le m : G (State F s K e le m) -> G (State F Sskip (Kseq s K) e le m).
  Proof. apply g_step; [exact I|apply step_skip_seq]. Qed.
  Lemma g_set id a v K e le m : eval_expr ge e le m a v ->
    G (State F Sskip K e (PTree.set id v le) m) -> G (State F (Sset id a) K e le m).
  Proof. intros H. apply g_step; [exact I|apply step_set, H]. Qed.
  Lemma g_if a s1 s2 v bb K e le m : eval_expr ge e le m a v -> bool_val v (typeof a) m = Some bb ->
    G (State F (if bb then s1 else s2) K e le m) -> G (State F (Sifthenelse a s1 s2) K e le m).
  Proof. intros H B. apply g_step; [exact I|]. eapply step_ifthenelse; eassumption. Qed.
  Lemma g_switch a sl v n K e le m : eval_expr ge e le m a v -> sem_switch_arg v (typeof a) = Some n ->
    G (State F (seq_of_labeled_statement (select_switch n sl)) (Kswitch K) e le m) -> G (State F (Sswitch a sl) K e le m).
  Proof. intros H B. apply g_step; [exact I|]. eapply step_switch; eassumption. Qed.
  Lemma g_break_seq s K e le m : G (State F Sbreak K e le m) -> G (State F Sbreak (Kseq s K) e le m).
  Proof. apply g_step; [exact I|apply step_break_seq]. Qed.
  Lemma g_break_sw K e le m : G (State F Sskip K e le m) -> G (State F Sbreak (Kswitch K) e le m).
  Proof. apply g_step; [exact I|apply step_skip_break_switch; right; reflexivity]. Qed.
  Lemma g_skip_sw K e le m : G (State F Sskip K e le m) -> G (State F Sskip (Kswitch K) e le m).
  Proof. apply g_step; [exact I|apply step_skip_break_switch; left; reflexivity]. Qed.
  Lemma g_val a1 a2 d ch v2 v K e le m m' : eval_lvalue ge e le m a1 b (Ptrofs.add o (Ptrofs.repr d)) Full ->
    eval_expr ge e le m a2 v2 -> sem_cast v2 (typeof a2) (typeof a1) m = Some v -> access_mode (typeof a1) = By_value ch ->
    Mem.storev ch m (at d) v = Some m' -> G (State F Sskip K e le m') -> G (State F (Sassign a1 a2) K e le m).
  Proof.
    intros L V C A S. apply g_step; [exact I|]. eapply step_assign; try eassumption. eapply assign_loc_value; eassumption.
  Qed.
  Lemma g_bit a1 a2 d p c n v2 K e le m m' : eval_lvalue ge e le m a1 b (Ptrofs.add o (Ptrofs.repr d)) (Bits I32 Unsigned p 1) ->
    typeof a1 = tint -> 0 <= p < 32 ->
    eval_expr ge e le m a2 v2 -> sem_cast v2 (typeof a2) tint m = Some (Vint n) ->
    Mem.loadv Mint32 m (at d) = Some (Vint c) ->
    Mem.storev Mint32 m (at d) (Vint (Int.bitfield_insert p 1 c n)) = Some m' ->
    G (State F Sskip K e le m') -> G (State F (Sassign a1 a2) K e le m).
  Proof.
    intros L T P V C Ld S. apply g_step; [exact I|]. eapply step_assign; try eassumption; [rewrite T; exact C|].
    rewrite T. eapply assign_loc_bitfield.
    apply (store_bitfield_intro I32 Signed noattr Unsigned p 1 m _ c n m'); cbn [bitsize_intsize bitsize_carrier]; try lia; assumption || reflexivity.
  Qed.

  Lemma g_call K le m : rin le -> ka_is m ->
    G (State F (Scall None (Evar _ngx_http_core_run_phases trun) [Etempvar _r (tptr treq)]) K E le m).
  Proof.
    intros R I. destruct (un_rp ge fd U) as (bf & Hs & Hf). exists (Kcall None F E le K), m. split; [|exact I].
    eapply QP_step; [exact Logic.I|intros C; exact C| |apply QP_here].
    eapply step_call with (vf := Vptr bf Ptrofs.zero); [reflexivity| | | |exact (un_ty ge fd U)].
    - eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity|exact Hs]|]. apply deref_loc_reference. reflexivity.
    - eapply eval_Econs; [apply eval_Etempvar; exact R|reflexivity|apply eval_Enil].
    - cbn. exact Hf.
  Qed.

  (** ** What the writes keep *)
  Definition Inv (m : mem) : Prop :=
    Wr b o m /\ ka_is m /\ (exists c, Mem.loadv Mint32 m (at 1140) = Some (Vint c)) /\
    (exists c, Mem.loadv Mint32 m (at 1144) = Some (Vint c)).

  Lemma inv_bit_store m d p n : Inv m -> d = 1140 \/ d = 1144 \/ (d = 1148 /\ p <> 1) -> 0 <= p < 32 ->
    exists c m', Mem.loadv Mint32 m (at d) = Some (Vint c) /\
      Mem.storev Mint32 m (at d) (Vint (Int.bitfield_insert p 1 c n)) = Some m' /\ Inv m'.
  Proof.
    intros (W & (ck & Lk & Xk) & (c0 & L0) & (c4 & L4)) D P.
    assert (H : exists c, Mem.loadv Mint32 m (at d) = Some (Vint c)) by (destruct D as [->|[->|[-> _]]]; eauto).
    destruct H as [c Lc]. exists c.
    destruct (wr_store b o Al Ft m Mint32 d (Vint (Int.bitfield_insert p 1 c n)) W) as (m' & St & W' & Same & Oth);
      [lia|cbn; lia|cbn; destruct D as [->|[->|[-> _]]]; [exists 285|exists 286|exists 287]; reflexivity|exists 2; reflexivity|].
    exists m'. split; [exact Lc|]. split; [exact St|]. split; [exact W'|]. cbn [Val.load_result] in Same.
    destruct D as [->|[->|[-> N]]].
    - split; [exists ck; rewrite Oth by (cbn; lia); auto|]. split; [eauto|].
      exists c4. rewrite Oth by (cbn; lia). exact L4.
    - split; [exists ck; rewrite Oth by (cbn; lia); auto|]. split; [|eauto].
      exists c0. rewrite Oth by (cbn; lia). exact L0.
    - assert (c = ck) by congruence. subst ck.
      split; [eexists; split; [exact Same|]; rewrite ext_ins_other by lia; exact Xk|].
      split; [exists c0|exists c4]; rewrite Oth by (cbn; lia); assumption.
  Qed.

  Lemma inv_val_store m ch d v : Inv m -> 0 <= d -> d + size_chunk ch <= 1140 -> (align_chunk ch | d) -> (align_chunk ch | 8) ->
    exists m', Mem.storev ch m (at d) v = Some m' /\ Inv m'.
  Proof.
    intros (W & (ck & Lk & Xk) & (c0 & L0) & (c4 & L4)) D0 D1 A A8.
    destruct (wr_store b o Al Ft m ch d v W) as (m' & St & W' & _ & Oth); try assumption; try lia.
    exists m'. split; [exact St|]. split; [exact W'|].
    split; [exists ck; rewrite Oth by (cbn; lia); auto|].
    split; [exists c0|exists c4]; rewrite Oth by (cbn; lia); assumption.
  Qed.

  (** ** The pieces of the body *)
  Definition tail_stmt : statement :=
    ltac:(let s := eval cbn [f_ngx_http_handler fn_body] in (fn_body f_ngx_http_handler) in
          match s with Ssequence _ (Ssequence _ ?r) => exact r end).
  Definition ling_stmt : statement :=
    ltac:(let s := eval cbn [f_ngx_http_handler fn_body] in (fn_body f_ngx_http_handler) in
          match s with Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ (Ssequence _ ?r) _)) _) => exact r end).

  Ltac bit d p := match goal with I : Inv ?m |- G (State _ (Sassign _ _) _ _ _ ?m) =>
    let c := fresh "c" in let m' := fresh "m" in let Lc := fresh in let St := fresh in let I' := fresh "I" in
    edestruct (inv_bit_store m d p) as (c & m' & Lc & St & I'); [exact I|lia|lia|];
    eapply (g_bit _ _ d p); [apply lv_r; [assumption|vm_compute; reflexivity]|reflexivity|lia| | |exact Lc|exact St|];
      [first [eapply eval_Econst_int | eapply eval_Etempvar; reflexivity]|reflexivity|]; clear I end.

  Lemma g_tail K le m : rin le -> Inv m -> G (State F tail_stmt K E le m).
  Proof.
    intros R I. unfold tail_stmt.
    apply g_seq. bit 1140 27. apply g_skip.
    apply g_seq. bit 1144 16. apply g_skip.
    apply g_seq. bit 1144 17. apply g_skip.
    apply g_seq. bit 1144 18. apply g_skip.
    apply g_seq.
    destruct (un_rp ge fd U) as (bf & Hs & Hf).
    match goal with I : Inv ?m |- _ =>
      destruct (inv_val_store m Mint64 56 (Vptr bf Ptrofs.zero) I) as (m' & St & I'); [lia|cbn; lia|exists 7; reflexivity|exists 1; reflexivity|] end.
    eapply (g_val _ _ 56 Mint64 (Vptr bf Ptrofs.zero));
      [apply lv_r; [assumption|vm_compute; reflexivity]| |reflexivity|reflexivity|exact St|].
    { eapply eval_Elvalue; [apply eval_Evar_global; [reflexivity|exact Hs]|]. apply deref_loc_reference. reflexivity. }
    apply g_skip. apply g_call; [assumption|]. exact (proj1 (proj2 I')).
  Qed.

  (** [r->lingering_close] and [r->phase_handler]: another bit of the unit
      that holds [keepalive], and a word before it. *)
  Lemma g_ling K le m n c : rin le -> Inv m ->
    Mem.loadv Mint64 m (at 424) = Some (Vlong n) -> Mem.loadv Mint32 m (at 440) = Some (Vint c) ->
    (forall le' m', rin le' -> Inv m' -> G (State F Sskip K E le' m')) -> G (State F ling_stmt K E le m).
  Proof.
    intros R I L6 L7 Next. unfold ling_stmt. apply g_seq, g_seq, g_seq.
    eapply g_set.
    { eapply (ev_val _ _ _ _ 424 Mint64); [reflexivity| |exact L6].
      apply (lv_hin _ _ _ _ _ 320 Full); [exact R|vm_compute; reflexivity|lia]. }
    apply g_skip. set (le1 := PTree.set _t'6 (Vlong n) le).
    assert (R1 : rin le1) by (unfold rin, le1; rewrite PTree.gso by discriminate; exact R).
    assert (Join : forall le2 x, rin le2 -> le2 ! _t'1 = Some (Vint x) ->
      G (State F Sskip (Kseq (Sassign (Efield (Ederef (Etempvar _r (tptr treq)) treq) _lingering_close tint) (Etempvar _t'1 tint))
                        (Kseq (Sassign (Efield (Ederef (Etempvar _r (tptr treq)) treq) _phase_handler tlong) (Econst_int (Int.repr 0) tint)) K)) E le2 m)).
    { intros le2 x R2 T. apply g_skip.
      destruct (inv_bit_store m 1148 2 x) as (c' & m' & Lc & St & I'); [exact I|lia|lia|].
      eapply (g_bit _ _ 1148 2); [apply lv_r; [exact R2|vm_compute; reflexivity]|reflexivity|lia|
        apply eval_Etempvar; exact T|reflexivity|exact Lc|exact St|].
      apply g_skip.
      destruct (inv_val_store m' Mint64 1024 (Vlong Int64.zero) I') as (m2 & St2 & I2);
        [lia|cbn; lia|exists 128; reflexivity|exists 1; reflexivity|].
      eapply (g_val _ _ 1024 Mint64 (Vint Int.zero)); [apply lv_r; [exact R2|vm_compute; reflexivity]|apply eval_Econst_int|reflexivity|reflexivity|exact St2|].
      exact (Next le2 m2 R2 I2). }
    eapply g_if with (bb := Int64.lt Int64.zero n).
    { eapply eval_Ebinop; [apply eval_Etempvar; unfold le1; apply PTree.gss|apply eval_Econst_int|reflexivity]. }
    { cbn. destruct (Int64.lt _ n); reflexivity. }
    destruct (Int64.lt Int64.zero n).
    - eapply g_set; [apply eval_Econst_int|]. apply (Join _ (Int.repr 1)); [|apply PTree.gss].
      unfold rin. rewrite PTree.gso by discriminate. exact R1.
    - apply g_seq. eapply g_set.
      { eapply (ev_bits _ _ _ _ 440 2 1); [reflexivity|lia|lia|lia| |exact L7].
        apply (lv_hin _ _ _ _ _ 336); [exact R1|vm_compute; reflexivity|lia]. }
      apply g_skip. eapply g_set.
      { eapply eval_Ecast; [apply eval_Etempvar, PTree.gss|]. reflexivity. }
      eapply Join; [|apply PTree.gss].
      unfold rin. rewrite !PTree.gso by discriminate. exact R1.
  Qed.

  (** ** The write of [r->keepalive] *)
  Definition Pre (m : mem) : Prop :=
    Wr b o m /\ (exists c, Mem.loadv Mint32 m (at 1148) = Some (Vint c)) /\
    (exists c, Mem.loadv Mint32 m (at 1140) = Some (Vint c)) /\
    (exists c, Mem.loadv Mint32 m (at 1144) = Some (Vint c)) /\
    (exists n, Mem.loadv Mint64 m (at 424) = Some (Vlong n)) /\
    (exists c, Mem.loadv Mint32 m (at 440) = Some (Vint c)).

  Lemma g_keep a2 v2 K le m : rin le -> Pre m -> eval_expr ge E le m a2 v2 ->
    sem_cast v2 (typeof a2) tint m = Some (Vint (Int.repr k)) ->
    (forall m', Inv m' -> (exists n, Mem.loadv Mint64 m' (at 424) = Some (Vlong n)) ->
       (exists c, Mem.loadv Mint32 m' (at 440) = Some (Vint c)) -> G (State F Sskip K E le m')) ->
    G (State F (Sassign (Efield (Ederef (Etempvar _r (tptr treq)) treq) _keepalive tint) a2) K E le m).
  Proof.
    intros R (W & (c & Lc) & (c0 & L0) & (c4 & L4) & (n & Ln) & (cc & Lcc)) V C Next.
    destruct (wr_store b o Al Ft m Mint32 1148 (Vint (Int.bitfield_insert 1 1 c (Int.repr k))) W) as (m' & St & W' & Same & Oth);
      [lia|cbn; lia|exists 287; reflexivity|exists 2; reflexivity|].
    eapply (g_bit _ _ 1148 1); [apply lv_r; [exact R|vm_compute; reflexivity]|reflexivity|lia|exact V|exact C|exact Lc|exact St|].
    apply Next.
    - split; [exact W'|]. split; [eexists; split; [exact Same|]; apply ext_ins_same; lia|].
      split; [exists c0|exists c4]; rewrite Oth by (cbn; lia); assumption.
    - exists n. rewrite Oth by (cbn; lia). exact Ln.
    - exists cc. rewrite Oth by (cbn; lia). exact Lcc.
  Qed.

  Lemma g_enter K m : (forall le, rin le -> G (State F (fn_body F) K E le m)) ->
    G (Callstate (Internal F) [Vptr b o] K m).
  Proof.
    intros N. destruct (N (PTree.set _r (Vptr b o) (create_undef_temps (fn_temps F)))) as (K1 & m1 & P & R).
    { apply PTree.gss. }
    exists K1, m1. split; [|exact R].
    eapply QP_step; [exact I|intros C; exact (un_ne ge fd U (eq_sym C))| |exact P].
    apply step_internal_function. constructor.
    - constructor.
    - cbn. constructor; [intros []|constructor].
    - cbn. intros x y [<-|[]] Hy. cbn in Hy. intros <-.
      repeat (destruct Hy as [Hy|Hy]; [discriminate Hy|]). exact Hy.
    - constructor.
    - reflexivity.
  Qed.

  Lemma deref_value ty ch m l p v : access_mode ty = By_value ch -> deref_loc ty m l p Full v -> Mem.loadv ch m (Vptr l p) = Some v.
  Proof. intros A D. inversion D; subst; congruence. Qed.
  Lemma deref_copy ty m l p v : access_mode ty = By_copy -> deref_loc ty m l p Full v -> v = Vptr l p.
  Proof. intros A D. inversion D; subst; congruence. Qed.

  (** [r->connection->log], read off the C expression. *)
  Lemma log_inv m bl ol : reads ge m (Vptr b o) r_log (Vptr bl ol) ->
    exists bc oc, Mem.loadv Mint64 m (at 8) = Some (Vptr bc oc) /\
      Mem.loadv Mint64 m (Vptr bc (Ptrofs.add oc (Ptrofs.repr 80))) = Some (Vptr bl ol).
  Proof.
    unfold reads, r_log. intros H. set (le := PTree.set _r (Vptr b o) (PTree.empty val)) in H.
    assert (R : rin le) by apply PTree.gss.
    inversion H; subst.
    match goal with L : eval_lvalue _ _ _ _ (Efield _ _ _) _ _ _ |- _ => inversion L; subst end;
      [|match goal with T : typeof _ = Tunion _ _ |- _ => discriminate T end].
    match goal with T : typeof _ = Tstruct _ _ |- _ => cbn in T; injection T as <- <- end.
    match goal with X : eval_expr _ _ _ _ (Ederef _ _) _ |- _ => inversion X; subst end.
    match goal with L : eval_lvalue _ _ _ _ (Ederef _ _) _ _ _ |- _ => inversion L; subst end.
    cbn [typeof] in *.
    match goal with D : deref_loc tconn _ _ _ _ _ |- _ => apply deref_copy in D; [injection D as -> ->|reflexivity] end.
    match goal with X : eval_expr _ _ _ _ (r_ _connection _) (Vptr ?x ?y) |- _ => exists x, y;
      split; [apply (inv_val _ _ _ _ 8 Mint64) in X; [exact X|reflexivity|apply lv_r; [exact R|vm_compute; reflexivity]]|] end.
    destruct look_conn as (co' & Lk & Mb).     match goal with C : _ = Some ?c, X : field_offset _ _ (co_members ?c) = _ |- _ =>
      assert (Ec : cenv ! _ngx_connection_s = Some c) by (rewrite <- (un_cenv ge fd U); exact C);
      assert (c = co') by congruence; subst c end.
    match goal with X : field_offset _ _ _ = Errors.OK _ |- _ => rewrite fo, Mb in X; vm_compute in X; injection X as <- <- end.
    match goal with D : deref_loc _ _ _ _ Full (Vptr bl ol) |- _ => exact (deref_value (tptr tlog) Mint64 _ _ _ _ eq_refl D) end.
  Qed.

  Lemma action_eq : field_offset cenv _action (mem_of _ngx_log_s) = Errors.OK (action_off, Full).
  Proof. vm_compute. reflexivity. Qed.

  (** ** The branches *)
  Definition then_stmt : statement :=
    ltac:(let s := eval cbn [f_ngx_http_handler fn_body] in (fn_body f_ngx_http_handler) in
          match s with Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ ?r _)) _) => exact r end).
  Definition log_stmt : statement :=
    ltac:(let s := eval cbn [f_ngx_http_handler fn_body] in (fn_body f_ngx_http_handler) in
          match s with Ssequence ?r _ => exact r end).

  (** The branch of a client's request: the switch, then [ling_stmt]. *)
  Lemma g_then i K le m c c1 : rin le -> Pre m -> k = K.handler_keepalive i ->
    0 <= K.ka_method i <= Int64.max_unsigned -> 0 <= K.ka_version i <= Int64.max_unsigned -> 0 <= K.ka_ctype i <= 3 ->
    Mem.loadv Mint64 m (at 832) = Some (Vlong (Int64.repr (K.ka_method i))) ->
    Mem.loadv Mint64 m (at 840) = Some (Vlong (Int64.repr (K.ka_version i))) ->
    Mem.loadv Mint32 m (at 440) = Some (Vint c) -> Int.unsigned_bitfield_extract 0 2 c = Int.repr (K.ka_ctype i) ->
    Mem.loadv Mint32 m (at 1148) = Some (Vint c1) -> Int.unsigned_bitfield_extract 1 1 c1 = Int.repr (K.ka_old i) ->
    (forall le' m', rin le' -> Inv m' -> G (State F Sskip K E le' m')) ->
    G (State F then_stmt K E le m).
  Proof.
    intros R P Kk Mr Vr Cr Lm Lv Lc Xc Lk Xk Next. unfold then_stmt. apply g_seq.
    fold ling_stmt.
    assert (Join : forall le' m', rin le' -> Inv m' -> (exists n, Mem.loadv Mint64 m' (at 424) = Some (Vlong n)) ->
       (exists c, Mem.loadv Mint32 m' (at 440) = Some (Vint c)) -> G (State F Sskip (Kseq ling_stmt K) E le' m')).
    { intros le' m' R' I' (n & Ln) (cc & Lcc). apply g_skip. exact (g_ling K le' m' n cc R' I' Ln Lcc Next). }
    assert (Stay : k = K.ka_old i -> forall le', rin le' -> G (State F Sskip (Kseq ling_stmt K) E le' m)).
    { intros Ko le' R'. destruct P as (W & _ & L0 & L4 & L6 & L7). apply Join; try assumption.
      split; [exact W|]. split; [|split; assumption]. exists c1. split; [exact Lk|]. rewrite Ko. exact Xk. }
    apply g_seq. eapply g_set.
    { eapply (ev_val _ _ _ _ 832 Mint64); [reflexivity|apply lv_r; [exact R|vm_compute; reflexivity]|exact Lm]. }
    apply g_skip. set (le1 := PTree.set _t'8 _ le).
    assert (R1 : rin le1) by (unfold rin, le1; rewrite PTree.gso by discriminate; exact R).
    assert (Me : Int64.eq (Int64.repr (K.ka_method i)) (Int64.repr 65536) = (K.ka_method i =? 65536)).
    { unfold Int64.eq. rewrite !Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615 in *; lia).
      destruct (zeq _ _), (Z.eqb_spec (K.ka_method i) 65536); congruence. }
    eapply g_if with (bb := negb (K.ka_method i =? 65536)).
    { eapply eval_Ebinop; [apply eval_Etempvar; unfold le1; apply PTree.gss|apply eval_Econst_int|reflexivity]. }
    { cbn. change (Int64.repr (Int.signed (Int.repr 65536))) with (Int64.repr 65536). rewrite Me.
      destruct (K.ka_method i =? 65536); reflexivity. }
    unfold K.handler_keepalive in Kk. change K.NGX_HTTP_CONNECT with 65536 in Kk.
    destruct (K.ka_method i =? 65536); cbn [negb].
    { exact (Stay Kk le1 R1). }
    apply g_seq. eapply g_set.
    { eapply (ev_bits _ _ _ _ 440 0 2); [reflexivity|lia|lia|lia| |exact Lc].
      apply (lv_hin _ _ _ _ _ 336); [exact R1|vm_compute; reflexivity|lia]. }
    apply g_skip. rewrite Xc. set (le2 := PTree.set _t'9 _ le1).
    assert (R2 : rin le2) by (unfold rin, le2; rewrite PTree.gso by discriminate; exact R1).
    eapply g_switch; [apply eval_Etempvar; unfold le2; apply PTree.gss|reflexivity|].
    assert (Ct : K.ka_ctype i = 0 \/ K.ka_ctype i = 1 \/ K.ka_ctype i = 2 \/ K.ka_ctype i = 3) by lia.
    destruct Ct as [Ct|[Ct|[Ct|Ct]]]; rewrite Ct in Kk |- *; cbn in Kk;
      match goal with |- G (State _ ?s _ _ _ _) => let s' := eval cbv in s in change s with s' end.
    - (* 0: the version *)
      apply g_seq, g_seq, g_seq. eapply g_set.
      { eapply (ev_val _ _ _ _ 840 Mint64); [reflexivity|apply lv_r; [exact R2|vm_compute; reflexivity]|exact Lv]. }
      apply g_skip. match goal with |- G (State _ _ _ _ (PTree.set ?x ?v le2) _) => set (le3 := PTree.set x v le2) end.
      assert (R3 : rin le3) by (unfold rin, le3; rewrite PTree.gso by discriminate; exact R2).
      apply (g_keep _ (Vint (Int.repr k))); [exact R3|exact P| |reflexivity|].
      { eapply eval_Ebinop; [apply eval_Etempvar; unfold le3; apply PTree.gss|apply eval_Econst_int|].
        assert (Ve : Int64.ltu (Int64.repr 1000) (Int64.repr (K.ka_version i)) = (1000 <? K.ka_version i)).
        { unfold Int64.ltu. rewrite !Int64.unsigned_repr by (change Int64.max_unsigned with 18446744073709551615 in *; lia).
          destruct (zlt 1000 (K.ka_version i)), (Z.ltb_spec 1000 (K.ka_version i)); try lia; reflexivity. }
        transitivity (Some (Val.of_bool (Int64.ltu (Int64.repr 1000) (Int64.repr (K.ka_version i))))); [reflexivity|].
        rewrite Ve, Kk. change K.NGX_HTTP_VERSION_10 with 1000. destruct (1000 <? K.ka_version i); reflexivity. }
      intros m' I' L6 L7. apply g_skip, g_break_seq, g_break_sw. exact (Join le3 m' R3 I' L6 L7).
    - (* 1: close *)
      apply g_seq, g_seq. apply (g_keep _ (Vint (Int.repr 0))); [exact R2|exact P|apply eval_Econst_int|rewrite Kk; reflexivity|].
      intros m' I' L6 L7. apply g_skip, g_break_seq, g_break_sw. exact (Join le2 m' R2 I' L6 L7).
    - (* 2: keep-alive *)
      apply g_seq, g_seq. apply (g_keep _ (Vint (Int.repr 1))); [exact R2|exact P|apply eval_Econst_int|rewrite Kk; reflexivity|].
      intros m' I' L6 L7. apply g_skip, g_break_seq, g_break_sw. exact (Join le2 m' R2 I' L6 L7).
    - (* 3: no case *)
      apply g_skip_sw. exact (Stay Kk le2 R2).
  Qed.

  (** ** From the entry *)
  Theorem g_body i K m : ReqRep ge m b o i -> k = K.handler_keepalive i ->
    G (Callstate (Internal F) [Vptr b o] K m).
  Proof.
    intros Rp Kk. apply g_enter. intros le R.
    pose proof (rr_perm _ _ _ _ _ Rp) as W.
    replace (sizeof cenv treq) with 1344 in W by (vm_compute; reflexivity).
    set (le0 := PTree.set _r (Vptr b o) (PTree.empty val)).
    assert (R0 : rin le0) by apply PTree.gss.
    assert (Lr : forall f ty d bf, field_offset cenv f (mem_of _ngx_http_request_s) = Errors.OK (d, bf) ->
                   eval_lvalue ge E le0 m (r_ f ty) b (Ptrofs.add o (Ptrofs.repr d)) bf) by (intros; apply lv_r; assumption).
    pose proof (inv_val E le0 m (r_ _method tulong) 832 Mint64 _ eq_refl (Lr _method tulong _ _ ltac:(vm_compute; reflexivity)) (rr_method _ _ _ _ _ Rp)) as Lm.
    pose proof (inv_val E le0 m (r_ _http_version tulong) 840 Mint64 _ eq_refl (Lr _http_version tulong _ _ ltac:(vm_compute; reflexivity)) (rr_version _ _ _ _ _ Rp)) as Lv.
    destruct (inv_bits E le0 m (r_hin _connection_type tint) 440 0 2 _ (lv_hin E le0 m _connection_type tint 336 _ R0 ltac:(vm_compute; reflexivity) ltac:(lia)) (rr_ctype _ _ _ _ _ Rp)) as (c & Lc & Xc).
    destruct (inv_bits E le0 m (r_ _keepalive tint) 1148 1 1 _ (Lr _keepalive tint _ _ ltac:(vm_compute; reflexivity)) (rr_old _ _ _ _ _ Rp)) as (c1 & Lk & Xk).
    destruct (inv_bits E le0 m (r_ _internal tint) 1148 5 1 _ (Lr _internal tint _ _ ltac:(vm_compute; reflexivity)) (rr_internal _ _ _ _ _ Rp)) as (c1' & Lk' & Xi).
    assert (c1' = c1) by congruence. subst c1'. clear Lk'.
    destruct (rr_clen _ _ _ _ _ Rp) as (n & Hn).
    pose proof (inv_val E le0 m (r_hin _content_length_n tlong) 424 Mint64 _ eq_refl (lv_hin E le0 m _content_length_n tlong 320 _ R0 ltac:(vm_compute; reflexivity) ltac:(lia)) Hn) as Ln.
    destruct (rr_valid _ _ _ _ _ Rp) as (nv & Hv).
    destruct (inv_bits E le0 m (r_ _valid_location tint) 1140 27 1 _ (Lr _valid_location tint _ _ ltac:(vm_compute; reflexivity)) Hv) as (c0 & L0 & _).
    destruct (rr_gzip _ _ _ _ _ Rp) as (ng & Hg).
    destruct (inv_bits E le0 m (r_ _gzip_tested tint) 1144 16 1 _ (Lr _gzip_tested tint _ _ ltac:(vm_compute; reflexivity)) Hg) as (c4 & L4 & _).
    destruct (rr_log _ _ _ _ _ Rp) as (bl & ol & Hl & Nb & Fl & Va).
    destruct (log_inv m bl ol Hl) as (bc & oc & Lco & Llo).
    change (fn_body F) with (Ssequence log_stmt (Ssequence (Ssequence
      (Sset _t'2 (r_ _internal tint)) (Sifthenelse (Eunop Onotbool (Etempvar _t'2 tint) tint) then_stmt
        ltac:(let s := eval cbn [f_ngx_http_handler fn_body] in (fn_body f_ngx_http_handler) in
          match s with Ssequence _ (Ssequence (Ssequence _ (Sifthenelse _ _ ?r)) _) => exact r end))) tail_stmt)).
    apply g_seq. unfold log_stmt. apply g_seq. eapply g_set.
    { eapply (ev_val _ _ _ _ 8 Mint64); [reflexivity|apply lv_r; [exact R|vm_compute; reflexivity]|exact Lco]. }
    apply g_skip, g_seq. eapply g_set.
    { eapply eval_Elvalue with (bf := Full).
      - destruct look_conn as (co & Lk1 & Mb). eapply eval_Efield_struct with (co := co); [|reflexivity| |].
        + eapply eval_Elvalue; [apply eval_Ederef, eval_Etempvar, PTree.gss|]. apply deref_loc_copy. reflexivity.
        + rewrite (un_cenv ge fd U). exact Lk1.
        + rewrite fo, Mb. vm_compute. reflexivity.
      - eapply deref_loc_value; [reflexivity|exact Llo]. }
    apply g_skip.
    match goal with |- G (State _ _ _ _ ?l _) => set (le1 := l) end.
    assert (R1 : rin le1) by (unfold rin, le1; rewrite !PTree.gso by discriminate; exact R).
    destruct (Mem.valid_access_store m Mint64 bl _ (Vlong Int64.zero) Va) as [m0 St].
    destruct (other_store b o m Mint64 bl _ _ m0 St Nb W) as (W0 & Same).
    eapply g_step; [exact Logic.I| |].
    { eapply step_assign with (loc := bl) (bf := Full) (v := Vlong Int64.zero) (v2 := Vlong Int64.zero).
      - destruct look_log as (co & Lk1 & Mb). eapply eval_Efield_struct with (co := co); [|reflexivity| |].
        + eapply eval_Elvalue; [apply eval_Ederef, eval_Etempvar, PTree.gss|]. apply deref_loc_copy. reflexivity.
        + rewrite (un_cenv ge fd U). exact Lk1.
        + rewrite fo, Mb. exact action_eq.
      - eapply eval_Ecast; [apply eval_Econst_int|reflexivity].
      - reflexivity.
      - eapply assign_loc_value; [reflexivity|]. unfold Mem.storev. rewrite zle_true by exact Fl. exact St. }
    apply g_skip, g_seq, g_seq. eapply g_set.
    { eapply (ev_bits _ _ _ _ 1148 5 1 c1); [reflexivity|lia|lia|lia|apply lv_r; [exact R1|vm_compute; reflexivity]|].
      rewrite Same. exact Lk. }
    apply g_skip. rewrite <- Xi.
    match goal with |- G (State _ _ _ _ ?l _) => set (le2 := l) end.
    assert (R2 : rin le2) by (unfold rin, le2; rewrite PTree.gso by discriminate; exact R1).
    eapply g_if with (bb := true); [eapply eval_Eunop; [apply eval_Etempvar, PTree.gss|reflexivity]|reflexivity|].
    apply (g_then i _ le2 m0 c c1); rewrite ?Same; try assumption.
    - split; [exact W0|]. rewrite !Same. repeat split; eauto.
    - exact (rr_method_r _ _ _ _ _ Rp).
    - exact (rr_version_r _ _ _ _ _ Rp).
    - exact (rr_ctype_r _ _ _ _ _ Rp).
    - symmetry. exact Xc.
    - symmetry. exact Xk.
    - intros le' m' R' I'. apply g_skip. exact (g_tail _ le' m' R' I').
  Qed.
End Run.

(** ** The results *)

Lemma handler_range i : 0 <= K.ka_old i <= 1 -> 0 <= K.handler_keepalive i <= 1.
Proof. intros H. unfold K.handler_keepalive. repeat match goal with |- context [if ?x then _ else _] => destruct x end; lia. Qed.

Lemma ka_is_reads ge fd b o k m : Unit ge fd -> 0 <= k <= 1 -> ka_is b o k m ->
  reads ge m (Vptr b o) (r_ _keepalive tint) (Vint (Int.repr k)).
Proof.
  intros U Kr (c & L & X). rewrite <- X.
  apply (ev_bits ge b o empty_env (PTree.set _r (Vptr b o) (PTree.empty val)) m (r_ _keepalive tint) 1148 1 1 c);
    [reflexivity|lia|lia|lia| |exact L].
  apply (lv_r ge fd U); [apply PTree.gss|vm_compute; reflexivity].
Qed.

(** From a represented request, the function runs to its call of
    [ngx_http_core_run_phases] with no external event, passes it [r], and
    [r->keepalive] is then [handler_keepalive] of the fields. *)
Theorem handler_runs ge fd b o i K0 m : Unit ge fd -> ReqRep ge m b o i ->
  exists K1 m1, quiet_path ge fd (Callstate (Internal f_ngx_http_handler) [Vptr b o] K0 m) (Callstate fd [Vptr b o] K1 m1) /\
    reads ge m1 (Vptr b o) (r_ _keepalive tint) (Vint (Int.repr (K.handler_keepalive i))).
Proof.
  intros U Rp. pose proof (handler_range i (rr_old_r _ _ _ _ _ Rp)) as Kr.
  assert (Ft : Ptrofs.unsigned o + 1344 <= Ptrofs.max_unsigned).
  { pose proof (rr_fit _ _ _ _ _ Rp) as H. replace (sizeof cenv treq) with 1344 in H by (vm_compute; reflexivity). exact H. }
  destruct (g_body ge fd U b o (rr_align _ _ _ _ _ Rp) Ft (K.handler_keepalive i) Kr i K0 m Rp eq_refl) as (K1 & m1 & P & Ka).
  exists K1, m1. split; [exact P|]. exact (ka_is_reads ge fd b o _ m1 U Kr Ka).
Qed.

(** Every execution does: the program relation is the graph of the
    function model on represented requests. *)
Theorem ka_run_model ge i k : KaRun ge i k -> k = K.handler_keepalive i.
Proof.
  intros (fd & b & o & K0 & m & args & K1 & m1 & U & Rp & Fc & -> & n & Rd & ->).
  destruct (handler_runs ge fd b o i K0 m U Rp) as (K2 & m2 & P & Rd2).
  pose proof (quiet_first_call ge fd _ _ _ P eq_refl Fc) as Eq. injection Eq as -> ->.
  pose proof (expr_det ge _ _ _ _ _ _ Rd Rd2) as V. injection V as ->.
  pose proof (handler_range i (rr_old_r _ _ _ _ _ Rp)) as Kr.
  apply Int.unsigned_repr. change Int.max_unsigned with 4294967295. lia.
Qed.

(** And there is one, from every represented request. *)
Theorem ka_run_total ge fd b o i m : Unit ge fd -> ReqRep ge m b o i -> KaRun ge i (K.handler_keepalive i).
Proof.
  intros U Rp. destruct (handler_runs ge fd b o i Kstop m U Rp) as (K1 & m1 & P & Rd).
  exists fd, b, o, Kstop, m, [Vptr b o], K1, m1.
  split; [exact U|]. split; [exact Rp|]. split; [exact (quiet_is_first ge fd _ _ P eq_refl)|]. split; [reflexivity|].
  eexists. split; [exact Rd|].
  pose proof (handler_range i (rr_old_r _ _ _ _ _ Rp)) as Kr.
  symmetry. apply Int.unsigned_repr. change Int.max_unsigned with 4294967295. lia.
Qed.
