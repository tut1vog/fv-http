(** * The whole buffer of the next request (IV252-IV254)

    [Handoff.NextEntry] says what the handler of [rev] reads from [pos] on.
    The invariant of the loop that parses the request line
    ([Verif_process_line_defs.line_inv]) is about the whole of
    [r->header_in]: its [start] and [end], and the bytes before [pos] too.

    - [KeepBuf]: [Handoff.KeepEntry] for the connection's own buffer, with
      [start] and [end]; the bytes [w] are those from [start] on;
    - [BufAt]: what the C expressions of the next handler read there;
    - [keep_buffer]: after [ngx_http_set_keepalive] the buffer is the same:
      its two ends, the bytes [w], and [pos] behind the first [k];
    - [buf_model]: such a run is a [SpecNextBuf.nextbuf_ok]. *)

From Stdlib Require Import List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem InitRun CreateRun Cells KeepRun Handoff.
From NginxFV Require SpecRequestInit SpecHandoff SpecNextBuf.
Import ListNotations.
Local Open Scope Z_scope.
Module SN := NginxFV.SpecNextBuf.

Record KeepBuf (ge : genv) (ready : mem -> Prop) (own : mem -> region -> Prop) (m : mem) (r c rev : val) (w : list Z) (k : nat) (cap : Z) : Prop := mkKeepBuf {
  kb_state : exists n bb os op ol oe T,
    r = n_r n /\ c = n_c n /\ rev = n_rev n /\ Fits n /\ Genv.find_symbol ge _ngx_posted_events = Some (n_bq n) /\
    Ptrofs.unsigned op = Ptrofs.unsigned os + Z.of_nat k /\ Ptrofs.unsigned ol = Ptrofs.unsigned os + Z.of_nat (length w) /\
    n_cb n = n_b n /\ n_bx n = [(32, Mint64, is (Vptr bb os)); (40, Mint64, is (Vptr bb oe))] /\ Ptrofs.unsigned oe = Ptrofs.unsigned os + cap /\
    Tail n T /\ Dj (map fst (ws0 n bb os op ol (map Int.repr w) Vnullptr T)) /\
    ready m /\ Forall (fun x => own m (fst x) /\ Facts m (fst x) (snd x)) (ws0 n bb os op ol (map Int.repr w) Vnullptr T);
  kb_left : (k < length w)%nat;
  kb_cap : Z.of_nat (length w) <= cap;
  kb_bytes : Forall (fun z => 0 <= z < 256) w }.

Lemma keep_buf_entry ge ready own m r c rev w k cap : KeepBuf ge ready own m r c rev w k cap -> KeepEntry ge ready own m r c rev w k.
Proof.
  intros [(n & bb & os & op & ol & oe & T & E1 & E2 & E3 & Ft & Fq & Hp & Hl & Cb & _ & _ & Tl & D & Rd & HS) Lf _ Hb].
  split; [|exact Lf|exact Hb]. exists n, bb, os, op, ol, Vnullptr, T, T. repeat (split; [assumption|]). split; [exact (P_own _ _ Cb)|]. auto.
Qed.

Definition BufAt (ge : genv) (m : mem) (rev : val) (w : list Z) (k : nat) (cap : Z) : Prop :=
  exists b os op ol oe, from_rev ge m rev (e_buf _start) (Vptr b os) /\ from_rev ge m rev (e_buf _pos) (Vptr b op) /\
    from_rev ge m rev (e_buf _last) (Vptr b ol) /\ from_rev ge m rev (e_buf _end) (Vptr b oe) /\
    Ptrofs.unsigned op = Ptrofs.unsigned os + Z.of_nat k /\ Ptrofs.unsigned ol = Ptrofs.unsigned os + Z.of_nat (length w) /\ Ptrofs.unsigned oe = Ptrofs.unsigned os + cap /\
    Bytes m b (Ptrofs.unsigned os) w.

Theorem keep_buffer ge create palloc pcalloc destroy freq rdev dtimer close (A : Alloc ge create palloc pcalloc) m r c rev w k cap l v m' :
  Unit ge create palloc pcalloc destroy -> Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close ->
  KeepBuf ge (ready _ _ _ _ A) (own _ _ _ _ A) m r c rev w k cap ->
  execution ge (Internal f_ngx_http_set_keepalive) [r] m l v m' ->
  Closes ge close c l m' \/ (NextEntry ge m' rev (skipn k w) SI.new_request /\ BufAt ge m' rev w k cap).
Proof.
  intros U Ce KB R0. destruct (keep_handoff _ _ _ _ _ _ _ _ _ A _ _ _ _ _ _ _ _ _ U Ce (keep_buf_entry _ _ _ _ _ _ _ _ _ _ KB) R0) as [Cl|Nx]; [left; exact Cl|].
  destruct KB as [(n & bb & os & op & ol & oe & T & -> & -> & -> & Ft & Fq & Hp & Hl & Cb & Bx & He & Tl & D & HS) Lf Lc Hb]. destruct R0 as (K & CK & R).
  assert (Lt : Ptrofs.ltu op ol = true) by (unfold Ptrofs.ltu; apply zlt_true; lia).
  assert (Pk : forall TR : RunTo.Run, Picks ge create palloc pcalloc A close n bb os op ol (map Int.repr w) T Vnullptr) by (intros TR; eapply pick_own; eassumption).
  destruct (keep_runs _ _ _ _ _ U A _ _ _ _ Ce _ _ _ _ _ _ Ft Fq Lt _ _ _ _ CK D HS (Pk l) _ _ (ran_all _ _ _ _ _ _ R)) as [Cl|(br & o & bh & Fr & Fh & _ & Hd)]; [left; exact Cl|right].
  split; [exact Nx|]. clear Nx.
  destruct Ft as [_ Fc _ _ Fb _ Fv _ _]. pose proof (un_cenv _ _ _ _ _ U) as Cv.
  unfold c_done, c_buf in Hd. cbn [app] in Hd. rewrite Bx in Hd.
  inversion Hd as [|? ? [_ Hr] Hd1]; subst. inversion Hd1 as [|? ? [_ Hc] Hd2]; subst. inversion Hd2 as [|? ? [_ Hbf] Hd3]; subst. inversion Hd3 as [|? ? [_ Hby] Hd4]; subst. inversion Hd4 as [|? ? [_ Hrv] _]; subst.
  cbn [fst snd] in *. clear Hd Hd1 Hd2 Hd3 Hd4 R.
  destruct (n_rev n) as [| | | | |bv ov] eqn:Erev; try contradiction. destruct (n_c n) as [| | | | |bc oc] eqn:Ec; try contradiction. destruct (n_b n) as [| | | | |bu ou] eqn:Eb; try contradiction.
  set (le := PTree.set _rev (Vptr bv ov) (PTree.empty val)).
  assert (E0 : eval_expr ge empty_env le m' (Etempvar _rev (tptr tev)) (Vptr bv ov)) by (apply eval_Etempvar; apply PTree.gss).
  assert (E1 : eval_expr ge empty_env le m' e_c (Vptr bc oc)).
  { eapply ptr_cast; [|reflexivity]. eapply field_read; [exact E0|..]; fld Cv. }
  assert (E2 : eval_expr ge empty_env le m' e_r (Vptr br o)).
  { eapply ptr_cast; [|reflexivity]. eapply field_read; [exact E1|..]; fld Cv. }
  assert (E3 : eval_expr ge empty_env le m' e_hin (Vptr bu ou)).
  { eapply field_read; [exact E2|..]; [| | |exact Fr|exact Hr|]; try fld Cv. }
  exists bb, os, op, ol, oe. do 4 (split; [eapply field_read; [exact E3|..]; fld Cv|]). split; [exact Hp|]. split; [exact Hl|]. split; [exact He|].
  intros i z N. split; [rewrite Forall_forall in Hb; apply Hb; exact (nth_error_In _ _ N)|].
  pose proof (map_nth_error Int.repr _ _ N) as N'. apply (bytes_facts _ 0) in N'. unfold Facts in Hby. rewrite Forall_forall in Hby. specialize (Hby _ N'). cbn in Hby.
  destruct Hby as (_ & _ & v' & Ld & X). unfold is in X. subst v'. rewrite <- Ld. f_equal.
Qed.

(** What the expressions read is a function of the memory. *)
Lemma buf_det ge m rev w w' k k' cap cap' : BufAt ge m rev w k cap -> BufAt ge m rev w' k' cap' -> w = w' /\ k = k' /\ cap = cap'.
Proof.
  intros (b & os & op & ol & oe & S & P & L & E & Hp & Hl & He & B) (b' & os' & op' & ol' & oe' & S' & P' & L' & E' & Hp' & Hl' & He' & B').
  pose proof (from_rev_det _ _ _ _ _ _ S S') as X. injection X as <- <-. pose proof (from_rev_det _ _ _ _ _ _ P P') as X. injection X as <-.
  pose proof (from_rev_det _ _ _ _ _ _ L L') as X. injection X as <-. pose proof (from_rev_det _ _ _ _ _ _ E E') as X. injection X as <-.
  split; [|lia]. apply nth_error_ext. intros j. destruct (nth_error w j) as [z|] eqn:N.
  - destruct (nth_error w' j) as [z'|] eqn:N'; [|apply nth_error_None in N'; assert (nth_error w j <> None) as H by congruence; apply nth_error_Some in H; lia].
    destruct (B _ _ N) as [Rz Lz]. destruct (B' _ _ N') as [Rz' Lz']. assert (X : Int.repr z = Int.repr z') by congruence. f_equal.
    apply (f_equal Int.unsigned) in X. rewrite !Int.unsigned_repr in X by (change Int.max_unsigned with 4294967295; lia). exact X.
  - apply nth_error_None in N. symmetry. apply nth_error_None. lia.
Qed.

(** ** As a relation of the model *)
Definition BufRun (ge : genv) (x : SN.nextbuf) : Prop :=
  let h := SN.nb_hand x in
  exists create palloc pcalloc destroy freq rdev dtimer close (A : Alloc ge create palloc pcalloc) m r c rev l v m',
    Unit ge create palloc pcalloc destroy /\ Callees ge (ready _ _ _ _ A) (own _ _ _ _ A) freq rdev dtimer close /\
    KeepBuf ge (ready _ _ _ _ A) (own _ _ _ _ A) m r c rev (SH.hd_before h) (SH.hd_used h) (SN.nb_cap x) /\
    execution ge (Internal f_ngx_http_set_keepalive) [r] m l v m' /\ ~ Closes ge close c l m' /\
    NextEntry ge m' rev (SH.hd_next h) (SH.hd_init h).

Theorem buf_model ge x : BufRun ge x -> SN.nextbuf_ok x.
Proof.
  intros (cr & pa & pc & de & fr & rd & ti & cl & A & m & r & c & rev & l & v & m' & U & Ce & En & R & N & X).
  split; [|split; [exact (kb_left _ _ _ _ _ _ _ _ _ _ En)|exact (kb_cap _ _ _ _ _ _ _ _ _ _ En)]].
  apply (hand_model ge). exists cr, pa, pc, de, fr, rd, ti, cl, A, m, r, c, rev, l, v, m'. do 2 (split; [assumption|]). split; [exact (keep_buf_entry _ _ _ _ _ _ _ _ _ _ En)|]. auto.
Qed.
