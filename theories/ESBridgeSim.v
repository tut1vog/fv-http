(** * ES-VI-E1-C, part 1: the byte-level front end simulated by ES240's full step (ES261–ES266)

    ES-VI-E1-B ([ESBridgeRun]) refined [H2Chain]'s byte-level front end
    to ES's request receiver only ([qrout], [cstep], [mev]).  This file
    lifts that refinement to ES240's full step [ESBi.bstep]: the core
    stream lifecycle ([ESMux]), the response-direction layers it sits on
    ([ESMuxTerm], [ESFlow], [ESFrame]), the client's sender automaton
    ([sauto]), the connection and stream windows, and the request
    delivery labels.

    - ES261 [BridgeScope]: the common execution domain.  It has only
      conditions on the input frames and on the configuration: every
      frame accepted and the frames assembled by [H2Wire.glue] (B1's
      [Scope]); no RST_STREAM frame; the unpadded DATA lengths sum to at
      most ES's initial window [W]; the concrete stream limit is at most
      ES's [lim].  It does not mention ES's state, the simulation
      relation or any source witness ([bscope_b] decides it from the
      frames and the configuration alone, INV160).
    - ES262 [ren]: the stream renaming, concrete stream id to ES's
      [2 i + 1] for the [i]-th stream opened; injective on the opened
      streams ([ren_inj]).
    - [trs]: the translation of the concrete frames into ES240 events:
      one [MOpen] for the connection; for a frame opening a stream, a
      submission and an [MStart]; for every request frame, the client's
      [BQSend] of the renamed abstract frame followed by the server's
      [BQRecv].
    - ES263 lifecycle: every opened stream is [SOpen] in ES's core; the
      concrete stream state (open or half-closed (remote)) and the open
      field block determine ES's sender automaton state ([spof]).
    - ES264 [sauto] succeeds on every accepted frame (from the concrete
      RFC 9113 state machine, not assumed).
    - ES265 windows: with the resource condition, both directions'
      connection and stream windows never block, and the connection
      windows are exactly [W] minus the DATA consumed.
    - ES266 [sim_run] / [es266]: the translated events run under
      [ESBi.brun] from the initial state [bi0], and the final state is
      related to the concrete run by [SimR] (INV151).

    One direction only (concrete to ES), one front-end connection, the
    request direction; the response direction's state is only the core
    and the layers' bookkeeping for the opened streams. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec ReqFwd H2Chain INVCore ESMux INVMux ESMuxTerm ESFlow ESFrame ESMsgFrame ESReq ESBi.
From FvHttp Require H2Wire H2Frame H2State Hpack.
From FvHttp Require Import ESBridgeRun.
From FvHttp Require ESXJoint.
Import ListNotations.

(** ** ES262: the renaming *)
Fixpoint idx (ol : list nat) (s : nat) : nat :=
  match ol with [] => 0 | a :: l => if Nat.eqb a s then 0 else S (idx l s) end.

Definition ren (ol : list nat) (s : nat) : nat := 2 * idx ol s + 1.

Definition rnf (ol : list nat) (xf : xframe) : xframe := mkXF (ren ol (xsid xf)) (xk xf).

Definition mem (ol : list nat) (s : nat) : bool := existsb (Nat.eqb s) ol.

Lemma mem_in ol s : mem ol s = true <-> In s ol.
Proof.
  unfold mem. rewrite existsb_exists. split.
  - intros (a & I & E). apply Nat.eqb_eq in E. subst. exact I.
  - intros I. exists s. split; [exact I|apply Nat.eqb_refl].
Qed.

Lemma idx_lt ol s : In s ol -> idx ol s < length ol.
Proof.
  induction ol as [|a l IH]; cbn; [intros []|]. intros [E|I].
  - subst. rewrite Nat.eqb_refl. lia.
  - destruct (Nat.eqb a s); [lia|]. specialize (IH I). lia.
Qed.

Lemma idx_nth ol s : In s ol -> nth (idx ol s) ol 0 = s.
Proof.
  induction ol as [|a l IH]; cbn; [intros []|]. intros I.
  destruct (Nat.eqb_spec a s) as [E|N]; [exact E|]. apply IH. destruct I as [E|I]; [congruence|exact I].
Qed.

Lemma nth_idx ol i : NoDup ol -> i < length ol -> idx ol (nth i ol 0) = i.
Proof.
  revert i. induction ol as [|a l IH]; intros i Nd L; cbn in L; [lia|].
  inversion Nd as [|a0 l0 Na Nl]; subst. destruct i as [|i]; cbn; [rewrite Nat.eqb_refl; reflexivity|].
  destruct (Nat.eqb_spec a (nth i l 0)) as [E|_].
  - exfalso. apply Na. rewrite E. apply nth_In. lia.
  - f_equal. apply IH; [exact Nl|lia].
Qed.

Lemma idx_app ol a s : In s ol -> idx (ol ++ [a]) s = idx ol s.
Proof.
  induction ol as [|b l IH]; cbn; [intros []|]. intros I.
  destruct (Nat.eqb b s) eqn:E; [reflexivity|]. f_equal. apply IH.
  destruct I as [I|I]; [subst; rewrite Nat.eqb_refl in E; discriminate|exact I].
Qed.

Lemma idx_last ol a : ~ In a ol -> idx (ol ++ [a]) a = length ol.
Proof.
  induction ol as [|b l IH]; cbn; [rewrite Nat.eqb_refl; reflexivity|]. intros N.
  destruct (Nat.eqb_spec b a) as [E|_]; [exfalso; apply N; left; exact E|]. f_equal. apply IH. intros I. apply N. right. exact I.
Qed.

Lemma ren_app ol a s : In s ol -> ren (ol ++ [a]) s = ren ol s.
Proof. intros I. unfold ren. rewrite idx_app by exact I. reflexivity. Qed.

(** INV153: the renaming is injective on the opened streams. *)
Theorem ren_inj ol s s' : In s ol -> In s' ol -> ren ol s = ren ol s' -> s = s'.
Proof.
  intros I I' E. unfold ren in E. assert (Ei : idx ol s = idx ol s') by lia.
  rewrite <- (idx_nth ol s I), <- (idx_nth ol s' I'), Ei. reflexivity.
Qed.

Lemma ren_eqb ol s s' : In s ol -> In s' ol -> Nat.eqb (ren ol s) (ren ol s') = Nat.eqb s s'.
Proof.
  intros I I'. destruct (Nat.eqb_spec s s') as [->|N]; [apply Nat.eqb_refl|].
  apply Nat.eqb_neq. intros E. exact (N (ren_inj ol s s' I I' E)).
Qed.

(** ** The translation *)
Section Tr.
Context {Q : Type}.
Variable cf : nat -> nat.
Variable qf : nat -> Q.

Definition xl0 (e : ESMux.mev Q piece) : bev Q := BX (XLift (FT (TCore e))).

Definition bnew (ol : list nat) (f : H2Wire.frame) : bool := carries f && negb (mem ol (H2Wire.f_sid f)).

Definition ol_next (ol : list nat) (f : H2Wire.frame) : list nat := if bnew ol f then ol ++ [H2Wire.f_sid f] else ol.

Definition tr1 (ol : list nat) (f : H2Wire.frame) : list (bev Q) :=
  (if bnew ol f then [xl0 (MSubmit (cf (length ol)) (qf (length ol))); xl0 (MStart (length ol) 0)] else []) ++
  (if carries f then match absf f with Some xf => [BQSend 0 (rnf (ol_next ol f) xf); BQRecv 0] | None => [] end else []).

Fixpoint trs (ol : list nat) (fs : list H2Wire.frame) : list (bev Q) :=
  match fs with [] => [] | f :: fs' => tr1 ol f ++ trs (ol_next ol f) fs' end.

Fixpoint olf (ol : list nat) (fs : list H2Wire.frame) : list nat :=
  match fs with [] => ol | f :: fs' => olf (ol_next ol f) fs' end.

Definition bevs (fs : list H2Wire.frame) : list (bev Q) := xl0 (MOpen 0) :: trs [] fs.

End Tr.

(** ** ES261: the scope *)
Definition rlen (f : H2Wire.frame) : nat := match absf f with Some xf => fclen xf | None => 0 end.
Definition rsum (fs : list H2Wire.frame) : nat := fold_right (fun f n => rlen f + n) 0 fs.
Definition no_rst (fs : list H2Wire.frame) : bool := forallb (fun f => negb (Nat.eqb (H2Wire.f_type f) H2Frame.FT_RST_STREAM)) fs.

(** ** The concrete RFC 9113 state machine on one accepted frame *)
Section Conc.
Variables (pr : H2State.sprofile) (rl : H2State.role) (limit : nat).

Local Abbreviation lk c s := (H2State.lookup_state (H2State.c_streams c) s).

Lemma carries_cases f : carries f = true ->
  H2Wire.f_type f = H2Wire.FT_HEADERS \/ H2Wire.f_type f = H2Wire.FT_CONTINUATION \/ H2Wire.f_type f = H2Wire.FT_DATA.
Proof.
  unfold carries. intros H. apply orb_true_iff in H as [H|H]; [apply orb_true_iff in H as [H|H]|];
    apply Nat.eqb_eq in H; auto.
Qed.

Ltac teq t := let E := fresh in destruct (Nat.eqb_spec t) as [E|E]; [try (rewrite E in *; discriminate)|].

(** A request frame is never on stream 0. *)
Lemma cr_zero c f c' : carries f = true -> H2State.conn_recv pr rl limit c f = H2State.CStepOk c' -> H2Wire.f_sid f <> 0.
Proof.
  intros Ca H Z. unfold H2State.conn_recv in H. rewrite Z in H. cbn [Nat.eqb] in H.
  destruct (carries_cases f Ca) as [T|[T|T]]; rewrite T in H; discriminate H.
Qed.

Lemma esc_ok sid e c c' : H2State.apply_escalation pr sid e c <> H2State.CStepOk c'.
Proof. unfold H2State.apply_escalation. destruct (H2State.sp_escalate pr); discriminate. Qed.

(** A request frame on an idle stream: only a HEADERS frame that opens it. *)
Lemma cr_idle c f c' : carries f = true -> lk c (H2Wire.f_sid f) = H2State.StIdle ->
  H2State.conn_recv pr rl limit c f = H2State.CStepOk c' ->
  H2Wire.f_type f = H2Wire.FT_HEADERS /\ H2State.c_open c < limit /\
  lk c' (H2Wire.f_sid f) = (if H2State.ends_stream f then H2State.StHCRemote else H2State.StOpen) /\
  (forall s, s <> H2Wire.f_sid f -> lk c' s = lk c s) /\ H2State.c_open c' = S (H2State.c_open c).
Proof.
  intros Ca Li H. pose proof (cr_zero c f c' Ca H) as Z. unfold H2State.conn_recv in H.
  apply Nat.eqb_neq in Z. rewrite Z, Li in H.
  destruct (carries_cases f Ca) as [T|[T|T]]; rewrite T in H; cbn [Nat.eqb andb negb H2Frame.known_type Nat.leb H2Wire.FT_HEADERS H2Wire.FT_CONTINUATION H2Wire.FT_DATA H2Frame.FT_GOAWAY] in H.
  - destruct (H2State.open_check pr rl limit c (H2Wire.f_sid f)) as [e|] eqn:Eo.
    { destruct e; try discriminate H; exfalso; exact (esc_ok _ _ _ _ H). }
    unfold H2State.recv_step in H. rewrite T in H. cbn [Nat.eqb negb H2Frame.known_type Nat.leb H2Wire.FT_HEADERS H2Frame.FT_PRIORITY H2Wire.FT_CONTINUATION] in H.
    destruct (H2State.peer_initiated rl (H2Wire.f_sid f)); [|discriminate H].
    injection H as <-. cbn [H2State.c_streams H2State.c_open].
    split; [exact T|]. split.
    + unfold H2State.open_check in Eo. destruct (negb _); [discriminate|]. destruct (Nat.leb _ _); [discriminate|].
      destruct (H2State.c_goaway c); [discriminate|]. destruct (Nat.leb_spec limit (H2State.c_open c)); [discriminate|lia].
    + split; [rewrite H2State.lookup_set; destruct (H2State.ends_stream f); reflexivity|].
      split; [|reflexivity]. intros s N. apply H2State.lookup_set_other. apply Nat.eqb_neq. auto.
  - unfold H2State.recv_step in H. rewrite T in H. cbn in H. discriminate H.
  - unfold H2State.recv_step in H. rewrite T in H. cbn in H. discriminate H.
Qed.

(** A request frame on an open or half-closed (remote) stream. *)
Lemma cr_live c f c' : carries f = true ->
  (lk c (H2Wire.f_sid f) = H2State.StOpen \/ lk c (H2Wire.f_sid f) = H2State.StHCRemote) ->
  H2State.conn_recv pr rl limit c f = H2State.CStepOk c' ->
  H2State.c_open c' = H2State.c_open c /\ (forall s, s <> H2Wire.f_sid f -> lk c' s = lk c s) /\
  (H2Wire.f_type f = H2Wire.FT_CONTINUATION -> lk c' (H2Wire.f_sid f) = lk c (H2Wire.f_sid f)) /\
  (H2Wire.f_type f <> H2Wire.FT_CONTINUATION -> lk c (H2Wire.f_sid f) = H2State.StOpen /\
     lk c' (H2Wire.f_sid f) = (if H2State.ends_stream f then H2State.StHCRemote else H2State.StOpen)).
Proof.
  intros Ca Lv H. pose proof (cr_zero c f c' Ca H) as Z. unfold H2State.conn_recv in H.
  apply Nat.eqb_neq in Z. rewrite Z in H.
  assert (Hn : match lk c (H2Wire.f_sid f) with H2State.StIdle => true | _ => false end = false)
    by (destruct Lv as [L|L]; rewrite L; reflexivity).
  rewrite Hn, andb_false_r in H.
  unfold H2State.recv_step in H. cbv zeta in H. unfold H2State.ends_stream in *.
  destruct (carries_cases f Ca) as [T|[T|T]]; rewrite T in H |- *; cbn in H;
    destruct Lv as [L|L]; rewrite L in H; cbn in H; try (exfalso; exact (esc_ok _ _ _ _ H)).
  all: cbn [Nat.eqb orb andb H2Wire.FT_HEADERS H2Wire.FT_CONTINUATION H2Wire.FT_DATA].
  all: destruct (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_STREAM); injection H as <-; cbn [H2State.c_streams H2State.c_open].
  all: split; [reflexivity|]; split; [intros s N; apply H2State.lookup_set_other, Nat.eqb_neq; auto|].
  all: rewrite H2State.lookup_set; split; [intros E; first [rewrite L; reflexivity|discriminate E]|].
  all: intros E; first [exfalso; apply E; reflexivity|split; [exact L|reflexivity]].
Qed.

(** A frame that carries no request content and is not RST_STREAM changes
    no stream's state. *)
Lemma cr_other c f c' : carries f = false -> Nat.eqb (H2Wire.f_type f) H2Frame.FT_RST_STREAM = false ->
  H2State.conn_recv pr rl limit c f = H2State.CStepOk c' ->
  H2State.c_open c' = H2State.c_open c /\ forall s, lk c' s = lk c s.
Proof.
  intros Ca Rs H. unfold carries in Ca. apply orb_false_iff in Ca as (Ca & Td). apply orb_false_iff in Ca as (Th & Tc).
  unfold H2State.conn_recv in H.
  destruct (Nat.eqb (H2Wire.f_sid f) 0).
  { repeat match type of H with context [if ?b then _ else _] => destruct b end; try discriminate H;
      injection H as <-; split; reflexivity. }
  destruct (Nat.eqb (H2Wire.f_type f) H2Frame.FT_GOAWAY); [injection H as <-; split; reflexivity|].
  destruct (negb (H2Frame.known_type (H2Wire.f_type f))); [injection H as <-; split; reflexivity|].
  rewrite Th in H. cbn [andb] in H.
  destruct (H2State.recv_step pr rl (lk c (H2Wire.f_sid f)) f) as [st'|e|e|] eqn:Er;
    [|exfalso; exact (esc_ok _ _ _ _ H)|discriminate H|discriminate H].
  injection H as <-. cbn [H2State.c_streams H2State.c_open]. split; [reflexivity|].
  assert (St : st' = lk c (H2Wire.f_sid f)).
  { unfold H2State.recv_step in Er. cbv zeta in Er. unfold H2State.ends_stream in Er. rewrite ?Th, ?Td, ?Tc, ?Rs in Er. cbn [orb andb] in Er.
    destruct (negb (H2Frame.known_type _)); [injection Er as <-; reflexivity|].
    destruct (Nat.eqb _ H2Frame.FT_PRIORITY); [injection Er as <-; reflexivity|].
    destruct (lk c (H2Wire.f_sid f));
      repeat match type of Er with context [if ?b then _ else _] => destruct b end;
      try discriminate Er; injection Er as <-; reflexivity. }
  subst st'. intros s. destruct (Nat.eq_dec s (H2Wire.f_sid f)) as [->|N].
  - apply H2State.lookup_set.
  - apply H2State.lookup_set_other. apply Nat.eqb_neq. auto.
Qed.

End Conc.

(** ** The ES side's initial state and its response-direction part *)
Section Sim.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.
Variable hp : Hpack.hprofile.
Variable p : H2Msg.mprofile.
Variable W : nat.
Variable cf : nat -> nat.
Variable qf : nat -> Q.

Local Abbreviation HS := Hpack.hstate.
Local Abbreviation step := (ESBi.bstep lim d0 dec info (Hpack.hstate0 hp) (hq hp) p W).
Local Abbreviation run := (ESBi.brun lim d0 dec info (Hpack.hstate0 hp) (hq hp) p W).

Definition ekey (i : nat) : key := (0, 1, 2 * i + 1).

Definition bi0 : bstate Q D HS :=
  mkB (mkXst (mkFS (mkT (mkM [] [mkSlot 0 false 0] []) [mkC None 0] [] []) [fresh] []) [xc0 d0] [])
      [qc0 (Hpack.hstate0 hp) W] [].

Lemma bi0_init : BInit d0 (Hpack.hstate0 hp) W bi0.
Proof.
  split; [|split; reflexivity]. split; [|split; reflexivity].
  split; [|split; reflexivity]. split; [split; [reflexivity|split; [reflexivity|]]|].
  - intros sl [E|[]]. subst. reflexivity.
  - split; [reflexivity|]. split; [intros ci [E|[]]; subst; reflexivity|]. split; reflexivity.
Qed.

Definition subs (m : nat) : list (nat * Q) := map (fun i => (cf i, qf i)) (seq 0 m).
Definition strs (n : nat) : list strm := map (fun i => mkStrm (ekey i) i SOpen) (seq 0 n).

(** The response-direction state after [m] submissions and [n] streams. *)
Definition bxs (m n : nat) : xstate Q D :=
  mkXst (mkFS (mkT (mkM (subs m) [mkSlot 1 true n] (strs n)) [mkC None 0] [] [])
              [fresh] (map (fun i => (ekey i, INITW, INITW)) (seq 0 n)))
        [xc0 d0] (map (fun i => xs0 (ekey i)) (seq 0 n)).

Lemma seq_snoc n : seq 0 (S n) = seq 0 n ++ [n].
Proof. rewrite seq_S. reflexivity. Qed.

Lemma existsb_map' {A B} (f : B -> bool) (g : A -> B) l : existsb f (map g l) = existsb (fun x => f (g x)) l.
Proof. induction l as [|a l IH]; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma filter_all {A B} (P : B -> bool) (g : A -> B) l : (forall a, In a l -> P (g a) = true) -> length (filter P (map g l)) = length l.
Proof.
  induction l as [|a l IH]; cbn; [reflexivity|]. intros H. rewrite (H a (or_introl eq_refl)). cbn.
  rewrite IH; [reflexivity|]. intros b I. apply H. right. exact I.
Qed.

Lemma started_strs n g : started (strs n) g = Nat.ltb g n.
Proof.
  unfold started, strs. rewrite existsb_map'. cbn [ssub].
  destruct (Nat.ltb_spec g n) as [L|L].
  - apply existsb_exists. exists g. split; [apply in_seq; lia|apply Nat.eqb_refl].
  - apply not_true_iff_false. intros Ex. apply existsb_exists in Ex as (i & I & E). apply in_seq in I.
    apply Nat.eqb_eq in E. lia.
Qed.

Lemma nactive_strs n : nactive (strs n) 0 1 = n.
Proof. unfold nactive, strs. rewrite filter_all; [apply length_seq|]. intros a _. reflexivity. Qed.

Lemma step_open : exists l, step bi0 (xl0 (MOpen 0)) = Some (mkB (bxs 0 0) [qc0 (Hpack.hstate0 hp) W] [], l) /\ bqdel l = None.
Proof. eexists. split; [reflexivity|reflexivity]. Qed.

Lemma step_submit n qcs ys : exists l,
  step (mkB (bxs n n) qcs ys) (xl0 (MSubmit (cf n) (qf n))) = Some (mkB (bxs (S n) n) qcs ys, l) /\ bqdel l = None.
Proof.
  assert (E : subs (S n) = subs n ++ [(cf n, qf n)]) by (unfold subs; rewrite seq_snoc, map_app; reflexivity).
  cbn -[subs strs seq]. rewrite !app_nil_r, <- E. eexists. split; reflexivity.
Qed.

Lemma step_start n qcs ys : n < lim -> exists l,
  step (mkB (bxs (S n) n) qcs ys) (xl0 (MStart n 0)) = Some (mkB (bxs (S n) (S n)) qcs (ys ++ [qs0 W (ekey n) n]), l) /\ bqdel l = None.
Proof.
  intros L. cbn -[subs strs seq].
  assert (Ls : length (subs (S n)) = S n) by (unfold subs; rewrite length_map, length_seq; reflexivity).
  rewrite Ls. change (existsb (fun t => ssub t =? n) (strs n)) with (started (strs n) n). rewrite started_strs, Nat.ltb_irrefl, Nat.leb_refl.
  change (length (filter (live_on 0 1) (strs n))) with (nactive (strs n) 0 1). rewrite nactive_strs.
  destruct lim as [|m'] eqn:El; [lia|]. replace (n <=? m') with true by (symmetry; apply Nat.leb_le; lia). cbn -[subs strs seq bresp_of].
  unfold bxs at 2, strs at 2. rewrite seq_snoc, !map_app. eexists. split; reflexivity.
Qed.

(** ** ES's request side, as a function of the concrete run *)
Local Abbreviation lk c s := (H2State.lookup_state (H2State.c_streams c) s).

Definition rro (ol : list nat) (ro : option (nat * bool * bytes)) : option (nat * bool * bytes) :=
  match ro with Some (s, es, acc) => Some (ren ol s, es, acc) | None => None end.

Definition qcof (ol : list nat) (st : rst) (u : nat) : qconn HS :=
  mkQC [] (qrst (rqc (RS (rro ol (r_ro st)) (r_e st) (r_ev st)))) (rro ol (r_ro st)) (r_e st) (W - u) (W - u) [] u u 0 0 false.

(** ES263: ES's sender automaton state of a concrete stream: the open
    field block decides [SPBlk]; otherwise half-closed (remote) is
    [SPEnd] and open is [SP0]. *)
Definition spof (c : H2State.conn) (ro : option (nat * bool * bytes)) (s : nat) : sph :=
  match ro with
  | Some (s', es, _) => if Nat.eqb s' s then SPBlk es else match lk c s with H2State.StHCRemote => SPEnd | _ => SP0 end
  | None => match lk c s with H2State.StHCRemote => SPEnd | _ => SP0 end
  end.

Definition StrR (ol : list nat) (c : H2State.conn) (st : rst) (u i : nat) (y : qstr) : Prop :=
  let s := nth i ol 0 in
  qkey y = ekey i /\ qsub y = i /\ qevs y = r_ev st s /\ (qph y, qacc y) = mfold nf s0 (r_ev st s) /\
  qsp y = spof c (r_ro st) s /\ qcws y = qsws y /\ W - u <= qcws y.

(** The concrete side's invariant. *)
Definition CInv (ol : list nat) (c : H2State.conn) (st : rst) : Prop :=
  NoDup ol /\ (forall s, In s ol <-> lk c s <> H2State.StIdle) /\
  (forall s, In s ol -> lk c s = H2State.StOpen \/ lk c s = H2State.StHCRemote) /\
  H2State.c_open c = length ol /\ (forall s, ~ In s ol -> r_ev st s = []) /\
  (forall s es acc, r_ro st = Some (s, es, acc) -> In s ol /\ (lk c s = H2State.StHCRemote <-> es = true)) /\
  (forall s m, In s ol -> mfold nf s0 (r_ev st s) = (RDone, m) -> lk c s = H2State.StHCRemote /\ oro st <> Some s).

(** INV151: the simulation relation between the concrete connection
    (stream states [c], ES receiver [st] of [ESBridgeRun], streams opened
    [ol], DATA consumed [u]) and an ES240 state. *)
Definition Inv (ol : list nat) (c : H2State.conn) (st : rst) (u : nat) (s : bstate Q D HS) : Prop :=
  CInv ol c st /\ bx s = bxs (length ol) (length ol) /\ bqc s = [qcof ol st u] /\ u <= W /\
  exists yf, bqs s = map yf (seq 0 (length ol)) /\ forall i, i < length ol -> StrR ol c st u i (yf i).

(** Deliveries: each delivered request is the complete message of an
    opened stream, and every complete, accepted message was delivered. *)
Definition DInv (ol : list nat) (st : rst) (ls : list (blbl Q)) : Prop :=
  (forall x q, In (x, q) (ESXJoint.dels ls) -> exists i m, i < length ol /\ x = ekey i /\
     mfold nf s0 (r_ev st (nth i ol 0)) = (RDone, m) /\ req_of p m = Some q) /\
  (forall i m q, i < length ol -> mfold nf s0 (r_ev st (nth i ol 0)) = (RDone, m) -> req_of p m = Some q ->
     In (ekey i, q) (ESXJoint.dels ls)).

Lemma ekey_inj i j : ekey i = ekey j -> i = j.
Proof. unfold ekey. intros E. injection E as E. lia. Qed.

Lemma keyeq_ekey a i : keyeq (ekey a) (ekey i) = Nat.eqb a i.
Proof.
  destruct (Nat.eqb_spec a i) as [->|N]; [apply keyeq_refl|]. apply keyeq_false. intros E. exact (N (ekey_inj _ _ E)).
Qed.

Lemma qfind_map (yf : nat -> qstr) l i : (forall j, In j l -> qkey (yf j) = ekey j) -> In i l ->
  qfind (map yf l) (ekey i) = Some (yf i).
Proof.
  induction l as [|a l IH]; intros K I; [destruct I|]. unfold qfind. cbn [map find].
  rewrite (K a (or_introl eq_refl)), keyeq_ekey. destruct (Nat.eqb_spec a i) as [->|N]; [reflexivity|].
  apply IH; [intros j J; apply K; right; exact J|destruct I as [E|I]; [congruence|exact I]].
Qed.

Lemma qset_map (yf : nat -> qstr) l i y' : (forall j, In j l -> qkey (yf j) = ekey j) ->
  qset (map yf l) (ekey i) y' = map (fun j => if Nat.eqb j i then y' else yf j) l.
Proof.
  induction l as [|a l IH]; intros K; [reflexivity|]. unfold qset in *. cbn [map].
  rewrite (K a (or_introl eq_refl)), keyeq_ekey. f_equal. apply IH. intros j J. apply K. right. exact J.
Qed.

Lemma find_strs n i : i < n -> find_str (strs n) (ekey i) = Some (mkStrm (ekey i) i SOpen).
Proof.
  intros L. unfold strs, find_str. assert (I : In i (seq 0 n)) by (apply in_seq; lia). revert I. generalize (seq 0 n) as l.
  induction l as [|a l IH]; intros I; [destruct I|]. cbn [map find skey]. rewrite keyeq_ekey.
  destruct (Nat.eqb_spec a i) as [->|N]; [reflexivity|]. apply IH. destruct I as [E|I]; [congruence|exact I].
Qed.

(** ** ES's receiver steps under the renaming *)
Definition qrs (ro : option (nat * bool * bytes)) : H2Frame.cont_state :=
  match ro with Some (s, _, _) => H2Frame.CExpect s | None => H2Frame.CNone end.

Definition renc (ol : list nat) (c : H2Frame.cont_state) : H2Frame.cont_state :=
  match c with H2Frame.CExpect s => H2Frame.CExpect (ren ol s) | H2Frame.CNone => H2Frame.CNone end.

Lemma qrs_rro ol ro : qrs (rro ol ro) = renc ol (qrs ro).
Proof. destruct ro as [((s, es), acc)|]; reflexivity. Qed.

Lemma fclen_rnf ol xf : fclen (rnf ol xf) = fclen xf.
Proof. destruct xf as [sid k]. reflexivity. Qed.

Lemma rstep_nc st f st' : carries f = false -> rstep hp st f = Some st' -> r_ro st = None /\ st' = st.
Proof. unfold rstep. intros C. rewrite C. destruct (r_ro st); [discriminate|]. intros H. injection H as <-. auto. Qed.

Lemma rstep_c st f st' : carries f = true -> rstep hp st f = Some st' ->
  exists xf o1 ro' e' ev blk, absf f = Some xf /\ cstep (qrs (r_ro st)) xf = Some o1 /\
    qrout (hq hp) (rqc st) xf = QOk ro' e' ev blk /\
    st' = RS ro' e' (match ev with Some v => eupd (r_ev st) (xsid xf) (r_ev st (xsid xf) ++ [v]) | None => r_ev st end).
Proof.
  unfold rstep. intros C. rewrite C. destruct (absf f) as [xf|]; [|discriminate].
  destruct (cstep (qrst (rqc st)) xf) as [o1|] eqn:Cs; [|discriminate].
  destruct (qrout (hq hp) (rqc st) xf) as [ro' e' ev blk|raw] eqn:Ro; [|discriminate].
  intros H. injection H as <-. exists xf, o1, ro', e', ev, blk. auto.
Qed.

Lemma cstep_ren ol ro xf o1 : (forall s es acc, ro = Some (s, es, acc) -> In s ol) -> In (xsid xf) ol ->
  cstep (qrs ro) xf = Some o1 -> cstep (qrs (rro ol ro)) (rnf ol xf) = Some (renc ol o1).
Proof.
  intros Ir Ix. rewrite qrs_rro. destruct xf as [sid k]. cbn [xsid] in Ix.
  destruct ro as [((s, es), acc)|]; cbn [qrs renc]; unfold cstep, rnf; cbn [xk xsid];
    destruct k as [fr eh e pd|fr eh|d e pd]; try destruct eh; intros H; try discriminate H; try (injection H as <-; reflexivity).
  all: rewrite (ren_eqb ol sid s Ix (Ir s es acc eq_refl)); destruct (Nat.eqb sid s); [injection H as <-; reflexivity|discriminate H].
Qed.

Lemma qrout_ren ol (qc1 qc2 : qconn HS) xf : qro qc2 = rro ol (qro qc1) -> qdst qc2 = qdst qc1 ->
  qrout (hq hp) qc2 (rnf ol xf) =
  match qrout (hq hp) qc1 xf with QOk ro' e' ev blk => QOk (rro ol ro') e' ev blk | QErr r => QErr r end.
Proof.
  intros Er Ed. unfold qrout, qnext. rewrite Er, Ed. destruct xf as [sid k]. unfold rnf. cbn [xk xsid].
  destruct k as [fr eh e pd|fr eh|d e pd]; [destruct eh| |reflexivity].
  - destruct (hq hp (qdst qc1) fr) as [(e', fs)|]; reflexivity.
  - reflexivity.
  - destruct (qro qc1) as [((s, es), acc)|]; cbn [rro]; [|reflexivity]. destruct eh; [|reflexivity].
    destruct (hq hp (qdst qc1) (acc ++ fr)) as [(e', fs)|]; reflexivity.
Qed.

Lemma qrout_cont (qc : qconn HS) xf o1 ro' e' ev blk : cstep (qrs (qro qc)) xf = Some o1 ->
  qrout (hq hp) qc xf = QOk ro' e' ev blk -> qrs ro' = o1.
Proof.
  unfold qrout, qnext, cstep. destruct xf as [sid k]. cbn [xk xsid].
  destruct (qro qc) as [((s, es), acc)|]; cbn [qrs];
    destruct k as [fr eh e pd|fr eh|d e pd]; try destruct eh; intros C; try discriminate C;
    try (destruct (Nat.eqb sid s); [|discriminate C]); injection C as <-;
    try (destruct (hq hp (qdst qc) _) as [(e1, fs)|]; [|discriminate]);
    intros H; injection H as <- _ _ _; reflexivity.
Qed.

Lemma sstat_bxs n i : i < n -> sstat (core (base (fl (bxs n n)))) (ekey i) = Some SOpen.
Proof. intros L. unfold sstat. cbn [bxs fl base core mstr]. rewrite find_strs by exact L. reflexivity. Qed.

(** One request frame: the client sends it, the server receives it. *)
Lemma sr_core ol (st st' : rst) u s yf xf o1 ro' e' ev blk p' i0 r m evs :
  bx s = bxs (length ol) (length ol) -> bqc s = [qcof ol st u] -> bqs s = map yf (seq 0 (length ol)) ->
  (forall j, j < length ol -> qkey (yf j) = ekey j) -> i0 < length ol -> ren ol (xsid xf) = 2 * i0 + 1 ->
  (forall s1 es acc, r_ro st = Some (s1, es, acc) -> In s1 ol) -> In (xsid xf) ol ->
  cstep (qrs (r_ro st)) xf = Some o1 -> qrout (hq hp) (rqc st) xf = QOk ro' e' ev blk ->
  r_ro st' = ro' -> r_e st' = e' ->
  sauto (qsp (yf i0)) (rnf ol xf) = Some p' ->
  fclen xf <= W - u -> W - u <= qcws (yf i0) -> qcws (yf i0) = qsws (yf i0) ->
  qmsg false (qs_snd (yf i0) p' (rnf ol xf)) ev = (r, m, evs) ->
  exists l1 l2, run s [BQSend 0 (rnf ol xf); BQRecv 0] =
    Some (mkB (bx s) [qcof ol st' (u + fclen xf)]
            (map (fun j => if Nat.eqb j i0 then qs_rcv (qs_snd (yf i0) p' (rnf ol xf)) (rnf ol xf) r m evs else yf j)
                 (seq 0 (length ol))), [l1; l2]) /\
    bqdel l1 = None /\ bqdel l2 = qdel p (ekey i0) false ev r m.
Proof.
  intros Bx Bc Bs K Li Rn Ir Ix Cs Ro E1 E2 Sa W1 W2 W3 Qm.
  destruct s as [bx0 bqc0 bqs0]. cbn [bx bqc bqs] in Bx, Bc, Bs. subst bx0 bqc0 bqs0.
  set (n := length ol) in *.
  assert (Kx : (0, 1, ren ol (xsid xf)) = ekey i0) by (unfold ekey; rewrite Rn; reflexivity).
  pose proof (cstep_ren ol (r_ro st) xf o1 Ir Ix Cs) as Cs'.
  cbn [ESBi.brun ESBi.bstep]. unfold qsend. cbn [bx bqc bqs nth_error].
  change (slot_at (fl (bxs n n)) 0) with (Some (mkSlot 1 true n)). cbv iota beta. cbn [sgen slive].
  cbn [xsid rnf]. rewrite Kx, (qfind_map yf (seq 0 n) i0 (fun j J => K j (proj2 (proj1 (in_seq _ _ _) J)))) by (apply in_seq; lia).
  change (qso (qcof ol st u)) with (qrs (rro ol (r_ro st))). rewrite Cs', Sa.
  assert (Sd : qsendable (base (fl (bxs n n))) (ekey i0) = true) by (unfold qsendable; rewrite sstat_bxs by exact Li; reflexivity).
  rewrite Sd. change (qcw (qcof ol st u)) with (W - u). change (qerr (qcof ol st u)) with false. rewrite fclen_rnf.
  replace (fclen xf <=? W - u) with true by (symmetry; apply Nat.leb_le; exact W1).
  replace (fclen xf <=? qcws (yf i0)) with true by (symmetry; apply Nat.leb_le; lia). cbn [andb negb set_nth].
  rewrite (qset_map yf (seq 0 n) i0 _ (fun j J => K j (proj2 (proj1 (in_seq _ _ _) J)))).
  unfold qrecv. cbn [bx bqc bqs nth_error]. change (slot_at (fl (bxs n n)) 0) with (Some (mkSlot 1 true n)). cbv iota beta.
  change (qwq (qc_snd (qcof ol st u) (rnf ol xf) (renc ol o1))) with [rnf ol xf]. cbv beta iota. cbn [sgen].
  change (xsid (rnf ol xf)) with (ren ol (xsid xf)). rewrite Kx.
  assert (K1 : forall j, In j (seq 0 n) -> qkey (if j =? i0 then qs_snd (yf i0) p' (rnf ol xf) else yf j) = ekey j).
  { intros j J. apply in_seq in J. destruct (Nat.eqb_spec j i0) as [->|_]; [|apply K; lia]. cbn. apply K. lia. }
  rewrite (qfind_map _ (seq 0 n) i0 K1) by (apply in_seq; lia). rewrite Nat.eqb_refl.
  change (qrst (qc_snd (qcof ol st u) (rnf ol xf) (renc ol o1))) with (qrs (rro ol (r_ro st))). rewrite Cs'.
  change (qerr (qc_snd (qcof ol st u) (rnf ol xf) (renc ol o1))) with false.
  change (qsw (qc_snd (qcof ol st u) (rnf ol xf) (renc ol o1))) with (W - u). change (qsws (qs_snd (yf i0) p' (rnf ol xf))) with (qsws (yf i0)).
  rewrite fclen_rnf. replace (fclen xf <=? W - u) with true by (symmetry; apply Nat.leb_le; exact W1).
  replace (fclen xf <=? qsws (yf i0)) with true by (symmetry; apply Nat.leb_le; lia). cbn [andb negb].
  rewrite (qrout_ren ol (rqc st) (qc_snd (qcof ol st u) (rnf ol xf) (renc ol o1)) xf eq_refl eq_refl), Ro.
  unfold qlate. rewrite sstat_bxs by exact Li. rewrite Qm.
  cbn [slive andb set_nth]. rewrite (qset_map _ _ _ _ K1).
  assert (Qc : qc_rcv (qc_snd (qcof ol st u) (rnf ol xf) (renc ol o1)) [] (rro ol ro') e' (rnf ol xf) = qcof ol st' (u + fclen xf)).
  { pose proof (qrout_cont (rqc st) xf o1 ro' e' ev blk Cs Ro) as Co. unfold qcof, qc_rcv, qc_snd.
    cbn [qwq qso qro qdst qcw qsw qup qsn qrn qgv qap qerr]. rewrite E1, E2, fclen_rnf.
    change (qrst (rqc (RS (rro ol ro') e' (r_ev st')))) with (qrs (rro ol ro')). rewrite qrs_rro, Co. f_equal; lia. }
  rewrite Qc.
  assert (Mp : map (fun j => if j =? i0 then qs_rcv (qs_snd (yf i0) p' (rnf ol xf)) (rnf ol xf) r m evs
                             else if j =? i0 then qs_snd (yf i0) p' (rnf ol xf) else yf j) (seq 0 n) =
               map (fun j => if j =? i0 then qs_rcv (qs_snd (yf i0) p' (rnf ol xf)) (rnf ol xf) r m evs else yf j) (seq 0 n))
    by (apply map_ext; intros j; destruct (j =? i0); reflexivity).
  rewrite Mp. do 2 eexists. split; [reflexivity|split; reflexivity].
Qed.

(** ** ES263, ES264: the sender automaton follows the concrete stream state *)
Lemma absf_kind f xf : absf f = Some xf ->
  match xk xf with
  | XHead _ _ es _ => H2Wire.f_type f = H2Wire.FT_HEADERS /\ H2State.ends_stream f = es
  | XCont _ _ => H2Wire.f_type f = H2Wire.FT_CONTINUATION
  | XData _ es _ => H2Wire.f_type f = H2Wire.FT_DATA /\ H2State.ends_stream f = es
  end.
Proof.
  unfold absf, H2State.ends_stream. destruct (Nat.eqb_spec (H2Wire.f_type f) H2Wire.FT_HEADERS) as [T|T].
  { destruct (H2Wire.strip_headers _ _ _); [|discriminate]. intros E. injection E as <-. cbn [xk]. rewrite T. auto. }
  destruct (Nat.eqb_spec (H2Wire.f_type f) H2Wire.FT_CONTINUATION) as [T2|T2].
  { intros E. injection E as <-. exact T2. }
  destruct (Nat.eqb_spec (H2Wire.f_type f) H2Wire.FT_DATA) as [T3|T3]; [|discriminate].
  destruct (H2Wire.strip_pad _ _ _); [|discriminate]. intros E. injection E as <-. cbn [xk]. rewrite T3. auto.
Qed.

Definition des (v : dev) : bool := match v with DBlk es _ => es | DDat es _ => es end.

Lemma mev_done st v : fst (mev nf st v) = RDone -> des v = true.
Proof.
  destruct st as [r m], v as [es fs|es d]; cbn; [unfold mblock, nf|unfold mdata]; destruct r; cbn;
    destruct es; cbn; try discriminate; reflexivity.
Qed.

Lemma ro_old ro xf o1 s1 es acc : cstep (qrs ro) xf = Some o1 -> ro = Some (s1, es, acc) -> s1 = xsid xf.
Proof.
  intros C ->. unfold cstep in C. cbn [qrs] in C. destruct (xk xf); try discriminate C.
  destruct (Nat.eqb_spec (xsid xf) s1); [auto|discriminate C].
Qed.

Lemma ro_new (qc : qconn HS) xf o1 ro' e' ev blk s2 es acc : cstep (qrs (qro qc)) xf = Some o1 ->
  qrout (hq hp) qc xf = QOk ro' e' ev blk -> ro' = Some (s2, es, acc) -> s2 = xsid xf.
Proof.
  intros C R ->. unfold qrout, qnext in R. destruct (xk xf) as [fr eh e pd|fr eh|d e pd] eqn:K.
  - destruct eh; [destruct (hq hp _ _) as [(?, ?)|]; discriminate R|injection R as <-; reflexivity].
  - destruct (qro qc) as [((s1, es1), acc1)|] eqn:Ro; [|discriminate R].
    pose proof (ro_old _ _ _ _ _ _ C eq_refl) as E. destruct eh; [destruct (hq hp _ _) as [(?, ?)|]; discriminate R|].
    injection R as <-. exact E.
  - discriminate R.
Qed.

Lemma spof_other c c' ro ro' s sid : s <> sid -> lk c' s = lk c s ->
  (forall s1 es acc, ro = Some (s1, es, acc) -> s1 = sid) -> (forall s2 es acc, ro' = Some (s2, es, acc) -> s2 = sid) ->
  spof c' ro' s = spof c ro s.
Proof.
  intros N L A B. unfold spof. rewrite L.
  destruct ro as [((s1, es1), acc1)|]; [rewrite (A _ _ _ eq_refl); destruct (Nat.eqb_spec sid s); [congruence|]|];
    (destruct ro' as [((s2, es2), acc2)|]; [rewrite (B _ _ _ eq_refl); destruct (Nat.eqb_spec sid s); [congruence|]|]); reflexivity.
Qed.

(** The heart of ES264: on every frame the concrete connection accepts,
    ES's sender automaton steps, to the state [spof] gives after the
    frame; a request field block or DATA that ends the stream leaves the
    stream half-closed (remote). *)
Lemma kind_post c c' st f xf o1 ro' e' ev blk :
  (forall s1 es acc, r_ro st = Some (s1, es, acc) -> lk c s1 = H2State.StHCRemote <-> es = true) ->
  absf f = Some xf -> cstep (qrs (r_ro st)) xf = Some o1 -> qrout (hq hp) (rqc st) xf = QOk ro' e' ev blk ->
  (H2Wire.f_type f = H2Wire.FT_CONTINUATION -> lk c' (xsid xf) = lk c (xsid xf)) ->
  (H2Wire.f_type f <> H2Wire.FT_CONTINUATION -> lk c (xsid xf) <> H2State.StHCRemote /\
     lk c' (xsid xf) = (if H2State.ends_stream f then H2State.StHCRemote else H2State.StOpen)) ->
  sauto (spof c (r_ro st) (xsid xf)) xf = Some (spof c' ro' (xsid xf)) /\
  (forall v, ev = Some v -> des v = true -> lk c' (xsid xf) = H2State.StHCRemote /\ ro' = None) /\
  (forall s2 es acc, ro' = Some (s2, es, acc) -> s2 = xsid xf /\ (lk c' s2 = H2State.StHCRemote <-> es = true)) /\
  (lk c (xsid xf) = H2State.StHCRemote -> oro st <> Some (xsid xf) -> False).
Proof.
  intros Hr Ab Cs Ro Hc Hn. pose proof (absf_kind f xf Ab) as Kd.
  unfold qrout, qnext in Ro. unfold cstep in Cs. cbn [rqc qro qdst] in Ro.
  destruct xf as [sid k]. cbn [xsid xk] in *.
  destruct k as [fr eh es pd|fr eh|d es pd].
  - destruct Kd as (T & Es). assert (N : H2Wire.f_type f <> H2Wire.FT_CONTINUATION) by (rewrite T; discriminate).
    destruct (Hn N) as (L1 & L2). rewrite Es in L2.
    destruct (r_ro st) as [((s1, es1), acc1)|] eqn:R0; cbn [qrs] in Cs; [discriminate Cs|].
    assert (Sp : spof c None sid = SP0) by (unfold spof; destruct (lk c sid); try reflexivity; contradiction).
    rewrite Sp. destruct eh.
    + destruct (hq hp (r_e st) fr) as [(e1, fs)|]; [|discriminate Ro]. injection Ro as <- <- <- <-.
      unfold spof. rewrite L2. split; [destruct es; reflexivity|]. split; [intros v Ev; injection Ev as <-; cbn; intros ->; auto|].
      split; [intros ? ? ? E; discriminate E|]. intros L. contradiction.
    + injection Ro as <- <- <- <-. unfold spof. rewrite Nat.eqb_refl. split; [reflexivity|].
      split; [intros v Ev; discriminate Ev|]. split; [|intros L; contradiction].
      intros s2 es2 acc E. injection E as <- <- <-. split; [reflexivity|]. rewrite L2. destruct es; split; congruence.
  - assert (T : H2Wire.f_type f = H2Wire.FT_CONTINUATION) by exact Kd. specialize (Hc T).
    destruct (r_ro st) as [((s1, es1), acc1)|] eqn:R0; cbn [qrs] in Cs; [|discriminate Cs].
    destruct (Nat.eqb_spec sid s1) as [<-|]; [|discriminate Cs].
    pose proof (Hr sid es1 acc1 eq_refl) as Hi.
    assert (Sp : spof c (Some (sid, es1, acc1)) sid = SPBlk es1) by (unfold spof; rewrite Nat.eqb_refl; reflexivity).
    rewrite Sp. destruct eh.
    + destruct (hq hp (r_e st) (acc1 ++ fr)) as [(e1, fs)|]; [|discriminate Ro]. injection Ro as <- <- <- <-.
      unfold spof. rewrite Hc. split.
      * destruct es1; cbn; [rewrite (proj2 Hi eq_refl); reflexivity|].
        destruct (lk c sid) eqn:Lc; try reflexivity. exfalso. pose proof (proj1 Hi eq_refl). discriminate.
      * split; [intros v Ev; injection Ev as <-; cbn; intros ->; split; [exact (proj2 Hi eq_refl)|reflexivity]|].
        split; [intros ? ? ? E; discriminate E|]. intros _ O. apply O. unfold oro. rewrite R0. reflexivity.
    + injection Ro as <- <- <- <-. unfold spof. rewrite Nat.eqb_refl. split; [reflexivity|].
      split; [intros v Ev; discriminate Ev|]. split.
      * intros s2 es2 acc E. injection E as <- <- <-. split; [reflexivity|]. rewrite Hc. exact Hi.
      * intros _ O. apply O. unfold oro. rewrite R0. reflexivity.
  - destruct Kd as (T & Es). assert (N : H2Wire.f_type f <> H2Wire.FT_CONTINUATION) by (rewrite T; discriminate).
    destruct (Hn N) as (L1 & L2). rewrite Es in L2.
    destruct (r_ro st) as [((s1, es1), acc1)|] eqn:R0; cbn [qrs] in Cs; [discriminate Cs|].
    assert (Sp : spof c None sid = SP0) by (unfold spof; destruct (lk c sid); try reflexivity; contradiction).
    rewrite Sp. injection Ro as <- <- <- <-. unfold spof. rewrite L2. split; [destruct es; reflexivity|].
    split; [intros v Ev; injection Ev as <-; cbn; intros ->; auto|]. split; [intros ? ? ? E; discriminate E|]. intros L. contradiction.
Qed.

Definition evof (st : rst) (xf : xframe) (ev : option dev) : nat -> list dev :=
  match ev with Some v => eupd (r_ev st) (xsid xf) (r_ev st (xsid xf) ++ [v]) | None => r_ev st end.

Lemma evof_other st xf ev s : s <> xsid xf -> evof st xf ev s = r_ev st s.
Proof. intros N. unfold evof, eupd. destruct ev; [|reflexivity]. destruct (Nat.eqb_spec s (xsid xf)); [contradiction|reflexivity]. Qed.

Lemma nth_ne ol i s : NoDup ol -> In s ol -> i < length ol -> i <> idx ol s -> nth i ol 0 <> s.
Proof. intros Nd I L N E. apply N. rewrite <- E. symmetry. apply nth_idx; assumption. Qed.

(** One request frame on an opened stream (the stream may have been
    opened by this frame's [MStart] just before). *)
Lemma frame_core ol c c' st u s yf f xf o1 ro' e' ev blk :
  NoDup ol -> In (xsid xf) ol ->
  (forall s1 es acc, r_ro st = Some (s1, es, acc) -> In s1 ol /\ (lk c s1 = H2State.StHCRemote <-> es = true)) ->
  bx s = bxs (length ol) (length ol) -> bqc s = [qcof ol st u] -> bqs s = map yf (seq 0 (length ol)) ->
  (forall i, i < length ol -> StrR ol c st u i (yf i)) -> u + fclen xf <= W ->
  absf f = Some xf -> cstep (qrs (r_ro st)) xf = Some o1 -> qrout (hq hp) (rqc st) xf = QOk ro' e' ev blk ->
  (forall s0, s0 <> xsid xf -> lk c' s0 = lk c s0) ->
  (H2Wire.f_type f = H2Wire.FT_CONTINUATION -> lk c' (xsid xf) = lk c (xsid xf)) ->
  (H2Wire.f_type f <> H2Wire.FT_CONTINUATION -> lk c (xsid xf) <> H2State.StHCRemote /\
     lk c' (xsid xf) = (if H2State.ends_stream f then H2State.StHCRemote else H2State.StOpen)) ->
  (forall m, mfold nf s0 (r_ev st (xsid xf)) = (RDone, m) -> lk c (xsid xf) = H2State.StHCRemote /\ oro st <> Some (xsid xf)) ->
  let st' := RS ro' e' (evof st xf ev) in
  exists s' l1 l2, run s [BQSend 0 (rnf ol xf); BQRecv 0] = Some (s', [l1; l2]) /\
    bx s' = bx s /\ bqc s' = [qcof ol st' (u + fclen xf)] /\
    (exists yf', bqs s' = map yf' (seq 0 (length ol)) /\ forall i, i < length ol -> StrR ol c' st' (u + fclen xf) i (yf' i)) /\
    bqdel l1 = None /\
    (forall x m q, bqdel l2 = Some (x, m, q) -> x = ekey (idx ol (xsid xf)) /\ mfold nf s0 (r_ev st' (xsid xf)) = (RDone, m) /\ req_of p m = Some q) /\
    (forall m, mfold nf s0 (r_ev st (xsid xf)) <> (RDone, m)) /\
    (forall m q, mfold nf s0 (r_ev st' (xsid xf)) = (RDone, m) -> req_of p m = Some q -> bqdel l2 = Some (ekey (idx ol (xsid xf)), m, q)) /\
    (forall s2 es acc, ro' = Some (s2, es, acc) -> s2 = xsid xf /\ (lk c' s2 = H2State.StHCRemote <-> es = true)) /\
    (forall m, mfold nf s0 (r_ev st' (xsid xf)) = (RDone, m) -> lk c' (xsid xf) = H2State.StHCRemote /\ ro' = None).
Proof.
  intros Nd Ix Hr Bx Bc Bs Sr Wu Ab Cs Ro Lo Hc Hn Hd st'.
  set (sid := xsid xf) in *. set (i0 := idx ol sid).
  assert (Li : i0 < length ol) by (apply idx_lt; exact Ix).
  assert (Ni : nth i0 ol 0 = sid) by (apply idx_nth; exact Ix).
  destruct (Sr i0 Li) as (Kk & Ks & Ke & Kph & Kp & Kw1 & Kw2). cbv zeta in Ke, Kph, Kp. rewrite Ni in Ke, Kph, Kp.
  destruct (kind_post c c' st f xf o1 ro' e' ev blk (fun s1 es acc E => proj2 (Hr s1 es acc E)) Ab Cs Ro Hc Hn)
    as (Sa & Hdn & Hro' & Hnd).
  fold sid in Sa, Hdn, Hro', Hnd. rewrite <- Kp in Sa.
  assert (Old : forall m, mfold nf s0 (r_ev st sid) <> (RDone, m)).
  { intros m E. destruct (Hd m E) as (L & O). exact (Hnd L O). }
  destruct (qmsg false (qs_snd (yf i0) (spof c' ro' sid) (rnf ol xf)) ev) as [[r m] evs] eqn:Qm.
  assert (Ev : r_ev st' sid = evs /\ mfold nf s0 (r_ev st' sid) = (r, m)).
  { unfold qmsg in Qm. cbn [qs_snd qph qacc qevs] in Qm. unfold st', evof. cbn [r_ev]. fold sid. destruct ev as [v|].
    - destruct (mev nf (qph (yf i0), qacc (yf i0)) v) as [r1 m1] eqn:Mv. injection Qm as <- <- <-.
      unfold eupd. rewrite Nat.eqb_refl. split; [rewrite Ke; reflexivity|]. rewrite mfold_app, <- Kph. cbn. exact Mv.
    - injection Qm as <- <- <-. split; [symmetry; exact Ke|]. symmetry. exact Kph. }
  destruct Ev as (Ev1 & Ev2).
  assert (K : forall j, j < length ol -> qkey (yf j) = ekey j) by (intros j J; exact (proj1 (Sr j J))).
  assert (Ir : forall s1 es acc, r_ro st = Some (s1, es, acc) -> In s1 ol) by (intros s1 es acc E; exact (proj1 (Hr s1 es acc E))).
  assert (Rn : ren ol sid = 2 * i0 + 1) by reflexivity.
  destruct (sr_core ol st st' u s yf xf o1 ro' e' ev blk (spof c' ro' sid) i0 r m evs Bx Bc Bs K Li Rn Ir Ix Cs Ro
              eq_refl eq_refl Sa ltac:(lia) Kw2 Kw1 Qm) as (l1 & l2 & Rr & D1 & D2).
  eexists. exists l1, l2. split; [exact Rr|]. cbn [bx bqc bqs]. split; [reflexivity|]. split; [reflexivity|].
  split.
  { eexists. split; [reflexivity|]. intros i Lt. destruct (Nat.eqb_spec i i0) as [->|Ne].
    - unfold StrR. cbv zeta. rewrite Ni, Nat.eqb_refl. cbn [qkey qsub qevs qph qacc qsp qcws qsws qs_rcv qs_snd].
      try rewrite fclen_rnf. split; [exact Kk|]. split; [exact Ks|]. split; [symmetry; exact Ev1|]. split; [symmetry; exact Ev2|].
      split; [reflexivity|]. split; [lia|lia].
    - destruct (Sr i Lt) as (Ik & Is & Ie & Iph & Ip & Iw1 & Iw2). cbv zeta in Ie, Iph, Ip.
      assert (Nn : nth i ol 0 <> sid) by (apply (nth_ne ol i sid); auto).
      assert (Re : r_ev st' (nth i ol 0) = r_ev st (nth i ol 0)) by (apply evof_other; exact Nn).
      unfold StrR. cbv zeta. rewrite Re. replace (i =? i0) with false by (symmetry; apply Nat.eqb_neq; exact Ne). split; [exact Ik|]. split; [exact Is|]. split; [exact Ie|]. split; [exact Iph|].
      split; [|split; [exact Iw1|lia]]. rewrite Ip. symmetry. apply (spof_other c c' (r_ro st) ro' (nth i ol 0) sid); [exact Nn|apply Lo; exact Nn| |].
      + intros s1 es acc E. exact (ro_old _ _ _ _ _ _ Cs E).
      + intros s2 es acc E. exact (ro_new (rqc st) xf o1 ro' e' ev blk s2 es acc Cs Ro E). }
  split; [exact D1|]. rewrite D2.
  split; [intros x m0 q Dq; apply qdel_iff in Dq as (-> & <- & _ & _ & -> & Rq); auto|].
  split; [exact Old|].
  assert (Hev : forall m0, mfold nf s0 (r_ev st' sid) = (RDone, m0) -> exists v, ev = Some v /\ des v = true).
  { intros m0 E. destruct ev as [v|].
    - exists v. split; [reflexivity|]. unfold st', evof in E. cbn [r_ev] in E. fold sid in E. unfold eupd in E. rewrite Nat.eqb_refl, mfold_app in E.
      apply (mev_done (mfold nf s0 (r_ev st sid))). unfold mfold at 1 in E. cbn [fold_left] in E. rewrite E. reflexivity.
    - exfalso. unfold st', evof in E. cbn [r_ev] in E. fold sid in E. exact (Old m0 E). }
  split.
  { intros m0 q E Rq. destruct (Hev m0 E) as (v & -> & _). rewrite Ev2 in E. injection E as -> ->.
    apply qdel_iff. repeat split; auto. }
  split; [exact Hro'|].
  intros m0 E. destruct (Hev m0 E) as (v & Ev' & Dv). exact (Hdn v Ev' Dv).
Qed.

Lemma run_app (s : bstate Q D HS) (a b : list (bev Q)) : run s (a ++ b) =
  match run s a with
  | Some (s1, l1) => match run s1 b with Some (s2, l2) => Some (s2, l1 ++ l2) | None => None end
  | None => None
  end.
Proof.
  revert s. induction a as [|e a IH]; intros s; cbn -[ESBi.bstep].
  - destruct (run s b) as [(s2, l2)|]; reflexivity.
  - destruct (step s e) as [(s1, l)|]; [|reflexivity]. rewrite IH.
    destruct (run s1 a) as [(s2, l2)|]; [|reflexivity]. destruct (run s2 b) as [(s3, l3)|]; reflexivity.
Qed.

Lemma dels_none (lp : list (blbl Q)) : (forall l, In l lp -> bqdel l = None) -> ESXJoint.dels lp = [].
Proof.
  induction lp as [|l lp IH]; intros H; [reflexivity|]. rewrite ESXJoint.dels_cons, (H l (or_introl eq_refl)), IH; [reflexivity|].
  intros l' I. apply H. right. exact I.
Qed.

(** INV154, INV156: the stream lifecycle and the delivery log after one
    request frame. *)
Lemma post_inv ol ol' c c' st ro' e' xf ev ls0 lp l1 l2 :
  let sid := xsid xf in let st' := RS ro' e' (evof st xf ev) in
  CInv ol c st -> DInv ol st ls0 ->
  NoDup ol' -> (forall s, In s ol' <-> In s ol \/ s = sid) -> (forall i, i < length ol -> nth i ol' 0 = nth i ol 0) ->
  (forall i, length ol <= i < length ol' -> nth i ol' 0 = sid) -> length ol <= length ol' ->
  H2State.c_open c' = length ol' ->
  (forall s0, s0 <> sid -> lk c' s0 = lk c s0) -> (lk c' sid = H2State.StOpen \/ lk c' sid = H2State.StHCRemote) ->
  (forall x m q, bqdel l2 = Some (x, m, q) -> x = ekey (idx ol' sid) /\ mfold nf s0 (r_ev st' sid) = (RDone, m) /\ req_of p m = Some q) ->
  (forall m, mfold nf s0 (r_ev st sid) <> (RDone, m)) ->
  (forall m q, mfold nf s0 (r_ev st' sid) = (RDone, m) -> req_of p m = Some q -> bqdel l2 = Some (ekey (idx ol' sid), m, q)) ->
  (forall s2 es acc, ro' = Some (s2, es, acc) -> s2 = sid /\ (lk c' s2 = H2State.StHCRemote <-> es = true)) ->
  (forall m, mfold nf s0 (r_ev st' sid) = (RDone, m) -> lk c' sid = H2State.StHCRemote /\ ro' = None) ->
  (forall l, In l lp -> bqdel l = None) -> bqdel l1 = None ->
  CInv ol' c' st' /\ DInv ol' st' (ls0 ++ lp ++ [l1; l2]).
Proof.
  intros sid st' (Nd & Hin & Hlv & Hco & Hev & Hro & Hdn) (Da & Db) Nd' Io Pre Suf Le Co Lo Ls F1 F2 F3 F4 F5 Lp L1.
  assert (Is : In sid ol') by (apply Io; right; reflexivity).
  assert (Ev : forall s, s <> sid -> r_ev st' s = r_ev st s) by (intros s N; apply evof_other; exact N).
  assert (Ls' : lk c' sid <> H2State.StIdle) by (destruct Ls as [L|L]; rewrite L; discriminate).
  split.
  - split; [exact Nd'|]. split.
    { intros s. destruct (Nat.eq_dec s sid) as [->|N]; [split; [intros _; exact Ls'|intros _; exact Is]|].
      rewrite Io, (Lo s N), <- Hin. split; [intros [I|E]; [exact I|contradiction]|intros I; left; exact I]. }
    split.
    { intros s I. destruct (Nat.eq_dec s sid) as [->|N]; [exact Ls|]. rewrite (Lo s N). apply Hlv.
      apply Io in I as [I|E]; [exact I|contradiction]. }
    split; [exact Co|]. split.
    { intros s N. assert (Ns : s <> sid) by (intros E; apply N; rewrite E; exact Is). rewrite (Ev s Ns). apply Hev.
      intros I. apply N. apply Io. left. exact I. }
    split.
    { intros s2 es acc E. destruct (F4 s2 es acc E) as (-> & Hi). split; [exact Is|exact Hi]. }
    intros s m I M. destruct (Nat.eq_dec s sid) as [->|N].
    + destruct (F5 m M) as (L & R). split; [exact L|]. unfold oro, st'. cbn [r_ro]. rewrite R. discriminate.
    + rewrite (Ev s N) in M. assert (I0 : In s ol) by (apply Io in I as [I|E]; [exact I|contradiction]).
      destruct (Hdn s m I0 M) as (L & _). split; [rewrite (Lo s N); exact L|].
      unfold oro, st'. cbn [r_ro]. destruct ro' as [((s2, es), acc)|]; [|discriminate].
      destruct (F4 s2 es acc eq_refl) as (-> & _). intros E. injection E as E. exact (N (eq_sym E)).
  - assert (Dl : ESXJoint.dels (ls0 ++ lp ++ [l1; l2]) = ESXJoint.dels ls0 ++
                 match bqdel l2 with Some (x, _, q) => [(x, q)] | None => [] end).
    { rewrite !ESXJoint.dels_app, (dels_none lp Lp), !ESXJoint.dels_cons, L1. cbn [app]. destruct (bqdel l2) as [((?, ?), ?)|]; reflexivity. }
    unfold DInv. rewrite Dl. split.
    + intros x q I. apply in_app_or in I as [I|I].
      * destruct (Da x q I) as (i & m & Li & -> & M & R). exists i, m.
        assert (Ni : nth i ol 0 <> sid) by (intros E; rewrite E in M; exact (F2 m M)).
        rewrite (Pre i Li), (Ev _ Ni). split; [lia|]. auto.
      * destruct (bqdel l2) as [((x0, m0), q0)|] eqn:B; [|destruct I].
        destruct I as [E|[]]. injection E as <- <-. destruct (F1 x0 m0 q0 eq_refl) as (-> & M & R).
        exists (idx ol' sid), m0. split; [apply idx_lt; exact Is|]. split; [reflexivity|].
        rewrite (idx_nth ol' sid Is). auto.
    + intros i m q Li M R. destruct (Nat.eq_dec (nth i ol' 0) sid) as [E|N].
      * rewrite E in M. pose proof (F3 m q M R) as B. apply in_or_app. right. rewrite B.
        rewrite <- E, (nth_idx ol' i Nd' Li). left. reflexivity.
      * assert (Lo' : i < length ol) by (destruct (Nat.lt_ge_cases i (length ol)) as [G|G]; [exact G|exfalso; apply N; apply Suf; lia]).
        rewrite (Pre i Lo') in M, N. rewrite (Ev _ N) in M. apply in_or_app. left. exact (Db i m q Lo' M R).
Qed.


Lemma absf_nc f : carries f = false -> absf f = None.
Proof.
  unfold carries, absf. intros H. apply orb_false_iff in H as (H & Td). apply orb_false_iff in H as (Th & Tc).
  rewrite Th, Tc, Td. reflexivity.
Qed.

Lemma spof_eqc c c' ro s : (forall s0, lk c' s0 = lk c s0) -> spof c' ro s = spof c ro s.
Proof. intros L. unfold spof. rewrite L. reflexivity. Qed.

Lemma rro_app ol a ro : (forall s1 es acc, ro = Some (s1, es, acc) -> In s1 ol) -> rro (ol ++ [a]) ro = rro ol ro.
Proof. intros H. destruct ro as [((s1, es), acc)|]; [|reflexivity]. unfold rro. rewrite ren_app by exact (H _ _ _ eq_refl). reflexivity. Qed.

Lemma qcof_app ol a st u : (forall s1 es acc, r_ro st = Some (s1, es, acc) -> In s1 ol) -> qcof (ol ++ [a]) st u = qcof ol st u.
Proof. intros H. unfold qcof. rewrite rro_app by exact H. reflexivity. Qed.

Lemma strr_app ol a c st u i y : i < length ol -> StrR ol c st u i y -> StrR (ol ++ [a]) c st u i y.
Proof. intros L. unfold StrR. rewrite app_nth1 by exact L. auto. Qed.

Variables (pr : H2State.sprofile) (rl : H2State.role) (limit : nat).

(** ES265, INV155 and the step of ES266: one concrete frame. *)
Theorem sim_step ol c st u s ls0 f c' st' : Inv ol c st u s -> DInv ol st ls0 ->
  H2State.conn_recv pr rl limit c f = H2State.CStepOk c' -> Nat.eqb (H2Wire.f_type f) H2Frame.FT_RST_STREAM = false ->
  rstep hp st f = Some st' -> u + rlen f <= W -> limit <= lim ->
  exists s' ls, run s (tr1 cf qf ol f) = Some (s', ls) /\ Inv (ol_next ol f) c' st' (u + rlen f) s' /\
    DInv (ol_next ol f) st' (ls0 ++ ls).
Proof.
  intros (Ci & Bx & Bc & Wl & yf & Bs & Sr) Di Cr Nr Rs Wu Ll.
  pose proof Ci as (Nd & Hin & Hlv & Hco & Hev & Hro & Hdn).
  destruct (carries f) eqn:Ca.
  2: { destruct (rstep_nc st f st' Ca Rs) as (R0 & ->). destruct (cr_other pr rl limit c f c' Ca Nr Cr) as (Co & Lc).
       unfold tr1, ol_next, bnew, rlen. rewrite Ca, absf_nc by exact Ca. cbn [andb app]. rewrite Nat.add_0_r.
       exists s, []. split; [reflexivity|]. rewrite app_nil_r. split; [|exact Di].
       split; [|split; [exact Bx|split; [exact Bc|split; [exact Wl|]]]].
       - split; [exact Nd|]. split; [intros s0; rewrite Lc; apply Hin|]. split; [intros s0 I; rewrite Lc; apply Hlv, I|].
         split; [rewrite Co; exact Hco|]. split; [exact Hev|]. split; [intros s1 es acc E; rewrite Lc; exact (Hro _ _ _ E)|].
         intros s0 m I M. rewrite Lc. exact (Hdn s0 m I M).
       - exists yf. split; [exact Bs|]. intros i L. destruct (Sr i L) as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
         repeat split; try assumption. rewrite A5. symmetry. apply spof_eqc. exact Lc. }
  destruct (rstep_c st f st' Ca Rs) as (xf & o1 & ro' & e' & ev & blk & Ab & Cs & Ro & Est).
  change (match ev with Some v => eupd (r_ev st) (xsid xf) (r_ev st (xsid xf) ++ [v]) | None => r_ev st end) with (evof st xf ev) in Est.
  subst st'. pose proof (absf_sid f xf Ab) as Sx.
  assert (Rl : rlen f = fclen xf) by (unfold rlen; rewrite Ab; reflexivity). rewrite Rl in Wu |- *.
  assert (Hro1 : forall s1 es acc, r_ro st = Some (s1, es, acc) -> In s1 ol) by (intros s1 es acc E; exact (proj1 (Hro _ _ _ E))).
  unfold tr1, ol_next, bnew. rewrite Ca, Ab. cbn [andb].
  destruct (mem ol (H2Wire.f_sid f)) eqn:Mm; cbn [negb app].
  - (** a frame on an opened stream *)
    apply mem_in in Mm.
    destruct (cr_live pr rl limit c f c' Ca (Hlv _ Mm) Cr) as (Co & Lo & Lc & Ln). rewrite <- Sx in Mm, Lo, Lc, Ln.
    assert (Ln' : H2Wire.f_type f <> H2Wire.FT_CONTINUATION -> lk c (xsid xf) <> H2State.StHCRemote /\
                  lk c' (xsid xf) = (if H2State.ends_stream f then H2State.StHCRemote else H2State.StOpen))
      by (intros N; destruct (Ln N) as (L1 & L2); rewrite L1; split; [discriminate|exact L2]).
    destruct (frame_core ol c c' st u s yf f xf o1 ro' e' ev blk Nd Mm Hro Bx Bc Bs Sr Wu Ab Cs Ro Lo Lc Ln'
                (fun m M => Hdn _ m Mm M))
      as (s' & l1 & l2 & Rr & Bx' & Bc' & (yf' & Bs' & Sr') & D1 & F1 & F2 & F3 & F4 & F5).
    exists s', [l1; l2]. split; [exact Rr|].
    assert (Ls : lk c' (xsid xf) = H2State.StOpen \/ lk c' (xsid xf) = H2State.StHCRemote).
    { destruct (Nat.eq_dec (H2Wire.f_type f) H2Wire.FT_CONTINUATION) as [T|T]; [rewrite (Lc T); exact (Hlv _ Mm)|].
      rewrite (proj2 (Ln' T)). destruct (H2State.ends_stream f); auto. }
    assert (Io : forall s0, In s0 ol <-> In s0 ol \/ s0 = xsid xf)
      by (intros s0; split; [intros I; left; exact I|intros [I|E]; [exact I|rewrite E; exact Mm]]).
    destruct (post_inv ol ol c c' st ro' e' xf ev ls0 [] l1 l2 Ci Di Nd Io
                (fun i _ => eq_refl) (fun i L => ltac:(lia)) (le_n _) ltac:(rewrite Co; exact Hco) Lo Ls F1 F2 F3 F4 F5
                (fun l I => match I with end) D1) as (Ci' & Di').
    split; [|exact Di']. split; [exact Ci'|]. rewrite Bx'. split; [exact Bx|]. split; [exact Bc'|]. split; [lia|].
    exists yf'. auto.
  - (** a frame that opens a new stream *)
    assert (Nm : ~ In (H2Wire.f_sid f) ol) by (intros I; apply mem_in in I; congruence).
    assert (Li : lk c (H2Wire.f_sid f) = H2State.StIdle).
    { destruct (lk c (H2Wire.f_sid f)) eqn:L; try reflexivity; exfalso; apply Nm, Hin; rewrite L; discriminate. }
    destruct (cr_idle pr rl limit c f c' Ca Li Cr) as (T & Lt & Lc' & Lo & Co).
    set (n := length ol) in *. assert (Nl : n < lim) by lia.
    destruct s as [bx0 bqc0 bqs0]. cbn [bx bqc bqs] in Bx, Bc, Bs. subst bx0 bqc0 bqs0.
    destruct (step_submit n [qcof ol st u] (map yf (seq 0 n))) as (la & Sa & Da).
    destruct (step_start n [qcof ol st u] (map yf (seq 0 n)) Nl) as (lb & Sb & Db).
    set (ol' := ol ++ [H2Wire.f_sid f]).
    assert (Lol : length ol' = S n) by (unfold ol'; rewrite length_app; cbn; lia).
    set (yf1 := fun j => if Nat.eqb j n then qs0 W (ekey n) n else yf j).
    assert (Bs1 : map yf (seq 0 n) ++ [qs0 W (ekey n) n] = map yf1 (seq 0 (length ol'))).
    { rewrite Lol, seq_snoc, map_app. cbn [map]. unfold yf1 at 2. rewrite Nat.eqb_refl. f_equal.
      apply map_ext_in. intros j J. apply in_seq in J. unfold yf1. replace (Nat.eqb j n) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity. }
    assert (Ix : In (xsid xf) ol') by (rewrite Sx; apply in_or_app; right; left; reflexivity).
    assert (Nd' : NoDup ol') by (apply NoDup_app; [exact Nd|repeat constructor; intros []|intros a I J; destruct J as [J|[]]; subst; exact (Nm I)]).
    assert (Hro' : forall s1 es acc, r_ro st = Some (s1, es, acc) -> In s1 ol' /\ (lk c s1 = H2State.StHCRemote <-> es = true))
      by (intros s1 es acc E; destruct (Hro _ _ _ E) as (I & H); split; [apply in_or_app; left; exact I|exact H]).
    assert (Sr1 : forall i, i < length ol' -> StrR ol' c st u i (yf1 i)).
    { intros i L. rewrite Lol in L. destruct (Nat.eq_dec i n) as [->|N].
      - unfold yf1. rewrite Nat.eqb_refl. unfold StrR. cbv zeta. unfold ol'. rewrite app_nth2 by lia. rewrite Nat.sub_diag. cbn [nth].
        rewrite (Hev _ Nm). cbn [qs0 qkey qsub qevs qph qacc qsp qcws qsws]. split; [reflexivity|]. split; [reflexivity|].
        split; [reflexivity|]. split; [reflexivity|]. split; [|split; [reflexivity|lia]].
        unfold spof. rewrite Li. destruct (r_ro st) as [((s1, es), acc)|] eqn:R0; [|reflexivity].
        destruct (Nat.eqb_spec s1 (H2Wire.f_sid f)) as [E|_]; [|reflexivity]. exfalso. apply Nm. rewrite <- E. exact (Hro1 _ _ _ eq_refl).
      - unfold yf1. replace (Nat.eqb i n) with false by (symmetry; apply Nat.eqb_neq; exact N). apply strr_app; [lia|]. apply Sr. lia. }
    assert (Wu' : u + fclen xf <= W) by exact Wu.
    assert (Lo' : forall s0, s0 <> xsid xf -> lk c' s0 = lk c s0) by (rewrite Sx; exact Lo).
    assert (Lc1 : H2Wire.f_type f = H2Wire.FT_CONTINUATION -> lk c' (xsid xf) = lk c (xsid xf)) by (rewrite T; discriminate).
    assert (Ln1 : H2Wire.f_type f <> H2Wire.FT_CONTINUATION -> lk c (xsid xf) <> H2State.StHCRemote /\
                  lk c' (xsid xf) = (if H2State.ends_stream f then H2State.StHCRemote else H2State.StOpen))
      by (intros _; rewrite Sx, Li, Lc'; split; [discriminate|reflexivity]).
    assert (Hd1 : forall m, mfold nf s0 (r_ev st (xsid xf)) = (RDone, m) -> lk c (xsid xf) = H2State.StHCRemote /\ oro st <> Some (xsid xf))
      by (intros m M; rewrite Sx, (Hev _ Nm) in M; discriminate M).
    set (s2 := mkB (bxs (S n) (S n)) [qcof ol st u] (map yf (seq 0 n) ++ [qs0 W (ekey n) n]) : bstate Q D HS).
    destruct (frame_core ol' c c' st u s2 yf1 f xf o1 ro' e' ev blk Nd' Ix Hro' ltac:(unfold s2; cbn [bx]; rewrite Lol; reflexivity)
                ltac:(unfold s2; cbn [bqc]; unfold ol'; rewrite qcof_app by exact Hro1; reflexivity)
                ltac:(unfold s2; cbn [bqs]; exact Bs1) Sr1 Wu' Ab Cs Ro Lo' Lc1 Ln1 Hd1)
      as (s' & l1 & l2 & Rr & Bx' & Bc' & (yf' & Bs' & Sr') & D1 & F1 & F2 & F3 & F4 & F5).
    exists s', ([la; lb] ++ [l1; l2]).
    split.
    { change (xl0 (MSubmit (cf n) (qf n)) :: xl0 (MStart n 0) :: [BQSend 0 (rnf ol' xf); BQRecv 0])
        with ([xl0 (MSubmit (cf n) (qf n)); xl0 (MStart n 0)] ++ [BQSend 0 (rnf ol' xf); BQRecv 0]).
      assert (R2 : run (mkB (bxs n n) [qcof ol st u] (map yf (seq 0 n))) [xl0 (MSubmit (cf n) (qf n)); xl0 (MStart n 0)] = Some (s2, [la; lb]))
        by (cbn [ESBi.brun]; rewrite Sa; cbn [ESBi.brun]; rewrite Sb; reflexivity).
      rewrite run_app, R2, Rr. reflexivity. }
    assert (Ls : lk c' (xsid xf) = H2State.StOpen \/ lk c' (xsid xf) = H2State.StHCRemote)
      by (rewrite Sx, Lc'; destruct (H2State.ends_stream f); auto).
    assert (Io : forall s0, In s0 ol' <-> In s0 ol \/ s0 = xsid xf).
    { intros s0. unfold ol'. rewrite in_app_iff, Sx. cbn. split; [intros [I|[E|[]]]; auto|intros [I|E]; auto]. }
    destruct (post_inv ol ol' c c' st ro' e' xf ev ls0 [la; lb] l1 l2 Ci Di Nd' Io
                (fun i L => app_nth1 _ _ _ L)
                (fun i L => ltac:(unfold ol'; rewrite app_nth2 by lia; replace (i - length ol) with 0 by (rewrite Lol in L; lia); rewrite Sx; reflexivity))
                ltac:(rewrite Lol; lia) ltac:(rewrite Co, Lol, Hco; reflexivity) Lo' Ls F1 F2 F3 F4 F5
                (fun l I => match I with or_introl E => eq_ind _ (fun z => bqdel z = None) Da _ E
                                        | or_intror (or_introl E) => eq_ind _ (fun z => bqdel z = None) Db _ E
                                        | or_intror (or_intror F) => match F with end end) D1) as (Ci' & Di').
    split; [|exact Di']. split; [exact Ci'|]. rewrite Bx'. unfold s2. cbn [bx]. rewrite Lol. split; [reflexivity|].
    split; [exact Bc'|]. split; [lia|]. exists yf'. rewrite Lol in Bs', Sr'. auto.
Qed.


Fixpoint cok (c : H2State.conn) (fs : list H2Wire.frame) : option H2State.conn :=
  match fs with
  | [] => Some c
  | f :: fs' => match H2State.conn_recv pr rl limit c f with H2State.CStepOk c' => cok c' fs' | _ => None end
  end.

Lemma cok_app c l f : cok c (l ++ [f]) =
  match cok c l with Some c1 => match H2State.conn_recv pr rl limit c1 f with H2State.CStepOk c2 => Some c2 | _ => None end | None => None end.
Proof.
  revert c. induction l as [|g l IH]; intros c; cbn.
  - destruct (H2State.conn_recv pr rl limit c f); reflexivity.
  - destruct (H2State.conn_recv pr rl limit c g); [apply IH|reflexivity|reflexivity].
Qed.

(** INV159: every finite concrete run in the scope keeps the simulation. *)
Theorem sim_run fs : forall ol c st u s ls0 c1 st1, Inv ol c st u s -> DInv ol st ls0 ->
  cok c fs = Some c1 -> no_rst fs = true -> rrun hp st fs = Some st1 -> u + rsum fs <= W -> limit <= lim ->
  exists s' ls, run s (trs cf qf ol fs) = Some (s', ls) /\ Inv (olf ol fs) c1 st1 (u + rsum fs) s' /\ DInv (olf ol fs) st1 (ls0 ++ ls).
Proof.
  induction fs as [|f fs IH]; intros ol c st u s ls0 c1 st1 I Di Co Nr Rr Wu Ll.
  - cbn in Co, Rr. injection Co as <-. injection Rr as <-. exists s, []. cbn. rewrite Nat.add_0_r, app_nil_r. auto.
  - cbn [cok] in Co. cbn [no_rst forallb] in Nr. apply andb_true_iff in Nr as (Nr1 & Nr). apply negb_true_iff in Nr1.
    cbn [rrun] in Rr. cbn [rsum fold_right] in Wu. fold (rsum fs) in Wu.
    destruct (H2State.conn_recv pr rl limit c f) as [c'| |] eqn:Cr; try discriminate Co.
    destruct (rstep hp st f) as [st'|] eqn:Rs; [|discriminate Rr].
    destruct (sim_step ol c st u s ls0 f c' st' I Di Cr Nr1 Rs ltac:(lia) Ll) as (s1 & ls1 & R1 & I1 & D1).
    destruct (IH (ol_next ol f) c' st' (u + rlen f) s1 (ls0 ++ ls1) c1 st1 I1 D1 Co Nr Rr ltac:(lia) Ll) as (s2 & ls2 & R2 & I2 & D2).
    exists s2, (ls1 ++ ls2). cbn [trs olf rsum fold_right]. fold (rsum fs). rewrite run_app, R1, R2. split; [reflexivity|].
    replace (u + (rlen f + rsum fs)) with (u + rlen f + rsum fs) by lia. rewrite app_assoc. auto.
Qed.

Lemma lk0 s : lk H2State.conn0 s = H2State.StIdle.
Proof. reflexivity. Qed.

Lemma inv_init : Inv [] H2State.conn0 (rinit hp) 0 (mkB (bxs 0 0) [qc0 (Hpack.hstate0 hp) W] []).
Proof.
  split.
  - split; [constructor|]. split; [intros s; rewrite lk0; split; [intros []|intros N; exfalso; apply N; reflexivity]|].
    split; [intros s []|]. split; [reflexivity|]. split; [intros s _; reflexivity|]. split; [intros s es acc E; discriminate E|].
    intros s m [].
  - split; [reflexivity|]. split; [unfold qcof, qc0; cbn; rewrite Nat.sub_0_r; reflexivity|]. split; [lia|].
    exists (fun _ => qs0 W (ekey 0) 0). split; [reflexivity|]. intros i L. cbn in L. lia.
Qed.

Lemma dinv_init : DInv [] (rinit hp) [].
Proof. split; [intros x q []|intros i m q L; cbn in L; lia]. Qed.

(** ES266 on a frame sequence: from ES240's initial state, the translated
    events run, and the end state is related to the concrete end. *)
Theorem sim_bevs fs c1 st1 : cok H2State.conn0 fs = Some c1 -> no_rst fs = true -> rrun hp (rinit hp) fs = Some st1 ->
  rsum fs <= W -> limit <= lim ->
  exists s ls, run bi0 (bevs cf qf fs) = Some (s, ls) /\ Inv (olf [] fs) c1 st1 (rsum fs) s /\ DInv (olf [] fs) st1 ls.
Proof.
  intros Co Nr Rr Wu Ll. destruct step_open as (l0 & So & D0).
  destruct (sim_run fs [] H2State.conn0 (rinit hp) 0 _ [] c1 st1 inv_init dinv_init Co Nr Rr ltac:(lia) Ll) as (s & ls & R & I & Di).
  exists s, (l0 :: ls). unfold bevs. cbn [ESBi.brun]. rewrite So, R. split; [reflexivity|]. split; [exact I|].
  destruct Di as (Da & Db). split.
  - intros x q Iq. apply Da. rewrite ESXJoint.dels_cons, D0 in Iq. exact Iq.
  - intros i m q L M Rq. rewrite ESXJoint.dels_cons, D0. exact (Db i m q L M Rq).
Qed.

End Sim.

(** ** INV154, INV155: what [Inv] says about each stream and the windows *)
Section Cor.
Context {Q D : Type}.
Variable d0 : D.
Variable W : nat.
Variable cf : nat -> nat.
Variable qf : nat -> Q.

Local Abbreviation lk c s := (H2State.lookup_state (H2State.c_streams c) s).

(** INV154: every opened concrete stream has ES's core stream [SOpen] and
    a request record whose sender state is [spof] of the concrete state. *)
Theorem inv_life ol c st u (s : bstate Q D Hpack.hstate) i : Inv d0 W cf qf ol c st u s -> i < length ol ->
  sstat (core (base (fl (bx s)))) (ekey i) = Some SOpen /\
  (lk c (nth i ol 0) = H2State.StOpen \/ lk c (nth i ol 0) = H2State.StHCRemote) /\
  exists y, qfind (bqs s) (ekey i) = Some y /\ qsp y = spof c (r_ro st) (nth i ol 0) /\ qevs y = r_ev st (nth i ol 0) /\
    (qph y, qacc y) = mfold nf s0 (r_ev st (nth i ol 0)).
Proof.
  intros (CI & Bx & Bc & Uw & yf & Bs & Sr) L. split; [rewrite Bx; apply sstat_bxs; exact L|].
  destruct CI as (_ & _ & Lv & _). split; [apply Lv; apply nth_In; exact L|].
  exists (yf i). rewrite Bs, qfind_map; [|intros j J; apply in_seq in J; apply (Sr j); lia|apply in_seq; lia].
  destruct (Sr i L) as (_ & _ & E1 & E2 & E3 & _). auto.
Qed.

(** INV155: resource accounting. The single connection record carries
    exactly the unused window [W - u] on both sides, no error, and every
    request record's per-stream windows agree and cover it. *)
Theorem inv_win ol c st u (s : bstate Q D Hpack.hstate) : Inv d0 W cf qf ol c st u s ->
  u <= W /\ exists q, bqc s = [q] /\ qcw q = W - u /\ qsw q = W - u /\ qerr q = false /\
  forall i y, i < length ol -> qfind (bqs s) (ekey i) = Some y -> qcws y = qsws y /\ W - u <= qcws y.
Proof.
  intros (CI & Bx & Bc & Uw & yf & Bs & Sr). split; [exact Uw|]. exists (qcof W ol st u).
  split; [exact Bc|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  intros i y L F. rewrite Bs, qfind_map in F; [|intros j J; apply in_seq in J; apply (Sr j); lia|apply in_seq; lia].
  injection F as <-. destruct (Sr i L) as (_ & _ & _ & _ & _ & E & Le). auto.
Qed.
End Cor.
