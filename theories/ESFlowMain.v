(** * ES207–ES210, INV92–INV98, INV100: accounting, independence and the main theorem

    INV92–INV98 restate the components of [INVFlow.FInv] and the step
    facts as named results.

    ES207 three notions of commutation for two events [e1], [e2] from a
    state [s]:
    - [Enab]: both orders are executable;
    - [StateComm]: both orders are executable and reach the same
      resource and lifecycle state ([SEq]: the same base state, the same
      stream windows, the same connection windows and initial windows;
      the order of frames in flight is not compared);
    - [ObsComm]: both orders are executable and give every stream the
      same observations ([OEq]: the same flow observations and the same
      projection of the base labels).
    [StateComm] and [ObsComm] each imply [Enab]; the converse fails and
    neither implies the other ([ESFlowWitness]).

    ES208 for two DATA frames on different streams of one connection:
    both orders are executable exactly when the connection window covers
    both ([send_send_enab_iff]); then the states agree on resources and
    lifecycle, the frames in flight agree stream by stream, and the
    observations agree ([send_send_comm]).  On different connections two
    DATA frames always commute to the same state ([send_send_slots]).

    ES210 every finite run from an initial state keeps [FInv]; its base
    part is a run of [ESMuxTerm] from the initial base, so ES200 holds for
    it (INV100); no receiver connection window is ever negative, every
    window is at most 2^31-1. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESMuxTermMain ESFlow INVFlow.
Import ListNotations.

Lemma zsum_nonneg {A} (g : A -> Z) l : (forall a, In a l -> (0 <= g a)%Z) -> (0 <= zsum g l)%Z.
Proof.
  unfold zsum. induction l as [|a l IH]; cbn; intros H; [lia|].
  pose proof (H a (or_introl eq_refl)). assert (0 <= fold_right (fun a acc => (g a + acc)%Z) 0%Z l)%Z by (apply IH; auto). lia.
Qed.

Section Main.
Context {Q R : Type}.
Variable lim : nat.

Abbreviation fstep := (@fstep Q R lim).
Abbreviation frun := (@frun Q R lim).

(** ** INV92–INV98 *)

Theorem conn_accounting (s : fstate Q R) k c : FInv lim s -> fc_at s k = Some c ->
  (scw c + sumDall (dq c) + sumUC (uq c))%Z = rcw c.
Proof.
  intros I C. destruct (nth_error (mslots (core (base s))) k) as [sl|] eqn:S.
  - exact (so_conn _ _ _ _ (fi_slot _ _ I k sl c S C)).
  - exfalso. unfold fc_at in C. apply nth_error_None in S. rewrite <- (fi_len _ _ I) in S.
    apply nth_error_None in S. congruence.
Qed.

Lemma slot_of (s : fstate Q R) k c : FInv lim s -> fc_at s k = Some c -> exists sl, slot_at s k = Some sl.
Proof.
  intros I C. unfold slot_at. destruct (nth_error (mslots (core (base s))) k) as [sl|] eqn:S; [eauto|].
  exfalso. unfold fc_at in C. apply nth_error_None in S. rewrite <- (fi_len _ _ I) in S. apply nth_error_None in S. congruence.
Qed.

Theorem str_accounting (s : fstate Q R) k sl c w : FInv lim s -> slot_at s k = Some sl -> fc_at s k = Some c -> slive sl = true ->
  In w (wins s) -> oncur k (sgen sl) (wkey w) = true ->
  (wrw w - wsw w)%Z = (sumDs (ksid (wkey w)) (dq c) + sumUS (ksid (wkey w)) (uq c) + sumSet (uq c))%Z.
Proof. intros I S C V Hw Oc. pose proof (so_str _ _ _ _ (fi_slot _ _ I k sl c S C) V w Hw Oc) as E. unfold StrEq in E. lia. Qed.

Theorem settings_accounting (s : fstate Q R) k c : FInv lim s -> fc_at s k = Some c -> (rinit c - sinit c)%Z = sumSet (uq c).
Proof.
  intros I C. destruct (slot_of s k c I C) as (sl & S). pose proof (so_set _ _ _ _ (fi_slot _ _ I k sl c S C)). lia.
Qed.

(** INV94: the receiver's connection window is never negative: DATA
    never exceeds it on arrival. *)
Theorem rcw_nonneg (s : fstate Q R) k c : FInv lim s -> fc_at s k = Some c -> (0 <= rcw c)%Z.
Proof.
  intros I C. destruct (slot_of s k c I C) as (sl & S). destruct (fi_slot _ _ I k sl c S C) as [_ Cn _ Rg Dp Up _ _ _].
  assert (D : (0 <= sumDall (dq c))%Z) by (apply zsum_nonneg; exact Dp).
  assert (U : (0 <= sumUC (uq c))%Z).
  { apply zsum_nonneg. intros u Hu. pose proof (Up u Hu) as P. destruct u; cbn in P |- *; lia. }
  lia.
Qed.

(** INV95: every window is at most 2^31-1; connection windows are not
    negative on the sender. *)
Theorem windows_bounded (s : fstate Q R) : FInv lim s ->
  (forall w, In w (wins s) -> (wsw w <= MAXW)%Z /\ (wrw w <= MAXW)%Z) /\
  (forall k c, fc_at s k = Some c -> (0 <= scw c <= MAXW)%Z /\ (0 <= rcw c <= MAXW)%Z /\
     (0 <= sinit c <= MAXW)%Z /\ (0 <= rinit c <= MAXW)%Z).
Proof.
  intros I. split; [exact (fi_wmax _ _ I)|]. intros k c C. destruct (slot_of s k c I C) as (sl & S).
  pose proof (rcw_nonneg s k c I C). destruct (so_range _ _ _ _ (fi_slot _ _ I k sl c S C)) as (A & B & D & E). lia.
Qed.

(** INV97: with a sender stream window <= 0 only empty DATA is sent. *)
Theorem nonpos_no_data (s : fstate Q R) k sid n r fin s' l sl w : slot_at s k = Some sl -> wfind (wins s) (k, sgen sl, sid) = Some w ->
  (wsw w <= 0)%Z -> fstep s (FSend k sid n r fin) = Some (s', l) -> n = 0%Z.
Proof. exact (send_nonpos lim s k sid n r fin s' l sl w). Qed.

(** INV98: the window effect of a received frame does not depend on
    whether it is delivered or taken as a late arrival. *)
Theorem recv_accounting (s : fstate Q R) k s' l : fstep s (FRecv k) = Some (s', l) ->
  exists sl c f rest, slot_at s k = Some sl /\ fc_at s k = Some c /\ dq c = f :: rest /\
    fcs s' = set_nth k (mkFC (scw c) (rcw c - flen f)%Z (sinit c) (rinit c) rest (uq c)) (fcs s) /\
    wins s' = wupd (wins s) (k, sgen sl, fsid f) 0%Z (- flen f)%Z /\
    (why_of (base s) (k, sgen sl, fsid f) = Some RLocal -> flat_map tcore (fbase l) = [] /\ core (base s') = core (base s)).
Proof.
  intros H. cbn [ESFlow.fstep] in H.
  destruct (slot_at s k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at s k) as [c|] eqn:C; [|discriminate].
  destruct (dq c) as [|f rest] eqn:Dq; [discriminate|].
  destruct (tstep lim (base s) (recv_ev (base s) k (sgen sl) f)) as [(b', l0)|] eqn:E; [|discriminate].
  injection H as <- <-. exists sl, c, f, rest. do 5 (split; [first [reflexivity|exact Dq]|]).
  intros W. unfold recv_ev in E. rewrite W in E. destruct (late_no_delivery lim _ _ _ _ _ E) as (Ec & Et & _).
  cbn. rewrite Et. split; [reflexivity|exact Ec].
Qed.

(** ** ES207: three notions of commutation *)

Definition Enab (s : fstate Q R) (e1 e2 : fev Q R) : Prop :=
  (exists r, frun s [e1; e2] = Some r) /\ (exists r, frun s [e2; e1] = Some r).

Definition res (c : fconn R) : Z * Z * Z * Z := (scw c, rcw c, sinit c, rinit c).

Definition SEq (a b : fstate Q R) : Prop := base a = base b /\ wins a = wins b /\ map res (fcs a) = map res (fcs b).

Definition QEq (a b : fstate Q R) : Prop :=
  length (fcs a) = length (fcs b) /\
  forall k ca cb, nth_error (fcs a) k = Some ca -> nth_error (fcs b) k = Some cb ->
    (forall i, filter (fun f => Nat.eqb (fsid f) i) (dq ca) = filter (fun f => Nat.eqb (fsid f) i) (dq cb)) /\ uq ca = uq cb.

Definition fobs (x : key) (ls : list (flbl Q R)) : list (fob R) :=
  flat_map (fun l => match flob l with Some (y, o) => if keyeq y x then [o] else [] | None => [] end) ls.

Definition OEq (la lb : list (flbl Q R)) : Prop :=
  forall x, fobs x la = fobs x lb /\ proj x (flat_map tcore (flat_map fbase la)) = proj x (flat_map tcore (flat_map fbase lb)).

Definition StateComm (s : fstate Q R) (e1 e2 : fev Q R) : Prop :=
  exists a la b lb, frun s [e1; e2] = Some (a, la) /\ frun s [e2; e1] = Some (b, lb) /\ SEq a b.

Definition ObsComm (s : fstate Q R) (e1 e2 : fev Q R) : Prop :=
  exists a la b lb, frun s [e1; e2] = Some (a, la) /\ frun s [e2; e1] = Some (b, lb) /\ OEq la lb.

Theorem state_enab (s : fstate Q R) (e1 e2 : fev Q R) : StateComm s e1 e2 -> Enab s e1 e2.
Proof. intros (a & la & b & lb & A & B & _). split; eauto. Qed.

Theorem obs_enab (s : fstate Q R) (e1 e2 : fev Q R) : ObsComm s e1 e2 -> Enab s e1 e2.
Proof. intros (a & la & b & lb & A & B & _). split; eauto. Qed.

(** ** ES208 *)

Lemma wfind_wupd_other ws x y da db : x <> y -> wfind (wupd ws x da db) y = wfind ws y.
Proof.
  intros N. unfold wfind, wupd. apply find_map_same.
  - intros w. destruct (keyeq (wkey w) x); reflexivity.
  - intros w E. apply keyeq_iff in E. rewrite E, keyeq_false by (intros E'; apply N; symmetry; exact E'). reflexivity.
Qed.

Lemma wupd_comm ws x y a b c d : wupd (wupd ws x a b) y c d = wupd (wupd ws y c d) x a b.
Proof.
  unfold wupd. rewrite !map_map. apply map_ext. intros w.
  destruct (keyeq (wkey w) x) eqn:Ex, (keyeq (wkey w) y) eqn:Ey; cbn; unfold wkey, wsw, wrw in *; cbn in *;
    rewrite ?Ex, ?Ey; try reflexivity; f_equal; [f_equal|]; lia.
Qed.

Lemma set_nth_twice {A} k (a b : A) l : set_nth k a (set_nth k b l) = set_nth k a l.
Proof. revert k. induction l as [|x l IH]; intros [|k]; cbn; auto. f_equal. apply IH. Qed.

Lemma set_nth_comm {A} k j (a b : A) l : k <> j -> set_nth k a (set_nth j b l) = set_nth j b (set_nth k a l).
Proof. revert k j. induction l as [|x l IH]; intros [|k] [|j] N; cbn; auto; try lia. f_equal. apply IH. lia. Qed.

Lemma send_ok (s : fstate Q R) k sid n r fin sl c w : slot_at s k = Some sl -> fc_at s k = Some c ->
  wfind (wins s) (k, sgen sl, sid) = Some w -> slive sl = true -> sendable (base s) (k, sgen sl, sid) = true ->
  (0 <= n)%Z -> (n <= scw c)%Z -> (n <= wsw w)%Z ->
  fstep s (FSend k sid n r fin) =
    Some (mkFS (base s) (set_nth k (mkFC (scw c - n)%Z (rcw c) (sinit c) (rinit c) (dq c ++ [mkF sid n r fin]) (uq c)) (fcs s))
            (wupd (wins s) (k, sgen sl, sid) (- n)%Z 0%Z),
          mkFL (FSend k sid n r fin) (Some ((k, sgen sl, sid), OSend n r fin)) []).
Proof.
  intros S C W V Sd A B D. cbn [ESFlow.fstep]. rewrite S, C, W, V, Sd.
  apply Z.leb_le in A, B, D. rewrite A, B, D. reflexivity.
Qed.

Lemma sendable_eq (s s' : fstate Q R) x : base s' = base s -> sendable (base s') x = sendable (base s) x.
Proof. intros E. rewrite E. reflexivity. Qed.

(** Both orders executable exactly when the shared connection window
    covers both frames. *)
Theorem send_send_enab_iff (s : fstate Q R) k sid1 sid2 n1 n2 r1 r2 f1 f2 sl c w1 w2 :
  slot_at s k = Some sl -> fc_at s k = Some c -> sid1 <> sid2 ->
  wfind (wins s) (k, sgen sl, sid1) = Some w1 -> wfind (wins s) (k, sgen sl, sid2) = Some w2 ->
  slive sl = true -> sendable (base s) (k, sgen sl, sid1) = true -> sendable (base s) (k, sgen sl, sid2) = true ->
  (0 <= n1 <= wsw w1)%Z -> (0 <= n2 <= wsw w2)%Z -> (n1 <= scw c)%Z -> (n2 <= scw c)%Z ->
  Enab s (FSend k sid1 n1 r1 f1) (FSend k sid2 n2 r2 f2) <-> (n1 + n2 <= scw c)%Z.
Proof.
  intros S C N W1 W2 V Sd1 Sd2 B1 B2 C1 C2.
  assert (Nx : (k, sgen sl, sid1) <> (k, sgen sl, sid2)) by (intros E; injection E; exact N).
  split.
  - intros ((a & A) & _). cbn [ESFlow.frun] in A. rewrite (send_ok s k sid1 n1 r1 f1 sl c w1 S C W1 V Sd1 ltac:(lia) C1 ltac:(lia)) in A.
    cbn [ESFlow.fstep] in A. unfold slot_at, fc_at in A. cbn [base fcs wins] in A. fold (slot_at s k) in A. rewrite S in A.
    unfold fc_at in C. rewrite (set_nth_eq _ _ _ c C) in A. rewrite (wfind_wupd_other _ _ _ _ _ Nx), W2, V, Sd2 in A.
    cbn [scw] in A. destruct (Z.leb n2 (scw c - n1)) eqn:E; [apply Z.leb_le in E; lia|].
    rewrite !andb_false_r in A. cbn in A. discriminate.
  - intros Le. split.
    + cbn [ESFlow.frun]. rewrite (send_ok s k sid1 n1 r1 f1 sl c w1 S C W1 V Sd1 ltac:(lia) C1 ltac:(lia)).
      rewrite (send_ok _ k sid2 n2 r2 f2 sl (mkFC (scw c - n1)%Z (rcw c) (sinit c) (rinit c) (dq c ++ [mkF sid1 n1 r1 f1]) (uq c)) w2);
        try assumption; try (cbn; lia).
      * eauto.
      * unfold fc_at. cbn. unfold fc_at in C. exact (set_nth_eq _ _ _ c C).
      * cbn [wins]. rewrite (wfind_wupd_other _ _ _ _ _ Nx). exact W2.
    + cbn [ESFlow.frun]. rewrite (send_ok s k sid2 n2 r2 f2 sl c w2 S C W2 V Sd2 ltac:(lia) C2 ltac:(lia)).
      rewrite (send_ok _ k sid1 n1 r1 f1 sl (mkFC (scw c - n2)%Z (rcw c) (sinit c) (rinit c) (dq c ++ [mkF sid2 n2 r2 f2]) (uq c)) w1);
        try assumption; try (cbn; lia).
      * eauto.
      * unfold fc_at. cbn. unfold fc_at in C. exact (set_nth_eq _ _ _ c C).
      * cbn [wins]. rewrite (wfind_wupd_other _ _ _ _ _ (not_eq_sym Nx)). exact W1.
Qed.

Lemma map_res_set_nth k (a b : fconn R) l : res a = res b -> map res (set_nth k a l) = map res (set_nth k b l).
Proof. intros E. revert k. induction l as [|x l IH]; intros [|k]; cbn; f_equal; auto. Qed.

Lemma nth_set_nth_cases {A} (l : list A) k a j y : nth_error (set_nth k a l) j = Some y ->
  (j = k /\ y = a) \/ (j <> k /\ nth_error l j = Some y).
Proof.
  revert k j. induction l as [|x l IH]; intros [|k] [|j] H; cbn in H; try discriminate.
  - injection H as <-. auto.
  - right. split; [lia|exact H].
  - right. split; [lia|exact H].
  - destruct (IH k j H) as [(-> & ->)|(N & E)]; [auto|right; split; [lia|exact E]].
Qed.

Theorem send_send_comm (s : fstate Q R) k sid1 sid2 n1 n2 r1 r2 f1 f2 sl c w1 w2 :
  slot_at s k = Some sl -> fc_at s k = Some c -> sid1 <> sid2 ->
  wfind (wins s) (k, sgen sl, sid1) = Some w1 -> wfind (wins s) (k, sgen sl, sid2) = Some w2 ->
  slive sl = true -> sendable (base s) (k, sgen sl, sid1) = true -> sendable (base s) (k, sgen sl, sid2) = true ->
  (0 <= n1 <= wsw w1)%Z -> (0 <= n2 <= wsw w2)%Z -> (n1 + n2 <= scw c)%Z ->
  exists a la b lb, frun s [FSend k sid1 n1 r1 f1; FSend k sid2 n2 r2 f2] = Some (a, la) /\
    frun s [FSend k sid2 n2 r2 f2; FSend k sid1 n1 r1 f1] = Some (b, lb) /\
    SEq a b /\ QEq a b /\ OEq la lb.
Proof.
  intros S C N W1 W2 V Sd1 Sd2 B1 B2 Le.
  assert (Nx : (k, sgen sl, sid1) <> (k, sgen sl, sid2)) by (intros E; injection E; exact N).
  pose proof C as C0. unfold fc_at in C0.
  cbn [ESFlow.frun]. rewrite (send_ok s k sid1 n1 r1 f1 sl c w1 S C W1 V Sd1 ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (send_ok _ k sid2 n2 r2 f2 sl (mkFC (scw c - n1)%Z (rcw c) (sinit c) (rinit c) (dq c ++ [mkF sid1 n1 r1 f1]) (uq c)) w2);
    try assumption; try (cbn; lia);
    [|unfold fc_at; cbn; exact (set_nth_eq _ _ _ c C0)|cbn [wins]; rewrite (wfind_wupd_other _ _ _ _ _ Nx); exact W2].
  rewrite (send_ok s k sid2 n2 r2 f2 sl c w2 S C W2 V Sd2 ltac:(lia) ltac:(lia) ltac:(lia)).
  rewrite (send_ok _ k sid1 n1 r1 f1 sl (mkFC (scw c - n2)%Z (rcw c) (sinit c) (rinit c) (dq c ++ [mkF sid2 n2 r2 f2]) (uq c)) w1);
    try assumption; try (cbn; lia);
    [|unfold fc_at; cbn; exact (set_nth_eq _ _ _ c C0)|cbn [wins]; rewrite (wfind_wupd_other _ _ _ _ _ (not_eq_sym Nx)); exact W1].
  eexists _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. cbn [base wins fcs scw rcw sinit rinit dq uq].
  rewrite !set_nth_twice. split; [|split].
  - split; [reflexivity|]. split; [apply wupd_comm|]. apply map_res_set_nth. unfold res. cbn. replace (scw c - n1 - n2)%Z with (scw c - n2 - n1)%Z by lia. reflexivity.
  - unfold QEq. cbn [fcs]. split; [rewrite !set_nth_length; reflexivity|]. intros j ca cb Ha Hb.
    apply nth_set_nth_cases in Ha as [(Ej & ->)|(Nj & Ha)]; apply nth_set_nth_cases in Hb as [(Ej' & ->)|(Nj' & Hb)];
      try lia.
    + cbn [dq uq]. split; [|reflexivity]. intros i. rewrite <- !app_assoc, !filter_app. f_equal. cbn [app filter fsid].
      destruct (Nat.eqb_spec sid1 i), (Nat.eqb_spec sid2 i); try reflexivity. lia.
    + rewrite Ha in Hb. injection Hb as <-. auto.
  - intros x. split; [|reflexivity]. unfold fobs. cbn [flat_map flob app].
    destruct (keyeq (k, sgen sl, sid1) x) eqn:E1, (keyeq (k, sgen sl, sid2) x) eqn:E2; try reflexivity.
    apply keyeq_iff in E1, E2. exfalso. apply Nx. congruence.
Qed.

(** On different connections the frames do not share a window. *)
Theorem send_send_slots (s : fstate Q R) k1 k2 sid1 sid2 n1 n2 r1 r2 f1 f2 sl1 sl2 c1 c2 w1 w2 :
  k1 <> k2 -> slot_at s k1 = Some sl1 -> slot_at s k2 = Some sl2 -> fc_at s k1 = Some c1 -> fc_at s k2 = Some c2 ->
  wfind (wins s) (k1, sgen sl1, sid1) = Some w1 -> wfind (wins s) (k2, sgen sl2, sid2) = Some w2 ->
  slive sl1 = true -> slive sl2 = true ->
  sendable (base s) (k1, sgen sl1, sid1) = true -> sendable (base s) (k2, sgen sl2, sid2) = true ->
  (0 <= n1 <= wsw w1)%Z -> (n1 <= scw c1)%Z -> (0 <= n2 <= wsw w2)%Z -> (n2 <= scw c2)%Z ->
  exists a la b lb, frun s [FSend k1 sid1 n1 r1 f1; FSend k2 sid2 n2 r2 f2] = Some (a, la) /\
    frun s [FSend k2 sid2 n2 r2 f2; FSend k1 sid1 n1 r1 f1] = Some (b, lb) /\ a = b /\ OEq la lb.
Proof.
  intros N S1 S2 C1 C2 W1 W2 V1 V2 Sd1 Sd2 B1 L1 B2 L2.
  assert (Nx : (k1, sgen sl1, sid1) <> (k2, sgen sl2, sid2)) by (intros E; injection E; intros; exact (N ltac:(assumption))).
  pose proof C1 as C1'. pose proof C2 as C2'. unfold fc_at in C1', C2'.
  cbn [ESFlow.frun]. rewrite (send_ok s k1 sid1 n1 r1 f1 sl1 c1 w1 S1 C1 W1 V1 Sd1 ltac:(lia) L1 ltac:(lia)).
  rewrite (send_ok _ k2 sid2 n2 r2 f2 sl2 c2 w2); try assumption; try lia;
    [|unfold fc_at; cbn; rewrite set_nth_neq by exact N; exact C2'|cbn [wins]; rewrite (wfind_wupd_other _ _ _ _ _ Nx); exact W2].
  rewrite (send_ok s k2 sid2 n2 r2 f2 sl2 c2 w2 S2 C2 W2 V2 Sd2 ltac:(lia) L2 ltac:(lia)).
  rewrite (send_ok _ k1 sid1 n1 r1 f1 sl1 c1 w1); try assumption; try lia;
    [|unfold fc_at; cbn; rewrite set_nth_neq by (intros E; apply N; symmetry; exact E); exact C1'
     |cbn [wins]; rewrite (wfind_wupd_other _ _ _ _ _ (not_eq_sym Nx)); exact W1].
  eexists _, _, _, _. split; [reflexivity|]. split; [reflexivity|]. split.
  - cbn [base wins fcs]. f_equal; [apply set_nth_comm; exact (not_eq_sym N)|apply wupd_comm].
  - intros x. split; [|reflexivity]. unfold fobs. cbn [flat_map flob app].
    destruct (keyeq (k1, sgen sl1, sid1) x) eqn:E1, (keyeq (k2, sgen sl2, sid2) x) eqn:E2; try reflexivity.
    apply keyeq_iff in E1, E2. exfalso. apply Nx. congruence.
Qed.

(** ** ES210, INV100 *)

Theorem es210 (s0 : fstate Q R) (es : list (fev Q R)) s ls : FInit s0 -> frun s0 es = Some (s, ls) ->
  FInv lim s /\
  (exists tes, trun lim (base s0) tes = Some (base s, flat_map fbase ls)) /\
  (forall k c, fc_at s k = Some c -> (0 <= rcw c)%Z /\ (scw c + sumDall (dq c) + sumUC (uq c))%Z = rcw c /\
     (rinit c - sinit c)%Z = sumSet (uq c)) /\
  (forall w, In w (wins s) -> (wsw w <= MAXW)%Z /\ (wrw w <= MAXW)%Z).
Proof.
  intros Hi H. pose proof (finv_run lim s0 es s ls (finv_init lim s0 Hi) H) as I.
  split; [exact I|]. split; [exact (frun_base lim s0 es s ls H)|]. split.
  - intros k c C. split; [exact (rcw_nonneg s k c I C)|]. split; [exact (conn_accounting s k c I C)|exact (settings_accounting s k c I C)].
  - exact (fi_wmax _ _ I).
Qed.

(** INV100: ES200 applies to the base of every run. *)
Theorem es210_es200 (s0 : fstate Q R) (es : list (fev Q R)) s ls : FInit s0 -> frun s0 es = Some (s, ls) ->
  exists tes, trun lim (base s0) tes = Some (base s, flat_map fbase ls) /\
  TInv lim (base s) /\
  (forall l, In l (flat_map fbase ls) -> tlate l = true -> tcore l = []) /\
  (forall P g, Honest P (base s) -> (evid (base s) g = EDone -> Processed P (base s) g) /\
                                  (evid (base s) g = EUnproc -> ~ Processed P (base s) g)) /\
  (forall n sa la g, trun lim (base s0) (firstn n tes) = Some (sa, la) -> evid sa g = EDone -> evid (base s) g = EDone) /\
  GMono (gaways (base s)).
Proof.
  intros Hi H. destruct (frun_base lim s0 es s ls H) as (tes & T). exists tes. split; [exact T|].
  destruct (es200 lim (base s0) tes (base s) (flat_map fbase ls) (proj1 Hi) T)
    as (I & _ & Lt & Ev & Dn & Gm & _).
  auto.
Qed.

End Main.
