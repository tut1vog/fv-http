(** * HF-X-VI, HFX52 to HFX54 (file HFXH3Free): one HTTP/3 connection on
      the octets of its QUIC streams, in which each end says for itself
      what they mean
    QUIC is kept to a contract ([XStep]): what one end writes on a stream
    of its own comes to the other end in order and unchanged, cut anywhere;
    the streams overtake one another as they like; a stream can be ended
    ([XFin]) or abandoned ([XReset]), and a reader can stop reading
    ([XStop]).  Nothing else of QUIC is modelled.
    A stream of one writer is a lane: the writer and the stream ID.  A
    request stream is two lanes, one for each end.
    An event that writes or reads has the octets, and what the end that
    acts holds them to be: a unit ([unit3]: the type of a unidirectional
    stream, a frame, an encoder instruction, a decoder instruction), and
    for a HEADERS frame that is written, the fields it holds them to carry.
    When a decoder gives the fields of a section, that is an event of its
    own ([XDec]): it can come long after the frame was read, or never.  It
    says which frame on its stream it holds the section to come from, by
    its place among the units read there.
    No step looks at a meaning: the meanings do not go through the
    connection.  Each end may be wrong, and nothing makes the two agree.
    - [carried]: what each end has read of a lane is the start of what the
      other has written there ([read_octets]);
    - [said_stays], [heard_stays]: what was written or read stays so;
    - [no_more_after_fin], [no_more_after_reset]: after its end, nothing
      more is written on a lane. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFQpackTable HFQpackSection HFQpackState HFQpackDecode
  HFH3ControlWire HFH3Control HFH3Transport.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Identities (HFX52) *)
(** A lane: who writes, and on which stream. *)
Definition lane := (side * nat)%type.
Definition same_side (a b : side) : bool := match a, b with AtClient, AtClient | AtServer, AtServer => true | _, _ => false end.
Lemma same_side_iff a b : same_side a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.
Lemma opposite_twice a : opposite (opposite a) = a.
Proof. destruct a; reflexivity. Qed.
Definition at_lane {A : Type} (f : side -> nat -> A) (w : side) (sid : nat) (x : A) : side -> nat -> A :=
  fun w' sid' => if same_side w' w && (sid' =? sid) then x else f w' sid'.
Lemma at_lane_here {A : Type} (f : side -> nat -> A) w sid x : at_lane f w sid x w sid = x.
Proof. unfold at_lane. destruct w; rewrite Nat.eqb_refl; reflexivity. Qed.
Lemma at_lane_there {A : Type} (f : side -> nat -> A) w sid x w' sid' : (w', sid') <> (w, sid) -> at_lane f w sid x w' sid' = f w' sid'.
Proof.
  intros N. unfold at_lane. destruct (same_side w' w) eqn:S; [|reflexivity]. apply same_side_iff in S as ->.
  destruct (sid' =? sid) eqn:E; [|reflexivity]. apply Nat.eqb_eq in E as ->. contradiction.
Qed.
Definition at_side {A : Type} (f : side -> A) (w : side) (x : A) : side -> A := fun w' => if same_side w' w then x else f w'.

(** What an end holds a piece of octets to be. *)
Inductive unit3 :=
| UType (ty : nat)
| UFrame (f : frame)
| UIns (c : instruction)
| UFeed (f : feedback).

(** ** The transport *)
Record ist := Ist {
  x_txt : side -> nat -> bytes;    (* what the writer has written on the lane *)
  x_come : side -> nat -> nat;     (* how much of it has come to the other end *)
  x_took : side -> nat -> nat;     (* how much of it the other end has read *)
  x_fin : side -> nat -> bool;     (* the writer has ended the lane *)
  x_reset : side -> nat -> bool;   (* the writer has abandoned it *)
  x_stop : side -> nat -> bool;    (* the reader reads no more of it *)
  x_live : side -> bool }.         (* the end still takes part *)
Definition ist0 := Ist (fun _ _ => []) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ => false) (fun _ _ => false) (fun _ => true).

(** Why an end gives up the connection. *)
Inductive refusal := NoUnit | NoFields | NoTable | NoStream | TooMuch.

Inductive xev :=
| XSay (who : side) (sid : nat) (txt : bytes) (u : unit3) (fs : option (list field))
| XArrive (w : side) (sid : nat) (m : nat)
| XRead (who : side) (sid : nat) (txt : bytes) (u : unit3)
| XDec (who : side) (op : operation) (j : nat)
| XFin (who : side) (sid : nat)
| XReset (who : side) (sid : nat)
| XStop (who : side) (sid : nat)
| XRefuse (who : side) (why : refusal)
| XLeave (who : side).

(** [XRead who sid]: [who] reads the lane [(opposite who, sid)].  [XStop who
    sid] likewise is about that lane. *)
Inductive XStep (s : ist) : xev -> ist -> Prop :=
| XS_say who sid txt u fs : x_live s who = true -> x_fin s who sid = false -> x_reset s who sid = false ->
    XStep s (XSay who sid txt u fs) (Ist (at_lane (x_txt s) who sid (x_txt s who sid ++ txt)) (x_come s) (x_took s) (x_fin s) (x_reset s) (x_stop s) (x_live s))
| XS_arrive w sid m : x_reset s w sid = false -> 0 < m -> x_come s w sid + m <= length (x_txt s w sid) ->
    XStep s (XArrive w sid m) (Ist (x_txt s) (at_lane (x_come s) w sid (x_come s w sid + m)) (x_took s) (x_fin s) (x_reset s) (x_stop s) (x_live s))
| XS_read who sid txt u : x_live s who = true -> x_stop s (opposite who) sid = false ->
    x_took s (opposite who) sid + length txt <= x_come s (opposite who) sid ->
    firstn (length txt) (skipn (x_took s (opposite who) sid) (x_txt s (opposite who) sid)) = txt ->
    XStep s (XRead who sid txt u) (Ist (x_txt s) (x_come s) (at_lane (x_took s) (opposite who) sid (x_took s (opposite who) sid + length txt)) (x_fin s) (x_reset s) (x_stop s) (x_live s))
| XS_dec who op j : x_live s who = true -> XStep s (XDec who op j) s
| XS_fin who sid : x_live s who = true -> x_fin s who sid = false -> x_reset s who sid = false ->
    XStep s (XFin who sid) (Ist (x_txt s) (x_come s) (x_took s) (at_lane (x_fin s) who sid true) (x_reset s) (x_stop s) (x_live s))
| XS_reset who sid : x_live s who = true -> x_reset s who sid = false ->
    XStep s (XReset who sid) (Ist (x_txt s) (x_come s) (x_took s) (x_fin s) (at_lane (x_reset s) who sid true) (x_stop s) (x_live s))
| XS_stop who sid : x_live s who = true ->
    XStep s (XStop who sid) (Ist (x_txt s) (x_come s) (x_took s) (x_fin s) (x_reset s) (at_lane (x_stop s) (opposite who) sid true) (x_live s))
| XS_refuse who why : x_live s who = true ->
    XStep s (XRefuse who why) (Ist (x_txt s) (x_come s) (x_took s) (x_fin s) (x_reset s) (x_stop s) (at_side (x_live s) who false))
| XS_leave who : x_live s who = true ->
    XStep s (XLeave who) (Ist (x_txt s) (x_come s) (x_took s) (x_fin s) (x_reset s) (x_stop s) (at_side (x_live s) who false)).

Inductive XRun : list xev -> ist -> Prop :=
| XR_here : XRun [] ist0
| XR_step t s e s' : XRun t s -> XStep s e s' -> XRun (t ++ [e]) s'.

Lemma xrun_last t e s' : XRun (t ++ [e]) s' -> exists s, XRun t s /\ XStep s e s'.
Proof.
  intros R. inversion R as [N|t0 s0 e0 s1 R0 S0 E1 E2].
  - destruct t; discriminate.
  - apply app_inj_tail in E1 as [<- <-]. eauto.
Qed.
Lemma xrun_prefix t t' s' : XRun (t ++ t') s' -> exists s, XRun t s.
Proof.
  revert s'. induction t' as [|e t' IH] using rev_ind; intros s'.
  - rewrite app_nil_r. eauto.
  - rewrite app_assoc. intros R. destruct (xrun_last _ _ _ R) as [s [R' _]]. eauto.
Qed.

(** ** The records *)
Definition said who sid : list xev -> list (bytes * unit3) :=
  flat_map (fun e => match e with XSay w i txt u _ => if same_side w who && (i =? sid) then [(txt, u)] else [] | _ => [] end).
Definition heard who sid : list xev -> list (bytes * unit3) :=
  flat_map (fun e => match e with XRead w i txt u => if same_side w who && (i =? sid) then [(txt, u)] else [] | _ => [] end).
(** With what the writer holds a HEADERS frame to carry. *)
Definition sayings who sid : list xev -> list (bytes * unit3 * option (list field)) :=
  flat_map (fun e => match e with XSay w i txt u fs => if same_side w who && (i =? sid) then [(txt, u, fs)] else [] | _ => [] end).
Definition octets (l : list (bytes * unit3)) : bytes := flat_map fst l.
Lemma said_sayings who sid t : said who sid t = map fst (sayings who sid t).
Proof.
  induction t as [|e t IH]; [reflexivity|]. cbn [said sayings flat_map] in *. rewrite map_app, <- IH.
  destruct e; try reflexivity. cbn. destruct (same_side _ _ && _); reflexivity.
Qed.
Lemma said_app who sid t t' : said who sid (t ++ t') = said who sid t ++ said who sid t'.
Proof. apply flat_map_app. Qed.
Lemma heard_app who sid t t' : heard who sid (t ++ t') = heard who sid t ++ heard who sid t'.
Proof. apply flat_map_app. Qed.
Lemma octets_app a b : octets (a ++ b) = octets a ++ octets b.
Proof. apply flat_map_app. Qed.

Theorem said_stays who sid t t' : said who sid (t ++ t') = said who sid t ++ said who sid t'.
Proof. apply said_app. Qed.
Theorem heard_stays who sid t t' : heard who sid (t ++ t') = heard who sid t ++ heard who sid t'.
Proof. apply heard_app. Qed.

Record Carried (t : list xev) (s : ist) w sid : Prop := {
  ca_txt : x_txt s w sid = octets (said w sid t);
  ca_took : x_took s w sid = length (octets (heard (opposite w) sid t));
  ca_read : exists z, octets (said w sid t) = octets (heard (opposite w) sid t) ++ z;
  ca_le : x_took s w sid <= x_come s w sid <= length (x_txt s w sid) }.

Lemma same_side_opp who w : same_side who (opposite w) = negb (same_side who w).
Proof. destruct who, w; reflexivity. Qed.

Lemma carried_mk t s w sid : x_txt s w sid = octets (said w sid t) -> x_took s w sid = length (octets (heard (opposite w) sid t)) ->
  (exists z, octets (said w sid t) = octets (heard (opposite w) sid t) ++ z) -> x_took s w sid <= x_come s w sid <= length (x_txt s w sid) -> Carried t s w sid.
Proof. intros; split; assumption. Qed.

Lemma lane_cases (a b : side) i j : (same_side a b && (i =? j) = true /\ a = b /\ i = j) \/ (same_side a b && (i =? j) = false /\ (b, j) <> (a, i)).
Proof.
  destruct (same_side a b && (i =? j)) eqn:H; [left|right].
  - apply andb_true_iff in H as [A B]. apply same_side_iff in A. apply Nat.eqb_eq in B. auto.
  - split; [reflexivity|]. intros E. injection E as -> ->. destruct a; rewrite Nat.eqb_refl in H; discriminate.
Qed.

Theorem carried t s : XRun t s -> forall w sid, Carried t s w sid.
Proof.
  induction 1 as [|t s e s' R IH S]; intros w sid.
  - split; cbn; auto. exists []. reflexivity.
  - destruct (IH w sid) as [T K [z Z] L].
    inversion S; subst; apply carried_mk; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live];
      rewrite ?said_app, ?heard_app, ?octets_app; cbn [said heard flat_map]; rewrite ?app_nil_r; cbn [octets flat_map]; rewrite ?app_nil_r;
      try solve [auto | exists z; exact Z].
    + (* say *)
      destruct (lane_cases who w sid0 sid) as [[Hw [-> ->]]|[Hw N]]; rewrite Hw; cbn [octets flat_map fst]; rewrite ?app_nil_r.
      * rewrite at_lane_here, T. reflexivity.
      * rewrite at_lane_there by exact N. exact T.
    + destruct (lane_cases who w sid0 sid) as [[Hw [-> ->]]|[Hw N]]; rewrite Hw; cbn [octets flat_map fst]; rewrite ?app_nil_r.
      * exists (z ++ txt). rewrite Z, app_assoc. reflexivity.
      * exists z. exact Z.
    + destruct (lane_cases who w sid0 sid) as [[Hw [-> ->]]|[Hw N]].
      * rewrite !at_lane_here, length_app. lia.
      * rewrite !at_lane_there by exact N. exact L.
    + destruct (lane_cases w0 w sid0 sid) as [[Hw [-> ->]]|[Hw N]].
      * rewrite at_lane_here. lia.
      * rewrite at_lane_there by exact N. exact L.
    + (* read *)
      destruct (lane_cases who (opposite w) sid0 sid) as [[Hw [Ew ->]]|[Hw N]]; rewrite Hw; cbn [octets flat_map fst]; rewrite ?app_nil_r.
      * subst who. rewrite opposite_twice. rewrite at_lane_here, K, length_app. reflexivity.
      * rewrite at_lane_there; [exact K|]. intros E. injection E as E1 E2. subst. rewrite opposite_twice in N. contradiction.
    + destruct (lane_cases who (opposite w) sid0 sid) as [[Hw [Ew ->]]|[Hw N]]; rewrite Hw; cbn [octets flat_map fst]; rewrite ?app_nil_r.
      * subst who. rewrite opposite_twice in *.
        match goal with Hf : firstn _ _ = txt, Hl : _ + length txt <= _ |- _ => rename Hf into H6; rename Hl into H5 end.
        assert (Ez : z = txt ++ skipn (length txt) z).
        { rewrite <- (firstn_skipn (length txt) z) at 1. f_equal.
          rewrite <- H6 at 2. rewrite T, Z, K, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
        exists (skipn (length txt) z). rewrite Z, Ez at 1. rewrite app_assoc. reflexivity.
      * exists z. exact Z.
    + destruct (lane_cases who (opposite w) sid0 sid) as [[Hw [Ew ->]]|[Hw N]].
      * subst who. rewrite opposite_twice in *. rewrite at_lane_here. lia.
      * rewrite at_lane_there; [exact L|]. intros E. injection E as E1 E2. subst. rewrite opposite_twice in N. contradiction.
Qed.

(** What is read is what was written, octet for octet. *)
Theorem read_octets t s w sid : XRun t s -> exists z, octets (said w sid t) = octets (heard (opposite w) sid t) ++ z.
Proof. intros R. exact (ca_read _ _ _ _ (carried t s R w sid)). Qed.

(** ** Ends of a lane *)
Lemma xstep_det s e s1 s2 : XStep s e s1 -> XStep s e s2 -> s1 = s2.
Proof. intros A B. inversion A; subst; inversion B; subst; reflexivity. Qed.
Lemma xrun_det t s1 s2 : XRun t s1 -> XRun t s2 -> s1 = s2.
Proof.
  intros A. revert s2. induction A as [|t s e s' R IH S]; intros s2 B.
  - inversion B; [reflexivity|]. destruct t; discriminate.
  - destruct (xrun_last _ _ _ B) as [s0 [R0 S0]]. rewrite <- (IH _ R0) in S0. exact (xstep_det _ _ _ _ S S0).
Qed.

Lemma fin_step s e s' w sid : XStep s e s' -> x_fin s w sid = true -> x_fin s' w sid = true.
Proof.
  intros S F. inversion S; subst; cbn; auto.
  unfold at_lane. destruct (same_side w who && (sid =? sid0)); auto.
Qed.
Lemma reset_step s e s' w sid : XStep s e s' -> x_reset s w sid = true -> x_reset s' w sid = true.
Proof.
  intros S F. inversion S; subst; cbn; auto.
  unfold at_lane. destruct (same_side w who && (sid =? sid0)); auto.
Qed.
Lemma flags_run t s : XRun t s -> forall w sid, (In (XFin w sid) t -> x_fin s w sid = true) /\ (In (XReset w sid) t -> x_reset s w sid = true).
Proof.
  induction 1 as [|t s e s' R IH S]; intros w sid; [cbn; tauto|].
  destruct (IH w sid) as [F G]. split; intros I; apply in_app_iff in I.
  - destruct I as [I|[E|[]]].
    + exact (fin_step _ _ _ _ _ S (F I)).
    + subst. inversion S; subst. cbn. apply at_lane_here.
  - destruct I as [I|[E|[]]].
    + exact (reset_step _ _ _ _ _ S (G I)).
    + subst. inversion S; subst. cbn. apply at_lane_here.
Qed.

(** After a lane is ended or abandoned, its writer writes no more on it. *)
Theorem no_more_after_fin t1 t2 s w sid txt u fs : XRun (t1 ++ XFin w sid :: t2 ++ [XSay w sid txt u fs]) s -> False.
Proof.
  rewrite app_comm_cons, app_assoc. intros R. destruct (xrun_last _ _ _ R) as [s0 [R0 S0]].
  assert (I : In (XFin w sid) (t1 ++ XFin w sid :: t2)) by (apply in_app_iff; right; left; reflexivity).
  pose proof (proj1 (flags_run _ _ R0 w sid) I) as F. inversion S0; subst. congruence.
Qed.
Theorem no_more_after_reset t1 t2 s w sid txt u fs : XRun (t1 ++ XReset w sid :: t2 ++ [XSay w sid txt u fs]) s -> False.
Proof.
  rewrite app_comm_cons, app_assoc. intros R. destruct (xrun_last _ _ _ R) as [s0 [R0 S0]].
  assert (I : In (XReset w sid) (t1 ++ XReset w sid :: t2)) by (apply in_app_iff; right; left; reflexivity).
  pose proof (proj2 (flags_run _ _ R0 w sid) I) as F. inversion S0; subst. congruence.
Qed.

(** ** Checking a concrete execution by computation *)
Definition xnext (s : ist) (e : xev) : ist :=
  match e with
  | XSay who sid txt _ _ => Ist (at_lane (x_txt s) who sid (x_txt s who sid ++ txt)) (x_come s) (x_took s) (x_fin s) (x_reset s) (x_stop s) (x_live s)
  | XArrive w sid m => Ist (x_txt s) (at_lane (x_come s) w sid (x_come s w sid + m)) (x_took s) (x_fin s) (x_reset s) (x_stop s) (x_live s)
  | XRead who sid txt _ => Ist (x_txt s) (x_come s) (at_lane (x_took s) (opposite who) sid (x_took s (opposite who) sid + length txt)) (x_fin s) (x_reset s) (x_stop s) (x_live s)
  | XDec _ _ _ => s
  | XFin who sid => Ist (x_txt s) (x_come s) (x_took s) (at_lane (x_fin s) who sid true) (x_reset s) (x_stop s) (x_live s)
  | XReset who sid => Ist (x_txt s) (x_come s) (x_took s) (x_fin s) (at_lane (x_reset s) who sid true) (x_stop s) (x_live s)
  | XStop who sid => Ist (x_txt s) (x_come s) (x_took s) (x_fin s) (x_reset s) (at_lane (x_stop s) (opposite who) sid true) (x_live s)
  | XRefuse who _ | XLeave who => Ist (x_txt s) (x_come s) (x_took s) (x_fin s) (x_reset s) (x_stop s) (at_side (x_live s) who false)
  end.
Definition xok (s : ist) (e : xev) : bool :=
  match e with
  | XSay who sid _ _ _ => x_live s who && negb (x_fin s who sid) && negb (x_reset s who sid)
  | XArrive w sid m => negb (x_reset s w sid) && (0 <? m) && (x_come s w sid + m <=? length (x_txt s w sid))
  | XRead who sid txt _ => x_live s who && negb (x_stop s (opposite who) sid) &&
      (x_took s (opposite who) sid + length txt <=? x_come s (opposite who) sid) &&
      bytes_eqb (firstn (length txt) (skipn (x_took s (opposite who) sid) (x_txt s (opposite who) sid))) txt
  | XDec who _ _ | XStop who _ | XRefuse who _ | XLeave who => x_live s who
  | XFin who sid => x_live s who && negb (x_fin s who sid) && negb (x_reset s who sid)
  | XReset who sid => x_live s who && negb (x_reset s who sid)
  end.
Lemma xok_step s e : xok s e = true -> XStep s e (xnext s e).
Proof.
  destruct e; cbn [xok xnext]; intros H; repeat rewrite andb_true_iff in H; rewrite ?negb_true_iff, ?Nat.ltb_lt, ?Nat.leb_le, ?bytes_eqb_eq in H;
    constructor; tauto.
Qed.
Fixpoint xgo (s : ist) (l : list xev) : option ist :=
  match l with [] => Some s | e :: r => if xok s e then xgo (xnext s e) r else None end.
Lemma xgo_run l : forall t s s', XRun t s -> xgo s l = Some s' -> XRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s s' R G; cbn in G.
  - injection G as <-. rewrite app_nil_r. exact R.
  - destruct (xok s e) eqn:K; [|discriminate]. replace (t ++ e :: l) with ((t ++ [e]) ++ l) by (rewrite <- app_assoc; reflexivity).
    apply (IH _ (xnext s e)); [|exact G]. exact (XR_step _ _ _ _ R (xok_step _ _ K)).
Qed.
Corollary xgo_ok l s : xgo ist0 l = Some s -> XRun l s.
Proof. intros G. exact (xgo_run l [] ist0 s XR_here G). Qed.
