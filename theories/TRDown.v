(** * SD-2.0-II: messages on the way down, and the life of an exchange (SD2-12 to SD2-15)

    The histories of [TRJoint] say which octets are put to an exchange and
    not in which message.  So they cannot tell an octet given twice within
    one response from a second response.  Here the gateway's commitments
    are put on record too: it opens a message to an exchange, interim or
    final, closes it, gives the exchange up, or leaves HTTP on it.

    - [Living]: every exchange goes through its life: any number of
      interim messages, at most one final one, and nothing after it is
      over; octets are put to it only within a message.
    - [living_stays]: an exchange that has left its life does not come
      back.  [one_final], [nothing_after]: what it excludes.
    - [Sourced]: a message made of a response read is made of the response
      to its own request, and a final one of a final one.
    - [Core2]: the core with [Living] and [Sourced] where [TRCore.Core]
      has [OnceGiven] and [KindTold].
    - [named_enough]: where every message names the response that the
      gateway settled on, two parts of [Core2] follow from the others. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Inductive sub :=
| Open (i : nat) (last : bool) (src : option (nat * nat))  (* a message begins; [last]: a final one *)
| Close (i : nat)                                          (* the message is whole *)
| Abort (i : nat)                                          (* the exchange is given up *)
| Tunnel (i : nat).                                        (* the exchange has left HTTP *)
Definition sub_to (s : sub) : nat := match s with Open i _ _ | Close i | Abort i | Tunnel i => i end.
Inductive item := Do (x : turn) | Sub (s : sub).
Definition tale := list item.
Definition base (d : tale) : hist := flat_map (fun x => match x with Do t => [t] | Sub _ => [] end) d.
Lemma base_app d d' : base (d ++ d') = base d ++ base d'.
Proof. apply flat_map_app. Qed.

(** A history in which nothing is said to anybody. *)
Definition told (h : hist) : tale := map Do h.
Lemma base_told h : base (told h) = h.
Proof. unfold base, told. induction h as [|x h IH]; [reflexivity|]. cbn. now rewrite IH. Qed.

(** ** The life of an exchange on the way down *)
Inductive phase := Ready | Sending (last : bool) | Finished | Stopped | Tunnelled.
Definition puts (i : nat) (x : turn) : bool := existsb (fun a => match a with Copy j _ _ _ | Fresh j _ => j =? i | _ => false end) (tn_acts x).
Definition moves (p : phase) (s : sub) : option phase := match s, p with
  | Open _ l _, Ready => Some (Sending l)
  | Close _, Sending l => Some (if l then Finished else Ready)
  | Abort _, (Ready | Sending _) => Some Stopped
  | Tunnel _, Ready => Some Tunnelled
  | _, _ => None end.
Definition next (i : nat) (o : option phase) (x : item) : option phase := match o with None => None | Some p => match x with
  | Do t => if puts i t then match p with Sending _ | Tunnelled => Some p | _ => None end else Some p
  | Sub s => if sub_to s =? i then moves p s else Some p end end.
Definition phase_of (i : nat) (d : tale) : option phase := fold_left (next i) d (Some Ready).
Definition Living (d : tale) : Prop := forall i, phase_of i d <> None.
Lemma phase_app i d d' : phase_of i (d ++ d') = fold_left (next i) d' (phase_of i d).
Proof. unfold phase_of. apply fold_left_app. Qed.
Lemma none_on i d : fold_left (next i) d None = None.
Proof. induction d as [|x d IH]; [reflexivity|exact IH]. Qed.
Theorem living_prefix d d' : Living (d ++ d') -> Living d.
Proof. intros L i E. apply (L i). rewrite phase_app, E. apply none_on. Qed.
Theorem living_stays d d' : ~ Living d -> ~ Living (d ++ d').
Proof. intros N L. exact (N (living_prefix _ _ L)). Qed.

(** What a phase leaves open. *)
Definition late (p : phase) : Prop := p = Sending true \/ p = Finished \/ p = Stopped.
Definition over (p : phase) : Prop := p = Finished \/ p = Stopped.
Lemma late_next i p x p' : late p -> next i (Some p) x = Some p' -> late p'.
Proof.
  unfold late, next. destruct x as [t|s]; [destruct (puts i t)|destruct (sub_to s =? i); [destruct s|]]; intros [->|[->| ->]]; cbn; intros E; try discriminate E; injection E as <-; auto.
Qed.
Lemma over_next i p x p' : over p -> next i (Some p) x = Some p' -> p' = p /\ match x with Do t => puts i t = false | Sub s => sub_to s <> i end.
Proof.
  unfold over, next. destruct x as [t|s]; [destruct (puts i t) eqn:Q|destruct (Nat.eqb_spec (sub_to s) i) as [Q|Q]; [destruct s|]]; intros [->| ->]; cbn; intros E; try discriminate E; injection E as <-; auto.
Qed.
Lemma late_on i d : forall p p', late p -> fold_left (next i) d (Some p) = Some p' -> late p' /\ forall l src, ~ In (Sub (Open i l src)) d.
Proof.
  induction d as [|x d IH]; intros p p' L E; [injection E as <-; split; [exact L|intros l src []]|]. cbn [fold_left] in E. destruct (next i (Some p) x) as [q|] eqn:N; [|rewrite none_on in E; discriminate E].
  destruct (IH _ _ (late_next _ _ _ _ L N) E) as [L' O]. split; [exact L'|]. intros l src [->|I]; [|exact (O _ _ I)]. cbn [next sub_to] in N. rewrite Nat.eqb_refl in N. destruct L as [->|[->| ->]]; discriminate N.
Qed.
Lemma living_at d a b : Living d -> d = a ++ b -> forall i, exists p p', phase_of i a = Some p /\ fold_left (next i) b (Some p) = Some p'.
Proof.
  intros L -> i. pose proof (L i) as N. rewrite phase_app in N. destruct (phase_of i a) as [p|]; [|now rewrite none_on in N]. destruct (fold_left (next i) b (Some p)) as [p'|] eqn:E; [|now destruct N]. exists p, p'. auto.
Qed.
(** Once a final message is begun, no other message is. *)
Theorem one_final d a b i src : Living d -> d = a ++ Sub (Open i true src) :: b -> forall l src', ~ In (Sub (Open i l src')) b.
Proof.
  intros L E. destruct (living_at _ _ _ L E i) as (p & p' & _ & F). cbn [fold_left next sub_to] in F. rewrite Nat.eqb_refl in F. destruct p; cbn [moves] in F; try (rewrite none_on in F; discriminate F). exact (proj2 (late_on _ _ _ _ (or_introl eq_refl) F)).
Qed.
(** Once an exchange is over, nothing more is put to it or said of it. *)
Lemma over_on i d : forall p p', over p -> fold_left (next i) d (Some p) = Some p' -> (forall t, In (Do t) d -> puts i t = false) /\ forall s, In (Sub s) d -> sub_to s <> i.
Proof.
  induction d as [|x d IH]; intros p p' O E; [split; intros ? []|]. cbn [fold_left] in E. destruct (next i (Some p) x) as [q|] eqn:N; [|rewrite none_on in E; discriminate E]. destruct (over_next _ _ _ _ O N) as [-> Q]. destruct (IH _ _ O E) as [I1 I2].
  split; intros z [->|I]; auto.
Qed.
Theorem nothing_after d a b i p : Living d -> d = a ++ b -> phase_of i a = Some p -> over p -> (forall t, In (Do t) b -> puts i t = false) /\ forall s, In (Sub s) b -> sub_to s <> i.
Proof. intros L E Q O. destruct (living_at _ _ _ L E i) as (p1 & p' & E1 & F). rewrite Q in E1. injection E1 as <-. exact (over_on _ _ _ _ O F). Qed.
(** An interim message, given whole, leaves the exchange as it was. *)
Theorem interim_free i d src : phase_of i d = Some Ready -> phase_of i (d ++ [Sub (Open i false src); Sub (Close i)]) = Some Ready.
Proof. intros E. rewrite phase_app, E. cbn [fold_left next sub_to]. rewrite Nat.eqb_refl. cbn [moves next sub_to]. now rewrite Nat.eqb_refl. Qed.

(** ** What a message is made of *)
(** What a message says of its source is what the gateway settled on. *)
Definition Truthful (d : tale) : Prop := exists s, account (base d) = Some s /\ forall i l c k, In (Sub (Open i l (Some (c, k)))) d -> In (Use i c k) (st_log s).
Definition Made (s : state) (h : hist) (i : nat) (l : bool) (c k : nat) : Prop := exists y, nth_error (reads_in (wire c h)) k = Some y /\ nth_error (sent_ids c (st_log s)) (rd_owner y) = Some i /\ (l = true -> rd_final y = true).
Definition Sourced (d : tale) : Prop := exists s, account (base d) = Some s /\ forall i l c k, In (Sub (Open i l (Some (c, k)))) d -> Made s (base d) i l c k.
Definition RealTale (d : tale) : Prop := Real (base d) /\ Truthful d.

Record Core2 (d : tale) : Prop := {
  c2_boundary : Boundary (base d); c2_sent : Delivered (base d); c2_link : TransactionLink (base d); c2_living : Living d; c2_sourced : Sourced d;
  c2_switch : forall c, ~ BadSwitch (wire c (base d)); c2_hop : HopRight (base d); c2_ends : EndGrounded (base d) }.
(** What the old core has besides. *)
Theorem core_core2 d : Core (base d) -> Living d -> Sourced d -> Core2 d.
Proof. intros [B J L O K W H E] Lv S. constructor; assumption. Qed.
Theorem core2_core d : Core2 d -> OnceGiven (base d) -> KindTold (base d) -> Core (base d).
Proof. intros [B J L Lv S W H E] O K. constructor; assumption. Qed.

(** ** Where every message names its source *)
Definition Named (d : tale) : Prop := exists s, account (base d) = Some s /\ forall i c k, In (Use i c k) (st_log s) -> In (Place i) (st_log s) -> exists l, In (Sub (Open i l (Some (c, k)))) d.
Theorem named_enough d : RealTale d -> Named d -> HopRight (base d) -> Sourced d -> Delivered (base d) /\ TransactionLink (base d).
Proof.
  intros ((s & A) & _) (s1 & E1 & Nm) (s2 & E2 & An) (s3 & E3 & Sr). pose proof (actual_account _ _ A) as Q. rewrite Q in E1, E2, E3. injection E1 as <-. injection E2 as <-. injection E3 as <-. pose proof (account_run _ _ A) as R. split; exists s; (split; [exact Q|]).
  - intros i B I. destruct (pt_from _ (put_run _ R) _ _ I) as (c & k & a & b & y & U & Hd & Ly & Bk). destruct (Nm _ _ _ U (pt_place _ (put_run _ R) _ _ I)) as (l & J). destruct (Sr _ _ _ _ J) as (z & N & O & _).
    pose proof (span_there _ _ _ _ _ A N) as Sp. rewrite Hd in Sp. injection Sp as -> ->. destruct (An _ _ _ _ _ N Ly Bk) as [Ne Al]. split; [exact Ne|]. intros q Iq. exact (Al _ _ Iq O).
  - intros v I. pose proof (conversions_real _ _ _ A I) as Sv. unfold Linked, Source in *. destruct (cv_key v) as [c k]. destruct Sv as (F & _). apply look_nat, in_used in F. intros P. destruct (Nm _ _ _ F P) as (l & J). destruct (Sr _ _ _ _ J) as (z & N & O & _). eauto.
Qed.

(** ** What is wrong stays wrong *)
(** A message that names a response comes after that response was read. *)
Definition Timely (d : tale) : Prop := forall a b i l c k, d = a ++ Sub (Open i l (Some (c, k))) :: b -> exists y q, nth_error (reads_in (wire c (base a))) k = Some y /\ request_at (wire c (base a)) (rd_owner y) q.
Theorem sourced_prefix d d' : Real (base (d ++ d')) -> Timely d -> Sourced (d ++ d') -> Sourced d.
Proof.
  intros (s' & A') T (s1 & E1 & Sr). rewrite (actual_account _ _ A') in E1. injection E1 as <-. rewrite base_app in A'. destruct (actual_prefix _ _ _ A') as (s & A & P). destruct (play_grows _ _ _ _ P) as ((z & Z) & _).
  exists s. split; [exact (actual_account _ _ A)|]. intros i l c k I. destruct (Sr i l c k (in_or_app _ _ _ (or_introl I))) as (y & N & O & F).
  apply in_split in I as (a & b & E). destruct (T _ _ _ _ _ _ E) as (y' & q & N' & Rq). assert (W : wire c (base d) = wire c (base a) ++ wire c (base b)) by (rewrite E, base_app, wire_app; reflexivity).
  assert (Nd : nth_error (reads_in (wire c (base d))) k = Some y') by (rewrite W; unfold reads_in in *; rewrite flat_map_app, nth_error_app1 by (apply nth_error_Some; now rewrite N'); exact N').
  assert (Rd : request_at (wire c (base d)) (rd_owner y') q) by (rewrite W; now apply request_stays).
  rewrite base_app, wire_app in N. unfold reads_in in N. rewrite flat_map_app, nth_error_app1 in N by (apply nth_error_Some; unfold reads_in in Nd; now rewrite Nd). unfold reads_in in Nd. rewrite Nd in N. injection N as ->. exists y. split; [exact Nd|]. split; [|exact F].
  assert (Lt : rd_owner y < len (sent_ids c (st_log s))). { rewrite (ids_begun _ _ _ A). unfold request_at in Rd. rewrite nth_error_map in Rd. apply nth_error_Some. intros X. rewrite X in Rd. discriminate Rd. }
  rewrite Z in O. unfold sent_ids in *. rewrite flat_map_app, nth_error_app1 in O by exact Lt. exact O.
Qed.
Theorem core2_prefix d d' : Real (base (d ++ d')) -> Timely d -> Core2 (d ++ d') -> Core2 d.
Proof.
  intros R T [B J L Lv S W H E]. pose proof R as (s' & A'). rewrite base_app in A', B, J, L, W, H, E. constructor.
  - exact (boundary_prefix _ _ _ A' B).
  - exact (delivered_prefix _ _ _ A' J).
  - exact (link_prefix _ _ _ A' L).
  - exact (living_prefix _ _ Lv).
  - exact (sourced_prefix _ _ R T S).
  - intros c X. apply (W c). rewrite wire_app. now apply bad_switch_stays.
  - exact (hop_right_prefix _ _ _ A' H).
  - exact (grounded_prefix _ _ E).
Qed.
Theorem core2_stays d d' : Real (base (d ++ d')) -> Timely d -> ~ Core2 d -> ~ Core2 (d ++ d').
Proof. intros R T N C. exact (N (core2_prefix _ _ R T C)). Qed.
