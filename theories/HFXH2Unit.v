(** * HF-X-IV, HFX32, HFX36 and HFX37 (file HFXH2Unit): one HTTP/2
      connection, by its streams

    An execution of the two ends of a connection at the level of what
    streams are made of: a field section, the content of a DATA frame, a
    RST_STREAM, a GOAWAY ([item]).  [HFXH2Wire] is the same with frames
    and octets under it; every execution there has its execution here.

    Each end keeps a book of the streams, and it is HF's
    ([HFH2State.book], [advance], [identifier]): the two books may differ
    as long as something is under way.  Late frames are HF's too: what
    comes on a stream that this end has reset is read and not kept
    (RFC 9113 §5.1, [HFH2AuditSession.DiscardLate]).

    Nothing asks that a message is finished: a stream may be reset, and an
    end may stop, at any time.  Settings, flow control, priority, the
    grammar of messages and pushed streams are left out; what is proved
    here holds of every execution, so of those that respect them too.

    - an item is known by who said it and its number there ([USay who n]);
      a stream by its identifier, which no two streams of a connection
      share ([opened_once]);
    - [read_said]: what is read is what was said, in the order in which it
      was said, whatever the streams;
    - [kept_front]: on one stream, what an end keeps is a beginning of
      what the other said there. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals.
From FvHttp Require HFH2Frames.
Import ListNotations.
Local Open Scope nat_scope.

Set Default Goal Selector "!".

Definition is_end (a b : endpoint) : bool := match a, b with Client, Client | Server, Server => true | _, _ => false end.
Lemma is_end_eq a b : is_end a b = true <-> a = b.
Proof. destruct a, b; cbn; split; congruence. Qed.
Lemma is_end_same a : is_end a a = true.
Proof. destruct a; reflexivity. Qed.
Lemma other_not a : is_end (other a) a = false /\ is_end a (other a) = false.
Proof. destruct a; auto. Qed.
Lemma other_other a : other (other a) = a.
Proof. destruct a; reflexivity. Qed.
Definition at_end {A : Type} (f : endpoint -> A) (who : endpoint) (x : A) : endpoint -> A := fun w => if is_end w who then x else f w.
Lemma at_here {A : Type} (f : endpoint -> A) who x : at_end f who x who = x.
Proof. unfold at_end. rewrite is_end_same. reflexivity. Qed.
Lemma at_there {A : Type} (f : endpoint -> A) who x w : is_end w who = false -> at_end f who x w = f w.
Proof. unfold at_end. intros ->. reflexivity. Qed.

(** ** What is said *)
Inductive item := Msg (e : HFH2Frames.unit_event) | Rst | Bye (g : notice).
Definition op_of (x : item) : option operation :=
  match x with
  | Msg (HFH2Frames.Fields (HFH2Frames.Headers fin) _) => Some (Headers fin)
  | Msg (HFH2Frames.Payload fin _ _) => Some (Data fin)
  | Rst => Some Reset
  | _ => None end.
Definition is_msg (x : item) : bool := match x with Msg _ => true | _ => false end.
(** It ends its direction of the stream (END_STREAM). *)
Definition fin_of (x : item) : bool := match op_of x with Some (Headers f) | Some (Data f) => f | _ => false end.

(** ** The ends *)
Record peer := Peer {
  p_book : book;                (* the streams, as this end sees them *)
  p_bye : option notice;        (* the last GOAWAY read *)
  p_rst : list nat;             (* the streams that it has reset *)
  p_says : bool;                (* it may still write *)
  p_hears : bool }.             (* it may still read *)
Definition peer0 := Peer blank None [] true true.
Record ust := Ust {
  u_end : endpoint -> peer;
  u_said : endpoint -> list (nat * item);       (* by this end, with the stream, in order *)
  u_read : endpoint -> nat }.                   (* how many of the other's items this end has read *)
Definition ust0 := Ust (fun _ => peer0) (fun _ => []) (fun _ => 0).

Inductive uev :=
| USay (who : endpoint) (n i : nat) (x : item)                  (* its n-th item, on stream i *)
| URead (who : endpoint) (n i : nat) (x : item) (kept : bool)   (* the other's n-th item *)
| UStop (who : endpoint)                                        (* it writes no more *)
| ULeave (who : endpoint).                                      (* it neither writes nor reads any more *)

(** [t] is the state of the stream after it. *)
Definition Moves (who : endpoint) (d : direction) (b : book) (i : nat) (x : item) (t : state) : Prop :=
  exists op, op_of x = Some op /\ advance who (view b i) d op = Some t /\ identifier who d b i t.
Definition moved (p : peer) (i : nat) (t : state) (rst : list nat) : peer := Peer (write (p_book p) i t) (p_bye p) rst (p_says p) (p_hears p).
Definition noted (p : peer) (g : notice) : peer := Peer (p_book p) (Some g) (p_rst p) (p_says p) (p_hears p).
Definition with_flags (p : peer) (says hears : bool) : peer := Peer (p_book p) (p_bye p) (p_rst p) says hears.
Definition now_ (s : ust) who p := at_end (u_end s) who p.
Definition say_ (s : ust) who i x p := Ust (now_ s who p) (at_end (u_said s) who (u_said s who ++ [(i, x)])) (u_read s).
Definition read_ (s : ust) who p := Ust (now_ s who p) (u_said s) (at_end (u_read s) who (S (u_read s who))).
Definition put_ (s : ust) who p := Ust (now_ s who p) (u_said s) (u_read s).

Inductive UStep (s : ust) : uev -> ust -> Prop :=
| US_say who i x t : p_says (u_end s who) = true -> Moves who Local (p_book (u_end s who)) i x t ->
    (view (p_book (u_end s who)) i = Idle -> open_allowed (p_bye (u_end s who))) ->
    UStep s (USay who (length (u_said s who)) i x) (say_ s who i x (moved (u_end s who) i t (match x with Rst => i :: p_rst (u_end s who) | _ => p_rst (u_end s who) end)))
| US_bye who g : p_says (u_end s who) = true -> UStep s (USay who (length (u_said s who)) 0 (Bye g)) (say_ s who 0 (Bye g) (u_end s who))
| US_read who i x t : p_hears (u_end s who) = true -> nth_error (u_said s (other who)) (u_read s who) = Some (i, x) -> Moves who Remote (p_book (u_end s who)) i x t ->
    UStep s (URead who (u_read s who) i x true) (read_ s who (moved (u_end s who) i t (p_rst (u_end s who))))
| US_late who i x : p_hears (u_end s who) = true -> nth_error (u_said s (other who)) (u_read s who) = Some (i, x) ->
    view (p_book (u_end s who)) i = Closed -> In i (p_rst (u_end s who)) /\ is_msg x = true \/ x = Rst ->
    UStep s (URead who (u_read s who) i x false) (read_ s who (u_end s who))
| US_told who g : p_hears (u_end s who) = true -> nth_error (u_said s (other who)) (u_read s who) = Some (0, Bye g) ->
    (0 <= last g <= limit_of (p_bye (u_end s who)))%Z ->
    UStep s (URead who (u_read s who) 0 (Bye g) true) (read_ s who (noted (u_end s who) g))
| US_stop who : p_says (u_end s who) = true -> UStep s (UStop who) (put_ s who (with_flags (u_end s who) false (p_hears (u_end s who))))
| US_leave who : p_hears (u_end s who) = true -> UStep s (ULeave who) (put_ s who (with_flags (u_end s who) false false)).

Inductive URun : list uev -> ust -> Prop :=
| UR_here : URun [] ust0
| UR_step t s e s' : URun t s -> UStep s e s' -> URun (t ++ [e]) s'.
(** From any state on. *)
Inductive UMore (s0 : ust) : list uev -> ust -> Prop :=
| UM_here : UMore s0 [] s0
| UM_step t s e s' : UMore s0 t s -> UStep s e s' -> UMore s0 (t ++ [e]) s'.
Lemma usnoc t : t = [] \/ exists t' (e : uev), t = t' ++ [e].
Proof. destruct t as [|x l] using rev_ind; [left; reflexivity|right; eauto]. Qed.
Lemma urun_last t e s' : URun (t ++ [e]) s' -> exists s, URun t s /\ UStep s e s'.
Proof. intros R. inversion R as [E|t0 s e0 s1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Theorem urun_split t t' s' : URun (t ++ t') s' <-> exists s, URun t s /\ UMore s t' s'.
Proof.
  revert s'. induction t' as [|e t' IH] using rev_ind; intros s'.
  - rewrite app_nil_r. split; [intros R; exists s'; split; [exact R|constructor]|]. intros (s & R & M). inversion M as [|t0 ? ? ? ? ? E]; [subst; exact R|destruct t0; discriminate E].
  - rewrite app_assoc. split.
    + intros R. apply urun_last in R as (s1 & R & S). apply IH in R as (s & R & M). exists s. split; [exact R|]. econstructor; eassumption.
    + intros (s & R & M). inversion M as [E|t0 s1 e0 s2 M0 S E]; [destruct t'; discriminate E|]. apply app_inj_tail in E as [-> ->]. econstructor; [apply IH; eauto|exact S].
Qed.
Lemma urun_prefix t t' s' : URun (t ++ t') s' -> exists s, URun t s.
Proof. intros R. apply urun_split in R as (s & R & _). eauto. Qed.
(** What a step keeps, every continuation keeps. *)
Lemma more_keeps (P : ust -> Prop) : (forall s e s', P s -> UStep s e s' -> P s') -> forall s t s', UMore s t s' -> P s -> P s'.
Proof. intros H s t s'. induction 1; eauto. Qed.
Lemma more_in (P : ust -> Prop) : (forall s e s', P s -> UStep s e s' -> P s') -> forall s t s' e, UMore s t s' -> P s -> In e t -> exists s1 s2, P s1 /\ UStep s1 e s2.
Proof.
  intros H s t s' e M Ps. induction M as [|t s1 e0 s2 M IH S]; [intros []|]. intros I. apply in_app_or in I as [I|[<-|[]]]; [auto|]. exists s1, s2. split; [exact (more_keeps P H _ _ _ M Ps)|exact S].
Qed.

(** ** The records *)
Definition says who := flat_map (fun e => match e with USay w _ i x => if is_end w who then [(i, x)] else [] | _ => [] end).
Definition hears who := flat_map (fun e => match e with URead w _ i x k => if is_end w who then [((i, x), k)] else [] | _ => [] end).
Definition keeps who (t : list uev) := map fst (filter snd (hears who t)).
Lemma says_app who t t' : says who (t ++ t') = says who t ++ says who t'. Proof. apply flat_map_app. Qed.
Lemma hears_app who t t' : hears who (t ++ t') = hears who t ++ hears who t'. Proof. apply flat_map_app. Qed.
Lemma keeps_app who t t' : keeps who (t ++ t') = keeps who t ++ keeps who t'.
Proof. unfold keeps. rewrite hears_app, filter_app, map_app. reflexivity. Qed.
Lemma firstn_snoc {A : Type} (l : list A) n x : nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof. revert n. induction l as [|y l IH]; intros [|n] N; try discriminate N; [injection N as ->; reflexivity|]. cbn [firstn app]. f_equal. apply IH. exact N. Qed.
Theorem read_said t s who : URun t s -> says who t = u_said s who /\ length (hears who t) = u_read s who /\ map fst (hears who t) = firstn (u_read s who) (u_said s (other who)) /\ u_read s who <= length (u_said s (other who)).
Proof.
  induction 1 as [|t s e s' R (A & B & C & D) St]; [repeat split; auto|]. rewrite says_app, hears_app, length_app, map_app, A, B, C.
  assert (Q : forall w i x k, nth_error (u_said s (other w)) (u_read s w) = Some (i, x) -> firstn (u_read s who) (u_said s (other who)) ++ map fst (hears who [URead w (u_read s w) i x k]) = firstn (at_end (u_read s) w (S (u_read s w)) who) (u_said s (other who)) /\
    u_read s who + length (hears who [URead w (u_read s w) i x k]) = at_end (u_read s) w (S (u_read s w)) who /\ at_end (u_read s) w (S (u_read s w)) who <= length (u_said s (other who))).
  { intros w i x k N. cbn [hears flat_map app]. unfold at_end. destruct (is_end who w) eqn:E.
    - apply is_end_eq in E as <-. rewrite is_end_same. cbn [app map fst length]. rewrite (firstn_snoc _ _ _ N). split; [reflexivity|]. split; [lia|]. apply nth_error_Some. congruence.
    - assert (E' : is_end w who = false) by (destruct w, who; cbn in *; congruence). rewrite E'. cbn [app map length]. rewrite app_nil_r. split; [reflexivity|]. split; [lia|exact D]. }
  assert (W : forall w i x, u_said s who ++ says who [USay w (length (u_said s w)) i x] = at_end (u_said s) w (u_said s w ++ [(i, x)]) who /\
     firstn (u_read s who) (u_said s (other who)) = firstn (u_read s who) (at_end (u_said s) w (u_said s w ++ [(i, x)]) (other who)) /\ u_read s who <= length (at_end (u_said s) w (u_said s w ++ [(i, x)]) (other who))).
  { intros w i x. cbn [says flat_map app]. split.
    - unfold at_end. destruct (is_end who w) eqn:E; [apply is_end_eq in E as <-; rewrite is_end_same; reflexivity|]. assert (E' : is_end w who = false) by (destruct w, who; cbn in *; congruence). rewrite E', app_nil_r. reflexivity.
    - unfold at_end. destruct (is_end (other who) w) eqn:E; [|auto]. apply is_end_eq in E as <-. rewrite firstn_app, length_app. replace (u_read s who - length (u_said s (other who))) with 0 by lia. cbn [firstn]. rewrite app_nil_r. split; [reflexivity|lia]. }
  destruct St as [w i x t0 P M O|w g P|w i x t0 P N M|w i x P N V O|w g P N L|w P|w P]; cbn [u_said u_read say_ read_ put_ u_end].
  1: destruct (W w i x) as (W1 & W2 & W3). 2: destruct (W w 0 (Bye g)) as (W1 & W2 & W3).
  1,2: cbn [hears flat_map app map length]; rewrite ?app_nil_r, Nat.add_0_r; repeat split; [exact W1|exact W2|exact W3].
  1-3: match goal with |- context [URead ?w _ ?i ?x ?k] => destruct (Q w i x k ltac:(eassumption)) as (Q1 & Q2 & Q3) end; cbn [says flat_map app]; rewrite app_nil_r; repeat split; [exact Q2|exact Q1|exact Q3].
  all: cbn [says hears flat_map app map length]; rewrite ?app_nil_r, Nat.add_0_r; auto.
Qed.
Lemma say_number t s who n i x t1 t2 : URun t s -> t = t1 ++ USay who n i x :: t2 -> n = length (says who t1).
Proof.
  intros R ->. change (t1 ++ USay who n i x :: t2) with (t1 ++ [USay who n i x] ++ t2) in R. rewrite app_assoc in R. apply urun_prefix in R as (s1 & R). apply urun_last in R as (s0 & R & S).
  rewrite (proj1 (read_said _ _ who R)). inversion S; reflexivity.
Qed.
Lemma read_number t s who n i x k t1 t2 : URun t s -> t = t1 ++ URead who n i x k :: t2 -> n = length (hears who t1) /\ nth_error (says (other who) t1) n = Some (i, x).
Proof.
  intros R ->. change (t1 ++ URead who n i x k :: t2) with (t1 ++ [URead who n i x k] ++ t2) in R. rewrite app_assoc in R. apply urun_prefix in R as (s1 & R). apply urun_last in R as (s0 & R & S).
  rewrite (proj1 (read_said _ _ (other who) R)), (proj1 (proj2 (read_said _ _ who R))). inversion S; subst; auto.
Qed.

(** ** The state of one stream *)
Definition sv (s : ust) who i := view (p_book (u_end s who)) i.
Lemma write_there b i t j : j <> i -> view (write b i t) j = view b j \/ view b j = Idle /\ view (write b i t) j = Closed.
Proof. intros N. cbn [view write]. rewrite (proj2 (Nat.eqb_neq _ _) N). destruct (_ && _ && _); [destruct (view b j); auto|auto]. Qed.
(** What an event does to one stream in the book of an end. *)
Inductive Turn (s : ust) (e : uev) (s' : ust) who i : Prop :=
| T_none : sv s' who i = sv s who i -> Turn s e s' who i
| T_skip : sv s who i = Idle -> sv s' who i = Closed -> Turn s e s' who i
| T_say n x op : e = USay who n i x -> op_of x = Some op -> advance who (sv s who i) Local op = Some (sv s' who i) -> Turn s e s' who i
| T_read n x op : e = URead who n i x true -> op_of x = Some op -> advance who (sv s who i) Remote op = Some (sv s' who i) -> Turn s e s' who i.
Theorem turns s e s' who i : UStep s e s' -> Turn s e s' who i.
Proof.
  intros S. destruct S as [w j x t P (op & O & A & I) _|w g P|w j x t P N (op & O & A & I)|w j x P N V L|w g P N L|w P|w P].
  1,3: destruct (is_end who w) eqn:E; [apply is_end_eq in E as <-|apply T_none; unfold sv; cbn [say_ read_ u_end now_]; unfold now_; rewrite (at_there _ _ _ _ E); reflexivity];
    destruct (Nat.eq_dec i j) as [->|Nj];
    [|destruct (write_there (p_book (u_end s who)) j t i Nj) as [H|[H1 H2]]; [apply T_none|apply T_skip; [exact H1|]]; unfold sv; cbn [say_ read_ u_end]; unfold now_; rewrite at_here; assumption].
  1: eapply T_say; [reflexivity|exact O|]. 2: eapply T_read; [reflexivity|exact O|].
  1,2: unfold sv; cbn [say_ read_ u_end]; unfold now_; rewrite at_here; cbn [moved p_book]; rewrite write_here; exact A.
  all: apply T_none; unfold sv; cbn [say_ read_ put_ u_end]; unfold now_, at_end; destruct (is_end who w) eqn:E; [apply is_end_eq in E as <-|]; reflexivity.
Qed.
Definition done_local st := match st with HalfLocal | Closed => True | _ => False end.
Definition done_remote st := match st with HalfRemote | Closed => True | _ => False end.
Ltac turn_cases H := destruct H as [H|H1 H2|nn xx oo EE OO H|nn xx oo EE OO H].
Lemma closed_step s e s' who i : UStep s e s' -> sv s who i = Closed -> sv s' who i = Closed.
Proof. intros S C. pose proof (turns _ _ _ who i S) as H. turn_cases H; try congruence; rewrite C in H; destruct xx as [[[f|id] fs|f cc zz|]| |gg]; try discriminate OO; injection OO as <-; discriminate H. Qed.
Lemma done_local_step s e s' who i : UStep s e s' -> done_local (sv s who i) -> done_local (sv s' who i).
Proof.
  intros S D. pose proof (turns _ _ _ who i S) as H. turn_cases H; [congruence|rewrite H2; exact I|..]; destruct (sv s who i); try destruct D; destruct xx as [[[f|id] fs|f cc zz|]| |gg]; try discriminate OO; injection OO as <-; try discriminate H;
    cbn [advance] in H; try (destruct (initiator _ _)); try discriminate H; injection H as <-; try exact I; try (destruct f; exact I).
Qed.
Lemma done_remote_step s e s' who i : UStep s e s' -> done_remote (sv s who i) -> done_remote (sv s' who i).
Proof.
  intros S D. pose proof (turns _ _ _ who i S) as H. turn_cases H; [congruence|rewrite H2; exact I|..]; destruct (sv s who i); try destruct D; destruct xx as [[[f|id] fs|f cc zz|]| |gg]; try discriminate OO; injection OO as <-; try discriminate H;
    cbn [advance] in H; try (destruct (initiator _ _)); try discriminate H; injection H as <-; try exact I; try (destruct f; exact I).
Qed.
Definition begun_ st := match st with Idle => False | _ => True end.
Lemma begun_step s e s' who i : UStep s e s' -> begun_ (sv s who i) -> begun_ (sv s' who i).
Proof.
  intros S D. pose proof (turns _ _ _ who i S) as H. turn_cases H; [congruence|rewrite H2; exact I|..]; destruct (sv s who i); try destruct D; destruct xx as [[[f|id] fs|f cc zz|]| |gg]; try discriminate OO; injection OO as <-; try discriminate H;
    cbn [advance] in H; try (destruct (initiator _ _)); try discriminate H; injection H as <-; try exact I; try (destruct f; exact I).
Qed.

(** ** What an end keeps of a stream *)
Definition on (i : nat) (l : list (nat * item)) := map snd (filter (fun p => (fst p =? i) && is_msg (snd p)) l).
Lemma on_app i a b : on i (a ++ b) = on i a ++ on i b.
Proof. unfold on. rewrite filter_app, map_app. reflexivity. Qed.
Definition Front {A : Type} (l m : list A) : Prop := exists r, m = l ++ r.
Theorem kept_front t s who i : URun t s -> Front (on i (keeps who t)) (on i (map fst (hears who t))) /\ (on i (keeps who t) = on i (map fst (hears who t)) \/ sv s who i = Closed).
Proof.
  induction 1 as [|t s e s' R ((r & E) & B) S]; [split; [exists []; reflexivity|left; reflexivity]|].
  rewrite keeps_app, hears_app, map_app, !on_app.
  assert (K : (on i (keeps who [e]) = on i (map fst (hears who [e]))) \/ sv s who i = Closed /\ on i (keeps who [e]) = []).
  { destruct e as [| w n j x [|]| |]; try (left; reflexivity); unfold keeps, hears; cbn [flat_map app]; destruct (is_end w who) eqn:W; try (left; reflexivity). apply is_end_eq in W as ->. cbn [filter snd map app fst].
    inversion S as [| | |w' j' x' P N V L Ex| | |]; subst. unfold on. cbn [filter fst snd]. destruct (j =? i) eqn:J; [|left; reflexivity]. apply Nat.eqb_eq in J as ->. right. split; [exact V|reflexivity]. }
  destruct B as [B|C].
  - rewrite <- B in *. destruct K as [->|[C ->]]; [split; [exists []; rewrite app_nil_r; reflexivity|left; reflexivity]|].
    split; [rewrite app_nil_r; eexists; reflexivity|right; exact (closed_step _ _ _ _ _ S C)].
  - split; [|right; exact (closed_step _ _ _ _ _ S C)]. assert (Z : on i (keeps who [e]) = []).
    { destruct K as [_|[_ Z]]; [|exact Z]. destruct e as [| w n j x [|]| |]; try reflexivity; unfold keeps, hears; cbn [flat_map app]; destruct (is_end w who) eqn:W; try reflexivity. apply is_end_eq in W as ->. cbn [filter snd map app fst]. unfold on. cbn [filter fst snd].
      destruct (Nat.eqb_spec j i) as [->|]; [|reflexivity]. destruct (is_msg x) eqn:Mx; [|reflexivity]. exfalso.
      inversion S as [| |w' j' x' t0 P N (op & O & A & _) Ex| |w' g P N L Ex| |]; subst; [|discriminate Mx]. unfold sv in C. rewrite C in A. destruct x as [[[f|id] fs|f cc zz|]| |gg]; try discriminate O; injection O as <-; discriminate A. }
    rewrite Z, app_nil_r, E, <- app_assoc. eexists; reflexivity.
Qed.

(** ** Streams are opened once *)
Definition opens (s : ust) (e : uev) who i : Prop := match e with USay w _ j _ | URead w _ j _ true => w = who /\ j = i /\ sv s who i = Idle | _ => False end.
Theorem opened_once t s t' s1 e1 s2 e2 who i : URun t s -> UStep s e1 s1 -> opens s e1 who i -> op_of (match e1 with USay _ _ _ x | URead _ _ _ x _ => x | _ => Rst end) <> None -> UMore s1 t' s2 -> ~ opens s2 e2 who i.
Proof.
  intros _ S O N M O2. assert (B : begun_ (sv s1 who i)).
  { destruct e1 as [w n j x|w n j x [|]| |]; try destruct O; destruct H0 as [-> I]; subst w; pose proof (turns _ _ _ who i S) as H; turn_cases H.
    all: try (rewrite H2; exact Logic.I). all: try (rewrite I in H; destruct xx as [[[f|id] fs|f cc zz|]| |gg]; try discriminate OO; injection OO as <-; cbn [advance] in H; try (destruct (initiator _ _)); try discriminate H; injection H as <-; first [exact Logic.I|destruct f; exact Logic.I]).
    all: exfalso; inversion S as [w' j' x' t0 P (op & Q & A & _) _ Ew|w' g P Ew|w' j' x' t0 P Nx (op & Q & A & _) Ew| |w' g P Nx L Ew| |]; subst; try (apply N; reflexivity); unfold sv in H, I; cbn [say_ read_ u_end] in H; unfold now_ in H; rewrite at_here in H; cbn [moved p_book] in H; rewrite write_here in H; rewrite I in *; subst t0; destruct x as [[[f|id] fs|f cc zz|]| |gg]; try discriminate Q; injection Q as <-; cbn [advance] in A; try (destruct (initiator _ _)); try discriminate A; injection A as A; first [discriminate A|destruct f; discriminate A]. }
  pose proof (more_keeps (fun s => begun_ (sv s who i)) (fun a e b H S => begun_step a e b who i S H) _ _ _ M B) as B2. cbv beta in B2.
  destruct e2 as [w n j x|w n j x [|]| |]; try destruct O2; destruct H0 as [_ I]; rewrite I in B2; exact B2.
Qed.
