(** * HFX140 to HFX142 (file HXMade3Put): responses made where one says, on
      any HTTP/3 connection

    [HXMade3.any_labels] makes every response before anything has happened,
    so that none it makes for a request is grounded.  Here the place of the
    making is chosen.

    - [placed]: on any execution of [HFXH3End.CRun], with the responses
      [plan k] made when [k] events have happened.  The frames are held to
      be of any of those made by then;
    - [grounded_iff]: with frames held to be of one response as one likes
      ([g]), and each response made for what one likes ([h]), there is a
      grounded execution over a connection exactly when each frame is
      written after something of the request its response is for was read
      ([Heard_first]).  Each response is made just before its first frame:
      [grounded_run].  To make it earlier gives no more executions that are
      grounded;
    - [grounded_lanes]: one response for each stream, for the request on
      stream [f i];
    - [grounded_blind]: so where the server had read of the requests on two
      streams when it wrote a frame, the frame is of a response made for
      the one or for the other, or for none, on the same connection event
      for event, and all three are grounded; [grounded_no_wire_source]: that
      the responses are grounded does not make their sources a property of
      the events of the connection.

    As in [HXMade3], a source is what the act names; nothing is said of the
    server deciding by it, nor of what the RFC allows. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFXH3Free HFXBackH3.
From FvHttp Require Export HXMade3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** The server writes a frame of a message on request stream [i], when [c1]
    has happened. *)
Definition Writes (c c1 : list cev) (i : nat) : Prop := exists txt u fs c2, c = c1 ++ CX (XSay AtServer i txt u fs) :: c2 /\ on_request i = true /\ message_frame u = true.
Lemma writes_app c c1 i c' : Writes c c1 i -> Writes (c ++ c') c1 i.
Proof. intros (txt & u & fs & c2 & -> & H). exists txt, u, fs, (c2 ++ c'). split; [now rewrite <- app_assoc|exact H]. Qed.
Lemma carries_is e : carries e = true -> exists i txt u fs, e = CX (XSay AtServer i txt u fs) /\ on_request i = true /\ message_frame u = true.
Proof. destruct e as [e|w i|w i]; try discriminate. destruct e as [w i txt u fs| | | | | | | |]; try discriminate. destruct w; [discriminate|]. intros H. apply andb_true_iff in H as [A B]. exists i, txt, u, fs. auto. Qed.
Lemma say_live s i txt u fs s' : CStep s (CX (XSay AtServer i txt u fs)) s' -> x_live s AtServer = true.
Proof. intros S. inversion S as [e s1 X| |]; subst. now inversion X. Qed.
Lemma makes_run ss : forall t s, MRun t s -> (ss <> [] -> x_live s AtServer = true) -> (forall src, In src ss -> Named src) -> MRun (t ++ map MMake ss) s.
Proof.
  induction ss as [|src ss IH]; intros t s R L N; cbn [map]; [now rewrite app_nil_r|]. assert (Q : x_live s AtServer = true) by (apply L; discriminate).
  change (MMake src :: map MMake ss) with ([MMake src] ++ map MMake ss). rewrite app_assoc. apply IH; [constructor; [exact R|exact Q|apply N; now left]|auto|intros x I; apply N; now right].
Qed.
(** The frames of an execution with one more event. *)
Lemma frame_last t x i a n : Frame_of (t ++ [x]) i a n -> Frame_of t i a n \/ exists txt u fs, x = MPut n (CX (XSay AtServer i txt u fs)) /\ at_octet i (under t) = a.
Proof.
  intros (t1 & txt & u & fs & t2 & E & A). destruct t2 as [|y t2 _] using rev_ind.
  - apply app_inj_tail in E as [-> ->]. right. eauto.
  - rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. left. exists t1, txt, u, fs, t2. auto.
Qed.
Lemma frame_makes ss i a n : forall t, Frame_of (t ++ map MMake ss) i a n -> Frame_of t i a n.
Proof.
  induction ss as [|src ss IH]; intros t F; cbn [map] in F; [now rewrite app_nil_r in F|]. change (MMake src :: map MMake ss) with ([MMake src] ++ map MMake ss) in F. rewrite app_assoc in F.
  apply IH, frame_last in F as [F|(txt & u & fs & X & _)]; [exact F|discriminate X].
Qed.
Lemma make_last t x t1 src t2 : t ++ [x] = t1 ++ MMake src :: t2 -> (t1 = t /\ x = MMake src) \/ exists t3, t = t1 ++ MMake src :: t3.
Proof.
  destruct t2 as [|y t2 _] using rev_ind; intros E; [apply app_inj_tail in E as [-> ->]; auto|]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. eauto.
Qed.

(** ** Made at the places chosen (HFX140) *)
Section Placed.
Variables (plan : nat -> list (option nat)) (g : nat -> nat -> nat).
(** The responses made while no more than [k] events have happened. *)
Definition made_by (k : nat) : list (option nat) := flat_map plan (seq 0 (S k)).
Lemma made_by_S k : made_by (S k) = made_by k ++ plan (S k).
Proof. unfold made_by. rewrite (seq_S (S k)), flat_map_app. cbn. now rewrite app_nil_r. Qed.
Theorem placed c s : CRun c s ->
  (forall k src, In src (plan k) -> Named src) ->
  (forall c1 c2 s1, c = c1 ++ c2 -> CRun c1 s1 -> plan (len c1) <> [] -> x_live s1 AtServer = true) ->
  (forall c1 i, Writes c c1 i -> g i (at_octet i c1) < len (made_by (len c1))) ->
  exists t, MRun t s /\ under t = c /\ makes t = made_by (len c) /\ (forall i a n, Frame_of t i a n -> n = g i a) /\
    forall t1 src t2, t = t1 ++ MMake src :: t2 -> In src (plan (len (under t1))) /\ exists c2, c = under t1 ++ c2.
Proof.
  intros R N L G. induction R as [|c s e s' R IH S].
  - exists (map MMake (plan 0)). split; [apply (makes_run _ [] ist0 MR_here); [intros Q; exact (L [] [] ist0 eq_refl CR_here Q)|exact (N 0)]|]. split; [apply under_makes|]. split; [rewrite makes_makes; unfold made_by; cbn; now rewrite app_nil_r|]. split.
    + intros i a n F. apply (frame_makes _ _ _ _ []) in F as (t1 & txt & u & fs & t2 & E & _). destruct t1; discriminate E.
    + intros t1 src t2 E. assert (U : under t1 = []) by (apply (f_equal under) in E; rewrite under_makes, under_app in E; symmetry in E; now apply app_eq_nil in E). rewrite U. split; [|now exists []].
      assert (I : In (MMake src) (map MMake (plan 0))) by (rewrite E; apply in_or_app; right; now left). apply in_map_iff in I as (x & X & I). now injection X as <-.
  - destruct IH as (t & M & U & K & F & P).
    { intros c1 c2 s1 -> R1. apply (L c1 (c2 ++ [e]) s1); [now rewrite <- app_assoc|exact R1]. }
    { intros c1 i W. apply G. now apply writes_app. }
    assert (Y : exists x, MRun (t ++ [x]) s' /\ under (t ++ [x]) = c ++ [e] /\ makes (t ++ [x]) = makes t /\ (forall i a n, Frame_of (t ++ [x]) i a n -> n = g i a) /\ forall src, x <> MMake src).
    { destruct (carries e) eqn:C.
      - destruct (carries_is _ C) as (i & txt & u & fs & -> & Rq & Mf). exists (MPut (g i (at_octet i c)) (CX (XSay AtServer i txt u fs))). split; [|split; [|split; [|split]]].
        + apply (MR_put _ _ _ _ _ M S C). rewrite K. apply G. exists txt, u, fs, []. auto.
        + rewrite under_app, U. reflexivity.
        + rewrite makes_app. apply app_nil_r.
        + intros i' a n Q. apply frame_last in Q as [Q|(txt' & u' & fs' & X & A)]; [now apply F|]. injection X as <- <- _ _ _. now rewrite <- A, U.
        + discriminate.
      - exists (MConn e). split; [exact (MR_conn _ _ _ _ M S C)|]. split; [rewrite under_app, U; reflexivity|]. split; [rewrite makes_app; apply app_nil_r|]. split; [|discriminate].
        intros i a n Q. apply frame_last in Q as [Q|(txt' & u' & fs' & X & _)]; [now apply F|discriminate X]. }
    destruct Y as (x & M' & U' & K' & F' & X'). assert (Ln : len (c ++ [e]) = 1 + len c) by (rewrite length_app; cbn; lia).
    exists ((t ++ [x]) ++ map MMake (plan (len (c ++ [e])))). split; [|split; [|split; [|split]]].
    + apply makes_run; [exact M'|intros Q; exact (L (c ++ [e]) [] s' (eq_sym (app_nil_r _)) (CR_step _ _ _ _ R S) Q)|apply N].
    + rewrite under_app, under_makes, app_nil_r. exact U'.
    + rewrite makes_app, makes_makes, K', K, Ln. symmetry. apply made_by_S.
    + intros i a n Q. apply frame_makes in Q. now apply F'.
    + assert (Z : forall ss t1 src t2, (t ++ [x]) ++ map MMake ss = t1 ++ MMake src :: t2 -> (exists t3, t = t1 ++ MMake src :: t3) \/ (In src ss /\ under t1 = c ++ [e])).
      { induction ss as [|y ss IHs] using rev_ind; intros t1 src t2 E.
        - cbn [map] in E. rewrite app_nil_r in E. apply make_last in E as [[_ E]|E]; [destruct (X' _ E)|auto].
        - rewrite map_app, app_assoc in E. apply make_last in E as [[-> E]|[t3 E]].
          + right. injection E as ->. split; [apply in_or_app; right; now left|]. rewrite under_app, under_makes, app_nil_r. exact U'.
          + destruct (IHs _ _ _ E) as [Q|[Q1 Q2]]; [auto|]. right. split; [apply in_or_app; now left|exact Q2]. }
      intros t1 src t2 E. destruct (Z _ _ _ _ E) as [[t3 Q]|[Q1 Q2]].
      * destruct (P _ _ _ Q) as [A (c2 & B)]. split; [exact A|]. exists (c2 ++ [e]). now rewrite app_assoc, <- B.
      * rewrite Q2. split; [exact Q1|]. exists []. now rewrite app_nil_r.
Qed.
End Placed.

(** ** Grounded executions (HFX141) *)
(** Each frame is written after something was read of the request that its
    response is for: that of stream [i] at octet [a] is of response
    [g i a], and response [m] is for [h m]. *)
Definition Heard_first (g : nat -> nat -> nat) (h : nat -> option nat) (c : list cev) : Prop := forall c1 i j, Writes c c1 i -> h (g i (at_octet i c1)) = Some j -> Heard_of j c1.
(** The responses of [t] are those of [g], each made for what [h] says. *)
Definition Grouped (g : nat -> nat -> nat) (h : nat -> option nat) (t : list mev) : Prop :=
  (forall i a n, Frame_of t i a n -> nth_error (makes t) n = Some (h (g i a))) /\
  forall i a n i' a' n', Frame_of t i a n -> Frame_of t i' a' n' -> (n = n' <-> g i a = g i' a').
Lemma index_of (l : list nat) m : In m l -> exists n, nth_error l n = Some m.
Proof. apply In_nth_error. Qed.
Theorem grounded_run c s g h : CRun c s -> (forall m, Named (h m)) -> Heard_first g h c -> exists t, MRun t s /\ under t = c /\ Grounded t /\ Grouped g h t.
Proof.
  intros R N H.
  assert (X : exists t ms, MRun t s /\ under t = c /\ Grounded t /\ NoDup ms /\ makes t = map h ms /\ forall i a n, Frame_of t i a n -> nth_error ms n = Some (g i a)).
  { induction R as [|c s e s' R IH S].
    - exists [], []. split; [constructor|]. split; [reflexivity|]. split; [intros [|? ?] j t2 E; discriminate E|]. split; [constructor|]. split; [reflexivity|]. intros i a n (t1 & txt & u & fs & t2 & E & _). destruct t1; discriminate E.
    - destruct IH as (t & ms & M & U & G & Nd & K & F). { intros c1 i j W. apply H. now apply writes_app. }
      destruct (carries e) eqn:C.
      + destruct (carries_is _ C) as (i & txt & u & fs & -> & Rq & Mf). set (m := g i (at_octet i c)). set (put := fun n => MPut n (CX (XSay AtServer i txt u fs))).
        assert (Put : forall t0 ms0 n, MRun t0 s -> under t0 = c -> Grounded t0 -> makes t0 = map h ms0 -> (forall i a n, Frame_of t0 i a n -> nth_error ms0 n = Some (g i a)) -> nth_error ms0 n = Some m ->
          MRun (t0 ++ [put n]) s' /\ under (t0 ++ [put n]) = c ++ [CX (XSay AtServer i txt u fs)] /\ Grounded (t0 ++ [put n]) /\ makes (t0 ++ [put n]) = map h ms0 /\ forall i a n', Frame_of (t0 ++ [put n]) i a n' -> nth_error ms0 n' = Some (g i a)).
        { intros t0 ms0 n M0 U0 G0 K0 F0 Nn. split; [|split; [|split; [|split]]].
          - apply (MR_put _ _ _ _ _ M0 S C). rewrite K0, length_map. apply nth_error_Some. congruence.
          - rewrite under_app, U0. reflexivity.
          - intros t1 j t2 E. apply make_last in E as [[_ E]|[t3 E]]; [discriminate E|exact (G0 _ _ _ E)].
          - rewrite makes_app, K0. apply app_nil_r.
          - intros i' a n' Q. apply frame_last in Q as [Q|(txt' & u' & fs' & Y & A)]; [now apply F0|]. injection Y as -> <- _ _ _. now rewrite <- A, U0. }
        destruct (in_dec Nat.eq_dec m ms) as [I|I].
        * destruct (index_of _ _ I) as [n Nn]. exists (t ++ [put n]), ms. destruct (Put t ms n M U G K F Nn) as (A1 & A2 & A3 & A4 & A5). auto 8.
        * exists ((t ++ [MMake (h m)]) ++ [put (len ms)]), (ms ++ [m]). destruct (Put (t ++ [MMake (h m)]) (ms ++ [m]) (len ms)) as (A1 & A2 & A3 & A4 & A5).
          -- constructor; [exact M|exact (say_live _ _ _ _ _ _ S)|apply N].
          -- rewrite under_app, U. apply app_nil_r.
          -- intros t1 j t2 E. apply make_last in E as [[-> E]|[t3 E]]; [|exact (G _ _ _ E)]. injection E as E. rewrite U. apply (H c i j); [|exact E]. exists txt, u, fs, []. auto.
          -- rewrite makes_app, K, map_app. reflexivity.
          -- intros i' a n Q. apply frame_last in Q as [Q|(txt' & u' & fs' & Y & _)]; [|discriminate Y]. exact (nth_kept _ _ _ _ (F _ _ _ Q)).
          -- rewrite nth_error_app2, Nat.sub_diag; [reflexivity|apply le_n].
          -- split; [exact A1|]. split; [exact A2|]. split; [exact A3|]. split; [|auto]. apply NoDup_app; [exact Nd|repeat constructor; intros []|]. intros x I1 [->|[]]. exact (I I1).
      + exists (t ++ [MConn e]), ms. split; [exact (MR_conn _ _ _ _ M S C)|]. split; [rewrite under_app, U; reflexivity|]. split; [|split; [exact Nd|split]].
        * intros t1 j t2 E. apply make_last in E as [[_ E]|[t3 E]]; [discriminate E|exact (G _ _ _ E)].
        * rewrite makes_app, K. apply app_nil_r.
        * intros i a n Q. apply frame_last in Q as [Q|(txt' & u' & fs' & Y & _)]; [now apply F|discriminate Y]. }
  destruct X as (t & ms & M & U & G & Nd & K & F). exists t. split; [exact M|]. split; [exact U|]. split; [exact G|]. split.
  - intros i a n Q. rewrite K, nth_error_map, (F _ _ _ Q). reflexivity.
  - intros i a n i' a' n' Q Q'. apply F in Q, Q'. split; [intros ->; congruence|]. intros E. rewrite E in Q. apply (proj1 (NoDup_nth_error ms) Nd); [apply nth_error_Some; congruence|congruence].
Qed.
(** Every frame that is written is one of the execution. *)
Lemma writes_put t s c1 i : MRun t s -> Writes (under t) c1 i -> exists n t1, Put_after t i (at_octet i c1) n t1 /\ under t1 = c1.
Proof.
  intros R (txt & u & fs & c2 & E & Rq & M). destruct (under_split _ _ _ _ E) as (t1 & x & t2 & -> & U & [->|[n ->]]).
  - pose proof (conn_in_run _ _ _ _ R) as C. change (on_request i && message_frame u = false) in C. rewrite Rq, M in C. discriminate C.
  - exists n, t1. split; [|exact U]. exists txt, u, fs, t2. now rewrite U.
Qed.
Theorem grounded_iff c s g h : CRun c s -> (forall m, Named (h m)) -> (Heard_first g h c <-> exists t, MRun t s /\ under t = c /\ Grounded t /\ Grouped g h t).
Proof.
  intros R N. split; [exact (grounded_run c s g h R N)|]. intros (t & M & U & G & S & _) c1 i j W E. rewrite <- U in W. destruct (writes_put _ _ _ _ M W) as (n & t1 & P & <-).
  apply (grounded_heard _ _ _ _ _ _ _ M G P). rewrite (S i _ n (ex_intro _ t1 P)). now rewrite E.
Qed.
(** One response on each stream, that on [i] made for [f i]. *)
Corollary grounded_lanes c s f : CRun c s -> (forall i, Named (f i)) -> (forall c1 i j, Writes c c1 i -> f i = Some j -> Heard_of j c1) ->
  exists t, MRun t s /\ under t = c /\ Grounded t /\ (forall i a src, Source_of t i a src -> src = f i) /\ forall i a n i' a' n', Frame_of t i a n -> Frame_of t i' a' n' -> (n = n' <-> i = i').
Proof.
  intros R N H. destruct (grounded_run c s (fun i _ => i) f R N H) as (t & M & U & G & S & Q). exists t. split; [exact M|]. split; [exact U|]. split; [exact G|]. split; [|exact Q]. intros i a src (n & F & E). rewrite (S _ _ _ F) in E. congruence.
Qed.

(** ** Grounded, and still not told by the connection (HFX142) *)
Lemma same_place c c1 c1' i : (forall x, In x (said AtServer i (xs c)) -> fst x <> []) -> Writes c c1 i -> Writes c c1' i -> at_octet i c1 = at_octet i c1' -> c1 = c1'.
Proof.
  intros Ne (txt & u & fs & c2 & E & _) (txt' & u' & fs' & c2' & E' & _) A.
  pose (e := fun t v w => MPut 0 (CX (XSay AtServer i t v w))).
  assert (P : forall l t v w r, c = l ++ CX (XSay AtServer i t v w) :: r -> Put_after (map (MPut 0) c) i (at_octet i l) 0 (map (MPut 0) l)).
  { intros l t v w r ->. exists t, v, w, (map (MPut 0) r). split; [now rewrite map_app|]. f_equal. clear. induction l as [|x l IH]; [reflexivity|exact (f_equal (cons x) IH)]. }
  pose proof (P _ _ _ _ _ E) as P1. pose proof (P _ _ _ _ _ E') as P2. rewrite <- A in P2.
  assert (U : under (map (MPut 0) c) = c) by (clear; induction c as [|x l IH]; [reflexivity|exact (f_equal (cons x) IH)]).
  destruct (one_frame (map (MPut 0) c) i _ 0 _ 0 _ ltac:(now rewrite U) P1 P2) as [_ Q]. apply (f_equal under) in Q.
  assert (V : forall l, under (map (MPut 0) l) = l) by (clear; induction l as [|x l IH]; [reflexivity|exact (f_equal (cons x) IH)]). now rewrite !V in Q.
Qed.
Theorem grounded_blind c s c1 i src : CRun c s -> (forall x, In x (said AtServer i (xs c)) -> fst x <> []) -> Writes c c1 i -> Named src -> (forall j, src = Some j -> Heard_of j c1) ->
  exists t, MRun t s /\ under t = c /\ Grounded t /\ Source_of t i (at_octet i c1) src.
Proof.
  intros R Ne W N H. pose (g := fun i' a => if (i' =? i) && (a =? at_octet i c1) then 1 else 0). pose (h := fun m => match m with 1 => src | _ => None end).
  destruct (grounded_run c s g h R) as (t & M & U & G & S & _).
  - intros [|[|m]]; [discriminate|exact N|discriminate].
  - intros c1' i' j W' E. unfold g in E. destruct (_ && _) eqn:B; [|discriminate E]. apply andb_true_iff in B as [B1 B2]. apply Nat.eqb_eq in B1 as ->. apply Nat.eqb_eq in B2. rewrite (same_place _ _ _ _ Ne W' W B2). exact (H j E).
  - exists t. split; [exact M|]. split; [exact U|]. split; [exact G|]. rewrite <- U in W. destruct (writes_put _ _ _ _ M W) as (n & t1 & P & _). exists n. split; [exists t1; exact P|]. rewrite (S _ _ _ (ex_intro _ t1 P)). unfold g. now rewrite !Nat.eqb_refl.
Qed.
Corollary grounded_no_wire_source c s c1 i j : CRun c s -> (forall x, In x (said AtServer i (xs c)) -> fst x <> []) -> Writes c c1 i -> on_request j = true -> Heard_of j c1 ->
  forall P : list cev -> nat -> nat -> Prop, ~ (forall t s i a, MRun t s -> Grounded t -> (P (under t) i a <-> Source_of t i a (Some j))).
Proof.
  intros R Ne W Rq Hj P H. destruct (grounded_blind c s c1 i (Some j) R Ne W) as (t & M & U & G & S); [now intros j' [= <-]|now intros j' [= <-]|].
  destruct (grounded_blind c s c1 i None R Ne W) as (t' & M' & U' & G' & S'); [discriminate|discriminate|].
  apply (H _ _ _ _ M G) in S. rewrite U, <- U' in S. apply (H _ _ _ _ M' G') in S. rewrite <- U' in Ne. discriminate (one_source _ _ _ _ _ Ne S S').
Qed.
