(** * SD-2.0: grounds for whose a response is (SD2-F38)

    An intermediary that gives a response in hand for request [i] of its
    client's commits itself: this answers [i].  What it has to go by at that
    time is its own: which requests it had sent on that connection, what
    each was made of, and its own rule of which of them a response is taken
    to answer ([Takes]).

    - [Whose]: by those records the response in hand answers a request that
      was sent for [o].  [whose_more]: later events do not change that;
      [whose_one]: there is no more than one such [o].
    - [Grounds_o], [Justified_o]: whenever a response in hand is given, the
      records of that time say that it is for the very request it is given
      for.  It asks nothing of how far the response has been read.
    - [just_o_prefix], [unjust_o_stays]: what lacked its grounds lacks them
      whatever follows.
    - [Decided_o], [decided_grounds]: an implementation that decides before
      its giving is entered is to have its grounds when it decides.
    - [just_o_lasts]: with grounds, all that is written for that response
      later on is of the same origin, by the same records.
    - [asked_first]: where no response can be in sight before its request
      was sent ([Asked_first]), the intermediary knows at each giving of a
      response whose it is; the only thing left is whether it is given for
      that one.
    - [just_o_due], [just_o_step]: where the server did answer the request
      that the intermediary's rule names ([True_to]), a response given on grounds is
      due where it is given; so with both sides in order all is in step,
      and what must be known is known.
    - [step_just_o]: the other way about, for a response of which something
      was sent, where no response is in sight before its request and the
      rule names every request that was answered ([Told_by]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFXProxy HFXBack TRCommon TROrigin TRCross TRBack.
Import ListNotations.
Set Default Goal Selector "!".

Section Whose.
Variables (F : front) (B : back) (G : plan F B) (d0 : f_st F).
Local Abbreviation Run := (BRun G d0).
Variable Takes : list (b_ask B) -> b_rs B -> b_ask B -> Prop.
Record Takes_ok : Prop := {
  tk_more : forall l l' r a, Takes l r a -> Takes (l ++ l') r a;
  tk_one : forall l s r a a', BConn B l s -> Takes (asks_of B l) r a -> Takes (asks_of B l) r a' -> b_at B a = b_at B a' }.
Definition Asked_first : Prop := forall l s r, BConn B l s -> b_shows B l s r -> exists a, In a (asks_of B l) /\ Takes (asks_of B l) r a.
Hypothesis Tk : Takes_ok.
Hypothesis On : Once B.

Definition Whose (t : list (bev F B)) (h : taken B) (o : Origin nat) : Prop :=
  exists x, In x (sends_b t) /\ sn_conn x = tk_conn h /\ Takes (asks_of B (ups_b (tk_conn h) t)) (tk_rs h) (sn_ask x) /\ origin_b F B t (sn_src x) = Some o.
Lemma origin_more t t' src o : origin_b F B t src = Some o -> origin_b F B (t ++ t') src = Some o.
Proof.
  destruct src as [k|]; [|auto]. cbn. destruct (nth_error (holds_b t) k) as [iv|] eqn:N; [|discriminate]. destruct (records_stay F B t t') as (-> & _). now rewrite (nth_kept _ _ _ _ N).
Qed.
Theorem whose_more t t' h o : Whose t h o -> Whose (t ++ t') h o.
Proof.
  intros (x & I & C & T & O). destruct (records_stay F B t t') as (_ & _ & Es & _ & _ & Eu). exists x. rewrite Es, Eu. split; [apply in_or_app; auto|]. split; [exact C|]. split; [|exact (origin_more _ _ _ _ O)].
  unfold asks_of in *. rewrite asks_from_app. exact (tk_more Tk _ _ _ _ T).
Qed.
Theorem whose_one t s h o o' : Run t s -> Whose t h o -> Whose t h o' -> o = o'.
Proof.
  intros R (x & I & C & T & O) (y & J & D & U & P). destruct (up_part_all _ _ _ _ _ _ (tk_conn h) R) as (b & Cn). pose proof (tk_one Tk _ _ _ _ _ Cn T U) as E.
  rewrite (one_source _ _ _ _ _ _ _ _ On R I J ltac:(congruence) E) in O. congruence.
Qed.

(** ** At the time of giving *)
Definition Grounds_o (t1 : list (bev F B)) (x : f_rs F) (src : source) : Prop := forall h, hand_b F B t1 src = Some h -> Whose t1 h (ClientRequest (fst (f_at F x))).
Definition Justified_o (t : list (bev F B)) : Prop := forall t1 e srcs t2 x src, t = t1 ++ BGive e srcs :: t2 -> In (x, src) (combine (f_puts F e) srcs) -> Grounds_o t1 x src.
Theorem just_o_prefix t t' : Justified_o (t ++ t') -> Justified_o t.
Proof. intros J t1 e srcs t2 x src E I. refine (J t1 e srcs (t2 ++ t') x src _ I). rewrite E, <- app_assoc. reflexivity. Qed.
Theorem unjust_o_stays t t' : ~ Justified_o t -> ~ Justified_o (t ++ t').
Proof. intros N J. exact (N (just_o_prefix _ _ J)). Qed.
Lemma hand_more t t' src h : hand_b F B t src = Some h -> hand_b F B (t ++ t') src = Some h.
Proof. destruct src as [|k|k]; try discriminate. cbn. intros N. destruct (records_stay F B t t') as (_ & -> & _). exact (nth_kept _ _ _ _ N). Qed.
Lemma given_when t s x src h : Run t s -> In (x, src) (gives_b t) -> hand_b F B t src = Some h -> exists t1 e srcs t2, t = t1 ++ BGive e srcs :: t2 /\ In (x, src) (combine (f_puts F e) srcs) /\ hand_b F B t1 src = Some h.
Proof.
  intros R I H. apply In_nth_error in I as (n & N). destruct (give_before _ _ _ _ _ _ _ _ _ R N) as (t1 & e & srcs & t2 & E & I & Gv). exists t1, e, srcs, t2. split; [exact E|]. split; [exact I|].
  destruct src as [|k|k]; try discriminate H. destruct Gv as (h' & Nh & _). pose proof (hand_more t1 (BGive e srcs :: t2) (OfHand k) h' Nh) as Q. rewrite <- E in Q. cbn [hand_b] in *. congruence.
Qed.
(** An implementation may have decided earlier than its giving is entered here.
    The grounds are then those of the time when it decided, [t0]; with them
    it has grounds at the giving, and not the other way about. *)
Definition Decided_o (t0 : list (bev F B)) (x : f_rs F) (src : source) : Prop := exists h, hand_b F B t0 src = Some h /\ Whose t0 h (ClientRequest (fst (f_at F x))).
Theorem decided_grounds t0 t' x src : Decided_o t0 x src -> Grounds_o (t0 ++ t') x src.
Proof. intros (h & H & W) h' H'. pose proof (hand_more _ t' _ _ H) as E. rewrite E in H'. injection H' as <-. exact (whose_more _ _ _ _ W). Qed.
Theorem just_o_lasts t s x src h : Run t s -> Justified_o t -> In (x, src) (gives_b t) -> hand_b F B t src = Some h -> Whose t h (ClientRequest (fst (f_at F x))).
Proof. intros R J I H. destruct (given_when _ _ _ _ _ R I H) as (t1 & e & srcs & t2 & E & I1 & H1). rewrite E. apply whose_more. exact (J _ _ _ _ _ _ E I1 _ H1). Qed.

Lemma asked_whose t s k h : Run t s -> nth_error (picks_b t) k = Some h ->
  (forall l l' b b', BConn B l b -> b_shows B l b (tk_rs h) -> ups_b (tk_conn h) t = l ++ l' -> BConn B (l ++ l') b' -> exists a, In a (asks_of B l) /\ Takes (asks_of B l) (tk_rs h) a) -> exists o, Whose t h o.
Proof.
  intros R H A. destruct (pick_before _ _ _ _ _ _ _ _ R H) as (t1 & t2 & s1 & E & _ & R1 & b & Nb & S). destruct (up_part_all _ _ _ _ _ _ (tk_conn h) R) as (b' & Cn).
  assert (Eu : ups_b (tk_conn h) t = ups_b (tk_conn h) t1 ++ ups_b (tk_conn h) (BPick h :: t2)) by (rewrite E; apply flat_map_app). pose proof Cn as Cn'. rewrite Eu in Cn'.
  destruct (A _ _ _ _ (proj1 (up_part _ _ _ _ _ _ R1) _ _ Nb) S Eu Cn') as (a & I & T).
  rewrite <- (sends_asked _ _ _ _ _ _ _ R1) in I. apply in_map_iff in I as (x & <- & I). apply filter_In in I as [I C]. apply Nat.eqb_eq in C.
  assert (O : exists o, origin_b F B t1 (sn_src x) = Some o).
  { destruct (In_nth_error _ _ I) as (n & Nx). destruct (send_before _ _ _ _ _ _ _ _ R1 Nx) as (u & e & v & Ev & _ & _ & Ok). destruct (sn_src x) as [j|]; [|exists ProxyOwn; reflexivity]. destruct Ok as (i & w & Nh & _). exists (ClientRequest i). rewrite Ev. apply origin_more. cbn. now rewrite Nh. }
  destruct O as (o & O). exists o. rewrite E. apply whose_more. exists x. auto.
Qed.
Theorem asked_first t s src h : Asked_first -> Run t s -> hand_b F B t src = Some h -> exists o, Whose t h o.
Proof.
  intros A R H. destruct src as [|k|k]; try discriminate H. refine (asked_whose _ _ _ _ R H _). intros l l' b b' Cn S _ _. exact (A _ _ _ Cn S).
Qed.

(** ** What it has to do with being in step *)
Context {Ld Lu : Type}.
Variable Dn : list (f_ev F) -> @fact nat Ld -> Prop.
Variable Stood : list (f_ev F) -> f_rs F -> @spot Ld -> Prop.
Variable Asked : list (f_ev F) -> nat -> @spot Ld -> Prop.
Variable Qd : @spot Ld -> Prop.
Variable Up : list (b_ev B) -> @fact nat Lu -> Prop.
Variables (atq atp : b_loc B -> @spot Lu).
Variable Qu : @spot Lu -> Prop.
Hypothesis Dk : Down_ok F d0 Dn Stood Asked Qd.
Hypothesis Uk : Up_ok_ B Up atq Qu.
Local Abbreviation UpB t := (fun c => Up (ups_b c t)).
Local Abbreviation Its t h := (For_ (UpB t) (SentB F B atq t) (tk_conn h) (atp (b_from B (tk_rs h)))).
Definition True_to (t : list (bev F B)) : Prop := forall k h o, nth_error (picks_b t) k = Some h -> Whose t h o -> Its t h o.
(** A response that answers a request, on the server's part, was not in sight
    before that request was sent.  This is less than [Asked_first]: a
    response made for none may be in sight before.  [Good] is what is to be
    known of the connection. *)
Definition Due_asked (Good : list (b_ev B) -> Prop) : Prop := forall l l' s s' r q, BConn B l s -> BConn B (l ++ l') s' -> Good (l ++ l') -> b_shows B l s r -> Up (l ++ l') (Answers (atp (b_from B r)) q) ->
  exists a, In a (asks_of B l) /\ Takes (asks_of B l) r a.
Lemma first_due : Asked_first -> Due_asked (fun _ => True).
Proof. intros A l l' s s' r q C _ _ S _. exact (A _ _ _ C S). Qed.
Definition Told_by (t : list (bev F B)) : Prop := forall k h o, nth_error (picks_b t) k = Some h -> Its t h o -> Whose t h o.
Theorem just_o_due t s : Run t s -> True_to t -> Justified_o t -> Due_ (Dn (downs_b t)) (UpB t) (SentB F B atq t) (GivenB F B Stood atp t).
Proof.
  intros R Tr J m i c p q (x & src & I & _ & -> & E) _. destruct (hand_b F B t src) as [h|] eqn:H; [|discriminate E]. injection E as -> ->. pose proof (just_o_lasts _ _ _ _ _ R J I H) as W. destruct src as [|k|k]; try discriminate H. exact (Tr k _ _ H W).
Qed.
Theorem just_o_step t s : Run t s -> True_to t -> Justified_o t -> Core (Dn (downs_b t)) -> (forall c, Core (Up (ups_b c t))) ->
  InStepB F B Dn Stood Up atq atp t /\ Core (AllB F B Dn Stood Asked Up atq atp t) /\ Known (AllB F B Dn Stood Asked Up atq atp t).
Proof.
  intros R Tr J Cd Cu. assert (St : InStepB F B Dn Stood Up atq atp t) by (split; [exact Cd|]; split; [exact Cu|]; exact (just_o_due _ _ R Tr J)).
  split; [exact St|]. exact (proj1 (run_is _ _ G d0 _ _ _ _ _ _ _ _ Dk Uk _ _ R) St).
Qed.
Theorem step_just_o Good t s t1 e srcs t2 x src m q : Due_asked Good -> (forall c, Good (ups_b c t)) -> Run t s -> Told_by t -> InStepB F B Dn Stood Up atq atp t -> t = t1 ++ BGive e srcs :: t2 -> In (x, src) (combine (f_puts F e) srcs) ->
  Stood (downs_b t) x m -> Dn (downs_b t) (Answers m q) -> Grounds_o t1 x src.
Proof.
  intros A Gd R Tr (_ & _ & D) E I S An h H. assert (R1 : exists s1, Run t1 s1) by (rewrite E in R; exact (brun_prefix _ _ _ _ _ _ _ R)). destruct R1 as (s1 & R1).
  assert (H' : hand_b F B t src = Some h) by (rewrite E; exact (hand_more _ _ _ _ H)). assert (Ig : In (x, src) (gives_b t)). { rewrite E. destruct (records_stay F B t1 (BGive e srcs :: t2)) as (_ & _ & _ & -> & _). apply in_or_app. right. unfold gives_b. cbn [flat_map]. apply in_or_app. now left. }
  assert (It : Its t h (ClientRequest (fst (f_at F x)))). { refine (D m _ _ _ q _ An). exists x, src. rewrite H'. auto. }
  destruct src as [|k|k]; try discriminate H'. pose proof (Tr k _ _ H' It) as W'.
  assert (W0 : exists o, Whose t1 h o).
  { refine (asked_whose _ _ _ _ R1 H _). intros l l' b b' Cn Sh Eu _. destruct It as (q' & Aq & _). destruct (up_part_all _ _ _ _ _ _ (tk_conn h) R) as (b2 & Cn2).
    assert (Et : ups_b (tk_conn h) t = l ++ (l' ++ ups_b (tk_conn h) (BGive e srcs :: t2))) by (rewrite app_assoc, <- Eu, E; apply flat_map_app).
    specialize (Gd (tk_conn h)). rewrite Et in Cn2, Aq, Gd. exact (A _ _ _ _ _ _ Cn Cn2 Gd Sh Aq). }
  destruct W0 as (o & W). assert (W1 : Whose t h o) by (rewrite E; exact (whose_more _ _ _ _ W)). rewrite (whose_one _ _ _ _ _ R W' W1). exact W.
Qed.
End Whose.
