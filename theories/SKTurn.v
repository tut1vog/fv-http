(** * SK-Q7-E3-C3 (file SKTurn): whose the beginning of a response is over
      HTTP/1.1, and when this has to be known (T142, T143, T144; SK-Q7-O8)

    [SKCutLink] asks for [Turned] over HTTP/1.1: that the octets of a
    response that broke off were made for the request.  The verdict of SD 2.3
    does not give it ([SKCutOneEx.cut_unturned]).  Here it is had from what
    the two ends are already held to, so it is no duty of its own.

    - [turned_server]: the connection conforms under a formal reading, and
      the server keeps its part of [SKH1Duty.Contracts] and [Heard_make].
      These are the conditions under which [SKH1Duty.duty_safe] has that
      there is no desync, without the part of the client.  Then [Turned], at
      every moment;
    - [ends_sound]: with the part of the client as well: no desync, and
      [Turned].  [unturned_breaks]: so a record that is not [Turned] breaks
      one of them;
    - [Backed]: what is asked of one connection: of HTTP/1.1 the above, of
      HTTP/2 and HTTP/3 [Trusted_of].  Over HTTP/1.1 it is not asked that no
      end is open: a response that is still being sent is a usual case;
    - [Put_]: an exchange as a cache puts it down, and that the octets were
      made for the request, at that moment and for these octets alone.
      Nothing is asked of octets that have come and are not put down.
      [put_own]: this is enough for [SKPartRun.Owned_part], with no condition
      on the connection.  [seen_put]: on a connection that is [Backed] it is
      the same as [SKCutLink.Seen_at].

    So three things are told apart: octets have come ([Arrived]); they are
    read as a response or the beginning of one ([Readable]); they are put
    down for use ([Put_]).  Each has the one before it ([put_read],
    [put_arrived]), and the source has to be right at the third.

    No axiom, and no definition of SD is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QABound TRHop TRCommon TRGate TRDesync TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRMade1 TRNumber FSHead FSInterp FSOrder FSUse FSJoin FS23Nine FS23Trust SKH1Ends SKH1Duty SKReuse SKReuseSD SKCacheRun SKCacheLink SKPart SKPartRun SKPartLink SKCut SKCutOne SKCutLink.
From FvHttp Require HFContext FSH3Msg.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** HTTP/1.1, from the duties of the ends *)
Section One.
Variables (c : ccfg) (d : scfg).
Lemma turn_front a b s : RRun (std d) c d (a ++ b) s -> Made_in_turn (a ++ b) -> Made_in_turn a.
Proof.
  intros R M p k g O I L. destruct (rrun_start c d _ _ _ R) as (s1 & R1). pose proof (labels_made _ _ _ _ _ k R1 (nth_error_In _ _ O)) as Lk.
  assert (O' : Octet (a ++ b) p k) by (unfold Octet in *; rewrite labels_app, nth_error_app1; [exact O|apply nth_error_Some; congruence]).
  assert (I' : In g (gens (TRMade1.conn (a ++ b)))) by (rewrite TRMade1.conn_app, gens_app; apply in_or_app; now left).
  pose proof (M _ _ _ O' I' L) as Q. unfold Right in *. rewrite makes_app, nth_error_app1 in Q by exact Lk. exact Q.
Qed.
(** What a server and a conforming connection have to do, and the client's
    use of octets left out. *)
Definition Serves1 (by_ : nat -> nat) (t : list rev1) : Prop := Own_slot by_ t /\ SKH1Duty.Grounded by_ t /\ Heard_make by_ t.
Theorem turned_server Ls Lc si ci pl scheme t by_ : Formal si ci -> Conf21 Ls Lc si ci c d t -> Serves1 by_ t -> Turned (std d) c d pl scheme Http1 t.
Proof.
  intros F ((s & R) & C) (O & G & H) _ a b n m z E An. change (t = a ++ b) in E. change (cut1 a n m z) in An. subst t. pose proof (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R)) as X. pose proof (conf_sent _ _ _ _ _ _ _ (formal_head _ _ F) C) as Hs.
  pose proof (heard_straight c d _ _ X Hs (heard_out c d _ _ _ R O H)) as St. pose proof (turn_front _ _ _ R (duty_turn c d _ _ _ R O G H)) as Mt. destruct (rrun_start c d _ _ _ R) as (s1 & R1). rewrite TRMade1.conn_app in Hs, St.
  exact (cut1_grounded c d scheme a s1 n m z R1 (sent_front _ _ Hs) (straight_front _ _ St) Mt An).
Qed.
(** All that [SKH1Duty.duty_safe] asks for. *)
Definition Ends1 (t : list rev1) : Prop := exists Ls Lc si ci by_, Formal si ci /\ Conf21 Ls Lc si ci c d t /\ Contracts by_ t /\ Heard_make by_ t.
Theorem ends_sound pl scheme t : Ends1 t -> (forall a b, t = a ++ b -> ~ FSCandState.Viol (std d) c d a) /\ Turned (std d) c d pl scheme Http1 t.
Proof.
  intros (Ls & Lc & si & ci & by_ & F & C & K & H). split; [exact (duty_safe _ _ _ _ F _ _ _ _ C K H)|]. destruct K as (_ & O & G). exact (turned_server _ _ _ _ pl scheme _ _ F C (conj O (conj G H))).
Qed.
Corollary unturned_breaks pl scheme t : ~ Turned (std d) c d pl scheme Http1 t -> forall Ls Lc si ci by_, Formal si ci -> Conf21 Ls Lc si ci c d t -> ~ (Own_slot by_ t /\ SKH1Duty.Grounded by_ t /\ Heard_make by_ t).
Proof. intros N Ls Lc si ci by_ F C S. exact (N (turned_server _ _ _ _ pl scheme _ _ F C S)). Qed.
End One.

(** ** Three versions *)
Section Three.
Variables (cc : ccfg) (sc : scfg).
Variable pl : FSH3Msg.policy.
Local Abbreviation r := (std sc).
Local Abbreviation E := (sided r cc sc).
Definition Backed (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun t => Ends1 cc sc t | Http2 => Trusted_of r cc sc Http2 | Http3 => Trusted_of r cc sc Http3 end.
Theorem backed_sound scheme v t : Backed v t -> ~ Desync_on (g_side (E v) t) /\ Turned r cc sc pl scheme v t.
Proof.
  destruct v; cbn [Backed].
  - intros H. destruct (ends_sound cc sc pl scheme t H) as (N & T). split; [exact (N t [] (eq_sym (app_nil_r t)))|exact T].
  - intros H. split; [exact (proj1 (proj1 H))|intros X; discriminate X].
  - intros H. split; [exact (proj1 (proj1 H))|intros X; discriminate X].
Qed.
Lemma backed_grounded scheme v e t a b n m z : g_run (E v) t -> g_good (E v) t -> Backed v t -> t = a ++ b -> Took_ r cc sc pl scheme v e a n -> Ans (reads_at r cc sc pl scheme v e) a n m z -> SKCut.Grounded _ (reads_at r cc sc pl scheme v e) a n.
Proof.
  intros Ru Go Bk Q T An. destruct (backed_sound scheme v t Bk) as (Sa & Tu). destruct T as [(V & ->)|T]; [exact (Tu V _ _ _ _ _ Q An)|]. pose proof (lawful23s_of r cc sc (solid_std sc) v) as La.
  destruct e; [exact (taken_grounded _ _ (right_end r cc sc (solid_std sc) pl scheme v) La t a b n Ru Go Sa Q T)|].
  destruct v; [exact (Tu eq_refl _ _ _ _ _ Q An)|exact (taken_grounded _ _ (right2_cut r cc sc) La t a b n Ru Go Sa Q T)|exact (taken_grounded _ _ (right3_cut r cc sc pl) La t a b n Ru Go Sa Q T)].
Qed.

(** ** Come, read, put down *)
Variable Co : Type.
Variable ver : Co -> version.
Variable scheme : Co -> bytes.
Variable tr : forall c, list (g_ev (E (ver c))).
Variable clk : Co -> nat -> nat.
Variable par : Co -> nat -> nat -> Prop.
Local Abbreviation R_ := (fun (x : Co * nat) (e : bool) => reads_at r cc sc pl (scheme (fst x)) (ver (fst x)) e).
Definition Arrived (x : Co * nat) (e : bool) (a : list (g_ev (E (ver (fst x))))) : Prop := exists s p, Octs (R_ x e) a (snd x) s p.
Definition Readable (x : Co * nat) (e : bool) (a : list (g_ev (E (ver (fst x))))) : Prop := exists m z, Ans (R_ x e) a (snd x) m z.
Definition Put_ (x : Co * nat) (ex : exch) (e : bool) : Prop := exists a b, tr (fst x) = a ++ b /\ Log_front _ (R_ x e) (clk (fst x)) a (snd x) ex /\ Took_ r cc sc pl (scheme (fst x)) (ver (fst x)) e a (snd x) /\
  After_parent r cc sc pl Co ver scheme clk par x ex a /\ SKCut.Grounded _ (R_ x e) a (snd x).
Local Abbreviation Seen := (Seen_at r cc sc pl Co ver scheme tr clk par).
Theorem put_read x ex e : Put_ x ex e -> exists a b, tr (fst x) = a ++ b /\ Readable x e a /\ Arrived x e a.
Proof. intros (a & b & Q & (_ & An & O & _) & _). exists a, b. split; [exact Q|]. split; [exists (req_method (x_ask ex)), (x_ans ex); exact An|exact O]. Qed.
Theorem put_seen x ex e : Put_ x ex e -> Seen x ex e.
Proof. intros (a & b & Q & L & T & P & _). exists a, b. auto. Qed.
Hypothesis Runs : Runs_ r cc sc Co ver tr.
Theorem seen_put : (forall c, Backed (ver c) (tr c)) -> forall x ex e, Seen x ex e <-> Put_ x ex e.
Proof.
  intros Bk x ex e. split; [|apply put_seen]. intros (a & b & Q & L & T & P). exists a, b. split; [exact Q|]. split; [exact L|]. split; [exact T|]. split; [exact P|]. destruct (Runs (fst x)) as [Ru Go].
  exact (backed_grounded _ _ _ _ _ _ _ _ _ Ru Go (Bk (fst x)) Q T (proj1 (proj2 L))).
Qed.
End Three.

Lemma asks_one cc sc pl scheme v e n : Asks_ (reads_at (std sc) cc sc pl scheme v e) n <-> Asks_ (reads_at (std sc) cc sc pl scheme v true) n.
Proof. unfold reads_at. destruct e, v; cbn; tauto. Qed.

(** ** The source is right where it is put down: that is enough *)
Section Own.
Variables (cc : ccfg) (sc : scfg).
Variable pl : FSH3Msg.policy.
Local Abbreviation r := (std sc).
Local Abbreviation E := (sided r cc sc).
Variable Co : Type.
Variable ver : Co -> version.
Variable scheme : Co -> bytes.
Variable tr : forall c, list (g_ev (E (ver c))).
Variable clk : Co -> nat -> nat.
Variable par : Co -> nat -> nat -> Prop.
Variable W : world.
Variable year : nat.
Hypothesis Ticks : Clocks Co clk.
Hypothesis Honest : True_begun r cc sc pl Co ver scheme tr clk W year.
Theorem put_own x ex e : Put_ cc sc pl Co ver scheme tr clk par x ex e -> Owned_part (Made_at r cc sc pl Co ver scheme tr clk W year) (Asked_at r cc sc pl Co ver scheme) x ex e.
Proof.
  destruct x as [c n]. intros (a & b & Q & L & _ & _ & G). cbn [fst snd] in *.
  destruct (front_own _ _ (clk c) (at_front r cc sc (solid_std sc) pl (scheme c) (ver c) e) (at_few r cc sc (solid_std sc) pl (scheme c) (ver c) e) a n ex (Ticks c) L G) as (g & Ge & Lg & As).
  assert (B : Begun_at r cc sc pl Co ver scheme tr clk (x_ask ex) g (x_ans ex) e) by (exists c, a, b; auto). destruct (Honest _ _ _ _ B) as (w & Rc & T). exists g, w. split; [split; [exact T|eauto]|]. split; [exact Rc|]. split; [exact Lg|].
  intros K. apply As. apply (asks_one cc sc pl (scheme c) (ver c) e n). exact K.
Qed.
End Own.
