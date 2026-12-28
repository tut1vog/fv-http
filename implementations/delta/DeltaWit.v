(** * IV-XI, IV939 (file DeltaWit): what the association is worth

    HF-X does not say to which exchange an intermediary gives a response:
    [HFXPairEx.crossed].  Here the same with the rules of this delta, on the
    one upstream connection that IV-X has, and up to the verdict.

    A client asks for /a and /b on one connection.  The intermediary writes
    both requests on its one connection to the origin and reads two
    responses, octet for octet the same.  [tale a b]: it gives response [a]
    for the first exchange and response [b] for the second.

    - [straight_pair]: [tale 0 1] is an execution of the delta ([Pair]), so
      it is [TSafe];
    - [crossed_run]: [tale 1 0] is an execution of the same program
      ([PRun]), with both connections ordinary and settled and each message
      converted by the same rules.  So neither HF-X nor [Sends] and [Gives]
      exclude it;
    - [same_wires]: the two are the same on every connection, and their
      observations differ only in the record of what was made of what;
    - [crossed_viol]: with the second the verdict is [TViol], by [Assoc];
      each hop for itself is safe;
    - [crossed_not_straight]: what excludes it is [Straight], and there only
      the clause that a response goes to the exchange whose request it
      answers.  That clause is a part of the delta that an implementation
      has to show; for HAProxy it is [HccTwoFirst.delivered].

    Witnesses in the model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Set Default Goal Selector "!".
From FvHttp Require Import XTwoEx UHfx UHfx2.
From FvHttp Require HFTargetUri.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial.
From IVDelta Require DeltaSem.

From IVLife Require HapForward HapFwdKeeps HccView HccXSeen.
From FvHttp Require SNTarget.
Import HFXPairEx.

Local Notation cxh := SNTarget.cxh.
Local Abbreviation F := (h1_front cl2 px).
Definition relay : program F := (relay_prog cl2 px (DeltaSem.Sends cxh) DeltaSem.Gives).
(** What it writes for them: the same with names in lower case, as HAProxy. *)
Definition low (q : request) : request := mkRequest (req_method q) (req_target q) (req_version q) [(B "host", B "a")] [] [].
Definition qa' := low qa. Definition qb' := low qb.
Lemma fine_a' : Fine qa'. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma fine_b' : Fine qb'. Proof. apply fine; vm_compute; reflexivity. Qed.
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact fine_b | exact fine_a' | exact fine_b' | exact ok3_text | intros z; exact (ok3_reads _ z)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Lemma sends_low q : q = qa \/ q = qb -> DeltaSem.Sends cxh q (low q).
Proof.
  intros [-> | ->]; (split; [split; vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]);
    (split; [split; vm_compute; reflexivity|vm_compute; reflexivity|intros n U; unfold field_values; cbn [low req_fields filter fst]; destruct (bytes_eqb (lower (B "host")) n) eqn:E; [apply bytes_eqb_eq in E; subst n; vm_compute in U; discriminate U|reflexivity]|vm_compute; constructor|exists []; split; [left; reflexivity|vm_compute; reflexivity]]).
Qed.
Lemma gives_ok a : DeltaSem.Gives a ok3_r ok3_r. Proof. split; reflexivity. Qed.

Definition x1 := mkRinst 1 0 ok3_r ok3 (length ok3).
Definition h0 := mkHand 0 0 0 qa' (Read 0 ok3_r). Definition h1 := mkHand 0 1 (length ok3) qb' (Read 1 ok3_r).
Definition ua := ser qa'. Definition ub := ser qb'.
Definition start : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XcStart 1 qb gb (length ga)); @PDown F (XcWrite gb); @PDown F (XsArrive (ga ++ gb));
   @PDown F (XsTake 0 (Took qa) 0 (length ga) Reading false); @PDown F (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false);
   @PHold F 0 (Whole qa); @PHold F 1 (Whole qb); @POpen F;
   @PSend F 0 (XcStart 0 qa' ua 0) (Some 0); @PUp F 0 (XcWrite ua); @PSend F 0 (XcStart 1 qb' ub (length ua)) (Some 1); @PUp F 0 (XcWrite ub); @PUp F 0 (XsArrive (ua ++ ub));
   @PUp F 0 (XsTake 0 (Took qa') 0 (length ua) Reading false); @PUp F 0 (XsTake 1 (Took qb') (length ua) (length ua + length ub) Reading false);
   @PUp F 0 (XsAnswer 0 [x0] false); @PUp F 0 (XsWrite ok3); @PUp F 0 (XsAnswer 1 [x1] false); @PUp F 0 (XsWrite ok3); @PUp F 0 (XcArrive ok3);
   @PUp F 0 (XcRead 0 ok3_r 0 (length ok3) true MSend); @PUp F 0 (XcArrive ok3); @PUp F 0 (XcRead 1 ok3_r (length ok3) (length ok3 + length ok3) true MSend); @PPick F h0; @PPick F h1].
Definition tale (a b : nat) : list (pev F) := start ++
  [@PGive F (XsAnswer 0 [x0] false) [OfHand a]; @PDown F (XsWrite ok3); @PGive F (XsAnswer 1 [x1] false) [OfHand b]; @PDown F (XsWrite ok3); @PDown F (XcArrive ok3);
   @PDown F (XcRead 0 ok3_r 0 (length ok3) true MSend); @PDown F (XcArrive ok3); @PDown F (XcRead 1 ok3_r (length ok3) (length ok3 + length ok3) true MSend)].
Definition two_ways (a b : nat) : Prop := a = 0 /\ b = 1 \/ a = 1 /\ b = 0.

Ltac made q src := eexists _, _; split; [vm_compute; reflexivity|exact (sends_low q ltac:(auto))].
Ltac sendl n e x q src := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in ev X cx origin2 b0 e; match type of X with XStep _ _ _ _ ?b' =>
    let Y := fresh "Y" in assert (Y : MadeOf G t src (qi_req x)) by (made q src);
    let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_send F G c d t b l b0 e b' m x src X eq_refl Y)) as R'; clear R X Y; cbn [app length] in R' end end end.
Ltac picked h f := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  assert (R' : PRun G c d jfresh (t ++ [@PPick F h]) (mkPst (F := F) b u)) by (refine (PR_step F G c d jfresh _ _ _ _ R (PS_pick F G c d t b u h _));
    eexists _, _; split; [reflexivity|]; split; [reflexivity|]; exists f, true; vm_compute; reflexivity); clear R end.
Theorem tale_run a b : two_ways a b -> exists d u, PRun relay cx origin2 jfresh (tale a b) (mkPst (F := F) d [u]) /\ c_wait (fst d) = [] /\ c_wait (fst u) = [].
Proof.
  intros W. start relay. down (XcStart 0 qa ga 0). down (XcWrite ga). down (XcStart 1 qb gb (length ga)). down (XcWrite gb). down (XsArrive (ga ++ gb)).
  down (XsTake 0 (Took qa) 0 (length ga) Reading false). down (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false).
  hold 0 (Whole qa). hold 1 (Whole qb). openst.
  sendl constr:(0) (XcStart 0 qa' ua 0) (mkQinst 0 qa' ua 0) qa (Some 0). upst constr:(0) (XcWrite ua). sendl constr:(0) (XcStart 1 qb' ub (length ua)) (mkQinst 1 qb' ub (length ua)) qb (Some 1). upst constr:(0) (XcWrite ub).
  upst constr:(0) (XsArrive (ua ++ ub)). upst constr:(0) (XsTake 0 (Took qa') 0 (length ua) Reading false). upst constr:(0) (XsTake 1 (Took qb') (length ua) (length ua + length ub) Reading false).
  upst constr:(0) (XsAnswer 0 [x0] false). upst constr:(0) (XsWrite ok3). upst constr:(0) (XsAnswer 1 [x1] false). upst constr:(0) (XsWrite ok3). 
  upst constr:(0) (XcArrive ok3). upst constr:(0) (XcRead 0 ok3_r 0 (length ok3) true MSend). upst constr:(0) (XcArrive ok3). upst constr:(0) (XcRead 1 ok3_r (length ok3) (length ok3 + length ok3) true MSend).
  picked h0 (length ok3). picked h1 (length ok3 + length ok3).
  assert (Gv : forall t n, n = 0 \/ n = 1 -> nth_error (picks t) n = nth_error [h0; h1] n -> forall x, ri_rsp x = ok3_r -> GivenOf relay t x (OfHand n)).
  { intros t n [-> | ->] E x Ex; [exists h0|exists h1]; (split; [exact E|]); (eexists _, ok3_r; split; [reflexivity|]; cbn [h_req h0 h1]; change (DeltaSem.Gives qa' ok3_r (ri_rsp x)) || idtac; rewrite Ex; apply gives_ok). }
  assert (Wa : a = 0 \/ a = 1) by (destruct W; lia). assert (Wb : b = 0 \/ b = 1) by (destruct W; lia).
  give (XsAnswer 0 [x0] false) [OfHand a]. { constructor; [|constructor]. apply Gv; [exact Wa|destruct Wa as [-> | ->]; reflexivity|reflexivity]. }
  down (XsWrite ok3).
  give (XsAnswer 1 [x1] false) [OfHand b]. { constructor; [|constructor]. apply Gv; [exact Wb|destruct Wb as [-> | ->]; reflexivity|reflexivity]. }
  down (XsWrite ok3). down (XcArrive ok3). down (XcRead 0 ok3_r 0 (length ok3) true MSend). down (XcArrive ok3). down (XcRead 1 ok3_r (length ok3) (length ok3 + length ok3) true MSend).
  match goal with R : PRun _ _ _ _ _ (mkPst ?d [?u]) |- _ => exists d, u; split; [exact R|split; reflexivity] end.
Qed.

(** ** What the two have in common *)
Lemma parts a b : let t := tale a b in takes (down_ev t) = takes (down_ev start) /\ gens (up_ev 0 t) = gens (up_ev 0 start) /\ holds t = holds start /\ sends t = sends start /\ picks t = [h0; h1] /\
  gives t = [(x0, OfHand a); (x1, OfHand b)] /\ gens (down_ev t) = [x0; x1] /\ up_ev 0 t = up_ev 0 start.
Proof. repeat split; reflexivity. Qed.
Lemma tale_ordinary a b : Ordinary (down_ev (tale a b)) /\ Ordinary (up_ev 0 (tale a b)).
Proof.
  assert (A : forall g, In g [x0; x1] -> exists k, RspOctets rstrict (B "GET") (ri_text g) (ri_rsp g) k) by (intros g [<-|[<-|[]]]; exists CKeep; exact ok3_text).
  assert (C : forall q, In q [qa; qb; qa'; qb'] -> req_trailers q = [] /\ req_method q = B "GET") by (intros q [<-|[<-|[<-|[<-|[]]]]]; split; reflexivity).
  split; (split; [|exists (fun _ => B "GET"); split; [|intros g I; apply A; exact I]]).
  - cbv [tale start app down_ev flat_map]. repeat constructor; try (cbn; reflexivity); try (cbn; lia); try discriminate; eexists; reflexivity.
  - intros x I. change (In x [mkTaking 0 (Took qa) 0 (length ga); mkTaking 1 (Took qb) (length ga) (length ga + length gb)]) in I. destruct I as [<-|[<-|[]]]; reflexivity.
  - rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (parts a b)))))))). cbv [start up_ev flat_map app Nat.eqb]. repeat constructor; try (cbn; reflexivity); try (cbn; lia); try discriminate; eexists; reflexivity.
  - intros x I. change (In x [mkTaking 0 (Took qa') 0 (length ua); mkTaking 1 (Took qb') (length ua) (length ua + length ub)]) in I. destruct I as [<-|[<-|[]]]; reflexivity.
Qed.
Lemma tale_sent a b i : i < 2 -> SentFor cl2 px (tale a b) i 0 i.
Proof.
  intros L. unfold SentFor. rewrite (proj1 (proj2 (proj2 (proj2 (parts a b))))), (proj1 (proj2 (proj2 (parts a b)))). destruct i as [|[|i]]; [| |lia].
  - exists (mkSending 0 (mkQinst 0 qa' ua 0) (Some 0)), 0, (Whole qa). split; [left; reflexivity|]. repeat split; reflexivity.
  - exists (mkSending 0 (mkQinst 1 qb' ub (length ua)) (Some 1)), 1, (Whole qb). split; [right; left; reflexivity|]. repeat split; reflexivity.
Qed.
Lemma tale_settled a b d u : two_ways a b -> c_wait (fst d) = [] -> c_wait (fst u) = [] -> SettledTwo cl2 px (tale a b) (mkPst (F := F) d [u]) u.
Proof.
  intros W Wd Wu. split.
  - split; [exact Wd|]. split; reflexivity.
  - reflexivity.
  - split; [exact Wu|]. split; reflexivity.
  - intros i L. exists i. apply tale_sent. exact L.
  - intros n y N _. change (nth_error [mkReading 0 ok3_r 0 (length ok3) true; mkReading 1 ok3_r (length ok3) (length ok3 + length ok3) true] n = Some y) in N. rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (parts a b))))))), (proj1 (proj2 (proj2 (proj2 (proj2 (parts a b)))))).
    assert (E : n = 0 \/ n = 1) by (destruct n as [|[|n]]; auto; destruct n; discriminate N). destruct W as [(-> & ->)|(-> & ->)], E as [-> | ->].
    + exists x0, 0, h0, ok3_r. split; [left; reflexivity|split; reflexivity].
    + exists x1, 1, h1, ok3_r. split; [right; left; reflexivity|split; reflexivity].
    + exists x1, 0, h0, ok3_r. split; [right; left; reflexivity|split; reflexivity].
    + exists x0, 1, h1, ok3_r. split; [left; reflexivity|split; reflexivity].
Qed.
(** All of [Straight] but the clause on whose response is given. *)
Lemma tale_clauses a b : two_ways a b -> let t := tale a b in (forall x, In x (sends t) -> sd_conn x = 0 /\ sd_src x <> None) /\ (forall i v, In (i, v) (holds t) -> exists q, v = Whole q) /\
  (forall m m' x x' k k' h h' n r r', nth_error (gives t) m = Some (x, OfHand k) -> nth_error (gives t) m' = Some (x', OfHand k') -> nth_error (picks t) k = Some h -> nth_error (picks t) k' = Some h' -> h_view h = Read n r -> h_view h' = Read n r' -> m = m').
Proof.
  intros W t. unfold t. split; [|split].
  - rewrite (proj1 (proj2 (proj2 (proj2 (parts a b))))). intros x I. change (In x [mkSending 0 (mkQinst 0 qa' ua 0) (Some 0); mkSending 0 (mkQinst 1 qb' ub (length ua)) (Some 1)]) in I. destruct I as [<-|[<-|[]]]; (split; [reflexivity|discriminate]).
  - rewrite (proj1 (proj2 (proj2 (parts a b)))). intros i v I. change (In (i, v) [(0, Whole qa); (1, Whole qb)]) in I. destruct I as [I|[I|[]]]; injection I as _ <-; eauto.
  - rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (parts a b))))))), (proj1 (proj2 (proj2 (proj2 (proj2 (parts a b)))))). intros m m' x x' k k' h h' n r r' M M' P P' V V'.
    assert (K : k = k'). { destruct k as [|[|k]], k' as [|[|k']]; cbn in P, P'; try (destruct k; discriminate P); try (destruct k'; discriminate P'); injection P as <-; injection P' as <-; cbn in V, V'; congruence. }
    subst k'. destruct W as [(-> & ->)|(-> & ->)]; destruct m as [|[|m]], m' as [|[|m']]; cbn in M, M'; try reflexivity; try (destruct m; discriminate M); try (destruct m'; discriminate M'); congruence.
Qed.
Theorem straight_pair : DeltaSem.Pair cxh cl2 cx px origin2 (tale 0 1).
Proof.
  destruct (tale_run 0 1 ltac:(left; auto)) as (d & u & R & Wd & Wu). destruct (tale_ordinary 0 1) as (O1 & O2). split; [|exact O1|exact O2|].
  - exists (mkPst (F := F) d [u]), u. split; [exact R|]. apply tale_settled; [left; auto|exact Wd|exact Wu].
  - destruct (tale_clauses 0 1 ltac:(left; auto)) as (C1 & C2 & C3). split; [exact C1|exact C2| |exact C3].
    rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (parts 0 1))))))), (proj1 (proj2 (proj2 (proj2 (proj2 (parts 0 1)))))). intros x s [I|[I|[]]]; injection I as <- <-.
    + exists 0, h0, 0, ok3_r. do 4 (split; [reflexivity|]). apply tale_sent. cbn; lia.
    + exists 1, h1, 1, ok3_r. do 4 (split; [reflexivity|]). apply tale_sent. cbn; lia.
Qed.
Theorem crossed_not_straight : ~ Straight cl2 px (tale 1 0).
Proof.
  intros S. destruct (sr_give _ _ _ S x0 (OfHand 1)) as (k & h & n & r & E & P & _ & _ & Sf); [rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (parts 1 0))))))); left; reflexivity|]. injection E as <-.
  rewrite (proj1 (proj2 (proj2 (proj2 (proj2 (parts 1 0)))))) in P. injection P as <-. destruct Sf as (y & i & v & I & _ & Q & Src & H). rewrite (proj1 (proj2 (proj2 (proj2 (parts 1 0))))) in I. rewrite (proj1 (proj2 (proj2 (parts 1 0)))) in H.
  change (In y [mkSending 0 (mkQinst 0 qa' ua 0) (Some 0); mkSending 0 (mkQinst 1 qb' ub (length ua)) (Some 1)]) in I. change (nth_error [(0, Whole qa); (1, Whole qb)] i = Some (0, v)) in H.
  destruct I as [<-|[<-|[]]]; [discriminate Q|]. injection Src as <-. discriminate H.
Qed.
Theorem same_wires : conns (tale 0 1) = conns (tale 1 0). Proof. reflexivity. Qed.

(** ** The verdicts *)
From FvHttp Require Import XOne XOneH1B XTwo.
Definition shown (a b : nat) : two hobs hobs := twoV cl2 px (DeltaSem.vqD cxh) DeltaSem.vrD External (tale a b).
Theorem shown_straight : TSafe J11 (shown 0 1). Proof. exact (DeltaSem.pair_safe _ _ _ _ _ _ straight_pair). Qed.
Lemma shown_same : ta (shown 1 0) = ta (shown 0 1) /\ tb (shown 1 0) = tb (shown 0 1) /\ fq (shown 1 0) = [(0, 0); (1, 1)] /\ fq (shown 0 1) = [(0, 0); (1, 1)] /\
  fr (shown 0 1) = [((0, 0), Relayed (0, 0)); ((0, 1), Relayed (0, 1))] /\ fr (shown 1 0) = [((0, 0), Relayed (0, 1)); ((0, 1), Relayed (0, 0))].
Proof. split; [reflexivity|]. split; [reflexivity|]. repeat split; vm_compute; reflexivity. Qed.
Theorem crossed_viol : TViol J11 (shown 1 0) /\ Assoc J11 (shown 1 0) /\ JSafe h1p (ta (shown 1 0)) /\ JSafe h1p (tb (shown 1 0)).
Proof.
  destruct shown_same as (Ea & Eb & Eq & _ & _ & Er). pose proof shown_straight as S. destruct (tsafe_hops J11 _ S) as (H1 & H2). destruct S as ((A1 & A2 & _) & _).
  assert (As : Assoc J11 (shown 1 0)).
  { split; [reflexivity|]. eexists (Wr (0, 0) (Some 0) _), (0, 1), (Rd 1 (Some 1) (Some (0, 1)) _), 0, 1. rewrite Er, Eq.
    split; [vm_compute; left; reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [vm_compute; right; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. intros [Q|[Q|[]]]; discriminate Q. }
  rewrite Ea, Eb. split; [|split; [exact As|split; [exact H1|exact H2]]]. split; [|right; right; right; left; exact As].
  split; [rewrite Ea; exact A1|]. split; [rewrite Eb; exact A2|]. rewrite Er, Eq. split; (constructor; [intros [Q|[]]; discriminate Q|]; constructor; [intros []|constructor]).
Qed.
(** The question of IV931: does the model leave the choice open, and can the
    observation tell.  Both yes. *)
Theorem crossed_run : exists t t' s s' u u', PRun relay cx origin2 jfresh t s /\ PRun relay cx origin2 jfresh t' s' /\ conns t = conns t' /\
  (Ordinary (down_ev t') /\ Ordinary (up_ev 0 t') /\ SettledTwo cl2 px t s u /\ SettledTwo cl2 px t' s' u') /\ Straight cl2 px t /\ ~ Straight cl2 px t' /\
  TSafe J11 (twoV cl2 px (DeltaSem.vqD cxh) DeltaSem.vrD External t) /\ TViol J11 (twoV cl2 px (DeltaSem.vqD cxh) DeltaSem.vrD External t').
Proof.
  destruct (tale_run 0 1 ltac:(left; auto)) as (d & u & R & Wd & Wu). destruct (tale_run 1 0 ltac:(right; auto)) as (d' & u' & R' & Wd' & Wu').
  exists (tale 0 1), (tale 1 0), (mkPst (F := F) d [u]), (mkPst (F := F) d' [u']), u, u'. split; [exact R|]. split; [exact R'|]. split; [exact same_wires|].
  split; [destruct (tale_ordinary 1 0); split; [assumption|split; [assumption|]]; split; apply tale_settled; auto; [left|right]; auto|].
  split; [exact (DeltaSem.pr_straight _ _ _ _ _ _ straight_pair)|]. split; [exact crossed_not_straight|]. split; [exact shown_straight|exact (proj1 crossed_viol)].
Qed.
