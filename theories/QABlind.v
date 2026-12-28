(** * QA-I, QA-F03 (file QABlind): what the two-hop observation does not
      say, and what follows for its verdicts

    On the executions of [QACross]:

    - [written_lost]: [QACross.unsent] and [QACross.sent1] end in the same
      way and give the same observation [UHfx2.hx2].  In the first nothing
      that was generated for the wrong exchange was ever written, nor can
      be ([unsent_never]); in the second an octet of it was.  So
      [no_judge]: nothing that is said of the observation is equivalent to
      [QASound.Misdelivered]: QA-P2 fails for this property and this
      projection.  The execution itself does tell ([HFXOctets.outs]).
    - [viol_early]: the verdict is [TViol] in both.  So a verdict of Viol
      does not say that anything was misdelivered; a choice is judged that
      was never communicated.
    - [viol_undone]: a verdict of [TViol] can be followed by one that is
      not, of a longer execution, while what was misdelivered stays so.
      The later request on another connection makes the record of the
      requests incomplete, and [XTwo.Assoc] asks for a complete one.  The
      later verdict is not Safe either ([QASound.safe_sound]).
    - [order_lost]: whether a request had been read when the response to
      an earlier one was generated is not in the observation of one
      connection.  No judgement of this project depends on it.

    Witnesses in the model only; none is a statement about software. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import XOneView XOneH1Ex XOne XOneDec XOneH1B XTwo XTwoEx UHfx UHfx2 QASound QACross.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFDuplexEx  HFMultiEx HFExpectConnEx HFXRun HFXInst HFXProxy HFXFate HFXOctets HFXHops HFXPairEx HFXOctetsEx HFXEndsEx.
Import ListNotations.
Set Default Goal Selector "!".

Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation seen t := (hx2 cl2 px (map (LDo F) t)).
Local Abbreviation Bad := (Misdelivered cl2 px).

Lemma x0_astray t : Astray cl2 px (both ++ t) x0.
Proof.
  destruct (records_kept F both t) as (Eh & Ep & Es & Eg & Ed & Eu).
  exists 1, h1, 1, ok3_r, x1, 1. rewrite Eg, Ep, Eu. split; [apply in_or_app; left; vm_compute; left; reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|].
  split; [unfold gens; rewrite flat_map_app; apply in_or_app; left; vm_compute; right; left; reflexivity|]. split; [reflexivity|]. split; [|discriminate].
  apply sentfor_more. exists (mkSending 0 (mkQinst 1 qb gb (length ga)) (Some 1)), 1, (Whole qb). split; [vm_compute; right; left; reflexivity|]. repeat (split; [reflexivity|]). vm_compute. reflexivity.
Qed.
Lemma sent1_bad : Bad sent1.
Proof. exists x0. split; [apply x0_astray|vm_compute; lia]. Qed.
(** Nothing was written, and nothing will be. *)
Theorem unsent_never t s : PRun copier cx origin2 jfresh (unsent ++ t) s -> ~ Bad (unsent ++ t).
Proof.
  intros R (x & _ & L). destruct unsent_run as (d & u & R0 & W). pose proof (h1_down _ _ _ _ _ _ _ R) as X. pose proof (h1_down _ _ _ _ _ _ _ R0) as X0. cbn [p_dn] in X0.
  unfold down_ev in X. rewrite flat_map_app in X. destruct (xrun_split _ _ _ _ _ X) as (b & Xb & J). assert (Eb : b = d) by exact (eq_trans (xrun_state _ _ _ _ Xb) (eq_sym (xrun_state _ _ _ _ X0))). subst b.
  destruct (stopped_run ToClient _ _ _ _ J (or_intror W)) as (_ & E). rewrite <- flat_map_app in X. rewrite (outs_state _ _ _ _ _ X), (outs_state _ _ _ _ _ X0) in E. change (flat_map (ev_down F) (unsent ++ t)) with (down_ev (unsent ++ t)) in E.
  rewrite E in L. vm_compute in L. lia.
Qed.
Theorem written_lost : seen unsent = seen sent1.
Proof. vm_compute. reflexivity. Qed.
Theorem no_judge : ~ exists Judge : two hobs hobs -> Prop, forall t s, PRun copier cx origin2 jfresh t s -> (Bad t <-> Judge (seen t)).
Proof.
  intros (J & H). destruct unsent_run as (d & u & R & _), sent1_run as (d' & u' & R' & _). pose proof R as R0. rewrite <- (app_nil_r unsent) in R0.
  apply (unsent_never _ _ R0). rewrite app_nil_r. apply (H _ _ R). rewrite written_lost. apply (H _ _ R'), sent1_bad.
Qed.

(** ** Verdicts *)
Lemma wrong_viol t : t = unsent \/ t = sent1 \/ t = whole1 -> TViol J11 (seen t).
Proof.
  intros T. split.
  - destruct T as [->|[->| ->]]; (split; [hwf|split; [hwf|split; apply inodup_ok; vm_compute; reflexivity]]).
  - do 3 right. left. destruct T as [->|[->| ->]]; (split; [vm_compute; reflexivity|]);
      (eexists (Wr (0, 0) (Some 0) _), (0, 1), (Rd 1 (Some 1) (Some (0, 1)) _), 0, 1; split; [vm_compute; left; reflexivity|]; split; [reflexivity|]; split; [vm_compute; left; reflexivity|];
       split; [vm_compute; right; left; reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; intros Q; vm_compute in Q; destruct Q as [Q|[Q|[]]]; discriminate Q).
Qed.
Theorem viol_early : exists t s, PRun copier cx origin2 jfresh t s /\ TViol J11 (seen t) /\ forall t' s', PRun copier cx origin2 jfresh (t ++ t') s' -> ~ Bad (t ++ t').
Proof. destruct unsent_run as (d & u & R & _). exists unsent, (mkPst (F := F) d u). split; [exact R|]. split; [apply wrong_viol; auto|exact unsent_never]. Qed.

Lemma again_quiet : ~ TConflict J11 (seen again).
Proof.
  intros [H|[H|[H|[H|[H|[H|[H|H]]]]]]]; [|revert H; no_convq|revert H; no_convr|revert H; no_assoc|revert H; no_unrel|revert H; no_dangling|revert H; no_orphan|revert H; no_dup].
  destruct H as [(H & _)|(H & _)]; revert H; noconf0.
Qed.
Theorem viol_undone : exists t t' s s', PRun copier cx origin2 jfresh t s /\ PRun copier cx origin2 jfresh (t ++ t') s' /\ TViol J11 (seen t) /\ ~ TViol J11 (seen (t ++ t')) /\ Bad t /\ Bad (t ++ t').
Proof.
  destruct again_run as ((s & R) & s' & R'). exists whole1, [@POpen F; @PSend F 1 (XcStart 0 qa ga 0) (Some 0)], s, s'.
  assert (B : Bad whole1) by (exists x0; split; [apply x0_astray|vm_compute; lia]).
  split; [exact R|]. split; [exact R'|]. split; [apply wrong_viol; auto|]. split; [intros (_ & C); exact (again_quiet C)|]. split; [exact B|exact (mis_stays _ _ _ _ B)].
Qed.

(** ** Order *)
Definition ra := XsTake 0 (Took qa) 0 (length ga) Reading false.
Definition rb := XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false.
Definition wa := XsAnswer 0 [x0] false.
Definition asked2 : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (length ga); XcWrite gb; XsArrive (ga ++ gb); ra].
Definition ReadBefore (t : list xev) (i j : nat) : Prop := exists t1 e t2, t = t1 ++ e :: t2 /\ HFXEnds.Taken t1 i /\ exists g, In g (ev_gens e) /\ ri_group g = j.
Ltac answers := match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_answer c d k s qa ok3_r ok3 _ _ _ _ _ _ ok3_text _ _ _) end; yes.
Theorem order_lost : exists t t' b b', XRun cl2 origin2 t b /\ XRun cl2 origin2 t' b' /\ b = b' /\ hx t = hx t' /\ ReadBefore t 1 0 /\ ~ ReadBefore t' 1 0.
Proof.
  assert (R : exists b, XRun cl2 origin2 asked2 b).
  { begin. step (XcStart 1 qb gb (length ga)); [side|]. step (XcWrite gb); [side|]. step (XsArrive (ga ++ gb)); [side|]. step (XsTake 0 (Took qa) 0 (length ga) Reading false); [side|]. match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end. }
  destruct R as (b & R). pose proof (xrun_state _ _ _ _ R) as E. vm_compute in E. subst b.
  assert (R1 : exists b, XRun cl2 origin2 ((asked2 ++ [rb]) ++ [wa]) b).
  { step (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false); [side|]. step (XsAnswer 0 [x0] false); [answers|]. match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end. }
  assert (R2 : exists b, XRun cl2 origin2 ((asked2 ++ [wa]) ++ [rb]) b).
  { step (XsAnswer 0 [x0] false); [answers|]. step (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false); [side|]. match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end. }
  destruct R1 as (b1 & R1), R2 as (b2 & R2). exists ((asked2 ++ [rb]) ++ [wa]), ((asked2 ++ [wa]) ++ [rb]), b1, b2. split; [exact R1|]. split; [exact R2|].
  split; [rewrite (xrun_state _ _ _ _ R1), (xrun_state _ _ _ _ R2); vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - exists (asked2 ++ [rb]), wa, []. split; [reflexivity|]. split; [right; left; reflexivity|]. exists x0. split; [left; reflexivity|reflexivity].
  - intros (t1 & e & t2 & Q & T & g & I & G).
    do 8 (destruct t1 as [|? t1]; cbn [app asked2] in Q; [injection Q as <- <-; try (destruct I; fail); try (destruct T as [T|[]]; discriminate T); destruct I as [<-|[]]; discriminate G|injection Q as <- Q]).
    destruct t1; discriminate Q.
Qed.
