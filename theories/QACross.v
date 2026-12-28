(** * QA-I, QA-F03 (file QACross): executions in which an intermediary has
      two responses in hand and takes the wrong one

    One client asks for /a and /b on one connection; the intermediary
    ([HFXPairEx.copier]) sends both on its one connection to the origin,
    reads both responses and generates the second as the answer to /a.
    Then

    - [unsent]: it shuts and closes without having written an octet of it;
    - [sent1]: it writes one octet of it, and then shuts and closes;
    - [again]: it writes it whole, and later sends /a once more on a
      connection of its own.

    These are executions of HF-X ([unsent_run], [sent1_run],
    [again_run]), built as in [HFXPairEx]; what they show is in
    [QABlind].  Witnesses in the model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets.
Import ListNotations.
Set Default Goal Selector "!".

Local Abbreviation F := (h1_front cl2 px).
Definition x1 := mkRinst 1 0 ok3_r ok3 (length ok3).
Definition h0 := mkHand 0 0 0 qa (Read 0 ok3_r). Definition h1 := mkHand 0 1 (length ok3) qb (Read 1 ok3_r).
Definition both : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XcStart 1 qb gb (length ga)); @PDown F (XcWrite gb); @PDown F (XsArrive (ga ++ gb));
   @PDown F (XsTake 0 (Took qa) 0 (length ga) Reading false); @PDown F (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false);
   @PHold F 0 (Whole qa); @PHold F 1 (Whole qb); @POpen F;
   @PSend F 0 (XcStart 0 qa ga 0) (Some 0); @PUp F 0 (XcWrite ga); @PSend F 0 (XcStart 1 qb gb (length ga)) (Some 1); @PUp F 0 (XcWrite gb); @PUp F 0 (XsArrive (ga ++ gb));
   @PUp F 0 (XsTake 0 (Took qa) 0 (length ga) Reading false); @PUp F 0 (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false);
   @PUp F 0 (XsAnswer 0 [x0] false); @PUp F 0 (XsWrite ok3); @PUp F 0 (XsAnswer 1 [x1] false); @PUp F 0 (XsWrite ok3); @PUp F 0 (XcArrive ok3);
   @PUp F 0 (XcRead 0 ok3_r 0 (length ok3) true MSend); @PUp F 0 (XcArrive ok3); @PUp F 0 (XcRead 1 ok3_r (length ok3) (length ok3 + length ok3) true MSend); @PPick F h0; @PPick F h1;
   @PGive F (XsAnswer 0 [x0] false) [OfHand 1]].
Definition over_ : list (pev F) := [@PDown F XsShut; @PDown F XsGone].
Definition o1 : bytes := firstn 1 ok3.
Definition unsent := both ++ over_.
Definition sent1 := both ++ @PDown F (XsWrite o1) :: over_.
Definition whole1 := both ++ [@PDown F (XsWrite ok3)].
Definition again := whole1 ++ [@POpen F; @PSend F 1 (XcStart 0 qa ga 0) (Some 0)].

Lemma x_shut c d k s : s_write s <> WGone -> Begins (s_all s) (c_out k) -> XStep c d (k, s) XsShut (xapply XsShut (k, s)).
Proof. intros W Bg. split; [|split; [reflexivity|exact I]]. split; [exact W|]. split; [exact Bg|exact (fin_same _ _ _ _)]. Qed.
Lemma x_gone c d k s : s_write s = WShut -> Begins (s_all s) (c_out k) -> XStep c d (k, s) XsGone (xapply XsGone (k, s)).
Proof. intros W Bg. split; [|split; [reflexivity|exact I]]. split; [exact W|]. split; [exact Bg|exact (fin_same _ _ _ _)]. Qed.
Ltac downby e l := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let b' := eval vm_compute in (xapply e b) in let X := fresh "X" in
  assert (X : XStep cl2 px b e b') by (match b with (?k, ?s) => refine (l cl2 px k s _ _) end; yes);
  let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_down F G c d t b u e b' X eq_refl)) as R'; clear R X end.
Ltac picked h f := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  assert (R' : PRun G c d jfresh (t ++ [@PPick F h]) (mkPst (F := F) b u)) by (refine (PR_step F G c d jfresh _ _ _ _ R (PS_pick F G c d t b u h _));
    eexists _, _; split; [reflexivity|]; split; [reflexivity|]; exists f, true; vm_compute; reflexivity); clear R end.

Ltac both_ := start copier; down (XcStart 0 qa ga 0); down (XcWrite ga); down (XcStart 1 qb gb (length ga)); down (XcWrite gb); down (XsArrive (ga ++ gb));
  down (XsTake 0 (Took qa) 0 (length ga) Reading false); down (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false);
  hold 0 (Whole qa); hold 1 (Whole qb); openst;
  sendst constr:(0) (XcStart 0 qa ga 0) (mkQinst 0 qa ga 0) (Some 0); upst constr:(0) (XcWrite ga); sendst constr:(0) (XcStart 1 qb gb (length ga)) (mkQinst 1 qb gb (length ga)) (Some 1); upst constr:(0) (XcWrite gb);
  upst constr:(0) (XsArrive (ga ++ gb)); upst constr:(0) (XsTake 0 (Took qa) 0 (length ga) Reading false); upst constr:(0) (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false);
  upst constr:(0) (XsAnswer 0 [x0] false); upst constr:(0) (XsWrite ok3); upst constr:(0) (XsAnswer 1 [x1] false); upst constr:(0) (XsWrite ok3);
  upst constr:(0) (XcArrive ok3); upst constr:(0) (XcRead 0 ok3_r 0 (length ok3) true MSend); upst constr:(0) (XcArrive ok3); upst constr:(0) (XcRead 1 ok3_r (length ok3) (length ok3 + length ok3) true MSend);
  picked h0 (length ok3); picked h1 (length ok3 + length ok3);
  give (XsAnswer 0 [x0] false) [@OfHand 1]; [constructor; [|constructor]; exists h1; split; [vm_compute; reflexivity|exists 1; reflexivity]|].

Theorem unsent_run : exists d u, PRun copier cx origin2 jfresh unsent (mkPst (F := F) d u) /\ s_write (snd d) = WGone.
Proof. both_. downby XsShut x_shut. downby XsGone x_gone. match goal with R : PRun _ _ _ _ _ (mkPst ?d ?u) |- _ => exists d, u; split; [exact R|reflexivity] end. Qed.
Theorem sent1_run : exists d u, PRun copier cx origin2 jfresh sent1 (mkPst (F := F) d u) /\ s_write (snd d) = WGone.
Proof.
  both_. let v := eval vm_compute in o1 in let l := eval vm_compute in (skipn 1 ok3) in
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let e := constr:(XsWrite o1) in let b' := eval vm_compute in (xapply e b) in let X := fresh "X" in
    assert (X : XStep cl2 px b e b') by (match b with (?k, ?s) => refine (x_swrite cl2 px k s o1 l _ _ _) end; yes);
    pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_down F G c d t b u e b' X eq_refl)) as R'; clear R X end.
  downby XsShut x_shut. downby XsGone x_gone. match goal with R : PRun _ _ _ _ _ (mkPst ?d ?u) |- _ => exists d, u; split; [exact R|reflexivity] end.
Qed.
Theorem again_run : (exists s, PRun copier cx origin2 jfresh whole1 s) /\ exists s, PRun copier cx origin2 jfresh again s.
Proof.
  both_. down (XsWrite ok3). match goal with R : PRun _ _ _ _ _ ?s |- _ => split; [exists s; exact R|] end. openst.
  sendst constr:(1) (XcStart 0 qa ga 0) (mkQinst 0 qa ga 0) (Some 0). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.
