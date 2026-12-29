(** * SD-2.0-VI: what was generated, what was committed to, what was taken
      (SD2-F25)

    A condition on where responses end has to hold the client's end
    against what the server has bound itself to by writing it, and not
    against what it meant to write ([TRHop.Commits]).

    - [cut_fine]: a response that ends with the connection, of which three
      of five octets of content were written before the server closed, and
      which the client has whole with those three
      ([HFXOctetsEx.cut_short]): the common core holds.  [cut_generated]:
      the end the server had meant is another.  This is an execution of
      HF's own reading rules, so a condition on the generated length does
      not hold of all of them.
    - [short_claimed]: a length of five octets is written and three of
      them; whoever then takes the response for complete contradicts what
      was written.
    - [short_left]: the same without that claim: the client sees the end
      and gives up.  That is not out of step.
    - [head_still]: [TREndsEx.head_get] is still seen. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber TREndsEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** With neither coding nor length nothing but the end of the connection
    ends a response that has content. *)
Lemma closing g : field_values s_transfer_encoding (rsp_fields (ri_rsp g)) = [] -> field_values s_content_length (rsp_fields (ri_rsp g)) = [] -> rsp_body (ri_rsp g) <> [] -> ~ Framed g.
Proof.
  intros T L N (m & k & H). pose proof (proj2 (H false) []) as R. inversion R as [x0 maj minor st rs fs x1 b tr x2 c0 c1 Hh V B K Ex Er]. rewrite <- Er in *. cbn [rsp_fields rsp_body] in *. inversion B; subst; try congruence; try discriminate. match goal with X : _ \/ _ |- _ => destruct X; congruence end.
Qed.
Lemma gw_closing : ~ Framed gw.
Proof. apply closing; [vm_compute; reflexivity|vm_compute; reflexivity|discriminate]. Qed.
Theorem cut_fine : exists b, XRun cl2 origin2 short b /\ BoundaryB short /\ HopB short /\ Ends_ short /\ Out_ short /\ Core (Wire short).
Proof.
  destruct short_run as (b & R & _). exists b. split; [exact R|]. apply run_embeds in R. rewrite (hop_is _ _ _ (solid_std _) _ _ R).
  assert (Q : BoundaryB short /\ HopB short /\ Ends_ short /\ Out_ short); [|tauto].
  split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|]. split.
  - intros g l s i a z f s' [[= <- <- <-]|[]] [[= <- <- <- <- <-]|[]] _. split; [reflexivity|]. split; [reflexivity|]. split; [intros F; destruct (gw_closing F)|]. apply Nat.leb_le. vm_compute. reflexivity.
  - intros g s i z s' [[= <- <-]|[]] [[= <- <- <-]|[]] _. reflexivity.
Qed.
Theorem cut_generated : In (gw, true, false) (gives_ short) /\ In (0, 0, len part_t, true, false) (files_ short) /\ len part_t < stop gw.
Proof. split; [now left|]. split; [now left|]. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.

(** ** A length that was written *)
Definition g5 := mkRinst 0 0 hello_r hello 0.
Definition some_t : bytes := firstn (len hello - 2) hello.
Definition some_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "5")] (B "hel") [].
Definition given5 : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [g5] false; XsWrite some_t; XsShut; XcArrive some_t; XcEnd EFin].
Lemma g5_framed : Framed g5.
Proof. exists (B "GET"), CKeep. exact hello_text. Qed.
Theorem short_claimed t r z m : 0 < z <= len some_t -> ~ Core (Wire (given5 ++ XcRead 0 r 0 z true m :: t)).
Proof.
  intros L. replace (given5 ++ XcRead 0 r 0 z true m :: t) with ((given5 ++ [XcRead 0 r 0 z true m]) ++ t) by (now rewrite <- app_assoc). apply hop_stays. intros C.
  assert (E1 : wrote_ given5 = len some_t) by (vm_compute; reflexivity). assert (E2 : S (len some_t) < stop g5) by (apply Nat.ltb_lt; vm_compute; reflexivity).
  destruct (k_line _ C (Claim None false (ri_at g5) (S (wrote_ given5)) Part true) (Claim (Some 0) false 0 z Whole true)) as (_ & _ & _ & _ & W).
  - apply (W_give _ given5 [XcRead 0 r 0 z true m] g5 true false); [reflexivity|now left|]. apply C_more; [exact g5_framed|]. rewrite E1. split; [apply Nat.ltb_lt; vm_compute; reflexivity|lia].
  - apply (W_file _ 0 0 z true (switched m)). unfold files_. rewrite flat_map_app. apply in_or_app. right. now left.
  - split; [reflexivity|]. cbn [c_from c_to]. change (ri_at g5) with 0. lia.
  - destruct (W eq_refl) as [W1 _]. cbn [c_to] in W1. rewrite E1 in W1. lia.
Qed.
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact hello_text | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Definition left5 := given5 ++ [XcClose].
Lemma left_run : exists b, XRun cl2 origin2 left5 b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 qa ga 0). { side. } step (XcWrite ga). { side. } step (XsArrive ga). { side. } step (XsTake 0 (Took qa) 0 (len ga) Reading false). { side. }
  step (XsAnswer 0 [g5] false). { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_answer c d k s _ hello_r hello _ _ _ _ _ _ _ _ _ _) end; yes. }
  step (XsWrite some_t). { plain; [|exact (fin_same _ _ _ _)|exists (B "lo"); vm_compute; reflexivity]. split; [exists (B "lo"); vm_compute; reflexivity|auto]. }
  step XsShut. { plain; [discriminate|exact (fin_same _ _ _ _)|exact I]. }
  step (XcArrive some_t). { side. }
  step (XcEnd EFin). { plain; [split; [reflexivity|discriminate]| |exact I]. intros _ _. split; [left; reflexivity|vm_compute; reflexivity]. }
  step XcClose. { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_close c d k s _) end; yes. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Theorem short_left : exists b, XRun cl2 origin2 left5 b /\ gens left5 = [g5] /\ wrote_ left5 < stop g5 /\ Core (Wire left5).
Proof.
  destruct left_run as (b & R). exists b. split; [exact R|]. split; [vm_compute; reflexivity|]. split; [apply Nat.ltb_lt; vm_compute; reflexivity|]. apply run_embeds in R. apply (hop_is _ _ _ (solid_std _) _ _ R).
  split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|]. split; [intros g l s i a z f s' _ []|intros g s i z s' _ []].
Qed.
Theorem head_still : ~ Core (Wire head_get).
Proof. exact core_sees. Qed.
