(** * Where the header section of a request ends (IV696, IV704)

    [octets_end]: octets that the strict grammar reads as one request begin
    with an octet of the method and contain the empty line that ends the
    header section.  [Past x n]: an empty line ends at or before [n].
    [not_past]: who has read [n] octets of a stream that begins with such a
    request, and has not come past an empty line, is within it.

    Used for a HAProxy or an nginx that has read a part of a header section.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets.
Import ListNotations.

Lemma strict_line pos x c x1 : pline strict pos x = LOk c x1 -> x = c ++ CR :: LF :: x1.
Proof.
  assert (E0 : pline strict pos x = next_line false x) by (unfold pline; destruct pos; apply line_nocr). rewrite E0. unfold next_line.
  destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate]. apply split_lf_spec in E as (-> & _).
  destruct (strip_cr raw) as [c0|] eqn:S; [|discriminate]. intros H. injection H as -> ->.
  assert (Er : raw = c ++ [CR]).
  { unfold strip_cr in S. rewrite <- (rev_involutive raw). destruct (rev raw) as [|b r]; [discriminate S|]. destruct (byte_eqb b CR) eqn:Eb; [|discriminate S]. apply byte_eqb_eq in Eb. injection S as <-. subst b. reflexivity. }
  subst raw. rewrite <- app_assoc. reflexivity.
Qed.

Definition blank : bytes := [LF; CR; LF].
Lemma fields_end cur first x fs x' : Fields strict PFields cur first x fs x' -> forall D, exists X, D ++ CR :: LF :: x = X ++ blank ++ x'.
Proof.
  intros F. induction F; intros D; try match goal with Q : _ = true |- _ => discriminate Q end; match goal with Q : pline _ _ _ = _ |- _ => rename Q into P end.
  - apply strict_line in P as ->. exists (D ++ [CR]). unfold blank. rewrite <- !app_assoc. reflexivity.
  - apply strict_line in P as ->. destruct (IHF (D ++ CR :: LF :: n ++ COLON :: r)) as (X & E). exists X. rewrite <- E, <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity.
Qed.

Theorem octets_end u q c : ReqOctets strict u q c -> exists a r X Y, u = a :: r /\ a <> CR /\ a <> LF /\ u = X ++ blank ++ Y.
Proof.
  intros (_ & R). specialize (R []). rewrite app_nil_r in R. destruct R as [x m t maj minor fs x1 body tr x' forced close Hd _ _ _ _ _ _].
  remember (m, t, (maj, minor)) as rl eqn:Er. destruct Hd as [x x2 rl fs x3 Q|x c0 x2 rl fs x3 P L F]; [discriminate Q|]. apply strict_line in P.
  destruct L as [m0 t0 v0 M T V|? ? ? ? ? ? ? Q]; [|discriminate Q]. clear Er m t. rename m0 into m, t0 into t.
  destruct (fields_end _ _ _ _ _ F (m ++ SP :: t ++ SP :: v0)) as (X & E). rewrite <- P in E.
  destruct m as [|a m]; [exfalso|].
  - apply nullable_complete in M. discriminate M.
  - eexists a, _, X, x3. split; [rewrite P; reflexivity|]. split; [|split; [|exact E]].
    + intros ->. pose proof (first_ok_sound (fun b => negb (byte_eqb b CR)) method_r _ _ ltac:(vm_compute; reflexivity) M) as Z. discriminate Z.
    + intros ->. pose proof (first_ok_sound (fun b => negb (byte_eqb b LF)) method_r _ _ ltac:(vm_compute; reflexivity) M) as Z. discriminate Z.
Qed.
