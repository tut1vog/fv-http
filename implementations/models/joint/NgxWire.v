(** * DELTA62: the decoder and the chunked coding of the theories

    [NgxContent] reads the octets of a chunked body one by one.  Here it is
    joined to [NgxChunked.ngx_chunked], which reads a whole text, and through
    it to the grammars of [theories/].  Octets only: no role, no state.  It stands in joint/ since the
    files of the grammar load some about HAProxy, which a role may not.

    - [wire_end]: the text has an end for [ngx_chunked], with the content [b]
      and the rest [r], if and only if the decoder comes to its end, for the
      first time, in front of [r], and [b] is what it marked;
    - [wire_exact]: the same without a rest;
    - [wire_open]: otherwise the decoder is at its end nowhere in the text;
    - [grammar_end]: so its end and its content are those of the grammar
      [Deviation.XChunked], with the two deviations of nginx.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Deviation NgxChunked.
From NginxFV Require SpecChunked.
From FvNgxBridge Require BridgeChunked ReqLineStep.
From FvNgxBridge Require Import IVNgxCallerRun.
From DMNginx Require Import NgxContent.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module BC := FvNgxBridge.BridgeChunked.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation bz := ReqLineStep.bz.

Lemma cut_two {T : Type} (a b u r : list T) : a ++ b = u ++ r -> length u <= length a -> exists c, a = u ++ c /\ r = c ++ b.
Proof.
  revert u. induction a as [|x a IH]; intros [|y u] E L; cbn in *; try lia; [exists []; auto|exists (x :: a); auto|]. injection E as -> E. destruct (IH u E) as (c & -> & ->); [lia|]. exists c. auto.
Qed.
(** The decoder ends with the last octet of [l], and not before. *)
Definition Ends_at (d : dst) (l : list Z) : Prop := after d l = DFin /\ forall v w, l = v ++ w -> w <> [] -> after d v <> DFin.
Definition Never (d : dst) (l : list Z) : Prop := forall v w, l = v ++ w -> after d v <> DFin.
Section WIRE.
Variable lim : nat.
Hypothesis Hlim : Z.of_nat lim = (CK.MAXOFF / 16)%Z.

Definition at_state (st : nst) (n : nat) : dst := DRun (BC.cm st) (Z.of_nat n).
Definition Meets (d : dst) (x : bytes) (o : nres) : Prop := match o with
  | NDone b r => exists u, x = u ++ r /\ Ends_at d (zs u) /\ zs b = picks (marks d (zs u)) (zs u) | _ => Never d (zs x) end.
Lemma zs_len x : length (zs x) = length x. Proof. apply length_map. Qed.
Lemma zs_app a b : zs (a ++ b) = zs a ++ zs b. Proof. apply map_app. Qed.
Lemma meets_byte d d' c x o : tick d (bz c) = (d', false) -> d <> DFin -> Meets d' x o -> Meets d (c :: x) o.
Proof.
  intros T N M. unfold Meets in *. assert (Nv : forall l, Never d' l -> Never d (bz c :: l)) by (intros l H [|y v] w E; cbn [app] in E; [exact N|]; injection E as <- E; cbn [after]; rewrite T; exact (H _ _ E)).
  destruct o as [b r| |]; [|apply Nv; exact M..]. destruct M as (u & -> & (E1 & E2) & E3). exists (c :: u). split; [reflexivity|]. change (zs (c :: u)) with (bz c :: zs u). split; [split|].
  - cbn [after]. rewrite T. exact E1.
  - intros [|y v] w E W; [exact N|]. cbn [app] in E. injection E as <- E. cbn [after]. rewrite T. exact (E2 _ _ E W).
  - cbn [marks picks]. rewrite T. exact E3.
Qed.
Lemma run_meets : forall f st n x, BC.Inv lim st n -> length x < f -> Meets (at_state st n) x (ngx_run lim f st n x).
Proof.
  induction f as [|f IH]; intros st n x I L; [lia|]. assert (Dn : st = StChunkData \/ st <> StChunkData) by (destruct st; auto; right; discriminate). destruct Dn as [->|Dn].
  - cbn [BC.Inv] in I. cbn [ngx_run]. assert (As : at_state StChunkData n = DRun (CK.adjust CK.CData (Z.of_nat n)) (Z.of_nat n)) by (unfold at_state; cbn; rewrite (proj2 (Z.eqb_neq _ _)) by lia; reflexivity). rewrite As.
    assert (Sh : forall v, length v <= n -> after (DRun (CK.adjust CK.CData (Z.of_nat n)) (Z.of_nat n)) v <> DFin) by (intros v Lv; destruct (take_reads v (Z.of_nat n)) as (-> & _); [unfold PL.blen; lia|discriminate]).
    destruct (length x <? n) eqn:Lx.
    + apply Nat.ltb_lt in Lx. cbn [Meets]. intros v w E. apply Sh. apply (f_equal (@length Z)) in E. rewrite zs_len, length_app in E. lia.
    + apply Nat.ltb_ge in Lx. specialize (IH StAfterData 0 (skipn n x) Logic.I ltac:(rewrite length_skipn; lia)). set (h := firstn n x) in *. assert (Lh : length h = n) by (unfold h; rewrite length_firstn; lia). assert (Ex : x = h ++ skipn n x) by (symmetry; apply firstn_skipn). set (t := skipn n x) in *. clearbody h t. subst x.
      destruct (take_reads (zs h) (Z.of_nat n)) as (T1 & T2); [unfold PL.blen; rewrite zs_len; lia|]. unfold PL.blen in T1. rewrite zs_len, Lh, Z.sub_diag in T1. set (d := DRun (CK.adjust CK.CData (Z.of_nat n)) (Z.of_nat n)) in *. change (DRun (CK.adjust CK.CData 0) 0) with (at_state StAfterData 0) in T1.
      assert (Nv : forall v w, zs h ++ v = w -> Never (at_state StAfterData 0) v -> Never d w).
      { intros v w <- H p q E. destruct (Nat.le_gt_cases (length p) (length (zs h))) as [G|G]; [apply Sh; rewrite zs_len in G; lia|]. symmetry in E. destruct (cut_two _ _ _ _ E ltac:(lia)) as (c & -> & Ec). rewrite after_app, T1. exact (H _ _ Ec). }
      destruct (ngx_run lim f StAfterData 0 t) as [b r| |]; cbn [Meets] in *; [|eapply Nv; [symmetry; apply zs_app|exact IH]..].
      destruct IH as (u & -> & (E1 & E2) & E3). exists (h ++ u). split; [apply app_assoc|]. rewrite !zs_app. split; [split|].
      * rewrite after_app, T1. exact E1.
      * intros p q E W. destruct (Nat.le_gt_cases (length p) (length (zs h))) as [G|G]; [apply Sh; rewrite zs_len in G; lia|]. symmetry in E. destruct (cut_two _ _ _ _ E ltac:(lia)) as (c & -> & Ec). rewrite after_app, T1. exact (E2 _ _ Ec W).
      * rewrite marks_app, picks_app by apply marks_len. rewrite T1, T2, E3. reflexivity.
  - assert (Nf : at_state st n <> DFin) by discriminate. destruct x as [|c x].
    + assert (E : ngx_run lim (S f) st n [] = if size_cap lim <? n then NError else NAgain) by (destruct st; reflexivity || congruence). rewrite E. assert (N : Never (at_state st n) (zs [])) by (intros v w Q; symmetry in Q; apply app_eq_nil in Q as (-> & _); exact Nf). destruct (size_cap lim <? n); exact N.
    + rewrite (run_cons lim f st n c x Dn). pose proof (BC.step_corr lim Hlim st n c Dn) as C.
      assert (T : tick (at_state st n) (bz c) = (match ngx_step lim st n c with SNext st' s' => at_state st' s' | SDone => DFin | SInvalid => DBad end, false)).
      { unfold at_state. assert (Q : BC.cm st <> CK.CData) by (destruct st; discriminate || congruence). unfold tick. destruct (BC.cm st) eqn:Ec; try congruence; rewrite C; destruct (ngx_step lim st n c); reflexivity. }
      destruct (ngx_step lim st n c) as [st' s'| |] eqn:Es.
      * apply (meets_byte _ _ _ _ _ T Nf). apply IH; [exact (BC.step_inv lim _ _ _ _ _ I Es)|cbn in L; lia].
      * apply (meets_byte _ _ _ _ _ T Nf). exists []. split; [reflexivity|]. split; [split; [reflexivity|]|reflexivity]. intros [|? v] [|? w] E W; try discriminate E. congruence.
      * apply (meets_byte _ _ _ _ _ T Nf). cbn [Meets]. intros v w _. replace (after DBad v) with DBad; [discriminate|]. clear. induction v as [|z v IH]; [reflexivity|exact IH].
Qed.
Lemma chunked_meets x : Meets d0 x (ngx_chunked lim x). Proof. apply (run_meets (S (length x)) StChunkStart 0 x Logic.I). lia. Qed.
(** The first end is one place. *)
Lemma ends_once x u r u' r' : x = u ++ r -> x = u' ++ r' -> Ends_at d0 (zs u) -> Ends_at d0 (zs u') -> u = u' /\ r = r'.
Proof.
  intros -> E (A1 & A2) (B1 & B2). destruct (Nat.le_ge_cases (length u') (length u)) as [L|L].
  - destruct (cut_two _ _ _ _ E L) as ([|z c] & -> & ->); [rewrite app_nil_r; auto|]. exfalso. exact (A2 (zs u') (zs (z :: c)) (zs_app _ _) ltac:(discriminate) B1).
  - symmetry in E. destruct (cut_two _ _ _ _ E L) as ([|z c] & -> & ->); [rewrite app_nil_r; auto|]. exfalso. exact (B2 (zs u) (zs (z :: c)) (zs_app _ _) ltac:(discriminate) A1).
Qed.
Theorem wire_end x b r : ngx_chunked lim x = NDone b r <-> exists u, x = u ++ r /\ Ends_at d0 (zs u) /\ zs b = picks (marks d0 (zs u)) (zs u).
Proof.
  pose proof (chunked_meets x) as M. split; [intros E; rewrite E in M; exact M|]. intros (u & Ex & En & Eb).
  destruct (ngx_chunked lim x) as [b' r'| |]; cbn [Meets] in M; [|exfalso; refine (M (zs u) (zs r) _ (proj1 En)); rewrite Ex; apply zs_app..].
  destruct M as (u' & Ex' & En' & Eb'). destruct (ends_once _ _ _ _ _ Ex Ex' En En') as (<- & <-). rewrite <- Eb' in Eb. apply ReqLineStep.zs_inj in Eb. subst b'. reflexivity.
Qed.
Theorem wire_exact l b : ngx_chunked lim l = NDone b [] <-> Ends_at d0 (zs l) /\ zs b = picks (marks d0 (zs l)) (zs l).
Proof. rewrite wire_end. split; [intros (u & -> & H); rewrite app_nil_r; exact H|intros H; exists l; rewrite app_nil_r; auto]. Qed.
Theorem wire_open x : (forall b r, ngx_chunked lim x <> NDone b r) -> Never d0 (zs x).
Proof. intros N. pose proof (chunked_meets x) as M. destruct (ngx_chunked lim x) as [b r| |]; [destruct (N b r eq_refl)|exact M..]. Qed.
Theorem grammar_end p x b r : bare_cr_chunk p = false ->
  XChunked (nginx_dev lim) p x b r <-> exists u, x = u ++ r /\ Ends_at d0 (zs u) /\ zs b = picks (marks d0 (zs u)) (zs u).
Proof. intros H. rewrite <- wire_end. symmetry. exact (ngx_refines lim p x b r H). Qed.
End WIRE.
