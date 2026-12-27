(** * IV725: a response is read from its own octets

    [HapRespSrc.reads1_app]: what HAProxy takes for a response stays that
    if more octets follow.  Here is the other direction: it stays that if
    what follows is taken away ([reads1_cut]).  So the octets [t] of a
    response are enough to read it, and the reason text too ([why_cut]).
    With both, a reading does not depend on what stands behind it.

    General in the octets; only the model [HapResp.hap_resp] is spoken of.
    No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HapHeaders HapChunked.
From FvHttp Require HapResp HapReq.
From IVLife Require Import HapRelay HapRespSrc.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Lemma prun_cut x : forall st v c w r, HapResp.prun st x = HapResp.PDone v c w r -> exists a, x = a ++ r /\ forall z, HapResp.prun st (a ++ z) = HapResp.PDone v c w z.
Proof.
  induction x as [|b x IH]; intros st v c w r E; cbn [HapResp.prun] in E; [discriminate E|]. destruct (HapResp.pstep st b) eqn:S.
  - destruct (IH _ _ _ _ _ E) as (a & -> & A). exists (b :: a). split; [reflexivity|]. intros z. cbn [app HapResp.prun]. rewrite S. apply A.
  - injection E as <- <- <- <-. exists [b]. split; [reflexivity|]. intros z. cbn [app HapResp.prun]. rewrite S. reflexivity.
  - discriminate E.
Qed.
Lemma hrun_cut tlr f : forall st s acc x s' fs r, hrun tlr f st s acc x = HDone s' fs r -> exists a, x = a ++ r /\ forall f' z, length a <= f' -> hrun tlr f' st s acc (a ++ z) = HDone s' fs z.
Proof.
  induction f as [|f IH]; intros st s acc x s' fs r E; [discriminate E|]. destruct x as [|c x]; [discriminate E|]. rewrite hrun_cons in E.
  assert (G : forall k s0 acc0, hgo tlr f x k s0 acc0 = HDone s' fs r -> exists a, x = a ++ r /\ forall f' z, length a <= f' -> hgo tlr f' (a ++ z) k s0 acc0 = HDone s' fs z).
  { clear E. induction k as [st'| | |fl k IK]; intros s0 acc0 E; cbn [hgo] in E.
    - destruct (IH _ _ _ _ _ _ _ E) as (a & -> & A). exists a. split; [reflexivity|]. intros f' z L. cbn [hgo]. exact (A f' z L).
    - injection E as <- <- <-. exists []. split; [reflexivity|]. reflexivity.
    - discriminate E.
    - destruct (index tlr s0 fl) as [(s1, o)|] eqn:I; [|discriminate E]. destruct (IK _ _ E) as (a & -> & A). exists a. split; [reflexivity|]. intros f' z L. cbn [hgo]. rewrite I. exact (A f' z L). }
  destruct (G _ _ _ E) as (a & -> & A). exists (c :: a). split; [reflexivity|]. intros [|f'] z L; [cbn in L; lia|]. cbn [app]. rewrite hrun_cons. apply A. cbn in L. lia.
Qed.
Lemma headers_cut tlr s x s' fs r : hap_headers tlr s x = HDone s' fs r -> exists a, x = a ++ r /\ forall z, hap_headers tlr s (a ++ z) = HDone s' fs z.
Proof. intros E. destruct (hrun_cut _ _ _ _ _ _ _ _ _ E) as (a & -> & A). exists a. split; [reflexivity|]. intros z. apply A. rewrite length_app. lia. Qed.
Lemma hsize_cut x : forall acc n r, hsize acc x = SzOk n r -> exists a c r', x = a ++ c :: r' /\ r = c :: r' /\ forall z, hsize acc (a ++ c :: z) = SzOk n (c :: z).
Proof.
  induction x as [|c x IH]; intros acc n r E; cbn [hsize] in E; [discriminate E|]. destruct (hexval c) as [d|] eqn:H.
  - cbv zeta in E. destruct (chunk_max <=? acc * 16 + d)%N eqn:M; [discriminate E|]. destruct (IH _ _ _ E) as (a & c' & r' & -> & -> & A). exists (c :: a), c', r'. split; [reflexivity|]. split; [reflexivity|]. intros z. cbn [app hsize]. rewrite H. cbv zeta. rewrite M. apply A.
  - injection E as <- <-. exists [], c, x. split; [reflexivity|]. split; [reflexivity|]. intros z. cbn [app hsize]. rewrite H. reflexivity.
Qed.
Lemma escan_cut x : forall st r, escan st x = ExCR r -> exists c a, x = c :: a ++ r /\ forall z, escan st (c :: a ++ z) = ExCR z.
Proof.
  induction x as [|c x IH]; intros st r E; cbn [escan] in E; [discriminate E|]. destruct (byte_eqb c CR) eqn:B.
  - destruct (eacc st) eqn:Ea; [|discriminate E]. injection E as <-. exists c, []. split; [reflexivity|]. intros z. cbn [app escan]. rewrite B, Ea. reflexivity.
  - destruct (estep st c) as [st'|] eqn:S; [|discriminate E]. destruct (IH _ _ E) as (c' & a & -> & A). exists c, (c' :: a). split; [reflexivity|]. intros z. cbn [app]. cbn [escan]. rewrite B, S. apply A.
Qed.
Lemma line_cut x n r : chunk_line x = LnOk n r -> exists a, x = a ++ r /\ forall z, chunk_line (a ++ z) = LnOk n z.
Proof.
  destruct x as [|c x]; [discriminate|]. unfold chunk_line. destruct (is_hexdig c) eqn:H; [|discriminate]. destruct (hsize 0 (c :: x)) as [m y| |] eqn:S; try discriminate.
  destruct (hsize_cut _ _ _ _ S) as (a & c1 & y' & E & -> & A). destruct (escan (ETop false) (c1 :: y')) as [w| |] eqn:X; try discriminate. destruct (escan_cut _ _ _ X) as (c2 & a2 & E2 & A2). injection E2 as <- ->.
  destruct w as [|d w]; [discriminate|]. destruct (byte_eqb d LF) eqn:D; [|discriminate]. intros Q. injection Q as <- <-. exists (a ++ c1 :: a2 ++ [d]). split.
  - rewrite E. rewrite <- !app_assoc. cbn [app]. rewrite <- app_assoc. reflexivity.
  - intros z. rewrite <- !app_assoc. cbn [app]. rewrite <- app_assoc. cbn [app]. destruct (a ++ c1 :: a2 ++ d :: z) as [|c0 q] eqn:Q; [destruct a; discriminate Q|].
    assert (c0 = c) as -> by (destruct a; cbn [app] in *; injection E as -> _; injection Q as <- _; reflexivity). rewrite H, <- Q, A, A2, D. reflexivity.
Qed.
Lemma crun_cut f : forall x b tr r, crun f x = CDone b tr r -> exists a, x = a ++ r /\ forall f' z, length a <= f' -> crun f' (a ++ z) = CDone b tr z.
Proof.
  induction f as [|f IH]; intros x b tr r E; [discriminate E|]. cbn [crun] in E. destruct (chunk_line x) as [n y| |] eqn:L; try discriminate E. destruct (line_cut _ _ _ L) as (a & -> & A).
  assert (La : 0 < length a) by (destruct a; [specialize (A []); discriminate A|cbn; lia]).
  destruct (n =? 0)%N eqn:N0.
  - unfold trailers in E. destruct (hap_headers true ix0 y) as [s fs r'| |] eqn:H; try discriminate E. match type of E with (if ?b then _ else _) = _ => destruct b eqn:F end; [discriminate E|]. injection E as <- <- <-. destruct (headers_cut _ _ _ _ _ _ H) as (a2 & -> & A2).
    exists (a ++ a2). rewrite app_assoc. split; [reflexivity|]. intros [|f'] z Lf; [rewrite length_app in Lf; lia|]. cbn [crun]. rewrite <- app_assoc, A, N0. unfold trailers. rewrite A2, F. reflexivity.
  - cbv zeta in E. set (k := N.to_nat n) in *. destruct (skipn k y) as [|c1 [|c2 z']] eqn:S; [discriminate E|destruct (byte_eqb c1 CR); discriminate E|]. destruct (byte_eqb c1 CR) eqn:B1; [|discriminate E]. destruct (byte_eqb c2 LF) eqn:B2; [|discriminate E].
    destruct (crun f z') as [b' tr' r'| |] eqn:C; try discriminate E. injection E as <- <- <-. destruct (IH _ _ _ _ C) as (a2 & -> & A2).
    assert (Lk : length (firstn k y) = k). { apply firstn_length_le. destruct (Nat.le_gt_cases k (length y)); [assumption|]. rewrite skipn_all2 in S by lia. discriminate S. }
    exists (a ++ firstn k y ++ c1 :: c2 :: a2). split.
    + rewrite <- !app_assoc. f_equal. rewrite <- (firstn_skipn k y) at 1. rewrite S. reflexivity.
    + intros [|f'] z Lf; [rewrite length_app in Lf; lia|]. cbn [crun]. rewrite <- !app_assoc, A, N0. cbv zeta. fold k. rewrite skipn_app, firstn_app, Lk, Nat.sub_diag, skipn_all2 by lia. cbn [app skipn firstn]. rewrite B1, B2, A2.
      * rewrite (firstn_all2 (n := k)) by lia. rewrite app_nil_r. reflexivity.
      * rewrite !length_app in Lf. cbn [length] in Lf. lia.
Qed.
Lemma chunked_cut x b tr r : hap_chunked x = CDone b tr r -> exists a, x = a ++ r /\ forall z, hap_chunked (a ++ z) = CDone b tr z.
Proof. intros E. destruct (crun_cut _ _ _ _ _ E) as (a & -> & A). exists a. split; [reflexivity|]. intros z. apply A. rewrite length_app. lia. Qed.

Theorem reads1_cut q11 m t rest r rest' : Reads1 q11 m t rest r -> Reads1 q11 m t rest' r.
Proof.
  intros (E & (v & w & x & P) & L). destruct (prun_cut _ _ _ _ _ _ P) as (a & Ea & A). unfold HapResp.hap_resp in E. cbn [HapResp.hap_resp_go] in E. rewrite P in E.
  destruct (hap_headers false ix0r x) as [s fs x2| |] eqn:H; try discriminate E. destruct (headers_cut _ _ _ _ _ _ H) as (a2 & -> & A2).
  destruct (negb _) eqn:N; [discriminate E|]. pose proof L as L'. apply Nat.ltb_ge in L'. rewrite L' in E. cbn [andb] in E. destruct (_ || _) eqn:T; [discriminate E|].
  assert (X : exists a3, x2 = a3 ++ rest /\ forall y, HapResp.hap_resp false q11 m (a ++ a2 ++ a3 ++ y) = HapResp.HRAccept (rp_vsn r) (rp_code r) (rp_fields r) (rp_body r) (rp_trail r) y (rp_close r)).
  { assert (Go : forall a3 y, HapResp.hap_resp false q11 m (a ++ a2 ++ a3 ++ y) = HapResp.hap_resp_go (S (length (a ++ a2 ++ a3 ++ y))) false q11 m (a ++ a2 ++ a3 ++ y)) by reflexivity.
    destruct ((rp_code r =? 204) || (rp_code r =? 304) || _) eqn:Nb.
    - injection E as <- <- <- <- <- <-. exists []. split; [reflexivity|]. intros y. rewrite Go. cbn [HapResp.hap_resp_go app]. rewrite A, A2, N, L'. cbn [andb]. rewrite T, Nb. reflexivity.
    - destruct (ix_te s) eqn:Te.
      + destruct (hap_chunked x2) as [b tr r'| |] eqn:Ck; try discriminate E. destruct (chunked_cut _ _ _ _ Ck) as (a3 & -> & A3). injection E as <- <- <- <- <- <-. exists a3. split; [reflexivity|].
        intros y. rewrite Go. cbn [HapResp.hap_resp_go]. rewrite A, A2, N, L'. cbn [andb]. rewrite T, Nb, Te, A3. reflexivity.
      + destruct (ix_clen s) as [n|] eqn:Cl; [|discriminate E]. cbv zeta in E. destruct (Nat.ltb_spec (length x2) (N.to_nat n)) as [Q|Q]; [discriminate E|]. injection E as <- <- <- <- <- <-. exists (firstn (N.to_nat n) x2). split; [symmetry; apply firstn_skipn|].
        intros y. rewrite Go. cbn [HapResp.hap_resp_go]. rewrite A, A2, N, L'. cbn [andb]. rewrite T, Nb, Te, Cl. cbv zeta.
        assert (Ln : length (firstn (N.to_nat n) x2) = N.to_nat n) by (apply firstn_length_le; exact Q). destruct (Nat.ltb_spec (length (firstn (N.to_nat n) x2 ++ y)) (N.to_nat n)) as [Q'|_]; [rewrite length_app in Q'; lia|].
        rewrite firstn_app, skipn_app, Ln, Nat.sub_diag, (skipn_all2 (n := N.to_nat n)) by lia. rewrite (firstn_all2 (n := N.to_nat n)) by lia. cbn [firstn skipn app]. rewrite app_nil_r. reflexivity. }
  destruct X as (a3 & -> & A3). assert (Et : t = a ++ a2 ++ a3) by (apply (app_inv_tail rest); rewrite Ea, <- !app_assoc; reflexivity). subst t.
  split; [rewrite <- !app_assoc; apply A3|]. split; [exists v, w, (a2 ++ a3 ++ rest'); rewrite <- !app_assoc; apply A|exact L].
Qed.
(** The reason text goes with the octets. *)
Theorem why_cut q11 m t rest r v why x rest' : Reads1 q11 m t rest r -> HapResp.prun HapResp.PBefore (t ++ rest) = HapResp.PDone v (rp_code r) why x -> exists x', HapResp.prun HapResp.PBefore (t ++ rest') = HapResp.PDone v (rp_code r) why x'.
Proof.
  intros R P. destruct (reads1_cut _ _ _ _ _ [] R) as (_ & (v0 & w0 & x0 & P0) & _). pose proof (prun_app _ _ _ _ _ _ rest P0) as Q. rewrite app_nil_r in Q. rewrite P in Q. injection Q as -> -> _.
  pose proof (prun_app _ _ _ _ _ _ rest' P0) as Q'. rewrite app_nil_r in Q'. eauto.
Qed.
