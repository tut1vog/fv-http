(** * IV1339-IV1341 (file SameHead): the head and the body of a response to
      the client are of one response upstream

    A head decides how the body behind it is read.  It is not a source of the
    values of the body ([TakenFrom]), and so nothing of it is on record for
    them.  That it is the right head is shown here by itself.  It does not
    follow from this, that both were for the same request: one request can
    have more than one response, an interim one and a final one, or that of an
    attempt that was given up.

    - [eats]: how far a body was read, piece after piece, each piece on the
      octets that had come by then;
    - [Framed]: the frame that nginx reads on with is what is left of the one
      which the head at the beginning of that same row says;
    - [px_framed] (IV1339): so it is in every state in which a body is read,
      also when the head came long before, and whatever came in between;
    - [wrote_row] (IV1340): in one step, whatever an octet was taken from lies
      in the row [m] that [p_src] has for its response; and either the head of
      that row was read in this step, or the frame is from it;
    - [account_row] (IV1341): so it is along an execution of nginx in front
      of nginx, for an octet that was made at any moment;
      [same_instance]: and for two octets of one response, of the head or of
      the body, it is the very same row, with the very same head.
      No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import Facts Compose Hist CommFacts.
From DMNginx Require Import NgxSide NgxOrigin NgxFacts.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMNgxProxy Require NgxProxyChunk.
From DMJoint Require RespHead PassOn.
From DMJoint Require Import RespAgree.
From IVPair Require Import ConnDrawn TakenFrom.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** Of the octets [w] behind a head, [n] have been read with [f0] to begin
    with, and [f] is left. *)
Inductive eats (f0 : frame) (w : list Z) : nat -> frame -> Prop :=
| EsNone : eats f0 w 0 f0
| EsMore n f a z m y f' : eats f0 w n f -> skipn n w = a ++ z -> eat f a m y f' -> eats f0 w (n + m) f'.
Definition head_len (w : list Z) (n : nat) : Prop := n <= length w.
Lemma eats_len f0 w n f : eats f0 w n f -> n <= length w.
Proof.
  induction 1 as [|n f a z m y f' _ IH E T]; [lia|]. apply eat_end in T. assert (length (skipn n w) = length a + length z) by (rewrite E, length_app; reflexivity). rewrite length_skipn in *. lia.
Qed.
Lemma eats_grow f0 w x n f : eats f0 w n f -> eats f0 (w ++ x) n f.
Proof.
  induction 1 as [|n f a z m y f' T IH E Et]; [constructor|]. eapply EsMore; [exact IH| |exact Et]. pose proof (eats_len _ _ _ _ T). rewrite skipn_app, E. replace (n - length w) with 0 by lia. cbn [skipn]. rewrite <- app_assoc. reflexivity.
Qed.
(** The row [r] on [u] begins with the head [h]. *)
Definition Head_of (u : uconn) (r : rd) (h : uhead) : Prop := read_head (skipn (r_beg r) (u_got u)) = Some h.
Definition Framed_by (u : uconn) (r : rd) (h : uhead) (f : frame) (c : coding) (cl : bool) (b : nat) : Prop := exists d hd ver fr mk n,
  decide_head h = Some d /\ cl = de_close d /\ down_code hd (uh_code h) ver d = (c, fr, mk) /\ eats (up_frame hd (uh_code h) d) (skipn (r_beg r + uh_len h) (u_got u)) n f /\ b = r_beg r + uh_len h + n.
Lemma head_grow u u' r r' h x : r_beg r <= length (u_got u) -> u_got u' = u_got u ++ x -> r_beg r' = r_beg r -> Head_of u r h -> Head_of u' r' h.
Proof. unfold Head_of. intros L -> -> E. rewrite skipn_app. exact (proj1 (RespHead.head_more _ _ _ E)). Qed.
Lemma framed_grow u u' r r' h x f c cl b : r_beg r <= length (u_got u) -> Head_of u r h -> u_got u' = u_got u ++ x -> r_beg r' = r_beg r -> Framed_by u r h f c cl b -> Framed_by u' r' h f c cl b.
Proof.
  intros L Hd E Er (d & hd & ver & fr & mk & n & D & C & Dc & Es & B). exists d, hd, ver, fr, mk, n. rewrite E, Er. repeat split; auto. rewrite skipn_app. apply eats_grow. exact Es.
Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Prun := (prun cd host).
Definition Framed_state (p : pst) : Prop := forall x k f c cl u, p_tx p = Some x -> t_ph x = TBody k f c cl -> nth_error (p_cs p) k = Some u ->
  exists l r h, u_rd u = l ++ [r] /\ r_end r = None /\ Head_of u r h /\ Framed_by u r h f c cl (u_used u).
Lemma framed_keep n n' cs t t' sr sr' j u u' x : Framed_state (P n cs t sr) -> Prun (P n cs t sr) -> nth_error cs j = Some u -> u_got u' = u_got u ++ x -> u_used u' = u_used u -> u_rd u' = u_rd u ->
  (forall y k f c cl, t' = Some y -> t_ph y = TBody k f c cl -> exists y0, t = Some y0 /\ t_ph y0 = TBody k f c cl) -> Framed_state (P n' (setn j u' cs) t' sr').
Proof.
  intros F R E G U Rd T y k f c cl v Et Ph Ev. cbn [p_tx p_cs] in *. destruct (T _ _ _ _ _ Et Ph) as (y0 & Et0 & Ph0). destruct (setn_find _ _ _ _ _ _ E Ev) as [(-> & ->)|(_ & Ev')]; [|exact (F y0 k f c cl v Et0 Ph0 Ev')].
  destruct (F y0 _ _ _ _ _ Et0 Ph0 E) as (l & r & h & Q & Op & Hd & Fb). assert (L : r_beg r <= length (u_got u)).
  { pose proof (ro_beg _ (px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ E) (length l) r ltac:(rewrite Q; apply snoc_at)). pose proof (px_reach _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ E). lia. }
  exists l, r, h. rewrite Rd, U. split; [exact Q|]. split; [exact Op|]. split; [exact (head_grow _ _ _ _ _ _ L G eq_refl Hd)|exact (framed_grow _ _ _ _ _ _ _ _ _ _ L Hd G eq_refl Fb)].
Qed.
(** IV1339 *)
Theorem px_framed p : Prun p -> Framed_state p.
Proof.
  induction 1 as [|p p' R F S]; [intros x k f c cl u E; discriminate E|]. pose proof S as S0. destruct S;
    try (intros y k0 f0 c0 cl0 v Et Ph Ev; cbn [p_tx p_cs] in *; discriminate Et || (injection Et as <-; discriminate Ph) || fail);
    try (refine (framed_keep _ _ _ _ _ _ _ _ _ _ [] F R ltac:(eassumption) _ _ _ _); [symmetry; apply app_nil_r|reflexivity|reflexivity|intros y0 k0 f0 c0 cl0 Et Ph; first [discriminate Et|exists y0; auto; fail|injection Et as <-; first [discriminate Ph|eexists; split; [reflexivity|exact Ph]]]]; fail).
  - (* the client's side *) intros y k0 f0 c0 cl0 v Et Ph Ev. exact (F y k0 f0 c0 cl0 v Et Ph Ev).
  - (* octets come *) refine (framed_keep _ _ _ _ _ _ _ _ _ _ y F R H0 _ _ _ _); try reflexivity. intros y0 k0 f0 c0 cl0 Et Ph. exists y0. auto.
  - (* the head *) intros y k0 f0 c0 cl0 v Et Ph Ev. cbn [p_tx p_cs] in *. injection Et as <-. cbn [t_ph] in Ph. fold f in Ph. destruct (over f) eqn:Ov; [discriminate Ph|]. injection Ph as <- <- <- <-. rewrite (setn_at _ _ _ _ H) in Ev. injection Ev as <-.
    exists (u_rd u). eexists _, h. split; [reflexivity|]. split; [reflexivity|]. unfold Head_of. cbn [r_beg reads u_got u_used]. split; [exact H0|].
    exists d, (is_head m), (lo_version l), fr, mk, 0. split; [exact H3|]. split; [reflexivity|]. split; [exact H7|]. split; [constructor|]. cbn [r_beg]. lia.
  - (* the body *) intros y0 k0 f0 c0 cl0 v Et Ph Ev. cbn [p_tx p_cs] in *. injection Et as <-. cbn [t_ph] in Ph. destruct (over f') eqn:Ov; [discriminate Ph|]. injection Ph as <- <- <- <-. rewrite (setn_at _ _ _ _ H) in Ev. injection Ev as <-.
    destruct (F _ k f c cl u eq_refl eq_refl H) as (l & r & h & Q & Op & Hd & (d & hd & ver & fr & mk & n0 & D & C & Dc & Es & B)). exists l, r, h. cbn [reads u_rd u_got u_used]. split; [exact Q|]. split; [exact Op|]. split; [exact Hd|].
    exists d, hd, ver, fr, mk, (n0 + m). repeat split; auto; [|lia]. eapply EsMore; [exact Es| |exact H0]. rewrite app_nil_r, skipn_skipn. unfold there. f_equal. lia.
Qed.

(** *** One step *)
Lemma holds_one u i j r r' a : Rows u -> nth_error (u_rd u) i = Some r -> nth_error (u_rd u) j = Some r' -> Holds u r a -> Holds u r' a -> i = j.
Proof.
  intros [_ E O] I J [A1 A2] [B1 B2]. unfold rd_to in *. destruct (Nat.lt_trichotomy i j) as [L|[L|L]]; [|exact L|]; exfalso.
  - destruct (O _ _ _ _ L I J) as (e & Q & Le). rewrite Q in A2. lia.
  - destruct (O _ _ _ _ L J I) as (e & Q & Le). rewrite Q in B2. lia.
Qed.
(** By which head the octets from [b] on, taken in the step from [p], were
    read: by their own, or by the one that began the row. *)
Definition By_head (p : pst) (k : nat) (u : uconn) (r : rd) (h : uhead) (b : nat) : Prop :=
  b = r_beg r \/ exists x f c cl, p_tx p = Some x /\ t_ph x = TBody k f c cl /\ Framed_by u r h f c cl b.
Lemma step_row p p' k u u' : Prun p -> Pstep p p' -> nth_error (p_cs p) k = Some u -> nth_error (p_cs p') k = Some u' -> u_used u < u_used u' -> length (texts (s_resp (p_n p))) < length (texts (s_resp (p_n p'))) ->
  exists m r h, nth_error (u_rd u') m = Some r /\ r_beg r <= u_used u /\ u_used u' <= rd_to u' r /\ Head_of u' r h /\ By_head p k u' r h (u_used u).
Proof.
  intros R S E E' Lt T. pose proof (px_framed _ R) as Fr. destruct S; cbn [p_n p_cs] in *; try lia;
    try (rewrite E in E'; injection E' as <-; lia);
    try (match goal with Q : nth_error _ ?k0 = Some _ |- _ => destruct (setn_find _ _ _ _ _ _ Q E') as [(-> & ->)|(_ & E1)]; [rewrite Q in E; injection E as ->; cbn [closed reads u_used] in Lt; lia|rewrite E in E1; injection E1 as <-; lia] end).
  - (* the head *) destruct (setn_find _ _ _ _ _ _ H E') as [(-> & ->)|(_ & E1)]; [|rewrite E in E1; injection E1 as <-; lia]. rewrite H in E. injection E as ->. cbn [reads u_used] in *.
    exists (length (u_rd u)). eexists _, h. split; [apply snoc_at|]. cbn [r_beg]. split; [apply le_n|]. split; [unfold rd_to; cbn; destruct (over f); lia|]. split; [exact H0|]. left. reflexivity.
  - (* the body *) destruct (setn_find _ _ _ _ _ _ H E') as [(-> & ->)|(_ & E1)]; [|rewrite E in E1; injection E1 as <-; lia]. rewrite H in E. injection E as ->. cbn [reads u_used] in *.
    destruct (Fr _ _ f c cl u eq_refl eq_refl H) as (l & r & h & Q & Op & Hd & Fb). assert (Rb : r_beg r <= u_used u) by (apply (ro_beg _ (px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ H) (length l)); rewrite Q; apply snoc_at).
    exists (length l), (if over f' then Rd (r_beg r) (Some (u_used u + m)) (r_fin r) (r_for r) else r), h. cbn [u_rd]. split; [destruct (over f'); rewrite Q; [rewrite fin_snoc, Op; apply snoc_at|apply snoc_at]|].
    assert (Be : r_beg (if over f' then Rd (r_beg r) (Some (u_used u + m)) (r_fin r) (r_for r) else r) = r_beg r) by (destruct (over f'); reflexivity). rewrite Be. split; [exact Rb|]. split; [unfold rd_to; destruct (over f'); cbn; [lia|rewrite Op; lia]|].
    assert (Rl : r_beg r <= length (u_got u)) by (pose proof (px_reach _ _ _ (NgxProxyChunk.old_is_body _ _ _ R) _ _ H); lia). split; [refine (head_grow _ _ _ _ _ [] Rl _ Be Hd); symmetry; apply app_nil_r|]. right. eexists _, f, c, cl. split; [reflexivity|]. split; [reflexivity|].
    refine (framed_grow _ _ _ _ _ [] _ _ _ _ Rl Hd _ Be Fb). symmetry. apply app_nil_r.
Qed.
(** IV1340 *)
Theorem wrote_row p p' k b t i y f q : Prun p -> Pstep p p' -> wrote cd p p' k b t -> nth_error t i = Some (y, f) -> In q (srcs f) ->
  exists j m u r h, In (j, Some (k, m)) (p_src p') /\ In_resp (p_n p') j (length (texts (s_resp (p_n p))) + i) /\ nth_error (p_cs p') k = Some u /\ nth_error (u_rd u) m = Some r /\ Holds u r (b + q) /\ Head_of u r h /\ By_head p k u r h b.
Proof.
  intros R S W E I. pose proof (wrote_in _ _ _ _ _ _ _ _ _ _ W E I) as D. pose proof (wrote_text _ _ _ _ _ _ W) as T. assert (Li : i < length t) by (apply nth_error_Some; congruence).
  assert (Lt : length (texts (s_resp (p_n p'))) = length (texts (s_resp (p_n p))) + length t) by (rewrite T, length_app; unfold plain; rewrite length_map; reflexivity).
  destruct (step_drawn cd host p p' (length (texts (s_resp (p_n p))) + i) k tt (b + q) R S ltac:(lia) D) as (j & m & u' & r & Is & Ir & Eu & Er & Ho). exists j, m, u', r.
  destruct (wrote_good _ _ _ _ _ _ W) as [->|[(x & ->)|(u & m0 & U & -> & U' & B & _)]]; [destruct i; discriminate E|rewrite (own_at _ _ _ _ E) in I; destruct I|].
  pose proof (proj1 (Forall_forall _ _) B _ (nth_error_In _ _ E) q I) as Lq. rewrite (used_is _ _ _ Eu) in U'.
  destruct (step_row p p' k u u' R S U Eu ltac:(lia) ltac:(lia)) as (m1 & r1 & h & Er1 & L1 & L2 & Hd & Bh).
  assert (m = m1) as -> by exact (holds_one _ _ _ _ _ _ (px_rows _ _ _ (NgxProxyChunk.old_is_body _ _ _ (PRS _ _ _ _ R S)) _ _ Eu) Er Er1 Ho ltac:(split; lia)). rewrite Er in Er1. injection Er1 as <-. exists h. auto 9.
Qed.

(** *** Later *)
Lemma row_moved D u u' m r : Moved D u u' -> r_beg r <= length (u_got u) -> nth_error (u_rd u) m = Some r -> Rows u -> exists r', nth_error (u_rd u') m = Some r' /\ r_beg r' = r_beg r /\ (forall a, Holds u r a -> Holds u' r' a) /\ exists x, u_got u' = u_got u ++ x.
Proof.
  intros M Lb E [_ _ O]. assert (Nx : u_got u = u_got u ++ []) by (symmetry; apply app_nil_r). destruct M as [Q U G|m1 r1 Al Q Bg En U G|m1 l r0 r' Q0 Al Op Q Bg En U G|_ Al ->].
  - exists r. rewrite Q. split; [exact E|]. split; [reflexivity|]. split; [|exact G]. intros a H. unfold Holds, rd_to in *. rewrite U. exact H.
  - exists r. rewrite Q, G. split; [exact (snoc_old _ _ _ _ E)|]. split; [reflexivity|]. split; [|exists []; exact Nx]. intros a H. unfold Holds, rd_to in *. destruct (ends_at _ _ _ Al E) as (e & X). rewrite X in *. exact H.
  - rewrite Q0 in E. rewrite Q, G. apply at_snoc in E as [(_ & E)|(-> & ->)].
    + exists r. split; [exact (snoc_old _ _ _ _ E)|]. split; [reflexivity|]. split; [|exists []; exact Nx]. intros a H. unfold Holds, rd_to in *. destruct (ends_at _ _ _ Al E) as (e & X). rewrite X in *. exact H.
    + exists r'. split; [apply snoc_at|]. split; [exact Bg|]. split; [|exists []; exact Nx]. intros a H. unfold Holds, rd_to in *. rewrite Op in H. rewrite Bg. destruct En as [-> | ->]; lia.
  - exists r. split; [exact E|]. split; [reflexivity|]. split; [|exists []; exact Nx]. intros a H. unfold Holds, rd_to in *. destruct (ends_at _ _ _ Al E) as (e & X). rewrite X in *. exact H.
Qed.
Lemma resp_step p p' : Pstep p p' -> (exists x, s_resp (p_n p') = s_resp (p_n p) ++ x /\ length x <= 1) \/ exists E e e' x, s_resp (p_n p) = E ++ [e] /\ s_resp (p_n p') = E ++ [e'] /\ e_text e' = e_text e ++ x.
Proof.
  assert (An : forall h b u n n', answer h b u n n' -> exists x, s_resp n' = s_resp n ++ x /\ length x <= 1) by (intros h b u n n' A; destruct A; cbn; eexists; split; [reflexivity|cbn; lia]).
  assert (Pc : forall x u n n', piece x u n n' -> exists E e e' z, s_resp n = E ++ [e] /\ s_resp n' = E ++ [e'] /\ e_text e' = e_text e ++ z) by (intros x u n n' A; destruct A; cbn; do 4 eexists; split; [reflexivity|split; reflexivity]).
  intros S. destruct S; cbn [p_n]; try (left; exists []; split; [symmetry; apply app_nil_r|cbn; lia]);
    try (match goal with O : own _ _ |- _ => destruct O as (h0 & b0 & m0 & r0 & A & _); left; exact (An _ _ _ _ _ A) end).
  - left. match goal with O : side _ _ _ |- _ => destruct O; cbn [s_resp]; first [exists []; split; [symmetry; apply app_nil_r|cbn; lia]|eexists; split; [reflexivity|cbn; lia]] end.
  - left. eapply An. eassumption.
  - cbv zeta in H1. destruct (over f'); [right; exact (Pc _ _ _ _ H1)|]. destruct H1 as [(_ & ->)|(_ & P)]; [left; exists []; split; [symmetry; apply app_nil_r|cbn; lia]|right; exact (Pc _ _ _ _ P)].
  - right. exact (Pc _ _ _ _ H1).
  - right. exact (Pc _ _ _ _ H0).
Qed.
Lemma in_resp_step p p' j a : Pstep p p' -> In_resp (p_n p) j a -> In_resp (p_n p') j a.
Proof.
  unfold In_resp. intros S (L & B). destruct (resp_step _ _ S) as [(x & -> & _)|(E & e & e' & x & Q & -> & T)].
  - rewrite length_app, !upto_more by lia. split; [lia|exact B].
  - rewrite Q in *. rewrite length_app in *. cbn [length] in *. split; [exact L|]. destruct (Nat.eq_dec j (length E)) as [->|Ne]; [|rewrite !upto_more in * by lia; exact B].
    rewrite (upto_next _ _ e (snoc_at _ _)) in B. rewrite (upto_next _ _ e' (snoc_at _ _)), T, length_app. rewrite !upto_more in * by lia. lia.
Qed.
Lemma in_resp_one n j j' a : In_resp n j a -> In_resp n j' a -> j = j'.
Proof.
  unfold In_resp. intros (L & B) (L' & B'). assert (Mo : forall i i', i <= i' -> upto (s_resp n) i <= upto (s_resp n) i').
  { intros i i' Le. unfold upto. rewrite <- (firstn_skipn i (firstn i' (s_resp n))), firstn_firstn, Nat.min_l by exact Le. rewrite texts_app, length_app. lia. }
  destruct (Nat.lt_trichotomy j j') as [Q|[Q|Q]]; [pose proof (Mo (S j) j' Q)|exact Q|pose proof (Mo (S j') j Q)]; lia.
Qed.
Lemma src_one p i q q' : Prun p -> In (i, Some q) (p_src p) -> In (i, Some q') (p_src p) -> q = q'.
Proof. intros R I I'. pose proof (fst_unique _ _ _ _ (so_nd _ _ _ (proj1 (px_src _ _ _ R))) I I') as E. congruence. Qed.
End PROXY.
