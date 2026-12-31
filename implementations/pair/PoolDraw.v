(** * IV1350, IV1351 (file PoolDraw): what a client is given, and what that
      was taken from

    [PoolView] speaks of responses.  Here it is octets.  In a step nginx
    writes some octets to the client of the step, and takes some octets out of
    the buffers of the server connections ([ConnDrawn.drawn]).

    - [drawn_row]: what [ConnDrawn.step_drawn] says of a step, from what is
      so at that moment and not from a whole execution with one client;
    - [pool_drawn] (IV1350): if client [k] is given an octet in a step, each
      octet that the step takes was read by nginx for a request [j] on that
      connection, [j] was sent for [k], and for the very request that the
      octet is an answer to;
    - [pool_apart] (IV1351): in the step of one client nothing is taken from a
      connection that another has in use.

    [r_for] is the number that nginx's own reading gives: how many responses it
    has read on the connection.  That the server made the response for that
    request is another matter, and it is not said here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
From DMJoint Require Import RespAgree.
From IVPair Require Import ConnDrawn PoolView.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** The response that is being passed on is the last on its connection, and it
    began at a place that is used. *)
Definition Flowing (p : pst) : Prop := forall k x u f c cl, p_tx p = Some x -> t_ph x = TBody k f c cl -> nth_error (p_cs p) k = Some u ->
  exists i e l r, u_rd u = l ++ [r] /\ In (i, Some (k, length l)) (p_src p) /\ FE (p_n p) i e /\ e_upto e = Open /\ r_end r = None /\ r_beg r <= u_used u.
Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Lemma drawn_row p p' pos c y q : Turns (p_n p) -> Flowing p -> Pstep p p' -> length (texts (s_resp (p_n p))) <= pos < length (texts (s_resp (p_n p'))) -> In (c, (y, q)) (drawn p p') ->
  exists i m u r, In (i, Some (c, m)) (p_src p') /\ In_resp (p_n p') i pos /\ nth_error (p_cs p') c = Some u /\ nth_error (u_rd u) m = Some r /\ Holds u r q.
Proof.
  intros T Fl S L I. apply in_drawn in I. destruct S; cbn [p_n p_cs p_src] in *; try lia.
  - (* the head *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn [reads u_used] in I.
    exists (length (s_resp n)), (length (u_rd u)). eexists _, _. split; [apply in_or_app; right; left; reflexivity|]. split; [|split; [exact (setn_at _ _ _ _ H)|split; [apply snoc_at|]]].
    + match goal with A : answer _ _ _ _ _ |- _ => destruct A end. cbn [s_resp] in *. eapply last_resp; [reflexivity|]. rewrite texts_app, length_app in L. unfold texts in L at 3. cbn in L. rewrite app_nil_r in L. cbn. exact L.
    + unfold Holds, rd_to. cbn. destruct (over f); lia.
  - (* the body *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn [reads u_used] in I.
    destruct (Fl _ _ _ _ _ _ eq_refl eq_refl H) as (i & e & l & r & Q & Ps & (Ee & Fe) & U & Op & Rb). cbn [p_src p_n] in *.
    assert (Pc : exists z u1, piece z u1 n n') by (cbn zeta in H1; destruct (over f'); [eauto|]; destruct H1 as [(_ & ->)|(_ & X)]; [lia|eauto]). clear H1. destruct Pc as (z & u1 & Pc).
    exists i, (length l). eexists _, (if over f' then Rd (r_beg r) (Some (u_used u + m)) (r_fin r) (r_for r) else r). split; [exact Ps|]. split; [|split; [exact (setn_at _ _ _ _ H)|split]].
    + destruct Pc as [s lf b kp bg at0 tb nx out g w t k0 ls E F n y1 _]. cbn [s_resp] in *.
      assert (i = length E) as ->. { refine (place_unique _ _ _ _ _ T (conj Ee Fe) (conj (snoc_at _ _) eq_refl) _). cbn [e_no].
        assert (W : forall a, In a (finals (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k0 ls (E ++ [OutEv n true y1 Open]) F)) -> e_upto a = Open -> e_no a = now (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k0 ls (E ++ [OutEv n true y1 Open]) F)).
        { intros a Ia Ua. destruct (tu_fits _ T _ Ia) as [X|(o & _ & _ & X & _)]; [congruence|exact X]. }
        rewrite (W e); [|apply filter_In; split; [exact (nth_error_In _ _ Ee)|exact Fe]|exact U]. symmetry. apply (W (OutEv n true y1 Open)); [|reflexivity]. apply filter_In. split; [apply in_or_app; right; left; reflexivity|reflexivity]. }
      eapply last_resp; [reflexivity|]. rewrite !texts_app, !length_app in L. unfold texts in L at 2 4. cbn in L. rewrite !app_nil_r in L. cbn. lia.
    + cbn [reads u_rd]. destruct (over f'); rewrite Q; [rewrite fin_snoc, Op; apply snoc_at|apply snoc_at].
    + unfold Holds, rd_to. destruct (over f'); cbn; [lia|]. rewrite Op. lia.
  - (* the end of the connection *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn in I. lia.
  - (* given up *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn in I. lia.
  - (* no response *) rewrite (used_set _ _ _ _ _ H) in I. destruct (Nat.eqb_spec c k) as [->|N]; [|lia]. rewrite (used_is _ _ _ H) in I. cbn in I. lia.
Qed.

(** Each response begins where something is used. *)
Definition Begun (cs : list uconn) : Prop := forall k u r, nth_error cs k = Some u -> In r (u_rd u) -> r_beg r <= u_used u.
Lemma begun_step p p' : Pstep p p' -> Begun (p_cs p) -> Begun (p_cs p').
Proof.
  intros S B. assert (St : forall cs k u v, Begun cs -> nth_error cs k = Some u -> ((forall r, In r (u_rd u) -> r_beg r <= u_used u) -> forall r, In r (u_rd v) -> r_beg r <= u_used v) -> Begun (setn k v cs)).
  { intros cs k u v B0 E H j w r Ej. destruct (setn_find _ _ _ _ _ _ E Ej) as [(-> & ->)|(_ & Ej')]; [exact (H (fun r0 => B0 _ _ r0 E) r)|exact (B0 _ _ r Ej')]. }
  assert (Fin : forall l e n, (forall r, In r l -> r_beg r <= n) -> forall r, In r (fin_at l e) -> r_beg r <= n).
  { intros l e n H r I. apply In_nth_error in I as (m & I). destruct (last_split l) as [->|(a & x & ->)]; [destruct m as [|[|m]]; discriminate I|]. rewrite fin_snoc in I. apply nth_error_In, in_app_or in I as [I|[<-|[]]]; [apply H, in_or_app; auto|]. apply (H x), in_or_app. right. now left. }
  assert (More : forall l (x : rd) n m, (forall r, In r l -> r_beg r <= n) -> r_beg x = n -> forall r, In r (l ++ [x]) -> r_beg r <= n + m).
  { intros l x n m H E r I. apply in_app_or in I as [I|[<-|[]]]; [specialize (H _ I)|]; lia. }
  destruct S; cbn [p_cs] in *; try exact B; try (eapply St; [exact B|eassumption|]; intros U0; try exact U0; cbn [reads closed emptied u_used u_rd]; eauto).
  - intros j u r E. destruct (Nat.lt_ge_cases j (length cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; exact (B _ _ r E)|]. rewrite nth_error_app2 in E by exact L. destruct (j - length cs) as [|z]; [|destruct z; discriminate E]. injection E as <-. intros [].
  - apply More; [exact U0|reflexivity].
  - apply More; [exact U0|reflexivity].
  - assert (X : forall r, In r (u_rd u) -> r_beg r <= u_used u + m) by (intros r I; specialize (U0 _ I); lia). destruct (over f'); [apply Fin|]; exact X.
  - rewrite Nat.add_0_r. now apply Fin.
  - intros r I. specialize (U0 _ I). lia.
Qed.
Lemma xrun_begun p : xrun cd host p -> Begun (p_cs p).
Proof.
  induction 1 as [|p p' _ IH S]; [intros [|k] u r E; discriminate E|]. destruct S as [p p' S|n cs sr no x]; [exact (begun_step _ _ S IH)|]. exact (begun_step _ _ (PConnect cd host n cs sr no x) IH).
Qed.
Lemma xrun_flowing p : xrun cd host p -> Flowing p.
Proof.
  intros R k x u f c cl Et Ph E. destruct (run_good _ _ _ R) as (G & _). destruct (go_flows _ _ G _ _ _ _ _ Et Ph) as (i & m & e & r & I & F & U & ((w & G1 & G2) & G3) & N). rewrite E in G1. injection G1 as <-.
  destruct (cr_on _ _ _ (go_runs _ _ G _ _ E) _ Et) as (On1 & _); [rewrite Et; cbn; rewrite Ph; reflexivity|]. unfold On in On1. rewrite Ph in On1. destruct On1 as (_ & _ & l & r0 & Q & El & N0 & _).
  exists i, e, l, r0. split; [exact Q|]. split; [|split; [exact F|split; [exact U|split; [exact N0|apply (xrun_begun _ R _ _ _ E); rewrite Q; apply in_or_app; right; now left]]]].
  replace (length l) with m; [exact I|]. rewrite Q in G2. destruct (Nat.lt_trichotomy m (length l)) as [L|[L|L]]; [|exact L|]; exfalso.
  - rewrite nth_error_app1 in G2 by exact L. exact (El _ (nth_error_In _ _ G2) N).
  - assert (H : m < length (l ++ [r0])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia.
Qed.
Lemma pool_flowing s k : mrun cd host s -> Flowing (as_one s k).
Proof.
  intros R c x w f co cl Et Ph E. destruct (pool_seen _ _ _ k R) as (vs & vt & vr & pl & A & X & _ & _). cbn [as_one p_tx p_cs p_n p_src] in *. pose proof (se_tx _ _ _ _ _ _ _ _ _ _ A) as Ht. rewrite Et in Ht. cbn [tx_on] in Ht. rewrite Ph in Ht. destruct Ht as (v & b & u & Pv & Vv & Cc & ->).
  assert (w = sh b u) as -> by congruence. destruct (xrun_flowing _ X v _ u f co cl eq_refl) as (i & e & l & r & Q & I & F & U & N & B); [cbn; now rewrite Ph|exact Vv|]. cbn [p_n p_src] in *.
  exists i, e, (u_rd b ++ map (sh_rd b) l), (sh_rd b r). split; [cbn; rewrite Q, map_app, app_assoc; reflexivity|]. split; [|split; [exact F|split; [exact U|split; [cbn; now rewrite N|cbn; lia]]]].
  rewrite (se_src _ _ _ _ _ _ _ _ _ _ A). apply in_map_iff. exists (i, Some (v, length l)). split; [|exact I]. cbn. rewrite Pv, length_app, length_map. reflexivity.
Qed.
(** IV1350 *)
Theorem pool_drawn s k p' pos c y q : mrun cd host s -> Pstep (as_one s k) p' -> Alone s k p' ->
  length (texts (s_resp (q_n (m_cl s k)))) <= pos < length (texts (s_resp (p_n p'))) -> In (c, (y, q)) (drawn (as_one s k) p') ->
  exists i e w r a, nth_error (s_resp (p_n p')) i = Some e /\ In_resp (p_n p') i pos /\ nth_error (p_cs p') c = Some w /\ In r (u_rd w) /\ r_fin r = true /\ Holds w r q /\
    nth_error (m_who (after s k p') c) (r_for r) = Some k /\ nth_error (u_att w) (r_for r) = Some a /\ a_no a = e_no e.
Proof.
  intros R S Al L I. destruct (pool_seen _ _ _ k R) as (_ & _ & _ & _ & _ & _ & _ & T). destruct (drawn_row (as_one s k) p' pos c y q T (pool_flowing _ k R) S L I) as (i & m & w & r & Is & Ir & W & Rm & Ho).
  assert (Is' : In (i, Some (c, m)) (q_src (m_cl (after s k p') k))) by (cbn; rewrite Nat.eqb_refl; exact Is).
  destruct (pool_source _ _ _ _ _ _ _ (MRS _ _ s k p' R S Al) Is') as (w' & r' & a & e & W' & Rm' & Fi & Am & Wh & Er & Ea & _). cbn [after m_cs m_cl] in W', Er. rewrite Nat.eqb_refl in Er. cbn [q_n] in Er.
  assert (w' = w) as -> by congruence. assert (r' = r) as -> by congruence. exists i, e, w, r, a. repeat split; auto; try apply Ir; try apply Ho. exact (nth_error_In _ _ Rm).
Qed.
(** IV1351 *)
Theorem pool_apart s k p' k' c y q : Alone s k p' -> k' <> k -> tx_on (q_tx (m_cl s k')) = Some c -> ~ In (c, (y, q)) (drawn (as_one s k) p').
Proof. intros Al N T I. apply in_drawn in I. destruct (Al _ _ N T) as (E & _). unfold used_at in I. cbn [as_one p_cs] in I. rewrite E in I. lia. Qed.
End PROXY.
