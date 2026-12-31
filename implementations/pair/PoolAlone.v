(** * IVPair.PoolAlone — what one client of the pool sees of itself is an execution of the proxy

    [PoolView.pool_seen] gives each client an execution of [xrun]: that of
    [NgxProxy], and one more step, for a connection that is new to the
    client and yet from the cache.  Here ([alone_run]): the side of the
    client in it, [p_n], is that of an execution of [NgxProxy.prun].  So
    what is proved of the side of a client in [prun] holds of each client
    of the pool, and [NgxProxy] is as it was.

    The other execution makes each request on a connection of its own, and
    reads nothing there before the final head does come: what is tried again
    is not seen by the client.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
From IVPair Require Import PoolView.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section ALONE.
Variables (cd : code) (host : list Z).
Local Abbreviation Prun := (prun cd host).
Local Abbreviation Pstep := (pstep cd host).
(** Before the final head the connection of the other has read nothing;
    behind it the same octets are there. *)
Definition Beside (s p : pst) : Prop := p_n p = p_n s /\
  match p_tx s with
  | None => p_tx p = None
  | Some x => exists no t m, match t_ph x with
    | TWait | THead _ _ => exists k u, p_tx p = Some (Tx no t m (THead k false)) /\ nth_error (p_cs p) k = Some u /\ u_open u = true /\ there u = []
    | TBody k f c cl => exists k' u u', p_tx p = Some (Tx no t m (TBody k' f c cl)) /\ nth_error (p_cs s) k = Some u /\ nth_error (p_cs p) k' = Some u' /\ there u' = there u /\ (u_open u = true -> u_open u' = true)
    | TDone _ _ => exists k' u' cl', p_tx p = Some (Tx no t m (TDone k' cl')) /\ nth_error (p_cs p) k' = Some u'
    end
  end.
Lemma there_more u y : u_used u <= length (u_got u) -> there (Uc (u_got u ++ y) (u_used u) (u_wire u) true (u_att u) (u_rd u)) = there u ++ y.
Proof. intros L. unfold there. cbn. rewrite skipn_app. replace (u_used u - length (u_got u)) with 0 by lia. reflexivity. Qed.
Lemma there_reads u m rs : there (reads u m rs) = skipn m (there u).
Proof. unfold there, reads. cbn. now rewrite skipn_skipn, Nat.add_comm. Qed.
Definition Fits (cs : list uconn) : Prop := forall k u, nth_error cs k = Some u -> u_used u <= length (u_got u).
Lemma prun_fits p : Prun p -> Fits (p_cs p).
Proof. induction 1 as [|p p' _ IH S]; [intros [|k] u E; discriminate E|exact (fits_step _ _ _ _ S IH)]. Qed.
Lemma xrun_fits p : xrun cd host p -> Fits (p_cs p).
Proof.
  induction 1 as [|p p' _ IH S]; [intros [|k] u E; discriminate E|]. destruct S as [p p' S|n cs sr no x]; [exact (fits_step _ _ _ _ S IH)|exact (fits_step _ _ _ _ (PConnect cd host n cs sr no x) IH)].
Qed.
Lemma go p q : Prun p -> Pstep p q -> Prun q. Proof. apply PRS. Qed.

Lemma beside_step s s' p : xstep cd host s s' -> Fits (p_cs s) -> Beside s p -> Prun p -> exists p', Prun p' /\ Beside s' p'.
Proof.
  intros X Fs (En & B) R. pose proof (prun_fits _ R) as Fp. destruct p as [n0 ds t0 sr0]. cbn [p_n p_tx p_cs] in *. subst n0.
  destruct X as [s s' S|n cs sr no x].
  2:{ cbn [p_n p_tx t_ph] in *. eexists. split; [exact R|]. split; [reflexivity|exact B]. }
  destruct S; cbn [p_n p_tx p_cs t_ph] in *.
  - (* PSide *) eexists. split; [exact (go _ _ R (PSide _ _ _ _ _ _ _ H))|]. split; [reflexivity|exact B].
  - (* POwn *) subst t0. eexists. split; [exact (go _ _ R (POwn _ _ _ _ _ _ H))|]. split; reflexivity.
  - (* PStart *) subst t0. pose proof (go _ _ R (PStart _ _ _ ds sr0 _ _ H H0 H1 H2 H3 H4 H5)) as R1. pose proof (go _ _ R1 (PConnect _ _ _ _ _ _ _)) as R2.
    eexists. split; [exact R2|]. split; [reflexivity|]. cbn. do 5 eexists. split; [reflexivity|]. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; reflexivity.
  - (* PConnect *) eexists. split; [exact R|]. split; [reflexivity|exact B].
  - (* PReuse *) eexists. split; [exact R|]. split; [reflexivity|exact B].
  - (* PWrite *) eexists. split; [exact R|]. split; [reflexivity|]. cbn [p_tx p_cs t_ph]. destruct ph as [|k0 ca|k0 f c cl|k0 cl]; cbn in H; try discriminate H; injection H as ->; try exact B.
    destruct B as (no' & t & m & k' & v & v' & B1 & B2 & B3 & B4 & B5). rewrite H0 in B2. injection B2 as <-. exists no', t, m, k'. do 2 eexists. split; [exact B1|]. split; [exact (setn_at _ _ _ _ H0)|]. split; [exact B3|]. split; [exact B4|]. intros _. exact (B5 H1).
  - (* PRecv *) destruct t as [[no x q ph]|]; [|discriminate H]. cbn [t_ph] in B. destruct ph as [|k0 ca|k0 f c cl|k0 cl]; cbn in H; try discriminate H; injection H as ->; try (eexists; split; [exact R|]; split; [reflexivity|exact B]).
    destruct B as (no' & t & m & k' & v & v' & B1 & B2 & B3 & B4 & B5). rewrite H0 in B2. injection B2 as <-. subst t0.
    eexists. split; [refine (go _ _ R (PRecv _ _ _ _ _ _ k' v' y _ B3 (B5 H1) H2)); reflexivity|]. split; [reflexivity|]. cbn. exists no', t, m, k'. do 2 eexists. split; [reflexivity|]. split; [exact (setn_at _ _ _ _ H0)|]. split; [exact (setn_at _ _ _ _ B3)|]. split; [|reflexivity].
    rewrite !there_more by (first [exact (Fs _ _ H0)|exact (Fp _ _ B3)]). now rewrite B4.
  - (* PHint *) eexists. split; [exact R|]. split; [reflexivity|exact B].
  - (* PHead *) destruct B as (no' & t & q & k' & v & B1 & B2 & B3 & B4). subst t0.
    assert (N : there u <> []) by (intros E; rewrite E in H0; vm_compute in H0; discriminate H0).
    pose proof (go _ _ R (PRecv _ _ _ _ sr0 (Some (Tx no' t q (THead k' false))) k' v (there u) eq_refl B2 B3 N)) as R1. set (v1 := Uc (u_got v ++ there u) (u_used v) (u_wire v) true (u_att v) (u_rd v)) in *.
    assert (T1 : there v1 = there u) by (unfold v1; rewrite there_more by exact (Fp _ _ B2); now rewrite B4).
    assert (V1 : nth_error (setn k' v1 ds) k' = Some v1) by exact (setn_at _ _ _ _ B2). rewrite <- T1 in H0.
    pose proof (go _ _ R1 (PHead cd host n n' _ _ _ _ _ _ _ _ h d m o l c fr mk pre mid post V1 H0 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10)) as R2. fold f in R2.
    eexists. split; [exact R2|]. split; [reflexivity|]. cbn [p_tx p_cs t_ph]. destruct (over f).
    + do 6 eexists. split; [reflexivity|]. exact (setn_at _ _ _ _ V1).
    + do 6 eexists. split; [reflexivity|]. split; [exact (setn_at _ _ _ _ H)|]. split; [exact (setn_at _ _ _ _ V1)|]. rewrite !there_reads, T1. split; [reflexivity|]. intros _. reflexivity.
  - (* PData *) destruct B as (no' & t & q & k' & v & v' & B1 & B2 & B3 & B4 & B5). rewrite H in B2. injection B2 as <-. subst t0. rewrite <- B4 in H0.
    pose proof (go _ _ R (PData _ _ _ _ _ _ no' t q k' f c cl _ m y f' B3 H0 H1)) as R1. eexists. split; [exact R1|]. split; [reflexivity|]. cbn [p_tx p_cs t_ph]. destruct (over f').
    + do 6 eexists. split; [reflexivity|]. exact (setn_at _ _ _ _ B3).
    + do 6 eexists. split; [reflexivity|]. split; [exact (setn_at _ _ _ _ H)|]. split; [exact (setn_at _ _ _ _ B3)|]. rewrite !there_reads, B4. split; [reflexivity|exact B5].
  - (* PEof *) destruct B as (no' & t & q & k' & v & v' & B1 & B2 & B3 & B4 & B5). rewrite H in B2. injection B2 as <-. subst t0. rewrite <- B4 in H0.
    eexists. split; [exact (go _ _ R (PEof _ _ _ _ _ _ _ _ _ _ _ _ _ B3 H0 H1))|]. split; reflexivity.
  - (* PCut *) destruct B as (no' & t & q & k' & v & v' & B1 & B2 & B3 & B4 & B5). subst t0. eexists. split; [exact (go _ _ R (PCut _ _ _ _ _ _ _ _ _ _ _ _ _ _ B3 H0))|]. split; reflexivity.
  - (* PKeep *) destruct B as (no' & t & q & k' & v & cl' & B1 & B2). subst t0. eexists. split; [exact (go _ _ R (PClose _ _ _ _ _ _ _ _ _ _ _ B2))|]. split; reflexivity.
  - (* PLeave *) destruct B as (no' & t & q & k' & v & cl' & B1 & B2). subst t0. eexists. split; [exact (go _ _ R (PClose _ _ _ _ _ _ _ _ _ _ _ B2))|]. split; reflexivity.
  - (* PClose *) destruct B as (no' & t & q & k' & v & cl' & B1 & B2). subst t0. eexists. split; [exact (go _ _ R (PClose _ _ _ _ _ _ _ _ _ _ _ B2))|]. split; reflexivity.
  - (* PIdle *) eexists. split; [exact R|]. split; [reflexivity|]. cbn [p_tx p_cs]. destruct t as [[no x q ph]|]; [|exact B]. cbn [t_ph] in *. destruct ph as [|k0 ca|k0 f c cl|k0 cl]; try exact B. cbn in H. rewrite setn_off by congruence. exact B.
  - (* PRetry *) eexists. split; [exact R|]. split; [reflexivity|exact B].
  - (* PFail *) destruct B as (no' & t & q & k' & v & B1 & B2 & _). subst t0. eexists. split; [exact (go _ _ R (PFail _ _ _ _ _ _ _ _ _ _ _ _ B2 H0))|]. split; reflexivity.
  - (* PNone *) destruct B as (no' & t & q & k' & v & B1 & B2 & _). subst t0. eexists. split; [exact (go _ _ R (PFail _ _ _ _ _ _ _ _ _ _ _ _ B2 H))|]. split; reflexivity.
  - (* PAbort *) assert (Z : forall no' t q ph' k' v, t0 = Some (Tx no' t q ph') -> tx_on t0 = Some k' -> nth_error ds k' = Some v -> exists p', Prun p' /\ Beside (P n cs None sr) p').
    { intros no' t' q ph' k' v -> O V. pose proof (go _ _ R (PDrop _ _ _ _ _ _ _ _ H O V)) as R1. eexists. split; [refine (go _ _ R1 (PAbort _ _ _ _ _ _ H _))|split; reflexivity].
      intros k2 E2. rewrite O in E2. injection E2 as <-. eexists. split; [exact (setn_at _ _ _ _ V)|reflexivity]. }
    destruct t as [no x q0 ph]. cbn [t_ph] in B. destruct ph as [|k0 ca|k0 f c cl|k0 cl].
    + destruct B as (no' & t & q & k' & v & B1 & B2 & _). refine (Z _ _ _ _ k' v B1 _ B2). now rewrite B1.
    + destruct B as (no' & t & q & k' & v & B1 & B2 & _). refine (Z _ _ _ _ k' v B1 _ B2). now rewrite B1.
    + destruct B as (no' & t & q & k' & v & v' & B1 & _ & B2 & _). refine (Z _ _ _ _ k' v' B1 _ B2). now rewrite B1.
    + destruct B as (no' & t & q & k' & v & cl' & B1 & B2). refine (Z _ _ _ _ k' v B1 _ B2). now rewrite B1.
  - (* PDrop *) destruct t as [no x q0 ph]. cbn [t_ph] in B. destruct ph as [|k0 ca|k0 f c cl|k0 cl]; try (eexists; split; [exact R|]; split; [reflexivity|exact B]). cbn in H0. injection H0 as ->.
    destruct B as (no' & t & q & k' & v & v' & B1 & B2 & B3 & B4 & B5). rewrite H1 in B2. injection B2 as <-. subst t0.
    eexists. split; [refine (go _ _ R (PDrop _ _ _ _ _ _ k' v' H _ B3)); reflexivity|]. split; [reflexivity|]. cbn. do 6 eexists. split; [reflexivity|]. split; [exact (setn_at _ _ _ _ H1)|]. split; [exact (setn_at _ _ _ _ B3)|]. split; [exact B4|]. intros Q. discriminate Q.
Qed.
(** DV-B *)
Theorem alone_run s : xrun cd host s -> exists p, Prun p /\ p_n p = p_n s.
Proof.
  intros R. enough (exists p, Prun p /\ Beside s p) as (p & A & B & _) by eauto. induction R as [|s s' R (p & A & B) S]; [exists p0; split; [constructor|split; reflexivity]|]. exact (beside_step _ _ _ S (xrun_fits _ R) B A).
Qed.
End ALONE.
