(** * IV1400 (file PoolSides): one client on one shared connection has all that
      the proofs of reading and of passing on need

    [mine s k c] is what client [k] has of connection [c]: its side of the
    proxy, the connection as it is, with what others have done on it, its
    transaction if this is on [c], and its responses that came from there.

    - [pool_nd], [pool_body], [pool_open], [pool_waits], [pool_last]: what a
      client's own view ([PoolView.Seen]) says of the shared connections;
    - [mine_flowing], [mine_ready] (IV1400): so [PassOn.Flowing] and
      [RespAgree.Ready] hold of [mine], when what the origin gave is as
      [RespAgree.Giving] says of the requests on [c], whoever these are of;
    - [others_stay]: what a client does on another connection does not change
      what it was given from this one.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide.
From DMJoint Require RespHead.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree PartRead.
From DMJoint Require PassOn.
From IVPair Require Import PoolView PoolAlone PoolPick PoolMade.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Module PO := DMJoint.PassOn.
Module XL := DMNgxProxy.NgxProxyLife.
Module W := DMNgxProxy.NgxProxyWide.

Definition only (c : nat) (t : option X.tx) : option X.tx := match X.tx_on t with Some k => if k =? c then moved 0 t else None | None => None end.
Definition mine (s : mst) (k c : nat) : X.pst := X.P (q_n (m_cl s k)) (con_at (m_cs s) c) (only c (q_tx (m_cl s k))) (src_on c (q_src (m_cl s k))).
Lemma only_on c t : X.tx_on t = Some c -> only c t = moved 0 t. Proof. unfold only. intros ->. now rewrite Nat.eqb_refl. Qed.
Lemma only_off c t : X.tx_on t <> Some c -> only c t = None. Proof. unfold only. destruct (X.tx_on t) as [k|]; [|reflexivity]. destruct (Nat.eqb_spec k c); congruence. Qed.
Lemma on_dec c t : X.tx_on t = Some c \/ X.tx_on t <> Some c.
Proof. destruct (X.tx_on t) as [k|]; [destruct (Nat.eq_dec k c); [left|right]; congruence|right; discriminate]. Qed.
Lemma only_some c t x : only c t = Some x -> X.tx_on t = Some c /\ exists y, t = Some y /\ x = X.Tx (X.t_no y) (X.t_text y) (X.t_put y) (on_conn 0 (X.t_ph y)).
Proof. destruct (on_dec c t) as [O|O]; [rewrite (only_on _ _ O)|rewrite (only_off _ _ O); discriminate]. destruct t as [y|]; [|discriminate]. intros [= <-]. eauto. Qed.
Lemma on_ph (t : X.tx) c : X.tx_on (Some t) = Some c -> on_conn c (X.t_ph t) = X.t_ph t.
Proof. destruct t as [no x p [|k ca|k f d cl|k cl]]; cbn; congruence. Qed.

Section POOL.
Variables (cd : D.code) (hostv : bytes).
Local Abbreviation host := (zs hostv).
Local Abbreviation Mrun := (mrun cd host).
Lemma view_open p : xrun cd host p -> forall x k f c cl, X.p_tx p = Some x -> X.t_ph x = X.TBody k f c cl -> X.over f = false.
Proof. induction 1 as [|p p' _ IH S]; [discriminate|]. destruct S as [p p' S|n cs sr no x]; [exact (open_step _ _ _ _ S IH)|]. intros y k f c cl [= <-] Q. discriminate Q. Qed.
Section STATE.
Variable s : mst.
Hypothesis R : Mrun s.
Lemma pool_view k : exists vs vt vr pl, Seen cd host (m_cs s) (m_who s) k (m_cl s k) vs vt vr pl /\ xrun cd host (X.P (q_n (m_cl s k)) vs vt vr).
Proof. destruct (pool_seen _ _ _ k R) as (vs & vt & vr & pl & A & B & _). exists vs, vt, vr, pl. split; [exact A|exact B]. Qed.
Lemma pool_turns k : XL.Turns (q_n (m_cl s k)).
Proof. destruct (pool_view k) as (vs & vt & vr & pl & _ & B). exact (proj2 (run_good _ _ _ B)). Qed.
Lemma pool_nd k : NoDup (map fst (q_src (m_cl s k))).
Proof.
  destruct (pool_view k) as (vs & vt & vr & pl & A & B). rewrite (se_src _ _ _ _ _ _ _ _ _ _ A), map_map. pose proof (XL.so_nd _ _ _ (W.go_src _ _ (proj1 (run_good _ _ _ B)))) as N. cbn [X.p_src] in N.
  replace (map (fun x => fst (src_at pl x)) vr) with (map fst vr); [exact N|]. apply map_ext. intros [i [[v m]|]]; [|reflexivity]. cbn. destruct (nth_error pl v) as [[? ?]|]; reflexivity.
Qed.
(** The transaction of the client, in its own view. *)
Lemma view_tx k c x : q_tx (m_cl s k) = Some x -> X.tx_on (q_tx (m_cl s k)) = Some c -> exists vs vr pl v b u, Seen cd host (m_cs s) (m_who s) k (m_cl s k) vs (moved v (Some x)) vr pl /\ xrun cd host (X.P (q_n (m_cl s k)) vs (moved v (Some x)) vr) /\ nth_error pl v = Some (c, b) /\ nth_error vs v = Some u /\ nth_error (m_cs s) c = Some (sh b u).
Proof.
  intros E O. destruct (pool_view k) as (vs & vt & vr & pl & A & B). pose proof (se_tx _ _ _ _ _ _ _ _ _ _ A) as T. rewrite O in T. destruct T as (v & b & u & P & V & C & ->). rewrite E in *. exists vs, vr, pl, v, b, u. auto.
Qed.
Lemma pool_body k x c f d cl u : q_tx (m_cl s k) = Some x -> X.t_ph x = X.TBody c f d cl -> nth_error (m_cs s) c = Some u ->
  X.over f = false /\ exists i e l r, X.u_rd u = l ++ [r] /\ In (i, Some (c, length l)) (q_src (m_cl s k)) /\ XL.FE (q_n (m_cl s k)) i e /\ D.e_upto e = D.Open.
Proof.
  intros E Ph C. assert (O : X.tx_on (q_tx (m_cl s k)) = Some c) by (rewrite E; cbn; now rewrite Ph). destruct (view_tx k c x E O) as (vs & vr & pl & v & b & w & A & B & P & V & C'). rewrite C in C'. injection C' as ->.
  assert (Ph' : X.t_ph (X.Tx (X.t_no x) (X.t_text x) (X.t_put x) (on_conn v (X.t_ph x))) = X.TBody v f d cl) by (cbn; now rewrite Ph).
  split; [exact (view_open _ B _ _ _ _ _ eq_refl Ph')|]. destruct (PO.flowing _ _ _ _ _ _ _ _ (proj1 (run_good _ _ _ B)) eq_refl Ph' V) as (i & e & l & r & Q & I & F & U). exists i, e, (X.u_rd b ++ map (sh_rd b) l), (sh_rd b r).
  split; [cbn; now rewrite Q, map_app, app_assoc|]. split; [|auto]. rewrite (se_src _ _ _ _ _ _ _ _ _ _ A). apply in_map_iff. exists (i, Some (v, length l)). split; [|exact I]. cbn. now rewrite P, length_app, length_map.
Qed.
Lemma pool_waits k x c ca : q_tx (m_cl s k) = Some x -> X.t_ph x = X.THead c ca -> XF.Awaits (q_n (m_cl s k)) (X.t_no x).
Proof.
  intros E Ph. assert (O : X.tx_on (q_tx (m_cl s k)) = Some c) by (rewrite E; cbn; now rewrite Ph). destruct (view_tx k c x E O) as (vs & vr & pl & v & b & w & A & B & _).
  destruct (XF.iv_tx _ _ (W.go_inv _ _ (proj1 (run_good _ _ _ B))) _ eq_refl) as (_ & _ & _ & Q). cbn in Q. rewrite Ph in Q. exact Q.
Qed.
Lemma pool_last k c u : X.tx_on (q_tx (m_cl s k)) = Some c -> nth_error (m_cs s) c = Some u -> exists l a, X.u_att u = l ++ [a] /\ nth_error (m_who s c) (length l) = Some k.
Proof.
  intros O C. destruct (q_tx (m_cl s k)) as [x|] eqn:E; [|discriminate O]. rewrite <- E in O. destruct (view_tx k c x E O) as (vs & vr & pl & v & b & w & A & B & P & V & C'). rewrite C in C'. injection C' as ->. rewrite E in O.
  destruct (XF.iv_conn _ _ (W.go_inv _ _ (proj1 (run_good _ _ _ B))) _ _ V) as ((l & a & q & (E1 & _) & _) & _). exists (X.u_att b ++ map (sh_att b) l), (sh_att b a). split; [cbn; now rewrite E1, map_app, app_assoc|].
  rewrite length_app, length_map. apply (se_who _ _ _ _ _ _ _ _ _ _ A _ _ _ _ _ P V). rewrite E1, length_app. cbn. lia.
Qed.
(** A response that is still open is the one that its transaction is in. *)
Lemma pool_open k i c m e x c' f d cl u : In (i, Some (c, m)) (q_src (m_cl s k)) -> nth_error (D.s_resp (q_n (m_cl s k))) i = Some e -> D.e_final e = true -> D.e_upto e = D.Open ->
  q_tx (m_cl s k) = Some x -> X.t_ph x = X.TBody c' f d cl -> nth_error (m_cs s) c' = Some u -> c' = c.
Proof.
  intros I E F U Et Ph C. destruct (pool_body _ _ _ _ _ _ _ Et Ph C) as (_ & i' & e' & l & r & _ & I' & Fe & U'). pose proof (pool_turns k) as T.
  assert (i' = i) as -> by (apply (XL.place_unique _ _ _ _ _ T Fe (conj E F)); rewrite (XL.open_now _ _ _ T Fe U'), (XL.open_now _ _ _ T (conj E F) U); reflexivity).
  pose proof (XL.fst_unique _ _ _ _ (pool_nd k) I I') as Q. congruence.
Qed.
Lemma pool_conn k c : X.tx_on (q_tx (m_cl s k)) = Some c -> exists u, nth_error (m_cs s) c = Some u.
Proof. intros O. destruct (q_tx (m_cl s k)) as [x|] eqn:E; [|discriminate O]. rewrite <- E in O. destruct (view_tx k c x E O) as (? & ? & ? & ? & ? & ? & _ & _ & _ & _ & C). eauto. Qed.
Lemma pool_nine k n' : W.ServesNine (q_n (m_cl s k)) -> ~ W.Headed (q_n (m_cl s k)) n'.
Proof. intros (y & v & Ey & Hy & P) _. destruct (pool_view k) as (vs & vt & vr & pl & _ & B). destruct (alone_run _ _ _ B) as (p & Rp & Ep). cbn [X.p_n] in Ep. rewrite <- Ep in Ey. exact (W.run_versioned _ _ _ Rp y v Ey Hy P). Qed.

(** ** What is needed of [mine] *)
Section ONE.
Variables (k c : nat).
Local Abbreviation Q := (m_cl s k).
Lemma mine_there u cs : X.p_cs (mine s k c) = u :: cs -> cs = [] /\ nth_error (m_cs s) c = Some u.
Proof. cbn. unfold con_at. destruct (nth_error (m_cs s) c); [|discriminate]. intros [= <- <-]. auto. Qed.
Theorem flowing_picks t : (forall x k0 f d cl, t = Some x -> X.t_ph x = X.TBody k0 f d cl -> X.tx_on (q_tx Q) = Some c /\ exists y, q_tx Q = Some y /\ X.t_ph y = X.TBody c f d cl) -> PO.Flowing (X.P (q_n Q) (con_at (m_cs s) c) t (src_on c (q_src Q))).
Proof.
  intros Ht. split; cbn [X.p_src X.p_cs X.p_tx X.p_n].
  - exact (src_fst _ _ (pool_nd k)).
  - intros i m I. apply src_in in I as (_ & I). destruct (pool_source _ _ _ _ _ _ _ R I) as (w & r & a & e & C & Rm & Fr & _). exists r. split; [|exact Fr]. exists w. rewrite (con_there _ _ _ C). auto.
  - intros i i' [k0 m] I I'. apply src_in in I as (-> & I). apply src_in in I' as (_ & I'). exact (proj2 (pool_once _ _ _ _ _ _ _ _ _ R I I')).
  - intros k0 x u f d cl E Ph C. destruct (Ht _ _ _ _ _ E Ph) as (O & y & Ey & Py). destruct (pool_conn k c O) as (w & Cw). rewrite (con_there _ _ _ Cw) in C. destruct k0 as [|[|k0]]; [|discriminate C|discriminate C]. injection C as <-.
    destruct (pool_body _ _ _ _ _ _ _ Ey Py Cw) as (_ & i & e & l & r & Q1 & I & X). exists i, e, l, r. split; [exact Q1|]. split; [|exact X]. apply src_in. auto.
Qed.
Lemma moved_body t x k0 f d cl : X.tx_on t = Some c -> moved 0 t = Some x -> X.t_ph x = X.TBody k0 f d cl -> exists y, t = Some y /\ X.t_ph y = X.TBody c f d cl.
Proof. intros O E Ph. destruct t as [y|]; [|discriminate E]. injection E as <-. exists y. split; [reflexivity|]. cbn in Ph. unfold X.tx_on in O. destruct (X.t_ph y); cbn in Ph; try discriminate Ph. injection Ph as <- <- <- <-. congruence. Qed.
Lemma mine_flowing : PO.Flowing (mine s k c).
Proof.
  apply flowing_picks. intros x k0 f d cl E Ph. destruct (on_dec c (q_tx Q)) as [O|O]; [|rewrite (only_off _ _ O) in E; discriminate E]. rewrite (only_on _ _ O) in E. split; [exact O|exact (moved_body _ _ _ _ _ _ O E Ph)].
Qed.
Lemma pick_flowing : X.tx_on (q_tx Q) = Some c \/ X.tx_on (q_tx Q) = None -> PO.Flowing (pick c (as_one s k)).
Proof.
  intros O. apply flowing_picks. cbn [as_one X.p_tx]. intros x k0 f d cl E Ph. destruct O as [O|O]; [split; [exact O|exact (moved_body _ _ _ _ _ _ O E Ph)]|].
  destruct (q_tx Q) as [y|]; [|discriminate E]. injection E as <-. unfold X.tx_on in O. cbn in Ph. destruct (X.t_ph y); discriminate.
Qed.
Hypotheses (Ct : Contracts cd) (Nh : hostv <> []) (Rc : forall k, Reach hostv (as_one s k)).
Variables (o : D.st) (t0 : option X.tx).
Hypotheses (Gi : Giving hostv (twin s c) o) (Sh : forall u, nth_error (m_cs s) c = Some u -> Shape t0 u) (Rd : forall u, nth_error (m_cs s) c = Some u -> Reads (D.s_resp o) u t0) (T0 : X.tx_on (q_tx Q) = Some c -> t0 = moved 0 (q_tx Q)).
(** IV1400 *)
Theorem pick_ready : X.tx_on (q_tx Q) = Some c \/ X.tx_on (q_tx Q) = None -> Ready hostv (D.s_resp o) (pick c (as_one s k)).
Proof.
  intros On. assert (Hd : forall u cs x ca, con_at (m_cs s) c = u :: cs -> moved 0 (q_tx Q) = Some x -> X.t_ph x = X.THead 0 ca -> nth_error (m_cs s) c = Some u /\ X.tx_on (q_tx Q) = Some c /\ t0 = Some x /\ exists y ca', q_tx Q = Some y /\ X.t_ph y = X.THead c ca' /\ X.t_no x = X.t_no y).
  { intros u cs x ca Ec Et Ph. destruct (mine_there _ _ Ec) as (_ & C). split; [exact C|]. destruct (q_tx Q) as [y|] eqn:Ey; [|discriminate Et]. rewrite <- Et in *. injection Et as <-. cbn in Ph. destruct On as [On|On]; [|unfold X.tx_on in On; destruct (X.t_ph y); discriminate].
    split; [exact On|]. split; [exact (T0 On)|]. unfold X.tx_on in On. destruct (X.t_ph y) as [|k0 ca'| |] eqn:Py; try discriminate. injection On as ->. exists y, ca'. auto. }
  split; cbn [pick as_one X.p_n X.p_cs X.p_tx].
  - destruct (pool_view k) as (vs & vt & vr & pl & _ & B). exact (XF.iv_held _ _ (W.go_inv _ _ (proj1 (run_good _ _ _ B)))).
  - intros u cs x ca Ec Et Ph. destruct (Hd _ _ _ _ Ec Et Ph) as (C & O & T & y & ca' & Ey & Py & No). split; [rewrite No; exact (pool_waits _ _ _ _ Ey Py)|].
    destruct (Sh _ C) as ((l & a & p & (A1 & _) & A2 & _) & _). exists l, a. split; [exact A1|]. apply (A2 _ T). rewrite T. cbn. now rewrite Ph.
  - intros i e E. destruct (gi_each _ _ _ Gi _ _ E) as (_ & _ & _ & a & q & r & _ & _ & Ok & _ & Tx). eauto.
  - intros N. unfold con_at in N. destruct (nth_error (m_cs s) c) as [u|] eqn:C; [|congruence]. unfold asked. cbn [pick as_one X.p_cs]. rewrite (con_there _ _ _ C). rewrite <- (renum_len (X.u_att u)), <- (twin_asked _ _ _ C).
    destruct (Nat.le_gt_cases (length (D.s_resp o)) (length (asked (twin s c)))) as [L|L]; [exact L|]. destruct (nth_error (D.s_resp o) (length (asked (twin s c)))) as [e|] eqn:N0; [|apply nth_error_None in N0; lia]. destruct (gi_each _ _ _ Gi _ _ N0) as (_ & _ & _ & a & _ & _ & Ea & _).
    assert (length (asked (twin s c)) < length (asked (twin s c))); [|lia]. apply nth_error_Some. congruence.
  - intros u cs x ca e Ec Et Ph Ee. destruct (Hd _ _ _ _ Ec Et Ph) as (C & O & T & _). destruct (gi_each _ _ _ Gi _ _ Ee) as (G1 & G2 & G3 & a & q & r & Ea & Mq & G4). do 3 (split; [assumption|]).
    destruct (pool_last _ _ _ O C) as (l & a1 & A1 & Wh). pose proof (re_place _ _ _ (Rd _ C)) as Pl. unfold Place in Pl. rewrite T in Pl. unfold X.tx_on in Pl. rewrite Ph in Pl. destruct Pl as (Pl & _). assert (Ln : length (X.u_rd u) = length l) by (rewrite A1, length_app in Pl; cbn in Pl; lia).
    rewrite Ln in *. assert (E1 : nth_error (X.u_att u) (length l) = Some a1) by (rewrite A1, nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite (twin_asked _ _ _ C), renum_nth, E1 in Ea. injection Ea as <-.
    exists a1, q, r. split; [unfold asked; cbn [pick as_one X.p_cs]; rewrite (con_there _ _ _ C); exact E1|]. split; [|exact G4]. refine (made_more hostv (as_one s k) (pick c (as_one s k)) _ _ _ (proj2 (twin_made cd hostv s R _ _ _ _ _ q C E1 Wh) Mq)). apply more_refl.
Qed.
End ONE.
End STATE.

(** ** What it does elsewhere *)
Lemma piece_off k x u n' s i e : Mrun s -> forall y c f d cl v, q_tx (m_cl s k) = Some y -> X.t_ph y = X.TBody c f d cl -> nth_error (m_cs s) c = Some v -> X.piece x u (q_n (m_cl s k)) n' ->
  forall c' m, In (i, Some (c', m)) (q_src (m_cl s k)) -> c' <> c -> XL.FE (q_n (m_cl s k)) i e -> XL.FE n' i e.
Proof.
  intros R y c f d cl v Ey Py C Pc c' m I N Fe. destruct (pool_body s R _ _ _ _ _ _ _ Ey Py C) as (_ & i0 & e0 & l & r & _ & I0 & F0 & U0). destruct (XL.piece_fe _ _ _ _ _ _ Pc (pool_turns s R k) F0 U0) as (e1 & _ & _ & _ & X). apply X. left. split; [|exact Fe].
  intros ->. pose proof (XL.fst_unique _ _ _ _ (pool_nd s R k) I I0). congruence.
Qed.
Lemma others_stay s k p' c : Mrun s -> X.pstep cd host (as_one s k) p' -> X.tx_on (q_tx (m_cl s k)) <> Some c -> forall i m e, In (i, Some (c, m)) (q_src (m_cl s k)) -> XL.FE (q_n (m_cl s k)) i e -> XL.FE (X.p_n p') i e.
Proof.
  intros R S N i m e I Fe. pose proof (piece_off k) as Po. remember (as_one s k) as p eqn:Ep. unfold as_one in Ep.
  destruct S; injection Ep as En Ec Et Es; cbn [X.p_n]; rewrite <- ?En in *; try exact Fe.
  - apply (XL.side_fe _ _ _ H). exact Fe.
  - destruct (XL.own_at _ _ H) as (y & Er). apply (XL.fe_app _ _ _ Er). auto.
  - destruct (XL.answer_at _ _ _ _ _ H10) as (y & Er). apply (XL.fe_app _ _ _ Er). auto.
  - assert (Nk : c <> k0) by (intros ->; apply N; now rewrite <- Et). cbv zeta in H1. rewrite En, Ec in *. destruct (X.over f'); [|destruct H1 as [(_ & ->)|(_ & H1)]; [exact Fe|]]; (eapply (Po _ _ _ s); [exact R|symmetry; exact Et|reflexivity|exact H|exact H1|exact I|exact Nk|exact Fe]).
  - assert (Nk : c <> k0) by (intros ->; apply N; now rewrite <- Et). rewrite En, Ec in *. eapply (Po _ _ _ s); [exact R|symmetry; exact Et|reflexivity|exact H|exact H1|exact I|exact Nk|exact Fe].
  - assert (Nk : c <> k0) by (intros ->; apply N; now rewrite <- Et). rewrite En, Ec in *. eapply (Po _ _ _ s); [exact R|symmetry; exact Et|reflexivity|exact H|exact H0|exact I|exact Nk|exact Fe].
  - destruct (XL.own_at _ _ H0) as (y & Er). apply (XL.fe_app _ _ _ Er). auto.
  - destruct (XL.own_at _ _ H) as (y & Er). apply (XL.fe_app _ _ _ Er). auto.
Qed.
End POOL.
