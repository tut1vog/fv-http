(** * HF-X-I, HFX08 (file HXRead): the executions of [HFXRun] and the
      relations the response results are stated on

    - the labels: an execution's events carry the labels of
      [SOFour.JTr] ([jl], [xrun_jtr]) on the very same steps, and every
      labelled run is one of an execution ([jtr_xrun]);
    - [SORead.STRun] is an execution with a condition ([SteadyT]) on the
      whole of its past ([xrun_strun], [strun_xrun]); the condition is
      not one to be in the execution.  [steady_begun] says what it comes
      to: each response of the connection's own 408 was generated after
      the client had begun the request of that number;
    - [path_xrun], [xrun_path]: the paths of [HSClose.JPathG] are the
      server's states along an execution ([spath]), and the states along
      any execution are such a path;
    - [read_gen]: what the client read under request [i] as the [n]-th
      response is, octet for octet, the [n]-th response the server
      generated in group [i].  Under [Framings] and [SteadyT]; without
      them it does not hold: [cross_apart] is an execution whose client
      reads, and records under a request, octets that are no generated
      response. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  SORead SOResp SONs SOFour HFLimits HSRefuse HSIdle HSClose HSEvent HFXRun HFXInst.
Import ListNotations.

Set Default Goal Selector "!".

(** ** Labels *)
Definition jl (e : xev) : jev := match e with XcRead i _ a z _ _ => JRec i a z | _ => JNone end.
Definition jls (t : list xev) : list jev := map jl t.

Lemma jl_step c d t b e b' : XRun c d t b -> XStep c d b e b' -> jlab b b' = jl e.
Proof.
  intros R (_ & -> & Fa)%xstep_parts. destruct b as [k s]. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI.
  destruct (ki_suffix _ _ KI) as (v & E). unfold xapply. cbn [fst snd] in *.
  destruct e as [| | | |i r a e fin m| | | | | | | | | | | | | | | |]; try (apply jlab_same; reflexivity).
  destruct Fa as (-> & -> & Le & _). cbn [fst snd] in *. unfold jlab. cbn [fst kapply c_got jl]. rewrite nth_error_app2, Nat.sub_diag by lia. cbn [nth_error].
  unfold cpos, kpos in *. cbn [c_all c_in]. rewrite length_skipn. rewrite E, length_app in *. f_equal; lia.
Qed.
Theorem xrun_jtr c d t b : XRun c d t b -> JTr c d (jls t) (steps t) b.
Proof.
  induction 1 as [|t b e b' R IH S1]; [constructor|]. unfold jls. rewrite map_app, steps_snoc, <- (xrun_state _ _ _ _ R). cbn [map].
  rewrite <- (jl_step _ _ _ _ _ _ R S1). apply xstep_parts in S1 as (H & -> & _). exact (JT_step _ _ _ _ _ _ IH H).
Qed.
Theorem jtr_xrun c d l u b : JTr c d l u b -> exists t, XRun c d t b /\ jls t = l /\ steps t = u.
Proof.
  induction 1 as [|l u b b' _ (t & R & <- & <-) H]; [exists []; split; [constructor|auto]|].
  destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ R) H) as (e & S1). exists (t ++ [e]). split; [exact (XR_step _ _ _ _ _ _ R S1)|].
  rewrite (jl_step _ _ _ _ _ _ R S1). split; [apply map_app|]. rewrite steps_snoc, <- (xrun_state _ _ _ _ R), <- (proj1 (proj2 S1)). reflexivity.
Qed.

Lemma jls_recs t : recs (jls t) = map (fun x => (rd_owner x, rd_from x, rd_to x)) (reads_in t).
Proof. induction t as [|e t IH]; [reflexivity|]. unfold recs, jls, reads_in in *. cbn [map flat_map]. rewrite map_app, <- IH. destruct e; reflexivity. Qed.

(** ** Steady executions *)
Definition SteadyT (t : list xev) : Prop := forall t1 t2, t = t1 ++ t2 -> s_done (snd (replay t1)) <= length (c_sent (fst (replay t1))).
Lemma steadyt_prefix t t' : SteadyT (t ++ t') -> SteadyT t.
Proof. intros H t1 t2 ->. apply (H t1 (t2 ++ t')). rewrite app_assoc. reflexivity. Qed.
Lemma snoc_split {A : Type} (t t1 t2 : list A) e : t ++ [e] = t1 ++ t2 -> (t2 = [] /\ t1 = t ++ [e]) \/ exists t2', t2 = t2' ++ [e] /\ t = t1 ++ t2'.
Proof.
  intros E. destruct t2 as [|x l] using rev_ind; [left; rewrite app_nil_r in E; auto|clear IHl]. rewrite app_assoc in E. apply app_inj_tail in E as [-> ->]. right. eauto.
Qed.
Lemma steadyt_snoc t e : SteadyT t -> s_done (snd (replay (t ++ [e]))) <= length (c_sent (fst (replay (t ++ [e])))) -> SteadyT (t ++ [e]).
Proof. intros H H1 t1 t2 E. apply snoc_split in E as [(_ & ->)|(t2' & _ & E)]; [exact H1|exact (H _ _ E)]. Qed.

Theorem xrun_strun c d t b : XRun c d t b -> SteadyT t -> STRun c d (jls t) b.
Proof.
  induction 1 as [|t b e b' R IH S1]; intros Sy; [constructor|]. unfold jls. rewrite map_app. cbn [map]. rewrite <- (jl_step _ _ _ _ _ _ R S1).
  apply (ST_step _ _ _ _ _ (IH (steadyt_prefix _ _ Sy)) (xstep_jstep _ _ _ _ _ S1)). pose proof (Sy (t ++ [e]) [] ltac:(rewrite app_nil_r; reflexivity)) as X.
  rewrite <- (xrun_state _ _ _ _ (XR_step _ _ _ _ _ _ R S1)) in X. exact X.
Qed.
Theorem strun_xrun c d l b : STRun c d l b -> exists t, XRun c d t b /\ jls t = l /\ SteadyT t.
Proof.
  induction 1 as [|l b b' _ (t & R & <- & Sy) H Dn].
  - exists []. split; [constructor|]. split; [reflexivity|]. intros t1 t2 E. symmetry in E. apply app_eq_nil in E as [-> _]. cbn. lia.
  - destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ R) H) as (e & S1). pose proof (XR_step _ _ _ _ _ _ R S1) as R'. exists (t ++ [e]). split; [exact R'|].
    rewrite (jl_step _ _ _ _ _ _ R S1). split; [apply map_app|]. apply (steadyt_snoc _ _ Sy). rewrite <- (xrun_state _ _ _ _ R'). exact Dn.
Qed.

(** Every response of group [i] was generated when the client had begun
    request [i]. *)
Definition GenAfterBegun (t : list xev) (i : nat) : Prop :=
  forall t1 e t2, t = t1 ++ e :: t2 -> (exists g, In g (ev_gens e) /\ ri_group g = i) -> i < length (begun t1).
Lemma genafter_prefix t t' i : GenAfterBegun (t ++ t') i -> GenAfterBegun t i.
Proof. intros H t1 e t2 ->. apply (H t1 e (t2 ++ t')). rewrite <- app_assoc. reflexivity. Qed.

Lemma begun_length c d t k s : XRun c d t (k, s) -> length (begun t) = length (c_sent k).
Proof.
  intros R. destruct (begun_sent _ _ _ _ _ R) as (us & L & -> & _). revert us L. generalize 0 at 1. generalize 0.
  induction (c_sent k) as [|q qs IH]; intros a i [|u us] L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. cbn in L. lia.
Qed.
Lemma answered_new c d t k s e b' i gs m : XRun c d t (k, s) -> XStep c d (k, s) e b' -> Answers s i gs -> s_said (snd b') = s_said s ++ [map fst (s_pre s) ++ news gs] ->
  s_log (snd b') = s_log s -> nth_error (s_log s) i = Some (Idled m) -> exists g, In g gs /\ ri_group g = i.
Proof.
  intros R S1 (_ & Ei & Eg & _) Es El N. pose proof (xrun_jrun _ _ _ _ R) as J. pose proof (xrun_jrun _ _ _ _ (XR_step _ _ _ _ _ _ R S1)) as J'.
  assert (Ep : s_pre s = []).
  { destruct (s_pre s) as [|x p] eqn:Ep; [reflexivity|exfalso]. destruct (jrun_prefrom _ _ _ J ltac:(cbn [snd]; rewrite Ep; discriminate)) as (_ & T & _). cbn [snd] in T.
    rewrite <- Ei in T. destruct (T _ N) as (q & X). discriminate X. }
  destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls. destruct b' as [k' s']. cbn [snd] in *. destruct (conn_ends _ _ _ _ J') as (_ & Rs' & _).
  assert (Nw : nth_error (s_said s') i = Some (news gs)) by (rewrite Es, Ep, Ei, nth_error_app2, <- Ls, Nat.sub_diag by lia; reflexivity).
  destruct (server_reply _ _ _ _ Rs' Nw) as (a & w & h & Na & Rp & _). rewrite El, N in Na. injection Na as <-. destruct Rp as (r & dd & E & _).
  destruct gs as [|g gs]; [discriminate E|]. exists g. split; [left; reflexivity|]. apply (insts_group i (length (s_pre s)) (length (s_out s)) (news (g :: gs)) (map ri_text (g :: gs))).
  rewrite <- Eg. left. reflexivity.
Qed.

(** That is all [SteadyT] asks, of the connection's own 408. *)
Theorem steady_begun c d t b : XRun c d t b -> (forall i m, nth_error (s_log (snd b)) i = Some (Idled m) -> GenAfterBegun t i) -> SteadyT t.
Proof.
  induction 1 as [|t [k s] e b' R IH S1]; intros H.
  - intros t1 t2 E. symmetry in E. apply app_eq_nil in E as [-> _]. cbn. lia.
  - destruct (jstep_kept _ _ _ _ (xstep_jstep _ _ _ _ _ S1)) as (Gl & _ & Gs & _). cbn [fst snd] in *.
    assert (IH' : SteadyT t) by (apply IH; intros i m N; exact (genafter_prefix _ _ _ (H i m (grows_nth _ _ _ _ Gl N)))).
    pose proof (XR_step _ _ _ _ _ _ R S1) as R'. apply (steadyt_snoc _ _ IH'). rewrite <- (xrun_state _ _ _ _ R').
    pose proof (IH' t [] ltac:(rewrite app_nil_r; reflexivity)) as D0. rewrite <- (xrun_state _ _ _ _ R) in D0. cbn [fst snd] in D0.
    destruct Gs as (tl & Gs). pose proof (f_equal (@length _) Gs) as Lgs. rewrite length_app in Lgs.
    assert (Same : s_done (snd b') = s_done s -> s_done (snd b') <= length (c_sent (fst b'))) by (intros ->; lia).
    assert (New : forall i gs, Answers s i gs -> s_done (snd b') = S i -> s_said (snd b') = s_said s ++ [map fst (s_pre s) ++ news gs] -> s_log (snd b') = s_log s -> ev_gens e = gs ->
        s_done (snd b') <= length (c_sent (fst b'))).
    { intros i gs An Ed Es El Eg. pose proof An as (_ & Ei & _ & en & Nl & _). rewrite Ed. destruct (asked en) eqn:Ak.
      - pose proof (conn_asked _ _ _ _ _ _ (xrun_jrun _ _ _ _ R) Nl Ak). lia.
      - destruct en as [q|st m|m]; try discriminate Ak. assert (Nl' : nth_error (s_log (snd b')) i = Some (Idled m)) by (rewrite El; exact Nl).
        pose proof (H i m Nl' t e [] eq_refl) as X. rewrite Eg in X. specialize (X (answered_new _ _ _ _ _ _ _ _ _ _ R S1 An Es El Nl)). rewrite (begun_length _ _ _ _ _ R) in X. lia. }
    destruct S1 as (_ & -> & Fa). unfold xapply in *. cbn [fst snd] in *.
    destruct e; try (apply Same; reflexivity).
    + pose proof (proj1 (proj2 Fa)) as Ei. cbn [snd] in Ei. exact (New _ _ Fa ltac:(rewrite Ei; reflexivity) eq_refl eq_refl eq_refl).
    + pose proof (proj1 (proj2 Fa)) as Ei. cbn [snd] in Ei. exact (New _ _ Fa ltac:(rewrite Ei; reflexivity) eq_refl eq_refl eq_refl).
Qed.
(** And it asks that: on a steady execution every response was generated
    after the client had begun the request of its group. *)
Theorem begun_steady c d t b : XRun c d t b -> SteadyT t -> forall i, GenAfterBegun t i.
Proof.
  intros R Sy i t1 e t2 -> (g & Ig & Eg). change (e :: t2) with ([e] ++ t2) in R, Sy. rewrite app_assoc in R, Sy.
  destruct (xrun_split _ _ _ _ _ R) as (b1 & R1 & _). destruct (xrun_last _ _ _ _ _ R1) as ((k & s) & R0 & S1). rewrite (begun_length _ _ _ _ _ R0).
  pose proof (Sy (t1 ++ [e]) t2 eq_refl) as D. rewrite <- (xrun_state _ _ _ _ R1) in D. destruct S1 as (_ & -> & Fa). unfold xapply in D. cbn [fst snd] in D, Fa.
  destruct e as [| | | | | | | | | | | | | | |j gs cl|j gs|g' cl| | |]; try destruct Ig; cbn [ev_gens sapply kapply s_done] in *.
  1,2: destruct Fa as (_ & -> & E & _); cbn [snd] in E; rewrite E in Ig; rewrite <- Eg, (insts_group _ _ _ _ _ _ Ig); lia.
  - subst g'. destruct Fa as (_ & G & Dq & _ & _ & q & M & _). cbn [snd] in *. destruct (conn_head _ _ _ _ _ (xrun_jrun _ _ _ _ R0) M) as (q' & Nq & _).
    rewrite <- Eg, G, Dq. apply nth_error_Some. congruence.
  - contradiction.
Qed.
(** With no such 408 it asks nothing. *)
Corollary steady_taken c d t b : XRun c d t b -> (forall i m, nth_error (s_log (snd b)) i <> Some (Idled m)) -> SteadyT t.
Proof. intros R N. apply (steady_begun _ _ _ _ R). intros i m X. destruct (N i m X). Qed.

(** ** The server's states along an execution *)
Definition spath_from (p : (cconn * sconn) * list sconn) (t : list xev) : (cconn * sconn) * list sconn :=
  fold_left (fun p e => let b' := xapply e (fst p) in (b', if server_ev e then snd b' :: snd p else snd p)) t p.
Definition spath (t : list xev) : list sconn := snd (spath_from (jfresh, [sfresh]) t).
Lemma spath_state t : fst (spath_from (jfresh, [sfresh]) t) = replay t.
Proof.
  unfold replay. generalize jfresh, [sfresh]. induction t as [|e t IH]; intros b ss; [reflexivity|]. exact (IH (xapply e b) _).
Qed.
Lemma spath_snoc t e : spath (t ++ [e]) = if server_ev e then snd (replay (t ++ [e])) :: spath t else spath t.
Proof. rewrite replay_snoc, <- spath_state. unfold spath, spath_from. rewrite fold_left_app. reflexivity. Qed.
Theorem path_xrun P Q c d b ss : JPathG P Q c d b ss -> exists t, XRun c d t b /\ spath t = ss.
Proof.
  induction 1 as [|k k' s ss _ (t & R & <-) H B F _|k s s' ss _ (t & R & <-) H B F _]; [exists []; split; [constructor|reflexivity]|..].
  - destruct (xstep_client _ _ _ _ _ (xrun_jrun _ _ _ _ R) H B F) as (e & Sd & X). exists (t ++ [e]). split; [exact (XR_step _ _ _ _ _ _ R X)|]. rewrite spath_snoc, Sd. reflexivity.
  - destruct (xstep_server _ _ _ _ _ (xrun_jrun _ _ _ _ R) H B F) as (e & Sd & X). pose proof (XR_step _ _ _ _ _ _ R X) as R'.
    exists (t ++ [e]). split; [exact R'|]. rewrite spath_snoc, Sd, <- (xrun_state _ _ _ _ R'). reflexivity.
Qed.

(** The other way round: the server's states along any execution are a
    path, when each step meets what the path asks of it. *)
Theorem xrun_path P Q c d t b : XRun c d t b ->
  (forall t1 e t2, t = t1 ++ e :: t2 -> let b0 := replay t1 in let b1 := replay (t1 ++ [e]) in
    if server_ev e then Q d (snd b0) (snd b1) else P c (fst b0) (fst b1)) -> JPathG P Q c d b (spath t).
Proof.
  induction 1 as [|t b e b' R IH S1]; intros H; [apply JG_here|]. pose proof (xrun_state _ _ _ _ R) as E0. pose proof (xrun_state _ _ _ _ (XR_step _ _ _ _ _ _ R S1)) as E1.
  specialize (H t e [] eq_refl) as He. cbn in He. rewrite <- E0, <- E1 in He.
  assert (J : JPathG P Q c d b (spath t)) by (apply IH; intros t1 e1 t2 ->; exact (H t1 e1 (t2 ++ [e]) ltac:(rewrite <- app_assoc; reflexivity))).
  rewrite spath_snoc, <- E1. pose proof (xstep_acts _ _ _ _ _ S1) as A. destruct b as [k s], b' as [k' s']. cbn [fst snd] in *.
  destruct (server_ev e); destruct A as (-> & S2 & B & F); [exact (JG_server _ _ _ _ _ _ _ _ J S2 B F He)|exact (JG_client _ _ _ _ _ _ _ _ J S2 B F He)].
Qed.
(** What [HFLimits.RefusalStep] asks, at the events that take a refusal. *)
Definition RefusalsT (t : list xev) : Prop :=
  forall t1 i st f a e m due t2, t = t1 ++ XsTake i (Refused st f) a e m due :: t2 -> RefusalEntry (s_in (snd (replay t1))) (Refused st f).
Lemma refusal_event d e b : (forall i st f a z m due, e = XsTake i (Refused st f) a z m due -> RefusalEntry (s_in (snd b)) (Refused st f)) ->
  RefusalStep d (snd b) (snd (xapply e b)).
Proof.
  intros H x E. unfold xapply in E. cbn [fst snd] in E.
  destruct e; cbn [sapply s_log] in E; try (exfalso; apply (f_equal (@length _)) in E; rewrite length_app in E; cbn [length] in E; lia).
  apply app_inv_head in E. injection E as <-. destruct en; try exact I. exact (H _ _ _ _ _ _ _ eq_refl).
Qed.
Corollary xrun_refusal_path c d t b : XRun c d t b -> RefusalsT t -> JPathG AnyStep RefusalStep c d b (spath t).
Proof.
  intros R H. apply (xrun_path _ _ _ _ _ _ R). intros t1 e t2 -> b0 b1. subst b0 b1. destruct (server_ev e); [|exact I]. rewrite replay_snoc. apply refusal_event.
  intros i st f a z m due ->. exact (H _ _ _ _ _ _ _ _ _ eq_refl).
Qed.

Lemma refusals_none c d t b : XRun c d t b -> (forall st f, ~ In (Refused st f) (s_log (snd b))) -> RefusalsT t.
Proof.
  destruct b as [k s]. intros R H t1 i st f a e m due t2 ->. exfalso. apply (H st f). cbn [snd]. rewrite <- (proj1 (takes_log _ _ _ _ _ R)).
  apply in_map_iff. exists (mkTaking i (Refused st f) a e). split; [reflexivity|]. unfold takes. rewrite prefix_events. apply in_app_iff. right. left. reflexivity.
Qed.

(** ** What was read is what was generated *)

(** The texts of a group, for the client's own request. *)
Lemma cut_swap m m' r us st : Cut m [r] us -> rsp_status r = st -> In st [301; 400; 408; 411; 413; 414; 417; 431; 501; 505] ->
  bytes_eqb m s_HEAD = bytes_eqb m' s_HEAD -> Cut m' [r] us.
Proof.
  intros C St I0 H. destruct (refused_framing m _ I0) as [T1 N1]. destruct (refused_framing m' _ I0) as [T2 N2]. rewrite <- St in T1, T2, N1, N2.
  assert (J : rsp_status r <> 101) by (intros E; rewrite St in E; rewrite E in I0; cbn [In] in I0; repeat (destruct I0 as [I0|I0]; [discriminate I0|]); exact I0).
  assert (Li : interim (rsp_status r) = false) by (rewrite St; cbn [In] in I0; repeat (destruct I0 as [<-|I0]; [reflexivity|]); destruct I0).
  assert (X : exists u dd k, us = [u] /\ Wrote m false [r] u dd k).
  { inversion C as [|r0 u B|r0 u k ws us' U C']; subst; [exists u, true, CClose; split; [reflexivity|exact (W_close _ _ _ _ B)]|].
    inversion C'; subst. exists u, false, k. split; [reflexivity|]. exact (W_final _ _ _ _ _ U Li ltac:(intros E; contradiction)). }
  destruct X as (u & dd & k & -> & W). apply (wrote_method m m' false false r u dd k) in W; [|congruence|congruence|exact J].
  inversion W as [r0 u0 k0 U _ _|r0 u0 B|r0 u0 k0 ws0 w0 d0 k1 _ _ _ W0]; subst; [exact (Cut_cons _ _ _ _ _ _ U (Cut_nil _))|exact (Cut_close _ _ _ B)|inversion W0].
Qed.
Lemma cut_client c d t k s m ws us q j : XRun c d t (k, s) -> Framings k s -> nth_error (vgroups s) j = Some ws -> nth_error (c_sent k) j = Some q -> Cut m ws us ->
  (forall a, nth_error (s_log s) j = Some a -> m = amethod a) -> (nth_error (s_log s) j = None -> exists q, nth_error (c_sent k) j = Some q /\ m = req_method q) ->
  Cut (req_method q) ws us.
Proof.
  intros R F Nw Q C Ha Hn. pose proof (xrun_jrun _ _ _ _ R) as J. destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls.
  destruct (nth_error (s_log s) j) as [a|] eqn:Na; [|destruct (Hn eq_refl) as (q' & Q' & ->); rewrite Q in Q'; injection Q' as <-; exact C].
  rewrite (Ha _ eq_refl) in C. destruct a as [q'|st m'|m'].
  { destruct (conn_requests _ _ _ _ _ _ J Na) as (q0 & Q0 & X & _). rewrite Q in Q0. injection Q0 as <-. cbn [amethod] in C. rewrite <- (proj1 X) in C. exact C. }
  all: assert (Ns : nth_error (s_said s) j = Some ws) by
    (unfold vgroups in Nw; destruct (Nat.lt_ge_cases j (length (s_said s))) as [L|L]; [rewrite nth_error_app1 in Nw by exact L; exact Nw|exfalso];
     rewrite nth_error_app2 in Nw by exact L; destruct (s_pre s) as [|x p] eqn:Ep; [destruct (j - length (s_said s)); discriminate Nw|];
     assert (Ej : j = s_done s) by (destruct (j - length (s_said s)) as [|[|y]] eqn:X; try discriminate Nw; lia);
     destruct (jrun_prefrom _ _ _ J ltac:(cbn [snd]; rewrite Ep; discriminate)) as (_ & T & _); cbn [snd] in T; rewrite <- Ej in T; destruct (T _ Na) as (q0 & X); discriminate X).
  all: destruct (server_reply _ _ _ _ Rs Ns) as (a & w & h & Na' & Rp & _); rewrite Na in Na'; injection Na' as <-; destruct Rp as (r & dd & -> & St & _).
  - destruct (refused_in _ _ _ _ _ _ _ _ _ (server_log _ _ Rs) (nth_error_In _ _ Na)) as (y & u & v & e & _ & _ & H).
    exact (cut_swap _ _ _ _ _ C St (refused_status _ _ _ _ _ H) (F _ _ _ _ Na eq_refl Q)).
  - exact (cut_swap _ _ _ _ _ C St ltac:(cbn; tauto) (F _ _ _ _ Na eq_refl Q)).
Qed.

(** One group: a text of it that ends by itself, at the front of the
    same octets, is cut the same way. *)
Lemma cut_piece m up ws w dd h us b b' : Wrote m up ws w dd h -> dd = false -> Cut m ws us -> w ++ b = concat us ++ b' ->
  w = concat us /\ forall n r p x, Piece m up ws w n r p x -> p = concat (firstn n us) /\ nth_error us n = Some x /\ nth_error ws n = Some r.
Proof.
  intros W. revert us b b'. induction W as [r u k U I0 J0|r u C0|r u k0 ws w dd k U I0 Nc W IH]; intros us b b' Ed C E; [|discriminate Ed|].
  - inversion C as [|r0 u0 B|r0 u0 k0 ws0 us0 U0 C0]; subst.
    + cbn [concat] in E. rewrite app_nil_r in E. destruct (octets_not_close _ _ _ _ _ _ _ _ U B E).
    + inversion C0; subst. cbn [concat] in E |- *. rewrite app_nil_r in E |- *. destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U U0 E) as [-> _]. split; [reflexivity|].
      intros n r1 p x P. inversion P as [r2 w2 d2 k2 W2|r2 u2 k2 ws2 w2 U2 I2 N2|r2 u2 k2 ws2 w2 j2 r3 p3 t3 U2 I2 P2]; subst; [auto|destruct (N2 eq_refl)|inversion P2].
  - inversion C as [|r0 u0 B|r0 u0 k1 ws0 us0 U0 C0]; subst; [destruct (wrote_some _ _ _ _ _ _ W eq_refl)|].
    cbn [concat] in E |- *. rewrite <- !app_assoc in E. destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U U0 E) as [<- E1]. destruct (IH _ _ _ eq_refl C0 E1) as [-> Pc]. split; [reflexivity|].
    intros n r1 p x P. inversion P as [r2 w2 d2 k2 W2 E2 E3|r2 u2 k2 ws2 w2 U2 I2 N2 E2 E3|r2 u2 k2 ws2 w2 j2 r3 p3 t3 U2 I2 P2 E2 E3]; subst.
    + destruct (wrote_some _ _ _ _ _ _ W eq_refl).
    + destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U2 U E3) as [-> _]. auto.
    + destruct (rsp_text_unique _ _ _ _ _ _ _ _ _ U2 U E3) as [-> ->]. destruct (Pc _ _ _ _ P2) as (-> & Nx & Nr). auto.
Qed.
Lemma cut_layout qs rs v : GTexts qs rs v -> forall Ts b b', length rs = length Ts ->
  (forall j q ws us, nth_error qs j = Some q -> nth_error rs j = Some ws -> nth_error Ts j = Some us -> Cut (req_method q) ws us) ->
  v ++ b = concat (concat Ts) ++ b' -> v = concat (concat Ts).
Proof.
  induction 1 as [|qs rs v q ws w h G IH W]; intros Ts b b' L C E; [destruct Ts; [reflexivity|discriminate L]|].
  destruct Ts as [|us Ts _] using rev_ind; [rewrite length_app in L; cbn in L; lia|]. rewrite !length_app in L. cbn in L.
  pose proof (gtexts_length _ _ _ G) as Lg. rewrite !concat_app in E |- *. cbn [concat] in E |- *. rewrite app_nil_r in E |- *. rewrite <- !app_assoc in E.
  assert (Ev : v = concat (concat Ts)).
  { apply (IH Ts _ _ ltac:(lia)) in E; [exact E|]. intros j q0 ws0 us0 N1 N2 N3.
    assert (Lj : j < length qs) by (apply nth_error_Some; congruence). apply (C j); rewrite nth_error_app1 by lia; assumption. }
  rewrite <- Ev in E |- *. apply app_inv_head in E. f_equal. refine (proj1 (cut_piece _ _ _ _ _ _ _ _ _ W eq_refl _ E)).
  apply (C (length qs)); rewrite nth_error_app2 by lia; [rewrite Nat.sub_diag|rewrite Lg, Nat.sub_diag|replace (length qs - length Ts) with 0 by lia]; reflexivity.
Qed.

Lemma concat_at (Ts : list (list bytes)) i us : nth_error Ts i = Some us -> exists z, concat (concat Ts) = concat (concat (firstn i Ts)) ++ concat us ++ z.
Proof.
  intros N. exists (concat (concat (skipn (S i) Ts))). rewrite <- (firstn_skipn i Ts) at 1. rewrite !concat_app. f_equal.
  assert (E : skipn i Ts = us :: skipn (S i) Ts) by (clear -N; revert i N; induction Ts as [|u0 Ts IH]; intros [|i] N; try discriminate N; [injection N as ->; reflexivity|exact (IH _ N)]).
  rewrite E. cbn [concat]. apply concat_app.
Qed.
Lemma nth_firstn_some {A : Type} n (l : list A) j x : nth_error (firstn n l) j = Some x -> nth_error l j = Some x.
Proof. intros N. rewrite <- (firstn_skipn n l). rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.

(** Where group [i] starts, and how it is cut, on any execution whose
    octets the texts of the groups before it are at the front of. *)
Lemma group_place c d t k s i q ws v0 y : XRun c d t (k, s) -> Framings k s -> GTexts (firstn i (c_sent k)) (firstn i (vgroups s)) v0 -> s_out s ++ s_left s = v0 ++ y ->
  nth_error (c_sent k) i = Some q -> nth_error (vgroups s) i = Some ws ->
  exists us z, Cut (req_method q) ws us /\ of_group i (gens t) = insts i 0 (length v0) ws us /\ y = concat us ++ z.
Proof.
  intros R F G Ey Nq Nw. destruct (gens_layout _ _ _ _ _ R) as (Ts & L & Eg & Et & Cs).
  assert (Li : i < length (vgroups s)) by (apply nth_error_Some; congruence).
  destruct (nth_error Ts i) as [us|] eqn:Nu; [|apply nth_error_None in Nu; lia]. destruct (concat_at _ _ _ Nu) as (z & Ez).
  assert (C : forall j q ws us, nth_error (c_sent k) j = Some q -> nth_error (vgroups s) j = Some ws -> nth_error Ts j = Some us -> Cut (req_method q) ws us).
  { intros j q0 ws0 us0 N1 N2 N3. destruct (Cs _ _ _ N2 N3) as (m & C & A & B). exact (cut_client _ _ _ _ _ _ _ _ _ _ R F N2 N1 C A B). }
  assert (Ev : v0 = concat (concat (firstn i Ts))).
  { apply (cut_layout _ _ _ G (firstn i Ts) y (concat us ++ z)); [rewrite !length_firstn; lia| |rewrite <- Ez, Et, Ey; reflexivity].
    intros j q0 ws0 us0 N1 N2 N3. exact (C j _ _ _ (nth_firstn_some _ _ _ _ N1) (nth_firstn_some _ _ _ _ N2) (nth_firstn_some _ _ _ _ N3)). }
  exists us, z. split; [exact (C _ _ _ _ Nq Nw Nu)|]. split; [rewrite Eg, Ev; exact (glay_nth 0 0 _ _ _ _ _ L Nw Nu)|].
  rewrite Et, Ey, <- Ev in Ez. exact (app_inv_head _ _ _ Ez).
Qed.
Lemma insts_get i a ws us n r u : length ws = length us -> nth_error ws n = Some r -> nth_error us n = Some u ->
  exists g, nth_error (insts i 0 a ws us) n = Some g /\ g = mkRinst i n r u (a + length (concat (firstn n us))).
Proof.
  intros L N1 N2. destruct (insts_some i 0 a _ _ _ _ L N1) as (g & N). exists g. split; [exact N|]. destruct (insts_nth _ _ _ _ _ _ _ N) as (A & B & C & D & E). destruct g. cbn in *. congruence.
Qed.

Theorem read_gen c d t k s : XRun c d t (k, s) -> SteadyT t -> Framings k s -> reads k ->
  forall i n a e, i < c_owner k -> nth_error (recs_at i (jls t)) n = Some (a, e) ->
  exists g, In g (gens t) /\ ri_group g = i /\ ri_ord g = n /\ ri_span g = (a, e).
Proof.
  intros R Sy F Rk i n a e L N. pose proof (xrun_strun _ _ _ _ R Sy) as T.
  destruct (inst_attrib_rv _ _ _ _ _ T F Rk i L) as (q & v0 & w & ws & h & Nq & G & Nw & W & _ & (y & By) & _ & Pc & _).
  destruct (Pc _ _ _ N) as (r & p & x & P & Ea & Ee).
  destruct (group_place _ _ _ _ _ _ _ _ _ (w ++ y ++ s_left s) R F G ltac:(rewrite By, <- !app_assoc; reflexivity) Nq Nw) as (us & z & C & Eg & Ez).
  destruct (cut_piece _ _ _ _ _ _ _ _ _ W eq_refl C Ez) as [_ Pp]. destruct (Pp _ _ _ _ P) as (-> & Nx & Nr).
  destruct (insts_get i (length v0) _ _ _ _ _ (cut_len _ _ _ C) Nr Nx) as (g & Ng & Eq). exists g.
  split; [rewrite <- Eg in Ng; apply nth_error_In, filter_In in Ng; exact (proj1 Ng)|]. subst g. split; [reflexivity|]. split; [reflexivity|]. unfold ri_span. cbn [ri_at ri_text]. congruence.
Qed.

(** ** The octets the server generated, as a table *)
Fixpoint Laid (a : nat) (l : list rinst) : Prop := match l with g :: l' => ri_at g = a /\ Laid (a + length (ri_text g)) l' | [] => True end.
Lemma laid_app a l l' : Laid a l -> Laid (a + length (text_of l)) l' -> Laid a (l ++ l').
Proof.
  unfold text_of. revert a. induction l as [|g l IH]; intros a H H'; cbn in *; [rewrite Nat.add_0_r in H'; exact H'|]. destruct H as [H1 H2]. split; [exact H1|].
  apply (IH _ H2). rewrite length_app, Nat.add_assoc in H'. exact H'.
Qed.
Lemma laid_insts i o a ws us : Laid a (insts i o a ws us).
Proof. revert o a us. induction ws as [|r ws IH]; intros o a [|u us]; cbn; auto. Qed.
Lemma laid_glay i a gs Ts : (forall j ws us, nth_error gs j = Some ws -> nth_error Ts j = Some us -> length ws = length us) -> Laid a (glay i a gs Ts).
Proof.
  revert i a Ts. induction gs as [|ws gs IH]; intros i a [|us Ts] H; cbn [glay]; try exact I. apply laid_app; [apply laid_insts|].
  unfold text_of. rewrite (insts_text _ _ _ _ _ (H 0 _ _ eq_refl eq_refl)). apply IH. intros j. exact (H (S j)).
Qed.
Lemma cut_texts m ws us : Cut m ws us -> Forall (fun u => u <> []) us.
Proof.
  induction 1 as [|r u B|r u k ws us U _ IH]; constructor; auto.
  - destruct B as (minor & st & rs & fs & h & _ & -> & Nh & _). destruct h; [contradiction|discriminate].
  - exact (proj1 (U false)).
Qed.
Lemma glay_forall (P : bytes -> Prop) i a gs Ts : (forall j ws us, nth_error gs j = Some ws -> nth_error Ts j = Some us -> Forall P us) -> Forall P (map ri_text (glay i a gs Ts)).
Proof.
  revert i a Ts. induction gs as [|ws gs IH]; intros i a [|us Ts] H; cbn [glay map]; try constructor. rewrite map_app. apply Forall_app. split; [|apply IH; intros j; exact (H (S j))].
  specialize (H 0 _ _ eq_refl eq_refl). clear IH. revert H. generalize a, 0. clear a. revert us. induction ws as [|r ws IH]; intros [|u us] a o H; cbn; try constructor; inversion H; subst; auto.
Qed.
Lemma glay_news i a gs Ts : length gs = length Ts -> (forall j ws us, nth_error gs j = Some ws -> nth_error Ts j = Some us -> length ws = length us) -> news (glay i a gs Ts) = concat gs.
Proof.
  revert i a Ts. induction gs as [|ws gs IH]; intros i a [|us Ts] L H; try discriminate L; [reflexivity|]. cbn [glay concat]. unfold news. rewrite map_app. f_equal; [exact (insts_rsp _ _ _ _ _ (H 0 _ _ eq_refl eq_refl))|].
  apply IH; [cbn in L; lia|]. intros j. exact (H (S j)).
Qed.
Theorem gens_laid c d t k s : XRun c d t (k, s) ->
  Laid 0 (gens t) /\ news (gens t) = concat (vgroups s) /\ text_of (gens t) = s_out s ++ s_left s /\ Forall (fun u => u <> []) (map ri_text (gens t)).
Proof.
  intros R. destruct (gens_layout _ _ _ _ _ R) as (Ts & L & E & Et & Cs).
  assert (H : forall j ws us, nth_error (vgroups s) j = Some ws -> nth_error Ts j = Some us -> length ws = length us) by
    (intros j ws us N1 N2; destruct (Cs _ _ _ N1 N2) as (m & C & _); exact (cut_len _ _ _ C)).
  rewrite E. split; [exact (laid_glay _ _ _ _ H)|]. split; [exact (glay_news _ _ _ _ L H)|]. split.
  - rewrite <- Et. clear - L H. unfold text_of. generalize 0 at 1. generalize 0. revert Ts L H. induction (vgroups s) as [|ws gs IH]; intros [|us Ts] L H a i; try discriminate L; [reflexivity|].
    cbn [glay concat]. rewrite map_app, !concat_app. f_equal; [rewrite (insts_text _ _ _ _ _ (H 0 _ _ eq_refl eq_refl)); reflexivity|].
    apply IH; [cbn in L; lia|]. intros j. exact (H (S j)).
  - apply glay_forall. intros j ws us N1 N2. destruct (Cs _ _ _ N1 N2) as (m & C & _). exact (cut_texts _ _ _ C).
Qed.

(** ** Without the condition: a client that reads what no one sent it

    [HSEvent.cross_trace], as an execution.  The connection's own 408
    goes out before the client begins its request; the client drops the
    first octets of it, begins the request, and takes the rest for the
    answer.  It records a response under request 0, and the octets it
    read are those of no response the server generated. *)
Theorem cross_apart : exists m t, XRun cl_lax origin_late t (km5, sm4 m) /\
  (exists x, In x (reads_in t) /\ rd_owner x = 0 /\ rd_rsp x = smug_r /\ forall g, In g (gens t) -> ri_span g <> (rd_from x, rd_to x)) /\
  takes t <> [] /\ ~ GenAfterBegun t 0.
Proof.
  destruct cross_trace as (m & u & T). destruct (jtr_xrun _ _ _ _ _ T) as (t & R & El & _). exists m, t. split; [exact R|].
  destruct (takes_log _ _ _ _ _ R) as (Et & _). cbn [sm4 s_log] in Et.
  assert (E0 : map (fun x => (rd_owner x, rd_from x, rd_to x)) (reads_in t) = [(0, length head408, length head408 + length smug_t)]) by (rewrite <- jls_recs, El; reflexivity).
  destruct (reads_got _ _ _ _ _ R) as (Eg & _). cbn [km5 c_got] in Eg.
  destruct (gens_laid _ _ _ _ _ R) as (La & En & _ & _). cbn in En.
  assert (Far : forall g, In g (gens t) -> ri_span g <> (length head408, length head408 + length smug_t)).
  { intros g I0. destruct (gens t) as [|g0 [|? ?]]; try discriminate En. destruct I0 as [<-|[]]. destruct La as [La _].
    unfold ri_span. rewrite La. intros E. injection E as E _. vm_compute in E. discriminate E. }
  split; [|split; [intros E; rewrite E in Et; discriminate Et|]].
  - destruct (reads_in t) as [|x [|? ?]]; try discriminate E0. injection E0 as Ex1 Ex2 Ex3. injection Eg as Er1 Er2.
    exists x. split; [left; reflexivity|]. split; [exact Ex1|]. split; [exact Er2|]. rewrite Ex2, Ex3. exact Far.
  - intros G. assert (Sy : SteadyT t).
    { apply (steady_begun _ _ _ _ R). intros i m' N. cbn [snd sm4 s_log] in N. destruct i as [|i]; [exact G|destruct i; discriminate N]. }
    assert (F : Framings km5 (sm4 m)).
    { apply (conn_framings _ _ _ _ (xrun_jrun _ _ _ _ R)). intros i a m' q _ _ Q E. cbn [km5 c_sent] in Q. destruct i as [|[|i]]; try discriminate Q. injection Q as <-. discriminate E. }
    destruct (read_gen _ _ _ _ _ R Sy F (or_introl eq_refl) 0 0 (length head408) (length head408 + length smug_t)) as (g & I0 & _ & _ & X); [cbn; lia|rewrite El; reflexivity|].
    exact (Far g I0 X).
Qed.
