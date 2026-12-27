(** * IV657, IV658: ordinary runs that end differently, and what each rule is for

    Two equal POSTs over both hops, each answered 200 with the content "hi".
    nginx decides for its second response [b], HAProxy for its own [b'].

    - [closes]: for every [b] and [b'], whether or not the client has written
      a third request that nobody has read, and with one or two responses
      arrived, all premises of [HccClose] hold at once and the verdict is
      [HCCv1.Safe].  Cases (IV-F164):
      [first_keeps] (kept, then closed), [hops_differ] (the two connections
      end differently), [one_arrived] (the second response is cut on its
      way), [one_unread] (a third request is written and not read);
    - [head_or_not]: one header, read after HEAD and after POST: nothing
      follows, or two octets do.  This is about the octets of each
      connection; a run of both hops with HEAD is not here;
    - [keep_and_end]: a response may announce nothing and yet no other
      follows.  So the bit is no promise to go on;
    - the rules of [NgxClose] and [HapClose], each left out in turn
      ([ngx_no_head], [ngx_no_down], [ngx_no_use], [hap_no_head],
      [hap_no_down], [hap_no_use]): a response that announces the end is
      followed by another.  None of the three gives the order by itself.

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2 RResp5.
From FvHttp Require HCCv1 SNTarget.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapReqWit HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit CloseRules NgxClose HapClose HccClose.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation qs := [q_post; q_post].

(** ** Computing runs, with the bit after each step *)
Definition someb {S : Type} (x : option S) : bool := match x with Some _ => true | None => false end.
Lemma someb_t {S : Type} (x : option S) : x <> None -> someb x = true. Proof. destruct x; [reflexivity|congruence]. Qed.
Definition same_obj (x y : option nat) : bool := match x, y with Some a, Some b => a =? b | None, None => true | _, _ => false end.
Lemma same_obj_eq x y : same_obj x y = true -> y = x.
Proof. destruct x, y; try discriminate; [|reflexivity]. cbn. intros E. apply Nat.eqb_eq in E. congruence. Qed.
Section NGX.
Variables (v : crules) (A : nat -> bool -> bytes -> Prop).
Definition cstep_ok (s s' : nst) (k k' : bool) : bool :=
  on_if (c_use v) (negb (someb (n_obj s) && negb (someb (n_obj s'))) || k) && on_if (c_down v) (negb k' || (k && same_obj (n_obj s) (n_obj s')) || (negb (n_hand s) && n_hand s')).
Definition CMade (k : bool) (c : ncmd) : Prop := match c with GHead i h b => Under v A k i (h ++ b) | _ => True end.
Fixpoint cgo (s : nst) (k : bool) (a : list bool) (cs : list (ncmd * bool)) : option (nst * bool * list bool) :=
  match cs with
  | [] => Some (s, k, a)
  | (c, k') :: cs' => match ndo ngx 2 s c with
      | Some s' => if cstep_ok s s' k k' then cgo s' k' (if length (n_gen s') =? length (n_gen s) then a else a ++ [k]) cs' else None
      | None => None end
  end.
Fixpoint CMades (k : bool) (cs : list (ncmd * bool)) : Prop := match cs with [] => True | (c, k') :: cs' => CMade k c /\ CMades k' cs' end.
Lemma cgo_run cs : forall s k a r, crun v 2 A s k a -> cgo s k a cs = Some r -> CMades k cs -> crun v 2 A (fst (fst r)) (snd (fst r)) (snd r).
Proof.
  induction cs as [|(c, k') cs IH]; intros s k a r R E M; cbn [cgo] in E; [injection E as <-; exact R|]. destruct (ndo ngx 2 s c) as [s'|] eqn:D; [|discriminate E]. destruct (cstep_ok s s' k k') eqn:G; [|discriminate E]. destruct M as (M & Ms).
  refine (IH _ _ _ _ _ E Ms). apply andb_true_iff in G as (G1 & G2). apply CRS; [exact R|refine (ndo_step _ _ _ _ _ _ D _); destruct c; try exact I; exact M| |].
  - intros U O O'. pose proof (on_if_ok _ _ G1 U) as X. rewrite O', (someb_t _ O) in X. exact X.
  - intros U ->. pose proof (on_if_ok _ _ G2 U) as X. cbn [negb orb] in X. apply orb_true_iff in X as [X|X]; apply andb_true_iff in X as (X & Y); [left; split; [exact X|exact (same_obj_eq _ _ Y)]|right; split; [apply negb_true_iff; exact X|exact Y]].
Qed.
End NGX.

Section HAP.
Variables (v : crules) (K : Type) (e : HapSafe.exec K).
Definition hstep_ok (s s' : yst) (k k' : bool) : bool :=
  on_if (c_use v) (negb (someb (y_fcur s) && negb (someb (y_fcur s')) && negb (y_fend s')) || k) && on_if (c_down v) (negb k' || k || (negb (someb (y_fcur s)) && someb (y_fcur s'))).
Lemma hstep_oks s s' k k' : hstep_ok s s' k k' = true ->
  (c_use v = true -> y_fcur s <> None -> y_fcur s' = None -> y_fend s' = false -> k = true) /\ (c_down v = true -> k' = true -> k = true \/ (y_fcur s = None /\ y_fcur s' <> None)).
Proof.
  intros G. apply andb_true_iff in G as (G1 & G2). split.
  - intros U O O' N. pose proof (on_if_ok _ _ G1 U) as X. rewrite O', N, (someb_t _ O) in X. exact X.
  - intros U ->. pose proof (on_if_ok _ _ G2 U) as X. cbn [negb orb] in X. apply orb_true_iff in X as [X|X]; [left; exact X|]. apply andb_true_iff in X as (X & Y). right. destruct (y_fcur s); [discriminate X|]. destruct (y_fcur s'); [|discriminate Y]. split; [reflexivity|discriminate].
Qed.
Fixpoint hgo (s : yst) (k : bool) (cs : list (ycmd * bool)) : option (yst * bool) :=
  match cs with
  | [] => Some (s, k)
  | (c, k') :: cs' => match ydo code s c with Some s' => if writes_none c && hstep_ok s s' k k' then hgo s' k' cs' else None | None => None end
  end.
Lemma hquiet cs : forall s k r z a, hrun v K e s z k a -> hgo s k cs = Some r -> news K e (x_got (y_x s)) (map fst cs) -> hrun v K e (fst r) z (snd r) a.
Proof.
  induction cs as [|(c, k') cs IH]; intros s k r z a R H N; cbn [hgo] in H; [injection H as <-; exact R|]. destruct (ydo code s c) as [s1|] eqn:E; [|discriminate H]. destruct (writes_none c) eqn:W1; [|discriminate H]. destruct (hstep_ok s s1 k k') eqn:G; [|discriminate H]. cbn [andb map fst] in H, N.
  assert (Cn : Can K e s c /\ news K e (x_got (y_x s1)) (map fst cs)).
  { destruct c; cbn [news Can] in *; try discriminate W1; (split; [try exact I; exact (proj1 N)|]); try (unfold ydo in E;
      repeat match type of E with match ?x with _ => _ end = _ => destruct x; try discriminate E | (if ?x then _ else _) = _ => destruct x; try discriminate E end; injection E as <-; cbn; first [exact N|exact (proj2 N)]). }
  destruct (quiet_step _ _ _ W1 E) as (Ew & Eo). destruct (hstep_oks _ _ _ _ G) as (G1 & G2). apply (IH s1 k' r z a); [|exact H|exact (proj2 Cn)].
  assert (X : hrun v K e s1 (z ++ []) k' (if length (y_wr s1) =? length (y_wr s) then a else a ++ [k])).
  { apply (HRS v K e s z k a s1 [] k' R (ydo_step _ _ _ _ _ _ E (proj1 Cn))); [cbn; lia| |exact G1|exact G2]. intros w m r0 X. rewrite Ew in X. apply (f_equal (@length _)) in X. rewrite length_app in X. cbn in X. lia. }
  rewrite app_nil_r, Ew, Nat.eqb_refl in X. exact X.
Qed.
Lemma hput s s' z k a sid m r ka why : hrun v K e s z k a -> y_fcur s = Some sid -> y_ch s sid = Some (m, r) -> Out_ok r -> Said s m why -> (c_head v = true -> ka = k) ->
  ydo code s (CPut (length (hap_text ka why r))) = Some s' -> hrun v K e s' (z ++ hap_text ka why r) k (a ++ [k]).
Proof.
  intros R Ef Ec O Sd Hk E. assert (Q : y_out s' = y_out s + length (hap_text ka why r) /\ length (y_wr s') = S (length (y_wr s)) /\ y_fcur s' = Some sid /\ forall w m' r', y_wr s' = y_wr s ++ [w] -> wr_from w = Some (m', r') -> m' = m /\ r' = r).
  { cbn [ydo] in E. rewrite Ef, Ec in E. destruct (y_fsent s); [discriminate E|]. destruct (length _) as [|o]; [discriminate E|]. injection E as <-. split; [reflexivity|]. cbn [y_wr y_fcur]. split; [rewrite length_app; cbn; lia|]. split; [reflexivity|]. intros w m' r' X F. apply app_inv_head in X. injection X as <-. injection F as <- <-. auto. }
  destruct Q as (Eo & El & Ef' & Q). assert (X : hrun v K e s' (z ++ hap_text ka why r) k (if length (y_wr s') =? length (y_wr s) then a else a ++ [k])).
  { apply (HRS v K e s z k a s' _ k R (ydo_step _ _ _ _ _ _ E I)); [lia| |intros _ _ X; congruence|intros _ ->; left; reflexivity]. intros w m' r' X F. destruct (Q w m' r' X F) as (-> & ->). split; [exact O|]. exists ka, why. auto. }
  rewrite El in X. replace (S (length (y_wr s)) =? length (y_wr s)) with false in X by (symmetry; apply Nat.eqb_neq; lia). exact X.
Qed.
End HAP.

(** ** The responses *)
Definition rep (b : bool) : nresp := let r := reply hi in NResp (nr_code r) (nr_why r) (nr_pre r) (nr_mid r) b (nr_post r) (nr_body r).
Lemma rep_ok b : nresp_ok (rep b).
Proof. destruct b; [exact (hh_ok hi (or_introl eq_refl))|]. destruct (hh_ok hi (or_introl eq_refl)) as [A1 A2 A3 A4 A5 A6 A7]. split; try assumption; vm_compute; auto. Qed.
Definition nt (b : bool) : bytes := ngx_text m_post (rep b).
Definition ht (b b' : bool) : bytes := hap_text b' (nr_why (rep b)) (value_of m_post (rep b)).
Definition vw (b : bool) : rview := resp_view 200 (Some m_post) hi (negb b).

(** nginx: the bit is given by the handler, and [b] when the second header
    is made. *)
Definition with_bit (k : bool) {S : Type} (cs : list S) : list (S * bool) := map (fun c => (c, k)) cs.
Definition ngx_cmds (b : bool) : list (ncmd * bool) :=
  [(GNew 7, false)] ++ with_bit true ([GHand; GBody] ++ make 0 (nt true)) ++ [(GKeep, false); (GNew 5, false); (GHand, true)] ++ with_bit b (GBody :: make 1 (nt b)).
Lemma cut_in t : head_of t ++ body_of t = t. Proof. apply firstn_skipn. Qed.
Lemma ngx_ends A b : A 0 true (nt true) -> A 1 b (nt b) -> exists n, crun as_read 2 A n b [true; b] /\ n_gen n = [(7, nt true); (5, nt b)] /\ n_wire n = nt true ++ nt b /\ made n = [(0, nt true); (1, nt b)].
Proof.
  intros A0 A1. destruct (cgo as_read ns0 false [] (ngx_cmds b)) as [((n, k), a)|] eqn:E; [|exfalso; clear A0 A1; destruct b; vm_compute in E; discriminate E].
  assert (Q : k = b /\ a = [true; b] /\ n_gen n = [(7, nt true); (5, nt b)] /\ n_wire n = nt true ++ nt b /\ made n = [(0, nt true); (1, nt b)]) by (clear A0 A1; destruct b; vm_compute in E; injection E as <- <- <-; repeat split; vm_compute; reflexivity).
  destruct Q as (-> & -> & Q). exists n. split; [|exact Q]. refine (cgo_run as_read A _ _ _ _ _ (CR0 _ _ _) E _). unfold ngx_cmds, with_bit, make. cbn [map app CMades CMade]. repeat (split; [try exact I|]); try exact I; rewrite cut_in; [exists true|exists b]; auto.
Qed.

(** HAProxy: [WANT_KAL] with the stream, and [b'] before the second
    response is written. *)
Definition hap1 : list (ycmd * bool) := with_bit true (ask 7 ++ [CRecv (nt true); CResp]).
Definition hap2 (b b' : bool) : list (ycmd * bool) := with_bit true ([CBack KDetach; CNext] ++ ask 5 ++ [CRecv (nt b)]) ++ [(CResp, b')].
Lemma front_ends b b' f : Decided unit f 0 h_post -> Decided unit f 1 h_post -> exists y, hrun as_read unit f y (ht true true ++ ht b b') b' [true; b'] /\
  b_sent (x_back (y_x y)) = t_post ++ t_post /\ b_log (x_back (y_x y)) = [(phi0, h_post); (phi0, h_post)] /\ y_in y = nt true ++ nt b /\
  map wr_at (y_wr y) = [(0, length (ht true true)); (length (ht true true), length (ht true true) + length (ht b b'))] /\ map (fun w => someb (wr_from w)) (y_wr y) = [true; true] /\ length (y_rd y) = 2.
Proof.
  intros D0 D1.
  destruct (hgo as_read ys0 false hap1) as [(s1, k1)|] eqn:E1; [|exfalso; vm_compute in E1; discriminate E1].
  assert (K1 : k1 = true) by (vm_compute in E1; injection E1 as _ <-; reflexivity). subst k1.
  pose proof (hquiet as_read unit f hap1 ys0 false _ [] [] (HR0 _ _ _) E1 (conj D0 I)) as Z1. cbn [fst snd] in Z1.
  destruct (ydo code s1 (CPut (length (ht true true)))) as [s2|] eqn:E2; [|exfalso; vm_compute in E1; injection E1 as <-; vm_compute in E2; discriminate E2].
  assert (Z2 : hrun as_read unit f s2 (ht true true) true [true]).
  { refine (hput as_read unit f s1 s2 [] true [] 7 0 (value_of m_post (rep true)) true (nr_why (rep true)) Z1 _ _ (value_out _ _ (rep_ok true)) _ (fun _ => eq_refl) E2); clear Z1 E2; vm_compute in E1; injection E1 as <-; try (vm_compute; reflexivity); do 4 eexists; (split; [reflexivity|vm_compute; reflexivity]). }
  destruct (hgo as_read s2 true (hap2 b b')) as [(s3, k3)|] eqn:E3; [|exfalso; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; destruct b, b'; vm_compute in E3; discriminate E3].
  assert (Kb : k3 = b') by (clear Z1 Z2; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; destruct b, b'; vm_compute in E3; injection E3 as _ <-; reflexivity). subst k3.
  assert (Z3 : hrun as_read unit f s3 (ht true true) b' [true]).
  { apply (hquiet as_read unit f (hap2 b b') s2 true (s3, b') _ _ Z2 E3). assert (G : x_got (y_x s2) = 1) by (clear Z1 Z2 E3; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; reflexivity). rewrite G. split; [exact D1|exact I]. }
  destruct (ydo code s3 (CPut (length (ht b b')))) as [y|] eqn:E4;
    [|exfalso; clear Z1 Z2 Z3; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; destruct b, b'; vm_compute in E3; injection E3 as <-; vm_compute in E4; discriminate E4].
  exists y. split.
  - refine (hput as_read unit f s3 y _ b' [true] 5 1 (value_of m_post (rep b)) b' (nr_why (rep b)) Z3 _ _ (value_out _ _ (rep_ok b)) _ (fun _ => eq_refl) E4); clear Z1 Z2 Z3 E4; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; destruct b, b'; vm_compute in E3; injection E3 as <-;
      try (vm_compute; reflexivity); do 4 eexists; (split; [reflexivity|vm_compute; reflexivity]).
  - clear Z1 Z2 Z3. vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-. destruct b, b'; vm_compute in E3; injection E3 as <-; vm_compute in E4; injection E4 as <-; repeat split; vm_compute; reflexivity.
Qed.

(** ** Both hops *)
Lemma get_ident : SNTarget.IdentT cxh (fview_of q_get). Proof. vm_compute. reflexivity. Qed.
Local Abbreviation HOPS us := (Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls2 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs us).
Lemma setup_more us vs f y g c : ConnSafe.TextsOf us vs -> Front q_post h_post f -> yrun code unit f y -> b_sent (x_back (y_x y)) = t_post ++ t_post -> b_log (x_back (y_x y)) = [(phi0, h_post); (phi0, h_post)] ->
  exists B t ds o e2, HOPS us B t /\ t_front unit t = f /\ y_x y = t_mid unit t /\ NgxReads.Holds unit t ds /\ length ds = 2 /\ (forall i, i < 2 -> exists d, nth_error ds i = Some d /\ req_method d = m_post) /\
    Sees unit qs us t 2 vs ds o e2 /\ ip o = None /\ ip (up e2) = None /\ ig o = cl_ig y /\ ic o = cl_ic c y /\ ig (up e2) = up_ig g /\ ic (up e2) = up_ic y /\ fr e2 = rel y /\ 2 <= length (b_log (x_back (t_mid unit t))).
Proof.
  intros Tx F R Es El. destruct (setup f y g c F R Es El) as (B & t & _ & _ & _ & W0 & Ef & Ey & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lj). pose proof (hops_more _ _ _ _ _ _ _ _ _ _ _ _ _ _ us _ _ W0) as W. cbn [app] in W.
  pose proof (fun x X => proj1 (ok2 x X)) as K1. pose proof (fun x X => proj2 (ok2 x X)) as K2. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia.
  destruct (sees_any unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs us B t W 2 vs (IObs None [] None (cl_ig y) (cl_ic c y)) (IObs None [] None (up_ig g) (up_ic y)) (rel y) Tx)
    as (ds & o & e2 & Se & Fr & I1 & G1 & C1 & I2 & G2 & C2). cbn [ip ig ic] in *. pose proof (se_holds _ _ _ _ _ _ _ _ _ Se) as Hd.
  assert (Ld : length ds = 2) by (destruct Hd as (Ld & _); rewrite (proj1 (ngx_texts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs us B t W)) in Ld; exact Ld).
  exists B, t, ds, o, e2. repeat (split; [first [assumption|reflexivity]|]). split.
  { intros i Li. destruct (nth_error ds i) as [d|] eqn:Ed; [|apply nth_error_None in Ed; lia]. exists d. split; [reflexivity|].
    destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs us B t W ds i d (phi0, h_post) Hd Ed) as (M & _); [rewrite <- Ey, El; destruct i as [|[|i]]; [reflexivity|reflexivity|lia]|]. rewrite <- M. reflexivity. }
  repeat (split; [assumption|]). exact Lj.
Qed.

(** What nobody has read of the client's octets: nothing, or a request. *)
Definition Later (us : list bytes) (vs : list request) : Prop := (us = [] /\ vs = []) \/ (us = [ser q_get] /\ vs = [q_get]).
Lemma later_texts us vs : Later us vs -> ConnSafe.TextsOf us vs /\ All_ident vs cxh.
Proof. intros [(-> & ->)|(-> & ->)]; [split; constructor|]. split; [exact third|]. constructor; [exact get_ident|constructor]. Qed.

Section SEEN.
Variables (us : list bytes) (vs : list request) (B : HapOct.octs) (t : hops unit) (y : yst) (z : bytes) (n : nst) (ds : list request) (o : @iobs request) (e2 : @hop2 request).
Hypotheses (W : HOPS us B t) (Rz : zrun code unit (t_front unit t) y z) (Ey : y_x y = t_mid unit t) (Hd : NgxReads.Holds unit t ds) (Rn : nrun ngx (length ds) (answers_of ds) n) (Wi : Wire n y).
Hypotheses (Se : Sees unit qs us t 2 vs ds o e2) (Po : forall i, i < 2 -> exists d, nth_error ds i = Some d /\ req_method d = m_post).
Lemma ngx_view i b v : i < 2 -> NgxView ds i (nt b) v -> v = vw b.
Proof.
  intros Li (d & r & Ed & Ok & Et & ->). destruct (Po i Li) as (d' & Ed' & Md). rewrite Ed in Ed'. injection Ed' as <-. rewrite Md in *. unfold nt in Et.
  destruct (reads1_same _ _ _ _ _ _ _ _ _ (ngx_reads true m_post r [] Ok eq_refl) (ngx_reads true m_post (rep b) [] (rep_ok b) eq_refl) ltac:(rewrite !app_nil_r; symmetry; exact Et)) as (_ & _ & E). unfold value_of in E. injection E as Ec _ Eb Ek.
  rewrite Ec, Eb, Ek. reflexivity.
Qed.
Lemma put_seen_at i w m r b b' v : nth_error (y_wr y) i = Some w -> wr_from w = Some (m, r) -> HapRespOut.at_place z (wr_at w) = ht b b' -> PutView y z (ir o) w v -> v = vw b'.
Proof.
  intros Ex Ef At Pv. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia.
  destruct (put_view unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) (fun x X => proj1 (ok2 x X)) (fun x X => proj2 (ok2 x X)) NgxHFWitness.calls qs us B t W y z n ds Rz Ey Hd Rn Wi 2 vs o e2 Se i w m r v Ex Ef Pv) as (q & d & k & ka & Eq & _ & _ & Nc & Ok & -> & At' & ->).
  assert (Mq : req_method q = m_post) by (destruct i as [|[|[|i]]]; try discriminate Eq; injection Eq as <-; reflexivity). rewrite Mq in *. rewrite At in At'. unfold ht in At'.
  destruct (same_text b' ka m_post (rep b) k (rep_ok b) Ok eq_refl At') as (E1 & E2 & E3). rewrite <- E1, <- E2, <- E3. reflexivity.
Qed.
End SEEN.
Lemma pair_views {S : Type} (P : nat -> S -> rview -> Prop) a b vl va vb : Seen P [a; b] vl -> (forall w, P 0 a w -> w = va) -> (forall w, P 1 b w -> w = vb) -> vl = [va; vb].
Proof. intros (L & A) H0 H1. destruct vl as [|v0 [|v1 [|? ?]]]; try discriminate L. rewrite (H0 v0 (A 0 a v0 eq_refl eq_refl)), (H1 v1 (A 1 b v1 eq_refl eq_refl)). reflexivity. Qed.

(** What has arrived: both responses, or the first and a part of the
    second. *)
Definition Arrived (b b' : bool) (c : nat) (w more : bytes) : Prop :=
  (c = 2 /\ w = ht true true ++ ht b b' /\ more = []) \/ (c = 1 /\ exists k, k < length (ht b b') /\ w = ht true true ++ firstn k (ht b b') /\ more = skipn k (ht b b')).

Theorem closes b b' us vs c w more : Later us vs -> Arrived b b' c w more -> exists B t y n ds o e2 Rc, HOPS us B t /\
  hrun as_read unit (t_front unit t) y (ht true true ++ ht b b') b' [true; b'] /\ y_x y = t_mid unit t /\ NgxReads.Holds unit t ds /\ crun as_read (length ds) (Ans ds) n b [true; b] /\ Wire n y /\ made n = [(0, nt true); (1, nt b)] /\
  Sees unit qs us t 2 vs ds o e2 /\ SeesNgx y n o e2 c /\ length (y_wr y) = 2 /\ length (ic o) = c /\ length (wof o) = length qs + length vs /\
  Seen (NgxView ds) (map snd (made n)) [vw true; vw b] /\ Seen (fun _ => PutView y (ht true true ++ ht b b') (ir o)) (y_wr y) [vw true; vw b'] /\ Seen (CliView qs w) (firstn c (map wr_at (y_wr y))) Rc /\
  HCCv1.Safe (hcc_ctl y [true; b'] n [true; b] o e2 c cxh [vw true; vw b] [vw true; vw b'] Rc) /\
  forall eof, ic o = taken_as (cl_run eof w (map req_method (firstn c qs)) 0).
Proof.
  intros La Aw. destruct (later_texts us vs La) as (Tx & Id). destruct front_post as (f & F). destruct (front_ends b b' f (fr_one _ _ _ F) (fr_two _ _ _ F)) as (y & Hr & Es & El & Ei & Ew & Ea & Lr).
  pose proof (hrun_z _ _ _ _ _ _ _ Hr) as Z. pose proof (z_run _ _ _ _ _ Z) as R.
  destruct (setup_more us vs f y [(0, nt true); (1, nt b)] c Tx F R Es El) as (B & t & ds & o & e2 & W & <- & Ey & Hd & Ld & Po & Se & I1 & I2 & G1 & C1 & G2 & C2 & Fr & Lj).
  assert (An : forall i b0, i < 2 -> Ans ds i b0 (nt b0)) by (intros i b0 Li; destruct (Po i Li) as (d & Ed & Md); exists d, (rep b0); rewrite Md; split; [exact Ed|split; [exact (rep_ok b0)|split; reflexivity]]).
  destruct (ngx_ends (Ans ds) b (An 0 true ltac:(lia)) (An 1 b ltac:(lia))) as (n & Hn & _ & En & Mn). rewrite <- Ld in Hn at 1. pose proof (crun_answers _ _ _ _ _ Hn) as Rn.
  assert (Wi : Wire n y) by (exists []; rewrite En, Ei, app_nil_r; reflexivity). assert (Sn : SeesNgx y n o e2 c) by (split; rewrite ?Mn; assumption).
  pose proof (fun x X => proj1 (ok2 x X)) as K1'. pose proof (fun x X => proj2 (ok2 x X)) as K2'. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia. set (z := ht true true ++ ht b b') in *.
  assert (Dq : Forall (Dom cxh) qs) by (repeat constructor; exact post_dom).
  assert (Zw : z = w ++ more) by (destruct Aw as [(_ & -> & ->)|(_ & k & _ & -> & ->)]; [rewrite app_nil_r; reflexivity|rewrite <- app_assoc, firstn_skipn; reflexivity]).
  assert (Lc : c = 1 \/ c = 2) by (destruct Aw as [(-> & _)|(-> & _)]; auto).
  assert (Lw : c <= length (y_wr y)) by (rewrite <- (length_map wr_at), Ew; cbn; lia).
  assert (Ar : forall i p, nth_error (firstn c (map wr_at (y_wr y))) i = Some p -> snd p <= length w).
  { rewrite Ew. clear - Aw. destruct Aw as [(-> & -> & _)|(-> & k & _ & -> & _)]; intros i p; rewrite length_app; generalize (length (ht true true)) as a; intros a.
    - generalize (length (ht b b')) as a'. intros a'. destruct i as [|[|[|i]]]; intros E; try discriminate E; injection E as <-; cbn [snd]; lia.
    - destruct i as [|[|i]]; intros E; try discriminate E; injection E as <-; cbn [snd]; lia. }
  assert (Al : forall i x, nth_error (y_wr y) i = Some x -> wr_from x <> None) by (intros i x Ex; apply (map_nth_error (fun w => someb (wr_from w))) in Ex; rewrite Ea in Ex; destruct (wr_from x); [discriminate|destruct i as [|[|[|i]]]; discriminate Ex]).
  destruct (views_exist unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs us B t W y z n ds Z Ey Hd Rn Wi o c w more Zw Ar (fun i x _ => Al i x)) as (Wu & Wc & Rc & Vu & Vc & Vr).
  assert (Eu : Wu = [vw true; vw b]) by (rewrite Mn in Vu; cbn [map snd] in Vu; apply (pair_views _ _ _ _ _ _ Vu); intros v; [exact (ngx_view ds Po 0 true v ltac:(lia))|exact (ngx_view ds Po 1 b v ltac:(lia))]).
  assert (Ec : Wc = [vw true; vw b']).
  { destruct (y_wr y) as [|w1 [|w2 [|w3 l]]] eqn:Eq; try discriminate Ew. injection Ew as E1 E2. apply (pair_views _ _ _ _ _ _ Vc); intros v Pv.
    - destruct (wr_from w1) as [(m, r)|] eqn:Ef; [|destruct (Al 0 w1 eq_refl Ef)]. eapply (put_seen_at us vs B t y z n ds o e2 W Z Ey Hd Rn Wi Se 0 w1 m r true true v); [rewrite Eq; reflexivity|exact Ef|rewrite E1; exact (proj1 (cut_text _ _))|exact Pv].
    - destruct (wr_from w2) as [(m, r)|] eqn:Ef; [|destruct (Al 1 w2 eq_refl Ef)]. eapply (put_seen_at us vs B t y z n ds o e2 W Z Ey Hd Rn Wi Se 1 w2 m r b b' v); [rewrite Eq; reflexivity|exact Ef|rewrite E2; exact (proj2 (cut_text _ _))|exact Pv]. }
  subst Wu Wc. exists B, t, y, n, ds, o, e2, Rc.
  split; [exact W|]. split; [exact Hr|]. split; [exact Ey|]. split; [exact Hd|]. split; [exact Hn|]. split; [exact Wi|]. split; [exact Mn|]. split; [exact Se|]. split; [exact Sn|]. split; [rewrite <- (length_map wr_at), Ew; reflexivity|].
  split; [rewrite (sn_took _ _ _ _ _ Sn); unfold cl_ic, taken_as; rewrite length_combine, length_seq, Ew; destruct Lc as [->| ->]; reflexivity|].
  split; [unfold wof; rewrite (se_wrote _ _ _ _ _ _ _ _ _ Se); destruct La as [(-> & ->)|(-> & ->)]; reflexivity|]. split; [exact Vu|]. split; [exact Vc|]. split; [exact Vr|]. split.
  - destruct (closed_observed unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs us B t y z b' [true; b'] n b [true; b] ds 2 vs o e2 c cxh w more _ _ Rc W Hr Ey Hd Hn Wi Se (le_n 2) Lj Sn Dq Zw Ar Vu Vc Vr (or_introl I1) (or_introl I2)) as (_ & _ & S & _).
    apply S. split; [|exact Id]. unfold All_relayed. apply Forall_forall. intros x I. apply In_nth_error in I as (i & Ex). exact (Al i x Ex).
  - intros eof. transitivity (taken_as (firstn c (map wr_at (y_wr y)))); [exact (sn_took _ _ _ _ _ Sn)|]. f_equal. symmetry.
    exact (client_reads unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1' K2' NgxHFWitness.calls qs us B t W y z b' [true; b'] n b [true; b] ds Hr Ey Hd Hn Wi 2 vs o e2 c Se (le_n 2) Lj w more _ Zw Ar Vc eof Lw (fun i x _ => Al i x)).
Qed.

(** The cases of IV-F164.  [verdict] is the verdict of [closes]. *)
Definition ends (b b' : bool) (us : list bytes) (c : nat) (w : bytes) (cut : Prop) : Prop := exists B t y n ds o e2 Rc, HOPS us B t /\
  hrun as_read unit (t_front unit t) y (ht true true ++ ht b b') b' [true; b'] /\ crun as_read (length ds) (Ans ds) n b [true; b] /\ SeesNgx y n o e2 c /\
  map (fun g => negb (someb (nth_error (ic o) (fst g)))) (combine (seq 0 (length (y_wr y))) (y_wr y)) = (if c =? 2 then [false; false] else [false; true]) /\ cut /\ length (wof o) = 2 + length us /\ length (ir o) = 2 /\
  (forall eof, ic o = taken_as (cl_run eof w (map req_method (firstn c qs)) 0)) /\ HCCv1.Safe (hcc_ctl y [true; b'] n [true; b] o e2 c cxh [vw true; vw b] [vw true; vw b'] Rc).
Lemma ends_of b b' us vs c w more : Later us vs -> Arrived b b' c w more -> ends b b' us c w True.
Proof.
  intros La Aw. destruct (closes b b' us vs c w more La Aw) as (B & t & y & n & ds & o & e2 & Rc & W & Hr & Ey & Hd & Hn & Wi & Mn & Se & Sn & Ly & Lo & Lf & _ & _ & _ & S & Rd). exists B, t, y, n, ds, o, e2, Rc.
  split; [exact W|]. split; [exact Hr|]. split; [exact Hn|]. split; [exact Sn|]. split; [|split; [exact I|split; [rewrite Lf; destruct La as [(-> & ->)|(-> & ->)]; reflexivity|split; [|split; [exact Rd|exact S]]]]].
  - rewrite Ly. destruct (y_wr y) as [|w1 [|w2 [|? ?]]]; try discriminate Ly. cbn [seq combine map fst]. destruct Aw as [(-> & _)|(-> & _)]; destruct (ic o) as [|x1 [|x2 [|? ?]]]; try discriminate Lo; reflexivity.
  - rewrite (se_read _ _ _ _ _ _ _ _ _ Se). assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia. destruct W. eapply (hap_ir_len unit top top CF kf cf_ok cf_quiet cf_init cf_reads 1024 Hcap qs); eassumption.
Qed.
Theorem first_keeps : ends false false [] 2 (ht true true ++ ht false false) True.
Proof. eapply (ends_of false false [] []); [left; auto|left; split; [reflexivity|split; reflexivity]]. Qed.
Theorem hops_differ b : ends b (negb b) [] 2 (ht true true ++ ht b (negb b)) True.
Proof. eapply (ends_of b (negb b) [] []); [left; auto|left; split; [reflexivity|split; reflexivity]]. Qed.
Theorem one_arrived b b' k : k < length (ht b b') -> ends b b' [] 1 (ht true true ++ firstn k (ht b b')) True.
Proof. intros L. eapply (ends_of b b' [] []); [left; auto|right; split; [reflexivity|exists k; split; [exact L|split; reflexivity]]]. Qed.
Theorem one_unread b b' : ends b b' [ser q_get] 2 (ht true true ++ ht b b') True.
Proof. eapply (ends_of b b' [ser q_get] [q_get]); [right; auto|left; split; [reflexivity|split; reflexivity]]. Qed.
(** The announcements are in the octets. *)
Theorem announced b b' : nt true <> nt false /\ ht b true <> ht b false /\ rclose (vw b') = Some (negb b').
Proof. split; [vm_compute; discriminate|]. split; [destruct b; vm_compute; discriminate|reflexivity]. Qed.

(** ** HEAD (IV-F164): one header, two ends *)
Definition m_head : bytes := s_HEAD.
Theorem head_or_not b ka x rp eof : exists h, h ++ hi = nt b /\ h = ngx_text m_head (rep b) /\
  (exists v c, spec_resp rp eof m_head (h ++ hi ++ x) = RAccept v (hi ++ x) c /\ rsp_body v = []) /\ (exists v c, spec_resp rp eof m_post (h ++ hi ++ x) = RAccept v x c /\ rsp_body v = hi) /\
  (exists v c, spec_resp rp eof m_head (hap_text ka (nr_why (rep b)) (value_of m_head (rep b)) ++ x) = RAccept v x c /\ rsp_body v = []) /\
  rbnd (resp_view 200 (Some m_head) (ngx_body m_head (rep b)) false) <> rbnd (vw b).
Proof.
  exists (ngx_text m_head (rep b)). assert (E : ngx_text m_head (rep b) ++ hi = nt b) by (destruct b; vm_compute; reflexivity). split; [exact E|]. split; [reflexivity|]. split; [|split; [|split]].
  - destruct (ngx_client rp eof m_head (rep b) (hi ++ x) (rep_ok b) eq_refl) as (v & c & R & _ & _ & Bd). exists v, c. split; [exact R|rewrite Bd; reflexivity].
  - destruct (ngx_client rp eof m_post (rep b) x (rep_ok b) eq_refl) as (v & c & R & _ & _ & Bd). exists v, c. rewrite app_assoc, E. split; [exact R|rewrite Bd; reflexivity].
  - destruct (put_status ka m_head (nr_why (rep b)) _ (value_out m_head _ (rep_ok b)) (no_why _ (rep_ok b)) (value_fits m_head _ (rep_ok b)) eq_refl rp eof x) as (v & c & R & _ & _ & Bd). exists v, c. split; [exact R|rewrite Bd; reflexivity].
  - vm_compute. discriminate.
Qed.

(** ** IV658: what each rule is for *)
Definition AnyBit (i : nat) (b : bool) (t : bytes) : Prop := t = nt b.
Lemma nt_inj b b' : nt b = nt b' -> b = b'.
Proof. destruct b, b'; try reflexivity; intros E; exfalso; vm_compute in E; discriminate E. Qed.
(** Kept as announced, and then no more: the bit is cleared afterwards. *)
Theorem keep_and_end : exists n, crun as_read 2 AnyBit n false [true] /\ n_gen n = [(7, nt true)] /\ n_obj n = Some 7 /\ forall k, cgo as_read n false [true] [(GKeep, k)] = None.
Proof.
  destruct (cgo as_read ns0 false [] ([(GNew 7, false)] ++ with_bit true [GHand; GBody; GHead 0 (head_of (nt true)) (body_of (nt true)); GSend 20; GPass 2] ++ [(GSend 1000, false)])) as [((n, k), a)|] eqn:E; [|exfalso; vm_compute in E; discriminate E].
  assert (Q : k = false /\ a = [true] /\ n_gen n = [(7, nt true)] /\ n_obj n = Some 7 /\ forall k, cgo as_read n false [true] [(GKeep, k)] = None) by (vm_compute in E; injection E as <- <- <-; repeat split; try (vm_compute; reflexivity); intros []; vm_compute; reflexivity).
  destruct Q as (-> & -> & Q). exists n. split; [|exact Q]. refine (cgo_run as_read AnyBit _ _ _ _ _ (CR0 _ _ _) E _). unfold with_bit. cbn [map app CMades CMade]. repeat (split; [try exact I|]); try exact I. rewrite cut_in. exists true. split; reflexivity.
Qed.

(** *** nginx *)
Definition shut_then_more (n : nst) : Prop := n_gen n = [(7, nt false); (5, nt true)].
(** With all three rules this cannot be. *)
Lemma refused n k a : shut_then_more n -> ~ crun as_read 2 AnyBit n k a.
Proof.
  intros G R. destruct (ann_says _ _ _ _ _ _ 0 7 (nt false) R ltac:(rewrite G; reflexivity)) as (k0 & b & Ek & Ab & Hb). apply nt_inj in Ab. subst b. rewrite <- (Hb eq_refl) in Ek.
  pose proof (ngx_last as_read _ _ _ _ _ _ eq_refl eq_refl R Ek) as L. rewrite G in L. discriminate L.
Qed.
Definition second (k : bool) : list (ncmd * bool) := [(GKeep, false); (GNew 5, false); (GHand, true)] ++ with_bit true (GBody :: make 1 (nt true)).
Lemma ngx_off v cs : (exists n k a, cgo v ns0 false [] cs = Some (n, k, a) /\ shut_then_more n) -> CMades v AnyBit false cs -> exists n k a, crun v 2 AnyBit n k a /\ shut_then_more n /\ forall k' a', ~ crun as_read 2 AnyBit n k' a'.
Proof. intros (n & k & a & E & G) M. exists n, k, a. split; [exact (cgo_run v AnyBit _ _ _ _ _ (CR0 _ _ _) E M)|]. split; [exact G|]. intros k' a'. exact (refused n k' a' G). Qed.
Local Ltac run_off := match goal with |- exists n k a, ?c = _ /\ _ => let r := eval vm_compute in c in match r with Some (?n, ?k, ?a) => exists n, k, a; split; vm_compute; reflexivity end end.
Local Ltac made_off := unfold second, with_bit, make; cbn [map app CMades CMade]; repeat (split; [try exact I|]); try exact I; rewrite cut_in; eexists; (split; [reflexivity|]); try reflexivity; intros X; discriminate X.
(** The header does not follow the bit. *)
Theorem ngx_no_head : exists n k a, crun (CRules false true true) 2 AnyBit n k a /\ shut_then_more n /\ forall k' a', ~ crun as_read 2 AnyBit n k' a'.
Proof. apply (ngx_off _ ([(GNew 7, false)] ++ with_bit true ([GHand; GBody] ++ make 0 (nt false)) ++ second true)); [run_off|made_off]. Qed.
(** The bit is set again behind the header. *)
Theorem ngx_no_down : exists n k a, crun (CRules true false true) 2 AnyBit n k a /\ shut_then_more n /\ forall k' a', ~ crun as_read 2 AnyBit n k' a'.
Proof. apply (ngx_off _ ([(GNew 7, false); (GHand, false); (GBody, false); (GHead 0 (head_of (nt false)) (body_of (nt false)), true); (GSend 20, true); (GPass 2, true); (GSend 1000, true)] ++ second true)); [run_off|made_off]. Qed.
(** The connection goes on without a look at the bit. *)
Theorem ngx_no_use : exists n k a, crun (CRules true true false) 2 AnyBit n k a /\ shut_then_more n /\ forall k' a', ~ crun as_read 2 AnyBit n k' a'.
Proof. apply (ngx_off _ ([(GNew 7, false)] ++ with_bit false ([GHand; GBody] ++ make 0 (nt false)) ++ second true)); [run_off|made_off]. Qed.

(** *** HAProxy: the first response is written with the mode [k1], the mode
    is then [k2]. *)
Lemma hap_off v k1 k2 f : Decided unit f 0 h_post -> Decided unit f 1 h_post -> (c_head v = true -> k1 = false) -> (c_down v = true -> k2 = true -> k1 = true) -> (c_use v = true -> k2 = true) ->
  exists y k, hrun v unit f y (ht true false ++ ht true true) k [k1; true] /\ map (fun w => someb (wr_from w)) (y_wr y) = [true; true].
Proof.
  intros D0 D1 V1 V2 V3. destruct v as [vh vd vu]. cbn [c_head c_down c_use] in V1, V2, V3.
  destruct (hgo (CRules vh vd vu) ys0 false (with_bit true (ask 7 ++ [CRecv (nt true)]) ++ [(CResp, k1)])) as [(s1, k0)|] eqn:E1; [|exfalso; clear - E1; destruct vh, vd, vu, k1; vm_compute in E1; discriminate E1].
  assert (K1 : k0 = k1) by (clear - E1; destruct vh, vd, vu, k1; vm_compute in E1; injection E1 as _ <-; reflexivity). subst k0.
  pose proof (hquiet (CRules vh vd vu) unit f _ ys0 false _ [] [] (HR0 _ _ _) E1 (conj D0 I)) as Z1. cbn [fst snd] in Z1.
  destruct (ydo code s1 (CPut (length (ht true false)))) as [s2|] eqn:E2; [|exfalso; clear - E1 E2; destruct vh, vd, vu, k1; vm_compute in E1; injection E1 as <-; vm_compute in E2; discriminate E2].
  assert (Z2 : hrun (CRules vh vd vu) unit f s2 (ht true false) k1 [k1]).
  { refine (hput (CRules vh vd vu) unit f s1 s2 [] k1 [] 7 0 (value_of m_post (rep true)) false (nr_why (rep true)) Z1 _ _ (value_out _ _ (rep_ok true)) _ (fun X => eq_sym (V1 X)) E2); clear - E1; destruct vh, vd, vu, k1; vm_compute in E1; injection E1 as <-; try (vm_compute; reflexivity); do 4 eexists; (split; [reflexivity|vm_compute; reflexivity]). }
  destruct (hgo (CRules vh vd vu) s2 k1 ([(CBack KDetach, k2); (CNext, k2)] ++ with_bit true (ask 5 ++ [CRecv (nt true); CResp]))) as [(s3, k3)|] eqn:E3;
    [|exfalso; clear - V2 V3 E1 E2 E3; assert (V2' : vd = true -> k2 = true -> k1 = true) by exact V2; destruct vh, vd, vu, k1, k2; try discriminate (V2 eq_refl eq_refl); try discriminate (V3 eq_refl); vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; discriminate E3].
  assert (P : k3 = true /\ x_got (y_x s2) = 1 /\ y_fcur s3 = Some 5 /\ y_ch s3 5 = Some (1, value_of m_post (rep true)) /\ Said s3 1 (nr_why (rep true)) /\ exists y, ydo code s3 (CPut (length (ht true true))) = Some y /\ map (fun w => someb (wr_from w)) (y_wr y) = [true; true]).
  { clear - V2 V3 E1 E2 E3. destruct vh, vd, vu, k1, k2; try discriminate (V2 eq_refl eq_refl); try discriminate (V3 eq_refl); vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <- <-;
      (split; [reflexivity|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [vm_compute; reflexivity|]); (split; [do 4 eexists; (split; [reflexivity|vm_compute; reflexivity])|]); eexists; (split; vm_compute; reflexivity). }
  destruct P as (-> & G & Fc & Ch & Sd & y & E4 & Ey).
  pose proof (hquiet (CRules vh vd vu) unit f _ s2 k1 _ _ _ Z2 E3 ltac:(rewrite G; exact (conj D1 I))) as Z3. cbn [fst snd] in Z3.
  exists y, true. split; [|exact Ey]. exact (hput (CRules vh vd vu) unit f s3 y _ true [k1] 5 1 _ true _ Z3 Fc Ch (value_out _ _ (rep_ok true)) Sd (fun _ => eq_refl) E4).
Qed.
Definition shut_then_put (v : crules) : Prop := exists f y k a, hrun v unit f y (ht true false ++ ht true true) k a /\ map (fun w => someb (wr_from w)) (y_wr y) = [true; true].
Theorem hap_no_head : shut_then_put (CRules false true true).
Proof. destruct front_post as (f & F). destruct (hap_off (CRules false true true) true true f (fr_one _ _ _ F) (fr_two _ _ _ F)) as (y & k & R & W); try discriminate; try reflexivity. exists f, y, k, [true; true]. auto. Qed.
Theorem hap_no_down : shut_then_put (CRules true false true).
Proof. destruct front_post as (f & F). destruct (hap_off (CRules true false true) false true f (fr_one _ _ _ F) (fr_two _ _ _ F)) as (y & k & R & W); try discriminate; try reflexivity. exists f, y, k, [false; true]. auto. Qed.
Theorem hap_no_use : shut_then_put (CRules true true false).
Proof. destruct front_post as (f & F). destruct (hap_off (CRules true true false) false false f (fr_one _ _ _ F) (fr_two _ _ _ F)) as (y & k & R & W); try discriminate; try reflexivity. exists f, y, k, [false; true]. auto. Qed.
(** With all three this cannot be: the first response would be the last. *)
Theorem hap_refused f y z k a : hrun as_read unit f y z k (false :: a) -> length (y_wr y) = 1.
Proof. intros R. symmetry. exact (hap_last as_read unit f y z k (false :: a) 0 eq_refl eq_refl R eq_refl). Qed.
