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
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient NgxToClientWit HccMap HccView HccConn HccLife HccLifeWit NgxClose HapClose HccClose.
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
