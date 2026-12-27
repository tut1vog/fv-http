(** * IV627: both hops with octets, and what the verdict does not see

    - [zquiet], [zput]: computed runs of [HapRelayRules], with the octets on
      the client connection;
    - [both_ways]: the client writes the same POST twice; nginx answers
      each, with a content [x1] and [x2], each "hi" or "ho".  Every premise
      of [NgxServed] and of [NgxToClient] holds at once.  The messages agree
      ([HCC2], and R-IV's [WF4] and [Cons4]) in all four cases, and the
      client, reading in order, finds two responses, with contents [x1] and
      [x2];
    - [sizes], [other_content]: so with equal contents, and with different
      ones; and in both the records are the same, number by number.
      So the observation does not determine the content.  In both runs the
      content is kept; that agreement holds where it is not kept is not
      shown (IV-F156);
    - [put_differs]: the octets HAProxy writes are not those it read.

    Runs of function models; no octet of them was sent to a real program.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HSExec H1Ser RSer RHccI RHop2.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapMode HapStream HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF NgxHFWitness.
From IVLife Require ConnSafe.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn HapBackWit HapLife HapReuse LifeHS HapMany HapServer HapServerWit HapSafe HapOrigin.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS HapToNgx HapToNgxWit.
From IVLife Require Import HapFwdRec HapFwdObs HapReads NgxReads HapFwdHops ReqProj HapReqC HapRelay HapRespSrc HapRelayRules HapRespObs HapRespHop4.
From IVLife Require Import RespText NgxRespGen NgxRespText NgxServed NgxRespGenWit HapRespOut NgxToClient.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation qs := [q_post; q_post].

(** ** Runs with octets *)
Section Z.
Variables (K : Type) (e : HapSafe.exec K).
Definition writes_none (c : ycmd) : bool := match c with CPut _ | COwn _ => false | _ => true end.
Lemma quiet_step s c s' : writes_none c = true -> ydo code s c = Some s' -> y_wr s' = y_wr s /\ y_out s' = y_out s.
Proof.
  unfold ydo. destruct c; try discriminate; intros _ E;
    repeat match type of E with match ?x with _ => _ end = _ => destruct x; try discriminate E | (if ?x then _ else _) = _ => destruct x; try discriminate E end; injection E as <-; auto.
Qed.
Lemma zquiet cs : forall s s' z, zrun code K e s z -> ygo code s cs = Some s' -> news K e (x_got (y_x s)) cs -> forallb writes_none cs = true -> zrun code K e s' z.
Proof.
  induction cs as [|c cs IH]; intros s s' z R H N W; cbn [ygo] in H; [injection H as <-; exact R|]. destruct (ydo code s c) as [s1|] eqn:E; [|discriminate]. cbn [forallb] in W. apply andb_true_iff in W as [W1 W].
  assert (Cn : Can K e s c /\ news K e (x_got (y_x s1)) cs).
  { destruct c; cbn [news Can] in *; try discriminate W1; (split; [try exact I; exact (proj1 N)|]); try (unfold ydo in E;
      repeat match type of E with match ?x with _ => _ end = _ => destruct x; try discriminate E | (if ?x then _ else _) = _ => destruct x; try discriminate E end; injection E as <-; cbn; first [exact N|exact (proj2 N)]). }
  destruct (quiet_step _ _ _ W1 E) as (Ew & Eo). apply (IH s1 s' z); [|exact H|exact (proj2 Cn)|exact W]. rewrite <- (app_nil_r z). apply (ZS _ _ _ s z s1 [] R (ydo_step _ _ _ _ _ _ E (proj1 Cn))); [cbn; lia|].
  intros w m r X. rewrite Ew in X. apply (f_equal (@length _)) in X. rewrite length_app in X. cbn in X. lia.
Qed.
Lemma zput s s' z sid m r ka why : zrun code K e s z -> y_fcur s = Some sid -> y_ch s sid = Some (m, r) -> Out_ok r -> Said s m why -> ydo code s (CPut (length (hap_text ka why r))) = Some s' -> zrun code K e s' (z ++ hap_text ka why r).
Proof.
  intros R Ef Ec O Sd E. assert (Q : y_out s' = y_out s + length (hap_text ka why r) /\ forall w m' r', y_wr s' = y_wr s ++ [w] -> wr_from w = Some (m', r') -> m' = m /\ r' = r).
  { cbn [ydo] in E. rewrite Ef, Ec in E. destruct (y_fsent s); [discriminate E|]. destruct (length _) as [|o]; [discriminate E|]. injection E as <-. split; [reflexivity|]. cbn [y_wr]. intros w m' r' X F. apply app_inv_head in X. injection X as <-. injection F as <- <-. auto. }
  destruct Q as (Eo & Q). apply (ZS _ _ _ s z s' _ R (ydo_step _ _ _ _ _ _ E I)); [lia|]. intros w m' r' X F. destruct (Q w m' r' X F) as (-> & ->). split; [exact O|]. exists ka, why. auto.
Qed.
End Z.

Definition said (x : bytes) : bytes := ngx_text m_post (reply x).
Definition back (x : bytes) : bytes := hap_text true (nr_why (reply x)) (value_of m_post (reply x)).
Definition seg1 (x : bytes) : list ycmd := ask 7 ++ [CRecv (said x); CResp].
Definition seg2 (x : bytes) : list ycmd := [CBack KDetach; CNext] ++ ask 5 ++ [CRecv (said x); CResp].
Definition seg3 : list ycmd := [CBack KDetach; CNext].
Definition hi_or_ho (x : bytes) : Prop := x = hi \/ x = ho.
Lemma hh_ok x : hi_or_ho x -> nresp_ok (reply x). Proof. intros [->| ->]; apply reply_ok; apply Nat.ltb_lt; reflexivity. Qed.

(** Each response is read, then written. *)
Lemma front_run x1 x2 f : hi_or_ho x1 -> hi_or_ho x2 -> Decided unit f 0 h_post -> Decided unit f 1 h_post -> exists y, zrun code unit f y (back x1 ++ back x2) /\
  b_sent (x_back (y_x y)) = t_post ++ t_post /\ b_log (x_back (y_x y)) = [(phi0, h_post); (phi0, h_post)] /\ y_in y = said x1 ++ said x2 /\
  map wr_at (y_wr y) = [(0, length (back x1)); (length (back x1), length (back x1) + length (back x2))] /\ map (fun w => match wr_from w with Some _ => true | None => false end) (y_wr y) = [true; true] /\ rel y = [((0, 0), 0); ((0, 1), 1)] /\ length (y_rd y) = 2 /\
  up_ic y = [(0, (0, length (said x1))); (1, (length (said x1), length (said x1) + length (said x2)))].
Proof.
  intros H1 H2 D0 D1.
  destruct (ygo code ys0 (seg1 x1)) as [s1|] eqn:E1; [|exfalso; destruct H1 as [->| ->]; vm_compute in E1; discriminate E1].
  assert (Z1 : zrun code unit f s1 []) by (apply (zquiet unit f (seg1 x1) ys0 s1 [] (Z0 _ _ _) E1); [split; [exact D0|exact I]|reflexivity]).
  destruct (ydo code s1 (CPut (length (back x1)))) as [s2|] eqn:E2; [|exfalso; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; discriminate E2].
  assert (Z2 : zrun code unit f s2 (back x1)).
  { refine (zput unit f s1 s2 [] 7 0 (value_of m_post (reply x1)) true (nr_why (reply x1)) Z1 _ _ (value_out _ _ (hh_ok x1 H1)) _ E2); clear Z1 E2; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; try (vm_compute; reflexivity); do 4 eexists; (split; [reflexivity|vm_compute; reflexivity]). }
  destruct (ygo code s2 (seg2 x2)) as [s3|] eqn:E3; [|exfalso; destruct H1 as [->| ->], H2 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; discriminate E3].
  assert (Z3 : zrun code unit f s3 (back x1)).
  { apply (zquiet unit f (seg2 x2) s2 s3 _ Z2 E3); [|reflexivity]. assert (G : x_got (y_x s2) = 1) by (clear - H1 E1 E2; destruct H1 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; reflexivity). rewrite G. split; [exact D1|exact I]. }
  destruct (ydo code s3 (CPut (length (back x2)))) as [s4|] eqn:E4;
    [|exfalso; destruct H1 as [->| ->], H2 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <-; vm_compute in E4; discriminate E4].
  assert (Z4 : zrun code unit f s4 (back x1 ++ back x2)).
  { refine (zput unit f s3 s4 _ 5 1 (value_of m_post (reply x2)) true (nr_why (reply x2)) Z3 _ _ (value_out _ _ (hh_ok x2 H2)) _ E4); clear Z1 Z2 Z3 E4; destruct H1 as [->| ->], H2 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <-;
      try (vm_compute; reflexivity); do 4 eexists; (split; [reflexivity|vm_compute; reflexivity]). }
  destruct (ygo code s4 seg3) as [y|] eqn:E5;
    [|exfalso; destruct H1 as [->| ->], H2 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <-; vm_compute in E4; injection E4 as <-; vm_compute in E5; discriminate E5].
  exists y. split; [exact (zquiet unit f seg3 s4 y _ Z4 E5 I eq_refl)|]. clear Z1 Z2 Z3 Z4.
  destruct H1 as [->| ->], H2 as [->| ->]; vm_compute in E1; injection E1 as <-; vm_compute in E2; injection E2 as <-; vm_compute in E3; injection E3 as <-; vm_compute in E4; injection E4 as <-; vm_compute in E5; injection E5 as <-; repeat split; vm_compute; reflexivity.
Qed.

(** ** Both hops *)
Theorem both_ways x1 x2 : hi_or_ho x1 -> hi_or_ho x2 -> exists B t y n ds o e2, Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls2 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs [] B t /\
  zrun code unit (t_front unit t) y (back x1 ++ back x2) /\ y_x y = t_mid unit t /\ NgxReads.Holds unit t ds /\ nrun ngx (length ds) (answers_of ds) n /\ Wire n y /\ made n = [(0, said x1); (1, said x2)] /\
  Sees unit qs [] t 2 [] ds o e2 /\ SeesNgx y n o e2 2 /\
  HCC2 Held NgxHF.Corresponds FwdCorr e2 /\ R4.WF4 (hop4_of y o e2) /\ R4.Cons4 Held NgxHF.Corresponds FwdCorr (hop4_of y o e2) /\ fr e2 = [((0, 0), 0); ((0, 1), 1)] /\
  ig (up e2) = [((0, length (said x1)), Some 0); ((length (said x1), length (said x1) + length (said x2)), Some 1)] /\ ig o = [((0, length (back x1)), Some 0); ((length (back x1), length (back x1) + length (back x2)), Some 1)] /\
  ic o = taken_as (cl_places rstrict false (back x1 ++ back x2) (map req_method qs) 0) /\ length (ic o) = 2 /\
  forall rp eof, (exists v c, spec_resp rp eof m_post (back x1 ++ back x2) = RAccept v (back x2) c /\ rsp_status v = 200 /\ rsp_body v = x1) /\ (exists v c, spec_resp rp eof m_post (back x2) = RAccept v [] c /\ rsp_status v = 200 /\ rsp_body v = x2).
Proof.
  intros H1 H2. destruct front_post as (f & F). destruct (front_run x1 x2 f H1 H2 (fr_one _ _ _ F) (fr_two _ _ _ F)) as (y & Z & Es & El & Ei & Ew & Ea & Er & Lr & _). pose proof (z_run _ _ _ _ _ Z) as R.
  destruct run2 as (e & T & Rp & G). pose proof (run_x code unit f y R) as X. pose proof F as [F1 F2 F3 F4 F5 F6 _ _].
  set (B := ser q_post ++ firstn 9 (ser q_post)). set (t := mkHops unit f (y_x y) (t_post ++ t_post) e kept2).
  assert (W : Hops unit top CF kf 1024 (fun i => i = SI.new_request) calls2 gHost (gCall 1001) (gDisp gT) gPrh gKeep qs [] B t).
  { split; cbn [t_front t_mid t_rcv t_ngx t_kept t]; try assumption.
    + repeat constructor; try discriminate; vm_compute; reflexivity.
    + rewrite F2. reflexivity.
    + le_c.
    + exists []. rewrite app_nil_r. exact Es.
    + unfold sent_texts. cbn [t_mid t]. rewrite El. unfold NgxHF.Short. vm_compute. discriminate. }
  pose proof (fun x X => proj1 (ok2 x X)) as K1. pose proof (fun x X => proj2 (ok2 x X)) as K2. assert (Hcap : (Z.of_nat 1024 <= 2147483647)%Z) by lia.
  assert (Ll : length (b_log (x_back (t_mid unit t))) = 2) by (cbn [t t_mid]; rewrite El; reflexivity).
  destruct (ngx_values unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W) as (ds0 & Hd0 & _).
  assert (Post : forall ds, NgxReads.Holds unit t ds -> length ds = 2 /\ forall i, i < 2 -> exists d, nth_error ds i = Some d /\ req_method d = m_post).
  { intros ds Hd. assert (Ld : length ds = 2) by (destruct Hd as (Ld & _); rewrite (proj1 (ngx_texts unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W)) in Ld; exact Ld).
    split; [exact Ld|]. intros i Li. destruct (nth_error ds i) as [d|] eqn:Ed; [|apply nth_error_None in Ed; lia]. exists d. split; [reflexivity|].
    destruct (log_method unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W ds i d (phi0, h_post) Hd Ed) as (M & _); [cbn [t t_mid]; rewrite El; destruct i as [|[|i]]; [reflexivity|reflexivity|lia]|]. rewrite <- M. reflexivity. }
  assert (Run : forall ds, NgxReads.Holds unit t ds -> exists n, nrun ngx (length ds) (answers_of ds) n /\ Wire n y /\ made n = [(0, said x1); (1, said x2)]).
  { intros ds Hd. destruct (Post ds Hd) as (Ld & Po). rewrite Ld. assert (Eq : forall x, hi_or_ho x -> said x = N1 \/ said x = N2) by (intros x [->| ->]; [left|right]; vm_compute; reflexivity).
    assert (An : forall i x, i < 2 -> hi_or_ho x -> answers_of ds i (said x)) by (intros i x Li Hx; destruct (Po i Li) as (d & Ed & Md); exists d, (reply x); rewrite Md; split; [exact Ed|split; [exact (hh_ok x Hx)|reflexivity]]).
    destruct (two_made (answers_of ds) (said x1) (said x2) (Eq x1 H1) (Eq x2 H2) (An 0 x1 ltac:(lia) H1) (An 1 x2 ltac:(lia) H2)) as (n & Rn & _ & _ & _ & En & Mn). exists n. split; [exact Rn|]. split; [exists []; rewrite En, Ei, app_nil_r; reflexivity|exact Mn]. }
  destruct (sees_any unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W 2 [] (IObs None [] None (cl_ig y) (cl_ic 2 y)) (IObs None [] None (up_ig [(0, said x1); (1, said x2)]) (up_ic y)) (rel y) ltac:(constructor))
    as (ds & o & e2 & Se & Fr & I1 & G1 & C1 & I2 & G2 & C2). cbn [ip ig ic] in *. pose proof (se_holds _ _ _ _ _ _ _ _ _ Se) as Hd. destruct (Run ds Hd) as (n & Rn & Wi & Mn).
  assert (Sn : SeesNgx y n o e2 2) by (split; rewrite ?Mn; assumption).
  exists B, t, y, n, ds, o, e2. repeat (split; [assumption || reflexivity|]).
  assert (Lj : 2 <= length (b_log (x_back (t_mid unit t)))) by (rewrite Ll; exact (le_n 2)).
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]].
  - apply (history_ngx unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W y n ds R eq_refl Hd Rn Wi 2 [] o e2 2 Se (le_n 2) Lj Sn). rewrite I1, I2. split; apply fits_none.
  - exact (wf4_ngx unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W y n ds R eq_refl Hd Rn Wi 2 [] o e2 2 Se (le_n 2) Lj Sn).
  - apply (cons4_ngx unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W y n ds R eq_refl Hd Rn Wi 2 [] o e2 2 Se (le_n 2) Lj Sn). rewrite I1, I2. split; apply fits_none.
  - rewrite Fr. exact Er.
  - rewrite G2. unfold up_ig, places, place. cbn [map snd fst length seq combine]. unfold xlen. destruct H1 as [->| ->], H2 as [->| ->]; vm_compute; reflexivity.
  - rewrite G1, (cl_ig_at unit f y R), Ew. reflexivity.
  - assert (Lw : length (y_wr y) = 2) by (rewrite <- (length_map wr_at), Ew; reflexivity).
    rewrite C1. symmetry. apply (took_ok unit top top CF kf 1024 cf_ok cf_quiet cf_init cf_reads Hcap _ calls2 _ _ _ _ _ _ (fun i X => X) K1 K2 NgxHFWitness.calls qs [] B t W y _ n ds Z eq_refl Hd Rn Wi rstrict false 2 _ [] (eq_sym (app_nil_r _))); [lia|].
    intros i x _ Ex. pose proof (map_nth_error (fun w => match wr_from w with Some _ => true | None => false end) _ _ Ex) as Q. rewrite Ea in Q. split; [destruct (wr_from x); [discriminate|destruct i as [|[|[|i]]]; discriminate Q]|].
    pose proof (map_nth_error wr_at _ _ Ex) as P. rewrite Ew in P. rewrite length_app. revert P. generalize (length (back x1)) as a, (length (back x2)) as b, (wr_at x) as p. clear. intros a b p P. destruct i as [|[|[|i]]]; try discriminate P; injection P as <-; cbn [snd]; lia.
  - rewrite C1. unfold cl_ic, taken_as. rewrite length_combine, length_seq, Ew. reflexivity.
  - assert (One : forall x z rp eof, hi_or_ho x -> exists v c, spec_resp rp eof m_post (back x ++ z) = RAccept v z c /\ rsp_status v = 200 /\ rsp_body v = x).
    { intros x z rp eof Hx. pose proof (hh_ok x Hx) as Ok. destruct (put_status true m_post (nr_why (reply x)) _ (value_out m_post _ Ok) (no_why _ Ok) (value_fits m_post _ Ok) eq_refl rp eof z) as (v & c & E & S & _ & Bd). exists v, c. split; [exact E|]. split; [exact S|]. rewrite Bd. reflexivity. }
    intros rp eof. split; [exact (One x1 (back x2) rp eof H1)|]. pose proof (One x2 [] rp eof H2) as Q. rewrite app_nil_r in Q. exact Q.
Qed.

(** Equal contents and different ones: the same places everywhere. *)
Corollary sizes x : hi_or_ho x -> length (said x) = length (said hi) /\ length (back x) = length (back hi).
Proof. intros [->| ->]; vm_compute; auto. Qed.
Corollary other_content : hi <> ho /\ said hi <> said ho /\ back hi <> back ho.
Proof. repeat split; vm_compute; discriminate. Qed.
Theorem put_differs x : hi_or_ho x -> back x <> said x.
Proof. intros [->| ->]; vm_compute; discriminate. Qed.
