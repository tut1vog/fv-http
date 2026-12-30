(** * IV1229, IV1230, IV1239 (file WholeWit): the theorems of the whole chain have
      cases

    A client that is one of [HFClientConn] sends a HEAD, reads the response,
    sends a POST with a body, and reads the response to that; both go on one
    connection to the proxy and on one from the proxy to the origin.  The two
    nginx do what they do in [PairSmall.two_small]; the client goes by its
    own rules: it finds the end of each response itself, and it has to know
    by its own count that the first is one to a HEAD, whose length of 5 says
    nothing of octets that follow.

    - [whole_two] (IV1229): this is an execution of [ClientRun.whist], in the
      domain; the client took both responses whole, the first for its first
      request, the second for its second; and [WholeSafe] holds of it;
    - [whole_sharp] (IV1230): and it says something of the client's count.
      Had the client counted the first octet of the first response for its
      second request, all the rest as it was, it would be a desync;
    - [open_whole] (IV1239): the client can have five octets of a response,
      too few for its head.  They came, and by [ClientTold.head_open_none]
      no deed of the client is about them.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require HFConnEx Exec TRCommon TRDesync TRUnits TRTwice.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientRun.
From IVPair Require PairSmall WholeLined WholeSafe ClientTold.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Local Abbreviation wtext := NgxNormal.wtext.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).
Local Abbreviation PX := (NgxProxy.nginx_proxy cdp (zs hostb)).
Local Abbreviation ORG := (sized_origin cdr).
Local Abbreviation whole := (whole cdp cdr hostb).

Section WIT.
Variables (ro : rrole) (lv : level).
Definition cw : ccfg := mkCcfg ro true lv.
Local Abbreviation wstep := (wstep cw cdp cdr hostb).
Local Abbreviation wstart := (wstart cdp cdr hostb).
Local Abbreviation whist := (whist cw cdp cdr hostb).

(** ** What the client reads and writes *)
Definition no_req : request := mkRequest [] [] (1, 1) [] [] [].
Definition rq1 : request := Eval vm_compute in match Exec.spec strict cl1 with OAccept q _ _ => q | _ => no_req end.
Definition rq2 : request := Eval vm_compute in match Exec.spec strict cl2 with OAccept q _ _ => q | _ => no_req end.
Definition no_rsp : response := mkResponse (1, 1) 0 [] [] [] [].
Definition rs1 : response := Eval vm_compute in match resp_exec rlenient false 200 mhead wdown with Exec.Ok (r, _) _ => r | _ => no_rsp end.
Definition rs2 : response := Eval vm_compute in match resp_exec rlenient false 200 NgxNormal.wpost wtext with Exec.Ok (r, _) _ => r | _ => no_rsp end.
Lemma req_text x q cl : Exec.spec strict x = OAccept q [] cl -> ReqOctets strict x q cl.
Proof. intros H. apply HFConnEx.req_by in H. apply req_octets in H as (u & E & U). rewrite app_nil_r in E. subst u. exact U. Qed.
Lemma text1 : exists cl, ReqOctets strict cl1 rq1 cl. Proof. eexists. apply req_text. vm_compute. reflexivity. Qed.
Lemma text2 : exists cl, ReqOctets strict cl2 rq2 cl. Proof. eexists. apply req_text. vm_compute. reflexivity. Qed.
Lemma reads1 : ClientSays ro EOpen (req_method rq1) wdown (CRead rs1 [] CKeep).
Proof. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. Qed.
Lemma reads2 : ClientSays ro EOpen (req_method rq2) wtext (CRead rs2 [] CKeep).
Proof. apply CS_read. apply (resp_exec_sound rlenient false 200). vm_compute. reflexivity. Qed.

(** ** The client's own run *)
Definition t1 : list xev := [XcStart 0 rq1 cl1 0; XcWrite cl1].
Definition t2 : list xev := t1 ++ [XcArrive wdown; XcRead 0 rs1 0 n1 true MSend; XcStart 1 rq2 cl2 (len cl1); XcWrite cl2].
Definition t3 : list xev := t2 ++ [XcArrive wtext; XcRead 1 rs2 n1 (n1 + n2) true MSend].
Definition kof (t : list xev) : cconn := fold_left (fun k e => kapply e k) t cfresh.
Inductive Go (w : whole) : whole -> Prop := G0 : Go w w | GS a b : Go w a -> wstep a b -> Go w b.
Lemma go_app a b d : Go a b -> Go b d -> Go a d. Proof. intros A. induction 1; [exact A|econstructor; eauto]. Qed.
(** One event of the client; an end is not among them. *)
Lemma client_does t e out out' p r o : c_out (kof (t ++ [e])) = out' -> Kstep cw e (kof t) -> HFConn.Begins (c_all (kof (t ++ [e]))) (NgxSide.s_wire (NgxProxy.p_n p)) -> c_end (kof (t ++ [e])) = EOpen ->
  Go (mkWhole t (kof t) (@Joint PX ORG out p r o)) (mkWhole (t ++ [e]) (kof (t ++ [e])) (@Joint PX ORG out' p r o)).
Proof.
  assert (E : kof (t ++ [e]) = kapply e (kof t)) by (unfold kof; rewrite fold_left_app; reflexivity). rewrite E. intros <- K B Op. eapply GS; [apply G0|]. apply (WClient cw cdp cdr hostb (mkWhole t (kof t) (@Joint PX ORG out p r o)) e K B). intros _ Q. cbn [w_k] in Q. congruence.
Qed.
(** Where the client is, by what it wrote. *)
Definition At (w : whole) : Prop := (jo_client (w_j w) = [] /\ w_t w = []) \/ (jo_client (w_j w) = cl1 /\ w_t w = t1) \/ (jo_client (w_j w) = cl1 ++ cl2 /\ w_t w = t2).
Lemma client_out (j j' : joint PX ORG) : jo_step PX ORG twice j j' -> (exists x, twice (jo_client j) (NgxProxy.p_n (jo_px j)).(NgxSide.s_wire) x /\ j' = Joint (jo_client j ++ x) (jo_px j) (jo_net j) (jo_or j)) \/ jo_client j' = jo_client j /\ jo_step PX ORG Nobody j j'.
Proof. intros S. destruct S; [left; eauto|right; split; [reflexivity|apply JoProxy; assumption]|right; split; [reflexivity|apply JoNet; assumption]|right; split; [reflexivity|apply JoOrigin; assumption]]. Qed.
Lemma ks e k : server_ev e = false -> KOccurs cw e k -> xfacts e (k, sfresh) -> Kstep cw e k. Proof. unfold Kstep. auto. Qed.
Lemma always fs : SaysAlways true fs. Proof. discriminate. Qed.
Lemma first_out (p : NgxProxy.pst) r o : Go (mkWhole [] (kof []) (@Joint PX ORG [] p r o)) (mkWhole t1 (kof t1) (@Joint PX ORG cl1 p r o)).
Proof.
  eapply go_app; [apply (client_does [] (XcStart 0 rq1 cl1 0)); [reflexivity| |eexists; reflexivity|reflexivity]|].
  { apply ks; [reflexivity|cbn; repeat split; auto using always; exact text1|cbn; repeat split; exact text1]. }
  apply (client_does [XcStart 0 rq1 cl1 0] (XcWrite cl1)); [reflexivity| |eexists; reflexivity|reflexivity].
  apply ks; [reflexivity|cbn; split; [left; reflexivity|exists []; reflexivity]|exists []; reflexivity].
Qed.
Lemma second_out (p : NgxProxy.pst) r o : NgxSide.s_wire (NgxProxy.p_n p) = wdown -> Go (mkWhole t1 (kof t1) (@Joint PX ORG cl1 p r o)) (mkWhole t2 (kof t2) (@Joint PX ORG (cl1 ++ cl2) p r o)).
Proof.
  intros W. assert (B : HFConn.Begins wdown (NgxSide.s_wire (NgxProxy.p_n p))) by (exists []; rewrite app_nil_r; exact W).
  eapply go_app; [apply (client_does t1 (XcArrive wdown)); [reflexivity| |exact B|reflexivity]|].
  { apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
  eapply go_app; [apply (client_does (t1 ++ [XcArrive wdown]) (XcRead 0 rs1 0 n1 true MSend)); [reflexivity| |exact B|reflexivity]|].
  { apply ks; [reflexivity| |].
    - split; [left; reflexivity|]. exists rq1, [], CKeep. split; [reflexivity|]. split; [exact reads1|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists rq1, []. split; [reflexivity|vm_compute; reflexivity]. }
  eapply go_app; [apply (client_does ((t1 ++ [XcArrive wdown]) ++ [XcRead 0 rs1 0 n1 true MSend]) (XcStart 1 rq2 cl2 (len cl1))); [reflexivity| |exact B|reflexivity]|].
  { apply ks; [reflexivity|split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact text2|]; split; [apply always|intros _; vm_compute; reflexivity]|split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|exact text2]]. }
  apply (client_does (((t1 ++ [XcArrive wdown]) ++ [XcRead 0 rs1 0 n1 true MSend]) ++ [XcStart 1 rq2 cl2 (len cl1)]) (XcWrite cl2)); [reflexivity| |exact B|reflexivity].
  apply ks; [reflexivity|split; [left; reflexivity|exists []; vm_compute; reflexivity]|exists []; vm_compute; reflexivity].
Qed.
Lemma last_read (p : NgxProxy.pst) r o : NgxSide.s_wire (NgxProxy.p_n p) = wdown ++ wtext -> Go (mkWhole t2 (kof t2) (@Joint PX ORG (cl1 ++ cl2) p r o)) (mkWhole t3 (kof t3) (@Joint PX ORG (cl1 ++ cl2) p r o)).
Proof.
  intros W. assert (B : HFConn.Begins (wdown ++ wtext) (NgxSide.s_wire (NgxProxy.p_n p))) by (exists []; rewrite app_nil_r; exact W).
  eapply go_app; [apply (client_does t2 (XcArrive wtext)); [reflexivity| |exact B|reflexivity]|].
  { apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I]. }
  apply (client_does (t2 ++ [XcArrive wtext]) (XcRead 1 rs2 n1 (n1 + n2) true MSend)); [reflexivity| |exact B|reflexivity].
  apply ks; [reflexivity| |].
  - split; [left; reflexivity|]. exists rq2, [], CKeep. split; [vm_compute; reflexivity|]. split; [exact reads2|]. split; vm_compute; reflexivity.
  - split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; lia|]. exists rq2, []. split; vm_compute; reflexivity.
Qed.
(** The run of [two_small], with the client in front. *)
Lemma with_client a b : PairSmall.RunS a b -> forall w, w_j w = a -> w_k w = kof (w_t w) -> At w -> exists w', Go w w' /\ w_j w' = b /\ w_k w' = kof (w_t w') /\ At w'.
Proof.
  induction 1 as [|k l _ IH S Sm]; intros w Ej Ek A; [exists w; split; [apply G0|auto]|]. destruct (IH w Ej Ek A) as (v & Gv & Vj & Vk & Va). destruct v as [t k0 j0]. cbn [w_j w_k w_t] in *. subst j0 k0.
  destruct (client_out _ _ S) as [(x & Tw & ->)|(Ec & S')].
  - destruct k as [out p r o]. cbn [jo_client jo_px jo_net jo_or] in *. unfold At in Va. cbn [w_j w_t jo_client] in Va. destruct Tw as [(-> & ->)|(-> & W & ->)].
    + destruct Va as [(_ & ->)|[(Q & _)|(Q & _)]]; [|discriminate Q|discriminate Q]. eexists. split; [exact (go_app _ _ _ Gv (first_out p r o))|]. cbn. split; [reflexivity|]. split; [reflexivity|]. right. left. auto.
    + destruct Va as [(Q & _)|[(_ & ->)|(Q & _)]]; [discriminate Q| |discriminate Q]. eexists. split; [exact (go_app _ _ _ Gv (second_out p r o W))|]. cbn [w_j w_k w_t]. split; [reflexivity|]. split; [reflexivity|]. right. right. auto.
  - exists (mkWhole t (kof t) l). split; [eapply GS; [exact Gv|exact (WServer cw cdp cdr hostb (mkWhole t (kof t) k) l S' Sm)]|]. split; [reflexivity|]. split; [reflexivity|]. unfold At in *. cbn [w_j w_t] in *. rewrite Ec. exact Va.
Qed.
Lemma go_hist a b : Go a b -> wstart a -> exists h M, whist h M /\ h M = b.
Proof.
  intros R I. induction R as [|x y _ (h & M & H & <-) S]; [exists (fun _ => a), 0; split; [split; [exact I|intros k K; lia]|reflexivity]|]. exists (goes_on h M y), (Datatypes.S M). split; [exact (hist_on _ _ _ _ _ H S)|apply goes_last].
Qed.
Definition Last (w : whole) : Prop := w_t w = t3 /\ w_k w = kof t3 /\ Both (w_j w).
Theorem two_whole : exists h M, whist h M /\ Domain_w cdp cdr hostb (h M) /\ Last (h M).
Proof.
  destruct PairSmall.two_small as (j1 & j2 & j3 & R1 & R2 & R3 & _ & _ & Bo & Re). assert (S0 : NgxReadsAs.Small (NgxProxy.p_n (jo_px start2))) by (intros o c0 Q; discriminate Q).
  destruct (PairSmall.run2_app _ _ _ (PairSmall.run2_app _ _ _ R1 R2) R3 S0) as (R & _). set (w0 := mkWhole [] cfresh start2 : whole).
  destruct (with_client _ _ R w0 eq_refl eq_refl (or_introl (conj eq_refl eq_refl))) as (w & Gw & Wj & Wk & A). pose proof (bo_client _ Bo) as Oc. pose proof (proj2 (bo_down _ Bo)) as Wd.
  destruct w as [t k j]. cbn [w_t w_k w_j] in *. subst j k. unfold At in A. cbn [w_j w_t] in A. rewrite Oc in A. destruct A as [(Q & _)|[(Q & _)|(_ & ->)]]; [discriminate Q|discriminate Q|].
  assert (Gl : Go w0 (mkWhole t3 (kof t3) j3)) by (destruct j3 as [out p r o]; cbn [jo_client jo_px] in Oc, Wd; subst out; exact (go_app _ _ _ Gw (last_read p r o Wd))).
  assert (I : wstart w0).
  { split; [reflexivity|]. split; [reflexivity|]. exists NgxProxy.p0, NgxSide.s0. split; [reflexivity|]. split; [reflexivity|]. split; [split; [exists []; reflexivity|vm_compute; discriminate]|reflexivity]. }
  destruct (go_hist _ _ Gl I) as (h & M & H & E). exists h, M. split; [exact H|]. rewrite E. split; [|split; [reflexivity|split; [reflexivity|exact Bo]]]. split; [split; [|exact Re]|vm_compute; discriminate].
  pose proof (hist_run _ _ _ _ _ _ (wrun_joint cw cdp cdr hostb h M H) M (le_n M)) as Rn. cbv beta in Rn. rewrite E in Rn. exact Rn.
Qed.
(** IV1229 *)
Theorem whole_two : exists h M, whist h M /\ Domain_w cdp cdr hostb (h M) /\ let G := Upto_w cw cdp cdr hostb h M in
  (G M (Got to_client 0 0 n1 Complete true) /\ G M (Paired Down 0 0) /\ G M (Source 0 0 0)) /\ (G M (Got to_client 1 n1 (n1 + n2) Complete true) /\ G M (Paired Down 1 1) /\ G M (Source 1 0 1)) /\
  (G M (Put from_client 0 0 (len cl1) Complete true) /\ G M (Put from_client 1 (len cl1) (len cl1 + len cl2) Complete true)) /\
  TRCommon.Core (Said G) /\ TRTwice.Backed (Said G) (Did G) /\ ~ TRUnits.Desync_u (Did G) (Took_all G) (Unsent_all G).
Proof.
  destruct two_whole as (h & M & H & Do & (Et & Ek & Bo)). exists h, M. split; [exact H|]. split; [exact Do|]. intros G. assert (Nh : hostb <> []) by discriminate.
  assert (U : forall f, client_facts cw t3 (kof t3) f -> G M f) by (intros f X; split; [apply le_n|right; rewrite Et, Ek; exact X]). assert (Us : forall i m, In (i, Some (0, m)) [(0, Some (0, 0)); (1, Some (0, 1))] -> G M (Source i 0 m)) by (intros i m I; split; [apply le_n|left; unfold jsays; cbn [says]; rewrite (bo_src _ Bo); exact I]).
  split; [split; [apply U; left; split; [reflexivity|exists 0; vm_compute; reflexivity]|split; [apply U; left; exists 0, n1, true; vm_compute; reflexivity|apply Us; cbn; auto]]|].
  split; [split; [apply U; left; split; [reflexivity|exists 1; vm_compute; reflexivity]|split; [apply U; left; exists n1, (n1 + n2), true; vm_compute; reflexivity|apply Us; cbn; auto]]|].
  split; [split; apply U; (split; [reflexivity|]; split; [reflexivity|]); [exists (rq1, cl1, 0)|exists (rq2, cl2, len cl1)]; repeat split; vm_compute; reflexivity|].
  split; [exact (WholeSafe.whole_core cw cdp cdr hostb cdp_contracts cdr_contracts Nh cdr_expecting h M H Do)|]. split; [exact (WholeSafe.whole_backed cw cdp cdr hostb cdp_contracts cdr_contracts Nh cdr_expecting h M H Do)|exact (WholeSafe.whole_safe cw cdp cdr hostb cdp_contracts cdr_contracts Nh cdr_expecting h M H Do)].
Qed.
(** IV1230 *)
Theorem whole_sharp : exists h M, whist h M /\ Domain_w cdp cdr hostb (h M) /\ let G := Upto_w cw cdp cdr hostb h M in ~ TRDesync.Desync (Did G) /\ TRDesync.Desync (fun d => Did G d \/ d = TRDesync.Used (to_client, 0) (xid Down 1)).
Proof.
  destruct two_whole as (h & M & H & Do & (Et & Ek & Bo)). exists h, M. split; [exact H|]. split; [exact Do|]. intros G. assert (Nh : hostb <> []) by discriminate.
  split; [exact (WholeSafe.whole_no_desync cw cdp cdr hostb cdp_contracts cdr_contracts Nh cdr_expecting h M H Do)|].
  assert (U : forall f, client_facts cw t3 (kof t3) f -> G M f) by (intros f X; split; [apply le_n|right; rewrite Et, Ek; exact X]).
  assert (T : client_facts cw (w_t (h M)) (w_k (h M)) (Got to_client 0 0 n1 Complete true)) by (rewrite Et, Ek; left; split; [reflexivity|exists 0; vm_compute; reflexivity]).
  destruct (WholeSafe.whole_right cw cdp cdr hostb cdp_contracts cdr_contracts Nh cdr_expecting h M H Do M _ _ _ _ _ (le_n M) T) as (j & x & Pr & Ex & An & (z' & g' & Gr & _) & _).
  assert (j = 0) as ->. { rewrite Et, Ek in Pr. destruct Pr as [(a & z & fin & Q)|(Q & _)]; [vm_compute in Q; injection Q as <- _ _ _; reflexivity|vm_compute in Q; discriminate Q]. }
  assert (Sx : snd x = 0) by (rewrite Et in Ex; vm_compute in Ex; injection Ex as <-; reflexivity). rewrite Sx in Gr.
  assert (Lf : forall f, jsays cdp cdr hostb (w_j (h M)) f -> G M f) by (intros f X; split; [apply le_n|left; exact X]).
  assert (P0 : G M (Put to_client 0 0 n1 Complete true)) by (apply Lf; unfold jsays; cbn [says put]; unfold resp_at; rewrite (proj1 (bo_down _ Bo)); vm_compute; reflexivity).
  assert (Wd : G M (Written to_client n1)) by (apply Lf; unfold jsays; cbn [says wrote]; rewrite (proj2 (bo_down _ Bo)); vm_compute; lia).
  assert (Wc : G M (Written from_client 1)) by (apply U; cbn [client_facts]; vm_compute; lia). assert (Pc : G M (Put from_client 0 0 (len cl1) Complete true)) by (apply U; split; [reflexivity|]; split; [reflexivity|]; exists (rq1, cl1, 0); repeat split; vm_compute; reflexivity).
  right. left. exists to_client, 0, n1, TRDesync.Over, 0, (from_client, 0), (xid Down 0), (xid Down 1).
  split; [left; eapply D_whole; [exact P0|exact Wd|vm_compute; lia]|]. split; [vm_compute; lia|]. split; [left; eapply D_made; [exact (Lf _ An)|exact P0|exists M, z', g', true; exact (Lf _ Gr)]|].
  split; [left; eapply D_asked; [exact Pc|exact Wc|lia|vm_compute; lia]|]. split; [right; reflexivity|]. intros Q. apply xid_one in Q as (_ & Q). discriminate Q.
Qed.
(** The run up to where the client has the first five octets of the first
    response.  What the proxy did till then is a part of what it did in all. *)
Definition few : bytes := Eval vm_compute in firstn 5 wdown.
Lemma few_open : few <> [] /\ ~ ClientTold.Headed few.
Proof.
  split; [discriminate|]. intros (minor & st & rs & fs & x1 & Hd). destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hd (S (len few))) as (f & E & _); [lia|]. vm_compute in E. discriminate E.
Qed.
Lemma few_out a b : PairSmall.RunS a b -> forall w, w_j w = a -> w_k w = kof (w_t w) -> At w -> jo_client a = [] -> jo_client b = cl1 ++ cl2 -> Reach hostb (jo_px b) ->
  exists w', Go w w' /\ w_t w' = t1 ++ [XcArrive few] /\ w_k w' = kof (t1 ++ [XcArrive few]) /\ Reach hostb (jo_px (w_j w')).
Proof.
  induction 1 as [|k l R IH St Sm]; intros w Ej Ek A Ea Eb Re; [rewrite Ea in Eb; discriminate Eb|]. destruct (client_out _ _ St) as [(x & Tw & ->)|(Ec & S')].
  - assert (E1 : jo_client k = cl1 /\ NgxSide.s_wire (NgxProxy.p_n (jo_px k)) = wdown) by (cbn [jo_client] in Eb; destruct Tw as [(Q & Qx)|(E1 & W & _)]; [rewrite Q, Qx in Eb; vm_compute in Eb; discriminate Eb|auto]). destruct E1 as (E1 & W). cbn [jo_px] in Re. destruct (with_client _ _ R w Ej Ek A) as (v & Gv & Vj & Vk & Va). destruct v as [t k0 j0]. cbn [w_j w_k w_t] in *. subst j0 k0.
    destruct k as [out p r o]. unfold At in Va. cbn [jo_client jo_px jo_net jo_or w_j w_t] in *. subst out. destruct Va as [(Q & _)|[(_ & ->)|(Q & _)]]; [discriminate Q| |discriminate Q].
    exists (mkWhole (t1 ++ [XcArrive few]) (kof (t1 ++ [XcArrive few])) (@Joint PX ORG cl1 p r o)). split; [|split; [reflexivity|split; [reflexivity|exact Re]]]. refine (go_app _ _ _ Gv _). apply (client_does t1 (XcArrive few)); [reflexivity| | |reflexivity].
    + apply ks; [reflexivity|split; [reflexivity|discriminate]|exact Logic.I].
    + rewrite W. exists (skipn 5 wdown). vm_compute. reflexivity.
  - apply (IH w Ej Ek A Ea); [congruence|]. destruct (step_px cdp cdr hostb Nobody _ _ S') as [E|P]; [rewrite <- E; exact Re|]. destruct (asked_step _ _ _ _ P) as (M1 & M2). exact (reach_less _ _ _ M1 M2 Re).
Qed.
(** IV1239 *)
Theorem open_whole : exists h M, whist h M /\ Domain_w cdp cdr hostb (h M) /\ ClientTold.Open_head cdp cdr hostb h M /\ let G := Upto_w cw cdp cdr hostb h M in
  (forall p, p < 5 -> G M (Arrived to_client (S p)) /\ forall k, ~ G k (Consumed to_client p)) /\ (forall a z v, ~ Did G (TRDesync.Got to_client a z v)) /\ (forall p q, ~ Did G (TRDesync.Used (to_client, p) q)).
Proof.
  destruct PairSmall.two_small as (j1 & j2 & j3 & R1 & R2 & R3 & _ & _ & Bo & Re). assert (S0 : NgxReadsAs.Small (NgxProxy.p_n (jo_px start2))) by (intros o c0 Q; discriminate Q).
  destruct (PairSmall.run2_app _ _ _ (PairSmall.run2_app _ _ _ R1 R2) R3 S0) as (R & _). set (w0 := mkWhole [] cfresh start2 : whole).
  destruct (few_out _ _ R w0 eq_refl eq_refl (or_introl (conj eq_refl eq_refl)) eq_refl (bo_client _ Bo) Re) as (w & Gw & Wt & Wk & Rw).
  assert (I : wstart w0).
  { split; [reflexivity|]. split; [reflexivity|]. exists NgxProxy.p0, NgxSide.s0. split; [reflexivity|]. split; [reflexivity|]. split; [split; [exists []; reflexivity|vm_compute; discriminate]|reflexivity]. }
  destruct (go_hist _ _ Gw I) as (h & M & H & E). exists h, M. split; [exact H|]. assert (Nh : hostb <> []) by discriminate.
  assert (Do : Domain_w cdp cdr hostb (h M)).
  { rewrite E. split; [split; [|exact Rw]|rewrite Wk; vm_compute; discriminate]. pose proof (hist_run _ _ _ _ _ _ (wrun_joint cw cdp cdr hostb h M H) M (le_n M)) as Rn. cbv beta in Rn. rewrite E in Rn. exact Rn. }
  split; [exact Do|]. assert (Ci : c_in (w_k (h M)) = few) by (rewrite E, Wk; reflexivity). assert (Ca : c_all (w_k (h M)) = few) by (rewrite E, Wk; reflexivity).
  assert (Op : ClientTold.Open_head cdp cdr hostb h M) by (unfold ClientTold.Open_head; rewrite Ci; exact few_open). split; [exact Op|]. intros G.
  assert (N : forall p, _) by exact (fun p => ClientTold.head_open_none cw cdp cdr hostb cdp_contracts cdr_contracts Nh cdr_expecting h M H Do p Op ltac:(unfold kpos; rewrite Ci, Ca, Nat.sub_diag; lia)).
  split; [intros p L; destruct (N p) as (_ & _ & A & B); split; [exact (proj1 (B ltac:(rewrite Ca; exact L)))|exact A]|]. split; [|intros p; exact (proj1 (proj2 (N p)))].
  intros a z v D. pose proof (proj1 (N 0) _ _ _ D) as Z. inversion D; subst. match goal with T : G ?k (Got _ _ _ _ _ _) |- _ => destruct (WholeLined.got_was_put cw cdp cdr hostb cdp_contracts cdr_contracts Nh cdr_expecting h M H Do _ _ _ _ _ _ _ T) as (_ & _ & _ & L & _); lia end.
Qed.
End WIT.
