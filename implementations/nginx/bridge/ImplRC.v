(** * RC: the response reader contract, restricted to the response domain

    The request/response model takes nginx's upstream reader as a
    parameter [xr].  Up to IC its security theorems assumed the universal
    contract [ExchangeRefines xr rp]: on every input the reader reads, the
    RFC reader reads the same exchange.  RC restricts that assumption to
    the inputs a conforming back end can produce.

    - RC02 [ImplRR.ResponseDomain]: the back end's conforming answers (as
      [server_ok]/[one_ok] define them), serialised by [rser], followed by
      further answers and interim responses; or only interim responses;
      or nothing.  It mentions no reader.
    - RC03 [ImplRR.ExchangeRefinesOn D xr rp]: the contract on [D], with
      the same boundary, connection state and responses (up to
      [rsp_sim]) as [ExchangeRefines].
    - RC04 [ImplRR.refines_on], [ImplRR.refines_on_full],
      [ImplEA.deploy_universal]: the universal contract implies the
      restricted one, so every earlier instance still applies.
    - RC05 [reach_dom]: on a reachable state whose back end wrote only
      answers, what the reader is given lies in [ResponseDomain] (from
      [ImplRR.ci_reach] and [ImplRR.ctx_head]; by induction over the run,
      the domain itself does not mention [xr]).
    - RC06 [XSuffixOn], [refines_on_suffix], [on_not_suffix]: the byte
      suffix property is a separate premise.  The restricted contract
      gives it only on the domain, and does not give [XSuffix]; the
      theorems that need [XSuffix] (response tiles, [RRLate]) keep it as
      their own premise, and none of the security chain needs it.
    - RC07, RC08: [ImplRR.ciy_read], [ImplRR.ci_reach], [ImplSD.ce_reach],
      [ImplSD.int_secure], [ImplEA.int_safe] now assume
      [ExchangeRefinesOn ResponseDomain xr rp] (their conclusions are
      unchanged).
    - RC09: [ImplEA.Deploy]'s [d_reader] is the restricted contract, so
      [ImplEA3.rr_model_secure], [ImplExact.rr_model_xsafe],
      [ImplExact.bi_impl_secure_exact] and [ImplBi.bi_impl_secure] rest
      on it; [bi_impl_secure_exact_on] states the last with the three
      deployment premises written out.
    - RC10: the domain is not empty ([dom_nonempty]); every answer in it
      is read by the RFC reader ([dom_spec_reads]); the restricted
      contract plus adequacy on the domain forces the reader to read
      every available answer with the exact boundary
      ([adequate_on_reads]) and, on reachable states, enables nginx's
      read step whenever an answer is waiting ([reach_read_enabled]);
      the reader that never reads meets the restricted contract but not
      adequacy ([never_on_vacuous]).  The four NgxResp witnesses lie
      outside the domain ([ngx_witnesses_outside]), and a reader that
      reads all four still meets the restricted contract
      ([ngx_witnesses_on]): the IC08 refutations apply to the universal
      contract only. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvHttp Require NgxResp.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplRaw ImplPool ImplRR ImplSD
  ImplEA ImplEA2 ImplEA3 ImplBi ImplExact ImplRRWit.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2
  FvNgxBridge.ImplEA3 FvNgxBridge.ImplBi FvNgxBridge.ImplExact.

Module S := FvNgxBridge.ImplScope.
Module N := FvHttp.NgxResp.
Module RW := FvNgxBridge.ImplRRWit.

(** ** RC05: reachable reads lie in the domain *)

Theorem reach_dom early hostv part prof rp xr s u k ks eof :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> ExchangeRefinesOn ResponseDomain xr rp ->
  RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
  r_bad (r_u s u) = false -> r_pend (r_u s u) = k :: ks ->
  ResponseDomain eof (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
    (skipn (r_pos (r_u s u)) (r_in (r_u s u))).
Proof.
  intros Hc Hp Hx Rs Bd Sc Hu Hb Pe.
  pose proof (ci_reach early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc u Hu) as C.
  apply (ciy_dom _ _ _ _ _ _ C Hb).
  intros Lt. pose proof (ctx_head early hostv part prof xr Hc Hp s u k ks Rs Bd Sc Hu Pe Lt) as Sim.
  split; [symmetry; exact (offers_upgrade_sim _ _ Sim)|symmetry; exact (proj1 Sim)].
Qed.

(** Every read the model performs on such a connection is a read on the
    domain. *)
Corollary reach_read_dom early hostv part prof rp xr s u k ks rs c x' :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> ExchangeRefinesOn ResponseDomain xr rp ->
  RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
  r_bad (r_u s u) = false -> r_pend (r_u s u) = k :: ks ->
  xr (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
     (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs, c) x' ->
  exists rs', spec_exchange rp (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k))
                (req_method (fr hostv part (r_p s) k)) (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs', c) x' /\
              Forall2 rsp_sim rs rs'.
Proof.
  intros Hc Hp Hx Rs Bd Sc Hu Hb Pe X.
  exact (Hx _ _ _ _ _ _ _ (reach_dom early hostv part prof rp xr s u k ks _ Hc Hp Hx Rs Bd Sc Hu Hb Pe) X).
Qed.

(** ** RC06: the byte suffix property, separately *)

Definition XSuffixOn (D : bool -> bool -> bytes -> bytes -> Prop) (xr : xreader) : Prop :=
  forall eof up m x rs c x', D eof up m x -> xr eof up m x = Ok (rs, c) x' -> exists q, x = q ++ x' /\ q <> [].

Lemma refines_on_suffix D xr rp : ExchangeRefinesOn D xr rp -> XSuffixOn D xr.
Proof.
  intros Hx eof up m x rs c x' Dx X. destruct (Hx _ _ _ _ _ _ _ Dx X) as (rs' & X' & _).
  exact (exchange_suffix rp _ _ _ _ _ _ _ X').
Qed.

Lemma suffix_on xr D : XSuffix xr -> XSuffixOn D xr.
Proof. intros H eof up m x rs c x' _ X. exact (H _ _ _ _ _ _ _ X). Qed.

(** ** RC10: what lies outside the domain *)

(** A non-empty input of the domain starts with a response of the
    strict profile. *)
Lemma dom_resp eof up m w : ResponseDomain eof up m w -> w <> [] ->
  exists rp r rest c, Resp rp eof m w r rest c.
Proof.
  destruct 1 as [a ans y Ok Eu Em _|a cur Eu Em F|]; intros Nw; [| |congruence].
  - subst m. destruct (server_exchange_roundtrip rstrict eof a ans y Ok) as (rs' & c & X & _).
    apply exchange_exec_sound in X.
    destruct X as [x r x2 c2 HR _|x r x1 c1 rs2 x2 c2 HR _ _]; eauto.
  - destruct cur as [|r cur]; [cbn in Nw; congruence|].
    inversion F as [|? ? [_ Ok] _]; subst. cbn [map concat].
    exists rstrict, r, (concat (map rser cur)).
    eexists. exact (rser_roundtrip (req_method a) r eof _ (one_ok_rser _ _ Ok)).
Qed.

Lemma outside_dom eof up m w : (forall rp, ~ exists r rest c, Resp rp eof m w r rest c) -> w <> [] ->
  ~ ResponseDomain eof up m w.
Proof. intros N Nw Dw. destruct (dom_resp _ _ _ _ Dw Nw) as (rp & H). exact (N rp H). Qed.

(** The four inputs on which nginx's reader ([NgxResp.ngx_resp]) reads a
    response and no RFC profile does are outside the domain. *)
Theorem ngx_witnesses_outside up :
  ~ ResponseDomain true up N.get N.w_09 /\
  (forall eof, ~ ResponseDomain eof up N.get N.w_sp_code) /\
  (forall eof, ~ ResponseDomain eof up N.get N.w_bad_name) /\
  (forall eof, ~ ResponseDomain eof up N.get N.w_iis).
Proof.
  split; [|split; [|split]]; [|intros eof..].
  - apply outside_dom; [exact (proj2 N.ngx_resp_dev_09)|vm_compute; discriminate].
  - apply outside_dom; [exact (fun rp => proj2 N.ngx_resp_dev_sp_code rp eof)|vm_compute; discriminate].
  - apply outside_dom; [exact (fun rp => proj2 N.ngx_resp_dev_bad_name rp eof)|vm_compute; discriminate].
  - apply outside_dom; [exact (fun rp => proj2 N.ngx_resp_dev_iis rp eof)|vm_compute; discriminate].
Qed.

(** Changing a reader outside the domain keeps the restricted contract. *)
Lemma override_on D xr rp (P : bool -> bool -> bytes -> bytes -> bool) v :
  (forall eof up m x, P eof up m x = true -> ~ D eof up m x) -> ExchangeRefinesOn D xr rp ->
  ExchangeRefinesOn D (fun eof up m x => if P eof up m x then v else xr eof up m x) rp.
Proof.
  intros Hp Hx eof up m x rs c x' Dx X. destruct (P eof up m x) eqn:E.
  - exfalso. exact (Hp _ _ _ _ E Dx).
  - exact (Hx _ _ _ _ _ _ _ Dx X).
Qed.

Definition ngx_wit (eof : bool) (m x : bytes) : bool :=
  bytes_eqb m N.get &&
  ((eof && bytes_eqb x N.w_09) || bytes_eqb x N.w_sp_code || bytes_eqb x N.w_bad_name || bytes_eqb x N.w_iis).

Lemma ngx_wit_outside eof up m x : ngx_wit eof m x = true -> ~ ResponseDomain eof up m x.
Proof.
  unfold ngx_wit. rewrite !andb_true_iff, !orb_true_iff, !andb_true_iff, !bytes_eqb_eq.
  intros (-> & [[[(-> & ->)| ->]| ->]| ->]); apply (ngx_witnesses_outside up).
Qed.

(** The RFC reader, changed to read something from each of the four
    witnesses as nginx does, still meets the restricted contract.  So
    the IC08 refutations ([ImplNgxResp.ngx_not_refines_09] and the
    others) say nothing against [ExchangeRefinesOn ResponseDomain]. *)
Definition xngx (rp : RProfile) : xreader :=
  fun eof up m x => if ngx_wit eof m x then Ok ([], CKeep) [] else spec_exchange rp eof up m x.

Theorem ngx_witnesses_on rp :
  ExchangeRefinesOn ResponseDomain (xngx rp) rp /\
  (forall up, xngx rp true up N.get N.w_09 = Ok ([], CKeep) []) /\
  (forall eof up, xngx rp eof up N.get N.w_sp_code = Ok ([], CKeep) []) /\
  (forall eof up, xngx rp eof up N.get N.w_bad_name = Ok ([], CKeep) []) /\
  (forall eof up, xngx rp eof up N.get N.w_iis = Ok ([], CKeep) []).
Proof.
  split; [|split; [|split; [|split]]].
  - apply (override_on _ _ _ (fun eof _ m x => ngx_wit eof m x)); [intros eof up m x; apply ngx_wit_outside|].
    apply refines_on, refines_spec.
  - intros up. reflexivity.
  - intros [|] up; reflexivity.
  - intros [|] up; reflexivity.
  - intros [|] up; reflexivity.
Qed.

(** RC06: the restricted contract does not give [XSuffix]: this reader
    meets it and reads nothing from [w_sp_code]. *)
Definition xstall : xreader :=
  fun eof up m x => if bytes_eqb m N.get && bytes_eqb x N.w_sp_code then Ok ([], CKeep) x else More.

Theorem on_not_suffix rp : ExchangeRefinesOn ResponseDomain xstall rp /\ ~ XSuffix xstall.
Proof.
  split.
  - intros eof up m x rs c x' Dx X. unfold xstall in X.
    destruct (bytes_eqb m N.get && bytes_eqb x N.w_sp_code) eqn:E; [|discriminate].
    apply andb_true_iff in E as [E1 E2]. apply bytes_eqb_eq in E1, E2. subst m x.
    exfalso. exact (proj1 (proj2 (ngx_witnesses_outside up)) eof Dx).
  - intros H. destruct (H false false N.get N.w_sp_code [] CKeep N.w_sp_code eq_refl) as (q & E & Nq).
    apply (f_equal (@length byte)) in E. rewrite length_app in E. destruct q; [congruence|cbn in E; lia].
Qed.

(** ** RC10: coverage *)

(** Every answer of the domain is read by the RFC reader, whatever the
    profile, with the exact boundary. *)
Theorem dom_spec_reads rp eof a ans y : server_ok a ans = true ->
  exists rs' c, spec_exchange rp eof (offers_upgrade a) (req_method a) (concat (map rser ans) ++ y) = Ok (rs', c) y /\
    Forall2 rsp_sim ans rs'.
Proof. exact (server_exchange_roundtrip rp eof a ans y). Qed.

Lemma btail_nil : BTail [].
Proof. exists [], []. split; [reflexivity|]. split; [constructor|]. exists rq0. constructor. Qed.

(** The domain is not empty: it holds a non-empty input the RFC reader
    reads. *)
Theorem dom_nonempty : exists eof up m x, ResponseDomain eof up m x /\ x <> [] /\
  forall rp, exists rs c, spec_exchange rp eof up m x = Ok (rs, c) [].
Proof.
  set (a := got RW.t16 0 1).
  exists false, (offers_upgrade a), (req_method a), (concat (map rser [RW.rB]) ++ []).
  split; [exact (RDAns _ _ _ a [RW.rB] [] RW.ok1 eq_refl eq_refl btail_nil)|].
  split; [vm_compute; discriminate|].
  intros rp. destruct (dom_spec_reads rp false a [RW.rB] [] RW.ok1) as (rs & c & X & _). eauto.
Qed.

(** Safety and coverage together: a reader that meets the restricted
    contract and is adequate on the domain reads every answer of the
    domain, as the RFC reader does, and stops exactly at its end. *)
Theorem adequate_on_reads xr rp eof a ans y :
  ExchangeRefinesOn ResponseDomain xr rp -> ExchangeAdequate xr rp ResponseDomain ->
  server_ok a ans = true -> BTail y ->
  exists rs c, xr eof (offers_upgrade a) (req_method a) (concat (map rser ans) ++ y) = Ok (rs, c) y /\
    Forall2 rsp_sim rs ans.
Proof.
  intros Hx Ha Ok Ty.
  pose proof (RDAns eof (offers_upgrade a) (req_method a) a ans y Ok eq_refl eq_refl Ty) as Dx.
  destruct (dom_spec_reads rp eof a ans y Ok) as (rs' & c & X' & S').
  destruct (Ha _ _ _ _ _ _ _ Dx X') as (rs & X).
  destruct (Hx _ _ _ _ _ _ _ Dx X) as (rs2 & X2 & S2). rewrite X' in X2. injection X2 as <-.
  exists rs, c. split; [exact X|exact (f2_sim_trans _ _ _ S2 S')].
Qed.

(** The RFC reader meets both. *)
Theorem spec_on rp : ExchangeRefinesOn ResponseDomain (spec_exchange rp) rp /\ ExchangeAdequate (spec_exchange rp) rp ResponseDomain.
Proof. split; [apply refines_on, refines_spec|intros eof up m x rs c x' _ E; exists rs; exact E]. Qed.

(** The reader that never reads meets the restricted contract vacuously;
    adequacy on the domain excludes it. *)
Theorem never_on_vacuous rp :
  ExchangeRefinesOn ResponseDomain RW.xnever rp /\ ~ ExchangeAdequate RW.xnever rp ResponseDomain.
Proof.
  split; [intros eof up m x rs c x' _ E; discriminate E|].
  intros Ha. set (a := got RW.t16 0 1).
  destruct (dom_spec_reads rp false a [RW.rB] [] RW.ok1) as (rs' & c & X' & _).
  destruct (Ha _ _ _ _ _ _ _ (RDAns _ _ _ a [RW.rB] [] RW.ok1 eq_refl eq_refl btail_nil) X') as (rs & X).
  discriminate X.
Qed.

(** More generally, any reader that fails on one answer of the domain is
    not adequate on it. *)
Theorem refuse_not_adequate xr rp eof a ans y :
  server_ok a ans = true -> BTail y ->
  (forall rs c, xr eof (offers_upgrade a) (req_method a) (concat (map rser ans) ++ y) <> Ok (rs, c) y) ->
  ~ ExchangeAdequate xr rp ResponseDomain.
Proof.
  intros Ok Ty N Ha.
  destruct (dom_spec_reads rp eof a ans y Ok) as (rs' & c & X' & _).
  destruct (Ha _ _ _ _ _ _ _ (RDAns _ _ _ a ans y Ok eq_refl eq_refl Ty) X') as (rs & X).
  exact (N rs c X).
Qed.

(** On a connection whose back end wrote only answers, the answer the
    back end wrote next is at the reader's position. *)
Lemma ciy_ans y evs g :
  CIy y evs g -> r_bad y = false -> length evs < length (r_ans y) ->
  exists ans rest, nth_error (r_ans y) (length evs) = Some ans /\ length evs < length g /\
    server_ok (nth (length evs) g rq0) ans = true /\
    skipn (r_pos y) (r_in y) = concat (map rser ans) ++ rest.
Proof.
  intros C Hb Lt. destruct (C Hb) as (E1 & D1 & P1 & F1 & L1 & S1 & C1 & F2).
  set (D := length evs) in *.
  destruct (nth_error (r_ans y) D) as [aD|] eqn:Ea; [|apply nth_error_None in Ea; lia].
  assert (Lg : D < length g) by lia.
  exists aD, (W (skipn (S D) (r_ans y)) ++ concat (map rser (r_cur y))).
  split; [reflexivity|]. split; [exact Lg|]. split; [exact (S1 D _ aD (nth_error_nth' g rq0 Lg) Ea)|].
  rewrite E1, P1, (W_split (r_ans y) D), <- app_assoc, skipn_len_app.
  rewrite (skipn_cons_nth _ _ _ Ea), W_cons, <- app_assoc. reflexivity.
Qed.

(** RC10, on reachable states: with a reader that meets the restricted
    contract and is adequate on the domain, whenever the back end has
    written an answer nginx has not read and nginx is waiting for it,
    the read step is enabled; it reads that answer, up to [rsp_sim], and
    stops exactly at its end. *)
Theorem reach_read_enabled early hostv part prof rp xr s u k ks i :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  ExchangeRefinesOn ResponseDomain xr rp -> ExchangeAdequate xr rp ResponseDomain ->
  RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
  r_bad (r_u s u) = false -> r_pend (r_u s u) = k :: ks -> r_dead (r_u s u) = false ->
  u_lease (p_up (r_p s) u) = LBusy i ->
  length (filter (ev_on u) (r_ev s)) < length (r_ans (r_u s u)) ->
  exists ans rs c rest s',
    nth_error (r_ans (r_u s u)) (length (filter (ev_on u) (r_ev s))) = Some ans /\
    skipn (r_pos (r_u s u)) (r_in (r_u s u)) = concat (map rser ans) ++ rest /\
    xr (r_fin (r_u s u)) (offers_upgrade (fr hostv part (r_p s) k)) (req_method (fr hostv part (r_p s) k))
       (skipn (r_pos (r_u s u)) (r_in (r_u s u))) = Ok (rs, c) rest /\
    Forall2 rsp_sim rs ans /\
    RRStep early hostv part (spec_full_mr prof) xr s s'.
Proof.
  intros Hc Hp Hx Ha Rs Bd Sc Hu Hb Pe De Li Lt.
  pose proof (ci_reach early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc u Hu) as C.
  destruct (ciy_ans _ _ _ C Hb Lt) as (ans & rest & Ea & Lg & Ok & Ex).
  pose proof (ctx_head early hostv part prof xr Hc Hp s u k ks Rs Bd Sc Hu Pe Lg) as Sim.
  pose proof (reach_dom early hostv part prof rp xr s u k ks (r_fin (r_u s u)) Hc Hp Hx Rs Bd Sc Hu Hb Pe) as Dx.
  set (a := nth (length (filter (ev_on u) (r_ev s))) (gl (r_p s) u) rq0) in *.
  assert (Eu : offers_upgrade (fr hostv part (r_p s) k) = offers_upgrade a) by (symmetry; exact (offers_upgrade_sim _ _ Sim)).
  assert (Em : req_method (fr hostv part (r_p s) k) = req_method a) by (exact (eq_sym (proj1 Sim))).
  destruct (dom_spec_reads rp (r_fin (r_u s u)) a ans rest Ok) as (rs' & c & X' & S').
  rewrite <- Eu, <- Em, <- Ex in X'.
  destruct (Ha _ _ _ _ _ _ _ Dx X') as (rs & X).
  destruct (Hx _ _ _ _ _ _ _ Dx X) as (rs2 & X2 & S2). rewrite X' in X2. injection X2 as <-.
  exists ans, rs, c, rest. eexists.
  split; [exact Ea|]. split; [exact Ex|]. split; [exact X|]. split; [exact (f2_sim_trans _ _ _ S2 S')|].
  exact (RRead early hostv part (spec_full_mr prof) xr s u k ks i rs c rest Hu Pe De Li X).
Qed.

(** ** RC09: the end-to-end theorem with the deployment written out *)

Theorem bi_impl_secure_exact_on early hostv part prof rp xr x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> ExchangeRefinesOn ResponseDomain xr rp ->
  IR bst binit (BStep early hostv part (spec_full_mr prof) xr) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof.
  intros Hc Hp Hx. exact (bi_impl_secure_exact early hostv part prof rp xr x (Build_Deploy _ _ _ _ Hc Hp Hx)).
Qed.

(** The universal contract's instances, unchanged. *)
Corollary bi_impl_secure_exact_universal early hostv part prof rp xr x :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> ExchangeRefines xr rp ->
  IR bst binit (BStep early hostv part (spec_full_mr prof) xr) x -> DepB x ->
  XSafe early hostv part prof (boix x).
Proof. intros Hc Hp Hx. exact (bi_impl_secure_exact_on early hostv part prof rp xr x Hc Hp (refines_on _ _ _ Hx)). Qed.
