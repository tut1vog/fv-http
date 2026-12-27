(** * HCC v1: the key regressions, all on [HCCv1] itself (F180)

    | control | witness | verdict |
    | normal pipelined requests, forwarded and relayed | [n_pipeline] | Safe |
    | lawful proxy field handling (Connection option dropped) | [n_fields] | Safe |
    | the proxy expects a 100 itself and drops it (F178) | [n_own100] | Safe |
    | the same Expect added without the proxy's decision | [v_expect_unowned] | Viol |
    | idle_crosses, abstractly | [n_idle] | Safe |
    | HS274 | [v_hs274] | Viol |
    | PH-24, message role (F177) | [v_ph24] | Viol |
    | PH-39, cross-group read | [v_ph39] | Viol |
    | PH-23, two reads in one write | [v_ph23] | Viol |
    | the status the exception needs is missing (F176) | [g_status] | Gap |
    | one component records 408 and 200 for one response (F176) | [i_status] | Ill |
    | one component records 100 and 200 for one upstream response | [i_ust] | Ill |
    | two components see different statuses | [v_status] | Viol |
    | a target whose identity cannot be determined (F179) | [g_target] | Gap | *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Spec HFUri RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5 HCCv1.
From FvHttp Require Import RHop4Ex RResp5Ex RInteg5.
From FvHttp Require RHccIEx RHop3 RHop3Ex RHop2Ex SNField SNTarget RHist5 SLHist H1Joint.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** Views *)
Definition q (fs : list field) (st : nat) : qview := QV (Some (B "GET")) (Some tv) (Some fs) (Some []) (Some []) (Some st).
Definition fs0 : list field := [(B "Host", B "a")].

Lemma q_full fs st : qfull (q fs st).
Proof. split; [discriminate|split; [eexists _, _; split; [reflexivity|split; vm_compute; reflexivity]|repeat split; discriminate]]. Qed.

Definition rv (st : nat) (m : option bytes) (ro : role) (b : bnd) (c : bool) : rview := RV (Some st) m (Some ro) (Some b) (Some c).

Lemma rv_full st ro b c : rfullc (rv st (Some (B "GET")) ro b c).
Proof. repeat split; discriminate. Qed.

Ltac views := split; intros y Y; cbn in Y; repeat (destruct Y as [Y|Y]; [subst y; apply q_full|]); destruct Y.

(** ** Observations answered by the proxy itself *)
Definition up0q : @iobs qview := IObs (Some []) [] None [] [].

Lemma up0q_x : XObsWF up0q [] /\ HCCIx qok up0q [].
Proof.
  split; [split; [RHccIEx.obswf|constructor]|apply hccix_nil].
  exists []. split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|split].
  - split; [intros w E; injection E as <-; split; reflexivity|split; [intros i N; exfalso; apply N; reflexivity|intros i k s []]].
  - split; [intros j sp v N; destruct j; discriminate|split; [intros sp E; discriminate E|intros [|j]; reflexivity]].
Qed.

Definition xl (o : @iobs qview) (fl0 : list (nat * nat)) : hop4 := Hop4 [(o, [])] up0q [] [] [] [] fl0 [] [] true true [].

Definition el (o : @iobs qview) fl0 rend rst (wv rv0 : list (span * rview)) : Observation :=
  RH (Hop5 (xl o fl0) [(rend, rst)] (false, [])) [(wv, rv0)] ([], []).

Lemma cvw_el o fl0 rend rst wv rv0 c : c <> 0 -> cvw_at (el o fl0 rend rst wv rv0) c = ([], []).
Proof. intros N. destruct c as [|[|c]]; [lia|reflexivity|reflexivity]. Qed.

Lemma crs_el o fl0 rend rst wv rv0 c : c <> 0 -> crs_at (h5 (el o fl0 rend rst wv rv0)) c = (false, []).
Proof. intros N. destruct c as [|[|c]]; [lia|reflexivity|reflexivity]. Qed.

Lemma wf5_el o fl0 rend rst wv rv0 : XObsWF o [] ->
  (forall i m, m < length (inst_at (ig o) i) -> In (0, i) fl0) ->
  (forall a, In a fl0 -> fst a = 0 /\ forall w, iw o = Some w -> snd a < length w) ->
  (forall x s1 s2, In (x, s1) rst -> In (x, s2) rst -> s1 = s2) ->
  WF5 (h5 (el o fl0 rend rst wv rv0)).
Proof.
  intros X Fl Rf Fr. split; [|split; [intros [|c]; [exact Fr|rewrite crs_el by lia; intros y s1 s2 []]|intros y s1 s2 []]].
  split; [intros [|c] o' xs N; [cbn in N; injection N as <- <-; exact X|destruct c; discriminate N]|split; [exact (proj1 up0q_x)|split]].
  - intros _ k L. cbn in L. lia.
  - split; [intros _ [|c] i m L; [right; apply Fl with m; exact L|unfold cinst in L; destruct c; cbn in L; lia]|].
    split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
    split; [intros a I; destruct (Rf a I) as (E & Wl); split; [rewrite E; cbn; lia|intros o' xs w N Ew; rewrite E in N; cbn in N; injection N as <- <-; exact (Wl w Ew)]|].
    split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]].
Qed.

Lemma cons5_el o fl0 rend rst wv rv0 : HCCIxR qok o [] rend rst -> Cons5 qok qok fwd1 (h5 (el o fl0 rend rst wv rv0)).
Proof.
  intros H. split; [intros [|c] o' xs N; [cbn in N; injection N as <- <-; exact H|destruct c; discriminate N]|].
  split; [left; exact (proj2 up0q_x)|].
  split; [intros c i k v v' []|split; [intros _ a m k n []|split; [intros a m s s' []|split; [intros a m m' s []|]]]].
  split; [intros a m m' k n k' n' []|split; [intros _ a m k n []|split; [intros a m s []|intros a m k n sp v []]]].
Qed.

(** [WF] of a local observation, from its client connection. *)
Lemma wf_el o fl0 rend rst wv rv0 : WF5 (h5 (el o fl0 rend rst wv rv0)) -> ConnWF qm rmeth o (wv, rv0) -> EndWF rclose o wv rend ->
  IpOK o -> (forall s st r, In (s, st) rst -> In (s, r) rv0 -> sagree (rs r) st) -> WF (el o fl0 rend rst wv rv0).
Proof.
  intros W C E I S. split; [split; [exact W|split; [cbn; lia|split]]|].
  - intros [|c] o' xs N; [cbn in N; injection N as <- <-; split; [exact C|exact E]|destruct c; discriminate N].
  - split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v []|intros i s r w sp v []]]]]]|intros s a r b []]|].
    split; [intros [|c] o' xs N; [cbn in N; injection N as <- <-; exact I|destruct c; discriminate N]|intros sp E'; discriminate E'].
  - split; [intros [|c] s st r; [exact (S s st r)|rewrite crs_el by lia; intros []]|].
    split; [intros s st r []|intros k n st s r []].
Qed.

Lemma consistent_el o fl0 rend rst wv rv0 : HCCIxR qok o [] rend rst -> (forall s a b, In (s, a) wv -> In (s, b) rv0 -> rokc a b) ->
  Consistent (el o fl0 rend rst wv rv0).
Proof.
  intros H A. split; [split; [exact (cons5_el o fl0 rend rst wv rv0 H)|split; [|split]]|intros c i k v v' []].
  - intros [|c] s a b I J; [exact (A s a b I J)|rewrite cvw_el in I by lia; destruct I].
  - intros s a b [].
  - intros a m k n s s' ra rb [].
Qed.

Lemma complete_el o fl0 rend rst wv rv0 : (exists w, iw o = Some w) -> Views qfull o ->
  (forall s, In (s, None) (ig o) -> exists st, In (s, st) rst) ->
  (forall c' i s, Resolves0 o rend c' i s -> forall j, j < i -> exists s' st, lastr (recs_at c' j) = Some s' /\ In (s', st) rst) ->
  ConnFull rfullc o (wv, rv0) -> (forall s, In (s, None) (ig o) -> exists r, In (s, r) wv /\ lfull r) ->
  Complete (el o fl0 rend rst wv rv0).
Proof.
  intros Kw Vw St Fn Cf Cl. split; [split; [split; [|split; [|split; [|split]]]|split]|split].
  - split; [intros [|c] o' xs N; [cbn in N; injection N as <- <-; split; [exact Kw|exact Vw]|destruct c; discriminate N]|].
    split; [eexists; reflexivity|split; [split; intros y Y; cbn in Y; destruct Y|split; [reflexivity|split; [reflexivity|intros a m k n n' []]]]].
  - intros [|c] o' xs s N I; [cbn in N; injection N as <- <-; exact (St s I)|destruct c; discriminate N].
  - intros s [].
  - intros [|c] o' xs c' i s N R; [cbn in N; injection N as <- <-; exact (Fn c' i s R)|destruct c; discriminate N].
  - intros c' i s (_ & (g & Eg) & _). cbn in Eg. destruct g; discriminate Eg.
  - intros [|c] o' xs N; [cbn in N; injection N as <- <-; exact Cf|destruct c; discriminate N].
  - split; [intros s j []|split; [intros s []|intros i s []]].
  - intros [|c] o' xs s N I; [cbn in N; injection N as <- <-; exact (Cl s I)|destruct c; discriminate N].
  - intros s [].
Qed.

(** ** The 408 race, HS274 and the status controls *)
Definition co_idle (c : list (nat * span)) : @iobs qview := IObs (Some [((0, 4), q fs0 4)]) [] None [((0, 3), None)] c.
Definition w408 (st : nat) : rview := rv st None Final (Len 0) true.
Definition c408 (st : nat) : rview := rv st (Some (B "GET")) Final (Len 0) true.

Lemma co_idle_x c : (c = [(0, (0, 3))] \/ c = [(0, (2, 3))]) -> XObsWF (co_idle c) [].
Proof.
  intros Hc. split; [|constructor].
  split; [intros w E; injection E as <-; split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
  split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
  split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|].
  destruct Hc as [->| ->]; (split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]).
Qed.

Definition ei (c : list (nat * span)) (rst : list (span * nat)) (sw sc : nat) : Observation :=
  el (co_idle c) [] true rst [((0, 3), w408 sw)] [(snd (hd (0, (0, 0)) c), c408 sc)].

Lemma wf_ei c rst sw sc : (c = [(0, (0, 3))] \/ c = [(0, (2, 3))]) -> (rst = [] \/ exists x st, rst = [(x, st)]) ->
  (forall s st r, In (s, st) rst -> In (s, r) [(snd (hd (0, (0, 0)) c), c408 sc)] -> sagree (rs r) st) ->
  WF (ei c rst sw sc).
Proof.
  intros Hc Hr S. apply wf_el; [|split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]]| | |exact S].
  - apply wf5_el; [exact (co_idle_x c Hc)|intros i m L; cbn in L; destruct i; cbn in L; lia|intros a []|apply fun_one; exact Hr].
  - split; [intros s r I; cl; eexists; inn|split; [intros s r I; destruct Hc as [->| ->]; cl; eexists; inn|split]].
    + intros s j r sp v I. cl.
    + intros i s r w sp v I Ew N J. destruct Hc as [->| ->]; cl; intros p p' E F; cbn in E, F; congruence.
  - intros s a r b I J E. cl; (split; [intros _; split; reflexivity|intros _; reflexivity]).
  - intros sp E. discriminate E.
Qed.

Lemma idle_strip : HCCIx qok (strip (co_idle [(0, (0, 3))]) []) [].
Proof.
  apply hccix_nil. exists [((0, 4), q fs0 4, [])]. split; [split; [intros [|j] [|k]; cbn; lia|intros [|k]; cbn; lia]|split].
  - split; [intros w E; injection E as <-; split; reflexivity|split; [intros i N; exfalso; apply N; reflexivity|intros i k s []]].
  - split; [intros j sp v N; destruct j; discriminate|split; [intros sp E; discriminate E|intros [|[|j]]; reflexivity]].
Qed.

Lemma idle_resolves : Resolves0 (co_idle [(0, (0, 3))]) true [] 0 (0, 3).
Proof.
  split; [reflexivity|split; [exists []; reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
  split; [intros w E; injection E as <-; cbn; lia|split; [reflexivity|intros j L; lia]].
Qed.

Lemma idle_hccixr rst : (forall st, In ((0, 3), st) rst -> st = 408) -> HCCIxR qok (co_idle [(0, (0, 3))]) [] true rst.
Proof.
  intros S. right. exists [], 0, (0, 3). split; [exact idle_resolves|split; [exact idle_strip|split; [exact S|intros j ? ? L; lia]]].
Qed.

Lemma idle_agree sw sc : sw = sc -> forall s a b, In (s, a) [((0, 3), w408 sw)] -> In (s, b) [((0, 3), c408 sc)] -> rokc a b.
Proof. intros <- s a b I J. cl. repeat split; intros p p' E F; cbn in E, F; congruence. Qed.

Theorem n_idle : Safe (ei [(0, (0, 3))] [((0, 3), 408)] 408 408).
Proof.
  split; [apply wf_ei; [left; reflexivity|right; eexists _, _; reflexivity|intros s st r I J; cl; intros p E; cbn in E; congruence]|split].
  - apply complete_el; [eexists; reflexivity|split; [intros y Y; cl; subst; apply q_full|intros y []]| | | |].
    + intros s I. cl. exists 408. left. reflexivity.
    + intros c' i s (_ & _ & _ & Ei & _) j L. cbn in Ei. lia.
    + split; [intros s j I; cl|split; [intros s I; cl; eexists; inn|intros i s I; cl; eexists; split; [inn|apply rv_full]]].
    + intros s I. cl. eexists. split; [inn|repeat split; discriminate].
  - apply consistent_el; [apply idle_hccixr; intros st [E|[]]; injection E as <-; reflexivity|apply idle_agree; reflexivity].
Qed.

Lemma lax_not rst : ~ HCCIxR qok (co_idle [(0, (2, 3))]) [] true rst.
Proof.
  intros [X|(c & i & s & (_ & (g & Eg) & Ec & _) & _)].
  - destruct X as (H & _ & (_ & Cw & _) & (_ & _ & Cr) & _).
    specialize (Cr 0). destruct (Cw 0 ltac:(cbn; discriminate)) as (_ & P). cbn in Cr. rewrite <- Cr in P. discriminate P.
  - cbn in Eg, Ec. apply app_single_inv in Eg as (_ & Eg). apply app_single_inv in Ec as (_ & Ec).
    injection Eg as Es. subst s. injection Ec as _ E. discriminate E.
Qed.

Theorem v_hs274 : Viol (ei [(0, (2, 3))] [((0, 3), 408)] 408 408).
Proof.
  apply viol_of_cons5; [apply wf_ei; [right; reflexivity|right; eexists _, _; reflexivity|intros s st r I J; cl]|].
  intros (Cc & _). exact (lax_not _ (Cc 0 _ _ eq_refl)).
Qed.

Theorem g_status : Gap (ei [(0, (0, 3))] [] 408 408).
Proof.
  split; [apply wf_ei; [left; reflexivity|left; reflexivity|intros s st r []]|split].
  - intros (((_ & St & _) & _) & _). destruct (St 0 _ _ (0, 3) eq_refl ltac:(inn)) as (st & []).
  - apply consistent_el; [apply idle_hccixr; intros st []|apply idle_agree; reflexivity].
Qed.

Theorem i_status : Ill (ei [(0, (0, 3))] [((0, 3), 408)] 408 200).
Proof.
  intros (_ & S & _). specialize (S 0 (0, 3) 408 (c408 200) ltac:(inn) ltac:(inn) 200 eq_refl). discriminate S.
Qed.

Theorem v_status : Viol (ei [(0, (0, 3))] [] 408 200).
Proof.
  split; [apply wf_ei; [left; reflexivity|left; reflexivity|intros s st r []]|].
  intros ((_ & A & _) & _). specialize (A 0 (0, 3) (w408 408) (c408 200) ltac:(inn) ltac:(inn)) as (R & _).
  specialize (R _ _ eq_refl eq_refl). discriminate R.
Qed.

(** ** Relayed observations *)
Lemma statwf_bare (e : Observation) : crs (h5 e) = [] -> snd (urs (h5 e)) = [] ->
  (forall k n st s r, In ((k, n), st) (ust (hx e)) -> nth_error (uinst (hx e) k) n = Some s -> In (s, r) (snd (uvw e)) -> sagree (rs r) st) ->
  StatWF e.
Proof.
  intros C U S. split; [intros c s st r I; unfold crs_at in I; rewrite C in I; destruct c; destruct I|split; [intros s st r I; rewrite U in I; destruct I|exact S]].
Qed.

Lemma connlevel_noconn (e : Observation) : NoConn (hx e) -> ConnLevelFull e.
Proof. intros (Nc & Nu). split; [intros c o xs s N I; destruct (Nc c o xs s N I)|intros s I; destruct (Nu s I)]. Qed.

(** Lawful field handling: the proxy drops the option named by
    Connection and keeps the end-to-end fields. *)
Theorem n_fields : Safe (RInteg5.ei (B "1") r200).
Proof.
  apply safe_of_safev; [exact i_safe|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]|apply connlevel_noconn; apply noconn_xi|reflexivity].
Qed.

Lemma wf_ei5 x rc : rmeth rc = Some (B "GET") -> rclose rc = Some false -> WF (RInteg5.ei x rc).
Proof. intros M C. split; [exact (wfv_ei x rc M C)|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]]. Qed.

(** An end-to-end field changed on the way. *)
Theorem v_value : Viol (RInteg5.ei (B "2") r200).
Proof.
  apply (viol_unowned _ 0 0 0 qa (qb (B "2")) (wf_ei5 (B "2") r200 eq_refl eq_refl)); [inn|reflexivity|reflexivity| |intros []].
  intros (_ & _ & K & _). specialize (K _ _ eq_refl eq_refl (B "x-a") ltac:(vm_compute; reflexivity)). vm_compute in K. discriminate K.
Qed.

(** The proxy relays the origin's 200 as a 204: the two components'
    views of one response disagree. *)
Theorem v_relay_status : Viol (RInteg5.ei (B "1") r204).
Proof.
  split; [exact (wf_ei5 (B "1") r204 eq_refl eq_refl)|intros ((_ & _ & _ & R) & _)].
  specialize (R (0, 0) 0 0 0 (0, 5) (0, 5) r200 r204 ltac:(inn) eq_refl eq_refl ltac:(inn) ltac:(inn)) as (S & _).
  specialize (S _ _ eq_refl eq_refl). discriminate S.
Qed.

(** ** F178: the proxy expects a 100 itself

    The client sends a GET with no Expect; the proxy forwards it with
    [Expect: 100-continue] ([pexp] = [[0]]), the origin answers 100 then
    200, the proxy relays only the 200. *)
Definition qc0 : qview := q fs0 4.
Definition fsx : list field := fs0 ++ [(B "Expect", B "100-continue")].
Definition qx : qview := q fsx 4.

Definition oc1 : @iobs qview := IObs (Some [((0, 4), qc0)]) [((0, 4), qc0)] None [((0, 5), Some 0)] [(0, (0, 5))].
Definition ou2 : @iobs qview := IObs (Some [((0, 4), qx)]) [((0, 4), qx)] None [((0, 2), Some 0); ((2, 6), Some 0)] [(0, (0, 2)); (0, (2, 6))].

Lemma ou2_x : XObsWF ou2 [] /\ HCCIx qok ou2 [].
Proof.
  destruct (RHccIEx.safe_by qok ou2 [((0, 4), qx)] eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply qok_refl) ltac:(intros [|i] L; cbn in L; [split; [reflexivity|intros; reflexivity]|lia])) as (W & _ & S).
  split; [split; [exact W|constructor]|apply hccix_nil; exact S].
Qed.

Definition xo (px : list nat) : @hop4 qview := Hop4 [(oc1, [])] ou2 [] fq1 [] [((0, 0), 0, (0, 1))] [] px ust100 true true [].

Lemma adds_x : AddsExpect qc0 qx.
Proof. exists fs0, fsx. split; [reflexivity|split; [reflexivity|split; vm_compute; reflexivity]]. Qed.

Lemma fwd_same fs : qfwd (q fs 4) (q fs 4).
Proof.
  split; [intros p p' E F; cbn in E, F; congruence|split; [intros p p' E F; cbn in E, F; congruence|split; [|split]]].
  - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. intros n _. apply SNField.fkeep_eq. reflexivity.
  - intros p p' E F. cbn in E, F. congruence.
  - intros a b E F. cbn in E, F. injection E as <-. injection F as <-. intros n _. apply SNField.fkeep_eq. reflexivity.
Qed.

Lemma fwd1_x : fwd1 qc0 qx.
Proof. right. split; [exact adds_x|]. assert (E : dropx qx = q fs0 4) by (vm_compute; reflexivity). rewrite E. apply fwd_same. Qed.

Lemma not_qfwd_x : ~ qfwd qc0 qx.
Proof.
  intros (_ & _ & K & _). specialize (K _ _ eq_refl eq_refl (B "expect") ltac:(vm_compute; reflexivity)).
  vm_compute in K. destruct K as [K _]. discriminate K.
Qed.

Lemma wf_xo px : (px = [] \/ px = [0]) -> WF4 (xo px).
Proof.
  intros Hp. split; [conn1 ltac:(exact (proj1 (one_x qc0)))|split; [exact (proj1 ou2_x)|split]].
  - intros _ k L. cbn in L. destruct k; [|lia]. right. exists (0, 0). left. reflexivity.
  - split; [cinstt; left; eexists; inn|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k I; destruct Hp as [->| ->]; inl2; refk|]].
    split; [intros k n st I; inl2; unfold uinst; cbn; lia|split; [intros y s1 s2 I J; inl2; congruence|intros a []]].
Qed.

Lemma complete_xo px : Complete4 qfull (xo px).
Proof.
  split; [conn1 ltac:(split; [eexists; reflexivity|views])|split; [eexists; reflexivity|split; [views|split; [reflexivity|split; [reflexivity|]]]]].
  intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|[|n']]; try lia; [right; exists 100; inn|left; eexists; inn].
Qed.

Lemma cons_xo : Cons4 qok qok fwd1 (xo [0]).
Proof.
  split; [conn1 ltac:(exact (proj2 (one_x qc0)))|split; [exact (proj2 ou2_x)|]].
  split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; exact fwd1_x|].
  split; [intros _ a m k n I; inl2; inn|].
  split; [intros a m s s' I J; inl2; congruence|].
  split; [intros a m m' s I J; inl2; congruence|].
  split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
  split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|[|n']]; try lia;
    [right; split; [left; reflexivity|intros st S; inl2; reflexivity]|left; eexists; inn]|].
  split; [intros a m s I J; inl2|].
  intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.

Lemma noconn_xo px : NoConn (xo px).
Proof.
  split; [intros c o xs s N I; destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]; inl2|intros s I; inl2].
Qed.

Definition r100 : rview := RV (Some 100) (Some (B "GET")) (Some Interim) (Some NoBody) (Some false).
Definition uv2 (r : rview) : list (span * rview) := [((0, 2), r); ((2, 6), r200)].

Definition eo (px : list nat) (r : rview) : Observation :=
  RH (lift (xo px)) [([((0, 5), r200)], [((0, 5), r200)])] (uv2 r, uv2 r).

Lemma wfv_eo px r : (px = [] \/ px = [0]) -> rmeth r = Some (B "GET") -> rclose r = Some false -> WFV qm rmeth rclose (eo px r).
Proof.
  intros Hp Mr Cr. split; [apply lift_wf; apply wf_xo; exact Hp|split; [cbn; lia|split]].
  - intros [|c0] o xs N; [cbn in N; injection N as <- <-; apply (cwf1 oc1 qc0); reflexivity|destruct c0; discriminate N].
  - split; [split|split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; intros sp E; discriminate E|destruct c0; discriminate N]|intros sp E; discriminate E]].
    + split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]].
      split; [intros s r' I; cl; eexists; inn|split; [intros s r' I; cl; eexists; inn|split]].
      * intros s j r' sp v' I N J. cl; intros p p' E F; cbn in E, F; congruence.
      * intros i s r' w sp v' I Ew N J. cl; intros p p' E F; cbn in E, F; congruence.
    + intros s a r' b I J E. cl; (split; [intros Hb; subst; congruence|intros (F & _); discriminate F]).
Qed.

Lemma statwf_eo px r : rs r = Some 100 -> StatWF (eo px r).
Proof.
  intros Sr. apply statwf_bare; [reflexivity|reflexivity|]. intros k n st s r' I N J. cl; intros p E; cbn in E; congruence.
Qed.

Theorem n_own100 : Safe (eo [0] r100).
Proof.
  assert (Fr : rfullc r200) by (repeat split; discriminate). assert (F1 : rfullc r100) by (repeat split; discriminate).
  split; [split; [apply wfv_eo; [right; reflexivity|reflexivity|reflexivity]|apply statwf_eo; reflexivity]|split; [split|split]].
  - split; [apply (lift_complete qfull _ (noconn_xo _)); apply complete_xo|split].
    + intros [|c0] o xs N; [cbn in N; injection N as <- <-|destruct c0; discriminate N].
      split; [intros s j I; cl; eexists; split; [inn|exact Fr]|split; [intros s I; cl|intros i s I; cl; eexists; split; [inn|exact Fr]]].
    + split; [intros s j I; cl; (eexists; split; [inn|assumption])|split; [intros s I; cl|intros i s I; cl; (eexists; split; [inn|assumption])]].
  - apply connlevel_noconn. apply noconn_xo.
  - split; [apply (proj2 (lift_cons qok qok fwd1 _ (noconn_xo _))); exact cons_xo|split; [|split]].
    + intros [|[|c0]] s a b I J; [cl; apply rokc_refl|destruct I|destruct I].
    + intros s a b I J. cl; apply rokc_refl.
    + intros a m k n s s' ra rb I K M Ia Ib. cl; apply rfwdc_refl.
  - intros c i k v v' I Ec Ep. cl. split; [intros _; left; reflexivity|intros _; exact adds_x].
Qed.

(** The same Expect added without the proxy's own decision. *)
Theorem v_expect_unowned : Viol (eo [] r100).
Proof.
  apply (viol_unowned _ 0 0 0 qc0 qx); [split; [apply wfv_eo; [left; reflexivity|reflexivity|reflexivity]|apply statwf_eo; reflexivity]|inn|reflexivity|reflexivity|exact not_qfwd_x|intros []].
Qed.

(** The proxy records the origin's 200 as a 100 (F176). *)
Theorem i_ust : Ill (eo [0] r200).
Proof. apply (stat_ill_up _ 0 0 100 (0, 2) r200 200); [inn|reflexivity|inn|reflexivity|discriminate]. Qed.

(** ** One request answered by the proxy itself *)
Definition o1 (v v' : qview) : @iobs qview := IObs (Some [((0, 4), v)]) [((0, 4), v')] None [((0, 5), Some 0)] [(0, (0, 5))].
Definition e1 (v v' : qview) : Observation := el (o1 v v') [(0, 0)] false [] [((0, 5), r200)] [((0, 5), r200)].

Lemma o1_wf v v' : XObsWF (o1 v v') [].
Proof. split; [RHccIEx.obswf|constructor]. Qed.

Lemma wf_e1 v v' : qm v = Some (B "GET") -> qm v' = Some (B "GET") -> WF (e1 v v').
Proof.
  intros M0 M. apply wf_el; [|split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]]| | |intros s st r []].
  - apply wf5_el; [apply o1_wf|intros [|i] m L; cbn in L; [left; reflexivity|lia]|intros a [E|[]]; subst a; split; [reflexivity|intros w E; injection E as <-; cbn; lia]|intros x s1 s2 []].
  - split; [intros s r I; cl; eexists; inn|split; [intros s r I; cl; eexists; inn|split]].
    + intros s j r sp v0 I N J. cl. intros p p' E F. cbn in E. congruence.
    + intros i s r w sp v0 I Ew N J. cl. intros p p' E F. cbn in E, F. congruence.
  - intros s a r b I J E. cl; (split; [intros Hb; subst; discriminate|intros (F & _); discriminate F]).
  - intros sp E. discriminate E.
Qed.

Lemma cons_e1 v : Consistent (e1 v v).
Proof. apply consistent_el; [left; exact (proj2 (one_x v))|intros s a b I J; cl; apply rokc_refl]. Qed.

Lemma complete_e1 v : qfull v -> Complete (e1 v v).
Proof.
  intros F. apply complete_el; [eexists; reflexivity|split; intros y Y; cl; subst; exact F|intros s I; cl| |split|intros s I; cl].
  - intros c' i s (R & _). discriminate R.
  - intros s j I. cl. eexists. split; [inn|apply rv_full].
  - split; [intros s I; cl|intros i s I; cl; eexists; split; [inn|apply rv_full]].
Qed.

Lemma n_e1 v : qm v = Some (B "GET") -> qfull v -> Safe (e1 v v).
Proof. intros M F. split; [exact (wf_e1 v v M M)|split; [exact (complete_e1 v F)|exact (cons_e1 v)]]. Qed.

(** ** PH-24: the message role (F177)

    The writer's request content starts at octet 2 of the request, the
    reader takes it to start at 3: one interval, two roles. *)
Theorem n_ph24 : Safe (e1 (q fs0 2) (q fs0 2)).
Proof. apply n_e1; [reflexivity|apply q_full]. Qed.

Theorem v_ph24 : Viol (e1 (q fs0 2) (q fs0 3)).
Proof.
  apply (client_viol _ 0 (o1 (q fs0 2) (q fs0 3)) []); [apply wf_e1; reflexivity|reflexivity|intros s [E|[]]; discriminate E|].
  intros X. apply hccix_nil in X. revert X. eapply RHccIEx.sem_not_hcci; [reflexivity|reflexivity|].
  intros (_ & _ & _ & _ & _ & Q). specialize (Q _ _ eq_refl eq_refl). discriminate Q.
Qed.

(** ** F179: a target whose identity cannot be determined

    Two Host fields: the class is observed, the identity is not
    ([SNTarget.TNoAuth]).  With no other conflict the observation is a
    gap, not safe. *)
Definition tn : tview := tview_of SNTarget.cxh (B "GET", B "/x", [(B "Host", B "a"); (B "Host", B "b")], []).
Definition qn : qview := QV (Some (B "GET")) (Some tn) (Some fs0) (Some []) (Some []) (Some 4).

Theorem g_target : Gap (e1 qn qn).
Proof.
  split; [apply wf_e1; reflexivity|split; [|exact (cons_e1 qn)]].
  intros ((((V & _) & _) & _) & _). destruct (V 0 _ _ eq_refl) as (_ & Vw & _).
  apply (undetermined qn tn); [reflexivity|vm_compute; reflexivity|exact (Vw ((0, 4), qn) ltac:(left; reflexivity))].
Qed.

Theorem g_target_class : SNTarget.tclass_of SNTarget.cxh (B "GET", B "/x", [(B "Host", B "a"); (B "Host", B "b")], []) = SNTarget.TNoAuth.
Proof. vm_compute. reflexivity. Qed.

(** ** PH-39: the cross-group read on [HCCv1] *)
Definition w24q : list (span * qview) := [((0, 2), q fs0 2); ((2, 4), q fs0 2)].
Definition o39q : @iobs qview := IObs (Some w24q) w24q None RHop3Ex.gh [(0, (0, 7))].
Definition e39 : Observation := el o39q [(0, 0); (0, 1)] false [] [] [].

Lemma not_39 : ~ HCCIx qok o39q [].
Proof. intros X. apply hccix_nil in X. revert X. RHccIEx.mismatch 0. Qed.

Theorem v_ph39 : Viol e39.
Proof.
  apply (client_viol _ 0 o39q []); [|reflexivity|intros s [E|[E|[]]]; discriminate E|exact not_39].
  apply wf_el; [| |intros s a r b I []|intros sp E; discriminate E|intros s st r []].
  - apply wf5_el; [split; [RHccIEx.obswf|constructor]|intros [|[|i]] m L; cbn in L; [left; reflexivity|right; left; reflexivity|lia]| |intros x s1 s2 []].
    intros a [E|[E|[]]]; subst a; (split; [reflexivity|intros w E; injection E as <-; cbn; lia]).
  - split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]].
Qed.

(** ** PH-23 and PH-01 on [HCCv1]: inhabited *)
Definition qa4 : qview := q fs0 4.
Definition up23q : @iobs qview :=
  IObs (Some [((0, 8), qa4); ((8, 12), qa4)]) [((0, 4), qa4); ((4, 8), qa4); ((8, 12), qa4)] None
    [((0, 5), Some 0); ((5, 10), Some 1); ((10, 15), Some 2)] [(0, (0, 5)); (1, (5, 10))].
Definition up01q : @iobs qview := IObs (Some [((0, 4), qa4); ((4, 6), qa4)]) [((0, 2), qa4); ((2, 6), qa4)] None [] [].

Definition eu (u : @iobs qview) : Observation := RH (lift (Hop4 [] u [] [] [] [] [] [] [] false false [])) [] ([], []).

Lemma wf_eu u : XObsWF u [] -> ip u = None -> WF (eu u).
Proof.
  intros X P. split; [split; [apply lift_wf|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]].
  - split; [intros c o xs N; destruct c; discriminate N|split; [exact X|]].
    split; [intros E; discriminate E|split; [intros E; discriminate E|]].
    split; [intros a k []|split; [intros k []|split; [intros a m k n []|]]].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
  - intros c o xs N. destruct c; discriminate N.
  - split; [split; [split; [intros s a b []|split; [intros s a b []|split; [intros s r []|split; [intros s r []|split; [intros s j r sp v I N []|intros i s r w sp v I Ew N []]]]]]|intros s a r b I []]|].
    split; [intros c o xs N; destruct c; discriminate N|intros sp E; cbn in E; rewrite P in E; discriminate E].
Qed.

Theorem v_ph23 : Viol (eu up23q).
Proof.
  apply (ph23 _ RHist5.x23); [apply wf_eu; [split; [RHccIEx.obswf|constructor]|reflexivity]|split; [eexists; split; reflexivity|reflexivity]|].
  exists 0, 0, 1. vm_compute. lia.
Qed.

Theorem v_ph01 : Viol (eu up01q).
Proof.
  apply (ph01 _ RHist5.x01); [apply wf_eu; [split; [RHccIEx.obswf|constructor]|reflexivity]|split; [eexists; split; reflexivity|reflexivity]|].
  exists 1, 0. cbn. lia.
Qed.

(** ** Normal pipelined requests

    The client pipelines two GETs on one connection; the proxy forwards
    them on one upstream connection in order and relays the two 200s. *)
Definition w2q : list (span * qview) := [((0, 4), qa4); ((4, 8), qa4)].
Definition op : @iobs qview := IObs (Some w2q) w2q None [((0, 5), Some 0); ((5, 10), Some 1)] [(0, (0, 5)); (1, (5, 10))].
Definition xp : @hop4 qview := Hop4 [(op, [])] op [] [((0, 0), 0); ((0, 1), 1)] [] [((0, 0), 0, (0, 0)); ((0, 1), 0, (1, 0))] [] [] [] true true [].
Definition vv : list (span * rview) := [((0, 5), r200); ((5, 10), r200)].
Definition ep : Observation := RH (lift xp) [(vv, vv)] (vv, vv).

Lemma op_x : XObsWF op [] /\ HCCIx qok op [].
Proof.
  destruct (RHccIEx.safe_by qok op w2q eq_refl ltac:(RHccIEx.obswf) ltac:(RHccIEx.knownt) ltac:(RHccIEx.alignt)
    ltac:(RHccIEx.semt; apply qok_refl) ltac:(intros [|[|i]] L; cbn in L; try lia; (split; [reflexivity|intros; reflexivity]))) as (W & _ & S).
  split; [split; [exact W|constructor]|apply hccix_nil; exact S].
Qed.

Lemma wf_xp : WF4 xp.
Proof.
  split; [conn1 ltac:(exact (proj1 op_x))|split; [exact (proj1 op_x)|split]].
  - intros _ k L. cbn in L. destruct k as [|[|k]]; [right; exists (0, 0); inn|right; exists (0, 1); inn|lia].
  - split; [intros _ c i m L; unfold cinst in L; destruct c as [|c]; [|destruct c; cbn in L; lia];
      destruct i as [|[|i]]; cbn in L; [| |lia]; (destruct m as [|m]; [left; eexists; inn|cbn in L; lia])|].
    split; [intros a k I; inl2; (split; [refa|refk])|].
    split; [intros k []|].
    split; [intros a m k n I; inl2; (split; [refa|split; [unfold cinst; cbn; lia|unfold uinst; cbn; lia]])|].
    split; [intros a []|split; [intros k []|split; [intros k n st []|split; [intros y s1 s2 []|intros a []]]]].
Qed.

Lemma cons_xp : Cons4 qok qok fwd1 xp.
Proof.
  split; [conn1 ltac:(exact (proj2 op_x))|split; [exact (proj2 op_x)|]].
  split; [intros c i k v v' I Ec Ep; inl2; injection Ec as <-; injection Ep as <-; left; apply fwd_same|].
  split; [intros _ a m k n I; inl2; inn|].
  split; [intros a m s s' I J; inl2; congruence|].
  split; [intros a m m' s I J; inl2; congruence|].
  split; [intros a m m' k n k' n' I J Lm; inl2; lia|].
  split; [intros _ a m k n I n' L _; inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn|].
  split; [intros a m s I J; inl2|].
  intros a m k n sp v I N. inl2; injection N as <- <-; left; eexists; reflexivity.
Qed.

Lemma noconn_xp : NoConn xp.
Proof.
  split; [intros c o xs s N I; destruct c as [|c]; cbn in N; [injection N as <- <-|destruct c; discriminate N]; inl2|intros s I; inl2].
Qed.

Lemma vv_wf : ConnWF qm rmeth op (vv, vv) /\ EndWF rclose op vv false.
Proof.
  split; [split; [intros s a b I J; cl; reflexivity|split; [intros s a b I J; cl; reflexivity|]]|].
  - split; [intros s r I; cl; (eexists; inn)|split; [intros s r I; cl; (eexists; inn)|split]].
    + intros s j r sp v I N J. cl; (intros p p' E F; cbn in *; congruence).
    + intros i s r w sp v I Ew N J. cl; (intros p p' E F; cbn in *; congruence).
  - intros s a r b I J E. cl; (split; [intros Hb; subst; discriminate|intros (F & _); discriminate F]).
Qed.

Lemma vv_full : ConnFull rfullc op (vv, vv).
Proof.
  split; [intros s j I; cl; (eexists; split; [inn|apply rv_full])|split; [intros s I; cl|intros i s I; cl; (eexists; split; [inn|apply rv_full])]].
Qed.

Theorem n_pipeline : Safe ep.
Proof.
  split; [split; [split; [apply lift_wf; exact wf_xp|split; [cbn; lia|split]]|apply statwf_bare; [reflexivity|reflexivity|intros k n st s r []]]|split; [split|split]].
  - intros [|c0] o xs N; [cbn in N; injection N as <- <-; exact vv_wf|destruct c0; discriminate N].
  - split; [exact vv_wf|split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; intros sp E; discriminate E|destruct c0; discriminate N]|intros sp E; discriminate E]].
  - split; [apply (lift_complete qfull _ noconn_xp)|split; [intros [|c0] o xs N; [cbn in N; injection N as <- <-; exact vv_full|destruct c0; discriminate N]|exact vv_full]].
    split; [conn1 ltac:(split; [eexists; reflexivity|views])|split; [eexists; reflexivity|split; [views|split; [reflexivity|split; [reflexivity|]]]]].
    intros a m k n n' I L. inl2; unfold uinst in L; cbn in L; destruct n' as [|n']; try lia; left; eexists; inn.
  - apply connlevel_noconn. exact noconn_xp.
  - split; [apply (proj2 (lift_cons qok qok fwd1 _ noconn_xp)); exact cons_xp|split; [|split]].
    + intros [|[|c0]] s a b I J; [cl; apply rokc_refl|destruct I|destruct I].
    + intros s a b I J. cl; apply rokc_refl.
    + intros a m k n s s' ra rb I K M Ia Ib. cl; apply rfwdc_refl.
  - intros c i k v v' I Ec Ep. cl; (split; [intros N; exfalso; apply N; apply fwd_same|intros []]).
Qed.
