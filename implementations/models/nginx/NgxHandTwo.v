(** * DELTA-O96 (file NgxHandTwo): a response in two pieces, for both origins

    An execution of each of the roles [NgxFileRole.file_role] and
    [NgxReturn.return_role] in which making and writing take turns, so that the
    steps of [NgxHand] are not about nothing: a 200 is chosen, its head is handed
    on and written whole; only then is the body handed on, and written.

    - [files_take_turns], [return_takes_turns].  In the first state the head is
      written, nothing waits, and more is to come: no state of [NgxServe] or
      [NgxFileRun] is like this ([NgxOrigin.origin_whole] says why).  In the
      second the whole text is written.  Both are [planned].

    The request and the response are chosen; no program was run.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Origin.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Service.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxNormal NgxServe NgxFile NgxFileRun NgxFileTwo NgxHand NgxFileRole NgxFileRoleTwo NgxReturn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition head_200 : bytes := Eval vm_compute in resp_head r_200.
Lemma head_body : head_200 ++ hello = resp_text s_GET r_200. Proof. vm_compute. reflexivity. Qed.
(** Written so far: the head.  Nothing waits, and the response is open. *)
Definition Between (s : st) : Prop := s_wire s = resp_head r_200 /\ waits s = [] /\ exists o, s_cur s = Some o /\ o_sent o = true /\ o_more o = true.
Definition Complete (s : st) : Prop := s_wire s = resp_text s_GET r_200 /\ waits s = [] /\ exists o, s_cur s = Some o /\ o_sent o = true /\ o_more o = false.

Lemma head_some : head_200 <> []. Proof. discriminate. Qed.
Section TURNS.
Variables (W : Type) (old : role_of W -> role_of W -> Prop) (picks : obj -> bytes -> resp -> W -> mode -> Prop).
Hypothesis Quiet : forall s s' L, side cdf s s' -> s_resp s' = s_resp s -> k_call (s_ctl s') = k_call (s_ctl s) -> old (Role s Live L) (Role s' Live L).
Variables (w : list Z) (s1 m0 : cst) (e : W) (z0 : bytes).
Hypotheses (Wh : whole s1) (Mt : Meth s1 s_GET) (Pk : forall o, o_c o = s1 -> o_keep o = true -> picks o s_GET r_200 e Live) (At : planned W old picks (Role (ready w s1 m0 false [] [] []) Live []) z0).
Theorem take_turns : exists s s', Between s /\ Complete s' /\ planned W old picks (Role s Live [e]) hello /\ planned W old picks (Role s' Live [e]) [].
Proof.
  set (mk := fun sn rest mo out wi E => N (Some (Obj s1 true false sn rest mo true (start_in [] w fresh0) (Some m0) w)) None out false w wi false k_ready [Life (start_in [] w fresh0) m0 s1 w w] E []).
  assert (Sends : forall x mo E wi, x <> [] -> side cdf (mk true [] mo x wi E) (mk true [] mo [] (wi ++ x) E)).
  { intros x mo E wi Nx. pose proof (NSend cdf (Obj s1 true false true [] mo true (start_in [] w fresh0) (Some m0) w) None x [] w wi false k_ready [Life (start_in [] w fresh0) m0 s1 w w] E [] Nx) as S. rewrite app_nil_r in S. exact S. }
  (* the head *)
  assert (P1 : planned W old picks (Role (mk true [] true head_200 [] [OutEv 0 true head_200 Open]) Live [e]) hello).
  { pose proof (NAnswer head_200 [] true s1 false true (start_in [] w fresh0) (Some m0) w None [] w [] false k_ready [Life (start_in [] w fresh0) m0 s1 w w] [] [] head_some) as A. cbv zeta in A. rewrite app_nil_r in A.
    assert (Ok : resp_ok r_200) by (split; try reflexivity; [cbn; lia|discriminate]). assert (Co : counted r_200) by (vm_compute; reflexivity).
    refine (PlOpen _ _ _ _ _ [] _ _ _ s_GET r_200 _ _ _ z0 At A _ (Pk _ _ _) _ _); [split; [reflexivity|reflexivity|exact Mt|intros _; exact Wh|exact Ok|exact Co]|reflexivity|reflexivity|exists []; vm_compute; reflexivity|exact head_body]. }
  assert (P2 : planned W old picks (Role (mk true [] true [] head_200 [OutEv 0 true head_200 Open]) Live [e]) hello) by exact (PlOld _ _ _ _ _ _ P1 (Quiet _ _ _ (Sends head_200 true _ [] head_some) eq_refl eq_refl)).
  (* the body, and its end *)
  set (E2 := [OutEv 0 true (head_200 ++ hello) Whole]).
  assert (P3 : planned W old picks (Role (mk true hello false [] head_200 E2) Live [e]) []).
  { refine (PlMore _ _ _ _ _ _ _ hello false [] _ (MoreGives hello false s1 false [] true (start_in [] w fresh0) (Some m0) w None [] w head_200 false k_ready [Life (start_in [] w fresh0) m0 s1 w w] [] [] 0 head_200 (or_intror eq_refl)) _ (fun _ => eq_refl)); [|discriminate]. exact P2. }
  assert (P4 : planned W old picks (Role (mk true [] false hello head_200 E2) Live [e]) []).
  { refine (PlOld _ _ _ _ _ _ P3 (Quiet _ _ _ _ _ _)); [|reflexivity|reflexivity]. pose proof (NPass cdf s1 true false true hello [] false true (start_in [] w fresh0) (Some m0) w None [] w head_200 false k_ready [Life (start_in [] w fresh0) m0 s1 w w] E2 [] ltac:(discriminate)) as S. exact S. }
  pose proof (PlOld _ _ _ _ _ _ P4 (Quiet _ _ _ (Sends hello false _ head_200 ltac:(discriminate)) eq_refl eq_refl)) as P5.
  do 2 eexists. split; [|split; [|split; [exact P2|exact P5]]].
  - split; [vm_compute; reflexivity|]. split; [reflexivity|]. eexists. split; [reflexivity|split; reflexivity].
  - split; [exact head_body|]. split; [reflexivity|]. eexists. split; [reflexivity|split; reflexivity].
Qed.
End TURNS.

(** ** The server that serves files *)
Local Abbreviation the_role := (file_role cdf no_date a_page a_tag).
Theorem files_take_turns : exists s s', Between s /\ Complete s' /\ or_run the_role (NgxHand.Role s Live [NgxFileRoleTwo.entry ask_plain r_200]) /\ or_run the_role (NgxHand.Role s' Live [NgxFileRoleTwo.entry ask_plain r_200]).
Proof.
  destruct (to_ready _ _ plain_bare) as (s1 & m0 & Wh & A & R). destruct (whole_planned _ _ _ _ _ (early_role _ R eq_refl)) as (z0 & P).
  destruct (take_turns why (whole_step cdf no_date a_page a_tag) (file_picks no_date a_page a_tag)) with (w := g_plain) (s1 := s1) (m0 := m0) (e := NgxFileRoleTwo.entry ask_plain r_200) (z0 := z0) as (s & s' & B & C & P1 & P2); auto.
  - intros a b L S E K. apply RsQuiet; [|exact E]. apply FGo; [exact (side_serves _ _ _ S E K)|]. intros o x _ _ Q. rewrite E in Q. destruct (no_add _ _ Q).
  - exact (proj1 (as_meth _ _ _ A)).
  - intros o Eo K. assert (Re : Renders (reply no_date a_page [] a_mark a_tag ask_plain the_world) r_200) by (split; [vm_compute; reflexivity|vm_compute; repeat constructor|vm_compute; reflexivity]).
    assert (M : mode_by (m_cut (reply no_date a_page [] a_mark a_tag ask_plain the_world)) = Live) by (vm_compute; reflexivity). rewrite <- M. apply PkReply; [now rewrite K| |rewrite Eo; exact A|vm_compute; discriminate|reflexivity|exact Re].
    destruct Wh as (v & p & u & Wh). unfold Fits_error. rewrite Eo, Wh. exact Logic.I.
  - exists s, s'. split; [exact B|]. split; [exact C|]. split; [exact (proj1 (planned_whole _ _ _ _ _ _ P1))|exact (proj1 (planned_whole _ _ _ _ _ _ P2))].
Qed.

(** ** The server with "return 200" *)
(** Up to the answer the two configurations do the same. *)
Lemma early_return a : frun cdf no_date a_page a_tag a -> snd a = Live -> s_resp (fst a) = [] -> run_in Returns cdf (fst a).
Proof.
  induction 1 as [|a b _ IH S]; intros Lv E; [constructor|]. destruct S as [s s' V _|? ? ? ? V _ _ Q|s s' o h b m r A|? ? _ _ _|? ? ? _ _ _|? ? N _]; cbn [fst snd] in *; try discriminate Lv; [|destruct A; subst a; cbn [s_resp] in E; destruct (app_cons_not_nil _ _ _ (eq_sym E))|contradiction].
  destruct (made_at _ _ _ (proj1 V)) as [Q|(x & Q & _)]; [|rewrite Q in E; destruct (app_cons_not_nil _ _ _ (eq_sym E))]. refine (SvRS _ _ _ _ (IH eq_refl ltac:(congruence)) (conj (proj1 V) _)). split; [exact (sv_call _ _ _ (proj2 V))|intros o x _ _ E1|intros x E1]; rewrite Q in E1; destruct (no_add _ _ E1).
Qed.
Theorem return_takes_turns : exists s s', Between s /\ Complete s' /\ or_run (return_role cdf) (NgxHand.Role s Live [Chosen r_200]) /\ or_run (return_role cdf) (NgxHand.Role s' Live [Chosen r_200]).
Proof.
  destruct (to_ready _ _ plain_bare) as (s1 & m0 & Wh & A & R). destruct (returns_there _ _ (early_return _ R eq_refl eq_refl)) as (L & Rt).
  destruct (old_planned _ _ ret_picks _ Rt) as (z0 & P).
  assert (L = []) as -> by (pose proof (return_record cdf _ (proj1 (planned_return _ _ _ P))) as Q; cbn [NgxHand.f_st NgxHand.f_log fst ready s_resp] in Q; inversion Q; reflexivity).
  destruct (take_turns NgxReturn.entry (ret_whole cdf) ret_picks) with (w := g_plain) (s1 := s1) (m0 := m0) (e := Chosen r_200) (z0 := z0) as (s & s' & B & C & P1 & P2); auto.
  - intros a b L S E K. apply RtQuiet; [|exact E]. split; [exact (proj1 (side_serves _ _ _ S E K))|]. apply serving_quiet; [exact E|]. intros h N Q. rewrite K in Q. congruence.
  - exact (proj1 (as_meth _ _ _ A)).
  - intros o Eo K. split; [now rewrite K| |cbn; auto]. destruct Wh as (v & p & u & Wh). unfold Fits_error. rewrite Eo, Wh. exact Logic.I.
  - exists s, s'. split; [exact B|]. split; [exact C|]. split; [exact (proj1 (planned_return _ _ _ P1))|exact (proj1 (planned_return _ _ _ P2))].
Qed.
