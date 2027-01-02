(** * DELTA-O94-A (file NgxFileRoleTwo): one server, connections side by side

    Executions of [NgxFileRole.file_service], so that its theorems are not
    about nothing.  The file, the page and the requests are those of
    [NgxFileTwo].

    - [three_at_once]: in one execution, on connection 0 a 412 whose head says
      "keep-alive", and the connection is done; on connection 1 a 206, and it
      is not done; on connection 2 a 200 of which the last three octets are
      never written; on each other connection nothing.  Each has a record of
      its own, for its own request with the number 0;
    - [page_made]: the 405 that was chosen before the body turned out to be
      malformed has the entry [ByPage], so [no_page_old] needs its condition.

    The octets are chosen; no program was run.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Origin.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Service.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxNormal NgxChunkNormal NgxServe NgxFile NgxFileRun NgxFileTwo NgxHand NgxFileRole.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation the_service := (file_service cdf no_date a_page a_tag).
Local Abbreviation the_role := (file_role cdf no_date a_page a_tag).
Local Abbreviation rrun := (or_run the_role).
Local Abbreviation rstep := (role_step cdf no_date a_page a_tag).
Local Abbreviation tells_ := (tells cdf).
Local Abbreviation gives a := (reply no_date a_page [] a_mark a_tag a the_world).

(** ** From [NgxFileRun] *)
(** As long as there is no response, there is no entry. *)
Lemma early_role a : frun cdf no_date a_page a_tag a -> s_resp (fst a) = [] -> or_run (whole_role cdf no_date a_page a_tag) (Role (fst a) (snd a) []).
Proof.
  induction 1 as [|a b R IH S]; intros E; [apply (OrInit (whole_role _ _ _ _)); reflexivity|]. assert (Ea : s_resp (fst a) = []).
  { destruct (file_steps _ _ _ _ _ _ S) as [Q|[(B & _)|P]]; [congruence| |].
    - destruct (made_at _ _ _ B) as [Q|(x & Q & _)]; [congruence|]. rewrite Q in E. destruct (s_resp (fst a)); discriminate E.
    - destruct (page_gives _ _ P) as (x & _ & _ & _ & Q & _). rewrite Q in E. destruct (s_resp (fst a)); discriminate E. }
  apply (OrNext (whole_role _ _ _ _) _ _ (IH Ea)). destruct a as (s, m), b as (s', m'). apply RsQuiet; [exact S|]. cbn in *. congruence.
Qed.
Lemma ready_role w a : Bare w a -> exists s1 m0, whole s1 /\ Asked s1 s_GET a /\ rrun (Role (ready w s1 m0 false [] [] []) Live []).
Proof. intros B. destruct (to_ready _ _ B) as (s1 & m0 & W & A & R). exists s1, m0. split; [exact W|]. split; [exact A|]. exact (whole_is_role _ _ _ _ _ (early_role _ R eq_refl)). Qed.
(** The handler answers as [NgxFile.reply] has it. *)
Definition entry (a : ask) (r : resp) : why := ByReply a the_world [] a_mark r.
Lemma reply_role w s1 m0 a r : whole s1 -> Asked s1 s_GET a -> r_keep r = true -> resp_ok r -> counted r -> In (r_code r) (codes_of Files) -> resp_text s_GET r <> [] -> Renders (gives a) r ->
  rrun (Role (ready w s1 m0 false [] [] []) Live []) -> rrun (Role (ready w s1 m0 true (resp_text s_GET r) [] [OutEv 0 true (resp_text s_GET r) Whole]) (mode_by (m_cut (gives a))) [entry a r]).
Proof.
  intros W A K Ok C Cd Ne Re R. pose proof (as_meth _ _ _ A) as (Mt & _). pose proof (answer_serves w s1 m0 s_GET r W Mt Ok C K Cd Ne) as V. pose proof (given_reply w s1 m0 a r A K Re) as G. set (x := OutEv 0 true (resp_text s_GET r) Whole) in *.
  refine (OrNext _ _ _ R _). apply HsOld, (RsGives _ _ _ _ _ _ _ [] x); [|exact V|reflexivity|].
  - destruct (m_cut (gives a)).
    + eapply FCut; [exact V|reflexivity|reflexivity|reflexivity|reflexivity|exact G].
    + apply FGo; [exact V|]. intros o y [= <-] _ E _. cbn [ready s_resp app] in E. injection E as <-. exact G.
  - eapply (BcReply cdf no_date a_page a_tag _ _ x _ s_GET r a the_world [] a_mark); try reflexivity; try assumption; [split; [reflexivity|auto]|vm_compute; discriminate].
Qed.
(** The output goes to the connection: [x] of it. *)
Lemma send_role w s1 m0 x y E m L : x <> [] -> m <> Mute -> rrun (Role (ready w s1 m0 true (x ++ y) [] E) m L) -> rrun (Role (ready w s1 m0 true y x E) m L).
Proof.
  intros N Nm R. refine (OrNext _ _ _ R _). pose proof (NSend cdf (Obj s1 true false true [] false true (start_in [] w fresh0) (Some m0) w) None x y w [] false k_ready [Life (start_in [] w fresh0) m0 s1 w w] E [] N) as S.
  apply HsOld, RsQuiet; [|reflexivity]. destruct m; [|apply FWrite; [exact S|split; reflexivity|reflexivity]|contradiction].
  apply FGo; [apply side_serves; [exact S|reflexivity|reflexivity]|]. intros o e _ _ Q. destruct (no_add _ _ Q).
Qed.
Lemma ready_covers w s1 m0 sn out wi E m L : octz (zoct w) = w -> covers (or_down the_role) (Role (ready w s1 m0 sn out wi E) m L) (zoct w).
Proof. intros Q. split; [exists []; rewrite app_nil_r; exact Q|]. unfold read_to. cbn. rewrite Z.add_0_r, <- Q at 1. unfold octz. rewrite length_map. lia. Qed.

(** ** Side by side *)
Lemma first_made x y e : f_log x = [y] -> s_resp (f_st x) = [e] -> e_no e = 0 -> tells_ x (Made 0 0 y).
Proof. intros L R N. pose proof (TlMade cdf x 0 y e) as T. rewrite L, R, N in T. exact (T eq_refl eq_refl). Qed.
Definition one_412 (x : role_st) : Prop := tells_ x (Made 0 0 (entry ask_if r_412)) /\ tells_ x Done /\ s_wire (f_st x) = resp_text s_GET r_412.
Definition one_206 (x : role_st) : Prop := tells_ x (Made 0 0 (entry ask_range r_206)) /\ ~ tells_ x Done /\ s_wire (f_st x) = resp_text s_GET r_206.
Definition one_short (x : role_st) : Prop := tells_ x (Made 0 0 (entry ask_plain r_200)) /\ tells_ x Silent /\ s_wire (f_st x) ++ [x6c; x6c; x6f] = resp_text s_GET r_200.
Lemma run_412 : exists x, rrun x /\ covers (or_down the_role) x (zoct g_if) /\ one_412 x.
Proof.
  destruct (ready_role _ _ if_bare) as (s1 & m0 & W & A & R). assert (Re : Renders (gives ask_if) r_412) by (rewrite code_412; split; [reflexivity|repeat constructor|reflexivity]).
  pose proof (reply_role g_if s1 m0 ask_if r_412 W A eq_refl) as X. specialize (X ltac:(split; try reflexivity; [cbn; lia|discriminate]) ltac:(vm_compute; reflexivity) ltac:(cbn; auto 12) ltac:(discriminate) Re R).
  rewrite code_412 in X. cbn [cut_412 m_cut mode_by] in X. rewrite <- (app_nil_r (resp_text s_GET r_412)) in X at 1. apply send_role in X; [|discriminate|discriminate].
  eexists. split; [exact X|]. split; [apply ready_covers; vm_compute; reflexivity|]. split; [eapply first_made; reflexivity|]. split; [apply TlDone; discriminate|reflexivity].
Qed.
Lemma run_206 : exists x, rrun x /\ covers (or_down the_role) x (zoct g_range) /\ one_206 x.
Proof.
  destruct (ready_role _ _ range_bare) as (s1 & m0 & W & A & R). assert (Re : Renders (gives ask_range) r_206) by (split; [vm_compute; reflexivity|vm_compute; repeat constructor|vm_compute; reflexivity]).
  pose proof (reply_role g_range s1 m0 ask_range r_206 W A eq_refl) as X. specialize (X ltac:(split; try (vm_compute; reflexivity); [cbn; lia|discriminate]) ltac:(vm_compute; reflexivity) ltac:(cbn; auto 12) ltac:(discriminate) Re R).
  assert (C : m_cut (gives ask_range) = false) by (vm_compute; reflexivity). rewrite C in X. cbn [mode_by] in X. rewrite <- (app_nil_r (resp_text s_GET r_206)) in X at 1. apply send_role in X; [|discriminate|discriminate].
  eexists. split; [exact X|]. split; [apply ready_covers; vm_compute; reflexivity|]. split; [eapply first_made; reflexivity|]. split; [|reflexivity]. intros T. inversion T as [| |N| |]. exact (N eq_refl).
Qed.
Lemma run_short : exists x, rrun x /\ covers (or_down the_role) x (zoct g_plain) /\ one_short x.
Proof.
  destruct (ready_role _ _ plain_bare) as (s1 & m0 & W & A & R). assert (Re : Renders (gives ask_plain) r_200) by (split; [vm_compute; reflexivity|vm_compute; repeat constructor|vm_compute; reflexivity]).
  pose proof (reply_role g_plain s1 m0 ask_plain r_200 W A eq_refl) as X. specialize (X ltac:(split; try reflexivity; [cbn; lia|discriminate]) ltac:(vm_compute; reflexivity) ltac:(cbn; auto 12) ltac:(discriminate) Re R).
  assert (C : m_cut (gives ask_plain) = false) by (vm_compute; reflexivity). rewrite C in X. cbn [mode_by] in X. change (resp_text s_GET r_200) with (t_front ++ t_rest) in X at 1. apply send_role in X; [|discriminate|discriminate].
  eexists. split; [refine (OrNext _ _ _ X (HsOld _ _ _ _ _ _ _ (RsQuiet _ _ _ _ _ _ _ Mute _ _ eq_refl))); apply FFail; [discriminate|reflexivity|eexists; split; reflexivity|discriminate]|].
  split; [apply ready_covers; vm_compute; reflexivity|]. split; [eapply first_made; reflexivity|]. split; [apply TlSilent; reflexivity|reflexivity].
Qed.
Theorem three_at_once : exists h M, svc_hist the_role nat h M /\ one_412 (v_or (h M) 0) /\ one_206 (v_or (h M) 1) /\ one_short (v_or (h M) 2) /\ forall c, 3 <= c -> v_or (h M) c = role0.
Proof.
  destruct run_412 as (x0 & R0 & C0 & P0), run_206 as (x1 & R1 & C1 & P1), run_short as (x2 & R2 & C2 & P2).
  destruct (family the_role nat Nat.eq_dec role0 eq_refl (fun o E => E) [0; 1; 2] (fun c => match c with 0 => zoct g_if | 1 => zoct g_range | 2 => zoct g_plain | _ => [] end) (fun c => match c with 0 => x0 | 1 => x1 | _ => x2 end)) as (h & M & H & _ & A & N).
  - apply file_fed.
  - repeat constructor; cbn; intuition discriminate.
  - intros c [<-|[<-|[<-|[]]]]; auto.
  - exists h, M. split; [exact H|]. rewrite (A 0), (A 1), (A 2) by (cbn; auto). do 3 (split; [assumption|]). intros c L. apply N. cbn. lia.
Qed.

(** ** A page that was chosen before *)
Theorem page_made : exists x r, rrun x /\ f_log x = [ByPage r] /\ r_code r = 405 /\ tells_ x (Made 0 0 (ByPage r)).
Proof.
  destruct page_405 as (a & b & R & S & _ & E & _ & _ & N). assert (P : Page a b) by (inversion S; subst; [contradiction|do 5 eexists; eauto 15|congruence]).
  destruct (page_gives _ _ P) as (x & o & m & r & Ex & F & _ & Eo & Ma & Me & T & K & I). pose proof Ex as Q. rewrite E in Q. destruct (s_resp a) as [|e l] eqn:Ea; [|destruct l; discriminate Q]. injection Q as <-.
  exists (Role b Live [ByPage r]), r. pose proof (whole_is_role _ _ _ _ _ (early_role _ R Ea)) as Ra. split; [refine (OrNext _ _ _ Ra (HsOld _ _ _ _ _ _ _ (RsPage _ _ _ _ _ _ [] _ o m r S P _ Eo Ma Me T K I))); rewrite Ea; exact E|]. split; [reflexivity|].
  split; [|exact (first_made (Role b Live [ByPage r]) _ _ eq_refl E eq_refl)]. destruct T as (T & Ok & _). cbn [e_text] in T. revert T I. clear. intros T I. cbn in I. assert (Q : firstn 12 (resp_text wpost r_405) = firstn 12 (resp_text m r)) by (rewrite T; reflexivity). revert Q. unfold resp_text, msg_text.
  destruct I as [C|[C|[C|[C|[C|[]]]]]]; rewrite <- C; vm_compute; first [reflexivity|discriminate].
Qed.
