(** * DELTA-O84 (file NgxFileTwo): executions of an origin that serves files

    For the parts of [NgxFileRun], executions in which they happen.  The file
    has the content "hello" and the entity-tag "x" (in quotes).

    - [ends_412]: GET with an If-Match that fails: 412, with "keep-alive" in
      its head; it is written whole and the connection is closed, and no
      execution from there begins another request;
    - [gives_206]: GET with "Range: bytes=1-2": 206, with the octets "el";
    - [cut_short]: GET without a condition: 200 with the length 5; the writing
      fails behind two octets of the body, and nothing makes it good;
    - [page_405]: POST with a chunked body that turns out to be malformed: the
      response is the 405 that was chosen before.  The step that gives it is
      none of [NgxServe.serves] ([page_new]).

    The octets, the page and the file are chosen, the steps are those of the
    model; no program was run.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer Conditional Range Origin.
From NginxFV Require SpecRequestInit SpecHandoff SpecBodyEnd SpecJoin SpecJoinWit SpecChunked SpecBodyCaller.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent NgxChunk NgxBodies NgxNormal NgxChunkNormal NgxServe NgxFile NgxFileRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The file *)
Definition hello : bytes := [x68; x65; x6c; x6c; x6f].
Definition tag_x : bytes := [x22; x78; x22].
Definition the_file : stat := Stat 5 7.
Definition the_world : world := World [] (No ENoent) (IsFile the_file) (No ENoent).
Definition no_date (_ : bytes) : Z := (-1)%Z.
Definition a_page (_ : nat) : bytes := [x4e; x6f].                            (* "No" *)
Definition a_tag (_ : stat) : bytes := tag_x.
Definition a_mark : bytes := repeat x30 20.
Definition cdf : code := coded (fun _ => False) (fun _ => False).
Local Abbreviation step_f := (fstep cdf no_date a_page a_tag).
Local Abbreviation goes_f := (fgoes cdf no_date a_page a_tag).
Local Abbreviation run_f := (frun cdf no_date a_page a_tag).
Local Abbreviation gives a := (reply no_date a_page [] a_mark a_tag a the_world).

(** ** Up to the answer *)
(** A state with no response yet, no connection kept, and no reader. *)
Record Early (s : st) : Prop := mkEarly { ea_resp : s_resp s = []; ea_kept : forall n, ~ In (Kept n) (s_octs s); ea_call : k_call (s_ctl s) <> Inside Processed /\ k_call (s_ctl s) <> Back Processed }.
Lemma add_none {T : Type} (l : list T) x : l ++ [x] <> []. Proof. destruct l; discriminate. Qed.
Lemma final_call k a b : k_call (final k a b) = k_call k. Proof. unfold final. destruct (k_cnt k =? 1); reflexivity. Qed.
Lemma back_call c : came_back c <> Inside Processed /\ came_back c <> Back Processed -> c <> Inside Processed /\ c <> Back Processed.
Proof. intros (A & B). destruct c as [|[]|[]]; cbn in *; split; congruence. Qed.
Lemma early_back a b : side cdf a b \/ chunk cdf a b -> Early b -> Early a.
Proof.
  intros S [R K (C1 & C2)]. destruct S as [S|S]; destruct S; cbn [s_resp s_octs s_ctl] in *; try (destruct (add_none _ _ R)); subst; split; cbn [s_resp s_octs s_ctl] in *; auto;
    try (intros n I; apply (K n); apply in_or_app; auto); try (split; discriminate).
  all: try (exfalso; eapply K; apply in_or_app; right; left; reflexivity).
  all: try (rewrite final_call in C1, C2; auto).
  all: try (apply back_call; split; [exact C1|exact C2]).
  all: try (match goal with Q : k_call _ = NotCalled |- _ => rewrite Q; split; discriminate end).
  all: try (match goal with Q : k_call _ = Inside ?h |- _ => rewrite Q; destruct h; [destruct (C2 eq_refl)|split; discriminate] end).
  apply back_call. revert C1 C2. unfold spoiled. destruct (k_disc k); cbn; auto.
Qed.
Lemma early_step a b : side cdf a b \/ chunk cdf a b -> Early a -> Early b -> step_f (a, Live) (b, Live).
Proof.
  intros S A B. assert (R : s_resp b = s_resp a) by (rewrite (ea_resp _ A), (ea_resp _ B); reflexivity).
  apply FGo; [|intros o x _ _ E; rewrite R in E; destruct (no_add _ _ E)]. split; [destruct S as [S|S]; [exact (side_body _ _ _ S)|exact (BChunk _ _ _ S)]|]. split.
  - intros [|] _ I; [destruct (proj1 (ea_call _ B) I)|reflexivity].
  - intros o x _ _ E. rewrite R in E. destruct (no_add _ _ E).
  - intros x E. rewrite R in E. destruct (no_add _ _ E).
Qed.
Lemma early_goes a b : csides cdf a b -> Early b -> Early a /\ goes_f (a, Live) (b, Live).
Proof.
  induction 1 as [|b c _ IH S|b c _ IH S]; intros E; [split; [exact E|apply Fg0]|..].
  - pose proof (early_back _ _ (or_introl S) E) as B. destruct (IH B) as (A & G). split; [exact A|exact (FgS _ _ _ _ _ _ _ G (early_step _ _ (or_introl S) B E))].
  - pose proof (early_back _ _ (or_intror S) E) as B. destruct (IH B) as (A & G). split; [exact A|exact (FgS _ _ _ _ _ _ _ G (early_step _ _ (or_intror S) B E))].
Qed.
Lemma early_run b : csides cdf s0 b -> Early b -> run_f (b, Live).
Proof. intros S E. exact (fgoes_run _ _ _ _ _ _ (Fr0 _ _ _ _) (proj2 (early_goes _ _ S E))). Qed.

(** ** Three requests with no body *)
Definition g_if : list Z := Eval vm_compute in SW.line "GET /f HTTP/1.1" ++ SW.field "Host" "a" ++ SW.field "If-Match" "no" ++ [13; 10]%Z.
Definition g_range : list Z := Eval vm_compute in SW.line "GET /f HTTP/1.1" ++ SW.field "Host" "a" ++ SW.field "Range" "bytes=1-2" ++ [13; 10]%Z.
Definition g_plain : list Z := Eval vm_compute in SW.line "GET /f HTTP/1.1" ++ SW.field "Host" "a" ++ [13; 10]%Z.
Definition ask_if : ask := Ask Get false (Some [x6e; x6f]) None None None None None.
Definition ask_range : ask := Ask Get false None None None None (Some [x62; x79; x74; x65; x73; x3d; x31; x2d; x32]) None.
Definition ask_plain : ask := Ask Get false None None None None None None.
Local Ltac norm := match goal with |- quiet _ (St ?p _ _ _) _ => let p' := eval vm_compute in p in apply (quiet_norm _ p p'); [vm_compute; reflexivity|] end.
Local Tactic Notation "step" tactic3(t) := norm; eapply Q1; [t|intros ? ?; discriminate|vm_compute; reflexivity|].
Local Ltac host_ok := eapply (SHostOk _ _ _ _ _ _ _ _ _ 1); [first [eapply HK.HpSome; [vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; split; discriminate|vm_compute; discriminate|vm_compute; reflexivity]|apply HK.HpNone; left; vm_compute; reflexivity]|vm_compute; discriminate].
Local Ltac store := eapply (SStore _ _ _ _ _ _ _ _ _ _ _ 1); [vm_compute; reflexivity|do 5 eexists; repeat split|vm_compute; reflexivity|eexists; split; [reflexivity|vm_compute; reflexivity]].
Local Ltac prh := step (eapply SEmpty; vm_compute; reflexivity); step (apply g_prh_step; [split; vm_compute; reflexivity|vm_compute; reflexivity]); norm; apply Q0.
(** Its head is read, and it has no body. *)
Definition Bare (w : list Z) (a : ask) : Prop := exists h k q lh tr, quiet Quick (start_in [] w fresh0) (St (PClose h k) q lh tr) /\ got (PClose h k) = w /\ gKeep (Q.ka_of q) 1%Z /\
  (exists p ou, body_of q h k = PEnd (EAcc w p ou)) /\ forall p r t, Asked (St p (with_keep q r) lh t) s_GET a.
Local Ltac rest_ok := split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [do 2 eexists; vm_compute; reflexivity|
  intros ? ? ?; split; [split; [eexists; split; [do 3 eexists; split; [eapply ST.SpOrigin; vm_compute; [discriminate|reflexivity|reflexivity|reflexivity]|reflexivity]|vm_compute; reflexivity]|reflexivity]|..]; vm_compute; reflexivity]]].
Lemma if_bare : Bare g_if ask_if.
Proof. do 5 eexists. split; [unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; step store; prh|rest_ok]. Qed.
Lemma range_bare : Bare g_range ask_range.
Proof. do 5 eexists. split; [unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; step store; prh|rest_ok]. Qed.
Lemma plain_bare : Bare g_plain ask_plain.
Proof. do 5 eexists. split; [unfold start_in; step (eapply SLineOk; vm_compute; reflexivity); step host_ok; step store; prh|rest_ok]. Qed.

(** The handler has called the discarder, and answers now. *)
Definition k_ready : ctl := ended (catch Discarded).
Definition ready (w : list Z) (s1 m0 : cst) (sn : bool) (out wi : bytes) (E : list out_ev) : st :=
  N (Some (Obj s1 true false sn [] false true (start_in [] w fresh0) (Some m0) w)) None out false w wi false k_ready [Life (start_in [] w fresh0) m0 s1 w w] E [].
Theorem to_ready w a : Bare w a -> exists s1 m0, whole s1 /\ Asked s1 s_GET a /\ run_f (ready w s1 m0 false [] [] [], Live).
Proof.
  intros (h & k & q & lh & tr & R & G & Kr & (p & ou & Bo) & As). exists (St (PEnd (EAcc w p ou)) (with_keep q 1) lh (tr ++ [CaClose])), (St (PClose h k) q lh tr).
  split; [do 3 eexists; reflexivity|]. split; [apply As|]. apply early_run; [|split; [reflexivity|intros n []|split; discriminate]].
  eapply CsS; [|refine (NBodyEnd cdf _ false [] false true (start_in [] w fresh0) (St (PClose h k) q lh tr) w None [] w [] false (catch Discarded) [] [] [] _ (work_in _)); do 3 eexists; reflexivity].
  eapply CsS; [|apply NCall; reflexivity].
  eapply CsS; [|pose proof (NHandler cdf h k q lh tr true false [] false false (start_in [] w fresh0) None w None [] w [] false c0 [] [] [] 1 Kr) as X; cbv zeta in X; rewrite Bo in X; exact (X Logic.I eq_refl)].
  apply sides_c. refine (sides_app _ _ _ _ _ (lift_head _ _ _ _ true false [] false false (start_in [] w fresh0) None w None [] w [] false [] [] [] R)).
  eapply SdS; [apply Sd0|]. refine (NNew cdf None [] [] [] false c0 [] [] [] _ w _ eq_refl). apply (StFirst cdf SI.new_request); [reflexivity|]. repeat split.
Qed.

(** ** The answer *)
Lemma answer_serves w s1 m0 m r : whole s1 -> Meth s1 m -> resp_ok r -> counted r -> r_keep r = true -> In (r_code r) (codes_of Files) -> resp_text m r <> [] ->
  serves cdf (fun c => In c (codes_of Files)) (ready w s1 m0 false [] [] []) (ready w s1 m0 true (resp_text m r) [] [OutEv 0 true (resp_text m r) Whole]).
Proof.
  intros W Mt Ok Co Kp Cd Ne. pose proof (NAnswer (resp_text m r) [] false s1 false true (start_in [] w fresh0) (Some m0) w None [] w [] false k_ready [Life (start_in [] w fresh0) m0 s1 w w] [] [] Ne) as A. cbv zeta in A. rewrite app_nil_r in A. cbn [app] in A. split.
  - refine (BOld _ _ _ (WBase _ _ _ _ (OAnswer cdf _ _ _ _ m r A Ok (app_nil_r _) _ Co)) _).
    + eexists. split; [reflexivity|]. cbn [o_c o_keep o_left]. auto.
    + intros o e x [= <-] _ Pe _ _. cbn [o_c] in Pe. destruct W as (w0 & p & ou & W). rewrite W in Pe. injection Pe as <-. exact Logic.I.
  - split; [discriminate| |].
    + intros o x _ _ E _. cbn [ready s_resp app] in E. injection E as <-. split; [reflexivity|]. exists m, r. auto.
    + intros x E Fi. cbn [ready s_resp app] in E. injection E as <-. discriminate Fi.
Qed.
Lemma given_reply w s1 m0 a r : Asked s1 s_GET a -> r_keep r = true -> Renders (gives a) r -> Given no_date a_page a_tag (Obj s1 true false false [] false true (start_in [] w fresh0) (Some m0) w) (OutEv 0 true (resp_text s_GET r) Whole) (m_cut (gives a)).
Proof. intros A K R. apply (FromReply no_date a_page a_tag _ _ s_GET r a the_world [] a_mark); [reflexivity|exact K|exact A|vm_compute; discriminate|reflexivity|exact R]. Qed.

(** ** The 412 *)
Definition r_412 : resp := Resp 412 [x4e; x6f] [] [] true [] (a_page 412).
Definition t_412 : bytes := Eval vm_compute in resp_text s_GET r_412.
Lemma code_412 : gives ask_if = cut_412 a_page. Proof. vm_compute. reflexivity. Qed.
Theorem ends_412 : exists s, run_f (s, Last) /\ s_wire s = resp_text s_GET r_412 /\ r_keep r_412 = true /\ s_shut s = true /\ List.length (s_lives s) = 1 /\
  forall b, goes_f (s, Last) b -> s_resp (fst b) = s_resp s /\ forall i, 1 <= i -> reading_of (fst b) (S i) = RNot.
Proof.
  destruct (to_ready _ _ if_bare) as (s1 & m0 & W & A & R). pose proof (as_meth _ _ _ A) as (Mt & _).
  exists (shut_of (ready g_if s1 m0 true [] t_412 [OutEv 0 true t_412 Whole])). split; [|split; [reflexivity|split; [reflexivity|split; [reflexivity|split; [reflexivity|]]]]].
  - eapply FrS; [eapply FrS; [eapply FrS; [exact R|]|]|apply FShut; [discriminate|reflexivity]].
    + eapply (FCut _ _ _ _ _ (ready g_if s1 m0 true t_412 [] [OutEv 0 true t_412 Whole])); [|reflexivity|reflexivity|reflexivity|reflexivity|].
      * refine (answer_serves g_if s1 m0 s_GET r_412 W Mt _ _ eq_refl _ _); [split; try reflexivity; [cbn; lia|discriminate]|vm_compute; reflexivity|cbn; auto 12|discriminate].
      * pose proof (given_reply g_if s1 m0 _ r_412 A eq_refl) as X. rewrite code_412 in X. apply X. split; [reflexivity|repeat constructor|reflexivity].
    + apply FWrite; [|split; reflexivity|reflexivity].
      pose proof (NSend cdf (Obj s1 true false true [] false true (start_in [] g_if fresh0) (Some m0) g_if) None t_412 [] g_if [] false k_ready [Life (start_in [] g_if fresh0) m0 s1 g_if g_if] [OutEv 0 true t_412 Whole] []) as X. rewrite app_nil_r in X. exact (X ltac:(discriminate)).
  - intros b G. destruct (last_still _ _ _ _ _ _ G ltac:(discriminate)) as (_ & Rs & _). split; [exact Rs|]. intros i I. destruct (last_request _ _ _ _ _ _ (S i) G ltac:(discriminate)) as [Q|Q]; [exact Q|]. cbn in Q. lia.
Qed.

(** ** A part *)
Definition r_206 : resp := Resp 206 [x50] [] [] true [(s_content_range, content_range (CRSat 1 2 5))] (partial_body hello (1, 2)).
Theorem gives_206 : exists s, run_f (s, Live) /\ s_wire s = resp_text s_GET r_206 /\ r_body r_206 = [x65; x6c] /\ m_code (gives ask_range) = 206 /\ slices hello (m_plan (gives ask_range)) = r_body r_206.
Proof.
  destruct (to_ready _ _ range_bare) as (s1 & m0 & W & A & R). pose proof (as_meth _ _ _ A) as (Mt & _). set (t := resp_text s_GET r_206). assert (Et : exists t', t' = t) by eauto. destruct Et as (t' & Et).
  exists (ready g_range s1 m0 true [] t [OutEv 0 true t Whole]). split; [|split; [reflexivity|split; [reflexivity|split; vm_compute; reflexivity]]].
  eapply FrS; [eapply FrS; [exact R|]|].
  - apply (FGo _ _ _ _ _ (ready g_range s1 m0 true t [] [OutEv 0 true t Whole])).
    + refine (answer_serves g_range s1 m0 s_GET r_206 W Mt _ _ eq_refl _ _); [split; try (vm_compute; reflexivity); [cbn; lia|discriminate]|vm_compute; reflexivity|cbn; auto 12|discriminate].
    + intros o x [= <-] _ E _. cbn [ready s_resp app] in E. injection E as <-. refine (given_reply g_range s1 m0 _ r_206 A eq_refl _). split; [vm_compute; reflexivity|vm_compute; repeat constructor|vm_compute; reflexivity].
  - apply FGo; [|intros o x _ _ E; destruct (no_add _ _ E)]. apply side_serves; [|reflexivity|reflexivity].
    pose proof (NSend cdf (Obj s1 true false true [] false true (start_in [] g_range fresh0) (Some m0) g_range) None t [] g_range [] false k_ready [Life (start_in [] g_range fresh0) m0 s1 g_range g_range] [OutEv 0 true t Whole] []) as X. rewrite app_nil_r in X. exact (X ltac:(discriminate)).
Qed.

(** ** A file that became shorter *)
Definition r_200 : resp := Resp 200 [x4f; x4b] [] [] true [] hello.
Definition t_200 : bytes := Eval vm_compute in resp_text s_GET r_200.
Definition t_front : bytes := Eval vm_compute in firstn (List.length t_200 - 3) t_200.
Definition t_rest : bytes := Eval vm_compute in skipn (List.length t_200 - 3) t_200.
Theorem cut_short : exists s, run_f (s, Mute) /\ texts (s_resp s) = resp_text s_GET r_200 /\ len_field r_200 = [(n_length, [x35])] /\ s_wire s ++ [x6c; x6c; x6f] = resp_text s_GET r_200 /\
  forall b, goes_f (s, Mute) b -> snd b = Mute /\ s_wire (fst b) = s_wire s.
Proof.
  destruct (to_ready _ _ plain_bare) as (s1 & m0 & W & A & R). pose proof (as_meth _ _ _ A) as (Mt & _).
  assert (Rm : run_f (ready g_plain s1 m0 true t_rest t_front [OutEv 0 true t_200 Whole], Mute)).
  { eapply FrS; [eapply FrS; [eapply FrS; [exact R|]|]|apply (FFail _ _ _ _ _ Live); [discriminate|reflexivity|eexists; split; reflexivity|discriminate]].
    - apply (FGo _ _ _ _ _ (ready g_plain s1 m0 true t_200 [] [OutEv 0 true t_200 Whole])).
      + refine (answer_serves g_plain s1 m0 s_GET r_200 W Mt _ _ eq_refl _ _); [split; try reflexivity; [cbn; lia|discriminate]|vm_compute; reflexivity|cbn; auto 12|discriminate].
      + intros o x [= <-] _ E _. cbn [ready s_resp app] in E. injection E as <-. refine (given_reply g_plain s1 m0 _ r_200 A eq_refl _). split; [vm_compute; reflexivity|vm_compute; repeat constructor|vm_compute; reflexivity].
    - apply FGo; [|intros o x _ _ E; destruct (no_add _ _ E)]. apply side_serves; [|reflexivity|reflexivity].
      exact (NSend cdf (Obj s1 true false true [] false true (start_in [] g_plain fresh0) (Some m0) g_plain) None t_front t_rest g_plain [] false k_ready [Life (start_in [] g_plain fresh0) m0 s1 g_plain g_plain] [OutEv 0 true t_200 Whole] [] ltac:(discriminate)). }
  eexists. split; [exact Rm|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. intros b G. destruct (mute_short _ _ _ _ _ _ Rm eq_refl G) as (M & Wi & _). auto.
Qed.

(** ** A malformed body, and a page that was chosen before *)
Definition r_405 : resp := Resp 405 [x4e; x6f] [] [] false [] (a_page 405).
Definition t_405 : bytes := Eval vm_compute in resp_text wpost r_405.
Theorem page_405 : exists a b, run_f (a, Live) /\ step_f (a, Live) (b, Live) /\ (exists o, s_cur a = Some o /\ malformed (o_c o)) /\ s_resp b = [OutEv 0 true (resp_text wpost r_405) Whole] /\ In 405 error_codes /\
  m_code (reply no_date a_page [] a_mark a_tag (Ask Post false None None None None None None) the_world) = 405 /\ ~ serves cdf (fun c => In c (codes_of Files)) a b.
Proof.
  destruct (to_reader (fun _ => False) (fun _ => False) cbad Discarded bad_head) as (m0 & q & lh & tr & [A1 A2 A3 A4 A5 A6 A7 A8] & R). destruct k2_bad as (z & B).
  set (F := [Took 0 Discarded 54 57; Took 0 Discarded 57 59]). set (o := Obj (St (PEnd (EBody cbad)) q lh tr) true true false [] false false (start_in [] cbad fresh0) (Some m0) cbad).
  assert (Ra : run_f (N (Some o) None [] false cbad [] false (ended (catch Discarded)) [] [] F, Live)).
  { apply early_run; [|split; [reflexivity|intros n [I|[I|[]]]; discriminate I|split; discriminate]].
    exact (CsC _ _ _ _ (CsC _ _ _ _ (CsC _ _ _ _ R (one_part _ _ cbad m0 q lh tr Discarded _ _ [] (to_k1 _ (or_intror (or_intror eq_refl))) eq_refl eq_refl (or_introl eq_refl))) (one_part _ _ cbad m0 q lh tr Discarded _ _ _ (to_k2 _ (or_intror (or_intror eq_refl))) eq_refl eq_refl (or_intror small_part)))
      (CRefuse cdf (k2 cbad) _ 400 q lh tr false [] false true _ m0 cbad None [] cbad [] false (catch Discarded) [] [] _ (CutBad _ _ _ _ B) (work_in _))). }
  pose proof (NAnswer t_405 [] false (St (PEnd (EBody cbad)) q lh tr) true false (start_in [] cbad fresh0) (Some m0) cbad None [] cbad [] false (ended (catch Discarded)) [] [] F ltac:(discriminate)) as An. cbv zeta in An.
  match type of An with answer _ _ _ _ ?b => eexists _, b end. split; [exact Ra|]. split; [|split; [exists o; split; [reflexivity|eexists; reflexivity]|split; [vm_compute; reflexivity|split; [cbn; auto 10|split; [vm_compute; reflexivity|]]]]].
  - eapply (FPage _ _ _ _ _ _ o _ _ wpost r_405 An); try reflexivity; [eexists; reflexivity|exact (A5 _)|discriminate|split; try reflexivity; [cbn; lia|discriminate]|cbn; auto 10].
  - intros ([_ E|S] & _).
    + destruct (E o (EBody cbad) _ eq_refl eq_refl eq_refl eq_refl eq_refl) as (m & r & T & C & _). cbn [e_text] in T. cbn [body_error] in C. rewrite app_nil_r in T. assert (Q : firstn 12 t_405 = firstn 12 (resp_text m r)) by (rewrite T; reflexivity).
      revert Q. unfold resp_text, msg_text. rewrite C. vm_compute. discriminate.
    + destruct (chunk_still _ _ _ S) as (_ & _ & Rs & _). discriminate Rs.
Qed.
