(** RFC 9110 §§10–12. Roles and facts that are not encoded by ABNF. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Conditional Cache Server
  HFContext HFStatus HFMethod HFProxy HFClient HFUri HFResource HFMedia HFAuth
  HFAccess HFRequestFields HFAccept HFVary.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** §10.1.1 applies across versions. [modern] includes HTTP/2 and /3,
    whose minor version is not a test for HTTP/1.0. *)
Definition modern (version : nat * nat) :=
  1 < fst version \/ (fst version = 1 /\ 1 <= snd version).
Definition sender_expect (expectation content wait : Prop) :=
  (expectation -> content) /\ (wait -> expectation).
Theorem generated_continue lv c q :
  ClientReq lv c q -> expects q = true -> req_body q <> [].
Proof.
  intros H E. apply (expect_has_content lv c q (mkWaiting true false) H);
    [split; intros; assumption || reflexivity|reflexivity].
Qed.
Definition before_continue lv (proceeds_without_response waits_forever : Prop) :=
  (proceeds_without_response -> ~ waits_forever) /\
  (lv = Should -> ~ waits_forever).
Example no_fixed_delay :
  before_continue Should True False /\ before_continue Should False False.
Proof. unfold before_continue. tauto. Qed.

Inductive head_choice := ImmediateFinal | ImmediateContinue | Proceed.
Definition origin_head version (expectation complete content early
    decidable_from_head : Prop) action :=
  match action with
  | ImmediateFinal => decidable_from_head
  | ImmediateContinue => modern version
  | Proceed => modern version -> complete -> expectation -> content -> early
  end.
Definition old_ignore (decision : bool -> head_choice -> Prop) :=
  forall action, decision true action <-> decision false action.
Definition decision version complete content early decidable_from_head (expectation : bool) :=
  origin_head version (expectation = true) complete content early decidable_from_head.
Theorem v10_ignores h b e d :
  old_ignore (decision (1,0) h b e d).
Proof.
  intros a. destruct a; unfold decision, origin_head, modern; cbn; try tauto.
  split; intros _ M; lia.
Qed.
Theorem immediate_required v action :
  modern v -> origin_head v True True True False False action ->
  action = ImmediateContinue.
Proof. intros M A. destruct action; cbn in A; tauto. Qed.
Theorem may_skip v :
  origin_head v True True True True False Proceed /\
  origin_head v True True False False False Proceed.
Proof. unfold origin_head. tauto. Qed.
Example h2_h3 : modern (2,0) /\ modern (3,0).
Proof. unfold modern. cbn. lia. Qed.
Definition terminal (sent100 processed interrupted final : Prop) :=
  sent100 -> processed -> ~ interrupted -> final.
Inductive intention := Close | ReadRest.
Definition early_final lv (before_end : Prop) actual (indicated : option intention) :=
  lv = Should -> before_end -> indicated = Some actual.
Theorem told_before_end actual :
  ~ early_final Should True actual None.
Proof. intro H. specialize (H eq_refl I). discriminate. Qed.
Theorem may_interrupt :
  terminal True True True False /\ ~ terminal True True False False.
Proof. unfold terminal. tauto. Qed.

(** A robot can have a reason to omit its contact address, separately
    from the exception for sending one without configuration. *)
Definition from_contact (mailbox : bytes -> Prop) (robot configured
    why_omit why_disclose : Prop) vs :=
  (vs = [] \/ exists w, vs = [w] /\ mailbox w) /\
  (~ configured -> vs = [] \/ why_disclose) /\
  (robot -> vs <> [] \/ why_omit).
Theorem unconfigured_robot mailbox vs :
  ~ from_contact mailbox True False False False vs.
Proof. intros [_ [C R]]. specialize (C (fun X => X)). specialize (R I). tauto. Qed.

(** §10.1.5 and §10.2.4. Version, granularity and subproduct limits
    depend on the product. They are not universal numeric limits. *)
Record criteria := Criteria {
  nonessential : part -> Prop;
  necessary : part -> Prop;
  version_identifier : bytes -> Prop;
  excessive_detail : list part -> Prop;
  limited_third_party : list part -> Prop
}.
Definition identifier lv policy pieces :=
  (forall n v, In (Product n v) pieces -> ~ nonessential policy (Product n v)) /\
  (lv = Should ->
    (forall n v, In (Product n v) pieces -> necessary policy (Product n v)) /\
    (forall n v, In (Product n (Some v)) pieces -> version_identifier policy v) /\
    ~ excessive_detail policy pieces /\ limited_third_party policy pieces).
Theorem no_advert lv policy pieces n v :
  identifier lv policy pieces -> nonessential policy (Product n v) ->
  ~ In (Product n v) pieces.
Proof. intros [A _] N I. exact (A n v I N). Qed.
Theorem version_only policy pieces n v :
  identifier Should policy pieces -> In (Product n (Some v)) pieces ->
  version_identifier policy v.
Proof. intros [_ H]. exact (proj1 (proj2 (H eq_refl)) n v). Qed.

(** A response can carry a challenge even if it is not a refusal.
    Proxy preservation is about the received end-to-end lines. *)
Theorem preserved lv px m r r' n :
  FwdResp lv px m r r' -> In n [s_allow;s_www_auth] ->
  ~ In n (conn_options (rsp_fields r)) ->
  field_values n (rsp_fields r') = field_values n (rsp_fields r).
Proof. intros F N. apply (fr_untouched _ _ _ _ _ F). unfold untouched. simpl in *. tauto. Qed.
Theorem preserved_auth lv px q q' :
  FwdReq lv px q q' -> ~ In s_authorization (conn_options (req_fields q)) ->
  field_values s_authorization (req_fields q') = field_values s_authorization (req_fields q).
Proof. apply fq_auth. Qed.
Definition challenges_on (status_code code : nat) applicable vs :=
  exists l, Challenges true l vs /\
  (status_code = code -> exists c, In c l /\ applicable c).
Theorem additional_challenge st code (applies : chal -> Prop) l vs :
  st <> code -> Challenges true l vs -> challenges_on st code applies vs.
Proof. intros H C. exists l. split; [exact C|congruence]. Qed.
Theorem challenge_needed st code applies vs :
  st = code -> challenges_on st code applies vs ->
  exists c, In c (read_challenges vs) /\ applies c.
Proof.
  intros E [l [C A]]. rewrite (challenges_read _ _ _ C). exact (A E).
Qed.

(** §12.4.2. Prove a lexical length constraint independently of
    conversion to thousandths, which truncates excess digits. *)
Lemma opt_one r l :
  (forall w, matches r w -> length w = 1) -> matches (ROpt r) l -> length l <= 1.
Proof. intros D O. apply opt_matches in O as [->|M]; [simpl|rewrite (D _ M)]; lia. Qed.
Lemma three r ds :
  (forall w, matches r w -> length w = 1) ->
  matches (RSeq (ROpt r) (RSeq (ROpt r) (ROpt r))) ds ->
  length ds <= 3.
Proof.
  intros H M. apply seq_inv in M as (x & tail & -> & X & T).
  apply seq_inv in T as (y & z & -> & Y & Z).
  rewrite !length_app. pose proof (opt_one _ _ H X).
  pose proof (opt_one _ _ H Y). pose proof (opt_one _ _ H Z). lia.
Qed.
Theorem q_precision b ds :
  matches qvalue (b :: x2e :: ds) -> length ds <= 3.
Proof.
  intro H. apply alt_inv in H as [M|M];
  apply seq_inv in M as (x & y & E & X & Y);
  apply char_is in X; subst x; injection E as _ E; subst y;
  apply opt_matches in Y as [Y|Y]; try discriminate;
  apply seq_inv in Y as (dot & s & G & D & S);
  apply char_is in D; subst dot; injection G as ->.
  - eapply three; [|exact S]. intros w W. inversion W. reflexivity.
  - eapply three; [|exact S]. intros w W. apply char_is in W. subst. reflexivity.
Qed.
Example no_fourth_digit :
  ~ matches qvalue (B "0.1230") /\ ~ matches qvalue (B "1.0000").
Proof. split; intro H; apply q_precision in H; cbn in H; lia. Qed.

(** §12.5.5. This condition is only the Vary dimension of reuse.
    A validator for another stored response does not count. *)
Definition vary_permission E q st (validated : stored -> list field -> Prop) :=
  Matches E q st \/ validated st q.
Theorem vary_mismatch E q st v :
  ~ Matches E q st -> vary_permission E q st v -> v st q.
Proof. unfold vary_permission. tauto. Qed.
Theorem wildcard_validation E q st v :
  In star (vary_names (s_resp st)) ->
  (vary_permission E q st v <-> v st q).
Proof. intros H. pose proof (star_no_match E q st H). unfold vary_permission. tauto. Qed.

(** Independent of whitespace and list combination. An empty Allow
    value is present and can represent a temporary prohibition. *)
Definition allow_response supported r :=
  (status r = 405 -> AllowIs supported r) /\
  (values s_allow r <> [] -> AllowIs supported r).
Theorem other_allow supported r :
  status r <> 405 -> (values s_allow r = [] \/ AllowIs supported r) ->
  allow_response supported r.
Proof. unfold allow_response. intuition congruence. Qed.
Example empty_allow : allow_response [] (mkResp 405 [(s_allow,[])] []).
Proof. vm_compute. intuition discriminate. Qed.

Definition options_query (fs : list field) : request :=
  mkRequest s_OPTIONS_c (B "*") (1,1) fs [] [].
Example choose_hop :
  MaxForwardsOk (options_query []) /\
  MaxForwardsOk (options_query [(B "Max-Forwards",B "2")]).
Proof.
  split; [left; reflexivity|right]. exists (B "2"). split; reflexivity.
Qed.
Definition cooperative (cooperates relayed : Prop) := relayed -> cooperates.
Example cooperative_options :
  cooperative True True /\ cooperative True False /\ ~ cooperative False True.
Proof. unfold cooperative. tauto. Qed.
Theorem auth_reuse sp log given answering v g :
  In g log -> Within sp g v -> sp_valid sp g v ->
  SentAuth sp log given answering v (gr_creds g).
Proof. intros L W V. eapply SA_again; eauto. Qed.
