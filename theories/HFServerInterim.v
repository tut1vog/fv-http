(** RFC 9110 §§4.2.1,10.1.1 and RFC 9112 §§8,9.3. A rejection
    after the head, possibly after sending 100. Keep SRun unchanged:
    the failed request is never handed to the application. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete
  Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFServerRead HFClientRead
  HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFH1Detail HFRequestFields
  HFIngressDecision HFIngressDecisionRun.
From FvHttp Require HFResource HFExpectConn HFH1CloseAudit HFStatus HFIngressExpect HFRequestPolicyFields.
Import ListNotations String.StringSyntax.

Definition hint := mkResponse (1,1) 100 (B "Continue") [] [] [].
Definition bad := bare_answer 400.
Definition pair100 := (hint,rser hint).
Definition pair400 := (bad,rser bad).
Lemma hint_wire m : RspOctets rstrict m (rser hint) hint CKeep.
Proof.
  assert (H : rser_ok m hint = true).
  { unfold rser_ok,rframe_ok,bodiless,no_cl,tunnel,no_body.
    destruct (bytes_eqb m s_HEAD),(bytes_eqb m s_CONNECT); vm_compute; reflexivity. }
  pose proof (octets_of _ _ H) as O.
  unfold tunnel in O. destruct (bytes_eqb m s_CONNECT); exact O.
Qed.
Lemma bad_wire m : RspOctets rstrict m (rser bad) bad CClose.
Proof.
  destruct (bare_ok m 400 (or_introl eq_refl)) as [O T].
  pose proof (octets_of m _ O) as U. cbn [bare_answer rsp_status] in U. rewrite T in U. exact U.
Qed.

(** A syntactically valid Host may have an empty host component.
    Absolute-form authority takes precedence. The empty-host rule
    is a target check distinct from header syntax and local policy. *)
Definition empty_target q :=
  match effective_authority q with Some a => host_of a = [] | None => False end.
Definition deny_head x q :=
  header x q [] /\ empty_target q.
Theorem before_body x q : deny_head x q ->
  host_ok (snd (req_version q)) (req_fields q) = true /\ empty_target (bare q).
Proof. intros [(H&V&T&O&_) X]. split; [assumption|exact X]. Qed.
Theorem absolute_wins q a :
  target_authority (req_target q) = Some a -> host_of a <> [] -> ~ empty_target q.
Proof. intros T N. unfold empty_target,effective_authority. now rewrite T. Qed.
Theorem syntax_first x q :
  host_ok (snd (req_version q)) (req_fields q) = false -> ~ deny_head x q.
Proof. intros H D. pose proof (proj1 (before_body _ _ D)). congruence. Qed.

Lemma same_host minor fs fs' :
  host_ok minor fs = true -> fs_sim fs fs' ->
  field_values s_host fs' = field_values s_host fs.
Proof.
  intros O S. pose proof (field_values_sim s_host _ _ S) as V.
  unfold host_ok in O. apply andb_true_iff in O as [_ A].
  remember (field_values s_host fs) as vs. remember (field_values s_host fs') as ws.
  clear - A V. revert ws V. induction vs as [|v vs I]; intros [|w ws] V;
    try discriminate; [reflexivity|]. cbn [map] in V. injection V as X Y.
  cbn [forallb] in A. apply andb_true_iff in A as [B D].
  f_equal; [|now apply I]. apply (sq_eq_nosp v v w); auto.
  apply (HFResource.no_char SP host_value); [reflexivity|now apply matchb_spec].
Qed.
Theorem head_grounds x q y r rest close :
  deny_head x q -> FramedRequest lenient_req (x ++ y) r rest close ->
  missing_host (x ++ y) /\ grounds (x ++ y) 400.
Proof.
  intros [H X] F. destruct (early_matches _ _ _ _ _ _ _ H F) as (_&T&_&S).
  destruct H as (_&_&_&O&_).
  assert (M : missing_host (x ++ y)).
  { exists r,rest,close. split; [assumption|].
    unfold empty_target,effective_authority in *. rewrite <- T,(same_host _ _ _ O S).
    destruct (target_authority (req_target q)); auto.
    destruct (field_values s_host (req_fields q)) as [|h [|b l]]; auto. }
  split; [assumption|]. unfold grounds. tauto.
Qed.

(** Distinguish malformed content that cannot be repaired by any
    suffix, and incomplete content observed at a clean end of input.
    A transport loss is not evidence of a successful write. *)
Inductive cause := Corrupt | Truncated | EmptyAuthority.
Definition failure why e x q :=
  match why with
  | Corrupt => e = EOpen /\ impossible x
  | Truncated => e = EFin /\ incomplete x
  | EmptyAuthority => e = EOpen /\ deny_head x q end.
Theorem no_lost_error why x q : ~ failure why ELost x q.
Proof. destruct why; cbn [failure]; intuition discriminate. Qed.
Theorem truncated_decision lim lv x q :
  failure Truncated EFin x q -> ReqBegun lv x ->
  decision lim lv EFin x (SRefuse (Some 400)).
Proof. intros [_ F] B. apply Incomplete; auto; discriminate. Qed.
Theorem corrupt_decision lim lv x q :
  failure Corrupt EOpen x q -> (forall y, x <> CR::LF::y) ->
  decision lim lv EOpen x (SRefuse (Some 400)).
Proof.
  intros [_ I] N. apply Reject. unfold refusal. split.
  - unfold grounds. left. auto.
  - split; [unfold limit; lia|]. split; [auto|]. split; [intros; lia|].
    intros _ y E. contradiction (N y).
Qed.

(** Append exactly one observable refusal to the already accounted
    prefix. s_log is deliberately untouched: Reads1 has no edge
    from Bodying to Refused. A group belongs to a single method. *)
Inductive accounted : list entry -> list (list response) -> bytes -> Prop :=
| Refusal l groups done m replies wire :
    Replies l groups done CKeep ->
    Wrote m false replies wire false CClose ->
    last replies none_yet = bad ->
    accounted (l ++ [Refused 400 m]) (groups ++ [replies]) (done ++ wire).
Lemma old_refusal_single m pre wire c :
  ~ Replied (Refused 400 m) [hint;bad] (pre ++ wire) c.
Proof. intros (?&?&E&_). discriminate. Qed.

Definition notify s r k :=
  mkSconn (s_all s) (s_in s) (s_end s) (s_log s)
    (if k : bool then Halted else s_mode s) (s_due s)
    (s_done s) (s_said s) (s_out s) (rser r)
    (if k then WLast else WOpen) (s_pre s ++ [(r,rser r)]).
Definition write_hint s := HFH1CloseAudit.flush (notify s hint false).
Definition error s := notify s bad true.
Definition shut s := HFH1CloseAudit.half (HFH1CloseAudit.flush (error s)).
Definition gone s := mkSconn (s_all s) (s_in s) (s_end s) (s_log s)
  (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WGone (s_pre s).
Definition closed s := gone (shut s).

Definition vacant s q :=
  s_mode s = Bodying q /\ s_write s = WOpen /\ s_left s = [] /\
  s_done s = length (s_log s) /\ s_pre s = [].
Theorem sends_continue c s q :
  vacant s q -> Owed q (indicates (req_fields q)) ->
  SStep c s (notify s hint false) /\
  SStep c (notify s hint false) (write_hint s).
Proof.
  intros (M&W&L&D&P) (_&V&_). split.
  - apply W_early with (q:=q) (k:=CKeep); try assumption; try discriminate.
    + now rewrite P.
    + apply hint_wire.
    + intros _. split; [exact V|]. split; reflexivity.
  - apply W_write; [now rewrite app_nil_r|left; reflexivity].
Qed.
Theorem writes_error c s q :
  s_mode s = Bodying q -> s_write s = WOpen -> s_left s = [] ->
  s_done s = length (s_log s) -> pre_final (s_pre s) = false ->
  SStep c s (error s).
Proof.
  intros M W L D P. apply W_early with (q:=q) (k:=CClose); try assumption; try discriminate.
  - apply bad_wire.
  - auto.
  - intros _. split; [intros _ _; rewrite last_last; reflexivity|intros _; reflexivity].
Qed.
Theorem close_after_commit c s :
  SRun c (error s) (closed s) /\
  s_out (closed s) = s_out s ++ rser bad /\
  s_left (closed s) = [] /\ s_write (closed s) = WGone /\
  forall t, SRun c (closed s) t ->
    s_log t = s_log s /\ s_said t = s_said s /\
    s_out t ++ s_left t = s_out s ++ rser bad.
Proof.
  destruct (HFH1CloseAudit.flush_then_shut c (error s) (or_introl eq_refl))
    as (W&H&_&_&_&F).
  assert (G : SStep c (shut s) (closed s)) by (apply W_gone; reflexivity).
  assert (P : SRun c (shut s) (closed s)) by (eapply SR_step; [constructor|exact G]).
  split.
  - eapply srun_trans; [|exact P]. eapply SR_step; [|exact H].
    eapply SR_step; [constructor|exact W].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    intros t T. exact (F t (srun_trans _ _ _ _ P T)).
Qed.

Definition arrived s x :=
  mkSconn (s_all s ++ x) (s_in s ++ x) (s_end s) (s_log s)
    (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s)
    (s_left s) (s_write s) (s_pre s).
Definition mark s e :=
  mkSconn (s_all s) (s_in s) e (s_log s)
    (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s)
    (s_left s) (s_write s) (s_pre s).
Definition pending s x e := mark (arrived (write_hint s) x) e.
Definition finish s x e := closed (pending s x e).
Lemma after_hint c s q x e :
  vacant s q -> Owed q (indicates (req_fields q)) -> s_end s = EOpen ->
  SRun c s (pending s x e).
Proof.
  intros V O E. destruct (sends_continue c _ _ V O) as [A B].
  assert (P : SRun c s (arrived (write_hint s) x)).
  { eapply SR_step.
    - eapply SR_step; [eapply SR_step; [constructor|exact A]|exact B].
    - unfold arrived. change (s_end s = EOpen) in E.
      replace (s_end (write_hint s)) with EOpen by exact (eq_sym E).
      apply W_arrive; [exact E|discriminate]. }
  destruct e.
  - unfold pending,mark. cbn [arrived write_hint HFH1CloseAudit.flush notify
      s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre].
    rewrite <- E. exact P.
  - eapply SR_step; [exact P|apply W_end; [exact E|discriminate]].
  - eapply SR_step; [exact P|apply W_end; [exact E|discriminate]].
Qed.

Lemma prior c s q :
  SRun c sfresh s -> vacant s q ->
  Replies (s_log s) (s_said s) (s_out s) CKeep.
Proof.
  intros R (_&W&L&D&P).
  destruct (si_said _ _ (run_inv _ _ _ (fresh_inv c) R))
    as (k&wire&X&Y&K).
  rewrite (K (or_introl W)),D,firstn_all in Y.
  rewrite L,P,!app_nil_r in X. subst. exact Y.
Qed.

Definition record_failure why c s q x e t :=
  failure why e (s_in s ++ x) q /\
  SRun c s t /\ s_log t = s_log s /\ s_in t = s_in s ++ x /\
  vdone t = S (length (s_log s)) /\
  vgroups t = s_said s ++ [[hint;bad]] /\
  accounted (s_log t ++ [Refused 400 (req_method q)]) (vgroups t) (s_out t) /\
  s_out t = s_out s ++ rser hint ++ rser bad /\
  s_write t = WGone /\ s_left t = [] /\
  forall u, SRun c t u -> s_log u = s_log s /\ s_said u = s_said s /\
    s_out u ++ s_left u = s_out t.

Theorem refusal_after_continue why c s q x e :
  SRun c sfresh s -> vacant s q -> s_end s = EOpen ->
  Owed q (indicates (req_fields q)) ->
  why <> EmptyAuthority -> failure why e (s_in s ++ x) q ->
  record_failure why c s q x e (finish s x e).
Proof.
  intros R V E O N F. pose proof (prior _ _ _ R V) as L.
  pose proof (after_hint c _ _ x e V O E) as P.
  destruct V as (M&_&_&D&A).
  assert (J : s_pre (pending s x e) = [pair100]).
  { change (s_pre s ++ [pair100] = [pair100]). now rewrite A. }
  pose proof (writes_error c (pending s x e) q M eq_refl eq_refl D
    ltac:(rewrite J; reflexivity)) as X.
  destruct (close_after_commit c (pending s x e)) as (C&B&Z&W&U).
  assert (G : vgroups (finish s x e) = s_said s ++ [[hint;bad]]).
  { unfold vgroups. assert (T : s_pre (finish s x e) = [pair100;pair400]).
    { change (s_pre (pending s x e) ++ [pair400] = [pair100;pair400]). now rewrite J. }
    now rewrite T. }
  assert (Y : s_out (finish s x e) = s_out s ++ rser hint ++ rser bad).
  { symmetry. apply app_assoc. }
  unfold record_failure. split; [exact F|]. split.
  - eapply srun_trans; [eapply SR_step; [exact P|exact X]|exact C].
  - split; [reflexivity|]. split; [reflexivity|]. split.
    + unfold vdone.
      change (s_done s + (if pre_final (s_pre (pending s x e) ++ [pair400])
        then 1 else 0) = S (length (s_log s))). rewrite J,D.
      change (length (s_log s) + 1 = S (length (s_log s))). lia.
    + split; [exact G|]. split.
      * rewrite G,Y. apply Refusal; [exact L| |reflexivity].
        eapply W_interim; [apply hint_wire|reflexivity|reflexivity|].
        apply bare_wrote. now left.
      * split; [exact Y|]. split; [exact W|]. split; [exact Z|].
        intros u H. exact (U _ H).
Qed.

(** Denial at the header boundary sends no preceding 100. *)
Theorem deny_before_continue c s q :
  SRun c sfresh s -> vacant s q -> s_end s = EOpen -> deny_head (s_in s) q ->
  SRun c s (closed s) /\ s_log (closed s) = s_log s /\
  vgroups (closed s) = s_said s ++ [[bad]] /\
  accounted (s_log s ++ [Refused 400 (req_method q)]) (vgroups (closed s)) (s_out (closed s)) /\
  s_out (closed s) = s_out s ++ rser bad /\ s_write (closed s) = WGone.
Proof.
  intros R V E H. pose proof (prior _ _ _ R V) as L.
  destruct V as (M&W&Z&D&A).
  pose proof (writes_error c s q M W Z D ltac:(rewrite A; reflexivity)) as X.
  destruct (close_after_commit c s) as (C&B&_&G&_).
  assert (K : vgroups (closed s) = s_said s ++ [[bad]]).
  { unfold vgroups. assert (T : s_pre (closed s) = [pair400]).
    { change (s_pre s ++ [pair400] = [pair400]). now rewrite A. }
    now rewrite T. }
  split; [eapply srun_trans; [eapply SR_step; [constructor|exact X]|exact C]|].
  split; [reflexivity|]. split; [exact K|]. split; [|auto].
  rewrite K,B. apply Refusal; [exact L|apply bare_wrote; now left|reflexivity].
Qed.

Definition opened x q := mkSconn x x EOpen [] (Bodying q) false 0 [] [] [] WOpen [].
Theorem open_head c x q :
  header x q [] -> SRun c sfresh (opened x q) /\ vacant (opened x q) q.
Proof.
  intros (H&V&T&O&C&_). split; [|repeat split; reflexivity].
  eapply SR_step with (s1:=mkSconn x x EOpen [] Reading false 0 [] [] [] WOpen []).
  - eapply SR_step; [constructor|]. apply (W_arrive c sfresh x); [reflexivity|discriminate].
  - apply W_pass; [reflexivity|]. apply R1_head. exists []. auto.
Qed.

(** The head parser is suffix-stable. A failure of the body parser
    for these same fields excludes even a lenient completed request. *)
Lemma body_at_head x q data full rest c :
  header x q [] -> FramedRequest lenient_req (x ++ data) full rest c ->
  exists b tr forced, body_exec lenient_req (S (length data)) (snd (req_version q))
    (req_fields q) data = Ok (b,tr,forced) rest.
Proof.
  intros [H _] R.
  destruct (head_cut _ _ _ _ _ H) as (a&E&_&K). rewrite app_nil_r in E. subst a.
  inversion R as [y m t maj minor fs x1 b tr r f close G V T O C D J]; subst.
  destruct (head_one _ _ _ _ _ _ _ _ (K data) G) as (X&Y&Z).
  injection X as _ _ X. subst x1. rewrite X.
  destruct (body_exec_complete _ _ _ _ _ _ _ _ _ D (fs_sim_sym _ _ Y)
    _ (Nat.lt_succ_diag_r _)) as (tr'&A&_).
  exists b,tr',f. exact A.
Qed.
Definition unfinished q data :=
  forall b tr f rest, body_exec lenient_req (S (length data))
    (snd (req_version q)) (req_fields q) data <> Ok (b,tr,f) rest.
Lemma not_complete x q data :
  header x q [] -> unfinished q data ->
  ~ exists full rest close, FramedRequest lenient_req (x ++ data) full rest close.
Proof.
  intros H U (full&r&c&R). destruct (body_at_head _ _ _ _ _ _ H R) as (b&tr&f&A).
  exact (U b tr f r A).
Qed.
Lemma short_input x q data :
  header x q [] -> unfinished q data -> incomplete (x ++ data).
Proof.
  intros H U (r&rest&c&R). apply (not_complete _ _ _ H U).
  exists r,rest,c. eapply request_mono; [|exact R]. apply profile_le_lenient_req. reflexivity.
Qed.
Lemma cannot_extend x q data :
  header x q [] -> (forall more, unfinished q (data ++ more)) -> impossible (x ++ data).
Proof.
  intros H U (y&r&rest&c&R). rewrite <- app_assoc in R.
  apply (short_input _ _ _ H (U y)). exists r,rest,c. exact R.
Qed.

(** The early branch has evidence of its own even when asking the
    complete-message predicate would be premature. *)
Theorem empty_before_completion c x q :
  deny_head x q -> unfinished q [] ->
  ~ missing_host x /\ SRun c sfresh (closed (opened x q)) /\
  vgroups (closed (opened x q)) = [[bad]] /\
  accounted [Refused 400 (req_method q)] [[bad]] (rser bad).
Proof.
  intros D U. destruct (open_head c _ _ (proj1 D)) as [R V].
  destruct (deny_before_continue _ _ _ R V eq_refl D) as (P&_&G&A&_).
  split.
  - intros (r&rest&k&F&_). apply (not_complete _ _ _ (proj1 D) U).
    exists r,rest,k. now rewrite app_nil_r.
  - split; [exact (srun_trans _ _ _ _ R P)|]. split; [exact G|exact A].
Qed.

Definition head_case c x q data why e :=
  header x q [] /\ ~ empty_target q /\ Owed q (indicates (req_fields q)) /\
  SRun c sfresh (finish (opened x q) data e) /\
  record_failure why c (opened x q) q data e (finish (opened x q) data e).
Theorem continue_then_error c x q data why e :
  header x q [] -> ~ empty_target q -> Owed q (indicates (req_fields q)) ->
  why <> EmptyAuthority -> failure why e (x ++ data) q ->
  head_case c x q data why e.
Proof.
  intros H N O X F. destruct (open_head c _ _ H) as [R V].
  pose proof (refusal_after_continue _ _ _ _ data _ R V eq_refl O X F) as K.
  split; [exact H|]. split; [exact N|]. split; [exact O|].
  split; [exact (srun_trans _ _ _ _ R (proj1 (proj2 K)))|exact K].
Qed.

Definition line (text : bytes) := text ++ [CR;LF].
Definition post := B "POST".
Definition expectation := (B "expect",B "100-continue").
Definition fixed host := mkRequest post (B "/") (1,1)
  [(s_host,host);(s_content_length,B "2");expectation] [] [].
Definition chunked := mkRequest post (B "/") (1,1)
  [(s_host,B "a");(s_transfer_encoding,s_chunked);expectation] [] [].
Definition start host framing :=
  line (B "POST / HTTP/1.1") ++ line (B "host:" ++ host) ++ line framing ++
  line (B "expect:100-continue") ++ [CR;LF].
Definition counted host := start host (B "content-length:2").
Definition chunks := start (B "a") (B "transfer-encoding:chunked").

Lemma fixed_head host : host = B "a" \/ host = [] \/ host = B ":80" ->
  header (counted host) (fixed host) [].
Proof.
  intros [-> | [-> | ->]]; unfold header;
    split; [apply (head_loop_sound _ 100); vm_compute; reflexivity|..].
  all: try (apply (head_loop_sound _ 100); vm_compute; reflexivity).
  all: split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|];
    split; [vm_compute; reflexivity|]; exists false;
    apply (Body_framing _ _ _ (B "xy") (B "xy") [] [] _);
    apply (body_exec_sound _ 10); vm_compute; reflexivity.
Qed.
Lemma chunk_head : header chunks chunked [].
Proof.
  unfold header. split; [apply (head_loop_sound _ 100); vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  exists false. apply (Body_framing _ _ _ [x30;CR;LF;CR;LF] [] [] [] _).
  apply (body_exec_sound _ 10). vm_compute. reflexivity.
Qed.

Theorem truncated_example c :
  head_case c (counted (B "a")) (fixed (B "a")) (B "x") Truncated EFin.
Proof.
  apply continue_then_error; [apply fixed_head; auto| | |discriminate|].
  - unfold empty_target. vm_compute. discriminate.
  - repeat split; vm_compute; reflexivity.
  - split; [vm_compute; reflexivity|]. apply short_input with (q:=fixed (B "a")).
    + apply fixed_head; auto.
    + intros b tr f r. vm_compute. discriminate.
Qed.

Theorem corrupt_example c suffix :
  head_case c chunks chunked (x47::CR::LF::suffix) Corrupt EOpen.
Proof.
  apply continue_then_error; [exact chunk_head| | |discriminate|].
  - unfold empty_target. vm_compute. discriminate.
  - repeat split; vm_compute; reflexivity.
  - split; [vm_compute; reflexivity|]. eapply cannot_extend; [exact chunk_head|].
    intros more b tr f r. vm_compute. discriminate.
Qed.

Theorem empty_example c host :
  host = [] \/ host = B ":80" ->
  Owed (fixed host) (indicates (req_fields (fixed host))) /\
  ~ missing_host (counted host) /\
  SRun c sfresh (closed (opened (counted host) (fixed host))) /\
  vgroups (closed (opened (counted host) (fixed host))) = [[bad]] /\
  accounted [Refused 400 post] [[bad]] (rser bad).
Proof.
  intros X. split; [destruct X as [-> | ->]; repeat split; vm_compute; reflexivity|].
  apply empty_before_completion.
  - split; [apply fixed_head; auto|].
    destruct X as [-> | ->]; vm_compute; reflexivity.
  - destruct X as [-> | ->]; intros b tr f r; vm_compute; discriminate.
Qed.

Example absolute_nonempty :
  ~ empty_target (mkRequest post (B "http://example.org/") (1,1)
    [(s_host,[])] [] []).
Proof. eapply absolute_wins; [reflexivity|discriminate]. Qed.

(** A later loss does not retract a committed interim response.
    Shutdown without an error is possible, with no final group. *)
Theorem loss_after_hint c s q x :
  vacant s q -> Owed q (indicates (req_fields q)) -> s_end s = EOpen ->
  exists u, SRun c s u /\ s_in u = s_in s ++ x /\ s_end u = ELost /\ s_write u = WGone /\
    s_out u = s_out s ++ rser hint /\ s_log u = s_log s /\ vdone u = s_done s.
Proof.
  intros V O E. pose proof (after_hint c _ _ x ELost V O E) as P.
  exists (gone (HFH1CloseAudit.half (pending s x ELost))).
  split.
  - eapply SR_step; [eapply SR_step; [exact P|apply W_shut; discriminate]|apply W_gone; reflexivity].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    destruct V as (_&_&_&_&A).
    change (s_done s + (if pre_final (s_pre s ++ [pair100]) then 1 else 0) = s_done s).
    rewrite A. change (s_done s + 0 = s_done s). lia.
Qed.


(** Every client-visible response is associated with the same request
    position, and the group's final response closes HTTP. *)
Theorem client_group ro e i q tail :
  Answers ro e i [q] ((rser hint ++ rser bad) ++ tail)
    [(i,hint);(i,bad)] ([],CStop).
Proof.
  assert (W : Wrote (req_method q) (offers_upgrade q) [hint;bad]
               (rser hint ++ rser bad) false CClose).
  { eapply W_interim; [apply hint_wire|reflexivity|reflexivity|].
    apply bare_wrote. now left. }
  exact (wrote_all ro e i q _ _ _ _ tail W ltac:(discriminate)).
Qed.

Theorem immutable_group c s t :
  s_write s = WGone -> SRun c s t ->
  vgroups t = vgroups s /\ vdone t = vdone s /\ s_out t = s_out s /\ s_log t = s_log s.
Proof.
  intros G R. assert (W : s_write t = WGone /\ vgroups t = vgroups s /\
     vdone t = vdone s /\ s_out t = s_out s /\ s_log t = s_log s).
  { induction R as [|s0 u P [W F] K]; [auto|].
    destruct K as [| | | | | | |v w A [N|[N|N]]| |]; try congruence.
    exact (conj W F). }
  tauto.
Qed.

Module E := HFIngressExpect.
Definition notice := E.SendFinal (HFStatus.to_resp bad)
  HFRequestPolicyFields.Close (Some HFRequestPolicyFields.Close).
Definition at_head r final := empty_target r /\ final = HFStatus.to_resp bad.
Lemma notice_ends lv x q h :
  E.history lv None false at_head x q h ->
  ~ In E.Interrupted h -> ~ E.answered h ->
  (E.paid None x q h \/ at_head (bare q) (HFStatus.to_resp bad)) ->
  E.settled lv None false at_head x q (notice :: h).
Proof.
  intros H N A O. split.
  - apply E.more; [assumption|]. split; [assumption|]. split; [assumption|].
    change (200 <= status (HFStatus.to_resp bad) < 600) with (200 <= 400 < 600).
    change (300 <= status (HFStatus.to_resp bad)) with (300 <= 400).
    split; [lia|]. split; [lia|]. split.
    + destruct O as [P|P]; [now left|right].
      split; [assumption|]. change (200 <= 400 < 600 /\ (req_method q = s_CONNECT -> 300 <= 400)).
      lia.
    + intros _ _. reflexivity.
  - assert (A' : E.answered (notice :: h)).
    { unfold E.answered,notice. eexists _,_,_. now left. }
    right. split; [now left|auto].
Qed.

Theorem recorded_history c x q data why e :
  head_case c x q data why e ->
  E.settled (k_lv c) None false at_head x q [notice;E.Receive data;E.Local100] /\
  ~ In E.Processed [notice;E.Receive data;E.Local100] /\
  s_out (finish (opened x q) data e) = rser hint ++ rser bad.
Proof.
  intros [H [_ [O [_ K]]]]. split.
  - apply notice_ends.
    + apply E.more.
      * apply E.more; [eapply E.start; exact H|].
        split; [cbn; tauto|]. split; [intros (?&?&?&[])|].
        split; [intros [[]|(?&?&[])]|]. split; [|constructor].
        exists []. split; [exact H|]. split; [discriminate|].
        apply HA_continue; [exact (proj1 (proj2 O))|discriminate].
      * split; [cbn; intuition discriminate|]. right. intros _. left. now left.
    + cbn. intuition discriminate.
    + intros (?&?&?&[J|[J|[]]]); discriminate.
    + left. right. intros _. left. right. now left.
  - split; [cbn [notice In]; intuition discriminate|].
    exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 K)))))))).
Qed.
Theorem early_history lv x q : deny_head x q ->
  E.settled lv None false at_head x q [notice] /\
    ~ E.sent100 [notice] /\ says_close (rsp_fields bad) = true.
Proof.
  intros D. split.
  - apply notice_ends.
    + eapply E.start; exact (proj1 D).
    + cbn; tauto.
    + intros (?&?&?&[]).
    + right. split; [exact (proj2 (before_body _ _ D))|reflexivity].
  - split; [intros [[J|[]]|(?&?&[J|[]])]; discriminate|reflexivity].
Qed.
