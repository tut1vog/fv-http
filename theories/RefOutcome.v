(** What the last action of a run is.

    [traced] covers the completed exchanges after which the connection
    stays open.  Here every action the loop can take next, or be cut off
    in, is matched with the events [HFIngressExpect] allows at that point. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response SpRun Mono HFContext HFOctets HFStatus
  HFServerRead HFServerConn HFSeq HFGiven HFH1Detail HFIngress HFIngressRun HFIngressDecision
  HFRequestPolicyFields HFIngressDecisionRun HFIngressReview HFIngressChecked HFIngressLines
  HFIngressExpect HFIngressTransaction HFSwitch.
From FvHttp Require Import RefPolicy RefServer RefRender RefLife RefSwitch RefIngress RefVerdict RefTrace.
Import ListNotations.
Local Abbreviation asked := HFIngressTransaction.message.
Local Abbreviation story := (history Should None false on_head).
Local Abbreviation settled_story := (settled Should None false on_head).

(** An exchange whose head is recognized and which has not been answered. *)
Record begun b q pre post p : Prop := {
  be_recognized : recognition q b pre (b ++ concat pre);
  be_story : story (b ++ concat pre) q (arriving post (sent p)) }.
Definition unowed b q pre post p := paid None (b ++ concat pre) q (arriving post (sent p)).

Lemma arriving_calm post p e : In e (arriving post (sent p)) ->
  e = Local100 \/ e = AwaitContent \/ exists y, e = Receive y.
Proof. intros I. destruct (arriving_in _ _ _ I) as [J|J]; [left; now apply (sent_only p)|auto]. Qed.
Lemma arriving_open post p : let h := arriving post (sent p) in
  ~ In Interrupted h /\ ~ In Processed h /\ ~ answered h.
Proof.
  cbv zeta. repeat split.
  - intros T. destruct (arriving_calm _ _ _ T) as [J|[J|[? J]]]; discriminate.
  - intros T. destruct (arriving_calm _ _ _ T) as [J|[J|[? J]]]; discriminate.
  - intros (? & ? & ? & T). destruct (arriving_calm _ _ _ T) as [J|[J|[? J]]]; discriminate.
Qed.

(** ** Refusals on the head *)

Lemma policy_bare q : policy (bare q) = policy q.
Proof. reflexivity. Qed.
Lemma head_only q r : on_head q r -> on_head (bare q) r.
Proof.
  intros (f & [(K & p & u & P & A & ->)|(U & ->)]); exists f; [left|right; auto].
  split; [exact K|]. exists p,(rser (problem_reply (req_method q) true p)).
  split; [now rewrite policy_bare|]. unfold reply. rewrite policy_bare, P. split; reflexivity.
Qed.

Lemma final_on_head b q pre post p r : begun b q pre post p -> on_head q r ->
  200 <= status r < 600 -> (req_method q = s_CONNECT -> 300 <= status r) ->
  settled_story (b ++ concat pre) q (SendFinal r Close (Some Close) :: arriving post (sent p)).
Proof.
  intros [R S] O B C. destruct (arriving_open post p) as (NI & NP & NA). split.
  - constructor; [exact S|]. split; [exact NI|]. split; [exact NA|]. split; [exact B|].
    split; [exact C|]. split; [right; split; [now apply head_only|auto]|]. intros _ _. reflexivity.
  - right. split; [left; do 3 eexists; now left|intros _ _; do 3 eexists; now left].
Qed.

(** ** The cases *)

Definition answers a r u := reply (asked a) (must_close a) = (r,u,keep (must_close a)) /\
  says_close (rsp_fields r) = must_close a.

Inductive ending_with f t e x p ps qs : bytes -> cont -> Prop :=
| X_continue q pre : p = None -> expecting x q ->
    (forall q' d, reads x q' -> header x q' d -> begun (buffer t) q' pre [] (Some q) /\ unowed (buffer t) q' pre [] (Some q)) ->
    ending_with f t e x p ps qs (rser interim100) (Again x (Some q))
| X_turn a r u z n : ref_complete (buffer t) a -> turn f p a (told p ++ wire f r u) ->
    answers a r u -> buffer t ++ arrived a = x -> remainder a = z ->
    n = (if must_close a then Last else Again z None) ->
    ending_with f t e x p ps qs (wire f r u) n
| X_head q pre post r u c : begun (buffer t) q pre post p -> ps ++ qs = pre ++ post ->
    on_head q (to_resp (RefRender.message f r)) -> says_close (rsp_fields r) = true ->
    reply q true = (r,u,CClose) \/ (early_upload q = true /\ r = early413) ->
    settled_story (buffer t ++ concat pre) q
      (SendFinal (to_resp (RefRender.message f r)) Close (Some Close) :: arriving post (sent p)) ->
    Wrote (req_method q) (offers_upgrade q) [RefRender.message f r] (wire f r u) false CClose ->
    c = Last -> ending_with f t e x p ps qs (wire f r u) c
| X_refuse st : sound_verdict e x (SRefuse (Some st)) ->
    ending_with f t e x p ps qs (wire f (bare_answer st) (rser (bare_answer st))) Last
| X_switch q z c r u pre post : p = None -> begun (buffer t) q pre post p -> ps ++ qs = pre ++ post ->
    settled_story (buffer t ++ concat pre) q (Processed :: arriving post []) ->
    sound_verdict EOpen x (SRead q z c) -> eligible identity refuses q (Accepted (req_body q)) ->
    reply q c = (r,u,CTunnel) -> SwitchOk q [RefRender.message f r] ->
    Wrote (req_method q) (offers_upgrade q) [RefRender.message f r] (wire f r u) false CTunnel ->
    ending_with f t e x p ps qs (wire f r u) (Handoff z).

Lemma begin b x p ps qs q d : pending b x p ps qs -> reads x q -> header x q d ->
  exists pre post, ps ++ qs = pre ++ post /\ begun b q pre post p /\
    ((p = None -> ~ due x q) -> unowed b q pre post p).
Proof.
  intros P E H. destruct (recognized _ _ _ _ _ _ _ P E H) as (pre & post & F & R & _ & S & Y).
  exists pre,post. split; [exact F|]. split; [now split|exact Y].
Qed.

Lemma switch_silent q cl r u : reply q cl = (r,u,CTunnel) ->
  policy q = None /\ (req_method q = s_CONNECT \/ can_upgrade q = true).
Proof.
  unfold reply. destruct (policy q); [cbv zeta; destruct cl; discriminate|].
  destruct (bytes_eqb (req_method q) s_CONNECT) eqn:M; [intros _; split; [reflexivity|left; now apply bytes_eqb_eq]|].
  destruct (can_upgrade q); [auto|].
  destruct (bytes_eqb (req_method q) s_HEAD); [destruct cl; discriminate|].
  destruct (_ && _); unfold plain; cbv zeta; destruct cl; discriminate.
Qed.
Lemma accepted_payload q : policy q = None -> connect_payload q = false.
Proof.
  unfold policy. destruct (destination q); try discriminate.
  destruct (connect_payload q); [|reflexivity].
  destruct (supported _), (bytes_eqb (req_method q) s_CONNECT && _); discriminate.
Qed.

Lemma req_header x q z c : Req lenient_req x q z c -> exists d, header x q d.
Proof.
  intros R. destruct R as [x m t j v fs d b tr r f c H V T O C B P].
  exists d. unfold header. cbn. repeat split; auto. exists f. exact (reqbody_framing _ _ _ _ _ _ _ _ _ B).
Qed.

Lemma payload_refused q cl r u k : connect_payload q = true -> reply q cl = (r,u,k) ->
  exists p, policy q = Some p /\ r = problem_reply (req_method q) cl p /\ u = rser r /\ k = keep cl.
Proof.
  intros K. unfold reply. destruct (policy q) as [p|] eqn:P.
  - intros [= <- <- <-]. eauto.
  - apply accepted_payload in P. congruence.
Qed.

Theorem next_action f t e x p ps qs w n : pending (buffer t) x p ps qs ->
  drive_with f e x p = Output w n -> ending_with f t e x p ps qs w n.
Proof.
  intros P D. destruct (push_does _ _ _ _ _ _ D) as [q -> X|q -> E Pr U|q z c r u E Ow cl A|q z c r u -> E Ow A|st E].
  - apply (X_continue _ _ _ _ _ _ _ q ps); [reflexivity|exact X|].
    destruct P as (Q & Y & ->). cbn [concat] in Y. rewrite app_nil_r in Y. intros q' d R H.
    assert (P' : pending (buffer t) x (Some q) ps []).
    { split; [exact Q|]. split; [cbn [concat]; now rewrite app_nil_r|now rewrite <- Y]. }
    destruct (recognized _ _ _ _ _ _ _ P' R H) as (pre & post & F & G & L & S & V).
    rewrite (L ltac:(discriminate)) in F,S,V. rewrite !app_nil_r in F. subst pre.
    split; [now split|exact (V ltac:(discriminate))].
  - destruct (preview_head _ _ Pr) as (d & H & B).
    destruct (waiting_header_of _ _ _ _ (waits_open _ _ E) H) as (q' & L & F & G & M).
    assert (Z : exists d', header x q d').
    { exists d. destruct G as (G1 & G2). split.
      - rewrite <- F in G1. unfold line_of in L. injection L as -> -> ->. exact G1.
      - rewrite <- F in G2. injection L as -> -> ->. exact G2. }
    destruct Z as (d' & Z).
    assert (R : reads x q) by (exists d; exact H).
    destruct (begin _ _ _ _ _ _ _ P R Z) as (pre & post & X & Y & _).
    assert (O : on_head q (to_resp (RefRender.message f early413))) by (exists f; right; auto).
    assert (N : req_method q = s_POST_h).
    { apply andb_true_iff in U as [_ U]. now apply bytes_eqb_eq. }
    apply (X_head _ _ _ _ _ _ _ q pre post early413 (rser early413)); [exact Y|exact X|exact O|reflexivity|right; auto| | |reflexivity].
    + apply final_on_head; [exact Y|exact O|cbn [to_resp status]; rewrite same_status; cbn; lia|].
      rewrite N. discriminate.
    + apply rendered_wrote, W_final; [|reflexivity|discriminate].
      assert (K : rser_ok (req_method q) early413 = true) by (rewrite N; reflexivity).
      pose proof (octets_of _ _ K) as W. unfold tunnel in W. rewrite N in W |- *. exact W.
  - destruct (connect_payload q) eqn:K.
    + destruct (payload_refused _ _ _ _ _ K A) as (pr & Pq & -> & -> & _).
      unfold cl, connection_close in *. rewrite K in *. cbn [orb] in *.
      pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as Q.
      destruct (req_header _ _ _ _ Q) as (d & H).
      destruct (begin _ _ _ _ _ _ _ P (read_reads _ _ _ _ _ E) H) as (pre & post & X & Y & _).
      assert (M : req_method q = s_CONNECT).
      { unfold connect_payload in K. apply andb_true_iff in K as [K _]. now apply bytes_eqb_eq. }
      assert (O : on_head q (to_resp (RefRender.message f (problem_reply (req_method q) true pr)))).
      { exists f. left. split; [exact K|]. exists pr,(rser (problem_reply (req_method q) true pr)).
        split; [exact Pq|]. split; [exact A|reflexivity]. }
      apply (X_head _ _ _ _ _ _ _ q pre post (problem_reply (req_method q) true pr) (rser (problem_reply (req_method q) true pr)));
        [exact Y|exact X|exact O|destruct pr; reflexivity|left; exact A| | |reflexivity].
      * destruct (reply_range q true _ _ A) as [B C].
        apply final_on_head; [exact Y|exact O|..]; cbn [to_resp status]; rewrite same_status; assumption.
      * apply rendered_wrote. exact (proj1 (problem_good q true pr)).
    + unfold cl, connection_close in *. rewrite K in *. cbn [orb] in *.
      destruct (served _ _ _ _ _ _ _ _ _ f _ _ P E K Ow A) as (a & C & T & M & Re & Mc & Ar).
      apply (X_turn _ _ _ _ _ _ _ a r u z); [exact C|exact T| |exact Ar|exact Re|now rewrite Mc].
      unfold answers. rewrite M, Mc. split; [exact A|].
      destruct (reply_good _ _ _ _ _ A) as [_ [[_ L]|[L _]]]; [exact L|destruct c; discriminate].
  - destruct (switch_silent _ _ _ _ A) as [Pq W]. pose proof (accepted_payload _ Pq) as K.
    pose proof (proj1 (payload_compatible q) K) as C.
    unfold connection_close in A. rewrite K in A. cbn [orb] in A.
    pose proof (Req_mono _ _ (profile_le_lenient_req reader eq_refl) _ _ _ _ (read_req _ _ _ _ _ E)) as Q.
    destruct (req_header _ _ _ _ Q) as (d & H).
    destruct (begin _ _ _ _ _ _ _ P (read_reads _ _ _ _ _ E) H) as (pre & post & X & Y & V).
    specialize (V (fun _ => whole_free _ _ _ _ _ E K Ow)).
    destruct (reply_good _ _ _ _ _ A) as [G [[L _]|[_ Sw]]]; [destruct c; discriminate|].
    destruct (arriving_open post None) as (NI & NP & NA). cbv zeta in *. cbn [sent] in *.
    apply (X_switch _ _ _ _ _ _ _ q z c r u pre post); [reflexivity|exact Y|exact X| | | |exact A|now apply rendered_switch|now apply rendered_wrote].
    + split; [|right; split; [now apply paid_more|]].
      * constructor; [exact (be_story _ _ _ _ _ Y)|]. split; [exact NI|]. split; [exact V|]. split; [exact NP|].
        rewrite arriving_input. cbn [HFIngressExpect.input]. rewrite <- app_assoc, <- concat_app, <- X, concat_app.
        destruct P as (_ & P & _). rewrite <- P. exists z,c. now apply (common _ _ _ _ _ C).
      * intros [[T|T]|(? & ? & [T|T])]; try discriminate; exfalso;
          destruct (arriving_in _ _ _ T) as [[]|[T'|[? T']]]; discriminate.
    + apply read_checked_lines; [exact (read_open _ _ _ _ _ E)|exact C].
    + pose proof (treat_ok q C (connect_body _ _ _ _ Q)) as T. unfold treat in T. now rewrite Pq in T.
  - apply X_refuse. exact (refused_checked _ _ _ E).
Qed.

(** ** Waiting, the end, and interruption *)

Theorem reading_on b x p ps qs e : pending b x p ps qs -> drive e x p = Pull ->
  e = EOpen /\ sound_verdict EOpen x SWait /\
  forall q d, reads x q -> header x q d ->
    exists pre post, ps ++ qs = pre ++ post /\ begun b q pre post p /\ unowed b q pre post p.
Proof.
  intros P D. assert (E : server_says reader e x = SWait).
  { unfold drive, server in D. destruct (server_says reader e x) as [q z c|[st|]| |]; try discriminate; [|reflexivity].
    unfold dispatch in D. destruct (reply _ _) as [[r u] k]. destruct (owes_100 q p); [discriminate|].
    destruct k, (connection_close q c), p; discriminate. }
  assert (O : e = EOpen).
  { revert E. unfold server_says. destruct (spec reader x); try discriminate.
    destruct e; [reflexivity|destruct (blank x); discriminate..]. }
  subst e. split; [reflexivity|]. split; [now apply waited_checked|]. intros q d R H.
  destruct (begin _ _ _ _ _ _ _ P R H) as (pre & post & X & Y & V). exists pre,post.
  split; [exact X|]. split; [exact Y|]. apply V. intros ->.
  rewrite <- (app_nil_r x) in R. exact (quiet_free _ _ _ D R).
Qed.

Theorem leaving f b x p ps qs e : pending b x p ps qs -> drive_with f e x p = Disconnect ->
  e <> EOpen /\ blank x = true.
Proof.
  intros P D. unfold drive_with, server in D.
  destruct (server_says reader e x) as [q z c|[st|]| |] eqn:E; try discriminate.
  - unfold dispatch in D. destruct (reply _ _) as [[r u] k] eqn:A. destruct (owes_100 q p); [discriminate|].
    destruct (reply_good _ _ _ _ _ A) as [_ [[-> _]|[-> _]]]; [destruct (connection_close q c); discriminate|].
    destruct p as [h|]; [|discriminate]. exfalso.
    pose proof (pending_reads _ _ _ _ _ P _ _ eq_refl (read_reads _ _ _ _ _ E)) as B.
    destruct P as (_ & _ & X & V & M & _). destruct (switch_silent _ _ _ _ A) as [_ [N|N]].
    + apply M. change (req_method (bare h) = s_CONNECT). now rewrite <- B.
    + unfold can_upgrade in N. rewrite !andb_true_iff in N. destruct N as [[[[_ N] _] _] _].
      apply negb_true_iff in N. change (expects_continue (bare q) = false) in N. rewrite B in N.
      change (expects_continue h = false) in N. congruence.
  - destruct (says_status _ _ _ _ E) as (? & ? & _). discriminate.
  - unfold wait_with in D. destruct p; [discriminate|]. destruct (preview x), (early_reply x) as [[? []]|]; discriminate.
  - revert E. unfold server_says. destruct (spec reader x); try discriminate.
    destruct e; [discriminate|destruct (blank x); [split; [discriminate|reflexivity]|discriminate]..].
Qed.

(** A connection lost at any point leaves no obligation behind. *)
Theorem cut_off b q pre post p : begun b q pre post p ->
  settled_story (b ++ concat pre) q (Interrupted :: arriving post (sent p)).
Proof. intros [_ S]. apply can_interrupt; [exact S|apply arriving_open]. Qed.
