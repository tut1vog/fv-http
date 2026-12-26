(** RFC 9112 §9.3.2. Distinguish a final status line from completion
    of its response. The first waiting position owns that line. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFMethod HFClient
  HFOctets HFServerRead HFClientRead HFClientConn HFPipe HFH1CoverageLifecycle.
Import ListNotations.

Definition final_line x :=
  exists line rest minor st reason,
    pline (rp_base rlenient) PStart x = LOk line rest /\
    StatusLine rlenient line (1,minor) st reason /\ 200 <= st < 600.

(** A receiver recognizing the fixed-width code before completion of
    a strict status line can already use it for this timing condition.
    The ordinary response reader must still validate the whole line. *)
Definition final_code x :=
  final_line x \/
  exists v code rest, matches HTTP_version v /\ fst (version_of v) = 1 /\
    matches status_code code /\ 200 <= decimal_value code < 600 /\
    x = v ++ SP :: code ++ rest.

Definition paced lv reg failed recovers k :=
  (failed = true -> length (c_sent k) = 1 -> c_wait k = []) /\
  (obeys lv Should -> recovers = false ->
    forall i q, nth_error (c_wait k) i = Some q ->
    c_idempotent (classify reg (req_method q)) = true \/
    (i = 0 /\ final_code (c_in k))).

Lemma old_pace lv reg failed recovers k :
  Pace lv reg failed recovers k -> paced lv reg failed recovers k.
Proof.
  intros [A B]. split; [exact A|]. intros L R i q N.
  left. apply (B L R). now apply nth_error_In in N.
Qed.

Theorem outstanding reg failed k i q :
  paced Should reg failed false k ->
  nth_error (c_wait k) i = Some q ->
  c_idempotent (classify reg (req_method q)) = false ->
  i = 0 /\ final_code (c_in k).
Proof.
  intros [_ P] Q E. destruct (P I eq_refl _ _ Q); congruence || assumption.
Qed.

Definition opening k failed :=
  c_mode k = MClosed /\
  match failed with true => Failed k | false => ServerClosed k end.

Inductive on_new c reg failed recovers : cconn -> Prop :=
| connect : on_new c reg failed recovers cfresh
| activity s t :
    on_new c reg failed recovers s ->
    KStep c s t ->
    (length (c_sent s) < length (c_sent t) -> paced (c_lv c) reg failed recovers s) ->
    on_new c reg failed recovers t.

Lemma old_path c reg failed recovers k :
  PRun c reg failed recovers cfresh k -> on_new c reg failed recovers k.
Proof.
  induction 1; [constructor|]. destruct H0 as [S A].
  eapply activity; [exact IHPRun|exact S|]. intros L. now apply old_pace, A.
Qed.

Lemma after_close c reg recovers t :
  PRun c reg true recovers cfresh t -> on_new c reg false recovers t.
Proof.
  induction 1 as [|s t _ IH [A B]]; [constructor|].
  eapply activity; [exact IH|exact A|].
  intros L. apply old_pace. split; [discriminate|exact (proj2 (B L))].
Qed.

Theorem explicit_not_failed k failed :
  opening k failed -> (failed = false <-> ServerClosed k).
Proof.
  intros [_ H]. destruct failed; cbn in *.
  - split; [discriminate|]. intros E. contradiction (failed_closed_differ _ H E).
  - tauto.
Qed.

Definition retrying c reg kn again recovers k plan failed t :=
  KRun c cfresh k /\ opening k failed /\
  RetryPlan (c_lv c) reg kn again k plan /\
  on_new c reg failed recovers t /\ Resends k plan t.

Theorem old_retry c reg kn again recovers k plan t :
  RetryRun c reg kn again recovers k plan t ->
  exists failed, retrying c reg kn again recovers k plan failed t.
Proof.
  intros (K & M & [F|E] & P & R & S).
  - exists true. split; [exact K|]. split; [split; assumption|].
    split; [exact P|]. split; [now apply old_path|exact S].
  - exists false. split; [exact K|]. split; [split; assumption|].
    split; [exact P|]. split; [|exact S].
    now apply after_close.
Qed.

Theorem second_after_failure k failed lv reg recovers s :
  opening k failed -> Failed k -> paced lv reg failed recovers s ->
  length (c_sent s) = 1 -> c_wait s = [].
Proof.
  intros O F [P _] L. destruct failed; [auto|].
  exfalso. apply (failed_closed_differ _ F).
  exact (proj1 (explicit_not_failed _ _ O) eq_refl).
Qed.

(** A complete retry sends the entire selected list. A failed or still
    running new connection may have issued only a prefix. *)
Definition finished_retry c reg kn again recovers k plan failed t :=
  retrying c reg kn again recovers k plan failed t /\
  RetryOf k plan (c_sent t) /\ c_left t = [].

Theorem all_eligible c reg kn again recovers k plan failed t j q :
  finished_retry c reg kn again recovers k plan failed t ->
  c_lv c = Should -> c_owner k <= j -> nth_error (c_sent k) j = Some q ->
  MayRetry Should reg HFClient.RClient (kn j) (again j) q ->
  exists i, nth_error plan i = Some j /\ nth_error (c_sent t) i = Some q.
Proof.
  intros [[_ [_ [[_ [_ A]] _]]] [R _]] L J Q Y.
  rewrite L in A. specialize (A I j q J Q Y).
  apply In_nth_error in A as [i E]. exists i. split; [exact E|].
  revert i E. clear Y. unfold RetryOf in R.
  induction R; intros [|i] E; try discriminate.
  - injection E as ->. cbn. congruence.
  - apply IHR. exact E.
Qed.

(** Each affected downstream connection has its own queue. No order is
    imposed between independent connections. This trace projects just
    the outstanding relay and close operations. *)
Inductive event := Forward (id : nat) (r : response) | Shutdown (id : nat).
Fixpoint per_peer (id : nat) (es : list event) :=
  match es with
  | [] => []
  | e :: rest =>
    let owner := match e with Forward j _ | Shutdown j => j end in
    if id =? owner then e :: per_peer id rest else per_peer id rest
  end.

Definition received id (xs : list (nat * response)) :=
  map snd (filter (fun pair => id =? fst pair) xs).
Definition fallback lv (forward : nat -> response -> response -> Prop) xs affected es :=
  lv = Should ->
  (forall id r, In (id,r) xs -> In id affected) /\
  forall id, In id affected ->
    exists ys, Forall2 (forward id) (received id xs) ys /\
       per_peer id es = map (Forward id) ys ++ [Shutdown id].

Theorem before_close forward xs affected es id :
  fallback Should forward xs affected es -> In id affected ->
  exists ys, Forall2 (forward id) (received id xs) ys /\
    per_peer id es = map (Forward id) ys ++ [Shutdown id] /\
    ~ In (Shutdown id) (map (Forward id) ys).
Proof.
  intros F A. destruct (proj2 (F eq_refl) id A) as (ys&R&E).
  exists ys. split; [exact R|]. split; [exact E|].
  intros H. apply in_map_iff in H as [r [B _]]. discriminate.
Qed.

Theorem shutdown_required forward xs affected es id :
  fallback Should forward xs affected es -> In id affected ->
  length (per_peer id es) = S (length (received id xs)).
Proof.
  intros F A. destruct (before_close _ _ _ _ _ F A) as (ys&R&->&_).
  rewrite length_app, length_map. cbn [length].
  assert (E : length (received id xs) = length ys) by (induction R; cbn; congruence).
  lia.
Qed.

Example other_peer_first r :
  fallback Should (fun _ a b => a = b) [(1,r);(2,r)] [1;2]
    [Forward 2 r; Shutdown 2; Forward 1 r; Shutdown 1].
Proof.
  intros _. split.
  - intros id p [E|[E|[]]]; injection E as <- <-; cbn; auto.
  - intros id [<-|[<-|[]]]; exists [r]; split; [repeat constructor|reflexivity|repeat constructor|reflexivity].
Qed.
Example premature_close forward r :
  ~ fallback Should forward [(1,r)] [1] [Shutdown 1; Forward 1 r].
Proof.
  intros F. destruct (before_close _ _ _ _ _ F (or_introl eq_refl)) as ([|y ys]&R&E&_).
  - inversion R.
  - discriminate.
Qed.

From FvHttp Require Import HFUri HFMultiEx.
From Stdlib Require String.
Import String.StringSyntax.
Definition status_only := B "HTTP/1.1 200 OK" ++ [CR;LF].
Definition pending_post := mkCconn status_only status_only EOpen
  [q_post] [q_post] [] [] [] MSend.

Example after_status :
  paced Should no_ext false false pending_post /\
  ~ Pace Should no_ext false false pending_post.
Proof.
  split; [|exact no_pipe_after_post].
  split; [discriminate|]. intros _ _ [|[|i]] q E; try discriminate.
  right. split; [reflexivity|].
  left. exists (B "HTTP/1.1 200 OK"), [], 1, 200, (B "OK").
  split; [reflexivity|]. split; [apply statusline_exec_sound; reflexivity|lia].
Qed.

Example explicit_permission :
  paced Should no_ext false false (waiting [q_get]) /\
  ~ paced Should no_ext true true (waiting [q_get]).
Proof.
  split; [apply old_pace; exact pipe_after_get|].
  intros [F _]. discriminate (F eq_refl eq_refl).
Qed.

Example still_pending :
  retrying cl2 no_ext kn0 first_time false gone_k [0;1] true again_k /\
  ~ finished_retry cl2 no_ext kn0 first_time false gone_k [0;1] true again_k.
Proof.
  destruct retry_run_witness as [R [F _]].
  destruct (old_retry _ _ _ _ _ _ _ _ R) as [failed A].
  destruct failed.
  - split; [exact A|]. intros [_ [_ L]]. vm_compute in L. discriminate.
  - exfalso. apply (failed_closed_differ _ F). exact (proj2 (proj1 (proj2 A))).
Qed.

Example before_reason : final_code (B "HTTP/1.1 204").
Proof.
  right. exists (B "HTTP/1.1"), (B "204"), [].
  split; [apply matchb_spec; reflexivity|]. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|].
  split; [change (200 <= 204 < 600); lia|reflexivity].
Qed.

From FvHttp Require Import HFSeq.

Lemma to_client c reg failed recovers t :
  on_new c reg failed recovers t -> KRun c cfresh t.
Proof. induction 1; [constructor|eapply KR_step; eauto]. Qed.

Lemma sent_position qs x :
  Texts qs x -> forall i q, nth_error qs i = Some q ->
  exists pre wire post close,
    x = pre ++ wire ++ post /\ Texts (firstn i qs) pre /\
    ReqOctets strict wire q close /\ Texts (skipn (S i) qs) post.
Proof.
  induction 1 as [|p u c ps v U V IH]; intros [|i] q N; try discriminate.
  - injection N as ->. exists [],u,v,c. split; [reflexivity|]. split; [constructor|]. auto.
  - destruct (IH i q N) as (a&b&d&k&->&A&B&D).
    exists (u ++ a),b,d,k. split; [apply app_assoc|].
    split; [eapply X_cons; eauto|]. auto.
Qed.

Theorem sent_retry c reg kn again recovers k plan failed t j q :
  finished_retry c reg kn again recovers k plan failed t ->
  c_lv c = Should -> c_owner k <= j -> nth_error (c_sent k) j = Some q ->
  MayRetry Should reg HFClient.RClient (kn j) (again j) q ->
  exists i pre wire post close, nth_error plan i = Some j /\
    c_out t = pre ++ wire ++ post /\ Texts (firstn i (c_sent t)) pre /\
    ReqOctets strict wire q close /\ Texts (skipn (S i) (c_sent t)) post.
Proof.
  intros F L J Q Y. destruct (all_eligible _ _ _ _ _ _ _ _ _ _ _ F L J Q Y) as (i&P&N).
  destruct F as [[_ [_ [_ [R _]]]] [_ E]].
  pose proof (client_texts _ _ (to_client _ _ _ _ _ R)) as T.
  rewrite E, app_nil_r in T. destruct (sent_position _ _ T i q N) as (a&b&d&k'&H).
  exists i,a,b,d,k'. auto.
Qed.
