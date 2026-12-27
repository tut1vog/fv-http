(** The verdicts that are not an accepted request, against
    [HFIngressLines.lines_checked]: an input is refused, with the status
    that rule asks for, or waited for, only where the rule allows it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Exec Sound Complete Prefix Wait Response SpRun Mono
  HFContext HFOctets HFServerRead HFH1Detail HFIngress HFIngressRun HFIngressDecision
  HFIngressDecisionRun HFIngressReview HFIngressChecked HFIngressLines.
From FvHttp Require Import RefPolicy RefServer RefIngress.
Import ListNotations.

(** ** The head a request was read with *)

Definition head_of x rl fs d := head_loop lenient_req (S (length x)) x = Ok (rl,fs) d.
Definition line_of q := (req_method q,req_target q,req_version q).

Lemma head_more x y rl fs d : head_of x rl fs d -> head_of (x ++ y) rl fs (d ++ y).
Proof.
  unfold head_of. intros H.
  rewrite (head_loop_prefix lenient_req (S (length x)) (S (length (x ++ y))) x y).
  - now rewrite H.
  - rewrite length_app. lia.
  - now rewrite H.
Qed.
Lemma head_found x rl fs d : Head lenient_req x rl fs d -> exists gs, head_of x rl gs d.
Proof.
  intros H. destruct (head_loop_complete _ _ _ _ _ H (S (length x)) ltac:(lia)) as (gs & E & _).
  exists gs. exact E.
Qed.
Lemma head_real x rl fs d : head_of x rl fs d -> Head lenient_req x rl fs d.
Proof. apply head_loop_sound. Qed.

Lemma read_req e x q z c : server_says reader e x = SRead q z c -> Req reader x q z c.
Proof.
  unfold server_says. destruct (spec reader x) eqn:E; [|discriminate|destruct e; try destruct (blank x); discriminate].
  intros [= -> -> ->]. now apply spec_accept.
Qed.

Lemma read_open e x q z c : server_says reader e x = SRead q z c ->
  server_says reader EOpen x = SRead q z c.
Proof.
  unfold server_says. destruct (spec reader x); [auto|discriminate|destruct e; try destruct (blank x); discriminate].
Qed.
Lemma read_head e x q z c : server_says reader e x = SRead q z c ->
  exists d, head_of x (line_of q) (req_fields q) d.
Proof.
  unfold server_says. destruct (spec reader x) eqn:E; [|discriminate|destruct e; try destruct (blank x); discriminate].
  intros [= -> -> ->]. revert E. unfold spec, exec_fuel.
  destruct (early _ _ _); [discriminate|]. unfold exec_core, head_of.
  destruct (head_same (S (length x)) x) as [[H _]|[H _]]; rewrite H; [|discriminate].
  destruct (head_loop lenient_req _ x) as [[[[m t] [j v]] fs] d| | |]; try discriminate.
  intros A. exists d. revert A.
  repeat match goal with |- context [if ?b then _ else _] => destruct b; try discriminate end.
  destruct (req_body_exec _ _ _ _ _ _) as [[[b tr] f] r| | |]; try discriminate.
  cbn [res_map]. intros [= <- _ _]. reflexivity.
Qed.

(** ** Field lines read without an error have nothing to diagnose *)

Definition clean es := ~ In ColonGap es /\ ~ folded es.
Lemma clean_nil : clean [].
Proof. split; [tauto|intros [? []]]. Qed.

Definition fine {A} (r : res A) := match r with Err _ | OutOfFuel => False | _ => True end.
Lemma fine_map {A B} (g : A -> B) r : fine (res_map g r) -> fine r.
Proof. destruct r; auto. Qed.

Lemma loop_clean m : forall n cur first x, (first = false -> cur <> None) ->
  fine (fields_loop reader PFields n cur first x) ->
  clean (scan lenient_req m (match cur with Some _ => true | None => negb first end) x).
Proof.
  induction m as [|m IH]; intros [|n] cur first x P F; try exact clean_nil; [destruct F|].
  cbn [fields_loop scan] in *. change (pline lenient_req PFields x) with (pline reader PFields x).
  destruct (pline reader PFields x) as [[|b c] y| |]; try exact clean_nil.
  change (unfold_obs_fold reader PFields) with false in F. change (ws_colon_at reader PFields) with false in F.
  change (consume_ws_lines reader) with true in F. change (consume_ws_lines lenient_req) with true.
  destruct (is_sp_htab b).
  - destruct cur as [[k r]|]; [destruct F|]. destruct first; [|destruct (P eq_refl eq_refl)].
    exact (IH n None true y ltac:(discriminate) F).
  - destruct (split_first COLON (b :: c)) as [[k r]|]; [|exact clean_nil].
    destruct (matchb field_name k) eqn:M; [|destruct F].
    destruct (flush reader PFields cur); [|destruct F]. apply fine_map in F.
    assert (G : ws_name_ok k = false).
    { apply matchb_spec in M. pose proof (alpha_ok_sound _ _ _ token_not_sp_htab M) as A.
      unfold ws_name_ok. rewrite <- (app_nil_r k) at 1 2. rewrite (rtrim_app_ws k [] A eq_refl), skipn_all.
      cbn. now rewrite !andb_false_r. }
    rewrite G. destruct (IH n (Some (k,r)) false y ltac:(discriminate) F) as [X Y]. split.
    + intros [Z|Z]; [discriminate|exact (X Z)].
    + intros [z [Z|Z]]; [discriminate|]. apply Y. exists z. exact Z.
Qed.

Lemma head_clean n : forall m x, fine (head_loop reader n x) ->
  match start lenient_req m x with
  | Some ((_,_,(1,_)),y) => clean (scan lenient_req (S (length y)) false y)
  | _ => True
  end.
Proof.
  induction n as [|n IH]; intros [|m] x F; try exact I; [destruct F|].
  cbn [head_loop start] in *. change (pline lenient_req PStart x) with (pline reader PStart x).
  destruct (pline reader PStart x) as [[|b c] y| |]; try exact I.
  - exact (IH m y F).
  - change (reqline_exec lenient_req) with (reqline_exec reader).
    destruct (reqline_exec reader (b :: c)) as [[[k t] [[|[|j]] v]]|]; cbn [option_map]; try exact I.
    apply fine_map in F. exact (loop_clean _ n None true y ltac:(discriminate) F).
Qed.
Lemma events_clean n x : fine (head_loop reader n x) -> clean (events lenient_req x).
Proof.
  intros F. pose proof (head_clean n (S (length x)) x F) as H. unfold events.
  destruct (start lenient_req _ x) as [[[[k t] [[|[|j]] v]] y]|]; try exact clean_nil. exact H.
Qed.

(** ** The statuses *)

Ltac no := intros; congruence.
Lemma fields_err p pos n : forall cur first x s, fields_loop p pos n cur first x = Err s -> s = 400.
Proof.
  induction n as [|n IH]; intros cur first x s; cbn [fields_loop]; [discriminate|].
  destruct (pline p pos x) as [[|b c] y| |].
  - destruct (flush p pos cur); no.
  - destruct (is_sp_htab b).
    + destruct cur as [[? ?]|]; [destruct (unfold_obs_fold p pos)|destruct (_ && _)]; first [apply IH|no].
    + destruct (split_first COLON (b :: c)) as [[k r]|]; [|no].
      destruct (matchb field_name k); [|destruct (_ && _)]; try no.
      all: destruct (flush p pos cur); [|no].
      all: destruct (fields_loop p pos n _ false y) eqn:E; cbn [res_map]; try discriminate.
      all: intros [= <-]; eapply IH; exact E.
  - first [no|destruct (name_dead x); no].
  - first [no|destruct (name_dead x); no].
Qed.
Lemma head_err p n : forall x s, head_loop p n x = Err s -> s = 400.
Proof.
  induction n as [|n IH]; intros x s; cbn [head_loop]; [discriminate|].
  destruct (pline p PStart x) as [[|b c] y| |].
  - destruct (skip_leading_empty p); [apply IH|no].
  - destruct (reqline_exec p (b :: c)); [|no].
    destruct (fields_loop p PFields n None true y) eqn:E; cbn [res_map]; try discriminate.
    intros [= <-]. eapply fields_err; exact E.
  - first [no|destruct (start_dead x); no].
  - first [no|destruct (start_dead x); no].
Qed.

Lemma chunk_err p n : forall x s, chunk_loop p n x = Err s -> s = 400.
Proof.
  induction n as [|n IH]; intros x s; cbn [chunk_loop]; [discriminate|].
  destruct (line false (bare_cr_chunk p) x) as [c y| |]; [|first [no|destruct (chunk_line_dead x); no]..].
  destruct (span is_hexdig c) as [hs ext]. destruct (negb _); [no|].
  destruct (hex_value hs =? 0).
  - destruct (matchb zeros hs); [|no].
    destruct (fields_loop p PTrailer n None false y) eqn:E; cbn [res_map]; try discriminate.
    intros [= <-]. eapply fields_err; exact E.
  - cbv zeta. destruct (length y <? hex_value hs + 2); [destruct (_ && _); no|].
    destruct (skipn (hex_value hs) y) as [|b1 [|b2 z]]; try discriminate.
    destruct (_ && _); [|no]. destruct (chunk_loop p n z) as [[? ?] ?| | |] eqn:E; cbn [res_map]; try discriminate.
    intros [= <-]. eapply IH; exact E.
Qed.

Ltac branches := repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end; try no.

Lemma body_501 p n m v fs x : req_body_exec p n m v fs x = Err 501 -> host_ok v fs = true ->
  fault v fs = false.
Proof.
  intros E O. unfold fault. rewrite O. cbn [negb orb].
  unfold req_body_exec, framing_exec, body_exec in E.
  destruct (field_values s_transfer_encoding fs) as [|a te]; cbn [is_nil_list].
  - destruct (field_values s_content_length fs); [reflexivity|]. exfalso. revert E.
    destruct (bytes_eqb m s_CONNECT); cbv zeta; branches.
  - destruct (bytes_eqb (last (map coding_name (list_elems (a :: te))) []) s_chunked) eqn:L; [reflexivity|].
    exfalso. revert E. destruct (bytes_eqb m s_CONNECT); cbv beta iota zeta; rewrite ?L; branches.
  all: discriminate.
Qed.

(** ** A refusal *)

Definition nothing_declined (v : nat) := False.
Definition sound_verdict e x v := lines_checked lenient_req nothing_declined no_limits Should e x v.

Lemma refused_early x st : server_says reader EOpen x = SRefuse (Some st) -> st <> 400 ->
  clean (events lenient_req x) /\ detect lenient_req x = false.
Proof.
  intros E N. pose proof (server_says_ok no_limits reader EOpen x eq_refl eq_refl) as S. rewrite E in S.
  destruct (says_status _ _ _ _ E) as (j & J & I). injection J as <-.
  destruct I as [I|[I|[I|[]]]]; [congruence| |].
  - unfold server_says in E. destruct (spec reader x) as [| |] eqn:D; try discriminate. injection E as ->.
    subst st. unfold spec, exec_fuel, early in D.
    destruct (head_same (Datatypes.S (length x)) x) as [[H P]|[H _]].
    + assert (C : exec_core reader (Datatypes.S (length x)) x = Err 501).
      { destruct (head_pre reader _ x) as [[[[m t] [j v]] fs]|].
        - destruct (negb (j =? 1)); [discriminate|]. destruct (_ || _ || _); [discriminate|].
          destruct (exec_core _ _ _) as [[? ?] ?| | |]; congruence.
        - destruct (exec_core _ _ _) as [[? ?] ?| | |]; congruence. }
      unfold exec_core in C. destruct (head_loop reader _ x) as [[[[m t] [j v]] fs] d|s| |] eqn:L; try discriminate.
      2: { apply head_err in L. congruence. }
      split; [apply (events_clean (Datatypes.S (length x))); rewrite L; exact Logic.I|].
      unfold detect. rewrite <- H.
      destruct (j =? 1) eqn:J; [|discriminate]. apply Nat.eqb_eq in J. subst j. cbn [negb] in C.
      destruct (negb (target_ok _ _ _)); [discriminate|]. destruct (host_ok v fs) eqn:O; [|discriminate]. cbn [negb] in C.
      destruct (negb (conn_noctl fs)); [discriminate|].
      apply (body_501 reader (Datatypes.S (length x)) m v fs d); [|exact O].
      destruct (req_body_exec _ _ _ _ _ _) as [[[? ?] ?] ?| | |]; cbn [res_map] in C; congruence.
    + exfalso. destruct (head_pre reader _ x) as [[[[m t] [j v]] fs]|].
      * destruct (negb (j =? 1)); [discriminate|]. destruct (_ || _ || _); [discriminate|].
        unfold exec_core in D. rewrite H in D. discriminate.
      * unfold exec_core in D. rewrite H in D. discriminate.
  - destruct (named_met _ _ _ _ _ S) as (_ & _ & U & _). specialize (U (eq_sym I)).
    destruct U as (m & t & j & v & y & Q & J). apply (start_ok _ _ _ _ _ (Nat.lt_succ_diag_r _)) in Q.
    split.
    + unfold events. rewrite Q. destruct j as [|[|j]]; try exact clean_nil. congruence.
    + apply not_true_iff_false. rewrite detects. intros (m' & t' & n & fs & d & H & _).
      destruct (Head_start _ _ _ _ _ H) as (w & W). apply (start_ok _ _ _ _ _ (Nat.lt_succ_diag_r _)) in W.
      congruence.
Qed.

Theorem refused_checked e x st : server_says reader e x = SRefuse (Some st) ->
  sound_verdict e x (SRefuse (Some st)).
Proof.
  intros E. pose proof (refuse_decided no_limits Should _ _ _ E) as D.
  destruct (Nat.eq_dec st 400) as [->|N].
  - destruct (issue_dec (events lenient_req x)) as [I|[G F]]; [left; auto|]. right.
    split; [exact G|]. split; [|contradiction].
    destruct (detect lenient_req x) eqn:B; [apply Required; right; now apply detects|].
    apply Other; [rewrite <- detects; congruence|exact D].
  - assert (O : server_says reader EOpen x = SRefuse (Some st)).
    { revert E. unfold server_says. destruct (spec reader x); try discriminate; [auto|].
      destruct e; try discriminate; destruct (blank x); congruence. }
    destruct (refused_early _ _ O N) as [[G F] B]. right. split; [exact G|]. split; [|contradiction].
    apply Other; [rewrite <- detects; congruence|exact D].
Qed.

(** ** Waiting *)

Lemma waiting_loops x : server_says reader EOpen x = SWait ->
  spec reader x = ONeedMore /\ spec lenient_req x = ONeedMore.
Proof.
  unfold server_says. destruct (spec reader x) eqn:D; try discriminate. intros _.
  split; [reflexivity|]. destruct (reader_spec x); congruence.
Qed.
Lemma waiting_core p x : spec p x = ONeedMore -> exists r,
  exec_core p (S (length x)) x = r /\ (r = More \/ r = OutOfFuel).
Proof.
  unfold spec, exec_fuel. destruct (early _ _ _); [discriminate|].
  destruct (exec_core _ _ _) as [[? ?] ?| | |]; try discriminate; eauto.
Qed.

Theorem waited_checked x : server_says reader EOpen x = SWait -> sound_verdict EOpen x SWait.
Proof.
  intros E. pose proof (verdict_decided no_limits Should EOpen x) as D. rewrite E in D.
  destruct (waiting_loops _ E) as [A _]. destruct (waiting_core _ _ A) as (r & C & X).
  assert (K : clean (events lenient_req x)).
  { apply (events_clean (S (length x))). unfold exec_core in C.
    destruct (head_loop reader _ x) as [|s| |] eqn:H; try exact I; [subst r; destruct X; discriminate|].
    apply head_loop_fuel in H. lia. }
  apply (unchanged _ _ _ _ _ _ _ (proj1 K) (proj2 K)), waiting_header, D.
Qed.

(** While the program waits after a complete head, that head is valid
    and is not a CONNECT, whose message ends there. *)
Theorem waiting_header_of x rl fs d : server_says reader EOpen x = SWait -> head_of x rl fs d ->
  exists q, rl = line_of q /\ fs = req_fields q /\ header x q d /\ req_method q <> s_CONNECT.
Proof.
  intros E H. destruct (waiting_loops _ E) as [_ A]. destruct (waiting_core _ _ A) as (r & C & X).
  unfold exec_core in C. unfold head_of in H. rewrite H in C. destruct rl as [[m t] [j v]].
  destruct (j =? 1) eqn:J; [|destruct X; subst; discriminate]. apply Nat.eqb_eq in J. subst j. cbn [negb] in C.
  destruct (target_ok _ m t) eqn:T; [|destruct X; subst; discriminate]. cbn [negb] in C.
  destruct (host_ok v fs) eqn:O; [|destruct X; subst; discriminate]. cbn [negb] in C.
  destruct (conn_noctl fs) eqn:K; [|destruct X; subst; discriminate]. cbn [negb] in C.
  exists (mkRequest m t (1,v) fs [] []). split; [reflexivity|]. split; [reflexivity|].
  assert (F : bytes_eqb m s_CONNECT = false /\ exists f, framing_exec lenient_req v fs d = Ok ([],[],f) d).
  { unfold req_body_exec in C. destruct (bytes_eqb m s_CONNECT).
    - exfalso. revert C. unfold framing_exec.
      destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)|];
        cbv zeta; branches; cbn [res_map]; destruct X; subst; discriminate.
    - split; [reflexivity|]. revert C. unfold body_exec, framing_exec.
      destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)|];
        cbv zeta; branches; cbn [res_map]; try (destruct X; subst; discriminate); eauto. }
  destruct F as [M (f & F)]. split.
  - split; [now apply head_real|]. split; [reflexivity|]. split; [exact T|]. split; [exact O|]. split; [exact K|].
    exists f. exact (proj2 (proj2 (proj2 (framing_exec_sound _ _ _ _ _ _ _ _ F)))).
  - intros Z. cbn in Z. subst m. discriminate.
Qed.
