(** * HF-I-D, the checks before the content (HF31)

    §13.2.1 has the conditions of a request ignored when the same request
    without them would have been answered, before its content is looked
    at, with something other than 2xx or 412.  HF-I-B took that status as
    a fact given from outside ([l_pre]), with the premise that such an
    answer exists ([PreOk]).

    Here the status comes from checks.  [Check s q st]: the head of [q] is
    enough to answer it with [st].  Some checks the protocol and the
    resource decide ([Decided]): the method, its support by the target, a
    partial PUT, the port of a CONNECT, a PUT to be applied elsewhere, a
    GET of nothing.  For the others ([Holds] with a reason of the
    application's: credentials, size, load) the protocol says what the
    code means and what the response owes; whether the reason is there is
    the application's to say.

    [pre_from_ok] turns the premise into a theorem, and [checked_turn] is
    [HFTurn.turn_nonempty] without it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn.
Import ListNotations.

(** The error codes the head of a request can earn.  Not 405, which has a
    rule of its own; not 412 and 416, which conditions and Range earn. *)
Definition head_codes : list nat :=
  [400; 401; 403; 404; 406; 407; 408; 409; 410; 411; 413; 414; 415; 417; 421; 422; 426; 500; 501; 502; 503; 504; 505].

Section Check.
Context {St : Type} (A : app St).

(** §9.3.4: this PUT is for another resource; §14.5: this target takes no
    partial PUT. *)
Definition put_special (s : St) (q : request) : Prop :=
  req_method q = s_PUT_h /\ (r_moved (a_rules A) s q <> None \/ put_kind A q = CR400).

Inductive Check (s : St) (q : request) (st : nat) : Prop :=
| CK_method : a_implemented A (req_method q) = false -> st = 501 -> Check s q st
| CK_allow : a_implemented A (req_method q) = true -> ~ Allowed (facts_of A s q) q -> st = 405 -> Check s q st
| CK_partial : req_method q = s_PUT_h -> Served A s q -> r_moved (a_rules A) s q = None -> put_kind A q = CR400 -> st = 400 -> Check s q st
| CK_redirect : Served A s q -> (req_method q = s_PUT_h -> r_moved (a_rules A) s q = None -> put_kind A q <> CR400) ->
    In st put_redirects -> Check s q st                      (* the resource is, or is to be, elsewhere *)
| CK_reason : Served A s q -> ~ put_special s q -> In st head_codes -> Holds (facts_of A s q) q (situation_of st) -> Check s q st
| CK_early : a_early A s q st -> In st head_codes -> st <> 501 -> Holds (facts_of A s q) q (situation_of st) -> Check s q st.

(** The checks nobody can overlook: method, target and state settle them. *)
Definition Decided (s : St) (q : request) : Prop :=
  ~ Served A s q \/ put_special s q \/
  (req_method q = s_CONNECT_c /\ port_ok (req_target q) = false) \/
  (req_method q = s_GET /\ a_cur A s (a_target A q) = None).

Lemma redirect_codes st : In st put_redirects -> 301 <= st <= 308 /\ st <> 303 /\ st <> 304 /\ st <> 305 /\ st <> 306.
Proof. cbn. intros H. repeat (destruct H as [<-|H]; [lia|]). destruct H. Qed.
Lemma head_code_range st : In st head_codes -> 400 <= st < 600 /\ st <> 405 /\ st <> 412 /\ st <> 416.
Proof. cbn. intros H. repeat (destruct H as [<-|H]; [repeat split; first [lia|discriminate]|]). destruct H. Qed.

(** Such an answer is neither a success nor 412, so it settles that the
    conditions are ignored. *)
Theorem check_not_ok s q st : Check s q st -> is_2xx st || (st =? 412) = false.
Proof.
  assert (R : (300 <= st < 600 /\ st <> 412) -> is_2xx st || (st =? 412) = false).
  { intros [L N]. apply orb_false_iff. split; [unfold is_2xx; apply andb_false_iff; right; apply Nat.ltb_ge; lia|apply Nat.eqb_neq; exact N]. }
  intros H. apply R. destruct H; subst; try (split; [lia|discriminate]).
  - pose proof (redirect_codes _ H1). lia.
  - pose proof (head_code_range _ H1). lia.
  - pose proof (head_code_range _ H0). lia.
Qed.

(** *** An answer for each check *)
Definition tok : bytes := [x78].
(** A legal Retry-After: a number of seconds (HF-D14). *)
Definition a_minute : bytes := [x36; x30].
Definition err_more (st : nat) : list field :=
  [(s_www_auth, tok); (s_proxy_auth, tok); (s_retry_after, a_minute)] ++ if st =? 426 then [(s_upgrade, tok)] else [].
Definition err_resp (st : nat) (al : list bytes) : resp := mkResp st (map (pair s_allow) (allow_lines al) ++ err_more st) note.

Lemma err_values n st al : values n (err_resp st al) =
  (if bytes_eqb s_allow n then allow_lines al else []) ++ field_values n (err_more st).
Proof.
  unfold values, err_resp. cbn [rfields]. rewrite H1Ser.field_values_app. f_equal.
  exact (allow_values n st al note).
Qed.

Lemma err_more_other n st : bytes_eqb s_www_auth n = false -> bytes_eqb s_proxy_auth n = false -> bytes_eqb s_retry_after n = false ->
  bytes_eqb s_upgrade n = false -> field_values n (err_more st) = [].
Proof.
  intros H1 H2 H3 H4. unfold err_more, field_values. cbn [List.app filter fst]. change (lower s_www_auth) with s_www_auth.
  change (lower s_proxy_auth) with s_proxy_auth. change (lower s_retry_after) with s_retry_after. rewrite H1, H2, H3.
  destruct (st =? 426); [|reflexivity]. cbn [filter fst]. change (lower s_upgrade) with s_upgrade. rewrite H4. reflexivity.
Qed.
Lemma err_wire s u st : AppWire A s -> st <> 426 -> Wire (err_resp st (a_allow A s u)).
Proof.
  intros W N. unfold err_resp, err_more. replace (st =? 426) with false by (symmetry; apply Nat.eqb_neq; exact N).
  apply wire_app with (b1 := note) (b2 := note);
    [apply apart_right; intros n I; cbn in I; repeat (destruct I as [<-|I]; [reflexivity|]); destruct I|exact (wire_allow A s u st note W N)|]. split; [reflexivity|]. split; [reflexivity|]. split; [|exact N].
  intros n I. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.

Lemma err_error_ok s q st : AppOk A -> 400 <= st < 600 -> Holds (facts_of A s q) q (situation_of st) ->
  ErrorOk Should (facts_of A s q) q (err_resp st (a_allow A s (a_target A q))).
Proof.
  intros K L H. split; [exact L|]. split; [exact H|]. split; [|intros _ _; discriminate].
  assert (AI : AllowIs (a_allow A s (a_target A q)) (err_resp st (a_allow A s (a_target A q)))).
  { unfold AllowIs. rewrite err_values. change (bytes_eqb s_allow s_allow) with true. cbv iota.
    rewrite err_more_other, app_nil_r by reflexivity. split; [apply allow_lines_some|].
    rewrite allow_elems by (apply (ok_allow A K)). tauto. }
  split; [|split; [|split; [|split; [|split]]]].
  - intros n I. cbn [status err_resp] in I. unfold required_table in I. cbn [In] in I.
    repeat (destruct I as [I|I]; [pose proof (f_equal fst I) as E1; pose proof (f_equal snd I) as E2; cbn [fst snd] in E1, E2; subst n; first [lia|rewrite err_values; try discriminate; subst st; first [discriminate|cbn; destruct (a_allow A s (a_target A q)); discriminate]]|]).
    destruct I.
  - intros _. unfold nonempty_list. rewrite err_values. discriminate.
  - intros _. exact AI.
  - intros _. unfold nonempty_list. rewrite err_values. discriminate.
  - intros E. cbn [status err_resp] in E. subst st. unfold nonempty_list. rewrite err_values. discriminate.
  - intros _ _ _. rewrite err_values. discriminate.
Qed.

Lemma err_plain_framed q st al : 400 <= st < 600 -> req_method q <> s_HEAD_c -> Framed (req_method q) (err_resp st al) /\
  values s_content_type (err_resp st al) = [].
Proof.
  intros L M. split; [|rewrite err_values, err_more_other; reflexivity].
  apply framed_bare; [rewrite err_values, err_more_other; reflexivity|rewrite err_values, err_more_other; reflexivity|]. cbn [status err_resp].
  intros [B|B]; [|lia]. rewrite bodiless_error in B; [discriminate|exact M|lia].
Qed.

Lemma served_stage s q st : Served A s q ->
  (req_method q = s_PUT_h -> r_moved (a_rules A) s q = None /\ (put_kind A q = CR400 -> st = 400)) ->
  forall r, status r = st -> StageOk A Dispatched Should s q s r.
Proof.
  intros V P r E. split.
  - intros u M _ X. destruct (P M) as [Y _]. congruence.
  - intros _. split; [pose proof (proj1 V) as I; cbn in I; congruence|]. split; [intros _ X; destruct (X (proj2 V))|].
    intros M _ _ C. rewrite E. exact (proj2 (P M) C).
Qed.

Lemma check_core s q st : AppOk A -> req_method q <> s_HEAD_c -> Check s q st ->
  exists r, values s_content_type r = [] /\ (AppWire A s -> st <> 426 -> Wire r) /\ Core A Should s q s r /\ status r = st.
Proof.
  intros K M H.
  assert (Err : 400 <= st < 600 -> st <> 416 -> Holds (facts_of A s q) q (situation_of st) ->
    (exists d, StageOk A d Should s q s (err_resp st (a_allow A s (a_target A q)))) ->
    exists r, values s_content_type r = [] /\ (AppWire A s -> st <> 426 -> Wire r) /\ Core A Should s q s r /\ status r = st).
  { intros L N HH D. exists (err_resp st (a_allow A s (a_target A q))). destruct (err_plain_framed q st (a_allow A s (a_target A q)) L M) as (F & C).
    split; [exact C|]. split; [exact (err_wire s (a_target A q) st)|]. split; [|reflexivity]. split; [apply answers_err; [apply err_error_ok; assumption|exact N]|].
    split; [exact F|]. split; [apply (ok_server A K)|exact D]. }
  destruct H as [I ->|I N ->|P V MV PK ->|V P R|V P C HH|E C N HH].
  - apply Err; [lia|discriminate|left; exact I|]. exists Dispatched. split; [intros u _ [X _]; cbn in X; congruence|].
    intros _. split; [reflexivity|]. split; [congruence|]. intros _ [X _]. cbn in X. congruence.
  - apply Err; [lia|discriminate|split; [exact I|exact N]|]. exists Dispatched. split; [intros u _ [_ X]; destruct (N X)|].
    intros _. split; [congruence|]. split; [reflexivity|]. intros _ [_ X]. destruct (N X).
  - apply Err; [lia|discriminate|right; right; right; auto|]. exists Dispatched.
    apply (served_stage s q 400 V); [auto|reflexivity].
  - pose proof (redirect_codes st R) as (L & N3 & N4 & N5 & N6).
    assert (X : exists v, matchb uri_reference v = true /\ forall u, req_method q = s_PUT_h -> r_moved (a_rules A) s q = Some u -> a_resolve A (a_target A q) v = Some u).
    { destruct (r_moved (a_rules A) s q) as [u|] eqn:MV.
      - destruct (ok_moved A K _ _ _ MV) as (v & U1 & U2). exists v. split; [exact U2|]. intros w _ E. congruence.
      - exists [x2f]. split; [vm_compute; reflexivity|]. discriminate. }
    destruct X as (v & U & MV). exists (mkResp st [(s_location, v)] note).
    assert (O : OneLocation (mkResp st [(s_location, v)] note)) by (exists v; auto).
    split; [reflexivity|]. split; [intros _; apply wire_location; exact U|]. split; [|reflexivity]. split; [|split; [|split; [apply (ok_server A K)|]]].
    + apply A_redirect; [apply same_refl|]. split; [cbn; lia|]. split; [exact N4|]. split; [exact N5|]. split; [exact N6|].
      split; [right; exact O|]. split; [auto|]. split; [auto|discriminate].
    + apply framed_bare; [reflexivity|reflexivity|]. cbn [status]. intros [B|B]; [|lia]. exfalso. revert B. unfold bodiless, tunnel, no_body.
      replace (bytes_eqb (req_method q) s_HEAD) with false by (symmetry; apply not_true_iff_false; intros X; apply bytes_eqb_eq in X; exact (M X)).
      destruct (Nat.ltb_spec st 300); [lia|]. destruct (Nat.ltb_spec st 200); [lia|]. destruct (Nat.eqb_spec st 101); [lia|].
      destruct (Nat.eqb_spec st 204); [lia|]. destruct (Nat.eqb_spec st 304); [lia|]. rewrite !andb_false_r. discriminate.
    + exists Dispatched. split.
      * intros u PU _ E. split; [exact R|]. intros v0 V0. unfold values in V0. cbn in V0. injection V0 as <-. exact (MV u PU E).
      * intros _. split; [destruct V as [V _]; cbn in V; congruence|]. split; [intros _ X; destruct (X (proj2 V))|].
        intros PU _ E CR. destruct (P PU E CR).
  - pose proof (head_code_range st C) as (L & _ & _ & N). apply Err; [exact L|exact N|exact HH|]. exists Dispatched.
    apply (served_stage s q st V); [|reflexivity]. intros PU.
    destruct (r_moved (a_rules A) s q) eqn:MV; [destruct P; split; [exact PU|left; congruence]|]. split; [reflexivity|].
    intros CR. destruct P. split; [exact PU|right; exact CR].
  - pose proof (head_code_range st C) as (L & N5 & _ & N6). apply Err; [exact L|exact N6|exact HH|]. exists BeforeDispatch.
    split; [exact E|]. split; [cbn; lia|]. split; [exact N5|]. split; [exact N|apply same_refl].
Qed.

(** HEAD is checked as the GET it stands for. *)
Definition checked (q : request) : request := if is_m s_HEAD_c q then as_get q else q.

Theorem check_effect s q st : AppOk A -> Check s (checked q) st ->
  exists r, Effect A Should s q s r /\ one_ctype r /\ status r = st /\ (AppWire A s -> st <> 426 -> Wire r).
Proof.
  intros K H. unfold checked in H. unfold Effect. destruct (is_m s_HEAD_c q) eqn:E.
  - destruct (check_core s (as_get q) st K ltac:(discriminate) H) as (g & CT & WG & G & S).
    set (fs := filter (fun f => negb (bytes_eqb (lower (fst f)) s_content_length || bytes_eqb (lower (fst f)) s_transfer_encoding)) (rfields g)).
    assert (F : forall n, field_values n fs = if bytes_eqb n s_content_length || bytes_eqb n s_transfer_encoding then [] else values n g).
    { intros n. subst fs. unfold values, field_values. induction (rfields g) as [|f l IH]; [destruct (_ || _); reflexivity|].
      cbn [filter]. destruct (bytes_eqb (lower (fst f)) n) eqn:X.
      - apply bytes_eqb_eq in X. rewrite X. destruct (_ || _); cbn [negb]; [exact IH|]. cbn [filter]. rewrite X.
        replace (bytes_eqb n n) with true by (symmetry; apply bytes_eqb_eq; reflexivity). cbn [map]. rewrite IH. reflexivity.
      - destruct (bytes_eqb (lower (fst f)) s_content_length || _); cbn [negb]; [exact IH|]. cbn [filter]. rewrite X. exact IH. }
    exists (mkResp (status g) fs []). split; [|split; [unfold one_ctype; cbn [rfields]; rewrite F; change (bytes_eqb s_content_type s_content_length || bytes_eqb s_content_type s_transfer_encoding) with false; cbv iota; rewrite CT; cbn; lia|split; [exact S|]]].
    2:{ intros W0 N. apply wire_filter with (b := rbody g). destruct g. exact (WG W0 N). }
    exists g. split; [exact G|]. split; [reflexivity|]. split; [apply framed_bare; [apply F|apply F|reflexivity]|]. split; [left; apply F|].
    split.
    + intros n Hn. unfold values at 1. cbn [rfields]. rewrite F. cbn in Hn. repeat (destruct Hn as [<-|Hn]; [reflexivity|]). destruct Hn.
    + intros _ n Hn Ht. unfold values at 1 3. cbn [rfields]. rewrite F.
      destruct (bytes_eqb n s_content_length) eqn:X; [apply bytes_eqb_eq in X; congruence|]. cbn [orb].
      destruct (bytes_eqb n s_transfer_encoding) eqn:Y; [apply bytes_eqb_eq in Y; congruence|left; reflexivity].
  - destruct (check_core s q st K) as (r & CT & WG & G & S); [intros X; apply is_m_eq in X; congruence|exact H|].
    exists r. split; [exact G|]. split; [|split; [exact S|exact WG]]. unfold one_ctype. unfold values in CT. rewrite CT. cbn. lia.
Qed.

(** ** The status before the content *)

(** 200 stands for "nothing against it so far". *)
Definition PreFrom (s : St) (q : request) (n : nat) : Prop :=
  Check s (checked (bare q)) n \/ (n = 200 /\ ~ Decided s (checked (bare q))).

Theorem pre_from_ok L s q : AppOk A -> PreFrom s q (l_pre L) -> PreOk A L Should s q.
Proof.
  intros K [C|[E _]] N; [|rewrite E in N; discriminate N]. destruct (check_effect s (bare q) _ K C) as (r & X & Y & Z & _). exists s, r. auto.
Qed.

Lemma decided_dec s q : Decided s q \/ ~ Decided s q.
Proof.
  unfold Decided, Served, Allowed, put_special. cbn [facts_of f_implemented f_allow].
  assert (B : forall b : bool, b = true \/ ~ b = true) by (intros []; [left; reflexivity|right; discriminate]).
  assert (M : forall m, req_method q = m \/ req_method q <> m).
  { intros m. destruct (B (bytes_eqb (req_method q) m)) as [X|X]; rewrite bytes_eqb_eq in X; auto. }
  assert (I : In (req_method q) (a_allow A s (a_target A q)) \/ ~ In (req_method q) (a_allow A s (a_target A q))).
  { destruct (B (mem (req_method q) (a_allow A s (a_target A q)))) as [X|X]; rewrite mem_In in X; auto. }
  destruct (B (a_implemented A (req_method q))), I, (M s_PUT_h), (M s_CONNECT_c), (M s_GET), (r_moved (a_rules A) s q), (put_kind A q) eqn:PK,
    (port_ok (req_target q)), (a_cur A s (a_target A q)); try tauto; first [left; intuition congruence|right; intuition congruence].
Qed.

(** What is decided has a check to say so. *)
Theorem decided_check s q : Decided s q -> exists n, Check s q n /\ n <> 426.
Proof.
  intros D. destruct (a_implemented A (req_method q)) eqn:I; [|exists 501; split; [apply CK_method; auto|discriminate]].
  destruct (mem (req_method q) (a_allow A s (a_target A q))) eqn:W.
  2:{ exists 405. split; [|discriminate]. apply CK_allow; [exact I| |reflexivity]. intros X. unfold Allowed in X. cbn [facts_of f_allow] in X. apply mem_In in X. congruence. }
  assert (V : Served A s q) by (split; [exact I|apply mem_In; exact W]).
  destruct D as [D|[[P D]|[[M D]|[M D]]]]; [destruct (D V)| | |].
  - destruct (r_moved (a_rules A) s q) eqn:MV.
    + exists 307. split; [|discriminate]. apply CK_redirect; [exact V|congruence|cbn; tauto].
    + exists 400. split; [|discriminate]. apply CK_partial; auto. destruct D; congruence.
  - exists 400. split; [|discriminate]. apply CK_reason; [exact V|intros [X _]; rewrite M in X; discriminate X|cbn; tauto|]. right; right; left. auto.
  - exists 404. split; [|discriminate]. apply CK_reason; [exact V|intros [X _]; rewrite M in X; discriminate X|cbn; tauto|]. left. right; left. auto.
Qed.

Theorem pre_exists s q : exists n, PreFrom s q n /\ n <> 426.
Proof.
  destruct (decided_dec s (checked (bare q))) as [D|D].
  - destruct (decided_check _ _ D) as (n & C & N). exists n. split; [left; exact C|exact N].
  - exists 200. split; [right; auto|discriminate].
Qed.

(** §13.2.1: where a check decides, no condition and no Range is looked
    at; the answer is the one to the bare request, with that status. *)
Theorem decided_ignores_conditions L s q s' r : AppOk A -> PreFrom s q (l_pre L) -> Decided s (checked (bare q)) ->
  Exchange A L Should s q s' r -> Check s (checked (bare q)) (status r) /\ MethodSem A Should s (bare q) s' r.
Proof.
  intros K P D X. destruct P as [C|[_ N]]; [|destruct (N D)].
  assert (PO : pre_ok (method_ctx A L Should s q) = false) by exact (check_not_ok _ _ _ C).
  destruct (early_exchange A L Should s q s' r K (pre_from_ok L s q K (or_introl C)) PO X) as [E M]. rewrite E. auto.
Qed.

(** ** The round trip with the checks made *)
Definition with_pre (n : nat) (L : local) : local :=
  mkLocal (l_year L) (l_strong L) (l_selects L) n (l_applied L) (l_range L) (l_bytes L) (l_other L) (l_small L) (l_gap L).

Theorem checked_turn L c p s q : ClientReq Should c q -> AppOk A -> (forall k a, exists b, a_side A k a b) ->
  exists n s' r q', Reads p q q' /\ req_sim q q' /\ PreFrom s q' n /\ Exchange A (with_pre n L) Should s q' s' r /\
    Turn A (with_pre n L) Should c p s q s' r.
Proof.
  intros C K T. pose proof (client_ok_ser _ (proj1 C)) as O. destruct (ser_all_profiles p q [] O) as (q' & c' & E & S).
  assert (R : Reads p q q') by (intros y; exists c'; rewrite app_nil_r in E; exact (Prefix.spec_prefix_accept p (ser q) y q' [] c' E)).
  destruct (pre_exists s q') as (n & P & _).
  destruct (exchange_nonempty A (with_pre n L) s q' K (pre_from_ok (with_pre n L) s q' K P) T) as (s' & r & X).
  exists n, s', r, q'. repeat (split; [assumption|]). exact (T_turn A (with_pre n L) Should c p s q s' r q' C R S X).
Qed.
End Check.
