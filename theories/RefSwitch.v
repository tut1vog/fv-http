(** The only local switch services are CONNECT to a:80 and Upgrade to
    ref. Both hand the unread suffix to a byte echo after the last HTTP
    write. No outbound network service is modelled or needed. *)
From Stdlib Require Import List Bool Arith Lia Strings.String.
From FvHttp Require Import RefLife HFMethod HFStatus HFSwitch HFProcessing.
Import ListNotations.

Definition local_address := list_byte_of_string "a:80".
Definition echo_protocol := list_byte_of_string "ref".

(** HFMethod instance for the local CONNECT endpoint. Its state is
    immutable. The rules for storage and reflection are unused. *)
Definition service_rules : rules unit :=
  mkRules (fun _ _ _ => False) (fun _ => false) (fun _ => false)
    (fun _ => false) (fun _ _ => None) (fun _ _ => [])
    (fun _ => true) (fun _ => None).
Definition service_app : HFMethod.app unit :=
  mkApp unit KOrigin false (fun _ _ => None) req_target supported
    (fun _ u => if bytes_eqb u local_address then [s_CONNECT] else [])
    (fun _ => mkRepr [] []) (fun _ _ _ => False) (fun _ _ _ _ => False)
    (fun _ _ _ => False) (fun _ _ _ => False) (fun _ _ _ => True)
    (fun _ _ _ => False) (fun _ _ => false) (fun _ _ => false)
    (fun _ => []) (fun _ _ => None) service_rules (fun _ => false).
Definition as_resp r := mkResp (rsp_status r) (rsp_fields r) (rsp_body r).

Lemma local_connect q : policy q = None -> req_method q = s_CONNECT ->
  req_target q = local_address.
Proof.
  intros P M. unfold policy in P. rewrite M in P.
  destruct (destination q); try discriminate.
  change (supported s_CONNECT) with true in P.
  change (bytes_eqb s_CONNECT s_CONNECT) with true in P.
  unfold local_address. destruct (bytes_eqb (req_target q) _) eqn:E; [now apply bytes_eqb_eq|discriminate].
Qed.

Theorem connect_semantics q : req_method q = s_CONNECT -> req_target q = local_address ->
  MethodSem service_app Should tt q tt (as_resp (empty_ok false)).
Proof.
  intros M T.
  assert (S : Served service_app tt q).
  { change (supported (req_method q) = true /\
      In (req_method q) (if bytes_eqb (req_target q) local_address then [s_CONNECT] else [])).
    rewrite M,T. split; [reflexivity|left; reflexivity]. }
  exists tt. split; [|exact I].
  unfold Effect,is_m. rewrite M. change (bytes_eqb s_CONNECT _) with false.
  split.
  - apply A_connect; [exact M|exact S|apply same_refl|rewrite T; reflexivity|reflexivity].
  - split; [apply framed_bare; reflexivity|]. split; [intros H; discriminate|].
    exists Dispatched. split.
    + intros u E. rewrite M in E. discriminate.
    + intros _. destruct S as [I A]. split.
      * intros E. rewrite M in E. discriminate.
      * split; [intros _ N; contradiction|intros E; rewrite M in E; discriminate].
Qed.

Definition authorized q r :=
  policy q = None /\ says_close (req_fields q) = false /\
  ((req_method q = s_CONNECT /\ req_target q = local_address /\ r = empty_ok false /\
    MethodSem service_app Should tt q tt (as_resp r)) \/
   (req_method q <> s_CONNECT /\ r = upgrade /\
    1 <= snd (req_version q) /\ expects_continue q = false /\
    In s_upgrade (conn_options (req_fields q)) /\
    In echo_protocol (protos (req_fields q)) /\ offers_upgrade q = true)).

Lemma member_true x xs : mem x xs = true -> In x xs.
Proof.
  unfold mem. intros H. apply existsb_exists in H as (a & I & E).
  apply bytes_eqb_eq in E. now subst a.
Qed.

Theorem reply_switch q cl r w : reply q cl = (r,w,CTunnel) ->
  authorized q r /\ HFSwitch.Switched q [r] /\
  Wrote (req_method q) (offers_upgrade q) [r] w false CTunnel.
Proof.
  intros E. destruct (reply_good _ _ _ _ _ E) as [W G].
  split.
  - unfold reply in E. destruct (policy q) eqn:P; [destruct cl; discriminate|].
    split; [exact P|]. destruct (bytes_eqb (req_method q) s_CONNECT) eqn:C.
    + injection E as <- _. apply bytes_eqb_eq in C. pose proof (local_connect q P C) as T.
      split; [exact (accepted_lasting q P C)|]. left. split; [exact C|]. split; [exact T|]. split; [reflexivity|now apply connect_semantics].
    + destruct (can_upgrade q) eqn:U.
      * injection E as <- _. split; [unfold can_upgrade in U; destruct (says_close (req_fields q)); [discriminate U|reflexivity]|]. right. split.
        -- intros M. rewrite M in C. discriminate.
        -- unfold can_upgrade in U. rewrite !andb_true_iff in U.
           destruct U as [[[[[_ V] X] A] B] O]. apply Nat.leb_le in V. apply negb_true_iff in X.
           repeat split; auto using member_true.
      * destruct (bytes_eqb (req_method q) s_HEAD), cl; try discriminate; destruct (_ && _); discriminate.
  - split; [|exact W]. split; [destruct G as [[K _]|[_ S]]; [destruct cl; discriminate|exact S]|].
    exact (wrote_tunnel _ _ _ _ _ W).
Qed.

Lemma wait_no_handoff f x p w z : wait_with f x p <> Output w (Handoff z).
Proof.
  unfold wait_with. destruct p; [discriminate|].
  destruct (preview x); [|discriminate]. destruct (early_reply x) as [[ans []]|]; discriminate.
Qed.

Theorem drive_switch f e x p w z : drive_with f e x p = Output w (Handoff z) ->
  p = None /\ exists u q cl r v, x = u ++ z /\ ReqOctets lenient_req u q cl /\
    reply q cl = (r,v,CTunnel) /\ authorized q r /\ w = wire f r v /\
    HFSwitch.Switched q [message f r] /\
    Wrote (req_method q) (offers_upgrade q) [message f r] w false CTunnel.
Proof.
  unfold drive_with, server.
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as S.
  destruct (server_says _ _ _) as [q y cl|st| |]; try discriminate.
  2: { destruct st; discriminate. }
  2: { intros E. exact (False_rect _ (wait_no_handoff _ _ _ _ _ E)). }
  apply safer_read in S. remember (connection_close q cl) as c. clear Heqc cl. rename c into cl.
  unfold dispatch. destruct (reply q cl) as [[r v] k] eqn:R.
  destruct (owes_100 q p); [discriminate|].
  destruct k; [destruct cl; discriminate|discriminate|].
  destruct p; [discriminate|]. intros [= <- <-]. split; [reflexivity|].
  destruct (server_reads _ _ _ _ _ _ _ S) as (u & X & Q).
  destruct (reply_switch _ _ _ _ R) as (A & [B _] & W).
  pose proof (rendered_wrote f _ _ _ _ _ W) as D.
  exists u,q,cl,r,v. do 4 (split; [assumption|]). split; [reflexivity|].
  split; [|exact D]. split; [now apply rendered_switch|exact (wrote_tunnel _ _ _ _ _ D)].
Qed.

Theorem handoff_boundary f a e x o p w z : tracks a e x o p ->
  drive_with f e x p = Output w (Handoff z) ->
  exists s, SRun origin sfresh s /\ s_all s = a /\ s_out s = o ++ w /\
    s_in s = z /\ s_write s = WSwitched /\ SwitchedOn s /\
    forall t, SRun origin s t -> WOver (s_write t) /\ s_log t = s_log s /\ s_said t = s_said s.
Proof.
  intros R D.
  pose proof (push_with reached f _ _ _ _ _ _ _ R D) as P.
  destruct (delivered _ _ _ _ _ _ P) as (s & S & A & O & (W & I) & _).
  exists s. do 5 (split; [assumption|]). split; [exact (server_switch _ _ S W)|].
  intros t T. destruct (server_over _ _ _ (or_introl W) T) as (H & L & G & _). auto.
Qed.

(** One completed echo write per read. The local service has no pending
    data after each such write. The first input is the suffix that was
    already in the HTTP receive buffer. *)
Definition echoed x := mkTun x x x x EOpen EOpen false false false false.

Lemma echo_step x y : TRun (echoed x) (echoed (x ++ y)).
Proof.
  pose proof (T_down_in (echoed x) y eq_refl eq_refl) as A.
  pose proof (TR_step _ _ _ (TR_here _) A) as B.
  refine (trun_trans _ _ _ B _).
  eapply trun_trans; [eapply TR_step; [constructor|apply (T_up _ y); [reflexivity|reflexivity|apply begins_self]]|].
  eapply trun_trans; [eapply TR_step; [constructor|apply (T_up_in _ y); reflexivity]|].
  eapply trun_trans; [eapply TR_step; [constructor|apply (T_down _ y); [reflexivity|reflexivity|apply begins_self]]|constructor].
Qed.

Theorem handoff_echo z ys :
  let out := fold_left (@List.app Byte.byte) ys z in
  TRun tfresh (echoed out) /\ t_dout (echoed out) = z ++ List.concat ys.
Proof.
  cbv zeta.
  assert (R : TRun tfresh (echoed z)) by exact (echo_step [] z).
  revert z R. induction ys as [|y ys IH]; intros z R; cbn [fold_left List.concat].
  - rewrite app_nil_r. split; [exact R|reflexivity].
  - rewrite app_assoc. apply IH. eapply trun_trans; [exact R|apply echo_step].
Qed.

Lemma connect_indicates q : req_method q = s_CONNECT -> connect_payload q = false ->
  HFIngressDecisionRun.indicates (req_fields q) = false.
Proof.
  intros M C. apply payload_compatible in C. destruct (C M) as [T Z].
  unfold HFIngressDecisionRun.indicates, HFH1Detail.request_kind, HFOctets.coded_kind.
  rewrite T. destruct (field_values s_content_length (req_fields q)) eqn:L; [reflexivity|].
  rewrite <- L in *. destruct (existsb _ _) eqn:X; [|reflexivity].
  apply existsb_exists in X as (d & I & X). rewrite Forall_forall in Z.
  rewrite (Z d I) in X. discriminate.
Qed.

Lemma switch_owes_nothing q : policy q = None ->
  (req_method q = s_CONNECT \/ can_upgrade q = true) -> owes_100 q None = false.
Proof.
  intros P [M|A].
  - assert (C : connect_payload q = false).
    { unfold policy in P. destruct (destination q); try discriminate.
      destruct (connect_payload q); [|reflexivity].
      destruct (supported _), (bytes_eqb (req_method q) s_CONNECT && _); discriminate. }
    unfold owes_100. now rewrite (connect_indicates _ M C), andb_false_r.
  - unfold can_upgrade in A. rewrite !andb_true_iff in A.
    destruct A as [[[[[_ _] E] _] _] _]. apply negb_true_iff in E.
    unfold owes_100. now rewrite E.
Qed.

(** Progress of the chosen path. CONNECT takes precedence over an
    Upgrade offer and no switch follows an interim response. *)
Theorem switch_selected f e x q z cl :
  server_says reader e x = SRead q z cl -> policy q = None ->
  (req_method q = s_CONNECT \/ can_upgrade q = true) ->
  let r := if bytes_eqb (req_method q) s_CONNECT then empty_ok false else upgrade in
  drive_with f e x None = Output (wire f r (rser r)) (Handoff z).
Proof.
  intros E P U. pose proof (switch_owes_nothing _ P U) as W.
  unfold drive_with,server,dispatch,reply. rewrite E,P.
  destruct (bytes_eqb (req_method q) s_CONNECT) eqn:C; [cbv beta iota zeta; now rewrite W|].
  destruct U as [M|A]; [rewrite M in C; discriminate|rewrite A; cbv beta iota zeta; now rewrite W].
Qed.

Definition echo_closed x e := mkTun x x x x e EOpen false false true true.

Theorem handoff_end z ys e : e <> EOpen ->
  TRun tfresh (echo_closed (z ++ List.concat ys) e).
Proof.
  intros E. destruct (handoff_echo z ys) as [R H].
  cbn [echoed t_dout] in H. rewrite H in R.
  eapply trun_trans; [exact R|].
  eapply trun_trans; [eapply TR_step; [constructor|apply (T_dend _ e); [reflexivity|exact E]]|].
  eapply trun_trans; [eapply TR_step; [constructor|apply T_detect; [reflexivity|reflexivity|left; exact E]]|].
  eapply trun_trans; [eapply TR_step; [constructor|apply T_close]|constructor].
  - reflexivity.
  - reflexivity.
  - intros _. left. unfold rest_up. apply skipn_all.
  - intros N. exfalso. apply N. reflexivity.
Qed.
