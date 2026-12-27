(** A framed request at the switching boundary. Reuse the actual
    response-side states and steps of HFSwitchPath. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Response RRole Server HFContext
  HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFProxy HFRequestFields
  HFSeq HFServerConn HFClientConn HFConn HFExpectConn HFInterleave HFSwitch
  HFSwitchPath Mono HFH1Detail HFIngress HFIngressRun HFIngressDecision.
From FvHttp Require HFIngressDecisionRun.
Import ListNotations.

Section Path.
Variable l : line.
Variable z : plan.
Let q := request_of z.
Let u := outgoing z.
Let r := response_of z.
Let v := incoming z.
Variable decode : list field -> bytes -> bytes -> Prop.
Variable data : bytes.

Record framed_ready : Prop := {
  frame : RequestOctets strict u q false;
  payload : decoded_method decode q data;
  wire : RspOctets rstrict (req_method q) v r CTunnel;
  v11 : snd (req_version q) = 1;
  keep : says_close (req_fields q) = false;
  immediate : expects q = false;
  persist : c_persist (cli l) = true;
  offer : rsp_status r = 101 -> offers_upgrade q = true;
  done_info : interim (rsp_status r) = false;
  last_reply : is_final q r = true;
  close_rule : rsp_status r <> 101 -> SaysAlways (k_persist (srv l)) (rsp_fields r);
  switch_rule : SwitchOk q [r]
}.

Theorem legacy_ready : compatible q -> decoded_method decode q data ->
  ready l z -> framed_ready.
Proof.
  intros C D P. destruct P as [[N R] A B F G J K L M U V].
  constructor; try assumption. split; [exact N|]. intros y.
  apply (common _ _ _ _ _ C). apply R.
Qed.

Definition exchange :=
  move l (a1 z) (a2 z) /\ move l (a2 z) (a3 z) /\
  move l (a4 z) (a5 z) /\ move l (a5 z) (a6 z) /\
  move l (a6 z) (a7 z) /\ move l (a7 z) (a8 z).
Lemma response_steps : framed_ready -> exchange.
Proof.
  intros P. unfold exchange.
  split; [apply m2|]. split; [apply m3|]. split.
  - assert (W : Replied (Took q) [r] v CTunnel).
    { exists false. apply W_final; [exact (wire P)|exact (done_info P)|exact (offer P)]. }
    assert (S : SStep (srv l) (taken z) (decided z)).
    { refine (W_switch (srv l) (taken z) (Took q) [r] v eq_refl eq_refl eq_refl eq_refl W
        (close_rule P) _ eq_refl). intros a E. injection E as <-. exact (switch_rule P). }
    apply server_move; [apply J_server; [exact S|exists []; symmetry; apply app_nil_r|apply fin_same]|exact S| |].
    + apply quiet_step. intros s rest E. inversion E. reflexivity.
    + intros q0 r0 t. discriminate.
  - split; [apply m6|]. split; [apply m7|].
    apply client_move. apply J_client; [|exists []; symmetry; apply app_nil_r|apply fin_same].
    refine (K_final (cli l) (got z) q [] r [] CTunnel (or_introl eq_refl) eq_refl _ (last_reply P)).
    apply CS_read. change (c_in (got z)) with v. rewrite <- (app_nil_r v).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (wire P false) [])).
Qed.

(** TCP establishment or permitted Upgrade is supplied by the
    application. It cannot replace the two HTTP handshake witnesses. *)
Variable opened : request -> response -> Prop.
Definition established q' how :=
  q' = q /\ how = Accepted data /\ framed_ready /\ opened q r /\ exchange.
Variable stays : request -> handling -> Prop.
Variable refuse : request -> Prop.
Variable by_head : request -> resp -> Prop.
Definition reuses p how := stays p how /\ ~ established p how.
Definition action := HFIngressDecisionRun.move decode reuses (k_proxy (srv l)) refuse
    established (k_lim (srv l)) (k_lv (srv l)) by_head.
Definition buffered suffix := State (u ++ suffix) [] (u ++ suffix) Open.
Definition handed suffix := State (u ++ suffix) [(q,Accepted data)] suffix Tunnel.

(** The replacement for m1 is the strict sender certificate [frame].
    The replacement for m4 reads all request bytes before any suffix.
    The suffix is a boundary test, not permission to send early. *)
Definition complete :=
  framed_ready /\ exchange /\
  forall suffix,
    action fresh (HFIngressDecisionRun.BytesIn (u ++ suffix)) (buffered suffix) /\
    action (buffered suffix) (HFIngressDecisionRun.Process q (Accepted data)) (handed suffix).
Theorem handshake : framed_ready -> opened q r -> complete.
Proof.
  intros P O. pose proof (response_steps P) as X.
  split; [exact P|]. split; [exact X|]. intros suffix. split.
  - exact (HFIngressDecisionRun.Arrival _ _ _ _ _ _ _ _ [] [] [] (u++suffix)).
  - refine (HFIngressDecisionRun.Handle _ _ _ _ _ _ _ _ _ [] _ EOpen q suffix false
        (Accepted data) Tunnel _ _ _ _).
    + apply Read. eapply request_mono; [apply profile_le_strict|].
      exact (proj2 (frame P) suffix).
    + exact (payload P).
    + change (established q (Accepted data)). unfold established. auto.
    + discriminate.
Qed.
Theorem boundary suffix tail : complete ->
  reachable decode reuses (k_proxy (srv l)) refuse established (handed suffix) /\
  ClientSays (c_role (cli l)) EOpen (req_method q) (v ++ tail) (CRead r tail CTunnel).
Proof.
  intros [P [_ T]]. destruct (T suffix) as [A B]. split.
  - eapply HFIngressDecisionRun.preserves; [|exact B].
    eapply HFIngressDecisionRun.preserves; [constructor|exact A].
  - apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _
      (proj2 (wire P false) tail)).
Qed.
Theorem no_return suffix k s : complete ->
  KRun (cli l) (reader (a8 z)) k -> SRun (srv l) (writer (a8 z)) s ->
  MOver (c_mode k) /\ WOver (s_write s) /\
  c_got k = [(0,r)] /\ s_log s = [Took q] /\
  s_said s = [[r]] /\ (forall ev t, ~ action (handed suffix) ev t).
Proof.
  intros _ K S.
  destruct (client_over _ (reader (a8 z)) _ (or_introl eq_refl) K) as [C [_ [_ [G _]]]].
  destruct (server_over _ (writer (a8 z)) _ (or_introl eq_refl) S) as [W [L [R _]]].
  split; [exact C|]. split; [exact W|]. split; [exact G|].
  split; [exact L|]. split; [exact R|].
  intros ev t A. inversion A.
Qed.
Theorem tunnel_only x h b ev y j tail :
  action (State x h b Open) ev (State y j tail Tunnel) ->
  ev = HFIngressDecisionRun.Process q (Accepted data) /\
  opened q r /\ tunnel (req_method q) (rsp_status r) = true.
Proof.
  intros A. inversion A; subst.
  match goal with N : next _ _ _ _ _ _ Tunnel |- _ =>
    cbn [next] in N; destruct N as [E [F [P [O _]]]]; rewrite E,F; split; [reflexivity|];
    split; [exact O|exact (tunnel_status _ _ _ _ _ _ (proj2 (wire P false) []))] end.
Qed.
Theorem ordinary x h b ev y j tail :
  req_method q <> s_CONNECT -> rsp_status r <> 101 ->
  ~ action (State x h b Open) ev (State y j tail Tunnel).
Proof.
  intros N V A. destruct (tunnel_only _ _ _ _ _ _ _ A) as [_ [_ T]].
  unfold tunnel in T. apply orb_true_iff in T as [T|T].
  - rewrite !andb_true_iff in T. apply N. apply bytes_eqb_eq. tauto.
  - apply V. now apply Nat.eqb_eq.
Qed.

Theorem continue_http x h b p rest c how :
  FramedRequest lenient_req b p rest c ->
  eligible decode refuse p how ->
  MayGoOn (k_proxy (srv l)) p c -> reuses p how ->
  action (State x h b Open) (HFIngressDecisionRun.Process p how)
    (State x (h++[(p,how)]) rest Open).
Proof.
  intros F E G S. eapply HFIngressDecisionRun.Handle with (e:=EOpen).
  - exact (Read _ _ _ _ _ _ _ F).
  - exact E.
  - split; assumption.
  - discriminate.
Qed.
Theorem refused x h b p y j tail :
  ~ action (State x h b Open) (HFIngressDecisionRun.Process p Declined)
      (State y j tail Tunnel).
Proof. intro A. discriminate (proj1 (tunnel_only _ _ _ _ _ _ _ A)). Qed.
Theorem decline_close x h b e answer :
  ReqBegun (k_lv (srv l)) b ->
  decision (k_lim (srv l)) (k_lv (srv l)) e b (SRefuse answer) ->
  action (State x h b Open) (HFIngressDecisionRun.AbortRead answer)
    (State x h b Ended).
Proof. intros B D. eapply HFIngressDecisionRun.GiveUp; eauto. Qed.

(** Ordered path on the old points. At a4 the server has read the
    request, and has not yet written its decision. The final cursor
    handoff is checked separately once the reply path has completed. *)
Inductive hop : point -> point -> Prop :=
| queue_frame :
    RequestOctets strict (c_left (reader (a1 z))) q false ->
    c_sent (reader (a1 z)) = [q] -> c_wait (reader (a1 z)) = [q] ->
    framed_ready -> hop start (a1 z)
| consume_frame :
    decision (k_lim (srv l)) (k_lv (srv l)) EOpen (s_in (writer (a3 z)))
      (SRead q (s_in (writer (a4 z))) false) ->
    s_log (writer (a4 z)) = [Took q] -> decoded_method decode q data ->
    hop (a3 z) (a4 z)
| regular a b :
    In (a,b) [(a1 z,a2 z);(a2 z,a3 z);(a4 z,a5 z);(a5 z,a6 z);
              (a6 z,a7 z);(a7 z,a8 z)] ->
    move l a b -> hop a b.
Definition ordered :=
  hop start (a1 z) /\ hop (a1 z) (a2 z) /\ hop (a2 z) (a3 z) /\
  hop (a3 z) (a4 z) /\ hop (a4 z) (a5 z) /\ hop (a5 z) (a6 z) /\
  hop (a6 z) (a7 z) /\ hop (a7 z) (a8 z) /\
  action (buffered []) (HFIngressDecisionRun.Process q (Accepted data)) (handed []).
Theorem ordered_handshake : complete -> ordered.
Proof.
  intros [P [[A [B [C [D [E F]]]]] X]].
  unfold ordered. repeat split; try (apply regular; [cbn [In]; auto 7|assumption]).
  - apply queue_frame; try reflexivity; [exact (frame P)|exact P].
  - apply consume_frame; [|reflexivity|exact (payload P)]. apply Read.
    change (FramedRequest lenient_req u q [] false).
    pose proof (proj2 (frame P) []) as R. rewrite app_nil_r in R.
    eapply request_mono; [apply profile_le_strict|exact R].
  - exact (proj2 (X [])).
Qed.
End Path.
