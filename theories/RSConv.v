(** What the REF proxy passes on over HTTP/1.1 means the same to HCC-X.

    [XTwo.fwd1] is the frozen relation between a message read on one hop
    and the message written on the other: the same method or status, the
    same target identity, the same content, and every end-to-end field.
    [asked_on]: it holds of a request that the proxy read and forwarded;
    [answered_on]: and of a response that it read and passed on.  Nothing
    is asked of the messages beyond their having been read and forwarded.

    The proxy may turn an absolute-form target into origin-form with Host;
    that the identity stays is [HFTargetUri.target_kept].  Where a request
    names Host in Connection, Host is dropped and the request forwarded has
    no target at all; HCC-X then has nothing to compare. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer LastHop SenderRules HFUri HFResource HFOrigin HFTargetUri HFProxy RCore5 RHop4 SFinal XOneView XTwo.
From FvHttp Require Import RefProxy RefRelay RefEntries RSH1.
From FvHttp Require RField5 SNField SNTarget XOneH13 ClientReq HFClientConn HFClientRead HFRouted.
Import ListNotations.
Set Default Goal Selector "!".

Local Abbreviation target_of := HFTargetUri.target_of.

(** ** Targets *)
Lemma no_slash_rest t : ~ In x2f t -> target_rest t = None /\ ClientReq.uri_authority t = None.
Proof.
  intros N. unfold target_rest, http_scheme, ClientReq.uri_authority. destruct (split_first COLON t) as [[s r]|] eqn:E; [|auto]. apply split_first_spec in E.
  assert (Nr : forall x y z, r = x :: y :: z -> byte_eqb x x2f = false).
  { intros x y z ->. destruct (byte_eqb x x2f) eqn:B; [|reflexivity]. apply byte_eqb_eq in B. subst x. exfalso. apply N. rewrite E. apply in_or_app. right. right. now left. }
  split.
  - destruct (_ || _); [|reflexivity]. destruct r as [|x [|y z]]; try reflexivity. now rewrite (Nr _ _ _ eq_refl).
  - destruct r as [|x [|y z]]; try reflexivity. rewrite (Nr _ _ _ eq_refl). now rewrite andb_false_r.
Qed.
Lemma slash_first_rest r : target_rest (x2f :: r) = None /\ ClientReq.uri_authority (x2f :: r) = None.
Proof.
  unfold target_rest, http_scheme, ClientReq.uri_authority. destruct (split_first COLON (x2f :: r)) as [[s z]|] eqn:E; [|auto]. apply split_first_spec in E.
  destruct s as [|c s]; [discriminate E|]. injection E as <- _. split.
  - reflexivity.
  - destruct z as [|x [|y z]]; try reflexivity.
Qed.

Theorem target_same p q q' u i : target_ok p (req_method q) (req_target q) = true -> FwdReq HFContext.Should gateway q q' ->
  target_of clear_in q = Some u -> ident_of u = Some i -> o_scheme (i_origin i) = Http -> HttpUri false u ->
  target_of clear_in q' = None \/ exists v, target_of clear_in q' = Some v /\ ident_of v = Some i.
Proof.
  intros Ok F T I Sc V. destruct (form_ok _ _ _ Ok) as (M & Cn & _). pose proof (fq_target _ _ _ _ F) as Tq. unfold next_target in Tq. cbn [gateway px_next] in Tq.
  pose proof (fq_method _ _ _ _ F) as Mq.
  (* a target that is passed on as it is *)
  assert (Same : req_target q' = req_target q -> forward_host (req_method q) (req_target q) = None -> form_of (req_method q) (req_target q) <> FAbsolute ->
    target_of clear_in q' = None \/ exists v, target_of clear_in q' = Some v /\ ident_of v = Some i).
  { intros Tt Fh Na. destruct (in_dec (list_eq_dec Byte.byte_eq_dec) s_host (conn_options (req_fields q))) as [H|H].
    - pose proof (fq_host_gone _ _ _ _ F Fh H) as G. unfold target_of in *. rewrite Mq, Tt. unfold host_field, named_auth. rewrite G. cbn [Spec.host_of in_default clear_in].
      destruct (form_of (req_method q) (req_target q)); [left; reflexivity|contradiction|right; eauto|left; reflexivity].
    - pose proof (fq_host_kept _ _ _ _ F Fh H) as G. right. exists u. split; [|exact I]. unfold target_of in *. rewrite Mq, Tt. unfold host_field. rewrite G. exact T. }
  destruct (form_of (req_method q) (req_target q)) eqn:Fo; cbn [form_rule] in M.
  - destruct (origin_slash _ M) as (r & E). destruct (slash_first_rest r) as [R1 R2]. apply Same; [rewrite Tq, E; unfold origin_target; now rewrite R1|unfold forward_host; now rewrite Fo, E|discriminate].
  - right. clear Same. unfold target_of in T. rewrite Fo in T. injection T as Eu. rewrite <- Eu in *.
    assert (FR : u_frag (parse_ref (req_target q)) = None).
    { assert (N : ~ In x23 (req_target q)) by (apply (no_char _ absolute_form); [vm_compute; reflexivity|exact M]). unfold parse_ref.
      assert (cut x23 (req_target q) = (req_target q, None)) as -> by (pose proof (cut_app x23 (req_target q) None N) as C; cbn [pre] in C; rewrite app_nil_r in C; exact C).
      destruct (cut x3f (req_target q)) as [t2 qq]. destruct (match split_first COLON t2 with Some _ => _ | None => _ end) as [s t3].
      destruct t3 as [|c1 [|c2 r]]; try reflexivity. destruct (_ && _); [destruct (to_slash r); reflexivity|reflexivity]. }
    assert (NC : req_method q <> s_CONNECT) by (intros X; apply Cn in X; discriminate X).
    assert (NCb : bytes_eqb (req_method q) s_CONNECT = false) by (apply not_true_iff_false; intros E; apply bytes_eqb_eq in E; exact (NC E)).
    set (v := parse_ref (req_target q)) in *.
    destruct (hu_auth _ _ V) as (a & A & _). assert (HP : exists hp, host_port v = Some hp) by (unfold host_port; rewrite A; eauto). destruct HP as (hp & HP).
    destruct (hu_scheme _ _ V) as (s & sc & S & SC).
    assert (Sd : Sends ToOrigin true v q').
    { constructor; [exists false; exact V| |rewrite Mq; exact NC]. exists s, hp. split; [exact S|]. split; [exact HP|]. rewrite Mq. split.
      - rewrite Tq, (origin_target_uri false _ _ V FR). fold v. unfold request_target. rewrite NCb. unfold server_wide. cbn [andb].
        destruct (u_path v) as [|c l] eqn:P, (u_qry v) eqn:Q; cbn [is_nil andb]; rewrite ?andb_true_r, ?andb_false_r; destruct (bytes_eqb (req_method q) s_OPTIONS); reflexivity.
      - apply (fq_host _ _ _ _ F). rewrite (host_for_http false _ _ V FR). exact HP. }
    destruct (target_kept _ _ _ _ clear_in Sd) as (z & Tz & [(j & Ij & Jz) _] & _).
    { intros _ s0 S0. rewrite S in S0. injection S0 as <-. pose proof (HFRouted.ident_scheme _ _ _ I S) as X. rewrite Sc in X. exact X. }
    exists z. split; [exact Tz|]. rewrite meant_same, I in Ij. congruence.
  - assert (N : ~ In x2f (req_target q)) by (apply (no_char _ connect_authority); [vm_compute; reflexivity|exact M]). destruct (no_slash_rest _ N) as [R1 R2].
    apply Same; [rewrite Tq; unfold origin_target; now rewrite R1|unfold forward_host; now rewrite Fo|discriminate].
  - apply char_matches in M. apply Same; [now rewrite Tq, M|unfold forward_host; now rewrite Fo, M|discriminate].
Qed.

(** ** Requests *)
Lemma opts_same fs : RField5.opts_of fs = conn_options fs.
Proof. reflexivity. Qed.
Theorem asked_on p x q z c q' : Req p x q z c -> forwarded_as q q' -> fwd1 (req_view q) (req_view q').
Proof.
  intros R (F & Rl & Tk). unfold req_view, h1req, fwd1. cbn [vrole vm vt vf vc vtr].
  assert (Ok : target_ok p (req_method q) (req_target q) = true) by (inversion R; subst; cbn [req_method req_target]; assumption).
  split; [reflexivity|]. split; [intros a b [= <-] [= <-]; symmetry; exact (fq_method _ _ _ _ F)|]. split.
  { intros t t' [= <-] [= <-] j j' J J'. cbn [tview_of tid] in J, J'. unfold SNTarget.hident in J, J'.
    destruct (admission q) as [Ad K]. destruct (K Tk) as (u & i & T & I & V & _).
    assert (Sc : o_scheme (i_origin i) = Http).
    { destruct (o_scheme (i_origin i)) eqn:O; [reflexivity|]. destruct (Ad Tk) as [X|[_ X]]; [discriminate X|]. discriminate X. unfold https_target. rewrite T, I, O. reflexivity. }
    change (match target_of clear_in q with Some u => ident_of u | None => None end = Some j) in J. change (match target_of clear_in q' with Some u => ident_of u | None => None end = Some j') in J'.
    rewrite T, I in J. injection J as <-. destruct (target_same _ _ _ _ _ Ok F T I Sc V) as [N|(v & Tv & Iv)]; [rewrite N in J'; discriminate J'|rewrite Tv, Iv in J'; congruence]. }
  split.
  { intros f g [= <-] [= <-] n E. apply SNField.fkeep_eq. apply (fq_fields _ _ _ _ F). exact (SNField.e2e_end gateway _ _ eq_refl E). }
  split; [intros a b [= <-] [= <-]; symmetry; exact (fq_body _ _ _ _ F eq_refl)|].
  intros a b [= <-] [= <-]. left. destruct (request_cleaned _ _ Rl) as (_ & _ & _ & Tr & _). exact Tr.
Qed.

(** ** Responses *)
Lemma no_content_read ro e m x r z k : HFClientRead.ClientSays ro e m x (HFClientRead.CRead r z k) -> no_body m (rsp_status r) = true \/ tunnel m (rsp_status r) = true -> rsp_body r = [].
Proof.
  intros C B. inversion C as [r1 x' c H| | | | |]; subst. inversion H as [x0 maj mi st rs fs x1 bd tr x2 c0 c1 _ _ Bd _]; subst. cbn [rsp_status rsp_body] in *. inversion Bd; subst; try reflexivity; destruct B; congruence.
Qed.
Theorem answered_on m u d : passed_as m u d -> (no_body m (rsp_status u) = true -> rsp_body u = []) -> fwd1 (h1rsp u) (h1rsp d).
Proof.
  intros (a & last & R & Un & E) Nb.
  assert (Sa : rsp_status d = rsp_status u /\ rsp_body d = rsp_body u /\ rsp_trailers d = [] /\ forall n, n <> s_connection -> field_values n (rsp_fields d) = field_values n (rsp_fields a)).
  { assert (Q : rsp_status a = rsp_status u /\ rsp_body a = rsp_body u /\ rsp_trailers a = []).
    { unfold relay_resp in R. cbn [gateway px_clock px_name] in R. destruct (_ && _ && _ && _); [|discriminate R]. injection R as <-. cbn [rfwd rsp_status rsp_body rsp_trailers]. split; [reflexivity|]. split; [|reflexivity].
      unfold unusable in Un. rewrite !orb_false_iff in Un. destruct Un as [[Un _] _]. unfold bodiless. rewrite Un. cbn [orb]. destruct (no_body m (rsp_status u)); [now rewrite Nb|reflexivity]. }
    destruct Q as (Q1 & Q2 & Q3). rewrite E. unfold relayed_as. destruct (last && _); [|auto]. cbn [closing rsp_status rsp_body rsp_trailers]. do 3 (split; [assumption|]). intros n N. now apply closing_values. }
  destruct Sa as (S1 & S2 & S3 & S4). unfold h1rsp, fwd1. cbn [vrole vm vt vf vc vtr]. rewrite S1, S2, S3.
  split; [reflexivity|]. split; [intros ? ? [= <-] [= <-]; reflexivity|]. split; [intros ? ? X; discriminate X|]. split.
  { intros f g [= <-] [= <-] n X. apply SNField.fkeep_eq. pose proof (SNField.e2e_end gateway _ _ eq_refl X) as (N1 & N2 & N3 & _). change (RField5.opts_of (rsp_fields u)) with (conn_options (rsp_fields u)) in N1.
    unfold remade_req in N3. cbn [In] in N3. rewrite S4 by (intros ->; tauto). rewrite (response_values _ _ _ _ R) by (intros ->; tauto).
    assert (H1Ser.hop (conn_options (rsp_fields u)) n = false) as ->; [|reflexivity]. apply not_true_iff_false. intros H. unfold H1Ser.hop in H. apply existsb_exists in H as (b & I & B). apply bytes_eqb_eq in B. subst b.
    apply in_app_iff in I as [I|I]; [|exact (N1 I)]. unfold hop_known in N2. cbn [In] in I, N2. intuition (subst; tauto). }
  split; [intros ? ? [= <-] [= <-]; reflexivity|]. intros ? ? _ [= <-]. now left.
Qed.
