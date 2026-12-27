(** Smaller entries of HF's lists, for the HTTP/1.1 roles. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require HFIngressResponse HFH1CoverageWire HFRelayScope HFFieldPolicyRoute Conditional HFProcessing SenderRules RefCore RefVerdict.
From FvHttp Require Import Bytes Grammar Abnf Spec Exec H1Ser ClientReq HFContext HFUri HFResource HFTargetUri HFProxy HFServerRead HFClientConn HFPipe RefClient RefOutbound RefProxy.
Import ListNotations.

(** A response whose framing cannot be recovered is never delivered, and
    nothing after it is. *)
Theorem fatal_undelivered k q : HFIngressResponse.at_front q k ->
  forall t, KRun ua k t -> HFIngressResponse.at_front q t /\ c_got t = c_got k.
Proof. intros A t R. exact (HFIngressResponse.no_later_delivery _ _ _ _ A R). Qed.

(** CONNECT: the target is an authority, and Host repeats it. *)
Theorem connect_host t h b chunk expect up w n : build_safe s_CONNECT t h b chunk expect up = Some (w,n) ->
  let q := cli_req s_CONNECT t h b chunk expect up in
  matches (form_rule FAuthority) t /\ exists u, target_of clear_conn q = Some u /\ HFH1CoverageWire.HostFrom u (req_fields q).
Proof.
  intros B q. unfold build_safe in B. cbv zeta in B. destruct (_ && target_check _) eqn:K; [|discriminate].
  rewrite !andb_true_iff in K. destruct K as [[P C] K]. fold q in K.
  unfold client_ok in C. cbv zeta in C. rewrite !andb_true_iff in C. assert (S : ser_ok (cli_req s_CONNECT t h b false expect up) = true) by apply C.
  unfold ser_ok in S. rewrite !andb_true_iff in S. assert (T : target_ok strict s_CONNECT t = true) by apply S.
  split; [exact (proj1 (form_ok _ _ _ T))|]. unfold target_check in K. apply andb_true_iff in K as [_ K].
  assert (E : target_of clear_conn q = Some (mkRef (Some (scheme_name Http)) (Some t) [] None None)) by reflexivity.
  rewrite E in K |- *. eexists. split; [reflexivity|]. apply andb_true_iff in K as [K _]. apply http_uri_ok_iff in K.
  destruct K as [_ (a & A & _ & _ & U) _ _]. cbn [u_auth] in A. injection A as <-. specialize (U eq_refl).
  unfold HFH1CoverageWire.HostFrom, host_port. cbn [u_auth].
  assert (H : field_values s_host (req_fields q) = [t]).
  { unfold cli_permitted in P. rewrite !andb_true_iff in P. destruct P as [[P1 P2] _].
    rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in P2. cbn [negb orb] in P2. apply negb_true_iff in P2. rewrite !orb_false_iff in P2. destruct P2 as [[-> ->] ->].
    unfold q, cli_req. cbn [req_fields extras app]. unfold cli_frame. destruct (SenderRules.ua_cl s_CONNECT b); reflexivity. }
  rewrite H. f_equal. unfold parse_auth in U |- *. destruct (split_first x40 t) as [[l r]|]; [destruct (split_hp r); discriminate|].
  pose proof (print_split_hp t) as Z. destruct (split_hp t) as [x y]. symmetry. exact Z.
Qed.

(** The conditions of a request go on unchanged, unless it calls them
    hop-by-hop itself. *)
Theorem conditions_kept q a : FwdReq HFContext.Should gateway q a -> (forall n, In n cond_names -> ~ In n (conn_options (req_fields q))) ->
  HFRelayScope.conditions (req_fields q) (req_fields a).
Proof.
  intros F N n I. split.
  - left. apply (fq_fields _ _ _ _ F). split; [now apply N|]. clear -I.
    cbn [cond_names In] in I. repeat (destruct I as [<-|I]); try destruct I; (split; [|split; [|reflexivity]]); intros J; cbv in J; intuition discriminate.
  - intros J. destruct (fq_hop _ _ _ _ F) as [O _]. specialize (O _ J). apply bytes_eqb_eq in O. subst n. cbv in I. intuition discriminate.
Qed.

(** What the server reads has a proper target and Host. *)
Definition kind_of (f : tform) := match f with FAuthority => HFFieldPolicyRoute.HostPort | FAsterisk => HFFieldPolicyRoute.Star | _ => HFFieldPolicyRoute.Ordinary end.
Theorem accepted_target e x q z c : server_says RefCore.reader e x = SRead q z c ->
  matches (form_rule (form_of (req_method q) (req_target q))) (req_target q) /\
  HFFieldPolicyRoute.ProperTarget (req_method q) (kind_of (form_of (req_method q) (req_target q))) /\
  host_ok (snd (req_version q)) (req_fields q) = true.
Proof.
  intros S. pose proof (RefVerdict.read_req _ _ _ _ _ S) as R. inversion R; subst. cbn [req_method req_target req_version req_fields snd].
  match goal with T : target_ok _ _ _ = true |- _ => destruct (form_ok _ _ _ T) as (F & A & B) end.
  split; [exact F|]. split; [|assumption]. unfold kind_of. destruct (form_of _ _); cbn; auto. now apply A.
Qed.
Theorem conditions_same x q a : FwdReq HFContext.Should gateway q a -> (forall n, In n cond_names \/ n = Conditional.s_range -> ~ In n (conn_options (req_fields q))) ->
  HFProcessing.FwdKeeps x q a.
Proof.
  intros F N. split; [exact (fq_method _ _ _ _ F)|].
  assert (K : forall n, In n cond_names \/ n = Conditional.s_range -> field_values n (req_fields a) = field_values n (req_fields q)).
  { intros n I. apply (fq_fields _ _ _ _ F). split; [now apply N|]. clear -I.
    destruct I as [I|I]; [cbn [cond_names In] in I; repeat (destruct I as [<-|I]); try destruct I|subst n]; (split; [|split; [|reflexivity]]); intros J; cbv in J; intuition discriminate. }
  split; [intros n I; apply K; now left|left; apply K; now right].
Qed.
