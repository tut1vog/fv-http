(** * V06: composing the observation scopes of different implementations

    [NgxE2E] composes front end -> nginx -> RFC back end.  Here the back
    end is any reader of the "name: value" bytes nginx writes that is
    faithful up to some relation [Rb] ([faithful_exact] on
    [ReqFwdSp.qw_bytes_sp]), and the end-to-end observation scope is the
    intersection of the scopes of the hops.

    - [ngx_chain_gen]: the back end's requests are, position by position,
      [Rb ∘ NgxPolicy ∘ R_ngx] images of a prefix of the front end's.
    - [BackSem Rb Nb]: what [Rb] keeps: method, target, version, content,
      the Host values and the values of every name in [Nb], up to SP runs.
    - [ngx_chain_semantic]: on [N_chain Nb] -- nginx's scope
      ([NgxFull.N_ngx]), the names nginx's policy keeps
      ([NgxPolicy.ngx_kept]), and the back end's [Nb] -- the back end's
      logical requests have the front end's meaning under
      [NgxE2E.W_e2e hostv].
    - Instances: the RFC back end ([req_sim_back], every name) and HAProxy
      ([hap_back], [HapFull.keep_hap]).  [ngx_scope_in_hap]: every name
      in nginx's forwarded scope is in HAProxy's, so behind nginx the
      intersection is nginx's scope ([N_e2e]); [ngx_hap_e2e] gives both
      hops in [Full] (hop 1 over [W_ngx]/[N_ngx], hop 2 over
      [W_h1]/[N_hap]) and [Semantic] end to end over
      [W_e2e hostv]/[N_e2e].
    - [scope_strict]: the scopes differ: "x.a" is a field name HAProxy
      keeps and nginx does not ([N_ngx] takes letters, digits and '-'
      only), so the intersection is strictly smaller than HAProxy's
      scope.

    External assumptions are those of E16-E18 (nginx's code against
    [ngx_fwd] and [ngx_req], the relay loop, the bytes nginx writes) and
    HAProxy's code against [HapReq.hap_req] (the parser correspondence
    already listed for the HAProxy pair theorems). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E.
From FvHttp Require HapHeaders HapReq HapFull Deviation.
Import ListNotations.

(** ** Any back end of the "name: value" bytes *)

Definition R_chain (Rb : request -> request -> Prop) (hostv : bytes) (r3 r1 : request) : Prop :=
  exists rin rout, Rb r3 rout /\ NgxPolicy hostv rin rout /\ R_ngx rin r1.

Section Gen.
  Variable mr : mreader request byte.
  Variable Rb : request -> request -> Prop.
  Hypothesis Hb : faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr.

  Theorem ngx_chain_gen lim early hostv buffering part fuel fuel2 ws :
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    prefix_by (R_chain Rb hostv)
      (mstream mr fuel2 (qstream_sp (ngx_hop2 lim early hostv buffering part fuel ws)))
      (map qw_full ws).
  Proof.
    intros Hws Hp. set (ws2 := ngx_hop2 lim early hostv buffering part fuel ws).
    pose proof (hop_mstream _ _ _ _ _ Hb ws2 (ngx_hop2_ok _ _ _ _ _ _ ws Hp) fuel2) as H3.
    pose proof (Forall2_prefix_by _ _ _ (Forall2_flip _ _ _ (ngx_relay_close_policy lim early hostv buffering part fuel (qstream ws))))
      as H2.
    pose proof (prefix_by_map2 (fun rout rin => NgxPolicy hostv rin rout) (fun w rin => NgxPolicy hostv rin (qw_full w))
                  qw_full (fun r => r) _ _ (fun a b H => H) H2) as H2'.
    rewrite map_id in H2'.
    pose proof (is_prefix_prefix_by_l _ _ _ _ (ngx_reads_full_mr lim early hostv fuel (qstream ws))
                  (hop_mstream _ _ _ _ _ (ngx_full_exact lim) ws Hws fuel)) as H1.
    pose proof (prefix_by_trans _ _ _ _ _ (prefix_by_trans _ _ _ _ _ H3 H2') H1) as T.
    eapply prefix_by_impl; [|exact T].
    intros r3 r1 (rin & (rout & Hs & Hpol) & Hn). exists rin, rout. auto.
  Qed.
End Gen.

Definition BackSem (Rb : request -> request -> Prop) (Nb : bytes -> Prop) : Prop :=
  forall r3 rout, Rb r3 rout ->
    req_method r3 = req_method rout /\ req_target r3 = req_target rout /\
    req_version r3 = req_version rout /\ req_body r3 = req_body rout /\
    map sq (field_values Grammar.s_host (req_fields r3)) = map sq (field_values Grammar.s_host (req_fields rout)) /\
    forall nm, Nb nm -> map sq (field_values nm (req_fields r3)) = map sq (field_values nm (req_fields rout)).

Definition N_chain (Nb : bytes -> Prop) (n : h1_name) : Prop := N_e2e n /\ Nb (snd n).

Section Hop.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Lemma chain_meaning Rb Nb hostv i r3 r1 e e' :
    BackSem Rb Nb -> R_chain Rb hostv r3 r1 -> req_version r1 = (1, 1) ->
    same_meaning _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb) (h1_lreq_of conn orgs i r3 e) (h1_lreq_of conn orgs i r1 e').
  Proof.
    intros HB (rin & rout & Hr & (Pm & Pt & Pb & Pk & Pv & Ph & _) & (Nm & Nt & Nv & Nb' & Nf)) V1.
    destruct (HB _ _ Hr) as (Sm & St & Sv & Sb & Sh & Sf).
    unfold same_meaning, h1_lreq_of, h1_content, h1_auth, h1_fields, W_e2e.
    cbn [lr_content lr_auth lr_fields lr_id lr_org rw_content rw_auth rw_field].
    split; [rewrite Sm, St, Sv, Sb, Pm, Pt, Pb, Pv, Nm, Nt, Nb', V1; reflexivity|].
    split; [rewrite Sh, Ph; reflexivity|].
    split; [|split; reflexivity].
    intros [trl nm] [[[Htrl Hnm] Hk] Hn]. cbn in Htrl, Hnm, Hk, Hn. subst trl.
    rewrite (Nf nm Hnm), !map_sq_trim, (Sf nm Hn), (Pk nm Hk). reflexivity.
  Qed.

  Definition chain_read (mr : mreader request byte) (fuel : nat) (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at mr fuel (qstream_sp ws) 0).

  Theorem ngx_chain_semantic mr Rb Nb lim early hostv buffering part fuel fuel2 ws :
    faithful_exact byte qwrite request request qw_bytes_sp qw_full Rb qw_ok mr -> BackSem Rb Nb ->
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb)
      (chain_read mr fuel2 (ngx_hop2 lim early hostv buffering part fuel ws))
      (h1_sent O conn orgs ws).
  Proof.
    intros Hb HB Hws Hp. unfold Semantic, chain_read, h1_sent.
    pose proof (ngx_chain_gen mr Rb Hb lim early hostv buffering part fuel fuel2 ws Hws Hp) as H.
    assert (V : Forall (fun r => req_version r = (1, 1)) (map qw_full ws)).
    { apply Forall_map. apply Forall_forall. intros w _. reflexivity. }
    pose proof (prefix_by_Forall_r _ _ _ _ H V) as H'.
    rewrite <- (mstream_at_fst _ _ mr fuel2 _ 0) in H'.
    replace (map qw_full ws) with (map (fun we => qw_full (fst we)) (ends qw_bytes ws 0)) in H'
      by (rewrite <- (map_map fst qw_full), ends_fst; reflexivity).
    apply prefix_by_unmap in H'.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H').
    intros i [r3 e] [w e'] [He Hv]. cbn in He, Hv |- *. eapply chain_meaning; eassumption.
  Qed.
End Hop.

(** ** Instances *)

Lemma req_sim_back : BackSem req_sim (fun _ => True).
Proof.
  intros r3 rout (Sm & St & Sv & Sf & Sb & _). repeat split; auto using field_values_sim.
Qed.

Lemma hap_back : BackSem HapFull.R_hap (fun nm => HapFull.keep_hap nm = true).
Proof.
  intros r3 rout (Hm & Ht & Hv & Hb & Hh & Hf). repeat split; auto.
  - rewrite Hh. reflexivity.
  - intros nm K. rewrite (Hf nm K). reflexivity.
Qed.

Lemma has_us_alnum nm : forallb Deviation.alnum_dash nm = true -> HapHeaders.has_us nm = false.
Proof.
  induction nm as [|a nm IH]; [reflexivity|]. cbn [forallb]. intros H. apply andb_true_iff in H as [Ha Hn].
  unfold HapHeaders.has_us. cbn [existsb]. fold (HapHeaders.has_us nm). rewrite (IH Hn), orb_false_r.
  destruct (byte_eqb a x5f) eqn:E; [|reflexivity]. apply byte_eqb_eq in E. subst. discriminate Ha.
Qed.

Lemma kept_not nm a : ngx_kept nm = true -> In a ngx_req_hidden -> bytes_eqb nm a = false.
Proof.
  intros K Ha. destruct (bytes_eqb nm a) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. subst.
  unfold ngx_kept in K. replace (existsb (bytes_eqb a) ngx_req_hidden) with true in K; [discriminate|].
  symmetry. apply existsb_exists. exists a. split; [exact Ha|]. apply bytes_eqb_eq. reflexivity.
Qed.

(** Behind nginx, HAProxy's scope adds no restriction. *)
Theorem ngx_scope_in_hap n : N_e2e n -> HapFull.keep_hap (snd n) = true.
Proof.
  intros [[_ Ha] K]. unfold HapFull.keep_hap. rewrite (has_us_alnum _ Ha).
  rewrite (kept_not _ s_content_length K), (kept_not _ s_connection K), (kept_not _ HapHeaders.s_upgrade K),
    (kept_not _ s_host K); try reflexivity;
    unfold ngx_req_hidden; solve [repeat (first [left; reflexivity | right])].
Qed.

Theorem ngx_hap_e2e_semantic O conn orgs lim early hostv buffering part fuel fuel2 ws :
  Forall qw_ok ws -> (forall b, concat (part b) = b) ->
  Semantic _ _ _ _ _ _ (W_e2e hostv) N_e2e
    (HapFull.hap_read_sp O conn orgs fuel2 (ngx_hop2 lim early hostv buffering part fuel ws))
    (h1_sent O conn orgs ws).
Proof.
  intros Hws Hp.
  pose proof (ngx_chain_semantic O conn orgs HapFull.hap_full_mr HapFull.R_hap _ lim early hostv buffering part fuel fuel2 ws
                HapFull.hap_full_exact_sp hap_back Hws Hp) as H.
  eapply prefix_by_impl; [|exact H].
  intros a b (Hc & Ha & Hf & Hi & Ho). repeat split; auto.
  intros n Hn. apply Hf. split; [exact Hn|apply ngx_scope_in_hap, Hn].
Qed.

Theorem ngx_hap_e2e O conn orgs lim early hostv buffering part fuel fuel2 ws :
  Forall qw_ok ws -> (forall b, concat (part b) = b) ->
  let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
  Full _ _ _ _ _ _ W_ngx N_ngx (ngx_read O conn orgs lim fuel ws) (h1_sent O conn orgs ws) /\
  Full _ _ _ _ _ _ W_h1 HapFull.N_hap (HapFull.hap_read_sp O conn orgs fuel2 ws2) (h1_sent_sp O conn orgs ws2) /\
  Semantic _ _ _ _ _ _ (W_e2e hostv) N_e2e (HapFull.hap_read_sp O conn orgs fuel2 ws2) (h1_sent O conn orgs ws).
Proof.
  intros Hws Hp ws2. split; [apply ngx_full, Hws|]. split.
  - apply HapFull.hap_full_sp, ngx_hop2_ok, Hp.
  - apply ngx_hap_e2e_semantic; assumption.
Qed.

(** The scopes of the two implementations differ. *)
Theorem scope_strict :
  let nm := [x78; x2e; x61] in
  HapFull.keep_hap nm = true /\ ~ N_ngx (false, nm).
Proof.
  split; [reflexivity|]. intros [_ H]. discriminate H.
Qed.
