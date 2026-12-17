(** * V05: the full observation across two hops, front end to nginx to an RFC back end

    The chain: a front end writes [ws] (each in [qw_ok]) on hop 1; nginx
    reads them ([NgxFull.ngx_full_mr]), and its relay with lifecycle
    ([RelayClose.ngx_relay_close]) writes on hop 2 the bytes nginx
    really writes ([ReqFwdSp.qstream_sp]); an RFC 9112 back end of any
    profile [q] reads them ([InstH1.spec_full_mr]).

    The end-to-end relation is the composition of the three per-hop
    relations, in this order:

      [R_e2e hostv r3 r1 := exists rin rout,
         req_sim r3 rout /\ NgxPolicy hostv rin rout /\ R_ngx rin r1]

    (hop 2 up to SP runs, nginx's declared policy [NgxPolicy.NgxPolicy],
    hop 1 on nginx's view [NgxFull.R_ngx]).

    - [ngx_e2e_chain]: the requests the back end takes off hop 2 are, in
      order and position by position, [R_e2e] images of a prefix of the
      requests the front end wrote: none is made up, moved or taken after
      nginx closes the connection.
    - [ngx_e2e_meaning], [ngx_e2e_semantic]: on the observation scope
      common to all hops, [N_e2e] (header fields whose names nginx keeps:
      [N_ngx] and not in [Pair.ngx_req_hidden]), the back end's logical
      requests have the meaning of the front end's under the declared
      rewrites [W_e2e hostv]: method, target, version and content equal;
      authority replaced by [hostv] (up to SP runs); field values those
      of the front end up to SP runs and OWS trimming.  This is
      [CompSpec.Semantic], not [Full]: the request ends are offsets on
      two different carriers (hop 1 and hop 2) and are not comparable;
      the boundary half of [Full] is stated per hop in [ngx_e2e].
    - [ngx_e2e]: the three statements at once: [Full] on hop 1 (over
      [W_ngx]/[N_ngx]), [Full] on hop 2 (over [W_h1], every name),
      [Semantic] end to end (over [W_e2e hostv]/[N_e2e]).

    Origin: as in [InstH1.h1_full], both ends attribute position i to
    [orgs i]; the theorem says position i on hop 2 is position i on hop 1
    (no reordering, no request made up), and [h1_full_indep] states what
    two independent origin records must agree on.  Trailers, the names
    in [ngx_req_hidden] and names that are not [alnum_dash] are outside
    [N_e2e]: nginx drops or rewrites them ([NgxFull.ngx_drops_fields],
    [NgxPolicy.NgxPolicy]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine Middle RelayClose InstH1 SpFull NgxFull NgxPolicy.
Import ListNotations.
From Stdlib Require String.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** Lists *)

Lemma prefix_by_map2 {X Y X' Y'} (R : X' -> Y' -> Prop) (S : X -> Y -> Prop) (f : X -> X') (g : Y -> Y') l1 l2 :
  (forall a b, S a b -> R (f a) (g b)) -> prefix_by S l1 l2 -> prefix_by R (map f l1) (map g l2).
Proof.
  intros Hi (k & Hk & H). exists k. split; [rewrite length_map; exact Hk|].
  replace (firstn k (map g l2)) with (map g (firstn k l2))
    by (clear; revert k; induction l2 as [|y l IH]; intros [|k]; cbn; f_equal; auto).
  induction H; constructor; auto.
Qed.

Lemma prefix_by_unmap {X Y X' Y'} (R : X' -> Y' -> Prop) (f : X -> X') (g : Y -> Y') l1 l2 :
  prefix_by R (map f l1) (map g l2) -> prefix_by (fun a b => R (f a) (g b)) l1 l2.
Proof.
  intros (k & Hk & H). rewrite length_map in Hk. exists k. split; [exact Hk|].
  replace (firstn k (map g l2)) with (map g (firstn k l2)) in H
    by (clear; revert k; induction l2 as [|y l IH]; intros [|k]; cbn; f_equal; auto).
  revert H. generalize (firstn k l2). clear. induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H;
    inversion H; subst; constructor; auto.
Qed.

Lemma prefix_by_Forall_r {X Y} (R : X -> Y -> Prop) (P : Y -> Prop) l1 l2 :
  prefix_by R l1 l2 -> Forall P l2 -> prefix_by (fun a b => R a b /\ P b) l1 l2.
Proof.
  intros (k & Hk & H) HP. exists k. split; [exact Hk|].
  assert (HP' : Forall P (firstn k l2)).
  { clear -HP. revert k. induction HP as [|y l Hy _ IH]; intros [|k]; cbn; constructor; auto. }
  revert HP'. clear -H. induction H; intros HP; constructor; inversion HP; subst; auto.
Qed.

Lemma Forall2_prefix_by {X Y} (R : X -> Y -> Prop) l1 l2 : Forall2 R l1 l2 -> prefix_by R l1 l2.
Proof.
  intros H. exists (length l2). split; [lia|]. rewrite firstn_all. exact H.
Qed.

Lemma Forall2_flip {X Y} (R : X -> Y -> Prop) l1 l2 : Forall2 R l1 l2 -> Forall2 (fun b a => R a b) l2 l1.
Proof. induction 1; constructor; auto. Qed.

Lemma is_prefix_prefix_by_l {X Y} (R : X -> Y -> Prop) (a b : list X) (c : list Y) :
  is_prefix a b -> prefix_by R b c -> prefix_by R a c.
Proof.
  intros Hp H. pose proof (prefix_by_trans _ _ _ _ _ (is_prefix_prefix_by _ _ Hp) H) as T.
  eapply prefix_by_impl; [|exact T]. intros x z (y & <- & Hy). exact Hy.
Qed.

(** A hop, as a positional prefix of the written views. *)
Lemma hop_mstream {A W Q Q'} (wbytes : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) mr :
  faithful_exact A W Q Q' wbytes view R P mr -> forall ws, Forall P ws -> forall fuel,
  prefix_by R (mstream mr fuel (carrier wbytes ws)) (map view ws).
Proof.
  intros Hf ws Hws fuel.
  pose proof (hop_safe_ends _ _ _ _ wbytes view R P mr Hf ws Hws fuel 0) as H.
  rewrite <- (mstream_at_fst _ _ mr fuel _ 0).
  replace (map view ws) with (map (fun we => view (fst we)) (ends wbytes ws 0))
    by (rewrite <- (map_map fst view), ends_fst; reflexivity).
  eapply prefix_by_map2; [|exact H]. intros a b [Hr _]. exact Hr.
Qed.

(** ** The chain *)

Definition R_e2e (hostv : bytes) (r3 r1 : request) : Prop :=
  exists rin rout, req_sim r3 rout /\ NgxPolicy hostv rin rout /\ R_ngx rin r1.

Definition ngx_hop2 lim early hostv buffering part fuel (ws : list qwrite) : list qwrite :=
  ngx_relay_close lim early hostv buffering part fuel (qstream ws).

Lemma ngx_hop2_ok lim early hostv buffering part fuel ws :
  (forall b, concat (part b) = b) -> Forall qw_ok (ngx_hop2 lim early hostv buffering part fuel ws).
Proof.
  intros Hp. eapply Forall_impl; [apply ngx_front_ok|]. apply ngx_relay_close_front, Hp.
Qed.

Theorem ngx_e2e_chain lim early hostv buffering part q fuel fuel2 ws :
  Forall qw_ok ws -> (forall b, concat (part b) = b) ->
  prefix_by (R_e2e hostv)
    (mstream (spec_full_mr q) fuel2 (qstream_sp (ngx_hop2 lim early hostv buffering part fuel ws)))
    (map qw_full ws).
Proof.
  intros Hws Hp. set (ws2 := ngx_hop2 lim early hostv buffering part fuel ws).
  (* hop 2 *)
  pose proof (hop_mstream _ _ _ _ _ (spec_full_exact_sp q) ws2 (ngx_hop2_ok _ _ _ _ _ _ ws Hp) fuel2) as H3.
  (* nginx *)
  pose proof (Forall2_prefix_by _ _ _ (Forall2_flip _ _ _ (ngx_relay_close_policy lim early hostv buffering part fuel (qstream ws))))
    as H2.
  pose proof (prefix_by_map2 (fun rout rin => NgxPolicy hostv rin rout) (fun w rin => NgxPolicy hostv rin (qw_full w))
                qw_full (fun r => r) _ _ (fun a b H => H) H2) as H2'.
  rewrite map_id in H2'.
  (* hop 1 *)
  pose proof (is_prefix_prefix_by_l _ _ _ _ (ngx_reads_full_mr lim early hostv fuel (qstream ws))
                (hop_mstream _ _ _ _ _ (ngx_full_exact lim) ws Hws fuel)) as H1.
  pose proof (prefix_by_trans _ _ _ _ _ (prefix_by_trans _ _ _ _ _ H3 H2') H1) as T.
  eapply prefix_by_impl; [|exact T].
  intros r3 r1 (rin & (rout & Hs & Hpol) & Hn). exists rin, rout. auto.
Qed.

(** ** The meaning *)

Definition W_e2e (hostv : bytes) : rewrites h1_cont (list bytes) h1_name bytes :=
  Rw _ _ _ _ eq (fun _ a => map sq a = [sq hostv]) (fun _ s r => map sq s = map sq (map trim r)).

Definition N_e2e (n : h1_name) : Prop := N_ngx n /\ ngx_kept (snd n) = true.

Lemma map_sq_trim l : map sq (map trim l) = map trim (map sq l).
Proof. rewrite !map_map. apply map_ext. apply sq_trim. Qed.

Section Hop.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Lemma ngx_e2e_meaning hostv i r3 r1 e e' :
    R_e2e hostv r3 r1 -> req_version r1 = (1, 1) ->
    same_meaning _ _ _ _ _ _ (W_e2e hostv) N_e2e (h1_lreq_of conn orgs i r3 e) (h1_lreq_of conn orgs i r1 e').
  Proof.
    intros (rin & rout & (Sm & St & Sv & Sf & Sb & _) & (Pm & Pt & Pb & Pk & Pv & Ph & _) & (Nm & Nt & Nv & Nb & Nf)) V1.
    unfold same_meaning, h1_lreq_of, h1_content, h1_auth, h1_fields, W_e2e.
    cbn [lr_content lr_auth lr_fields lr_id lr_org rw_content rw_auth rw_field].
    split; [rewrite Sm, St, Sv, Sb, Pm, Pt, Pb, Pv, Nm, Nt, Nb, V1; reflexivity|].
    split; [pose proof (field_values_sim Grammar.s_host _ _ Sf) as X; rewrite Ph in X; exact X|].
    split; [|split; reflexivity].
    intros [trl nm] [[Htrl Hnm] Hk]. cbn in Htrl, Hnm, Hk. subst trl.
    rewrite (Nf nm Hnm), !map_sq_trim, (field_values_sim _ _ _ Sf), (Pk nm Hk). reflexivity.
  Qed.

  Theorem ngx_e2e_semantic lim early hostv buffering part q fuel fuel2 ws :
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    Semantic _ _ _ _ _ _ (W_e2e hostv) N_e2e
      (h1_read_sp O conn orgs q fuel2 (ngx_hop2 lim early hostv buffering part fuel ws))
      (h1_sent O conn orgs ws).
  Proof.
    intros Hws Hp. unfold Semantic, h1_read_sp, h1_sent.
    pose proof (ngx_e2e_chain lim early hostv buffering part q fuel fuel2 ws Hws Hp) as H.
    assert (V : Forall (fun r => req_version r = (1, 1)) (map qw_full ws)).
    { apply Forall_map. apply Forall_forall. intros w _. reflexivity. }
    pose proof (prefix_by_Forall_r _ _ _ _ H V) as H'.
    rewrite <- (mstream_at_fst _ _ (spec_full_mr q) fuel2 _ 0) in H'.
    replace (map qw_full ws) with (map (fun we => qw_full (fst we)) (ends qw_bytes ws 0)) in H'
      by (rewrite <- (map_map fst qw_full), ends_fst; reflexivity).
    apply prefix_by_unmap in H'.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H').
    intros i [r3 e] [w e'] [He Hv]. cbn in He, Hv |- *. apply ngx_e2e_meaning; assumption.
  Qed.

  (** Both hops in full, and the meaning end to end. *)
  Theorem ngx_e2e lim early hostv buffering part q fuel fuel2 ws :
    Forall qw_ok ws -> (forall b, concat (part b) = b) ->
    let ws2 := ngx_hop2 lim early hostv buffering part fuel ws in
    Full _ _ _ _ _ _ W_ngx N_ngx (ngx_read O conn orgs lim fuel ws) (h1_sent O conn orgs ws) /\
    Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read_sp O conn orgs q fuel2 ws2) (h1_sent_sp O conn orgs ws2) /\
    Semantic _ _ _ _ _ _ (W_e2e hostv) N_e2e (h1_read_sp O conn orgs q fuel2 ws2) (h1_sent O conn orgs ws).
  Proof.
    intros Hws Hp ws2. split; [apply ngx_full, Hws|]. split.
    - apply h1_full_sp, ngx_hop2_ok, Hp.
    - apply ngx_e2e_semantic; assumption.
  Qed.
End Hop.

(** ** The declared rewrites are needed

    One write with Host "a", a kept field "x-a" and a hop-by-hop
    "Keep-Alive": nginx forwards it with Host "b" (its configured value),
    "x-a" unchanged, "Keep-Alive" removed.  The authority on hop 2 is not
    the front end's, so the end-to-end statement holds under
    [W_e2e hostv], not under the rewrites of a single hop ([W_h1]). *)
Definition w_pol : qwrite :=
  mkQw hex (b2 "GET") (b2 "/") [(b2 "Host", b2 "a"); (b2 "x-a", b2 "1"); (b2 "Keep-Alive", b2 "5")] QLen [].

Theorem ngx_policy_rewrites :
  qw_ok w_pol /\
  exists w2, ngx_hop2 1000 never (b2 "b") true (fun d => [d]) 2 [w_pol] = [w2] /\
    field_values s_host (req_fields (qw_full w_pol)) = [b2 "a"] /\
    field_values s_host (req_fields (qw_full w2)) = [b2 "b"] /\
    field_values (b2 "x-a") (req_fields (qw_full w2)) = field_values (b2 "x-a") (req_fields (qw_full w_pol)) /\
    field_values (b2 "keep-alive") (req_fields (qw_full w_pol)) = [b2 "5"] /\
    field_values (b2 "keep-alive") (req_fields (qw_full w2)) = [].
Proof.
  split.
  - split; [apply hex_hx_ok|split; [vm_compute; reflexivity|]].
    cbn [qfr_ok qw_fs qw_fr qw_body]. vm_compute. split; reflexivity.
  - eexists. split; [vm_compute; reflexivity|]. vm_compute. repeat split.
Qed.
