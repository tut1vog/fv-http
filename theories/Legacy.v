(** * E02: the legacy observation as a special case of the new specification

    End-to-End Composition & Proof Migration, item E02.  Most pair
    theorems of this repository were proved before the logical request
    [CompSpec.lreq] existed.  They have one shape ([LegacyPrefix]):

      exists k, k <= length ws /\
        be_stream be fuel (qstream ws) = map qw_view (firstn k ws)

    that is, on one HTTP/1.1 connection, read to the end of the input, the
    back end's (method, target, content) list is a prefix of the front
    end's ([Refine.NoSmuggle] is the same statement quantified over the
    writes).  This file says exactly which new property that is, so that
    the old proofs are reused rather than redone:

    - [legacy_iff_nosmuggle]: [LegacyPrefix] for every connection of a
      write class is [Refine.NoSmuggle];
    - [legacy_obsby]: [LegacyPrefix] is [CompObs.ObsBy K_old] on the
      lifted logical requests ([lift]), with [K_old] = identity, origin
      and content, where content is the legacy view (method, target,
      content).  Identity is positional and the origin is read from one
      table on both sides, so these two dimensions hold by construction:
      the old theorem says nothing about origin records
      ([legacy_origin_constructive]);
    - [full_legacy]: [CompSpec.Full] under [InstH1.W_h1] implies
      [ObsBy K_old] on the projection [project] that forgets boundary,
      version, authority and fields -- the new theorem is at least as
      strong ([h1_full_legacy] is the RFC instance: [InstH1.h1_full]
      gives the legacy statement back, for the lifecycle-preserving
      reader);
    - the converse fails, in each forgotten dimension
      ([legacy_not_full_auth], [legacy_not_full_end],
      [legacy_not_full_version]): the legacy observation is a projection
      of the content dimension, not a subset of the dimensions, so the
      bridge is [LegacyPrefix <-> ProjectedPrefix], not
      [LegacyPrefix <-> ObsBy K] for a [K] of [CompObs.dim];
    - termination conventions: the legacy back end type
      [ReqFwd.backend] merges wait, reject and close into [None] and has
      no close flag.  On a whole input the lifecycle-preserving reader
      [CompInst.spec_view_mr] takes a prefix of what the legacy reader
      takes ([view_prefix_legacy]), so every legacy prefix theorem implies
      the one for the lifecycle-preserving reader
      ([legacy_to_view]); they differ after a request that closes the
      connection, where the legacy reader goes on reading
      ([legacy_reads_past_close]).  A legacy theorem is therefore a
      statement about a back end that never closes, and stays sound for
      one that does.

    Nothing in this file changes an existing definition. *)

From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Exec ReqFwd Refine CompSpec CompStream CompRefine
  CompObs CompInst InstH1 Pair HapFwdPos PingoraFwd.
Import ListNotations.

(** ** The legacy statement *)

Definition LegacyPrefix (be : backend) (fuel : nat) (ws : list qwrite) : Prop :=
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).

Lemma Forall2_eq_refl {X} (l : list X) : Forall2 eq l l.
Proof. induction l; constructor; auto. Qed.

Lemma Forall2_eq_eq {X} (l1 l2 : list X) : Forall2 eq l1 l2 -> l1 = l2.
Proof. induction 1; subst; reflexivity. Qed.

(** [LegacyPrefix] is [prefix_by eq] on the views. *)
Theorem legacy_prefix_by be fuel ws :
  LegacyPrefix be fuel ws <-> prefix_by eq (be_stream be fuel (qstream ws)) (map qw_view ws).
Proof.
  split.
  - intros (k & Hk & E). exists k. split; [rewrite length_map; exact Hk|].
    rewrite E, <- firstn_map. apply Forall2_eq_refl.
  - intros H. exact (prefix_eq_firstn qw_view _ ws H).
Qed.

Theorem legacy_iff_nosmuggle (F : qwrite -> Prop) be :
  (forall fuel ws, Forall F ws -> LegacyPrefix be fuel ws) <-> NoSmuggle F be.
Proof.
  unfold NoSmuggle, obs_prefix, observed, forwarded. split.
  - intros H fuel ws Hws. destruct (H fuel ws Hws) as (k & Hk & E).
    exists k. rewrite length_map, firstn_map. auto.
  - intros H fuel ws Hws. destruct (H fuel ws Hws) as (k & Hk & E).
    exists k. rewrite length_map, firstn_map in *. auto.
Qed.

(** ** Lifting the legacy view to logical requests

    The i-th view on connection [conn] becomes the logical request with
    identity [IdH1 conn i], origin [orgs i], content the view, and
    nothing on the boundary, authority or fields. *)
Section Lift.
  Variable O : Type.

  Definition lreq_old := lreq rid O obs unit unit unit.

  Definition K_old (d : dim unit) : Prop :=
    match d with DId _ | DOrg _ | DContent _ => True | _ => False end.

  Definition lift_one (conn : nat) (orgs : nat -> O) (i : nat) (o : obs) : lreq_old :=
    LReq (IdH1 conn i) (orgs i) 0 o tt (fun _ => []).

  Definition lift (conn : nat) (orgs : nat -> O) (l : list obs) : list lreq_old :=
    imap 0 (lift_one conn orgs) l.

  Lemma Forall2_imap_inv {X1 X2 Y1 Y2} (R : X1 -> X2 -> Prop) (S : Y1 -> Y2 -> Prop) f g :
    (forall i a b, S (f i a) (g i b) -> R a b) ->
    forall l1 l2 n, Forall2 S (imap n f l1) (imap n g l2) -> Forall2 R l1 l2.
  Proof.
    intros H l1. induction l1 as [|a l1 IH]; intros [|b l2] n F; cbn in F; inversion F; subst; constructor; eauto.
  Qed.

  Lemma prefix_by_imap_inv {X1 X2 Y1 Y2} (R : X1 -> X2 -> Prop) (S : Y1 -> Y2 -> Prop) f g n l1 l2 :
    (forall i a b, S (f i a) (g i b) -> R a b) ->
    prefix_by S (imap n f l1) (imap n g l2) -> prefix_by R l1 l2.
  Proof.
    intros H (k & Hk & F). exists k. rewrite imap_length in Hk. split; [exact Hk|].
    rewrite imap_firstn in F. exact (Forall2_imap_inv R S f g H _ _ n F).
  Qed.

  (** The bridge: the legacy prefix is [ObsBy K_old] on the lifts. *)
  Theorem legacy_obsby conn orgs (a b : list obs) :
    prefix_by eq a b <-> ObsBy _ _ _ _ _ _ K_old (lift conn orgs a) (lift conn orgs b).
  Proof.
    split.
    - apply prefix_by_imap. intros i x y ->. apply obs_refl.
    - apply prefix_by_imap_inv. intros i x y (_ & _ & _ & H & _). exact (H I).
  Qed.

  Corollary legacy_pair_obsby be fuel ws conn orgs :
    LegacyPrefix be fuel ws <->
    ObsBy _ _ _ _ _ _ K_old (lift conn orgs (be_stream be fuel (qstream ws))) (lift conn orgs (map qw_view ws)).
  Proof. rewrite legacy_prefix_by. apply legacy_obsby. Qed.

  (** Every legacy pair theorem is an [ObsBy K_old] theorem: the old proof
      is reused unchanged, only this bridge is new. *)
  Corollary obsby_of_legacy (P : qwrite -> Prop) be :
    (forall fuel ws, Forall P ws -> LegacyPrefix be fuel ws) ->
    forall fuel ws conn orgs, Forall P ws ->
    ObsBy _ _ _ _ _ _ K_old (lift conn orgs (be_stream be fuel (qstream ws))) (lift conn orgs (map qw_view ws)).
  Proof. intros H fuel ws conn orgs Hws. apply legacy_pair_obsby, H, Hws. Qed.

  (** Identity and origin in [K_old] hold by construction: the lift takes
      both from the position, so any two lists of the same length agree
      on them.  The legacy theorems carry no evidence about origin
      records ([InstH1.h1_full_indep] is where that evidence enters). *)
  Theorem legacy_origin_constructive conn orgs (a b : list obs) :
    length a <= length b ->
    prefix_by (fun x y => lr_id x = lr_id y /\ lr_org x = lr_org y) (lift conn orgs a) (lift conn orgs b).
  Proof.
    intros L. apply prefix_by_intro; [unfold lift; rewrite !imap_length; exact L|].
    unfold lift. rewrite imap_length, imap_firstn. generalize 0.
    assert (G : forall n (l1 l2 : list obs), length l1 <= length l2 ->
              Forall2 (fun x y => lr_id x = lr_id y /\ lr_org x = lr_org y)
                (imap n (lift_one conn orgs) l1) (imap n (lift_one conn orgs) (firstn (length l1) l2))).
    { intros n l1. revert n. induction l1 as [|x l1 IH]; intros n [|y l2] H; cbn in H |- *; try lia; constructor.
      - split; reflexivity.
      - apply IH. lia. }
    intros n. apply G, L.
  Qed.
End Lift.

Arguments lift {O}.
Arguments lift_one {O}.

(** ** The new theorem implies the old one *)
Section Project.
  Variable O : Type.

  Definition legacy_of_h1 (c : h1_cont) : obs := let '(m, t, _, b) := c in (m, t, b).

  Definition project_one (a : h1_lreq O) : lreq_old O :=
    LReq (lr_id a) (lr_org a) 0 (legacy_of_h1 (lr_content a)) tt (fun _ => []).

  Definition project (l : list (h1_lreq O)) : list (lreq_old O) := map project_one l.

  Lemma prefix_by_map2 {X1 X2 Y1 Y2} (R : Y1 -> Y2 -> Prop) (f : X1 -> Y1) (g : X2 -> Y2) l1 l2 :
    prefix_by (fun a b => R (f a) (g b)) l1 l2 -> prefix_by R (map f l1) (map g l2).
  Proof.
    intros (k & Hk & F). exists k. rewrite length_map. split; [exact Hk|].
    rewrite firstn_map. induction F; constructor; auto.
  Qed.

  (** Full (any field set, H1 rewrites) gives the projected legacy
      prefix.  The same holds for any rewrites that are equality on
      content: [W_h1] is one. *)
  Theorem full_legacy N r s :
    Full _ _ _ _ _ _ W_h1 N r s -> ObsBy _ _ _ _ _ _ K_old (project r) (project s).
  Proof.
    intros H. apply prefix_by_map2. refine (prefix_by_impl _ _ _ _ _ H).
    intros a b (_ & Hc & _ & _ & Hi & Ho). cbn in Hc.
    repeat split; intros; cbn; try contradiction; try congruence.
  Qed.

  (** Projection of what the front end sent is the lift of its views. *)
  Lemma project_sent conn orgs ws :
    project (h1_sent O conn orgs ws) = lift conn orgs (map qw_view ws).
  Proof.
    unfold project, h1_sent, lift.
    assert (G : forall ws n off,
      map project_one (imap n (fun i we => h1_lreq_of conn orgs i (qw_full (fst we)) (snd we)) (ends qw_bytes ws off))
      = imap n (lift_one conn orgs) (map qw_view ws)).
    { induction ws0 as [|w ws0 IH]; intros n off; [reflexivity|]. cbn. f_equal. apply IH. }
    apply G.
  Qed.

  (** And of what the RFC back end read, the lift of the lifecycle-
      preserving reader [spec_view_mr]'s views. *)
  Lemma project_read conn orgs q fuel ws :
    project (h1_read O conn orgs q fuel ws) = lift conn orgs (mstream (spec_view_mr q) fuel (qstream ws)).
  Proof.
    unfold project, h1_read, lift.
    assert (G : forall fuel x n off,
      map project_one (imap n (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at (spec_full_mr q) fuel x off))
      = imap n (lift_one conn orgs) (mstream (spec_view_mr q) fuel x)).
    { induction fuel0 as [|f IH]; intros x n off; [reflexivity|]. cbn [mstream_at mstream].
      unfold spec_full_mr at 1, spec_view_mr at 1.
      destruct (spec q x) as [r rest c| |]; [|reflexivity|reflexivity].
      destruct c; cbn [imap map]; f_equal; try apply IH; unfold project_one, lift_one, h1_lreq_of; reflexivity. }
    apply G.
  Qed.
End Project.

Arguments project {O}.

(** [InstH1.h1_full] gives the legacy statement back, for any profile,
    on the lifecycle-preserving reader. *)
Theorem h1_full_legacy q fuel ws :
  Forall qw_ok ws -> prefix_by eq (mstream (spec_view_mr q) fuel (qstream ws)) (map qw_view ws).
Proof.
  intros Hws. pose proof (full_legacy _ _ _ _ (h1_full unit 0 (fun _ => tt) q fuel ws Hws)) as H.
  rewrite project_read, project_sent in H. apply legacy_obsby in H. exact H.
Qed.

(** ** The converse fails

    Three pairs of one-request lists on which the projected legacy prefix
    holds and [Full] does not: they differ only in the Host value, only in
    the boundary, only in the HTTP version.  The legacy observation is a
    projection of content, not a set of dimensions. *)
Definition ex_req (v : nat * nat) (host : bytes) (e : nat) : h1_lreq unit :=
  LReq (IdH1 0 0) tt e ([x47], [x2f], v, []) [host] (fun _ => []).

Lemma one_legacy (a b : h1_lreq unit) :
  legacy_of_h1 (lr_content a) = legacy_of_h1 (lr_content b) -> lr_id a = lr_id b -> lr_org a = lr_org b ->
  ObsBy _ _ _ _ _ _ K_old (project [a]) (project [b]).
Proof.
  intros Hc Hi Ho. exists 1. split; [reflexivity|]. cbn. constructor; [|constructor].
  unfold project_one. repeat split; intros; cbn; try contradiction; congruence.
Qed.

Lemma one_not_full N (a b : h1_lreq unit) :
  ~ (lr_end a = lr_end b /\ same_meaning _ _ _ _ _ _ W_h1 N a b) ->
  ~ Full _ _ _ _ _ _ W_h1 N [a] [b].
Proof.
  intros H (k & _ & F). destruct k as [|k]; inversion F; subst. apply H. assumption.
Qed.

Theorem legacy_not_full_auth :
  ObsBy _ _ _ _ _ _ K_old (project [ex_req (1, 1) [x61] 10]) (project [ex_req (1, 1) [x62] 10]) /\
  ~ Full _ _ _ _ _ _ W_h1 (fun _ => True) [ex_req (1, 1) [x61] 10] [ex_req (1, 1) [x62] 10].
Proof.
  split; [apply one_legacy; reflexivity|].
  apply one_not_full. intros (_ & _ & Ha & _). cbn in Ha. discriminate Ha.
Qed.

Theorem legacy_not_full_end :
  ObsBy _ _ _ _ _ _ K_old (project [ex_req (1, 1) [x61] 10]) (project [ex_req (1, 1) [x61] 11]) /\
  ~ Full _ _ _ _ _ _ W_h1 (fun _ => True) [ex_req (1, 1) [x61] 10] [ex_req (1, 1) [x61] 11].
Proof.
  split; [apply one_legacy; reflexivity|].
  apply one_not_full. intros (He & _). discriminate He.
Qed.

Theorem legacy_not_full_version :
  ObsBy _ _ _ _ _ _ K_old (project [ex_req (1, 0) [x61] 10]) (project [ex_req (1, 1) [x61] 10]) /\
  ~ Full _ _ _ _ _ _ W_h1 (fun _ => True) [ex_req (1, 0) [x61] 10] [ex_req (1, 1) [x61] 10].
Proof.
  split; [apply one_legacy; reflexivity|].
  apply one_not_full. intros (_ & Hc & _). cbn in Hc. discriminate Hc.
Qed.

(** ** Every legacy shape, whatever the reader and the view

    Most request-direction pair theorems end in
    [exists k, k <= length l /\ out = map v (firstn k l)] for some list
    [out] the back end produced (through [be_stream], a tunnel reader, a
    read loop, a browser connection, ...) and some view [v] of what was
    sent.  [legacy_shape_obsby] is the bridge for all of them at once:
    the content slot carries the view, identity and origin are
    positional. *)
Section Shape.
  Variables (O V W : Type).

  Definition LegacyShape (v : W -> V) (out : list V) (l : list W) : Prop :=
    exists k, k <= length l /\ out = map v (firstn k l).

  Definition lift_v (conn : nat) (orgs : nat -> O) (l : list V) : list (lreq rid O V unit unit unit) :=
    imap 0 (fun i o => LReq (IdH1 conn i) (orgs i) 0 o tt (fun _ => [])) l.

  Theorem legacy_shape_prefix v out l : LegacyShape v out l <-> prefix_by eq out (map v l).
  Proof.
    split.
    - intros (k & Hk & E). exists k. rewrite length_map. split; [exact Hk|].
      rewrite E, <- firstn_map. apply Forall2_eq_refl.
    - intros H. exact (prefix_eq_firstn v out l H).
  Qed.

  Theorem legacy_shape_obsby v out l conn orgs :
    LegacyShape v out l <-> ObsBy _ _ _ _ _ _ K_old (lift_v conn orgs out) (lift_v conn orgs (map v l)).
  Proof.
    rewrite legacy_shape_prefix. split.
    - apply prefix_by_imap. intros i x y ->. apply obs_refl.
    - apply prefix_by_imap_inv. intros i x y (_ & _ & _ & H & _). exact (H I).
  Qed.
End Shape.

(** ** RFC back ends behind a [qw_ok] front end: the legacy theorem is
    already superseded by [Full]

    For a front-end class inside [qw_ok], [InstH1.h1_full] gives the
    full logical-request prefix against every RFC back end.  The four
    front ends whose class is proved inside [qw_ok] (nginx, HAProxy, the
    positional HAProxy writer, Pingora) therefore have their RFC pair
    theorems ([Pair.pair_ngx_rfc], [Pair.pair_hap_rfc],
    [HapFwdPos.pair_hapx_rfc], [PingoraFwd.pair_pg_rfc]) upgraded to
    [Full] with no new protocol proof. *)
Theorem rfc_pair_full (P : qwrite -> Prop) O conn (orgs : nat -> O) :
  (forall w, P w -> qw_ok w) -> forall q fuel ws, Forall P ws ->
  Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read O conn orgs q fuel ws) (h1_sent O conn orgs ws).
Proof. intros H q fuel ws Hws. apply h1_full, (Forall_impl _ H Hws). Qed.

Corollary full_of_pair_ngx_rfc O conn (orgs : nat -> O) q fuel ws : Forall Pair.ngx_front ws ->
  Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read O conn orgs q fuel ws) (h1_sent O conn orgs ws).
Proof. apply rfc_pair_full, Pair.ngx_front_ok. Qed.

Corollary full_of_pair_hap_rfc O conn (orgs : nat -> O) q fuel ws : Forall Pair.hap_front ws ->
  Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read O conn orgs q fuel ws) (h1_sent O conn orgs ws).
Proof. apply rfc_pair_full, Pair.hap_front_ok. Qed.

Corollary full_of_pair_hapx_rfc O conn (orgs : nat -> O) q fuel ws : Forall HapFwdPos.hapx_front ws ->
  Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read O conn orgs q fuel ws) (h1_sent O conn orgs ws).
Proof. apply rfc_pair_full, HapFwdPos.hapx_front_ok. Qed.

Corollary full_of_pair_pg_rfc O conn (orgs : nat -> O) q fuel ws : Forall PingoraFwd.pg_front ws ->
  Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read O conn orgs q fuel ws) (h1_sent O conn orgs ws).
Proof. apply rfc_pair_full, PingoraFwd.pg_front_ok. Qed.

(** ** Termination conventions

    The legacy reader [be_mr (be_spec q)] (through [be_stream]) turns
    [ONeedMore] and [OReject] into [None] and ignores the close flag; the
    lifecycle-preserving reader [spec_view_mr q] keeps them.  On a whole
    input the second takes a prefix of what the first takes, so every
    legacy prefix theorem carries over to it. *)
Theorem view_prefix_legacy q fuel x :
  exists k, mstream (spec_view_mr q) fuel x = firstn k (be_stream (be_spec q) fuel x).
Proof.
  revert x. induction fuel as [|f IH]; intros x; [exists 0; reflexivity|].
  cbn [mstream be_stream]. unfold spec_view_mr at 1, be_spec at 1.
  destruct (spec q x) as [r rest c| |]; [|exists 0; reflexivity|exists 0; reflexivity].
  destruct c.
  - exists 1. reflexivity.
  - destruct (IH rest) as (k & E). exists (S k). cbn. rewrite E. reflexivity.
Qed.

Lemma prefix_by_firstn_l {X Y} (R : X -> Y -> Prop) k l1 l2 :
  prefix_by R l1 l2 -> prefix_by R (firstn k l1) l2.
Proof. apply prefix_closed. Qed.

Theorem legacy_to_view q fuel ws :
  LegacyPrefix (be_spec q) fuel ws ->
  prefix_by eq (mstream (spec_view_mr q) fuel (qstream ws)) (map qw_view ws).
Proof.
  intros H. apply legacy_prefix_by in H. destruct (view_prefix_legacy q fuel (qstream ws)) as (k & ->).
  apply prefix_by_firstn_l, H.
Qed.

(** After a request with [Connection: close] the legacy reader goes on
    reading the next request; the lifecycle-preserving reader stops. *)
Module Close.
Import String.
Open Scope string_scope.
Definition bs (s : String.string) : bytes := String.list_byte_of_string s.
Definition crlf : bytes := [x0d; x0a].

Definition close_then_get : bytes :=
  List.concat [bs "GET / HTTP/1.1"; crlf; bs "Host: a"; crlf; bs "Connection: close"; crlf; crlf;
               bs "GET /b HTTP/1.1"; crlf; bs "Host: a"; crlf; crlf].

End Close.

Theorem legacy_reads_past_close :
  length (be_stream (be_spec strict) 3 Close.close_then_get) = 2 /\
  length (mstream (spec_view_mr strict) 3 Close.close_then_get) = 1.
Proof. split; vm_compute; reflexivity. Qed.
