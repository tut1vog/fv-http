(** * I01: the HTTP/1.1 hop as a full logical-request instance

    Protocol instantiation, item I01.  [CompInst.h1_trace_safe] compares
    what an RFC back end commits with what the front end wrote through
    the projection [(method, target, content)] only.  This file instantiates
    the logical request [CompSpec.lreq] for an HTTP/1.1 hop on every
    dimension the composition theory has, and proves the properties of
    [CompSpec] on all of them at once.

    Observation dimensions chosen for HTTP/1.1 ([h1_lreq]):

    - [lr_id] = [IdH1 conn i]: the i-th request on connection [conn];
    - [lr_org]: the origin the front end recorded for its i-th write
      ([orgs i]); the wire carries no origin, so the receiver can only
      attribute by position, and [Identity] says that attribution is right;
    - [lr_end]: the carrier offset right after the request -- for the
      sender, the length of the first i+1 writes; for the receiver, where
      its parser stopped ([mstream_at]);
    - [lr_content] = method, target, version and content (after transfer
      decoding);
    - [lr_auth] = the Host field values;
    - [lr_fields (false, n)] = the header field values of name [n], in
      order; [lr_fields (true, n)] the trailer field values.

    The allowed rewrites [W_h1] are equality on content and SP-run
    equivalence ([SpRun.sq]) on authority and field values: a recipient
    may replace obs-fold by any number of SP (RFC 9112 §5.2), and this is
    the only freedom [Ambiguity.req_unique] leaves between RFC profiles.

    Results:

    - [h1_full]: for every RFC profile [q], reading the whole carrier,
      the back end's logical requests are a [CompSpec.Full] prefix of the
      front end's -- boundary, identity, origin, content, authority and
      every header and trailer field, for all names;
    - [h1_full_parts]: the same split into the seven properties of
      [CompSpec];
    - [h1_trace_semantic]: at every reachable state of every
      interleaving ([CompTrace]), the committed requests are a
      [CompSpec.Semantic] prefix on every dimension but the boundary,
      and while the connection is open the back end stands at the end of
      the last committed one.

    Not observed, deliberately: the close flag (closing is always
    permitted, RFC 9112 §9.6), the relative order of fields of different
    names, the case of field names (fields are looked up case-insensitively),
    and chunk extensions, which carry no semantics.  The back end here is
    [Exec.spec q] for an arbitrary profile; the implementation models
    (nginx, HAProxy) have agreement theorems for method, target and content
    only, and stay at the [(method, target, content)] projection
    ([docs/assurance-e2e.md], row E1). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Exec Prefix SpRun Main ReqFwd
  CompSpec CompStream CompRefine CompTrace.
Import ListNotations.

(** ** Readers that report where they stopped

    [mstream_at mr fuel x off]: [mstream], each request paired with the
    absolute carrier offset right after it, [off] being the offset of
    [x]. *)
Section At.
  Variables (A Q : Type).
  Variable mr : mreader Q A.

  Fixpoint mstream_at (fuel : nat) (x : list A) (off : nat) : list (Q * nat) :=
    match fuel with
    | 0 => []
    | S f =>
        match mr x with
        | MAcc q rest c =>
            let e := off + (length x - length rest) in
            (q, e) :: (if c then [] else mstream_at f rest e)
        | _ => []
        end
    end.

  Lemma mstream_at_fst fuel : forall x off, map fst (mstream_at fuel x off) = mstream mr fuel x.
  Proof.
    induction fuel as [|f IH]; intros x off; [reflexivity|]. cbn [mstream_at mstream].
    destruct (mr x) as [q rest c| |]; [|reflexivity|reflexivity].
    cbn [map fst]. destruct c; [reflexivity|]. rewrite IH. reflexivity.
  Qed.
End At.

Arguments mstream_at {A Q}.

(** The sender's ends: each write with the offset right after it. *)
Section Ends.
  Variables (A W : Type).
  Variable wbytes : W -> list A.

  Fixpoint ends (ws : list W) (off : nat) : list (W * nat) :=
    match ws with
    | [] => []
    | w :: ws' => (w, off + length (wbytes w)) :: ends ws' (off + length (wbytes w))
    end.

  Lemma ends_length ws off : length (ends ws off) = length ws.
  Proof. revert off. induction ws; intros; cbn; auto. Qed.

  Lemma ends_fst ws off : map fst (ends ws off) = ws.
  Proof. revert off. induction ws; intros; cbn; f_equal; auto. Qed.

  (** The i-th end is the length of the first i+1 writes. *)
  Lemma ends_nth ws off i w e :
    nth_error (ends ws off) i = Some (w, e) ->
    nth_error ws i = Some w /\ e = off + length (carrier wbytes (firstn (S i) ws)).
  Proof.
    revert off i. induction ws as [|w0 ws IH]; intros off i H; [destruct i; discriminate|].
    destruct i as [|i]; cbn in H.
    - injection H as <- <-. cbn. unfold carrier. cbn. rewrite app_nil_r. auto.
    - destruct (IH _ _ H) as [Hn He]. split; [exact Hn|]. rewrite He.
      cbn [firstn]. unfold carrier. cbn [flat_map]. rewrite length_app. lia.
  Qed.
End Ends.

Arguments ends {A W}.

Lemma prefix_by_cons {X Y} (R : X -> Y -> Prop) a b l1 l2 :
  R a b -> prefix_by R l1 l2 -> prefix_by R (a :: l1) (b :: l2).
Proof.
  intros Hab (k & Hk & F). exists (S k). split; [cbn; lia|]. cbn. constructor; assumption.
Qed.

(** ** The one-hop theorem with ends

    A reader that, on one write of the class followed by anything, takes
    that write's request and stops exactly at its end ([faithful_exact]:
    [faithful_tr] without the early-close slack) reads, on the whole
    carrier, a prefix of the writes with the right ends. *)
Section HopEnds.
  Variables (A W Q Q' : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.
  Variable R : Q' -> Q -> Prop.
  Variable P : W -> Prop.
  Variable mr : mreader Q' A.

  Definition faithful_exact : Prop :=
    (forall q r c, mr [] <> MAcc q r c) /\
    forall w y q r c, P w -> mr (wbytes w ++ y) = MAcc q r c -> R q (view w) /\ r = y.

  Theorem hop_safe_ends :
    faithful_exact -> forall ws, Forall P ws -> forall fuel off,
    prefix_by (fun (qe : Q' * nat) (we : W * nat) => R (fst qe) (view (fst we)) /\ snd qe = snd we)
      (mstream_at mr fuel (carrier wbytes ws) off) (ends wbytes ws off).
  Proof.
    intros [Hn Hf] ws Hws. induction Hws as [|w ws Hw Hws IH]; intros fuel off.
    - destruct fuel as [|f]; [apply prefix_by_nil|]. cbn [mstream_at]. unfold carrier. cbn [flat_map].
      destruct (mr []) as [q r c| |] eqn:E; [exfalso; exact (Hn _ _ _ eq_refl)|apply prefix_by_nil|apply prefix_by_nil].
    - destruct fuel as [|f]; [apply prefix_by_nil|]. cbn [mstream_at ends].
      replace (carrier wbytes (w :: ws)) with (wbytes w ++ carrier wbytes ws) by reflexivity.
      destruct (mr (wbytes w ++ carrier wbytes ws)) as [q r c| |] eqn:E;
        [|apply prefix_by_nil|apply prefix_by_nil].
      destruct (Hf _ _ _ _ _ Hw E) as [Hq ->].
      rewrite length_app. replace (length (wbytes w) + length (carrier wbytes ws) - length (carrier wbytes ws))
        with (length (wbytes w)) by lia.
      apply prefix_by_cons; [split; [exact Hq|reflexivity]|].
      destruct c; [apply prefix_by_nil|apply IH].
  Qed.
End HopEnds.

Lemma prefix_by_map_r {X Y Z} (R : X -> Y -> Prop) (f : Z -> Y) l1 l2 :
  prefix_by R l1 (map f l2) -> prefix_by (fun a b => R a (f b)) l1 l2.
Proof.
  intros (k & Hk & F). rewrite length_map in Hk. exists k. split; [exact Hk|].
  rewrite firstn_map in F. revert F. generalize (firstn k l2). clear.
  induction l1 as [|a l1 IH]; intros [|z l] F; cbn in F; inversion F; subst; constructor; auto.
Qed.

Lemma Forall2_nth_l {X Y} (R : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall i a, nth_error l1 i = Some a -> exists b, nth_error l2 i = Some b /\ R a b.
Proof.
  induction 1 as [|x y l1 l2 H _ IH]; intros [|i] a E; cbn in *; try discriminate.
  - injection E as <-. eauto.
  - eauto.
Qed.

Lemma nth_error_firstn_some {X} k (l : list X) i b : nth_error (firstn k l) i = Some b -> nth_error l i = Some b.
Proof. rewrite nth_error_firstn. destruct (i <? k); [auto|discriminate]. Qed.

Lemma Forall2_nth_error_local {X Y} (R : X -> Y -> Prop) l1 l2 :
  Forall2 R l1 l2 -> forall i a b, nth_error l1 i = Some a -> nth_error l2 i = Some b -> R a b.
Proof.
  induction 1 as [|x y l1 l2 H _ IH]; intros [|i] a b E1 E2; cbn in *; try discriminate.
  - congruence.
  - eauto.
Qed.

(** ** Indexing a list from [n] *)
Fixpoint imap {X Y} (n : nat) (f : nat -> X -> Y) (l : list X) : list Y :=
  match l with [] => [] | x :: l' => f n x :: imap (S n) f l' end.

Lemma imap_length {X Y} n (f : nat -> X -> Y) l : length (imap n f l) = length l.
Proof. revert n. induction l; intros; cbn; auto. Qed.

Lemma imap_firstn {X Y} k : forall n (f : nat -> X -> Y) l, firstn k (imap n f l) = imap n f (firstn k l).
Proof. induction k as [|k IH]; intros n f [|x l]; cbn; auto. f_equal. apply IH. Qed.

Lemma Forall2_imap {X1 X2 Y1 Y2} (R : X1 -> X2 -> Prop) (S : Y1 -> Y2 -> Prop) f g :
  (forall i a b, R a b -> S (f i a) (g i b)) ->
  forall l1 l2 n, Forall2 R l1 l2 -> Forall2 S (imap n f l1) (imap n g l2).
Proof. intros H l1 l2 n F. revert n. induction F; intros n; cbn; constructor; auto. Qed.

Lemma prefix_by_imap {X1 X2 Y1 Y2} (R : X1 -> X2 -> Prop) (S : Y1 -> Y2 -> Prop) f g n l1 l2 :
  (forall i a b, R a b -> S (f i a) (g i b)) ->
  prefix_by R l1 l2 -> prefix_by S (imap n f l1) (imap n g l2).
Proof.
  intros H (k & Hk & F). exists k. split; [rewrite imap_length; exact Hk|].
  rewrite imap_firstn. exact (Forall2_imap R S f g H _ _ n F).
Qed.

(** ** The HTTP/1.1 logical request *)
Section H1.
  Variable O : Type.

  Definition h1_cont := (bytes * bytes * (nat * nat) * bytes)%type.
  Definition h1_name := (bool * bytes)%type.
  Definition h1_lreq := lreq rid O h1_cont (list bytes) h1_name bytes.

  Definition h1_content (r : request) : h1_cont :=
    (req_method r, req_target r, req_version r, req_body r).

  Definition h1_auth (r : request) : list bytes := field_values Grammar.s_host (req_fields r).

  Definition h1_fields (r : request) (n : h1_name) : list bytes :=
    let '(trl, nm) := n in field_values nm (if trl then req_trailers r else req_fields r).

  (** The logical request at position [i] of connection [conn], ending at
      [e], attributed to the origin the front end recorded for position
      [i]. *)
  Definition h1_lreq_of (conn : nat) (orgs : nat -> O) (i : nat) (r : request) (e : nat) : h1_lreq :=
    LReq (IdH1 conn i) (orgs i) e (h1_content r) (h1_auth r) (h1_fields r).

  (** Allowed rewrites: none on content, SP runs on authority and values. *)
  Definition W_h1 : rewrites h1_cont (list bytes) h1_name bytes :=
    Rw _ _ _ _ eq (fun a b => map sq a = map sq b) (fun _ a b => map sq a = map sq b).

  Lemma req_sim_meaning conn orgs i r r' e e' :
    req_sim r r' ->
    same_meaning _ _ _ _ _ _ W_h1 (fun _ => True) (h1_lreq_of conn orgs i r e) (h1_lreq_of conn orgs i r' e').
  Proof.
    intros (Hm & Ht & Hv & Hf & Hb & Htr). unfold same_meaning, h1_lreq_of, h1_content, h1_auth, W_h1.
    cbn [lr_content lr_auth lr_fields lr_id lr_org rw_content rw_auth rw_field].
    split; [rewrite Hm, Ht, Hv, Hb; reflexivity|].
    split; [symmetry; apply field_values_sim; exact Hf|].
    split; [|split; reflexivity].
    intros [[|] nm] _; unfold h1_fields; symmetry; apply field_values_sim; assumption.
  Qed.
End H1.

Arguments h1_lreq_of {O}.

(** ** What the front end wrote, in full

    The request a [qwrite] puts on the wire, as [ReqFwd.qser_roundtrip]
    states it: HTTP/1.1, the field lines as given, the content, and the
    trailers of the chunked framing. *)
Definition qw_full (w : qwrite) : request :=
  mkRequest (qw_m w) (qw_t w) (1, 1) (qw_fs w) (qw_body w) (qtr (qw_fr w)).

(** An RFC back end of profile [q] that reports the whole request. *)
Definition spec_full_mr (q : Profile) : mreader request byte := fun x =>
  match spec q x with
  | OAccept r rest c => MAcc r rest c
  | OReject _ => MRej
  | ONeedMore => MMore
  end.

Lemma spec_full_exact q : faithful_exact byte qwrite request request qw_bytes qw_full req_sim qw_ok (spec_full_mr q).
Proof.
  split.
  - intros v r c E. unfold spec_full_mr in E. rewrite spec_nil in E. discriminate E.
  - intros [hx m t fs fr body] y v r c (Hx & Hok & Hfr) E. unfold spec_full_mr, qw_bytes in E.
    cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
    destruct (spec_complete q _ _ _ _
                (Mono.Req_mono strict q (Mono.profile_le_strict q) _ _ _ _
                   (qser_roundtrip hx m t fs fr body y Hx Hok Hfr))) as (r' & c' & E' & S).
    rewrite E' in E. injection E as <- <- _. split; [apply req_sim_sym; exact S|reflexivity].
Qed.

Lemma spec_full_tr q : faithful_tr qw_bytes qw_full req_sim qw_ok (spec_full_mr q).
Proof.
  destruct (spec_full_exact q) as [Hn Hf]. split; [exact Hn|].
  intros w y v r c Hw E. destruct (Hf w y v r c Hw E) as [H1 H2]. auto.
Qed.

Lemma spec_full_stable q : accept_stable (spec_full_mr q).
Proof.
  intros x z v r c E. unfold spec_full_mr in *.
  destruct (spec q x) as [rq rest c0| |] eqn:S; try discriminate E.
  rewrite (spec_prefix_accept _ _ _ _ _ _ S). injection E as <- <- <-. reflexivity.
Qed.

(** On (method, target, content) it is the reader of [CompInst]. *)
Lemma spec_full_view q fuel x :
  map (fun r => (req_method r, req_target r, req_body r)) (mstream (spec_full_mr q) fuel x) =
  map (fun r => (req_method r, req_target r, req_body r)) (fst (Stream.stream_fuel q fuel x)).
Proof.
  rewrite Stream.stream_fuel_mstream. reflexivity.
Qed.

(** ** The hop, on every dimension *)
Section Hop.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  (** The front end's logical requests on the hop. *)
  Definition h1_sent (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i we => h1_lreq_of conn orgs i (qw_full (fst we)) (snd we)) (ends qw_bytes ws 0).

  (** The back end's: what [spec q] takes off the whole carrier, with
      where it stopped. *)
  Definition h1_read (q : Profile) (fuel : nat) (ws : list qwrite) : list (h1_lreq O) :=
    imap 0 (fun i re => h1_lreq_of conn orgs i (fst re) (snd re)) (mstream_at (spec_full_mr q) fuel (qstream ws) 0).

  Theorem h1_full q fuel ws :
    Forall qw_ok ws -> Full _ _ _ _ _ _ (W_h1) (fun _ => True) (h1_read q fuel ws) (h1_sent ws).
  Proof.
    intros Hws. unfold Full, h1_read, h1_sent.
    pose proof (hop_safe_ends _ _ _ _ qw_bytes qw_full req_sim qw_ok _ (spec_full_exact q) ws Hws fuel 0) as H.
    refine (prefix_by_imap _ _ _ _ 0 _ _ _ H).
    intros i [r e] [w e'] [Hs He]. cbn in Hs, He |- *. split; [exact He|].
    apply req_sim_meaning. exact Hs.
  Qed.

  (** The seven properties of [CompSpec], one by one. *)
  Corollary h1_full_parts q fuel ws :
    Forall qw_ok ws ->
    let r := h1_read q fuel ws in let s := h1_sent ws in
    Boundary _ _ _ _ _ _ r s /\ Content _ _ _ _ _ _ W_h1 r s /\ Authority _ _ _ _ _ _ W_h1 r s /\
    Field _ _ _ _ _ _ W_h1 (fun _ => True) r s /\ Identity _ _ _ _ _ _ r s /\
    Order _ _ _ _ _ _ r s /\ Cardinality _ _ _ _ _ _ r s.
  Proof.
    intros Hws r s. pose proof (h1_full q fuel ws Hws) as F.
    apply full_iff in F as [B S]. apply semantic_iff in S as (C & A & Fd & I).
    repeat split; try assumption.
    - exact (identity_order _ _ _ _ _ _ _ _ I).
    - exact (boundary_cardinality _ _ _ _ _ _ _ _ B).
  Qed.

  (** The i-th request the back end took ends where the first i+1
      writes end. *)
  Corollary h1_read_end q fuel ws i a :
    Forall qw_ok ws -> nth_error (h1_read q fuel ws) i = Some a ->
    lr_end a = length (qstream (firstn (S i) ws)).
  Proof.
    intros Hws Ha. pose proof (h1_full q fuel ws Hws) as F. apply full_iff in F as [B _].
    destruct B as (k & _ & B).
    destruct (Forall2_nth_l _ _ _ B i a Ha) as (b & Eb & Hab). rewrite Hab.
    apply nth_error_firstn_some in Eb.
    unfold h1_sent in Eb. clear -Eb.
    assert (G : forall l n k b, nth_error (imap n (fun i we => h1_lreq_of conn orgs i (qw_full (fst we)) (snd we)) l) k = Some b ->
                 exists we, nth_error l k = Some we /\ b = h1_lreq_of conn orgs (n + k) (qw_full (fst we)) (snd we)).
    { induction l as [|x l IH]; intros n k b' E; [destruct k; discriminate|].
      destruct k; cbn in E.
      - injection E as <-. exists x. rewrite Nat.add_0_r. auto.
      - destruct (IH _ _ _ E) as (we & H1 & H2). exists we. split; [exact H1|]. rewrite H2. f_equal. lia. }
    destruct (G _ _ _ _ Eb) as ([w e] & Hn & ->). cbn.
    destruct (ends_nth _ _ qw_bytes ws 0 i w e Hn) as [_ ->]. reflexivity.
  Qed.
End Hop.

(** ** Where the origin comes from (round 8, P02)

    In [h1_full] both sides read the origin from the same table [orgs]:
    the equality of origins there is a fact about position, not about two
    records agreeing.  Here the two records are independent: the front
    end attributes its i-th write to [orgsF i], the back end attributes
    the i-th request it parsed to [orgsB i] (from its own source: a
    connection table, a PROXY header, a client certificate).  HTTP/1.1
    carries no origin and does not reorder, so the receiver's position
    map is the identity, [mu i = i]; the general form
    [Origin_B(i) = Origin_F(mu i)] is the identity map of [CompIdent]
    for multiplexed hops.

    - [h1_full_indep]: if the two records agree on every position the
      back end parsed, [Full] holds with independent records;
    - [h1_identity_origin]: conversely, [Identity] (hence [Full]) with
      independent records forces that agreement: preserving origin is a
      property of the two records, which the wire does not supply;
    - [h1_origin_mismatch]: two records that disagree break [Identity]
      on a live run. *)
Lemma nth_error_imap {X Y} (f : nat -> X -> Y) : forall l n k,
  nth_error (imap n f l) k = option_map (f (n + k)) (nth_error l k).
Proof.
  induction l as [|x l IH]; intros n [|k]; cbn; auto.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. f_equal. f_equal. lia.
Qed.

Lemma imap_ext_lt {X Y} (f g : nat -> X -> Y) : forall l n,
  (forall i x, n <= i < n + length l -> f i x = g i x) -> imap n f l = imap n g l.
Proof.
  induction l as [|x l IH]; intros n H; cbn; [reflexivity|].
  rewrite (H n x) by (cbn; lia). f_equal. apply IH. intros i y Hi. apply H. cbn. lia.
Qed.

Section Origin.
  Variable O : Type.
  Variables (conn : nat) (orgsF orgsB : nat -> O).

  Theorem h1_full_indep q fuel ws :
    Forall qw_ok ws ->
    (forall i, i < length (h1_read O conn orgsB q fuel ws) -> orgsB i = orgsF i) ->
    Full _ _ _ _ _ _ W_h1 (fun _ => True) (h1_read O conn orgsB q fuel ws) (h1_sent O conn orgsF ws).
  Proof.
    intros Hws Ag.
    replace (h1_read O conn orgsB q fuel ws) with (h1_read O conn orgsF q fuel ws); [exact (h1_full O conn orgsF q fuel ws Hws)|].
    unfold h1_read in *. rewrite imap_length in Ag. apply imap_ext_lt.
    intros i [r e] Hi. unfold h1_lreq_of. rewrite Ag by lia. reflexivity.
  Qed.

  Theorem h1_identity_origin q fuel ws :
    Identity _ _ _ _ _ _ (h1_read O conn orgsB q fuel ws) (h1_sent O conn orgsF ws) ->
    forall i, i < length (h1_read O conn orgsB q fuel ws) -> orgsB i = orgsF i.
  Proof.
    intros (k & _ & F) i Hi.
    destruct (nth_error (h1_read O conn orgsB q fuel ws) i) as [a|] eqn:Ea;
      [|apply nth_error_None in Ea; lia].
    destruct (Forall2_nth_l _ _ _ F i a Ea) as (b & Eb & _ & Ho).
    apply nth_error_firstn_some in Eb.
    unfold h1_read, h1_sent in *. rewrite nth_error_imap in Ea. rewrite nth_error_imap in Eb.
    destruct (nth_error (mstream_at _ _ _ _) i); [|discriminate]. destruct (nth_error (ends _ _ _) i); [|discriminate].
    cbn in Ea, Eb. injection Ea as <-. injection Eb as <-. exact Ho.
  Qed.
End Origin.

(** ** Every moment of every interleaving

    The trace system of [CompTrace] with the full reader: what the back
    end has committed is, at every reachable state, a [Semantic] prefix
    of what the front end has committed, on every dimension but the
    boundary; and while the connection is open the back end stands at
    the end of its last committed request. *)
Section Trace.
  Variable O : Type.
  Variables (conn : nat) (orgs : nat -> O).

  Definition h1_got (s : st byte qwrite request) : list (h1_lreq O) :=
    imap 0 (fun i r => h1_lreq_of conn orgs i r 0) (s_got _ _ _ s).

  Definition h1_fwd (s : st byte qwrite request) : list (h1_lreq O) :=
    imap 0 (fun i w => h1_lreq_of conn orgs i (qw_full w) 0) (s_fwd _ _ _ s).

  Theorem h1_trace_semantic q s :
    Reach byte qwrite request qw_bytes qw_ok (spec_full_mr q) s ->
    Semantic _ _ _ _ _ _ W_h1 (fun _ => True) (h1_got s) (h1_fwd s) /\
    (s_bclosed _ _ _ s = false ->
     s_pos _ _ _ s = length (carrier qw_bytes (firstn (length (s_got _ _ _ s)) (s_fwd _ _ _ s)))).
  Proof.
    intros H. split.
    - pose proof (trace_prefix _ _ _ _ _ _ _ _ _ (spec_full_tr q) (spec_full_stable q) s H) as P.
      apply prefix_by_map_r in P. unfold h1_got, h1_fwd.
      refine (prefix_by_imap _ _ _ _ 0 _ _ _ P).
      intros i r w Hs. apply req_sim_meaning. exact Hs.
    - exact (trace_boundary _ _ _ _ _ _ _ _ _ (spec_full_tr q) (spec_full_stable q) s H).
  Qed.
End Trace.

(** ** The premise is satisfiable and the conclusion is not the empty prefix

    HAProxy's two forwarded requests of [NonVacuous] (GET and a POST with
    content "ab", each with [Host: a]): the premise of [h1_full] holds,
    and the strict back end takes both, with their Host values, method,
    target, content and boundaries -- the whole list, not a prefix. *)
From FvHttp Require Pair NonVacuous.

Theorem h1_full_live :
  Forall qw_ok NonVacuous.hap_ws /\
  length (h1_read unit 0 (fun _ => tt) strict 3 NonVacuous.hap_ws) = 2 /\
  map lr_auth (h1_read unit 0 (fun _ => tt) strict 3 NonVacuous.hap_ws) = [[[x61]]; [[x61]]] /\
  map lr_end (h1_read unit 0 (fun _ => tt) strict 3 NonVacuous.hap_ws)
    = map lr_end (h1_sent unit 0 (fun _ => tt) NonVacuous.hap_ws).
Proof.
  split; [exact (Forall_impl _ Pair.hap_front_ok NonVacuous.hap_front_w0)|].
  split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
Qed.

(** Two independent origin records that disagree on the first request
    break [Identity] on the live run: the agreement is not free. *)
Theorem h1_origin_mismatch :
  ~ Identity _ _ _ _ _ _ (h1_read bool 0 (fun i => Nat.eqb i 0) strict 3 NonVacuous.hap_ws)
                         (h1_sent bool 0 (fun _ => false) NonVacuous.hap_ws).
Proof.
  intros I. pose proof (h1_identity_origin bool 0 (fun _ => false) (fun i => Nat.eqb i 0) strict 3 NonVacuous.hap_ws I 0) as H.
  assert (L : 0 < length (h1_read bool 0 (fun i => Nat.eqb i 0) strict 3 NonVacuous.hap_ws)).
  { unfold h1_read. rewrite imap_length. pose proof (proj1 (proj2 h1_full_live)) as E.
    unfold h1_read in E. rewrite imap_length in E. rewrite E. lia. }
  specialize (H L). change (true = false) in H. discriminate H.
Qed.
