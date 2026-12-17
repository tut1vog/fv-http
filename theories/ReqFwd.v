(** * What an intermediary writes to its back end, and the pair theorem

    [H1Ser.ser] writes a request in the one canonical form a strict sender
    produces: Content-Length framing, no trailers.  A real reverse proxy
    does more: it may pass a chunked request on as chunked (nginx with
    [proxy_request_buffering off], HAProxy always), with trailers.  This
    file gives one writer for the request direction, in the shape of
    [FwdSer.oser] on the response side:

    - [qser hx m t fs fr body]: request line with HTTP/1.1, the field
      lines [fs] as given, and the content framed by [fr] (Content-Length
      or chunked, the two framings an intermediary may produce).
    - [qser_ok], [qfr_ok]: when the elements are in the strict grammar and
      the framing fields agree with [fr].
    - [qser_roundtrip]: a strict receiver reads back exactly the request
      the writer wrote and stops right after it; [qser_all_profiles]
      extends it to every profile.

    The point of the writer is the *pair* theorem.  A front end's own
    parser is modelled per implementation ([NgxReq.ngx_req],
    [HapReq.hap_req]); its agreement theorems ([NgxReq.ngx_req_agree],
    [HapReq.hap_req_agree]) are stated against an arbitrary RFC receiver.
    Instantiating them at [strict] and feeding them the output of this
    writer gives, for one forwarded request:

    - [qser_backend_ngx], [qser_backend_hap]: if the back end accepts the
      bytes the front end wrote, it reads the same method, target and
      content, and stops at the same byte.

    [qstream]/[qstream_boundaries] lift this to a whole connection: the
    sequence of requests the back end takes from the concatenation of the
    writes is, position by position, the sequence the front end forwarded,
    and the back end never runs ahead.  That is the no-smuggling statement
    for a pair, for the forwarding step this writer describes; what a given
    pair still needs is each implementation's own forwarding model showing
    that what it writes is a [qser] (see [NgxProxy.v], [HapProxy.v]).

    Scope: HTTP/1.1 on both hops, one connection, no CONNECT tunnel (a
    tunnel's bytes are not framed as requests at all). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  H1Ser FwdSer Deviation NgxChunked NgxHeaders NgxReqLine NgxReq HapReqLine HapHeaders HapChunked HapReq.
From FvHttp Require CompSpec CompStream CompRefine CompSched.
Import ListNotations.

(** ** The writer *)

(** How an intermediary frames the content it passes on: by
    Content-Length, or as chunked with chunks [cs] and trailers [tr]. *)
Inductive qfr := QLen | QChunk (cs : list bytes) (tr : list field).

Definition qpayload (hx : nat -> bytes) (fr : qfr) (body : bytes) : bytes :=
  match fr with QLen => body | QChunk cs tr => chunk_enc hx cs tr end.

Definition qtr (fr : qfr) : list field :=
  match fr with QLen => [] | QChunk _ tr => tr end.

Definition qser (hx : nat -> bytes) (m t : bytes) (fs : list field) (fr : qfr) (body : bytes) : bytes :=
  m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body.

(** The message elements, as [H1Ser.ser_ok] but without the framing part,
    which [qfr_ok] takes over.  A CONNECT request is excluded: what
    follows its header section is tunnel data, not content. *)
Definition qser_ok (m t : bytes) (fs : list field) : bool :=
  matchb method_r m && matchb request_target t && target_ok strict m t &&
  forallb field_ok fs && host_ok 1 fs && negb (bytes_eqb m s_CONNECT).

Definition qfr_ok (fs : list field) (fr : qfr) (body : bytes) : Prop :=
  match fr with
  | QLen => field_values s_transfer_encoding fs = [] /\ cl_ok fs body = true
  | QChunk cs tr =>
      field_values s_transfer_encoding fs = [s_chunked] /\
      field_values s_content_length fs = [] /\
      concat cs = body /\ forallb field_ok tr = true
  end.

(** ** Round trip *)

Lemma te_chunked_elems : list_elems [s_chunked] = [s_chunked].
Proof. vm_compute. reflexivity. Qed.

Theorem qser_roundtrip hx m t fs fr body y :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  Req strict (qser hx m t fs fr body ++ y)
      (mkRequest m t (1, 1) fs body (qtr fr)) y (negb (persistent 1 fs)).
Proof.
  intros Hx Hok Hfr. unfold qser_ok in Hok. rewrite !andb_true_iff in Hok.
  destruct Hok as [[[[[Hm Ht] Htg] Hfs] Hho] Hcn].
  apply matchb_spec in Hm, Ht.
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Hb : Body strict 1 fs (qpayload hx fr body ++ y) body (qtr fr) y false).
  { destruct fr as [|cs tr]; cbn [qpayload qtr] in *.
    - destruct Hfr as [Hte Hcl]. unfold cl_ok in Hcl.
      destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Ecl; try discriminate.
      + apply is_nil_true in Hcl. subst body. cbn [app]. apply B_none; assumption.
      + apply andb_true_iff in Hcl as [Hc Hn]. apply matchb_spec in Hc. apply Nat.eqb_eq in Hn.
        eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single v Hc), ?(cl_pieces_single v Hc).
        * discriminate.
        * constructor; [exact Hc|constructor].
        * constructor; [exact Hn|constructor].
        * simpl. lia.
    - destruct Hfr as (Hte & Hcl & Hcs & Htr). subst body.
      replace false with (negb (is_nil_list (field_values s_content_length fs)) || (1 =? 0))
        by (rewrite Hcl; reflexivity).
      apply B_chunked; rewrite ?Hte, ?te_chunked_elems.
      + discriminate.
      + discriminate.
      + constructor; [apply matchb_spec; reflexivity|constructor].
      + reflexivity.
      + intros HH; exfalso; apply HH; exact Hcl.
      + discriminate.
      + intros HH; exfalso; apply HH; reflexivity.
      + cbn. discriminate.
      + cbn. discriminate.
      + apply chunk_roundtrip; assumption. }
  assert (E : qser hx m t fs fr body ++ y =
              (m ++ SP :: t ++ SP :: s_HTTP11) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body ++ y)).
  { unfold qser. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply R_intro.
  - eapply H_start.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    + exact (RL_strict strict m t s_HTTP11 Hm Ht Hv).
    + exact (ser_fields_ok fs None [] true (qpayload hx fr body ++ y) eq_refl Hfs).
  - reflexivity.
  - exact Htg.
  - exact Hho.
  - exact (conn_noctl_fields fs Hfs).
  - unfold ReqBody. apply negb_true_iff in Hcn. rewrite Hcn. exact Hb.
  - intros Hc. split; [reflexivity|]. destruct (persistent 1 fs); [reflexivity|discriminate Hc].
Qed.

(** Every profile reads the written request back, up to SP runs in field
    values, and stops right after it. *)
Corollary qser_all_profiles q hx m t fs fr body y :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  exists r' c', spec q (qser hx m t fs fr body ++ y) = OAccept r' y c' /\
    req_method r' = m /\ req_target r' = t /\ req_body r' = body.
Proof.
  intros Hx Hok Hfr.
  destruct (spec_complete q _ _ _ _
              (Req_mono strict q (profile_le_strict q) _ _ _ _
                 (qser_roundtrip hx m t fs fr body y Hx Hok Hfr)))
    as (r' & c' & E & (Hm & Ht & _ & _ & Hbb & _)).
  exists r', c'. cbn in Hm, Ht, Hbb. auto.
Qed.

(** ** One forwarded request, read by each back end

    The back ends are the implementation models, not [spec]: the claim is
    that if the back end accepts the bytes the front end wrote, it reads
    the same request and stops at the same byte.  (If it rejects them the
    connection dies, which cannot smuggle anything.) *)

Lemma strict_ngx_agree : ngx_agree_profile strict.
Proof. repeat split. Qed.

Theorem qser_backend_ngx lim hx m t fs fr body y m' t' v' fs' b' r' c' :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  ngx_req lim (qser hx m t fs fr body ++ y) = NAccept m' t' v' fs' b' r' c' ->
  m' = m /\ t' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hn.
  destruct (ngx_req_agree lim strict _ _ _ _ _ _ _ _ _ _ _ strict_ngx_agree Hn
              (qser_roundtrip hx m t fs fr body y Hx Hok Hfr)) as (Hm & Ht & Hb & Hr).
  cbn in Hm, Ht, Hb. auto.
Qed.

Theorem qser_backend_hap hx m t fs fr body y m' u' v' fs' b' tr' r' c' :
  hx_ok hx -> qser_ok m t fs = true -> qfr_ok fs fr body ->
  hap_req (qser hx m t fs fr body ++ y) = RAccept m' u' v' fs' b' tr' r' c' ->
  m' = m /\ u' = t /\ b' = body /\ r' = y.
Proof.
  intros Hx Hok Hfr Hh.
  destruct (hap_req_agree strict _ _ _ _ _ _ _ _ _ _ _ _ Hh
              (qser_roundtrip hx m t fs fr body y Hx Hok Hfr)) as (Hm & Ht & Hb & Hr).
  cbn in Hm, Ht, Hb. auto.
Qed.

(** ** A whole connection

    [qwrite] is one forwarded request: what the front end wrote, together
    with the method, target and content it read.  [qstream] is the stream
    of bytes the front end puts on the back-end connection. *)
Record qwrite := mkQw {
  qw_hx : nat -> bytes;
  qw_m : bytes;
  qw_t : bytes;
  qw_fs : list field;
  qw_fr : qfr;
  qw_body : bytes;
}.

Definition qw_bytes (w : qwrite) : bytes :=
  qser (qw_hx w) (qw_m w) (qw_t w) (qw_fs w) (qw_fr w) (qw_body w).

Definition qw_ok (w : qwrite) : Prop :=
  hx_ok (qw_hx w) /\ qser_ok (qw_m w) (qw_t w) (qw_fs w) = true /\
  qfr_ok (qw_fs w) (qw_fr w) (qw_body w).

Definition qstream (ws : list qwrite) : bytes := flat_map qw_bytes ws.

(** The back end, as a function from the bytes left on its connection to
    what it takes: the method, the target, the content and the remainder.
    Both implementation models and [spec] fit. *)
Definition backend := bytes -> option (bytes * bytes * bytes * bytes).

Definition be_ngx (lim : nat) : backend := fun x =>
  match ngx_req lim x with
  | NAccept m t _ _ b r _ => Some (m, t, b, r)
  | _ => None
  end.

Definition be_hap : backend := fun x =>
  match hap_req x with
  | RAccept m u _ _ b _ r _ => Some (m, u, b, r)
  | _ => None
  end.

Definition be_spec (q : Profile) : backend := fun x =>
  match spec q x with
  | OAccept r rest _ => Some (req_method r, req_target r, req_body r, rest)
  | _ => None
  end.

(** A back end is *faithful* when, on the bytes of one forwarded request
    followed by anything, it either refuses or reads exactly that request
    and stops at the boundary. *)
Definition faithful (be : backend) : Prop :=
  be [] = None /\
  forall w y, qw_ok w ->
    match be (qw_bytes w ++ y) with
    | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ r = y
    | None => True
    end.

Lemma faithful_ngx lim : faithful (be_ngx lim).
Proof.
  split; [reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_ngx, qw_bytes. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (ngx_req lim (qser hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (qser_backend_ngx lim hx m t fs fr body y _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

Lemma faithful_hap : faithful be_hap.
Proof.
  split; [reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_hap, qw_bytes. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (hap_req (qser hx m t fs fr body ++ y)) eqn:E; [|exact I|exact I].
  destruct (qser_backend_hap hx m t fs fr body y _ _ _ _ _ _ _ _ Hx Hok Hfr E)
    as (-> & -> & -> & ->). auto.
Qed.

(** No profile reads a request from no input. *)
Lemma spec_nil q : spec q [] = ONeedMore.
Proof. reflexivity. Qed.

Lemma faithful_spec q : faithful (be_spec q).
Proof.
  split; [unfold be_spec; rewrite spec_nil; reflexivity|].
  intros [hx m t fs fr body] y (Hx & Hok & Hfr). unfold be_spec, qw_bytes. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (qser_all_profiles q hx m t fs fr body y Hx Hok Hfr) as (r' & c' & E & Hm & Ht & Hb).
  rewrite E. auto.
Qed.

(** What the back end takes from a connection: one request at a time,
    stopping as soon as it refuses (a closed connection, or waiting for
    more input).  [fuel] bounds the number of requests. *)
Fixpoint be_stream (be : backend) (fuel : nat) (x : bytes) : list (bytes * bytes * bytes) :=
  match fuel with
  | 0 => []
  | S fuel' =>
      match be x with
      | Some (m, t, b, r) => (m, t, b) :: be_stream be fuel' r
      | None => []
      end
  end.

Definition qw_view (w : qwrite) : bytes * bytes * bytes := (qw_m w, qw_t w, qw_body w).

(** **** The pair theorem as an instance of the composition theory

    A back end is a message reader ([CompStream.mreader]); the one-hop
    pair theorem is [CompRefine.hop_safe].  [be_stream_prefix_gen] reads
    it in this file's vocabulary, for a back end that is faithful on a
    class [P] of writes and may close after a request; the pair lemmas
    [be_stream_prefix] below, [ReqFwdDev.be_stream_prefix_on] and
    [Expect.be_stream_prefix_close] are its instances. *)
Definition be_mr (be : backend) : CompStream.mreader (bytes * bytes * bytes) byte := fun x =>
  match be x with Some (m, t, b, r) => CompStream.MAcc (m, t, b) r false | None => CompStream.MRej end.

Lemma be_stream_mstream be fuel : forall x, be_stream be fuel x = CompStream.mstream (be_mr be) fuel x.
Proof.
  induction fuel as [|f IH]; intros x; [reflexivity|]. cbn [be_stream CompStream.mstream].
  unfold be_mr. destruct (be x) as [[[[m t] b] r]|]; [|reflexivity]. rewrite IH. reflexivity.
Qed.

Lemma prefix_eq_firstn {X Y} (f : Y -> X) (l : list X) (ws : list Y) :
  CompSpec.prefix_by eq l (map f ws) -> exists k, k <= length ws /\ l = map f (firstn k ws).
Proof.
  intros (k & Hk & F). rewrite length_map in Hk. exists k. split; [exact Hk|].
  rewrite <- firstn_map. induction F; subst; f_equal; auto.
Qed.

Definition faithful_cl (P : qwrite -> Prop) (be : backend) : Prop :=
  be [] = None /\
  forall w y, P w ->
    match be (qw_bytes w ++ y) with
    | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ (r = y \/ r = [])
    | None => True
    end.

Lemma faithful_cl_mr P be : faithful_cl P be -> CompRefine.faithful_mr qw_bytes qw_view eq P (be_mr be).
Proof.
  intros [Hn Hf]. split.
  - intros q r c E. unfold be_mr in E. rewrite Hn in E. discriminate E.
  - intros w y q r c Hw E. specialize (Hf w y Hw). unfold be_mr in E.
    destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r']|]; [|discriminate E].
    injection E as <- <- <-. destruct Hf as (-> & -> & -> & Hr). split; [reflexivity|exact Hr].
Qed.

Theorem be_stream_prefix_gen (P : qwrite -> Prop) be fuel ws :
  faithful_cl P be -> Forall P ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros H Hws. apply prefix_eq_firstn. rewrite be_stream_mstream.
  exact (CompRefine.hop_safe _ _ _ qw_bytes qw_view eq P (be_mr be) (faithful_cl_mr P be H) fuel ws Hws).
Qed.

(** Scheduled back ends and tunnels: [CompSched.sched_safe] in this
    file's vocabulary.  [bes s] is the back end in state [s]; [stun] is
    when it switches to a tunnel after a request, [ftun] when the front
    end does; [Rr] what it may leave of the continuation. *)
Theorem be_sched_prefix {S} (bes : S -> backend) (snext : S -> bytes * bytes * bytes -> S)
    (stun : bytes * bytes * bytes -> bool) (ftun : qwrite -> bool) (Rr : bytes -> bytes -> Prop)
    (P : qwrite -> Prop) fuel s ws z :
  (forall r y, Rr r y -> r = y \/ r = []) ->
  (forall s, bes s [] = None) ->
  (forall s w y, P w -> match bes s (qw_bytes w ++ y) with
                        | Some (m, t, b, r) => m = qw_m w /\ t = qw_t w /\ b = qw_body w /\ Rr r y
                        | None => True end) ->
  (forall w, stun (qw_view w) = ftun w) ->
  Forall P ws ->
  exists k, k <= length (CompSched.treqs ftun ws) /\
    fst (CompSched.sstream (fun s => be_mr (bes s)) snext stun fuel s (CompSched.tcarrier qw_bytes ftun ws z))
      = map qw_view (firstn k (CompSched.treqs ftun ws)) /\
    (forall tun, snd (CompSched.sstream (fun s => be_mr (bes s)) snext stun fuel s (CompSched.tcarrier qw_bytes ftun ws z))
       = Some tun -> Rr tun z).
Proof.
  intros HRr Hn Hf Ht Hws.
  assert (F : CompSched.sfaithful qw_bytes qw_view eq (fun s => be_mr (bes s)) stun ftun Rr
                (fun _ w => P w) (fun _ _ => True)).
  { split.
    - intros s0 q r c E. unfold be_mr in E. rewrite Hn in E. discriminate E.
    - intros s0 w y q r c Hw _ E. specialize (Hf s0 w y Hw). unfold be_mr in E.
      destruct (bes s0 (qw_bytes w ++ y)) as [[[[m t] b] r']|]; [|discriminate E].
      injection E as <- <- <-. destruct Hf as (-> & -> & -> & Hr).
      split; [reflexivity|]. split; [exact Hr|]. apply Ht. }
  assert (C : forall s0, CompSched.chain qw_bytes qw_view eq snext ftun (fun _ w => P w) (fun _ _ => True) s0 ws z).
  { induction Hws as [|w ws' Hw _ IH]; intros s0; [exact I|]. cbn. split; [exact Hw|]. split; [exact I|].
    intros _ q _. apply IH. }
  destruct (CompSched.sched_safe _ _ _ _ qw_bytes qw_view eq _ snext stun ftun Rr HRr _ _ F fuel s ws z (C s))
    as [H1 H2].
  destruct (prefix_eq_firstn qw_view _ _ H1) as (k & Hk & E). exists k. auto.
Qed.

(** **** The pair theorem

    For a faithful back end, whatever the front end forwards on one
    connection, the requests the back end takes are, position by
    position, the requests the front end forwarded: a prefix of them, and
    never anything else.  No input the front end accepts can make the back
    end see a request the front end did not forward. *)
Theorem be_stream_prefix be fuel : forall ws,
  faithful be -> Forall qw_ok ws ->
  exists k, k <= length ws /\ be_stream be fuel (qstream ws) = map qw_view (firstn k ws).
Proof.
  intros ws [Hn Hf] Hok. apply (be_stream_prefix_gen qw_ok); [|exact Hok].
  split; [exact Hn|]. intros w y Hw. specialize (Hf w y Hw).
  destruct (be (qw_bytes w ++ y)) as [[[[m t] b] r]|]; [|exact I]. intuition.
Qed.

(** Read off for the two implementations: nginx and HAProxy as back ends
    behind any front end whose writes this writer describes. *)
Corollary pair_ngx_backend lim fuel ws :
  Forall qw_ok ws ->
  exists k, k <= length ws /\ be_stream (be_ngx lim) fuel (qstream ws) = map qw_view (firstn k ws).
Proof. intros H. apply be_stream_prefix; [apply faithful_ngx|exact H]. Qed.

Corollary pair_hap_backend fuel ws :
  Forall qw_ok ws ->
  exists k, k <= length ws /\ be_stream be_hap fuel (qstream ws) = map qw_view (firstn k ws).
Proof. intros H. apply be_stream_prefix; [apply faithful_hap|exact H]. Qed.
