(** * HS165-HS170 (file HSTrip): the HS target with the protocol line's own exchange as the premise

    [HSOct] borrowed the protocol line's *description* of one client write.
    This file puts the protocol line's *execution relation* in the premises:
    [HFDuplex.Trip] (one exchange: the client's octets, the server's reads
    and writes, the client's reads) and [HFServerRead.ServerSays] (what a
    server may take from a stream).  The conclusion stays HS's: no SD 1.0
    chain smuggling.

    - [TripSent], [trip_sent_octets], [octets_trip_sent] (HS165): the bytes
      a client sends in a [Trip] are exactly the octet senders of [HSOct].
      One direction is the record's own [t_sent] field; the other is
      [HFDuplex.trip_full], which builds a whole exchange around any such
      octets.  So the sender condition can be read off a formal exchange,
      and it loses nothing.
    - [server_says_allowed], [ServerBacked], [server_backed_compliant]
      (HS166): every request a formal server takes is an accept that HS's
      recipient condition allows ([HSDomain.ReaderCompliant]).  The read is
      a [lenient_req] read ([HFServerRead.server_reads]), and that profile
      is an RFC profile with no whitespace before the colon, which is what
      [Ambiguity.allowed_accept_iff] asks for.  The converse is not proved:
      [ReaderCompliant] says nothing about limits, level or the answer, so
      it admits recipients no [ServerSays] describes.
    - [one_hop], [trip_cut_exact], [trip_boundary] (HS167, HS168): on one
      exchange whose server has the whole request and takes it, the octets
      it consumed are exactly the octets the client sent
      ([HFDuplex.trip_request]), so the SD 1.0 carrier built from that
      exchange has [HopSI] and [Exclusive], hence no chain smuggling.
      [trip_no_read] is the other case: a server that has only part of the
      message takes no request, so the carrier has no recipient message at
      all.
    - [HFCompliant], [hs_hf_no] (HS169): the HS theorem whose premises name
      only protocol-line relations — each write is the client side of a
      [Trip], each recipient answer is backed by a [ServerSays] read.
    - [hs_hf_nonvacuous] (HS170): a two-message witness of that domain.

    What is still HS's own, and must not be read as the protocol line's:
    the *composition*.  [Trip] governs one exchange; the list of writes, the
    recipient as a function of the stream, and the observation [gobs] are
    [HSMain.gexec]'s.  Several exchanges answered on one connection,
    persistent-connection lifetime, which response belongs to which request,
    Expect timing and proxies are not covered here. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response HFContext H1Ser FwdSer ReqFwd
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore HFOctets HFServerRead HFDuplex HSDomain HSMain HSSend HSSpec HSOct.
Import ListNotations.

(** ** HS165: the client side of a formal exchange *)

Definition TripSent (u : bytes) : Prop :=
  exists lim lv ro q y es xq got ws w d sn z ec xs seen left,
    Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left.

Theorem trip_sent_octets u : TripSent u -> OctetSender u.
Proof.
  intros (lim & lv & ro & q & y & es & xq & got & ws & w & d & sn & z & ec & xs & seen & left & T).
  destruct T as [(c & H) _ _ _ _ _]. exists q, c. exact H.
Qed.

Theorem octets_trip_sent u : OctetSender u -> TripSent u.
Proof.
  intros (q & c & H).
  destruct (trip_full no_limits RoleUA q u [] c EOpen EOpen H)
    as (got & ws & w & sn & left & T & _).
  exists no_limits, Should, RoleUA, q, [], EOpen, (u ++ []), got, ws, w, false, sn, [], EOpen, w,
         (map (pair 0) ws), left. exact T.
Qed.

Corollary trip_sent_iff u : TripSent u <-> OctetSender u.
Proof. split; [apply trip_sent_octets|apply octets_trip_sent]. Qed.

(** ** HS166: a formal server's reads are accepts HS allows *)

Theorem server_says_allowed lim lv e x q r c :
  ServerSays lim lv e x (SRead q r c) -> Allowed x (OAccept q r c).
Proof.
  intros H. destruct (server_reads lim lv e x q r c H) as (u & -> & _ & HR).
  apply allowed_accept_iff. exists lenient_req.
  split; [apply every_profile_rfc|split; [vm_compute; reflexivity|exact (HR r)]].
Qed.

Definition ServerBacked (lim : limits) (lv : level) (e : ending) (be : backend) : Prop :=
  be [] = None /\
  forall x m t b r, be x = Some (m, t, b, r) ->
    exists q c, ServerSays lim lv e x (SRead q r c) /\
                req_method q = m /\ req_target q = t /\ req_body q = b.

Theorem server_backed_compliant lim lv e be : ServerBacked lim lv e be -> ReaderCompliant be.
Proof.
  intros [H0 HS]. split; [exact H0|].
  intros x m t b r He. destruct (HS x m t b r He) as (q & c & HR & Hm & Ht & Hb).
  exists q, c. split; [exact (server_says_allowed lim lv e x q r c HR)|auto].
Qed.

(** ** HS167, HS168: the boundary of one exchange *)

Definition one_hop (n m : nat) : hop nat := Hop [WM 0 0 (iv 0 n)] [RM 0 (iv 0 m)].

Lemma one_hop_si n m : m <= n -> HopSI (one_hop n m).
Proof.
  intros L a Hin. cbn in Hin. destruct Hin as [<-|[]].
  exists (WM 0 0 (iv 0 n)). split; [left; reflexivity|].
  split; [reflexivity|]. cbn. unfold iv. intros x [H1 H2]. split; [exact H1|lia].
Qed.

Lemma one_hop_excl n m : Exclusive (hr (one_hop n m)).
Proof.
  intros j k a b Ha Hb _. cbn in Ha, Hb.
  destruct j as [|j]; destruct k as [|k]; cbn in Ha, Hb; try reflexivity;
    try (destruct j; discriminate); try (destruct k; discriminate).
Qed.

Theorem trip_cut_exact lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' r c :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> xq = u ++ b ->
  ServerSays lim lv es xq (SRead q' r c) ->
  length xq - length r = length u /\ req_sim q q'.
Proof.
  intros T E H. destruct (trip_request lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' r c T E H) as [-> X].
  split; [|exact X]. rewrite E, length_app. lia.
Qed.

Theorem trip_boundary lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' r c :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> xq = u ++ b ->
  ServerSays lim lv es xq (SRead q' r c) ->
  HopSI (one_hop (length u) (length xq - length r)) /\
  Exclusive (hr (one_hop (length u) (length xq - length r))) /\
  ~ ChainSmuggling (fun _ => one_hop (length u) (length xq - length r)) 0.
Proof.
  intros T E H. destruct (trip_cut_exact lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' r c T E H) as [Ec _].
  rewrite Ec. split; [apply one_hop_si; lia|]. split; [apply one_hop_excl|].
  apply boundary_no_smuggling. intros k Lk. split; [apply one_hop_si; lia|apply one_hop_excl].
Qed.

Theorem trip_no_read lim lv ro q u y es xq got ws w d sn z ec xs seen left b :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> u = xq ++ b -> b <> [] ->
  got = None /\ forall q' r c, ~ ServerSays lim lv es xq (SRead q' r c).
Proof. intros T E N. exact (trip_cut_request lim lv ro q u y es xq got ws w d sn z ec xs seen left b T E N). Qed.

(** ** HS169: the HS theorem with protocol-line premises *)

Definition HFCompliant (t : gexec bytes) : Prop :=
  forall k, k <= gx_n t -> Forall TripSent (gx_ws t k) /\
            exists lim lv e, ServerBacked lim lv e (gx_be t k).

Lemma hf_compliant_gcompliant t : HFCompliant t -> GCompliant OctetSender t.
Proof.
  intros C k Lk. destruct (C k Lk) as [Hw (lim & lv & e & Hb)]. split.
  - apply (Forall_impl _ trip_sent_octets Hw).
  - exact (server_backed_compliant lim lv e _ Hb).
Qed.

Theorem hs_hf_no : HSNo HFCompliant gx_n (gobs (fun x : bytes => x)).
Proof. intros t C. exact (hs_octet_no t (hf_compliant_gcompliant t C)). Qed.

Corollary hs_hf_not_yes : ~ HSYes HFCompliant gx_n (gobs (fun x : bytes => x)).
Proof. apply hs_no_iff. exact hs_hf_no. Qed.

(** ** HS170: the domain is not empty

    The recipient is the strict-grammar-free RFC reader [be_spec lenient_req],
    which is what [ServerSays]' read case is written with: an accept of that
    back end is a [lenient_req] read ([Main.spec_accept]), so it is backed by
    a [ServerSays] read at any limits, level and ending. *)

Theorem spec_server_backed lim lv e : ServerBacked lim lv e (be_spec lenient_req).
Proof.
  split; [vm_compute; reflexivity|].
  intros x m t b r He. unfold be_spec in He.
  destruct (spec lenient_req x) as [q rest c| |] eqn:Es; [|discriminate He|discriminate He].
  injection He as <- <- <- <-. exists q, c.
  split; [apply SS_read; exact (spec_accept lenient_req x q rest c Es)|auto].
Qed.

Definition t_hf : gexec bytes := GX 1 (fun _ => [msg_get; msg_get]) (fun _ => be_spec lenient_req) (fun _ => 3).

Theorem hs_hf_nonvacuous :
  HFCompliant t_hf /\
  (forall k, k <= 1 -> length (hr (gobs (fun x : bytes => x) t_hf k)) = 2) /\
  ~ ChainSmuggling (gobs (fun x : bytes => x) t_hf) 1.
Proof.
  assert (C : HFCompliant t_hf).
  { intros k _. split.
    - assert (S1 : TripSent msg_get) by (apply octets_trip_sent; exact octet_sender_get).
      constructor; [exact S1|constructor; [exact S1|constructor]].
    - exists no_limits, Should, EOpen. apply spec_server_backed. }
  split; [exact C|]. split; [intros k _; vm_compute; reflexivity|exact (hs_hf_no _ C)].
Qed.

(** ** HS171 (HS-F79): the recipient conditions are the same condition

    The report guessed that [ReaderCompliant] was probably strictly wider
    than [ServerBacked].  That guess was wrong, and is withdrawn: an accept
    [ReaderCompliant] allows is a [Req p] for some profile with no
    whitespace before the colon ([Ambiguity.allowed_accept_iff]), and
    [Mono.profile_le_lenient_req] with [Mono.Req_mono] lifts it to
    [lenient_req], which is exactly what [HFServerRead]'s read case asks
    for.  [ServerSays]' read case puts no condition on the limits, the
    level or the ending, so the two are equivalent at every [lim], [lv],
    [e]. *)

Theorem reader_compliant_server_backed lim lv e be :
  ReaderCompliant be -> ServerBacked lim lv e be.
Proof.
  intros [H0 HA]. split; [exact H0|].
  intros x m t b r He. destruct (HA x m t b r He) as (q & c & HAl & Hm & Ht & Hb).
  apply allowed_accept_iff in HAl as (p & _ & Hws & HR).
  exists q, c. split; [|auto].
  apply SS_read. exact (Req_mono p lenient_req (profile_le_lenient_req p Hws) x q r c HR).
Qed.

Corollary reader_compliant_iff lim lv e be : ReaderCompliant be <-> ServerBacked lim lv e be.
Proof.
  split; [apply reader_compliant_server_backed|apply server_backed_compliant].
Qed.

(** So the two domains are the same domain: what HS-IV-E added is the
    correspondence between two formal definitions, not a wider safety
    result. *)
Theorem hf_compliant_iff t : HFCompliant t <-> GCompliant OctetSender t.
Proof.
  split; [apply hf_compliant_gcompliant|].
  intros C k Lk. destruct (C k Lk) as [Hw Hr]. split.
  - apply (Forall_impl _ octets_trip_sent Hw).
  - exists no_limits, Should, EOpen. exact (reader_compliant_server_backed _ _ _ _ Hr).
Qed.

(** ** HS171 (HS-F80): the read the exchange actually made

    [trip_boundary] assumed a read the input permits.  These take the read
    out of the exchange's own record ([t_acts]) instead. *)

Theorem trip_took lim lv ro q u y es xq got ws w d sn z ec xs seen left q' :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> got = Some q' ->
  exists r c, ServerSays lim lv es xq (SRead q' r c).
Proof.
  intros T E. destruct T as [_ _ A _ _ _]. rewrite E in A.
  inversion A as [q0 r c ws0 w0 d0 k n H W Hn To Eq| | |]; subst. exists r, c. exact H.
Qed.

Definition exch_obs (n : nat) (m : option nat) : hop nat :=
  Hop [WM 0 0 (iv 0 n)] (match m with Some j => [RM 0 (iv 0 j)] | None => [] end).

Lemma exch_obs_none_si n : HopSI (exch_obs n None) /\ Exclusive (hr (exch_obs n None)).
Proof.
  split; [intros a []|]. intros j k a b Ha. cbn in Ha. destruct j; discriminate Ha.
Qed.

Theorem trip_got_boundary lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> xq = u ++ b -> got = Some q' ->
  exists r c, ServerSays lim lv es xq (SRead q' r c) /\ length xq - length r = length u /\
    HopSI (exch_obs (length u) (Some (length xq - length r))) /\
    Exclusive (hr (exch_obs (length u) (Some (length xq - length r)))).
Proof.
  intros T E G. destruct (trip_took lim lv ro q u y es xq got ws w d sn z ec xs seen left q' T G) as (r & c & H).
  exists r, c. split; [exact H|].
  destruct (trip_cut_exact lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' r c T E H) as [Ec _].
  split; [exact Ec|]. rewrite Ec. split.
  - intros a Hin. cbn in Hin. destruct Hin as [<-|[]].
    exists (WM 0 0 (iv 0 (length u))). split; [left; reflexivity|].
    split; [reflexivity|]. cbn. unfold iv. intros x [H1 H2]. split; [exact H1|lia].
  - intros j k a b0 Ha Hb _. cbn in Ha, Hb.
    destruct j as [|j]; destruct k as [|k]; cbn in Ha, Hb; try reflexivity;
      try (destruct j; discriminate); try (destruct k; discriminate).
Qed.

Theorem trip_none_no_read lim lv ro q u y es xq ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq None ws w d sn z ec xs seen left ->
  hr (exch_obs (length u) None) = [] /\ ~ ChainSmuggling (fun _ => exch_obs (length u) None) 0.
Proof.
  intros _. split; [reflexivity|]. apply boundary_no_smuggling. intros k Lk.
  exact (exch_obs_none_si (length u)).
Qed.

(** The two branches as one statement: whatever the exchange did with its
    input, the observation built from its own record has no chain
    smuggling.  [TripObs] is that observation; [trip_obs_exists] says the
    exchange always has one. *)

Definition TripObs (lim : limits) (lv : level) (es : ending) (xq : bytes)
    (got : option request) (u : bytes) (h : hop nat) : Prop :=
  (got = None /\ h = exch_obs (length u) None) \/
  (exists q' r c, got = Some q' /\ ServerSays lim lv es xq (SRead q' r c) /\
                  h = exch_obs (length u) (Some (length xq - length r))).

Theorem trip_obs_exists lim lv ro q u y es xq got ws w d sn z ec xs seen left :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left ->
  exists h, TripObs lim lv es xq got u h.
Proof.
  intros T. destruct got as [q'|].
  - destruct (trip_took lim lv ro q u y es xq (Some q') ws w d sn z ec xs seen left q' T eq_refl)
      as (r & c & H).
    exists (exch_obs (length u) (Some (length xq - length r))). right. exists q', r, c. auto.
  - exists (exch_obs (length u) None). left. auto.
Qed.

Theorem hs_trip_exchange_no lim lv ro q u y es xq got ws w d sn z ec xs seen left b h :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> xq = u ++ b ->
  TripObs lim lv es xq got u h -> ~ ChainSmuggling (fun _ => h) 0.
Proof.
  intros T E [[-> ->]|(q' & r & c & G & H & ->)].
  - exact (proj2 (trip_none_no_read lim lv ro q u y es xq ws w d sn z ec xs seen left T)).
  - destruct (trip_got_boundary lim lv ro q u y es xq got ws w d sn z ec xs seen left b q' T E G)
      as (r0 & c0 & H0 & Ec & Hsi & Hex).
    assert (Er : r0 = r).
    { destruct (server_agree lim lv lv es es xq q' q' r0 r c0 c H0 H) as [Er _]. exact Er. }
    subst r0. apply boundary_no_smuggling. intros k Lk.
    rewrite Ec in Hsi, Hex. rewrite Ec. split; [exact Hsi|exact Hex].
Qed.

(** ** HS-F84: the exchange theorem without assuming the server has it all

    [Trip]'s [t_up] says only that what the server holds is a beginning of
    what the client wrote.  Either it reaches past the request, and the
    boundary theorem applies, or it stops inside it, and then
    [HFDuplex.trip_cut_request] says the server took no request at all, so
    the carrier has no recipient message.  Neither case is assumed. *)
Theorem hs_trip_no lim lv ro q u y es xq got ws w d sn z ec xs seen left h :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left ->
  TripObs lim lv es xq got u h -> ~ ChainSmuggling (fun _ => h) 0.
Proof.
  intros T O. destruct (t_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (b0 & Up).
  destruct (app_eq_app _ _ _ _ Up) as (l & [[Eu _]|[Ex _]]).
  - destruct l as [|b1 l].
    + rewrite app_nil_r in Eu.
      exact (hs_trip_exchange_no lim lv ro q u y es xq got ws w d sn z ec xs seen left [] h
               T ltac:(rewrite app_nil_r; symmetry; exact Eu) O).
    + destruct (trip_cut_request lim lv ro q u y es xq got ws w d sn z ec xs seen left (b1 :: l)
                 T Eu ltac:(discriminate)) as [Gn Nr].
      destruct O as [[_ ->]|(q' & r & c & G & H & _)].
      * apply boundary_no_smuggling. intros k Lk. exact (exch_obs_none_si (length u)).
      * rewrite Gn in G. discriminate G.
  - exact (hs_trip_exchange_no lim lv ro q u y es xq got ws w d sn z ec xs seen left l h T Ex O).
Qed.
