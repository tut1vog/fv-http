(** * The response direction of a pair: no response desynchronisation

    [ReqFwd] and [Pair] prove the request half of "no smuggling through a
    pair": the requests a back end takes from a connection are, position
    by position, the requests the front end forwarded.  This file proves
    the response half.  The back end answers on the same connection; the
    front end reads the answers with its own response parser, matching
    them to its outstanding requests in order (RFC 9112 §9.2).  Response
    queue poisoning is a failure of this half: the front end ends a
    response at a different byte than the back end, so from then on the
    i-th answer it reads is not the answer to the i-th request.

    - [rwrite] is one response as a back end writes it: the general
      writer [FwdSer.oser] (bodiless, Content-Length, chunked or close),
      with the method of the request it answers.  [rw_ok] says the framing
      fields agree with the framing ([ofr_ok]), the elements are in the
      strict grammar, the status is final (200–999; interim responses are
      treated in [RPairImpl]), the request was not CONNECT (tunnels are in
      [Tunnel.v]), and Transfer-Encoding, if present, is exactly one
      "chunked" (on a bodiless response it describes what a GET would
      have carried, RFC 9110 §9.3.2, §15.4.5; HAProxy writes it there).
    - [rreader] is a front end's response parser on one response:
      status, content, the rest of the input, and whether it reuses the
      connection.  [rfaithful rd]: on the bytes of one [rw_ok] response
      followed by anything, [rd] either refuses or reads exactly that
      status and content and stops at its end.
    - [rd_stream] reads a whole connection: one response per outstanding
      request, in order, until the reader refuses or stops reusing the
      connection.  It never reads more responses than there are requests.
    - [rd_stream_prefix]: for a faithful reader, whatever the back end
      writes in answer to a prefix of the outstanding requests, the
      responses the front end takes are, position by position, the ones
      written, a prefix of them and nothing else.
    - [exchange_pair]: composed with [ReqFwd.be_stream_prefix], for a
      faithful back end, a faithful front-end reader, and any back-end
      application [serve] (which may close the connection after a
      close-delimited answer), the i-th response the front end reads is
      the back end's answer to the i-th request the front end forwarded.

    [rd_spec] and [rfaithful_spec]: every RFC response profile is a
    faithful reader.  The implementations are in [RPairImpl]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main
  Response H1Ser RSer FwdSer ReqFwd.
From FvHttp Require CompSpec CompStream CompSched.
Import ListNotations.

(** ** One written response *)

Record rwrite := mkRw {
  rw_hx : nat -> bytes;      (** chunk-size writer *)
  rw_m : bytes;              (** method of the request it answers *)
  rw_v : bytes;              (** "HTTP/1.1" or "HTTP/1.0" *)
  rw_minor : nat;
  rw_code : nat;
  rw_rs : bytes;             (** reason phrase *)
  rw_fs : list field;
  rw_fr : ofr;
  rw_body : bytes;
}.

Definition rw_bytes (w : rwrite) : bytes :=
  oser (rw_hx w) (rw_v w) (rw_code w) (rw_rs w) (rw_fs w) (rw_fr w) (rw_body w).

(** What a reader should take from it: the status and the content. *)
Definition rw_view (w : rwrite) : nat * bytes := (rw_code w, obody (rw_fr w) (rw_body w)).

Definition rw_ok (w : rwrite) : Prop :=
  hx_ok (rw_hx w) /\ ver_ok (rw_v w) (rw_minor w) /\ 200 <= rw_code w < 1000 /\
  bytes_eqb (rw_m w) s_CONNECT = false /\
  matchb reason_phrase (rw_rs w) = true /\ bytes_eqb (trim_lws (SP :: rw_rs w)) (rw_rs w) = true /\
  forallb field_ok (rw_fs w) = true /\
  (field_values s_transfer_encoding (rw_fs w) = [] \/ field_values s_transfer_encoding (rw_fs w) = [s_chunked]) /\
  ofr_ok (rw_m w) (rw_code w) (rw_minor w) (rw_fs w) (rw_fr w) (rw_body w) true [].

Definition is_oclose (fr : ofr) : bool := match fr with OClose => true | _ => false end.

(** Only the close-delimited case of [ofr_ok] looks at what follows. *)
Lemma ofr_ok_move m code minor fs fr body eof y eof' y' :
  ofr_ok m code minor fs fr body eof y -> (fr = OClose -> eof' = true /\ y' = []) ->
  ofr_ok m code minor fs fr body eof' y'.
Proof.
  intros [Ht H] Hc. split; [exact Ht|].
  destruct fr; try exact H.
  destruct H as (H1 & H2 & H3 & _ & _). destruct (Hc eq_refl) as [-> ->]. auto.
Qed.

Lemma rw_frame w eof y : rw_ok w -> (rw_fr w = OClose -> eof = true /\ y = []) ->
  ofr_ok (rw_m w) (rw_code w) (rw_minor w) (rw_fs w) (rw_fr w) (rw_body w) eof y.
Proof. intros (_ & _ & _ & _ & _ & _ & _ & _ & H) Hc. exact (ofr_ok_move _ _ _ _ _ _ _ _ _ _ H Hc). Qed.

(** A strict client reads the written response back exactly. *)
Lemma rw_strict w eof y : rw_ok w -> (rw_fr w = OClose -> eof = true /\ y = []) ->
  exists c, Resp rstrict eof (rw_m w) (rw_bytes w ++ y)
    (mkResponse (1, rw_minor w) (rw_code w) (rw_rs w) (rw_fs w) (obody (rw_fr w) (rw_body w)) (otr (rw_fr w))) y c.
Proof.
  intros Hw Hc. pose proof (rw_frame w eof y Hw Hc) as Hf.
  destruct Hw as (Hx & Hv & [_ Hhi] & _ & Hr & Htr & Hfs & _).
  exact (oser_roundtrip _ _ _ _ _ _ _ _ _ _ _ Hx Hv Hhi Hr Htr Hfs Hf).
Qed.

(** ** Readers *)

Definition rreader := bool -> bytes -> bytes -> option (nat * bytes * bytes * bool).

Definition rfaithful (rd : rreader) : Prop :=
  (forall eof m, rd eof m [] = None) /\
  forall w eof y, rw_ok w -> (rw_fr w = OClose -> eof = true /\ y = []) ->
    match rd eof (rw_m w) (rw_bytes w ++ y) with
    | Some (c, b, r, _) => (c, b) = rw_view w /\ r = y
    | None => True
    end.

(** [ms]: the methods of the outstanding requests, oldest first.  The
    reader stops at the first refusal, and after a response that ends the
    connection. *)
Fixpoint rd_stream (rd : rreader) (eof : bool) (ms : list bytes) (x : bytes) : list (nat * bytes) :=
  match ms with
  | [] => []
  | m :: ms' =>
      match rd eof m x with
      | Some (c, b, r, k) => (c, b) :: (if k then rd_stream rd eof ms' r else [])
      | None => []
      end
  end.

Theorem rd_stream_bounded rd eof ms x : length (rd_stream rd eof ms x) <= length ms.
Proof.
  revert x. induction ms as [|m ms IH]; intros x; cbn [rd_stream]; [cbn; lia|].
  destruct (rd eof m x) as [[[[c b] r] k]|]; cbn [length]; [|lia].
  destruct k; [specialize (IH r); lia|cbn; lia].
Qed.

(** The responses a back end writes on one connection: each [rw_ok], and
    a close-delimited one only last, on a closed connection. *)
Fixpoint rs_ok (eof : bool) (ws : list rwrite) : Prop :=
  match ws with
  | [] => True
  | w :: ws' => rw_ok w /\ (rw_fr w = OClose -> ws' = [] /\ eof = true) /\ rs_ok eof ws'
  end.

(** The reader as a scheduled message reader of [CompSched]: the state is
    the list of outstanding methods. *)
Definition rd_smr (rd : rreader) (eof : bool) (ms : list bytes) : CompStream.mreader (nat * bytes) byte :=
  fun x => match ms with
           | [] => CompStream.MRej
           | m :: _ => match rd eof m x with
                       | Some (c, b, r, k) => CompStream.MAcc (c, b) r (negb k)
                       | None => CompStream.MRej
                       end
           end.

Lemma rd_stream_sched rd eof ms x :
  rd_stream rd eof ms x =
  fst (CompSched.sstream (rd_smr rd eof) (fun ms _ => tl ms) (fun _ => false) (length ms) ms x).
Proof.
  revert x. induction ms as [|m ms IH]; intros x; [reflexivity|].
  cbn [rd_stream length CompSched.sstream]. unfold rd_smr at 1.
  destruct (rd eof m x) as [[[[c b] r] k]|]; [|reflexivity].
  destruct k; cbn [negb]; [|reflexivity]. cbn [tl]. rewrite IH.
  destruct (CompSched.sstream _ _ _ (length ms) ms r). reflexivity.
Qed.

(** An instance of [CompSched.sched_safe]. *)
Theorem rd_stream_prefix rd eof : forall ws extra,
  rfaithful rd -> rs_ok eof ws ->
  exists k, k <= length ws /\
    rd_stream rd eof (map rw_m ws ++ extra) (flat_map rw_bytes ws) = map rw_view (firstn k ws).
Proof.
  intros ws extra [Hn Hf] Hok. rewrite rd_stream_sched.
  set (P := fun (ms : list bytes) w => (exists ms', ms = rw_m w :: ms') /\ rw_ok w).
  set (Yok := fun w (y : bytes) => rw_fr w = OClose -> eof = true /\ y = []).
  assert (F : CompSched.sfaithful rw_bytes rw_view eq (rd_smr rd eof) (fun _ => false) (fun _ => false)
                eq P Yok).
  { split.
    - intros [|m ms] q r c E; unfold rd_smr in E; [discriminate E|]. rewrite Hn in E. discriminate E.
    - intros ms w y q r c [[ms' ->] Hw] Hy E. unfold rd_smr in E. specialize (Hf w eof y Hw Hy).
      destruct (rd eof (rw_m w) (rw_bytes w ++ y)) as [[[[c0 b] r0] k]|]; [|discriminate E].
      injection E as <- <- <-. destruct Hf as [Hv ->]. auto. }
  assert (C : forall ws, rs_ok eof ws ->
            CompSched.chain rw_bytes rw_view eq (fun ms _ => tl ms) (fun _ => false) P Yok
              (map rw_m ws ++ extra) ws []).
  { induction ws0 as [|w ws0 IH]; intros H; [exact I|]. destruct H as (Hw & Hc & Hws).
    cbn. split; [split; [eexists; reflexivity|exact Hw]|]. split.
    - intros E. destruct (Hc E) as [-> ->]. auto.
    - intros _ q _. apply IH, Hws. }
  assert (Ec : CompSched.tcarrier rw_bytes (fun _ => false) ws [] = flat_map rw_bytes ws)
    by (clear; induction ws as [|w ws IH]; [reflexivity|]; cbn; rewrite IH; reflexivity).
  assert (Er : CompSched.treqs (fun _ : rwrite => false) ws = ws)
    by (clear; induction ws as [|w ws IH]; [reflexivity|]; cbn; rewrite IH; reflexivity).
  destruct (CompSched.sched_safe _ _ _ _ rw_bytes rw_view eq (rd_smr rd eof) (fun ms _ => tl ms)
              (fun _ => false) (fun _ => false) eq (fun r y H => or_introl H) P Yok F
              (length (map rw_m ws ++ extra)) (map rw_m ws ++ extra) ws [] (C ws Hok)) as [H1 _].
  rewrite Ec, Er in H1.
  apply CompSpec.prefix_by_k in H1 as H2. pose proof (CompSpec.prefix_by_length _ _ _ H1) as L.
  rewrite length_map in L. exists (length (fst (CompSched.sstream (rd_smr rd eof) (fun ms _ => tl ms)
     (fun _ => false) (length (map rw_m ws ++ extra)) (map rw_m ws ++ extra) (flat_map rw_bytes ws)))).
  split; [exact L|]. rewrite <- firstn_map. clear -H2. induction H2; subst; f_equal; auto.
Qed.

(** ** Every RFC response profile is a faithful reader *)

Definition rd_spec (rp : RProfile) : rreader := fun eof m x =>
  match spec_resp rp eof m x with
  | RAccept r rest CKeep => Some (rsp_status r, rsp_body r, rest, true)
  | RAccept r rest CClose => Some (rsp_status r, rsp_body r, rest, false)
  | _ => None
  end.

Lemma rfaithful_spec rp : rfaithful (rd_spec rp).
Proof.
  split.
  - intros eof m. unfold rd_spec.
    destruct (spec_resp rp eof m []) as [r rest c| |] eqn:E; [|reflexivity|reflexivity].
    exfalso. unfold spec_resp, resp_exec, rhead_exec, pline, line in E.
    destruct (bare_lf (rp_base rp) PStart); destruct eof; cbn in E; discriminate.
  - intros w eof y Hw Hc. unfold rd_spec.
    destruct (rw_strict w eof y Hw Hc) as [c0 Hr].
    destruct (spec_resp_complete rp _ _ _ _ _ _ (Resp_mono rstrict rp (rprofile_le_strict rp) _ _ _ _ _ _ Hr))
      as (r' & c' & E & (_ & Hs & _ & _ & Hb & _)).
    rewrite E. cbn [rsp_status rsp_body] in Hs, Hb.
    destruct c'; try exact I; unfold rw_view; rewrite Hs, Hb; auto.
Qed.

(** ** Both directions together *)

(** A back end stops writing after a close-delimited answer: it closes
    the connection. *)
Fixpoint upto_close (ws : list rwrite) : list rwrite :=
  match ws with
  | [] => []
  | w :: ws' => if is_oclose (rw_fr w) then [w] else w :: upto_close ws'
  end.

Lemma upto_close_firstn ws : exists n, upto_close ws = firstn n ws.
Proof.
  induction ws as [|w ws [n IH]]; [exists 0; reflexivity|]. cbn [upto_close].
  destruct (is_oclose (rw_fr w)); [exists 1; reflexivity|]. exists (S n). rewrite IH. reflexivity.
Qed.

Lemma upto_close_ok eof ws :
  Forall (fun w => rw_ok w /\ (rw_fr w = OClose -> eof = true)) ws -> rs_ok eof (upto_close ws).
Proof.
  induction 1 as [|w ws [Hw Hc] _ IH]; [exact I|]. cbn [upto_close].
  destruct (rw_fr w) eqn:E; cbn [is_oclose rs_ok];
    try (split; [exact Hw|split; [intros E'; rewrite E in E'; discriminate|exact IH]]).
  split; [exact Hw|split; [intros _; auto|exact I]].
Qed.

Lemma map_firstn_skipn {A B} (f : A -> B) n l : map f l = map f (firstn n l) ++ map f (skipn n l).
Proof. rewrite <- map_app, firstn_skipn. reflexivity. Qed.

(** [serve] is the back-end application: from the method, target and
    content of a request it read, the response it writes.  Whatever it
    is, as long as each answer is [rw_ok] and answers the method it was
    given, the i-th response the front end reads is the answer to the i-th
    request the front end forwarded.  A close-delimited answer needs the
    connection to be closed after it, which the back end does.

    [vs] is what the back end read: any request-direction pair theorem
    ([ReqFwd.be_stream_prefix], [Pair.pair_*], [PingoraFwd.pair_*],
    [NgxNode.pair_node_ngx], [NgxTomcat.pair_ngx_tomcat]) says it is a
    prefix of the forwarded requests. *)
Theorem exchange_pair_of rd eof ws vs (serve : bytes * bytes * bytes -> rwrite) :
  rfaithful rd -> (exists j, vs = map qw_view (firstn j ws)) ->
  (forall v, rw_ok (serve v) /\ rw_m (serve v) = fst (fst v) /\ (rw_fr (serve v) = OClose -> eof = true)) ->
  exists k, k <= length ws /\
    rd_stream rd eof (map qw_m ws) (flat_map rw_bytes (upto_close (map serve vs))) =
    map (fun w => rw_view (serve (qw_view w))) (firstn k ws).
Proof.
  intros Hrd [j ->] Hs.
  rewrite map_map.
  set (f := fun w => serve (qw_view w)).
  destruct (upto_close_firstn (map f (firstn j ws))) as [n En].
  assert (Hok : rs_ok eof (upto_close (map f (firstn j ws)))).
  { apply upto_close_ok. apply Forall_map. apply Forall_forall. intros w _. unfold f.
    destruct (Hs (qw_view w)) as (H1 & _ & H3). auto. }
  rewrite En in Hok |- *.
  rewrite firstn_map, firstn_firstn in Hok |- *.
  set (a := Nat.min n j) in *.
  assert (Hm : map rw_m (map f (firstn a ws)) = map qw_m (firstn a ws)).
  { rewrite map_map. apply map_ext. intros w. unfold f. destruct (Hs (qw_view w)) as (_ & H2 & _). exact H2. }
  rewrite (map_firstn_skipn qw_m a ws), <- Hm.
  destruct (rd_stream_prefix rd eof (map f (firstn a ws)) (map qw_m (skipn a ws)) Hrd Hok) as (k & Hk & E).
  rewrite E. rewrite length_map in Hk.
  exists (Nat.min k a). split; [rewrite length_firstn in Hk; lia|].
  rewrite firstn_map, map_map, firstn_firstn. reflexivity.
Qed.

(** With a back end that is [faithful] in the sense of [ReqFwd]. *)
Theorem exchange_pair be rd fuel eof ws (serve : bytes * bytes * bytes -> rwrite) :
  faithful be -> rfaithful rd -> Forall qw_ok ws ->
  (forall v, rw_ok (serve v) /\ rw_m (serve v) = fst (fst v) /\ (rw_fr (serve v) = OClose -> eof = true)) ->
  exists k, k <= length ws /\
    rd_stream rd eof (map qw_m ws)
      (flat_map rw_bytes (upto_close (map serve (be_stream be fuel (qstream ws))))) =
    map (fun w => rw_view (serve (qw_view w))) (firstn k ws).
Proof.
  intros Hbe Hrd Hws Hs. apply exchange_pair_of; [exact Hrd| |exact Hs].
  destruct (be_stream_prefix be fuel ws Hbe Hws) as (j & _ & E). exists j. exact E.
Qed.
