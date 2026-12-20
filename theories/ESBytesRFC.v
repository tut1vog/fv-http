(** * ES155, ES160 (file ESBytesRFC): the RFC response semantics as an instance of [ESBytes]

    The writer is [RSer.rser] (status line, field lines, content framed
    by Content-Length, or none where RFC 9112 §6.3 says there is none:
    HEAD, 1xx, 204, 304).  The reader is the RFC reference reader
    [Response.spec_resp] with the strict response profile; it keeps
    reading the connection only after a [CKeep] response.  The context of
    a response is the request method.

    ES151 (audit, in [docs/execution-semantics-v16.md]): [Response] has one
    response ([Resp]) and an exchange ([Exchange]: interim responses then
    a final one); [RSer] writes one response and reads it back
    ([rser_roundtrip]) whatever follows; [RPair] reads a stream of final
    responses ([rd_stream_prefix]) but only whole writes; [ImplRR] reads
    whole exchanges.  None of them reads a prefix of a write: here
    [resp_app] (a parse of a prefix, on a connection that is still open,
    stays a parse when more bytes come) gives the online contract.
    ES154 [rfc_online]: [ESBytes.RdOnline] for this writer and reader;
    [rfc_fin], [rfc_ne]: the other premises of [ESBytes].
    [rfc_read_written]: on a complete write, the reader does return the
    response (the contract alone only says what it returns if it does).
    ES155 [written_exchange], [written_spec_exchange]: interim responses
    then a final one, written one after the other, are exactly an RFC
    [Exchange], read by [spec_exchange] with every profile; [rfc_fin]
    and [interim] give [ESGen]'s interim/final split.  Scope: the writer
    contract [rwok] excludes 101 and 2xx to CONNECT (protocol switch and
    tunnel), Transfer-Encoding and close-delimited content (so [cls] is
    always false here); HEAD, 1xx, 204 and 304 are in scope.
    [rfc_tunnel_stops], [rfc_close_stops]: a 101 or a response with
    "Connection: close" makes the reader stop, and [ESBytes.stop_no_read]
    then forbids reading the slot again.  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Response RSer Ambiguity.
From FvHttp Require ESBytes.
Import ListNotations.

(** ** Appending after a parse on an open connection *)
Lemma pline_app' p pos x y c x1 : pline p pos x = LOk c x1 -> pline p pos (x ++ y) = LOk c (x1 ++ y).
Proof. unfold pline. apply line_app_ok. Qed.

Lemma fields_app' p pos cur first x fs x' y :
  Fields p pos cur first x fs x' -> Fields p pos cur first (x ++ y) fs (x' ++ y).
Proof.
  induction 1.
  - eapply F_end; [apply pline_app'|]; eassumption.
  - eapply F_field; [apply pline_app'; eassumption|eassumption|eassumption|exact IHFields].
  - eapply F_field_ws; [eassumption|apply pline_app'; eassumption|eassumption|eassumption|eassumption|eassumption|exact IHFields].
  - eapply F_ws_line; [eassumption|apply pline_app'; eassumption|eassumption|exact IHFields].
  - eapply F_obs_fold; [eassumption|apply pline_app'; eassumption|eassumption|exact IHFields].
Qed.

Lemma chunked_app p x d tr x' y : Chunked p x d tr x' -> Chunked p (x ++ y) d tr (x' ++ y).
Proof.
  induction 1 as [x x1 zs ext tr x' E Z X F|x x1 hs ext d x2 data tr x' E Hs Hx Hp Hl Ex _ IH].
  - eapply C_last; [apply line_app_ok; exact E|exact Z|exact X|exact (fields_app' _ _ _ _ _ _ _ y F)].
  - eapply C_chunk; [apply line_app_ok; exact E|exact Hs|exact Hx|exact Hp|exact Hl| |exact IH]. rewrite Ex. cbn. rewrite <- app_assoc. reflexivity.
Qed.

Lemma body_app p minor fs x b tr x' f y : Body p minor fs x b tr x' f -> Body p minor fs (x ++ y) b tr (x' ++ y) f.
Proof.
  destruct 1 as [x body tr0 x0 H1 H2 H3 H4 H5 H6 H7 H8 H9 HC|x n body x0 H1 H2 H3 H4 H5 Ex Hn|x H1 H2].
  - eapply B_chunked; eauto. exact (chunked_app _ _ _ _ _ y HC).
  - eapply B_length; eauto. rewrite Ex, <- app_assoc. reflexivity.
  - apply B_none; assumption.
Qed.

Lemma rhead_app rp x ver st rs fs x' y : RHead rp x ver st rs fs x' -> RHead rp (x ++ y) ver st rs fs (x' ++ y).
Proof. destruct 1 as [x c x1 ver st rs fs x' E Hs F]. eapply RH_intro; [apply pline_app'; exact E|exact Hs|exact (fields_app' _ _ _ _ _ _ _ y F)]. Qed.

Theorem resp_app rp m x r x' c y : Resp rp false m x r x' c -> Resp rp false m (x ++ y) r (x' ++ y) c.
Proof.
  destruct 1 as [x maj minor st rs fs x1 body tr x0 c0 c Hh Hm Hb Hc].
  eapply Rs_intro; [exact (rhead_app _ _ _ _ _ _ _ y Hh)|exact Hm| |exact Hc].
  destruct Hb as [x2 T|x2 T Nb|x2 T Nb Tc E|x2 T Nb Te Cl E|x2 body0 tr0 x3 forced T Nb F B]; try discriminate.
  - apply RB_tunnel; exact T.
  - apply RB_nobody; assumption.
  - eapply RB_framed; eauto. exact (body_app _ _ _ _ _ _ _ _ y B).
Qed.

(** ** The instance *)
Definition is_keep (c : conn) : bool := match c with CKeep => true | _ => false end.
Definition rd_rfc (m : bytes) (eof : bool) (x : bytes) : option (response * bytes * bool) :=
  match spec_resp rstrict eof m x with RAccept r rest c => Some (r, rest, is_keep c) | _ => None end.
Definition ser_rfc (m : bytes) (r : response) : bytes := rser r.
Definition rwok (m : bytes) (r : response) : Prop := rser_ok m r = true /\ tunnel m (rsp_status r) = false.
Definition rcls (m : bytes) (r : response) : bool := false.
Definition rfin (r : response) : bool := negb (interim (rsp_status r)).

Lemma rd_rfc_some m eof x r rest kp : rd_rfc m eof x = Some (r, rest, kp) -> exists c, Resp rstrict eof m x r rest c /\ kp = is_keep c.
Proof.
  unfold rd_rfc, spec_resp. destruct (resp_exec rstrict eof (S (length x)) m x) as [[r0 c0] rest0| | |] eqn:E; try discriminate; [|destruct eof; discriminate..].
  intros H. injection H as <- <- <-. exists c0. split; [exact (resp_exec_sound _ _ _ _ _ _ _ _ E)|reflexivity].
Qed.

Lemma rd_rfc_nil m eof : rd_rfc m eof [] = None.
Proof.
  unfold rd_rfc. destruct (spec_resp rstrict eof m []) as [r rest c| |] eqn:E; [|reflexivity|reflexivity].
  exfalso. unfold spec_resp, resp_exec, rhead_exec, pline, line in E. destruct eof; cbn in E; discriminate.
Qed.

(** ES154: the online framing contract. *)
Theorem rfc_online : ESBytes.RdOnline response byte bytes ser_rfc rwok rcls rd_rfc rsp_sim.
Proof.
  split; [exact rd_rfc_nil|].
  intros m x y w z eof x' rest kp (Ok & _) _ Ew Ez Er. apply rd_rfc_some in Er as (c & Hr & _). unfold ser_rfc in Ew.
  destruct eof.
  - rewrite (Ez eq_refl), app_nil_r in Ew |- *. subst w.
    destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ Hr (rser_roundtrip m x true y Ok)) as [S E]. auto.
  - apply (resp_app _ _ _ _ _ _ z) in Hr. rewrite Ew in Hr.
    exact (resp_unique _ _ _ _ _ _ _ _ _ _ _ Hr (rser_roundtrip m x false y Ok)).
Qed.

Theorem rfc_fin a b : rsp_sim a b -> rfin a = rfin b.
Proof. intros (_ & E & _). unfold rfin. rewrite E. reflexivity. Qed.

Theorem rfc_ne m r : rwok m r -> ser_rfc m r <> [].
Proof. intros _. unfold ser_rfc, rser. discriminate. Qed.

(** The reader does return a completely written response. *)
Theorem rfc_read_written m r eof y : rwok m r -> exists r' kp, rd_rfc m eof (ser_rfc m r ++ y) = Some (r', y, kp) /\ rsp_sim r r'.
Proof.
  intros (Ok & _). destruct (spec_resp_complete _ _ _ _ _ _ _ (rser_roundtrip m r eof y Ok)) as (r' & c' & E & S).
  exists r', (is_keep c'). unfold rd_rfc, ser_rfc. rewrite E. auto.
Qed.

(** ** ES155: written exchanges *)
Lemma interim_up_written up m r : rwok m r -> interim_up up (rsp_status r) = interim (rsp_status r).
Proof.
  intros (_ & T). unfold interim_up, tunnel in *. apply orb_false_iff in T as [_ T]. rewrite T. destruct up; cbn; apply orb_false_r.
Qed.

Theorem written_exchange eof up m rs0 rl y :
  Forall (fun r => rwok m r /\ interim (rsp_status r) = true) rs0 -> rwok m rl -> interim (rsp_status rl) = false ->
  exists c, Exchange rstrict eof up m (concat (map rser (rs0 ++ [rl])) ++ y) (rs0 ++ [rl]) y c.
Proof.
  intros Hs Hl Fl. induction Hs as [|r rs Hr _ IH].
  - cbn. rewrite app_nil_r. eexists. eapply X_final; [exact (rser_roundtrip m rl eof y (proj1 Hl))|]. rewrite (interim_up_written up m rl Hl). exact Fl.
  - destruct IH as (c & IH). exists c. cbn. rewrite <- app_assoc. destruct Hr as (Hw & Hi).
    eapply X_interim; [exact (rser_roundtrip m r eof _ (proj1 Hw))| |exact IH]. rewrite (interim_up_written up m r Hw). exact Hi.
Qed.

Lemma exchange_mono rp eof up m x rs x' c : Exchange rstrict eof up m x rs x' c -> Exchange rp eof up m x rs x' c.
Proof.
  induction 1 as [x r x' c H I|x r x1 c1 rs x' c H I _ IH].
  - apply X_final; [exact (Resp_mono _ _ (rprofile_le_strict rp) _ _ _ _ _ _ H)|exact I].
  - eapply X_interim; [exact (Resp_mono _ _ (rprofile_le_strict rp) _ _ _ _ _ _ H)|exact I|exact IH].
Qed.

(** Every RFC client profile's exchange reader ([ImplRR]'s reference)
    reads the written responses back, and stops where they end. *)
Theorem written_spec_exchange rp eof up m rs0 rl y :
  Forall (fun r => rwok m r /\ interim (rsp_status r) = true) rs0 -> rwok m rl -> interim (rsp_status rl) = false ->
  exists rs' c, spec_exchange rp eof up m (concat (map rser (rs0 ++ [rl])) ++ y) = Ok (rs', c) y /\ Forall2 rsp_sim (rs0 ++ [rl]) rs'.
Proof.
  intros Hs Hl Fl. destruct (written_exchange eof up m rs0 rl y Hs Hl Fl) as (c & X).
  exact (exchange_exec_complete _ _ _ _ _ _ _ _ (exchange_mono rp _ _ _ _ _ _ _ X) _ (Nat.lt_succ_diag_r _)).
Qed.

(** [ESGen]'s split: the interim responses are not final, the last is. *)
Theorem exchange_fin m rs0 rl : Forall (fun r => rwok m r /\ interim (rsp_status r) = true) rs0 -> interim (rsp_status rl) = false ->
  map rfin (rs0 ++ [rl]) = repeat false (length rs0) ++ [true].
Proof.
  intros Hs Fl. induction Hs as [|r rs (_ & Hi) _ IH]; cbn; [unfold rfin; rewrite Fl; reflexivity|]. unfold rfin at 1. rewrite Hi. cbn. f_equal. exact IH.
Qed.

(** ** Protocol switch and close *)
Definition s_GET3 : bytes := bytes_of_nats [71; 69; 84].
Definition r101 : response := mkResponse (1, 1) 101 (bytes_of_nats [83; 119; 105; 116; 99; 104]) [] [] [].
Definition r200close : response :=
  mkResponse (1, 1) 200 (bytes_of_nats [79; 75])
    [(bytes_of_nats [67;111;110;110;101;99;116;105;111;110], bytes_of_nats [99;108;111;115;101]);
     (bytes_of_nats [67;111;110;116;101;110;116;45;76;101;110;103;116;104], bytes_of_nats [48])] [] [].

(** A 101 is written, read, and the reader stops: what follows is not
    HTTP/1.1 any more. *)
Theorem rfc_tunnel_stops : rser_ok s_GET3 r101 = true /\ tunnel s_GET3 (rsp_status r101) = true /\
  exists r rest, rd_rfc s_GET3 false (rser r101 ++ bytes_of_nats [1; 2; 3]) = Some (r, rest, false).
Proof. split; [vm_compute; reflexivity|split; [reflexivity|]]. eexists _, _. vm_compute. reflexivity. Qed.

(** "Connection: close": the response is in scope, and the reader stops. *)
Theorem rfc_close_stops : rwok s_GET3 r200close /\ exists r rest, rd_rfc s_GET3 false (rser r200close) = Some (r, rest, false).
Proof. split; [split; vm_compute; reflexivity|]. eexists _, _. vm_compute. reflexivity. Qed.

(** ** ES153: why the reader needs the request's context *)
Definition rhead : response :=
  mkResponse (1, 1) 200 (bytes_of_nats [79; 75])
    [(bytes_of_nats [67;111;110;116;101;110;116;45;76;101;110;103;116;104], bytes_of_nats [53])] [] [].

(** An answer to HEAD carries "Content-Length: 5" and no content.  Read
    with the method HEAD, it ends where it was written; read as an answer
    to GET, it takes five bytes of the next response as its content. *)
Theorem head_ctx_matters : rwok s_HEAD rhead /\
  (exists r k, rd_rfc s_HEAD false (rser rhead ++ rser r200close) = Some (r, rser r200close, k)) /\
  (exists r rest k, rd_rfc s_GET3 false (rser rhead ++ rser r200close) = Some (r, rest, k) /\ rest <> rser r200close).
Proof.
  split; [split; vm_compute; reflexivity|split].
  - eexists _, _. vm_compute. reflexivity.
  - eexists _, _, _. split; [vm_compute; reflexivity|]. vm_compute. discriminate.
Qed.
