(** * ES163, ES164, ES169 (file ESTermRFC): termination in the RFC instance, and the full HTTP instance

    ES163 [online_not_eof]: the online contract [ESBytes.RdOnline] does
    not give the EOF contract [ESTerm.RdEof] (a reader that accepts a
    close-delimited response before the close meets the first and not the
    second).  For the RFC reader the EOF contract is a theorem:
    [rcd] is RFC 9112 §6.3 item 7 (no Transfer-Encoding, no
    Content-Length, a status and method that carry content, not a tunnel:
    the content ends with the connection); [rfc_cd_eof]: such a response
    is accepted only with EOF, takes every byte left, and stops the
    connection; [rfc_eof]: [RdEof] for [cls := rcd]; [rfc_online_cd]:
    [RdOnline] still holds with this [cls]; [rfc_cd_waits]: on an open
    connection the reader waits on a close-delimited response, and
    returns it on the same bytes once closed.  The writer contract
    [ESBytesRFC.rwok] still excludes such responses (the back end of the
    model never writes one); the reader side is now proved.
    ES164 [rfc_conn_class], [rfc_stop_scope]: the reader's stop is its
    connection result: [CKeep] continues; [Response.CTunnel] is exactly a 101
    (protocol switch) or a 2xx to CONNECT (tunnel); [Response.CClose] is a close
    ("Connection: close", HTTP/1.0 without keep-alive, close-delimited
    content); [rfc_connect_stops]: a 2xx to CONNECT stops the reader.
    ES169 [hcx_of_ieq]: [ESBytes]'s context premise [Hcx] from Intent
    Preservation: if the reader's relation between the back end's
    commit and the forwarded request is an intent equivalence
    ([IPIntent.IEq]) under the observer of the request context
    ([IPIntent.obs_ker]), the contexts agree.  The IP branch states no
    HTTP request-context theorem; this is the bridge it is to provide.
    The full HTTP instance ([ht_*]): requests are [ReqFwd.qwrite]s written
    by the RFC serialiser and read by the RFC parser
    ([CompInst.spec_view_mr], [CompInst.spec_view_faithful]), responses
    are [ESBytesRFC]'s, the context is the method; [ht_hcx] (directly)
    and [ht_hcx_ip] (through [hcx_of_ieq]) discharge [Hcx];
    [ht_done_e2e]: [ESLife.done_e2e] for HTTP with every premise
    discharged.  Model only: the instance runs no real software. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Prefix Response RSer Ambiguity
  ReqFwd CompSpec CompStream CompTrace CompInst IPIntent.
From FvHttp Require ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife INVOblig.
Import ListNotations.

(** ** ES163 *)
Definition toy_rd (cx : unit) (eof : bool) (w : list nat) : option (nat * list nat * bool) :=
  match w with x :: r => Some (x, r, true) | [] => None end.

Theorem online_not_eof :
  ESBytes.RdOnline nat nat unit (fun _ x => [x]) (fun _ _ => True) (fun _ _ => true) toy_rd eq /\
  ~ ESTerm.RdEof nat nat unit (fun _ _ => true) toy_rd.
Proof.
  split.
  - split; [intros cx eof; reflexivity|]. intros cx x y w z eof x' rest kp _ Cy Ew _ Er. rewrite (Cy eq_refl) in Ew |- *.
    destruct w as [|a w]; [discriminate Er|]. cbn in Er. injection Er as -> -> _. cbn in Ew. injection Ew as -> Ew.
    destruct rest; [|discriminate Ew]. destruct z; [|discriminate Ew]. auto.
  - intros H. assert (E : false = true) by exact (H tt false [0] 0 [] true eq_refl eq_refl). discriminate E.
Qed.

Definition nilb {T} (l : list T) : bool := match l with [] => true | _ => false end.

(** RFC 9112 §6.3 item 7: content delimited by the close. *)
Definition rcd (m : bytes) (r : response) : bool :=
  negb (tunnel m (rsp_status r)) && negb (no_body m (rsp_status r)) &&
  nilb (field_values s_transfer_encoding (rsp_fields r)) && nilb (field_values s_content_length (rsp_fields r)).

Lemma resp_cd rp eof m x r x' c : Resp rp eof m x r x' c -> rcd m r = true -> eof = true /\ x' = [] /\ c = Response.CClose.
Proof.
  destruct 1 as [x maj minor st rs fs x1 body tr x0 c0 c Hh Hm Hb Hc]. unfold rcd. cbn [rsp_status rsp_fields].
  intros H. apply andb_true_iff in H as [H Cl]. apply andb_true_iff in H as [H Te]. apply andb_true_iff in H as [Tn Nb].
  apply negb_true_iff in Tn, Nb.
  destruct Hb as [x2 T|x2 T Nb'|x2 T Nb' Tc E|x2 T Nb' Te' Cl' E|x2 body0 tr0 x3 forced T Nb' F B].
  - rewrite T in Tn. discriminate Tn.
  - rewrite Nb' in Nb. discriminate Nb.
  - exfalso. destruct Tc as (Ne & _). destruct (field_values s_transfer_encoding fs); [exact (Ne eq_refl)|discriminate Te].
  - split; [exact E|split; [reflexivity|exact Hc]].
  - exfalso. destruct (field_values s_transfer_encoding fs), (field_values s_content_length fs); try discriminate Te; try discriminate Cl.
    destruct F as [F|F]; exact (F eq_refl).
Qed.

Theorem rfc_cd_eof m eof x r rest kp : ESBytesRFC.rd_rfc m eof x = Some (r, rest, kp) -> rcd m r = true ->
  eof = true /\ rest = [] /\ kp = false.
Proof.
  intros Er Cd. destruct (ESBytesRFC.rd_rfc_some _ _ _ _ _ _ Er) as (c & Hr & ->).
  destruct (resp_cd _ _ _ _ _ _ _ Hr Cd) as (-> & -> & ->). auto.
Qed.

Theorem rfc_eof : ESTerm.RdEof response byte bytes rcd ESBytesRFC.rd_rfc.
Proof. intros m eof w x rest kp Er Cd. exact (proj1 (rfc_cd_eof m eof w x rest kp Er Cd)). Qed.

Theorem rfc_online_cd : ESBytes.RdOnline response byte bytes ESBytesRFC.ser_rfc ESBytesRFC.rwok rcd ESBytesRFC.rd_rfc rsp_sim.
Proof.
  split; [exact ESBytesRFC.rd_rfc_nil|].
  intros m x y w z eof x' rest kp Ok _ Ew Ez Er. exact (proj2 ESBytesRFC.rfc_online m x y w z eof x' rest kp Ok (fun D => match D with eq_refl => I end) Ew Ez Er).
Qed.

Definition s_GET : bytes := bytes_of_nats [71; 69; 84].
Definition r200eof : response := mkResponse (1, 1) 200 (bytes_of_nats [79; 75]) [] (bytes_of_nats [97; 98; 99]) [].

(** A close-delimited response: the reader waits while the connection is
    open, and returns it, with all the bytes, once it is closed. *)
Theorem rfc_cd_waits : rcd s_GET r200eof = true /\
  ESBytesRFC.rd_rfc s_GET false (rser r200eof) = None /\
  exists r, ESBytesRFC.rd_rfc s_GET true (rser r200eof) = Some (r, [], false) /\ rsp_body r = bytes_of_nats [97; 98; 99].
Proof. split; [reflexivity|split; [vm_compute; reflexivity|]]. eexists. split; [vm_compute; reflexivity|reflexivity]. Qed.

(** ** ES164: the reader's stop, for HTTP *)
Theorem rfc_conn_class rp eof m x r x' c : Resp rp eof m x r x' c -> (c = Response.CTunnel <-> tunnel m (rsp_status r) = true).
Proof.
  destruct 1 as [x maj minor st rs fs x1 body tr x0 c0 c Hh Hm Hb Hc]. cbn [rsp_status].
  destruct Hb as [x2 T|x2 T Nb|x2 T Nb Tc E|x2 T Nb Te Cl E|x2 body0 tr0 x3 forced T Nb F B]; cbn in Hc.
  - subst c. split; [intros _; exact T|reflexivity].
  - rewrite T. split; [intros ->; destruct Hc as [D|(D & _)]; discriminate D|discriminate].
  - rewrite T. subst c. split; discriminate.
  - rewrite T. subst c. split; discriminate.
  - rewrite T. split; [|discriminate]. intros ->. destruct forced; cbn in Hc; [discriminate Hc|destruct Hc as [D|(D & _)]; discriminate D].
Qed.

Theorem rfc_stop_scope m eof x r rest kp : ESBytesRFC.rd_rfc m eof x = Some (r, rest, kp) ->
  exists c, Resp rstrict eof m x r rest c /\ kp = ESBytesRFC.is_keep c /\
    (kp = false <-> c = Response.CClose \/ c = Response.CTunnel) /\
    (c = Response.CTunnel <-> rsp_status r = 101 \/ (bytes_eqb m s_CONNECT = true /\ 200 <= rsp_status r < 300)).
Proof.
  intros Er. destruct (ESBytesRFC.rd_rfc_some _ _ _ _ _ _ Er) as (c & Hr & ->). exists c.
  split; [exact Hr|split; [reflexivity|split]].
  - destruct c; cbn; split; intros H; try discriminate H; auto; destruct H as [H|H]; discriminate H.
  - rewrite (rfc_conn_class _ _ _ _ _ _ _ Hr). unfold tunnel. rewrite orb_true_iff, !andb_true_iff, Nat.leb_le, Nat.ltb_lt, Nat.eqb_eq.
    tauto.
Qed.

(** Over an exchange, the connection result is the final response's. *)
Theorem exchange_conn_class rp eof up m x rs x' c : Exchange rp eof up m x rs x' c ->
  exists rs0 rl, rs = rs0 ++ [rl] /\ (c = Response.CTunnel <-> tunnel m (rsp_status rl) = true).
Proof.
  induction 1 as [x r x' c H I|x r x1 c1 rs x' c H I _ IH].
  - exists [], r. split; [reflexivity|exact (rfc_conn_class _ _ _ _ _ _ _ H)].
  - destruct IH as (rs0 & rl & -> & E). exists (r :: rs0), rl. split; [reflexivity|exact E].
Qed.

Definition r200c : response := mkResponse (1, 1) 200 (bytes_of_nats [79; 75]) [] [] [].

Theorem rfc_connect_stops : rser_ok s_CONNECT r200c = true /\
  exists r rest, ESBytesRFC.rd_rfc s_CONNECT false (rser r200c ++ bytes_of_nats [1; 2; 3]) = Some (r, rest, false).
Proof. split; [vm_compute; reflexivity|]. eexists _, _. vm_compute. reflexivity. Qed.

(** ** ES169: the context premise from Intent Preservation *)
Section HcxIP.
  Variables (Q' L I Ctx : Type) (S1 : Sem L I) (S2 : Sem Q' I) (ictx : I -> Ctx) (qctx : Q' -> Ctx) (lctx : L -> Ctx).
  Variable Rel : Q' -> L -> Prop.
  Hypotheses (Hl : forall l i, S1 l i -> lctx l = ictx i) (Hq : forall q i, S2 q i -> qctx q = ictx i).
  Hypotheses (Hi : forall q l, Rel q l -> Interpretable S2 q) (Hp : forall q l, Rel q l -> IEq S2 S1 (obs_ker ictx) q l).

  Theorem hcx_of_ieq q l : Rel q l -> qctx q = lctx l.
  Proof.
    intros H. destruct (Hi q l H) as (i & Si). destruct (proj1 (Hp q l H i) (ex_intro _ i (conj Si eq_refl))) as (i' & S1' & E).
    cbn in E. rewrite (Hq q i Si), (Hl l i' S1'), E. reflexivity.
  Qed.
End HcxIP.

(** ** ES169: the full HTTP instance *)
Definition ht_qctx (q : bytes * bytes * bytes) : bytes := fst (fst q).
Definition ht_lctx (w : qwrite) : bytes := qw_m w.

Theorem ht_hcx q l : q = qw_view ((fun w : qwrite => w) l) -> ht_qctx q = ht_lctx l.
Proof. intros ->. reflexivity. Qed.

(** The same premise through IP: the commit and the request mean the same
    method. *)
Theorem ht_hcx_ip q l : q = qw_view ((fun w : qwrite => w) l) -> ht_qctx q = ht_lctx l.
Proof.
  apply (hcx_of_ieq (bytes * bytes * bytes) qwrite bytes bytes (fun l i => i = qw_m l) (fun q i => i = fst (fst q)) (fun i => i)
           ht_qctx ht_lctx (fun q l => q = qw_view l)).
  - intros l0 i ->. reflexivity.
  - intros q0 i ->. reflexivity.
  - intros q0 l0 _. exists (fst (fst q0)). reflexivity.
  - intros q0 l0 -> i. cbn. split; intros (i' & -> & E); exists (qw_m l0); split; reflexivity || exact E.
Qed.

Section HTTP.
  Variable N : nat.
  Local Abbreviation HReach := (INVCore.Reach (ESBytes.bstate byte qwrite (bytes * bytes * bytes) qwrite response byte bytes)
    (ESBytes.bev qwrite qwrite response) (fun b => b = ESBytes.binit byte qwrite (bytes * bytes * bytes) qwrite N response byte bytes)
    (ESBytes.BStep byte qwrite (bytes * bytes * bytes) qwrite qw_bytes qw_ok (spec_view_mr strict) (fun w => w) response
       ESBytesRFC.rfin byte bytes ESBytesRFC.ser_rfc ESBytesRFC.rwok ESBytesRFC.rcls ESBytesRFC.rd_rfc ht_qctx ht_lctx)).

  (** A completed HTTP request: its final response, parsed from the bytes
      with the request's method, was generated for it and handed to its
      client, and to it only. *)
  Theorem ht_done_e2e b p : HReach b ->
    ESLife.blstat byte qwrite (bytes * bytes * bytes) qwrite response byte bytes b p = INVOblig.LDone ->
    exists m d x, nth_error (ESResp.v_dl _ _ _ _ _ (ESGen.f_v _ _ _ _ _ (ESBytes.b_f _ _ _ _ _ _ _ b))) m = Some d /\
      ESResp.d_fin response d = true /\ ESResp.Corresponds _ _ _ _ _ (ESGen.f_v _ _ _ _ _ (ESBytes.b_f _ _ _ _ _ _ _ b)) d p /\
      ESGen.GeneratedFor _ _ _ _ _ (ESBytes.b_f _ _ _ _ _ _ _ b) m p /\
      ESGen.Origin _ _ _ _ _ (ESBytes.b_f _ _ _ _ _ _ _ b) p (ESResp.d_cl response d) /\
      nth_error (ESBytes.b_dl _ _ _ _ _ _ _ b) m = Some x /\ rsp_sim x (ESResp.d_rsp response d) /\
      forall p', ESGen.GeneratedFor _ _ _ _ _ (ESBytes.b_f _ _ _ _ _ _ _ b) m p' /\
                 ESGen.Origin _ _ _ _ _ (ESBytes.b_f _ _ _ _ _ _ _ b) p' (ESResp.d_cl response d) -> p' = p.
  Proof.
    exact (ESLife.done_e2e byte qwrite (bytes * bytes * bytes) (bytes * bytes * bytes) qwrite qw_bytes qw_view eq qw_ok (spec_view_mr strict)
             (fun w => w) N response ESBytesRFC.rfin byte bytes ESBytesRFC.ser_rfc ESBytesRFC.rwok ESBytesRFC.rcls ESBytesRFC.rd_rfc rsp_sim
             ht_qctx ht_lctx (spec_view_faithful strict) (spec_view_stable strict) ESBytesRFC.rfc_online ht_hcx b p).
  Qed.
End HTTP.
