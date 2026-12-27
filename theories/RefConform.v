(** One statement for a run of the HTTP/1.1 server: the entries of the
    final role list that apply to it hold of the same execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Origin HFResource HFRepr Origin Cache.
From FvHttp Require Import Bytes Spec Exec Response SpRun Mono HFOctets HFServerRead HFServerConn HFSeq HFLimits HFDuplex
  HFIngressTransaction HFStatus HFGenerate HFTrailer HFSend HFField HFMethod HFExchange HFAuthority HFH1Lifetime HFPipe HFPersist
  RefServer RefRender RefLife RefIngress RefTrace RefCalendar RefTimed RefFields RefApp RefDuty RefVerdict RefOutcome.
Import ListNotations.
Local Abbreviation asked := HFIngressTransaction.message.

(** ** What holds of each response *)
Definition clocked : renderer -> Prop := fun f => exists d, f = timestamp d.

Record reply_duties d q r : Prop := {
  rd_exchange : exists choice, HFExchange.Exchange ordinary_app choice Should tt q tt (to_resp r);
  rd_date : OriginDate Should (date_clock d) (rsp_status r) (rsp_fields r);
  rd_framing : ref_framing q r;
  rd_trailers : TrailerGen Should ref_defs (negb (is_nil_list (field_values s_transfer_encoding (rsp_fields r))))
    (fun _ => false) (rsp_fields r) (rsp_trailers r);
  rd_coding : HFRepr.EncodingSent Should [] (rsp_fields r);
  (** No validator is sent, so no tag can be called strong or weak. *)
  rd_untagged : field_values Origin.s_etag_o (rsp_fields r) = [] }.

Lemma dated_on d r : exists o, dated d r = with_date o r.
Proof.
  destruct d as [t|]; [|exists None; reflexivity]. unfold dated, stamp.
  destruct r as [v s rs fs b tr]. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers].
  destruct (date_clock _) as [|a c]; [exists None; reflexivity|].
  destruct (_ && _); [|exists None; reflexivity]. exists (Some (Origin.imf_render c)). reflexivity.
Qed.

Lemma framing_values q st fs gs :
  field_values s_transfer_encoding fs = field_values s_transfer_encoding gs ->
  field_values s_content_length fs = field_values s_content_length gs ->
  RspFraming Should true q st fs -> RspFraming Should true q st gs.
Proof.
  intros T L [A B C D E].
  assert (K : codings gs = codings fs) by (unfold HFSend.codings; now rewrite T).
  assert (X : rsp_kind (req_method q) st gs = rsp_kind (req_method q) st fs).
  { unfold rsp_kind, coded_kind, last_coding. now rewrite T, L. }
  constructor; rewrite <- ?T, <- ?L, ?X; auto. unfold once. now rewrite K.
Qed.
Lemma undated q cl r w k : reply q cl = (r,w,k) ->
  field_values Cache.s_date (rsp_fields r) = [] /\ field_values HFRepr.s_ce (rsp_fields r) = [] /\
  field_values Origin.s_etag_o (rsp_fields r) = [].
Proof.
  unfold reply. destruct (policy q) as [p|]; [intros [= <- _ _]; destruct p, cl; repeat split; reflexivity|].
  destruct (bytes_eqb (req_method q) s_CONNECT); [intros [= <- _ _]; destruct (says_close (req_fields q)); repeat split; reflexivity|].
  destruct (can_upgrade q); [intros [= <- _ _]; repeat split; reflexivity|].
  destruct (bytes_eqb (req_method q) s_HEAD); [intros [= <- _ _]; destruct cl; repeat split; reflexivity|].
  destruct (_ && _); intros [= <- _ _]; destruct cl; repeat split; reflexivity.
Qed.

Lemma duties_of d q r : (forall o, exists choice, HFExchange.Exchange ordinary_app choice Should tt q tt (on o r)) ->
  field_values Cache.s_date (rsp_fields r) = [] /\ field_values HFRepr.s_ce (rsp_fields r) = [] /\
    field_values Origin.s_etag_o (rsp_fields r) = [] ->
  field_values Cache.s_date (rsp_trailers r) = [] -> ref_framing q r ->
  TrailerGen Should ref_defs (negb (is_nil_list (field_values s_transfer_encoding (rsp_fields r))))
    (fun _ => false) (rsp_fields r) (rsp_trailers r) -> reply_duties d q (dated d r).
Proof.
  intros Ex (N & C & G) Z F T.
  assert (V : forall n, n <> Cache.s_date -> field_values n (rsp_fields (dated d r)) = field_values n (rsp_fields r)).
  { intros n M. now apply dated_other. }
  constructor.
  - destruct (dated_on d r) as (o & ->). apply Ex.
  - rewrite dated_status. now apply dated_origin.
  - unfold ref_framing. rewrite dated_status.
    apply (framing_values q _ (rsp_fields r)); [symmetry; now apply V|symmetry; now apply V|exact F].
  - rewrite V by discriminate. destruct T as [T1 T2 T3 T4 T5].
    assert (B : rsp_trailers (dated d r) = rsp_trailers r) by (destruct d; reflexivity). rewrite B.
    constructor; auto.
    + unfold MessageLinesOk in *. rewrite dated_fields. intros n M. unfold stamp in M.
      destruct (date_clock d); [now apply T3|]. destruct (_ && _); [|now apply T3].
      destruct (bytes_eqb n Cache.s_date) eqn:E.
      * apply bytes_eqb_eq in E. subst n. exfalso. revert M. rewrite !fv_app, N.
        rewrite Z. cbn. lia.
      * apply T3. rewrite !fv_app, fv_cons in M. change (lower Origin.s_Date) with Cache.s_date in M.
        replace (bytes_eqb Cache.s_date n) with false in M; [|symmetry; apply not_true_iff_false; intros X;
          apply bytes_eqb_eq in X; subst n; rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in E; discriminate].
        cbn [List.app] in M. change (field_values n []) with (@nil bytes) in M. rewrite app_nil_r in M. now rewrite fv_app.
    + intros O f I. unfold elems_lower. rewrite V by discriminate. exact (T5 O f I).
  - constructor; [rewrite V by discriminate; rewrite C; constructor| |intros _ []].
    unfold HFRepr.codings. rewrite V by discriminate. now rewrite C.
  - rewrite V by discriminate. exact G.
Qed.
Lemma no_dated_trailer q cl r w k : reply q cl = (r,w,k) -> field_values Cache.s_date (rsp_trailers r) = [].
Proof.
  unfold reply. destruct (policy q); [intros [= <- _ _]; reflexivity|].
  destruct (bytes_eqb (req_method q) s_CONNECT); [intros [= <- _ _]; reflexivity|].
  destruct (can_upgrade q); [intros [= <- _ _]; reflexivity|].
  destruct (bytes_eqb (req_method q) s_HEAD); [intros [= <- _ _]; reflexivity|].
  destruct (_ && _); intros [= <- _ _]; reflexivity.
Qed.
Theorem final_duties d q cl r w k : reply q cl = (r,w,k) -> k <> CTunnel -> reply_duties d q (dated d r).
Proof.
  intros A K. destruct (reply_framing _ _ _ _ _ A) as [F T].
  apply duties_of; [|exact (undated _ _ _ _ _ A)|exact (no_dated_trailer _ _ _ _ _ A)|exact F|exact T].
  intros o. eexists. exact (final_exchange o _ _ _ _ _ A K).
Qed.
Theorem early_duties d q : early_upload q = true -> reply_duties d q (dated d early413).
Proof.
  intros U. apply duties_of; [|repeat split; reflexivity|reflexivity| |].
  - intros o. eexists. exact (early_exchange o q U).
  - unfold ref_framing. constructor; try reflexivity.
    + unfold no_cl, tunnel. cbn. destruct (bytes_eqb _ _); discriminate.
    + intros X. contradiction.
    + intros X. contradiction.
    + apply Nat.leb_le; reflexivity.
    + intros _ _. unfold rsp_kind, tunnel, no_body. cbn. destruct (bytes_eqb (req_method q) s_CONNECT), (bytes_eqb (req_method q) s_HEAD); discriminate.
  - apply no_trailers, lines_ok_iff. vm_compute. reflexivity.
Qed.
