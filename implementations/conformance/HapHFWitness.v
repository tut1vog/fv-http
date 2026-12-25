(** * IV189, IV190: the premises of [HapHF] hold together

    A demultiplexer whose header stage reads as the reference does and
    changes nothing ([ci_ok], [ci_quiet], [ci_reads]), and two runs of it:
    [get_witness] and [post_witness], the second in two pieces that cut
    the content.  Every premise of [HapHF.hap_plain_same] holds of them:
    the conditional theorem is not empty.  The header stage here is
    [cand_head], the reference; for HAProxy's label machine the premise
    [HeadReads] is a theorem of another build ([h1/bridge/HeadInc.v],
    docs/iv-vii-a.md).

    [same_as_code]: on the inputs of the runs that
    [h1/theories/MachFinal.v] has of the label machine of HAProxy's own
    parser ([no_body], [counted]), the reference gives the start line, the
    fields, the body stage and the length that the machine has there,
    as [HeadReads] says.  This file computes the reference's side only;
    nothing here is a proof about the machine.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HapReq PCHapStage HFTargetUri HFMessage.
From HapFV Require HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HapCandFns IVHapCand HeadSpec.
From IVHF Require Import HapHF.
Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Abbreviation b := String.list_byte_of_string (only parsing).

(** ** The stages *)

Definition CI : istages unit :=
  IStages unit (ISave unit 0 0 tt)
    (fun _ x r => match r with
       | InWait _ s y => cand_head x (HrWait 0 (length x)) /\ y = x /\ s = ISave unit 0 (length x) tt
       | InErr _ k n => cand_head x (HrErr k n)
       | InDone _ n st fl len l hs y => cand_head x (HrDone n st fl len l hs) /\ y = x
       end)
    (fun _ x r y => cand_head x r /\ y = x) cand_tlr (fun _ _ => True).
Definition top (_ : unit) : Prop := True.

Lemma ci_whole k : StagesOk (whole unit CI k).
Proof.
  destruct cand_ok as [A1 A2 A3 A4 A5]. constructor; cbn [whole st_head st_tlr CI is_parse is_tlr].
  - intros x n st fl len l hs (y & H & _). exact (A1 _ _ _ _ _ _ _ H).
  - intros x n st fl len l hs (y & H & _). exact (A2 _ _ _ _ _ _ _ H).
  - intros c x y st fl len l hs r (z & H & _) (z' & H' & _). exact (A3 _ _ _ _ _ _ _ _ _ H H').
  - exact A4.
  - exact A5.
Qed.
Lemma ci_ok : IncOk unit top CI.
Proof.
  constructor; cbn; auto.
  - intros k _. apply ci_whole.
  - intros k x n st fl len l hs y _ [_ ->]. auto.
  - intros s x s' y _ (_ & -> & ->). auto.
  - intros s x n st fl len l hs y _ [H ->]. exists tt. split; [exact I|]. auto.
Qed.
Lemma ci_quiet : QuietOk unit top CI top.
Proof. constructor; cbn; auto; exact I. Qed.
Lemma ci_reads : HeadReads (whole0 unit CI).
Proof. intros c x st fl len l hs (y & H & _). exact (cand_reads c x st fl len l hs H). Qed.

(** ** The requests *)

Definition q_get : request := mkRequest (b "GET") (b "/index.html?x=1") (1, 1) [(b "Host", b "a.example"); (b "Accept", b "*/*")] [] [].
Definition q_post : request :=
  mkRequest (b "POST") (b "/form") (1, 1) [(b "Host", b "a.example"); (b "Content-Type", b "text/plain"); (b "Content-Length", b "5")] (b "hello") [].
Definition more : bytes := b "GET /next HTTP/1.1".

Definition done_of (q : request) (fl : N) : hreq := HReqd (HLine (req_method q) (req_target q) (b "HTTP/1.1")) (req_fields q) fl (req_body q) [].
Abbreviation completes := (Completes unit top CI 1024).

(** A body call that touches nothing but what it reads. *)
Lemma body_call w t ev q : BodyRun (whole unit (quiet_stages unit top CI) tt) (d_view unit w t) ev q ->
  q_err q = None -> BStop (whole unit (quiet_stages unit top CI) tt) q -> length (b_used ev) <> 0 \/ t <> 0 ->
  BodyCall unit (quiet_stages unit top CI) 1024 w t (RdOk (length (b_used ev))) ev
    (set_body unit w (q_state q) (q_curr q) (q_body q) (d_data unit w ++ b_pay ev) (d_buf unit w)).
Proof.
  intros R E S N. exists q. split; [exact R|]. split; [reflexivity|]. split.
  { destruct R as (_ & _ & _ & Eb & _). cbn [q_buf d_view] in Eb. cbn [d_buf set_body].
    rewrite Nat.add_comm, <- skipn_skipn, Eb, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  split; [exists (d_data unit w ++ b_pay ev); split; reflexivity|]. split; [exact E|]. split; [reflexivity|]. split; [left; exact S|]. intros (Z & Z' & _). destruct N; contradiction.
Qed.

Ltac le_c := apply Nat.leb_le; vm_compute; reflexivity.
(** One step more; the state is computed. *)
Abbreviation Q0 := (quiet_stages unit top CI).
Ltac step_with R s := let R' := fresh in pose proof (DRunS _ _ _ _ _ _ _ _ _ R s) as R'; clear R; rename R' into R;
  match type of R with DRun ?K ?C ?rk ?cap ?b ?tr (?o, ?w) =>
    let o1 := eval vm_compute in o in let w1 := eval vm_compute in w in
    let E := fresh in assert (E : (o, w) = (o1, w1)) by (vm_compute; reflexivity); let R2 := fresh in pose proof (eq_ind (o, w) (fun x => DRun K C rk cap b tr x) R (o1, w1) E) as R2; clear R E; rename R2 into R; cbv beta in R end.
Ltac enter R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XEnter unit Q0 (no_undo unit) cap w eq_refl) as S; step_with R S; clear S end.
Ltac leave R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLeave ?t ?c, ?w) => pose proof (XLeave unit Q0 (no_undo unit) cap w t c ltac:(discriminate)) as S; step_with R S; clear S end.
Ltac recv R d := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XRecv unit Q0 (no_undo unit) cap w d (or_introl eq_refl) eq_refl ltac:(discriminate) ltac:(le_c)) as S; step_with R S; clear S end.
Ltac fin R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) => pose proof (XDone unit Q0 (no_undo unit) cap w t eq_refl) as S; step_with R S; clear S end; leave R.
Ltac head R n st fl len q := let S := fresh in let H := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    assert (H : is_call unit Q0 (d_sv unit 0 w) (skipn t (d_buf unit w)) (InDone unit n st fl len (HLine (req_method q) (req_target q) (b "HTTP/1.1")) (req_fields q) (skipn t (d_buf unit w))))
      by (split; [split; [vm_compute; repeat split; reflexivity|reflexivity]|exact I]);
    pose proof (XHead unit Q0 (no_undo unit) cap w t 0 _ _ _ _ _ _ _ eq_refl ltac:(discriminate) H) as S; step_with R S; clear S H end.
Ltac data R k := let S := fresh in
  match type of R with DRun _ _ _ _ _ _ (LLoop ?t, ?w) =>
    pose proof (br_data (whole unit Q0 tt) (d_view unit w t) k eq_refl eq_refl ltac:(lia) ltac:(le_c) ltac:(vm_compute; discriminate)) as S;
    apply body_call in S; [|reflexivity|first [apply wait_data; [reflexivity|reflexivity|discriminate]|right; right; right; reflexivity]|left; vm_compute; discriminate];
    apply (XBody unit Q0 (no_undo unit) 1024 w t) in S; [|right; left; reflexivity]; step_with R S; clear S end.
Ltac report R := do 4 eexists; split; [exact R|]; repeat split; vm_compute; reflexivity.

(** The content of [q_post] arrives in two pieces. *)
Definition w1 : bytes := firstn (length (ser q_post) - 3) (ser q_post).
Definition w2 : bytes := skipn (length (ser q_post) - 3) (ser q_post) ++ more.
Lemma pieces : w1 ++ w2 = ser q_post ++ more.
Proof. unfold w1, w2. rewrite app_assoc, firstn_skipn. reflexivity. Qed.

Theorem get_run : completes (ser q_get ++ more) (done_of q_get 0) more.
Proof.
  pose proof (DRun0 unit Q0 (no_undo unit) 1024 (ser q_get ++ more) ltac:(le_c)) as R. enter R. head R (length (ser q_get)) MDone 0%N 0%N q_get. fin R. report R.
Qed.

Theorem post_run : completes (ser q_post ++ more) (done_of q_post F_CLEN) more.
Proof.
  rewrite <- pieces. pose proof (DRun0 unit Q0 (no_undo unit) 1024 w1 ltac:(le_c)) as R. enter R. head R (length w1 - 2) MData F_CLEN 5%N q_post. data R 2. leave R.
  recv R w2. enter R. data R 3. fin R. report R.
Qed.

(** ** Every premise at once *)

(** HAProxy completes the octets of [q], followed by [more], and HF reads
    them; every premise of [hap_plain_same] is met. *)
Definition Witness (q : request) : Prop := ser_ok q = true /\ (exists c, Req strict (ser q ++ more) q more c) /\
  forallb hap_plain (req_fields q) = true /\ req_trailers q = [] /\ (exists h, field_values s_host (req_fields q) = [h]) /\ length (field_values s_content_length (req_fields q)) <= 1 /\
  exists r rest, completes (ser q ++ more) r rest /\ hap_request r = q /\ rest = more.

Lemma witness_of q r : ser_ok q = true -> req_method q <> m_connect -> forallb hap_plain (req_fields q) = true -> (exists h, field_values s_host (req_fields q) = [h]) ->
  length (field_values s_content_length (req_fields q)) <= 1 -> req_trailers q = [] -> completes (ser q ++ more) r more -> Witness q.
Proof.
  intros O Nc Pl Hh L Tr R. pose proof (ser_roundtrip q more O) as Rd. split; [exact O|]. split; [eexists; exact Rd|]. repeat (split; [assumption|]).
  exists r, more. split; [exact R|]. destruct (hap_plain_same unit top top CI 1024 ci_ok ci_quiet ci_reads ltac:(lia) _ _ _ _ _ _ _ R Rd Nc Pl Tr Hh L) as (E & _ & _). auto.
Qed.
Theorem get_witness : Witness q_get.
Proof. eapply witness_of; [vm_compute; reflexivity|discriminate|vm_compute; reflexivity|eexists; reflexivity|cbn; lia|reflexivity|exact get_run]. Qed.
Theorem post_witness : Witness q_post.
Proof. eapply witness_of; [vm_compute; reflexivity|discriminate|vm_compute; reflexivity|eexists; reflexivity|cbn; lia|reflexivity|exact post_run]. Qed.

(** ** The premise at the points where the machine has been run *)

(** The octets, the start lines, the fields, the stages and the lengths
    of [MachFinal.no_body] and [MachFinal.counted]. *)
Definition crlf : bytes := [CR; LF].
Definition t_get : bytes := b "GET / HTTP/1.1" ++ crlf ++ b "Host: b" ++ crlf ++ crlf.
Definition t_cnt : bytes := b "POST /a HTTP/1.1" ++ crlf ++ b "Host: b" ++ crlf ++ b "Content-Length: 2" ++ crlf ++ crlf.
Definition reads_as (x : bytes) (n : nat) (k : bk) (l : hline) (hs : list hfield) : Prop :=
  exists t z, head_dec x = HdDone t k z /\ n = length x - length z /\ l = HLine (mm t) (mu t) (mv t) /\ hs = mfs t.
Theorem same_as_code :
  reads_as (t_get ++ b "/") (length t_get) BNone (HLine (b "GET") (b "/") (b "HTTP/1.1")) [(b "Host", b "b")] /\
  reads_as (t_cnt ++ b "hi!") (length t_cnt) (BLen 2) (HLine (b "POST") (b "/a") (b "HTTP/1.1")) [(b "Host", b "b"); (b "Content-Length", b "2")].
Proof. split; do 2 eexists; vm_compute; repeat split; reflexivity. Qed.
