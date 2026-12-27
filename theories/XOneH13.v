(** * SD-II-T-II: HCC-X1 on HTTP/1.1 and HTTP/3 executions of HF (T25, T27, T39)

    HTTP/1.1 ([HFMultiEx.two_done]): both sides from HF, independently.
    The client's records are its own: the requests it sent ([c_sent]), the
    responses it read, in the order it read them, each with the request it
    took it for ([c_got]: delivery evidence is the position [j] of the
    response on the connection, attribution is [c_owner]).  The server's
    records are its own: the requests it read ([s_log], delivery evidence
    the position on the connection), the responses it wrote for each
    request ([s_said]), numbered by their position in its output.  That
    the client's reads are the server's writes delivered as written is
    computed, not assumed ([h1_delivered]).

    That the client's attribution in [h1_swapped] is HF-reachable is not
    claimed: it is HF's normal run with the client's record replaced, an
    observation built to show what HCC-X1 says about it (F219).

    HTTP/3 ([XH3J]), F218: each component says where it comes from.

    | component                                   | source |
    | which streams a receiver took a field section on, in which order | the receiver's QPACK journal (HF) |
    | the field sections a receiver took (method, target, status, fields, trailers) | the receiver's QPACK journal (HF) |
    | content (DATA)                              | the transaction rows (external; [HFH3Audit.data_frame] does not fix it from the journal) |
    | the written sides                           | the transaction rows (external; HF's audit has no sender's log) |
    | the end of a message on the reader's side   | an explicit input: streams whose completion is evidenced (external) |

    A field section in the journal is not the end of the message: the
    reader's lifecycle is [Going] unless the stream is listed as
    completed ([h3_fields_only]).  For [XH3J.rows] the evidence of
    completion is [HFH3Audit.completed_set]: each request and response
    row is completed on its receiver's journal (header section, data,
    end of message), which is what [h3_joint] cites.

    F221: a stream in a journal with no transaction row cannot be
    extracted (its content and written side come from the rows), so it
    would vanish from the observation.  The records of a direction are
    marked complete only when every stream of the receiver's journal has
    its row ([covq], [cova], computed); otherwise the observation is a
    gap ([h3_row_dropped], [h3_no_rows]). *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri XOne XOneDec XOneView.
From FvHttp Require HFDuplexEx HFSeq HFClientConn HFServerConn HFMulti HFMultiEx SNTarget XH1 XH3 XH3J HFH3Audit HFH3Frames HFH3Examples HFQpackSection HFQpackDecode XRun XOneH2.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** HTTP/1.1 *)
Definition cx1 := SNTarget.cxh.
Definition key0 (k : option nat) : nat := match k with Some k => k | None => 0 end.

Definition h1_cw (k : HFClientConn.cconn) : list (@wrec view1) :=
  map (fun iq => Wr (0, fst iq) (Some (fst iq)) (h1req cx1 (snd iq))) (indexed (HFClientConn.c_sent k)).
Definition h1_sr (s : HFServerConn.sconn) : list (@rrec view1) :=
  flat_map (fun ia => match snd ia with HFSeq.Took q => [Rd (fst ia) (Some (fst ia)) (Some (0, fst ia)) (h1req cx1 q)] | _ => [] end) (indexed (HFServerConn.s_log s)).
Definition said (s : HFServerConn.sconn) : list (nat * response) :=
  flat_map (fun iws => map (fun r => (fst iws, r)) (snd iws)) (indexed (HFServerConn.s_said s)).
Definition h1_sw (s : HFServerConn.sconn) : list (@wrec view1) :=
  map (fun mr => Wr (0, fst mr) (Some (fst (snd mr))) (h1rsp (snd (snd mr)))) (indexed (said s)).
Definition h1_cr (k : HFClientConn.cconn) : list (@rrec view1) :=
  map (fun jr => Rd (fst jr) (Some (fst (snd jr))) (Some (0, fst jr)) (h1rsp (snd (snd jr)))) (indexed (HFClientConn.c_got k)).

Definition has_final (l : list response) : bool := existsb (fun r => 200 <=? rsp_status r) l.

Definition h1_cq (k : HFClientConn.cconn) : list (nat * st) := map (fun i => (i, Ended)) (seq 0 (length (HFClientConn.c_sent k))).
Definition h1_crs (k : HFClientConn.cconn) : list (nat * st) :=
  map (fun i => (i, if has_final (HFMulti.got_of i (HFClientConn.c_got k)) then Ended else Going)) (seq 0 (length (HFClientConn.c_sent k))).
Definition h1_sq (s : HFServerConn.sconn) : list (nat * st) := map (fun x => (key0 (rk x), Ended)) (h1_sr s).
Definition h1_srs (s : HFServerConn.sconn) : list (nat * st) :=
  map (fun x => (key0 (rk x), if has_final (nth (key0 (rk x)) (HFServerConn.s_said s) []) then Ended else Going)) (h1_sr s).

Definition h1obs (k : HFClientConn.cconn) (s : HFServerConn.sconn) : @obs view1 :=
  Obs (Dir (h1_cw k) (h1_sr s) true true) (Dir (h1_sw s) (h1_cr k) true true) (h1_cq k) (h1_crs k) (h1_sq s) (h1_srs s) FromHF FromHF.

Theorem h1_delivered : r (rqs (h1obs HFMultiEx.two_k HFMultiEx.two_s)) = delivered (w (rqs (h1obs HFMultiEx.two_k HFMultiEx.two_s))) /\
  r (rsp (h1obs HFMultiEx.two_k HFMultiEx.two_s)) = delivered (w (rsp (h1obs HFMultiEx.two_k HFMultiEx.two_s))).
Proof. split; vm_compute; reflexivity. Qed.

(** Both sides from HF: unconditionally safe. *)
Theorem h1_pipeline : HFMulti.Steady HFMultiEx.cl2 HFMultiEx.origin2 (HFMultiEx.two_k, HFMultiEx.two_s) /\
  SafeHF vok1 vfull1 final1 (h1obs HFMultiEx.two_k HFMultiEx.two_s).
Proof.
  split; [exact (proj1 HFMultiEx.two_done)|split; [|split; reflexivity]].
  apply (safe_run vok1 vfull1 final1 fullb1 fullb1_ok vok1_refl); vm_compute; reflexivity.
Qed.

(** ** HTTP/3 *)
Definition numbered {V} (l : list (option nat * option iid * V)) : list (@rrec V) :=
  map (fun p => Rd (fst p) (fst (fst (snd p))) (snd (fst (snd p))) (snd (snd p))) (indexed l).

Definition jstreams (j : HFH3Audit.log) : list nat :=
  nodup Nat.eq_dec (flat_map (fun x => match snd x with HFQpackDecode.Deliver s _ _ => [HFQpackSection.stream s] | _ => [] end) j).

(** The field sections the journal delivered on stream [s], in order. *)
Definition jsecs (j : HFH3Audit.log) (s : nat) : list (list field) :=
  flat_map (fun x => match snd x with HFQpackDecode.Deliver sec fs _ => if Nat.eqb (HFQpackSection.stream sec) s then [fs] else [] | _ => [] end) j.

Definition qrow (rows : list HFH3Audit.transaction) (s : nat) := find (fun x => Nat.eqb (HFH3Audit.request_id x) s) rows.
Definition arow (rows : list HFH3Audit.transaction) (s : nat) := find (fun x => Nat.eqb (HFH3Audit.response_id x) s) rows.

Definition h3_cw (rows : list HFH3Audit.transaction) : list (@wrec view1) :=
  flat_map (fun x => match h3req (HFH3Audit.request_events x) with Some v => [Wr (HFH3Audit.request_id x, 0) (Some (HFH3Audit.request_id x)) v] | None => [] end) rows.
Definition h3_sw (rows : list HFH3Audit.transaction) : list (@wrec view1) :=
  flat_map (fun x => map (fun nv => Wr (HFH3Audit.response_id x, fst nv) (Some (HFH3Audit.response_id x)) (snd nv))
    (indexed (h3rsp (HFH3Audit.response_events x)))) rows.

(** The reader's takes, in the order of its journal: the field sections
    from the journal, the content from the row of that stream. *)
Definition h3_sr (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : list (@rrec view1) :=
  numbered (flat_map (fun s => match jsecs j s, qrow rows s with
    | fs :: tr, Some x => [(Some s, Some (s, 0), rqview fs (XRun.h3body (HFH3Audit.request_events x)) (flat_map regular tr))]
    | _, _ => [] end) (jstreams j)).
Definition h3_cr (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : list (@rrec view1) :=
  numbered (flat_map (fun s => match arow rows s with
    | Some x => map (fun nv => (Some s, Some (s, fst nv), snd nv)) (indexed (rinst (jsecs j s) (XRun.h3body (HFH3Audit.response_events x))))
    | None => [] end) (jstreams j)).

Definition mem (s : nat) (l : list nat) : bool := existsb (Nat.eqb s) l.
Definition rst (rows : list HFH3Audit.transaction) : list (nat * st) := map (fun x => (HFH3Audit.request_id x, Ended)) rows.
Definition creads_st (fc : list nat) (rows : list HFH3Audit.transaction) : list (nat * st) :=
  map (fun x => (HFH3Audit.request_id x, if mem (HFH3Audit.request_id x) fc then Ended else Going)) rows.
Definition sread_ids (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : list nat :=
  filter (fun s => match qrow rows s with Some _ => true | None => false end) (jstreams j).

Definition covq (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : bool :=
  forallb (fun s => match qrow rows s with Some _ => true | None => false end) (jstreams j).
Definition cova (j : HFH3Audit.log) (rows : list HFH3Audit.transaction) : bool :=
  forallb (fun s => match arow rows s with Some _ => true | None => false end) (jstreams j).

(** [fs], [fc]: the streams whose request (at the server), response (at
    the client) is evidenced as completed. *)
Definition h3obs (sj cj : HFH3Audit.log) (rows : list HFH3Audit.transaction) (fs fc : list nat) : @obs view1 :=
  Obs (Dir (h3_cw rows) (h3_sr sj rows) (covq sj rows) (covq sj rows)) (Dir (h3_sw rows) (h3_cr cj rows) (cova cj rows) (cova cj rows))
    (rst rows) (creads_st fc rows)
    (map (fun s => (s, if mem s fs then Ended else Going)) (sread_ids sj rows)) (map (fun s => (s, Ended)) (sread_ids sj rows))
    External External.

(** The header sections the journals decoded are the rows' header
    sections, stream by stream. *)
Theorem h3_journal_headers :
  jsecs XH3J.sjournal 0 = [HFH3Examples.query] /\ jsecs XH3J.sjournal 4 = [HFH3Examples.query] /\
  jsecs XH3J.cjournal 0 = [HFH3Examples.answer] /\ jsecs XH3J.cjournal 4 = [HFH3Examples.answer] /\
  jstreams XH3J.cjournal = [4; 0].
Proof. repeat split; reflexivity. Qed.

Lemma fine_eq (d : @dir view1) x y : In y (w d) -> rs x = Some (wi y) -> rk x = wk y -> rv x = wv y -> Fine vok1 d x.
Proof. intros I S K E. left. exists y. rewrite E. split; [exact I|split; [exact S|split; [exact K|apply vok1_refl]]]. Qed.


Ltac fine_try l := intros x X; vm_compute in X;
  repeat (destruct X as [<-|X]; [
    first [ apply (fine_eq _ _ (nth 0 l (Wr (0, 0) None (V1 QReq None None None None None)))); [vm_compute; tauto|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity]
          | apply (fine_eq _ _ (nth 1 l (Wr (0, 0) None (V1 QReq None None None None None)))); [vm_compute; tauto|vm_compute; reflexivity|vm_compute; reflexivity|vm_compute; reflexivity] ]|]);
  destruct X.

Ltac h3safe sj cj rows fs fc :=
  apply (safe_check vok1 vfull1 final1 fullb1 fullb1_ok); try (vm_compute; reflexivity);
  [fine_try (h3_cw rows)|fine_try (h3_sw rows)].

Theorem h3_joint : HFH3Audit.completed_set XH3J.server XH3J.client HFH3Fields.unextended HFH3Examples.no_hop HFH3Examples.no_extra XH3J.nocheck XH3J.rows /\
  Safe vok1 vfull1 final1 (h3obs XH3J.sjournal XH3J.cjournal XH3J.rows [0; 4] [0; 4]).
Proof. split; [exact XH3J.two_rows|h3safe XH3J.sjournal XH3J.cjournal XH3J.rows [0; 4] [0; 4]]. Qed.

(** No conflict, given the takes are fine; the computed facts. *)
Lemma h3_noconf sj cj rows fs fc : wfb (h3obs sj cj rows fs fc) = true -> onceb (rqs (h3obs sj cj rows fs fc)) = true -> onceb (rsp (h3obs sj cj rows fs fc)) = true ->
  (forall x, In x (h3_sr sj rows) -> Fine vok1 (rqs (h3obs sj cj rows fs fc)) x) -> (forall x, In x (h3_cr cj rows) -> Fine vok1 (rsp (h3obs sj cj rows fs fc)) x) ->
  orphanb (h3obs sj cj rows fs fc) = true -> finalsb final1 (h3obs sj cj rows fs fc) = true ->
  endsb (cq (h3obs sj cj rows fs fc)) (sq (h3obs sj cj rows fs fc)) = true -> endsb (sr (h3obs sj cj rows fs fc)) (cr (h3obs sj cj rows fs fc)) = true ->
  ~ Conflict vok1 final1 (h3obs sj cj rows fs fc).
Proof. intros W U1 U2 F1 F2 Or Fi E1 E2. apply (noconf_run vok1 final1); try assumption; [apply wfb_ok, W|apply onceb_ok, U1|apply onceb_ok, U2]. Qed.

(** The client's journal delivered both response field sections, and no
    completion of either response is evidenced: consistent up to now,
    not finished (F218). *)
Theorem h3_fields_only : PrefixOK vok1 vfull1 final1 (h3obs XH3J.sjournal XH3J.cjournal XH3J.rows [0; 4] []) /\
  Gap vok1 vfull1 final1 (h3obs XH3J.sjournal XH3J.cjournal XH3J.rows [0; 4] []).
Proof.
  assert (P : PrefixOK vok1 vfull1 final1 (h3obs XH3J.sjournal XH3J.cjournal XH3J.rows [0; 4] [])).
  { split; [apply wfb_ok; vm_compute; reflexivity|split; [|apply (evb_ok vfull1 fullb1 fullb1_ok); vm_compute; reflexivity]].
    apply h3_noconf; try (vm_compute; reflexivity); [fine_try (h3_cw XH3J.rows)|fine_try (h3_sw XH3J.rows)]. }
  split; [exact P|]. apply (prefix_not_safe vok1 vfull1 final1 _ 0 P); [vm_compute; tauto|right; left; reflexivity].
Qed.

(** Without the client's journal entry for stream 0 (its response
    section not delivered), the response written on stream 0 was not
    taken: a gap. *)
Definition cj_only4 : HFH3Audit.log := firstn 2 XH3J.cjournal.

Theorem h3_missing : Gap vok1 vfull1 final1 (h3obs XH3J.sjournal cj_only4 XH3J.rows [0; 4] [4]).
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|split].
  - apply h3_noconf; try (vm_compute; reflexivity); [fine_try (h3_cw XH3J.rows)|fine_try (h3_sw XH3J.rows)].
  - intros (_ & F). unfold Finished in F. cbv zeta in F. destruct F as (_ & F & _). destruct (F 0 ltac:(vm_compute; auto)) as (s & L & X).
    vm_compute in L. injection L as <-. discriminate X.
Qed.

(** Both journals took streams 0 and 4; the rows have stream 0 only.
    Stream 4 is not extracted, and the records are not marked complete:
    a gap, not safe. *)
Definition rows0 := firstn 1 XH3J.rows.

Theorem h3_row_dropped : covq XH3J.sjournal rows0 = false /\ Gap vok1 vfull1 final1 (h3obs XH3J.sjournal XH3J.cjournal rows0 [0; 4] [0; 4]).
Proof.
  split; [reflexivity|]. split; [apply wfb_ok; vm_compute; reflexivity|split].
  - apply h3_noconf; try (vm_compute; reflexivity); [fine_try (h3_cw rows0)|fine_try (h3_sw rows0)].
  - intros ((_ & (W & _) & _) & _). discriminate W.
Qed.

(** Non-empty journals, no rows: the observation is empty, and a gap. *)
Theorem h3_no_rows : Gap vok1 vfull1 final1 (h3obs XH3J.sjournal XH3J.cjournal [] [] []).
Proof.
  split; [apply wfb_ok; vm_compute; reflexivity|split].
  - apply h3_noconf; try (vm_compute; reflexivity); intros x X; destruct X.
  - intros ((_ & (W & _) & _) & _). discriminate W.
Qed.

(** The row of stream 0 says the response had status 204; the client's
    journal decoded status 200 on stream 0.  The two records conflict: a
    changed content, a fact about the row against the endpoint's journal
    (F218). *)
Definition alt : list field := [(B ":status", B "204"); (B "content-length", B "2")].
Definition rowsx : list HFH3Audit.transaction :=
  [HFH3Audit.Transaction 0 0 HFH3Examples.qstream ([HFH3Frames.Headers alt] ++ tl XH3.rs0) HFH3Examples.get; nth 1 XH3J.rows (HFH3Audit.Transaction 0 0 [] [] [])].

Theorem h3_row_mismatch : Viol vok1 final1 (h3obs XH3J.sjournal XH3J.cjournal rowsx [0; 4] [0; 4]) /\
  Changed vok1 (rsp (h3obs XH3J.sjournal XH3J.cjournal rowsx [0; 4] [0; 4])).
Proof.
  assert (C : Changed vok1 (rsp (h3obs XH3J.sjournal XH3J.cjournal rowsx [0; 4] [0; 4]))).
  { exists (nth 1 (h3_cr XH3J.cjournal rowsx) (Rd 0 None None (V1 QReq None None None None None))),
      (nth 0 (h3_sw rowsx) (Wr (0, 0) None (V1 QReq None None None None None))).
    split; [apply nth_In; vm_compute; lia|split; [apply nth_In; vm_compute; lia|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]].
    intros (_ & E & _). specialize (E _ _ eq_refl eq_refl). vm_compute in E. discriminate E. }
  split; [apply changed_viol; [apply wfb_ok; vm_compute; reflexivity|exact C]|exact C].
Qed.

(** ** Violations on HTTP/1.1 and HTTP/3 (T39)

    Built observations, not executions found on HF (F219): HF's normal
    run with one side's attribution replaced. *)

(** The client records the first response read as the answer to the
    second request and the second as the first's: both responses are
    [ok3_r], so only the instance shows it. *)
Definition swapped_k : HFClientConn.cconn :=
  HFClientConn.mkCconn (HFClientConn.c_all HFMultiEx.two_k) [] (HFClientConn.c_end HFMultiEx.two_k) (HFClientConn.c_sent HFMultiEx.two_k) []
    [(1, HFDuplexEx.ok3_r); (0, HFDuplexEx.ok3_r)] (HFClientConn.c_out HFMultiEx.two_k) [] (HFClientConn.c_mode HFMultiEx.two_k).

Theorem h1_swapped : Viol vok1 final1 (h1obs swapped_k HFMultiEx.two_s).
Proof.
  apply misattr_viol; [apply wfb_ok; vm_compute; reflexivity|].
  exists (Rd 0 (Some 1) (Some (0, 0)) (h1rsp HFDuplexEx.ok3_r)), (Wr (0, 0) (Some 0) (h1rsp HFDuplexEx.ok3_r)).
  split; [vm_compute; left; reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|discriminate]]].
Qed.

(** The client gives stream 4's response instance to stream 0 and back. *)
Definition sw04 (k : option nat) : option nat := match k with Some 4 => Some 0 | Some 0 => Some 4 | k => k end.
Definition h3obs_swap := let o := h3obs XH3J.sjournal XH3J.cjournal XH3J.rows [0; 4] [0; 4] in
  Obs (rqs o) (Dir (w (rsp o)) (map (fun x => Rd (rp x) (sw04 (rk x)) (rs x) (rv x)) (r (rsp o))) true true) (cq o) (cr o) (sq o) (sr o) (pc o) (ps o).

Theorem h3_swapped : Viol vok1 final1 h3obs_swap.
Proof.
  apply misattr_viol; [apply wfb_ok; vm_compute; reflexivity|].
  exists (nth 0 (r (rsp h3obs_swap)) (Rd 0 None None (V1 QReq None None None None None))),
    (nth 1 (h3_sw XH3J.rows) (Wr (0, 0) None (V1 QReq None None None None None))).
  split; [apply nth_In; vm_compute; lia|split; [apply nth_In; vm_compute; lia|split; [vm_compute; reflexivity|vm_compute; discriminate]]].
Qed.
