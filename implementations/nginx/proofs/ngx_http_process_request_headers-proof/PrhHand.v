(** * ngx_http_process_request_headers: its entry and its exit as the
      caller hands them over (CH04, CH05)

    Entry.  The first call reads [r->state] as the rendered
    [pst_code (st m)] ([req_fields]); the request-line handler hands the
    request over with [r->state = 0] ([Verif_process_line_hand]).  So the
    first call's state is sw_start, and [run_headers_sinv] applies:
    [headers_entry].

    Exit.  At the end of the header section the handler passes the request
    to ngx_http_process_request_header with [b->pos] one past the LF
    ([parsedH]) and the bytes of the buffer unchanged.  [headers_exit]:
    the caller state the run ends in has the same bytes from there on as
    the C buffer, and the same length. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel.
From NginxFV Require SpecHeaderCaller PrhDefs.
From NginxFV Require Import PrhProj.
Module SC := NginxFV.SpecHeaderCaller.

Lemma pst_code_start q : Vlong (Int64.repr (pst_code q)) = Vlong (Int64.repr 0) -> q = SStart.
Proof.
  intros E. destruct q; try reflexivity; cbn in E; inversion E.
Qed.

(** Entry: [r->state] as the request-line handler left it. *)
Theorem headers_entry G S0 calls :
  Calls G S0 calls RGone -> PrhDefs.sinv S0 -> Vlong (Int64.repr (pst_code (st (s_m S0)))) = Vlong (Int64.repr 0) ->
  (forall it, In it (concat calls) -> cfp (s_cf (i_S it))) ->
  headers_outcome S0 calls.
Proof.
  intros Hc Si Q Cf. exact (run_headers_sinv G S0 calls Hc Si (pst_code_start _ Q) Cf).
Qed.

(** Exit: the state handed to ngx_http_process_request_header. *)
Theorem headers_exit S2 c k m1' :
  HRel S2 c -> parse false false (SC.hbuf c) (SC.h_pos c) (SC.h_m c) = OHDone k m1' ->
  let S3 := after S2 (OHDone k m1') in
  b_bs (s_buf S3) = b_bs (s_buf S2) /\ b_pos (s_buf S3) = k + 1 /\
  SC.h_pos c <= k /\ k < SC.blen (SC.hbuf c) /\
  Zlength (b_bs (s_buf S2)) = SC.blen (SC.hbuf c) /\
  skipn (Z.to_nat (k + 1)) (bytes (b_bs (s_buf S2))) = skipn (Z.to_nat (k + 1)) (SC.hbuf c).
Proof.
  intros R D S3. pose proof (hr_p _ _ R) as Hp.
  pose proof (SC.run_trk (SC.hbuf c) (skipn (Z.to_nat (SC.h_pos c)) (SC.hbuf c)) (SC.h_p0 c) (SC.h_pos c) (SC.h_m c)
                ltac:(lia) (hr_trk _ _ R)) as T.
  unfold parse in D. rewrite D in T. rewrite length_skipn in T. unfold SC.blen in Hp |- *.
  split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
  split; [exact (hr_len _ _ R)|].
  apply (skipn_mono (SC.h_p0 c)); [lia|exact (hr_bytes _ _ R)].
Qed.
