(** * The functions of the implementation semantics are the candidate's

    Adapter, not semantics: [model/] says what HAProxy 3.5.0's
    [h1_parse_chunk_size] line and [http_parse_cont_len_header] compute,
    without fv-http; [HapChunked] and [HapHeaders] are the models that the
    reference side uses.  Here the two are the same functions:

    - byte classes ([hc_tok_cand], [hc_spht_cand], [hc_lws_cand],
      [hc_hexv_cand]);
    - [xscan_cand], [size_line_cand]: the chunk-size line;
    - [clen_call_cand]: [cl_parse], whose loops carry fuel. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Grammar HapReqLine HapHeaders HapChunked.
From HapFV Require HapOct HapClen HapChunk.
Import HapOct HapClen HapChunk ListNotations.

(** ** Classes *)

Lemma hc_tok_cand b : hc_tok b = hap_tok b. Proof. destruct b; reflexivity. Qed.
Lemma hc_spht_cand b : hc_spht b = hap_spht b. Proof. destruct b; reflexivity. Qed.
Lemma hc_lws_cand b : hc_lws b = hap_lws b. Proof. destruct b; reflexivity. Qed.
Lemma hc_ctl_cand b : hc_ctl b = hap_ctl b. Proof. destruct b; reflexivity. Qed.
Lemma hc_dig_cand b : hc_dig b = is_dig b. Proof. destruct b; reflexivity. Qed.
Lemma hc_dval_cand b : hc_dval b = dval b. Proof. destruct b; reflexivity. Qed.
Lemma hc_hexv_cand b : hc_hexv b = hexval b. Proof. destruct b; reflexivity. Qed.
Lemma xq_ok_cand b : xq_ok b = q_ok b. Proof. destruct b; reflexivity. Qed.

(** ** The chunk-size line *)

Definition xsst_cand (s : xsst) : est :=
  match s with
  | XTop b => ETop b | XSemi => ESemi | XName => EName | XNameB => ENameB
  | XEq => EEq | XVal => EVal | XQuo b => EQuo b
  end.
Definition xsres_cand (r : exres) : xsres := match r with ExCR z => XCR z | ExErr => XErr | ExMore => XMore end.
Definition size_cand (r : lnres) : sizeres := match r with LnOk n z => SzLine n z | LnErr => SzBad | LnMore => SzWait end.
Definition digs_cand (r : szres) : digres := match r with SzOk n z => DgOk n z | SzErr => DgErr | SzMore => DgMore end.

Lemma xsstep_cand s b : option_map xsst_cand (xsstep s b) = estep (xsst_cand s) b.
Proof. destruct s as [[|]| | | | | |[|]]; destruct b; reflexivity. Qed.

Lemma xacc_cand s : xacc s = eacc (xsst_cand s).
Proof. destruct s as [[|]| | | | | |[|]]; reflexivity. Qed.

Lemma xscan_cand s x : xscan s x = xsres_cand (escan (xsst_cand s) x).
Proof.
  revert s. induction x as [|b x IH]; intros s; [reflexivity|]. cbn [xscan escan].
  change (oct_eqb b oCR) with (byte_eqb b CR). rewrite xacc_cand, <- xsstep_cand.
  destruct (byte_eqb b CR); [destruct (eacc _); reflexivity|].
  destruct (xsstep s b); [apply IH|reflexivity].
Qed.

Lemma digs_eq_cand acc x : digs acc x = digs_cand (hsize acc x).
Proof.
  revert acc. induction x as [|c x IH]; intros acc; [reflexivity|]. cbn [digs hsize]. rewrite hc_hexv_cand.
  destruct (hexval c); [|reflexivity]. change size_max with chunk_max. cbv zeta.
  destruct (_ <=? _)%N; [reflexivity|apply IH].
Qed.

Theorem size_line_cand x : size_line x = size_cand (chunk_line x).
Proof.
  unfold size_line, chunk_line. destruct x as [|c x]; [reflexivity|]. rewrite hc_hexv_cand, digs_eq_cand.
  unfold hexval at 1. destruct (is_hexdig c); [|reflexivity].
  destruct (hsize 0 (c :: x)) as [n y| |]; cbn [digs_cand]; [|reflexivity|reflexivity].
  rewrite xscan_cand. cbn [xsst_cand]. destruct (escan (ETop false) y) as [[|d z]| |]; try reflexivity.
  cbn [xsres_cand]. change (oct_eqb d oLF) with (byte_eqb d LF). destruct (byte_eqb d LF); reflexivity.
Qed.

(** ** Content-Length *)

Lemma clen_word_cand f first cl w x : length x < f -> cl_digits f first cl w x = clen_word first cl w x.
Proof.
  revert f first cl w. induction x as [|c x IH]; intros f first cl w Hf; destruct f as [|f]; try (cbn in Hf; lia); [reflexivity|].
  cbn [cl_digits clen_word]. rewrite <- hc_dig_cand, <- hc_dval_cand. unfold rej_cl_lead_zero. rewrite andb_true_r.
  change ullong_max with ull_max.
  destruct (hc_dig c); [|reflexivity]. destruct (_ && _); [reflexivity|]. destruct (_ <? _)%N; [reflexivity|].
  destruct (_ <? _)%N; [reflexivity|]. apply IH. cbn in Hf. lia.
Qed.

Lemma clen_tail_cand x : cl_tail x = clen_tail x.
Proof. induction x as [|c x IH]; [reflexivity|]. cbn [cl_tail clen_tail]. rewrite <- hc_lws_cand, IH. reflexivity. Qed.

Lemma cl_loop_again f b x : cl_loop f (Some b) x = None.
Proof.
  revert b x. induction f as [|f IH]; intros b x; [reflexivity|]. destruct x as [|c x]; [reflexivity|]. cbn [cl_loop].
  destruct (hap_lws c); [apply IH|]. destruct (cl_digits _ _ _ _ _) as [[[cl w] r]|]; [|reflexivity].
  destruct (cl_tail r) as [[more r']|]; [|reflexivity]. unfold rej_cl_dup. rewrite orb_true_r. reflexivity.
Qed.

Lemma clen_scan_cand f x : length x < f -> cl_loop f None x = clen_scan x.
Proof.
  revert f. induction x as [|c x IH]; intros f Hf; destruct f as [|f]; try (cbn in Hf; lia); [reflexivity|].
  cbn [cl_loop clen_scan]. rewrite <- hc_lws_cand. destruct (hc_lws c); [apply IH; cbn in Hf; lia|].
  rewrite clen_word_cand by (cbn; lia). destruct (clen_word true 0 [] (c :: x)) as [[[cl w] r]|]; [|reflexivity].
  rewrite clen_tail_cand. destruct (clen_tail r) as [[[|] r']|]; [|reflexivity|reflexivity]. apply cl_loop_again.
Qed.

(** [cl_parse] with [prev] is a call with [not_first] set by [prev]; the
    return value is 1 whenever it is not -1. *)
Theorem clen_call_cand prev v :
  cl_parse prev v = match clen_call (match prev with None => false | Some _ => true end) v with
                    | None => None
                    | Some (cl, w) => Some (cl, w, true)
                    end.
Proof.
  unfold cl_parse, clen_call. destruct prev as [b|]; [rewrite cl_loop_again; reflexivity|].
  rewrite clen_scan_cand by lia. destruct (clen_scan v) as [[]|]; reflexivity.
Qed.
