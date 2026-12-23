(** * The C facts in the terms of the candidate (adapter, not semantics)

    The only file of these proofs that loads fv-http.  [body_line] and
    [body_clen] state the C functions against [model/]; here their
    postconditions are read through [bridge/HapCandFns.v].

    [c_line_ok], [c_line_complete]: with [chunk_line_fwd] /
    [chunk_line_back] (HapChunked.v) the C code returns 1 exactly when its
    input starts with a chunk-size line of the spec relation [CLine] (RFC
    9112 chunk-size and chunk-ext, CRLF, size below 2^52), and then
    reports that line's size and where it ends.

    [c_ext_cand], [c_clen_cand]: the extension scanner and the
    Content-Length parser give the results of [HapChunked.escan] and
    [HapHeaders.cl_parse]. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Verif.Specs.
Require FvHap.Verif.Verif_clen.
Require FvHttp.Bytes FvHttp.HapHeaders FvHttp.HapChunked.
Require HapFV.HapClen FvHapBridge.HapCandFns.
Import FvHttp.HapChunked FvHapBridge.HapCandFns.

Theorem c_line_ok x r vr vc : line_post (Zlength x) (HapFV.HapChunk.size_line x) r vr vc -> r = 1 ->
  exists hs ext z, CLine x hs ext z /\
    vc = Vlong (Int64.repr (Z.of_N (N.of_nat (FvHttp.Bytes.hex_value hs)))) /\
    vr = Vlong (Int64.repr (- Zlength z)).
Proof.
  intros H ->. rewrite size_line_cand in H. unfold line_post in H.
  destruct (chunk_line x) as [n z| |] eqn:E; cbn in H; [|lia|lia].
  destruct H as (_ & Hr & Hc). destruct (chunk_line_back _ _ _ E) as (hs & ext & Hl & ->).
  exists hs, ext, z. auto.
Qed.

Theorem c_line_complete x hs ext z r vr vc : CLine x hs ext z -> line_post (Zlength x) (HapFV.HapChunk.size_line x) r vr vc ->
  r = 1 /\ vc = Vlong (Int64.repr (Z.of_N (N.of_nat (FvHttp.Bytes.hex_value hs)))) /\
  vr = Vlong (Int64.repr (- Zlength z)).
Proof. intros Hl H. rewrite size_line_cand, (chunk_line_fwd _ _ _ _ Hl) in H. simpl in H. tauto. Qed.

Theorem c_ext_cand x r : ext_ret (HapFV.HapChunk.xscan (HapFV.HapChunk.XTop false) x) r ->
  match escan (ETop false) x with
  | ExCR z => r = - (Zlength z + 1)
  | ExMore => r = 0
  | ExErr => 0 < r
  end.
Proof. rewrite (xscan_cand (HapFV.HapChunk.XTop false)). cbn [xsst_cand]. destruct (escan (ETop false) x); exact (fun H => H). Qed.

Theorem c_clen_cand nf prev cs p r v' b' :
  (prev = None <-> nf = 0) ->
  FvHap.Verif.Verif_clen.clen_post nf cs p r v' b' ->
  match FvHttp.HapHeaders.cl_parse prev (FvHap.Verif.Verif_clen.tobs cs) with
  | None => r = -1
  | Some (cl, w, idx) =>
      r = (if idx then 1 else 0) /\ b' = Vlong (Int64.repr (Z.of_N cl)) /\
      exists off, 0 <= off /\ off + Zlength w <= Zlength cs /\
        FvHap.Verif.Verif_clen.tobs (sublist off (off + Zlength w) cs) = w /\
        v' = (offset_val off p, Vlong (Int64.repr (Zlength w)))
  end.
Proof.
  intros Hp H. unfold FvHap.Verif.Verif_clen.clen_post in H. rewrite clen_call_cand.
  replace (match prev with None => false | Some _ => true end) with (negb (nf =? 0)).
  - destruct (HapFV.HapClen.clen_call _ _) as [[cl w]|]; exact H.
  - destruct prev; destruct (Z.eqb_spec nf 0) as [En|En]; try reflexivity.
    + destruct Hp as [_ Hp]. discriminate (Hp En).
    + destruct Hp as [Hp _]. contradiction (En (Hp eq_refl)).
Qed.
