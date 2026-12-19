(** What the proof of [h1_chunk_size_line] says in terms of the RFC grammar.

    [body_line] (Verif_line.v) gives every call of the C function the
    postcondition [line_post (chunk_line (tobs l)) r vr vc].  With fv-http's
    [chunk_line_fwd] / [chunk_line_back] (HapChunked.v) this reads: the C code
    returns 1 exactly when its input starts with a chunk-size line of the
    spec relation [CLine] (RFC 9112 chunk-size and chunk-ext, CRLF, size
    below 2^52), and then reports that line's size and where it ends. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Verif.Specs.
Require FvHttp.Bytes FvHttp.HapChunked.
Import FvHttp.HapChunked.

Theorem c_line_ok x r vr vc : line_post (chunk_line x) r vr vc -> r = 1 ->
  exists hs ext z, CLine x hs ext z /\
    vc = Vlong (Int64.repr (Z.of_N (N.of_nat (FvHttp.Bytes.hex_value hs)))) /\
    vr = Vlong (Int64.repr (- Zlength z)).
Proof.
  intros H ->. unfold line_post in H.
  destruct (chunk_line x) as [n z| |] eqn:E; [|lia|lia].
  destruct H as (_ & Hr & Hc). destruct (chunk_line_back _ _ _ E) as (hs & ext & Hl & ->).
  exists hs, ext, z. auto.
Qed.

Theorem c_line_complete x hs ext z r vr vc : CLine x hs ext z -> line_post (chunk_line x) r vr vc ->
  r = 1 /\ vc = Vlong (Int64.repr (Z.of_N (N.of_nat (FvHttp.Bytes.hex_value hs)))) /\
  vr = Vlong (Int64.repr (- Zlength z)).
Proof. intros Hl H. rewrite (chunk_line_fwd _ _ _ _ Hl) in H. simpl in H. tauto. Qed.
