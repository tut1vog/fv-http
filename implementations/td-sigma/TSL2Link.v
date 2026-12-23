(** * TD-Σ v0.6 (TD-L2-I): the CL.0 front end, from nginx's C contract

    [TSL2] states the CL.0 explanation on the request nginx forwards,
    [TSL2.kw], a model of nginx written by hand from its source
    ([Pair.ngx_fwd]).  This file puts the bytes nginx's C code assembles
    in its place, for the one input of the explanation:

    - [kin]: the input of [ngx_http_proxy_create_request] for Kettle's
      payload: request line and header lines as [ngx_req] reads them, the
      header lines stored as [BridgeProxyRequest.c_hdr] says, the default
      configuration with [proxy_pass http://backend], the content read in
      full (its length 31, not chunked) in one body buffer;
    - [kin_bytes]: the buffers of that assembly ([SpecUpstream.bufs],
      which [Verif_pcr_writer.body_pcr_writer] proves the C code leaves at
      [u->request_bufs]) hold the bytes of [TSL2.kw] with "name: value"
      field lines;
    - [cl0_c]: so a back end with the body deviation [d] reads, from what
      nginx's C code assembles, the POST without content and then the
      payload's prefix as a request exactly when [d] skips this request's
      content, and the POST with its content otherwise.

    What this needs and does not prove: that nginx's own reader gives
    this input (here [ngx_req], the hand model of the reader; the IV
    reader theorems are about the bytes it consumes, not about its stored
    header lines); that the C code is called with it and returns NGX_OK
    (the contract is partial correctness); that the buffers are sent
    (MI3-P1, [SpecUpstream.Sends]); and that the transport keeps the bytes
    and their order.  Each is a premise of [docs/td-sigma-v0.6.md]. *)

From Stdlib Require Import List ZArith Lia.
From Stdlib Require String.
From NginxFV Require SpecProxyRequest SpecUpstream.
From FvHttp Require Import Bytes Spec NgxReq ReqFwd ReqFwdDev Pair ReqFwdSp Kettle BodyDev TSL2.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Module S := SpecProxyRequest.
Module U := SpecUpstream.

(** As [ReqLineStep.zs] and [BridgeProxyRequest.c_hdr]. *)
Definition zb (b : byte) : Z := Z.of_nat (Byte.to_nat b).
Definition zs (s : bytes) : list Z := map zb s.
Definition c_hdr (f : field) : S.hdr := S.Hdr (zs (fst f)) (zs (snd f)) (zs (lower (fst f))).

Definition kin : U.input :=
  match ngx_req lim0 w_cl with
  | NAccept m t _ fs b _ _ =>
      U.Input (S.proxy_vf 0 1 (Z.of_nat (length b)) false) S.default_hidden
        (zs m) (zs t) (zs ph) (S.default_entries 0 1) (map c_hdr fs) [zs b]
  | _ => U.Input (fun _ => None) [] [] [] [] [] [] []
  end.

Theorem kin_bytes : concat (U.bufs kin) = zs (qstream_sp [kw]).
Proof. vm_compute. reflexivity. Qed.

Theorem cl0_c d : exists x, concat (U.bufs kin) = zs x /\
  be_stream (be_xspec d strict) 3 x = if bd_skip d (s2b "POST") (s2b "/x") then two else one.
Proof. exists (qstream_sp [kw]). split; [exact kin_bytes|apply cl0_iff_skip_sp]. Qed.

(** ** The conditions together (TDL2-F02)

    One model-level witness of all the conditions of the explanation at
    once: the front end's input [kin] and the bytes it assembles
    (C-INPUT, C-FRONT), the payload (C-PAYLOAD), one connection whose
    bytes are those of one complete attempt, so that MI3-P1 holds of it
    (C-CONN), and a back end that skips this request's content (C-BACK,
    here [cl0_all]); and on it the observation the claim speaks of.
    This is satisfiability in the model: it is not a run of nginx's C
    code, which the partial-correctness contract does not give. *)

Definition asm1 : U.asms := fun q => match q with O => Some (U.bufs kin) | _ => None end.

Theorem joint_model :
  U.Made asm1 /\ U.Sends asm1 (concat (U.bufs kin)) [(O, concat (U.bufs kin))] /\
  bd_skip cl0_all (s2b "POST") (s2b "/x") = true /\
  concat (U.bufs kin) = zs (qstream_sp [kw]) /\
  be_stream (be_xspec cl0_all strict) 3 (qstream_sp [kw]) = two.
Proof.
  split; [|split; [|split; [reflexivity|split; [exact kin_bytes|]]]].
  - intros [|q] b E; [|discriminate E]. injection E as <-. exists kin. constructor.
  - constructor.
    + reflexivity.
    + constructor; [|constructor]. exists []. exists (U.bufs kin). split; [reflexivity|]. cbn. rewrite app_nil_r. reflexivity.
    + intros l t l' E N. exfalso. apply (f_equal (@length _)) in E.
      rewrite length_app in E. cbn [length] in E. destruct l'; [contradiction|]. cbn [length] in E. lia.
  - rewrite (cl0_iff_skip_sp cl0_all). reflexivity.
Qed.
