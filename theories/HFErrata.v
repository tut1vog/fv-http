(** RFC 9110 correction witnesses. These exercise the same readers,
    dispatch and redirect relation used by the endpoint layer. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Range HFContext HFStatus HFProcessing
  HFUri HFAuthority HFAccept HFMedia HFNegotiate HFRepr.
Import ListNotations String.StringSyntax.

Theorem identity_kinds (id : refid) :
  (exists ip, id = IpId ip) \/ (exists h, id = DnsId h).
Proof. destruct id; [left|right]; eauto. Qed.

Theorem permanent lv resolve q v q' :
  Follows lv 308 resolve q v q' -> req_method q' = req_method q.
Proof. intros H. eapply follow_keeps_method; [exact H|lia|lia|lia]. Qed.

Example accept_level : weight_in rfc_accept (B "text/html;level=3") = Some 300.
Proof. vm_compute. reflexivity. Qed.

Theorem skip_ows prefix rest :
  forallb is_sp_htab prefix = true -> ltrim (prefix ++ rest) = ltrim rest.
Proof.
  induction prefix as [|h xs IH]; [reflexivity|].
  cbn. destruct (is_sp_htab h); [exact IH|discriminate].
Qed.

Theorem extension_ows x v u pad s :
  parse_ranges v = ROther -> split_first x3d v = Some (u,pad ++ s) ->
  forallb is_sp_htab pad = true ->
  read1 x v = match x_other x (lower u) (ltrim s) with
              | UUnknown => RdUnknown | UInvalid => RdInvalid | UUnsupported => RdOther end.
Proof. intros R E W. unfold read1. rewrite R,E,skip_ows by assumption. reflexivity. Qed.

Example byte_ranges_ows :
  parse_ranges (B "bytes=" ++ [x20;x09] ++ B "0-9, 45-54, -10") =
    RBytes [SInt 0 (Some 9); SInt 45 (Some 54); SSuffix 10].
Proof. vm_compute. reflexivity. Qed.

Example independent_dimensions :
  let p := wishes_of [(B "Accept-Encoding", B "gzip"); (B "Accept-Charset", B "utf-8")] in
  (ws_charset p,ws_coding p) = (Some [(B "utf-8",1000)],Some [(B "gzip",1000)]).
Proof. vm_compute. reflexivity. Qed.

Theorem reset_no_content m : ~HasContent m 205.
Proof. intros [_ N]. contradiction. Qed.

(** The point of this test is to guard the published QPACK index
    assignment. Held EID 7277 cannot change existing code points. *)
From FvHttp Require Import QpackStatic HFTranslateTarget.
Example unchanged_indices :
  option_map snd (nth_error qpack_static 73) = Some (B "FALSE") /\
  option_map snd (nth_error qpack_static 74) = Some (B "TRUE").
Proof. vm_compute. split; reflexivity. Qed.
Example options_query :
  path_for (B "OPTIONS") (parse_ref (B "https://example.org?item")) = B "/?item".
Proof. vm_compute. reflexivity. Qed.

From FvHttp Require Import Abnf Grammar HFTargetUri.
Example hex_casing :
  matchb chunk_size (B "aBcDeF") = true /\ matchb chunk_size (B "G") = false.
Proof. vm_compute. split; reflexivity. Qed.
Example obs_boundaries :
  map (fun b => matchb obs_text [b]) [x7f;x80;xff] = [false;true;true].
Proof. vm_compute. reflexivity. Qed.
Theorem absolute_priority cx q :
  form_of (req_method q) (req_target q) = FAbsolute ->
  target_of cx q = Some (parse_ref (req_target q)).
Proof. intros H. unfold target_of. now rewrite H. Qed.
Example missing_host : host_ok 1 [] = false.
Proof. reflexivity. Qed.
