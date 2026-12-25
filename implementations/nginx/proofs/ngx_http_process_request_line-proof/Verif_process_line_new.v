(** * IV228: the parser's fields of a new request give the loop's invariant

    [Verif_process_line_hand.line_inv_init] has a premise on the parser's
    fields of [*r]: they are those of [fresh].  Here that premise is
    replaced by the record of a new request,
    [SpecRequestInit.new_request], which the unit
    ngx_http_create_request-proof proves of every request that the C
    function returns ([CreateRun.init_model]).  The two units have their
    own struct definitions, so the record is what they share.

    - [LineInit i P]: the fields [P] hold what the record [i] says;
    - [fresh_fields]: at [new_request] they are the fields of [fresh];
    - [line_inv_new]: hence [line_inv] at the start of a request, at any
      offset [p0].  What is left to assume is about the buffer, the
      connection and the event, not about the parser's fields;
    - [AtEntry x S]: the state [S] holds what the record [x] says of the
      buffer when keepalive has returned ([SpecNextBuf.nextbuf], proved in
      the same way: [NextBuf.buf_model]);
    - [line_inv_next] (IV253, IV254): hence [line_inv] on the bytes of that
      buffer at the offset where the request before ended.  Left to assume
      are [AtEntry] itself, which is that both units see one memory, and
      the flags and the pointer to a server that [en_*] lists. *)

From Stdlib Require Import String.
Require Import VST.floyd.proofauto.
Require Import NginxFV.ngx_http_process_request_line.
Require Import NginxFV.VerifLib.
Require Import NginxFV.SpecRequestLine.
Require Import NginxFV.SpecProcessLine.
Require Import NginxFV.Verif_process_line_defs.
Require Import NginxFV.Verif_process_line_hand.
From NginxFV Require SpecRequestInit SpecNextBuf.

Module SI := NginxFV.SpecRequestInit.
Module SN := NginxFV.SpecNextBuf.
Local Open Scope Z_scope.

(** A pointer that the record does not name is NULL. *)
Definition ptr_ok (i : SI.req_init) (f : string) (v : val) : Prop := ~ In f (SI.ri_set i) -> v = nullval.

Record LineInit (i : SI.req_init) (P : pf) : Prop := mkLineInit {
  li_method : p_method P = vl (SI.ri_method i);
  li_ver : p_ver P = vl (SI.ri_version i);
  li_state : p_state P = vl (SI.ri_state i);
  li_cx : p_cx P = vi (SI.ri_complex i);
  li_qu : p_qu P = vi (SI.ri_quoted i);
  li_pl : p_pl P = vi (SI.ri_plus i);
  li_em : p_em P = vi (SI.ri_empty i);
  li_minor : p_minor P = vi (SI.ri_minor i);
  li_major : p_major P = vi (SI.ri_major i);
  li_hp : ptr_ok i "http_protocol.data" (p_hp P);
  li_us : ptr_ok i "uri_start" (p_us P);
  li_ue : ptr_ok i "uri_end" (p_ue P);
  li_ux : ptr_ok i "uri_ext" (p_ux P);
  li_as : ptr_ok i "args_start" (p_as P);
  li_rs : ptr_ok i "request_start" (p_rs P);
  li_re : ptr_ok i "request_end" (p_re P);
  li_me : ptr_ok i "method_end" (p_me P);
  li_ss : ptr_ok i "schema_start" (p_ss P);
  li_se : ptr_ok i "schema_end" (p_se P);
  li_hs : ptr_ok i "host_start" (p_hs P);
  li_he : ptr_ok i "host_end" (p_he P) }.

Lemma fresh_fields P b : LineInit SI.new_request P -> P = pf_rep P b (vl 0) (p_ver P) fresh.
Proof.
  intros [M V St C1 C2 C3 C4 Mi Ma P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12].
  unfold ptr_ok in *. cbn [SI.ri_set SI.new_request In] in *.
  specialize (P1 (fun x => x)). specialize (P2 (fun x => x)). specialize (P3 (fun x => x)). specialize (P4 (fun x => x)).
  specialize (P5 (fun x => x)). specialize (P6 (fun x => x)). specialize (P7 (fun x => x)). specialize (P8 (fun x => x)).
  specialize (P9 (fun x => x)). specialize (P10 (fun x => x)). specialize (P11 (fun x => x)). specialize (P12 (fun x => x)).
  destruct P. cbn in *. subst. reflexivity.
Qed.

Theorem line_inv_new S s p0 :
  LineInit SI.new_request (x_P S) ->
  pre_buffer S -> 0 < x_cap S -> Zlength s = q_last (x_q S) ->
  sublist 0 (Zlength s) (q_cts (x_q S)) = map Vubyte s -> q_pos (x_q S) = p0 ->
  flag (q_err (x_q S)) -> flag (q_rdy (x_q S)) -> flag (q_ts (x_q S)) ->
  (exists sl sd, l_srv (x_L S) = (vl sl, sd)) ->
  line_inv S s p0 PNull fresh (x_P S).
Proof.
  intros LI Pb Hc Hl Hs Hp F1 F2 F3 Hv.
  apply line_inv_init; try assumption.
  - exact (fresh_fields (x_P S) (x_st S) LI).
  - exact (li_cx _ _ LI).
  - exact (li_qu _ _ LI).
  - exact (li_pl _ _ LI).
  - exact (li_em _ _ LI).
Qed.

(** What the buffer, the connection and the event of [S] are at the entry. *)
Record AtEntry (x : SN.nextbuf) (S : xs) : Prop := mkAtEntry {
  en_cap : x_cap S = SN.nb_cap x;
  en_pos : q_pos (x_q S) = Z.of_nat (SN.SH.hd_used (SN.nb_hand x));
  en_last : q_last (x_q S) = Zlength (SN.SH.hd_before (SN.nb_hand x));
  en_len : Zlength (q_cts (x_q S)) = x_cap S;
  en_cts : sublist 0 (q_last (x_q S)) (q_cts (x_q S)) = map (fun z => Vint (Int.repr z)) (SN.SH.hd_before (SN.nb_hand x));
  en_byte : Forall (fun z => 0 <= z <= Byte.max_unsigned) (SN.SH.hd_before (SN.nb_hand x));
  en_init : LineInit (SN.SH.hd_init (SN.nb_hand x)) (x_P S);
  en_max : x_cap S <= Int64.max_signed;
  en_err : flag (q_err (x_q S));
  en_rdy : flag (q_rdy (x_q S));
  en_ts : flag (q_ts (x_q S));
  en_srv : exists sl sd, l_srv (x_L S) = (vl sl, sd) }.

Theorem line_inv_next x S :
  SN.nextbuf_ok x -> AtEntry x S ->
  exists s, bytes s = SN.SH.hd_before (SN.nb_hand x) /\
    skipn (SN.SH.hd_used (SN.nb_hand x)) (bytes s) = SN.SH.hd_next (SN.nb_hand x) /\
    line_inv S s (Z.of_nat (SN.SH.hd_used (SN.nb_hand x))) PNull fresh (x_P S).
Proof.
  intros [[Hn Hi] [Hu Hc]] [E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12].
  set (w := SN.SH.hd_before (SN.nb_hand x)) in *. rewrite Hi in E7.
  assert (Eb : bytes (map Byte.repr w) = w).
  { unfold bytes. rewrite map_map. transitivity (map (fun z : Z => z) w); [|apply map_id].
    apply map_ext_in. intros z Iz. apply Byte.unsigned_repr. exact (proj1 (Forall_forall _ _) E6 z Iz). }
  exists (map Byte.repr w). split; [exact Eb|]. split; [rewrite Eb, Hn; reflexivity|].
  rewrite Zlength_correct in E3.
  apply line_inv_new; try assumption.
  - unfold pre_buffer. cbv zeta. rewrite E2, E3. repeat split; lia.
  - lia.
  - rewrite Zlength_map, Zlength_correct. symmetry. exact E3.
  - rewrite Zlength_map, Zlength_correct, <- E3, E5, map_map. apply map_ext_in. intros z Iz.
    unfold Vubyte. rewrite Byte.unsigned_repr by exact (proj1 (Forall_forall _ _) E6 z Iz). reflexivity.
Qed.
