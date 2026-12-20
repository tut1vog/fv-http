(** * ES-VI-E3-B, part 1: HTTP/1.1 response → HTTP/2 response (ES311–ES317, INV202–INV207)

    The proxy has routed an HTTP/1.1 response to its HTTP/2 stream
    ([ESXRoute]).  This file says what it sends there, as a function of
    the HTTP/1.1 response and of the method of the original request, and
    what of the response is kept.

    - ES311 [cv_info], [cv_final], [cv_seq]: the conversion.  It reuses
      the response translation of [DowngradeAgree] ([up_fields],
      [status3]): connection-specific fields, the fields [Connection]
      names, [Transfer-Encoding] and [Content-Length] are dropped, names
      are lowercased.  It is partial: 101, a 2xx to CONNECT, a status
      outside 100–999 and fields the HTTP/2 profile rejects have no
      translation (the proxy must answer otherwise).
    - [RespPreserved]: the preservation relation, stated without the
      conversion: status codes, the kept fields (every one, lowercased,
      in order, nothing added), the body, the trailers, the method
      context, interim versus final.  What may change: the
      representation (status line → [:status]), the case of names, the
      dropped fields, and the body of a response that has no content
      ([NormBody]).
    - ES317 [cv_frames]: the canonical framing ([ESMsgFrame.canon]) of a
      converted message; [realize] shows the client reassembles exactly
      the converted message, and reframing changes nothing. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require Spec Response Downgrade H2Msg H2Resp DowngradeAgree.
From FvHttp Require Import ESFrame ESMsg ESMsgFrame.
Import ListNotations.

(** ** ES311: the conversion *)

Definition rsc (r : Response.response) : nat := Response.rsp_status r.
Definition ropts (r : Response.response) : list bytes := Spec.conn_options (Response.rsp_fields r).
Definition cvf (r : Response.response) (fs : list field) : list field := DowngradeAgree.up_fields (ropts r) fs.
Definition cvh (r : Response.response) : list field := (status_name, DowngradeAgree.status3 (rsc r)) :: cvf r (Response.rsp_fields r).

(** The body sent: none for a response that has no content by status or
    because the request was HEAD (RFC 9110 §6.4.1, RFC 9113 §8.1.1). *)
Definition nobody (m : bytes) (c : nat) : bool := H2Resp.no_content_status c || H2Resp.is_head m.
Definition cvb (m : bytes) (r : Response.response) : bytes := if nobody m (rsc r) then [] else Response.rsp_body r.

Definition st_ok (c : nat) : bool := Nat.leb 100 c && Nat.leb c 999.

(** An interim (1xx other than 101) HTTP/1.1 response: one field block. *)
Definition cv_info (p : H2Msg.mprofile) (r : Response.response) : option (list field) :=
  if H2Resp.informational (rsc r) && negb (Nat.eqb (rsc r) 101) && H2Msg.field_checks p (cvf r (Response.rsp_fields r))
  then Some (cvh r) else None.

(** A final HTTP/1.1 response answering method [m]. *)
Definition cv_final (p : H2Msg.mprofile) (m : bytes) (r : Response.response) : option xmsg :=
  if st_ok (rsc r) && negb (H2Resp.informational (rsc r)) && negb (H2Resp.connect_tunnel m (rsc r))
     && H2Msg.field_checks p (cvf r (Response.rsp_fields r)) && H2Msg.field_checks p (cvf r (Response.rsp_trailers r))
  then Some (mkXM [] (cvh r) (cvb m r) (cvf r (Response.rsp_trailers r))) else None.

Fixpoint cv_infos (p : H2Msg.mprofile) (ins : list Response.response) : option (list (list field)) :=
  match ins with
  | [] => Some []
  | i :: ins' => match cv_info p i, cv_infos p ins' with Some a, Some l => Some (a :: l) | _, _ => None end
  end.

(** ES316: the whole answer of one stream: interim responses, then the
    final one. *)
Definition cv_seq (p : H2Msg.mprofile) (m : bytes) (ins : list Response.response) (r : Response.response) : option xmsg :=
  match cv_infos p ins, cv_final p m r with
  | Some l, Some x => Some (mkXM l (mhead x) (mbody x) (mtrail x))
  | _, _ => None
  end.

(** ** The preservation relation *)

(** ES313: the kept fields of [fs]: those the translation does not drop,
    in order, with lowercased names.  Stated by membership. *)
Definition Kept (opts : list bytes) (fs out : list field) : Prop :=
  (forall f, In f out <-> exists n v, In (n, v) fs /\ DowngradeAgree.up_drop opts n = false /\ f = (lower n, v)) /\
  length out = length (filter (fun f => negb (DowngradeAgree.up_drop opts (fst f))) fs) /\
  Forall (fun f => H2Msg.field_allowed f = true) out /\ filter is_cl out = [].

(** ES314: the body: unchanged, or empty for a response without content. *)
Definition NormBody (m : bytes) (c : nat) (b b' : bytes) : Prop :=
  ((NoContentStatus c \/ m = H2Resp.head_method) -> b' = []) /\
  (~ (NoContentStatus c \/ m = H2Resp.head_method) -> b' = b).

(** One converted field block: the status, then the kept fields. *)
Definition BlockOf (r : Response.response) (fs : list field) : Prop :=
  exists s rest, StatusSec fs s rest /\ StatusVal s (rsc r) /\ Kept (ropts r) (Response.rsp_fields r) rest.

Record RespPreserved (m : bytes) (ins : list Response.response) (r : Response.response) (x : xmsg) : Prop := {
  (** ES312, ES316: interim responses stay interim, in order, with their codes. *)
  rp_info : Forall2 (fun i fs => Info (rsc i) /\ rsc i <> 101 /\ BlockOf i fs) ins (minfo x);
  (** ES312: the final status is the HTTP/1.1 status, and it is final. *)
  rp_final : ~ Info (rsc r) /\ BlockOf r (mhead x);
  (** ES314 *)
  rp_body : NormBody m (rsc r) (Response.rsp_body r) (mbody x);
  rp_trail : Kept (ropts r) (Response.rsp_trailers r) (mtrail x);
  (** ES315: the method context: no 101, no tunnel. *)
  rp_meth : rsc r <> 101 /\ ~ (m = H2Resp.connect_m /\ Succ (rsc r)) }.

(** ** Facts on the translation of fields *)

Lemma lower_low n : lower n = H2Msg.lower n.
Proof. reflexivity. Qed.

Lemma up_fields_in opts fs f :
  In f (DowngradeAgree.up_fields opts fs) <-> exists n v, In (n, v) fs /\ DowngradeAgree.up_drop opts n = false /\ f = (lower n, v).
Proof.
  unfold DowngradeAgree.up_fields. rewrite in_map_iff. split.
  - intros ((n & v) & <- & H). apply filter_In in H as (H & D). apply negb_true_iff in D. exists n, v. auto.
  - intros (n & v & H & D & ->). exists (n, v). split; [reflexivity|]. apply filter_In. split; [exact H|].
    cbn [fst]. rewrite D. reflexivity.
Qed.

Lemma kept_up opts fs : Kept opts fs (DowngradeAgree.up_fields opts fs).
Proof.
  split; [apply up_fields_in|]. split; [unfold DowngradeAgree.up_fields; apply length_map|]. split.
  - apply Forall_forall. intros f H. exact (DowngradeAgree.up_fields_allowed opts fs f H).
  - exact (DowngradeAgree.up_fields_no_cl opts fs).
Qed.

Lemma np_of p fs : H2Msg.field_checks p fs = true -> Forall np fs.
Proof. intros H. apply no_pseudo_iff. exact (DowngradeAgree.field_checks_no_pseudo p fs H). Qed.

Lemma block_of p r : 100 <= rsc r <= 999 -> H2Msg.field_checks p (cvf r (Response.rsp_fields r)) = true ->
  BlockOf r (cvh r) /\ StatusSec (cvh r) (DowngradeAgree.status3 (rsc r)) (cvf r (Response.rsp_fields r)) /\
  Forall (FieldOK p) (cvf r (Response.rsp_fields r)).
Proof.
  intros Hs F. assert (Ss : StatusSec (cvh r) (DowngradeAgree.status3 (rsc r)) (cvf r (Response.rsp_fields r)))
    by (split; [reflexivity|exact (np_of p _ F)]).
  split; [|split; [exact Ss|apply field_checks_iff; exact F]].
  exists (DowngradeAgree.status3 (rsc r)), (cvf r (Response.rsp_fields r)). split; [exact Ss|]. split.
  - apply status_code_iff. apply DowngradeAgree.status3_code. exact Hs.
  - apply kept_up.
Qed.

Lemma nobody_iff m c : nobody m c = true <-> (NoContentStatus c \/ m = H2Resp.head_method).
Proof. unfold nobody. rewrite orb_true_iff, no_content_status_iff, is_head_iff. reflexivity. Qed.

Lemma norm_cvb m r : NormBody m (rsc r) (Response.rsp_body r) (cvb m r).
Proof.
  unfold cvb. split; intros H; apply nobody_iff in H || (destruct (nobody m (rsc r)) eqn:E; [apply nobody_iff in E; contradiction|]);
    [rewrite H; reflexivity|reflexivity].
Qed.

(** ** INV202–INV206: the conversion preserves *)

Lemma cv_info_ok p r fs : cv_info p r = Some fs ->
  Info (rsc r) /\ rsc r <> 101 /\ BlockOf r fs /\ InterimOK p fs.
Proof.
  unfold cv_info. destruct (H2Resp.informational (rsc r)) eqn:I; [|discriminate].
  destruct (Nat.eqb (rsc r) 101) eqn:N; [discriminate|].
  destruct (H2Msg.field_checks p (cvf r (Response.rsp_fields r))) eqn:F; [|discriminate].
  intros H. injection H as <-. apply informational_iff in I. apply Nat.eqb_neq in N.
  destruct (block_of p r) as (B & Ss & Fo); [unfold Info in I; lia|exact F|].
  split; [exact I|]. split; [exact N|]. split; [exact B|].
  exists (DowngradeAgree.status3 (rsc r)), (rsc r), (cvf r (Response.rsp_fields r)).
  split; [exact Ss|]. split; [apply status_code_iff, DowngradeAgree.status3_code; unfold Info in I; lia|]. auto.
Qed.

Lemma cv_infos_ok p ins l : cv_infos p ins = Some l ->
  Forall2 (fun i fs => Info (rsc i) /\ rsc i <> 101 /\ BlockOf i fs) ins l /\ Forall (InterimOK p) l.
Proof.
  revert l. induction ins as [|i ins IH]; intros l H; cbn in H.
  - injection H as <-. split; constructor.
  - destruct (cv_info p i) as [a|] eqn:A; [|discriminate]. destruct (cv_infos p ins) as [l'|] eqn:L; [|discriminate].
    injection H as <-. destruct (cv_info_ok p i a A) as (I & N & B & Io). destruct (IH l' eq_refl) as (F2 & Fo).
    split; constructor; auto.
Qed.

Lemma cv_final_ok p m r x : cv_final p m r = Some x ->
  minfo x = [] /\ mhead x = cvh r /\ mbody x = cvb m r /\ mtrail x = cvf r (Response.rsp_trailers r) /\
  100 <= rsc r <= 999 /\ ~ Info (rsc r) /\ ~ (m = H2Resp.connect_m /\ Succ (rsc r)) /\
  H2Msg.field_checks p (cvf r (Response.rsp_fields r)) = true /\ H2Msg.field_checks p (cvf r (Response.rsp_trailers r)) = true.
Proof.
  unfold cv_final. destruct (st_ok (rsc r)) eqn:S; [|discriminate].
  destruct (H2Resp.informational (rsc r)) eqn:I; [discriminate|].
  destruct (H2Resp.connect_tunnel m (rsc r)) eqn:T; [discriminate|].
  destruct (H2Msg.field_checks p (cvf r (Response.rsp_fields r))) eqn:F; [|discriminate].
  destruct (H2Msg.field_checks p (cvf r (Response.rsp_trailers r))) eqn:Ft; [|discriminate].
  intros H. injection H as <-. cbn [minfo mhead mbody mtrail].
  unfold st_ok in S. apply andb_true_iff in S as (S1 & S2). apply Nat.leb_le in S1, S2.
  repeat (split; [reflexivity|]). split; [lia|]. split.
  - intros Hi. apply informational_iff in Hi. congruence.
  - split; [|split; reflexivity]. intros (-> & Hs). unfold H2Resp.connect_tunnel, H2Resp.successful in T.
    rewrite (proj2 (Bytes.bytes_eqb_eq H2Resp.connect_m H2Resp.connect_m) eq_refl) in T. unfold Succ in Hs.
    assert (A : Nat.leb 200 (rsc r) = true) by (apply Nat.leb_le; lia).
    assert (B : Nat.leb (rsc r) 299 = true) by (apply Nat.leb_le; lia). rewrite A, B in T. discriminate.
Qed.

(** ES311–ES316, INV202–INV206: the conversion satisfies the
    preservation relation. *)
Theorem cv_preserved p m ins r x : cv_seq p m ins r = Some x -> RespPreserved m ins r x.
Proof.
  unfold cv_seq. destruct (cv_infos p ins) as [l|] eqn:L; [|discriminate].
  destruct (cv_final p m r) as [x0|] eqn:Fx; [|discriminate]. intros H. injection H as <-.
  destruct (cv_infos_ok p ins l L) as (F2 & _).
  destruct (cv_final_ok p m r x0 Fx) as (_ & Eh & Eb & Et & Hs & Ni & Nt & Ff & _).
  constructor; cbn [minfo mhead mbody mtrail].
  - exact F2.
  - split; [exact Ni|]. rewrite Eh. exact (proj1 (block_of p r Hs Ff)).
  - rewrite Eb. apply norm_cvb.
  - rewrite Et. apply kept_up.
  - split; [|exact Nt]. intros E. apply Ni. unfold Info. lia.
Qed.

(** ES230's [RespValid] holds for the method of the original request:
    the HTTP/2 client accepts what the proxy sends. *)
Theorem cv_valid p m ins r x : cv_seq p m ins r = Some x -> RespValid p m x.
Proof.
  unfold cv_seq. destruct (cv_infos p ins) as [l|] eqn:L; [|discriminate].
  destruct (cv_final p m r) as [x0|] eqn:Fx; [|discriminate]. intros H. injection H as <-.
  destruct (cv_infos_ok p ins l L) as (_ & Io).
  destruct (cv_final_ok p m r x0 Fx) as (_ & Eh & Eb & Et & Hs & Ni & _ & Ff & Ft).
  destruct (block_of p r Hs Ff) as (_ & Ss & Fo).
  constructor; cbn [minfo mhead mbody mtrail]; [exact Io| |].
  - exists (DowngradeAgree.status3 (rsc r)), (rsc r), (cvf r (Response.rsp_fields r)). rewrite Eh.
    split; [exact Ss|]. split; [apply status_code_iff, DowngradeAgree.status3_code; exact Hs|].
    split; [exact Ni|]. split; [exact Fo|]. split.
    + intros _. left. exact (DowngradeAgree.up_fields_no_cl (ropts r) (Response.rsp_fields r)).
    + intros N. rewrite Eb. unfold cvb. apply nobody_iff in N. rewrite N. reflexivity.
  - rewrite Et. split; [exact (np_of p _ Ft)|apply field_checks_iff; exact Ft].
Qed.

(** INV202: the status code survives (ES312). *)
Corollary cv_status p m ins r x : cv_seq p m ins r = Some x -> final_code (mhead x) = Some (rsc r).
Proof.
  intros H. destruct (rp_final _ _ _ _ (cv_preserved p m ins r x H)) as (_ & s & rest & Ss & Sv & _).
  unfold final_code. rewrite (proj2 (status_sec_iff (mhead x) s rest) Ss). apply status_code_iff. exact Sv.
Qed.

(** ES315: HEAD and the no-content statuses send no body, whatever the
    HTTP/1.1 response carried, and Content-Length ins never forwarded. *)
Theorem cv_head p ins r x : cv_seq p H2Resp.head_method ins r = Some x -> mbody x = [] /\ filter is_cl (mhead x) = [].
Proof.
  intros H. pose proof (cv_preserved p _ ins r x H) as P. split.
  - apply (proj1 (rp_body _ _ _ _ P)). right. reflexivity.
  - unfold cv_seq in H. destruct (cv_infos p ins); [|discriminate]. destruct (cv_final p _ r) as [x0|] eqn:Fx; [|discriminate].
    injection H as <-. cbn [mhead]. destruct (cv_final_ok p _ r x0 Fx) as (_ & -> & _).
    exact (DowngradeAgree.up_fields_no_cl (ropts r) (Response.rsp_fields r)).
Qed.

(** ES311: what has no translation. *)
Theorem cv_none p m ins r :
  (rsc r = 101 \/ (m = H2Resp.connect_m /\ Succ (rsc r)) \/ Info (rsc r)) -> cv_seq p m ins r = None.
Proof.
  intros H. destruct (cv_seq p m ins r) as [x|] eqn:E; [|reflexivity]. exfalso.
  pose proof (cv_preserved p m ins r x E) as [_ (Ni & _) _ _ (N1 & Nt)]. destruct H as [H|[H|H]]; auto.
Qed.

(** An interim 101 is not translated either. *)
Theorem cv_info_101 p r : rsc r = 101 -> cv_info p r = None.
Proof. intros H. unfold cv_info. rewrite H. reflexivity. Qed.

(** ** ES317: framing *)

Section Frames.
Context {D : Type}.
Variable dec : D -> bytes -> option (D * list field).
Variable enc : D -> list field -> D * bytes.
Hypothesis Eok : EncOK dec enc.

(** The frames the proxy sends for a converted message on stream [sid],
    from encoder state [d]. *)
Definition cv_frames (sid : nat) (d : D) (x : xmsg) : D * list xframe := canon enc sid d x.

(** ES317, INV207: the client's reassembly of the proxy's frames, from
    the matching decoder state, ins the converted message; the frames end
    the stream; any reframing gives the same message. *)
Theorem cv_realize p m ins r x sid d : cv_seq p m ins r = Some x ->
  let '(d', F) := cv_frames sid d x in
  reasm dec info_st d F = Some (d', (RDone, x)) /\ sfold SP0 F = Some SPEnd /\ Forall (fun f => xsid f = sid) F /\
  (forall G, Refr F G -> reasm dec info_st d G = Some (d', (RDone, x)) /\ sfold SP0 G = Some SPEnd).
Proof.
  intros H. pose proof (cv_valid p m ins r x H) as V. pose proof (realize dec enc Eok p m x sid d V) as R.
  unfold cv_frames. destruct (canon enc sid d x) as [d' F] eqn:C. destruct R as (R1 & R2 & R3).
  split; [exact R1|]. split; [exact R2|]. split; [exact R3|].
  intros G Rg. pose proof (realize_refr dec enc Eok p m x sid d G V) as Rr. rewrite C in Rr. exact (Rr Rg).
Qed.

End Frames.

(** The DATA content of the canonical framing is the body: the client
    gets the converted body byte for byte, whatever the field-block codec. *)
Lemma canon_info_data {D} (enc : D -> list field -> D * bytes) sid d l : concat (map dcon (snd (canon_info enc sid d l))) = [].
Proof.
  revert d. induction l as [|fs l IH]; intros d; cbn; [reflexivity|].
  destruct (enc d fs) as [d1 raw]. destruct (canon_info enc sid d1 l) as [d2 F] eqn:C. cbn.
  specialize (IH d1). rewrite C in IH. exact IH.
Qed.

Theorem cv_frames_body {D} (enc : D -> list field -> D * bytes) sid d x : concat (map dcon (snd (canon enc sid d x))) = mbody x.
Proof.
  unfold canon. pose proof (canon_info_data enc sid d (minfo x)) as Ci.
  destruct (canon_info enc sid d (minfo x)) as [d1 Fi]. cbn in Ci. destruct (enc d1 (mhead x)) as [d2 rh].
  destruct (mtrail x) as [|t tr].
  - destruct (mbody x) as [|b bd]; cbn; rewrite map_app, concat_app, Ci; cbn; [reflexivity|rewrite app_nil_r; reflexivity].
  - destruct (enc d2 (t :: tr)) as [d3 rt]. destruct (mbody x) as [|b bd]; cbn; rewrite map_app, concat_app, Ci; cbn;
      [reflexivity|rewrite !app_nil_r; reflexivity].
Qed.
