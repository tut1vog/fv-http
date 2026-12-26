(** RFC 9110 §§7.6.1 and 15.3.7. A byte-range gateway that does not
    transform the representation cannot rely on the original request
    to replace response metadata removed on the incoming hop. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec Origin Client206 HFContext HFStatus HFMedia HFMultipart HFReceive.
From FvHttp Require HFFieldPolicyRoute.
Import ListNotations.

Definition envelope fs :=
  exists v m bnd, field_values s_content_type fs = [v] /\
    MediaText m v /\ ByteRanges m bnd.

Theorem needs_description r pieces :
  Holds206 r pieces ->
  field_values s_content_range (rfields r) <> [] \/ envelope (rfields r).
Proof.
  intros [_ [[p [H _]]|[_ [v [m [bnd [ts [ps [T [M [B _]]]]]]]]]]].
  - left. intros E. unfold placed, client_part in H. rewrite E in H. discriminate.
  - right. exists v,m,bnd. auto.
Qed.

Theorem lost_single fs trailers r rest :
  HFFieldPolicyRoute.Removed fs trailers (rfields r) rest ->
  In s_content_range (conn_options fs) ->
  ~ envelope (rfields r) -> ~ exists pieces, Holds206 r pieces.
Proof.
  intros R N A [ps H]. destruct (needs_description _ _ H) as [C|E]; [|contradiction].
  apply C. exact (proj1 (HFFieldPolicyRoute.both_sections _ _ _ _ _ R (or_intror N))).
Qed.

Theorem lost_multipart fs trailers r rest :
  HFFieldPolicyRoute.Removed fs trailers (rfields r) rest ->
  In s_content_type (conn_options fs) ->
  values s_content_range r = [] -> ~ exists pieces, Holds206 r pieces.
Proof.
  intros R N A [ps H]. destruct (needs_description _ _ H) as [C|[v [m [b [T _]]]]].
  - exact (C A).
  - rewrite (proj1 (HFFieldPolicyRoute.both_sections _ _ _ _ _ R (or_intror N))) in T.
    discriminate.
Qed.
