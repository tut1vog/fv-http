(** RFC 9112 §§7, 7.3, 7.4. The approving authority, the current
    registry and the transport objective are external inputs. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFContext HFStatus
  HFClient HFRequestFields HFH1CoverageTransfer HFH1TransferReview.
From FvHttp Require HFRegistry.
Import ListNotations.

Record authority := Authority {
  approved : HFRegistry.procedure -> registration -> Prop;
  listed : bytes -> Prop;
  program : bytes -> Prop;
  content_name : bytes -> Prop;
  content_codec : ContentRegistry;
  transfer_purpose : registration -> Prop
}.

Definition admit_coding lv a r :=
  approved a HFRegistry.IETFReview r /\
  transfer_purpose a r /\ matches token (coding r) /\
  NewCoding lv (content_name a) (content_codec a) true true (program a) r.

Definition registered lv a r :=
  admit_coding lv a r /\ (lv = Should -> listed a (lower (coding r))).

Theorem new_name a r :
  registered Should a r ->
  approved a HFRegistry.IETFReview r /\ transfer_purpose a r /\
  listed a (lower (coding r)) /\ ~ program a (lower (coding r)).
Proof.
  intros [[A [T [_ N]]] L]. split; [assumption|]. split; [assumption|].
  split; [apply L; reflexivity|]. eapply avoids_program_name; eauto.
Qed.

Theorem same_transform lv a r :
  admit_coding lv a r -> content_name a (lower (coding r)) ->
  forall x y, transformation r x y <-> content_codec a (lower (coding r)) x y.
Proof.
  intros [_ [_ [_ [R _]]]]. exact (compatible _ _ _ _ _ _ R).
Qed.

Definition announced lv a fs ts :=
  NamesListed lv (listed a) fs /\ TeSent ts (field_values s_te_n fs) /\
  (lv = Should -> forall t, In t ts -> says_trailers t = false ->
    listed a (lower (tc_name t))).

Theorem implicit_chunked lv c q ts :
  HFClient.ClientReq lv c q ->
  ~ In s_chunked (map coding_name (list_elems (field_values s_te_n (req_fields q)))) /\
  te_takes ts s_chunked.
Proof.
  intros H. split; [exact (te_excludes_chunked _ _ _ H)|]. left. reflexivity.
Qed.
