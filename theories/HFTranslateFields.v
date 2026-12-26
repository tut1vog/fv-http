(** RFC 9110 §§7.6.1, 7.6.3, RFC 9113 §8.2.2 and RFC 9114 §4.2.
    Project only retained fields. Locally generated fields such as new
    Via, Host and lengths do not come from this projection. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Grammar Spec H1Ser Sender HFProxy HFH2Fields HFH3Fields.
Import ListNotations.

Definition keep (local : bytes -> bool) opts n :=
  negb (H1Ser.hop opts n || local n).
Definition retained local fs :=
  filter (fun f => keep local (conn_options fs) (lower (fst f))) fs.
Definition converted local fs := encode_names (retained local fs).

Lemma projected_values local opts n fs :
  field_values n (filter (fun f => keep local opts (lower (fst f))) fs) =
    if keep local opts n then field_values n fs else [].
Proof.
  induction fs as [|[k v] fs IH].
  - destruct (keep local opts n); reflexivity.
  - unfold field_values in *. cbn [filter fst].
    destruct (keep local opts (lower k)) eqn:K; cbn [filter fst];
      destruct (bytes_eqb (lower k) n) eqn:E.
    + apply bytes_eqb_eq in E. subst n. rewrite K in *. cbn [map]. congruence.
    + exact IH.
    + apply bytes_eqb_eq in E. subst n. rewrite K in *. exact IH.
    + exact IH.
Qed.

Lemma encode_values fs n :
  field_values n (encode_names fs) = field_values n fs.
Proof.
  induction fs as [|[k v] fs IH]; [reflexivity|].
  unfold encode_names,field_values in *. cbn [map fst filter]. rewrite lower_idem.
  destruct (bytes_eqb (lower k) n); cbn [map snd]; congruence.
Qed.

Theorem ordered_values local fs n :
  field_values n (converted local fs) =
    if keep local (conn_options fs) n then field_values n fs else [].
Proof. unfold converted, retained. rewrite encode_values. apply projected_values. Qed.

Theorem connection_named local fs n :
  In n (conn_options fs) -> field_values n (converted local fs) = [].
Proof.
  intros I. rewrite ordered_values. unfold keep.
  rewrite (proj2 (hop_spec _ _) (or_intror I)). reflexivity.
Qed.

Theorem origin_of_line local fs n v :
  In (n,v) (converted local fs) ->
  exists k, In (k,v) fs /\ n = lower k /\ keep local (conn_options fs) n = true.
Proof.
  intros I. apply in_map_iff in I as [[k w] [E I]].
  apply filter_In in I as [F K]. injection E as <- <-. exists k. auto.
Qed.

Theorem h2_removed local fs : remove_hop fs (converted local fs).
Proof.
  intros [n v] I H. destruct (origin_of_line _ _ _ _ I) as (k & _ & -> & K).
  cbn [fst] in H. rewrite lower_idem in H.
  unfold keep in K. rewrite (proj2 (hop_spec _ _) (or_intror H)) in K. discriminate.
Qed.

Theorem h3_removed local fs :
  kept_from_h1 (fun n => local n = true) fs (retained local fs).
Proof.
  intros n v F. apply filter_In in F as [I K]. split; [exact I|].
  cbn [fst] in K. unfold keep in K. apply negb_true_iff,orb_false_iff in K as [K N].
  split; [|congruence]. intros R. apply not_true_iff_false in K. apply K.
  apply hop_spec. unfold strip_required, fixed_hop, te_name in R.
  destruct R as [R|[R|R]]; [left|left|right; exact R].
  - destruct R as [<-|[<-|[<-|[<-|[<-|[]]]]]]; repeat (first [left; reflexivity|right]).
  - rewrite R. do 3 right. left. reflexivity.
Qed.

Theorem content_length_regenerated local fs :
  field_values s_content_length (converted local fs) = [].
Proof.
  rewrite ordered_values. unfold keep.
  assert (E : H1Ser.hop (conn_options fs) s_content_length = true)
    by (apply hop_spec; left; do 6 right; left; reflexivity).
  rewrite E. reflexivity.
Qed.
