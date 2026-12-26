(** RFC 9110 §§5.6.1, 6.5, 7.6.1. A relay which understands a list
    extension can reserialize its members. An unchanged opaque copy
    still has the separate HFTranslateTrailers.transfer interface.
    The sent initial section here is supplied by ordinary forwarding. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SenderRules HFUri HFContext HFSyntax HFField
  HFTrailer HFFieldPolicyRoute HFTranslateTrailers.
Import ListNotations String.StringSyntax.

Definition list_based (d : defs) n := exists f, d n = Some f /\ d_kind f = KList.
Definition definitions (d : defs) :=
  forall n, permitted d n = true -> repeats d n = true -> list_based d n.

(** The field-specific reader handles quoting. For the token-list
    extension it agrees with [list_elems]. The sender must also meet
    the field's own grammar, including the minimum cardinality. *)
Definition spelling (d : defs) (valid : bytes -> list bytes -> Prop) n old new :=
  (old = [] -> new = []) /\
  (new <> [] -> valid n new) /\
  (old = new \/ (list_based d n /\ list_elems old = list_elems new)).

Definition relay lv d required dest valid hd tr changed sent out :=
  definitions d /\ generated lv d required dest sent out /\
  exists kept, TrailerUse d (ClearHop hd hd) (ClearHop hd tr) changed kept /\
    forall n, spelling d valid n (field_values n kept) (field_values n out).

Section Path.
Variables (lv : level) (d : defs) (required : bytes -> bool) (dest : destination)
  (valid : bytes -> list bytes -> Prop) (hd tr changed sent out : list field).
Hypothesis path : relay lv d required dest valid hd tr changed sent out.

Theorem separate n : merges d n = false ->
  field_values n changed = field_values n (ClearHop hd hd).
Proof. destruct path as (_&_&kept&U&_). eapply not_merged; eauto. Qed.

Theorem hop_removed n : HopName hd n -> field_values n out = [].
Proof.
  destruct path as (_&_&kept&U&F). intros H. apply (proj1 (F n)).
  pose proof (kept_order _ _ _ _ _ U n) as S. rewrite (stripped hd tr n H) in S.
  inversion S. reflexivity.
Qed.

Theorem repeated n : field_values n out <> [] ->
  2 <= length (field_values n (sent ++ out)) -> list_based d n.
Proof.
  destruct path as [D [[G _] _]]. intros H L. apply D.
  - destruct (field_values n out) as [|v vs] eqn:E; [contradiction|].
    assert (I : In v (field_values n out)) by (rewrite E; now left).
    unfold field_values in I. apply in_map_iff in I as (f&_&I).
    apply filter_In in I as [I N]. apply bytes_eqb_eq in N.
    rewrite <- N. exact (tg_permitted _ _ _ _ _ _ G f I).
  - exact (tg_lines _ _ _ _ _ _ G n L).
Qed.

Theorem member_order n :
  exists lines, Sub lines (field_values n (ClearHop hd tr)) /\
    list_elems (field_values n out) = list_elems lines.
Proof.
  destruct path as (_&_&kept&U&F). exists (field_values n kept).
  split; [eapply kept_order; eauto|]. destruct (F n) as (_&_&[E|[_ E]]); congruence.
Qed.

Theorem destination_framing : dest = One false -> out = [].
Proof.
  destruct path as [_ [[[F _ _ _ _] _] _]]. intros ->.
  destruct out; [reflexivity|]. discriminate (F ltac:(discriminate)).
Qed.
End Path.

Theorem normalize_token_line w tokens :
  Recv COMMA (matches token) tokens w ->
  SendList Should (matches token) tokens (join_list tokens) /\
  list_elems [w] = list_elems [join_list tokens].
Proof.
  intros H. destruct (respaced (matches token) tokens w (fun e E => proj1 (solid_token e E)) H) as [S [A B]]. split; congruence.
Qed.

Example empty_members :
  list_elems [B "a,, b";B "a"] = [B "a";B "b";B "a"] /\
  list_elems [B "a, b";B "a"] = [B "a";B "b";B "a"].
Proof. split; reflexivity. Qed.

(** The promise made by a request concerns its response. Apply after
    hop removal. Endpoint application projection happens later. *)
From FvHttp Require HFH1TransferUse.
Definition accepted d req hd tr changed kept :=
  TrailerUse d hd tr changed kept /\
  (wants_trailers req = true -> HFH1TransferUse.retain d hd tr changed kept).

Lemma intact d hd tr changed kept n :
  HFH1TransferUse.retain d hd tr changed kept ->
  merges d n = false -> field_values n kept = field_values n tr.
Proof.
  intros H. induction H as [hd|hd [m v] tr after kept R IH|
    hd [m v] tr mid after kept df how D M V O R IH]; intros N; [reflexivity| |].
  - rewrite !fv_cons. now rewrite IH.
  - rewrite fv_cons. destruct (bytes_eqb (lower m) n) eqn:E.
    + apply bytes_eqb_eq in E. subst n. unfold key in D. cbn [fst] in D.
      unfold merges in N. rewrite D,M in N. discriminate.
    + exact (IH N).
Qed.

Definition relay_response lv d needed dest valid req chain hd tr changed sent out :=
  willing req chain /\ definitions d /\ generated lv d needed dest sent out /\
  exists kept, accepted d req (ClearHop hd hd) (ClearHop hd tr) changed kept /\
    forall n, spelling d valid n (field_values n kept) (field_values n out).

Theorem ordinary lv d needed dest valid req chain hd tr changed sent out :
  relay_response lv d needed dest valid req chain hd tr changed sent out ->
  relay lv d needed dest valid hd tr changed sent out.
Proof. intros (_&D&G&k&[U _]&F). split; [exact D|]. split; [exact G|]. now exists k. Qed.

Theorem promised_members lv d needed dest valid req chain hd tr changed sent out n :
  relay_response lv d needed dest valid req chain hd tr changed sent out ->
  wants_trailers req = true -> merges d n = false ->
  list_elems (field_values n out) = list_elems (field_values n (ClearHop hd tr)).
Proof.
  intros (_&_&_&k&[_ P]&F) T N. rewrite <- (intact _ _ _ _ _ _ (P T) N).
  destruct (F n) as (_&_&[E|[_ E]]); congruence.
Qed.

Theorem no_silent_loss lv d needed dest valid req chain hd tr changed sent out n :
  relay_response lv d needed dest valid req chain hd tr changed sent out ->
  merges d n = false ->
  list_elems (field_values n (ClearHop hd tr)) <> [] ->
  field_values n out = [] -> wants_trailers req = false.
Proof.
  intros H N V Z. destruct (wants_trailers req) eqn:T; [|reflexivity].
  exfalso. apply V. rewrite <- (promised_members _ _ _ _ _ _ _ _ _ _ _ _ _ H T N),Z. reflexivity.
Qed.
