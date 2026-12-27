(** * SD-II-T-I, HTTP/3 request streams from HF (T11-T14)

    Two bidirectional request streams, 0 and 4, each an accepted
    [HFH3Lifecycle.exchange]: the request stream carries one complete
    request, the response is accepted for it.  The two streams are
    independent: no relation between them is part of either exchange.
    The connection journal ([HFH3Audit.endpoint], [HFH3Audit.paired])
    is not built here (T1-6). *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget
  HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples.
From FvHttp Require XStream.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

Definition rs0 := [Headers answer; Data (B "a"); Data (B "b")].
Definition rs4 := [Headers answer; Data (B "c"); Data (B "d")].

Lemma answer_valid' x y : final_message unextended no_hop get answer [[x]; [y]] None.
Proof.
  exists 200. split.
  - split; [exact answer_layout|]. exists (B "200").
    split; [reflexivity|]. split; [apply matchb_spec; reflexivity|].
    split; [reflexivity|]. lia.
  - split; [lia|]. split; [exact I|]. split; [now intros _|]. right. split; [intros [E _]; discriminate|].
    right. split; [unfold no_content; intuition (discriminate || lia)|].
    right. exact answer_declared.
Qed.

Lemma exch qid x y : qid mod 4 = 0 -> exchange unextended no_hop no_extra qid qid qstream [Headers answer; Data [x]; Data [y]] get.
Proof.
  intros M. split; [exact M|]. split; [reflexivity|]. split.
  - exists query, [], None. split; [reflexivity|exact query_valid].
  - exists [], answer, [[x]; [y]]. left. split; [reflexivity|].
    split; [constructor|exact (answer_valid' x y)].
Qed.

Theorem stream0 : exchange unextended no_hop no_extra 0 0 qstream rs0 get.
Proof. exact (exch 0 _ _ eq_refl). Qed.

Theorem stream4 : exchange unextended no_hop no_extra 4 4 qstream rs4 get.
Proof. exact (exch 4 _ _ eq_refl). Qed.

(** The attribution observation of the two streams: the response
    events of stream [i] answer the request of stream [i]
    ([HFH3Lifecycle.exchange] fixes [rid = qid]).  The order in which the
    streams finish is not part of it. *)
Definition sev := list HFH3Frames.event.
Definition xh3 (rr : list (nat * sev)) : @XStream.xobs sev :=
  XStream.XObs [(0, qstream); (4, qstream)] [(0, qstream); (4, qstream)] [(4, rs4); (0, rs0)] rr [].

Definition full (_ : sev) : Prop := True.

Theorem h3_safe : XStream.XSafe eq full (xh3 [(4, rs4); (0, rs0)]).
Proof.
  split; [|split].
  - split; [repeat constructor; cbn; intuition discriminate|]. split; [repeat constructor; cbn; intuition discriminate|].
    split; [repeat constructor; cbn; intuition discriminate|]. split; [repeat constructor; cbn; intuition discriminate|].
    split; [intros k K; cbn in *; intuition|intros k []].
  - split; [intros k K; exact K|split; [intros k K; left; cbn in *; intuition|intros x _; exact I]].
  - split; intros k v I; exists v; split; [exact I|reflexivity|exact I|reflexivity].
Qed.

(** Each stream's response attributed to the other stream: a violation. *)
Theorem h3_swapped_viol : XStream.XViol eq (xh3 [(0, rs4); (4, rs0)]).
Proof.
  apply XStream.misattributed_viol.
  - split; [repeat constructor; cbn; intuition discriminate|]. split; [repeat constructor; cbn; intuition discriminate|].
    split; [repeat constructor; cbn; intuition discriminate|]. split; [repeat constructor; cbn; intuition discriminate|].
    split; [intros k K; cbn in *; intuition|intros k []].
  - exists 0, rs4, rs0. split; [left; reflexivity|split; [right; left; reflexivity|]]. intros E. discriminate E.
Qed.
