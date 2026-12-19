(** * The request-body callers as pure state machines (CPJ08)

    Pure (only [SpecChunked]); shared with fv-http, which pins this file
    and proves there that [KStep] runs give its whole-stream chunked
    decoder and [LStep] runs its [Content-Length] split
    ([CallerBody.body_caller_bc], [CallerBody.length_caller]).  [RbProj]
    projects the contracts of [ngx_http_request_body_chunked_filter] and
    [ngx_http_request_body_length_filter] onto them.

    - [KStep]: read ([KRead]), a parser call that returns NGX_AGAIN
      ([KAgain]) or NGX_OK ([KData]), taking any number of the chunk's
      bytes ([KTake]), the buffer reused ([KReset]);
    - [LStep]: read ([LRead]), taking bytes up to the length ([LTake]),
      the buffer reused ([LReset]). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecChunked.
Import ListNotations.

Module K := NginxFV.SpecChunked.

Local Open Scope Z_scope.

Definition blen (bs : list Z) : Z := Z.of_nat (length bs).

(** The bytes [i .. j) of [bs]. *)
Definition seg (bs : list Z) (i j : Z) : list Z :=
  firstn (Z.to_nat (j - i)) (skipn (Z.to_nat i) bs).

(** ** Chunked *)

(** The stream; where the buffer starts in it; [b->pos] in the buffer;
    the parser's state and [ctx->size]; the data taken. *)
Record kcfg := KC { k_w : list Z; k_d : Z; k_p : Z; k_q : K.cst; k_sz : Z; k_out : list Z }.

Definition kbuf (c : kcfg) : list Z := skipn (Z.to_nat (k_d c)) (k_w c).

(** [ngx_http_parse_chunked] on the buffer from [b->pos]. *)
Definition kcall (c : kcfg) : K.out :=
  K.run false (k_p c) (skipn (Z.to_nat (k_p c)) (kbuf c)) (K.adjust (k_q c) (k_sz c)) (k_sz c).

Inductive KStep : kcfg -> kcfg -> Prop :=
  | KRead c more : K.bytes_ok more ->
      KStep c (KC (k_w c ++ more) (k_d c) (k_p c) (k_q c) (k_sz c) (k_out c))
  | KAgain c k q1 sz1 : kcall c = K.OEnd K.NGX_AGAIN k q1 sz1 ->
      KStep c (KC (k_w c) (k_d c) k q1 sz1 (k_out c))
  | KData c k q1 sz1 : kcall c = K.OEnd K.NGX_OK k q1 sz1 ->
      KStep c (KC (k_w c) (k_d c) k q1 sz1 (k_out c))
  | KTake c t : k_q c = K.CData -> 0 < t <= k_sz c -> k_p c + t <= blen (kbuf c) ->
      KStep c (KC (k_w c) (k_d c) (k_p c + t) K.CData (k_sz c - t) (k_out c ++ seg (kbuf c) (k_p c) (k_p c + t)))
  | KReset c : k_p c = blen (kbuf c) ->
      KStep c (KC (k_w c) (k_d c + k_p c) 0 (k_q c) (k_sz c) (k_out c)).

Inductive KStar : kcfg -> kcfg -> Prop :=
  | KS0 c : KStar c c
  | KS1 c c' c'' : KStep c c' -> KStar c' c'' -> KStar c c''.

Lemma kstar_trans c1 c2 c3 : KStar c1 c2 -> KStar c2 c3 -> KStar c1 c3.
Proof. intros H; revert c3; induction H as [c|c c' c'' S _ IH]; intros c3 H3; [exact H3|]. exact (KS1 _ _ _ S (IH _ H3)). Qed.

Lemma kstar_one c1 c2 : KStep c1 c2 -> KStar c1 c2.
Proof. intros S. exact (KS1 _ _ _ S (KS0 _)). Qed.

(** ** Content-Length *)

(** The stream, the buffer's start, [b->pos], the bytes still to come
    ([rb->rest]), the data taken. *)
Record lcfg := LC { l_w : list Z; l_d : Z; l_p : Z; l_rest : Z; l_out : list Z }.

Definition lbuf (c : lcfg) : list Z := skipn (Z.to_nat (l_d c)) (l_w c).

Inductive LStep : lcfg -> lcfg -> Prop :=
  | LRead c more : LStep c (LC (l_w c ++ more) (l_d c) (l_p c) (l_rest c) (l_out c))
  | LTake c t : 0 < t <= l_rest c -> l_p c + t <= blen (lbuf c) ->
      LStep c (LC (l_w c) (l_d c) (l_p c + t) (l_rest c - t) (l_out c ++ seg (lbuf c) (l_p c) (l_p c + t)))
  | LReset c : l_p c = blen (lbuf c) -> LStep c (LC (l_w c) (l_d c + l_p c) 0 (l_rest c) (l_out c)).

Inductive LStarB : lcfg -> lcfg -> Prop :=
  | LB0 c : LStarB c c
  | LB1 c c' c'' : LStep c c' -> LStarB c' c'' -> LStarB c c''.

Lemma lstarb_trans c1 c2 c3 : LStarB c1 c2 -> LStarB c2 c3 -> LStarB c1 c3.
Proof. intros H; revert c3; induction H as [c|c c' c'' S _ IH]; intros c3 H3; [exact H3|]. exact (LB1 _ _ _ S (IH _ H3)). Qed.

Lemma lstarb_one c1 c2 : LStep c1 c2 -> LStarB c1 c2.
Proof. intros S. exact (LB1 _ _ _ S (LB0 _)). Qed.

(** ** What one parser call returns, by its result code *)

Ltac nk := unfold K.NGX_OK, K.NGX_ERROR, K.NGX_DONE, K.NGX_AGAIN in *.

Lemma finish_ok o : K.r_rc (K.finish o) = K.NGX_OK ->
  exists k q sz, o = K.OEnd K.NGX_OK k q sz /\ K.r_pos (K.finish o) = Some k /\
    K.r_state (K.finish o) = Some (K.cst_code q) /\ K.r_size (K.finish o) = sz.
Proof.
  destruct o as [rc k q sz|k sz|sz]; unfold K.finish; [destruct (sz >? K.MAXOFF - 9)|..];
    cbn [K.r_rc K.r_pos K.r_state K.r_size]; intros E; nk; try discriminate E.
  subst rc. exists k, q, sz. auto.
Qed.

Lemma finish_again o : K.r_rc (K.finish o) = K.NGX_AGAIN ->
  exists k q sz, o = K.OEnd K.NGX_AGAIN k q sz /\ K.r_pos (K.finish o) = Some k /\
    K.r_state (K.finish o) = Some (K.cst_code q) /\ K.r_size (K.finish o) = sz.
Proof.
  destruct o as [rc k q sz|k sz|sz]; unfold K.finish; [destruct (sz >? K.MAXOFF - 9)|..];
    cbn [K.r_rc K.r_pos K.r_state K.r_size]; intros E; nk; try discriminate E.
  subst rc. exists k, q, sz. auto.
Qed.

Lemma run_rc kt : forall l k q sz rc k1 q1 sz1, K.run kt k l q sz = K.OEnd rc k1 q1 sz1 ->
  rc = K.NGX_OK \/ rc = K.NGX_AGAIN.
Proof.
  induction l as [|c l IH]; intros k q sz rc k1 q1 sz1 E; cbn [K.run] in E.
  - injection E as <- _ _ _. right. reflexivity.
  - destruct (K.step kt q sz c); try discriminate E; [exact (IH _ _ _ _ _ _ _ E)|].
    injection E as <- _ _ _. left. reflexivity.
Qed.

Lemma finish_done kt l k0 q0 sz0 : K.r_rc (K.finish (K.run kt k0 l q0 sz0)) = K.NGX_DONE ->
  exists k sz, K.run kt k0 l q0 sz0 = K.ODone k sz /\ K.r_pos (K.finish (K.run kt k0 l q0 sz0)) = Some (k + 1).
Proof.
  pose proof (run_rc kt l k0 q0 sz0) as R.
  destruct (K.run kt k0 l q0 sz0) as [rc k q sz|k sz|sz]; unfold K.finish; [destruct (sz >? K.MAXOFF - 9)|..];
    cbn [K.r_rc K.r_pos K.r_state K.r_size]; intros E; try (nk; discriminate E).
  - subst rc. destruct (R _ _ _ _ eq_refl) as [X|X]; nk; discriminate X.
  - exists k, sz. auto.
Qed.
