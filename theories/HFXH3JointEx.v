(** * HF-X-VII, HFX67 (file HFXH3JointEx): reading a stream after giving
      it up
    [HFXH3Joint.count_window] derives the count window from the two parts
    and one more duty of the reader, [Final]: once it has abandoned a
    stream, it does not read field sections on it.  This file shows that
    the duty is needed and that [In_] lacks it.
    The client (writer) has table capacity 64, so its table holds one
    entry [([], [n])] at a time.  It inserts [v x31] and sends on request
    stream 0 a HEADERS frame whose section refers to it (Required Insert
    Count 1, encoded as 2).  The server (reader) reads the insertion,
    acknowledges it with an Increment, abandons stream 0 and sends Stream
    Cancellation 0.  The client reads both, so [v x31] may be evicted, and
    inserts [v x32] to [v x35], each acknowledged before the next.  Then
    the server reads the old HEADERS frame: with five insertions, the
    encoded count 2 is reconstructed as 5, and the section delivers
    [v x35].
    - [jx_run]: this is a run of the transport;
    - [jx_writer], [jx_reader]: the client plays the writer and the server
      the reader by [Out] and [In_], both with capacity 64;
    - [jx_back]: the other direction is played too;
    - [jx_not_final]: the server reads stream 0 after abandoning it;
    - [jx_no_window]: [CountWindow] fails;
    - [jx_diverge]: the delivered fields are not those the client meant,
      so [Consistent3] fails. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint.
Import ListNotations.
Set Default Goal Selector "!".

Definition v (n : byte) : field := ([], [n]).
(** Encoded count 2, base by delta 0, the entry just below the base. *)
Definition blk : bytes := [x02; x00; x80].
(** The section as the reader parses it after five insertions. *)
Definition sec5 : section := SectionData 0 5 5 [Indexed (Before 0)].

Fixpoint snocs (acc l : list xev) : list xev := match l with [] => acc | e :: l => snocs (acc ++ [e]) l end.
Definition jx_events : list xev := [
  XSay AtClient 2 [x02] (UType 2) None;
  XSay AtClient 2 [x3f; x21] (UIns (SetCapacity 64)) None;
  XSay AtClient 2 [x40; x01; x31] (UIns (Insert (v x31))) None;
  XSay AtClient 0 ([x01; x03] ++ blk) (UFrame (FHeaders blk)) (Some [v x31]);
  XArrive AtClient 2 6;
  XRead AtServer 2 [x02] (UType 2);
  XRead AtServer 2 [x3f; x21] (UIns (SetCapacity 64));
  XRead AtServer 2 [x40; x01; x31] (UIns (Insert (v x31)));
  XSay AtServer 3 [x03] (UType 3) None;
  XDec AtServer (Notify 1) 0;
  XDec AtServer (Abandon 0 (Some (Cancel 0))) 0;
  XSay AtServer 3 [x01] (UFeed (Increment 1)) None;
  XSay AtServer 3 [x40] (UFeed (Cancel 0)) None;
  XArrive AtServer 3 3;
  XRead AtClient 3 [x03] (UType 3);
  XRead AtClient 3 [x01] (UFeed (Increment 1));
  XRead AtClient 3 [x40] (UFeed (Cancel 0));
  XSay AtClient 2 [x40; x01; x32] (UIns (Insert (v x32))) None;
  XArrive AtClient 2 3;
  XRead AtServer 2 [x40; x01; x32] (UIns (Insert (v x32)));
  XDec AtServer (Notify 1) 0;
  XSay AtServer 3 [x01] (UFeed (Increment 1)) None;
  XArrive AtServer 3 1;
  XRead AtClient 3 [x01] (UFeed (Increment 1));
  XSay AtClient 2 [x40; x01; x33] (UIns (Insert (v x33))) None;
  XArrive AtClient 2 3;
  XRead AtServer 2 [x40; x01; x33] (UIns (Insert (v x33)));
  XDec AtServer (Notify 1) 0;
  XSay AtServer 3 [x01] (UFeed (Increment 1)) None;
  XArrive AtServer 3 1;
  XRead AtClient 3 [x01] (UFeed (Increment 1));
  XSay AtClient 2 [x40; x01; x34] (UIns (Insert (v x34))) None;
  XArrive AtClient 2 3;
  XRead AtServer 2 [x40; x01; x34] (UIns (Insert (v x34)));
  XDec AtServer (Notify 1) 0;
  XSay AtServer 3 [x01] (UFeed (Increment 1)) None;
  XArrive AtServer 3 1;
  XRead AtClient 3 [x01] (UFeed (Increment 1));
  XSay AtClient 2 [x40; x01; x35] (UIns (Insert (v x35))) None;
  XArrive AtClient 2 3;
  XRead AtServer 2 [x40; x01; x35] (UIns (Insert (v x35)));
  XDec AtServer (Notify 1) 0;
  XSay AtServer 3 [x01] (UFeed (Increment 1)) None;
  XArrive AtServer 3 1;
  XRead AtClient 3 [x01] (UFeed (Increment 1));
  XArrive AtClient 0 5;
  XRead AtServer 0 ([x01; x03] ++ blk) (UFrame (FHeaders blk));
  XDec AtServer (Deliver sec5 [v x35] (Some (Ack 0))) 0].
Definition jx_t : list xev := snocs [] jx_events.

Theorem jx_run : exists s, XRun jx_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** Compute the left side by the virtual machine, then fill the right. *)
Ltac comp := lazymatch goal with
  | |- ?X = ?Y => let x := eval vm_compute in X in unify Y x; vm_compute; reflexivity
  end.
Ltac vlia := vm_compute; lia.
Ltac upd := split; [vlia|]; eexists; split; [comp|]; split;
  [intros i A B; vm_compute in A, B; first [exfalso; lia|split; [vlia|intros s S; destruct S]]|reflexivity].

Lemma out_eq p q m b w t o o' : Out p q m b w t o -> o = o' -> Out p q m b w t o'.
Proof. intros H <-. exact H. Qed.
Lemma in_eq p q m b w t i i' : In_ p q m b w t i -> i = i' -> In_ p q m b w t i'.
Proof. intros H <-. exact H. Qed.


(** Each step leaves its state in normal form, so the terms stay small. *)
Ltac outw := lazymatch goal with
  | |- Out _ _ _ _ _ [] _ => apply Ou_here
  | |- Out _ _ _ _ _ _ _ => eapply out_eq; [outs|comp]
  end
with outs := lazymatch goal with
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UType _) _]) _ => eapply Ou_type; [outw|comp|intros; comp]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UIns _) _]) _ => eapply Ou_ins; [outw|comp|comp|upd]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFrame (FHeaders _)) _]) _ =>
      eapply Ou_head; [outw|comp|comp|comp|split; [comp|split; [comp|split; [vlia|reflexivity]]]]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFeed _) _]) _ => eapply Ou_feed; [outw|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UType _)]) _ => eapply Ou_rtype; [outw|comp|intros; comp]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFeed _)]) _ => eapply Ou_rfeed; [outw|comp|comp|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ _]) _ => eapply Ou_rother; [outw|comp|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XDec ?w _ _]) _ => eapply Ou_dec; outw
  | |- Out _ _ _ _ _ (_ ++ [_]) _ => eapply Ou_else; [outw|comp]
  end.

Ltac inr := lazymatch goal with
  | |- In_ _ _ _ _ _ [] _ => apply In_here
  | |- In_ _ _ _ _ _ _ _ => eapply in_eq; [ins|comp]
  end
with ins := lazymatch goal with
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UType _)]) _ => eapply In_rtype; [inr|comp|intros; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UIns _)]) _ => eapply In_rins; [inr|comp|comp|eapply decoder_update; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFrame (FHeaders _))]) _ =>
      eapply In_rhead; [inr|comp|comp|comp|eapply begin_section; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFeed _)]) _ => eapply In_rfeed; [inr|comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XDec ?w (Deliver ?s ?fs _) _]) _ => eapply In_deliver; [inr|comp|eapply (deliver _ s _ fs false); comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XDec ?w (Abandon _ _) _]) _ => eapply In_abandon; [inr|apply abandon; left; reflexivity]
  | |- In_ _ _ _ _ ?w (_ ++ [XDec ?w (Notify _) _]) _ => eapply In_notify; [inr|apply notify; vlia]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UType _) _]) _ => eapply In_stype; [inr|comp|intros; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFeed _) _]) _ => eapply In_sfeed; [inr|comp|comp|comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ _ _]) _ => eapply In_sother; [inr|comp|comp]
  | |- In_ _ _ _ _ _ (_ ++ [_]) _ => eapply In_else; [inr|comp]
  end.
Theorem jx_writer : exists o, Out unlimited unlimited 64 1 AtClient jx_t o.
Proof. eexists. cbv beta iota fix delta [jx_t snocs jx_events]. outw. Qed.
Theorem jx_reader : exists i, In_ unlimited unlimited 64 1 AtServer jx_t i.
Proof. eexists. cbv beta iota fix delta [jx_t snocs jx_events]. inr. Qed.
Theorem jx_back : SenderConforms AtServer jx_t /\ ReceiverConforms AtClient jx_t.
Proof.
  split; exists unlimited, unlimited, 64, 1; eexists; cbv beta iota fix delta [jx_t snocs jx_events].
  - outw.
  - inr.
Qed.

Lemma jx_at k x : nth_error jx_t k = Some x -> jx_t = firstn k jx_t ++ x :: skipn (S k) jx_t.
Proof.
  intros H. rewrite <- (firstn_skipn k jx_t) at 1. f_equal.
  revert H. generalize jx_t. induction k as [|k IH]; intros [|y l] H; cbn in *; try discriminate.
  - injection H as ->. reflexivity.
  - apply IH. exact H.
Qed.

(** The server abandons stream 0 at event 10 and reads its HEADERS frame at event 46. *)
Theorem jx_not_final : ~ Final AtServer jx_t.
Proof.
  intros F. eapply (F _ _ 0 (Some (Cancel 0)) 0 ([x01; x03] ++ blk) blk).
  - apply (jx_at 10). vm_compute. reflexivity.
  - apply (nth_error_In _ 35). vm_compute. reflexivity.
Qed.

(** The frame was written after one insertion and is read after five:
    the count 1 the client meant is not in the window of the server. *)
Theorem jx_no_window : ~ CountWindow 64 AtClient jx_t.
Proof.
  intros W.
  specialize (W (firstn 46 jx_t) (skipn 47 jx_t) 0 ([x01; x03] ++ blk) blk (firstn 3 jx_t) (skipn 4 jx_t) ([x01; x03] ++ blk) (Some [v x31]) 2 [x00; x80] 1).
  specialize (W (jx_at 46 _ eq_refl) (jx_at 3 _ eq_refl) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  unfold Window in W. vm_compute in W. lia.
Qed.

(** The server delivers [v x35] where the client meant [v x31]. *)
Theorem jx_diverge : ~ Consistent3 AtClient jx_t.
Proof.
  intros [_ D].
  destruct (D _ _ _ _ _ _ (jx_at 47 _ eq_refl)) as [txt [b E]].
  vm_compute in E. discriminate.
Qed.

(** Both ends play their parts with the same capacity, in both directions,
    over the transport; only [Final] is missing, and the field the reader
    delivers is not the one the writer meant. *)
Theorem final_needed : exists t st o i,
  XRun t st /\ Out unlimited unlimited 64 1 AtClient t o /\ In_ unlimited unlimited 64 1 AtServer t i /\
  SenderConforms AtServer t /\ ReceiverConforms AtClient t /\
  ~ Final AtServer t /\ ~ CountWindow 64 AtClient t /\ ~ Consistent3 AtClient t.
Proof.
  destruct jx_run as [st R]. destruct jx_writer as [o O]. destruct jx_reader as [i I].
  exists jx_t, st, o, i. repeat split; auto using jx_not_final, jx_no_window, jx_diverge; apply jx_back.
Qed.
