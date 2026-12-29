(** * SD-2.0-X-A: the witnesses again, with what a server is bound to

    [TRPledge.Wire_] has of a connection of HTTP/1.1 the facts of
    [TRHop.Wire] and besides, for the server, the end that it is bound to.
    This says of each execution that broke one clause of the core and no
    other that it is so of these facts too, whatever the rule by which the
    server reads:

    - [others_plus]: a pledge names nobody and is about a request, so of
      the clauses only [k_line] can depend on it;
    - [line_more]: what breaks [k_line] does so with the pledges;
    - [none_bound]: a server that at no time stands within a request is
      bound to nothing.  So it is in the executions for [k_answer],
      [k_stray] and [k_out], where requests are taken at once;
    - [relock_line], [relock_answer], [relock_stray], [relock_out]: the four
      witnesses;
    - [relock_desync]: what is a desync is one with the pledges. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerConn HFClientConn HFConn HFXRun HFXInst QARead TRBook TRCommon TRHop TRDesync TRPledge HXReply HXPledge HXOrder HXOrderEx TRHistMech TRHistOut TRHistEx TRHistPart TRHistAnyEx TRHistOrder TRHistRsp TRNeed.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

Section Plus.
Variables (r : rule) (cc : ccfg) (sc : scfg).
(** These facts, and what the server of [t] is bound to. *)
Definition Plus (P : @fact nat bool -> Prop) (t : list xev) (f : fact) : Prop := P f \/ exists a n, Bound_in r cc sc t a n /\ f = Says (pledge_ a n).
Lemma plus_wire t f : Plus (Wire t) t f <-> Wire_ r cc sc t f. Proof. reflexivity. Qed.
Variables (P : @fact nat bool -> Prop) (t : list xev).
Local Abbreviation Q := (Plus P t).
Lemma line_more : ~ P_line P -> ~ P_line Q.
Proof. intros N H. apply N. intros c d Pc Pd. exact (H c d (or_introl Pc) (or_introl Pd)). Qed.
Lemma plus_said c x : Q (Says c) -> c_who c = Some x -> P (Says c).
Proof. intros [H|(? & ? & _ & [= ->])] W; [exact H|discriminate W]. Qed.
Lemma answer_plus : P_answer P <-> P_answer Q.
Proof.
  split; intros H m q c d x y A C D Ec Ed Sc Sd Wc Wd.
  - destruct A as [A|(? & ? & _ & A)]; [|discriminate A]. exact (H _ _ _ _ _ _ A (plus_said _ _ C Wc) (plus_said _ _ D Wd) Ec Ed Sc Sd Wc Wd).
  - exact (H _ _ _ _ _ _ (or_introl A) (or_introl C) (or_introl D) Ec Ed Sc Sd Wc Wd).
Qed.
Lemma cross_plus : P_cross P <-> P_cross Q.
Proof.
  assert (S : forall f, (forall c, f <> Says c) -> (Q f <-> P f)) by (intros f N; split; [intros [H|(? & ? & _ & H)]; [exact H|destruct (N _ H)]|now left]).
  unfold P_cross. split; intros H m q r0 A B; [rewrite S in A, B by discriminate|rewrite <- S in A, B by discriminate]; destruct (H _ _ _ A B) as [N K]; (split; [now rewrite S in * by discriminate|]); intros q' A'; [rewrite S in A' by discriminate|rewrite <- S in A' by discriminate]; destruct (K _ A') as [O L]; (split; [now rewrite S in * by discriminate|]); intros q0 R; apply L; now apply S.
Qed.
Lemma stray_plus : P_stray P <-> P_stray Q.
Proof.
  split; intros H m c A C Ec Sc.
  - destruct A as [A|(? & ? & _ & A)]; [|discriminate A]. destruct C as [C|(? & ? & _ & [= ->])]; [exact (H _ _ A C Ec Sc)|reflexivity].
  - exact (H _ _ (or_introl A) (or_introl C) Ec Sc).
Qed.
Lemma life_plus : P_life P <-> P_life Q.
Proof.
  split; intros H c d x C D Wc Wd.
  - exact (H _ _ _ (plus_said _ _ C Wc) (plus_said _ _ D Wd) Wc Wd).
  - exact (H _ _ _ (or_introl C) (or_introl D) Wc Wd).
Qed.
Lemma out_plus : P_out P <-> P_out Q.
Proof.
  split; intros H m b b' A B.
  - destruct A as [A|(? & ? & _ & A)]; [|discriminate A]. destruct B as [B|(? & ? & _ & B)]; [|discriminate B]. exact (H _ _ _ A B).
  - exact (H _ _ _ (or_introl A) (or_introl B)).
Qed.
Theorem others_plus : Others P <-> Others Q.
Proof. unfold Others. rewrite answer_plus, cross_plus, stray_plus, life_plus, out_plus. reflexivity. Qed.
(** Not at any time within a request. *)
Definition never_in (t0 : list xev) : bool := forallb (fun k => negb (bk_at (book_of (firstn k t0)))) (seq 0 (S (len t0))).
Theorem none_bound a n : never_in t = true -> ~ Bound_in r cc sc t a n.
Proof.
  intros N (t1 & t2 & E & B). destruct (pl_in _ _ _ _ _ _ B) as [At _]. unfold never_in in N. rewrite forallb_forall in N. specialize (N (len t1) ltac:(apply in_seq; rewrite E, length_app; lia)).
  rewrite E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r, At in N. discriminate N.
Qed.
Lemma line_none : never_in t = true -> (P_line P <-> P_line Q).
Proof.
  intros N. assert (S : forall c, Q (Says c) -> P (Says c)) by (intros c [H|(a & n & B & _)]; [exact H|destruct (none_bound _ _ N B)]). split; intros H c d C D; [exact (H _ _ (S _ C) (S _ D))|exact (H _ _ (or_introl C) (or_introl D))].
Qed.
End Plus.

(** ** The four *)
Section Again.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Local Abbreviation W := (Wire_ r cc sc).
Theorem relock_line t : Only_line t -> ~ P_line (W t) /\ Others (W t).
Proof. intros [N O]. split; [exact (line_more r cc sc (Wire t) t N)|exact (proj1 (others_plus r cc sc (Wire t) t) O)]. Qed.
(** Of what each response was made for. *)
Local Abbreviation S_ t := (Plus r cc sc (Sourced t) (wire t)).
Definition Only_answer_ (t : list oev) : Prop := ~ P_answer (S_ t) /\ P_line (S_ t) /\ P_cross (S_ t) /\ P_stray (S_ t) /\ P_life (S_ t) /\ P_out (S_ t).
Lemma answer_again t : never_in (wire t) = true -> Only_answer t -> Only_answer_ t.
Proof.
  intros N (A & L & C & D & F & G). unfold Only_answer_. rewrite <- answer_plus, <- cross_plus, <- stray_plus, <- life_plus, <- out_plus, <- line_none by exact N. auto 8.
Qed.
Theorem relock_answer : Only_answer_ crossed_half /\ Only_answer_ crossed /\ Only_answer_ alike_half /\ Only_answer_ alike.
Proof. destruct answer_alone as (A & B & C & D). assert (N : never_in (wire crossed_half) = true /\ never_in (wire crossed) = true /\ never_in (wire alike_half) = true /\ never_in (wire alike) = true) by (vm_compute; auto). destruct N as (N1 & N2 & N3 & N4). exact (conj (answer_again _ N1 A) (conj (answer_again _ N2 B) (conj (answer_again _ N3 C) (answer_again _ N4 D)))). Qed.
Theorem relock_stray : ~ P_stray (W stray_) /\ P_line (W stray_) /\ P_answer (W stray_) /\ P_cross (W stray_) /\ P_life (W stray_) /\ P_out (W stray_).
Proof.
  destruct stray_only as (A & L & C & D & F & G). assert (N : never_in stray_ = true) by (vm_compute; reflexivity).
  split; [intros H; apply A; exact (proj2 (stray_plus r cc sc _ _) H)|]. split; [exact (proj1 (line_none r cc sc _ _ N) L)|]. split; [exact (proj1 (answer_plus r cc sc _ _) C)|]. split; [exact (proj1 (cross_plus r cc sc _ _) D)|]. split; [exact (proj1 (life_plus r cc sc _ _) F)|exact (proj1 (out_plus r cc sc _ _) G)].
Qed.
Theorem relock_out : ~ P_out (W out_) /\ P_line (W out_) /\ P_answer (W out_) /\ P_cross (W out_) /\ P_stray (W out_) /\ P_life (W out_).
Proof.
  destruct out_only as (A & L & C & D & F & G). assert (N : never_in out_ = true) by (vm_compute; reflexivity).
  split; [intros H; apply A; exact (proj2 (out_plus r cc sc _ _) H)|]. split; [exact (proj1 (line_none r cc sc _ _ N) L)|]. split; [exact (proj1 (answer_plus r cc sc _ _) C)|]. split; [exact (proj1 (cross_plus r cc sc _ _) D)|]. split; [exact (proj1 (stray_plus r cc sc _ _) F)|exact (proj1 (life_plus r cc sc _ _) G)].
Qed.
Theorem relock_desync t : Desync (deeds1 t) -> Desync (deeds_ r cc sc t).
Proof. intros D. refine (desync_more _ _ _ D). intros d H. now left. Qed.
End Again.
