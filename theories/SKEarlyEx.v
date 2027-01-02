(** * SK-Q7-E4-B (file SKEarlyEx): sessions that are not empty (T170)

    A small execution by octets, with what [SKEarly] asks of it shown
    ([cl_only_], [sv_only_], [came_], [back_], [use_came_]), and six
    sessions of it:
    - [taken]: three octets of a request are early; they are taken, come,
      and are answered before the client learns (the server writes in 0.5-RTT);
      the client reads the answer after and uses it.  Faithful, one execution;
    - [taken_late]: the same, but the early octets come only after the client
      has learned (RFC 8470 §6.4: QUIC may deliver them out of order);
    - [refused]: the same request is turned away, the client starts again and
      sends it again; it comes and is answered.  Faithful; the attempt is
      silent and nothing is used of it; the request has place 0 in both
      executions ([refused_resent]), so a place alone does not name the
      exchange;
    - [carried]: turned away, and the client goes on as it was.  Not
      faithful: the record says that octet 0, which was turned away, came;
    - [too_early]: taken, answered 425, and asked again at 1-RTT (RFC 8470
      §5.2).  One execution, two exchanges; the use is of the second;
    - [cut]: an execution that stops after octets came to the server; it is
      the early attempt of no session ([cut_not_attempt]).
    These are executions of this small model; they are not of HF, and not of
    any software.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import SKEarly.
Import ListNotations.
Set Default Goal Selector "!".

(** Client writes, server gets, server writes, client gets, client uses the
    answer of exchange [j], client starts exchange [j] with request [q]. *)
Inductive ev := CW (n : nat) | SA (n : nat) | SW (n : nat) | CR (n : nat) | CU (j : nat) | CQ (j q : nat).
Definition srv (e : ev) : bool := match e with SA _ | SW _ => true | _ => false end.
Definition wr (e : ev) : nat := match e with CW n => n | _ => 0 end.
Definition ar (e : ev) : nat := match e with SA n => n | _ => 0 end.
Definition sw (e : ev) : nat := match e with SW n => n | _ => 0 end.
Definition rc (e : ev) : nat := match e with CR n => n | _ => 0 end.
Definition uses (e : ev) : list nat := match e with CU j => [j] | _ => [] end.
Local Abbreviation S_ := (sum ev).
Definition check (a : list ev) : bool := (S_ ar a <=? S_ wr a) && (S_ rc a <=? S_ sw a).
Fixpoint okf (a t : list ev) : bool := match t with [] => true | e :: t => check (a ++ [e]) && (match uses e with [] => true | _ => 0 <? S_ rc a end) && okf (a ++ [e]) t end.
Definition run (t : list ev) : Prop := okf [] t = true.

Lemma cl_only_ e : srv e = false -> ar e = 0 /\ sw e = 0. Proof. destruct e; cbn; easy. Qed.
Lemma sv_only_ e : srv e = true -> wr e = 0 /\ rc e = 0. Proof. destruct e; cbn; easy. Qed.
Lemma okf_check a t : check a = true -> okf a t = true -> check (a ++ t) = true.
Proof. revert a. induction t as [|e t IH]; intros a C O; [now rewrite app_nil_r|]. cbn in O. apply andb_prop in O as [O1 O]. apply andb_prop in O1 as [O1 _]. replace (a ++ e :: t) with ((a ++ [e]) ++ t) by now rewrite <- app_assoc. exact (IH _ O1 O). Qed.
Lemma came_both t : run t -> S_ ar t <= S_ wr t /\ S_ rc t <= S_ sw t.
Proof. intros R. pose proof (okf_check [] t eq_refl R) as C. cbn in C. apply andb_prop in C as [C1 C2]. apply Nat.leb_le in C1, C2. auto. Qed.
Lemma came_ t : run t -> S_ ar t <= S_ wr t. Proof. intros R. exact (proj1 (came_both t R)). Qed.
Lemma back_ t : run t -> S_ rc t <= S_ sw t. Proof. intros R. exact (proj2 (came_both t R)). Qed.
Lemma okf_use c a e b j : okf c (a ++ e :: b) = true -> In j (uses e) -> 0 < S_ rc (c ++ a).
Proof.
  revert c. induction a as [|x a IH]; intros c O U.
  - cbn in O. apply andb_prop in O as [O _]. apply andb_prop in O as [_ O]. rewrite app_nil_r. destruct (uses e); [destruct U|]. apply Nat.ltb_lt. exact O.
  - cbn in O. apply andb_prop in O as [_ O]. replace (c ++ x :: a) with ((c ++ [x]) ++ a) by now rewrite <- app_assoc. exact (IH _ O U).
Qed.
Lemma use_came_ a e b j : run (a ++ e :: b) -> In j (uses e) -> 0 < S_ rc a. Proof. intros R U. exact (okf_use [] a e b j R U). Qed.
Definition ask (t : list ev) (j q : nat) : Prop := In (CQ j q) t.

Local Ltac tok := split; [intros e I; repeat (destruct I as [<-|I]; [reflexivity|]); destruct I|intros e I; repeat (destruct I as [<-|I]; [try reflexivity; discriminate|]); destruct I].
Local Ltac runs := intros t I; cbn in I; repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]); destruct I.

(** ** Taken, and answered before the client learns *)
Definition taken : session ev := Session ev [CQ 0 7; CW 3] true [SA 3; SW 2] [CR 2; CU 0] false.
Theorem taken_ok : TOk ev srv rc taken /\ Runs_rec ev run srv taken /\ record ev srv taken = [whole ev taken] /\ Faithful ev srv wr ar taken /\ e0 ev wr taken = 3.
Proof. assert (R : Runs_rec ev run srv taken) by runs. split; [tok|]. split; [exact R|]. split; [|split; [|reflexivity]]; apply (acc_one ev run srv wr ar came_ taken eq_refl eq_refl R). Qed.
(** The early octets come after the client has learned. *)
Definition taken_late : session ev := Session ev [CQ 0 7; CW 3] true [] [SA 3; SW 2; CR 2; CU 0] false.
Theorem taken_late_ok : TOk ev srv rc taken_late /\ Faithful ev srv wr ar taken_late /\ level_of ev wr taken_late 0 = Zero /\ In (SA 3) (s_post ev taken_late).
Proof. assert (R : Runs_rec ev run srv taken_late) by runs. split; [tok|]. split; [exact (proj2 (acc_one ev run srv wr ar came_ taken_late eq_refl eq_refl R))|]. split; [reflexivity|cbn; auto]. Qed.

(** ** Turned away, started again, sent again *)
Definition refused : session ev := Session ev [CQ 0 7; CW 3] false [] [CQ 0 7; CW 3; SA 3; SW 2; CR 2; CU 0] true.
Theorem refused_ok : TOk ev srv rc refused /\ Runs_rec ev run srv refused /\ Faithful ev srv wr ar refused /\ delivered ev wr refused = [3; 4; 5] /\
  record ev srv refused = [[CQ 0 7; CW 3]; [CQ 0 7; CW 3; SA 3; SW 2; CR 2; CU 0]].
Proof.
  assert (R : Runs_rec ev run srv refused) by runs. split; [tok|]. split; [exact R|]. split; [exact (rej_fresh ev run srv wr ar sw rc cl_only_ sv_only_ came_ refused eq_refl eq_refl R)|]. split; reflexivity.
Qed.
Theorem refused_resent : Resent ev srv nat ask refused 0 0 /\ (forall e k, In e (cl ev srv (s_pre ev refused ++ s_mid ev refused)) -> ~ In k (uses e)) /\
  exists t, hd_error (record ev srv refused) = Some t /\ SKEarly.sum ev ar t = 0 /\ SKEarly.sum ev rc t = 0.
Proof.
  assert (R : Runs_rec ev run srv refused) by runs. assert (Ok : TOk ev srv rc refused) by tok.
  assert (Rs : Resent ev srv nat ask refused 0 0) by (split; [reflexivity|split; [reflexivity|exists 7; split; cbn; auto]]).
  split; [exact Rs|]. split; [exact (proj1 (resent_use ev run srv wr ar sw rc cl_only_ sv_only_ uses use_came_ nat ask refused 0 0 Ok R Rs))|].
  destruct (attempt_silent ev srv wr ar sw rc cl_only_ sv_only_ refused Ok eq_refl) as (t & E & _ & A0 & _ & R0 & _). exists t. auto.
Qed.

(** ** Turned away, and the client goes on as it was *)
Definition carried : session ev := Session ev [CQ 0 7; CW 3] false [] [CQ 1 8; CW 3; SA 3; SW 2; CR 2; CU 0] false.
Theorem carried_wrong : TOk ev srv rc carried /\ Runs_rec ev run srv carried /\ ~ Faithful ev srv wr ar carried /\ In 0 (claimed ev srv wr ar carried) /\ level_of ev wr carried 0 = Zero /\ ~ In 0 (delivered ev wr carried).
Proof.
  assert (R : Runs_rec ev run srv carried) by runs. split; [tok|]. split; [exact R|].
  destruct (rej_carry ev srv wr ar carried eq_refl eq_refl ltac:(vm_compute; lia) ltac:(vm_compute; lia)) as (N & I & L). split; [exact N|]. split; [exact I|]. split; [exact L|].
  exact (carry_names_rejected ev srv wr ar carried 0 eq_refl eq_refl I ltac:(vm_compute; lia)).
Qed.

(** ** Taken, answered 425, asked again after *)
Definition too_early : session ev := Session ev [CQ 0 7; CW 3] true [SA 3; SW 2] [CR 2; CQ 1 7; CW 3; SA 3; SW 2; CR 2; CU 1] false.
Theorem too_early_ok : TOk ev srv rc too_early /\ Faithful ev srv wr ar too_early /\ level_of ev wr too_early 3 = One /\ ask (whole ev too_early) 0 7 /\ ask (whole ev too_early) 1 7.
Proof. assert (R : Runs_rec ev run srv too_early) by runs. split; [tok|]. split; [exact (proj2 (acc_one ev run srv wr ar came_ too_early eq_refl eq_refl R))|]. split; [reflexivity|]. split; cbn; unfold ask; cbn; tauto. Qed.

(** ** Cut, not turned away *)
Definition cut : list ev := [CQ 0 7; CW 3; SA 3].
Theorem cut_not_attempt : run cut /\ forall s, TOk ev srv rc s -> s_fresh ev s = true -> hd_error (record ev srv s) <> Some cut.
Proof. split; [vm_compute; reflexivity|]. exact (not_attempt ev srv wr ar sw rc cl_only_ sv_only_ cut ltac:(vm_compute; lia)). Qed.
