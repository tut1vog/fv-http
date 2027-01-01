(** * FS-III-A, FS-F13: a connection that conforms, and the server it is of

    Three things are told apart: one connection follows the rules that are
    modelled ([FSH3Conf.Conf]); it is of a server whose early responses do
    not depend on what has not come; its messages are right (FS54).

    - [Good]: a server that is independent ([FSH3Early.Independent]) and
      each of whose acts conforms, whatever came before;
    - [served]: every connection in which the server conforms, with any
      sources, is one of such a server, which besides never has a choice
      ([One_way]).  So "it is of an independent server", said of one
      connection, adds nothing to [Conf].  The second thing says something
      only of ALL that a server does: for that, take [B] with [Good] and
      speak of every execution in [B];
    - [ahead_served]: so the connection of R5, [FSH3Use.ahead_], is one of
      an independent server, with the source and the use right; that server
      gives the same answer whatever the client goes on to write; and SD
      2.1 calls the execution a desync. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFHpackWire HFXH3Free HFXH3Units HFXH3Plays HFXH3JointEx HFXH3End HFXBackH3 HXMade3 HSH3Fit HFXPairEx TRConn3 TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSH3Local FSH3Conf FSH3Runs FSH3Stage FSH3Early FSH3Peek FSH3Use.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition Good (v : level) (r : timing) (cfg : config) (B : list sev -> Prop) : Prop := Server B /\ Independent B /\
  forall h e, B (h ++ [e]) -> acts e = true -> EndConf v r cfg AtServer (own AtServer (wire (h ++ [e]))).
Definition One_way (B : list sev -> Prop) : Prop := forall h e e', B (h ++ [e]) -> B (h ++ [e']) -> acts e = true -> acts e' = true -> e = e'.
Lemma shows_act s e : acts e = true -> shows s e = [Did e].
Proof. destruct e as [[src|n c|[[[] i txt u fs|[] i m|[] i txt u|[] op j|[] i|[] i|[] i|[] y|[]]|[] i|[] i]]|i]; intros A; try reflexivity; discriminate A. Qed.
Lemma seen_grows a e l : acts e = true -> seen (a ++ e :: l) <> seen a.
Proof.
  intros A E. unfold seen in E. rewrite seen_app_ in E. cbn [seen_] in E. rewrite (shows_act _ _ A) in E. apply (f_equal (@List.length _)) in E. rewrite length_app in E. cbn in E. lia.
Qed.
Lemma seen_once h a1 e1 b1 a2 e2 b2 : h = a1 ++ e1 :: b1 -> h = a2 ++ e2 :: b2 -> acts e1 = true -> acts e2 = true -> seen a1 = seen a2 -> e1 = e2.
Proof.
  intros -> E A1 A2 S. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]); destruct l as [|x l].
  - now injection E2. - injection E2 as <- _. rewrite E1 in S. now destruct (seen_grows a2 e2 l A2).
  - now injection E2. - injection E2 as <- _. rewrite E1 in S. now destruct (seen_grows a1 e1 l A1).
Qed.
Definition as_in (h : list sev) (v : list sight) (e : sev) : Prop := exists a b, h = a ++ e :: b /\ seen a = v /\ acts e = true.
Theorem served v r cfg h s : SRun h s -> EndConf v r cfg AtServer (own AtServer (wire h)) -> exists B, Good v r cfg B /\ One_way B /\ B h.
Proof.
  intros R C. exists (Obeys (as_in h)). destruct (obeys_server (as_in h)) as [Sv Id]. split; [split; [exact Sv|split; [exact Id|]]|split].
  - intros g e ((s' & R') & O) A. destruct (O g e [] eq_refl A) as (a & b & E & Sn & _). destruct (srun_front _ _ _ R') as (s1 & R1). rewrite E in R, C. destruct (srun_front _ _ _ R) as (s2 & R2).
    apply (duty_blind _ _ _ _ _ _ _ _ R2 R1 Sn). apply (end_front _ _ _ _ _ (own AtServer (wire b))). rewrite <- own_app, <- wire_app, <- app_assoc. exact C.
  - intros g e e' (_ & O) (_ & O') A A'. destruct (O g e [] eq_refl A) as (a & b & E & S1 & _), (O' g e' [] eq_refl A') as (a' & b' & E' & S2 & _). apply (seen_once _ _ _ _ _ _ _ E E' A A'). congruence.
  - split; [now exists s|]. intros a e b E A. now exists a, b.
Qed.
Corollary conf_served v r cfg m s : MRun m s -> Conf v r cfg (under m) -> exists B, Good (v AtServer) r cfg B /\ One_way B /\ B (map SOf m).
Proof. intros M (_ & C). destruct (mrun_s _ _ M) as [R E]. apply (served _ _ _ _ _ R). unfold wire. rewrite E. apply C. Qed.

(** ** The connection of R5 *)
Definition ahead_m : list mev := inner ahead_x.
Definition ahead_come : list sev := map SOf (firstn (len greet + 2) ahead_m).
Definition ahead_say : list sev := map SOf (firstn 4 (skipn (len greet + 2) ahead_m)).
Theorem ahead_served v : exists B, Good (v AtServer) ByteG plain B /\ One_way B /\ B (map SOf ahead_m) /\ wire (map SOf ahead_m) = ahead_ /\
  (Own_stream ahead_m /\ By_stream ahead_x /\ Desync_plus ahead_x) /\
  ahead_say = [SOf (MMake (Some 0)); SOf (MPut 0 (say_h 0)); SOf (MPut 0 (say_d 0)); SOf (MConn (fin_ 0))] /\ B (ahead_come ++ ahead_say) /\
  forall more s, SRun (ahead_come ++ more) s -> forallb hidden more = true -> B ((ahead_come ++ more) ++ ahead_say).
Proof.
  destruct (ahead_there v) as (((s & W) & C) & E & O & U & _ & _ & D). pose proof (wrun_m _ _ W) as M. destruct (conf_served v ByteG plain ahead_m s M C) as (B & G & F & H). exists B.
  assert (Cut : map SOf ahead_m = (ahead_come ++ ahead_say) ++ map SOf (skipn 4 (skipn (len greet + 2) ahead_m))) by (unfold ahead_come, ahead_say; now rewrite <- !map_app, <- app_assoc, !firstn_skipn).
  destruct G as (Sv & Id & K). assert (H1 : B (ahead_come ++ ahead_say)) by (rewrite Cut in H; exact (sv_front _ Sv _ _ H)). pose proof (sv_front _ Sv _ _ H1) as H0.
  split; [exact (conj Sv (conj Id K))|]. split; [exact F|]. split; [exact H|]. split; [unfold wire, ahead_m; rewrite (proj2 (mrun_s _ _ M)); exact E|]. split; [auto|]. split; [vm_compute; reflexivity|]. split; [exact H1|].
  intros more s' R Q. destruct (not_sent_blind B Sv Id ahead_come more ahead_say s' H0 R Q ltac:(vm_compute; reflexivity)) as [_ I]. apply I. exact H1.
Qed.
(** Two ways to go on, with different requests: both are executions, both
    of the same server, and it gives the one answer. *)
Definition goes_on (c : byte) (q : request) : list sev := map SOf (map MConn (say_q 0 c q)).
Lemma goes_on_runs c q : goes_c ((greet ++ [strange; CX (XArrive AtClient 0 2)]) ++ say_q 0 c q) = true -> exists s, SRun (ahead_come ++ goes_on c q) s.
Proof.
  intros G. assert (E : ahead_come = of_c (greet ++ [strange; CX (XArrive AtClient 0 2)])) by (vm_compute; reflexivity). rewrite E. unfold goes_on. change (map SOf (map MConn (say_q 0 c q))) with (of_c (say_q 0 c q)). unfold of_c. rewrite <- !map_app. eexists. exact (proj1 (of_c_run _ G ltac:(reflexivity))).
Qed.
Theorem ahead_twice v : exists B, Good (v AtServer) ByteG plain B /\ One_way B /\ B (map SOf ahead_m) /\ B ((ahead_come ++ goes_on x61 qa) ++ ahead_say) /\ B ((ahead_come ++ goes_on x62 qb) ++ ahead_say) /\ qa <> qb.
Proof.
  destruct (ahead_served v) as (B & G & F & H & _ & _ & _ & _ & M). exists B. split; [exact G|]. split; [exact F|]. split; [exact H|].
  destruct (goes_on_runs x61 qa ltac:(vm_compute; reflexivity)) as (s1 & R1), (goes_on_runs x62 qb ltac:(vm_compute; reflexivity)) as (s2 & R2).
  split; [exact (M _ _ R1 eq_refl)|]. split; [exact (M _ _ R2 eq_refl)|]. vm_compute. discriminate.
Qed.
