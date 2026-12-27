(** RFC 9112 §§6, 9. Transport a completed ingress log to the
    decision cursor. This is a replay of consumed boundaries, not a
    claim that a streaming implementation waited for the whole input. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Mono Response HFContext HFServerRead
  HFSeq HFServerConn HFClientConn HFConn HFInterleave HFH1Detail HFIngress
  HFIngressRun HFIngressDecision HFIngressDecisionRun.
Import ListNotations.

Section Replay.
Variable decode : list field -> bytes -> bytes -> Prop.
Variable stays : request -> handling -> Prop.
Variable px : bool.
Variable refuse : request -> Prop.
Variable established : request -> handling -> Prop.
Variable lim : limits.
Variable lv : level.
Variable by_head : request -> resp -> Prop.

Definition next_read := HFIngressDecisionRun.move decode stays px refuse
    established lim lv by_head.
Inductive trace : state -> list event -> state -> Prop :=
| EmptyTrace s : trace s [] s
| MoreTrace s ev u evs t : next_read s ev u -> trace u evs t ->
    trace s (ev :: evs) t.
Lemma reached s es t :
  trace s es t -> reachable decode stays px refuse established s ->
  reachable decode stays px refuse established t.
Proof.
  induction 1; [auto|]. intro R. apply IHtrace. eapply preserves; eauto.
Qed.

Definition events (rs : list record) := map (fun r => Process (fst r) (snd r)) rs.
Lemma replay_more x rs z :
  prefix decode stays px refuse x rs z ->
  forall input old, exists m, m <> Tunnel /\
    trace (State input old x Open) (events rs) (State input (old++rs) z m).
Proof.
  induction 1 as [z|p x q r c how rest z W F E M P IH]; intros u h.
  - exists Open. rewrite app_nil_r. split; [discriminate|constructor].
  - assert (D : decision lim lv EOpen x (SRead q r c)).
    { apply Read. eapply request_mono; [apply profile_le_lenient_req; exact W|exact F]. }
    destruct rest as [|a rs].
    + inversion P; subst. exists Ended. split; [discriminate|].
      econstructor; [|constructor]. eapply Handle; [exact D|exact E|exact I|discriminate].
    + destruct (IH u (h++[(q,how)])) as (m&N&T).
      exists m. split; [exact N|]. rewrite <-app_assoc in T.
      econstructor; [|exact T]. eapply Handle; [exact D|exact E|apply M; discriminate|discriminate].
Qed.

Theorem replay x rs z :
  prefix decode stays px refuse x rs z ->
  exists m, m <> Tunnel /\
    trace fresh (BytesIn x :: events rs) (State x rs z m) /\
    reachable decode stays px refuse established (State x rs z m).
Proof.
  intros P. destruct (replay_more _ _ _ P x []) as (m&N&T).
  assert (R : trace fresh (BytesIn x :: events rs) (State x rs z m)).
  { econstructor; [|exact T]. exact (Arrival _ _ _ _ _ _ _ _ [] [] [] x). }
  exists m. split; [assumption|]. split; [assumption|eapply reached; [exact R|constructor]].
Qed.
End Replay.

Section Logged.
Variable decode : list field -> bytes -> bytes -> Prop.
Variable stays : request -> handling -> Prop.
Variable refuse : request -> Prop.

Inductive accepted : list entry -> list record -> Prop :=
| none_read : accepted [] []
| one_more q d l rs :
    compatible q -> decoded_method decode q d ->
    (l <> [] -> stays q (Accepted d)) ->
    accepted l rs -> accepted (Took q :: l) ((q,Accepted d)::rs).

Lemma logged px lim lv x l m z :
  Sequence px lim lv x l m z ->
  forall rs, accepted l rs -> prefix decode stays px refuse x rs z.
Proof.
  induction 1; intros rs A; inversion A; subst; try apply Finished.
  - eapply Consume with (p:=lenient_req) (c:=c) (r:=r).
    + reflexivity.
    + apply common; assumption.
    + assumption.
    + intro N. split; [assumption|].
      match goal with G : _ <> [] -> stays _ _ |- _ =>
        apply G; intros ->; match goal with U : accepted [] _ |- _ => inversion U; subst; contradiction end
      end.
    + auto.
  - match goal with G : accepted [] _ |- _ => inversion G; subst end.
    eapply Consume with (p:=lenient_req) (c:=c) (r:=r);
      [reflexivity|apply common; assumption|assumption|contradiction|constructor].
Qed.

Definition recorded (cfg : scfg) (s : sconn) rs :=
  prefix decode stays (k_proxy cfg) refuse (s_all s) rs (s_in s).
Theorem server cfg s rs :
  SRun cfg sfresh s -> accepted (s_log s) rs -> recorded cfg s rs.
Proof. intro R. eapply logged. exact (server_log _ _ R). Qed.

End Logged.

Theorem both da sa ra db sb rb p a b front back :
  run p a b -> accepted da sa (s_log (writer a)) front ->
  accepted db sb (s_log (writer b)) back ->
  recorded da sa ra (srv (down p)) (writer a) front /\
  recorded db sb rb (srv (up p)) (writer b) back /\ aligned p a b.
Proof.
  intros R F B. destruct (connections _ _ _ R) as [D U].
  destruct (conn_ends _ _ _ _ D) as (_&L&_).
  destruct (conn_ends _ _ _ _ U) as (_&K&_).
  split; [exact (server _ _ _ _ _ _ L F)|]. split; [exact (server _ _ _ _ _ _ K B)|].
  now apply correspondence.
Qed.
