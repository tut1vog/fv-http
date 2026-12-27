(** RFC 9112 §§2-9. Acceptance, rejection, waiting and incomplete
    input. Lift the HFServerRead classification to FramedRequest.
    Method semantics and final application responses are a later stage. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response SpRun Mono
  HFContext HFOctets HFWaits HFServerRead HFGiven HFH1Detail HFIngress.
Import ListNotations.

Definition incomplete x :=
  ~ exists q r c, FramedRequest strict x q r c.
Definition impossible x :=
  ~ exists more q r c, FramedRequest strict (x ++ more) q r c.
Definition chunk_status (state : bytes -> Prop) x :=
  exists m t minor fs data, Head lenient_req x (m,t,(1,minor)) fs data /\
    field_values s_transfer_encoding fs <> [] /\ state data.
Definition may_wait x :=
  incomplete x /\ (HeadEnded x -> HeadValid x) /\ ~ HeadDead x /\
  ~ chunk_status ChunksDead x /\ ~ HeadEarlyBad x /\ ~ chunk_status ChunksOver x.
Definition missing_host x :=
  exists q r c, FramedRequest lenient_req x q r c /\
    match effective_authority q with Some a => host_of a = [] | None => True end.

(** Preserve the existing separate grounds for rejection, replacing
    only the predicates that ask whether a request can still arrive.
    [Stopped] includes the first detectable mandatory-error priority. *)
Definition grounds x st :=
  ((st = 400 \/ (st = 505 /\ UnsupportedVersion x) \/ (st = 501 /\ UnknownCoding x)) /\
    impossible x /\ (Must400 x -> st = 400))
  \/ (st = 411 /\ LengthRequired x)
  \/ (st = 301 /\ BadRequestLine x)
  \/ (st = 400 /\ missing_host x)
  \/ (st = 501 /\ UnimplementedMethod x)
  \/ (st = 417 /\ ExpectOther x)
  \/ (st = 408 /\ incomplete x)
  \/ limit st.
Definition refusal lim lv x st :=
  grounds x st /\
  (limit st -> Stopped lim st x) /\
  (Only400 x -> st = 400 \/ limit st) /\
  (st = 408 -> may_wait x) /\
  (obeys lv Should -> forall rest, x = CR :: LF :: rest ->
    impossible rest \/ grounds rest st).

Inductive decision lim lv e x : sverdict -> Prop :=
| Read q r c : FramedRequest lenient_req x q r c -> decision lim lv e x (SRead q r c)
| Reject st : refusal lim lv x st -> decision lim lv e x (SRefuse (Some st))
| Wait : e = EOpen -> may_wait x -> decision lim lv e x SWait
| Incomplete a : e <> EOpen -> incomplete x -> ReqBegun lv x ->
    (a = None \/ a = Some 400 \/ a = Some 408) -> (Only400 x -> a = Some 400) ->
    decision lim lv e x (SRefuse a)
| Idle : e <> EOpen -> blank x = true -> decision lim lv e x SEnd.

Theorem complete_head x q rest close :
  FramedRequest lenient_req x q rest close -> HeadValid x.
Proof.
  intros H. destruct H as [x m t a n fs u b tr r f c H V K O C B P]. subst.
  exists m,t,n,fs,u,f. repeat split; auto. eapply Body_framing; eauto.
Qed.
Theorem read_safe lim lv e x q rest close :
  decision lim lv e x (SRead q rest close) -> ~ Only400 x.
Proof.
  intros D. inversion D; subst.
  match goal with R : FramedRequest _ _ _ _ _ |- _ =>
    destruct (proj1 (req_part_head _) (complete_head _ _ _ _ R)) as [h A];
    exact (req_part_not_400 _ _ _ A)
  end.
Qed.
Theorem response_priority lim lv e x a :
  Only400 x -> decision lim lv e x (SRefuse a) ->
  a = Some 400 \/ exists st, a = Some st /\ limit st /\ Stopped lim st x.
Proof.
  intros O D. inversion D as [|st [_ [L [P _]]]| |a' _ _ _ _ C|]; subst;
    [|left; exact (C O)]. destruct (P O) as [->|K]; [auto|right; eauto].
Qed.
Theorem seen_first lim lv e x y a :
  Only400 x -> (forall st u z, x = u ++ z -> limit st -> ~ lim st u) ->
  decision lim lv e (x ++ y) (SRefuse a) -> a = Some 400.
Proof.
  intros O F H.
  destruct (response_priority _ _ _ _ _ (only_400_more x y O) H)
    as [E|(st & _ & L & u & z & E & R & N)]; [exact E|exfalso].
  destruct (Nat.le_gt_cases (length u) (length x)) as [K|K].
  - apply (F st u (skipn (length u) x)); [|exact L|exact R].
    pose proof (f_equal (firstn (length u)) E) as X.
    rewrite !firstn_app, Nat.sub_diag, firstn_all in X.
    replace (length u - length x) with 0 in X by lia.
    cbn [firstn] in X. rewrite !app_nil_r in X. rewrite <- X at 1. symmetry. apply firstn_skipn.
  - apply N. pose proof (f_equal (firstn (length u)) E) as X.
    rewrite !firstn_app, Nat.sub_diag, firstn_all in X.
    rewrite firstn_all2 in X by lia. cbn [firstn] in X. rewrite app_nil_r in X.
    rewrite <- X. apply only_400_more. exact O.
Qed.
Theorem cannot_wait lim lv e x :
  decision lim lv e x SWait -> e = EOpen /\ incomplete x /\
    ~ chunk_status ChunksDead x /\ ~ chunk_status ChunksOver x.
Proof. intros D. inversion D; subst. unfold may_wait in *. tauto. Qed.
Theorem arrived lim lv e x q rest close :
  FramedRequest strict x q rest close -> ~ decision lim lv e x SWait.
Proof.
  intros F D. destruct (cannot_wait _ _ _ _ D) as [_ [N _]].
  apply N. eauto.
Qed.
