(** * DELTA-O72-A (file OuterSeenWit): a client of no strict sending, in the
      joint execution, as a connection of [OuterConn]

    [seen_beside]: an execution of [OuterWorld.phist_o] with nginx between
    the client and the origin.  The client says that it has a request of the
    grammar, whose body is in chunks, and asks for 100 (Continue).  It sends
    the head, and then a line that is no chunk.  nginx, which has read the
    head, has written 100 (Continue); the client has got it, and has used it
    by RFC 9112.

    - no request of a strict sender begins with what it has sent
      ([never_strict]), whatever may follow;
    - it has no mark of its own on that connection, so nothing is asked of the
      boundary of its request with nginx;
    - of the response all is asked that is asked of any client: each of the 25
      octets is on record as made by nginx for the request that it reads and
      as used for just that one, and nothing is off.

    The octets are of this model only, and no program was run.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Exec Main TRDesync TRRelay.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RSer RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal NgxRefuse NgxBodies NgxChunkNormal.
From DMJoint Require Import PairRun PairTwo.
From DMJoint Require ReqAgree.
From DMAttr Require LineCuts OuterConn.
From IVPair Require Import PoolView PoolLoans PoolWorld WholeWit PoolRefuse RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld OuterFacts OuterSides OuterTwo.
From IVWhole Require Import OuterSeen.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation No_ := (fun _ : SE.kept => False).
Local Abbreviation Lo_ := (fun _ : SE.copied => False).

(** A line that is no chunk: G is no digit of a size. *)
Definition junk : bytes := Eval vm_compute in zoct [71; 13; 10]%Z.
Definition sends_junk : list xdo := ((xhead ++ [ExGets s100]) ++ [ExUses (Some 0) (Some r100) 0 25 false MSend]) ++ [ExSends junk].
Theorem never_strict w q c : ~ ReqOctets strict ((bexpect ++ junk) ++ w) q c.
Proof.
  intros (_ & R). specialize (R []). destruct (Main.spec_complete _ _ _ _ _ R) as (r & k & E & _). rewrite app_nil_r in E. unfold bexpect, junk in E. cbn [app] in E. vm_compute in E. discriminate E.
Qed.

Theorem seen_beside (ro : rrole) (lv : level) : exists h M, phist_o (fun _ => by_rfc (cw ro lv)) cdh cdr hostb h M /\ let w := h M in let t := seen_on cdh (side_o w 0) (o_ev w 0) (mute (o_ev w 0)) true in
  o_ev w 0 = sends_junk /\ sent (o_ev w 0) = bexpect ++ junk /\ s_wire (side_o w 0) = s100 /\
  (* a connection of [OuterConn], with nothing of the client's own intent *)
  OC.orun t /\ OC.mine t = [] /\ ~ OC.Request_off t /\
  (* each octet is used for the request 0 of nginx, and was made for it *)
  (forall p, p < 25 -> OC.takes_for t tt p 0 /\ OC.made_for t tt p (true, 0)) /\
  ~ TRRelay.Desync_on (OC.oside t) /\ ~ OC.Unsure t.
Proof.
  set (rd := fun _ : nat => by_rfc (cw ro lv)). assert (Le : Lets rd) by exact (lets_rfc (fun _ => cw ro lv)).
  destruct (hundred_side No_ Lo_) as (a & b & Za & Sb & Gb & Lb & _ & Wb & Rb & Li & _). fold cdh in Za, Sb.
  destruct (beside rd cdh cdr hostb xhead ow0 0 b Le (first_base rd _ _ _) (conj eq_refl eq_refl) ltac:(repeat constructor) (CsS _ _ _ _ Za Sb)) as (w1 & S1 & E1 & C1 & _); [apply cover_flat; [rewrite Gb; vm_compute; reflexivity|exact Lb]|].
  assert (D1 : side_o w1 0 = b) by (unfold side_o; rewrite C1; reflexivity).
  destruct (cl_go rd cdh cdr hostb w1 0 (ExGets s100)) as (w2 & S2 & E2 & P2 & _); [rewrite E1, D1, Wb; split; [reflexivity|split; [reflexivity|exists []; reflexivity]]|exact Logic.I|]. rewrite E1 in E2.
  destruct (cl_go rd cdh cdr hostb w2 0 (ExUses (Some 0) (Some r100) 0 25 false MSend)) as (w3 & S3 & E3 & P3 & _).
  { rewrite E2. vm_compute. lia. }
  { rewrite E2. unfold rd. split; [left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists emsg, [], CKeep. split; [reflexivity|]. split; [exact (reads100 _)|]. split; vm_compute; reflexivity. }
  rewrite E2 in E3.
  destruct (cl_go rd cdh cdr hostb w3 0 (ExSends junk)) as (w4 & S4 & E4 & P4 & _); [rewrite E3; reflexivity|exact Logic.I|]. rewrite E3 in E4. change (o_ev w4 0 = sends_junk) in E4.
  destruct (first_star rd cdh cdr hostb w4) as (h & M & H & E); [exact (star_app _ _ _ _ (star_app _ _ _ _ (star_app _ _ _ _ S1 (star_one _ _ _ S2)) (star_one _ _ _ S3)) (star_one _ _ _ S4))|].
  exists h, M. split; [exact H|]. cbv zeta. assert (D4 : side_o (h M) 0 = b) by (rewrite E, <- D1; unfold side_o; rewrite P4, P3, P2; reflexivity). assert (V4 : o_ev (h M) 0 = sends_junk) by (rewrite E; exact E4).
  assert (Ct : ReqAgree.Contracts cdh) by (apply codex_contracts; intros x []).
  pose proof (seen_run rd cdh cdr hostb Ct h M M 0 (mute (o_ev (h M) 0)) true H (le_n _) (no_marks _) (fun _ => rfc_turns rd 0 _ eq_refl)) as R.
  pose proof (mute_seen cdh h M 0 (mute (o_ev (h M) 0)) true eq_refl) as Q.
  rewrite V4, D4 in *. destruct (tell_reads (mute sends_junk) (took_marks cdh b) (wrote_marks cdh b) (len (came sends_junk)) (use_marks sends_junk sends_junk) (stopped sends_junk) (s_shut b)) as (Tm & Tt & Tw & Tu & _).
  fold (seen_on cdh b sends_junk (mute sends_junk) true) in *. set (t := seen_on cdh b sends_junk (mute sends_junk) true) in *.
  assert (Ow : wrote_marks cdh b = octs (Some 0) 25 true T.Goes_on) by (unfold wrote_marks, all_made, made_at, starts; rewrite Wb, Rb, Gb, Li; vm_compute; reflexivity).
  assert (Ot : took_marks cdh b = repeat false (len bexpect)) by (unfold took_marks, flags; rewrite Gb, Li; vm_compute; reflexivity).
  assert (Ou : use_marks sends_junk sends_junk = octs (OC.ForAsk 0) 25 true T.Goes_on) by (vm_compute; reflexivity).
  rewrite Ow in Tw. rewrite Ot in Tt. rewrite Ou in Tu.
  assert (A0 : OC.asks t 0) by (split; [exact Logic.I|rewrite Tt, repeat_length; vm_compute; lia]).
  assert (St : OC.In_step t).
  { intros p k e x N. rewrite Tu in N. apply octs_nth in N as (L & [= -> -> ->]). exists (Some 0), T.Goes_on. rewrite Tw. split; [apply octs_nth; auto|]. right. exists 0. auto. }
  destruct (OC.in_step t R St) as (A & B & C). split; [reflexivity|]. split; [reflexivity|]. split; [exact Wb|]. split; [exact R|]. split; [unfold OC.mine; rewrite Tm; apply own_mute|]. split; [exact Q|]. split; [|split; [rewrite (OC.oside_desync t R); tauto|exact C]].
  intros p L. split.
  - exists 0, (true && (S p =? 25)), T.Goes_on. split; [rewrite Tu; apply octs_nth; auto|]. split; [exact A0|reflexivity].
  - split; [reflexivity|]. exists (true && (S p =? 25)), T.Goes_on. rewrite Tw. apply octs_nth. auto.
Qed.
