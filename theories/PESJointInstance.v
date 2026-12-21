(** * PES-F04: an instance of the two-sided theorem in which both sides
    change state

    [PESJoint.pes48_instance] instantiates PES48 with a stateless writer.
    This file gives a synthetic writer whose output depends on its
    history, pairs it with the stateful reader [two_req strict] of PES21,
    and builds a two-sided execution in which the writer state and the
    reader state both change and the back end commits two different
    messages.  It resolves PES-O20.  The components are abstract and
    synthetic; they model no product.

    - PES-F04a [wh], [wh_not_stateless]: the writer writes [w_ok]
      (target [/]) on its first input and [w_b] (target [/b]) on every
      later one.  Its observations are not those of any stateless
      writer ([P3Core.SStateless]).
    - PES-F04b [wh_contract], [wh_wout]: [WSContract wh qw_ok]; the
      writer's language [WOut wh] is exactly [{w_ok, w_b}].
    - PES-F04c: the reader is [two_req strict] ([PESState.two_req_contract]);
      compatibility is [compatB_ok strict] ([CompatB strict qw_ok]).
    - PES-F04d [jh], [jh_exec]: a [JExec] of six steps: write, deliver,
      read, write, deliver, read.  The writer moves false -> true, the
      reader moves false -> true, then closes.
    - PES-F04e [pesf04]: [pes48] on [jh]: [SDSafeSt], [Attr], [SObs].
    - PES-F04f [pesf04_history]: the two commits differ, they come from
      two different writer states on the same input, and the second
      commit is attributed to the state reached after the first input.

    - PES-F05 [pesf05_contract_not_compat]: the direction of
      [PESJoint.pes46].  A writer contract alone gives no compatibility:
      [ws2] meets [WSContract] with the bound [{w_ok, w_short}], and
      [CompatB strict (WOut ws2)] fails.

    No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDCorrespondence SDSyntax SDCarrier SDH1 SDMsg SDTrans SDGeneric SDGenericH1 SDTransChain SDAudit SDConsolidate.
From FvHttp Require Import ILCore ILExec ILSender ILSD PESH1 PESWriter INVCore P3Core P3Embed PESState PESJoint.
Import ListNotations.

Local Abbreviation St := (st byte qwrite V).

(** ** PES-F04a: a writer whose output depends on its history *)

Definition w_b : qwrite := mkQw hex [x47] [x2f; x62] [([x48; x6f; x73; x74], [x61])] QLen [].

Lemma w_b_ok : qw_ok w_b.
Proof. split; [exact hex_hx_ok|]. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

Lemma w_ok_b : w_ok <> w_b.
Proof. discriminate. Qed.

Definition wh : @SP unit qwrite :=
  {| sp_st := bool; sp_init := fun s => s = false;
     sp_step := fun s _ w s' => s' = true /\ w = if s then w_b else w_ok |}.

Theorem wh_not_stateless : ~ SStateless wh.
Proof.
  intros (R & H).
  assert (O2 : SObs wh [tt; tt] [w_ok; w_b]).
  { exists false. split; [reflexivity|]. apply (SCons wh false tt w_ok true); [split; reflexivity|].
    apply (SCons wh true tt w_b true); [split; reflexivity|constructor]. }
  apply H in O2. inversion O2 as [|x y xs ys _ F2 E1 E2]; subst. inversion F2 as [|x y xs ys Rb _ E1 E2]; subst.
  assert (O1 : SObs wh [tt] [w_b]) by (apply H; constructor; [exact Rb|constructor]).
  destruct O1 as (s & I & Rn). cbn in I. subst s. inversion Rn as [|s x o s' xs os (_ & E) _ E1 E2]; subst.
  exact (w_ok_b (eq_sym E)).
Qed.

(** ** PES-F04b: the writer contract and the writer's language *)

Theorem wh_contract : WSContract wh qw_ok.
Proof.
  exists (fun _ => True). split; [intros; exact Logic.I|]. split; [intros; exact Logic.I|].
  intros s x w s' _ (_ & E). apply sat_ext. subst w. destruct s; [exact w_b_ok|exact w_ok_ok].
Qed.

Theorem wh_wout w : WOut wh w <-> w = w_ok \/ w = w_b.
Proof.
  assert (Rt : WReach wh true).
  { apply (RNext _ _ _ _ false (tt, w_ok) true); [exact (RInit _ _ _ _ false eq_refl)|split; reflexivity]. }
  split.
  - intros (s & x & s' & _ & _ & E). destruct s; [right|left]; exact E.
  - intros [->| ->].
    + exists false, tt, true. split; [exact (RInit _ _ _ _ false eq_refl)|split; reflexivity].
    + exists true, tt, true. split; [exact Rt|split; reflexivity].
Qed.

(** ** PES-F04d: the execution *)

Definition n1 : nat := length (qw_bytes w_ok).
Definition n2 : nat := length (qw_bytes w_b).
Definition o1 : outcome := spec strict (qw_bytes w_ok).
Definition o2 : outcome := close_after (spec strict) (qw_bytes w_b).
Definition v1 : V := ([x47], [x2f], []).
Definition v2 : V := ([x47], [x2f; x62], []).

Definition t0 : St := CompTrace.init byte qwrite V.
Definition t1 : St := @CompTrace.St byte qwrite V [w_ok] [] false 0 [] 0 false.
Definition t2 : St := @CompTrace.St byte qwrite V [w_ok] [] false n1 [] 0 false.
Definition t3 : St := @CompTrace.St byte qwrite V [w_ok] [] false n1 [v1] n1 false.
Definition t4 : St := @CompTrace.St byte qwrite V [w_ok; w_b] [] false n1 [v1] n1 false.
Definition t5 : St := @CompTrace.St byte qwrite V [w_ok; w_b] [] false (n1 + n2) [v1] n1 false.
Definition t6 : St := @CompTrace.St byte qwrite V [w_ok; w_b] [] false (n1 + n2) [v1; v2] (n1 + n2) true.

Local Abbreviation J := (mkJ wh (two_req strict)).

Definition j0 := J t0 false false [] [].
Definition j1 := J t1 true false [tt] [w_ok].
Definition j2 := J t2 true false [tt] [w_ok].
Definition j3 := J t3 true true [tt] [w_ok].
Definition j4 := J t4 true true [tt; tt] [w_ok; w_b].
Definition j5 := J t5 true true [tt; tt] [w_ok; w_b].
Definition j6 := J t6 true true [tt; tt] [w_ok; w_b].

Definition jh : list (JSt wh (two_req strict)) := [j6; j5; j4; j3; j2; j1; j0].

Lemma avl_t2 : avl t2 = qw_bytes w_ok.
Proof. vm_compute. reflexivity. Qed.

Lemma avl_t5 : avl t5 = qw_bytes w_b.
Proof. vm_compute. reflexivity. Qed.

Theorem jh_exec : JExec wh (two_req strict) jh.
Proof.
  assert (E1 : omr o1 (avl t2) = MAcc v1 [] false) by (vm_compute; reflexivity).
  assert (E2 : omr o2 (avl t5) = MAcc v2 [] true) by (vm_compute; reflexivity).
  unfold jh.
  apply JXStep with (e := ERead qwrite); [apply JXStep with (e := EDeliver qwrite (n1 + n2));
    [apply JXStep with (e := EWrite qwrite w_b); [apply JXStep with (e := ERead qwrite);
      [apply JXStep with (e := EDeliver qwrite n1); [apply JXStep with (e := EWrite qwrite w_ok);
        [apply JXInit; reflexivity|]|]|]|]|]|].
  - apply (JWrite wh (two_req strict) t0 false false [] [] tt w_ok true t1); [split; reflexivity|].
    exact (SWrite byte qwrite V qw_bytes AllW (fun _ => MMore) t0 w_ok Logic.I eq_refl).
  - apply (JBack wh (two_req strict) t1 true false [tt] [w_ok] (EDeliver qwrite n1) t2 false); [exact Logic.I|].
    apply SOther; [discriminate|]. apply (SDeliver byte qwrite V qw_bytes AllW (fun _ => MMore) t1 n1); vm_compute; lia.
  - change j3 with (J t3 true (if goes_on hcont o1 then true else false) [tt] [w_ok]).
    apply (JBack wh (two_req strict) t2 true false [tt] [w_ok] (ERead qwrite) t3); [exact Logic.I|].
    apply (SRead (two_req strict) AllW t2 false o1 true t3); [split; reflexivity|].
    pose proof (SReadAcc byte qwrite V qw_bytes AllW (omr o1) t2 v1 [] false eq_refl E1) as H. vm_compute in H |- *. exact H.
  - apply (JWrite wh (two_req strict) t3 true true [tt] [w_ok] tt w_b true t4); [split; reflexivity|].
    exact (SWrite byte qwrite V qw_bytes AllW (fun _ => MMore) t3 w_b Logic.I eq_refl).
  - apply (JBack wh (two_req strict) t4 true true [tt; tt] [w_ok; w_b] (EDeliver qwrite (n1 + n2)) t5 true); [exact Logic.I|].
    apply SOther; [discriminate|]. apply (SDeliver byte qwrite V qw_bytes AllW (fun _ => MMore) t4 (n1 + n2)); vm_compute; lia.
  - change j6 with (J t6 true (if goes_on hcont o2 then true else true) [tt; tt] [w_ok; w_b]).
    apply (JBack wh (two_req strict) t5 true true [tt; tt] [w_ok; w_b] (ERead qwrite) t6); [exact Logic.I|].
    apply (SRead (two_req strict) AllW t5 true o2 true t6); [split; reflexivity|].
    pose proof (SReadAcc byte qwrite V qw_bytes AllW (omr o2) t5 v2 [] true eq_refl E2) as H. vm_compute in H |- *. exact H.
Qed.

(** ** PES-F04e: PES48 on the execution *)

Theorem pesf04 :
  SDSafeSt t6 (map (j_es _ _) jh) /\ Attr wh (two_req strict) j6 /\ SObs wh [tt; tt] [w_ok; w_b].
Proof.
  exact (pes48 wh (two_req strict) qw_ok (fun _ => strict) strict j6 _ wh_contract (two_req_contract strict)
           (compatB_ok strict) jh_exec).
Qed.

(** ** PES-F04f: the history dependence is real *)

Theorem pesf04_history :
  s_got _ _ _ t6 = [v1; v2] /\ v1 <> v2 /\
  (* both sides change state along the execution *)
  j_w _ _ j0 <> j_w _ _ j6 /\ j_r _ _ j0 <> j_r _ _ j6 /\
  (* the same input, two writer states, two different outputs *)
  sp_step wh false tt w_ok true /\ sp_step wh true tt w_b true /\ w_ok <> w_b /\
  (* the second commit comes from the writer state reached after the first input *)
  (forall w0 s x w s', sp_init wh w0 -> WRun wh w0 [tt] [w_ok] s -> sp_step wh s x w s' -> qw_view w = v2 ->
     s = true /\ w = w_b) /\
  ~ SStateless wh.
Proof.
  split; [reflexivity|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|].
  split; [split; reflexivity|]. split; [split; reflexivity|]. split; [exact w_ok_b|]. split; [|exact wh_not_stateless].
  intros w0 s x w s' _ R (_ & E) _.
  assert (Hs : s = true).
  { assert (G : forall s0 xs os s1, WRun wh s0 xs os s1 -> xs <> [] -> s1 = true).
    { intros s0 xs os s1 R1. destruct R1 as [|? ? ? ? ? ? ? _ (St & _)]; [intros N; contradiction (N eq_refl)|intros _; exact St]. }
    exact (G _ _ _ _ R ltac:(discriminate)). }
  subst s. split; [reflexivity|exact E].
Qed.

(** ** PES-F05: a writer contract alone does not give compatibility *)

Theorem pesf05_contract_not_compat :
  WSContract ws2 (fun w => w = w_ok \/ w = w_short) /\ ~ CompatB strict (WOut ws2).
Proof.
  split.
  - exists (fun _ => True). split; [intros; exact Logic.I|]. split; [intros; exact Logic.I|].
    intros s x w s' _ (_ & E). apply sat_ext. subst w. destruct s; [right|left]; reflexivity.
  - intros Cb. destruct contract_not_compat as (_ & _ & _ & Nc). apply Nc.
    apply (compatB_antitone strict (WOut ws2)); [|exact Cb]. intros w ->.
    exists true, tt, true. split; [|split; reflexivity].
    apply (RNext _ _ _ _ false (tt, w_ok) true); [exact (RInit _ _ _ _ false eq_refl)|split; reflexivity].
Qed.
