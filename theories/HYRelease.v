(** One dynamic section. Capacity 64, one blocked stream. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3Fields HFH3Frames HFH3Message HFH3Lifecycle
 HFH3Examples HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackState
 HFQpackSection HFQpackDecode HFHpackWire HFQpackWire HFH3Audit HFH3RequestPath
 HFXH3Free HFXH3End HFYLocal HYDirect3 HYBasis3.
Import ListNotations.
From FvHttp Require Import HFUri HFXH3Units HYBlocked3 HYReceive3.
Import String.StringSyntax.
(** One encoder stream, one pending section. The initial capacity and
    blocked stream allowance are configuration inputs. *)
Definition literal503 := [x47] ++ B ":status" ++ [x03] ++ B "503".
Definition insert_wire := [XSay AtServer 3 [x02] (UType 2) None;
  XSay AtServer 3 literal503 (UIns ins) None; XArrive AtServer 3 13;
  XRead AtClient 3 [x02] (UType 2);XRead AtClient 3 literal503 (UIns ins)].
Definition input_log := stopped ++ map CX insert_wire.
Definition ready := input_log ++ [dec (Instruction ins)].
Definition decoded := ready ++ [dec ack].
Definition delivered_log := decoded ++ [done0].
Definition encoder_reads := flat_map (fun e => match e with
 | CX (XRead AtClient 3 x u) => [(x,u)] | _ => [] end).
Definition encoder_evidence t :=
  Units unlimited (kind0 3) (encoder_reads t) /\
  exists a b c, t = a ++ dec (Instruction ins) :: b /\
      encoder_reads a = [([x02],UType 2);(c,UIns ins)].
Definition dynamic t :=
  tokens t = [Frame h (UFrame (FHeaders block));Fields sect head503] /\
  read_unit unlimited (kind0 0) h = Some (UFrame (FHeaders block),[]) /\
  parse_section unlimited initial 0 block = Some sect /\ encoder_evidence t /\
  exists d es, steps gone (log_of t) d /\ completed 0 (log_of t) d no_push es /\
    finished_message unextended no_hop no_extra (Reply post) es NormalFin.
Definition evidence t := existsb tell t = true /\ (checked t \/ dynamic t).
Lemma release : dynamic decoded.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [repeat constructor|exists input_log,[dec ack],literal503;split;reflexivity].
  - destruct log_paths as (_ & _ & _ & _ & _ & D & _ & _ & _ & _ & C & _).
    exists clear,[Headers head503]. split; [exact D|]. split;[exact C|exact (proj2 finished)].
Qed.
Lemma run : exists s, CRun decoded s /\ CRun delivered_log s.
Proof.
  assert (X : exists s, xgo ist0 (wire ++ insert_wire) = Some s) by (eexists;vm_compute;reflexivity).
  destruct X as (s & E).
  pose proof (proj1 (xrun_c _ _ (xgo_ok _ _ E))) as R. rewrite map_app in R.
  assert (Q : exists q, CRun (map CX wire) q /\ CStep q end0 q).
  { destruct histories as (q & H & _). unfold stopped in H.
    destruct (crun_split [end0] _ _ H) as (v & V). exists v. split;[exact V|].
    pose proof (crun_x _ _ V) as P. change (XRun wire v) in P.
    assert (Y : exists z, xgo ist0 wire = Some z) by (eexists;vm_compute;reflexivity).
    destruct Y as [z Z]. pose proof (xgo_ok _ _ Z) as F.
    assert (v = z) by (eapply xrun_det;eassumption). subst v.
    vm_compute in Z. injection Z as <-. constructor;reflexivity. }
  destruct Q as [q [V L]]. pose proof (put_in _ _ _ _ _ V L R) as A.
  assert (T : x_live s AtClient = true) by (vm_compute in E;now injection E as <-).
  assert (D : forall op, CStep s (dec op) s) by (intros;constructor;constructor;exact T).
  assert (M : CRun decoded s) by (eapply CR_step; [eapply CR_step;[exact A|apply D]|apply D]).
  exists s. split; [exact M|exact (CR_step _ _ _ _ M (CS_done _ _ _ T))].
Qed.

Definition at_cut t n := (length (octets (firstn n t)),evidence (firstn n t)).
Theorem fixed a tail : at_cut (a ++ done0 :: tail) (length a) =
  (length (octets a), evidence a).
Proof. unfold at_cut. now rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r. Qed.
Lemma pending_cut t :
  tokens t = [Frame h (UFrame (FHeaders block))] -> ~ evidence t.
Proof.
  intros E [_ [[es [P _]]|[D _]]];rewrite E in *;[inversion P|discriminate].
Qed.
Theorem five :
  evidence (full ++ [end0]) /\
  ~ evidence stopped /\ ~ evidence input_log /\ ~ evidence ready /\ evidence decoded /\
  ~ evidence cancelled /\ ~ evidence full /\ ~ evidence short /\
  length (octets full) = length (octets late) /\
  length (octets short) < length (octets shorter).
Proof.
  destruct contrasts as (_ & _ & (E & V) & _ & L).
  split; [exact (conj E (or_introl V))|].
  do 3 (split;[apply pending_cut;reflexivity|]).
  split; [split;[reflexivity|right;exact release]|].
  split.
  - intros [_ [[es [P _]]|[D _]]]; [change (parsed [Frame h (UFrame (FHeaders block));Stop] es) in P; inversion P|discriminate].
  - split; [intros [T _];discriminate|]. split; [intros [T _];discriminate|exact L].
Qed.

(** A single final response. Check is a local action. The declaration
    consumes its result, and the application receives the actual DATA. *)
Inductive release_path : list action -> list cev -> ist -> Prop :=
| Release a s : CRun a s -> (forall w i, ~In (CDone w i) a) ->
    evidence a -> x_live s AtClient = true ->
    release_path (((map Old a ++ [Check]) ++ [Old done0]) ++ [Whole (body a)])
      (a ++ [done0]) s.
Theorem safe t c s : release_path t c s ->
  lower t = c /\ CRun c s /\ Prompted c /\ Drained s AtServer 0 /\
  (forall a b, c = a ++ done0 :: b -> evidence a).
Proof.
  intros P. inversion P as [a q R N E L];subst.
  assert (U : forall w i x y, a ++ [done0] = x ++ CDone w i :: y ->
    x = a /\ w = AtClient /\ i = 0).
  { intros w i x y J. destruct y using rev_ind.
    - apply app_inj_tail in J as [-> F]. injection F as <- <-. auto.
    - rewrite app_comm_cons,app_assoc in J. apply app_inj_tail in J as [J _].
      exfalso;apply (N w i). rewrite J. apply in_or_app;right;now left. }
  destruct E as [T D]. apply existsb_exists in T as (e & I & F).
  destruct e as [x|[|] [|i]|w i];try discriminate.
  split.
  - unfold lower. rewrite !flat_map_app. cbn [flat_map]. rewrite !app_nil_r.
    f_equal. clear. induction a;cbn;congruence.
  - split; [exact (CR_step _ _ _ _ R (CS_done _ _ _ L))|].
    split; [intros w i x y J;destruct (U _ _ _ _ J) as (-> & -> & ->);assumption|].
    split; [exact (end_grounds _ _ _ _ R I)|]. intros x y J. rewrite (proj1 (U _ _ _ _ J)).
    split; [apply existsb_exists;exists end0;auto|assumption].
Qed.
Theorem callback :
  (exists s, release_path (((map Old decoded ++ [Check]) ++ [Old done0]) ++ [Whole []])
     delivered_log s) /\
  (exists s, release_path (((map Old (full ++ [end0]) ++ [Check]) ++ [Old done0]) ++
    [Whole [x61;x62]]) normal s) /\
  (forall s, CRun cancelled s -> ~ evidence cancelled).
Proof.
  split.
  - destruct run as (s & R & A). apply crun_last in A as (q & _ & D).
    inversion D;subst. exists s. apply (Release decoded s);try assumption.
    + intros w i;vm_compute;intuition discriminate.
    + split; [reflexivity|right;exact release].
  - split.
    + destruct transport as (s & R & F & D). exists s.
      apply (Release (full ++ [end0]) s).
      * exact (CR_step _ _ _ _ R F).
      * intros w i;vm_compute;intuition discriminate.
      * exact (proj1 five).
      * inversion D;assumption.
    + intros. exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 five)))))).
Qed.
