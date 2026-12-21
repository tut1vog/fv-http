(** * PES-II-A (file PESWriter): writer contracts and two-component safety (PES11–PES19)

    [PESH1.pes09_h1] takes the front end's write language [L] and the
    compatibility [CompatB b L] as given.  Here the front end is a
    component in its own right: an implementation [F] relating what it
    has read ([In]) to what it writes ([qwrite]), with a contract against
    a writer specification (a language [Lw]), and the execution's writes
    are outputs of [F] on recorded inputs.

    - PES12 [WLang F]: the language projection of a writer.
      [exec_inputs]: in every execution whose writes are in [WLang F],
      each write is an output of [F] on some input, in order.
    - PES13 [WContract F Lw]: every output of [F] is, up to [oeq]
      (same bytes, same view: indistinguishable for every receiver,
      [ILSender.oeq]), a write of [Lw]; [wcontract_iff]: it is exactly the
      upper bound [WLang F ⊆ Sat Lw].
    - PES14 the composition relation is [PESH1.CompatB b Lw]: between the
      reader's profile bound and the writer's specification, not between
      implementations.
    - PES15 [compat_of_components]: [WContract F Lw] and [CompatB b Lw]
      give [CompatB b (WLang F)] ([compatB_sat]: compatibility is closed
      under [oeq]).  [compat_rfc_writer]: for the canonical sender
      specification [qw_ok] the compatibility holds with every profile
      bound, so it disappears.
    - PES16 [compatB_antitone], [wcontract_mono]: smaller languages keep it.
    - PES17 reader side: [compatB_below] (a tighter bound keeps it),
      [compatB_lenient] (compatibility at [lenient] is compatibility at
      every bound), [pcontract_up] (a looser bound keeps the contract),
      [contract_refine] (an implementation that accepts less, reading the
      same, keeps the contract; well-formedness is not inherited and stays
      a premise).
    - PES18 [pes18]: WriterContract(F, Lw) /\ ReaderContract(B, b) /\
      Compatible(Lw, b) /\ Exec(F, B, ins, E) ==> SDSafeH1 E, and every
      committed request is the view of an output of [F] on the input of
      the same index.  [pes18_rfc]: with [qw_ok] the compatibility premise
      is gone.
    - PES19 non-vacuity and independence: [pes19_pingora] (the Pingora
      forwarding model in front of any RFC profile, [PingoraFwd.pg_front_ok]);
      [compat_independent]: a writer meeting its own contract and a reader
      meeting its own are still incompatible ([w_short]).

    Model only. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer ReqFwd CompSpec CompStream CompRefine CompTrace CompInst.
From FvHttp Require Import ParserSpace PrefixSufficient ImplContract.
From FvHttp Require Import SDMsg.
From FvHttp Require Import ILCore ILExec ILSender.
From FvHttp Require Import PESH1.
From FvHttp Require PingoraReq PingoraFwd Coverage ILSD ILRecv.
Import ListNotations.

(** ** PES12: the language of a writer, and its executions *)

Definition WLang {In : Type} (F : In -> qwrite -> Prop) : lang := fun w => exists i, F i w.

(** Exec(F, B, ins, E): an execution of the hop in which the front end
    writes, in order, outputs of [F] on the inputs [ins], and the back
    end reads with [B]. *)
Definition ExecFB {In : Type} (F : In -> qwrite -> Prop) (B : Coverage.parser) (ins : list In)
    (s : st byte qwrite V) (t : list (st byte qwrite V)) : Prop :=
  ExecH1 B (WLang F) (s :: t) /\ Forall2 F ins (s_fwd _ _ _ s).

Lemma forall_inputs {In : Type} (F : In -> qwrite -> Prop) ws : Forall (WLang F) ws -> exists ins, Forall2 F ins ws.
Proof.
  induction 1 as [|w ws (i & Fi) _ (ins & F2)]; [exists []; constructor|]. exists (i :: ins). constructor; assumption.
Qed.

Lemma exec_fwd_in {A W Q' : Type} (wb : W -> list A) (P : W -> Prop) (mr : mreader Q' A) s t :
  SDMsg.Exec A W Q' wb P mr (s :: t) -> Forall P (s_fwd _ _ _ s).
Proof.
  intros X. pose proof (exec_reach _ _ _ _ _ _ s t X) as Rs. clear X. induction Rs as [|s0 e s1 _ IH St]; [constructor|].
  destruct St as [s0 w Pw _|s0 w k _ _ _|s0 d _ _|s0 q r c _ _|s0 _ _|s0|s0 _ _]; cbn [s_fwd]; try exact IH.
  apply Forall_app. split; [exact IH|constructor; [exact Pw|constructor]].
Qed.

Theorem exec_inputs {In : Type} (F : In -> qwrite -> Prop) B s t :
  ExecH1 B (WLang F) (s :: t) -> exists ins, ExecFB F B ins s t.
Proof.
  intros X. destruct (forall_inputs F _ (exec_fwd_in _ _ _ s t X)) as (ins & F2). exists ins. split; assumption.
Qed.

(** ** PES13: writer contracts *)

Definition WContract {In : Type} (F : In -> qwrite -> Prop) (Lw : lang) : Prop :=
  forall i w, F i w -> exists w', Lw w' /\ oeq w w'.

Theorem wcontract_iff {In : Type} (F : In -> qwrite -> Prop) Lw : WContract F Lw <-> sub (WLang F) (Sat Lw).
Proof.
  split.
  - intros H w (i & Fi). exact (H i w Fi).
  - intros H i w Fi. exact (H w (ex_intro _ i Fi)).
Qed.

(** ** PES15: from the components to [CompatB] *)

Theorem compatB_sat b L : CompatB b L -> CompatB b (Sat L).
Proof.
  intros [Hr Hn]. split.
  - intros q Bq w y r rest c (w' & Lw & Eb & Ev) E. rewrite Eb in E.
    destruct (Hr q Bq w' y r rest c Lw E) as (E1 & E2). rewrite Ev. auto.
  - intros w (w' & Lw & Eb & _). rewrite Eb. exact (Hn w' Lw).
Qed.

(** PES16: smaller languages keep compatibility. *)
Theorem compatB_antitone b L L' : sub L' L -> CompatB b L -> CompatB b L'.
Proof.
  intros S [Hr Hn]. split.
  - intros q Bq w y r rest c Lw E. exact (Hr q Bq w y r rest c (S w Lw) E).
  - intros w Lw. exact (Hn w (S w Lw)).
Qed.

Theorem wcontract_mono {In : Type} (F : In -> qwrite -> Prop) Lw Lw' : sub Lw Lw' -> WContract F Lw -> WContract F Lw'.
Proof. intros S H i w Fi. destruct (H i w Fi) as (w' & L1 & E). exists w'. split; [exact (S w' L1)|exact E]. Qed.

Theorem compat_of_components {In : Type} (F : In -> qwrite -> Prop) b Lw :
  WContract F Lw -> CompatB b Lw -> CompatB b (WLang F).
Proof. intros Hw Hc. apply (compatB_antitone b (Sat Lw)); [apply wcontract_iff, Hw|apply compatB_sat, Hc]. Qed.

(** The canonical sender specification is compatible with every bound. *)
Theorem compat_rfc_writer {In : Type} (F : In -> qwrite -> Prop) b : WContract F qw_ok -> CompatB b (WLang F).
Proof. intros Hw. exact (compat_of_components F b qw_ok Hw (compatB_ok b)). Qed.

(** The independent receiver grammar of the IL as the writer
    specification: also compatible with every bound. *)
Theorem compat_recv_writer {In : Type} (F : In -> qwrite -> Prop) b : WContract F ILSD.RecvL -> CompatB b (WLang F).
Proof.
  intros Hw. apply (compat_of_components F b ILSD.RecvL Hw). apply compatB_of_ilp. intros w H. apply ILRecv.ilp_recv, H.
Qed.

(** ** PES17: the reader side *)

Lemma pbelow_trans q b b' : PBelow q b -> PBelow b b' -> PBelow q b'.
Proof. intros H1 H2 i Hi F. exact (H2 i Hi (H1 i Hi F)). Qed.

Theorem compatB_below b b' L : PBelow b' b -> CompatB b L -> CompatB b' L.
Proof.
  intros Bb [Hr Hn]. split; [|exact Hn]. intros q Bq. exact (Hr q (pbelow_trans q b' b Bq Bb)).
Qed.

Lemma pbelow_lenient b : PBelow b lenient.
Proof. intros i Hi _. do 24 (destruct i as [|i]; [reflexivity|]). lia. Qed.

Theorem compatB_lenient L : CompatB lenient L -> forall b, CompatB b L.
Proof. intros H b. exact (compatB_below lenient b L (pbelow_lenient b) H). Qed.

Theorem pcontract_up I b b' : PBelow b b' -> PContract I b -> PContract I b'.
Proof.
  intros Bb (Wf & ch & Ra & Bd). split; [exact Wf|]. exists ch. split; [exact Ra|].
  intros x Dx i Hi F. exact (Bb i Hi (Bd x Dx i Hi F)).
Qed.

(** [B'] accepts only where [B] does, reading the same request up to
    [req_sim], at the same boundary, closing at least as often. *)
Definition ReadsLess (B' B : Coverage.parser) : Prop :=
  forall x r rest c, B' x = OAccept r rest c -> exists r' c', B x = OAccept r' rest c' /\ req_sim r r' /\ (c' = true -> c = true).

Theorem contract_refine B' B b : ReadsLess B' B -> Contract all_inputs B b -> Contract all_inputs B' b.
Proof.
  intros Rl (ch & Ra & Bd). exists ch. split; [|exact Bd].
  intros x r rest c Dx E. destruct (Rl x r rest c E) as (r1 & c1 & E1 & S1 & C1).
  destruct (Ra x r1 rest c1 Dx E1) as (r2 & c2 & E2 & S2 & C2). exists r2, c2.
  split; [exact E2|]. split; [exact (req_sim_trans _ _ _ S1 S2)|]. intros H. exact (C1 (C2 H)).
Qed.

Lemma f2_nth_l {X Y} (R : X -> Y -> Prop) l1 l2 j x :
  Forall2 R l1 l2 -> nth_error l1 j = Some x -> exists y, nth_error l2 j = Some y /\ R x y.
Proof.
  intros H. revert j. induction H as [|a b l1 l2 Hab _ IH]; intros j E; [destruct j; discriminate E|].
  destruct j as [|j]; cbn in E |- *; [injection E as <-; exists b; auto|exact (IH j E)].
Qed.

Lemma f2_nth_r {X Y} (R : X -> Y -> Prop) l1 l2 j y :
  Forall2 R l1 l2 -> nth_error l2 j = Some y -> exists x, nth_error l1 j = Some x /\ R x y.
Proof.
  intros H. revert j. induction H as [|a b l1 l2 Hab _ IH]; intros j E; [destruct j; discriminate E|].
  destruct j as [|j]; cbn in E |- *; [injection E as <-; exists a; auto|exact (IH j E)].
Qed.

Lemma prefix_nth (got : list V) (ws : list qwrite) j v :
  prefix_by eq got (map qw_view ws) -> nth_error got j = Some v -> exists w, nth_error ws j = Some w /\ qw_view w = v.
Proof.
  intros (k & _ & F) E. destruct (f2_nth_l _ _ _ j v F E) as (y & Ey & <-).
  rewrite nth_error_firstn in Ey. destruct (j <? k); [|discriminate Ey].
  rewrite nth_error_map in Ey. destruct (nth_error ws j) as [w|]; [|discriminate Ey]. injection Ey as <-. exists w. auto.
Qed.

(** ** PES18: the two-component statement *)

Theorem pes18 {In : Type} (F : In -> qwrite -> Prop) Lw B b ins s t :
  WContract F Lw -> PContract B b -> CompatB b Lw -> ExecFB F B ins s t ->
  SDSafeH1 B s t /\
  forall j v, nth_error (s_got _ _ _ s) j = Some v -> exists i w, nth_error ins j = Some i /\ F i w /\ qw_view w = v.
Proof.
  intros Hw Hb Hc [X F2]. pose proof (pes09_h1 B b (WLang F) s t Hb (compat_of_components F b Lw Hw Hc) X) as Sf.
  split; [exact Sf|]. intros j v Ej. destruct Sf as (Pr & _).
  destruct (prefix_nth _ _ j v Pr Ej) as (w & Ew & Vw).
  destruct (f2_nth_r F _ _ j w F2 Ew) as (i & Ei & Fi). exists i, w. auto.
Qed.

Corollary pes18_rfc {In : Type} (F : In -> qwrite -> Prop) B b ins s t :
  WContract F qw_ok -> PContract B b -> ExecFB F B ins s t -> SDSafeH1 B s t.
Proof. intros Hw Hb X. exact (proj1 (pes18 F qw_ok B b ins s t Hw Hb (compatB_ok b) X)). Qed.

(** ** PES19: non-vacuity and independence *)

(** The Pingora forwarding model as a writer: from the client bytes it
    read to the request it writes. *)
Definition F_pg (x : bytes) (w : qwrite) : Prop :=
  exists env v r c e ns upg part m u fs body,
    PingoraReq.pg_req env x = PingoraReq.PAccept m u v fs body r c e /\
    w = PingoraFwd.pg_fwd ns upg part m u fs body /\
    PingoraFwd.pg_fwd_ok ns upg m u fs = true /\
    (PingoraFwd.pg_chunk_out ns upg u fs body = true -> concat (part body) = body).

Theorem wcontract_pg : WContract F_pg qw_ok.
Proof.
  intros x w (env & v & r & c & e & ns & upg & part & m & u & fs & body & H). exists w. split; [|exact (oeq_refl w)].
  apply PingoraFwd.pg_front_ok. exists env, x, v, r, c, e, ns, upg, part, m, u, fs, body. exact H.
Qed.

Theorem pes19_pingora q ins s t : ExecFB F_pg (spec q) ins s t -> SDSafeH1 (spec q) s t.
Proof. exact (pes18_rfc F_pg (spec q) q ins s t wcontract_pg (pcontract_spec q)). Qed.

(** A writer that writes [w_short] meets its own specification, [spec
    strict] meets its own contract, and the two are not compatible. *)
Definition F_short (_ : unit) (w : qwrite) : Prop := w = w_short.

Theorem compat_independent :
  WContract F_short (fun w => w = w_short) /\ PContract (spec strict) strict /\
  ~ CompatB strict (fun w => w = w_short) /\ ~ CompatB strict (WLang F_short).
Proof.
  destruct contract_not_compat as (Pc & _ & _ & Nc). split; [|split; [exact Pc|split; [exact Nc|]]].
  - intros [] w ->. exists w_short. split; [reflexivity|exact (oeq_refl _)].
  - intros H. apply Nc. apply (compatB_antitone strict (WLang F_short)); [|exact H]. intros w ->. exists tt. reflexivity.
Qed.
