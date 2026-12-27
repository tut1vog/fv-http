(** * HS496–HS498: what the projection covers, and where its tags come from

    F216: [HSSafe4.Normal] does not ask for [c_left k = []],
    [s_pre s = []] or [HSProjReq.NoLateTook s], and
    [HSSafe4.conn_projection_gs] tags every interval it builds with
    [Some i] without saying in its statement that the entry at [i] is a
    [HFSeq.Took].  The review asked five questions; this file answers
    them, and adds to the domain exactly what does not follow.

    - *Does the read table omit a request?*  No, once the entries below
      the covered length are reads ([AllTook]): [all_took_ir] places
      every one of them in [HSProjReq.ir_of] at its own index.  Without
      that, [HSProjReq.took_prefix] stops at the first entry that is not
      a read, and [NoLateTook] is the condition that makes the stop
      harmless.
    - *Is a connection-level or a refused response counted as a
      request's?*  Not under [AllTook]: [all_took_not_idled] and
      [all_took_not_refused] rule both out below the covered length.
    - *Does every tag name a request the server read?*  Yes under the
      same condition: the tags of [HSProjJoin.ig_of gs 0] are exactly
      [0 … length gs - 1] ([ig_of_tag_range]), so [AllTook] gives
      [HSProjNone.IgTagOk] ([gs_tag_ok]).
    - *Are responses written ahead left out?*  [NoPartial] does not
      settle it: HF's invariant ([HFExpectConn]) leaves [s_pre]
      nonempty with the server [Halted], so [s_pre s = []] goes into
      [Covered] as a condition, and with it the written view has no open
      group ([covered_no_open]).
    - *What of a request decided but not sent?*  [c_left k = []] goes
      into [Covered] too, and then every writer's interval lies in the
      octets actually written ([covered_iw_in_out], HS481's bound).

    [covered_projection] (HS498) is HS490's projection with these three
    guarantees exported beside it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjIg HSProjRead HSProjMeet HSProjJoin HSProjOut HSFixed HSHccFix HSProjReq HSProjWf HSProjNone HSProjConn HSProjSeq.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** The conditions [Normal] does not carry *)

Definition AllTook (s : sconn) (n : nat) : Prop :=
  forall i, i < n -> exists q, nth_error (s_log s) i = Some (Took q).

Definition Covered (k : cconn) (s : sconn) (n : nat) : Prop :=
  AllTook s (S n) /\ s_pre s = [] /\ c_left k = [].

(** ** Nothing connection-level inside the covered length *)

Theorem all_took_not_idled s n i m : AllTook s n -> i < n ->
  nth_error (s_log s) i <> Some (Idled m).
Proof. intros A Li E. destruct (A i Li) as (q & N). rewrite N in E. discriminate. Qed.

Theorem all_took_not_refused s n i st m : AllTook s n -> i < n ->
  nth_error (s_log s) i <> Some (Refused st m).
Proof. intros A Li E. destruct (A i Li) as (q & N). rewrite N in E. discriminate. Qed.

(** ** The read table omits none of them *)

Theorem all_took_ir k s n i q : AllTook s n -> i < n ->
  nth_error (s_log s) i = Some (Took q) ->
  nth_error (ir_of k s) i = Some (qspan k i, q).
Proof.
  intros A Li N. rewrite (ir_of_nth k s i).
  assert (H : forall i0 a, i0 < i -> nth_error (s_log s) i0 = Some a -> exists q0, a = Took q0).
  { intros i0 a Lt Ni. destruct (A i0 ltac:(lia)) as (q0 & N0).
    rewrite N0 in Ni. injection Ni as <-. exists q0. reflexivity. }
  rewrite (took_prefix_all (s_log s) i q H N). reflexivity.
Qed.

Theorem all_took_ir_covers k s n : AllTook s n ->
  forall i, i < n -> exists q, nth_error (ir_of k s) i = Some (qspan k i, q).
Proof.
  intros A i Li. destruct (A i Li) as (q & N).
  exists q. exact (all_took_ir k s n i q A Li N).
Qed.

Theorem all_took_ir_len k s n : AllTook s n -> n <= length (ir_of k s).
Proof.
  intros A. destruct n as [|n]; [lia|].
  destruct (all_took_ir_covers k s (S n) A n ltac:(lia)) as (q & N).
  apply Nat.le_succ_l. apply (proj1 (nth_error_Some (ir_of k s) n)).
  rewrite N. discriminate.
Qed.

(** ** Every tag names a request the server read *)

Lemma tagged_tag i sps sp j : In (sp, Some j) (tagged i sps) -> j = i.
Proof.
  unfold tagged. intros I. apply in_map_iff in I as (sp0 & E & _).
  injection E as _ <-. reflexivity.
Qed.

Lemma ig_of_tag_range : forall gs i sp j, In (sp, Some j) (ig_of gs i) ->
  i <= j /\ j < i + length gs.
Proof.
  induction gs as [|(a, us) t IH]; intros i sp j I; [destruct I|].
  cbn [ig_of length] in I |- *. apply in_app_or in I as [I|I].
  - rewrite (tagged_tag i _ sp j I). lia.
  - destruct (IH (S i) sp j I) as (L1 & L2). lia.
Qed.

Theorem gs_tag_ok s gs : AllTook s (length gs) -> IgTagOk s (ig_of gs 0).
Proof.
  intros A sp i I. destruct (ig_of_tag_range gs 0 sp i I) as (_ & Lt).
  destruct (A i ltac:(lia)) as (q & N). exists q. exact N.
Qed.

(** ** Written ahead, and decided but not written *)

Theorem covered_no_open k s n : Covered k s n -> vopen s = [] /\ wleft s = s_write s.
Proof.
  intros (_ & Ep & _). split; [exact (vopen_nopre s Ep)|exact (wleft_nopre s Ep)].
Qed.

Theorem covered_iw_in_out c d k s n i sp q : JRun c d jfresh (k, s) -> Covered k s n ->
  nth_error (iw_of k) i = Some (sp, q) -> snd sp <= length (c_out k).
Proof.
  intros R (_ & _ & El) N. exact (iw_in_out c d k s i sp q R El N).
Qed.

(** ** HS498: the projection with the three guarantees beside it *)

Theorem covered_projection c d l k s n a b : STRun c d l (k, s) -> JRun c d jfresh (k, s) ->
  HeadKnown k s -> Framings k s -> reads k -> NoPartial s -> RespSpan k s n a b ->
  S n = s_done s -> S n <= c_owner k ->
  (forall j sp, In (j, sp) (ic_ev l) -> j <= n) ->
  Covered k s n ->
  exists gs o, RHccI.iw o = Some (iw_of k) /\ RHccI.ir o = ir_of k s /\ RHccI.ip o = None /\
    RHccI.ig o = ig_of gs 0 /\ RHccI.ic o = ic_ev l /\
    RHccI.ObsWF o /\ (forall i, RHccI.recs_at (RHccI.ic o) i = RHccI.inst_at (RHccI.ig o) i) /\
    RHccI.HCCI hok o /\ length gs = S n /\
    IgTagOk s (ig_of gs 0) /\
    (forall i, i < S n -> exists q, nth_error (ir_of k s) i = Some (qspan k i, q)) /\
    (forall i sp q, nth_error (iw_of k) i = Some (sp, q) -> snd sp <= length (c_out k)).
Proof.
  intros T R Hk F Rk Np RS Ed Lo Hb Cv.
  destruct (conn_projection_gs c d l k s n a b T R Hk F Rk Np RS Ed Lo Hb)
    as (gs & o & Eiw & Eir & Eip & Eig & Eic & Wf & Eq & Hc & Lg & _).
  destruct Cv as (A & Ep & El).
  exists gs, o.
  split; [exact Eiw|]. split; [exact Eir|]. split; [exact Eip|]. split; [exact Eig|].
  split; [exact Eic|]. split; [exact Wf|]. split; [exact Eq|]. split; [exact Hc|].
  split; [exact Lg|].
  split; [apply gs_tag_ok; rewrite Lg; exact A|].
  split; [exact (all_took_ir_covers k s (S n) A)|].
  intros i sp q N. exact (iw_in_out c d k s i sp q R El N).
Qed.
