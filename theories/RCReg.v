(** * SD-II-RC: regressions of the verdicts on observations (F126-F128)

    Each regression is an observation built by hand: the verdicts are
    predicates of observations, so no HF run is needed (the review allows
    this).  Two requests each way; the response part is either judged and
    holding (no record yet, nothing owned) or as stated.

    - F126: a target that cannot be judged does not hide a determined
      failure of another message's target, nor of a field.
    - F127: records of a group still open are a gap; a failure at a
      complete group is a violation even with an open group.
    - F128: an observation without span evidence is a gap, not a holding
      request source. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HFDuplexEx HFMultiEx
  HFMethod HFClient HFPipe HSIdle SORead SOResp SONs SOFour RCCore.
From FvHttp Require SOEvent SOWrite SOCtl TwoHop HIHttp HISem HIAdmit HFTargetUri SNTarget SNField SMCore.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition rq (tg : bytes) (fs : list (bytes * bytes)) : request := mkRequest (B "GET") tg (1, 1) fs [] [].
Definition qa : request := rq (B "/a") [(B "Host", B "a")].
Definition qb : request := rq (B "/b") [(B "Host", B "a")].
Definition qn : request := rq (B "/a") [].
Definition qx1 : request := rq (B "/a") [(B "Host", B "a"); (B "x-a", B "1")].
Definition qx2 : request := rq (B "/a") [(B "Host", B "a"); (B "x-a", B "2")].

Definition cx0 : nat -> HFTargetUri.inbound := fun _ => SNTarget.cxh.

(** A client that registered two requests, still reads and owns nothing. *)
Definition kw (c0 c1 : request) : cconn := mkCconn [] [] EOpen [c0; c1] [c0; c1] [] [] [] MSend.
Definition w12 : list (nat * nat) := [(0, 1); (1, 2)].
Definition mk2 (c0 c1 s0 s1 : request) (lj : list jev) (ow : list (nat * nat) -> Prop) : obs :=
  Obs (kw c0 c1) sfresh [SOEvent.EvEntry (Took s0) 0 1; SOEvent.EvEntry (Took s1) 1 2] lj ow.
Definition sp2 (c0 c1 s0 s1 : request) : obs := mk2 c0 c1 s0 s1 [] (fun w => w = w12).

Lemma ok12 c0 c1 s0 s1 lj : SpansOK (mk2 c0 c1 s0 s1 lj (fun w => w = w12)) w12.
Proof. split; [reflexivity|split; [intros w' E; exact E|reflexivity]]. Qed.

Lemma mk2_src c0 c1 s0 s1 lj j i : HISem.src (oexec (mk2 c0 c1 s0 s1 lj (fun w => w = w12))) 0 j i -> (j = 0 /\ i = 0) \/ (j = 1 /\ i = 1).
Proof.
  intros (_ & w & q & p & sp & (Ew & _) & N & Ns & E). cbn in Ew. subst w.
  destruct j as [|[|j]]; cbn in N; [injection N as <- <-|injection N as <- <-|destruct j; discriminate N];
  (destruct i as [|[|i]]; cbn in Ns; [injection Ns as <-|injection Ns as <-|destruct i; discriminate Ns]); cbn in E; try lia; auto.
Qed.

Lemma mk2_src_jj c0 c1 s0 s1 lj j : j < 2 -> HISem.src (oexec (mk2 c0 c1 s0 s1 lj (fun w => w = w12))) 0 j j.
Proof.
  intros L. split; [reflexivity|]. exists w12.
  destruct j as [|[|j]]; [exists s0, 0, (0, 1)|exists s1, 1, (1, 2)|lia]; (split; [apply ok12|split; [reflexivity|split; reflexivity]]).
Qed.

Lemma mk2_msgs c0 c1 s0 s1 lj ow k j : j < HISem.msgs (oexec (mk2 c0 c1 s0 s1 lj ow)) (S k) -> k = 0 /\ j < 2.
Proof. cbn. destruct k; [cbn; lia|cbn; lia]. Qed.

Lemma mk2_view0 c0 c1 s0 s1 lj ow : HISem.view (oexec (mk2 c0 c1 s0 s1 lj ow)) 0 0 = SNField.fview_of c0 /\ HISem.view (oexec (mk2 c0 c1 s0 s1 lj ow)) 0 1 = SNField.fview_of c1.
Proof. split; reflexivity. Qed.
Lemma mk2_view1 c0 c1 s0 s1 lj ow : HISem.view (oexec (mk2 c0 c1 s0 s1 lj ow)) 1 0 = SNField.fview_of s0 /\ HISem.view (oexec (mk2 c0 c1 s0 s1 lj ow)) 1 1 = SNField.fview_of s1.
Proof. split; reflexivity. Qed.

(** The request part of every regression with spans: judged and holding. *)
Lemma sp2_req c0 c1 s0 s1 lj : OReq (mk2 c0 c1 s0 s1 lj (fun w => w = w12)) /\ ReqJudged (mk2 c0 c1 s0 s1 lj (fun w => w = w12)).
Proof.
  split; [|exists w12; apply ok12].
  intros w ->. unfold SOEvent.R1e. change (SOEvent.msgs (o_ls (mk2 c0 c1 s0 s1 lj (fun w => w = w12)))) with w12.
  apply SOCtl.r1p_self; [constructor; [intros [E|[]]; discriminate E|constructor; [intros []|constructor]]|].
  intros [|[|i]] [|[|j]] L1 L2; cbn in *; lia.
Qed.

(** The response part with no record and nothing owned: judged and holding. *)
Lemma sp2_resp c0 c1 s0 s1 ow : OResp (mk2 c0 c1 s0 s1 [] ow) /\ RespJudged (mk2 c0 c1 s0 s1 [] ow).
Proof. split; [intros i L; cbn in L; lia|split; [split; [left; reflexivity|reflexivity]|reflexivity]]. Qed.

(** Both sides see the same two messages: the semantic part holds; the
    target part judges iff both targets have an identity. *)
Lemma same_sem (t : hop) c0 c1 : SNField.R3h cx0 wire (polc t) (oexec (sp2 c0 c1 c0 c1)).
Proof.
  assert (V : forall j i, HISem.src (oexec (sp2 c0 c1 c0 c1)) 0 j i -> HISem.view (oexec (sp2 c0 c1 c0 c1)) 1 j = HISem.view (oexec (sp2 c0 c1 c0 c1)) 0 i).
  { intros j i S. destruct (mk2_src _ _ _ _ _ _ _ S) as [(-> & ->)|(-> & ->)]; reflexivity. }
  split.
  { intros k j Lk Lj. destruct (mk2_msgs _ _ _ _ _ _ _ _ Lj) as (-> & L). exists j. split; [cbn; lia|].
    exact (mk2_src_jj _ _ _ _ _ _ L). }
  split; [intros k j i Lk _ S _; cbn in Lk; assert (k = 0) as -> by lia; rewrite (V j i S); reflexivity|].
  split.
  { intros k j i Lk _ S I. cbn in Lk; assert (k = 0) as -> by lia. rewrite (V j i S). split; [exact I|].
    intros a b A Bq dd _. unfold cx0 in A, Bq. rewrite A in Bq. injection Bq as <-. apply SNTarget.compeq_refl. }
  split.
  { intros k j i n Lk _ S _ _ _. cbn in Lk; assert (k = 0) as -> by lia. rewrite (V j i S). unfold SNField.FKeep.
    match goal with |- context [if ?b then _ else _] => destruct b end; [split; [reflexivity|intros _; reflexivity]|reflexivity]. }
  intros k j i Lk _ S _. cbn in Lk; assert (k = 0) as -> by lia. rewrite (V j i S). reflexivity.
Qed.

Lemma ident_a : SNTarget.IdentT SNTarget.cxh (SNField.fview_of qa).
Proof. vm_compute. reflexivity. Qed.
Lemma ident_x1 : SNTarget.IdentT SNTarget.cxh (SNField.fview_of qx1).
Proof. vm_compute. reflexivity. Qed.
Lemma noident_n : ~ SNTarget.IdentT SNTarget.cxh (SNField.fview_of qn).
Proof. vm_compute. discriminate. Qed.

(** ** F126 *)

(** 1. Both targets judged and kept: safe. *)
Theorem reg_t_safe : OSafe cx0 t0 (sp2 qa qa qa qa).
Proof.
  destruct (sp2_req qa qa qa qa []) as (Rq & Rj). destruct (sp2_resp qa qa qa qa (fun w => w = w12)) as (Rs & Sj).
  split; [split; [exact Rq|split; [apply same_sem|exact Rs]]|].
  split; [exact Rj|split; [|exact Sj]].
  intros k j i Lk _ S. cbn in Lk; assert (k = 0) as -> by lia. destruct (mk2_src _ _ _ _ _ _ _ S) as [(_ & ->)|(_ & ->)]; exact ident_a.
Qed.

(** 2. One target without identity, the rest kept: a gap. *)
Theorem reg_t_gap : OGap cx0 t0 (sp2 qn qa qn qa).
Proof.
  destruct (sp2_req qn qa qn qa []) as (Rq & _). destruct (sp2_resp qn qa qn qa (fun w => w = w12)) as (Rs & _).
  pose proof (same_sem t0 qn qa) as Sm. apply (r3h_split cx0 t0) in Sm as (Sc & Ti). split.
  - intros [(w & W & N)|[(_ & [V|V])|(_ & V)]]; [exact (N (Rq w (proj1 W)))|exact (V Sc)|exact (V Ti)|exact (V Rs)].
  - intros (_ & Tj & _). apply noident_n. apply (Tj 0 0 0); [cbn; lia|cbn; lia|].
    exact (mk2_src_jj _ _ _ _ _ 0 ltac:(lia)).
Qed.

(** 3. One target without identity, the other's target changed: a violation. *)
Theorem reg_t_viol : OViol cx0 t0 (sp2 qn qa qn qb) /\ ~ SemJudged cx0 t0 (sp2 qn qa qn qb).
Proof.
  split.
  - apply (target_failure_viol cx0 t0 (sp2 qn qa qn qb) w12 (ok12 _ _ _ _ _)). intros Ti.
    assert (S11 : HISem.src (oexec (sp2 qn qa qn qb)) 0 1 1).
    { exact (mk2_src_jj _ _ _ _ _ 1 ltac:(lia)). }
    destruct (Ti 0 1 1 ltac:(cbn; lia) ltac:(cbn; lia) S11 ident_a) as (_ & C).
    specialize (C _ _ eq_refl eq_refl SNTarget.CP (fun G => G)). vm_compute in C. discriminate C.
  - intros Tj. apply noident_n. apply (Tj 0 0 0); [cbn; lia|cbn; lia|].
    exact (mk2_src_jj _ _ _ _ _ 0 ltac:(lia)).
Qed.

(** 4. One target without identity, a field of the other changed: a violation. *)
Theorem reg_f_viol : OViol cx0 t0 (sp2 qn qx1 qn qx2) /\ ~ SemJudged cx0 t0 (sp2 qn qx1 qn qx2).
Proof.
  split.
  - right; left. split; [exists w12; apply ok12|]. left. intros (_ & _ & Fi & _).
    assert (S11 : HISem.src (oexec (sp2 qn qx1 qn qx2)) 0 1 1).
    { exact (mk2_src_jj _ _ _ _ _ 1 ltac:(lia)). }
    pose proof (Fi 0 1 1 (B "x-a") ltac:(cbn; lia) ltac:(cbn; lia) S11 ltac:(vm_compute; discriminate) eq_refl (fun G => G)) as K.
    vm_compute in K. discriminate K.
  - intros Tj. apply noident_n. apply (Tj 0 0 0); [cbn; lia|cbn; lia|].
    exact (mk2_src_jj _ _ _ _ _ 0 ltac:(lia)).
Qed.

(** ** F127 *)

(** a. No record yet, nothing owned: the normal prefix of a pipeline is safe ([reg_t_safe]). *)

(** b. A record of the group still open: a gap. *)
Definition l_open : list jev := [JRec 0 0 5].
Theorem reg_open_gap : OGap cx0 t0 (mk2 qa qa qa qa l_open (fun w => w = w12)).
Proof.
  destruct (sp2_req qa qa qa qa l_open) as (Rq & _).
  assert (Sm : SNField.R3h cx0 wire (polc t0) (oexec (mk2 qa qa qa qa l_open (fun w => w = w12)))) by exact (same_sem t0 qa qa).
  apply (r3h_split cx0 t0) in Sm as (Sc & Ti). split.
  - intros [(w & W & N)|[(_ & [V|V])|(_ & V)]]; [exact (N (Rq w (proj1 W)))|exact (V Sc)|exact (V Ti)|apply V; intros i L; cbn in L; lia].
  - intros (_ & _ & _ & E). discriminate E.
Qed.

(** c. A failure at a complete group with a record of an open group: a violation. *)
Definition l_lax_open : list jev := l_lax ++ [JRec 1 0 1].
Definition o_lax_open : obs := Obs km5 (sm4 []) [] l_lax_open (fun _ => False).
Theorem reg_open_viol : OViol cx0 t0 o_lax_open /\ ~ RespJudged o_lax_open.
Proof.
  split.
  - apply complete_failure_viol; [split; [left; reflexivity|reflexivity]|].
    intros RV. apply (lax_not_rv []). refine (rv_recs _ _ _ _ _ RV). intros i L. cbn in L. assert (i = 0) as -> by lia. vm_compute. reflexivity.
  - intros (_ & E). vm_compute in E. discriminate E.
Qed.

(** ** F128: no span evidence *)
Definition o_nospans : obs := mk2 qa qa qa qa [] (fun _ => False).
Theorem reg_nospans : OReq o_nospans /\ ~ ReqJudged o_nospans /\ OGap cx0 t0 o_nospans.
Proof.
  destruct (no_spans_no_req cx0 t0 o_nospans (fun w F => proj1 F)) as (NJ & NV & NS & _).
  destruct (sp2_resp qa qa qa qa (fun _ => False)) as (Rs & _).
  split; [intros w []|]. split; [exact NJ|]. split.
  - intros [V|[V|(_ & V)]]; [exact (NV V)|exact (NS V)|exact (V Rs)].
  - intros (J & _). exact (NJ J).
Qed.

(** ** F129: conflicting span evidence *)
Definition w13 : list (nat * nat) := [(0, 1); (1, 3)].
Definition o_conflict : obs := mk2 qa qa qa qa [] (fun w => w = w12 \/ w = w13).
Theorem reg_conflict : ~ ReqJudged o_conflict /\ ~ ReqViol o_conflict /\ OGap cx0 t0 o_conflict.
Proof.
  pose proof (conflicting_spans o_conflict w12 w13 (or_introl eq_refl) (or_intror eq_refl) ltac:(discriminate)) as N.
  destruct (no_spans_no_req cx0 t0 o_conflict N) as (NJ & NV & NS & _).
  destruct (sp2_resp qa qa qa qa (fun w => w = w12 \/ w = w13)) as (Rs & _).
  split; [exact NJ|]. split; [exact NV|]. split.
  - intros [V|[V|(_ & V)]]; [exact (NV V)|exact (NS V)|exact (V Rs)].
  - intros (J & _). exact (NJ J).
Qed.

(** F130: without span evidence a determined response failure still
    counts ([reg_open_viol]: no span evidence there). *)
Lemma reg_open_viol_nospans : forall w, ~ o_w o_lax_open w.
Proof. intros w F. exact F. Qed.
