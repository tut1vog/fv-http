(** Completed chunked responses project to G4. No complete body is
    used by the growing path. Only the retrospective projection uses it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFGiven HFServerRead
 HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn
 HFMultiEx HFExpectEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv HXWrite HXReply
 HXPledge HXFinal HXOrder HXOrderEx HXGrow HFYUpload HYChunk.
Import ListNotations.
Definition out := text trailers.
Definition ans := reply (data piece) trailers.
Definition f := final out (data piece) trailers.
Definition group := [info;f].
Definition pre := [XcStart 0 q_e (ser q_e) 0; XcWrite (ser q_e); XsArrive (ser q_e);
  XsTake 0 (Took q_e) 0 (length (ser q_e)) Reading false].
Definition journal := pre ++ [XsAnswer 0 group false;XsWrite t100;XsWrite header;
  XsWrite (raw piece);XsWrite (seal trailers)].
Lemma valid_text : RspOctets rstrict meth out ans CKeep.
Proof.
  pose proof (resp_exec_sound rstrict false 200 meth out ans [] CKeep ltac:(vm_compute;reflexivity)) as R.
  apply rsp_octets in R as (v & E & V). rewrite app_nil_r in E. rewrite E. exact V.
Qed.
Lemma answer k s : s_write s = WOpen -> s_left s = [] -> s_pre s = [] -> s_due s = false ->
  s_done s = 0 -> s_out s = [] -> nth_error (s_log s) 0 = Some (Took q_e) ->
  Begins (s_all s) (c_out k) ->
  XStep cl2 origin2 (k,s) (XsAnswer 0 group false) (xapply (XsAnswer 0 group false) (k,s)).
Proof.
  intros W L P D Z O N B. split; [|split; [reflexivity|]].
  - split; [|split; [exact B|exact (fin_same _ _ _ _)]].
    cbn. rewrite P,Z. split; [exact W|]. split; [exact L|].
    exists (Took q_e),CKeep. split; [exact N|]. split.
    + change (Replied (Took q_e) [r100;ans] (t100 ++ out) CKeep).
      exists false. apply W_interim with (k0:=CKeep); [exact u100|reflexivity|reflexivity|].
      apply W_final; [exact valid_text|reflexivity|discriminate].
    + split; [discriminate|]. split; [discriminate|]. split; [rewrite D;discriminate|].
      split; [intros _ X;discriminate X|]. split; [intros H;discriminate|discriminate].
  - cbn. unfold Answers. rewrite P,Z,O. split; [exact L|]. split; [reflexivity|]. split; [reflexivity|].
    exists (Took q_e). split; [exact N|].
    exact (Cut_cons _ _ _ _ _ _ u100 (Cut_cons _ _ _ _ _ _ valid_text (Cut_nil _))).
Qed.

Ltac advance e proof_step :=
  match goal with H : XRun cl2 origin2 ?t ?b |- _ =>
    let b' := eval vm_compute in (xapply e b) in
    let K := fresh "K" in assert (K : XStep cl2 origin2 b e b') by proof_step;
    let Q := fresh "Q" in pose proof (XR_step cl2 origin2 t b e b' H K) as Q; clear H K
  end.
Lemma on_wire : exists b, XRun cl2 origin2 journal b.
Proof.
  let b := eval cbv in jfresh in assert (R : XRun cl2 origin2 [] b) by constructor.
  advance (XcStart 0 q_e (ser q_e) 0) ltac:(apply x_start;first [apply fine;vm_compute;reflexivity|yes]).
  advance (XcWrite (ser q_e)) ltac:(apply x_write with (u:=[]);yes).
  advance (XsArrive (ser q_e)) ltac:(apply x_sarrive;yes).
  advance (XsTake 0 (Took q_e) 0 (length (ser q_e)) Reading false)
    ltac:(apply x_take with (z:=[]);first [apply fine;vm_compute;reflexivity|yes]).
  advance (XsAnswer 0 group false) ltac:(apply answer;yes).
  advance (XsWrite t100) ltac:(apply x_swrite with (u:=out);yes).
  advance (XsWrite header) ltac:(apply x_swrite with (u:=raw piece ++ seal trailers);yes).
  advance (XsWrite (raw piece)) ltac:(apply x_swrite with (u:=seal trailers);yes).
  advance (XsWrite (seal trailers)) ltac:(apply x_swrite with (u:=[]);yes).
  eexists; eassumption.
Qed.

Theorem projected :
  path 0 (whole trailers ++ [Finish]) out (data piece) (Ended trailers) [] None /\
  exists h x, ORun hstd (ghf cl2 origin2) in_order cl2 origin2 (sourced h) x /\
    HXOrder.wire (sourced h) = journal /\ Made_for (sourced h) f 0 /\
    gens journal = group /\ outs ToClient journal = writes (whole trailers ++ [Finish]) /\
    IRun hstd (ghf cl2 origin2) cl2 origin2 (map IEv h) (mkIst (o_two x) Idle).
Proof.
  split; [exact (Done _ _ _ _ _ _ _ (final_path trailers eq_refl))|].
  destruct on_wire as (b & R). destruct (hf_hrun hstd _ _ _ _ R) as (h & H & E).
  destruct (std_order _ _ _ _ _ _ H) as (x & X & Y).
  assert (W : HXOrder.wire (sourced h) = journal) by (unfold HXOrder.wire; now rewrite plain_sourced).
  exists h,x. split; [exact X|]. split; [exact W|]. split.
  - assert (I : In f (gens (HXOrder.wire (sourced h)))) by (rewrite W;right;now left).
    destruct (made_some _ _ _ _ _ _ _ _ X I) as (j & J).
    rewrite (in_order_turn _ _ _ _ _ _ _ _ X J) in J. exact J.
  - split; [reflexivity|]. split; [reflexivity|]. rewrite Y. now apply grow_embed.
Qed.
