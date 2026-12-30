From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFGiven HFServerRead
 HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn
 HFMultiEx HFExpectEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv HXWrite HXReply
 HXPledge HXFinal HXOrder HXOrderEx HXGrow HFYUpload HYChunk.
Import ListNotations.
From FvHttp Require Import Mono HFXOctetsEx HFExpectConnEx HFYConsume HYArchive HYOrder.
Definition full := journal ++ [XcArrive (t100 ++ out);
  XcRead 0 r100 0 (length t100) false MSend;
  XcRead 0 ans (length t100) (length t100 + length out) true MSend].
Lemma client_reads : XRun cl2 origin2 full (replay full).
Proof.
  destruct on_wire as [b R]. rewrite (xrun_state _ _ _ _ R) in R.
  let j := eval vm_compute in (replay journal) in change (XRun cl2 origin2 journal j) in R.
  advance (XcArrive (t100 ++ out)) ltac:(apply x_arrive;yes).
  advance (XcRead 0 r100 0 (length t100) false MSend)
    ltac:(plain; [split; [left;reflexivity|exists q_e,[],CKeep;split; [reflexivity|];
       split; [apply CS_read;exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _
          (proj2 (u100 false) out))|split;reflexivity]]|apply fin_same|
          split;[reflexivity|split;[reflexivity|split;[vm_compute;lia|exists q_e,[];split;reflexivity]]]]).
  advance (XcRead 0 ans (length t100) (length t100 + length out) true MSend)
    ltac:(match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_read c d k s q_e [] ans out [] _ _ _ _ _ _ _ _) end;
      first [intros z;apply CS_read; exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _
        (proj2 (valid_text false) z))|yes]).
  match goal with R : XRun _ _ _ _ |- _ => exact R end.
Qed.

Definition xy := [Emit bd bd].
Definition receive := [HFYConsume.Arrive (ser q_e); Fetch (ser q_e); Assign counted;
  Decode counted bd bd; Consume counted bd; Give counted bd;
  HFYConsume.Last counted [] []; Commit counted].
Lemma consumed : HFYConsume.path 0 receive 1 Free [] [] [] [].
Proof.
  apply (Submit _ (firstn 7 receive) _ _ _ counted (xy ++ [HFYUpload.Finish [] []])).
  apply (EndBody _ (firstn 6 receive) _ _ _ _ _ _ xy [] []).
  2: { change (HFSend.Ends KCount (snd (HFYUpload.header counted)) bd [] []). constructor. exact two. }
  apply (Application _ (firstn 5 receive)); [|reflexivity].
  apply (HFYConsume.Use _ (firstn 4 receive) _ _ _ _ _ []); [|reflexivity].
  apply (Block _ (firstn 3 receive) _ _ _ [] _ _ []).
  2: { apply More; [exact start_ok|exact (HFSend.PU_count _ bd 2 two ltac:(vm_compute;lia))|].
       intros _ n N. rewrite (HFSend.announces_one _ _ _ N two). vm_compute;lia. }
  apply (HFYConsume.Start _ (firstn 2 receive)); [|reflexivity|reflexivity|exact start_ok].
  apply (Prefetch _ (firstn 1 receive) _ _ _ []).
  change (HFYConsume.path 0 ([] ++ [HFYConsume.Arrive (ser q_e)]) 0 Free ([] ++ ser q_e) [] [] []).
  apply Network,Fresh.
Qed.

(** Only old step rules are checked on the serialization. Generation,
    cuts and credit are conclusions, not premises. *)
Definition rebuild q w d tr :=
  [XcStart 0 q (ser q) 0; XcWrite (ser q); XsArrive (ser q);
   XsTake 0 (Took q) 0 (length (ser q)) Reading false;
   XsAnswer 0 [info;final w d tr] false; XsWrite t100; XsWrite w;
   XcArrive (t100 ++ w);XcRead 0 r100 0 (length t100) false MSend;
   XcRead 0 (reply d tr) (length t100) (length t100 + length w) true MSend].
Definition projects q w d tr t :=
  exists h x, ORun hstd (ghf cl2 origin2) in_order cl2 origin2 (sourced h) x /\
    HXOrder.wire (sourced h) = t /\ Made_for (sourced h) (final w d tr) 0 /\
    Credited (sourced h) (final w d tr) 0 /\
    gens t = [info;final w d tr] /\ outs ToClient t = t100 ++ w /\
    outs ToServer t = ser q /\
    IRun hstd (ghf cl2 origin2) cl2 origin2 (map IEv h) (mkIst (o_two x) Idle).
Lemma lift q w d tr t b : XRun cl2 origin2 t b ->
  gens t = [info;final w d tr] ->
  In (XcRead 0 (reply d tr) (length t100) (length t100 + length w) true MSend) t ->
  outs ToClient t = t100 ++ w -> outs ToServer t = ser q -> projects q w d tr t.
Proof.
  intros R G I O A. destruct (hf_hrun hstd _ _ _ _ R) as (h & H & E).
  destruct (std_order _ _ _ _ _ _ H) as (x & X & Y).
  assert (W : HXOrder.wire (sourced h) = t) by (unfold HXOrder.wire;now rewrite plain_sourced).
  exists h,x. split; [exact X|]. split; [exact W|]. split.
  - assert (L : In (final w d tr) (gens (HXOrder.wire (sourced h)))) by (rewrite W,G;right;now left).
    destruct (made_some _ _ _ _ _ _ _ _ X L) as (j & J).
    rewrite (in_order_turn _ _ _ _ _ _ _ _ X J) in J. exact J.
  - split; [exists (reply d tr),true,MSend;now rewrite W|].
    split;[exact G|]. split;[exact O|]. split;[exact A|]. rewrite Y;now apply grow_embed.
Qed.
Theorem completed t w d tr b c z y :
  HFYConsume.path 0 c 1 Free [] [] [] [] -> layout 0 c 1 Free [z] ->
  HYChunk.path 0 t w d (Ended tr) b (Some 0) ->
  XRun cl2 origin2 (rebuild y w d tr) (replay (rebuild y w d tr)) ->
  packet z = ser y ->
  flat_map incoming c = ser y /\ b = w /\ writes t = t100 ++ b /\
  projects y w d tr (rebuild y w d tr).
Proof.
  intros P L Q R E. destruct (HYArchive.boundary _ _ _ _ _ _ _ _ _ [] z [] P L eq_refl) as (_ & U & _).
  cbn [flat_map charged app] in U. rewrite !app_nil_r,E in U.
  pose proof (actual_read _ _ _ _ _ _ _ Q) as K.
  destruct (sealed _ _ _ _ _ _ _ Q K) as [-> _].
  split; [exact U|]. split; [reflexivity|]. split; [exact (proj1 (proj2 (proj2 (facts _ _ _ _ _ _ _ Q))))|].
  eapply lift; [exact R|reflexivity|do 9 right;now left| |].
  all: cbn [outs rebuild flat_map];now rewrite ?app_nil_r.
Qed.
Lemma compact : XRun cl2 origin2 (rebuild q_e out (data piece) trailers)
  (replay (rebuild q_e out (data piece) trailers)).
Proof.
  destruct on_wire as [b R].
  destruct (xrun_split _ _ (firstn 6 journal) (skipn 6 journal) b
      ltac:(rewrite firstn_skipn;exact R)) as (v & V & _).
  rewrite (xrun_state _ _ _ _ V) in V.
  clear R. let j := eval vm_compute in (replay (firstn 6 journal)) in
    change (XRun cl2 origin2 (firstn 6 journal) j) in V.
  advance (XsWrite out) ltac:(apply x_swrite with (u:=[]);yes).
  advance (XcArrive (t100 ++ out)) ltac:(apply x_arrive;yes).
  advance (XcRead 0 r100 0 (length t100) false MSend)
    ltac:(plain; [split; [left;reflexivity|exists q_e,[],CKeep;split; [reflexivity|];
       split; [apply CS_read;exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _
          (proj2 (u100 false) out))|split;reflexivity]]|apply fin_same|
          split;[reflexivity|split;[reflexivity|split;[vm_compute;lia|exists q_e,[];split;reflexivity]]]]).
  advance (XcRead 0 ans (length t100) (length t100 + length out) true MSend)
    ltac:(match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_read c d k s q_e [] ans out [] _ _ _ _ _ _ _ _) end;
      first [intros z;apply CS_read; exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _
        (proj2 (valid_text false) z))|yes]).
  match goal with R : XRun _ _ _ _ |- _ => exact R end.
Qed.
Definition slot0 := (counted,xy ++ [HFYUpload.Finish [] []]).
Lemma logged : layout 0 receive 1 Free [slot0].
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intros [|[|i]] z H;try discriminate. injection H as <-. split;reflexivity.
  - split; [constructor; [|constructor]|split; [exact I|split;reflexivity]].
    exists xy,[],[]. split; [reflexivity|]. exists false. exact v_e.
Qed.
Theorem recut :
  projects q_e out (data piece) trailers full /\
  projects q_e out (data piece) trailers (rebuild q_e out (data piece) trailers) /\
  c_got (fst (replay full)) = [(0,r100);(0,ans)] /\
  flat_map incoming receive = ser q_e.
Proof.
  destruct HYChunk.alternatives as (_ & _ & _ & _ & _ & A & _).
  destruct (completed _ _ _ _ _ _ _ _ consumed logged (A 0) compact eq_refl) as (U & _ & _ & C).
  split; [eapply lift; [exact client_reads|reflexivity|do 11 right;now left|reflexivity|reflexivity]|].
  split; [exact C|]. split; [reflexivity|exact U].
Qed.
