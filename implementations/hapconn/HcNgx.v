(** * DELTA-IV-C (file HcNgx): nginx's own records of its two lines

    - [own_lens]: how long each request was, by nginx's own marks of where
      its parser stood ([D.l_beg], [D.l_end]); HAProxy is not looked at;
    - [own_units]: the octets of the request line that nginx has received,
      with those marks.  Of a request that it has not read to its end only
      the first octet is shown: its parser may have buffered more;
    - [own_rsps]: the responses, in the order written, with the number of the
      request that each is for;
    - [live_only]: after the close there is no step, so nothing is added;
    - [read_ends_c]: a reader in chunks has its end exactly when it has read
      the whole text that nginx wrote.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From NginxFV Require SpecChunked.
From FvNgxBridge Require ReqLineStep IVNgxTarget ImplDecide.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import HapFeedOut HapFeed.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx HapFwdObs.
From IVLife Require Import NgxPartial.
From DMJoint Require Import NgxCorr NgxReadsAs ChunkReads RespAgree.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From FvHttp Require Import RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid DeltaTable DeltaPend DeltaPendTab.
From IVDelta Require Import DeltaAnySpans DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut DeltaSeqNow DeltaSeqHead DeltaSeqNgx DeltaSeqRead DeltaSeqJoint DeltaSeqAns DeltaSeqCut DeltaSeqTab DeltaSeqHalf.
From IVDelta Require Import DeltaGiveUp DeltaFactTR DeltaCore DeltaHalf DeltaReuse DeltaAnySafe.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
From DMJoint Require PartRead.
From IVDelta Require Import DeltaSeqSafe DeltaMixHap DeltaMixJoint DeltaMixTab.
From DMSource Require Import EarlyConn EarlyFacts.
From DMAttr Require Import LineCuts ConnRun ConnSide ConnBook ConnUnits ConnReal.
From IVDelta Require Import DeltaRespText DeltaRespPart.
From IVHapConn Require Import HcUnits.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The end, in chunks *)
Theorem read_ends_c m r o x z u h w y d s : O.resp_ok r -> Chk_resp m r o -> x ++ z = ngx_chk r o ++ u -> copens m x = Some h -> content h x = w ++ y -> rrun RSize w d s ->
  (s = RDone <-> oh_len h + length w = length (ngx_chk r o)).
Proof.
  intros Ok [_ _ Bd] Ex H Ec R. destruct (copens_more _ _ _ z H) as (H' & _ & Ec'). rewrite Ex in H', Ec'. destruct (copens_chk _ _ _ _ _ Ok H') as (_ & _ & L & C). rewrite C, Ec, <- app_assoc in Ec'.
  pose proof (out_whole _ _ _ u Bd) as Ch. rewrite Ec' in Ch. destruct (front_read _ _ _ _ _ _ _ R Ch) as (b & Eb & Rs). apply (f_equal (@length _)) in Ec'. rewrite !length_app in Ec'. unfold ngx_chk. rewrite length_app. split.
  - intros ->. destruct Rs as (_ & Ez). apply (f_equal (@length _)) in Ez. rewrite ?length_app in *. lia.
  - intros Q. destruct s; try reflexivity; exfalso; apply rest_len in Rs; try discriminate; rewrite length_app in Rs; lia.
Qed.

(** ** The records *)
Fixpoint gaps (a : nat) (l : list nat) : list nat := match l with [] => [] | e :: l => (e - a) :: gaps e l end.
Lemma gaps_len l : forall a, length (gaps a l) = length l. Proof. induction l as [|e l IH]; intros a; cbn; [reflexivity|now rewrite IH]. Qed.
Lemma gaps_of l : forall a ls, length l <= length ls -> (forall n e, nth_error l n = Some e -> e = a + total (firstn (S n) ls)) -> gaps a l = firstn (length l) ls.
Proof.
  induction l as [|e l IH]; intros a ls Le H; [reflexivity|]. destruct ls as [|u ls]; [cbn in Le; lia|]. pose proof (H 0 e eq_refl) as E. cbn in E. cbn [gaps length firstn]. rewrite E at 1. f_equal; [lia|].
  apply IH; [cbn in Le; lia|]. intros n e' N. rewrite (H (S n) e' N), E. cbn. unfold total. cbn. lia.
Qed.
Section NGX.
Variable K0 : list Z.
Definition own_end (l : D.life) : nat := Z.to_nat (NgxFacts.shift K0 (D.l_beg l) (D.l_tb l) + D.stands (D.l_end l)).
Definition own_lens (s : D.st) : list nat := gaps 0 (map own_end (D.s_lives s)).
Definition own_seen (s : D.st) : nat := Nat.min (length (D.s_got s)) (S (total (own_lens s))).
Definition own_units (s : D.st) : list piece := units (own_lens s) (own_seen s).
Definition own_rsp (e : D.out_ev) : rsp := (D.e_no e, D.e_final e, length (D.e_text e)).
Definition own_rsps (s : D.st) : list rsp := map own_rsp (D.s_resp s).
End NGX.
Lemma own_ends l : ends_e (map own_rsp l) = DeltaSeqNgx.finals l.
Proof. induction l as [|e l IH]; [reflexivity|]. unfold ends_e, DeltaSeqNgx.finals in *. cbn. destruct (D.e_final e); cbn; now rewrite IH. Qed.
Lemma own_far l k : far_e (map own_rsp l) k = upto l k.
Proof.
  unfold far_e, upto. rewrite firstn_map, map_map. generalize (firstn k l). clear. intros l. induction l as [|e l IH]; [reflexivity|]. unfold total, DMNginx.NgxFacts.texts in *. cbn in *. rewrite length_app, <- IH. reflexivity.
Qed.
Lemma live_only cd s s' : sq_step cd s s' -> D.s_shut s = false.
Proof. intros [S|S|h b m r o S _ _ _ _ _ _ _ _|a b _ Sh _ _ _ _|h b m r o c S _ _ _ _ _ _ _ _]; [destruct S; reflexivity|destruct S; reflexivity|destruct S; reflexivity|exact Sh|destruct S; reflexivity]. Qed.

Section RUN.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KA : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Local Abbreviation cd := (ocd V Call Disp PCall KA IR BR CR K0 Expects).
Theorem own_turn s : sq_run cd s -> In_turn (own_rsps s).
Proof.
  intros R. pose proof (nums_run _ _ R) as Nu. pose proof (shaped V Call Disp PCall KA IR BR CR K0 Expects IRm BRm BRi CRm _ R) as Shp. rewrite Forall_forall in Shp. unfold own_rsps. split.
  - intros k x E. rewrite nth_error_map in E. destruct (nth_error (D.s_resp s) k) as [e|] eqn:N; [|discriminate E]. injection E as <-. rewrite firstn_map, own_ends. exact (nu_ev _ Nu _ _ N).
  - intros x I. apply in_map_iff in I as (e & <- & I). destruct (Shp e I) as (_ & Sh). cbn. destruct (D.e_final e); [|rewrite Sh; cbn; lia]. destruct Sh as (m & r & Ok & [Le Et|o Kr Et] & _); rewrite Et.
    + unfold O.resp_text. apply msg_some.
    + unfold ngx_chk, ngx_head. cbn. lia.
Qed.
End RUN.
Print Assumptions own_turn.
Print Assumptions read_ends_c.
