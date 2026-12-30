(** A nonempty completion set for an actual G9 prefix, compared
    with every peer response having the same locally available bytes. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFServerConn
 HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx
 QARead QAKeep QABound QARecv TRPledge HXWrite HXReply HXPledge HXPledgeTR
 HXFinal HXGrow HXGrowStd HXGrowFact HXGrowEx.
Import ListNotations.

Definition possible v := exists p r k, RspOctets p (req_method qa) (head3 ++ first1 ++ v) r k.
Theorem same_input v : possible v <-> length v = 2.
Proof.
  split; [|intros L;exists rstrict,(resp3 v),CKeep;exact (resp3_text v L)].
  intros (p & r & k & P).
  pose (z := [x00;x00]).
  assert (L : length (firstn 2 (v ++ z)) = 2).
  { rewrite length_firstn,length_app. unfold z. cbn [length]. lia. }
  pose proof (proj2 (resp3_text _ L false) (skipn 2 (v ++ z))) as R.
  pose proof (proj2 (P false) z) as S.
  rewrite <- !app_assoc,firstn_skipn in R. rewrite <- !app_assoc in S.
  pose proof (proj1 (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ R S)) as E.
  apply (f_equal (@length byte)) in E. rewrite length_skipn,length_app in E.
  unfold z in E. cbn [length] in E. lia.
Qed.
Theorem fixed :
  (exists v, possible v) /\
  (forall v, possible v ->
    exists b, IRun hstd g0 cl2 origin2 (half op3 ++ finish3 v) (mkIst b Idle) /\
      length (outs ToClient (wire (half op3 ++ finish3 v))) = length HFDuplexEx.ok3 /\
      c_got (fst b) = [(0,resp3 v)]) /\
  (exists b, IRun hstd g0 cl2 origin2 (half op3 ++ quit3)
    (mkIst b (Stopped (grown op3 first1))) /\ ~ Grown_final (half op3 ++ quit3) 0).
Proof.
  split; [exists [x00;x00];apply same_input;reflexivity|]. split.
  - intros v P. apply same_input in P.
    destruct (open_to_all _ P) as (b & R & O & C & _). exists b.
    split; [exact R|]. split; [rewrite O,!length_app,P;reflexivity|exact C].
  - destruct or_given_up as (b & R & _ & _ & _ & N & _). now exists b.
Qed.

(** The separation on the request side has a real completion too. *)
Theorem local_only : exists t a z,
  (exists u b, HRun hstd (only free_ cl2 px) cl2 px (t ++ u) b /\
      In (a,z) (msgs ToServer u)) /\
  (forall u b k, HRun hstd (only free_ cl2 px) cl2 px (t ++ u) b ->
     In (a,k) (msgs ToServer u) -> k = z) /\
  ~ Firm_pledge hstd free_ px cl2 t a z.
Proof.
  destruct (not_firm hstd) as (t & a & z & (_ & A & B) & N & _).
  now exists t,a,z.
Qed.
