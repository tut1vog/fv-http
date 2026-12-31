(** * FS-I-A, FS03: the run of [FSHead.head8s] under SD 2.1

    [FSHead.sent_counter] is about the frozen SD 2.0.  SD 2.1 takes the
    source and the use from the acts of the execution
    ([TRMade1]) and everything else from the same deeds
    ([TRLinkOld.new_split]), so it has the same end of the response:

    - [sent21]: however the sources and the uses of [head8s] are
      registered, SD 2.1 finds a desync;
    - [sent21_some]: there is such a registration, with the source on the
      request of the HEAD.

    So the YES of [HSDSd21.s21_safe] does not carry over when [H1sent] is
    put in the place of H₁, for a reason that is not on the wire.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSettled TRHop TRCommon TRGate TRDesync TRPledge TRShape TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkOld TRNumber TRMade1 HSIdle HSRefuse HSLimit HSDOne HSDInterp HSDHead FSHead.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation cz := cl_should.
Local Abbreviation dz := origin_late.

Theorem sent21 rt b : RRun (std dz) cz dz rt b -> TRMade1.conn rt = head8s -> Desync_on (pledge1 (std dz) cz dz rt).
Proof.
  intros R E. pose proof (new_split (std dz) cz dz (solid_std dz) Http1 rt (ex_intro _ b R) I) as Sp. cbn [g_side g_conn engine_of engine1] in Sp. apply (proj2 Sp). left. rewrite E.
  cbn [Rest_on]. assert (Up : forall d, plain d -> deeds1 head8s d -> pledged_deeds (std dz) cz dz head8s d) by (intros d P H; left; apply Q_deed; [destruct d; first [reflexivity|destruct P]|exact H]).
  left. apply (DM_short _ false 0 (stop g8) Over z8).
  - apply Up; [exact I|]. apply (H_reply head8s g8 true false); [vm_compute; now left|exact g8_framed].
  - apply Up; [exact I|]. apply (H_read head8s 0 0 z8 true false); [vm_compute; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.

Lemma s_ready : Ready (fun _ => Some 0) head8s.
Proof.
  intros c1 v c2 p j' E _ S. injection S as <-. unfold head8s in E. cbn [firstn app head8] in E.
  do 11 (destruct c1 as [|e c1]; [cbn in E; first [discriminate E | unfold Begun1; vm_compute; lia]|cbn in E; first [discriminate E|injection E as <- E]]).
  all: destruct c1; discriminate E.
Qed.
Theorem sent21_some : exists rt b, RRun (std dz) cz dz rt b /\ TRMade1.conn rt = head8s /\ Desync_on (pledge1 (std dz) cz dz rt).
Proof.
  destruct (lift_run _ _ _ _ _ _ (proj2 (run_std _ _ _ _) head8s_xrun) s_ready) as [R C]. exists (lift (fun _ => Some 0) head8s), (replay head8s).
  split; [exact R|split; [exact C|exact (sent21 _ _ R C)]].
Qed.
