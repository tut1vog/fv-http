(** * ES160 witness (file ESBytesWitness): a byte-level run with RFC responses

    [ESBytes] instantiated with [ESBytesRFC]: the request side is the
    length-prefixed carrier of [CompTrace] (as in [ESGenWitness]), every
    request is a GET; the response side is real HTTP/1.1 bytes written by
    [RSer.rser] and read by [Response.spec_resp].

    Two clients submit; both requests are dispatched on one slot; the
    back end commits client 0's request and writes "100 Continue" and
    then "200 OK" with a two-byte body.  The back end flushes the bytes
    in two pieces that cut the 200 response after five bytes.  The front
    end reads the 100 response; on the five bytes left it cannot read
    anything ([w_partial]); after the second flush it reads the 200
    response.  Both are handed to client 0 and are, up to [rsp_sim], the
    responses the back end generated; the first is interim, the second
    final; client 1's request is still waiting.  Model witness only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Response RSer Ambiguity CompSpec CompStream CompRefine CompTrace SDMsg ESRetry ESPool ESRes INVCore
  ESUnify ESResp ESGen ESBytes ESBytesRFC.
Import ListNotations.

Local Abbreviation T := (list nat).
Local Abbreviation BSt := (BStep nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc (fun _ => s_GET3) (fun _ => s_GET3)).
Local Abbreviation BB := (bstate nat T T T response byte bytes).
Local Abbreviation BI := (fun b : BB => b = binit nat T T T 1 response byte bytes).

Definition r100 : response := mkResponse (1, 1) 100 (bytes_of_nats [67; 111; 110; 116; 105; 110; 117; 101]) [] [] [].
Definition r200 : response :=
  mkResponse (1, 1) 200 (bytes_of_nats [79; 75])
    [(bytes_of_nats [67;111;110;116;101;110;116;45;76;101;110;103;116;104], bytes_of_nats [50])] (bytes_of_nats [104; 105]) [].

Lemma r100_ok : rwok s_GET3 r100. Proof. split; vm_compute; reflexivity. Qed.
Lemma r200_ok : rwok s_GET3 r200. Proof. split; vm_compute; reflexivity. Qed.

(** After the 100 response, five bytes of the 200 response: nothing to read. *)
Theorem w_partial : rd_rfc s_GET3 false (firstn 5 (rser r200)) = None.
Proof. vm_compute. reflexivity. Qed.

Ltac qsolve := repeat first [reflexivity | exact Logic.I | eapply SWrite | eapply SDeliver | eapply SReadAcc | (cbn; lia)].
Tactic Notation "fn" hyp(H) tactic(t) :=
  match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end; [|t]; cbn in H.
Ltac not_open := intros ? ?; discriminate.
Ltac not_disp := intros ? ? ?; discriminate.
Ltac not_in := cbn; intros Hn; repeat (destruct Hn as [Hn|Hn]; [discriminate Hn|]); exact Hn.
Ltac ureq c := eapply BSReq; [eapply FReq; [eapply VOther; [c|not_open|not_disp]|not_open]|not_open].
Ltac rdc := match goal with |- ?l = Some _ => let v := eval vm_compute in l in change l with v; reflexivity end.

Theorem bytes_full_run : exists b, Reach _ _ BI BSt b /\
  (exists x1 x2, b_dl _ _ _ _ _ _ _ b = [x1; x2] /\ rsp_sim x1 r100 /\ rsp_sim x2 r200 /\ rfin x1 = false /\ rfin x2 = true) /\
  map (d_rsp response) (v_dl _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ b))) = [r100; r200] /\
  GeneratedFor _ _ _ _ _ (b_f _ _ _ _ _ _ _ b) 0 0 /\ GeneratedFor _ _ _ _ _ (b_f _ _ _ _ _ _ _ b) 1 0 /\
  Delivered _ _ _ _ _ (b_f _ _ _ _ _ _ _ b) 0 0 /\ Delivered _ _ _ _ _ (b_f _ _ _ _ _ _ _ b) 1 0 /\
  Origin _ _ _ _ _ (b_f _ _ _ _ _ _ _ b) 0 0 /\ Origin _ _ _ _ _ (b_f _ _ _ _ _ _ _ b) 1 1 /\
  Unfinished _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ b)) 1 /\
  b_wire _ _ _ _ _ _ _ b 0 = [] /\ b_out _ _ _ _ _ _ _ b 0 = [].
Proof.
  assert (H : Reach _ _ BI BSt (binit nat T T T 1 response byte bytes)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [5]))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 [6]))).
  fn H (eapply BSOpen; eapply FOpen; eapply VOpen with (k := 0); reflexivity).
  fn H (eapply BSReq; [eapply FReq; [eapply VDispatch with (k := 0) (g := 0); try reflexivity; [not_in|intros; lia|qsolve]|not_open]|not_open]).
  fn H (ureq ltac:(eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity)).
  fn H (eapply BSReq; [eapply FReq; [eapply VDispatch with (k := 0) (g := 1); try reflexivity;
        [not_in|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn in E0; injection E0 as E0; discriminate E0|qsolve]|not_open]|not_open]).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ 2)); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [5]); solve [qsolve])).
  fn H (eapply BSGen with (m := 0); [eapply FGen with (k := 0) (x := r100) (m := 0); try reflexivity; eapply VResp; reflexivity
        |reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact r100_ok]).
  fn H (eapply BSGen with (m := 0); [eapply FGen with (k := 0) (x := r200) (m := 0); try reflexivity; eapply VResp; reflexivity
        |reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact r200_ok]).
  fn H (eapply BSFlush with (k := 0) (n := 30)).
  fn H (eapply BSRead with (k := 0) (p := 0); [reflexivity|reflexivity|cbn; left; reflexivity|reflexivity|reflexivity|rdc
        |eapply FRead; eapply VRead with (k := 0); reflexivity]).
  fn H (eapply BSFlush with (k := 0) (n := 100)).
  fn H (eapply BSRead with (k := 0) (p := 0); [reflexivity|reflexivity|cbn; left; reflexivity|reflexivity|reflexivity|rdc
        |eapply FRead; eapply VRead with (k := 0); reflexivity]).
  eexists. split; [exact H|]. cbn.
  split; [eexists _, _; split; [reflexivity|unfold rsp_sim; repeat split; first [reflexivity | apply fs_sim_refl | (repeat constructor) | vm_compute; reflexivity]]|].
  split; [reflexivity|].
  split; [eexists _, _, _, 0, _; split; [reflexivity|split; [reflexivity|split; [cbn; left; reflexivity|repeat split]]]|].
  split; [eexists _, _, _, 0, _; split; [reflexivity|split; [reflexivity|split; [cbn; right; left; reflexivity|repeat split]]]|].
  split; [eexists; split; reflexivity|]. split; [eexists; split; reflexivity|].
  split; [exists 0, [5]; split; reflexivity|]. split; [exists 1, [6]; split; reflexivity|].
  split; [split; [cbn; lia|]; intros (d & I & F0 & C); cbn in I, C;
          destruct I as [<-|[<-|[]]]; cbn in C; repeat (destruct C as [C|C]; [discriminate C|]); exact C|].
  split; vm_compute; reflexivity.
Qed.
