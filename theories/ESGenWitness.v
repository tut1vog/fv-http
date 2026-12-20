(** * ES150 witness (file ESGenWitness)

    A whole request-response run on the length-prefixed carrier of
    [CompTrace] ([lp_bytes], [lp_read]), responses as (tag, final?):
    two clients submit; both requests are dispatched on one slot (the
    connection is released in between); the back end reads and commits
    client 0's request, generates an interim and a final response for it
    ([FGen], under the back-end contract), and the front end reads both
    and hands them to client 0.  Each delivery was generated for request
    0, which client 0 sent ([GeneratedFor], [Origin]); client 1's request
    is still waiting ([Unfinished]).

    Model witness only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDMsg ESRetry ESPool ESRes INVCore ESUnify ESResp ESGen.
Import ListNotations.

Local Abbreviation T := (list nat).
Local Abbreviation Rs := (nat * bool)%type.
Local Abbreviation F := (fstate nat T T T Rs).
Local Abbreviation FSt := (FStep nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) Rs snd).
Local Abbreviation FI := (fun f : F => f = finit nat T T T 1 Rs).

Ltac qsolve := repeat first [reflexivity | exact Logic.I | eapply SWrite | eapply SDeliver | eapply SReadAcc | (cbn; lia)].
Tactic Notation "fn" hyp(H) tactic(t) :=
  match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end; [|t]; cbn in H.
Ltac not_open := intros ? ?; discriminate.
Ltac not_disp := intros ? ? ?; discriminate.
Ltac not_in := cbn; intros Hn; repeat (destruct Hn as [Hn|Hn]; [discriminate Hn|]); exact Hn.
Ltac ureq c := eapply FReq; [eapply VOther; [c|not_open|not_disp]|not_open].

Theorem gen_full_run : exists f, Reach _ _ FI FSt f /\
  v_dl _ _ _ _ _ (f_v _ _ _ _ _ f) = [DL Rs 0 0 0 0 (10, false) false; DL Rs 0 0 0 0 (11, true) true] /\
  f_gen _ _ _ _ _ f = [(0, 0, 0, 0); (0, 0, 1, 0)] /\ f_rd _ _ _ _ _ f = [0; 1] /\
  map (fun e => (l_slot T e, l_gen T e, l_idx T e, l_src T e, l_q T e)) (u_log _ _ _ _ (v_u _ _ _ _ _ (f_v _ _ _ _ _ f))) = [(0, 0, 0, Some 0, [5])] /\
  GeneratedFor _ _ _ _ _ f 0 0 /\ GeneratedFor _ _ _ _ _ f 1 0 /\ Delivered _ _ _ _ _ f 0 0 /\ Delivered _ _ _ _ _ f 1 0 /\
  Origin _ _ _ _ _ f 0 0 /\ Origin _ _ _ _ _ f 1 1 /\ Unfinished _ _ _ _ _ (f_v _ _ _ _ _ f) 1.
Proof.
  assert (H : Reach _ _ FI FSt (finit nat T T T 1 Rs)) by (apply RInit; reflexivity).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [5]))).
  fn H (ureq ltac:(eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 [6]))).
  fn H (eapply FOpen; eapply VOpen with (k := 0); reflexivity).
  fn H (eapply FReq; [eapply VDispatch with (k := 0) (g := 0); try reflexivity; [not_in|intros; lia|qsolve]|not_open]).
  fn H (ureq ltac:(eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity)).
  fn H (eapply FReq; [eapply VDispatch with (k := 0) (g := 1); try reflexivity;
        [not_in|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn in E0; injection E0 as E0; discriminate E0|qsolve]|not_open]).
  fn H (ureq ltac:(eapply (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ 2)); solve [qsolve])).
  fn H (ureq ltac:(eapply (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [5]); solve [qsolve])).
  fn H (eapply FGen with (k := 0) (x := (10, false)) (m := 0); try reflexivity; eapply VResp; reflexivity).
  fn H (eapply FGen with (k := 0) (x := (11, true)) (m := 0); try reflexivity; eapply VResp; reflexivity).
  fn H (eapply FRead; eapply VRead with (k := 0); reflexivity).
  fn H (eapply FRead; eapply VRead with (k := 0); reflexivity).
  eexists. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [eexists _, _, _, 0, _; split; [reflexivity|split; [reflexivity|split; [cbn; left; reflexivity|repeat split]]]|].
  split; [eexists _, _, _, 0, _; split; [reflexivity|split; [reflexivity|split; [cbn; right; left; reflexivity|repeat split]]]|].
  split; [eexists; split; reflexivity|]. split; [eexists; split; reflexivity|].
  split; [exists 0, [5]; split; reflexivity|]. split; [exists 1, [6]; split; reflexivity|].
  split; [cbn; lia|]. intros (d & I & F0 & C). cbn in I, C.
  destruct I as [<-|[<-|[]]]; cbn in C; repeat (destruct C as [C|C]; [discriminate C|]); exact C.
Qed.
