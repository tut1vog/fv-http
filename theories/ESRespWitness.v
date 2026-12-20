(** * ES140 witnesses (file ESRespWitness)

    On the length-prefixed carrier of [CompTrace] ([lp_bytes],
    [lp_read]), responses are pairs (tag, final?):

    - [resp_multi]: one slot, two clients.  Client 0's request is sent,
      the connection is released ([URelease]) before any response, and
      client 1's request is sent on the same connection.  The back end
      writes an interim and a final response; both go to client 0.
      Client 1's request is still waiting ([Unfinished]): a finite prefix
      need not answer, and release did not complete anything;
    - [resp_cross_slot]: one client's two requests on two slots; the
      response to the second arrives first.  [ESResp.resp_order] needs
      one (slot, generation).

    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDMsg ESRetry ESPool ESRes INVCore ESUnify ESResp.
Import ListNotations.

Local Abbreviation T := (list nat).
Local Abbreviation Rs := (nat * bool)%type.
Local Abbreviation V := (vst nat T T T Rs).
Local Abbreviation VSt := (VStep nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) Rs snd).
Local Abbreviation VI1 := (fun v : V => v = vinit nat T T T 1 Rs).
Local Abbreviation VI2 := (fun v : V => v = vinit nat T T T 2 Rs).

Ltac qsolve := repeat first [reflexivity | exact Logic.I | eapply SWrite | eapply SDeliver | eapply SReadAcc | (cbn; lia)].
Tactic Notation "vn" hyp(H) tactic(t) :=
  match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end; [|t]; cbn in H.
Ltac not_open := intros ? ?; discriminate.
Ltac not_disp := intros ? ? ?; discriminate.
Ltac not_in := cbn; intros Hn; repeat (destruct Hn as [Hn|Hn]; [discriminate Hn|]); exact Hn.

Theorem resp_multi : exists v, Reach _ _ VI1 VSt v /\
  v_dl _ _ _ _ _ v = [DL Rs 0 0 0 0 (100, false) false; DL Rs 0 0 0 0 (101, true) true] /\
  v_sent _ _ _ _ _ v = [(0, 0, 0, 0); (0, 0, 1, 1)] /\
  rq Rs (v_r _ _ _ _ _ v 0) = [(1, 1)] /\
  ReqOrigin _ _ _ _ _ v 0 0 /\ ReqOrigin _ _ _ _ _ v 1 1 /\ Unfinished _ _ _ _ _ v 1.
Proof.
  assert (H : Reach _ _ VI1 VSt (vinit nat T T T 1 Rs)) by (apply RInit; reflexivity).
  vn H (eapply VOther; [eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [5])|not_open|not_disp]).
  vn H (eapply VOther; [eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 [6])|not_open|not_disp]).
  vn H (eapply VOpen with (k := 0); reflexivity).
  vn H (eapply VDispatch with (k := 0) (g := 0); try reflexivity; [not_in|intros; lia|qsolve]).
  vn H (eapply VOther; [eapply (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0); reflexivity|not_open|not_disp]).
  vn H (eapply VDispatch with (k := 0) (g := 1); try reflexivity;
        [not_in|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn in E0; injection E0 as E0; discriminate E0|qsolve]).
  vn H (eapply VResp with (k := 0) (x := (100, false)); reflexivity).
  vn H (eapply VResp with (k := 0) (x := (101, true)); reflexivity).
  vn H (eapply VRead with (k := 0); reflexivity).
  vn H (eapply VRead with (k := 0); reflexivity).
  eexists. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [exists 0, [5]; split; reflexivity|]. split; [exists 1, [6]; split; reflexivity|].
  split; [cbn; lia|]. intros (d & I & F & C). cbn in I, C.
  destruct I as [<-|[<-|[]]]; cbn in C; repeat (destruct C as [C|C]; [discriminate C|]); exact C.
Qed.

Theorem resp_cross_slot : exists v, Reach _ _ VI2 VSt v /\
  v_dl _ _ _ _ _ v = [DL Rs 0 1 0 0 (7, true) true; DL Rs 0 0 0 0 (8, true) true] /\
  v_sent _ _ _ _ _ v = [(0, 0, 0, 0); (1, 0, 0, 1)] /\
  map fst (u_sub _ _ _ _ (v_u _ _ _ _ _ v)) = [0; 0] /\ map fst (u_disp _ _ _ _ (v_u _ _ _ _ _ v)) = [0; 1].
Proof.
  assert (H : Reach _ _ VI2 VSt (vinit nat T T T 2 Rs)) by (apply RInit; reflexivity).
  vn H (eapply VOther; [eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [5])|not_open|not_disp]).
  vn H (eapply VOther; [eapply (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [6])|not_open|not_disp]).
  vn H (eapply VOpen with (k := 0); reflexivity).
  vn H (eapply VOpen with (k := 1); reflexivity).
  vn H (eapply VDispatch with (k := 0) (g := 0); try reflexivity; [not_in|intros; lia|qsolve]).
  vn H (eapply VDispatch with (k := 1) (g := 1); try reflexivity;
        [not_in|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn; left; reflexivity|qsolve]).
  vn H (eapply VResp with (k := 1) (x := (7, true)); reflexivity).
  vn H (eapply VRead with (k := 1); reflexivity).
  vn H (eapply VResp with (k := 0) (x := (8, true)); reflexivity).
  vn H (eapply VRead with (k := 0); reflexivity).
  eexists. split; [exact H|]. repeat split.
Qed.
