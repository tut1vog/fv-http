(** * ES118-ES120 witnesses (file ESShareWitness)

    On the length-prefixed carrier of [CompTrace] ([lp_bytes], [lp_read]):

    - [shared_persistent]: one connection carries the requests of two
      clients one after the other (persistent use, cross-client
      sharing); client 1's request, submitted second, is dispatched and
      committed first; each commit's origin is its own client's request;
    - [cross_conn_inversion]: one client's two requests on two
      connections commit in the opposite order: per-client order holds
      on one connection ([ESShare.share_client_order]) and not across
      connections; there is no global completion order.

    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDMsg ESRetry ESPool INVCore ESShare.
Import ListNotations.

Local Abbreviation T := (list nat).
Local Abbreviation XI := (fun x : xst nat T T T => x = xinit nat T T T).
Local Abbreviation XSt1 := (XStep nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 1).
Local Abbreviation XSt2 := (XStep nat T T T lp_bytes (fun _ => True) lp_read (fun w => w) 2).

Ltac qsolve := repeat first [reflexivity | exact Logic.I | eapply SWrite | eapply SDeliver | eapply SReadAcc | (cbn; lia)].
Tactic Notation "xw" hyp(H) uconstr(c) :=
  match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end; [|eapply c; solve [qsolve]]; cbn in H.
Tactic Notation "xn" hyp(H) := match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end.
Ltac not_disp := cbn; intros Hn; repeat (destruct Hn as [Hn|Hn]; [discriminate Hn|]); exact Hn.

Theorem shared_persistent : exists x, Reach _ _ XI XSt1 x /\
  x_log _ _ _ _ x = [(0, 0, [6]); (0, 1, [5])] /\ map fst (x_disp _ _ _ _ x) = [1; 0] /\
  map (c_reqs _ _ _) (x_conns _ _ _ _ x) = [[0; 1]] /\
  Origin _ _ _ _ x 0 1 /\ Origin _ _ _ _ x 1 0 /\ map fst (x_sub _ _ _ _ x) = [0; 1].
Proof.
  assert (H : Reach _ _ XI XSt1 (xinit nat T T T)) by (apply RInit; reflexivity).
  xw H (XSubmit _ _ _ _ _ _ _ _ _ _ _ _ _ 0 [5]).
  xw H (XSubmit _ _ _ _ _ _ _ _ _ _ _ _ _ 1 [6]).
  xn H; [|eapply (XOpen _ _ _ _ _ _ _ _ _ _ _ _ _ 0); [lia|intros c []]]. cbn in H.
  xn H; [|eapply (XDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ 1); try reflexivity;
    [not_disp|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn in E0; injection E0 as E0; discriminate E0|qsolve]]. cbn in H.
  xw H (XRelease _ _ _ _ _ _ _ _ _ _ _ _ _ 0).
  xn H; [|eapply (XDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ 0); try reflexivity; [not_disp|intros; lia|qsolve]]. cbn in H.
  xw H (XBack _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ (EDeliver _ 4)).
  xw H (XCommit _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ [6]).
  xw H (XCommit _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ [5]).
  eexists. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [|split; [|reflexivity]].
  - exists 0, 0, [6]. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - exists 0, 1, [5]. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

Theorem cross_conn_inversion : exists x, Reach _ _ XI XSt2 x /\
  map fst (x_sub _ _ _ _ x) = [0; 0] /\ x_log _ _ _ _ x = [(1, 0, [6]); (0, 0, [5])] /\
  Origin _ _ _ _ x 0 1 /\ Origin _ _ _ _ x 1 0.
Proof.
  assert (H : Reach _ _ XI XSt2 (xinit nat T T T)) by (apply RInit; reflexivity).
  xw H (XSubmit _ _ _ _ _ _ _ _ _ _ _ _ _ 0 [5]).
  xw H (XSubmit _ _ _ _ _ _ _ _ _ _ _ _ _ 0 [6]).
  xn H; [|eapply (XOpen _ _ _ _ _ _ _ _ _ _ _ _ _ 0); [lia|intros c []]]. cbn in H.
  xn H; [|eapply (XOpen _ _ _ _ _ _ _ _ _ _ _ _ _ 1); [lia|intros c [<-|[]] _; cbn; lia]]. cbn in H.
  xn H; [|eapply (XDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ 0); try reflexivity; [not_disp|intros; lia|qsolve]]. cbn in H.
  xn H; [|eapply (XDispatch _ _ _ _ _ _ _ _ _ _ _ _ _ 1 _ 1); try reflexivity;
    [not_disp|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn; left; reflexivity|qsolve]]. cbn in H.
  xw H (XBack _ _ _ _ _ _ _ _ _ _ _ _ _ 1 _ (EDeliver _ 2)).
  xw H (XCommit _ _ _ _ _ _ _ _ _ _ _ _ _ 1 _ [6]).
  xw H (XBack _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ (EDeliver _ 2)).
  xw H (XCommit _ _ _ _ _ _ _ _ _ _ _ _ _ 0 _ [5]).
  eexists. split; [exact H|]. split; [reflexivity|]. split; [reflexivity|]. split.
  - exists 1, 0, [6]. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
  - exists 0, 0, [5]. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.
