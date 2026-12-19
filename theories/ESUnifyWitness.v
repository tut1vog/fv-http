(** * ES129-ES130 witnesses (file ESUnifyWitness)

    On the length-prefixed carrier of [CompTrace] ([lp_bytes], [lp_read]):

    - [unify_multi_gen]: one slot, two clients, two generations.  Client
      1's request, submitted second, is dispatched on generation 0 and
      committed; that connection is closed, reclaimed and wiped; the slot
      is reopened as generation 1 and carries client 0's request.  Both
      commits are on slot 0, told apart by their generation, each with
      its own dispatch source;
    - [unify_cross_slot]: one client's two requests on two slots commit
      in the opposite order: [ESUnify.unify_client_order] needs one
      (slot, generation).

    Model witnesses only; nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDMsg ESRetry ESPool ESRes INVCore ESUnify.
Import ListNotations.

Local Abbreviation T := (list nat).
Local Abbreviation UI1 := (fun u : ust nat T T T => u = uinit nat T T T 1).
Local Abbreviation UI2 := (fun u : ust nat T T T => u = uinit nat T T T 2).
Local Abbreviation USt := (UStep nat T T T lp_bytes (fun _ => True) lp_read (fun w => w)).

Ltac qsolve := repeat first [reflexivity | exact Logic.I | eapply SWrite | eapply SDeliver | eapply SReadAcc | (cbn; lia)].
Tactic Notation "un" hyp(H) uconstr(c) :=
  match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end; [|eapply c; solve [qsolve]]; cbn in H.
Tactic Notation "un0" hyp(H) := match type of H with Reach ?S ?E ?I ?St _ => eapply (RNext S E I St) in H end.
Ltac not_disp := cbn; intros Hn; repeat (destruct Hn as [Hn|Hn]; [discriminate Hn|]); exact Hn.

Definition ids (u : ust nat T T T) : list (nat * nat * nat * option nat) :=
  map (fun e => (l_slot T e, l_gen T e, l_idx T e, l_src T e)) (u_log _ _ _ _ u).

Theorem unify_multi_gen : exists u, Reach _ _ UI1 USt u /\
  ids u = [(0, 0, 0, Some 0); (0, 1, 0, Some 1)] /\ map (l_q T) (u_log _ _ _ _ u) = [[6]; [5]] /\
  u_disp _ _ _ _ u = [(1, [6]); (0, [5])] /\ map fst (u_sub _ _ _ _ u) = [0; 1] /\
  map (s_gen nat T T) (u_slots _ _ _ _ u) = [2].
Proof.
  assert (H : Reach _ _ UI1 USt (uinit nat T T T 1)) by (apply RInit; reflexivity).
  un H (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [5]).
  un H (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 1 [6]).
  un H (UOpen _ _ _ _ _ _ _ _ _ _ _ _ 0).
  un0 H; [|eapply (UDispatch _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ 1); try reflexivity;
    [not_disp|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn in E0; injection E0 as E0; discriminate E0|qsolve]]. cbn in H.
  un H (URelease _ _ _ _ _ _ _ _ _ _ _ _ 0).
  un H (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ 2)).
  un H (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [6]).
  un H (UClose _ _ _ _ _ _ _ _ _ _ _ _ 0).
  un H (UReclaim _ _ _ _ _ _ _ _ _ _ _ _ 0).
  un H (UWipe _ _ _ _ _ _ _ _ _ _ _ _ 0).
  un H (UOpen _ _ _ _ _ _ _ _ _ _ _ _ 0).
  un0 H; [|eapply (UDispatch _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ 0); try reflexivity; [not_disp|intros; lia|qsolve]]. cbn in H.
  un H (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ 2)).
  un H (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [5]).
  eexists. split; [exact H|]. repeat split.
Qed.

Theorem unify_cross_slot : exists u, Reach _ _ UI2 USt u /\
  map fst (u_sub _ _ _ _ u) = [0; 0] /\ ids u = [(1, 0, 0, Some 1); (0, 0, 0, Some 0)] /\
  map (l_q T) (u_log _ _ _ _ u) = [[6]; [5]] /\ u_disp _ _ _ _ u = [(0, [5]); (1, [6])].
Proof.
  assert (H : Reach _ _ UI2 USt (uinit nat T T T 2)) by (apply RInit; reflexivity).
  un H (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [5]).
  un H (USubmit _ _ _ _ _ _ _ _ _ _ _ _ 0 [6]).
  un H (UOpen _ _ _ _ _ _ _ _ _ _ _ _ 0).
  un H (UOpen _ _ _ _ _ _ _ _ _ _ _ _ 1).
  un0 H; [|eapply (UDispatch _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ 0); try reflexivity; [not_disp|intros; lia|qsolve]]. cbn in H.
  un0 H; [|eapply (UDispatch _ _ _ _ _ _ _ _ _ _ _ _ 1 _ _ 1); try reflexivity;
    [not_disp|intros g0 r0 Lt E0; assert (g0 = 0) by lia; subst g0; cbn; left; reflexivity|qsolve]]. cbn in H.
  un H (UBack _ _ _ _ _ _ _ _ _ _ _ _ 1 _ _ (EDeliver _ 2)).
  un H (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 1 _ _ [6]).
  un H (UBack _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ (EDeliver _ 2)).
  un H (UCommit _ _ _ _ _ _ _ _ _ _ _ _ 0 _ _ [5]).
  eexists. split; [exact H|]. repeat split.
Qed.
