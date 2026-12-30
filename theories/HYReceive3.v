(** Refine one POST response with client-side actions. Knowing the
    QUIC final size need not wait for the last read. A separate drain
    indication from the stream layer seals the local read buffer. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3Control HFH3Frames HFH3Transport
 HFXH3Free HFXH3End HFYLocal HYDirect3 HYBasis3.
Import ListNotations.

Inductive action := Old (e : cev) | Notice (size : nat) | Check | Part (b : bytes)
 | Whole (b : bytes).
Definition lower := flat_map (fun a => match a with Old e => [e] | _ => [] end).
Definition body t := flat_map (fun e => match e with
 | CX (XRead AtClient 0 _ (UFrame (FData b))) => b
 | _ => [] end) t.

(** The wide path permits an arbitrary declaration. The policy below
    tests a certificate issued by Check, never the declaration itself. *)
Inductive path : list action -> list cev -> ist -> option nat -> bool -> bool -> Prop :=
| Start : path [] [] ist0 None false false
| Read t c s n v d x r : path t c s n v d -> XStep s x r ->
    path (t ++ [Old (CX x)]) (c ++ [CX x]) r n false d
| Learn t c s n v d : path t c s n v d -> x_fin s AtServer 0 = true ->
    path (t ++ [Notice (length (x_txt s AtServer 0))]) c s n v d
| Seal t c s n v d : path t c s n v d -> CStep s end0 s ->
    path (t ++ [Old end0]) (c ++ [end0]) s (Some (length (octets c))) false d
| Verify t c s d : path t c s (Some (length (octets c))) false d -> checked c ->
    path (t ++ [Check]) c s (Some (length (octets c))) true d
| Declare t c s n v d : path t c s n v d -> x_live s AtClient = true ->
    path (t ++ [Old done0]) (c ++ [done0]) s n v true
| Give t c s n v d b rest : path t c s n v d -> b <> [] -> body c = b ++ rest -> d = false ->
    path (t ++ [Part b]) c s n v d
| Submit t c s n : path t c s n true true ->
    path (t ++ [Whole (body c)]) c s n true true.

Theorem projection t c s n v d : path t c s n v d -> lower t = c /\ CRun c s.
Proof.
  induction 1; [split; [reflexivity|apply CR_here]|..]. all:
    destruct IHpath as [E R]; split;
    try (unfold lower in *; rewrite flat_map_app,E; cbn; now rewrite ?app_nil_r);
    try assumption; solve [eapply CR_step; [exact R|first [assumption|constructor;assumption]]].
Qed.
Theorem certificate t c s n v d : path t c s n v d ->
  (n <> None -> existsb tell c = true) /\ (v = true -> basis c).
Proof.
  induction 1; [split;congruence|..]; destruct IHpath as [N V]; try now split.
  - split; [intros Hn; rewrite existsb_app,N by assumption;reflexivity|discriminate].
  - split; [intros;rewrite existsb_app,orb_true_r;reflexivity|discriminate].
  - split; [exact N|intros; split; [apply N; discriminate|assumption]].
  - split; [intros Hn; rewrite existsb_app,N by assumption;reflexivity|].
    intros H1. destruct (V H1) as [T [l [P A]]]. split; [rewrite existsb_app,T;reflexivity|].
    exists l. split; [unfold tokens;rewrite flat_map_app;cbn;now rewrite app_nil_r|exact A].
Qed.

(** A local policy observes only the check bit at a declaration.
    Other positions need no certificate. *)
Definition gated t := forall a b, t = a ++ Old done0 :: b ->
  exists c s n d, path a c s n true d.
Lemma split_action t a b : lower t = a ++ done0 :: b ->
  exists p q, t = p ++ Old done0 :: q /\ lower p = a.
Proof.
  revert a. induction t as [|e t IH]; intros a E; [destruct a;discriminate|].
  destruct e; cbn [lower flat_map] in E.
  { destruct a as [|x a].
    + injection E as -> _. exists [],t. auto.
    + injection E as -> F. destruct (IH _ F) as (p & q & -> & G).
      exists (Old x :: p),q. split; [reflexivity|cbn; now rewrite G]. }
  all: destruct (IH _ E) as (p & q & -> & G); eexists (_ :: p),q; split; [reflexivity|exact G].
Qed.

Lemma one_lane t c s n v d : path t c s n v d ->
  forall w i, In (CDone w i) c -> CDone w i = done0.
Proof.
  induction 1; intros w i I; [contradiction|..]; try now apply IHpath.
  all: apply in_app_or in I as [I|[E|[]]]; [now apply IHpath|first [discriminate|exact (eq_sym E)]].
Qed.
Theorem local_rule t c s n v d : path t c s n v d -> gated t -> audit c.
Proof.
  intros P G w i a b E.
  assert (I : In (CDone w i) c) by (rewrite E;apply in_or_app;right;now left).
  pose proof (one_lane _ _ _ _ _ _ P _ _ I) as L. injection L as -> ->.
  split; [reflexivity|]. split; [reflexivity|].
  rewrite <- (proj1 (projection _ _ _ _ _ _ P)) in E.
  destruct (split_action _ _ _ E) as (p & q & T & U).
  destruct (G _ _ T) as (c' & s' & n' & d' & W).
  rewrite <- U,(proj1 (projection _ _ _ _ _ _ W)).
  exact (proj2 (certificate _ _ _ _ _ _ W) eq_refl).
Qed.
Lemma lift l s : XRun l s ->
  path (map Old (map CX l)) (map CX l) s None false false.
Proof. induction 1; [apply Start|]. rewrite !map_app. eapply Read; eassumption. Qed.

Definition verified := (map Old full ++ [Old end0]) ++ [Check].
Theorem actual :
  exists s, path verified (full ++ [end0]) s (Some 11) true false /\
    path ((verified ++ [Old done0]) ++ [Whole [x61;x62]]) normal s (Some 11) true true /\
    path (map Old full ++ [Old done0]) (full ++ [done0]) s None false true /\
    ~ gated (map Old full ++ [Old done0]).
Proof.
  destruct transport as (s & R & F & D).
  pose proof (crun_x _ _ R) as X. change (XRun input s) in X.
  pose proof (lift _ _ X) as P.
  assert (V : path verified (full ++ [end0]) s (Some 11) true false).
  { apply Verify; [exact (Seal _ _ _ _ _ _ P F)|exact (proj1 contrasts)]. }
  assert (L : x_live s AtClient = true) by (inversion D;assumption).
  exists s. split; [exact V|]. split.
  - exact (Submit _ _ _ _ (Declare _ _ _ _ _ _ V L)).
  - split; [exact (Declare _ _ _ _ _ _ P L)|]. intros G.
    destruct (G (map Old full) [] eq_refl) as (c & r & n & d & Q).
    pose proof (proj1 (projection _ _ _ _ _ _ Q)) as E.
    change (full = c) in E. subst c. exact (proj1 (proj2 contrasts) (proj2 (certificate _ _ _ _ _ _ Q) eq_refl)).
Qed.

Theorem normal_policy :
  gated (verified ++ [Old done0]) /\ Prompted normal.
Proof.
  destruct actual as (s & V & _).
  assert (G : gated (verified ++ [Old done0])).
  { intros a b E. destruct b using rev_ind.
    - apply app_inj_tail in E as [<- _]. eauto 8.
    - rewrite app_comm_cons,app_assoc in E. apply app_inj_tail in E as [T _].
      assert (N : ~ In (Old done0) verified) by (vm_compute;intuition discriminate).
      exfalso. apply N. rewrite T. apply in_or_app. right. now left. }
  split; [exact G|]. apply prompted.
  destruct transport as (r & R & F & D).
  assert (L : x_live s AtClient = true).
  { destruct (projection _ _ _ _ _ _ V) as [_ P]. apply crun_last in P as (q & _ & S).
    inversion S;subst;assumption. }
  exact (local_rule _ _ _ _ _ _ (Declare _ _ _ _ _ _ V L) G).
Qed.

Theorem partial :
  exists s, path ((map Old short ++ [Notice 11]) ++ [Part [x61]]) short s None false false /\
    x_fin s AtServer 0 = true /\ length (octets short) = 8 /\
    length (x_txt s AtServer 0) = 11 /\ ~ basis short.
Proof.
  assert (X : exists s, xgo ist0 (firstn k input) = Some s) by (eexists;vm_compute;reflexivity).
  destruct X as (s & E). pose proof (lift _ _ (xgo_ok _ _ E)) as P.
  assert (L : x_fin s AtServer 0 = true /\ length (x_txt s AtServer 0) = 11).
  { vm_compute in E. injection E as <-. split;reflexivity. }
  exists s. split.
  - rewrite <- (proj2 L). eapply Give with (rest:=[]).
    + exact (Learn _ _ _ _ _ _ P (proj1 L)).
    + discriminate.
    + reflexivity.
    + reflexivity.
  - split; [exact (proj1 L)|]. split; [reflexivity|]. split; [exact (proj2 L)|exact (proj1 (proj2 (proj2 (proj2 contrasts))))].
Qed.

From FvHttp Require Import HFXBack HFXBackH3 HFXBackH3Done.
Theorem back_projection t c s n v d r :
  path t c s n v d -> gated t -> shows_done c r ->
  exists a b q, c = a ++ b /\ BConn h3_back (xs a) q /\ shows3 (xs a) q r.
Proof.
  intros P G H. apply (prompted_shown c s r); [|exact (prompted _ (local_rule _ _ _ _ _ _ P G))|exact H].
  pose proof (proj2 (projection _ _ _ _ _ _ P)) as R.
  clear - R. induction R; [exact (BC_here h3_done_back)|].
  exact (BC_step h3_done_back _ _ _ _ IHR H).
Qed.
Theorem old_counterexample :
  shows_done soon short_ /\ ~ audit soon /\
  forall t s n v d, path t soon s n v d -> ~ gated t.
Proof.
  destruct too_soon as (s & _ & H & N & _). split; [exact H|].
  split; [intros A; exact (N (prompted _ A))|].
  intros t q n v d P G. exact (N (prompted _ (local_rule _ _ _ _ _ _ P G))).
Qed.
