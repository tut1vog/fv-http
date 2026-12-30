(** Reconstruct a sequence without guessing a cut by matching equal data. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec HFContext HFOctets HFGiven HFSend HFYUpload HFYConsume.
Import ListNotations.
Definition saved := (slot * list event)%type.
Definition packet (z : saved) := written (fst z) (snd z).
Definition payload (z : saved) := body (snd z).
Definition current_data p := match p with Free => [] | Active _ l | Sealed _ l => body l end.
Definition keyed c n p := match p with Free => True | Active s _ | Sealed s _ =>
  connection s = c /\ ordinal s = n end.
Definition numbered c (zs : list saved) :=
  forall i z, nth_error zs i = Some z -> connection (fst z) = c /\ ordinal (fst z) = i.
Definition closed_packet (z : saved) := complete (fst z) (snd z).
Lemma snoc c zs s l : numbered c zs -> connection s = c -> ordinal s = length zs ->
  numbered c (zs ++ [(s,l)]).
Proof.
  intros P C N i z E. destruct (Nat.lt_ge_cases i (length zs)).
  - rewrite nth_error_app1 in E by assumption. now apply P.
  - rewrite nth_error_app2 in E by assumption. destruct (i - length zs) eqn:D.
    + injection E as <-. cbn. auto with arith || split; auto;lia.
    + destruct n;discriminate.
Qed.
Definition layout c t n p zs :=
  length zs = n /\ map fst zs = completions t /\ numbered c zs /\
  Forall closed_packet zs /\ keyed c n p /\
  flat_map charge t = flat_map packet zs ++ charged p /\
  flat_map content t = flat_map payload zs ++ current_data p.
Theorem recover c t n p a b d u : path c t n p a b d u -> exists zs, layout c t n p zs.
Proof.
  induction 1. { exists []. unfold layout. split; [reflexivity|]. split; [reflexivity|]. split; [intros [] z E;discriminate|]. split; [constructor|split; [exact I|split; reflexivity]]. }
  all: destruct IHpath as (zs & N & M & K & V & B & W & D).
  all: try match goal with H : path _ _ _ (Sealed _ _) _ _ _ _ |- _ =>
        destruct (ledger _ _ _ _ _ _ _ _ H) as (_ & _ & C & _); exists (zs ++ [(s,l)]) end.
  all: try exists zs.
  all: unfold layout,completions in *; rewrite !flat_map_app, ?length_app, ?map_app;
    cbn [flat_map length map fst charge content current_data charged keyed packet payload];
    rewrite ?app_nil_r,?W,?D,?M,?N; cbn [charged current_data keyed] in *; rewrite ?app_nil_r, ?app_assoc.
  all: try solve [repeat first [assumption | split | reflexivity];destruct p;cbn in *;tauto].
  all: try solve [repeat first [assumption | split | reflexivity];unfold written,body;rewrite ?flat_map_app;
    cbn [flat_map raw data];rewrite ?app_nil_r,?app_assoc,?app_nil_r;reflexivity].
  all: try solve [repeat first [assumption | split | reflexivity]; now rewrite app_nil_r].
  destruct B as [B J]. split; [lia|]. split; [reflexivity|].
  split; [exact (snoc c zs s l K B (eq_trans J (eq_sym N)))|]. split.
  - apply Forall_app. split; [exact V|constructor; [exact C|constructor]].
  - split; [exact I|split;reflexivity].
Qed.

Theorem boundary c t n p a b d u zs left z right :
  path c t n p a b d u -> layout c t n p zs -> zs = left ++ z :: right ->
  ordinal (fst z) = length left /\
  flat_map incoming t = flat_map packet left ++ packet z ++ flat_map packet right ++ charged p ++ b ++ a /\
  exists q k, ReqOctets strict (packet z) q k /\ req_body q = payload z.
Proof.
  intros P (_ & _ & K & V & _ & W & _) ->.
  destruct (balance _ _ _ _ _ _ _ _ P) as (A & B & _). split.
  - apply (proj2 (K (length left) z ltac:(rewrite nth_error_app2,Nat.sub_diag;auto))).
  - split; [rewrite A,B,W,flat_map_app;cbn [flat_map];now rewrite !app_assoc|].
    apply Forall_app in V as [_ V]. inversion V as [|? ? U _];subst.
    destruct z as [s l]. destruct U as (r & x & tr & E & k & R). cbn in *.
    exists (materialize s r tr),k. split; [exact R|].
    unfold payload;cbn. rewrite E. unfold body. rewrite flat_map_app. cbn. rewrite app_nil_r.
    unfold materialize. destruct (header s) as [[[m y] v] fs]. reflexivity.
Qed.
