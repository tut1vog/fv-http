(** * SD61-SD62: HTTP/1.1 as an instance of [SDGeneric.StructIntegrity]

    SD61: the carrier is the byte offset on one connection.  Writer
    message [i] has event identity [i], anchor [prev cs i] and footprint
    the bytes [prev cs i, cs_i); reader message [j] has anchor [ms ce j]
    and footprint [ms ce j, me_j).

    SD62: [h1_si_formula]: for nonempty reader messages, integrity is the
    K3 formula; [h1_conservative]: on the common well-formed domain
    ([UWF], [DWF], [InRange]) it is [SDSpec.SmugglingFree].  The generic
    definition does not mention K3: the equivalence uses only that a
    nonempty interval [a, b) lies in [a, c) iff [b <= c].
    [h1_offdomain]: without [DWF] (a reader message that ends before it
    starts) the two differ, so the domain condition is needed. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import SDCorrespondence SDSyntax SDSpec SDGeneric.
Import ListNotations.

Definition h1_w (cs : list nat) : list (wmsg nat) :=
  map (fun i => WM i (prev cs i) (iv (prev cs i) (nth i cs 0))) (seq 0 (length cs)).
Definition h1_r (ce me : list nat) : list (rmsg nat) :=
  map (fun j => RM (ms ce j) (iv (ms ce j) (nth j me 0))) (seq 0 (length me)).

Definition K3Formula (cs ce me : list nat) : Prop :=
  forall j, j < length me -> exists i, i < length cs /\ ms ce j = prev cs i /\ nth j me 0 <= nth i cs 0.

Theorem h1_si_formula cs ce me : (forall j, j < length me -> ms ce j < nth j me 0) ->
  StructIntegrity (h1_w cs) (h1_r ce me) <-> K3Formula cs ce me.
Proof.
  intros Ne. unfold StructIntegrity, h1_w, h1_r. split.
  - intros H j Lj.
    destruct (H (RM (ms ce j) (iv (ms ce j) (nth j me 0)))) as (w & Iw & E & F).
    { apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia. }
    apply in_map_iff in Iw as (i & <- & Ii). apply in_seq in Ii. cbn in E, F.
    exists i. split; [lia|]. split; [exact E|].
    specialize (Ne j Lj). destruct (F (pred (nth j me 0))) as [_ L]; unfold iv; lia.
  - intros H m Hm. apply in_map_iff in Hm as (j & <- & Ij). apply in_seq in Ij.
    destruct (H j ltac:(lia)) as (i & Li & E & L).
    exists (WM i (prev cs i) (iv (prev cs i) (nth i cs 0))). split.
    + apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
    + split; [exact E|]. cbn. unfold iv. intros u Hu. lia.
Qed.

Theorem h1_conservative cs hs ce me gs : UWF cs hs -> DWF ce me gs -> InRange cs me ->
  StructIntegrity (h1_w cs) (h1_r ce me) <-> SDSpec.SmugglingFree cs ce me.
Proof.
  intros U D R. rewrite (smuggling_free_iff cs hs ce me gs U D R).
  apply h1_si_formula. intros j Lj. destruct D as (_ & _ & D). destruct (D j Lj) as (A & B & _). lia.
Qed.

Theorem h1_offdomain : StructIntegrity (h1_w [5; 3]) (h1_r [5; 9] [5; 4]) /\ ~ K3Formula [5; 3] [5; 9] [5; 4].
Proof.
  split.
  - intros m Hm. cbn in Hm. destruct Hm as [<-|[<-|[]]].
    + exists (WM 0 0 (iv 0 5)). split; [left; reflexivity|]. split; [reflexivity|]. cbn. auto.
    + exists (WM 1 5 (iv 5 3)). split; [right; left; reflexivity|]. split; [reflexivity|].
      cbn. unfold iv. intros u Hu. lia.
  - intros H. destruct (H 1 ltac:(cbn; lia)) as (i & Li & E & L). cbn in Li.
    destruct i as [|[|i]]; cbn in E, L; lia.
Qed.
