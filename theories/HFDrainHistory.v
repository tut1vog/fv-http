(** RFC 9113 §§6.8,8.7 and RFC 9114 §§5.2,7.2.6. Newest notice first.
    Dispatch means delivery to the application for H2, and handoff to
    a component that may act for H3. Keep each connection independent. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import HFTranslateTarget HFTranslateQueue HFDrainQueue.
From FvHttp Require HFH2EnvelopeSignals HFH3Transport HFGoaway.
Import ListNotations.

Section Notices.
Variable conn : nat.
Variables p d : key -> Prop.
Definition two := Two.history (fun i => p (Key H2 conn i)) (fun i => d (Key H2 conn i)).
Inductive three : list nat -> Prop :=
| first_history : three []
| additional n ns : three ns -> HFH3Transport.in_range n ->
    Three.send Three.Client (hd_error ns) n
      (fun i => p (Key H3 conn i) \/ d (Key H3 conn i)) ->
    three (n :: ns).

Inductive sequence : list limit -> Prop :=
| h2_history gs : two gs -> sequence (map Last gs)
| h3_history ns : three ns -> sequence (map First ns).

Theorem honest l ls : sequence (l :: ls) -> truthful conn l p d.
Proof.
  intros S. inversion S as [gs H E|ns H E]; subst.
  - destruct gs as [|g gs]; inversion E; subst. inversion H; subst. cbn. eauto.
  - destruct ns as [|n ns]; inversion E; subst. inversion H; subst. cbn. eauto.
Qed.

Theorem bounded gs : two gs -> Forall (fun g => (0 <= Two.last g <= 2147483647)%Z) gs.
Proof.
  unfold two. intro H. induction H as [|gs g H IH A]; [constructor|].
  constructor; [|exact IH]. destruct A as [[N L] _]. split; [exact N|].
  destruct gs; [exact L|]. inversion IH; subst. cbn [hd_error Two.limit_of] in L. lia.
Qed.
Theorem out_of_range g gs : (2147483647 < Two.last g)%Z -> ~ two (g :: gs).
Proof. intros L H. pose proof (bounded _ H) as B. inversion B; subst. lia. Qed.

Theorem ordered l l' ls : sequence (l' :: l :: ls) -> tightens l l'.
Proof.
  intro S. inversion S as [gs H E|ns H E]; subst.
  - destruct gs as [|g [|f gs]]; inversion E; subst. inversion H; subst.
    match goal with A : Two.announce _ _ _ _ |- _ => exact (proj2 (proj1 A)) end.
  - destruct ns as [|n [|m ns]]; inversion E; subst. inversion H; subst.
    match goal with A : Three.send _ _ _ _ |- _ => exact (proj1 (Nat.leb_le n m) (proj1 (proj2 A))) end.
Qed.

(** The transport supplies the allocation order in the run and the
    number already bound at receipt of the first notice on this hop. *)
Definition allowed l k := protocol k <> side l \/ connection k <> conn.
Definition audited terminal local q a h l ls count :=
  sequence (l :: ls) /\ run terminal local q a h /\
  count <= length (map fst h ++ q) /\
  Forall (fun s => allowed l (channel s)) (skipn count (map fst h ++ q)).
Theorem no_new terminal local q a h l ls count s :
  audited terminal local q a h l ls count ->
  In s (skipn count (map fst h ++ q)) ->
  protocol (channel s) = side l -> connection (channel s) <> conn.
Proof.
  intros [_ [_ [_ F]]] I E. rewrite Forall_forall in F.
  destruct (F _ I) as [N|N]; congruence.
Qed.
Theorem release_checked terminal local q a h l ls count s r :
  audited terminal local q a h l ls count -> consistent terminal p ->
  In (s,r) h -> excludes conn l (channel s) ->
  terminal (channel s) Failed /\ local s r /\ framed s r.
Proof.
  intros [S [R _]] C I X. exact (excluded_release _ _ _ _ _ _ _ _ _ _ _ (honest _ _ S) C R I X).
Qed.
End Notices.
