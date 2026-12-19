(** * DA32, DA36-DA39 (file DAMux): multiplexed histories and the SD carrier

    DA36 the abstraction [beta].  It is parametric in the carrier's unit
    type [U]: a token [s] becomes a start point [ss s], a unit [t]
    becomes [su t], and [proj] reads a carrier unit back as an event
    unit.  Laws: [proj (su t) = Some t] and [ss] injective.  Nothing
    requires the start point to be a unit of the footprint; for HTTP/2
    and HTTP/3 it is not (DAMuxH23).

    DA37 [msafe_iff]: [MSafe E <-> NoBV (beta E)], with no premise.  As
    with DA03's [DToken], the token plays the part of the start point, so
    this is a consistent reconstruction, not independent evidence; the
    independent content is DA35 (DAMuxEvent: token vs unit principles)
    and DA38 below.

    DA38 relation to DA14.  [emb] reads a positional history as a
    multiplexed one, with the claimed token derived from position: the
    send whose first unit the receive starts with, or an unissued token
    if there is none ([pclaim]).  [evsafe_msafe]: on the domain
    [DTags] / [DRecv], [EvSafe E <-> MSafe (emb E)].  So [EvSafe] is
    [MSafe] with positional identity: a conservative special case, with
    no virtual first unit added.

    DA32 [EvSafe] does not carry over by itself.  With the same
    production and the same consumption:
    - [mux_safe_not_positional]: a receive that does not contain the
      first unit of its stream (as an HTTP/2 commit may not, by
      [SDGenericH2T.enter_undercount]) is safe by tokens and unsafe by
      position;
    - [positional_safe_not_mux]: a receive that starts at the first unit
      of stream 0 but claims stream 1 (misrouting, SD71) is safe by
      position and unsafe by tokens.
    The difference is the identity, not the units.

    DA39 what [beta] keeps and forgets.  [msafe_factor]: [MSafe] factors
    through the carrier (start points and footprints).  Invariant:
    receive order ([mux_recv_perm]), duplicate or reordered sends
    ([mux_send_set]), unit names ([DAMuxEvent.msafe_rename]).  Not
    forgettable: the claimed token ([DAMuxEvent.id_not_from_units]) and
    receive multiplicity ([DAMuxEvent.unit_split]). *)
From Stdlib Require Import List Arith Lia Permutation.
From FvHttp Require Import SDGeneric SDTrans DADefs DALogic DAEvent DAAbs DAMinimal DAH1Min DAMuxEvent.
From Stdlib Require Import List.
Import ListNotations.

Section Beta.
  Variables (T U : Type) (ss : nat -> U) (su : T -> U) (proj : U -> option T).
  Hypothesis P1 : forall t, proj (su t) = Some t.
  Hypothesis SI : forall s s', ss s = ss s' -> s = s'.

  Definition wfoot (E : mhist T) (s : nat) (u : U) : Prop := match proj u with Some t => MSent E s t | None => False end.
  Definition rfoot (c : T -> Prop) (u : U) : Prop := match proj u with Some t => c t | None => False end.
  Definition beta (E : mhist T) : hop U :=
    SDTrans.Hop (map (fun s => WM s (ss s) (wfoot E s)) (msends E)) (map (fun x => RM (ss (fst x)) (rfoot (snd x))) (mrecvs E)).

  Lemma beta_r E j m : nth_error (hr (beta E)) j = Some m <-> exists s c, Claims E j s c /\ m = RM (ss s) (rfoot c).
  Proof.
    cbn. rewrite nth_error_map. unfold Claims. destruct (nth_error (mrecvs E) j) as [[s c]|]; cbn.
    - split; [intros X; injection X as <-; eauto|intros (s' & c' & X & ->); injection X as -> ->; reflexivity].
    - split; [discriminate|intros (s' & c' & X & _); discriminate].
  Qed.

  Theorem msafe_iff E : MSafe E <-> NoBV (beta E).
  Proof.
    split.
    - intros S. split.
      + intros m Im. cbn in Im. apply in_map_iff in Im as ([s c] & <- & I). apply In_nth_error in I as (j & Ej).
        destruct (S j s c Ej) as (Is & Us & _). exists (WM s (ss s) (wfoot E s)). split.
        * cbn. apply in_map_iff. exists s. split; [reflexivity|exact Is].
        * split; [reflexivity|]. intros u F. cbn in F |- *. unfold rfoot, wfoot in *. destruct (proj u); [exact (Us _ F)|exact F].
      + intros j k a b Ej Ek A. apply beta_r in Ej as (s & c & Cj & ->), Ek as (s' & c' & Ck & ->). cbn in A.
        apply SI in A as <-. destruct (S j s c Cj) as (_ & _ & L). symmetry. exact (L k c' Ck).
    - intros (H & X) j s c C. assert (Im : In (RM (ss s) (rfoot c)) (hr (beta E))).
      { apply nth_error_In with j. apply beta_r. eauto. }
      destruct (H _ Im) as (w & Iw & A & F). cbn in Iw. apply in_map_iff in Iw as (s' & <- & Is'). cbn in A.
      apply SI in A as <-. split; [exact Is'|]. split.
      + intros t Ct. specialize (F (su t)). cbn in F. unfold rfoot, wfoot in F. rewrite P1 in F. exact (F Ct).
      + intros k c' C'. apply (X k j (RM (ss s) (rfoot c')) (RM (ss s) (rfoot c))); [apply beta_r; eauto|apply beta_r; eauto|reflexivity].
  Qed.

  (** ** DA39 *)
  Theorem msafe_factor E E' : AnchorsEq (beta E) (beta E') -> FeetEq (beta E) (beta E') -> (MSafe E <-> MSafe E').
  Proof.
    intros A F. rewrite !msafe_iff. split; [exact (ae_fe_nobv _ _ A F)|].
    exact (ae_fe_nobv _ _ (aeq_sym _ _ A) (feq_sym _ _ F)).
  Qed.

  Theorem mux_recv_perm (E : mhist T) (R' : list (nat * (T -> Prop))) : Permutation (mrecvs E) R' -> MSafe E -> MSafe (MHist (msends E) (mprod E) R').
  Proof.
    intros P S. apply msafe_iff. apply msafe_iff in S. apply (recv_perm_irrelevant _ _ _ (Permutation_map _ P) S).
  Qed.

  Theorem mux_send_set (E : mhist T) (W' : list nat) : (forall s, In s (msends E) <-> In s W') -> MSafe E -> MSafe (MHist W' (mprod E) (mrecvs E)).
  Proof.
    intros Q S. apply msafe_iff. apply msafe_iff in S. revert S. apply send_set_irrelevant.
    intros w. cbn. rewrite !in_map_iff. split; intros (s & <- & I); exists s; split; auto; apply Q; exact I.
  Qed.
End Beta.

(** ** DA38 *)
Definition pclaim (E : hist) (r : list nat) : nat :=
  match nth_error (tags E) (hd 0 r) with
  | Some i => if Nat.eqb (firstpos (tags E) i) (hd 0 r) then i else nsend E
  | None => nsend E
  end.

Definition emb (E : hist) : mhist nat :=
  MHist (seq 0 (nsend E)) (fun q => nth_error (tags E) q) (map (fun r => (pclaim E r, fun q => In q r)) (recvs E)).

Lemma pclaim_lt E r : pclaim E r < nsend E ->
  nth_error (tags E) (hd 0 r) = Some (pclaim E r) /\ firstpos (tags E) (pclaim E r) = hd 0 r.
Proof.
  unfold pclaim. destruct (nth_error (tags E) (hd 0 r)) as [i|] eqn:Ei; [|lia].
  destruct (Nat.eqb_spec (firstpos (tags E) i) (hd 0 r)) as [Q|Q]; [auto|lia].
Qed.

Lemma emb_claims E j s c : Claims (emb E) j s c <-> exists r, nth_error (recvs E) j = Some r /\ s = pclaim E r /\ c = fun q => In q r.
Proof.
  unfold Claims, emb. cbn. rewrite nth_error_map. destruct (nth_error (recvs E) j) as [r|]; cbn.
  - split; [intros X; injection X as <- <-; eauto|intros (r' & X & -> & ->); injection X as ->; reflexivity].
  - split; [discriminate|intros (r' & X & _); discriminate].
Qed.

Theorem evsafe_msafe E : DTags E -> DRecv E -> (EvSafe E <-> MSafe (emb E)).
Proof.
  intros D R. split.
  - intros S j s c C. apply emb_claims in C as (r & Ej & -> & ->).
    destruct (S j r Ej) as (i & (r0 & E0 & (q & rest & Er & F) & A) & X). rewrite Ej in E0. injection E0 as <-.
    apply firstof_iff in F as (Fs & Fq). subst r.
    assert (Pc : pclaim E (q :: rest) = i).
    { unfold pclaim. cbn [hd]. unfold Sent in Fs. rewrite Fs. rewrite <- Fq, Nat.eqb_refl. reflexivity. }
    rewrite Pc. split; [apply in_seq; pose proof (D i q Fs); lia|]. split; [exact A|].
    intros k c' C'. apply emb_claims in C' as (r' & Ek & P' & ->).
    destruct r' as [|q' rest']; [exact (False_rect _ (R k [] Ek eq_refl))|].
    assert (Lt : pclaim E (q' :: rest') < nsend E) by (rewrite <- P'; pose proof (D i q Fs); lia).
    destruct (pclaim_lt E _ Lt) as (T1 & _). rewrite <- P' in T1. cbn in T1.
    exact (X k (q' :: rest') q' Ek (or_introl eq_refl) T1).
  - intros S j r Ej. assert (C : Claims (emb E) j (pclaim E r) (fun q => In q r)) by (apply emb_claims; eauto).
    destruct (S _ _ _ C) as (I & U & L). apply in_seq in I. destruct (pclaim_lt E r ltac:(lia)) as (T1 & T2).
    exists (pclaim E r). split.
    + exists r. split; [exact Ej|]. split; [|exact U].
      destruct r as [|q rest]; [exact (False_rect _ (R j [] Ej eq_refl))|]. exists q, rest. split; [reflexivity|].
      apply firstof_iff. cbn in T1, T2. split; [exact T1|symmetry; exact T2].
    + intros k r' q Ek Iq Sq. assert (C' : Claims (emb E) k (pclaim E r') (fun q => In q r')) by (apply emb_claims; eauto).
      destruct (S _ _ _ C') as (_ & U' & _). pose proof (U' q Iq) as Sq'. unfold MSent in Sq'. cbn in Sq'.
      unfold Sent in Sq. rewrite Sq in Sq'. injection Sq' as Eq. rewrite <- Eq in C'. exact (L k _ C').
Qed.

(** ** DA32 *)
Theorem mux_safe_not_positional :
  MSafe (MHist [0] (fun q => nth_error [0; 0] q) [(0, fun q => In q [1])]) /\ ~ EvSafe (Hist [0; 0] 1 [[1]]).
Proof.
  split.
  - intros j s c C. destruct j as [|j]; unfold Claims in C; cbn in C; [injection C as <- <-|destruct j; discriminate].
    split; [left; reflexivity|]. split; [intros t [<-|[]]; reflexivity|].
    intros k c' C'. destruct k as [|k]; [reflexivity|destruct k; discriminate].
  - intros S. destruct (S 0 [1] eq_refl) as (i & (r & E & (q & rest & Er & (F & M)) & _) & _).
    cbn in E. injection E as <-. injection Er as <- _. unfold Sent in F. cbn in F. injection F as <-.
    exact (M 0 ltac:(lia) eq_refl).
Qed.

Theorem positional_safe_not_mux :
  EvSafe (Hist [0; 1] 2 [[0]]) /\ ~ MSafe (MHist [0; 1] (fun q => nth_error [0; 1] q) [(1, fun q => In q [0])]).
Proof.
  split.
  - intros j r E. destruct j as [|j]; cbn in E; [injection E as <-|destruct j; discriminate]. exists 0. split.
    + exists [0]. split; [reflexivity|]. split.
      * exists 0, []. split; [reflexivity|]. split; [reflexivity|]. intros q' L. lia.
      * intros q [<-|[]]. reflexivity.
    + intros k r' q Ek _ _. destruct k as [|k]; [reflexivity|destruct k; discriminate].
  - intros S. destruct (S 0 1 (fun q => In q [0]) eq_refl) as (_ & U & _). specialize (U 0 (or_introl eq_refl)).
    discriminate U.
Qed.
