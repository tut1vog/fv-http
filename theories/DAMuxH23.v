(** * DA36 (file DAMuxH23): the HTTP/2 and HTTP/3 carriers are images of [beta]

    The SD instances of SDGenericH2 and SDGenericH3 are read as
    multiplexed histories ([h2hist], [h3hist]): the issued tokens are
    the stream ids seen ([sids], [sids3]); a unit's producer is the stream
    its frame or chunk is labelled with; a commit claims its stream and
    consumed its reader footprint.  [h2_beta], [h3_beta]: [beta] of that
    history is the SD carrier, with equal start points and extensionally
    equal footprints.  So [msafe_iff] transfers ([h2_msafe_nobv],
    [h3_msafe_nobv]).

    What is left for each protocol, given the integrity theorems already
    proved there ([SDGenericH2.h2_si] for routed readers,
    [SDGenericH3.h3_chain_si] for the nginx HTTP/3 chain): only token
    linearity, which on these carriers is "no stream committed twice"
    ([h2_msafe_si], [h2_msafe_nodup], [h3_msafe_nodup]).  For the nginx
    chains that is [SDObsInst.h2_front_commits_nodup] and
    [h3_front_commits_nodup], so every reachable state is [MSafe]
    ([h2_chain_msafe], [h3_chain_msafe]). *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import SDGeneric SDTrans H2Chain H3Chain SDGenericH2 SDGenericH3 SDObsInst DADefs DALogic DAMinimal DAH1 DAH1Min DAMuxEvent DAMux.
From FvHttp Require H2Wire.
From Stdlib Require Import List.
Import ListNotations.

Lemma excl_nodup_fst {U A} (ss : nat -> U) (SI : forall s s', ss s = ss s' -> s = s') (F : nat * A -> U -> Prop) (cms : list (nat * A)) :
  Exclusive (map (fun c => RM (ss (fst c)) (F c)) cms) <-> NoDup (map fst cms).
Proof.
  rewrite excl_nodup, map_map. cbn. split.
  - intros N. apply (NoDup_map_inv ss). rewrite map_map. exact N.
  - intros N. rewrite <- (map_map fst ss). induction N as [|x l Nx N IH]; cbn; constructor; [|exact IH].
    intros I. apply in_map_iff in I as (y & E & Iy). apply SI in E as ->. contradiction.
Qed.

(** ** HTTP/2 *)
Definition hproj (u : hu) : option nat := match u with HFrame k => Some k | HStream _ => None end.

Definition h2prod (fr : frs) (k : nat) : option nat :=
  match nth_error fr k with Some (f, _) => if carries f then Some (H2Wire.f_sid f) else None | None => None end.

Section H2.
  Variables (St : Type) (init : St) (step : St -> H2Wire.frame * bool -> option St) (view : St -> nat -> H2Chain.sin).

  Definition h2hist (fr : frs) (cms : list (nat * nat)) : mhist nat :=
    MHist (sids fr) (h2prod fr) (map (fun c => (fst c, fun k => RFoot init step view fr (snd c) (fst c) (HFrame k))) cms).

  Definition H2B fr cms : hop hu := beta nat hu HStream hproj (h2hist fr cms).
  Definition H2C fr cms : hop hu := SDTrans.Hop (h2_w fr) (h2_r init step view fr cms).

  Theorem h2_beta fr cms : AnchorsEq (H2B fr cms) (H2C fr cms) /\ FeetEq (H2B fr cms) (H2C fr cms).
  Proof.
    unfold H2B, H2C, beta, h2hist, h2_w, h2_r. cbn. rewrite !map_map. split; split; apply f2_map; intros x _; cbn.
    - reflexivity.
    - reflexivity.
    - intros [s|k]; cbn; [tauto|]. unfold MSent, h2prod. cbn. destruct (nth_error fr k) as [[f ok]|]; cbn.
      + destruct (carries f) eqn:C; split.
        * intros X. injection X as <-. exists f, ok. auto.
        * intros (f' & ok' & X & C' & S). injection X as -> ->. rewrite S. reflexivity.
        * discriminate.
        * intros (f' & ok' & X & C' & _). injection X as -> ->. congruence.
      + split; [discriminate|intros (f' & ok' & X & _); discriminate].
    - intros [s|k]; cbn; reflexivity.
  Qed.

  Theorem h2_msafe_nobv fr cms : MSafe (h2hist fr cms) <-> NoBV (H2C fr cms).
  Proof.
    rewrite (msafe_iff nat hu HStream HFrame hproj (fun t => eq_refl) (fun s s' E => ltac:(injection E; auto))).
    destruct (h2_beta fr cms) as (A & F). split; [exact (ae_fe_nobv _ _ A F)|exact (ae_fe_nobv _ _ (aeq_sym _ _ A) (feq_sym _ _ F))].
  Qed.

  Theorem h2_msafe_si fr cms : StructIntegrity (h2_w fr) (h2_r init step view fr cms) ->
    (MSafe (h2hist fr cms) <-> NoDup (map fst cms)).
  Proof.
    intros S. rewrite h2_msafe_nobv.
    assert (Q : Exclusive (hr (H2C fr cms)) <-> NoDup (map fst cms))
      by exact (excl_nodup_fst HStream (fun s s' E => ltac:(injection E; auto)) (fun c => RFoot init step view fr (snd c) (fst c)) cms).
    unfold NoBV, HopSI. unfold H2C in Q |- *. cbn [hw hr] in Q |- *. tauto.
  Qed.

  Theorem h2_msafe_nodup fr cms : Routed step view -> (forall s, view init s = H2Chain.sin0) ->
    Committed init step view fr cms -> (MSafe (h2hist fr cms) <-> NoDup (map fst cms)).
  Proof.
    intros R V C. rewrite h2_msafe_nobv.
    assert (Q : Exclusive (hr (H2C fr cms)) <-> NoDup (map fst cms))
      by exact (excl_nodup_fst HStream (fun s s' E => ltac:(injection E; auto)) (fun c => RFoot init step view fr (snd c) (fst c)) cms).
    pose proof (h2_si St init step view R V fr cms C) as S. unfold NoBV, HopSI. unfold H2C in Q |- *. cbn [hw hr] in Q |- *. tauto.
  Qed.
End H2.

(** ** HTTP/3 *)
Definition qproj (u : qu) : option (nat * nat) := match u with QUnit k o => Some (k, o) | QStream _ => None end.

Definition h3prod (evs : list chunk) (t : nat * nat) : option nat :=
  match nth_error evs (fst t) with Some (s, d) => if snd t <? length d then Some s else None | None => None end.

Definition h3hist (evs : list chunk) (cms : list (nat * list (nat * nat))) : mhist (nat * nat) :=
  MHist (sids3 evs) (h3prod evs) (map (fun c => (fst c, fun t => In t (snd c))) cms).

Definition H3B evs cms : hop qu := beta (nat * nat) qu QStream qproj (h3hist evs cms).
Definition H3C evs cms : hop qu := SDTrans.Hop (h3_w evs) (h3_r cms).

Theorem h3_beta evs cms : AnchorsEq (H3B evs cms) (H3C evs cms) /\ FeetEq (H3B evs cms) (H3C evs cms).
Proof.
  unfold H3B, H3C, beta, h3hist, h3_w, h3_r. cbn. rewrite !map_map. split; split; apply f2_map; intros x _; cbn.
  - reflexivity.
  - reflexivity.
  - intros [s|k o]; cbn; [tauto|]. unfold MSent, h3prod. cbn [mprod fst snd]. destruct (nth_error evs k) as [[s d]|].
    + destruct (Nat.ltb_spec o (length d)) as [L|L]; split.
      * intros X. injection X as <-. exists d. auto.
      * intros (d' & X & L'). injection X as -> ->. reflexivity.
      * discriminate.
      * intros (d' & X & L'). injection X as -> ->. lia.
    + split; [discriminate|intros (d' & X & _); discriminate].
  - intros [s|k o]; cbn; reflexivity.
Qed.

Theorem h3_msafe_nobv evs cms : MSafe (h3hist evs cms) <-> NoBV (H3C evs cms).
Proof.
  rewrite (msafe_iff (nat * nat) qu QStream (fun t => QUnit (fst t) (snd t)) qproj (fun t => ltac:(destruct t; reflexivity))
             (fun s s' E => ltac:(injection E; auto))).
  destruct (h3_beta evs cms) as (A & F). split; [exact (ae_fe_nobv _ _ A F)|exact (ae_fe_nobv _ _ (aeq_sym _ _ A) (feq_sym _ _ F))].
Qed.

Theorem h3_msafe_nodup evs cms : StructIntegrity (h3_w evs) (h3_r cms) -> (MSafe (h3hist evs cms) <-> NoDup (map fst cms)).
Proof.
  intros S. rewrite h3_msafe_nobv.
  assert (Q : Exclusive (hr (H3C evs cms)) <-> NoDup (map fst cms))
    by exact (excl_nodup_fst QStream (fun s s' E => ltac:(injection E; auto))
                (fun c u => match u with QUnit k o => In (k, o) (snd c) | QStream _ => False end) cms).
  unfold NoBV, HopSI. unfold H3C in Q |- *. cbn [hw hr] in Q |- *. tauto.
Qed.


(** ** The nginx chains: every reachable state is safe in the multiplexed sense *)
Theorem h2_chain_msafe p r limit early hostv buffering part hp ch wb mr2 S :
  HReach p r limit early hostv buffering part hp ch wb mr2 S ->
  exists cms, map fst cms = h_cm S /\ MSafe (h2hist _ (in0 hp) (ngx_step hp) snd (h_fr S) cms).
Proof.
  intros H. destruct (h2_chain_si p r limit early hostv buffering part hp ch wb mr2 S H) as (cms & M & _ & SI).
  exists cms. split; [exact M|]. apply h2_msafe_si; [exact SI|]. rewrite M.
  exact (h2_front_commits_nodup p r limit early hostv buffering part hp ch wb mr2 S H).
Qed.

Lemma nodup_fst_combine {A B} (l : list A) (l' : list B) : NoDup l -> NoDup (map fst (combine l l')).
Proof.
  intros N. revert l'. induction N as [|x l Nx N IH]; intros [|y l']; cbn; try constructor; [|apply IH].
  intros I. apply Nx. apply in_map_iff in I as ([a b] & E & I). cbn in E. subst a. exact (in_combine_l _ _ _ _ I).
Qed.

Theorem h3_chain_msafe lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt :
  J3T lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt ->
  MSafe (h3hist evs (combine (t_cm (j_h3 S)) lt)).
Proof.
  intros K. apply h3_msafe_nodup; [exact (h3_chain_si lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S evs ks rt lt K)|].
  apply nodup_fst_combine.
  apply (h3_front_commits_nodup lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S).
  apply (proj2 (j3t_iff lim early reject mp qpf sget promised hostv buffering part wb mr2 t0 S)). eauto 6.
Qed.
