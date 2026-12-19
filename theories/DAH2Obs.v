(** * DA43-DA49 (file DAH2Obs): observation adequacy for HTTP/2

    Three relations between a frame [k] and a commit [(s, n)] of stream
    [s] after [n] frames:
    - [Read fr n k]: the stack read frame [k] before the commit;
    - [Assigned fr n s k] (DA44): the protocol assigns frame [k] to the
      construction of stream [s]'s message: it was read before the
      commit, its stream accepted it, it is a HEADERS, CONTINUATION or
      DATA frame, and its header names stream [s] (RFC 9113 Sections 6.1,
      6.2, 6.10, 8.1).  This uses neither [Enter] nor [RFoot] nor any
      reader state;
    - [RFoot] (SDGenericH2): the reader's input for [s] changed at frame
      [k] (state change, [Enter]).

    DA45 how they relate (on nginx's reader where it matters):
    - [obs_read], [assigned_read]: both footprints are read frames;
    - [assigned_data_obs]: on DATA frames [Assigned] is contained in the
      observed footprint ([SDObsInst.h2_data_covered]);
    - [assigned_not_obs]: not on HEADERS: an empty accepted HEADERS
      fragment is assigned and changes nothing
      ([SDGenericH2T.enter_undercount]);
    - [obs_not_assigned]: and conversely: a HEADERS fragment the stream
      rejected still changes the header block nginx keeps for HPACK
      continuity, so it is observed and not assigned.
    The two footprints are incomparable.

    DA46-DA47 the verdict is what matters.  [h2ahist] is the history with
    the assigned footprint; [h2hist] (DAMuxH23) the one with the observed
    footprint.  They have the same skeleton (sends, production, claimed
    streams), so by [DAMuxEvent.obs_exact]:
    - [h2_obs_exact]: for every reader,
      [MSafe observed <-> MSafe assigned /\ Honest observed];
    - [h2_obs_adequate]: for a [Routed] reader the observed footprint is
      honest ([obs_honest]), so the two verdicts coincide, although the
      footprints differ;
    - [naive_obs_vs_assigned]: for SD71's misrouting reader the observed
      verdict is "unsafe" and the assigned one "safe": the assigned
      footprint is computed from frame labels and cannot see a reader that
      ignores them.  [Honest observed] is sufficient for agreement, and
      necessary where the assigned verdict is safe; the exact condition
      is [MSafe assigned -> Honest observed] ([DAMuxEvent.obs_agree_iff]).
    Premises are reader properties ([Routed]) or nothing; [StructIntegrity]
    and [MSafe] are never premises.

    DA43 actual commit times: [h2_chain_msafe_timed]: for every execution
    of nginx's HTTP/2 chain with its ghost record of commit times
    ([SDGenericH2T.HReachT]), the history built from the commits and
    their actual times is [MSafe] for both footprints.

    DA48 identity: [h2_id_from_obs]: on a routed reader every commit
    observed some frame, and every observed frame is labelled with the
    committed stream, so the stream is recoverable from the observation
    and the frames; in general it is not ([DAMuxEvent.id_not_from_units]).

    DA49 relative minimality.  Three domains:
    - abstract histories: claims, footprints and production are all
      needed (DAMuxEvent, DAMux);
    - routed readers with committed inputs (protocol well-formed):
      [h2_routed_claims_suffice]: the verdict is a function of the list
      of committed streams alone; footprints and frame contents are
      redundant; [h2_claims_needed]: and that list cannot be dropped;
    - without routing, the list does not suffice
      ([h2_claims_insufficient_unrouted]). *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes SDGeneric SDTrans H2Chain SDGenericH2 SDGenericH2T SDObsInst DALogic DAMuxEvent DAMux DAMuxH23.
From FvHttp Require H2Wire Hpack H2State.
From Stdlib Require Import List.
Import ListNotations.

Definition Read (fr : frs) (n k : nat) : Prop := k < n /\ k < length fr.
Definition Assigned (fr : frs) (n s k : nat) : Prop :=
  k < n /\ exists f, nth_error fr k = Some (f, true) /\ carries f = true /\ H2Wire.f_sid f = s.

Definition h2ahist (fr : frs) (cms : list (nat * nat)) : mhist nat :=
  MHist (sids fr) (h2prod fr) (map (fun c => (fst c, fun k => Assigned fr (snd c) (fst c) k)) cms).

(** ** DA45 *)
Theorem assigned_read fr n s k : Assigned fr n s k -> Read fr n k.
Proof. intros (L & f & E & _). split; [exact L|]. apply nth_error_Some. rewrite E. discriminate. Qed.

Theorem obs_read {St} (init : St) step view fr n s k : RFoot init step view fr n s (HFrame k) -> Read fr n k.
Proof.
  intros (L & I & I' & E & E' & N). split; [exact L|]. destruct (nth_error fr k) eqn:X.
  - apply nth_error_Some. rewrite X. discriminate.
  - exfalso. unfold inp in E, E'. rewrite (firstn_past _ _ X) in E'. rewrite E in E'. injection E' as ->. exact (N eq_refl).
Qed.

Theorem assigned_data_obs hp fr n s k I f : inp (in0 hp) (ngx_step hp) snd fr n = Some I -> Assigned fr n s k ->
  nth_error fr k = Some (f, true) -> H2Wire.f_type f = H2Wire.FT_DATA -> RFoot (in0 hp) (ngx_step hp) snd fr n s (HFrame k).
Proof.
  intros Ei (L & f' & E' & _ & S) Ef T. rewrite Ef in E'. injection E' as <-. rewrite <- S.
  exact (h2_data_covered hp fr n I k f Ei L Ef T).
Qed.

Theorem assigned_not_obs hp : Assigned uf 1 1 0 /\ ~ RFoot (in0 hp) (ngx_step hp) snd uf 1 1 (HFrame 0).
Proof.
  split; [|exact (proj2 (enter_undercount hp))]. split; [lia|]. eexists. split; [reflexivity|]. split; reflexivity.
Qed.

Definition rf : frs := [(H2Wire.mkFrame H2Wire.FT_HEADERS 0 1 [x41], false)].

Theorem obs_not_assigned hp : RFoot (in0 hp) (ngx_step hp) snd rf 1 1 (HFrame 0) /\ ~ Assigned rf 1 1 0.
Proof.
  split.
  - split; [lia|]. eexists _, _. split; [reflexivity|]. split; [reflexivity|]. vm_compute. congruence.
  - intros (_ & f & E & _). discriminate E.
Qed.

(** ** DA46-DA47 *)
Lemma h2_same {St} (init : St) step view fr cms : SameClaims (h2hist St init step view fr cms) (h2ahist fr cms).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. cbn. rewrite !map_map. reflexivity.
Qed.

Theorem assigned_honest fr cms : Honest (h2ahist fr cms).
Proof.
  intros j s c t C Ct. unfold Claims in C. cbn in C. rewrite nth_error_map in C.
  destruct (nth_error cms j) as [[s0 n]|]; cbn in C; [|discriminate]. injection C as <- <-. cbn in Ct.
  destruct Ct as (_ & f & E & Cf & S). change (h2prod fr t = Some s0). unfold h2prod. rewrite E, Cf, S. reflexivity.
Qed.

Theorem obs_honest {St} (init : St) step view fr cms : Routed step view -> Honest (h2hist St init step view fr cms).
Proof.
  intros R j s c t C Ct. unfold Claims in C. cbn in C. rewrite nth_error_map in C.
  destruct (nth_error cms j) as [[s0 n]|]; cbn in C; [|discriminate]. injection C as <- <-. cbn in Ct.
  destruct Ct as (_ & Ek). destruct (enter_frame St init step view R fr s0 t Ek) as (f & ok & E & Cf & S).
  change (h2prod fr t = Some s0). unfold h2prod. rewrite E, Cf, S. reflexivity.
Qed.

Theorem h2_obs_exact {St} (init : St) step view fr cms :
  MSafe (h2hist St init step view fr cms) <-> MSafe (h2ahist fr cms) /\ Honest (h2hist St init step view fr cms).
Proof. apply obs_exact; [apply h2_same|apply assigned_honest]. Qed.

Theorem h2_obs_adequate {St} (init : St) step view fr cms : Routed step view ->
  (MSafe (h2hist St init step view fr cms) <-> MSafe (h2ahist fr cms)).
Proof. intros R. apply obs_honest_iff; [apply h2_same|apply obs_honest, R|apply assigned_honest]. Qed.

Theorem naive_obs_vs_assigned :
  ~ MSafe (h2hist _ naive0 naive_step snd nf [(1, 2)]) /\ MSafe (h2ahist nf [(1, 2)]).
Proof.
  split.
  - rewrite h2_msafe_nobv. intros (S & _). exact (proj2 naive_violates S).
  - apply msafe_three. split; [|split; [apply assigned_honest|]].
    + intros j s c C. unfold Claims in C. destruct j as [|j]; cbn in C; [injection C as <- _|destruct j; discriminate].
      vm_compute. left. reflexivity.
    + intros j k s c c' C C'. unfold Claims in C, C'.
      destruct j as [|j]; [|cbn in C; destruct j; discriminate].
      destruct k as [|k]; [reflexivity|cbn in C'; destruct k; discriminate].
Qed.

(** ** DA43 *)
Theorem h2_chain_msafe_timed p r limit early hostv buffering part hp ch wb mr2 S ks :
  HReachT p r limit early hostv buffering part hp ch wb mr2 S ks ->
  MSafe (h2hist _ (in0 hp) (ngx_step hp) snd (h_fr S) (combine (h_cm S) ks)) /\
  MSafe (h2ahist (h_fr S) (combine (h_cm S) ks)).
Proof.
  intros K. assert (M : MSafe (h2hist _ (in0 hp) (ngx_step hp) snd (h_fr S) (combine (h_cm S) ks))).
  { apply h2_msafe_si; [exact (h2_chain_si_timed p r limit early hostv buffering part hp ch wb mr2 S ks K)|].
    apply nodup_fst_combine.
    apply (h2_front_commits_nodup p r limit early hostv buffering part hp ch wb mr2 S).
    apply (proj2 (hreach_timed_iff p r limit early hostv buffering part hp ch wb mr2 S)). eauto. }
  split; [exact M|]. apply (proj1 (h2_obs_adequate (in0 hp) (ngx_step hp) snd (h_fr S) (combine (h_cm S) ks) (ngx_routed hp))). exact M.
Qed.

(** ** DA48 *)
Theorem h2_id_from_obs {St} (init : St) step view fr cms c : Routed step view -> (forall s, view init s = sin0) ->
  Committed init step view fr cms -> In c cms ->
  (exists k, RFoot init step view fr (snd c) (fst c) (HFrame k)) /\
  forall k f ok, RFoot init step view fr (snd c) (fst c) (HFrame k) -> nth_error fr k = Some (f, ok) -> H2Wire.f_sid f = fst c.
Proof.
  intros R V C Ic. split.
  - destruct (C c Ic) as (I & Ei & Ni). destruct (enter_exists St init step view V fr (fst c) (snd c) I Ei Ni) as (k & Lk & Ek).
    exists k. split; assumption.
  - intros k f ok (_ & Ek) E. destruct (enter_frame St init step view R fr (fst c) k Ek) as (f' & ok' & E' & _ & S).
    rewrite E in E'. injection E' as -> ->. exact S.
Qed.

(** ** DA49 *)
Theorem h2_routed_claims_suffice {St} (init : St) step view fr cms cms' : Routed step view -> (forall s, view init s = sin0) ->
  Committed init step view fr cms -> Committed init step view fr cms' -> map fst cms = map fst cms' ->
  (MSafe (h2hist St init step view fr cms) <-> MSafe (h2hist St init step view fr cms')).
Proof.
  intros R V C C' M. rewrite (h2_msafe_nodup St init step view fr cms R V C), (h2_msafe_nodup St init step view fr cms' R V C'), M.
  reflexivity.
Qed.

Theorem h2_claims_needed hp :
  Committed (in0 hp) (ngx_step hp) snd bf [(3, 4); (1, 4)] /\ Committed (in0 hp) (ngx_step hp) snd bf [(1, 4); (1, 4)] /\
  MSafe (h2hist _ (in0 hp) (ngx_step hp) snd bf [(3, 4); (1, 4)]) /\ ~ MSafe (h2hist _ (in0 hp) (ngx_step hp) snd bf [(1, 4); (1, 4)]).
Proof.
  assert (C1 : Committed (in0 hp) (ngx_step hp) snd bf [(3, 4); (1, 4)])
    by (intros c [<-|[<-|[]]]; (eexists; split; [reflexivity|vm_compute; congruence])).
  assert (C2 : Committed (in0 hp) (ngx_step hp) snd bf [(1, 4); (1, 4)])
    by (intros c [<-|[<-|[]]]; (eexists; split; [reflexivity|vm_compute; congruence])).
  split; [exact C1|]. split; [exact C2|]. split.
  - apply (h2_msafe_nodup _ (in0 hp) (ngx_step hp) snd bf _ (ngx_routed hp) (fun s => eq_refl) C1). cbn. constructor; [intros [E|[]]; discriminate|].
    constructor; [intros []|constructor].
  - rewrite (h2_msafe_nodup _ (in0 hp) (ngx_step hp) snd bf _ (ngx_routed hp) (fun s => eq_refl) C2). cbn. intros N. inversion N as [|x l X]. apply X. left. reflexivity.
Qed.

Theorem h2_claims_insufficient_unrouted :
  Committed naive0 naive_step snd nf [(1, 2)] /\ NoDup (map fst [(1, 2)]) /\ ~ MSafe (h2hist _ naive0 naive_step snd nf [(1, 2)]).
Proof.
  split; [exact (proj1 naive_violates)|]. split; [constructor; [intros []|constructor]|exact (proj1 naive_obs_vs_assigned)].
Qed.
