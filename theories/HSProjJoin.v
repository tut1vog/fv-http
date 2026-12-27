(** * HS471–HS472: the cutting is unique, and the two sides' tables meet

    HS470 showed that the octets a client consumed for the records of one
    group are the spans of that group's text cut response by response —
    for some cutting.  Two things are still needed to join that to the
    writer's table [ig]: that the cutting is unique ([chunks_unique]), so
    "some cutting" is "the cutting"; and a writer's table built from the
    groups themselves, so that [RHccI.inst_at] of it can be compared with
    [RHccI.recs_at] of the reader's.  [ig_of] is that table. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjIg HSProjRead HSProjMeet.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS471: one text, one cutting *)

Lemma chunks_one (ws : list response) (w : bytes) (us : list bytes) :
  length ws = 1 -> w = concat us -> length us = length ws -> us = [w].
Proof.
  intros L1 Ec Lu. rewrite L1 in Lu.
  destruct us as [|u [|u' us]]; [discriminate Lu| |discriminate Lu].
  cbn [concat] in Ec. rewrite app_nil_r in Ec. rewrite Ec. reflexivity.
Qed.

Theorem chunks_unique m up ws w d kk us us' : Wrote m up ws w d kk ->
  GroupChunks m ws w us -> GroupChunks m ws w us' -> us = us'.
Proof.
  intros W. revert us us'.
  induction W as [r u k U Ni Nu|r u Bc|r u k0 ws w d k U Ni Nc W IH];
    intros us us' (Ec & Lu & Ht) (Ec' & Lu' & Ht').
  - rewrite (chunks_one [r] _ _ eq_refl Ec Lu), (chunks_one [r] _ _ eq_refl Ec' Lu'). reflexivity.
  - rewrite (chunks_one [r] _ _ eq_refl Ec Lu), (chunks_one [r] _ _ eq_refl Ec' Lu'). reflexivity.
  - destruct us as [|u0 us0]; [discriminate Lu|]. destruct us' as [|u1 us1]; [discriminate Lu'|].
    cbn [concat] in Ec, Ec'.
    assert (E0 : u0 = u).
    { destruct (Ht 0 r u0 eq_refl eq_refl) as [(k1 & U1)|Bc].
      - exact (eq_sym (proj1 (rsp_text_unique _ _ _ _ _ _ _ _ _ U U1 Ec))).
      - rewrite (byclose_not_interim _ _ _ Bc) in Ni. discriminate Ni. }
    assert (E1 : u1 = u).
    { destruct (Ht' 0 r u1 eq_refl eq_refl) as [(k1 & U1)|Bc].
      - exact (eq_sym (proj1 (rsp_text_unique _ _ _ _ _ _ _ _ _ U U1 Ec'))).
      - rewrite (byclose_not_interim _ _ _ Bc) in Ni. discriminate Ni. }
    subst u0 u1. apply app_inv_head in Ec. apply app_inv_head in Ec'.
    cbn [length] in Lu, Lu'.
    assert (Lu0 : length us0 = length ws) by lia.
    assert (Lu1 : length us1 = length ws) by lia.
    assert (Ht0 : forall j r0 uu, nth_error ws j = Some r0 -> nth_error us0 j = Some uu -> RspText m r0 uu)
      by (intros j r0 uu N1 N2; exact (Ht (S j) r0 uu N1 N2)).
    assert (Ht1 : forall j r0 uu, nth_error ws j = Some r0 -> nth_error us1 j = Some uu -> RspText m r0 uu)
      by (intros j r0 uu N1 N2; exact (Ht' (S j) r0 uu N1 N2)).
    rewrite (IH us0 us1 (conj Ec (conj Lu0 Ht0)) (conj Ec' (conj Lu1 Ht1))).
    reflexivity.
Qed.

(** ** The writer's table, built from the groups

    [ig_of gs i] tags the spans of the groups in [gs] with [i], [S i], …:
    each group contributes the spans of its own text, cut response by
    response, from where that group starts. *)

Fixpoint ig_of (gs : list (nat * list bytes)) (i : nat) : list (span * option nat) :=
  match gs with
  | [] => []
  | (a, us) :: t => tagged i (H1Joint.spans_of a (ilens us)) ++ ig_of t (S i)
  end.

Lemma inst_at_ig_of_lt : forall gs i j, j < i -> RHccI.inst_at (ig_of gs i) j = [].
Proof.
  induction gs as [|(a, us) gs IH]; intros i j L; [reflexivity|].
  cbn [ig_of]. rewrite inst_at_app, (inst_at_tagged_other i j _ ltac:(lia)), (IH (S i) j ltac:(lia)).
  reflexivity.
Qed.

Lemma inst_at_ig_of : forall gs i j a us, nth_error gs j = Some (a, us) ->
  RHccI.inst_at (ig_of gs i) (i + j) = H1Joint.spans_of a (ilens us).
Proof.
  induction gs as [|(a0, us0) gs IH]; intros i j a us N; [destruct j; discriminate N|].
  destruct j as [|j].
  - cbn [nth_error] in N. injection N as <- <-. cbn [ig_of].
    rewrite Nat.add_0_r, inst_at_app, inst_at_tagged, (inst_at_ig_of_lt gs (S i) i ltac:(lia)).
    rewrite app_nil_r. reflexivity.
  - cbn [nth_error] in N. cbn [ig_of].
    rewrite inst_at_app, (inst_at_tagged_other i (i + S j) _ ltac:(lia)).
    replace (i + S j) with (S i + j) by lia.
    rewrite (IH (S i) j a us N). reflexivity.
Qed.

Lemma inst_at_ig_of_ge : forall gs i j, length gs + i <= j -> RHccI.inst_at (ig_of gs i) j = [].
Proof.
  induction gs as [|(a, us) gs IH]; intros i j L; [reflexivity|].
  cbn [ig_of]. cbn [length] in L.
  rewrite inst_at_app, (inst_at_tagged_other i j _ ltac:(lia)), (IH (S i) j ltac:(lia)).
  reflexivity.
Qed.

(** The cutting being unique, the spans the writer's table carries for a
    group are not a choice of the projection: the execution fixes them. *)
Corollary group_spans_unique m up ws w d kk us us' a : Wrote m up ws w d kk ->
  GroupChunks m ws w us -> GroupChunks m ws w us' ->
  H1Joint.spans_of a (ilens us) = H1Joint.spans_of a (ilens us').
Proof. intros W G G'. rewrite (chunks_unique _ _ _ _ _ _ _ _ W G G'). reflexivity. Qed.

(** ** HS472: the groups' data, and the two tables on them *)

Lemma groups_data c d l k s : STRun c d l (k, s) -> Framings k s -> reads k ->
  forall n, n <= c_owner k -> n <= s_done s ->
  exists gs, length gs = n /\
    forall j, j < n -> exists a us, nth_error gs j = Some (a, us) /\
      RHccI.recs_at (ic_ev l) j = H1Joint.spans_of a (ilens us).
Proof.
  intros T F Rk. induction n as [|n IH]; intros Lo Ld.
  - exists []. split; [reflexivity|intros j L; lia].
  - destruct (IH ltac:(lia) ltac:(lia)) as (gs & Lg & Hgs).
    destruct (resp_group_span _ _ _ _ n (strun_steady _ _ _ _ T) F Rk ltac:(lia) ltac:(lia)) as (a & b & RS & _).
    destruct (ic_meets_group c d l k s n a b T F Rk ltac:(lia) ltac:(lia) RS)
      as (q & ws & w & h & us & _ & _ & _ & _ & Eic & _).
    exists (gs ++ [(a, us)]). split; [rewrite length_app, Lg; cbn [length]; lia|].
    intros j Lj. destruct (lt_dec j n) as [Lt|Lt].
    + destruct (Hgs j Lt) as (a0 & us0 & N0 & E0).
      exists a0, us0. split; [rewrite nth_error_app1 by lia; exact N0|exact E0].
    + assert (Ej : j = n) by lia. subst j.
      exists a, us. split; [rewrite nth_error_app2 by lia; rewrite Lg, Nat.sub_diag; reflexivity|exact Eic].
Qed.

(** On every completed group the records the client made and the spans
    the server's table carries are the same list. *)
Theorem ev_meets_ig c d l k s n : STRun c d l (k, s) -> Framings k s -> reads k ->
  S n <= c_owner k -> S n <= s_done s ->
  exists gs, length gs = S n /\
    (forall j, j <= n -> RHccI.recs_at (ic_ev l) j = RHccI.inst_at (ig_of gs 0) j) /\
    (forall j, n < j -> RHccI.inst_at (ig_of gs 0) j = []).
Proof.
  intros T F Rk Lo Ld.
  destruct (groups_data _ _ _ _ _ T F Rk (S n) Lo Ld) as (gs & Lg & Hgs).
  exists gs. split; [exact Lg|]. split.
  - intros j Lj. destruct (Hgs j ltac:(lia)) as (a & us & N & E).
    rewrite E, <- (inst_at_ig_of gs 0 j a us N). reflexivity.
  - intros j Lj. apply inst_at_ig_of_ge. rewrite Lg. lia.
Qed.
