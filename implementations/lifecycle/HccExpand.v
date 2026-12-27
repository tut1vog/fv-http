(** * IV726 to IV728, IV737: HCC v1 with several responses for one request

    The observations of IV-X-C and IV-X-D have one response for each request
    ([HapRespObs.made_for]).  HCC v1 does not ask for that: it has a list of
    response instances for each request ([RHccI.inst_at]), and relays by
    instance ([RHop4.fr]).  Here the part of an observation that is about
    responses is made from two lists of events ([RespEvents.ev]):

    - [U]: the responses the server wrote; the proxy took the first [cu];
    - [W]: the responses the proxy wrote, each with the position in [U] of
      the one it is a relay of, or [None]; the client took the first [cd].

    [Shape who U cu W] is what is asked of the lists.  Every clause is a
    fact about origins, proved of the programs elsewhere ([HapInterim],
    [HccInterim]); none is a clause of HCC v1.  [who] is the forwarding
    record: request [who[k]] of the client is number [k] for the server.

    - [ev_wf4], [ev_cons4]: then the four roles are well-formed and
      consistent, if they were with any other responses;
    - [relay_owner] (IV734): a relayed event has the request that the
      event it is a relay of was made for.

    What is not covered, and why (IV723, IV737):
    - [mixed_viol], [mixed_hcc]: HCC v1 has no way to record that the proxy answered a
      request itself ([RHop4.fl]) and relayed a response for it as well.  A
      record that claims all relays ([frc]) and has such a request is
      inconsistent, whatever the program did.  A 100 by the proxy itself
      with a relayed final response is of this kind, and a relayed 100 with
      a final response by the proxy itself too.

    General lists and observations; nothing of a program.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia Sorted.
From IVLife Require Import HapFwdRec HapRespObs.
From FvHttp Require Import RHccI RHop4.
From FvHttp Require RHop3.
From IVLife Require Import RespEvents.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module R4 := RHop4.

Definition wev : Type := (ev * option nat)%type.
Definition evs (W : list wev) : list ev := map fst W.
Lemma evs_nth W p e : nth_error (evs W) p = Some e <-> exists s, nth_error W p = Some (e, s).
Proof.
  unfold evs. revert p. induction W as [|(e', s') l IH]; intros [|p]; cbn; try (split; [discriminate|intros (s & E); discriminate E]); [|apply IH]. split; [intros E; injection E as ->; eauto|intros (s & E); injection E as -> _; reflexivity].
Qed.

Record Shape (who : list nat) (U : list ev) (cu : nat) (W : list wev) : Prop := mkShape {
  sh_up : Counted U;
  sh_cl : Counted (evs W);
  sh_src : forall p e s, nth_error W p = Some (e, Some s) -> exists r, nth_error (firstn cu U) s = Some r /\ ev_fin r = ev_fin e /\ nth_error who (ev_no r) = Some (ev_no e);
  sh_inc : forall p p' e e' s s', nth_error W p = Some (e, Some s) -> nth_error W p' = Some (e', Some s') -> p < p' -> s < s';
  sh_skip : forall p e s s' r r', nth_error W p = Some (e, Some s) -> nth_error U s = Some r -> nth_error U s' = Some r' -> ev_no r' = ev_no r -> s' < s -> exists p' e', nth_error W p' = Some (e', Some s');
  sh_clean : forall p p' e e' s, nth_error W p = Some (e, Some s) -> nth_error W p' = Some (e', None) -> ev_no e' <> ev_no e;
  sh_who : NoDup who }.

(** ** The records *)
Definition fr1 (R : list ev) (W : list wev) (p : nat) : list ((nat * nat) * nat * (nat * nat)) :=
  match nth_error W p with
  | Some (e, Some s) => match nth_error R s with Some r => [((0, ev_no e), pos_of p (idx (evs W) (ev_no e)), (ev_no r, pos_of s (idx R (ev_no r))))] | None => [] end
  | _ => [] end.
Definition fr_ev R W := flat_map (fr1 R W) (seq 0 (length W)).
Definition own1 (x : wev) : list (nat * nat) := match snd x with None => [(0, ev_no (fst x))] | Some _ => [] end.
Definition own_ev (W : list wev) : list (nat * nat) := flat_map own1 W.
Definition st1 (R : list ev) (st : list nat) (m : nat) : list ((nat * nat) * nat) :=
  match nth_error R m, nth_error st m with Some r, Some s => [((ev_no r, pos_of m (idx R (ev_no r))), s)] | _, _ => [] end.
Definition st_ev R st := flat_map (st1 R st) (seq 0 (length R)).

Lemma idx_pos l k m : nth_error (idx l k) (pos_of m (idx l k)) = Some m <-> In m (idx l k).
Proof.
  split; [apply nth_error_In|]. intros I. apply In_nth_error in I as (n & E). rewrite (pos_of_at _ (sorted_nodup _ (idx_sorted l k)) _ _ E). exact E.
Qed.
Lemma fr_in R W a m k n : In (a, m, (k, n)) (fr_ev R W) <->
  exists p s e r, nth_error W p = Some (e, Some s) /\ nth_error R s = Some r /\ a = (0, ev_no e) /\ k = ev_no r /\ nth_error (idx (evs W) (ev_no e)) m = Some p /\ nth_error (idx R k) n = Some s.
Proof.
  unfold fr_ev. rewrite in_flat_map. split.
  - intros (p & _ & I). unfold fr1 in I. destruct (nth_error W p) as [(e, [s|])|] eqn:Ep; try destruct I. destruct (nth_error R s) as [r|] eqn:Es; [|destruct I]. destruct I as [I|[]]. injection I as <- <- <- <-.
    exists p, s, e, r. repeat (split; [first [assumption|reflexivity]|]). split; apply idx_pos, idx_in; [exists e; split; [apply evs_nth; eauto|reflexivity]|eauto].
  - intros (p & s & e & r & Ep & Es & -> & -> & Pm & Pn). exists p. split; [apply in_seq; pose proof (nth_lt _ _ _ Ep); lia|]. unfold fr1. rewrite Ep, Es. left.
    rewrite (pos_of_at _ (sorted_nodup _ (idx_sorted _ _)) _ _ Pm), (pos_of_at _ (sorted_nodup _ (idx_sorted _ _)) _ _ Pn). reflexivity.
Qed.
Lemma own_in W a : In a (own_ev W) <-> exists p e, nth_error W p = Some (e, None) /\ a = (0, ev_no e).
Proof.
  unfold own_ev. rewrite in_flat_map. split.
  - intros ((e, s) & I & Q). apply In_nth_error in I as (p & Ep). unfold own1 in Q. cbn [fst snd] in Q. destruct s; [destruct Q|]. destruct Q as [<-|[]]. eauto.
  - intros (p & e & Ep & ->). exists (e, None). split; [exact (nth_error_In _ _ Ep)|left; reflexivity].
Qed.
Lemma st_in R st k n s : In ((k, n), s) (st_ev R st) <-> exists m r, nth_error R m = Some r /\ nth_error st m = Some s /\ ev_no r = k /\ nth_error (idx R k) n = Some m.
Proof.
  unfold st_ev. rewrite in_flat_map. split.
  - intros (m & _ & I). unfold st1 in I. destruct (nth_error R m) as [r|] eqn:Er; [|destruct I]. destruct (nth_error st m) as [s'|] eqn:Es; [|destruct I]. destruct I as [I|[]]. injection I as <- <- <-.
    exists m, r. repeat (split; [first [assumption|reflexivity]|]). apply idx_pos, idx_in. eauto.
  - intros (m & r & Er & Es & <- & Pn). exists m. split; [apply in_seq; pose proof (nth_lt _ _ _ Er); lia|]. unfold st1. rewrite Er, Es. left. rewrite (pos_of_at _ (sorted_nodup _ (idx_sorted _ _)) _ _ Pn). reflexivity.
Qed.

(** ** One connection *)
Section ONE.
Context {V : Type}.
Definition obs_ev (o : @iobs V) (l : list ev) (c : nat) : @iobs V := IObs (iw o) (ir o) (ip o) (ig_ev l) (ic_ev (firstn c l)).
Lemma seq_cut (l : list span) n : Seq l -> Seq (firstn n l). Proof. apply seq_firstn. Qed.
Lemma ev_obswf (o : @iobs V) l c : ObsWF o -> Seq (map ev_at l) -> ObsWF (obs_ev o l c).
Proof.
  intros (A & B & _ & _) S. split; [exact A|]. split; [exact B|]. cbn [obs_ev ig ic]. rewrite ig_spans, ic_spans, <- firstn_map. split; [exact S|exact (seq_cut _ c S)].
Qed.
Theorem ev_hcci ok (o : @iobs V) w l c : iw o = Some w -> ObsWF o -> HCCI ok o -> Counted l -> Seq (map ev_at l) -> (forall x, In x l -> ev_no x < length w) -> HCCI ok (obs_ev o l c).
Proof.
  intros Ew Wf (H & _ & (Wh & _) & (R & P & _)) C S B. destruct (Wh w Ew) as (Sp & Vl). pose proof (hw_nth w H Sp Vl) as N.
  apply (hcci_local ok (obs_ev o l c) w Ew (ev_obswf o l c Wf S)).
  - split; cbn [obs_ev ig ic].
    + intros s j I. unfold ig_ev in I. apply in_map_iff in I as (x & Q & I). injection Q as _ <-. exact (B x I).
    + intros i s I. unfold ic_ev in I. apply in_map_iff in I as (x & Q & I). injection Q as <- _. apply B. rewrite <- (firstn_skipn c l). apply in_or_app. auto.
  - split; [split|split]; cbn [obs_ev ir ip].
    + intros j sp v E. destruct (R j sp v E) as (v0 & g & Eh & _). exists v0. exact (N j _ Eh).
    + intros sp E. destruct (P sp E) as (sp0 & v0 & g & Eh & A). exists sp0, v0. split; [exact (N _ _ Eh)|exact A].
    + intros j sp v sp0 v0 E Ew0. destruct (R j sp v E) as (v1 & g & Eh & Ok). pose proof (N j _ Eh) as E1. cbn in E1. rewrite E1 in Ew0. injection Ew0 as <- <-. exact Ok.
    + exact (ev_answers (obs_ev o l c) w l c C eq_refl eq_refl).
Qed.
End ONE.

(** ** The four roles *)
Section HOP.
Context {V : Type} (ok1 ok2 fwdok : V -> V -> Prop).
Variables (o u : @iobs V) (fqs : list ((nat * nat) * nat)) (who : list nat) (U : list ev) (cu : nat) (W : list wev) (cd : nat) (st : list nat).
Local Abbreviation R := (firstn cu U).
Definition hop_ev : @R4.hop4 V := R4.Hop4 [(obs_ev o (evs W) cd, [])] (obs_ev u U cu) [] fqs [] (fr_ev R W) (own_ev W) [] (st_ev R st) true true [].
Hypothesis Sh : Shape who U cu W.
Variables (wo wu : list (span * V)).
Hypotheses (Eo : iw o = Some wo) (Eu : iw u = Some wu).
Hypotheses (Bo : forall x, In x (evs W) -> ev_no x < length wo) (Bu : forall x, In x U -> ev_no x < length wu).
Hypotheses (So : Seq (map ev_at (evs W))) (Su : Seq (map ev_at U)).
Hypothesis Fq : forall k i, nth_error who k = Some i -> k < length wu -> In ((0, i), k) fqs.
Hypothesis Pr : forall r sp v, In r R -> nth_error wu (ev_no r) = Some (sp, v) -> @RHop3.Proc V u (ev_no r) sp.
(** What is asked of the requests. *)
Hypotheses (Wo : ObsWF o) (Wu : ObsWF u).
Hypotheses (F1 : forall a k, In (a, k) fqs -> fst a = 0 /\ snd a < length wo /\ k < length wu) (F2 : forall k, k < length wu -> exists a, In (a, k) fqs).

Lemma cinst_ev i : R4.cinst hop_ev 0 i = places_of (evs W) i. Proof. unfold R4.cinst. cbn. apply inst_ev. Qed.
Lemma cinst_no c i : c <> 0 -> R4.cinst hop_ev c i = [].
Proof. intros N. unfold R4.cinst. cbn. destruct c as [|c]; [contradiction|]. destruct c; reflexivity. Qed.
Lemma uinst_ev k : R4.uinst hop_ev k = places_of R k. Proof. unfold R4.uinst. cbn. apply recs_ev. Qed.
Lemma src_at p e s : nth_error W p = Some (e, Some s) -> exists r, nth_error R s = Some r /\ nth_error U s = Some r /\ s < cu /\ ev_fin r = ev_fin e /\ nth_error who (ev_no r) = Some (ev_no e).
Proof.
  intros E. destruct (sh_src _ _ _ _ Sh p e s E) as (r & Er & X). exists r. split; [exact Er|]. rewrite nth_error_firstn in Er. destruct (Nat.ltb_spec s cu); [auto|discriminate Er].
Qed.
Lemma who_one k k' i : nth_error who k = Some i -> nth_error who k' = Some i -> k = k'.
Proof. intros A B. apply (proj1 (NoDup_nth_error who) (sh_who _ _ _ _ Sh)); [exact (nth_lt _ _ _ A)|congruence]. Qed.
Lemma w_in p e s : nth_error W p = Some (e, s) -> nth_error (evs W) p = Some e. Proof. intros E. apply evs_nth. eauto. Qed.

(** *** IV734 *)
Theorem relay_owner a m k n : In (a, m, (k, n)) (fr_ev R W) -> fst a = 0 /\ nth_error who k = Some (snd a) /\ In (a, k) fqs /\
  exists e r, nth_error (places_of (evs W) (snd a)) m = Some (ev_at e) /\ nth_error (places_of R k) n = Some (ev_at r) /\ ev_no e = snd a /\ ev_no r = k /\ ev_fin e = ev_fin r.
Proof using Sh Fq Bu.
  intros I. apply fr_in in I as (p & s & e & r & Ep & Es & -> & -> & Pm & Pn). destruct (src_at p e s Ep) as (r' & Er & Eu' & _ & Fr & Wh). rewrite Es in Er. injection Er as <-. cbn [fst snd].
  split; [reflexivity|]. split; [exact Wh|]. split; [apply Fq; [exact Wh|exact (Bu r (nth_error_In _ _ Eu'))]|].
  destruct (proj2 (group_places (evs W) (ev_no e)) _ _ Pm) as (e1 & E1 & _ & A1). destruct (proj2 (group_places R (ev_no r)) _ _ Pn) as (r1 & E2 & _ & A2).
  rewrite (w_in _ _ _ Ep) in E1. injection E1 as <-. rewrite Es in E2. injection E2 as <-. exists e, r. auto.
Qed.

Theorem ev_wf4 : R4.WF4 hop_ev.
Proof using All.
  assert (Ra : forall i, i < length wo -> R4.RefA hop_ev (0, i)) by (intros i L; split; [cbn; lia|]; intros o' xs w N E; cbn in N; injection N as <- <-; cbn in E; rewrite Eo in E; injection E as <-; exact L).
  assert (Rk : forall k, k < length wu -> R4.RefK hop_ev k) by (intros k L w E; cbn in E; rewrite Eu in E; injection E as <-; exact L).
  split; [|split; [split; [exact (ev_obswf _ _ _ Wu Su)|constructor]|split; [|split; [|split; [|split; [intros k []|split; [|split; [|split; [intros k []|split; [|split; [|intros a []]]]]]]]]]]].
  - intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. split; [exact (ev_obswf _ _ _ Wo So)|constructor].
  - intros _ k L. right. apply F2. cbn in L. unfold RHop3.wof in L. cbn in L. rewrite Eu in L. exact L.
  - intros _ c' i m L. destruct (Nat.eq_dec c' 0) as [->|N]; [|rewrite (cinst_no _ _ N) in L; cbn in L; lia]. rewrite cinst_ev in L. rewrite (proj1 (group_places _ _)) in L.
    destruct (nth_some _ _ L) as (p & Ep). assert (I : In p (idx (evs W) i)) by exact (nth_error_In _ _ Ep). apply idx_in in I as (e & Ee & Ne). apply evs_nth in Ee as ([s|] & Ee).
    + left. destruct (src_at p e s Ee) as (r & Er & _ & _ & _ & _). exists (ev_no r, pos_of s (idx R (ev_no r))). apply fr_in. exists p, s, e, r. subst i. repeat (split; [first [assumption|reflexivity]|]). apply idx_pos, idx_in. eauto.
    + right. apply own_in. exists p, e. subst i. auto.
  - intros (c, i) k I. destruct (F1 _ _ I) as (Ec & Li & Lk). cbn [fst snd] in *. subst c. auto.
  - intros a m k n I. destruct (relay_owner a m k n I) as (Ea & _ & Iq & e & r & Pe & Pr' & _ & _ & _). destruct (F1 _ _ Iq) as (_ & Li & _). destruct a as [c i]. cbn [fst snd] in *. subst c.
    split; [exact (Ra i Li)|]. rewrite cinst_ev, uinst_ev. split; [exact (nth_lt _ _ _ Pe)|exact (nth_lt _ _ _ Pr')].
  - intros a I. apply own_in in I as (p & e & Ep & ->). apply Ra, Bo. exact (nth_error_In _ _ (w_in _ _ _ Ep)).
  - intros k n s I. cbn [hop_ev R4.ust] in I. apply st_in in I as (m & r & _ & _ & _ & Pn). rewrite uinst_ev, (proj1 (group_places _ _)). exact (nth_lt _ _ _ Pn).
  - intros (k, n) s1 s2 I1 I2. cbn [hop_ev R4.ust] in I1, I2. apply st_in in I1 as (m1 & r1 & _ & S1 & _ & P1), I2 as (m2 & r2 & _ & S2 & _ & P2). rewrite P1 in P2. injection P2 as <-. congruence.
Qed.

(** If a later request of the client was answered, or a later instance of
    this one was relayed, each instance before was relayed. *)
Lemma no_drop a m k n n' : In (a, m, (k, n)) (fr_ev R W) -> n' < length (R4.uinst hop_ev k) -> R4.Ended hop_ev a k n' -> exists m', In (a, m', (k, n')) (fr_ev R W).
Proof using Sh.
  intros I L E. apply fr_in in I as (p & s & e & r & Ep & Es & -> & -> & Pm & Pn). rewrite uinst_ev, (proj1 (group_places _ _)) in L. destruct (nth_some _ _ L) as (s' & Es'). pose proof (nth_error_In _ _ Es') as I'. apply idx_in in I' as (r' & Er' & Nr').
  destruct (src_at p e s Ep) as (r0 & E0 & Eu0 & _ & Fr & Wh). rewrite Es in E0. injection E0 as <-. assert (Eu' : nth_error U s' = Some r') by (rewrite nth_error_firstn in Er'; destruct (s' <? cu); [exact Er'|discriminate Er']).
  assert (Go : (exists p' e', nth_error W p' = Some (e', Some s')) -> exists m', In ((0, ev_no e), m', (ev_no r, n')) (fr_ev R W)).
  { intros (p' & e' & Ep'). destruct (src_at p' e' s' Ep') as (r1 & E1 & _ & _ & _ & Wh'). rewrite Er' in E1. injection E1 as <-. rewrite Nr', Wh in Wh'. injection Wh' as Q.
    exists (pos_of p' (idx (evs W) (ev_no e))). apply fr_in. exists p', s', e', r'. rewrite <- Q. repeat (split; [first [assumption|reflexivity|congruence]|]). split; [|exact Es'].
    apply idx_pos, idx_in. exists e'. split; [exact (w_in _ _ _ Ep')|congruence]. }
  apply Go. destruct E as [(m2 & n2 & I2 & L2)|[[]|(i' & Li & Ne)]].
  - cbn [hop_ev R4.fr] in I2. apply fr_in in I2 as (p2 & s2 & e2 & r2 & Ep2 & Er2 & _ & Nr2 & _ & Pn2). destruct (src_at p2 e2 s2 Ep2) as (r3 & E3 & Eu2 & _). rewrite Er2 in E3. injection E3 as <-.
    apply (sh_skip _ _ _ _ Sh p2 e2 s2 s' r2 r' Ep2 Eu2 Eu' ltac:(congruence)). apply (sorted_at _ (idx_sorted R (ev_no r)) n' n2 s' s2 Es' Pn2). exact L2.
  - cbn [fst snd] in *. rewrite cinst_ev in Ne. destruct (idx (evs W) i') as [|q t] eqn:Ei; [destruct Ne; pose proof (proj1 (group_places (evs W) i')) as Z; rewrite Ei in Z; destruct (places_of (evs W) i'); [reflexivity|discriminate Z]|].
    assert (Iq : In q (idx (evs W) i')) by (rewrite Ei; left; reflexivity). apply idx_in in Iq as (y & Ey & Ny). pose proof (sh_cl _ _ _ _ Sh) as C.
    destruct (counted_final (evs W) C (ev_no e)) as (pf & f & Ef & Ff & Nf & _). { pose proof (proj1 (counted_below _ C _ _ Ey)). lia. }
    apply evs_nth in Ef as ([sf|] & Ef); [|exfalso; exact (sh_clean _ _ _ _ Sh p pf e f s Ep Ef Nf)]. destruct (src_at pf f sf Ef) as (rf & Erf & Euf & _ & Frf & Whf). rewrite Nf in Whf. pose proof (who_one _ _ _ Whf Wh) as Q.
    pose proof (counted_last U (sh_up _ _ _ _ Sh) sf s' rf r' Euf Eu' ltac:(congruence) ltac:(congruence)) as Ls. destruct (Nat.eq_dec s' sf) as [->|Nq]; [eauto|]. exact (sh_skip _ _ _ _ Sh pf f sf s' rf r' Ef Euf Eu' ltac:(congruence) ltac:(lia)).
Qed.

Theorem ev_cons4 : HCCI ok1 o -> HCCI ok2 u -> (forall i k sp sp' v v', In ((0, i), k) fqs -> nth_error wo i = Some (sp, v) -> nth_error wu k = Some (sp', v') -> fwdok v v') -> R4.Cons4 ok1 ok2 fwdok hop_ev.
Proof using All.
  intros H1 H2 Fw. pose proof (sh_cl _ _ _ _ Sh) as Cc. pose proof (sh_up _ _ _ _ Sh) as Cu.
  split; [|split; [apply hccix_nil; exact (ev_hcci ok2 u wu U cu Eu Wu H2 Cu Su Bu)|]].
  { intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. apply hccix_nil. exact (ev_hcci ok1 o wo (evs W) cd Eo Wo H1 Cc So Bo). }
  split.
  { intros c i k v v' I E E'. destruct (F1 _ _ I) as (Ec & _). cbn [fst] in Ec. subst c. unfold R4.cval in E. unfold R4.pval in E'. cbn in E, E'. unfold RHop3.wof in E, E'. cbn in E, E'. rewrite Eo in E. rewrite Eu in E'.
    destruct (nth_error wo i) as [(sp, v0)|] eqn:Ei; [|discriminate E]. destruct (nth_error wu k) as [(sp', v0')|] eqn:Ek; [|discriminate E']. injection E as <-. injection E' as <-. exact (Fw i k sp sp' _ _ I Ei Ek). }
  split; [intros _ a m k n I; exact (proj1 (proj2 (proj2 (relay_owner a m k n I))))|].
  split.
  { intros a m (k, n) (k', n') I I'. cbn [hop_ev R4.fr] in *. apply fr_in in I as (p & s & e & r & Ep & Es & -> & -> & Pm & Pn), I' as (p' & s' & e' & r' & Ep' & Es' & Q & -> & Pm' & Pn').
    injection Q as Q. rewrite <- Q, Pm in Pm'. injection Pm' as <-. rewrite Ep in Ep'. injection Ep' as <- <-. rewrite Es in Es'. injection Es' as <-. f_equal.
    exact (proj1 (NoDup_nth_error _) (sorted_nodup _ (idx_sorted R (ev_no r))) n n' (nth_lt _ _ _ Pn) ltac:(congruence)). }
  assert (Up : forall a m m' k n k' n', In (a, m, (k, n)) (fr_ev R W) -> In (a, m', (k', n')) (fr_ev R W) -> m < m' -> k < k' \/ (k = k' /\ n < n')).
  { intros a m m' k n k' n' I I' L. apply fr_in in I as (p & s & e & r & Ep & Es & -> & -> & Pm & Pn), I' as (p' & s' & e' & r' & Ep' & Es' & Q & -> & Pm' & Pn'). injection Q as Q. rewrite <- Q in Pm'.
    pose proof (proj1 (sorted_at _ (idx_sorted _ _) _ _ _ _ Pm Pm') L) as Lp. pose proof (sh_inc _ _ _ _ Sh p p' e e' s s' Ep Ep' Lp) as Ls.
    destruct (src_at p e s Ep) as (r0 & E0 & _ & _ & _ & Wh). rewrite Es in E0. injection E0 as <-. destruct (src_at p' e' s' Ep') as (r1 & E1 & _ & _ & _ & Wh'). rewrite Es' in E1. injection E1 as <-. rewrite <- Q in Wh'.
    right. pose proof (who_one _ _ _ Wh Wh') as K. split; [exact K|]. rewrite <- K in Pn'. exact (proj2 (sorted_at _ (idx_sorted R (ev_no r)) _ _ _ _ Pn Pn') Ls). }
  split.
  { intros a m m' (k, n) I I'. cbn [hop_ev R4.fr] in *. destruct (Nat.lt_trichotomy m m') as [L|[L|L]]; [|exact L|]; [destruct (Up _ _ _ _ _ _ _ I I' L)|destruct (Up _ _ _ _ _ _ _ I' I L)]; lia. }
  split; [exact Up|]. split; [intros _ a m k n I n' L E; left; exact (no_drop a m k n n' I L E)|]. split.
  - intros a m (k, n) I O. cbn [hop_ev R4.fr R4.fl] in *. apply fr_in in I as (p & s & e & r & Ep & _ & -> & _). apply own_in in O as (p' & e' & Ep' & Q). injection Q as Q. exact (sh_clean _ _ _ _ Sh p p' e e' s Ep Ep' (eq_sym Q)).
  - intros a m k n sp v I E. cbn [hop_ev R4.fr] in I. apply fr_in in I as (p & s & e & r & Ep & Es & -> & -> & _). unfold RHop3.wof in E. cbn in E. rewrite Eu in E. exact (Pr r sp v (nth_error_In _ _ Es) E).
Qed.
End HOP.

(** ** IV723, IV737: what HCC v1 cannot record

    [frc]: the proxy claims that it recorded every relay.  If a request has
    an instance that is no relay, well-formedness asks for the request in
    [fl]; consistency then forbids any relay for it. *)
Theorem mixed_viol {V : Type} (ok1 ok2 fwdok : V -> V -> Prop) (e : @R4.hop4 V) c i m : R4.WF4 e -> R4.frc e = true -> m < length (R4.cinst e c i) ->
  (forall s, ~ In ((c, i), m, s) (R4.fr e)) -> (exists m' s, In ((c, i), m', s) (R4.fr e)) -> ~ R4.Cons4 ok1 ok2 fwdok e.
Proof.
  intros (_ & _ & _ & A & _) Q L N (m' & s & I) Cs. destruct (A Q c i m L) as [(s' & I')|O]; [exact (N s' I')|].
  destruct Cs as (_ & _ & _ & _ & _ & _ & _ & _ & X & _). exact (X (c, i) m' s I O).
Qed.

(** ** With the views, as an observation of HCC v1 *)
From FvHttp Require Import Bytes Spec RHop5 RResp5 RCore5 RField5.
From FvHttp Require HCCv1.
From IVLife Require Import HccConn.
(** The same for HCC v1 as a whole: whatever else such a record says, it is
    not [Safe], and it is [Viol] if it claims all relays. *)
Theorem mixed_hcc (e : HCCv1.Observation) c i m : HCCv1.WF e -> m < length (R4.cinst (hx e) c i) -> (forall s, ~ In ((c, i), m, s) (R4.fr (hx e))) -> (exists m' s, In ((c, i), m', s) (R4.fr (hx e))) ->
  (R4.frc (hx e) = true -> HCCv1.Viol e) /\ ~ HCCv1.Safe e.
Proof.
  intros W L N X.
  assert (V : R4.frc (hx e) = true -> ~ HCCv1.Consistent e).
  { intros Q ((C5 & _) & _). destruct W as (((W4 & _) & _) & _). pose proof W4 as (_ & _ & _ & A & _). destruct X as (m' & s & I). destruct (A Q c i m L) as [(s' & I')|O]; [exact (N s' I')|].
    destruct C5 as (_ & _ & _ & _ & _ & _ & _ & _ & D & _). exact (D (c, i) m' s I O). }
  split; [intros Q; split; [exact W|exact (V Q)]|]. intros (_ & (((C4 & _) & _) & _) & Cn). destruct C4 as (_ & _ & _ & _ & Q & _). exact (V Q Cn).
Qed.
Section VIEWS.
Variables (o u : @iobs qview) (fqs : list ((nat * nat) * nat)) (who : list nat) (U : list ev) (cu : nat) (W : list wev) (cd : nat) (st : list nat).
Variables (Uv Rv Wv Cv : list rview) (b1 b2 : bool).
Local Abbreviation R := (firstn cu U).
Local Abbreviation wpl := (map ev_at (evs W)).
Local Abbreviation upl := (map ev_at U).
Definition obs5 : HCCv1.Observation :=
  RH (Hop5 (hop_ev o u fqs U cu W cd st) [(b1, [])] (b2, [])) [views_of wpl cd Wv Cv] (views_of upl cu Uv Rv).
Hypothesis Sh : Shape who U cu W.
Variables (wo wu : list (RHccI.span * qview)).
Hypotheses (Eo : iw o = Some wo) (Eu : iw u = Some wu).
Hypotheses (Bo : forall x, In x (evs W) -> ev_no x < length wo) (Bu : forall x, In x U -> ev_no x < length wu).
Hypotheses (So : Seq wpl) (Su : Seq upl).
Hypothesis Fq : forall k i, nth_error who k = Some i -> k < length wu -> In ((0, i), k) fqs.
Hypothesis Pr : forall r sp v, In r R -> nth_error wu (ev_no r) = Some (sp, v) -> @RHop3.Proc qview u (ev_no r) sp.
Hypotheses (Wo : ObsWF o) (Wu : ObsWF u).
Hypotheses (F1 : forall a k, In (a, k) fqs -> fst a = 0 /\ snd a < length wo /\ k < length wu) (F2 : forall k, k < length wu -> exists a, In (a, k) fqs).
(** The views: one for each event, of the request with its number. *)
Record Viewed : Prop := mkViewed {
  vw_len : length Wv = length W /\ length Cv = length (firstn cd W) /\ length Uv = length U /\ length Rv = length R;
  vw_put : forall p e r sp v, nth_error (evs W) p = Some e -> nth_error Wv p = Some r -> nth_error (ir o) (ev_no e) = Some (sp, v) -> magree (rmeth r) (qm v);
  vw_client : forall p e r sp v, nth_error (evs W) p = Some e -> nth_error Cv p = Some r -> nth_error wo (ev_no e) = Some (sp, v) -> magree (rmeth r) (qm v);
  vw_made : forall p e r sp v, nth_error U p = Some e -> nth_error Uv p = Some r -> nth_error (ir u) (ev_no e) = Some (sp, v) -> magree (rmeth r) (qm v);
  vw_read : forall p e r sp v, nth_error U p = Some e -> nth_error Rv p = Some r -> nth_error wu (ev_no e) = Some (sp, v) -> magree (rmeth r) (qm v);
  vw_end_w : forall p r b, nth_error Wv p = Some r -> rclose r = Some b -> (b = true <-> b1 = true /\ S p = length W);
  vw_end_u : forall p r b, nth_error Uv p = Some r -> rclose r = Some b -> (b = true <-> b2 = true /\ S p = length U);
  vw_code : forall m r s, nth_error Rv m = Some r -> nth_error st m = Some s -> HCCv1.sagree (rs r) s }.
Record Agreeing : Prop := mkAgreeing {
  ag_client : forall p a b, nth_error Wv p = Some a -> nth_error Cv p = Some b -> rokc a b;
  ag_up : forall p a b, nth_error Uv p = Some a -> nth_error Rv p = Some b -> rokc a b;
  ag_relay : forall p e s a b, nth_error W p = Some (e, Some s) -> nth_error Rv s = Some a -> nth_error Wv p = Some b -> rfwdc a b }.

Lemma len_wpl : length wpl = length W. Proof. unfold evs. rewrite !length_map. reflexivity. Qed.
Lemma ev_connwf (oo : @iobs qview) l c X Y ww : Seq (map ev_at l) -> iw oo = Some ww ->
  (forall p e r sp v, nth_error l p = Some e -> nth_error X p = Some r -> nth_error (ir oo) (ev_no e) = Some (sp, v) -> magree (rmeth r) (qm v)) ->
  (forall p e r sp v, nth_error l p = Some e -> nth_error Y p = Some r -> nth_error ww (ev_no e) = Some (sp, v) -> magree (rmeth r) (qm v)) ->
  ConnWF qm rmeth (obs_ev oo l c) (views_of (map ev_at l) c X Y).
Proof.
  intros Sq Ew M1 M2. split; [|split; [|split; [|split; [|split]]]].
  - intros s a b Ia Ib. destruct (in_views _ _ _ _ Ia) as (i & E & F). pose proof (at_written _ c X Y Sq s b i Ib E). congruence.
  - intros s a b Ia Ib. destruct (in_views _ _ _ _ Ia) as (i & E & F). pose proof (at_read _ c X Y Sq s b i Ib (cut_nth _ _ _ _ E)). congruence.
  - intros s r I. destruct (in_views _ _ _ _ I) as (i & E & _). rewrite nth_error_map in E. destruct (nth_error l i) as [x|] eqn:Ex; [|discriminate E]. injection E as <-. exists (Some (ev_no x)). exact (in_map (fun x => (ev_at x, Some (ev_no x))) _ _ (nth_error_In _ _ Ex)).
  - intros s r I. destruct (in_views _ _ _ _ I) as (i & E & _). rewrite firstn_map, nth_error_map in E. destruct (nth_error (firstn c l) i) as [x|] eqn:Ex; [|discriminate E]. injection E as <-. exists (ev_no x). exact (in_map (fun x => (ev_no x, ev_at x)) _ _ (nth_error_In _ _ Ex)).
  - intros s j r sp v I N Iv. cbn [obs_ev ig ir] in *. unfold ig_ev in I. apply in_map_iff in I as (x & Q & I). injection Q as <- <-. apply In_nth_error in I as (p & Ep). exact (M1 p x r sp v Ep (at_written _ c X Y Sq _ r p Iv (map_nth_error ev_at _ _ Ep)) N).
  - intros i s r w sp v I E N Iv. cbn [obs_ev ic iw] in *. rewrite Ew in E. injection E as <-. unfold ic_ev in I. apply in_map_iff in I as (x & Q & I). injection Q as <- <-. apply In_nth_error in I as (p & Ep). rewrite nth_error_firstn in Ep. destruct (p <? c); [|discriminate Ep].
    exact (M2 p x r sp v Ep (at_read _ c X Y Sq _ r p Iv (map_nth_error ev_at _ _ Ep)) N).
Qed.
Lemma last_ev (oo : @iobs qview) l c s : Seq (map ev_at l) -> forall p, nth_error (map ev_at l) p = Some s -> (last_resp (obs_ev oo l c) = Some s <-> S p = length l).
Proof.
  intros Sq p E. unfold last_resp. cbn [obs_ev ig]. destruct l as [|x0 l0] using rev_ind; [destruct p; discriminate E|]. clear IHl0. unfold ig_ev. rewrite map_app, rev_app_distr. cbn [map rev app]. rewrite length_app. cbn [length].
  assert (La : nth_error (map ev_at (l0 ++ [x0])) (length l0) = Some (ev_at x0)) by (rewrite map_app, <- (length_map ev_at l0); apply nth_new). split.
  - intros Q. injection Q as Q. rewrite <- Q in E. pose proof (seq_nth _ _ _ _ Sq E La). lia.
  - intros Q. assert (p = length l0) as -> by lia. congruence.
Qed.
Lemma ev_end (oo : @iobs qview) l c X Y b : Seq (map ev_at l) -> length X = length l -> (forall p r b', nth_error X p = Some r -> rclose r = Some b' -> (b' = true <-> b = true /\ S p = length l)) -> EndWF rclose (obs_ev oo l c) (fst (views_of (map ev_at l) c X Y)) b.
Proof.
  intros Sq Lx H s a r b' I Iv Eb. destruct (in_views _ _ _ _ Iv) as (p & Ep & Er). rewrite (last_ev oo l c s Sq p Ep). exact (H p r b' Er Eb).
Qed.
Lemma none_ev (oo : @iobs qview) l c s : ~ In (s, None) (ig (obs_ev oo l c)).
Proof. cbn. unfold ig_ev. intros I. apply in_map_iff in I as (x & Q & _). discriminate Q. Qed.

Hypothesis Vw : Viewed.
Theorem ev_wf : IpOK o -> IpOK u -> HCCv1.WF obs5.
Proof using All.
  intros Io Iu. destruct Vw as [(Lw & Lc & Lu & Lr) Mw Mc Mu Mr Ew Eu' Vc]. pose proof (ev_wf4 qok qok HCCv1.fwd1 o u fqs who U cu W cd st Sh wo wu Eo Eu Bo Bu So Su Fq Pr Wo Wu F1 F2) as W4.
  split; [split; [split; [exact W4|split; [intros [|[|c']] x s1 s2 []|intros x s1 s2 []]]|]|].
  - split; [cbn; lia|]. split; [|split; [split|split; [|exact Iu]]].
    + intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. split; [exact (ev_connwf o (evs W) cd Wv Cv wo So Eo Mw Mc)|].
      apply (ev_end o (evs W) cd Wv Cv b1 So); unfold evs; rewrite length_map; [exact Lw|exact Ew].
    + exact (ev_connwf u U cu Uv Rv wu Su Eu Mu Mr).
    + exact (ev_end u U cu Uv Rv b2 Su Lu Eu').
    + intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. exact Io.
  - split; [|split].
    + intros [|[|c']] s s' r [].
    + intros s s' r [].
    + intros k n s sp r I Es Iv. cbn [obs5 hx h5 h4 hop_ev R4.ust uvw] in *. apply st_in in I as (m & x & Ex & Est & Nx & Pn). change (nth_error (R4.uinst (hop_ev o u fqs U cu W cd st) k) n = Some sp) in Es. rewrite uinst_ev in Es.
      destruct (proj2 (group_places R k) _ _ Pn) as (x' & Ex' & _ & Ps). rewrite Ex in Ex'. injection Ex' as <-. rewrite Es in Ps. injection Ps as ->.
      rewrite nth_error_firstn in Ex. destruct (m <? cu); [|discriminate Ex]. exact (Vc m r s (at_read _ cu Uv Rv Su _ r m Iv (map_nth_error ev_at _ _ Ex)) Est).
Qed.
Theorem ev_consistent : HCCI qok o -> HCCI qok u -> Agreeing ->
  (forall i k sp sp' v v', In ((0, i), k) fqs -> nth_error wo i = Some (sp, v) -> nth_error wu k = Some (sp', v') -> HCCv1.fwd1 v v' /\ ~ ~ qfwd v v') -> HCCv1.Consistent obs5.
Proof using All.
  intros H1 H2 [Ac Au Ar] Fw. pose proof (ev_cons4 qok qok HCCv1.fwd1 o u fqs who U cu W cd st Sh wo wu Eo Eu Bo Bu So Su Fq Pr Wo Wu F1 F2 H1 H2 (fun i k sp sp' v v' I E E' => proj1 (Fw i k sp sp' v v' I E E'))) as C4.
  split; [split; [|split; [|split]]|].
  - destruct C4 as (A & B & C & D & E & F & G & H & I & J). split; [intros c o' xs N; left; exact (A c o' xs N)|]. split; [left; exact B|]. repeat (split; [assumption|]). intros a m k n sp v N Q. left. exact (J a m k n sp v N Q).
  - intros [|[|c']] s a b Ia Ib; [|destruct Ia|destruct Ia]. destruct (in_views _ _ _ _ Ia) as (p & Ep & Er). exact (Ac p a b Er (at_read _ cd Wv Cv So s b p Ib Ep)).
  - intros s a b Ia Ib. destruct (in_views _ _ _ _ Ia) as (p & Ep & Er). exact (Au p a b Er (at_read _ cu Uv Rv Su s b p Ib Ep)).
  - intros a m k n s s' ra rb I Es Es' Ia Ib. cbn [obs5 hx h5 h4 hop_ev R4.fr uvw] in I, Ia. apply fr_in in I as (p & q & e & r & Ep & Eq & -> & -> & Pm & Pn). cbn [fst snd] in *.
    change (nth_error (R4.uinst (hop_ev o u fqs U cu W cd st) (ev_no r)) n = Some s) in Es. change (nth_error (R4.cinst (hop_ev o u fqs U cu W cd st) 0 (ev_no e)) m = Some s') in Es'. rewrite uinst_ev in Es. rewrite cinst_ev in Es'.
    destruct (proj2 (group_places R (ev_no r)) _ _ Pn) as (x & Ex & _ & Ps). rewrite Eq in Ex. injection Ex as <-. rewrite Es in Ps. injection Ps as ->.
    destruct (proj2 (group_places (evs W) (ev_no e)) _ _ Pm) as (y & Ey & _ & Pt). rewrite (proj2 (evs_nth W p e) (ex_intro _ _ Ep)) in Ey. injection Ey as <-. rewrite Es' in Pt. injection Pt as ->.
    rewrite nth_error_firstn in Eq. destruct (q <? cu); [|discriminate Eq].
    exact (Ar p e q ra rb Ep (at_read _ cu Uv Rv Su _ ra q Ia (map_nth_error ev_at _ _ Eq)) (at_written _ cd Wv Cv So _ rb p Ib (map_nth_error ev_at _ _ (proj2 (evs_nth W p e) (ex_intro _ _ Ep))))).
  - intros c i k v v' I E E'. split; [|intros []]. intros N. exfalso. cbn [obs5 hx h5 h4 hop_ev R4.fq] in I. destruct (F1 _ _ I) as (Ec & _). cbn [fst] in Ec. subst c.
    unfold R4.cval in E. unfold R4.pval in E'. cbn in E, E'. unfold RHop3.wof in E, E'. cbn in E, E'. rewrite Eo in E. rewrite Eu in E'.
    destruct (nth_error wo i) as [(sp, v0)|] eqn:Ei; [|discriminate E]. destruct (nth_error wu k) as [(sp', v0')|] eqn:Ek; [|discriminate E']. injection E as <-. injection E' as <-. exact (proj2 (Fw i k sp sp' _ _ I Ei Ek) N).
Qed.
Theorem ev_complete : R4.Views qfull o -> R4.Views qfull u -> length st = length R -> Forall rfullc Wv -> Forall rfullc Cv -> Forall rfullc Uv -> Forall rfullc Rv -> HCCv1.Complete obs5.
Proof using All.
  intros V1 V2 Ls Aw Ac Au Ar. destruct Vw as [(Lw & Lc & Lu & Lr) _ _ _ _ _ _ _].
  assert (Fl : forall (oo : @iobs qview) l c X Y, length X = length l -> length Y = length (firstn c l) -> Forall rfullc X -> Forall rfullc Y -> ConnFull rfullc (obs_ev oo l c) (views_of (map ev_at l) c X Y)).
  { intros oo l c X Y L1 L2 A B. rewrite Forall_forall in A, B. split; [|split].
    - intros s j I. cbn in I. unfold ig_ev in I. apply in_map_iff in I as (x & Q & I). injection Q as <- _. apply In_nth_error in I as (p & Ep). destruct (views_in (map ev_at l) X p (ev_at x) ltac:(rewrite length_map; exact L1) (map_nth_error ev_at _ _ Ep)) as (r & E & Iv). exists r. split; [exact Iv|exact (A r (nth_error_In _ _ E))].
    - intros s I. destruct (none_ev oo l c s I).
    - intros i s I. cbn in I. unfold ic_ev in I. apply in_map_iff in I as (x & Q & I). injection Q as _ <-. apply In_nth_error in I as (p & Ep). destruct (views_in (firstn c (map ev_at l)) Y p (ev_at x) ltac:(rewrite firstn_map, length_map; exact L2) ltac:(rewrite firstn_map; exact (map_nth_error ev_at _ _ Ep))) as (r & E & Iv). exists r. split; [exact Iv|exact (B r (nth_error_In _ _ E))]. }
  assert (N0 : forall c o' xs s, nth_error (R4.cs (hop_ev o u fqs U cu W cd st)) c = Some (o', xs) -> ~ In (s, None) (ig o')) by (intros [|c'] o' xs s N; [|destruct c'; discriminate N]; cbn in N; injection N as <- _; apply none_ev).
  split; [split; [split; [|split; [|split; [|split]]]|split]|split].
  - split; [|split; [eexists; exact Eu|split; [exact V2|split; [reflexivity|split; [reflexivity|]]]]].
    + intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. split; [eexists; exact Eo|exact V1].
    + intros a m k n n' I L. right. cbn [obs5 h5 h4] in *. rewrite uinst_ev, (proj1 (group_places _ _)) in L. destruct (nth_some _ _ L) as (q & Eq). pose proof (nth_error_In _ _ Eq) as Iq. apply idx_in in Iq as (x & Ex & Nx).
      destruct (nth_some st q ltac:(rewrite Ls; exact (nth_lt _ _ _ Ex))) as (s & Es). exists s. apply st_in. exists q, x. auto.
  - intros c o' xs s N I. destruct (N0 c o' xs s N I).
  - intros s I. destruct (none_ev u U cu s I).
  - intros c o' xs c1 i s N (_ & (g & Eg) & _). exfalso. apply (N0 c o' xs s N). rewrite Eg. apply in_or_app. right. left. reflexivity.
  - intros c1 i s (_ & (g & Eg) & _). exfalso. apply (none_ev u U cu s). change (ig (obs_ev u U cu) = g ++ [(s, None)]) in Eg. rewrite Eg. apply in_or_app. right. left. reflexivity.
  - intros [|c'] o' xs N; [|destruct c'; discriminate N]. cbn in N. injection N as <- <-. apply (Fl o (evs W) cd Wv Cv); unfold evs; [rewrite length_map; exact Lw|rewrite firstn_map, length_map; exact Lc|exact Aw|exact Ac].
  - exact (Fl u U cu Uv Rv Lu Lr Au Ar).
  - intros c o' xs s N I. destruct (N0 c o' xs s N I).
  - intros s I. destruct (none_ev u U cu s I).
Qed.
End VIEWS.
