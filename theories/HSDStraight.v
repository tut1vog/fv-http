(** * HSD-III-B part 2, B15–B16: on S₂ ∧ H₁, the client throws nothing away

    [TRNumber.Straight_] says that no [XcExtra] event drops octets: when
    the client waits on no request and reads, nothing is left in its
    input.  It was a premise of every result that used it; here it is
    proved of the runs of S₂ whose framing H₁ fixes.

    - [gens_sent]: under S₂ ([HSDInterp.ServerIdled]) every response the
      server gives belongs to a request the client has sent.  An answer is
      for an entry; an entry past the client's requests is an idle one
      ([HSRefuse.conn_log_extra]), which S₂ leaves unanswered and which no
      change of protocol can answer ([idle_no_tunnel]); an early response
      is for a request whose header the server has read
      ([bodying_sent]).
    - [after_count]: where the ends agree, a response put at or after the
      place the client has read to has a number no smaller than the
      client's count.
    - [extra_none]: so, with nothing awaited, the client has read all that
      came.  [s2_straight]: by induction on the run, with [Ends_] of each
      prefix from [HSDEndsH.ends_h].
    - [h1_straight], [h1_s2_ends]: with [HSDH1Frame.h1_framings], H₁ and
      S₂ give [Straight_] and [Ends_] on every run of HF.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets QARead QAKeep QABound TRHop TRNumber TRFound HSRefuse HSDInterp HSDH1 HSDEndsH HSDH1Frame.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma ser_prefix t e : ServerIdled (t ++ [e]) -> ServerIdled t.
Proof.
  intros S n x N. assert (L : n < len t) by (apply nth_error_Some; congruence).
  pose proof (S n x ltac:(rewrite nth_error_app1 by exact L; exact N)) as H. rewrite firstn_snoc_lt in H by lia. exact H.
Qed.
Lemma ser_last t e : ServerIdled (t ++ [e]) -> ~ Answers_idle t e.
Proof. intros S. pose proof (S (len t) e ltac:(rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)) as H. rewrite firstn_snoc_len in H. exact H. Qed.

(** A 408 changes no protocol. *)
Lemma idle_no_tunnel m r w dd : Wrote m false [r] w dd CTunnel -> rsp_status r = 408 -> False.
Proof.
  intros W E. inversion W; subst.
  all: try match goal with H : Wrote _ _ [] _ _ _ |- _ => inversion H end.
  match goal with U : RspOctets _ _ _ _ CTunnel |- _ => pose proof (tunnel_status _ _ _ _ _ _ (proj2 (U false) [])) as T end.
  rewrite E in T. unfold tunnel in T. rewrite andb_false_r in T. vm_compute in T. discriminate T.
Qed.
(** A header section the server has read is that of a request sent. *)
Lemma bodying_sent c d k s q : JRun c d jfresh (k, s) -> s_mode s = Bodying q -> len (s_log s) < len (c_sent k).
Proof.
  intros R M. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _). pose proof (server_log _ _ R2) as Q. rewrite M in Q.
  destruct (sequence_head _ _ _ _ _ _ _ _ _ _ Q (client_texts _ _ R1) (eq_trans (f_equal (fun x => x ++ c_left k) B) (eq_sym (app_assoc _ _ _)))) as (q' & N & _).
  apply nth_error_Some. congruence.
Qed.

(** ** Every response is for a request sent *)
Theorem gens_sent c d t b : XRun c d t b -> ServerIdled t -> forall g, In g (gens t) -> ri_group g < len (c_sent (fst b)).
Proof.
  induction 1 as [|t [k s] e b' X IH S]; intros Si g I; [destruct I|].
  pose proof (ser_prefix _ _ Si) as Si0. pose proof (ser_last _ _ Si) as Nl. pose proof (xrun_jrun _ _ _ _ X) as J. pose proof (xrun_state _ _ _ _ X) as Eb.
  destruct S as (O & -> & Fa). change (fst (xapply e (k, s))) with (kapply e k).
  assert (Mono : len (c_sent k) <= len (c_sent (kapply e k))) by (destruct e; cbn [kapply with_mode c_sent]; rewrite ?length_app; lia).
  unfold gens in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [specialize (IH Si0 g I); cbn [fst] in IH; lia|]. cbn [flat_map] in I. rewrite app_nil_r in I.
  destruct e; cbn [ev_gens] in I; try (destruct I; fail); cbn [kapply]; cbn [xfacts fst snd] in Fa.
  - destruct Fa as (_ & Ei & Eg & en & Ne & _). rewrite Eg in I. apply insts_in in I as (Gi & _). rewrite Gi.
    destruct en as [q|st m|m]; [exact (conn_asked _ _ _ _ _ _ J Ne eq_refl)|exact (conn_asked _ _ _ _ _ _ J Ne eq_refl)|].
    exfalso. apply Nl. exists i, gs, cl, m. split; [reflexivity|]. rewrite <- Eb. exact Ne.
  - destruct Fa as (_ & Ei & Eg & en & Ne & _). rewrite Eg in I. apply insts_in in I as (Gi & _). rewrite Gi.
    destruct en as [q|st m|m]; [exact (conn_asked _ _ _ _ _ _ J Ne eq_refl)|exact (conn_asked _ _ _ _ _ _ J Ne eq_refl)|exfalso].
    unfold Occurs in O. cbn [server_ev fst snd SOccurs] in O. destruct O as ((_ & _ & a & Na & _ & Rp & _) & _). rewrite <- Ei, Ne in Na. injection Na as <-.
    destruct Rp as (r & dd & _ & St & W). exact (idle_no_tunnel _ _ _ _ W St).
  - destruct I as [<-|[]]. destruct Fa as (_ & Gg & Ed & _ & _ & q & M & _). rewrite Gg, Ed. exact (bodying_sent _ _ _ _ _ J M).
Qed.

(** ** What comes after what the client has read *)
Lemma row_le a l z : Row a l z -> a <= z.
Proof. revert a. induction l as [|[[[[i a'] z'] f] s] l IH]; intros a; cbn [Row]; [lia|]. intros (-> & L & R). specialize (IH _ R). lia. Qed.
Lemma after_count F : forall G p n m m' z, Row p F z -> Tiles p (map IRsp (map (fun x => fst (fst x)) G)) -> (forall x, In x G -> ri_text (fst (fst x)) <> []) -> Counts n (map fnum F) m -> Counts n (map gnum G) m' ->
  (forall g l s i a z f s', In (g, l, s) G -> In (i, a, z, f, s') F -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g = a /\ l = f) ->
  forall g l s, In (g, l, s) G -> z <= ri_at g -> m <= ri_group g.
Proof.
  induction F as [|[[[[i0 a0] z0] f0] s0] F IH]; intros G p n m m' z R T Ne Cf Cg Al g l s Ig Lz.
  - cbn [Row] in R. cbn [map Counts] in Cf. subst. destruct (counts_up _ _ _ Cg) as (_ & H). exact (proj1 (H _ _ (in_map gnum _ _ Ig))).
  - destruct G as [|[[g0 l0] s1] G]; [destruct Ig|].
    destruct R as (-> & L0 & R). destruct T as [T1 T2]. cbn [mi_at fst] in T1. change (mi_end (IRsp (fst (fst (g0, l0, s1))))) with (stop g0) in T2. pose proof (Ne _ (or_introl eq_refl)) as N0. cbn [fst] in N0. assert (Lg : ri_at g0 < stop g0) by (unfold stop; destruct (ri_text g0); [now destruct N0|cbn; lia]).
    destruct (Al g0 l0 s1 i0 p z0 f0 s0 (or_introl eq_refl) (or_introl eq_refl) ltac:(lia)) as (_ & ->). destruct Cf as [-> Cf], Cg as [Eg Cg]. cbn [fst] in Eg.
    pose proof (row_le _ _ _ R) as Lr.
    destruct Ig as [[= <- <- <-]|Ig]; [lia|].
    destruct F as [|[[[[i1 a1] z2] f1] s2] F].
    + cbn [map Counts] in Cf. rewrite <- Cf. destruct (counts_up _ _ _ Cg) as (_ & H). exact (proj1 (H _ _ (in_map gnum _ _ Ig))).
    + assert (E1 : stop g0 = z0).
      { destruct (Nat.lt_trichotomy (stop g0) z0) as [Q|[Q|Q]]; [|exact Q|].
        - exfalso. destruct G as [|[[g1 l1] s3] G]; [destruct Ig|]. destruct T2 as [T2 _]. cbn [mi_at map fst] in T2. pose proof (Ne _ (or_intror (or_introl eq_refl))) as N1. cbn [fst] in N1. assert (L1 : ri_at g1 < stop g1) by (unfold stop; destruct (ri_text g1); [now destruct N1|cbn; lia]).
          destruct (Al g1 l1 s3 _ p z0 _ _ (or_intror (or_introl eq_refl)) (or_introl eq_refl) ltac:(lia)) as (E & _). lia.
        - exfalso. destruct R as (-> & L1 & _).
          destruct (Al g0 _ s1 i1 z0 z2 f1 s2 (or_introl eq_refl) (or_intror (or_introl eq_refl)) ltac:(lia)) as (E & _). lia. }
      rewrite E1 in T2. exact (IH G z0 _ _ _ _ R T2 (fun x I => Ne x (or_intror I)) Cf Cg (fun g l s i a z f s' I J => Al g l s i a z f s' (or_intror I) (or_intror J)) g l s Ig Lz).
Qed.

(** ** Nothing to throw away *)
Theorem extra_none c d t k s : XRun c d t (k, s) -> ServerIdled t -> Straight_ t -> Ends_ t -> c_wait k = [] -> len (c_all k) <= kpos k.
Proof.
  intros X Si St En W. destruct (Nat.le_gt_cases (len (c_all k)) (kpos k)) as [L|L]; [exact L|exfalso].
  pose proof (proj2 (run_std c d _ _) X) as Rs. pose proof (solid_std d) as So.
  assert (Lw : kpos k < wrote_ t).
  { pose proof (state_outs _ _ _ ToClient _ _ Rs) as Eo. cbn [s_side snd] in Eo. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X)) as (_ & _ & _ & (b0 & B)). unfold wrote_. rewrite <- Eo, B, length_app. lia. }
  destruct (next_start _ _ _ _ _ So Rs St En Lw) as (g & l & s0 & Ig & Ea). cbn [fst] in Ea.
  destruct (client_counts _ _ _ _ _ Rs) as [Cf Rw]. destruct (gens_lie _ _ _ So _ _ Rs) as [T _]. rewrite <- gives_gens in T.
  assert (Ne : forall x, In x (gives_ t) -> ri_text (fst (fst x)) <> []) by (intros [[g' l'] s'] I; exact (gens_text _ _ _ _ _ _ Rs (gives_in _ _ _ _ I))).
  assert (Al : forall g l s i a z f s', In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g = a /\ l = f)
    by (intros g' l' s' i a z f w I J M; destruct (En _ _ _ _ _ _ _ _ I J M) as (E1 & E2 & _); exact (conj E1 E2)).
  pose proof (after_count _ _ _ _ _ _ _ (Rw St) T Ne Cf (server_counts _ _ _ _ _ Rs) Al g l s0 Ig ltac:(cbn [fst]; lia)) as Ge.
  pose proof (gens_sent _ _ _ _ X Si g (gives_in _ _ _ _ Ig)) as Lt. cbn [fst] in Ge, Lt. unfold c_owner in Ge. rewrite W in Ge. cbn [List.length] in Ge. lia.
Qed.

Theorem s2_straight c d t b : XRun c d t b -> FramingsH t (fst b) (snd b) -> ServerIdled t -> Straight_ t.
Proof.
  induction 1 as [|t b e b' X IH S]; intros F Si; [reflexivity|].
  pose proof (ser_prefix _ _ Si) as Si0. pose proof (framings_front c d t [e] b b' X (XR_step _ _ _ _ _ _ X S) F) as F0.
  pose proof (IH F0 Si0) as St. pose proof (ends_h c d _ _ X F0 St) as En.
  unfold Straight_ in *. rewrite forallb_app, St. cbn [forallb andb]. rewrite andb_true_r.
  destruct e; try reflexivity. destruct b as [k s]. destruct S as (_ & _ & Fa). cbn [xfacts fst] in Fa. destruct Fa as (-> & -> & W).
  cbn [no_extra_]. apply Nat.leb_le. exact (extra_none _ _ _ _ _ X Si0 St En W).
Qed.

(** ** With H₁ *)
Corollary h1_straight c d t b : XRun c d t b -> H1 t -> ServerIdled t -> Straight_ t.
Proof. intros X H Si. destruct b as [k s]. exact (s2_straight _ _ _ _ X (h1_framings _ _ _ _ _ X H) Si). Qed.
Corollary h1_s2_ends c d t b : XRun c d t b -> H1 t -> ServerIdled t -> Straight_ t /\ Ends_ t.
Proof. intros X H Si. pose proof (h1_straight _ _ _ _ X H Si) as St. split; [exact St|exact (h1_ends _ _ _ _ X H St)]. Qed.
