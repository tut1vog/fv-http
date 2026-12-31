(** * FS-S10-A: where a response of HTTP/1.1 ends, for a desync

    [TRDesync.H_reply] says of a response that ends itself that it was put
    out to the end of the text *made*, written or not.  Here the three
    things that one deed says at once are kept apart.  This is a study: the
    frozen SD 2.0 and SD 2.1 are not changed, and nothing here replaces
    them.

    - what was made: [TRDesync.H_reply], as it is;
    - how far it was sent: [F_sent];
    - the end in force: [F_full], when all is written; and once the server
      has shut, what is written is a whole response ([F_whole]) or one
      given up ([F_cut]).  Who says which is a parameter, a [judge].

    [effective J E t] is the deeds [E] of [t] with the responses put so.

    - [frozen_split]: with any judge, the frozen desync is the one by the
      ends in force, or [Edge]: the client ends the response exactly where
      the server has stopped writing, short of the text made.  So [Edge] is
      all that can be lost; [safe_kept]: nothing that was safe is not;
    - [finished_same]: where every such response is written to its end the
      two are the same;
    - [edge_grows]: an [Edge] is a desync as soon as one more octet is
      written; [edge_cut]: and once the server has shut, if the response
      was given up;
    - [unsent_silent]: after the shut nothing of the rest is ever written,
      and no response the client ends goes past what was written;
    - [by_request]: the judge that takes the method of the request the
      response stands for; [effective_stays]: with it, what is a desync
      stays one.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSafe TRCommon TRSettled TRHop TRDesync.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The deeds *)
(** Of a response the server no longer writes: what is written is whole;
    what is written is not. *)
Record judge := Judge { Is_whole : list xev -> rinst -> Prop; Is_cut : list xev -> rinst -> Prop }.
Definition put_rsp (d : deed bool) : bool := match d with Put false _ _ _ => true | _ => false end.
Inductive effective (J : judge) (E : deed bool -> Prop) (t : list xev) : deed bool -> Prop :=
| F_rest d : put_rsp d = false -> E d -> effective J E t d
| F_sent g l s : In (g, l, s) (gives_ t) -> effective J E t (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_)
| F_full g l s : In (g, l, s) (gives_ t) -> Framed g -> stop g <= wrote_ t -> effective J E t (Put false (ri_at g) (stop g) Over)
| F_shut g l s : In (g, l, s) (gives_ t) -> ~ Framed g -> In XsShut t -> effective J E t (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Over)
| F_whole g l s : In (g, l, s) (gives_ t) -> Framed g -> In XsShut t -> ri_at g < wrote_ t < stop g -> Is_whole J t g -> effective J E t (Put false (ri_at g) (wrote_ t) Over)
| F_cut g l s : In (g, l, s) (gives_ t) -> Framed g -> In XsShut t -> ri_at g < wrote_ t < stop g -> Is_cut J t g -> effective J E t (Put false (ri_at g) (wrote_ t) Cut).

(** The deeds [E] are those of [deeds1] on the line of the responses. *)
Definition Same_line (t : list xev) (E : deed bool -> Prop) : Prop :=
  (forall a z e, E (Put false a z e) <-> deeds1 t (Put false a z e)) /\ (forall a z v, E (Got false a z v) <-> deeds1 t (Got false a z v)) /\
  (forall p n, E (Used (false, p) n) -> deeds1 t (Used (false, p) n)).
Lemma same_line1 t : Same_line t (deeds1 t).
Proof. split; [reflexivity|split; [reflexivity|auto]]. Qed.
(** The client reads nothing that was not written. *)
Definition Within_sent (t : list xev) : Prop := forall i a z f s, In (i, a, z, f, s) (files_ t) -> z <= wrote_ t.
(** The client ends the response where the server has stopped, and more of
    it was made. *)
Definition Edge (t : list xev) : Prop := exists g l s i f s', In (g, l, s) (gives_ t) /\ Framed g /\ In (i, ri_at g, wrote_ t, f, s') (files_ t) /\ ri_at g < wrote_ t < stop g.

Section Split.
Variables (J : judge) (t : list xev) (E : deed bool -> Prop).
Hypothesis Li : Same_line t E.
Hypothesis W : Within_sent t.
Local Abbreviation F := (effective J E t).
Lemma got_rsp a z v : E (Got false a z v) -> v = true /\ a < z <= wrote_ t /\ exists i f s, In (i, a, z, f, s) (files_ t).
Proof. intros G. apply (proj1 (proj2 Li)) in G. inversion G as [| | | | | | | | |i a0 z0 f s I L| |]; subst. split; [reflexivity|]. split; [split; [exact L|exact (W _ _ _ _ _ I)]|eauto]. Qed.
Lemma used_rsp p n : E (Used (false, p) n) -> p < wrote_ t.
Proof. intros G. apply (proj2 (proj2 Li)) in G. inversion G as [| | | | | | | | | |i a z f s p0 I L|]; subst. pose proof (W _ _ _ _ _ I). lia. Qed.
(** Whatever was put is put to as far as it was sent. *)
Lemma put_sent a z e : E (Put false a z e) -> exists g l s, In (g, l, s) (gives_ t) /\ ri_at g = a /\ e <> Cut /\ F (Put false a (Nat.min (stop g) (wrote_ t)) Open_) /\ (z = Nat.min (stop g) (wrote_ t) /\ F (Put false a z e) \/ Framed g /\ z = stop g /\ e = Over).
Proof.
  intros P. apply (proj1 Li) in P. inversion P as [| | |g l s I Fr|g l s I|g l s I N S| | | | | |]; subst; exists g, l, s; (split; [exact I|]); (split; [reflexivity|]); (split; [discriminate|]); (split; [exact (F_sent _ _ _ _ _ _ I)|]).
  - right. auto.
  - left. split; [reflexivity|exact (F_sent _ _ _ _ _ _ I)].
  - left. split; [reflexivity|exact (F_shut _ _ _ _ _ _ I N S)].
Qed.
Lemma rest d : E d -> put_rsp d = false -> F d. Proof. intros H N. now apply F_rest. Qed.
Lemma split_there : Desync E -> Desync F \/ Edge t.
Proof.
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct l;
      try (left; left; pose proof (rest _ P eq_refl) as P1; pose proof (rest _ G eq_refl) as G1; first [solve [eapply DM_inside; eassumption]|solve [eapply DM_across; eassumption]|solve [eapply DM_short; eassumption]|solve [eapply DM_long; eassumption]|solve [eapply DM_cut; eassumption]]);
      destruct (got_rsp _ _ _ G) as (_ & Lz & i & f & s' & K); destruct (put_sent _ _ _ P) as (g & l & s & I & <- & Ne & S & Q); pose proof (rest _ G eq_refl) as G'.
    + left. left. refine (DM_inside _ _ _ _ _ _ _ _ S G' _). destruct Q as [[-> _]|(_ & -> & _)]; lia.
    + left. left. refine (DM_across _ _ _ _ _ _ _ _ S G' M1 _). destruct Q as [[-> _]|(_ & -> & _)]; lia.
    + destruct Q as [[-> Q]|(Fr & -> & _)]; [left; left; exact (DM_short _ _ _ _ _ _ Q G' M)|]. destruct (Nat.lt_ge_cases z' (wrote_ t)) as [X|X].
      * left. left. refine (DM_short _ _ _ _ _ _ S G' _). lia.
      * right. replace z' with (wrote_ t) in K by lia. exists g, l, s, i, f, s'. split; [exact I|]. split; [exact Fr|]. split; [exact K|lia].
    + left. left. destruct Q as [[-> Q]|(Fr & -> & _)]; [exact (DM_long _ _ _ _ _ _ Q G' M)|]. refine (DM_long _ _ _ _ _ _ (F_full _ _ _ _ _ _ I Fr _) G' M). lia.
    + now destruct Ne.
  - left. right. left. destruct D as (l & a & z & e & p & q & n & n' & P & L & M & A & U & N). pose proof (rest _ M eq_refl) as M'. pose proof (rest _ A eq_refl) as A'. pose proof (rest _ U eq_refl) as U'. destruct l.
    + exists true, a, z, e, p, q, n, n'. pose proof (rest _ P eq_refl). auto 8.
    + destruct (put_sent _ _ _ P) as (g & l & s & I & <- & _ & S & Q). pose proof (used_rsp _ _ U). eexists false, _, _, _, p, q, n, n'. split; [exact S|]. split; [destruct Q as [[-> _]|(_ & -> & _)]; lia|auto].
  - left. right. right. left. destruct D as [m q n n' M A U N|l a z e p n P L M U|m r q q' q0 P M B N|m r q q' P M B|m r q P M].
    + eapply DA_other; try exact N; (apply rest; [eauto|reflexivity]).
    + pose proof (rest _ M eq_refl) as M'. pose proof (rest _ U eq_refl) as U'. destruct l; [exact (DA_none _ _ _ _ _ _ _ (rest _ P eq_refl) L M' U')|].
      destruct (put_sent _ _ _ P) as (g & l & s & I & <- & _ & S & Q). pose proof (used_rsp _ _ U). refine (DA_none _ _ _ _ _ _ _ S _ M' U'). destruct Q as [[-> _]|(_ & -> & _)]; lia.
    + eapply DA_passed; try exact N; (apply rest; [eauto|reflexivity]).
    + eapply DA_own; (apply rest; [eauto|reflexivity]).
    + eapply DA_passed_none; (apply rest; [eauto|reflexivity]).
  - left. right. right. right. destruct D as (m & x & y & A & B & N). exists m, x, y. split; [|split; [|exact N]]; (apply rest; [auto|reflexivity]).
Qed.
Lemma back_rest d : F d -> put_rsp d = false -> E d.
Proof. intros H N. inversion H; subst; first [assumption|discriminate N]. Qed.
(** What is put by the ends in force is put in the frozen deeds as well, but
    for what was given up. *)
Lemma back_put a z e : F (Put false a z e) -> E (Put false a z Open_) /\ (E (Put false a z e) \/ z = wrote_ t /\ exists z0, z < z0 /\ E (Put false a z0 Over)).
Proof.
  intros H. inversion H as [d N G|g l s I|g l s I Fr L|g l s I N S|g l s I Fr S L V|g l s I Fr S L V]; subst; try discriminate; pose proof (proj2 (proj1 Li _ _ _) (H_reply_out t g l s I)) as O.
  - auto.
  - rewrite Nat.min_l in O by exact L. split; [exact O|]. left. apply (proj1 Li). exact (H_reply t g l s I Fr).
  - split; [exact O|]. left. apply (proj1 Li). exact (H_reply_shut t g l s I N S).
  - rewrite Nat.min_r in O by lia. split; [exact O|]. right. split; [reflexivity|]. exists (stop g). split; [lia|]. apply (proj1 Li). exact (H_reply t g l s I Fr).
  - rewrite Nat.min_r in O by lia. split; [exact O|]. right. split; [reflexivity|]. exists (stop g). split; [lia|]. apply (proj1 Li). exact (H_reply t g l s I Fr).
Qed.
Lemma split_back : Desync F -> Desync E.
Proof.
  intros [D|[D|[D|D]]].
  - left. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct l; (apply back_rest in G; [|reflexivity]);
      try ((apply back_rest in P; [|reflexivity]); first [solve [eapply DM_inside; eassumption]|solve [eapply DM_across; eassumption]|solve [eapply DM_short; eassumption]|solve [eapply DM_long; eassumption]|solve [eapply DM_cut; eassumption]]);
      destruct (got_rsp _ _ _ G) as (_ & Lz & _); destruct (back_put _ _ _ P) as [O Q].
    + exact (DM_inside _ _ _ _ _ _ _ _ O G M).
    + exact (DM_across _ _ _ _ _ _ _ _ O G M1 M2).
    + exact (DM_short _ _ _ _ _ _ O G M).
    + destruct Q as [Q|(-> & _)]; [exact (DM_long _ _ _ _ _ _ Q G M)|lia].
    + destruct Q as [Q|(-> & z0 & L & Q)]; [exact (DM_cut _ _ _ _ _ Q G M)|]. refine (DM_short _ _ _ _ _ _ Q G _). lia.
  - right. left. destruct D as (l & a & z & e & p & q & n & n' & P & L & M & A & U & N). (apply back_rest in M; [|reflexivity]; apply back_rest in A; [|reflexivity]; apply back_rest in U; [|reflexivity]).
    destruct l; [apply back_rest in P; [|reflexivity]; exists true, a, z, e, p, q, n, n'; auto 8|destruct (back_put _ _ _ P) as [O _]; exists false, a, z, Open_, p, q, n, n'; auto 8].
  - right. right. left. destruct D as [m q n n' M A U N|l a z e p n P L M U|m r q q' q0 P M B N|m r q q' P M B|m r q P M].
    + (apply back_rest in M; [|reflexivity]; apply back_rest in A; [|reflexivity]; apply back_rest in U; [|reflexivity]). eapply DA_other; eauto.
    + (apply back_rest in M; [|reflexivity]; apply back_rest in U; [|reflexivity]). destruct l; [(apply back_rest in P; [|reflexivity])|destruct (back_put _ _ _ P) as [O _]]; eapply DA_none; eauto.
    + (apply back_rest in P; [|reflexivity]; apply back_rest in M; [|reflexivity]; apply back_rest in B; [|reflexivity]). eapply DA_passed; eauto.
    + (apply back_rest in P; [|reflexivity]; apply back_rest in M; [|reflexivity]; apply back_rest in B; [|reflexivity]). eapply DA_own; eauto.
    + (apply back_rest in P; [|reflexivity]; apply back_rest in M; [|reflexivity]). eapply DA_passed_none; eauto.
  - right. right. right. destruct D as (m & x & y & A & B & N). (apply back_rest in A; [|reflexivity]; apply back_rest in B; [|reflexivity]). exists m, x, y. auto.
Qed.
Lemma edge_frozen : Edge t -> Desync E.
Proof.
  intros (g & l & s & i & f & s' & I & Fr & K & L). left. apply (DM_short _ false (ri_at g) (stop g) Over (wrote_ t)); [apply (proj1 Li); exact (H_reply t g l s I Fr)|apply (proj1 (proj2 Li)); exact (H_read t i _ _ f s' K (proj1 L))|lia].
Qed.
Theorem frozen_split : Desync E <-> Desync F \/ Edge t.
Proof. split; [exact split_there|intros [D|D]; [exact (split_back D)|exact (edge_frozen D)]]. Qed.

(** ** Where every response that ends itself is written to its end *)
Definition Finished : Prop := forall g, In g (gens t) -> Framed g -> stop g <= wrote_ t.
Theorem finished_same : Finished -> (Desync E <-> Desync F).
Proof. intros Fi. rewrite frozen_split. split; [|now left]. intros [D|(g & l & s & i & f & s' & I & Fr & _ & L)]; [exact D|]. pose proof (Fi g (gives_in _ _ _ _ I) Fr). lia. Qed.
(** ** What the judge says of an edge *)
Theorem edge_cut : In XsShut t -> (forall g, In g (gens t) -> ri_at g < wrote_ t < stop g -> Is_cut J t g) -> Edge t -> Desync F.
Proof.
  intros S C (g & l & s & i & f & s' & I & Fr & K & L). left. apply (DM_cut _ false (ri_at g) (wrote_ t) (wrote_ t)); [exact (F_cut _ _ _ _ _ _ I Fr S L (C g (gives_in _ _ _ _ I) L))| |lia].
  apply F_rest; [reflexivity|]. apply (proj1 (proj2 Li)). exact (H_read t i _ _ f s' K (proj1 L)).
Qed.
End Split.
(** While the server may still write, an edge is not lost but put off. *)
Theorem edge_grows J t t' E : Same_line (t ++ t') E -> Edge t -> wrote_ t < wrote_ (t ++ t') -> Desync (effective J E (t ++ t')).
Proof.
  intros Li (g & l & s & i & f & s' & I & Fr & K & L) G. left. apply (DM_short _ false (ri_at g) (Nat.min (stop g) (wrote_ (t ++ t'))) Open_ (wrote_ t)).
  - apply (F_sent _ _ _ g l s). unfold gives_ in *. rewrite flat_map_app. apply in_or_app. now left.
  - apply F_rest; [reflexivity|]. apply (proj1 (proj2 Li)). apply (H_read _ i _ _ f s'); [|exact (proj1 L)]. unfold files_ in *. rewrite flat_map_app. apply in_or_app. now left.
  - lia.
Qed.

(** ** Which method decides *)
Definition Whole_for (m u : bytes) : Prop := exists r k, RspOctets rstrict m u r k.
(** Everything the server stopped at is an end. *)
Definition by_sent : judge := Judge (fun _ _ => True) (fun _ _ => False).
(** What is written is whole for some method. *)
Definition by_any : judge := Judge (fun t g => exists m, Whole_for m (put_of t g)) (fun t g => ~ exists m, Whole_for m (put_of t g)).
(** For the method the server answered. *)
Definition by_server : judge := Judge (fun t g => exists m, Settled t g m /\ Whole_for m (put_of t g)) (fun t g => exists m, Settled t g m /\ ~ Whole_for m (put_of t g)).
(** For the method of the request whose place the response has. *)
Definition by_request : judge := Judge
  (fun t g => exists y, nth_error (begun t) (ri_group g) = Some y /\ Whole_for (req_method (qi_req y)) (put_of t g))
  (fun t g => exists y, nth_error (begun t) (ri_group g) = Some y /\ ~ Whole_for (req_method (qi_req y)) (put_of t g)).

(** ** In a run *)
Section Run_.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Hypothesis So : Solid r.
Local Abbreviation Run := (QARead.Run r cc sc).
Lemma run_within t b : Run t b -> Within_sent t.
Proof. intros R i a z f s I. exact (file_out _ _ _ _ _ _ _ _ _ _ R I). Qed.
Theorem run_split J t b : Run t b -> (Desync (deeds1 t) <-> Desync (effective J (deeds1 t) t) \/ Edge t).
Proof. intros R. exact (frozen_split J _ _ (same_line1 t) (run_within _ _ R)). Qed.
(** What the frozen definition finds free of a desync is so for every judge. *)
Theorem safe_kept J t b : Run t b -> ~ Desync (deeds1 t) -> ~ Desync (effective J (deeds1 t) t) /\ ~ Edge t.
Proof. intros R N. split; intros D; apply N, (run_split J _ _ R); auto. Qed.
Theorem unsent_silent t t' b : Run (t ++ t') b -> In XsShut t -> wrote_ (t ++ t') = wrote_ t /\ forall i a z f s, In (i, a, z, f, s) (files_ (t ++ t')) -> z <= wrote_ t.
Proof. intros R S. pose proof (shut_still _ _ _ _ _ _ R S) as E. split; [exact E|]. intros i a z f s I. rewrite <- E. exact (run_within _ _ R _ _ _ _ _ I). Qed.
Lemma nth_app {A} (l l' : list A) k x : nth_error l k = Some x -> nth_error (l ++ l') k = Some x.
Proof. intros N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Lemma in_flat {A} (f : xev -> list A) t t' x : In x (flat_map f t) -> In x (flat_map f (t ++ t')).
Proof. intros I. rewrite flat_map_app. apply in_or_app. now left. Qed.
Lemma rest_more t t' d : put_rsp d = false -> deeds1 t d -> deeds1 (t ++ t') d.
Proof.
  intros N H. destruct H as [i y Y|i y Y|t1 t2 a n f -> I|g l s I Fr|g l s I|g l s I Fr S|g l s I|g l s a n I K|g l s I K|i a z f s I L|i a z f s p I L|i a z f s I L]; try discriminate N.
  1,2: assert (Y' : nth_error (begun (t ++ t')) i = Some y) by (rewrite begun_app; now apply nth_app); first [exact (H_ask _ _ _ Y')|exact (H_asked _ _ _ Y')].
  - apply (H_take _ t1 (t2 ++ t')); [now rewrite app_assoc|exact I].
  - exact (H_then_s _ _ _ _ (in_flat _ _ _ _ I)).
  - apply (H_made _ _ _ _ _ n (in_flat _ _ _ _ I)). destruct (back_more t t') as (z & ->). now apply nth_app.
  - apply (H_unasked _ _ _ _ (in_flat _ _ _ _ I)). destruct (back_more t t') as (z & ->). now apply nth_app.
  - exact (H_read _ _ _ _ _ _ (in_flat _ _ _ _ I) L).
  - exact (H_used _ _ _ _ _ _ _ (in_flat _ _ _ _ I) L).
  - exact (H_then_c _ _ _ _ _ _ (in_flat _ _ _ _ I) L).
Qed.
Local Abbreviation D_ t := (effective by_request (deeds1 t) t).
Lemma eff_more t t' b d : Run (t ++ t') b -> D_ t d -> D_ (t ++ t') d \/ exists a z z', d = Put false a z Open_ /\ z <= z' /\ D_ (t ++ t') (Put false a z' Open_).
Proof.
  intros R H. pose proof (wrote_more t t') as Mo. destruct H as [d N H|g l s I|g l s I Fr L|g l s I Fr S|g l s I Fr S L V|g l s I Fr S L V].
  - left. apply F_rest; [exact N|]. now apply rest_more.
  - right. exists (ri_at g), (Nat.min (stop g) (wrote_ t)), (Nat.min (stop g) (wrote_ (t ++ t'))). split; [reflexivity|]. split; [lia|]. exact (F_sent _ _ _ _ _ _ (in_flat _ _ _ _ I)).
  - left. refine (F_full _ _ _ _ _ _ (in_flat _ _ _ _ I) Fr _). lia.
  - left. pose proof (shut_still _ _ _ _ _ _ R S) as E. rewrite <- E. exact (F_shut _ _ _ _ _ _ (in_flat _ _ _ _ I) Fr (in_or_app _ _ _ (or_introl S))).
  - left. pose proof (shut_still _ _ _ _ _ _ R S) as E. rewrite <- E in *. refine (F_whole _ _ _ _ _ _ (in_flat _ _ _ _ I) Fr (in_or_app _ _ _ (or_introl S)) L _).
    destruct V as (y & Y & V). exists y. rewrite begun_app. split; [now apply nth_app|]. unfold put_of in *. now rewrite E.
  - left. pose proof (shut_still _ _ _ _ _ _ R S) as E. rewrite <- E in *. refine (F_cut _ _ _ _ _ _ (in_flat _ _ _ _ I) Fr (in_or_app _ _ _ (or_introl S)) L _).
    destruct V as (y & Y & V). exists y. rewrite begun_app. split; [now apply nth_app|]. unfold put_of in *. now rewrite E.
Qed.
Theorem effective_stays t t' b : Run (t ++ t') b -> Desync (D_ t) -> Desync (D_ (t ++ t')).
Proof.
  intros R. assert (Up : forall d, (forall a z, d <> Put false a z Open_) -> D_ t d -> D_ (t ++ t') d).
  { intros d N H. destruct (eff_more _ _ _ _ R H) as [X|(a & z & z' & -> & _)]; [exact X|now destruct (N a z)]. }
  assert (Pu : forall l a z e, D_ t (Put l a z e) -> exists z' , z <= z' /\ D_ (t ++ t') (Put l a z' e)).
  { intros l a z e H. destruct (eff_more _ _ _ _ R H) as [X|(a' & z0 & z' & [= -> -> -> ->] & L & X)]; eauto. }
  intros [D|[D|[D|D]]].
  - left. destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; apply Up in G; try discriminate.
    + destruct (Pu _ _ _ _ P) as (z1 & L & P'). refine (DM_inside _ _ _ _ _ _ _ _ P' G _). lia.
    + destruct (Pu _ _ _ _ P) as (z1 & L & P'). refine (DM_across _ _ _ _ _ _ _ _ P' G M1 _). lia.
    + destruct (Pu _ _ _ _ P) as (z1 & L & P'). refine (DM_short _ _ _ _ _ _ P' G _). lia.
    + apply Up in P; [|discriminate]. exact (DM_long _ _ _ _ _ _ P G M).
    + apply Up in P; [|discriminate]. exact (DM_cut _ _ _ _ _ P G M).
  - right. left. destruct D as (l & a & z & e & p & q & n & n' & P & L & M & A & U & N). apply Up in M, A, U; try discriminate. destruct (Pu _ _ _ _ P) as (z1 & L1 & P'). exists l, a, z1, e, p, q, n, n'. split; [exact P'|]. split; [lia|auto].
  - right. right. left. destruct D as [m q n n' M A U N|l a z e p n P L M U|m r0 q q' q0 P M B N|m r0 q q' P M B|m r0 q P M].
    + apply Up in M, A, U; try discriminate. eapply DA_other; eauto.
    + apply Up in M, U; try discriminate. destruct (Pu _ _ _ _ P) as (z1 & L1 & P'). refine (DA_none _ _ _ _ _ _ _ P' _ M U). lia.
    + apply Up in P, M, B; try discriminate. eapply DA_passed; eauto.
    + apply Up in P, M, B; try discriminate. eapply DA_own; eauto.
    + apply Up in P, M; try discriminate. eapply DA_passed_none; eauto.
  - right. right. right. destruct D as (m & x & y & A & B & N). apply Up in A, B; try discriminate. exists m, x, y. auto.
Qed.
End Run_.
