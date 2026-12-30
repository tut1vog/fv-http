(** * SD-2.1-C (file TRLinkNeed): the five clauses, each needed with the
      source of every octet (SD21-32)

    [TRFiveDomain] shows for SD 2.0 that of the five clauses none follows
    from the others, in one domain: an intermediary between HTTP/1.1 and
    HTTP/1.1, where a server upstream may give any one final response.
    Here is the same domain with the sources: [plain_end] towards the
    client, [free_end] towards the servers.

    - [need_exact]: in all of it the five hold exactly where there is no
      desync;
    - [each_needed_on]: for each of the five there is an execution of it
      that breaks this one and no other, and is a desync.  [Line] and
      [Out_] are broken by the messages, where all sources are right;
      [Answer] and [Stray_] only by the source; [Cross] only by what the
      intermediary took its response from;
    - [none_spared_on]: without any one of them a desync is missed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx HXReply HXPledge HXOrder HXOrderEx QARead QARecv QABound TRHop TRCommon TROrigin TRGate TRCross TRDesync TRPledge TRUnits TRShape TRSpots TRRelay TRLink TRLinkEx TRHistPart TRNeed TRHistRsp TRHistOrder TRFiveDomain TRLinkHist TRLinkFree.
From FvHttp Require TRPassEx TRSurplusEx TRCheck HFSwitchEx TRMade TRHistMade TRRelock TRLinkNine.
Import ListNotations.
Import TRMade1.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** The clauses, of a side *)
Section Clauses.
Context {L X : Type}.
Variable s : side L X.
Hypothesis F : Fair s.
Hypothesis Once : forall x p n n', s_takes s x p n -> s_takes s x p n' -> n = n'.
(** Used for another request than the one it was made for; used, and made
    for none. *)
Definition Wrong_on : Prop := exists x p q j n, s_takes s x p n /\ s_for s x p q /\ s_deeds s (Asked q j) /\ j <> n.
Definition Nothing_on : Prop := exists x p n, s_takes s x p n /\ s_none s x p.
Lemma inl_same (a b : L) : @inl L X a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Lemma parts_hold k : (k = Line \/ k = Out_ -> holds k (s_facts s)) -> (k = Answer -> ~ Wrong_on) -> (k = Stray_ -> ~ Nothing_on) -> holds k (Parts_of s).
Proof.
  intros W A N. destruct k; cbn [holds] in *.
  - pose proof (holds_re inl (s_facts s) Line inl_same ltac:(discriminate) (W (or_introl eq_refl))) as W'. intros c d C D M. pose proof C as C'. pose proof D as D'. apply parts_says in C as [(c0 & -> & C)|(x & p & n & -> & C)], D as [(d0 & -> & D)|(x' & p' & n' & -> & D)].
    + apply W'; [now constructor|now constructor|exact M].
    + destruct M as [M _]. discriminate M.
    + destruct M as [M _]. discriminate M.
    + destruct M as [M1 M2]. cbn in M1, M2. injection M1 as <-. assert (p' = p) as -> by lia. rewrite (Once _ _ _ _ C D). repeat split; cbn; try congruence; try discriminate; lia.
  - intros m q c d x y An C D Ec Ed Sc Sd Wc Wd. apply (parts_answers _ _ _ _ (f_in _ F)) in An as (z & p & q0 & -> & -> & Fo).
    destruct (f_req _ F _ _ _ Fo) as (j & Aj & _ & _ & Uj).
    apply parts_says in C as [(c0 & -> & C)|(x' & p' & n' & -> & C)]; [discriminate Ec|]. injection Ec as -> ->. injection Wc as ->.
    apply parts_says in D as [(d0 & -> & D)|(x' & p' & n0 & -> & D)]; [|discriminate Ed]. unfold place, c_at in Ed. cbn in Ed. injection Ed as E1 E2. cbn in Wd.
    assert (y = j) as -> by (apply (Uj d0 y D); [unfold c_at; rewrite E1, E2; now destruct q0|exact Wd]). destruct (Nat.eq_dec j x) as [E|Ne]; [now symmetry|]. destruct (A eq_refl). exists z, p, q0, j, x. auto.
  - intros m q r _ R. destruct (side_plain _ F _ _ R).
  - intros m c St C Ec _. apply (parts_stray _ _ _ _ (f_in _ F)) in St as (x & p & -> & No). apply parts_says in C as [(c0 & -> & C)|(x' & p' & n' & -> & C)]; [discriminate Ec|]. injection Ec as -> ->. destruct (N eq_refl). now exists x, p, n'.
  - pose proof (holds_re inl (s_facts s) Out_ inl_same ltac:(discriminate) (W (or_intror eq_refl))) as W'. intros m b b' B B'.
    assert (K : forall e, Parts_of s (Exits m e) -> Re inl (s_facts s) (Exits m e)) by (intros e E; inversion E; assumption). exact (W' _ _ _ (K _ B) (K _ B')).
Qed.
End Clauses.

(** ** The domain *)
Definition plain_end : engine := engine_by (ghf cl2 px) cl2 px.
Definition free_end : engine := engine_by gone cx origin_idle.
Lemma lawful_plain : Lawful plain_end. Proof. exact (lawful_by _ _ _ (TRMade.plain_std cl2 px)). Qed.
Lemma lawful_free : Lawful free_end. Proof. exact (lawful_by _ _ _ plain_one). Qed.
Local Abbreviation JRun_ := (JRun plain_end free_end).
Local Abbreviation facts := (Link_facts plain_end free_end).
Local Abbreviation wrong := (Link_desync plain_end free_end).
Lemma all_good t : Goods plain_end free_end t. Proof. split; [exact I|intros c; exact I]. Qed.
Theorem need_exact t : JRun_ t -> ((forall k, holds k (facts t)) <-> ~ wrong t).
Proof. intros R. rewrite holds_all. exact (link_exact _ _ lawful_plain lawful_free t R (all_good t)). Qed.
Definition Needed_on (k : clause) : Prop := exists t, JRun_ t /\ wrong t /\ ~ holds k (facts t) /\ forall j, j <> k -> holds j (facts t).
Lemma need_of k t : JRun_ t -> wrong t -> (forall j, j <> k -> holds j (facts t)) -> Needed_on k.
Proof.
  intros R D O. exists t. split; [exact R|]. split; [exact D|]. split; [|exact O]. intros K. apply (proj1 (need_exact t R)); [|exact D].
  intros j. destruct (match j, k with Line, Line | Answer, Answer | Cross, Cross | Stray_, Stray_ | Out_, Out_ => left eq_refl | _, _ => right I end : {j = k} + {True}) as [->|_]; [exact K|]. destruct j, k; first [exact K|apply O; discriminate].
Qed.
(** On HTTP/1.1 every unit is in a message, so nothing is added for that. *)
Lemma facts_units t f : facts t f <-> Re inl (Whole (g_side plain_end (dn _ _ t)) (fun c => g_side free_end (ups _ _ c t)) (snt_ _ _ t) (drew_ _ _ t)) f.
Proof. split; [intros [f0 H|[[c|] [[x|x]|[x|x]]] p [h n] H|[[c|] [[x|x]|[x|x]]] p H]; try exact H; cbn in H; try (destruct H as [_ H]); destruct H|now constructor]. Qed.
Lemma sides_hold t k : k <> Cross -> holds k (Parts_of (g_side plain_end (dn _ _ t))) -> (forall c, holds k (Parts_of (g_side free_end (ups _ _ c t)))) -> holds k (facts t).
Proof.
  intros N A B. apply (holds_same k _ _ (fun f => iff_sym (facts_units t f))). apply holds_re; [now intros a b [= ->]|exact N|]. exact (holds_whole _ _ _ _ _ k N A B).
Qed.

(** ** A connection by itself *)
Lemma grun_fits g c d t b : Fits false g gone c cx -> existsb skips t = false -> GRun g c d t b -> GRun gone cx origin_idle t b.
Proof.
  intros F S. induction 1 as [|t b e b' _ IH Q]; [constructor|]. rewrite existsb_app in S. apply orb_false_iff in S as [S1 S2]. cbn in S2. rewrite orb_false_r in S2. econstructor; [exact (IH S1)|]. apply (gstep_fits false _ _ _ _ d origin_idle F); [congruence|exact Q].
Qed.
Lemma free_same g c d t f : TRRelock.never_in t = true -> free_facts g c d t f -> Wire t f.
Proof. intros N [H|(a & n & B & _)]; [inversion H as [f0 _ W|x q _ F|x _ F]; [exact W|destruct F|destruct F]|destruct (TRHistMade.none_bound_g g c d t a n N B)]. Qed.
Lemma free_holds g c d t k : TRRelock.never_in t = true -> k = Line \/ k = Out_ -> holds k (Wire t) -> holds k (free_facts g c d t).
Proof. intros N [->| ->]; cbn [holds]; intros H; [intros a b A B; exact (H _ _ (free_same _ _ _ _ _ N A) (free_same _ _ _ _ _ N B))|intros m a b A B; exact (H _ _ _ (free_same _ _ _ _ _ N A) (free_same _ _ _ _ _ N B))]. Qed.
(** Each octet is filed for one request. *)
Definition once_ (t : list xev) (i : nat) : bool := forallb (fun f => let '(j, _, _, _, _) := f in j =? i) (files_ t).
Lemma once_right t i p n : once_ t i = true -> Filed_as t p n -> n = i.
Proof. intros O (a & z & f & s & I & _). unfold once_ in O. rewrite forallb_forall in O. specialize (O _ I). cbn in O. now apply Nat.eqb_eq in O. Qed.
Section Alone_.
Variables (g : rules) (c : ccfg) (d : scfg).
Hypothesis Pl : TRMade.Plain_ g.
Variables (l : list (option nat)) (t : list xev) (b : cconn * sconn).
Hypothesis R : GRun g c d t b.
Hypothesis Th : there l t = true.
Lemma enrich_run : g_run (engine_by g c d) (enrich l t).
Proof. split; [exact (told_enrich _ _ Th)|rewrite enrich_conn; now exists b]. Qed.
Lemma enrich_fair : Fair (side_by g c d (enrich l t)).
Proof. apply (fair_by g c d Pl _ b); [exact (told_enrich _ _ Th)|now rewrite enrich_conn]. Qed.
Lemma right_none : owned l t = true -> ~ Wrong_on (side_by g c d (enrich l t)) /\ ~ Nothing_on (side_by g c d (enrich l t)).
Proof.
  intros O. split.
  - intros (x & p & q & j & n & T & (k & j0 & y & Oc & M & B & ->) & A & Ne). apply enrich_takes in T. pose proof (owned_right _ _ _ _ O T) as Own. destruct (enrich_octet _ _ _ _ Oc) as [-> Lt]. unfold Right in M. rewrite enrich_makes in M by exact Lt.
    apply asked_by in A as (y' & B' & E). injection E as E. rewrite enrich_conn in *. apply Ne. rewrite (one_at g c d Pl _ _ _ _ _ _ R B' B (eq_sym E)). congruence.
  - intros (x & p & n & T & (k & Oc & M)). apply enrich_takes in T. pose proof (owned_right _ _ _ _ O T) as Own. destruct (enrich_octet _ _ _ _ Oc) as [-> Lt]. rewrite enrich_makes in M by exact Lt. congruence.
Qed.
Lemma side_holds k : TRRelock.never_in t = true -> (k = Line \/ k = Out_ -> holds k (Wire t)) -> (owned l t = true \/ exists i, once_ t i = true) -> (k = Answer -> ~ Wrong_on (side_by g c d (enrich l t))) -> (k = Stray_ -> ~ Nothing_on (side_by g c d (enrich l t))) ->
  holds k (Parts_of (side_by g c d (enrich l t))).
Proof.
  intros N W O A S. apply parts_hold; [exact enrich_fair| | |exact A|exact S].
  - intros x p n n' T T'. apply enrich_takes in T, T'. destruct O as [O|(i & O)]; [pose proof (owned_right _ _ _ _ O T); pose proof (owned_right _ _ _ _ O T'); congruence|]. now rewrite (once_right _ _ _ _ O T), (once_right _ _ _ _ O T').
  - intros K. cbn [side_by s_facts]. rewrite enrich_conn. exact (free_holds g c d t k N K (W K)).
Qed.
End Alone_.
(** Where nothing has happened. *)
Lemma silent_by g c d k : holds k (Parts_of (side_by g c d [])).
Proof.
  apply holds_none. intros f H. inversion H as [f0 W|x p n T|x p q (k0 & j & y & O & _)|x p (k0 & O & _)]; subst; [|destruct T|destruct p; discriminate O|destruct p; discriminate O].
  inversion W as [c0 C|m q C|m q C|m C|m C|m b C]; subst; apply (free_same _ _ _ [] _ eq_refl) in C; exact (wire_nil _ C).
Qed.
Lemma silent k : holds k (Parts_of (g_side plain_end [])). Proof. apply silent_by. Qed.
Lemma silent_up k : holds k (Parts_of (g_side free_end [])). Proof. apply silent_by. Qed.
(** What the intermediary asks for itself. *)
Definition own_ (_ : nat) : option (Origin nat) := Some ProxyOwn.
Definition alone_ (e : list rev1) : list (jev plain_end free_end) := upsw plain_end free_end 0 own_ e.
Lemma alone_is e : dn _ _ (alone_ e) = [] /\ forall c, ups _ _ c (alone_ e) = if 0 =? c then e else [].
Proof. exact (upsw_is plain_end free_end 0 own_ e). Qed.
Lemma alone_run_ e : g_run free_end e -> JRun_ (alone_ e).
Proof. intros R. refine (upsw_run plain_end free_end lawful_free 0 own_ [] e _ R _); [constructor|intros j i E; discriminate E]. Qed.
Lemma alone_all e : All_by plain_end free_end (fun _ _ => None) (fun _ => own_) (alone_ e).
Proof. intros x I. apply in_map_iff in I as (y & <- & _). reflexivity. Qed.
Lemma alone_cross e : holds Cross (facts (alone_ e)).
Proof.
  destruct (alone_is e) as [Dn _]. intros m q r _ H. exfalso. apply facts_units in H. apply re_relays_ in H as (m0 & r0 & _ & _ & H). apply join_relays in H. inversion H as [m1 i c p Gi|c q0 i a Se|]; subst.
  - destruct Gi as (x & p0 & q1 & c1 & y & p' & _ & (k & j & y0 & O & _) & _). cbn beta in O. rewrite Dn in O. destruct p0; discriminate O.
  - destruct Se as (q1 & j & _ & _ & Sn). apply (by_sent _ _ _ _ _ _ _ _ (alone_all e)) in Sn. discriminate Sn.
Qed.
(** The desyncs of the messages and of the state are those of SD 2.0. *)
Lemma up_plain g c d t e : TRSpots.plain e -> deeds1 t e -> free_deeds g c d t e.
Proof. intros P H. left. constructor; [now destruct e|exact H]. Qed.
Lemma wire_by g c d e : TRMade.Plain_ g -> g_run (engine_by g c d) e -> Desync (free_deeds g c d (conn e)) -> Desync_on (side_by g c d e).
Proof. intros Pl R D. pose proof (g_fair _ (lawful_by g c d Pl) _ R I) as F. apply (side_desync _ F). left. apply (acts_desync _ _ _ _ (f_plain _ F)). left. exact D. Qed.
Lemma needs_alone k l t b : k <> Cross -> GRun gone cx origin_idle t b -> there l t = true -> TRRelock.never_in t = true -> (owned l t = true \/ exists i, once_ t i = true) ->
  (forall j, j <> k -> j = Line \/ j = Out_ -> holds j (Wire t)) -> (k <> Answer -> ~ Wrong_on (side_by gone cx origin_idle (enrich l t))) -> (k <> Stray_ -> ~ Nothing_on (side_by gone cx origin_idle (enrich l t))) ->
  Desync_on (side_by gone cx origin_idle (enrich l t)) -> Needed_on k.
Proof.
  intros Nk R Th Nv O W A S D. destruct (alone_is (enrich l t)) as [Dn Up]. pose proof (alone_run_ _ (enrich_run gone cx origin_idle l t b R Th)) as J. apply (need_of k (alone_ (enrich l t)) J).
  - apply (link_is _ _ lawful_plain lawful_free _ J (all_good _)). right. left. exists 0. rewrite Up. exact D.
  - intros j Nj. destruct j; [| |exact (alone_cross _)| |].
    all: apply sides_hold; [discriminate|rewrite Dn; apply silent|]; intros c; rewrite Up; destruct (0 =? c); [|exact (silent_up _)].
    all: apply (side_holds gone cx origin_idle plain_one l t b R Th); [exact Nv|intros E; now apply W|exact O|intros E; try discriminate E; apply A; congruence|intros E; try discriminate E; apply S; congruence].
Qed.

(** ** The five *)
(** Each octet made for the request that it is filed for. *)
Definition as_filed (t : list xev) : list (option nat) := map (fun p => match find (fun f => let '(_, a, z, _, _) := f in (a <=? p) && (p <? z)) (files_ t) with Some (i, _, _, _, _) => Some i | None => None end) (seq 0 (wrote_ t)).
Ltac vm := vm_compute; reflexivity.
(** *** By the messages, with every source right *)
Lemma line_needed : Needed_on Line.
Proof.
  destruct zero_run as (b & R). destruct only_line_rsp as ((N & A & B & C & D) & _). assert (Rg : GRun gone cx origin_idle zero_ b).
  { refine (grun_fits _ _ _ _ _ _ _ R); [|vm]. apply (fits_client false _ origin2); try reflexivity; [now left|exact (proj1 like_all)]. }
  assert (Th : there (as_filed zero_) zero_ = true) by vm. assert (Ow : owned (as_filed zero_) zero_ = true) by vm. destruct (right_none gone cx origin_idle plain_one _ _ _ Rg Ow) as [W S].
  apply (needs_alone Line (as_filed zero_) zero_ b) ; [discriminate|exact Rg|exact Th|vm|now left|intros j J [->| ->]; [congruence|exact D]|auto|auto|].
  apply (wire_by _ _ _ _ plain_one (enrich_run gone cx origin_idle _ _ _ Rg Th)). left. refine (message_less _ _ _ _); [exact (up_plain gone cx origin_idle _)|]. rewrite enrich_conn. exact (unframed_m _ zero_is).
Qed.
Lemma out_needed : Needed_on Out_.
Proof.
  destruct out_run as (b & R). destruct out_only as (N & A & B & C & D). assert (Rg : GRun gone cx origin_idle out_ b).
  { refine (grun_fits _ _ _ _ _ _ _ R); [|vm]. apply (fits_client false _ HFSwitchEx.origin_up); try reflexivity; [now left|exact (proj1 (proj2 like_all))]. }
  assert (Th : there (as_filed out_) out_ = true) by vm. assert (Ow : owned (as_filed out_) out_ = true) by vm. destruct (right_none gone cx origin_idle plain_one _ _ _ Rg Ow) as [W S].
  apply (needs_alone Out_ (as_filed out_) out_ b) ; [discriminate|exact Rg|exact Th|vm|now left|intros j J [->| ->]; [exact A|congruence]|auto|auto|].
  apply (wire_by _ _ _ _ plain_one (enrich_run gone cx origin_idle _ _ _ Rg Th)). right. right. right. refine (state_less _ _ _ _); [exact (up_plain gone cx origin_idle _)|]. rewrite enrich_conn. exists (false, 0), Ends_, Leaves. split; [apply (H_then_s out_ up_g true false); vm_compute; tauto|]. split; [|discriminate].
  apply (H_then_c out_ 0 0 (len HFSwitchEx.t200) true true); [vm_compute; tauto|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
(** *** By the source alone: two requests, one response, filed for the
    first *)
Definition once_c : list xev := wire crossed_half.
Lemma once_run : exists b, GRun gone cx origin_idle once_c b.
Proof.
  destruct own1_b as (x & R). apply order_std, hrun_strip in R. fold (wire (own1 pb)) in R. exists (o_two x). unfold once_c. replace (wire crossed_half) with (wire (own1 pb)) by vm.
  refine (grun_fits _ _ _ _ _ _ _ R); [|vm]. apply (fits_client false _ origin2); try reflexivity; [now right|exact (proj1 like_all)].
Qed.
Lemma once_fine : P_line (Wire once_c) /\ P_out (Wire once_c).
Proof. destruct place_blind as (C & _). apply core_parts in C as (A & _ & _ & _ & B). exact (conj A B). Qed.
Definition all_for (v : option nat) : list (option nat) := repeat v (wrote_ once_c).
Lemma all_of v p : p < wrote_ once_c -> src_of (all_for v) p = v.
Proof. intros L. unfold src_of, all_for. now apply nth_repeat_lt. Qed.
Lemma once_there : there (all_for (Some 1)) once_c = true /\ there (all_for None) once_c = true. Proof. split; vm. Qed.
Lemma once_filed : Filed_as once_c 0 0 /\ 0 < wrote_ once_c /\ exists y, nth_error (begun once_c) 1 = Some y.
Proof.
  split; [|split; [apply Nat.ltb_lt; vm|]].
  - destruct (files_ once_c) as [|[[[[i a] z] f] s] w] eqn:E; [vm_compute in E; discriminate E|]. assert (Q : match files_ once_c with (i, a, z, _, _) :: _ => (i =? 0) && (a =? 0) && (0 <? z) | _ => false end = true) by vm. rewrite E in Q.
    rewrite !andb_true_iff in Q. destruct Q as [[Qi Qa] Qz]. apply Nat.eqb_eq in Qi, Qa. apply Nat.ltb_lt in Qz. subst. exists 0, z, f, s. split; [rewrite E; now left|lia].
  - destruct (nth_error (begun once_c) 1) as [y|] eqn:E; [eauto|]. apply nth_error_None in E. assert (Q : (1 <? len (begun once_c)) = true) by vm. apply Nat.ltb_lt in Q. lia.
Qed.
Lemma answer_needed : Needed_on Answer.
Proof.
  destruct once_run as (b & R), once_there as [Th _], once_filed as (Fi & Lt & y & Y), once_fine as [A B].
  apply (needs_alone Answer (all_for (Some 1)) once_c b); [discriminate|exact R|exact Th|vm|right; exists 0; vm|intros j _ [->| ->]; [exact A|exact B]|congruence| |].
  - intros _ (x & p & n & _ & (k & O & M)). destruct (enrich_octet _ _ _ _ O) as [-> L]. rewrite enrich_makes, all_of in M by exact L. discriminate M.
  - pose proof (enrich_fair gone cx origin_idle plain_one _ _ _ R Th) as F. apply (side_desync _ F). left. apply (acts_desync _ _ _ _ (f_plain _ F)). right. exists tt, 0, 0. split; [now apply enrich_takes|]. right. exists (true, qi_at y), 1. split; [|split; [apply asked_by; rewrite enrich_conn; eauto|discriminate]].
    exists 0, 1, y. split; [now apply enrich_there|]. split; [unfold Right; now rewrite enrich_makes, all_of|]. rewrite enrich_conn. auto.
Qed.
Lemma stray_needed : Needed_on Stray_.
Proof.
  destruct once_run as (b & R), once_there as [_ Th], once_filed as (Fi & Lt & y & Y), once_fine as [A B].
  apply (needs_alone Stray_ (all_for None) once_c b); [discriminate|exact R|exact Th|vm|right; exists 0; vm|intros j _ [->| ->]; [exact A|exact B]| |congruence|].
  - intros _ (x & p & q & j & n & _ & (k & j0 & y0 & O & M & _) & _). destruct (enrich_octet _ _ _ _ O) as [-> L]. unfold Right in M. rewrite enrich_makes, all_of in M by exact L. discriminate M.
  - pose proof (enrich_fair gone cx origin_idle plain_one _ _ _ R Th) as F. apply (side_desync _ F). left. apply (acts_desync _ _ _ _ (f_plain _ F)). right. exists tt, 0, 0. split; [now apply enrich_takes|]. left. exists 0. split; [now apply enrich_there|]. now rewrite enrich_makes, all_of.
Qed.
(** *** By what the intermediary took alone *)
(** Towards the client all is in order, and so it is towards the server;
    but what the client gets was taken from the response to a request that
    the intermediary made for itself. *)
Local Abbreviation Cd := TRPassEx.Cd.
Lemma cd_free : exists b, GRun (ghf cl2 px) cl2 px Cd b.
Proof. destruct TRLinkNine.cd_run as (b & R). exists b. apply reply_hf, run_std. exact R. Qed.
Lemma cd_fine : P_line (Wire Cd) /\ P_out (Wire Cd).
Proof.
  destruct TRLinkNine.cd_run as (b & R). assert (Q : fine Cd = true) by vm. unfold fine in Q. rewrite !andb_true_iff, forallb_forall in Q. destruct Q as (((B & H) & E) & G).
  assert (C : Core (Wire Cd)). { apply (hop_is _ _ _ (solid_std px) _ _ R). split; [now apply TRSurplusEx.boundaryb_iff|]. split; [now apply TRSurplusEx.hopb_right|]. apply TRCheck.endsb_right; [exact E|]. intros g I. apply Nat.ltb_lt. exact (G _ I). }
  apply core_parts in C as (A & _ & _ & _ & O). exact (conj A O).
Qed.
Definition from_own (_ : unit) (_ : nat) : option (list (nat * (unit * nat))) := Some [(0, (tt, 0))].
Definition mixed : list (jev plain_end free_end) := alone_ (enrich (all_for (Some 0)) once_c) ++ dns plain_end free_end from_own (enrich (in_turn Cd) Cd).
Lemma mixed_is : dn _ _ mixed = enrich (in_turn Cd) Cd /\ forall c, ups _ _ c mixed = if 0 =? c then enrich (all_for (Some 0)) once_c else [].
Proof.
  unfold mixed. destruct (alone_is (enrich (all_for (Some 0)) once_c)) as [D U]. destruct (dns_is plain_end free_end from_own (enrich (in_turn Cd) Cd)) as [D' U']. rewrite dn_app, D, D'. split; [reflexivity|]. intros c. now rewrite ups_app, U, U', app_nil_r.
Qed.
Lemma mixed_all : All_by plain_end free_end from_own (fun _ => own_) mixed.
Proof. intros e I. apply in_app_or in I as [I|I]; apply in_map_iff in I as (x & <- & _); reflexivity. Qed.
Lemma cross_needed : Needed_on Cross.
Proof.
  destruct cd_free as (bd & Rd), once_run as (bu & Ru), cd_fine as [Ld Od], once_fine as [Lu Ou], mixed_is as [Dn Up].
  assert (Td : there (in_turn Cd) Cd = true) by vm. assert (Wd : owned (in_turn Cd) Cd = true) by vm. assert (Tu : there (all_for (Some 0)) once_c = true) by vm. assert (Wu : owned (all_for (Some 0)) once_c = true) by vm.
  pose proof (enrich_run (ghf cl2 px) cl2 px _ _ _ Rd Td) as Gd. pose proof (enrich_run gone cx origin_idle _ _ _ Ru Tu) as Gu. destruct (alone_is (enrich (all_for (Some 0)) once_c)) as [D0 U0].
  assert (J : JRun_ mixed).
  { unfold mixed. apply (dns_run plain_end free_end lawful_plain); [exact (alone_run_ _ Gu)|rewrite D0; exact Gd|right]. intros x p l c y p' [= <-] [[= <- _ <-]|[]]. rewrite U0. cbn [Nat.eqb g_came free_end engine_by]. rewrite enrich_conn. apply Nat.ltb_lt. vm. }
  apply (need_of Cross mixed J).
  - apply (link_is _ _ lawful_plain lawful_free _ J (all_good _)). right. right.
    destruct (nth_error (begun Cd) 0) as [y|] eqn:Y; [|vm_compute in Y; discriminate Y]. destruct (nth_error (begun once_c) 0) as [z|] eqn:Z; [|vm_compute in Z; discriminate Z].
    assert (Ld0 : 0 < wrote_ Cd) by (apply Nat.ltb_lt; vm). destruct once_filed as (_ & Lu0 & _).
    assert (Fd : Made_for (enrich (in_turn Cd) Cd) tt 0 (true, qi_at y)) by (exists 0, 0, y; split; [now apply enrich_there|]; split; [unfold Right; rewrite enrich_makes by exact Ld0; f_equal; vm|]; rewrite enrich_conn; auto).
    assert (Fu : Made_for (enrich (all_for (Some 0)) once_c) tt 0 (true, qi_at z)) by (exists 0, 0, z; split; [now apply enrich_there|]; split; [unfold Right; now rewrite enrich_makes, all_of|]; rewrite enrich_conn; auto).
    assert (Ad : free_deeds (ghf cl2 px) cl2 px (conn (enrich (in_turn Cd) Cd)) (Asked (true, qi_at y) 0)) by (apply asked_by; rewrite enrich_conn; eauto).
    assert (Au : free_deeds gone cx origin_idle (conn (enrich (all_for (Some 0)) once_c)) (Asked (true, qi_at z) 0)) by (apply asked_by; rewrite enrich_conn; eauto).
    exists tt, 0, (true, qi_at y), 0, 0, tt, 0. rewrite Dn, Up. split; [exact Fd|]. split; [exact Ad|]. split.
    + destruct (rec_there _ _ lawful_plain mixed tt 0 J) as (r & Rc); [rewrite Dn; left; eexists; exact Fd|]. rewrite (by_rec _ _ _ _ _ _ _ _ mixed_all Rc) in Rc. exists [(0, (tt, 0))]. split; [exact Rc|now left].
    + right. exists (true, qi_at z), 0, ProxyOwn. split; [exact Fu|]. split; [exact Au|]. split; [|discriminate].
      destruct (sent_there _ _ lawful_free mixed 0 0 J) as (r & Rc); [rewrite Up; eexists; exact Au|]. rewrite (by_sent _ _ _ _ _ _ _ _ mixed_all Rc) in Rc. exact Rc.
  - intros j Nj. apply sides_hold; [exact Nj|rewrite Dn|].
    + destruct (right_none (ghf cl2 px) cl2 px (TRMade.plain_std cl2 px) _ _ _ Rd Wd) as [W S]. apply (side_holds (ghf cl2 px) cl2 px (TRMade.plain_std cl2 px) _ _ _ Rd Td); [vm|intros [->| ->]; [exact Ld|exact Od]|now left|auto|auto].
    + intros c. rewrite Up. destruct (0 =? c); [|exact (silent_up _)]. destruct (right_none gone cx origin_idle plain_one _ _ _ Ru Wu) as [W S].
      apply (side_holds gone cx origin_idle plain_one _ _ _ Ru Tu); [vm|intros [->| ->]; [exact Lu|exact Ou]|now left|auto|auto].
Qed.

(** ** Together *)
Theorem each_needed_on : forall k, exists t, JRun_ t /\ wrong t /\ ~ holds k (facts t) /\ forall j, j <> k -> holds j (facts t).
Proof. intros []; [exact line_needed|exact answer_needed|exact cross_needed|exact stray_needed|exact out_needed]. Qed.
Corollary none_spared_on k : ~ forall t, JRun_ t -> (forall j, j <> k -> holds j (facts t)) -> ~ wrong t.
Proof. intros H. destruct (each_needed_on k) as (t & R & D & _ & O). exact (H t R O D). Qed.
