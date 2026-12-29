(** * SD-2.0-VII: an intermediary, whatever its client speaks

    [TRActual], [TRFound] and [TRLinked] are about HTTP/1.1 on both sides.
    What they use of the client's side comes down to a few things, and
    here these are the premises ([Front_ok]): the client's connection has
    facts of its own; a response given has a place there, as soon as
    something of it was sent; a request has one place, and one place one
    request.  How the version comes by them is its own affair: by counting
    octets, or by the number of a stream.

    Upstream is HTTP/1.1, as in [HFXProxy].

    - [All]: the facts of every connection, and what was made of what.
    - [CausedBy]: whose request the response in hand answers, by the
      octets it rests on and the record of what each request sent upstream
      was made of.  The version of the client's side has no part in it.
    - [made_caused]: for a response read to its end this is HF-X's own
      record of what was picked.
    - [Step_ok], [gate_core], [gate_known], [gate_is]: each connection in
      step, each response made of an answer to a request sent for the one
      it is given to, a final one of a final one; and that is the core
      together with [TRCommon.Known].
    - [gate_wrong]: a response made of the answer to another's request puts
      the facts at odds. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy HFXWhole HFGiven HFClientRead QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual TRFound.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The same facts, the lines named otherwise *)
Section Rename.
Context {E L L' : Type}.
Variable f : L -> L'.
Hypothesis Inj : forall a b, f a = f b -> a = b.
Definition re_at (m : @spot L) : @spot L' := (f (fst m), snd m).
Definition re_claim (c : @claim E L) : @claim E L' := Claim (c_who c) (f (c_line c)) (c_from c) (c_to c) (c_ext c) (c_last c).
Inductive Re (P : @fact E L -> Prop) : @fact E L' -> Prop :=
| R_says c : P (Says c) -> Re P (Says (re_claim c))
| R_answers m q : P (Answers m q) -> Re P (Answers (re_at m) (re_at q))
| R_relays m r : P (Relays m r) -> Re P (Relays (re_at m) (re_at r))
| R_own m : P (Own m) -> Re P (Own (re_at m))
| R_stray m : P (Stray m) -> Re P (Stray (re_at m))
| R_exits m b : P (Exits m b) -> Re P (Exits (re_at m) b).
Lemma re_same m m' : re_at m = re_at m' -> m = m'.
Proof. destruct m, m'. unfold re_at. cbn. intros [= A ->]. now rewrite (Inj _ _ A). Qed.
Lemma re_spot c : c_at (re_claim c) = re_at (c_at c). Proof. reflexivity. Qed.
Lemma re_says_ P c : Re P (Says c) -> exists c0, c = re_claim c0 /\ P (Says c0). Proof. intros H. inversion H; subst; eauto. Qed.
Lemma re_answers_ P m q : Re P (Answers m q) -> exists m0 q0, m = re_at m0 /\ q = re_at q0 /\ P (Answers m0 q0). Proof. intros H. inversion H; subst; eauto. Qed.
Lemma re_relays_ P m r : Re P (Relays m r) -> exists m0 r0, m = re_at m0 /\ r = re_at r0 /\ P (Relays m0 r0). Proof. intros H. inversion H; subst; eauto. Qed.
Lemma re_own_ P m : Re P (Own m) -> exists m0, m = re_at m0 /\ P (Own m0). Proof. intros H. inversion H; subst; eauto. Qed.
Lemma re_stray_ P m : Re P (Stray m) -> exists m0, m = re_at m0 /\ P (Stray m0). Proof. intros H. inversion H; subst; eauto. Qed.
Lemma re_exits_ P m b : Re P (Exits m b) -> exists m0, m = re_at m0 /\ P (Exits m0 b). Proof. intros H. inversion H; subst; eauto. Qed.
Theorem re_core P : Core (Re P) <-> Core P.
Proof.
  split; intros C; constructor.
  - intros c d A B [M1 M2]. destruct (k_line _ C _ _ (R_says _ _ A) (R_says _ _ B)) as (X & Y); [split; [cbn; now rewrite M1|exact M2]|]. exact (conj X Y).
  - intros m q c d x y A B D Ec Ed Sc Sd Wc Wd. exact (k_answer _ C _ _ _ _ _ _ (R_answers _ _ _ A) (R_says _ _ B) (R_says _ _ D) ltac:(rewrite re_spot; congruence) ltac:(rewrite re_spot; congruence) Sc Sd Wc Wd).
  - intros m q r q' A B D. destruct (k_cross _ C _ _ _ _ (R_answers _ _ _ A) (R_relays _ _ _ B) (R_answers _ _ _ D)) as [X Y]. split; [intros O; exact (X (R_own _ _ O))|]. intros q0 O. exact (re_same _ _ (Y _ (R_relays _ _ _ O))).
  - intros m c A B Ec Sc. exact (k_stray _ C _ _ (R_stray _ _ A) (R_says _ _ B) ltac:(rewrite re_spot; congruence) Sc).
  - intros m r c d A B D Ec Ed Sc Sd La. exact (k_kind _ C _ _ _ _ (R_relays _ _ _ A) (R_says _ _ B) (R_says _ _ D) ltac:(rewrite re_spot; congruence) ltac:(rewrite re_spot; congruence) Sc Sd La).
  - intros c d x A B Wc Wd El Sc Sd La. exact (k_life _ C _ _ x (R_says _ _ A) (R_says _ _ B) Wc Wd ltac:(cbn; congruence) Sc Sd La).
  - intros m b b' A B. exact (k_out _ C _ _ _ (R_exits _ _ _ A) (R_exits _ _ _ B)).
  - intros c d A B [M1 M2]. apply re_says_ in A as (c0 & -> & A). apply re_says_ in B as (d0 & -> & B). destruct (k_line _ C _ _ A B) as (X & Y); [split; [exact (Inj _ _ M1)|exact M2]|]. exact (conj X Y).
  - intros m q c d x y A B D Ec Ed Sc Sd Wc Wd. apply re_answers_ in A as (m0 & q0 & -> & -> & A). apply re_says_ in B as (c0 & -> & B). apply re_says_ in D as (d0' & -> & D). rewrite re_spot in *. apply re_same in Ec, Ed. exact (k_answer _ C _ _ _ _ _ _ A B D Ec Ed Sc Sd Wc Wd).
  - intros m q r q' A B D. apply re_answers_ in A as (m0 & q0 & -> & -> & A). apply re_relays_ in B as (m1 & r1 & Em & -> & B). apply re_answers_ in D as (r2 & q2 & Er & -> & D). apply re_same in Em, Er. subst. destruct (k_cross _ C _ _ _ _ A B D) as [X Y]. split.
    + intros O. apply re_own_ in O as (m2 & Eo & O). apply re_same in Eo. subst. exact (X O).
    + intros q3 O. apply re_relays_ in O as (m2 & r3 & Eo & -> & O). apply re_same in Eo. subst. now rewrite (Y _ O).
  - intros m c A B Ec Sc. apply re_stray_ in A as (m0 & -> & A). apply re_says_ in B as (c0 & -> & B). rewrite re_spot in Ec. apply re_same in Ec. exact (k_stray _ C _ _ A B Ec Sc).
  - intros m r c d A B D Ec Ed Sc Sd La. apply re_relays_ in A as (m0 & r0 & -> & -> & A). apply re_says_ in B as (c0 & -> & B). apply re_says_ in D as (d0' & -> & D). rewrite re_spot in *. apply re_same in Ec, Ed. exact (k_kind _ C _ _ _ _ A B D Ec Ed Sc Sd La).
  - intros c d x A B Wc Wd El Sc Sd La. apply re_says_ in A as (c0 & -> & A). apply re_says_ in B as (d0' & -> & B). cbn in El. apply Inj in El. exact (k_life _ C _ _ _ A B Wc Wd El Sc Sd La).
  - intros m b b' A B. apply re_exits_ in A as (m0 & -> & A). apply re_exits_ in B as (m1 & Em & B). apply re_same in Em. subst. exact (k_out _ C _ _ _ A B).
Qed.
End Rename.

Section Gate.
Variables (F : front) (G : program F) (cu : ccfg) (su : scfg) (d0 : f_st F).
Local Abbreviation Run := (PRun (F := F) G cu su d0).
Local Abbreviation So := (solid_std su).

(** ** Whose request a response in hand answers *)
Definition origin_ (t : list (pev F)) (src : option nat) : option (Origin nat) := match src with None => Some ProxyOwn | Some k => option_map (fun x => ClientRequest (fst x)) (nth_error (holds t) k) end.
Definition in_hand (t : list (pev F)) (src : HFXProxy.source) : option hand := match src with OfHand k => nth_error (picks t) k | _ => None end.
Definition on_ (t : list (pev F)) (c : nat) : list sending := filter (fun y => sd_conn y =? c) (sends t).
Definition CausedBy (t : list (pev F)) (h : hand) (o : Origin nat) : Prop := exists j z, Rests (up_ev (h_conn h) t) (h_at h) j /\ nth_error (on_ t (h_conn h)) j = Some z /\ origin_ t (sd_src z) = Some o.

Lemma up_run t s c : Run t s -> exists b, QARead.Run (std su) cu su (up_ev c t) b.
Proof.
  intros R. destruct (up_proj _ _ _ _ _ _ _ R) as [U N]. destruct (nth_error (p_up s) c) as [b|] eqn:E; [exists b; apply run_std; exact (U _ _ E)|]. apply nth_error_None in E. rewrite (N _ E). eexists. constructor.
Qed.
Lemma on_begun t s c : Run t s -> map sd_inst (on_ t c) = begun (up_ev c t).
Proof. intros R. exact (sends_begun _ _ _ _ _ _ _ _ R). Qed.
Lemma origin_there t s y : Run t s -> In y (sends t) -> exists o, origin_ t (sd_src y) = Some o.
Proof.
  intros R I. apply In_nth_error in I as (n & N). destruct (send_cause _ _ _ _ _ _ _ _ _ R N) as (t1 & e & t2 & E & _ & _ & M). destruct (sd_src y) as [k|]; [|exists ProxyOwn; reflexivity]. destruct M as (i & v & Nh & _). exists (ClientRequest i). cbn.
  rewrite E. destruct (records_kept F t1 (PSend (sd_conn y) e (Some k) :: t2)) as (Eh & _). rewrite Eh, (nth_kept _ _ _ _ Nh). reflexivity.
Qed.
Theorem caused_by_one t s h o o' : Run t s -> CausedBy t h o -> CausedBy t h o' -> o = o'.
Proof.
  intros R (j & z & (a & n & L & A) & N & O) (j' & z' & (a' & n' & L' & A') & N' & O'). rewrite L in L'. injection L' as <- <-. destruct (up_run _ _ (h_conn h) R) as (b & Rb).
  assert (j = j') as <- by (apply (of_one _ _ _ _ _ a _ _ Rb); [apply A|apply A']; lia). congruence.
Qed.
(** What the response at [p] rests on is one request, and one was sent. *)
Lemma rests_on t s c p b nb : Run t s -> BoundaryB (up_ev c t) -> nth_error (bk_back (book_of (up_ev c t))) p = Some (Some (b, nb)) ->
  exists j z, Rests (up_ev c t) p j /\ nth_error (on_ t c) j = Some z /\ In z (sends t) /\ sd_conn z = c /\ qi_at (sd_inst z) = b /\ forall z', In z' (sends t) -> sd_conn z' = c -> qi_at (sd_inst z') = b -> z' = z.
Proof.
  intros R Bo Lb. destruct (up_run _ _ c R) as (bu & Ru). pose proof (on_begun _ _ c R) as Br. destruct (back_from _ _ _ _ Lb) as (u1 & u2 & f & Eu & Iu).
  destruct (up_claims _ _ _ So _ _ _ Ru Bo (W_got _ _ _ _ _ _ Eu Iu) eq_refl) as (j & y & Ny & Fy & Ly & _). cbn [c_from c_to] in Fy, Ly. unfold over_ in Ly.
  destruct (nth_error (on_ t c) j) as [z|] eqn:Nz. 2:{ rewrite <- Br, nth_error_map, Nz in Ny. discriminate Ny. }
  assert (y = sd_inst z) as -> by (rewrite <- Br, nth_error_map, Nz in Ny; cbn in Ny; congruence). pose proof (nth_error_In _ _ Nz) as Iz. apply filter_In in Iz as [Iz Ez]. apply Nat.eqb_eq in Ez.
  exists j, z. split; [exists b, nb; split; [exact Lb|]; intros q Lq; exists (sd_inst z); split; [exact Ny|lia]|]. split; [exact Nz|]. split; [exact Iz|]. split; [exact Ez|]. split; [now symmetry|].
  intros z' Iz' Ec Eq. assert (J : In z' (on_ t c)) by (apply filter_In; split; [exact Iz'|now apply Nat.eqb_eq]). apply In_nth_error in J as (j' & Nj).
  assert (Bj : nth_error (begun (up_ev c t)) j' = Some (sd_inst z')) by (rewrite <- Br, nth_error_map, Nj; reflexivity).
  assert (j' = j) as ->; [|congruence]. destruct (proj2 (begun_place _ _ _ _ _ Ru) _ _ Bj) as (_ & _ & P1). apply (of_one _ _ _ _ _ b _ _ Ru); [exists (sd_inst z'); split; [exact Bj|lia]|exists (sd_inst z); split; [exact Ny|lia]].
Qed.
(** A response taken in hand stands where the server put one. *)
Lemma in_hand_start t s src h : Run t s -> Straight_ (up_ev (h_conn h) t) -> Ends_ (up_ev (h_conn h) t) -> in_hand t src = Some h -> exists g l w, In (g, l, w) (gives_ (up_ev (h_conn h) t)) /\ ri_at g = h_at h /\ h_at h < wrote_ (up_ev (h_conn h) t).
Proof.
  intros R St En H. destruct src as [|k|k]; try discriminate H. cbn in H. destruct (up_run _ _ (h_conn h) R) as (bu & Ru). destruct (h_view h) as [n r|hd] eqn:V.
  - destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ R H V) as (e & fin & N). destruct (read_file _ _ (nth_error_In _ _ N)) as (w & J). cbn in J. pose proof (file_some _ _ _ _ _ _ _ _ _ _ Ru St J) as Lt. pose proof (proj2 (reach_far _ _ _ (so_head _ So) _ _ Ru) _ _ _ (file_took _ _ _ _ _ _ J)) as Le.
    destruct (gen_at _ _ _ So _ _ (h_at h) Ru ltac:(lia)) as (g & l & w' & I & L). exists g, l, w'. split; [exact I|]. split; [exact (proj1 (En _ _ _ _ _ _ _ _ I J ltac:(lia)))|]. pose proof (file_out _ _ _ _ _ _ _ _ _ _ Ru J). lia.
  - destruct (pick_cause _ _ _ _ _ _ _ _ _ R H) as (t1 & t2 & s1 & Et & _ & R1 & (k0 & s0 & Nc & _ & Ok)). rewrite V in Ok. destruct Ok as (_ & _ & _ & Ea & Pa). pose proof (proj1 (up_proj _ _ _ _ _ _ _ R1) _ _ Nc) as R0. apply run_std in R0.
    assert (Eu : up_ev (h_conn h) t = up_ev (h_conn h) t1 ++ up_ev (h_conn h) (PPick (F := F) h :: t2)) by (rewrite Et; apply flat_map_app). rewrite Eu in *.
    assert (Gi : forall x, In x (gives_ (up_ev (h_conn h) t1)) -> In x (gives_ (up_ev (h_conn h) t1 ++ up_ev (h_conn h) (PPick (F := F) h :: t2)))) by (intros x I; now apply gives_split).
    assert (Fi : forall x, In x (files_ (up_ev (h_conn h) t1)) -> In x (files_ (up_ev (h_conn h) t1 ++ up_ev (h_conn h) (PPick (F := F) h :: t2)))) by (intros x I; unfold files_; rewrite flat_map_app; apply in_or_app; now left).
    pose proof (wrote_more (up_ev (h_conn h) t1) (up_ev (h_conn h) (PPick (F := F) h :: t2))) as Wm.
    assert (Lw : h_at h < wrote_ (up_ev (h_conn h) t1)).
    { pose proof (part_some _ _ _ _ Pa) as Ne. pose proof (proj2 (in_kept _ _ _ _ _ R0)) as Lk. pose proof (proj2 (both_begin _ _ _ _ _ R0)) as (x & Be). pose proof (state_outs _ _ _ ToClient _ _ R0) as Eo. cbn [fst snd s_side] in *.
      apply (f_equal (@List.length _)) in Be. rewrite length_app in Be. unfold wrote_. rewrite <- Eo, Ea. unfold kpos. destruct (c_in k0); [now destruct Ne|cbn [List.length] in *; lia]. }
    assert (Ek : h_at h = kpos (fst (k0, s0))) by exact Ea. destruct (next_start _ _ _ _ _ So R0) as (g & l & w & I & E).
    + unfold Straight_ in *. rewrite forallb_app in St. now apply andb_true_iff in St.
    + intros g l w i a z f w' I J L. destruct (En _ _ _ _ _ _ _ _ (Gi _ I) (Fi _ J) L) as (A & B & C & D). repeat split; auto. lia.
    + rewrite Ek in Lw. exact Lw.
    + exists g, l, w. split; [exact (Gi _ I)|]. rewrite Ek in *. split; [exact E|lia].
Qed.

(** HF-X says for which request a response in hand was read by its number
    on the connection ([HFXWhole.MadeFor]).  For one read to its end, on a
    connection where the requests of the responses agree, that is the
    same.  [CausedBy] speaks also of one that is still arriving. *)
Theorem made_caused t s src h n r i : Run t s -> HopB (up_ev (h_conn h) t) -> Straight_ (up_ev (h_conn h) t) -> in_hand t src = Some h -> h_view h = Read n r ->
  (CausedBy t h (ClientRequest i) <-> MadeFor F t i (h_conn h) (h_for h)).
Proof.
  intros R Ho St H V. destruct src as [|k|k]; try discriminate H. cbn [in_hand] in H. destruct (up_run _ _ (h_conn h) R) as (bu & Ru). pose proof (on_begun _ _ (h_conn h) R) as Br.
  destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ R H V) as (e & fin & N). destruct (read_file _ _ (nth_error_In _ _ N)) as (w & J). cbn in J. pose proof (file_some _ _ _ _ _ _ _ _ _ _ Ru St J) as Lt. pose proof (Ho _ _ _ (h_at h) (file_took _ _ _ _ _ _ J) ltac:(lia)) as Rh.
  assert (Num : forall j z, nth_error (on_ t (h_conn h)) j = Some z -> qi_num (sd_inst z) = j) by (intros j z Nz; apply (proj2 (begun_place _ _ _ _ _ Ru)); rewrite <- Br, nth_error_map, Nz; reflexivity). split.
  - intros (j & z & (a & na & L & A) & Nz & O). destruct Rh as (a' & n' & L' & A'). rewrite L in L'. injection L' as <- <-. assert (j = h_for h) as -> by (apply (of_one _ _ _ _ _ a _ _ Ru); [apply A|apply A']; lia).
    pose proof (nth_error_In _ _ Nz) as Iz. apply filter_In in Iz as [Iz Ez]. apply Nat.eqb_eq in Ez. destruct (sd_src z) as [k'|] eqn:Sz; [|discriminate O]. cbn in O. destruct (nth_error (holds t) k') as [[i' v]|] eqn:Nh; [|discriminate O]. injection O as ->.
    exists z, k', v. repeat split; auto.
  - intros (z & k' & v & Iz & Ez & Nu & Sz & Nh). assert (I : In z (on_ t (h_conn h))) by (apply filter_In; split; [exact Iz|now apply Nat.eqb_eq]). apply In_nth_error in I as (j & Nz). rewrite (Num _ _ Nz) in Nu. subst j. exists (h_for h), z. split; [exact Rh|]. split; [exact Nz|]. rewrite Sz. cbn. now rewrite Nh.
Qed.

(** ** The client's side, whatever it speaks *)
Context {Ld : Type}.
Variable Dn : list (pev F) -> @fact nat Ld -> Prop.                (* what the client's connection has *)
Variable Stood : list (pev F) -> f_rs F -> @spot Ld -> Prop.       (* something of that response was sent, and it begins there *)
Variable Asked : list (pev F) -> nat -> @spot Ld -> Prop.          (* that request begins there *)
Record Front_ok : Prop := {
  fr_plain : forall t m r, ~ Dn t (Relays m r);
  fr_answer : forall t s x src m q, Run t s -> In (x, src) (gives t) -> Stood t x m -> Dn t (Answers m q) -> Asked t (fst (f_at F x)) q;
  fr_place : forall t s i a a', Run t s -> Asked t i a -> Asked t i a' -> a = a';
  fr_owner : forall t s i j a, Run t s -> Asked t i a -> Asked t j a -> i = j;
  fr_held : forall t s i v, Run t s -> In (i, v) (holds t) -> exists a, Asked t i a;
  fr_request : forall t s i a c, Run t s -> Asked t i a -> Dn t (Says c) -> c_at c = a -> Some_unit c -> c_last c = true }.
Hypothesis Fr : Front_ok.

Local Abbreviation line := (Ld + bool)%type.
Definition hop_ (t : list (pev F)) (h : option nat) : @fact nat line -> Prop := match h with None => Re inl (Dn t) | Some c => Re inr (Wire (up_ev c t)) end.
Definition down_ (m : @spot Ld) : @spot (option nat * line) := ((None, inl (fst m)), snd m).
Definition up_ (c : nat) (d : bool) (p : nat) : @spot (option nat * line) := ((Some c, inr d), p).
Inductive Made_of (t : list (pev F)) : @fact (option nat * nat) (option nat * line) -> Prop :=
| V_rsp x src h m : In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Made_of t (Relays (down_ m) (up_ (h_conn h) false (h_at h)))
| V_req y k i v a : In y (sends t) -> sd_src y = Some k -> nth_error (holds t) k = Some (i, v) -> Asked t i a -> Made_of t (Relays (up_ (sd_conn y) true (qi_at (sd_inst y))) (down_ a))
| V_own y : In y (sends t) -> sd_src y = None -> Made_of t (Own (up_ (sd_conn y) true (qi_at (sd_inst y)))).
Definition All (t : list (pev F)) : @fact (option nat * nat) (option nat * line) -> Prop := Joined (hop_ t) (Made_of t).
Definition OutOfStep (t : list (pev F)) : Prop := ~ Core (All t).

Lemma made_rel t m r : Made_of t (Relays m r) -> (exists x src h m1, In (x, src) (gives t) /\ Stood t x m1 /\ in_hand t src = Some h /\ m = down_ m1 /\ r = up_ (h_conn h) false (h_at h)) \/
  exists y k i v a, In y (sends t) /\ sd_src y = Some k /\ nth_error (holds t) k = Some (i, v) /\ Asked t i a /\ m = up_ (sd_conn y) true (qi_at (sd_inst y)) /\ r = down_ a.
Proof. intros M. inversion M; subst; [left; eauto 10|right; eauto 12]. Qed.
Lemma made_own_ t m : Made_of t (Own m) -> exists y, In y (sends t) /\ sd_src y = None /\ m = up_ (sd_conn y) true (qi_at (sd_inst y)).
Proof. intros M. inversion M; subst. eauto. Qed.
(** ** In step *)
Definition Up_ok (u : list xev) : Prop := BoundaryB u /\ HopB u /\ Ends_ u /\ Out_ u.
Definition Due_to (t : list (pev F)) : Prop := forall x src h m q, In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Dn t (Answers m q) -> CausedBy t h (ClientRequest (fst (f_at F x))).
Definition Final_of (t : list (pev F)) : Prop := forall x src h m c g l s, In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Dn t (Says c) -> c_at c = m -> Some_unit c -> c_last c = true ->
  In (g, l, s) (gives_ (up_ev (h_conn h) t)) -> ri_at g = h_at h -> l = true.
(** The same, asked only of a response that answers some request. *)
Definition Due_if (t : list (pev F)) : Prop := forall x src h m q o, In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Dn t (Answers m q) -> CausedBy t h o -> o = ClientRequest (fst (f_at F x)).
Definition No_clash (t : list (pev F)) : Prop := Core (Dn t) /\ (forall c, Up_ok (up_ev c t)) /\ Due_if t /\ Final_of t.
Definition Step_ok (t : list (pev F)) : Prop := Core (Dn t) /\ (forall c, Up_ok (up_ev c t)) /\ Due_to t /\ Final_of t.

Lemma inl_one (a b : Ld) : @inl Ld bool a = inl b -> a = b. Proof. now intros [= ->]. Qed.
Lemma inr_one (a b : bool) : @inr Ld bool a = inr b -> a = b. Proof. now intros [= ->]. Qed.
Lemma up_core t s c : Run t s -> (Core (Wire (up_ev c t)) <-> Up_ok (up_ev c t)).
Proof. intros R. destruct (up_run _ _ c R) as (b & Ru). exact (hop_is _ _ _ So _ _ Ru). Qed.
Lemma hops_step t s : Run t s -> ((forall h, Core (hop_ t h)) <-> Core (Dn t) /\ forall c, Up_ok (up_ev c t)).
Proof.
  intros R. split.
  - intros H. split; [exact (proj1 (re_core _ inl_one _) (H None))|]. intros c. apply (up_core _ _ c R). exact (proj1 (re_core _ inr_one _) (H (Some c))).
  - intros [D U] [c|]; [apply (re_core _ inr_one); apply (up_core _ _ c R); apply U|apply (re_core _ inl_one); exact D].
Qed.
Lemma all_answers t m q : All t (Answers m q) -> (exists m0 q0, Dn t (Answers m0 q0) /\ m = down_ m0 /\ q = down_ q0) \/
  exists c g l s b nb, In (g, l, s) (gives_ (up_ev c t)) /\ nth_error (bk_back (book_of (up_ev c t))) (ri_at g) = Some (Some (b, nb)) /\ m = up_ c false (ri_at g) /\ q = up_ c true b.
Proof.
  intros A. apply join_answers in A as ([c|] & m0 & q0 & A & -> & ->); cbn [hop_] in A; apply re_answers_ in A as (m1 & q1 & -> & -> & A0); [right|left; eauto 6].
  apply wire_answers in A0 as (g & l & s & a & n & I & L & -> & ->). exists c, g, l, s, a, n. auto.
Qed.
Theorem clash_core t s : Run t s -> No_clash t -> Core (All t).
Proof.
  intros R (Dc & Uo & Du & Fi). assert (Hp : forall h, Core (hop_ t h)) by (apply (hops_step _ _ R); auto). apply hops_core; [exact Hp| |].
  - intros m q r q' A Re A'. apply join_relays in Re. apply all_answers in A as [(m0 & q0 & A & -> & ->)|(c & g & l & w & b & nb & _ & _ & -> & ->)]; [|apply made_rel in Re as [(? & ? & ? & ? & _ & _ & _ & X & _)|(? & ? & ? & ? & ? & _ & _ & _ & _ & X & _)]; discriminate X].
    apply made_rel in Re as [(x & src & h & m1 & I & So1 & H & Em & ->)|(? & ? & ? & ? & ? & _ & _ & _ & _ & X & _)]; [|discriminate X]. destruct m0 as [l0 p0], m1 as [l1 p1]. unfold down_ in Em. cbn [fst snd] in Em. injection Em as -> ->. 
    apply all_answers in A' as [(? & ? & _ & X & _)|(c & g & l & w & b & nb & _ & Lb & X & ->)]; [discriminate X|]. unfold up_ in X. injection X as <- Ep. rewrite <- Ep in Lb. clear g l w Ep.
    destruct (rests_on _ _ _ _ _ _ R (proj1 (Uo (h_conn h))) Lb) as (j & z & Rj & Nz & Iz & Ez & Eb & One). destruct (origin_there _ _ _ R Iz) as (o & Oz).
    assert (o = ClientRequest (fst (f_at F x))) as -> by (apply (Du _ _ _ _ _ _ I So1 H A); exists j, z; auto). split.
    + intros O. apply join_own in O. apply made_own_ in O as (y & Iy & Sy & Ey). unfold up_ in Ey. injection Ey as Ey1 Ey2. rewrite (One y Iy) in Sy by congruence. rewrite Sy in Oz. discriminate Oz.
    + intros q1 O. apply join_relays in O. apply made_rel in O as [(? & ? & ? & ? & _ & _ & _ & X & _)|(y & k & i & v & a & Iy & Sy & Nh & As & Ey & ->)]; [discriminate X|]. unfold up_ in Ey. injection Ey as Ey1 Ey2. rewrite (One y Iy) in Sy by congruence. rewrite Sy in Oz. cbn [origin_] in Oz. rewrite Nh in Oz. injection Oz as ->. f_equal.
      exact (fr_place Fr _ _ _ _ _ R As (fr_answer Fr _ _ _ _ _ _ R I So1 A)).
  - intros m r c d Re Jc Jd Ec Ed Sc Sd La. apply join_relays in Re. apply join_says in Jc as (h0 & c0 & Pc & ->). apply join_says in Jd as (h1 & e0 & Pd & ->). rewrite at_on in Ec, Ed. cbn [on_hop c_last] in *.
    apply made_rel in Re as [(x & src & h & m1 & I & So1 & H & -> & ->)|(y & k & i & v & a & Iy & Sy & Nh & As & -> & ->)].
    + destruct h0 as [?|]; [discriminate Ec|]. destruct h1 as [c1|]; [|discriminate Ed]. cbn [hop_] in Pc, Pd. apply re_says_ in Pc as (c2 & -> & Pc'). apply re_says_ in Pd as (d2 & -> & Pd'). unfold down_, up_, spot_on, c_at, re_claim in *. cbn in *. injection Ec as Em1 Em2. injection Ed as -> Er1 Er2.
      destruct (up_run _ _ (h_conn h) R) as (bu & Ru). destruct (claim_give _ _ _ So _ _ _ Ru (proj2 (up_core _ _ (h_conn h) R) (Uo (h_conn h))) Pd' ltac:(now symmetry) Sd) as (g & sg & Ig & Eg).
      refine (Fi _ _ _ _ c2 _ _ _ I So1 H Pc' _ Sc La Ig _); [destruct m1; unfold c_at; cbn in *; congruence|congruence].
    + destruct h1 as [?|]; [discriminate Ed|]. cbn [hop_] in Pd. apply re_says_ in Pd as (d2 & -> & Pd'). unfold down_, spot_on, c_at, re_claim in *. cbn in *. injection Ed as Er1 Er2. refine (fr_request Fr _ _ _ _ d2 R As Pd' _ Sd). destruct a; unfold c_at; cbn in *; congruence.
Qed.

Lemma step_clash t s : Run t s -> Step_ok t -> No_clash t.
Proof. intros R (A & B & D & E). split; [exact A|]. split; [exact B|]. split; [|exact E]. intros x src h m q o I S1 H An Ca. exact (caused_by_one _ _ _ _ _ R Ca (D _ _ _ _ _ I S1 H An)). Qed.
Theorem gate_core t s : Run t s -> Step_ok t -> Core (All t).
Proof. intros R I. exact (clash_core _ _ R (step_clash _ _ R I)). Qed.

(** ** What is known *)
Theorem gate_known t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> Step_ok t -> Known (All t).
Proof.
  intros R St (_ & Uo & Du & _) m r Re (q & A). apply join_relays in Re. apply all_answers in A as [(m0 & q0 & A & -> & ->)|(c & g & l & w & b & nb & _ & _ & -> & ->)]; [|apply made_rel in Re as [(? & ? & ? & ? & _ & _ & _ & X & _)|(? & ? & ? & ? & ? & _ & _ & _ & _ & X & _)]; discriminate X].
  apply made_rel in Re as [(x & src & h & m1 & I & So1 & H & Em & ->)|(? & ? & ? & ? & ? & _ & _ & _ & _ & X & _)]; [|discriminate X]. destruct m0 as [l0 p0], m1 as [l1 p1]. unfold down_ in Em. cbn [fst snd] in Em. injection Em as -> ->. destruct (Du _ _ _ _ _ I So1 H A) as (j' & z' & (b & nb & Lb & _) & _).
  destruct (Uo (h_conn h)) as (Bo & _ & En & _). destruct (in_hand_start _ _ _ _ R (St _) En H) as (g & l & w & Ig & Eg & _). destruct (rests_on _ _ _ _ _ _ R Bo Lb) as (_ & z & _ & _ & Iz & Ez & Eb & _).
  exists (up_ (h_conn h) true b). split.
  - rewrite <- Eg. rewrite <- Eg in Lb. exact (J_answers _ _ (Some (h_conn h)) _ _ (R_answers inr _ _ _ (W_for _ _ _ _ _ _ Ig Lb))).
  - rewrite <- Ez, <- Eb. destruct (origin_there _ _ _ R Iz) as (o & Oz). destruct (sd_src z) as [k|] eqn:Sz; [right|left; apply J_own; now constructor]. cbn [origin_] in Oz. destruct (nth_error (holds t) k) as [[i v]|] eqn:Nh; [|discriminate Oz].
    destruct (fr_held Fr _ _ _ _ R (nth_error_In _ _ Nh)) as (a & As). exists (down_ a). apply J_relays. exact (V_req _ _ _ _ _ _ Iz Sz Nh As).
Qed.
Lemma core_final t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> Core (All t) -> Core (Dn t) /\ (forall c, Up_ok (up_ev c t)) /\ Final_of t.
Proof.
  intros R St C. assert (Hp : forall h, Core (hop_ t h)).
  { intros h. refine (proj1 (core_hops _ _ _ C) h). intros [c|] m r W; cbn [hop_] in W; apply re_relays_ in W as (? & ? & _ & _ & W0); [inversion W0|exact (fr_plain Fr _ _ _ W0)]. }
  apply (hops_step _ _ R) in Hp as [Dc Uo]. split; [exact Dc|]. split; [exact Uo|].
  intros x src h m c g l w I So1 H Sc Ec Uc La Ig Eg. destruct (Uo (h_conn h)) as (_ & _ & En & _). destruct (in_hand_start _ _ _ _ R (St _) En H) as (_ & _ & _ & _ & _ & Wg). destruct (up_run _ _ (h_conn h) R) as (bu & Ru). pose proof (gen_some _ _ _ _ _ _ Ru (gives_in _ _ _ _ Ig)) as Lg.
    refine (k_kind _ C _ _ _ _ (J_relays _ _ _ _ (V_rsp _ _ _ _ _ I So1 H)) (J_says _ _ None _ (R_says inl _ _ Sc)) (J_says _ _ (Some (h_conn h)) _ (R_says inr _ _ (sent_claim _ _ _ _ Ig ltac:(rewrite Eg; exact Wg)))) _ _ Uc _ La).
    + rewrite <- Ec. reflexivity.
    + unfold c_at, up_. cbn. now rewrite Eg.
    + unfold Some_unit. cbn. lia.
Qed.
Theorem core_gate t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> Core (All t) -> Known (All t) -> Step_ok t.
Proof.
  intros R St C Kn. assert (Hp : forall h, Core (hop_ t h)).
  { intros h. refine (proj1 (core_hops _ _ _ C) h). intros [c|] m r W; cbn [hop_] in W; apply re_relays_ in W as (? & ? & _ & _ & W0); [inversion W0|exact (fr_plain Fr _ _ _ W0)]. }
  apply (hops_step _ _ R) in Hp as [Dc Uo]. split; [exact Dc|]. split; [exact Uo|]. split.
  - intros x src h m q I So1 H A. pose proof (J_relays (hop_ t) _ _ _ (V_rsp _ _ _ _ _ I So1 H)) as Jr. pose proof (J_answers (hop_ t) (Made_of t) None _ _ (R_answers inl _ _ _ A)) as Ja. destruct (Kn _ _ Jr (ex_intro _ _ Ja)) as (q' & Aq & _).
    pose proof Aq as Aq0. apply all_answers in Aq as [(? & ? & _ & X & _)|(c & g & l & w & b & nb & _ & Lb & X & ->)]; [discriminate X|]. unfold up_ in X. injection X as <- Ep. rewrite <- Ep in Lb. clear g l w Ep.
    destruct (rests_on _ _ _ _ _ _ R (proj1 (Uo (h_conn h))) Lb) as (j & z & Rj & Nz & Iz & Ez & Eb & _). destruct (k_cross _ C _ _ _ _ Ja Jr Aq0) as [No Ro]. exists j, z. split; [exact Rj|]. split; [exact Nz|].
    destruct (origin_there _ _ _ R Iz) as (o & Oz). rewrite <- Ez, <- Eb in No, Ro. destruct (sd_src z) as [k|] eqn:Sz; [|destruct No; apply J_own; now constructor]. cbn [origin_] in *. destruct (nth_error (holds t) k) as [[i v]|] eqn:Nh; [|discriminate Oz]. cbn [option_map fst]. do 2 f_equal.
    destruct (fr_held Fr _ _ _ _ R (nth_error_In _ _ Nh)) as (a & As). specialize (Ro _ (J_relays _ _ _ _ (V_req _ _ _ _ _ _ Iz Sz Nh As))). destruct a as [la pa], q as [lq pq]. unfold down_, spot_on, re_at in Ro. cbn in Ro. injection Ro as -> ->. exact (fr_owner Fr _ _ _ _ _ R As (fr_answer Fr _ _ _ _ _ _ R I So1 A)).
  - exact (proj2 (proj2 (core_final _ _ R St C))).
Qed.
Theorem gate_is t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (Step_ok t <-> Core (All t) /\ Known (All t)).
Proof. intros R St. split; [intros I; split; [exact (gate_core _ _ R I)|exact (gate_known _ _ R St I)]|intros [C K]; exact (core_gate _ _ R St C K)]. Qed.
(** Made of the answer to a request that was sent for another, or for none:
    what happened contradicts itself, and nothing else need be known. *)
Theorem gate_wrong t s x src h m q o : Run t s -> (forall c, Straight_ (up_ev c t)) -> In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Dn t (Answers m q) ->
  CausedBy t h o -> o <> ClientRequest (fst (f_at F x)) -> OutOfStep t.
Proof.
  intros R St I So1 H A Ca N C. assert (Hp : forall h, Core (hop_ t h)).
  { intros h0. refine (proj1 (core_hops _ _ _ C) h0). intros [c|] m1 r W; cbn [hop_] in W; apply re_relays_ in W as (? & ? & _ & _ & W0); [inversion W0|exact (fr_plain Fr _ _ _ W0)]. }
  apply (hops_step _ _ R) in Hp as [_ Uo]. destruct (Uo (h_conn h)) as (Bo & _ & En & _). destruct Ca as (j' & z' & (b & nb & Lb & Al') & Nz' & Oz).
  destruct (in_hand_start _ _ _ _ R (St _) En H) as (g & l & w & Ig & Eg & _). destruct (rests_on _ _ _ _ _ _ R Bo Lb) as (j & z & (a1 & n1 & L1 & Al1) & Nz & Iz & Ez & Eb & _). rewrite Lb in L1. injection L1 as <- <-.
  destruct (up_run _ _ (h_conn h) R) as (bu & Ru). assert (j = j') as <- by (apply (of_one _ _ _ _ _ b _ _ Ru); [apply Al1|apply Al']; lia). rewrite Nz in Nz'. injection Nz' as <-.
  pose proof (J_relays (hop_ t) _ _ _ (V_rsp _ _ _ _ _ I So1 H)) as Jr. pose proof (J_answers (hop_ t) (Made_of t) None _ _ (R_answers inl _ _ _ A)) as Ja.
  assert (Ju : All t (Answers (up_ (h_conn h) false (h_at h)) (up_ (h_conn h) true b))) by (rewrite <- Eg; rewrite <- Eg in Lb; exact (J_answers _ _ (Some (h_conn h)) _ _ (R_answers inr _ _ _ (W_for _ _ _ _ _ _ Ig Lb)))).
  destruct (k_cross _ C _ _ _ _ Ja Jr Ju) as [No Ro]. rewrite <- Ez, <- Eb in No, Ro. destruct (sd_src z) as [k|] eqn:Sz; [|destruct No; apply J_own; now constructor].
  cbn [origin_] in Oz. destruct (nth_error (holds t) k) as [[i v]|] eqn:Nh; [|discriminate Oz]. injection Oz as <-. apply N. f_equal.
  destruct (fr_held Fr _ _ _ _ R (nth_error_In _ _ Nh)) as (a & As). specialize (Ro _ (J_relays _ _ _ _ (V_req _ _ _ _ _ _ Iz Sz Nh As))). destruct a as [la pa], q as [lq pq]. unfold down_, spot_on, re_at in Ro. cbn in Ro. injection Ro as -> ->. exact (fr_owner Fr _ _ _ _ _ R As (fr_answer Fr _ _ _ _ _ _ R I So1 A)).
Qed.
(** So where nothing contradicts itself, a response either answers a
    request that was sent for the client's own, or no cause of it is known
    at all; and the second is not in step, though it is no contradiction. *)
Theorem gate_cause t s x src h m q o : Run t s -> (forall c, Straight_ (up_ev c t)) -> In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Dn t (Answers m q) ->
  Core (All t) -> CausedBy t h o -> o = ClientRequest (fst (f_at F x)).
Proof.
  intros R St I So1 H A C Ca. assert (D : o = ClientRequest (fst (f_at F x)) \/ o <> ClientRequest (fst (f_at F x))).
  { destruct o as [|i]; [right; discriminate|]. destruct (Nat.eq_dec i (fst (f_at F x))) as [->|N]; [now left|right; congruence]. }
  destruct D as [D|N]; [exact D|]. destruct (gate_wrong _ _ _ _ _ _ _ _ R St I So1 H A Ca N C).
Qed.
(** The core alone, exactly. *)
Theorem gate_exact t s : Run t s -> (forall c, Straight_ (up_ev c t)) -> (Core (All t) <-> No_clash t).
Proof.
  intros R St. split; [|exact (clash_core _ _ R)]. intros C. destruct (core_final _ _ R St C) as (A & B & E). split; [exact A|]. split; [exact B|]. split; [|exact E].
  intros x src h m q o I S1 H An Ca. exact (gate_cause _ _ _ _ _ _ _ _ R St I S1 H An C Ca).
Qed.
Theorem gate_unknown t s x src h m q : Run t s -> (forall c, Straight_ (up_ev c t)) -> In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Dn t (Answers m q) ->
  (forall o, ~ CausedBy t h o) -> ~ Step_ok t /\ (Core (All t) -> ~ Known (All t)).
Proof. intros R St I So1 H A N. split; [intros (_ & _ & D & _); exact (N _ (D _ _ _ _ _ I So1 H A))|]. intros C K. destruct (core_gate _ _ R St C K) as (_ & _ & D & _). exact (N _ (D _ _ _ _ _ I So1 H A)). Qed.
(** One response of the server's, given for two requests of the client's. *)
Theorem gate_twice t s x x' src src' h h' m m' q q' o : Run t s -> (forall c, Straight_ (up_ev c t)) -> In (x, src) (gives t) -> Stood t x m -> in_hand t src = Some h -> Dn t (Answers m q) ->
  In (x', src') (gives t) -> Stood t x' m' -> in_hand t src' = Some h' -> Dn t (Answers m' q') ->
  h_conn h = h_conn h' -> h_at h = h_at h' -> fst (f_at F x) <> fst (f_at F x') -> CausedBy t h o -> OutOfStep t.
Proof.
  intros R St I So1 H A I' So1' H' A' Ec Ea N Ca C. pose proof (gate_cause _ _ _ _ _ _ _ _ R St I So1 H A C Ca) as E. assert (Ca' : CausedBy t h' o) by (unfold CausedBy in *; rewrite <- Ec, <- Ea; exact Ca).
  pose proof (gate_cause _ _ _ _ _ _ _ _ R St I' So1' H' A' C Ca') as E'. rewrite E in E'. injection E' as E'. exact (N E').
Qed.
End Gate.
