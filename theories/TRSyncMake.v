(** * SD-TR: the core candidate where the gateway makes representations

    [TRSync] on the domain of [TRMake]: one gateway, one connection to the
    origin, HEAD and representations of the gateway's own; the gateway
    may give any response to any exchange, and write anything.

    - [sync_is]: a history is in step exactly if every answer went to the
      exchange that its response was read for, and is of the kind that was
      read.  Operation, content, coding, lengths and fields are not in it.
    - [good_in_step]: [TRJoint.Good] is this and the duties on what is told.
    - [desync_conflict], [safe_in_step]: every Desync is a conflict of
      HCC-X v0.2, for any gateway; a Safe observation is of an execution in
      step.  [conflict_in_step]: what v0.2 finds beside is a conflict on
      what is told, or on a length.
    - [assoc_core]: where the kinds are kept, the association conflicts of
      v0.2 alone are the Desyncs, also when nothing is on record of the
      responses of the origin.
    - [same_routes]: two executions, of two systems even, in which the same
      answers went to the same exchanges from responses in the same places
      are both Desync or neither is.
    - [final_judge]: the final observation settles it, if the origin sends
      final responses only; it does not settle [Good]
      ([TRMakeEx.no_final_judge]).

    That no connection leaves HTTP here ([never_switched]) is a property of
    this domain. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFAssoc HFClientConn HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRPlace TRJoint TRMake TRMakeObs TRMakeJudge TRSync.
From FvHttp Require UFinalI UConvR3.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma ids_gathered c l : sent_ids c l = map (fun p => snd (snd p)) (filter (fun p => fst (fst p) =? c) (f_sent (gather l))).
Proof.
  induction l as [|x l IH] using rev_ind; [reflexivity|]. unfold sent_ids in *. rewrite flat_map_app, IH, gather_snoc. destruct (gather l) as [s g d z r a]. cbn [flat_map]. rewrite app_nil_r.
  destruct x; cbn [add f_sent]; rewrite ?app_nil_r; try reflexivity. rewrite filter_app, map_app. cbn [filter fst snd]. now destruct (_ =? c).
Qed.
Lemma all_zero {A} (f : nat -> (nat * nat) * A) l : (forall j, fst (fst (f j)) = 0) -> filter (fun p => fst (fst p) =? 0) (map f l) = map f l.
Proof. intros H. induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. now rewrite H, IH. Qed.
Lemma nths_all (l : list nat) : map (fun j => nth j l 0) (seq 0 (len l)) = l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [len seq map nth]. f_equal. rewrite <- seq_shift, map_map. exact IH. Qed.
Section System.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
Local Abbreviation done_conv := (TRMake.done_conv jobs site).
Local Abbreviation Reached := (TRMake.Reached jobs site able).
(** *** The state of the protocol and the link here *)
(** No event of this hop leaves HTTP. *)
Definition stays (e : xev) : Prop := (forall i gs, e <> XsSwitch i gs) /\ forall i, ~ Takes e i MSwitched.
Lemma stay_no t : Forall stays t -> ~ BadSwitch t.
Proof.
  intros F (t1 & e & t2 & i & m & -> & T & N). apply Forall_app in F as [F1 F2]. inversion F2 as [|x l [_ Fe] _]; subst. apply N. split.
  - intros ->. destruct (Fe _ T).
  - intros (gs & I). rewrite Forall_forall in F1. destruct (proj1 (F1 _ I) i gs eq_refl).
Qed.
Lemma wire_stays e h : Realizes e h -> Forall stays (wire 0 h).
Proof.
  induction 1 as [|e h m e' R IH St]; [constructor|]. rewrite wire_app, wire_one. apply Forall_app. split; [exact IH|].
  destruct m; cbn [turn_of tn_wire on_wire flat_map fst snd Nat.eqb app]; repeat constructor; try discriminate; intros k [(? & ? & ? & E)|(? & ? & ? & E)]; discriminate E.
Qed.
Theorem never_switched e h c : Realizes e h -> ~ BadSwitch (wire c h).
Proof.
  intros R. destruct (Nat.eq_dec c 0) as [->|N]; [exact (stay_no _ (wire_stays _ _ R))|]. rewrite (other_wire _ _ _ _ _ _ R N). apply stay_no. constructor.
Qed.
Lemma ids_sent e s : Acc jobs site e s -> sent_ids 0 (st_log s) = x_sent e.
Proof.
  intros A. rewrite ids_gathered, (ac_gather _ _ _ _ A). cbn [book f_sent]. rewrite all_zero, map_map by reflexivity. cbn [fst snd]. apply nths_all.
Qed.
(** What was given was sent: a move of the gateway writes the answer. *)
Lemma step_grows s x s' i : does s x = Some s' -> In (Place i) (st_log s) -> In (Place i) (st_log s').
Proof. intros D I. destruct (log_grows _ _ _ D) as (z & ->). apply in_or_app. now left. Qed.
Lemma given_placed e h g : Realizes e h -> forall s, Actual h s -> In g (x_given e) -> In (Place (gv_to g)) (st_log s).
Proof.
  induction 1 as [|e h m e' R IH St]; intros s A I; [destruct I|]. destruct (actual_cut _ _ _ A) as (s0 & A0 & Pl & _). destruct (play_grows _ _ _ _ Pl) as ((z & Z) & _).
  assert (Old : In g (x_given e) -> In (Place (gv_to g)) (st_log s)) by (intros I0; rewrite Z; apply in_or_app; left; exact (IH _ A0 I0)).
  destruct St as [e i L N|e L|e L|e g0 T N L Ab]; cbn [x_given] in I; try exact (Old I). apply in_app_or in I as [I|[<-|[]]]; [exact (Old I)|].
  apply (place_emitted _ (account_run _ _ A)). cbn [turn_of tn_acts play] in Pl. destruct (_ || _) in Pl; [|discriminate Pl]. destruct s0 as [f o l r]. cbn [does] in Pl. destruct (_ || _) in Pl; [|discriminate Pl]. destruct ((0 <? _) && _) eqn:G in Pl; [|discriminate Pl]. injection Pl as <-.
  apply andb_true_iff in G as [G1 G2]. apply Nat.ltb_lt in G1. apply Nat.leb_le in G2. match type of G2 with ?x + ?n <= len ?b => destruct (slice x n b) as [|v q] eqn:Sl end.
  - exfalso. apply (f_equal (@len _)) in Sl. rewrite (slice_len _ _ _ G2) in Sl. change (len (@nil (list nat))) with 0 in Sl. lia.
  - exists (Some v). cbn [st_out]. apply in_or_app. right. now left.
Qed.
Theorem link_is e h : Realizes e h -> (TransactionLink h <-> forall g, In g (x_given e) -> matched e g).
Proof.
  intros R. destruct (realizes_acts _ _ _ P _ _ R) as (s & A & K). pose proof (actual_account _ _ A) as Q. pose proof (shape_of _ _ _ _ _ R) as Sh.
  assert (L : forall g, In g (x_given e) -> (Linked (st_log s) h (done_conv e g) <-> matched e g)).
  { intros g I. pose proof (sh_from _ _ _ _ Sh _ I) as Lt. unfold Linked, matched. cbn [TRMake.done_conv cv_key cv_to]. rewrite (ids_sent _ _ K), (says_reads _ _ _ _ _ R), nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact Lt). rewrite seq_nth by exact Lt. cbn [option_map Nat.add].
    split; [|intros E _; eexists; split; [reflexivity|exact E]]. intros H. destruct H as (y & [= <-] & E); [|exact E]. exact (given_placed _ _ _ R _ A I). }
  unfold TransactionLink. rewrite (says_convs _ _ _ _ _ R). split.
  - intros (s1 & E & H) g I. rewrite Q in E. injection E as <-. apply (L _ I), H. now apply in_map.
  - intros H. exists s. split; [exact Q|]. intros v I. apply in_map_iff in I as (g & <- & I). now apply (L _ I), H.
Qed.
Lemma one_answer e h : Realizes e h -> Closes h.
Proof.
  intros R l1 v l2 v' E I T _. exfalso. rewrite (says_convs _ _ _ _ _ R) in E. pose proof (sh_one _ _ _ _ (shape_of _ _ _ _ _ R)) as N. apply (f_equal (map cv_to)) in E. rewrite map_map in E. cbn [TRMake.done_conv cv_to] in E. change (map (fun x => gv_to x) (x_given e)) with (map gv_to (x_given e)) in E. rewrite E, map_app in N. cbn [map] in N. apply NoDup_remove_2 in N. apply N, in_or_app. right. rewrite <- T. now apply in_map.
Qed.
(** In step: every answer went to the exchange that its response was read
    for, and is of the kind that was read.  Operation, content, coding,
    lengths and fields are not in it. *)
Theorem sync_is e h : Realizes e h -> (Sync h <-> forall g, In g (x_given e) -> matched e g /\ SameKind (done_conv e g)).
Proof.
  intros R. split.
  - intros [_ J [Ph _ _] _ _] g I. split; [exact (proj1 (attribution_is _ _ _ P _ _ R) J _ I)|]. apply Ph. rewrite (says_convs _ _ _ _ _ R). now apply in_map.
  - intros H. assert (M : forall g, In g (x_given e) -> matched e g) by (intros g I; exact (proj1 (H _ I))). split; [exact (always_bound _ _ _ P _ _ R)|now apply (attribution_is _ _ _ P _ _ R)| |now apply (link_is _ _ R)|exact (always_grounded _ _ _ P _ _ R)].
    split; [|exact (one_answer _ _ R)|intros c; exact (never_switched _ _ _ R)]. intros v I. rewrite (says_convs _ _ _ _ _ R) in I. apply in_map_iff in I as (g & <- & I). exact (proj2 (H _ I)).
Qed.
Theorem sync_one e h h' : Realizes e h -> Realizes e h' -> Sync h -> Sync h'.
Proof. intros R R' S. apply (sync_is _ _ R'). exact (proj1 (sync_is _ _ R) S). Qed.
Theorem desync_is e h : Realizes e h -> (Desync Realizes e <-> ~ Sync h).
Proof. intros R. split; [intros N S; apply N; now exists h|]. intros N (h' & R' & S). exact (N (sync_one _ _ _ R' R S)). Qed.
(** The reference of before is this and the part on what is told. *)
Theorem good_in_step e h : Realizes e h -> (Good h <-> Sync h /\ Representation h /\ FieldSemantics h).
Proof.
  intros R. split.
  - intros G. pose proof G as (_ & _ & T & _). apply transformation_split in T as (_ & Rp & Fs). split; [|auto]. apply (sync_is _ _ R). intros g I. destruct (proj1 (good_is _ _ _ P _ _ R) G _ I) as [M F]. split; [exact M|]. exact (proj1 (proj1 (faithful_split _) F)).
  - intros ([B J S L E] & Rp & Fs). split; [exact B|]. split; [exact J|]. split; [|exact E]. apply transformation_split. split; [exact (ps_phase _ S)|auto].
Qed.

(** ** Against v0.2 (TR73) *)
Section V02.
Local Abbreviation see := (TRMakeObs.see jobs site).
Lemma told_kind v : ~ Misinformed (cv_in v) (cv_out v) -> SameKind v.
Proof.
  intros N. unfold SameKind. assert (K : {vrole (cv_in v) = vrole (cv_out v)} + {vrole (cv_in v) <> vrole (cv_out v)}) by decide equality. destruct K as [K|K]; [exact K|]. exfalso. apply N. exists Kind, (Is (vrole (cv_in v))), (Is (vrole (cv_out v))). repeat split; [congruence|intros []].
Qed.
(** No desync escapes: whatever is out of step is a conflict of v0.2, of
    any gateway, and a Safe observation is of an execution in step.  None
    of the conditions of [TRMakeJudge.Usual] is asked. *)
Theorem desync_conflict e seal : Reached e -> Desync Realizes e -> UFinalI.FConf (see e seal).
Proof.
  intros (h & R) D. apply (desync_is _ _ R) in D. pose proof (shape_of _ _ _ _ _ R) as Sh. apply (fconf_is _ _ _ P _ Sh). destruct (bad_or_fits jobs site e) as [B|K]; [exact B|]. exfalso. apply D, (sync_is _ _ R). intros g I. destruct (K _ I) as (M & N & _). split; [exact M|exact (told_kind _ N)].
Qed.
Theorem safe_in_step e : Named jobs e -> Reached e -> UFinalI.FSafe (see e false) -> TRMakeObs.Settled e /\ InStep Realizes e.
Proof.
  intros Nm (h & R) F. pose proof (shape_of _ _ _ _ _ R) as Sh. apply (fsafe_is _ _ _ P _ Sh Nm) in F as [St F]. split; [exact St|]. exists h. split; [exact R|]. apply (sync_is _ _ R). intros g I. destruct (F _ I) as (M & N & _). split; [exact M|exact (told_kind (done_conv e g) N)].
Qed.
(** The other way round it finds more: a conflict in an execution that is
    in step is one on what is told, or on a length. *)
Theorem conflict_in_step e h seal : Realizes e h -> Sync h -> (UFinalI.FConf (see e seal) <-> exists g, In g (x_given e) /\ (Misinformed (cv_in (done_conv e g)) (cv_out (done_conv e g)) \/ TRMakeObs.len_of jobs site e g = UConvR3.CConflict)).
Proof.
  intros R S. rewrite (fconf_is _ _ _ P _ (shape_of _ _ _ _ _ R)). split.
  - intros (g & I & [N|B]); [destruct (N (proj1 (proj1 (sync_is _ _ R) S _ I)))|exists g; auto].
  - intros (g & I & B). exists g. auto.
Qed.
(** Where the gateway keeps the kinds, it is one part of v0.2's conflicts
    that says it, the part on who was given what; and that part does not
    need to know what the responses of the origin were ([known]). *)
Theorem assoc_core e known : Reached e -> (forall g, In g (x_given e) -> SameKind (done_conv e g)) -> (UFinalI.FConfA (TRMakeObs.see_ jobs site known e false) <-> Desync Realizes e).
Proof.
  intros (h & R) K. pose proof (shape_of _ _ _ _ _ R) as Sh. rewrite (desync_is _ _ R), (sync_is _ _ R). split.
  - intros [C|[C|[C|C]]] S.
    + apply (assoc_is _ _ _ P known _ Sh) in C as (g & I & N). exact (N (proj1 (S _ I))).
    + exact (no_orphan _ _ _ P known _ Sh C).
    + destruct (dup_wrong _ _ _ known _ Sh C) as (g & I & N). exact (N (proj1 (S _ I))).
    + destruct (mis_wrong _ _ known _ C) as (g & I & N). exact (N (proj1 (S _ I))).
  - intros N. left. apply (assoc_is _ _ _ P known _ Sh). destruct (Forall_Exists_dec (matched e) (fun g => ltac:(unfold matched; decide equality; apply Nat.eq_dec)) (x_given e)) as [F|F].
    + exfalso. apply N. intros g I. rewrite Forall_forall in F. auto.
    + apply Exists_exists in F as (g & I & M). exists g. auto.
Qed.
End V02.
End System.

(** ** Other content, other sites, the same verdict (TR68) *)
(** Which answer went where, from which response, and the kinds. *)
Definition route jobs site (e : ex) (g : give) := (gv_to g, gv_from g, vrole (h1rsp (jobr jobs site (from_job e g))), vrole (h1rsp (gv_out g))).
Lemma routes_step jobs jobs' site site' able able' (P : Proper jobs site) (P' : Proper jobs' site') e e' h h' : TRMake.Realizes jobs site able e h -> TRMake.Realizes jobs' site' able' e' h' -> x_sent e = x_sent e' -> map (route jobs site e) (x_given e) = map (route jobs' site' e') (x_given e') -> Sync h -> Sync h'.
Proof.
  intros R R' Es Eg S. apply (sync_is _ _ _ P' _ _ R'). intros g' I'. apply (in_map (route jobs' site' e')) in I'. rewrite <- Eg in I'. apply in_map_iff in I' as (g & E & I). destruct (proj1 (sync_is _ _ _ P _ _ R) S _ I) as [M K].
  unfold route in E. injection E as E1 E2 E3 E4. unfold matched, SameKind in *. cbn [TRMake.done_conv cv_in cv_out] in *. rewrite <- Es, <- E1, <- E2. split; [exact M|]. cbn [h1rsp vrole] in *. congruence.
Qed.
(** Two executions, of two systems even: other requests, other responses
    of the origin, other gateways.  If the same exchanges were sent in the
    same order, and the same answers went to them from the same responses
    in place, of the same kinds, then both are Desync or neither is. *)
Theorem same_routes jobs jobs' site site' able able' e e' : Proper jobs site -> Proper jobs' site' -> TRMake.Reached jobs site able e -> TRMake.Reached jobs' site' able' e' ->
  x_sent e = x_sent e' -> map (route jobs site e) (x_given e) = map (route jobs' site' e') (x_given e') -> (Desync (TRMake.Realizes jobs site able) e <-> Desync (TRMake.Realizes jobs' site' able') e').
Proof.
  intros P P' (h & R) (h' & R') Es Eg. rewrite (desync_is _ _ _ P _ _ R), (desync_is _ _ _ P' _ _ R'). split; intros N S; apply N.
  - exact (routes_step _ _ _ _ _ _ P' P _ _ _ _ R' R (eq_sym Es) (eq_sym Eg) S).
  - exact (routes_step _ _ _ _ _ _ P P' _ _ _ _ R R' Es Eg S).
Qed.

(** ** The final observation settles it (TR70)
    [TRMakeEx.no_final_judge]: it does not settle [Good].  It does settle
    [Sync]: what it lacks is all on what was made. *)
Section Seen.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Hypothesis Fin : forall q, In q jobs -> 200 <= rsp_status (site q).
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
Local Abbreviation Reached := (TRMake.Reached jobs site able).
Local Abbreviation see := (TRMakeObs.see jobs site).
Lemma maps_both {A B C : Type} (f : A -> B) (g : A -> C) l l' : map f l = map f l' -> map g l = map g l' -> map (fun x => (f x, g x)) l = map (fun x => (f x, g x)) l'.
Proof. revert l'. induction l as [|x l IH]; intros [|x' l'] E F; try discriminate E; [reflexivity|]. cbn in *. injection E as E1 E2. injection F as F1 F2. rewrite E1, F1. f_equal. exact (IH _ E2 F2). Qed.
Lemma final_in e h g : Realizes e h -> In g (x_given e) -> vrole (h1rsp (jobr jobs site (from_job e g))) = QFinal.
Proof.
  intros R I. pose proof (Fin _ (from_in jobs site able e h R _ I)) as L. unfold jobr, h1rsp. cbn [vrole]. now rewrite (proj2 (Nat.ltb_ge _ _) L).
Qed.
Theorem in_step_seen e e' : Reached e -> Reached e' -> see e false = see e' false -> (InStep Realizes e <-> InStep Realizes e').
Proof.
  intros (h & R) (h' & R') E.
  assert (Es : x_sent e = x_sent e') by (rewrite <- (firsts_of (x_sent e) 0), <- (firsts_of (x_sent e') 0); exact (f_equal (fun f => map fst (XTwo.fq (UObsD.od_cut (UObsC.oc_obs (UFinalI.of_c f))))) E)).
  assert (E1 : map (fun g => (gv_to g, gv_from g)) (x_given e) = map (fun g => (gv_to g, gv_from g)) (x_given e')).
  { pose proof (f_equal (fun f => map (fun b => (UBegun.b_stream b, match UBegun.b_src b with UBegun.BRelay k _ => k | _ => 0 end)) (UObsD.od_begun (UObsC.oc_obs (UFinalI.of_c f)))) E) as X. cbn in X. rewrite !map_map in X. exact X. }
  assert (E2 : map (fun g => vrole (h1rsp (gv_out g))) (x_given e) = map (fun g => vrole (h1rsp (gv_out g))) (x_given e')).
  { pose proof (f_equal (fun f => map (fun b => vrole (XOne.wv b)) (XOne.w (XOne.rsp (XTwo.ta (UObsD.od_cut (UObsC.oc_obs (UFinalI.of_c f))))))) E) as X. cbn in X. unfold told_ in X. rewrite !map_map in X. exact X. }
  assert (K : forall e h, Realizes e h -> map (route jobs site e) (x_given e) = map (fun p => (fst (fst p), snd (fst p), QFinal, snd p)) (map (fun g => ((gv_to g, gv_from g), vrole (h1rsp (gv_out g)))) (x_given e))).
  { intros e0 h0 R0. rewrite map_map. apply map_ext_in. intros g I. unfold route. now rewrite (final_in _ _ _ R0 I). }
  assert (Eg : map (route jobs site e) (x_given e) = map (route jobs site e') (x_given e')) by (rewrite (K _ _ R), (K _ _ R'); f_equal; exact (maps_both _ _ _ _ E1 E2)).
  split; intros (h0 & R0 & S); [exists h'|exists h]; (split; [assumption|]).
  - exact (routes_step _ _ _ _ _ _ P P _ _ _ _ R0 R' Es Eg S).
  - exact (routes_step _ _ _ _ _ _ P P _ _ _ _ R0 R (eq_sym Es) (eq_sym Eg) S).
Qed.
Theorem final_judge : exists judge : UFinalI.obsF -> Prop, forall e, Reached e -> (judge (see e false) <-> InStep Realizes e).
Proof.
  exists (fun f => exists e, Reached e /\ see e false = f /\ InStep Realizes e). intros e R. split; [|intros S; exists e; auto]. intros (e' & R' & E & S). exact (proj1 (in_step_seen _ _ R' R E) S).
Qed.
End Seen.
