(** * SD-2.1-C (file TRLinkHist): the past desyncs again, with the source
      of every octet (SD21-31)

    The register of SD-2.0-X-A has 22 past units that are a desync, of 13
    mechanisms.  Twelve of these are about where a message ends; the
    thirteenth (PH-42) is a response of one request that is used for
    another.  An execution of the past, as a list of events, is not changed
    here; it is given the sources, [Enriched].

    - [Said_wrong], [past_wrong]: each of the twelve is a [D_message].
      The proofs are those of [TRHistDesync], whose statements have only
      [Desync];
    - [past_stands]: so whatever the sources are and whatever is used, and
      whatever the server is bound to take, it is a desync of SD 2.1;
    - [past_runs]: the executions of the register, one by one;
    - [foreign]: PH-42 with any connection: an octet made for one request
      and used for another; [order_stands]: its four executions, with the
      sources that their own events of generation have ([told_by]);
    - [enrich], [owned_fine]: the controls.  Where every octet that is
      filed was made for the request that it is filed for, SD 2.1 has a
      desync only if SD 2.0 has one; [controls_stand]: the controls of the
      register, one by one; [view_stands]: another request read in the
      same octets changes no verdict, with any sources;
    - [waits_stand]: a server that waits is one or the other by what it is
      bound to take, which [TRSides.side1] has not and [pledge1] has. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFDuplexEx HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QARecv QABound TRShape TRUnits TRSpots TRRelay TRSides TRLink TRLinks TREnds TRBook TRCommon TRHop TRDesync TRPledge TRHistMech TRHistOut TRHistEx TRHistView TRHistPart HXWrite HXWriteEx TRHistAny TRHistAnyEx TRHistDesync TRHistRsp HXReply HXOrder HXOrderEx TRHistOrder TRHistMade.
From FvHttp Require TRMade1 TRHistSame TRHistCover TRLinkOld TRLinkNine TRPassEx TRTalk HFExpectConnEx TRRelock TRHistAnyH2 TRHistH2 QAPair HFXProxy.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The twelve mechanisms, each a desync of the message *)
Definition Said_wrong (t : list xev) : Prop := D_message (deeds1 t).
Theorem other_end_m t b y z : Links t b -> Taken_to t y z -> qi_at y < z -> z <> past y -> Said_wrong t.
Proof.
  intros R (Iy & i & q & m & due & Ie) L Nz. destruct (begun_strict _ _ _ R Iy) as (cl & Nt & _). apply In_nth_error in Iy as (n & Ny). apply in_split in Ie as (t1 & t2 & E).
  assert (E' : t = (t1 ++ [XsTake i (Took q) (qi_at y) z m due]) ++ t2) by (rewrite <- app_assoc; exact E).
  pose proof R as R'. rewrite E' in R'. destruct (links_split _ _ _ R') as (b1 & R1). pose proof (H_take t _ _ _ _ _ E' (take_got _ _ _ _ _ _ _ _ R1 L)) as G. replace (qi_at y + (z - qi_at y)) with z in G by lia.
  assert (T0 : 0 < len (qi_text y)) by (destruct (qi_text y); [now destruct Nt|cbn; lia]). pose proof (H_ask t _ _ Ny) as P. fold (past y) in P.
  destruct (Nat.lt_ge_cases z (past y)) as [K|K]; [exact (DM_short _ _ _ _ _ _ P G K)|]. refine (DM_long _ _ _ _ _ _ P G _). unfold past in *. lia.
Qed.
Lemma headed_end t y z : In y (begun t) -> (exists rest, Headed (qi_text y) rest /\ rest <> [] /\ z + len rest = past y) -> qi_at y < z /\ z <> past y.
Proof.
  intros _ (rest & H & N & E). destruct (headed_cut _ _ H) as (h & Et & Nh). unfold past in *. rewrite Et, length_app in *. destruct h; [now destruct Nh|]. destruct rest; [now destruct N|]. cbn [length] in *. lia.
Qed.
Theorem head_only_m t b y z : Links t b -> Head_only t y z -> Said_wrong t.
Proof. intros R [T Re _]. destruct (headed_end _ _ _ (proj1 T) Re) as [L N]. exact (other_end_m _ _ _ _ R T L N). Qed.
Theorem length_unread_m t b : Links t b -> M_length_unread t -> Said_wrong t.
Proof. intros R (y & z & _ & _ & H). exact (head_only_m _ _ _ _ R H). Qed.
Theorem pause_m t b : Links t b -> M_pause t -> Said_wrong t.
Proof. intros R (y & z & t1 & t2 & i & q & m & due & _ & H & _). exact (head_only_m _ _ _ _ R H). Qed.
Theorem coding_unknown_m t b : Links t b -> M_coding_unknown t -> Said_wrong t.
Proof. intros R (y & z & _ & _ & H). exact (head_only_m _ _ _ _ R H). Qed.
Theorem radix_m t b : Links t b -> M_radix t -> Said_wrong t.
Proof.
  intros R (y & z & v & rest & _ & _ & H & _ & T & E & L & _). destruct (headed_cut _ _ H) as (h & Et & Nh). unfold past in E. rewrite Et, length_app in E. assert (0 < len h) by (destruct h; [now destruct Nh|cbn; lia]).
  refine (other_end_m _ _ _ _ R T _ _); [lia|unfold past; rewrite Et, length_app; lia].
Qed.
(** The abstract mechanisms, and their two ends met. *)
Theorem inside_m t b : Links t b -> M_inside t -> Said_wrong t.
Proof. intros R (y & z & T & L & _). exact (other_end_m _ _ _ _ R T ltac:(lia) ltac:(lia)). Qed.
Theorem beyond_m t b : Links t b -> M_beyond t -> Said_wrong t.
Proof. intros R (y & y' & z & T & N & _ & _ & L). refine (other_end_m _ _ _ _ R T _ _); [|lia]. unfold past in L. lia. Qed.
Lemma file_there t i r a z fin m : In (XcRead i r a z fin m) t -> a < z -> deeds1 t (Got false a z true).
Proof. intros I L. refine (H_read t i a z fin (switched m) _ L). unfold files_. apply in_flat_map. exists (XcRead i r a z fin m). split; [exact I|now left]. Qed.
Lemma given_there t g : In g (gens t) -> deeds1 t (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_).
Proof. rewrite <- gives_gens, in_map_iff. intros ([[g' l] s] & E & I). cbn in E. subst g'. exact (H_reply_out t _ _ _ I). Qed.
Theorem over_read_m t i r a g : Over_read t i r a g -> Said_wrong t.
Proof. intros (z & fin & m & Ie & Ig & A & W). exact (DM_across _ _ _ _ _ _ _ _ (given_there _ _ Ig) (file_there _ _ _ _ _ _ _ Ie ltac:(lia)) A W). Qed.
Theorem head_length_m t : M_head_length t -> Said_wrong t.
Proof. intros (i & r & g & g' & _ & _ & _ & H). exact (over_read_m _ _ _ _ _ H). Qed.
Theorem interim_open_m t : M_interim_open t -> Said_wrong t.
Proof. intros (i & r & g & g' & _ & _ & _ & H). exact (over_read_m _ _ _ _ _ H). Qed.
Theorem read_past_m t : M_over_read t -> Said_wrong t.
Proof. intros (i & r & g & g' & _ & _ & H). exact (over_read_m _ _ _ _ _ H). Qed.
Theorem read_short_m t g z : Read_short t g z -> Said_wrong t.
Proof. intros (i & r & fin & m & Ig & Ie & L). exact (DM_short _ _ _ _ _ _ (given_there _ _ Ig) (file_there _ _ _ _ _ _ _ Ie ltac:(lia)) (proj2 L)). Qed.
Theorem second_inside_m t : M_second_inside t -> Said_wrong t.
Proof. intros (g & z & i & r & z' & fin & m & H & _). exact (read_short_m _ _ _ H). Qed.

(** ** Messages that break the rules *)
Section Any.
Variables (w : wrule) (h : krule) (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation run := (WRun w h r c d).
Lemma apart_m t b y i q z m due : run t b -> In y (begun t) -> In (XsTake i (Took q) (qi_at y) z m due) t -> qi_at y < z -> qi_text y <> [] -> z <> past y -> Said_wrong t.
Proof.
  intros R Iy Ie L Nt Nz. apply In_nth_error in Iy as (n & Ny). apply in_split in Ie as (t1 & t2 & E). assert (E' : t = (t1 ++ [XsTake i (Took q) (qi_at y) z m due]) ++ t2) by (rewrite <- app_assoc; exact E).
  pose proof R as R'. rewrite E' in R'. destruct (write_split _ _ _ _ _ _ _ _ R') as (b1 & R1). pose proof (H_take t _ _ _ _ _ E' (write_got _ _ _ _ _ _ _ _ _ _ _ _ _ R1 L)) as G. replace (qi_at y + (z - qi_at y)) with z in G by lia.
  assert (T0 : 0 < len (qi_text y)) by (destruct (qi_text y); [now destruct Nt|cbn; lia]). pose proof (H_ask t _ _ Ny) as P. unfold past in Nz.
  destruct (Nat.lt_ge_cases z (qi_at y + len (qi_text y))) as [K|K]; [exact (DM_short _ _ _ _ _ _ P G K)|]. refine (DM_long _ _ _ _ _ _ P G _). lia.
Qed.
Theorem two_ends_m t b y A B : run t b -> Two_ends t y A B -> Said_wrong t.
Proof. intros R (_ & z & x & (Iy & i & q & m & due & Ie) & _ & Nt & L & Nz). exact (apart_m _ _ _ _ _ _ _ _ R Iy Ie L Nt Nz). Qed.
Theorem cl_te_m t b : run t b -> M_cl_te t -> Said_wrong t.
Proof. intros R (y & ln & tr & _ & _ & H). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem te_cl_m t b : run t b -> M_te_cl t -> Said_wrong t.
Proof. intros R (y & ln & tr & B & _ & _ & H). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem te_te_m t b : run t b -> M_te_te t -> Said_wrong t.
Proof. intros R (y & ln & tr & ln' & tr' & _ & H). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem header_m t b : run t b -> M_header t -> Said_wrong t.
Proof. intros R (y & H). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem length_short_m t b : run t b -> M_length_short t -> Said_wrong t.
Proof. intros R (y & _ & H & _). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem pieces_unmeant_m t b : run t b -> M_pieces_unmeant t -> Said_wrong t.
Proof. intros R (y & ln & tr & _ & H). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem length_long_m t b : run t b -> M_length_long t -> Said_wrong t.
Proof. intros R (y & y' & z & _ & H & _). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem early_m t b : run t b -> M_early t -> Said_wrong t.
Proof. intros R (y & y' & z & t1 & t2 & g & cl & _ & _ & H & _). exact (two_ends_m _ _ _ _ _ R H). Qed.
Theorem two_in_one_m t b : run t b -> M_two_in_one t -> Said_wrong t.
Proof.
  intros R (y & u1 & u2 & q1 & q2 & i & j & m & m' & due & due' & c1 & c2 & Iy & E & U1 & U2 & T & _). pose proof (octets_some _ _ _ _ U1) as L1. pose proof (octets_some _ _ _ _ U2) as L2.
  refine (apart_m _ _ _ _ _ _ _ _ R Iy T _ _ _); [lia|rewrite E; destruct u1; [cbn in L1; lia|discriminate]|unfold past; rewrite E, length_app; lia].
Qed.
End Any.
Theorem unframed_m t : M_unframed t -> Said_wrong t.
Proof. intros H. exact (second_inside_m _ (unframed_inside _ H)). Qed.

(** The twelve, with the executions of any rules that the register has
    them in. *)
Inductive Past (t : list xev) : Prop :=
| P_links b : Links t b -> M_length_unread t \/ M_pause t \/ M_coding_unknown t \/ M_radix t \/ M_inside t \/ M_beyond t -> Past t
| P_written w h r c d b : WRun w h r c d t b -> M_cl_te t \/ M_te_cl t \/ M_te_te t \/ M_header t \/ M_length_short t \/ M_pieces_unmeant t \/ M_length_long t \/ M_early t \/ M_two_in_one t -> Past t
| P_given : M_head_length t \/ M_interim_open t \/ M_over_read t \/ M_second_inside t \/ M_unframed t -> Past t.
Theorem past_wrong t : Past t -> Said_wrong t.
Proof.
  intros [b L M|w h r c d b R M|M].
  - destruct M as [M|[M|[M|[M|[M|M]]]]]; [eapply length_unread_m|eapply pause_m|eapply coding_unknown_m|eapply radix_m|eapply inside_m|eapply beyond_m]; eauto.
  - destruct M as [M|[M|[M|[M|[M|[M|[M|[M|M]]]]]]]]; [eapply cl_te_m|eapply te_cl_m|eapply te_te_m|eapply header_m|eapply length_short_m|eapply pieces_unmeant_m|eapply length_long_m|eapply early_m|eapply two_in_one_m]; eauto.
  - destruct M as [M|[M|[M|[M|M]]]]; [eapply head_length_m|eapply interim_open_m|eapply read_past_m|eapply second_inside_m|eapply unframed_m]; eauto.
Qed.

(** ** The verdict of SD 2.1 on given events *)
Section Judge.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Import TRMade1.
(** With what the server is bound to take under [r], [cc], [sc]. *)
Definition Judged (e : list rev1) : Prop := Desync_on (pledge1 r cc sc e).
Lemma pledged_plain c d : pledged_deeds r cc sc c d -> TRSpots.plain d.
Proof. intros [[d0 M W|g q _ F|g _ F]|(a & n & _ & ->)]; [destruct d0; try discriminate M; try exact I; inversion W|destruct F|destruct F|exact I]. Qed.
Lemma judged_is e : Judged e <-> Desync (pledged_deeds r cc sc (conn e)) \/ Strays (pledged_deeds r cc sc (conn e)) (fun _ => Takes e) (Made_for e) (Made_none e).
Proof. unfold Judged, Desync_on. cbn [pledge1 s_deeds s_takes s_for s_none s_took s_unsent]. rewrite (spots_desync _ _ _ _ (pledged_plain (conn e))), desync_u_is. split; [intros [[D|(? & ? & ? & [] & _)]|D]; auto|intros [D|D]; auto]. Qed.
Theorem said_stands e : Said_wrong (conn e) -> Judged e.
Proof.
  intros D. apply judged_is. left. left. refine (message_less _ _ _ D). intros d P H. left. constructor; [now destruct d|exact H].
Qed.
Theorem past_stands t : Past t -> forall e, conn e = t -> Judged e.
Proof. intros P e E. apply said_stands. rewrite E. exact (past_wrong t P). Qed.

(** *** PH-42 *)
Theorem foreign e p n k j : Takes e p n -> Octet e p k -> Right e k j -> Begun1 j (conn e) -> j <> n -> Judged e.
Proof.
  intros T O M B N. apply judged_is. right. exists tt, p, n. split; [exact T|]. right. unfold Begun1 in B. destruct (nth_error (begun (conn e)) j) as [y|] eqn:Y; [|apply nth_error_None in Y; lia].
  exists (true, qi_at y), j. split; [exists k, j, y; auto|]. split; [apply asked1; eauto|exact N].
Qed.

(** ** Sources given to a connection *)
(** What [TRMade1.RRun] asks of the sources and the uses, without its
    rule for the connection: the past executions have other rules, and
    there [conn e] has a run of its own. *)
Inductive Told : list rev1 -> Prop :=
| T_here : Told []
| T_make t src : Told t -> (forall j, src = Some j -> Begun1 j (conn t)) -> Told (t ++ [RMake src])
| T_write t v ks : Told t -> len ks = len v -> Forall (fun k => k < len (makes t)) ks -> Told (t ++ [RWrite v ks])
| T_of t e : Told t -> writes e = false -> Told (t ++ [ROf e])
| T_take t p n : Told t -> (exists i, Filed_as (conn t) p i) -> Begun1 n (conn t) -> Told (t ++ [RTake p n]).
Theorem run_told e b : RRun r cc sc e b -> Told e.
Proof. induction 1; [constructor|now constructor..]. Qed.
Definition src_of (l : list (option nat)) (p : nat) : option nat := nth p l None.
Definition uses (t : list xev) : list rev1 := flat_map (fun f => let '(i, a, z, _, _) := f in map (fun p => RTake p i) (seq a (z - a))) (files_ t).
Definition enrich (l : list (option nat)) (t : list xev) : list rev1 := lift (src_of l) t ++ uses t.
Lemma uses_quiet t : conn (uses t) = [] /\ labels (uses t) = [] /\ makes (uses t) = [].
Proof.
  unfold uses. induction (files_ t) as [|[[[[i a] z] f] s] l IH]; [auto|]. cbn [flat_map]. rewrite conn_app, labels_app, makes_app. destruct IH as (-> & -> & ->). rewrite !app_nil_r.
  induction (seq a (z - a)) as [|p q IH]; [auto|exact IH].
Qed.
Lemma enrich_conn l t : conn (enrich l t) = t.
Proof. unfold enrich. rewrite conn_app, (proj1 (uses_quiet t)), app_nil_r. apply lifts_conn. Qed.
Lemma enrich_takes l t p n : Takes (enrich l t) p n <-> Filed_as t p n.
Proof.
  unfold Takes, enrich, Filed_as. rewrite in_app_iff. unfold uses. rewrite in_flat_map. split.
  - intros [I|([[[[i a] z] f] s] & F & I)]; [destruct (lift_takes _ _ _ _ I)|]. apply in_map_iff in I as (q & E & I). injection E as -> ->. apply in_seq in I. exists a, z, f, s. split; [exact F|lia].
  - intros (a & z & f & s & F & L). right. exists (n, a, z, f, s). split; [exact F|]. apply in_map_iff. exists p. split; [reflexivity|]. apply in_seq. lia.
Qed.
Lemma enrich_octet l t p k : Octet (enrich l t) p k -> k = p /\ p < wrote_ t.
Proof.
  unfold Octet, enrich. destruct (uses_quiet t) as (_ & U & _). rewrite labels_app, U, app_nil_r. unfold lift. rewrite (proj1 (lifts_labels (src_of l) t 0)). intros N. assert (L : p < wrote_ t) by (rewrite <- (length_seq (wrote_ t) 0); apply nth_error_Some; congruence).
  split; [|exact L]. rewrite nth_error_seq in N. destruct (p <? wrote_ t); [now injection N|discriminate N].
Qed.
Lemma enrich_makes l t k : k < wrote_ t -> nth_error (makes (enrich l t)) k = Some (src_of l k).
Proof.
  intros L. unfold enrich. destruct (uses_quiet t) as (_ & _ & U). rewrite makes_app, U, app_nil_r. unfold lift. rewrite (proj2 (lifts_labels (src_of l) t 0)), nth_error_map, nth_error_seq. apply Nat.ltb_lt in L. now rewrite L.
Qed.
Lemma enrich_there l t p : p < wrote_ t -> Octet (enrich l t) p p.
Proof. intros L. unfold Octet, enrich. destruct (uses_quiet t) as (_ & U & _). rewrite labels_app, U, app_nil_r. unfold lift. rewrite (proj1 (lifts_labels (src_of l) t 0)), nth_error_seq. apply Nat.ltb_lt in L. now rewrite L. Qed.

(** *** Every octet that is filed was made for the request of the file *)
Fixpoint apart_ (l : list nat) : bool := match l with [] => true | x :: l => negb (existsb (Nat.eqb x) l) && apart_ l end.
Lemma apart_one l : apart_ l = true -> forall i j x, nth_error l i = Some x -> nth_error l j = Some x -> i = j.
Proof.
  induction l as [|y l IH]; intros A i j x Ni Nj; [destruct i; discriminate Ni|]. cbn in A. apply andb_true_iff in A as [N A]. apply negb_true_iff in N.
  assert (No : forall k, nth_error l k = Some y -> False) by (intros k Nk; enough (existsb (Nat.eqb y) l = true) by congruence; apply existsb_exists; exists y; split; [exact (nth_error_In _ _ Nk)|apply Nat.eqb_refl]).
  destruct i as [|i], j as [|j]; cbn in Ni, Nj; [reflexivity|injection Ni as ->; destruct (No _ Nj)|injection Nj as ->; destruct (No _ Ni)|f_equal; exact (IH A _ _ _ Ni Nj)].
Qed.
Definition owned (l : list (option nat)) (t : list xev) : bool :=
  apart_ (map qi_at (begun t)) && forallb (fun f => let '(i, a, z, _, _) := f in forallb (fun p => match src_of l p with Some j => j =? i | None => false end) (seq a (z - a))) (files_ t).
Lemma owned_right l t p n : owned l t = true -> Filed_as t p n -> src_of l p = Some n.
Proof.
  intros O (a & z & f & s & F & L). unfold owned in O. apply andb_true_iff in O as [_ O]. rewrite forallb_forall in O. specialize (O _ F). cbn in O. rewrite forallb_forall in O. specialize (O p ltac:(apply in_seq; lia)).
  destruct (src_of l p) as [j|]; [|discriminate O]. apply Nat.eqb_eq in O. now subst.
Qed.
Lemma owned_calm l t : owned l t = true -> ~ Desync (pledged_deeds r cc sc t) -> ~ Judged (enrich l t).
Proof.
  intros O N J. apply judged_is in J. rewrite enrich_conn in J. destruct J as [D|(x & p & n & T & S)].
  - exact (N D).
  - apply enrich_takes in T. pose proof (owned_right _ _ _ _ O T) as Own. destruct S as [(k & Oc & M)|(q & j & (k & j0 & y & Oc & M & B & ->) & A & Ne)].
    + destruct (enrich_octet _ _ _ _ Oc) as [-> L]. rewrite enrich_makes in M by exact L. congruence.
    + destruct (enrich_octet _ _ _ _ Oc) as [-> L]. unfold Right in M. rewrite enrich_makes in M by exact L. rewrite enrich_conn in B. apply asked1 in A as (y' & B' & E). injection E as E.
      unfold owned in O. apply andb_true_iff in O as [Ap _]. apply Ne. transitivity j0; [|congruence]. apply (apart_one _ Ap _ _ (qi_at y)); [rewrite nth_error_map, B'; cbn; now rewrite E|now rewrite nth_error_map, B].
Qed.
Theorem owned_fine l t : owned l t = true -> ~ Desync (deeds_ r cc sc t) -> ~ Judged (enrich l t).
Proof. intros O N. apply (owned_calm _ _ O). intros D. apply N. refine (desync_more _ _ _ D). intros d [[d0 _ W|g q _ F|g _ F]|H]; [now left|destruct F|destruct F|now right]. Qed.
(** *** The sources are of requests that were there *)
Lemma told_makes t (f : nat -> option nat) l : Told t -> (forall p j, In p l -> f p = Some j -> Begun1 j (conn t)) -> Told (t ++ map (fun p => RMake (f p)) l).
Proof.
  revert t. induction l as [|x l IH]; intros t R B; [cbn; now rewrite app_nil_r|]. cbn [map]. change (RMake (f x) :: map (fun p => RMake (f p)) l) with ([RMake (f x)] ++ map (fun p => RMake (f p)) l). rewrite app_assoc. apply IH.
  - constructor; [exact R|]. intros j E. exact (B x j (or_introl eq_refl) E).
  - intros p j I E. rewrite conn_app. apply begun1_more. exact (B p j (or_intror I) E).
Qed.
Theorem told_lift src c : Ready src c -> Told (lift src c).
Proof.
  induction c as [|e c IH] using rev_ind; intros Rd; [constructor|]. unfold lift. rewrite lifts_app. cbn [lifts Nat.add]. rewrite app_nil_r. destruct (lifts_labels src c 0) as [La Ma].
  assert (T : Told (lifts src 0 c)) by (apply IH; intros c1 v c2 p j -> L; apply (Rd c1 v (c2 ++ [e])); [now rewrite <- app_assoc|exact L]).
  destruct (writes e) eqn:W; [|destruct e; try discriminate W; now constructor]. destruct e; try discriminate W. cbn [lift1]. rewrite app_assoc. constructor.
  - apply told_makes; [exact T|]. intros p j I E. apply in_seq in I. rewrite lifts_conn. exact (Rd c _ [] p j eq_refl I E).
  - apply length_seq.
  - apply Forall_forall. intros k I. apply in_seq in I. rewrite makes_app, makes_makes, Ma, length_app, !length_map, !length_seq. lia.
Qed.
Fixpoint readyb (src : nat -> option nat) (n m : nat) (c : list xev) : bool := match c with [] => true | e :: c =>
  match e with XsWrite v => forallb (fun p => match src p with Some j => j <? m | None => true end) (seq n (len v)) | _ => true end && readyb src (n + wrote_ [e]) (m + len (ev_begun e)) c end.
Lemma readyb_right src c : forall n m c1 v c2 p j, readyb src n m c = true -> c = c1 ++ XsWrite v :: c2 -> n + wrote_ c1 <= p < n + wrote_ c1 + len v -> src p = Some j -> j < m + len (begun c1).
Proof.
  induction c as [|e c IH]; intros n m c1 v c2 p j R E L S; [destruct c1; discriminate E|]. cbn [readyb] in R. apply andb_true_iff in R as [R1 R2]. destruct c1 as [|e1 c1]; cbn [app] in E; injection E as -> E.
  - change (wrote_ []) with 0 in L. rewrite forallb_forall in R1. specialize (R1 p ltac:(apply in_seq; lia)). rewrite S in R1. apply Nat.ltb_lt in R1. lia.
  - change (e1 :: c1) with ([e1] ++ c1) in *. rewrite wrote_app in L. rewrite begun_app, length_app. pose proof (IH _ _ c1 v c2 p j R2 E ltac:(lia) S) as K. unfold begun at 1. cbn [flat_map]. rewrite app_nil_r. lia.
Qed.
Definition there (l : list (option nat)) (t : list xev) : bool := readyb (src_of l) 0 0 t && forallb (fun f => let '(i, _, _, _, _) := f in i <? len (begun t)) (files_ t).
Theorem told_enrich l t : there l t = true -> Told (enrich l t).
Proof.
  intros H. apply andb_true_iff in H as [Rd F]. rewrite forallb_forall in F. unfold enrich.
  assert (T : Told (lift (src_of l) t)) by (apply told_lift; intros c1 v c2 p j E L S; exact (readyb_right _ _ 0 0 _ _ _ _ _ Rd E L S)).
  assert (K : forall us e, Told e -> conn e = t -> (forall x, In x us -> exists p i, x = RTake p i /\ Filed_as t p i /\ i < len (begun t)) -> Told (e ++ us)).
  { induction us as [|x us IH]; intros e Te Ce H; [now rewrite app_nil_r|]. change (x :: us) with ([x] ++ us). rewrite app_assoc. destruct (H x (or_introl eq_refl)) as (p & i & -> & Fi & Bi).
    apply IH; [constructor; [exact Te|exists i; now rewrite Ce|unfold Begun1; now rewrite Ce]|rewrite conn_app, Ce; apply app_nil_r|intros y I; apply H; now right]. }
  apply K; [exact T|apply lifts_conn|]. intros x I. unfold uses in I. apply in_flat_map in I as ([[[[i a] z] f] s] & If & I). apply in_map_iff in I as (p & <- & I). apply in_seq in I. exists p, i. split; [reflexivity|]. split; [exists a, z, f, s; split; [exact If|lia]|]. apply Nat.ltb_lt. exact (F _ If).
Qed.
End Judge.

(** ** The register, one by one *)
(** *** The executions of the twelve *)
Lemma queue_inside : M_inside queue_.
Proof.
  exists (mkQinst 0 p5 t5 0), n5. split; [split; [now left|]; eexists 0, _, _, _; do 7 right; now left|]. split; [split; apply Nat.ltb_lt; vm_compute; reflexivity|].
  exists 1, (Took qb), n_a, Reading, false. split; [do 8 right; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
Definition of_line : list (list xev) := [unread; pause_; radix_; beyond_; head_; interim_; over_; split_; queue_; cl_te_; te_cl_; te_te_; header_; two_one; short_; unmeant_; long_; early_; zero_; coded_].
Theorem past_runs t : In t of_line -> Past t.
Proof.
  assert (L : forall h r c d t, (exists b, QARecv.RRun h r c d t b) -> exists b, Links t b) by (intros h r c d t0 (b & R); exists b; exact (rrun_links _ _ _ _ _ _ R)).
  intros I. repeat (destruct I as [<-|I]); [..|destruct I].
  - destruct (L _ _ _ _ _ unread_run) as (b & K). apply (P_links _ b K). left. exact unread_is.
  - destruct (L _ _ _ _ _ pause_run) as (b & K). apply (P_links _ b K). right; left. exact pause_is.
  - destruct (L _ _ _ _ _ radix_run) as (b & K). apply (P_links _ b K). do 3 right; left. exact radix_is.
  - destruct (L _ _ _ _ _ beyond_run) as (b & K). apply (P_links _ b K). do 5 right. exact beyond_is.
  - apply P_given. left. exact head_is.
  - apply P_given. right; left. exact interim_is.
  - apply P_given. do 2 right; left. exact over_is.
  - apply P_given. do 3 right; left. exact split_is.
  - destruct (L _ _ _ _ _ queue_run) as (b & K). apply (P_links _ b K). do 4 right; left. exact queue_inside.
  - destruct cl_te_run as (b & R). apply (P_written _ _ _ _ _ _ b R). left. exact cl_te_is.
  - destruct te_cl_run as (b & R). apply (P_written _ _ _ _ _ _ b R). right; left. exact te_cl_is.
  - destruct te_te_run as (b & R). apply (P_written _ _ _ _ _ _ b R). do 2 right; left. exact te_te_is.
  - destruct header_run as (b & R). apply (P_written _ _ _ _ _ _ b R). do 3 right; left. exact header_is.
  - destruct two_run as (b & R). apply (P_written _ _ _ _ _ _ b R). do 8 right. exact two_is.
  - destruct short_run as (b & R). apply (P_written _ _ _ _ _ _ b R). do 4 right; left. exact short_is.
  - destruct unmeant_run as (b & R). apply (P_written _ _ _ _ _ _ b R). do 5 right; left. exact unmeant_is.
  - destruct long_run as (b & R). apply (P_written _ _ _ _ _ _ b R). do 6 right; left. exact long_is.
  - destruct early_run as (b & R). apply (P_written _ _ _ _ _ _ b R). do 7 right; left. exact early_is.
  - apply P_given. do 4 right. exact zero_is.
  - apply P_given. do 4 right. exact (proj1 coded_is).
Qed.
(** Also behind HTTP/2, or any other front ([PH-19]-[PH-23]): what the
    intermediary puts on its own connection. *)
Theorem behind_front (F : HFXProxy.front) dn w h r cu su G d0 t s c : Written F dn w h r cu su d0 G t s ->
  M_length_short (HFXProxy.up_ev c t) \/ M_pieces_unmeant (HFXProxy.up_ev c t) \/ M_length_long (HFXProxy.up_ev c t) \/ M_two_in_one (HFXProxy.up_ev c t) -> Past (HFXProxy.up_ev c t).
Proof. intros R M. destruct (written_up _ _ _ _ _ _ _ _ _ _ _ c R) as (b & U & _). apply (P_written _ _ _ _ _ _ b U). tauto. Qed.
Theorem behind_unread (F : HFXProxy.front) dn h r cu su G d0 t s c : QAPair.Joint (F := F) dn (RStep h r cu su) G cu su d0 t s -> M_length_unread (HFXProxy.up_ev c t) -> Past (HFXProxy.up_ev c t).
Proof. intros R M. destruct (TRHistH2.joint_links F dn h r cu su G d0 t s c R) as (b & L). apply (P_links _ b L). now left. Qed.

(** *** PH-42, with the sources that its own events have *)
Definition srcs (t : list oev) : list (option nat) := flat_map (fun x : rinst * (nat * bool) => let '(g, (j, b)) := x in repeat (if b then Some j else None) (len (ri_text g))) (flat_map ev_made t).
(** Every octet of a response has the source that the response has. *)
Definition of_made (t : list oev) : bool := forallb (fun x : rinst * (nat * bool) => let '(g, (j, b)) := x in forallb (fun p => match src_of (srcs t) p, b with Some i, true => i =? j | None, false => true | _, _ => false end) (seq (ri_at g) (len (ri_text g)))) (flat_map ev_made t).
Theorem told_by t g v p : of_made t = true -> Made t g v -> ri_at g <= p < stop g -> src_of (srcs t) p = v.
Proof.
  intros O (j & b & I & ->) L. unfold of_made in O. rewrite forallb_forall in O. specialize (O _ I). cbn in O. rewrite forallb_forall in O. specialize (O p ltac:(apply in_seq; unfold stop in L; lia)).
  destruct (src_of (srcs t) p) as [i|], b; try discriminate O; [apply Nat.eqb_eq in O; now subst|reflexivity].
Qed.
Definition told_ (t : list oev) : list TRMade1.rev1 := enrich (srcs t) (wire t).
Theorem order_stands r cc sc t : In t [crossed_half; crossed; alike_half; alike] -> of_made t = true /\ Told (told_ t) /\ Judged r cc sc (told_ t).
Proof.
  intros I. assert (K : forall t, of_made t = true -> there (srcs t) (wire t) = true -> TRMade1.Filed_as (wire t) 0 0 -> 0 < wrote_ (wire t) -> src_of (srcs t) 0 = Some 1 -> 1 < len (begun (wire t)) -> of_made t = true /\ Told (told_ t) /\ Judged r cc sc (told_ t)).
  { intros t0 O T F L S B. split; [exact O|]. split; [exact (told_enrich _ _ T)|]. apply (foreign r cc sc _ 0 0 0 1); [now apply enrich_takes|now apply enrich_there|unfold TRMade1.Right, told_; rewrite enrich_makes by exact L; now rewrite S|unfold TRMade1.Begun1, told_; now rewrite enrich_conn|discriminate]. }
  assert (F : forall t i a z f s q, nth_error (files_ (wire t)) q = Some (i, a, z, f, s) -> (a <=? 0) && (0 <? z) = true -> i = 0 -> TRMade1.Filed_as (wire t) 0 0) by (intros t0 i a z f s q N L ->; apply andb_true_iff in L as [L1 L2]; apply Nat.leb_le in L1; apply Nat.ltb_lt in L2; exists a, z, f, s; split; [exact (nth_error_In _ _ N)|lia]).
  repeat (destruct I as [<-|I]); [..|destruct I].
  all: apply K; [vm_compute; reflexivity|vm_compute; reflexivity|eapply (F _ _ _ _ _ _ 0); vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity|vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.

(** *** The controls *)
Lemma calm_bound r cc sc t : TRRelock.never_in t = true -> ~ Desync (deeds1 t) -> ~ Desync (deeds_ r cc sc t).
Proof. intros N D X. apply D. refine (desync_more _ _ _ X). intros d [H|(a & n & B & _)]; [exact H|destruct (TRRelock.none_bound r cc sc t a n N B)]. Qed.
(** Each response made for the request of the turn it is written in. *)
Definition in_turn (t : list xev) : list (option nat) := flat_map (fun g => repeat (Some (ri_group g)) (len (ri_text g))) (gens t).
Definition Control (t : list xev) (l : list (option nat)) : Prop := Told (enrich l t) /\ forall r cc sc, ~ Judged r cc sc (enrich l t).
Lemma control t l : there l t = true -> owned l t = true -> (forall r cc sc, ~ Desync (deeds_ r cc sc t)) -> Control t l.
Proof. intros T O N. split; [exact (told_enrich _ _ T)|]. intros r cc sc. exact (owned_fine _ _ _ _ _ O (N r cc sc)). Qed.
Ltac vm := vm_compute; reflexivity.
Theorem order_controls t : In t [straight; ahead; alike_own] -> of_made t = true /\ Control (wire t) (srcs t).
Proof.
  assert (K : forall t, of_made t = true -> there (srcs t) (wire t) = true -> owned (srcs t) (wire t) = true -> TRRelock.never_in (wire t) = true -> ~ Desync (deeds_s t) -> of_made t = true /\ Control (wire t) (srcs t)).
  { intros t0 M T O N D. split; [exact M|]. split; [exact (told_enrich _ _ T)|]. intros r cc sc. apply owned_calm; [exact O|]. intros X. apply D. refine (desync_more _ _ _ X).
    intros d [[d0 B W|g q _ F|g _ F]|(a & n & B & _)]; [apply E_wire; [now destruct d0|exact W]|destruct F|destruct F|destruct (TRRelock.none_bound r cc sc _ a n N B)]. }
  destruct order_fine as (D1 & D2 & D3). intros I. repeat (destruct I as [<-|I]); [..|destruct I]; apply K; first [vm|assumption].
Qed.
(** The same octets read as they were meant, and the units of the register
    that are no desync: [view_], whatever request the server reads there. *)
Definition meant : list (list xev) := [TRHistSame.whole_ q1 (bare q1) u1; TRHistSame.whole_ q2 (bare q2) u2; TRHistSame.whole_ q4 (bare q4) u4; TRHistSame.whole_ q7 q7' u7;
  TRHistSame.whole_ q9 q9 u9; TRHistSame.whole_ q19 q19 u19; TRHistSame.whole_ q20 q20 u20; TRHistCover.two_meant; TRHistCover.late_].
Theorem controls_stand t : In t meant -> Control t (in_turn t).
Proof.
  destruct TRHistCover.meant_split as ((_ & _ & N5) & _), TRHistCover.meant_short as (_ & _ & N6), TRHistCover.meant_pieces as (_ & _ & N7), TRHistCover.meant_long as (_ & _ & N8), TRHistCover.late_answer as (_ & _ & N9).
  pose proof (fun r cc sc => proj1 (TRHistCover.same_bound r cc sc)) as N1. pose proof (fun r cc sc => proj1 (proj2 (TRHistCover.same_bound r cc sc))) as N2.
  pose proof (fun r cc sc => proj1 (proj2 (proj2 (TRHistCover.same_bound r cc sc)))) as N3. pose proof (fun r cc sc => proj2 (proj2 (proj2 (TRHistCover.same_bound r cc sc)))) as N4.
  intros I. repeat (destruct I as [<-|I]); [..|destruct I]; apply control; first [vm|assumption].
Qed.
Theorem view_control q : Control (view_ q) (in_turn (view_ q)).
Proof. apply control; [vm|vm|]. intros r cc sc. apply calm_bound; [vm|exact (view_fine q)]. Qed.
(** *** Another request read in the same octets *)
Section Seen.
Import TRMade1.
Variable f : nat -> request -> request.
Hypothesis Same : forall i q, req_method (f i q) = req_method q.
Definition seen_as (e : list rev1) : list rev1 := map (fun x => match x with ROf x => ROf (ren f x) | x => x end) e.
Lemma seen_conn e : conn (seen_as e) = renamed f (conn e).
Proof. unfold renamed. induction e as [|x e IH]; [reflexivity|]. unfold conn in *. cbn [seen_as map flat_map]. fold (seen_as e). rewrite IH, map_app. now destruct x. Qed.
Lemma seen_rest e : labels (seen_as e) = labels e /\ makes (seen_as e) = makes e /\ forall p n, Takes (seen_as e) p n <-> Takes e p n.
Proof.
  induction e as [|x e (L & M & T)]; [repeat split; intros []|]. unfold labels, makes in *. cbn [seen_as map flat_map]. fold (seen_as e). rewrite L, M. split; [now destruct x|]. split; [now destruct x|].
  intros p n. unfold Takes in *. cbn [In]. rewrite T. destruct x; split; intros [H|H]; auto; discriminate H.
Qed.
(** SD 2.1 gives the same verdict, with any sources and any uses. *)
Theorem view_stands e : Desync_on (side1 (seen_as e)) <-> Desync_on (side1 e).
Proof.
  destruct (seen_rest e) as (L & M & T). assert (W : forall d, wire_deeds (conn (seen_as e)) d <-> wire_deeds (conn e) d).
  { intros d. rewrite seen_conn. split; intros [d0 B H|g q _ F|g _ F]; try (destruct F; fail); (constructor; [exact B|]); [exact (proj1 (same_deeds f _ _ Same) H)|exact (proj2 (same_deeds f _ _ Same) H)]. }
  assert (Fo : forall x p q, Made_for (seen_as e) x p q <-> Made_for e x p q) by (intros x p q; unfold Made_for, Octet, Right; rewrite L, M, seen_conn, begun_same; reflexivity).
  assert (No : forall x p, Made_none (seen_as e) x p <-> Made_none e x p) by (intros x p; unfold Made_none, Octet; rewrite L, M; reflexivity).
  unfold Desync_on. cbn [side1 s_deeds s_takes s_for s_none s_took s_unsent]. rewrite !(spots_desync _ _ _ _ (wire_plain _)), !desync_u_is.
  assert (S : Strays (wire_deeds (conn (seen_as e))) (fun _ => Takes (seen_as e)) (Made_for (seen_as e)) (Made_none (seen_as e)) <-> Strays (wire_deeds (conn e)) (fun _ => Takes e) (Made_for e) (Made_none e)); [|rewrite S; assert (Z : Desync (wire_deeds (conn (seen_as e))) <-> Desync (wire_deeds (conn e))) by (split; apply desync_more; intros d; apply W); rewrite Z; reflexivity].
  split; intros (x & p & n & U & K); exists x, p, n; (split; [now apply T|]); (destruct K as [K|(q & j & A & B & N)]; [left; now apply No|right; exists q, j; split; [now apply Fo|]; split; [now apply W|exact N]]).
Qed.
End Seen.

(** *** A server that waits (SD2-F48) *)
(** What tells here is only what the server is bound to: the same events
    are a desync if it is bound to take too much, and none if not. *)
Theorem waits_stand : (forall n, n = Some 0 \/ n = None -> ~ Judged (sees n) cl2 HFExpectConnEx.px (enrich [] waits)) /\ Judged (sees (Some 7)) cl2 HFExpectConnEx.px (enrich [] waits).
Proof.
  split.
  - intros n N. apply owned_fine; [vm|]. exact (proj1 (proj2 (waits_right n N))).
  - destruct waits_bound as (_ & _ & D & _). apply judged_is. left. rewrite enrich_conn. apply TRLinkOld.one_split in D as [D|D]; [exact D|exfalso].
    destruct (waits_right None (or_intror eq_refl)) as (_ & N & _). apply N. refine (desync_more (deeds1 waits) _ _ _); [intros d H; now left|]. destruct D as [D|D]; [right; left; exact D|right; right; left; exact D].
Qed.

(** ** The sources that SD 2.0 goes by *)
(** SD 2.0 reads the source of a response off the place where it begins.
    [follows]: every octet of it is given the same source.  Then
    [TRLinkOld.Rule_on] holds, so the condition of [TRLinkOld.side_old] is
    met, and the two verdicts are the same ([old_followed]).  [cd_follows]
    has a connection for it. *)
Section Follow.
Import TRMade1.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Theorem told_run e : Told e -> forall b, QARead.Run r cc sc (conn e) b -> RRun r cc sc e b.
Proof.
  assert (Last : forall c x b, QARead.Run r cc sc (c ++ [x]) b -> exists b0, QARead.Run r cc sc c b0 /\ QARead.Step r cc sc b0 x b).
  { intros c x b R. inversion R as [E|c0 b0 e0 b1 R0 S E]; [destruct c; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. }
  induction 1 as [|t src T IH B|t v ks T IH L F|t x T IH W|t p n T IH H B]; intros b R; [inversion R as [E|c0 b0 e0 b1 R0 S E]; [constructor|destruct c0; discriminate E]| | | |]; rewrite conn_app in R; cbn [conn flat_map wire1 app] in R; rewrite ?app_nil_r in R.
  - constructor; auto.
  - apply Last in R as (b0 & R0 & S). econstructor; eauto.
  - apply Last in R as (b0 & R0 & S). econstructor; eauto.
  - constructor; auto.
Qed.
Definition follows (l : list (option nat)) (t : list xev) : bool := apart_ (map qi_at (begun t)) && forallb (fun g => forallb (fun p =>
  match nth_error (bk_back (book_of t)) (ri_at g), src_of l p with Some (Some (a, _)), Some j => match nth_error (map qi_at (begun t)) j with Some a' => a' =? a | None => false end | Some None, None => true | _, _ => false end) (seq (ri_at g) (len (ri_text g)))) (gens t).
Theorem follows_rule l t : follows l t = true -> Uses_filed (enrich l t) /\ Place_rule (enrich l t).
Proof.
  intros H. apply andb_true_iff in H as [Ap H]. rewrite forallb_forall in H. split.
  - intros p n. rewrite enrich_takes, enrich_conn. split; [intros (a & z & f & s & F & L); exact (H_used t _ _ _ _ _ _ F L)|]. intros U. inversion U as [| | | | | | | | | |i a z f s p0 F L|]; subst. now exists a, z, f, s.
  - intros p n k g _ O I L. unfold Old_wrong. rewrite enrich_conn in *. destruct (enrich_octet _ _ _ _ O) as [-> Lt]. unfold Right. rewrite enrich_makes by exact Lt.
    specialize (H _ I). rewrite forallb_forall in H. specialize (H p ltac:(apply in_seq; unfold stop in L; lia)). cbn beta in H.
    assert (G : exists l0 s, In (g, l0, s) (gives_ t)) by (rewrite <- gives_gens in I; apply in_map_iff in I as ([[g' l0] s] & E & I); cbn in E; subst g'; eauto). destruct G as (l0 & s & G).
    destruct (nth_error (bk_back (book_of t)) (ri_at g)) as [[[a m]|]|] eqn:Bk; [| |discriminate H].
    + destruct (src_of l p) as [j|]; [|discriminate H]. destruct (nth_error (map qi_at (begun t)) j) as [a'|] eqn:Nj; [|discriminate H]. apply Nat.eqb_eq in H. subst a'. pose proof Nj as Nj'. rewrite nth_error_map in Nj. destruct (nth_error (begun t) j) as [y|] eqn:Y; [|discriminate Nj]. injection Nj as Ey. split.
      * intros [U|(q & j' & M & A & Ne)] [= ->]; [inversion U; congruence|]. inversion M; subst. assert (E : Some (Some (a0, n0)) = Some (Some (qi_at y, m))) by congruence. injection E as -> _.
        inversion A as [|i y' N' E1| | | | | | | | | |]; subst. apply Ne. apply (apart_one _ Ap _ _ (qi_at y)); [rewrite nth_error_map, N'; cbn; congruence|exact Nj'].
      * intros Ne. right. exists (true, a), j. split; [exact (H_made t _ _ _ _ _ G Bk)|]. split; [rewrite <- Ey; now constructor|]. intros ->. now apply Ne.
    + destruct (src_of l p) as [j|]; [discriminate H|]. split; [discriminate|]. intros _. left. exact (H_unasked t _ _ _ G Bk).
Qed.
Theorem old_followed l t b : Solid r -> QARead.Run r cc sc t b -> there l t = true -> follows l t = true -> (Judged r cc sc (enrich l t) <-> Desync (deeds_ r cc sc t)).
Proof.
  intros So R Th Fo. assert (Rr : RRun r cc sc (enrich l t) b) by (apply told_run; [exact (told_enrich _ _ Th)|now rewrite enrich_conn]).
  rewrite <- (enrich_conn l t) at 2. exact (TRLinkOld.side_old r cc sc So TRTalk.Http1 (enrich l t) (ex_intro _ b Rr) I (follows_rule l t Fo)).
Qed.
End Follow.
Theorem cd_follows : (exists b, QARead.Run (std HFExpectConnEx.px) cl2 HFExpectConnEx.px TRPassEx.Cd b) /\ there (in_turn TRPassEx.Cd) TRPassEx.Cd = true /\ follows (in_turn TRPassEx.Cd) TRPassEx.Cd = true /\ files_ TRPassEx.Cd <> [].
Proof. split; [exact TRLinkNine.cd_run|]. split; [vm|]. split; [vm|]. vm_compute. discriminate. Qed.
