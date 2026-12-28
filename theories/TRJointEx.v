(** * SD-TR: joint histories, right and wrong (TR46, TR48, TR49, TR50, TR51)

    Every history here is [Real]; none is said to be an execution of
    [RTSys], and none of the wrong ones is.

    - [apart_not_joint]: two exchanges on one connection.  All is seen but
      the response that the gateway took.  For each condition some history
      explains what is seen, and no history does for all of them.
    - [end_not_seen]: the same requests, octets, readings and acts; once
      the connection ends before the response is said to be whole, once
      after.  What HCC-X keeps of the hop is the same, and only one is
      right.  [run_ends]: on connections that are HF's executions the
      question does not come up.
    - [coding_unseen], [both_seen]: a representation that the gateway
      made.  With its length on record and not its coding, a good history
      and a wrong one look the same; with both, the fields are judged
      alike.
    - [length_let_pass]: the old length beside a new representation.  Here
      the record is enough: every history that looks like this is wrong.
      The rules let it pass.
    - [new_coding_refused]: a representation in another coding, described
      as it is, is refused by the rule.
    - [out_of_order]: the origin answers its second request first, and the
      gateway hands on the responses by their octets.  That is a good
      history, although by the count of responses each is at the other's
      exchange: that responses come in the order of the requests is asked
      of the hop, not of the attribution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets HFXOctetsEx
  XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint.
From FvHttp Require UHfx UConvR UConvR3 UConvR4 UConvR5 RField5.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Set Default Goal Selector "!".
Local Definition B (s : String.string) : bytes := String.list_byte_of_string s.
Local Abbreviation len := List.length.

(** ** To compute *)
Definition spans_eqb (l l' : list (nat * nat)) : bool := if list_eq_dec (fun a b : nat * nat => ltac:(decide equality; apply Nat.eq_dec)) l l' then true else false.
Definition fact_on (x : fact) : bool := match x with Sent _ c _ _ | Read_ c _ _ _ => c =? 0 | _ => true end.
Definition tiedb (l : list fact) (h : hist) : bool := forallb fact_on l && forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) h && spans_eqb (sent_at 0 l) (begun_spans (wire 0 h)) && spans_eqb (read_at 0 l) (read_spans (wire 0 h)).
Lemma off_wire h c : forallb (fun x => forallb (fun p => fst p =? 0) (tn_wire x)) h = true -> c <> 0 -> wire c h = [].
Proof.
  intros H N. unfold wire. induction h as [|x h IH]; [reflexivity|]. cbn [forallb flat_map] in *. apply andb_true_iff in H as [H1 H2]. rewrite (IH H2), app_nil_r. unfold on_wire. induction (tn_wire x) as [|p l IHl]; [reflexivity|]. cbn [forallb flat_map] in *. apply andb_true_iff in H1 as [H1 H3].
  apply Nat.eqb_eq in H1. rewrite H1, (proj2 (Nat.eqb_neq 0 c)) by congruence. exact (IHl H3).
Qed.
Lemma tiedb_ok l h : tiedb l h = true -> Tied l h.
Proof.
  unfold tiedb. rewrite !andb_true_iff. intros [[[H1 H2] H3] H4] c. destruct (Nat.eq_dec c 0) as [->|N].
  - unfold spans_eqb in *. destruct (list_eq_dec _ _ _) as [E|]; [|discriminate H3]. destruct (list_eq_dec _ (read_at 0 l) _) as [E'|]; [|discriminate H4]. auto.
  - rewrite (off_wire _ _ H2 N). split; unfold sent_at, read_at; clear -H1 N; (induction l as [|x l IH]; [reflexivity|]); cbn [forallb flat_map] in *; apply andb_true_iff in H1 as [H1 H2]; rewrite (IH H2), app_nil_r; destruct x; try reflexivity; cbn in H1; apply Nat.eqb_eq in H1; subst; now rewrite (proj2 (Nat.eqb_neq 0 c)) by congruence.
Qed.
Definition log_of (h : hist) : option (list fact) := option_map st_log (account h).
Fixpoint fits_on (h : hist) (l : list turn) : Prop :=
  match l with [] => True | x :: l => match log_of (h ++ [x]) with Some g => tiedb g (h ++ [x]) = true /\ Forall (Source g (h ++ [x])) (tn_convs x) | None => False end /\ fits_on (h ++ [x]) l end.
Lemma real_on_ l : forall h, Real h -> fits_on h l -> Real (h ++ l).
Proof.
  induction l as [|x l IH]; intros h R; cbn [fits_on]; [now rewrite app_nil_r|]. intros [H F]. change (x :: l) with ([x] ++ l). rewrite app_assoc. apply IH; [|exact F]. unfold log_of in H. destruct (account (h ++ [x])) as [s'|] eqn:E; [|destruct H]. cbn in H. destruct H as [T S].
  destruct R as (s & A). exists s'. apply (Ac_more _ s); [exact A| |now apply tiedb_ok|now apply Forall_forall]. unfold account in E. rewrite deeds_app, play_app in E. pose proof (actual_account _ _ A) as Q. unfold account in Q. rewrite Q, deeds_one in E. exact E.
Qed.
Lemma real_all l : fits_on [] l -> Real l.
Proof. apply (real_on_ l []). exists start. constructor. Qed.
Lemma good_both h : match account h with Some s => judgeb s && negb (misreadb (deeds h)) | None => false end = true -> Boundary h /\ Attribution h.
Proof.
  destruct (account h) as [s|] eqn:E; [|discriminate]. intros H. apply andb_true_iff in H as [H1 H2]. split; exists s; (split; [exact E|]); [|now apply judgeb_ok]. apply (bound_exactly _ _ (play_free _ _ _ _ E)). intros M. apply misreadb_ok in M. rewrite M in H2. discriminate H2.
Qed.
Lemma no_bad_snoc t e : ~ BadEnd t -> (forall i a z fin, Declares e i a z fin -> EndAt t i a z fin) -> ~ BadEnd (t ++ [e]).
Proof.
  intros N H (t1 & x & t2 & i & a & z & fin & E & D & X). destruct t2 as [|y t2] using rev_ind.
  - apply app_inj_tail in E as [-> ->]. exact (X (H _ _ _ _ D)).
  - rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. apply N. exists t1, x, t2, i, a, z, fin. auto.
Qed.
Lemma no_bad_facts t : reads_in t = [] -> (forall i st a z fin m, ~ In (XcSkip i st a z fin m) t) -> ~ BadEnd t.
Proof.
  intros R N (t1 & e & t2 & i & a & z & fin & -> & D & _). destruct D as [i r a z fin m|i st a z fin m]; [|exact (N _ _ _ _ _ _ (in_elt _ _ _))]. unfold reads_in in R. rewrite flat_map_app in R. cbn in R. now apply app_eq_nil in R as [_ R].
Qed.
(** What is told by a header section that differs in a few fields. *)
Definition out_view (fs : list field) (b : bytes) : view1 := fnview ((B ":status", B "200") :: fs) b [].
Definition sameb (o : op) (f g : list field) : bool :=
  forallb (fun n => negb (UConvR.e2e_r (RField5.opts_of f) n) || (if answer_dec (hears n f) (hears n g) then true else false) || match o with Made _ => bytes_eqb n ce_name | Relay_ => false end) (names f ++ names g).
Lemma told_by (v : conv) f g : sameb (cv_op v) f g = true -> vrole (cv_in v) = vrole (cv_out v) -> vm (cv_in v) = vm (cv_out v) -> (vc (cv_in v) = vc (cv_out v) \/ exists r, cv_op v = Made r) -> vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> vtr (cv_out v) = Some [] ->
  forall q x y, his (cv_in v) q -> reply (cv_in v) q = Some x -> reply (cv_out v) q = Some y -> x <> y -> excused (cv_out v) q \/ replaced (cv_op v) q.
Proof.
  intros H E1 E2 E3 Ef Eg Et q x y Hq Ex Ey D. destruct q as [| | |n|n]; cbn [his reply excused replaced] in *.
  - congruence.
  - congruence.
  - destruct E3 as [E3|(r & ->)]; [congruence|right; exact I].
  - rewrite Ef in *. rewrite Eg in *. injection Ex as <-. injection Ey as <-. specialize (Hq _ eq_refl). unfold sameb in H. rewrite forallb_forall in H. destruct (in_dec (list_eq_dec Byte.byte_eq_dec) n (names f ++ names g)) as [I|I].
    + specialize (H _ I). rewrite Hq in H. cbn [negb orb] in H. destruct (answer_dec _ _); [contradiction|]. cbn [orb] in H. destruct (cv_op v); [discriminate H|]. right. now apply bytes_eqb_eq in H.
    + exfalso. apply D. rewrite in_app_iff in I. unfold hears. now rewrite (unnamed n f), (unnamed n g) by tauto.
  - left. now left.
Qed.
Ltac on_facts := apply no_bad_facts; [reflexivity|intros ? ? ? ? ? ? I_; cbn in I_; repeat destruct I_ as [I_|I_]; try discriminate I_; exact I_].

(** ** The end of a response: when it was said (TR48) *)
(** The two histories of [TREndEx], in full: the response cut short is
    read after the end of the connection, or before it. *)
Local Abbreviation g := (len ga).
Local Abbreviation z := (len part_t).
Definition kept_as : conv := Conv 0 (0, 0) false Relay_ (h1rsp part_r) (h1rsp part_r).
Definition began : hist := [Turn [Write 0 0 g] [(0, XcStart 0 qa ga 0)] []; Turn [] [(0, XcWrite ga); (0, XsArrive ga)] []; Turn [Begin 0 g; End 0] [(0, XsTake 0 (Took qa) 0 g Reading false)] [];
  Turn [Say 0 0 z] [(0, XsAnswer 0 [gw] true); (0, XsWrite part_t); (0, XsShut); (0, XcArrive part_t)] []].
Definition taken : turn := Turn [Hear 0 z; Pick 0 0 0; Copy 0 0 0 z] [(0, TREndEx.claim)] [kept_as].
Definition over : turn := Turn [] [(0, XcEnd EFin)] [].
Definition in_time : hist := began ++ [over; taken].
Definition too_soon : hist := began ++ [taken; over].
Lemma in_time_wire : wire 0 in_time = short. Proof. reflexivity. Qed.
Lemma too_soon_wire : wire 0 too_soon = early. Proof. reflexivity. Qed.
Ltac fit := repeat match goal with |- _ /\ _ => split | |- fits_on _ _ => cbn [fits_on] | |- True => exact I | |- Forall _ (tn_convs _) => cbn [tn_convs] | |- Forall _ [] => constructor | |- Forall _ (_ :: _) => constructor | |- match log_of ?h with _ => _ end => let v := eval vm_compute in (log_of h) in replace (log_of h) with v by (vm_compute; reflexivity); cbv beta iota | |- tiedb _ _ = true => vm_compute; reflexivity end.
Lemma kept_source l h : by_nat 0 (f_ans (gather l)) = Some (Of 0 0) -> nth_error (reads_in (wire 0 h)) 0 = Some (mkReading 0 part_r 0 z true) -> request_at (wire 0 h) 0 qa -> Source l h kept_as.
Proof. intros E N Q. split; [exact E|]. exists (mkReading 0 part_r 0 z true), qa. split; [exact N|]. split; [exact Q|]. split; [reflexivity|]. split; [discriminate|intros H; vm_compute in H; discriminate H]. Qed.
Lemma both_real : Real in_time /\ Real too_soon.
Proof. split; apply real_all; unfold in_time, too_soon, began, over, taken; cbn [app]; fit; apply kept_source; vm_compute; reflexivity. Qed.
Lemma kept_faithful : Faithful kept_as.
Proof. constructor; [intros q x y _ Ex Ey D; destruct D; cbn in *; congruence|intros f f' Ef Eg; cbn in Ef, Eg; injection Ef as <-; injection Eg as <-; split; [reflexivity|now left]|exact I]. Qed.
(** The same octets, the same readings, the same requests, one the end and
    the other the reading first: HCC-X is shown one and the same hop. *)
Theorem same_hop : UHfx.hx (wire 0 in_time) = UHfx.hx (wire 0 too_soon) /\ deeds in_time = deeds too_soon /\ convs in_time = convs too_soon /\ Real in_time /\ Real too_soon /\ Good in_time /\ ~ Good too_soon.
Proof.
  split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact (proj1 both_real)|]. split; [exact (proj2 both_real)|]. split.
  - assert (GB : Boundary in_time /\ Attribution in_time) by (apply good_both; vm_compute; reflexivity). split; [exact (proj1 GB)|]. split; [exact (proj2 GB)|]. split.
    + intros v I. cbn in I. destruct I as [<-|[]]. exact kept_faithful.
    + intros c. destruct (Nat.eq_dec c 0) as [->|N]; [rewrite in_time_wire; destruct cut_short_right as (_ & _ & H & _); exact H|]. rewrite off_wire by first [exact N|reflexivity]. on_facts.
  - intros (_ & _ & _ & G). apply (G 0). rewrite too_soon_wire, <- (app_nil_r early). apply early_bad.
Qed.
(** So no judge of that view tells them apart, and one that lets the
    first pass lets the second pass. *)
Definition hop_view (h : hist) := (UHfx.hx (wire 0 h), deeds h, convs h).
Theorem end_not_seen : JointOK hop_view (hop_view too_soon) /\ ~ AllOK hop_view (hop_view too_soon) /\ ~ Good too_soon.
Proof.
  destruct same_hop as (E1 & E2 & E3 & R1 & R2 & G1 & G2). split; [exists in_time; split; [exact R1|]; split; [unfold hop_view; congruence|exact G1]|]. split; [|exact G2]. intros (_ & H). exact (G2 (H _ R2 eq_refl)).
Qed.
(** The octets and the end of the connection are in order where the
    connections are HF's executions. *)
Theorem run_ends h : (forall c, exists cl og b, XRun cl og (wire c h) b) -> EndGrounded h.
Proof. intros H c. destruct (H c) as (cl & og & b & R). exact (run_no_bad _ _ _ _ R). Qed.

(** ** Two exchanges, one connection *)
Definition tagged (v : String.string) : list field := [(B "ETag", B v); (B "Content-Length", B "5")].
Definition ra : response := mkResponse (1, 1) 200 (B "OK") (tagged "a") (B "hello") [].
Definition rb : response := mkResponse (1, 1) 200 (B "OK") (tagged "b") (B "hello") [].
Definition ta : bytes := lines [B "HTTP/1.1 200 OK"; B "ETag: a"; B "Content-Length: 5"; []] ++ B "hello".
Definition tb : bytes := lines [B "HTTP/1.1 200 OK"; B "ETag: b"; B "Content-Length: 5"; []] ++ B "hello".
Local Abbreviation n5 := (len ta).
Definition ia := mkRinst 0 0 ra ta 0. Definition ib := mkRinst 1 0 rb tb 0.
Definition got_a : xev := XcRead 0 ra 0 n5 true MSend. Definition got_b : xev := XcRead 1 rb n5 (n5 + n5) true MSend.
(** Two requests written one after the other; the origin's [Say]s are in
    the order [j j'] of its requests. *)
Definition two_asked (j j' : nat) : hist :=
  [Turn [Write 0 0 (len ga)] [(0, XcStart 0 qa ga 0)] []; Turn [Write 1 0 (len gb)] [(0, XcStart 1 qb gb (len ga))] []; Turn [] [(0, XcWrite (ga ++ gb)); (0, XsArrive (ga ++ gb))] [];
   Turn [Begin 0 (len ga); End 0; Begin 0 (len gb); End 0] [(0, XsTake 0 (Took qa) 0 (len ga) Reading false); (0, XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false)] [];
   Turn [Say 0 j n5; Say 0 j' n5] [(0, XsAnswer 0 [ia] false); (0, XsAnswer 1 [ib] false); (0, XsWrite (ta ++ tb)); (0, XcArrive (ta ++ tb))] [];
   Turn [Hear 0 n5] [(0, got_a)] []; Turn [Hear 0 n5] [(0, got_b)] []].
Definition onto (i k : nat) (r out : response) : turn := Turn [Pick i 0 k; Copy i 0 (k * n5) n5] [] [Conv i (0, k) false Relay_ (h1rsp r) (h1rsp out)].
Definition both_read : list xev := [XcStart 0 qa ga 0; XcStart 1 qb gb (len ga); XcWrite (ga ++ gb); XsArrive (ga ++ gb); XsTake 0 (Took qa) 0 (len ga) Reading false; XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false;
  XsAnswer 0 [ia] false; XsAnswer 1 [ib] false; XsWrite (ta ++ tb); XcArrive (ta ++ tb)].
Lemma two_ends : ~ BadEnd ((both_read ++ [got_a]) ++ [got_b]).
Proof.
  assert (S0 : forall t, Start t 0 0) by (intros t; exact (start_stays [] t 0 0 St_first)).
  apply no_bad_snoc; [apply no_bad_snoc; [on_facts|]|].
  - intros i a z fin D. inversion D; subst. apply end_by; [apply S0|]. exists qa, ra, CKeep. split; [is_fit ra CKeep|vm_compute; reflexivity].
  - intros i a z fin D. inversion D; subst. apply end_by.
    + apply (St_next _ 0 0 n5 true); [apply S0|]. exists qa, ra, CKeep. split; [is_fit ra CKeep|]. split; [vm_compute; reflexivity|]. split; [reflexivity|vm_compute; reflexivity].
    + exists qb, rb, CKeep. split; [is_fit rb CKeep|vm_compute; reflexivity].
Qed.
Lemma two_grounded l j j' : flat_map tn_wire l = [] -> EndGrounded (two_asked j j' ++ l).
Proof.
  intros E c. rewrite wire_app. replace (wire c l) with (@nil xev).
  2:{ clear -E. unfold wire. induction l as [|x l IH]; [reflexivity|]. cbn [flat_map] in *. apply app_eq_nil in E as [E1 E2]. rewrite E1, <- (IH E2). reflexivity. }
  rewrite app_nil_r. destruct (Nat.eq_dec c 0) as [->|N]; [exact two_ends|]. rewrite off_wire by first [exact N|reflexivity]. on_facts.
Qed.
Lemma src_a i l h : by_nat i (f_ans (gather l)) = Some (Of 0 0) -> nth_error (reads_in (wire 0 h)) 0 = Some (mkReading 0 ra 0 n5 true) -> request_at (wire 0 h) 0 qa -> forall out, Source l h (Conv i (0, 0) false Relay_ (h1rsp ra) (h1rsp out)).
Proof. intros E N Q out. split; [exact E|]. exists (mkReading 0 ra 0 n5 true), qa. split; [exact N|]. split; [exact Q|]. split; [reflexivity|]. split; [discriminate|intros H; vm_compute in H; discriminate H]. Qed.
Lemma src_b i l h : by_nat i (f_ans (gather l)) = Some (Of 0 1) -> nth_error (reads_in (wire 0 h)) 1 = Some (mkReading 1 rb n5 (n5 + n5) true) -> request_at (wire 0 h) 1 qb -> forall out, Source l h (Conv i (0, 1) false Relay_ (h1rsp rb) (h1rsp out)).
Proof. intros E N Q out. split; [exact E|]. exists (mkReading 1 rb n5 (n5 + n5) true), qb. split; [exact N|]. split; [exact Q|]. split; [reflexivity|]. split; [discriminate|intros H; vm_compute in H; discriminate H]. Qed.
Lemma same_faithful i k r : Faithful (Conv i k false Relay_ (h1rsp r) (h1rsp r)).
Proof. constructor; [intros q x y _ Ex Ey D; destruct D; cbn in *; congruence|intros f f' Ef Eg; cbn in Ef, Eg; injection Ef as <-; injection Eg as <-; split; [reflexivity|now left]|exact I]. Qed.

(** ** One history for all (TR46) *)
(** What is seen: everything that the two ends did, everything on the
    connection, and what was given to whom; not which of the responses
    the gateway took it from. *)
Definition blur (x : act) : act := match x with Pick i _ _ => Pick i 0 0 | Copy i _ _ n => Copy i 0 0 n | _ => x end.
Definition no_choice (h : hist) := (map blur (deeds h), flat_map tn_wire h, map (fun v => (cv_to v, cv_out v)) (convs h)).
(** The second exchange is given the first response as it is, or its own
    with the other's entity tag. *)
Definition crossed : hist := two_asked 0 1 ++ [onto 1 0 ra ra].
Definition retagged : hist := two_asked 0 1 ++ [onto 1 1 rb ra].
Lemma choices_real : Real crossed /\ Real retagged.
Proof. split; apply real_all; unfold crossed, retagged, two_asked, onto; cbn [app]; fit; [apply src_a|apply src_b]; vm_compute; reflexivity. Qed.
Lemma wire_flat c h : wire c h = on_wire c (flat_map tn_wire h).
Proof. induction h as [|x h IH]; [reflexivity|]. change (wire c (x :: h)) with (on_wire c (tn_wire x) ++ wire c h). rewrite IH. unfold on_wire. cbn [flat_map]. now rewrite flat_map_app. Qed.
Lemma took_log s i c k c' x n s' : play true s [Pick i c k; Copy i c' x n] = Some s' -> started i s = false -> st_log s' = st_log s ++ [Use i c k; Place i] /\ st_read s' = st_read s.
Proof.
  destruct s as [f o l r]. intros P N. cbn [play does negb orb true_put] in P. match type of P with (if ?q then _ else _) = _ => destruct q; [|discriminate P] end.
  destruct ((0 <? n) && _); [|discriminate P]. injection P as <-. unfold place_, started in *. cbn [st_out st_log st_read] in *. rewrite N, <- app_assoc. auto.
Qed.
Definition etag : bytes := B "etag".
Lemma retag_wrong v : cv_in v = h1rsp rb -> cv_out v = h1rsp ra -> ~ Faithful v.
Proof.
  intros Ei Eo [H _ _]. assert (D : hears etag (tagged "b") <> hears etag (tagged "a")) by (intros E; vm_compute in E; discriminate E).
  destruct (H (Field etag) (hears etag (tagged "b")) (hears etag (tagged "a"))) as [X|X].
  - rewrite Ei. intros f [= <-]. vm_compute. reflexivity.
  - rewrite Ei. reflexivity.
  - rewrite Eo. reflexivity.
  - exact D.
  - destruct X as [X _]. vm_compute in X. discriminate X.
  - destruct (cv_op v); [exact X|]. cbn in X. vm_compute in X. discriminate X.
Qed.
Definition unblurred (x : act) : bool := match x with Pick _ _ _ | Copy _ _ _ _ => false | _ => true end.
Lemma blur_front K r : forallb unblurred K = true -> forall l, map blur l = K ++ r -> exists r', l = K ++ r' /\ map blur r' = r.
Proof.
  induction K as [|x K IH]; intros H l E; [exists l; auto|]. cbn [forallb] in H. apply andb_true_iff in H as [Hx H]. destruct l as [|y l]; [discriminate E|]. cbn [map app] in E. injection E as Ex E.
  destruct (IH H _ E) as (r' & -> & E'). exists r'. split; [|exact E']. cbn [app]. f_equal. destruct y; cbn [blur] in Ex; try exact Ex; rewrite <- Ex in Hx; discriminate Hx.
Qed.
Theorem never_joint : ~ JointOK no_choice (no_choice crossed).
Proof.
  intros (h & (s & A) & L & _ & J & T & _). unfold no_choice in L. apply pair_equal_spec in L as [L Lc]. apply pair_equal_spec in L as [Ld Lw].
  destruct (blur_front (deeds (two_asked 0 1)) [Pick 1 0 0; Copy 1 0 0 n5] eq_refl _ Ld) as (r & Er & Eb).
  destruct r as [|p [|q [|]]]; try discriminate Eb. cbn [map] in Eb. injection Eb as Ep Eq. destruct p; try discriminate Ep. destruct q; try discriminate Eq. cbn [blur] in Ep, Eq. injection Ep as ->. injection Eq as -> ->.
  apply (proj1 (attribution_same _ _ A)) in J. pose proof (actual_account _ _ A) as P. unfold account in P. rewrite Er, play_app in P. destruct (play true start (deeds (two_asked 0 1))) as [s0|] eqn:P0; [|discriminate P].
  assert (E0 : option_map (fun s => (started 1 s, st_log s)) (Some s0) = option_map (fun s => (started 1 s, st_log s)) (play true start (deeds (two_asked 0 1)))) by (now rewrite P0).
  destruct s0 as [f0 o0 l0 r0]. vm_compute in E0. injection E0 as E1 E2. destruct (took_log _ _ _ _ _ _ _ _ P E1) as [Lg _]. cbn [st_log] in Lg. rewrite E2 in Lg.
  assert (V : exists v, convs h = [v] /\ cv_to v = 1 /\ cv_out v = h1rsp ra). { destruct (convs h) as [|v [|]]; try discriminate Lc. cbn [map] in Lc. injection Lc as Eo Et. exists v. auto. }
  destruct V as (v & Ev & Et & Eo). assert (Iv : In v (convs h)) by (rewrite Ev; now left).
  pose proof (conversions_real _ _ _ A Iv) as Sv. unfold Source in Sv. destruct (cv_key v) as [c1 k1]. destruct Sv as (Ek & y & q & Ny & _ & Ei & _).
  rewrite Et, Lg in Ek. vm_compute in Ek. injection Ek as <- <-. rewrite wire_flat, Lw in Ny. destruct c as [|c]; [|vm_compute in Ny; destruct k; discriminate Ny]. destruct k as [|[|k]].
  - destruct J as [K _]. rewrite Lg in K. apply eokb_ok in K. vm_compute in K. discriminate K.
  - vm_compute in Ny. injection Ny as <-. exact (retag_wrong v Ei Eo (T v Iv)).
  - vm_compute in Ny. destruct k; discriminate Ny.
Qed.
Theorem apart_not_joint : ApartOK no_choice (no_choice crossed) /\ ~ JointOK no_choice (no_choice crossed).
Proof.
  split; [|exact never_joint]. destruct choices_real as [R1 R2]. assert (L : no_choice retagged = no_choice crossed) by reflexivity.
  assert (G : Boundary retagged /\ Attribution retagged) by (apply good_both; vm_compute; reflexivity).
  split; [exists retagged; tauto|]. split; [exists retagged; tauto|]. split; exists crossed; (split; [exact R1|]); (split; [reflexivity|]).
  - intros v [<-|[]]. apply same_faithful.
  - now apply two_grounded.
Qed.

(** ** The order on the connection is asked of the hop (TR51) *)
(** The origin's first response is to its second request.  By the count of
    responses the gateway has it for the first exchange; it gives it to
    the second one, whose request it answers. *)
Definition swapped : hist := two_asked 1 0 ++ [onto 1 0 ra ra; onto 0 1 rb rb].
Theorem out_of_order : Real swapped /\ Good swapped /\ (exists s, account swapped = Some s /\ by_nat 1 (f_ans (gather (st_log s))) = Some (Of 0 0)) /\
  exists y, nth_error (reads_in (wire 0 swapped)) 0 = Some y /\ rd_owner y = 0 /\ In (Sent 0 0 0 (len ga)) (match log_of swapped with Some l => l | None => [] end).
Proof.
  split; [apply real_all; unfold swapped, two_asked, onto; cbn [app]; fit; [apply src_a|apply src_b]; vm_compute; reflexivity|]. split; [|split].
  - assert (G : Boundary swapped /\ Attribution swapped) by (apply good_both; vm_compute; reflexivity). split; [exact (proj1 G)|]. split; [exact (proj2 G)|]. split; [|now apply two_grounded].
    intros v [<-|[<-|[]]]; apply same_faithful.
  - unfold account. destruct (play true start (deeds swapped)) as [s|] eqn:P; [|vm_compute in P; discriminate P]. exists s. split; [reflexivity|].
    replace (st_log s) with (match log_of swapped with Some l => l | None => [] end) by (unfold log_of, account; now rewrite P). vm_compute. reflexivity.
  - exists (mkReading 0 ra 0 n5 true). split; [vm_compute; reflexivity|]. split; [reflexivity|]. vm_compute. now left.
Qed.

(** ** Representations that the gateway made (TR49, TR50) *)
Definition qh := q_of (B "HEAD"). Definition gh := ser qh.
Definition rh : response := mkResponse (1, 1) 200 (B "OK") up5 [] [].
Definition th : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Encoding: gzip"; B "Content-Length: 5"; []].
Local Abbreviation nh := (len th).
Definition head_t : list xev := [XcStart 0 qh gh 0; XcWrite gh; XsArrive gh; XsTake 0 (Took qh) 0 (len gh) Reading false; XsAnswer 0 [mkRinst 0 0 rh th 0] false; XsWrite th; XcArrive th].
(** A HEAD request is answered with the fields of a gzip representation of
    5 octets.  [o] is what the gateway did for its own answer, [out] the
    fields that it wrote. *)
Definition by_head (o : op) (out : list field) : conv := Conv 0 (0, 0) true o (h1rsp rh) (h1rsp (mkResponse (1, 1) 200 (B "OK") out [] [])).
Definition headed (o : op) (out : list field) : hist :=
  [Turn [Write 0 0 (len gh)] [(0, XcStart 0 qh gh 0)] []; Turn [Begin 0 (len gh); End 0; Say 0 0 nh] (map (pair 0) (tl head_t)) [];
   Turn [Hear 0 nh] [(0, XcRead 0 rh 0 nh true MSend)] []; Turn [Pick 0 0 0; Copy 0 0 0 nh] [] [by_head o out]].
Lemma headed_real o out : Real (headed o out).
Proof.
  apply real_all. unfold headed. cbn [app]. fit. split; [vm_compute; reflexivity|]. exists (mkReading 0 rh 0 nh true), qh. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.
Lemma headed_three o out : Boundary (headed o out) /\ Attribution (headed o out) /\ EndGrounded (headed o out).
Proof.
  assert (G : Boundary (headed o out) /\ Attribution (headed o out)) by (apply good_both; vm_compute; reflexivity). split; [exact (proj1 G)|]. split; [exact (proj2 G)|].
  intros c. destruct (Nat.eq_dec c 0) as [->|N]; [|rewrite off_wire by first [exact N|reflexivity]; on_facts].
  change (wire 0 (headed o out)) with (head_t ++ [XcRead 0 rh 0 nh true MSend]). apply no_bad_snoc; [on_facts|]. intros i a z fin D. inversion D; subst. apply end_by; [exact (start_stays [] _ 0 0 St_first)|].
  exists qh, rh, CKeep. split; [is_fit rh CKeep|vm_compute; reflexivity].
Qed.
Lemma headed_good o out : Good (headed o out) <-> Faithful (by_head o out).
Proof. destruct (headed_three o out) as (B1 & A1 & E1). split; [intros (_ & _ & T & _); apply T; now left|]. intros F. split; [exact B1|]. split; [exact A1|]. split; [|exact E1]. intros v [<-|[]]. exact F. Qed.
Lemma headed_wrong o out : ~ Describes up5 o out -> ~ Good (headed o out).
Proof. intros N G. apply N. apply headed_good in G. exact (fa_rep _ G up5 out eq_refl eq_refl). Qed.
Lemma made_right r out : Describes up5 (Made r) out -> sameb (Made r) up5 out = true -> Good (headed (Made r) out).
Proof.
  intros D S. apply headed_good. constructor; [|intros f g [= <-] [= <-]; exact D|reflexivity]. apply (told_by (by_head (Made r) out) up5 out S); try reflexivity. right. now exists r.
Qed.
(** The record of a conversion is only a length, as HCC-X has it, or the
    coding and the length. *)
Definition kept_log {R} (rec : op -> R) (h : hist) := (deeds h, flat_map tn_wire h, map (fun v => (cv_to v, cv_key v, cv_head v, rec (cv_op v), cv_in v, cv_out v)) (convs h)).
Theorem coding_unseen : let E := kept_log log_len (headed (Made in_gzip) out3) in
  E = kept_log log_len (headed (Made in_br) out3) /\ Real (headed (Made in_gzip) out3) /\ Real (headed (Made in_br) out3) /\ Good (headed (Made in_gzip) out3) /\ ~ Good (headed (Made in_br) out3) /\ JointOK (kept_log log_len) E /\ ~ AllOK (kept_log log_len) E.
Proof.
  destruct same_log as (_ & _ & _ & D & N). cbn zeta. assert (G : Good (headed (Made in_gzip) out3)) by (apply made_right; [exact D|vm_compute; reflexivity]). pose proof (headed_wrong _ _ N) as W.
  split; [reflexivity|]. split; [apply headed_real|]. split; [apply headed_real|]. split; [exact G|]. split; [exact W|]. split; [exists (headed (Made in_gzip) out3); split; [apply headed_real|split; [reflexivity|exact G]]|].
  intros (_ & H). exact (W (H (headed (Made in_br) out3) (headed_real _ _) eq_refl)).
Qed.
(** With the coding on record too, what is written is judged from it: the
    representation part is the same for all histories that look alike. *)
Theorem both_seen h h' : kept_log log_both h = kept_log log_both h' ->
  (forall v, In v (convs h) -> forall f g, vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> Describes f (cv_op v) g) ->
  forall v, In v (convs h') -> forall f g, vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> Describes f (cv_op v) g.
Proof.
  intros L H v' I' f g Ef Eg. unfold kept_log in L. apply pair_equal_spec in L as [_ L]. apply (in_map (fun v => (cv_to v, cv_key v, cv_head v, log_both (cv_op v), cv_in v, cv_out v))) in I'. rewrite <- L in I'. apply in_map_iff in I' as (v & E & I).
  injection E as _ _ _ Eo Ei Eu. apply joint_exact. rewrite <- Eo. apply joint_exact. apply (H _ I); congruence.
Qed.
(** The old length is another matter: the length on record says that it is
    wrong, and so does the whole history; the rule lets it pass. *)
Theorem length_let_pass : Real (headed (Made in_gzip) up5) /\ ~ Good (headed (Made in_gzip) up5) /\ (forall h, Real h -> kept_log log_len h = kept_log log_len (headed (Made in_gzip) up5) -> ~ Good h) /\
  Checks UConvR3.head200 up5 up5 (log_len (Made in_gzip)) [] /\ UConvR4.fwd1r3 (cv_in (by_head (Made in_gzip) up5)) (cv_out (by_head (Made in_gzip) up5)).
Proof.
  split; [apply headed_real|]. split; [apply headed_wrong; exact (proj2 old_length)|]. split; [|split; [exact (proj1 old_length)|]].
  - intros h _ L (_ & _ & T & _). unfold kept_log in L. apply pair_equal_spec in L as [_ L]. destruct (convs h) as [|v [|]] eqn:Ev; try discriminate L. injection L as _ _ _ Eo Ei Eu.
    assert (F : Faithful v) by (apply T; rewrite Ev; now left). pose proof (fa_rep _ F up5 up5) as D. rewrite Ei, Eu in D. specialize (D eq_refl eq_refl). destruct (cv_op v) as [|r]; [discriminate Eo|]. cbn [log_len] in Eo. injection Eo as Eo.
    destruct D as [_ [X|X]]; [rewrite Eo in X|]; vm_compute in X; discriminate X.
  - exact (UConvR5.fwd1r3_refl (h1rsp rh) eq_refl).
Qed.
(** The other way round, the rule refuses a new coding that is described
    as it is. *)
Theorem new_coding_refused : Real (headed (Made in_br) recoded3) /\ Good (headed (Made in_br) recoded3) /\ forall ev, ~ Checks UConvR3.head200 up5 recoded3 ev [].
Proof. destruct recoded_refused as (D & N & _). split; [apply headed_real|]. split; [apply made_right; [exact D|vm_compute; reflexivity]|exact N]. Qed.
