(** * FS-S12: SD 2.2 with many clients: the executions (DELTA-O66-A)

    - [shared_fine]: two clients ask; the intermediary sends both requests
      on one connection upstream, client 0 has its answer and client 1 waits.
      All is on record, and there is no desync.  [nine_shared]: so for all
      nine pairs of versions, and in SD 2.2 it is safe.  As client 1 sees
      it, the first request there is the intermediary's own, and the whole
      history of the connection is still there;
    - [page_waiting]: the same over HTTP/1.1, where the origin has made and
      written its response to the second request, and nothing of it has come
      to the intermediary.  This has the shape of what DELTA-D1-A found
      (RefuseTwo.refused_by_origin): one connection, lent to request 0 of
      client 0 and then to request 0 of client 1, and a response of the
      origin that is not read yet.  That it is a refusal is not said here;
    - [nine_cross22]: an octet of client 0 is taken from the response to a
      request of client 1 with the same number.  SD 2.2 finds it, with all
      clients; no connection has a desync by itself; and client 1 alone sees
      an execution that is safe, with the whole history upstream.  So it is
      not enough to say of one client's execution for whom each request was
      sent: what every client was given has to be there.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx QARead QABound TRCommon TROrigin TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRConn3 TRVia3Ex TRLinkEx TRLinkNine TRMany TRManyEx FSEnd21 FSCandSide FSCandEx FSJoin FSJoinState FSJoinEx FSH3Side FSFinal FSFinalNine FSFinalHist FSMany FSManyNine.
From FvHttp Require HFDuplexEx TRMade1 TRMade2 TRMade3 TRLinkHist HXOrder HXOrderEx HXMade3 HSH3Core.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Two clients on one connection upstream *)
Section Shared.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis Lb : Lawful b.
Hypothesis St : Steady a.
Variable A : Sample a.
Variables (up : list (g_ev b)) (y : g_X b) (p0 j0 j1 : nat).
(** Both requests are there, and octet [p0] has come and was made for the first. *)
Record Serves : Prop := {
  sv_run : g_run b up; sv_good : g_good b up; sv_quiet : ~ Desync_on (g_side b up); sv_came : g_came b up y p0;
  sv_for : exists q, s_for (g_side b up) y p0 q /\ s_deeds (g_side b up) (Asked q j0);
  sv_two : Is_asked (g_side b up) j0 /\ Is_asked (g_side b up) j1 /\ j0 <> j1 }.
Hypothesis Sv : Serves.
Local Abbreviation m := (many a).
Local Abbreviation Lm := (many_lawful a La St).
Local Abbreviation full := (z_ask A ++ z_say A ++ [z_use0 A]).
Definition ds_ : g_X m -> nat -> option (list (nat * (g_X b * nat))) := fun x p => Some (if z_own A (snd x) p then [(0, (y, p0))] else []).
Definition for_ (_ j : nat) : option (Origin nat) := Some (ClientRequest (if j =? j0 then code 0 (z_0 A) else code 1 (z_0 A))).
Definition shared : list (jev m b) :=
  ((dns m b ds_ (map (pair 0) (z_ask A)) ++ dns m b ds_ (map (pair 1) (z_ask A))) ++ upsw m b 0 (for_ 0) up) ++ dns m b ds_ (map (pair 0) (z_say A ++ [z_use0 A])).
Lemma shared_at k : at_c k (dn m b shared) = match k with 0 => full | 1 => z_ask A | _ => [] end.
Proof. unfold shared. rewrite !dn_app, !(proj1 (dns_is _ _ _ _)), (proj1 (upsw_is _ _ _ _ _)), app_nil_r, !(at_appm a k), !(at_map (A := g_ev a) k). destruct k as [|[|k]]; cbn; now rewrite ?app_nil_r. Qed.
Lemma shared_up c : ups m b c shared = match c with 0 => up | _ => [] end.
Proof. unfold shared. rewrite !ups_app, !(proj2 (dns_is _ _ _ _)), (proj2 (upsw_is _ _ _ _ _)), app_nil_r. now destruct c. Qed.
Lemma shared_by : All_by m b ds_ for_ shared.
Proof. intros e I. unfold shared in I. rewrite !in_app_iff in I. destruct I as [[[I|I]|I]|I]; apply in_map_iff in I as (e0 & <- & _); reflexivity. Qed.
Lemma full_run : g_run a full /\ g_good a full. Proof. destruct (z_run _ A (z_use0 A) (or_introl eq_refl)) as (R & G & _). auto. Qed.
Lemma ask_run : g_run a (z_ask A) /\ g_good a (z_ask A). Proof. destruct full_run as [R G]. split; [exact (g_front _ La _ _ R)|exact (g_good_front _ La _ _ G)]. Qed.
Lemma no_yet w : (forall k, at_c k w = [] \/ at_c k w = z_ask A) -> forall x p, ~ Is_made (g_side m w) x p.
Proof. intros H x p M. apply made_all in M. destruct (H (fst x)) as [E|E]; rewrite E in M; [exact (g_unmade_yet _ La _ _ M)|exact (z_unmade _ A _ _ M)]. Qed.
Lemma shared_run : JRun m b shared.
Proof.
  destruct full_run as [Rf _], ask_run as [Ra _]. destruct (z_asked _ A) as (A0 & _ & _). unfold shared.
  assert (S1 : JRun m b (dns m b ds_ (map (pair 0) (z_ask A)))).
  { apply (dns_run m b Lm ds_ [] _ (JR_here _ _)); [|left; apply no_yet]; intros k; change (dn m b [] ++ ?w) with w; rewrite (at_map (A := g_ev a) k); destruct (0 =? k); auto. exact (g_here _ La). }
  assert (S2 : JRun m b (dns m b ds_ (map (pair 0) (z_ask A)) ++ dns m b ds_ (map (pair 1) (z_ask A)))).
  { apply (dns_run m b Lm); [exact S1| |left; apply no_yet]; intros k; rewrite (proj1 (dns_is _ _ _ _)), (at_appm a k), !(at_map (A := g_ev a) k); destruct k as [|[|k]]; cbn [Nat.eqb]; rewrite ?app_nil_r; cbn [app]; auto. exact (g_here _ La). }
  assert (S3 : JRun m b ((dns m b ds_ (map (pair 0) (z_ask A)) ++ dns m b ds_ (map (pair 1) (z_ask A))) ++ upsw m b 0 (for_ 0) up)).
  { apply (upsw_run m b Lb); [exact S2|rewrite ups_app, !(proj2 (dns_is _ _ _ _)); exact (sv_run Sv)|]. intros j n [= <-]. apply asked_all. rewrite dn_app, !(proj1 (dns_is _ _ _ _)), (at_appm a), !(at_map (A := g_ev a)).
    destruct (j =? j0); rewrite who_code; cbn [fst snd Nat.eqb]; rewrite ?app_nil_r; exact A0. }
  apply (dns_run m b Lm); [exact S3| |right].
  - intros k. pose proof (shared_at k) as E. unfold shared in E. rewrite dn_app, (proj1 (dns_is _ _ _ _)) in E. rewrite E. destruct k as [|[|k]]; [exact Rf|exact Ra|exact (g_here _ La)].
  - intros [k x] p l c y' p' [= <-] I. cbn [snd] in I. destruct (z_own A x p); [|destruct I]. destruct I as [[= <- <- <-]|[]]. rewrite !ups_app, !(proj2 (dns_is _ _ _ _)), (proj2 (upsw_is _ _ _ _ _)). exact (sv_came Sv).
Qed.
Lemma shared_good : Goods m b shared.
Proof.
  destruct full_run as [_ Gf], ask_run as [_ Ga]. split; [intros k; rewrite shared_at; destruct k as [|[|k]]; [exact Gf|exact Ga|exact (g_good_front _ La [] _ Gf)]|].
  intros c. rewrite shared_up. destruct c; [exact (sv_good Sv)|exact (g_good_front _ Lb [] _ (sv_good Sv))].
Qed.
Lemma shared_recorded : On_record m b shared.
Proof. split; [intros x p X; apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ shared_by) in X; discriminate X|intros c j X; apply (TRLinkEx.by_sent _ _ _ _ _ _ _ _ shared_by) in X; discriminate X]. Qed.
Lemma shared_sent c j : Is_asked (g_side b (ups m b c shared)) j -> Sent_as m b shared c j (for_ c j).
Proof. intros H. destruct (sent_there _ _ Lb _ _ _ shared_run H) as (r & X). now rewrite <- (TRLinkEx.by_sent _ _ _ _ _ _ _ _ shared_by X). Qed.
Lemma quiet_front {g} (Lg : Lawful g) w w' : g_run g (w ++ w') -> g_good g (w ++ w') -> ~ Desync_on (g_side g (w ++ w')) -> ~ Desync_on (g_side g w).
Proof. intros R G N X. apply N. exact (side_stays _ _ (g_grows _ Lg _ _ R) (g_fair _ Lg _ (g_front _ Lg _ _ R) (g_good_front _ Lg _ _ G)) (g_fair _ Lg _ R G) (g_desync_stays _ Lg _ _ R G) X). Qed.
Lemma shared_quiet : (forall k, ~ Desync_on (g_side a (at_c k (dn m b shared)))) /\ forall c, ~ Desync_on (g_side b (ups m b c shared)).
Proof.
  destruct full_run as [Rf Gf]. split.
  - intros k. rewrite shared_at. destruct k as [|[|k]]; [exact (z_quiet _ A)|exact (quiet_front La _ _ Rf Gf (z_quiet _ A))|exact (quiet_front La [] _ Rf Gf (z_quiet _ A))].
  - intros c. rewrite shared_up. destruct c; [exact (sv_quiet Sv)|exact (quiet_front Lb [] _ (sv_run Sv) (sv_good Sv) (sv_quiet Sv))].
Qed.
Theorem shared_fine : JRun m b shared /\ Goods m b shared /\ On_record m b shared /\ ~ Link_desync m b shared /\
  (* one connection, and whose each request was *)
  ups m b 0 shared = up /\ (forall c, ups m b (S c) shared = []) /\ Sent_for a b shared 0 j0 0 (z_0 A) /\ Sent_for a b shared 0 j1 1 (z_0 A) /\
  (* client 0 uses an octet of its answer, taken from there; client 1 has nothing yet *)
  s_takes (g_side a (at_c 0 (dn m b shared))) (z_x A) (z_p A) (z_0 A) /\ drew_ m b shared (0, z_x A) (z_p A) 0 y p0 /\ (forall x p, ~ Is_made (g_side a (at_c 1 (dn m b shared))) x p).
Proof.
  pose proof shared_run as R. pose proof shared_good as G. destruct shared_quiet as [Qd Qu]. destruct (sv_two Sv) as (I0 & I1 & Ne). destruct (sv_for Sv) as (q' & F' & A').
  assert (S0 : Sent_for a b shared 0 j0 0 (z_0 A)) by (pose proof (shared_sent 0 j0) as X; rewrite shared_up in X; specialize (X I0); unfold for_ in X; now rewrite Nat.eqb_refl in X).
  assert (S1 : Sent_for a b shared 0 j1 1 (z_0 A)) by (pose proof (shared_sent 0 j1) as X; rewrite shared_up in X; specialize (X I1); unfold for_ in X; rewrite (proj2 (Nat.eqb_neq _ _)) in X by congruence; exact X).
  split; [exact R|]. split; [exact G|]. split; [exact shared_recorded|]. split; [|split; [apply (shared_up 0)|split; [intros c; apply (shared_up (S c))|split; [exact S0|split; [exact S1|]]]]].
  - apply (many_links a La St b Lb _ R G); [|exact Qd|exact Qu]. intros k x p q i c y' p' F Aq (l & Rl & I). apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ shared_by) in Rl. injection Rl as ->. cbn [snd] in I. destruct (z_own A x p) eqn:O; [|destruct I]. destruct I as [[= <- <- <-]|[]].
    rewrite shared_at in F, Aq. destruct k as [|[|k]]; [|destruct (z_unmade _ A x p); left; eauto|destruct (g_unmade_yet _ La x p); left; eauto].
    destruct (z_run _ A (z_use0 A) (or_introl eq_refl)) as (_ & _ & W & _). rewrite (W _ _ _ _ F Aq), O. exists q', j0. rewrite shared_up. auto.
  - rewrite (shared_at 0), (shared_at 1). split; [exact (proj1 (z_took _ A))|]. split; [|exact (z_unmade _ A)]. destruct (z_two _ A) as (_ & O & _ & Md).
    assert (M : Is_made (g_side m (dn m b shared)) (0, z_x A) (z_p A)) by (apply made_all; cbn [fst snd]; rewrite shared_at; apply Md; now left).
    destruct (rec_there _ _ Lm _ _ _ R M) as (r & Rl). pose proof (TRLinkEx.by_rec _ _ _ _ _ _ _ _ shared_by Rl) as ->. unfold ds_ in Rl. cbn [snd] in Rl. rewrite O in Rl. exists [(0, (y, p0))]. split; [exact Rl|now left].
Qed.
End Shared.
Lemma serves_sample b (Lb : Lawful b) (B : Sample b) : Serves b (z_ask B ++ z_say B ++ [z_use0 B]) (z_x B) (z_p B) (z_0 B) (z_1 B).
Proof.
  destruct (z_run _ B (z_use0 B) (or_introl eq_refl)) as (R & G & W & No & _ & _). destruct (z_asked _ B) as (A0 & A1 & Ne). destruct (z_two _ B) as (_ & O & _ & Md). destruct (Md _ (or_introl eq_refl)) as [M _].
  pose proof (g_grows _ Lb _ _ R) as Gr. constructor; [exact R|exact G|exact (z_quiet _ B)|exact (proj2 (proj2 (z_took _ B)))| |].
  - destruct M as [(q & F)|Z]; [|destruct (No _ _ Z)]. exists q. split; [exact F|]. destruct (f_req _ (g_fair _ Lb _ R G) _ _ _ F) as (j & Aq & _). pose proof (W _ _ _ _ F Aq) as E. rewrite O in E. now subst j.
  - split; [exact (asked_grows _ _ _ Gr A0)|]. split; [exact (asked_grows _ _ _ Gr A1)|exact Ne].
Qed.

(** ** The verdict, where no end is open and every stream begins with a message *)
Section Told.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Hypothesis Sd : Solid rd.
Hypothesis Su : Solid ru.
Variables vd vu : version.
Local Abbreviation A := (engine_of rd cd sd vd).
Local Abbreviation B := (engine_of ru cu su vu).
Definition Simple v r c s (w : list (g_ev (engine_of r c s v))) : Prop := Headed_of v r c s w /\ Plain_ends v r c s w.
Lemma told_many t : JRun (many A) B t -> Goods (many A) B t -> (forall k, Simple vd rd cd sd (at_c k (dn (many A) B t))) -> (forall c, Simple vu ru cu su (ups (many A) B c t)) ->
  (ManyF_viol rd ru cd sd cu su vd vu t <-> Link_desync (many A) B t) /\ ~ ManyF_open rd ru cd sd cu su vd vu t /\
  forall k, (Final_viol rd ru cd sd cu su vd vu (view A B k t) <-> Link_desync A B (view A B k t)) /\ ~ Final_open rd ru cd sd cu su vd vu (view A B k t).
Proof.
  intros R G Hd Hu. assert (V : forall k, Final_viol rd ru cd sd cu su vd vu (view A B k t) <-> Link_desync A B (view A B k t)).
  { intros k. destruct (view_ends rd ru cd sd cu su vd vu t R G k) as (Rk & Gk & Ed & Eu).
    assert (H1 : Headed_of vd rd cd sd (dn A B (view A B k t))) by (rewrite Ed; apply Hd). assert (H2 : forall c, Headed_of vu ru cu su (ups A B c (view A B k t))) by (intros c; rewrite Eu; apply Hu).
    destruct (final_headed rd ru cd sd cu su Sd Su vd vu _ Rk Gk H1 H2) as (_ & _ & X). unfold Final_viol. rewrite X. split; [now left|]. intros [Y|[Y|(c & Y)]]; [exact Y| |]; exfalso.
    - rewrite Ed in Y. exact (proj1 (proj2 (Hd k)) Y).
    - rewrite Eu in Y. exact (proj1 (proj2 (Hu c)) Y). }
  assert (O : ~ ManyF_open rd ru cd sd cu su vd vu t) by (intros [(k & X)|(c & X)]; [exact (proj2 (proj2 (Hd k)) X)|exact (proj2 (proj2 (Hu c)) X)]).
  split; [|split; [exact O|]].
  - rewrite (viol_views rd ru cd sd cu su Sd Su vd vu t R G), (many_views A (lawful_of rd cd sd Sd vd) (steady_any rd cd sd vd) B (lawful_of ru cu su Su vu) t R G). split; intros (k & X); exists k; now apply V.
  - intros k. split; [exact (V k)|]. intros X. apply O, open_views. eauto.
Qed.
End Told.
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px So).
Local Abbreviation ManyV vd vu := (ManyF_viol (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation ManyS vd vu := (ManyF_safe (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation SafeF vd vu := (Final_safe (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Local Abbreviation ViolF vd vu := (Final_viol (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Lemma headed_nil v r c s : Headed_of v r c s []. Proof. destruct v; [exact I|exact I|intros j x l _ E; discriminate E]. Qed.
Lemma sample_simple v w : Of_sample v (sample_of v) w -> Simple v (QARead.std px) cl2 px w.
Proof. intros H. split; [exact (samples_headed v w H)|exact (samples_plain v w H)]. Qed.
Lemma headed_front v r c s w w' : Headed_of v r c s (w ++ w') -> Headed_of v r c s w.
Proof.
  destruct v; [auto|auto|]. intros H j x l Rq E. cbn [Headed_of] in H. apply (H j x (l ++ HFXH3Free.said HFH3Control.AtClient j (HFXH3End.xs (TRMade3.conn w'))) Rq). rewrite conn_app3, HFXH3End.xs_app, HFXH3Free.said_app, E. reflexivity.
Qed.
(** The request by itself: looked at on the streams 0 to 11. *)
Ltac sound_ask := match goal with |- Sound3 ?w _ => apply (sound3_right w _ [0; 1; 2; 3; 4; 5; 6; 7; 8; 9; 10; 11]);
  [intros [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]] N; try (exfalso; apply N; cbn; tauto); split; vm_compute; reflexivity
  |intros i I; cbn in I; repeat (destruct I as [<-|I]; [split; vm_compute; reflexivity|]); destruct I
  |intros s0 fs f j I; vm_compute in I; repeat (destruct I as [I|I]; [first [discriminate I | injection I as <- <- <- <-; eexists _, _; vm_compute; reflexivity]|]); destruct I] end.
Lemma ask_simple v : Simple v (QARead.std px) cl2 px (z_ask (sample_of v)).
Proof.
  split; [exact (headed_front _ _ _ _ _ _ (samples_headed v _ (or_intror (or_introl eq_refl))))|]. destruct v.
  - apply plain1. vm_compute. reflexivity.
  - split; [intros []|]. cbn. apply same_closed2. intros []; vm_compute; reflexivity.
  - split; [intros []|]. pose proof (ask_run _ (law Http3) sample3) as ((s & R) & _). cbn. refine (same_closed3 _ _ R _ _); [intros []; sound_ask|apply promptb_right; vm_compute; reflexivity].
Qed.
Theorem nine_shared vd vu : exists t j0 j1 i0, JRun (many (E_ vd)) (E_ vu) t /\ Goods _ _ t /\ On_record _ _ t /\ ManyS vd vu t /\
  Sent_for _ _ t 0 j0 0 i0 /\ Sent_for _ _ t 0 j1 1 i0 /\ (forall c, ups _ _ (S c) t = []) /\ (exists x p y p', s_takes (g_side (E_ vd) (at_c 0 (dn _ _ t))) x p i0 /\ drew_ _ _ t (0, x) p 0 y p') /\ (forall x p, ~ Is_made (g_side (E_ vd) (at_c 1 (dn _ _ t))) x p) /\
  (* as client 1 sees it *)
  let t1 := view _ _ 1 t in JRun _ _ t1 /\ SafeF vd vu t1 /\ ups _ _ 0 t1 = ups _ _ 0 t /\ snt_ _ _ t1 0 j0 ProxyOwn /\ snt_ _ _ t1 0 j1 (ClientRequest i0).
Proof.
  set (A := sample_of vd). set (B := sample_of vu). pose proof (serves_sample _ (law vu) B) as Sv. destruct (shared_fine _ _ (law vd) (law vu) (steady_of vd) A _ _ _ _ _ Sv) as (R & G & O & N & Eu & Eu' & S0 & S1 & T & Dr & Q).
  eexists _, (z_0 B), (z_1 B), (z_0 A). split; [exact R|]. split; [exact G|]. split; [exact O|].
  destruct (told_many _ _ _ _ _ _ So So vd vu _ R G) as (V & Op & K).
  { intros k. rewrite (shared_at (E_ vd) (E_ vu) A). destruct k as [|[|k]]; [apply sample_simple; right; now left|apply ask_simple|apply sample_simple; now left]. }
  { intros c. rewrite (shared_up (E_ vd) (E_ vu) A). destruct c; apply sample_simple; [right; now left|now left]. }
  assert (Sm : ManyS vd vu (shared (E_ vd) (E_ vu) A (z_ask B ++ z_say B ++ [z_use0 B]) (z_x B) (z_p B) (z_0 B))) by (split; [intros X; apply N, V, X|exact Op]).
  split; [exact Sm|]. do 3 (split; [assumption|]). split; [eauto 8|]. split; [exact Q|]. destruct (view_ends _ _ _ _ _ _ vd vu _ R G 1) as (R1 & _ & _ & U1). split; [exact R1|]. split; [exact (proj1 (safe_views _ _ _ _ _ _ So So vd vu _ R G) Sm 1)|]. split; [apply U1|].
  split; [|now apply view_for]. apply view_sent. exists (Some (ClientRequest (code 0 (z_0 A)))). split; [exact S0|]. cbn. now rewrite who_code.
Qed.

(** *** HTTP/1.1, and a response of the origin that is on its way *)
Local Abbreviation E1o := (engine_of (QARead.std origin2) cl2 origin2 Http1).
Definition both_ : list TRMade1.rev1 := TRLinkHist.enrich (TRLinkHist.srcs HXOrderEx.straight) (HXOrder.wire HXOrderEx.straight).
(** Up to where the second response is written. *)
Fixpoint to_write (n : nat) (l : list TRMade1.rev1) : nat := match l with [] => 0 | e :: l => match e, n with TRMade1.RWrite _ _, 0 => 1 | TRMade1.RWrite _ _, S n => S (to_write n l) | _, _ => S (to_write n l) end end.
Definition page_ : list TRMade1.rev1 := firstn (to_write 1 both_) both_.
Lemma both_run : g_run E1o both_.
Proof. destruct HXOrderEx.in_turn as (b & _ & X & _). exists b. refine (proj1 (run_register _ _ _ _ _ X _)). vm_compute. reflexivity. Qed.
Lemma both_quiet : ~ Desync_on (g_side E1o both_).
Proof. apply same_state; [unfold both_; rewrite TRLinkHist.enrich_conn; vm_compute; reflexivity|]. apply (ordered_safe HXOrderEx.straight (or_introl eq_refl)). Qed.
(** The octet at [p] of what the origin wrote was made for request [j]. *)
Lemma page_for p j : nth_error (TRMade1.labels page_) p = Some p -> nth_error (TRMade1.makes page_) p = Some (Some j) -> j < len (HFXInst.begun (TRMade1.conn page_)) -> exists q, s_for (g_side E1o page_) tt p q /\ s_deeds (g_side E1o page_) (Asked q j).
Proof.
  intros O M L. destruct (nth_error (HFXInst.begun (TRMade1.conn page_)) j) as [y|] eqn:Y; [|apply nth_error_None in Y; lia]. exists (true, HFXInst.qi_at y). split; [exists p, j, y; auto|]. apply asked1. eauto.
Qed.
Definition p2 : nat := len HFDuplexEx.ok3.
Lemma page_serves : Serves E1o page_ tt 0 0 1.
Proof.
  pose proof (lawful_of (QARead.std origin2) cl2 origin2 (QABound.solid_std origin2) Http1) as Lo. pose proof both_run as R. pose proof both_quiet as Q. assert (E : both_ = page_ ++ skipn (to_write 1 both_) both_) by (symmetry; apply firstn_skipn). rewrite E in R, Q.
  constructor; [exact (g_front _ Lo _ _ R)|exact I|exact (quiet_front Lo _ _ R I Q)| | |].
  - apply Nat.ltb_lt. vm_compute. reflexivity.
  - apply page_for; [vm_compute; reflexivity|vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity].
  - destruct (page_for 0 0) as (q & _ & A0); [vm_compute; reflexivity|vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity|]. destruct (page_for p2 1) as (q1 & _ & A1); [vm_compute; reflexivity|vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity|].
    split; [now exists q|]. split; [now exists q1|discriminate].
Qed.
Theorem page_waiting : exists t : list (jev (many (E_ Http1)) E1o), JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\
  ManyF_safe (QARead.std px) (QARead.std origin2) cl2 px cl2 origin2 Http1 Http1 t /\ Sent_for _ _ t 0 0 0 0 /\ Sent_for _ _ t 0 1 1 0 /\
  (* the response to the second is there, made for it, and has not come *)
  (exists q, s_for (g_side E1o (ups _ _ 0 t)) tt p2 q /\ s_deeds (g_side E1o (ups _ _ 0 t)) (Asked q 1)) /\ ~ g_came E1o (ups _ _ 0 t) tt p2 /\
  (* so nobody has made an answer for client 1, and client 0 has its own *)
  (forall x p, ~ Is_made (g_side (E_ Http1) (at_c 1 (dn _ _ t))) x p) /\ exists x p y p', s_takes (g_side (E_ Http1) (at_c 0 (dn _ _ t))) x p 0 /\ drew_ _ _ t (0, x) p 0 y p'.
Proof.
  pose proof (lawful_of (QARead.std origin2) cl2 origin2 (QABound.solid_std origin2) Http1) as Lo. set (A := sample_of Http1).
  destruct (shared_fine _ _ (law Http1) Lo (steady_of Http1) A _ _ _ _ _ page_serves) as (R & G & O & N & Eu & Eu' & S0 & S1 & T & Dr & Q).
  eexists. split; [exact R|]. split; [exact G|]. split; [exact O|]. split.
  - destruct (told_many _ _ _ _ _ _ So (QABound.solid_std origin2) Http1 Http1 _ R G) as (V & Op & _).
    + intros k. rewrite (shared_at (E_ Http1) E1o A). destruct k as [|[|k]]; [apply sample_simple; right; now left|apply ask_simple|apply sample_simple; now left].
    + intros c. rewrite (shared_up (E_ Http1) E1o A). destruct c; (split; [exact I|]); [apply plain1; vm_compute; reflexivity|apply plain_nil].
    + split; [intros X; apply N, V, X|exact Op].
  - split; [exact S0|]. split; [exact S1|]. rewrite Eu. split; [apply page_for; [vm_compute; reflexivity|vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity]|]. split; [intros X; apply Nat.ltb_lt in X; vm_compute in X; discriminate X|]. split; [exact Q|]. exists (z_x A), (z_p A), tt, 0. split; [exact T|exact Dr].
Qed.

(** ** An answer that goes to the wrong client *)
Lemma crossed_drew a b (La : Lawful a) t k x p c y p' : drew_ (many a) b (crossed a b t) (k, x) p c y p' -> k = 0.
Proof.
  intros (l & (t1 & [k' e] & ds & t2 & E & [M N] & El) & I). apply made_all in M. assert (N' : ~ Is_made (g_side a (at_c k (dn (many a) b t1))) x p) by (intros X; apply N, made_all; exact X). cbn [fst snd] in M. rewrite at_appm in M.
  destruct (Nat.eq_dec k' k) as [->|Ne]; [|rewrite (at_otherm _ _ _ _ Ne), app_nil_r in M; destruct (N' M)]. assert (J : In (JDn (many a) b (k, e) ds) (crossed a b t)) by (rewrite E; apply in_or_app; right; now left). unfold crossed in J. apply in_app_or in J as [J|J].
  - unfold by_itself in J. apply in_map_iff in J as (e0 & E0 & _). injection E0 as _ _ <-. injection El as ->. destruct I.
  - apply in_map_iff in J as (f & E0 & _). destruct f; [now injection E0|discriminate E0].
Qed.
Theorem nine_cross22 vd vu : exists t, JRun (many (E_ vd)) (E_ vu) t /\ Goods _ _ t /\ On_record _ _ t /\ (forall k, ~ Desync_on (g_side (E_ vd) (at_c k (dn _ _ t)))) /\ (forall c, ~ Desync_on (g_side (E_ vu) (ups _ _ c t))) /\
  ManyV vd vu t /\ ViolF vd vu (view _ _ 0 t) /\
  (* what client 0 uses for its request [i] was made for the request [i] of client 1 *)
  (exists x p i c y p' q' j, s_takes (g_side (E_ vd) (at_c 0 (dn _ _ t))) x p i /\ drew_ _ _ t (0, x) p c y p' /\ s_for (g_side (E_ vu) (ups _ _ c t)) y p' q' /\ s_deeds (g_side (E_ vu) (ups _ _ c t)) (Asked q' j) /\ Sent_for _ _ t c j 1 i) /\
  (* and client 1 by itself *)
  let t1 := view _ _ 1 t in JRun _ _ t1 /\ SafeF vd vu t1 /\ On_record _ _ t1 /\ forall c, ups _ _ c t1 = ups _ _ c t.
Proof.
  pose proof (law vd) as La. pose proof (law vu) as Lb. pose proof (steady_of vd) as St. set (A := sample_of vd). set (B := sample_of vu). destruct (right_fine _ _ La Lb A B (lane_dec vd)) as ((R0 & G0 & Ed & Eu & _) & O0 & N0 & _ & c & y & p' & Dr0). set (t0 := tale _ _ A B (ds_right _ _ A B) (whole B (z_use0 B)) (z_use0 A)) in *.
  assert (T0 : s_takes (g_side (E_ vd) (dn _ _ t0)) (z_x A) (z_p A) (z_0 A)) by (rewrite Ed; exact (proj1 (z_took _ A))).
  destruct (cross_seen _ _ La Lb St _ R0 G0 _ _ _ _ _ _ O0 N0 T0 Dr0) as (R & G & O & Qd & Qu & L). exists (crossed _ _ t0). do 5 (split; [assumption|]).
  destruct (told_many _ _ _ _ _ _ So So vd vu _ R G) as (V & Op & K).
  { intros k. unfold crossed. rewrite part_ends. destruct k as [|[|k]]; [rewrite Ed|rewrite Ed|]; apply sample_simple; [right; now left|right; now left|now left]. }
  { intros i. unfold crossed. rewrite part_ups, Eu. destruct i as [|[|i]]; apply sample_simple; [right; now left|right; now left|now left]. }
  assert (Only : forall k, k <> 0 -> ~ Link_desync _ _ (view (E_ vd) (E_ vu) k (crossed _ _ t0))).
  { intros k Nk X. apply (TRMany.view_is _ La _ Lb _ R G) in X as [X|[(i & X)|(x & p & q & i & c1 & y1 & p1 & _ & _ & Dr & _)]]; [exact (Qd _ X)|exact (Qu _ X)|]. apply view_drew in Dr. exact (Nk (crossed_drew _ _ La _ _ _ _ _ _ _ Dr)). }
  split; [now apply V|]. split; [|split].
  - apply K. destruct (proj1 (many_views _ La St _ Lb _ R G) L) as (k & X). destruct (Nat.eq_dec k 0) as [->|Nk]; [exact X|destruct (Only k Nk X)].
  - destruct (link_source _ _ La Lb _ R0 G0 _ _ _ O0 N0 T0) as (l & Rl & Src). destruct Dr0 as (l' & Rl' & I). pose proof (rec_one _ _ La _ _ _ _ _ R0 Rl Rl') as El. injection El as <-. destruct (Src _ _ _ I) as (q' & j & F' & A' & S).
    exists (z_x A), (z_p A), (z_0 A), c, y, p', q', j. unfold crossed at 1. rewrite part_ends. unfold crossed at 2 3. rewrite part_ups. split; [exact T0|]. split; [exists l; split; [now apply cross_rec|exact I]|]. split; [exact F'|]. split; [exact A'|exact (cross_sent _ _ _ _ _ _ S)].
  - destruct (view_ends _ _ _ _ _ _ vd vu _ R G 1) as (R1 & _ & _ & U1). split; [exact R1|]. split; [split; [intros X; apply (Only 1 ltac:(discriminate)); now apply K|apply K]|]. split; [exact (proj1 (many_recorded _ _ _) O 1)|exact U1].
Qed.
