(** * FS-S10-D: SD 2.2: the executions (S10-D08)

    One connection over HTTP/3:
    - [gap_fixed]: the connection of [FSJoinGap]: the request stream was
      opened, the response is made for the request there and used for it,
      and nothing else is wrong.  SD 2.1 has a desync and SD 2.2 has none;
    - [crossed_seen]: two streams are opened, the response on the first one
      was made for the request on the second, and the client uses it for its
      first.  Still a desync, and the core is broken;
    - [before_seen]: as in [gap_fixed], but the response was made before
      any frame of the stream was there; [unnamed_seen]: made for no
      request.  Still a desync.

    Through an intermediary:
    - [gap_around]: [gap_fixed] as the client's connection, or as the one
      to a server, with any version on the other side;
    - [relayed_fixed]: an intermediary that opens the stream upstream, then
      sends there the request of its client, and passes on the response that
      was made in between.  SD 2.1 has a desync and SD 2.2 has none;
    - [soon_seen]: it passes on that response before it has sent any request
      there.  Both have a desync;
    - [newly_seen]: it answers a request of its client that is there and not
      begun with what it has for another.  SD 2.2 has a desync, SD 2.1 not
      yet, as nothing is used.  So [FSFinalNine.Newly_] is not empty.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFHpackWire HFXH3Free HFXH3Units HFXH3End HXMade3 HFXPairEx HFMultiEx HFExpectConnEx TRCommon TROrigin TRDesync TRDesyncPair TRSpots TRRelay TRSides TRTalk TRLink TRLinks TRLinkEx TRConn3 TRDesyncThree TRExact3 TRUnits3 TRVia3Ex TRMade3 TRMade3Ex FSJoin FSJoinState FSJoinEx FSJoinGap FSH3Side FSFinal FSFinalNine.
From FvHttp Require QARead QABound HFClientConn HFServerConn HFConn.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Sources, by computing *)
Definition openb (j : nat) (c : list cev) : bool := match said AtClient j (xs c) with [] => false | _ => true end.
Lemma openb_is j c : openb j c = true <-> Opened j c.
Proof. unfold openb, Opened. destruct (said AtClient j (xs c)); split; congruence. Qed.
Definition source_ (t : list wev) (i p : nat) : option (option nat * list cev) := match owner i p 0 (inner t) with None => None | Some k => cause [] k (inner t) end.
Lemma source_is t i p src c : source_ t i p = Some (src, c) -> exists k m0, Octet (inner t) i p k /\ Made (inner t) k src m0 /\ under m0 = c.
Proof.
  unfold source_. destruct (owner i p 0 (inner t)) as [k|] eqn:O; [|discriminate]. apply (owner_ok i p k (inner t) []) in O. intros C. apply (cause_ok src c (inner t) [] k) in C as (m0 & K & E). exists k, m0. auto.
Qed.
Lemma for_begun t i p j c : source_ t i p = Some (Some j, c) -> begunb j c = true -> Made_for Begun t i p j.
Proof. intros S B. apply source_is in S as (k & m0 & O & M & <-). exists k, m0. split; [exact O|]. split; [exact M|now apply begunb_is]. Qed.
Lemma for_opened t i p j c : source_ t i p = Some (Some j, c) -> openb j c = true -> Made_for Opened t i p j.
Proof. intros S B. apply source_is in S as (k & m0 & O & M & <-). exists k, m0. split; [exact O|]. split; [exact M|now apply openb_is]. Qed.
Lemma for_unopened t i p src c : source_ t i p = Some (src, c) -> match src with Some j => openb j c | None => false end = false -> Made_no t i p.
Proof. intros S B. apply source_is in S as (k & m0 & O & M & <-). exists k, src, m0. split; [exact O|]. split; [exact M|]. intros j -> X. apply openb_is in X. congruence. Qed.
(** With one response. *)
Lemma one_make t n Ev i p j : makes (inner t) = [Some n] -> Made_for Ev t i p j -> j = n.
Proof. intros E (k & m0 & _ & (m3 & M & _) & _). rewrite M, makes_app in E. cbn in E. destruct (makes m0) as [|x [|y l]]; cbn in E; injection E; congruence. Qed.
Lemma one_open t n a b : inner t = a ++ MMake (Some n) :: b -> makes a = [] -> makes b = [] -> (forall i p, Made_no t i p -> ~ Opened n (under a)) /\ forall i p j, Made_for Begun t i p j -> Begun n (under a).
Proof.
  intros E Ea Eb. assert (M0 : Made (inner t) 0 (Some n) a) by (exists b; rewrite Ea; auto).
  assert (K : forall k src m0, Made (inner t) k src m0 -> src = Some n /\ m0 = a).
  { intros k src m0 M. assert (Q : makes (inner t) = [Some n]) by (rewrite E, makes_app, Ea; change (makes (MMake (Some n) :: b)) with (Some n :: makes b); now rewrite Eb). assert (k = 0); [|subst k; exact (made_one _ _ _ _ _ _ M M0)].
    destruct M as (m3 & M & L). rewrite M, makes_app in Q. change (makes (MMake src :: m3)) with (src :: makes m3) in Q. destruct (makes m0) as [|x l]; [now subst k|destruct l; discriminate Q]. }
  split.
  - intros i p (k & src & m0 & _ & M & Z). destruct (K _ _ _ M) as [-> ->]. exact (Z _ eq_refl).
  - intros i p j (k & m0 & _ & M & B). destruct (K _ _ _ M) as [[= ->] ->]. exact B.
Qed.
(** Nothing is used, or only what was made for the request. *)
Lemma clean t s : WRun t s -> Good3 (conn t) -> (forall w, Sound3 w (xs (conn t))) -> Prompted (conn t) -> ~ Astray_open t -> ~ Desync_on (side3o t).
Proof. intros W G Sd Pr N D. apply N. exact (proj1 (sound3o _ _ W G Sd Pr) D). Qed.
Lemma clean_old t s : WRun t s -> Good3 (conn t) -> (forall w, Sound3 w (xs (conn t))) -> Prompted (conn t) -> ~ Astray t -> ~ Desync_on (side3 t).
Proof. intros W (Ow & Dt & Ff) Sd Pr N D. apply N. apply (desync3 _ _ W Ff Ow Dt) in D. exact (proj1 (sound_desync _ _ W Sd Pr) D). Qed.
Lemma unused_clean t : (forall i p n, ~ Takes t i p n) -> ~ Astray t /\ ~ Astray_open t.
Proof. intros N. split; intros (i & p & n & _ & T & _); exact (N _ _ _ T). Qed.
Ltac good3 := split; [one_way|split; [apply doneb_right; vm_compute; reflexivity|apply full_right; vm_compute; reflexivity]].
Ltac ends3 := split; [intros []; sound3|split; [apply promptb_right; vm_compute; reflexivity|good3]].
Ltac no_takes := intros ? ? ? T; unfold Takes in T; vm_compute in T; repeat (destruct T as [T|T]; [discriminate T|]); destruct T.

(** ** One connection *)
Theorem gap_fixed : g_run engine3 gap_ /\ Good3 (conn gap_) /\ Desync_on (side3 gap_) /\ ~ Desync_on (side3o gap_) /\ Core (Facts3o gap_).
Proof.
  destruct gap_there as (R & G & _ & _ & _ & D). destruct gap_ends as (Sd & Pr & Gd). split; [exact R|]. split; [exact G|]. split; [exact D|]. destruct R as (s & W).
  assert (N : ~ Desync_on (side3o gap_)) by (refine (clean _ _ W G _ _ (proj1 gap_open)); rewrite gap_conn; assumption). split; [exact N|]. now apply (exact3o _ _ W G).
Qed.
Definition strange_on (i : nat) : cev := CX (XSay AtClient i [Byte.x21; Byte.x00] (UFrame (FUnknown 33 [])) None).
Definition crossed_c : list cev := [strange_; strange_on 4; CX (XArrive AtClient 0 2); say_h 0; say_d 0; fin_ 0] ++ say_q 0 Byte.x61 qa ++ [come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0].
Definition crossed3 : list wev := put_next crossed_c 3 (fun _ _ => 0) [Some 4] (use 0 10 0).
Definition before3 : list wev := put_next gap_c 0 (fun _ _ => 0) [Some 0] (use 0 10 0).
Definition unnamed3 : list wev := put_next gap_c 2 (fun _ _ => 0) [None] (use 0 10 0).
Definition Seen_open (t : list wev) : Prop := g_run engine3 t /\ Good3 (conn t) /\ (forall w, Sound3 w (xs (conn t))) /\ Prompted (conn t) /\ Astray_open t /\ Desync_on (side3o t) /\ ~ Core (Facts3o t).
Lemma seen_open t i p n src c : goes_w t = true -> (forall w, Sound3 w (xs (conn t))) /\ Prompted (conn t) /\ Good3 (conn t) -> In (WTake i p n) t -> source_ t i p = Some (src, c) -> (match src with Some j => (j =? n) && openb j c | None => false end) = false -> Seen_open t.
Proof.
  intros R (Sd & Pr & G) T S B. apply goes_run in R as (s & W). assert (A : Astray_open t).
  { apply source_is in S as (k & m0 & O & M & <-). exists i, p, n, k. split; [exact T|]. split; [exact O|]. intros (m1 & M1 & X). destruct (made_one _ _ _ _ _ _ M M1) as [-> <-]. rewrite Nat.eqb_refl in B. apply openb_is in X. rewrite X in B. discriminate B. }
  assert (D : Desync_on (side3o t)) by now apply (sound3o _ _ W G Sd Pr). split; [now exists s|]. split; [exact G|]. split; [exact Sd|]. split; [exact Pr|]. split; [exact A|]. split; [exact D|]. intros C. exact (proj1 (exact3o _ _ W G) C D).
Qed.
(** Both requests were there when the response was made. *)
Theorem crossed_seen : Seen_open crossed3 /\ Made_for Opened crossed3 0 0 4 /\ exists m0, Made (inner crossed3) 0 (Some 4) m0 /\ Opened 0 (under m0) /\ Opened 4 (under m0).
Proof.
  split; [refine (seen_open crossed3 0 0 0 (Some 4) (firstn 3 crossed_c) _ _ _ _ _); [vm_compute; reflexivity| |vm_compute; tauto|vm_compute; reflexivity|vm_compute; reflexivity]|].
  - change (conn crossed3) with crossed_c. ends3.
  - split; [refine (for_opened _ _ _ _ (firstn 3 crossed_c) _ _); vm_compute; reflexivity|]. exists (firstn 3 (inner crossed3)). split; [exists (skipn 4 (inner crossed3)); split; vm_compute; reflexivity|]. split; apply openb_is; vm_compute; reflexivity.
Qed.
Theorem before_seen : Seen_open before3 /\ makes (inner before3) = makes (inner gap_).
Proof.
  split; [refine (seen_open before3 0 0 0 (Some 0) [] _ _ _ _ _); [vm_compute; reflexivity| |vm_compute; tauto|vm_compute; reflexivity|vm_compute; reflexivity]|vm_compute; reflexivity].
  change (conn before3) with gap_c. exact gap_ends.
Qed.
Theorem unnamed_seen : Seen_open unnamed3.
Proof.
  refine (seen_open unnamed3 0 0 0 None (firstn 2 gap_c) _ _ _ _ _); [vm_compute; reflexivity| |vm_compute; tauto|vm_compute; reflexivity|vm_compute; reflexivity].
  change (conn unnamed3) with gap_c. exact gap_ends.
Qed.

(** ** Through an intermediary *)
Local Abbreviation E_ := (engine_of (QARead.std px) cl2 px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation law := (lawful_of (QARead.std px) cl2 px So).
Local Abbreviation F_ vd vu := (Final_desync (QARead.std px) (QARead.std px) cl2 px cl2 px vd vu).
Lemma nothing_final v : ~ Desync_on (sideF_of (QARead.std px) cl2 px v []).
Proof.
  destruct (nothing_yet v) as (G & N & _). intros D. apply N. apply (one_split _ _ _ So v []); [exact (g_here _ (law v))|exact G|now left].
Qed.
(** One connection, and an intermediary that makes the rest itself. *)
Section Lifted.
Variables (r : QARead.rule) (c : HFClientConn.ccfg) (s : HFServerConn.scfg) (v v' : version).
Hypothesis Sr : QABound.Solid r.
Local Abbreviation X := (engine_of r c s v).
Theorem final_lift_dn w : g_run X w -> g_good X w -> let t := lift_dn X (E_ v') w in JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\ dn _ _ t = w /\ (forall k, ups _ _ k t = []) /\
  (Link_desync _ _ t <-> Desync_on (g_side X w)) /\ (Final_desync r (QARead.std px) c s cl2 px v v' t <-> Desync_on (sideF_of r c s v w)).
Proof.
  intros R G t. destruct (nothing_yet v') as (Gv & Nv & _). destruct (lift_dn_is X (E_ v') (lawful_of r c s Sr v) (law v') w R G Gv Nv) as (Rt & Gt & O & Ed & Eu & V). change (lift_dn X (E_ v') w) with t in Rt, Gt, O, Ed, Eu, V.
  do 6 (split; [assumption|]). rewrite (final_is r (QARead.std px) c s cl2 px Sr So v v' t Rt Gt), Ed.
  assert (By : All_by X (E_ v') (fun _ _ => Some []) (fun _ _ => Some ProxyOwn) t) by (intros e I; unfold t, lift_dn, dns in I; apply in_map_iff in I as (e0 & <- & _); reflexivity).
  split; [|now left]. intros [Y|[(k & Y)|[(x & p & q & i & k & y & p' & _ & _ & (l & Rl & I) & _)|(k & j & t1 & e & ds & t2 & E & x & p & l & y & p' & q' & _ & _ & El & I & _)]]]; [exact Y|rewrite Eu in Y; destruct (nothing_final v' Y)| |].
  - apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in Rl. injection Rl as ->. destruct I.
  - pose proof (By (JDn _ _ e ds) ltac:(rewrite E; apply in_or_app; right; now left)) as Q. cbn in Q. subst ds. injection El as <-. destruct I.
Qed.
Theorem final_lift_up w : g_run X w -> g_good X w -> g_good X [] -> ~ Desync_on (g_side X []) -> let t := lift_up (E_ v') X w in JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\ dn _ _ t = [] /\ (forall k, ups _ _ k t = match k with 0 => w | _ => [] end) /\
  (Link_desync _ _ t <-> Desync_on (g_side X w)) /\ (Final_desync (QARead.std px) r cl2 px c s v' v t <-> Desync_on (sideF_of r c s v w)).
Proof.
  intros R G G0 N0 t. destruct (nothing_yet v') as (Gv & Nv & _). destruct (lift_up_is (E_ v') X (law v') (lawful_of r c s Sr v) w R G Gv Nv G0 N0) as (Rt & Gt & O & Ed & Eu & V). change (lift_up (E_ v') X w) with t in Rt, Gt, O, Ed, Eu, V.
  do 6 (split; [assumption|]). rewrite (final_is (QARead.std px) r cl2 px c s So Sr v' v t Rt Gt), Ed.
  assert (Nd : forall e ds, ~ In (JDn _ _ e ds) t) by (intros e ds I; unfold t, lift_up, upsw in I; apply in_map_iff in I as (e0 & I & _); discriminate I).
  assert (Nf : ~ Desync_on (sideF_of r c s v [])) by (intros D; apply N0; apply (one_split _ _ _ Sr v []); [exact (g_here _ (lawful_of r c s Sr v))|exact G0|now left]).
  split.
  - intros [Y|[(k & Y)|[(x & p & q & i & k & y & p' & _ & _ & (l & (t1 & e & ds & t2 & E & _) & _) & _)|(k & j & t1 & e & ds & t2 & E & _)]]]; [destruct (nothing_final v' Y)|rewrite Eu in Y; destruct k; [exact Y|destruct (Nf Y)]| |];
      (destruct (Nd e ds); rewrite E; apply in_or_app; right; now left).
  - intros Y. right. left. exists 0. rewrite Eu. exact Y.
Qed.
End Lifted.
Theorem gap_around v : (exists t : list (jev (E_ Http3) (E_ v)), dn _ _ t = gap_ /\ JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\ Link_desync _ _ t /\ ~ F_ Http3 v t) /\
  (exists t : list (jev (E_ v) (E_ Http3)), (forall c, ups _ _ c t = match c with 0 => gap_ | _ => [] end) /\ JRun _ _ t /\ Goods _ _ t /\ On_record _ _ t /\ Link_desync _ _ t /\ ~ F_ v Http3 t).
Proof.
  destruct gap_fixed as (R & G & D & N & _). destruct (nothing_yet Http3) as (G3 & N3 & _). split.
  - destruct (final_lift_dn _ cl2 px Http3 v So gap_ R G) as (Rt & Gt & O & Ed & _ & V & V'). exists (lift_dn (E_ Http3) (E_ v) gap_). do 4 (split; [assumption|]). split; [exact (proj2 V D)|]. intros X. exact (N (proj1 V' X)).
  - destruct (final_lift_up _ cl2 px Http3 v So gap_ R G G3 N3) as (Rt & Gt & O & _ & Eu & V & V'). exists (lift_up (E_ v) (E_ Http3) gap_). do 4 (split; [assumption|]). split; [exact (proj2 V D)|]. intros X. exact (N (proj1 V' X)).
Qed.

(** *** What is passed on, with HTTP/3 on both sides *)
Local Abbreviation E3 := engine3.
Local Abbreviation J3 := (jev engine3 engine3).
Lemma rec_by ds o (t : list J3) i p l : All_by E3 E3 ds o t -> JRun E3 E3 t -> Is_made (side3 (dn E3 E3 t)) i p -> ds i p = l -> Rec_of E3 E3 t i p l.
Proof. intros By R M E. destruct (rec_there _ _ lawful3 _ _ _ R M) as (r & Rc). pose proof (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By Rc) as Q. now rewrite <- E, <- Q. Qed.
Lemma sent_by ds o (t : list J3) c j r : All_by E3 E3 ds o t -> JRun E3 E3 t -> Is_asked (side3 (ups E3 E3 c t)) j -> o c j = r -> Sent_as E3 E3 t c j r.
Proof. intros By R A E. destruct (sent_there _ _ lawful3 _ _ _ R A) as (r' & S). pose proof (TRLinkEx.by_sent _ _ _ _ _ _ _ _ By S) as Q. now rewrite <- E, <- Q. Qed.
Lemma head_heard (w : list wev) k : forallb (in_message 0 (heard AtClient 0 (xs (conn w)))) (seq 0 k) = true -> forall p, p < k -> g_came E3 w 0 p.
Proof. intros H p L. split; [reflexivity|]. apply in_message_dec. rewrite forallb_forall in H. apply H, in_seq. lia. Qed.
Lemma nil3 : g_good E3 [] /\ ~ Desync_on (side3 []) /\ ~ Desync_on (side3o []).
Proof. destruct (nothing_yet Http3) as (G & N & _). split; [exact G|]. split; [exact N|exact (nothing_final Http3)]. Qed.

(** The stream upstream is opened and its response has come; nothing was
    sent there yet. *)
Definition soon_c : list cev := [strange_; CX (XArrive AtClient 0 2); say_h 0; say_d 0; fin_ 0; come 0 10; get_h 0].
Definition soon_u : list wev := put_next soon_c 2 (fun _ _ => 0) [Some 0] [].
Definition plain_c : list cev := say_q 0 Byte.x61 qa ++ get_q 0 Byte.x61 qa ++ [say_h 0].
Definition plain_d : list wev := put_next plain_c 7 (fun _ _ => 0) [Some 0] [].
Definition from_0 (k i p : nat) : option (list (nat * (nat * nat))) := if (i =? k) && (p <? 5) then Some [(0, (0, p))] else Some [].
Lemma from_0_in k i p l c y p' : from_0 k i p = Some l -> In (c, (y, p')) l -> i = k /\ c = 0 /\ y = 0 /\ p' = p /\ p < 5.
Proof.
  unfold from_0. intros E I. destruct (Nat.eqb_spec i k) as [->|N]; cbn [andb] in E; [|injection E as <-; destruct I]. destruct (Nat.ltb_spec p 5) as [L|L]; injection E as <-; [|destruct I]. destruct I as [I|[]]. injection I as <- <- <-. auto.
Qed.
Definition soon_t : list J3 := upsw E3 E3 0 (fun _ => None) soon_u ++ dns E3 E3 (from_0 0) plain_d.
Definition Whole_run3 (w : list wev) : Prop := (exists s, WRun w s) /\ Good3 (conn w) /\ ~ Desync_on (side3 w) /\ ~ Desync_on (side3o w).
Lemma whole_run3 w : goes_w w = true -> (forall i p n, ~ Takes w i p n) -> (forall r, Sound3 r (xs (conn w))) /\ Prompted (conn w) /\ Good3 (conn w) -> Whole_run3 w.
Proof.
  intros R T (Sd & Pr & G). apply goes_run in R as (s & W). destruct (unused_clean _ T) as [N1 N2]. split; [now exists s|]. split; [exact G|]. split; [exact (clean_old _ _ W G Sd Pr N1)|exact (clean _ _ W G Sd Pr N2)].
Qed.
Local Abbreviation fin := (final_is (QARead.std px) (QARead.std px) cl2 px cl2 px So So Http3 Http3).
Lemma asked_by w j : is_req j -> begunb j (conn w) = true -> Is_asked (side3 w) j.
Proof. intros Rq B. exists ((j, true), 0). split; [exact I|]. apply asked_begun; [exact Rq|now apply begunb_is]. Qed.
Lemma asked_begunb w j : Is_asked (side3 w) j -> begunb j (conn w) = true.
Proof. intros (q & H). apply asked3 in H as (_ & Rq & N). apply begunb_is. exact (full_begun _ _ Rq N). Qed.
Lemma made_by w s i p v : WRun w s -> source_ w i p = Some v -> Is_made (side3 w) i p.
Proof. intros W S. destruct v as [src c]. apply source_is in S as (k & _ & O & _). apply (made3 _ _ i p W). now exists k. Qed.

Lemma soon_ends : (forall r, Sound3 r (xs (conn soon_u))) /\ Prompted (conn soon_u) /\ Good3 (conn soon_u).
Proof. change (conn soon_u) with soon_c. ends3. Qed.
Lemma plain_ends3 : (forall r, Sound3 r (xs (conn plain_d))) /\ Prompted (conn plain_d) /\ Good3 (conn plain_d).
Proof. change (conn plain_d) with plain_c. ends3. Qed.
(** Passed on before anything was sent for it. *)
Theorem soon_seen : JRun E3 E3 soon_t /\ Goods E3 E3 soon_t /\ On_record E3 E3 soon_t /\ Early_ (QARead.std px) (QARead.std px) cl2 px cl2 px Http3 Http3 soon_t 0 0 /\ F_ Http3 Http3 soon_t /\ Link_desync E3 E3 soon_t.
Proof.
  assert (Wu : Whole_run3 soon_u) by (apply whole_run3; [vm_compute; reflexivity|no_takes|exact soon_ends]).
  assert (Wd : Whole_run3 plain_d) by (apply whole_run3; [vm_compute; reflexivity|no_takes|exact plain_ends3]).
  destruct Wu as ((su & Ru) & Gu & _ & _), Wd as ((s & Rd) & Gd & _ & _). destruct nil3 as (G0 & _).
  pose proof (upsw_is E3 E3 0 (fun _ => None) soon_u) as [Xd Xu]. pose proof (dns_is E3 E3 (from_0 0) plain_d) as [Yd Yu].
  assert (Ed : dn E3 E3 soon_t = plain_d) by (unfold soon_t; rewrite dn_app, Xd, Yd; reflexivity).
  assert (Eu : forall c, ups E3 E3 c soon_t = match c with 0 => soon_u | _ => [] end) by (intros c; unfold soon_t; rewrite ups_app, Xu, Yu, app_nil_r; now destruct c).
  assert (R1 : JRun E3 E3 (upsw E3 E3 0 (fun _ => None) soon_u)) by (apply (upsw_run E3 E3 lawful3 0 (fun _ => None) [] soon_u (JR_here _ _)); [now exists su|discriminate]).
  assert (R : JRun E3 E3 soon_t).
  { apply (dns_run E3 E3 lawful3 (from_0 0) _ _ R1); [rewrite Xd; now exists s|right]. intros x p l c y p' E I. destruct (from_0_in _ _ _ _ _ _ _ E I) as (_ & -> & -> & -> & L). rewrite Xu. cbn [Nat.eqb]. refine (head_heard soon_u 5 _ _ L). vm_compute. reflexivity. }
  assert (G : Goods E3 E3 soon_t) by (split; [rewrite Ed; exact Gd|intros c; rewrite Eu; destruct c; [exact Gu|exact G0]]).
  assert (By : All_by E3 E3 (from_0 0) (fun _ _ => None) soon_t) by (intros e I; unfold soon_t in I; apply in_app_or in I as [I|I]; apply in_map_iff in I as (e0 & <- & _); reflexivity).
  assert (Na : forall c j, ~ Is_asked (side3 (ups E3 E3 c soon_t)) j).
  { intros c j A. rewrite Eu in A. destruct c as [|c]; [|exact (g_none_yet _ lawful3 _ A)]. destruct A as (q & A). apply asked3 in A as (_ & Rq & N). apply N. unfold full3, wrote3. destruct (Nat.eq_dec j 0) as [->|Nj]; [vm_compute; reflexivity|]. replace (said (wr true) j (xs (conn soon_u))) with (@nil (bytes * unit3)); [reflexivity|]. destruct j; [now destruct Nj|vm_compute; reflexivity]. }
  assert (O : On_record E3 E3 soon_t).
  { split; [intros x p X; apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ By) in X; unfold from_0 in X; destruct ((x =? 0) && (p <? 5)); discriminate X|]. intros c j X. exact (Na _ _ (sent_asked _ _ lawful3 _ _ _ _ R X)). }
  assert (Fd : Made_for Begun plain_d 0 0 0) by (refine (for_begun _ _ _ _ (firstn 7 plain_c) _ _); vm_compute; reflexivity).
  assert (Fu : Made_for Opened soon_u 0 0 0) by (refine (for_opened _ _ _ _ (firstn 2 soon_c) _ _); vm_compute; reflexivity).
  assert (Dr : drew_ E3 E3 soon_t 0 0 0 0 0) by (exists [(0, (0, 0))]; split; [refine (rec_by _ _ _ _ _ _ By R _ _); [rewrite Ed; left; exists ((0, true), 0), 0; auto|reflexivity]|now left]).
  assert (Er : Early_ (QARead.std px) (QARead.std px) cl2 px cl2 px Http3 Http3 soon_t 0 0).
  { refine (unbegun_early _ _ _ _ lawful3 lawful3 lawful3o lawful3o (wider_of (QARead.std px) cl2 px Http3) soon_t 0 0 0 0 0 ((0, true), 0) 0 R G Dr _ _ _ _ (Na 0 0)).
    - exists ((0, true), 0), 0. split; [|reflexivity]. rewrite Ed. now apply for_wider.
    - cbn beta. rewrite Eu. exact (sound_sourced (conn soon_u) (proj1 soon_ends)).
    - cbn beta. rewrite Eu. exists 0. auto.
    - cbn beta. rewrite Eu. apply K_asked; [reflexivity|]. apply openb_is. vm_compute. reflexivity. }
  split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [exact Er|]. split; [apply (fin _ R G); right; right; right; eauto|].
  apply (link_is E3 E3 lawful3 lawful3 _ R G). right. right. exists 0, 0, ((0, true), 0), 0, 0, 0, 0. rewrite Ed, Eu. split; [now exists 0|]. split; [split; [exact I|apply asked_begun; [reflexivity|apply begunb_is; vm_compute; reflexivity]]|]. split; [exact Dr|left].
  destruct (made_by soon_u su 0 0 _ Ru ltac:(vm_compute; reflexivity)) as [(q & F)|Z]; [exfalso|exact Z].
  destruct (f_req _ (g_fair _ lawful3 soon_u (ex_intro _ su Ru) Gu) _ _ _ F) as (j & A & _). apply (Na 0 j). rewrite Eu. now exists q.
Qed.

(** *** The request upstream is sent first *)
Section Passed.
Variables (d1 d2 u : list wev) (k : nat).
Hypothesis Wd : Whole_run3 (d1 ++ d2).
Hypothesis Wu : Whole_run3 u.
Hypothesis As : begunb 0 (conn d1) = true.
Hypothesis Hd : forallb (in_message 0 (heard AtClient 0 (xs (conn u)))) (seq 0 5) = true.
Hypothesis N1 : inner d1 = map MConn (conn d1).
Definition passed : list J3 := (dns E3 E3 (from_0 k) d1 ++ upsw E3 E3 0 (fun _ => Some (ClientRequest 0)) u) ++ dns E3 E3 (from_0 k) d2.
Lemma passed_dn : dn E3 E3 passed = d1 ++ d2.
Proof. unfold passed. rewrite !dn_app, !(proj1 (dns_is _ _ _ _)), (proj1 (upsw_is _ _ _ _ _)), app_nil_r. reflexivity. Qed.
Lemma passed_up c : ups E3 E3 c passed = match c with 0 => u | _ => [] end.
Proof. unfold passed. rewrite !ups_app, !(proj2 (dns_is _ _ _ _)), (proj2 (upsw_is _ _ _ _ _)), app_nil_r. now destruct c. Qed.
Lemma passed_by : All_by E3 E3 (from_0 k) (fun _ _ => Some (ClientRequest 0)) passed.
Proof. intros e I. unfold passed in I. apply in_app_or in I as [I|I]; [apply in_app_or in I as [I|I]|]; apply in_map_iff in I as (e0 & <- & _); reflexivity. Qed.
Lemma none_first i p : ~ Is_made (side3 d1) i p.
Proof.
  destruct Wd as (Rd & _). destruct (g_front _ lawful3 d1 d2 Rd) as (s1 & R1). intros M. apply (made3 _ _ i p R1) in M as (k0 & m1 & txt & w & fs & m2 & E & _). rewrite N1 in E.
  assert (I : In (MPut k0 (CX (XSay AtServer i txt w fs))) (map MConn (conn d1))) by (rewrite E; apply in_or_app; right; now left). apply in_map_iff in I as (x & I & _). discriminate I.
Qed.
Lemma passed_run : JRun E3 E3 passed /\ Goods E3 E3 passed /\ On_record E3 E3 passed.
Proof.
  destruct Wd as (Rd & Gd & _), Wu as (Ru & Gu & _). pose proof (g_front _ lawful3 d1 d2 Rd) as R1. destruct nil3 as (G0 & _).
  assert (S1 : JRun E3 E3 (dns E3 E3 (from_0 k) d1)) by (apply (dns_run E3 E3 lawful3 (from_0 k) [] d1 (JR_here _ _)); [exact R1|left; exact none_first]).
  assert (S2 : JRun E3 E3 (dns E3 E3 (from_0 k) d1 ++ upsw E3 E3 0 (fun _ => Some (ClientRequest 0)) u)).
  { apply (upsw_run E3 E3 lawful3); [exact S1|rewrite (proj2 (dns_is _ _ _ _)); exact Ru|]. intros j i [= <-]. rewrite (proj1 (dns_is _ _ _ _)). apply asked_by; [reflexivity|exact As]. }
  assert (R : JRun E3 E3 passed).
  { apply (dns_run E3 E3 lawful3); [exact S2|rewrite dn_app, (proj1 (dns_is _ _ _ _)), (proj1 (upsw_is _ _ _ _ _)), app_nil_r; exact Rd|right]. intros x p l c y p' E I. destruct (from_0_in _ _ _ _ _ _ _ E I) as (_ & -> & -> & -> & L).
    rewrite ups_app, (proj2 (dns_is _ _ _ _)), (proj2 (upsw_is _ _ _ _ _)). exact (head_heard u 5 Hd _ L). }
  split; [exact R|]. split; [split; [rewrite passed_dn; exact Gd|intros c; rewrite passed_up; destruct c; [exact Gu|exact G0]]|].
  split; [intros x p X; apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ passed_by) in X; unfold from_0 in X; destruct ((x =? k) && (p <? 5)); discriminate X|intros c j X; apply (TRLinkEx.by_sent _ _ _ _ _ _ _ _ passed_by) in X; discriminate X].
Qed.
Lemma passed_draws p : p < 5 -> Is_made (side3 (d1 ++ d2)) k p -> drew_ E3 E3 passed k p 0 0 p.
Proof.
  intros L M. exists [(0, (0, p))]. split; [|now left]. refine (rec_by _ _ _ _ _ _ passed_by (proj1 passed_run) _ _); [now rewrite passed_dn|]. unfold from_0. now rewrite Nat.eqb_refl, (proj2 (Nat.ltb_lt _ _) L).
Qed.
Lemma passed_drew x p c y p' : drew_ E3 E3 passed x p c y p' -> x = k /\ c = 0 /\ y = 0 /\ p' = p /\ p < 5.
Proof. intros (l & Rl & I). apply (TRLinkEx.by_rec _ _ _ _ _ _ _ _ passed_by) in Rl. exact (from_0_in _ _ _ _ _ _ _ (eq_sym Rl) I). Qed.
Lemma passed_sent j : begunb j (conn u) = true -> is_req j -> snt_ E3 E3 passed 0 j (ClientRequest 0).
Proof. intros B Rq. refine (sent_by _ _ _ 0 j _ passed_by (proj1 passed_run) _ eq_refl). rewrite passed_up. now apply asked_by. Qed.
(** Everything on record upstream is begun there when it is passed on. *)
Lemma passed_early c j : begunb 0 (conn u) = true -> (forall i p j, Made_for Opened u i p j -> j = 0) -> ~ Early_ (QARead.std px) (QARead.std px) cl2 px cl2 px Http3 Http3 passed c j.
Proof.
  intros B Oj. change (~ Early E3 E3 side3o side3o passed c j). intros (t1 & e & ds & t2 & E & x & p & l & y & p' & q' & [M M0] & _ & El & I & F & A & N).
  pose proof (passed_by (JDn _ _ e ds) ltac:(rewrite E; apply in_or_app; right; now left)) as Q. cbn in Q. subst ds. destruct (from_0_in _ _ _ _ _ _ _ El I) as (-> & -> & -> & -> & _).
  assert (Later : forall w, t1 = (dns E3 E3 (from_0 k) d1 ++ upsw E3 E3 0 (fun _ => Some (ClientRequest 0)) u) ++ w -> dn E3 E3 t1 = d1 ++ dn E3 E3 w -> False).
  { intros w -> _. apply N. assert (X : ups E3 E3 0 ((dns E3 E3 (from_0 k) d1 ++ upsw E3 E3 0 (fun _ => Some (ClientRequest 0)) u) ++ w) = u ++ ups E3 E3 0 w) by (rewrite !ups_app, (proj2 (dns_is _ _ _ _)), (proj2 (upsw_is _ _ _ _ _)); reflexivity).
    rewrite X in F, A |- *. assert (Pu : ups E3 E3 0 w = []).
    { pose proof (f_equal (ups E3 E3 0) E) as Z. rewrite passed_up, ups_app, X in Z. cbn in Z. apply (f_equal (@List.length _)) in Z. rewrite !length_app in Z. destruct (ups E3 E3 0 w); [reflexivity|cbn in Z; lia]. }
    rewrite Pu, app_nil_r in F, A |- *. destruct F as (j0 & F & ->). apply asks3o_is in A as (Ej & _). injection Ej as ->. rewrite (Oj _ _ _ F). apply asked_by; [reflexivity|exact B]. }
  unfold passed in E. apply app_eq_app in E as (w & [[E1 E2]|[E1 E2]]).
  - destruct w as [|e0 w]; [rewrite app_nil_r in E1; apply (Later []); [now rewrite app_nil_r|rewrite <- E1, dn_app, (proj1 (dns_is _ _ _ _)), (proj1 (upsw_is _ _ _ _ _)); reflexivity]|]. cbn in E2. injection E2 as <- _.
    apply (none_first k p). pose proof (f_equal (dn E3 E3) E1) as Z. rewrite dn_app, (proj1 (dns_is _ _ _ _)), (proj1 (upsw_is _ _ _ _ _)), app_nil_r, dn_app in Z. cbn [dn flat_map app] in Z. change (e :: flat_map _ w) with ([e] ++ dn E3 E3 w) in Z. rewrite app_assoc in Z. rewrite Z. exact (made_grows _ _ _ _ (grows3 _ _) M).
  - apply (Later w E1). rewrite E1, dn_app, dn_app, (proj1 (dns_is _ _ _ _)), (proj1 (upsw_is _ _ _ _ _)), app_nil_r. reflexivity.
Qed.
End Passed.
Definition rel_c : list cev := [strange_; CX (XArrive AtClient 0 2); say_h 0] ++ say_q 0 Byte.x61 qa ++ [come 0 5; get_h 0].
Definition rel_u : list wev := put_next rel_c 2 (fun _ _ => 0) [Some 0] [].
Lemma rel_ends : (forall r, Sound3 r (xs (conn rel_u))) /\ Prompted (conn rel_u) /\ Good3 (conn rel_u).
Proof. change (conn rel_u) with rel_c. ends3. Qed.
Definition relayed : list J3 := passed (firstn 7 plain_d) (skipn 7 plain_d) rel_u 0.
Theorem relayed_fixed : JRun E3 E3 relayed /\ Goods E3 E3 relayed /\ On_record E3 E3 relayed /\ drew_ E3 E3 relayed 0 0 0 0 0 /\ snt_ E3 E3 relayed 0 0 (ClientRequest 0) /\ Link_desync E3 E3 relayed /\ ~ F_ Http3 Http3 relayed /\ Drawn_ahead (QARead.std px) (QARead.std px) cl2 px cl2 px Http3 Http3 relayed.
Proof.
  assert (Wd : Whole_run3 (firstn 7 plain_d ++ skipn 7 plain_d)) by (rewrite firstn_skipn; apply whole_run3; [vm_compute; reflexivity|no_takes|exact plain_ends3]).
  assert (Wu : Whole_run3 rel_u) by (apply whole_run3; [vm_compute; reflexivity|no_takes|exact rel_ends]).
  assert (Hd : forallb (in_message 0 (heard AtClient 0 (xs (conn rel_u)))) (seq 0 5) = true) by (vm_compute; reflexivity).
  assert (N1 : inner (firstn 7 plain_d) = map MConn (conn (firstn 7 plain_d))) by (vm_compute; reflexivity).
  destruct (passed_run _ _ _ 0 Wd Wu ltac:(vm_compute; reflexivity) Hd N1) as (R & G & O). fold relayed in R, G, O.
  pose proof (passed_dn (firstn 7 plain_d) (skipn 7 plain_d) rel_u 0) as Ed. rewrite firstn_skipn in Ed. fold relayed in Ed. pose proof (passed_up (firstn 7 plain_d) (skipn 7 plain_d) rel_u 0) as Eu. fold relayed in Eu.
  assert (Fd : Made_for Begun plain_d 0 0 0) by (refine (for_begun _ _ _ _ (firstn 7 plain_c) _ _); vm_compute; reflexivity).
  assert (Fu : Made_for Opened rel_u 0 0 0) by (refine (for_opened _ _ _ _ (firstn 2 rel_c) _ _); vm_compute; reflexivity).
  assert (Dr : drew_ E3 E3 relayed 0 0 0 0 0) by (refine (passed_draws _ _ _ 0 Wd Wu _ Hd N1 0 _ _); [vm_compute; reflexivity|lia|rewrite firstn_skipn; left; exists ((0, true), 0), 0; auto]).
  assert (Md : makes (inner plain_d) = [Some 0]) by (vm_compute; reflexivity). assert (Mu : makes (inner rel_u) = [Some 0]) by (vm_compute; reflexivity).
  destruct (one_open rel_u 0 (firstn 2 (inner rel_u)) (skipn 3 (inner rel_u)) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [Un Ub].
  assert (Nu : forall i p, ~ Made_no rel_u i p) by (intros i p Z; apply (Un i p Z), openb_is; vm_compute; reflexivity).
  destruct (proj1 Wu) as (su & Ru). pose proof (proj1 (proj2 Wu)) as Gu.
  assert (Zu : Made_none rel_u 0 0).
  { destruct (made_by rel_u su 0 0 _ Ru ltac:(vm_compute; reflexivity)) as [(q & j & F & _)|Z]; [exfalso|exact Z]. apply Ub in F. apply begunb_is in F. vm_compute in F. discriminate F. }
  split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [exact Dr|]. split; [refine (passed_sent _ _ _ 0 Wd Wu _ Hd N1 0 _ eq_refl); vm_compute; reflexivity|].
  split; [|split].
  - apply (link_is E3 E3 lawful3 lawful3 _ R G). right. right. exists 0, 0, ((0, true), 0), 0, 0, 0, 0. rewrite Ed, Eu. split; [now exists 0|]. split; [split; [exact I|apply asked_begun; [reflexivity|apply begunb_is; vm_compute; reflexivity]]|]. split; [exact Dr|now left].
  - intros X. apply (fin _ R G) in X as [X|[(c & X)|[(x & p & q & i & c & y & p' & F & A & D & H)|(c & j & X)]]].
    + change (Desync_on (side3o (dn E3 E3 relayed))) in X. rewrite Ed in X. destruct Wd as (_ & _ & _ & N). rewrite firstn_skipn in N. exact (N X).
    + change (Desync_on (side3o (ups E3 E3 c relayed))) in X. rewrite Eu in X. destruct c; [exact (proj2 (proj2 (proj2 Wu)) X)|exact (proj2 (proj2 nil3) X)].
    + change (drew_ E3 E3 relayed x p c y p') in D. apply passed_drew in D as (-> & -> & -> & -> & _). change (s_for (side3o (dn E3 E3 relayed)) 0 p q) in F. change (s_deeds (side3o (dn E3 E3 relayed)) (Asked q i)) in A. rewrite Ed in F, A.
      destruct F as (j0 & F & ->). apply asks3o_is in A as (Q & _). injection Q as ->. rewrite (one_make _ _ _ _ _ _ Md F) in H. destruct H as [Z|(q' & j & o & _ & _ & S & Ne)].
      * change (s_none (side3o (ups E3 E3 0 relayed)) 0 p) in Z. rewrite Eu in Z. exact (Nu _ _ Z).
      * change (snt_ E3 E3 relayed 0 j o) in S. apply (TRLinkEx.by_sent _ _ _ _ _ _ _ _ (passed_by _ _ _ 0)) in S. injection S as ->. now apply Ne.
    + refine (passed_early (firstn 7 plain_d) (skipn 7 plain_d) rel_u 0 Wd N1 c j _ _ X); [vm_compute; reflexivity|]. intros i p j0 F. exact (one_make _ _ _ _ _ _ Mu F).
  - exists 0, 0, ((0, true), 0), 0, 0, 0, 0, ((0, true), 0). change (s_for (side3 (dn E3 E3 relayed)) 0 0 ((0, true), 0) /\ s_deeds (side3 (dn E3 E3 relayed)) (Asked ((0, true), 0) 0) /\ drew_ E3 E3 relayed 0 0 0 0 0 /\ s_none (side3 (ups E3 E3 0 relayed)) 0 0 /\ s_for (side3o (ups E3 E3 0 relayed)) 0 0 ((0, true), 0)).
    rewrite Ed, Eu. split; [now exists 0|]. split; [split; [exact I|apply asked_begun; [reflexivity|apply begunb_is; vm_compute; reflexivity]]|]. split; [exact Dr|]. split; [exact Zu|now exists 0].
Qed.

(** *** The answer to a request that is not begun, from another's *)
Definition newly_c : list cev := say_q 0 Byte.x61 qa ++ get_q 0 Byte.x61 qa ++ [strange_on 4; CX (XArrive AtClient 4 2); say_h 4].
Definition newly_d : list wev := put_next newly_c 9 (fun _ _ => 0) [Some 4] [].
Definition asked_c : list cev := plain_c ++ [come 0 5; get_h 0].
Definition asked_u : list wev := put_next asked_c 7 (fun _ _ => 0) [Some 0] [].
Lemma newly_ends : (forall r, Sound3 r (xs (conn newly_d))) /\ Prompted (conn newly_d) /\ Good3 (conn newly_d).
Proof. change (conn newly_d) with newly_c. ends3. Qed.
Lemma asked_ends : (forall r, Sound3 r (xs (conn asked_u))) /\ Prompted (conn asked_u) /\ Good3 (conn asked_u).
Proof. change (conn asked_u) with asked_c. ends3. Qed.
Definition newly_t : list J3 := passed (firstn 9 newly_d) (skipn 9 newly_d) asked_u 4.
Theorem newly_seen : JRun E3 E3 newly_t /\ Goods E3 E3 newly_t /\ On_record E3 E3 newly_t /\ Newly_ (QARead.std px) (QARead.std px) cl2 px cl2 px Http3 Http3 newly_t /\ F_ Http3 Http3 newly_t /\ ~ Link_desync E3 E3 newly_t.
Proof.
  assert (Wd : Whole_run3 (firstn 9 newly_d ++ skipn 9 newly_d)) by (rewrite firstn_skipn; apply whole_run3; [vm_compute; reflexivity|no_takes|exact newly_ends]).
  assert (Wu : Whole_run3 asked_u) by (apply whole_run3; [vm_compute; reflexivity|no_takes|exact asked_ends]).
  assert (Hd : forallb (in_message 0 (heard AtClient 0 (xs (conn asked_u)))) (seq 0 5) = true) by (vm_compute; reflexivity).
  assert (N1 : inner (firstn 9 newly_d) = map MConn (conn (firstn 9 newly_d))) by (vm_compute; reflexivity).
  destruct (passed_run _ _ _ 4 Wd Wu ltac:(vm_compute; reflexivity) Hd N1) as (R & G & O). fold newly_t in R, G, O.
  pose proof (passed_dn (firstn 9 newly_d) (skipn 9 newly_d) asked_u 4) as Ed. rewrite firstn_skipn in Ed. fold newly_t in Ed. pose proof (passed_up (firstn 9 newly_d) (skipn 9 newly_d) asked_u 4) as Eu. fold newly_t in Eu.
  assert (Fd : Made_for Opened newly_d 4 0 4) by (refine (for_opened _ _ _ _ (firstn 9 newly_c) _ _); vm_compute; reflexivity).
  assert (Fu : Made_for Begun asked_u 0 0 0) by (refine (for_begun _ _ _ _ (firstn 7 asked_c) _ _); vm_compute; reflexivity).
  destruct (one_open newly_d 4 (firstn 9 (inner newly_d)) (skipn 10 (inner newly_d)) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as [_ Db].
  assert (Nd : forall i p j, ~ Made_for Begun newly_d i p j) by (intros i p j F; apply Db, begunb_is in F; vm_compute in F; discriminate F).
  destruct (proj1 Wd) as (s & Rd). rewrite firstn_skipn in Rd.
  assert (Md : Is_made (side3 newly_d) 4 0) by (refine (made_by newly_d s 4 0 _ Rd _); vm_compute; reflexivity).
  assert (Zd : Made_none newly_d 4 0) by (destruct Md as [(q & j & F & _)|Z]; [destruct (Nd _ _ _ F)|exact Z]).
  assert (Dr : drew_ E3 E3 newly_t 4 0 0 0 0) by (refine (passed_draws _ _ _ 4 Wd Wu _ Hd N1 0 _ _); [vm_compute; reflexivity|lia|rewrite firstn_skipn; exact Md]).
  assert (Sn : snt_ E3 E3 newly_t 0 0 (ClientRequest 0)) by (refine (passed_sent _ _ _ 4 Wd Wu _ Hd N1 0 _ eq_refl); vm_compute; reflexivity).
  assert (Ne : ~ Early E3 E3 side3o side3o newly_t 0 0) by (refine (passed_early (firstn 9 newly_d) (skipn 9 newly_d) asked_u 4 Wd N1 0 0 _ _); [vm_compute; reflexivity|]; intros i p j F; refine (one_make _ _ _ _ _ _ _ F); vm_compute; reflexivity).
  assert (Nw : Newly E3 E3 side3o side3o newly_t).
  { exists 4, 0, ((4, true), 0), 4, 0, 0, 0. rewrite Ed, Eu. split; [exact Zd|]. split; [now exists 4|]. split; [apply K_asked; [reflexivity|apply openb_is; vm_compute; reflexivity]|]. split; [exact Dr|right]. exists ((0, true), 0), 0, (ClientRequest 0).
    split; [exists 0; split; [now apply for_wider|reflexivity]|]. split; [apply K_asked; [reflexivity|apply openb_is; vm_compute; reflexivity]|]. split; [right; auto|discriminate]. }
  split; [exact R|]. split; [exact G|]. split; [exact O|]. split; [exact Nw|]. split; [exact (newly_found_ (QARead.std px) (QARead.std px) cl2 px cl2 px So So Http3 Http3 _ R G Nw)|].
  intros X. apply (link_is E3 E3 lawful3 lawful3 _ R G) in X as [X|[(c & X)|(x & p & q & i & c & y & p' & F & _)]].
  - cbn beta in X. rewrite Ed in X. destruct Wd as (_ & _ & N & _). rewrite firstn_skipn in N. exact (N X).
  - cbn beta in X. rewrite Eu in X. destruct c; [exact (proj1 (proj2 (proj2 Wu)) X)|exact (proj1 (proj2 nil3) X)].
  - cbn beta in F. rewrite Ed in F. destruct F as (j & F & _). exact (Nd _ _ _ F).
Qed.
