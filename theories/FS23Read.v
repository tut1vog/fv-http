(** * FS-VI-C, FS121 and FS123 (file FS23Read): what a record with numbers
      alone can say of HTTP/2 with pushes

    A program may keep stream numbers, and not whether a number means the
    request that the client began on the stream or the one that a promise
    gives.  That is a record of [TRMade2.rev2], as the candidate of FS-VI-A
    takes it.  [Reading h t]: the typed execution [h] has the numbers of [t].
    [Sound_reading]: and where only one of the two requests of a number is
    there, the number is taken to mean that one.

    Of any execution [t], conforming or not:
    - [certain]: [UAstray t] ([FSPush23Use]) exactly where every reading has
      a wrong source.  Such a desync is there, whatever the numbers meant:
      among others, where a response was made for one number and is used for
      another ([other_number]);
    - [Unclear t]: an octet is used for the number that its response was made
      for, and that number has both a request of the client and a promise;
    - [unclear_is]: if [t] has no certain desync, then it is [Unclear]
      exactly where some sound reading has a wrong source.  [best_reading]:
      and then another sound reading has none.  So nothing in [t] can tell;
    - [clear_one]: where it is not [Unclear], all sound readings have the
      verdict of [t] itself: the identity can be had back from the record;
    - [conf_clear]: so it is where both ends conform;
    - [clash_unclear]: a desync that SD 2.2 has and that is not certain is
      [Unclear]: it is not lost, it is said to rest on what the numbers
      meant.

    So there are the three cases of FS123: judge by the identity that is had
    back; keep the desync; or say that the record does not settle it.  The
    last is of the record, and no fourth state of an execution: each typed
    execution has its verdict ([FS23H2.fair2p]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRGate TRDesync TRUnits TRUnits2 TRFreeTwo TRFreeRun TRSpots TRMade2 TRRelay TRLink TRLinks TRSides FSJoinState FSH2Local SKH2Push SKH2PushDuty FSPush23 FSPush23Use FS23H2 FS23H2Old.
From FvHttp Require FSH3Push HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation tx := FSH3Push.tx.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.

(** ** The numbers of a typed execution *)
Definition num (x : tx) : nat := match x with FSH3Push.TReq i => i | FSH3Push.TPush q => q end.
Definition num1 (e : hev) : rev2 := match e with HMake src => RMake (option_map num src) | HSay k e => RSay k e | HOf e => ROf e | HTake p x => RTake p (num x) end.
Definition nums (h : list hev) : list rev2 := map num1 h.
Definition Is_there (c : list iev) (x : tx) : Prop := match x with FSH3Push.TReq i => Begun2 i c | FSH3Push.TPush q => Given c q end.
Definition other (x : tx) : tx := match x with FSH3Push.TReq i => TPush i | FSH3Push.TPush q => TReq q end.
Definition Mentions (h : list hev) (x : tx) : Prop := In (HMake (Some x)) h \/ exists p, In (HTake p x) h.
Definition Reading (h : list hev) (t : list rev2) : Prop := nums h = t /\ exists s, HRun h s.
Definition Sound_reading (h : list hev) (t : list rev2) : Prop := Reading h t /\ forall x, Mentions h x -> Is_there (hconn h) x \/ ~ Is_there (hconn h) (other x).

Lemma nums_app a b : nums (a ++ b) = nums a ++ nums b. Proof. apply map_app. Qed.
Lemma nums_conn h : conn (nums h) = hconn h.
Proof. induction h as [|e h IH]; [reflexivity|]. change (nums (e :: h)) with ([num1 e] ++ nums h). change (e :: h) with ([e] ++ h). rewrite conn_app, hconn_app, IH. destruct e; reflexivity. Qed.
Lemma nums_makes h : makes (nums h) = map (option_map num) (hmakes h).
Proof. induction h as [|e h IH]; [reflexivity|]. change (nums (e :: h)) with ([num1 e] ++ nums h). change (e :: h) with ([e] ++ h). rewrite makes_app, hmakes_app, map_app, IH. destruct e; reflexivity. Qed.
Lemma nums_octet h p k : Octet (nums h) p k <-> Octet2 h p k.
Proof.
  rewrite octet_says. split; intros (i & a & txt & x & b & kd & E & K & L); exists i.
  - apply map_split in E as (a' & e & b' & -> & <- & X & <-). destruct e as [src|k' e|e|q n]; cbn in X; try discriminate X. injection X as -> ->. exists a', txt, x, b', kd. change (map num1 a') with (nums a') in L. rewrite nums_conn in L. auto.
  - subst h. exists (nums a), txt, x, (nums b), kd. rewrite nums_conn. split; [rewrite nums_app; reflexivity|auto].
Qed.
Lemma nums_made h k src h0 : Made2 h k src h0 -> Made (nums h) k (option_map num src) (nums h0).
Proof. intros (b & -> & L). exists (nums b). split; [rewrite nums_app; reflexivity|now rewrite nums_makes, length_map]. Qed.
Lemma nums_takes h p n : Takes (nums h) p n <-> exists x, n = num x /\ Takes2 h p x.
Proof.
  unfold Takes2, Takes, nums. rewrite in_map_iff. split.
  - intros (e & E & I). destruct e as [src|k' e|e|q x]; cbn in E; try discriminate E. injection E as -> <-. eauto.
  - intros (x & -> & I). exists (HTake p x). auto.
Qed.
Lemma is_there_dec c x : Is_there c x \/ ~ Is_there c x.
Proof. destruct x; [apply begun_dec|apply given_dec]. Qed.

(** ** A desync in every reading *)
Lemma right_num h p k x : Right2 h p k x -> URight (nums h) p k (num x).
Proof.
  intros (h0 & M & Rd). exists (nums h0). split; [exact (nums_made _ _ _ _ M)|]. destruct x as [j|q]; cbn in *; rewrite nums_conn; [now left|right]. rewrite nums_conn. destruct Rd as [G N]. split; [exact G|].
  intros (a & n' & b & E & Z). apply N. apply map_split in E as (a' & e & b' & -> & <- & X & _). destruct e as [src|k' e|e|p' y]; cbn in X; try discriminate X. injection X as -> _. exists a', (HTake p y), b'. split; [reflexivity|]. split; [eauto|]. change (map num1 a') with (nums a') in Z. now rewrite nums_conn in Z.
Qed.
Theorem certain_all h t : Reading h t -> UAstray t -> Astray2 h.
Proof.
  intros (<- & _) (p & n & k & T & O & N). apply nums_takes in T as (x & -> & T). exists p, x, k. split; [exact T|]. split; [now apply nums_octet|]. intros Y. exact (N (right_num _ _ _ _ Y)).
Qed.
Corollary certain_viol h t : Reading h t -> UAstray t -> Desync_on (side2p h).
Proof. intros R U. pose proof R as (_ & s & H). apply (desync2p _ _ H). right. right. exact (certain_all _ _ R U). Qed.
(** Made for one number, used for another. *)
Theorem other_number t p n m k t0 : Takes t p n -> Octet t p k -> Made t k (Some m) t0 -> m <> n -> UAstray t.
Proof. intros T O M N. exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & _). destruct (made_one _ _ _ _ _ _ M M1) as [E _]. now injection E. Qed.
Theorem no_source t p n k t0 : Takes t p n -> Octet t p k -> Made t k None t0 -> UAstray t.
Proof. intros T O M. exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & _). destruct (made_one _ _ _ _ _ _ M M1) as [E _]. discriminate E. Qed.

(** ** The reading that is best for the program *)
(** [C] is the whole connection.  A source means the request of the client
    if it was begun by then, or if nothing else has the number; a use means
    what the source of its octet does. *)
Definition Best_source (C c : list iev) (x : tx) : Prop := match x with FSH3Push.TReq i => Begun2 i c \/ ~ Given C i | FSH3Push.TPush q => ~ Begun2 q c /\ Given C q end.
Definition Best (C : list iev) (h : list hev) : Prop := (forall h0 x b, h = h0 ++ HMake (Some x) :: b -> Best_source C (hconn h0) x) /\
  forall a p x b, h = a ++ HTake p x :: b -> forall k y h0, Octet2 a p k -> Made2 a k (Some y) h0 -> num y = num x -> x = y \/ ~ Begun2 (num y) (hconn h0) /\ ~ Given C (num y).
Lemma best_make C c n : exists x, num x = n /\ Best_source C c x.
Proof. destruct (begun_dec n c) as [B|B]; [exists (TReq n); cbn; auto|]. destruct (given_dec C n) as [G|G]; [exists (TPush n)|exists (TReq n)]; cbn; auto. Qed.
Lemma best_next C h e : Best C h -> (forall x, e = HMake (Some x) -> Best_source C (hconn h) x) ->
  (forall p x, e = HTake p x -> forall k y h0, Octet2 h p k -> Made2 h k (Some y) h0 -> num y = num x -> x = y \/ ~ Begun2 (num y) (hconn h0) /\ ~ Given C (num y)) -> Best C (h ++ [e]).
Proof.
  intros [B1 B2] H1 H2. split.
  - intros h0 x b E. destruct b as [|z b _] using rev_ind; [apply app_inj_tail in E as [-> E]; now apply H1|]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. exact (B1 _ _ _ eq_refl).
  - intros a p x b E. destruct b as [|z b _] using rev_ind; [apply app_inj_tail in E as [-> E]; exact (H2 _ _ E)|]. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. exact (B2 _ _ _ _ eq_refl).
Qed.
Theorem best_exists C t s : PRun t s -> exists h, nums h = t /\ HRun h s /\ Best C h.
Proof.
  induction 1 as [|t s src R IH L|t s k e s' R IH S C0 L|t s e s' R IH S C0|t s p n R IH Lv H B].
  - exists []. split; [reflexivity|]. split; [constructor|]. split; intros a; intros; destruct a; discriminate.
  - destruct IH as (h & <- & H & B). assert (X : exists src', option_map num src' = src /\ forall x, src' = Some x -> Best_source C (hconn h) x).
    { destruct src as [n|]; [|exists None; split; [reflexivity|discriminate]]. destruct (best_make C (hconn h) n) as (x & <- & Bx). exists (Some x). split; [reflexivity|]. now intros y [= <-]. }
    destruct X as (src' & <- & Bs). exists (h ++ [HMake src']). split; [rewrite nums_app; reflexivity|]. split; [now constructor|]. apply best_next; [exact B| |discriminate]. intros x [= ->]. auto.
  - destruct IH as (h & <- & H & B). exists (h ++ [HSay k e]). split; [rewrite nums_app; reflexivity|]. split; [refine (HR_say _ _ _ _ _ H S C0 _); now rewrite nums_makes, length_map in L|]. apply best_next; [exact B|discriminate|discriminate].
  - destruct IH as (h & <- & H & B). exists (h ++ [HOf e]). split; [rewrite nums_app; reflexivity|]. split; [exact (HR_of _ _ _ _ H S C0)|]. apply best_next; [exact B|discriminate|discriminate].
  - destruct IH as (h & <- & Hr & Bs). rewrite nums_conn in *.
    assert (X : exists x, num x = n /\ Names (hconn h) x /\ forall k y h0, Octet2 h p k -> Made2 h k (Some y) h0 -> num y = num x -> x = y \/ ~ Begun2 (num y) (hconn h0) /\ ~ Given C (num y)).
    { destruct (octet_dec (flat h) p) as [(k & O)|N]; [|exists (TPush n); split; [reflexivity|]; split; [exact I|]; intros k y h0 O; destruct N; now exists k].
      destruct (octet2_made _ _ _ _ Hr O) as (src & h0 & M). assert (One : forall k' y h1, Octet2 h p k' -> Made2 h k' (Some y) h1 -> src = Some y /\ h0 = h1) by (intros k' y h1 O' M'; rewrite <- (octet2_one _ _ _ _ O O') in M'; exact (made2_one _ _ _ _ _ _ M M')).
      destruct src as [y|]; [|exists (TPush n); split; [reflexivity|]; split; [exact I|]; intros k' y h1 O' M'; destruct (One _ _ _ O' M') as [E _]; discriminate E].
      destruct (Nat.eq_dec (num y) n) as [E|E].
      - pose proof M as (b & Eh & _). pose proof (proj1 Bs _ _ _ Eh) as Bg. destruct y as [j|q]; cbn in *.
        + destruct (begun_dec j (hconn h0)) as [Bj|Bj].
          * exists (TReq j). split; [exact E|]. split; [cbn; rewrite Eh, hconn_app; now apply begun_stays|]. intros k' y' h1 O' M' _. destruct (One _ _ _ O' M') as [Q _]. injection Q as <-. now left.
          * exists (TPush n). split; [reflexivity|]. split; [exact I|]. intros k' y' h1 O' M' _. destruct (One _ _ _ O' M') as [Q <-]. injection Q as <-. right. cbn. tauto.
        + exists (TPush q). split; [exact E|]. split; [exact I|]. intros k' y' h1 O' M' _. destruct (One _ _ _ O' M') as [Q _]. injection Q as <-. now left.
      - exists (TPush n). split; [reflexivity|]. split; [exact I|]. intros k' y' h1 O' M' Q. destruct (One _ _ _ O' M') as [Q' _]. injection Q' as ->. destruct (E Q). }
    destruct X as (x & <- & Nm & Ux). exists (h ++ [HTake p x]). split; [rewrite nums_app; reflexivity|]. split; [now apply HR_take|]. apply best_next; [exact Bs|discriminate|]. intros p' x' [= <- <-]. exact Ux.
Qed.
(** An octet is of its response when it is used. *)
Lemma octet_then a b p x s k : HRun (a ++ HTake p x :: b) s -> Octet2 (a ++ HTake p x :: b) p k -> Octet2 a p k.
Proof.
  intros R O. pose proof (takes2_past _ _ _ _ _ R) as L. apply octet_says in O as (i & a' & txt & y & b' & kd & E & K & Lp). apply octet_says. exists i. symmetry in E. apply app_eq_app in E as (z & [[A B]|[A B]]).
  - subst a'. rewrite hconn_app, at2_app in Lp. lia.
  - destruct z as [|e z]; [cbn in B; injection B as B _; discriminate B|]. injection B as <- _. exists a', txt, y, z, kd. auto.
Qed.
Lemma made_then a b k src h0 e : Made2 (a ++ e :: b) k src h0 -> (exists src' h1, Made2 a k src' h1) -> Made2 a k src h0.
Proof. intros M (src' & h1 & M1). destruct (made2_one _ _ _ _ _ _ M (made2_more _ (e :: b) _ _ _ M1)) as [-> ->]. exact M1. Qed.
Lemma src_dec (src : option tx) x : src = Some x \/ src <> Some x.
Proof. destruct src as [y|]; [destruct (FSH3Push.tx_dec y x) as [->|N]; [now left|right; congruence]|right; discriminate]. Qed.
Lemma right2_dec h s p k x : HRun h s -> Octet2 h p k -> Right2 h p k x \/ ~ Right2 h p k x.
Proof.
  intros R O. destruct (octet2_made _ _ _ _ R O) as (src & h0 & M). destruct (src_dec src x) as [->|D]; [destruct (ready2_dec h p x h0) as [Y|Y]; [left; now exists h0|]|]; right; intros (h1 & M1 & Y'); destruct (made2_one _ _ _ _ _ _ M M1) as [E E']; [subst; auto|congruence].
Qed.
(** What is right by the numbers is right, and both sides mean the same. *)
Lemma best_right h s p k x : HRun h s -> Best (hconn h) h -> Takes2 h p x -> Octet2 h p k -> URight (nums h) p k (num x) -> Right2 h p k x /\ Mentions h x /\ exists h0 b, h = h0 ++ HMake (Some x) :: b /\ len (hmakes h0) = k.
Proof.
  intros R [B1 B2] T O (t0 & M & H). destruct (octet2_made _ _ _ _ R O) as (src & h0 & M0). destruct (made_one _ _ _ _ _ _ M (nums_made _ _ _ _ M0)) as [E ->]. destruct src as [y|]; [|discriminate E]. injection E as E.
  apply in_split in T as (a & b & Eh). pose proof R as Ra. rewrite Eh in Ra. pose proof O as Oa. rewrite Eh in Oa. pose proof (octet_then _ _ _ _ _ _ Ra Oa) as O1. destruct (hrun_front _ _ _ Ra) as (s0 & R0).
  pose proof M0 as Ma. rewrite Eh in Ma. apply made_then in Ma; [|exact (octet2_made _ _ _ _ R0 O1)]. rewrite !nums_conn in H. assert (Q : x = y).
  { destruct (B2 _ _ _ _ Eh _ _ _ O1 Ma (eq_sym E)) as [Q|[Q1 Q2]]; [exact Q|exfalso]. rewrite <- E in Q1, Q2. destruct H as [H|[H _]]; auto. }
  subst y. pose proof M0 as (c & Ec & Lk). pose proof (B1 _ _ _ Ec) as Bs. split; [|split; [left; rewrite Ec; apply in_elt|now exists h0, c]]. exists h0. split; [exact M0|].
  destruct x as [j|q]; cbn in *; [destruct H as [H|[G _]], Bs as [Bs|Bs]; auto; destruct (Bs G)|]. destruct Bs as [Nb G]. destruct H as [H|[_ N]]; [destruct (Nb H)|]. split; [exact G|].
  intros (a1 & e & b1 & E1 & (n & ->) & Z). apply N. exists (nums a1), (num n), (nums b1). split; [rewrite E1, nums_app; reflexivity|]. now rewrite nums_conn.
Qed.
Lemma best_astray h s : HRun h s -> Best (hconn h) h -> (Astray2 h <-> UAstray (nums h)).
Proof.
  intros R B. split; [|intros U; apply (certain_all h (nums h)); [split; [reflexivity|now exists s]|exact U]]. intros (p & x & k & T & O & N). exists p, (num x), k. split; [apply nums_takes; eauto|]. split; [now apply nums_octet|]. intros Y. exact (N (proj1 (best_right _ _ _ _ _ R B T O Y))).
Qed.
Lemma best_reading t s : PRun t s -> exists h, nums h = t /\ HRun h s /\ Best (hconn h) h.
Proof. intros R. destruct (best_exists (conn t) _ _ R) as (h & E & Rh & B). exists h. split; [exact E|]. split; [exact Rh|]. rewrite <- E, nums_conn in B. exact B. Qed.
Theorem certain t s : PRun t s -> (UAstray t <-> forall h, Reading h t -> Astray2 h).
Proof.
  intros R. split; [intros U h H; exact (certain_all _ _ H U)|]. intros H. destruct (best_reading _ _ R) as (h & <- & Rh & B). apply (best_astray _ _ Rh B). apply H. split; [reflexivity|now exists s].
Qed.
(** With what the frames show by themselves. *)
Definition Certain (t : list rev2) : Prop := Desync (wire_deeds (conn t)) \/ D_unsourced (Took2 (conn t)) (Unsent2 (conn t)) \/ UAstray t.
Theorem certain_is t s : PRun t s -> (Certain t <-> forall h, Reading h t -> Desync_on (side2p h)).
Proof.
  intros R. split.
  - intros C h (<- & s' & Rh). apply (desync2p _ _ Rh). unfold Certain in C. rewrite nums_conn in C. destruct C as [C|[C|C]]; [auto|auto|]. right. right. apply (certain_all h (nums h)); [split; [reflexivity|now exists s']|exact C].
  - intros H. destruct (best_reading _ _ R) as (h & <- & Rh & B). specialize (H h ltac:(split; [reflexivity|now exists s])). apply (desync2p _ _ Rh) in H. unfold Certain. rewrite nums_conn. destruct H as [H|[H|H]]; [auto|auto|]. right. right. now apply (best_astray _ _ Rh B).
Qed.

(** ** Where the record does not settle it *)
Definition Unclear (t : list rev2) : Prop := exists p n k t0, Takes t p n /\ Octet t p k /\ Made t k (Some n) t0 /\ Begun2 n (conn t) /\ Given (conn t) n.
Lemma num_cases x y : num x = num y -> x = y \/ y = other x.
Proof. destruct x, y; cbn; intros ->; auto. Qed.
Lemma there_num c x : Is_there c x /\ Is_there c (other x) <-> Begun2 (num x) c /\ Given c (num x).
Proof. destruct x; cbn; tauto. Qed.
Theorem sound_split h t : Sound_reading h t -> Astray2 h -> UAstray t \/ Unclear t.
Proof.
  intros [(<- & s & R) Sn] (p & x & k & T & O & N). destruct (octet2_made _ _ _ _ R O) as (src & h0 & M0). pose proof (nums_made _ _ _ _ M0) as Mn.
  assert (Tn : Takes (nums h) p (num x)) by (apply nums_takes; eauto). assert (On : Octet (nums h) p k) by now apply nums_octet.
  destruct src as [y|]; [|left; exact (no_source _ _ _ _ _ Tn On Mn)]. cbn [option_map] in Mn. destruct (Nat.eq_dec (num y) (num x)) as [E|E]; [|left; exact (other_number _ _ _ _ _ _ Tn On Mn E)].
  assert (Dx : (Is_there (hconn h) x /\ Is_there (hconn h) (other x)) \/ ~ (Is_there (hconn h) x /\ Is_there (hconn h) (other x))) by (destruct (is_there_dec (hconn h) x), (is_there_dec (hconn h) (other x)); tauto).
  destruct Dx as [Ox|Ox]; [right; exists p, (num x), k, (nums h0); rewrite nums_conn; rewrite there_num in Ox; rewrite E in Mn; tauto|left].
  exists p, (num x), k. split; [exact Tn|]. split; [exact On|]. intros (t0 & M & H). destruct (made_one _ _ _ _ _ _ M Mn) as [_ ->]. apply N. rewrite !nums_conn in H.
  assert (Mx : Mentions h x) by (right; now exists p). assert (My : Mentions h y) by (left; destruct M0 as (b & -> & _); apply in_elt).
  assert (Up : Begun2 (num x) (hconn h0) -> Begun2 (num x) (hconn h)) by (destruct M0 as (b & -> & _); rewrite hconn_app; apply begun_stays).
  assert (Tz : exists z, num z = num x /\ Is_there (hconn h) z) by (destruct H as [B|[G _]]; [exists (TReq (num x))|exists (TPush (num x))]; cbn; auto).
  assert (Hx : Is_there (hconn h) x).
  { destruct Tz as (z & Ez & Hz). destruct (num_cases x z (eq_sym Ez)) as [->| ->]; [exact Hz|]. destruct (Sn _ Mx) as [Q|Q]; [exact Q|destruct (Q Hz)]. }
  assert (Exy : x = y). { destruct (num_cases x y (eq_sym E)) as [Q| ->]; [exact Q|]. destruct (Sn _ My) as [Q|Q]; [destruct Ox; auto|]. destruct Q. destruct x; exact Hx. }
  subst y. exists h0. split; [exact M0|]. rewrite there_num in Ox. destruct x as [j|q]; cbn in *; [destruct H as [H|[H _]]; [exact H|destruct Ox; auto]|].
  destruct H as [H|[G Nb]]; [destruct Ox; auto|]. split; [exact G|]. intros (a1 & e & b1 & E1 & (n & ->) & Z). apply Nb. exists (nums a1), (num n), (nums b1). split; [rewrite E1, nums_app; reflexivity|]. now rewrite nums_conn.
Qed.
(** All sound readings agree where it is clear. *)
Corollary clear_one h t : Sound_reading h t -> ~ Unclear t -> (Astray2 h <-> UAstray t) /\ (Desync_on (side2p h) <-> Certain t).
Proof.
  intros S Cl. assert (A : Astray2 h <-> UAstray t) by (split; [intros X; destruct (sound_split _ _ S X); tauto|exact (certain_all _ _ (proj1 S))]). split; [exact A|]. destruct S as [(<- & s & R) _]. rewrite (desync2p _ _ R), A. unfold Certain. now rewrite nums_conn.
Qed.
(** The source of a response may be read otherwise, with the rest as it is. *)
Lemma run_resource a src src' b s : HRun (a ++ HMake src :: b) s -> HRun (a ++ HMake src' :: b) s.
Proof.
  assert (C : forall b, hconn (a ++ HMake src :: b) = hconn (a ++ HMake src' :: b) /\ len (hmakes (a ++ HMake src :: b)) = len (hmakes (a ++ HMake src' :: b))) by (intros c; rewrite !hconn_app, !hmakes_app, !length_app; split; reflexivity).
  revert s. induction b as [|e b IH] using rev_ind; intros s R.
  - remember (a ++ [HMake src]) as l eqn:El. destruct R; [destruct a; discriminate El|idtac..]; apply app_inj_tail in El as [-> El]; try discriminate El. now constructor.
  - destruct (C b) as [C1 C2]. rewrite app_comm_cons, app_assoc in *. remember ((a ++ HMake src :: b) ++ [e]) as l eqn:El. destruct R as [|t s src0 R L|t s k e0 s' R S Ca L|t s e0 s' R S Ca|t s p n R Lv H B]; [destruct (a ++ HMake src :: b); discriminate El|idtac..]; apply app_inj_tail in El as [-> <-].
    + constructor; auto.
    + refine (HR_say _ _ _ _ _ (IH _ R) S Ca _). now rewrite <- C2.
    + exact (HR_of _ _ _ _ (IH _ R) S Ca).
    + constructor; auto; now rewrite <- C1.
Qed.
Lemma put_in h s p x : HRun h s -> ~ D_unsourced (Took2 (hconn h)) (Unsent2 (hconn h)) -> Takes2 h p x -> exists k, Octet2 h p k.
Proof. apply takes2_put. Qed.
(** With no certain desync there is a sound reading with no desync. *)
Theorem best_sound t s : PRun t s -> ~ Certain t -> exists h, Sound_reading h t /\ HRun h s /\ Best (hconn h) h /\ ~ Desync_on (side2p h).
Proof.
  intros R N. destruct (best_reading _ _ R) as (h & <- & Rh & B). unfold Certain in N. rewrite nums_conn in N. exists h. split; [|split; [exact Rh|split; [exact B|rewrite (desync2p _ _ Rh), (best_astray _ _ Rh B); exact N]]].
  split; [split; [reflexivity|now exists s]|]. assert (Src : forall x, In (HMake (Some x)) h -> Is_there (hconn h) x \/ ~ Is_there (hconn h) (other x)).
  { intros x I. apply in_split in I as (h0 & b & E). pose proof (proj1 B _ _ _ E) as Bs. destruct x as [j|q]; cbn in *; [destruct Bs as [Bs|Bs]; [left; rewrite E, hconn_app; now apply begun_stays|now right]|left; tauto]. }
  intros x [I|(p & T)]; [auto|]. destruct (takes2_put _ _ _ _ Rh ltac:(tauto) T) as (k & O). assert (Y : URight (nums h) p k (num x)).
  { destruct (octet2_made _ _ _ _ Rh O) as (src & h0 & M0). pose proof (nums_made _ _ _ _ M0) as Mn. assert (D : URight (nums h) p k (num x) \/ ~ URight (nums h) p k (num x)).
    { assert (Nr : (forall t0, Made (nums h) k (Some (num x)) t0 -> False) -> URight (nums h) p k (num x) \/ ~ URight (nums h) p k (num x)) by (intros Q; right; intros (t0 & M & _); exact (Q _ M)).
      destruct src as [y|]; [|apply Nr; intros t0 M; destruct (made_one _ _ _ _ _ _ M Mn) as [E _]; discriminate E]. destruct (Nat.eq_dec (num y) (num x)) as [E|E]; [|apply Nr; intros t0 M; destruct (made_one _ _ _ _ _ _ M Mn) as [E' _]; injection E' as E'; congruence].
      cbn in Mn. rewrite E in Mn. destruct (begun_dec (num x) (conn (nums h0))) as [Bg|Bg]; [left; exists (nums h0); auto|]. destruct (given_dec (conn (nums h)) (num x)) as [G|G]; [|right; intros (t0 & M & [Q|[Q _]]); destruct (made_one _ _ _ _ _ _ M Mn) as [_ ->]; auto].
      destruct (late2_dec h p (num x)) as [L|L].
      - right. intros (t0 & M & [Q|[_ Q]]); destruct (made_one _ _ _ _ _ _ M Mn) as [_ ->]; [auto|]. apply Q. destruct L as (a & e & b & E1 & (n & ->) & Z). exists (nums a), (num n), (nums b). split; [rewrite E1, nums_app; reflexivity|now rewrite nums_conn].
      - left. exists (nums h0). split; [exact Mn|]. right. split; [exact G|]. intros (a & n' & b & E1 & Z). apply L. apply map_split in E1 as (a' & e & b' & -> & <- & X & _). destruct e as [src|k' e|e|p' z]; cbn in X; try discriminate X. injection X as -> _. exists a', (HTake p z), b'. split; [reflexivity|]. split; [eauto|].
        change (map num1 a') with (nums a') in Z. now rewrite nums_conn in Z. }
    destruct D as [D|D]; [exact D|]. destruct N. right. right. exists p, (num x), k. split; [apply nums_takes; eauto|]. split; [now apply nums_octet|exact D]. }
  destruct (best_right _ _ _ _ _ Rh B T O Y) as (_ & _ & h0 & b & E & _). apply Src. rewrite E. apply in_elt.
Qed.
Theorem unclear_is t s : PRun t s -> ~ Certain t -> (Unclear t <-> exists h, Sound_reading h t /\ Desync_on (side2p h)).
Proof.
  intros R N. split.
  - intros (p & n & k & t0 & T & O & M & Bn & Gn). destruct (best_sound _ _ R N) as (h & S & Rh & B & Nd). pose proof S as [(<- & _) Sn]. rewrite nums_conn in *. apply nums_takes in T as (x & -> & T). apply nums_octet in O.
    assert (Y : Right2 h p k x). { destruct (octet2_made _ _ _ _ Rh O) as (src & h0 & M0). destruct (missing2_dec h p x h0) as [Z|Z].
      - destruct Nd. apply (desync2p _ _ Rh). right. right. exists p, x, k. split; [exact T|]. split; [exact O|]. intros (h1 & M1 & Rd). destruct (made2_one _ _ _ _ _ _ M0 M1) as [_ <-]. exact (ready2_missing _ _ _ _ Rd Z).
      - destruct (src_dec src x) as [->|D]; [exists h0; split; [exact M0|]; exact (used2_ready _ _ Rh _ _ _ _ T Z)|]. destruct Nd. apply (desync2p _ _ Rh). right. right. exists p, x, k. split; [exact T|]. split; [exact O|]. intros (h1 & M1 & _). destruct (made2_one _ _ _ _ _ _ M0 M1) as [E _]. exact (D E). }
    destruct Y as (h0 & M0 & _). pose proof M0 as (b & E & Lk). set (h' := h0 ++ HMake (Some (other x)) :: b).
    assert (Ec : hconn h' = hconn h) by (rewrite E; unfold h'; rewrite !hconn_app; reflexivity). assert (Rh' : HRun h' s) by (pose proof Rh as Q; rewrite E in Q; exact (run_resource _ _ _ _ _ Q)).
    assert (En : nums h' = nums h) by (rewrite E; unfold h'; rewrite !nums_app; f_equal; cbn; f_equal; f_equal; destruct x; reflexivity).
    assert (T' : Takes2 h' p x) by (unfold Takes2, h' in *; rewrite E in T; apply in_app_or in T as [T|[T|T]]; [apply in_or_app; now left|discriminate T|apply in_or_app; right; now right]).
    assert (O' : Octet2 h' p k) by (apply nums_octet; rewrite En; now apply nums_octet).
    exists h'. split.
    + split; [split; [exact En|now exists s]|]. rewrite Ec. intros z Mz. assert (Q : z = other x \/ Mentions h z).
      { destruct Mz as [I|(q & I)]; (apply in_app_or in I as [I|[I|I]]; [right|try (injection I as <-; now left); discriminate I|right]); first [left; rewrite E; apply in_or_app; cbn; tauto|right; exists q; rewrite E; apply in_or_app; cbn; tauto]. }
      destruct Q as [->|Q]; [left|exact (Sn _ Q)]. exact (proj2 (proj2 (there_num _ _) (conj Bn Gn))).
    + apply (desync2p _ _ Rh'). right. right. exists p, x, k. split; [exact T'|]. split; [exact O'|]. intros (h1 & M1 & _). assert (M2 : Made2 h' k (Some (other x)) h0) by (exists b; auto). destruct (made2_one _ _ _ _ _ _ M1 M2) as [Q _]. destruct x; discriminate Q.
  - intros (h & S & D). pose proof S as [(<- & s' & Rh) _]. apply (desync2p _ _ Rh) in D. unfold Certain in N. rewrite nums_conn in N. destruct D as [D|[D|D]]; [tauto|tauto|]. destruct (sound_split _ _ S D); tauto.
Qed.

(** ** Where it is clear *)
Theorem distinct_clear t : Distinct (conn t) -> ~ Unclear t.
Proof. intros [D _] (p & n & k & t0 & _ & _ & _ & B & G). exact (D _ G B). Qed.
Corollary conf_clear (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z) t : PConf v r pol limit (conn t) -> ~ Unclear t.
Proof. intros C. apply distinct_clear. exact (conf_distinct _ _ _ _ _ C). Qed.
(** What SD 2.2 finds besides. *)
Theorem clash_unclear t s : RRun t s -> Desync_on (side2 t) -> Certain t \/ Unclear t.
Proof.
  intros R D. rewrite desync2, (desync_is _ _ R), desync_u_is in D. unfold Certain. destruct D as [[D|D]|(p & n & k & T & O & N)]; [auto|auto|].
  destruct (octet_made _ _ _ _ R O) as (src & t0 & M). destruct src as [m|]; [|left; right; right; exact (no_source _ _ _ _ _ T O M)]. destruct (Nat.eq_dec m n) as [->|E]; [|left; right; right; exact (other_number _ _ _ _ _ _ T O M E)].
  destruct (given_dec (conn t) n) as [G|G]; [right; exists p, n, k, t0; repeat (split; [assumption|]); split; [exact (takes_begun _ _ _ _ R T)|exact G]|]. left. right. right. exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t1 & M1 & [B|[Q _]]); [apply N; now exists t1|exact (G Q)].
Qed.

(** ** The candidate of FS-VI-A, and this one *)
(** By the numbers: what the time of sending finds besides is an octet that
    was sent before the promise and used after it. *)
Theorem send_gap t s : PRun t s -> (PAstray false t <-> UAstray t \/ exists p n k, Takes t p n /\ Octet t p k /\ URight t p k n /\ ~ At_sending t p k n).
Proof.
  intros R. split.
  - intros (p & n & k & T & O & N). destruct (best_reading _ _ R) as (h & E & Rh & B). assert (T' := T). assert (O' := O). rewrite <- E in T', O'. apply nums_takes in T' as (x & Ex & T'). apply nums_octet in O'. destruct (right2_dec _ _ _ _ x Rh O') as [Y|Y].
    + right. exists p, n, k. split; [exact T|]. split; [exact O|]. split; [rewrite Ex, <- E; exact (right_num _ _ _ _ Y)|]. intros A. exact (N (proj2 (at_sending _ _ _ _ _ R O) A)).
    + left. exists p, n, k. split; [exact T|]. split; [exact O|]. intros Q. apply Y. rewrite Ex, <- E in Q. exact (proj1 (best_right _ _ _ _ _ Rh B T' O' Q)).
  - intros [U|(p & n & k & T & O & _ & N)]; [exact (astray_use2 _ _ R U)|]. exists p, n, k. split; [exact T|]. split; [exact O|]. intros Y. exact (N (proj1 (at_sending _ _ _ _ _ R O) Y)).
Qed.
Corollary use_less t s : PRun t s -> Certain t -> Viol23 t.
Proof. intros R [D|[D|U]]; unfold Viol23; rewrite (push_desync false _ _ R), desync_u_is; [auto|auto|right; exact (astray_use2 _ _ R U)]. Qed.
