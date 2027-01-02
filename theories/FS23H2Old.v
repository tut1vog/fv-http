(** * FS-VI-C, FS118 and FS119 (file FS23H2Old): the HTTP/2 of the candidate
      next to SD 2.2

    In an execution of SD 2.2 ([TRMade2.RRun]) every source and every use is
    of a request of the client.  [up2] says so in the types of [FS23H2].

    - [up_run]: what is an execution there is one here, with the same
      connection;
    - [up_viol], [up_open]: a desync in the one is a desync in the other, and
      an open end is an open end.  So the three states are the same.  Nothing
      is asked of the execution: not that the ends conform, not that no
      stream has both a request and a promise.  In particular what the
      candidate of FS-VI-A let go ([FSPush23.Clash]) is kept;
    - [own_part]: and of any execution with pushes, the wrong sources are
      those of the client's own requests, which SD 2.2 has as well, and
      those of the pushes ([Push_astray2]).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRGate TRDesync TRUnits TRUnits2 TRFreeTwo TRFreeRun TRSpots TRMade2 TRRelay TRLink TRLinks TRSides FSJoinState FSPush23 FS23H2.
From FvHttp Require FSH3Push.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.

(** ** An octet, of the typed execution itself *)
Definition Says2 (t : list hev) (p k i : nat) : Prop := exists a txt x b kd, t = a ++ HSay k (ISay Server txt x) :: b /\ kind_of x = Some (i, kd) /\ at2 (hconn a) <= p < at2 (hconn a) + len txt.
Lemma octet_says t p k : Octet2 t p k <-> exists i, Says2 t p k i.
Proof.
  split; intros (i & a & txt & x & b & kd & E & K & L); exists i.
  - apply flat_split in E as (a' & e & b' & -> & <- & X). destruct e as [src|k' e|e|q n]; cbn in X; try discriminate X. injection X as -> ->. exists a', txt, x, b', kd. rewrite flat_conn in L. auto.
  - subst t. exists (flat a), txt, x, (flat b), kd. rewrite flat_conn. split; [rewrite flat_app; reflexivity|auto].
Qed.

(** ** Every execution of SD 2.2 *)
Definition up1 (e : rev2) : hev := match e with RMake src => HMake (option_map TReq src) | RSay k e => HSay k e | ROf e => HOf e | RTake p n => HTake p (TReq n) end.
Definition up2 (t : list rev2) : list hev := map up1 t.
Lemma up_app a b : up2 (a ++ b) = up2 a ++ up2 b. Proof. apply map_app. Qed.
Lemma up_conn t : hconn (up2 t) = conn t.
Proof. induction t as [|e t IH]; [reflexivity|]. change (up2 (e :: t)) with ([up1 e] ++ up2 t). change (e :: t) with ([e] ++ t). rewrite hconn_app, conn_app, IH. destruct e; reflexivity. Qed.
Lemma up_makes t : hmakes (up2 t) = map (option_map TReq) (makes t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (up2 (e :: t)) with ([up1 e] ++ up2 t). change (e :: t) with ([e] ++ t). rewrite hmakes_app, makes_app, map_app, IH. destruct e; reflexivity. Qed.
Theorem up_run t s : RRun t s -> HRun (up2 t) s.
Proof.
  induction 1 as [|t s src R IH L|t s k e s' R IH S C L|t s e s' R IH S C|t s p n R IH Lv H B]; [constructor|..]; rewrite up_app; cbn [up2 map up1].
  - now constructor.
  - refine (HR_say _ _ _ _ _ IH S C _). now rewrite up_makes, length_map.
  - exact (HR_of _ _ _ _ IH S C).
  - apply HR_take; [exact IH|exact Lv|now rewrite up_conn|cbn; now rewrite up_conn].
Qed.
Lemma map_split {A B} (f : A -> B) l : forall a y b, map f l = a ++ y :: b -> exists a' x b', l = a' ++ x :: b' /\ map f a' = a /\ f x = y /\ map f b' = b.
Proof.
  induction l as [|x l IH]; intros a y b E; [destruct a; discriminate E|]. destruct a as [|z a]; cbn in E; injection E as E1 E; [exists [], x, l; auto|]. destruct (IH _ _ _ E) as (a' & x' & b' & -> & <- & <- & <-). exists (x :: a'), x', b'. cbn. now rewrite E1.
Qed.
Lemma up_octet t p k : Octet2 (up2 t) p k <-> Octet t p k.
Proof.
  rewrite octet_says. split; intros (i & a & txt & x & b & kd & E & K & L); exists i.
  - apply map_split in E as (a' & e & b' & -> & <- & X & <-). destruct e as [src|k' e|e|q n]; cbn in X; try discriminate X. injection X as -> ->. exists a', txt, x, b', kd. change (map up1 a') with (up2 a') in L. rewrite up_conn in L. auto.
  - subst t. exists (up2 a), txt, x, (up2 b), kd. rewrite up_conn. split; [rewrite up_app; reflexivity|auto].
Qed.
Lemma up_made t k src t0 : Made t k src t0 -> Made2 (up2 t) k (option_map TReq src) (up2 t0).
Proof. intros (b & -> & L). exists (up2 b). split; [rewrite up_app; reflexivity|now rewrite up_makes, length_map]. Qed.
Lemma up_made_back t k r h0 : Made2 (up2 t) k r h0 -> exists src t0, r = option_map TReq src /\ h0 = up2 t0 /\ Made t k src t0.
Proof.
  intros (b & E & L). apply map_split in E as (a' & e & b' & -> & <- & X & _). destruct e as [src|k' e|e|q n]; cbn in X; try discriminate X. injection X as <-. exists src, a'. split; [reflexivity|]. split; [reflexivity|]. exists b'. split; [reflexivity|].
  change (map up1 a') with (up2 a') in L. now rewrite up_makes, length_map in L.
Qed.
Lemma up_takes t p x : Takes2 (up2 t) p x <-> exists n, x = TReq n /\ Takes t p n.
Proof.
  unfold Takes2, Takes, up2. rewrite in_map_iff. split.
  - intros (e & E & I). destruct e as [src|k' e|e|q n]; cbn in E; try discriminate E. injection E as -> <-. eauto.
  - intros (n & -> & I). exists (RTake p n). auto.
Qed.
Lemma up_right t p k n : Right2 (up2 t) p k (TReq n) <-> Right t k n.
Proof.
  split.
  - intros (h0 & M & B). apply up_made_back in M as (src & t0 & E & -> & M). destruct src as [m|]; [|discriminate E]. injection E as <-. exists t0. split; [exact M|]. cbn in B. now rewrite up_conn in B.
  - intros (t0 & M & B). exists (up2 t0). split; [exact (up_made _ _ _ _ M)|]. cbn. now rewrite up_conn.
Qed.
Theorem up_astray t : Astray2 (up2 t) <-> Astray t.
Proof.
  split.
  - intros (p & x & k & T & O & N). apply up_takes in T as (n & -> & T). rewrite up_right in N. apply (up_octet t p k) in O. exists p, n, k. split; [exact T|]. split; [exact O|exact N].
  - intros (p & n & k & T & O & N). exists p, (TReq n), k. split; [apply up_takes; eauto|]. split; [now apply up_octet|]. now rewrite up_right.
Qed.
(** Unconditional. *)
Theorem up_viol t s : RRun t s -> (Desync_on (side2p (up2 t)) <-> Desync_on (side2 t)).
Proof.
  intros R. rewrite (desync2p _ _ (up_run _ _ R)), up_conn, up_astray, desync2, (desync_is _ _ R), desync_u_is. tauto.
Qed.
(** An end that is open: of the messages alone. *)
Definition Open2 (t : list hev) : Prop := Open_end (side2 (flat t)).
Lemma open2_conn t t' : hconn t = conn t' -> (Open2 t <-> Open_end (side2 t')).
Proof. intros E. unfold Open2, Open_end. cbn [side2 s_deeds]. now rewrite flat_conn, E. Qed.
Theorem up_open t : Open2 (up2 t) <-> Open_end (side2 t).
Proof. apply open2_conn, up_conn. Qed.
(** What the sides have, for an intermediary. *)
Lemma up_for t p l n : (For2 (up2 t) tt p l /\ A2 (hconn (up2 t)) (Asked l n)) <-> exists q j, n = 2 * j /\ l = (inl (fst q), snd q) /\ Made_for t tt p q /\ wire_deeds (conn t) (Asked q j).
Proof.
  split.
  - intros [(x & k & h0 & O & M & Rd & S) A]. apply up_made_back in M as (src & t0 & E & -> & M). destruct src as [j|]; [|discriminate E]. injection E as ->. cbn [Ready2 Spot2] in Rd, S. destruct (asked2_code (up2 t) _ _ A) as (y & -> & S'). rewrite up_conn in *. destruct S as (m & I & ->).
    exists ((j, true), m_a m), j. assert (y = TReq j) as -> by (refine (spot2_inj (up2 t) y (TReq j) (inl (j, true), m_a m) _ _); rewrite up_conn; [exact S'|now exists m]). split; [reflexivity|]. split; [reflexivity|]. split; [|apply asked2_is; now exists m].
    exists j, k, t0, m. split; [now apply up_octet|]. auto.
  - intros (q & j & -> & -> & (j' & k & t0 & m & O & M & B & I & ->) & A). apply asked2_is in A as (m' & I' & E). injection E as <- _. rewrite up_conn. split.
    + exists (TReq j'), k, (up2 t0). split; [now apply up_octet|]. split; [exact (up_made _ _ _ _ M)|]. cbn. rewrite !up_conn. split; [exact B|]. now exists m.
    + apply a2_is. left. exists j', m. auto.
Qed.
Lemma up_none t p : None2 (up2 t) tt p <-> Made_none t tt p.
Proof.
  split.
  - intros (k & src & h0 & O & M & Z). apply up_made_back in M as (r & t0 & -> & -> & M). exists k, r, t0. split; [now apply up_octet|]. split; [exact M|]. intros j ->. specialize (Z _ eq_refl). cbn in Z. now rewrite up_conn in Z.
  - intros (k & src & t0 & O & M & Z). exists k, (option_map TReq src), (up2 t0). split; [now apply up_octet|]. split; [exact (up_made _ _ _ _ M)|]. intros x E. destruct src as [j|]; [|discriminate E]. injection E as <-. cbn. rewrite up_conn. auto.
Qed.
Lemma up_asked t n : Is_asked (side2p (up2 t)) n <-> (exists j, n = 2 * j /\ Is_asked (side2 t) j) \/ exists q, n = 2 * q + 1 /\ Given (conn t) q.
Proof.
  unfold Is_asked. cbn [side2p side2 s_deeds]. rewrite up_conn. split.
  - intros (l & A). apply a2_is in A as [(j & m & I & _ & ->)|(q & _ & -> & G)]; [left; exists j; split; [reflexivity|]; eexists; apply asked2_is; eauto|right; now exists q].
  - intros [(j & -> & q & A)|(q & -> & G)]; [apply asked2_is in A as (m & I & _); eexists; apply a2_is; left; exists j, m; auto|eexists; apply a2_is; right; now exists q].
Qed.

(** ** And of an execution with pushes *)
(** An octet used for a promised request, or of a response that was made for
    one. *)
Definition Push_astray2 (t : list hev) : Prop := exists p n k, Takes2 t p n /\ Octet2 t p k /\ ~ Right2 t p k n /\ ((exists q, n = TPush q) \/ exists q t0, Made2 t k (Some (TPush q)) t0).
(** What SD 2.2 has: made for and used for requests of the client. *)
Definition Own_astray2 (t : list hev) : Prop := exists p n k, Takes2 t p (TReq n) /\ Octet2 t p k /\ (forall q t0, ~ Made2 t k (Some (TPush q)) t0) /\ ~ exists t0, Made2 t k (Some (TReq n)) t0 /\ Begun2 n (hconn t0).
Theorem own_part t s : HRun t s -> (Astray2 t <-> Own_astray2 t \/ Push_astray2 t).
Proof.
  intros R. split.
  - intros (p & n & k & T & O & N). destruct n as [n|q]; [|right; exists p, (TPush q), k; eauto 7]. destruct (octet2_made _ _ _ _ R O) as (src & t0 & M).
    destruct src as [[m|q]|]; [left|right; exists p, (TReq n), k; eauto 8|left]; (exists p, n, k; split; [exact T|]; split; [exact O|]; split; [intros q t1 M1; destruct (made2_one _ _ _ _ _ _ M M1) as [E _]; discriminate E|exact N]).
  - intros [(p & n & k & T & O & _ & N)|(p & n & k & T & O & N & _)]; [exists p, (TReq n), k; auto|exists p, n, k; auto].
Qed.
