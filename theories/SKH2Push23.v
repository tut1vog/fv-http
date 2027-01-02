(** * SK-Q7-E1-C: server push over HTTP/2, in the interface of SD 2.3

    [SKH2PushDuty] and [SKH2PushServe] have their results in facts of their
    own ([SKH2PushDuty.PFacts]): a request is a stream number, and a promise
    counts from when the octet is sent.  Here they are of the executions of
    SD 2.3 ([FS23H2.HRun]), where a request of the client and a promised one
    are of two kinds and a promise counts from when the octet is used
    (RUse), and the conclusion is [FS23Trust.Trusted_of].
    SD 2.3 is as released in be305b9.

    The conditions.  [lane i] is the request that stream [i] carries:
    - [By_lane2], the client: what came on stream [i] is used for [lane i];
    - [Serves2], the server: a response to a request of the client is made
      once something of it has been read ([Makes_begun]), and a frame on
      stream [i] is of a response made for [lane i] ([Puts_own]).  Of when a
      pushed response is made nothing is asked.  [serves2_step]: checked act
      by act.

    The guarantee:
    - [use23_exactly], [timing23_exactly], [used23]: where a desync is;
    - [trusted23], [untimed23]: every prefix is [Trusted_of];
    - what that says of a pushed response that is used is
      [FS23Trust.trusted_means2]: its promise was said before the use, with
      its fields, and with no others.

    Next to the candidate (SK-Q7-F23):
    - [conf_there], [conf_back], [full_there], [full_back]: conforming
      executions of the one are those of the other, with the message rules
      and without; [nums_lift], [lift_nums]: and back again;
    - [nums_keeps], [viol_there], [viol_same], [serves_there]: sources,
      uses, duties and verdicts;
    - [late_less], [late_same]: a desync by the time of use is one by the
      time of sending, and the other way round where the client uses by the
      stream.  [SKH2Push23Ex.gap23] is where they differ.

    Servers: [viewh], [hseen_there]: what a server sees is as it was;
    [servers23_exact], [served23], [servers23_safe], and with every rule
    [full_servers23], [full_served23].
    Records: [every_use23], [full_every_use23], [heeds_free].
    No push: [old_again23].  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import FSEarly Bytes Spec HFH2Push HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRDesync TRUnits TRGate TRFreeTwo TRFreeRun TRTurn2 TRUnits2 TRMade2 TRRelay TRSides TRTalk FSH2Local FSH2Conf FSH2Msg FSH2Seen FSH2Push SKH2Push SKH2PushDuty SKH2PushServe FSPush23 FS23H2 FS23H2Old FS23Read FS23Fields FS23Nine FS23Trust.
From FvHttp Require FSJoinState FSPush23Use FSH2Use HFHpack HFH2Frames HFH2Fields HFXH2Into SKH2Duty SKH2Bind FSH3Push HFServerConn HFClientConn.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation ownt := FSH2Local.own.
Local Abbreviation conn := TRMade2.conn.
Local Abbreviation own_id := HFH2State.owner.
Local Abbreviation tx := FSH3Push.tx.
Local Abbreviation TReq := FSH3Push.TReq.
Local Abbreviation TPush := FSH3Push.TPush.
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).

(** ** The request that a stream carries *)
Definition lane (i : nat) : tx := match own_id i with Client => TReq i | Server => TPush i end.
Lemma num_lane i : num (lane i) = i.
Proof. unfold lane. now destruct (own_id i). Qed.
Lemma lane_inj i j : lane i = lane j -> i = j.
Proof. intros E. now rewrite <- (num_lane i), E, num_lane. Qed.
Definition By_lane2 (h : list hev) : Prop := forall p x, Takes2 h p x -> exists i, x = lane i /\ Held (took2 (hconn h) false) false i p.
Definition Makes_begun (h : list hev) : Prop := forall h0 j h1, h = h0 ++ HMake (Some (TReq j)) :: h1 -> had2 (hconn h0) j <> [].
Definition Puts_own (h : list hev) : Prop := forall a k txt x b i kd, h = a ++ HSay k (ISay Server txt x) :: b -> txt <> [] -> kind_of x = Some (i, kd) -> nth_error (hmakes a) k = Some (Some (lane i)).
Definition Serves2 (h : list hev) : Prop := Makes_begun h /\ Puts_own h.
Definition step2_ok (h : list hev) (e : hev) : Prop := match e with
  | HMake (Some (FSH3Push.TReq j)) => had2 (hconn h) j <> []
  | HSay k (ISay Server (_ :: _) x) => match kind_of x with Some (i, _) => nth_error (hmakes h) k = Some (Some (lane i)) | None => True end
  | _ => True end.
Theorem serves2_step h e : Serves2 (h ++ [e]) <-> Serves2 h /\ step2_ok h e.
Proof.
  split.
  - intros [M S]. split; [split|].
    + intros h0 j h1 ->. apply (M h0 j (h1 ++ [e])). now rewrite <- app_assoc.
    + intros a k txt x b i kd ->. apply (S a k txt x (b ++ [e])). now rewrite <- app_assoc.
    + destruct e as [[[j|q]|]|k [[] [|y txt] x|w m|w m|w tx x kp|w y|w|w z|w]|e|p n]; cbn [step2_ok]; auto; [exact (M h j [] eq_refl)|].
      destruct (kind_of x) as [[i kd]|] eqn:K; [|exact I]. exact (S h k _ x [] i kd eq_refl ltac:(discriminate) K).
  - intros [[M S] O]. split.
    + intros h0 j h1 E. apply SKH2Bind.snoc_split in E as [(_ & <- & ->)|(h1' & _ & E)]; [exact O|exact (M _ _ _ E)].
    + intros a k txt x b i kd E N K. apply SKH2Bind.snoc_split in E as [(_ & <- & ->)|(b' & _ & E)]; [|exact (S _ _ _ _ _ _ _ E N K)]. destruct txt as [|y txt]; [now destruct N|]. cbn [step2_ok] in O. now rewrite K in O.
Qed.
Lemma serves2_front x y : Serves2 (x ++ y) -> Serves2 x.
Proof. induction y as [|e y IH] using rev_ind; intros S; [now rewrite app_nil_r in S|]. rewrite app_assoc in S. apply serves2_step in S as [S _]. exact (IH S). Qed.
Lemma made2_there h k src : nth_error (hmakes h) k = Some src -> exists h0, Made2 h k src h0.
Proof.
  intros E. assert (F : nth_error (makes (flat h)) k = Some (option_map code2 src)) by (rewrite flat_makes, nth_error_map, E; reflexivity). apply made_there in F as (m0 & F).
  apply made2_back in F as (src' & h0 & _ & _ & M). pose proof M as (b & Eh & L). rewrite Eh, hmakes_app, nth_error_app2, <- L, Nat.sub_diag in E by lia. injection E as <-. now exists h0.
Qed.
Lemma made2_nth h k src h0 : Made2 h k src h0 -> nth_error (hmakes h) k = Some src.
Proof. intros (b & -> & L). rewrite hmakes_app, nth_error_app2, <- L, Nat.sub_diag by lia. reflexivity. Qed.
(** What a response was made for, by the stream that an octet of it is on. *)
Lemma puts_source h p k i src h0 : Puts_own h -> Says2 h p k i -> Made2 h k src h0 -> src = Some (lane i).
Proof.
  intros S (a & txt & x & b & kd & E & K & L) M. assert (N : txt <> []) by (intros ->; cbn in L; lia). pose proof (S _ _ _ _ _ _ _ E N K) as Q. apply made2_nth in M. rewrite E, hmakes_app, nth_error_app1 in M by (apply nth_error_Some; congruence). congruence.
Qed.

Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PCo := (PConf v r pol limit).
Definition HConf (h : list hev) : Prop := (exists s, HRun h s) /\ PCo (hconn h).
Lemma hconf_front x y : HConf (x ++ y) -> HConf x.
Proof. intros ((s & R) & C). split; [exact (hrun_front _ _ _ R)|]. rewrite hconn_app in C. exact (pconf_front _ _ _ _ _ _ C). Qed.
Lemma begun_own c j : PCo c -> Begun2 j c -> own_id j = Client.
Proof. intros C B. destruct (own_id j) eqn:O; [reflexivity|]. destruct (no_ask _ _ _ _ _ _ C O B). Qed.
Lemma told_own c q : PCo c -> Told q c -> own_id q = Server.
Proof. intros C T. exact (promised_own _ _ _ _ _ _ C (told_promised _ _ _ _ _ _ C T)). Qed.
Lemma says2_flat h p k i : Says2 h p k i -> Spoken (flat h) p k i.
Proof. intros (a & txt & x & b & kd & -> & K & L). exists (flat a), txt, x, (flat b), kd. rewrite flat_conn. split; [rewrite flat_app; reflexivity|auto]. Qed.
Lemma says2_lane h p k i j : HConf h -> Says2 h p k i -> Held (took2 (hconn h) false) false j p -> j = i.
Proof.
  intros ((s & R) & C) S H. rewrite <- flat_conn in H. refine (filed_same _ _ _ _ _ _ (flat_run _ _ R) _ (says2_flat _ _ _ _ S) H). rewrite flat_conn. exact (pconf_consistent _ _ _ _ _ C Client).
Qed.
(** An octet on a stream of the server comes after the promise of it. *)
Lemma pushed_after h p k i : HConf h -> Says2 h p k i -> own_id i = Server -> Soon_enough (hconn h) p i.
Proof.
  intros (_ & C) (a & txt & x & b & kd & E & K & L) O. rewrite E, hconn_app in C |- *. change (hconn (HSay k (ISay Server txt x) :: b)) with (ISay Server txt x :: hconn b) in *.
  pose proof (said_by_owner _ _ _ _ _ _ _ _ _ _ C K) as Q. rewrite O in Q. destruct Q as (i' & Q). destruct (promised_at _ _ _ _ _ _ _ (pconf_front _ _ _ _ _ _ C) Q) as (a0 & z & P). exists i', a0, z. split; [now apply promise_stays|]. pose proof (promise_past _ _ _ _ _ P). lia.
Qed.
Lemma soon_ready h s p i n : HRun h s -> Soon_enough (hconn h) p i -> Takes2 h p n -> Given (hconn h) i /\ ~ Late2 h p i.
Proof.
  intros R (i' & a0 & z & P & L) T. split; [now exists i', a0, z|]. intros (a & e & b & E & (m & ->) & N). apply N. rewrite E in R. pose proof (takes2_past _ _ _ _ _ R) as W.
  rewrite E, hconn_app in P. apply promise_new_at in P as [P|P]; [now exists i', a0, z|lia].
Qed.
(** So a use of it does too, whatever it is used for. *)
Lemma pushed_ready h p k i n : HConf h -> Says2 h p k i -> own_id i = Server -> Takes2 h p n -> Given (hconn h) i /\ ~ Late2 h p i.
Proof.
  intros C S O T. pose proof C as ((s & R) & _). exact (soon_ready _ _ _ _ _ R (pushed_after _ _ _ _ C S O) T).
Qed.
(** What the client has, it has of one stream. *)
Lemma held_says h i p : HConf h -> Held (took2 (hconn h) false) false i p -> exists k, Says2 h p k i.
Proof.
  intros C H. pose proof C as ((s & R) & C'). destruct (octet_dec (flat h) p) as [(k & O)|N].
  - apply octet_says in O as (j & S). rewrite (says2_lane _ _ _ _ _ C S H). eauto.
  - assert (Co : forall who, Consistent who (conn (flat h))) by (rewrite flat_conn; exact (pconf_consistent _ _ _ _ _ C')). pose proof (same_quiet (flat h) Co) as Q. rewrite flat_conn, desync_u_is in Q. destruct (put2 _ _ p R ltac:(tauto) (ex_intro _ i H)) as (k & O). destruct N. now exists k.
Qed.
Lemma held_lane h i j p : HConf h -> Held (took2 (hconn h) false) false i p -> Held (took2 (hconn h) false) false j p -> i = j.
Proof. intros C H H'. destruct (held_says _ _ _ C H) as (k & S). symmetry. exact (says2_lane _ _ _ _ _ C S H'). Qed.
Lemma lane2_front x y : HConf (x ++ y) -> By_lane2 (x ++ y) -> By_lane2 x.
Proof.
  intros C F p n T. destruct (hconf_front _ _ C) as ((s & R) & _). destruct (takes2_at _ _ _ _ R T) as (a & b & E & (j & H) & _). assert (Hx : Held (took2 (hconn x) false) false j p) by (rewrite E, hconn_app; now apply held_more).
  destruct (F p n) as (i & -> & Hi); [apply in_or_app; now left|]. exists i. split; [reflexivity|]. rewrite (held_lane _ _ j _ C Hi); [exact Hx|]. rewrite hconn_app. now apply held_more.
Qed.
Lemma quiet23 h : HConf h -> (Desync_on (side2p h) <-> Astray2 h) /\ ~ Open2 h.
Proof.
  intros ((s & R) & C). assert (Co : forall who, Consistent who (conn (flat h))) by (rewrite flat_conn; exact (pconf_consistent _ _ _ _ _ C)). split; [|exact (FSJoinState.same_closed2 _ Co)].
  pose proof (same_quiet (flat h) Co) as Q. rewrite flat_conn, desync_u_is in Q. rewrite (desync2p _ _ R). tauto.
Qed.

(** ** Where the desync is *)
Definition Use2_ok (h : list hev) (p : nat) (x : tx) : Prop := forall k src h0, Octet2 h p k -> Made2 h k src h0 -> src = Some x /\ match x with FSH3Push.TReq j => Begun2 j (hconn h0) | FSH3Push.TPush _ => True end.
Theorem use23_exactly h : HConf h -> By_lane2 h -> (Desync_on (side2p h) <-> exists p x, Takes2 h p x /\ ~ Use2_ok h p x).
Proof.
  intros C F. rewrite (proj1 (quiet23 _ C)). pose proof C as ((s & R) & _). split.
  - intros (p & x & k & T & O & N). exists p, x. split; [exact T|]. intros U. apply N. destruct (octet2_made _ _ _ _ R O) as (src & h0 & M). destruct (U _ _ _ O M) as [-> B]. exists h0. split; [exact M|].
    destruct x as [j|q]; [exact B|]. destruct (F _ _ T) as (i & E & H). assert (W : own_id i = Server /\ i = q) by (unfold lane in E; destruct (own_id i); [discriminate E|now injection E]). destruct W as [W ->].
    apply octet_says in O as (i & S). pose proof (says2_lane _ _ _ _ _ C S H) as ->. exact (pushed_ready _ _ _ _ _ C S W T).
  - intros (p & x & T & N). destruct (octet_dec (flat h) p) as [(k & O)|No]; [|destruct N; intros k src h0 O; destruct No; now exists k]. exists p, x, k. split; [exact T|]. split; [exact O|]. intros (h0 & M & Rd). apply N. intros k' src h1 O' M'.
    rewrite <- (octet2_one _ _ _ _ O O') in M'. destruct (made2_one _ _ _ _ _ _ M M') as [<- <-]. split; [reflexivity|]. destruct x; [exact Rd|exact I].
Qed.
(** With the server putting its own on each stream, only the time of a
    response to a request of the client is left. *)
Theorem timing23_exactly h : HConf h -> By_lane2 h -> Puts_own h ->
  (Desync_on (side2p h) <-> exists p n k h0, Takes2 h p (TReq n) /\ Octet2 h p k /\ Made2 h k (Some (TReq n)) h0 /\ ~ Begun2 n (hconn h0)).
Proof.
  intros C F S. rewrite (proj1 (quiet23 _ C)). pose proof C as ((s & R) & _). split.
  - intros (p & x & k & T & O & N). destruct (octet2_made _ _ _ _ R O) as (src & h0 & M). pose proof O as O'. apply octet_says in O' as (i & Sy). destruct (F _ _ T) as (j & -> & H). pose proof (says2_lane _ _ _ _ _ C Sy H) as ->. pose proof (puts_source _ _ _ _ _ _ S Sy M) as ->.
    destruct (own_id i) eqn:W; unfold lane in *; rewrite W in *.
    + exists p, i, k, h0. repeat (split; [assumption|]). intros B. apply N. now exists h0.
    + destruct N. exists h0. split; [exact M|]. exact (pushed_ready _ _ _ _ _ C Sy W T).
  - intros (p & n & k & h0 & T & O & M & B). exists p, (TReq n), k. split; [exact T|]. split; [exact O|]. intros (h1 & M1 & Rd). destruct (made2_one _ _ _ _ _ _ M M1) as [_ <-]. exact (B Rd).
Qed.

(** ** The guarantee *)
Lemma right23 h rl cc sc : HConf h -> ~ Desync_on (side2p h) -> forall x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof.
  intros C N x y ->. pose proof (hconf_front _ _ C) as Cx. apply (conf_trusted2 _ _ _ v r pol limit _ (proj2 Cx)). split.
  - intros D. apply N. destruct C as ((s & R) & _). exact (stays2p _ _ _ R D).
  - exact (proj2 (quiet23 _ Cx)).
Qed.
Theorem no_viol23 h : HConf h -> By_lane2 h -> Serves2 h -> ~ Desync_on (side2p h).
Proof.
  intros C F [M S] D. apply (timing23_exactly _ C F S) in D as (p & n & k & h0 & _ & _ & (b & E & _) & B). apply B. specialize (M _ _ _ E). destruct C as (_ & C). rewrite E, hconn_app in C. exact (had_begun_p _ _ _ _ _ _ _ C M).
Qed.
Theorem trusted23 h : HConf h -> By_lane2 h -> Serves2 h -> forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof. intros C F S rl cc sc. exact (right23 _ _ _ _ C (no_viol23 _ C F S)). Qed.
(** Where only pushed responses are used, no condition on time is left. *)
Theorem untimed23 h : HConf h -> By_lane2 h -> Puts_own h -> (forall p n, ~ Takes2 h p (TReq n)) -> forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof. intros C F S N rl cc sc. apply (right23 _ _ _ _ C). intros D. apply (timing23_exactly _ C F S) in D as (p & n & _ & _ & T & _). exact (N _ _ T). Qed.
(** By the use alone. *)
Theorem used23 h : HConf h -> By_lane2 h -> (forall p x, Takes2 h p x -> Use2_ok h p x) -> forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof. intros C F U rl cc sc. apply (right23 _ _ _ _ C). intros D. apply (use23_exactly _ C F) in D as (p & x & T & N). exact (N (U _ _ T)). Qed.
End Conform.

(** ** Next to the candidate of SK-Q7-E1 *)
Definition lift1 (e : rev2) : hev := match e with RMake src => HMake (option_map lane src) | RSay k e => HSay k e | ROf e => HOf e | RTake p n => HTake p (lane n) end.
Definition lift (t : list rev2) : list hev := map lift1 t.
Lemma lift_app a b : lift (a ++ b) = lift a ++ lift b. Proof. apply map_app. Qed.
Theorem nums_lift t : nums (lift t) = t.
Proof. induction t as [|e t IH]; [reflexivity|]. cbn [lift map nums]. fold (lift t). fold (nums (lift t)). rewrite IH. f_equal. destruct e as [[j|]|k e|e|p n]; cbn; now rewrite ?num_lane. Qed.
Lemma lift_conn t : hconn (lift t) = conn t. Proof. now rewrite <- nums_conn, nums_lift. Qed.
Lemma lift_makes t : hmakes (lift t) = map (option_map lane) (makes t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (lift (e :: t)) with ([lift1 e] ++ lift t). change (e :: t) with ([e] ++ t). rewrite hmakes_app, makes_app, map_app, IH. destruct e; reflexivity. Qed.
(** Each source is of a request that its stream can carry. *)
Definition Kinds (h : list hev) : Prop := forall x, In (Some x) (hmakes h) -> x = lane (num x).
Theorem lift_nums h : Kinds h -> (forall p x, Takes2 h p x -> x = lane (num x)) -> lift (nums h) = h.
Proof.
  intros K T. unfold lift, nums. rewrite map_map. rewrite <- (map_id h) at 2. apply map_ext_in. intros e I. destruct e as [[x|]|k e|e|p x]; cbn; try reflexivity; f_equal; [f_equal; symmetry; apply K; unfold hmakes; apply in_flat_map; exists (HMake (Some x)); split; [exact I|now left]|symmetry; exact (T _ _ I)].
Qed.
Lemma kinds_lift t : Kinds (lift t).
Proof. intros x I. rewrite lift_makes in I. apply in_map_iff in I as ([j|] & E & _); [|discriminate E]. injection E as <-. now rewrite num_lane. Qed.
Lemma lane2_num h : By_lane2 h -> forall p x, Takes2 h p x -> x = lane (num x).
Proof. intros F p x T. destruct (F _ _ T) as (i & -> & _). now rewrite num_lane. Qed.
Lemma lift_takes t p x : Takes2 (lift t) p x <-> exists n, x = lane n /\ Takes t p n.
Proof.
  unfold Takes2, Takes, lift. rewrite in_map_iff. split; [intros (e & E & I); destruct e as [src|k e|e|q n]; cbn in E; try discriminate E; injection E as -> <-; eauto|intros (n & -> & I); exists (RTake p n); auto].
Qed.
Lemma lift_lane t : By_filing t -> By_lane2 (lift t).
Proof. intros F p x T. apply lift_takes in T as (n & -> & T). exists n. split; [reflexivity|]. rewrite lift_conn. exact (F _ _ T). Qed.
Lemma lane_filing h : By_lane2 h -> By_filing (nums h).
Proof. intros F p n T. apply nums_takes in T as (x & -> & T). destruct (F _ _ T) as (i & -> & H). now rewrite num_lane, nums_conn. Qed.

Section Same.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PCo := (PConf v r pol limit).
Local Abbreviation HC := (HConf v r pol limit).
Local Abbreviation PC := (PConf21 v r pol limit).
(** *** The executions *)
Lemma lift_run t s : PRun t s -> PCo (conn t) -> HRun (lift t) s.
Proof.
  induction 1 as [|t s src R IH L|t s k e s' R IH S C0 L|t s e s' R IH S C0|t s p n R IH Lv H B]; intros C; [constructor|..]; rewrite conn_app in C; specialize (IH (pconf_front _ _ _ _ _ _ C)); rewrite lift_app; cbn [lift map lift1].
  - now constructor.
  - refine (HR_say _ _ _ _ _ IH S C0 _). now rewrite lift_makes, length_map.
  - exact (HR_of _ _ _ _ IH S C0).
  - apply HR_take; [exact IH|exact Lv|now rewrite lift_conn|]. rewrite lift_conn. apply pconf_front in C. destruct (own_id n) eqn:O; unfold lane; rewrite O; [|exact I]. destruct B as [B|B]; [exact B|]. pose proof (told_own _ _ _ _ _ _ C B). congruence.
Qed.
Theorem conf_back t : PC t -> HC (lift t).
Proof. intros ((s & R) & C). split; [exists s; exact (lift_run _ _ R C)|now rewrite lift_conn]. Qed.
Lemma nums_run h s : HRun h s -> PCo (hconn h) -> By_lane2 h -> PRun (nums h) s.
Proof.
  intros R. induction R as [|h s src R IH L|h s k e s' R IH S C0 L|h s e s' R IH S C0|h s p x R IH Lv H B]; intros C F; [constructor|..].
  all: match goal with |- PRun (nums (?a ++ [?e])) _ => assert (W : HC (a ++ [e])) by (split; [eexists; econstructor; eauto|exact C]); pose proof (lane2_front _ _ _ _ _ _ W F) as F0 end; pose proof (hconf_front _ _ _ _ _ _ W) as W0; specialize (IH (proj2 W0) F0); rewrite nums_app; cbn [nums map num1].
  - now constructor.
  - refine (PR_say _ _ _ _ _ IH S C0 _). now rewrite nums_makes, length_map.
  - exact (PR_of _ _ _ _ IH S C0).
  - destruct (F p x) as (i & -> & Hi); [apply in_or_app; right; now left|]. rewrite hconn_app in Hi. cbn [hconn flat_map app] in Hi. rewrite app_nil_r in Hi. rewrite num_lane. apply PR_take; [exact IH|exact Lv|rewrite nums_conn; now exists i|]. rewrite nums_conn. exact (held_request _ _ _ _ _ _ _ (proj2 W0) Hi).
Qed.
Theorem conf_there h : HC h -> By_lane2 h -> PC (nums h).
Proof. intros ((s & R) & C) F. split; [exists s; exact (nums_run _ _ R C F)|now rewrite nums_conn]. Qed.

(** *** The facts *)
Theorem nums_keeps h : conn (nums h) = hconn h /\ makes (nums h) = map (option_map num) (hmakes h) /\ (forall p k, Octet (nums h) p k <-> Octet2 h p k) /\
  (forall p n, Takes (nums h) p n <-> exists x, n = num x /\ Takes2 h p x) /\ forall x y, h = x ++ y -> nums h = nums x ++ nums y.
Proof. split; [apply nums_conn|]. split; [apply nums_makes|]. split; [intros; apply nums_octet|]. split; [intros; apply nums_takes|]. intros x y ->. apply nums_app. Qed.
Lemma nums_back h : forall a e b, nums h = a ++ e :: b -> exists a' e' b', h = a' ++ e' :: b' /\ nums a' = a /\ num1 e' = e.
Proof. intros a e b E. apply map_split in E as (a' & e' & b' & H1 & H2 & H3 & _). eauto 6. Qed.
Theorem serves_there h : HC h -> Kinds h -> Serves2 h -> Serves false (nums h).
Proof.
  intros C K [M S]. split.
  - intros t0 j t3 E. apply nums_back in E as (a & e & b & E & <- & X). destruct e as [[x|]|k e|e|p n]; cbn in X; try discriminate X. injection X as <-. unfold timely. destruct (own_id (num x)) eqn:O; [|discriminate]. rewrite nums_conn.
    assert (Ex : x = TReq (num x)). { rewrite (K x) at 1; [unfold lane; now rewrite O|]. rewrite E, hmakes_app. apply in_or_app. right. now left. } rewrite Ex in E. exact (M _ _ _ E).
  - intros a k txt x b i kd E N Kd. apply nums_back in E as (a' & e & b' & E & <- & X). destruct e as [src|k' e|e|p n]; cbn in X; try discriminate X. injection X as -> ->. rewrite nums_makes, nth_error_map, (S _ _ _ _ _ _ _ E N Kd). cbn. now rewrite num_lane.
Qed.
Theorem serves_back t : Serves false t -> Serves2 (lift t).
Proof.
  intros [M S]. assert (Cut : forall a e b, lift t = a ++ e :: b -> exists a' e' b', t = a' ++ e' :: b' /\ lift a' = a /\ lift1 e' = e) by (intros a e b E; apply map_split in E as (a' & e' & b' & H1 & H2 & H3 & _); eauto 6). split.
  - intros h0 j h1 E. apply Cut in E as (a & e & b & E & <- & X). destruct e as [[n|]|k e|e|p n]; cbn in X; try discriminate X. injection X as X. assert (W : own_id n = Client /\ n = j) by (unfold lane in X; destruct (own_id n); [now injection X|discriminate X]). destruct W as [W ->].
    specialize (M _ _ _ E). unfold timely in M. rewrite W in M. now rewrite lift_conn.
  - intros a k txt x b i kd E N Kd. apply Cut in E as (a' & e & b' & E & <- & X). destruct e as [src|k' e|e|p n]; cbn in X; try discriminate X. injection X as -> ->. rewrite lift_makes, nth_error_map, (S _ _ _ _ _ _ _ E N Kd). reflexivity.
Qed.

(** *** The verdicts *)
Lemma lift_made t k src t0 : Made t k src t0 -> Made2 (lift t) k (option_map lane src) (lift t0).
Proof. intros (b & -> & L). exists (lift b). split; [rewrite lift_app; reflexivity|now rewrite lift_makes, length_map]. Qed.
Lemma lift_octet t p k : Octet2 (lift t) p k <-> Octet t p k.
Proof. rewrite <- nums_octet, nums_lift. reflexivity. Qed.
(** What was right by the time of sending is right by the time of use. *)
Theorem late_less t : PC t -> Desync_on (side2p (lift t)) -> PDesync false t.
Proof.
  intros C D. apply (proj1 (quiet23 _ _ _ _ _ (conf_back _ C))) in D as (p & x & k & T & O & N). apply (push_verdict _ _ _ _ false _ C). pose proof T as T'. apply lift_takes in T' as (n & -> & T'). exists p, n, k. split; [exact T'|]. split; [now apply lift_octet|].
  intros (t0 & M & St). apply N. exists (lift t0). split; [exact (lift_made _ _ _ _ M)|]. destruct C as ((s & R) & C). pose proof (lift_run _ _ R C) as Rl. destruct (own_id n) eqn:W; unfold lane in *; rewrite W in *; cbn [Ready2].
  - rewrite lift_conn. destruct St as [B|(i & a & z & P & _)]; [exact B|]. pose proof (promised_own _ _ _ _ _ _ C (ex_intro _ i (promise_is _ _ _ _ _ P))). congruence.
  - destruct St as [B|St]; [|refine (soon_ready _ _ _ _ _ Rl _ T); now rewrite lift_conn]. destruct M as (t3 & E & _). assert (B' : Begun2 n (conn t)) by (rewrite E, conn_app; now apply begun_stays). pose proof (begun_own _ _ _ _ _ _ C B'). congruence.
Qed.
Theorem late_same t : PC t -> By_filing t -> (Desync_on (side2p (lift t)) <-> PDesync false t).
Proof.
  intros C F. split; [exact (late_less _ C)|]. intros D. apply (push_verdict _ _ _ _ false _ C) in D. apply (FSPush23Use.same_use2 _ _ _ _ _ C F) in D. apply (certain_viol _ t); [|exact D]. split; [apply nums_lift|]. exact (proj1 (conf_back _ C)).
Qed.
Theorem viol_there h : HC h -> By_lane2 h -> PDesync false (nums h) -> Desync_on (side2p h).
Proof.
  intros C F D. pose proof (conf_there _ C F) as Cn. apply (push_verdict _ _ _ _ false _ Cn) in D. apply (FSPush23Use.same_use2 _ _ _ _ _ Cn (lane_filing _ F)) in D. apply (certain_viol _ (nums h)); [|exact D]. split; [reflexivity|exact (proj1 C)].
Qed.
Theorem viol_same h : HC h -> By_lane2 h -> Kinds h -> forall x y, h = x ++ y -> (Desync_on (side2p x) <-> PDesync false (nums x)).
Proof.
  intros C F K x y ->. pose proof (hconf_front _ _ _ _ _ _ C) as Cx. pose proof (lane2_front _ _ _ _ _ _ C F) as Fx. assert (Kx : Kinds x) by (intros z I; apply K; rewrite hmakes_app; apply in_or_app; now left).
  rewrite <- (lift_nums _ Kx (lane2_num _ Fx)) at 1. exact (late_same _ (conf_there _ Cx Fx) (lane_filing _ Fx)).
Qed.
End Same.

(** ** With every rule of the formal domain *)
Lemma own_in who e t : In e (ownt who t) <-> In e t /\ HFXH2Into.by_ who e = true.
Proof. apply filter_In. Qed.
Section Full.
Variables (c : HFH2Fields.policy) (f : endpoint -> facts) (o : opening).
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PCo := (PConf v r pol limit).
Local Abbreviation HC := (HConf v r pol limit).
Local Abbreviation SEnd := (PServerEnd c f o v r pol limit).
Local Abbreviation CEnd := (PClientEnd c v r pol limit).
(** The client uses nothing of a promise that is not one by what it knows. *)
Definition Heeds2 (h : list hev) : Prop := forall i q txt fs kp, In (IRead Client txt (Some (i, Promise_ q fs)) kp) (hconn h) -> ~ promised c (f Client) fs ->
  forall p x, Takes2 h p x -> ~ Held (took2 (hconn h) false) false q p.
Definition Full23 (h : list hev) : Prop := HC h /\ Rules c f o (hconn h) /\ Heeds2 h.
Theorem full_there h : Full23 h -> By_lane2 h -> PushConf21 c f o v r pol limit (nums h).
Proof.
  intros (C & R & H) F. split; [exact (conf_there _ _ _ _ _ C F)|]. rewrite nums_conn. split; [exact R|]. intros i q txt fs kp I N p n T. rewrite nums_conn in *. apply nums_takes in T as (x & _ & T). exact (H _ _ _ _ _ I N _ _ T).
Qed.
Theorem full_back t : PushConf21 c f o v r pol limit t -> Full23 (lift t).
Proof.
  intros (C & R & H). split; [exact (conf_back _ _ _ _ _ C)|]. rewrite lift_conn. split; [exact R|]. intros i q txt fs kp I N p x T. rewrite lift_conn in *. apply lift_takes in T as (n & _ & T). exact (H _ _ _ _ _ I N _ _ T).
Qed.

Lemma opens_says e : opens_promise e = true -> exists w txt x, e = ISay w txt x.
Proof.
  unfold opens_promise. destruct e as [w txt x|w m|w m|w txt x kp|w y|w|w z|w]; cbn; try discriminate; [eauto|]. destruct (cut txt) as [[h b]|]; discriminate.
Qed.
(** The rules are each of one end, by what that end says and reads. *)
Lemma halts_own t : PCo t -> (Halts o (ownt Server t) <-> Halts o t).
Proof.
  intros C. assert (Bye : forall a, Told_bye (ownt Server a) <-> Told_bye a) by (intros a; split; intros (txt & i & g & kp & I); exists txt, i, g, kp; [now apply own_in in I|apply own_in; split; [exact I|reflexivity]]).
  assert (Cut : forall a e b, HFXH2Into.by_ Server e = true -> ownt Server (a ++ e :: b) = ownt Server a ++ e :: ownt Server b) by (intros a e b B; rewrite FSH2Local.own_app; f_equal; unfold FSH2Local.own at 1; cbn [filter]; now rewrite B).
  destruct o; cbn [Halts]; split.
  - intros H a e b -> O. rewrite <- Bye. assert (S : HFXH2Into.by_ Server e = true); [|exact (H _ _ _ (Cut _ _ _ S) O)].
    destruct (opens_says _ O) as (w & tx & x & ->). destruct w; [exfalso|reflexivity]. destruct C as (_ & C). destruct (C Client) as (_ & _ & D & _). rewrite FSH2Local.own_app in D. unfold pctl_of in D. cbn [ownt filter HFXH2Into.by_ is_end] in D.
    destruct (pctl_run _ _ _ _ _) as [d|] eqn:E; [|discriminate D]. apply pctl_at in E as (d1 & _ & M). specialize (M O). discriminate M.
  - intros H a e b E O. apply filter_split in E as (a' & b' & -> & <- & _). fold (ownt Server a'). rewrite Bye. exact (H _ _ _ eq_refl O).
  - intros H a e b q -> O P N. rewrite <- Bye. assert (S : HFXH2Into.by_ Server e = true) by (destruct e as [[] tx x|w m|w m|w tx x kp|w y|w|w z|w]; try discriminate O; reflexivity). refine (H _ _ _ q (Cut _ _ _ S) O _ _).
    + destruct P as (i & txt & fs & I). exists i, txt, fs. apply own_in. split; [exact I|reflexivity].
    + intros e' I. apply own_in in I as [I _]. exact (N _ I).
  - intros H a e b q E O P N. apply filter_split in E as (a' & b' & -> & <- & _). fold (ownt Server a') in *. rewrite Bye. refine (H _ _ _ q eq_refl O _ _).
    + destruct P as (i & txt & fs & I). exists i, txt, fs. now apply own_in in I.
    + intros e' I. destruct (HFXH2Into.by_ Server e') eqn:B; [apply N, own_in; auto|]. destruct e' as [[] tx x|w m|w m|w tx x kp|w y|w|w z|w]; try reflexivity. discriminate B.
Qed.
Lemma refuses_own t : Refuses t -> Refuses (ownt Client t).
Proof.
  intros H a e b E T O. apply filter_split in E as (a' & b' & -> & <- & _). fold (ownt Client a') in O. apply (H _ _ _ eq_refl T). unfold Off in *. rewrite isaid_own, iread_own in O. exact O.
Qed.
Theorem rules_own t : PCo t -> (Rules c f o t <-> (Halts o (ownt Server t) /\ Answers c (ownt Server t) /\ Promises c (f Server) (ownt Server t) /\ Push_answers c (ownt Server t)) /\ Refuses (ownt Client t) /\ Asks c (ownt Client t)).
Proof.
  intros C. rewrite (halts_own _ C), (asks_own c t), (answers_own c t). unfold Rules.
  assert (P : Promises c (f Server) (ownt Server t) <-> Promises c (f Server) t) by (split; intros H i q txt fs I; apply (H i q txt fs); [apply own_in; split; [exact I|reflexivity]|now apply own_in in I]).
  assert (Q : Push_answers c (ownt Server t) <-> Push_answers c t).
  { assert (S : forall q, said_on Server q (ownt Server t) = said_on Server q t) by (intros q; unfold said_on; now rewrite isaid_own). split; intros H i q txt fs m I; [rewrite <- S; apply (H i q txt fs m); apply own_in; split; [exact I|reflexivity]|rewrite S; apply (H i q txt fs m); now apply own_in in I]. }
  rewrite P, Q. pose proof (never_off _ _ _ _ _ C) as N. pose proof (refuses_own _ N). tauto.
Qed.
Theorem full_split h : Full23 h <-> (exists s, HRun h s) /\ SEnd (ownt Server (hconn h)) /\ CEnd (ownt Client (hconn h)) /\ Heeds2 h.
Proof.
  unfold Full23, HConf, PServerEnd, PClientEnd. split.
  - intros ((R & C) & Ru & H). apply (rules_own _ C) in Ru. destruct C as (_ & C). pose proof (C Server). pose proof (C Client). tauto.
  - intros (R & (E1 & S) & (E2 & K) & H). assert (C : PCo (hconn h)) by (destruct R as (s & R); split; [exists s; exact (hrun_i _ _ R)|intros []; assumption]). split; [split; [exact R|exact C]|]. split; [|exact H]. apply (rules_own _ C). tauto.
Qed.
End Full.

(** ** Servers *)
Inductive hsight := HGiven (a : sight2) | HMine (e : hev).
Definition hactb (e : hev) : bool := match e with HMake _ => true | HSay _ e | HOf e => act2 e | HTake _ _ => false end.
Definition hsees (s : ist) (e : hev) : list hsight := if hactb e then [HMine e] else match e with HSay _ e | HOf e => map HGiven (sees s e) | _ => [] end.
Definition hwire (e : hev) : list iev := match e with HSay _ e | HOf e => [e] | _ => [] end.
Fixpoint hseen_from (c : list iev) (t : list hev) : list hsight := match t with [] => [] | e :: t => hsees (state2 c) e ++ hseen_from (c ++ hwire e) t end.
Definition hseen (t : list hev) : list hsight := hseen_from [] t.
Lemma hseen_snoc t e : hseen (t ++ [e]) = hseen t ++ hsees (state2 (hconn t)) e.
Proof.
  unfold hseen. assert (G : forall c, hseen_from c (t ++ [e]) = hseen_from c t ++ hsees (state2 (c ++ hconn t)) e); [|exact (G [])].
  induction t as [|x t IH]; intros c; [cbn; now rewrite !app_nil_r|]. cbn [app hseen_from]. rewrite IH, app_assoc. change (hconn (x :: t)) with (hwire x ++ hconn t). now rewrite (app_assoc c).
Qed.
Definition hmine (a : hsight) : bool := match a with HMine _ => true | _ => false end.
Definition hruns (t : list hev) : Prop := exists s, HRun t s.
Definition viewh : FSEarly.view := View hev hsight hruns hactb hseen HMine hmine.
Theorem viewh_lawful : FSEarly.Lawful viewh.
Proof.
  constructor; cbn [viewh v_run v_act v_seen v_did v_mine].
  - exists ist0. constructor.
  - intros a b (s & R). exact (hrun_front _ _ _ R).
  - reflexivity.
  - intros h e _ A. rewrite hseen_snoc. unfold hsees. now rewrite A.
  - intros h e _ A. rewrite hseen_snoc. unfold hsees. rewrite A. destruct e as [src|k e|e|p n]; [discriminate A| | |left; apply app_nil_r]; cbn [hactb] in A; unfold sees; rewrite A;
      destruct e as [w tx x|w m|[] m|w tx x kp|w y|w|[] z|w]; try (left; apply app_nil_r); right; eexists; split; reflexivity.
  - reflexivity.
Qed.
(** What the server sees and does is what it was in the candidate. *)
Definition sight1 (a : hsight) : rsight := match a with HGiven a => SKH2PushServe.Given a | HMine e => SKH2PushServe.Mine_ (num1 e) end.
Theorem hseen_there h : rseen (nums h) = map sight1 (hseen h).
Proof.
  induction h as [|e h IH] using rev_ind; [reflexivity|]. rewrite nums_app, hseen_snoc, map_app, <- IH. cbn [nums map]. rewrite rseen_snoc, nums_conn. f_equal. unfold rsees, hsees. assert (A : ractb (num1 e) = hactb e) by (destruct e; reflexivity). rewrite A. destruct (hactb e); [reflexivity|]. destruct e; try reflexivity; cbn [num1]; rewrite map_map; reflexivity.
Qed.
Definition hdid (l : list hsight) : list hev := flat_map (fun a => match a with HMine e => [e] | _ => [] end) l.
Theorem hacts_seen t : hdid (hseen t) = filter hactb t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. unfold hdid in *. rewrite hseen_snoc, flat_map_app, IH, filter_app. f_equal. cbn [filter]. unfold hsees. destruct (hactb e); [reflexivity|]. destruct e as [src|k e|e|p n]; try reflexivity; destruct (sees _ e); try reflexivity; cbn; induction l; auto.
Qed.
Lemma hact_conn t : hconn (filter hactb t) = filter act2 (hconn t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (hconn (e :: t)) with (hwire e ++ hconn t). rewrite filter_app, <- IH. destruct e as [src|k e|e|p n]; cbn [filter hactb hwire]; try reflexivity; destruct (act2 e); reflexivity. Qed.
Lemma hact_makes t : hmakes (filter hactb t) = hmakes t.
Proof. induction t as [|e t IH]; [reflexivity|]. cbn [filter]. destruct e as [src|k e|e|p n]; cbn [hactb]; [change (src :: hmakes (filter hactb t) = src :: hmakes t); now f_equal| | |exact IH]; destruct (act2 e); exact IH. Qed.
Lemma serves2_acts t : Serves2 (filter hactb t) <-> Serves2 t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite filter_app. cbn [filter]. rewrite (serves2_step t e), <- IH. assert (H : forall j, had2 (hconn (filter hactb t)) j = had2 (hconn t) j) by (intros j; rewrite hact_conn; unfold had2, took2; change (HFH2Control.other (from_ true)) with Server; now rewrite read_acts).
  destruct (hactb e) eqn:A.
  - rewrite serves2_step. enough (Q : step2_ok (filter hactb t) e <-> step2_ok t e) by tauto. destruct e as [[[j|q]|]|k [[] [|y txt] x|w m|w m|w tx x kp|w y|w|w z|w]|e|p n]; cbn [step2_ok]; try tauto; [now rewrite H|now rewrite hact_makes].
  - rewrite app_nil_r. enough (Q : step2_ok t e) by tauto. destruct e as [src|k [[] txt x|w m|w m|w tx x kp|w y|w|w z|w]|e|p n]; cbn [step2_ok]; try exact I; discriminate A.
Qed.

(** [End_]: the rules for the server's end of the connection, whichever
    are taken. *)
Section Serving.
Variable End_ : list iev -> Prop.
Hypothesis front : forall a b, End_ (ownt Server (a ++ b)) -> End_ (ownt Server a).
Definition hduty (h : list hev) : Prop := End_ (ownt Server (hconn h)) /\ Serves2 h.
Lemma hduty_acts h : hduty (filter hactb h) <-> hduty h.
Proof. unfold hduty. now rewrite serves2_acts, hact_conn, own_acts. Qed.
Lemma hduty_local : Local_duty viewh hduty.
Proof. intros h h' _ _ E H. cbn in E. apply hduty_acts. apply hduty_acts in H. now rewrite <- hacts_seen, E, hacts_seen. Qed.
Lemma hduty_front x y : hduty (x ++ y) -> hduty x.
Proof. intros (C & S). split; [|exact (serves2_front _ _ S)]. rewrite hconn_app in C. exact (front _ _ C). Qed.
Lemma hduty_rest h e : v_run viewh (h ++ [e]) -> v_act viewh e = false -> hduty h -> hduty (h ++ [e]).
Proof. cbn. intros _ A H. apply hduty_acts. rewrite filter_app. cbn [filter]. rewrite A, app_nil_r. now apply hduty_acts. Qed.
(** An independent server that keeps the rules and its duties always. *)
Definition HKept (B : list hev -> Prop) : Prop := Good viewh hduty B.
Theorem hkept_exact (P : list hev -> Prop) : (forall B, HKept B -> forall h, B h -> P h) <-> forall h, hruns h -> hduty h -> P h.
Proof. exact (proj1 (duty_exact viewh viewh_lawful hduty hduty_local hduty_front hduty_rest P)). Qed.
Theorem hkept_served h : hruns h -> hduty h -> exists B, HKept B /\ One_way viewh B /\ B h.
Proof. exact (duty_served viewh viewh_lawful hduty hduty_local hduty_front hduty_rest h). Qed.
End Serving.

Section Both.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation SE := (PEndConf (v Server) (r Server) (pol Server) (limit Server) Server).
Local Abbreviation CE := (PEndConf (v Client) (r Client) (pol Client) (limit Client) Client).
Lemma se_front a b : SE (ownt Server (a ++ b)) -> SE (ownt Server a).
Proof. rewrite FSH2Local.own_app. apply SKH2PushServe.pend_front. Qed.
Lemma hconf_ends h : HConf v r pol limit h <-> hruns h /\ SE (ownt Server (hconn h)) /\ CE (ownt Client (hconn h)).
Proof. split; [intros (R & _ & C); split; [exact R|split; apply C]|intros ((s & R) & S & C); split; [now exists s|split; [exists s; exact (hrun_i _ _ R)|intros []; assumption]]]. Qed.
Theorem servers23_exact P : (forall B, HKept SE B -> forall h, B h -> CE (ownt Client (hconn h)) -> By_lane2 h -> P h) <-> forall h, HConf v r pol limit h -> By_lane2 h -> Serves2 h -> P h.
Proof.
  split.
  - intros H h C F S. apply hconf_ends in C as (R & C1 & C2). exact (proj1 (hkept_exact SE se_front (fun h => CE (ownt Client (hconn h)) -> By_lane2 h -> P h)) H h R (conj C1 S) C2 F).
  - intros H. apply (hkept_exact SE se_front (fun h => CE (ownt Client (hconn h)) -> By_lane2 h -> P h)). intros h R (C1 & S) C2 F. apply H; auto. apply hconf_ends. auto.
Qed.
Theorem served23 h : HConf v r pol limit h -> Serves2 h -> exists B, HKept SE B /\ One_way viewh B /\ B h.
Proof. intros C S. apply hconf_ends in C as (R & C1 & _). exact (hkept_served SE se_front h R (conj C1 S)). Qed.
Theorem servers23_safe B : HKept SE B -> forall h, B h -> CE (ownt Client (hconn h)) -> By_lane2 h -> forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof. revert B. apply (servers23_exact (fun h => forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x)). intros h C F S. exact (trusted23 _ _ _ _ _ C F S). Qed.

(** *** With every rule of the formal domain *)
Section Formal.
Variables (c : HFH2Fields.policy) (f : endpoint -> facts) (o : opening).
Local Abbreviation SEnd := (PServerEnd c f o v r pol limit).
Local Abbreviation CEnd := (PClientEnd c v r pol limit).
Local Abbreviation Full := (Full23 c f o v r pol limit).
Lemma full_front a b : SEnd (ownt Server (a ++ b)) -> SEnd (ownt Server a).
Proof. apply server_front. Qed.
Theorem full_servers23 P : (forall B, HKept SEnd B -> forall h, B h -> CEnd (ownt Client (hconn h)) -> Heeds2 c f h -> By_lane2 h -> P h) <-> forall h, Full h -> By_lane2 h -> Serves2 h -> P h.
Proof.
  split.
  - intros H h C F S. apply full_split in C as (R & C1 & C2 & N). exact (proj1 (hkept_exact SEnd full_front (fun h => CEnd (ownt Client (hconn h)) -> Heeds2 c f h -> By_lane2 h -> P h)) H h R (conj C1 S) C2 N F).
  - intros H. apply (hkept_exact SEnd full_front (fun h => CEnd (ownt Client (hconn h)) -> Heeds2 c f h -> By_lane2 h -> P h)). intros h R (C1 & S) C2 N F. apply H; auto. apply full_split. auto.
Qed.
Theorem full_served23 h : Full h -> Serves2 h -> exists B, HKept SEnd B /\ One_way viewh B /\ B h.
Proof. intros C S. apply full_split in C as (R & C1 & _). exact (hkept_served SEnd full_front h R (conj C1 S)). Qed.
Theorem full_trusted23 h : Full h -> By_lane2 h -> Serves2 h -> forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof. intros (C & _). exact (trusted23 _ _ _ _ _ C). Qed.
End Formal.

(** ** Every connection has a record that meets them *)
(** And what the client uses is any part [U] of what it holds. *)
Theorem every_use23 U c : PConf v r pol limit c -> exists h, hconn h = c /\ HConf v r pol limit h /\ Kinds h /\ Serves2 h /\ By_lane2 h /\
  (forall p x, Takes2 h p x <-> U p = true /\ exists i, x = lane i /\ Held (took2 c false) false i p) /\ (exists B, HKept SE B /\ One_way viewh B /\ B h) /\ forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof.
  intros C. destruct (push_every_use U _ _ _ _ _ C) as (rt & E & Cf & S & F & T & _). pose proof (conf_back _ _ _ _ _ Cf) as Ch. pose proof (serves_back _ (serves_late _ _ S)) as Sh. pose proof (lift_lane _ F) as Fh.
  exists (lift rt). split; [now rewrite lift_conn|]. split; [exact Ch|]. split; [apply kinds_lift|]. split; [exact Sh|]. split; [exact Fh|]. split; [|split; [exact (served23 _ Ch Sh)|exact (trusted23 _ _ _ _ _ Ch Fh Sh)]].
  intros p x. rewrite lift_takes. split; [intros (n & -> & I); apply T in I as [Up H]; eauto|intros (Up & i & -> & H)]. exists i. split; [reflexivity|]. apply T. auto.
Qed.
Theorem full_every_use23 cp f o U c : PConf v r pol limit c -> Rules cp f o c ->
  (forall i q txt fs kp, In (IRead Client txt (Some (i, Promise_ q fs)) kp) c -> ~ promised cp (f Client) fs -> forall p, U p = true -> ~ Held (took2 c false) false q p) ->
  exists h, hconn h = c /\ Full23 cp f o v r pol limit h /\ Serves2 h /\ By_lane2 h /\ (forall p x, Takes2 h p x <-> U p = true /\ exists i, x = lane i /\ Held (took2 c false) false i p) /\
  (exists B, HKept (PServerEnd cp f o v r pol limit) B /\ One_way viewh B /\ B h) /\ forall rl cc sc x y, h = x ++ y -> Trusted_of rl cc sc Http2 x.
Proof.
  intros C Ru H. destruct (every_use23 U _ C) as (h & E & Ch & _ & S & F & T & _ & Tr). assert (Fu : Full23 cp f o v r pol limit h).
  { split; [exact Ch|]. rewrite E. split; [exact Ru|]. intros i q txt fs kp I N p x Tk. rewrite E in *. apply T in Tk as [Up _]. exact (H _ _ _ _ _ I N _ Up). }
  exists h. split; [exact E|]. split; [exact Fu|]. split; [exact S|]. split; [exact F|]. split; [exact T|]. split; [exact (full_served23 _ _ _ _ Fu S)|exact Tr].
Qed.
(** Where the two ends judge promises alike, the client may use all of it. *)
Lemma heeds_free cp f o c : PConf v r pol limit c -> Rules cp f o c -> (forall fs, promised cp (f Server) fs -> promised cp (f Client) fs) ->
  forall i q txt fs kp, In (IRead Client txt (Some (i, Promise_ q fs)) kp) c -> promised cp (f Client) fs.
Proof. intros C (_ & _ & _ & P & _) A i q txt fs kp I. destruct (read_in _ _ _ _ _ I (pconf_consistent _ _ _ _ _ C Client)) as (txt' & J). exact (A _ (P _ _ _ _ J)). Qed.
End Both.

(** ** Without pushes *)
Theorem old_again23 v r pol limit rt : FSH2Use.Conf21 v r pol limit rt -> Pushless (conn rt) -> By_filing rt -> Own_source rt -> Grounded2 rt ->
  forall rl cc sc x y, rt = x ++ y -> Trusted_of rl cc sc Http2 (up2 x) /\ SKH2Duty.Safe2 x.
Proof.
  intros ((s & R) & C) N F O G rl cc sc x y E. apply (proj2 (pconf_old _ _ _ _ _ N)) in C. assert (Ch : HConf v r pol limit (up2 rt)) by (split; [exists s; exact (up_run _ _ R)|now rewrite up_conn]). pose proof (proj1 (sends_own _ _ (prun_wide _ _ R)) O) as S.
  assert (Le : forall n, Begun2 n (conn rt) -> TReq n = lane n) by (intros n B; unfold lane; now rewrite (begun_own _ _ _ _ _ _ C B)).
  assert (Fh : By_lane2 (up2 rt)) by (intros p z T; apply up_takes in T as (n & -> & T); exists n; split; [exact (Le _ (takes_begun _ _ _ _ R T))|rewrite up_conn; exact (F _ _ T)]).
  assert (Cut : forall a e b, up2 rt = a ++ e :: b -> exists a' e' b', rt = a' ++ e' :: b' /\ up2 a' = a /\ up1 e' = e) by (intros a e b Q; apply map_split in Q as (a' & e' & b' & H1 & H2 & H3 & _); eauto 6).
  assert (Sh : Serves2 (up2 rt)).
  { split.
    - intros h0 j h1 Q. apply Cut in Q as (a & e & b & Q & <- & X). destruct e as [[n|]|k e|e|p n]; cbn in X; try discriminate X. injection X as ->. rewrite up_conn. exact (G _ _ _ Q).
    - intros a k txt z b i kd Q Nt K. apply Cut in Q as (a' & e & b' & Q & <- & X). destruct e as [src|k' e|e|p n]; cbn in X; try discriminate X. injection X as -> ->. pose proof (S _ _ _ _ _ _ _ Q Nt K) as M. rewrite up_makes, nth_error_map, M. cbn. do 2 f_equal. apply Le.
      destruct (made_there _ _ _ M) as (t0 & t3 & Et & _). assert (Eq : rt = t0 ++ RMake (Some i) :: (t3 ++ RSay k (ISay Server txt z) :: b')) by (rewrite Q, Et, <- app_assoc; reflexivity).
      rewrite Eq, conn_app in *. apply begun_stays. exact (had_begun_p _ _ _ _ _ _ _ C (G _ _ _ eq_refl)). }
  pose proof (trusted23 _ _ _ _ _ Ch Fh Sh rl cc sc (up2 x) (up2 y) ltac:(rewrite E; apply up_app)) as T. split; [exact T|]. destruct T as [[T1 T2] _]. rewrite E in R. destruct (SKH2Duty.rrun_front _ _ _ R) as (s0 & R0). split; [intros D; apply T1; exact (proj2 (up_viol _ _ R0) D)|intros P; exact (T2 (proj2 (up_open _) P))].
Qed.
