(** * SK-Q7-T62 to T69: what a server that pushes has to do, and what the
      order of the protocol spares it

    [SKH2PushDuty] has the guarantee for one execution.  Here it is for
    servers, by what a server can check as it goes.  The facts are the
    candidate ones of [SKH2PushDuty.PFacts], and not those of SD 2.2, which
    is as it was.  Of the two readings there, the later ([b = false]: the
    promise is said before the octets of the response) is the main one; the
    earlier ([b = true]: before the response is made) is kept next to it.

    The server's part (T63), [Serves b]:
    - [timely]: a response is made for a stream of the client once
      something of the request there has been read.  For a stream of the
      server the later reading asks nothing, and the earlier that the
      promise has been said;
    - [Sends_own]: when a frame goes out on stream [i], its response has
      been made for [i].  [sends_own]: it is [TRMade2.Own_source];
    - [serves_step]: it is checked act by act, by what there is before the
      act.  [SKH2PushDuty.Founded_late] is not: it looks at the whole;
    - [bound_at_send]: when a frame goes out its response is bound to the
      request of the stream, and that request is there.

    What of it the protocol does (T64, T69).  The protocol does not fix
    when a response is made inside the server; in the later reading of R3
    it puts the promise before the response is sent, and so the proof asks
    nothing of when a pushed response is made:
    - [timing_exactly]: with [By_filing] and [Sends_own], a desync in the
      later reading is exactly a used response to a request of the
      client's own, made before that request had begun.  A pushed response
      is never one; [push_untimed]: where only such are used there is no
      condition on time;
    - [mixed_exactly], [mixed_safe]: with [By_filing] alone, each used
      octet has a condition of its own ([Use_ok]).  A response that is not
      used, refused or not, has none;
    - [serves_safe]: [Serves] and [By_filing] leave every prefix without
      desync.

    Servers (T65, T66):
    - [PKept], [pservers_exact], [push_conn_servers]: the server by its
      connection, as [FSH2Seen] has it, with pushes: [SKH2Duty.servers_safe]
      for them.  [good_less]: with any further rule, those on messages too;
    - [viewr]: the server with what it makes.  The making of a response and
      the response that a frame is of are its acts; what the client uses it
      does not see.  [RKept]: independent, always conforms, always
      [Serves]; [rservers_exact], [push_servers_safe];
    - [rserved]: each execution that meets this is one of such a server,
      and of one with no choice left.

    Records (T67, T68), of every connection that conforms, with pushes:
    - [push_every_conn]: there is a record that [Serves], in both readings;
    - [push_every_use]: and with any part [U] of what the client holds
      used, each octet for the request of its stream.  Nothing is vacuous:
      what is used is exactly what it holds and [U] has.

    [old_again]: with no promise it is the case of [Grounded2] of
    [SKH2Duty.duty_safe] (T70).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import FSEarly Bytes Spec HFH2Control HFH2State HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free TRCommon TRFreeTwo TRFreeRun TRTurn2 TRUnits2 TRMade2 FSH2Local FSH2Conf FSH2Seen SKH2Push SKH2PushDuty.
From FvHttp Require FSH2Use HFHpack HFH2Frames HFXH2Into SKH2Duty SKH2Bind TRMade2Ex.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation ownt := FSH2Local.own.
Local Abbreviation own_id := HFH2State.owner.
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).

(** ** What the server checks, at each step *)
(** When a response is made for stream [j], [c] having happened.  Of a
    stream of the client: something of the request has been read.  Of a
    stream of the server: in the later reading nothing, in the earlier
    one that the promise has been said. *)
Definition timely (b : bool) (c : list iev) (j : nat) : Prop := match own_id j with Client => had2 c j <> [] | Server => b = true -> Promised j c end.
Definition Makes_ok (b : bool) (t : list rev2) : Prop := forall t0 j t3, t = t0 ++ RMake (Some j) :: t3 -> timely b (conn t0) j.
(** When a frame goes out on stream [i]: its response was made for [i]. *)
Definition Sends_own (t : list rev2) : Prop := forall a k txt x c i kd, t = a ++ RSay k (ISay Server txt x) :: c -> txt <> [] -> kind_of x = Some (i, kd) -> nth_error (makes a) k = Some (Some i).
Definition Serves (b : bool) (t : list rev2) : Prop := Makes_ok b t /\ Sends_own t.
(** The check of one act, by what there is before it. *)
Definition step_ok (b : bool) (t : list rev2) (e : rev2) : Prop := match e with
  | RMake (Some j) => timely b (conn t) j
  | RSay k (ISay Server (_ :: _) x) => match kind_of x with Some (i, _) => nth_error (makes t) k = Some (Some i) | None => True end
  | _ => True end.
Theorem serves_step b t e : Serves b (t ++ [e]) <-> Serves b t /\ step_ok b t e.
Proof.
  split.
  - intros [M S]. split; [split|].
    + intros t0 j t3 ->. apply (M t0 j (t3 ++ [e])). now rewrite <- app_assoc.
    + intros a k txt x c i kd ->. apply (S a k txt x (c ++ [e])). now rewrite <- app_assoc.
    + destruct e as [[j|]|k [[] [|y txt] x|w m|w m|w tx x kp|w y|w|w z|w]|e|p n]; cbn [step_ok]; auto; [exact (M t j [] eq_refl)|].
      destruct (kind_of x) as [[i kd]|] eqn:K; [|exact I]. exact (S t k _ x [] i kd eq_refl ltac:(discriminate) K).
  - intros [[M S] O]. split.
    + intros t0 j t3 E. apply SKH2Bind.snoc_split in E as [(_ & <- & ->)|(t3' & _ & E)]; [exact O|exact (M _ _ _ E)].
    + intros a k txt x c i kd E N K. apply SKH2Bind.snoc_split in E as [(_ & <- & ->)|(c' & _ & E)]; [|exact (S _ _ _ _ _ _ _ E N K)]. destruct txt as [|y txt]; [now destruct N|]. cbn [step_ok] in O. now rewrite K in O.
Qed.
Lemma serves_front b x y : Serves b (x ++ y) -> Serves b x.
Proof. induction y as [|e y IH] using rev_ind; intros S; [now rewrite app_nil_r in S|]. rewrite app_assoc in S. apply serves_step in S as [S _]. exact (IH S). Qed.
Lemma serves_late b t : Serves b t -> Serves false t.
Proof. intros [M S]. split; [|exact S]. intros t0 j t3 E. specialize (M _ _ _ E). unfold timely in *. destruct (own_id j); [exact M|discriminate]. Qed.
(** It goes by what the server has done and read, and by nothing else. *)
Lemma filter_makes f l : (forall src, f (RMake src) = true) -> makes (filter f l) = makes l.
Proof. intros F. induction l as [|e l IH]; [reflexivity|]. cbn [filter]. destruct e as [src|k e|e|p n]; [rewrite F; change (src :: makes (filter f l) = src :: makes l); now f_equal|destruct (f _); exact IH..]. Qed.
Theorem serves_filter b f t : (forall src, f (RMake src) = true) -> (forall k txt x, f (RSay k (ISay Server txt x)) = true) ->
  (forall l j, had2 (conn (filter f l)) j = had2 (conn l) j) -> (forall l j, Promised j (conn (filter f l)) <-> Promised j (conn l)) -> (Serves b (filter f t) <-> Serves b t).
Proof.
  intros F1 F2 H P. induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite filter_app. cbn [filter]. rewrite (serves_step b t e), <- IH.
  assert (Tm : forall j, timely b (conn (filter f t)) j <-> timely b (conn t) j) by (intros j; unfold timely; rewrite H; pose proof (P t j); destruct (own_id j); tauto).
  destruct (f e) eqn:Fe.
  - rewrite serves_step. enough (Q : step_ok b (filter f t) e <-> step_ok b t e) by tauto. destruct e as [[j|]|k [[] [|y txt] x|w m|w m|w tx x kp|w y|w|w z|w]|e|p n]; cbn [step_ok]; try tauto; [apply Tm|]. now rewrite (filter_makes _ _ F1).
  - rewrite app_nil_r. enough (Q : step_ok b t e) by tauto. destruct e as [src|k [[] txt x|w m|w m|w tx x kp|w y|w|w z|w]|e|p n]; cbn [step_ok]; try exact I; [rewrite F1 in Fe; discriminate Fe|rewrite F2 in Fe; discriminate Fe].
Qed.
Corollary serves_strip b t : Serves b (strip t) <-> Serves b t.
Proof. apply serves_filter; try reflexivity; intros l j; fold (strip l); now rewrite strip_conn. Qed.

(** *** The same as the conditions on whole executions *)
Theorem sends_own rt s : PRun rt s -> (Own_source rt <-> Sends_own rt).
Proof.
  intros R. split.
  - intros O a k txt x c i kd E N K. assert (L : k < len (makes a)).
    { rewrite <- strip_makes. pose proof (strip_run _ _ R) as Rs. rewrite E in Rs. unfold strip in Rs. rewrite filter_app in Rs. exact (SKH2Duty.say_made _ _ _ _ _ Rs). }
    destruct (nth_error (makes a) k) as [src|] eqn:Q; [|apply nth_error_None in Q; lia]. destruct (made_there _ _ _ Q) as (t0 & M).
    rewrite (O (at2 (conn a)) k i src t0); [reflexivity| |rewrite E; now apply made_stays]. exists a, txt, x, c, kd. split; [exact E|]. split; [exact K|]. destruct txt; [now destruct N|cbn; lia].
  - intros S p k i src t0 (a & txt & x & c & kd & E & K & L) M. assert (N : txt <> []) by (intros ->; cbn in L; lia). pose proof (S _ _ _ _ _ _ _ E N K) as Q. apply FSH2Use.made_nth in M. rewrite E, makes_app, nth_error_app1 in M by (apply nth_error_Some; congruence). congruence.
Qed.

(** ** What is left to the server, and what the protocol does *)
Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PC := (PConf21 v r pol limit).
Lemma promised_own q c : PConf v r pol limit c -> Promised q c -> own_id q = Server.
Proof. intros C P. destruct (pconf_behaves _ _ _ _ _ C Server) as (l & B). exact (promised_even _ _ _ _ _ B P). Qed.
Lemma had_begun_p c c' j : PConf v r pol limit (c ++ c') -> had2 c j <> [] -> Begun2 j c.
Proof. intros C H. pose proof (pconf_consistent _ _ _ _ _ C Server) as Co. destruct C as ((s & R) & _). exact (had_begun _ _ _ _ R Co H). Qed.
(** A frame on a stream of the server comes after the promise of it; one
    on a stream of the client, after something of the request. *)
Theorem said_by_owner a txt x c i kd : PConf v r pol limit (a ++ ISay Server txt x :: c) -> kind_of x = Some (i, kd) -> match own_id i with Client => had2 a i <> [] | Server => Promised i a end.
Proof.
  intros C K. destruct (said_standing _ _ _ _ _ _ _ _ _ _ C K) as [H|H]; destruct (own_id i) eqn:O; try exact H.
  - destruct (no_ask _ _ _ _ _ _ C O). apply begun_stays. exact (had_begun_p _ _ _ C H).
  - rewrite (promised_own _ _ (pconf_front _ _ _ _ _ _ C) H) in O. discriminate O.
Qed.
Lemma spoken_promised rt p k i : PC rt -> Spoken rt p k i -> own_id i = Server -> Promised i (conn rt).
Proof.
  intros (_ & C) (a & txt & x & c & kd & E & K & _) O. rewrite E, conn_app in *. change (conn (RSay k (ISay Server txt x) :: c)) with (ISay Server txt x :: conn c) in *. pose proof (said_by_owner _ _ _ _ _ _ C K) as H. rewrite O in H. now apply promised_more.
Qed.
(** At the time a frame goes out, its response is bound to the request of
    its stream, and that request is there: nothing is filed afterwards. *)
Theorem bound_at_send rt a k txt x c i kd : PC rt -> Sends_own rt -> rt = a ++ RSay k (ISay Server txt x) :: c -> txt <> [] -> kind_of x = Some (i, kd) ->
  (exists t0, Made a k (Some i) t0) /\ match own_id i with Client => had2 (conn a) i <> [] | Server => Promised i (conn a) end.
Proof.
  intros (_ & C) S E N K. split; [exact (made_there _ _ _ (S _ _ _ _ _ _ _ E N K))|]. rewrite E, conn_app in C. exact (said_by_owner _ _ _ _ _ _ C K).
Qed.
(** [Serves true] gives [Founded]; [Grounded2] gives the later reading's. *)
Theorem serves_founded t : Makes_ok true t -> Founded t.
Proof. intros M t0 j t3 E. specialize (M _ _ _ E). unfold timely in M. destruct (own_id j); auto. Qed.
Theorem founded_makes rt : PC rt -> Founded rt -> Makes_ok true rt.
Proof.
  intros (_ & C) G t0 j t3 E. rewrite E, conn_app in C. unfold timely. destruct (own_id j) eqn:O; destruct (G _ _ _ E) as [H|H]; auto.
  - rewrite (promised_own _ _ (pconf_front _ _ _ _ _ _ C) H) in O. discriminate O.
  - destruct (no_ask _ _ _ _ _ _ C O). apply begun_stays. exact (had_begun_p _ _ _ C H).
Qed.
Lemma grounded_makes t : Grounded2 t -> Makes_ok false t.
Proof. intros G t0 j t3 E. unfold timely. destruct (own_id j); [exact (G _ _ _ E)|discriminate]. Qed.

(** *** One use at a time *)
(** What a used octet asks for: its response was made for the request that
    it is used for, and if that is a request of the client, once it had
    begun. *)
Definition Use_ok (rt : list rev2) (p n : nat) : Prop := forall k src t0, Octet rt p k -> Made rt k src t0 -> src = Some n /\ (own_id n = Client -> Begun2 n (conn t0)).
Theorem mixed_exactly rt : PC rt -> By_filing rt -> (PDesync false rt <-> exists p n, Takes rt p n /\ ~ Use_ok rt p n).
Proof.
  intros C F. rewrite (push_verdict _ _ _ _ false _ C). pose proof (pc_co _ _ _ _ _ C Client) as Co. pose proof C as ((s & R) & C'). split.
  - intros (p & n & k & T & O & N). exists p, n. split; [exact T|]. intros U. apply N. destruct (p_made _ _ _ _ R O) as (src & t0 & M). destruct (U _ _ _ O M) as [-> B]. exists t0. split; [exact M|].
    destruct (own_id n) eqn:W; [left; exact (B eq_refl)|]. destruct O as (i & S). pose proof (p_filed _ _ _ _ _ _ R Co S (F _ _ T)) as ->. exact (pushed_stands _ _ _ _ _ _ _ _ _ C (spoken_promised _ _ _ _ C S W) S).
  - intros (p & n & T & N). pose proof (F _ _ T) as H. destruct (octet_dec rt p) as [(k & O)|No].
    + exists p, n, k. split; [exact T|]. split; [exact O|]. intros (t0 & M & B). apply N. intros k' src t1 O' M'. pose proof (octet_one _ _ _ _ O O') as <-. destruct (made_one _ _ _ _ _ _ M M') as [<- <-]. split; [reflexivity|]. intros W.
      destruct B as [B|(i & a & z & P & _)]; [exact B|]. apply promise_is in P. rewrite (promised_own _ _ C' (ex_intro _ i P)) in W. discriminate W.
    + destruct N. intros k src t0 O. destruct No. now exists k.
Qed.
Corollary mixed_safe rt : PC rt -> By_filing rt -> (forall p n, Takes rt p n -> Use_ok rt p n) -> forall x y, rt = x ++ y -> PSafe false x.
Proof. intros C F U. apply (pprefix_safe _ _ _ _ false _ C). intros A. apply (push_verdict _ _ _ _ false _ C) in A. apply (mixed_exactly _ C F) in A as (p & n & T & N). exact (N (U _ _ T)). Qed.
(** With the server writing its own, only the time of a response to the
    client's own request is left. *)
Theorem timing_exactly rt : PC rt -> By_filing rt -> Sends_own rt ->
  (PDesync false rt <-> exists p n k t0, Takes rt p n /\ Octet rt p k /\ Made rt k (Some n) t0 /\ own_id n = Client /\ ~ Begun2 n (conn t0)).
Proof.
  intros C F S. pose proof C as ((s & R) & _). pose proof (proj2 (sends_own _ _ R) S) as O. rewrite (mixed_exactly _ C F). split.
  - intros (p & n & T & N). destruct (octet_dec rt p) as [(k & i & Sp)|No]; [|destruct N; intros k src t0 Ok; destruct No; now exists k]. pose proof (p_filed _ _ _ _ _ _ R (pc_co _ _ _ _ _ C Client) Sp (F _ _ T)) as ->.
    destruct (p_made _ _ _ _ R (ex_intro _ i Sp)) as (src & t0 & M). pose proof (O _ _ _ _ _ Sp M) as ->. exists p, i, k, t0. split; [exact T|]. split; [now exists i|]. split; [exact M|].
    assert (Q : ~ (own_id i = Client -> Begun2 i (conn t0))). { intros H. apply N. intros k' src t1 O' M'. pose proof (octet_one _ _ _ _ (ex_intro _ i Sp) O') as <-. destruct (made_one _ _ _ _ _ _ M M') as [<- <-]. auto. }
    destruct (own_id i); [split; [reflexivity|]; intros B; apply Q; auto|destruct Q; discriminate].
  - intros (p & n & k & t0 & T & Ok & M & W & B). exists p, n. split; [exact T|]. intros U. exact (B (proj2 (U _ _ _ Ok M) W)).
Qed.
(** Where only pushed responses are used, no condition on time is left. *)
Corollary push_untimed rt : PC rt -> By_filing rt -> Sends_own rt -> (forall p n, Takes rt p n -> own_id n = Server) -> forall x y, rt = x ++ y -> PSafe false x.
Proof.
  intros C F S W. apply (pprefix_safe _ _ _ _ false _ C). intros A. apply (push_verdict _ _ _ _ false _ C) in A. apply (timing_exactly _ C F S) in A as (p & n & k & t0 & T & _ & _ & Cl & _). rewrite (W _ _ T) in Cl. discriminate Cl.
Qed.
(** The guarantee, by what the server checks at each step. *)
Theorem serves_safe b rt : PC rt -> By_filing rt -> Serves b rt -> forall b', (b' = true -> b = true) -> forall x y, rt = x ++ y -> PSafe b' x.
Proof.
  intros C F V b' Bb. pose proof C as ((s & R) & C'). destruct b'.
  - rewrite (Bb eq_refl) in V. destruct V as [M S]. exact (push_safe _ _ _ _ _ C F (proj2 (sends_own _ _ R) S) (serves_founded _ M) true).
  - apply serves_late in V as [M S]. apply (pprefix_safe _ _ _ _ false _ C). intros A. apply (push_verdict _ _ _ _ false _ C) in A. apply (timing_exactly _ C F S) in A as (p & n & k & t0 & _ & _ & (t3 & E & _) & W & B).
    apply B. specialize (M _ _ _ E). unfold timely in M. rewrite W in M. rewrite E, conn_app in C'. exact (had_begun_p _ _ _ C' M).
Qed.
End Conform.

(** ** Servers *)
(** A duty that goes by what is seen, and that beginnings keep. *)
Section Duty.
Variable V : FSEarly.view.
Hypothesis L : Lawful V.
Variable D : list (v_ev V) -> Prop.
Hypothesis local : Local_duty V D.
Hypothesis front : forall a b, D (a ++ b) -> D a.
Hypothesis rest : forall h e, v_run V (h ++ [e]) -> v_act V e = false -> D h -> D (h ++ [e]).
Theorem duty_exact (P : list (v_ev V) -> Prop) : ((forall B, Good V D B -> forall h, B h -> P h) <-> forall h, v_run V h -> D h -> P h) /\
  ((forall B, Good V D B -> One_way V B -> forall h, B h -> P h) <-> forall h, v_run V h -> D h -> P h).
Proof.
  assert (A : forall h, v_run V h -> (Always V (Shadow V D) h <-> D h)).
  { intros h R. split; [intros A; exact (A h [] (eq_sym (app_nil_r h)) h R eq_refl)|]. intros H a b E. rewrite E in H, R. apply (shadow_local V D a local (lw_front _ L _ _ R)). exact (front _ _ H). }
  destruct (over_exact V L D P (local_stable V L D local rest)) as [O1 O2]. rewrite O1, O2. split; split; intros H h R Q; apply (H h R); now apply A.
Qed.
Theorem duty_served h : v_run V h -> D h -> exists B, Good V D B /\ One_way V B /\ B h.
Proof.
  intros R H. apply (served V L D h (local_stable V L D local rest) R). intros a b E. rewrite E in H, R. apply (shadow_local V D a local (lw_front _ L _ _ R)). exact (front _ _ H).
Qed.
End Duty.

Lemma good_less (V : FSEarly.view) (D D' : list (v_ev V) -> Prop) B : (forall h, D h -> D' h) -> Good V D B -> Good V D' B.
Proof. intros L (S & I & G). split; [exact S|]. split; [exact I|]. intros h H. exact (L _ (G _ H)). Qed.

(** *** By the connection *)
Lemma pend_front v r pol limit who a b : PEndConf v r pol limit who (a ++ b) -> PEndConf v r pol limit who a.
Proof.
  intros ((q & B) & F & D & Lv). split; [exact (pbehaves_front _ _ _ _ _ _ B)|]. split; [|split; [|exact (level_front _ _ _ Lv)]].
  - unfold pflow_of in *. rewrite pflow_app in F. match type of F with context [pflow_run r who ?f a] => destruct (pflow_run r who f a) end; auto.
  - unfold pctl_of in *. destruct (pctl_run who [] [] ctl0 (a ++ b)) as [d|] eqn:E; [|discriminate D]. apply pctl_app in E as (d0 & ->). reflexivity.
Qed.
Definition pends v r pol limit (t : list iev) : Prop := PEndConf (v Server) (r Server) (pol Server) (limit Server) Server (ownt Server t).
Definition pendc v r pol limit (t : list iev) : Prop := PEndConf (v Client) (r Client) (pol Client) (limit Client) Client (ownt Client t).
Lemma pconf_ends v r pol limit t : PConf v r pol limit t <-> runs2 t /\ pends v r pol limit t /\ pendc v r pol limit t.
Proof. split; [intros (R & C); split; [exact R|split; apply C]|intros (R & S & C); split; [exact R|intros []; assumption]]. Qed.
(** An independent server that conforms, pushes and all. *)
Definition PKept v r pol limit (B : list iev -> Prop) : Prop := Good view2 (pends v r pol limit) B.
Theorem pservers_exact v r pol limit P : (forall B, PKept v r pol limit B -> forall t, B t -> pendc v r pol limit t -> P t) <-> forall t, PConf v r pol limit t -> P t.
Proof.
  unfold PKept. rewrite (proj1 (duty_exact view2 view2_lawful (pends v r pol limit) ltac:(
    intros h h' _ _ E H; cbn in E; unfold pends in *; rewrite own_seen, E, <- own_seen; exact H) ltac:(
    intros a b H; unfold pends in *; rewrite FSH2Local.own_app in H; exact (pend_front _ _ _ _ _ _ _ H)) ltac:(
    intros h e _ A H; unfold pends in *; now rewrite own_still) (fun t => pendc v r pol limit t -> P t))).
  split; intros H t; [intros C; apply pconf_ends in C as (R & S & C); exact (H t R S C)|intros R S C; apply H, pconf_ends; auto].
Qed.

(** *** With what it makes *)
(** The making of a response, and which response a frame is of, are acts
    of the server. *)
Inductive rsight := Given (a : sight2) | Mine_ (e : rev2).
Definition ractb (e : rev2) : bool := match e with RMake _ => true | RSay _ e | ROf e => act2 e | RTake _ _ => false end.
Definition rsees (s : ist) (e : rev2) : list rsight := if ractb e then [Mine_ e] else match e with RSay _ e | ROf e => map Given (sees s e) | _ => [] end.
Fixpoint rseen_from (c : list iev) (t : list rev2) : list rsight := match t with [] => [] | e :: t => rsees (state2 c) e ++ rseen_from (c ++ wire1 e) t end.
Definition rseen (t : list rev2) : list rsight := rseen_from [] t.
Lemma rseen_snoc t e : rseen (t ++ [e]) = rseen t ++ rsees (state2 (conn t)) e.
Proof.
  unfold rseen. assert (G : forall c, rseen_from c (t ++ [e]) = rseen_from c t ++ rsees (state2 (c ++ conn t)) e); [|exact (G [])].
  induction t as [|x t IH]; intros c; [cbn; now rewrite !app_nil_r|]. cbn [app rseen_from]. rewrite IH, app_assoc. change (conn (x :: t)) with (wire1 x ++ conn t). now rewrite (app_assoc c).
Qed.
Definition rmine (a : rsight) : bool := match a with Mine_ _ => true | _ => false end.
Definition rruns (t : list rev2) : Prop := exists s, PRun t s.
Definition viewr : FSEarly.view := View rev2 rsight rruns ractb rseen Mine_ rmine.
Theorem viewr_lawful : Lawful viewr.
Proof.
  constructor; cbn [viewr v_run v_act v_seen v_did v_mine].
  - exists ist0. constructor.
  - intros a b (s & R). exact (prun_front _ _ _ R).
  - reflexivity.
  - intros h e _ A. rewrite rseen_snoc. unfold rsees. now rewrite A.
  - intros h e _ A. rewrite rseen_snoc. unfold rsees. rewrite A. destruct e as [src|k e|e|p n]; [discriminate A| | |left; apply app_nil_r]; cbn [ractb] in A; unfold sees; rewrite A;
      destruct e as [w tx x|w m|[] m|w tx x kp|w y|w|[] z|w]; try (left; apply app_nil_r); right; eexists; split; reflexivity.
  - reflexivity.
Qed.
Definition rdid (l : list rsight) : list rev2 := flat_map (fun a => match a with Mine_ e => [e] | _ => [] end) l.
Theorem racts_seen t : rdid (rseen t) = filter ractb t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. unfold rdid in *. rewrite rseen_snoc, flat_map_app, IH, filter_app. f_equal. cbn [filter]. unfold rsees. destruct (ractb e); [reflexivity|]. destruct e as [src|k e|e|p n]; try reflexivity; destruct (sees _ e); try reflexivity; cbn; induction l; auto.
Qed.
Lemma ract_conn t : conn (filter ractb t) = filter act2 (conn t).
Proof. induction t as [|e t IH]; [reflexivity|]. change (conn (e :: t)) with (wire1 e ++ conn t). rewrite filter_app, <- IH. destruct e as [src|k e|e|p n]; cbn [filter ractb wire1]; try reflexivity; destruct (act2 e); reflexivity. Qed.
Lemma own_acts c : ownt Server (filter act2 c) = ownt Server c.
Proof. unfold FSH2Local.own. induction c as [|e c IH]; [reflexivity|]. cbn [filter]. destruct (HFXH2Into.by_ Server e) eqn:B; [rewrite (by_act _ B); cbn [filter]; now rewrite B, IH|]. destruct (act2 e); cbn [filter]; rewrite ?B; exact IH. Qed.
Lemma read_acts c : iread Server (filter act2 c) = iread Server c.
Proof. induction c as [|e c IH]; [reflexivity|]. change (e :: c) with ([e] ++ c). rewrite filter_app, !iread_app, IH. f_equal. destruct e as [[] tx x|[] m|[] m|[] tx x kp|[] y|[]|[] z|[]]; reflexivity. Qed.
Lemma promised_acts q c : Promised q (filter act2 c) <-> Promised q c.
Proof. split; intros (i & txt & fs & I); exists i, txt, fs; [now apply filter_In in I|apply filter_In; split; [exact I|reflexivity]]. Qed.
Lemma serves_acts b t : Serves b (filter ractb t) <-> Serves b t.
Proof. apply serves_filter; try reflexivity; intros l j; rewrite ract_conn; [|apply promised_acts]. unfold had2, took2. change (other (from_ true)) with Server. now rewrite read_acts. Qed.

(** What is asked of the server: that it conforms, and [Serves]. *)
Definition rduty (b : bool) v r pol limit (t : list rev2) : Prop := pends v r pol limit (conn t) /\ Serves b t.
Lemma rduty_acts b v r pol limit t : rduty b v r pol limit (filter ractb t) <-> rduty b v r pol limit t.
Proof. unfold rduty, pends. now rewrite serves_acts, ract_conn, own_acts. Qed.
Lemma rduty_local b v r pol limit : Local_duty viewr (rduty b v r pol limit).
Proof. intros h h' _ _ E H. cbn in E. apply rduty_acts. apply rduty_acts in H. now rewrite <- racts_seen, E, racts_seen. Qed.
Lemma rduty_front b v r pol limit x y : rduty b v r pol limit (x ++ y) -> rduty b v r pol limit x.
Proof. intros (C & S). split; [|exact (serves_front _ _ _ S)]. unfold pends in *. rewrite conn_app, FSH2Local.own_app in C. exact (pend_front _ _ _ _ _ _ _ C). Qed.
Lemma rduty_rest b v r pol limit h e : ractb e = false -> rduty b v r pol limit h -> rduty b v r pol limit (h ++ [e]).
Proof. intros A H. apply rduty_acts. rewrite filter_app. cbn [filter]. rewrite A, app_nil_r. now apply rduty_acts. Qed.
Definition RKept (b : bool) v r pol limit (B : list rev2 -> Prop) : Prop := Good viewr (rduty b v r pol limit) B.
(** The client's part: it conforms, and goes by the stream. *)
Definition rclient v r pol limit (t : list rev2) : Prop := pendc v r pol limit (conn t) /\ By_filing t.
Theorem rservers_exact b v r pol limit P : (forall B, RKept b v r pol limit B -> forall t, B t -> rclient v r pol limit t -> P t) <->
  forall t, PConf21 v r pol limit t -> By_filing t -> Serves b t -> P t.
Proof.
  unfold RKept. rewrite (proj1 (duty_exact viewr viewr_lawful (rduty b v r pol limit) (rduty_local _ _ _ _ _) (rduty_front _ _ _ _ _) (fun h e _ => rduty_rest _ _ _ _ _ h e) (fun t => rclient v r pol limit t -> P t))). split.
  - intros H t (R & C) F S. apply pconf_ends in C as (_ & C1 & C2). exact (H t R (conj C1 S) (conj C2 F)).
  - intros H t R (C1 & S) (C2 & F). apply H; auto. split; [exact R|]. apply pconf_ends. split; [|auto]. destruct R as (s & R). exists s. exact (prun_i _ _ R).
Qed.
(** Each such execution is one of a server that is independent, always
    conforms, always does this, and has no choice left. *)
Theorem rserved b v r pol limit t : PConf21 v r pol limit t -> Serves b t -> exists B, RKept b v r pol limit B /\ One_way viewr B /\ B t.
Proof.
  intros (R & C) S. apply pconf_ends in C as (_ & C & _). exact (duty_served viewr viewr_lawful (rduty b v r pol limit) (rduty_local _ _ _ _ _) (rduty_front _ _ _ _ _) (fun h e _ => rduty_rest _ _ _ _ _ h e) t R (conj C S)).
Qed.
(** In the earlier reading, if [b], and in the later. *)
Theorem push_servers_safe b v r pol limit B : RKept b v r pol limit B -> forall t, B t -> rclient v r pol limit t -> forall b', (b' = true -> b = true) -> forall x y, t = x ++ y -> PSafe b' x.
Proof. revert B. apply (rservers_exact b v r pol limit (fun t => forall b', (b' = true -> b = true) -> forall x y, t = x ++ y -> PSafe b' x)). intros t C F S. exact (serves_safe _ _ _ _ b t C F S). Qed.
(** [SKH2Duty.servers_safe], with pushes: the server is taken by its
    connection, and any record of it that keeps the conditions. *)
Theorem push_conn_servers v r pol limit B : PKept v r pol limit B -> forall t, B t -> pendc v r pol limit t ->
  forall rt s, conn rt = t -> PRun rt s -> By_filing rt -> Serves false rt -> forall x y, rt = x ++ y -> PSafe false x.
Proof.
  revert B. apply (pservers_exact v r pol limit (fun t => forall rt s, conn rt = t -> PRun rt s -> By_filing rt -> Serves false rt -> forall x y, rt = x ++ y -> PSafe false x)).
  intros t C rt s E R F S. refine (serves_safe v r pol limit false rt _ F S false ltac:(discriminate)). split; [now exists s|now rewrite E].
Qed.

(** ** Every connection has a record that meets them *)
Theorem bind_serves b v r pol limit c : PConf v r pol limit c -> Serves b (SKH2Bind.bindw 0 c).
Proof.
  intros C. assert (G : forall a d, c = a ++ d -> Serves b (SKH2Bind.bindw 0 a)); [|exact (G c [] (eq_sym (app_nil_r c)))]. induction a as [|e a IH] using rev_ind; intros d E; [split; [intros [|? ?] j t3 Q; discriminate Q|intros [|? ?] k txt x c0 i kd Q; discriminate Q]|].
  rewrite <- app_assoc in E. specialize (IH _ E). rewrite SKH2Bind.bindw_app. cbn [SKH2Bind.bindw Nat.add]. destruct (carries2 e) eqn:Cr; [|apply serves_step; split; [exact IH|exact I]].
  change [RMake (SKH2Bind.src_of e); RSay (carried a) e] with ([RMake (SKH2Bind.src_of e)] ++ [RSay (carried a) e]). rewrite app_assoc. apply serves_step. split; [apply serves_step; split; [exact IH|]|].
  - destruct (SKH2Bind.src_of e) as [j|] eqn:Sr; [|exact I]. cbn [step_ok]. rewrite SKH2Bind.bindw_conn. destruct e as [[] [|y txt] x| | | | | | |]; try discriminate Sr. cbn in Sr. destruct (kind_of x) as [[i kd]|] eqn:K; [|discriminate Sr]. injection Sr as <-.
    rewrite E in C. pose proof (said_by_owner _ _ _ _ _ _ _ _ _ _ C K) as H. unfold timely. destruct (own_id i); auto.
  - destruct e as [[] [|y txt] x| | | | | | |]; try exact I. cbn [step_ok]. destruct (kind_of x) as [[i kd]|] eqn:K; [|exact I].
    rewrite makes_app, SKH2Bind.bindw_makes, nth_error_app2, length_map by (rewrite length_map; unfold carried; lia). unfold carried. rewrite Nat.sub_diag. cbn. now rewrite K.
Qed.
Theorem push_every_conn v r pol limit c : PConf v r pol limit c -> exists rt, conn rt = c /\ PConf21 v r pol limit rt /\ Serves true rt /\ exists B, RKept true v r pol limit B /\ One_way viewr B /\ B rt.
Proof.
  intros C. exists (SKH2Bind.bindw 0 c). assert (E : conn (SKH2Bind.bindw 0 c) = c) by apply SKH2Bind.bindw_conn. pose proof (bind_serves true _ _ _ _ _ C) as S.
  assert (Cf : PConf21 v r pol limit (SKH2Bind.bindw 0 c)) by (split; [destruct C as ((s & R) & _); exists s; apply prun_wide; exact (SKH2Bind.bindw_run _ _ R)|now rewrite E]). split; [exact E|]. split; [exact Cf|]. split; [exact S|]. exact (rserved _ _ _ _ _ _ Cf S).
Qed.

(** *** And the client uses what it will *)
(** The client uses an octet that it has just read, for the request of the
    stream that it came on, where [U] says so. *)
Definition uses_at (U : nat -> bool) (a : list iev) (e : iev) : list rev2 := match e with
  | IRead Client txt (Some (i, _)) _ => map (fun p => RTake p i) (filter (fun p => U p && TRMade2Ex.heldb (took2 (a ++ [e]) false) i p) (seq (len (octets (iread Client a))) (len txt))) | _ => [] end.
Fixpoint usew (U : nat -> bool) (a : list iev) (k : nat) (c : list iev) : list rev2 := match c with [] => []
  | e :: c => (if carries2 e then [RMake (SKH2Bind.src_of e); RSay k e] else [ROf e]) ++ uses_at U a e ++ usew U (a ++ [e]) (if carries2 e then S k else k) c end.
Lemma usew_app U c c' : forall a k, usew U a k (c ++ c') = usew U a k c ++ usew U (a ++ c) (k + carried c) c'.
Proof.
  unfold carried. induction c as [|e c IH]; intros a k; [cbn; now rewrite Nat.add_0_r, app_nil_r|]. cbn [app usew filter]. rewrite IH, <- !app_assoc. cbn [app]. destruct (carries2 e); [|reflexivity]. cbn [List.length]. now rewrite Nat.add_succ_r.
Qed.
Lemma uses_take U a e x : In x (uses_at U a e) -> exists p i, x = RTake p i /\ U p = true /\ Held (took2 (a ++ [e]) false) false i p.
Proof.
  intros I. destruct e as [w tx y|w m|w m|[] txt [[i y]|] kp|w y|w|w z|w]; try destruct I. cbn [uses_at] in I. apply in_map_iff in I as (p & <- & I). apply filter_In in I as [_ H]. apply andb_true_iff in H as [H1 H2]. exists p, i. split; [reflexivity|]. split; [exact H1|exact (TRMade2Ex.heldb_ok _ _ _ H2)].
Qed.
Lemma takes_strip l : (forall x, In x l -> exists p i, x = RTake p i) -> strip l = [] /\ conn l = [] /\ makes l = [].
Proof. induction l as [|x l IH]; intros H; [auto|]. destruct (H x (or_introl eq_refl)) as (p & i & ->). exact (IH (fun y I => H y (or_intror I))). Qed.
Lemma uses_none U a e : strip (uses_at U a e) = [] /\ conn (uses_at U a e) = [] /\ makes (uses_at U a e) = [].
Proof. apply takes_strip. intros x I. apply uses_take in I as (p & i & -> & _). eauto. Qed.
Lemma usew_strip U c : forall a k, strip (usew U a k c) = SKH2Bind.bindw k c.
Proof.
  induction c as [|e c IH]; intros a k; [reflexivity|]. cbn [usew SKH2Bind.bindw]. pose proof (proj1 (uses_none U a e)) as Z. unfold strip in *. rewrite !filter_app, IH, Z. destruct (carries2 e); reflexivity.
Qed.
Lemma usew_conn U c : conn (usew U [] 0 c) = c.
Proof. rewrite <- strip_conn, usew_strip. apply SKH2Bind.bindw_conn. Qed.
Lemma usew_takes U c p n : In (RTake p n) (usew U [] 0 c) <-> exists a e d, c = a ++ e :: d /\ In (RTake p n) (uses_at U a e).
Proof.
  assert (G : forall c a k, In (RTake p n) (usew U a k c) <-> exists a' e d, c = a' ++ e :: d /\ In (RTake p n) (uses_at U (a ++ a') e)); [|exact (G c [] 0)]. clear c. induction c as [|e c IH]; intros a k; [split; [intros []|intros ([|? ?] & ? & ? & E & _); discriminate E]|]. cbn [usew]. rewrite !in_app_iff, IH. split.
  - intros [I|[I|(a' & e' & d & -> & I)]]; [destruct (carries2 e); cbn in I; intuition discriminate|exists [], e, c; rewrite app_nil_r; auto|]. exists (e :: a'), e', d. split; [reflexivity|]. now rewrite <- app_assoc in I.
  - intros ([|e0 a'] & e' & d & E & I); injection E as -> ->; [rewrite app_nil_r in I; auto|]. right. right. exists a', e', d. split; [reflexivity|]. now rewrite <- app_assoc.
Qed.
Lemma read_at c : forall l1 txt x l2, iread Client c = l1 ++ (txt, x) :: l2 -> exists c1 kp c2, c = c1 ++ IRead Client txt x kp :: c2 /\ iread Client c1 = l1.
Proof.
  induction c as [|e c IH]; intros l1 txt x l2 E; [destruct l1; discriminate E|]. change (e :: c) with ([e] ++ c) in E. rewrite iread_app in E.
  assert (Skip : iread Client [e] = [] -> exists c1 kp c2, e :: c = c1 ++ IRead Client txt x kp :: c2 /\ iread Client c1 = l1).
  { intros Z. rewrite Z in E. destruct (IH _ _ _ _ E) as (c1 & kp & c2 & -> & <-). exists (e :: c1), kp, c2. split; [reflexivity|]. change (e :: c1) with ([e] ++ c1). now rewrite iread_app, Z. }
  destruct e as [w tx y|w m|w m|[] tx y kp|w y|w|w b|w]; try (now apply Skip). change (iread Client [IRead Client tx y kp]) with [(tx, y)] in E. destruct l1 as [|q l1]; [injection E as -> -> _; exists [], kp, c; auto|]. injection E as <- E. destruct (IH _ _ _ _ E) as (c1 & kp' & c2 & -> & <-). exists (IRead Client tx y kp :: c1), kp', c2. auto.
Qed.
(** Exactly the octets that it holds and that [U] has. *)
Theorem usew_all U c p n : In (RTake p n) (usew U [] 0 c) <-> U p = true /\ Held (took2 c false) false n p.
Proof.
  rewrite usew_takes. split.
  - intros (a & e & d & -> & I). apply uses_take in I as (p' & i & [= <- <-] & Up & H). split; [exact Up|]. change (e :: d) with ([e] ++ d). rewrite app_assoc. exact (proj2 (took2_stays (a ++ [e]) d (n, false) p n (conj eq_refl H))).
  - intros [Up H]. pose proof H as (m & a0 & z & I & J & L). destruct (mess_kind _ _ _ I _ _ J) as (im & f & K). apply own_in in K. change (took2 c false) with (frames_of 0 (iread Client c)) in K. apply frame_there in K as (l1 & txt & x & l2 & E & K & Ea & Ez).
    apply read_at in E as (c1 & kp & c2 & -> & <-). exists c1, (IRead Client txt x kp), c2. split; [reflexivity|].
    assert (Kx : exists y, x = Some (n, y)) by (destruct x as [[i [[[f0|pr] fs|f0 d w|]| |g]]|]; cbn in K; try discriminate K; injection K as <- _; eauto). destruct Kx as (y & ->). cbn [uses_at]. apply in_map_iff. exists p. split; [reflexivity|]. apply filter_In. split; [apply in_seq; lia|]. rewrite Up. cbn [andb].
    change (IRead Client txt (Some (n, y)) kp :: c2) with ([IRead Client txt (Some (n, y)) kp] ++ c2) in H. rewrite app_assoc in H. unfold took2 in H. rewrite iread_app in H. apply held_same in H.
    + destruct H as (m' & a' & z' & I' & J' & L'). unfold TRMade2Ex.heldb. apply existsb_exists. exists m'. split; [exact I'|]. apply existsb_exists. exists (a', z'). split; [exact J'|]. cbn. apply andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia.
    + change (other (from_ false)) with Client. rewrite iread_app, octets_app, length_app. change (octets (iread Client [IRead Client txt (Some (n, y)) kp])) with (txt ++ []). rewrite app_nil_r. lia.
Qed.
Lemma held_request v r pol limit c n p : PConf v r pol limit c -> Held (took2 c false) false n p -> Begun2 n c \/ Told n c.
Proof.
  intros C H. pose proof H as (m & a & z & I & J & _). destruct (mess_kind _ _ _ I _ _ J) as (im & f & K). apply own_in in K. change (took2 c false) with (frames_of 0 (iread Client c)) in K. apply frame_there in K as (l1 & txt & x & l2 & E & K & _ & _).
  apply read_at in E as (c1 & kp & c2 & Ec & _). assert (Ir : In (IRead Client txt x kp) c) by (rewrite Ec; apply in_or_app; right; now left). destruct (read_in _ _ _ _ _ Ir (pconf_consistent _ _ _ _ _ C Client)) as (txt' & Is). apply in_split in Is as (d1 & d2 & Ed).
  pose proof C as C'. rewrite Ed in C'. destruct (said_standing _ _ _ _ _ _ _ _ _ _ C' K) as [Q|Q].
  - left. rewrite Ed. apply begun_stays. exact (had_begun_p _ _ _ _ _ _ _ C' Q).
  - right. refine (held_told _ _ _ _ _ _ _ C _ H). rewrite Ed. now apply promised_more.
Qed.
Lemma takes_run t s l : PRun t s -> live2 s -> (forall x, In x l -> exists p i, x = RTake p i /\ Held (took2 (conn t) false) false i p /\ (Begun2 i (conn t) \/ Told i (conn t))) -> PRun (t ++ l) s.
Proof.
  intros R Lv. induction l as [|x l IH] using rev_ind; intros H; [now rewrite app_nil_r|]. assert (H0 : forall y, In y l -> exists p i, y = RTake p i /\ Held (took2 (conn t) false) false i p /\ (Begun2 i (conn t) \/ Told i (conn t))) by (intros y I; apply H, in_or_app; now left).
  rewrite app_assoc. destruct (H x) as (p & i & -> & Q & Rq); [apply in_or_app; right; now left|]. assert (Z : conn (t ++ l) = conn t) by (rewrite conn_app, (proj1 (proj2 (takes_strip l ltac:(intros y I; destruct (H0 y I) as (p' & i' & -> & _); eauto)))); apply app_nil_r).
  constructor; [exact (IH H0)|exact Lv|exists i; now rewrite Z|now rewrite Z].
Qed.
Lemma usew_run U v r pol limit c s : PConf v r pol limit c -> IRun c s -> PRun (usew U [] 0 c) s.
Proof.
  intros C R. revert C. induction R as [|c s e s' R IH St]; intros C; [constructor|]. specialize (IH (pconf_front _ _ _ _ _ _ C)). rewrite usew_app. cbn [usew app Nat.add]. rewrite app_nil_r, app_assoc.
  set (h := if carries2 e then _ else _). assert (Rh : PRun (usew U [] 0 c ++ h) s').
  { unfold h. destruct (carries2 e) eqn:Cr; [|exact (PR_of _ _ _ _ IH St Cr)]. change [RMake (SKH2Bind.src_of e); RSay (carried c) e] with ([RMake (SKH2Bind.src_of e)] ++ [RSay (carried c) e]). rewrite app_assoc. refine (PR_say _ _ _ _ _ _ St Cr _).
    - constructor; [exact IH|]. destruct St; try discriminate Cr. destruct who; [discriminate Cr|assumption].
    - rewrite makes_app, length_app, <- strip_makes, usew_strip, SKH2Bind.bindw_makes, length_map. unfold carried. cbn. lia. }
  assert (Ch : conn (usew U [] 0 c ++ h) = c ++ [e]) by (rewrite conn_app, usew_conn; f_equal; unfold h; destruct (carries2 e); reflexivity).
  destruct (uses_at U c e) as [|x0 l0] eqn:Us; [now rewrite app_nil_r|]. rewrite <- Us. apply takes_run; [exact Rh| |].
  - right. destruct e as [w tx y|w m|w m|[] txt y kp|w y|w|w z|w]; try discriminate Us. inversion St; subst. assumption.
  - intros x I. apply uses_take in I as (p & i & -> & _ & H). exists p, i. split; [reflexivity|]. rewrite Ch. split; [exact H|exact (held_request _ _ _ _ _ _ _ C H)].
Qed.
(** Of each connection, and whatever part the client uses of what it
    holds. *)
Theorem push_every_use U v r pol limit c : PConf v r pol limit c -> exists rt, conn rt = c /\ PConf21 v r pol limit rt /\ Serves true rt /\ By_filing rt /\
  (forall p n, Takes rt p n <-> U p = true /\ Held (took2 c false) false n p) /\ (exists B, RKept true v r pol limit B /\ One_way viewr B /\ B rt) /\ forall b x y, rt = x ++ y -> PSafe b x.
Proof.
  intros C. exists (usew U [] 0 c). pose proof (usew_conn U c) as E. assert (S : Serves true (usew U [] 0 c)) by (apply serves_strip; rewrite usew_strip; exact (bind_serves _ _ _ _ _ _ C)).
  assert (Cf : PConf21 v r pol limit (usew U [] 0 c)) by (split; [pose proof C as ((s & R) & _); exists s; exact (usew_run _ _ _ _ _ _ _ C R)|now rewrite E]).
  assert (F : By_filing (usew U [] 0 c)) by (intros p n T; rewrite E; exact (proj2 (proj1 (usew_all U c p n) T))).
  split; [exact E|]. split; [exact Cf|]. split; [exact S|]. split; [exact F|]. split; [exact (usew_all U c)|]. split; [exact (rserved _ _ _ _ _ _ Cf S)|]. intros b. exact (serves_safe _ _ _ _ true _ Cf F S b (fun _ => eq_refl)).
Qed.

(** ** Without pushes *)
(** [SKH2Duty.servers_safe]'s case of [Grounded2], from the above. *)
Theorem old_again v r pol limit rt : FSH2Use.Conf21 v r pol limit rt -> Pushless (conn rt) -> By_filing rt -> Own_source rt -> Grounded2 rt -> forall x y, rt = x ++ y -> SKH2Duty.Safe2 x.
Proof.
  intros ((s & R) & C) N F O G x y E. assert (Cp : PConf21 v r pol limit rt) by (split; [exists s; now apply prun_wide|now apply pconf_old]).
  destruct (serves_safe _ _ _ _ false rt Cp F (conj (grounded_makes _ G) (proj1 (sends_own _ _ (prun_wide _ _ R)) O)) false ltac:(discriminate) x y E) as [D P]. split; [|exact P]. intros Q. apply D. rewrite E in R. destruct (SKH2Duty.rrun_front _ _ _ R) as (s0 & R0).
  apply (old_exact false _ _ R0); [|exact Q]. intros q (i & txt & fs & I). destruct (N (ISay Server txt (Some (i, Promise_ q fs)))) as [Z _]; [rewrite E, conn_app; apply in_or_app; now left|discriminate Z].
Qed.
