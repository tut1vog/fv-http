(** * SD-2.1-A (file TRMade3Ex): the executions

    The connection of the first part is [HSH3Core.mix_c], as it is: two
    requests, answered in the opposite order, both ends within the domain
    of HS ([HSH3Fit.H3Fit]).  SD 2.0 has the core of it and no desync
    ([HSH3Safe.mix_verdict]).  The server has read a frame of each request
    before it makes any response.  What the responses were made for and
    what the client used them for is put next to it:

    - [normal_fine]: each for its own.  No desync, and the core holds;
    - [other_seen]: the response on stream 0 was made for the request on
      stream 4 and is used for that on stream 0; [none_seen]: it was made
      for none; [late_seen]: it names a request that the client had not
      begun when it was made.  Each is a desync and breaks the core, on the
      connection that SD 2.0 has no desync of;
    - [unused_fine]: made for none and never used: nothing is wrong;
    - [parts_seen]: the head of a response is of one made for request 0,
      and its content of one made for request 4.  By the source of the
      first octet nothing is wrong ([parts_start]);
    - [swapped_seen]: every response is on its own stream, and the client
      uses one for its other request.  SD 2.0 cannot put this on HTTP/3
      ([TRDesyncThree.by_stream]); [crossed_fine]: one made for request 4
      comes on stream 0 and is used for request 4.  That is no desync;
    - [frozen_loses]: so no property of the events of a connection says of
      all executions whether one is astray, and not of those either where
      every source was read before; the frozen facts are such.

    The connection of the second part is [early_c]: the request on stream 0
    is there, and that on stream 4 has come; the server answers on stream 0
    before anything of the request there is read.
    - [early_fine]: with a response made for the request on stream 0 there
      is no desync and the core holds; [early_old]: SD 2.0 has one;
    - [early_none]: with one made for none there is one;
    - [early_open]: where only what was read counts as evidence, the first
      is not settled, and that the core holds says nothing of it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec Response HFH3ControlWire HFH3Control HFH3Transport HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFXH3Free HFXH3Units HFXH3Life HFXBackH3 HXMade3 HSH3Dom HSH3Inst TRCommon TRGate TRConn3 TRDesync TRDesyncThree TRExact3 TRUnits TRUnits3 HSH3Core HSH3Mix HSH3Safe TRMade3.
From FvHttp Require Import HFXPairEx HFXH2PairEx TRVia3Ex.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Executions, checked *)
Definition mok_ (k : nat) (s : ist) (e : mev) : bool := match e with
  | MMake src => x_live s AtServer && match src with Some j => on_request j | None => true end
  | MPut n e => cok s e && carries e && (n <? k)
  | MConn e => cok s e && negb (carries e) end.
Definition mnext_ (s : ist) (e : mev) : ist := match e with MMake _ => s | MPut _ e | MConn e => cnext s e end.
Definition begunb (j : nat) (c : list cev) : bool := existsb (fun x => of_message (snd x)) (said AtClient j (xs c)).
Definition wok (t : list wev) (s : ist) (e : wev) : bool := match e with
  | WOf e => mok_ (len (makes (inner t))) s e
  | WTake i p n => x_live s AtClient && (i mod 4 =? 0) && (n mod 4 =? 0) && in_message 0 (heard AtClient i (xs (conn t))) p && begunb n (conn t) end.
Fixpoint wgo (t : list wev) (s : ist) (l : list wev) : option ist := match l with [] => Some s
  | e :: r => if wok t s e then wgo (t ++ [e]) (match e with WOf e => mnext_ s e | _ => s end) r else None end.
Lemma begunb_is j c : begunb j c = true <-> Begun j c.
Proof. unfold begunb. rewrite existsb_exists. reflexivity. Qed.
Lemma mok_run t s e : MRun t s -> mok_ (len (makes t)) s e = true -> MRun (t ++ [e]) (mnext_ s e).
Proof.
  intros M. destruct e as [src|n e|e]; cbn [mok_ mnext_]; rewrite ?andb_true_iff.
  - intros [A B]. constructor; [exact M|exact A|]. intros j ->. exact B.
  - intros [[A B] C]. exact (MR_put _ _ _ _ _ M (cok_step _ _ A) B (proj1 (Nat.ltb_lt _ _) C)).
  - intros [A B]. exact (MR_conn _ _ _ _ M (cok_step _ _ A) (proj1 (negb_true_iff _) B)).
Qed.
Lemma wgo_run l : forall t s s', WRun t s -> wgo t s l = Some s' -> WRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s s' W G; cbn [wgo] in G; [injection G as <-; now rewrite app_nil_r|]. destruct (wok t s e) eqn:K; [|discriminate G]. change (e :: l) with ([e] ++ l). rewrite app_assoc. refine (IH _ _ _ _ G). destruct e as [e|i p n]; cbn [wok] in K.
  - exact (W_of _ _ _ _ W (mok_run _ _ _ (wrun_m _ _ W) K)).
  - rewrite !andb_true_iff in K. destruct K as ((((A & B) & C) & D) & E). exact (W_take _ _ _ _ _ W A (proj1 (Nat.eqb_eq _ _) B) (proj1 (Nat.eqb_eq _ _) C) (proj2 (in_message_dec _ _) D) (proj1 (begunb_is _ _) E)).
Qed.
Definition goes_w (l : list wev) : bool := match wgo [] ist0 l with Some _ => true | None => false end.
Lemma goes_run l : goes_w l = true -> exists s, WRun l s.
Proof. unfold goes_w. destruct (wgo [] ist0 l) as [s|] eqn:G; [|discriminate]. intros _. exists s. exact (wgo_run l [] ist0 s W_here G). Qed.

(** *** Whose an octet is *)
Fixpoint owner (i p a : nat) (m : list mev) : option nat := match m with [] => None
  | MPut k (CX (XSay AtServer j txt u fs)) :: r => if j =? i then if (a <=? p) && (p <? a + len txt) then Some k else owner i p (a + len txt) r else owner i p a r
  | MConn (CX (XSay AtServer j txt u fs)) :: r => owner i p (if j =? i then a + len txt else a) r
  | _ :: r => owner i p a r end.
Lemma say_len i j txt u fs : len (octets (said AtServer i (xs [CX (XSay AtServer j txt u fs)]))) = if j =? i then len txt else 0.
Proof. cbn. destruct (j =? i); cbn; [now rewrite app_nil_r|reflexivity]. Qed.
Lemma at_one i m0 e : at_octet i (under (m0 ++ [e])) = at_octet i (under m0) + match e with MPut _ (CX (XSay AtServer j txt _ _)) | MConn (CX (XSay AtServer j txt _ _)) => if j =? i then len txt else 0 | _ => 0 end.
Proof.
  rewrite under_app, at_octet_app. f_equal. destruct e as [src|k e|e]; [reflexivity| |]; (destruct e as [e|w x|w x]; [|reflexivity|reflexivity]); destruct e as [w j txt u fs| | | | | | | |]; try reflexivity; (destruct w; [reflexivity|exact (say_len i j txt u fs)]).
Qed.
Local Ltac go := match goal with K : _ -> Octet _ _ _ _, H : _ = Some _ |- _ => cbn [Nat.add] in K; rewrite ?Nat.add_0_r in K; exact (K H) end.
Lemma owner_ok i p k m : forall m0, owner i p (at_octet i (under m0)) m = Some k -> Octet (m0 ++ m) i p k.
Proof.
  induction m as [|e m IH]; intros m0 H; [discriminate H|]. change (e :: m) with ([e] ++ m). rewrite app_assoc.
  assert (K : owner i p (at_octet i (under (m0 ++ [e]))) m = Some k -> Octet ((m0 ++ [e]) ++ m) i p k) by apply IH. rewrite at_one in K.
  destruct e as [src|k' e|e]; [go| |]; (destruct e as [e|w x|w x]; [|go|go]); destruct e as [w j txt u fs| | | | | | | |]; try go; (destruct w; [go|]); cbn [owner] in H; destruct (j =? i) eqn:J; try go.
  destruct (_ && _) eqn:Q; [|go]. injection H as ->. apply Nat.eqb_eq in J as ->. apply andb_true_iff in Q as [Q1 Q2]. apply Nat.leb_le in Q1. apply Nat.ltb_lt in Q2. exists m0, txt, u, fs, m. split; [now rewrite <- app_assoc|lia].
Qed.
Fixpoint cause (c : list cev) (k : nat) (m : list mev) : option (option nat * list cev) := match m with [] => None
  | MMake src :: r => match k with 0 => Some (src, c) | S k => cause c k r end
  | MPut _ e :: r | MConn e :: r => cause (c ++ [e]) k r end.
Lemma cause_ok src c m : forall m0 k, cause (under m0) k m = Some (src, c) -> exists m1, Made (m0 ++ m) (len (makes m0) + k) src m1 /\ under m1 = c.
Proof.
  induction m as [|e m IH]; intros m0 k H; [discriminate H|]. pose proof (IH (m0 ++ [e])) as K. rewrite under_app, makes_app, length_app, <- app_assoc in K. cbn [app] in K. destruct e as [src'|n e|e]; cbn [cause] in H; cbn [under makes flat_map app List.length] in K; rewrite ?app_nil_r, ?Nat.add_0_r in K; try exact (K _ H).
  destruct k as [|k]; [|specialize (K _ H); now rewrite <- Nat.add_assoc in K]. injection H as -> <-. exists m0. split; [|reflexivity]. exists m. split; [reflexivity|lia].
Qed.
(** Whether the octet was made for that request. *)
Definition rightly (t : list wev) (i p n : nat) : option bool := match owner i p 0 (inner t) with None => None | Some k =>
  match cause [] k (inner t) with None => None | Some (Some j, c) => Some ((j =? n) && begunb n c) | Some (None, _) => Some false end end.
Lemma rightly_ok t i p n b : rightly t i p n = Some b -> exists k, Octet (inner t) i p k /\ (b = true <-> Right (inner t) k n).
Proof.
  unfold rightly. destruct (owner i p 0 (inner t)) as [k|] eqn:O; [|discriminate]. apply (owner_ok i p k (inner t) []) in O. destruct (cause [] k (inner t)) as [[src c]|] eqn:C; [|discriminate]. apply (cause_ok src c (inner t) [] k) in C as (m1 & K & <-). cbn [app makes flat_map List.length Nat.add] in K. intros H. exists k. split; [exact O|].
  assert (Q : Right (inner t) k n <-> src = Some n /\ Begun n (under m1)) by (split; [intros (m2 & K' & B); destruct (made_one _ _ _ _ _ _ K' K) as [<- <-]; auto|intros [-> B]; exists m1; auto]). rewrite Q.
  destruct src as [j|]; injection H as <-; [|split; [discriminate|intros [X _]; discriminate X]]. rewrite andb_true_iff, Nat.eqb_eq, begunb_is. split; intros [A B]; (split; [congruence|exact B]).
Qed.
Definition fine_ (t : list wev) : bool := forallb (fun e => match e with WTake i p n => match rightly t i p n with Some b => b | None => false end | _ => true end) t.
Lemma fine_ok t : fine_ t = true -> ~ Astray t.
Proof.
  intros F (i & p & n & k & T & O & N). pose proof (proj1 (forallb_forall _ _) F _ T) as Q. cbn in Q. destruct (rightly t i p n) as [b|] eqn:E; [|discriminate Q]. subst b. apply rightly_ok in E as (k' & O' & K). rewrite (octet_one _ _ _ _ _ O O') in N. apply N, K. reflexivity.
Qed.
Lemma astray_at t i p n : In (WTake i p n) t -> rightly t i p n = Some false -> Astray t.
Proof. intros T E. apply rightly_ok in E as (k & O & K). exists i, p, n, k. split; [exact T|]. split; [exact O|]. intros Rk. apply K in Rk. discriminate Rk. Qed.
Fixpoint groundb (c : list cev) (m : list mev) : bool := match m with [] => true
  | MMake (Some j) :: r => existsb (fun x => message_frame (snd x)) (heard AtServer j (xs c)) && groundb c r
  | MMake None :: r => groundb c r | MPut _ e :: r | MConn e :: r => groundb (c ++ [e]) r end.
Lemma groundb_ok m : forall m0, groundb (under m0) m = true -> forall m1 j m2, m = m1 ++ MMake (Some j) :: m2 -> Heard_of j (under (m0 ++ m1)).
Proof.
  induction m as [|e m IH]; intros m0 G m1 j m2 E; [destruct m1; discriminate E|]. destruct m1 as [|e1 m1]; injection E as -> E.
  - cbn [groundb] in G. apply andb_true_iff in G as [G _]. apply existsb_exists in G as (x & I & Q). rewrite app_nil_r. now exists x.
  - replace (m0 ++ e1 :: m1) with ((m0 ++ [e1]) ++ m1) by (now rewrite <- app_assoc). refine (IH (m0 ++ [e1]) _ m1 j m2 E). rewrite under_app. destruct e1 as [[i|]|k e|e]; cbn [groundb] in G; cbn [under flat_map app]; rewrite ?app_nil_r; [exact (proj2 (proj1 (andb_true_iff _ _) G))|exact G|exact G|exact G].
Qed.
Lemma grounded_ok m : groundb [] m = true -> Grounded m.
Proof. intros G m1 j m2 E. exact (groundb_ok m [] G m1 j m2 E). Qed.

(** ** Sources and uses, put next to a connection *)
Fixpoint label (g : nat -> nat -> nat) (c : list cev) (l : list cev) : list mev := match l with [] => []
  | e :: r => (if carries e then match e with CX (XSay _ i _ _ _) => MPut (g i (at_octet i c)) e | _ => MConn e end else MConn e) :: label g (c ++ [e]) r end.
Definition put_next (c : list cev) (at_ : nat) (g : nat -> nat -> nat) (srcs : list (option nat)) (uses : list wev) : list wev :=
  map WOf (label g [] (firstn at_ c) ++ map MMake srcs ++ label g (firstn at_ c) (skipn at_ c)) ++ uses.
Definition use (i z n : nat) : list wev := map (fun p => WTake i p n) (seq 0 z).

(** ** On the connection of HS663 *)
(** Response 0 is on stream 0, response 1 on stream 4. *)
Definition by_lane (i a : nat) : nat := if i =? 0 then 0 else 1.
(** The content on stream 0 is of response 1 too. *)
Definition mixed (i a : nat) : nat := if (i =? 0) && (a <? 6) then 0 else 1.
Definition mix_ := put_next mix_c 26.
Definition both_used : list wev := use 0 12 0 ++ use 4 5 4.
Definition normal := mix_ by_lane [Some 0; Some 4] both_used.
Definition other := mix_ by_lane [Some 4; Some 4] both_used.
Definition none_ := mix_ by_lane [None; Some 4] both_used.
Definition unused := mix_ by_lane [None; Some 4] (use 4 5 4).
Definition parts_ := mix_ mixed [Some 0; Some 4] both_used.
(** The responses are made before anything has happened. *)
Definition late := put_next mix_c 0 by_lane [Some 0; Some 4] both_used.
Lemma mix_ends : (exists s, CRun mix_c s) /\ (forall w, Sound3 w (xs mix_c)) /\ Prompted mix_c /\ Done_then mix_c.
Proof.
  destruct mix_is_a_connection as (s & R & E & Pr & Dt). split; [eauto|]. split; [|auto]. destruct mix_is_a_pair as (s1 & F). rewrite E. exact (sound3_from_fit _ _ _ _ _ _ F).
Qed.
(** With any sources and uses SD 2.0 says the same of it. *)
Theorem mix_says t s : WRun t s -> conn t = mix_c -> (Core (Facts t) <-> ~ Astray t) /\ (Desync_plus t <-> Astray t) /\ Core (Src3 (conn t)) /\ ~ Desync3 (conn t).
Proof.
  intros W E. destruct mix_ends as (_ & Sd & Pr & Dt). pose proof mix_one_way as Ow. pose proof mix_verdict as V. rewrite <- E in Sd, Pr, Dt, Ow, V. split; [exact (sound_verdict _ _ W Sd Pr Ow Dt)|]. split; [exact (sound_desync _ _ W Sd Pr)|exact V].
Qed.
Definition Seen (t : list wev) : Prop := (exists s, WRun t s) /\ conn t = mix_c /\ Astray t /\ Desync_plus t /\ ~ Core (Facts t) /\ Core (Src3 (conn t)) /\ ~ Desync3 (conn t).
Definition Calm (t : list wev) : Prop := (exists s, WRun t s) /\ conn t = mix_c /\ ~ Astray t /\ ~ Desync_plus t /\ Core (Facts t) /\ Core (Src3 (conn t)) /\ ~ Desync3 (conn t).
Lemma seen_by t : goes_w t = true -> conn t = mix_c -> Astray t -> Seen t.
Proof. intros G E A. destruct (goes_run _ G) as (s & W). destruct (mix_says _ _ W E) as (C & D & V). split; [eauto|]. split; [exact E|]. split; [exact A|]. split; [now apply D|]. split; [intros X; exact (proj1 C X A)|exact V]. Qed.
Lemma calm_by t : goes_w t = true -> conn t = mix_c -> ~ Astray t -> Calm t.
Proof. intros G E A. destruct (goes_run _ G) as (s & W). destruct (mix_says _ _ W E) as (C & D & V). split; [eauto|]. split; [exact E|]. split; [exact A|]. split; [intros X; exact (A (proj1 D X))|]. split; [exact (proj2 C A)|exact V]. Qed.
Theorem normal_fine : Calm normal /\ Grounded (inner normal) /\ By_stream normal.
Proof.
  split; [apply calm_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply fine_ok; vm_compute; reflexivity]|]. split; [apply grounded_ok; vm_compute; reflexivity|].
  intros i p n T. unfold Takes, normal, mix_, put_next in T. apply in_app_or in T as [T|T]; [apply in_map_iff in T as (x & X & _); discriminate X|]. unfold both_used, use in T. apply in_app_or in T as [T|T]; apply in_map_iff in T as (x & X & _); injection X as <- _ <-; reflexivity.
Qed.
Theorem other_seen : Seen other /\ Grounded (inner other).
Proof. split; [apply seen_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]]|apply grounded_ok; vm_compute; reflexivity]. Qed.
Theorem none_seen : Seen none_ /\ Grounded (inner none_).
Proof. split; [apply seen_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]]|apply grounded_ok; vm_compute; reflexivity]. Qed.
Theorem unused_fine : Calm unused /\ exists k, Octet (inner unused) 0 0 k /\ forall n, ~ Right (inner unused) k n.
Proof.
  split; [apply calm_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply fine_ok; vm_compute; reflexivity]|].
  assert (O : owner 0 0 0 (inner unused) = Some 0) by (vm_compute; reflexivity). exists 0. split; [exact (owner_ok 0 0 0 _ [] O)|]. intros n (m0 & K & _). destruct (cause [] 0 (inner unused)) as [[src c]|] eqn:C; [|vm_compute in C; discriminate C]. assert (src = None) as -> by (vm_compute in C; now injection C).
  apply (cause_ok _ _ (inner unused) [] 0) in C as (m1 & K' & _). destruct (made_one _ _ _ _ _ _ K K') as [X _]. discriminate X.
Qed.
(** The label on the response is that of [normal]. *)
Theorem late_seen : Seen late /\ makes (inner late) = makes (inner normal).
Proof. split; [apply seen_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]]|vm_compute; reflexivity]. Qed.
Theorem parts_seen : Seen parts_ /\ Grounded (inner parts_).
Proof. split; [apply seen_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 6 0); [vm_compute; tauto|vm_compute; reflexivity]]|apply grounded_ok; vm_compute; reflexivity]. Qed.
(** The client uses the response on stream 0 for its request on stream 4. *)
Definition swapped := mix_ by_lane [Some 0; Some 4] (use 0 12 4 ++ use 4 5 4).
Theorem swapped_seen : Seen swapped /\ Grounded (inner swapped) /\ Own_stream (inner swapped).
Proof.
  split; [apply seen_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply (astray_at _ 0 0 4); [vm_compute; tauto|vm_compute; reflexivity]]|]. split; [apply grounded_ok; vm_compute; reflexivity|].
  intros i a src (k & (m1 & txt & u & fs & m2 & E & A) & N). destruct mix_ends as ((s & R) & (Sd & _)).
  assert (K : k = by_lane i 0 /\ (i = 0 \/ i = 4)).
  { assert (I : In (MPut k (CX (XSay AtServer i txt u fs))) (inner swapped)) by (rewrite E; apply in_or_app; right; now left). vm_compute in I. clear - I. repeat match type of I with _ \/ _ => destruct I as [I|I]; [first [discriminate I|injection I; intros; subst; split; [reflexivity|auto]]|] end. destruct I. }
  destruct K as [-> [->| ->]]; vm_compute in N; now injection N.
Qed.
(** A response on the stream of one request, made for the other and used
    for that: the number of the stream does not enter. *)
Definition crossed_ := mix_ by_lane [Some 4; Some 4] (use 0 12 4 ++ use 4 5 4).
Theorem crossed_fine : Calm crossed_.
Proof. apply calm_by; [vm_compute; reflexivity|vm_compute; reflexivity|apply fine_ok; vm_compute; reflexivity]. Qed.
(** Message by message nothing is wrong in [parts_]. *)
Theorem parts_start : ~ Start_astray parts_.
Proof.
  intros (i & p & n & a & z & l & h & k & T & I & Lp & O & N). unfold Takes, parts_, mix_, put_next in T. apply in_app_or in T as [T|T]; [apply in_map_iff in T as (x & X & _); discriminate X|].
  assert (Q : (i = 0 /\ n = 0 \/ i = 4 /\ n = 4) /\ a = 0).
  { assert (E : i = 0 /\ n = 0 \/ i = 4 /\ n = 4) by (unfold both_used, use in T; apply in_app_or in T as [T|T]; apply in_map_iff in T as (x & X & _); injection X as <- _ <-; auto). split; [exact E|]. destruct E as [[-> ->]|[-> ->]]; vm_compute in I; destruct I as [I|[]]; now injection I. }
  destruct Q as [E ->]. assert (Y : rightly parts_ i 0 n = Some true) by (destruct E as [[-> ->]|[-> ->]]; vm_compute; reflexivity). apply rightly_ok in Y as (k' & O' & K). rewrite (octet_one _ _ _ _ _ O O') in N. apply N, K. reflexivity.
Qed.
(** Nothing that is said of the connection alone tells. *)
Theorem frozen_loses : forall P : list cev -> Prop, ~ (forall t s, WRun t s -> Grounded (inner t) -> (P (conn t) <-> Astray t)).
Proof.
  intros P H. destruct normal_fine as (((s & W) & E & A & _) & G & _), other_seen as (((s' & W') & E' & A' & _) & G'). apply A. apply (H _ _ W G). rewrite E, <- E'. now apply (H _ _ W' G').
Qed.
Corollary frozen_facts_lose : (forall f, Src3 (conn normal) f <-> Src3 (conn other) f) /\ ~ Astray normal /\ Astray other /\ ~ (forall f, Facts normal f <-> Facts other f).
Proof.
  destruct normal_fine as (((s & W) & E & A & _) & _), other_seen as (((s' & W') & E' & A' & _) & _). split; [intros f; now rewrite E, E'|]. split; [exact A|]. split; [exact A'|]. intros F. apply A. exact (proj2 (facts_keep _ _ _ _ W W' F) A').
Qed.

(** ** An answer before anything of the request is read *)
Definition early_c : list cev := say_q 0 x61 qa ++ say_q 4 x62 qb ++ get_q 4 x62 qb ++ [say_h 0; say_d 0; fin_ 0; come 0 10; get_h 0; dec_h 0; get_d 0; CEnd AtClient 0; CDone AtClient 0] ++ get_q 0 x61 qa.
Definition early_ (src : option nat) : list wev := put_next early_c 9 (fun _ _ => 0) [src] (use 0 10 0).
Lemma early_ends : (forall w, Sound3 w (xs early_c)) /\ Prompted early_c /\ One_way early_c /\ Done_then early_c /\ Full_frames early_c.
Proof.
  split; [intros []; sound3|]. split; [apply promptb_right; vm_compute; reflexivity|]. split; [one_way|]. split; [apply doneb_right; vm_compute; reflexivity|apply full_right; vm_compute; reflexivity].
Qed.
Lemma early_unasked : Unasked_at early_c 0 0.
Proof.
  exists (firstn 9 early_c). split.
  - eexists _, _, _, _. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity.
  - intros (x & I & _). vm_compute in I. exact I.
Qed.
(** SD 2.0 has a desync of it, whatever the response was made for. *)
Theorem early_old : Desync3 early_c /\ ~ Core (Src3 early_c).
Proof.
  destruct early_ends as (Sd & Pr & Ow & Dt & Ff). assert (R : CRun early_c (state_ early_c)) by (apply goes_; vm_compute; reflexivity).
  assert (D : Desync3 early_c); [|split; [exact D|intros C; exact (proj1 (src3_core _ _ R Ff Ow Dt) C D)]].
  apply old_is. right. right. right. pose (d := all_ early_c AtClient 0).
  assert (Dd : Decodes AtClient 0 (xs early_c) d). { intros j fs E. apply first_in in E as (x & I & Q). apply finds_is in Q as (sc & f & -> & S). eauto. }
  refine (DA_none _ (0, false) 0 10 Open_ 0 0 (T_put _ false 0 0 10 true false eq_refl _) _ (T_unasked _ 0 0 10 true false eq_refl _ early_unasked) (T_used _ 0 early_c [] d 0 10 true false 0 eq_refl (eq_sym (app_nil_r _)) Dd _ _)); try (vm_compute; tauto); lia.
Qed.
Lemma early_says src s : WRun (early_ src) s -> conn (early_ src) = early_c -> (Core (Facts (early_ src)) <-> ~ Astray (early_ src)) /\ (Desync_plus (early_ src) <-> Astray (early_ src)).
Proof. intros W E. destruct early_ends as (Sd & Pr & Ow & Dt & Ff). rewrite <- E in Sd, Pr, Ow, Dt. split; [exact (sound_verdict _ _ W Sd Pr Ow Dt)|exact (sound_desync _ _ W Sd Pr)]. Qed.
Theorem early_fine : (exists s, WRun (early_ (Some 0)) s) /\ conn (early_ (Some 0)) = early_c /\ ~ Astray (early_ (Some 0)) /\ ~ Desync_plus (early_ (Some 0)) /\ Core (Facts (early_ (Some 0))).
Proof.
  assert (G : goes_w (early_ (Some 0)) = true) by (vm_compute; reflexivity). destruct (goes_run _ G) as (s & W). assert (E : conn (early_ (Some 0)) = early_c) by (vm_compute; reflexivity). assert (A : ~ Astray (early_ (Some 0))) by (apply fine_ok; vm_compute; reflexivity).
  destruct (early_says _ _ W E) as [C D]. split; [eauto|]. split; [exact E|]. split; [exact A|]. split; [intros X; exact (A (proj1 D X))|exact (proj2 C A)].
Qed.
Theorem early_none : (exists s, WRun (early_ None) s) /\ conn (early_ None) = early_c /\ Astray (early_ None) /\ Desync_plus (early_ None) /\ ~ Core (Facts (early_ None)).
Proof.
  assert (G : goes_w (early_ None) = true) by (vm_compute; reflexivity). destruct (goes_run _ G) as (s & W). assert (E : conn (early_ None) = early_c) by (vm_compute; reflexivity). assert (A : Astray (early_ None)) by (apply (astray_at _ 0 0 0); [vm_compute; tauto|vm_compute; reflexivity]).
  destruct (early_says _ _ W E) as [C D]. split; [eauto|]. split; [exact E|]. split; [exact A|]. split; [now apply D|intros X; exact (proj1 C X A)].
Qed.
(** What the frozen extraction goes by does hold of [early_ None]: there
    the two say the same, and it is a desync for both. *)
Lemma used_in c s i p n : CRun c s -> (forall w, Sound3 w (xs c)) -> deeds3 c (Used ((i, false), p) n) -> n = i /\ exists a z l h, In (a, z, l, h) (msgs false false 0 (full3 c false i)) /\ a <= p < z.
Proof.
  intros R Sd U. inversion U as [| | | | | | | | | |i0 t1 t2 d f z l h p0 Rq E D I Lp]; subst i0 p0 n. split; [reflexivity|]. apply In_nth_error in I as (k & N).
  destruct (msgs_up false false false 0 0 _ _ 0 _ _ _ _ _ (le_n 0) (read_below _ Sd false i _ _ _ E D) (place_sorted _ _ _ _) (fun Q : false = true => False_ind _ (Bool.diff_false_true Q)) N) as (z' & h' & N' & Le & _).
  exists f, z', l, h'. split; [exact (nth_error_In _ _ N')|lia].
Qed.
Lemma early_used i p n : deeds3 early_c (Used ((i, false), p) n) <-> i = 0 /\ n = 0 /\ p < 10.
Proof.
  destruct early_ends as (Sd & _). assert (R : CRun early_c (state_ early_c)) by (apply goes_; vm_compute; reflexivity). split.
  - intros U. destruct (used_in _ _ _ _ _ R Sd U) as (-> & a & z & l & h & I & Lp). destruct (Nat.eq_dec i 0) as [->|N].
    + vm_compute in I. destruct I as [I|[]]. injection I as <- <- _ _. lia.
    + exfalso. assert (S0 : said AtServer i (xs early_c) = []) by (destruct i as [|i]; [now destruct N|reflexivity]). unfold full3, wrote3 in I. change (wr false) with AtServer in I. rewrite S0 in I. exact I.
  - intros (-> & -> & L). pose (d := all_ early_c AtClient 0).
    assert (Dd : Decodes AtClient 0 (xs early_c) d) by (intros j fs E; apply first_in in E as (x & I & Q); apply finds_is in Q as (sc & f & -> & S); eauto).
    refine (T_used _ 0 early_c [] d 0 10 true false p eq_refl (eq_sym (app_nil_r _)) Dd _ _); [vm_compute; tauto|lia].
Qed.
Theorem early_rule : Uses_read (early_ None) /\ Read_rule (early_ None).
Proof.
  destruct early_none as ((s & W) & E & _). split.
  - intros i p n. rewrite E, early_used. unfold Takes, early_, put_next. rewrite in_app_iff, in_map_iff. unfold use. rewrite in_map_iff. split.
    + intros [(x & X & _)|(x & X & I)]; [discriminate X|]. injection X as <- <- <-. apply in_seq in I. lia.
    + intros (-> & -> & L). right. exists p. split; [reflexivity|]. apply in_seq. lia.
  - intros i p n T. unfold Takes, early_, put_next in T. apply in_app_or in T as [T|T]; [apply in_map_iff in T as (x & X & _); discriminate X|]. unfold use in T. apply in_map_iff in T as (x & X & I). injection X as <- <- <-. apply in_seq in I.
    assert (Y : rightly (early_ None) 0 x 0 = Some false) by (do 10 (destruct x as [|x]; [vm_compute; reflexivity|]); lia). apply rightly_ok in Y as (k & O & K).
    exists 0, 10, true, false, k. rewrite E. split; [vm_compute; tauto|]. split; [lia|]. split; [exact O|]. left. split; [exact early_unasked|]. intros Q. apply K in Q. discriminate Q.
Qed.
(** With what was read for the only evidence, the source is not settled. *)
Theorem early_open : Evident Heard_of (early_ (Some 0)) /\ ~ Settled Heard_of (early_ (Some 0)) /\ Core (Facts_ Heard_of (early_ (Some 0))).
Proof.
  destruct early_fine as ((s & W) & E & A & _). destruct early_ends as (Sd & Pr & Ow & Dt & Ff). rewrite <- E in Sd, Pr, Ow, Dt, Ff.
  pose proof (heard_evident _ _ W Sd) as Ev. split; [exact Ev|].
  assert (O : Octet (inner (early_ (Some 0))) 0 0 0) by (apply (owner_ok 0 0 0 _ []); vm_compute; reflexivity).
  destruct (cause [] 0 (inner (early_ (Some 0)))) as [[src c]|] eqn:C; [|vm_compute in C; discriminate C]. assert (X : src = Some 0 /\ existsb (fun x => message_frame (snd x)) (heard AtServer 0 (xs c)) = false /\ begunb 0 c = true) by (vm_compute in C; injection C as <- <-; vm_compute; auto). destruct X as (-> & H & B).
  apply (cause_ok _ _ _ [] 0) in C as (m1 & K & <-). cbn [app makes flat_map List.length Nat.add] in K. split.
  - intros St. destruct (St 0 0 0 0 ltac:(vm_compute; tauto) O) as [(j & k & m0 & O' & K' & (x & I & M))|(k & src & m0 & O' & K' & Z)]; rewrite <- (octet_one _ _ _ _ _ O O') in K'; destruct (made_one _ _ _ _ _ _ K K') as [Es <-].
    + injection Es as <-. apply (Bool.diff_true_false). rewrite <- H. symmetry. apply existsb_exists. eauto.
    + exact (Z 0 (eq_sym Es) (proj1 (begunb_is _ _) B)).
  - apply (ev_exact Heard_of _ _ W Ff Ow Dt Ev).
    + intros i p n n' T T'. unfold Takes, early_, put_next in T, T'. apply in_app_or in T as [T|T]; [apply in_map_iff in T as (x & X & _); discriminate X|]. apply in_app_or in T' as [T'|T']; [apply in_map_iff in T' as (x & X & _); discriminate X|]. unfold use in T, T'. apply in_map_iff in T as (x & X & _), T' as (x' & X' & _). now injection X as _ _ <-; injection X' as _ _ <-.
    + unfold Desync_ev. rewrite desync_u_is, unsourced5. destruct (wire_out _ _ (wrun_c _ _ W) Ff (wire_core _ _ (wrun_c _ _ W) Sd Pr)) as [Nm Ns]. pose proof (sound_sourced _ Sd) as Nu.
      pose proof (proj1 (settled_enough _ _ _ W Ev)) as Q. intros [[D|[D|[D|D]]]|D]; [exact (Nm (proj1 (wire_message _ _) D))| |exact (A (Q D))|exact (Ns (proj1 (wire_state _ _) D))|exact (Nu D)].
      apply consumed_other in D as (i & p & j & n & F & T & N & _). exact (A (Q (for_out _ _ _ W Ev _ _ _ _ F T N))).
Qed.
