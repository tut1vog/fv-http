(** * DELTA-D2-A (file OuterFacts): what was sent, what nginx read, what the
      client meant, and what came of it

    Three numbers are kept apart (D2-04): message [i] of which a client says
    that it is its own; request [n] that nginx read on the connection of that
    client; request [j] on a connection to an origin.  None of them is defined
    by another.  They meet in the octets.

    - [Placed], [spans_run]: whatever came, the requests that nginx read on a
      connection lie one behind the other, each from an octet of it to a later
      one; one without a version is the last ([nine_last]).
      [octet_sent]: each of these octets was sent by the client, in one of its
      sendings;
    - [Same], [Other], [Unsaid] (D2-04, D2-09): what a client says of the
      octets that nginx took for one request: that they are its message [i];
      that they are not one message of its own; or nothing.  One of the three
      holds ([said_one]).  [what_meant] computes it, and [fact_keeps]: what is
      a fact stays one, while "nothing so far" may become one;
    - [meant_is_read]: where a client and nginx begin at the same octet, and
      what the client means there is a request of the grammar that it did send,
      nginx reads that request, whatever was sent before and behind it;
    - [strict_means] (D2-07): a client of HF means each request that nginx
      reads, and by the same number;
    - [three_names] (D2-04, D2-09): from a request that an origin has read, the
      attempt, the client, the request that nginx had read of it and its octets
      on that client's line.  What the client meant by them is not in it;
    - [At_hand], [at_hand] (D2-06): the request that is being read: where it
      begins, and that nothing of it is at an origin;
    - [use_said], [uses_apart] (D2-03, D2-09): for which message a client used
      an octet that came: a fact, nothing, or it does not say; and with any
      rule of reading it may use again what it has, and nothing else changes.

    Nowhere is it said that the three agree.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From NginxFV Require SpecRequestInit SpecBodyEnd.
From FvNgxBridge Require ReqLineStep.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From IVLife Require NgxJoint NgxEntry.
From IVLife Require Import SentText.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree.
From DMJoint Require ChunkReads ChunkPass.
From IVPair Require Import ClientRun PoolView PoolLoans PoolWorld RefuseWorld PoolChunk ChunkWorld ChunkFacts OuterClient OuterWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation len := List.length.
Module SI := NginxFV.SpecRequestInit.
Module SE := NginxFV.SpecBodyEnd.
Local Abbreviation starts_in := IVLife.NgxEntry.start_in.

(** ** The requests on a connection, by their octets *)
(** Where request [n] begins: behind the last octet of the one before. *)
Definition opens (cd : D.code) (ls : list D.life) (n : nat) : nat := match n with 0 => 0 | S m => match nth_error ls m with Some l => end_of cd l | None => 0 end end.
Section CHAIN.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Local Abbreviation cdx := (ocd V Call Disp PCall KR IR BR CR K0 Expects).
Lemma opens_app ls l n : n <= len ls -> opens cdx (ls ++ [l]) n = opens cdx ls n.
Proof. destruct n as [|n]; [reflexivity|]. intros L. cbn [opens]. rewrite nth_error_app1 by lia. reflexivity. Qed.
Lemma chained_spans T ls P : RC.Chained V Call Disp PCall KR K0 T ls P -> len P <= len T /\ opens cdx ls (len ls) = len P /\
  forall n l, nth_error ls n = Some l -> D.whole (D.l_end l) /\ first_of cdx l = opens cdx ls n /\ first_of cdx l < end_of cdx l <= len P /\
    exists K R q D z, Q.Fresh q /\ CStar Q.conf_default V Call Disp PCall KR (starts_in K R q) (D.l_end l) /\ got (c_ph (D.l_end l)) = K ++ D /\ skipn (first_of cdx l) T = D ++ z /\ end_of cdx l = first_of cdx l + Z.to_nat (D.stands (D.l_end l) - Z.of_nat (len K)).
Proof.
  induction 1 as [|ls P l C K R q d W pos out e y Ch IH E1 F St E2 E3 E4 E5 E6 E7]; [split; [cbn; lia|]; split; [reflexivity|]; intros [|n] l E; discriminate E|].
  destruct IH as (Lp & Op & Al). pose proof (RC.ends_in V Call Disp PCall KR _ _ _ _ _ _ _ F St E2) as (B1 & B2).
  assert (Wl : D.whole (D.l_end l)) by (do 3 eexists; exact E2). assert (Sd : D.stands (D.l_end l) = pos) by (unfold D.stands; rewrite E2; reflexivity).
  assert (Fi : first_of cdx l = len P) by (unfold first_of, NgxFacts.shift; rewrite E1, E6; cbn [NgxFacts.starts_at IVLife.NgxEntry.start_in c_ph got NgxHF.SO.CL.c_w NgxHF.SO.CL.c_pos D.cd_mem NgxCorr.cd]; change (D.cd_mem cdx) with K0; unfold PL.blen in *; rewrite !length_app; lia).
  assert (En : end_of cdx l = len P + len C) by (unfold end_of, NgxFacts.shift; rewrite E1, E6, Sd; cbn [IVLife.NgxEntry.start_in c_ph got NgxHF.SO.CL.c_w NgxHF.SO.CL.c_pos D.cd_mem NgxCorr.cd]; unfold PL.blen in *; change (D.cd_mem cdx) with K0; unfold PL.blen in *; rewrite !length_app; lia).
  assert (Nc : 0 < len C) by (unfold PL.blen in *; lia).
  assert (LT : len P + len C <= len T) by (rewrite E7, (app_assoc R), E4, !length_app; lia).
  split; [rewrite length_app; exact LT|]. split.
  - rewrite length_app. cbn [length]. rewrite Nat.add_1_r. cbn [opens]. rewrite nth_error_app2, Nat.sub_diag by lia. cbn. rewrite length_app. exact En.
  - intros n l0 El. destruct (Nat.lt_ge_cases n (len ls)) as [Lt|Ge].
    + rewrite nth_error_app1 in El by exact Lt. destruct (Al n l0 El) as (X1 & X2 & X3 & X4). split; [exact X1|]. split; [rewrite opens_app by lia; exact X2|]. split; [rewrite length_app; lia|exact X4].
    + rewrite nth_error_app2 in El by exact Ge. destruct (n - len ls) as [|k] eqn:Ek; [|destruct k; discriminate El]. injection El as <-. replace n with (len ls) by lia. split; [exact Wl|]. split; [rewrite opens_app by lia; congruence|]. split; [rewrite length_app; lia|].
      exists K, R, q, (R ++ d), y. split; [exact F|]. split; [exact St|]. split; [rewrite E2; exact E3|]. split.
      * rewrite Fi, E7, skipn_app, skipn_all, Nat.sub_diag. cbn. rewrite <- app_assoc. reflexivity.
      * rewrite Fi, En, Sd. unfold PL.blen in *. lia.
Qed.
End CHAIN.

(** What a run of the reader says of a request that it read. *)
Record Placed (cd : D.code) (s : D.st) (n : nat) (l : D.life) : Prop := mkPlaced {
  pl_whole : D.whole (D.l_end l); pl_open : first_of cd l = opens cd (D.s_lives s) n; pl_span : first_of cd l < end_of cd l <= len (D.s_got s) }.
Lemma chain_at cd s : Contracts cd -> NB.client_run cd s -> exists ls, (ls = D.s_lives s \/ exists l, D.s_lives s = ls ++ [l] /\ ~ D.whole (D.l_end l) /\ exists v, c_ph (D.l_end l) = PEnd (E09 v)) /\
  opens cd (D.s_lives s) (len ls) = opens cd ls (len ls) /\ opens cd ls (len ls) <= len (D.s_got s) /\
  (forall n l, nth_error ls n = Some l -> Placed cd s n l) /\
  (forall n l u a c x y z, nth_error ls n = Some l -> len x = first_of cd l -> zs (x ++ u ++ y) = D.s_got s ++ z -> Text u a c -> end_of cd l = first_of cd l + len u /\ exists d, NgxJoint.Held (D.l_end l) d /\ NgxHF.Corresponds a d) /\
  (forall o, D.s_cur s = Some o -> D.o_left o = true -> ls = D.s_lives s /\ (NgxFacts.shift (D.cd_mem cd) (D.o_beg o) (D.o_tb o) + NgxFacts.starts_at (D.o_beg o))%Z = Z.of_nat (opens cd ls (len ls))).
Proof.
  intros Ct R. destruct Ct as [on V Call Disp PCall KR IR BR CR K0 Expects CS IRm BRm BRi CRm Xf].
  pose proof (RC.chain_run V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm s R) as L. unfold RC.Line in L.
  set (cdx := ocd V Call Disp PCall KR IR BR CR K0 Expects) in *.
  (* from a chain that is a front part of what was read *)
  assert (Go : forall ls P, RC.Chained V Call Disp PCall KR K0 (D.s_got s) ls P -> (ls = D.s_lives s \/ exists l, D.s_lives s = ls ++ [l]) ->
    opens cdx (D.s_lives s) (len ls) = opens cdx ls (len ls) /\ opens cdx ls (len ls) = len P /\ len P <= len (D.s_got s) /\ (forall n l, nth_error ls n = Some l -> Placed cdx s n l) /\
    (forall n l u a c x y z, nth_error ls n = Some l -> len x = first_of cdx l -> zs (x ++ u ++ y) = D.s_got s ++ z -> Text u a c -> end_of cdx l = first_of cdx l + len u /\ exists d, NgxJoint.Held (D.l_end l) d /\ NgxHF.Corresponds a d)).
  { intros ls P C Li. destruct (chained_spans V Call Disp PCall KR IR BR CR K0 Expects _ _ _ C) as (Lp & Op & Al). fold cdx in Op, Al.
    assert (Oa : forall n, n <= len ls -> opens cdx (D.s_lives s) n = opens cdx ls n) by (intros n Ln; destruct Li as [<-|(l & ->)]; [reflexivity|exact (opens_app V Call Disp PCall KR IR BR CR K0 Expects ls l n Ln)]).
    split; [exact (Oa _ (le_n _))|]. split; [exact Op|]. split; [exact Lp|]. split.
    - intros n l El. destruct (Al n l El) as (X1 & X2 & X3 & _). assert (Ln : n < len ls) by (apply nth_error_Some; congruence). split; [exact X1|rewrite Oa by lia; exact X2|lia].
    - intros n l u a c x y z El Lx Ew U. destruct (Al n l El) as ((W & pos & out & Ph) & _ & _ & K & R0 & q & D0 & z0 & Fq & St & Gt & Sk & Ee).
      rewrite Ph in Gt. cbn [got] in Gt. assert (Ed : D0 ++ (z0 ++ z) = zs (u ++ y)).
      { apply (f_equal (skipn (first_of cdx l))) in Ew. unfold ReqLineStep.zs in Ew. rewrite map_app in Ew. fold (zs x) in Ew. fold (zs (u ++ y)) in Ew. rewrite skipn_app in Ew. rewrite (skipn_all2 (zs x)) in Ew by (unfold ReqLineStep.zs; rewrite length_map; lia).
        replace (first_of cdx l - len (zs x)) with 0 in Ew by (unfold ReqLineStep.zs; rewrite length_map; lia). cbn [skipn app] in Ew. rewrite Ew, skipn_app, Sk, <- app_assoc. f_equal. f_equal.
        destruct (Al n l El) as (_ & _ & Bd & _). replace (first_of cdx l - len (D.s_got s)) with 0 by lia. reflexivity. }
      destruct (RC.is_message on V Call Disp PCall KR CS K R0 q _ W pos out D0 u a c y (z0 ++ z) Fq St Ph Gt Ed U) as (Ep & Hd). split; [|exact Hd].
      rewrite Ee. unfold D.stands. rewrite Ph, Ep. unfold PL.blen. lia. }
  destruct L as [X _ T E|x P X _ C _ _|o P X Lf C Rd|o P X Lf Hd C Rd|o ls0 l P X Lf Hd Kp E C N].
  - exists []. rewrite E, T. split; [auto|]. split; [reflexivity|]. split; [cbn; lia|]. split; [intros [|n] l El; discriminate El|]. split; [intros [|n] l u a c x y z El; discriminate El|]. intros o Eo. congruence.
  - destruct (Go _ _ C (or_introl eq_refl)) as (G1 & G2 & G3 & G4 & G5). exists (D.s_lives s). split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [exact G4|]. split; [exact G5|]. intros o Eo. congruence.
  - destruct (Go _ _ C (or_introl eq_refl)) as (G1 & G2 & G3 & G4 & G5). exists (D.s_lives s). split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [exact G4|]. split; [exact G5|]. intros o1 Eo _. assert (o1 = o) as -> by congruence. split; [reflexivity|].
    destruct Rd as (K & R0 & q & d & E1 & _ & _ & _ & _ & E3 & _). rewrite G2. unfold NgxFacts.shift. rewrite E1, E3. cbn [NgxFacts.starts_at IVLife.NgxEntry.start_in c_ph got NgxHF.SO.CL.c_w NgxHF.SO.CL.c_pos D.cd_mem cdx NgxCorr.cd]. change (D.cd_mem cdx) with K0. unfold PL.blen in *. rewrite !length_app. lia.
  - destruct (Go _ _ C (or_introl eq_refl)) as (G1 & G2 & G3 & G4 & G5). exists (D.s_lives s). split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [exact G4|]. split; [exact G5|]. intros o1 Eo L1. congruence.
  - destruct (Go _ _ C (or_intror (ex_intro _ l E))) as (G1 & G2 & G3 & G4 & G5). exists ls0. split; [right; exists l; split; [exact E|]; split; [exact (RC.headless_not _ _ _ _ _ _ _ _ N)|exact (proj1 N)]|]. split; [exact G1|]. split; [lia|]. split; [exact G4|]. split; [exact G5|]. intros o1 Eo L1. congruence.
Qed.
Lemma in_chain (s : D.st) ls n l : (ls = D.s_lives s \/ exists l, D.s_lives s = ls ++ [l] /\ ~ D.whole (D.l_end l) /\ exists v, c_ph (D.l_end l) = PEnd (E09 v)) -> nth_error (D.s_lives s) n = Some l ->
  nth_error ls n = Some l \/ (S n = len (D.s_lives s) /\ ~ D.whole (D.l_end l) /\ exists v, c_ph (D.l_end l) = PEnd (E09 v)).
Proof.
  intros [->|(l0 & E & N)] El; [auto|]. rewrite E in El |- *. destruct (Nat.lt_ge_cases n (len ls)) as [Lt|Ge]; [left; rewrite nth_error_app1 in El by exact Lt; exact El|right].
  rewrite nth_error_app2 in El by exact Ge. destruct (n - len ls) as [|k] eqn:Ek; [|destruct k; discriminate El]. injection El as <-. rewrite length_app. cbn [length]. split; [lia|exact N].
Qed.
(** Whatever came: the requests lie one behind the other, or this one has no
    version and is the last. *)
Theorem spans_run cd s n l : Contracts cd -> NB.client_run cd s -> nth_error (D.s_lives s) n = Some l ->
  Placed cd s n l \/ (S n = len (D.s_lives s) /\ ~ D.whole (D.l_end l) /\ exists v, c_ph (D.l_end l) = PEnd (E09 v)).
Proof. intros Ct R El. destruct (chain_at cd s Ct R) as (ls & Li & _ & _ & Al & _). destruct (in_chain s ls n l Li El) as [E|E]; [left; exact (Al n l E)|right; exact E]. Qed.

(** ** What a client sent, and what it meant *)
(** Each octet went out in one of its sendings. *)
Theorem octet_sent t p : p < len (sent t) -> exists t1 v t2 i, t = t1 ++ ExSends v :: t2 /\ len (sent t1) + i = p /\ i < len v.
Proof.
  induction t as [|e t IH] using rev_ind; intros L; [cbn in L; lia|]. rewrite sent_snoc, length_app in L. destruct (Nat.lt_ge_cases p (len (sent t))) as [Lt|Ge].
  - destruct (IH Lt) as (t1 & v & t2 & i & E & P & I). exists t1, v, (t2 ++ [e]), i. split; [rewrite E, <- app_assoc; reflexivity|auto].
  - destruct e; cbn [sent_ev length] in L; try lia. exists t, v, [], (p - len (sent t)). split; [reflexivity|]. lia.
Qed.
Definition Claim (t : list xdo) (i a : nat) (u : bytes) (q : option request) : Prop := nth_error (claims t) i = Some (a, u, q).
(** Its message [i] is just the octets from [a] to [z]. *)
Definition is_it (a z : nat) (x : nat * bytes * option request) : bool := (fst (fst x) =? a) && (a + len (snd (fst x)) =? z).
(** It has an octet in common with them. *)
Definition touches (a z : nat) (x : nat * bytes * option request) : bool := Nat.max a (fst (fst x)) <? Nat.min z (fst (fst x) + len (snd (fst x))).
Definition Same (t : list xdo) (a z i : nat) : Prop := exists u q, Claim t i a u q /\ a + len u = z.
Definition Other (t : list xdo) (a z : nat) : Prop := (forall i, ~ Same t a z i) /\ exists i b u q, Claim t i b u q /\ Nat.max a b < Nat.min z (b + len u).
Definition Unsaid (t : list xdo) (a z : nat) : Prop := (forall i, ~ Same t a z i) /\ forall i b u q, Claim t i b u q -> ~ Nat.max a b < Nat.min z (b + len u).
(** An answer of three kinds.  [Nothing]: there is none of this kind, as far
    as was said up to now.  [Unknown]: nothing was said of it. *)
Inductive told (A : Type) := Fact (x : A) | Nothing | Unknown.
Arguments Fact {A} x. Arguments Nothing {A}. Arguments Unknown {A}.
Fixpoint first_at {A : Type} (f : A -> bool) (l : list A) : option nat := match l with [] => None | x :: l' => if f x then Some 0 else option_map S (first_at f l') end.
Lemma first_some {A : Type} (f : A -> bool) l i : first_at f l = Some i -> exists x, nth_error l i = Some x /\ f x = true /\ forall j y, j < i -> nth_error l j = Some y -> f y = false.
Proof.
  revert i. induction l as [|x l IH]; intros i E; [discriminate E|]. cbn in E. destruct (f x) eqn:F; [injection E as <-; exists x; split; [reflexivity|]; split; [exact F|intros; lia]|].
  destruct (first_at f l) as [j|]; [|discriminate E]. injection E as <-. destruct (IH j eq_refl) as (y & N & Fy & Mi). exists y. split; [exact N|]. split; [exact Fy|]. intros [|j0] y0 L N0; [injection N0 as <-; exact F|exact (Mi j0 y0 ltac:(lia) N0)].
Qed.
Lemma first_none {A : Type} (f : A -> bool) l : first_at f l = None -> forall i x, nth_error l i = Some x -> f x = false.
Proof. induction l as [|x l IH]; intros E i y N; [destruct i; discriminate N|]. cbn in E. destruct (f x) eqn:F; [discriminate E|]. destruct (first_at f l); [discriminate E|]. destruct i as [|i]; [injection N as <-; exact F|exact (IH eq_refl i y N)]. Qed.
Lemma first_more {A : Type} (f : A -> bool) l m i : first_at f l = Some i -> first_at f (l ++ m) = Some i.
Proof. revert i. induction l as [|x l IH]; intros i E; [discriminate E|]. cbn in *. destruct (f x); [exact E|]. destruct (first_at f l) as [j|]; [|discriminate E]. rewrite (IH j eq_refl). exact E. Qed.
Definition what_meant (t : list xdo) (a z : nat) : told nat := match first_at (is_it a z) (claims t) with Some i => Fact i | None => if existsb (touches a z) (claims t) then Nothing else Unknown end.
Lemma is_it_same a z x : is_it a z x = true <-> exists u q, x = (a, u, q) /\ a + len u = z.
Proof.
  destruct x as [[b u] q]. unfold is_it. cbn. rewrite andb_true_iff, !Nat.eqb_eq. split; [intros (-> & E); eauto|intros (u' & q' & [= -> -> ->] & E); auto].
Qed.
Theorem meant_fact t a z i : what_meant t a z = Fact i -> Same t a z i.
Proof.
  unfold what_meant. destruct (first_at (is_it a z) (claims t)) as [j|] eqn:E; [|destruct (existsb _ _); discriminate]. intros [= <-]. destruct (first_some _ _ _ E) as (x & N & F & _). apply is_it_same in F as (u & q & -> & Z). exists u, q. auto.
Qed.
Lemma no_same t a z : first_at (is_it a z) (claims t) = None -> forall i, ~ Same t a z i.
Proof. intros E i (u & q & C & Z). pose proof (first_none _ _ E i _ C) as F. assert (T : is_it a z (a, u, q) = true) by (apply is_it_same; eauto). congruence. Qed.
Theorem meant_nothing t a z : what_meant t a z = Nothing <-> Other t a z.
Proof.
  unfold what_meant. destruct (first_at (is_it a z) (claims t)) as [j|] eqn:E.
  - split; [discriminate|]. intros (N & _). destruct (first_some _ _ _ E) as (x & Nx & F & _). apply is_it_same in F as (u & q & -> & Z). destruct (N j). exists u, q. auto.
  - destruct (existsb (touches a z) (claims t)) eqn:X; (split; [intros Q; try discriminate Q|]).
    + split; [exact (no_same _ _ _ E)|]. apply existsb_exists in X as ([[b u] q] & I & T). apply In_nth_error in I as (i & N). exists i, b, u, q. split; [exact N|]. apply Nat.ltb_lt. exact T.
    + reflexivity.
    + intros (_ & i & b & u & q & C & T). assert (T' : existsb (touches a z) (claims t) = true) by (apply existsb_exists; exists (b, u, q); split; [exact (nth_error_In _ _ C)|apply Nat.ltb_lt; exact T]). congruence.
Qed.
Theorem meant_unknown t a z : what_meant t a z = Unknown <-> Unsaid t a z.
Proof.
  unfold what_meant. destruct (first_at (is_it a z) (claims t)) as [j|] eqn:E.
  - split; [discriminate|]. intros (N & _). destruct (first_some _ _ _ E) as (x & Nx & F & _). apply is_it_same in F as (u & q & -> & Z). destruct (N j). exists u, q. auto.
  - destruct (existsb (touches a z) (claims t)) eqn:X; (split; [intros Q; try discriminate Q|]).
    + intros (_ & N). apply existsb_exists in X as ([[b u] q] & I & T). apply In_nth_error in I as (i & C). destruct (N _ _ _ _ C). apply Nat.ltb_lt. exact T.
    + split; [exact (no_same _ _ _ E)|]. intros i b u q C T. assert (T' : existsb (touches a z) (claims t) = true) by (apply existsb_exists; exists (b, u, q); split; [exact (nth_error_In _ _ C)|apply Nat.ltb_lt; exact T]). congruence.
    + reflexivity.
Qed.
Corollary said_one t a z : (exists i, Same t a z i) \/ Other t a z \/ Unsaid t a z.
Proof. destruct (what_meant t a z) eqn:E; [left; exists x; exact (meant_fact _ _ _ _ E)|right; left; exact (proj1 (meant_nothing _ _ _) E)|right; right; exact (proj1 (meant_unknown _ _ _) E)]. Qed.
(** What it has said stays said; silence does not have to. *)
Theorem fact_keeps t x a z i : what_meant t a z = Fact i -> what_meant (t ++ x) a z = Fact i.
Proof.
  unfold what_meant, claims. rewrite flat_map_app. destruct (first_at (is_it a z) (flat_map claim_ev t)) as [j|] eqn:E; [|destruct (existsb _ _); discriminate]. intros [= <-]. now rewrite (first_more _ _ _ _ E).
Qed.

(** For which of its messages it used octet [p] of what came. *)
Definition at_use (p : nat) (x : option nat * option response * nat * nat * bool) : bool := (snd (fst (fst x)) <=? p) && (p <? snd (fst x)).
Definition used_for (t : list xdo) (p : nat) : told nat := match find (at_use p) (uses t) with Some (Some i, _, _, _, _) => Fact i | Some (None, _, _, _, _) => Unknown | None => Nothing end.
Theorem use_said t p : match used_for t p with
  | Fact i => exists r a z fin, In (Some i, r, a, z, fin) (uses t) /\ a <= p < z
  | Unknown => exists r a z fin, In (None, r, a, z, fin) (uses t) /\ a <= p < z
  | Nothing => forall i r a z fin, In (i, r, a, z, fin) (uses t) -> ~ a <= p < z end.
Proof.
  unfold used_for. destruct (find (at_use p) (uses t)) as [[[[[[i|] r] a] z] fin]|] eqn:E.
  - apply find_some in E as (I & B). unfold at_use in B. cbn in B. apply andb_true_iff in B as (B1 & B2). apply Nat.leb_le in B1. apply Nat.ltb_lt in B2. exists r, a, z, fin. auto.
  - apply find_some in E as (I & B). unfold at_use in B. cbn in B. apply andb_true_iff in B as (B1 & B2). apply Nat.leb_le in B1. apply Nat.ltb_lt in B2. exists r, a, z, fin. auto.
  - intros i r a z fin I (B1 & B2). pose proof (find_none _ _ E _ I) as B. change ((a <=? p) && (p <? z) = false) in B. apply Nat.leb_le in B1. apply Nat.ltb_lt in B2. rewrite B1, B2 in B. discriminate B.
Qed.
Lemma find_more {A : Type} (f : A -> bool) l m x : find f l = Some x -> find f (l ++ m) = Some x.
Proof. induction l as [|y l IH]; intros E; [discriminate E|]. cbn in *. destruct (f y); auto. Qed.
Theorem use_keeps t x p i : used_for t p = Fact i -> used_for (t ++ x) p = Fact i.
Proof.
  unfold used_for, uses. rewrite flat_map_app. destruct (find (at_use p) (flat_map use_ev t)) as [y|] eqn:E; [|discriminate]. rewrite (find_more _ _ _ _ E). auto.
Qed.

(** ** In the joint execution *)
Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []).
Local Abbreviation hist := (phist_o rd cd1 cd2 hostv).
Local Abbreviation Base w := (Basic_o cd1 cd2 hostv (shown w)).
Local Abbreviation lives w k := (D.s_lives (side_o w k)).
(** Request [n] that nginx read on the connection of client [k] is the octets
    from [a] to [z] of what that client sent. *)
Definition Took (w : oworld) (k n a z : nat) : Prop := exists l, nth_error (lives w k) n = Some l /\ D.whole (D.l_end l) /\ first_of cd1 l = a /\ end_of cd1 l = z.
Lemma base_side w k : Base w -> NB.client_run cd1 (side_o w k). Proof. intros B. exact (all_side _ _ _ (bo_px _ _ _ _ B) k). Qed.
Lemma base_got w k : Base w -> exists z, octz (sent (o_ev w k)) = D.s_got (side_o w k) ++ z. Proof. intros B. exact (bo_up _ _ _ _ B k). Qed.
Lemma got_len w k : Base w -> len (D.s_got (side_o w k)) <= len (sent (o_ev w k)).
Proof. intros B. destruct (base_got w k B) as (z & E). apply (f_equal (@List.length _)) in E. unfold D.octz in E. rewrite length_map, length_app in E. lia. Qed.
Theorem took_sent w k n a z : Base w -> Took w k n a z -> a < z <= len (sent (o_ev w k)) /\ a = opens cd1 (lives w k) n.
Proof.
  intros B (l & El & Wh & <- & <-). destruct (spans_run cd1 _ n l Ct1 (base_side w k B) El) as [[_ O (S1 & S2)]|(_ & N & _)]; [|contradiction]. pose proof (got_len w k B). split; [lia|exact O].
Qed.
(** Two requests have no octet in common. *)
Theorem took_apart w k n m a z b y : Base w -> Took w k n a z -> Took w k m b y -> n < m -> z <= b.
Proof.
  intros B T (l & El & Wh & Eb & Ey) L. revert l b y El Wh Eb Ey. induction L as [|m L IH]; intros l b y El Wh Eb Ey.
  - destruct (took_sent w k (S n) b y B) as (_ & ->); [exists l; auto|]. destruct T as (l0 & E0 & _ & _ & <-). cbn [opens]. rewrite E0. lia.
  - destruct (took_sent w k (S m) b y B) as (_ & ->); [exists l; auto|]. cbn [opens]. destruct (nth_error (lives w k) m) as [l1|] eqn:E1.
    + destruct (spans_run cd1 _ m l1 Ct1 (base_side w k B) E1) as [[W1 _ (S1 & _)]|(Ln & _)]; [|assert (S m < len (lives w k)) by (apply nth_error_Some; congruence); lia].
      pose proof (IH l1 _ _ eq_refl W1 eq_refl eq_refl). lia.
    + apply nth_error_None in E1. assert (S m < len (lives w k)) by (apply nth_error_Some; congruence). lia.
Qed.
(** A request without a version has no end that was given, and is the last. *)
Theorem nine_last w k n l : Base w -> nth_error (lives w k) n = Some l -> ~ D.whole (D.l_end l) -> S n = len (lives w k) /\ exists v, c_ph (D.l_end l) = PEnd (E09 v).
Proof. intros B El N. destruct (spans_run cd1 _ n l Ct1 (base_side w k B) El) as [[W _ _]|(L & _ & V)]; [contradiction|auto]. Qed.
(** Where the two begin together and the message is one of the grammar, they
    end together.  Before and behind it there may be anything. *)
Theorem meant_is_read w k n l u q c x y : Base w -> nth_error (lives w k) n = Some l -> D.whole (D.l_end l) -> sent (o_ev w k) = x ++ u ++ y -> len x = first_of cd1 l -> Text u q c ->
  Took w k n (len x) (len x + len u) /\ exists d, NgxJoint.Held (D.l_end l) d /\ NgxHF.Corresponds q d.
Proof.
  intros B El Wh Es Lx U. destruct (chain_at cd1 _ Ct1 (base_side w k B)) as (ls & Li & _ & _ & _ & Rd & _). destruct (in_chain _ ls n l Li El) as [E|(_ & N & _)]; [|contradiction].
  destruct (base_got w k B) as (z & Ez). rewrite Es in Ez. destruct (Rd n l u q c x y z E Lx Ez U) as (Ee & Hd). split; [|exact Hd]. exists l. split; [exact El|]. split; [exact Wh|]. split; [congruence|congruence].
Qed.
(** The same of its message [i], if it sent what it says: then nginx's request
    [n] is that message. *)
Corollary claim_is_read w k n l i a u q c : Base w -> nth_error (lives w k) n = Some l -> D.whole (D.l_end l) -> Claim (o_ev w k) i a u (Some q) -> a = first_of cd1 l -> firstn (len u) (skipn a (sent (o_ev w k))) = u -> Text u q c ->
  Took w k n a (a + len u) /\ Same (o_ev w k) a (a + len u) i /\ exists d, NgxJoint.Held (D.l_end l) d /\ NgxHF.Corresponds q d.
Proof.
  intros B El Wh Cl Ea Eu U. set (s := sent (o_ev w k)) in *. assert (La : a < len s).
  { destruct (spans_run cd1 _ n l Ct1 (base_side w k B) El) as [[_ _ (S1 & S2)]|(_ & N & _)]; [|contradiction]. pose proof (got_len w k B). fold s in H. lia. }
  assert (Lf : len (firstn a s) = a) by (rewrite length_firstn; lia).
  assert (Sp : s = firstn a s ++ u ++ skipn (len u) (skipn a s)) by (pose proof (firstn_skipn (len u) (skipn a s)) as Q; rewrite Eu in Q; rewrite Q; symmetry; apply firstn_skipn).
  destruct (meant_is_read w k n l u q c (firstn a s) (skipn (len u) (skipn a s)) B El Wh) as (T & Hd); [exact Sp|lia|exact U|]. rewrite Lf in T. split; [exact T|]. split; [exists u, (Some q); auto|exact Hd].
Qed.

(** ** The request that is being read (D2-06) *)
Record At_hand (w : oworld) (k : nat) (o : D.obj) (a : nat) : Prop := mkAtHand {
  ah_from : (NgxFacts.shift (D.cd_mem cd1) (D.o_beg o) (D.o_tb o) + NgxFacts.starts_at (D.o_beg o))%Z = Z.of_nat a; ah_open : a = opens cd1 (lives w k) (len (lives w k));
  ah_sent : a <= len (D.s_got (side_o w k)) <= len (sent (o_ev w k)); ah_unlent : Unlent (o_px w) k (len (lives w k)) }.
Theorem at_hand w k o : Base w -> D.s_cur (side_o w k) = Some o -> D.o_left o = true -> exists a, At_hand w k o a.
Proof.
  intros B Eo Lf. destruct (chain_at cd1 _ Ct1 (base_side w k B)) as (ls & _ & _ & Le & _ & _ & Cu). destruct (Cu o Eo Lf) as (E & P). subst ls. eexists. split; [exact P|reflexivity|split; [exact Le|exact (got_len w k B)]|exact (reading_unlent _ _ _ _ (bo_px _ _ _ _ B))].
Qed.

(** ** From an origin back to the octets (D2-04, D2-09) *)
Theorem three_names w c j lo : Base w -> Sendable hostv (o_px w) -> nth_error (D.s_lives (o_or w c)) j = Some lo -> exists a k l d,
  (* the attempt, and for which client *)
  Attempt (shown w) c j a k /\
  (* the request that nginx read, and where *)
  nth_error (lives w k) (X.a_no a) = Some l /\ (Took w k (X.a_no a) (first_of cd1 l) (end_of cd1 l) \/ (S (X.a_no a) = len (lives w k) /\ exists v, c_ph (D.l_end l) = PEnd (E09 v))) /\
  (* what the origin has of it *)
  D.whole (D.l_end lo) /\ first_of cd2 lo = X.a_beg a /\ end_of cd2 lo = X.a_beg a + len (X.a_text a) /\ NgxJoint.Held (D.l_end lo) d /\ req_body d = CP.body_held l /\ req_trailers d = [].
Proof.
  intros B Do El. destruct (origin_has cd1 cd2 hostv Ct1 Ct2 Nh (shown w) c j lo B Do El) as (a & k & l & d & At & L & Wh & Be & En & Hd & Bd & Td). exists a, k, l, d. split; [exact At|]. split; [exact L|]. split; [|auto 7].
  destruct (spans_run cd1 _ _ l Ct1 (base_side w k B) L) as [[W _ _]|(Ln & _ & V)]; [left; exists l; auto|right; auto].
Qed.
(** One execution, one answer: who made it, for which request of nginx's
    counting, and nothing of this is taken back. *)
Theorem answer_told h M n k i e : hist h M -> n <= M -> nth_error (D.s_resp (side_o (h n) k)) i = Some e -> D.e_final e = true -> exists x L, made_by (shown (h n)) k i x /\ (forall y, made_by (shown (h n)) k i y -> y = x) /\
  blrun cd1 (zs hostv) (o_px (h n)) L /\ match x with Self => True | Passed c m r => nth_error (loans c L) r = Some (k, D.e_no e) end /\ forall m, n <= m -> m <= M -> made_by (shown (h m)) k i x.
Proof.
  intros H L0 E F. pose proof (outer_base _ _ _ _ _ _ n H L0) as B. destruct (made_known_c cd1 cd2 hostv (shown (h n)) k i e B E F) as (x & Mx). destruct (run_blrun _ _ _ (bo_px _ _ _ _ B)) as (L & RL). exists x, L. split; [exact Mx|]. split; [intros y My; exact (made_one_c cd1 cd2 hostv _ _ _ _ _ B My Mx)|]. split; [exact RL|]. split.
  - destruct x as [|c m r]; [exact Logic.I|]. destruct (made_for_c cd1 cd2 hostv _ L k i c m r B RL Mx) as (e' & E' & Lo). assert (e' = e) as -> by (unfold side_o in E; cbn [shown w_px] in E'; congruence). exact Lo.
  - intros m Lm LM. exact (fact_stays_any cd1 cd2 hostv _ M n m k i x (phist_shown _ _ _ _ _ _ H) Lm LM Mx).
Qed.
(** And with any rule of reading the client is free to use again what it has,
    for any message, and nothing of the others changes. *)
Theorem uses_apart w k i r a z fin : a <= z <= len (came (o_ev w k)) -> exists w', pstep_o (fun _ => anyhow) cd1 cd2 hostv w w' /\ o_ev w' k = o_ev w k ++ [ExUses i r a z fin MSend] /\ Apart k w w' /\ o_px w' = o_px w.
Proof.
  intros L. exists (OWorld (put k (o_ev w k ++ [ExUses i r a z fin MSend]) (o_ev w)) (o_px w) (o_or w)). split; [|split; [apply put_at|split; [split; try reflexivity; intros j N; exact (put_off _ _ _ _ N)|reflexivity]]].
  exact (OwClient (fun _ => anyhow) cd1 cd2 hostv w k (ExUses i r a z fin MSend) _ L Logic.I (put_at _ _ _) (fun j N => put_off _ _ _ _ N)).
Qed.
End WORLD.

(** ** A client of HF means what nginx reads (D2-07) *)
Theorem strict_means cc cd1 cd2 hostv h M n k m l : Contracts cd1 -> phist_c cc cd1 cd2 hostv h M -> n <= M -> nth_error (D.s_lives (q_n (m_cl (w_px (h n)) k))) m = Some l ->
  what_meant (outer (w_ev (h n) k)) (first_of cd1 l) (end_of cd1 l) = Fact m.
Proof.
  intros Ct H L El. pose proof (basic_chunks _ _ _ _ _ _ n H L) as B. destruct (client_read cd1 cd2 hostv Ct _ k m l B El) as (x & Ex & _ & [Ib Ie _] & _). unfold Began in Ex.
  pose proof (al_claims _ _ (proj2 (strict_outer _ _ _ _ _ _ H) n L k)) as Cl. set (t := w_ev (h n) k) in *.
  assert (Nx : nth_error (claims (outer t)) m = Some (snd x, text_at x, Some (asked_at x))) by (rewrite Cl, nth_error_map, Ex; reflexivity).
  assert (Fi : first_of cd1 l = snd x) by (unfold first_of; rewrite Ib; lia). assert (En : end_of cd1 l = snd x + len (text_at x)) by (unfold end_of; rewrite Ie; lia).
  assert (It : is_it (first_of cd1 l) (end_of cd1 l) (snd x, text_at x, Some (asked_at x)) = true) by (apply is_it_same; exists (text_at x), (Some (asked_at x)); split; [congruence|congruence]).
  unfold what_meant. destruct (first_at (is_it (first_of cd1 l) (end_of cd1 l)) (claims (outer t))) as [j|] eqn:E; [|pose proof (first_none _ _ E _ _ Nx); congruence]. f_equal.
  destruct (first_some _ _ _ E) as (y & Ny & Fy & Mi). apply is_it_same in Fy as (u & q & -> & Z). rewrite Cl, nth_error_map in Ny. destruct (nth_error (starts_of t) j) as [y|] eqn:Ey; [|discriminate Ny]. injection Ny as Py <- _.
  destruct (Nat.lt_trichotomy j m) as [Lt|[->|Lt]]; [|reflexivity|pose proof (Mi m _ Lt Nx); congruence]. exfalso.
  assert (Ne : 0 < len (text_at y)).
  { clear It Nx. assert (Z1 : first_of cd1 l < end_of cd1 l); [|rewrite Fi in *; lia]. destruct (spans_run cd1 _ m l Ct (all_side _ _ _ (bc_px _ _ _ _ B) k) El) as [[_ _ (S1 & _)]|(_ & N & _)]; [exact S1|]. destruct (client_read cd1 cd2 hostv Ct _ k m l B El) as (_ & _ & W & _). contradiction. }
  pose proof (ow_place _ _ (bc_own _ _ _ _ B k) _ _ Ex) as P1. pose proof (ow_place _ _ (bc_own _ _ _ _ B k) _ _ Ey) as P2. fold t in P1, P2.
  assert (Sm : snd y + len (text_at y) <= snd x).
  { rewrite P1, P2. clear - Lt Ey. revert j m Lt Ey. induction (starts_of t) as [|s l0 IH]; intros j m Lt Ey; [destruct j; discriminate Ey|]. destruct m as [|m]; [lia|]. destruct j as [|j]; cbn [firstn map concat]; rewrite ?length_app; [injection Ey as ->; cbn [List.length]; lia|]. specialize (IH j m ltac:(lia) Ey). cbn in IH |- *. lia. }
  lia.
Qed.
