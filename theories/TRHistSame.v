(** * SD-2.0-X-A: the same octets, read as they were meant

    Controls for the executions of [TRHistAnyEx].  The client is the same
    and does the same: it writes the message of the sources, octet for
    octet ([same_client]).  Only the server is another: it stops where the
    client's own way to read says.  Then the core holds and nothing is a
    desync ([same_length], [same_pieces], [same_trailer], [same_head]).
    So neither goes by what a message looks like, and that a message breaks
    a rule of the protocol is no desync.

    - [settled_fine]: on a connection where requests only have been sent
      and taken: if whatever the server took is the front of a request, and
      what it took for whole is all of one, the core holds, also with what
      the server is bound to, and there is no desync. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx FwdSer QARead QARecv QAKeep TRCommon TRHop HXWrite HXWriteEx TRHistMech TRHistEx TRHistAny TRBook TRNumber TRDesync TRPledge TRHistPart TRHistAnyEx TRRelock.
Import ListNotations.
Set Default Goal Selector "!".
Local Open Scope nat_scope.
Local Abbreviation len := List.length.

(** ** Requests, sent and taken *)
Definition fits_ (l : list qinst) (g : nat * nat * bool) : bool := let '(a, n, f) := g in
  existsb (fun y => (qi_at y =? a) && (Nat.max 1 n <=? len (qi_text y)) && (negb f || (n =? len (qi_text y)))) l.
Fixpoint apart (p : nat) (l : list qinst) : bool := match l with [] => true | y :: r => (p <=? qi_at y) && apart (qi_at y + len (qi_text y)) r end.
Definition settled (t : list xev) : bool :=
  is_nil_list (gives_ t) && is_nil_list (files_ t) && apart 0 (begun t) && forallb (fun k => forallb (fits_ (begun t)) (bk_got (book_of (firstn k t)))) (seq 0 (S (len t))).
Lemma apart_low l : forall p i y, apart p l = true -> nth_error l i = Some y -> p <= qi_at y.
Proof.
  induction l as [|x l IH]; intros p [|i] y A E; try discriminate E; cbn in A; apply andb_true_iff in A as [A B]; apply Nat.leb_le in A.
  - injection E as <-. exact A.
  - specialize (IH _ _ _ B E). lia.
Qed.
Lemma apart_one l : forall p i j y z q, apart p l = true -> nth_error l i = Some y -> nth_error l j = Some z -> qi_at y <= q < qi_at y + len (qi_text y) -> qi_at z <= q < qi_at z + len (qi_text z) -> i = j.
Proof.
  induction l as [|x l IH]; intros p [|i] [|j] y z q A E F L M; try discriminate; auto; cbn in A, E, F; apply andb_true_iff in A as [_ B].
  - injection E as <-. pose proof (apart_low _ _ _ _ B F). lia.
  - injection F as <-. pose proof (apart_low _ _ _ _ B E). lia.
  - f_equal. exact (IH _ _ _ _ _ _ B E F L M).
Qed.
Section Settled.
Variable t : list xev.
Hypothesis S : settled t = true.
Lemma settled_parts : gives_ t = [] /\ files_ t = [] /\ apart 0 (begun t) = true.
Proof. unfold settled in S. apply andb_true_iff in S as [A _]. apply andb_true_iff in A as [A C]. apply andb_true_iff in A as [A B]. destruct (gives_ t); [|discriminate A]. destruct (files_ t); [|discriminate B]. auto. Qed.
Lemma got_fits t1 t2 a n f : t = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> exists i y, nth_error (begun t) i = Some y /\ qi_at y = a /\ Nat.max 1 n <= len (qi_text y) /\ (f = true -> n = len (qi_text y)).
Proof.
  intros E I. unfold settled in S. apply andb_true_iff in S as [_ G]. rewrite forallb_forall in G. specialize (G (len t1) ltac:(apply in_seq; rewrite E, length_app; lia)).
  replace (firstn (len t1) t) with t1 in G by (rewrite E, firstn_app, Nat.sub_diag, firstn_all; symmetry; apply app_nil_r). rewrite forallb_forall in G. specialize (G _ I). apply existsb_exists in G as (y & Y & Q).
  apply andb_true_iff in Q as [Q W]. apply andb_true_iff in Q as [Q L]. apply Nat.eqb_eq in Q. apply Nat.leb_le in L. apply In_nth_error in Y as (i & Y). exists i, y. repeat split; auto. intros ->. now apply Nat.eqb_eq in W.
Qed.
Lemma says_of c : Wire t (Says c) -> c_line c = true /\ c_last c = true /\ c_ext c <> Broken /\ exists i y, nth_error (begun t) i = Some y /\ c_from c = qi_at y /\ c_to c <= qi_at y + len (qi_text y) /\ (c_ext c = Whole -> c_to c = qi_at y + len (qi_text y)) /\ forall x, c_who c = Some x -> x = i.
Proof.
  destruct settled_parts as (Gn & Fn & _). intros W. inversion W as [i y Y|t1 t2 a n f E I|? t2 g l s ? ? E I|i a z f s I| | | |]; subst c; cbn [c_line c_last c_ext c_from c_to c_who].
  - repeat split; auto; [discriminate|]. exists i, y. repeat split; auto. now intros x [= <-].
  - destruct (got_fits _ _ _ _ _ E I) as (i & y & Y & A & L & V). split; [reflexivity|]. split; [reflexivity|]. split; [now destruct f|]. exists i, y. unfold TRHop.over_. split; [exact Y|]. split; [auto|]. split; [lia|]. split; [|discriminate]. destruct f; [|discriminate]. intros _. specialize (V eq_refl). lia.
  - exfalso. apply (gives_split _ t2) in I. rewrite <- E, Gn in I. destruct I.
  - rewrite Fn in I. destruct I.
Qed.
Lemma settled_line : P_line (Wire t).
Proof.
  destruct settled_parts as (_ & _ & Ap). intros c d C D [El M]. destruct (says_of _ C) as (_ & Lc & Bc & i & y & Y & Fc & Tc & Wc & Hc). destruct (says_of _ D) as (_ & Ld & Bd & j & z & Z & Fd & Td & Wd & Hd).
  assert (i = j) as <- by (apply (apart_one _ _ _ _ _ _ (Nat.max (c_from c) (c_from d)) Ap Y Z); lia). assert (z = y) as -> by congruence.
  split; [intros u v U V; rewrite (Hc _ U), (Hd _ V); reflexivity|]. split; [congruence|]. split; [congruence|]. split; intros V; [specialize (Wc V)|specialize (Wd V)]; (split; [lia|assumption]).
Qed.
Lemma settled_others : Others (Wire t).
Proof. destruct settled_parts as (Gn & Fn & _). apply others_right. unfold answerb, strayb, lifeb, outb, exits_. rewrite Gn, Fn. reflexivity. Qed.
Lemma settled_calm : ~ Desync (deeds1 t).
Proof.
  destruct settled_parts as (Gn & Fn & Ap).
  assert (Pu : forall l a z e, deeds1 t (Put l a z e) -> l = true /\ e = Over /\ exists i y, nth_error (begun t) i = Some y /\ a = qi_at y /\ z = qi_at y + len (qi_text y)).
  { intros l a z e H. inversion H; subst; try (rewrite Gn in *; contradiction). repeat split; eauto. }
  assert (Go : forall l a z v, deeds1 t (Got l a z v) -> exists i y, nth_error (begun t) i = Some y /\ a = qi_at y /\ a < qi_at y + len (qi_text y) /\ z <= qi_at y + len (qi_text y) /\ (v = true -> z = qi_at y + len (qi_text y))).
  { intros l a z v H. inversion H as [| |t1 t2 a0 n f E I| | | | | | |i a0 z0 f s I| |]; subst l a z v; [|rewrite Fn in I; destruct I]. destruct (got_fits _ _ _ _ _ E I) as (i & y & Y & A & L & V). exists i, y. split; [exact Y|]. split; [auto|]. split; [lia|]. split; [lia|]. intros V1. specialize (V V1). lia. }
  assert (No : forall m x, ~ deeds1 t (Then_ false m x)) by (intros m x H; inversion H; subst; rewrite Gn in *; contradiction).
  assert (Nm : forall m q, ~ deeds1 t (Made_at m q)) by (intros m x H; inversion H; subst; rewrite Gn in *; contradiction).
  assert (Nu : forall m, ~ deeds1 t (Made_unasked m)) by (intros m H; inversion H; subst; rewrite Gn in *; contradiction).
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct (Pu _ _ _ _ P) as (_ & Eo & i & y & Y & Ea & Ez); try discriminate Eo; destruct (Go _ _ _ _ G) as (j & x & X & Eb & L1 & L2 & V).
    1: assert (i = j) as <- by (apply (apart_one _ _ _ _ _ _ a' Ap Y X); lia). 2: assert (i = j) as <- by (apply (apart_one _ _ _ _ _ _ a Ap Y X); lia).
    3-4: assert (i = j) as <- by (apply (apart_one _ _ _ _ _ _ a Ap Y X); lia).
    all: assert (x = y) as -> by congruence; try specialize (V eq_refl); lia.
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & M & _). exact (Nm _ _ M).
  - destruct D as [m q n n' M _ _ _|l a z e p n _ _ M _|m r q q' q0 _ M _ _|m r q q' _ M _|m r q _ M]; first [exact (Nm _ _ M)|exact (Nu _ M)].
  - destruct D as (m & x & y & A & _). exact (No _ _ A).
Qed.
Theorem settled_fine : Core (Wire t) /\ ~ Desync (deeds1 t).
Proof. split; [apply core_parts; exact (conj settled_line settled_others)|exact settled_calm]. Qed.
Theorem settled_bound r cc sc : never_in t = true -> Core (Wire_ r cc sc t).
Proof. intros N. apply core_parts. split; [exact (proj1 (line_none r cc sc _ _ N) settled_line)|exact (proj1 (others_plus r cc sc _ t) settled_others)]. Qed.
End Settled.

(** ** The same client, and a server that reads as it does *)
Definition whole_ q q' u : list xev := asked_ q u ++ [XsTake 0 (Took q') 0 (len u) Reading false].
Definition trailer_both : rule := by_ (By_pieces plain_line two_trailers).
Definition blank_ends : rule := by_ To_blank.
Definition by_client (e : xev) : bool := match e with XsTake _ _ _ _ _ _ => false | _ => true end.
Theorem same_client : filter by_client (whole_ q1 (bare q1) u1) = filter by_client cl_te_ /\ filter by_client (whole_ q2 (bare q2) u2) = filter by_client te_cl_ /\
  filter by_client (whole_ q4 (bare q4) u4) = filter by_client te_te_ /\ filter by_client (whole_ q7 q7' u7) = filter by_client header_.
Proof. repeat split. Qed.
Definition Fine (t : list xev) : Prop := Core (Wire t) /\ ~ Desync (deeds1 t) /\ forall r cc sc, Core (Wire_ r cc sc t).
Lemma fine_by t : settled t = true -> never_in t = true -> Fine t.
Proof. intros S N. destruct (settled_fine _ S) as [A B]. split; [exact A|]. split; [exact B|]. intros r cc sc. exact (settled_bound _ S r cc sc N). Qed.
Theorem same_length : (exists b, WRun as_is (kstd cl2) length_first cl2 px (whole_ q1 (bare q1) u1) b) /\ Fine (whole_ q1 (bare q1) u1).
Proof.
  split; [|apply fine_by; vm_compute; reflexivity]. unfold whole_, asked_. wbegin as_is (kstd cl2) length_first cl2 px. wgo (XcStart 0 q1 u1 0); [reflexivity|]. wgo (XcWrite u1). wgo (XsArrive u1).
  wgo (XsTake 0 (Took (bare q1)) 0 (len u1) Reading false); [stops q1 (or_introl w1 : or_ By_length no_framing u1 [])|]. wdone.
Qed.
Theorem same_pieces : (exists b, WRun in_pieces (kstd cl2) chunk_first cl2 px (whole_ q2 (bare q2) u2) b) /\ Fine (whole_ q2 (bare q2) u2).
Proof.
  split; [|apply fine_by; vm_compute; reflexivity]. unfold whole_, asked_. wbegin in_pieces (kstd cl2) chunk_first cl2 px. wgo (XcStart 0 q2 u2 0); [reflexivity|]. wgo (XcWrite u2). wgo (XsArrive u2).
  wgo (XsTake 0 (Took (bare q2)) 0 (len u2) Reading false); [stops q2 (or_introl w2 : or_ (By_pieces plain_line no_trailer) no_framing u2 [])|]. wdone.
Qed.
Theorem same_trailer : (exists b, WRun strictly (kstd cl2) trailer_both cl2 px (whole_ q4 (bare q4) u4) b) /\ Fine (whole_ q4 (bare q4) u4).
Proof.
  split; [|apply fine_by; vm_compute; reflexivity]. unfold whole_, asked_. wbegin strictly (kstd cl2) trailer_both cl2 px. wgo (XcStart 0 q4 u4 0); [exists false; apply req_text; vm|]. wgo (XcWrite u4). wgo (XsArrive u4).
  wgo (XsTake 0 (Took (bare q4)) 0 (len u4) Reading false); [stops q4 w4|]. wdone.
Qed.
Theorem same_head : (exists b, WRun as_is (kstd cl2) blank_ends cl2 px (whole_ q7 q7' u7) b) /\ Fine (whole_ q7 q7' u7).
Proof.
  split; [|apply fine_by; vm_compute; reflexivity]. unfold whole_, asked_. wbegin as_is (kstd cl2) blank_ends cl2 px. wgo (XcStart 0 q7 u7 0); [reflexivity|]. wgo (XcWrite u7). wgo (XsArrive u7).
  wgo (XsTake 0 (Took q7') 0 (len u7) Reading false); [stops q7' w7|]. wdone.
Qed.
