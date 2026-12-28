(** * SD-TR: one history for all conditions (TR45, TR46, TR47)

    The conditions so far each speak of something of their own:
    [TRBound.BoundaryOK] and [TRGround.Judge] of the octets of a run of
    [TRGround], [TREnd.BadEnd] of the events of one HTTP/1.1 connection,
    [TRRep.Describes] of what a gateway did to one response.  Four
    histories, one for each, are not a history ([TRJoin]).

    Here is one history ([hist]): a list of steps, and in every step what
    was done to the octets ([act]), what happened on the connections to
    the origins ([xev]) and which responses the gateway made into which
    answers, by which operation ([conv]).  The conditions are asked of its
    parts, and the parts are tied ([Actual]), at every step:

    - requests written and responses read have the same octets in the
      account and on the connection ([Tied]), so that the [k]-th response
      read on connection [c] is one thing, with one key [(c, k)];
    - what a conversion is made from is the response that the gateway has
      settled on in the account, with the fields that were read on the
      connection ([Source]).

    [Good]: request boundaries, attribution, conversion and response ends
    are all right, of this one history.

    - [actual_prefix]: what was a history before is one.
      [good_prefix], [error_stays]: a wrong history has no right
      continuation, whichever condition it breaks.
    - [Accepts], [machine_exactly]: the joint reference machine.  It looks
      at each step only for errors of that step, and accepts exactly the
      actual histories that are [Good].
    - [conserves], [account_run]: nothing is lost or gained for
      boundaries and attribution.  The accounts of the actual histories are the
      runs of [TRGround], and the verdicts on them are the old ones.
    - [JointOK E]: some history that looks like [E] is good.
      [joint_restrict]: the good histories of a longer observation, cut
      back, are good ones of the shorter; [joint_error_stays]: so an
      observation without a good history never gets one again.
    - [one_look]: where the observation leaves no choice that matters,
      "some history is good" and "all are" are the same.
      [exact_look]: in particular where it is the whole history. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation ans l := (f_ans (gather l)).

(** ** Conversions *)
(** The gateway makes the answer [cv_out] to exchange [cv_to] from the
    [cv_key]-th response of a connection, by [cv_op]. *)
Record conv := Conv { cv_to : nat; cv_key : nat * nat; cv_head : bool; cv_op : op; cv_in : view1; cv_out : view1 }.
(** What an operation replaces. *)
Definition replaced (o : op) (q : ask) : Prop := match o, q with Made _, Content => True | Made _, Field n => n = ce_name | _, _ => False end.
Definition content_of (v : conv) : Prop := match cv_op v with Relay_ => True | Made r => vc (cv_out v) = Some (if cv_head v then [] else r_data r) end.
Record Faithful (v : conv) : Prop := {
  fa_told : forall q x y, his (cv_in v) q -> reply (cv_in v) q = Some x -> reply (cv_out v) q = Some y -> x <> y -> excused (cv_out v) q \/ replaced (cv_op v) q;
  fa_rep : forall f g, vf (cv_in v) = Some f -> vf (cv_out v) = Some g -> Describes f (cv_op v) g;
  fa_content : content_of v }.
Theorem relayed_faithful v : cv_op v = Relay_ -> Faithful v -> ~ Misinformed (cv_in v) (cv_out v).
Proof. intros E [H _ _] (q & x & y & Hq & Ex & Ey & D & N). destruct (H _ _ _ Hq Ex Ey D) as [X|X]; [exact (N X)|]. rewrite E in X. exact X. Qed.

(** ** Histories *)
Record turn := Turn { tn_acts : list act; tn_wire : list (nat * xev); tn_convs : list conv }.
Definition hist := list turn.
Definition deeds (h : hist) : list act := flat_map tn_acts h.
Definition on_wire (c : nat) (l : list (nat * xev)) : list xev := flat_map (fun p => if fst p =? c then [snd p] else []) l.
Definition wire (c : nat) (h : hist) : list xev := flat_map (fun x => on_wire c (tn_wire x)) h.
Definition convs (h : hist) : list conv := flat_map tn_convs h.
Definition account (h : hist) : option state := play true start (deeds h).

Definition sent_at (c : nat) (l : list fact) : list (nat * nat) := flat_map (fun x => match x with Sent _ c' a b => if c' =? c then [(a, b)] else [] | _ => [] end) l.
Definition read_at (c : nat) (l : list fact) : list (nat * nat) := flat_map (fun x => match x with Read_ c' _ a b => if c' =? c then [(a, b)] else [] | _ => [] end) l.
Definition begun_spans (t : list xev) := map (fun q => (qi_at q, qi_at q + len (qi_text q))) (begun t).
Definition read_spans (t : list xev) := map (fun y => (rd_from y, rd_to y)) (reads_in t).
Definition Tied (l : list fact) (h : hist) : Prop := forall c, sent_at c l = begun_spans (wire c h) /\ read_at c l = read_spans (wire c h).
Definition Source (l : list fact) (h : hist) (v : conv) : Prop := let (c, k) := cv_key v in
  by_nat (cv_to v) (ans l) = Some (Of c k) /\ exists y q, nth_error (reads_in (wire c h)) k = Some y /\ request_at (wire c h) (rd_owner y) q /\
    cv_in v = h1rsp (rd_rsp y) /\ (cv_head v = true <-> req_method q = Response.s_HEAD).
Inductive Actual : hist -> state -> Prop :=
| Ac_none : Actual [] start
| Ac_more h s x s' : Actual h s -> play true s (tn_acts x) = Some s' -> Tied (st_log s') (h ++ [x]) -> (forall v, In v (tn_convs x) -> Source (st_log s') (h ++ [x]) v) -> Actual (h ++ [x]) s'.
Definition Real (h : hist) : Prop := exists s, Actual h s.

(** ** The conditions, all of one history *)
Definition Boundary (h : hist) : Prop := exists s, account h = Some s /\ BoundaryOK s.
Definition Attribution (h : hist) : Prop := exists s, account h = Some s /\ Judge s.
Definition Transformation (h : hist) : Prop := forall v, In v (convs h) -> Faithful v.
Definition EndGrounded (h : hist) : Prop := forall c, ~ BadEnd (wire c h).
Definition Good (h : hist) : Prop := Boundary h /\ Attribution h /\ Transformation h /\ EndGrounded h.

Lemma deeds_app h h' : deeds (h ++ h') = deeds h ++ deeds h'.
Proof. apply flat_map_app. Qed.
Lemma wire_app c h h' : wire c (h ++ h') = wire c h ++ wire c h'.
Proof. apply flat_map_app. Qed.
Lemma convs_app h h' : convs (h ++ h') = convs h ++ convs h'.
Proof. apply flat_map_app. Qed.
Lemma deeds_one x : deeds [x] = tn_acts x.
Proof. apply app_nil_r. Qed.
Lemma wire_one c x : wire c [x] = on_wire c (tn_wire x).
Proof. apply app_nil_r. Qed.
Theorem actual_account h s : Actual h s -> account h = Some s.
Proof. unfold account. induction 1 as [|h s x s' _ IH P _ _]; [reflexivity|]. now rewrite deeds_app, play_app, IH, deeds_one. Qed.
Theorem account_run h s : Actual h s -> Run true s.
Proof. intros A. exact (play_run _ _ _ _ (R_start true) (actual_account _ _ A)). Qed.
Lemma actual_one h s s' : Actual h s -> Actual h s' -> s = s'.
Proof. intros A B. apply actual_account in A, B. congruence. Qed.
Lemma actual_cut h x s' : Actual (h ++ [x]) s' -> exists s, Actual h s /\ play true s (tn_acts x) = Some s' /\ Tied (st_log s') (h ++ [x]) /\ forall v, In v (tn_convs x) -> Source (st_log s') (h ++ [x]) v.
Proof. intros A. inversion A as [E|h0 s x0 s0 A0 P T C E Es]; [now destruct h|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Theorem actual_prefix h h' s' : Actual (h ++ h') s' -> exists s, Actual h s /\ play true s (deeds h') = Some s'.
Proof.
  revert s'. induction h' as [|x h' IH] using rev_ind; intros s' A; [rewrite app_nil_r in A; exists s'; auto|]. rewrite app_assoc in A. apply actual_cut in A as (s1 & A & P & _). destruct (IH _ A) as (s & A0 & P0). exists s. split; [exact A0|]. now rewrite deeds_app, play_app, P0, deeds_one.
Qed.
Theorem real_prefix h h' : Real (h ++ h') -> Real h.
Proof. intros (s' & A). destruct (actual_prefix _ _ _ A) as (s & A' & _). now exists s. Qed.

(** ** Attribution: what is wrong stays wrong *)
Lemma add_more w x : exists a b c d e f, add w x = Facts_ (f_sent w ++ a) (f_began w ++ b) (f_done w ++ c) (f_said w ++ d) (f_read w ++ e) (f_ans w ++ f).
Proof. destruct w as [s g d z r a]. destruct x; cbn [add f_sent f_began f_done f_said f_read f_ans]; repeat eexists; f_equal; try (symmetry; apply app_nil_r); reflexivity. Qed.
Lemma gather_more p q : exists a b c d e f, gather (p ++ q) = let w := gather p in Facts_ (f_sent w ++ a) (f_began w ++ b) (f_done w ++ c) (f_said w ++ d) (f_read w ++ e) (f_ans w ++ f).
Proof.
  induction q as [|x q IH] using rev_ind.
  - rewrite app_nil_r. exists [], [], [], [], [], []. cbn. rewrite !app_nil_r. now destruct (gather p).
  - destruct IH as (a & b & c & d & e & f & IH). rewrite app_assoc, gather_snoc, IH. cbn zeta. destruct (add_more (Facts_ (f_sent (gather p) ++ a) (f_began (gather p) ++ b) (f_done (gather p) ++ c) (f_said (gather p) ++ d) (f_read (gather p) ++ e) (f_ans (gather p) ++ f)) x) as (a' & b' & c' & d' & e' & f' & ->).
    cbn [f_sent f_began f_done f_said f_read f_ans]. rewrite <- !app_assoc. repeat eexists.
Qed.
Lemma find_first {A} (f : A -> bool) l z v : find f l = Some v -> find f (l ++ z) = Some v.
Proof. induction l as [|x l IH]; [discriminate|]. cbn. destruct (f x); auto. Qed.
Lemma nat_first {A} k (l z : list (nat * A)) v : by_nat k l = Some v -> by_nat k (l ++ z) = Some v.
Proof. unfold by_nat. destruct (find _ l) as [p|] eqn:F; [|discriminate]. apply find_first with (z := z) in F. now rewrite F. Qed.
Lemma span_first {A} k (l z : list (RTSys.span * A)) v : by_span k l = Some v -> by_span k (l ++ z) = Some v.
Proof. unfold by_span. destruct (find _ l) as [p|] eqn:F; [|discriminate]. apply find_first with (z := z) in F. now rewrite F. Qed.
Lemma msg_first {A} k (l z : list (msg * A)) v : by_msg k l = Some v -> by_msg k (l ++ z) = Some v.
Proof. unfold by_msg. destruct (find _ l) as [p|] eqn:F; [|discriminate]. apply find_first with (z := z) in F. now rewrite F. Qed.
Lemma ans_first i p q v : by_nat i (ans p) = Some v -> by_nat i (ans (p ++ q)) = Some v.
Proof. intros E. destruct (gather_more p q) as (a & b & c & d & e & f & ->). now apply nat_first. Qed.
Lemma read_grows s x s' : does s x = Some s' -> exists z, st_read s' = st_read s ++ z.
Proof.
  destruct s as [f o l r]. destruct x; cbn [does]; repeat match goal with |- (if ?q then _ else None) = _ -> _ => destruct q; [|discriminate] | |- match ?q with _ => _ end = _ -> _ => destruct q; try discriminate end;
  intros [= <-]; cbn [st_read]; try (exists []; symmetry; apply app_nil_r); eexists; reflexivity.
Qed.
Lemma play_grows b e : forall s s', play b s e = Some s' -> (exists z, st_log s' = st_log s ++ z) /\ exists z, st_read s' = st_read s ++ z.
Proof.
  induction e as [|x e IH]; intros s s'; cbn [play]; [intros [= <-]; split; exists []; symmetry; apply app_nil_r|]. destruct (_ || _); [|discriminate]. destruct (does s x) as [s1|] eqn:D; [|discriminate]. intros P.
  destruct (IH _ _ P) as ((z & Z) & y & Y). destruct (log_grows _ _ _ D) as (z1 & Z1). destruct (read_grows _ _ _ D) as (y1 & Y1). split; [exists (z1 ++ z)|exists (y1 ++ y)]; now rewrite ?Z, ?Y, ?Z1, ?Y1, app_assoc.
Qed.
Lemma kept_known s i : Run true s -> EOK (st_log s) -> kept_in (gather (st_log s)) (st_read s) i = true \/ (exists c n u j m a b k, by_nat i (ans (st_log s)) = Some (Of c n) /\
  by_span (c, n) (f_read (gather (st_log s))) = Some u /\ by_msg (c, u) (f_said (gather (st_log s))) = Some j /\ by_msg (c, u) (st_read s) = Some m /\ by_span (c, j) (f_began (gather (st_log s))) = Some a /\ by_span (c, a) (f_sent (gather (st_log s))) = Some (b, k) /\ (a + m <=? b) = false).
Proof.
  intros R K. unfold kept_in. destruct (by_nat i (ans (st_log s))) as [[c n|]|] eqn:E; [|now left|now left]. apply look_nat in E as I. apply in_used in I. destruct (looked_up _ _ _ _ K I) as (u & j & a & b & k & F1 & F2 & F3 & F4). rewrite F1, F2.
  destruct u as [u1 u2]. pose proof (proj1 (in_said _ _ _ _ _) (look_msg _ _ _ F2)) as J2. destruct (t_said _ _ _ (told_run _ _ R) _ _ _ _ J2) as (_ & _ & m0 & _ & _ & _ & M & _). destruct (has_msg _ _ _ M) as (m & Em).
  match goal with |- context [by_msg ?q (st_read s)] => assert (Em' : by_msg q (st_read s) = Some m) by exact Em end. destruct (a + m <=? b) eqn:L.
  - left. rewrite Em', F3, F4. exact L.
  - right. exists c, n, (u1, u2), j, m, a, b, k. auto 10.
Qed.
Theorem judge_before s e s' : Run true s -> play true s e = Some s' -> Judge s' -> Judge s.
Proof.
  intros R P [K H]. destruct (play_grows _ _ _ _ P) as ((z & Z) & y & Y). rewrite Z in K. pose proof (eok_before _ _ K) as K0. split; [exact K0|]. intros i I. destruct (kept_known _ i R K0) as [T|(c & n & u & j & m & a & b & k & E1 & E2 & E3 & E4 & E5 & E6 & L)]; [exact T|exfalso].
  specialize (H i). rewrite Z, Y in H. specialize (H (in_or_app _ _ _ (or_introl I))). unfold kept_in in H. destruct (gather_more (st_log s) z) as (a1 & b1 & c1 & d1 & e1 & f1 & G). rewrite G in H. cbn zeta in H. cbn [f_ans f_read f_said f_began f_sent] in H.
  rewrite (nat_first _ _ _ _ E1), (span_first _ _ _ _ E2), (msg_first _ _ _ _ E3), (msg_first _ _ _ _ E4), (span_first _ _ _ _ E5), (span_first _ _ _ _ E6), L in H. discriminate H.
Qed.

(** ** Errors stay (TR46) *)
Section Prefix.
Variables (h h' : hist) (s' : state).
Hypothesis A' : Actual (h ++ h') s'.
Theorem boundary_prefix : Boundary (h ++ h') -> Boundary h.
Proof.
  intros (s1 & E & B). rewrite (actual_account _ _ A') in E. injection E as <-. destruct (actual_prefix _ _ _ A') as (s & A & P). exists s. split; [now apply actual_account|]. pose proof (play_free _ _ _ _ (actual_account _ _ A)) as Q. pose proof (play_free _ _ _ _ P) as P1.
  apply (bound_exactly _ _ Q). intros M. refine (proj1 (bound_exactly (deeds h ++ deeds h') s' _) B (misread_for_good _ _ _ _ Q P1 M)). now rewrite play_app, Q.
Qed.
Theorem attribution_prefix : Attribution (h ++ h') -> Attribution h.
Proof.
  intros (s1 & E & J). rewrite (actual_account _ _ A') in E. injection E as <-. destruct (actual_prefix _ _ _ A') as (s & A & P). exists s. split; [now apply actual_account|]. exact (judge_before _ _ _ (account_run _ _ A) P J).
Qed.
Theorem transformation_prefix : Transformation (h ++ h') -> Transformation h.
Proof. intros T v I. apply T. rewrite convs_app. apply in_or_app. now left. Qed.
Theorem grounded_prefix : EndGrounded (h ++ h') -> EndGrounded h.
Proof. intros G c B. apply (G c). rewrite wire_app. now apply bad_stays. Qed.
Theorem good_prefix : Good (h ++ h') -> Good h.
Proof. intros (B & J & T & G). split; [now apply boundary_prefix|]. split; [now apply attribution_prefix|]. split; [now apply transformation_prefix|now apply grounded_prefix]. Qed.
End Prefix.
Theorem error_stays h h' : Real (h ++ h') -> ~ Good h -> ~ Good (h ++ h').
Proof. intros (s' & A) N G. exact (N (good_prefix _ _ _ A G)). Qed.
(** What a conversion was made from is not chosen again. *)
Theorem source_stays l h l' h' v : Source l h v -> Source (l ++ l') (h ++ h') v.
Proof.
  unfold Source. destruct (cv_key v) as [c k]. intros (E & y & q & N & Q & Ev & Hd). split; [now apply ans_first|]. exists y, q. unfold reads_in in *. rewrite wire_app, flat_map_app. split; [|split; [now apply request_stays|auto]].
  rewrite nth_error_app1; [exact N|]. apply nth_error_Some. now rewrite N.
Qed.
Theorem conversions_real h s v : Actual h s -> In v (convs h) -> Source (st_log s) h v.
Proof.
  induction 1 as [|h s x s' A IH P T C]; [intros []|]. rewrite convs_app. intros I. apply in_app_or in I as [I|I].
  - destruct (play_grows _ _ _ _ P) as ((z & ->) & _). apply source_stays. exact (IH I).
  - apply C. unfold convs in I. cbn in I. now rewrite app_nil_r in I.
Qed.
(** One response, one key: the [k]-th response of connection [c] is the
    same octets in the account and on the connection. *)
Lemma at_app {A} (f : fact -> list A) l l' : flat_map f (l ++ l') = flat_map f l ++ flat_map f l'.
Proof. apply flat_map_app. Qed.
Lemma heard_log b s : Run b s -> forall c, p_heard (st_pipe s c) = read_at c (st_log s).
Proof.
  induction 1 as [|[f o l r] x s' _ IH D _]; intros c; [reflexivity|]. cbn [st_pipe st_log] in IH. unfold read_at in *.
  destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 k n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does] in D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe st_log]; rewrite ?flat_map_app; cbn [flat_map]; rewrite ?app_nil_r;
    try exact (IH c);
    try (unfold place_; destruct (started _ _); cbn [flat_map]; rewrite ?app_nil_r; exact (IH c));
    try (unfold set; destruct (Nat.eqb_spec c c0) as [->|N]; [exact (IH c0)|exact (IH c)]).
  unfold set. destruct (Nat.eqb_spec c c0) as [->|N]; [rewrite Nat.eqb_refl; cbn [p_heard]; now rewrite (IH c0)|]. rewrite (proj2 (Nat.eqb_neq c0 c)) by congruence. rewrite app_nil_r. exact (IH c).
Qed.
Lemma actual_tied h s : Actual h s -> Tied (st_log s) h.
Proof. intros A. inversion A; subst; [intros c'; split; reflexivity|assumption]. Qed.
Theorem one_key h s c : Actual h s -> p_heard (st_pipe s c) = read_spans (wire c h).
Proof. intros A. rewrite (heard_log _ _ (account_run _ _ A)). exact (proj2 (actual_tied _ _ A c)). Qed.

(** ** The machine *)
Record NoNew (h : hist) (s : state) (x : turn) (s' : state) : Prop := {
  nn_bound : forall k, In k (claims s (tn_acts x)) -> So (deeds (h ++ [x])) k;
  nn_judge : Judge s';
  nn_conv : forall v, In v (tn_convs x) -> Faithful v;
  nn_end : forall c t1 e t2 i a z fin, on_wire c (tn_wire x) = t1 ++ e :: t2 -> Declares e i a z fin -> ~ ~ EndAt (wire c h ++ t1) i a z fin }.
Inductive Accepts : hist -> state -> Prop :=
| Ab_none : Accepts [] start
| Ab_more h s x s' : Accepts h s -> play true s (tn_acts x) = Some s' -> Tied (st_log s') (h ++ [x]) -> (forall v, In v (tn_convs x) -> Source (st_log s') (h ++ [x]) v) -> NoNew h s x s' -> Accepts (h ++ [x]) s'.
Lemma so_stays e e' k : So e k -> So (e ++ e') k.
Proof.
  assert (Q : forall c y v, nth_error (marks e c) y = Some v -> nth_error (marks (e ++ e') c) y = Some v).
  { intros c y v E. unfold marks in *. rewrite flat_map_app, nth_error_app1; [exact E|]. apply nth_error_Some. now rewrite E. }
  destruct k as [c y o|c y o]; cbn [So]; [intros (n & E); eauto|intros (n & L & L' & E & ->); eauto 8].
Qed.
Lemma no_bad_app t t' : ~ BadEnd t -> (forall t1 e t2 i a z fin, t' = t1 ++ e :: t2 -> Declares e i a z fin -> ~ ~ EndAt (t ++ t1) i a z fin) -> ~ BadEnd (t ++ t').
Proof.
  intros N H (t1 & e & t2 & i & a & z & fin & E & D & X). symmetry in E. apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
  - subst t1. exact (H _ _ _ _ _ _ _ E2 D X).
  - destruct l as [|e' l]; cbn in E2; [subst t'; rewrite app_nil_r in E1; subst t; apply (H [] e t2 _ _ _ _ eq_refl D); now rewrite app_nil_r|]. injection E2 as <- E2. apply N. exists t1, e, l, i, a, z, fin. auto.
Qed.
Lemma start_good : Good [].
Proof.
  split; [|split; [|split]].
  - exists start. split; [reflexivity|]. apply (bound_exactly [] start eq_refl). intros (k & [] & _).
  - exists start. split; [reflexivity|]. apply judgeb_ok. reflexivity.
  - intros v [].
  - intros c (t1 & e & t2 & i & a & z & fin & E & _). destruct t1; discriminate E.
Qed.
Theorem machine_exactly h s : Accepts h s <-> Actual h s /\ Good h.
Proof.
  split.
  - induction 1 as [|h s x s' _ [A G] P T C [N1 N2 N3 N4]]; [split; [constructor|exact start_good]|]. assert (A' : Actual (h ++ [x]) s') by exact (Ac_more _ _ _ _ A P T C). split; [exact A'|].
    pose proof (actual_account _ _ A) as Q. pose proof (actual_account _ _ A') as Q'. destruct G as ((s0 & E0 & B) & _ & Tr & Eg). rewrite Q in E0. injection E0 as <-. split; [|split; [|split]].
    + exists s'. split; [exact Q'|]. apply (bound_exactly _ _ (play_free _ _ _ _ Q')). intros (k & I & N). apply N. rewrite deeds_app, deeds_one, (claims_app _ _ _ _ (play_free _ _ _ _ Q)) in I. apply in_app_or in I as [I|I]; [|exact (N1 _ I)].
      rewrite deeds_app. apply so_stays. destruct (sob (deeds h) k) eqn:Sb; [now apply sob_ok|exfalso]. apply (proj1 (bound_exactly _ _ (play_free _ _ _ _ Q)) B). exists k. split; [exact I|]. intros So. apply sob_ok in So. congruence.
    + exists s'. auto.
    + intros v I. rewrite convs_app in I. apply in_app_or in I as [I|I]; [exact (Tr _ I)|]. apply N3. unfold convs in I. cbn in I. now rewrite app_nil_r in I.
    + intros c. rewrite wire_app, wire_one. apply no_bad_app; [exact (Eg c)|]. intros. eapply N4; eassumption.
  - intros [A G]. revert G. induction A as [|h s x s' A IH P T C]; intros G; [constructor|]. pose proof (Ac_more _ _ _ _ A P T C) as A'. constructor 2 with (s := s); auto; [exact (IH (good_prefix _ _ _ A' G))|].
    pose proof (actual_account _ _ A) as Q. pose proof (actual_account _ _ A') as Q'. destruct G as ((s0 & E0 & B) & (s1 & E1 & J) & Tr & Eg). rewrite Q' in E0, E1. injection E0 as <-. injection E1 as <-. constructor.
    + intros k I. destruct (sob (deeds (h ++ [x])) k) eqn:Sb; [now apply sob_ok|exfalso]. apply (proj1 (bound_exactly _ _ (play_free _ _ _ _ Q')) B). exists k. split; [|intros So; apply sob_ok in So; congruence].
      rewrite deeds_app, deeds_one, (claims_app _ _ _ _ (play_free _ _ _ _ Q)). apply in_or_app. now right.
    + exact J.
    + intros v I. apply Tr. rewrite convs_app. apply in_or_app. right. unfold convs. cbn. now rewrite app_nil_r.
    + intros c t1 e t2 i a z fin E D N. apply (Eg c). rewrite wire_app, wire_one, E, app_assoc. exact (bad_when _ _ _ _ _ _ _ D N).
Qed.

(** ** The old references are kept (TR47) *)
Theorem boundary_same h s : Actual h s -> (Boundary h <-> BoundaryOK s).
Proof. intros A. pose proof (actual_account _ _ A) as Q. split; [intros (s1 & E & B); congruence|intros B; exists s; auto]. Qed.
Theorem attribution_same h s : Actual h s -> (Attribution h <-> Judge s).
Proof. intros A. pose proof (actual_account _ _ A) as Q. split; [intros (s1 & E & B); congruence|intros B; exists s; auto]. Qed.
Definition any_q : request := mkRequest [] [] (1, 1) [] [] [].
Definition any_r : response := mkResponse (1, 1) 200 [] [] [] [].
Definition event_for (s : state) (x : act) : list (nat * xev) := match x with
  | Write _ c n => [(c, XcStart 0 any_q (repeat Byte.x00 n) (len (p_up (st_pipe s c))))]
  | Hear c n => [(c, XcRead 0 any_r (p_hpos (st_pipe s c)) (p_hpos (st_pipe s c) + n) true HFClientConn.MSend)]
  | _ => [] end.
Lemma event_ties s x s' h : does s x = Some s' -> Tied (st_log s) h -> Tied (st_log s') (h ++ [Turn [x] (event_for s x) []]).
Proof.
  intros D T c. destruct (T c) as [T1 T2]. rewrite wire_app, wire_one. unfold begun_spans, read_spans, begun, reads_in, sent_at, read_at in *. rewrite !flat_map_app, !map_app, <- T1, <- T2. cbn [tn_wire].
  destruct s as [f o l r]. destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 k n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 x n|i0 n|]; cbn [does] in D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe st_log event_for on_wire flat_map map fst snd]; rewrite ?flat_map_app; cbn [flat_map map]; rewrite ?app_nil_r;
    try (split; reflexivity); try (unfold place_; destruct (started _ _); cbn [flat_map]; rewrite ?app_nil_r; split; reflexivity).
  - destruct (c0 =? c); cbn; rewrite ?app_nil_r, ?repeat_length; split; reflexivity.
  - destruct (c0 =? c); cbn; rewrite ?app_nil_r; split; reflexivity.
Qed.
Theorem conserves e s : play true start e = Some s -> exists h, Actual h s /\ deeds h = e /\ (Boundary h <-> BoundaryOK s) /\ (Attribution h <-> Judge s).
Proof.
  intros P. assert (H : exists h, Actual h s /\ deeds h = e).
  { revert s P. induction e as [|x e IH] using rev_ind; intros s P; [injection P as <-; exists []; split; [constructor|reflexivity]|]. rewrite play_app in P. destruct (play true start e) as [s0|]; [|discriminate P]. destruct (IH _ eq_refl) as (h & A & E).
    exists (h ++ [Turn [x] (event_for s0 x) []]). split; [|now rewrite deeds_app, E]. assert (D : does s0 x = Some s) by (cbn [play] in P; destruct (_ || _); [|discriminate P]; destruct (does s0 x); [exact P|discriminate P]).
    apply (Ac_more _ s0); [exact A|exact P|exact (event_ties _ _ _ _ D (actual_tied _ _ A))|intros v []]. }
  destruct H as (h & A & E). exists h. split; [exact A|]. split; [exact E|]. split; [exact (boundary_same _ _ A)|exact (attribution_same _ _ A)].
Qed.
(** With boundaries and attribution right, the octets are ([TRGround.Right]). *)
Theorem good_right h s : Actual h s -> Good h -> Right s.
Proof. intros A (_ & J & _). exact (right_sound _ (account_run _ _ A) (proj1 (attribution_same _ _ A) J)). Qed.

(** ** What is seen of a history *)
Section Look.
Context {V : Type} (view : hist -> V).
Definition Seen (E : V) : Prop := exists h, Real h /\ view h = E.
Definition JointOK (E : V) : Prop := exists h, Real h /\ view h = E /\ Good h.
Definition AllOK (E : V) : Prop := Seen E /\ forall h, Real h -> view h = E -> Good h.
(** Of the histories that look like [E], all are right or all are wrong. *)
Definition Settles (E : V) : Prop := forall h h', Real h -> Real h' -> view h = E -> view h' = E -> Good h -> Good h'.
Theorem all_joint E : AllOK E -> JointOK E.
Proof. intros ((h & R & L) & H). exists h. auto. Qed.
Theorem one_look E : Settles E -> (JointOK E <-> AllOK E).
Proof. intros S. split; [|apply all_joint]. intros (h & R & L & G). split; [exists h; auto|]. intros h' R' L'. exact (S _ _ R R' L L' G). Qed.
Theorem must_settle E : (forall E', JointOK E' <-> AllOK E') -> Settles E.
Proof. intros H h h' R R' L L' G. apply (proj1 (H E)); [exists h; auto|exact R'|exact L']. Qed.
(** Each condition is met by a history of its own. *)
Definition ApartOK (E : V) : Prop := let W (P : hist -> Prop) := exists h, Real h /\ view h = E /\ P h in W Boundary /\ W Attribution /\ W Transformation /\ W EndGrounded.
Theorem joint_apart E : JointOK E -> ApartOK E.
Proof. intros (h & R & L & B & J & T & G). repeat split; exists h; auto. Qed.
End Look.
Theorem exact_look h : Real h -> (JointOK (fun h => h) h <-> Good h).
Proof. intros R. split; [intros (h' & _ & -> & G); exact G|intros G; exists h; auto]. Qed.

(** ** Seen step by step (TR46) *)
Section Steps.
Context {O : Type} (see : turn -> O).
Local Abbreviation J := (JointOK (map see)).
Theorem joint_restrict E E' h : Real h -> map see h = E ++ E' -> Good h -> let h1 := firstn (len E) h in Real h1 /\ map see h1 = E /\ Good h1.
Proof.
  intros R L G. cbn zeta. pose proof (firstn_skipn (len E) h) as Q. rewrite <- Q in R, G. split; [exact (real_prefix _ _ R)|]. split; [now rewrite <- firstn_map, L, firstn_app, firstn_all, Nat.sub_diag, app_nil_r|]. destruct R as (s & A). exact (good_prefix _ _ _ A G).
Qed.
Theorem joint_prefix E E' : J (E ++ E') -> J E.
Proof. intros (h & R & L & G). destruct (joint_restrict _ _ _ R L G) as (R1 & L1 & G1). now exists (firstn (len E) h). Qed.
Theorem joint_error_stays E E' : ~ J E -> ~ J (E ++ E').
Proof. intros N H. exact (N (joint_prefix _ _ H)). Qed.
End Steps.
