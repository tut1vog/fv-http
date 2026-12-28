(** * RS-V: REF executions as histories of SD-TR's machine with early answers (RS49)

    The machine is [TREarly], as SD-TR wrote it.  [told] are the facts of an
    execution of the HTTP/1.1 closed system, [before] what has to be there
    first, [Early] the histories that respect it.

    - [all_octets]: what the proxy read as a response is all that the origin
      server had to say, whether or not it had read the request whole.
      [RSFacts.same_octets] had the second as a premise.
    - [early_follows]: the machine accepts every such history, of every
      execution reached.  [early_exists]: there is one that leaves nothing
      out.  Nothing is asked of the origin servers.
    - [early_enough], [early_verdict]: with this verdict what the user and
      the proxy have is enough, and it is Safe once both are done.
      [early_again]: so on the executions of RS-IV and [RSBlind] too.
    - [machines_part]: the first machine asks one thing more, that whoever
      answers has read the request whole.

    REF has one request on each upstream connection.  So the numbers of
    requests and responses are 0 here, and what [TREarly] says of a second
    request on a connection is not put to use. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Cantor.
From FvHttp Require Import RTSys RTAbort TRMach.
From FvHttp Require TRObs.
From FvHttp Require Import Bytes Spec SpRun Response RSer HFOctets HFAssoc HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFProxy.
From FvHttp Require Import RefCore RefPolicy RefServer RefRender RefLife RefTimed.
From FvHttp Require Import RefTransport RefDesk RefRelay RefRelayJoint RefClosed.
From FvHttp Require RefUser RefRelayConform RefOriginRun Conditional RefClosedEx.
From FvHttp Require Import RSReads RSRelay RSFate RSSeat RSFacts RSCommit RSApart RSBlind.
From FvHttp Require RefClosedEx.
From FvHttp Require Import TREarly.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The octets of an answer, whole or hasty *)
Lemma exact_octets ro e m u r0 k2 x z r w cl : RspOctets rstrict m u r0 k2 -> u = x ++ z -> framed m r -> ClientSays ro e m x (CRead r w cl) -> w = [] /\ z = [].
Proof.
  intros O Eu Fr Rs. subst u. destruct (client_reads _ _ _ _ _ _ _ Rs) as [(u' & X & O2)|(_ & X & _)].
  - pose proof (proj2 (O false) []) as A1. pose proof (proj2 (O2 false) (w ++ z)) as A2. cbv beta in A1, A2. rewrite app_nil_r, X, <- app_assoc in A1.
    destruct (Response.resp_unique _ _ _ _ _ _ _ _ _ _ _ A1 A2) as [_ Q]. symmetry in Q. now apply app_eq_nil in Q.
  - exfalso. destruct (byclose_more _ _ _ _ z X) as (r2 & X2).
    pose proof (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) O false) []) as A1. cbv beta in A1. rewrite app_nil_r in A1. exact (byclose_only _ _ _ _ _ _ X2 A1).
Qed.
Lemma head_method x y q q' cl : HeadOf x q -> ReqOctets strict (x ++ y) q' cl -> req_method q = req_method q'.
Proof.
  intros H O. apply (head_of_more _ _ y) in H. destruct H as (d & H & _). pose proof (proj2 O []) as R. cbv beta in R. rewrite app_nil_r in R.
  apply (Mono.Req_mono _ _ (Mono.profile_le_strict lenient_req)) in R. inversion R; subst.
  match goal with G : Head lenient_req (x ++ y) _ _ _ |- _ => destruct (head_one _ _ _ _ _ _ _ _ H G) as (L & _) end. cbn [req_method]. congruence.
Qed.
(** What the proxy read as the response is all that the origin's program had
    to say, when it had read the request and when it had not. *)
Theorem all_octets u0 y svs w c i k h d n r : RefUser.u_conn u0 = cfresh -> Closed u0 y -> RSRelay.stands y svs w -> nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) ->
  In (n, r) (c_got k) -> c_in k = [] /\ c_all k = text_of h d.
Proof.
  intros U C S N D I. destruct (hasty_answer r) eqn:Ha; [|apply (heard_tells _ _ _ _ _ _ _ _ _ _ S N D I) in Ha as (q & Rd); exact (same_octets _ _ _ _ _ _ _ _ _ _ _ _ U C S N D Rd I)].
  destruct (desk_attends _ _ _ _ _ _ _ _ S N D) as (A & z0 & Z). destruct (read_whole _ _ _ _ _ _ _ _ S N I) as (qs & cl0 & Sq & G & If & Rs).
  pose proof (up_framed _ _ _ _ _ _ _ _ _ _ S N D Sq G) as Fr.
  assert (T : exists z, text_of h d = c_all k ++ z) by (unfold text_of; rewrite Z, <- app_assoc; eauto). destruct T as (z & T).
  destruct (attends_word _ _ A) as [E _|f q z1 c1 r1 u cl k1 more E R X|f r1 Hr Oc Nr X _|more X].
  - exfalso. rewrite T in E. apply app_eq_nil in E as [E _]. rewrite E in Rs. exact (RSFacts.nothing_read _ _ _ _ _ Rs).
  - exfalso. assert (Ne : c_all k <> []) by (intros Y; rewrite Y in Rs; exact (RSFacts.nothing_read _ _ _ _ _ Rs)).
    assert (Y : hasty_answer r = false); [|congruence]. apply (heard_tells _ _ _ _ _ _ _ _ _ _ S N D I). exists q. split; [left; rewrite Z; intros X0; now apply app_eq_nil in X0|eauto].
  - destruct S as (B & S'). pose proof (conj B S' : RSRelay.stands y svs w) as S. destruct S' as (_ & _ & Up & Ds).
    destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
    destruct (Ds _ _ _ _ _ D N2) as (_ & _ & Ai & _). destruct (Up _ _ _ N) as (Ju & _). unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. cbn [fst] in Ju.
    destruct (conn_ends _ _ _ _ Ju) as (Kr & _ & (b & Bo) & _). rewrite Ai in Bo. destruct (sent_text _ Kr _ Sq) as (cl' & V). unfold queued in V. rewrite Bo, <- app_assoc in V.
    destruct (Oc (req_method qs)) as (k1 & O1); [intros q0 H0 _; exact (head_method _ _ _ _ _ H0 V)|]. rewrite T in X.
    destruct (exact_octets _ _ _ _ _ _ _ _ _ _ _ (wire_ok f _ _ _ _ O1) (eq_sym X) Fr Rs) as [Wi Zi]. split; [exact Wi|]. now rewrite T, Zi, app_nil_r.
  - exfalso. rewrite T in X. destruct (first_sim _ _ _ _ _ _ _ _ _ _ _ _ _ (hundred Conditional.s_GET) X Rs) as [Q1 _]. rewrite <- Q1 in If. discriminate If.
Qed.
Lemma requests_text k : KRun upc cfresh k -> c_sent k = [] -> queued k = [].
Proof. intros R E. pose proof (client_texts _ _ R) as T. rewrite E in T. unfold queued. inversion T; subst; congruence. Qed.

(** ** The facts of an execution *)
Inductive told (y : system) (w : world) : fact -> Prop :=
| F_sent c i k q : nth_error (w_ups w) c = Some (i, k) -> c_sent k = [q] -> told y w (Sent i c 0 (length (queued k)))
| F_began c i k h d : nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> in_of h <> [] -> told y w (Began c 0 0)
| F_consumed c i k h d q z cl : nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> read_there h d q -> server_says RefCore.reader EOpen (in_of h) = SRead q z cl ->
    told y w (Consumed c 0 (length (in_of h) - length z))
| F_answered c i k h d : nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> text_of h d <> [] -> told y w (Answered c 0 0 (length (text_of h d)))
| F_read c i k n r : nth_error (w_ups w) c = Some (i, k) -> In (n, r) (c_got k) -> told y w (Read_ c 0 0 (length (c_all k) - length (c_in k)))
| F_use i c : happened y w (Ev (ERelay i c)) -> told y w (Use i c 0)
| F_swap i c : happened y w (Ev (EReplace i c)) -> told y w (Swap i c 0)
| F_own i : happened y w (Ev (EOwn i)) \/ happened y w (Nt (NFail i)) -> told y w (Own i)
| F_place i : happened y w (TRMach.Put i) -> told y w (Place i)
| F_halt : told y w Halt.
Inductive before : fact -> fact -> Prop :=
| B_began i c j a b : before (Sent i c a b) (Began c j a)
| B_consumed c j a b : before (Began c j a) (Consumed c j b)
| B_answered c j a s e : before (Began c j a) (Answered c j s e)
| B_read c j n s e : before (Answered c j s e) (Read_ c n s e)
| B_use i c n s e : before (Read_ c n s e) (Use i c n)
| B_swap i c n s e : before (Read_ c n s e) (Swap i c n)
| B_place_use i c n : before (Use i c n) (Place i)
| B_place_swap i c n : before (Swap i c n) (Place i)
| B_place_own i : before (Own i) (Place i).
Definition halts (x : fact) := match x with Halt => true | _ => false end.
Record Early y w (p : list fact) : Prop := {
  ea_true : forall x, In x p -> told y w x;
  ea_once : forall a x b, p = a ++ x :: b -> halts x = false -> ~ In x a;
  ea_after : forall a x b z, p = a ++ x :: b -> told y w z -> before z x -> In z a }.
Lemma early_cause y w a x b z t : Early y w (a ++ x :: b) -> In z a -> told y w t -> before t z -> In t a.
Proof.
  intros O I T B. apply in_split in I as (a1 & a2 & ->). apply in_or_app. left. apply (ea_after _ _ _ O a1 z (a2 ++ x :: b) t); [now rewrite <- app_assoc|exact T|exact B].
Qed.

(** ** What is looked up is what was told *)
Lemma get_span {A} k (l : list (RTSys.span * A)) v : In (k, v) l -> (forall v', In (k, v') l -> v' = v) -> by_span k l = Some v.
Proof. intros I O. destruct (by_span_some _ _ _ I) as (v' & E). rewrite E. f_equal. exact (O _ (look_span _ _ _ E)). Qed.
Lemma get_msg {A} k (l : list (msg * A)) v : In (k, v) l -> (forall v', In (k, v') l -> v' = v) -> by_msg k l = Some v.
Proof.
  intros I O. unfold by_msg. destruct (find _ l) as [[k' v']|] eqn:F; [|pose proof (find_none _ _ F _ I) as X; cbn [fst] in X; now rewrite (proj2 (eqm_ok k k) eq_refl) in X].
  apply find_some in F as [I' E]. apply eqm_ok in E. cbn [fst] in E. subst k'. cbn. f_equal. exact (O _ I').
Qed.
Lemma no_msg {A} k (l : list (msg * A)) : (forall v, ~ In (k, v) l) -> is_in (by_msg k l) = false.
Proof. intros N. destruct (by_msg k l) as [v|] eqn:E; [|reflexivity]. destruct (N _ (look_msg _ _ _ E)). Qed.
Lemma mine_in i : forall p, In (Own i) p \/ (exists c n, In (Swap i c n) p) -> In (i, Mine_) (f_ans (gather p)).
Proof.
  induction p as [|x p IH] using rev_ind; [intros [[]|(c & n & [])]|]. rewrite gather_snoc. destruct (gather p) as [s g d z r a]. cbn [f_ans] in IH. intros H.
  assert (Q : In (i, Mine_) a \/ x = Own i \/ exists c n, x = Swap i c n).
  { destruct H as [I|(c & n & I)]; apply in_app_or in I as [I|[I|[]]]; subst; eauto 7. }
  destruct Q as [Q|[->|(c & n & ->)]]; [destruct x; cbn [add f_ans]; try exact Q; apply in_or_app; now left|apply in_elt..].
Qed.

Section Tell.
Variables (u0 : RefUser.user) (y : system) (svs : list (sconn * list sconn)) (w : world).
Hypothesis (Fresh : RefUser.u_conn u0 = cfresh) (Cl : RefClosed.Closed u0 y) (St : RSRelay.stands y svs w).
Local Abbreviation fact_ := (told y w).

Lemma came_sent c i k h d : nth_error (w_ups w) c = Some (i, k) -> nth_error (y_desks y) c = Some (h, d) -> in_of h <> [] -> exists q, c_sent k = [q].
Proof.
  intros N D I. destruct (one_sent _ _ _ _ _ _ St N) as [E|E]; [exfalso|exact E]. destruct St as (B & _ & _ & Up & Ds).
  destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in D; lia].
  destruct (Ds _ _ _ _ _ D N2) as (_ & _ & Ai & _). destruct (Up _ _ _ N) as (Ju & _). unfold server_at in Ju. rewrite (nth_error_nth _ _ _ N2) in Ju. cbn [fst] in Ju.
  destruct (conn_ends _ _ _ _ Ju) as (Kr & _ & (b & Bo) & _). pose proof (requests_text _ Kr E) as Q. unfold queued in Q. apply app_eq_nil in Q as [Q _]. rewrite Q, Ai in Bo. symmetry in Bo. now apply app_eq_nil in Bo as [Bo _].
Qed.
Lemma sent_some c i k q : nth_error (w_ups w) c = Some (i, k) -> c_sent k = [q] -> 0 < length (queued k).
Proof.
  intros N E. destruct St as (_ & _ & _ & Up & _). destruct (Up _ _ _ N) as (Ju & _). destruct (conn_ends _ _ _ _ Ju) as (Kr & _). destruct (sent_text _ Kr _ E) as (cl & O).
  destruct (queued k) as [|b l] eqn:Q; [destruct (proj1 O eq_refl)|cbn; lia].
Qed.
Lemma sent_told i c a b : fact_ (Sent i c a b) -> exists k q, nth_error (w_ups w) c = Some (i, k) /\ c_sent k = [q] /\ a = 0 /\ b = length (queued k).
Proof. intros H. inversion H; subst. eauto 8. Qed.
Lemma began_told c j a : fact_ (Began c j a) -> j = 0 /\ a = 0 /\ exists i k q, nth_error (w_ups w) c = Some (i, k) /\ c_sent k = [q] /\ fact_ (Sent i c 0 (length (queued k))).
Proof. intros H. inversion H; subst. match goal with N : nth_error _ _ = Some (?i, ?k) |- _ => destruct (came_sent _ _ _ _ _ N ltac:(eassumption) ltac:(assumption)) as (q & Q); do 2 (split; [reflexivity|]); exists i, k, q; do 2 (split; [assumption|]); econstructor; eassumption end. Qed.
Lemma said_told c j s e : fact_ (Answered c j s e) -> j = 0 /\ s = 0 /\ fact_ (Began c 0 0) /\ exists h d, nth_error (y_desks y) c = Some (h, d) /\ e = length (text_of h d).
Proof.
  intros H. inversion H; subst. do 2 (split; [reflexivity|]). split; [|eauto]. eapply F_began; [eassumption..|].
  match goal with N : nth_error (w_ups w) _ = _, D : nth_error (y_desks y) _ = _ |- _ => destruct (desk_attends _ _ _ _ _ _ _ _ St N D) as [A _] end. now apply (answers_after_reading _ _ A).
Qed.
Lemma read_told c n s e : fact_ (Read_ c n s e) -> n = 0 /\ s = 0 /\ fact_ (Answered c 0 0 e) /\ exists h d, nth_error (y_desks y) c = Some (h, d) /\ e = length (text_of h d).
Proof.
  intros H. inversion H as [| | | |c0 i k m r N I| | | | |]; subst. do 2 (split; [reflexivity|]). destruct (got_said _ _ _ St _ _ _ (H_got _ _ _ _ _ _ _ N I)) as (h & d & D & T & _).
  destruct (all_octets _ _ _ _ _ _ _ _ _ _ _ Fresh Cl St N D I) as [Z A]. rewrite Z, A, Nat.sub_0_r. split; [econstructor; eassumption|eauto].
Qed.
Lemma consumed_told c j b : fact_ (Consumed c j b) -> j = 0 /\ fact_ (Began c 0 0) /\ exists i k q, nth_error (w_ups w) c = Some (i, k) /\ c_sent k = [q] /\ b = length (queued k).
Proof.
  intros H. inversion H as [| |c0 i k h d q z cl N D Rd Rs| | | | | | |]; subst. split; [reflexivity|]. destruct (took_whole _ _ _ _ _ _ _ _ _ St N D Rd) as (Q & Ei & Z). split.
  - eapply F_began; [exact N|exact D|]. intros X. rewrite Ei in X. pose proof (sent_some _ _ _ _ N Q) as L. rewrite X in L. cbn in L. lia.
  - exists i, k, q. rewrite (Z _ _ Rs), Nat.sub_0_r, Ei. auto.
Qed.
Lemma conn_read i c : (happened y w (Ev (ERelay i c)) \/ happened y w (Ev (EReplace i c))) -> exists k e, nth_error (w_ups w) c = Some (i, k) /\ fact_ (Read_ c 0 0 e).
Proof.
  intros [H|H].
  - destruct (relay_got _ _ _ St _ _ H) as (k & [n r] & N & I). exists k. eexists. split; [exact N|econstructor; eassumption].
  - inversion H as [| | | | |i0 h r c0 k [n r0] F O N I| | | |]; subst; [|discriminate]. exists k. eexists. split; [exact N|econstructor; eassumption].
Qed.
(** The settling of an exchange, as a fact and as a commit. *)
Definition settling i x := match x with Use j _ _ | Swap j _ _ | Own j => j = i | _ => False end.
Lemma settling_one i x x' : fact_ x -> fact_ x' -> settling i x -> settling i x' -> x = x'.
Proof.
  assert (C : forall x, fact_ x -> settling i x -> exists z, happened y w z /\ settles_as i z /\ x = match z with Ev (ERelay j c) => Use j c 0 | Ev (EReplace j c) => Swap j c 0 | _ => Own i end).
  { intros x0 H S. inversion H; subst; try contradiction; cbn in S; subst; [eexists; split; [eassumption|split; reflexivity]..|]. match goal with O : _ \/ _ |- _ => destruct O end; (eexists; split; [eassumption|split; reflexivity]). }
  intros H H' S S'. destruct (C _ H S) as (z & Z & Sz & ->), (C _ H' S') as (z' & Z' & Sz' & ->). now rewrite (settled_one _ _ _ St _ _ _ Z Z' Sz Sz').
Qed.
Lemma place_settled i : fact_ (Place i) -> exists x, fact_ x /\ settling i x /\ before x (Place i).
Proof.
  intros H. inversion H; subst. destruct (put_settled _ _ _ ltac:(eassumption)) as (z & Z & S & C). inversion C; subst.
  - exists (Use i c 0). split; [now constructor|]. split; [reflexivity|constructor].
  - exists (Swap i c 0). split; [now constructor|]. split; [reflexivity|constructor].
  - exists (Own i). split; [constructor; now left|]. split; [reflexivity|constructor].
  - exists (Own i). split; [constructor; now right|]. split; [reflexivity|constructor].
Qed.

(** ** The machine with early answers follows every execution *)
Theorem early_follows p : Early y w p -> EOK p.
Proof.
  intros O. apply eok_iff. intros a x b E. subst p. pose proof (ea_true _ _ _ O) as Tr.
  assert (Hx : fact_ x) by (apply Tr, in_elt).
  assert (Ha : forall z, In z a -> fact_ z) by (intros z I; apply Tr, in_or_app; now left).
  assert (Nx : halts x = false -> ~ In x a) by exact (ea_once _ _ _ O a x b eq_refl).
  assert (Bx : forall z, fact_ z -> before z x -> In z a) by (intros z; exact (ea_after _ _ _ O a x b z eq_refl)).
  assert (Up : forall z t, In z a -> fact_ t -> before t z -> In t a) by (intros z t; exact (early_cause _ _ _ _ _ z t O)).
  assert (GetS : forall i c b0, In (Sent i c 0 b0) a -> by_span (c, 0) (f_sent (gather a)) = Some (b0, i)).
  { intros i c b0 I. apply get_span; [now apply in_sent|]. intros [b' i'] I'. apply in_sent in I'. destruct (sent_told _ _ _ _ (Ha _ I)) as (k & q & N & _ & _ & ->), (sent_told _ _ _ _ (Ha _ I')) as (k' & q' & N' & _ & _ & ->). congruence. }
  assert (GetB : forall c, In (Began c 0 0) a -> by_span (c, 0) (f_began (gather a)) = Some 0).
  { intros c I. apply get_span; [now apply in_began|]. intros a' I'. apply in_began in I'. now destruct (began_told _ _ _ (Ha _ I')) as (_ & -> & _). }
  assert (GetR : forall c e, In (Read_ c 0 0 e) a -> by_span (c, 0) (f_read (gather a)) = Some (0, e)).
  { intros c e I. apply get_span; [now apply in_read|]. intros [s' e'] I'. apply in_read in I'. destruct (read_told _ _ _ _ (Ha _ I)) as (_ & _ & _ & h & d & D & ->), (read_told _ _ _ _ (Ha _ I')) as (_ & -> & _ & h' & d' & D' & ->). congruence. }
  assert (GetA : forall c e, In (Answered c 0 0 e) a -> by_msg (c, (0, e)) (f_said (gather a)) = Some 0).
  { intros c e I. apply get_msg; [now apply in_said|]. intros j I'. apply in_said in I'. now destruct (said_told _ _ _ _ (Ha _ I')) as (-> & _). }
  assert (Free : forall i, settling i x -> is_in (by_nat i (f_ans (gather a))) = false).
  { intros i S. assert (No : forall z, In z a -> ~ settling i z) by (intros z I S'; apply Nx; [destruct x; try contradiction; reflexivity|now rewrite (settling_one i _ _ Hx (Ha _ I) S S')]).
    apply by_nat_not. intros [c n|] I; [apply in_used in I; exact (No _ I eq_refl)|]. apply in_mine in I as [I|(c & n & I)]; exact (No _ I eq_refl). }
  destruct x as [i c s e|c j s|c j e|c j s e|c n s e|i c n|i c n|i|i|]; cbn [allowed_ fits]; [| | | | | | | | |reflexivity].
  - destruct (sent_told _ _ _ _ Hx) as (k & q & N & Q & -> & ->). apply andb_true_iff. split; [apply Nat.ltb_lt; exact (sent_some _ _ _ _ N Q)|].
    apply forallb_forall. intros [[c' s'] [e' i']] I. unfold on. cbn [fst snd]. destruct (Nat.eqb_spec c' c) as [->|]; [exfalso|reflexivity].
    apply in_sent in I. destruct (sent_told _ _ _ _ (Ha _ I)) as (k' & q' & N' & _ & -> & ->). rewrite N in N'. injection N' as <- <-. exact (Nx eq_refl I).
  - destruct (began_told _ _ _ Hx) as (-> & -> & i & k & q & N & Q & S). rewrite (GetS _ _ _ (Bx _ S (B_began _ _ _ _ _))), is_some.
    assert (No : forall j a', ~ In (Began c j a') a) by (intros j a' I; destruct (began_told _ _ _ (Ha _ I)) as (-> & -> & _); exact (Nx eq_refl I)).
    rewrite by_span_not; [cbn [negb andb]|intros a' I; apply in_began in I; exact (No _ _ I)].
    apply forallb_forall. intros [[c' j'] a'] I. unfold on. cbn [fst snd]. destruct (Nat.eqb_spec c' c) as [->|]; [exfalso|reflexivity]. apply in_began in I. exact (No _ _ I).
  - destruct (consumed_told _ _ _ Hx) as (-> & Bg & i & k & q & N & Q & ->). rewrite by_span_not; [cbn [negb andb]|].
    2:{ intros b' I. apply in_done in I. destruct (consumed_told _ _ _ (Ha _ I)) as (_ & _ & i' & k' & q' & N' & _ & ->). rewrite N in N'. injection N' as <- <-. exact (Nx eq_refl I). }
    pose proof (Bx _ Bg (B_consumed _ _ _ _)) as Ib. rewrite (GetB _ Ib). pose proof (F_sent y w _ _ _ _ N Q) as S. rewrite (GetS _ _ _ (Up _ _ Ib S (B_began _ _ _ _ _))). apply Nat.eqb_refl.
  - destruct (said_told _ _ _ _ Hx) as (-> & -> & Bg & h & d & D & Ee). rewrite (GetB _ (Bx _ Bg (B_answered _ _ _ _ _))), is_some.
    assert (No : forall j s' e', ~ In (Answered c j s' e') a) by (intros j s' e' I; destruct (said_told _ _ _ _ (Ha _ I)) as (-> & -> & _ & h' & d' & D' & ->); rewrite D in D'; injection D' as <- <-; subst e; exact (Nx eq_refl I)).
    rewrite none_there; [cbn [negb andb]|intros [[c' [s' e']] j'] I X; cbn [fst snd] in X; apply andb_true_iff in X as [X _]; apply Nat.eqb_eq in X; subst c'; apply in_said in I; exact (No _ _ _ I)].
    now rewrite no_msg by (intros j I; apply in_said in I; exact (No _ _ _ I)).
  - destruct (read_told _ _ _ _ Hx) as (-> & -> & An & h & d & D & Ee). rewrite (GetA _ _ (Bx _ An (B_read _ _ _ _ _))), is_some.
    assert (No : forall n s' e', ~ In (Read_ c n s' e') a) by (intros n s' e' I; destruct (read_told _ _ _ _ (Ha _ I)) as (-> & -> & _ & h' & d' & D' & ->); rewrite D in D'; injection D' as <- <-; subst e; exact (Nx eq_refl I)).
    rewrite none_there; [cbn [negb andb]|intros [[c' n'] [s' e']] I X; unfold on in X; cbn [fst snd] in X; apply andb_true_iff in X as [X _]; apply Nat.eqb_eq in X; subst c'; apply in_read in I; exact (No _ _ _ I)].
    now rewrite by_span_not by (intros [s' e'] I; apply in_read in I; exact (No _ _ _ I)).
  - inversion Hx; subst. destruct (conn_read _ _ (or_introl ltac:(eassumption))) as (k & e & _ & R). rewrite (GetR _ _ (Bx _ R (B_use _ _ _ _ _))), is_some, (Free i eq_refl). reflexivity.
  - inversion Hx; subst. destruct (conn_read _ _ (or_intror ltac:(eassumption))) as (k & e & _ & R). rewrite (GetR _ _ (Bx _ R (B_swap _ _ _ _ _))), is_some, (Free i eq_refl). reflexivity.
  - now rewrite (Free i eq_refl).
  - destruct (place_settled _ Hx) as (z & Hz & Sz & Cz). pose proof (Bx _ Hz Cz) as Iz. unfold right_place.
    assert (S : exists v, In (i, v) (f_ans (gather a))).
    { destruct z; try contradiction; cbn in Sz; subst; [eexists; apply in_used; exact Iz|exists Mine_; now apply mine_in; right; eauto|exists Mine_; apply mine_in; now left]. }
    destruct S as (v0 & S). destruct (by_nat_some _ _ _ S) as (v & Ev0). rewrite Ev0. destruct v as [c n|]; [|reflexivity].
    apply look_nat, in_used in Ev0. pose proof (Ha _ Ev0) as Hu. inversion Hu; subst. destruct (conn_read _ _ (or_introl ltac:(eassumption))) as (k & e & N & R).
    pose proof (Up _ _ Ev0 R (B_use _ _ _ _ _)) as Ir. destruct (read_told _ _ _ _ R) as (_ & _ & An & _). pose proof (Up _ _ Ir An (B_read _ _ _ _ _)) as Is.
    destruct (said_told _ _ _ _ An) as (_ & _ & Bg & _). pose proof (Up _ _ Is Bg (B_answered _ _ _ _ _)) as Ib. destruct (began_told _ _ _ Bg) as (_ & _ & i' & k' & q & N' & Q & Se).
    pose proof (Up _ _ Ib Se (B_began _ _ _ _ _)) as If. rewrite N in N'. injection N' as <- <-.
    unfold owner. rewrite (GetR _ _ Ir). cbv beta iota. match goal with |- context [by_msg ?m ?l] => replace (by_msg m l) with (Some 0) by (symmetry; exact (GetA _ _ Is)) end. cbv beta iota.
    rewrite (GetB _ Ib), (GetS _ _ _ If). cbn. apply Nat.eqb_refl.
Qed.
End Tell.

(** ** There is such a history, and it leaves nothing out *)
Definition nb x := snd (Cantor.of_nat x).
Lemma nb_at c a : nb (at_ c a) = a.
Proof. unfold nb, at_. now rewrite Cantor.cancel_of_to. Qed.
(** One commit of [RSCommit] in the words of this machine.  That an origin
    server began to read is no commit there; it is told with the request. *)
Definition tell (x : commit) : list fact :=
  match x with
  | Ev (EFwd i c s e) => [Sent i c (nb s) (nb e); Began c 0 0]
  | Ev (ETake c s e) => [Consumed c 0 (nb e)]
  | Ev (ESaid c s e) => [Answered c 0 (nb s) (nb e)]
  | Ev (EGot c s e) => [Read_ c 0 (nb s) (nb e)]
  | Ev (ERelay i c) => [Use i c 0]
  | Ev (EReplace i c) => [Swap i c 0]
  | Ev (EOwn i) | Nt (NFail i) => [Own i]
  | TRMach.Put i => [Place i]
  | _ => [] end.
Definition rank (x : fact) : nat :=
  match x with Sent _ _ _ _ => 0 | Began _ _ _ => 1 | Consumed _ _ _ => 2 | Answered _ _ _ _ => 3 | Read_ _ _ _ _ => 4 | Use _ _ _ | Swap _ _ _ | Own _ => 5 | Place _ => 6 | Halt => 7 end.
Lemma before_rank z x : before z x -> rank z < rank x.
Proof. destruct 1; cbn; lia. Qed.
Lemma before_acts z x : before z x -> halts z = false.
Proof. now destruct 1. Qed.
Definition fact_eq (x y : fact) : {x = y} + {x <> y}.
Proof. repeat decide equality. Defined.
Definition layers (n : nat) (l : list fact) := flat_map (fun r => filter (fun x => rank x =? r) l) (seq 0 n).
Lemma in_layers n l x : In x (layers n l) <-> In x l /\ rank x < n.
Proof.
  unfold layers. rewrite in_flat_map. split; [intros (r & I & F); apply filter_In in F as [F E]; apply Nat.eqb_eq in E; apply in_seq in I; split; [exact F|lia]|].
  intros [I L]. exists (rank x). split; [apply in_seq; lia|apply filter_In; split; [exact I|apply Nat.eqb_refl]].
Qed.
Lemma layers_early y w l n : NoDup l -> (forall x, In x l -> told y w x /\ halts x = false) -> (forall x, told y w x -> halts x = false -> In x l) -> Early y w (layers n l).
Proof.
  intros Nd T A. induction n as [|n IH]; [constructor; [intros x []|intros [|? ?] x b E; discriminate E|intros [|? ?] x b z E; discriminate E]|].
  assert (E : layers (S n) l = layers n l ++ filter (fun x => rank x =? n) l) by (unfold layers; rewrite seq_S, flat_map_app; cbn [flat_map Nat.add]; now rewrite app_nil_r).
  assert (Cut : forall a x b, layers (S n) l = a ++ x :: b -> (exists b', layers n l = a ++ x :: b') \/ exists a', a = layers n l ++ a' /\ filter (fun x => rank x =? n) l = a' ++ x :: b).
  { intros a x b Q. rewrite E in Q. apply app_eq_app in Q as (m & [[Q1 Q2]|[Q1 Q2]]); [|right; eauto]. destruct m as [|x' m]; [right; exists []; rewrite app_nil_r in Q1; subst; now rewrite app_nil_r|].
    injection Q2 as <- _. left. eauto. }
  constructor.
  - intros x I. apply in_layers in I as [I _]. now apply T.
  - intros a x b Q H. destruct (Cut _ _ _ Q) as [(b' & Q')|(a' & -> & Q')]; [exact (ea_once _ _ _ IH _ _ _ Q' H)|]. intros I.
    assert (Rx : rank x = n) by (apply Nat.eqb_eq; exact (proj2 (proj1 (filter_In _ _ _) (eq_ind_r (fun m => In x m) (in_elt _ _ _) Q')))).
    apply in_app_or in I as [I|I]; [apply in_layers in I as [_ I]; lia|]. pose proof (NoDup_filter (fun x => rank x =? n) Nd) as F. rewrite Q' in F. apply NoDup_remove_2 in F. apply F, in_or_app. now left.
  - intros a x b z Q Hz B. destruct (Cut _ _ _ Q) as [(b' & Q')|(a' & -> & Q')]; [exact (ea_after _ _ _ IH _ _ _ _ Q' Hz B)|].
    assert (Rx : rank x = n) by (apply Nat.eqb_eq; exact (proj2 (proj1 (filter_In _ _ _) (eq_ind_r (fun m => In x m) (in_elt _ _ _) Q')))).
    apply in_or_app. left. apply in_layers. split; [exact (A _ Hz (before_acts _ _ B))|]. pose proof (before_rank _ _ B). lia.
Qed.
Definition whole_early y w p := Early y w p /\ forall x, told y w x -> halts x = false -> In x p.
Lemma told_dec_began y w c : told y w (Began c 0 0) \/ ~ told y w (Began c 0 0).
Proof.
  destruct (nth_error (w_ups w) c) as [[i k]|] eqn:N; [|right; intros H; inversion H; subst; congruence].
  destruct (nth_error (y_desks y) c) as [[h d]|] eqn:D; [|right; intros H; inversion H; subst; congruence].
  destruct (in_of h) eqn:I; [right; intros H; inversion H; subst; congruence|left; econstructor; [exact N|exact D|congruence]].
Qed.
Lemma decided {A} (P : A -> Prop) l : (forall x, In x l -> P x \/ ~ P x) -> exists m, forall x, In x m <-> In x l /\ P x.
Proof.
  induction l as [|x l IH]; intros D; [exists []; cbn; tauto|]. destruct IH as (m & M); [intros z I; apply D; now right|].
  destruct (D x (or_introl eq_refl)) as [P1|P1]; [exists (x :: m)|exists m]; intros z; cbn [In]; rewrite M; split; [intros [<-|[I Q]]; auto|intros [[<-|I] Q]; auto|intros [I Q]; auto|intros [[<-|I] Q]; [contradiction|auto]].
Qed.
Theorem early_exists u0 y svs w : RefUser.u_conn u0 = cfresh -> RefClosed.Closed u0 y -> RSRelay.stands y svs w -> exists p, whole_early y w p.
Proof.
  intros U C S. destruct (every_order _ _ _ _ U C S) as (p & O & A). pose proof (or_true _ _ _ O) as T.
  assert (Tl : forall x f, happened y w x -> In f (tell x) -> told y w f \/ exists c, f = Began c 0 0).
  { intros x f H I. inversion H; subst; cbn [tell] in I; rewrite ?nb_at in I;
      try (destruct I as [<-|[]]; left; first [now (econstructor; eassumption)|constructor; first [assumption|now left|now right]]).
    - destruct I as [<-|[<-|[]]]; [left; econstructor; eassumption|right; eauto].
    - match goal with E : stops ?x = true |- _ => destruct x as [[]|[]| | | |]; try discriminate E; destruct I end. }
  destruct (decided (told y w) (flat_map tell p)) as (m & M).
  { intros f I. apply in_flat_map in I as (x & I & F). destruct (Tl _ _ (T _ I) F) as [H|(c & ->)]; [now left|apply told_dec_began]. }
  assert (Mh : forall x, In x m -> told y w x /\ halts x = false).
  { intros f I. apply M in I as [I H]. split; [exact H|]. apply in_flat_map in I as (x & _ & F). destruct f; try reflexivity. destruct x as [[]|[]| | | |]; cbn in F; repeat (destruct F as [F|F]; try discriminate F); destruct F. }
  assert (All : forall f, told y w f -> halts f = false -> In f m).
  { intros f H Hf. apply M. split; [|exact H]. apply in_flat_map.
    assert (K : exists x, happened y w x /\ stops x = false /\ In f (tell x)); [|destruct K as (x & X & Sx & I); exists x; split; [exact (A _ X Sx)|exact I]].
    inversion H; subst; try discriminate Hf; try (eexists; split; [first [eassumption|econstructor; eassumption]|]; split; [reflexivity|cbn [tell]; rewrite ?nb_at; now left]).
    - destruct (began_told _ _ _ S _ _ _ H) as (_ & _ & i' & k' & q & N & Q & _). eexists. split; [eapply H_sent; eassumption|]. split; [reflexivity|]. right. now left.
    - match goal with X : _ \/ _ |- _ => destruct X end; (eexists; split; [eassumption|]; split; [reflexivity|now left]). }
  exists (layers 7 (nodup fact_eq m)). split.
  - apply layers_early; [apply NoDup_nodup|intros x I; apply nodup_In in I; now apply Mh|intros x H Hf; apply nodup_In; now apply All].
  - intros x H Hf. apply in_layers. split; [apply nodup_In; now apply All|destruct x; try discriminate Hf; cbn; lia].
Qed.

(** ** The verdict with early answers *)
Definition eok e := exists p, whole_early (r_sys e) (r_world e) p /\ EOK p.
Theorem early_ok e : Real e -> eok e /\ forall p, Early (r_sys e) (r_world e) p -> EOK p.
Proof.
  intros ((u0 & U & C) & S & _). assert (F : forall p, Early (r_sys e) (r_world e) p -> EOK p) by (intros p; exact (early_follows _ _ _ _ U C S p)).
  split; [|exact F]. destruct (early_exists _ _ _ _ U C S) as (p & P). exists p. split; [exact P|exact (F _ (proj1 P))].
Qed.
(** With this machine what the user and the proxy have is enough. *)
Theorem early_enough : TRObs.Enough Real eok st near_run.
Proof. intros e f De Df Q. split; [split; intros _; now apply early_ok|]. split; apply near_st; congruence. Qed.
Theorem early_verdict e : Real e -> (TRObs.Safe Real eok st near_run (near_run e) <-> st e) /\ ~ TRObs.Viol Real eok near_run (near_run e) /\ (TRObs.Pending Real eok st near_run (near_run e) <-> ~ st e).
Proof. intros D. pose proof (proj1 (early_ok _ D)) as K. destruct (TRObs.enough _ _ _ _ e early_enough D) as (A & B & C). rewrite A, B, C. tauto. Qed.
(** The two machines differ on early answers alone. *)
Theorem machines_part e : Real e -> (ok e <-> eok e /\ heeded (r_sys e) (r_hist e)).
Proof. intros D. pose proof D as ((u0 & U & C) & S & O & _). unfold ok. rewrite (follows_iff _ _ _ _ _ U C S O). pose proof (proj1 (early_ok _ D)). tauto. Qed.

(** ** The executions where the first machine refused or could not tell *)
Theorem early_again :
  (exists e, Real e /\ r_sys e = early_413 /\ ~ ok e /\ eok e /\ TRObs.Safe Real eok st near_run (near_run e)) /\
  (exists e, Real e /\ r_sys e = RefClosedEx.cut_head /\ ~ ok e /\ eok e /\ TRObs.Safe Real eok st near_run (near_run e)) /\
  exists e f, Real e /\ Real f /\ r_sys e = RSStatusEx.lost_unread /\ r_sys f = behind_back /\ near_run e = near_run f /\ ok e /\ ~ ok f /\ eok e /\ eok f /\ TRObs.Safe Real eok st near_run (near_run e).
Proof.
  assert (H : forall y, y = early_413 \/ y = RefClosedEx.cut_head -> exists e, Real e /\ r_sys e = y /\ ~ ok e /\ eok e /\ TRObs.Safe Real eok st near_run (near_run e)).
  { intros y E. destruct (hasty_reached y E) as (_ & (svs & w & p & Fa & Re) & V). destruct (V _ _ _ Fa Re) as (_ & No & Dn & _). exists (Run y svs w p). split; [exact Re|]. split; [reflexivity|]. split; [exact No|].
    split; [exact (proj1 (early_ok _ Re))|]. exact (proj2 (proj1 (early_verdict _ Re)) Dn). }
  split; [apply H; now left|]. split; [apply H; now right|].
  destruct blind_pair as (w & s1 & p1 & s2 & p2 & B). cbv zeta in B. destruct B as (R1 & R2 & N & T1 & _ & K1 & K2). exists (Run RSStatusEx.lost_unread s1 w p1), (Run behind_back s2 w p2).
  pose proof (proj1 (early_ok _ R1)) as E1. pose proof (proj1 (early_ok _ R2)) as E2. pose proof (proj2 (proj1 (early_verdict _ R1)) T1) as V. do 2 (split; [assumption|]). do 2 (split; [reflexivity|]). tauto.
Qed.
