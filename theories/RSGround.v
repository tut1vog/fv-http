(** * REF in SD-TR's system of octets (TR33)

    [TRGround] is a system in which each octet carries whose it is, and its
    theorems need [Run true]: that the record says what was done.  Here that
    is proved for the executions of REF, not assumed.

    - [ground_run]: each history of a reachable execution is the record of a
      run of that system, made step by step.  [Mirror] says what the run did:
      each request as long as it was, no origin with more read than it had,
      each answer as long as it was, and an answer of the proxy's own marked
      as nobody's.
    - The run is there for every [cnt], what an origin had read when it
      answered, and every [n], how many octets of an answer went out.  So it
      is there for what was so; a history tells neither.  What is not here
      is a projection: no theorem says that each count of the run is the
      count of REF, event by event.  [n] is any number, not computed from
      what REF wrote.  And where [Consumed] comes before [Answered] in the
      history, the origin of the run answers with the whole request read,
      whatever [cnt] is ([cn_back]).
    - [ground_judge]: any run with such a record whose origins read no more
      than those of REF is accepted by [Judge], and is [Right].

    An answer that is passed on is not the octets that were read: the proxy
    changes fields.  So each octet of it is put down to the whole response,
    and what it carries is what the origin had read for that response. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFClientConn HFServerConn RefDesk RefRelay RefClosed.
From FvHttp Require RefUser RTSys TRObs RefClosedEx RSStatusEx RSTwoWays.
From FvHttp Require Import RSRelay RSFacts RSCommit RSApart RSBlind.
From FvHttp Require Import TRMach TREarly TRGround TRConsume RSEarly RSRight RSRegress.
Import ListNotations.
Set Default Goal Selector "!".

Lemma has_some {A} (l : list A) : l <> [] -> exists x, In x l.
Proof. destruct l as [|x l]; [now intros []|]. intros _. exists x. now left. Qed.
Lemma not_nil_nil {A} (l : list A) : ~ l <> [] -> l = [].
Proof. destruct l; [reflexivity|]. intros H. now destruct H. Qed.

Section Ground.
Variables (u0 : RefUser.user) (y : system) (svs : list (sconn * list sconn)) (w : world).
Hypothesis (Fresh : RefUser.u_conn u0 = cfresh) (Cl : Closed u0 y) (Sd : RSRelay.stands y svs w).
Local Abbreviation fact_ := (told y w).
(** How much the origin's program of connection [c] has read. *)
Definition came_to c := match nth_error (y_desks y) c with Some (h, _) => length (in_of h) | None => 0 end.
(** [s] is a state of SD-TR's system in which the origins have read what
    those of REF have, and no more. *)
Definition Reads_as (s : state) := forall c j a m, nth_error (p_eps (st_pipe s c)) j = Some (a, m) -> m <= came_to c.

(** ** Whatever run tells such a history *)
Theorem ground_intact s : Run true s -> Early y w (st_log s) -> Reads_as s -> Intact s.
Proof.
  intros R O A c j a m E. destruct (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E) as (I & _). pose proof (ea_true _ _ _ O _ I) as H.
  destruct (began_read _ _ _ Sd _ _ _ H) as (i & k & q & cl & h & d & N & D & Q & _ & -> & _). exists i, (length (queued k)).
  destruct (began_told _ _ _ Sd _ _ _ H) as (-> & _ & i' & k' & q' & N' & _ & S). rewrite N in N'. injection N' as <- <-. split.
  - apply in_split in I as (p1 & p2 & E1). rewrite E1 in O |- *. apply in_or_app. left. exact (ea_after _ _ _ O _ _ _ _ eq_refl S (B_began _ _ _ _ _)).
  - specialize (A _ _ _ _ E). unfold came_to in A. rewrite D in A. destruct (came_begins _ _ _ _ _ _ _ _ Sd N D) as (z & Z). rewrite Z, length_app. lia.
Qed.
Theorem ground_judge s : Run true s -> Early y w (st_log s) -> Reads_as s -> Judge s /\ Right s /\ Starts s /\ Within s.
Proof.
  intros R O A. pose proof (ground_intact _ R O A) as I. pose proof (early_follows _ _ _ _ Fresh Cl Sd _ O) as K.
  split; [exact (intact_judge _ R K I)|]. split; [exact (intact_right _ R K I)|]. exact (proj1 (intact_two _ _ R) I).
Qed.


(** ** Every history is told by such a run *)
(** The counts that a history does not have: what the origin had read by the
    time that it answered, and how many octets of each answer went out.
    What follows is for all of them, so for those that were. *)
Variables (cnt n : nat -> nat).
Hypothesis (Cn : forall c, 0 < came_to c -> 0 < cnt c <= came_to c).

Record Conn (a : list fact) (c : nat) (p : pipe) (r : list (msg * nat)) : Prop := {
  cn_up : forall i b, In (Sent i c 0 b) a -> p_up p = repeat i b;
  cn_up0 : (forall i b, ~ In (Sent i c 0 b) a) -> p_up p = [];
  cn_eps : In (Began c 0 0) a -> exists m, p_eps p = [(0, m)] /\ p_pos p = m /\ (m = cnt c \/ m = came_to c /\ ((exists b, In (Consumed c 0 b) a) \/ exists e, In (Answered c 0 0 e) a)) /\ ((exists b, In (Consumed c 0 b) a) \/ (exists e, In (Answered c 0 0 e) a) -> m = came_to c);
  cn_eps0 : ~ In (Began c 0 0) a -> p_eps p = [] /\ p_pos p = 0;
  cn_back : forall e, In (Answered c 0 0 e) a -> exists i b m, In (Sent i c 0 b) a /\ p_back p = repeat (repeat i m) e /\ In ((c, (0, e)), m) r /\ (m = cnt c \/ m = came_to c /\ exists b, In (Consumed c 0 b) a);
  cn_back0 : (forall e, ~ In (Answered c 0 0 e) a) -> p_back p = [];
  cn_heard : forall e, In (Read_ c 0 0 e) a -> p_heard p = [(0, e)];
  cn_heard0 : (forall e, ~ In (Read_ c 0 0 e) a) -> p_heard p = [] /\ p_hpos p = 0 }.
Record Out (a : list fact) (o : list (nat * option (list nat))) : Prop := {
  ou_put : forall i z, In (i, z) o -> In (Place i) a /\ match z with
    | Some A => exists c b m, In (Use i c 0) a /\ In (Sent i c 0 b) a /\ A = repeat i m /\ 0 < m <= came_to c
    | None => (exists c, In (Swap i c 0) a) \/ In (Own i) a end;
  ou_size : forall i, In (Place i) a -> length (filter (fun q => fst q =? i) o) = n i }.
Record Mirror (a : list fact) (s : state) : Prop := {
  mi_run : Run true s;
  mi_log : st_log s = a;
  mi_conn : forall c, Conn a c (st_pipe s c) (st_read s);
  mi_out : Out a (st_out s) }.

Definition conn_of (x : fact) := match x with Sent _ c _ _ | Began c _ _ | Consumed c _ _ | Answered c _ _ _ | Read_ c _ _ _ => Some c | _ => None end.
Lemma in_snoc {A} (a : list A) x z : In z (a ++ [x]) <-> In z a \/ z = x.
Proof. rewrite in_app_iff. cbn. intuition congruence. Qed.
Lemma more_marks a x c m : (m = cnt c \/ m = came_to c /\ ((exists b, In (Consumed c 0 b) a) \/ exists e, In (Answered c 0 0 e) a)) ->
  m = cnt c \/ m = came_to c /\ ((exists b, In (Consumed c 0 b) (a ++ [x])) \/ exists e, In (Answered c 0 0 e) (a ++ [x])).
Proof. intros [E|(E & [(b & I)|(b & I)])]; [now left|right..]; (split; [exact E|]); [left|right]; exists b; apply in_snoc; now left. Qed.
Lemma conn_keep a x c p r r' : conn_of x <> Some c -> incl r r' -> Conn a c p r -> Conn (a ++ [x]) c p r'.
Proof.
  intros N I [H1 H2 H3 H4 H5 H6 H7 H8]. constructor.
  - intros i b [J| <-]%in_snoc; [eauto|now destruct N].
  - intros H. apply H2. intros i b J. apply (H i b), in_snoc. now left.
  - intros [J| <-]%in_snoc; [|now destruct N]. destruct (H3 J) as (m & E1 & E2 & E3 & E4). exists m. do 2 (split; [assumption|]). split; [exact (more_marks _ _ _ _ E3)|].
    intros [(b & [K| <-]%in_snoc)|(e & [K| <-]%in_snoc)]; [apply E4; eauto|now destruct N|apply E4; eauto|now destruct N].
  - intros H. apply H4. intros J. apply H, in_snoc. now left.
  - intros e [J| <-]%in_snoc; [|now destruct N]. destruct (H5 _ J) as (i & b & m & E1 & E2 & E3 & E4). exists i, b, m. split; [apply in_snoc; now left|]. split; [exact E2|]. split; [exact (I _ E3)|].
    destruct E4 as [E4|(E4 & b' & K)]; [now left|right]. split; [exact E4|]. exists b'. apply in_snoc. now left.
  - intros H. apply H6. intros e J. apply (H e), in_snoc. now left.
  - intros e [J| <-]%in_snoc; [eauto|now destruct N].
  - intros H. apply H8. intros e J. apply (H e), in_snoc. now left.
Qed.
Lemma out_keep a x o : (forall i, x <> Place i) -> Out a o -> Out (a ++ [x]) o.
Proof.
  intros N [H1 H2]. constructor.
  - intros i z I. destruct (H1 _ _ I) as (P & Z). split; [apply in_snoc; now left|]. destruct z as [A|].
    + destruct Z as (c & b & m & U & S & Q). exists c, b, m. split; [apply in_snoc; now left|]. split; [apply in_snoc; now left|exact Q].
    + destruct Z as [(c & Z)|Z]; [left; exists c|right]; apply in_snoc; now left.
  - intros i [I|E]%in_snoc; [auto|]. now destruct (N i).
Qed.
Lemma touch a x s c s' : Mirror a s -> conn_of x = Some c -> Run true s' -> st_log s' = a ++ [x] -> st_out s' = st_out s -> (forall k, k <> c -> st_pipe s' k = st_pipe s k) -> incl (st_read s) (st_read s') ->
  Conn (a ++ [x]) c (st_pipe s' c) (st_read s') -> Mirror (a ++ [x]) s'.
Proof.
  intros [M1 M2 M3 M4] Cx R L O P I K. constructor; [exact R|exact L| |rewrite O; apply out_keep; [intros i ->; discriminate Cx|exact M4]].
  intros k. destruct (Nat.eq_dec k c) as [->|N]; [exact K|]. rewrite (P _ N). apply (conn_keep a x k (st_pipe s k) (st_read s)); [rewrite Cx; congruence|exact I|apply M3].
Qed.
Lemma aside a x s : Mirror a s -> conn_of x = None -> (forall i, x <> Place i) -> forall s', Run true s' -> st_pipe s' = st_pipe s -> st_out s' = st_out s -> st_read s' = st_read s -> st_log s' = a ++ [x] -> Mirror (a ++ [x]) s'.
Proof.
  intros [M1 M2 M3 M4] Cx N s' R P O Rd L. constructor; [exact R|exact L| |rewrite O; now apply out_keep].
  intros k. rewrite P, Rd. apply (conn_keep a x k (st_pipe s k) (st_read s)); [rewrite Cx; discriminate|apply incl_refl|apply M3].
Qed.
Lemma some_of (i m b : nat) : m <= b -> slice 0 m (repeat i b) = repeat i m.
Proof. intros L. unfold slice. cbn [skipn]. replace b with (m + (b - m)) by lia. rewrite repeat_app, firstn_app, repeat_length, Nat.sub_diag, (firstn_all2 (repeat i m)) by (rewrite repeat_length; lia). apply app_nil_r. Qed.

(** What the program had read is part of the one request there. *)
Lemma came_in i c b : fact_ (Sent i c 0 b) -> fact_ (Began c 0 0) -> 0 < came_to c <= b.
Proof.
  intros S H. destruct (sent_told _ _ _ _ _ _ S) as (k & q & N & _ & _ & ->). destruct (began_read _ _ _ Sd _ _ _ H) as (i' & k' & q' & cl & h & d & N' & D & _ & _ & _ & Ne & _). rewrite N in N'. injection N' as <- <-.
  unfold came_to. rewrite D. destruct (came_begins _ _ _ _ _ _ _ _ Sd N D) as (z & Z). rewrite Z, length_app. destruct (in_of h); [now destruct Ne|cbn; lia].
Qed.
Lemma came_all c b : fact_ (Consumed c 0 b) -> came_to c = b.
Proof. intros H. destruct (consumed_read _ _ _ Sd _ _ _ H) as (i & k & q & cl & h & d & _ & D & _ & _ & _ & E & ->). unfold came_to. now rewrite D, E. Qed.

Lemma copies i c e L : 0 < e -> forall k s, Run true s -> by_nat i (f_ans (gather (st_log s))) = Some (Of c 0) -> nth_error (p_heard (st_pipe s c)) 0 = Some (0, e) -> p_back (st_pipe s c) = repeat L e -> started i s = true ->
  exists s', Run true s' /\ st_pipe s' = st_pipe s /\ st_log s' = st_log s /\ st_read s' = st_read s /\ st_out s' = st_out s ++ repeat (i, Some L) k.
Proof.
  intros Le. induction k as [|k IH]; intros s R B H K T; [exists s; cbn; rewrite app_nil_r; auto|]. destruct s as [f o l r]. cbn [st_pipe st_log st_out st_read] in *.
  assert (D : does (St f o l r) (Copy i c 0 1) = Some (St f (o ++ [(i, Some L)]) l r)).
  { cbn [does]. rewrite K, repeat_length. rewrite (proj2 (Nat.leb_le _ _)) by lia. unfold place_. rewrite T, app_nil_r. destruct e; [lia|reflexivity]. }
  assert (R1 : Run true (St f (o ++ [(i, Some L)]) l r)).
  { apply (R_step _ _ _ _ R D). intros _. cbn [true_put st_log st_pipe]. rewrite B, Nat.eqb_refl, H. destruct e; [lia|reflexivity]. }
  destruct (IH _ R1) as (s' & R' & E1 & E2 & E3 & E4); cbn [st_pipe st_log st_out st_read] in *; auto.
  { unfold started. cbn [st_out]. rewrite existsb_app. cbn. rewrite Nat.eqb_refl. apply orb_true_r. }
  exists s'. rewrite E4, <- app_assoc. auto.
Qed.
Lemma settled_on a i c : Shape a -> In (Use i c 0) a -> by_nat i (f_ans (gather a)) = Some (Of c 0).
Proof.
  intros Sh U. apply in_used in U as V. destruct (by_nat i (f_ans (gather a))) as [v|] eqn:E.
  - apply look_nat in E. destruct v as [c' n'|].
    + apply in_used in E. pose proof (sh_settled _ Sh i _ _ U E eq_refl eq_refl) as Q. now injection Q as <- <-.
    + apply in_mine in E as [E|(c' & n' & E)]; discriminate (sh_settled _ Sh i _ _ U E eq_refl eq_refl).
  - exfalso. unfold by_nat in E. destruct (find _ _) eqn:F; [discriminate E|]. pose proof (find_none _ _ F _ V) as X. cbn in X. rewrite Nat.eqb_refl in X. discriminate X.
Qed.
Lemma made_on a i : (exists c, In (Swap i c 0) a) \/ In (Own i) a -> is_in (by_nat i (f_ans (gather a))) = true.
Proof.
  intros M. assert (V : In (i, Mine_) (f_ans (gather a))) by (apply mine_in; destruct M as [(c & M)|M]; eauto).
  unfold by_nat. destruct (find _ _) eqn:F; [reflexivity|]. pose proof (find_none _ _ F _ V) as X. cbn in X. rewrite Nat.eqb_refl in X. discriminate X.
Qed.
Lemma filter_other {A} (i j : nat) (v : A) k : i <> j -> filter (fun q => fst q =? i) (repeat (j, v) k) = [].
Proof. intros N. induction k as [|k IH]; [reflexivity|]. cbn. now rewrite (proj2 (Nat.eqb_neq j i)) by congruence. Qed.
Lemma filter_same {A} (i : nat) (v : A) k : length (filter (fun q => fst q =? i) (repeat (i, v) k)) = k.
Proof. induction k as [|k IH]; [reflexivity|]. cbn. rewrite Nat.eqb_refl. cbn. now rewrite IH. Qed.
(** The octets of answer [i] have been put. *)
Lemma put_all a i z o : ~ In (Place i) a -> Out a o -> match z with
    | Some A => exists c b m, In (Use i c 0) a /\ In (Sent i c 0 b) a /\ A = repeat i m /\ 0 < m <= came_to c
    | None => (exists c, In (Swap i c 0) a) \/ In (Own i) a end -> Out (a ++ [Place i]) (o ++ repeat (i, z) (n i)).
Proof.
  intros N [H1 H2] Z. assert (Up : forall j w0, match w0 with
    | Some A => exists c b m, In (Use j c 0) a /\ In (Sent j c 0 b) a /\ A = repeat j m /\ 0 < m <= came_to c
    | None => (exists c, In (Swap j c 0) a) \/ In (Own j) a end -> match w0 with
    | Some A => exists c b m, In (Use j c 0) (a ++ [Place i]) /\ In (Sent j c 0 b) (a ++ [Place i]) /\ A = repeat j m /\ 0 < m <= came_to c
    | None => (exists c, In (Swap j c 0) (a ++ [Place i])) \/ In (Own j) (a ++ [Place i]) end).
  { intros j [A|]; [intros (c & b & m & U & S & Q); exists c, b, m; split; [apply in_snoc; now left|]; split; [apply in_snoc; now left|exact Q]|].
    intros [(c & I)|I]; [left; exists c|right]; apply in_snoc; now left. }
  constructor.
  - intros j v I. apply in_app_or in I as [I|I].
    + destruct (H1 _ _ I) as [P V]. split; [apply in_snoc; now left|now apply Up].
    + apply repeat_spec in I. injection I as -> ->. split; [apply in_snoc; now right|now apply Up].
  - intros j [I|E]%in_snoc.
    + rewrite filter_app, length_app, (H2 _ I). rewrite filter_other by (intros ->; contradiction). cbn. lia.
    + injection E as ->. rewrite filter_app, length_app, filter_same. replace (filter _ o) with (@nil (nat * option (list nat))); [reflexivity|]. symmetry.
      apply not_nil_nil. intros [[k v] J]%has_some. apply filter_In in J as [J E]. apply Nat.eqb_eq in E. cbn in E. subst k. exact (N (proj1 (H1 _ _ J))).
Qed.

Lemma step_on s x s' : Run true s -> does s x = Some s' -> true_put s x = true -> Run true s'.
Proof. intros R D T. exact (R_step _ _ _ _ R D (fun _ => T)). Qed.
Lemma mirror_step a x s : Early y w (a ++ [x]) -> (forall i, x = Place i -> 0 < n i) -> Mirror a s -> exists s', Mirror (a ++ [x]) s'.
Proof.
  intros O Np M. pose proof M as [R L K Ou]. destruct (always_ready _ _ _ _ Fresh Cl Sd a x [] O) as [Sh Rd].
  assert (Tr : forall z, In z a -> fact_ z) by (intros z I; apply (ea_true _ _ _ O), in_snoc; now left). assert (Tx : fact_ x) by (apply (ea_true _ _ _ O), in_snoc; now right).
  destruct s as [f o l r]. cbn [st_log st_pipe st_out st_read] in *. subst l.
  destruct Rd as [i c b Lb N|i c b Is N|i c b Is Ib N|c e Le Ib N|c e Is N|i c e Ir U|i c e Ir U|i U|i c e b Iu Ir Is Ib If|i Md|].
  - (* Sent *) pose proof (K c) as [H1 H2 H3 H4 H5 H6 H7 H8]. specialize (H2 (fun i0 b0 => N i0 0 b0)).
    destruct (f c) as [up pos ep bk hp hd] eqn:Fc; cbn [p_up p_pos p_eps p_back p_hpos p_heard] in *. subst up.
    assert (D : does (St f o a r) (Write i c b) = Some (St (set f c (Pipe (repeat i b) pos ep bk hp hd)) o (a ++ [Sent i c 0 b]) r)) by (cbn [does]; rewrite Fc, (proj2 (Nat.ltb_lt _ _) Lb); reflexivity).
    eexists. refine (touch a (Sent i c 0 b) _ c _ M eq_refl (step_on _ _ _ R D eq_refl) eq_refl eq_refl _ (incl_refl _) _); [intros k Nk; exact (set_other _ _ _ _ Nk)|]. cbn [st_pipe st_read]. rewrite set_same.
    constructor; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + intros i' b' [I|E]%in_snoc; [destruct (N _ _ _ I)|now injection E as -> ->].
    + intros H. destruct (H i b). apply in_snoc. now right.
    + intros [I|E]%in_snoc; [|discriminate E]. destruct (H3 I) as (m & E1 & E2 & E3 & E4). exists m. do 2 (split; [assumption|]). split; [exact (more_marks _ _ _ _ E3)|]. intros [(b' & [J|J]%in_snoc)|(e & [J|J]%in_snoc)]; try discriminate J; apply E4; eauto.
    + intros H. apply H4. intros I. apply H, in_snoc. now left.
    + intros e [I|E]%in_snoc; [|discriminate E]. destruct (H5 _ I) as (i' & b' & m & J & _). destruct (N _ _ _ J).
    + intros H. apply H6. intros e I. apply (H e), in_snoc. now left.
    + intros e [I|E]%in_snoc; [auto|discriminate E].
    + intros H. apply H8. intros e I. apply (H e), in_snoc. now left.
  - (* Began *) pose proof (K c) as [H1 H2 H3 H4 H5 H6 H7 H8]. specialize (H1 _ _ Is). destruct (H4 (N 0 0)) as [E1 E2]. pose proof (came_in _ _ _ (Tr _ Is) Tx) as [L1 L2]. pose proof (Cn _ L1) as [L3 L4].
    destruct (f c) as [up pos ep bk hp hd] eqn:Fc; cbn [p_up p_pos p_eps p_back p_hpos p_heard] in *. subst up pos ep.
    assert (D : does (St f o a r) (Begin c (cnt c)) = Some (St (set f c (Pipe (repeat i b) (cnt c) [(0, cnt c)] bk hp hd)) o (a ++ [Began c 0 0]) r)).
    { cbn [does]. rewrite Fc. cbn [p_up p_pos p_eps p_back p_hpos p_heard Nat.add app length]. rewrite repeat_length, (proj2 (Nat.ltb_lt _ _) L3), (proj2 (Nat.leb_le _ _)) by lia. reflexivity. }
    assert (Na : forall e, ~ In (Answered c 0 0 e) a). { intros e I. exact (N _ _ (early_cause _ _ _ _ _ _ _ O I Tx (B_answered _ _ _ _ _))). }
    assert (Nc : forall e, ~ In (Consumed c 0 e) a). { intros e I. exact (N _ _ (early_cause _ _ _ _ _ _ _ O I Tx (B_consumed _ _ _ _))). }
    eexists. refine (touch a (Began c 0 0) _ c _ M eq_refl (step_on _ _ _ R D eq_refl) eq_refl eq_refl _ (incl_refl _) _); [intros k Nk; exact (set_other _ _ _ _ Nk)|]. cbn [st_pipe st_read]. rewrite set_same.
    constructor; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + intros i' b' [I|E]%in_snoc; [|discriminate E]. now destruct (sh_sent _ Sh _ _ _ _ _ _ _ Is I) as (<- & _ & <-).
    + intros H. destruct (H i b). apply in_snoc. now left.
    + intros _. exists (cnt c). split; [reflexivity|]. split; [reflexivity|]. split; [now left|]. intros [(b' & [J|J]%in_snoc)|(e & [J|J]%in_snoc)]; try discriminate J; [destruct (Nc _ J)|destruct (Na _ J)].
    + intros H. destruct H. apply in_snoc. now right.
    + intros e [I|E]%in_snoc; [destruct (Na _ I)|discriminate E].
    + intros H. apply H6. intros e I. apply (H e), in_snoc. now left.
    + intros e [I|E]%in_snoc; [auto|discriminate E].
    + intros H. apply H8. intros e I. apply (H e), in_snoc. now left.
  - (* Consumed *) pose proof (K c) as [H1 H2 H3 H4 H5 H6 H7 H8]. specialize (H1 _ _ Is). destruct (H3 Ib) as (m & E1 & E2 & E3 & _). pose proof (came_in _ _ _ (Tr _ Is) (Tr _ Ib)) as [L1 L2]. pose proof (Cn _ L1) as [L3 L4]. pose proof (came_all _ _ Tx) as Ca.
    destruct (f c) as [up pos ep bk hp hd] eqn:Fc; cbn [p_up p_pos p_eps p_back p_hpos p_heard] in *. subst up pos ep. assert (Lm : m <= b) by (destruct E3; lia).
    assert (D : does (St f o a r) (More c (b - m)) = Some (St (set f c (Pipe (repeat i b) b [(0, b)] bk hp hd)) o a r)).
    { cbn [does]. rewrite Fc. cbn [p_up p_pos p_eps p_back p_hpos p_heard Nat.add app length rev]. rewrite repeat_length, Nat.eqb_refl, (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. now replace (m + (b - m)) with b by lia. }
    pose proof (step_on _ _ _ R D eq_refl) as R1.
    assert (D1 : does (St (set f c (Pipe (repeat i b) b [(0, b)] bk hp hd)) o a r) (End c) = Some (St (set f c (Pipe (repeat i b) b [(0, b)] bk hp hd)) o (a ++ [Consumed c 0 b]) r)) by (cbn [does]; now rewrite set_same).
    eexists. refine (touch a (Consumed c 0 b) _ c _ M eq_refl (step_on _ _ _ R1 D1 eq_refl) eq_refl eq_refl _ (incl_refl _) _); [intros k Nk; exact (set_other _ _ _ _ Nk)|]. cbn [st_pipe st_read]. rewrite set_same.
    constructor; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + intros i' b' [I|E]%in_snoc; [|discriminate E]. now destruct (sh_sent _ Sh _ _ _ _ _ _ _ Is I) as (<- & _ & <-).
    + intros H. destruct (H i b). apply in_snoc. now left.
    + intros _. exists b. split; [reflexivity|]. split; [reflexivity|]. split; [right; split; [now symmetry|left; exists b; apply in_snoc; now right]|]. intros _. now symmetry.
    + intros H. destruct H. apply in_snoc. now left.
    + intros e [I|E]%in_snoc; [|discriminate E]. destruct (H5 _ I) as (i' & b' & m' & J1 & J2 & J3 & J4). exists i', b', m'. split; [apply in_snoc; now left|]. split; [exact J2|]. split; [exact J3|].
      destruct J4 as [J4|(J4 & b1 & J5)]; [now left|right; split; [exact J4|exists b1; apply in_snoc; now left]].
    + intros H. apply H6. intros e I. apply (H e), in_snoc. now left.
    + intros e [I|E]%in_snoc; [auto|discriminate E].
    + intros H. apply H8. intros e I. apply (H e), in_snoc. now left.
  - (* Answered *) destruct (began_told _ _ _ Sd _ _ _ (Tr _ Ib)) as (_ & _ & i & k0 & q0 & _ & _ & S0). pose proof (early_cause _ _ _ _ _ _ _ O Ib S0 (B_began _ _ _ _ _)) as Is. set (b := length (queued k0)) in *. clearbody b.
    pose proof (K c) as [H1 H2 H3 H4 H5 H6 H7 H8]. specialize (H1 _ _ Is). specialize (H6 (fun e0 => N 0 0 e0)). destruct (H3 Ib) as (m & E1 & E2 & E3 & E4). pose proof (came_in _ _ _ (Tr _ Is) (Tr _ Ib)) as [L1 L2]. pose proof (Cn _ L1) as [L3 L4].
    destruct (f c) as [up pos ep bk hp hd] eqn:Fc; cbn [p_up p_pos p_eps p_back p_hpos p_heard] in *. subst up pos ep bk. assert (Lm : 0 < m <= came_to c) by (destruct E3; lia).
    assert (D : does (St f o a r) (Say c 0 e) = Some (St (set f c (Pipe (repeat i b) m [(0, m)] (repeat (repeat i m) e) hp hd)) o (a ++ [Answered c 0 0 e]) (r ++ [((c, (0, e)), m)]))).
    { cbn [does]. rewrite Fc. cbn [p_up p_pos p_eps p_back p_hpos p_heard Nat.add app length nth_error]. rewrite (proj2 (Nat.ltb_lt _ _) Le), some_of by lia. reflexivity. }
    pose proof (step_on _ _ _ R D eq_refl) as R1.
    assert (D1 : does (St (set f c (Pipe (repeat i b) m [(0, m)] (repeat (repeat i m) e) hp hd)) o (a ++ [Answered c 0 0 e]) (r ++ [((c, (0, e)), m)])) (More c (came_to c - m)) =
      Some (St (set (set f c (Pipe (repeat i b) m [(0, m)] (repeat (repeat i m) e) hp hd)) c (Pipe (repeat i b) (came_to c) [(0, came_to c)] (repeat (repeat i m) e) hp hd)) o (a ++ [Answered c 0 0 e]) (r ++ [((c, (0, e)), m)]))).
    { cbn [does]. rewrite set_same. cbn [p_up p_pos p_eps p_back p_hpos p_heard Nat.add app length rev]. rewrite repeat_length, Nat.eqb_refl, (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. now replace (m + (came_to c - m)) with (came_to c) by lia. }
    eexists. refine (touch a (Answered c 0 0 e) _ c _ M eq_refl (step_on _ _ _ R1 D1 eq_refl) eq_refl eq_refl _ _ _); [intros k Nk; cbn [st_pipe]; now rewrite !(set_other _ _ _ _ Nk)|apply incl_appl, incl_refl|]. cbn [st_pipe st_read]. rewrite set_same.
    constructor; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + intros i' b' [I|E]%in_snoc; [|discriminate E]. now destruct (sh_sent _ Sh _ _ _ _ _ _ _ Is I) as (<- & _ & <-).
    + intros H. destruct (H i b). apply in_snoc. now left.
    + intros _. exists (came_to c). split; [reflexivity|]. split; [reflexivity|]. split; [right; split; [reflexivity|right; exists e; apply in_snoc; now right]|]. reflexivity.
    + intros H. destruct H. apply in_snoc. now left.
    + intros e' [I|E]%in_snoc; [destruct (N _ _ _ I)|injection E as ->]. exists i, b, m. split; [apply in_snoc; now left|]. split; [reflexivity|]. split; [apply in_or_app; right; now left|].
      destruct E3 as [E3|(E3 & [(b1 & J)|(e1 & J)])]; [now left| |destruct (N _ _ _ J)]. right. split; [exact E3|]. exists b1. apply in_snoc. now left.
    + intros H. destruct (H e). apply in_snoc. now right.
    + intros e' [I|E]%in_snoc; [auto|discriminate E].
    + intros H. apply H8. intros e' I. apply (H e'), in_snoc. now left.
  - (* Read_ *) pose proof (K c) as [H1 H2 H3 H4 H5 H6 H7 H8]. destruct (H8 (fun e0 => N 0 0 e0)) as [E1 E2]. destruct (H5 _ Is) as (i & b & m & J1 & J2 & J3 & J4).
    assert (Le : 0 < e). { pose proof (Tr _ Is) as T. inversion T; subst; match goal with T : text_of ?h ?d <> [] |- _ => destruct (text_of h d); [now destruct T|cbn; lia] end. }
    destruct (f c) as [up pos ep bk hp hd] eqn:Fc; cbn [p_up p_pos p_eps p_back p_hpos p_heard] in *. subst bk hp hd.
    assert (D : does (St f o a r) (Hear c e) = Some (St (set f c (Pipe up pos ep (repeat (repeat i m) e) e [(0, e)])) o (a ++ [Read_ c 0 0 e]) r)).
    { cbn [does]. rewrite Fc. cbn [p_up p_pos p_eps p_back p_hpos p_heard Nat.add app length]. rewrite repeat_length, (proj2 (Nat.ltb_lt _ _) Le), Nat.leb_refl. reflexivity. }
    eexists. refine (touch a (Read_ c 0 0 e) _ c _ M eq_refl (step_on _ _ _ R D eq_refl) eq_refl eq_refl _ (incl_refl _) _); [intros k Nk; exact (set_other _ _ _ _ Nk)|]. cbn [st_pipe st_read]. rewrite set_same.
    constructor; cbn [p_up p_pos p_eps p_back p_hpos p_heard].
    + intros i' b' [I|E]%in_snoc; [auto|discriminate E].
    + intros H. apply H2. intros i' b' I. apply (H i' b'), in_snoc. now left.
    + intros [I|E]%in_snoc; [|discriminate E]. destruct (H3 I) as (m' & Q1 & Q2 & Q3 & Q4). exists m'. do 2 (split; [assumption|]). split; [exact (more_marks _ _ _ _ Q3)|]. intros [(b' & [J|J]%in_snoc)|(e' & [J|J]%in_snoc)]; try discriminate J; apply Q4; eauto.
    + intros H. apply H4. intros I. apply H, in_snoc. now left.
    + intros e' [I|E]%in_snoc; [|discriminate E]. destruct (sh_answered _ Sh _ _ _ _ _ _ _ Is I) as (_ & _ & _ & _ & <-). exists i, b, m. split; [apply in_snoc; now left|]. split; [reflexivity|]. split; [exact J3|].
      destruct J4 as [J4|(J4 & b1 & J5)]; [now left|right; split; [exact J4|exists b1; apply in_snoc; now left]].
    + intros H. destruct (H e). apply in_snoc. now left.
    + intros e' [I|E]%in_snoc; [destruct (N _ _ _ I)|now injection E as ->].
    + intros H. destruct (H e). apply in_snoc. now right.
  - eexists. exact (aside a (Use i c 0) _ M eq_refl ltac:(discriminate) _ (step_on _ (Pick i c 0) _ R eq_refl eq_refl) eq_refl eq_refl eq_refl eq_refl).
  - eexists. exact (aside a (Swap i c 0) _ M eq_refl ltac:(discriminate) _ (step_on _ (Change i c 0) _ R eq_refl eq_refl) eq_refl eq_refl eq_refl eq_refl).
  - eexists. exact (aside a (Own i) _ M eq_refl ltac:(discriminate) _ (step_on _ (Make i) _ R eq_refl eq_refl) eq_refl eq_refl eq_refl eq_refl).
  - (* Place, passed on *) pose proof (K c) as [H1 H2 H3 H4 H5 H6 H7 H8]. destruct (H5 _ Is) as (i' & b' & m & J1 & J2 & J3 & J4). destruct (sh_sent _ Sh _ _ _ _ _ _ _ If J1) as (<- & _ & <-). specialize (H7 _ Ir).
    assert (Le : 0 < e). { pose proof (Tr _ Is) as T. inversion T; subst; match goal with T : text_of ?h ?d <> [] |- _ => destruct (text_of h d); [now destruct T|cbn; lia] end. }
    pose proof (came_in _ _ _ (Tr _ If) (Tr _ Ib)) as [L1 L2]. pose proof (Cn _ L1) as [L3 L4]. assert (Lm : 0 < m <= came_to c) by (destruct J4 as [J4|(J4 & _)]; lia).
    assert (Nx : ~ In (Place i) a) by exact (ea_once _ _ _ O a (Place i) [] eq_refl eq_refl). pose proof (settled_on _ _ _ Sh Iu) as Bi. pose proof (Np _ eq_refl) as Ln.
    assert (T0 : started i (St f o a r) = false). { apply not_true_iff_false. intros T. apply started_ok in T as (z & T). exact (Nx (proj1 (ou_put _ _ Ou _ _ T))). }
    assert (D : does (St f o a r) (Copy i c 0 1) = Some (St f (o ++ [(i, Some (repeat i m))]) (a ++ [Place i]) r)).
    { cbn [does]. rewrite J2, repeat_length, (proj2 (Nat.leb_le _ _)) by lia. unfold place_. rewrite T0. destruct e; [lia|reflexivity]. }
    assert (R1 : Run true (St f (o ++ [(i, Some (repeat i m))]) (a ++ [Place i]) r)).
    { apply (step_on _ _ _ R D). cbn [true_put st_log st_pipe]. rewrite Bi, Nat.eqb_refl, H7. destruct e; [lia|reflexivity]. }
    destruct (copies i c e (repeat i m) Le (n i - 1) _ R1) as (s' & R2 & Q1 & Q2 & Q3 & Q4); cbn [st_pipe st_log st_read st_out] in *.
    + rewrite gather_snoc. destruct (gather a) as [g1 g2 g3 g4 g5 g6]. exact Bi.
    + now rewrite H7.
    + exact J2.
    + unfold started. cbn [st_out]. rewrite existsb_app. cbn. rewrite Nat.eqb_refl. apply orb_true_r.
    + exists s'. constructor; [exact R2|exact Q2| |].
      * intros k. rewrite Q1, Q3. apply (conn_keep a (Place i) k (f k) r r); [discriminate|apply incl_refl|apply K].
      * rewrite Q4, <- app_assoc. change ([(i, Some (repeat i m))] ++ repeat (i, Some (repeat i m)) (n i - 1)) with (repeat (i, Some (repeat i m)) (S (n i - 1))). replace (S (n i - 1)) with (n i) by lia.
        apply put_all; [exact Nx|exact Ou|]. exists c, b, m. auto.
  - (* Place, the proxy's own *) assert (Nx : ~ In (Place i) a) by exact (ea_once _ _ _ O a (Place i) [] eq_refl eq_refl). pose proof (Np _ eq_refl) as Ln.
    assert (T0 : started i (St f o a r) = false). { apply not_true_iff_false. intros T. apply started_ok in T as (z & T). exact (Nx (proj1 (ou_put _ _ Ou _ _ T))). }
    assert (D : does (St f o a r) (TRGround.Fresh i (n i)) = Some (St f (o ++ repeat (i, None) (n i)) (a ++ [Place i]) r)) by (cbn [does]; unfold place_; rewrite T0, (proj2 (Nat.ltb_lt _ _) Ln); reflexivity).
    eexists. constructor; [exact (step_on _ _ _ R D (made_on _ _ Md))|reflexivity| |].
    + intros k. apply (conn_keep a (Place i) k (f k) r r); [discriminate|apply incl_refl|apply K].
    + cbn [st_out]. now apply put_all.
  - eexists. exact (aside a (Halt) _ M eq_refl ltac:(discriminate) _ (step_on _ Stop _ R eq_refl eq_refl) eq_refl eq_refl eq_refl eq_refl).
Qed.
Lemma early_init a x : Early y w (a ++ [x]) -> Early y w a.
Proof.
  intros [H1 H2 H3]. constructor.
  - intros z I. apply H1, in_snoc. now left.
  - intros a1 z b ->. apply (H2 a1 z (b ++ [x])). now rewrite <- app_assoc.
  - intros a1 z b t ->. apply (H3 a1 z (b ++ [x])). now rewrite <- app_assoc.
Qed.
Theorem ground_run p : Early y w p -> (forall i, In (Place i) p -> 0 < n i) -> exists s, Mirror p s.
Proof.
  induction p as [|x a IH] using rev_ind; intros O N.
  - exists start. constructor; [constructor|reflexivity| |constructor; [intros i z []|intros i []]]. intros c. constructor; cbn; try (intros; contradiction); auto.
  - destruct (IH (early_init _ _ O)) as (s & M); [intros i I; apply N, in_snoc; now left|]. apply (mirror_step a x s O); [intros i ->; apply N, in_snoc; now right|exact M].
Qed.
(** Such a run reads what the origins of REF have read. *)
Lemma mirror_reads p s : Early y w p -> Mirror p s -> Reads_as s.
Proof.
  intros O [R L K _] c j a m E. destruct (t_eps _ _ _ (told_run _ _ R) _ _ _ _ E) as (I & _). rewrite L in I. pose proof (ea_true _ _ _ O _ I) as T. destruct (began_told _ _ _ Sd _ _ _ T) as (-> & -> & i & k & q & N & _ & S).
  destruct (cn_eps _ _ _ _ (K c) I) as (m' & E1 & _ & E3 & _). rewrite E1 in E. injection E as <-. pose proof (came_in _ _ _ S T) as [L1 _]. pose proof (Cn _ L1). destruct E3 as [E3|(E3 & _)]; lia.
Qed.
End Ground.
