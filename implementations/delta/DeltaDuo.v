(** * IV-XII-A, IV946 and IV949 (file DeltaDuo): one execution that grows,
      with both directions of a connection in it

    [DeltaLead] follows the requests of a connection; responses are no
    events there.  Here they are.  The client writes the requests [qs], the
    server generates the responses [es] ([itm]: for which request, and
    whether it is the final one), writes them, and they are read.  A count
    ([duo]) says how far each of these has gone.

    - [At]: an execution with progress ([QAPace.Paced]) has the state of a
      count; and what was begun, taken, generated and read in it are the
      first so many of [qs] and [es], each with its number and its place
      ([Told]);
    - [Fits]: a count that a connection can have;
    - [Before]: what may lie between two counts of one connection.  Three
      of its parts are not about growing: they are what HF-X has no event
      for ([DeltaMute] has the proofs that nothing else would do);
    - [lead]: from an execution with the count [n], every such later count
      is reached by going on from this very execution;
    - [at_more]: an execution for [qs] and [es] is one for longer lists.

    So all futures of a count go on from one execution.  No implementation
    is mentioned, and no judgement of any kind.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Mono Server SpRun Response RRole HFContext HFClientRead HFOctets HFServerRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QAFrame QARead QABound QAPace.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Texts one after another *)
Definition at_ (us : list bytes) (k : nat) : nat := len (concat (firstn k us)).
Lemma next_firstn {A : Type} (l : list A) : forall k x, nth_error l k = Some x -> firstn (S k) l = firstn k l ++ [x].
Proof. induction l as [|y l IH]; intros [|k] x E; try discriminate E; [injection E as ->; reflexivity|]. cbn [nth_error] in E. cbn [firstn app]. f_equal. exact (IH k x E). Qed.
Lemma at_next us k u : nth_error us k = Some u -> at_ us (S k) = at_ us k + len u.
Proof. intros E. unfold at_. rewrite (next_firstn _ _ _ E), concat_app, length_app. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.
Lemma at_mono us j k : j <= k -> at_ us j <= at_ us k.
Proof. intros L. unfold at_. replace (firstn j us) with (firstn j (firstn k us)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn j (firstn k us)) at 2. rewrite concat_app, length_app. lia. Qed.
Lemma at_all us : at_ us (len us) = len (concat us). Proof. unfold at_. rewrite firstn_all. reflexivity. Qed.
Lemma at_le us k : at_ us k <= len (concat us).
Proof. unfold at_. rewrite <- (firstn_skipn k us) at 2. rewrite concat_app, length_app. lia. Qed.
Lemma at_front us k : firstn (at_ us k) (concat us) = concat (firstn k us).
Proof. unfold at_. rewrite <- (firstn_skipn k us) at 2. rewrite concat_app, firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.
Lemma at_back us k : skipn (at_ us k) (concat us) = concat (skipn k us).
Proof. unfold at_. rewrite <- (firstn_skipn k us) at 2. rewrite concat_app. apply skipn_cut. reflexivity. Qed.
Lemma at_rest us k u : nth_error us k = Some u -> skipn (at_ us k) (concat us) = u ++ concat (skipn (S k) us).
Proof. intros E. rewrite at_back. destruct (nth_error_split _ _ E) as (l1 & l2 & -> & L). rewrite skipn_app, skipn_all2, L, Nat.sub_diag by lia. rewrite skipn_app, (skipn_all2 l1) by lia. replace (S k - len l1) with 1 by lia. reflexivity. Qed.
Lemma cut_at (T : bytes) a b c : a <= b <= c -> skipn a (firstn c T) = skipn a (firstn b T) ++ skipn b (firstn c T).
Proof.
  intros L. assert (E : firstn c T = firstn b T ++ skipn b (firstn c T)) by (rewrite <- (firstn_skipn b (firstn c T)) at 1; rewrite firstn_firstn, Nat.min_l by lia; reflexivity).
  rewrite E at 1. rewrite skipn_app. f_equal. rewrite length_firstn. destruct (Nat.le_gt_cases b (len T)) as [H|H].
  - rewrite Nat.min_l, (proj2 (Nat.sub_0_le a b)) by lia. reflexivity.
  - rewrite (skipn_all2 (n := b)) by (rewrite length_firstn; lia). apply skipn_nil.
Qed.
Lemma pfx (T : bytes) a b : a <= b -> firstn b T = firstn a T ++ skipn a (firstn b T).
Proof. intros L. exact (cut_at T 0 a b ltac:(lia)). Qed.
Lemma at_one us k u : nth_error us k = Some u -> skipn (at_ us k) (firstn (at_ us (S k)) (concat us)) = u.
Proof. intros E. rewrite skipn_firstn_comm, (at_rest _ _ _ E), (at_next _ _ _ E). replace (at_ us k + len u - at_ us k) with (len u) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.
Lemma at_some us k u n v : nth_error us k = Some u -> at_ us (S k) <= n -> exists z, skipn (at_ us k) (firstn n (concat us) ++ v) = u ++ z /\ (v = [] -> z = skipn (at_ us (S k)) (firstn n (concat us))).
Proof.
  intros E L. pose proof (at_next _ _ _ E) as N. pose proof (at_le us (S k)). rewrite skipn_app, length_firstn, (proj2 (Nat.sub_0_le (at_ us k) (Nat.min n _))) by lia. rewrite (cut_at _ _ (at_ us (S k)) n), (at_one _ _ _ E), <- app_assoc by lia.
  eexists. split; [reflexivity|]. intros ->. apply app_nil_r.
Qed.
Lemma at_range us g n : skipn (at_ us g) (firstn (at_ us (g + n)) (concat us)) = concat (firstn n (skipn g us)).
Proof. rewrite at_front, firstn_skipn_comm. unfold at_. rewrite <- (firstn_skipn g (firstn (g + n) us)) at 1. rewrite firstn_firstn, Nat.min_l, concat_app by lia. apply skipn_cut. reflexivity. Qed.
Lemma cut_len (T : bytes) a b : a <= b -> b <= len T -> len (skipn a (firstn b T)) = b - a.
Proof. intros. rewrite length_skipn, length_firstn. lia. Qed.
Lemma cut_none (T : bytes) a : skipn a (firstn a T) = []. Proof. apply skipn_all2. rewrite length_firstn. lia. Qed.

(** Things with their numbers. *)
Definition num {A : Type} (l : list A) : list (nat * A) := combine (seq 0 (len l)) l.
Lemma num_app {A : Type} (l l' : list A) : num (l ++ l') = num l ++ combine (seq (len l) (len l')) l'.
Proof.
  assert (H : forall a, combine (seq a (len (l ++ l'))) (l ++ l') = combine (seq a (len l)) l ++ combine (seq (a + len l) (len l')) l'); [|exact (H 0)].
  induction l as [|x l IH]; intros a; cbn [app List.length seq combine]; [rewrite Nat.add_0_r; reflexivity|]. rewrite IH, Nat.add_succ_r. reflexivity.
Qed.
Lemma num_snoc {A : Type} (l : list A) x : num (l ++ [x]) = num l ++ [(len l, x)]. Proof. exact (num_app l [x]). Qed.
Lemma num_in {A : Type} (l : list A) j x : In (j, x) (num l) <-> nth_error l j = Some x.
Proof.
  unfold num. assert (H : forall a, In (j, x) (combine (seq a (len l)) l) <-> a <= j /\ nth_error l (j - a) = Some x); [|rewrite H, Nat.sub_0_r; split; [tauto|intros X; split; [lia|exact X]]].
  induction l as [|y l IH]; intros a; cbn; [split; [intros []|intros (_ & E); destruct (j - a); discriminate E]|]. rewrite IH. clear IH. split.
  - intros [[= -> ->]|(L & E)]; [rewrite Nat.sub_diag; auto|]. split; [lia|]. replace (j - a) with (S (j - S a)) by lia. exact E.
  - intros (L & E). destruct (Nat.eq_dec a j) as [->|N]; [rewrite Nat.sub_diag in E; injection E as ->; now left|right]. split; [lia|]. replace (j - a) with (S (j - S a)) in E by lia. exact E.
Qed.
Lemma num_nth {A : Type} (l : list A) j x : nth_error l j = Some x -> nth_error (num l) j = Some (j, x).
Proof.
  unfold num. assert (H : forall a j, nth_error l j = Some x -> nth_error (combine (seq a (len l)) l) j = Some (a + j, x)); [|exact (H 0 j)].
  induction l as [|y l IH]; intros a [|i] E; try discriminate E; cbn in *; [injection E as ->; rewrite Nat.add_0_r; reflexivity|]. rewrite (IH (S a) i E), Nat.add_succ_r. reflexivity.
Qed.

Record itm := Itm { i_no : nat; i_fin : bool; i_rsp : response; i_txt : bytes; i_cl : bool }.
Definition go (cl : bool) : conn := if cl then CClose else CKeep.
Record duo := Duo { u_sent : nat; u_in : nat; u_done : nat; u_body : bool; u_at : nat; u_gen : nat; u_wr : nat; u_ar : nat; u_rd : nat }.

Section Lists.
Variables (qs : list (request * bytes)) (es : list itm).
Local Abbreviation txt := (@snd request bytes).
Local Abbreviation rq := (@fst request bytes).
Definition TT : bytes := concat (map txt qs).
Definition RR : bytes := concat (map i_txt es).
Definition U (k : nat) : nat := at_ (map txt qs) k.
Definition W (g : nat) : nat := at_ (map i_txt es) g.
(** So many of the first [g] are final. *)
Definition fins (g : nat) : nat := len (filter i_fin (firstn g es)).
(** One of the first [g] ends the connection. *)
Definition shut (g : nat) : bool := existsb i_cl (firstn g es).
Definition grp (d g : nat) : list itm := filter (fun it => i_no it =? d) (firstn g es).

(** The state of so many of each. *)
Definition kst (m s ar r : nat) : cconn :=
  mkCconn (firstn ar RR) (skipn (W r) (firstn ar RR)) EOpen (map rq (firstn m qs)) (skipn (fins r) (map rq (firstn m qs))) (map (fun it => (i_no it, i_rsp it)) (firstn r es)) (firstn s TT) (skipn s (firstn (U m) TT)) (if shut r then MClosed else MSend).
Definition md (k : nat) (bd : bool) (g : nat) : smode := if shut g then Halted else match nth_error qs k with Some q => if bd then Bodying (rq q) else Reading | None => Reading end.
Definition pre (d g : nat) : list (response * bytes) := map (fun it => (i_rsp it, i_txt it)) (grp d g).
Definition said (d g : nat) : list (list response) := map (fun j => map i_rsp (grp j g)) (seq 0 d).
Definition sst (i k : nat) (bd : bool) (d g w : nat) : sconn :=
  mkSconn (firstn i TT) (skipn (U k) (firstn i TT)) EOpen (map Took (map rq (firstn k qs))) (md k bd g) false d (said d g) (firstn w RR) (skipn w (firstn (W g) RR)) (if shut g then WLast else WOpen) (pre d g).

(** Each with its number and its place. *)
Definition qi_ (p : nat * (request * bytes)) : qinst := mkQinst (fst p) (rq (snd p)) (txt (snd p)) (U (fst p)).
Definition tk_ (p : nat * (request * bytes)) : taking := mkTaking (fst p) (Took (rq (snd p))) (U (fst p)) (U (S (fst p))).
Definition ri_ (p : nat * itm) : rinst := mkRinst (i_no (snd p)) (len (grp (i_no (snd p)) (fst p))) (i_rsp (snd p)) (i_txt (snd p)) (W (fst p)).
Definition rd_ (p : nat * itm) : reading := mkReading (i_no (snd p)) (i_rsp (snd p)) (W (fst p)) (W (S (fst p))) (i_fin (snd p)).
(** The kinds of event there are. *)
Definition mild (e : xev) : Prop := match e with
  | XcStart _ _ _ _ | XcWrite _ | XsArrive _ | XsTake _ _ _ _ Reading _ | XsHead _ _ | XsAnswer _ _ _ | XsEarly _ _ | XsWrite _ | XcArrive _ | XcRead _ _ _ _ _ _ => True
  | _ => False end.
Record Told (t : list xev) (m k g r : nat) : Prop := mkTold {
  to_begun : begun t = map qi_ (num (firstn m qs));
  to_takes : takes t = map tk_ (num (firstn k qs));
  to_gens : gens t = map ri_ (num (firstn g es));
  to_reads : reads_in t = map rd_ (num (firstn r es));
  to_mild : Forall mild t }.

Variable hd : request * bytes -> nat.                               (* the length of the header section *)
(** Each response generated is for a request that was taken, or for the one
    whose header section was read. *)
Definition Led (k : nat) (bd : bool) (g : nat) : Prop := forall j it, j < g -> nth_error es j = Some it -> i_no it < k \/ i_no it = k /\ bd = true.
Record Inv (m s i k : nat) (bd : bool) (d g w ar r : nat) : Prop := mkInv {
  v_m : m <= len qs; v_s : s <= U m; v_i : U k <= i <= s; v_k : k <= len qs; v_g : g <= len es; v_w : w <= W g;
  v_ar : W r <= ar <= w; v_r : r <= g; v_d : d <= fins g <= S d; v_dk : d <= k; v_led : Led k bd g;
  v_bd : bd = true -> exists q, nth_error qs k = Some q /\ U k + hd q <= i;
  v_new : d < fins g -> grp (S d) g = [] }.
End Lists.

Section Duo.
Variables (cd : ccfg) (sd : scfg) (qs : list (request * bytes)) (hd : request * bytes -> nat) (es : list itm).
Local Abbreviation txt := (@snd request bytes).
Local Abbreviation rq := (@fst request bytes).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (Lv : k_lv sd = Must).
Definition Asks : Prop := forall q, In q qs -> ReqOctets strict (txt q) (rq q) false /\ ReqPersists (k_proxy sd) (rq q) /\ says_close (req_fields (rq q)) = false /\ HeadOf (firstn (hd q) (txt q)) (rq q) /\ hd q <= len (txt q) /\ 1 <= snd (req_version (rq q)).
Definition Says : Prop := forall j it, nth_error es j = Some it -> i_no it = fins es j /\
  (exists q, nth_error qs (i_no it) = Some q /\ RspOctets rstrict (req_method (rq q)) (i_txt it) (i_rsp it) (go (i_cl it))) /\
  (if i_fin it then 200 <= rsp_status (i_rsp it) else interim (rsp_status (i_rsp it)) = true /\ says_close (rsp_fields (i_rsp it)) = false /\ i_cl it = false) /\
  (i_cl it = true -> S j = len es).
Hypotheses (Hq : Asks) (He : Says).
Local Abbreviation TT := (TT qs).
Local Abbreviation RR := (RR es).
Local Abbreviation U := (U qs).
Local Abbreviation W := (W es).
Local Abbreviation fins := (fins es).
Local Abbreviation shut := (shut es).
Local Abbreviation grp := (grp es).
Local Abbreviation kst := (kst qs es).
Local Abbreviation sst := (sst qs es).
Local Abbreviation Inv := (Inv qs es hd).
Local Abbreviation Told := (Told qs es).
Local Abbreviation Led := (Led es).

(** ** The numbers *)
Lemma txt_some q : In q qs -> 0 < len (txt q) /\ 0 < hd q.
Proof. intros I. destruct (Hq q I) as (_ & _ & _ & H & _ & _). apply head_some in H. split; [destruct (txt q); [destruct (H (firstn_nil _ (hd q)))|cbn; lia]|]. destruct (hd q); [destruct (H eq_refl)|lia]. Qed.
Lemma u_next k q : nth_error qs k = Some q -> U (S k) = U k + len (txt q).
Proof. intros E. exact (at_next _ _ _ (map_nth_error txt _ _ E)). Qed.
Lemma u_lt j k : j < k -> k <= len qs -> U j < U k.
Proof.
  intros L Lk. destruct (nth_error qs j) as [q|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (u_next _ _ E). pose proof (proj1 (txt_some _ (nth_error_In _ _ E))). pose proof (at_mono (map txt qs) (S j) k ltac:(lia)). unfold DeltaDuo.U in *. lia.
Qed.
Lemma w_next g it : nth_error es g = Some it -> W (S g) = W g + len (i_txt it).
Proof. intros E. exact (at_next _ _ _ (map_nth_error i_txt _ _ E)). Qed.
Lemma w_lt j k : j < k -> k <= len es -> W j < W k.
Proof.
  intros L Lk. destruct (nth_error es j) as [it|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (w_next _ _ E). destruct (He _ _ E) as (_ & (q & _ & Ro) & _).
  pose proof (at_mono (map i_txt es) (S j) k ltac:(lia)). unfold DeltaDuo.W in *. destruct (Ro false) as (Ne & _). destruct (i_txt it); [congruence|cbn in *; lia].
Qed.
Lemma fins_next g it : nth_error es g = Some it -> fins (S g) = fins g + (if i_fin it then 1 else 0).
Proof. intros E. unfold DeltaDuo.fins. rewrite (next_firstn _ _ _ E), filter_app, length_app. cbn. destruct (i_fin it); reflexivity. Qed.
Lemma fins_mono g g' : g <= g' -> fins g <= fins g'.
Proof. intros L. unfold DeltaDuo.fins. replace (firstn g es) with (firstn g (firstn g' es)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn g (firstn g' es)) at 2. rewrite filter_app, length_app. lia. Qed.
Lemma shut_next g it : nth_error es g = Some it -> shut (S g) = shut g || i_cl it.
Proof. intros E. unfold DeltaDuo.shut. rewrite (next_firstn _ _ _ E), existsb_app. cbn. rewrite orb_false_r. reflexivity. Qed.
(** Only the last one ends the connection. *)
Lemma shut_end g : g <= len es -> shut g = true -> g = len es.
Proof.
  intros L S1. unfold DeltaDuo.shut in S1. apply existsb_exists in S1 as (it & I & Cl). apply In_nth_error in I as (j & N). assert (Lj : j < g) by (assert (X : nth_error (firstn g es) j <> None) by congruence; apply nth_error_Some in X; rewrite length_firstn in X; lia).
  rewrite nth_error_firstn in N. rewrite (proj2 (Nat.ltb_lt _ _) Lj) in N. destruct (He _ _ N) as (_ & _ & _ & E). specialize (E Cl). lia.
Qed.
Lemma shut_open g it : nth_error es g = Some it -> shut g = false.
Proof. intros E. assert (g < len es) by (apply nth_error_Some; congruence). destruct (shut g) eqn:S1; [|reflexivity]. apply shut_end in S1; lia. Qed.
Lemma fin_item g : g <= len es -> 0 < fins g -> exists j it, j < g /\ nth_error es j = Some it /\ i_fin it = true /\ S (i_no it) = fins g /\ fins (S j) = fins g.
Proof.
  induction g as [|g IH]; intros L P; [cbn in P; lia|]. destruct (nth_error es g) as [it|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (fins_next _ _ E) as N. destruct (He _ _ E) as (No & _).
  destruct (i_fin it) eqn:F.
  - exists g, it. repeat split; auto; lia.
  - rewrite Nat.add_0_r in N. rewrite N in *. destruct (IH ltac:(lia) P) as (j & x & Lj & X). exists j, x. split; [lia|exact X].
Qed.
Lemma grp_next d g it : nth_error es g = Some it -> grp d (S g) = grp d g ++ (if i_no it =? d then [it] else []).
Proof. intros E. unfold DeltaDuo.grp. rewrite (next_firstn _ _ _ E), filter_app. cbn. reflexivity. Qed.
(** A group that has its final response stays as it is. *)
Lemma grp_kept d g n : g + n <= len es -> d < fins g -> grp d (g + n) = grp d g.
Proof.
  intros L D. induction n as [|n IH]; [rewrite Nat.add_0_r; reflexivity|]. replace (g + S n) with (S (g + n)) in * by lia. destruct (nth_error es (g + n)) as [it|] eqn:E; [|apply nth_error_None in E; lia].
  rewrite (grp_next _ _ _ E), IH by lia. destruct (He _ _ E) as (No & _). pose proof (fins_mono g (g + n) ltac:(lia)). rewrite (proj2 (Nat.eqb_neq _ _)) by lia. apply app_nil_r.
Qed.
Lemma grp_open g : g <= len es -> forall it, In it (grp (fins g) g) -> i_fin it = false.
Proof.
  intros L it I. unfold DeltaDuo.grp in I. apply filter_In in I as (I & N). apply Nat.eqb_eq in N. apply In_nth_error in I as (j & E). assert (Lj : j < g) by (assert (X : nth_error (firstn g es) j <> None) by congruence; apply nth_error_Some in X; rewrite length_firstn in X; lia).
  rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lj) in E. destruct (i_fin it) eqn:F; [|reflexivity]. exfalso. pose proof (fins_next _ _ E) as X. rewrite F in X. destruct (He _ _ E) as (No & _). pose proof (fins_mono (S j) g Lj). lia.
Qed.
Lemma in_es d g it : In it (grp d g) -> exists j, nth_error es j = Some it /\ i_no it = d.
Proof. intros I. unfold DeltaDuo.grp in I. apply filter_In in I as (I & N). apply Nat.eqb_eq in N. apply In_nth_error in I as (j & E). rewrite nth_error_firstn in E. destruct (j <? g); [|discriminate E]. eauto. Qed.
Lemma mid_wrote m up (l : list itm) f : (forall it, In it l -> interim (rsp_status (i_rsp it)) = true /\ says_close (rsp_fields (i_rsp it)) = false /\ exists k, RspOctets rstrict m (i_txt it) (i_rsp it) k) ->
  200 <= rsp_status (i_rsp f) -> RspOctets rstrict m (i_txt f) (i_rsp f) (go (i_cl f)) -> Wrote m up (map i_rsp (l ++ [f])) (concat (map i_txt (l ++ [f]))) false (go (i_cl f)).
Proof.
  intros H F Ro. induction l as [|it l IH]; cbn [app map concat].
  - rewrite app_nil_r. apply W_final; [exact Ro| |lia]. unfold interim. rewrite (proj2 (Nat.ltb_ge _ _) F), andb_false_r. reflexivity.
  - destruct (H it (or_introl eq_refl)) as (I & Sc & k & R1). apply (W_interim _ _ _ _ k); [exact R1|exact I|exact Sc|]. apply IH. intros x Ix. apply H. now right.
Qed.
(** The group [d], when its final response is there. *)
Lemma grp_wrote g d q up : g <= len es -> fins g = S d -> nth_error qs d = Some q ->
  exists l f, grp d g = l ++ [f] /\ i_fin f = true /\ (forall it, In it l -> i_fin it = false) /\ (i_cl f = true -> shut g = true) /\ Wrote (req_method (rq q)) up (map i_rsp (grp d g)) (concat (map i_txt (grp d g))) false (go (i_cl f)).
Proof.
  intros L F Q. destruct (fin_item g L ltac:(lia)) as (j & it & Lj & E & Fi & No & Fj). assert (i_no it = d) as Nd by lia. pose proof (fins_next _ _ E) as Nx. rewrite Fi in Nx.
  assert (G : grp d g = grp d j ++ [it]).
  { replace g with (S j + (g - S j)) by lia. rewrite grp_kept by lia. rewrite (grp_next _ _ _ E), (proj2 (Nat.eqb_eq _ _) Nd). reflexivity. }
  assert (Md : forall x, In x (grp d j) -> i_fin x = false) by (intros x I; apply (grp_open j ltac:(lia)); replace (fins j) with d by lia; exact I).
  exists (grp d j), it. split; [exact G|]. split; [exact Fi|]. split; [exact Md|]. split.
  - intros Cl. unfold DeltaDuo.shut. apply existsb_exists. exists it. split; [|exact Cl]. apply (nth_error_In _ j). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lj). exact E.
  - rewrite G. destruct (He _ _ E) as (_ & (q0 & Q0 & Ro) & St & _). rewrite Nd, Q in Q0. injection Q0 as <-. rewrite Fi in St. apply mid_wrote; [|exact St|exact Ro].
    intros x I. pose proof (Md _ I) as Fx. destruct (in_es _ _ _ I) as (i & Ei & Ni). destruct (He _ _ Ei) as (_ & (q1 & Q1 & R1) & S1 & _). rewrite Ni, Q in Q1. injection Q1 as <-. rewrite Fx in S1. destruct S1 as (S1 & S2 & _). eauto.
Qed.

(** ** One event at a time *)
Definition Grown (g : list gev) (b : cconn * sconn) (x y m k n r : nat) : Prop := Paced (QARead.std sd) by_text cd sd g b x y /\ Told (erase g) m k n r.
Lemma erase_app (g g' : list gev) : erase (g ++ g') = erase g ++ erase g'. Proof. unfold erase. apply flat_map_app. Qed.
Lemma run_order g b x y m k n r : Grown g b x y m k n r -> spos (snd b) <= y /\ y <= x /\ x <= len (s_all (snd b)). Proof. intros (P & _). exact (pace_order _ _ _ _ _ _ _ _ P). Qed.
Lemma ev g b x y m k n r e b' m' k' n' r' : Grown g b x y m k n r -> XStep cd sd b e b' -> spos (snd b') = spos (snd b) -> Told (erase g ++ [e]) m' k' n' r' -> Grown (g ++ [inl e]) b' x y m' k' n' r'.
Proof.
  intros (P & O) S E T. pose proof (pace_std cd sd _ _ _ _ _ _ P S) as Q. pose proof (pace_order _ _ _ _ _ _ _ _ P). rewrite E in Q. rewrite !Nat.max_l in Q by lia.
  split; [exact Q|]. rewrite erase_app. exact T.
Qed.
Lemma told_quiet t m k n r e : Told t m k n r -> mild e -> ev_begun e = [] -> ev_takes e = [] -> ev_gens e = [] -> ev_reads e = [] -> Told (t ++ [e]) m k n r.
Proof.
  intros [A B C D E] M E1 E2 E3 E4. unfold begun, takes, gens, reads_in in *. split; [..|apply Forall_app; split; [exact E|exact (Forall_cons _ M (Forall_nil _))]]; unfold begun, takes, gens, reads_in; rewrite flat_map_app; cbn [flat_map]; rewrite ?E1, ?E2, ?E3, ?E4, !app_nil_r; assumption.
Qed.
Lemma m_all m k n i s ar r w bd d : Inv m s i k bd d n w ar r -> k <= m /\ fins n <= m /\ fins r <= m /\ (forall j it, j < n -> nth_error es j = Some it -> i_no it < m) /\ i <= len TT /\ s <= len TT /\ w <= len RR /\ n <= len es.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13]. assert (Hk : k <= m) by (destruct (Nat.le_gt_cases k m) as [|X]; [assumption|]; pose proof (u_lt _ _ X A4); lia).
  assert (Hb : bd = true -> k < m).
  { intros B. destruct (A12 B) as (q & Eq & Lh). pose proof (txt_some _ (nth_error_In _ _ Eq)) as (_ & Ph). destruct (Nat.le_gt_cases m k) as [X|X]; [|exact X]. pose proof (at_mono (map txt qs) m k X). unfold DeltaDuo.U in *. lia. }
  assert (Hj : forall j it, j < n -> nth_error es j = Some it -> i_no it < m) by (intros j it Lj E; destruct (A11 _ _ Lj E) as [X|(-> & B)]; [lia|exact (Hb B)]).
  assert (Hf : fins n <= m) by (destruct (Nat.eq_0_gt_0_cases (fins n)) as [->|P]; [lia|]; destruct (fin_item n A5 P) as (j & it & Lj & E & _ & <- & _); specialize (Hj _ _ Lj E); lia).
  pose proof (fins_mono r n A8). pose proof (at_le (map txt qs) m). pose proof (at_le (map i_txt es) n). unfold DeltaDuo.U, DeltaDuo.W, DeltaDuo.TT, DeltaDuo.RR in *. repeat split; auto; lia.
Qed.

Ltac inv0 := match goal with V : DeltaDuo.Inv _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (m_all _ _ _ _ _ _ _ _ _ _ V) as (?Hkm & ?Hfm & ?Hrm & ?Hjm & ?Li & ?Ls & ?Lw & ?Ln); pose proof V as [?V1 ?V2 ?V3 ?V4 ?V5 ?V6 ?V7 ?V8 ?V9 ?V10 ?V11 ?V12 ?V13] end.
Lemma sp i k bd d n w : U k <= i <= len TT -> spos (sst i k bd d n w) = U k.
Proof. intros L. unfold spos, DeltaDuo.sst. cbn [s_all s_in]. rewrite length_skipn, length_firstn. lia. Qed.
Lemma sl i k bd d n w : i <= len TT -> len (s_all (sst i k bd d n w)) = i.
Proof. intros L. cbn. rewrite length_firstn. lia. Qed.
Lemma rds m s ar r : shut r = false -> reads (kst m s ar r). Proof. intros E. left. cbn. rewrite E. reflexivity. Qed.

Lemma mv_write g x y m s i k bd d n w ar r s' : Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> s <= s' <= U m -> (s' = s \/ shut r = false) ->
  exists g', Grown (g ++ g') (kst m s' ar r, sst i k bd d n w) x y m k n r /\ Inv m s' i k bd d n w ar r.
Proof.
  intros P V L [->|Sh]; [exists []; rewrite app_nil_r; auto|]. inv0. eexists. split; [|constructor; auto; lia].
  assert (E : skipn s (firstn (U m) TT) = skipn s (firstn s' TT) ++ skipn s' (firstn (U m) TT)) by (apply cut_at; lia).
  apply (ev _ _ _ _ _ _ _ _ (XcWrite (skipn s (firstn s' TT))) _ _ _ _ _ P); [|reflexivity|apply told_quiet; try reflexivity; exact (proj2 P)].
  split; [|split].
  - unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. split; [split; [exact (rds _ _ _ _ Sh)|eexists; exact E]|]. split; [exists (skipn ar (firstn w RR)); apply pfx; lia|intros _ Q; discriminate Q].
  - unfold xapply, DeltaDuo.kst. cbn. f_equal. f_equal; [apply pfx; lia|]. rewrite E at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - cbn. eexists. exact E.
Qed.
Lemma mv_start g x y m i k bd d n w ar r q : Grown g (kst m (U m) ar r, sst i k bd d n w) x y m k n r -> Inv m (U m) i k bd d n w ar r -> nth_error qs m = Some q -> shut r = false ->
  exists g', Grown (g ++ g') (kst (S m) (U m) ar r, sst i k bd d n w) x y (S m) k n r /\ Inv (S m) (U m) i k bd d n w ar r.
Proof.
  intros P V E Sh. inv0. assert (Lm : m < len qs) by (apply nth_error_Some; congruence). destruct (Hq q (nth_error_In _ _ E)) as (Uq & _ & Sc & _). pose proof (u_next _ _ E) as Un.
  assert (Nf : firstn (S m) qs = firstn m qs ++ [q]) by exact (next_firstn _ _ _ E).
  assert (Le : skipn (U m) (firstn (U m) TT) = []) by apply cut_none.
  assert (In0 : fins r = m -> skipn (W r) (firstn ar RR) = []).
  { intros Fr. assert (r = n) as ->. { destruct (Nat.eq_dec r n) as [|Ne]; [assumption|]. destruct (nth_error es r) as [it|] eqn:Er; [|apply nth_error_None in Er; lia]. pose proof (Hjm r it ltac:(lia) Er). destruct (He _ _ Er) as (No & _). lia. }
    replace (W n) with ar by lia. apply cut_none. }
  eexists. split; [|constructor; auto; lia]. apply (ev _ _ _ _ _ _ _ _ (XcStart m (rq q) (txt q) (U m)) _ _ _ _ _ P); [|reflexivity|].
  - split; [|split].
    + unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. split; [|split; [exists (skipn ar (firstn w RR)); apply pfx; lia|intros _ Q; discriminate Q]]. cbn. rewrite Sh.
      split; [reflexivity|]. split; [exact Le|]. split; [reflexivity|]. split; [eexists; exact Uq|]. split; [unfold SaysAlways; rewrite P1; discriminate|].
      intros Z. apply In0. apply (f_equal (@List.length _)) in Z. rewrite length_skipn, length_map, length_firstn in Z. cbn in Z. lia.
    + unfold xapply, DeltaDuo.kst. cbn -[firstn]. rewrite Sc, Sh, Nf, map_app. f_equal. f_equal; [|exact (at_one _ _ _ (map_nth_error txt _ _ E))].
      rewrite skipn_app, length_map, length_firstn, (proj2 (Nat.sub_0_le (fins r) (Nat.min m (len qs)))) by lia. reflexivity.
    + cbn [xfacts fst snd]. cbn. rewrite ?length_map, !length_firstn. split; [lia|]. split; [lia|]. split; [exact Le|]. eexists. exact Uq.
  - destruct P as (_ & [A B C D F]). unfold begun, takes, gens, reads_in in *. split; [..|apply Forall_app; split; [exact F|repeat constructor]]; unfold begun, takes, gens, reads_in; rewrite flat_map_app; cbn [flat_map ev_begun ev_takes ev_gens ev_reads app]; rewrite ?app_nil_r; try assumption.
    rewrite A, Nf, num_snoc, map_app. cbn. unfold qi_. cbn. rewrite length_firstn, Nat.min_l by lia. reflexivity.
Qed.
Lemma mv_sent s' i k bd d n w ar r x y : s' <= len TT -> forall j g m s, Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> s <= s' -> (s' = s \/ shut r = false) -> len qs - m <= j ->
  exists g' m', Grown (g ++ g') (kst m' s' ar r, sst i k bd d n w) x y m' k n r /\ Inv m' s' i k bd d n w ar r.
Proof.
  intros Lt. induction j as [|j IH]; intros g m s P V L1 [->|Sh] Lj; try (exists [], m; rewrite app_nil_r; auto; fail).
  - pose proof V as [A1 A2 _ _ _ _ _ _ _ _ _ _ _]. assert (m = len qs) as -> by lia. destruct (mv_write _ _ _ _ _ _ _ _ _ _ _ _ _ s' P V) as (g' & P'); [|auto|exists g', (len qs); exact P'].
    unfold DeltaDuo.U, DeltaDuo.TT in *. rewrite <- (length_map txt), at_all. rewrite <- (length_map txt), at_all in A2. lia.
  - pose proof V as [A1 A2 _ _ _ _ _ _ _ _ _ _ _]. destruct (Nat.le_gt_cases s' (U m)) as [L|L].
    + destruct (mv_write _ _ _ _ _ _ _ _ _ _ _ _ _ s' P V ltac:(lia) (or_intror Sh)) as (g' & P'). exists g', m. exact P'.
    + destruct (mv_write _ _ _ _ _ _ _ _ _ _ _ _ _ (U m) P V ltac:(lia) (or_intror Sh)) as (g1 & Q1 & V1).
      destruct (nth_error qs m) as [q|] eqn:E; [|apply nth_error_None in E; assert (m = len qs) as -> by lia; unfold DeltaDuo.U, DeltaDuo.TT in *; rewrite <- (length_map txt), at_all in L; lia].
      destruct (mv_start _ _ _ _ _ _ _ _ _ _ _ _ _ Q1 V1 E Sh) as (g2 & Q2 & V2). destruct (IH _ _ _ Q2 V2 ltac:(lia) (or_intror Sh) ltac:(lia)) as (g3 & m' & Q3). exists (g1 ++ g2 ++ g3), m'. rewrite !app_assoc in *. exact Q3.
Qed.
Lemma mv_arrive g x y m s i k bd d n w ar r i' : Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> i <= i' <= s ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i' k bd d n w) x y m k n r /\ Inv m s i' k bd d n w ar r.
Proof.
  intros P V L. inv0. eexists. split; [|constructor; auto; try lia; intros B; destruct (V12 B) as (q & Eq & Lh); exists q; split; [exact Eq|lia]].
  apply (ev _ _ _ _ _ _ _ _ (XsArrive (skipn i (firstn i' TT))) _ _ _ _ _ P); [|cbn [snd]; rewrite !sp by lia; reflexivity|apply told_quiet; try reflexivity; exact (proj2 P)].
  split; [|split; [|exact I]].
  - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. split; [split; [reflexivity|]; cbn; destruct (shut n); discriminate|]. cbn [DeltaDuo.sst s_all DeltaDuo.kst c_out s_end]. rewrite <- (pfx TT i i') by lia. split; [exists (skipn i' (firstn s TT)); apply pfx; lia|intros _ Q; discriminate Q].
  - unfold xapply, DeltaDuo.sst. cbn. f_equal. rewrite <- (pfx _ i i') by lia. f_equal. rewrite (pfx _ i i') at 1 by lia. rewrite skipn_app, length_firstn, (proj2 (Nat.sub_0_le (U k) (Nat.min i (len TT)))) by lia. reflexivity.
Qed.
Lemma md_open k bd n q : shut n = false -> nth_error qs k = Some q -> md qs es k bd n = if bd then Bodying (rq q) else Reading.
Proof. intros Sh E. unfold md. rewrite Sh, E. reflexivity. Qed.
Lemma md_two k bd n : shut n = false -> md qs es k bd n = Reading \/ exists q, nth_error qs k = Some q /\ bd = true /\ md qs es k bd n = Bodying (rq q).
Proof. intros Sh. unfold md. rewrite Sh. destruct (nth_error qs k) as [q|]; [destruct bd; [right; eauto|auto]|auto]. Qed.
Lemma md_read k n : shut n = false -> md qs es k false n = Reading. Proof. intros Sh. unfold md. rewrite Sh. destruct (nth_error qs k); reflexivity. Qed.
Lemma mv_take g x y m s i k bd d n w ar r q : Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> shut n = false -> nth_error qs k = Some q -> U (S k) <= i -> x <= U (S k) ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i (S k) false d n w) (U (S k)) (U (S k)) m (S k) n r /\ Inv m s i (S k) false d n w ar r.
Proof.
  intros P V Sh E L Lx. inv0. pose proof (u_next _ _ E) as Un. pose proof (run_order _ _ _ _ _ _ _ _ P) as Po. destruct (Hq q (nth_error_In _ _ E)) as (Uq & Ps & _).
  assert (Lk : k < len qs) by (apply nth_error_Some; congruence). set (Z := skipn (U (S k)) (firstn i TT)).
  assert (Zs : skipn (U (S k) - U k) (skipn (U k) (firstn i TT)) = Z) by (rewrite skipn_skipn; unfold Z; f_equal; lia).
  assert (Si : skipn (U k) (firstn i TT) = txt q ++ Z) by (rewrite (cut_at _ _ (U (S k))) by lia; f_equal; exact (at_one _ _ _ (map_nth_error txt _ _ E))).
  assert (Nf : firstn (S k) qs = firstn k qs ++ [q]) by exact (next_firstn _ _ _ E).
  assert (St : XStep cd sd (kst m s ar r, sst i k bd d n w) (XsTake k (Took (rq q)) (U k) (U (S k)) Reading false) (kst m s ar r, sst i (S k) false d n w)).
  { split; [|split].
    - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. split.
      + cbn [DeltaDuo.sst s_write s_mode s_in s_end]. rewrite Sh, Zs. split; [reflexivity|]. split.
        * rewrite Si. assert (Rq : Req lenient_req (txt q ++ Z) (rq q) Z false) by exact (Req_mono _ _ (profile_le_strict _) _ _ _ _ (proj2 Uq Z)). rewrite (md_open _ _ _ _ Sh E). destruct bd; [eapply R1_rest|eapply R1_take]; try exact Rq; right; (split; [reflexivity|split; [reflexivity|exact Ps]]).
        * apply E_took; [intros N; destruct (N Ps)|discriminate].
      + cbn [DeltaDuo.sst s_all DeltaDuo.kst c_out s_end]. split; [exists (skipn i (firstn s TT)); apply pfx; lia|intros _ Q; discriminate Q].
    - unfold xapply. cbn [fst snd kapply sapply]. f_equal. unfold DeltaDuo.sst. cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]. rewrite Zs, (md_read _ _ Sh), Nf, !map_app. reflexivity.
    - cbn [xfacts fst snd]. rewrite sp, sl by lia. cbn [DeltaDuo.sst s_log]. rewrite !length_map, length_firstn. lia. }
  eexists. split.
  - pose proof (pace_std cd sd _ _ _ _ _ _ (proj1 P) St) as Q. cbn [snd] in Q. rewrite sp in Q by lia. rewrite !Nat.max_r in Q by lia. split; [exact Q|]. rewrite erase_app. destruct P as (_ & [A B C D F]).
    unfold begun, takes, gens, reads_in in *. split; [..|apply Forall_app; split; [exact F|repeat constructor]]; unfold begun, takes, gens, reads_in; rewrite flat_map_app; cbn [flat_map ev_begun ev_takes ev_gens ev_reads app erase]; rewrite ?app_nil_r; try assumption.
    rewrite B, Nf, num_snoc, map_app. cbn. unfold tk_. cbn. rewrite length_firstn, Nat.min_l by lia. reflexivity.
  - constructor; auto; try lia. intros j it Lj Ej. destruct (V11 _ _ Lj Ej) as [X|(X & _)]; left; lia.
Qed.
Lemma mv_head g x y m s i k d n w ar r q : Grown g (kst m s ar r, sst i k false d n w) x y m k n r -> Inv m s i k false d n w ar r -> shut n = false -> nth_error qs k = Some q -> U k + hd q <= i ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i k true d n w) x y m k n r /\ Inv m s i k true d n w ar r.
Proof.
  intros P V Sh E L. inv0. destruct (Hq q (nth_error_In _ _ E)) as (_ & _ & _ & H & _). assert (Lk : k < len qs) by (apply nth_error_Some; congruence).
  eexists. split; [|constructor; auto; [intros j it Lj Ej; destruct (V11 _ _ Lj Ej) as [X|(X & _)]; auto|intros _; exists q; auto]].
  apply (ev _ _ _ _ _ _ _ _ (XsHead k (rq q)) _ _ _ _ _ P); [|cbn [snd]; rewrite !sp by lia; reflexivity|apply told_quiet; try reflexivity; exact (proj2 P)]. split; [|split].
  - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. cbn [DeltaDuo.sst s_write s_mode s_in s_all DeltaDuo.kst c_out s_end]. rewrite Sh, (md_read _ _ Sh). split; [|split; [exists (skipn i (firstn s TT)); apply pfx; lia|intros _ Q; discriminate Q]].
    split; [reflexivity|]. split; [reflexivity|].
    rewrite skipn_firstn_comm. unfold DeltaDuo.TT. unfold DeltaDuo.U at 2. rewrite (at_rest _ _ _ (map_nth_error txt _ _ E)). set (v := concat _). rewrite <- (firstn_skipn (hd q) (firstn (i - U k) (txt q ++ v))). apply head_of_more. rewrite firstn_firstn, Nat.min_l by lia.
    rewrite firstn_app. apply head_of_more. exact H.
  - unfold xapply. cbn [fst snd kapply sapply]. f_equal. unfold DeltaDuo.sst. cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]. rewrite (md_open _ _ _ _ Sh E). reflexivity.
  - cbn [xfacts fst snd DeltaDuo.sst s_log s_mode]. rewrite (md_read _ _ Sh), !length_map, length_firstn. split; [lia|reflexivity].
Qed.
Lemma mv_look g b x y m s i k bd d n w ar r z : b = (kst m s ar r, sst i k bd d n w) -> Grown g b x y m k n r -> Inv m s i k bd d n w ar r -> shut n = false -> x <= z <= i -> z <= U (S k) -> Grown (g ++ [inr (Looked z)]) b z y m k n r.
Proof.
  intros -> (P & O) V Sh L Lz. inv0. split; [|rewrite erase_app; cbn [erase flat_map]; rewrite app_nil_r; exact O]. apply (P_look _ _ _ _ _ _ _ _ _ P); [destruct (md_two k bd n Sh) as [X|(q & _ & _ & X)]; [left|right; exists (rq q)]; exact X|cbn [snd]; rewrite sl by exact Li; exact L|].
  intros c (q & u & v & T & Ex & ->). cbn [snd] in *. rewrite sp by lia. cbn [DeltaDuo.sst s_in] in Ex.
  destruct (Nat.le_gt_cases z (U k)) as [Lz0|Lz0]; [lia|]. destruct (nth_error qs k) as [q0|] eqn:E.
  2:{ apply nth_error_None in E. exfalso. assert (U (S k) = U k) by (unfold DeltaDuo.U, at_; rewrite !firstn_all2 by (rewrite length_map; lia); reflexivity). lia. }
  pose proof (at_rest _ _ _ (map_nth_error txt _ _ E)) as Ev. set (v0 := concat (skipn (S k) (map txt qs))) in *. fold TT in Ev. change (at_ (map txt qs) k) with (U k) in Ev. destruct (Hq q0 (nth_error_In _ _ E)) as (U0 & _). pose proof (proj2 U0 v0) as R0. rewrite <- Ev in R0.
  rewrite skipn_firstn_comm in Ex. set (rr := skipn (i - U k) (skipn (U k) TT)).
  assert (Es : skipn (U k) TT = u ++ v ++ rr) by (rewrite app_assoc, <- Ex; symmetry; apply firstn_skipn).
  destruct (text_reads _ _ (v ++ rr) T) as (cl1 & R1). rewrite Es in R0, Ev. pose proof (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 R1)) as Q. rewrite Q in Ev.
  apply app_inv_tail in Ev. rewrite (u_next _ _ E), <- Ev in Lz. exact Lz.
Qed.
Lemma mv_eat g b x y m s i k d n w ar r z : b = (kst m s ar r, sst i k true d n w) -> Grown g b x y m k n r -> Inv m s i k true d n w ar r -> shut n = false -> y <= z <= x -> Grown (g ++ [inr (Eaten z)]) b x z m k n r.
Proof.
  intros -> (P & O) V Sh L. inv0. split; [|rewrite erase_app; cbn [erase flat_map]; rewrite app_nil_r; exact O]. apply (P_eat _ _ _ _ _ _ _ _ _ P); [|exact L]. destruct (V12 eq_refl) as (q & Eq & _). exists (rq q). cbn [snd DeltaDuo.sst s_mode]. rewrite (md_open _ _ _ _ Sh Eq). reflexivity.
Qed.

(** *** The responses *)
Lemma said_next d g : said es (S d) g = said es d g ++ [map i_rsp (grp d g)].
Proof. unfold said. rewrite seq_S, map_app. reflexivity. Qed.
Lemma pre_fst d g : map fst (pre es d g) = map i_rsp (grp d g). Proof. unfold pre. rewrite map_map. reflexivity. Qed.
Lemma pre_snd d g : pre_text (pre es d g) = concat (map i_txt (grp d g)). Proof. unfold pre_text, pre. rewrite map_map. reflexivity. Qed.
Lemma pre_fin d g : fins g <= d -> g <= len es -> pre_final (pre es d g) = false.
Proof.
  intros F L. unfold pre_final, pre. rewrite <- not_true_iff_false. intros X. apply existsb_exists in X as (y & I & X). apply in_map_iff in I as (it & <- & I). cbn [fst] in X.
  assert (Fi : i_fin it = false).
  { destruct (Nat.eq_dec (fins g) d) as [<-|Ne]; [exact (grp_open g L _ I)|]. exfalso. unfold DeltaDuo.grp in I. apply filter_In in I as (I & N). apply Nat.eqb_eq in N. apply In_nth_error in I as (j & E). rewrite nth_error_firstn in E. destruct (Nat.ltb_spec j g) as [Lj|]; [|discriminate E]. destruct (He _ _ E) as (No & _). pose proof (fins_mono j g ltac:(lia)). lia. }
  destruct (in_es _ _ _ I) as (j & E & _). destruct (He _ _ E) as (_ & _ & S1 & _). rewrite Fi in S1. rewrite (proj1 S1) in X. discriminate X.
Qed.
Lemma go_ok cl : go cl <> CTunnel /\ (go cl = CClose -> cl = true). Proof. destruct cl; split; try discriminate; reflexivity. Qed.
Lemma told_lv ws nx : HFDuplex.Told (k_lv sd) ws nx. Proof. intros O. rewrite Lv in O. destruct O. Qed.
Lemma says_al fs : SaysAlways (k_persist sd) fs. Proof. intros X. rewrite P2 in X. discriminate X. Qed.

Lemma none_in {A : Type} (l : list A) : (forall x, In x l -> False) -> l = [].
Proof. destruct l as [|x l]; [reflexivity|]. intros H. destruct (H x (or_introl eq_refl)). Qed.
Lemma in_front d g it : In it (grp d g) -> exists j, j < g /\ nth_error es j = Some it /\ fins j = d.
Proof.
  intros I. unfold DeltaDuo.grp in I. apply filter_In in I as (I & N). apply Nat.eqb_eq in N. apply In_nth_error in I as (j & E). rewrite nth_error_firstn in E. destruct (Nat.ltb_spec j g) as [L|]; [|discriminate E]. exists j. destruct (He _ _ E) as (No & _). split; [exact L|]. split; [exact E|lia].
Qed.
Lemma grp_fresh g it : nth_error es g = Some it -> i_fin it = true -> grp (S (fins g)) (S g) = [].
Proof. intros E F. apply none_in. intros x I. destruct (in_front _ _ _ I) as (j & Lj & _ & Fj). pose proof (fins_mono j g ltac:(lia)). lia. Qed.
Lemma log_at k d q : d < k -> nth_error qs d = Some q -> nth_error (map Took (map rq (firstn k qs))) d = Some (Took (rq q)).
Proof. intros L E. apply map_nth_error, map_nth_error. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L). exact E. Qed.
Lemma rr_len w : w <= len RR -> len (firstn w RR) = w. Proof. intros. rewrite length_firstn. lia. Qed.
Lemma arr_ok i s : i <= s -> Begins (firstn i TT) (firstn s TT). Proof. intros L. exists (skipn i (firstn s TT)). apply pfx. exact L. Qed.
Lemma ar_ok i s : i <= s -> Begins (firstn i RR) (firstn s RR). Proof. intros L. exists (skipn i (firstn s RR)). apply pfx. exact L. Qed.
Lemma left_none n : skipn (W n) (firstn (W n) RR) = []. Proof. apply cut_none. Qed.

(** The request is there, and its last response was given before: the
    group is closed. *)
Lemma mv_flush g x y m s i k bd d n ar r : Grown g (kst m s ar r, sst i k bd d n (W n)) x y m k n r -> Inv m s i k bd d n (W n) ar r -> shut n = false -> d < fins n -> d < k ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i k bd (S d) n (W n)) x y m k n r /\ Inv m s i k bd (S d) n (W n) ar r.
Proof.
  intros P V Sh F Lk. inv0. destruct (nth_error qs d) as [q|] eqn:Q; [|apply nth_error_None in Q; lia]. assert (Fd : fins n = S d) by lia.
  destruct (grp_wrote n d q (Server.offers_upgrade (rq q)) V5 Fd Q) as (l & f & G & Ff & _ & Cl & Wr). assert (Cf : i_cl f = false) by (destruct (i_cl f); [rewrite (Cl eq_refl) in Sh; discriminate Sh|reflexivity]).
  eexists. split; [|constructor; auto; try lia; intros X; lia].
  apply (ev _ _ _ _ _ _ _ _ (XsAnswer d [] false) _ _ _ _ _ P); [|cbn [snd]; rewrite !sp by lia; reflexivity|apply told_quiet; try reflexivity; exact (proj2 P)]. split; [|split].
  - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. cbn [DeltaDuo.sst s_write s_mode s_in s_all s_left s_log s_done s_pre s_due DeltaDuo.kst c_out s_end]. rewrite Sh, left_none. split; [|split; [apply arr_ok; lia|intros _ X; discriminate X]].
    split; [reflexivity|]. split; [reflexivity|]. exists (Took (rq q)), (go (i_cl f)). split; [exact (log_at _ _ _ Lk Q)|]. rewrite Cf in *. unfold news, text_of. cbn [map concat]. rewrite !app_nil_r, pre_fst, pre_snd.
    split; [exists false; exact Wr|]. split; [discriminate|]. split; [discriminate|]. split; [discriminate|]. split; [apply told_lv|]. split; [apply says_al|]. auto.
  - unfold xapply. cbn [fst snd kapply sapply]. f_equal. unfold DeltaDuo.sst. cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]. rewrite Sh, said_next, pre_fst, left_none. unfold news, text_of, pre. cbn [map concat]. rewrite app_nil_r, (V13 F). reflexivity.
  - cbn [xfacts fst snd]. unfold Answers. cbn [DeltaDuo.sst s_left s_done s_pre s_out s_log]. rewrite left_none. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took (rq q)). split; [exact (log_at _ _ _ Lk Q)|constructor].
Qed.

Definition sub (n c : nat) : list itm := firstn c (skipn n es).
Lemma sub_cons n c it : nth_error es n = Some it -> sub n (S c) = it :: sub (S n) c.
Proof. intros E. unfold sub. destruct (nth_error_split _ _ E) as (l1 & l2 & -> & <-). rewrite !skipn_app, Nat.sub_diag, (skipn_all2 l1) by lia. rewrite (skipn_all2 l1) by lia. replace (S (len l1) - len l1) with 1 by lia. reflexivity. Qed.
Lemma sub_front n c : firstn (n + c) es = firstn n es ++ sub n c.
Proof. unfold sub. rewrite firstn_skipn_comm. rewrite <- (firstn_skipn n (firstn (n + c) es)) at 1. rewrite firstn_firstn, Nat.min_l by lia. reflexivity. Qed.
Lemma sub_len n c : n + c <= len es -> len (sub n c) = c. Proof. intros L. unfold sub. rewrite length_firstn, length_skipn. lia. Qed.
Lemma sub_text n c : concat (map i_txt (sub n c)) = skipn (W n) (firstn (W (n + c)) RR).
Proof. unfold sub, DeltaDuo.W, DeltaDuo.RR. rewrite at_range, skipn_map, firstn_map. reflexivity. Qed.
Section Same.
Variable d : nat.
Lemma grp_add c : forall n, n + c <= len es -> (forall j, n <= j < n + c -> fins j = d) -> grp d (n + c) = grp d n ++ sub n c.
Proof.
  intros n L H. unfold DeltaDuo.grp. rewrite sub_front, filter_app. f_equal. revert n L H. induction c as [|c IH]; intros n L H; [reflexivity|].
  destruct (nth_error es n) as [it|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (sub_cons _ _ _ E). cbn [filter]. destruct (He _ _ E) as (No & _). rewrite No, (H n) by lia. rewrite Nat.eqb_refl, IH; [reflexivity|lia|intros j Lj; apply H; lia].
Qed.
Lemma insts_are c : forall n, n + c <= len es -> (forall j, n <= j < n + c -> fins j = d) ->
  insts d (len (grp d n)) (W n) (map i_rsp (sub n c)) (map i_txt (sub n c)) = map (ri_ es) (combine (seq n c) (sub n c)).
Proof.
  induction c as [|c IH]; intros n L H; [reflexivity|]. destruct (nth_error es n) as [it|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (sub_cons _ _ _ E). cbn [map insts seq combine]. destruct (He _ _ E) as (No & _). rewrite (H n) in No by lia. f_equal.
  - unfold ri_. cbn [fst snd]. rewrite No. reflexivity.
  - rewrite <- IH by (try lia; intros j Lj; apply H; lia). rewrite (grp_next _ _ _ E), No, Nat.eqb_refl, length_app, (w_next _ _ E). cbn [List.length]. rewrite Nat.add_1_r. reflexivity.
Qed.
Lemma cut_are q c : nth_error qs d = Some q -> forall n, n + c <= len es -> (forall j, n <= j < n + c -> fins j = d) -> Cut (req_method (rq q)) (map i_rsp (sub n c)) (map i_txt (sub n c)).
Proof.
  intros Q. induction c as [|c IH]; intros n L H; [constructor|]. destruct (nth_error es n) as [it|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (sub_cons _ _ _ E). cbn [map]. destruct (He _ _ E) as (No & (q0 & Q0 & Ro) & _). rewrite No, (H n), Q in Q0 by lia. injection Q0 as <-.
  apply (Cut_cons _ _ _ _ _ _ Ro). apply IH; [lia|intros j Lj; apply H; lia].
Qed.
End Same.
Lemma told_gens t m k n c r e : Told t m k n r -> n + c <= len es -> mild e -> ev_begun e = [] -> ev_takes e = [] -> ev_reads e = [] -> ev_gens e = map (ri_ es) (combine (seq n c) (sub n c)) -> Told (t ++ [e]) m k (n + c) r.
Proof.
  intros [A B C D E] L M E1 E2 E4 E3. unfold begun, takes, gens, reads_in in *. split; [..|apply Forall_app; split; [exact E|exact (Forall_cons _ M (Forall_nil _))]]; unfold begun, takes, gens, reads_in; rewrite flat_map_app; cbn [flat_map]; rewrite ?E1, ?E2, ?E4, ?app_nil_r; try assumption.
  rewrite E3, C, sub_front, num_app, map_app, length_firstn, Nat.min_l, sub_len by lia. reflexivity.
Qed.
(** A request that was taken is answered: all that is new of its group, up
    to the final response. *)
Lemma mv_group g x y m s i k bd d n ar r c f : Grown g (kst m s ar r, sst i k bd d n (W n)) x y m k n r -> Inv m s i k bd d n (W n) ar r -> d = fins n -> d < k ->
  nth_error es (n + c) = Some f -> i_fin f = true -> fins (n + c) = d ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i k bd (S d) (n + S c) (W n)) x y m k (n + S c) r /\ Inv m s i k bd (S d) (n + S c) (W n) ar r.
Proof.
  intros P V Ed Lk Ef Ff Fc. inv0. assert (Lc : n + S c <= len es) by (assert (n + c < len es) by (apply nth_error_Some; congruence); lia).
  assert (Sh : shut n = false) by (destruct (nth_error es n) as [i0|] eqn:E0; [exact (shut_open _ _ E0)|apply nth_error_None in E0; lia]).
  assert (Sm : forall j, n <= j < n + S c -> fins j = d) by (intros j Lj; pose proof (fins_mono n j ltac:(lia)); pose proof (fins_mono j (n + c) ltac:(lia)); lia).
  assert (Fd : fins (n + S c) = S d) by (rewrite Nat.add_succ_r, (fins_next _ _ Ef), Ff, Fc; lia).
  destruct (nth_error qs d) as [q|] eqn:Q; [|apply nth_error_None in Q; lia].
  destruct (grp_wrote (n + S c) d q (Server.offers_upgrade (rq q)) Lc Fd Q) as (l & f' & G & _ & _ & Cl & Wr). rewrite (grp_add d (S c) n Lc Sm), !map_app, concat_app in Wr.
  set (gs := insts d (len (grp d n)) (W n) (map i_rsp (sub n (S c))) (map i_txt (sub n (S c)))). pose proof (insts_are d (S c) n Lc Sm) as Ig. fold gs in Ig.
  assert (Lsub : len (map i_rsp (sub n (S c))) = len (map i_txt (sub n (S c)))) by (rewrite !length_map; reflexivity).
  assert (Nw : news gs = map i_rsp (sub n (S c))) by exact (insts_rsp _ _ _ _ _ Lsub). assert (Tw : map ri_text gs = map i_txt (sub n (S c))) by exact (insts_text _ _ _ _ _ Lsub).
  assert (Tx : text_of gs = skipn (W n) (firstn (W (n + S c)) RR)) by (unfold text_of; rewrite Tw; apply sub_text).
  assert (Gf : grp (S d) (n + S c) = []) by (rewrite Nat.add_succ_r, <- Fc; exact (grp_fresh _ _ Ef Ff)).
  assert (Sd : said es d (n + S c) = said es d n) by (unfold said; apply map_ext_in; intros j Ij; apply in_seq in Ij; rewrite grp_kept by lia; reflexivity).
  eexists. split.
  2:{ constructor; auto; try lia; [pose proof (at_mono (map i_txt es) n (n + S c) ltac:(lia)); unfold DeltaDuo.W in *; lia|]. intros j it Lj Ej. destruct (Nat.lt_ge_cases j n) as [X|X]; [exact (V11 _ _ X Ej)|]. left. destruct (He _ _ Ej) as (No & _). rewrite No, Sm by lia. exact Lk. }
  apply (ev _ _ _ _ _ _ _ _ (XsAnswer d gs (shut (n + S c))) _ _ _ _ _ P); [|cbn [snd]; rewrite !sp by lia; reflexivity|apply told_gens; try reflexivity; [exact (proj2 P)|exact Lc|exact Ig]]. split; [|split].
  - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. cbn [DeltaDuo.sst s_write s_mode s_in s_all s_left s_log s_done s_pre s_due DeltaDuo.kst c_out s_end]. rewrite Sh, left_none. split; [|split; [apply arr_ok; lia|intros _ X; discriminate X]].
    split; [reflexivity|]. split; [reflexivity|]. exists (Took (rq q)), (go (i_cl f')). split; [exact (log_at _ _ _ Lk Q)|]. rewrite pre_fst, pre_snd, Nw. unfold text_of. rewrite Tw.
    destruct (go_ok (i_cl f')) as (Nt & Gc). split; [exists false; exact Wr|]. split; [exact Nt|]. split; [intros X; exact (Cl (Gc X))|]. split; [discriminate|]. split; [apply told_lv|]. split; [apply says_al|]. rewrite pre_fin by lia. discriminate.
  - unfold xapply. cbn [fst snd kapply sapply]. f_equal. unfold DeltaDuo.sst. cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre].
    rewrite Tx, pre_fst, Nw, said_next, Sd, (grp_add d (S c) n Lc Sm), map_app. unfold pre. rewrite Gf. unfold md. rewrite Sh. destruct (shut (n + S c)); reflexivity.
  - cbn [xfacts fst snd]. unfold Answers. cbn [DeltaDuo.sst s_left s_done s_pre s_out s_log]. rewrite left_none, Nw, Tw, rr_len by lia. split; [reflexivity|]. split; [reflexivity|]. split; [unfold pre; rewrite length_map; reflexivity|].
    exists (Took (rq q)). split; [exact (log_at _ _ _ Lk Q)|]. exact (cut_are d q (S c) Q n Lc Sm).
Qed.
(** A response while the content is not at its end. *)
Lemma mv_early g x y m s i k n ar r it : Grown g (kst m s ar r, sst i k true k n (W n)) x y m k n r -> Inv m s i k true k n (W n) ar r -> k = fins n -> nth_error es n = Some it ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i k true k (S n) (W n)) x y m k (S n) r /\ Inv m s i k true k (S n) (W n) ar r.
Proof.
  intros P V Ek E. inv0. pose proof (shut_open _ _ E) as Sh. assert (Lc : n < len es) by (apply nth_error_Some; congruence). destruct (He _ _ E) as (No & (q & Q & Ro) & St & _). assert (Nk : i_no it = k) by congruence. rewrite Nk in Q.
  destruct (Hq q (nth_error_In _ _ Q)) as (_ & _ & _ & _ & _ & Vq). pose proof (fins_next _ _ E) as Fx. pose proof (shut_next _ _ E) as Sx. rewrite Sh in Sx. cbn [orb] in Sx. destruct (go_ok (i_cl it)) as (Nt & Gc).
  assert (Sd : said es k (S n) = said es k n) by (unfold said; apply map_ext_in; intros j Ij; apply in_seq in Ij; replace (S n) with (n + 1) by lia; rewrite grp_kept by lia; reflexivity).
  assert (Md : md qs es k true n = Bodying (rq q)) by exact (md_open _ _ _ _ Sh Q).
  assert (Lg : len (map Took (map rq (firstn k qs))) = k) by (rewrite !length_map, length_firstn; lia).
  eexists. split.
  2:{ constructor; auto; try lia; [pose proof (at_mono (map i_txt es) n (S n) ltac:(lia)); unfold DeltaDuo.W in *; lia|rewrite Fx; destruct (i_fin it); lia| |rewrite Fx; destruct (i_fin it) eqn:Fi; [|lia]; intros _; rewrite Ek; exact (grp_fresh _ _ E Fi)].
      intros j i0 Lj Ej. destruct (Nat.eq_dec j n) as [->|X]; [right; split; [congruence|reflexivity]|exact (V11 j i0 ltac:(lia) Ej)]. }
  apply (ev _ _ _ _ _ _ _ _ (XsEarly (ri_ es (n, it)) (i_cl it)) _ _ _ _ _ P); [|cbn [snd]; rewrite !sp by lia; reflexivity|].
  2:{ replace (S n) with (n + 1) by lia. apply told_gens; try reflexivity; [exact (proj2 P)|lia|]. rewrite (sub_cons _ _ _ E). reflexivity. }
  split; [|split].
  - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. cbn [DeltaDuo.sst s_write s_mode s_in s_all s_left s_log s_done s_pre s_due DeltaDuo.kst c_out s_end]. rewrite Sh, left_none, Lg, Md. split; [|split; [apply arr_ok; lia|intros _ X; discriminate X]].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply pre_fin; lia|]. exists (rq q), (go (i_cl it)). unfold ri_. cbn [fst snd ri_text ri_rsp]. split; [reflexivity|]. split; [exact Ro|]. split; [exact Nt|]. split.
    { intros Im. destruct (i_fin it); [exfalso; unfold interim in Im; rewrite (proj2 (Nat.ltb_ge _ _) St), andb_false_r in Im; discriminate Im|]. destruct St as (_ & Sc & Cl). auto. }
    split; [exact Gc|]. intros _. split; [apply told_lv|apply says_al].
  - unfold xapply. cbn [fst snd kapply sapply]. f_equal. unfold DeltaDuo.sst. cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre].
    assert (On : skipn (W n) (firstn (W (S n)) RR) = i_txt it) by exact (at_one _ _ _ (map_nth_error i_txt _ _ E)). rewrite On, Sd. unfold pre. rewrite (grp_next _ _ _ E), Nk, Nat.eqb_refl, map_app. unfold md. rewrite Sh, Sx. destruct (i_cl it); reflexivity.
  - cbn [xfacts fst snd]. cbn [DeltaDuo.sst s_left s_done s_pre s_out s_log s_mode]. rewrite left_none, Lg, rr_len, Md by lia. unfold ri_. cbn [fst snd ri_group ri_ord ri_at ri_rsp ri_text]. rewrite Nk. unfold pre. rewrite length_map. repeat (split; [reflexivity|]).
    exists (rq q). split; [reflexivity|]. exact (Cut_cons _ _ _ _ _ _ Ro (Cut_nil _)).
Qed.
Lemma mv_put g x y m s i k bd d n w ar r w' : Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> w <= w' <= W n ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i k bd d n w') x y m k n r /\ Inv m s i k bd d n w' ar r.
Proof.
  intros P V L. inv0. pose proof (at_le (map i_txt es) n) as Lt. eexists. split; [|constructor; auto; lia].
  assert (E : skipn w (firstn (W n) RR) = skipn w (firstn w' RR) ++ skipn w' (firstn (W n) RR)) by (apply cut_at; lia).
  apply (ev _ _ _ _ _ _ _ _ (XsWrite (skipn w (firstn w' RR))) _ _ _ _ _ P); [|cbn [snd]; rewrite !sp by lia; reflexivity|apply told_quiet; try reflexivity; exact (proj2 P)].
  split; [|split].
  - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. cbn [DeltaDuo.sst s_write s_all s_left DeltaDuo.kst c_out s_end]. split; [split; [eexists; exact E|destruct (shut n); auto]|]. split; [apply arr_ok; lia|intros _ Q; discriminate Q].
  - unfold xapply, DeltaDuo.sst. cbn. f_equal. f_equal; [apply pfx; lia|]. rewrite E at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - cbn. eexists. exact E.
Qed.
Lemma mv_come g x y m s i k bd d n w ar r a' : Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> ar <= a' <= w -> shut r = false ->
  exists g', Grown (g ++ g') (kst m s a' r, sst i k bd d n w) x y m k n r /\ Inv m s i k bd d n w a' r.
Proof.
  intros P V L Sh. inv0. eexists. split; [|constructor; auto; lia].
  apply (ev _ _ _ _ _ _ _ _ (XcArrive (skipn ar (firstn a' RR))) _ _ _ _ _ P); [|reflexivity|apply told_quiet; try reflexivity; exact (proj2 P)].
  split; [|split; [|exact I]].
  - unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. cbn [DeltaDuo.kst c_end c_mode c_all DeltaDuo.sst s_out]. rewrite Sh, <- (pfx RR ar a') by lia. split; [split; [reflexivity|discriminate]|]. split; [apply ar_ok; lia|intros _ Q; discriminate Q].
  - unfold xapply, DeltaDuo.kst. cbn. f_equal. rewrite <- (pfx _ ar a') by lia. f_equal. rewrite (pfx _ ar a') at 1 by lia. rewrite skipn_app, rr_len, (proj2 (Nat.sub_0_le (W r) ar)) by lia. reflexivity.
Qed.
Lemma mv_read g x y m s i k bd d n w ar r it : Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> r < n -> nth_error es r = Some it -> W (S r) <= ar ->
  exists g', Grown (g ++ g') (kst m s ar (S r), sst i k bd d n w) x y m k n (S r) /\ Inv m s i k bd d n w ar (S r).
Proof.
  intros P V Lr E L. inv0. pose proof (shut_open _ _ E) as Sh. pose proof (shut_next _ _ E) as Sx. rewrite Sh in Sx. cbn [orb] in Sx. pose proof (fins_next _ _ E) as Fx. pose proof (w_next _ _ E) as Wx. pose proof (w_lt r (S r) ltac:(lia) ltac:(lia)) as Wl.
  destruct (He _ _ E) as (No & (q & Q & Ro) & St & _). pose proof (Hjm _ _ Lr E) as Nm. rewrite No in Q, Nm. destruct (Hq q (nth_error_In _ _ Q)) as (_ & _ & Sc & _).
  assert (Wt : skipn (fins r) (map rq (firstn m qs)) = rq q :: skipn (S (fins r)) (map rq (firstn m qs))).
  { assert (Q' : nth_error (map rq (firstn m qs)) (fins r) = Some (rq q)) by (apply map_nth_error; rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Nm); exact Q). destruct (nth_error_split _ _ Q') as (l1 & l2 & -> & <-). rewrite !skipn_app, Nat.sub_diag, !(skipn_all2 l1) by lia. replace (S (len l1) - len l1) with 1 by lia. reflexivity. }
  set (Z := skipn (W (S r)) (firstn ar RR)). assert (Zs : skipn (W (S r) - W r) (skipn (W r) (firstn ar RR)) = Z) by (rewrite skipn_skipn; unfold Z; f_equal; lia).
  assert (Si : skipn (W r) (firstn ar RR) = i_txt it ++ Z) by (rewrite (cut_at _ _ (W (S r))) by lia; f_equal; exact (at_one _ _ _ (map_nth_error i_txt _ _ E))).
  assert (Is : i_fin it = is_final (rq q) (i_rsp it)).
  { unfold is_final, interim_up. destruct (i_fin it); [|rewrite (proj1 St); reflexivity]. unfold interim. rewrite (proj2 (Nat.ltb_ge _ _) St), andb_false_r. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. rewrite ?andb_false_r. reflexivity. }
  assert (Nf : firstn (S r) es = firstn r es ++ [it]) by exact (next_firstn _ _ _ E).
  eexists. split; [|constructor; auto; lia].
  apply (ev _ _ _ _ _ _ _ _ (XcRead (fins r) (i_rsp it) (W r) (W (S r)) (i_fin it) (if shut (S r) then MClosed else MSend)) _ _ _ _ _ P); [|reflexivity|].
  - split; [|split].
    + unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. split; [|cbn [DeltaDuo.kst c_all DeltaDuo.sst s_out c_end]; split; [apply ar_ok; lia|intros _ X; discriminate X]].
      split; [exact (rds _ _ _ _ Sh)|]. exists (rq q), (skipn (S (fins r)) (map rq (firstn m qs))), (go (i_cl it)). cbn [DeltaDuo.kst c_wait c_in c_end c_mode]. split; [exact Wt|]. rewrite Zs, Si. split.
      { apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (Ro (finished EOpen)) Z)). }
      split; [exact Is|]. rewrite Sx, Sh. destruct (i_fin it).
      * destruct (i_cl it); cbn [go]; [reflexivity|]. unfold after_final. rewrite Sc. reflexivity.
      * destruct St as (_ & -> & ->). reflexivity.
    + unfold xapply. cbn [fst snd kapply sapply]. f_equal. unfold DeltaDuo.kst. cbn [c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]. rewrite Zs, Nf, map_app, Fx. cbn [map]. rewrite No. f_equal.
      destruct (i_fin it); [rewrite Wt, Nat.add_1_r; reflexivity|rewrite Nat.add_0_r; reflexivity].
    + cbn [xfacts fst snd]. unfold c_owner, kpos. cbn [DeltaDuo.kst c_all c_in c_sent c_wait]. rewrite !length_skipn, rr_len, !length_map, length_firstn by lia. split; [lia|]. split; [lia|]. split; [lia|]. exists (rq q), (skipn (S (fins r)) (map rq (firstn m qs))). split; [exact Wt|exact Is].
  - destruct P as (_ & [A B C D F]). unfold begun, takes, gens, reads_in in *. split; [..|apply Forall_app; split; [exact F|repeat constructor]]; unfold begun, takes, gens, reads_in; rewrite flat_map_app; cbn [flat_map ev_begun ev_takes ev_gens ev_reads app]; rewrite ?app_nil_r; try assumption.
    rewrite D, Nf, num_snoc, map_app. cbn. unfold rd_. cbn. rewrite length_firstn, Nat.min_l, No by lia. reflexivity.
Qed.

(** ** Any later count is reached from here *)
Record Fits (n : duo) : Prop := mkFits {
  ft_sent : u_in n <= u_sent n <= len TT;
  ft_done : u_done n <= len qs /\ U (u_done n) <= u_at n <= u_in n;
  ft_low : u_at n <= U (S (u_done n));
  ft_body : u_body n = true -> exists q, nth_error qs (u_done n) = Some q /\ U (u_done n) + hd q <= u_in n;
  ft_gen : u_gen n <= len es /\ Led (u_done n) (u_body n) (u_gen n);
  ft_wr : u_wr n <= W (u_gen n) /\ forall j, j < u_gen n -> W j <= u_wr n;          (* only the last one is not written whole *)
  ft_rd : W (u_rd n) <= u_ar n <= u_wr n /\ u_rd n <= u_gen n }.
(** How far the server is in the message at hand; nothing is said once it
    has ended the connection. *)
Definition Looks (n : duo) (x y : nat) : Prop := shut (u_gen n) = false -> (if u_body n then y else x) = u_at n /\ x <= U (S (u_done n)) /\ (u_body n = false -> y <= U (u_done n)).
Definition At (g : list gev) (b : cconn * sconn) (x y : nat) (n : duo) : Prop := exists m d,
  b = (kst m (u_sent n) (u_ar n) (u_rd n), sst (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n)) /\
  Inv m (u_sent n) (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n) (u_ar n) (u_rd n) /\
  Grown g b x y m (u_done n) (u_gen n) (u_rd n) /\ Looks n x y.
Definition Onward (k : nat) (bd : bool) (a : nat) (k' : nat) (bd' : bool) (a' : nat) : Prop := k < k' \/ k = k' /\ (bd = bd' /\ a <= a' \/ bd = false /\ bd' = true).
Record Before (n n' : duo) : Prop := mkBefore {
  bf_c : u_sent n <= u_sent n' /\ u_in n <= u_in n'; bf_s : u_gen n <= u_gen n' /\ u_wr n <= u_wr n'; bf_r : u_ar n <= u_ar n' /\ u_rd n <= u_rd n';
  bf_q : Onward (u_done n) (u_body n) (u_at n) (u_done n') (u_body n') (u_at n');
  (* no event of HF-X for these three *)
  bf_shut : shut (u_gen n) = true -> u_done n' = u_done n /\ u_body n' = u_body n;      (* a request taken by a server that has ended the connection *)
  bf_quit : shut (u_rd n) = true -> u_sent n' = u_sent n;                              (* octets of a client that has read the end *)
  bf_mid : forall it, u_gen n < u_gen n' -> nth_error es (pred (u_gen n')) = Some it -> i_fin it = false -> i_no it < u_done n' -> u_done n <= i_no it }.  (* a 1xx for a request already taken *)

Lemma mv_takes m s i n w ar r d k' : shut n = false -> U k' <= i -> k' <= len qs -> forall j g k bd x y, k' = k + j -> 0 < j -> Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> x <= U (S k) ->
  exists g', Grown (g ++ g') (kst m s ar r, sst i k' false d n w) (U k') (U k') m k' n r /\ Inv m s i k' false d n w ar r.
Proof.
  intros Sh L3 L4. induction j as [|j IH]; intros g k bd x y Ek Lj P V Lx; [lia|].
  destruct (nth_error qs k) as [q|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (at_mono (map txt qs) (S k) k' ltac:(lia)) as M. fold (U (S k)) in M. fold (U k') in M.
  destruct (mv_take _ _ _ _ _ _ _ _ _ _ _ _ _ q P V Sh E ltac:(lia) Lx) as (g1 & Q1 & V1).
  destruct j as [|j]; [exists g1; replace k' with (S k) by lia; auto|].
  destruct (IH _ (S k) false _ _ ltac:(lia) ltac:(lia) Q1 V1 (at_mono (map txt qs) (S k) (S (S k)) ltac:(lia))) as (g2 & Q2). exists (g1 ++ g2). rewrite app_assoc. exact Q2.
Qed.
(** The requests, as long as the server goes on. *)
Lemma go_req g x y m s i k bd d n w ar r a k' bd' a' : Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> shut n = false ->
  (if bd then y else x) = a -> x <= U (S k) -> (bd = false -> y <= U k) ->
  Onward k bd a k' bd' a' -> k' <= len qs -> U k' <= a' <= i -> a' <= U (S k') -> (bd' = true -> exists q, nth_error qs k' = Some q /\ U k' + hd q <= i) ->
  exists g' x' y', Grown (g ++ g') (kst m s ar r, sst i k' bd' d n w) x' y' m k' n r /\ Inv m s i k' bd' d n w ar r /\ (if bd' then y' else x') = a' /\ x' <= U (S k') /\ (bd' = false -> y' <= U k').
Proof.
  intros P V Sh Z Tp Ate L3 A1 A2 A3 A4. pose proof (at_mono (map txt qs) k' (S k') ltac:(lia)) as Mk. fold (U k') in Mk. fold (U (S k')) in Mk.
  assert (T : exists g3 bd3 x3 y3, Grown (g ++ g3) (kst m s ar r, sst i k' bd3 d n w) x3 y3 m k' n r /\ Inv m s i k' bd3 d n w ar r /\ x3 <= U (S k') /\ (k < k' /\ bd3 = false /\ x3 = U k' /\ y3 = U k' \/ k = k' /\ bd3 = bd /\ x3 = x /\ y3 = y)).
  { destruct L3 as [L3|(<- & _)].
    - destruct (mv_takes m s i n w ar r d k' Sh ltac:(lia) A1 (k' - k) g k bd x y ltac:(lia) ltac:(lia) P V Tp) as (g3 & Q3 & V3). exists g3, false, (U k'), (U k'). split; [exact Q3|]. split; [exact V3|]. split; [exact Mk|]. left. auto.
    - exists [], bd, x, y. rewrite app_nil_r. auto 10. }
  destruct T as (g3 & bd3 & x3 & y3 & Q3 & V3 & Lx3 & D3).
  assert (H : exists g4, Grown ((g ++ g3) ++ g4) (kst m s ar r, sst i k' bd' d n w) x3 y3 m k' n r /\ Inv m s i k' bd' d n w ar r).
  { destruct bd', bd3; try (exists []; rewrite app_nil_r; auto; fail).
    - destruct (A4 eq_refl) as (q & Eq & Lh). exact (mv_head _ _ _ _ _ _ _ _ _ _ _ _ q Q3 V3 Sh Eq Lh).
    - exfalso. destruct D3 as [(_ & X & _)|(<- & X & _)]; [discriminate X|]. destruct L3 as [L3|(_ & [(Eb & _)|(_ & Eb)])]; [lia|congruence|discriminate Eb]. }
  destruct H as (g4 & Q4 & V4). pose proof (run_order _ _ _ _ _ _ _ _ Q4) as O4. cbn [snd] in O4. pose proof (m_all _ _ _ _ _ _ _ _ _ _ V4) as (_ & _ & _ & _ & Li & _). rewrite sl in O4 by lia.
  destruct bd'.
  - assert (Ly : y3 <= a') by (destruct D3 as [(_ & _ & _ & ->)|(<- & _ & -> & ->)]; [lia|]; destruct L3 as [L3|(_ & [(Eb & Lz)|(Eb & _)])]; [lia|rewrite Eb in Z; lia|]; specialize (Ate Eb); lia).
    pose proof (mv_look _ _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.max x3 a') eq_refl Q4 V4 Sh ltac:(lia) ltac:(lia)) as Q5. pose proof (mv_eat _ _ _ _ _ _ _ _ _ _ _ _ _ a' eq_refl Q5 V4 Sh ltac:(lia)) as Q6.
    exists (g3 ++ g4 ++ [inr (Looked (Nat.max x3 a'))] ++ [inr (Eaten a')]), (Nat.max x3 a'), a'. rewrite !app_assoc in *. split; [exact Q6|]. split; [exact V4|]. split; [reflexivity|]. split; [lia|discriminate].
  - assert (Lz : x3 <= a') by (destruct D3 as [(_ & _ & -> & _)|(<- & _ & -> & _)]; [lia|]; destruct L3 as [L3|(_ & [(Eb & Lz)|(_ & Eb)])]; [lia|rewrite Eb in Z; lia|discriminate Eb]).
    pose proof (mv_look _ _ _ _ _ _ _ _ _ _ _ _ _ _ a' eq_refl Q4 V4 Sh ltac:(lia) ltac:(lia)) as Q5. exists (g3 ++ g4 ++ [inr (Looked a')]), a', y3. rewrite !app_assoc in *. split; [exact Q5|]. split; [exact V4|]. split; [reflexivity|]. split; [lia|].
    intros _. destruct D3 as [(_ & _ & _ & ->)|(<- & _ & _ & ->)]; [lia|]. destruct L3 as [L3|(_ & [(Eb & _)|(_ & Eb)])]; [lia|exact (Ate Eb)|discriminate Eb].
Qed.
Lemma first_fin n c : n + c <= len es -> fins n < fins (n + c) -> exists c' f, c' < c /\ nth_error es (n + c') = Some f /\ i_fin f = true /\ fins (n + c') = fins n.
Proof.
  induction c as [|c IH]; intros L F; [rewrite Nat.add_0_r in F; lia|]. destruct (Nat.eq_dec (fins (n + c)) (fins n)) as [X|X].
  - destruct (nth_error es (n + c)) as [it|] eqn:E; [|apply nth_error_None in E; lia]. exists c, it. rewrite Nat.add_succ_r, (fins_next _ _ E) in F. split; [lia|]. split; [exact E|]. split; [destruct (i_fin it); [reflexivity|lia]|exact X].
  - pose proof (fins_mono n (n + c) ltac:(lia)). destruct (IH ltac:(lia) ltac:(lia)) as (c' & f & Lc & R). exists c', f. split; [lia|exact R].
Qed.
(** The responses: to requests that were taken, and those to the one at
    hand. *)
Lemma go_gen m s i k bd ar r x y w' n' : n' <= len es -> Led k bd n' -> (forall j, j < n' -> W j <= w') ->
  forall c g n w d, n = n' \/ (forall it, nth_error es (pred n') = Some it -> i_fin it = false -> k <= i_no it) -> n + c = n' -> w <= w' -> Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r ->
  exists g' w'' d', w'' <= w' /\ Grown (g ++ g') (kst m s ar r, sst i k bd d' n' w'') x y m k n' r /\ Inv m s i k bd d' n' w'' ar r.
Proof.
  intros Ln' Ld Lw'. induction c as [c IH] using lt_wf_ind. intros g n w d Lst En Lw P V. destruct c as [|c]; [rewrite Nat.add_0_r in En; subst n'; exists [], w, d; rewrite app_nil_r; auto|]. destruct Lst as [Lst|Lst]; [lia|].
  destruct (nth_error es n) as [it|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (shut_open _ _ E) as Sh. pose proof (Lw' n ltac:(lia)) as Lwn. pose proof (v_w _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Lw0.
  destruct (mv_put _ _ _ _ _ _ _ _ _ _ _ _ _ (W n) P V ltac:(lia)) as (g1 & Q1 & V1). destruct (He _ _ E) as (No & _). pose proof (Ld n it ltac:(lia) E) as Hk. rewrite No in Hk. pose proof (v_d _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Hd. pose proof (v_dk _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Hdk.
  assert (F : exists g2, Grown ((g ++ g1) ++ g2) (kst m s ar r, sst i k bd (fins n) n (W n)) x y m k n r /\ Inv m s i k bd (fins n) n (W n) ar r).
  { destruct (Nat.eq_dec d (fins n)) as [->|Nd]; [exists []; rewrite app_nil_r; auto|]. replace (fins n) with (S d) by lia. exact (mv_flush _ _ _ _ _ _ _ _ _ _ _ _ Q1 V1 Sh ltac:(lia) ltac:(lia)). }
  destruct F as (g2 & Q2 & V2). destruct Hk as [Hk|(Hk & Hb)].
  - assert (Fl : fins n < fins (n + S c)).
    { rewrite En. pose proof (fins_mono n n' ltac:(lia)). destruct (Nat.eq_dec (fins n) (fins n')) as [X|X]; [|lia]. exfalso. destruct (nth_error es (pred n')) as [f|] eqn:Ef; [|apply nth_error_None in Ef; lia].
      pose proof (fins_next _ _ Ef) as Fx. replace (S (pred n')) with n' in Fx by lia. pose proof (fins_mono n (pred n') ltac:(lia)). destruct (i_fin f) eqn:Ff; [lia|]. specialize (Lst _ eq_refl Ff). destruct (He _ _ Ef) as (Nf & _). lia. }
    destruct (first_fin n (S c) ltac:(lia) Fl) as (c' & f & Lc & Ef & Ff & Fc). destruct (mv_group _ _ _ _ _ _ _ _ _ _ _ _ c' f Q2 V2 eq_refl Hk Ef Ff Fc) as (g3 & Q3 & V3).
    destruct (IH (c - c') ltac:(lia) _ (n + S c') (W n) _ (or_intror Lst) ltac:(lia) Lwn Q3 V3) as (g4 & w'' & d' & Lz & Q4). exists (g1 ++ g2 ++ g3 ++ g4), w'', d'. rewrite !app_assoc in *. auto.
  - subst bd. rewrite Hk in Q2, V2. destruct (mv_early _ _ _ _ _ _ _ _ _ _ it Q2 V2 (eq_sym Hk) E) as (g3 & Q3 & V3).
    destruct (IH c ltac:(lia) _ (S n) (W n) _ (or_intror Lst) ltac:(lia) Lwn Q3 V3) as (g4 & w'' & d' & Lz & Q4). exists (g1 ++ g2 ++ g3 ++ g4), w'', d'. rewrite !app_assoc in *. auto.
Qed.
Lemma go_read m s i k bd d n w ar x y : forall c g r, Grown g (kst m s ar r, sst i k bd d n w) x y m k n r -> Inv m s i k bd d n w ar r -> r + c <= n -> W (r + c) <= ar ->
  exists g', Grown (g ++ g') (kst m s ar (r + c), sst i k bd d n w) x y m k n (r + c) /\ Inv m s i k bd d n w ar (r + c).
Proof.
  induction c as [|c IH]; intros g r P V L Lw; [exists []; rewrite app_nil_r, Nat.add_0_r; auto|]. pose proof (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Lg.
  destruct (nth_error es r) as [it|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (at_mono (map i_txt es) (S r) (r + S c) ltac:(lia)) as M. fold (W (S r)) in M. fold (W (r + S c)) in M.
  destruct (mv_read _ _ _ _ _ _ _ _ _ _ _ _ _ it P V ltac:(lia) E ltac:(lia)) as (g1 & Q1 & V1). rewrite Nat.add_succ_r in *. destruct (IH _ _ Q1 V1 L Lw) as (g2 & Q2). exists (g1 ++ g2). rewrite app_assoc. exact Q2.
Qed.

Definition jf : cconn * sconn := (cfresh, sfresh).
Definition none : duo := Duo 0 0 0 false 0 0 0 0 0.
Theorem lead_start : At [] jf 0 0 none.
Proof.
  exists 0, 0. split.
  { cbn. unfold jf, DeltaDuo.kst, DeltaDuo.sst, md, DeltaDuo.shut, pre, DeltaDuo.grp, said. cbn. destruct qs; reflexivity. } split.
  - split; cbn; try lia; try discriminate. intros j it Lj. lia.
  - split; [split; [constructor|split; try reflexivity; constructor]|]. intros _. cbn. auto with arith.
Qed.
Lemma none_fits : Fits none. Proof. split; cbn; try lia; try discriminate; split; try lia; intros j; try (intros it); lia. Qed.
Theorem lead g b x y n n' : At g b x y n -> Fits n -> Fits n' -> Before n n' -> exists g' b' x' y', At (g ++ g') b' x' y' n'.
Proof.
  intros (m & d & -> & V & P & Lk) A [B1 B2 B3 B4 B5 B6 B7] [(C1 & C2) (C3 & C4) (C5 & C6) C7 C8 C9 C10]. destruct n as [s i k bd z n w ar r], n' as [s' i' k' bd' z' n' w' ar' r']. cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *. unfold Looks in *. cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *.
  assert (Q0 : s' = s \/ shut r = false) by (destruct (shut r); auto).
  destruct (mv_sent s' i k bd d n w ar r x y (proj2 B1) _ g m s P V C1 Q0 (le_n _)) as (g1 & m' & P1' & V1').
  destruct (mv_arrive _ _ _ _ _ _ _ _ _ _ _ _ _ i' P1' V1' ltac:(lia)) as (g2 & P2' & V2'). clear P V P1' V1' C9 Q0.
  (* the server *)
  assert (H : exists g3 x3 y3 w3 d3, w3 <= w' /\ Grown (((g ++ g1) ++ g2) ++ g3) (kst m' s' ar r, sst i' k' bd' d3 n' w3) x3 y3 m' k' n' r /\ Inv m' s' i' k' bd' d3 n' w3 ar r /\
    (shut n' = false -> (if bd' then y3 else x3) = z' /\ x3 <= U (S k') /\ (bd' = false -> y3 <= U k'))).
  { destruct (shut n) eqn:Sh.
    - destruct (C8 eq_refl) as (-> & ->). pose proof (shut_end n (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ V2') Sh) as Ln. assert (n' = n) as -> by (destruct B5; lia). exists [], x, y, w, d. rewrite app_nil_r. split; [exact C4|]. split; [exact P2'|]. split; [exact V2'|]. rewrite Sh. discriminate.
    - destruct (Lk eq_refl) as (Z & Tp & Ate). destruct B5 as (B5 & Ld'). destruct B6 as (B6 & B6').
      assert (Dir : (n = n' \/ forall it, nth_error es (pred n') = Some it -> i_fin it = false -> k' <= i_no it) \/ n < n' /\ exists it, nth_error es (pred n') = Some it /\ i_fin it = false /\ i_no it < k').
      { destruct (nth_error es (pred n')) as [it|]; [|left; right; discriminate]. destruct (i_fin it) eqn:F; [left; right; intros ? [= <-]; congruence|]. destruct (Nat.lt_ge_cases (i_no it) k') as [X|X]; [|left; right; intros ? [= <-] _; exact X].
        destruct (Nat.eq_dec n n') as [->|N]; [left; left; reflexivity|right; split; [lia|eauto]]. }
      destruct Dir as [Dir|(Ln & it & Et & Fi & Nk)].
      + destruct (go_req _ _ _ _ _ _ _ _ _ _ _ _ _ z k' bd' z' P2' V2' Sh Z Tp Ate C7 (proj1 B2) (proj2 B2) B3 B4) as (g3 & x3 & y3 & P3 & V3 & L3).
        destruct (go_gen m' s' i' k' bd' ar r x3 y3 w' n' B5 Ld' B6' (n' - n) _ n w d Dir ltac:(lia) C4 P3 V3) as (g4 & w3 & d3 & Lw & P4 & V4). exists (g3 ++ g4), x3, y3, w3, d3. rewrite !app_assoc in *. auto.
      + (* the last one is a 1xx to a request that is taken after it *)
        set (k1 := i_no it) in *. pose proof (C10 _ Ln Et Fi Nk) as Kk. fold k1 in Kk. destruct (He _ _ Et) as (No & _ & Si & _). fold k1 in No. rewrite Fi in Si. destruct (nth_error qs k1) as [q1|] eqn:Q1; [|apply nth_error_None in Q1; destruct B2; lia].
        assert (Sn : S (pred n') = n') by lia. pose proof (fins_next _ _ Et) as Fx. rewrite Fi, Sn in Fx. pose proof (shut_next _ _ Et) as Sx. rewrite Sn, (shut_open _ _ Et), (proj2 (proj2 Si)) in Sx. cbn in Sx.
        destruct (Hq q1 (nth_error_In _ _ Q1)) as (_ & _ & _ & _ & Lh & _). pose proof (u_next _ _ Q1) as Un. pose proof (at_mono (map txt qs) (S k1) k' ltac:(lia)) as Um. fold (U (S k1)) in Um. fold (U k') in Um.
        set (z1 := if k <? k1 then U k1 else z). pose proof (v_i _ _ _ _ _ _ _ _ _ _ _ _ _ V2') as Vi. destruct A as [_ A2 A3 _ _ _ _]. cbn [u_done u_at u_in] in A2, A3.
        assert (Z1 : U k1 <= z1 <= U (S k1)) by (unfold z1; destruct (Nat.ltb_spec k k1); [lia|]; replace k1 with k in * by lia; lia).
        assert (On : Onward k bd z k1 true z1) by (unfold z1, Onward; destruct (Nat.ltb_spec k k1); [left; assumption|right; split; [lia|]; destruct bd; [left; split; [reflexivity|lia]|right; auto]]).
        destruct (go_req _ _ _ _ _ _ _ _ _ _ _ _ _ z k1 true z1 P2' V2' Sh Z Tp Ate On ltac:(destruct B2; lia) ltac:(lia) ltac:(lia) ltac:(intros _; exists q1; split; [exact Q1|lia])) as (g3 & x3 & y3 & P3 & V3 & L3 & L4 & L5).
        assert (Ld1 : Led k1 true n').
        { intros j i0 Lj Ej. destruct (He _ _ Ej) as (Nj & _). pose proof (fins_mono j n' ltac:(lia)). destruct (Nat.eq_dec (i_no i0) k1); [right; auto|left; lia]. }
        destruct (go_gen m' s' i' k1 true ar r x3 y3 w' n' B5 Ld1 B6' (n' - n) _ n w d ltac:(right; intros i0 Ei _; rewrite Et in Ei; injection Ei as <-; apply le_n) ltac:(lia) C4 P3 V3) as (g4 & w3 & d3 & Lw & P4 & V4).
        destruct (go_req _ _ _ _ _ _ _ _ _ _ _ _ _ z1 k' bd' z' P4 V4 Sx L3 L4 L5 (or_introl Nk) (proj1 B2) (proj2 B2) B3 B4) as (g5 & x5 & y5 & P5 & V5 & L6).
        exists (g3 ++ g4 ++ g5), x5, y5, w3, d3. rewrite !app_assoc in *. auto. }
  destruct H as (g3 & x3 & y3 & w3 & d3 & Lw & P3 & V3 & L3). clear P2' V2'.
  destruct (mv_put _ _ _ _ _ _ _ _ _ _ _ _ _ w' P3 V3 ltac:(destruct B6; lia)) as (g4 & P4 & V4).
  assert (H : exists g5, Grown ((((g ++ g1) ++ g2) ++ g3) ++ g4 ++ g5) (kst m' s' ar' r, sst i' k' bd' d3 n' w') x3 y3 m' k' n' r /\ Inv m' s' i' k' bd' d3 n' w' ar' r).
  { destruct (shut r) eqn:Sr.
    - pose proof (v_ar _ _ _ _ _ _ _ _ _ _ _ _ _ V4). pose proof (v_r _ _ _ _ _ _ _ _ _ _ _ _ _ V4). pose proof (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ V4). pose proof (shut_end r ltac:(lia) Sr). assert (n' = r) as En by lia. rewrite En in B6. assert (ar' = ar) as -> by lia. exists []. rewrite app_nil_r. auto.
    - rewrite <- app_assoc in P4. destruct (mv_come _ _ _ _ _ _ _ _ _ _ _ _ _ ar' P4 V4 ltac:(lia) Sr) as (g5 & P5 & V5). exists g5. rewrite !app_assoc in *. auto. }
  destruct H as (g5 & P5 & V5). destruct B7 as (B7 & B8). destruct (go_read _ _ _ _ _ _ _ _ _ _ _ (r' - r) _ _ P5 V5 ltac:(lia) ltac:(replace (r + (r' - r)) with r' by lia; lia)) as (g6 & P6 & V6). replace (r + (r' - r)) with r' in * by lia.
  eexists (g1 ++ g2 ++ g3 ++ g4 ++ g5 ++ g6), _, x3, y3. exists m', d3. split; [reflexivity|]. split; [exact V6|]. rewrite !app_assoc in *. split; [exact P6|exact L3].
Qed.
End Duo.

(** ** Longer lists
    What was begun, taken, generated and read so far does not depend on
    what the client and the server will do later. *)
Section More.
Variables (cd : ccfg) (sd : scfg) (hd : request * bytes -> nat) (qs q2 : list (request * bytes)) (es e2 : list itm).
Local Abbreviation txt := (@snd request bytes).
Local Abbreviation rq := (@fst request bytes).
Lemma fst_app {A : Type} (l l' : list A) k : k <= len l -> firstn k (l ++ l') = firstn k l.
Proof. intros L. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) L), firstn_O. apply app_nil_r. Qed.
Lemma at_app us vs k : k <= len us -> at_ (us ++ vs) k = at_ us k. Proof. intros L. unfold at_. rewrite fst_app by exact L. reflexivity. Qed.
Lemma u_app k : k <= len qs -> U (qs ++ q2) k = U qs k. Proof. intros L. unfold U. rewrite map_app. apply at_app. rewrite length_map. exact L. Qed.
Lemma w_app k : k <= len es -> W (es ++ e2) k = W es k. Proof. intros L. unfold W. rewrite map_app. apply at_app. rewrite length_map. exact L. Qed.
Lemma tt_app i : i <= len (TT qs) -> firstn i (TT (qs ++ q2)) = firstn i (TT qs). Proof. unfold TT. rewrite map_app, concat_app. apply fst_app. Qed.
Lemma rr_app i : i <= len (RR es) -> firstn i (RR (es ++ e2)) = firstn i (RR es). Proof. unfold RR. rewrite map_app, concat_app. apply fst_app. Qed.
Lemma fins_app g : g <= len es -> fins (es ++ e2) g = fins es g. Proof. intros L. unfold fins. rewrite fst_app by exact L. reflexivity. Qed.
Lemma shut_app g : g <= len es -> shut (es ++ e2) g = shut es g. Proof. intros L. unfold shut. rewrite fst_app by exact L. reflexivity. Qed.
Lemma grp_app d g : g <= len es -> grp (es ++ e2) d g = grp es d g. Proof. intros L. unfold grp. rewrite fst_app by exact L. reflexivity. Qed.
Lemma u_top k : U qs k <= len (TT qs). Proof. exact (at_le (map txt qs) k). Qed.
Lemma w_top k : W es k <= len (RR es). Proof. exact (at_le (map i_txt es) k). Qed.
Lemma kst_app m s ar r : m <= len qs -> s <= U qs m -> ar <= len (RR es) -> r <= len es -> kst (qs ++ q2) (es ++ e2) m s ar r = kst qs es m s ar r.
Proof. intros A B C D. pose proof (u_top m). unfold kst. rewrite !fst_app, rr_app, !tt_app, w_app, fins_app, shut_app, u_app by (rewrite ?u_app; lia). reflexivity. Qed.
Lemma sst_app i k bd d g w : i <= len (TT qs) -> k <= len qs -> g <= len es -> w <= len (RR es) -> (bd = true -> k < len qs) -> sst (qs ++ q2) (es ++ e2) i k bd d g w = sst qs es i k bd d g w.
Proof.
  intros A B C D E. pose proof (w_top g). unfold sst. rewrite tt_app, u_app, fst_app, rr_app, w_app, (rr_app (W es g)), shut_app by (rewrite ?w_app; lia). f_equal.
  - unfold md. rewrite shut_app by exact C. destruct (shut es g); [reflexivity|]. destruct (Nat.lt_ge_cases k (len qs)) as [L|L]; [rewrite nth_error_app1 by exact L; reflexivity|]. destruct bd; [specialize (E eq_refl); lia|].
    rewrite (proj2 (nth_error_None _ _) L). destruct (nth_error (qs ++ q2) k); reflexivity.
  - unfold said. apply map_ext. intros j. rewrite grp_app by exact C. reflexivity.
  - unfold pre. rewrite grp_app by exact C. reflexivity.
Qed.
Lemma num_front {A : Type} (l : list A) k p : In p (num (firstn k l)) -> fst p < k /\ fst p < len l.
Proof. destruct p as (j & x). rewrite num_in. intros E. assert (L : j < len (firstn k l)) by (apply nth_error_Some; congruence). rewrite length_firstn in L. cbn. lia. Qed.
Lemma told_more t m k g r : m <= len qs -> k <= len qs -> g <= len es -> r <= len es -> Told qs es t m k g r -> Told (qs ++ q2) (es ++ e2) t m k g r.
Proof.
  intros A B C D [E1 E2 E3 E4 E5]. split; [rewrite E1|rewrite E2|rewrite E3|rewrite E4|exact E5]; rewrite fst_app by assumption; apply map_ext_in; intros p I; apply num_front in I as (I1 & I2).
  - unfold qi_. rewrite u_app by lia. reflexivity.
  - unfold tk_. rewrite !u_app by lia. reflexivity.
  - unfold ri_. rewrite grp_app, w_app by lia. reflexivity.
  - unfold rd_. rewrite !w_app by lia. reflexivity.
Qed.
Lemma inv_more m s i k bd d g w ar r : Inv qs es hd m s i k bd d g w ar r -> Inv (qs ++ q2) (es ++ e2) hd m s i k bd d g w ar r.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13]. split; rewrite ?u_app, ?w_app, ?fins_app, ?grp_app, ?length_app by lia; auto; try lia.
  - intros j it Lj E. rewrite nth_error_app1 in E by lia. exact (A11 j it Lj E).
  - intros B. destruct (A12 B) as (q & Eq & L). exists q. split; [|exact L]. rewrite nth_error_app1; [exact Eq|]. apply nth_error_Some. congruence.
Qed.
Theorem fits_more n : Fits qs hd es n -> Fits (qs ++ q2) hd (es ++ e2) n.
Proof.
  intros [[A1 A2] [B1 B2] C1 D1 [E1 E2] [F1 F2] [G1 G2]]. pose proof (u_top (S (u_done n))) as Ut.
  assert (TL : len (TT qs) <= len (TT (qs ++ q2))) by (unfold TT; rewrite map_app, concat_app, length_app; lia).
  split; rewrite ?u_app, ?w_app, ?length_app by lia; auto; try lia.
  - destruct (Nat.lt_ge_cases (u_done n) (len qs)) as [L|L]; [rewrite u_app by lia; exact C1|].
    assert (Eu : U qs (S (u_done n)) = U qs (u_done n)) by (unfold U, at_; rewrite !firstn_all2 by (rewrite length_map; lia); reflexivity).
    etransitivity; [exact C1|]. rewrite Eu, <- u_app by exact B1. unfold U. apply at_mono. lia.
  - intros B. destruct (D1 B) as (q & Eq & L). exists q. split; [|exact L]. rewrite nth_error_app1; [exact Eq|]. apply nth_error_Some. congruence.
  - split; [lia|]. intros j it Lj E. rewrite nth_error_app1 in E by lia. exact (E2 j it Lj E).
  - split; [exact F1|]. intros j Lj. rewrite w_app by lia. exact (F2 j Lj).
Qed.
Theorem at_more g b x y n : At cd sd qs hd es g b x y n -> At cd sd (qs ++ q2) hd (es ++ e2) g b x y n.
Proof.
  intros (m & d & E & V & (P & T) & Lk). pose proof V as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13]. pose proof (u_top m). pose proof (w_top (u_gen n)).
  exists m, d. split; [|split; [exact (inv_more _ _ _ _ _ _ _ _ _ _ V)|split; [split; [exact P|apply told_more; auto; lia]|]]].
  - rewrite kst_app, sst_app by (try lia; intros B; destruct (A12 B) as (q & Eq & _); apply nth_error_Some; congruence). exact E.
  - intros Sh. rewrite shut_app in Sh by exact A5. destruct (Lk Sh) as (L1 & L2 & L3). split; [exact L1|]. split; [|intros B; rewrite u_app by exact A4; exact (L3 B)].
    etransitivity; [exact L2|]. destruct (Nat.lt_ge_cases (u_done n) (len qs)) as [L|L]; [rewrite u_app by lia; apply le_n|].
    assert (Eu : U qs (S (u_done n)) = U qs (u_done n)) by (unfold U, at_; rewrite !firstn_all2 by (rewrite length_map; lia); reflexivity).
    rewrite Eu, <- u_app by exact A4. unfold U. apply at_mono. lia.
Qed.
End More.
