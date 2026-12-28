(** * IV-XI, IV935 to IV938 (file DeltaRows): rounds from numbered events

    An implementation shows its responses as one list of events for each
    connection: each with a number, whether it is a final one, a place in
    the octets, and a text.  A round has them in groups.  Here:

    - [cut]: a list in which each event has for its number the count of the
      final ones before it is a list of groups, and what is behind them;
    - [table]: what two such lists, with the requests, have to satisfy;
      each clause is about one event or one request;
    - [rounds]: the rounds of a table; [rounds_valid], [rounds_clean]: they
      are what [DeltaSerial.serial] and [DeltaPict.rounds_safe] ask for;
    - [rounds_pict]: what they show is the table, place by place.

    An event is given by its position; no implementation is mentioned. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops.
From FvHttp Require Import HSXObs HSXNormal XOneView XOne XOneH1B XTwo XTwoEx UHfx UHfx2.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial DeltaObs DeltaPict.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

(** ** Groups *)
Section Cut.
Variables (no : nat -> nat) (fin : nat -> bool).
Definition nfin (l : list nat) : nat := length (filter fin l).
Definition Cnt (i : nat) (l : list nat) : Prop := forall k x, nth_error l k = Some x -> no x = i + nfin (firstn k l).
Definition Grp (i : nat) (g : list nat) : Prop := (exists l0 x, g = l0 ++ [x] /\ fin x = true /\ Forall (fun y => fin y = false) l0) /\ Forall (fun y => no y = i) g.
Lemma cut l : forall i, Cnt i l -> exists ll tl, l = concat ll ++ tl /\ length ll = nfin l /\ Forall (fun x => no x = i + nfin l) tl /\ forall j g, nth_error ll j = Some g -> Grp (i + j) g.
Proof.
  induction l as [|x l IH]; intros i C; [exists [], []; repeat split; auto; destruct j; discriminate|]. pose proof (C 0 x eq_refl) as Nx. cbn in Nx. rewrite Nat.add_0_r in Nx. unfold nfin in *. cbn [filter]. destruct (fin x) eqn:Fx.
  - destruct (IH (S i)) as (ll & tl & E & L & T & G).
    { intros k y N. rewrite (C (S k) y N). unfold nfin. cbn [firstn filter]. rewrite Fx. cbn [length]. lia. }
    exists ([x] :: ll), tl. cbn [concat app length]. rewrite <- E, L. split; [reflexivity|]. split; [reflexivity|]. split; [eapply Forall_impl; [|exact T]; cbn beta; intros; lia|].
    intros [|j] g N; [injection N as <-; rewrite Nat.add_0_r; split; [exists [], x; auto|auto]|]. replace (i + S j) with (S i + j) by lia. exact (G j g N).
  - destruct (IH i) as (ll & tl & E & L & T & G).
    { intros k y N. rewrite (C (S k) y N). unfold nfin. cbn [firstn filter]. rewrite Fx. reflexivity. }
    destruct ll as [|g ll].
    + exists [], (x :: tl). cbn [concat app length] in *. rewrite <- E. do 2 (split; [auto|]). split; [|intros [|j] g N; discriminate N]. constructor; [rewrite <- L; lia|subst tl; exact T].
    + exists ((x :: g) :: ll), tl. cbn [concat app length] in *. rewrite <- app_assoc in E. rewrite <- app_assoc, <- E. do 2 (split; [auto|]). split; [exact T|]. intros [|j] h N; [|exact (G (S j) h N)]. injection N as <-. rewrite Nat.add_0_r. destruct (G 0 g eq_refl) as ((l0 & z & -> & Fz & F0) & Gn). rewrite Nat.add_0_r in Gn.
      split; [exists (x :: l0), z; auto|constructor; auto].
Qed.
Lemma cut_all M N : (forall k, k < M -> no k = nfin (seq 0 k)) -> nfin (seq 0 M) = N -> (forall k, k < M -> no k < N) -> exists ll, concat ll = seq 0 M /\ length ll = N /\ forall j g, nth_error ll j = Some g -> Grp j g.
Proof.
  intros C E Lo. destruct (cut (seq 0 M) 0) as (ll & tl & A & L & T & G).
  - intros k x Nk. assert (Lk : k < M) by (rewrite <- (length_seq M 0); apply nth_error_Some; congruence). rewrite (nth_error_nth' _ 0), seq_nth in Nk by (try rewrite length_seq; exact Lk). injection Nk as <-. rewrite (C _ Lk). cbn [plus]. unfold nfin. do 2 f_equal.
    replace M with (k + (M - k)) by lia. rewrite seq_app, firstn_app, length_seq, Nat.sub_diag, firstn_all2 by (rewrite length_seq; lia). cbn [firstn]. rewrite app_nil_r. reflexivity.
  - exists ll. destruct tl as [|x tl]; [rewrite app_nil_r in A; rewrite L; auto|]. exfalso. inversion T as [|? ? Tx _]; subst. assert (I : In x (seq 0 M)) by (rewrite A; apply in_or_app; right; left; reflexivity). apply in_seq in I. specialize (Lo x ltac:(lia)). lia.
Qed.
Lemma grp_tags ll (l : list nat) : concat ll = l -> (forall j g, nth_error ll j = Some g -> Grp j g) -> tags 0 ll = map (fun x => (no x, x)) l.
Proof.
  intros <- G. assert (H : forall i, (forall j g, nth_error ll j = Some g -> Grp (i + j) g) -> tags i ll = map (fun x => (no x, x)) (concat ll)); [|exact (H 0 G)]. clear G.
  induction ll as [|g ll IH]; intros i G; [reflexivity|]. cbn [tags concat]. rewrite map_app. f_equal.
  - destruct (G 0 g eq_refl) as (_ & F). rewrite Nat.add_0_r in F. apply map_ext_in. intros x I. rewrite Forall_forall in F. rewrite (F x I). reflexivity.
  - apply IH. intros j h N. replace (S i + j) with (i + S j) by lia. exact (G (S j) h N).
Qed.
End Cut.

(** ** Places *)
Fixpoint Chain (a : nat) (l : list span) : Prop := match l with [] => True | s :: l => fst s = a /\ fst s <= snd s /\ Chain (snd s) l end.
Lemma insts_rows i o a (l : list item) (sp : list span) : Chain a sp -> map (fun s => snd s - fst s) sp = map (fun x => length (snd x)) l ->
  map (fun g => (ri_span g, (ri_group g, ri_rsp g))) (insts i o a (map fst l) (map snd l)) = combine sp (map (fun x => (i, fst x)) l).
Proof.
  revert o a sp. induction l as [|[r u] l IH]; intros o a [|[p q] sp] C E; try discriminate E; [reflexivity|]. cbn in C, E. destruct C as (-> & L & C). injection E as E1 E2. cbn [map insts combine fst snd]. unfold ri_span at 1. cbn [ri_at ri_text ri_group ri_rsp]. replace (a + length u) with q by lia. f_equal. exact (IH _ _ _ C E2).
Qed.
Lemma chain_app a l m : Chain a (l ++ m) -> Chain a l /\ Chain (match rev l with s :: _ => snd s | [] => a end) m.
Proof.
  revert a. induction l as [|s l IH]; intros a C; [split; [exact I|exact C]|]. cbn [app Chain] in *. destruct C as (E & L & C). destruct (IH _ C) as (C1 & C2). split; [auto|]. cbn [rev]. destruct (rev l) as [|z m'] eqn:R; [exact C2|]. exact C2.
Qed.
Lemma chain_end a sp (l : list item) : Chain a sp -> map (fun s => snd s - fst s) sp = map (fun x => length (snd x)) l -> match rev sp with s :: _ => snd s | [] => a end = a + length (gtext l).
Proof.
  revert a sp. induction l as [|[r u] l IH]; intros a [|[p q] sp] C E; try discriminate E; [cbn; lia|]. cbn in C, E. destruct C as (-> & L & C). injection E as E1 E2. specialize (IH _ _ C E2). unfold gtext in *. cbn [map concat snd rev]. rewrite length_app.
  destruct (rev sp) as [|z m] eqn:R; cbn [app]; cbn [snd] in *; lia.
Qed.
Lemma gins_rows (it : nat -> item) (at_ : nat -> span) ll : forall i a, Chain a (map at_ (concat ll)) -> (forall x, In x (concat ll) -> snd (at_ x) - fst (at_ x) = length (snd (it x))) ->
  map (fun g => (ri_span g, (ri_group g, ri_rsp g))) (gins i a (map (map it) ll)) = map (fun p => (at_ (snd p), (fst p, fst (it (snd p))))) (tags i ll).
Proof.
  induction ll as [|g ll IH]; intros i a C E; [reflexivity|]. cbn [concat map gins tags] in *. rewrite map_app in C. destruct (chain_app _ _ _ C) as (C1 & C2).
  assert (Eg : map (fun s => snd s - fst s) (map at_ g) = map (fun x => length (snd x)) (map it g)) by (rewrite !map_map; apply map_ext_in; intros x I; apply E, in_or_app; auto).
  rewrite (chain_end _ _ _ C1 Eg) in C2. rewrite !map_app. f_equal.
  - unfold gnews. rewrite (insts_rows _ _ _ _ _ C1 Eg), !map_map. cbn [fst snd]. clear. induction g as [|x g IH]; [reflexivity|]. cbn. f_equal. exact IH.
  - apply IH; [exact C2|]. intros x I. apply E, in_or_app. auto.
Qed.

(** ** The table *)
Definition seen_as (b : bool) (kp : bool) (m : bytes) (it : item) : Prop :=
  RspOctets rstrict m (snd it) (fst it) (if kp then CKeep else CClose) /\ rsp_trailers (fst it) = [] /\
  if b then 200 <= rsp_status (fst it) else interim (rsp_status (fst it)) = true /\ says_close (rsp_fields (fst it)) = false /\ kp = true.
Record evs_ok (N M : nat) (no : nat -> nat) (fin kp : nat -> bool) (at_ : nat -> span) (it : nat -> item) (me : nat -> bytes) : Prop := {
  eo_cnt : forall k, k < M -> no k = nfin fin (seq 0 k);
  eo_all : nfin fin (seq 0 M) = N;
  eo_low : forall k, k < M -> no k < N;
  eo_it : forall k, k < M -> seen_as (fin k) (kp k) (me (no k)) (it k);
  eo_kp : forall k, k < M -> S (no k) < N -> kp k = true;
  eo_at : Chain 0 (map at_ (seq 0 M));
  eo_tx : forall k, k < M -> snd (at_ k) - fst (at_ k) = length (snd (it k)) }.
Record reqs_ok (N : nat) (px : bool) (q : nat -> request) (u : nat -> bytes) : Prop := {
  qo_it : forall k, k < N -> req_trailers (q k) = [] /\ exists cl, ReqOctets strict (u k) (q k) cl /\ (S k < N -> cl = false /\ ReqPersists px (q k)) }.
Record table (px pu : bool) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop) (N Mu Md : nat) (q a : nat -> request) (u v : nat -> bytes)
    (nu nd : nat -> nat) (fu fd ku kd : nat -> bool) (su sd : nat -> span) (iu id : nat -> item) (src : nat -> nat) : Prop := {
  tb_q : reqs_ok N px q u; tb_a : reqs_ok N pu a v; tb_send : forall k, k < N -> Send (q k) (a k);
  tb_u : evs_ok N Mu nu fu ku su iu (fun k => req_method (a k)); tb_d : evs_ok N Md nd fd kd sd id (fun k => req_method (q k));
  tb_src : forall k, k < Md -> src k < Mu /\ nu (src k) = nd k /\ Pass (a (nd k)) (fst (iu (src k))) (fst (id k));
  tb_once : forall j k, j < k < Md -> src j < src k;
  tb_fin : forall m, m < Mu -> fu m = true -> exists k, k < Md /\ src k = m }.

Section Groups.
Variables (N M : nat) (no : nat -> nat) (fin kp : nat -> bool) (at_ : nat -> span) (it : nat -> item) (me : nat -> bytes).
Hypothesis O : evs_ok N M no fin kp at_ it me.
Lemma groups : exists ll, concat ll = seq 0 M /\ length ll = N /\ tags 0 ll = map (fun x => (no x, x)) (seq 0 M) /\ forall j g, nth_error ll j = Some g -> exists b : bool, Group (me j) (map it g) (if b then CKeep else CClose) /\ (S j < N -> b = true).
Proof.
  destruct O as [O1 O2 O3 O4 O5 _ _]. destruct (cut_all no fin M N O1 O2 O3) as (ll & C & L & G). exists ll. split; [exact C|]. split; [exact L|]. split; [exact (grp_tags no fin ll _ C G)|]. intros j g Ng.
  assert (Lo : forall y, In y g -> y < M). { intros y I. assert (Iy : In y (concat ll)) by (apply in_concat; exists g; split; [exact (nth_error_In _ _ Ng)|exact I]). rewrite C in Iy. apply in_seq in Iy. lia. }
  destruct (G j g Ng) as ((l0 & x & -> & Fx & F0) & Fn). rewrite Forall_forall in Fn. pose proof (Lo x ltac:(apply in_or_app; right; left; reflexivity)) as Lx. pose proof (Fn x ltac:(apply in_or_app; right; left; reflexivity)) as Nx.
  exists (kp x). split; [|intros Lj; apply O5; [exact Lx|rewrite Nx; exact Lj]]. clear Ng. induction F0 as [|y l0 Fy _ IH].
  - cbn [app map]. destruct (O4 x Lx) as (A & B & D). rewrite Fx, Nx in *. destruct (it x) as [r w]. cbn [fst snd] in *. apply Gr_last; auto; [|destruct (kp x); discriminate].
    destruct (interim (rsp_status r)) eqn:I; [|reflexivity]. apply interim_range in I. lia.
  - cbn [app map]. pose proof (Lo y (or_introl eq_refl)) as Ly. destruct (O4 y Ly) as (A & B & D). rewrite Fy, (Fn y (or_introl eq_refl)) in *. destruct D as (D1 & D2 & D3). rewrite D3 in A. destruct (it y) as [r w]. cbn [fst snd] in *. apply Gr_mid; auto.
    apply IH; intros z I; [apply Lo|apply Fn]; right; exact I.
Qed.
End Groups.

Section Table.
Variables (px pu : bool) (Send : request -> request -> Prop) (Pass : request -> response -> response -> Prop) (N Mu Md : nat) (q a : nat -> request) (u v : nat -> bytes)
  (nu nd : nat -> nat) (fu fd ku kd : nat -> bool) (su sd : nat -> span) (iu id : nat -> item) (src : nat -> nat).
Hypothesis T : table px pu Send Pass N Mu Md q a u v nu nd fu fd ku kd su sd iu id src.
Definition row_of (p : nat) : drow := Dr (src p) (fst (iu (src p))) (id p).
Definition rounds (lu ld : list (list nat)) : list round :=
  map (fun i => Round (q i) (u i) (a i) (v i) (map iu (nth i lu [])) (map row_of (nth i ld [])) (S i =? N) (S i =? N)) (seq 0 N).
Lemma map_nth_all {A : Type} (d : A) (l : list A) : map (fun i => nth i l d) (seq 0 (length l)) = l.
Proof. apply nth_ext with (d := d) (d' := d); [rewrite length_map, length_seq; reflexivity|]. rewrite length_map, length_seq. intros n L. rewrite (nth_indep _ d (nth 0 l d)) by (rewrite length_map, length_seq; exact L). rewrite (map_nth (fun i => nth i l d)), seq_nth by exact L. reflexivity. Qed.
Section Lists.
Variables (lu ld : list (list nat)).
Hypotheses (Cu : concat lu = seq 0 Mu) (Lu : length lu = N) (Tu : tags 0 lu = map (fun x => (nu x, x)) (seq 0 Mu)) (Gu : forall j g, nth_error lu j = Some g -> exists b : bool, Group (req_method (a j)) (map iu g) (if b then CKeep else CClose) /\ (S j < N -> b = true)).
Hypotheses (Cd : concat ld = seq 0 Md) (Ld : length ld = N) (Td : tags 0 ld = map (fun x => (nd x, x)) (seq 0 Md)) (Gd : forall j g, nth_error ld j = Some g -> exists b : bool, Group (req_method (q j)) (map id g) (if b then CKeep else CClose) /\ (S j < N -> b = true)).
Local Notation rs := (rounds lu ld).
Lemma up_of : map x_up rs = map (map iu) lu.
Proof. unfold rounds. rewrite map_map. cbn [x_up]. transitivity (map (map iu) (map (fun i => nth i lu []) (seq 0 (length lu)))); [rewrite Lu, map_map; reflexivity|rewrite map_nth_all; reflexivity]. Qed.
Lemma dn_of : map x_dn rs = map (map row_of) ld.
Proof. unfold rounds. rewrite map_map. cbn [x_dn]. transitivity (map (map row_of) (map (fun i => nth i ld []) (seq 0 (length ld)))); [rewrite Ld, map_map; reflexivity|rewrite map_nth_all; reflexivity]. Qed.
Lemma dit_of : map x_dit rs = map (map id) ld.
Proof. unfold x_dit. rewrite <- (map_map x_dn (map dr_it)), dn_of, map_map. apply map_ext. intros g. rewrite map_map. reflexivity. Qed.
Lemma rounds_len : length rs = N. Proof. unfold rounds. rewrite length_map, length_seq. reflexivity. Qed.
Lemma tags_firstn {A : Type} (ll : list (list A)) n m i z : nth_error (tags 0 ll) m = Some (i, z) -> i < n -> nth_error (tags 0 (firstn n ll)) m = Some (i, z).
Proof.
  intros E L. rewrite <- (firstn_skipn n ll), tags_app in E. destruct (Nat.lt_ge_cases m (length (tags 0 (firstn n ll)))) as [H|H]; [rewrite nth_error_app1 in E by exact H; exact E|].
  rewrite nth_error_app2 in E by exact H. apply nth_error_In, tags_low in E. cbn [fst] in E. pose proof (length_firstn n ll) as Q. destruct (Nat.le_ge_cases n (length ll)); [lia|]. rewrite skipn_all2 in E by lia. cbn [length] in E. lia.
Qed.
Lemma firstn_one {A : Type} (l : list A) n x : nth_error l n = Some x -> firstn (S n) l = firstn n l ++ [x].
Proof. revert n. induction l as [|y l IH]; intros [|n] E; try discriminate E; [injection E as ->; reflexivity|]. change (y :: firstn (S n) l = y :: (firstn n l ++ [x])). rewrite (IH n E). reflexivity. Qed.
Lemma nth_seq0 n M : n < M -> nth_error (seq 0 M) n = Some n.
Proof. intros L. rewrite (nth_error_nth' _ 0) by (rewrite length_seq; exact L). rewrite seq_nth by exact L. reflexivity. Qed.
Lemma rounds_ok i x : nth_error rs i = Some x -> RoundOk px pu Send Pass (firstn i rs) x /\ (S i < N -> open_round x).
Proof.
  intros E. pose proof E as E'. unfold rounds in E. rewrite nth_error_map in E. destruct (nth_error (seq 0 N) i) as [j|] eqn:Ej; [|discriminate E]. assert (L : i < N) by (rewrite <- (length_seq N 0); apply nth_error_Some; congruence). rewrite (nth_seq0 _ _ L) in Ej. injection Ej as <-. injection E as <-.
  destruct T as [[Tq] [Ta] Ts _ _ Tr _ _]. split; [split; cbn [x_q x_u x_a x_v x_up x_dn x_de x_ue]|].
  - destruct (Tq i L) as (Tt & cl & Oq & Hq). destruct (nth_error ld i) as [g|] eqn:Ng; [|apply nth_error_None in Ng; lia]. destruct (Gd i g Ng) as (b & Gg & Hb). split; [exact Tt|]. exists cl, (if b then CKeep else CClose). split; [exact Oq|].
    split; [unfold x_dit; cbn [x_dn]; rewrite (nth_error_nth _ _ [] Ng), map_map; exact Gg|]. intros Ei. pose proof (proj1 (Nat.eqb_neq (S i) N) Ei) as Ei1. destruct (Hq ltac:(lia)) as (? & ?). rewrite (Hb ltac:(lia)). auto.
  - destruct (Ta i L) as (Tt & cl & Oq & Hq). destruct (nth_error lu i) as [g|] eqn:Ng; [|apply nth_error_None in Ng; lia]. destruct (Gu i g Ng) as (b & Gg & Hb). split; [exact Tt|]. exists cl, (if b then CKeep else CClose). split; [exact Oq|].
    split; [rewrite (nth_error_nth _ _ [] Ng); exact Gg|]. intros Ei. pose proof (proj1 (Nat.eqb_neq (S i) N) Ei) as Ei1. destruct (Hq ltac:(lia)) as (? & ?). rewrite (Hb ltac:(lia)). auto.
  - exact (Ts i L).
  - apply Forall_forall. intros y I. apply in_map_iff in I as (p & <- & I). cbn [row_of dr_at dr_of dr_it].
    assert (Ip : In (i, p) (tags 0 ld)).
    { destruct (nth_error ld i) as [g|] eqn:Ng; [|apply nth_error_None in Ng; lia]. rewrite (nth_error_nth _ _ [] Ng) in I. clear - Ng I. assert (H : forall o, In (o + i, p) (tags o ld)); [|exact (H 0)]. revert i Ng. induction ld as [|h l IH]; intros [|i] Ng o; try discriminate Ng; cbn [tags].
      - injection Ng as ->. rewrite Nat.add_0_r. apply in_or_app. left. apply in_map. exact I.
      - apply in_or_app. right. rewrite <- Nat.add_succ_comm. exact (IH i Ng (S o)). }
    rewrite Td in Ip. apply in_map_iff in Ip as (p' & Ep & Ip). injection Ep as Ep ->. apply in_seq in Ip. destruct (Tr p ltac:(lia)) as (Ls & Ns & Pa). rewrite Ep in *. split; [|exact Pa].
    match goal with |- nth_error (tags 0 (map _ (map _ ?L))) _ = _ => replace L with (firstn (S i) rs) by (rewrite (firstn_one _ _ _ E'); reflexivity) end.
    rewrite length_firstn, rounds_len, Nat.min_l by lia. rewrite <- !firstn_map. apply tags_firstn; [|lia]. rewrite up_of, !tags_map, map_map. rewrite Tu, map_map, nth_error_map, (nth_seq0 _ _ Ls). cbn. rewrite Ns. reflexivity.
  - intros Ls. assert (Q : (S i =? N) = false) by (apply Nat.eqb_neq; lia). split; exact Q.
Qed.
Lemma rounds_valid : Valid px pu Send Pass rs.
Proof.
  assert (H : forall n, n <= N -> Valid px pu Send Pass (firstn n rs)); [|specialize (H N (le_n _)); rewrite firstn_all2 in H by (rewrite rounds_len; lia); exact H].
  induction n as [|n IH]; intros L; [constructor|]. destruct (nth_error rs n) as [x|] eqn:E; [|apply nth_error_None in E; rewrite rounds_len in E; lia]. rewrite (firstn_one _ _ _ E). constructor; [apply IH; lia| |exact (proj1 (rounds_ok _ _ E))].
  apply Forall_forall. intros y I. apply In_nth_error in I as (k & Nk). assert (Lk : k < n) by (pose proof (length_firstn n rs); assert (k < length (firstn n rs)) by (apply nth_error_Some; congruence); lia).
  rewrite nth_error_firstn in Nk. rewrite (proj2 (Nat.ltb_lt _ _) Lk) in Nk. apply (proj2 (rounds_ok _ _ Nk)). lia.
Qed.
Lemma srcs_of : map dr_at (concat (map x_dn rs)) = map src (seq 0 Md).
Proof. rewrite dn_of, <- concat_map, Cd, map_map. reflexivity. Qed.
Lemma rounds_clean : Clean rs.
Proof.
  destruct T as [_ _ _ [_ _ _ Iu _ _ _] _ Tr To Tf]. split.
  - rewrite srcs_of. apply NoDup_nth with (d := src 0). rewrite length_map, length_seq. intros i j Li Lj E. rewrite !(map_nth src), !seq_nth in E by assumption. cbn in E. destruct (Nat.lt_trichotomy i j) as [H|[H|H]]; [specialize (To i j ltac:(lia)); lia|exact H|specialize (To j i ltac:(lia)); lia].
  - rewrite srcs_of, up_of, <- concat_map, Cu, map_map. intros n r Nr Lr. rewrite nth_error_map in Nr. destruct (nth_error (seq 0 Mu) n) as [m|] eqn:Em; [|discriminate Nr]. assert (L : n < Mu) by (rewrite <- (length_seq Mu 0); apply nth_error_Some; congruence). rewrite (nth_seq0 _ _ L) in Em. injection Em as <-. injection Nr as <-.
    assert (F : fu n = true). { destruct (fu n) eqn:F; [reflexivity|]. destruct (Iu n L) as (_ & _ & D). rewrite F in D. destruct D as (D & _). apply interim_range in D. lia. }
    destruct (Tf n L F) as (k & Lk & <-). apply in_map, in_seq. lia.
Qed.
Lemma in_rounds x : In x rs -> exists i, i < N /\ x_q x = q i /\ x_u x = u i /\ x_a x = a i /\ x_v x = v i.
Proof. intros I. apply in_map_iff in I as (i & <- & I). apply in_seq in I. exists i. split; [lia|auto]. Qed.

(** *** What they show *)
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin).
Definition tq (q : nat -> request) (u : nat -> bytes) : list (span * option nat * hv) := map (fun k => ((length (concat (map u (seq 0 k))), length (concat (map u (seq 0 (S k))))), Some k, vq (length (u k) - length (req_body (q k))) (q k))) (seq 0 N).
Definition tr (M : nat) (no : nat -> nat) (at_ : nat -> span) (it : nat -> item) (me : nat -> bytes) : list (span * option nat * hv) := map (fun m => (at_ m, Some (no m), vr (Some (me (no m))) (fst (it m)))) (seq 0 M).
Definition tobs (Q R : list (span * option nat * hv)) : hobs := HObs (BDir Q Q None true true) (BDir R R None true true) [] (all_ended N) (all_ended N) (all_ended N) (all_ended N) org org false.
Lemma obs_rows (qq : nat -> request) (uu : nat -> bytes) M no fin kp at_ it ll (O : evs_ok N M no fin kp at_ it (fun k => req_method (qq k))) :
  concat ll = seq 0 M -> tags 0 ll = map (fun x => (no x, x)) (seq 0 M) -> obs vq vr org (map (fun i => (qq i, uu i)) (seq 0 N)) (map (map it) ll) = tobs (tq qq uu) (tr M no at_ it (fun k => req_method (qq k))).
Proof.
  intros C Tt. unfold obs, tobs. rewrite length_map, length_seq.
  assert (E1 : map (qrow vq) (qins 0 0 (map (fun i => (qq i, uu i)) (seq 0 N))) = tq qq uu).
  { unfold tq. assert (H : forall n o a, a = length (concat (map uu (seq 0 o))) -> map (qrow vq) (qins o a (map (fun i => (qq i, uu i)) (seq o n))) = map (fun k => ((length (concat (map uu (seq 0 k))), length (concat (map uu (seq 0 (S k))))), Some k, vq (length (uu k) - length (req_body (qq k))) (qq k))) (seq o n)).
    { clear. induction n as [|n IH]; intros o a0 E; [reflexivity|]. assert (E' : a0 + length (uu o) = length (concat (map uu (seq 0 (S o))))) by (rewrite seq_S, map_app, concat_app, length_app, <- E; cbn; rewrite app_nil_r; reflexivity).
      cbn [seq map qins]. rewrite (IH (S o) _ E'). f_equal. unfold qrow, wrowV. cbn [qi_at qi_num qi_req qi_text]. rewrite E', E. reflexivity. }
    exact (H N 0 0 eq_refl). }
  assert (E2 : map (grow_at vr (map (fun i => (qq i, uu i)) (seq 0 N))) (gins 0 0 (map (map it) ll)) = tr M no at_ it (fun k => req_method (qq k))).
  { destruct O as [_ _ Lo _ _ Oa Ot]. pose proof (gins_rows it at_ ll 0 0 ltac:(rewrite C; exact Oa) ltac:(intros x I; rewrite C in I; apply in_seq in I; apply Ot; lia)) as G.
    transitivity (map (fun z : span * (nat * response) => (fst z, Some (fst (snd z)), vr (meth_at (map (fun i => (qq i, uu i)) (seq 0 N)) (fst (snd z))) (snd (snd z)))) (map (fun g => (ri_span g, (ri_group g, ri_rsp g))) (gins 0 0 (map (map it) ll)))); [rewrite map_map; reflexivity|].
    rewrite G, Tt, !map_map. unfold tr. apply map_ext_in. intros m I. apply in_seq in I. cbn [fst snd]. unfold meth_at. rewrite nth_error_map, (nth_seq0 _ _ (Lo m ltac:(lia))). reflexivity. }
  rewrite E1, E2. reflexivity.
Qed.
Theorem rounds_pict : pict vq vr org rs = Two (tobs (tq q u) (tr Md nd sd id (fun k => req_method (q k)))) (tobs (tq a v) (tr Mu nu su iu (fun k => req_method (a k))))
  (map (fun i => (i, i)) (seq 0 N)) true [] (map (fun p => ((0, p), Relayed (0, src p))) (seq 0 Md)) true [] [].
Proof.
  unfold pict. rewrite rounds_len, up_of, dit_of. f_equal.
  - unfold rounds. rewrite map_map. exact (obs_rows q u _ _ _ _ _ _ _ (tb_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) Cd Td).
  - unfold rounds. rewrite map_map. exact (obs_rows a v _ _ _ _ _ _ _ (tb_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) Cu Tu).
  - rewrite dn_of, <- concat_map, Cd. unfold row. rewrite length_map, length_seq. generalize (seq 0 Md). clear. intros l. induction l as [|x l IH]; [reflexivity|]. cbn [map combine fst snd]. f_equal. exact IH.
Qed.
End Lists.
End Table.

(** ** A table is an execution, and its verdict *)
Theorem table_cover px pu Send Pass N Mu Md q a u v nu nd fu fd ku kd su sd iu id src : table px pu Send Pass N Mu Md q a u v nu nd fu fd ku kd su sd iu id src ->
  exists l, Valid px pu Send Pass l /\ Clean l /\ (forall x, In x l -> exists i, i < N /\ x_q x = q i /\ x_u x = u i /\ x_a x = a i /\ x_v x = v i) /\
    forall vq vr org, pict vq vr org l = Two (tobs N org (tq N vq q u) (tr vr Md nd sd id (fun k => req_method (q k)))) (tobs N org (tq N vq a v) (tr vr Mu nu su iu (fun k => req_method (a k))))
      (map (fun i => (i, i)) (seq 0 N)) true [] (map (fun p => ((0, p), Relayed (0, src p))) (seq 0 Md)) true [] [].
Proof.
  intros T. destruct (groups _ _ _ _ _ _ _ _ (tb_u _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)) as (lu & Cu & Lu & Tu & Gu). destruct (groups _ _ _ _ _ _ _ _ (tb_d _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)) as (ld & Cd & Ld & Td & Gd).
  exists (rounds N q a u v iu id src lu ld). split; [eapply rounds_valid; eassumption|]. split; [eapply rounds_clean; eassumption|]. split; [exact (in_rounds N q a u v iu id src lu ld Lu Ld)|]. intros vq vr org. eapply rounds_pict; eassumption.
Qed.
