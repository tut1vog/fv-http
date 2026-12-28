(** * IV-XI, IV934 and IV938 (file DeltaObs): what a list of rounds shows to
      HCC-X

    [DeltaSerial.serial] makes an execution of a list of rounds.  Here:

    - [side_obs]: the observation of each of its connections, written out:
      every request and response once, by its place, its number and its
      view, read as it was written, and every exchange ended;
    - [side_ordinary], [side_settled]: each connection meets the
      conditions of [DeltaHopSafe.hop_safe].

    No implementation is mentioned. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops.
From FvHttp Require Import XOneView XOne XOneH1B XTwo UHfx.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe DeltaTwo DeltaPath DeltaSerial.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

Lemma forall2_right {A B : Type} (P : A -> B -> Prop) l m : Forall2 P l m -> forall n y, nth_error m n = Some y -> exists x, nth_error l n = Some x /\ P x y.
Proof. induction 1 as [|x y l m H _ IH]; intros [|n] z N; try discriminate N; [injection N as <-; exists x; auto|exact (IH n z N)]. Qed.

(** The requests and their responses, side by side. *)
Definition Fit (ql : list (request * bytes)) (rl : list (list item)) : Prop :=
  Forall2 (fun x l => req_trailers (fst x) = [] /\ (exists cl, ReqOctets strict (snd x) (fst x) cl) /\ exists k, Group (req_method (fst x)) l k) ql rl.
Definition meth_at (ql : list (request * bytes)) (i : nat) : option bytes := option_map (fun x => req_method (fst x)) (nth_error ql i).

Section Obs.
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin).
Definition qrow (x : qinst) : span * option nat * hv := wrowV vq x.
Definition grow_at (ql : list (request * bytes)) (g : HFXRun.rinst) : span * option nat * hv := (ri_span g, Some (ri_group g), vr (meth_at ql (ri_group g)) (ri_rsp g)).
Definition all_ended (n : nat) : list (nat * st) := map (fun i => (i, Ended)) (seq 0 n).
Definition obs (ql : list (request * bytes)) (rl : list (list item)) : hobs :=
  let q := map qrow (qins 0 0 ql) in let r := map (grow_at ql) (gins 0 0 rl) in let n := length ql in
  HObs (BDir q q None true true) (BDir r r None true true) [] (all_ended n) (all_ended n) (all_ended n) (all_ended n) org org false.

Lemma qins_nums i a l : map qi_num (qins i a l) = seq i (length l).
Proof. revert i a. induction l as [|[q u] l IH]; intros i a; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.
Lemma find_ins i a l k : i <= k -> find (fun x => qi_num x =? k) (qins i a l) = match nth_error l (k - i) with Some (q, u) => Some (mkQinst k q u (a + length (qtext (firstn (k - i) l)))) | None => None end.
Proof.
  revert i a. induction l as [|[q u] l IH]; intros i a L; cbn [qins find]; [destruct (k - i); reflexivity|]. cbn [qi_num]. destruct (Nat.eqb_spec i k) as [->|N]; [rewrite Nat.sub_diag; cbn; rewrite Nat.add_0_r; reflexivity|].
  rewrite IH by lia. replace (k - i) with (S (k - S i)) by lia. cbn [nth_error firstn]. destruct (nth_error l (k - S i)) as [[q' u']|]; [|reflexivity]. unfold qtext. cbn. rewrite length_app, Nat.add_assoc. reflexivity.
Qed.
Lemma qins_end i a l x : In x (qins i a l) -> qi_at x + length (qi_text x) <= a + length (qtext l).
Proof.
  revert i a. induction l as [|[q u] l IH]; intros i a; cbn; [intros []|]. unfold qtext in *. cbn. rewrite length_app. intros [<-|I]; cbn; [lia|]. specialize (IH _ _ I). lia.
Qed.
Lemma insts_end n o a l g : In g (insts n o a (map fst l) (map snd l)) -> ri_at g + length (ri_text g) <= a + length (gtext l).
Proof. revert o a. unfold gtext. induction l as [|[r u] l IH]; intros o a; cbn; [intros []|]. rewrite length_app. intros [<-|I]; cbn; [lia|]. specialize (IH _ _ I). lia. Qed.
Lemma gins_end i a ll g : In g (gins i a ll) -> ri_at g + length (ri_text g) <= a + length (gtexts ll).
Proof.
  revert i a. induction ll as [|l ll IH]; intros i a; cbn; [intros []|]. unfold gtexts in *. cbn. rewrite length_app. intros [I|I]%in_app_or; [pose proof (insts_end _ _ _ _ _ I); lia|]. specialize (IH _ _ I). lia.
Qed.
Lemma gnews_some n a l x : In x l -> exists g, In g (gnews n a l) /\ ri_group g = n /\ ri_rsp g = fst x.
Proof.
  unfold gnews. generalize 0 as o. revert a. induction l as [|[r u] l IH]; intros a o; [intros []|]. intros [<-|I]; [eexists; split; [left; reflexivity|auto]|]. destruct (IH (a + length u) (S o) I) as (g & J & E). exists g. split; [right; exact J|exact E].
Qed.
Lemma gins_final i a ql rl k : Forall2 (fun (x : request * bytes) (l : list item) => exists k, Group (req_method (fst x)) l k) ql rl -> i <= k < i + length ql -> exists g, In g (gins i a rl) /\ ri_group g = k /\ 200 <= rsp_status (ri_rsp g).
Proof.
  intros H. revert i a. induction H as [|x l ql rl (kk & G) _ IH]; intros i a L; cbn [length] in L; [lia|]. cbn [gins]. destruct (Nat.eq_dec k i) as [->|N].
  - destruct (group_one_final _ _ _ G) as (l0 & r & u & -> & _ & Lr). destruct (gnews_some i a (l0 ++ [(r, u)]) (r, u) ltac:(apply in_or_app; right; left; reflexivity)) as (g & I & E & Er). exists g. rewrite Er. split; [apply in_or_app; left; exact I|auto].
  - destruct (IH (S i) (a + length (gtext l)) ltac:(lia)) as (g & I & E). exists g. split; [apply in_or_app; right; exact I|exact E].
Qed.
Lemma fit_groups ql rl : Fit ql rl -> Forall2 (fun (x : request * bytes) (l : list item) => exists k, Group (req_method (fst x)) l k) ql rl.
Proof. induction 1 as [|x l ql rl (_ & _ & H) _ IH]; constructor; auto. Qed.
Lemma still_over X : Forall still X -> c_over X = false /\ s_over X = false /\ dropped X = [] /\ existsb (fun e => match e with XcClose => true | _ => false end) X = false.
Proof.
  induction 1 as [|e X (C & S) _ (A & B & D & E)]; [auto|]. unfold c_over, s_over, dropped in *. cbn [existsb flat_map]. rewrite A, B, D, E. destruct e; try destruct S; try destruct C; auto.
Qed.

Section Side.
Variables (X : list xev) (ql : list (request * bytes)) (rl : list (list item)).
Hypotheses (Sd : Side X ql rl) (Ft : Fit ql rl).
Lemma side_smeth i : smeth X i = meth_at ql i.
Proof.
  unfold smeth. rewrite (si_takes _ _ _ Sd), (si_begun _ _ _ Sd). assert (E : forall l, find (fun k => tk_num k =? i) (map took l) = option_map took (find (fun x => qi_num x =? i) l)) by (induction l as [|x l IH]; [reflexivity|]; cbn; destruct (qi_num x =? i); auto).
  rewrite E, find_ins by lia. rewrite Nat.sub_0_r. unfold meth_at. destruct (nth_error ql i) as [[q u]|]; reflexivity.
Qed.
Lemma side_cmeth i : cmeth X i = meth_at ql i.
Proof. unfold cmeth. rewrite (si_begun _ _ _ Sd), find_ins by lia. rewrite Nat.sub_0_r. unfold meth_at. destruct (nth_error ql i) as [[q u]|]; reflexivity. Qed.
Lemma ended_of (f : qinst -> bool) : (forall x, In x (qins 0 0 ql) -> f x = true) -> map (fun x => (qi_num x, stage_of (f x) false)) (qins 0 0 ql) = all_ended (length ql).
Proof. intros H. unfold all_ended. rewrite <- (qins_nums 0 0 ql), map_map. apply map_ext_in. intros x I. rewrite (H x I). reflexivity. Qed.
Lemma side_final i : i < length ql -> final_in X i = true /\ final_out X i = true.
Proof.
  intros L. destruct (gins_final 0 0 ql rl i (fit_groups _ _ Ft) ltac:(lia)) as (g & I & E & R). split.
  - unfold final_in. rewrite (si_reads _ _ _ Sd), (si_gens _ _ _ Sd). apply existsb_exists. exists (readof g). split; [apply in_map; exact I|]. change ((ri_group g =? i) && fin_g g = true). rewrite E, Nat.eqb_refl. exact (proj2 (Nat.leb_le 200 _) R).
  - unfold final_out. rewrite (si_gens _ _ _ Sd), (si_in _ _ _ Sd). apply existsb_exists. exists g. split; [exact I|]. pose proof (proj2 (Nat.leb_le 200 _) R) as R'. cbv beta. rewrite E, Nat.eqb_refl, R'. exact (proj2 (Nat.leb_le _ _) (gins_end 0 0 rl _ I)).
Qed.
Theorem side_obs : DeltaHopSafe.hopV vq vr org X = obs ql rl.
Proof.
  destruct (still_over _ (si_still _ _ _ Sd)) as (O1 & O2 & O3 & O4). unfold DeltaHopSafe.hopV, obs. rewrite O1, O2, O3, O4. rewrite (si_takes _ _ _ Sd), (si_reads _ _ _ Sd), !(si_begun _ _ _ Sd), !(si_gens _ _ _ Sd). cbn [map]. rewrite !app_nil_r.
  assert (Lo : forall x, In x (qins 0 0 ql) -> qi_num x < length ql) by (intros x I; apply qins_in in I as (? & _); lia).
  f_equal.
  - f_equal. rewrite flat_map_concat_map, map_map. induction (qins 0 0 ql) as [|x l IH]; [reflexivity|]. cbn. f_equal; [|apply IH; intros y I; apply Lo; right; exact I]. unfold qrow, wrowV. do 3 f_equal. lia.
  - f_equal; [|rewrite map_map]; apply map_ext; intros g; unfold growV, rrowV, grow_at, readof; cbn; rewrite ?side_smeth, ?side_cmeth; reflexivity.
  - apply ended_of. intros x I. unfold sent_out. rewrite (si_out _ _ _ Sd). apply Nat.leb_le. exact (qins_end _ _ _ _ I).
  - apply (ended_of (fun x => final_in X (qi_num x))). intros x I. exact (proj1 (side_final _ (Lo _ I))).
  - rewrite map_map. exact (ended_of (fun _ => true) (fun _ _ => eq_refl)).
  - rewrite map_map. apply (ended_of (fun x => final_out X (qi_num x))). intros x I. exact (proj2 (side_final _ (Lo _ I))).
Qed.
Lemma side_ordinary : Ordinary X.
Proof.
  split; [eapply Forall_impl; [|exact (si_still _ _ _ Sd)]; intros e (C & _); exact C|]. exists (fun i => match meth_at ql i with Some m => m | None => [] end). split.
  - intros x I. rewrite (si_takes _ _ _ Sd), (si_begun _ _ _ Sd) in I. apply in_map_iff in I as (y & <- & I). apply qins_in in I as (_ & N). rewrite Nat.sub_0_r in N. cbn. unfold meth_at. rewrite N. reflexivity.
  - intros g I. rewrite (si_gens _ _ _ Sd) in I. apply gins_in in I as (l & _ & N & J). rewrite Nat.sub_0_r in N. destruct (forall2_right _ _ _ (fit_groups _ _ Ft) _ _ N) as (x & Nx & (k & G)). unfold meth_at. rewrite Nx. exact (group_framed _ _ _ _ G J).
Qed.
Lemma side_settled k : c_wait k = [] -> Settled X k.
Proof. intros W. split; [exact W|]. rewrite (si_takes _ _ _ Sd), (si_reads _ _ _ Sd), !length_map. auto. Qed.
End Side.
End Obs.
