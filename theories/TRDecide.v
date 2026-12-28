(** * SD-2.0-II: whether an execution settles the core (SD2-18, SD2-19)

    - [Determined]: all histories of an execution agree.  Then one good
      history is as good as all ([determined_one]); otherwise it says
      nothing of the others ([open_no_answer]).
    - [first_open]: the first domain leaves [TRCore.Core] and
      [TRWhen.Sync2] open.  [first_determined], [made_determined]: both
      domains settle [TRDown.Core2].
    - [first_desync2], [made_old], [silent_core2], [cut_core2],
      [end_core2]: what was shown of the old core, for the new one. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFSwitch XOneView XTwo
  RefH2Watch RefH2Run RTSys RTObs RTAbort RTAbortObs RTSettled RTGen RTHops RTProxy TREnd TRRep TRConv TRMach TRRun TREarly TRGround TRConsume TRBound TRPlace TRReal TRSettle TRJoint TRJointRun TRHcc TRJointHcc TRMake TRMakeObs TRMakeJudge TRSync TRSyncRun TRSyncMake TRFacts TRWhen TRWhenRun TRWhenMake TROnce TRCore TRAgree TRDown.
From FvHttp Require TRCut TRCutEnd.
From FvHttp Require UFinalI.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** One execution, all its histories (SD2-18) *)
Section Decide.
Context {X H : Type} (R : X -> H -> Prop) (P : H -> Prop).
(** What an execution says of [P], whichever of its histories is asked. *)
Definition Determined : Prop := forall e h h', R e h -> R e h' -> (P h <-> P h').
(** An execution that leaves [P] open: what it keeps is too little. *)
Definition LeftOpen (e : X) : Prop := (exists h, R e h /\ P h) /\ exists h, R e h /\ ~ P h.
Definition Some_ (e : X) : Prop := exists h, R e h /\ P h.
Definition All_ (e : X) : Prop := forall h, R e h -> P h.
Theorem determined_closed : Determined -> forall e, ~ LeftOpen e.
Proof. intros D e ((h & Rh & Y) & (h' & Rh' & N)). exact (N (proj1 (D _ _ _ Rh Rh') Y)). Qed.
(** Then the two readings of a verdict agree, and one history decides. *)
Theorem determined_one : Determined -> forall e h, R e h -> (Some_ e <-> P h) /\ (All_ e <-> P h) /\ (~ Some_ e <-> ~ P h).
Proof.
  intros D e h Rh. assert (S : Some_ e <-> P h) by (split; [intros (h' & Rh' & Y); exact (proj1 (D _ _ _ Rh' Rh) Y)|intros Y; now exists h]). split; [exact S|]. split; [|now rewrite S]. split; [intros A; exact (A _ Rh)|intros Y h' Rh'; exact (proj1 (D _ _ _ Rh Rh') Y)].
Qed.
(** Without it a history that is in step says nothing of the others. *)
Theorem open_no_answer e : LeftOpen e -> Some_ e /\ ~ All_ e.
Proof. intros (S & (h & Rh & N)). split; [exact S|]. intros A. exact (N (A _ Rh)). Qed.
End Decide.

(** ** The first domain leaves the old core open *)
Theorem first_open jobs e h r i A : Walk jobs (fst e) (snd e) -> OK (fst e) -> Joined jobs (fst e) (snd e) h r -> In (i, Some A) (st_out r) ->
  LeftOpen (TRJointHcc.Realizes jobs) Core e /\ LeftOpen (TRJointHcc.Realizes jobs) Sync2 e.
Proof.
  intros W K J I. destruct (joined_once _ _ _ _ _ J) as (h1 & r1 & J1 & O1). destruct (joined_twice _ _ _ _ _ _ _ W J I) as (h2 & r2 & J2 & O2).
  assert (H1 : TRJointHcc.Realizes jobs e h1) by (now exists r1). assert (H2 : TRJointHcc.Realizes jobs e h2) by (now exists r2).
  assert (S1 : Sync2 h1) by (apply (run_two _ _ _ W H1); split; [now apply (run_sync _ _ _ W H1)|exact O1]). split; split; [exists h1|exists h2|exists h1|exists h2]; (split; [assumption|]).
  - now apply (run_core _ _ W _ H1).
  - intros C. exact (O2 (co_once _ C)).
  - exact S1.
  - intros C. exact (O2 (s2_once _ C)).
Qed.

(** ** The first domain, with the messages on record *)
Definition idle (i : nat) (x : item) : Prop := match x with Do t => puts i t = false | Sub s => sub_to s <> i end.
Lemma idle_next i p x : idle i x -> next i (Some p) x = Some p.
Proof. destruct x as [t|s]; cbn; intros I; [now rewrite I|now rewrite (proj2 (Nat.eqb_neq _ _) I)]. Qed.
Lemma idle_on i d p : Forall (idle i) d -> fold_left (next i) d (Some p) = Some p.
Proof. induction 1 as [|x d I _ IH]; [reflexivity|]. cbn [fold_left]. now rewrite idle_next. Qed.
(** One final message to [i], begun before the first octet, and closed
    after the last if it is. *)
Definition Along (i : nat) (src : option (nat * nat)) (d : tale) : Prop := exists a b c, d = a ++ Sub (Open i true src) :: b ++ c /\ Forall (idle i) a /\
  Forall (fun x => match x with Do _ => True | Sub s => sub_to s <> i end) b /\ (c = [] \/ exists c', c = Sub (Close i) :: c' /\ Forall (idle i) c').
Lemma along_lives i src d : Along i src d -> phase_of i d = Some (Sending true) \/ phase_of i d = Some Finished.
Proof.
  intros (a & b & c & -> & A & B & C). assert (Eb : phase_of i (a ++ Sub (Open i true src) :: b) = Some (Sending true)).
  { rewrite phase_app. unfold phase_of. rewrite (idle_on _ _ _ A). cbn [fold_left next sub_to]. rewrite Nat.eqb_refl. cbn [moves]. induction B as [|x b Bx _ IH]; [reflexivity|]. cbn [fold_left]. replace (next i (Some (Sending true)) x) with (Some (Sending true)); [exact IH|].
    destruct x as [t|s]; cbn [next]; [now destruct (puts i t)|now rewrite (proj2 (Nat.eqb_neq _ _) Bx)]. }
  rewrite app_comm_cons, app_assoc, phase_app, Eb. destruct C as [->|(c' & -> & C)]; [now left|right]. cbn [fold_left next sub_to]. rewrite Nat.eqb_refl. cbn [moves]. exact (idle_on _ _ _ C).
Qed.
Lemma along_opens i src d l k : Along i src d -> In (Sub (Open i l (Some k))) d -> src = Some k /\ l = true.
Proof.
  intros (a & b & c & -> & A & B & C) I. apply in_app_or in I as [I|[I|I]].
  - rewrite Forall_forall in A. destruct (A _ I eq_refl).
  - injection I as <- <-. auto.
  - apply in_app_or in I as [I|I]; [rewrite Forall_forall in B; destruct (B _ I eq_refl)|]. destruct C as [->|(c' & -> & C)]; [destruct I|]. destruct I as [I|I]; [discriminate I|]. rewrite Forall_forall in C. destruct (C _ I eq_refl).
Qed.
(** The desk says to whom it has begun an answer, and of what. *)
Definition Tells (s : desk) (d : tale) : Prop := forall i, (g_said (x_core (k_x s)) i = [] -> Forall (idle i) d) /\
  (g_said (x_core (k_x s)) i <> [] -> exists src, Along i src d /\ (forall c n, src = Some (c, n) -> c = 0 /\ In (ERelay i n) (k_t s)) /\ (forall n, In (ERelay i n) (k_t s) -> src = Some (0, n))).
Definition RealizesD (jobs : list job) (e : exe) (d : tale) : Prop := TRJointHcc.Realizes jobs e (base d) /\ Tells (snd e) d.

Lemma reads_whole c d t b : XRun c d t b -> forall y, In y (reads_in t) -> 200 <= rsp_status (rd_rsp y) -> rd_final y = true.
Proof.
  induction 1 as [|t b e b' R IH (_ & _ & F)]; [intros y []|]. intros y I L. unfold reads_in in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [exact (IH _ I L)|].
  destruct e; cbn in I; try contradiction. destruct I as [<-|[]]. cbn [xfacts] in F. destruct F as (_ & _ & _ & q & os & _ & ->). cbn [rd_final rd_rsp] in *. unfold HFAssoc.is_final, Response.interim_up, Response.interim. rewrite (proj2 (Nat.ltb_ge _ _) L), (proj2 (Nat.eqb_neq (rsp_status r) 101)) by lia. now rewrite !andb_false_r.
Qed.
Section FirstD.
Variables (jobs : list job) (e : exe).
Hypothesis W : Walk jobs (fst e) (snd e).
Theorem first_core2 d : RealizesD jobs e d -> (Core2 d <-> OK (fst e)).
Proof.
  intros (H & T). pose proof H as (r & Jn). pose proof (jn_actual _ _ _ _ _ Jn) as A. pose proof (actual_account _ _ A) as Q. pose proof (run_parts _ _ _ W H) as (Bd & _ & G & At). assert (Rl : Real (base d)) by (now exists r). split.
  - intros C. apply At. destruct (c2_sent _ C) as (s1 & E1 & Ri). rewrite Q in E1. injection E1 as <-. destruct Bd as (s2 & E2 & B). rewrite Q in E2. injection E2 as <-. exists r. split; [exact Q|].
    pose proof (jn_follows _ _ _ _ _ Jn) as F. apply (right_bound _ (account_run _ _ A) (real_shown _ _ _ _ W F)); [|exact B|exact Ri]. rewrite (follows_log _ _ _ _ F). exact (walk_unplaced _ _ _ W).
  - intros K. pose proof (proj2 (run_sync _ _ _ W H) K) as [B J P L E]. pose proof (run_hop _ _ _ W H) as Hp. constructor; try assumption.
    + now apply judged_delivered.
    + intros i N. destruct (T i) as [T1 T2]. destruct (g_said (x_core (k_x (snd e))) i) as [|z zs] eqn:Eg; [unfold phase_of in N; rewrite (idle_on _ _ _ (T1 eq_refl)) in N; discriminate N|]. destruct (T2 ltac:(discriminate)) as (src & Al & _). destruct (along_lives _ _ _ Al) as [Z|Z]; rewrite Z in N; discriminate N.
    + exists r. split; [exact Q|]. intros i l c k I. destruct (T i) as [T1 T2]. destruct (g_said (x_core (k_x (snd e))) i) as [|z zs] eqn:Eg; [specialize (T1 eq_refl); rewrite Forall_forall in T1; destruct (T1 _ I eq_refl)|]. destruct (T2 ltac:(discriminate)) as (src & Al & Sr & _).
      destruct (along_opens _ _ _ _ _ Al I) as [-> ->]. destruct (Sr _ _ eq_refl) as [-> Re]. destruct (carried_there _ _ _ _ _ W Re) as (v & Cv & Tv & Kv). apply (jn_convs _ _ _ _ _ Jn) in Cv. destruct L as (s1 & E1 & L). rewrite Q in E1. injection E1 as <-. specialize (L _ Cv). unfold Linked in L. rewrite Kv, Tv in L.
      assert (Pl : In (Place i) (st_log r)). { apply (place_emitted _ (account_run _ _ A)). destruct (jn_follows _ _ _ _ _ Jn) as (_ & _ & _ & Em). apply Em. rewrite Eg. discriminate. }
      destruct (L Pl) as (y & N & O). exists y. split; [exact N|]. split; [exact O|]. intros _.
      destruct (relay_facts _ _ _ _ _ W Re) as (q & r0 & a & Gt & _). pose proof (jn_run _ _ _ _ _ Jn) as Xr. apply (reads_whole _ _ _ _ Xr _ (nth_error_In _ _ N)).
      pose proof (desk_run _ _ (walk_at _ _ _ W)) as Rn. destruct (got_same _ _ _ (run_reach _ _ _ _ Rn) (run_asked _ _ _ _ Rn) _ _ _ Gt) as (_ & _ & _ & _ & _ & _ & _ & Le).
      destruct (reads_got _ _ _ _ _ Xr) as (Eg' & _). rewrite <- Eg', nth_error_map, N in Gt. injection Gt as _ ->. exact Le.
    + exact (ps_switch _ P).
    + now apply hop_linked_right.
Qed.
Theorem first_determined d d' : RealizesD jobs e d -> RealizesD jobs e d' -> (Core2 d <-> Core2 d').
Proof. intros D D'. now rewrite (first_core2 _ D), (first_core2 _ D'). Qed.
End FirstD.

(** ** Every execution of the first domain has such a record *)
Definition putsa (i : nat) (a : act) : bool := match a with Copy j _ _ _ | Fresh j _ => j =? i | _ => false end.
Lemma emitted_play b e : forall s s', play b s e = Some s' -> forall i, Emitted s' i <-> Emitted s i \/ existsb (putsa i) e = true.
Proof.
  induction e as [|x e IH]; intros s s' P i; cbn [play] in P; [injection P as <-; cbn; intuition discriminate|]. destruct (_ || _); [|discriminate P]. destruct (does s x) as [s1|] eqn:D; [|discriminate P]. rewrite (IH _ _ P i). cbn [existsb]. rewrite orb_true_iff.
  enough (E : Emitted s1 i <-> Emitted s i \/ putsa i x = true) by (rewrite E; tauto). clear P IH. unfold Emitted. destruct s as [f o l r].
  destruct x as [i0 c n|c n|c n|c n|c|c j n|c n|c n|i0 c k|i0 c k|i0|i0 c y n|i0 n|]; cbn [does] in D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q eqn:?; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_out putsa]; try (intuition discriminate).
  - match goal with Q : _ && _ = true |- _ => apply andb_true_iff in Q as [Q1 Q2]; apply Nat.ltb_lt in Q1; apply Nat.leb_le in Q2 end. split.
    + intros (z & I). apply in_app_or in I as [I|I]; [left; eauto|right]. apply in_map_iff in I as (B & [= -> _] & _). apply Nat.eqb_refl.
    + intros [(z & I)|E]; [exists z; apply in_or_app; now left|]. apply Nat.eqb_eq in E as ->. destruct (slice y n (p_back (f c))) as [|B m] eqn:S; [apply (f_equal (@len _)) in S; rewrite slice_len in S by exact Q2; cbn in S; lia|]. exists (Some B). apply in_or_app. right. now left.
  - match goal with Q : (0 <? _) = true |- _ => apply Nat.ltb_lt in Q as Q1 end. split.
    + intros (z & I). apply in_app_or in I as [I|I]; [left; eauto|right]. apply repeat_spec in I. injection I as -> _. apply Nat.eqb_refl.
    + intros [(z & I)|E]; [exists z; apply in_or_app; now left|]. apply Nat.eqb_eq in E as ->. destruct n as [|n]; [lia|]. exists None. apply in_or_app. right. now left.
Qed.
Definition targets (t : turn) : list nat := flat_map (fun a => match a with Copy j _ _ _ | Fresh j _ => [j] | _ => [] end) (tn_acts t).
Lemma puts_targets i t : puts i t = true <-> In i (targets t).
Proof.
  unfold puts, targets. rewrite existsb_exists, in_flat_map. split; intros (a & I & E); exists a; (split; [exact I|]); destruct a; try discriminate E; try destruct E as [E|[]]; try contradiction; [apply Nat.eqb_eq in E; now left|apply Nat.eqb_eq in E; now left|now apply Nat.eqb_eq|now apply Nat.eqb_eq].
Qed.
Lemma puts_deeds i h : existsb (putsa i) (deeds h) = existsb (puts i) h.
Proof. induction h as [|t h IH]; [reflexivity|]. unfold deeds in *. cbn [flat_map existsb]. now rewrite existsb_app, IH. Qed.
Lemma account_emits h s i : account h = Some s -> (Emitted s i <-> existsb (puts i) h = true).
Proof. intros Q. rewrite (emitted_play _ _ _ _ Q i), puts_deeds. split; [intros [(z & [])|E]; exact E|auto]. Qed.
Section Wrap.
Variable src : nat -> option (nat * nat).
Definition fresh_ (seen : list nat) (t : turn) : list nat := nodup Nat.eq_dec (filter (fun i => negb (existsb (Nat.eqb i) seen)) (targets t)).
Fixpoint wrap (seen : list nat) (h : hist) : tale := match h with [] => [] | t :: h => map (fun i => Sub (Open i true (src i))) (fresh_ seen t) ++ Do t :: wrap (fresh_ seen t ++ seen) h end.
Lemma base_wrap h : forall seen, base (wrap seen h) = h.
Proof.
  induction h as [|t h IH]; intros seen; [reflexivity|]. cbn [wrap]. rewrite base_app. assert (Z : forall l, base (map (fun i => Sub (Open i true (src i))) l) = []) by (induction l; [reflexivity|assumption]). rewrite Z. unfold base in *. cbn [flat_map app]. now rewrite IH.
Qed.
Lemma fresh_in seen t i : In i (fresh_ seen t) <-> In i (targets t) /\ ~ In i seen.
Proof.
  unfold fresh_. rewrite nodup_In, filter_In, negb_true_iff. split; intros [I N]; (split; [exact I|]).
  - intros J. assert (E : existsb (Nat.eqb i) seen = true) by (apply existsb_exists; exists i; split; [exact J|apply Nat.eqb_refl]). congruence.
  - apply not_true_is_false. intros E. apply existsb_exists in E as (j & J & E). apply Nat.eqb_eq in E. now subst.
Qed.
Lemma wrap_seen i h : forall seen, In i seen -> Forall (fun x => match x with Do _ => True | Sub s => sub_to s <> i end) (wrap seen h).
Proof.
  induction h as [|t h IH]; intros seen S; [constructor|]. cbn [wrap]. apply Forall_app. split; [|constructor; [exact I|apply IH, in_or_app; now right]]. apply Forall_map, Forall_forall. intros j J E. cbn in E. subst j. apply fresh_in in J. tauto.
Qed.
Lemma wrap_idle i h : existsb (puts i) h = false -> forall seen, Forall (idle i) (wrap seen h).
Proof.
  induction h as [|t h IH]; intros E seen; [constructor|]. cbn [existsb] in E. apply orb_false_iff in E as [E1 E2]. cbn [wrap]. apply Forall_app. split; [|constructor; [exact E1|now apply IH]]. apply Forall_map, Forall_forall. intros j J Q. cbn in Q. subst j. apply fresh_in in J as [J _]. apply puts_targets in J. congruence.
Qed.
Lemma wrap_along i h : existsb (puts i) h = true -> forall seen, ~ In i seen -> Along i (src i) (wrap seen h).
Proof.
  induction h as [|t h IH]; intros E seen N; [discriminate E|]. cbn [wrap]. destruct (puts i t) eqn:P.
  - assert (F : In i (fresh_ seen t)) by (apply fresh_in; split; [now apply puts_targets|exact N]). pose proof (NoDup_nodup Nat.eq_dec (filter (fun i => negb (existsb (Nat.eqb i) seen)) (targets t))) as Nd. fold (fresh_ seen t) in Nd.
    pose proof (wrap_seen i h (fresh_ seen t ++ seen) (in_or_app _ _ _ (or_introl F))) as Ws. set (d := wrap (fresh_ seen t ++ seen) h) in *. clearbody d. apply in_split in F as (u & v & Ef). rewrite Ef in Nd |- *. apply NoDup_remove_2 in Nd.
    exists (map (fun i => Sub (Open i true (src i))) u), (map (fun i => Sub (Open i true (src i))) v ++ Do t :: d), []. split; [rewrite map_app; cbn [map]; rewrite <- !app_assoc, app_nil_r; reflexivity|]. split; [|split; [|now left]].
    + apply Forall_map, Forall_forall. intros j J Q. cbn in Q. subst j. apply Nd, in_or_app. now left.
    + apply Forall_app. split; [|constructor; [exact I|exact Ws]]. apply Forall_map, Forall_forall. intros j J Q. cbn in Q. subst j. apply Nd, in_or_app. now right.
  - cbn [existsb] in E. rewrite P in E. cbn [orb] in E. assert (F : ~ In i (fresh_ seen t)) by (intros F; apply fresh_in in F as [F _]; apply puts_targets in F; congruence).
    destruct (IH E (fresh_ seen t ++ seen)) as (a & b & c & Ed & A & B); [intros J; apply in_app_or in J as [J|J]; tauto|]. exists (map (fun i => Sub (Open i true (src i))) (fresh_ seen t) ++ Do t :: a), b, c. split; [rewrite Ed, <- app_assoc; reflexivity|]. split; [|exact B].
    apply Forall_app. split; [|constructor; [exact P|exact A]]. apply Forall_map, Forall_forall. intros j J Q. cbn in Q. subst j. exact (F J).
Qed.
End Wrap.
Definition from_of (s : desk) (i : nat) : option (nat * nat) := match find (fun x => match x with ERelay j _ => j =? i | _ => false end) (k_t s) with Some (ERelay _ n) => Some (0, n) | _ => None end.
Theorem first_has jobs e h : Walk jobs (fst e) (snd e) -> TRJointHcc.Realizes jobs e h -> exists d, base d = h /\ RealizesD jobs e d.
Proof.
  intros W H. exists (wrap (from_of (snd e)) [] h). pose proof (base_wrap (from_of (snd e)) h []) as B. split; [exact B|]. split; [now rewrite B|]. destruct H as (r & Jn). pose proof (actual_account _ _ (jn_actual _ _ _ _ _ Jn)) as Q. pose proof (jn_follows _ _ _ _ _ Jn) as F.
  assert (Em : forall i, existsb (puts i) h = true <-> g_said (x_core (k_x (snd e))) i <> []) by (intros i; rewrite <- (account_emits _ _ _ Q); destruct F as (_ & _ & _ & Em); apply Em).
  intros i. split.
  - intros E. apply wrap_idle. apply not_true_is_false. intros P. apply Em in P. contradiction.
  - intros N. exists (from_of (snd e) i). split; [apply wrap_along; [now apply Em|intros []]|]. unfold from_of. split.
    + intros c n E. destruct (find _ _) as [x|] eqn:Fd; [|discriminate E]. apply find_some in Fd as [I T]. destruct x; try discriminate T. apply Nat.eqb_eq in T as ->. injection E as <- <-. auto.
    + intros n I. destruct (find _ _) as [x|] eqn:Fd; [|pose proof (find_none _ _ Fd _ I) as T; cbn in T; rewrite Nat.eqb_refl in T; discriminate T]. apply find_some in Fd as [I' T]. destruct x; try discriminate T. apply Nat.eqb_eq in T as ->.
      pose proof (relay_settles _ _ _ _ _ _ W F I) as E1. pose proof (relay_settles _ _ _ _ _ _ W F I') as E2. rewrite E1 in E2. injection E2 as ->. reflexivity.
Qed.
Theorem first_desync2 jobs f : forall e, FDom jobs e -> Shows_ e f -> (UFinalI.FConf f <-> ~ Some_ (RealizesD jobs) Core2 e).
Proof.
  intros e D S. pose proof (proj1 (proj1 D)) as W. rewrite (conflicts_desync _ _ _ D S). split.
  - intros N (d & Hd & C). apply N. exists (base d). split; [exact (proj1 Hd)|]. apply (run_sync _ _ _ W (proj1 Hd)). now apply (first_core2 _ _ W _ Hd).
  - intros N (h & H & Y). apply N. destruct (first_has _ _ _ W H) as (d & _ & Hd). exists d. split; [exact Hd|]. apply (first_core2 _ _ W _ Hd). now apply (run_sync _ _ _ W H).
Qed.

(** ** The domain in which the gateway makes its answers *)
Section Second.
Variables (jobs : list request) (site : request -> response) (able : request -> response -> op -> response -> Prop).
Hypothesis P : Proper jobs site.
Local Abbreviation Realizes := (TRMake.Realizes jobs site able).
(** Whether what the gateway writes is a final response. *)
Definition last_ (g : give) : bool := negb (rsp_status (gv_out g) <? 200).
Definition items_of (e : ex) (m : mv) : tale := match m with
  | MGive g => [Sub (Open (gv_to g) (last_ g) (Some (0, gv_from g))); Do (turn_of jobs site e m); Sub (Close (gv_to g))]
  | _ => [Do (turn_of jobs site e m)] end.
Inductive RealizesM : ex -> tale -> Prop :=
| Rm_start : RealizesM x_start []
| Rm_more e d m e' : RealizesM e d -> TRMake.Step jobs site able e m e' -> RealizesM e' (d ++ items_of e m).
Lemma items_base e m : base (items_of e m) = [turn_of jobs site e m].
Proof. destruct m; reflexivity. Qed.
Theorem made_base e d : RealizesM e d -> Realizes e (base d).
Proof. induction 1 as [|e d m e' _ IH St]; [constructor|]. rewrite base_app, items_base. econstructor; [exact IH|exact St]. Qed.
Theorem made_has e h : Realizes e h -> exists d, base d = h /\ RealizesM e d.
Proof. induction 1 as [|e h m e' _ (d & <- & D) St]; [exists []; split; constructor|]. exists (d ++ items_of e m). split; [now rewrite base_app, items_base|econstructor; [exact D|exact St]]. Qed.
Lemma made_opens e d : RealizesM e d -> forall i l c k, In (Sub (Open i l (Some (c, k)))) d <-> exists g, In g (x_given e) /\ i = gv_to g /\ l = last_ g /\ c = 0 /\ k = gv_from g.
Proof.
  induction 1 as [|e d m e' _ IH St]; intros i l c k; [split; [intros []|intros (g & [] & _)]|]. rewrite in_app_iff, IH. destruct St; cbn [items_of x_given In]; try (split; [intros [Z|[Z|[]]]; [exact Z|discriminate Z]|auto]). split.
  - intros [(g0 & I & Z)|[Z|[Z|[Z|[]]]]]; try discriminate Z; [exists g0; split; [apply in_or_app; now left|exact Z]|]. injection Z as <- <- <- <-. exists g. split; [apply in_or_app; right; now left|auto].
  - intros (g0 & I & -> & -> & -> & ->). apply in_app_or in I as [I|[<-|[]]]; [left; exists g0; auto|right; now left].
Qed.
Lemma made_phase e d : RealizesM e d -> forall i, phase_of i d <> None /\ (~ In i (map gv_to (x_given e)) -> phase_of i d = Some Ready).
Proof.
  induction 1 as [|e d m e' _ IH St]; intros i; [split; [discriminate|reflexivity]|]. destruct (IH i) as [I1 I2]. rewrite phase_app. destruct St as [e i0 L N|e L|e L|e g T N L Ab]; cbn [items_of x_given].
  1-3: destruct (phase_of i d) as [p|]; [|now destruct I1]; (split; [cbn; discriminate|intros X; cbn; exact (I2 X)]).
  cbn [fold_left turn_of]. destruct (Nat.eq_dec (gv_to g) i) as [<-|D].
  - rewrite (I2 N). cbn [next sub_to]. rewrite Nat.eqb_refl. cbn [moves next puts tn_acts existsb]. rewrite Nat.eqb_refl. cbn [orb next sub_to]. rewrite Nat.eqb_refl. cbn [moves]. split; [discriminate|]. intros X. destruct X. rewrite map_app. apply in_or_app. right. now left.
  - destruct (phase_of i d) as [p|]; [|now destruct I1]. cbn [next sub_to]. rewrite (proj2 (Nat.eqb_neq _ _) D). cbn [next puts tn_acts existsb]. rewrite (proj2 (Nat.eqb_neq _ _) D). cbn [orb next sub_to]. rewrite (proj2 (Nat.eqb_neq _ _) D). split; [discriminate|]. intros X. apply I2. intros Y. apply X. rewrite map_app. apply in_or_app. now left.
Qed.
Theorem made_core2 e d : RealizesM e d -> (Core2 d <-> forall g, In g (x_given e) -> matched e g).
Proof.
  intros M. pose proof (made_base _ _ M) as R. destruct (realizes_acts _ _ _ P _ _ R) as (s & A & K). pose proof (actual_account _ _ A) as Q. assert (Rl : Real (base d)) by (now exists s). split.
  - intros C. exact (proj1 (link_is _ _ _ P _ _ R) (c2_link _ C)).
  - intros G. pose proof (proj2 (attribution_is _ _ _ P _ _ R) G) as J. pose proof (always_bound _ _ _ P _ _ R) as B. constructor.
    + exact B.
    + now apply judged_delivered.
    + now apply (link_is _ _ _ P _ _ R).
    + intros i. exact (proj1 (made_phase _ _ M i)).
    + exists s. split; [exact Q|]. intros i l c k I. apply (made_opens _ _ M) in I as (g & Ig & -> & -> & -> & ->). pose proof (sh_from _ _ _ _ (shape_of _ _ _ _ _ R) _ Ig) as Lt.
      eexists. rewrite (says_reads _ _ _ _ _ R), nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact Lt). rewrite seq_nth by exact Lt. split; [reflexivity|]. cbn [rd_owner rd_final Nat.add]. split; [|reflexivity]. rewrite (ids_sent _ _ _ _ K). exact (G _ Ig).
    + intros c. exact (never_switched _ _ _ _ _ c R).
    + apply hop_linked_right; [exact Rl|exact B|exact J|exact (make_hop _ _ _ P _ _ R)].
    + exact (always_grounded _ _ _ P _ _ R).
Qed.
Theorem made_determined : Determined RealizesM Core2.
Proof. intros e d d' D D'. now rewrite (made_core2 _ _ D), (made_core2 _ _ D'). Qed.
(** Against the old core: the difference is the kind alone. *)
Theorem made_old e d : RealizesM e d -> (Core (base d) <-> Core2 d /\ forall g, In g (x_given e) -> SameKind (done_conv jobs site e g)).
Proof.
  intros M. pose proof (made_base _ _ M) as R. rewrite (make_core _ _ _ P _ _ R), (make_two _ _ _ P _ _ R), (sync_is _ _ _ P _ _ R), (made_core2 _ _ M). split; [intros H; split; intros g I; apply (H _ I)|intros [H1 H2] g I; auto].
Qed.
End Second.

(** ** The systems in which boundaries go wrong (SD2-19) *)
(** Nobody is given anything there, and the two cores are one. *)
Theorem silent_core2 h s : Actual h s -> st_out s = [] -> convs h = [] -> (Core2 (told h) <-> Core h).
Proof.
  intros A O C. pose proof (actual_account _ _ A) as Q. assert (N : forall i, existsb (puts i) h = false).
  { intros i. apply not_true_is_false. intros E. apply (account_emits _ _ _ Q) in E as (z & I). rewrite O in I. destruct I. }
  assert (No : forall i src l, ~ In (Sub (Open i l src)) (told h)) by (intros i src l I; apply in_map_iff in I as (t & E & _); discriminate E). split.
  - intros C2. rewrite <- (base_told h). apply core2_core; [exact C2| |]; rewrite base_told.
    + intros (e1 & e2 & e3 & i & c & x & n & x' & n' & E & _). pose proof (N i) as Z. rewrite <- puts_deeds, E, existsb_app in Z. cbn [existsb putsa] in Z. rewrite Nat.eqb_refl, orb_true_r in Z. discriminate Z.
    + intros v I. apply committed_in in I. rewrite C in I. destruct I.
  - intros Co. apply core_core2; [now rewrite base_told| |].
    + intros i. unfold phase_of. rewrite idle_on; [discriminate|]. apply Forall_map, Forall_forall. intros t I. cbn. apply not_true_is_false. intros E. assert (X : existsb (puts i) h = true) by (apply existsb_exists; eauto). rewrite N in X. discriminate X.
    + exists s. rewrite base_told. split; [exact Q|]. intros i l c k I. destruct (No _ _ _ I).
Qed.
Corollary cut_core2 job txt cut rsp rtx (Txt : forall i, txt i <> []) (Cut : forall j, 0 < cut j) (Rl : forall j, 0 < TRCut.rlen rtx j)
  (Rs : forall j rest, Resp rlenient false (req_method (job j)) (rtx j ++ rest) (rsp j) rest CKeep) (Fin : forall j, HFAssoc.is_final (job j) (rsp j) = true) (Op : forall j, HFClientRead.says_close (req_fields (job j)) = false) e h :
  TRCut.Realizes job txt cut rsp rtx e h -> (Core2 (told h) <-> forall j, j < TRCut.x_took e -> cut j = TRCut.size txt j).
Proof.
  intros R. destruct (TRCut.follow _ _ _ _ _ Txt Cut Rl _ _ R) as (s & I). rewrite (silent_core2 h s (TRCut.in_real _ _ _ _ _ _ I) (TRCut.in_out _ _ _ _ _ _ I) (TRCut.in_convs _ _ _ _ _ _ I)). exact (TRCut.core_cut _ _ _ _ _ Txt Cut Rl Rs Fin Op _ _ R).
Qed.
Corollary end_core2 q qtx txt (Qtx : qtx <> []) (Txt : txt <> []) rule e h :
  TRCutEnd.Realizes q qtx txt rule e h -> (~ Core2 (told h) <-> exists k c z, TRCutEnd.x_said e = Some (k, c, z) /\ ~ TRCutEnd.Whole q txt k c z).
Proof.
  intros R. destruct (TRCutEnd.follow _ _ _ Qtx Txt _ _ _ R) as (s & I). rewrite (silent_core2 h s (TRCutEnd.in_real _ _ _ _ _ _ I) (TRCutEnd.in_out _ _ _ _ _ _ I) (TRCutEnd.in_convs _ _ _ _ _ _ I)). exact (TRCutEnd.core_end _ _ _ Qtx Txt _ _ _ R).
Qed.
