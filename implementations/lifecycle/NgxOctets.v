(** * IV845 to IV849: where on the connection the octets are that nginx took,
      dropped, handed on, or left

    [NgxFate] records the octets of a body by their places in the buffer of
    the request object, and those of the lingering close by their places on
    the connection.  [base] is the distance between the two for one request
    object: [base + q] is the place on the connection, counted in octets that
    [recv] gave.

    - [lost_tiles] (IV845): the reads of the lingering close lie one behind
      the other, from the end of what was read for the requests
      ([length (j_got j)]) up to [read_to].  A connection for which this began
      reads for no request any more ([ling_stays]).  Both hold with and
      without IV-O419;
    - [took_where], [took_once] (IV846): an octet that was taken for a request
      lies in the body of that request.  No place of the connection was taken
      twice: not for two requests, and not by the two calls;
    - [apart] (IV846): no place was taken for a request and also dropped by
      the lingering close;
    - [handed_rest] (IV848): the next request object begins with the octets of
      the buffer that lie behind the body of the one before, all of them, and
      at the place of the connection where that body ends.

    [Xrun true] has IV-O419 as its premise and is used for what is said of a
    body.  IV-O420b is used where a connection goes on: the run has no step to
    another request after a terminal [recv].  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxLate HapToNgx.
From IVLife Require Import NgxRespGen NgxRespText CloseRules NgxClose NgxJoint NgxInterim RespEvents NgxPartial NgxLateRun NgxLateNext NgxEarly NgxFate NgxEarlyNext NgxPlace.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The reads of the lingering close *)
Fixpoint LTile (a : Z) (l : list (Z * Z)) (z : Z) : Prop := match l with [] => a = z | (p, q) :: l' => p = a /\ (p < q)%Z /\ LTile q l' z end.
Lemma ltile_snoc l : forall a z q, LTile a l z -> (z < q)%Z -> LTile a (l ++ [(z, q)]) q.
Proof. induction l as [|(p, p') l IH]; intros a z q T L; cbn in *; [subst; auto|]. destruct T as (-> & Lt & T). auto. Qed.
Lemma ltile_le l : forall a z, LTile a l z -> (a <= z)%Z.
Proof. induction l as [|(p, p') l IH]; intros a z T; cbn in *; [lia|]. destruct T as (-> & Lt & T). apply IH in T. lia. Qed.
Lemma ltile_in l : forall a z p q, LTile a l z -> In (p, q) l -> (a <= p < q /\ q <= z)%Z.
Proof.
  induction l as [|(p0, q0) l IH]; intros a z p q T I; [destruct I|]. cbn in T. destruct T as (-> & Lt & T). destruct I as [I|I]; [injection I as <- <-; pose proof (ltile_le _ _ _ T); lia|]. specialize (IH _ _ _ _ T I). lia.
Qed.
(** Each place of them is in one read. *)
Lemma ltile_at l : forall a z q, LTile a l z -> (a <= q < z)%Z -> exists p p', In (p, p') l /\ (p <= q < p')%Z.
Proof.
  induction l as [|(p, p') l IH]; intros a z q T L; cbn in *; [lia|]. destruct T as (-> & Lt & T). destruct (Z.lt_ge_cases q p') as [Q|Q]; [exists a, p'; split; [auto|lia]|].
  destruct (IH p' z q T ltac:(lia)) as (b & b' & I & B). eauto.
Qed.
Lemma losts_app f g : losts (f ++ g) = losts f ++ losts g. Proof. apply flat_map_app. Qed.
Lemma losts_came a b : losts (came a b) = []. Proof. unfold came. destruct (_ <? _)%Z; reflexivity. Qed.
Lemma losts_took n h a b : losts (took n h a b) = []. Proof. unfold took. destruct (_ <? _)%Z; reflexivity. Qed.
Lemma lost_is f : lost f = fold_right (fun p z => (snd p - fst p + z)%Z) 0%Z (losts f). Proof. reflexivity. Qed.
Lemma lost_nil f : losts f = [] -> lost f = 0%Z. Proof. intros E. rewrite lost_is, E. reflexivity. Qed.
Lemma lost_snoc f a b : lost (f ++ [FLost a b]) = (lost f + (b - a))%Z.
Proof. rewrite !lost_is, losts_app. induction (losts f) as [|p l IH]; cbn [app fold_right]; [cbn; lia|]. rewrite IH. lia. Qed.
Definition Lost (F : list fev) (p : Z) : Prop := exists a b, In (FLost a b) F /\ (a <= p < b)%Z.
Lemma in_losts a b F : In (a, b) (losts F) <-> In (FLost a b) F.
Proof.
  unfold losts. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e; cbn in J; try destruct J as [J|[]]; try contradiction. injection J as -> ->. exact I.
  - intros I. exists (FLost a b). split; [exact I|left; reflexivity].
Qed.

Section OF.
Variables (C : Q.conf) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop) (duty : bool).
Local Abbreviation One := (i1 C V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xstep := (xstep C V Call Disp PCall KR IR BR CR K0 Expects duty).
Local Abbreviation Xrun := (xrun C V Call Disp PCall KR IR BR CR K0 Expects duty).
Lemma still_got j j' : still j j' -> j_got j' = j_got j. Proof. intros (o & o' & _ & _ & _ & _ & _ & _ & _ & G & _). exact G. Qed.
Lemma one_over_got i E i' E' : One i E i' E' -> j_over (i_j i') = true -> j_got (i_j i') = j_got (i_j i).
Proof. intros S O. destruct S as [j j' t w x E S _|]; cbn [i_j] in *; [|reflexivity]. destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_over j_got] in *; try discriminate O; reflexivity. Qed.
Definition LInv (x : xst) : Prop := (k_ling (x_k x) = false -> losts (x_f x) = []) /\ LTile (Z.of_nat (length (j_got (x_j x)))) (losts (x_f x)) (read_to x).
Theorem lost_tiles x : Xrun x -> LInv x.
Proof.
  assert (N : forall y, losts (x_f y) = [] -> LInv y) by (intros y E; split; [auto|]; unfold read_to; rewrite E, (lost_nil _ E); cbn; lia).
  assert (M : forall y y', k_ling (x_k y) = false -> LInv y -> losts (x_f y') = losts (x_f y) -> LInv y') by (intros y y' K (A & _) E; apply N; rewrite E; auto).
  assert (Q : forall y y', k_ling (x_k y') = k_ling (x_k y) -> LInv y -> losts (x_f y') = losts (x_f y) -> j_got (x_j y') = j_got (x_j y) -> LInv y').
  { intros y y' K (A & T) E G. split; [rewrite K, E; exact A|]. unfold read_to in *. rewrite !lost_is, E, G in *. exact T. }
  induction 1 as [|x x' R I S]; [apply N; reflexivity|]. destruct S.
  - refine (M _ _ _ I _); reflexivity.
  - refine (M _ _ _ I _); reflexivity.
  - refine (Q _ _ _ I _ _); reflexivity.
  - refine (Q _ _ _ I _ _); [reflexivity|reflexivity|exact (still_got _ _ H1)].
  - refine (M _ _ _ I _); [exact (proj2 (proj1 H3))|]. cbn [x_f]. rewrite !losts_app, losts_came, losts_took, !app_nil_r. reflexivity.
  - refine (M _ _ _ I _); [exact (proj2 (proj1 H4))|reflexivity].
  - refine (Q _ _ _ I _ _); reflexivity.
  - refine (Q _ _ _ I _ _); reflexivity.
  - refine (Q _ _ _ I _ _); reflexivity.
  - refine (Q _ _ _ I _ _); [|reflexivity|reflexivity]. cbn [x_k]. unfold final. destruct (_ =? _); reflexivity.
  - refine (Q _ _ _ I _ _); [|reflexivity|reflexivity]. cbn [x_k]. unfold final. destruct (_ =? _); reflexivity.
  - refine (M _ _ _ I _); [exact H6|]. cbn [x_f]. rewrite losts_app, app_nil_r. reflexivity.
  - refine (M _ _ _ I _); [exact H3|]. cbn [x_f]. rewrite losts_app, app_nil_r. reflexivity.
  - destruct I as (_ & T). split; [discriminate|exact T].
  - destruct I as (A & T). split; [cbn [x_k]; congruence|]. unfold read_to in *. cbn [x_f x_j x_i] in *. rewrite losts_app, lost_snoc. cbn [losts flat_map app]. change (j_got (x_j (X i E k (f ++ [FLost a b])))) with (j_got (i_j i)). change (j_got (x_j (X i E k f))) with (j_got (i_j i)) in *. replace (_ + (lost f + (b - a)))%Z with b by lia. rewrite H1 in *. exact (ltile_snoc _ _ _ _ T H0).
  - refine (Q _ _ _ I _ _); [reflexivity| |exact (one_over_got _ _ _ _ H H0)]. cbn [x_f]. rewrite losts_app, app_nil_r. reflexivity.
Qed.
(** What the lingering close read lies behind all that was read for the
    requests, and it is the whole of what lies between. *)
Corollary lost_where x p : Xrun x -> (Lost (x_f x) p <-> (Z.of_nat (length (j_got (x_j x))) <= p < read_to x)%Z).
Proof.
  intros R. destruct (lost_tiles x R) as (_ & T). split.
  - intros (a & b & I & B). apply in_losts in I. pose proof (ltile_in _ _ _ _ _ T I). lia.
  - intros B. destruct (ltile_at _ _ _ _ T B) as (a & b & I & B'). exists a, b. split; [apply in_losts; exact I|exact B'].
Qed.
(** Once the lingering close has begun, nothing is read or taken for a
    request, and the connection does not go on to another one. *)
Theorem ling_stays x x' : Xstep x x' -> k_ling (x_k x) = true -> k_ling (x_k x') = true /\ j_got (x_j x') = j_got (x_j x) /\ (forall n, tooks n (x_f x') = tooks n (x_f x)) /\ ((exists n, In (FKept n) (x_f x')) -> exists n, In (FKept n) (x_f x)).
Proof.
  intros S L. destruct S; unfold x_j in *; cbn [x_i x_k x_f] in *; try discriminate L.
  - auto. - split; [exact L|]. split; [exact (still_got _ _ H1)|auto]. - destruct H3 as ((_ & Q) & _). congruence. - destruct H4 as ((_ & Q) & _). congruence.
  - auto. - auto. - auto. - split; [unfold final; destruct (_ =? _); exact L|auto]. - split; [unfold final; destruct (_ =? _); exact L|auto].
  - congruence. - congruence. - auto.
  - split; [exact L|]. split; [reflexivity|]. split; [intros n; rewrite tooks_app; apply app_nil_r|]. intros (n & I). apply in_app_or in I as [I|[I|[]]]; [eauto|discriminate I].
  - split; [exact L|]. split; [exact (one_over_got _ _ _ _ H H0)|]. split; [intros n; rewrite tooks_app; apply app_nil_r|]. intros (n & I). apply in_app_or in I as [I|[I|[]]]; [eauto|discriminate I].
Qed.
End OF.

Section PLACES.
Variables (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (K0 : list Z) (Expects : cst -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Local Abbreviation Klog := (klog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Elog := (elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects).
Local Abbreviation Xrun := (xrun Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects true).
Local Abbreviation Star := (CStar Q.conf_default V Call Disp PCall KR).
Local Abbreviation blen := PL.blen.

(** ** From a place in the buffer of a request to one on the connection *)
Definition base (tb : list Z) (s : cst) : Z := (Z.of_nat (length tb) - Z.of_nat (length K0) - Z.of_nat (length (got (c_ph s))))%Z.
(** Request number [n], its header section at its end in [s0]. *)
Definition opened (j : jst) (n : nat) (s : cst) (tb : list Z) (s0 : cst) : Prop :=
  (exists l, nth_error (j_lives j) n = Some l /\ l_beg l = s /\ l_tb l = tb /\ l_at l = s0) \/
  (n = length (j_lives j) /\ exists o, j_cur j = Some o /\ o_left o = true /\ o_hand o = true /\ o_beg o = s /\ o_tb o = tb /\ o_at o = Some s0).
Lemma opened_begun j n s tb s0 : opened j n s tb s0 -> begun j n s tb.
Proof. intros [(l & E & A & B & _)|(E & o & A & B & _ & D & F & _)]; [left; eauto|right; eauto 8]. Qed.
Lemma begun_one j n s tb s' tb' : begun j n s tb -> begun j n s' tb' -> s = s' /\ tb = tb'.
Proof.
  intros [(l & E & A & B)|(E & o & A & _ & B & D)] [(l' & E' & A' & B')|(E' & o' & A' & _ & B' & D')]; try (apply nth_lt in E || apply nth_lt in E'; lia); split; congruence.
Qed.
(** The header section ends behind what the request began on. *)
Lemma past_head K R0 q s0 : Q.Fresh q -> Star (start_in K R0 q) s0 -> (exists h k, c_ph s0 = PClose h k) -> (Z.of_nat (length K) <= stands s0)%Z.
Proof.
  intros Fq St (h & k & Ph). destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ph in Pr. destruct (c_ph t) as [| | | |h' k'| | |] eqn:Et; cbn [prel] in Pr; try contradiction Pr.
  destruct Pr as (j & (_ & _ & D & _ & Ej) & -> & _). pose proof (at_star _ _ _ _ _ _ _ _ St' (at_start _ _ _ _ _ _ R0 q Fq)) as At. unfold IVNgxCallerRun.At in At. rewrite Et in At. destruct (headed_in _ _ _ _ _ _ _ _ _ (proj1 At)) as (_ & Ek).
  unfold stands. rewrite Ph. unfold PL.blen in *. lia.
Qed.
(** The two states kept of each request: where it began, and the end of its
    header section. *)
Definition Past (b s : cst) : Prop := Star b s /\ exists h k, c_ph s = PClose h k.
Definition HeadsOk (j : jst) : Prop := (forall n l, nth_error (j_lives j) n = Some l -> Past (l_beg l) (l_at l)) /\
  (forall o, j_cur j = Some o -> Star (o_beg o) (o_req o) /\ forall s0, o_at o = Some s0 -> Past (o_beg o) s0).
Lemma heads i E : Elog i E -> HeadsOk (i_j i).
Proof.
  induction 1 as [|j j' t w x E R (I1 & I2) S W|j w o E R IH Eo Ov Oh Os Ex]; [split; [intros [|n] l Q; discriminate Q|discriminate]| |exact IH]. cbn [i_j] in *.
  assert (Lv : forall b s0 s tb te, Past b s0 -> forall n l, nth_error (j_lives j ++ [Life b s0 s tb te]) n = Some l -> Past (l_beg l) (l_at l)) by (intros b s0 s tb te P n l Q; apply nth_snoc in Q as [Q|(_ & ->)]; [exact (I1 n l Q)|exact P]).
  destruct S as [j j' [j1 j2 S|]|]; [destruct S|..]; cbn [j_lives j_cur] in *; try (destruct (I2 _ eq_refl) as (J1 & J2)); cbn [o_beg o_req o_at] in *;
    (split; [first [exact I1|apply Lv; apply J2; reflexivity]|]); intros o' Eo; try discriminate Eo; try (injection Eo as <-); cbn [o_beg o_req o_at] in *; try (exact (I2 _ Eo)); try (split; [exact J1|exact J2]).
  - split; [constructor|discriminate].
  - split; [refine (cstar_trans _ _ _ _ _ _ _ _ _ J1 (CS1 _ _ _ _ _ _ _ _ _ _ (CS0 _ _ _ _ _ _ _))); eassumption|exact J2].
  - split; [refine (cstar_trans _ _ _ _ _ _ _ _ _ J1 (CS1 _ _ _ _ _ _ _ _ _ _ (CS0 _ _ _ _ _ _ _))); apply SClose; assumption|]. intros s1 Q. injection Q as <-. split; [exact J1|]. do 2 eexists. reflexivity.
Qed.
Lemma opened_at i E n s tb s0 : Elog i E -> opened (i_j i) n s tb s0 -> exists K R0 q, s = start_in K R0 q /\ Q.Fresh q /\ (Z.of_nat (length K) <= stands s0)%Z.
Proof.
  intros R Op. destruct (heads i E R) as (H1 & H2). assert (P : Past s s0).
  { destruct Op as [(l & El & <- & <- & <-)|(_ & o & Eo & _ & _ & <- & <- & Ea)]; [exact (H1 _ _ El)|exact (proj2 (H2 o Eo) _ Ea)]. }
  assert (F : exists K R0 q, s = start_in K R0 q /\ Q.Fresh q).
  { destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & _ & Cu).
    assert (Bn : begun (i_j i') n s tb) by (refine (begun_same _ _ _ _ _ Ls _ (opened_begun _ _ _ _ _ Op)); intros o Eo; rewrite Eo in Cu; destruct Cu as (o' & A1 & _ & A2 & _ & A3 & A4 & _); exists o'; auto).
    destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). apply (same_begun _ _ _ _ _ Sm) in Bn. pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & Iv).
    destruct Bn as [(l & El & <- & <-)|(_ & o & Eo & Lo & <- & <-)]; [exact (follows_form IR K0 IRm _ _ _ (proj2 (chain_nth V Call Disp PCall KR IR K0 _ Ch n l El)))|]. rewrite Eo in Iv. exact (follows_form IR K0 IRm _ _ _ (ob_open _ _ _ _ _ _ _ _ _ _ _ _ Iv Lo)). }
  destruct F as (K & R0 & q & -> & Fq). exists K, R0, q. split; [reflexivity|]. split; [exact Fq|]. exact (past_head _ _ _ _ Fq (proj1 P) (proj2 P)).
Qed.
(** The end of a finished request is within what was read. *)
Lemma life_end i E n l : Elog i E -> nth_error (j_lives (i_j i)) n = Some l -> (base (l_tb l) (l_beg l) + stands (l_end l) <= Z.of_nat (length (j_got (i_j i))))%Z.
Proof.
  intros R El. destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & _). rewrite <- Ls in El. rewrite <- Gt.
  destruct (life_facts V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' n l L El) as (St & (W & pos & out & Ac) & d & d2 & G & Te & Eg).
  destruct (begun_facts V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i' E' n _ _ L (begun_life _ _ _ El)) as (_ & _).
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (Ch & _). pose proof (two_at _ _ _ (sm_lives _ _ Sm) n) as T. rewrite El in T. destruct (nth_error (j_lives j) n) as [l1|] eqn:El1; [|destruct T]. destruct T as (T1 & _).
  destruct (follows_form IR K0 IRm _ _ _ (proj2 (chain_nth V Call Disp PCall KR IR K0 _ Ch n l1 El1))) as (K & R0 & q & Eb & Fq). rewrite T1 in Eb. rewrite Eb in St. destruct (entry_refines K _ _ _ _ _ _ _ _ _ Fq St) as (t & St' & Rl). pose proof (sr_ph _ _ _ Rl) as Pr. rewrite Ac in Pr.
  destruct (c_ph t) as [| | | | | | |et] eqn:Et; cbn [prel] in Pr; try contradiction Pr. destruct et as [| | | | | | |W' pos' out'|]; try discriminate Pr. injection Pr as E1 E2 E3.
  destruct (accept_parts Q.conf_default V Call Disp PCall KR W' t _ _ _ ltac:(exists R0, q; split; [exact Fq|]; split; [exact St'|]; exists []; rewrite Et, app_nil_r; reflexivity) Et) as (hd & bd & lat & z & E7 & _ & _ & Pp & Lp & _).
  assert (Bp : (stands (l_end l) <= Z.of_nat (length (got (c_ph (l_end l)))))%Z).
  { unfold stands. rewrite Ac. cbn [got]. apply (f_equal (@length Z)) in E7. rewrite E1, E2. rewrite !length_app in *. unfold PL.blen in *. rewrite ?length_app in *. lia. }
  unfold base. apply (f_equal (@length Z)) in G, Te, Eg. rewrite !length_app in *. lia.
Qed.
(** So is the reader of the request at hand. *)
Lemma open_end i E o : Elog i E -> j_cur (i_j i) = Some o -> o_left o = true -> by_length (o_req o) -> (base (o_tb o) (o_beg o) + stands (o_req o) <= Z.of_nat (length (j_got (i_j i))))%Z.
Proof.
  intros R Eo Lo By. pose proof (taken_arrived V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf i E o R Eo Lo By) as Ta.
  destruct (with_klog V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i E R) as (i' & E' & L & Ls & Gt & Cu). rewrite Eo in Cu. destruct Cu as (o' & Eo' & Er & El & _ & Eb & Et & _). rewrite <- Gt, <- Er, <- Eb, <- Et in *.
  destruct (run_beside V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf i' E' L) as (j & Rj & Sm). pose proof (inv _ _ _ _ _ _ _ _ _ _ Rj) as (_ & Iv). rewrite (sm_cur _ _ Sm), Eo' in Iv. destruct (ob_read _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (d & G & Rd). rewrite (sm_got _ _ Sm) in Rd.
  unfold base. apply (f_equal (@length Z)) in G, Rd. rewrite !length_app in *. lia.
Qed.

(** ** What the next request is given (IV848) *)
Theorem handed_rest x n l s tb : Xrun x -> nth_error (j_lives (x_j x)) n = Some l -> begun (x_j x) (S n) s tb ->
  exists K R1 q, s = start_in K R1 q /\ Q.Fresh q /\ R1 = skipn (Z.to_nat (body_end (l_at l))) (got (c_ph (l_end l))) /\ (base tb s + Z.of_nat (length K) = base (l_tb l) (l_beg l) + body_end (l_at l))%Z.
Proof.
  intros R El Bn. pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ _ R) as L. destruct (sp_past _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) n l El) as (h & _ & Ee).
  destruct (early_exchange V Call Disp PCall KR IR BR CR K0 Expects IRm BRm BRi CRm Xf _ _ n l s tb L El Bn) as (K & R0 & q & D & M & K' & R1 & q' & out & t & Eb & _ & Te & Et & Pe & Es & Fq' & Ex & _).
  rewrite <- Ee. unfold stands. rewrite Pe. cbn [got]. exists K', R1, q'. split; [exact Es|]. split; [exact Fq'|]. split.
  - rewrite Ex, app_assoc. unfold PL.blen. rewrite Nat2Z.id, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - unfold base. rewrite Es, Eb, Et, Te. cbn [start_in c_ph got CL.c_w]. apply (f_equal (@length Z)) in Ex. unfold PL.blen. rewrite !length_app in *. lia.
Qed.

(** ** No place twice (IV846) *)
Lemma body_starts x n l : Xrun x -> nth_error (j_lives (x_j x)) n = Some l -> (stands (l_at l) <= stands (l_end l))%Z.
Proof. intros R El. destruct (sp_past _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) n l El) as (h & T & _). exact (tile_le _ _ _ _ T). Qed.
Lemma later x n l m s tb s0 : Xrun x -> nth_error (j_lives (x_j x)) n = Some l -> n < m -> opened (x_j x) m s tb s0 -> (base (l_tb l) (l_beg l) + stands (l_end l) <= base tb s + stands s0)%Z.
Proof.
  intros R El Lt. revert s tb s0. induction Lt as [|m Lt IH]; intros s tb s0 Op.
  - destruct (sp_past _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) n l El) as (h & _ & Ee). destruct (handed_rest x n l s tb R El (opened_begun _ _ _ _ _ Op)) as (K & R1 & q & Es & _ & _ & B).
    destruct (opened_at _ _ _ _ _ _ (fields_run _ _ _ _ _ _ _ _ _ _ _ _ R) Op) as (K' & R1' & q' & Es' & _ & Lk). assert (length K' = length K) as Ek by (rewrite Es in Es'; injection Es' as _ Q _ _; unfold PL.blen in Q; lia). lia.
  - destruct (begun_before _ _ _ _ (opened_begun _ _ _ _ _ Op)) as (l' & El'). pose proof (IH _ _ _ (or_introl (ex_intro _ l' (conj El' (conj eq_refl (conj eq_refl eq_refl)))))) as I1. pose proof (body_starts x m l' R El') as I2.
    destruct (sp_past _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) m l' El') as (h & _ & Ee). destruct (handed_rest x m l' s tb R El' (opened_begun _ _ _ _ _ Op)) as (K & R1 & q & Es & _ & _ & B).
    destruct (opened_at _ _ _ _ _ _ (fields_run _ _ _ _ _ _ _ _ _ _ _ _ R) Op) as (K' & R1' & q' & Es' & _ & Lk). assert (length K' = length K) as Ek by (rewrite Es in Es'; injection Es' as _ Q _ _; unfold PL.blen in Q; lia). lia.
Qed.
(** The octet at place [p] of the connection was taken for request [n]. *)
Definition Took (x : xst) (h : how) (n : nat) (p : Z) : Prop := exists s tb, begun (x_j x) n s tb /\ Went h n (p - base tb s) (x_f x).
(** Up to where the body of the request was taken. *)
Definition reached (j : jst) (n : nat) (z : Z) : Prop := (exists l, nth_error (j_lives j) n = Some l /\ z = stands (l_end l)) \/ (n = length (j_lives j) /\ exists o, j_cur j = Some o /\ o_left o = true /\ z = stands (o_req o)).
Theorem took_where x h n p : Xrun x -> Took x h n p -> exists s tb s0 z, opened (x_j x) n s tb s0 /\ reached (x_j x) n z /\ (base tb s + stands s0 <= p < base tb s + z /\ base tb s + z <= Z.of_nat (length (j_got (x_j x))))%Z.
Proof.
  intros R (s & tb & Bn & W). pose proof (fields_run _ _ _ _ _ _ _ _ _ _ _ _ R) as L. destruct Bn as [(l & El & <- & <-)|(En & o & Eo & Lo & <- & <-)].
  - destruct (fate_past _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x n l R El) as (h0 & Ee & _ & F). destruct (F _ _ W) as (_ & B). exists (l_beg l), (l_tb l), (l_at l), (stands (l_end l)). split; [left; eauto 6|]. split; [left; eauto|]. pose proof (life_end _ _ n l L El). unfold x_j in *. lia.
  - destruct (o_hand o) eqn:Oh.
    + destruct (fate_open _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x o R Eo Oh Lo) as (s0 & Ea & _ & _ & _ & F & _). rewrite <- En in F. destruct (F _ _ W) as (_ & B). destruct (sp_open _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) o Eo Oh Lo) as (_ & _ & By & _).
      exists (o_beg o), (o_tb o), s0, (stands (o_req o)). split; [right; split; [exact En|]; exists o; auto 8|]. split; [right; split; [exact En|]; eauto|]. pose proof (open_end _ _ o L Eo Lo By). unfold x_j in *. lia.
    + destruct W as (a & b & I & _). apply in_tooks in I. rewrite (sp_new _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) n) in I; [destruct I|]. right. split; [exact En|]. unfold working. rewrite Eo, Oh. reflexivity.
Qed.
Lemma took_before x h n p h' m : Xrun x -> Took x h n p -> Took x h' m p -> ~ n < m.
Proof.
  intros R T T' Lt. destruct (took_where x h n p R T) as (s & tb & s0 & z & Op & Re & B & _). destruct (took_where x h' m p R T') as (s' & tb' & s0' & z' & Op' & _ & B' & _).
  assert (Lm : m <= length (j_lives (x_j x))) by (destruct Op' as [(l & E & _)|(E & _)]; [apply nth_lt in E|]; lia). destruct Re as [(l & El & ->)|(E & _)]; [|lia].
  pose proof (later x n l m s' tb' s0' R El Lt Op') as I. destruct (begun_one _ _ _ _ _ _ (begun_life _ _ _ El) (opened_begun _ _ _ _ _ Op)) as (<- & <-). lia.
Qed.
Theorem took_once x h n h' n' p : Xrun x -> Took x h n p -> Took x h' n' p -> n = n' /\ h = h'.
Proof.
  intros R T T'. assert (n = n') as <-. { pose proof (took_before x h n p h' n' R T T'). pose proof (took_before x h' n' p h n R T' T). lia. } split; [reflexivity|].
  destruct T as (s & tb & Bn & W), T' as (s' & tb' & Bn' & W'). destruct (begun_one _ _ _ _ _ _ Bn Bn') as (<- & <-). destruct Bn as [(l & El & _)|(En & o & Eo & Lo & _)].
  - destruct (fate_past _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x n l R El) as (h0 & _ & _ & F). destruct (F _ _ W), (F _ _ W'). congruence.
  - destruct (o_hand o) eqn:Oh.
    + destruct (fate_open _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x o R Eo Oh Lo) as (s0 & _ & _ & _ & _ & F & _). rewrite <- En in F. destruct (F _ _ W), (F _ _ W'). congruence.
    + destruct W as (a & b & I & _). apply in_tooks in I. rewrite (sp_new _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) n) in I; [destruct I|]. right. split; [exact En|]. unfold working. rewrite Eo, Oh. reflexivity.
Qed.
(** Taken for a request, and dropped by the lingering close: not both. *)
Theorem apart x h n p : Xrun x -> Took x h n p -> ~ Lost (x_f x) p.
Proof. intros R T L. destruct (took_where x h n p R T) as (s & tb & s0 & z & _ & _ & B & B'). apply (lost_where _ _ _ _ _ _ _ _ _ _ _ _ x p R) in L. lia. Qed.
(** The octets of the body at hand from the reader on: not taken, for no
    request and by no call. *)
Theorem rest_untaken x o p : Xrun x -> j_cur (x_j x) = Some o -> o_hand o = true -> o_left o = true -> (base (o_tb o) (o_beg o) + stands (o_req o) <= p)%Z -> forall h n, ~ Took x h n p.
Proof.
  intros R Eo Oh Lo Le h n T. destruct (took_where x h n p R T) as (s & tb & s0 & z & Op & Re & B & _). destruct (sp_open _ (spans _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x R) o Eo Oh Lo) as (s1 & Ea & _). 
  destruct (fate_open _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf x o R Eo Oh Lo) as (s2 & Ea2 & Ls & _). rewrite Ea in Ea2. injection Ea2 as <-.
  assert (Oc : opened (x_j x) (length (j_lives (x_j x))) (o_beg o) (o_tb o) s1) by (right; split; [reflexivity|]; exists o; auto 8). destruct Re as [(l & El & ->)|(E & o' & Eo' & _ & ->)].
  - pose proof (later x n l _ _ _ _ R El (nth_lt _ _ _ El) Oc) as I. destruct (begun_one _ _ _ _ _ _ (begun_life _ _ _ El) (opened_begun _ _ _ _ _ Op)) as (<- & <-). lia.
  - rewrite E in Op. rewrite Eo in Eo'. injection Eo' as <-. destruct (begun_one _ _ _ _ _ _ (opened_begun _ _ _ _ _ Oc) (opened_begun _ _ _ _ _ Op)) as (<- & <-). lia.
Qed.
End PLACES.
