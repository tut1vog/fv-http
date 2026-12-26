(** HF-R6. Client boundary on a switching stream. A suffix of the
    complete server wire is indexed by the next waiting request.
    A 1xx keeps this index. A final response advances it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response Server HFContext HFOctets HFReceive
  HFClientRead HFAssoc HFDuplex HFSeq HFClientConn HFServerConn HFConn HFMulti HFSwitch.
Import ListNotations.

Section Wire.
Variable qs : list request.
Variable extra : bytes.
Variable last_i : nat.
Variable last_r : response.

Inductive wire : nat -> bytes -> Prop :=
| transfer q u : nth_error qs last_i = Some q ->
    RspOctets rstrict (req_method q) u last_r CTunnel ->
    is_final q last_r = true -> wire last_i (u ++ extra)
| advance i q u r rest : nth_error qs i = Some q ->
    RspOctets rstrict (req_method q) u r CKeep ->
    is_final q r = true -> wire (S i) rest -> wire i (u ++ rest)
| inform i q u r k rest : nth_error qs i = Some q ->
    RspOctets rstrict (req_method q) u r k ->
    is_final q r = false -> wire i rest -> wire i (u ++ rest).

Lemma prepend i q ws w d rest : nth_error qs i = Some q ->
  Wrote (req_method q) (offers_upgrade q) ws w d CKeep ->
  wire (S i) rest -> wire i (w ++ rest).
Proof.
  intros N W V. remember CKeep as c eqn:E. induction W; subst; try discriminate.
  - eapply advance; [exact N|eassumption|apply final_interim; assumption|exact V].
  - rewrite <- app_assoc. eapply inform; [exact N|eassumption|apply interim_not_final; assumption|auto].
Qed.

Lemma ending_wire q ws w d : nth_error qs last_i = Some q ->
  Wrote (req_method q) (offers_upgrade q) ws w d CTunnel ->
  last ws none_yet = last_r -> wire last_i (w ++ extra).
Proof.
  intros N W. remember CTunnel as c eqn:E. induction W as [r u k U I A| |r u k ws w d c U I X W IH]; subst; try discriminate.
  - cbn. intros ->. apply (transfer q); [exact N|exact U|apply final_interim; assumption].
  - rewrite (last_cons_ne _ _ _ (wrote_nonempty _ _ _ _ _ _ W)), <- app_assoc.
    intros L. eapply inform; [exact N|exact U|exact (interim_not_final q _ I)|auto].
Qed.

Definition matching l := forall i a, nth_error l i = Some a ->
  exists q q', a = Took q' /\ nth_error qs i = Some q /\ req_sim q q'.

Lemma prefix_wire l gs v : Replies l gs v CKeep -> matching l ->
  forall rest, wire (length l) rest -> wire 0 (v ++ rest).
Proof.
  intros R. remember CKeep as c eqn:E. induction R as [|l gs v a g w k P IH W]; subst.
  - auto.
  - intros M rest T.
    destruct (M (length l) a ltac:(rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity))
      as (q & q' & -> & N & Sim).
    rewrite length_app, Nat.add_1_r in T. rewrite <- app_assoc.
    apply IH; [reflexivity| |].
    + intros i x X. apply M. rewrite nth_error_app1; [exact X|apply nth_error_Some; congruence].
    + destruct W as [d W]. rewrite <- (offers_sim _ _ Sim), <- (proj1 Sim) in W.
      exact (prepend _ _ _ _ _ _ N W T).
Qed.

Lemma wire_start l gs v q' ws : Replies (l ++ [Took q']) (gs ++ [ws]) v CTunnel ->
  matching (l ++ [Took q']) -> length l = last_i ->
  last ws none_yet = last_r -> wire 0 (v ++ extra).
Proof.
  intros R M L F. destruct (replies_snoc_inv _ _ _ _ _ _ R) as (u & w & -> & P & [d W]).
  rewrite <- app_assoc. apply (prefix_wire _ _ _ P).
  - intros i a A. apply M. rewrite nth_error_app1; [exact A|apply nth_error_Some; congruence].
  - rewrite L. destruct (M last_i (Took q') ltac:(rewrite <- L, nth_error_app2, Nat.sub_diag by lia; reflexivity))
      as (q & t & J & N & Sim). injection J as <-.
    rewrite <- (offers_sim _ _ Sim), <- (proj1 Sim) in W. eapply ending_wire; eassumption.
Qed.

Lemma wire_refusal i q x b ro e : wire i (x ++ b) -> nth_error qs i = Some q ->
  ~ ClientSays ro e (req_method q) x CRefuse.
Proof.
  intros W N. inversion W; subst;
    match goal with A : nth_error qs _ = Some ?a |- _ =>
      first [rewrite N in A; injection A as <- | idtac] end;
    eapply no_refuse; eassumption || congruence.
Qed.
End Wire.

Lemma tunnel_iff rp eof m x r x' c : Resp rp eof m x r x' c ->
  (c = CTunnel <-> tunnel m (rsp_status r) = true).
Proof.
  intros R. split; [intros ->; exact (tunnel_status _ _ _ _ _ _ R)|].
  inversion R as [y a b st t fs z body tr rest c0 c1 H V B K]; subst.
  apply rsp_kind_reads in B as (_ & _ & T). unfold rsp_kind in T.
  cbn [rsp_status]. intros U. rewrite U in T. rewrite (proj2 T eq_refl) in K. exact K.
Qed.

Lemma classify_read ro e m u r c tail x b r' x' ck :
  RspOctets rstrict m u r c -> u ++ tail = x ++ b ->
  ClientSays ro e m x (CRead r' x' ck) ->
  rsp_sim r r' /\ tail = x' ++ b /\ (ck = CTunnel <-> c = CTunnel).
Proof.
  intros U E R. destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (S & T & _).
  split; [exact S|]. split; [exact T|].
  inversion R as [r0 y c0 H| | | | |]; subst.
  rewrite (tunnel_iff _ _ _ _ _ _ _ H), (tunnel_iff _ _ _ _ _ _ _ (proj2 (U false) [])).
  rewrite (proj1 (proj2 S)). reflexivity.
Qed.

Section Scan.
Variable qs : list request.
Variable extra : bytes.
Variable idx : nat.
Variable final : response.
Local Abbreviation Tape := (wire qs extra idx final).

Lemma one_read i q x b ro e r x' ck : Tape i (x ++ b) -> nth_error qs i = Some q ->
  ClientSays ro e (req_method q) x (CRead r x' ck) ->
  (is_final q r = false -> Tape i (x' ++ b)) /\
  (is_final q r = true ->
    (ck = CTunnel /\ idx = i /\ rsp_sim final r /\ extra = x' ++ b) \/
    (ck <> CTunnel /\ Tape (S i) (x' ++ b))).
Proof.
  intros W N R. inversion W as [p u P U F E|j p u t rest P U F V J E|j p u t k rest P U F V J E]; subst;
    rewrite N in P; injection P as <-;
    match goal with A : _ ++ _ = x ++ b |- _ =>
      destruct (classify_read _ _ _ _ _ _ _ _ _ _ _ _ U A R) as (S & B & K)
    end; rewrite (is_final_sim _ _ _ S) in F.
  - split; [congruence|]. intros _. left. split; [apply K; reflexivity|]. auto.
  - split; [congruence|]. intros _. right. rewrite <- B. split; [intros H; apply K in H; discriminate|exact V].
  - split; [intros _; rewrite <- B; exact V|congruence].
Qed.

Definition scan k b :=
  (reads k -> Tape (c_owner k) (c_in k ++ b)) /\
  (c_mode k = MSwitched -> extra = c_in k ++ b /\
    exists l r, c_got k = l ++ [(idx,r)] /\ rsp_sim final r).

(** An unowned input discard is kept as a separate case, not treated
    as the parsing of an HTTP response. *)
Definition preserves_input k k' :=
  c_wait k = [] -> c_all k = c_all k' -> c_in k' = [] -> c_in k = [].

Lemma scan_step c k k' b : KRun c cfresh k -> KStep c k k' ->
  preserves_input k k' -> Grows (c_sent k) qs ->
  (forall z, c_all k ++ z = c_all k' ++ b -> scan k z) -> scan k' b.
Proof.
  intros R H Safe Grow Old.
  assert (Owner : forall q os, c_wait k = q :: os -> nth_error qs (c_owner k) = Some q).
  { intros q os W. apply (grows_nth _ _ _ _ Grow). apply (skipn_nth _ _ _ os).
    rewrite <- (proj1 (client_waits _ _ R)). exact W. }
  destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv _) R)) as (done & D).
  destruct H as [y E M|e E N|q u cl M L E V Sa Z|v u Rd L|q os r x' ck Rd W C F|
    q os r x' ck Rd W C F|q os st x' Rd W C Sk|n Rd W X Y|M|].
  { destruct (Old (y ++ b) (app_assoc _ _ _)) as [A B].
    unfold scan, reads in *. cbn [c_mode c_in c_got]. rewrite <- app_assoc. exact (conj A B). }
  6: { specialize (Old b ltac:(destruct (interim_up (offers_upgrade q) st); reflexivity)). exfalso. exact (wire_refusal _ _ _ _ _ _ _ _ _ _ (proj1 Old Rd) (Owner _ _ W) C). }
  all: destruct (Old b eq_refl) as [A B].
  - exact (conj A B).
  - unfold scan, reads, c_owner in *. cbn [c_sent c_wait c_mode c_in c_got].
    rewrite !length_app. replace (length (c_sent k) + length [q] - (length (c_wait k) + length [q]))
      with (length (c_sent k) - length (c_wait k)) by lia.
    split; [intros _; exact (A (or_introl M))|destruct (says_close _); discriminate].
  - exact (conj A B).
  - destruct (one_read _ _ _ _ _ _ _ _ _ (A Rd) (Owner _ _ W) C) as [T _].
    split; [intros _; exact (T F)|]. cbn [c_mode]. destruct (says_close _); [discriminate|unfold reads in Rd; intuition congruence].
  - destruct (one_read _ _ _ _ _ _ _ _ _ (A Rd) (Owner _ _ W) C) as [_ T].
    destruct (T F) as [(-> & Eq & S & Z)|[N V]].
    + split; [intros [Hx|Hx]; discriminate|]. intros _. split; [exact Z|]. rewrite Eq. exists (c_got k),r; split; [reflexivity|exact S].
    + destruct ck; [|split; [intros [Hx|Hx]; discriminate|discriminate]|contradiction].
      split.
      * intros _. unfold c_owner in *. cbn [c_sent c_wait c_in]. rewrite D,W,length_app in V |- *.
        cbn [length] in V |- *. replace (length done + S (length os) - length os)
          with (S (length done + S (length os) - S (length os))) by lia. exact V.
      * cbn [c_mode]. unfold after_final. destruct (says_close _); [discriminate|unfold reads in Rd; intuition congruence].
  - specialize (Safe W eq_refl eq_refl). split; [intros _; specialize (A Rd); unfold c_owner in A; rewrite Safe,W in A; exact A|].
    cbn [c_mode]. unfold reads in Rd. intuition congruence.
  - split; [intros _; exact (A (or_introl M))|discriminate].
  - split; [intros [Hx|Hx]; discriminate|discriminate].
Qed.
End Scan.

(** A reading history with no loss of unowned input. K_skip is still
    allowed: a strict sender's response cannot cause CRefuse. *)
Inductive retained c : cconn -> Prop :=
| fresh : retained c cfresh
| next k k' : retained c k -> KStep c k k' -> preserves_input k k' -> retained c k'.

Lemma retained_run c k : retained c k -> KRun c cfresh k.
Proof. induction 1; [constructor|eapply KR_step; eassumption]. Qed.

Theorem scan_history c k qs extra idx r : retained c k -> Grows (c_sent k) qs ->
  forall b, wire qs extra idx r 0 (c_all k ++ b) -> scan qs extra idx r k b.
Proof.
  induction 1 as [|k k' R IH S P]; intros G b W.
  - split; [intros _; exact W|discriminate].
  - pose proof (grows_trans _ _ _ (kstep_grows _ _ _ S) G) as D.
    eapply scan_step; [exact (retained_run _ _ R)|exact S|exact P|exact D|].
    intros z E. apply IH; [exact D|rewrite E; exact W].
Qed.

Lemma match_seq px lim lv x l m z qs v b cu :
  Sequence px lim lv x l m z -> (forall a, In a l -> exists q, a = Took q) ->
  Texts qs v -> length l <= length qs -> x ++ b = v ++ cu -> matching qs l.
Proof.
  intros H A T. revert x l m z b H A.
  induction T as [|q u c qs v U T IH]; intros x l m z b H A Ln E i a N.
  - destruct l; [destruct i; discriminate|cbn in Ln; lia].
  - destruct l as [|a0 l]; [destruct i; discriminate|].
    destruct (A a0 (or_introl eq_refl)) as [q0 ->]. cbn in Ln.
    pose proof (proj2 U (v ++ cu)) as R0. cbv beta in R0.
    rewrite <- app_assoc in E. rewrite <- E in R0.
    inversion H as [ | | x1 q1 r c' l1 m1 z1 Rq G Hs | x1 q1 r c' Rq | | | | | ]; subst.
    + destruct (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b Rq)) as [Er Sim].
      destruct i as [|i]; [injection N as <-; exists q,q0; auto|].
      destruct (IH r l m z b Hs (fun a I => A a (or_intror I)) ltac:(lia) (eq_sym Er) i a N)
        as (q2 & q3 & -> & N2 & X). exists q2,q3. auto.
    + destruct i as [|[|i]]; try discriminate. injection N as <-.
      exists q,q0. split; [reflexivity|]. split; [reflexivity|].
      exact (proj2 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b Rq))).
Qed.

Theorem grun_matching p c d g : GRun p c d gfresh g ->
  (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) ->
  length (s_log (g_s g)) <= length (c_sent (g_k g)) ->
  matching (c_sent (g_k g)) (s_log (g_s g)).
Proof.
  intros R A L. destruct (grun_inv _ _ _ _ R) as ((b & E) & _ & U & _).
  destruct (grun_ends _ _ _ _ _ R) as (K & S & _).
  pose proof (client_texts _ _ K) as T. unfold g_cw in E.
  destruct (list_eq_dec Byte.byte_eq_dec (g_cu g) []) as [X|X].
  - rewrite X, app_nil_r in E.
    eapply (match_seq _ _ _ _ _ _ _ _ _ (b ++ c_left (g_k g)) [] (server_log _ _ S) A T L).
    rewrite app_assoc, <- E, app_nil_r. reflexivity.
  - rewrite (U X),app_nil_r in T. exact (match_seq _ _ _ _ _ _ _ _ _ _ _ (server_log _ _ S) A T L (eq_sym E)).
Qed.

Lemma switching_conn q ws w d k : Wrote (req_method q) (offers_upgrade q) ws w d k ->
  tunnel (req_method q) (rsp_status (last ws none_yet)) = true -> k = CTunnel.
Proof.
  induction 1 as [r u k U I A|r u B|r u k ws w d c U I X W IH].
  - exact (proj2 (tunnel_iff _ _ _ _ _ _ _ (proj2 (U false) []))).
  - destruct B as (minor & st & rs & fs & h & _ & _ & _ & -> & T & _).
    cbn [last rsp_status]. congruence.
  - rewrite (last_cons_ne _ _ _ (wrote_nonempty _ _ _ _ _ _ W)). exact IH.
Qed.

(** The switching group's final answer is the actual last read. Bytes
    beyond its end need not arrive separately from the response. *)
Theorem client_boundary p c d g : GRun p c d gfresh g ->
  SwitchedOn (g_s g) -> s_left (g_s g) = [] ->
  (forall a, In a (s_log (g_s g)) -> exists q, a = Took q) ->
  length (s_log (g_s g)) <= length (c_sent (g_k g)) ->
  retained c (g_k g) -> c_mode (g_k g) = MSwitched ->
  c_all (g_k g) = s_out (g_s g) ++ c_in (g_k g) /\
  Begins (c_in (g_k g)) (g_su g) /\
  exists l r, c_got (g_k g) = l ++ [(length (s_log (g_s g)) - 1,r)] /\
    rsp_sim (last (last (s_said (g_s g)) []) none_yet) r.
Proof.
  intros R (l & q & gs & ws & L & D & G & (_ & T & _) & P) E A N K M.
  destruct (grun_ends _ _ _ _ _ R) as (_ & S & _).
  destruct (server_replies_nopre _ _ S P) as (k & W & _).
  rewrite D,firstn_all,E,app_nil_r,L,G in W.
  destruct (replies_snoc_inv _ _ _ _ _ _ W) as (v & w & _ & _ & [d0 B]).
  rewrite (switching_conn _ _ _ _ _ B T) in W.
  pose proof (grun_matching _ _ _ _ R A N) as Match. rewrite L in Match.
  pose proof (wire_start _ (g_su g) _ _ _ _ _ _ _ W Match eq_refl eq_refl) as Y.
  destruct (grun_inv _ _ _ _ R) as (_ & (b & F) & _). unfold g_sw in F.
  rewrite F in Y. destruct (proj2 (scan_history _ _ _ _ _ _ K (grows_refl _) b Y) M) as (Z & H).
  split; [rewrite Z,app_assoc in F; symmetry; exact (app_inv_tail _ _ _ F)|].
  split; [exists b; exact Z|]. rewrite L,G,length_app,last_last. cbn [length].
  replace (length l + 1 - 1) with (length l) by lia. exact H.
Qed.
