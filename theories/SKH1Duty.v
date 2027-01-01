(** * SK-Q7-T9 to T14: what the two ends of HTTP/1.1 have to do, and the
      verdict of SD 2.2

    [TRMade1.turn_fine] asks for two things: each octet of a response was
    made for the request that the response is counted for ([Made_in_turn]),
    and is used for the request that it was filed for ([Used_as_filed]).
    Neither is a rule that an end could follow: the first is about the count
    over the whole connection, the second about a file that the model keeps.
    Here they are derived from what each end does by itself.

    The client:
    - [cqueue]: a queue of the callers that wait, moved by the client's own
      events alone; a response goes to the first of them (RFC 9112 section
      9.3.2), and a final one takes it off.  [queue_files]: what is handed
      over this way is what is filed;
    - [Uses_own]: a caller uses octets that were handed to it.  This is the
      contract of the interface, and not a rule of the protocol;
      [own_filed]: the same as [Used_as_filed] on every execution.

    The server:
    - [slot_of]: which answer an octet belongs to, counted from the server's
      own responses: one more after each final one.  [slot_is]: it is the
      number of the request (RFC 9112 section 9.3.2);
    - [Own_slot]: the octets of the answer for [j] come from the handler of
      [j] (contract of the server with its application);
    - [Grounded]: what the handler of [j] makes is made for request [j] if
      an octet of [j] had come ([Reached]), and for no request otherwise;
    - [Heard_make]: the handler of [j] makes nothing that is sent before an
      octet of [j] has come.  [duty_turn]: these three give [Made_in_turn].

    The verdicts, for SD 2.2:
    - [duty_safe]: on every conforming execution of every formal reading, at
      any level of either end, the contracts leave no desync, on this prefix
      and on every shorter one; [duty_settled]: and with nothing open it is
      [Safe];
    - [viol_exact]: with the contracts but [Heard_make], and nothing dropped
      by the client ([Straight_]), a desync is exactly an octet that is used
      and was made before anything of its request had come;
    - [made_when_given], [make_safe]: under the reading in which a server
      makes no response for a request of which nothing has come
      ([FSInterp.WMake]), [Heard_make] holds for a server that makes the
      octets no earlier than the response;
    - [no_any]: under the two other formal readings there is a conforming
      execution, both ends at the SHOULD level, and of a server that is
      independent and always conforms, that is a desync for every record
      that is faithful ([Made_by_answer]: the octets of an answer exist when
      it is given).  It is the 408 of an idle connection that crosses a
      request.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require FSThree TRShape HSDHead FSServer TRLinkHist TRLinks FSEndEx FSCandEx HSDSd21 FSEnd21.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response HFUri HFDuplexEx HFMultiEx HFXPairEx TRNeed HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRHop TRDesync TRMade1 TRNumber TRLevel TRSafe TREnds TRCommon HFXHops HSDInterp HSDUnasked HSDH1 HSDStraight HSDBound HSIdle HSRefuse FSEnd FSCand FSCandSide FSCandState FSPledge FSHead FSLocal FSInterp FSOrder FSApart FSUse FSH1Early FSVerdictH1 SKH1Ends.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The client: a queue of callers *)
Record cqueue := mkQ { q_wait : list nat; q_next : nat; q_gave : list (nat * nat * nat) }.
Definition deliver (x : cqueue) (a z : nat) (fin : bool) : cqueue := match q_wait x with
  | h :: w => mkQ (if fin then w else h :: w) (q_next x) (q_gave x ++ [(h, a, z)])
  | [] => x end.
Definition cmove (x : cqueue) (e : xev) : cqueue := match e with
  | XcStart _ _ _ _ => mkQ (q_wait x ++ [q_next x]) (S (q_next x)) (q_gave x)
  | XcRead _ _ a z fin _ | XcSkip _ _ a z fin _ => deliver x a z fin
  | _ => x end.
Definition queue (t : list xev) : cqueue := fold_left cmove t (mkQ [] 0 []).
Lemma queue_snoc t e : queue (t ++ [e]) = cmove (queue t) e.
Proof. unfold queue. now rewrite fold_left_app. Qed.
(** It looks at the client's own events only. *)
Theorem queue_local t : queue (kevs t) = queue t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite kevs_app, queue_snoc, <- IH. unfold kevs at 2. cbn [filter].
  destruct e; cbn [server_ev negb]; first [now rewrite queue_snoc|rewrite app_nil_r; reflexivity].
Qed.
Lemma queue_state c d t b : XRun c d t b -> q_next (queue t) = len (c_sent (fst b)) /\ len (c_wait (fst b)) <= q_next (queue t) /\
  q_wait (queue t) = seq (q_next (queue t) - len (c_wait (fst b))) (len (c_wait (fst b))) /\ q_gave (queue t) = map (fun f => let '(i, a, z, _, _) := f in (i, a, z)) (files_ t).
Proof.
  induction 1 as [|t [k s] e b' X (N & L & W & G) S]; [repeat split; cbn; lia|]. destruct S as (_ & -> & Fa). rewrite queue_snoc.
  assert (Ef : files_ (t ++ [e]) = files_ t ++ ev_files e) by (unfold files_; rewrite flat_map_app; cbn [flat_map]; now rewrite app_nil_r). rewrite Ef, map_app, <- G. clear Ef G.
  change (fst (xapply e (k, s))) with (kapply e k). cbn [fst] in *. destruct (queue t) as [w n gv]. cbn [q_wait q_next q_gave] in *. subst n.
  destruct e; cbn [cmove kapply with_mode c_sent c_wait ev_files map q_wait q_next q_gave xfacts fst] in *; rewrite ?app_nil_r; try (repeat split; assumption).
  - rewrite !length_app. cbn [List.length]. split; [lia|]. split; [lia|]. split; [|reflexivity].
    rewrite W, seq_app. replace (S (len (c_sent k)) - (len (c_wait k) + 1)) with (len (c_sent k) - len (c_wait k)) by lia. f_equal. cbn [seq]. f_equal. lia.
  - destruct Fa as (-> & _ & _ & q & os & Ew & _). unfold deliver. cbn [q_wait]. rewrite Ew in *. cbn [List.length seq] in *. rewrite W. cbn [q_next q_gave q_wait]. unfold c_owner. rewrite Ew. cbn [List.length]. destruct fin; cbn [tl List.length seq q_wait q_next q_gave]; (split; [reflexivity|]; split; [lia|]; split; [|reflexivity]); [f_equal; lia|reflexivity].
  - destruct Fa as (-> & _ & _ & q & os & Ew & _). unfold deliver. cbn [q_wait]. rewrite Ew in *. cbn [List.length seq] in *. rewrite W. cbn [q_next q_gave q_wait]. unfold c_owner. rewrite Ew. cbn [List.length]. destruct fin; cbn [tl List.length seq q_wait q_next q_gave]; (split; [reflexivity|]; split; [lia|]; split; [|reflexivity]); [f_equal; lia|reflexivity].
Qed.
Theorem queue_files c d t b i a z : XRun c d t b -> (In (i, a, z) (q_gave (queue t)) <-> exists f s, In (i, a, z, f, s) (files_ t)).
Proof.
  intros X. destruct (queue_state _ _ _ _ X) as (_ & _ & _ & ->). rewrite in_map_iff. split; [intros ([[[[i' a'] z'] f] s] & [= -> -> ->] & I); eauto|intros (f & s & I); exists (i, a, z, f, s); auto].
Qed.
Lemma file_begun c d t b i a z f s : XRun c d t b -> In (i, a, z, f, s) (files_ t) -> i < len (begun t).
Proof.
  induction 1 as [|t [k s0] e b' X IH S]; intros I; [destruct I|]. rewrite begun_app, length_app. unfold files_ in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [specialize (IH I); lia|]. cbn [flat_map] in I. rewrite app_nil_r in I.
  assert (K : i < len (c_sent k)).
  { destruct (queue_state _ _ _ _ X) as (N & L & _). cbn [fst] in *. destruct S as (_ & _ & Fa). destruct e; try (destruct I; fail); cbn [ev_files] in I; destruct I as [I|[]]; injection I as -> _ _ _ _; cbn [xfacts fst] in Fa; destruct Fa as (-> & _ & _ & q & os & W & _); unfold c_owner; rewrite W in *; cbn [List.length] in *; lia. }
  destruct (nth_error (c_sent k) i) as [q|] eqn:N; [|apply nth_error_None in N; lia]. destruct (begun_nth _ _ _ _ _ _ _ X N) as (y & Y & _). assert (i < len (begun t)) by (apply nth_error_Some; congruence). lia.
Qed.
(** The contract of the interface. *)
Definition Uses_own (rt : list rev1) : Prop := forall p n, Takes rt p n -> exists a z, In (n, a, z) (q_gave (queue (kevs (conn rt)))) /\ a <= p < z.
Theorem own_filed c d rt b : RRun (std d) c d rt b -> (Uses_own rt <-> Used_as_filed rt).
Proof.
  intros R. pose proof (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R)) as X. unfold Uses_own, Used_as_filed, Filed_as. rewrite queue_local.
  split; intros H p n T; specialize (H p n T).
  - destruct H as (a & z & I & L). apply (queue_files _ _ _ _ _ _ _ X) in I as (f & s & I). exists a, z, f, s. auto.
  - destruct H as (a & z & f & s & I & L). exists a, z. split; [apply (queue_files _ _ _ _ _ _ _ X); eauto|exact L].
Qed.

(** ** The server: which answer an octet is of *)
Fixpoint slot_ (l : list (HFXRun.rinst * bool * bool)) (n at_ p : nat) : option nat := match l with
  | [] => None
  | (g, fin, _) :: l => if p <? at_ + len (ri_text g) then Some n else slot_ l (if fin then S n else n) (at_ + len (ri_text g)) p end.
Definition slot_of (t : list xev) (p : nat) : option nat := slot_ (gives_ t) 0 0 p.
Theorem slot_local t : slot_of (sevs t) = slot_of t.
Proof.
  unfold slot_of. replace (gives_ (sevs t)) with (gives_ t); [reflexivity|]. unfold gives_, sevs. induction t as [|e t IH]; [reflexivity|]. cbn [filter flat_map].
  destruct (server_ev e) eqn:E; [cbn [flat_map]; now rewrite IH|]. rewrite IH. destruct e; try discriminate E; reflexivity.
Qed.
Lemma slot_right l : forall n at_ m g fin sw p, Counts n (map gnum l) m -> Tiles at_ (map IRsp (map (fun x => fst (fst x)) l)) -> In (g, fin, sw) l -> ri_at g <= p < stop g -> slot_ l n at_ p = Some (ri_group g).
Proof.
  induction l as [|[[g0 f0] w0] l IH]; intros n at_ m g fin sw p C T I L; [destruct I|]. cbn [map Counts gnum fst snd] in C. destruct C as [E C]. cbn [map] in T. cbn [Tiles mi_at mi_text fst] in T. destruct T as [A T]. unfold mi_end in T. cbn [mi_at mi_text fst] in A, T. rewrite A in T. cbn [slot_].
  destruct I as [[= -> -> ->]|I].
  - unfold stop in L. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. now rewrite E.
  - pose proof (proj1 (tiles_low _ _ _ T (in_map IRsp _ _ (in_map (fun x => fst (fst x)) _ _ I)))) as Lo. cbn [mi_at fst] in Lo. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. exact (IH _ _ _ _ _ _ _ C T I L).
Qed.
Theorem slot_is c d t b g p : XRun c d t b -> In g (gens t) -> ri_at g <= p < stop g -> slot_of t p = Some (ri_group g).
Proof.
  intros X I L. pose proof (proj2 (run_std c d _ _) X) as Rs. rewrite <- gives_gens in I. apply in_map_iff in I as ([[g0 fin] sw] & <- & I). cbn [fst] in *.
  destruct (gens_lie _ _ _ (solid_std d) _ _ Rs) as [T _]. rewrite <- gives_gens in T.
  exact (slot_right _ _ _ _ _ _ _ _ (server_counts _ _ _ _ _ Rs) T I L).
Qed.

(** ** What had come when an octet was made *)
(** A record of a making, with what came before it. *)
Definition Made_at_ (rt : list rev1) (k : nat) (src : option nat) (r1 : list rev1) : Prop := exists r2, rt = r1 ++ RMake src :: r2 /\ len (makes r1) = k.
Lemma made_nth rt k src r1 : Made_at_ rt k src r1 -> nth_error (makes rt) k = Some src.
Proof. intros (r2 & -> & <-). rewrite makes_app, nth_error_app2, Nat.sub_diag by lia. reflexivity. Qed.
Lemma nth_made rt k src : nth_error (makes rt) k = Some src -> exists r1, Made_at_ rt k src r1.
Proof.
  revert k. induction rt as [|e rt IH] using rev_ind; intros k N; [destruct k; discriminate N|]. rewrite makes_app in N. destruct (Nat.lt_ge_cases k (len (makes rt))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. destruct (IH k N) as (r1 & r2 & -> & E). exists r1, (r2 ++ [e]). split; [now rewrite <- app_assoc|exact E].
  - rewrite nth_error_app2 in N by exact L. destruct e; cbn in N; try (destruct (k - len (makes rt)); discriminate N). destruct (k - len (makes rt)) as [|x] eqn:D; [|destruct x; discriminate N]. injection N as ->. exists rt, []. split; [reflexivity|lia].
Qed.
Lemma made_one rt k src r1 src' r1' : Made_at_ rt k src r1 -> Made_at_ rt k src' r1' -> src = src' /\ r1 = r1'.
Proof.
  intros M M'. pose proof (made_nth _ _ _ _ M) as N. rewrite (made_nth _ _ _ _ M') in N. injection N as ->. split; [reflexivity|]. destruct M as (r2 & E & L), M' as (r2' & E' & L'). rewrite E in E'. clear E. revert r1' k L L' E'.
  induction r1 as [|e r1 IH]; intros [|e' r1'] k L L' E; cbn [app] in E; [reflexivity| | |]; injection E as E1 E2.
  - subst e'. cbn in L'. cbn in L. lia.
  - subst e. cbn in L. cbn in L'. lia.
  - subst e'. f_equal. refine (IH r1' (k - len (makes [e])) _ _ E2); [change (e :: r1) with ([e] ++ r1) in L; rewrite makes_app, length_app in L; lia|change (e :: r1') with ([e] ++ r1') in L'; rewrite makes_app, length_app in L'; lia].
Qed.
(** The handler [by_ k] made number [k]. *)
Definition Own_slot (by_ : nat -> nat) (rt : list rev1) : Prop := forall p k, Octet rt p k -> slot_of (sevs (conn rt)) p = Some (by_ k).
Definition Grounded (by_ : nat -> nat) (rt : list rev1) : Prop := forall k src r1, Made_at_ rt k src r1 ->
  (Reached (by_ k) (conn r1) -> src = Some (by_ k)) /\ (~ Reached (by_ k) (conn r1) -> src = None).
Definition Heard (by_ : nat -> nat) (rt : list rev1) (k : nat) : Prop := exists src r1, Made_at_ rt k src r1 /\ Reached (by_ k) (conn r1).
Definition Heard_make (by_ : nat -> nat) (rt : list rev1) : Prop := forall k, In k (labels rt) -> Heard by_ rt k.

Section On.
Variables (c : ccfg) (d : scfg).
Lemma octet_slot rt b by_ p k g : RRun (std d) c d rt b -> Own_slot by_ rt -> Octet rt p k -> In g (gens (conn rt)) -> ri_at g <= p < stop g -> by_ k = ri_group g.
Proof.
  intros R O Oc I L. pose proof (O _ _ Oc) as S. rewrite slot_local, (slot_is c d _ _ _ _ (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R)) I L) in S. now injection S.
Qed.
(** Made for the request whose handler made it, just when that was heard. *)
Lemma right_heard rt b by_ p k : RRun (std d) c d rt b -> Grounded by_ rt -> Octet rt p k -> (Right rt k (by_ k) <-> Heard by_ rt k).
Proof.
  intros R G O. pose proof (labels_made _ _ _ _ _ _ R (nth_error_In _ _ O)) as L. destruct (nth_error (makes rt) k) as [src|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (nth_made _ _ _ N) as (r1 & M). destruct (G _ _ _ M) as [G1 G2]. unfold Right. rewrite N. split.
  - intros [= ->]. exists (Some (by_ k)), r1. split; [exact M|]. destruct (reached_dec (by_ k) (conn r1)) as [Y|Y]; [exact Y|discriminate (G2 Y)].
  - intros (src' & r1' & M' & H). destruct (made_one _ _ _ _ _ _ M M') as [-> ->]. now rewrite (G1 H).
Qed.
Theorem duty_turn rt b by_ : RRun (std d) c d rt b -> Own_slot by_ rt -> Grounded by_ rt -> Heard_make by_ rt -> Made_in_turn rt.
Proof.
  intros R O G H p k g Oc I L. rewrite <- (octet_slot _ _ _ _ _ _ R O Oc I L). apply (right_heard _ _ _ _ _ R G Oc). exact (H _ (nth_error_In _ _ Oc)).
Qed.

(** ** Then nothing is sent for a request of which nothing has come *)
(** At every moment: what is written is for requests that had come. *)
Definition Heard_out (t : list xev) : Prop := forall t1 t2, t = t1 ++ t2 -> forall g, In g (gens t1) -> ri_at g < wrote_ t1 -> Reached (ri_group g) t1.
Lemma conn_front rt : forall t1 t2, conn rt = t1 ++ t2 -> exists r1 r2, rt = r1 ++ r2 /\ conn r1 = t1.
Proof.
  induction rt as [|e rt IH]; intros t1 t2 E; [destruct t1; [exists [], []; auto|discriminate E]|]. destruct t1 as [|x t1]; [exists [], (e :: rt); auto|].
  change (conn (e :: rt)) with (wire1 e ++ conn rt) in E.
  assert (W : wire1 e = [] \/ exists y, wire1 e = [y]) by (destruct e; cbn; eauto). destruct W as [W|(y & W)]; rewrite W in E; cbn [app] in E.
  - destruct (IH (x :: t1) t2 E) as (r1 & r2 & -> & E1). exists (e :: r1), r2. split; [reflexivity|]. change (conn (e :: r1)) with (wire1 e ++ conn r1). now rewrite W, E1.
  - injection E as -> E. destruct (IH t1 t2 E) as (r1 & r2 & -> & E1). exists (e :: r1), r2. split; [reflexivity|]. change (conn (e :: r1)) with (wire1 e ++ conn r1). now rewrite W, E1.
Qed.
Lemma rrun_start r1 r2 b : RRun (std d) c d (r1 ++ r2) b -> exists b1, RRun (std d) c d r1 b1.
Proof.
  revert b. induction r2 as [|e r2 IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (TRLinks.rrun_front1 _ _ _ _ _ _ R) as (b1 & R1). exact (IH _ R1).
Qed.
Lemma made_front r1 r2 k src r0 : Made_at_ (r1 ++ r2) k src r0 -> k < len (makes r1) -> exists r3, r1 = r0 ++ r3.
Proof.
  intros M L. destruct (nth_error (makes r1) k) as [src'|] eqn:N; [|apply nth_error_None in N; lia]. destruct (nth_made _ _ _ N) as (r0' & r3 & E & Ek).
  assert (M' : Made_at_ (r1 ++ r2) k src' r0') by (exists (r3 ++ r2); split; [rewrite E, <- app_assoc; reflexivity|exact Ek]). destruct (made_one _ _ _ _ _ _ M M') as [_ ->]. eauto.
Qed.
Theorem heard_out rt b by_ : RRun (std d) c d rt b -> Own_slot by_ rt -> Heard_make by_ rt -> Heard_out (conn rt).
Proof.
  intros R O H t1 t2 E g I L. destruct (conn_front _ _ _ E) as (r1 & r2 & -> & <-). destruct (rrun_start _ _ _ R) as (b1 & R1).
  destruct (nth_error (labels r1) (ri_at g)) as [k|] eqn:N; [|apply nth_error_None in N; rewrite (labels_len _ _ _ _ _ R1) in N; lia].
  assert (N' : Octet (r1 ++ r2) (ri_at g) k) by (unfold Octet; rewrite labels_app; now apply TRLinks.nth_more).
  pose proof (gen_some _ _ _ _ _ _ (rrun_x _ _ _ _ _ R1) I) as Sg. assert (Ig : In g (gens (conn (r1 ++ r2)))) by (rewrite conn_app, gens_app; apply in_or_app; now left).
  rewrite <- (octet_slot _ _ _ _ _ _ R O N' Ig ltac:(lia)). destruct (H _ (nth_error_In _ _ N')) as (src & r0 & M & Rc).
  destruct (made_front _ _ _ _ _ M (labels_made _ _ _ _ _ _ R1 (nth_error_In _ _ N))) as (r3 & ->). rewrite conn_app. apply reached_more. exact Rc.
Qed.
Theorem heard_straight t b : XRun c d t b -> H1sent t -> Heard_out t -> Straight_ t.
Proof.
  refine (sent_straight c d Heard_out _ _ t b).
  - intros u u' H t1 t2 -> g. apply (H t1 (t2 ++ u')). now rewrite <- app_assoc.
  - intros u b0 _ H. exact (H u [] (eq_sym (app_nil_r u))).
Qed.

(** ** The verdict of SD 2.2 *)
Lemma viol_is rt b : RRun (std d) c d rt b -> ~ Desync (cand_deeds (std d) c d (conn rt)) -> (Viol (std d) c d rt <-> Astray rt).
Proof. intros R W. unfold Viol. rewrite (desync22_is (std d) c d rt). unfold FSEnd21.effective21. rewrite (HSDSd21.stray_astray _ _ _ _ R). split; [intros [D|A]; [destruct (W D)|exact A]|now right]. Qed.
Theorem duty_exact Ls Lc si ci rt b by_ : head_leb (head_of si) HSent = true -> Conf Ls Lc si ci c d (conn rt) -> RRun (std d) c d rt b -> Straight_ (conn rt) -> Uses_own rt -> Own_slot by_ rt -> Grounded by_ rt ->
  (Viol (std d) c d rt <-> exists p n k, Takes rt p n /\ Octet rt p k /\ ~ Heard by_ rt k).
Proof.
  intros Hl C R St U O G. destruct (conf_fine _ _ _ _ _ _ _ Hl St C) as (W & Al & _). rewrite (viol_is _ _ R W). apply (own_filed _ _ _ _ R) in U. split.
  - intros (p & n & k & T & Oc & N). exists p, n, k. split; [exact T|]. split; [exact Oc|]. intros H. apply N. apply (right_heard _ _ _ _ _ R G Oc) in H.
    assert (L : p < wrote_ (conn rt)) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in Oc; congruence).
    destruct (in_response (std d) c d (solid_std d) _ _ R _ L) as (g & _ & _ & _ & Ig & Lg). rewrite (Al _ _ _ (U _ _ T) Ig Lg), <- (octet_slot _ _ _ _ _ _ R O Oc Ig Lg). exact H.
  - intros (p & n & k & T & Oc & N). exists p, n, k. split; [exact T|]. split; [exact Oc|]. intros Rt. apply N. apply (right_heard _ _ _ _ _ R G Oc).
    assert (L : p < wrote_ (conn rt)) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in Oc; congruence).
    destruct (in_response (std d) c d (solid_std d) _ _ R _ L) as (g & _ & _ & _ & Ig & Lg). rewrite (octet_slot _ _ _ _ _ _ R O Oc Ig Lg), <- (Al _ _ _ (U _ _ T) Ig Lg). exact Rt.
Qed.
Theorem duty_fine Ls Lc si ci rt b by_ : head_leb (head_of si) HSent = true -> Conf Ls Lc si ci c d (conn rt) -> RRun (std d) c d rt b -> Uses_own rt -> Own_slot by_ rt -> Grounded by_ rt -> Heard_make by_ rt -> ~ Viol (std d) c d rt.
Proof.
  intros Hl C R U O G H V. pose proof (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R)) as X.
  pose proof (heard_straight _ _ X (conf_sent _ _ _ _ _ _ _ Hl C) (heard_out _ _ _ R O H)) as St.
  apply (duty_exact _ _ _ _ _ _ _ Hl C R St U O G) in V as (p & n & k & _ & Oc & N). exact (N (H _ (nth_error_In _ _ Oc))).
Qed.

(** ** When the octets are made *)
(** No later than the response that they are of is given; or no earlier. *)
Definition Octet_of (rt : list rev1) (k : nat) (g : HFXRun.rinst) (r1 : list rev1) : Prop :=
  exists p src, Octet rt p k /\ In g (gens (conn rt)) /\ ri_at g <= p < stop g /\ Made_at_ rt k src r1.
Definition Made_by_answer (rt : list rev1) : Prop := forall k g r1, Octet_of rt k g r1 -> ~ In g (gens (conn r1)).
Definition Made_since (rt : list rev1) : Prop := forall k g r1, Octet_of rt k g r1 -> In g (gens (conn r1)).
Theorem made_when_given rt b by_ : RRun (std d) c d rt b -> Every (IdleStep WMake) (sevs (conn rt)) -> Own_slot by_ rt -> Made_since rt -> Heard_make by_ rt.
Proof.
  intros R Ev O Ms k I. apply In_nth_error in I as (p & Oc). pose proof (labels_made _ _ _ _ _ _ R (nth_error_In _ _ Oc)) as L. destruct (nth_error (makes rt) k) as [src|] eqn:N; [|apply nth_error_None in N; lia].
  destruct (nth_made _ _ _ N) as (r1 & M). exists src, r1. split; [exact M|].
  assert (Lp : p < wrote_ (conn rt)) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; congruence). destruct (in_response (std d) c d (solid_std d) _ _ R _ Lp) as (g & _ & _ & _ & Ig & Lg).
  pose proof (Ms k g r1 (ex_intro _ p (ex_intro _ src (conj Oc (conj Ig (conj Lg M)))))) as I1. rewrite (octet_slot _ _ _ _ _ _ R O Oc Ig Lg). destruct M as (r2 & -> & _). destruct (rrun_start _ _ _ R) as (b1 & R1).
  refine (given_reached _ _ (proj1 (run_std c d _ _) (rrun_x _ _ _ _ _ R1)) _ _ I1). rewrite conn_app, sevs_app in Ev. exact (every_front _ _ _ Ev).
Qed.

(** ** Every connection on which no 408 is sent unheard has such a record *)
Lemma lift_made src t k x r1 tl_ : makes tl_ = [] -> Made_at_ (lift src t ++ tl_) k x r1 -> exists t1 v t2, t = t1 ++ XsWrite v :: t2 /\ conn r1 = t1 /\ wrote_ t1 <= k < wrote_ t1 + len v.
Proof.
  intros Z M. pose proof (made_nth _ _ _ _ M) as N. rewrite makes_app, Z, app_nil_r in N. revert k x r1 tl_ Z M N. induction t as [|e t IH] using rev_ind; intros k x r1 tl_ Z M N; [destruct k; discriminate N|].
  destruct (lifts_labels src t 0) as [_ Ma]. unfold lift in *. rewrite lifts_app in *. cbn [lifts Nat.add] in *. rewrite app_nil_r in *.
  destruct (Nat.lt_ge_cases k (wrote_ t)) as [L|L].
  - rewrite makes_app, nth_error_app1 in N by (rewrite Ma, length_map, length_seq; exact L).
    destruct (nth_made _ _ _ N) as (r0 & r3 & E & Ek). assert (M0 : Made_at_ (lifts src 0 t ++ []) k x r0) by (rewrite app_nil_r; exists r3; auto).
    destruct (IH k x r0 [] eq_refl M0 N) as (t1 & v & t2 & -> & C & Lk). exists t1, v, (t2 ++ [e]). split; [now rewrite <- app_assoc|]. split; [|exact Lk].
    assert (M1 : Made_at_ ((lifts src 0 (t1 ++ XsWrite v :: t2) ++ lift1 src (wrote_ (t1 ++ XsWrite v :: t2)) e) ++ tl_) k x r0) by (rewrite E; exists (r3 ++ lift1 src (wrote_ (t1 ++ XsWrite v :: t2)) e ++ tl_); split; [now rewrite <- !app_assoc|exact Ek]).
    destruct (made_one _ _ _ _ _ _ M M1) as [_ ->]. exact C.
  - rewrite makes_app, nth_error_app2, Ma, length_map, length_seq in N by (rewrite Ma, length_map, length_seq; exact L).
    destruct e; cbn [lift1] in N; try (destruct (k - wrote_ t); discriminate N). rewrite makes_app, makes_makes in N. cbn [makes flat_map] in N. rewrite app_nil_r in N.
    assert (Lv : k - wrote_ t < len v) by (rewrite <- (length_seq (len v) (wrote_ t)), <- (length_map src); apply nth_error_Some; congruence).
    exists t, v, []. split; [reflexivity|]. split; [|lia]. set (f := fun p => RMake (src p)) in *.
    assert (M1 : Made_at_ ((lifts src 0 t ++ lift1 src (wrote_ t) (XsWrite v)) ++ tl_) k x (lifts src 0 t ++ map f (seq (wrote_ t) (k - wrote_ t)))).
    { exists (map f (seq (S k) (len v - S (k - wrote_ t))) ++ [RWrite v (seq (wrote_ t) (len v))] ++ tl_). cbn [lift1]. fold f. split.
      - replace (len v) with ((k - wrote_ t) + (1 + (len v - S (k - wrote_ t)))) at 1 by lia. rewrite seq_app, map_app, seq_app, map_app. cbn [seq map].
        replace (wrote_ t + (k - wrote_ t)) with k by lia. replace (k + 1) with (S k) by lia. rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) Lv) in N. cbn [option_map] in N. replace (wrote_ t + (k - wrote_ t)) with k in N by lia. injection N as <-.
        unfold f at 2. rewrite <- !app_assoc. cbn [app]. reflexivity.
      - rewrite makes_app, Ma, length_app, length_map, length_seq. unfold f. rewrite makes_makes, length_map, length_seq. lia. }
    destruct (made_one _ _ _ _ _ _ M M1) as [_ ->]. rewrite conn_app, lifts_conn. unfold f. now rewrite conn_makes, app_nil_r.
Qed.
Lemma told_uses e t : TRLinkHist.Told e -> conn e = t -> forall us, (forall x, In x us -> exists p i, x = RTake p i /\ Filed_as t p i /\ i < len (begun t)) -> TRLinkHist.Told (e ++ us).
Proof.
  intros Te Ce us. revert e Te Ce. induction us as [|x us IH]; intros e Te Ce H; [now rewrite app_nil_r|]. change (x :: us) with ([x] ++ us). rewrite app_assoc. destruct (H x (or_introl eq_refl)) as (p & i & -> & Fi & Bi).
  apply IH; [constructor; [exact Te|exists i; now rewrite Ce|unfold Begun1; now rewrite Ce]|rewrite conn_app, Ce; apply app_nil_r|intros y I; apply H; now right].
Qed.
Lemma slot_at t t1 v t2 b k : XRun c d t b -> Every (IdleStep WSend) (sevs t) -> t = t1 ++ XsWrite v :: t2 -> wrote_ t1 <= k < wrote_ t1 + len v ->
  exists g, slot_of t k = Some (ri_group g) /\ Reached (ri_group g) t1 /\ In g (gens t1) /\ ri_at g <= k < stop g.
Proof.
  intros X Ev E L. replace (t1 ++ XsWrite v :: t2) with ((t1 ++ [XsWrite v]) ++ t2) in E by (rewrite <- app_assoc; reflexivity). subst t.
  destruct (whole_front _ _ _ _ _ _ (proj2 (run_std c d _ _) X)) as (b1 & R1). pose proof (proj1 (run_std c d _ _) R1) as X1.
  assert (W1 : wrote_ (t1 ++ [XsWrite v]) = wrote_ t1 + len v) by (rewrite wrote_snoc; reflexivity). assert (G1 : gens (t1 ++ [XsWrite v]) = gens t1) by (rewrite gens_app; cbn; apply app_nil_r).
  destruct (TRShape.sh_at no_for _ (TRShape.run_shape _ _ _ _ _ (solid_std d) R1) k ltac:(lia)) as (g & l & s & I & O). apply gives_in in I. exists g.
  split; [apply (slot_is c d _ _ _ _ X); [rewrite gens_app; apply in_or_app; now left|exact O]|]. split; [|split; [rewrite <- G1; exact I|exact O]].
  rewrite sevs_app in Ev. destruct (send_reached _ _ X1 (every_front _ _ _ Ev) g I ltac:(lia)) as (y & N & Lg). exists y. rewrite begun_app in N. unfold begun in N at 2. cbn in N. rewrite app_nil_r in N. split; [exact N|].
  unfold ins in Lg. rewrite flat_map_app in Lg. cbn in Lg. rewrite app_nil_r in Lg. exact Lg.
Qed.
Theorem record_there t b : XRun c d t b -> Every (IdleStep WSend) (sevs t) -> exists rt by_, conn rt = t /\ RRun (std d) c d rt b /\ Uses_own rt /\ Own_slot by_ rt /\ Grounded by_ rt /\ Heard_make by_ rt /\ Made_since rt /\
  forall p n, Takes rt p n <-> Filed_as t p n.
Proof.
  intros X Ev. set (src := slot_of t). set (by_ := fun k => match slot_of t k with Some j => j | None => 0 end). set (rt := lift src t ++ TRLinkHist.uses t).
  destruct (TRLinkHist.uses_quiet t) as (U1 & U2 & U3). assert (Ec : conn rt = t) by (unfold rt, lift; rewrite conn_app, U1, app_nil_r; apply lifts_conn).
  assert (La : labels rt = seq 0 (wrote_ t)) by (unfold rt, lift; rewrite labels_app, U2, app_nil_r; exact (proj1 (lifts_labels src t 0))).
  assert (Ma : makes rt = map src (seq 0 (wrote_ t))) by (unfold rt, lift; rewrite makes_app, U3, app_nil_r; exact (proj2 (lifts_labels src t 0))).
  assert (Oc : forall p k, Octet rt p k -> k = p /\ p < wrote_ t) by (unfold Octet; rewrite La; intros p k N; assert (L : p < wrote_ t) by (rewrite <- (length_seq (wrote_ t) 0); apply nth_error_Some; congruence); rewrite nth_error_seq, (proj2 (Nat.ltb_lt _ _) L) in N; injection N as <-; auto).
  assert (Mk : forall k x r1, Made_at_ rt k x r1 -> x = Some (by_ k) /\ Reached (by_ k) (conn r1) /\ exists g, In g (gens (conn r1)) /\ ri_at g <= k < stop g).
  { intros k x r1 M. destruct (lift_made _ _ _ _ _ _ U3 M) as (t1 & v & t2 & E & C & L). destruct (slot_at _ _ _ _ _ _ X Ev E L) as (g & Sl & Rc & Ig & Lg). rewrite C. unfold by_. rewrite Sl.
    pose proof (made_nth _ _ _ _ M) as N. rewrite Ma, nth_error_map in N. destruct (nth_error (seq 0 (wrote_ t)) k) as [k'|] eqn:Nk; [|discriminate N]. rewrite nth_error_seq in Nk. destruct (k <? wrote_ t); [|discriminate Nk]. injection Nk as <-. cbn [option_map Nat.add] in N. unfold src in N. rewrite Sl in N. injection N as <-. eauto 6. }
  assert (Tk : forall p n, Takes rt p n <-> Filed_as t p n).
  { intros p n. unfold Takes, rt, Filed_as. rewrite in_app_iff. unfold TRLinkHist.uses. rewrite in_flat_map. split.
    - intros [I|([[[[i a] z] f] s] & F & I)]; [destruct (lift_takes _ _ _ _ I)|]. apply in_map_iff in I as (q & E & I). injection E as -> ->. apply in_seq in I. exists a, z, f, s. split; [exact F|lia].
    - intros (a & z & f & s & F & L). right. exists (n, a, z, f, s). split; [exact F|]. apply in_map_iff. exists p. split; [reflexivity|]. apply in_seq. lia. }
  assert (R : RRun (std d) c d rt b).
  { apply TRLinkHist.told_run; [|rewrite Ec; exact (proj2 (run_std c d _ _) X)]. unfold rt. apply (told_uses (lift src t) t); [apply TRLinkHist.told_lift|apply lifts_conn|].
    - intros t1 v t2 p j E L S. destruct (slot_at _ _ _ _ _ _ X Ev E L) as (g & Sl & (y & N & _) & _). unfold src in S. rewrite Sl in S. injection S as <-. unfold Begun1. apply nth_error_Some. congruence.
    - intros x I. unfold TRLinkHist.uses in I. apply in_flat_map in I as ([[[[i a] z] f] s] & If & I). apply in_map_iff in I as (p & <- & I). apply in_seq in I. exists p, i. split; [reflexivity|]. split; [exists a, z, f, s; split; [exact If|lia]|].
      exact (file_begun _ _ _ _ _ _ _ _ _ X If). }
  exists rt, by_. split; [exact Ec|]. split; [exact R|]. split; [apply (own_filed _ _ _ _ R); intros p n T; rewrite Ec; now apply Tk|]. split; [|split; [|split; [|split; [|exact Tk]]]].
  - intros p k O. destruct (Oc _ _ O) as [-> L]. rewrite Ec, slot_local. unfold by_. destruct (in_response (std d) c d (solid_std d) _ _ R p ltac:(rewrite Ec; exact L)) as (g & _ & _ & _ & Ig & Lg). rewrite Ec in Ig. now rewrite (slot_is c d _ _ _ _ X Ig Lg).
  - intros k x r1 M. destruct (Mk _ _ _ M) as (-> & Rc & _). split; [reflexivity|intros N; destruct (N Rc)].
  - intros k I. rewrite La in I. apply in_seq in I. destruct (nth_error (makes rt) k) as [x|] eqn:N; [|apply nth_error_None in N; rewrite Ma, length_map, length_seq in N; lia]. destruct (nth_made _ _ _ N) as (r1 & M). exists x, r1. split; [exact M|]. exact (proj1 (proj2 (Mk _ _ _ M))).
  - intros k g r1 (p & x & O & Ig & Lg & M). destruct (Oc _ _ O) as [-> _]. destruct (Mk _ _ _ M) as (_ & _ & g' & Ig' & Lg'). rewrite Ec in Ig.
    enough (g = g') as -> by exact Ig'. refine (gen_same _ _ _ (solid_std d) _ _ _ _ p (proj2 (run_std c d _ _) X) Ig _ Lg Lg'). destruct M as (r2 & E & _). rewrite <- Ec, E, conn_app, gens_app. apply in_or_app. now left.
Qed.
End On.

(** ** The formal readings *)
Section Read.
Variables (Ls Lc : lvl) (si : sreading) (ci : creading).
Hypothesis F : Formal si ci.
Lemma formal_head : head_leb (head_of si) HSent = true.
Proof. apply formal_is in F as (_ & -> & _). reflexivity. Qed.
(** What the two ends have to do, each for itself. *)
Definition Contracts (by_ : nat -> nat) (rt : list rev1) : Prop := Uses_own rt /\ Own_slot by_ rt /\ Grounded by_ rt.
Theorem duty_safe c d rt by_ : Conf21 Ls Lc si ci c d rt -> Contracts by_ rt -> Heard_make by_ rt -> forall r1 r2, rt = r1 ++ r2 -> ~ Viol (std d) c d r1.
Proof.
  intros ((b & R) & C) (U & O & G) H r1 r2 -> V. apply (duty_fine c d _ _ _ _ _ _ _ formal_head C R U O G H). exact (stays22 _ _ _ (solid_std d) _ _ _ R V).
Qed.
Corollary duty_settled c d rt by_ : Conf21 Ls Lc si ci c d rt -> Contracts by_ rt -> Heard_make by_ rt -> (Safe (std d) c d rt <-> ~ Unsettled (conn rt)) /\ (Pending (std d) c d rt <-> Unsettled (conn rt)).
Proof. intros C K H. pose proof (duty_safe _ _ _ _ C K H rt [] (eq_sym (app_nil_r _))) as N. unfold Safe, Pending. tauto. Qed.
(** A client at the SHOULD level, or a server that sends no 408 unheard:
    then it is exactly what was made unheard and used. *)
Theorem viol_exact c d rt by_ : Lc = LShould \/ idle_of si <> WAny -> Conf21 Ls Lc si ci c d rt -> Contracts by_ rt ->
  (Viol (std d) c d rt <-> exists p n k, Takes rt p n /\ Octet rt p k /\ ~ Heard by_ rt k).
Proof.
  intros W ((b & R) & C) (U & O & G). refine (duty_exact c d _ _ _ _ _ _ _ formal_head C R _ U O G). refine (conf_straight _ _ _ _ _ _ _ formal_head _ C).
  destruct W as [W|W]; [now left|right]. apply formal_is in F as (Z & _). destruct Z as [Z|[Z|Z]]; [contradiction|rewrite Z; reflexivity|rewrite Z; reflexivity].
Qed.
(** The reading in which an idle 408 is judged when it is made. *)
Theorem make_safe c d rt by_ : idle_of si = WMake -> Conf21 Ls Lc si ci c d rt -> Contracts by_ rt -> Made_since rt -> forall r1 r2, rt = r1 ++ r2 -> ~ Viol (std d) c d r1.
Proof.
  intros Z C K M. apply (duty_safe _ _ _ _ C K). destruct C as ((b & R) & _ & (_ & _ & _ & _ & Ev & _) & _). rewrite Z in Ev. exact (made_when_given c d _ _ _ R Ev (proj1 (proj2 K)) M).
Qed.
(** The conditions leave no such connection out. *)
Theorem make_there c d t : idle_of si <> WAny -> Conf Ls Lc si ci c d t -> exists rt by_, conn rt = t /\ Conf21 Ls Lc si ci c d rt /\ Contracts by_ rt /\ Heard_make by_ rt /\ Made_since rt /\ forall p n, Takes rt p n <-> Filed_as t p n.
Proof.
  intros Z C. pose proof (conf_run _ _ _ _ _ _ _ C) as X. assert (Ev : Every (IdleStep WSend) (sevs t)).
  { pose proof C as (_ & (_ & _ & S & _ & Ev & _) & _). refine (idle_mono _ _ _ _ _ S Ev). apply formal_is in F as (Z' & _). destruct Z' as [Z'|[Z'|Z']]; [contradiction|rewrite Z'; reflexivity|rewrite Z'; reflexivity]. }
  destruct (record_there c d _ _ X Ev) as (rt & by_ & E & R & U & O & G & H & M & T). exists rt, by_. split; [exact E|]. split; [split; [eauto|now rewrite E]|]. split; [split; auto|]. auto.
Qed.
End Read.

(** ** The two readings in which it may be sent, or made, unheard *)
(** Every record of [read_] in which the octets of the 408 exist when it is
    given has them made for nothing. *)
Lemma read_unheard c d rt b by_ : conn rt = read_ -> RRun (std d) c d rt b -> Made_by_answer rt -> forall p n k, Takes rt p n -> Octet rt p k -> ~ Heard by_ rt k.
Proof.
  intros E R Mb p n k T Oc (src & r1 & M & (y & _ & L)). assert (Lp : p < wrote_ (conn rt)) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in Oc; congruence).
  destruct (in_response (std d) c d (solid_std d) _ _ R _ Lp) as (g & _ & _ & _ & Ig & Lg). apply (Mb k g r1 (ex_intro _ p (ex_intro _ src (conj Oc (conj Ig (conj Lg M)))))).
  rewrite E in Ig. destruct M as (r2 & E1 & _). rewrite E1, conn_app in E. set (t1 := conn r1) in *. clearbody t1. cbn [conn flat_map wire1 app] in E. change (flat_map wire1 r2) with (conn r2) in E.
  assert (X : t1 = firstn (len t1) read_) by (rewrite <- E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r; reflexivity). rewrite X in L |- *. destruct (len t1) as [|[|[|[|m]]]]; try (vm_compute in L; lia).
  change (firstn (S (S (S (S m)))) read_) with (firstn 4 read_ ++ firstn m (skipn 4 read_)). rewrite gens_app. apply in_or_app. left. exact Ig.
Qed.
Definition wait_ : list rev1 := ([ROf (XcStart 0 qa ga 0)] ++ [ROf (XcWrite ga)]) ++ [ROf (XsTake 0 (Idled (B "GET")) 0 0 Halted true)].
Definition nothing_ : nat -> option nat := fun _ => None.
Definition unsent_ : list rev1 := wait_ ++ map (fun p => RMake (nothing_ p)) (seq 0 (len b_t)).
Definition given_ : list rev1 := ((((unsent_ ++ [ROf (XsAnswer 0 [g0_] true)]) ++ [ROf (XsArrive ga)]) ++ [RWrite b_t (seq 0 (len b_t))]) ++ [ROf (XcArrive b_t)]) ++ [ROf (XcRead 0 b_r 0 (len b_t) true MClosed)].
(** The 408 is made, then given; the request comes, the 408 is sent, read,
    and its first octet used. *)
Definition early_ : list rev1 := given_ ++ [RTake 0 0].
Lemma given_conn : conn given_ = read_. Proof. vm_compute. reflexivity. Qed.
Lemma early_conn : conn early_ = read_. Proof. vm_compute. reflexivity. Qed.
Lemma early_labels : labels early_ = seq 0 (len b_t). Proof. vm_compute. reflexivity. Qed.
Lemma unsent_makes : makes unsent_ = map nothing_ (seq 0 (len b_t)). Proof. vm_compute. reflexivity. Qed.
Lemma some_b : 0 < len b_t. Proof. apply Nat.ltb_lt. vm_compute. reflexivity. Qed.
Lemma early_run d : In d both_ends -> exists b, RRun (std d) cl2 d early_ b.
Proof.
  intros I. destruct (read_both d I) as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite early_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold early_. constructor.
  - unfold given_. apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_write; [|apply length_seq|].
    + apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_of; [|reflexivity]. unfold unsent_. apply TRLinkHist.told_makes; [|intros p j _ E; discriminate E]. unfold wait_.
      apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_of; [|reflexivity]. apply (TRLinkHist.T_of []); [constructor|reflexivity].
    + apply Forall_forall. intros k J. apply in_seq in J. rewrite !makes_app, unsent_makes, !length_app, length_map, length_seq. lia.
  - rewrite given_conn. exists 0, 0, (len b_t), true, false. split; [vm_compute; now left|]. pose proof some_b. lia.
  - rewrite given_conn. apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Lemma early_made k x r1 : Made_at_ early_ k x r1 -> x = None /\ conn r1 = conn wait_.
Proof.
  intros M. assert (E : early_ = unsent_ ++ skipn (len unsent_) early_) by (vm_compute; reflexivity).
  pose proof (made_nth _ _ _ _ M) as N. assert (Ma : makes early_ = map nothing_ (seq 0 (len b_t))) by (vm_compute; reflexivity). rewrite Ma in N.
  assert (L : k < len b_t) by (rewrite <- (length_seq (len b_t) 0), <- (length_map nothing_); apply nth_error_Some; congruence).
  rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L) in N. injection N as <-. split; [reflexivity|].
  assert (M1 : Made_at_ early_ k None (wait_ ++ map (fun p => RMake (nothing_ p)) (seq 0 k))).
  { exists (map (fun p => RMake (nothing_ p)) (seq (S k) (len b_t - S k)) ++ skipn (len unsent_) early_). split.
    - rewrite E at 1. unfold unsent_ at 1. replace (len b_t) with (k + (1 + (len b_t - S k))) at 1 by lia. rewrite seq_app, map_app, seq_app, map_app. cbn [seq map]. replace (0 + k + 1) with (S k) by lia. rewrite <- !app_assoc. reflexivity.
    - rewrite makes_app, makes_makes, length_app, length_map, length_seq. reflexivity. }
  destruct (made_one _ _ _ _ _ _ M M1) as [_ ->]. rewrite conn_app, conn_makes. apply app_nil_r.
Qed.
Lemma early_contracts : Contracts (fun _ => 0) early_ /\ Made_by_answer early_ /\ Takes early_ 0 0.
Proof.
  assert (T : Takes early_ 0 0) by (unfold Takes, early_; apply in_or_app; right; now left).
  split; [split; [|split]|split; [|exact T]].
  - intros p n I. unfold Takes, early_ in I. apply in_app_or in I as [I|[I|[]]].
    + exfalso. unfold given_, unsent_, wait_ in I. repeat (apply in_app_or in I as [I|I]); try (destruct I as [I|[]]; discriminate I). apply in_map_iff in I as (x & E & _). discriminate E.
    + injection I as <- <-. exists 0, (len b_t). split; [vm_compute; now left|]. pose proof some_b. lia.
  - intros p k O. rewrite early_conn. unfold Octet in O. rewrite early_labels in O. assert (L : p < len b_t) by (rewrite <- (length_seq (len b_t) 0); apply nth_error_Some; congruence).
    unfold slot_of. change (gives_ (sevs read_)) with [(g0_, true, false)]. cbn [slot_ Nat.add]. change (ri_text g0_) with b_t. now rewrite (proj2 (Nat.ltb_lt _ _) L).
  - intros k x r1 M. destruct (early_made _ _ _ M) as [-> E]. rewrite E. split; [|reflexivity]. intros (y & _ & L). exfalso. vm_compute in L. lia.
  - intros k g r1 (p & x & _ & _ & _ & M) I. destruct (early_made _ _ _ M) as [_ E]. rewrite E in I. vm_compute in I. exact I.
Qed.
(** The NO.  Both ends at any level; the server is one that is independent
    and conforms in all that it does ([FSH1Early.Blind]). *)
Theorem no_any Ls Lc si ci : Formal si ci -> idle_of si <> WMake ->
  Blind Ls Lc si ci cl2 origin_idle read_ /\
  (forall rt b by_, conn rt = read_ -> RRun (std origin_idle) cl2 origin_idle rt b -> Contracts by_ rt -> Made_by_answer rt -> (exists p n, Takes rt p n) -> Viol (std origin_idle) cl2 origin_idle rt) /\
  exists rt, conn rt = read_ /\ Conf21 Ls Lc si ci cl2 origin_idle rt /\ Contracts (fun _ => 0) rt /\ Made_by_answer rt /\ (exists p n, Takes rt p n) /\ Viol (std origin_idle) cl2 origin_idle rt.
Proof.
  intros F Z. pose proof (formal_head _ _ F) as Hl. pose proof F as F'. apply formal_is in F' as (Zi & Hi & Ci).
  assert (C : Conf Ls Lc si ci cl2 origin_idle read_) by (destruct si as [z h]; cbn [idle_of head_of] in *; subst ci; apply read_conf; destruct Zi as [-> | [-> | ->]]; auto; now destruct Z).
  assert (Ba : Bare (sevs read_)) by (replace (sevs read_) with (sevs i0s_) by (vm_compute; reflexivity); exact i0s_bare).
  assert (St : Straight_ read_) by (vm_compute; reflexivity).
  assert (Bad : forall rt b by_, conn rt = read_ -> RRun (std origin_idle) cl2 origin_idle rt b -> Contracts by_ rt -> Made_by_answer rt -> (exists p n, Takes rt p n) -> Viol (std origin_idle) cl2 origin_idle rt).
  { intros rt b by_ E R (U & O & G) Mb (p & n & T). rewrite <- E in C, St. apply (duty_exact _ _ _ _ _ _ _ _ _ Hl C R St U O G). destruct (octet_there _ _ _ (solid_std origin_idle) _ _ R _ _ T) as (k & Oc). exists p, n, k. split; [exact T|]. split; [exact Oc|]. exact (read_unheard _ _ _ _ _ E R Mb _ _ _ T Oc). }
  split; [exact (bare_blind _ _ _ _ _ _ _ C Ba)|]. split; [exact Bad|]. destruct (early_run origin_idle (or_introl eq_refl)) as (b & R). destruct early_contracts as (K & Mb & T).
  exists early_. split; [exact early_conn|]. split; [split; [eauto|rewrite early_conn; exact C]|]. split; [exact K|]. split; [exact Mb|]. split; [eauto|]. exact (Bad _ _ _ early_conn R K Mb (ex_intro _ 0 (ex_intro _ 0 T))).
Qed.
(** So for servers, and not only for an execution. *)
Theorem no_server Ls Lc si ci : Formal si ci -> idle_of si <> WMake ->
  ~ FSServer.Servers1 Ls Lc si ci (fun c d t => forall rt b by_, conn rt = t -> RRun (std d) c d rt b -> Contracts by_ rt -> Made_by_answer rt -> ~ Viol (std d) c d rt).
Proof.
  intros F Z S. destruct (no_any Ls Lc si ci F Z) as (Bl & _ & rt & E & ((b & R) & _) & K & Mb & _ & V). exact (proj1 (proj1 (FSServer.servers1_is _ _ _ _ _)) S _ _ _ Bl rt b _ E R K Mb V).
Qed.

(** The guarantee, for servers. *)
Theorem servers_safe Ls Lc si ci : Formal si ci ->
  FSServer.Servers1 Ls Lc si ci (fun c d t => forall rt b by_, conn rt = t -> RRun (std d) c d rt b -> Contracts by_ rt -> Heard_make by_ rt -> ~ Viol (std d) c d rt).
Proof.
  intros F. apply FSServer.within_servers1. intros c d t C rt b by_ E R K H. rewrite <- E in C. exact (duty_safe _ _ _ _ F _ _ _ _ (conj (ex_intro _ b R) C) K H rt [] (eq_sym (app_nil_r _))).
Qed.

(** ** The conditions hold of something *)
(** They are met by a record of any connection that conforms under the
    strictest of the three readings, whatever reading is asked about. *)
Lemma some_there Ls Lc si ci c d t : Formal si ci -> (forall si', Formal si' ci -> Conf Ls Lc si' ci c d t) -> exists rt by_, conn rt = t /\ Conf21 Ls Lc si ci c d rt /\ Contracts by_ rt /\ Heard_make by_ rt /\ Made_since rt /\ forall p n, Takes rt p n <-> Filed_as t p n.
Proof.
  intros F C. assert (F' : Formal (mkS WMake HSent) ci) by (apply formal_is in F as (_ & _ & E); apply formal_is; cbn; auto).
  destruct (make_there Ls Lc _ _ F' c d t ltac:(discriminate) (C _ F')) as (rt & by_ & E & ((b & R) & _) & K & H & M & T). exists rt, by_. split; [exact E|]. split; [split; [eauto|rewrite E; exact (C _ F)]|]. auto.
Qed.
(** A request, its response, and every octet of it used: nothing is open. *)
Theorem used_safe Ls Lc si ci : Formal si ci -> exists rt by_, conn rt = normal_ /\ Conf21 Ls Lc si ci cl2 origin2 rt /\ Contracts by_ rt /\ Heard_make by_ rt /\ Made_since rt /\
  (forall p, p < len ok3 -> Takes rt p 0) /\ 0 < len ok3 /\ Safe (std origin2) cl2 origin2 rt.
Proof.
  intros F. destruct (conf_all Ls Lc si ci) as (_ & I). destruct (some_there Ls Lc si ci cl2 origin2 normal_ F (fun si' _ => proj1 (conf_all Ls Lc si' ci))) as (rt & by_ & E & C1 & K & H & M & T). exists rt, by_. do 5 (split; [assumption|]).
  split; [intros p L; apply T; exists 0, (len ok3), true, false; split; [unfold files_; apply in_flat_map; eexists; split; [exact I|now left]|lia]|]. split; [apply Nat.ltb_lt; vm_compute; reflexivity|].
  apply (duty_settled _ _ _ _ F _ _ _ _ C1 K H). rewrite E. apply settled_full. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. apply Nat.leb_le. vm_compute. reflexivity.
Qed.
(** And a prefix on which an end is still open, which is no desync: a HEAD,
    its header section written and read, and the server not yet shut. *)
Lemma open_conf Ls Lc si ci : Formal si ci -> Conf Ls Lc si ci cl_should origin_late FSEndEx.head8r.
Proof.
  intros F. apply (conf_front _ _ _ _ _ _ _ [XsShut]). change (FSEndEx.head8r ++ [XsShut]) with FSEndEx.head8o. apply formal_is in F as (_ & H & _).
  assert (C : Conf Ls Lc si ci cl_should origin_late head8s) by (destruct si as [z h]; cbn in H; subst h; apply head8s_conf; now right). destruct C as (K & S & _ & J).
  destruct FSEndEx.head8o_run as (b & R). assert (X : XRun cl_should origin_late FSEndEx.head8o (replay FSEndEx.head8o)) by (rewrite <- (xrun_state _ _ _ _ R); exact R). apply run_ends in X as (_ & _ & N).
  split; [replace (kevs FSEndEx.head8o) with (kevs head8s) by (vm_compute; reflexivity); exact K|]. split; [replace (sevs FSEndEx.head8o) with (sevs head8s) by (vm_compute; reflexivity); exact S|]. split; [exact N|].
  rewrite H in *. exact J.
Qed.
Theorem used_pending Ls Lc si ci : Formal si ci -> exists rt by_, conn rt = FSEndEx.head8r /\ Conf21 Ls Lc si ci cl_should origin_late rt /\ Contracts by_ rt /\ Heard_make by_ rt /\ Made_since rt /\
  (exists p n, Takes rt p n) /\ Pending (std origin_late) cl_should origin_late rt.
Proof.
  intros F. destruct (some_there Ls Lc si ci _ _ _ F (fun si' F' => open_conf Ls Lc si' ci F')) as (rt & by_ & E & C1 & K & H & M & T). exists rt, by_. do 5 (split; [assumption|]).
  destruct FSCandEx.head8r_state as (_ & _ & _ & (_ & U) & _). unfold FSCandEx.told in U. rewrite TRLinkHist.enrich_conn in U. split.
  - exists 0, 0. apply T. destruct FSEndEx.head8r_edge as (g & l & s & i & f & s' & _ & _ & J & _ & L). vm_compute in J. destruct J as [J|[]]. injection J as <- _ _. exists 0, HSDHead.z8, true, false. split; [vm_compute; now left|]. split; [lia|]. apply Nat.ltb_lt. vm_compute. reflexivity.
  - apply (duty_settled _ _ _ _ F _ _ _ _ C1 K H). rewrite E. exact U.
Qed.
