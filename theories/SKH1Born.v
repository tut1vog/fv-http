(** * SK-Q7-F6: what the counterexample of HTTP/1.1 needs of the source

    [SKH1Duty.no_any] supposes [Grounded]: what the server makes before an
    octet of a request has come is made for no request.  On [read_] the
    client has begun its request when the 408 is made, and the execution
    lets the octets be recorded as made for it.

    What is used of [Grounded]:
    - [read_exact]: on [read_] a desync is an octet that is used and was
      made for no request, and nothing else;
    - [unheard_enough]: of the two halves only the second is used, and of
      that only this: what is made when nothing of any request has come is
      made for none ([Unheard_none]);
    - [read_open]: without it there is a record that meets all the rest and
      is [Safe].  So on [read_] it cannot be left out.

    Where it comes from:
    - [same_views]: in [before_] the 408 is made before the client has begun
      any request; each end sees there just what it sees in [read_];
    - [local_desync]: so if the source is settled by what the server has
      seen ([Follows]), and never names a request that is not begun
      ([Names_begun]), then [read_] is a desync.  [local_none]: the source
      is none there.

    And without it:
    - [unborn_viol]: on any execution, conforming or not, an octet that is
      used for a request and was made before that request had begun is a
      desync, whatever the record says of its source;
    - [no_source]: so [before_] is a desync for every record in which the
      octets of the 408 exist when it is given; it conforms under the two
      readings, both ends at any level, and is of a server that is
      independent and always conforms.  No contract is supposed;
      [no_server_source]: the same for servers.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require HSDSd21 FSEnd21 TRLinkHist FSServer.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response HFUri HFDuplexEx HFMultiEx HFXPairEx HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRNeed TRBook TRHop TRDesync TRMade1 TRNumber TRLevel TRSafe TREnds TRCommon HFXHops HSDInterp HSDH1 HSDStraight HSDBound HSIdle HSRefuse FSEnd FSCand FSCandSide FSCandState FSHead FSLocal FSInterp FSOrder FSApart FSUse FSH1Early FSVerdictH1 SKH1Ends SKH1Duty.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Made before the request was begun *)
Lemma astray_viol c d rt b : RRun (std d) c d rt b -> Astray rt -> Viol (std d) c d rt.
Proof. intros R A. unfold Viol. rewrite (desync22_is (std d) c d rt). unfold FSEnd21.effective21. rewrite (HSDSd21.stray_astray _ _ _ _ R). now right. Qed.
Lemma run_prefix c d r1 r2 b : RRun (std d) c d (r1 ++ r2) b -> exists b1, RRun (std d) c d r1 b1.
Proof. intros R. exact (rrun_start c d _ _ _ R). Qed.
(** The source is of a request that was begun when the octet was made. *)
Lemma source_begun c d rt b k j r1 : RRun (std d) c d rt b -> Made_at_ rt k (Some j) r1 -> Begun1 j (conn r1).
Proof.
  intros R (r2 & -> & _). change (RMake (Some j) :: r2) with ([RMake (Some j)] ++ r2) in R. rewrite app_assoc in R. destruct (run_prefix _ _ _ _ _ R) as (b1 & R1).
  inversion R1 as [E|t b0 src R0 B E|t b0 v ks b' R0 S L F E|t b0 e b' R0 S W E|t b0 p n R0 F B E]; [destruct r1; discriminate E| | | |]; apply app_inj_tail in E as [-> E]; try discriminate E. injection E as ->. now apply B.
Qed.
Theorem unborn_viol c d rt b p n k src r1 : RRun (std d) c d rt b -> Takes rt p n -> Octet rt p k -> Made_at_ rt k src r1 -> ~ Begun1 n (conn r1) -> Viol (std d) c d rt.
Proof.
  intros R T O M N. apply (astray_viol _ _ _ _ R). exists p, n, k. split; [exact T|]. split; [exact O|]. unfold Right. rewrite (made_nth _ _ _ _ M). intros [= ->]. exact (N (source_begun _ _ _ _ _ _ _ R M)).
Qed.
Lemma made_there c d rt b p k : RRun (std d) c d rt b -> Octet rt p k -> exists src r1, Made_at_ rt k src r1.
Proof.
  intros R O. pose proof (labels_made _ _ _ _ _ _ R (nth_error_In _ _ O)) as L. destruct (nth_error (makes rt) k) as [src|] eqn:N; [|apply nth_error_None in N; lia]. destruct (nth_made _ _ _ N) as (r1 & M). eauto.
Qed.

(** ** The same crossing, one step earlier *)
Definition idled_ : xev := XsTake 0 (Idled (B "GET")) 0 0 Halted true.
Definition before_ : list xev := [idled_; XsAnswer 0 [g0_] true; XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsWrite b_t; XcArrive b_t; XcRead 0 b_r 0 (len b_t) true MClosed].
(** Neither end can tell it from [read_]. *)
Theorem same_views : sevs before_ = sevs read_ /\ kevs before_ = kevs read_ /\ firstn 2 before_ = [idled_; XsAnswer 0 [g0_] true] /\ begun (firstn 2 before_) = [].
Proof. repeat split. Qed.
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Local Ltac gives408 y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|];
  [split; [reflexivity|]; split; [reflexivity|]; exists (Idled (B "GET")), CClose; split; [reflexivity|]; split; [exists b_r, false; split; [reflexivity|]; split; [reflexivity|exact b_wrote]|]; split; [discriminate|]; split; [auto|]; split; [auto|]; split; [intros _ _; vm_compute; reflexivity|]; split; discriminate
  |split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; exists (Idled (B "GET")); split; [reflexivity|exact b_cut]].
Local Ltac writes y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|exists []; vm_compute; reflexivity]; split; [exists []; vm_compute; reflexivity|auto].
Lemma before_run : exists b, XRun cl2 origin_idle before_ b.
Proof.
  unfold before_, idled_. match goal with |- exists b, XRun ?c ?d _ b => assert (R : XRun c d [] jfresh) by constructor; let j := eval cbv in jfresh in change jfresh with j in R end.
  step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] _ eq_refl)|]. exact (E_idle origin_idle EOpen [] _ eq_refl I idle_get). }
  step_ (XsAnswer 0 [g0_] true). { gives408 (@nil Init.Byte.byte). }
  step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XsArrive ga). step_ (XsWrite b_t). { writes (@nil Init.Byte.byte). }
  step_ (XcArrive b_t). step_ (XcRead 0 b_r 0 (len b_t) true MClosed).
  { plain; [split; [now left|]; exists qa, [], CClose; split; [reflexivity|]; split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]; split; vm_compute; reflexivity
    |split; [reflexivity|]; split; [reflexivity|]; split; [vm_compute; lia|]; exists qa, []; split; vm_compute; reflexivity]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma before_base : Base LShould cl2 origin_idle before_.
Proof. pose proof (closed_run _ _ _ before_run) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Lemma before_bare : Bare (sevs before_).
Proof. replace (sevs before_) with (sevs i0s_) by (vm_compute; reflexivity). exact i0s_bare. Qed.
Theorem before_conf Ls Lc z h : Conf Ls Lc (mkS z h) CFiles cl2 origin_idle before_ <-> z = WAny \/ z = WFirst \/ z = WSend.
Proof.
  assert (S : sevs before_ = sevs i0s_) by (vm_compute; reflexivity). split; [intros (_ & (_ & _ & _ & _ & Z & _) & _); rewrite S in Z; exact (i0s_breaks _ Z)|].
  intros Z. apply bare_conf; [exact before_base|rewrite S; exact (i0s_keeps _ Z)|exact before_bare|intros n e _; exact I].
Qed.
Lemma formal_408 Ls Lc si ci t : (forall z h, Conf Ls Lc (mkS z h) CFiles cl2 origin_idle t <-> z = WAny \/ z = WFirst \/ z = WSend) -> Formal si ci -> idle_of si <> WMake -> Conf Ls Lc si ci cl2 origin_idle t.
Proof. intros H F Z. apply formal_is in F as (Zi & _ & Ci). destruct si as [z h]. cbn [idle_of] in *. subst ci. apply H. destruct Zi as [-> |[-> | ->]]; auto. now destruct Z. Qed.

(** ** Records with the octets made at one place *)
Definition at_once (f : nat -> option nat) (pre post : list rev1) (n : nat) : list rev1 := pre ++ map (fun p => RMake (f p)) (seq 0 n) ++ post.
Lemma once_makes f pre post n : makes pre = [] -> makes post = [] -> makes (at_once f pre post n) = map f (seq 0 n).
Proof. intros E1 E2. unfold at_once. rewrite !makes_app, E1, E2, makes_makes, app_nil_r. reflexivity. Qed.
Lemma once_made f pre post n k x r1 : makes pre = [] -> makes post = [] -> Made_at_ (at_once f pre post n) k x r1 -> k < n /\ x = f k /\ conn r1 = conn pre.
Proof.
  intros E1 E2 M. pose proof (made_nth _ _ _ _ M) as N. rewrite (once_makes _ _ _ _ E1 E2) in N.
  assert (L : k < n) by (rewrite <- (length_seq n 0), <- (length_map f); apply nth_error_Some; congruence). split; [exact L|].
  assert (M1 : Made_at_ (at_once f pre post n) k (f k) (pre ++ map (fun p => RMake (f p)) (seq 0 k))).
  { exists (map (fun p => RMake (f p)) (seq (S k) (n - S k)) ++ post). split.
    - unfold at_once. replace n with (k + (1 + (n - S k))) at 1 by lia. rewrite seq_app, map_app, seq_app, map_app. cbn [seq map]. replace (0 + k + 1) with (S k) by lia. rewrite <- !app_assoc. reflexivity.
    - rewrite makes_app, makes_makes, E1. cbn [app]. rewrite length_map, length_seq. reflexivity. }
  destruct (made_one _ _ _ _ _ _ M M1) as [-> ->]. split; [reflexivity|]. rewrite conn_app, conn_makes. apply app_nil_r.
Qed.

(** ** What is so of every record, with no word on the source *)
(** The octets of the 408 exist when it is given; then they were made when
    no request had begun. *)
Lemma before_made rt c d b : conn rt = before_ -> RRun (std d) c d rt b -> Made_by_answer rt -> forall p k src r1, Octet rt p k -> Made_at_ rt k src r1 -> begun (conn r1) = [].
Proof.
  intros E R Mb p k src r1 Oc M. assert (Lp : p < wrote_ (conn rt)) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in Oc; congruence).
  destruct (in_response (std d) c d (solid_std d) _ _ R _ Lp) as (g & _ & _ & _ & Ig & Lg). pose proof (Mb k g r1 (ex_intro _ p (ex_intro _ src (conj Oc (conj Ig (conj Lg M)))))) as N.
  rewrite E in Ig. destruct M as (r2 & E1 & _). rewrite E1, conn_app in E. set (t1 := conn r1) in *. clearbody t1. cbn [conn flat_map wire1 app] in E. change (flat_map wire1 r2) with (conn r2) in E.
  assert (X : t1 = firstn (len t1) before_) by (rewrite <- E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r; reflexivity). rewrite X in N |- *. destruct (len t1) as [|[|m]]; [reflexivity|reflexivity|].
  exfalso. apply N. change (firstn (S (S m)) before_) with (firstn 2 before_ ++ firstn m (skipn 2 before_)). rewrite gens_app. apply in_or_app. left. exact Ig.
Qed.
Theorem before_all rt c d b : conn rt = before_ -> RRun (std d) c d rt b -> Made_by_answer rt -> (exists p n, Takes rt p n) -> Viol (std d) c d rt.
Proof.
  intros E R Mb (p & n & T). destruct (octet_there _ _ _ (solid_std d) _ _ R _ _ T) as (k & Oc). destruct (made_there _ _ _ _ _ _ R Oc) as (src & r1 & M).
  apply (unborn_viol _ _ _ _ _ _ _ _ _ R T Oc M). unfold Begun1. rewrite (before_made _ _ _ _ E R Mb _ _ _ _ Oc M). cbn. lia.
Qed.
Definition born_ : list rev1 := at_once nothing_ [ROf idled_] ([ROf (XsAnswer 0 [g0_] true); ROf (XcStart 0 qa ga 0); ROf (XcWrite ga); ROf (XsArrive ga); RWrite b_t (seq 0 (len b_t)); ROf (XcArrive b_t); ROf (XcRead 0 b_r 0 (len b_t) true MClosed)] ++ [RTake 0 0]) (len b_t).
Lemma born_conn : conn born_ = before_. Proof. vm_compute. reflexivity. Qed.
Lemma born_run : exists b, RRun (std origin_idle) cl2 origin_idle born_ b.
Proof.
  destruct before_run as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite born_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold born_, at_once. rewrite !app_assoc. constructor.
  - repeat match goal with |- TRLinkHist.Told (_ ++ ?x :: ?y :: ?l) => change (x :: y :: l) with ([x] ++ y :: l); rewrite app_assoc end.
    apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_write; [|apply length_seq|].
    + do 4 (apply TRLinkHist.T_of; [|reflexivity]). apply TRLinkHist.told_makes; [|intros p j _ E; discriminate E]. apply (TRLinkHist.T_of []); [constructor|reflexivity].
    + apply Forall_forall. intros k J. apply in_seq in J. rewrite !makes_app, makes_makes, !length_app, length_map, length_seq. lia.
  - exists 0, 0, (len b_t), true, false. split; [vm_compute; now left|]. pose proof some_b. lia.
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Lemma born_by_answer : Made_by_answer born_.
Proof. intros k g r1 (p & x & _ & _ & _ & M) I. apply once_made in M as (_ & _ & E); [|vm_compute; reflexivity..]. rewrite E in I. vm_compute in I. exact I. Qed.
Lemma born_takes : Takes born_ 0 0.
Proof. unfold Takes, born_, at_once. rewrite !in_app_iff. right. right. right. now left. Qed.
(** The NO, and nothing is supposed of the source, nor of who uses what. *)
Theorem no_source Ls Lc si ci : Formal si ci -> idle_of si <> WMake ->
  Blind Ls Lc si ci cl2 origin_idle before_ /\
  (forall rt b, conn rt = before_ -> RRun (std origin_idle) cl2 origin_idle rt b -> Made_by_answer rt -> (exists p n, Takes rt p n) -> Viol (std origin_idle) cl2 origin_idle rt) /\
  exists rt, conn rt = before_ /\ Conf21 Ls Lc si ci cl2 origin_idle rt /\ Made_by_answer rt /\ (exists p n, Takes rt p n) /\ Viol (std origin_idle) cl2 origin_idle rt.
Proof.
  intros F Z. pose proof (formal_408 Ls Lc si ci before_ (before_conf Ls Lc) F Z) as C. split; [exact (bare_blind _ _ _ _ _ _ _ C before_bare)|]. split; [intros rt b E R; exact (before_all _ _ _ _ E R)|].
  destruct born_run as (b & R). assert (T : exists p n, Takes born_ p n) by (exists 0, 0; exact born_takes). exists born_. split; [exact born_conn|]. split; [split; [eauto|rewrite born_conn; exact C]|]. split; [exact born_by_answer|]. split; [exact T|]. exact (before_all _ _ _ _ born_conn R born_by_answer T).
Qed.
Theorem no_server_source Ls Lc si ci : Formal si ci -> idle_of si <> WMake ->
  ~ FSServer.Servers1 Ls Lc si ci (fun c d t => forall rt b, conn rt = t -> RRun (std d) c d rt b -> Made_by_answer rt -> ~ Viol (std d) c d rt).
Proof.
  intros F Z S. destruct (no_source Ls Lc si ci F Z) as (Bl & _ & rt & E & ((b & R) & _) & Mb & _ & V). exact (proj1 (proj1 (FSServer.servers1_is _ _ _ _ _)) S _ _ _ Bl rt b E R Mb V).
Qed.

(** ** What [read_] needs of the source *)
Lemma read_ends : ~ Desync (cand_deeds (std origin_idle) cl2 origin_idle read_) /\ FSThree.alike1 read_ /\ Ends2 read_.
Proof. refine (conf_fine LMust LMust (mkS WSend HSent) CFiles cl2 origin_idle read_ eq_refl _ _); [vm_compute; reflexivity|apply read_conf; auto]. Qed.
Theorem read_exact rt b : conn rt = read_ -> RRun (std origin_idle) cl2 origin_idle rt b ->
  (Viol (std origin_idle) cl2 origin_idle rt <-> exists p n k, Takes rt p n /\ Octet rt p k /\ nth_error (makes rt) k = Some None).
Proof.
  intros E R. rewrite (viol_is _ _ _ _ R) by (rewrite E; exact (proj1 read_ends)). assert (One : forall j t2 r1, conn rt = conn r1 ++ t2 -> Begun1 j (conn r1) -> j = 0).
  { intros j t2 r1 E1 L. unfold Begun1 in L. assert (X : len (begun (conn rt)) = 1) by (rewrite E; vm_compute; reflexivity). rewrite E1, begun_app, length_app in X. lia. }
  split; intros (p & n & k & T & O & N); exists p, n, k; (split; [exact T|]); (split; [exact O|]).
  - destruct (made_there _ _ _ _ _ _ R O) as (src & r1 & M). pose proof (made_nth _ _ _ _ M) as Nk. destruct src as [j|]; [|exact Nk]. exfalso. apply N. unfold Right. rewrite Nk.
    pose proof (source_begun _ _ _ _ _ _ _ R M) as Bj. destruct M as (r2 & E1 & _). rewrite (One j (conn r2) r1); [|rewrite E1, conn_app; reflexivity|exact Bj].
    destruct (takes_ok _ _ _ _ _ _ _ R T) as (_ & Bn). rewrite (One n [] rt); [reflexivity|now rewrite app_nil_r|exact Bn].
  - unfold Right. rewrite N. discriminate.
Qed.
(** The half of [Grounded] that is used, and no more of it. *)
Definition Unheard_none (rt : list rev1) : Prop := forall k src r1, Made_at_ rt k src r1 -> (forall j, ~ Reached j (conn r1)) -> src = None.
Lemma grounded_unheard by_ rt : Grounded by_ rt -> Unheard_none rt.
Proof. intros G k src r1 M N. exact (proj2 (G _ _ _ M) (N _)). Qed.
Lemma read_made rt c d b : conn rt = read_ -> RRun (std d) c d rt b -> Made_by_answer rt -> forall p k src r1, Octet rt p k -> Made_at_ rt k src r1 -> ins ToServer (conn r1) = [] /\ (sevs (conn r1) = [] \/ sevs (conn r1) = [idled_]).
Proof.
  intros E R Mb p k src r1 Oc M. assert (Lp : p < wrote_ (conn rt)) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in Oc; congruence).
  destruct (in_response (std d) c d (solid_std d) _ _ R _ Lp) as (g & _ & _ & _ & Ig & Lg). pose proof (Mb k g r1 (ex_intro _ p (ex_intro _ src (conj Oc (conj Ig (conj Lg M)))))) as N.
  rewrite E in Ig. destruct M as (r2 & E1 & _). rewrite E1, conn_app in E. set (t1 := conn r1) in *. clearbody t1. cbn [conn flat_map wire1 app] in E. change (flat_map wire1 r2) with (conn r2) in E.
  assert (X : t1 = firstn (len t1) read_) by (rewrite <- E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r; reflexivity). rewrite X in N |- *. destruct (len t1) as [|[|[|[|m]]]]; [split; [reflexivity|now left]|split; [reflexivity|now left]|split; [reflexivity|now left]|split; [reflexivity|now right]|].
  exfalso. apply N. change (firstn (S (S (S (S m)))) read_) with (firstn 4 read_ ++ firstn m (skipn 4 read_)). rewrite gens_app. apply in_or_app. left. exact Ig.
Qed.
Lemma read_none rt b : conn rt = read_ -> RRun (std origin_idle) cl2 origin_idle rt b -> (exists p n, Takes rt p n) -> (forall p k src r1, Octet rt p k -> Made_at_ rt k src r1 -> src = None) -> Viol (std origin_idle) cl2 origin_idle rt.
Proof.
  intros E R (p & n & T) H. apply (read_exact _ _ E R). destruct (octet_there _ _ _ (solid_std origin_idle) _ _ R _ _ T) as (k & O). destruct (made_there _ _ _ _ _ _ R O) as (src & r1 & M).
  exists p, n, k. split; [exact T|]. split; [exact O|]. rewrite (made_nth _ _ _ _ M). now rewrite (H _ _ _ _ O M).
Qed.
Theorem unheard_enough rt b : conn rt = read_ -> RRun (std origin_idle) cl2 origin_idle rt b -> Made_by_answer rt -> Unheard_none rt -> (exists p n, Takes rt p n) -> Viol (std origin_idle) cl2 origin_idle rt.
Proof.
  intros E R Mb U T. apply (read_none _ _ E R T). intros p k src r1 O M. apply (U _ _ _ M). intros j (y & _ & L). rewrite (proj1 (read_made _ _ _ _ E R Mb _ _ _ _ O M)) in L. cbn in L. lia.
Qed.
(** The other record: all the rest holds, and it is [Safe]. *)
Definition first_ : nat -> option nat := fun _ => Some 0.
Definition meant_ : list rev1 := at_once first_ [ROf (XcStart 0 qa ga 0); ROf (XcWrite ga); ROf idled_] ([ROf (XsAnswer 0 [g0_] true); ROf (XsArrive ga); RWrite b_t (seq 0 (len b_t)); ROf (XcArrive b_t); ROf (XcRead 0 b_r 0 (len b_t) true MClosed)] ++ [RTake 0 0]) (len b_t).
Lemma meant_conn : conn meant_ = read_. Proof. vm_compute. reflexivity. Qed.
Lemma meant_run : exists b, RRun (std origin_idle) cl2 origin_idle meant_ b.
Proof.
  destruct (read_both origin_idle (or_introl eq_refl)) as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite meant_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold meant_, at_once. rewrite !app_assoc. constructor.
  - repeat match goal with |- TRLinkHist.Told (_ ++ ?x :: ?y :: ?l) => change (x :: y :: l) with ([x] ++ y :: l); rewrite app_assoc end.
    apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_of; [|reflexivity]. apply TRLinkHist.T_write; [|apply length_seq|].
    + do 2 (apply TRLinkHist.T_of; [|reflexivity]). apply TRLinkHist.told_makes; [|intros p j _ [= <-]; apply Nat.ltb_lt; vm_compute; reflexivity].
      apply (TRLinkHist.T_of [ROf (XcStart 0 qa ga 0); ROf (XcWrite ga)]); [|reflexivity]. apply (TRLinkHist.T_of [ROf (XcStart 0 qa ga 0)]); [|reflexivity]. apply (TRLinkHist.T_of []); [constructor|reflexivity].
    + apply Forall_forall. intros k J. apply in_seq in J. rewrite !makes_app, makes_makes, !length_app, length_map, length_seq. lia.
  - exists 0, 0, (len b_t), true, false. split; [vm_compute; now left|]. pose proof some_b. lia.
  - apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
Theorem read_open Ls Lc si ci : Formal si ci -> idle_of si <> WMake -> exists rt, conn rt = read_ /\ Conf21 Ls Lc si ci cl2 origin_idle rt /\ Uses_own rt /\ Own_slot (fun _ => 0) rt /\
  (forall k src r1, Made_at_ rt k src r1 -> Reached 0 (conn r1) -> src = Some 0) /\ Made_by_answer rt /\ (exists p n, Takes rt p n) /\ ~ Unheard_none rt /\ Safe (std origin_idle) cl2 origin_idle rt.
Proof.
  intros F Z. pose proof (formal_408 Ls Lc si ci read_ (read_conf Ls Lc) F Z) as C. destruct meant_run as (b & R). exists meant_. split; [exact meant_conn|]. split; [split; [eauto|rewrite meant_conn; exact C]|].
  assert (Mm : makes meant_ = map first_ (seq 0 (len b_t))) by (apply once_makes; vm_compute; reflexivity). assert (Lm : labels meant_ = seq 0 (len b_t)) by (vm_compute; reflexivity).
  assert (Tm : forall p n, Takes meant_ p n -> p = 0 /\ n = 0).
  { intros p n I. unfold Takes, meant_, at_once in I. rewrite !in_app_iff in I. destruct I as [I|[I|[I|I]]]; [cbn in I; intuition discriminate|apply in_map_iff in I as (x & E & _); discriminate E|cbn in I; intuition discriminate|]. destruct I as [I|[]]. injection I as <- <-. auto. }
  split; [intros p n I; destruct (Tm _ _ I) as [-> ->]; exists 0, (len b_t); split; [vm_compute; now left|]; pose proof some_b; lia|].
  split.
  { intros p k O. rewrite meant_conn. unfold Octet in O. rewrite Lm in O. assert (L : p < len b_t) by (rewrite <- (length_seq (len b_t) 0); apply nth_error_Some; congruence).
    unfold slot_of. change (gives_ (sevs read_)) with [(g0_, true, false)]. cbn [slot_ Nat.add]. change (ri_text g0_) with b_t. now rewrite (proj2 (Nat.ltb_lt _ _) L). }
  split; [intros k x r1 M _; apply once_made in M as (_ & -> & _); [reflexivity|vm_compute; reflexivity..]|].
  split; [intros k g r1 (p & x & _ & _ & _ & M) I; apply once_made in M as (_ & _ & E); [|vm_compute; reflexivity..]; rewrite E in I; vm_compute in I; exact I|].
  split; [exists 0, 0; unfold Takes, meant_, at_once; rewrite !in_app_iff; right; right; right; now left|]. split.
  { intros U. assert (N : nth_error (makes meant_) 0 = Some (Some 0)) by (rewrite Mm; vm_compute; reflexivity). destruct (nth_made _ _ _ N) as (r1 & M). pose proof M as M'. apply once_made in M' as (_ & _ & E); [|vm_compute; reflexivity..].
    discriminate (U _ _ _ M ltac:(rewrite E; intros j (y & _ & L); vm_compute in L; lia)). }
  split.
  - intros V. apply (read_exact _ _ meant_conn R) in V as (p & n & k & _ & _ & N). rewrite Mm, nth_error_map in N. destruct (nth_error (seq 0 (len b_t)) k); discriminate N.
  - rewrite meant_conn. apply settled_full. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. apply Nat.leb_le. vm_compute. reflexivity.
Qed.

(** ** A source that is settled by what the server has seen *)
Definition Follows (f : list xev -> option nat) (rt : list rev1) : Prop := forall k src r1, Made_at_ rt k src r1 -> src = f (sevs (conn r1)).
Definition Names_begun (d : scfg) (f : list xev -> option nat) : Prop := forall c t b j, XRun c d t b -> f (sevs t) = Some j -> Begun1 j t.
Lemma local_none f : Names_begun origin_idle f -> f [] = None /\ f [idled_] = None.
Proof.
  intros N. assert (G : forall n, begun (firstn n before_) = [] -> f (sevs (firstn n before_)) = None).
  { intros n B. destruct before_run as (b & R). rewrite <- (firstn_skipn n before_) in R. apply (proj2 (run_std _ _ _ _)) in R. destruct (whole_front _ _ _ _ _ _ R) as (b1 & R1). apply (proj1 (run_std _ _ _ _)) in R1.
    destruct (f (sevs (firstn n before_))) as [j|] eqn:E; [|reflexivity]. pose proof (N _ _ _ _ R1 E) as L. unfold Begun1 in L. rewrite B in L. cbn in L. lia. }
  split; [exact (G 0 eq_refl)|exact (G 1 eq_refl)].
Qed.
Theorem local_desync f rt b : Names_begun origin_idle f -> Follows f rt -> conn rt = read_ -> RRun (std origin_idle) cl2 origin_idle rt b -> Made_by_answer rt -> (exists p n, Takes rt p n) -> Viol (std origin_idle) cl2 origin_idle rt.
Proof.
  intros N Fo E R Mb T. destruct (local_none _ N) as [N0 N1]. apply (read_none _ _ E R T). intros p k src r1 O M. rewrite (Fo _ _ _ M). destruct (proj2 (read_made _ _ _ _ E R Mb _ _ _ _ O M)) as [-> | ->]; assumption.
Qed.
