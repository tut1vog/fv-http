(** * FS-IV, FS63, FS64, FS67 and FS68 for HTTP/1.1: answers that do not
      depend on what has not come, and what that adds to conformance

    No sentence of RFC 9110 or RFC 9112 is that of RFC 9113 §8.1.  What
    independence says here is a reading, and its standing is open
    (docs/fs-iv.md).

    - [early_pair]: the same header section has come and nothing of the
      content; the contents differ; and what the event [XsHead] names of a
      content may differ as well.  The server has seen the same, answers in
      all, and all conform under every reading.  An independent server does
      in one what it does in the other;
    - [peeks_dependent]: the server that answers only if the content that
      the client has yet to send is the one and not the other;
      [label_leak]: and one that goes by its own events alone
      ([FSLocal.sevs]) and looks all the same, through the name of the
      request.  So the rule is on [FSH1Seen.seen1];
    - [unread_counts]: the contents have come and no act has taken them
      up: then a server may go by them and is independent.  Not yet come
      and not yet read are two things;
    - [no_trace_property1].

    What it adds.  The duty of RFC 9110 §9.3.2 on an actual HEAD is not one
    that the server can check by what it has ([FSApart.head_not_local]).
    One execution may keep it by luck; a server that always keeps it has to
    keep it in every execution that looks the same:

    - [Blind]: a conforming connection of which every moment has the duty on
      HEAD in all that the server could be in;
    - [blind_exact]: these are the connections of the servers that are
      independent and always conform, and a claim on those servers is a claim
      on these;
    - [known_blind]: without the duty on HEAD there is no difference;
      [bare_blind]: nor for a server that keeps H₂;
    - [hex_not_blind]: with it there is: "HE" has come, the 408 has
      content, and the method turns out to be HEX and not HEAD.  It conforms
      and no such server has it.  [head8s_blind]: and H₂ is more than it
      takes;
    - [blind_used]: every reading and level has one with an answer before
      the content, and a whole exchange; [formal_no_blind]: and the desync
      of SD 2.0 under the formal readings is in one: it does not come from
      servers that look ahead.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFExpectEx HFExpectConnEx HFSwitchEx HFXRun HFXEvents HFXInst HFXPairEx HFXOctets HFXOctetsEx QARead QAKeep QARecv QABound HSIdle HSRefuse TRSettled TREnds TRBook TRSafe TRSurplusEx TRCommon TRHop TRCheck TRDesync HXWrite HXReply TRHistEx TRHistPart HXOrderEx TRHistRsp TRStandard TRNeed HSDOne HSDInterp HSDZero HSDLate HSDH1 HSDWireSem FSHead FSLocal FSInterp FSOrder FSApart FSUse FSEarly FSH1Seen.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation V := view1.

(** ** Two requests with one header section *)
Definition body_ (x : bool) : bytes := if x then B "xy" else B "zw".
Definition q_ (x : bool) : request := mkRequest (B "POST") (B "/") (1, 1) (req_fields q_e) (body_ x) [].
Definition ge_ : rinst := mkRinst 0 0 ok3_r ok3 0.
(** [x]: what the client will send; [l]: what the event names. *)
Definition two_ (x l : bool) : list xev := [XcStart 0 (q_ x) (hd_e ++ body_ x) 0; XcWrite (hd_e ++ body_ x); XsArrive hd_e; XsHead 0 (q_ l)].
Definition unread_ (x : bool) : list xev := two_ x x ++ [XsArrive (body_ x)].
Definition answer_ : list xev := [XsEarly ge_ false; XsWrite ok3].
Lemma fine_ x : Fine (q_ x). Proof. destruct x; apply fine; vm_compute; reflexivity. Qed.
Lemma head_ x : HeadOf hd_e (q_ x).
Proof. destruct head_e1 as (x1 & H & A). exists x1. destruct x; exact (conj H A). Qed.
Local Ltac begun x l := assert (R : XRun cl2 oe [] jfresh) by apply XR_here; unfold jfresh, cfresh, sfresh in R; unfold two_, answer_;
  step (XcStart 0 (q_ x) (hd_e ++ body_ x) 0); [match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_start c d k s (q_ x) _ _ _ (fine_ x) _ _ _) end; yes|];
  step (XcWrite (hd_e ++ body_ x)); [side|]; step (XsArrive hd_e); [side|];
  step (XsHead 0 (q_ l)); [plain; [split; [reflexivity|split; [reflexivity|exact (head_ l)]]|exact (fin_same _ _ _ _)|split; reflexivity]|].
Local Ltac early l := step (XsEarly ge_ false);
  [plain; [do 4 (split; [reflexivity|]); exists (q_ l), CKeep; split; [reflexivity|]; split; [exact u200|]; split; [discriminate|]; split; [intros E; discriminate E|]; split; [intros E; discriminate E|intros E; discriminate E]
    |exact (fin_same _ _ _ _)|do 5 (split; [reflexivity|]); exists (q_ l); split; [reflexivity|]; exact (Cut_cons _ _ _ _ _ _ u200 (Cut_nil _))]|].
Lemma two_run x l : exists b, XRun cl2 oe (two_ x l ++ answer_) b.
Proof. destruct x, l; match goal with |- exists b, XRun _ _ (two_ ?x ?l ++ _) _ => begun x l; early l end; step (XsWrite ok3); [side| |side| |side| |side|]; match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end. Qed.
Lemma unread_run x : exists b, XRun cl2 oe (unread_ x ++ answer_) b.
Proof.
  unfold unread_. rewrite <- app_assoc. destruct x; match goal with |- exists b, XRun _ _ (two_ ?x ?l ++ _) _ => begun x l; step (XsArrive (body_ x)); [side|]; early l end; step (XsWrite ok3); [side| |side|];
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma early_conf Ls Lc si ci t : (exists b, XRun cl2 oe t b) -> forallb (fun e => match e with XsTake _ _ _ _ _ _ | XcRead _ _ _ _ _ _ => false | _ => true end) t = true -> Conf Ls Lc si ci cl2 oe t /\ Bare (sevs t).
Proof.
  intros R F. pose proof (closed_run _ _ _ R) as X. destruct si as [z h]. rewrite forallb_forall in F.
  assert (Ba : Bare (sevs t)) by (intros g h1 en a z0 md b h2 _ E; exfalso; assert (I0 : In (XsTake (ri_group g) en a z0 md b) (sevs t)) by (rewrite E; apply in_or_app; right; now left); apply filter_In in I0 as (I0 & _); discriminate (F _ I0)).
  split; [|exact Ba]. apply bare_conf; [|apply (no_idle _ _ _ (local_of _ _ _ X)); intros j m a e md b I0; apply filter_In in I0 as (I0 & _); discriminate (F _ I0)|exact Ba|].
  - apply base_of; try exact I; [exact X|reflexivity|]. intros n e N a E. pose proof (F e (nth_error_In _ _ N)) as Fe. rewrite replay_snoc in E. unfold xapply in E. cbn [snd] in E. apply (f_equal (@List.length _)) in E. rewrite length_app in E. cbn [List.length] in E. destruct e; try discriminate Fe; cbn [sapply s_log] in E; lia.
  - apply quiet_client, forallb_forall. intros e I0. apply filter_In in I0 as (I0 & _). specialize (F e I0). destruct e; try discriminate F; reflexivity.
Qed.
Theorem early_pair : (forall Ls Lc si ci x l, Conf Ls Lc si ci cl2 oe (two_ x l ++ answer_)) /\
  (forall x l x' l', seen1 (two_ x l) = seen1 (two_ x' l')) /\ came (seen1 (two_ true true)) = hd_e /\ req_body (q_ true) <> req_body (q_ false) /\
  forall B, Serving (V oe) B -> Independent (V oe) B -> forall x l x' l', B (two_ x l) -> B (two_ x' l') -> (B (two_ x l ++ answer_) <-> B (two_ x' l' ++ answer_)).
Proof.
  assert (S : forall x l x' l', seen1 (two_ x l) = seen1 (two_ x' l')) by (intros [] [] [] []; reflexivity).
  split; [intros Ls Lc si ci x l; exact (proj1 (early_conf Ls Lc si ci _ (two_run x l) ltac:(destruct x, l; reflexivity)))|]. split; [exact S|]. split; [reflexivity|]. split; [discriminate|].
  assert (G : forall B, Serving (V oe) B -> Independent (V oe) B -> forall x l x' l', B (two_ x l) -> B (two_ x' l') -> B (two_ x l ++ answer_) -> B (two_ x' l' ++ answer_)).
  { intros B Sv Id x l x' l' H1 H2 H. apply (same_acts (V oe) (view1_lawful oe) B Sv Id _ _ answer_ answer_ H1 H2 (S x l x' l') eq_refl eq_refl eq_refl H). destruct (two_run x' l') as (b & R). exists cl2, b. exact R. }
  intros B Sv Id x l x' l' H1 H2. split; apply G; assumption.
Qed.

(** ** Servers that look *)
Definition is_early (e : xev) : bool := match e with XsEarly _ _ => true | _ => false end.
Definition is_xy (q : request) : bool := bytes_eqb (req_body q) (B "xy").
Definition asks_xy (t : list xev) : bool := existsb (fun e => match e with XcStart _ q _ _ => is_xy q | _ => false end) t.
Definition names_xy (t : list xev) : bool := existsb (fun e => match e with XsHead _ q => is_xy q | _ => false end) t.
Lemma early_acts : forall e, is_early e = true -> act1 e = true. Proof. intros []; try discriminate; reflexivity. Qed.
Lemma two_runs1 x l : runs1 oe (two_ x l ++ [XsEarly ge_ false]).
Proof. destruct (two_run x l) as (b & R). apply (runs1_front oe _ [XsWrite ok3]). exists cl2, b. rewrite <- app_assoc. exact R. Qed.
Theorem peeks_dependent : let B := looks (V oe) is_early asks_xy in Serving (V oe) B /\ B (two_ true true) /\ B (two_ false true) /\ B (two_ true true ++ [XsEarly ge_ false]) /\ ~ B (two_ false true ++ [XsEarly ge_ false]) /\ ~ Independent (V oe) B.
Proof. apply (looks_dependent (V oe) (view1_lawful oe)); first [exact early_acts|apply two_runs1|reflexivity]. Qed.
(** The same events of its own, the same answers; and still it looks. *)
Theorem label_leak : let B := looks (V oe) is_early names_xy in Serving (V oe) B /\ (forall h h', B h -> runs1 oe h' -> sevs h' = sevs h -> B h') /\
  B (two_ true true ++ [XsEarly ge_ false]) /\ B (two_ false false) /\ ~ B (two_ false false ++ [XsEarly ge_ false]) /\ ~ Independent (V oe) B.
Proof.
  intros B. destruct (looks_dependent (V oe) (view1_lawful oe) is_early names_xy (two_ true true) (two_ false false) (XsEarly ge_ false)) as (A1 & _ & A3 & A4 & A5 & A6); try first [exact early_acts|apply two_runs1|reflexivity].
  split; [exact A1|]. split; [|auto]. intros h h' (_ & P) R E. split; [exact R|]. intros a e b Eh K. cbn [V view1 v_ev] in *.
  assert (Se : server_ev e = true) by (destruct e; try discriminate K; reflexivity). assert (N : forall t, names_xy t = names_xy (sevs t)).
  { intros t. unfold names_xy, sevs. induction t as [|y t IH]; [reflexivity|]. cbn [existsb filter]. rewrite IH. destruct (server_ev y) eqn:Y; [reflexivity|]. destruct y; try discriminate Y; reflexivity. }
  subst h'. rewrite sevs_app in E. unfold sevs at 2 in E. cbn [filter] in E. rewrite Se in E. symmetry in E. destruct (part_split _ _ _ _ _ E) as (a' & b' & -> & Ea & _). rewrite N. replace (sevs a) with (sevs a') by exact Ea. rewrite <- N. exact (P a' e b' eq_refl K).
Qed.
Corollary no_trace_property1 : ~ exists P : list xev -> Prop, forall B, Serving (V oe) B -> (Independent (V oe) B <-> forall h, B h -> P h).
Proof. destruct peeks_dependent as (S & _ & _ & _ & _ & N). exact (no_trace_property (V oe) (view1_lawful oe) _ S N). Qed.
(** The contents have come and nothing has read them. *)
Theorem unread_counts : s_in (snd (replay (unread_ true))) = hd_e ++ B "xy" /\ s_in (snd (replay (unread_ false))) = hd_e ++ B "zw" /\
  exists B, Serving (V oe) B /\ Independent (V oe) B /\ B (unread_ true) /\ B (unread_ false) /\ B (unread_ true ++ [XsEarly ge_ false]) /\ ~ B (unread_ false ++ [XsEarly ge_ false]) /\ ~ Read_only (V oe) B.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  assert (R : forall x, runs1 oe (unread_ x ++ [XsEarly ge_ false])) by (intros x; destruct (unread_run x) as (b & R); apply (runs1_front oe _ [XsWrite ok3]); exists cl2, b; rewrite <- app_assoc; exact R).
  apply (arrived_counts (V oe) (view1_lawful oe)); [exact (R true)|exact (R false)|reflexivity|vm_compute; reflexivity|vm_compute; discriminate].
Qed.

(** ** What it adds to conformance *)
Definition Blind Ls Lc si ci c d t : Prop := Conf Ls Lc si ci c d t /\ forall a b h, t = a ++ b -> runs1 d h -> seen1 h = seen1 a -> HeadJoint (head_of si) h.
(** A server that always conforms, and is independent. *)
Definition Kept Ls si d (B : list xev -> Prop) : Prop := Good (V d) (duty1 Ls si d) B.
Lemma blind_is Ls Lc si ci c d t : Blind Ls Lc si ci c d t <-> XRun c d t (replay t) /\ ClientConf Lc ci c (kevs t) /\ Always (V d) (Shadow (V d) (duty1 Ls si d)) t.
Proof.
  split.
  - intros (C & H). split; [exact (conf_run _ _ _ _ _ _ _ C)|]. split; [exact (proj1 C)|]. intros a b E h R S. split; [|exact (H a b h E R S)].
    apply (conf_blind Ls si d a h R S). rewrite E in C. exact (proj1 (proj2 (conf_front _ _ _ _ _ _ _ _ C))).
  - intros (X & K & A). destruct (A t [] (eq_sym (app_nil_r t)) t (ex_intro _ c (ex_intro _ _ X)) eq_refl) as (S & J). split; [|intros a b h E R Q; exact (proj2 (A a b E h R Q))].
    split; [exact K|]. split; [exact S|]. split; [exact (proj2 (proj2 (proj1 (run_ends _ _ _) X)))|exact J].
Qed.
Theorem blind_exact Ls Lc si ci d (P : ccfg -> list xev -> Prop) :
  ((forall B, Kept Ls si d B -> forall c t b, B t -> XRun c d t b -> ClientConf Lc ci c (kevs t) -> P c t) <-> forall c t, Blind Ls Lc si ci c d t -> P c t) /\
  ((forall B, Kept Ls si d B -> One_way (V d) B -> forall c t b, B t -> XRun c d t b -> ClientConf Lc ci c (kevs t) -> P c t) <-> forall c t, Blind Ls Lc si ci c d t -> P c t).
Proof.
  destruct (over_exact (V d) (view1_lawful d) (duty1 Ls si d) (fun t => forall c b, XRun c d t b -> ClientConf Lc ci c (kevs t) -> P c t) (duty1_stable Ls si d)) as [O1 O2].
  assert (S : (forall t, v_run (V d) t -> Always (V d) (Shadow (V d) (duty1 Ls si d)) t -> forall c b, XRun c d t b -> ClientConf Lc ci c (kevs t) -> P c t) <-> forall c t, Blind Ls Lc si ci c d t -> P c t).
  { split.
    - intros H c t Bl. apply blind_is in Bl as (X & K & A). exact (H t (ex_intro _ c (ex_intro _ _ X)) A c _ X K).
    - intros H t _ A c b X K. apply H, blind_is. pose proof (xrun_state _ _ _ _ X) as E. subst b. auto. }
  split; rewrite <- S; [rewrite <- O1|rewrite <- O2]; split; intros H; intros; eapply H; eassumption.
Qed.
Corollary blind_served Ls Lc si ci c d t : Blind Ls Lc si ci c d t <-> Conf Ls Lc si ci c d t /\ exists B, Kept Ls si d B /\ One_way (V d) B /\ B t.
Proof.
  split.
  - intros Bl. split; [exact (proj1 Bl)|]. apply blind_is in Bl as (X & _ & A). exact (served (V d) (view1_lawful d) _ t (duty1_stable Ls si d) (ex_intro _ c (ex_intro _ _ X)) A).
  - intros (C & B & G & _ & H). apply blind_is. split; [exact (conf_run _ _ _ _ _ _ _ C)|]. split; [exact (proj1 C)|]. exact (proj2 (served_only (V d) (view1_lawful d) _ B t G H)).
Qed.
Theorem known_blind Ls Lc si ci c d t : head_of si = HKnown \/ head_of si = HBare -> (Blind Ls Lc si ci c d t <-> Conf Ls Lc si ci c d t).
Proof. intros H. split; [intros (C & _); exact C|]. intros C. split; [exact C|]. intros a b h _ _ _. destruct H as [-> | ->]; exact I. Qed.
Theorem bare_blind Ls Lc si ci c d t : Conf Ls Lc si ci c d t -> Bare (sevs t) -> Blind Ls Lc si ci c d t.
Proof.
  intros C Ba. split; [exact C|]. intros a b h -> R E. assert (Ba0 : Bare (sevs a)).
  { intros g h1 en x z md y h2 I0 E0. apply (Ba g h1 en x z md y (h2 ++ sevs b)); [rewrite sevs_app; unfold gens in *; rewrite flat_map_app; apply in_or_app; now left|rewrite sevs_app, E0, <- app_assoc; reflexivity]. }
  apply runs1_replay in R as (c' & R). pose proof (bare_made _ _ _ R (bare_shown _ _ (eq_sym E) Ba0)) as W. destruct (head_of si); try exact I; [exact (wire_sent _ W)|exact W].
Qed.

(** *** Where there is a difference *)
Theorem hex_not_blind Ls Lc z h ci : h = HSent \/ h = HMade -> Conf Ls Lc (mkS z h) ci cl_should origin_late (ask_ hex) /\ ~ Blind Ls Lc (mkS z h) ci cl_should origin_late (ask_ hex).
Proof.
  intros Hh. split; [apply ask_hex_conf; destruct Hh as [-> | ->]; discriminate|]. intros (_ & H). destruct (ask_run s_HEAD ltac:(now left)) as (b & R).
  specialize (H (ask_ hex) [] (ask_ s_HEAD) (eq_sym (app_nil_r _)) (ex_intro _ cl_should (ex_intro _ b R)) ltac:(unfold seen1; now rewrite ask_same)). destruct Hh as [-> | ->]; cbn [head_of HeadJoint] in H; [exact (head_not_sent H)|exact (head_not_sent (wire_sent _ H))].
Qed.
Lemma outs_seen t : outs ToClient t = flat_map (put ToClient) (seen1 t).
Proof. unfold outs, seen1, sevs. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map filter]. rewrite IH. destruct e; reflexivity. Qed.
Theorem head8s_blind Ls Lc z ci : Blind Ls Lc (mkS z HSent) ci cl_should origin_late head8s /\ ~ Bare (sevs head8s).
Proof.
  split.
  2: { intros Ba. exact (head8s_not_wire (bare_made _ _ _ head8s_xrun Ba)). }
  split; [apply head8s_conf; now right|]. intros a b h E R S g q I0 _ _.
  assert (G : gens h = gens a) by (rewrite <- (gens_sevs h), <- (gens_sevs a), <- (gens_shown (sevs h)), <- (gens_shown (sevs a)); unfold seen1 in S; now rewrite S).
  assert (Ig : In g (gens head8s)) by (rewrite E, gens_app; apply in_or_app; left; now rewrite <- G). vm_compute in Ig. destruct Ig as [<-|[]].
  exists h8, smug_t. split; [vm_compute; reflexivity|]. split; [apply (rhead_exec_sound rstrict 200); vm_compute; reflexivity|]. right. rewrite outs_seen, S, <- outs_seen.
  apply (Nat.le_trans _ (len (outs ToClient head8s))); [rewrite E; unfold outs; rewrite flat_map_app, length_app; lia|]. apply Nat.leb_le. vm_compute. reflexivity.
Qed.
Corollary blind_strict Ls Lc z ci : (forall c d t, Blind Ls Lc (mkS z HSent) ci c d t -> Conf Ls Lc (mkS z HSent) ci c d t) /\
  (exists c d t, Conf Ls Lc (mkS z HSent) ci c d t /\ ~ Blind Ls Lc (mkS z HSent) ci c d t) /\
  (forall c d t, Conf Ls Lc (mkS z HBare) ci c d t -> Blind Ls Lc (mkS z HSent) ci c d t) /\ exists c d t, Blind Ls Lc (mkS z HSent) ci c d t /\ ~ Conf Ls Lc (mkS z HBare) ci c d t.
Proof.
  split; [intros c d t (C & _); exact C|]. split; [exists cl_should, origin_late, (ask_ hex); apply hex_not_blind; now left|]. split.
  - intros c d t C. apply bare_blind; [|exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 C)))))))]. apply (conf_mono Ls Lc (mkS z HBare) ci); [unfold conf_le; destruct Ls, Lc, z, ci; reflexivity|exact C].
  - destruct (head8s_blind Ls Lc z ci) as [Bl N]. exists cl_should, origin_late, head8s. split; [exact Bl|]. intros C. exact (N (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 C)))))))).
Qed.

(** ** It is not empty *)
(** [HSDLate.late_] with a 408 that has no content. *)
Definition later_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsArrive ga; XsAnswer 0 [g0_] true; XsWrite b_t; XcArrive b_t; XcRead 0 b_r 0 (len b_t) true MClosed; XsShut].
Lemma later_run : exists b, XRun cl2 origin_idle later_ b.
Proof.
  assert (Cs : ClientSays RoleUA EOpen (B "GET") b_t (CRead b_r [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r b_t). exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (b_text false) [])). }
  unfold later_. assert (R : XRun cl2 origin_idle [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists ga; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia].
    split; [reflexivity|]. split; [exact (R1_idle _ _ _ [] _ eq_refl)|]. exact (E_idle origin_idle EOpen [] _ eq_refl I idle_get). }
  step_ (XsArrive ga).
  step_ (XsAnswer 0 [g0_] true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")), CClose. split; [reflexivity|]. split; [exists b_r, false; split; [reflexivity|]; split; [reflexivity|exact b_wrote]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Idled (B "GET")). split; [reflexivity|exact b_cut]. }
  step_ (XsWrite b_t).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|exists []; reflexivity]. split; [exists []; reflexivity|auto]. }
  step_ (XcArrive b_t).
  step_ (XcRead 0 b_r 0 (len b_t) true MClosed).
  { apply (step_std cl2 origin_idle); [vm_compute; lia|]. apply rstep_std.
    match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_read h r c d k s qa [] b_r _ [] CClose _ _ _ _ _ _) end; [left; reflexivity|reflexivity|exact Cs|vm_compute; reflexivity|split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|exists []; vm_compute; reflexivity]. }
  step_ XsShut.
  { split; [|split; [vm_compute; reflexivity|exact I]]. split; [vm_compute; discriminate|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma later_desync : D cl2 origin_idle later_.
Proof.
  apply (proj2 (desync1_is _ _ _)). apply (desync_more (deeds1 later_)); [intros d0 H; left; exact H|].
  right. right. left. refine (DA_none _ false 0 (len b_t) Over 0 0 _ _ _ _); [|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]| |].
  - apply (H_reply later_ g0_ true false); [vm_compute; now left|exists (B "GET"), CClose; exact b_text].
  - apply (H_unasked later_ g0_ true false); vm_compute; tauto.
  - apply (H_used later_ 0 0 (len b_t) true false 0); [vm_compute; now left|split; [lia|apply Nat.ltb_lt; vm_compute; reflexivity]].
Qed.
Lemma later_bare : Bare (sevs later_).
Proof. apply bare_of; [|exact (take_once _ _ (local_of _ _ _ (closed_run _ _ _ later_run)))]. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. left. apply b_head. Qed.
Theorem formal_no_blind Ls Lc si ci : Formal si ci -> Blind Ls Lc si ci cl2 origin_idle later_ /\ D cl2 origin_idle later_.
Proof.
  intros F. split; [|exact later_desync]. apply bare_blind; [|exact later_bare]. apply formal_is in F as (Z & _ & ->). destruct si as [z h]. cbn [idle_of] in Z. pose proof (closed_run _ _ _ later_run) as X.
  apply bare_conf; [| |exact later_bare|intros n e _; exact I].
  - apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|i]]; discriminate.
  - apply (idle_mono origin_idle WMake); [destruct Z as [-> |[-> | ->]]; reflexivity|exact (local_of _ _ _ X)|].
    intros n e N j gs w -> (_ & Q). unfold later_ in N, Q. cbn [sevs filter server_ev] in N, Q. do 6 (destruct n as [|n]; [first [discriminate N|vm_compute in Q; discriminate Q]|]). destruct n; discriminate N.
Qed.
(** Every reading and level: an answer before the content, a whole
    exchange, and a connection that SD 2.1 finds open to both verdicts
    ([FSUse.conf21_open]). *)
Theorem blind_used Ls Lc si ci : (forall x l, Blind Ls Lc si ci cl2 oe (two_ x l ++ answer_)) /\
  (Blind Ls Lc si ci cl2 origin2 normal_ /\ In (XcRead 0 ok3_r 0 (len ok3) true MSend) normal_) /\ Blind Ls Lc si ci cl_should origin_late head8z.
Proof.
  split; [|split].
  - intros x l. destruct (early_conf Ls Lc si ci _ (two_run x l) ltac:(destruct x, l; reflexivity)) as [C Ba]. exact (bare_blind _ _ _ _ _ _ _ C Ba).
  - destruct (conf_all Ls Lc si ci) as [C I0]. split; [exact (bare_blind _ _ _ _ _ _ _ C normal_bare)|exact I0].
  - apply bare_blind; [apply z_conf|]. exact (proj2 (proj2 (proj2 (proj2 (proj2 (proj1 (proj2 (z_conf Ls Lc (mkS WAny HBare) ci)))))))).
Qed.
