(** * FS-I-B, FS17 and FS18: the readings of HTTP/1.1 differ

    [FSOrder.conf_mono] says which reading is inside which.  Here is a run
    for every other pair, so the order is exact ([conf_exact]), configurations
    included; [runs_exact] is the same without them, for the readings.  Every
    witness but [one_] is one for either client: no 408 is read for a
    single request.  Every idle one has a 408 with no content, so it is
    one for every reading of the HEAD duty.

    - [i0_]: the server gives up at the first entry with nothing in, and
      makes and writes a 408.  S₀ and S₁ have it, no S₂ has;
    - [i0s_]: the same, and the request comes between the making and the
      writing: S₂ at the sending has it, at the making not;
    - [i1_]: one exchange; then the server gives up on the second wait,
      and the second request comes before the 408 is made.  S₂ at the
      making has it; at the decision not, and S₁ not;
    - [ask_ m]: a request of method [m] of which "HE" has come, and a 408
      with content.  With HEAD it breaks H₁ and keeps H₀; with "HEX" it
      keeps H₁ and breaks H₂.  The server's events are the same in both
      ([ask_same]), so what was sent for an actual HEAD is not a matter of
      the server's events alone: [head_not_local];
    - [FSHead.head8s]: H₁ on what is sent, and not on the text;
    - [one_]: a client with one request reads a 408 for it.

    [conf_all]: every combination of readings and levels has a complete
    exchange; [formal_used]: under each formal reading there is a run in
    which a 408 for an idle wait is written.  [server_apart],
    [client_apart]: MUST and SHOULD differ in what the ends do, and not
    only in what they are configured to.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRNeed HSDInterp HSDZero HSDHead HSDH1 FSHead FSLocal FSInterp FSOrder.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** From a run to the least reading, and so to all that has it *)
Lemma base_of L c d t : XRun c d t (replay t) -> k_lim d = no_limits -> obeys (c_lv c) Should -> obeys (k_lv d) Should -> StepOk RefusalStep d t -> Base L c d t.
Proof. intros X Lm A B R. apply base_part. split; [exact X|]. rewrite Lm. split; [exact no_limits_ok|auto]. Qed.
(** A run at SHOULD with the rules checked is one at any levels. *)
Lemma conf_of Ls Lc z h ci c d t : Base LShould c d t -> Every (IdleStep z) (sevs t) -> Every (ClientStep ci) (kevs t) -> HeadLocal h (sevs t) -> HeadJoint h t -> Conf Ls Lc (mkS z h) ci c d t.
Proof.
  intros B Z C H J. apply (conf_mono LShould LShould (mkS z h) ci Ls Lc (mkS z h) ci); [|apply conf_base; auto 6].
  unfold conf_le. cbn [idle_of head_of]. destruct Ls, Lc, z, h, ci; reflexivity.
Qed.
(** The least duty on HEAD gives the others. *)
Lemma bare_all c d t h : XRun c d t (replay t) -> Bare (sevs t) -> HeadLocal h (sevs t) /\ HeadJoint h t.
Proof. intros X Ba. apply (head_mono c d HBare h t eq_refl X). split; [exact Ba|exact I]. Qed.
(** A client that reads nothing keeps to either. *)
Lemma quiet_client ci l : forallb (fun e => match e with XcRead _ _ _ _ _ _ => false | _ => true end) l = true -> Every (ClientStep ci) l.
Proof. intros F n e N. destruct ci; [exact I|]. rewrite forallb_forall in F. specialize (F _ (nth_error_In _ _ N)). intros (i & r & a & z & m & -> & _). discriminate F. Qed.

(** ** The 408 with no content *)
Definition b_t : bytes := lines [B "HTTP/1.1 408 Request Timeout"; B "Connection: close"; B "Content-Length: 0"; []].
Definition b_r : response := mkResponse (1, 1) 408 (B "Request Timeout") [(B "Connection", B "close"); (B "Content-Length", B "0")] [] [].
Lemma b_text : RspOctets rstrict (B "GET") b_t b_r CClose.
Proof. pose proof (resp_exec_sound rstrict false 200 (B "GET") b_t b_r [] CClose ltac:(vm_compute; reflexivity)) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E & W). rewrite app_nil_r in E. subst u. exact W. Qed.
Lemma b_wrote : HFDuplex.Wrote (B "GET") false [b_r] b_t false CClose.
Proof. exact (W_final _ _ _ _ _ b_text eq_refl ltac:(discriminate)). Qed.
Lemma b_cut : Cut (B "GET") [b_r] [b_t].
Proof. exact (Cut_cons _ _ _ _ _ _ b_text (Cut_nil _)). Qed.
Lemma b_head i a : WireHead (mkRinst i 0 b_r b_t a).
Proof. unfold WireHead. apply (rhead_exec_sound rstrict 200). vm_compute. reflexivity. Qed.
Definition g0_ := mkRinst 0 0 b_r b_t 0.
Definition g1_ := mkRinst 1 0 b_r b_t (len ok3).
Lemma idle_get : HFDuplex.AnswersFor [] (B "GET").
Proof. split; [intros m' t v x1 S; destruct (blank_no_start _ [] _ _ (eq_refl : blank [] = true) S)|left; split; discriminate]. Qed.

Local Ltac idles y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|repeat split; vm_compute; lia];
  split; [reflexivity|]; split; [exact (R1_idle _ _ _ [] _ eq_refl)|]; exact (E_idle origin_idle EOpen [] _ eq_refl I idle_get).
Local Ltac gives408 y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|];
  [split; [reflexivity|]; split; [reflexivity|]; exists (Idled (B "GET")), CClose; split; [reflexivity|]; split; [exists b_r, false; split; [reflexivity|]; split; [reflexivity|exact b_wrote]|]; split; [discriminate|]; split; [auto|]; split; [auto|]; split; [intros _ _; vm_compute; reflexivity|]; split; discriminate
  |split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; exists (Idled (B "GET")); split; [reflexivity|exact b_cut]].
Local Ltac writes y := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists y; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|exists []; vm_compute; reflexivity]; split; [exists []; vm_compute; reflexivity|auto].

Definition i0_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsAnswer 0 [g0_] true; XsWrite b_t].
Definition i0s_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsAnswer 0 [g0_] true; XsArrive ga; XsWrite b_t].
Definition i1_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [x0] false; XsWrite ok3;
  XcStart 1 qa ga (len ga); XcWrite ga; XsTake 1 (Idled (B "GET")) (len ga) (len ga) Halted true; XsArrive ga; XsAnswer 1 [g1_] true; XsWrite b_t].
Local Ltac begin_run := match goal with |- exists b, XRun ?c ?d _ b => assert (R : XRun c d [] jfresh) by constructor; let j := eval cbv in jfresh in change jfresh with j in R end.
Local Ltac end_run := match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Local Ltac go e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in ev X c d b e;
  match type of X with XStep _ _ _ _ ?b' => let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R' end end.
Lemma i0_run : exists b, XRun cl2 origin_idle i0_ b.
Proof.
  unfold i0_. begin_run. step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true). { idles ga. }
  step_ (XsAnswer 0 [g0_] true). { gives408 ga. } step_ (XsWrite b_t). { writes ga. } end_run.
Qed.
Lemma i0s_run : exists b, XRun cl2 origin_idle i0s_ b.
Proof.
  unfold i0s_. begin_run. step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true). { idles ga. }
  step_ (XsAnswer 0 [g0_] true). { gives408 ga. } step_ (XsArrive ga). step_ (XsWrite b_t). { writes (@nil Init.Byte.byte). } end_run.
Qed.
Lemma i1_run : exists b, XRun cl2 origin_idle i1_ b.
Proof.
  unfold i1_. begin_run. go (XcStart 0 qa ga 0). go (XcWrite ga). go (XsArrive ga). go (XsTake 0 (Took qa) 0 (len ga) Reading false). go (XsAnswer 0 [x0] false). go (XsWrite ok3).
  go (XcStart 1 qa ga (len ga)). go (XcWrite ga). step_ (XsTake 1 (Idled (B "GET")) (len ga) (len ga) Halted true). { idles ga. }
  step_ (XsArrive ga). step_ (XsAnswer 1 [g1_] true). { gives408 (@nil Init.Byte.byte). } step_ (XsWrite b_t). { writes (@nil Init.Byte.byte). } end_run.
Qed.
Lemma closed_run c d t : (exists b, XRun c d t b) -> XRun c d t (replay t).
Proof. intros (b & R). pose proof (xrun_state _ _ _ _ R) as <-. exact R. Qed.
Lemma i0_base : Base LShould cl2 origin_idle i0_.
Proof. pose proof (closed_run _ _ _ i0_run) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Lemma i0s_base : Base LShould cl2 origin_idle i0s_.
Proof. pose proof (closed_run _ _ _ i0s_run) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|i]]; discriminate. Qed.
Lemma i1_base : Base LShould cl2 origin_idle i1_.
Proof. pose proof (closed_run _ _ _ i1_run) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate. Qed.
(** Every response of these runs that is for no request read is bare. *)
Lemma bare_of l : (forall g, In g (gens l) -> WireHead g \/ exists q h1 a z md b h2, l = h1 ++ XsTake (ri_group g) (Took q) a z md b :: h2) ->
  (forall h1 j en a z md b h2 h1' en' a' z' md' b' h2', l = h1 ++ XsTake j en a z md b :: h2 -> l = h1' ++ XsTake j en' a' z' md' b' :: h2' -> en = en') -> Bare l.
Proof.
  intros H One g h1 en a z md b h2 Ig E. destruct (H g Ig) as [W|(q & k1 & a' & z' & md' & b' & k2 & E')]; [destruct en; auto; exact I|]. rewrite (One _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ E E'). exact I.
Qed.
Lemma take_once d l : SLocal d l -> forall h1 j en a z md b h2 h1' en' a' z' md' b' h2', l = h1 ++ XsTake j en a z md b :: h2 -> l = h1' ++ XsTake j en' a' z' md' b' :: h2' -> en = en'.
Proof.
  intros S. assert (G : forall h1 j en a z md b h2, l = h1 ++ XsTake j en a z md b :: h2 -> nth_error (s_log (sreplay l)) j = Some en).
  { intros h1 j en a z md b h2 E. rewrite E in *. destruct (slocal_at _ _ _ _ S) as (_ & _ & F). unfold sfacts in F. cbn [xfacts snd] in F. destruct F as (Ej & _).
    change (XsTake j en a z md b :: h2) with ([XsTake j en a z md b] ++ h2). rewrite app_assoc. apply log_app. rewrite sreplay_snoc. cbn [sapply s_log]. rewrite Ej, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  intros. pose proof (G _ _ _ _ _ _ _ _ H) as A. pose proof (G _ _ _ _ _ _ _ _ H0) as B0. congruence.
Qed.
Lemma local_of c d t : XRun c d t (replay t) -> SLocal d (sevs t). Proof. intros X. apply run_ends in X. tauto. Qed.
Lemma i0_bare : Bare (sevs i0_).
Proof. apply bare_of; [|exact (take_once _ _ (local_of _ _ _ (closed_run _ _ _ i0_run)))]. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. left. apply b_head. Qed.
Lemma i0s_bare : Bare (sevs i0s_).
Proof. apply bare_of; [|exact (take_once _ _ (local_of _ _ _ (closed_run _ _ _ i0s_run)))]. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. left. apply b_head. Qed.
Lemma i1_bare : Bare (sevs i1_).
Proof.
  apply bare_of; [|exact (take_once _ _ (local_of _ _ _ (closed_run _ _ _ i1_run)))]. intros g Ig. unfold i1_, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[<-|[]]]; [right|left; apply b_head].
  exists qa, [XsArrive ga], 0, (len ga), Reading, false. eexists. reflexivity.
Qed.

(** Which idle rules each keeps. *)
Lemma i0_keeps z : z = WAny \/ z = WFirst -> Every (IdleStep z) (sevs i0_).
Proof.
  intros [-> | ->]; [intros n e _; exact I|]. intros n e N j gs w -> _. unfold i0_ in N. cbn [sevs filter server_ev] in N. do 3 (destruct n as [|n]; [cbn in N; first [discriminate N|injection N as <- _ _; reflexivity]|]). destruct n; discriminate N.
Qed.
Lemma i0_breaks z : Every (IdleStep z) (sevs i0_) -> z = WAny \/ z = WFirst.
Proof.
  assert (U : Every (IdleStep WSend) (sevs i0_) -> False).
  { intros H. apply (H 2 (XsWrite b_t) eq_refl b_t g0_ eq_refl); [split; [now left|vm_compute; lia]|split; [exists (B "GET"); vm_compute; reflexivity|vm_compute; reflexivity]]. }
  pose proof (local_of _ _ _ (closed_run _ _ _ i0_run)) as S. destruct z; auto; intros H; exfalso; apply U; [exact (idle_mono _ WDecide WSend _ eq_refl S H)|exact (idle_mono _ WMake WSend _ eq_refl S H)|exact H].
Qed.
Lemma i0s_keeps z : z = WAny \/ z = WFirst \/ z = WSend -> Every (IdleStep z) (sevs i0s_).
Proof.
  intros [-> | [-> | ->]]; [intros n e _; exact I| |].
  - intros n e N j gs w -> _. unfold i0s_ in N. cbn [sevs filter server_ev] in N. do 4 (destruct n as [|n]; [cbn in N; first [discriminate N|injection N as <- _ _; reflexivity]|]). destruct n; discriminate N.
  - intros n e N v g -> _ (_ & Z). unfold i0s_ in N, Z. cbn [sevs filter server_ev] in N, Z. do 4 (destruct n as [|n]; [first [discriminate N|vm_compute in Z; discriminate Z]|]). destruct n; discriminate N.
Qed.
Lemma i0s_breaks z : Every (IdleStep z) (sevs i0s_) -> z = WAny \/ z = WFirst \/ z = WSend.
Proof.
  assert (U : Every (IdleStep WMake) (sevs i0s_) -> False).
  { intros H. apply (H 1 _ eq_refl 0 [g0_] true eq_refl). split; [exists (B "GET"); vm_compute; reflexivity|vm_compute; reflexivity]. }
  pose proof (local_of _ _ _ (closed_run _ _ _ i0s_run)) as S. destruct z; auto; intros H; exfalso; apply U; [exact (idle_mono _ WDecide WMake _ eq_refl S H)|exact H].
Qed.
Lemma i1_keeps z : z = WAny \/ z = WMake \/ z = WSend -> Every (IdleStep z) (sevs i1_).
Proof.
  assert (M : Every (IdleStep WMake) (sevs i1_)).
  { intros n e N j gs w -> ((m & Lg) & Z). unfold i1_ in N, Lg, Z. cbn [sevs filter server_ev] in N, Lg, Z. do 8 (destruct n as [|n]; [first [discriminate N|injection N as <- _ _; vm_compute in Lg; discriminate Lg|vm_compute in Z; discriminate Z]|]). destruct n; discriminate N. }
  intros [-> | [-> | ->]]; [intros n e _; exact I|exact M|exact (make_send _ _ (local_of _ _ _ (closed_run _ _ _ i1_run)) M)].
Qed.
Lemma i1_breaks z : Every (IdleStep z) (sevs i1_) -> z = WAny \/ z = WMake \/ z = WSend.
Proof.
  assert (U : Zero (firstn 6 (sevs i1_)) 1).
  { exists (firstn 4 (sevs i1_)), (B "GET"), (len ga), (len ga), Halted, true, [XsArrive ga]. split; [reflexivity|vm_compute; reflexivity]. }
  destruct z; auto; intros H; exfalso; [discriminate (H 6 _ eq_refl 1 [g1_] true eq_refl U)|exact (H 6 _ eq_refl 1 [g1_] true eq_refl U)].
Qed.
Lemma bare_conf Ls Lc z h ci c d t : Base LShould c d t -> Every (IdleStep z) (sevs t) -> Bare (sevs t) -> Every (ClientStep ci) (kevs t) -> Conf Ls Lc (mkS z h) ci c d t.
Proof. intros Bs Z Ba C. assert (X : XRun c d t (replay t)) by (apply base_part in Bs; tauto). destruct (bare_all _ _ _ h X Ba). apply conf_of; assumption. Qed.
Theorem i0_conf Ls Lc z h ci : Conf Ls Lc (mkS z h) ci cl2 origin_idle i0_ <-> z = WAny \/ z = WFirst.
Proof. split; [intros (_ & (_ & _ & _ & _ & Z & _) & _); exact (i0_breaks _ Z)|]. intros Z. apply bare_conf; [exact i0_base|exact (i0_keeps _ Z)|exact i0_bare|apply quiet_client; reflexivity]. Qed.
Theorem i0s_conf Ls Lc z h ci : Conf Ls Lc (mkS z h) ci cl2 origin_idle i0s_ <-> z = WAny \/ z = WFirst \/ z = WSend.
Proof. split; [intros (_ & (_ & _ & _ & _ & Z & _) & _); exact (i0s_breaks _ Z)|]. intros Z. apply bare_conf; [exact i0s_base|exact (i0s_keeps _ Z)|exact i0s_bare|apply quiet_client; reflexivity]. Qed.
Theorem i1_conf Ls Lc z h ci : Conf Ls Lc (mkS z h) ci cl2 origin_idle i1_ <-> z = WAny \/ z = WMake \/ z = WSend.
Proof. split; [intros (_ & (_ & _ & _ & _ & Z & _) & _); exact (i1_breaks _ Z)|]. intros Z. apply bare_conf; [exact i1_base|exact (i1_keeps _ Z)|exact i1_bare|apply quiet_client; reflexivity]. Qed.

(** ** A request of which two octets have come *)
Definition ask_ (m : bytes) : list xev := [XcStart 0 (q_of m) (ser (q_of m)) 0; XcWrite (ser (q_of m)); XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Passing false; XsAnswer 0 [g8] false; XsWrite t408c].
Definition hex : bytes := B "HEX".
Definition one_ : list xev := [XcStart 0 head_q head_u 0; XcWrite head_u; XsArrive pre2; XsTake 0 (Refused 408 as_get) 0 0 Halted true; XsAnswer 0 [g0_] true; XsWrite b_t; XcArrive b_t; XcRead 0 b_r 0 (len b_t) true MClosed].
Local Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Local Ltac refuses md := plain; [|repeat split; vm_compute; lia]; split; [reflexivity|]; split; [apply (R1_refuse false no_limits Should 408 as_get md pre2 pre2); [exists pre2, [], EOpen; split; [symmetry; apply app_nil_r|]; split; [split; [vm_compute; discriminate|intros _; vm_compute; discriminate]|]; apply SS_refuse; exact refusal_408_pre2|left; split; [reflexivity|first [left; reflexivity|right; reflexivity]]]|].
Lemma ask_run m : m = s_HEAD \/ m = hex -> exists b, XRun cl_should origin_late (ask_ m) b.
Proof.
  intros Hm. assert (V : ReqOctets strict (ser (q_of m)) (q_of m) false).
  { destruct Hm as [-> | ->]; (split; [vm_compute; discriminate|]); intros z; [exact (ser_roundtrip (q_of s_HEAD) z ltac:(vm_compute; reflexivity))|exact (ser_roundtrip (q_of hex) z ltac:(vm_compute; reflexivity))]. }
  assert (R : XRun cl_should origin_late [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R. unfold ask_.
  destruct Hm as [-> | ->].
  all: match goal with V : ReqOctets _ ?u ?q _ |- _ => step (XcStart 0 q u 0); [plain; [repeat split; [eexists; exact V|discriminate]|repeat split; eexists; exact V]|]; step (XcWrite u); [plain; [split; [now left|]|]; exists []; vm_compute; reflexivity|] end.
  all: step (XsArrive pre2); [plain; [split; [reflexivity|discriminate]|exact I]|].
  all: step (XsTake 0 (Refused 408 as_get) 0 0 Passing false); [refuses Passing; exact ends_408|].
  all: step (XsAnswer 0 [g8] false); [pose proof r408c_wrote as W; plain;
    [split; [reflexivity|]; split; [reflexivity|]; exists (Refused 408 as_get), CKeep; split; [reflexivity|]; split; [exists r408c, false; split; [reflexivity|]; split; [reflexivity|exact W]|]; repeat split; try discriminate; intros; discriminate
    |split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; exists (Refused 408 as_get); split; [reflexivity|]; destruct (cut_wrote _ _ _ _ _ _ W) as (us & C & E); pose proof (cut_len _ _ _ C) as L; destruct us as [|u0 [|]]; try discriminate L; cbn in E; rewrite app_nil_r in E; subst u0; exact C]|].
  all: step (XsWrite t408c); [plain; [split; [|now left]|]; exists []; vm_compute; reflexivity|].
  all: match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma one_run : exists b, XRun cl_should origin_late one_ b.
Proof.
  assert (R : XRun cl_should origin_late [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R. unfold one_.
  step (XcStart 0 head_q head_u 0). { plain; [|repeat split; exists false; exact head_u_octets]. repeat split; [eexists; exact head_u_octets|discriminate]. }
  step (XcWrite head_u). { plain; [split; [now left|]|]; exists []; vm_compute; reflexivity. }
  step (XsArrive pre2). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XsTake 0 (Refused 408 as_get) 0 0 Halted true). { refuses Halted. exact (E_stops _ _ _ _ _ may_refuse_408). }
  step (XsAnswer 0 [g0_] true).
  { plain.
    - split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get), CClose. split; [reflexivity|]. split; [exists b_r, false; split; [reflexivity|]; split; [reflexivity|exact b_wrote]|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros _ _; vm_compute; reflexivity|]. split; discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Refused 408 as_get). split; [reflexivity|exact b_cut]. }
  step (XsWrite b_t). { plain; [split; [exists []; vm_compute; reflexivity|auto]|]; exists []; vm_compute; reflexivity. }
  step (XcArrive b_t). { plain; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 b_r 0 (len b_t) true MClosed).
  { plain.
    - split; [now left|]. exists head_q, [], CClose. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, []. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
(** The only refusal is the 408 on "HE", where no method is fixed. *)
Lemma refusal_at n0 t : nth_error t n0 <> None -> (forall a, s_log (snd (replay (firstn n0 t ++ match nth_error t n0 with Some e => [e] | None => [] end))) = s_log (snd (replay (firstn n0 t))) ++ [a] -> s_in (snd (replay (firstn n0 t))) = pre2 /\ exists f, a = Refused 408 f) ->
  (forall n e, nth_error t n = Some e -> n <> n0 -> forall i en a z md b, e <> XsTake i en a z md b) -> StepOk RefusalStep origin_late t.
Proof.
  intros _ H O n e N a E. destruct (Nat.eq_dec n n0) as [->|Hn].
  - rewrite N in H. destruct (H _ E) as (-> & f & ->). exact (proj1 rfc_gaps f).
  - exfalso. rewrite replay_snoc in E. unfold xapply in E. cbn [snd] in E. pose proof (O n e N Hn) as O'. apply (f_equal (@List.length _)) in E. rewrite length_app in E. cbn [List.length] in E.
    destruct e; cbn [sapply s_log] in E; try lia. exact (O' _ _ _ _ _ _ eq_refl).
Qed.
Lemma ask_base m : m = s_HEAD \/ m = hex -> Base LShould cl_should origin_late (ask_ m).
Proof.
  intros Hm. apply base_of; try exact I; [exact (closed_run _ _ _ (ask_run m Hm))|reflexivity|]. apply (refusal_at 3); [discriminate| |].
  - intros a E. destruct Hm as [-> | ->]; vm_compute in E; injection E as <-; (split; [vm_compute; reflexivity|eexists; reflexivity]).
  - intros n e N Hn. unfold ask_ in N. do 6 (destruct n as [|n]; [first [lia|injection N as <-; discriminate]|]). destruct n; discriminate N.
Qed.
Lemma one_base : Base LShould cl_should origin_late one_.
Proof.
  apply base_of; try exact I; [exact (closed_run _ _ _ one_run)|reflexivity|]. apply (refusal_at 3); [discriminate| |].
  - intros a E. vm_compute in E. injection E as <-. split; [vm_compute; reflexivity|eexists; reflexivity].
  - intros n e N Hn. unfold one_ in N. do 8 (destruct n as [|n]; [first [lia|injection N as <-; discriminate]|]). destruct n; discriminate N.
Qed.
(** With no wait given up on, every idle rule holds. *)
Lemma no_idle d z l : SLocal d l -> (forall j m a e md b, ~ In (XsTake j (Idled m) a e md b) l) -> Every (IdleStep z) l.
Proof.
  intros S N. apply (idle_mono d WDecide z l); [destruct z; reflexivity|exact S|]. intros n e _ j gs w _ (h1 & m & a & z0 & md & b & h2 & E & _). apply (N j m a z0 md b).
  rewrite <- (firstn_skipn n l), E. apply in_or_app. left. apply in_or_app. right. now left.
Qed.
Lemma ask_idle m z : m = s_HEAD \/ m = hex -> Every (IdleStep z) (sevs (ask_ m)).
Proof. intros Hm. apply (no_idle _ _ _ (local_of _ _ _ (closed_run _ _ _ (ask_run m Hm)))). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0. Qed.
Theorem ask_same : sevs (ask_ s_HEAD) = sevs (ask_ hex). Proof. reflexivity. Qed.
Lemma ask_gens m g : In g (gens (ask_ m)) -> g = g8. Proof. intros I0. unfold ask_, gens in I0. cbn [flat_map ev_gens app] in I0. destruct I0 as [<-|[]]. reflexivity. Qed.
Lemma ask_sent m : nth_error (c_sent (fst (replay (ask_ m)))) 0 = Some (q_of m). Proof. reflexivity. Qed.
Lemma hex_made : H1wire (ask_ hex) /\ H1sent (ask_ hex).
Proof.
  assert (W : H1wire (ask_ hex)) by (intros g q I0 N M; apply ask_gens in I0 as ->; change (ri_group g8) with 0 in N; rewrite ask_sent in N; injection N as <-; discriminate M). split; [exact W|exact (wire_sent _ W)].
Qed.
Lemma g8_not_head : ~ WireHead g8.
Proof. intros Hh. destruct (rhead_exec_complete rstrict _ _ _ _ _ _ Hh (S (len t408c))) as (f & E & _); [vm_compute; lia|]. vm_compute in E. discriminate E. Qed.
Lemma head_not_sent : ~ H1sent (ask_ s_HEAD).
Proof.
  intros H. destruct (H g8 (q_of s_HEAD) ltac:(vm_compute; now left) (ask_sent _) eq_refl) as (h & x & E & R & [->|D]); [exact (g8_not_head R)|].
  destruct (rhead_exec_complete rstrict _ _ _ _ _ _ R (S (len t408c))) as (f & E' & _); [change (ri_text g8) with t408c; lia|]. vm_compute in E'. injection E' as _ <-.
  apply (f_equal (@List.length _)) in E. rewrite length_app in E.
  match type of E with ?a = len h + ?b => let a' := eval vm_compute in a in let b' := eval vm_compute in b in change (a' = len h + b') in E end.
  match type of D with ?a <= ?b + len h => let a' := eval vm_compute in a in let b' := eval vm_compute in b in change (a' <= b' + len h) in D end. lia.
Qed.
Lemma ask_not_bare m : m = s_HEAD \/ m = hex -> ~ Bare (sevs (ask_ m)).
Proof.
  intros _ H. destruct (H g8 [XsArrive pre2] (Refused 408 as_get) 0 0 Passing false [XsAnswer 0 [g8] false; XsWrite t408c] ltac:(now left) eq_refl) as [F|W]; [|exact (g8_not_head W)].
  (* "HE" can still become "HEAD": no method is fixed *)
  destruct F as (_ & F). pose proof (proj2 (octets_strict lenient_req _ _ _ head_u_octets) []) as Rq. rewrite app_nil_r in Rq. rewrite head_u_split in Rq.
  inversion Rq as [y0 m0 t0 maj minor fs x1 b0 tr y1 forced cl' Hh]; subst. destruct (Head_start _ _ _ _ _ Hh) as (x3 & Rs). pose proof (F _ _ _ _ _ Rs) as X. discriminate X.
Qed.
(** H₀ alone has the run with HEAD; the run with "HEX" is one for all but
    H₂. *)
Theorem ask_head_conf Ls Lc z h ci : Conf Ls Lc (mkS z h) ci cl_should origin_late (ask_ s_HEAD) <-> h = HKnown.
Proof.
  split; [|intros ->; apply conf_of; [apply ask_base; now left|apply ask_idle; now left|apply quiet_client; reflexivity|exact I|exact I]].
  intros (_ & (_ & _ & _ & _ & _ & HL) & _ & HJ). destruct h; [reflexivity|destruct (head_not_sent HJ)|destruct (head_not_sent (wire_sent _ HJ))|destruct (ask_not_bare s_HEAD ltac:(now left) HL)].
Qed.
Theorem ask_hex_conf Ls Lc z h ci : Conf Ls Lc (mkS z h) ci cl_should origin_late (ask_ hex) <-> h <> HBare.
Proof.
  split; [intros (_ & (_ & _ & _ & _ & _ & HL) & _) ->; exact (ask_not_bare hex ltac:(now right) HL)|]. intros Nh.
  apply conf_of; [apply ask_base; now right|apply ask_idle; now right|apply quiet_client; reflexivity|destruct h; try exact I; destruct (Nh eq_refl)|destruct h; try exact I; [exact (proj2 hex_made)|exact (proj1 hex_made)]].
Qed.
(** What was sent for an actual HEAD can not be read off the server's
    events, even where the server keeps every rule that can. *)
Theorem head_not_local h : h = HSent \/ h = HMade -> ~ exists P : list xev -> Prop, forall c d t, Conf LShould LShould (mkS WDecide HKnown) CRefuses c d t -> (HeadJoint h t <-> P (sevs t)).
Proof.
  intros Hh (P & H). pose proof (H _ _ _ (proj2 (ask_head_conf LShould LShould WDecide HKnown CRefuses) eq_refl)) as A. pose proof (H _ _ _ (proj2 (ask_hex_conf LShould LShould WDecide HKnown CRefuses) ltac:(discriminate))) as B0.
  rewrite ask_same in A. destruct Hh as [-> | ->]; cbn [HeadJoint] in *; destruct hex_made as (W & S).
  - apply head_not_sent. apply A, B0. exact S.
  - apply head_not_sent. apply wire_sent. apply A, B0. exact W.
Qed.
Lemma head8s_idle z : Every (IdleStep z) (sevs head8s).
Proof. apply (no_idle _ _ _ (local_of _ _ _ head8s_xrun)). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0. Qed.
Theorem head8s_conf Ls Lc z h ci : Conf Ls Lc (mkS z h) ci cl_should origin_late head8s <-> h = HKnown \/ h = HSent.
Proof.
  split.
  - intros C. pose proof (conf_run _ _ _ _ _ _ _ C) as X. destruct C as (_ & (_ & _ & _ & _ & _ & HL) & _ & HJ). destruct h; auto; [destruct (head8s_not_wire HJ)|destruct (head8s_not_wire (bare_made _ _ _ X HL))].
  - intros Hh. apply conf_of; [exact (head8s_trace LShould)|apply head8s_idle| |destruct Hh as [-> | ->]; exact I|destruct Hh as [-> | ->]; [exact I|exact head8s_sent]].
    destruct ci; [intros n e _; exact I|]. pose proof (proj1 (crule_part Strict head8s) (proj2 (proj2 (head8s_admitz LMust ZNone Strict)))) as Cr. exact Cr.
Qed.
Theorem one_conf Ls Lc z h ci : Conf Ls Lc (mkS z h) ci cl_should origin_late one_ <-> ci = CFiles.
Proof.
  split.
  - intros ((_ & _ & C) & _). destruct ci; [reflexivity|]. exfalso. apply (C 3 _ eq_refl). exists 0, b_r, 0, (len b_t), MClosed. split; [reflexivity|]. split; vm_compute; reflexivity.
  - intros ->. pose proof (local_of _ _ _ (closed_run _ _ _ one_run)) as S. apply bare_conf; [exact one_base| | |intros n e _; exact I].
    + apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
    + apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[]]. left. apply b_head.
Qed.

(** ** The order is exact *)
Definition must_c : ccfg := mkCcfg RoleUA true Must.
Definition must_d : scfg := mkScfg false true no_limits Must (fun _ => True).
Lemma conf_nil Ls Lc si ci c d : (Lc = LShould -> obeys (c_lv c) Should) -> (Ls = LShould -> obeys (k_lv d) Should) -> k_lim d = no_limits -> Conf Ls Lc si ci c d [].
Proof.
  intros A B0 Lm. split; [split; [exact A|split; apply every_nil]|split; [split; [rewrite Lm; exact no_limits_ok|split; [exact B0|split; [apply every_nil|split; [apply every_nil|split; [apply every_nil|]]]]]|split; [apply every_nil|]]].
  - destruct (head_of si); try exact I. intros g ? ? ? ? ? ? ? [].
  - destruct (head_of si); try exact I; intros g q [].
Qed.
Theorem conf_exact Ls Lc si ci Ls' Lc' si' ci' :
  conf_le Ls Lc si ci Ls' Lc' si' ci' = true <-> forall c d t, Conf Ls Lc si ci c d t -> Conf Ls' Lc' si' ci' c d t.
Proof.
  split; [intros H c d t; exact (conf_mono _ _ _ _ _ _ _ _ c d t H)|]. intros H. destruct si as [z h], si' as [z' h']. unfold conf_le. cbn [idle_of head_of]. rewrite !andb_true_iff. repeat split.
  - destruct Ls, Ls'; try reflexivity. exfalso. destruct (H cl2 must_d [] (conf_nil LMust Lc (mkS z h) ci cl2 must_d (fun _ => I) ltac:(discriminate) eq_refl)) as (_ & (_ & X & _) & _). destruct (X eq_refl).
  - destruct Lc, Lc'; try reflexivity. exfalso. destruct (H must_c origin_idle [] (conf_nil Ls LMust (mkS z h) ci must_c origin_idle ltac:(discriminate) (fun _ => I) eq_refl)) as ((X & _) & _). destruct (X eq_refl).
  - assert (A0 : z = WAny \/ z = WFirst -> z' = WAny \/ z' = WFirst) by (intros E; apply (i0_conf Ls' Lc' z' h' ci'), H, i0_conf; exact E).
    assert (A1 : z = WAny \/ z = WMake \/ z = WSend -> z' = WAny \/ z' = WMake \/ z' = WSend) by (intros E; apply (i1_conf Ls' Lc' z' h' ci'), H, i1_conf; exact E).
    assert (A2 : z = WAny \/ z = WFirst \/ z = WSend -> z' = WAny \/ z' = WFirst \/ z' = WSend) by (intros E; apply (i0s_conf Ls' Lc' z' h' ci'), H, i0s_conf; exact E).
    destruct z, z'; try reflexivity; exfalso; intuition discriminate.
  - assert (A0 : h = HKnown -> h' = HKnown) by (intros E; apply (ask_head_conf Ls' Lc' z' h' ci'), H, ask_head_conf; exact E).
    assert (A1 : h <> HBare -> h' <> HBare) by (intros E; apply (ask_hex_conf Ls' Lc' z' h' ci'), H, ask_hex_conf; exact E).
    assert (A2 : h = HKnown \/ h = HSent -> h' = HKnown \/ h' = HSent) by (intros E; apply (head8s_conf Ls' Lc' z' h' ci'), H, head8s_conf; exact E).
    destruct h, h'; try reflexivity; exfalso; try (discriminate (A0 eq_refl)); try (destruct (A1 ltac:(discriminate) eq_refl)); destruct (A2 ltac:(auto)) as [E|E]; discriminate E.
  - assert (A0 : ci = CFiles -> ci' = CFiles) by (intros E; apply (one_conf Ls' Lc' z' h' ci'), H, one_conf; exact E). destruct ci, ci'; try reflexivity. discriminate (A0 eq_refl).
Qed.

(** ** None is empty *)
Lemma normal_bare : Bare (sevs normal_).
Proof.
  assert (X : XRun cl2 origin2 normal_ (replay normal_)) by (pose proof normal_admit as (Bs & _); apply base_part in Bs; tauto).
  apply bare_of; [|exact (take_once _ _ (local_of _ _ _ X))]. intros g Ig. unfold normal_, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[]]. right.
  exists qa, [XsArrive ga], 0, (len ga), Reading, false. eexists. reflexivity.
Qed.
Theorem conf_all Ls Lc si ci : Conf Ls Lc si ci cl2 origin2 normal_ /\ In (XcRead 0 ok3_r 0 (len ok3) true MSend) normal_.
Proof.
  split; [|vm_compute; tauto]. destruct si as [z h]. pose proof normal_admit as (Bs & Si & Cs). assert (X : XRun cl2 origin2 normal_ (replay normal_)) by (apply base_part in Bs; tauto).
  apply bare_conf; [exact Bs| |exact normal_bare|].
  - apply (no_idle _ _ _ (local_of _ _ _ X)). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - destruct ci; [intros n e _; exact I|]. exact (proj1 (crule_part Strict normal_) Cs).
Qed.
(** Each formal reading has a run in which a 408 for an idle wait is
    written: the rule is not kept by never answering. *)
Theorem formal_used Ls Lc si ci : Formal si ci -> exists t j m v, Conf Ls Lc si ci cl2 origin_idle t /\ nth_error (s_log (snd (replay t))) j = Some (Idled m) /\ In (XsWrite v) t /\ v = b_t.
Proof.
  intros F. apply formal_is in F as (Z & Eh & ->). destruct si as [z h]. cbn [idle_of head_of] in *. subst h. exists i1_, 1, (B "GET"), b_t. split; [apply i1_conf; exact Z|]. split; [vm_compute; reflexivity|]. split; [cbn; tauto|reflexivity].
Qed.

(** ** MUST and SHOULD, in what is done *)
Definition close_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Halted true; XsAnswer 0 [x0] true].
Lemma close_run : exists b, XRun cl2 must_d close_ b.
Proof.
  unfold close_. begin_run. step_ (XcStart 0 qa ga 0). step_ (XcWrite ga). step_ (XsArrive ga).
  step_ (XsTake 0 (Took qa) 0 (len ga) Halted true).
  { split; [|split; [vm_compute; reflexivity|repeat split; vm_compute; lia]]. split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]. split; [reflexivity|]. split.
    - pose proof (proj2 (octets_strict lenient_req _ _ _ fine_a) []) as Rq. refine (R1_take _ _ _ qa _ false Halted _ _ (or_introl eq_refl)). vm_compute in Rq |- *. exact Rq.
    - apply E_took; [reflexivity|reflexivity]. }
  step_ (XsAnswer 0 [x0] true).
  { split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Took qa), CKeep. split; [reflexivity|]. split; [exists false; apply (W_final _ _ _ _ _ ok3_text eq_refl); discriminate|]. split; [discriminate|]. split; [auto|]. split; [auto|]. split; [intros []|]. split; discriminate.
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took qa). split; [reflexivity|]. exact (Cut_cons _ _ _ _ _ _ ok3_text (Cut_nil _)). }
  end_run.
Qed.
(** A server that ends the connection and does not say so (RFC 9112
    section 9.6): at MUST, under every reading, and at SHOULD in no
    configuration. *)
Theorem server_apart Lc si ci : Conf LMust Lc si ci cl2 must_d close_ /\ forall Lc' si' ci' c d, ~ Conf LShould Lc' si' ci' c d close_.
Proof.
  split.
  - pose proof (closed_run _ _ _ close_run) as X. pose proof (proj1 (run_ends _ _ _) X) as (Kl & Sl & Nt).
    assert (Ba : Bare (sevs close_)).
    { apply bare_of; [|exact (take_once _ _ Sl)]. intros g Ig. unfold close_, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[]]. right. exists qa, [XsArrive ga], 0, (len ga), Halted, true. eexists. reflexivity. }
    destruct (bare_all _ _ _ (head_of si) X Ba) as (HL & HJ). split; [split; [intros _; exact I|split; [exact Kl|apply quiet_client; reflexivity]]|]. split; [|split; [exact Nt|exact HJ]].
    split; [exact no_limits_ok|split; [discriminate|split; [exact Sl|split; [|split; [|exact HL]]]]].
    + apply refusal_part. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|i]]; discriminate.
    + apply (no_idle _ _ _ Sl). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - intros Lc' si' ci' c d (_ & (_ & Lv & S & _) & _). destruct (S 2 _ eq_refl) as (_ & O & _). destruct O as (_ & _ & a & k & _ & _ & _ & _ & _ & T & _). pose proof (T (Lv eq_refl) eq_refl) as X. vm_compute in X. discriminate X.
Qed.
Definition stale_ : list xev := [XsTake 0 (Idled (B "GET")) 0 0 Halted true; XsAnswer 0 [g0_] true; XsWrite b_t; XcArrive b_t; XcExtra 0 (len b_t)].
Lemma stale_run : exists b, XRun must_c origin_idle stale_ b.
Proof.
  unfold stale_. begin_run. step_ (XsTake 0 (Idled (B "GET")) 0 0 Halted true). { idles (@nil Init.Byte.byte). }
  step_ (XsAnswer 0 [g0_] true). { gives408 (@nil Init.Byte.byte). } step_ (XsWrite b_t). { writes (@nil Init.Byte.byte). } step_ (XcArrive b_t).
  step_ (XcExtra 0 (len b_t)).
  { split; [|split; [vm_compute; reflexivity|repeat split; vm_compute; reflexivity]]. split; [|split; [exists []; vm_compute; reflexivity|exact (fin_same _ _ _ _)]]. split; [now left|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. exists CAdrift. split; [apply U_adrift; intros []|discriminate]. }
  end_run.
Qed.
(** A client that throws a stray response away and stays (RFC 9112 section
    9.2: SHOULD close), under S₀ and S₁, where there is a stray response. *)
Theorem client_apart Ls z h ci : z = WAny \/ z = WFirst -> Conf Ls LMust (mkS z h) ci must_c origin_idle stale_ /\ forall Ls' si' ci' c d, ~ Conf Ls' LShould si' ci' c d stale_.
Proof.
  intros Hz. split.
  - pose proof (closed_run _ _ _ stale_run) as X. pose proof (proj1 (run_ends _ _ _) X) as (Kl & Sl & Nt).
    assert (Ba : Bare (sevs stale_)) by (apply bare_of; [|exact (take_once _ _ Sl)]; intros g Ig; vm_compute in Ig; destruct Ig as [<-|[]]; left; apply b_head).
    destruct (bare_all _ _ _ h X Ba) as (HL & HJ). split; [split; [discriminate|split; [exact Kl|apply quiet_client; reflexivity]]|]. split; [|split; [exact Nt|exact HJ]].
    split; [exact no_limits_ok|split; [intros _; exact I|split; [exact Sl|split; [|split; [|exact HL]]]]].
    + apply refusal_part. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|i]]; discriminate.
    + destruct Hz as [-> | ->]; [intros n e _; exact I|]. change (sevs stale_) with (sevs i0_). apply i0_keeps. now right.
  - intros Ls' si' ci' c d ((Lv & K & _) & _). destruct (K 1 _ eq_refl) as (_ & O & _). destruct O as (_ & _ & _ & n & U & Nn). rewrite (HSIdle.should_level _ (Lv eq_refl)) in U. refine (Nn (unowned_should _ _ _ U)). vm_compute. reflexivity.
Qed.

(** ** With the configurations left out *)
(** [conf_exact] is about runs with their configurations: where only the
    levels differ, its witness is the empty run of ends configured to MUST.
    [Runs] forgets the configurations.  For the readings the order is still
    exact ([runs_exact]).  For the levels, the server's makes a difference
    under every reading, and the client's under S₀ and S₁ ([runs_server],
    [runs_client]); for the client under S₂ it is open. *)
Definition Runs Ls Lc si ci (t : list xev) : Prop := exists c d, Conf Ls Lc si ci c d t.
Definition read_le si ci si' ci' : bool := idle_leb (idle_of si) (idle_of si') && head_leb (head_of si) (head_of si') && client_leb ci ci'.
Lemma runs_i0 Ls Lc z h ci : Runs Ls Lc (mkS z h) ci i0_ -> z = WAny \/ z = WFirst.
Proof. intros (c & d & _ & (_ & _ & _ & _ & Z & _) & _). exact (i0_breaks _ Z). Qed.
Lemma runs_i0s Ls Lc z h ci : Runs Ls Lc (mkS z h) ci i0s_ -> z = WAny \/ z = WFirst \/ z = WSend.
Proof. intros (c & d & _ & (_ & _ & _ & _ & Z & _) & _). exact (i0s_breaks _ Z). Qed.
Lemma runs_i1 Ls Lc z h ci : Runs Ls Lc (mkS z h) ci i1_ -> z = WAny \/ z = WMake \/ z = WSend.
Proof. intros (c & d & _ & (_ & _ & _ & _ & Z & _) & _). exact (i1_breaks _ Z). Qed.
Lemma runs_ask Ls Lc z h ci : Runs Ls Lc (mkS z h) ci (ask_ s_HEAD) -> h = HKnown.
Proof.
  intros (c & d & _ & (_ & _ & _ & _ & _ & HL) & _ & HJ). destruct h; [reflexivity|destruct (head_not_sent HJ)|destruct (head_not_sent (wire_sent _ HJ))|destruct (ask_not_bare s_HEAD ltac:(now left) HL)].
Qed.
Lemma runs_hex Ls Lc z h ci : Runs Ls Lc (mkS z h) ci (ask_ hex) -> h <> HBare.
Proof. intros (c & d & _ & (_ & _ & _ & _ & _ & HL) & _) ->. exact (ask_not_bare hex ltac:(now right) HL). Qed.
Lemma runs_head8s Ls Lc z h ci : Runs Ls Lc (mkS z h) ci head8s -> h = HKnown \/ h = HSent.
Proof.
  intros (c & d & C). pose proof (conf_run _ _ _ _ _ _ _ C) as X. destruct C as (_ & (_ & _ & _ & _ & _ & HL) & _ & HJ). destruct h; auto; [destruct (head8s_not_wire HJ)|destruct (head8s_not_wire (bare_made _ _ _ X HL))].
Qed.
Lemma runs_one Ls Lc z h ci : Runs Ls Lc (mkS z h) ci one_ -> ci = CFiles.
Proof.
  intros (c & d & (_ & _ & C) & _). destruct ci; [reflexivity|]. exfalso. apply (C 3 _ eq_refl). exists 0, b_r, 0, (len b_t), MClosed. split; [reflexivity|]. split; vm_compute; reflexivity.
Qed.
Theorem runs_exact Ls Lc si ci si' ci' : read_le si ci si' ci' = true <-> forall t, Runs Ls Lc si ci t -> Runs Ls Lc si' ci' t.
Proof.
  destruct si as [z h], si' as [z' h']. unfold read_le. cbn [idle_of head_of]. split.
  - intros Le t (c & d & C). exists c, d. revert C. apply conf_mono. unfold conf_le. cbn [idle_of head_of]. rewrite !andb_true_iff in *. destruct Le as ((A & B0) & C). repeat split; auto; [destruct Ls|destruct Lc]; reflexivity.
  - intros H. rewrite !andb_true_iff.
    assert (G : forall c d t, Conf Ls Lc (mkS z h) ci c d t -> Runs Ls Lc (mkS z' h') ci' t) by (intros c d t C; apply H; exists c, d; exact C). repeat split.
    + assert (A0 : z = WAny \/ z = WFirst -> z' = WAny \/ z' = WFirst) by (intros E; eapply runs_i0, G, i0_conf; exact E).
      assert (A1 : z = WAny \/ z = WMake \/ z = WSend -> z' = WAny \/ z' = WMake \/ z' = WSend) by (intros E; eapply runs_i1, G, i1_conf; exact E).
      assert (A2 : z = WAny \/ z = WFirst \/ z = WSend -> z' = WAny \/ z' = WFirst \/ z' = WSend) by (intros E; eapply runs_i0s, G, i0s_conf; exact E).
      destruct z, z'; try reflexivity; exfalso; intuition discriminate.
    + assert (A0 : h = HKnown -> h' = HKnown) by (intros E; eapply runs_ask, G, ask_head_conf; exact E).
      assert (A1 : h <> HBare -> h' <> HBare) by (intros E; eapply runs_hex, G, ask_hex_conf; exact E).
      assert (A2 : h = HKnown \/ h = HSent -> h' = HKnown \/ h' = HSent) by (intros E; eapply runs_head8s, G, head8s_conf; exact E).
      destruct h, h'; try reflexivity; exfalso; try (discriminate (A0 eq_refl)); try (destruct (A1 ltac:(discriminate) eq_refl)); destruct (A2 ltac:(auto)) as [E|E]; discriminate E.
    + assert (A0 : ci = CFiles -> ci' = CFiles) by (intros E; eapply runs_one, G, one_conf; exact E). destruct ci, ci'; try reflexivity. discriminate (A0 eq_refl).
Qed.
Corollary runs_server Lc si ci : (forall t, Runs LShould Lc si ci t -> Runs LMust Lc si ci t) /\ exists t, Runs LMust Lc si ci t /\ ~ Runs LShould Lc si ci t.
Proof.
  split; [intros t (c & d & C); exists c, d; revert C; apply conf_mono; unfold conf_le; destruct Lc, si as [z h], z, h, ci; reflexivity|]. destruct (server_apart Lc si ci) as (A & N).
  exists close_. split; [exists cl2, must_d; exact A|intros (c & d & C); exact (N _ _ _ _ _ C)].
Qed.
Corollary runs_client Ls z h ci : z = WAny \/ z = WFirst -> (forall t, Runs Ls LShould (mkS z h) ci t -> Runs Ls LMust (mkS z h) ci t) /\ exists t, Runs Ls LMust (mkS z h) ci t /\ ~ Runs Ls LShould (mkS z h) ci t.
Proof.
  intros Z. split; [intros t (c & d & C); exists c, d; revert C; apply conf_mono; unfold conf_le; destruct Ls, z, h, ci; reflexivity|]. destruct (client_apart Ls z h ci Z) as (A & N).
  exists stale_. split; [exists must_c, origin_idle; exact A|intros (c & d & C); exact (N _ _ _ _ _ C)].
Qed.
