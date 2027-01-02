(** * DELTA-D3-B (file HapFileWorld): HAProxy and the nginx that serves files,
      in one execution

    On the one side HAProxy 3.5.0 with many clients and one pool
    ([HapPool.mstep]), on the other nginx 1.31.10 with the files, its workers,
    its clock, its timers, its limits ([NgxServer.sstep]).  Connection number
    [c] of the pool is connection number [c] of the server; nothing else is
    common.  Each keeps its own parser and its own records, and nothing here
    says that the two agree about a message.

    A step is one of HAProxy or one of the server (or of a line); none of
    either is changed and none is new.  What joins them is on the lines:
    - HAProxy has read no more of a connection than what has arrived there
      ([jl_read]), writes not to an end that it knows to be dead ([jl_write]),
      and gives "the server closed it" as the cause for a connection of its pool
      only if an end has arrived ([jl_end]);
    - to the server comes what HAProxy has sent, in this order ([js_in]); an end
      only if HAProxy has closed, behind all its octets ([js_end]); and it
      accepts only a connection that HAProxy has used ([js_new]).

    - [joint_hap], [joint_srv]: seen from each side, it is an execution of that
      side alone.  So each theorem about the pool (DELTA-D3-A) and each about
      the server ([NgxServerFacts]) holds here as it is;
    - [joint_hosts]: it is a host of [NgxFileRole.file_role] in the terms of
      [DMCommon.Service], with the record of the role in its state;
    - [fit_all]: read <= arrived <= sent, on each line in both directions.

    Left out: HAProxy has no clock here, so its own timeouts are not in it
    (COV-18); the lines to the clients have no transport of their own, the
    octets of a client come as HAProxy reads them; a response is sent on only
    when it was read whole, as in [HapProxy].  And the model of nginx does not
    have all interactions of making a response and writing a part of it: the
    theorems are about the executions of the model.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose Service Hist.
From DMHaproxy Require Import HapProxy HapFacts HapPool HapPoolLine HapPoolFacts HapOwner.
From DMNginx Require NgxSide NgxChunk NgxFile NgxFileRun NgxFileRole NgxServerFacts.
From DMNginx Require Import NgxTimes NgxCaps NgxServer.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Module FR := DMNginx.NgxFileRole.
Module NF := DMNginx.NgxServerFacts.

(** ** A history seen from one side *)
Lemma squeeze {S T : Type} (v : S -> T) (start : T -> Prop) (st : T -> T -> Prop) (h : nat -> S) M : start (v (h 0)) -> (forall n, n < M -> v (h (Datatypes.S n)) = v (h n) \/ st (v (h n)) (v (h (Datatypes.S n)))) ->
  exists g N f, Hist start st g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = v (h n)) /\
    (forall n, n < M -> f (Datatypes.S n) <= Datatypes.S (f n)) /\ forall i, i <= N -> exists n, n <= M /\ f n = i.
Proof.
  intros I. induction M as [|M IH]; intros St.
  - exists (fun _ => v (h 0)), 0, (fun _ => 0). split; [split; [exact I|intros k K; lia]|]. split; [reflexivity|]. split; [auto|]. split; [intros n L; now replace n with 0 by lia|]. split; [intros n L; lia|]. intros i L. exists 0. lia.
  - destruct (IH (fun n L => St n (Nat.lt_lt_succ_r _ _ L))) as (g & N & f & G & Fm & Mo & A & Sl & On). assert (Gn : g N = v (h M)) by (rewrite <- Fm; apply A; lia). destruct (St M (Nat.lt_succ_diag_r M)) as [E|E].
    + exists g, N, (fun n => if n <=? M then f n else N). split; [exact G|]. split; [destruct (Nat.leb_spec (Datatypes.S M) M); [lia|reflexivity]|]. split; [|split; [|split]].
      * intros i j L J. destruct (Nat.leb_spec i M), (Nat.leb_spec j M); try lia; [apply Mo; lia|]. pose proof (Mo i M ltac:(lia) (le_n M)). lia.
      * intros n L. destruct (Nat.leb_spec n M) as [Q|Q]; [exact (A n Q)|]. replace n with (Datatypes.S M) by lia. congruence.
      * intros n L. destruct (Nat.leb_spec n M), (Nat.leb_spec (Datatypes.S n) M); try lia; [apply Sl; lia|]. replace n with M by lia. lia.
      * intros i L. destruct (On i L) as (n & Ln & Q). exists n. split; [lia|]. destruct (Nat.leb_spec n M); [exact Q|lia].
    + exists (goes_on g N (v (h (Datatypes.S M)))), (Datatypes.S N), (fun n => if n <=? M then f n else Datatypes.S N). split; [apply hist_on; [exact G|rewrite Gn; exact E]|]. split; [destruct (Nat.leb_spec (Datatypes.S M) M); [lia|reflexivity]|]. split; [|split; [|split]].
      * intros i j L J. destruct (Nat.leb_spec i M), (Nat.leb_spec j M); try lia; [apply Mo; lia|]. pose proof (Mo i M ltac:(lia) (le_n M)). lia.
      * intros n L. destruct (Nat.leb_spec n M) as [Q|Q]; [|replace n with (Datatypes.S M) by lia; apply goes_last]. rewrite <- (A n Q). symmetry. apply goes_same. rewrite <- Fm. apply Mo; lia.
      * intros n L. destruct (Nat.leb_spec n M), (Nat.leb_spec (Datatypes.S n) M); try lia; [apply Sl; lia|]. replace n with M by lia. lia.
      * intros i L. destruct (Nat.eq_dec i (Datatypes.S N)) as [->|D]; [exists (Datatypes.S M); split; [lia|]; destruct (Nat.leb_spec (Datatypes.S M) M); [lia|reflexivity]|].
        destruct (On i ltac:(lia)) as (n & Ln & Q). exists n. split; [lia|]. destruct (Nat.leb_spec n M); [exact Q|lia].
Qed.

Section WORLD.
Context {Tm : times}.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat).
Variables (ca : caps) (ph : nat) (cd : D.code) (date : bytes -> Z) (page : nat -> bytes) (etag : NgxFile.stat -> bytes).
Local Abbreviation Mstep := (mstep K Sg kf cap thr tries).
Local Abbreviation Mrun := (mrun K Sg kf cap thr tries).
Local Abbreviation Mhist := (mhist K Sg kf cap thr tries).
Local Abbreviation Sstep := (sstep ca ph cd date page etag).
Local Abbreviation Shist := (shist ca ph cd date page etag).
Local Abbreviation role := (FR.file_role cd date page etag).

(** ** The state, and what joins the two *)
Record joint := Joined { j_hap : mst K; j_srv : server }.
Definition line_at (j : joint) (c : nat) : line := w_ln (j_srv j) c.
(** The octets of the server that have arrived at HAProxy. *)
Definition here (a : line) : bytes := firstn (a_out a) (D.s_wire (side_of a)).
Definition shuts (b : bst) : bool := match b_ph b with CClosing | CClosed => true | _ => false end.
Record Hap_law (j : joint) (m' : mst K) : Prop := mkHapLaw {
  jl_read : forall c, starts (from_server K m' c) (here (line_at j c));
  jl_write : forall c, to_server K m' c = to_server K (j_hap j) c \/ a_told (line_at j c) = None \/ a_told (line_at j c) = Some Fin;
  jl_end : forall c, l_gone (m_pool m') c = Some Ended -> l_gone (m_pool (j_hap j)) c = Some Ended \/ a_told (line_at j c) <> None }.
Record Srv_law (j : joint) (s' : server) : Prop := mkSrvLaw {
  js_in : forall c, starts (a_in (w_ln s' c)) (to_server K (j_hap j) c);
  js_end : forall c, a_end (w_ln s' c) = a_end (line_at j c) \/ match a_end (w_ln s' c) with
    | Some Fin => b_ph (u_back (m_up (j_hap j) c)) = CClosed /\ a_in (w_ln s' c) = to_server K (j_hap j) c | Some Rst => shuts (u_back (m_up (j_hap j) c)) = true | _ => True end;
  js_new : forall c, a_acc (w_ln s' c) <> None -> a_acc (line_at j c) <> None \/ used (m_up (j_hap j) c) = true }.
Inductive jstep (j : joint) : joint -> Prop :=
| JsHap m' : Mstep (j_hap j) m' -> Hap_law j m' -> jstep j (Joined m' (j_srv j))
| JsSrv s' : Sstep (j_srv j) s' -> Srv_law j s' -> jstep j (Joined (j_hap j) s').
Record jstart (j : joint) : Prop := mkJstart { jt_hap : minit K Sg (j_hap j); jt_srv : sstart (j_srv j) }.
Definition jhist : (nat -> joint) -> nat -> Prop := Hist jstart jstep.

(** ** From each side *)
Theorem joint_hap h M : jhist h M -> exists g N f, Mhist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = j_hap (h n)) /\
  (forall n, n < M -> f (S n) <= S (f n)) /\ forall i, i <= N -> exists n, n <= M /\ f n = i.
Proof. intros [I St]. apply squeeze; [exact (jt_hap _ I)|]. intros n L. destruct (St n L); cbn; auto. Qed.
Theorem joint_srv h M : jhist h M -> exists g N f, Shist g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ (forall n, n <= M -> g (f n) = j_srv (h n)) /\
  (forall n, n < M -> f (S n) <= S (f n)) /\ forall i, i <= N -> exists n, n <= M /\ f n = i.
Proof. intros [I St]. apply squeeze; [exact (jt_srv _ I)|]. intros n L. destruct (St n L); cbn; auto. Qed.
Corollary hap_run h M n : jhist h M -> n <= M -> Mrun (j_hap (h n)).
Proof. intros H L. destruct (joint_hap _ _ H) as (g & N & f & G & Fm & Mo & A & _). rewrite <- (A n L). apply (hist_run _ _ _ _ _ _ g N); [exact G|]. rewrite <- Fm. apply Mo; lia. Qed.
Definition view_of (j : joint) : svc role nat := view cd date page etag (j_srv j).
Theorem joint_hosts : Hosted role nat view_of jstart jstep.
Proof.
  destruct (server_hosts ca ph cd date page etag) as [A B]. split; [intros j I; exact (A _ (jt_srv _ I))|]. intros j j' [m' _ _|s' S _]; [|exact (B _ _ S)]. apply SvBring; intros c; [apply starts_refl|reflexivity].
Qed.

(** ** What holds on each line *)
Hypothesis One : 0 < cp_req ca.
Corollary srv_good h M n : jhist h M -> n <= M -> Good ca ph cd date page etag (j_srv (h n)).
Proof. intros H L. destruct (joint_srv _ _ H) as (g & N & f & G & Fm & Mo & A & _). rewrite <- (A n L). apply (good_all _ _ _ _ _ _ One g N); [exact G|]. rewrite <- Fm. apply Mo; lia. Qed.
Record Fit (j : joint) : Prop := mkFit {
  ft_read : forall c, starts (from_server K (j_hap j) c) (here (line_at j c));
  ft_in : forall c, starts (a_in (line_at j c)) (to_server K (j_hap j) c);
  ft_fin : forall c, a_end (line_at j c) = Some Fin -> b_ph (u_back (m_up (j_hap j) c)) = CClosed /\ a_in (line_at j c) = to_server K (j_hap j) c;
  ft_used : forall c, a_acc (line_at j c) <> None -> used (m_up (j_hap j) c) = true }.
Lemma here_grows s s' c : Sstep s s' -> a_out (w_ln s c) <= wrote (w_ln s c) -> starts (here (w_ln s c)) (here (w_ln s' c)).
Proof.
  intros S L. assert (Q : starts (D.s_wire (side_of (w_ln s c))) (D.s_wire (side_of (w_ln s' c))) /\ a_out (w_ln s c) <= a_out (w_ln s' c)).
  { destruct (step_line _ _ _ _ _ _ _ _ c S) as [->|O|V _ Wk _ _|V e1 e2 _ _ -> _ _ _|V _ _ ->|V wr e x _ _ _ -> _ _]; try (split; [apply starts_refl|reflexivity]).
    - destruct O; unfold side_of; cbn; (split; [apply starts_refl|lia]).
    - destruct Wk as [x e1 e2 w St _ _ _ _ _ _]. split; [|reflexivity]. destruct (NgxFacts.on_wire _ _ (FR.role_onward _ _ _ _ _ _ St)) as (z & E). exists z. exact E.
    - destruct wr; (split; [apply starts_refl|reflexivity]). }
  destruct Q as ((z & E) & Le). unfold here, wrote in *. rewrite E. exists (firstn (a_out (w_ln s' c) - a_out (w_ln s c)) (skipn (a_out (w_ln s c)) (D.s_wire (side_of (w_ln s c)) ++ z))).
  replace (firstn (a_out (w_ln s c)) (D.s_wire (side_of (w_ln s c)))) with (firstn (a_out (w_ln s c)) (D.s_wire (side_of (w_ln s c)) ++ z)) by (rewrite firstn_app; replace (a_out (w_ln s c) - _) with 0 by lia; cbn; apply app_nil_r).
  set (w := _ ++ z). rewrite <- (firstn_skipn (a_out (w_ln s c)) w) at 1. rewrite firstn_app, firstn_firstn, length_firstn. rewrite Nat.min_r by lia. f_equal.
  destruct (Nat.le_gt_cases (a_out (w_ln s c)) (len w)) as [Q|Q]; [now rewrite Nat.min_l by exact Q|]. rewrite (skipn_all2 w) by lia. now rewrite !firstn_nil.
Qed.
Theorem fit_all h M n : jhist h M -> n <= M -> Fit (h n).
Proof.
  intros H. induction n as [|n IH]; intros L.
  - destruct (hi_start _ _ _ _ H) as [(B & E) I]. split; intros c; unfold line_at; rewrite (st_ln _ I), ?E; cbn; try discriminate; try congruence; eexists; reflexivity.
  - specialize (IH ltac:(lia)). pose proof (srv_good _ _ n H ltac:(lia)) as G. destruct IH as [F1 F2 F3 F4]. destruct (hi_step _ _ _ _ H n L) as [m' S [J1 J2 J3]|s' S [J1 J2 J3]]; split; intros c; unfold line_at in *; cbn [j_hap j_srv] in *.
    + exact (J1 c).
    + refine (starts_trans _ _ _ (F2 c) _). destruct (lo_sent _ _ (proj1 (m_onward _ _ _ _ _ _ _ _ S) c)) as (z & Z). exists z. exact Z.
    + intros E. destruct (F3 c E) as (P & Q). destruct (m_onward _ _ _ _ _ _ _ _ S) as (U & _). split; [exact (lo_shut _ _ (U c) P)|]. rewrite (closed_sent _ _ _ _ _ _ _ _ _ S P). exact Q.
    + intros E. specialize (F4 c E). destruct (m_onward _ _ _ _ _ _ _ _ S) as (U & _). destruct (lo_for _ _ (U c)) as (z & Z). unfold used in *. rewrite Z. destruct (u_for _); [discriminate F4|reflexivity].
    + refine (starts_trans _ _ _ (F1 c) _). exact (here_grows _ _ c S (fn_out _ _ _ _ _ _ _ _ _ (go_ln _ _ _ _ _ _ _ G c))).
    + exact (J1 c).
    + intros E. destruct (J2 c) as [Q|Q]; [|rewrite E in Q; exact Q]. rewrite Q in E. destruct (F3 c E) as (P & Q'). split; [exact P|]. destruct (J1 c) as (z & Z). destruct (in_grows _ _ _ _ c (ho_step _ _ _ _ _ (server_hosts ca ph cd date page etag) _ _ S)) as (y & Y). cbn in Y.
      assert (len z = 0 /\ len y = 0) as (Z0 & _) by (apply (f_equal (@List.length _)) in Z, Y, Q'; rewrite length_app in Z, Y; lia). destruct z; [|discriminate Z0]. rewrite app_nil_r in Z. congruence.
    + intros E. destruct (J3 c E) as [Q|Q]; [exact (F4 c Q)|exact Q].
Qed.
End WORLD.
