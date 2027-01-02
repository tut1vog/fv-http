(** * DELTA-O95 (file CacheWorld): which connection of a cache is used, and which
      is closed for another

    [CapWorld.chist] bounds how many connections to the origin a worker keeps.
    It says nothing of which one the next request gets, or which one goes when
    there is no room.  nginx has a queue for that (the module keepalive of the
    upstream), and here it is put beside the state; no step is added and none is
    changed ([cache_under]), so the rules only take executions away.

    Two records are kept:
    - [z_ord W]: the connections in the cache of worker [W], the one that was
      given back last at the head (kp->conf->cache);
    - [z_out W]: the connection that [W] is giving back while it has closed
      another one to make room.  In the source both are one call of
      ngx_http_upstream_free_keepalive_peer; here they are two steps, for the
      layers below change one connection at a time, and between them the worker
      does nothing else ([OuWait]).

    The rules ([Turns]):
    - [tu_take]: an attempt takes the head of the queue; it opens a connection
      only if the queue is empty.  There is one address and one location, so
      each connection in the queue is fit
      (ngx_http_upstream_get_keepalive_peer);
    - [tu_shut]: a connection in the queue is closed only for a cause
      ([Why_shut]): its timer, something that came or an end that was found
      (ngx_http_upstream_keepalive_close_handler), the worker winds up or is no
      more, or the room is needed;
    - [tu_out]: room is made only when the queue is full and a connection is
      given back that may be kept; then the last of the queue is closed, and the
      next thing that the worker does is to put that connection at the head.

    Read by hand from nginx 1.31.10 (docs/delta-o95.md has the lines).

    - [cache_under]: each execution is one of [chist];
    - [line_step]: what one step does to a queue: nothing, or one of four things;
    - [rank_all]: the queue is what the worker keeps, each once; in each state.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxChunk.
From DMNgxProxy Require NgxProxy NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld LifeWorld LifeTime LifeEnd CapWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The queue *)
Definition here (c : nat) (l : list nat) : bool := existsb (Nat.eqb c) l.
Lemma here_in c l : here c l = true <-> In c l.
Proof. unfold here. rewrite existsb_exists. split; [intros (x & I & E); apply Nat.eqb_eq in E; now subst|intros I; exists c; split; [exact I|apply Nat.eqb_refl]]. Qed.
(** What came in goes to the head; the others stay in their order. *)
Definition line_next (f : nat -> bool) (all ord : list nat) : list nat := filter (fun c => negb (here c ord)) all ++ filter f ord.
Lemma filter_all {A : Type} (f : A -> bool) l : (forall a, In a l -> f a = true) -> filter f l = l.
Proof. induction l as [|a l IH]; intros H; [reflexivity|]. cbn. rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]. intros b I. apply H. now right. Qed.
Lemma filter_no {A : Type} (f : A -> bool) l : (forall a, In a l -> f a = false) -> filter f l = [].
Proof. induction l as [|a l IH]; intros H; [reflexivity|]. cbn. rewrite (H a (or_introl eq_refl)). apply IH. intros b I. apply H. now right. Qed.
Lemma filter_one (f : nat -> bool) l d : NoDup l -> In d l -> f d = true -> (forall a, In a l -> a <> d -> f a = false) -> filter f l = [d].
Proof.
  induction l as [|a l IH]; intros N I D H; [destruct I|]. inversion N as [|? ? Na Nl]; subst. cbn. destruct (Nat.eq_dec a d) as [->|Ne].
  - rewrite D, filter_no; [reflexivity|]. intros b Ib. apply H; [now right|]. intros ->. contradiction.
  - rewrite (H a (or_introl eq_refl) Ne). destruct I as [I|I]; [contradiction|]. apply IH; auto. intros b Ib. apply H. now right.
Qed.
Lemma filter_but (f : nat -> bool) l d : NoDup l -> In d l -> f d = false -> (forall a, In a l -> a <> d -> f a = true) -> exists a b, l = a ++ d :: b /\ filter f l = a ++ b.
Proof.
  intros N I D H. destruct (in_split _ _ I) as (a & b & ->). exists a, b. split; [reflexivity|]. pose proof (NoDup_remove_2 _ _ _ N) as Nd. rewrite filter_app. cbn. rewrite D, !filter_all; [reflexivity| |].
  - intros x Ix. apply H; [apply in_or_app; right; right; exact Ix|]. intros ->. apply Nd, in_or_app. now right.
  - intros x Ix. apply H; [apply in_or_app; left; exact Ix|]. intros ->. apply Nd, in_or_app. now left.
Qed.

(** ** The state *)
Record qworld := QW { z_c : cworld; z_ord : wid -> list nat; z_out : wid -> option nat }.
Definition z_t (q : qworld) : tworld := r_t (z_c q).
Definition z_w (q : qworld) : oworld := t_w (z_t q).
Definition ord_next (q : qworld) (t' : tworld) (W : wid) : list nat := line_next (parked t' W) (parks t' W) (z_ord q W).
(** The slot of the timer of a connection in the cache. *)
Definition cq (c : nat) : slot := Slot (Up c) Front false.
(** Octets, or an end, that the worker has not read. *)
Definition Heard (l : lworld) (c : nat) : Prop := told l (Up c) Back <> None \/ took (l_w l) (Up c) Front < arrived l (Up c) Back.
(** An attempt takes a connection. *)
Definition Takes_up (w w' : oworld) (k d : nat) : Prop := X.tx_on (tx_of w k) = None /\ X.tx_on (tx_of w' k) = Some d.
(** The worker does nothing. *)
Record Waits_on (t t' : tworld) (W : wid) : Prop := mkWaitsOn {
  wo_ends : forall i s, owner t' i s = Some W -> same_end (t_w t) (t_w t') i s; wo_clk : t_clk t' W = t_clk t W; wo_ph : t_ph t' W = t_ph t W;
  wo_flags : forall k, t_acc t' (Dn k) = Some W -> l_sent (t_l t') k = l_sent (t_l t) k /\ l_saw (t_l t') k = l_saw (t_l t) k; wo_acc : forall i, t_acc t' i = Some W -> t_acc t i = Some W }.

Section CAPS.
Context {Tm : times}.
Variables (ca : caps) (ph : nat).
(** [d] may be kept: its response is over, its request was sent whole, and it is
    below the limits (the checks at the head of
    ngx_http_upstream_free_keepalive_peer). *)
Record Goes_back (c : cworld) (W : wid) (d : nat) : Prop := mkGoesBack {
  gb_who : exists k x, t_acc (r_t c) (Dn k) = Some W /\ tx_of (t_w (r_t c)) k = Some x /\ X.t_ph x = X.TDone d false /\ X.t_put x = len (X.t_text x);
  gb_num : asks (t_w (r_t c)) d < cu_req ca; gb_age : exists b, r_born c (Up d) Front = Some b /\ t_clk (r_t c) W <= b + cu_ms ca }.
Inductive Why_shut (q : qworld) (o' : option nat) (W : wid) (c : nat) : Prop :=
| CzTime e : First_due (z_t q) W (cq c) e -> Why_shut q o' W c
| CzHeard : Heard (t_l (z_t q)) c -> Why_shut q o' W c
| CzStops : t_ph (z_t q) W <> Run -> Why_shut q o' W c
| CzRoom l d : z_ord q W = l ++ [c] -> z_out q W = None -> o' = Some d -> Why_shut q o' W c.
Inductive outs (q : qworld) (t' : tworld) (W : wid) : option nat -> Prop :=
| OuNone : z_out q W = None -> outs q t' W None
| OuEvict l c d : z_out q W = None -> t_ph (z_t q) W = Run -> z_ord q W = l ++ [c] -> len (z_ord q W) = cu_room ca -> quit (t_w t') (Up c) Front = true -> Goes_back (z_c q) W d -> outs q t' W (Some d)
| OuWait d : z_out q W = Some d -> Waits_on (z_t q) t' W -> outs q t' W (Some d)
| OuBack d k : z_out q W = Some d -> Ends (z_w q) (t_w t') k d -> quit (t_w t') (Up d) Front = false -> outs q t' W None
(* it is killed *)
| OuDead d : z_out q W = Some d -> t_ph t' W = Dead -> outs q t' W None.
Record Turns (q : qworld) (t' : tworld) (o' : wid -> option nat) : Prop := mkTurns {
  tu_take : forall W k d, t_acc (z_t q) (Dn k) = Some W -> Takes_up (z_w q) (t_w t') k d -> match z_ord q W with [] => con_o (z_w q) d = None | c :: _ => d = c end;
  tu_shut : forall W c, In c (z_ord q W) -> quit (t_w t') (Up c) Front = true -> Why_shut q (o' W) W c;
  tu_out : forall W, outs q t' W (o' W) }.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Chist := (chist ca ph rd cd1 cd2 hostv).
Inductive qstep (q : qworld) : qworld -> Prop := QsStep t' o' : Tstep (z_t q) t' -> Within ca ph (z_c q) t' -> Turns q t' o' -> qstep q (QW (next ca ph (z_c q) t') (ord_next q t') o').
Record qstart (q : qworld) : Prop := mkQstart { qs_c : cstart (z_c q); qs_ord : forall W, z_ord q W = []; qs_out : forall W, z_out q W = None }.
Definition qhist : (nat -> qworld) -> nat -> Prop := Hist.Hist qstart qstep.

(** ** The same executions *)
Theorem cache_under h M : qhist h M -> Chist (fun n => z_c (h n)) M.
Proof. intros [I S]. split; [exact (qs_c _ I)|]. intros n L. destruct (S n L) as [t' o' T R _]. exact (CsStep _ _ _ _ _ _ _ t' T R). Qed.

(** ** One step changes one connection *)
Lemma one_con w w' : Step w w' -> exists d, forall c, c <> d -> con_o w' c = con_o w c /\ forall k, X.tx_on (tx_of w' k) = Some c <-> X.tx_on (tx_of w k) = Some c.
Proof.
  intros [k e ev _ _ _ _|k p' S _ _ _|d u o' _ _ _]; [exists 0; split; [reflexivity|intros; apply iff_refl]| |exists 0; split; [reflexivity|intros; apply iff_refl]].
  assert (Go : forall d, (forall c, c <> d -> nth_error (X.p_cs p') c = con_o w c /\ (X.tx_on (X.p_tx p') = Some c <-> X.tx_on (tx_of w k) = Some c)) -> exists d, forall c, c <> d -> con_o (OWorld (o_ev w) (after (o_px w) k p') (o_or w)) c = con_o w c /\ forall j, X.tx_on (tx_of (OWorld (o_ev w) (after (o_px w) k p') (o_or w)) j) = Some c <-> X.tx_on (tx_of w j) = Some c).
  { intros d H. exists d. intros c N. destruct (H c N) as (A & B). split; [exact A|]. intros j. unfold tx_of. cbn [o_px]. destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite after_at; exact B|now rewrite after_off by exact Nj]. }
  pose proof (pbody_deal _ _ _ _ S) as De. destruct De as [(T & _ & Z)|[(d & v & T & _ & T' & _ & _ & _ & El & _)|[(d & u & v & T & T' & G & _)|(d & u & _ & T & _ & G)]]]; cbn [as_one X.p_cs X.p_tx] in *; unfold con_o, tx_of in *.
  - destruct Z as [E|(d & u & v & _ & G)]; [apply (Go 0); intros c _; rewrite E, T; split; [reflexivity|intros; apply iff_refl]|apply (Go d); intros c N; rewrite T; split; [exact (gs_else _ _ _ _ _ G c N)|intros; apply iff_refl]].
  - apply (Go d). intros c N. split; [exact (El c N)|]. rewrite T, T'. split; intros Q; congruence.
  - apply (Go d). intros c N. split; [exact (gs_else _ _ _ _ _ G c N)|]. rewrite T, T'. split; intros Q; congruence.
  - apply (Go d). intros c N. rewrite T. split; [exact (gs_else _ _ _ _ _ G c N)|intros; apply iff_refl].
Qed.
Lemma t_one t t' : Tstep t t' -> exists d, forall c, c <> d -> con_o (t_w t') c = con_o (t_w t) c /\ forall k, X.tx_on (tx_of (t_w t') k) = Some c <-> X.tx_on (tx_of (t_w t) k) = Some c.
Proof using Type. intros S. destruct (t_or_w _ _ _ _ _ _ S) as [->|Q]; [exists 0; split; [reflexivity|intros k; split; exact (fun T => T)]|exact (one_con _ _ Q)]. Qed.
Lemma free_same w w' c : con_o w' c = con_o w c -> (forall k, X.tx_on (tx_of w' k) = Some c <-> X.tx_on (tx_of w k) = Some c) -> Free w' c <-> Free w c.
Proof. intros E H. unfold Free, Open. rewrite E. split; intros (A & B); (split; [exact A|]); intros k T; apply (B k), H; exact T. Qed.
Lemma t_cons t t' c : Tstep t t' -> con_o (t_w t) c <> None -> con_o (t_w t') c <> None.
Proof. intros S. destruct (t_or_w _ _ _ _ _ _ S) as [->|Q]; [auto|exact (mo_con _ _ (moves_step _ _ _ _ _ _ Q) c)]. Qed.
Lemma t_quits t t' c : Tstep t t' -> quit (t_w t) (Up c) Front = true -> quit (t_w t') (Up c) Front = true.
Proof. intros S. destruct (t_or_w _ _ _ _ _ _ S) as [->|Q]; [auto|exact (quit_stays _ _ _ _ _ _ _ _ Q)]. Qed.
Lemma t_own_back t t' c W : Tidy t -> Tstep t t' -> t_own t' c = Some W -> con_o (t_w t) c <> None -> t_own t c = Some W.
Proof.
  intros T S O N. destruct (t_own t c) as [V|] eqn:Ov; [pose proof (t_owner _ _ _ _ _ _ (Up c) Front V S Ov) as Z; cbn in Z; congruence|]. apply (ho_own _ (td_home _ T)) in Ov. contradiction.
Qed.

(** ** What holds of a queue *)
Record Rank (q : qworld) : Prop := mkRank {
  ra_fact : Fact ca ph (z_c q); ra_in : forall W c, In c (z_ord q W) <-> Free (z_w q) c /\ t_own (z_t q) c = Some W; ra_nd : forall W, NoDup (z_ord q W);
  ra_out : forall W d, z_out q W = Some d -> t_ph (z_t q) W = Run /\ S (len (z_ord q W)) = cu_room ca /\ exists k, t_acc (z_t q) (Dn k) = Some W /\ X.tx_on (tx_of (z_w q) k) = Some d }.
(** *** What one step does to it *)
Inductive turn (q : qworld) (t' : tworld) (o' : option nat) (W : wid) : Prop :=
| TnSame : ord_next q t' W = z_ord q W -> turn q t' o' W
| TnBack k d : Ends (z_w q) (t_w t') k d -> t_acc (z_t q) (Dn k) = Some W -> Free (t_w t') d -> ~ In d (z_ord q W) -> ord_next q t' W = d :: z_ord q W -> turn q t' o' W
| TnTake k d l : Takes_up (z_w q) (t_w t') k d -> t_acc (z_t q) (Dn k) = Some W -> z_ord q W = d :: l -> ord_next q t' W = l -> turn q t' o' W
| TnShut c a b : z_ord q W = a ++ c :: b -> ord_next q t' W = a ++ b -> quit (z_w q) (Up c) Front = false -> quit (t_w t') (Up c) Front = true -> Why_shut q o' W c -> turn q t' o' W.
Theorem line_step q t' o' W : Rank q -> Tstep (z_t q) t' -> Turns q t' o' -> turn q t' (o' W) W.
Proof.
  intros [F In_ Nd _] S R. pose proof (fa_tidy _ _ _ F) as Td. pose proof (fa_user _ _ _ F) as Lu. pose proof (t_last _ _ _ _ _ _ S Lu) as Lu'. fold (z_t q) in *. destruct (t_one _ _ S) as (d & One).
  assert (Pk : forall c, parked t' W c = true <-> Free (t_w t') c /\ t_own t' c = Some W) by (intros c; exact (parked_is _ _ _ Lu')).
  assert (Con : forall c, Free (z_w q) c -> con_o (z_w q) c <> None) by (intros c ((u & E & _) & _); congruence).
  assert (Ot : forall c, c <> d -> parked t' W c = true <-> In c (z_ord q W)).
  { intros c N. destruct (One c N) as (A & B). rewrite Pk, In_. pose proof (free_same _ _ c A B) as Fs. fold (z_w q) in Fs. rewrite Fs. split; intros (Q & O); (split; [exact Q|]).
    - exact (t_own_back _ _ _ _ Td S O (Con _ Q)).
    - exact (t_owner _ _ _ _ _ _ (Up c) Front W S O). }
  assert (Pa : forall c, In c (parks t' W) <-> parked t' W c = true) by (intros c; rewrite (parks_in _ _ _ Lu'), Pk; tauto).
  unfold ord_next, line_next. destruct (in_dec Nat.eq_dec d (z_ord q W)) as [I|I], (parked t' W d) eqn:P.
  - (* still there *) apply TnSame. unfold ord_next, line_next. rewrite filter_no, filter_all; [reflexivity| |].
    + intros c Ic. destruct (Nat.eq_dec c d) as [->|N]; [exact P|now apply Ot].
    + intros c Ic. apply negb_false_iff, here_in. destruct (Nat.eq_dec c d) as [->|N]; [exact I|]. apply Ot; [exact N|now apply Pa].
  - (* it is there no more *)
    assert (Ne : filter (fun c => negb (here c (z_ord q W))) (parks t' W) = []).
    { apply filter_no. intros c Ic. apply negb_false_iff, here_in. destruct (Nat.eq_dec c d) as [->|N]; [exact I|]. apply Ot; [exact N|now apply Pa]. }
    destruct (filter_but (parked t' W) _ d (Nd W) I P) as (a & b & E & E'); [intros c Ic N; now apply Ot|].
    pose proof (proj1 (In_ W d) I) as (Fr & Ow). pose proof (t_owner _ _ _ _ _ _ (Up d) Front W S Ow) as Ow'. cbn in Ow'. assert (Nf : ~ Free (t_w t') d) by (intros Q; assert (parked t' W d = true) by (apply Pk; auto); congruence).
    destruct (t_lent _ _ _ _ _ _ d S) as [_ _ Ho|_ _ _ (k & T & T')].
    + assert (Op : ~ Open (t_w t') d) by (intros Q; apply Nf; split; [exact Q|]; intros k T; apply (proj2 Fr k), Ho, T).
      assert (Q : quit (t_w t') (Up d) Front = true). { cbn. destruct (con_o (t_w t') d) as [u|] eqn:Eu; [|destruct (t_cons _ _ d S (Con _ Fr) Eu)]. destruct (X.u_open u) eqn:Ou; [|reflexivity]. destruct Op. exists u. auto. }
      apply (TnShut _ _ _ _ d a b E); [unfold ord_next, line_next; now rewrite Ne, E'|exact (open_quit _ _ (proj1 Fr))|exact Q|exact (tu_shut _ _ _ R W d I Q)].
    + assert (Ac : t_acc (z_t q) (Dn k) = Some W).
      { pose proof (ho_tx _ (home_step _ _ _ _ _ _ S (td_home _ Td)) k d T') as (_ & A). rewrite Ow' in A. destruct (work_case _ _ _ _ _ _ S) as [El|(_ & Ea & _)]; [unfold t_w in T, T'; rewrite El in T'; congruence|congruence]. }
      pose proof (tu_take _ _ _ R W k d Ac (conj T T')) as Hd. rewrite E in Hd. destruct a as [|x a]; cbn [app] in Hd.
      * apply (TnTake _ _ _ _ k d b (conj T T') Ac E). unfold ord_next, line_next. now rewrite Ne, E'.
      * exfalso. subst x. pose proof (Nd W) as N. rewrite E in N. cbn in N. inversion N as [|? ? N1 _]; subst. apply N1, in_or_app. right. now left.
  - (* it is given back *)
    pose proof (proj1 (Pk d) P) as (Fr & Ow'). destruct (t_lent _ _ _ _ _ _ d S) as [_ Q _|_ _ Q _]; [|contradiction].
    assert (Cd : con_o (z_w q) d <> None). { destruct (Q Fr) as [Q1|(k & T & _)]; [exact (Con _ Q1)|]. intros N. apply (ho_own _ (td_home _ Td)) in N. destruct (ho_tx _ (td_home _ Td) k d T). contradiction. }
    pose proof (t_own_back _ _ _ _ Td S Ow' Cd) as Ow. destruct (Q Fr) as [Q1|(k & En)]; [destruct I; apply In_; auto|].
    pose proof (ho_tx _ (td_home _ Td) k d (proj1 En)) as (_ & A). apply (TnBack _ _ _ _ k d En); [congruence|exact Fr|exact I|]. unfold ord_next, line_next. rewrite (filter_one _ _ d (parks_nd _ _)).
    + cbn [app]. f_equal. apply filter_all. intros c Ic. destruct (Nat.eq_dec c d) as [->|N]; [contradiction|now apply Ot].
    + now apply Pa.
    + apply negb_true_iff. destruct (here d (z_ord q W)) eqn:H; [apply here_in in H; contradiction|reflexivity].
    + intros c Ic N. apply negb_false_iff, here_in. apply Ot; [exact N|now apply Pa].
  - apply TnSame. unfold ord_next, line_next. rewrite filter_no, filter_all; [reflexivity| |].
    + intros c Ic. destruct (Nat.eq_dec c d) as [->|N]; [contradiction|now apply Ot].
    + intros c Ic. apply negb_false_iff, here_in. destruct (Nat.eq_dec c d) as [->|N]; [apply Pa in Ic; congruence|]. apply Ot; [exact N|now apply Pa].
Qed.
Hypotheses (One : 0 < cp_req ca) (Two : 0 < cu_req ca).
Lemma rank_start q : qstart q -> Rank q.
Proof.
  intros [C O U]. pose proof (fact_start ca ph rd One Two _ C) as F. split; [exact F| | |].
  - intros W c. rewrite O. split; [intros []|]. intros (_ & Q). unfold z_t in Q. rewrite (ts_own _ (cs_t _ C)) in Q. discriminate Q.
  - intros W. rewrite O. constructor.
  - intros W d. rewrite U. discriminate.
Qed.
Lemma ord_is q t' W c : Rank q -> Tstep (z_t q) t' -> In c (ord_next q t' W) <-> Free (t_w t') c /\ t_own t' c = Some W.
Proof.
  intros [F In_ Nd _] S. pose proof (t_last _ _ _ _ _ _ S (fa_user _ _ _ F)) as Lu'. rewrite <- (parks_in _ _ _ Lu'). unfold ord_next, line_next. rewrite in_app_iff, !filter_In, negb_true_iff. assert (P : parked t' W c = true <-> In c (parks t' W)) by (rewrite (parked_is _ _ _ Lu'), (parks_in _ _ _ Lu'); tauto). rewrite P.
  destruct (here c (z_ord q W)) eqn:H; [apply here_in in H|]; tauto.
Qed.
Lemma shorter (q : qworld) t' o' W c : Rank q -> Tstep (z_t q) t' -> Turns q t' o' -> In c (z_ord q W) -> quit (t_w t') (Up c) Front = true -> S (len (ord_next q t' W)) = len (z_ord q W).
Proof.
  intros Ra S R I Q. assert (N : ~ In c (ord_next q t' W)) by (intros I'; apply (ord_is q t' W c Ra S) in I' as ((O & _) & _); rewrite (open_quit _ _ O) in Q; discriminate Q).
  destruct (line_step q t' o' W Ra S R) as [E|k d _ _ _ _ E|k d l _ _ E E'|x a b E E' _ _ _].
  - rewrite E in N. contradiction.
  - rewrite E in N. destruct N. now right.
  - rewrite E, E'. reflexivity.
  - rewrite E, E', !length_app. cbn. lia.
Qed.
Lemma waits_line q t' o' W : Rank q -> Tstep (z_t q) t' -> Turns q t' o' -> Waits_on (z_t q) t' W -> ord_next q t' W = z_ord q W.
Proof.
  intros Ra S R Wo. pose proof (td_home _ (fa_tidy _ _ _ (ra_fact _ Ra))) as Ho. fold (z_t q) in Ho.
  assert (Tx : forall k, t_acc (z_t q) (Dn k) = Some W -> tx_of (t_w t') k = tx_of (z_w q) k).
  { intros k A. pose proof (wo_ends _ _ _ Wo (Dn k) Back (t_owner _ _ _ _ _ _ (Dn k) Back W S A)) as Q. cbn [same_end] in Q. unfold tx_of, z_w. now rewrite Q. }
  destruct (line_step q t' o' W Ra S R) as [E|k d (T & T') A _ _ _|k d l (T & T') A _ _|c a b E _ Q Q' _]; [exact E|rewrite (Tx k A) in T'; congruence|rewrite (Tx k A) in T'; congruence|]. exfalso.
  assert (I : In c (z_ord q W)) by (rewrite E; apply in_or_app; right; now left). apply (ra_in _ Ra) in I as (_ & O). pose proof (wo_ends _ _ _ Wo (Up c) Front (t_owner _ _ _ _ _ _ (Up c) Front W S O)) as Se. cbn [same_end] in Se. cbn [quit] in Q, Q'. unfold z_w in Q. rewrite Se in Q'. congruence.
Qed.
Theorem rank_step q q' : qstep q q' -> Rank q -> Rank q'.
Proof.
  intros [t' o' S Wi R] Ra. pose proof (ra_fact _ Ra) as F. pose proof (fact_step ca ph rd cd1 cd2 hostv One Two _ _ (CsStep _ _ _ _ _ _ _ t' S Wi) F) as F'. split; cbn [z_c z_ord z_out].
  - exact F'.
  - intros W c. exact (ord_is q t' W c Ra S).
  - intros W. destruct (line_step q t' o' W Ra S R) as [->|k d _ _ _ N ->|k d l _ _ E ->|c a b E -> _ _ _]; pose proof (ra_nd _ Ra W) as Nd; [exact Nd|constructor; assumption|rewrite E in Nd; now inversion Nd|rewrite E in Nd; exact (NoDup_remove_1 _ _ _ Nd)].
  - intros W d E. pose proof (tu_out _ _ _ R W) as U. rewrite E in U. unfold z_w, z_t. cbn [z_c next r_t]. inversion U as [|l c d0 Ou P Eo Le Q G|d0 Ou Wo| |]; subst d0.
    + assert (I : In c (z_ord q W)) by (rewrite Eo; apply in_or_app; right; now left). pose proof (shorter q t' o' W c Ra S R I Q) as Sh. destruct (gb_who _ _ _ G) as (k & x & A & Ex & Ph & _). fold (z_t q) in *. fold (z_w q) in Ex.
      assert (T : X.tx_on (tx_of (z_w q) k) = Some d) by (rewrite Ex; cbn; now rewrite Ph). assert (Cx : Free (z_w q) c) by now apply (ra_in _ Ra W c).
      destruct (t_one _ _ S) as (y & Oy). destruct (Nat.eq_dec c y) as [->|Ny].
      2: { exfalso. destruct (Oy c Ny) as (A1 & A2). apply (free_same _ _ c A1 A2) in Cx. rewrite (open_quit _ _ (proj1 Cx)) in Q. discriminate Q. }
      assert (Nd : d <> y) by (intros ->; exact (proj2 Cx k T)).
      split; [|split; [lia|exists k; split; [exact (t_owner _ _ _ _ _ _ (Dn k) Back W S A)|now apply Oy]]].
      destruct (work_case _ _ _ _ _ _ S) as [El|(Pp & _)]; [|congruence]. exfalso. unfold t_w in Q. rewrite El in Q. fold (t_w (z_t q)) in Q. fold (z_w q) in Q. rewrite (open_quit _ _ (proj1 Cx)) in Q. discriminate Q.
    + destruct (ra_out _ Ra W d Ou) as (P & Le & k & A & T). split; [rewrite (wo_ph _ _ _ Wo); exact P|]. split; [now rewrite (waits_line q t' o' W Ra S R Wo)|]. exists k. pose proof (t_owner _ _ _ _ _ _ (Dn k) Back W S A) as A'. split; [exact A'|].
      pose proof (wo_ends _ _ _ Wo (Dn k) Back A') as Q. cbn [same_end] in Q. unfold tx_of in *. rewrite Q. exact T.
Qed.
Theorem rank_all h M n : qhist h M -> n <= M -> Rank (h n).
Proof. intros H L. exact (Hist.hist_all _ _ Rank h M rank_start (fun a b J S => rank_step a b S J) H n L). Qed.
End WORLD.
End CAPS.
