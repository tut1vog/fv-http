(** * DELTA-D2-B (file TryBook): the attempts of each request, in order, and how
      each one ended

    A request of a client may be tried on several connections, one after the
    other.  The state keeps each attempt (its connection, its place there, the
    request of the client that it is for, its text) but not their order, nor
    how one ended.  [trun] writes both down beside an execution of the pool:
    [Beg c j k n]: request [j] of connection [c] is an attempt for request [n]
    of client [k]; [End c j k n f]: that attempt ended, as [f] says.  [tries]
    reads an entry off the states before and after one step; no step is asked
    for it, and each execution has such a book ([run_trun]).

    The ends ([fate]) are read from where the transaction was, from whether
    nginx still has the client, and from the record of the response:
    - [FDone]: the whole response was read;
    - [FCut]: the connection was lost in the body: the client has a part of it;
    - [FOwn]: it failed before a whole head, and nginx answered by itself;
    - [FAgain]: it failed before a whole head, and the request goes back to
      wait for another connection;
    - [FLeft]: the client was gone.
    An attempt without an [End] is running.

    - [book_all]: what the book says of the state, in one;
    - [begins_are], [loans_are] (D2-12, D2-13): the attempts of the state are
      the [Beg] of the book, and the loans of the pool;
    - [one_end] (D2-15): each attempt is running or has one end, not both;
    - [end_says] (D2-15, D2-16): what the state has for ever of an attempt that
      ended;
    - [tried_again] (D2-13, D2-14): after an attempt another one for the same
      request begins only if the first was given up, and then only behind that;
    - [all_but_last], [other_conn] (D2-13): of the attempts for one request all
      but the last were given up, and no two were on one connection;
    - [given_up] (D2-14): an attempt that was given up was on a connection that
      had been used before, and of a POST, LOCK or PATCH no octet was written;
    - [next_after_whole] (D2-12): a connection has a next request only behind a
      whole response.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxChunk.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolRefuse PoolChunk TryRule TryConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The entries *)
Inductive fate := FDone | FCut | FOwn | FAgain | FLeft.
(** [c]: the connection; [j]: the place on it; [k]: the client; [n]: which of
    its requests. *)
Inductive entry := Beg (c j k n : nat) | End (c j k n : nat) (f : fate).
Definition last_ended (cs : list uconn) (c : nat) : bool := match nth_error cs c with Some u => match rev (u_rd u) with r :: _ => match r_end r with Some _ => true | None => false end | [] => false end | None => false end.
Definition fate_of (p p' : pst) (c : nat) : fate := match p_tx p with
  | Some x => match t_ph x with
    | TDone _ _ => FDone
    | TBody _ _ _ _ => if s_shut (p_n p) then FLeft else if last_ended (p_cs p') c then FDone else FCut
    | _ => match p_tx p' with Some _ => FAgain | None => if s_shut (p_n p) then FLeft else FOwn end end
  | None => FLeft end.
Definition tries (k : nat) (p p' : pst) : list entry := match tx_on (p_tx p), tx_on (p_tx p') with
  | None, Some c => [Beg c (asked_on (p_cs p) c) k (no_of (p_tx p'))]
  | Some c, None => [End c (pred (asked_on (p_cs p) c)) k (no_of (p_tx p)) (fate_of p p' c)]
  | _, _ => [] end.
Definition place (c : nat) (e : entry) : list nat := match e with Beg c' j _ _ => if c' =? c then [j] else [] | _ => [] end.
Definition places (c : nat) (T : list entry) : list nat := flat_map (place c) T.

(** *** The entries of one request *)
Inductive rst := ROff | ROn (c j : nat) | ROver.
Definition mine (k n : nat) (e : entry) : bool := match e with Beg _ _ k' n' | End _ _ k' n' _ => (k' =? k) && (n' =? n) end.
Definition flow1 (r : rst) (e : entry) : option rst := match e, r with
  | Beg c j _ _, ROff => Some (ROn c j)
  | End c j _ _ f, ROn c' j' => if (c' =? c) && (j' =? j) then Some (match f with FAgain => ROff | _ => ROver end) else None
  | _, _ => None end.
Fixpoint flows (k n : nat) (r : rst) (T : list entry) : option rst := match T with [] => Some r
  | e :: T => if mine k n e then match flow1 r e with Some r => flows k n r T | None => None end else flows k n r T end.
Lemma flows_app k n r T T' : flows k n r (T ++ T') = match flows k n r T with Some r' => flows k n r' T' | None => None end.
Proof. revert r. induction T as [|e T IH]; intros r; [reflexivity|]. cbn. destruct (mine k n e); [destruct (flow1 r e); [apply IH|reflexivity]|apply IH]. Qed.
Lemma mine_beg c j k n : mine k n (Beg c j k n) = true. Proof. cbn. now rewrite !Nat.eqb_refl. Qed.
Lemma mine_is k n e : mine k n e = true -> match e with Beg _ _ k' n' | End _ _ k' n' _ => k' = k /\ n' = n end.
Proof. destruct e; cbn; rewrite andb_true_iff, !Nat.eqb_eq; auto. Qed.
Lemma over_none k n T e r : flows k n ROver T = Some r -> In e T -> mine k n e = false.
Proof. induction T as [|x T IH]; intros F I; [destruct I|]. cbn in F. destruct (mine k n x) eqn:M; [destruct x; discriminate F|]. destruct I as [->|I]; [exact M|exact (IH F I)]. Qed.
Lemma on_next k n c j T r c' j' : flows k n (ROn c j) T = Some r -> In (Beg c' j' k n) T -> exists A B, T = A ++ End c j k n FAgain :: B /\ In (Beg c' j' k n) B /\ forall e, In e A -> mine k n e = false.
Proof.
  induction T as [|x T IH]; intros F I; [destruct I|]. cbn in F. destruct (mine k n x) eqn:M.
  - destruct x as [c0 j0 k0 n0|c0 j0 k0 n0 f]; [discriminate F|]. apply mine_is in M as (-> & ->). destruct I as [I|I]; [discriminate I|]. cbn in F. destruct (Nat.eqb_spec c c0) as [<-|]; [|discriminate F]. destruct (Nat.eqb_spec j j0) as [<-|]; [|discriminate F]. cbn [andb] in F.
    destruct f; try (pose proof (over_none _ _ _ _ _ F I) as Q; rewrite mine_beg in Q; discriminate Q). exists [], T. split; [reflexivity|]. split; [exact I|intros e []].
  - destruct I as [->|I]; [rewrite mine_beg in M; discriminate M|]. destruct (IH F I) as (A & B & -> & J & N). exists (x :: A), B. split; [reflexivity|]. split; [exact J|]. intros e [<-|K]; auto.
Qed.
(** The attempts for request [n] of client [k], in the order in which they
    began. *)
Definition trials (k n : nat) (T : list entry) : list (nat * nat) := flat_map (fun e => match e with Beg c j _ _ => if mine k n e then [(c, j)] else [] | _ => [] end) T.
Lemma trials_in k n T c j : In (c, j) (trials k n T) <-> In (Beg c j k n) T.
Proof.
  unfold trials. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e as [c0 j0 k0 n0|]; [|destruct J]. destruct (mine k n (Beg c0 j0 k0 n0)) eqn:M; [|destruct J]. apply mine_is in M as (-> & ->). destruct J as [[= -> ->]|[]]. exact I.
  - intros I. exists (Beg c j k n). split; [exact I|]. rewrite mine_beg. now left.
Qed.
Lemma trials_up k n T r r' i c j : flows k n r T = Some r' -> nth_error (trials k n T) i = Some (c, j) -> S i < length (trials k n T) -> In (End c j k n FAgain) T.
Proof.
  revert r i. induction T as [|e T IH]; intros r i F E L; [destruct i; discriminate E|]. cbn in F. unfold trials in E, L. cbn [flat_map] in E, L. fold (trials k n T) in E, L. destruct (mine k n e) eqn:M.
  - destruct e as [c0 j0 k0 n0|c0 j0 k0 n0 f].
    + destruct r; try discriminate F. cbn [flow1] in F. cbn [app] in E, L. destruct i as [|i].
      * injection E as -> ->. destruct (trials k n T) as [|[c' j'] q] eqn:Q; [cbn in L; lia|]. assert (I : In (Beg c' j' k n) T) by (apply trials_in; rewrite Q; now left). destruct (on_next _ _ _ _ _ _ _ _ F I) as (A & B & -> & _). right. apply in_or_app. right. now left.
      * right. exact (IH _ i F E ltac:(cbn in L; lia)).
    + destruct (flow1 r (End c0 j0 k0 n0 f)) as [r1|]; [|discriminate F]. right. exact (IH _ i F E L).
  - right. refine (IH _ i F _ _); destruct e as [c0 j0 k0 n0|]; cbn in *; assumption.
Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pbody := (pbody cd host).
Local Abbreviation brun := (PoolChunk.brun cd host).
Local Abbreviation blrun := (PoolChunk.blrun cd host).

(** ** The end of an attempt, in one step *)
Lemma end_step0 p p' c : pstep cd host p p' -> FineAt p c -> tx_on (p_tx p) = Some c -> tx_on (p_tx p') = None -> exists u v, nth_error (p_cs p) c = Some u /\ nth_error (p_cs p') c = Some v /\ u_att v = u_att u /\ u_wire v = u_wire u /\
  (fate_of p p' c = FAgain <-> p_tx p' <> None) /\
  match fate_of p p' c with FDone => AtRest v | FCut => u_open v = false /\ AtBody v | FOwn | FAgain => u_open v = false /\ AtHead v | FLeft => u_open v = false /\ s_shut (p_n p) = true /\ (AtHead v \/ AtBody v) end.
Proof.
  intros S F T T'. destruct S; cbn [p_tx p_cs p_n] in *; try congruence; try discriminate T'; try discriminate T.
  all: try (cbn in T; injection T as ->; match goal with E : nth_error _ ?j = Some ?u |- _ => pose proof (fc_on _ _ _ (F u E) _ eq_refl eq_refl) as O; pose proof (setn_at j (closed u) _ _ E) as At end; unfold On in O; cbn [t_ph] in O).
  - destruct ph; cbn in *; congruence.
  - destruct (over f); discriminate T'.
  - destruct (over f'); discriminate T'.
  - (* the end *) exists u. eexists. split; [exact H|]. split; [eapply setn_at; exact H|]. split; [reflexivity|]. split; [reflexivity|]. unfold fate_of. cbn [p_tx t_ph p_n p_cs]. rewrite (shut_still cd _ _ (MPiece _ _ _ _ _ H1)).
    unfold last_ended. rewrite (setn_at _ _ _ _ H). pose proof (rest_fin _ (u_used u) O) as R. destruct O as (_ & _ & l & r & E & _ & Er & _). cbn [closed reads u_rd]. rewrite E, fin_snoc, rev_app_distr, Er. cbn [rev app r_end].
    split; [split; [discriminate|intros X; destruct X; reflexivity]|]. rewrite E, fin_snoc, Er in R. exact R.
  - (* cut *) exists u, (closed u). do 2 (split; [assumption|]). split; [reflexivity|]. split; [reflexivity|]. unfold fate_of. cbn [p_tx t_ph p_n p_cs]. rewrite (shut_still cd _ _ (MPiece _ _ _ _ _ H0)).
    unfold last_ended. rewrite At. pose proof O as (_ & _ & l & r & E & _ & Er & _). cbn [closed u_rd]. rewrite E, rev_app_distr. cbn [rev app]. rewrite Er.
    split; [split; [discriminate|intros X; destruct X; reflexivity]|]. split; [reflexivity|exact O].
  - exists u, u. do 2 (split; [assumption|]). split; [reflexivity|]. split; [reflexivity|]. cbn. split; [split; [discriminate|intros X; destruct X; reflexivity]|exact O].
  - exists u. eexists. split; [exact H|]. split; [eapply setn_at; exact H|]. split; [reflexivity|]. split; [reflexivity|]. cbn. split; [split; [discriminate|intros X; destruct X; reflexivity]|exact O].
  - exists u, (closed u). do 2 (split; [assumption|]). split; [reflexivity|]. split; [reflexivity|]. cbn. split; [split; [discriminate|intros X; destruct X; reflexivity]|exact O].
  - (* again *) exists u, (closed u). do 2 (split; [assumption|]). split; [reflexivity|]. split; [reflexivity|]. cbn. split; [split; [discriminate|reflexivity]|]. split; [reflexivity|exact O].
  - (* failed *) exists u, (closed u). do 2 (split; [assumption|]). split; [reflexivity|]. split; [reflexivity|]. unfold fate_of. cbn [p_tx t_ph p_n]. rewrite (shut_still cd _ _ (own_moves cd _ _ H0)). split; [split; [discriminate|intros X; destruct X; reflexivity]|]. split; [reflexivity|exact O].
  - (* the client is gone *) destruct (H0 _ T) as (u & E & Op). pose proof (fc_on _ _ _ (F u E) _ eq_refl T) as O. exists u, u. do 2 (split; [assumption|]). split; [reflexivity|]. split; [reflexivity|]. unfold fate_of. cbn [p_tx p_n]. rewrite H. unfold On in O. cbn in T. destruct (t_ph t); try discriminate T.
    + split; [split; [discriminate|intros X; destruct X; reflexivity]|]. auto.
    + split; [split; [discriminate|intros X; destruct X; reflexivity]|]. auto.
    + split; [split; [discriminate|intros X; destruct X; reflexivity]|]. exact O.
Qed.
Lemma end_step p p' c : Pbody p p' -> FineAt p c -> tx_on (p_tx p) = Some c -> tx_on (p_tx p') = None -> exists u v, nth_error (p_cs p) c = Some u /\ nth_error (p_cs p') c = Some v /\ u_att v = u_att u /\ u_wire v = u_wire u /\
  (fate_of p p' c = FAgain <-> p_tx p' <> None) /\
  match fate_of p p' c with FDone => AtRest v | FCut => u_open v = false /\ AtBody v | FOwn | FAgain => u_open v = false /\ AtHead v | FLeft => u_open v = false /\ s_shut (p_n p) = true /\ (AtHead v \/ AtBody v) end.
Proof.
  intros S F T T'. destruct (conns_shadow _ _ _ _ S) as [(_ & E)|(s1 & S1 & C & E)]; [congruence|]. assert (Q : fate_of p p' c = fate_of p s1 c) by (unfold fate_of; now rewrite E, C). rewrite Q, E, C. apply end_step0; auto. now rewrite <- E.
Qed.
Lemma same_no p p' x x' : Pbody p p' -> p_tx p = Some x -> p_tx p' = Some x' -> t_no x' = t_no x.
Proof.
  intros S E E'. destruct (conns_shadow _ _ _ _ S) as [(_ & T)|(s1 & S1 & _ & T)]; [congruence|]. rewrite T in E'. clear S T. destruct S1; cbn [p_tx] in *; try congruence; first [injection E as <-; injection E' as <-; reflexivity|idtac].
Qed.
Lemma starts_tx p p' x' : Pbody p p' -> p_tx p = None -> p_tx p' = Some x' -> t_ph x' = TWait /\ p_n p' = p_n p /\ s_shut (p_n p) = false.
Proof.
  intros [W _|n' _ ->] E E'; [|cbn in E'; congruence]. destruct W; cbn [p_tx p_n] in *; try congruence. destruct H; cbn [p_tx p_n] in *; try congruence; try (subst; discriminate). injection E' as <-. auto.
Qed.
(** It failed at the head, and is not tried again: the client is gone, or nginx
    has answered. *)
Lemma head_ends p p' x c ca : Pbody p p' -> p_tx p = Some x -> t_ph x = THead c ca -> p_tx p' = None -> Awaits (p_n p) (t_no x) -> Spent (p_n p') (t_no x).
Proof.
  intros S E Ph E' (o & _ & _ & _ & _ & Nw). assert (Snoc : forall n n' b u, s_resp n' = s_resp n ++ [OutEv (now n) true b u] -> now n = t_no x -> Spent n' (t_no x)).
  { intros n n' b u R Q. right. exists (length (s_resp n)). eexists. split; [split; [rewrite R, nth_error_app2, Nat.sub_diag by lia; reflexivity|reflexivity]|exact Q]. }
  destruct S as [W _|n' _ ->]; [|cbn in E'; congruence]. destruct W; cbn [p_tx p_n] in *; try congruence.
  - destruct H; cbn [p_tx p_n] in *; try congruence; try (injection E as <-; discriminate Ph).
    + injection E as <-. destruct (own_at _ _ H1) as (b & R). exact (Snoc _ _ _ _ R Nw).
    + left. assumption.
  - injection E as <-. destruct H1 as (m & r & A & _). destruct A. eapply Snoc; [|exact Nw]. reflexivity.
  - injection E as <-. discriminate Ph.
Qed.

(** ** The book *)
Inductive trun : mst -> list deal -> list entry -> Prop :=
| TR0 : trun m0 [] []
| TRS s L T k p' : trun s L T -> Pbody (as_one s k) p' -> Alone s k p' -> trun (after s k p') (L ++ deals k (as_one s k) p') (T ++ tries k (as_one s k) p').
Lemma trun_loans s L T : trun s L T -> blrun s L. Proof. induction 1; [constructor|now constructor]. Qed.
Lemma trun_run s L T : trun s L T -> brun s. Proof. intros R. exact (blrun_run _ _ _ _ (trun_loans _ _ _ R)). Qed.
Theorem run_trun s : brun s -> exists L T, trun s L T.
Proof. induction 1 as [|s k p' _ (L & T & IH) S A]; [exists [], []; constructor|]. do 2 eexists. exact (TRS _ _ _ _ _ IH S A). Qed.

(** What the state says: an attempt, and that it is the one at hand. *)
Definition Tried (s : mst) (c j k n : nat) : Prop := exists u a, nth_error (m_cs s) c = Some u /\ nth_error (u_att u) j = Some a /\ nth_error (m_who s c) j = Some k /\ a_no a = n.
Definition Live (s : mst) (c j k : nat) : Prop := tx_on (q_tx (m_cl s k)) = Some c /\ S j = asked_on (m_cs s) c.
(** The connection is closed, no one has it, and [j] was the last on it. *)
Definition Lost_at (s : mst) (c j : nat) (u : uconn) : Prop := u_open u = false /\ S j = length (u_att u) /\ forall k, tx_on (q_tx (m_cl s k)) <> Some c.
(** What makes a second attempt right: the method of request [n]. *)
Definition Retriable (s : mst) (k n : nat) (u : uconn) : Prop := exists l m, nth_error (s_lives (q_n (m_cl s k))) n = Some l /\ Meth (l_end l) m /\ (once m -> exists b a, u_att u = b ++ [a] /\ length (u_wire u) = a_beg a).
Definition Ended (s : mst) (c j k n : nat) (f : fate) : Prop := exists u, nth_error (m_cs s) c = Some u /\ match f with
  | FDone => Answered u j
  | FCut => Lost_at s c j u /\ AtBody u
  | FOwn => Lost_at s c j u /\ AtHead u
  | FAgain => Lost_at s c j u /\ AtHead u /\ 0 < j /\ Retriable s k n u
  | FLeft => Lost_at s c j u /\ s_shut (q_n (m_cl s k)) = true /\ (AtHead u \/ AtBody u) end.
Definition Stand (s : mst) (k n : nat) (r : rst) : Prop := match r with
  | ROff => forall x, q_tx (m_cl s k) = Some x -> t_no x = n -> tx_on (Some x) = None
  | ROn c j => exists x, q_tx (m_cl s k) = Some x /\ t_no x = n /\ tx_on (Some x) = Some c /\ S j = asked_on (m_cs s) c
  | ROver => Spent (q_n (m_cl s k)) n /\ forall x, q_tx (m_cl s k) = Some x -> t_no x <> n end.
Record Book (s : mst) (L : list deal) (T : list entry) : Prop := mkBook {
  bk_beg : forall c j k n, In (Beg c j k n) T <-> nth_error (loans c L) j = Some (k, n);
  bk_place : forall c, places c T = seq 0 (length (loans c L));
  bk_live : forall k x c, q_tx (m_cl s k) = Some x -> tx_on (Some x) = Some c -> In (Beg c (pred (asked_on (m_cs s) c)) k (t_no x)) T /\ 0 < asked_on (m_cs s) c;
  bk_end : forall c j k n f, In (End c j k n f) T -> In (Beg c j k n) T /\ ~ Live s c j k /\ Ended s c j k n f;
  bk_all : forall c j k n, In (Beg c j k n) T -> Live s c j k \/ exists f, In (End c j k n f) T;
  bk_one : forall c j k n k' n' f f', In (End c j k n f) T -> In (End c j k' n' f') T -> f = f';
  bk_nd : NoDup T;
  bk_flow : forall k n, exists r, flows k n ROff T = Some r /\ Stand s k n r }.

Lemma loans_len s L c : blrun s L -> length (loans c L) = asked_on (m_cs s) c.
Proof.
  intros R. rewrite (body_loans _ _ _ _ _ R), length_combine. rewrite (po_who _ _ (body_all _ _ _ (blrun_run _ _ _ _ R)) c), asked_nos. apply Nat.min_id.
Qed.
Lemma loans_deal k p p' c : loans c (deals k p p') = match tx_on (p_tx p), tx_on (p_tx p') with None, Some c' => if c' =? c then [(k, no_of (p_tx p'))] else [] | _, _ => [] end.
Proof.
  unfold deals. rewrite loans_app, loans_idles, app_nil_r. unfold lent. destruct (tx_on (p_tx p)) as [c0|], (tx_on (p_tx p')) as [c1|]; try reflexivity; cbn; [destruct (open_at _ _); reflexivity|]. destruct (c1 =? c); reflexivity.
Qed.

(** ** One step *)
Section STEP.
Variables (s : mst) (L : list deal) (T : list entry) (k : nat) (p' : pst).
Hypotheses (R : trun s L T) (B : Book s L T) (S_ : Pbody (as_one s k) p') (Al : Alone s k p').
Local Abbreviation s' := (after s k p').
Local Abbreviation t := (q_tx (m_cl s k)).
Local Abbreviation t' := (p_tx p').
Lemma step_runs : brun s /\ brun s'. Proof. pose proof (trun_run _ _ _ R) as Q. split; [exact Q|exact (BRS _ _ _ _ _ Q S_ Al)]. Qed.
Lemma grows c : asked_on (m_cs s) c <= asked_on (p_cs p') c. Proof. exact (asked_more _ _ c (pbody_con _ _ _ _ S_)). Qed.
Lemma other_held i c : i <> k -> tx_on (q_tx (m_cl s i)) = Some c -> asked_on (p_cs p') c = asked_on (m_cs s) c.
Proof. intros N E. unfold asked_on. now rewrite (proj1 (Al _ _ N E)). Qed.
Lemma tx_other i : i <> k -> m_cl s' i = m_cl s i. Proof. apply after_off. Qed.
Lemma tx_own : q_tx (m_cl s' k) = t'. Proof. now rewrite after_at. Qed.
(** Who keeps a connection keeps the request on it. *)
Lemma keeps c c' : tx_on t = Some c -> tx_on t' = Some c' -> c' = c /\ asked_on (p_cs p') c = asked_on (m_cs s) c.
Proof.
  intros E E'. destruct (pbody_deal _ _ _ _ S_) as [(Q & _ & D)|[(c0 & v & Q & _)|[(c0 & u0 & v & _ & Q & _)|(c0 & u0 & N & Q & _ & [G1 G2 G3 G4])]]]; cbn [as_one p_tx p_cs] in *; try congruence.
  - split; [congruence|]. destruct D as [->|(c0 & u & v & _ & [G1 G2 G3 G4])]; [reflexivity|]. cbn in *. unfold asked_on. destruct (Nat.eq_dec c c0) as [->|Ne]; [now rewrite G1, G2, G4|now rewrite (G3 _ Ne)].
  - split; [rewrite Q in E'; congruence|]. unfold asked_on. destruct (Nat.eq_dec c c0) as [->|Ne]; [now rewrite G1, G2, G4|now rewrite (G3 _ Ne)].
Qed.
Lemma lends c : tx_on t = None -> tx_on t' = Some c -> asked_on (p_cs p') c = S (asked_on (m_cs s) c) /\ (exists x x', t = Some x /\ t' = Some x' /\ t_no x' = t_no x) /\ forall j, tx_on (q_tx (m_cl s j)) <> Some c.
Proof.
  intros E E'. assert (No : forall j, tx_on (q_tx (m_cl s j)) <> Some c).
  { intros j Ej. destruct (Nat.eq_dec j k) as [->|N]; [congruence|]. exact (proj2 (Al _ _ N Ej) E'). }
  destruct (pbody_deal _ _ _ _ S_) as [(Q & _)|[(c0 & v & _ & Nn & Q & _ & _ & _ & _ & Ns & _)|[(c0 & u0 & v & Q & _)|(c0 & u0 & _ & Q & _)]]]; cbn [as_one p_tx p_cs] in *; try congruence.
  assert (c0 = c) as -> by congruence. split; [rewrite !asked_nos, Ns, length_app; cbn; lia|]. split; [|exact No]. destruct t as [x|] eqn:Ex; [|contradiction]. destruct t' as [x'|] eqn:Ex'; [|discriminate E']. exists x, x'. split; [reflexivity|]. split; [reflexivity|]. exact (same_no _ _ x x' S_ Ex Ex').
Qed.
Lemma held_asked i c : tx_on (q_tx (m_cl s i)) = Some c -> 0 < asked_on (m_cs s) c.
Proof. intros E. destruct (q_tx (m_cl s i)) as [x|] eqn:Ex; [|discriminate E]. exact (proj2 (bk_live _ _ _ B _ _ _ Ex E)). Qed.

Lemma ended_stays c j i n f : In (Beg c j i n) T -> Ended s c j i n f -> Ended s' c j i n f.
Proof.
  intros _ (u & U & E). assert (Lost : Lost_at s c j u -> nth_error (m_cs s') c = Some u /\ Lost_at s' c j u).
  { intros (O & Q & N). destruct (frozen _ _ _ _ _ _ _ S_ Al U O N) as (U' & N'). split; [exact U'|]. split; [exact O|]. split; [exact Q|exact N']. }
  assert (Li : More (s_lives (q_n (m_cl s i))) (s_lives (q_n (m_cl s' i)))).
  { destruct (Nat.eq_dec i k) as [->|N]; [|rewrite tx_other by exact N; apply more_refl]. rewrite after_at. cbn [q_n]. destruct (pbody_client _ _ _ _ S_) as [->|C]; [apply more_refl|exact (proj1 (proj2 (client_onward _ _ _ C)))]. }
  destruct f.
  - destruct (pbody_con _ _ _ _ S_ _ _ U) as (u' & U' & On_). exists u'. split; [exact U'|]. destruct E as (r & I & Fi & Fo & En). apply In_nth_error in I as (m & I). destruct (uo_rd _ _ On_ _ _ I) as (r' & I' & (_ & Q1 & Q2 & Q3)). exists r'. split; [exact (nth_error_In _ _ I')|]. split; [congruence|]. split; [congruence|]. destruct (r_end r) as [e|]; [rewrite (Q3 _ eq_refl); discriminate|contradiction].
  - destruct E as (E1 & E2). destruct (Lost E1) as (U' & E1'). exists u. auto.
  - destruct E as (E1 & E2). destruct (Lost E1) as (U' & E1'). exists u. auto.
  - destruct E as (E1 & E2 & E3 & (l & m & M1 & M2 & M3)). destruct (Lost E1) as (U' & E1'). exists u. split; [exact U'|]. split; [exact E1'|]. split; [exact E2|]. split; [exact E3|]. exists l, m. split; [exact (more_nth _ _ _ _ Li M1)|auto].
  - destruct E as (E1 & E2 & E3). destruct (Lost E1) as (U' & E1'). exists u. split; [exact U'|]. split; [exact E1'|]. split; [|exact E3]. destruct (Nat.eq_dec i k) as [->|N]; [rewrite after_at; exact (shut_step _ _ _ _ S_ E2)|rewrite tx_other by exact N; exact E2].
Qed.
(** The attempt at hand is ended by this step. *)
Lemma ends_now c x : t = Some x -> tx_on (Some x) = Some c -> tx_on t' = None -> let f := fate_of (as_one s k) p' c in
  Ended s' c (pred (asked_on (m_cs s) c)) k (t_no x) f /\ ((f = FAgain /\ t' <> None) \/ (f <> FAgain /\ t' = None /\ Spent (p_n p') (t_no x))).
Proof.
  intros Ex Tx T' f. destruct step_runs as (R1 & R2). assert (Tc : tx_on t = Some c) by congruence. destruct (held_there _ _ _ _ _ R1 Tc) as (u & U). pose proof (held_fine _ _ _ _ _ _ R1 Tc U) as Fi.
  destruct (end_step _ _ c S_ (fun v Ev => held_fine _ _ _ _ _ _ R1 Tc Ev) Tc T') as (u0 & v & U0 & V & Av & Wv & Ag & E). cbn [as_one p_cs p_n] in U0, E. assert (u0 = u) as -> by congruence. fold f in Ag, E.
  assert (A0 : 0 < length (u_att u)) by (pose proof (held_asked _ _ Tc) as Q; unfold asked_on in Q; rewrite U in Q; exact Q). assert (As : asked_on (m_cs s) c = length (u_att u)) by (unfold asked_on; now rewrite U).
  assert (Lo : u_open v = false -> Lost_at s' c (pred (asked_on (m_cs s) c)) v).
  { intros O. split; [exact O|]. split; [rewrite Av, As; lia|]. intros j Tj. apply tx_is in Tj as [(-> & Tj)|(N & Tj)]; [congruence|]. exact (N (body_single _ _ _ R1 _ _ _ Tj Tc)). }
  split.
  - exists v. split; [exact V|]. destruct f eqn:Ef.
    + apply (rest_all _ _ E). rewrite Av, As. lia.
    + split; [apply Lo; apply E|apply E].
    + split; [apply Lo; apply E|apply E].
    + destruct E as (O & Hd). split; [exact (Lo O)|]. split; [exact Hd|]. assert (Nn : t' <> None) by (apply Ag; reflexivity). destruct t' as [x'|] eqn:Ex'; [|contradiction].
      assert (Ph : t_ph x' = TWait) by (cbn in T'; destruct (t_ph x'); congruence). destruct (retry_only _ _ _ _ c x' S_ Tc Ex' Ph) as (n & cs & no & tt & p & sr & u1 & Q1 & Q2 & _ & (m & sent & M & Se & Dec)).
      unfold as_one in Q1. injection Q1 as Qn Qc Qt Qs. rewrite Ex in Qt. injection Qt as Qt. pose proof (cached_past _ _ _ _ _ c R1 Ex ltac:(rewrite Qt; reflexivity)) as Past. split; [lia|].
      assert (Ly : q_n (m_cl s' k) = n) by (rewrite after_at; cbn [q_n]; rewrite Q2; reflexivity). pose proof (tx_told _ _ _ _ _ R1 Ex) as Aw. rewrite Qt in Aw. cbn [t_ph t_no] in Aw. destruct Aw as (o & Eo & Lf & _ & Ha & Nw).
      destruct M as (o1 & Eo1 & Me). rewrite <- Qn in Eo1. assert (o1 = o) as -> by congruence. destruct (body_client_good _ _ _ k R1) as (vs & vt & vr & _ & G). destruct (iv_held _ _ (go_inv _ _ G) _ Eo) as (_ & Hl). destruct (Hl Ha Lf) as (ls & l & E1 & E2 & _). cbn [p_n] in E1.
      exists l, m. rewrite Ly, <- Qn, E1, Qt. cbn [t_no]. split; [|split; [rewrite E2; exact Me|]].
      { unfold now in Nw. rewrite Eo, Lf, E1, length_app, Nat.add_comm in Nw. cbn in Nw. rewrite <- Nw, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
      intros On_. apply default_again in Dec as (_ & _ & Dec). assert (p = 0) as Zp by (destruct Dec as [->|Dec]; [destruct p; [reflexivity|discriminate (Se ltac:(lia))]|apply once_not in Dec; contradiction]).
      destruct (held_last _ _ _ _ _ _ _ R1 Ex Tx U) as (l0 & a & Ea & _ & _ & _ & W). exists l0, a. rewrite Av, Wv. split; [exact Ea|]. rewrite W, Qt. cbn [t_put t_text]. rewrite Zp. cbn [firstn]. rewrite app_nil_r.
      rewrite (fc_beg _ _ _ Fi (length l0) a) by (rewrite Ea, nth_error_app2, Nat.sub_diag by lia; reflexivity). now rewrite Ea, firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
    + destruct E as (O & Sh & Hd). split; [exact (Lo O)|]. split; [|exact Hd]. rewrite after_at. exact (shut_step _ _ _ _ S_ Sh).
  - destruct (p_tx p') as [x'|] eqn:Ex'; [left; split; [apply Ag; discriminate|discriminate]|right]. split; [intros Q; apply Ag in Q; contradiction|]. split; [reflexivity|].
    pose proof (tx_told _ _ _ _ _ R1 Ex) as Aw. destruct (t_ph x) eqn:Ph.
    + cbn in Tx. rewrite Ph in Tx. discriminate Tx.
    + exact (head_ends _ _ _ _ _ S_ Ex Ph Ex' Aw).
    + right. exact (told_step _ _ _ _ _ S_ Aw).
    + right. exact (told_step _ _ _ _ _ S_ Aw).
Qed.

Lemma flow_other i n r : i <> k -> Stand s i n r -> flows i n r (tries k (as_one s k) p') = Some r /\ Stand s' i n r.
Proof.
  intros N St. split.
  - unfold tries. destruct (tx_on (p_tx (as_one s k))), (tx_on t'); cbn; try reflexivity; destruct (Nat.eqb_spec k i); congruence || reflexivity.
  - destruct r as [|c j|]; cbn [Stand] in *; rewrite !(tx_other _ N); auto. destruct St as (x & E1 & E2 & E3 & E4). exists x. do 3 (split; [assumption|]). cbn [after m_cs]. rewrite (other_held i c N); [exact E4|congruence].
Qed.
Lemma flow_own n r : Stand s k n r -> exists r', flows k n r (tries k (as_one s k) p') = Some r' /\ Stand s' k n r'.
Proof.
  intros St. destruct step_runs as (R1 & R2). assert (Sp : Spent (q_n (m_cl s k)) n -> Spent (q_n (m_cl s' k)) n) by (rewrite after_at; exact (spent_step _ _ _ _ n S_)).
  assert (Num : forall x x', t = Some x -> t' = Some x' -> t_no x' = t_no x) by (intros x x'; exact (same_no _ _ x x' S_)).
  unfold tries. cbn [as_one p_tx p_cs]. destruct (tx_on t) as [c|] eqn:E, (tx_on t') as [c'|] eqn:E'.
  - destruct (keeps _ _ E E') as (-> & As). exists r. split; [reflexivity|]. destruct t as [x|] eqn:Ex; [|discriminate E]. destruct t' as [x'|] eqn:Ex'; [|discriminate E']. pose proof (Num _ _ eq_refl eq_refl) as No.
    destruct r as [|c0 j|]; cbn [Stand] in *; rewrite tx_own, ?Ex in *.
    + intros y Ey Ny. assert (y = x') as -> by congruence. rewrite (St x eq_refl ltac:(congruence)) in E. discriminate E.
    + destruct St as (y & [= <-] & E2 & E3 & E4). exists x'. split; [exact Ex'|]. split; [congruence|]. assert (c0 = c) as -> by congruence. split; [exact E'|]. cbn [after m_cs]. congruence.
    + destruct St as (St1 & St2). split; [exact (Sp St1)|]. intros y Ey. assert (y = x') as -> by congruence. rewrite No. exact (St2 _ eq_refl).
  - (* an end *) destruct t as [x|] eqn:Ex; [|discriminate E]. destruct (ends_now c x Ex E E') as (_ & Out). pose proof (held_asked k c ltac:(now rewrite Ex)) as As. set (f := fate_of (as_one s k) p' c) in *. replace (fate_of (P (q_n (m_cl s k)) (m_cs s) (Some x) (q_src (m_cl s k))) p' c) with f by (unfold f, as_one; now rewrite Ex).
    cbn [no_of flows mine]. rewrite Nat.eqb_refl. cbn [andb]. destruct (Nat.eqb_spec (t_no x) n) as [Nx|Nx].
    + destruct r as [|c0 j|]; cbn [Stand] in St; rewrite ?Ex in St; [rewrite (St _ eq_refl Nx) in E; discriminate E| |destruct (proj2 St _ eq_refl Nx)].
      destruct St as (y & [= <-] & _ & E3 & E4). assert (c0 = c) as -> by congruence. assert (j = pred (asked_on (m_cs s) c)) as -> by lia. cbn [flow1]. rewrite !Nat.eqb_refl. cbn [andb].
      destruct Out as [(-> & Nn)|(Nf & Nn & Spe)].
      * exists ROff. split; [reflexivity|]. cbn [Stand]. rewrite tx_own. intros y Ey _. rewrite <- Ey. exact E'.
      * exists ROver. split; [destruct f; try reflexivity; contradiction|]. cbn [Stand]. rewrite tx_own, after_at. cbn [q_n]. split; [rewrite <- Nx; exact Spe|]. intros y Ey. congruence.
    + exists r. split; [reflexivity|]. destruct r as [|c0 j|]; cbn [Stand] in *; rewrite tx_own, ?Ex in *.
      * intros y Ey _. rewrite <- Ey. exact E'.
      * destruct St as (y & [= <-] & E2 & _). contradiction.
      * destruct St as (St1 & St2). split; [exact (Sp St1)|]. intros y Ey. rewrite (Num _ _ eq_refl Ey). exact Nx.
  - (* a beginning *) destruct (lends c' E E') as (As & (x & x' & Ex & Ex' & No) & _). rewrite Ex'. cbn [no_of flows mine]. rewrite Nat.eqb_refl. cbn [andb]. rewrite No. destruct (Nat.eqb_spec (t_no x) n) as [Nx|Nx].
    + destruct r as [|c0 j|]; cbn [Stand] in St; rewrite ?Ex in St.
      * exists (ROn c' (asked_on (m_cs s) c')). split; [reflexivity|]. cbn [Stand]. rewrite tx_own. exists x'. split; [exact Ex'|]. split; [congruence|]. split; [congruence|]. cbn [after m_cs]. congruence.
      * destruct St as (y & [= <-] & _ & E3 & _). congruence.
      * destruct (proj2 St _ eq_refl Nx).
    + exists r. split; [reflexivity|]. destruct r as [|c0 j|]; cbn [Stand] in *; rewrite tx_own, ?Ex in *.
      * intros y Ey Ny. exfalso. apply Nx. congruence.
      * destruct St as (y & [= <-] & _ & E3 & _). congruence.
      * destruct St as (St1 & St2). split; [exact (Sp St1)|]. intros y Ey. assert (y = x') as -> by congruence. rewrite No. exact Nx.
  - exists r. split; [reflexivity|]. destruct r as [|c0 j|]; cbn [Stand] in *; rewrite tx_own.
    + intros y Ey _. rewrite <- Ey. exact E'.
    + destruct St as (y & Ey & _ & E3 & _). congruence.
    + destruct St as (St1 & St2). split; [exact (Sp St1)|]. intros y Ey Ny. destruct t as [x|] eqn:Ex; [exact (St2 _ eq_refl (eq_trans (eq_sym (Num _ _ eq_refl Ey)) Ny))|]. destruct (starts_tx _ _ _ S_ Ex Ey) as (Ph & En & Sh). cbn [as_one p_n] in En, Sh.
      destruct St1 as [X|X]; [congruence|]. assert (Ey' : q_tx (m_cl s' k) = Some y) by (rewrite tx_own; exact Ey). pose proof (tx_told _ _ _ _ _ R2 Ey') as Aw. rewrite Ph in Aw. apply (wait_untold _ _ _ _ _ R2 Ey' Aw). rewrite after_at. cbn [q_n]. rewrite En, Ny. exact X.
Qed.

Lemma live_stays c j i n : In (Beg c j i n) T -> Live s' c j i -> Live s c j i.
Proof.
  intros I (E & Q). pose proof (proj1 (bk_beg _ _ _ B _ _ _ _) I) as N. pose proof (nth_error_Some_lt _ _ _ N) as Lt. rewrite (loans_len _ _ c (trun_loans _ _ _ R)) in Lt. cbn [after m_cs] in Q. pose proof (grows c) as Gr.
  destruct (Nat.eq_dec i k) as [->|Ne].
  - rewrite tx_own in E. destruct (tx_on t) as [c0|] eqn:E0.
    + destruct (keeps _ _ E0 E) as (-> & As). split; [exact E0|congruence].
    + destruct (lends _ E0 E) as (As & _). lia.
  - rewrite tx_other in E by exact Ne. split; [exact E|]. rewrite (other_held i c Ne E) in Q. exact Q.
Qed.
Lemma places_app c A A' : places c (A ++ A') = places c A ++ places c A'. Proof. apply flat_map_app. Qed.

Theorem book_step : Book s' (L ++ deals k (as_one s k) p') (T ++ tries k (as_one s k) p').
Proof.
  destruct step_runs as (R1 & R2). pose proof (trun_loans _ _ _ R) as RL. pose proof (fun c => loans_len _ _ c RL) as Ln. pose proof B as [B1 B2 B3 B4 B5 B6 B7 B8].
  assert (Bg : forall c j i n, In (Beg c j i n) (tries k (as_one s k) p') <-> tx_on t = None /\ tx_on t' = Some c /\ j = asked_on (m_cs s) c /\ i = k /\ n = no_of t').
  { intros c j i n. unfold tries. cbn [as_one p_tx p_cs]. destruct (tx_on t), (tx_on t'); cbn; intuition congruence. }
  assert (En : forall c j i n f, In (End c j i n f) (tries k (as_one s k) p') -> exists x, t = Some x /\ tx_on (Some x) = Some c /\ tx_on t' = None /\ S j = asked_on (m_cs s) c /\ i = k /\ n = t_no x /\ f = fate_of (as_one s k) p' c).
  { intros c j i n f. unfold tries. cbn [as_one p_tx p_cs]. destruct (tx_on t) as [c0|] eqn:E, (tx_on t') eqn:E'; cbn; intros I; try contradiction; destruct I as [I|[]]; try discriminate I. injection I as <- <- <- <- <-. destruct t as [x|] eqn:Ex; [|discriminate E].
    exists x. pose proof (held_asked k c0 ltac:(now rewrite Ex)). repeat split; auto; try lia. all: unfold as_one; now rewrite Ex. }
  assert (Old : forall c j i n, In (Beg c j i n) T -> j < asked_on (m_cs s) c) by (intros c j i n I; apply B1 in I; rewrite <- Ln; exact (nth_error_Some_lt _ _ _ I)).
  split.
  - intros c j i n. rewrite in_app_iff, loans_app, loans_deal, Bg, B1. cbn [as_one p_tx]. split.
    + intros [I|(E & E' & -> & -> & ->)]; [rewrite nth_error_app1; [exact I|exact (nth_error_Some_lt _ _ _ I)]|]. rewrite E, E', Nat.eqb_refl, <- Ln, nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + intros I. destruct (Nat.lt_ge_cases j (length (loans c L))) as [Lt|Ge]; [rewrite nth_error_app1 in I by exact Lt; auto|]. rewrite nth_error_app2 in I by exact Ge. right. destruct (tx_on t); [destruct (tx_on t'); destruct (j - _); discriminate I|].
      destruct (tx_on t') as [c'|]; [|destruct (j - _); discriminate I]. destruct (Nat.eqb_spec c' c) as [->|]; [|destruct (j - _); discriminate I]. destruct (j - length (loans c L)) as [|z] eqn:D; [|destruct z; discriminate I]. injection I as <- <-. rewrite Ln in *. repeat split; auto; lia.
  - intros c. rewrite places_app, loans_app, loans_deal, B2, length_app. unfold tries. cbn [as_one p_tx p_cs]. destruct (tx_on t), (tx_on t') as [c'|]; cbn; rewrite ?app_nil_r, ?Nat.add_0_r; try reflexivity.
    destruct (Nat.eqb_spec c' c) as [->|]; cbn; rewrite ?app_nil_r, ?Nat.add_0_r; [|reflexivity]. now rewrite Nat.add_1_r, seq_S, Ln.
  - intros i x c E Tx. cbn [after m_cs]. destruct (Nat.eq_dec i k) as [->|N].
    + rewrite tx_own in E. destruct (tx_on t) as [c0|] eqn:E0.
      * destruct (keeps c0 c E0 ltac:(congruence)) as (-> & As). destruct t as [y|] eqn:Ey; [|discriminate E0]. destruct (B3 _ _ _ Ey E0) as (I & Q). rewrite As, (same_no _ _ _ _ S_ Ey E). split; [apply in_or_app; auto|exact Q].
      * destruct (lends c E0 ltac:(congruence)) as (As & _). rewrite As. cbn [pred]. split; [|lia]. apply in_or_app. right. apply Bg. rewrite E. auto.
    + rewrite tx_other in E by exact N. destruct (B3 _ _ _ E Tx) as (I & Q). rewrite (other_held i c N) by congruence. split; [apply in_or_app; auto|exact Q].
  - intros c j i n f I. apply in_app_or in I as [I|I].
    + destruct (B4 _ _ _ _ _ I) as (J & Nl & Ed). split; [apply in_or_app; auto|]. split; [intros Lv; exact (Nl (live_stays _ _ _ _ J Lv))|exact (ended_stays _ _ _ _ _ J Ed)].
    + destruct (En _ _ _ _ _ I) as (x & Ex & Tx & T' & Ej & -> & -> & ->). destruct (B3 _ _ _ Ex Tx) as (J & _). destruct (ends_now c x Ex Tx T') as (Ed & _). assert (j = pred (asked_on (m_cs s) c)) as -> by lia.
      split; [apply in_or_app; auto|]. split; [|exact Ed]. intros (Lv & _). rewrite tx_own in Lv. congruence.
  - intros c j i n I. apply in_app_or in I as [I|I].
    + destruct (B5 _ _ _ _ I) as [(Lv & Q)|(f & J)]; [|right; exists f; apply in_or_app; auto]. destruct (Nat.eq_dec i k) as [->|N]; [|left; split; [rewrite tx_other by exact N; exact Lv|cbn [after m_cs]; rewrite (other_held i c N Lv); exact Q]].
      destruct (tx_on t') as [c'|] eqn:E'; [left; destruct (keeps _ _ Lv E') as (-> & As); split; [rewrite tx_own; exact E'|cbn [after m_cs]; congruence]|]. right. destruct t as [x|] eqn:Ex; [|discriminate Lv]. exists (fate_of (as_one s k) p' c). apply in_or_app. right.
      destruct (B3 _ _ _ Ex Lv) as (J & _). assert (j = pred (asked_on (m_cs s) c)) as -> by lia. apply B1 in I, J. assert (n = t_no x) as -> by congruence. unfold tries. cbn [as_one p_tx p_cs]. rewrite Ex, Lv, E'. left. unfold as_one. now rewrite Ex.
    + apply Bg in I as (E & E' & -> & -> & ->). left. destruct (lends c E E') as (As & _). split; [rewrite tx_own; exact E'|cbn [after m_cs]; congruence].
  - assert (Cr : forall c j i n i' n' f f', In (End c j i n f) T -> In (End c j i' n' f') (tries k (as_one s k) p') -> False).
    { intros c j i n i' n' f f' I I'. destruct (En _ _ _ _ _ I') as (x & Ex & Tx & T' & Ej & -> & _ & _). destruct (B4 _ _ _ _ _ I) as (J & Nl & _). destruct (B3 _ _ _ Ex Tx) as (J' & _). assert (j = pred (asked_on (m_cs s) c)) as -> by lia. apply B1 in J, J'. assert (i = k) as -> by congruence. apply Nl. split; [congruence|exact Ej]. }
    intros c j i n i' n' f f' I I'. apply in_app_or in I as [I|I], I' as [I'|I'].
    + exact (B6 _ _ _ _ _ _ _ _ I I').
    + destruct (Cr _ _ _ _ _ _ _ _ I I').
    + destruct (Cr _ _ _ _ _ _ _ _ I' I).
    + destruct (En _ _ _ _ _ I) as (x & _ & _ & _ & _ & _ & _ & ->), (En _ _ _ _ _ I') as (y & _ & _ & _ & _ & _ & _ & ->). reflexivity.
  - apply NoDup_app; [exact B7|unfold tries; destruct (tx_on _), (tx_on _); repeat constructor; auto|]. intros [c j i n|c j i n f] I J.
    + apply Bg in J as (_ & _ & -> & _). pose proof (Old _ _ _ _ I). lia.
    + destruct (En _ _ _ _ _ J) as (x & Ex & Tx & T' & Ej & -> & -> & _). destruct (B4 _ _ _ _ _ I) as (_ & Nl & _). apply Nl. split; [congruence|exact Ej].
  - intros i n. destruct (B8 i n) as (r & F & St). rewrite flows_app, F. destruct (Nat.eq_dec i k) as [->|N]; [exact (flow_own _ _ St)|]. exists r. exact (flow_other _ _ _ N St).
Qed.
End STEP.
Theorem book_all s L T : trun s L T -> Book s L T.
Proof.
  induction 1 as [|s L T k p' R IH S A]; [|exact (book_step _ _ _ _ _ R IH S A)]. split; cbn; try discriminate; try contradiction; try constructor.
  - intros []. - destruct j; discriminate. - intros k n. exists ROff. split; [reflexivity|]. intros x E. discriminate E.
Qed.

(** ** What follows *)
Section BOOK.
Variables (s : mst) (L : list deal) (T : list entry).
Hypothesis R : trun s L T.
Theorem loans_are c j k n : In (Beg c j k n) T <-> nth_error (loans c L) j = Some (k, n). Proof. exact (bk_beg _ _ _ (book_all _ _ _ R) c j k n). Qed.
Theorem begins_are c j k n : In (Beg c j k n) T <-> Tried s c j k n.
Proof.
  rewrite loans_are, (body_loan _ _ _ _ _ _ _ _ (trun_loans _ _ _ R)). unfold Tried. split; [intros (W & u & a & U & A & N)|intros (u & a & U & A & W & N)]; eauto 8.
Qed.
Lemma one_request c j k n k' n' : In (Beg c j k n) T -> In (Beg c j k' n') T -> k = k' /\ n = n'.
Proof. rewrite !loans_are. intros A B. rewrite A in B. injection B as <- <-. auto. Qed.
Theorem one_end c j k n : Tried s c j k n -> (Live s c j k /\ forall f, ~ In (End c j k n f) T) \/ (~ Live s c j k /\ exists f, In (End c j k n f) T /\ forall f', In (End c j k n f') T -> f' = f).
Proof.
  intros A. apply begins_are in A. pose proof (book_all _ _ _ R) as B. destruct (bk_all _ _ _ B _ _ _ _ A) as [Lv|(f & I)].
  - left. split; [exact Lv|]. intros f I. destruct (bk_end _ _ _ B _ _ _ _ _ I) as (_ & N & _). exact (N Lv).
  - right. split; [exact (proj1 (proj2 (bk_end _ _ _ B _ _ _ _ _ I)))|]. exists f. split; [exact I|]. intros f' I'. exact (bk_one _ _ _ B _ _ _ _ _ _ _ _ I' I).
Qed.
Theorem end_says c j k n f : In (End c j k n f) T -> Tried s c j k n /\ Ended s c j k n f.
Proof. intros I. destruct (bk_end _ _ _ (book_all _ _ _ R) _ _ _ _ _ I) as (J & _ & E). split; [apply begins_are; exact J|exact E]. Qed.
Theorem tried_again A B c j k n c' j' : T = A ++ Beg c j k n :: B -> In (Beg c' j' k n) B -> exists B1 B2, B = B1 ++ End c j k n FAgain :: B2 /\ In (Beg c' j' k n) B2 /\ forall e, In e B1 -> mine k n e = false.
Proof.
  intros E I. destruct (bk_flow _ _ _ (book_all _ _ _ R) k n) as (r & F & _). rewrite E, flows_app in F. destruct (flows k n ROff A) as [q|]; [|discriminate F]. cbn [flows] in F. rewrite mine_beg in F. destruct q; try discriminate F. cbn [flow1] in F. exact (on_next _ _ _ _ _ _ _ _ F I).
Qed.
Theorem all_but_last k n i c j : nth_error (trials k n T) i = Some (c, j) -> S i < length (trials k n T) -> In (End c j k n FAgain) T.
Proof. destruct (bk_flow _ _ _ (book_all _ _ _ R) k n) as (r & F & _). exact (trials_up _ _ _ _ _ _ _ _ F). Qed.
(** So at most one attempt of a request had another end, or is running. *)
Theorem one_not_given_up c j c' j' k n : Tried s c j k n -> Tried s c' j' k n -> (c, j) <> (c', j') -> In (End c j k n FAgain) T \/ In (End c' j' k n FAgain) T.
Proof.
  rewrite <- !begins_are. intros I J N. apply in_split in I as (A & B & E). rewrite E in J. apply in_app_or in J as [J|[J|J]].
  - right. apply in_split in J as (A1 & A2 & ->). rewrite <- app_assoc in E. cbn [app] in E. destruct (tried_again _ _ _ _ _ _ c j E) as (B1 & B2 & Q & _); [apply in_or_app; right; now left|]. rewrite E, Q. apply in_or_app. right. right. apply in_or_app. right. now left.
  - congruence.
  - left. destruct (tried_again _ _ _ _ _ _ _ _ E J) as (B1 & B2 & -> & _). rewrite E. apply in_or_app. right. right. apply in_or_app. right. now left.
Qed.
Theorem given_up c j k n : In (End c j k n FAgain) T -> exists u l m, nth_error (m_cs s) c = Some u /\ u_open u = false /\ S j = length (u_att u) /\ 0 < j /\ (forall r, In r (u_rd u) -> r_fin r = true -> r_for r < j) /\
  nth_error (s_lives (q_n (m_cl s k))) n = Some l /\ Meth (l_end l) m /\ (once m -> exists b a, u_att u = b ++ [a] /\ length (u_wire u) = a_beg a).
Proof.
  intros I. destruct (end_says _ _ _ _ _ I) as (_ & u & U & (O & Q & _) & (_ & F & _) & P & l & m & M). exists u, l, m. split; [exact U|]. split; [exact O|]. split; [exact Q|]. split; [exact P|]. split; [|exact M].
  intros r Ir Fi. pose proof (in_for _ _ Ir Fi) as J. rewrite F in J. apply in_seq in J. lia.
Qed.
(** On one connection the attempts are in order, and only behind a whole
    response comes another. *)
Lemma place_order c A B j k n j' k' n' : T = A ++ Beg c j k n :: B -> In (Beg c j' k' n') B -> j < j'.
Proof.
  intros E I. pose proof (bk_place _ _ _ (book_all _ _ _ R) c) as P. rewrite E, places_app in P. cbn [places flat_map place] in P. rewrite Nat.eqb_refl in P. cbn [app] in P. fold (places c B) in P.
  assert (J : In j' (places c B)) by (apply in_flat_map; eexists; split; [exact I|]; cbn; rewrite Nat.eqb_refl; now left). apply In_nth_error in J as (i & J).
  assert (E1 : nth_error (seq 0 (length (loans c L))) (length (places c A)) = Some j) by (rewrite <- P, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (E2 : nth_error (seq 0 (length (loans c L))) (length (places c A) + S i) = Some j') by (rewrite <- P, nth_error_app2 by lia; replace (length (places c A) + S i - length (places c A)) with (S i) by lia; exact J).
  rewrite nth_error_seq in E1, E2. destruct (_ <? _) in E1; [|discriminate E1]. destruct (_ <? _) in E2; [|discriminate E2]. injection E1 as <-. injection E2 as <-. lia.
Qed.
Theorem next_after_whole c j k n k' n' : Tried s c j k n -> Tried s c (S j) k' n' -> In (End c j k n FDone) T.
Proof.
  intros A B. assert (Lt : S j < asked_on (m_cs s) c) by (destruct B as (u & a & U & E & _); unfold asked_on; rewrite U; exact (nth_error_Some_lt _ _ _ E)).
  destruct (one_end _ _ _ _ A) as [((_ & Q) & _)|(_ & f & I & _)]; [lia|]. destruct (end_says _ _ _ _ _ I) as (_ & u & U & E). unfold asked_on in Lt. rewrite U in Lt. destruct f; [exact I| | | |]; destruct E as ((_ & Q & _) & _); lia.
Qed.
Theorem other_conn c j j' k n : Tried s c j k n -> Tried s c j' k n -> j = j'.
Proof.
  intros A A'. destruct (Nat.eq_dec j j') as [|N]; [assumption|exfalso].
  assert (Go : forall i i', In (Beg c i k n) T -> Tried s c i' k n -> In (Beg c i' k n) T -> i <> i' -> (exists A B, T = A ++ Beg c i k n :: B /\ In (Beg c i' k n) B) -> False).
  { intros i i' I Ti J Ne (X & Y & E & K). pose proof (place_order _ _ _ _ _ _ _ _ _ E K) as Lt. destruct (tried_again _ _ _ _ _ _ _ _ E K) as (Y1 & Y2 & Q & _). assert (G : In (End c i k n FAgain) T) by (rewrite E, Q; apply in_or_app; right; right; apply in_or_app; right; now left).
    destruct (given_up _ _ _ _ G) as (u & _ & _ & U & _ & Q1 & _). destruct Ti as (u' & a & U' & Ea & _). assert (u' = u) as -> by congruence. apply nth_error_Some_lt in Ea. lia. }
  pose proof (proj2 (begins_are _ _ _ _) A) as I. pose proof (proj2 (begins_are _ _ _ _) A') as I'. pose proof I as J. apply in_split in J as (X & Y & E). pose proof I' as J'. rewrite E in J'. apply in_app_or in J' as [J'|[J'|J']].
  - apply in_split in J' as (X1 & X2 & ->). rewrite <- app_assoc in E. cbn [app] in E. apply (Go j' j I' A I (not_eq_sym N)). do 2 eexists. split; [exact E|]. apply in_or_app. right. now left.
  - congruence.
  - apply (Go j j' I A' I' N). eauto.
Qed.
End BOOK.
End PROXY.
