(** * DELTA-D2-B (file TryConn): each shared connection, whoever has it

    [NgxProxyLife.Runs] and [NgxProxyFacts.ConnOk] say of a proxy with one
    client how far the last request of each connection is.  Here the same is
    shown of the shared connections of [PoolChunk], for the client that has the
    connection, or for none.

    - [conn_fine], [pool_fine] (D2-12, D2-15): a connection in use is at the
      head, in the body or behind the response of its last request, as the
      transaction of its client says, and what is written of that request is
      what the transaction counts; an open one that no one has is behind a
      whole response, with its last request written whole;
    - [cached_past] (D2-14): a connection from the cache has a request before
      the one at hand;
    - [tx_told]: a transaction that waits, or is at the head, has no answer
      yet; one in the body, or behind it, has one;
    - [told_stays], [shut_stays]: an answer that began, and a client that is
      gone, stay so;
    - [frozen] (D2-12, D2-16): a closed connection that no one has is the same
      for ever, whatever the clients do.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolRefuse PoolChunk.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** One connection and the transaction of one client *)
Definition Begs (u : uconn) : Prop := forall m a, nth_error (u_att u) m = Some a -> a_beg a = length (whole_of (firstn m (u_att u))).
Record FineC (t : option tx) (c : nat) (u : uconn) : Prop := mkFineC {
  fc_on : forall x, t = Some x -> tx_on t = Some c -> On x u;
  fc_off : tx_on t <> Some c -> (u_open u = true -> AtRest u) /\ (AtHead u \/ AtBody u \/ AtRest u);
  fc_ok : ConnOk t c u;
  fc_beg : Begs u }.
Lemma on_dec (t : option tx) c : tx_on t = Some c \/ tx_on t <> Some c.
Proof. destruct (tx_on t) as [z|]; [destruct (Nat.eq_dec z c); [left|right]; congruence|right; discriminate]. Qed.
Lemma fine_three t c u : FineC t c u -> AtHead u \/ AtBody u \/ AtRest u.
Proof.
  intros [A B _ _]. destruct (on_dec t c) as [T|T]; [|exact (proj2 (B T))]. destruct t as [x|]; [|discriminate T]. apply (on_any x); [|exact (A _ eq_refl T)]. intros E. cbn in T. rewrite E in T. discriminate T.
Qed.
Lemma fine_off t t' c u : FineC t c u -> tx_on t <> Some c -> tx_on t' <> Some c -> FineC t' c u.
Proof. intros [A B C D] N N'. split; [intros; contradiction|intros _; exact (B N)|exact (conn_off _ _ _ _ C N N')|exact D]. Qed.
Lemma fine_shut t t' c u : FineC t c u -> tx_on t' <> Some c -> FineC t' c (closed u).
Proof. intros F N. split; [intros; contradiction|intros _; split; [discriminate|exact (fine_three _ _ _ F)]|exact (conn_shut _ _ _ _ (fc_ok _ _ _ F) N)|exact (fc_beg _ _ _ F)]. Qed.
Lemma fine_go x x' c u u' : FineC (Some x) c u -> same_tx x x' -> tx_on (Some x) = Some c -> tx_on (Some x') = Some c -> u_att u' = u_att u -> u_wire u' = u_wire u -> On x' u' -> FineC (Some x') c u'.
Proof.
  intros [A B C D] S T T' E1 E2 O. split; [intros y [= <-] _; exact O|intros N; contradiction|exact (conn_same _ _ _ _ _ C S T T' E1 E2)|]. unfold Begs. rewrite E1. exact D.
Qed.
Lemma fine_ask t no x c ca u : AtRest u -> Begs u -> ConnOk t c u -> tx_on t <> Some c -> u_open u = true -> FineC (Some (Tx no x 0 (THead c ca))) c (asks u no x).
Proof.
  intros R B C N O. assert (W : u_wire u = whole_of (u_att u)) by (destruct C as (l & a & p & S & _ & Q); exact (sent_all _ _ _ _ S (Q N O))).
  split; [intros y [= <-] _; exact (ask_head _ _ _ R)|intros X; destruct X; reflexivity|exact (conn_ask u (Tx no x 0 (THead c ca)) c W eq_refl eq_refl)|].
  intros m a E. cbn [asks u_att] in *. destruct (Nat.lt_ge_cases m (length (u_att u))) as [L|L].
  - rewrite nth_error_app1 in E by exact L. rewrite (B _ _ E), firstn_app. replace (m - length (u_att u)) with 0 by lia. cbn [firstn]. now rewrite app_nil_r.
  - rewrite nth_error_app2 in E by exact L. destruct (m - length (u_att u)) as [|z] eqn:D; [|destruct z; discriminate E]. injection E as <-. assert (m = length (u_att u)) as -> by lia. cbn [a_beg].
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r, W.
Qed.
Lemma fine_new no x c ca : FineC (Some (Tx no x 0 (THead c ca))) c (asks uc0 no x).
Proof.
  split; [intros y [= <-] _; apply ask_head; split; [reflexivity|intros r []]|intros X; destruct X; reflexivity|exact (conn_ask uc0 (Tx no x 0 (THead c ca)) c eq_refl eq_refl eq_refl)|].
  intros [|m] a E; [injection E as <-; reflexivity|destruct m; discriminate E].
Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Pwide := (pwide cd host).
Local Abbreviation Pbody := (pbody cd host).
Local Abbreviation brun := (PoolChunk.brun cd host).

Definition FineAt (p : pst) (c : nat) : Prop := forall u, nth_error (p_cs p) c = Some u -> FineC (p_tx p) c u.
Lemma fine_set n n' cs t t' sr sr' k u u' c : FineAt (P n cs t sr) c -> nth_error cs k = Some u -> (c <> k -> tx_on t <> Some c /\ tx_on t' <> Some c) -> (FineC t k u -> FineC t' k u') -> FineAt (P n' (setn k u' cs) t' sr') c.
Proof.
  intros F E N H v Q. cbn [p_cs p_tx] in *. destruct (setn_find _ _ _ _ _ _ E Q) as [(-> & ->)|(Ne & G)]; [exact (H (F _ E))|]. destruct (N Ne) as (N1 & N2). exact (fine_off _ _ _ _ (F _ G) N1 N2).
Qed.
Local Ltac away := let N := fresh in intros N; cbn; split; congruence.
Lemma fine_step p p' c : Pstep p p' -> FineAt p c -> FineAt p' c.
Proof.
  intros S F. destruct S.
  - exact F.
  - exact F.
  - intros u E. apply (fine_off None); [exact (F u E)|discriminate|discriminate].
  - (* new *) intros v E. cbn [p_cs p_tx] in *. destruct (Nat.lt_ge_cases c (length cs)) as [L|L].
    + rewrite nth_error_app1 in E by exact L. eapply fine_off; [exact (F v E)|discriminate|cbn; intros [= Z]; lia].
    + rewrite nth_error_app2 in E by exact L. destruct (c - length cs) as [|z] eqn:D; [|destruct z; discriminate E]. injection E as <-. assert (c = length cs) as -> by lia. apply fine_new.
  - (* from the cache *) refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. exact (fine_ask _ _ _ _ _ _ (proj1 (fc_off _ _ _ G ltac:(discriminate)) H0) (fc_beg _ _ _ G) (fc_ok _ _ _ G) ltac:(discriminate) H0).
  - (* written *) refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H0 _ _); [intros N; cbn in H |- *; destruct ph; split; congruence|]. intros [A B (l & a & q & (A1 & A2 & A3) & B1 & _) D]. split.
    + intros y0 [= <-] _. exact (A _ eq_refl H).
    + intros X. destruct X. exact H.
    + destruct (B1 _ eq_refl H) as (-> & Z1 & Z2). cbn [t_put t_no t_text] in *. rewrite Z2 in *. destruct (firstn_more p y x H3 A2) as (F1 & F2).
      exists l, a, (p + length y). split; [|split; [intros y0 [= <-] _; auto|intros X; destruct X; exact H]]. split; [exact A1|]. rewrite Z2. split; [exact F2|]. cbn [u_wire]. rewrite F1, A3, app_assoc. reflexivity.
    + exact D.
  - (* read *) refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H0 _ _); [intros N; split; congruence|]. intros G. destruct t as [x|]; [|discriminate H]. eapply fine_go; [exact G|repeat split|exact H|exact H|reflexivity|reflexivity|]. exact (fc_on _ _ _ G _ eq_refl H).
  - (* 103 *) refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. eapply fine_go; [exact G|repeat split|reflexivity|reflexivity|reflexivity|reflexivity|]. destruct (fc_on _ _ _ G _ eq_refl eq_refl) as (A1 & A2 & A3).
    cbn. unfold AtHead, fors in *. cbn [reads u_att u_rd]. rewrite fors_app. cbn. rewrite app_nil_r. split; [exact A1|]. split; [exact A2|]. apply ends_snoc; [exact A3|discriminate].
  - (* the head *) clearbody f. refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [intros N; cbn; destruct (over f); split; congruence|]. intros G.
    eapply fine_go; [exact G|repeat split|reflexivity|cbn; destruct (over f); reflexivity|reflexivity|reflexivity|]. destruct (fc_on _ _ _ G _ eq_refl eq_refl) as (A1 & A2 & A3).
    assert (Q : fors (reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))])) = seq 0 (length (u_att u))).
    { unfold fors in *. cbn [reads u_rd]. rewrite fors_app, A2. cbn. rewrite <- seq_snoc. f_equal. destruct (u_att u); [congruence|reflexivity]. }
    unfold On. cbn [t_ph]. destruct (over f); [split; [exact Q|apply ends_snoc; [exact A3|discriminate]]|]. split; [exact A1|]. split; [exact Q|]. do 2 eexists. split; [reflexivity|]. auto.
  - (* the body *) refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [intros N; cbn; destruct (over f'); split; congruence|]. intros G. eapply fine_go; [exact G|repeat split|reflexivity|cbn; destruct (over f'); reflexivity|reflexivity|reflexivity|].
    pose proof (fc_on _ _ _ G _ eq_refl eq_refl) as A1. unfold On in *. cbn [t_ph] in *. destruct (over f'); [exact (rest_fin _ _ A1)|exact A1].
  - refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. pose proof (rest_fin _ (u_used u) (fc_on _ _ _ G _ eq_refl eq_refl)) as R. destruct (conn_shut _ None _ _ (fc_ok _ _ _ G) ltac:(discriminate)) as (l & a & q & X).
    split; [discriminate|intros _; split; [discriminate|right; right; exact R]|exists l, a, q; exact X|exact (fc_beg _ _ _ G)].
  - refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. apply (fine_shut _ _ _ _ G). discriminate.
  - (* kept *) intros v E. specialize (F v E). cbn [p_tx] in *. destruct (Nat.eq_dec c k) as [->|N]; [|eapply fine_off; [exact F|cbn; congruence|discriminate]]. pose proof (fc_on _ _ _ F _ eq_refl eq_refl) as R.
    split; [discriminate|intros _; split; [intros _; exact R|right; right; exact R]| |exact (fc_beg _ _ _ F)]. destruct (fc_ok _ _ _ F) as (l & a & q & X & Y & _). exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ _. destruct (Y _ eq_refl eq_refl) as (-> & _ & ->). reflexivity.
  - (* kept, and what was left dropped *) refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. pose proof (fc_on _ _ _ G _ eq_refl eq_refl) as R.
    split; [discriminate|intros _; split; [intros _; exact R|right; right; exact R]| |exact (fc_beg _ _ _ G)]. destruct (fc_ok _ _ _ G) as (l & a & q & X & Y & _). exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ _. destruct (Y _ eq_refl eq_refl) as (-> & _ & ->). reflexivity.
  - refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. apply (fine_shut _ _ _ _ G). discriminate.
  - (* idle *) intros v E. cbn [p_cs p_tx] in *. destruct (setn_find _ _ _ _ _ _ H0 E) as [(-> & ->)|(N & G)]; [exact (fine_shut _ _ _ _ (F _ H0) H)|exact (F _ G)].
  - refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. apply (fine_shut _ _ _ _ G). discriminate.
  - refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H _ _); [away|]. intros G. apply (fine_shut _ _ _ _ G). discriminate.
  - intros v E. apply (fine_off (Some (Tx no x p TWait))); [exact (F v E)|discriminate|discriminate].
  - (* the client is gone *) intros v E. specialize (F v E). cbn [p_tx p_cs] in *. destruct (on_dec (Some t) c) as [T|T]; [|eapply fine_off; [exact F|exact T|discriminate]]. destruct (H0 _ T) as (w & W1 & W2). assert (w = v) as -> by congruence.
    pose proof (fine_shut _ None _ _ F ltac:(discriminate)) as G. assert (Q : closed v = v) by (destruct v; cbn in *; now subst). rewrite Q in G. exact G.
  - refine (fine_set _ _ _ _ _ _ _ _ _ _ _ F H1 _ _); [intros N; split; congruence|]. intros [A B (l & a & q & X & Y & _) D]. split; [exact A|intros X0; contradiction| |exact D]. exists l, a, q. split; [exact X|]. split; [exact Y|contradiction].
Qed.
Lemma fine_body p p' c : Pbody p p' -> FineAt p c -> FineAt p' c.
Proof.
  intros S F. unfold FineAt in *. destruct (conns_shadow _ _ _ _ S) as [(-> & ->)|(s1 & S1 & -> & ->)]; [exact F|exact (fine_step _ _ _ S1 F)].
Qed.

(** ** The pool *)
Definition conn_fine (s : mst) : Prop := forall c k, (forall j, j <> k -> tx_on (q_tx (m_cl s j)) <> Some c) -> FineAt (as_one s k) c.
Theorem pool_fine s : brun s -> conn_fine s.
Proof.
  induction 1 as [|s k p' R IH S Al]; [intros c k _ u E; destruct c; discriminate E|]. pose proof (body_single _ _ _ R) as One. intros c i Ni.
  assert (Own : (forall j, j <> k -> tx_on (q_tx (m_cl s j)) <> Some c) -> FineAt p' c) by (intros N; exact (fine_body _ _ _ S (IH c k N))).
  destruct (Nat.eq_dec i k) as [->|N].
  - assert (Q : as_one (after s k p') k = p') by (unfold as_one; rewrite after_at; now destruct p'). rewrite Q. apply Own. intros j Nj. specialize (Ni j Nj). rewrite after_off in Ni by exact Nj. exact Ni.
  - pose proof (Ni k (not_eq_sym N)) as Nk. rewrite after_at in Nk. cbn [q_tx] in Nk. destruct (on_dec (q_tx (m_cl s i)) c) as [T|T].
    + destruct (Al _ _ N T) as (E & _). intros u U. cbn [as_one p_tx p_cs after m_cs] in *. rewrite E in U. replace (q_tx (m_cl (after s k p') i)) with (q_tx (m_cl s i)) by (now rewrite after_off). refine (IH c i _ u U). intros j Nj Tj. exact (Nj (One _ _ _ Tj T)).
    + intros u U. cbn [as_one p_tx p_cs] in U |- *. replace (q_tx (m_cl (after s k p') i)) with (q_tx (m_cl s i)) by (now rewrite after_off). refine (fine_off _ _ _ _ (Own _ u U) Nk T).
      intros j Nj. destruct (Nat.eq_dec j i) as [->|Nji]; [exact T|]. specialize (Ni j Nji). rewrite after_off in Ni by exact Nj. exact Ni.
Qed.
Corollary held_fine s k c u : brun s -> tx_on (q_tx (m_cl s k)) = Some c -> nth_error (m_cs s) c = Some u -> FineC (q_tx (m_cl s k)) c u.
Proof. intros R T U. refine (pool_fine s R c k _ u U). intros j N Tj. exact (N (body_single _ _ _ R _ _ _ Tj T)). Qed.
Corollary free_fine s c u : brun s -> (forall k, tx_on (q_tx (m_cl s k)) <> Some c) -> nth_error (m_cs s) c = Some u -> FineC None c u.
Proof. intros R T U. refine (fine_off _ _ _ _ (pool_fine s R c 0 (fun j _ => T j) u U) (T 0) _). discriminate. Qed.
Lemma holder s c : brun s -> (exists k, tx_on (q_tx (m_cl s k)) = Some c) \/ forall k, tx_on (q_tx (m_cl s k)) <> Some c.
Proof. intros R. destruct (run_blrun _ _ _ R) as (L & RL). destruct (body_book _ _ _ _ c RL) as ([| |k i|] & _ & A); cbn in A; [right|right; apply A|left; exists k; apply A|right; apply A].
  intros k T. destruct (po_seen _ _ (body_all _ _ _ R) k) as (vs & vt & vr & pl & Se). pose proof (se_tx _ _ _ _ _ _ _ _ _ Se) as X. rewrite T in X. destruct X as (v & b & u & _ & _ & U & _). congruence.
Qed.
Lemma held_there s k c : brun s -> tx_on (q_tx (m_cl s k)) = Some c -> exists u, nth_error (m_cs s) c = Some u.
Proof. intros R T. destruct (po_seen _ _ (body_all _ _ _ R) k) as (vs & vt & vr & pl & Se). pose proof (se_tx _ _ _ _ _ _ _ _ _ Se) as X. rewrite T in X. destruct X as (v & b & u & _ & _ & U & _). eauto. Qed.
Lemma asked_some s c u : brun s -> nth_error (m_cs s) c = Some u -> exists l a p, Sent u l a p.
Proof. intros R U. destruct (holder s c R) as [(k & T)|N]; [destruct (fc_ok _ _ _ (held_fine _ _ _ _ R T U)) as (l & a & p & S & _)|destruct (fc_ok _ _ _ (free_fine _ _ _ R N U)) as (l & a & p & S & _)]; eauto. Qed.
(** The request of the transaction is the last one on its connection. *)
Lemma held_last s k c u x : brun s -> q_tx (m_cl s k) = Some x -> tx_on (Some x) = Some c -> nth_error (m_cs s) c = Some u -> exists l a, u_att u = l ++ [a] /\ a_no a = t_no x /\ a_text a = t_text x /\ t_put x <= length (t_text x) /\ u_wire u = whole_of l ++ firstn (t_put x) (t_text x).
Proof.
  intros R E T U. rewrite <- E in T. destruct (fc_ok _ _ _ (held_fine _ _ _ _ R T U)) as (l & a & p & (S1 & S2 & S3) & B & _). destruct (B _ E T) as (-> & N & Tx). exists l, a. rewrite <- N, <- Tx. auto.
Qed.

(** ** Who is from the cache *)
Lemma cached_moves p p' x c : Pbody p p' -> p_tx p' = Some x -> t_ph x = THead c true -> (exists y, p_tx p = Some y /\ t_ph y = THead c true) \/ exists n cs no t sr u, p = P n cs (Some (Tx no t 0 TWait)) sr /\ nth_error cs c = Some u /\ nth_error (p_cs p') c = Some (asks u no t).
Proof.
  intros S E Ph. destruct (conns_shadow _ _ _ _ S) as [(_ & T)|(s1 & S1 & C & T)]; [left; exists x; rewrite <- T; auto|]. rewrite T in E. rewrite C. clear S C T. destruct S1; cbn [p_tx p_cs] in *; try discriminate E; try (left; exists x; auto; fail); injection E as <-; cbn [t_ph] in Ph; try discriminate Ph.
  - injection Ph as ->. right. do 6 eexists. split; [reflexivity|]. split; [eassumption|]. eapply setn_at. eassumption.
  - subst ph. left. eexists. split; reflexivity.
  - clearbody f. cbn [t_ph] in Ph. destruct (over f); discriminate Ph.
  - cbn [t_ph] in Ph. destruct (over f'); discriminate Ph.
Qed.
Theorem cached_past s k x c : brun s -> q_tx (m_cl s k) = Some x -> t_ph x = THead c true -> 1 < asked_on (m_cs s) c.
Proof.
  intros R. revert k x c. induction R as [|s k p' R IH S Al]; intros i x c E Ph; [discriminate E|]. destruct (Nat.eq_dec i k) as [->|N].
  - rewrite after_at in E. cbn [q_tx] in E. destruct (cached_moves _ _ _ _ S E Ph) as [(y & Ey & Py)|(n & cs & no & t & sr & u & Q & U & U')].
    + pose proof (IH _ _ _ Ey Py) as L. pose proof (asked_more _ _ c (pbody_con _ _ _ _ S)) as M. cbn [as_one p_cs after m_cs] in *. lia.
    + unfold as_one in Q. injection Q as _ Cs _ _. rewrite <- Cs in U. destruct (asked_some _ _ _ R U) as (l & a & p & (A & _)). cbn [after m_cs]. unfold asked_on. rewrite U'. cbn [asks u_att]. rewrite A, !length_app. cbn. lia.
  - rewrite after_off in E by exact N. pose proof (IH _ _ _ E Ph) as L. pose proof (asked_more _ _ c (pbody_con _ _ _ _ S)) as M. cbn [as_one p_cs after m_cs] in *. lia.
Qed.

(** ** What the client has of a transaction *)
(** The final answer to request [no] has begun. *)
Definition Told_no (n : st) (no : nat) : Prop := exists i e, FE n i e /\ e_no e = no.
Lemma moved_ph v x y : moved v (Some x) = Some y -> t_no y = t_no x /\ match t_ph x, t_ph y with TWait, TWait | THead _ _, THead _ _ | TBody _ _ _ _, TBody _ _ _ _ | TDone _ _, TDone _ _ => True | _, _ => False end.
Proof. destruct x as [no t p [|k ca|k f c cl|k cl]]; intros [= <-]; cbn; auto. Qed.
Theorem tx_told s k x : brun s -> q_tx (m_cl s k) = Some x -> match t_ph x with TWait | THead _ _ => Awaits (q_n (m_cl s k)) (t_no x) | _ => Told_no (q_n (m_cl s k)) (t_no x) end.
Proof.
  intros R E. destruct (po_seen _ _ (body_all _ _ _ R) k) as (vs & vt & vr & pl & Se). pose proof (xb_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ Se)) as G. pose proof (se_tx _ _ _ _ _ _ _ _ _ Se) as X. rewrite E in X.
  destruct (tx_on (Some x)) as [c|] eqn:T.
  - destruct X as (v & b & u & _ & V & _ & ->). destruct (moved v (Some x)) as [y|] eqn:M; [|discriminate M]. destruct (moved_ph _ _ _ M) as (No & Ph). pose proof (moved_on v (Some x) c T) as Ty. rewrite M in Ty. rewrite <- No. destruct G as [I Ru Sr _ _].
    assert (Done : (AtBody u \/ AtRest u) -> Told_no (q_n (m_cl s k)) (t_no y)).
    { intros A. destruct (iv_conn _ _ I _ _ V) as ((l & a & p & (Ea & _) & B & _) & _). destruct (B _ eq_refl Ty) as (_ & Na & _). assert (In (length l) (fors u)) as J by (destruct A as [(_ & F & _)|(F & _)]; rewrite F, Ea, length_app; apply in_seq; cbn; lia).
      destruct (for_in _ _ J) as (r & Ir & Fi & Fo). apply In_nth_error in Ir as (m & Ir). destruct (so_rd _ _ _ Sr v m r) as (i & Ii); [split; [exists u; auto|exact Fi]|]. destruct (iv_src _ _ I _ _ _ Ii) as (e & u1 & r1 & a1 & E1 & E2 & E3 & E4 & E5). cbn [p_n p_cs] in *. assert (u1 = u) as -> by congruence. assert (r1 = r) as -> by congruence.
      rewrite Fo, Ea, nth_error_app2, Nat.sub_diag in E4 by lia. injection E4 as <-. destruct (so_of _ _ _ Sr _ _ _ Ii) as (e' & _ & (X1 & X2) & _). exists i, e'. split; [split; assumption|]. congruence. }
    pose proof (proj1 (cr_on _ _ _ (Ru _ _ V) _ eq_refl Ty)) as O. unfold On in O. pose proof (iv_tx _ _ I _ eq_refl) as (_ & _ & _ & Aw). cbn [p_n] in Aw. destruct (t_ph x), (t_ph y); try contradiction; auto.
  - subst vt. pose proof (iv_tx _ _ (go_inv _ _ G) _ eq_refl) as (_ & _ & _ & Aw). cbn [p_n] in Aw. destruct (t_ph x) eqn:Ph; cbn in T; rewrite Ph in T; try discriminate T. exact Aw.
Qed.
Theorem wait_untold s k x : brun s -> q_tx (m_cl s k) = Some x -> Awaits (q_n (m_cl s k)) (t_no x) -> ~ Told_no (q_n (m_cl s k)) (t_no x).
Proof.
  intros R E (o & Eo & Lo & So & _ & Nw) (i & e & (Ei & Fe) & No). destruct (po_seen _ _ (body_all _ _ _ R) k) as (vs & vt & vr & pl & Se). pose proof (xb_good _ _ _ (se_run _ _ _ _ _ _ _ _ _ Se)) as G.
  assert (V : vt <> None) by (pose proof (se_tx _ _ _ _ _ _ _ _ _ Se) as X; rewrite E in X; destruct (tx_on (Some x)); [destruct X as (? & ? & ? & _ & _ & _ & ->); discriminate|rewrite X; discriminate]).
  destruct (go_turns _ _ G) as [T|(_ & T & _)]; [|cbn in T; contradiction]. pose proof (tu_no _ T) as Q. cbn [p_n] in Q. assert (J : In (e_no e) (map e_no (finals (q_n (m_cl s k))))) by (apply in_map, filter_In; split; [exact (nth_error_In _ _ Ei)|exact Fe]).
  rewrite Q in J. apply in_seq in J. unfold given in J. rewrite Eo, So in J. lia.
Qed.
Lemma told_step p p' no : Pbody p p' -> Told_no (p_n p) no -> Told_no (p_n p') no.
Proof.
  assert (More_ : forall n n' x, s_resp n' = s_resp n ++ x -> Told_no n no -> Told_no n' no).
  { intros n n' x E (i & e & (E1 & E2) & N). exists i, e. split; [split; [rewrite E; rewrite nth_error_app1; [exact E1|apply nth_error_Some; congruence]|exact E2]|exact N]. }
  assert (Old : forall s s', Pstep s s' -> Told_no (p_n s) no -> Told_no (p_n s') no).
  { intros s s' S (i & e & (E1 & E2) & N). destruct (pstep_onward _ _ _ _ S) as (O & _). destruct (on_resp _ _ O _ _ E1) as (_ & e' & E' & Q1 & Q2 & _). exists i, e'. split; [split; [exact E'|congruence]|congruence]. }
  intros [W _|n' C ->].
  - destruct (headless_shadow _ _ _ _ W) as [S|[(n & n' & cs & sr & L & _ & -> & ->)|[(n & cs & sr & a & b & _ & _ & -> & ->)|[(n & n' & cs & sr & N & -> & ->)|(s1 & S & _ & A & _)]]]]; cbn [p_n].
    + exact (Old _ _ S).
    + destruct (last_fe _ _ _ L) as (x & E & _). exact (More_ _ _ _ E).
    + apply (More_ _ _ []). cbn. now rewrite app_nil_r.
    + apply (More_ _ _ []). destruct (nines_facts _ _ _ N) as (_ & _ & _ & _ & _ & _ & E & _). now rewrite E, app_nil_r.
    + intros T. destruct (Old _ _ S T) as (i & e & (E1 & E2) & No). destruct (ev_back _ _ _ _ (al_resp _ _ A) E1) as (e' & E' & (Q1 & Q2 & _)). exists i, e'. split; [split; [exact E'|congruence]|congruence].
  - cbn [p_n]. apply (More_ _ _ []). destruct (chunk_still _ _ _ C) as (_ & _ & E & _). now rewrite E, app_nil_r.
Qed.
Lemma shut_step p p' : Pbody p p' -> s_shut (p_n p) = true -> s_shut (p_n p') = true.
Proof.
  intros S Sh. destruct (pbody_client _ _ _ _ S) as [->|C]; [exact Sh|]. destruct C as [C|C|C|C|a b _ C _ _ _ _|s v kp bg at0 tb nx out g w t ls E F _ Q _].
  - rewrite (shut_still cd _ _ (MSide _ _ _ C)) in Sh. discriminate Sh.
  - destruct (chunk_still _ _ _ C) as (X & _). congruence.
  - now rewrite (sa_shut _ _ C).
  - destruct (last_at _ _ _ C) as (e & o & _ & _ & _ & _ & _ & X & _). congruence.
  - congruence.
  - rewrite Q in Sh. discriminate Sh.
Qed.
(** The client is gone, or the final answer to [no] has begun. *)
Definition Spent (n : st) (no : nat) : Prop := s_shut n = true \/ Told_no n no.
Lemma spent_step p p' no : Pbody p p' -> Spent (p_n p) no -> Spent (p_n p') no.
Proof. intros S [A|A]; [left; exact (shut_step _ _ S A)|right; exact (told_step _ _ _ S A)]. Qed.

(** ** A closed connection that no one has *)
Theorem frozen s k p' c u : Pbody (as_one s k) p' -> Alone s k p' -> nth_error (m_cs s) c = Some u -> u_open u = false -> (forall j, tx_on (q_tx (m_cl s j)) <> Some c) -> nth_error (p_cs p') c = Some u /\ forall j, tx_on (q_tx (m_cl (after s k p') j)) <> Some c.
Proof.
  intros S Al U O N. assert (X : nth_error (p_cs p') c = Some u /\ tx_on (p_tx p') <> Some c).
  { destruct (pbody_deal _ _ _ _ S) as [(T & _ & D)|[(c0 & v & _ & _ & T & _ & V & _ & El & _ & W)|[(c0 & u0 & v & T & T' & [_ _ G _] & _)|(c0 & u0 & _ & T & _ & [G1 G2 G _])]]]; cbn [as_one p_tx p_cs] in *.
    - split; [|rewrite T; apply N]. destruct D as [->|(c0 & u0 & v & T0 & [_ _ G _])]; [exact U|]. cbn in G, T0. rewrite G; [exact U|]. intros ->. exact (N k T0).
    - assert (c <> c0) as Ne by (intros ->; destruct W as [W|(u1 & W & W1 & _)]; congruence). split; [rewrite (El _ Ne); exact U|congruence].
    - split; [|rewrite T'; discriminate]. rewrite G; [exact U|]. intros ->. exact (N k T).
    - split; [|rewrite T; apply N]. destruct (Nat.eq_dec c c0) as [->|Ne]; [|rewrite (G _ Ne); exact U]. rewrite G2. assert (u0 = u) as -> by congruence. f_equal. destruct u; cbn in *; now subst. }
  split; [exact (proj1 X)|]. intros j Tj. apply tx_is in Tj as [(_ & Tj)|(_ & Tj)]; [exact (proj2 X Tj)|exact (N j Tj)].
Qed.
End PROXY.
