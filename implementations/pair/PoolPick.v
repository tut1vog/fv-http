(** * IV1398 (file PoolPick): what a client does on a shared connection, as a
      step of a proxy that has only that one

    [PoolView] has many clients on one list of server connections.  What is
    proved of the reader of responses ([RespAgree.reading_ready]) and of what
    it passes on ([PassOn.pass_ready]) is said of a proxy whose connection to
    the server is the first one.  [pick c] is that: the client's side, the
    connection [c] of the list, whole, with what others have done on it, and
    of the client's transaction and sources what is on [c].

    - [pick_step] (IV1398): a step of a client that has [c] in use, or takes
      it, is a step of [NgxProxy.pstep] there, or nothing changes there;
    - [pick_other]: a step of a client that has not only leaves [c] as it is
      or closes it;
    - [shape_step]: how the requests lie on the connection, one behind the
      other, and what the one that is written now is ([Shape]), is kept by
      each step, whoever the requests before are of.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From DMCommon Require Import Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts.
From IVPair Require Import PoolView.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition con_at (cs : list uconn) (c : nat) : list uconn := match nth_error cs c with Some u => [u] | None => [] end.
Definition src_on (c : nat) (sr : list (nat * option (nat * nat))) : list (nat * option (nat * nat)) :=
  flat_map (fun x => match x with (i, None) => [(i, None)] | (i, Some (k, m)) => if k =? c then [(i, Some (0, m))] else [] end) sr.
Definition pick (c : nat) (s : pst) : pst := P (p_n s) (con_at (p_cs s) c) (moved 0 (p_tx s)) (src_on c (p_src s)).
Lemma con_there cs c u : nth_error cs c = Some u -> con_at cs c = [u]. Proof. unfold con_at. now intros ->. Qed.
Lemma con_new cs c u v : nth_error cs c = Some u -> con_at (setn c v cs) c = [v]. Proof. intros E. apply con_there. exact (setn_at _ _ _ _ E). Qed.
Lemma con_off cs c k v : c <> k -> con_at (setn k v cs) c = con_at cs c. Proof. intros N. unfold con_at. now rewrite setn_off by exact N. Qed.
Lemma src_app c a b : src_on c (a ++ b) = src_on c a ++ src_on c b. Proof. apply flat_map_app. Qed.
Lemma src_in c sr i k m : In (i, Some (k, m)) (src_on c sr) <-> k = 0 /\ In (i, Some (c, m)) sr.
Proof.
  unfold src_on. rewrite in_flat_map. split.
  - intros ([j [[k' m']|]] & I & J); [|destruct J as [J|[]]; discriminate J]. destruct (Nat.eqb_spec k' c) as [->|N]; [|destruct J]. destruct J as [J|[]]. injection J as <- <- <-. auto.
  - intros (-> & I). exists (i, Some (c, m)). split; [exact I|]. rewrite Nat.eqb_refl. now left.
Qed.
Lemma src_fst c sr : NoDup (map fst sr) -> NoDup (map fst (src_on c sr)).
Proof.
  induction sr as [|[i o] sr IH]; [intros H; exact H|]. intros H. inversion H as [|x l N H']; subst. specialize (IH H'). assert (Nn : ~ In i (map fst (src_on c sr))).
  { intros I. apply N. apply in_map_iff in I as ([j o'] & <- & I). apply in_map_iff. unfold src_on in I. apply in_flat_map in I as ([j' [[k m]|]] & I & J); [destruct (k =? c); [|destruct J]|]; destruct J as [[= <- _]|[]]; eexists; (split; [|exact I]); reflexivity. }
  destruct o as [[k m]|]; [unfold src_on in *; cbn; destruct (k =? c); [constructor; assumption|exact IH]|constructor; assumption].
Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
(** IV1398 *)
Theorem pick_step c s s' : Pstep s s' -> tx_on (p_tx s) = Some c \/ (tx_on (p_tx s) = None /\ tx_on (p_tx s') = Some c) -> pick c s' = pick c s \/ Pstep (pick c s) (pick c s').
Proof.
  intros S H. unfold pick. destruct S; cbn [p_n p_cs p_tx p_src] in *;
    try (destruct H as [H|(H & H')]; [|solve [discriminate H'|congruence|discriminate H]]); try discriminate H;
    try (cbn [tx_on t_ph] in H; injection H as ->);
    rewrite ?src_app;
    try (match goal with E : nth_error _ c = Some _ |- _ => rewrite ?(con_new _ _ _ _ E), ?(con_there _ _ _ E) end).
  - (* PSide *) right. now apply PSide.
  - (* PConnect *) destruct H as [H|(_ & H)]; [discriminate H|]. cbn in H. injection H as <-. right. unfold con_at. rewrite (proj2 (nth_error_None cs (length cs)) (le_n _)), nth_error_app2, Nat.sub_diag by lia. cbn.
    exact (PConnect cd host n [] (src_on (length cs) sr) no x).
  - (* PReuse *) destruct H as [H|(_ & H)]; [discriminate H|]. cbn in H. injection H as ->. rewrite (con_new _ _ _ _ H0), (con_there _ _ _ H0). right. exact (PReuse cd host n [u] (src_on c sr) no x 0 u eq_refl H1 H2).
  - (* PWrite *) assert (k = c) as -> by congruence. rewrite (con_new _ _ _ _ H1), (con_there _ _ _ H1). right. refine (PWrite cd host n [u] (src_on c sr) no x p (on_conn 0 ph) 0 u y _ eq_refl H2 H3 H4). destruct ph; [discriminate H0|reflexivity..].
  - (* PRecv *) assert (k = c) as -> by congruence. rewrite (con_new _ _ _ _ H1), (con_there _ _ _ H1). right. refine (PRecv cd host n [u] (src_on c sr) (moved 0 t) 0 u y _ eq_refl H2 H3). exact (moved_on 0 _ _ H).
  - (* PHint *) right. exact (PHint cd host n [u] (src_on c sr) no x p 0 ca u h eq_refl H1 H2 H3).
  - (* PHead *) right. cbn [src_on flat_map]. rewrite Nat.eqb_refl. cbn [app].
    pose proof (PHead cd host n n' [u] (src_on c sr) no x p 0 ca u h d m o l c0 fr mk pre mid post eq_refl H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11) as Q. cbn [setn] in Q. destruct (over f) eqn:Of; unfold f in Of; rewrite Of in Q; exact Q.
  - (* PData *) right. pose proof (PData cd host n n' [u] (src_on c sr) no x p 0 f c0 cl u m y f' eq_refl H1 H2) as Q. cbn [setn] in Q. destruct (over f'); exact Q.
  - (* PEof *) right. exact (PEof cd host n n' [u] (src_on c sr) no x p 0 c0 cl u eq_refl H1 H2).
  - (* PCut *) right. exact (PCut cd host n n' [u] (src_on c sr) no x p 0 f c0 cl u eq_refl H1).
  - (* PKeep *) right. exact (PKeep cd host n [u] (src_on c sr) no x 0 u eq_refl H1).
  - (* PLeave *) right. exact (PLeave cd host n [u] (src_on c sr) no x 0 u eq_refl H1).
  - (* PClose *) right. exact (PClose cd host n [u] (src_on c sr) no x p 0 u cl eq_refl).
  - (* PIdle *) left. rewrite con_off by congruence. reflexivity.
  - (* PRetry *) right. exact (PRetry cd host n [u] (src_on c sr) no x p 0 u m eq_refl H1 H2).
  - (* PFail *) right. exact (PFail cd host n n' [u] (src_on c sr) no x p 0 ca u eq_refl H1).
  - (* PAbort *) right. refine (PAbort cd host n (con_at cs c) (src_on c sr) (Tx (t_no t) (t_text t) (t_put t) (on_conn 0 (t_ph t))) H0 _).
    intros j Q. assert (Q' : tx_on (moved 0 (Some t)) = Some j) by exact Q. rewrite (moved_on 0 _ _ H) in Q'. injection Q' as <-. destruct (H1 c H) as (u & E & O). exists u. rewrite (con_there _ _ _ E). auto.
  - (* PDrop *) assert (k = c) as -> by congruence. rewrite (con_new _ _ _ _ H2), (con_there _ _ _ H2). right.
    refine (PDrop cd host n [u] (src_on c sr) (Tx (t_no t) (t_text t) (t_put t) (on_conn 0 (t_ph t))) 0 u H0 _ eq_refl). exact (moved_on 0 _ _ H).
Qed.
Lemma pick_other c s s' : Pstep s s' -> tx_on (p_tx s) <> Some c -> tx_on (p_tx s') <> Some c -> forall u, nth_error (p_cs s') c = Some u -> nth_error (p_cs s) c = Some u \/ exists v, nth_error (p_cs s) c = Some v /\ u = closed v.
Proof.
  intros S N N' u E. destruct S; cbn [p_n p_cs p_tx p_src] in *; auto;
    try (match type of E with nth_error (setn ?k _ _) _ = _ => destruct (Nat.eq_dec c k) as [Ck|Nk]; [|rewrite setn_off in E by exact Nk; auto]; subst k; first
      [ match goal with Q : nth_error _ c = Some ?w |- _ => rewrite (setn_at _ _ _ _ Q) in E; injection E as <-; right; exists w; split; [exact Q|reflexivity] end
      | exfalso; first [exact (N eq_refl)|exact (N' eq_refl)|congruence] ] end).
  destruct (Nat.lt_ge_cases c (length cs)) as [L|L]; [rewrite nth_error_app1 in E by exact L; auto|]. exfalso. rewrite nth_error_app2 in E by exact L. destruct (c - length cs) as [|z] eqn:D; [|destruct z; discriminate E]. apply N'. cbn. f_equal. lia.
Qed.

(** ** How the requests lie on it *)
Definition Placed (u : uconn) : Prop := forall m a, nth_error (u_att u) m = Some a -> a_beg a = length (whole_of (firstn m (u_att u))).
Definition Shape (t : option tx) (u : uconn) : Prop := ConnOk t 0 u /\ Placed u.
Lemma placed_same u u' : u_att u' = u_att u -> Placed u -> Placed u'. Proof. intros E P. unfold Placed. rewrite E. exact P. Qed.
Lemma placed_ask u no x : Placed u -> u_wire u = whole_of (u_att u) -> Placed (asks u no x).
Proof.
  intros A W m a E. cbn [asks u_att] in *. destruct (Nat.lt_ge_cases m (length (u_att u))) as [L|L].
  - rewrite nth_error_app1 in E by exact L. rewrite (A _ _ E), firstn_app. replace (m - length (u_att u)) with 0 by lia. cbn [firstn]. now rewrite app_nil_r.
  - rewrite nth_error_app2 in E by exact L. destruct (m - length (u_att u)) as [|z] eqn:D; [|destruct z; discriminate E]. injection E as <-. cbn [a_beg].
    assert (m = length (u_att u)) as -> by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. now rewrite app_nil_r, W.
Qed.
Lemma shape_new no x ca : Shape (Some (Tx no x 0 (THead 0 ca))) (asks uc0 no x).
Proof. split; [exact (conn_ask uc0 (Tx no x 0 (THead 0 ca)) 0 eq_refl eq_refl eq_refl)|]. apply placed_ask; [intros [|m] a E; discriminate E|reflexivity]. Qed.
Lemma one_at {T : Type} k (u v : T) : nth_error [u] k = Some v -> k = 0 /\ v = u.
Proof. destruct k as [|[|k]]; [intros [= ->]; auto|discriminate|discriminate]. Qed.
Theorem shape_step n n' u u' t t' sr sr' : Pstep (P n [u] t sr) (P n' [u'] t' sr') -> Shape t u -> Shape t' u'.
Proof.
  intros S (C & Q). remember (P n [u] t sr) as s eqn:E. remember (P n' [u'] t' sr') as s' eqn:E'.
  destruct S; injection E; clear E; intros; subst; try (match goal with H : nth_error [u] ?k = Some ?v |- _ => apply one_at in H as (-> & ->) end; cbn [setn] in E'); try discriminate E'; try (injection E'; clear E'; intros; subst);
    try (split; [|exact (placed_same _ _ eq_refl Q)]).
  - (* PSide *) exact C.
  - (* POwn *) exact C.
  - (* PStart *) eapply conn_off; [exact C|discriminate|discriminate].
  - (* PReuse *) destruct C as (l & a & p & A & _ & A2). assert (W : u_wire u = whole_of (u_att u)) by (apply (sent_all _ _ _ _ A); apply A2; [discriminate|assumption]).
    split; [exact (conn_ask u (Tx no x 0 (THead 0 true)) 0 W eq_refl eq_refl)|exact (placed_ask _ _ _ Q W)].
  - (* PWrite *) destruct C as (l & a & q & (A1 & A2 & A3) & B1 & _). destruct (B1 _ eq_refl H) as (-> & Z1 & Z2). cbn [t_put t_no t_text] in *. rewrite Z2 in *. match goal with X : starts _ _ |- _ => destruct (firstn_more p y x X A2) as (F1 & F2) end.
    exists l, a, (p + length y). split; [|split; [intros y0 [= <-] _; auto|intros X; destruct X; exact H]]. split; [exact A1|]. rewrite Z2. split; [exact F2|]. cbn [u_wire]. rewrite F1, A3, app_assoc. reflexivity.
  - (* PRecv *) match goal with |- ConnOk ?t _ _ => destruct t as [x|]; [|discriminate H] end. eapply conn_same; [exact C|repeat split|exact H|exact H|reflexivity|reflexivity].
  - (* PHint *) eapply conn_same; [exact C|repeat split|reflexivity|reflexivity|reflexivity|reflexivity].
  - (* PHead *) clearbody f. eapply conn_same; [exact C|repeat split|reflexivity|cbn; destruct (over f); reflexivity|reflexivity|reflexivity].
  - (* PData *) eapply conn_same; [exact C|repeat split|reflexivity|cbn; destruct (over f'); reflexivity|reflexivity|reflexivity].
  - (* PEof *) destruct (conn_shut _ None _ _ C (fun X => ltac:(discriminate X))) as (l & a & q & X). exists l, a, q. exact X.
  - (* PCut *) apply (conn_shut _ _ _ _ C). discriminate.
  - (* PKeep *) destruct C as (l & a & q & X & Y & _). exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ _. destruct (Y _ eq_refl eq_refl) as (-> & _ & ->). reflexivity.
  - (* PLeave *) destruct C as (l & a & q & X & Y & _). exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ _. destruct (Y _ eq_refl eq_refl) as (-> & _ & ->). reflexivity.
  - (* PClose *) apply (conn_shut _ _ _ _ C). discriminate.
  - (* PIdle *) exact (conn_shut _ _ _ _ C H).
  - (* PRetry *) apply (conn_shut _ _ _ _ C). discriminate.
  - (* PFail *) apply (conn_shut _ _ _ _ C). discriminate.
  - (* PNone *) eapply conn_off; [exact C|discriminate|discriminate].
  - (* PAbort *) destruct C as (l & a & q & X & _ & Z). exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ Op. apply Z; [|exact Op]. intros W. match goal with Y : forall k, _ -> exists u, _ |- _ => destruct (Y _ W) as (w & W1 & W2) end. injection W1 as <-. congruence.
  - (* PDrop *) destruct C as (l & a & q & X & Y & _). exists l, a, q. split; [exact X|]. split; [exact Y|contradiction].
Qed.
End PROXY.
