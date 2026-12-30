(** * DELTA07: what nginx as a proxy tells of its connections

    [px_says]: the client connection is [Down], with the facts of [NgxFacts];
    the server connections are [Up k], in the order in which they were made.
    On each, requests and responses are counted from 0.

    - [px_grows]: along a step the facts only grow;
    - [px_text]: what was written to the client, or waits, is the texts of
      the responses in order;
    - [px_wire]: what was written on a server connection is requests in
      order, each whole but perhaps the last;
    - [px_request]: each of these was made from a request of the client that
      was read whole, and is the text that the writer gives for it;
    - [px_paired]: a response to the client for its request [q], made from a
      response that nginx read for its request [u]: then [u] was made from
      [q].  This is nginx's own pairing.  That the server meant that response
      for [u] is not said.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition uq (k m : nat) : msg := Msg (Up k) Outof m.
Definition us (k m : nat) : msg := Msg (Up k) Into m.
Inductive up_says (cs : list uconn) : fact -> Prop :=
| UqBegins k u m a : nth_error cs k = Some u -> nth_error (u_att u) m = Some a -> up_says cs (Begins (uq k m) (a_beg a))
| UqEnds k u m a : nth_error cs k = Some u -> nth_error (u_att u) m = Some a -> a_beg a + length (a_text a) <= length (u_wire u) -> up_says cs (Ends (uq k m) (a_beg a + length (a_text a)))
| UqFrom k u m a : nth_error cs k = Some u -> nth_error (u_att u) m = Some a -> up_says cs (MadeFrom (uq k m) (rq (a_no a)))
| UqNext k u m a : nth_error cs k = Some u -> nth_error (u_att u) (S m) = Some a -> up_says cs (GoesOn (Up k) m)
| UsBegins k u m r : nth_error cs k = Some u -> nth_error (u_rd u) m = Some r -> up_says cs (Begins (us k m) (r_beg r))
| UsEnds k u m r e : nth_error cs k = Some u -> nth_error (u_rd u) m = Some r -> r_end r = Some e -> up_says cs (Ends (us k m) e)
| UsKind k u m r : nth_error cs k = Some u -> nth_error (u_rd u) m = Some r -> up_says cs (IsKind (us k m) (if r_fin r then Final else Interim))
| UsFor k u m r : nth_error cs k = Some u -> nth_error (u_rd u) m = Some r -> up_says cs (Answers (us k m) (uq k (r_for r)))
| UpIn k u n : nth_error cs k = Some u -> n <= length (u_got u) -> up_says cs (Passed (Up k) Into n)
| UpOut k u n : nth_error cs k = Some u -> n <= length (u_wire u) -> up_says cs (Passed (Up k) Outof n)
| UpShut k u : nth_error cs k = Some u -> u_open u = false -> up_says cs (Shut (Up k)).
Inductive px_says (K0 : list Z) (s : pst) : fact -> Prop :=
| PxDown f : ngx_says K0 (p_n s) f -> px_says K0 s f
| PxUp f : up_says (p_cs s) f -> px_says K0 s f
| PxFrom i k m : In (i, Some (k, m)) (p_src s) -> px_says K0 s (MadeFrom (rs i) (us k m))
| PxOwn i : In (i, None) (p_src s) -> px_says K0 s (OwnMade (rs i)).

(** ** Lists with a changed place *)
Lemma setn_len {T : Type} k (x : T) l : length (setn k x l) = length l. Proof. revert k. induction l as [|y l IH]; intros [|k]; cbn; auto. Qed.
Lemma setn_at {T : Type} k (x y : T) l : nth_error l k = Some y -> nth_error (setn k x l) k = Some x. Proof. revert k. induction l as [|z l IH]; intros [|k] E; try discriminate E; cbn in *; auto. Qed.
Lemma setn_off {T : Type} k (x : T) l j : j <> k -> nth_error (setn k x l) j = nth_error l j. Proof. revert k j. induction l as [|z l IH]; intros [|k] [|j] N; cbn; auto; congruence. Qed.
Lemma setn_find {T : Type} k (x y : T) l j z : nth_error l k = Some y -> nth_error (setn k x l) j = Some z -> (j = k /\ z = x) \/ (j <> k /\ nth_error l j = Some z).
Proof. intros E F. destruct (Nat.eq_dec j k) as [->|N]; [rewrite (setn_at _ _ _ _ E) in F; left; split; congruence|rewrite setn_off in F by exact N; auto]. Qed.
Lemma last_split {T : Type} (l : list T) : l = [] \/ exists a x, l = a ++ [x]. Proof. induction l as [|x l _] using rev_ind; [auto|right; eauto]. Qed.

(** ** A server connection only goes on *)
Definition RdOn (r r' : rd) : Prop := r_beg r' = r_beg r /\ r_fin r' = r_fin r /\ r_for r' = r_for r /\ forall e, r_end r = Some e -> r_end r' = Some e.
Record UOn (u u' : uconn) : Prop := mkUOn {
  uo_got : More (u_got u) (u_got u'); uo_wire : More (u_wire u) (u_wire u'); uo_att : More (u_att u) (u_att u'); uo_open : u_open u = false -> u_open u' = false;
  uo_rd : forall m r, nth_error (u_rd u) m = Some r -> exists r', nth_error (u_rd u') m = Some r' /\ RdOn r r' }.
Definition COn (cs cs' : list uconn) : Prop := forall k u, nth_error cs k = Some u -> exists u', nth_error cs' k = Some u' /\ UOn u u'.
Lemma more_nil {T : Type} (l : list T) : More l (l ++ []). Proof. exists []. reflexivity. Qed.
Local Hint Resolve more_refl more_app more_nil : core.
Lemma rdon_refl r : RdOn r r. Proof. repeat split; auto. Qed.
Lemma rds_same (l l' : list rd) : More l l' -> forall m r, nth_error l m = Some r -> exists r', nth_error l' m = Some r' /\ RdOn r r'.
Proof. intros M m r E. exists r. split; [exact (more_nth _ _ _ _ M E)|apply rdon_refl]. Qed.
Lemma uon_refl u : UOn u u. Proof. split; auto. apply rds_same. auto. Qed.
Lemma con_refl cs : COn cs cs. Proof. intros k u E. exists u. split; [exact E|apply uon_refl]. Qed.
Lemma con_app cs v : COn cs (cs ++ [v]). Proof. intros k u E. exists u. split; [exact (more_nth _ _ _ _ (more_app _ _) E)|apply uon_refl]. Qed.
Lemma con_set cs k u u' : nth_error cs k = Some u -> UOn u u' -> COn cs (setn k u' cs).
Proof. intros E O j v F. destruct (Nat.eq_dec j k) as [->|N]; [exists u'; split; [exact (setn_at _ _ _ _ E)|congruence]|]. exists v. rewrite setn_off by exact N. split; [exact F|apply uon_refl]. Qed.
Lemma fin_snoc l r e : fin_at (l ++ [r]) e = l ++ [Rd (r_beg r) (match r_end r with None => Some e | b => b end) (r_fin r) (r_for r)].
Proof. unfold fin_at. rewrite removelast_last, rev_app_distr. reflexivity. Qed.
Lemma fin_on l e : forall m r, nth_error l m = Some r -> exists r', nth_error (fin_at l e) m = Some r' /\ RdOn r r'.
Proof.
  intros m r E. destruct (last_split l) as [->|(a & x & ->)]; [destruct m; discriminate E|]. rewrite fin_snoc. destruct (Nat.lt_ge_cases m (length a)) as [L|L].
  - rewrite nth_error_app1 in E |- * by exact L. exists r. split; [exact E|apply rdon_refl].
  - rewrite nth_error_app2 in E |- * by exact L. destruct (m - length a) as [|z]; [|destruct z; discriminate E]. injection E as <-. eexists. split; [reflexivity|]. repeat split. cbn. intros b ->. reflexivity.
Qed.

(** A 204 with a Content-Length: nginx takes no body for it, and writes the
    field to the client all the same (docs/delta-i.md, NP7). *)
Lemma length_in_204 ver n cl : down_code false 204 ver (Deci (Some n) false cl) = (Plain, [(n_length, zoct (PR.dec n))], false) /\ up_frame false 204 (Deci (Some n) false cl) = FLen 0.
Proof. split; reflexivity. Qed.

(** ** The client side goes on *)
Lemma piece_onward x u s s' : piece x u s s' -> Onward s s'.
Proof.
  intros S. destruct S as [s lf b kp bg at0 tb nx out g w t k ls E F n y H]. split; [unfold begun|..]; cbn [s_cur s_lives s_got s_wire s_octs s_resp o_left o_beg o_tb]; auto.
  intros m e Q. destruct (Nat.lt_ge_cases m (length E)) as [L|L].
  - rewrite nth_error_app1 in Q by exact L. split; [rewrite !firstn_app; replace (m - length E) with 0 by lia; reflexivity|]. exists e. rewrite nth_error_app1 by exact L. auto.
  - rewrite nth_error_app2 in Q by exact L. destruct (m - length E) as [|z] eqn:D; [|destruct z; discriminate Q]. injection Q as <-. assert (m = length E) as -> by lia.
    split; [rewrite !firstn_app, D; reflexivity|]. eexists. rewrite nth_error_app2, D by lia. split; [reflexivity|]. repeat split. discriminate.
Qed.
Lemma onward_refl s : Onward s s. Proof. split; auto. apply resp_more. auto. Qed.
Theorem piece_text x u s s' : piece x u s s' -> Text s -> Text s'.
Proof.
  intros S (T & W). destruct S. unfold Text, waits in *. cbn [s_cur s_out s_wire s_resp o_rest o_sent] in *. split; [|discriminate].
  rewrite texts_app in *. unfold texts at 2. unfold texts at 2 in T. cbn in *. rewrite !app_nil_r in *. rewrite app_assoc, T, <- !app_assoc. reflexivity.
Qed.

(** ** What the client side of a transaction is *)
(** The object that is with the handler is the last request that was read. *)
Definition Held (n : st) : Prop := forall o, s_cur n = Some o -> (o_hand o = false -> o_left o = true) /\
  (o_hand o = true -> o_left o = false -> exists ls l, s_lives n = ls ++ [l] /\ l_end l = o_c o /\ o_at o = Some (l_at l)).
Lemma held_side cd n n' : side cd n n' -> Held n -> Held n'.
Proof.
  intros S H. destruct S; try exact H; intros o0 [= <-]; try (specialize (H _ eq_refl)); cbn [o_hand o_left o_c o_at s_lives] in *; try (split; intros; congruence); try exact H.
  - split; [exact (proj1 H)|discriminate].
  - destruct H as (H & _). split; intros; [congruence|]. rewrite (H eq_refl) in *. discriminate.
  - split; intros; [discriminate|]. do 2 eexists. split; [reflexivity|]. split; reflexivity.
Qed.
Lemma held_answer h b u n n' : answer h b u n n' -> Held n -> Held n'.
Proof. intros S H. destruct S. intros o0 [= <-]. exact (H _ eq_refl). Qed.
Lemma held_piece x u n n' : piece x u n n' -> Held n -> Held n'.
Proof. intros S H. destruct S. intros o0 [= <-]. exact (H _ eq_refl). Qed.
(** Nothing of a response yet, for request [no]. *)
Definition Awaits (n : st) (no : nat) : Prop := exists o, s_cur n = Some o /\ o_left o = false /\ o_sent o = false /\ o_hand o = true /\ now n = no.
Lemma awaits_side cd n n' no : side cd n n' -> Awaits n no -> Awaits n' no.
Proof.
  intros S (o1 & E & L & Se & Ha & N). unfold Awaits, now in *. destruct S; cbn [s_cur s_lives] in *; try discriminate E; first [injection E as <-|subst cur]; cbn [o_left o_sent o_hand] in *; try congruence; eexists; repeat split; try eassumption; try reflexivity.
Qed.
Lemma answer_no h b u n n' : answer h b u n n' -> exists e, s_resp n' = s_resp n ++ [e] /\ e_no e = now n.
Proof. intros S. destruct S. eexists. split; reflexivity. Qed.

Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Prun := (prun cd host).
Lemma own_onward n n' : own n n' -> Onward n n'. Proof. intros (h & b & m & r & A & _). exact (answer_onward _ _ _ _ _ A). Qed.
Lemma pstep_onward s s' : Pstep s s' -> Onward (p_n s) (p_n s') /\ COn (p_cs s) (p_cs s') /\ More (p_src s) (p_src s').
Proof.
  intros S. destruct S; cbn [p_n p_cs p_src]; (split; [|split; [|auto]]); auto using onward_refl, con_refl, con_app, own_onward;
    try (eapply side_onward; eassumption); try (eapply answer_onward; eassumption); try (eapply piece_onward; eassumption);
    try (eapply con_set; [eassumption|split; cbn [u_got u_wire u_att u_open u_rd asks closed reads emptied]; auto; try congruence; try (first [apply fin_on|destruct (over f'); [apply fin_on|apply rds_same; auto]|apply rds_same; auto])]).
  - destruct (over f'); [eapply piece_onward; eassumption|]. destruct H1 as [(_ & ->)|(_ & X)]; [apply onward_refl|eapply piece_onward; exact X].
Qed.
Theorem px_grows : Grows Pstep (px_says (cd_mem cd)).
Proof.
  intros s s' f S X. destruct (pstep_onward _ _ S) as (O & C & M). destruct X as [f X|f X|i k m I|i I].
  - apply PxDown. exact (onward_grows _ _ _ _ O X).
  - apply PxUp. destruct X as [k u m a E Q|k u m a E Q L|k u m a E Q|k u m a E Q|k u m a E Q|k u m r e E Q L|k u m r E Q|k u m r E Q|k u n E L|k u n E L|k u E L]; destruct (C _ _ E) as (u' & E' & [G W A OP R]);
      try (destruct (R _ _ Q) as (r' & Q' & B1 & B2 & B3 & B4)).
    + exact (UqBegins _ _ _ _ _ E' (more_nth _ _ _ _ A Q)).
    + refine (UqEnds _ _ _ _ _ E' (more_nth _ _ _ _ A Q) _). apply more_len in W. lia.
    + exact (UqFrom _ _ _ _ _ E' (more_nth _ _ _ _ A Q)).
    + exact (UqNext _ _ _ _ _ E' (more_nth _ _ _ _ A Q)).
    + rewrite <- B1. exact (UsBegins _ _ _ _ _ E' Q').
    + exact (UsEnds _ _ _ _ _ _ E' Q' (B4 _ L)).
    + rewrite <- B2. exact (UsKind _ _ _ _ _ E' Q').
    + rewrite <- B3. exact (UsFor _ _ _ _ _ E' Q').
    + refine (UpIn _ _ _ _ E' _). apply more_len in G. lia.
    + refine (UpOut _ _ _ _ E' _). apply more_len in W. lia.
    + exact (UpShut _ _ _ E' (OP L)).
  - exact (PxFrom _ _ _ _ _ (more_in _ _ _ M I)).
  - exact (PxOwn _ _ _ (more_in _ _ _ M I)).
Qed.

Theorem px_text s : Prun s -> texts (s_resp (p_n s)) = s_wire (p_n s) ++ waits (p_n s).
Proof.
  intros R. enough (Text (p_n s)) by apply H. induction R as [|s s' _ IH S]; [exact text0|]. destruct S; cbn [p_n] in *; try exact IH.
  all: try match goal with X : own _ _ |- _ => destruct X as (? & ? & ? & ? & X & _) end.
  all: try (first [eapply side_text; eassumption|eapply answer_text; eassumption|eapply piece_text; eassumption]).
  destruct (over f'); [eapply piece_text; eassumption|]. destruct H1 as [(_ & ->)|(_ & X)]; [exact IH|eapply piece_text; eassumption].
Qed.

(** ** The invariant *)
Definition whole_of (l : list att) : bytes := concat (map a_text l).
(** The last request [a] of a connection, with [p] octets of it written. *)
Definition Sent (u : uconn) (l : list att) (a : att) (p : nat) : Prop := u_att u = l ++ [a] /\ p <= length (a_text a) /\ u_wire u = whole_of l ++ firstn p (a_text a).
Definition ConnOk (t : option tx) (k : nat) (u : uconn) : Prop := exists l a p, Sent u l a p /\
  (forall x, t = Some x -> tx_on t = Some k -> p = t_put x /\ a_no a = t_no x /\ a_text a = t_text x) /\ (tx_on t <> Some k -> u_open u = true -> p = length (a_text a)).
(** Request [no] of the client was read whole, and [x] is what the writer makes of it. *)
Definition Asked (n : st) (no : nat) (x : bytes) : Prop := exists l o, nth_error (s_lives n) no = Some l /\ o_c o = l_end l /\ o_at o = Some (l_at l) /\ up_text host o x.
Definition AttOk (n : st) (u : uconn) : Prop := forall m a, nth_error (u_att u) m = Some a -> Asked n (a_no a) (a_text a) /\ a_beg a = length (whole_of (firstn m (u_att u))).
Record Inv (s : pst) : Prop := mkInv {
  iv_held : Held (p_n s);
  iv_conn : forall k u, nth_error (p_cs s) k = Some u -> ConnOk (p_tx s) k u /\ AttOk (p_n s) u;
  iv_tx : forall x, p_tx s = Some x -> Asked (p_n s) (t_no x) (t_text x) /\ (t_ph x = TWait -> t_put x = 0) /\ (forall k, tx_on (p_tx s) = Some k -> exists u, nth_error (p_cs s) k = Some u) /\
    match t_ph x with TWait | THead _ _ => Awaits (p_n s) (t_no x) | _ => True end;
  iv_src : forall i k m, In (i, Some (k, m)) (p_src s) -> exists e u r a, nth_error (s_resp (p_n s)) i = Some e /\ nth_error (p_cs s) k = Some u /\ nth_error (u_rd u) m = Some r /\ nth_error (u_att u) (r_for r) = Some a /\ a_no a = e_no e }.
Lemma asked_more n n' no x : More (s_lives n) (s_lives n') -> Asked n no x -> Asked n' no x.
Proof. intros M (l & o & E & X). exists l, o. split; [exact (more_nth _ _ _ _ M E)|exact X]. Qed.
Lemma attok_more n n' u : More (s_lives n) (s_lives n') -> AttOk n u -> AttOk n' u.
Proof. intros M A m a E. destruct (A m a E) as (B & C). split; [exact (asked_more _ _ _ _ M B)|exact C]. Qed.
Lemma src_more s s' i k m : Onward (p_n s) (p_n s') -> COn (p_cs s) (p_cs s') -> 
  (exists e u r a, nth_error (s_resp (p_n s)) i = Some e /\ nth_error (p_cs s) k = Some u /\ nth_error (u_rd u) m = Some r /\ nth_error (u_att u) (r_for r) = Some a /\ a_no a = e_no e) ->
  exists e u r a, nth_error (s_resp (p_n s')) i = Some e /\ nth_error (p_cs s') k = Some u /\ nth_error (u_rd u) m = Some r /\ nth_error (u_att u) (r_for r) = Some a /\ a_no a = e_no e.
Proof.
  intros O C (e & u & r & a & E1 & E2 & E3 & E4 & E5). destruct (on_resp _ _ O _ _ E1) as (_ & e' & F1 & Q & _). destruct (C _ _ E2) as (u' & F2 & U). destruct (uo_rd _ _ U _ _ E3) as (r' & F3 & _ & _ & RF & _).
  exists e', u', r', a. rewrite RF. repeat split; auto; [exact (more_nth _ _ _ _ (uo_att _ _ U) E4)|congruence].
Qed.
Definition same_tx (x x' : tx) : Prop := t_put x' = t_put x /\ t_no x' = t_no x /\ t_text x' = t_text x.
Lemma conn_off t t' k u : ConnOk t k u -> tx_on t <> Some k -> tx_on t' <> Some k -> ConnOk t' k u.
Proof. intros (l & a & p & A & _ & C) N N'. exists l, a, p. split; [exact A|]. split; [intros; contradiction|]. intros _. exact (C N). Qed.
Lemma conn_same x x' k u u' : ConnOk (Some x) k u -> same_tx x x' -> tx_on (Some x) = Some k -> tx_on (Some x') = Some k -> u_att u' = u_att u -> u_wire u' = u_wire u -> ConnOk (Some x') k u'.
Proof.
  intros (l & a & p & (A1 & A2 & A3) & B & _) (S1 & S2 & S3) T T' E1 E2. exists l, a, p. split; [unfold Sent; rewrite E1, E2; auto|]. split; [|contradiction].
  intros y [= <-] _. rewrite S1, S2, S3. exact (B _ eq_refl T).
Qed.
Lemma conn_shut t t' k u : ConnOk t k u -> tx_on t' <> Some k -> ConnOk t' k (closed u).
Proof. intros (l & a & p & A & _) N. exists l, a, p. split; [exact A|]. split; [intros; contradiction|discriminate]. Qed.
Lemma conns_set t t' n n' cs k u u' : (forall j v, nth_error cs j = Some v -> ConnOk t j v /\ AttOk n v) -> More (s_lives n) (s_lives n') -> nth_error cs k = Some u -> (forall j, j <> k -> tx_on t <> Some j /\ tx_on t' <> Some j) ->
  (ConnOk t k u -> AttOk n' u -> ConnOk t' k u' /\ AttOk n' u') -> forall j v, nth_error (setn k u' cs) j = Some v -> ConnOk t' j v /\ AttOk n' v.
Proof.
  intros C M E N H j v F. destruct (setn_find _ _ _ _ _ _ E F) as [(-> & ->)|(Q & G)].
  - destruct (C _ _ E) as (A & B). exact (H A (attok_more _ _ _ M B)).
  - destruct (C _ _ G) as (A & B). destruct (N j Q). split; [eapply conn_off; eassumption|exact (attok_more _ _ _ M B)].
Qed.
Lemma attok_same n u u' : u_att u' = u_att u -> AttOk n u -> AttOk n u'.
Proof. intros E A. unfold AttOk. rewrite E. exact A. Qed.
Lemma whole_app a b : whole_of (a ++ b) = whole_of a ++ whole_of b. Proof. unfold whole_of. rewrite map_app. apply concat_app. Qed.
Lemma attok_ask n u no x : AttOk n u -> Asked n no x -> u_wire u = whole_of (u_att u) -> AttOk n (asks u no x).
Proof.
  intros A Q W m a E. cbn [asks u_att] in *. destruct (Nat.lt_ge_cases m (length (u_att u))) as [L|L].
  - rewrite nth_error_app1 in E by exact L. destruct (A _ _ E) as (B & C). split; [exact B|]. rewrite C, firstn_app. replace (m - length (u_att u)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
  - rewrite nth_error_app2 in E by exact L. destruct (m - length (u_att u)) as [|z] eqn:D; [|destruct z; discriminate E]. injection E as <-. cbn [a_no a_text a_beg]. split; [exact Q|].
    assert (m = length (u_att u)) as -> by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r, W. reflexivity.
Qed.
Lemma conn_ask u x k : u_wire u = whole_of (u_att u) -> tx_on (Some x) = Some k -> t_put x = 0 -> ConnOk (Some x) k (asks u (t_no x) (t_text x)).
Proof.
  intros W T Z. exists (u_att u), (Att (t_no x) (length (u_wire u)) (t_text x)), 0. split; [split; [reflexivity|]; split; [cbn; lia|]; cbn; rewrite app_nil_r; exact W|]. split; [|contradiction]. intros y [= <-] _. auto.
Qed.
Lemma sent_all u l a p : Sent u l a p -> p = length (a_text a) -> u_wire u = whole_of (u_att u).
Proof. intros (A & _ & W) ->. rewrite A, whole_app, W, firstn_all. unfold whole_of at 3. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma firstn_more {T : Type} p (y l : list T) : (exists z, skipn p l = y ++ z) -> p <= length l -> firstn (p + length y) l = firstn p l ++ y /\ p + length y <= length l.
Proof.
  intros (z & E) L. pose proof (firstn_skipn p l) as Q. rewrite E in Q. assert (Lp : length (firstn p l) = p) by (rewrite length_firstn; lia). split.
  - rewrite <- Q at 1. rewrite <- Lp at 1. rewrite firstn_app_2, firstn_app, firstn_all, Nat.sub_diag. cbn. rewrite app_nil_r. reflexivity.
  - rewrite <- Q, !length_app, Lp. lia.
Qed.
Lemma on_only x k : tx_on (Some x) = Some k -> forall j, j <> k -> tx_on (Some x) <> Some j. Proof. intros -> j N [= E]. congruence. Qed.
Lemma lives_of n n' : Onward n n' -> More (s_lives n) (s_lives n'). Proof. apply on_lives. Qed.
Lemma tx_on_set cs k (u u' : uconn) (t : option tx) : (forall j, tx_on t = Some j -> exists v, nth_error cs j = Some v) -> nth_error cs k = Some u -> forall j, tx_on t = Some j -> exists v, nth_error (setn k u' cs) j = Some v.
Proof. intros A E j T. destruct (Nat.eq_dec j k) as [->|N]; [exists u'; exact (setn_at _ _ _ _ E)|rewrite setn_off by exact N; exact (A j T)]. Qed.
Local Ltac off := let j := fresh in let N := fresh in intros j N; cbn; split; congruence.
Lemma inv_step s s' : Pstep s s' -> Inv s -> Inv s'.
Proof.
  intros S I. destruct (pstep_onward _ _ S) as (O & C & _). pose proof (lives_of _ _ O) as M. destruct I as [H U T R].
  assert (H' : Held (p_n s')).
  { destruct S; cbn [p_n] in *; try exact H; try match goal with X : own _ _ |- _ => destruct X as (? & ? & ? & ? & X & _) end; try (eapply held_side; eassumption); try (eapply held_answer; eassumption); try (eapply held_piece; eassumption).
    destruct (over f'); [eapply held_piece; eassumption|]. destruct H2 as [(_ & ->)|(_ & X)]; [exact H|eapply held_piece; eassumption]. }
  assert (R' : forall i k m, In (i, Some (k, m)) (p_src s) -> exists e u r a, nth_error (s_resp (p_n s')) i = Some e /\ nth_error (p_cs s') k = Some u /\ nth_error (u_rd u) m = Some r /\ nth_error (u_att u) (r_for r) = Some a /\ a_no a = e_no e)
    by (intros i k m Q; exact (src_more _ _ _ _ _ O C (R _ _ _ Q))).
  assert (U' : forall j v, nth_error (p_cs s) j = Some v -> ConnOk (p_tx s) j v /\ AttOk (p_n s') v) by (intros j v Q; destruct (U _ _ Q) as (A & B); split; [exact A|exact (attok_more _ _ _ M B)]).
  destruct S; cbn [p_n p_cs p_tx p_src] in *; (split; cbn [p_n p_cs p_tx p_src]; [exact H'| | |try exact R'; try (intros i0 k0 m0 I0; apply in_app_or in I0 as [I0|[I0|[]]]; [exact (R' _ _ _ I0)|try discriminate I0])]); try exact U'; try (intros x0 E0; discriminate E0).
  - (* the client side *) intros x E. destruct (T _ E) as (Q1 & Q2 & Q3 & Q4). split; [exact (asked_more _ _ _ _ M Q1)|]. split; [exact Q2|]. split; [exact Q3|]. destruct (t_ph x); auto; eapply awaits_side; eassumption.
  - (* the request is made *) intros k u E. destruct (U _ _ E) as (A & B). split; [eapply conn_off; [exact A|discriminate|discriminate]|exact B].
  - intros y [= <-]. cbn [t_no t_text t_put t_ph]. assert (N : s_lives n <> [] -> now n = pred (length (s_lives n))) by (intros _; unfold now; rewrite H1, H3; reflexivity).
    destruct (H _ H1) as (_ & X). destruct (X H2 H3) as (ls & l & X1 & X2 & X3). split; [|split; [reflexivity|split; [discriminate|]]].
    + exists l, o. rewrite N, X1, length_app, Nat.add_comm by (rewrite X1; destruct ls; discriminate). cbn [pred Nat.add length]. rewrite nth_error_app2, Nat.sub_diag by lia. auto.
    + exists o. auto.
  - (* a new connection *) destruct (T _ eq_refl) as (Q1 & Q2 & _ & Q4). cbn in Q1, Q2, Q4. intros k u E. destruct (Nat.lt_ge_cases k (length cs)) as [L|L].
    + rewrite nth_error_app1 in E by exact L. destruct (U _ _ E) as (A & B). split; [eapply conn_off; [exact A|discriminate|cbn; intros [= Z]; lia]|exact B].
    + rewrite nth_error_app2 in E by exact L. destruct (k - length cs) as [|z] eqn:D; [|destruct z; discriminate E]. injection E as <-. assert (k = length cs) as -> by lia.
      split; [exact (conn_ask uc0 (Tx no x 0 (THead (length cs) false)) (length cs) eq_refl eq_refl eq_refl)|]. apply attok_ask; [intros m a E; destruct m; discriminate E|exact Q1|reflexivity].
  - intros y [= <-]. destruct (T _ eq_refl) as (Q1 & Q2 & _ & Q4). cbn in *. split; [exact Q1|]. split; [discriminate|]. split; [|exact Q4]. intros k [= <-]. exists (asks uc0 no x). rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - (* one from the cache *) destruct (T _ eq_refl) as (Q1 & _ & _ & _). cbn in Q1. refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros (l & a & p & A & _ & A2) B.
    assert (W : u_wire u = whole_of (u_att u)) by (apply (sent_all _ _ _ _ A); apply A2; [discriminate|assumption]). split; [exact (conn_ask u (Tx no x 0 (THead k true)) k W eq_refl eq_refl)|exact (attok_ask _ _ _ _ B Q1 W)].
  - intros y [= <-]. destruct (T _ eq_refl) as (Q1 & Q2 & Q3 & Q4). cbn in Q1, Q2, Q4. split; [exact Q1|]. split; [discriminate|]. split; [|exact Q4]. intros j [= <-]. eexists. exact (setn_at _ _ _ _ H0).
  - (* written *) refine (conns_set _ _ _ _ _ _ _ _ U M H1 _ _); [intros j N; cbn in H0 |- *; destruct ph; split; congruence|]. intros (l & a & q & (A1 & A2 & A3) & B1 & _) B. split; [|exact (attok_same _ _ _ eq_refl B)].
    destruct (B1 _ eq_refl H0) as (-> & Z1 & Z2). cbn [t_put t_no t_text] in *. rewrite Z2 in *. destruct (firstn_more p y x H4 A2) as (F1 & F2).
    exists l, a, (p + length y). split; [|split; [intros y0 [= <-] _; auto|intros X; destruct X; exact H0]]. split; [exact A1|]. rewrite Z2. split; [exact F2|]. cbn [u_wire]. rewrite F1, A3, app_assoc. reflexivity.
  - intros y0 [= <-]. destruct (T _ eq_refl) as (Q1 & Q2 & Q3 & Q4). cbn [t_no t_text t_put t_ph] in *. split; [exact Q1|]. split; [intros ->; discriminate H0|]. split; [|exact Q4]. exact (tx_on_set _ _ _ _ _ Q3 H1).
  - (* read *) refine (conns_set _ _ _ _ _ _ _ _ U M H1 _ _); [intros j N; split; congruence|]. intros A B. split; [|exact (attok_same _ _ _ eq_refl B)]. destruct t as [x|]; [|discriminate H0]. eapply conn_same; [exact A|repeat split|exact H0|exact H0|reflexivity|reflexivity].
  - intros x E. destruct (T _ E) as (Q1 & Q2 & Q3 & Q4). split; [exact Q1|]. split; [exact Q2|]. split; [|exact Q4]. exact (tx_on_set _ _ _ _ _ Q3 H1).
  - (* 103 *) refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros A B. split; [|exact (attok_same _ _ _ eq_refl B)]. eapply conn_same; [exact A|repeat split|reflexivity|reflexivity|reflexivity|reflexivity].
  - intros y [= <-]. destruct (T _ eq_refl) as (Q1 & Q2 & Q3 & Q4). split; [exact Q1|]. split; [exact Q2|]. split; [|exact Q4]. exact (tx_on_set _ _ _ _ _ Q3 H0).
  - (* the head *) clearbody f. refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; destruct (over f); split; congruence|]. intros A B. split; [|exact (attok_same _ _ _ eq_refl B)].
    eapply conn_same; [exact A|repeat split|reflexivity|cbn; destruct (over f); reflexivity|reflexivity|reflexivity].
  - clearbody f. intros y [= <-]. destruct (T _ eq_refl) as (Q1 & Q2 & Q3 & Q4). cbn [t_no t_text t_put t_ph] in *. split; [exact (asked_more _ _ _ _ M Q1)|]. split; [destruct (over f); intros X; discriminate X|]. split; [|destruct (over f); exact Logic.I].
    intros j E. exists (if j =? k then reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))]) else u).
    assert (j = k) as -> by (cbn in E; destruct (over f); congruence). rewrite Nat.eqb_refl. exact (setn_at _ _ _ _ H0).
  - (* where it is from *) injection I0 as <- <- <-. clearbody f. destruct (answer_no _ _ _ _ _ H11) as (e & E1 & E2). destruct (T _ eq_refl) as (_ & _ & _ & Q4). destruct (U _ _ H0) as ((l0 & a & q & (A1 & _) & B1 & _) & _).
    destruct (B1 _ eq_refl eq_refl) as (_ & Z1 & _). cbn [t_no t_ph] in *. destruct Q4 as (o1 & _ & _ & _ & _ & Nw). exists e. do 2 eexists. exists a.
    split; [rewrite E1, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [exact (setn_at _ _ _ _ H0)|]. split; [cbn [reads u_rd]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|].
    split; [|congruence]. cbn [reads u_att r_for]. rewrite A1, length_app, Nat.add_comm. cbn [length pred Nat.add]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - (* the body *) refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; destruct (over f'); split; congruence|]. intros A B. split; [|exact (attok_same _ _ _ eq_refl B)].
    eapply conn_same; [exact A|repeat split|reflexivity|cbn; destruct (over f'); reflexivity|reflexivity|reflexivity].
  - intros y0 [= <-]. destruct (T _ eq_refl) as (Q1 & Q2 & Q3 & Q4). cbn [t_no t_text t_put t_ph] in *. split; [exact (asked_more _ _ _ _ M Q1)|]. split; [destruct (over f'); intros X; discriminate X|]. split; [|destruct (over f'); exact Logic.I].
    intros j E. assert (j = k) as -> by (cbn in E; destruct (over f'); congruence). eexists. exact (setn_at _ _ _ _ H0).
  - (* the end *) refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros A B. split; [|exact (attok_same _ _ _ eq_refl B)]. destruct (conn_shut _ None _ _ A (fun X => ltac:(discriminate X))) as (l & a & q & X). exists l, a, q. exact X.
  - refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros A B. split; [apply (conn_shut _ _ _ _ A); discriminate|exact (attok_same _ _ _ eq_refl B)].
  - (* kept *) intros j v E. destruct (U _ _ E) as (A & B). split; [|exact B]. destruct (Nat.eq_dec j k) as [->|N]; [|eapply conn_off; [exact A|cbn; congruence|discriminate]].
    destruct A as (l & a & q & X & Y & _). exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ _. destruct (Y _ eq_refl eq_refl) as (-> & _ & ->). reflexivity.
  - (* kept, and what was left dropped *) refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros (l & a & q & X & Y & _) B. split; [|exact (attok_same _ _ _ eq_refl B)].
    exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ _. destruct (Y _ eq_refl eq_refl) as (-> & _ & ->). reflexivity.
  - refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros A B. split; [apply (conn_shut _ _ _ _ A); discriminate|exact (attok_same _ _ _ eq_refl B)].
  - (* an idle one is closed *) intros j v E. destruct (setn_find _ _ _ _ _ _ H1 E) as [(-> & ->)|(N & G)]; [|exact (U _ _ G)]. destruct (U _ _ H1) as (A & B). split; [exact (conn_shut _ _ _ _ A H0)|exact (attok_same _ _ _ eq_refl B)].
  - intros x E. destruct (T _ E) as (Q1 & Q2 & Q3 & Q4). split; [exact Q1|]. split; [exact Q2|]. split; [|exact Q4]. exact (tx_on_set _ _ _ _ _ Q3 H1).
  - (* again *) refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros A B. split; [apply (conn_shut _ _ _ _ A); discriminate|exact (attok_same _ _ _ eq_refl B)].
  - intros y [= <-]. destruct (T _ eq_refl) as (Q1 & Q2 & Q3 & Q4). split; [exact Q1|]. split; [reflexivity|]. split; [discriminate|exact Q4].
  - (* failed *) refine (conns_set _ _ _ _ _ _ _ _ U M H0 _ _); [intros j N; cbn; split; congruence|]. intros A B. split; [apply (conn_shut _ _ _ _ A); discriminate|exact (attok_same _ _ _ eq_refl B)].
  - intros j v E. destruct (U' _ _ E) as (A & B). split; [eapply conn_off; [exact A|discriminate|discriminate]|exact B].
  - (* the client is gone *) intros j v E. destruct (U _ _ E) as (A & B). split; [|exact B]. destruct A as (l & a & q & X & _ & Z). exists l, a, q. split; [exact X|]. split; [discriminate|]. intros _ Op. apply Z; [|exact Op]. intros Q. destruct (H1 _ Q) as (w & W1 & W2). congruence.
  - intros j v E. destruct (setn_find _ _ _ _ _ _ H2 E) as [(-> & ->)|(N & G)]; [|exact (U _ _ G)]. destruct (U _ _ H2) as ((l & a & q & X & Y & _) & B). split; [|exact (attok_same _ _ _ eq_refl B)]. exists l, a, q. split; [exact X|]. split; [exact Y|contradiction].
  - intros x E. destruct (T _ E) as (Q1 & Q2 & Q3 & Q4). split; [exact Q1|]. split; [exact Q2|]. split; [|exact Q4]. exact (tx_on_set _ _ _ _ _ Q3 H2).
Qed.
Theorem px_inv s : Prun s -> Inv s.
Proof. induction 1 as [|s s' _ IH S]; [|exact (inv_step _ _ S IH)]. split; cbn; try discriminate; try contradiction. intros [|k] u E; discriminate E. Qed.

(** ** What follows *)
(** The octets on a server connection: requests in order, each whole but
    perhaps the last, of which a front part was written; the last one is
    whole too if the connection is open and no transaction is on it. *)
Theorem px_wire s k u : Prun s -> nth_error (p_cs s) k = Some u -> exists l a p, u_att u = l ++ [a] /\ u_wire u = whole_of l ++ firstn p (a_text a) /\ p <= length (a_text a) /\
  (tx_on (p_tx s) <> Some k -> u_open u = true -> p = length (a_text a)).
Proof. intros R E. destruct (iv_conn _ (px_inv _ R) _ _ E) as ((l & a & p & (A & B & C) & _ & D) & _). exists l, a, p. auto. Qed.
Theorem px_request s k u m a : Prun s -> nth_error (p_cs s) k = Some u -> nth_error (u_att u) m = Some a -> Asked (p_n s) (a_no a) (a_text a) /\ a_beg a = length (whole_of (firstn m (u_att u))).
Proof. intros R E Q. exact (proj2 (iv_conn _ (px_inv _ R) _ _ E) _ _ Q). Qed.
Theorem px_paired s i k m q u : Prun s -> In (i, Some (k, m)) (p_src s) -> px_says (cd_mem cd) s (Answers (rs i) q) -> px_says (cd_mem cd) s (Answers (us k m) u) -> px_says (cd_mem cd) s (MadeFrom u q).
Proof.
  intros R I A B. destruct (iv_src _ (px_inv _ R) _ _ _ I) as (e & v & r & a & E1 & E2 & E3 & E4 & E5).
  assert (q = rq (a_no a)) as ->. { inversion A as [f X|f X| |]; subst; [|inversion X]. inversion X as [| | | | | | |m0 e0 Q0| | |]; subst. rewrite E1 in Q0. injection Q0 as <-. congruence. }
  assert (u = uq k (r_for r)) as ->. { inversion B as [f X|f X| |]; subst; [inversion X|]. inversion X as [| | | | | | |k0 v0 m0 r0 Q0 Q1| | |]; subst. rewrite E2 in Q0. injection Q0 as <-. rewrite E3 in Q1. injection Q1 as <-. reflexivity. }
  apply PxUp. exact (UqFrom _ _ _ _ _ E2 E4).
Qed.
End PROXY.
