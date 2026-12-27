(** * IV583, IV586: for which request the server made a response that is relayed

    [HapRelay] says which stream read a response.  Which request the server
    made it for is a fact about the server, and no step of HAProxy looks at
    it.  Here the server is an interface, [Served] (IV-O397a), over its own
    record [g]: the texts it wrote, each with the number of the message on
    this connection that it was made for:

    - [sd_one]: the texts made so far are for the first messages, one each,
      in their order; a message without one may remain;
    - [ar_in]: what has arrived at HAProxy begins the octets of these texts;
    - [ar_text]: each text is one final response, as [HapResp.hap_resp]
      reads it by itself, for the method that was forwarded.

    [Served] says nothing of streams, attachments or requests of the client,
    nor of where HAProxy divides the octets.

    - [reads1_app]: more octets behind a response do not change how it is
      read;
    - [read_places], the result: response number [m] that HAProxy read lies
      at the places of text number [m], and is that text's reading.  It uses
      [r_done]: without this rule it is false ([HapRelayRules]);
    - [relay_source]: so the response written for request [j], if it is
      relayed, is the text made for the message that was attached for [j];
    - [rest_closes]: with [r_rest], a server connection on which something
      unread is left when a stream goes is never used again.

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec HapHeaders HapChunked.
From FvHttp Require HapResp HapReq HapTrace.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From IVLife Require HapBackConn.
From IVLife Require Import HapSafe HapOrigin HapFwdRec HapFwdObs HapRelay.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** How a response is read does not depend on what follows *)
Lemma prun_app x : forall st v c w x1 z, HapResp.prun st x = HapResp.PDone v c w x1 -> HapResp.prun st (x ++ z) = HapResp.PDone v c w (x1 ++ z).
Proof.
  induction x as [|b x IH]; intros st v c w x1 z E; cbn [HapResp.prun app] in *; [discriminate E|].
  destruct (HapResp.pstep st b); [exact (IH _ _ _ _ _ _ E)|injection E as <- <- <- <-; reflexivity|discriminate E].
Qed.
Theorem reads1_app q11 m t rest r z : Reads1 q11 m t rest r -> Reads1 q11 m t (rest ++ z) r.
Proof.
  intros (E & (v & w & x & P) & L). split; [|split; [exists v, w, (x ++ z); rewrite app_assoc; exact (prun_app _ _ _ _ _ _ _ P)|exact L]].
  unfold HapResp.hap_resp in *. cbn [HapResp.hap_resp_go] in *. rewrite app_assoc, (prun_app _ _ _ _ _ _ z P). rewrite P in E.
  destruct (hap_headers false ix0r x) as [s fs x2| |] eqn:H; try discriminate E. rewrite (HapTrace.hap_headers_app _ _ _ _ _ _ z H).
  destruct (negb _); [discriminate E|]. apply Nat.ltb_ge in L. rewrite L in *. cbn [andb] in *.
  destruct (_ || _); [discriminate E|]. destruct (_ || _ || _); [injection E as <- <- <- <- <- <-; reflexivity|].
  destruct (ix_te s).
  - destruct (hap_chunked x2) as [b tr r'| |] eqn:Ck; try discriminate E. rewrite (HapTrace.hap_chunked_app _ _ _ _ z Ck). injection E as <- <- <- <- <- <-. reflexivity.
  - destruct (ix_clen s) as [n|]; [|discriminate E]. destruct (Nat.ltb_spec (length x2) (N.to_nat n)) as [Q|Q]; [discriminate E|]. injection E as <- <- <- <- <- <-.
    destruct (Nat.ltb_spec (length (x2 ++ z)) (N.to_nat n)) as [Q'|Q']; [rewrite length_app in Q'; lia|].
    rewrite firstn_app, skipn_app. replace (N.to_nat n - length x2) with 0 by lia. cbn [firstn skipn]. rewrite app_nil_r. reflexivity.
Qed.
Lemma reads1_q11 q q' m t rest r : Reads1 q m t rest r -> Reads1 q' m t rest r.
Proof.
  intros (E & (v & w & x & P) & L). split; [|split; [exists v, w, x; exact P|exact L]].
  unfold HapResp.hap_resp in *. cbn [HapResp.hap_resp_go] in *. rewrite P in *. destruct (hap_headers false ix0r x) as [s fs x2| |]; try discriminate E.
  apply Nat.ltb_ge in L. rewrite L in *. exact E.
Qed.
(** Two readings of the same octets are the same. *)
Lemma reads1_same q q' m t rest r t' rest' r' : Reads1 q m t rest r -> Reads1 q' m t' rest' r' -> t ++ rest = t' ++ rest' -> t = t' /\ rest = rest' /\ r = r'.
Proof.
  intros A B E. apply (reads1_q11 q' q) in B. destruct A as (A & _), B as (B & _). rewrite <- E, A in B. destruct r, r'. cbn in B. injection B as -> -> -> -> -> -> ->.
  split; [exact (app_inv_tail _ _ _ E)|auto].
Qed.

(** ** The server's interface (IV-O397a) *)
Record Arrives (s : yst) (us : list bytes) : Prop := mkArrives {
  ar_in : exists z, concat us = y_in s ++ z;
  ar_text : forall k u x, nth_error us k = Some u -> nth_error (b_log (x_back (y_x s))) k = Some x -> exists r, Reads1 true (meth_of (snd x)) u [] r }.

(** [g]: the texts with the number of the message each was made for. *)
Record Served (s : yst) (g : list (nat * bytes)) : Prop := mkServed {
  sd_one : map fst g = seq 0 (length g);
  sd_arrives : Arrives s (map snd g) }.
Lemma served_at s g m t : Served s g -> nth_error (map snd g) m = Some t -> nth_error g m = Some (m, t).
Proof.
  intros [O _] E. rewrite nth_error_map in E. destruct (nth_error g m) as [(k, t')|] eqn:G; [|discriminate E]. injection E as <-.
  assert (L : m < length g) by (apply nth_error_Some; congruence). pose proof (map_nth_error fst _ _ G) as F. rewrite O, nth_seq in F. apply Nat.ltb_lt in L. rewrite L in F. injection F as <-. reflexivity.
Qed.

Section RUN.
Variables (u : rules) (K : Type) (e : exec K).
Hypothesis U : r_done u = true.
Local Abbreviation yrun := (yrun u K e).

(** The stream at the server connection is the one of the last message. *)
Lemma cur_log es b : brun b0 es b -> forall st, b_cur b = Some st -> exists l, b_log b = l ++ [(s_p st, s_h st)].
Proof.
  intros R. induction R as [|es b v b' R IH S]; [discriminate|]. intros st E. destruct S; cbn [b_cur b_log] in *; try (exact (IH st E)); try discriminate E.
  - injection E as <-. exists (b_log b). reflexivity.
  - injection E as <-. exact (IH s H).
Qed.
Lemma att_log s : yrun s -> length (y_att s) = length (b_log (x_back (y_x s))).
Proof. intros R. rewrite (Forall2_length (na_att _ (names u K e s R))). exact (Forall2_length (proj1 (run_who K e _ (run_x u K e s R)))). Qed.

Lemma log_grows s s' : ystep u K e s s' -> (exists z, y_in s' = y_in s ++ z) /\ exists l, b_log (x_back (y_x s')) = b_log (x_back (y_x s)) ++ l.
Proof.
  assert (N : forall T (l : list T), exists z, l = l ++ z) by (intros T l; exists []; rewrite app_nil_r; reflexivity).
  destruct 1; cbn [y_in y_x x_back]; split; try apply N; try (eexists; reflexivity).
  - destruct (read_step K e _ _ H H0) as (_ & -> & _). apply N.
  - rewrite (log_step _ _ _ H0). eexists. reflexivity.
  - rewrite (log_step _ _ _ H). eexists. reflexivity.
Qed.

Record Source_of (s : yst) (us : list bytes) : Prop := mkSourceOf {
  so_pos : y_pos s = xlen (length (y_rd s)) us;
  so_len : length (y_rd s) <= length us;
  so_each : forall m x, nth_error (y_rd s) m = Some x -> exists t p, nth_error us m = Some t /\ nth_error (b_log (x_back (y_x s))) m = Some p /\ rd_at x = place us m /\ Reads1 true (meth_of (snd p)) t [] (rd_val x) }.
Theorem read_places s us : yrun s -> Arrives s us -> Source_of s us.
Proof.
  intros R. induction R as [|s s' R IH S]; intros [(z & Ez) Tx].
  { split; cbn; [reflexivity|lia|intros [|m]; discriminate]. }
  destruct (log_grows s s' S) as ((z1 & Ei) & l1 & El). destruct IH as [P L Ea].
  { split; [exists (z1 ++ z); rewrite app_assoc, <- Ei; exact Ez|]. intros k t x Et Ex. apply (Tx k t x Et). rewrite El. rewrite nth_error_app1; [exact Ex|apply nth_error_Some; congruence]. }
  assert (Ea' : forall m x, nth_error (y_rd s) m = Some x -> exists t p, nth_error us m = Some t /\ nth_error (b_log (x_back (y_x s'))) m = Some p /\ rd_at x = place us m /\ Reads1 true (meth_of (snd p)) t [] (rd_val x)).
  { intros m x E. destruct (Ea m x E) as (t & p & A & B & C). exists t, p. split; [exact A|]. split; [rewrite El, nth_error_app1; [exact B|apply nth_error_Some; congruence]|exact C]. }
  destruct S as [s x' sid X G0 Fn Fe N|s n h p b' sid E B Es _|s n h E|s v b' B A _|s w|s sid st q11 t rest r Eb Ec _ Ers Es Ne Rs|s sid m r o Ef Es _ Lo|s sid o Ef Es _ Lo|s sid Ef Nx|s];
    try (split; [exact P|exact L|exact Ea']).
  clear Ea Ei El. pose proof (reads u K e s U R) as [_ _ On _ _]. specialize (On ltac:(congruence)). rewrite Ers in On. rewrite (att_log s R) in On.
  destruct (run_back K e _ (run_x u K e s R)) as (es & Rb). destruct (cur_log es _ Rb st Ec) as (l & El). cbn [y_in y_x] in *.
  set (d := length (y_rd s)) in *. assert (Ld : d = length l) by (rewrite El, length_app in On; cbn in On; lia).
  assert (Ep : nth_error (b_log (x_back (y_x s))) d = Some (s_p st, s_h st)) by (rewrite El, Ld; apply nth_last).
  assert (Cut : skipn (y_pos s) (y_in s) ++ z = concat (skipn d us)).
  { pose proof (pl_got _ (places_ok u K e s R)) as G. transitivity (skipn (y_pos s) (y_in s ++ z)); [rewrite skipn_app; replace (y_pos s - length (y_in s)) with 0 by lia; reflexivity|]. rewrite <- Ez, P.
    unfold xlen. rewrite HapFwdObs.xs_concat. rewrite <- (firstn_skipn d us) at 2. rewrite concat_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (nth_error us d) as [t'|] eqn:Et.
  2: { exfalso. apply nth_error_None in Et. rewrite (skipn_all2 us Et), Es in Cut. cbn in Cut. destruct t; [contradiction|discriminate Cut]. }
  assert (Sk : skipn d us = t' :: skipn (S d) us).
  { clear - Et. revert us Et. induction d as [|d IH]; intros [|a us] E; try discriminate E; cbn in *; [injection E as ->; reflexivity|exact (IH us E)]. }
  destruct (Tx d t' _ Et Ep) as (r' & Rt). rewrite Sk, Es in Cut. cbn [concat] in Cut. cbn [snd] in Rt.
  destruct (reads1_same _ _ _ _ _ _ _ _ _ (reads1_app _ _ _ _ _ z Rs) (reads1_app _ _ _ _ _ (concat (skipn (S d) us)) Rt) ltac:(rewrite app_assoc; exact Cut)) as (-> & _ & <-).
  pose proof (xlen_next us d t' Et) as Xn. split; cbn [y_pos y_rd]; rewrite ?length_app; cbn [length].
  - fold d. rewrite Nat.add_1_r, Xn, P. reflexivity.
  - assert (d < length us) by (apply nth_error_Some; congruence). fold d. lia.
  - intros m x E. apply snoc_inv in E as [E|(Em & ->)]; [exact (Ea' m x E)|]. fold d in Em. subst m. exists t', (s_p st, s_h st). cbn [y_x rd_at rd_val].
    split; [exact Et|]. split; [exact Ep|]. split; [unfold place; rewrite P, Xn; reflexivity|exact Rt].
Qed.

(** The response written for request [j], if relayed, was made for the
    message that was attached for [j]. *)
Theorem relay_source s g j m : r_next u = true -> yrun s -> Served s g -> Relayed s j m ->
  WrittenFor s j j /\ In ((0, j), m) (fwds 0 (y_x s)) /\ exists xw r t p, nth_error (y_wr s) j = Some xw /\ wr_from xw = Some (m, r) /\
    nth_error g m = Some (m, t) /\ nth_error (b_log (x_back (y_x s))) m = Some p /\ Reads1 true (meth_of (snd p)) t [] r.
Proof.
  intros U2 R Sv Rl. pose proof (relay_numbers u K e s j m U U2 R Rl) as F. destruct (relay_ends u K e s R j m Rl) as (_ & _ & xw & xr & r & _ & _ & Ew & Er & Ef & Ev & _).
  split; [apply (writes_in_order u K e s j U2 R); apply nth_error_Some; congruence|]. split; [exact F|]. destruct (so_each _ _ (read_places s _ R (sd_arrives _ _ Sv)) m xr Er) as (t & p & Et & Ep & _ & Rt).
  exists xw, r, t, p. rewrite Ev in Rt. split; [exact Ew|]. split; [exact Ef|]. split; [exact (served_at _ _ _ _ Sv Et)|auto].
Qed.
End RUN.

(** ** What is left unread ends the connection *)
Theorem rest_closes u s r b' : r_rest u = true -> bstep (x_back (y_x s)) (EDetach r) b' -> Link u s (EDetach r) -> length (y_in s) <> y_pos s -> b_ph b' <> CIdle.
Proof.
  intros U B (_ & Lk) N P. apply N, (Lk U). inversion B; subst. cbn [b_ph] in P. destruct (keeps (x_back (y_x s)) s0 r) eqn:E; [|destruct (HapBackConn.closing_not _ P)].
  unfold keeps in E. rewrite !andb_true_iff in E. tauto.
Qed.
