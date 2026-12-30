(** * DELTA-F13, DELTA-F14: what the roles do is in the facts

    [PairFacts.says] reads facts off a state.  Here is the other way: what a
    role has on its books, and each octet, has its fact; and what is known of a
    request that the origin stopped reading.  Nothing is said of a judgement.

    For each state in the domain:
    - [put_there]: each octet that a role generated is in a message of it;
      [taken_there]: each octet of the line to the origin before the place to
      which it has taken is in a request that it [Got] ([PairOctets] has the
      line back);
    - [requests_told], [at_hand]: each request read whole has its [Got]; the
      one at hand has it as soon as an octet of it was taken; and if it will
      not be read to its end, there is [Quit];
    - [responses_told], [attempts_told], [readings_told]: each response,
      whole, unfinished or given up, each request sent on, whole or not, and
      each response read, in part or whole, with whom it is for.  A response
      to the client has its source, or the proxy made it;
    - [nothing_silent]: a step after which there is no new fact added no octet
      to any line, no request, no response and no message on any connection.
      It speaks of the parts of the state that [SideSame] and [ConnSame] list,
      and not of all that an action does;

    For each history:
    - [quit_never_whole]: a message that was [Quit] is never got whole;
    - [stop_seen], [stop_facts]: if the request at hand has ended short, there
      is a last moment before.  What had been taken of it then is a fact of
      the history; it is of the proxy's request; and nothing was consumed
      later.  What the state does not keep is how far the parser looked in the
      step in which it stopped.

    Not told: that a connection was opened, before anything is sent; and a
    request of HTTP/0.9 ([NgxEnds.Nine]), which has no [Got].  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxEnds NgxRefuse NgxOctets.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require RoleRun RespHead PassOn PartAll.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd PairFacts PairCause.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2)).
Local Abbreviation Step := (jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl).
Local Abbreviation Dom := (Domain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).

Local Abbreviation Prun := (X.prun cd1 (zs hostv)).

(** ** Each octet is in a message *)
Lemma upto_cover E : forall q, q < len (texts E) -> exists i e, nth_error E i = Some e /\ upto E i <= q < upto E (S i).
Proof.
  induction E as [|x E IH] using rev_ind; intros q L; [cbn in L; lia|]. destruct (Nat.lt_ge_cases q (len (texts E))) as [S|S].
  - destruct (IH q S) as (i & e & Ei & U). assert (i < len E) by (apply nth_error_Some; congruence). exists i, e. rewrite nth_error_app1, !upto_more by lia. auto.
  - assert (N : nth_error (E ++ [x]) (len E) = Some x) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). exists (len E), x. split; [exact N|]. rewrite (upto_next _ _ _ N), upto_more by lia. unfold upto. rewrite firstn_all. rewrite NgxFacts.texts_app, length_app in L. unfold NgxFacts.texts at 2 in L. cbn in L. rewrite app_nil_r in L. lia.
Qed.
Lemma att_cover l : forall q, q < len (XF.whole_of l) -> exists i a, nth_error l i = Some a /\ len (XF.whole_of (firstn i l)) <= q < len (XF.whole_of (firstn i l)) + len (X.a_text a).
Proof.
  induction l as [|x l IH] using rev_ind; intros q L; [cbn in L; lia|]. destruct (Nat.lt_ge_cases q (len (XF.whole_of l))) as [S|S].
  - destruct (IH q S) as (i & a & Ei & U). assert (i < len l) by (apply nth_error_Some; congruence). exists i, a. rewrite nth_error_app1, firstn_app by lia. replace (i - len l) with 0 by lia. cbn [firstn]. rewrite app_nil_r. auto.
  - exists (len l), x. rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|]. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. rewrite XF.whole_app, length_app in L. unfold XF.whole_of at 2 in L. cbn in L. rewrite app_nil_r in L. lia.
Qed.
Lemma resp_there n i e : nth_error (D.s_resp n) i = Some e -> resp_at n i = Some (upto (D.s_resp n) i, upto (D.s_resp n) (S i), grade_of (D.e_upto e), D.e_final e).
Proof. intros E. unfold resp_at. rewrite E. reflexivity. Qed.
Theorem put_there (j : Jt) l q : Prun (jo_px j) -> modelled l -> q < gen (jo_client j) (jo_px j) (jo_or j) l -> exists i a z g fin, jsays j (Put l i a z g fin) /\ a <= q < z.
Proof.
  intros R Ml L. unfold jsays, PairFacts.jsays. cbn [says]. destruct Ml as [->|[->|(k & ->)]].
  - destruct (upto_cover _ q L) as (i & e & E & U). do 5 eexists. split; [exact (resp_there _ _ _ E)|exact U].
  - destruct (upto_cover _ q L) as (i & e & E & U). do 5 eexists. split; [exact (resp_there _ _ _ E)|exact U].
  - assert (L1 : q < on_conn (jo_px j) k 0 (fun u => len (XF.whole_of (X.u_att u)))) by (destruct k; exact L). unfold on_conn in L1. destruct (nth_error (X.p_cs (jo_px j)) k) as [u|] eqn:Eu; [|lia].
    destruct (att_cover _ q L1) as (i & a & Ea & U). pose proof (proj2 (XF.px_request _ _ _ _ _ _ _ R Eu Ea)) as Bg. exists i, (X.a_beg a), (X.a_beg a + len (X.a_text a)), Complete, true.
    split; [|rewrite Bg; exact U]. destruct k; cbn [put]; unfold on_conn, att_at; rewrite Eu, Ea; reflexivity.
Qed.
Lemma got_whole (j : Jt) i l : nth_error (D.s_lives (jo_or j)) i = Some l -> jsays j (Got asking i (first_of cd2 l) (end_of cd2 l) Complete true).
Proof. intros E. unfold jsays, PairFacts.jsays. cbn [says got]. unfold req_at. rewrite E. reflexivity. Qed.
Lemma got_half (j : Jt) b e : half (jo_or j) = Some (b, e) -> jsays j (Got asking (len (D.s_lives (jo_or j))) b e SoFar true).
Proof. intros H. unfold jsays, PairFacts.jsays. cbn [says got]. unfold req_at. rewrite (proj2 (nth_error_None _ _) (le_n _)), Nat.eqb_refl, H. reflexivity. Qed.
Theorem taken_there (j : Jt) q : Dom j -> q < used cd1 cd2 (jo_px j) (jo_or j) asking -> jsays j (Consumed asking q).
Proof.
  intros Do L. pose proof (lined_up _ _ _ _ _ Ct1 Ct2 Nh Ex j ToServer Do) as (U1 & U2 & U3 & U4). cbv zeta in *.
  destruct (put_there j asking q (px_of _ _ _ _ _ _ (proj1 Do)) ltac:(right; right; exists 0; reflexivity) ltac:(lia)) as (i & a & z & g & fin & P & In).
  assert (Ml : modelled asking) by (right; right; exists 0; reflexivity).
  assert (Same : forall i' a1 z1 g1 f1, jsays j (Got asking i' a1 z1 g1 f1) -> (i' = i -> q < z1 -> jsays j (Consumed asking q)) /\ (i' < i -> z1 <= a)).
  { intros i' a1 z1 g1 f1 G. destruct (got_is_put_req _ _ _ _ _ Ct1 Ct2 Nh Ex j _ _ _ _ _ Do G) as (z' & P' & _ & Lz & _). split.
    - intros -> Lq. unfold jsays, PairFacts.jsays in *. cbn [says] in *. rewrite P in P'. injection P' as <- _ _ _. apply in_msg_is. exists i, a, z1, g1, f1. split; [exact G|lia].
    - intros Li. pose proof (spans_apart _ _ _ _ _ j asking i' i _ _ _ _ _ _ _ _ Do Ml Li P' P). lia. }
  destruct (nth_error (D.s_lives (jo_or j)) i) as [l|] eqn:El.
  - destruct (Same _ _ _ _ _ (got_whole _ _ _ El)) as (S1 & _). apply S1; [reflexivity|]. destruct (got_is_put_req _ _ _ _ _ Ct1 Ct2 Nh Ex j _ _ _ _ _ Do (got_whole _ _ _ El)) as (z' & P' & _ & _ & _ & E). unfold jsays, PairFacts.jsays in P. cbn [says] in P. rewrite P in P'. injection P' as _ <- _ _. rewrite (E eq_refl). lia.
  - apply nth_error_None in El. cbn [used] in L. unfold req_used in L. destruct (half (jo_or j)) as [(b, e)|] eqn:Hf.
    + destruct (Same _ _ _ _ _ (got_half _ _ _ Hf)) as (S1 & S2). destruct (Nat.eq_dec (len (D.s_lives (jo_or j))) i) as [Q|Q]; [exact (S1 Q L)|]. specialize (S2 ltac:(lia)). lia.
    + destruct (XF.last_split (D.s_lives (jo_or j))) as [Q|(ls & l0 & Q)]; rewrite Q in L; [cbn in L; lia|]. rewrite rev_app_distr in L. cbn in L.
      assert (E0 : nth_error (D.s_lives (jo_or j)) (len ls) = Some l0) by (rewrite Q, nth_error_app2, Nat.sub_diag by lia; reflexivity). destruct (Same _ _ _ _ _ (got_whole _ _ _ E0)) as (_ & S2). rewrite Q, length_app in El. cbn in El. specialize (S2 ltac:(lia)). lia.
Qed.

(** ** Each entry on the books has its fact *)
Theorem requests_told (j : Jt) i l : (nth_error (D.s_lives (X.p_n (jo_px j))) i = Some l -> jsays j (Got from_client i (first_of cd1 l) (end_of cd1 l) Complete true)) /\ (nth_error (D.s_lives (jo_or j)) i = Some l -> jsays j (Got asking i (first_of cd2 l) (end_of cd2 l) Complete true)).
Proof. split; intros E; unfold jsays, PairFacts.jsays; cbn [says got]; unfold req_at; rewrite E; reflexivity. Qed.
(** Of the request at hand something was taken, or nothing is known to be. *)
Definition Hand (l : line) (n : D.st) (j : Jt) : Prop := forall o, D.s_cur n = Some o -> D.o_left o = true -> let i := len (D.s_lives n) in
  (forall b e, half n = Some (b, e) -> jsays j (Got l i b e SoFar true)) /\ (half n = None -> NE.Broken n \/ taken o = 0) /\ (NE.Over n -> NE.Nine n \/ jsays j (Quit l i)).
Theorem at_hand (j : Jt) : Hand from_client (X.p_n (jo_px j)) j /\ Hand asking (jo_or j) j.
Proof.
  assert (T : forall n o, D.s_cur n = Some o -> D.o_left o = true -> half n = None -> NE.Broken n \/ taken o = 0) by (intros n o E L H; right; unfold half in H; rewrite E, L in H; destruct (Nat.eqb_spec (taken o) 0); [assumption|discriminate H]).
  assert (Q : forall n o, D.s_cur n = Some o -> D.o_left o = true -> NE.Over n -> NE.Nine n \/ quits n (len (D.s_lives n))).
  { intros n o E L O. destruct (NE.nine_dec n) as [N|N]; [auto|right]. split; [reflexivity|]. split; [eauto|]. split; [|exact O]. intros [X|(_ & X)]; [lia|auto]. }
  split; intros o E L; cbv zeta; (split; [|split; [exact (T _ _ E L)|intros O; destruct (Q _ _ E L O); auto]]).
  - intros b e H. unfold jsays, PairFacts.jsays. cbn [says got]. unfold req_at. rewrite (proj2 (nth_error_None _ _) (le_n _)), Nat.eqb_refl, H. reflexivity.
  - exact (got_half j).
Qed.
Theorem responses_told (j : Jt) i e : (nth_error (D.s_resp (jo_or j)) i = Some e -> exists a z, jsays j (Put answering i a z (grade_of (D.e_upto e)) (D.e_final e)) /\ z = a + len (D.e_text e) /\ jsays j (Answer (Up 0) i (D.e_no e))) /\
  (Dom j -> nth_error (D.s_resp (X.p_n (jo_px j))) i = Some e -> exists a z, jsays j (Put to_client i a z (grade_of (D.e_upto e)) (D.e_final e)) /\ z = a + len (D.e_text e) /\ jsays j (Answer Down i (D.e_no e)) /\
     (D.e_final e = true -> (exists k m, jsays j (Source i k m)) \/ jsays j (SelfMade i))).
Proof.
  split; [intros E|intros Do E]; do 2 eexists; (split; [unfold jsays, PairFacts.jsays; cbn [says put]; exact (resp_there _ _ _ E)|]); (split; [exact (upto_next _ _ _ E)|]).
  - unfold jsays, PairFacts.jsays. cbn [says gave_for]. rewrite E. reflexivity.
  - split; [unfold jsays, PairFacts.jsays; cbn [says gave_for]; rewrite E; reflexivity|]. intros F. eapply (all_caused _ _ _ _ _ j i); [exact Do|]. unfold jsays, PairFacts.jsays. cbn [says put]. rewrite <- F. exact (resp_there _ _ _ E).
Qed.
Theorem attempts_told (j : Jt) k u m a : nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.u_att u) m = Some a -> jsays j (Put (Line (Up k) ToServer) m (X.a_beg a) (X.a_beg a + len (X.a_text a)) Complete true) /\ jsays j (Behalf k m (X.a_no a)).
Proof. intros Eu Ea. unfold jsays, PairFacts.jsays. cbn [says]. unfold sent_for. split; [destruct k; cbn [put]|]; unfold on_conn, att_at; rewrite Eu, Ea; reflexivity. Qed.
Theorem readings_told (j : Jt) k u m r : nth_error (X.p_cs (jo_px j)) k = Some u -> nth_error (X.u_rd u) m = Some r -> let l := Line (Up k) ToClient in
  exists z g, jsays j (Got l m (X.r_beg r) z g (X.r_fin r)) /\ jsays j (Paired (Up k) m (X.r_for r)) /\ (X.r_end r = None -> z = X.u_used u /\ (X.u_open u = false -> g = GivenUp /\ jsays j (Quit l m))) /\ (forall e, X.r_end r = Some e -> z = e /\ g = Complete).
Proof.
  intros Eu Er l. assert (G : got cd1 cd2 (jo_px j) (jo_or j) l m = rd_at u m) by (unfold l; destruct k; cbn [got]; unfold on_conn; rewrite Eu; reflexivity). unfold rd_at in G. rewrite Er in G. cbn [option_map] in G. do 2 eexists. split; [exact G|].
  split; [unfold jsays, PairFacts.jsays; cbn [says took_for]; unfold on_conn; rewrite Eu, Er; reflexivity|]. split.
  - intros En. rewrite En in *. split; [reflexivity|]. intros Op. rewrite Op in *. split; [reflexivity|]. unfold jsays, PairFacts.jsays, l. cbn [says]. destruct k; do 3 eexists; exact G.
  - intros e En. rewrite En. auto.
Qed.

(** ** No step is silent *)
Lemma more_same {T : Type} (l l' : list T) : More l l' -> len l' <= len l -> l' = l.
Proof. intros (x & ->) L. rewrite length_app in L. destruct x; [apply app_nil_r|cbn in L; lia]. Qed.
Record SideSame (n n' : D.st) : Prop := mkSideSame { ss_got : D.s_got n' = D.s_got n; ss_wire : D.s_wire n' = D.s_wire n; ss_lives : D.s_lives n' = D.s_lives n; ss_resp : len (D.s_resp n') = len (D.s_resp n); ss_text : len (texts (D.s_resp n')) = len (texts (D.s_resp n)) }.
Definition conn0 : X.uconn := X.Uc [] 0 [] true [] [].
Record ConnSame (u u' : X.uconn) : Prop := mkConnSame { cs_att : X.u_att u' = X.u_att u; cs_wire : X.u_wire u' = X.u_wire u; cs_got : X.u_got u' = X.u_got u; cs_rd : len (X.u_rd u') = len (X.u_rd u); cs_open : X.u_open u' = false -> X.u_open u = false }.
Lemma len_by {T : Type} (l l' : list T) : (forall i, i < len l' -> i < len l) -> len l' <= len l.
Proof. intros H. destruct (Nat.le_gt_cases (len l') (len l)) as [L|L]; [exact L|]. specialize (H _ L). lia. Qed.
Lemma side_same n n' : NgxFacts.Onward n n' -> RespOn n n' -> (forall m, m <= len (D.s_got n') -> m <= len (D.s_got n)) -> (forall m, m <= len (D.s_wire n') -> m <= len (D.s_wire n)) -> (forall i, i < len (D.s_lives n') -> i < len (D.s_lives n)) ->
  (forall i, i < len (D.s_resp n') -> i < len (D.s_resp n)) -> (forall m, m <= len (texts (D.s_resp n')) -> m <= len (texts (D.s_resp n))) -> SideSame n n'.
Proof.
  intros [_ Ol Og Ow _ _] [Rl Re _] Hg Hw Hl Hr Ht. split; [exact (more_same _ _ Og (Hg _ (le_n _)))|exact (more_same _ _ Ow (Hw _ (le_n _)))|exact (more_same _ _ Ol (len_by _ _ Hl))| |].
  - apply Nat.le_antisymm; [exact (len_by _ _ Hr)|]. apply len_by. intros i L. apply nth_error_Some in L. destruct (nth_error (D.s_resp n) i) as [e|] eqn:E; [|congruence]. destruct (Re _ _ E) as (e' & E' & _). apply nth_error_Some. congruence.
  - apply Nat.le_antisymm; [exact (Ht _ (le_n _))|exact Rl].
Qed.
Lemma some_at {T : Type} (l : list T) i : i < len l -> exists x, nth_error l i = Some x.
Proof. intros L. destruct (nth_error l i) as [x|] eqn:E; [eauto|]. apply nth_error_None in E. lia. Qed.
Theorem nothing_silent (j j' : Jt) : Step j j' -> (forall f, jsays j' f -> jsays j f) ->
  len (jo_client j') = len (jo_client j) /\ len (jo_net j') = len (jo_net j) /\ SideSame (X.p_n (jo_px j)) (X.p_n (jo_px j')) /\ SideSame (jo_or j) (jo_or j') /\ (forall x, In x (X.p_src (jo_px j')) -> In x (X.p_src (jo_px j))) /\
  forall k u', nth_error (X.p_cs (jo_px j')) k = Some u' -> ConnSame (match nth_error (X.p_cs (jo_px j)) k with Some u => u | None => conn0 end) u'.
Proof.
  intros St F. assert (C1 : len (jo_client j) <= len (jo_client j') /\ len (jo_net j) <= len (jo_net j')) by (destruct St; cbn; rewrite ?length_app; lia).
  assert (P1 : NgxFacts.Onward (X.p_n (jo_px j)) (X.p_n (jo_px j')) /\ XF.COn (X.p_cs (jo_px j)) (X.p_cs (jo_px j')) /\ RespOn (X.p_n (jo_px j)) (X.p_n (jo_px j'))).
  { destruct (step_px _ _ _ _ j j' St) as [->|S]; [split; [apply XF.onward_refl|split; [apply XF.con_refl|apply resp_refl]]|]. destruct (XF.pstep_onward _ _ _ _ S) as (A & C & _). split; [exact A|]. split; [exact C|]. destruct (XL.pstep_moves _ _ _ _ S) as [->|Mv]; [apply resp_refl|exact (moves_resp _ _ _ Mv)]. }
  assert (O1 : NgxFacts.Onward (jo_or j) (jo_or j') /\ RespOn (jo_or j) (jo_or j')).
  { destruct (or_moves _ _ _ _ _ _ St) as [->|M]; [split; [apply XF.onward_refl|apply resp_refl]|]. split; [|exact (moves_resp _ _ _ M)]. destruct M as [S|h b u A|x u A]; [exact (NgxFacts.side_onward _ _ _ S)|exact (NgxFacts.answer_onward _ _ _ _ _ A)|exact (XF.piece_onward _ _ _ _ A)]. }
  clear St. destruct P1 as (A1 & A2 & A3), O1 as (B1 & B2).
  split; [pose proof (F (Generated from_client (len (jo_client j'))) (le_n _)) as Q; unfold jsays, PairFacts.jsays in Q; cbn [says gen] in Q; lia|].
  split; [pose proof (F (Delivered asking (len (jo_net j'))) (le_n _)) as Q; unfold jsays, PairFacts.jsays in Q; cbn [says brought] in Q; lia|].
  assert (Lv : forall cd n n', (forall i a z, req_at cd n' i = Some (a, z, Complete, true) -> req_at cd n i = Some (a, z, Complete, true)) -> forall i, i < len (D.s_lives n') -> i < len (D.s_lives n)).
  { intros cd n n' H i L. destruct (some_at _ _ L) as (l & E). assert (Q : req_at cd n' i = Some (first_of cd l, end_of cd l, Complete, true)) by (unfold req_at; rewrite E; reflexivity). apply H in Q. unfold req_at in Q. destruct (nth_error (D.s_lives n) i) eqn:E0; [apply nth_error_Some; congruence|]. destruct (i =? _); [|discriminate Q]. destruct (half n) as [(b, e)|]; discriminate Q. }
  assert (Rs : forall n n', (forall i m, option_map D.e_no (nth_error (D.s_resp n') i) = Some m -> option_map D.e_no (nth_error (D.s_resp n) i) = Some m) -> forall i, i < len (D.s_resp n') -> i < len (D.s_resp n)).
  { intros n n' H i L. destruct (some_at _ _ L) as (e & E). specialize (H i (D.e_no e)). rewrite E in H. specialize (H eq_refl). apply nth_error_Some. intros Q. rewrite Q in H. discriminate H. }
  split; [|split; [|split]].
  - apply side_same; [exact A1|exact A3|exact (fun m => F (Arrived from_client m))|exact (fun m => F (Written to_client m))|apply (Lv cd1); exact (fun i a z => F (Got from_client i a z Complete true))|apply Rs; exact (fun i m => F (Answer Down i m))|exact (fun m => F (Generated to_client m))].
  - apply side_same; [exact B1|exact B2|exact (fun m => F (Arrived asking m))|exact (fun m => F (Written answering m))|apply (Lv cd2); exact (fun i a z => F (Got asking i a z Complete true))|apply Rs; exact (fun i m => F (Answer (Up 0) i m))|exact (fun m => F (Generated answering m))].
  - intros (i & [(k & m)|]) I; [exact (F (Source i k m) I)|exact (F (SelfMade i) I)].
  - intros k u' Eu'. set (u := match nth_error (X.p_cs (jo_px j)) k with Some u => u | None => conn0 end).
    assert (On : forall (g : X.uconn -> nat), g conn0 = 0 -> on_conn (jo_px j) k 0 g = g u) by (intros g G; unfold on_conn, u; destruct (nth_error (X.p_cs (jo_px j)) k); auto).
    assert (On' : forall T d (g : X.uconn -> T), on_conn (jo_px j') k d g = g u') by (intros T d g; unfold on_conn; rewrite Eu'; reflexivity).
    assert (U : XF.UOn u u').
    { unfold u. destruct (nth_error (X.p_cs (jo_px j)) k) as [v|] eqn:Ev; [destruct (A2 _ _ Ev) as (w & Ew & U); congruence|]. split; cbn [conn0 X.u_got X.u_wire X.u_att X.u_open X.u_rd]; try (eexists; reflexivity); [discriminate|]. intros [|m] r E; discriminate E. }
    destruct U as [Ug Uw Ua _ Ur].
    assert (La : forall i, i < len (X.u_att u') -> i < len (X.u_att u)).
    { intros i L. destruct (some_at _ _ L) as (a & E). assert (Q : jsays j' (Behalf k i (X.a_no a))) by (unfold jsays, PairFacts.jsays; cbn [says]; unfold sent_for; rewrite On', E; reflexivity). apply F in Q. unfold jsays, PairFacts.jsays in Q. cbn [says] in Q. unfold sent_for, on_conn in Q. unfold u.
      destruct (nth_error (X.p_cs (jo_px j)) k) as [v|]; [|discriminate Q]. apply nth_error_Some. intros X0. rewrite X0 in Q. discriminate Q. }
    assert (Lr : forall i, i < len (X.u_rd u') -> i < len (X.u_rd u)).
    { intros i L. destruct (some_at _ _ L) as (a & E). assert (Q : jsays j' (Paired (Up k) i (X.r_for a))) by (unfold jsays, PairFacts.jsays; cbn [says took_for]; rewrite On', E; reflexivity). apply F in Q. unfold jsays, PairFacts.jsays in Q. cbn [says took_for] in Q. unfold on_conn in Q. unfold u.
      destruct (nth_error (X.p_cs (jo_px j)) k) as [v|]; [|discriminate Q]. apply nth_error_Some. intros X0. rewrite X0 in Q. discriminate Q. }
    split.
    + exact (more_same _ _ Ua (len_by _ _ La)).
    + apply (more_same _ _ Uw). pose proof (F (Written (Line (Up k) ToServer) (len (X.u_wire u')))) as Q. unfold jsays, PairFacts.jsays in Q. cbn [says wrote] in Q. rewrite On', (On (fun v => len (X.u_wire v)) eq_refl) in Q. destruct k; exact (Q (le_n _)).
    + apply (more_same _ _ Ug). pose proof (F (Arrived (Line (Up k) ToClient) (len (X.u_got u')))) as Q. unfold jsays, PairFacts.jsays in Q. cbn [says] in Q.
      assert (A : forall p s, arrived p s (Line (Up k) ToClient) = on_conn p k 0 (fun v => len (X.u_got v))) by (intros; destruct k; reflexivity). rewrite !A, On', (On (fun v => len (X.u_got v)) eq_refl) in Q. exact (Q (le_n _)).
    + apply Nat.le_antisymm; [exact (len_by _ _ Lr)|]. apply len_by. intros i L. destruct (some_at _ _ L) as (r & E). destruct (Ur _ _ E) as (r' & E' & _). apply nth_error_Some. congruence.
    + intros Op. pose proof (F (Shuts (Line (Up k) ToServer))) as Q. unfold jsays, PairFacts.jsays in Q. cbn [says shuts] in Q. rewrite On', Op in Q. assert (Q1 : on_conn (jo_px j) k false (fun v => negb (X.u_open v)) = true) by (destruct k; exact (Q eq_refl)). clear Q. rename Q1 into Q. unfold u, on_conn in *. destruct (nth_error (X.p_cs (jo_px j)) k); [|discriminate Q]. apply negb_true_iff. exact Q.
Qed.

(** ** A message that was quit *)
Lemma over_moves cd n n' : XL.moves cd n n' -> NE.Over n -> NE.Over n' /\ D.s_lives n' = D.s_lives n.
Proof.
  intros [S|h b u A|x u A] O; [exact (NE.over_side _ _ _ S O)|exact (NE.over_answer _ _ _ _ _ A O)|]. destruct A. split; [|reflexivity]. unfold NE.Over in *. cbn in *. destruct O as [O|[O|(o & [= <-] & O)]]; auto. right. right. eexists. split; [reflexivity|exact O].
Qed.
Theorem quit_never_whole h M l i k k' a z fin : History h M -> Dom (h M) -> k <= k' -> k' <= M -> jsays (h k) (Quit l i) -> ~ jsays (h k') (Got l i a z Complete fin).
Proof.
  intros H Do L K Q G.
  assert (Rq : forall (f : Jt -> D.st) cd, (forall m, m < M -> f (h (S m)) = f (h m) \/ XL.moves cd (f (h m)) (f (h (S m)))) -> quits (f (h k)) i -> req_at cd (f (h k')) i = Some (a, z, Complete, fin) -> False).
  { intros f cd Mv (Ei & _ & _ & O) E. assert (A : NE.Over (f (h k')) /\ D.s_lives (f (h k')) = D.s_lives (f (h k))).
    { clear E G. induction L as [|k' L IH]; [auto|]. destruct (IH ltac:(lia)) as (O1 & E1). destruct (Mv k' ltac:(lia)) as [->|M1]; [auto|]. destruct (over_moves _ _ _ M1 O1) as (O2 & E2). split; [exact O2|congruence]. }
    destruct A as (_ & A). unfold req_at in E. rewrite A in E. rewrite (proj2 (nth_error_None _ _)) in E by lia. destruct (i =? _); [|discriminate E]. destruct (half _) as [(b, e)|]; discriminate E. }
  assert (Rd : forall c, l = Line (Up c) ToClient -> False).
  { intros c ->. assert (X : exists a0 z0 f0, jsays (h k) (Got (Line (Up c) ToClient) i a0 z0 GivenUp f0)) by (destruct c; exact Q). destruct X as (a0 & z0 & f0 & X). apply (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Got (Line (Up c) ToClient) i a0 z0 GivenUp f0) k k' H Do eq_refl L K) in X. unfold jsays, PairFacts.jsays in X, G. cbn [says] in X, G. rewrite G in X. discriminate X. }
  destruct l as [[|[|c]] []]; try (exact (Rd _ eq_refl)); try exact Q.
  - apply (Rq (fun j => X.p_n (jo_px j)) cd1); [|exact Q|exact G]. intros m Lm. destruct (step_px _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H m Lm)) as [->|S]; [auto|exact (XL.pstep_moves _ _ _ _ S)].
  - apply (Rq (fun j => jo_or j) cd2); [|exact Q|exact G]. intros m Lm. exact (or_moves _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H m Lm)).
Qed.

(** ** The origin stopped in a request *)
Local Abbreviation Fact := (PairFacts.Fact cd1 cd2 hostv).
Definition Stopped (h : nat -> Jt) (M k : nat) : Prop := k < M /\ ~ NE.Broken (jo_or (h k)) /\ forall i, k < i <= M -> NE.Broken (jo_or (h i)) /\ D.s_got (jo_or (h i)) = D.s_got (jo_or (h k)) /\ D.s_lives (jo_or (h i)) = D.s_lives (jo_or (h k)).
Theorem stop_seen h M : History h M -> NE.Broken (jo_or (h M)) -> exists k, Stopped h M k.
Proof.
  intros H. assert (G : forall m, m <= M -> NE.Broken (jo_or (h m)) -> exists k, Stopped h m k); [|exact (G M (le_n M))].
  induction m as [|m IH]; intros L E.
  - destruct H as [H0 _]. destruct H0 as (p & o & _ & Io & _ & Q). rewrite Q in E. cbn in E, Io. destruct E as (o1 & E & _). rewrite Io in E. discriminate E.
  - assert (Mv : jo_or (h (S m)) = jo_or (h m) \/ PartAll.Since (jo_or (h m)) (jo_or (h (S m)))) by (destruct (PartAll.step_or _ _ _ _ _ _ (hist_step _ _ _ _ _ h M H m L)) as [Q|Q]; [auto|right; exact (PartAll.ended_step _ _ _ Q E)]).
    assert (Sm : D.s_got (jo_or (h (S m))) = D.s_got (jo_or (h m)) /\ D.s_lives (jo_or (h (S m))) = D.s_lives (jo_or (h m))) by (destruct Mv as [->|[A B0 _]]; auto).
    destruct (PartAll.ended_dec (jo_or (h m))) as [E0|E0].
    + destruct (IH ltac:(lia) E0) as (k & Lk & N & A). exists k. split; [lia|]. split; [exact N|]. intros i Li. destruct (Nat.eq_dec i (S m)) as [->|Ne]; [|apply A; lia]. destruct (A m ltac:(lia)) as (_ & A1 & A2). split; [exact E|]. split; [rewrite <- A1; exact (proj1 Sm)|rewrite <- A2; exact (proj2 Sm)].
    + exists m. split; [lia|]. split; [exact E0|]. intros i Li. replace i with (S m) by lia. auto.
Qed.
Theorem stop_facts h M k : History h M -> Dom (h M) -> Stopped h M k -> let n := len (D.s_lives (jo_or (h M))) in
  (NE.Nine (jo_or (h M)) \/ jsays (h M) (Quit asking n)) /\
  (forall b e, half (jo_or (h k)) = Some (b, e) -> Fact h M (Got asking n b e SoFar true) /\ b < e /\ exists z, e <= z /\ jsays (h M) (Put asking n b z Complete true)) /\
  (forall c q, c <= M -> Since jsays h c (Consumed asking q) -> c <= k).
Proof.
  intros H Do (Lk & N & A) n. destruct (A M ltac:(lia)) as (BM & GM & VM). split; [|split].
  - destruct BM as (o & E & L & Sh). refine (proj2 (proj2 (proj2 (at_hand (h M)) o E L)) _). right. right. exists o. auto.
  - intros b e Hf. pose proof (got_half _ _ _ Hf) as G. rewrite <- VM in G. fold n in G. split; [exists k; split; [lia|exact G]|]. destruct (got_is_put_req _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) _ _ _ _ _ (hist_dom _ _ _ _ _ h M H Do k ltac:(lia)) G) as (z & P & Lb & Lz & _). split; [exact Lb|]. exists z. split; [exact Lz|]. exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex h M (Put asking n b z Complete true) k M H Do eq_refl ltac:(lia) (le_n M) P).
  - intros c q Lc (C & F). destruct (Nat.le_gt_cases c k) as [L|L]; [exact L|exfalso]. destruct (A c ltac:(lia)) as (Bc & _ & Vc). apply (F k L). unfold jsays, PairFacts.jsays in *. cbn [says] in *. apply in_msg_is in C as (i & a & z & g & fin & G & In). apply in_msg_is. exists i, a, z, g, fin. split; [|exact In].
    cbn [got] in *. unfold req_at in *. rewrite Vc in G. destruct (nth_error (D.s_lives (jo_or (h k))) i); [exact G|]. destruct (i =? _); [|discriminate G]. destruct (half (jo_or (h c))) as [(b, e)|] eqn:Hf; [destruct (half_on _ _ _ Hf Bc)|discriminate G].
Qed.
End PAIR.
