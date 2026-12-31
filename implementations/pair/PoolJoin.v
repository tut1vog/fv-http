(** * IV1366, IV1367 (file PoolJoin): an execution of nginx with many clients
      is one of [TRMany]

    [PoolNgx] speaks of an execution of [TRMany] that is one of nginx, and
    takes that as given ([PoolNgx.Told]).  Here it is made.

    What is given is of one connection each:
    - [Client_seen]: an execution of the connection of client [k] on which is
      what nginx has read from it and written to it;
    - [Server_seen]: one of connection [c] to a server, on which is what nginx
      has written on it and read from it.
    Neither says anything of another connection.  What goes from one to
    another, whom a request was sent for and what an octet was taken from, is
    read off the steps of nginx here ([drawn_for], [noted]).

    - [join_run] (IV1366): there is an execution of [TRMany] in which each
      connection is as given, and all is on record as the steps of nginx
      have it; the ledger holds in it, and it is without a desync if and only
      if each connection by itself is;
    - [join_ledger], [join_sound] (IV1367): these two by themselves.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRMany.
From DMCommon Require Import Facts.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyLife NgxProxyOctets.
From DMJoint Require Import RespAgree.
From DMJoint Require PairFacts ReuseAgree.
From IVPair Require Import ConnDrawn PoolView PoolDraw PoolNgx PoolLink.
From IVPair Require PoolRight PartWhole.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module E := FvHttp.TRDesync.
Module Z_ := FvHttp.TRRelay.

(** ** What does not change *)
Lemma in_app_resp n n' x j p : s_resp n' = s_resp n ++ x -> In_resp n j p -> In_resp n' j p.
Proof. intros Q (A & B). unfold In_resp. rewrite Q, length_app, !upto_more by lia. split; [lia|exact B]. Qed.
Lemma moves_in cd n n' j p : moves cd n n' -> In_resp n j p -> In_resp n' j p.
Proof.
  intros M I. destruct M as [Sd|h b u A|x u A].
  - destruct Sd; try exact I; eapply in_app_resp; try exact I; cbn [s_resp]; reflexivity.
  - destruct (answer_at _ _ _ _ _ A) as (x & Q). exact (in_app_resp _ _ _ _ _ Q I).
  - destruct A as [s lf b kp bg at0 tb nx out g w t k ls E F n0 y H]. unfold In_resp in *. cbn [s_resp] in *. rewrite !length_app in *. cbn [length] in *. destruct I as (A & B). split; [exact A|].
    destruct (Nat.lt_ge_cases j (length E)) as [L|L]; [rewrite !upto_more in * by lia; exact B|]. assert (j = length E) as -> by lia.
    match type of B with _ <= _ < upto (_ ++ [?e]) _ => rewrite (upto_next _ _ e (snoc_at _ _)), !upto_more in B by lia end. match goal with |- _ <= _ < upto (_ ++ [?e]) _ => rewrite (upto_next _ _ e (snoc_at _ _)), !upto_more by lia end.
    cbn [e_text] in *. rewrite length_app. lia.
Qed.
Lemma pstep_in cd host s s' j p : pstep cd host s s' -> In_resp (p_n s) j p -> In_resp (p_n s') j p.
Proof. intros S. destruct (pstep_moves _ _ _ _ S) as [->|M]; [auto|exact (moves_in _ _ _ _ _ M)]. Qed.
Lemma pstep_on cd host s s' : pstep cd host s s' -> PairFacts.RespOn (p_n s) (p_n s').
Proof. intros S. destruct (pstep_moves _ _ _ _ S) as [->|M]; [apply PairFacts.resp_refl|exact (PairFacts.moves_resp _ _ _ M)]. Qed.
Lemma con_trans a b c : COn a b -> COn b c -> COn a c.
Proof. intros A B k u Q. destruct (A _ _ Q) as (u' & Q' & U). destruct (B _ _ Q') as (u2 & Q2 & U2). exists u2. split; [exact Q2|exact (uon_trans _ _ _ U U2)]. Qed.

Section NGX.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Variables (h : nat -> mst) (M : nat).
Hypothesis H : History cd host h M.
Local Abbreviation Nx n k := (q_n (m_cl (h n) k)).
Local Abbreviation wrote n k := (length (texts (s_resp (q_n (m_cl (h n) k))))).
Lemma run_at n : n <= M -> mrun cd host (h n). Proof. exact (history_run cd host h M n H). Qed.
(** One step, as each client sees it. *)
Lemma step_at n : n < M -> exists k, Pstep (as_one (h n) k) (as_one (h (S n)) k) /\ Alone (h n) k (as_one (h (S n)) k) /\ h (S n) = after (h n) k (as_one (h (S n)) k) /\ forall k', k' <> k -> m_cl (h (S n)) k' = m_cl (h n) k'.
Proof.
  intros L. destruct (hi_step _ _ _ _ H n L) as (k & p' & A & B & Q). exists k.
  assert (P : as_one (h (S n)) k = p') by (rewrite Q; unfold as_one, after; cbn; rewrite Nat.eqb_refl; destruct p'; reflexivity). rewrite P. repeat (split; [assumption|]). intros k' N. rewrite Q. cbn. destruct (Nat.eqb_spec k' k); [congruence|reflexivity].
Qed.
Record Later (n n' : nat) : Prop := mkLater {
  la_con : COn (m_cs (h n)) (m_cs (h n'));
  la_who : forall c, More (m_who (h n) c) (m_who (h n') c);
  la_on : forall k, PairFacts.RespOn (Nx n k) (Nx n' k);
  la_in : forall k j p, In_resp (Nx n k) j p -> In_resp (Nx n' k) j p }.
Lemma later n n' : n <= n' -> n' <= M -> Later n n'.
Proof.
  induction 1 as [|n' Le IH]; intros K.
  - split; [apply con_refl|intros c; apply more_refl|intros k; apply PairFacts.resp_refl|auto].
  - destruct (IH ltac:(lia)) as [A B C D]. destruct (step_at n' ltac:(lia)) as (k & S & _ & Q & O). destruct (pstep_onward _ _ _ _ S) as (_ & Co & _). split.
    + exact (con_trans _ _ _ A Co).
    + intros c. eapply more_trans; [exact (B c)|]. rewrite Q. cbn. apply more_app.
    + intros k'. destruct (Nat.eq_dec k' k) as [->|N]; [|rewrite (O _ N); apply C]. destruct (C k) as [C1 C2 C3]. destruct (pstep_on _ _ _ _ S) as [D1 D2 D3]. cbn [as_one p_n] in *. split; [lia| |auto].
      intros m e X. destruct (C2 _ _ X) as (e' & X' & N1 & U1). destruct (D2 _ _ X') as (e2 & X2 & N2 & U2). exists e2. split; [exact X2|]. split; [congruence|]. intros Op. destruct (U1 Op) as (-> & V1). destruct (U2 Op) as (-> & V2). split; [reflexivity|congruence].
    + intros k' j p I. specialize (D _ _ _ I). destruct (Nat.eq_dec k' k) as [->|N]; [exact (pstep_in _ _ _ _ _ _ S D)|rewrite (O _ N); exact D].
Qed.
Lemma used_later n n' c u : n <= n' -> n' <= M -> nth_error (m_cs (h n)) c = Some u -> exists u', nth_error (m_cs (h n')) c = Some u' /\ u_used u <= u_used u'.
Proof.
  intros Le K Q. induction Le as [|n' Le IH]; [eauto|]. destruct (IH ltac:(lia)) as (v & Ev & Lv). destruct (step_at n' ltac:(lia)) as (k & S & _). destruct (ReuseAgree.used_grows _ _ _ _ _ _ S Ev) as (v' & Ev' & L'). exists v'. split; [exact Ev'|lia].
Qed.
(** From some client on, nothing has happened. *)
Lemma clients_end n : n <= M -> exists K, forall k, K <= k -> m_cl (h n) k = Cl s0 None [].
Proof.
  induction n as [|n IH]; intros Le; [exists 0; intros k _; rewrite (hi_start _ _ _ _ H); reflexivity|]. destruct (IH ltac:(lia)) as (K & A). destruct (step_at n ltac:(lia)) as (k & _ & _ & _ & O).
  exists (Nat.max K (S k)). intros k' L. rewrite O by lia. apply A. lia.
Qed.

(** ** What is on record *)
Section RECORD.
Variable Xb : Type.
Variable yo : Xb.
(** What the step takes that writes octet [p] for client [k]. *)
Definition written (k p n : nat) : bool := p <? wrote (S n) k.
Definition drawn_for (k p : nat) : option (list (nat * (Xb * nat))) := option_map (fun n => map (fun x => (fst x, (yo, snd (snd x)))) (drawn (as_one (h n) k) (as_one (h (S n)) k))) (PartWhole.first_at (written k p) M).
Definition noted (c j : nat) : option (nat * nat) := match nth_error (m_who (h M) c) j, nth_error (m_cs (h M)) c with
  | Some k, Some w => option_map (fun a => (k, a_no a)) (nth_error (u_att w) j) | _, _ => None end.
Lemma start_none k : wrote 0 k = 0. Proof. rewrite (hi_start _ _ _ _ H). reflexivity. Qed.
Lemma drawn_there k p : p < wrote M k -> exists n, n < M /\ wrote n k <= p < wrote (S n) k /\ Pstep (as_one (h n) k) (as_one (h (S n)) k) /\ Alone (h n) k (as_one (h (S n)) k) /\ h (S n) = after (h n) k (as_one (h (S n)) k) /\
  drawn_for k p = Some (map (fun x => (fst x, (yo, snd (snd x)))) (drawn (as_one (h n) k) (as_one (h (S n)) k))).
Proof.
  intros L. unfold drawn_for. destruct (PartWhole.first_at (written k p) M) as [n|] eqn:F.
  - apply PartWhole.first_some in F as (Ln & W & Nf). unfold written in W, Nf. apply Nat.ltb_lt in W. exists n. split; [exact Ln|].
    assert (Lo : wrote n k <= p). { destruct n as [|n]; [rewrite start_none; lia|]. specialize (Nf n ltac:(lia)). apply Nat.ltb_ge in Nf. exact Nf. }
    split; [lia|]. destruct (step_at n Ln) as (k' & S1 & S2 & S3 & O). destruct (Nat.eq_dec k k') as [->|N]; [auto|]. exfalso. rewrite (O _ N) in W. lia.
  - exfalso. pose proof (proj1 (PartWhole.first_none _ _) F) as Nf. destruct (Nat.eq_dec M 0) as [Z|Z]; [rewrite Z, start_none in L; lia|]. specialize (Nf (pred M) ltac:(lia)). unfold written in Nf. rewrite Nat.succ_pred in Nf by exact Z. apply Nat.ltb_ge in Nf. lia.
Qed.
End RECORD.

(** ** The connections, one by one *)
Variables (a b : L.engine).
Hypotheses (La : L.Lawful a) (St : Y.Steady a) (Lb : L.Lawful b).
Variables (w1 w2 : nat -> list (L.g_ev a)) (W : nat -> list (L.g_ev b)).
(** [w1]: up to where all that the client asks is asked, and nothing was
    written for it. *)
Record Client_seen (k : nat) : Prop := mkClientSeen {
  cs_run : L.g_run a (w1 k ++ w2 k);
  cs_good : L.g_good a (w1 k ++ w2 k);
  cs_quiet : forall x p, ~ L.Is_made (L.g_side a (w1 k)) x p;
  cs_first : forall i, L.Is_asked (L.g_side a (w1 k ++ w2 k)) i -> L.Is_asked (L.g_side a (w1 k)) i;
  (* a request that nginx has read is one that the client has asked *)
  cs_asked : forall i x, Asked host (Nx M k) i x -> L.Is_asked (L.g_side a (w1 k ++ w2 k)) i;
  (* what was written for the client is what nginx has written *)
  cs_made : forall x p, L.Is_made (L.g_side a (w1 k ++ w2 k)) x p -> p < wrote M k;
  (* and it is for the request that nginx has written it for *)
  cs_for : forall x p q i, Z_.s_for (L.g_side a (w1 k ++ w2 k)) x p q -> Z_.s_deeds (L.g_side a (w1 k ++ w2 k)) (E.Asked q i) -> exists j e, In_resp (Nx M k) j p /\ nth_error (s_resp (Nx M k)) j = Some e /\ e_no e = i }.
Record Server_seen (c : nat) (w : uconn) : Prop := mkServerSeen {
  ss_run : L.g_run b (W c);
  ss_good : L.g_good b (W c);
  ss_asked : forall j, L.Is_asked (L.g_side b (W c)) j -> j < length (u_att w);
  (* what nginx reads as its response number [r_for] is taken for that *)
  ss_reads : forall n u r q y, n <= M -> nth_error (m_cs (h n)) c = Some u -> In r (u_rd u) -> r_fin r = true -> Holds u r q -> Z_.s_takes (L.g_side b (W c)) y q (r_for r) /\ L.Is_asked (L.g_side b (W c)) (r_for r);
  ss_came : forall q y, q < u_used w -> L.g_came b (W c) y q }.
Hypothesis Cs : forall k, Client_seen k.
Hypothesis Ss : forall c w, nth_error (m_cs (h M)) c = Some w -> Server_seen c w.
Hypothesis Gb : L.g_good b [].
Hypothesis Ga : L.g_good a [].
(** A connection on which nothing was done has no desync. *)
Hypothesis Ea : ~ Z_.Desync_on (L.g_side a []).
Hypothesis Eb : ~ Z_.Desync_on (L.g_side b []).
Variable yo : L.g_X b.
Local Abbreviation N := (length (m_cs (h M))).
Definition recs (x : L.g_X (Y.many a)) (p : nat) : option (list (nat * (L.g_X b * nat))) := drawn_for (L.g_X b) yo (fst x) p.
Definition sends (c j : nat) : option (FvHttp.TROrigin.Origin nat) := option_map (fun q => FvHttp.TROrigin.ClientRequest (Y.code (fst q) (snd q))) (noted c j).
Definition all_of (K : nat) (w : nat -> list (L.g_ev a)) : list (L.g_ev (Y.many a)) := fam pair w K.
Definition join (K : nat) : list (L.jev (Y.many a) b) := multi (Y.many a) b recs sends (all_of K w1) W N (all_of K w2).
Lemma all_at K w k : Y.at_c k (all_of K w) = if k <? K then w k else []. Proof. apply fam_at. Qed.
Lemma both_at K k : Y.at_c k (all_of K w1 ++ all_of K w2) = if k <? K then w1 k ++ w2 k else [].
Proof. pose proof (Y.at_app k (all_of K w1) (all_of K w2)) as Q. etransitivity; [exact Q|]. rewrite !all_at. destruct (k <? K); reflexivity. Qed.

Lemma conn_there c : c < N -> exists w, nth_error (m_cs (h M)) c = Some w /\ Server_seen c w.
Proof. intros L. destruct (nth_error (m_cs (h M)) c) as [w|] eqn:Q; [eauto|]. apply nth_error_None in Q. lia. Qed.
(** What a step takes was there, and is what [PoolDraw] says. *)
Lemma took_there k p l c y q : p < wrote M k -> drawn_for (L.g_X b) yo k p = Some l -> In (c, (y, q)) l -> c < N /\ L.g_came b (W c) y q /\
  exists j e r x, In_resp (Nx M k) j p /\ nth_error (s_resp (Nx M k)) j = Some e /\ Z_.s_takes (L.g_side b (W c)) y q r /\ L.Is_asked (L.g_side b (W c)) r /\ noted c r = Some (k, x) /\ x = e_no e.
Proof.
  intros L D I. destruct (drawn_there (L.g_X b) yo k p L) as (n & Ln & Lp & S1 & S2 & S3 & D'). rewrite D in D'. injection D' as ->. apply in_map_iff in I as ((c0 & y0 & q0) & [= -> <- ->] & I).
  destruct (pool_drawn cd host _ _ _ _ _ _ _ (run_at n ltac:(lia)) S1 S2 Lp I) as (j & e & w & r & a0 & E1 & I1 & Q & Rm & Fi & Ho & Wh & At & No). cbn [as_one p_cs p_n] in E1, I1, Q.
  destruct (later (S n) M Ln (le_n _)) as [LC LW LR LI]. destruct (LC _ _ Q) as (w' & Q' & U). pose proof (Ss _ _ Q') as Se. split; [apply nth_error_Some; congruence|].
  destruct (ss_reads _ _ Se (S n) w r q yo Ln Q Rm Fi Ho) as (T1 & T2). split.
  - apply (ss_came _ _ Se). apply in_drawn in I. cbn [as_one p_cs] in I. unfold used_at in I. rewrite Q in I. destruct (used_later (S n) M c w Ln (le_n _) Q) as (v2 & Q2 & Lw). assert (v2 = w') as -> by congruence. lia.
  - destruct (PairFacts.ro_each _ _ (LR k) _ _ E1) as (e' & E' & N' & _). exists j, e', (r_for r), (a_no a0). split; [exact (LI _ _ _ I1)|]. split; [exact E'|]. split; [exact T1|]. split; [exact T2|]. split; [|congruence].
    rewrite <- S3 in Wh. unfold noted. rewrite (more_nth _ _ _ _ (LW c) Wh), Q', (more_nth _ _ _ _ (uo_att _ _ U) At). reflexivity.
Qed.
Lemma sent_there c j k i : c < N -> L.Is_asked (L.g_side b (W c)) j -> noted c j = Some (k, i) -> exists x, Asked host (Nx M k) i x.
Proof.
  intros L A Q. unfold noted in Q. destruct (nth_error (m_who (h M) c) j) as [k'|] eqn:Wh; [|discriminate Q]. destruct (nth_error (m_cs (h M)) c) as [w|] eqn:Cw; [|discriminate Q]. destruct (nth_error (u_att w) j) as [a0|] eqn:At; [|discriminate Q]. injection Q as -> <-.
  destruct (pool_request _ _ _ _ _ _ _ (run_at M (le_n _)) Cw At) as (k' & Wh' & R). assert (k' = k) as -> by congruence. eauto.
Qed.
Lemma noted_there c j : c < N -> L.Is_asked (L.g_side b (W c)) j -> exists q, noted c j = Some q.
Proof.
  intros L A. destruct (conn_there c L) as (w & Cw & Se). pose proof (ss_asked _ _ Se _ A) as Lj. unfold noted. rewrite Cw. destruct (nth_error (u_att w) j) as [a0|] eqn:At; [|apply nth_error_None in At; lia].
  destruct (pool_request _ _ _ _ _ _ _ (run_at M (le_n _)) Cw At) as (k & -> & _). cbn. eauto.
Qed.

Section K.
Variable K : nat.
Hypothesis Kq : forall k, K <= k -> m_cl (h M) k = Cl s0 None [].
Local Abbreviation t := (join K).
Lemma none_wrote k : K <= k -> wrote M k = 0. Proof. intros L. rewrite (Kq _ L). reflexivity. Qed.
Lemma inside k p : p < wrote M k -> k < K. Proof. intros L. destruct (Nat.lt_ge_cases k K) as [|Ge]; [assumption|]. rewrite (none_wrote _ Ge) in L. lia. Qed.
Lemma made_in x p : L.Is_made (L.g_side (Y.many a) (all_of K w1 ++ all_of K w2)) x p <-> L.Is_made (L.g_side a (Y.at_c (fst x) (all_of K w1 ++ all_of K w2))) (snd x) p.
Proof. apply (Y.made_all (fun k => L.g_side a (Y.at_c k (all_of K w1 ++ all_of K w2)))). Qed.
Lemma made_wrote x p : L.Is_made (L.g_side (Y.many a) (all_of K w1 ++ all_of K w2)) x p -> p < wrote M (fst x).
Proof. intros Md. apply made_in in Md. rewrite both_at in Md. destruct (fst x <? K); [exact (cs_made _ (Cs _) _ _ Md)|destruct (L.g_unmade_yet _ La _ _ Md)]. Qed.
Lemma join_ra : L.g_run (Y.many a) (all_of K w1 ++ all_of K w2).
Proof. intros k. rewrite both_at. destruct (k <? K); [exact (cs_run _ (Cs k))|exact (L.g_here _ La)]. Qed.
Lemma join_rb c : c < N -> L.g_run b (W c). Proof. intros L. destruct (conn_there c L) as (w & _ & Se). exact (ss_run _ _ Se). Qed.
Lemma join_quiet x p : ~ L.Is_made (L.g_side (Y.many a) (all_of K w1)) x p.
Proof. intros Md. apply (Y.made_all (fun k => L.g_side a (Y.at_c k (all_of K w1)))) in Md. rewrite all_at in Md. destruct (fst x <? K); [exact (cs_quiet _ (Cs _) _ _ Md)|exact (L.g_unmade_yet _ La _ _ Md)]. Qed.
Lemma join_first i : L.Is_asked (L.g_side (Y.many a) (all_of K w1 ++ all_of K w2)) i -> L.Is_asked (L.g_side (Y.many a) (all_of K w1)) i.
Proof.
  intros A. apply (Y.asked_all (fun k => L.g_side a (Y.at_c k (all_of K w1 ++ all_of K w2)))) in A. apply (Y.asked_all (fun k => L.g_side a (Y.at_c k (all_of K w1)))). rewrite both_at in A. rewrite all_at. destruct (fst (Y.who i) <? K); [exact (cs_first _ (Cs _) _ A)|exact A].
Qed.
Lemma join_came x p l c y q : L.Is_made (L.g_side (Y.many a) (all_of K w1 ++ all_of K w2)) x p -> recs x p = Some l -> In (c, (y, q)) l -> c < N /\ L.g_came b (W c) y q.
Proof. intros Md D I. destruct (took_there _ _ _ _ _ _ (made_wrote _ _ Md) D I) as (A & B & _). auto. Qed.
Lemma asked_inside k i x : Asked host (Nx M k) i x -> k < K.
Proof. intros (l & o & A & _). destruct (Nat.lt_ge_cases k K) as [|Ge]; [assumption|]. rewrite (Kq _ Ge) in A. cbn in A. destruct i; discriminate A. Qed.
Lemma join_for c j i : c < N -> L.Is_asked (L.g_side b (W c)) j -> sends c j = Some (FvHttp.TROrigin.ClientRequest i) -> L.Is_asked (L.g_side (Y.many a) (all_of K w1 ++ all_of K w2)) i.
Proof.
  intros L A Q. unfold sends in Q. destruct (noted c j) as [(k & i0)|] eqn:Nt; [|discriminate Q]. injection Q as <-. destruct (sent_there _ _ _ _ L A Nt) as (x & As).
  apply (Y.asked_all (fun k => L.g_side a (Y.at_c k (all_of K w1 ++ all_of K w2)))). cbn [fst snd]. rewrite Y.who_code. cbn [fst snd]. rewrite both_at, (proj2 (Nat.ltb_lt _ _) (asked_inside _ _ _ As)). exact (cs_asked _ (Cs k) _ _ As).
Qed.
Local Abbreviation Lm := (Y.many_lawful a La St).
Theorem join_jrun : L.JRun (Y.many a) b t.
Proof. exact (multi_run _ _ Lm Lb recs sends _ _ W N join_ra join_rb join_quiet join_first join_came join_for). Qed.
Lemma join_rec x p r : L.Rec_of (Y.many a) b t x p r <-> L.Is_made (L.g_side (Y.many a) (all_of K w1 ++ all_of K w2)) x p /\ r = recs x p.
Proof. exact (multi_rec _ _ Lm Lb recs sends _ _ W N join_ra join_rb join_quiet join_first join_came join_for x p r). Qed.
Lemma join_sent c j r : L.Sent_as (Y.many a) b t c j r <-> c < N /\ L.Is_asked (L.g_side b (W c)) j /\ r = sends c j.
Proof. exact (multi_sent _ _ Lm Lb recs sends _ _ W N join_ra join_rb join_quiet join_first join_came join_for c j r). Qed.
Lemma join_dn k : Y.at_c k (L.dn (Y.many a) b t) = if k <? K then w1 k ++ w2 k else [].
Proof. unfold join. rewrite multi_dn. apply both_at. Qed.
Lemma join_up c : L.ups (Y.many a) b c t = if c <? N then W c else []. Proof. apply multi_up. Qed.
Lemma join_record : L.On_record (Y.many a) b t.
Proof.
  split.
  - intros x p Q. apply join_rec in Q as (Md & Q). destruct (drawn_there (L.g_X b) yo _ _ (made_wrote _ _ Md)) as (n & _ & _ & _ & _ & _ & D). unfold recs in Q. congruence.
  - intros c j Q. apply join_sent in Q as (L & A & Q). destruct (noted_there _ _ L A) as (q & Nt). unfold sends in Q. rewrite Nt in Q. discriminate Q.
Qed.
Lemma join_goods : L.Goods (Y.many a) b t.
Proof.
  apply multi_goods; [|intros c L; destruct (conn_there c L) as (w & _ & Se); exact (ss_good _ _ Se)|exact Gb]. intros k. rewrite both_at. destruct (k <? K); [exact (cs_good _ (Cs k))|exact Ga].
Qed.
Theorem join_ledger : PoolRight.Ledger a b t.
Proof.
  intros k x p i c y q (q1 & Fo & As) (l & Rl & I). cbn beta in Fo, As. rewrite join_dn in Fo, As. apply join_rec in Rl as (Md & Q). symmetry in Q. pose proof (made_wrote _ _ Md) as Lp. cbn [fst] in Lp.
  rewrite (proj2 (Nat.ltb_lt _ _) (inside _ _ Lp)) in Fo, As. destruct (took_there _ _ _ _ _ _ Lp Q I) as (Lc & _ & j & e & r & v & I1 & E1 & T1 & T2 & Nt & ->).
  destruct (cs_for _ (Cs k) _ _ _ _ Fo As) as (j' & e' & I2 & E2 & <-). pose proof (same_resp _ _ _ _ I1 I2) as <-. assert (e' = e) as -> by congruence.
  exists r. split; [cbn beta; rewrite join_up, (proj2 (Nat.ltb_lt _ _) Lc); exact T1|]. apply join_sent. split; [exact Lc|]. split; [exact T2|]. unfold sends. rewrite Nt. reflexivity.
Qed.
(** IV1367 *)
Theorem join_sound : ~ L.Link_desync (Y.many a) b t <-> (forall k, k < K -> ~ Z_.Desync_on (L.g_side a (w1 k ++ w2 k))) /\ forall c, c < N -> ~ Z_.Desync_on (L.g_side b (W c)).
Proof.
  pose proof (Y.many_is a La St b Lb t join_jrun join_goods) as Is. split.
  - intros Nd. split.
    + intros k L X. apply Nd, Is. left. exists k. cbn beta. rewrite join_dn, (proj2 (Nat.ltb_lt _ _) L). exact X.
    + intros c L X. apply Nd, Is. right. left. exists c. cbn beta. rewrite join_up, (proj2 (Nat.ltb_lt _ _) L). exact X.
  - intros [Na Nb]. apply (PoolRight.ledger_safe a b La St Lb t join_jrun join_goods join_ledger).
    + intros k. rewrite join_dn. destruct (Nat.ltb_spec k K) as [L|L]; [exact (Na k L)|exact Ea].
    + intros c. rewrite join_up. destruct (Nat.ltb_spec c N) as [L|L]; [exact (Nb c L)|exact Eb].
Qed.
End K.
(** IV1366 *)
Theorem join_run : exists K t, L.JRun (Y.many a) b t /\ L.On_record (Y.many a) b t /\ L.Goods (Y.many a) b t /\
  (forall k, k < K -> Y.at_c k (L.dn (Y.many a) b t) = w1 k ++ w2 k) /\ (forall k, K <= k -> m_cl (h M) k = Cl s0 None [] /\ Y.at_c k (L.dn (Y.many a) b t) = []) /\
  ((forall c, c < N -> L.ups (Y.many a) b c t = W c) /\ forall c, N <= c -> L.ups (Y.many a) b c t = []) /\
  (forall k x p l, L.Rec_of (Y.many a) b t (k, x) p (Some l) -> drawn_for (L.g_X b) yo k p = Some l) /\
  (forall c j k i, Y.Sent_for a b t c j k i <-> c < N /\ L.Is_asked (L.g_side b (W c)) j /\ noted c j = Some (k, i)) /\
  PoolRight.Ledger a b t /\ (forall c j, ~ Y.Sent_own a b t c j) /\
  (~ L.Link_desync (Y.many a) b t <-> (forall k, k < K -> ~ Z_.Desync_on (L.g_side a (w1 k ++ w2 k))) /\ forall c, c < N -> ~ Z_.Desync_on (L.g_side b (W c))).
Proof.
  destruct (clients_end M (le_n _)) as (K & Kq). exists K, (join K). split; [exact (join_jrun K Kq)|]. split; [exact (join_record K Kq)|]. split; [exact (join_goods K)|].
  split; [intros k Lk; rewrite join_dn, (proj2 (Nat.ltb_lt _ _) Lk); reflexivity|]. split; [intros k Lk; split; [exact (Kq k Lk)|rewrite join_dn, (proj2 (Nat.ltb_ge _ _) Lk); reflexivity]|].
  split; [split; intros c Lc; rewrite join_up, ?(proj2 (Nat.ltb_lt _ _) Lc), ?(proj2 (Nat.ltb_ge _ _) Lc); reflexivity|]. split; [intros k x p l R; apply (join_rec K Kq) in R as (_ & Q); symmetry; exact Q|].
  split; [|split; [exact (join_ledger K Kq)|split; [|exact (join_sound K Kq)]]].
  2:{ intros c j So. apply (join_sent K Kq) in So as (_ & _ & Q). unfold sends in Q. destruct (noted c j); discriminate Q. }
  intros c j k i. unfold Y.Sent_for, L.snt_. rewrite (join_sent K Kq). unfold sends. split; intros (A & B & C); (split; [exact A|split; [exact B|]]).
  - destruct (noted c j) as [(k' & i')|]; [|discriminate C]. injection C as C. apply Y.code_one in C as [<- <-]. reflexivity.
  - rewrite C. reflexivity.
Qed.
End NGX.
