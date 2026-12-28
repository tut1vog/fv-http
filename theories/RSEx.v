(** The correspondence between REF and HCC-X at work over HTTP/1.1.

    [two_gets_safe]: an execution of the closed system that HCC-X calls
    safe on both hops and between them.

    [refused_viol]: a message that a server refuses and answers is no read
    request in the extraction that came with HCC-X's own examples
    ([XOneH13.h1obs]); there the answer belongs to a request that nobody
    read, which is a conflict.  [cut_head_apart]: the REF system reaches
    such a state, with every machine keeping to HF.  On the records as this
    line of work reads them ([h1_seen]: a refused message is a request read
    of which nothing is known) the same execution is open, not in conflict.
    HCC-X itself is the same in both: what differs is what counts as a
    request that was read. *)
From Stdlib Require Import List Bool Arith Lia Strings.Byte.
From FvHttp Require Import Bytes Spec SpRun Response HFContext HFServerRead HFClientRead HFDuplex HFOctets HFSeq HFServerConn HFClientConn HFConn HFInterleave HFProxy HFMulti.
From FvHttp Require Import RefTransport RefDesk RefRelay RefRelayJoint RefClosed RefClosedEx.
From FvHttp Require XOneH1B XOneH1Ex XOneDec H1Ser RSer SMCore.
From FvHttp Require RefUser RefRelayConform RefRefusals RefLife XOneH13 HFTargetUri.
From FvHttp Require Import XOne XOneView XTwo RSLedger RSRows RSReads RSH1 RSRelay RSHops RSTwo RSVerdict.
Import ListNotations.
Set Default Goal Selector "!".

(** ** Two requests, two answers *)
Definition plainb q := fullb1 (req_view q) && match HFTargetUri.form_of (req_method q) (req_target q) with HFTargetUri.FOrigin => true | _ => false end &&
  match conn_options (req_fields q) with [] => true | _ => false end.
Lemma plainb_ok q : plainb q = true -> plain q.
Proof.
  unfold plainb. rewrite !andb_true_iff. intros [[F O] C]. split; [exact (fullb1_ok _ F)|]. split; [now destruct (HFTargetUri.form_of _ _)|]. destruct (conn_options _); [intros []|discriminate C].
Qed.
Definition answeredb y := forallb (fun p => plainb (snd p) && existsb (fun e => (fst e =? fst p) && (200 <=? rsp_status (snd e)) && (rsp_status (snd e) <? 300)) (c_got (side y))) (indexed (c_sent (side y))).
Lemma answeredb_ok y : answeredb y = true -> Answered y.
Proof.
  intros H i q N. unfold answeredb in H. rewrite forallb_forall in H. specialize (H _ (index_of _ _ _ N)). cbn [fst snd] in H. apply andb_true_iff in H as [P E]. split; [exact (plainb_ok _ P)|].
  apply existsb_exists in E as ([j r] & I & E). cbn [fst snd] in E. rewrite !andb_true_iff in E. destruct E as [[E1 E2] E3]. apply Nat.eqb_eq in E1. apply Nat.leb_le in E2. apply Nat.ltb_lt in E3. subst j. exists r. split; [exact I|split; assumption].
Qed.
Theorem two_gets_safe : exists svs w, behind played svs /\ RefRelayConform.relay_run (y_trace played) (y_relay played) w /\ TSafe J11 (both_hops (side played) w svs).
Proof.
  destruct two_gets_served as (U & C & _). apply (closed_safe _ _ U C); [apply answeredb_ok; vm_compute; reflexivity|]. unfold one_each. apply Nat.leb_le. vm_compute. reflexivity.
Qed.

(** ** A message refused, and an answer to nothing
    [refused_read]: a refused message is on the record as a request read,
    all of it unknown.  [idle_unread]: HF's own run in which the server
    gives a 408 having read nothing ([HFMultiEx.idle_crosses]) has no
    request on the server's record at all.  The two are apart on the record;
    the second is of a server that the REF system does not have
    ([k_late] is empty for the proxy and for the origin server), and it is
    not [Joined], so nothing that is proved here about REF speaks of it. *)
Theorem refused_read k s i st m : nth_error (s_log s) i = Some (Refused st m) -> exists x, In x (r (rqs (h1_seen k s))) /\ rk x = Some i /\ rs x = Some (0, i) /\ rv x = blank.
Proof.
  intros N. destruct (reads_in (into (server_book s)) (taken_line (i, Refused st m)) ((0, i), blank)) as (x & X & K & S & V); [apply taken_in; left; eauto|now left|]. exists x. auto.
Qed.
Theorem idle_unread : exists k s m, Steady HFMultiEx.cl2 HFMultiEx.origin_idle (k, s) /\ s_log s = [Idled m] /\ s_said s = [[HFMultiEx.r408]] /\ c_got k = [(0, HFMultiEx.r408)] /\
  r (rqs (h1_seen k s)) = [] /\ ~ Joined k s.
Proof.
  destruct HFMultiEx.idle_crosses as (k & s & m & Sy & _ & Lg & _ & Sd & _ & Sw & _ & _ & _ & Cg & Cm & _ & Lf & _ & Pr).
  exists k, s, m. split; [exact Sy|]. do 3 (split; [assumption|]). split; [|intros J; apply (jo_awake _ _ J 0 m); now rewrite Lg].
  assert (Md : begun s = false).
  { unfold begun. rewrite Pr. destruct (s_mode s) eqn:Md; try reflexivity. exfalso.
    pose proof (run_inv _ _ _ (fresh_inv _) (proj1 (proj2 (conn_ends _ _ _ _ (steady_run _ _ _ Sy))))) as V. pose proof (si_reads _ _ V) as Q. rewrite Lg, Md in Q. inversion Q. }
  cbn [h1_seen observed rqs r into server_book]. unfold begun_line. rewrite Md, Lg. reflexivity.
Qed.

(** ** A message refused, in the extraction that came with HCC-X *)
Lemma sr_in s x : In x (XOneH13.h1_sr s) <-> exists i q, nth_error (s_log s) i = Some (Took q) /\ x = Rd i (Some i) (Some (0, i)) (h1req XOneH13.cx1 q).
Proof.
  unfold XOneH13.h1_sr. rewrite in_flat_map. split.
  - intros ([i a] & I & J). apply indexed_nth in I. cbn [fst snd] in J. destruct a as [q|st m|m]; [destruct J as [<-|[]]; eauto|destruct J|destruct J].
  - intros (i & q & N & ->). exists (i, Took q). split; [exact (index_of _ _ _ N)|now left].
Qed.
Lemma sr_places s : NoDup (map rp (XOneH13.h1_sr s)).
Proof.
  unfold XOneH13.h1_sr. rewrite flat_map_map. apply nodup_indexed.
  - intros c [q|st m|m] _; cbn; repeat constructor. intros [].
  - intros c a c' a' x _ _ X Y. cbn [fst snd] in X, Y. destruct a, a'; cbn in X, Y; try contradiction; destruct X as [<-|[]], Y as [<-|[]]; reflexivity.
Qed.
Lemma sr_keys s : map (fun x => XOneH13.key0 (rk x)) (XOneH13.h1_sr s) = map rp (XOneH13.h1_sr s).
Proof. apply map_ext_in. intros x I. apply sr_in in I as (i & q & _ & ->). reflexivity. Qed.
Lemma zeros {A} (l : list A) : NoDup (map (fun p : nat * A => (0, fst p)) (indexed l)).
Proof. rewrite <- (map_map fst (fun n : nat => (0, n))), indexed_keys. apply Finite.Injective_map_NoDup; [intros a b; congruence|apply seq_NoDup]. Qed.
Theorem frozen_wf k s : WF (XOneH13.h1obs k s).
Proof.
  assert (Kw : forall k0, k0 < length (c_sent k) -> In k0 (wkeys (rqs (XOneH13.h1obs k s)))).
  { intros k0 L. apply in_wkeys. destruct (nth_error (c_sent k) k0) as [q|] eqn:Q; [|apply nth_error_None in Q; lia]. exists (Wr (0, k0) (Some k0) (h1req XOneH13.cx1 q)). split; [|reflexivity].
    apply (in_map (fun iq : nat * request => Wr (0, fst iq) (Some (fst iq)) (h1req XOneH13.cx1 (snd iq))) _ (k0, q)). exact (index_of _ _ _ Q). }
  assert (Kr : forall k0, In k0 (map rp (XOneH13.h1_sr s)) -> In k0 (rkeys (rqs (XOneH13.h1obs k s)))).
  { intros k0 I. apply in_map_iff in I as (x & <- & I). apply in_rkeys. exists x. split; [exact I|]. apply sr_in in I as (i & q & _ & ->). reflexivity. }
  split; [split; cbn [w r rqs XOneH13.h1obs]; [unfold XOneH13.h1_cw; rewrite map_map; apply zeros|apply sr_places]|].
  split; [split; cbn [w r rsp XOneH13.h1obs]; [unfold XOneH13.h1_sw; rewrite map_map; apply zeros|unfold XOneH13.h1_cr; rewrite map_map; cbn [rp]; rewrite indexed_keys; apply seq_NoDup]|].
  split.
  { split; [intros y0 Y; cbn [w rqs XOneH13.h1obs] in Y; apply in_map_iff in Y as (p & <- & _); discriminate|intros x X; cbn [r rqs XOneH13.h1obs] in X; apply sr_in in X as (i & q & _ & ->); discriminate]. }
  cbn [cq cr sq sr XOneH13.h1obs]. unfold XOneH13.h1_cq, XOneH13.h1_crs, XOneH13.h1_sq, XOneH13.h1_srs, StWF. rewrite !map_map. cbn [fst]. rewrite map_id, sr_keys.
  repeat split; try apply seq_NoDup; try apply sr_places; try exact Kr; intros k0 I; apply Kw; apply in_seq in I; lia.
Qed.
(** Whatever was refused, and whatever else is on the connection. *)
Theorem refused_viol k s i st m g : nth_error (s_log s) i = Some (Refused st m) -> nth_error (s_said s) i = Some g -> g <> [] ->
  Viol vok1 final1 (XOneH13.h1obs k s).
Proof.
  intros L G N. split; [apply frozen_wf|]. right. right. left. left. split; [reflexivity|]. exists i. split.
  - destruct g as [|r0 g]; [congruence|]. assert (I : In (i, r0) (XOneH13.said s)) by (apply in_flat_map; exists (i, r0 :: g); split; [exact (index_of _ _ _ G)|now left]).
    apply In_nth_error in I as (n & I). apply in_wkeys. eexists. split; [|shelve]. unfold XOneH13.h1obs. cbn [w rsp]. unfold XOneH13.h1_sw. apply in_map. exact (index_of _ _ _ I).
    Unshelve. reflexivity.
  - intros I. apply in_rkeys in I as (x & X & K). cbn [r rqs XOneH13.h1obs] in X. apply sr_in in X as (j & q & Q & ->). cbn in K. injection K as ->. congruence.
Qed.

(** The other extraction ([XOneH1Ex.h1b_of]) marks the server's record as
    incomplete when something was refused.  Once the client has read the
    answer, that does not help: it was written for no exchange and read for
    one. *)
Theorem refused_bounds_viol k s q st m r0 : c_sent k = [q] -> c_got k = [(0, r0)] -> s_log s = [Refused st m] -> s_said s = [[r0]] -> rsp_status r0 = st -> st <> 408 ->
  XOneH1B.HViol (XOneH1Ex.h1b_of k s).
Proof.
  intros Sk Gk L G S N.
  assert (E : XOneH1Ex.h1b_of k s = XOneH1B.HObs
    (XOneH1B.BDir [((0, length (H1Ser.ser q)), Some 0, XOneH1Ex.reqv q)] [] None true false)
    (XOneH1B.BDir [((0, length (RSer.rser r0)), None, XOneH1Ex.rspv None r0)] [((0, length (RSer.rser r0)), Some 0, XOneH1Ex.rspv (Some (req_method q)) r0)] None true true)
    [] (XOneH13.h1_cq k) (XOneH13.h1_crs k) [] [] FromHF FromHF (match c_mode k with MClosed => true | _ => false end)).
  { unfold XOneH1Ex.h1b_of, XOneH1Ex.took, XOneH13.said, XOneH1Ex.took_at. rewrite Sk, Gk, L, G. reflexivity. }
  assert (Self : forall n, XOneH1B.span_eqb (0, n) (0, n) = true) by (intros n; now apply XOneH1B.span_eqb_ok).
  assert (Cf : forall o, XOneH1B.hr o = XOneH1B.hr (XOneH1Ex.h1b_of k s) -> XOneH1B.HConflict0 o).
  { intros o Eo. left. right. left. left. unfold XOneH1B.xone. cbn [rsp]. rewrite Eo, E. exists (Rd 0 (Some 0) (Some (0, 0)) (XOneH1Ex.rspv (Some (req_method q)) r0)), (Wr (0, 0) None (XOneH1Ex.rspv None r0)).
    split; [|split; [now left|split; [reflexivity|discriminate]]]. cbn [r XOneH1B.xdir XOneH1B.br XOneH1B.hr XOneH1B.bw XOneH1B.bp app]. unfold XOneH1B.srcof, indexed. cbn [length seq combine map find fst snd XOneH1B.bsp XOneH1B.bkey XOneH1B.bval]. rewrite Self. now left. }
  assert (P1 : 0 < length (H1Ser.ser q)) by (unfold H1Ser.ser; rewrite !length_app; cbn [length]; lia).
  assert (P2 : 0 < length (RSer.rser r0)) by (unfold RSer.rser; rewrite length_app; cbn; lia).
  assert (Sq1 : forall n, 0 < n -> XOneH1B.Seq [(0, n)]).
  { intros n Pn. split; [intros i j A B; cbn in B; lia|]. intros [|j] A; cbn in *; lia. }
  split.
  - rewrite E. split; [|split; (split; [|split]); cbn; try apply Sq1; auto; try (intros p X; discriminate X)]. 2: { split; [intros i j A B|intros j B]; cbn in B; lia. }
    unfold XOneH1B.xone, XOneH13.h1_cq, XOneH13.h1_crs. rewrite Sk. cbn. apply XOneDec.wfb_ok. reflexivity.
  - split; [now apply Cf|]. intros k0 (pre & z & prew & y & _ & _ & _ & Bw & _ & _ & M & _). exfalso. rewrite E in Bw. cbn in Bw.
    assert (y = ((0, length (RSer.rser r0)), None, XOneH1Ex.rspv None r0)) as -> by (destruct prew as [|? [|? ?]]; [now injection Bw|discriminate Bw|discriminate Bw]).
    change (Some (H1Ser.dec (rsp_status r0)) = Some (H1Ser.dec 408)) in M. remember (H1Ser.dec 408) as d eqn:Ed. injection M as M. subst d. apply (f_equal decimal_value) in M. rewrite !(proj2 (H1Ser.dec_ok _)) in M. congruence.
Qed.

(** ** A server that answers what it could not read *)
Lemma req_head p x q z c : Req p x q z c -> exists rl fs x1, Head p x rl fs x1.
Proof. intros R. inversion R; subst; eauto. Qed.
Lemma bodying_head px lim lv x l q z : Sequence px lim lv x l (Bodying q) z -> exists rl fs x1, Head lenient_req x rl fs x1.
Proof.
  intros S. inversion S as [| |x0 q0 r0 c0 l0 m0 z0 R| |x0 st a r0 l0 m0 z0 _ Pb| | | |x0 q0 (x1 & H & _)]; subst; [exact (req_head _ _ _ _ _ R)| |eauto].
  destruct Pb as (m1 & t & minor & fs & x1 & b & tr & Hd & _). eauto.
Qed.
Lemma early_head c s : SRun c sfresh s -> s_pre s = [] \/ exists rl fs x1, Head lenient_req (s_all s) rl fs x1.
Proof.
  induction 1 as [|s s' R IH H]; [now left|]. pose proof (si_reads _ _ (run_inv _ _ _ (fresh_inv c) R)) as Sq. destruct H; cbn [s_pre s_all] in *; try exact IH; try (now left).
  - destruct IH as [P|(rl & fs & x1 & Hd)]; [now left|right]. destruct (head_cut _ _ _ _ _ Hd) as (u & -> & _ & G). exists rl, fs, (x1 ++ y). rewrite <- app_assoc. apply G.
  - right. match goal with M : s_mode s = Bodying _ |- _ => rewrite M in Sq end. exact (bodying_head _ _ _ _ _ _ _ Sq).
Qed.
Theorem headless c s : (forall x, ~ k_late c x) -> SRun c sfresh s -> (forall rl fs x1, ~ Head lenient_req (s_all s) rl fs x1) -> s_out s <> [] ->
  exists st m r, s_log s = [Refused st m] /\ s_said s = [[r]].
Proof.
  intros La R H O. destruct (early_head _ _ R) as [P|(rl & fs & x1 & X)]; [|destruct (H _ _ _ X)].
  pose proof (run_inv _ _ _ (fresh_inv c) R) as [Sq _ (k & u & U & Rp & _) _ _]. rewrite P in U. cbn in U. rewrite app_nil_r in U.
  assert (N : s_said s <> []).
  { intros E. rewrite E in Rp. assert (Z : u = []) by (clear - Rp; remember (@nil (list response)) as rs eqn:X; destruct Rp as [|l rs]; [reflexivity|destruct rs; discriminate X]). rewrite Z in U. apply app_eq_nil in U as [U _]. exact (O U). }
  assert (G : exists g, nth_error (s_said s) 0 = Some g) by (destruct (s_said s) as [|g l]; [congruence|exists g; reflexivity]). destruct G as (g & G).
  destruct (server_reply _ _ _ _ R G) as (a & v & k' & Na & Ra & _).
  assert (E : exists st m, s_log s = [Refused st m]).
  { inversion Sq as [x E1 E2|x E1 E2|x q r0 c0 l m z Rq|x q r0 c0 Rq|x st a0 r0 l m z _ Pb|x st a0 _ E1 E2|x st a0 _ E1 E2|x a0 E1 E2|x q (x1 & Hd & _)]; subst;
      try (rewrite <- E2 in Na; discriminate Na); try (rewrite <- E1 in Na; discriminate Na); eauto.
    - destruct (req_head _ _ _ _ _ Rq) as (? & ? & ? & X). destruct (H _ _ _ X).
    - destruct (req_head _ _ _ _ _ Rq) as (? & ? & ? & X). destruct (H _ _ _ X).
    - destruct Pb as (m1 & t & minor & fs & x1 & b & tr & X & _). destruct (H _ _ _ X).
    - exfalso. exact (never_idle _ _ La R 0 a0 ltac:(match goal with X : _ = s_log s |- _ => rewrite <- X end; reflexivity)).
    - destruct (H _ _ _ Hd). }
  destruct E as (st & m & E). rewrite E in Na. injection Na as <-. destruct Ra as (r0 & d & -> & _). exists st, m, r0. split; [exact E|].
  pose proof (replies_length _ _ _ _ Rp) as Ln. rewrite length_firstn, E in Ln. cbn [length] in Ln. destruct (s_said s) as [|g1 [|g2 l]]; [congruence|now injection G as ->|cbn in Ln; lia].
Qed.

(** ** The HEAD that breaks off *)
Theorem cut_head_apart : exists svs w, behind cut_head svs /\ RefRelayConform.relay_run (y_trace cut_head) (y_relay cut_head) w /\
  TGap J11 (both_hops (side cut_head) w svs) /\
  exists k, nth_error (w_ups w) 0 = Some (0, k) /\ let s := fst (server_at svs 0) in
    (exists st m r, s_log s = [Refused st m] /\ s_said s = [[r]]) /\ Open_ (h1_seen k s) /\ Viol vok1 final1 (XOneH13.h1obs k s).
Proof.
  destruct head_cut_short as (U & C & _). destruct (closed_stands _ _ U C) as (svs & w & S0). exists svs, w. pose proof S0 as S1. destruct (stands_joined _ _ _ S0) as (_ & _ & Up). destruct S0 as (B & R & _ & _ & Ds).
  split; [exact B|]. split; [exact R|].
  assert (E : map wire_of (w_ups w) = d_ups (shown (r_phase (y_relay cut_head)) (ledger (y_trace cut_head)))) by (rewrite <- (co_wires _ _ _ (RefRelayConform.rr_same _ _ _ R)); reflexivity).
  assert (K : exists k, nth_error (w_ups w) 0 = Some (0, k) /\ c_out k <> []).
  { destruct (w_ups w) as [|[i k] l]; [vm_compute in E; discriminate E|]. exists k. cbn [map wire_of fst snd] in E.
    assert (E0 : hd_error ((i, mkUp (c_out k) (c_all k) (c_end k)) :: map wire_of l) = hd_error (d_ups (shown (r_phase (y_relay cut_head)) (ledger (y_trace cut_head))))) by (rewrite <- E; reflexivity).
    set (d := hd_error (d_ups _)) in E0. vm_compute in d. subst d. cbn [hd_error] in E0. injection E0 as -> O _ _. split; [reflexivity|rewrite O; discriminate]. }
  destruct K as (k & N & Ok).
  assert (T : exists ev dk, nth_error (y_desks cut_head) 0 = Some (ev, dk) /\ in_of ev = [x48] /\ out_of ev <> []).
  { destruct (nth_error (y_desks cut_head) 0) as [[ev dk]|] eqn:N1; [|vm_compute in N1; discriminate N1]. exists ev, dk. split; [reflexivity|]. vm_compute in N1. injection N1 as <- <-. split; [reflexivity|discriminate]. }
  destruct T as (ev & dk & N1 & I1 & O1).
  destruct (nth_error svs 0) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; rewrite <- (be_count _ _ B) in N2; apply nth_lt in N1; lia].
  destruct (Ds _ _ _ _ _ N1 N2) as (_ & _ & A1 & A2). assert (Es : server_at svs 0 = (s, past)) by exact (nth_error_nth _ _ _ N2).
  destruct (Up _ _ _ N) as (Ju & J & _). rewrite Es in Ju, J. cbn [fst] in Ju, J. destruct (conn_ends _ _ _ _ Ju) as (Kr & Sr & _).
  assert (H : exists st m r, s_log s = [Refused st m] /\ s_said s = [[r]]).
  { apply (headless RefLife.origin _ (fun _ X => X) Sr); [|now rewrite A2]. rewrite A1, I1. intros rl fs x1 H. inversion H as [x x2 ? ? ? _ P|x c x2 ? ? ? P]; subst; vm_compute in P; discriminate P. }
  assert (Q : 0 < length (c_sent k)).
  { pose proof (ki_texts _ _ (krun_inv _ _ _ (cfresh_inv upc) Kr)) as Tx. destruct (c_sent k); [|cbn; lia]. exfalso. apply Ok. remember (c_out k ++ c_left k) as t eqn:X. destruct (c_out k); [reflexivity|]. rewrite X in Tx. inversion Tx. }
  assert (Nv : ~ Served k s).
  { intros V. destruct (V 0 Q) as ((q & T & _) & _). destruct H as (st & m & r0 & L & _). rewrite L in T. discriminate T. }
  split.
  - apply (stands_open _ _ _ S1). right. exists 0, 0, k. split; [exact N|]. unfold served_at. now rewrite Es.
  - exists k. split; [exact N|]. rewrite Es. cbn [fst]. split; [exact H|]. split.
    + destruct (h1_agrees _ _ J) as [Wf Nc]. split; [exact Wf|]. split; [exact Nc|]. intros Cm. apply Nv. apply (h1_verdict _ _ J). split; [split; [exact Wf|split; [exact Nc|exact Cm]]|split; reflexivity].
    + destruct H as (st & m & r0 & L & G). apply (refused_viol _ _ 0 st m [r0]); [now rewrite L|now rewrite G|discriminate].
Qed.

(** ** Whose answer it is
    The place that a message has in a book is where that end read or wrote
    it.  If the two ends disagree about the exchange, HCC-X sees it, and the
    contents do not matter: two answers alike to the last octet count as
    exchanged when they are. *)
Theorem crossed c s x y m m' : In x (into c) -> In m (msgs x) -> In y (out s) -> In m' (msgs y) -> fst m = fst m' -> key x <> key y -> Conflicts (observed c s).
Proof.
  intros X M Y M' E K. right. left. left. destruct (reads_in _ _ _ X M) as (r0 & R & Kr & Sr & _). exists r0, (Wr (fst m') (Some (key y)) (snd m')). split; [exact R|]. split; [apply in_writes; eauto|].
  split; [cbn [wi]; congruence|]. rewrite Kr. cbn [wk]. congruence.
Qed.
Theorem h1_crossed k s n i j r r' : nth_error (c_got k) n = Some (i, r) -> nth_error (tag 0 (vgroups s)) n = Some (j, r') -> i <> j -> i < length (c_sent k) -> Conflicts (h1_seen k s).
Proof.
  intros G T Ne L. destruct (tag_place _ _ _ _ _ T) as (h & g & _ & _ & Gg & _). apply nth_lt in Gg. rewrite Nat.sub_0_r in Gg.
  apply (crossed _ _ (heard_line k i) (said_line s j) ((0, n), h1rsp r) ((0, n), h1rsp r')); [apply in_map, in_seq; lia|exact (in_exchange 0 _ _ _ _ G)|apply in_map, in_seq; lia|exact (in_exchange 0 _ _ _ _ T)|reflexivity|exact Ne].
Qed.

(** ** Why a connection is not called safe
    [Unsettled]: what is missing for the [i]-th request.  None of it is a
    violation; after more of the same execution it may be there, but for a
    message refused and for a target that HCC-X has no name for. *)
Inductive Unsettled k s i : Prop :=
| U_unread : nth_error (s_log s) i = None -> Unsettled k s i
| U_refused a : nth_error (s_log s) i = Some a -> (forall q, a <> Took q) -> Unsettled k s i
| U_unnamed q : nth_error (s_log s) i = Some (Took q) -> ~ target_known q -> Unsettled k s i
| U_unsaid : has_final (nth i (vgroups s) []) = false -> Unsettled k s i
| U_unheard : has_final (got_of i (c_got k)) = false -> closed_down k = false -> Unsettled k s i.
Lemma known_dec q : target_known q \/ ~ target_known q.
Proof.
  destruct (fullb1 (req_view q)) eqn:F; [left; exact (fullb1_ok _ F)|right]. intros (_ & T & _). destruct (T eq_refl) as (t & x & E & C & I). cbn [vt h1req req_view] in E. injection E as <-.
  unfold fullb1, req_view, h1req in F. cbn [vm vrole vt vf vc vtr is_some andb] in F. unfold tident in F. rewrite C, I in F. discriminate F.
Qed.
Theorem open_causes k s : ~ Served k s -> exists i, i < length (c_sent k) /\ Unsettled k s i.
Proof.
  intros N. assert (D : forall n, n <= length (c_sent k) -> (exists i, i < length (c_sent k) /\ Unsettled k s i) \/ forall i, i < n ->
    (exists q, nth_error (s_log s) i = Some (Took q) /\ target_known q) /\ i < length (vgroups s) /\ (has_final (nth i (vgroups s) []) = true \/ RefWalk.shut (s_write s) = true) /\ (has_final (got_of i (c_got k)) = true \/ closed_down k = true)).
  { induction n as [|n IH]; intros L; [right; lia|]. destruct (IH ltac:(lia)) as [X|X]; [now left|].
    destruct (nth_error (s_log s) n) as [[q|st m|m]|] eqn:T; [|left; exists n; split; [lia|]; eapply U_refused; [exact T|discriminate]..|left; exists n; split; [lia|]; now apply U_unread].
    destruct (known_dec q) as [K|K]; [|left; exists n; split; [lia|]; exact (U_unnamed _ _ _ _ T K)].
    destruct (has_final (nth n (vgroups s) [])) eqn:F; [|left; exists n; split; [lia|]; now apply U_unsaid].
    destruct (has_final (got_of n (c_got k))) eqn:G; [|destruct (closed_down k) eqn:Cd; [|left; exists n; split; [lia|]; now apply U_unheard]].
    all: right; intros i Li; destruct (Nat.eq_dec i n) as [->|]; [|apply X; lia].
    all: split; [eauto|]; split; [destruct (Nat.lt_ge_cases n (length (vgroups s))) as [Z|Z]; [exact Z|rewrite nth_overflow in F by exact Z; discriminate F]|]; auto. }
  destruct (D _ (le_n _)) as [X|X]; [exact X|]. destruct (N X).
Qed.
(** Before anything is asked there is nothing to find fault with, and the
    verdict is empty. *)
Theorem nothing_asked k s : c_sent k = [] -> Served k s.
Proof. intros E i L. rewrite E in L. inversion L. Qed.
