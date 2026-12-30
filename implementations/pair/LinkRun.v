(** * IV1253, IV1254 (file LinkRun): a history of an intermediary, as an
      execution of [TRLink.JRun]

    [h k] is the state at the moment [k] of a client, an intermediary and its
    servers.  At each moment every connection is looked at once ([moment]):
    first those to the servers, then that of the client.  With these events
    comes what [TRLink] puts on record: [sent k u j], what request [j] that is
    begun on connection [u] was sent for, and [took k p], what octet [p] that
    is made at [k] was taken from.

    - [links_run] (IV1253): this is an execution of [TRLink.JRun], for all
      [sent] and [took] for which a request is sent for one that the client
      has begun, and an octet is taken from one that has come.  So a wrong
      [sent] or [took] of the same history is an execution too;
    - [rec_at], [sent_at]: what is on record is what these two say at the
      moment at which the octet is made, or the request begun;
    - [links_right], [links_source] (IV1254): with [Chained] there is no
      desync, and each octet that the client uses for a request has its
      source on record, which is of a request sent for that very one.

    [Chained] is what is to be shown of a program: that all is on record;
    that the octets that were taken when an octet of response [i] was made
    are of the response that [i] was made from ([Source]); and that a request
    is sent for what the intermediary has it for ([Behalf]).  For nginx it is
    shown in [WholeLinks].

    No implementation is named here.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRCommon TROrigin TRDesync TRRelay TRLink TRLinkDuty.
From DMCommon Require Import Facts CommFacts.
From DMJoint Require Import PairSD.
From IVPair Require Import PairLined ConnSide ConnRun.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Lemma seq_S n : seq 0 (S n) = seq 0 n ++ [n]. Proof. rewrite <- Nat.add_1_r. apply seq_app. Qed.

Section RUN.
Variable S0 : Type.
Variables (says : S0 -> cfact -> Prop) (first : S0 -> Prop) (next : S0 -> S0 -> Prop) (allowed : S0 -> Prop) (okd oku : conn -> Prop).
Hypothesis Lin : forall l, Goes_on S0 first next allowed l -> Lined (told S0 says l).
Hypothesis Fir : forall l c, Goes_on S0 first next allowed l -> okd c \/ oku c -> Firm (told S0 says l) c.
Hypothesis Dask : forall s c j, (exists a z, says s (Put (Line c ToServer) j a z Complete true)) \/ ~ exists a z, says s (Put (Line c ToServer) j a z Complete true).
Hypothesis Dgen : forall s l n, says s (Generated l n) \/ ~ says s (Generated l n).
Local Abbreviation a := (conn_engine S0 says first next allowed okd).
Local Abbreviation b := (conn_engine S0 says first next allowed oku).
Lemma fir_d l c : Goes_on S0 first next allowed l -> okd c -> Firm (told S0 says l) c. Proof. auto. Qed.
Lemma fir_u l c : Goes_on S0 first next allowed l -> oku c -> Firm (told S0 says l) c. Proof. auto. Qed.
Local Abbreviation La := (conn_lawful S0 says first next allowed okd Lin fir_d Dask Dgen).
Local Abbreviation Lb := (conn_lawful S0 says first next allowed oku Lin fir_u Dask Dgen).

Variables (h : nat -> S0) (N : nat) (sent : nat -> nat -> nat -> option (Origin nat)) (took : nat -> nat -> option (list (nat * (unit * nat)))).
Definition moment (k : nat) : list (jev a b) := map (fun u => JUp a b u (Up u, h k) (sent k u)) (seq 0 N) ++ [JDn a b (Down, h k) (fun _ p => took k p)].
Definition links (n : nat) : list (jev a b) := flat_map moment (seq 0 n).
Definition look (c : conn) (n : nat) : list (conn * S0) := map (fun k => (c, h k)) (seq 0 n).
Definition seen (n : nat) : list S0 := map h (seq 0 n).
Local Abbreviation F n := (told S0 says (seen n)).
Lemma links_S n : links (S n) = links n ++ moment n.
Proof. unfold links. rewrite seq_S, flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma look_S c n : look c (S n) = look c n ++ [(c, h n)]. Proof. unfold look. now rewrite seq_S, map_app. Qed.
Lemma states_look c n : states S0 (look c n) = seen n. Proof. unfold states, look, seen. now rewrite map_map. Qed.
Lemma conn_look c n : 0 < n -> conn_of S0 (look c n) = c. Proof. destruct n; [lia|reflexivity]. Qed.
Lemma told_at n k f : F n k f <-> k < n /\ says (h k) f.
Proof.
  unfold told, seen. split.
  - intros (s & E & X). assert (K : k < n) by (assert (Y : k < length (map h (seq 0 n))) by (apply nth_error_Some; congruence); rewrite length_map, length_seq in Y; exact Y).
    split; [exact K|]. rewrite nth_error_map, (nth_error_nth' _ 0) in E by (rewrite length_seq; exact K). cbn in E. rewrite seq_nth in E by exact K. injection E as <-. exact X.
  - intros (K & X). exists (h k). split; [|exact X]. rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact K). cbn. now rewrite seq_nth.
Qed.

(** ** Which events are where *)
Local Abbreviation ups_part k l := (map (fun u => JUp a b u (Up u, h k) (sent k u)) l).
Lemma dn_part k l : dn a b (ups_part k l) = []. Proof. induction l; [reflexivity|assumption]. Qed.
Lemma ups_part_is k u n : ups a b u (ups_part k (seq 0 n)) = if u <? n then [(Up u, h k)] else [].
Proof.
  induction n as [|n IH]; [reflexivity|]. rewrite seq_S, map_app, ups_app, IH. cbn -[Nat.ltb Nat.eqb]. destruct (Nat.eqb_spec n u) as [->|Ne].
  - rewrite Nat.ltb_irrefl. replace (u <? S u) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity.
  - rewrite app_nil_r. destruct (Nat.ltb_spec u n), (Nat.ltb_spec u (S n)); try reflexivity; lia.
Qed.
Lemma dn_links n : dn a b (links n) = look Down n.
Proof. induction n as [|n IH]; [reflexivity|]. rewrite links_S, dn_app, IH, look_S. unfold moment. rewrite dn_app, dn_part. reflexivity. Qed.
Lemma ups_links u n : ups a b u (links n) = if u <? N then look (Up u) n else [].
Proof.
  induction n as [|n IH]; [now destruct (u <? N)|]. rewrite links_S, ups_app, IH. unfold moment. rewrite ups_app, ups_part_is. replace (ups a b u [JDn a b (Down, h n) (fun _ p => took n p)]) with (@nil (conn * S0)) by reflexivity. rewrite app_nil_r. destruct (u <? N); [now rewrite look_S|reflexivity].
Qed.
Lemma side_dn n : g_side a (dn a b (links n)) = conn_side (F n) Down.
Proof. rewrite dn_links. cbn [g_side conn_engine]. unfold read_side. rewrite states_look. destruct n; reflexivity. Qed.
Lemma side_up u n : u < N -> 0 < n -> g_side b (ups a b u (links n)) = conn_side (F n) (Up u).
Proof. intros U P. rewrite ups_links. apply Nat.ltb_lt in U. rewrite U. cbn [g_side conn_engine]. unfold read_side. rewrite states_look, conn_look by exact P. reflexivity. Qed.

(** Made, or asked, at the moment [k] and not before. *)
Definition Newly (says_ : S0 -> Prop) (k : nat) : Prop := says_ (h k) /\ forall k', k' < k -> ~ says_ (h k').
Lemma newly_one Q k k' : Newly Q k -> Newly Q k' -> k = k'.
Proof. intros [A B] [A' B']. destruct (Nat.lt_trichotomy k k') as [L|[E|L]]; [destruct (B' _ L A)|exact E|destruct (B _ L A')]. Qed.
Definition Made_at_ (p : nat) (s : S0) : Prop := says s (Generated to_client (S p)).
Definition Begun_at (u j : nat) (s : S0) : Prop := exists x z, says s (Put (Line (Up u) ToServer) j x z Complete true).

Variable M : nat.
Hypothesis Go : Goes_on S0 first next allowed (seen M).
Hypotheses (Od : okd Down) (Ou : forall u, oku (Up u)).
Lemma go_at n : n <= M -> Goes_on S0 first next allowed (seen n).
Proof. intros L. apply (goes_front S0 first next allowed (seen n) (map h (seq n (M - n)))). unfold seen. rewrite <- map_app. change (seq n (M - n)) with (seq (0 + n) (M - n)). rewrite <- seq_app. replace (n + (M - n)) with M by lia. exact Go. Qed.
Lemma look_run ok c n : ok c -> n <= M -> conn_run S0 first next allowed ok (look c n).
Proof.
  intros O L. split; [rewrite states_look; exact (go_at _ L)|]. intros e I. unfold look in I. apply in_map_iff in I as (k & <- & I). split; [|exact O]. cbn. apply in_seq in I. now rewrite conn_look by lia.
Qed.
Lemma made_look n x p : n <= M -> Is_made (g_side a (look Down n)) x p <-> exists k, k < n /\ Made_at_ p (h k).
Proof.
  intros L. cbn [g_side conn_engine]. rewrite (made_is S0 says first next allowed okd Lin fir_d _ x p (look_run _ Down n Od L)), states_look.
  assert (C : conn_of S0 (look Down n) = Down) by (destruct n; reflexivity). rewrite C. split; intros (k & X); exists k; apply told_at; exact X.
Qed.
Lemma asked_look u n j : Is_asked (g_side b (look (Up u) n)) j <-> exists k, k < n /\ Begun_at u j (h k).
Proof.
  cbn [g_side conn_engine]. rewrite (asked_is S0 says), states_look. destruct n as [|n].
  - split; [intros (k & x & z & X); apply told_at in X as (X & _); lia|intros (k & X & _); lia].
  - rewrite conn_look by lia. split; [intros (k & x & z & X); apply told_at in X as (K & X); exists k; split; [exact K|exists x, z; exact X]|intros (k & K & x & z & X); exists k, x, z; apply told_at; auto].
Qed.
Lemma new_made_at n x p : n < M -> New_made a (look Down n) (Down, h n) x p <-> Newly (Made_at_ p) n.
Proof.
  intros L. unfold New_made. rewrite <- look_S, !made_look by lia. split.
  - intros ((k & K & X) & No). assert (k = n) as -> by (destruct (Nat.eq_dec k n) as [E|Ne]; [exact E|destruct No; exists k; split; [lia|exact X]]). split; [exact X|]. intros k' K' X'. apply No. eauto.
  - intros (X & No). split; [exists n; auto|]. intros (k & K & X'). exact (No k K X').
Qed.
Lemma new_asked_at n u j : New_asked b (look (Up u) n) (Up u, h n) j <-> Newly (Begun_at u j) n.
Proof.
  unfold New_asked. rewrite <- look_S, !asked_look. split.
  - intros ((k & K & X) & No). assert (k = n) as -> by (destruct (Nat.eq_dec k n) as [E|Ne]; [exact E|destruct No; exists k; split; [lia|exact X]]). split; [exact X|]. intros k' K' X'. apply No. eauto.
  - intros (X & No). split; [exists n; auto|]. intros (k & K & X'). exact (No k K X').
Qed.

(** ** It is an execution *)
(** What [TRLink.JRun] asks of the two records, and no more. *)
Record Possible : Prop := mkPossible {
  po_sent : forall k u j i, k < M -> u < N -> sent k u j = Some (ClientRequest i) -> Newly (Begun_at u j) k -> exists k' x z, k' < k /\ says (h k') (Put from_client i x z Complete true);
  po_took : forall k p l u y q, k < M -> took k p = Some l -> In (u, (y, q)) l -> Newly (Made_at_ p) k -> u < N /\ exists k', k' <= k /\ says (h k') (Arrived (Line (Up u) ToClient) (S q)) }.
Hypothesis Po : Possible.
Lemma ups_run n i : n < M -> i <= N -> JRun a b (links n) -> JRun a b (links n ++ ups_part n (seq 0 i)).
Proof.
  intros L Li R. induction i as [|i IH]; [cbn; now rewrite app_nil_r|]. rewrite seq_S, map_app, app_assoc. cbn [map].
  assert (U : ups a b i (links n ++ ups_part n (seq 0 i)) = look (Up i) n).
  { rewrite ups_app, ups_part_is, ups_links, Nat.ltb_irrefl, app_nil_r. replace (i <? N) with true by (symmetry; apply Nat.ltb_lt; lia). reflexivity. }
  apply JR_up; [apply IH; lia|rewrite U, <- look_S; exact (look_run _ (Up i) (S n) (Ou i) ltac:(lia))|].
  intros j m Nw E. rewrite U in Nw. apply new_asked_at in Nw. rewrite dn_app, dn_part, app_nil_r, dn_links. destruct (po_sent Po n i j m L ltac:(lia) E Nw) as (k' & x & z & K & P).
  cbn [g_side conn_engine]. apply (asked_is S0 says). rewrite states_look, conn_look by lia. exists k', x, z. apply told_at. auto.
Qed.
(** IV1253 *)
Theorem links_run n : n <= M -> JRun a b (links n).
Proof.
  induction n as [|n IH]; intros L; [apply JR_here|]. rewrite links_S. unfold moment. rewrite app_assoc. apply JR_dn; [apply ups_run; [lia|lia|apply IH; lia]| |].
  - rewrite dn_app, dn_part, app_nil_r, dn_links, <- look_S. exact (look_run _ Down (S n) Od L).
  - intros x p l u y q Nw E I. rewrite dn_app, dn_part, app_nil_r, dn_links in Nw. apply new_made_at in Nw; [|lia]. destruct (po_took Po n p l u y q ltac:(lia) E I Nw) as (U & k' & K & A).
    rewrite ups_app, ups_part_is, ups_links. apply Nat.ltb_lt in U. rewrite U, <- look_S. cbn [g_came conn_engine]. rewrite states_look, conn_look by lia. exists k'. apply told_at. split; [lia|exact A].
Qed.
Lemma links_goods n : Goods a b (links n). Proof. split; [exact I|intros c; exact I]. Qed.

(** ** What is on record *)
Lemma snoc_split {A} (t1 : list A) e t2 t x : t ++ [x] = t1 ++ e :: t2 -> (t2 = [] /\ t = t1 /\ x = e) \/ exists w, t2 = w ++ [x] /\ t = t1 ++ e :: w.
Proof.
  destruct t2 as [|y t2 _] using rev_ind; intros E; [apply app_inj_tail in E as [-> ->]; auto|]. right. exists t2. rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> ->]. auto.
Qed.
Lemma rec_snoc t x p r e : Rec_of a b (t ++ [e]) x p r -> Rec_of a b t x p r \/ exists e0 ds, e = JDn a b e0 ds /\ New_made a (dn a b t) e0 x p /\ r = ds x p.
Proof. intros (t1 & e0 & ds & t2 & E & H & Q). apply snoc_split in E as [(_ & -> & ->)|(w & _ & ->)]; [right; eauto|left]. exists t1, e0, ds, w. auto. Qed.
Lemma sent_snoc t c j r e : Sent_as a b (t ++ [e]) c j r -> Sent_as a b t c j r \/ exists e0 o, e = JUp a b c e0 o /\ New_asked b (ups a b c t) e0 j /\ r = o j.
Proof. intros (t1 & e0 & ds & t2 & E & H & Q). apply snoc_split in E as [(_ & -> & ->)|(w & _ & ->)]; [right; eauto|left]. exists t1, e0, ds, w. auto. Qed.
Lemma rec_ups t x p r k l : Rec_of a b (t ++ ups_part k l) x p r -> Rec_of a b t x p r.
Proof. induction l as [|u l IH] using rev_ind; [cbn; now rewrite app_nil_r|]. rewrite map_app, app_assoc. intros H. apply rec_snoc in H as [H|(e0 & ds & E & _)]; [auto|discriminate E]. Qed.
Theorem rec_at n x p r : n <= M -> Rec_of a b (links n) x p r -> exists k, k < n /\ r = took k p /\ Newly (Made_at_ p) k.
Proof.
  induction n as [|n IH]; intros L H; [destruct H as (t1 & e & ds & t2 & E & _); destruct t1; discriminate E|]. rewrite links_S in H. unfold moment in H. rewrite app_assoc in H. apply rec_snoc in H as [H|(e0 & ds & E & Nw & Q)].
  - apply rec_ups in H. destruct (IH ltac:(lia) H) as (k & K & R). exists k. split; [lia|exact R].
  - injection E as <- <-. rewrite dn_app, dn_part, app_nil_r, dn_links in Nw. apply new_made_at in Nw; [|lia]. exists n. auto.
Qed.
Theorem sent_at n u j r : n <= M -> Sent_as a b (links n) u j r -> exists k, k < n /\ u < N /\ r = sent k u j /\ Newly (Begun_at u j) k.
Proof.
  induction n as [|n IH]; intros L H; [destruct H as (t1 & e & ds & t2 & E & _); destruct t1; discriminate E|]. rewrite links_S in H. unfold moment in H. rewrite app_assoc in H. apply sent_snoc in H as [H|(e0 & ds & E & _)]; [|discriminate E].
  assert (Pt : forall i, i <= N -> Sent_as a b (links n ++ ups_part n (seq 0 i)) u j r -> exists k, k < S n /\ u < N /\ r = sent k u j /\ Newly (Begun_at u j) k).
  { clear H. induction i as [|i IHi]; intros Li H; [cbn in H; rewrite app_nil_r in H; destruct (IH ltac:(lia) H) as (k & K & R); exists k; split; [lia|exact R]|].
    rewrite seq_S, map_app, app_assoc in H. apply sent_snoc in H as [H|(e0 & o & E & Nw & Q)]; [apply IHi; [lia|exact H]|]. injection E as <- <- <-.
    rewrite ups_app, ups_part_is, ups_links, Nat.ltb_irrefl, app_nil_r in Nw. replace (i <? N) with true in Nw by (symmetry; apply Nat.ltb_lt; lia). apply new_asked_at in Nw. exists n. repeat split; try lia; first [exact Q|apply Nw]. }
  exact (Pt N (le_n _) H).
Qed.

(** ** Nothing is wrong, and the source is there *)
Record Chained : Prop := mkChained {
  ch_took : forall k p, k < M -> Newly (Made_at_ p) k -> exists l, took k p = Some l /\ forall u y q, In (u, (y, q)) l -> exists i m x z g fin x' z' g' fin',
    says (h k) (Put to_client i x z g fin) /\ x <= p < z /\ says (h k) (Source i u m) /\ says (h k) (Got (Line (Up u) ToClient) m x' z' g' fin') /\ x' <= q < z';
  ch_sent : forall k u j, k < M -> u < N -> Newly (Begun_at u j) k -> exists i, sent k u j = Some (ClientRequest i) /\ says (h k) (Behalf u j i) }.
Hypothesis Ch : Chained.
Lemma links_record n : n <= M -> On_record a b (links n).
Proof.
  intros L. split.
  - intros x p H. apply rec_at in H as (k & K & E & Nw); [|exact L]. destruct (ch_took Ch k p ltac:(lia) Nw) as (l & Q & _). congruence.
  - intros u j H. apply sent_at in H as (k & K & U & E & Nw); [|exact L]. destruct (ch_sent Ch k u j ltac:(lia) U Nw) as (l & Q & _). congruence.
Qed.
Lemma links_drawn n : n <= M -> Drawn_right a b (links n).
Proof.
  intros L x p q i u y q' Fo As Dr. destruct x, y. pose proof (Lin _ (go_at _ L)) as Ln.
  destruct Dr as (l & Rl & Il). apply rec_at in Rl as (k & K & E & Nw); [|exact L]. pose proof (po_took Po k p l u tt q' ltac:(lia) (eq_sym E) Il Nw) as (U & _).
  destruct (ch_took Ch k p ltac:(lia) Nw) as (l' & Q & W). rewrite Q in E. injection E as ->. destruct (W _ _ _ Il) as (i1 & m & x1 & z1 & g1 & fin1 & x2 & z2 & g2 & fin2 & P1 & R1 & So & G2 & R2). clear W.
  rewrite side_dn in Fo, As. rewrite (side_up u n U ltac:(lia)). cbn [conn_side s_for s_deeds s_none] in *.
  assert (T : forall f, says (h k) f -> F n k f) by (intros f X; apply told_at; auto).
  destruct Fo as (k3 & i3 & j3 & x3 & I3 & A3 & S3 & ->). assert (i3 = i1) as -> by (apply (in_one _ Down Ln k3 k i3 i1 p I3); do 4 eexists; split; [exact (T _ P1)|exact R1]).
  apply asked_put in As as (k4 & x4 & z4 & [= <-] & P4). destruct (stands_ask _ Down (Fir _ Down (go_at _ L) (or_introl Od)) _ _ S3) as (k5 & z5 & P5).
  assert (j3 = i) as ->. { pose proof (li_some _ Ln _ _ _ _ _ _ _ P4). pose proof (li_some _ Ln _ _ _ _ _ _ _ P5). refine (same_number _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ x3 P5 P4 _ _); lia. }
  assert (Im : exists k', In_put (F n) (Up u) k' m q'). { destruct (li_got _ Ln _ _ _ _ _ _ _ (T _ G2)) as [(X & _)|(z' & g' & P & Le & _)]; [discriminate X|]. exists k. do 4 eexists. split; [exact P|]. lia. }
  destruct Im as (k6 & Im). split.
  - intros (k7 & i7 & I7 & No). assert (i7 = m) as -> by exact (in_one _ (Up u) Ln _ _ _ _ _ I7 Im). destruct I7 as (? & ? & ? & ? & P7 & _). destruct (li_gave _ Ln _ _ _ _ _ _ _ P7) as (j7 & A7). exact (No _ A7).
  - intros q1 j1 o (k7 & i7 & j7 & x7 & I7 & A7 & S7 & ->) As1 Sn. assert (i7 = m) as -> by exact (in_one _ (Up u) Ln _ _ _ _ _ I7 Im).
    apply asked_put in As1 as (k8 & x8 & z8 & [= <-] & P8). destruct (stands_ask _ (Up u) (Fir _ (Up u) (go_at _ L) (or_intror (Ou u))) _ _ S7) as (k9 & z9 & P9).
    assert (j7 = j1) as ->. { pose proof (li_some _ Ln _ _ _ _ _ _ _ P8). pose proof (li_some _ Ln _ _ _ _ _ _ _ P9). refine (same_number _ Ln _ _ _ _ _ _ _ _ _ _ _ _ _ x7 P9 P8 _ _); lia. }
    apply sent_at in Sn as (k10 & K10 & _ & E10 & Nw10); [|exact L]. destruct (ch_sent Ch k10 u j1 ltac:(lia) U Nw10) as (i10 & E11 & B10). rewrite E11 in E10. injection E10 as ->. f_equal.
    exact (li_chain _ Ln _ _ _ _ _ _ _ _ _ _ (T _ So) A7 (proj2 (told_at n k10 _) (conj K10 B10)) A3).
Qed.
(** IV1254 *)
Theorem links_right n : n <= M -> ~ Link_desync a b (links n).
Proof.
  intros L D. pose proof (links_run n L) as R. apply (link_is a b La Lb _ R (links_goods n)) in D as [D|[(u & D)|D]].
  - rewrite side_dn in D. exact (conn_right _ Down (Lin _ (go_at _ L)) (Fir _ Down (go_at _ L) (or_introl Od)) D).
  - exact (engine_quiet S0 says first next allowed oku Lin fir_u _ (jrun_up a b Lb _ u R) D).
  - exact (proj1 (drawn_is a b _) (links_drawn n L) D).
Qed.
Theorem links_core n : n <= M -> Core (Link_facts a b (links n)).
Proof. intros L. exact (proj2 (link_exact a b La Lb _ (links_run n L) (links_goods n)) (links_right n L)). Qed.
Theorem links_source n x p i : n <= M -> s_takes (g_side a (dn a b (links n))) x p i -> exists l, Rec_of a b (links n) x p (Some l) /\
  forall u y q, In (u, (y, q)) l -> exists q' j, s_for (g_side b (ups a b u (links n))) y q q' /\ s_deeds (g_side b (ups a b u (links n))) (Asked q' j) /\ snt_ a b (links n) u j (ClientRequest i).
Proof. intros L T. exact (link_source a b La Lb _ (links_run n L) (links_goods n) x p i (links_record n L) (links_right n L) T). Qed.
End RUN.
