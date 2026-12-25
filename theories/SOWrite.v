(** * SD-II-O, second round (file SOWrite): the writer's spans, from the client's record

    SD-II-O's first round read the reader's records off the server's run
    ([SOEvent]); the writer's spans were given as texts in each control.
    Here they are read off the client's own record of what it sends
    ([HFClientConn]): [c_sent] are the requests it has begun, and
    [c_out ++ c_left] their texts, [c_out] written and [c_left] still to
    be written ([HFClientConn.client_texts]).

    - [WSpans n qs v w]: [w] cuts the text [v] of the requests [qs] into
      one span per request, from offset [n].  On every client run there is
      exactly one such cut of the client's text ([client_wspans],
      [wspans_unique]), and its spans are the octets of the requests
      ([wspans_octets]) (SD352-E).
    - Three things are told apart (SD352-F): the requests registered
      ([c_sent], [length w]), the octets decided for them (the spans [w],
      up to [wend w = length (c_out ++ c_left)], [wend_text]) and the
      octets written ([c_out], a prefix of the decided text).
      [registered_unwritten], [written_undelivered]: on HF's runs the three
      differ.
    - [wfrec_run] (SD352-G): on every run of a whole connection, the
      client's spans and the server's messages satisfy all of
      [SNSource.WFrec]: both contiguous from 0 and non-empty, and nothing
      is read that was not written ([Within]).  SD-II-N had it as a
      premise; it is a theorem of HF.
    - [JR1e]: the boundary candidate [SOEvent.R1e] with the writer's spans
      taken from the client's record; [pipeline_jr1e] on HF's pipeline. *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFDuplex HFMulti HFMultiEx.
From FvHttp Require Import SMCore SNSource SOEvent.
Import ListNotations.

(** ** Spans of a text *)
Inductive WSpans : nat -> list request -> bytes -> list (nat * nat) -> Prop :=
| WS_nil n : WSpans n [] [] []
| WS_cons n q u c qs v w : ReqOctets strict u q c -> WSpans (n + length u) qs v w -> WSpans n (q :: qs) (u ++ v) ((n, n + length u) :: w).

Lemma texts_wspans qs v : Texts qs v -> forall n, exists w, WSpans n qs v w.
Proof.
  induction 1 as [|q u c qs v U _ IH]; intros n; [exists []; constructor|].
  destruct (IH (n + length u)) as (w & W). exists ((n, n + length u) :: w). exact (WS_cons _ _ _ _ _ _ _ U W).
Qed.

Lemma wspans_texts n qs v w : WSpans n qs v w -> Texts qs v.
Proof. induction 1; [constructor|exact (X_cons _ _ _ _ _ H IHWSpans)]. Qed.

Lemma req_octets_split u1 u2 q1 q2 c1 c2 v1 v2 : ReqOctets strict u1 q1 c1 -> ReqOctets strict u2 q2 c2 -> u1 ++ v1 = u2 ++ v2 -> u1 = u2 /\ v1 = v2.
Proof.
  intros [_ R1] [_ R2] E. pose proof (R1 v1) as X1. pose proof (R2 v2) as X2. rewrite E in X1.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ X1 X2) as [Ev _]. subst v2. apply app_inv_tail in E. split; [exact E|reflexivity].
Qed.

Theorem wspans_unique n qs v w1 w2 : WSpans n qs v w1 -> WSpans n qs v w2 -> w1 = w2.
Proof.
  intros W1. revert w2. induction W1 as [n|n q u c qs v w U W IH]; intros w2 W2; inversion W2 as [n'|n' q' u' c' qs' v' w' U' W' E1 E2 E3 E4]; subst; [reflexivity|].
  match goal with H : u' ++ v' = u ++ v |- _ => destruct (req_octets_split _ _ _ _ _ _ _ _ U U' (eq_sym H)) as [<- <-] end.
  rewrite (IH _ W'). reflexivity.
Qed.

Lemma wspans_len n qs v w : WSpans n qs v w -> length w = length qs.
Proof. induction 1; cbn; congruence. Qed.

Lemma wspans_first n qs v w : WSpans n qs v w -> 0 < length w -> fst (nth 0 w (0, 0)) = n.
Proof. destruct 1; cbn; [lia|reflexivity]. Qed.

Lemma wspans_next n qs v w : WSpans n qs v w -> forall j, S j < length w -> snd (nth j w (0, 0)) = fst (nth (S j) w (0, 0)).
Proof.
  induction 1 as [n|n q u c qs v w U W IH]; intros j L; cbn [length] in L; [lia|].
  destruct j as [|j]; cbn [nth].
  - destruct w as [|x w]; [cbn in L; lia|]. cbn [snd]. symmetry. exact (wspans_first _ _ _ _ W ltac:(cbn; lia)).
  - apply IH. lia.
Qed.

Theorem wspans_contig qs v w : WSpans 0 qs v w -> Contig w.
Proof. intros W. split; [exact (wspans_first _ _ _ _ W)|exact (wspans_next _ _ _ _ W)]. Qed.

Theorem wspans_nonempty n qs v w : WSpans n qs v w -> NonEmptyReads w.
Proof.
  induction 1 as [n|n q u c qs v w U W IH]; intros j L; cbn [length] in L; [lia|].
  destruct j as [|j]; cbn [nth fst snd]; [|apply IH; lia]. destruct U as [N _]. destruct u; [exfalso; exact (N eq_refl)|cbn; lia].
Qed.

Theorem wend_text n qs v w : WSpans n qs v w -> qs <> [] -> wend w = n + length v.
Proof.
  unfold wend. induction 1 as [n|n q u c qs v w U W IH]; intros N; [exfalso; exact (N eq_refl)|]. rewrite length_app.
  destruct qs as [|q' qs].
  - inversion W; subst. cbn. lia.
  - pose proof (wspans_len _ _ _ _ W) as Lw. destruct w as [|x w]; [cbn in Lw; discriminate Lw|].
    specialize (IH ltac:(discriminate)). cbn [length] in IH |- *. replace (S (S (length w)) - 1) with (S (length w)) by lia.
    replace (S (length w) - 1) with (length w) in IH by lia. cbn [nth] in IH |- *. rewrite IH. lia.
Qed.

(** Span [j] holds the octets of request [j]. *)
Theorem wspans_octets n qs v w j q : WSpans n qs v w -> nth_error qs j = Some q ->
  exists c, n <= fst (nth j w (0, 0)) /\ ReqOctets strict (firstn (snd (nth j w (0, 0)) - fst (nth j w (0, 0))) (skipn (fst (nth j w (0, 0)) - n) v)) q c.
Proof.
  intros W. revert j. induction W as [n|n q0 u c qs v w U W IH]; intros j N; [destruct j; discriminate N|].
  destruct j as [|j]; cbn [nth fst snd].
  - injection N as ->. exists c. split; [lia|]. rewrite Nat.sub_diag. cbn [skipn]. replace (n + length u - n) with (length u) by lia.
    rewrite firstn_app, Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r. exact U.
  - destruct (IH j N) as (c' & Le & O). exists c'. split; [lia|].
    replace (fst (nth j w (0, 0)) - n) with (length u + (fst (nth j w (0, 0)) - (n + length u))) by lia.
    rewrite skipn_app, skipn_all2 by lia. cbn [app]. replace (length u + (fst (nth j w (0, 0)) - (n + length u)) - length u) with (fst (nth j w (0, 0)) - (n + length u)) by lia.
    exact O.
Qed.

Lemma ws_one u q c : ReqOctets strict u q c -> WSpans 0 [q] u [(0, length u)].
Proof. intros U. pose proof (WS_cons 0 q u c [] [] [] U (WS_nil _)) as W. rewrite app_nil_r in W. exact W. Qed.
Lemma ws_two u q c : ReqOctets strict u q c -> WSpans 0 [q; q] (u ++ u) [(0, length u); (length u, length u + length u)].
Proof.
  intros U. pose proof (WS_cons (0 + length u) q u c [] [] [] U (WS_nil _)) as W1. rewrite app_nil_r in W1.
  exact (WS_cons 0 q u c [q] u _ U W1).
Qed.

(** ** SD352-E: the client's spans *)
Definition ctext (k : cconn) : bytes := c_out k ++ c_left k.

Theorem client_wspans c k : KRun c cfresh k -> exists w, WSpans 0 (c_sent k) (ctext k) w.
Proof. intros R. exact (texts_wspans _ _ (client_texts _ _ R) 0). Qed.

(** ** SD352-F: registered, decided, written *)
Theorem decided_written c k w : KRun c cfresh k -> WSpans 0 (c_sent k) (ctext k) w ->
  length w = length (c_sent k) /\ (c_sent k <> [] -> wend w = length (c_out k) + length (c_left k)) /\ length (c_out k) <= length (ctext k).
Proof.
  intros _ W. split; [exact (wspans_len _ _ _ _ W)|]. split; [intros N; rewrite (wend_text _ _ _ _ W N); unfold ctext; rewrite length_app; lia|].
  unfold ctext. rewrite length_app. lia.
Qed.

Lemma gq_octets : ReqOctets strict gu gq false.
Proof. split; [vm_compute; discriminate|]. intros z. exact (ser_roundtrip gq z ltac:(vm_compute; reflexivity)). Qed.

Definition k_reg : cconn := mkCconn [] [] EOpen [gq] [gq] [] [] gu MSend.

(** A request registered and its octets decided, none written. *)
Theorem registered_unwritten : KRun cl2 cfresh k_reg /\ WSpans 0 (c_sent k_reg) (ctext k_reg) [(0, length gu)] /\ c_out k_reg = [].
Proof.
  split; [exact (KR_step _ _ _ _ (KR_here _ _) (K_start cl2 cfresh gq gu false eq_refl eq_refl eq_refl gq_octets ltac:(discriminate) ltac:(reflexivity)))|].
  split; [|reflexivity]. exact (ws_one _ _ _ gq_octets).
Qed.

(** Written, not delivered: the client of [idle_crosses] wrote all of its
    request, the server received none of it. *)
Theorem written_undelivered : exists k s w, Steady cl2 origin_idle (k, s) /\ WSpans 0 (c_sent k) (ctext k) w /\
  w = [(0, length gu)] /\ c_out k = gu /\ s_all s = [].
Proof.
  destruct idle_crosses as (k & s & m & Sy & _ & _ & Al & _ & _ & _ & Sn & Co & _ & _ & _ & _ & Lf & _).
  pose proof (proj1 (conn_ends _ _ _ _ (steady_run _ _ _ Sy))) as Rk.
  destruct (client_wspans _ _ Rk) as (w & W). exists k, s, w. split; [exact Sy|]. split; [exact W|].
  split; [|split; assumption].
  assert (Lk : c_left k = []).
  { pose proof (client_texts _ _ Rk) as T. rewrite Sn, Co in T. inversion T as [|q u c0 qs v U T0 E1 E2]; subst.
    inversion T0; subst. rewrite app_nil_r in E2. rewrite <- (app_nil_r u) in E2.
    destruct (req_octets_split _ _ _ _ _ _ _ _ U gq_octets E2) as [_ E]. symmetry. exact E. }
  assert (W' : WSpans 0 (c_sent k) (ctext k) [(0, length gu)]).
  { unfold ctext. rewrite Sn, Co, Lk, app_nil_r. exact (ws_one _ _ _ gq_octets). }
  exact (wspans_unique _ _ _ _ _ W W').
Qed.

(** ** SD352-G: the whole of [WFrec] on HF's runs *)
Lemma msgs_in l x : In x (msgs l) -> In x (mspans l).
Proof. unfold msgs. intros I. apply filter_In in I. exact (proj1 I). Qed.

Theorem wfrec_run c d k s l w : JRun c d jfresh (k, s) -> TRun d sfresh l s -> WSpans 0 (c_sent k) (ctext k) w -> WFrec w (msgs l).
Proof.
  intros J T W. destruct (conn_ends _ _ _ _ J) as (Rk & Rs & (b & Eb) & _).
  destruct (msgs_wf _ _ _ T) as [Ct Ne].
  split; [exact (wspans_contig _ _ _ W)|]. split; [exact (wspans_nonempty _ _ _ _ W)|]. split; [exact Ct|]. split; [exact Ne|].
  intros j L. pose proof (spans_le _ _ _ T (nth j (msgs l) (0, 0)) (msgs_in _ _ (nth_In _ _ L))) as Le.
  destruct (run_in _ _ Rs) as (u & Eu). pose proof (pos_le s (ex_intro _ u Eu)) as P.
  assert (Lo : length (s_all s) <= length (c_out k)) by (rewrite Eb, length_app; lia).
  destruct (c_sent k) as [|q qs] eqn:Es.
  - exfalso. assert (Ec : ctext k = []) by (inversion W; auto). unfold ctext in Ec. apply app_eq_nil in Ec as [Eo _].
    rewrite Eo in Lo. cbn in Lo. assert (A : s_all s = []) by (destruct (s_all s); [reflexivity|cbn in Lo; lia]).
    rewrite (msgs_none _ _ _ T A) in L. cbn in L. lia.
  - rewrite (wend_text _ _ _ _ W ltac:(discriminate)). unfold ctext. rewrite length_app. lia.
Qed.

(** [JR1e k l]: [R1e] with the writer's spans those of the client's record. *)
Definition JR1e (k : cconn) (l : list sev) : Prop := forall w, WSpans 0 (c_sent k) (ctext k) w -> R1e w l.

Theorem jr1e_iff c k l w : KRun c cfresh k -> WSpans 0 (c_sent k) (ctext k) w -> (JR1e k l <-> R1e w l).
Proof. intros _ W. split; [intros J; exact (J w W)|intros R w' W'; rewrite <- (wspans_unique _ _ _ _ _ W W'); exact R]. Qed.

(** HF's pipeline: the client's own spans are those the first round gave by hand. *)
Theorem pipeline_wspans : WSpans 0 (c_sent two_k) (ctext two_k) [(0, length gu); (length gu, length gu + length gu)].
Proof. unfold ctext. cbn [c_sent c_out c_left two_k]. rewrite app_nil_r. exact (ws_two _ _ _ gq_octets). Qed.


(** ** The controls of the first round, with the client's own spans *)
From FvHttp Require Import SOCtl.

Theorem pipeline_jr1e : exists l, TRun origin2 sfresh l two_s /\ WSpans 0 (c_sent two_k) (ctext two_k) w2 /\
  JR1e two_k l /\ WFrec w2 (msgs l).
Proof.
  destruct pipeline_joint as (l & Sy & T & _ & _ & _ & _ & _ & _ & R1 & _). pose proof pipeline_wspans as W.
  pose proof (steady_run _ _ _ Sy) as J. exists l. split; [exact T|]. split; [exact W|].
  split; [exact (proj2 (jr1e_iff _ _ _ _ (proj1 (conn_ends _ _ _ _ J)) W) R1)|exact (wfrec_run _ _ _ _ _ _ J T W)].
Qed.

Theorem idle_jr1e : exists k s l, Steady cl2 origin_idle (k, s) /\ TRun origin_idle sfresh l s /\
  WSpans 0 (c_sent k) (ctext k) (w1 gu) /\ JR1e k l /\ WFrec (w1 gu) (msgs l) /\ c_out k = gu /\ s_all s = [].
Proof.
  destruct ctl_idle as (k & s & m & l & Sy & T & _ & Sn & _ & Co & Al & _ & _ & R1 & _).
  pose proof (steady_run _ _ _ Sy) as J. pose proof (proj1 (conn_ends _ _ _ _ J)) as Rk.
  destruct (client_wspans _ _ Rk) as (w & W).
  assert (Ew : w = w1 gu).
  { destruct written_undelivered as (k' & s' & w' & Sy' & W' & Ew' & _). unfold w1.
    (* the client's text is [gu]: its only request, written in full *)
    pose proof (client_texts _ _ Rk) as Tx. rewrite Sn, Co in Tx. inversion Tx as [|q u c0 qs v U T0 E1 E2]; subst.
    inversion T0; subst. rewrite app_nil_r in E2. rewrite <- (app_nil_r u) in E2.
    destruct (req_octets_split _ _ _ _ _ _ _ _ U gq_octets E2) as [_ Lk].
    assert (W1 : WSpans 0 (c_sent k) (ctext k) [(0, length gu)]) by (unfold ctext; rewrite Sn, Co, <- Lk, app_nil_r; exact (ws_one _ _ _ gq_octets)).
    exact (wspans_unique _ _ _ _ _ W W1). }
  subst w. exists k, s, l. split; [exact Sy|]. split; [exact T|]. split; [exact W|].
  split; [exact (proj2 (jr1e_iff _ _ _ _ Rk W) R1)|]. split; [exact (wfrec_run _ _ _ _ _ _ J T W)|]. auto.
Qed.
