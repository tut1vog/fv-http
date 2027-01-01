(** * FS84 to FS86 (file FactConn): the account of one connection against an
      execution of HF that has the same octets

    On one side is what the account of DELTA has of a connection, as
    [PartConn.Seen_so] reads it off: the numbers, ends, marks and grades are
    those of the program's own records.  On the other is any execution of the
    connection of HF on which the same octets are, as far as both have come
    ([Same_line]).  The execution is given; it is not made out of the
    account, and no mark, end, number or source of the account is asked to be
    on it.  What HF has of these is from its own reading ([FactRead]).

    - [Same_line]: the octets of the requests, the octets of the responses
      that are written, how many octets the client has read for whole
      messages, and if the server has closed;
    - [Own_tags]: the tags of [RRun] are those of HF's own books: an octet is
      made for the request that HF's server had it for, and used for the one
      that HF's client filed it for.  [FactRead.reads_source] has that the
      first is also the source in the server's book ([TRBook.bk_back]);
    - [Plain]: no change of protocol, and each response has an end of its own.
      That is asked only of what the octets do not tell: the text of a
      response that is not all written is chosen by the execution;
    - [conn_ask], [conn_taken] (FS84); [conn_give], [conn_cut], [conn_read]
      (FS85); [conn_source], [conn_used] (FS86): one fact after another;
    - [conn_seen]: so [FactSame.Seen22] holds, and [conn_fair] what is asked
      of the parts read.  So the three states are the same ([conn_states],
      FS87).

    No program is named here but for the shape of the record of responses.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require SpRun TRSafe TRCommon TRRelay TRLinks TRPledge QARead QABound TRShape TRNumber.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets TRBook TRHop TRDesync TRMade1 HSDInterp HSDH1 FSEnd FSEndEx FSCandState.
From DMCommon Require Import MsgText Facts CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMJoint Require Import RespAgree ReuseAgree PairFacts PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined GoodText ConnSide OverText PartRun PartSeen PartText PartConn.
From IVWhole Require Import FactRead FactSame.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Module D := DMNginx.NgxSide.
Module T := FvHttp.TRDesync.
Module O := DMNginx.NgxOrigin.

Section CONN.
Variables (F : nat -> cfact -> Prop) (u : conn) (M : nat) (qu : list (request * bytes)) (E : list D.out_ev).
Variables (n w0 m : nat) (sh : bool) (pa : option (nat * bool)).
Local Abbreviation up := (Line u ToServer).
Local Abbreviation back := (Line u ToClient).
Hypotheses (L : Lined F) (Fm : Firm F u) (So : Seen_so F u M qu E n w0 m sh pa).
(** What is on the line and what is closed stays so until [M]. *)
Hypothesis Now : forall k f, F k f -> (exists q, f = Written back q) \/ f = Shuts back -> F M f.
Lemma now_w k q : F k (Written back q) -> F M (Written back q). Proof. intros W. apply (Now _ _ W). eauto. Qed.
Lemma now_s k : F k (Shuts back) -> F M (Shuts back). Proof. intros W. apply (Now _ _ W). auto. Qed.
Local Abbreviation ms_ := (ms qu).

(** ** The record of the responses, as rows *)
(** The text of a record that is not whole goes on, in some way in which the
    response to that request can. *)
Definition Row_of (e : D.out_ev) (x : row) : Prop := r_no x = D.e_no e /\ r_fin x = D.e_final e /\ (exists w, r_text x = D.e_text e ++ w /\ (D.e_upto e = D.Whole -> w = []) /\ (D.e_upto e <> D.Whole -> w <> [])) /\ Ends_itself ms_ x.
Lemma row_there e : In e E -> exists x, Row_of e x.
Proof.
  intros I. destruct (so_fine _ _ _ _ _ _ _ _ _ _ So _ I) as (q & N & H). assert (Mt : ms_ (D.e_no e) = Some (req_method q)) by (rewrite nth_error_map in N; unfold ms; destruct (nth_error qu (D.e_no e)) as [x|]; [now injection N as <-|discriminate N]).
  destruct (D.e_final e) eqn:Fe.
  - destruct H as (r & w & Ok & Tn & Tx & W1 & W2). destruct (final_spells _ _ Ok Tn) as (x & k & R & St & _). exists (D.e_no e, D.e_text e ++ w, true). split; [reflexivity|]. split; [symmetry; exact Fe|]. split; [exists w; auto|].
    exists (req_method q), x, k. split; [exact Mt|]. split; [now rewrite Tx in R|]. cbn. pose proof (proj1 (O.ro_code _ Ok)) as Bc. rewrite <- St in Bc. symmetry. apply negb_true_iff. destruct (interim (rsp_status x)) eqn:Q; [|reflexivity]. apply interim_range in Q. lia.
  - destruct H as (Tx & W). destruct (hundred_spells (req_method q)) as (x & R & St & _). exists (D.e_no e, D.e_text e, false). split; [reflexivity|]. split; [symmetry; exact Fe|]. split; [exists []; rewrite app_nil_r; split; [reflexivity|split; [reflexivity|intros X; destruct (X W)]]|].
    exists (req_method q), x, CKeep. split; [exact Mt|]. split; [cbn; rewrite Tx; exact R|]. cbn. rewrite St. reflexivity.
Qed.
Lemma rows_there : exists l, Forall2 Row_of E l.
Proof. assert (G : forall E0, incl E0 E -> exists l, Forall2 Row_of E0 l); [|exact (G E (incl_refl _))]. induction E0 as [|e E0 IH]; intros I; [exists []; constructor|]. destruct (IH (fun x J => I x (or_intror J))) as (l & A). destruct (row_there e (I e (or_introl eq_refl))) as (x & B). exists (x :: l). constructor; assumption. Qed.
Section ROWS.
Variable l : list row.
Hypothesis Al : Forall2 Row_of E l.
Lemma rows_len : len l = len E. Proof. symmetry. exact (Forall2_length Al). Qed.
Lemma row_nth i e : nth_error E i = Some e -> exists x, nth_error l i = Some x /\ Row_of e x.
Proof. intros N. destruct (nth_error l i) as [x|] eqn:X; [|apply nth_error_None in X; rewrite rows_len in X; assert (i < len E) by (apply nth_error_Some; congruence); lia]. exists x. split; [reflexivity|]. exact (forall2_nth _ _ _ Al _ _ _ N X). Qed.
Lemma nth_row i x : nth_error l i = Some x -> exists e, nth_error E i = Some e /\ Row_of e x.
Proof. intros X. destruct (nth_error E i) as [e|] eqn:N; [|apply nth_error_None in N; rewrite <- rows_len in N; assert (i < len l) by (apply nth_error_Some; congruence); lia]. exists e. split; [reflexivity|]. exact (forall2_nth _ _ _ Al _ _ _ N X). Qed.
Lemma upto_step i e : nth_error E i = Some e -> upto E (S i) = upto E i + len (D.e_text e).
Proof. intros N. unfold upto. rewrite (NgxFacts.firstn_snoc _ _ _ N), NgxFacts.texts_app, length_app. unfold texts. cbn. now rewrite app_nil_r. Qed.
(** The places are the same, but for the end of one that is not whole. *)
Lemma off_is i : i < len E -> off l i = upto E i.
Proof.
  induction i as [|i IH]; intros Li; [reflexivity|]. destruct (nth_error E i) as [e|] eqn:N; [|apply nth_error_None in N; lia]. destruct (row_nth _ _ N) as (x & X & _ & _ & (w & Ex & W & _) & _).
  assert (Wh : D.e_upto e = D.Whole). { destruct (D.e_upto e) eqn:Q; try reflexivity; exfalso; pose proof (so_open _ _ _ _ _ _ _ _ _ _ So _ _ N ltac:(congruence)); lia. }
  rewrite (off_next _ _ _ X), (upto_step _ _ N), (IH ltac:(lia)), Ex, (W Wh), app_nil_r. reflexivity.
Qed.
Lemma off_end i e : nth_error E i = Some e -> upto E (S i) <= off l (S i) /\ (D.e_upto e = D.Whole -> off l (S i) = upto E (S i)) /\ (D.e_upto e <> D.Whole -> upto E (S i) < off l (S i) /\ w0 <= upto E (S i)).
Proof.
  intros N. assert (Li : i < len E) by (apply nth_error_Some; congruence). destruct (row_nth _ _ N) as (x & X & _ & _ & (w & Ex & W & W') & _). rewrite (off_next _ _ _ X), (upto_step _ _ N), (off_is _ Li), Ex, length_app. split; [lia|]. split.
  - intros Q. rewrite (W Q). cbn. lia.
  - intros Q. specialize (W' Q). split; [destruct w; [now destruct W'|cbn; lia]|]. rewrite <- (upto_step _ _ N), (so_open _ _ _ _ _ _ _ _ _ _ So _ _ N Q). unfold upto. rewrite firstn_all. exact (so_some _ _ _ _ _ _ _ _ _ _ So).
Qed.
Lemma rows_ok : Rows ms_ l.
Proof.
  split.
  - apply Forall_forall. intros x I. apply In_nth_error in I as (i & X). destruct (nth_row _ _ X) as (e & _ & _ & _ & _ & H). exact H.
  - assert (G : forall E0 l0 k, Forall2 Row_of E0 l0 -> (forall i e, nth_error E0 i = Some e -> D.e_no e = k + nfin (firstn i E0)) -> Numbers k l0).
    { intros E0 l0 k A. revert k. induction A as [|e x E0 l0 (A1 & A2 & _) _ IH]; intros k H; [exact I|]. split; [rewrite A1, (H 0 e eq_refl); unfold nfin; cbn; lia|]. rewrite A2. apply IH. intros i e' N. rewrite (H (S i) e' N). cbn [firstn]. change (e :: firstn i E0) with ([e] ++ firstn i E0). rewrite nfin_app. unfold nfin at 1. cbn. destruct (D.e_final e); cbn; lia. }
    apply (G E l 0 Al). intros i e N. exact (so_no _ _ _ _ _ _ _ _ _ _ So _ _ N).
Qed.
Lemma rows_go : exists z, r_all l = texts E ++ z.
Proof.
  assert (G : forall E0 l0, Forall2 Row_of E0 l0 -> (forall i e, nth_error E0 i = Some e -> D.e_upto e <> D.Whole -> S i = len E0) -> exists z, r_all l0 = texts E0 ++ z).
  { intros E0 l0 A. induction A as [|e x E0 l0 (_ & _ & (w & Ex & W & _) & _) A IH]; intros H; [exists []; reflexivity|]. change (r_all (x :: l0)) with (r_text x ++ r_all l0). change (texts (e :: E0)) with (D.e_text e ++ texts E0).
    destruct E0 as [|e' E0]; [inversion A; subst; exists w; unfold r_all; cbn; now rewrite !app_nil_r|]. destruct IH as (z & IH); [intros i e0 N Q; specialize (H (S i) e0 N Q); cbn in *; lia|].
    assert (Wh : D.e_upto e = D.Whole) by (destruct (D.e_upto e) eqn:Q; try reflexivity; specialize (H 0 e eq_refl ltac:(congruence)); cbn in H; lia). exists z. rewrite IH, Ex, (W Wh), app_nil_r, app_assoc. reflexivity. }
  apply (G E l Al). intros i e N Q. exact (so_open _ _ _ _ _ _ _ _ _ _ So _ _ N Q).
Qed.
Lemma rows_wire : exists z, r_all l = firstn w0 (texts E) ++ z.
Proof. destruct rows_go as (z & ->). exists (skipn w0 (texts E) ++ z). now rewrite app_assoc, firstn_skipn. Qed.
End ROWS.
Lemma wire_len : len (firstn w0 (texts E)) = w0. Proof. rewrite length_firstn. pose proof (so_some _ _ _ _ _ _ _ _ _ _ So). lia. Qed.
Lemma item_there i : i < len E -> exists e, nth_error E i = Some e.
Proof. intros Li. destruct (nth_error E i) as [e|] eqn:N; [eauto|]. apply nth_error_None in N. lia. Qed.
Lemma read_most : m <= len E /\ upto E m <= w0.
Proof.
  assert (Cm : m = 0 \/ exists m', m = S m') by (destruct m; eauto). destruct Cm as [Em|(m' & Em)]; [rewrite Em; split; [lia|unfold upto; cbn; lia]|]. destruct (so_reads _ _ _ _ _ _ _ _ _ _ So m' ltac:(lia)) as (k & a & z & fin & G).
  destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e & N & _ & _ & _ & Lz & Q). destruct (Q eq_refl) as (_ & ->). assert (m' < len E) by (apply nth_error_Some; congruence). rewrite Em. split; [lia|exact Lz].
Qed.

(** ** An execution of HF with the same octets *)
Variables (cc : ccfg) (sc : scfg) (t : list rev1) (b : cconn * sconn).
Local Abbreviation std := (QARead.std sc).
Local Abbreviation e := (TRMade1.conn t).
Record Same_line : Prop := mkSame {
  sl_sent : c_out (fst b) ++ c_left (fst b) = qtext qu;
  sl_wire : outs HFXOctets.ToClient e = firstn w0 (texts E);
  sl_read : kpos (fst b) = upto E m;
  sl_shut : In XsShut e <-> sh = true }.
Record Own_tags : Prop := mkTags {
  ot_made : Made_in_turn t;
  ot_used : forall p j, Takes t p j <-> Filed_as e p j }.
Record Plain : Prop := mkPlain {
  pl_stay : (forall x, In x (gives_ e) -> snd x = false) /\ forall x, In x (files_ e) -> snd x = false;
  pl_ends : forall g, In g (gens e) -> wrote_ e < stop g -> TRHop.Framed g }.
Hypotheses (R : RRun std cc sc t b) (Si : ServerIdled e) (Hh : H1 e) (Sl : Same_line) (Ot : Own_tags) (Pl : Plain).
Local Abbreviation X := (proj1 (QARead.run_std cc sc _ _) (rrun_x _ _ _ _ _ R)).
Local Abbreviation shape := (TRShape.run_shape _ _ _ _ _ (QABound.solid_std sc) (rrun_x _ _ _ _ _ R)).
Lemma strict_qu : Forall (fun x => exists cl, ReqOctets strict (snd x) (fst x) cl) qu.
Proof. apply Forall_forall. intros [q w] I. apply In_nth_error in I as (i & N). exact (so_tex _ _ _ _ _ _ _ _ _ _ So _ _ _ N). Qed.
Local Abbreviation Tx := strict_qu.
Lemma begins_is i : begins_at qu i = len (qtext (firstn i qu)). Proof. unfold begins_at, texts_of, qtext. now rewrite firstn_map. Qed.
Lemma wrote_w : wrote_ e = w0. Proof. unfold wrote_. rewrite (sl_wire Sl). exact wire_len. Qed.

(** *** FS84: the requests *)
Theorem conn_ask i a z : (exists k, F k (Put up i a z Complete true)) <-> exists y, nth_error (begun e) i = Some y /\ a = qi_at y /\ z = qi_at y + len (qi_text y).
Proof.
  rewrite (so_ask _ _ _ _ _ _ _ _ _ _ So). destruct (reads_requests _ _ _ _ X _ Tx (sl_sent Sl)) as (Lb & Rq). split.
  - intros (q & w & N & -> & ->). destruct (Rq _ _ _ N) as (y & Y & Et & Ea & _). exists y. split; [exact Y|]. rewrite Ea, Et, begins_is. auto.
  - intros (y & Y & -> & ->). destruct (begin_row _ _ _ _ X _ Tx (sl_sent Sl) _ _ Y) as (q & w & N & Ea & Et & _). exists q, w. split; [exact N|]. rewrite Ea, Et, begins_is. auto.
Qed.
(** Who it is: the same request, but for what RFC 9110 has no meaning for. *)
Theorem conn_same i q w : nth_error qu i = Some (q, w) -> exists y, nth_error (begun e) i = Some y /\ qi_text y = w /\ SpRun.req_sim q (qi_req y).
Proof. intros N. destruct (proj2 (reads_requests _ _ _ _ X _ Tx (sl_sent Sl)) _ _ _ N) as (y & Y & Et & _ & Sm). eauto. Qed.
Lemma hf_taken a z v : TRLinks.pledged_deeds std cc sc e (T.Got true a z v) -> In_request t a z v.
Proof.
  intros [H|(a0 & k & B & X0)].
  - inversion H as [d _ H0| |]; subst. inversion H0 as [| |t1 t2 a0 k f Et I| | | | | | | | |]; subst. assert (X1 : exists b1, XRun cc sc t1 b1) by (pose proof X as X0; rewrite Et in X0; destruct (xrun_split _ _ _ _ _ X0) as (b1 & X1 & _); eauto). destruct X1 as (b1 & X1).
    destruct (HSDBound.run_boundary _ _ _ _ X1 _ _ _ I) as (y & Iy & <- & Lk & Ek). apply In_nth_error in Iy as (i & Y). exists i, y. split; [rewrite Et, TRSafe.begun_app, nth_error_app1 by (apply nth_error_Some; congruence); exact Y|]. split; [reflexivity|]. split; [lia|]. intros V. rewrite (Ek V). reflexivity.
  - injection X0 as -> ->. destruct (reads_bound _ _ _ _ X _ Tx (sl_sent Sl) _ _ B) as (i & q & w & N & -> & ->). destruct (proj2 (reads_requests _ _ _ _ X _ Tx (sl_sent Sl)) _ _ _ N) as (y & Y & Et & Ea & _). exists i, y. rewrite Ea, Et. repeat split; auto.
Qed.
Lemma ac_taken a z v : Conn_deeds F u (T.Got ToServer a z v) -> In_request t a z v.
Proof.
  intros H. destruct (up_got F u Fm _ _ _ H) as (k & i & z' & P & Le & Ez). destruct (proj1 (conn_ask i a z') (ex_intro _ k P)) as (y & Y & -> & ->). exists i, y. auto.
Qed.
(** Request [i] is taken whole by the server of HF, by its own log: then it is
    request [i] of the account, and if that has it taken too, with the same
    beginning and end. *)
Theorem conn_taken i q a z k0 dd : In (XsTake i (Took q) a z k0 dd) e -> (exists k, F k (Put up i a z Complete true)) /\ (i < n -> exists k, (exists fin, F k (Got up i a z Complete fin)) \/ F k (Decided up i a z)).
Proof.
  intros I. destruct (reads_numbered _ _ _ _ X Si Hh _ Tx (sl_sent Sl) _ _ _ _ _ _ I) as (q' & w & N & -> & -> & _). destruct (proj2 (reads_requests _ _ _ _ X _ Tx (sl_sent Sl)) _ _ _ N) as (y & Y & Et & Ea & _).
  destruct (begin_row _ _ _ _ X _ Tx (sl_sent Sl) _ _ Y) as (q1 & w1 & N1 & _ & _ & Ez & _). assert (P : exists k, F k (Put up i (begins_at qu i) (begins_at qu (S i)) Complete true)) by (apply conn_ask; exists y; rewrite <- Ez, <- Ea; auto). split; [exact P|].
  intros Li. destruct (so_took _ _ _ _ _ _ _ _ _ _ So _ Li) as (k & a' & z' & T). assert (P' : exists k', F k' (Put up i a' z' Complete true)).
  { destruct T as [(fin & G)|Dc]; [destruct (fm_read F u Fm _ _ _ _ _ _ G) as (z2 & P2 & _ & _ & E2); rewrite <- (E2 eq_refl) in P2; eauto|exact (fm_bound F u Fm _ _ _ _ Dc)]. }
  destruct P as (k1 & P), P' as (k2 & P'). destruct (ask_one F u L _ _ _ _ _ _ _ P P') as (-> & ->). eauto.
Qed.

(** *** FS85: the responses *)
Section WITH.
Variable l : list row.
Hypothesis Al : Forall2 Row_of E l.
Local Abbreviation Ro := (rows_ok l Al).
Lemma ahead g s f : In (g, f, s) (gives_ e) -> ri_at g < w0 -> exists i e1 x, nth_error E i = Some e1 /\ nth_error l i = Some x /\ Row_of e1 x /\ D.e_no e1 = ri_group g /\ ri_at g = upto E i /\ (stop g <= w0 \/ off l (S i) <= w0 -> ri_text g = r_text x /\ f = D.e_final e1 /\ D.e_upto e1 = D.Whole /\ stop g = upto E (S i)).
Proof.
  intros I Lg. destruct (rows_wire l Al) as (z & Ez). rewrite <- wire_len in Lg. destruct (give_row _ _ _ _ X Si Hh _ Tx (sl_sent Sl) _ _ _ Ro Ez (sl_wire Sl) _ _ _ I Lg) as (i & x & Nx & No & Of & Q). rewrite wire_len in Q. destruct (nth_row l Al _ _ Nx) as (e1 & N & Rw). assert (Li : i < len E) by (apply nth_error_Some; congruence).
  exists i, e1, x. split; [exact N|]. split; [exact Nx|]. split; [exact Rw|]. pose proof Rw as (R1 & R2 & _). split; [congruence|]. split; [rewrite <- Of; exact (off_is l Al _ Li)|]. intros H. destruct (Q H) as (Q1 & Q2 & Q3). split; [auto|]. split; [congruence|]. destruct (off_end l Al _ _ N) as (_ & O1 & O2).
  assert (Wh : D.e_upto e1 = D.Whole). { destruct (D.e_upto e1) eqn:Up; try reflexivity; exfalso; destruct (O2 ltac:(congruence)); lia. } split; [exact Wh|]. rewrite Q3. exact (O1 Wh).
Qed.
Lemma behind i e1 : nth_error E i = Some e1 -> upto E i < w0 -> exists g f s x, In (g, f, s) (gives_ e) /\ nth_error l i = Some x /\ D.e_no e1 = ri_group g /\ ri_at g = upto E i /\ (stop g <= w0 \/ off l (S i) <= w0 -> f = D.e_final e1 /\ D.e_upto e1 = D.Whole /\ stop g = upto E (S i)) /\ Nat.min w0 (upto E (S i)) <= stop g.
Proof.
  intros N Lw. destruct (rows_wire l Al) as (z & Ez). assert (Li : i < len E) by (apply nth_error_Some; congruence). destruct (row_nth l Al _ _ N) as (x & Nx & Rw).
  destruct (row_give _ _ _ _ X Si Hh _ Tx (sl_sent Sl) _ _ _ Ro Ez (sl_wire Sl) _ _ Nx ltac:(rewrite wire_len, (off_is l Al _ Li); exact Lw)) as (g & f & s & I & No & Of & Q). rewrite wire_len in Q. exists g, f, s, x. split; [exact I|]. split; [exact Nx|]. pose proof Rw as (R1 & R2 & _). split; [congruence|]. split; [rewrite <- Of; exact (off_is l Al _ Li)|].
  destruct (off_end l Al _ _ N) as (O0 & O1 & O2).
  assert (K : stop g <= w0 \/ off l (S i) <= w0 -> f = D.e_final e1 /\ D.e_upto e1 = D.Whole /\ stop g = upto E (S i)).
  { intros H. destruct (Q H) as (Q1 & Q2 & Q3). split; [congruence|]. assert (Wh : D.e_upto e1 = D.Whole) by (destruct (D.e_upto e1) eqn:Up; try reflexivity; exfalso; destruct (O2 ltac:(congruence)); lia). split; [exact Wh|]. rewrite Q3. exact (O1 Wh). }
  split; [exact K|]. destruct (Nat.le_gt_cases (stop g) w0) as [Y|Y]; [destruct (K (or_introl Y)) as (_ & _ & ->)|]; lia.
Qed.
(** What the client read for whole messages. *)
Lemma filed_rows : (forall j a z f s, In (j, a, z, f, s) (files_ e) -> exists i e1, i < m /\ nth_error E i = Some e1 /\ j = D.e_no e1 /\ a = upto E i /\ z = upto E (S i) /\ f = D.e_final e1 /\ D.e_upto e1 = D.Whole) /\
  (forall i e1, i < m -> nth_error E i = Some e1 -> exists s, In (D.e_no e1, upto E i, upto E (S i), D.e_final e1, s) (files_ e)).
Proof.
  destruct (rows_wire l Al) as (z0 & Ez). destruct read_most as (Lm & Lw). assert (Om : off l m = upto E m).
  { destruct (Nat.lt_ge_cases m (len E)) as [Y|Y]; [exact (off_is l Al _ Y)|]. assert (Cm : m = 0 \/ exists m', m = S m') by (destruct m; eauto). destruct Cm as [Em|(m' & Em)]; [rewrite Em; reflexivity|]. destruct (item_there m' ltac:(lia)) as (e1 & N). rewrite Em. apply (proj1 (proj2 (off_end l Al _ _ N))).
    destruct (so_reads _ _ _ _ _ _ _ _ _ _ So m' ltac:(lia)) as (k & a & z & fin & G). destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e2 & N2 & _ & _ & _ & _ & Q). rewrite N in N2. injection N2 as <-. exact (proj1 (Q eq_refl)). }
  assert (Up : forall i e1, i < m -> nth_error E i = Some e1 -> D.e_upto e1 = D.Whole /\ off l (S i) = upto E (S i)).
  { intros i e1 Li N. destruct (so_reads _ _ _ _ _ _ _ _ _ _ So i Li) as (k & a & z & fin & G). destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e2 & N2 & _ & _ & _ & _ & Q). rewrite N in N2. injection N2 as <-. destruct (Q eq_refl) as (Wh & _). split; [exact Wh|]. exact (proj1 (proj2 (off_end l Al _ _ N)) Wh). }
  destruct (reads_files _ _ _ _ X Si Hh _ Tx (sl_sent Sl) _ _ _ Ro Ez (sl_wire Sl) m ltac:(rewrite (rows_len l Al); exact Lm) ltac:(rewrite wire_len, Om; exact Lw) ltac:(rewrite Om; exact (sl_read Sl))) as (A & B). split.
  - intros j a z f s I. destruct (A _ _ _ _ _ I) as (i & x & Li & Nx & -> & -> & -> & ->). destruct (nth_row l Al _ _ Nx) as (e1 & N & R1 & R2 & _). destruct (Up _ _ Li N) as (Wh & Eo). exists i, e1. rewrite (off_is l Al) by lia. auto 9.
  - intros i e1 Li N. destruct (row_nth l Al _ _ N) as (x & Nx & R1 & R2 & _). destruct (Up _ _ Li N) as (Wh & Eo). destruct (B _ _ Li Nx) as (s & I). exists s. rewrite <- R1, <- R2, <- Eo, <- (off_is l Al) by lia. exact I.
Qed.
End WITH.
Theorem conn_give g l0 s : In (g, l0, s) (gives_ e) -> ri_at g < w0 -> exists k i z gr fin, F k (Put back i (ri_at g) z gr fin) /\ F k (Written back (Nat.min (stop g) w0)) /\ Nat.min (stop g) w0 <= z /\ (stop g <= w0 -> gr = Complete /\ z = stop g) /\ (stop g <= w0 \/ Filed_from t (ri_at g) -> fin = l0).
Proof.
  intros I Lg. destruct rows_there as (l & Al). destruct (ahead l Al _ _ _ I Lg) as (i & e1 & x & N & Nx & _ & _ & Ea & Q). destruct (off_end l Al _ _ N) as (O0 & O1 & O2). destruct (so_has _ _ _ _ _ _ _ _ _ _ So _ _ N) as (P & _ & _).
  exists M, i, (upto E (S i)), (grade_of (D.e_upto e1)), (D.e_final e1). rewrite Ea. split; [exact P|]. split; [destruct (proj2 (so_wrote _ _ _ _ _ _ _ _ _ _ So (Nat.min (stop g) w0)) ltac:(lia)) as (k & W); exact (now_w _ _ W)|]. split; [|split].
  - destruct (D.e_upto e1) eqn:Up; [destruct (O2 ltac:(congruence)); lia| |destruct (O2 ltac:(congruence)); lia]. destruct (Nat.le_gt_cases (off l (S i)) w0) as [Y|Y]; [destruct (Q (or_intror Y)) as (_ & _ & _ & ->); lia|rewrite <- (O1 eq_refl); lia].
  - intros H. destruct (Q (or_introl H)) as (_ & _ & -> & ->). auto.
  - intros [H|(j & z & f & s0 & I0)]; [symmetry; exact (proj1 (proj2 (Q (or_introl H))))|]. destruct (proj1 (filed_rows l Al) _ _ _ _ _ I0) as (i' & e2 & Li & N2 & _ & Ea' & _ & _ & Wh).
    assert (i' = i) as ->. { assert (i < len E /\ i' < len E) as (A1 & A2) by (split; apply nth_error_Some; congruence). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i A1). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i' A2). destruct (Nat.lt_trichotomy i i') as [Y|[Y|Y]]; [pose proof (upto_le E (S i) i' Y); lia|auto|pose proof (upto_le E (S i') i Y); lia]. }
    rewrite N in N2. injection N2 as <-. destruct read_most as (_ & Lw). pose proof (upto_le E (S i) m Li). symmetry. apply Q. right. rewrite (O1 Wh). lia.
Qed.
Theorem conn_put k i a z g fin : F k (Put back i a z g fin) -> a < w0 -> exists x l0 s, In (x, l0, s) (gives_ e) /\ a = ri_at x /\ (z <= w0 -> g = Complete -> z = stop x) /\ Nat.min z w0 <= stop x /\ (stop x <= w0 \/ Filed_from t a -> l0 = fin).
Proof.
  intros P La. destruct rows_there as (l & Al). destruct (put_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ P) as (e1 & N & -> & -> & Lz & Ec). destruct (behind l Al _ _ N La) as (x & f & s & r0 & I & _ & _ & Ea & Q & Le). destruct (off_end l Al _ _ N) as (_ & O1 & _). exists x, f, s. split; [exact I|]. split; [auto|]. split; [|split; [lia|]].
  - intros H Eg. destruct (Ec Eg) as (Wh & ->). symmetry. apply Q. right. rewrite (O1 Wh). exact H.
  - intros H. destruct (conn_give _ _ _ I ltac:(lia)) as (k' & i' & z' & gr & fin' & P' & _ & _ & _ & Ef). rewrite Ea in P', Ef. rewrite <- (Ef H). destruct (put_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ P') as (e2 & N2 & Ea' & -> & _).
    assert (i' = i) as ->; [|congruence]. assert (i < len E /\ i' < len E) as (A1 & A2) by (split; apply nth_error_Some; congruence). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i A1). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i' A2). destruct (Nat.lt_trichotomy i i') as [Y|[Y|Y]]; [pose proof (upto_le E (S i) i' Y); lia|auto|pose proof (upto_le E (S i') i Y); lia].
Qed.
(** One that is not all written, and the server has closed: what is there is
    no whole response to that request.  The account has it as given up. *)
Theorem conn_cut g l0 s : In (g, l0, s) (gives_ e) -> In XsShut e -> ri_at g < w0 < stop g -> Is_cut by_request e g /\ exists k i z gr fin, Given_up F u k i (ri_at g) w0 z gr fin.
Proof.
  intros I Sh Lg. destruct rows_there as (l & Al). destruct (rows_wire l Al) as (z0 & Ez). split.
  - rewrite <- wire_len in Lg. destruct (front_row _ _ _ _ X Si Hh _ Tx (sl_sent Sl) _ _ _ (rows_ok l Al) Ez (sl_wire Sl) _ _ _ I Lg) as (i & x & y & Nx & No & _ & Ny & Ex). destruct (give_asked _ _ _ _ X Si _ Tx (sl_sent Sl) _ _ _ I) as (q & w & y0 & N & Y & Sm). exists y0. split; [exact Y|].
    pose proof (ro_text _ _ (rows_ok l Al)) as Fa. rewrite Forall_forall in Fa. destruct (Fa _ (nth_error_In _ _ Nx)) as (m0 & r & k & Em & U & _). unfold ms in Em. rewrite No, N in Em. injection Em as <-. rewrite <- (proj1 Sm). unfold TRHop.put_of. rewrite wrote_w. rewrite wire_len in Ex. rewrite Ex in U. exact (part_not _ _ _ _ _ U Ny).
  - destruct (ahead l Al _ _ _ I (proj1 Lg)) as (i & e1 & x & N & Nx & _ & _ & Ea & Q). destruct (off_end l Al _ _ N) as (O0 & O1 & O2). destruct (so_has _ _ _ _ _ _ _ _ _ _ So _ _ N) as (P & _ & _).
    assert (Wr : F M (Written back w0)) by (destruct (proj2 (so_wrote _ _ _ _ _ _ _ _ _ _ So w0) (le_n _)) as (k & W); exact (now_w _ _ W)).
    assert (Cl : F M (Shuts back)) by (destruct (proj2 (so_shut _ _ _ _ _ _ _ _ _ _ So) (proj1 (sl_shut Sl) Sh)) as (k & W); exact (now_s _ W)).
    exists M, i, (upto E (S i)), (grade_of (D.e_upto e1)), (D.e_final e1). rewrite Ea. unfold Given_up, Broke. split; [split; [exact P|]|].
    + destruct (D.e_upto e1) eqn:Up; cbn; [right; auto| |now left]. right. split; [exact Cl|]. right. intros W. assert (upto E (S i) <= w0) by (apply (so_wrote _ _ _ _ _ _ _ _ _ _ So); eauto). assert (Y : off l (S i) <= w0) by (rewrite (O1 eq_refl); assumption). destruct (Q (or_intror Y)) as (_ & _ & _ & Es). lia.
    + split; [exact Wr|]. split; [lia|]. destruct (D.e_upto e1) eqn:Up; [exact (proj2 (O2 ltac:(congruence)))| |exact (proj2 (O2 ltac:(congruence)))]. destruct (Nat.le_gt_cases w0 (upto E (S i))) as [Y|Y]; [exact Y|]. assert (Y' : off l (S i) <= w0) by (rewrite (O1 eq_refl); lia). destruct (Q (or_intror Y')) as (_ & _ & _ & Es). lia.
Qed.
Theorem conn_broke k i a n0 z g fin : Given_up F u k i a n0 z g fin -> ~ Filed_from t a.
Proof.
  intros (Br & W & L1 & L2) (j & z1 & f & s & I). destruct rows_there as (l & Al). destruct (proj1 (filed_rows l Al) _ _ _ _ _ I) as (i' & e2 & Li & N2 & _ & Ea' & _ & _ & Wh).
  destruct (put_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ (proj1 Br)) as (e1 & N & Ea & _).
  assert (i' = i) as ->. { assert (i < len E /\ i' < len E) as (A1 & A2) by (split; apply nth_error_Some; congruence). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i A1). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i' A2). destruct (Nat.lt_trichotomy i i') as [Y|[Y|Y]]; [pose proof (upto_le E (S i) i' Y); lia|auto|pose proof (upto_le E (S i') i Y); lia]. }
  rewrite N in N2. injection N2 as <-. destruct (so_has _ _ _ _ _ _ _ _ _ _ So _ _ N) as (P & _ & _). rewrite Wh in P. cbn in P. apply (li_broke F L _ _ _ _ _ _ _ _ _ _ _ Br P). destruct read_most as (_ & Lw). pose proof (upto_le E (S i) m Li).
  destruct (proj2 (so_wrote _ _ _ _ _ _ _ _ _ _ So (upto E (S i))) ltac:(lia)) as (k' & W'). exact (now_w _ _ W').
Qed.
Theorem conn_read a z f : (exists k i, F k (Got back i a z Complete f)) <-> exists j s, In (j, a, z, f, s) (files_ e).
Proof.
  destruct rows_there as (l & Al). destruct (filed_rows l Al) as (A & B). split.
  - intros (k & i & G). pose proof (so_read _ _ _ _ _ _ _ _ _ _ So _ _ _ _ _ G) as Li. destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e1 & N & -> & -> & _ & _ & Q). destruct (Q eq_refl) as (_ & ->). destruct (B _ _ Li N) as (s & I). eauto.
  - intros (j & s & I). destruct (A _ _ _ _ _ I) as (i & e1 & Li & N & _ & -> & -> & -> & _). destruct (so_reads _ _ _ _ _ _ _ _ _ _ So _ Li) as (k & a & z & fin & G). destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e2 & N2 & -> & -> & _ & _ & Q). rewrite N in N2. injection N2 as <-. destruct (Q eq_refl) as (_ & ->). eauto.
Qed.

(** *** FS86: source and use *)
Theorem conn_used p j : Takes t p j <-> exists k i a z f, F k (Got back i a z Complete f) /\ a <= p < z /\ F k (Paired u i j).
Proof.
  rewrite (ot_used Ot). destruct rows_there as (l & Al). destruct (filed_rows l Al) as (A & B). split.
  - intros (a & z & f & s & I & Lp). destruct (A _ _ _ _ _ I) as (i & e1 & Li & N & -> & -> & -> & -> & _). destruct (so_reads _ _ _ _ _ _ _ _ _ _ So _ Li) as (k & a & z & fin & G). destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e2 & N2 & -> & -> & _ & _ & Q). rewrite N in N2. injection N2 as <-. destruct (Q eq_refl) as (_ & ->).
    destruct (li_took F L _ _ _ _ _ _ _ G) as (j & Pr). rewrite (paired_no _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ Pr N) in Pr. exists k, i, (upto E i), (upto E (S i)), (D.e_final e1). auto.
  - intros (k & i & a & z & f & G & Lp & Pr). pose proof (so_read _ _ _ _ _ _ _ _ _ _ So _ _ _ _ _ G) as Li. destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e1 & N & -> & -> & _ & _ & Q). destruct (Q eq_refl) as (_ & ->). destruct (B _ _ Li N) as (s & I). rewrite (paired_no _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ Pr N). exists (upto E i), (upto E (S i)), (D.e_final e1), s. auto.
Qed.
Lemma octet_at p : p < w0 -> exists k, Octet t p k.
Proof. intros Lp. unfold Octet. destruct (nth_error (labels t) p) as [k|] eqn:N; [eauto|]. apply nth_error_None in N. rewrite (labels_len _ _ _ _ _ R), wrote_w in N. lia. Qed.
Theorem conn_source p j : p < w0 -> ((exists k i, In_put F u k i p /\ F k (Answer u i j)) <-> exists k, Octet t p k /\ Right t k j).
Proof.
  intros Lp. destruct rows_there as (l & Al). split.
  - intros (k & i & (a & z & g & fin & P & Lq) & An). destruct (put_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ P) as (e1 & N & -> & _ & Lz & _). destruct (behind l Al _ _ N ltac:(lia)) as (x & f & s & r0 & I & _ & No & Ea & _ & Le). destruct (octet_at _ Lp) as (o & O). exists o. split; [exact O|].
    rewrite (li_answer F L _ _ _ _ _ _ An (proj1 (proj2 (so_has _ _ _ _ _ _ _ _ _ _ So _ _ N)))), No. apply (ot_made Ot p o x O (gives_in _ _ _ _ I)). lia.
  - intros (o & O & Rt). destruct (TRShape.sh_at no_for _ shape p ltac:(rewrite wrote_w; exact Lp)) as (g & f & s & I & Lg). pose proof (ot_made Ot p o g O (gives_in _ _ _ _ I) Lg) as Rt'. unfold Right in Rt, Rt'. rewrite Rt in Rt'. injection Rt' as ->.
    destruct (conn_give _ _ _ I ltac:(lia)) as (k & i & z & gr & fin & P & _ & Lz & _). destruct (li_gave F L _ _ _ _ _ _ _ P) as (j & An). exists k, i. split; [exists (ri_at g), z, gr, fin; split; [exact P|lia]|].
    destruct (put_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ P) as (e1 & N & Ea & _). destruct (behind l Al _ _ N ltac:(lia)) as (x & f' & s' & r0 & I' & _ & No & Ea' & _). assert (X0 : (x, f', s') = (g, f, s)) by (apply (TRShape.sh_give _ shape _ _ I' I); cbn; congruence). injection X0 as -> _ _.
    rewrite <- No. rewrite (li_answer F L _ _ _ _ _ _ An (proj1 (proj2 (so_has _ _ _ _ _ _ _ _ _ _ So _ _ N)))) in An. exact An.
Qed.
Lemma stands_at j a : Stands F u j a -> exists y, nth_error (begun e) j = Some y /\ a = qi_at y.
Proof. intros (k & z & g & fin & G). destruct (fm_read F u Fm _ _ _ _ _ _ G) as (z' & P & _). destruct (proj1 (conn_ask j a z') (ex_intro _ k P)) as (y & Y & Ea & _). eauto. Qed.
Lemma no_none p : ~ Made_none t tt p.
Proof.
  intros (k & O & N). assert (Lp : p < wrote_ e) by (rewrite <- (labels_len _ _ _ _ _ R); apply nth_error_Some; unfold Octet in O; congruence). destruct (TRShape.sh_at no_for _ shape p Lp) as (g & f & s & I & Lg). pose proof (ot_made Ot p k g O (gives_in _ _ _ _ I) Lg) as Rt. unfold Right in Rt. congruence.
Qed.

(** ** All of it *)
Theorem conn_seen : Seen22 std cc sc F u t.
Proof.
  constructor; try rewrite !wrote_w.
  - exact conn_ask.
  - intros a z v H. right. exact (hf_taken _ _ _ H).
  - intros a z v H. right. exact (ac_taken _ _ _ H).
  - exact conn_give.
  - exact conn_put.
  - apply (so_wrote _ _ _ _ _ _ _ _ _ _ So).
  - rewrite (so_shut _ _ _ _ _ _ _ _ _ _ So). symmetry. exact (sl_shut Sl).
  - exact conn_cut.
  - intros. right. eapply conn_broke. eassumption.
  - exact conn_read.
  - exact conn_used.
  - exact conn_source.
  - intros p j a Lp (k & i & _ & An). split; [apply stands_at|]. intros (y & Y & ->). destruct (fm_stands F u Fm _ _ _ An) as (q & St). destruct (stands_at _ _ St) as (y' & Y' & Ea). rewrite Y in Y'. injection Y' as <-. now rewrite <- Ea.
  - split; [exact no_none|]. intros p (k & i & (a & z & g & fin & P & _) & N). destruct (li_gave F L _ _ _ _ _ _ _ P) as (j & An). exact (N _ An).
  - intros g f s I. split; [|exact (proj1 (pl_stay Pl) _ I)]. destruct (Nat.le_gt_cases (stop g) (wrote_ e)) as [Y|Y]; [|exact (pl_ends Pl _ (gives_in _ _ _ _ I) Y)].
    destruct rows_there as (l & Al). pose proof (TRShape.sh_some no_for TRMade1.no_none _ shape _ (gives_in _ _ _ _ I)) as Ls. rewrite wrote_w in Y. destruct (rows_wire l Al) as (z0 & Ez).
    destruct (give_row _ _ _ _ X Si Hh _ Tx (sl_sent Sl) _ _ _ (rows_ok l Al) Ez (sl_wire Sl) _ _ _ I ltac:(rewrite wire_len; lia)) as (i & x & Nx & No & _ & Q). rewrite wire_len in Q. destruct (Q (or_introl Y)) as (Et & _ & _).
    pose proof (ro_text _ _ (rows_ok l Al)) as Fa. rewrite Forall_forall in Fa. destruct (Fa _ (nth_error_In _ _ Nx)) as (m0 & r & k & Em & U & _). rewrite Et in U. exact (whole_framed _ _ _ _ X Si Hh _ Tx (sl_sent Sl) _ _ _ _ _ _ I ltac:(rewrite <- No; exact Em) U).
  - intros j a z f s I. exact (proj2 (pl_stay Pl) _ I).
  - exact (conn_sourced F u L Fm).
Qed.
Theorem conn_fair : Read_fair F u t.
Proof.
  intros k i a z g f G Lz. destruct (got_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ G) as (e1 & N & -> & -> & L1 & L2 & _). assert (Cg : g = Complete \/ g <> Complete) by (destruct g; [right|left|right]; congruence). destruct Cg as [Cg|_]; [now left|right].
  destruct rows_there as (l & Al). destruct (behind l Al _ _ N ltac:(lia)) as (x & f & s & r0 & I & _ & _ & Ea & _ & Le). split; [exists x, f, s; split; [exact I|split; [auto|lia]]|]. destruct (so_has _ _ _ _ _ _ _ _ _ _ So _ _ N) as (P & An & _). split.
  - intros k' i' z' g' f' P'. destruct (put_is _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ _ _ P') as (e2 & N2 & Ea' & -> & _). assert (i' = i) as ->; [|congruence].
    assert (i < len E /\ i' < len E) as (A1 & A2) by (split; apply nth_error_Some; congruence). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i A1). pose proof (some_text _ _ _ _ _ _ _ _ _ _ L So i' A2). destruct (Nat.lt_trichotomy i i') as [Y|[Y|Y]]; [pose proof (upto_le E (S i) i' Y); lia|auto|pose proof (upto_le E (S i') i Y); lia].
  - intros p j k' i' j' Lp. rewrite wrote_w. split; [lia|]. intros Pr (a' & z' & g' & fin' & P' & Lp') An'. assert (i = i') as <- by (apply (same_number F L _ _ _ _ _ _ _ _ _ _ _ _ _ p P P'); lia).
    rewrite (paired_no _ _ _ _ _ _ _ _ _ _ L So _ _ _ _ Pr N). exact (li_answer F L _ _ _ _ _ _ An An').
Qed.
(** FS87 *)
Theorem conn_states : (A_viol F u <-> Viol std cc sc t) /\ (A_pending F u <-> Pending std cc sc t) /\ (A_safe F u <-> Safe std cc sc t).
Proof. exact (states_same _ _ _ _ _ _ (QABound.solid_std sc) b R conn_seen conn_fair). Qed.
End CONN.
