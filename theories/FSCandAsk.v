(** * FS-S10-B: SD 2.2, candidate for HTTP/1.1: which request, and what is
      whole (FS22, FS23)

    The end of a response that was not written out depends on the method of
    the request it stands for ([FSEnd.by_request]).

    Which request that is ([ri_group]) is a count that the server makes.
    Nothing of what the client took, or used, for what is supposed:
    - [ask_there]: in every execution of the standard reading where the
      server answers no idle connection, the request with that number has
      been begun, and it is the one at which the server stood when it made
      the octets ([TRBook.bk_back]).  Several interim responses, requests
      refused and requests given up are among these executions;
    - [Numbered] says just that, for any reading, and [numbered_run] is
      that it is so there;
    - [ask_blind]: what the client reads, gives up or passes over does not
      change the verdict on a response;
    - [ask_owner]: that the client has it for the same request is a
      conclusion, and only where the ends agree;
    - [ask_or]: with any reading, where the server stood at no request
      there is a desync already;
    - [settled_run]: so after the shut nothing is unsettled.

    What is whole:
    - [formed]: the text of every response made is one of the strict
      grammar, and says itself where it ends or ends with the connection.
      So "not in the format" is no case of the model;
    - [lenient_none]: a proper part of a text that ends itself is whole by
      the strict grammar if it is by the lenient one.  So
      [cut_any]: what is given up is not a matter of the format: it is
      whole by no grammar here;
    - [close_no_cut]: a text that does not end itself is never given up;
    - [bound_kept]: of what SD 2.1 holds a server to for a response,
      [FSCand.Bound2] drops only what is not written yet;
    - [part_head]: of a proper part, only the method can make a whole:
      it is for none that the text was an answer to.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import TRMade1.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFClientRead HFGiven HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QABound TRBook TRSafe TRNumber TRSettled TRHop TRBind TRCommon TRDesync TRPledge TRShape HSDInterp HSDHop FSEnd FSEndEx FSCand FSCandSide FSCandState.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Which request *)
Theorem ask_there c d t b g : XRun c d t b -> ServerIdled t -> In g (gens t) ->
  exists y a n, nth_error (begun t) (ri_group g) = Some y /\ nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) /\ qi_at y = a.
Proof. intros X Si I. destruct (run_back _ _ _ _ X Si g I) as (a & n & y & B & Y & A). exists y, a, n. auto. Qed.
(** So the method is that of the request the octets were made at. *)
Corollary judge_there c d t b g : XRun c d t b -> ServerIdled t -> In g (gens t) ->
  exists y a n, nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) /\ In y (begun t) /\ qi_at y = a /\
    (Is_whole by_request t g <-> Whole_for (req_method (qi_req y)) (put_of t g)) /\ (Is_cut by_request t g <-> ~ Whole_for (req_method (qi_req y)) (put_of t g)).
Proof.
  intros X Si I. destruct (ask_there _ _ _ _ _ X Si I) as (y & a & n & Y & B & A). exists y, a, n. split; [exact B|]. split; [exact (nth_error_In _ _ Y)|]. split; [exact A|].
  split; (split; [intros (y' & Y' & V); rewrite Y in Y'; injection Y' as <-; exact V|intros V; exists y; auto]).
Qed.
Theorem settled_run c d t b : XRun c d t b -> ServerIdled t -> In XsShut t -> ~ Unsettled t.
Proof. intros X Si Sh. apply settled_shut; [exact Sh|]. intros g (l & s & i & f & s' & I & _). destruct (ask_there _ _ _ _ _ X Si (gives_in _ _ _ _ I)) as (y & _ & _ & Y & _). eauto. Qed.
(** The responses of one request, however many, are judged by one method. *)
Theorem ask_shared t g g' y y' : ri_group g = ri_group g' -> nth_error (begun t) (ri_group g) = Some y -> nth_error (begun t) (ri_group g') = Some y' -> y = y'.
Proof. intros -> A B. congruence. Qed.
(** With any reading, this is all that is asked: that the count goes to the
    request at which the octets were made. *)
Definition Numbered (t : list xev) : Prop := forall g a n, In g (gens t) -> nth_error (bk_back (book_of t)) (ri_at g) = Some (Some (a, n)) -> exists y, nth_error (begun t) (ri_group g) = Some y /\ qi_at y = a.
Theorem numbered_run c d t b : XRun c d t b -> ServerIdled t -> Numbered t.
Proof. intros X Si g a n I B. destruct (ask_there _ _ _ _ _ X Si I) as (y & a' & n' & Y & B' & A). rewrite B in B'. injection B' as <- _. eauto. Qed.
(** What the client does with the responses is not looked at. *)
Theorem ask_blind t e g : ev_begun e = [] -> outs ToClient [e] = [] -> (Is_whole by_request (t ++ [e]) g <-> Is_whole by_request t g) /\ (Is_cut by_request (t ++ [e]) g <-> Is_cut by_request t g).
Proof.
  intros B O. assert (Eb : begun (t ++ [e]) = begun t) by (rewrite begun_app; unfold begun at 2; cbn [flat_map]; rewrite B; cbn; apply app_nil_r).
  assert (Ew : wrote_ (t ++ [e]) = wrote_ t) by (unfold wrote_, outs in *; rewrite flat_map_app, length_app, O; cbn; lia).
  assert (Ep : put_of (t ++ [e]) g = put_of t g) by (unfold put_of; now rewrite Ew). cbn [by_request Is_whole Is_cut]. rewrite Eb, Ep. split; reflexivity.
Qed.
(** That the client has it for that request follows, where the ends agree. *)
Theorem ask_owner r cc sc t b g l s i z f s' : Solid r -> QARead.Run r cc sc t b -> Straight_ t -> TRHop.Ends_ t -> In (g, l, s) (gives_ t) -> In (i, ri_at g, z, f, s') (files_ t) -> ri_group g = i.
Proof. intros So R St En I J. exact (same_number _ _ _ So _ _ R St En _ _ _ _ _ _ _ I J). Qed.
(** With any reading: what the octets were made at is a request, or there
    is a desync on the line of the requests. *)
Theorem ask_or r cc sc t b p a n : Solid r -> RRun r cc sc t b -> nth_error (bk_back (book_of (TRMade1.conn t))) p = Some (Some (a, n)) -> (exists i y, nth_error (begun (TRMade1.conn t)) i = Some y /\ qi_at y = a) \/ Viol r cc sc t.
Proof.
  intros So R B. pose proof (rrun_x _ _ _ _ _ R) as Rx. pose proof (run_shape _ _ _ _ _ So Rx) as S. destruct (back_from _ _ _ _ B) as (t1 & t2 & f & E & I). destruct (h_got _ S _ _ _ _ _ E I) as (Q & Pn).
  destruct (cut_or no_for no_none (TRMade1.conn t) (Bound_in r cc sc (TRMade1.conn t)) a n f (wire_in _ _ _ _ _ (H_take (TRMade1.conn t) _ _ _ _ _ E I) eq_refl eq_refl) Pn Q) as [(i & y & Y & A & _)|D]; [left; eauto|right; exact (deed_viol _ _ _ _ D)].
Qed.

(** ** What is whole *)
Theorem formed r c d t b g : QARead.Run r c d t b -> In g (gens t) -> Framed g \/ exists m, ByClose rstrict m (ri_text g) (ri_rsp g).
Proof. intros R I. destruct (settled_there _ _ _ _ _ _ R I) as (m & _ & [(k & U)|U]); [left; exists m, k; exact U|right; eauto]. Qed.
Theorem close_no_cut r cc sc t g l s : ~ Framed g -> In (g, l, s) (gives_ t) -> Shape t -> ~ cand_deeds r cc sc t (Put false (ri_at g) (wrote_ t) Cut).
Proof.
  intros N I S H. inversion H as [d N0 _| | | | |g' l' s0 I' Fr _ _ _ [Ea]]; [discriminate N0|]. assert (X : (g', l', s0) = (g, l, s)) by (apply (sh_give _ S _ _ I' I); exact Ea). injection X as -> _ _. exact (N Fr).
Qed.
Lemma bare_strict m x minor st rs fs x1 : RHead rstrict x (1, minor) st rs fs x1 -> tunnel m st = true \/ no_body m st = true -> forall h, x = h ++ x1 -> (forall z, RHead rstrict (h ++ z) (1, minor) st rs fs z) -> Whole_for m h.
Proof.
  intros _ C h _ G. assert (B : exists c0, RBody (rp_base rstrict) false m st minor fs [] [] [] [] c0).
  { destruct (tunnel m st) eqn:T; [exists CTunnel; now apply RB_tunnel|]. destruct C as [C|C]; [discriminate C|]. exists CKeep. now apply RB_nobody. }
  destruct B as (c0 & B). assert (K : exists c1, conn_ok c0 minor fs c1) by (destruct c0; cbn; eauto). destruct K as (c1 & K). specialize (G []). rewrite app_nil_r in G.
  destruct (proj1 (rsp_octets rstrict m h (mkResponse (1, minor) st rs fs [] []) [] c1)) as (u & E & U); [exact (Rs_intro _ _ _ _ 1 minor st rs fs [] [] [] [] c0 c1 G eq_refl B K)|]. rewrite app_nil_r in E. subst u. eexists _, _. exact U.
Qed.
Theorem lenient_none m0 m w y r0 k0 r k : RspOctets rstrict m0 (w ++ y) r0 k0 -> y <> [] -> RspOctets rlenient m w r k -> Whole_for m w.
Proof.
  intros U0 Ny U. pose proof (proj2 (U false) y) as L. pose proof (proj2 (U0 false) []) as T. cbv beta in L, T. rewrite app_nil_r in T.
  inversion L as [? maj minor st rs fs x1 b tr ? c0 ? Hh V B K]; subst. inversion T as [? maj' minor' st' rs' fs' x1' b' tr' ? c0' ? Hh' V' B' K']; subst.
  destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ Hh (RHead_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ Hh')) as (Ev & Es & _ & _ & Ex). injection Ev as Ev. subst st' minor' x1'.
  destruct (rhead_cut _ _ _ _ _ _ _ Hh') as (h & Eh & _ & G).
  assert (Bare : x1 = y -> tunnel m st = true \/ no_body m st = true -> Whole_for m w).
  { intros -> C. apply app_inv_tail in Eh. subst h. exact (bare_strict _ _ _ _ _ _ _ Hh' C _ eq_refl G). }
  inversion B as [? Tu|? Tu Nb|? Tu Nb Te Eo|? Tu Nb E1 E2 Eo|? ? ? ? forced Tu Nb Ne Bo]; subst; try discriminate; [apply Bare; auto|apply Bare; auto|].
  exfalso. destruct (body_cut _ _ _ _ _ _ _ _ Bo) as (v & Ex & _). inversion B' as [? Tu'|? Tu' Nb'|? Tu' Nb' Te Eo|? Tu' Nb' E1 E2 Eo|? ? ? ? forced' Tu' Nb' Ne' Bo']; subst; try discriminate.
  - match goal with X : v ++ y = [] |- _ => apply app_eq_nil in X as [_ X]; exact (Ny X) end.
  - match goal with X : v ++ y = [] |- _ => apply app_eq_nil in X as [_ X]; exact (Ny X) end.
  - refine (Ny (eq_sym (proj1 (rsp_one_cut rstrict rlenient false m _ _ _ _ _ _ _ _ L)))). exact (Rs_intro _ _ _ _ 1 minor st rs' fs' _ _ _ _ _ _ Hh' eq_refl (RB_framed _ _ _ _ _ _ _ _ _ _ forced' Tu Nb Ne' Bo') K').
Qed.
(** What is written of the text, and the rest of it. *)
Lemma put_split t g : ri_at g < wrote_ t < stop g -> exists y, ri_text g = put_of t g ++ y /\ y <> [].
Proof.
  intros L. exists (skipn (wrote_ t - ri_at g) (ri_text g)). split; [symmetry; apply firstn_skipn|]. intros E. apply (f_equal (@List.length _)) in E. rewrite length_skipn in E. unfold stop in L. cbn in E. lia.
Qed.
Theorem cut_any t g : Framed g -> ri_at g < wrote_ t < stop g -> Is_cut by_request t g -> exists y, nth_error (begun t) (ri_group g) = Some y /\ forall r k, ~ RspOctets rlenient (req_method (qi_req y)) (put_of t g) r k.
Proof.
  intros (m0 & k0 & U0) L (y & Y & V). exists y. split; [exact Y|]. intros r k U. apply V. destruct (put_split _ _ L) as (z & E & N). rewrite E in U0. exact (lenient_none _ _ _ _ _ _ _ _ U0 N U).
Qed.
(** It is whole for no method that the whole text ends itself for. *)
Theorem part_head t g m : ri_at g < wrote_ t < stop g -> RspOctets rstrict m (ri_text g) (ri_rsp g) CKeep \/ RspOctets rstrict m (ri_text g) (ri_rsp g) CClose -> ~ Whole_for m (put_of t g).
Proof. intros L U. destruct (put_split _ _ L) as (z & E & N). rewrite E in U. destruct U as [U|U]; exact (part_not _ _ _ _ _ U N). Qed.
(** What the server was held to, but for what is still to come. *)
Theorem bound_kept t g z e : Framed g \/ ~ Framed g -> Commits t g z e -> z <= wrote_ t -> Bound2 t g z e.
Proof.
  intros Dec C L. destruct C as [Lt|Fr Lt|m k S U Le|m r S V Lt Sh].
  - now apply B_sent.
  - lia.
  - apply B_full; [exists m, k; exact U|exact Le].
  - destruct Dec as [Fr|Nf]; [|now apply B_close]. destruct (Nat.le_gt_cases (stop g) (wrote_ t)) as [Le|Gt]; [rewrite Nat.min_l by exact Le; now apply B_full|].
    exfalso. destruct (put_split t g (conj Lt Gt)) as (y & E & N). destruct Fr as (m' & k & U). rewrite E in U. exact (N (proj2 (close_whole _ _ _ _ _ _ _ V U))).
Qed.
