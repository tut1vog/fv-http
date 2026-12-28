(** * HF-X-I, HFX09 (file HXTail): HS610 from one execution

    [HSConverge.dom_range_noviol_step] takes, besides the two conditions
    about the candidate, nineteen premises: the domain, a labelled run and
    its extension, an earlier state with what holds there, the last
    record, a layout with a row for the 408 and the correspondence of its
    rows with the records.  Its conclusion is had again here on an
    execution [t] of [HFXRun] that ends with the client's reading of that
    response and meets the five conditions of [TailRun].  It is not the
    same theorem on every execution.  Of the eighteen premises besides
    the domain fourteen follow from [t], two hold by definition, and two
    ([HSLayout.ServerLayout], texts that are not empty) are not derived:
    the proof is arranged so that it has no use for them.

    - [tail_facts]: the execution whose last event is the client's
      reading of the connection's own 408, under request [i].  Its
      beginning without that event is the earlier run; the interval read
      is that of the one response the server generated in group [i];
    - [tail_run_noviol]: [HCCv1.Viol] is ruled out, with the status table
      [stab t] of the responses the execution generated;
    - [tail_run_noviol_dom]: the same with [HSFinal.DomRange] for the
      statuses, whatever path the domain speaks of.
      [tail_run_noviol_own]: that path is the server's own along [t]
      ([HXRead.spath]), and [own_dom_range] is how [t] gives the domain;
    - [HXEx.after_run_noviol]: HS516's execution has every premise.

    What is left, and why each is needed, is in docs/hf-x-i-v1.md.  This
    is an adapter: nothing of the execution layer depends on it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFTargetUri HFContext HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti
  HFDuplexEx HFMultiEx RCore5 RField5 RResolve RHcc RHop5 RResp5 HCCv1 HSQview HSRview HSHcc1 HSOne HSRok HSRefuse HSAnswer HSIdle HSClose HSProjReq HSProjRead
  SORead SOResp HSDomRun HSBoth HSAfter HSPrefix HSResolve HSStatus HSFinal HSLayout HSSeam HSPre HSNoViol HSConverge HFXRun HFXInst HXRead.
From FvHttp Require RHccI.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The status table of an execution

    One row for each response generated, in order: where its octets are,
    and its status. *)
Definition stab (t : list xev) : list ((nat * nat) * nat) := map (fun g => (ri_span g, rsp_status (ri_rsp g))) (gens t).

Lemma laid_spans a l : Laid a l -> map ri_span l = spans_from a (map ri_text l).
Proof. revert a. induction l as [|g l IH]; intros a H; [reflexivity|]. destruct H as [E H]. cbn. rewrite (IH _ H). unfold ri_span. rewrite E. reflexivity. Qed.
Lemma combine_map {A B C : Type} (f : A -> B) (g : A -> C) l : combine (map f l) (map g l) = map (fun x => (f x, g x)) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

(** It is the table of [HSLayout], for the server's own groups. *)
Theorem stab_table c d t k s : XRun c d t (k, s) -> stab t = table_of (map ri_text (gens t)) (concat (vgroups s)).
Proof.
  intros R. destruct (gens_laid _ _ _ _ _ R) as (La & En & _ & _). unfold table_of, spans_of. rewrite <- (laid_spans _ _ La), <- En. unfold news. rewrite map_map, combine_map. reflexivity.
Qed.

(** One interval, one response. *)
Lemma gens_span_one c d t k s g g' : XRun c d t (k, s) -> In g (gens t) -> In g' (gens t) -> ri_span g = ri_span g' -> g = g'.
Proof.
  intros R I1 I2 E. destruct (gens_laid _ _ _ _ _ R) as (La & _ & _ & Ne). apply In_nth_error in I1 as (n & N1). apply In_nth_error in I2 as (m & N2).
  assert (S1 : nth_error (spans_from 0 (map ri_text (gens t))) n = Some (ri_at g, ri_at g + length (ri_text g))) by (rewrite <- (laid_spans _ _ La), nth_error_map, N1; reflexivity).
  assert (S2 : nth_error (spans_from 0 (map ri_text (gens t))) m = Some (ri_at g', ri_at g' + length (ri_text g'))) by (rewrite <- (laid_spans _ _ La), nth_error_map, N2; reflexivity).
  apply (f_equal fst) in E. cbn [ri_span fst] in E. assert (n = m) by exact (spans_from_start_inj _ Ne 0 n m _ _ _ _ S1 S2 E). subst m. congruence.
Qed.
Corollary stab_one c d t k s g st : XRun c d t (k, s) -> In g (gens t) -> In (ri_span g, st) (stab t) -> st = rsp_status (ri_rsp g).
Proof.
  intros R I0 I1. unfold stab in I1. apply in_map_iff in I1 as (g' & E & I1). pose proof (f_equal fst E) as E1. pose proof (f_equal snd E) as E2. cbn [fst snd] in E1, E2.
  rewrite <- E2, (gens_span_one _ _ _ _ _ _ _ R I1 I0 E1). reflexivity.
Qed.

(** ** The last event: the client reads the connection's own 408 *)
Lemma read_step c d k0 s i r a e fin m b : XStep c d (k0, s) (XcRead i r a e fin m) b ->
  exists k q os x' ck, b = (k, s) /\ i = c_owner k0 /\ a = kpos k0 /\ a < e <= length (c_all k0) /\ KStep c k0 k /\ reads k0 /\ c_wait k0 = q :: os /\
    ClientSays (c_role c) (c_end k0) (req_method q) (c_in k0) (CRead r x' ck) /\ c_in k0 = firstn (e - a) (c_in k0) ++ x' /\ length (c_in k0) = (e - a) + length x' /\
    c_got k = c_got k0 ++ [(i, r)] /\ c_sent k = c_sent k0 /\ c_all k = c_all k0.
Proof.
  intros (H & -> & (Ei & Ea & Le & _))%xstep_parts. unfold xapply in *. cbn [fst snd] in *.
  assert (Go : forall k, c_got k <> c_got k ++ [(i, r)]) by (intros k E; apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia).
  assert (Go' : forall (l : list (nat * response)) x y, l ++ [x] = l ++ [y] -> x = y) by (intros l x y E; apply app_inj_tail in E; exact (proj2 E)).
  inversion H as [k1 k2 s1 S1 B1 F1 E1 E2|k1 s1 s2 S1 B1 F1 E1 E2]; subst; [|destruct (Go k0 (f_equal c_got E2))].
  assert (Cut : forall x', skipn (e - kpos k0) (c_in k0) = x' -> c_in k0 = firstn (e - kpos k0) (c_in k0) ++ x' /\ length (c_in k0) = (e - kpos k0) + length x').
  { intros x' <-. split; [symmetry; apply firstn_skipn|]. rewrite length_skipn. unfold kpos in *. lia. }
  assert (S2 : KStep c k0 (kapply (XcRead (c_owner k0) r (kpos k0) e fin m) k0)) by exact S1. clear B1 F1 H. match type of S1 with KStep _ _ ?K => remember K as k' eqn:Ek end.
  pose proof (f_equal c_got Ek) as Eg. pose proof (f_equal c_in Ek) as En. cbn [c_got c_in] in Eg, En. clear Ek. revert Eg En.
  destruct S1 as [y E G|e0 E Ne|q u cl M L Ee U Sa J|v u Rd L|q os r0 x' ck Rd Ew Cs Ff|q os r0 x' ck Rd Ew Cs Ff|q os st x' Rd Ew Cs Sk|n Rd Ew U N|M|]; intros Eg En;
    try (exfalso; cbn [c_got] in Eg; exact (Go k0 Eg)); [| |exfalso; destruct (interim_up _ _); cbn [c_got] in Eg; exact (Go k0 Eg)].
  all: cbn [c_got c_in] in Eg, En; apply Go' in Eg; injection Eg as ->; destruct (Cut x' (eq_sym En)) as [C1 C2].
  all: eexists _, q, os, x', ck; split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact Le|]; split; [exact S2|]; split; [exact Rd|]; split; [exact Ew|];
    split; [exact Cs|]; split; [exact C1|]; split; [exact C2|]; split; [reflexivity|]; split; reflexivity.
Qed.

Lemma took_all l i m : nth_error l i = Some (Idled m) -> (forall j x, j < i -> nth_error l j = Some x -> exists q, x = Took q) -> length (took_prefix l) = i.
Proof.
  revert l. induction i as [|i IH]; intros [|x l] N H; try discriminate N; [injection N as ->; reflexivity|].
  destruct (H 0 x ltac:(lia) eq_refl) as (q & ->). cbn. f_equal. apply (IH l N). intros j y L Ny. exact (H (S j) y ltac:(lia) Ny).
Qed.
Lemma head_more rp x ver st rs fs x' y : RHead rp x ver st rs fs x' -> RHead rp (x ++ y) ver st rs fs (x' ++ y).
Proof. intros H. destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & -> & _ & G). rewrite <- app_assoc. apply G. Qed.
Lemma resp_more rp m x r x' c y : Resp rp false m x r x' c -> Resp rp false m (x ++ y) r (x' ++ y) c.
Proof. intros H. apply rsp_octets in H as (u & -> & U). rewrite <- app_assoc. apply rsp_octets. eauto. Qed.
Lemma byclose_whole m u z r : ByClose rstrict m u r -> ByClose rstrict m (u ++ z) r -> z = [].
Proof.
  intros B B'. apply byclose_mono in B, B'. destruct B as (mi & st & rs & fs & h & H & _). destruct B' as (mi' & st' & rs' & fs' & h' & H' & _).
  apply (head_more _ _ _ _ _ _ _ z) in H. destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ H H') as (_ & _ & _ & _ & E). rewrite <- (app_nil_r (rsp_body r)) in E at 2. exact (app_inv_head _ _ _ E).
Qed.

(** The conditions on the execution: the log at [i] is the connection's
    own 408 and the entries before it are requests; request [i] is no
    HEAD; the 408 was generated after request [i] had begun; and if the
    client saw the end of the connection, the server had written all it
    generated. *)
Record TailRun (t : list xev) (k : cconn) (s : sconn) (i : nat) : Prop := {
  tr_idle : exists m, nth_error (s_log s) i = Some (Idled m);
  tr_took : forall j x, j < i -> nth_error (s_log s) j = Some x -> exists q, x = Took q;
  tr_head : forall q, nth_error (c_sent k) i = Some q -> req_method q <> s_HEAD;
  tr_begun : GenAfterBegun t i;
  tr_whole : c_end k = EFin -> s_left s = [] }.

Theorem tail_facts c d t0 i r a e fin m k s : let t := t0 ++ [XcRead i r a e fin m] in
  XRun c d t (k, s) -> TailRun t k s i ->
  exists k0,
    (* one execution, and its beginning *)
    XRun c d t0 (k0, s) /\ XStep c d (k0, s) (XcRead i r a e fin m) (k, s) /\
    STRun c d (jls t0) (k0, s) /\ STRun c d (jls t) (k, s) /\ Framings k0 s /\ gens t = gens t0 /\
    (* what the client reads *)
    reads k0 /\ i = c_owner k0 /\ i < length (iw_of k) /\ length (got_of i (c_got k)) = 1 /\
    ic_ev (jls t) = ic_ev (jls t0) ++ [(i, (a, e))] /\
    (* what the server did *)
    S i = s_done s /\ i = length (ir_of k s) /\
    (* the response read is the one generated *)
    exists g, In g (gens t) /\ ri_group g = i /\ ri_ord g = 0 /\ ri_span g = (a, e) /\ rsp_status (ri_rsp g) = 408 /\ SentAs (ri_rsp g) r.
Proof.
  intros t R [(me & Ni) Tk Nh Gb Wh]. unfold t in *. destruct (xrun_last _ _ _ _ _ R) as ([k0 s0] & R0 & S1). pose proof S1 as S1'.
  destruct (read_step _ _ _ _ _ _ _ _ _ _ _ S1) as (k1 & q & os & x' & ck & Eb & Ei & Ea & Le & Ks & Rk & Ew & Cs & Ci & Lci & Eg & Es & El). injection Eb as <- <-.
  pose proof (xrun_jrun _ _ _ _ R) as J. pose proof (xrun_jrun _ _ _ _ R0) as J0.
  destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls. pose proof (si_done _ _ (run_inv _ _ _ (fresh_inv d) Rs)) as Dl.
  destruct (sequence_idled_last _ _ _ _ _ _ _ _ _ (server_log _ _ Rs) Ni) as [Li _].
  assert (F : Framings k s).
  { apply (conn_framings _ _ _ _ J). intros j x mj qj Nj Fj Qj Hj. destruct (Nat.lt_trichotomy j i) as [L|[->|L]].
    - destruct (Tk j x L Nj) as (q' & ->). discriminate Fj.
    - destruct (Nh _ Qj Hj).
    - assert (j < length (s_log s)) by (apply nth_error_Some; congruence). lia. }
  assert (Sy : SteadyT (t0 ++ [XcRead i r a e fin m])).
  { apply (steady_begun _ _ _ _ R). intros j mj Nj. cbn [snd] in Nj. destruct (Nat.lt_trichotomy j i) as [L|[->|L]]; [|exact Gb|].
    - destruct (Tk j _ L Nj) as (q' & X). discriminate X.
    - assert (j < length (s_log s)) by (apply nth_error_Some; congruence). lia. }
  pose proof (steadyt_prefix _ _ Sy) as Sy0. pose proof (xrun_strun _ _ _ _ R Sy) as T. pose proof (xrun_strun _ _ _ _ R0 Sy0) as T0.
  pose proof (framings_back _ _ _ _ (xstep_jstep _ _ _ _ _ S1) F) as F0. cbn [fst snd] in F0.
  assert (Got : got_of i (c_got k) = got_of i (c_got k0) ++ [r]) by (rewrite Eg, got_of_snoc, Nat.eqb_refl; reflexivity).
  (* the group *)
  destruct (steady_minv _ _ _ (strun_steady _ _ _ _ T) F) as (GI0 & _). unfold GotInv, GI in GI0. cbn [fst snd] in GI0.
  destruct (GI0 i) as (ws & Nw & Fs & _); [left; rewrite Got; intros X; apply app_eq_nil in X as [_ X]; discriminate X|].
  assert (Di : i < length (s_said s)).
  { destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L]; [exact L|exfalso]. unfold vgroups in Nw. rewrite nth_error_app2 in Nw by exact L.
    destruct (s_pre s) as [|y p] eqn:Ep; [destruct (i - length (s_said s)); discriminate Nw|]. assert (Ej : i = s_done s) by (destruct (i - length (s_said s)) as [|[|y0]] eqn:X; try discriminate Nw; lia).
    destruct (jrun_prefrom _ _ _ J ltac:(cbn [snd]; rewrite Ep; discriminate)) as (_ & Tq & _). cbn [snd] in Tq. rewrite <- Ej in Tq. destruct (Tq _ Ni) as (q0 & X). discriminate X. }
  assert (Sd : S i = s_done s) by lia.
  assert (Nw' : nth_error (s_said s) i = Some ws) by (unfold vgroups in Nw; rewrite nth_error_app1 in Nw by exact Di; exact Nw).
  destruct (server_reply _ _ _ _ Rs Nw') as (en & w0 & h0 & Na & Rp & _). rewrite Ni in Na. injection Na as <-. destruct Rp as (r0 & dd0 & -> & St & _).
  destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) (proj1 (conn_ends _ _ _ _ J0)))) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo.
  assert (Nq : nth_error (c_sent k0) i = Some q) by (rewrite Ei, Eo, Wd, Ew, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  (* nothing of it was read before *)
  destruct (owner_interval _ _ _ _ [r0] q (strun_steady _ _ _ _ T0) F0 Rk) as (V0 & pre & Ec & GV & It); [rewrite <- Ei; exact Nw|rewrite <- Ei; exact Nq|]. rewrite <- Ei in GV, It.
  assert (Z : got_of i (c_got k0) = [] /\ pre = []).
  { destruct (got_of i (c_got k0)) as [|y l]; [split; [reflexivity|exact (itext_nil _ _ It)]|exfalso]. cbn [length firstn] in It.
    replace (firstn (length l) (@nil response)) with (@nil response) in It by (destruct (length l); reflexivity).
    inversion It as [|l0 p0 r1 u k1 _ _ I0 _ X]. destruct l0 as [|z l0]; [injection X as ->|destruct l0; discriminate X]. rewrite St in I0. discriminate I0. }
  destruct Z as [G0 ->]. rewrite G0 in Got. cbn [app] in Got, Ec. rewrite Got in Fs. cbn [length firstn] in Fs. inversion Fs as [|? ? ? ? Sa _]; subst.
  assert (Sr : rsp_status r = 408) by (rewrite <- (proj1 (proj2 Sa)); exact St).
  assert (Ff : is_final q r = true) by (unfold is_final; rewrite Sr; unfold interim_up; destruct (offers_upgrade q); reflexivity).
  (* where it is *)
  assert (Ep : kpos k0 = length V0) by (exact (kpos_at _ _ Ec)).
  assert (Gsame : gens (t0 ++ [XcRead (c_owner k0) r (kpos k0) e fin m]) = gens t0) by (unfold gens; rewrite flat_snoc; cbn [ev_gens]; apply app_nil_r).
  destruct (conn_ends _ _ _ _ J0) as (_ & _ & _ & (b0 & Eb)).
  destruct (group_place _ _ _ _ _ _ _ _ _ (c_in k0 ++ b0 ++ s_left s) R0 F0 GV ltac:(rewrite Eb, Ec, <- !app_assoc; reflexivity) Nq Nw) as (us & z & C & Eg0 & Ez).
  assert (Le1 : exists u, us = [u] /\ length u = e - kpos k0).
  { destruct (final_interval _ _ _ _ _ _ _ _ _ (strun_steady _ _ _ _ T0) F0 Rk Ew Cs Ff) as (_ & V1 & pre1 & ws1 & Ec1 & GV1 & Nw1 & Nq1 & Alt).
    rewrite Nw in Nw1. injection Nw1 as <-.
    assert (V1 = V0) as -> by (apply (begins_unique_gtexts _ _ _ _ (c_all k0) GV1 GV); [exists (pre1 ++ c_in k0); exact Ec1|exists (c_in k0); exact Ec]).
    assert (pre1 = []) as -> by (rewrite Ec in Ec1 at 1; apply app_inv_head in Ec1; apply (f_equal (@length _)) in Ec1; rewrite length_app in Ec1; destruct pre1; [reflexivity|cbn in Ec1; lia]).
    cbn [app] in Alt. pose proof (cut_len _ _ _ C) as Lu. destruct us as [|u [|? ?]]; try discriminate Lu. exists u. split; [reflexivity|]. cbn [concat] in Ez. rewrite app_nil_r in Ez.
    destruct Alt as [(u1 & h1 & E1 & W1)|(-> & -> & bb & E1 & W1)].
    - rewrite E1, <- !app_assoc in Ez. destruct (cut_piece _ _ _ _ _ _ [u] (x' ++ b0 ++ s_left s) z W1 eq_refl C ltac:(cbn [concat]; rewrite app_nil_r; exact Ez)) as [Eu _]. cbn [concat] in Eu. rewrite app_nil_r in Eu. subst u1.
      rewrite E1, length_app in Lci. lia.
    - assert (Cl : ByClose rstrict (req_method q) (c_in k0 ++ bb) r0) by (inversion W1 as [|? ? B|? ? ? ? ? ? ? _ _ _ W2]; subst; [exact B|inversion W2]).
      assert (Bb : b0 ++ s_left s = bb) by (rewrite Eb, Ec, <- !app_assoc in E1; apply app_inv_head in E1; exact (app_inv_head _ _ _ E1)).
      (* it ended with the connection: the client has all of it *)
      assert (Fe : c_end k0 = EFin).
      { destruct (c_end k0) eqn:Fe; [exfalso|reflexivity|exfalso].
        all: inversion Cs as [r1 x1 c1 Rs1| | | | |]; subst; cbn [finished] in Rs1; apply (resp_more _ _ _ _ _ _ (b0 ++ s_left s)) in Rs1; exact (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ Cl) Rs1). }
      destruct (proj2 (conn_fin _ _ _ _ J0) Fe) as [All _]. assert (b0 = []) as -> by (rewrite All in Eb; rewrite <- (app_nil_r (s_out s)) in Eb at 1; symmetry; exact (app_inv_head _ _ _ Eb)).
      assert (Ek : c_end k = EFin) by (rewrite <- Fe; destruct S1' as (_ & X & _); injection X as ->; reflexivity).
      rewrite (Wh Ek) in *. cbn [app] in Bb. subst bb. rewrite app_nil_r in Cl. cbn [app] in Ez. rewrite app_nil_r in Ez.
      assert (z = []) as ->.
      { inversion C as [|r1 u1 B1|r1 u1 k1 ws1 us1 U1 _]; subst; [rewrite Ez in Cl; exact (byclose_whole _ _ _ _ B1 Cl)|].
        destruct (octets_not_close _ _ _ _ _ _ z [] U1 Cl). rewrite app_nil_r. symmetry. exact Ez. }
      rewrite app_nil_r in Ez. rewrite <- Ez. cbn [length] in Lci. lia. }
  destruct Le1 as (u & -> & Lu).
  assert (Lk : length (c_sent k0) = length (iw_of k)) by (unfold iw_of; rewrite <- (length_map snd), <- Es; symmetry; rewrite length_map; clear; generalize 0; induction (c_sent k) as [|q0 l IH]; intros n; cbn; [reflexivity|f_equal; apply IH]).
  exists k0. split; [exact R0|]. split; [exact S1'|]. split; [exact T0|]. split; [exact T|]. split; [exact F0|]. split; [exact Gsame|]. split; [exact Rk|]. split; [reflexivity|].
  split; [rewrite <- Lk; apply nth_error_Some; congruence|]. split; [rewrite Got; reflexivity|].
  split; [unfold ic_ev, jls; rewrite map_app; cbn [map jl]; rewrite recs_snoc, map_app; reflexivity|]. split; [exact Sd|].
  split; [unfold ir_of; rewrite <- (took_all _ _ _ Ni Tk) at 1; clear; generalize 0; induction (took_prefix (s_log s)) as [|q0 l IH]; intros n; cbn; [reflexivity|f_equal; apply IH]|].
  exists (mkRinst (c_owner k0) 0 r0 u (length V0)).
  split; [rewrite Gsame; apply (proj1 (filter_In (fun g => ri_group g =? c_owner k0) _ _)); unfold of_group in Eg0; rewrite Eg0; left; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [unfold ri_span; cbn [ri_at ri_text]; rewrite Ep, Lu; f_equal; lia|]. split; [exact St|exact Sa].
Qed.

(** ** HS610 *)
Theorem tail_run_noviol (cx : HFTargetUri.inbound) (g : request -> nat) c d t0 i r a e fin m k s (wv rv : list ((nat * nat) * rview)) :
  let t := t0 ++ [XcRead i r a e fin m] in
  XRun c d t (k, s) -> TailRun t k s i ->
  (forall x, In x (gens t) -> ri_group x < i -> 100 <= rsp_status (ri_rsp x)) ->
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = ic_ev (jls t) ->
    RHccI.ig o = gtab ++ [((a, e), None)] ->
    RHccI.HCCI qok (strip o (ic_ev (jls t0))) -> Agree rokc (wv, rv) ->
    ~ HCCv1.Viol (one o [] true (stab t) wv rv).
Proof.
  intros t R Tr Rg. destruct (tail_facts _ _ _ _ _ _ _ _ _ _ _ R Tr) as (k0 & R0 & _ & T0 & T & F0 & Eg & Rk & Ei & Lw & Lg & Ec & Sd & Eir & x & Ix & Gx & Ox & Sx & Stx & _). fold t in T, Ec, Eg, Ix.
  assert (Sy0 : SteadyT t0).
  { apply (steadyt_prefix t0 [XcRead i r a e fin m]). apply (steady_begun _ _ _ _ R). destruct Tr as [(me & Ni) Tk _ Gb _]. intros j mj Nj. cbn [snd] in Nj.
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & _). destruct (sequence_idled_last _ _ _ _ _ _ _ _ _ (server_log _ _ Rs) Ni) as [Li _].
    destruct (Nat.lt_trichotomy j i) as [L|[->|L]]; [|exact Gb|]; [destruct (Tk j _ L Nj) as (q' & X); discriminate X|]. assert (j < length (s_log s)) by (apply nth_error_Some; congruence). lia. }
  destruct (resolves_pre_run cx g c d (jls t0) k0 s (jls t) k s (ic_ev (jls t0)) i (a, e) T0 F0 Rk ltac:(lia) ltac:(lia) eq_refl T Eir Lw Lg Ec) as (gtab & _ & Hres).
  exists gtab. intros o Ew Er Ip Eic Eig Hc Ag. rewrite Ec in Eic.
  refine (tail_noviol o (ic_ev (jls t0)) i (a, e) (stab t) wv rv (Hres o Ew Er Ip Eic Eig) Hc _ _ Ag).
  - intros st I0. rewrite <- Sx in I0. rewrite (stab_one _ _ _ _ _ _ _ R Ix I0). exact Stx.
  - apply (finalok_pre_run c d (jls t0) k0 s _ i _ T0 F0 Rk ltac:(lia) eq_refl).
    + intros j sp' st Lj El I0. destruct (lastr_nth _ _ El) as (Nn & Pos). rewrite ic_ev_recs in Nn, Pos |- *. destruct sp' as [a' e'].
      destruct (read_gen _ _ _ _ _ R0 Sy0 F0 Rk j _ _ _ ltac:(lia) Nn) as (y & Iy & Gy & Oy & Sy). rewrite <- Eg in Iy.
      destruct (proj1 (gens_place _ _ _ _ _ R) _ Iy) as (ws & Nw & Nr). rewrite Gy in Nw. rewrite Oy in Nr. rewrite <- Sy in I0.
      exists ws, (ri_rsp y), (length (recs_at j (jls t0)) - 1). split; [exact Nw|]. split; [exact Nr|]. split; [lia|exact (stab_one _ _ _ _ _ _ _ R Iy I0)].
    + intros j ws y n Lj Nw Nr. destruct (proj2 (gens_place _ _ _ _ _ R) _ _ _ _ Nw Nr) as (x' & _ & Ix' & Gx' & _ & <-).
      split; [apply (Rg _ Ix'); lia|exact (no101_earlier _ _ _ _ _ _ _ _ _ T Sd Lj Nw (nth_error_In _ _ Nr))].
Qed.

(** On the domain of HS610 the statuses are in range. *)
Corollary tail_run_noviol_dom (cx : HFTargetUri.inbound) (g : request -> nat) c d t0 i r a e fin m k s ss (wv rv : list ((nat * nat) * rview)) :
  let t := t0 ++ [XcRead i r a e fin m] in
  XRun c d t (k, s) -> TailRun t k s i -> DomRange c d (k, s) ss ->
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = ic_ev (jls t) ->
    RHccI.ig o = gtab ++ [((a, e), None)] ->
    RHccI.HCCI qok (strip o (ic_ev (jls t0))) -> Agree rokc (wv, rv) ->
    ~ HCCv1.Viol (one o [] true (stab t) wv rv).
Proof.
  intros t R Tr D. apply (tail_run_noviol cx g _ _ _ _ _ _ _ _ _ _ _ _ _ R Tr). intros x Ix _.
  destruct (proj1 (gens_place _ _ _ _ _ R) _ Ix) as (ws & Nw & Nr). exact (dom_range_status _ _ _ _ _ _ _ _ D Nw Nr).
Qed.

(** [DomRange] speaks of a list of server states that it does not tie to
    the execution.  The execution has its own, [HXRead.spath]; it is in
    the domain whenever the limits, the refusals, the grades and the
    statuses are, so the list is no further choice. *)
Theorem own_dom_range c d t b : XRun c d t b -> LimitsOk (k_lim d) -> RefusalsT t -> obeys (c_lv c) Should -> obeys (k_lv d) Should ->
  (forall x, In x (gens t) -> 100 <= rsp_status (ri_rsp x) <= 599) -> DomRange c d b (spath t).
Proof.
  destruct b as [k s]. intros R L F Oc Os H. split; [split; [split; [exact L|exact (xrun_refusal_path _ _ _ _ R F)]|split; [exact Oc|exact Os]]|].
  intros j ws r n Nw Nr. destruct (proj2 (gens_place _ _ _ _ _ R) _ _ _ _ Nw Nr) as (x & _ & Ix & _ & _ & <-). exact (H _ Ix).
Qed.
Corollary tail_run_noviol_own (cx : HFTargetUri.inbound) (g : request -> nat) c d t0 i r a e fin m k s (wv rv : list ((nat * nat) * rview)) :
  let t := t0 ++ [XcRead i r a e fin m] in
  XRun c d t (k, s) -> TailRun t k s i -> DomRange c d (k, s) (spath t) ->
  exists gtab, forall o : @RHccI.iobs qview,
    RHccI.iw o = Some (map (vrow (qvf cx g)) (iw_of k)) ->
    RHccI.ir o = map (vrow (qvf cx g)) (ir_of k s) ->
    RHccI.ip o = None ->
    RHccI.ic o = ic_ev (jls t) ->
    RHccI.ig o = gtab ++ [((a, e), None)] ->
    RHccI.HCCI qok (strip o (ic_ev (jls t0))) -> Agree rokc (wv, rv) ->
    ~ HCCv1.Viol (one o [] true (stab t) wv rv).
Proof. intros t R Tr D. exact (tail_run_noviol_dom cx g _ _ _ _ _ _ _ _ _ _ _ _ wv rv R Tr D). Qed.
