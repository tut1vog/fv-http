(** * INT: the pool and request/response model read through the SD definitions

    [theories/SD*.v] defines request smuggling on one hop as a property of
    a configuration of offsets: [cs], where the writer's requests end;
    [ce], where the reader's consumption of each message ends; [me],
    where each message the reader took ends.  K3 ([SDControls.MsgViolation])
    says some message the reader took does not start where a request
    starts or runs past the end of that request.

    This file projects the models of [ImplPool] and [ImplRR] onto such
    configurations and proves the K3 property there.

    - INT02-INT04, request direction (nginx -> back end on connection [u]):
      [cs] are the ends of nginx's writes on [u]; [ce] = [me] is the
      back end's record of consumption ends ([SDH1.RunRec]).  The back
      end's reader is exact ([spec_full_exact_sp]), so consumption ends
      are message ends.  [pool_sd_k3]: no K3 violation, the record is
      unique, and every message is one whole write.  [pool_sd_instance]:
      message [j] is the bytes of the [j]-th write, which nginx made for
      the [j]-th log entry on [u], a request some client committed from
      its own bytes.
    - INT05, response direction (back end -> nginx on [u]): [cs] are the
      ends of the back end's answers, [ce] = [me] are the ends of the
      exchanges nginx read.  [rr_sd_k3_resp]: on a connection whose back
      end wrote only answers, and for a reader meeting [ExchangeRefinesOn ResponseDomain],
      no K3 violation.
    - INT07: [int_secure] puts both directions and [rr_e2e_indexed]
      together. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd ReqFwdSp
  InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDExecution SDCorrespondence SDCarrier SDH1 SDMsg SDContract SDSyntax SDControls SDSpec.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplTiles ImplRaw ImplPool ImplRR.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.

(** ** Exact readers: consumption ends are write ends *)

Section Exact.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R0 : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hx : faithful_exact A W Q Q' wbytes view R0 P mr) (Hs : accept_stable mr).

  Lemma exact_tr : faithful_tr wbytes view R0 P mr.
  Proof. destruct Hx as [H0 H1]. split; [exact H0|]. intros w y q r c Pw E. destruct (H1 w y q r c Pw E). auto. Qed.

  Lemma length_ends ws : length (ends A W wbytes ws) = length ws.
  Proof. unfold ends. rewrite length_map, length_seq. reflexivity. Qed.

  Lemma nth_ends ws j : j < length ws -> nth j (ends A W wbytes ws) 0 = cum A W wbytes ws (S j).
  Proof. intros L. apply nth_error_nth. apply ends_nth. exact L. Qed.

  (** INT02: with an exact reader the consumption record is the write ends,
      the last entry of a closed receiver included. *)
  Theorem exact_runrec s es : RunRec A W Q' wbytes P mr s es ->
    length es = length (s_got A W Q' s) /\
    forall j, j < length es -> nth j es 0 = cum A W wbytes (s_fwd A W Q' s) (S j).
  Proof.
    induction 1 as [|s e s' es Hr (L & H) St]; [split; [reflexivity|intros j Lj; cbn in Lj; lia]|].
    pose proof (runrec_reach _ _ _ _ _ _ _ _ Hr) as Rs.
    pose proof (trace_safe _ _ _ _ wbytes view R0 P mr exact_tr Hs s Rs) as (F & I1 & I2 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    pose proof St as St0.
    destruct St as [s w Pw Fc|s w k Pw Fc Lk|s d _ _|s q r c B E|s B E|s|s B E];
      cbn [s_got s_fwd s_pos] in *; rewrite ?Nat.eqb_refl.
    - split; [exact L|]. intros j Lj. rewrite (cum_app _ _ wbytes) by lia. exact (H j Lj).
    - split; [exact L|exact H].
    - split; [exact L|exact H].
    - destruct (Nat.eqb_spec (length (s_got _ _ _ s ++ [q])) (length (s_got _ _ _ s))) as [Eq|_];
        [rewrite length_app in Eq; cbn in Eq; lia|].
      destruct (commit_decomp _ _ _ _ wbytes view R0 P mr exact_tr Hs s q r c Rs B E)
        as (pre & w & post & y & Ef & Lp & Pw & Ea & Ep & _).
      assert (Ry : r = y).
      { destruct Hx as [_ H1]. rewrite Ea in E. exact (proj2 (H1 w y q r c Pw E)). }
      subst y.
      assert (Cum : cum A W wbytes (s_fwd _ _ _ s) (S (length (s_got _ _ _ s))) =
                    length (carrier wbytes pre) + length (wbytes w)).
      { unfold cum. rewrite Ef, <- Lp, firstn_app, firstn_all2 by lia.
        replace (S (length pre) - length pre) with 1 by lia. cbn [firstn]. unfold carrier.
        rewrite flat_map_app, length_app. cbn. rewrite app_nil_r. reflexivity. }
      rewrite !length_app. cbn [length]. split; [lia|].
      intros j Lj. destruct (Nat.eq_dec j (length es)) as [->|N].
      + rewrite app_nth2, Nat.sub_diag by lia. cbn [nth]. rewrite L, Cum, Ep, Ea, length_app. lia.
      + rewrite app_nth1 by lia. apply H. lia.
    - split; [exact L|exact H].
    - split; [exact L|exact H].
    - split; [exact L|exact H].
  Qed.

  (** INT02, INT04: the K3 configuration of an exact reader's execution has
      no violation.  Every message the reader took starts where the
      [j]-th write starts and ends where it ends. *)
  Theorem exact_k3 s es : (forall w, P w -> wbytes w <> []) -> RunRec A W Q' wbytes P mr s es ->
    ~ MsgViolation (ends A W wbytes (s_fwd A W Q' s)) es es.
  Proof.
    intros Ne Hr (j & Lj & N). apply N.
    pose proof (runrec_reach _ _ _ _ _ _ _ _ Hr) as Rs.
    pose proof (trace_safe _ _ _ _ wbytes view R0 P mr exact_tr Hs s Rs) as (F & I1 & _).
    pose proof (prefix_by_length _ _ _ I1) as Lg. rewrite length_map in Lg.
    destruct (exact_runrec s es Hr) as (L & H).
    assert (Lc : j < length (ends A W wbytes (s_fwd A W Q' s))) by (rewrite length_ends; lia).
    apply (aligned_clean _ _ _ j j (ends_incr _ _ wbytes P _ Ne F) Lc).
    - unfold ms. destruct j as [|j]; [reflexivity|]. cbn [prev].
      rewrite (H j ltac:(lia)), nth_ends by lia. reflexivity.
    - rewrite (H j Lj), nth_ends by lia. lia.
  Qed.

  (** And the record is a function of the state. *)
  Lemma exact_record_unique s es es' : RunRec A W Q' wbytes P mr s es -> RunRec A W Q' wbytes P mr s es' -> es' = es.
  Proof. intros H1 H2. exact (runrec_unique _ _ _ _ wbytes view R0 P mr exact_tr Hs s es' es H2 H1). Qed.
End Exact.

Lemma qw_bytes_sp_ne w : qw_bytes_sp w <> [].
Proof. unfold qw_bytes_sp, qser_sp. destruct (qw_m w); discriminate. Qed.

Lemma slice_mid {A W} (wbytes : W -> list A) pre w post :
  firstn (length (flat_map wbytes (pre ++ [w])) - length (flat_map wbytes pre))
         (skipn (length (flat_map wbytes pre)) (flat_map wbytes (pre ++ w :: post))) = wbytes w.
Proof.
  rewrite !flat_map_app, skipn_len_app, length_app. cbn [flat_map]. rewrite app_nil_r.
  replace (length (flat_map wbytes pre) + length (wbytes w) - length (flat_map wbytes pre))
    with (length (wbytes w)) by lia.
  rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all. reflexivity.
Qed.

(** The bytes of the [j]-th write lie between the [j]-th and [S j]-th ends. *)
Lemma carrier_slice {A W} (wbytes : W -> list A) ws j w : nth_error ws j = Some w ->
  firstn (cum A W wbytes ws (S j) - cum A W wbytes ws j) (skipn (cum A W wbytes ws j) (flat_map wbytes ws)) = wbytes w.
Proof.
  intros E. unfold cum, carrier. rewrite (firstn_S_snoc _ _ _ E).
  assert (Ews : firstn j ws ++ w :: skipn (S j) ws = ws)
    by (rewrite <- (skipn_cons_nth _ _ _ E); apply firstn_skipn).
  pose proof (slice_mid wbytes (firstn j ws) w (skipn (S j) ws)) as X. rewrite Ews in X. exact X.
Qed.

(** ** INT02-INT04: the request direction on the pool *)

Section Pool.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.

  Abbreviation mr := (spec_full_mr prof).

  (** What nginx wrote on [u], as [SD] writes. *)
  Definition up_ws (p : pst) (u : nat) : list qwrite := map (wr hostv part) (u_fq (p_up p u)).

  (** The back end's record on [u]: where each of its reads ended. *)
  Definition RecU (p : pst) (u : nat) (es : list nat) : Prop :=
    RunRec byte qwrite request qw_bytes_sp qw_ok mr (betau hostv part (p_up p u)) es.

  (** The [SD] configuration of [u] in the request direction:
      [cs] = [ends (up_ws p u)], [ce] = [me] = [es]. *)
  Definition req_cs (p : pst) (u : nat) : list nat := ends byte qwrite qw_bytes_sp (up_ws p u).

  (** INT02, INT04: within the scope of [pool_secure], every upstream
      connection has exactly one back-end record; it has one entry per
      request the back end read; entry [j] is the end of nginx's [j]-th
      write; and the configuration has no K3 violation. *)
  Theorem pool_sd_k3 p u : PReach early hostv mr p -> Bound p -> Scope p -> u < p_nu p ->
    exists es, RecU p u es /\ (forall es', RecU p u es' -> es' = es) /\
      length es = length (I.u_got (u_be (p_up p u))) /\
      (forall j, j < length es -> nth j es 0 = cum byte qwrite qw_bytes_sp (up_ws p u) (S j)) /\
      ~ MsgViolation (req_cs p u) es es.
  Proof.
    intros Rp Bd Sc Hu.
    destruct (pu_reach early hostv part mr Hc Hp p Rp Bd Sc u Hu) as [_ R2].
    destruct (reach_runrec _ _ _ _ _ _ _ R2) as (es & Hr).
    pose proof (spec_full_exact_sp prof) as Ex. pose proof (spec_full_stable prof) as St.
    exists es. split; [exact Hr|]. split.
    - intros es' H'. exact (exact_record_unique _ _ _ _ _ _ _ _ mr Ex St _ es es' Hr H').
    - destruct (exact_runrec _ _ _ _ _ _ _ _ mr Ex St _ es Hr) as (L & H).
      split; [exact L|]. split; [exact H|].
      exact (exact_k3 _ _ _ _ _ _ _ _ mr Ex St _ es (fun w _ => qw_bytes_sp_ne w) Hr).
  Qed.

  (** INT03, INT04: message [j] of the configuration is one whole write:
      its bytes are what nginx wrote for the [j]-th log entry on [u], a
      request [q] some client [i] committed from a stretch of its own
      bytes; the back end read it as [a], an image of that write. *)
  Theorem pool_sd_instance p u es j : PReach early hostv mr p -> Bound p -> Scope p -> u < p_nu p ->
    RecU p u es -> j < length es ->
    exists i q a,
      nth_error (filter (up_is u) (p_log p)) j = Some (i, u, q) /\
      i < p_nc p /\ In q (c_reqs (p_cl p i)) /\ R.FromWire early (cwire (p_cl p i)) q /\
      nth_error (I.u_got (u_be (p_up p u))) j = Some a /\
      req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
      prev es j = prev (req_cs p u) j /\ nth j es 0 = nth j (req_cs p u) 0 /\
      firstn (nth j es 0 - prev es j) (skipn (prev es j) (D.bs (u_out (p_up p u)))) =
        qw_bytes_sp (I.fw hostv part (T.fwq q)).
  Proof.
    intros Rp Bd Sc Hu Hr Lj.
    pose proof (spec_full_exact_sp prof) as Ex. pose proof (spec_full_stable prof) as St.
    destruct (exact_runrec _ _ _ _ _ _ _ _ mr Ex St _ es Hr) as (L & H).
    cbn [betau s_got s_fwd] in L, H.
    assert (Lg : j < length (I.u_got (u_be (p_up p u)))) by lia.
    destruct (nth_error (I.u_got (u_be (p_up p u))) j) as [a|] eqn:Ea; [|apply nth_error_None in Ea; lia].
    destruct (pool_isolation early hostv part prof p u j a Hc Hp Rp Bd Sc Hu Ea)
      as (i & q & El & Hi & Hq & Fw & Sa).
    destruct (pool_secure early hostv part prof p u Hc Hp Rp Bd Sc Hu) as (Bs & Pf & _).
    pose proof (prefix_by_length _ _ _ Pf) as Lw. rewrite length_map in Lw.
    fold (up_ws p u) in Bs, Lw.
    destruct (pool_log early hostv mr p Rp) as (_ & _ & L3).
    assert (Ew : nth_error (up_ws p u) j = Some (I.fw hostv part (T.fwq q))).
    { unfold up_ws. rewrite <- (L3 u Hu), map_map, nth_error_map, El. reflexivity. }
    assert (Pj : prev es j = cum byte qwrite qw_bytes_sp (up_ws p u) j).
    { destruct j as [|j]; [reflexivity|]. cbn [prev]. exact (H j ltac:(lia)). }
    assert (Lc : length (req_cs p u) = length (up_ws p u)) by (apply length_ends).
    exists i, q, a. split; [exact El|]. split; [exact Hi|]. split; [exact Hq|]. split; [exact Fw|].
    split; [reflexivity|]. split; [exact Sa|].
    split; [|split].
    - rewrite Pj. destruct j as [|j]; [reflexivity|]. cbn [prev]. unfold req_cs. rewrite nth_ends by lia. reflexivity.
    - rewrite (H j Lj). unfold req_cs. rewrite nth_ends by lia. reflexivity.
    - rewrite Pj, (H j Lj), Bs. exact (carrier_slice qw_bytes_sp _ j _ Ew).
  Qed.
End Pool.

(** ** INT05: the response direction *)

(** Where the back end's answers end on the connection. *)
Definition rends (ans : list (list response)) : list nat :=
  map (fun j => length (W (firstn (S j) ans))) (seq 0 (length ans)).

Lemma length_rends ans : length (rends ans) = length ans.
Proof. unfold rends. rewrite length_map, length_seq. reflexivity. Qed.

Lemma nth_rends ans j : j < length ans -> nth j (rends ans) 0 = length (W (firstn (S j) ans)).
Proof.
  intros L. apply nth_error_nth. unfold rends. rewrite nth_error_map, nth_error_seq.
  destruct (Nat.ltb_spec j (length ans)); [reflexivity|lia].
Qed.

Lemma rser_ne r : rser r <> [].
Proof. unfold rser. cbn. discriminate. Qed.

Lemma W_firstn_S ans j a : nth_error ans j = Some a -> W (firstn (S j) ans) = W (firstn j ans) ++ concat (map rser a).
Proof. intros E. rewrite (firstn_S_snoc _ _ _ E), W_app. unfold W at 2. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma rends_incr ans : Forall (fun a => a <> []) ans -> Incr (rends ans).
Proof.
  intros F j L. rewrite length_rends in L.
  destruct (nth_error ans j) as [a|] eqn:E; [|apply nth_error_None in E; lia].
  assert (Na : a <> []) by (rewrite Forall_forall in F; exact (F a (nth_error_In _ _ E))).
  assert (Lb : 0 < length (concat (map rser a))).
  { destruct a as [|r a]; [congruence|]. cbn. rewrite length_app. pose proof (rser_ne r).
    destruct (rser r); [congruence|]. cbn. lia. }
  rewrite nth_rends by exact L. rewrite (W_firstn_S _ _ _ E), length_app.
  destruct j as [|j]; cbn [prev].
  - lia.
  - rewrite nth_rends by lia. lia.
Qed.

(** Where the exchanges nginx read on [u] end. *)
Definition resp_ce (s : rrs) (u : nat) : list nat := map e_t (filter (ev_on u) (r_ev s)).

Section Resp.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile) (rp : RProfile).
  Variable xr : xreader.
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  Hypothesis Hx : ReadContractOn early hostv part prof rp xr.

  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RReachC := (RRReach early hostv part mr xr).

  (** Every answer is at least one response; on a connection whose back
      end wrote only answers, the [j]-th exchange nginx read is exactly
      the bytes of the [j]-th answer. *)
  Definition CE (s : rrs) (u : nat) : Prop :=
    Forall (fun a => a <> []) (r_ans (r_u s u)) /\
    (r_bad (r_u s u) = false -> forall j e, nth_error (filter (ev_on u) (r_ev s)) j = Some e ->
       e_s e = length (W (firstn j (r_ans (r_u s u)))) /\ e_t e = length (W (firstn (S j) (r_ans (r_u s u))))).

  Lemma ce_fresh : forall (evs : list ev), evs = [] ->
    Forall (fun a => a <> []) (r_ans rfresh) /\
    (r_bad rfresh = false -> forall j e, nth_error evs j = Some e ->
       e_s e = length (W (firstn j (r_ans rfresh))) /\ e_t e = length (W (firstn (S j) (r_ans rfresh)))).
  Proof. intros evs ->. split; [constructor|]. intros _ [|j] e E; discriminate. Qed.

  Theorem ce_reach_rc s : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> forall u, u < p_nu (r_p s) -> CE s u.
  Proof.
    induction 1 as [|s s' Rs IH St]; intros Bd Sc; [intros u Hu; cbn in Hu; lia|].
    destruct (rrstep_back early hostv part prof xr s s' St Bd Sc) as [Bd0 Sc0]. specialize (IH Bd0 Sc0).
    pose proof (gi_reach early hostv part mr _ s Rs) as GIs.
    pose proof (ci_reach_rc early hostv part prof rp xr Hc Hp Hx s Rs Bd0 Sc0) as CIs.
    pose proof (ci_reach_rc early hostv part prof rp xr Hc Hp Hx s' (RR1 _ _ _ _ _ _ _ Rs St) Bd Sc) as CIs'.
    unfold CE, CI in *.
    destruct St as [s p' St Lg Ll|s i u q r c w Hu St Pe De Po Fo|s u Hu St Pe De Po Fo|s u Hu St
                   |s u r Hu Fi La Ir Ok|s u r Hu Fi La Ir Ok|s u b Hu Fi|s u Hu|s u k ks i rs c x' Hu Pe De Li X];
      cbn [setp setr r_p r_u r_ev r_mk] in *.
    - intros v Hv. destruct (Nat.lt_ge_cases v (p_nu (r_p s))) as [Hl|Hl]; [exact (IH v Hl)|].
      rewrite (g_fresh _ _ _ _ GIs v Hl). apply ce_fresh. apply filter_ev_nil.
      intros e He E. destruct (g_ev _ _ _ _ GIs e He). lia.
    - intros v Hv. cbn [commit p_nu] in Hv. destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq. exact (IH u Hu).
      + rewrite fset_ne by exact Ne. exact (IH v Hv).
    - intros v Hv. exact (IH v Hv).
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq. exact (IH u Hu).
      + rewrite fset_ne by exact Ne. exact (IH v Hv).
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      exact (IH u Hu).
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      cbn [r_ans r_bad]. destruct (IH u Hu) as [F H]. split.
      + apply Forall_app. split; [exact F|]. constructor; [|constructor]. intros E.
        apply (f_equal (@length response)) in E. rewrite length_app in E. cbn in E. lia.
      + intros Hb j e E. destruct (H Hb j e E) as [E1 E2].
        destruct (CIs u Hu Hb) as (_ & D1 & _).
        assert (Lj : j < length (filter (ev_on u) (r_ev s))) by (apply nth_error_Some; congruence).
        rewrite !firstn_app. replace (j - length (r_ans (r_u s u))) with 0 by lia.
        replace (S j - length (r_ans (r_u s u))) with 0 by lia. rewrite !firstn_O, !app_nil_r. auto.
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      split; [exact (proj1 (IH u Hu))|]. intros Hb. discriminate Hb.
    - intros v Hv. destruct (Nat.eq_dec v u) as [->|Ne]; [rewrite fset_eq|rewrite fset_ne by exact Ne; exact (IH v Hv)].
      exact (IH u Hu).
    - intros v Hv. rewrite filter_ev_snoc0. cbn [e_u].
      destruct (Nat.eq_dec v u) as [->|Ne].
      + rewrite fset_eq, Nat.eqb_refl. cbn [r_ans r_bad]. destruct (IH u Hu) as [F H].
        split; [exact F|]. intros Hb j e E.
        destruct (CIs u Hu Hb) as (_ & _ & P1 & _).
        specialize (CIs' u Hu). rewrite fset_eq, filter_ev_snoc0, Nat.eqb_refl in CIs'. cbn [e_u r_bad r_pos r_ans] in CIs'.
        destruct (CIs' Hb) as (_ & _ & P2 & _). cbn [r_pos r_ans] in P2. rewrite length_app in P2. cbn [length] in P2.
        destruct (Nat.lt_ge_cases j (length (filter (ev_on u) (r_ev s)))) as [Lt|Ge].
        * rewrite nth_error_app1 in E by exact Lt. exact (H Hb j e E).
        * rewrite nth_error_app2 in E by exact Ge.
          destruct (j - length (filter (ev_on u) (r_ev s))) as [|d] eqn:Ed; [|destruct d; discriminate].
          injection E as <-. cbn [e_s e_t].
          replace j with (length (filter (ev_on u) (r_ev s))) by lia.
          split; [exact P1|]. rewrite P2. f_equal. f_equal. f_equal. lia.
      + rewrite fset_ne by exact Ne. replace (u =? v) with false by (symmetry; apply Nat.eqb_neq; congruence).
        rewrite app_nil_r. exact (IH v Hv).
  Qed.

  (** INT05: on a connection whose back end wrote only answers, the
      response-direction configuration -- [cs] the ends of the answers,
      [ce] = [me] the ends of the exchanges nginx read -- has no K3
      violation: every exchange nginx read starts where an answer starts
      and ends where it ends. *)
  Theorem rr_sd_k3_resp_rc s u : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
    r_bad (r_u s u) = false ->
    length (resp_ce s u) <= length (rends (r_ans (r_u s u))) /\
    (forall j, j < length (resp_ce s u) -> nth j (resp_ce s u) 0 = nth j (rends (r_ans (r_u s u))) 0) /\
    ~ MsgViolation (rends (r_ans (r_u s u))) (resp_ce s u) (resp_ce s u).
  Proof.
    intros Rs Bd Sc Hu Hb.
    destruct (ce_reach_rc s Rs Bd Sc u Hu) as [F H].
    destruct (ci_reach_rc early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc u Hu Hb) as (_ & D1 & _).
    set (evs := filter (ev_on u) (r_ev s)) in *.
    assert (Et : forall j, j < length evs -> nth j (resp_ce s u) 0 = nth j (rends (r_ans (r_u s u))) 0).
    { intros j Lj. unfold resp_ce. fold evs.
      destruct (nth_error evs j) as [e|] eqn:E; [|apply nth_error_None in E; lia].
      rewrite (nth_error_nth _ _ _ (map_nth_error e_t _ _ E)).
      rewrite nth_rends by lia. exact (proj2 (H Hb j e E)). }
    assert (Lc : length (resp_ce s u) = length evs) by (unfold resp_ce; rewrite length_map; reflexivity).
    split; [rewrite Lc, length_rends; exact D1|]. split; [rewrite Lc; exact Et|].
    intros (j & Lj & N). apply N. rewrite Lc in Lj.
    apply (aligned_clean _ _ _ j j (rends_incr _ F)); [rewrite length_rends; lia| |rewrite (Et j Lj); lia].
    unfold ms. destruct j as [|j]; [reflexivity|]. cbn [prev]. exact (Et j ltac:(lia)).
  Qed.
End Resp.

(** SR3: [Resp] under [BoundaryContentOn ResponseDomain] (the SR2 statements). *)
Definition ce_reach_bc early hostv part prof rp xr Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  ce_reach_rc early hostv part prof rp xr Hc Hp (bc_rc early hostv part prof rp xr Hx).
Definition rr_sd_k3_resp_bc early hostv part prof rp xr Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  rr_sd_k3_resp_rc early hostv part prof rp xr Hc Hp (bc_rc early hostv part prof rp xr Hx).

(** SR2: [Resp] under the full contract. *)
Definition ce_reach early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  ce_reach_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).
Definition rr_sd_k3_resp early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  rr_sd_k3_resp_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).


Lemma firstn_skipn_app {X} (l m : list X) k n : k + n <= length l ->
  firstn n (skipn k (l ++ m)) = firstn n (skipn k l).
Proof.
  intros L. rewrite skipn_app. replace (k - length l) with 0 by lia. rewrite skipn_O, firstn_app.
  rewrite length_skipn. replace (n - (length l - k)) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.

Lemma W_flat ans : W ans = flat_map (fun a => concat (map rser a)) ans.
Proof. unfold W. rewrite flat_map_concat_map. reflexivity. Qed.

(** ** INT07: both directions and the end-to-end theorem, one instance *)

Section Int.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile) (rp : RProfile).
  Variable xr : xreader.
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  Hypothesis Hx : ReadContractOn early hostv part prof rp xr.

  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RReachC := (RRReach early hostv part mr xr).

  (** INT07.  Within the scope of [pool_secure], with a response reader
      meeting [ExchangeRefinesOn ResponseDomain] (RC08), on every upstream connection [u]:
      - request direction: the back end's record [es] is unique and the
        configuration ([req_cs], [es], [es]) has no K3 violation;
      - response direction, when the back end wrote only answers: the
        configuration ([rends], [resp_ce], [resp_ce]) has no K3
        violation;
      - and each response [e] handed out on [u] is message [j] of the
        response configuration, whose bytes are exactly the back end's
        [j]-th answer; message [j] of the request configuration is
        exactly the bytes nginx wrote for the [j]-th log entry on [u],
        a request [e]'s own client committed from its own bytes; the
        back end read that message as [a], answered [a] with [ans], and
        [e] carries [ans] up to [rsp_sim]. *)
  Theorem int_secure_rc s u : RReachC s -> Bound (r_p s) -> Scope (r_p s) -> u < p_nu (r_p s) ->
    exists es, RecU hostv part prof (r_p s) u es /\ (forall es', RecU hostv part prof (r_p s) u es' -> es' = es) /\
      ~ MsgViolation (req_cs hostv part (r_p s) u) es es /\
      (r_bad (r_u s u) = false ->
        ~ MsgViolation (rends (r_ans (r_u s u))) (resp_ce s u) (resp_ce s u) /\
        forall e, In e (r_ev s) -> e_u e = u ->
          exists j q a ans,
            nth_error (filter (ev_on u) (r_ev s)) j = Some e /\
            nth_error (filter (up_is u) (p_log (r_p s))) j = Some (e_cl e, u, q) /\
            R.FromWire early (cwire (p_cl (r_p s) (e_cl e))) q /\
            firstn (nth j es 0 - prev es j) (skipn (prev es j) (D.bs (u_out (p_up (r_p s) u)))) =
              qw_bytes_sp (I.fw hostv part (T.fwq q)) /\
            nth_error (I.u_got (u_be (p_up (r_p s) u))) j = Some a /\
            req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
            prev (resp_ce s u) j = e_s e /\ nth j (resp_ce s u) 0 = e_t e /\
            nth_error (r_ans (r_u s u)) j = Some ans /\
            firstn (e_t e - e_s e) (skipn (e_s e) (r_in (r_u s u))) = concat (map rser ans) /\
            server_ok a ans = true /\ Forall2 rsp_sim ans (e_rs e)).
  Proof.
    intros Rs Bd Sc Hu.
    pose proof (rr_pool early hostv part mr xr s Rs) as Rp.
    destruct (pool_sd_k3 early hostv part prof Hc Hp (r_p s) u Rp Bd Sc Hu) as (es & Hr & Un & Le & Ee & K3).
    exists es. split; [exact Hr|]. split; [exact Un|]. split; [exact K3|].
    intros Hb. split; [exact (proj2 (proj2 (rr_sd_k3_resp_rc early hostv part prof rp xr Hc Hp Hx s u Rs Bd Sc Hu Hb)))|].
    intros e He Eu. subst u.
    destruct (rr_e2e_indexed_rc early hostv part prof rp xr Hc Hp Hx s e Rs Bd Sc He Hb)
      as (j & q & a & ans & Ej & _ & El & _ & _ & _ & Fw & Ea & Sa & Ean & Ok & Sim).
    assert (Lj : j < length es) by (rewrite Le; apply nth_error_Some; congruence).
    destruct (pool_sd_instance early hostv part prof Hc Hp (r_p s) (e_u e) es j Rp Bd Sc Hu Hr Lj)
      as (i' & q' & a' & El' & _ & _ & _ & _ & _ & _ & _ & Sl).
    rewrite El in El'. injection El' as <- <-.
    destruct (ce_reach_rc early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc (e_u e) Hu) as [_ H].
    destruct (ci_reach_rc early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc (e_u e) Hu Hb) as (Ein & D1 & _).
    destruct (H Hb j e Ej) as [Es Et].
    set (evs := filter (ev_on (e_u e)) (r_ev s)) in *.
    assert (Lj' : j < length evs) by (apply nth_error_Some; congruence).
    assert (Nt : forall k f, nth_error evs k = Some f -> nth k (resp_ce s (e_u e)) 0 = e_t f).
    { intros k f E. unfold resp_ce. fold evs. exact (nth_error_nth _ _ _ (map_nth_error e_t _ _ E)). }
    exists j, q, a, ans. split; [exact Ej|]. split; [exact El|]. split; [exact Fw|]. split; [exact Sl|].
    split; [exact Ea|]. split; [exact Sa|]. split; [|split; [exact (Nt j e Ej)|split; [exact Ean|split; [|split; [exact Ok|exact Sim]]]]].
    - rewrite Es. destruct j as [|j]; [reflexivity|]. cbn [prev].
      destruct (nth_error evs j) as [f|] eqn:Ef; [|apply nth_error_None in Ef; lia].
      rewrite (Nt j f Ef). exact (proj2 (H Hb j f Ef)).
    - rewrite Ein, Es, Et.
      assert (Lw : length (W (firstn (S j) (r_ans (r_u s (e_u e))))) <= length (W (r_ans (r_u s (e_u e))))).
      { rewrite (W_split (r_ans (r_u s (e_u e))) (S j)), length_app. lia. }
      assert (Lw0 : length (W (firstn j (r_ans (r_u s (e_u e))))) <= length (W (firstn (S j) (r_ans (r_u s (e_u e)))))).
      { rewrite (W_firstn_S _ _ _ Ean), length_app. lia. }
      rewrite firstn_skipn_app by lia. rewrite !W_flat.
      exact (carrier_slice (fun a0 => concat (map rser a0)) _ j ans Ean).
  Qed.
End Int.

(** SR3: [Int] under [BoundaryContentOn ResponseDomain] (the SR2 statement). *)
Definition int_secure_bc early hostv part prof rp xr Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  int_secure_rc early hostv part prof rp xr Hc Hp (bc_rc early hostv part prof rp xr Hx).

(** SR2: [Int] under the full contract. *)
Definition int_secure early hostv part prof rp xr Hc Hp (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  int_secure_bc early hostv part prof rp xr Hc Hp (refines_bc _ _ _ Hx).


(** ** INT07: K5 and the K1 diagnostic on the same configurations

    When every message [j] ends where request [j] ends, no request start
    before the last message end is skipped (K5 [Swallowed]) and the
    record agrees with the request ends ([Desync], hence [ProvFree] by
    [SDCarrier.h1_no_desync_provfree]). *)
Lemma aligned_k5 cs es : Incr cs -> length es <= length cs ->
  (forall j, j < length es -> nth j es 0 = nth j cs 0) ->
  ~ Swallowed cs es es /\ ~ Desync cs es.
Proof.
  intros Hc Le H. split.
  - intros (i & Li & Lt & N).
    destruct es as [|e0 es0] eqn:Ees; [cbn in Lt; lia|]. rewrite <- Ees in *.
    set (n := length es) in *. assert (Pn : 0 < n) by (unfold n; rewrite Ees; cbn; lia).
    replace (pred n) with (n - 1) in Lt by lia. rewrite (H (n - 1) ltac:(lia)) in Lt.
    assert (Li' : i < n).
    { destruct (Nat.lt_ge_cases i n) as [L|G]; [exact L|exfalso].
      destruct (Nat.eq_dec i (n - 1)) as [E|Ne]; [lia|].
      pose proof (incr_mono cs Hc (n - 1) i ltac:(lia) Li). lia. }
    apply (N i Li'). unfold ms. destruct i as [|i]; [reflexivity|]. cbn [prev]. exact (H i ltac:(lia)).
  - intros (j & Lj & N). apply N. assert (Lj' : j < length cs) by lia.
    rewrite (nth_error_nth' es 0 Lj), (nth_error_nth' cs 0 Lj'), (H j Lj). reflexivity.
Qed.

Theorem pool_sd_k5 early hostv part prof p u es : S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  PReach early hostv (spec_full_mr prof) p -> Bound p -> Scope p -> u < p_nu p -> RecU hostv part prof p u es ->
  ~ Swallowed (req_cs hostv part p u) es es /\ ~ Desync (req_cs hostv part p u) es /\
  ProvFree P_h1 (ctrace (req_cs hostv part p u) es).
Proof.
  intros Hc Hp Rp Bd Sc Hu Hr.
  pose proof (spec_full_exact_sp prof) as Ex. pose proof (spec_full_stable prof) as St.
  destruct (exact_runrec _ _ _ _ _ _ _ _ _ Ex St _ es Hr) as (L & H). cbn [betau s_got s_fwd] in L, H.
  destruct (pool_secure early hostv part prof p u Hc Hp Rp Bd Sc Hu) as (_ & Pf & _).
  pose proof (prefix_by_length _ _ _ Pf) as Lw. rewrite length_map in Lw.
  destruct (pu_reach early hostv part (spec_full_mr prof) Hc Hp p Rp Bd Sc u Hu) as [_ R2].
  pose proof (trace_safe _ _ _ _ _ _ _ _ _ (exact_tr _ _ _ _ _ _ _ _ _ Ex) St _ R2) as (F & _).
  assert (Ic : Incr (req_cs hostv part p u)) by (exact (ends_incr _ _ qw_bytes_sp qw_ok _ (fun w _ => qw_bytes_sp_ne w) F)).
  assert (Lc : length es <= length (req_cs hostv part p u)) by (unfold req_cs, up_ws; rewrite length_ends, length_map; rewrite ?length_map in Lw; lia).
  assert (Ej : forall j, j < length es -> nth j es 0 = nth j (req_cs hostv part p u) 0).
  { intros j Lj. rewrite (H j Lj). unfold req_cs. rewrite nth_ends by (unfold up_ws; rewrite length_map; rewrite ?length_map in Lw; lia). reflexivity. }
  destruct (aligned_k5 _ _ Ic Lc Ej) as [K5 D]. split; [exact K5|]. split; [exact D|].
  exact (h1_no_desync_provfree _ _ Ic D).
Qed.

Theorem rr_sd_k5_resp early hostv part prof rp xr s u : S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  ExchangeRefinesOn ResponseDomain xr rp -> RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) ->
  u < p_nu (r_p s) -> r_bad (r_u s u) = false ->
  ~ Swallowed (rends (r_ans (r_u s u))) (resp_ce s u) (resp_ce s u) /\ ~ Desync (rends (r_ans (r_u s u))) (resp_ce s u).
Proof.
  intros Hc Hp Hx Rs Bd Sc Hu Hb.
  destruct (rr_sd_k3_resp early hostv part prof rp xr Hc Hp Hx s u Rs Bd Sc Hu Hb) as (Le & Ej & _).
  destruct (ce_reach early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc u Hu) as [F _].
  exact (aligned_k5 _ _ (rends_incr _ F) Le Ej).
Qed.

Theorem rr_sd_k5_resp_rc early hostv part prof rp xr s u : S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  ReadContractOn early hostv part prof rp xr -> RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) ->
  u < p_nu (r_p s) -> r_bad (r_u s u) = false ->
  ~ Swallowed (rends (r_ans (r_u s u))) (resp_ce s u) (resp_ce s u) /\ ~ Desync (rends (r_ans (r_u s u))) (resp_ce s u).
Proof.
  intros Hc Hp Hx Rs Bd Sc Hu Hb.
  destruct (rr_sd_k3_resp_rc early hostv part prof rp xr Hc Hp Hx s u Rs Bd Sc Hu Hb) as (Le & Ej & _).
  destruct (ce_reach_rc early hostv part prof rp xr Hc Hp Hx s Rs Bd Sc u Hu) as [F _].
  exact (aligned_k5 _ _ (rends_incr _ F) Le Ej).
Qed.

Definition rr_sd_k5_resp_bc early hostv part prof rp xr s u Hc Hp (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  rr_sd_k5_resp_rc early hostv part prof rp xr s u Hc Hp (bc_rc early hostv part prof rp xr Hx).

(** ** Stated with [SDSpec.SmugglingFree]

    [SmugglingFree] (SD55) is the positive form of K3: every message is
    interval-clean.  Without K3 violation it holds outright, with no
    well-formedness premise. *)
Lemma not_violation_free cs ce me : ~ MsgViolation cs ce me -> SmugglingFree cs ce me.
Proof.
  intros N j Lj i k M. destruct k; [reflexivity|exfalso].
  apply N. exists j. split; [exact Lj|]. intros Cl. discriminate (Cl i KData M).
Qed.

Corollary pool_sd_free early hostv part prof p u : S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  PReach early hostv (spec_full_mr prof) p -> Bound p -> Scope p -> u < p_nu p ->
  exists es, RecU hostv part prof p u es /\ (forall es', RecU hostv part prof p u es' -> es' = es) /\
    SmugglingFree (req_cs hostv part p u) es es.
Proof.
  intros Hc Hp Rp Bd Sc Hu.
  destruct (pool_sd_k3 early hostv part prof Hc Hp p u Rp Bd Sc Hu) as (es & Hr & Un & _ & _ & K).
  exists es. split; [exact Hr|]. split; [exact Un|]. exact (not_violation_free _ _ _ K).
Qed.

Corollary rr_sd_free_resp early hostv part prof rp xr s u : S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  ExchangeRefinesOn ResponseDomain xr rp -> RRReach early hostv part (spec_full_mr prof) xr s -> Bound (r_p s) -> Scope (r_p s) ->
  u < p_nu (r_p s) -> r_bad (r_u s u) = false ->
  SmugglingFree (rends (r_ans (r_u s u))) (resp_ce s u) (resp_ce s u).
Proof.
  intros Hc Hp Hx Rs Bd Sc Hu Hb. apply not_violation_free.
  exact (proj2 (proj2 (rr_sd_k3_resp early hostv part prof rp xr Hc Hp Hx s u Rs Bd Sc Hu Hb))).
Qed.
