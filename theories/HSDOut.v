(** * HSD-III-B part 2, B18: the two ends leave HTTP at the same response

    [TRHop.Out_]: where the client read a final response at the place the
    server gave one, the client left HTTP with it exactly where the server
    did.  It was a premise wherever it was used.  Here it holds of every
    run of HF whose framing [HSDEndsH.FramingsH] gives, once the ends of
    the responses agree and the client threw nothing away; H₁ gives that
    framing ([HSDH1Frame.h1_framings]).

    - [give_tunnel]: the server left HTTP with a final response exactly
      when that response, framed for the method of the client's request,
      is a tunnel ([Response.tunnel]).  Where the server framed it for a
      method of its own, the client's request is a HEAD and the response
      no change of protocol.
    - [s2_out]: the client read the same status and so switched on the
      same response; it never passed over a final response that the
      server framed rightly.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HSAlign TRLevel QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber HXRead Server TRStand TREnd TRPairs TROrigin TRAcross TRFound TRStandard HSRefuse HSDUnasked HSDEnds HSDWire HSDEndsH.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma wrote_fin m up ws w dd kk l r : Wrote m up ws w dd kk -> ws = l ++ [r] -> (exists u, RspOctets rstrict m u r kk) \/ (exists u, ByClose rstrict m u r /\ kk = CClose).
Proof.
  intros W. revert l. induction W as [r0 u k U _ _|r0 u B|r0 u k0 ws w0 d k U _ _ W IH]; intros l E.
  - destruct l as [|x l]; [injection E as <-; left; eauto|apply (f_equal (@List.length _)) in E; rewrite length_app in E; cbn in E; lia].
  - destruct l as [|x l]; [injection E as <-; right; eauto|apply (f_equal (@List.length _)) in E; rewrite length_app in E; cbn in E; lia].
  - destruct l as [|x l]; [injection E as -> ->; inversion W|injection E as -> E; exact (IH _ E)].
Qed.
Lemma marks_fin sw gs g sw' : In (g, true, sw') (marks sw gs) -> sw' = sw /\ exists l, gs = l ++ [g].
Proof.
  induction gs as [|h [|k gs] IH]; [intros []|intros [[= -> ->]|[]]; split; [reflexivity|exists []; reflexivity]|].
  change (marks sw (h :: k :: gs)) with ((h, false, false) :: marks sw (k :: gs)). intros [[=]|I]. destruct (IH I) as (E & l & El). split; [exact E|]. exists (h :: l). rewrite El. reflexivity.
Qed.
Lemma tunnel_head st : st <> 101 -> tunnel s_HEAD st = false.
Proof. intros N. unfold tunnel. replace (bytes_eqb s_HEAD s_CONNECT) with false by reflexivity. cbn. apply Nat.eqb_neq. exact N. Qed.
Lemma resp_tunnel rp eof m x r x' c : Resp rp eof m x r x' c -> (c = CTunnel <-> tunnel m (rsp_status r) = true).
Proof. intros R. split; [intros ->; exact (tunnel_status _ _ _ _ _ _ R)|exact (tunnel_kind _ _ _ _ _ _ _ R)]. Qed.
Lemma octets_tunnel rp m u r c : RspOctets rp m u r c -> (c = CTunnel <-> tunnel m (rsp_status r) = true).
Proof. intros U. exact (resp_tunnel _ _ _ _ _ _ _ (proj2 (U false) [])). Qed.
Lemma close_tunnel rp m u r : ByClose rp m u r -> tunnel m (rsp_status r) = false.
Proof. intros (minor & st & rs & fs & h & _ & _ & _ & Er & Tn & _). apply (f_equal rsp_status) in Er. cbn in Er. rewrite Er. exact Tn. Qed.
Lemma bodying_method c d k s q : JRun c d jfresh (k, s) -> s_mode s = Bodying q -> exists q', nth_error (c_sent k) (len (s_log s)) = Some q' /\ req_method q' = req_method q.
Proof.
  intros R M. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _). pose proof (server_log _ _ R2) as Q. rewrite M in Q.
  destruct (sequence_head _ _ _ _ _ _ _ _ _ _ Q (client_texts _ _ R1) (eq_trans (f_equal (fun x => x ++ c_left k) B) (eq_sym (app_assoc _ _ _)))) as (q' & N & Em & _).
  exists q'. auto.
Qed.

Section Std.
Variables (c : ccfg) (d : scfg).

(** ** The server's side *)
Theorem give_tunnel t k s g sw q : XRun c d t (k, s) -> FramingsH t k s -> In (g, true, sw) (gives_ t) -> nth_error (c_sent k) (ri_group g) = Some q ->
  sw = tunnel (req_method q) (rsp_status (ri_rsp g)).
Proof.
  intros X F Ig Q. pose proof (xrun_jrun _ _ _ _ X) as J. pose proof (proj2 (run_std c d _ _) X) as Rs. pose proof (gives_in _ _ _ _ Ig) as Gg.
  assert (Al : Alt t k (ri_group g) -> tunnel (req_method q) (rsp_status (ri_rsp g)) = false).
  { intros (Hq & Wg). rewrite (Hq q Q). destruct (Wg g Gg eq_refl) as (_ & _ & N). exact (tunnel_head _ N). }
  pose proof (F g Gg) as Fh.
  unfold gives_ in Ig. apply in_flat_map in Ig as (e & Ie & Ig'). apply in_split in Ie as (t1 & t2 & Et). subst t.
  destruct (run_at _ _ _ _ _ _ _ Rs) as ([k0 s0] & b1 & R0 & Sp). pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (kept_front c d _ _ _ _ X0 X) as Gr. pose proof (xrun_jrun _ _ _ _ X0) as J0.
  destruct Sp as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *.
  destruct e; cbn [ev_gives] in Ig'; try contradiction; cbn [server_ev SAsks asks SOccurs xfacts fst snd] in *; destruct O as (O & _).
  - (* an answer: not a switch *)
    destruct (marks_fin _ _ _ _ Ig') as (-> & l & El). destruct Fh as [Fg|A]; [|symmetry; exact (Al A)].
    destruct O as (_ & _ & a & kk & Na & Rp & Nt & _). destruct Fa as (_ & Ei & Ea & _).
    assert (Gi : ri_group g = s_done s0) by (assert (I0 : In g gs) by (rewrite El; apply in_or_app; right; now left); rewrite Ea in I0; rewrite (insts_group _ _ _ _ _ _ I0); exact Ei). rewrite Gi in Q, Fg.
    destruct (group_client_at _ _ _ _ _ _ _ _ _ _ J Fg (grows_nth _ _ _ _ (proj1 Gr) Na) Q Rp) as (dd & W).
    assert (Ew : map fst (s_pre s0) ++ news gs = (map fst (s_pre s0) ++ news l) ++ [ri_rsp g]) by (rewrite El; unfold news; rewrite map_app, app_assoc; reflexivity).
    destruct (wrote_fin _ _ _ _ _ _ _ _ W Ew) as [(u & U)|(u & C & _)].
    + destruct (tunnel (req_method q) (rsp_status (ri_rsp g))) eqn:T; [|reflexivity]. destruct (Nt (proj2 (octets_tunnel _ _ _ _ _ U) T)).
    + symmetry. exact (close_tunnel _ _ _ _ C).
  - (* a switch *)
    destruct (marks_fin _ _ _ _ Ig') as (-> & l & El). destruct O as (_ & _ & a & Na & _ & Rp & _). destruct Fa as (_ & Ei & Ea & _).
    assert (Gi : ri_group g = s_done s0) by (assert (I0 : In g gs) by (rewrite El; apply in_or_app; right; now left); rewrite Ea in I0; rewrite (insts_group _ _ _ _ _ _ I0); exact Ei).
    assert (Ew : map fst (s_pre s0) ++ news gs = (map fst (s_pre s0) ++ news l) ++ [ri_rsp g]) by (rewrite El; unfold news; rewrite map_app, app_assoc; reflexivity).
    pose proof (grows_nth _ _ _ _ (proj1 Gr) Na) as Na'. rewrite <- Gi in Na'.
    destruct Fh as [Fg|(Hq & Wg)].
    + destruct (group_client_at _ _ _ _ _ _ _ _ _ _ J Fg Na' Q Rp) as (dd & W).
      destruct (wrote_fin _ _ _ _ _ _ _ _ W Ew) as [(u & U)|(u & _ & E)]; [symmetry; exact (proj1 (octets_tunnel _ _ _ _ _ U) eq_refl)|discriminate E].
    + exfalso. specialize (Hq q Q). destruct (Wg g Gg eq_refl) as (_ & _ & N). pose proof (tunnel_head _ N) as Th.
      destruct a as [q'|st' m'|m'].
      * destruct (conn_requests _ _ _ _ _ _ J Na') as (q0 & Q0 & Sm & _). rewrite Q in Q0. injection Q0 as <-. destruct Rp as (dd & W).
        destruct (wrote_fin _ _ _ _ _ _ _ _ W Ew) as [(u & U)|(u & _ & E)]; [|discriminate E].
        pose proof (proj1 (octets_tunnel _ _ _ _ _ U) eq_refl) as T. rewrite <- (proj1 Sm), Hq, Th in T. discriminate T.
      * destruct Rp as (r & dd & Er & _ & W). rewrite Ew in Er. apply (f_equal (@rev _)) in Er. rewrite rev_app_distr in Er. cbn in Er. injection Er as <- _.
        destruct (wrote_fin _ _ _ _ _ _ [] _ W eq_refl) as [(u & U)|(u & _ & E)]; [|discriminate E].
        pose proof (proj1 (octets_tunnel _ _ _ _ _ U) eq_refl) as T.
        destruct (conn_refused_method _ _ _ _ _ _ _ _ J Na' Q) as [->|(_ & Nc)]; [rewrite Hq, Th in T; discriminate T|].
        unfold tunnel in T. destruct (bytes_eqb m' s_CONNECT) eqn:Ec; [apply bytes_eqb_eq in Ec; contradiction|]. cbn in T. apply Nat.eqb_eq in T. contradiction.
      * exact (idled_not_tunnel _ _ _ Rp).
  - (* an early response: not a switch *)
    destruct Ig' as [[= -> _ <-]|[]]. destruct Fh as [_|A]; [|symmetry; exact (Al A)].
    destruct O as (_ & _ & _ & _ & qh & kk & Mq & U & Nt & _). destruct Fa as (_ & Gd & Ed & _).
    destruct (bodying_method _ _ _ _ _ J0 Mq) as (q' & Nq & Em). pose proof (grows_nth _ _ _ _ (proj1 (proj2 (proj2 Gr))) Nq) as Nq'. cbn [fst] in Nq'.
    rewrite Gd, Ed, Nq' in Q. injection Q as <-. rewrite Em.
    destruct (tunnel (req_method qh) (rsp_status (ri_rsp g))) eqn:T; [|reflexivity]. destruct (Nt (proj2 (octets_tunnel _ _ _ _ _ U) T)).
Qed.

(** ** [Out_] *)
Theorem s2_out t b : XRun c d t b -> FramingsH t (fst b) (snd b) -> Straight_ t -> Ends_ t -> Out_ t.
Proof.
  intros R F St En g sw i z w Ig If Lz.
  unfold files_ in If. apply in_flat_map in If as (e & Ie & Ie'). apply in_split in Ie as (t1 & t2 & Et). subst t.
  pose proof (proj2 (run_std c d _ _) R) as Rs. pose proof (solid_std d) as So. destruct (run_at _ _ _ _ _ _ _ Rs) as ([k s] & b1 & R0 & Sp).
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (HSDEndsH.framings_front c d _ _ _ _ X0 R F) as F0. cbn [fst snd] in F0.
  assert (St1 : Straight_ t1) by (unfold Straight_ in *; rewrite forallb_app in St; now apply andb_true_iff in St).
  pose proof (ends_h c d _ _ X0 F0 St1) as En1.
  destruct (HSDEndsH.next_read c d _ _ _ _ _ _ _ _ _ R F St En1 Ie') as (g' & l & s1 & Ig1 & Ea & Gn & -> & _).
  assert (E : (g', true, s1) = (g, true, sw)) by (apply (give_same _ _ _ So _ _ _ _ Rs (gives_split _ _ _ Ig1) Ig); cbn; exact Ea).
  injection E as -> ->. clear Ea.
  pose proof (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) Sp) as S1.
  destruct (TRStandard.file_takes _ _ _ _ _ _ _ _ _ _ _ _ X0 S1 Ie') as (Ei & Ag & _).
  destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB.
  destruct (gens_lie _ _ _ So _ _ R0) as [Ti _]. pose proof (gives_in _ _ _ _ Ig1) as Gg.
  destruct (text_place t1 g Ti Gg) as (P & Y & Ex & Lp).
  assert (Es : c_in k ++ B ++ s_left s = ri_text g ++ Y).
  { destruct (mades_tile ToClient _ _ _ _ X0) as [_ Tx]. rewrite <- (state_outs _ _ _ ToClient _ _ R0) in Tx. cbn [s_side to_go snd] in Tx. assert (Em : mades ToClient t1 = map IRsp (gens t1)) by (unfold mades, gens; clear; induction t1 as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Em, Ex, EB in Tx.
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Kr)) as (p & Ep). rewrite Ep, <- !app_assoc in Tx. symmetry. refine (same_front _ _ _ _ Tx _). rewrite Lp, Ag. unfold kpos. rewrite Ep, length_app. lia. }
  destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Kr) as Ki. destruct (ki_waits _ _ Ki) as (dn & Ew).
  assert (Qw : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (ri_group g) = Some q) by (intros q0 os E0; rewrite Gn, Ei, (owner_at _ _ Ew), Ew, E0, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Mr : forall m, reads k -> switched (after_final m (c_mode k)) = false) by (intros m [M|M]; unfold after_final; destruct (says_close _); rewrite ?M; reflexivity).
  destruct S1 as (O & _ & _). unfold Occurs in O.
  destruct e; cbn [ev_files] in Ie'; try contradiction; destruct Ie' as [Ef|[]]; injection Ef as E1 E2 E3 E4 E5; subst; cbn [server_ev KOccurs fst snd] in O; destruct O as ((Rd & O) & _).
  - (* a response read *)
    destruct O as (q & os & ck & W & Cs & Fn & Em). pose proof (Qw _ _ W) as Q. match type of Cs with ClientSays _ _ _ _ (CRead _ ?x _) => set (x' := x) in * end. rewrite (give_tunnel _ _ _ _ _ _ X0 F0 Ig1 Q).
    destruct (asked_text c d _ _ _ _ _ X0 F0 Gg Q) as [(h & V)|Cv]; destruct (client_reads _ _ _ _ _ _ _ Cs) as [(u & Ec & U)|(_ & C & _ & ->)].
    + pose proof (proj2 (V false) Y) as Z1. pose proof (proj2 (U false) (x' ++ B ++ s_left s)) as Z2. cbv beta in Z1, Z2.
      rewrite app_assoc, <- Ec, Es in Z2. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ Z1 Z2) as [Sm _]. rewrite (proj1 (proj2 Sm)).
      pose proof (octets_tunnel _ _ _ _ _ U) as T. subst m. destruct ck.
      * rewrite (Mr _ Rd). destruct (tunnel _ _) eqn:Tt; [discriminate (proj2 T eq_refl)|reflexivity].
      * destruct (tunnel _ _) eqn:Tt; [discriminate (proj2 T eq_refl)|reflexivity].
      * rewrite (proj1 T eq_refl). reflexivity.
    + exfalso. exact (not_close _ _ _ _ _ _ _ _ _ _ V C (eq_sym Es) (rprofile_le_lenient _) (fun x r H => H)).
    + exfalso. rewrite Ec, <- app_assoc in Es. exact (not_close _ _ _ _ _ _ _ _ _ _ U Cv Es (rprofile_le_lenient _) (fun x r => byclose_mono _ x r)).
    + subst m. rewrite (close_tunnel _ _ _ _ Cv). reflexivity.
  - (* a response passed over *)
    destruct O as (q & os & W & Cs & _ & Fn & Em). pose proof (Qw _ _ W) as Q. rewrite (give_tunnel _ _ _ _ _ _ X0 F0 Ig1 Q). subst m. rewrite (Mr _ Rd).
    destruct (asked_text c d _ _ _ _ _ X0 F0 Gg Q) as [(h & V)|Cv]; [exfalso|exact (close_tunnel _ _ _ _ Cv)].
    inversion Cs as [| Ra _ | | | |]; subst. apply Ra. exists (B ++ s_left s), false, (ri_rsp g), Y, h. split; [|discriminate].
    rewrite Es. exact (Resp_mono _ _ (rprofile_le_strict_floor _) _ _ _ _ _ _ (proj2 (V false) Y)).
Qed.
End Std.
