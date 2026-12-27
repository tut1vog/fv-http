(** * IV691 to IV700: a request that HAProxy has read in part

    HCC v1 asks for [ip], the interval of a read that has begun and is not
    complete.  Here it is a function of HAProxy's own state.

    Kept apart (IV693): octets received ([d_recvd]); octets in the input
    buffer ([d_buf]), which nobody need have looked at; octets that the
    program has gone through ([seen]); a request read to its end
    ([DBlk]).  [ip] is made from [seen] alone.

    - [seen] (IV694): in the header section it is [h1m->next], how far the
      parser has looked: nothing leaves the buffer there.  Behind it, it is
      the section and the content handed on, [next + (body_len - curr_len)];
    - [seen_none] (IV695): it is 0 exactly when no header call was made;
    - [partial] (IV696, IV697): on octets that begin with the text [u] of a
      request, [seen] is within [u], whatever arrived behind it.  In the
      header section it is before the end of [u]; within content of a known
      length it is [length u] less the octets still expected; at
      [H1_MSG_DONE] it is [length u];
    - [Ahead], [hap_ip]: behind the last completed request either no new
      request has begun ([None]: the h1s is the old one and its input side
      is blocked, so no call reads the buffer) or one has, by
      [HapNext.Next], and its state is at hand;
    - [ahead_fits] (IV698, IV699): the interval is not empty, begins where
      the last completed request ended, and lies in the next message that the
      client wrote.

    New premise: [HeadStop.HeadStops], proved for the label machine
    ([MachStop.mach_stops]).  Domain: between two calls, the next message is
    not CONNECT and has no Transfer-Encoding, HAProxy has neither refused
    nor abandoned it ([DGo]).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HFOctets HapReq HapFull RHccI.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HeadStop HapNext.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapSafe HeadEnd.
From IVLife Require HapReads HapReqC.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** How far the program has gone through the octets of the request at hand,
    from the fields of h1m. *)
Definition seen {K : Type} (w : dst K) : nat :=
  match d_st K w with MHdr _ => d_next K w | _ => d_next K w + N.to_nat (d_body K w - d_curr K w) end.

(** ** The body, by length *)
Lemma count_inv T n st fl len l hs b evs q : st = MData /\ hflag F_CHNK fl = false \/ st = MDone /\ len = 0%N ->
  HapRun T (head_req n st fl len l hs b) evs q ->
  q_next q = n /\ q_body q = len /\ skipn n b ++ h_recvd evs = q_data q ++ q_buf q /\ (N.of_nat (length (q_data q)) + q_curr q = len)%N /\ q_flags q = fl /\
  (st = MData /\ q_state q = MData \/ q_state q = MDone /\ q_curr q = 0%N).
Proof.
  intros St R. remember (head_req n st fl len l hs b) as q0 eqn:E0. induction R as [q0|q0 h q1 e q2 R IH S].
  - subst q0. cbn [head_req q_next q_body q_data q_buf q_curr q_flags q_state h_recvd flat_map app length]. rewrite app_nil_r. repeat (split; [reflexivity|]). destruct St as [(-> & _)|(-> & ->)]; auto.
  - destruct (IH E0) as (A1 & A2 & A3 & A4 & A5 & A6). unfold h_recvd in *. rewrite flat_map_app, app_assoc, A3. clear IH A3 R. cbn [flat_map].
    assert (Nm : forall k, q_state q1 <> MHdr k) by (intros k; destruct A6 as [(_ & A6)|(A6 & _)]; rewrite A6; discriminate).
    assert (Nc : hflag F_CHNK (q_flags q1) = false \/ q_state q1 = MDone) by (destruct A6 as [(E & _)|(A6 & _)]; [left; rewrite A5; destruct St as [(_ & F)|(F & _)]; [exact F|congruence]|right; exact A6]).
    destruct S; try (exfalso; eapply Nm; eassumption); try (exfalso; destruct A6 as [(_ & A6)|(A6 & _)]; congruence); cbn [q_next q_body q_data q_buf q_curr q_flags q_state hev_recv q_eat]; rewrite ?app_nil_r.
    + repeat (split; [first [assumption|rewrite <- app_assoc; reflexivity]|]). exact A6.
    + assert (Md : st = MData) by (destruct A6 as [(E & _)|(A6 & _)]; [exact E|congruence]). destruct Nc as [Nc|Nc]; [|congruence]. rewrite Nc.
      split; [exact A1|]. split; [exact A2|]. split; [rewrite <- app_assoc, firstn_skipn; reflexivity|]. split; [rewrite length_app, length_firstn; lia|]. split; [exact A5|].
      destruct (N.eqb_spec (q_curr q - N.of_nat k) 0) as [Z|Z]; [right; auto|left; auto].
    + split; [exact A1|]. split; [exact A2|]. split; [reflexivity|]. split; [exact A4|]. split; [exact A5|]. right. auto.
    + repeat (split; [assumption|]). split; [reflexivity|]. repeat (split; [assumption|]). exact A6.
Qed.
(** [h1m->next] is not written behind the header section. *)
Lemma next_const T q0 evs q : (forall k, q_state q0 <> MHdr k) -> HapRun T q0 evs q -> q_next q = q_next q0 /\ forall k, q_state q <> MHdr k.
Proof.
  intros N R. induction R as [q0|q0 h q1 e q2 R IH S]; [auto|]. destruct (IH N) as (E & N'). clear IH R.
  destruct S; try (exfalso; eapply N'; eassumption); cbn [q_next q_state q_eat q_fail]; (split; [exact E|]); intros j; try exact (N' j);
    repeat match goal with |- context [if ?b then _ else _] => destruct b end; congruence.
Qed.

Section PARTIAL.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)) (HS : HeadStops K C Kq).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Run := (DRun K Q (no_undo K) cap).

Lemma quiet_next h s : Quiet K C Kq h s -> sv_next K s <= length h.
Proof.
  intros X. induction X as [b|h s d X IH|h s s' X IH Hc _]; [rewrite (io_next _ _ _ IO); lia|rewrite length_app; lia|].
  destruct (inc_account K Kok C OK _ (quiet_run K C Kq _ _ X)) as (I & _). cbn [ip_sv ip_buf] in I. destruct (ic_wait _ _ _ OK _ _ _ _ I Hc) as (_ & _ & ->). lia.
Qed.
(** In the header section: nothing has left the buffer. *)
Lemma run_head B tr o w k : Run B tr (o, w) -> d_st K w = MHdr k -> d_stat K w = DGo -> d_buf K w = B ++ d_recvd K tr /\ Quiet K C Kq (B ++ d_recvd K tr) (d_sv K k w).
Proof.
  intros R S G. destruct (run_header K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ _ R S (or_introl G)) as (_ & m & P).
  destruct (quiet_point K Kq C _ _ _ _ P) as (E & X). auto.
Qed.
(** Behind it. *)
Lemma run_body B tr o w : Run B tr (o, w) -> (forall k, d_st K w <> MHdr k) -> d_stat K w = DGo ->
  exists h0 n st fl len l hs b evs, st_head (whole0 K C) h0 (HrDone n st fl len l hs) /\ 0 < n <= length h0 /\ head_next st fl len /\ skipn n b = skipn n h0 /\
    HapRun (whole0 K C) (head_req n st fl len l hs b) evs (d_view K w (offs o)) /\ B ++ d_recvd K tr = h0 ++ h_recvd evs.
Proof.
  intros R N G. destruct (demux_sem K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ R) as (r & Rs & A). unfold Agrees in A. rewrite G in A.
  destruct r as [b0 s|k p|q]; [exfalso; destruct A as (_ & _ & S & _); exact (N _ S)|destruct A|]. destruct A as (-> & _). inversion Rs as [| |q X]; subst. destruct X as [h0 b1 s m n st fl len l hs b' evs P (Hc & _) Hr E].
  destruct (quiet_point K Kq C _ _ _ _ P) as (-> & X). destruct (inc_account K Kok C OK _ (quiet_run K C Kq _ _ X)) as (I & _). cbn [ip_sv ip_buf] in I.
  pose proof (quiet_done K Kok C OK Kq QOK _ _ _ _ _ _ _ _ _ X Hc) as Hd. pose proof (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) as SO.
  destruct (ic_done _ _ _ OK _ _ _ _ _ _ _ _ _ I Hc) as (k & Hk & Hp). destruct (ic_buf _ _ _ OK _ _ _ _ _ _ _ _ _ Hk Hp) as (_ & Sb).
  exists h0, n, st, fl, len, l, hs, b', evs. split; [exact Hd|]. split; [exact (head_bound _ SO _ _ _ _ _ _ _ Hd)|]. split; [exact (head_state _ SO _ _ _ _ _ _ _ Hd)|]. auto.
Qed.

(** *** IV695: nothing was looked at *)
Definition is_head_call (e : dev K) : bool := match e with DHead _ _ _ => true | _ => false end.
Lemma seen_run B tr x : Run B tr x -> d_stat K (snd x) = DGo -> match d_st K (snd x) with MHdr _ => (d_next K (snd x) = 0 <-> existsb is_head_call tr = false) | _ => existsb is_head_call tr = true end.
Proof.
  intros R. induction R as [L|tr x e y R IH S]; intros G.
  - change (sv_next K (is_first K C) = 0 <-> false = false). rewrite (io_next _ _ _ IO). tauto.
  - rewrite existsb_app. cbn [existsb]. rewrite orb_false_r.
    assert (Sm : forall w w', snd x = w -> snd y = w' -> d_stat K w = DGo -> d_st K w' = d_st K w -> d_next K w' = d_next K w -> is_head_call e = false ->
       match d_st K (snd y) with MHdr _ => (d_next K (snd y) = 0 <-> existsb is_head_call tr || is_head_call e = false) | _ => existsb is_head_call tr || is_head_call e = true end).
    { intros w w' Ex Ey G0 E1 E2 E3. rewrite Ey, E1, E2, E3, orb_false_r, <- Ex. apply IH. rewrite Ex. exact G0. }
    destruct S; cbn [snd] in *; try discriminate G; cbn [set_buf set_eos set_stat set_sc set_hdr set_req set_tlr d_stat] in G.
    all: try (eapply Sm; [reflexivity|reflexivity|first [exact G|assumption]|reflexivity|reflexivity|reflexivity]).
    + (* payload *) assert (T : existsb is_head_call tr = true) by (specialize (IH ltac:(assumption)); match goal with S : d_st K w = MData |- _ => rewrite S in IH end; exact IH). rewrite T.
      cbn [set_body d_st]. destruct (_ =? 0)%N; [destruct (hflag _ _)|]; reflexivity.
    + (* a header call that waits *) cbn [set_hdr d_st d_next is_head_call]. rewrite orb_true_r. split; [|discriminate]. intros Z. exfalso.
      match goal with S : d_st K w = MHdr _ |- _ => destruct (run_header K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ _ R S (or_introl G)) as (T & m & P) end.
      cbn [offs] in T. subst t. destruct (point_account K Kok Q (no_undo K) (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ P) as (I & _). cbn [skipn] in *.
      match goal with H : is_call K Q _ _ _ |- _ => destruct (ic_wait _ _ _ (quiet_ok K Kok Kq C OK) _ _ _ _ I H) as (_ & _ & En) end. rewrite Z in En.
      match goal with H : d_buf K w <> [] |- _ => destruct (d_buf K w); [apply H; reflexivity|discriminate En] end.
    + (* one that finishes *) cbn [set_req d_st is_head_call]. rewrite orb_true_r. 
      match goal with S : d_st K w = MHdr _ |- _ => destruct (run_header K Kok Q (no_undo K) cap (quiet_ok K Kok Kq C OK) ltac:(discriminate) _ _ _ _ _ R S (or_introl G)) as (T & m & P) end.
      cbn [offs] in T. subst t. destruct (quiet_point K Kq C _ _ _ _ P) as (E & X). cbn [skipn] in *.
      match goal with H : is_call K Q _ _ _ |- _ => destruct H as (H & _); rewrite E in H; pose proof (quiet_done K Kok C OK Kq QOK _ _ _ _ _ _ _ _ _ X H) as Hd end.
      pose proof (head_state _ (ic_whole _ _ _ OK _ (qk_k0 K Kok C Kq QOK)) _ _ _ _ _ _ _ Hd) as Hn. destruct st; try reflexivity. destruct Hn.
    + (* nothing is undone *) match goal with H : no_undo K _ = Some _ |- _ => discriminate H end.
    + (* the body *) match goal with H : BodyCall _ _ _ _ _ _ _ _ |- _ => pose proof (body_stat K Q cap _ _ _ _ _ H) as Es; destruct H as (q' & Br & _ & _ & (dd & Ew & _) & _) end. rewrite Es in G.
      assert (T : existsb is_head_call tr = true) by (specialize (IH G); match goal with S : inbody (d_st K w) |- _ => destruct S as [S|[S|S]]; rewrite S in IH end; exact IH). rewrite T.
      destruct (d_st K w') eqn:Z; try reflexivity. exfalso. rewrite Ew in Z. cbn [set_body d_st] in Z. destruct Br as (Br & _).
      match goal with S : inbody (d_st K w) |- _ => refine (proj2 (run_whole K Q (sv_keep K (is_first K C)) (sv_keep K (is_first K C)) _ _ _ _ Br) _ Z); intros j; cbn [d_view q_state]; destruct S as [S|[S|S]]; rewrite S; discriminate end.
    + (* the trailers *) assert (T : existsb is_head_call tr = true) by (specialize (IH G); match goal with S : d_st K w = MTlr |- _ => rewrite S in IH end; exact IH). rewrite T. reflexivity.
    + (* the return *) destruct (d_st K w) eqn:S0; cbn [set_buf set_sc d_st d_next d_stat] in *; rewrite S0; cbn [is_head_call]; rewrite orb_false_r; specialize (IH G); try rewrite S0 in IH; exact IH.
Qed.
Lemma next_pos B tr o w : Run B tr (o, w) -> (forall k, d_st K w <> MHdr k) -> d_stat K w = DGo -> 0 < d_next K w.
Proof.
  intros R N G. destruct (run_body _ _ _ _ R N G) as (h0 & n & st & fl & len & l & hs & b & evs & _ & Bn & Hn & _ & Hr & _).
  destruct (next_const _ (head_req n st fl len l hs b) _ _ ltac:(intros k Z; cbn in Z; subst st; exact Hn) Hr) as (E & _). cbn [d_view q_next head_req] in E. lia.
Qed.
Theorem seen_none B tr o w : Run B tr (o, w) -> d_stat K w = DGo -> (seen w = 0 <-> existsb is_head_call tr = false).
Proof.
  intros R G. pose proof (seen_run _ _ _ R G) as X. cbn [snd] in X. unfold seen. destruct (d_st K w) as [k| | | | |] eqn:S; [exact X| | | | |];
    (rewrite X; split; [|discriminate]; intros Z; exfalso; pose proof (next_pos _ _ _ _ R ltac:(intros k; congruence) G); lia).
Qed.

(** *** IV696, IV697: within the message *)
Record Part (v u : bytes) (w : dst K) : Prop := mkPart {
  pt_got : seen w <= length v;
  pt_fits : seen w <= length u;
  pt_head : forall k, d_st K w = MHdr k -> seen w < length u /\ d_buf K w = v;
  pt_rest : (forall k, d_st K w <> MHdr k) -> d_buf K w = skipn (seen w) v /\ seen w + N.to_nat (d_curr K w) = length u /\ (d_st K w = MData \/ d_st K w = MDone /\ d_curr K w = 0%N) }.

Theorem partial B tr w u q cl z y : ReqOctets strict u q cl -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) = [] ->
  Run B tr (LOut, w) -> d_stat K w = DGo -> (B ++ d_recvd K tr) ++ z = u ++ y -> Part (B ++ d_recvd K tr) u w.
Proof.
  intros U Nc NT R G E. set (v := B ++ d_recvd K tr) in *. assert (Dc : (exists k, d_st K w = MHdr k) \/ forall k, d_st K w <> MHdr k) by (destruct (d_st K w); [left; eauto|right; discriminate..]). destruct Dc as [(k & S)|N].
  - destruct (run_head _ _ _ _ _ R S G) as (Eb & X). fold v in Eb, X. pose proof (quiet_next _ _ X) as Lv. cbn [d_sv sv_next] in Lv.
    destruct (octets_end _ _ _ U) as (a & r & X0 & Y0 & Ea & Na1 & Na2 & Eu).
    assert (L : d_next K w < length u).
    { rewrite Eu, !length_app. cbn [blank length]. destruct (Nat.lt_ge_cases (length v) (length X0 + 3)) as [Ls|Ls]; [lia|].
      assert (Ev : v = X0 ++ lf_cr_lf ++ firstn (length v - (length X0 + 3)) (Y0 ++ y)).
      { apply (f_equal (firstn (length v))) in E. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in E. rewrite E at 1. rewrite Eu, <- !app_assoc, firstn_app, firstn_all2 by lia. f_equal.
        change (blank ++ Y0 ++ y) with (lf_cr_lf ++ Y0 ++ y). rewrite firstn_app, firstn_all2 by (cbn; lia). f_equal. f_equal. cbn [lf_cr_lf length]. lia. }
      destruct v as [|a' v'] eqn:Dv; [cbn in Ls; lia|]. assert (a' = a) by (rewrite Ea in E; injection E as E _; exact E). subst a'.
      pose proof (HS _ _ a v' X0 _ X eq_refl Na1 Na2 Ev) as L. cbn [d_sv sv_next] in L. lia. }
    split; unfold seen; rewrite ?S; try lia; [auto|]. intros N. destruct (N _ eq_refl).
  - destruct (run_body _ _ _ _ R N G) as (h0 & n & st & fl & len & l & hs & b & evs & Hd & Bn & Hn & Sb & Hr & Ev). fold v in Ev. cbn [offs] in Hr.
    set (c := firstn n h0). set (x := skipn n h0). assert (Eh : h0 = c ++ x) by (symmetry; apply firstn_skipn). assert (Lc : length c = n) by (unfold c; rewrite length_firstn; lia).
    assert (Hd' : forall x', exists st', st' = st /\ (x' = x -> st_head (whole0 K C) (c ++ x') (HrDone (length c) st' fl len l hs))) by (intros x'; exists st; split; [reflexivity|intros ->; rewrite <- Eh, Lc; exact Hd]).
    destruct (Hd' x) as (? & -> & Hc). specialize (Hc eq_refl). clear Hd'.
    assert (Bc : length c <= cap) by (refine (head_within K Kok Kq C cap OK QOK _ _ _ _ c (x ++ h_recvd evs) st fl len l hs R N _ (ex_intro _ x Hc)); fold v; rewrite Ev, Eh, <- app_assoc; reflexivity).
    assert (Bz : (Z.of_nat (length c) <= 2147483647)%Z) by lia.
    assert (Rq : forall p, Req strict (u ++ y ++ p) q (y ++ p) cl) by (intros p; exact (proj2 U _)).
    assert (Es : forall p, u ++ y ++ p = c ++ x ++ h_recvd evs ++ z ++ p) by (intros p; rewrite app_assoc, <- E, Ev, Eh, <- !app_assoc; reflexivity).
    assert (Kd : st = MData /\ hflag F_CHNK fl = false \/ st = MDone /\ len = 0%N).
    { destruct st; cbn [head_next] in Hn; try tauto; exfalso. pose proof (Rq []) as RQ. rewrite Es in RQ.
      rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hc Bz RQ) in Nc. destruct (proj2 (head_at _ _ _ _ _ _ _ _ HR Hc Bz) Nc) as (t & k & K0 & Hk & _).
      destruct k as [|m|]; cbn in Hk; try congruence; try (destruct Hk; congruence). exact (head_kind _ _ _ _ _ _ _ (K0 _) RQ NT). }
    destruct (count_inv _ _ _ _ _ _ _ _ _ _ Kd Hr) as (A1 & A2 & A3 & A4 & A5 & A6). cbn [d_view q_next q_body q_data q_buf q_curr q_flags q_state skipn] in *. rewrite Sb in A3. fold x in A3.
    set (pad := repeat x00 (N.to_nat (d_curr K w))). set (more := d_buf K w ++ z ++ pad). set (m := N.to_nat (d_curr K w)) in *.
    assert (Lm : m <= length more) by (unfold more, pad; rewrite !length_app, repeat_length; lia).
    set (wb := d_data K w ++ firstn m more). assert (Lw : N.of_nat (length wb) = len) by (unfold wb; rewrite length_app, length_firstn; lia).
    assert (Rd : Reads (whole0 K C) c wb (HReqd l hs fl wb [])).
    { exists st, len. cbn [r_flags r_line r_hdrs r_data r_tlrs]. split; [exists x; exact Hc|]. destruct Kd as [(-> & _)|(-> & Z0)]; [exact (BoCount _ _ _ _ wb eq_refl Lw)|].
      assert (Z1 : wb = []) by (destruct wb; [reflexivity|cbn [length] in Lw; lia]). rewrite Z1. exact (BoNone _ _ _ _ eq_refl). }
    assert (Ea : u ++ y ++ pad = c ++ wb ++ skipn m more).
    { rewrite Es. f_equal. rewrite (app_assoc x), A3, <- (app_assoc (d_data K w)). change (d_buf K w ++ z ++ pad) with more. unfold wb. rewrite <- app_assoc, firstn_skipn. reflexivity. }
    pose proof (Rq pad) as RQ. rewrite Ea in RQ.
    destruct (reads_model _ _ _ _ _ _ _ _ _ HR Bz Rd RQ Nc NT) as (_ & cl' & M). destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ M RQ) as (_ & _ & _ & H4).
    assert (Lu : length u = n + N.to_nat len).
    { pose proof (f_equal (@length _) Ea) as L1. pose proof (f_equal (@length _) H4) as L2. rewrite !length_app in L1. rewrite length_app in L2. lia. }
    assert (Sn : seen w = n + length (d_data K w)) by (unfold seen; destruct (d_st K w) as [k| | | | |]; [destruct (N k eq_refl)|lia..]).
    assert (Ex : v = (c ++ d_data K w) ++ d_buf K w) by (rewrite Ev, Eh, <- !app_assoc; f_equal; exact A3).
    assert (Lx : length (c ++ d_data K w) = seen w) by (rewrite length_app, Lc, Sn; reflexivity).
    split.
    + rewrite Ex, length_app. lia.
    + lia.
    + intros k S. destruct (N k S).
    + intros _. split; [rewrite Ex, <- Lx, skipn_app, skipn_all, Nat.sub_diag; reflexivity|]. split; [fold m; lia|]. destruct A6 as [(_ & A6)|(A6 & A7)]; auto.
Qed.

(** ** Behind the last completed request *)

(** [r]: the octets received since the last request was complete.  [None]:
    the connection has no h1s but the one of that request, whose input side
    is blocked ([DBlk]); no call can begin ([ahead_blocked]), so whatever is
    in the buffer has not been read.  [Some w]: that h1s is gone, the next
    one has been created by the program's own functions, and has come to [w]
    without being complete, refused or cut. *)
Inductive Ahead (F : exec K) : octs -> option (dst K) -> Prop :=
| AhNone r : (r = [] \/ exists tr w, DStar K Q (no_undo K) cap (x_end F) tr (LOut, w) /\ d_recvd K tr = r /\ d_stat K w = DBlk) -> Ahead F r None
| AhSome c d e c' w1 tr w : fst (x_end F) = LOut -> At K kf c (snd (x_end F)) -> Next cap c d e c' -> At K kf c' w1 -> length (d_buf K (snd (x_end F)) ++ d) <= cap ->
    DStar K Q (no_undo K) cap (LOut, w1) tr (LOut, w) -> d_stat K w = DGo -> Ahead F (d ++ d_recvd K tr) (Some w).
Lemma ahead_blocked w e y : d_stat K w = DBlk -> DStep K Q (no_undo K) cap (LOut, w) e y -> e <> DEnter K.
Proof. intros G S. inversion S; subst; discriminate || congruence. Qed.

(** [ip], from the state.  The interval begins at the octets received so
    far less those that were left when the last request was complete. *)
Definition hap_ip (F : exec K) (nw : option (dst K)) : option (nat * nat) :=
  match nw with
  | None => None
  | Some w => if seen w =? 0 then None else let a := length (arrived K F) - length (LifeHS.left K (x_end F)) in Some (a, a + seen w)
  end.

Section FIRST.
Variables (qs : list request) (B : octs) (F : exec K) (us : list bytes) (vs : list request).
Hypotheses (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept F))) (LB : length B <= cap) (St : x_start F = begin K Q false B) (G : d_stat K (snd (x_end F)) = DBlk).
Hypothesis X : Exe K Q (no_undo K) kf cap cap F.
Hypothesis Tv : TextsOf us vs.
(** The domain, for the next message. *)
Definition NextOk : Prop := forall v, nth_error vs 0 = Some v -> req_method v <> m_connect /\ field_values s_transfer_encoding (req_fields v) = [].
Hypothesis Nv : NextOk.
Variables (r : octs) (nw : option (dst K)).
Hypotheses (Hn : Ahead F r nw) (W : exists z, xs (map ser qs ++ us) = arrived K F ++ r ++ z).

Lemma ahead_places : arrived K F = xs (map ser qs) ++ LifeHS.left K (x_end F) /\ length (arrived K F) - length (LifeHS.left K (x_end F)) = length (xs (map ser qs)) /\ exists z, xs us = LifeHS.left K (x_end F) ++ r ++ z.
Proof.
  destruct W as (z & E). assert (Wr : Wrote K qs F us) by (exists (r ++ z); exact E).
  destruct (reads_at K Kok Kq C kf OK QOK IO HR cap cap qs B F Hcap Hcap Pq Lq LB St G us X Wr) as (_ & Ea). split; [exact Ea|]. split; [rewrite Ea, length_app; lia|].
  exists z. rewrite xs_app, Ea, <- app_assoc in E. exact (app_inv_head _ _ _ E).
Qed.

(** What the state says of the message that it is in. *)
Theorem ahead_part w : nw = Some w -> seen w <> 0 -> exists u v, nth_error us 0 = Some u /\ nth_error vs 0 = Some v /\ Part (LifeHS.left K (x_end F) ++ r) u w.
Proof.
  intros -> S0. destruct ahead_places as (_ & _ & (z & E)). inversion Hn as [|c d e c' w1 tr w' Lo A N A' Lc D Gw]; subst.
  assert (IO' : InitOk K Q kf) by (destruct IO; constructor; assumption).
  destruct (next_start K Q kf IO' cap c _ d e c' w1 A N A') as (_ & _ & _ & _ & Ew).
  assert (Ew' : w1 = begin K Q e (d_buf K (snd (x_end F)) ++ d)) by exact Ew. rewrite Ew' in D.
  destruct (begin_run K Q (no_undo K) _ _ _ _ _ Lc D) as (tr' & R & V).
  assert (El : LifeHS.left K (x_end F) = d_buf K (snd (x_end F))) by (unfold LifeHS.left; rewrite Lo; reflexivity). rewrite El in *.
  assert (Ev : (d_buf K (snd (x_end F)) ++ d) ++ d_recvd K tr' = d_buf K (snd (x_end F)) ++ d ++ d_recvd K tr) by (rewrite V, <- app_assoc; reflexivity).
  pose proof Tv as T0. pose proof Nv as N0. unfold NextOk in N0. inversion T0 as [Hu Hv|u v us' vs' (cl & U) T Hu Hv]; rewrite <- Hu in E; rewrite <- Hv in N0.
  - exfalso. change (xs []) with (@nil byte) in E. symmetry in E. apply app_eq_nil in E as (E1 & E2). apply app_eq_nil in E2 as (E2 & _). apply app_eq_nil in E2 as (E2 & E3).
    rewrite E1, E2, E3 in Ev. cbn [app] in Ev.
    assert (Z : (exists k, d_st K w = MHdr k) \/ forall k, d_st K w <> MHdr k) by (destruct (d_st K w); [left; eauto|right; discriminate..]). destruct Z as [(k & Z)|Z].
    + destruct (run_head _ _ _ _ _ R Z Gw) as (_ & Q0). rewrite E1, E2 in Q0. cbn [app] in Q0. rewrite Ev in Q0. pose proof (quiet_next _ _ Q0) as L. cbn in L. unfold seen in S0. rewrite Z in S0. lia.
    + destruct (run_body _ _ _ _ R Z Gw) as (h0 & n & st & fl & len & l & hs & b & evs & _ & Bn & _ & _ & _ & E0). rewrite E1, E2 in E0. cbn [app] in E0. rewrite Ev in E0. symmetry in E0. apply app_eq_nil in E0 as (E0 & _). rewrite E0 in Bn. cbn in Bn. lia.
  - exists u, v. split; [reflexivity|]. split; [reflexivity|]. destruct (N0 v eq_refl) as (Nc & NT). rewrite xs_cons in E.
    pose proof (partial _ _ _ _ _ _ z (xs us') U Nc NT R Gw) as P. rewrite Ev in P. apply P. rewrite E, <- !app_assoc. reflexivity.
Qed.

(** IV698, IV699. *)
Theorem ahead_fits : (forall sp, hap_ip F nw = Some sp -> fst sp < snd sp) /\ HapReqC.Fits (HapReads.client_all qs us vs) (length qs) (hap_ip F nw).
Proof.
  unfold hap_ip. pose proof ahead_part as AP. destruct nw as [w|]; [|split; [discriminate|apply HapReqC.fits_none]]. destruct (Nat.eqb_spec (seen w) 0) as [Z|Z]; [split; [discriminate|apply HapReqC.fits_none]|].
  destruct ahead_places as (_ & -> & _). cbv zeta. destruct (AP w eq_refl Z) as (u & v & Eu & Ev & P). split.
  - intros sp E. injection E as <-. cbn [fst snd]. lia.
  - intros sp E. injection E as <-. do 2 eexists. split; [exact (HapReads.client_all_next qs us vs u v Eu Ev)|]. cbn [fst snd]. split; [reflexivity|]. pose proof (pt_fits _ _ _ P). lia.
Qed.
(** The interval ends at or before the octets received: no more is said to
    have been read than has arrived. *)
Theorem ahead_received sp : hap_ip F nw = Some sp -> snd sp <= length (arrived K F ++ r).
Proof.
  unfold hap_ip. pose proof ahead_part as AP. destruct nw as [w|]; [|discriminate]. destruct (Nat.eqb_spec (seen w) 0) as [Z|Z]; [discriminate|]. destruct ahead_places as (Ea & -> & _). cbv zeta.
  destruct (AP w eq_refl Z) as (u & v & _ & _ & P). intros E. injection E as <-. cbn [snd]. pose proof (pt_got _ _ _ P). rewrite length_app in *. apply (f_equal (@length _)) in Ea. rewrite length_app in Ea. lia.
Qed.
End FIRST.
End PARTIAL.
