(** * SD-2.0-I: the switch of protocol, by the rules of both ends (SD2-08)

    [left_is]: the origin has left HTTP exactly if what it wrote ends in a
    tunnel.  [run_level]: in an orderly execution of HF no switch is one
    end's alone.  [other_level]: a client that takes the other mode is
    refused, and only then. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFXRun HFXInst HFXOctets TREnd TRSync.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation last_ ws := (rsp_status (last ws none_yet)).

Lemma tunnel_kind rp eof m x r x' c : Resp rp eof m x r x' c -> tunnel m (rsp_status r) = true -> c = CTunnel.
Proof. intros R T. destruct R as [? maj minor st rs fs x1 b tr ? c0 ? H M B K]. cbn [rsp_status] in T. inversion B; subst; try congruence; exact K. Qed.
Lemma octets_kind m u r k : RspOctets rstrict m u r k -> (k = CTunnel <-> tunnel m (rsp_status r) = true).
Proof. intros U. split; [intros ->; exact (tunnel_status _ _ _ _ _ _ (proj2 (U false) []))|exact (tunnel_kind _ _ _ _ _ _ _ (proj2 (U false) []))]. Qed.
Lemma wrote_kind m up ws w d k : Wrote m up ws w d k -> (k = CTunnel <-> tunnel m (last_ ws) = true).
Proof.
  induction 1 as [r u k U I0 Up|r u B|r u k0 ws w d k U I0 _ W IH].
  - exact (octets_kind _ _ _ _ U).
  - cbn [last]. destruct B as (minor & st & rs & fs & h & _ & _ & _ & E & T & _). rewrite E. cbn [rsp_status]. rewrite T. split; discriminate.
  - rewrite (last_cons_ne _ _ _ (HFSwitch.wrote_nonempty _ _ _ _ _ _ W)). exact IH.
Qed.
Lemma wrote_final m up ws w d k : Wrote m up ws w d k -> interim_up up (last_ ws) = false.
Proof.
  induction 1 as [r u k U I0 Up|r u B|r u k0 ws w d k U I0 _ W IH].
  - cbn [last]. unfold interim_up. rewrite I0. destruct (Nat.eqb_spec (rsp_status r) 101) as [E|E]; [rewrite (Up E); reflexivity|now rewrite andb_false_r].
  - cbn [last]. destruct (byclose_final _ _ _ B) as [I0 N]. unfold interim_up. rewrite I0, (proj2 (Nat.eqb_neq _ _) N). apply andb_false_r.
  - rewrite (last_cons_ne _ _ _ (HFSwitch.wrote_nonempty _ _ _ _ _ _ W)). exact IH.
Qed.
Lemma replied_kind a ws w k w' k' : Replied a ws w k -> Replied a ws w' k' -> k = CTunnel -> k' = CTunnel.
Proof.
  destruct a as [q|st m|m]; cbn [Replied].
  - intros (d & W) (d' & W') E. apply (wrote_kind _ _ _ _ _ _ W'), (wrote_kind _ _ _ _ _ _ W), E.
  - intros (r & d & -> & _ & W) (r' & d' & E' & _ & W') E. injection E' as <-. apply (wrote_kind _ _ _ _ _ _ W'), (wrote_kind _ _ _ _ _ _ W), E.
  - intros (r & d & -> & _ & W) (r' & d' & E' & _ & W') E. injection E' as <-. apply (wrote_kind _ _ _ _ _ _ W'), (wrote_kind _ _ _ _ _ _ W), E.
Qed.

(** ** The origin's word: it left HTTP at [i] exactly if what it wrote for
    [i] ends in a tunnel *)
Definition Tunnels (s : sconn) (i : nat) : Prop := exists a ws w, nth_error (s_log s) i = Some a /\ nth_error (s_said s) i = Some ws /\ Replied a ws w CTunnel.
Lemma left_snoc t e i : Left (t ++ [e]) i <-> Left t i \/ exists gs, e = XsSwitch i gs.
Proof.
  split; [intros (gs & I); apply in_app_or in I as [I|[I|[]]]; [left; now exists gs|right; now exists gs]|]. intros [(gs & I)|(gs & ->)]; exists gs; apply in_or_app; [now left|right; now left].
Qed.
Lemma tunnels_more s s' i : Grows (s_log s) (s_log s') -> s_said s' = s_said s -> len (s_said s) <= len (s_log s) -> (Tunnels s' i <-> Tunnels s i).
Proof.
  intros G Sa L. unfold Tunnels. rewrite Sa. split; intros (a & ws & w & N & M & R); exists a, ws, w; (split; [|auto]); [|exact (grows_nth _ _ _ _ G N)].
  assert (Li : i < len (s_said s)) by (apply nth_error_Some; now rewrite M). destruct (nth_error (s_log s) i) as [b|] eqn:Q; [|apply nth_error_None in Q; lia]. pose proof (grows_nth _ _ _ _ G Q). congruence.
Qed.
Lemma snoc_nth {A} (l : list A) x i y : nth_error (l ++ [x]) i = Some y -> nth_error l i = Some y \/ i = len l /\ x = y.
Proof.
  intros N. destruct (Nat.lt_ge_cases i (len l)) as [L|L]; [left; now rewrite nth_error_app1 in N|right]. rewrite nth_error_app2 in N by exact L. destruct (i - len l) as [|j] eqn:E; [injection N as ->; split; [lia|reflexivity]|destruct j; discriminate N].
Qed.
Theorem left_is c d t k s : XRun c d t (k, s) -> forall i, Left t i <-> Tunnels s i.
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH S]; intros k s Eb i.
  - injection Eb as <- <-. split; [intros (gs & [])|intros (a & ws & w & N & _); destruct i; discriminate N].
  - specialize (IH _ _ eq_refl i). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & R2 & _). pose proof (said_done _ _ R2) as Ls. pose proof (si_done _ _ (run_inv _ _ _ (fresh_inv d) R2)) as Ld.
    destruct S as (O & E & Fa). rewrite Eb in E. unfold xapply in E. cbn [fst snd] in E, Fa. injection E as _ ->. rewrite left_snoc, IH. unfold Occurs in O. cbn [fst snd] in O.
    destruct (server_ev e) eqn:Sv.
    2: { rewrite (sapply_client _ _ Sv). split; [intros [H|(gs & ->)]; [exact H|discriminate Sv]|now left]. }
    destruct O as (O & _). destruct e; try discriminate Sv; cbn [sapply SOccurs xfacts fst snd] in *.
    all: try (match goal with |- context [Tunnels ?y ?j \/ _] => match goal with |- _ <-> Tunnels ?x _ => rewrite (tunnels_more y x j) end end; [|cbn [s_log]; first [exists []; symmetry; apply app_nil_r|eexists; reflexivity]|reflexivity|lia]; split; [intros [H|(gs' & H)]; [exact H|discriminate H]|now left]).
    + destruct Fa as (_ & -> & _). destruct O as (_ & _ & a & kk & N & Rp & T & _). unfold Tunnels. cbn [s_log s_said]. split.
      * intros [(a' & ws & w & N1 & N2 & Rq)|(gs' & H)]; [|discriminate H]. exists a', ws, w. split; [exact N1|]. split; [|exact Rq]. rewrite nth_error_app1; [exact N2|]. apply nth_error_Some. now rewrite N2.
      * intros (a' & ws & w & N1 & N2 & Rq). left. apply snoc_nth in N2 as [N2|[Ei Ew]]; [now exists a', ws, w|]. subst ws. rewrite Ei, Ls, N in N1. injection N1 as <-. destruct (T (replied_kind _ _ _ _ _ _ Rq Rp eq_refl)).
    + destruct Fa as (_ & -> & _). destruct O as (_ & _ & a & N & _ & Rp & _). unfold Tunnels. cbn [s_log s_said]. split.
      * intros [(a' & ws & w & N1 & N2 & Rq)|(gs' & H)].
        -- exists a', ws, w. split; [exact N1|]. split; [|exact Rq]. rewrite nth_error_app1; [exact N2|]. apply nth_error_Some. now rewrite N2.
        -- injection H as <- <-. eexists a, _, _. split; [exact N|]. split; [rewrite nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity|exact Rp].
      * intros (a' & ws & w & N1 & N2 & Rq). apply snoc_nth in N2 as [N2|[Ei Ew]]; [left; now exists a', ws, w|right]. rewrite Ei, Ls. eexists. reflexivity.
Qed.

(** ** No execution of HF is refused (SD2-08) *)
(** The client awaits what the origin answers, the origin frames as the
    client does, and the client finishes no exchange before the origin has
    the request whole. *)
Definition Orderly (c : ccfg) (d : scfg) (t : list xev) : Prop := forall t1 t2 k s, t = t1 ++ t2 -> XRun c d t1 (k, s) -> Steady c d (k, s) /\ Framings k s /\ c_owner k <= s_done s.
Lemma last_sent ws l r : Forall2 SentAs ws (l ++ [r]) -> last_ ws = rsp_status r.
Proof. intros F. apply Forall2_app_inv_r in F as (u & v & _ & F2 & ->). inversion F2 as [|x y v' l' S F3]; subst. inversion F3; subst. rewrite last_last. exact (proj1 (proj2 S)). Qed.
Section Final.
Variables (c : ccfg) (d : scfg) (t1 : list xev) (e : xev) (i : nat) (m : cmode) (k0 : cconn) (s0 : sconn) (b1 : cconn * sconn).
Hypothesis R0 : XRun c d t1 (k0, s0).
Hypothesis St : XStep c d (k0, s0) e b1.
Hypothesis Or : Orderly c d (t1 ++ [e]).
Hypothesis T : Takes e i m.
Lemma final_taken : exists q os a ws w h dd, c_wait k0 = q :: os /\ i = c_owner k0 /\ nth_error (c_sent k0) i = Some q /\ nth_error (s_log s0) i = Some a /\ nth_error (s_said s0) i = Some ws /\ Replied a ws w h /\
  Wrote (req_method q) (offers_upgrade q) ws w dd h /\ Forall2 SentAs ws (got_of i (c_got (fst b1))) /\ (Left t1 i <-> tunnel (req_method q) (last_ ws) = true).
Proof.
  pose proof (XR_step _ _ _ _ _ _ R0 St) as R1. destruct b1 as [k1 s1]. destruct (Or _ [] k1 s1 (eq_sym (app_nil_r _)) R1) as (Sy & Fr & Ow). pose proof St as (O & Ea & Fa). unfold xapply in Ea. cbn [fst snd] in Ea. injection Ea as Ek Es.
  assert (Sv : server_ev e = false) by (destruct T as [(? & ? & ? & ->)|(? & ? & ? & ->)]; reflexivity). rewrite (sapply_client _ _ Sv) in Es. subst s1. unfold Occurs in O. rewrite Sv in O. destruct O as (O & _). cbn [fst snd] in *.
  destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R0)) as (Rk & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI. destruct (ki_waits _ _ KI) as (dn & Ed). pose proof (owner_at _ _ Ed) as Eo.
  assert (W : exists q os, c_wait k0 = q :: os /\ i = c_owner k0 /\ c_sent k1 = c_sent k0 /\ c_wait k1 = os).
  { subst k1. destruct T as [(r & a & z & ->)|(st & a & z & ->)]; cbn [kapply KOccurs xfacts fst snd c_sent c_wait] in *; destruct Fa as (-> & _); [destruct O as (_ & q & os & ck & W & _)|destruct O as (_ & q & os & W & _)]; exists q, os; rewrite W; auto. }
  destruct W as (q & os & W & -> & S1 & W1). assert (O1 : c_owner k1 = S (c_owner k0)) by (unfold c_owner in *; rewrite S1, W1, Ed, W, length_app in *; cbn [len] in *; lia).
  destruct (conn_exchange _ _ _ _ (c_owner k0) Sy Fr ltac:(lia) ltac:(lia)) as (q' & a & ws & w & h & u & y & Nq & Na & Ns & _ & _ & _ & _ & _ & Rp & F2). rewrite S1 in Nq.
  assert (q' = q) as -> by (rewrite Ed, Eo, nth_error_app2, Nat.sub_diag, W in Nq by lia; cbn in Nq; congruence).
  assert (Nq1 : nth_error (c_sent k1) (c_owner k0) = Some q) by (now rewrite S1). destruct (group_client _ _ _ _ _ _ _ _ _ _ (steady_run _ _ _ Sy) Fr Na Nq1 Rp) as (dd & Wr).
  exists q, os, a, ws, w, h, dd. do 8 (split; [assumption || reflexivity|]). rewrite (left_is _ _ _ _ _ R0), <- (wrote_kind _ _ _ _ _ _ Wr). split.
  - intros (a2 & ws2 & w2 & N1 & N2 & Rq). rewrite Na in N1. rewrite Ns in N2. injection N1 as <-. injection N2 as <-. exact (replied_kind _ _ _ _ _ _ Rq Rp eq_refl).
  - intros ->. exists a, ws, w. auto.
Qed.
(** Whatever the client makes of it, the origin has left HTTP exactly if
    the final response read is a 101, or a 2xx to CONNECT. *)
Theorem read_level r a z : e = XcRead i r a z true m -> exists q, nth_error (c_sent k0) i = Some q /\ (Left t1 i <-> tunnel (req_method q) (rsp_status r) = true) /\ (m = MSwitched <-> tunnel (req_method q) (rsp_status r) = true).
Proof.
  intros E. destruct final_taken as (q & os & a' & ws & w & h & dd & W & Ei & Nq & _ & _ & _ & _ & F2 & L). exists q. split; [exact Nq|]. pose proof St as (O & Ea & _). subst e. unfold Occurs, xapply in *. cbn [fst snd server_ev KOccurs kapply] in *. destruct O as ((Rd & q' & os' & ck & W' & Cs & _ & Em) & _).
  rewrite Ea in F2. cbn [fst c_got] in F2. rewrite got_of_snoc, Nat.eqb_refl in F2. apply last_sent in F2. rewrite W in W'. injection W' as <- <-. split; [now rewrite <- F2|].
  assert (C1 : m = MSwitched <-> ck = CTunnel).
  { rewrite Em. unfold after_final. unfold reads in Rd. destruct ck; [destruct (says_close _); [split; discriminate|]|split; discriminate|tauto]. split; [intros X; rewrite X in Rd; destruct Rd; discriminate|discriminate]. }
  rewrite C1. inversion Cs; subst; split; [intros ->; eapply tunnel_status; eassumption|intros X; eapply tunnel_kind; eassumption].
Qed.
Lemma none_skipped st a z : e <> XcSkip i st a z true m.
Proof.
  intros E. destruct final_taken as (q & os & a' & ws & w & h & dd & W & Ei & Nq & _ & _ & _ & Wr & F2 & _). pose proof St as (_ & Ea & _). subst e. unfold xapply in Ea. cbn [fst snd kapply] in Ea. rewrite Ea in F2. cbn [fst c_got] in F2. pose proof (wrote_final _ _ _ _ _ _ Wr) as Fi.
  destruct (got_of i (c_got k0)) as [|r l _] eqn:Eg using rev_ind; [inversion F2; subst; exact (HFSwitch.wrote_nonempty _ _ _ _ _ _ Wr eq_refl)|]. pose proof (last_sent _ _ _ F2) as El.
  assert (I : In (i, r) (c_got k0)) by (apply in_got_of; rewrite Eg; apply in_elt). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R0)) as (Rk & _).
  pose proof (ki_final _ _ (krun_inv _ _ _ (cfresh_inv c) Rk) _ _ _ I Nq) as Kf. unfold is_final in Kf. rewrite <- El, Fi in Kf. specialize (Kf eq_refl). lia.
Qed.
End Final.
Lemma orderly_first c d t t' : Orderly c d (t ++ t') -> Orderly c d t.
Proof. intros O t1 t2 k s E. apply (O t1 (t2 ++ t')). now rewrite E, app_assoc. Qed.
Theorem run_level c d t b : XRun c d t b -> Orderly c d t -> ~ BadSwitch t.
Proof.
  intros R Or (t1 & e & t2 & i & m & E & T & N). subst t. destruct (split_run _ _ _ _ _ _ R) as ([k0 s0] & b1 & R0 & St). change (e :: t2) with ([e] ++ t2) in Or. rewrite app_assoc in Or. apply orderly_first in Or.
  destruct T as [(r & a & z & E)|(st & a & z & E)].
  - destruct (read_level _ _ _ _ i m _ _ _ R0 St Or ltac:(left; eauto) r a z E) as (q & _ & L & M). apply N. now rewrite L.
  - exact (none_skipped _ _ _ _ i m _ _ _ R0 St Or ltac:(right; eauto) st a z E).
Qed.
(** A client that takes another mode than the framing gives is refused,
    and only such a one. *)
Lemma switch_snoc t e : BadSwitch (t ++ [e]) <-> BadSwitch t \/ exists i m, Takes e i m /\ ~ (m = MSwitched <-> Left t i).
Proof.
  split.
  - intros (t1 & x & t2 & i & m & E & H). destruct t2 as [|y t2 _] using rev_ind.
    + apply app_inj_tail in E as [-> ->]. right. eauto.
    + rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [-> _]. left. exists t1, x, t2, i, m. auto.
  - intros [B|(i & m & H)]; [now apply bad_switch_stays|]. exists t, e, [], i, m. auto.
Qed.
Theorem other_level c d t i r a z m b m' : XRun c d (t ++ [XcRead i r a z true m]) b -> Orderly c d (t ++ [XcRead i r a z true m]) -> exists q, request_at t i q /\
  (BadSwitch (t ++ [XcRead i r a z true m']) <-> ~ (m' = MSwitched <-> tunnel (req_method q) (rsp_status r) = true)).
Proof.
  intros R Or. destruct (xrun_last _ _ _ _ _ R) as ([k0 s0] & R0 & St). destruct (read_level _ _ _ _ i m _ _ _ R0 St Or ltac:(left; eauto) r a z eq_refl) as (q & Nq & L & _). exists q. split.
  - destruct (begun_sent _ _ _ _ _ R0) as (us & Lu & Eb & _). unfold request_at. rewrite Eb, qinsts_reqs by exact Lu. exact Nq.
  - rewrite switch_snoc, <- L. split.
    + intros [B|(i' & m2 & T & N)]; [destruct (run_level _ _ _ _ R0 (orderly_first _ _ _ _ Or) B)|]. destruct T as [(? & ? & ? & T)|(? & ? & ? & T)]; [injection T as <- _ _ _ <-; exact N|discriminate T].
    + intros N. right. exists i, m'. split; [left; eauto|exact N].
Qed.
