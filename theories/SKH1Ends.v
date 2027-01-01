(** * SK-Q7-T5 to T8: what HTTP/1.1 conformance gives of the connection

    [FSThree22.h1_safe] asks five things of a conforming execution.  Two are
    of the connection alone: its octets show no desync, and the two ends
    count the responses alike.  Here they are derived, on every formal
    reading and at either level of each end, from one duty of the client:

    - [Straight_]: with nothing outstanding, the client drops no octets and
      goes on with the connection (RFC 9112 section 9.2: it SHOULD close);
    - [should_straight]: a client at the SHOULD level keeps it, whatever the
      server does;  [send_straight]: and so does every client, if the server
      sends no response to a request of which nothing has come
      ([FSInterp.WSend], the weakest of the three S2);
    - [ends_sent]: then every response that is read begins and ends where the
      server put it, is counted for the same request, and both leave HTTP
      with it or neither.  The one end that can differ from the text made is
      the last one of the connection: a response to a HEAD of which no more
      than the header section was sent ([FSHead.H1sent]);
    - [wire_fine], [alike_fine]: no desync on the connection, and the same
      count.

    No source and no use is looked at.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require FSThree.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HFXHops HSAlign TRMade1 TRLevel QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber HXRead Server TRStand TREnd TRPairs TROrigin TRAcross TRFound TRStandard HSIdle HSRefuse HSDInterp HSDUnasked HSDEnds HSDWire HSDEndsH HSDStraight HSDOut HSDBound HSDH1 TRDesync TRShape FSEnd FSCand FSCandSide FSPledge FSHead FSLocal FSInterp FSOrder.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What a response was made for *)
Lemma gen_made c d t k s g : XRun c d t (k, s) -> In g (gens t) -> exists m, (exists h, RspOctets rstrict m (ri_text g) (ri_rsp g) h) \/ ByClose rstrict m (ri_text g) (ri_rsp g).
Proof.
  intros R I. destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ I) as (ws & Nw & _). destruct (HFXInst.gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & Cs).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:Nu; [|apply nth_error_None in Nu; assert (ri_group g < len (vgroups s)) by (apply nth_error_Some; congruence); lia].
  destruct (Cs _ _ _ Nw Nu) as (m & C & A & B). apply in_group in I. rewrite E in I. pose proof (glay_nth 0 0 _ _ _ _ _ L Nw Nu) as G. cbn [Nat.add] in G. rewrite G in I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _).
  exists m. exact (cut_in _ _ _ _ _ _ C N1 N2).
Qed.
Lemma made_rhead c d t k s g : XRun c d t (k, s) -> In g (gens t) -> exists minor x, rsp_version (ri_rsp g) = (1, minor) /\ RHead rstrict (ri_text g) (1, minor) (rsp_status (ri_rsp g)) (rsp_reason (ri_rsp g)) (rsp_fields (ri_rsp g)) x.
Proof.
  intros R I. destruct (gen_made _ _ _ _ _ _ R I) as (m & [(h & U)|(minor & st & rs & fs & h & H & _ & _ & E & _)]).
  - pose proof (proj2 (U false) []) as P. cbv beta in P. rewrite app_nil_r in P. inversion P as [x maj minor st rs fs x1 body tr x' c0 c1 H M Bd C Ex Er]; subst. exists minor, x1. split; [reflexivity|exact H].
  - exists minor, (rsp_body (ri_rsp g)). rewrite E. cbn [rsp_version rsp_status rsp_reason rsp_fields]. split; [reflexivity|exact H].
Qed.

(** ** Which method it was framed for *)
(** Where the client's request is no HEAD, or the server knew it was one,
    the two agree on the framing.  Otherwise the response is of one that was
    refused, or that never came, and changes no protocol. *)
Theorem framed_or c d t k s g q : XRun c d t (k, s) -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q ->
  FramedAt (ri_group g) k s \/ req_method q = s_HEAD /\ rsp_status (ri_rsp g) <> 101.
Proof.
  intros R Ig Nq. pose proof (xrun_jrun _ _ _ _ R) as J.
  destruct (nth_error (s_log s) (ri_group g)) as [a|] eqn:Na; [|left; intros a' m q0 N; congruence].
  assert (Fq : forall m, framed a = Some m -> (bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD) -> FramedAt (ri_group g) k s).
  { intros m Fm E a' m' q' N Fa Q. rewrite Na in N. injection N as <-. rewrite Nq in Q. injection Q as <-. rewrite Fm in Fa. injection Fa as <-. exact E. }
  assert (Gen : forall m, framed a = Some m -> (forall q1, a <> Took q1) -> (bytes_eqb (req_method q) s_HEAD = false -> bytes_eqb m s_HEAD = bytes_eqb (req_method q) s_HEAD) ->
    FramedAt (ri_group g) k s \/ req_method q = s_HEAD /\ rsp_status (ri_rsp g) <> 101).
  { intros m Fm Nt Ag. destruct (bytes_eqb (req_method q) s_HEAD) eqn:Eq; [|left; apply (Fq m Fm); exact (Ag eq_refl)]. right.
    apply bytes_eqb_eq in Eq. split; [exact Eq|]. destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ Ig) as (ws & Nw & Nr).
    exact (HSDH1Frame.refusal_not_101 _ _ _ _ _ _ _ _ J Na Nt Nw (nth_error_In _ _ Nr)). }
  destruct a as [q'|st m|m].
  - left. intros a' m' q'' N Fa _. rewrite Na in N. injection N as <-. discriminate Fa.
  - apply (Gen m eq_refl); [intros q1; discriminate|]. intros Eq.
    destruct (conn_refused_method _ _ _ _ _ _ _ _ J Na Nq) as [->|(Nh & _)]; [reflexivity|].
    rewrite Eq. destruct (bytes_eqb m s_HEAD) eqn:Em; [apply bytes_eqb_eq in Em; contradiction|reflexivity].
  - apply (Gen m eq_refl); [intros q1; discriminate|]. intros Eq.
    destruct (conn_ends _ _ _ _ J) as (_ & R2 & _). destruct (log_idled _ _ _ R2 (nth_error_In _ _ Na)) as (x & Bl & _ & Af).
    rewrite Eq. destruct (bytes_eqb m s_HEAD) eqn:Em; [apply bytes_eqb_eq in Em; destruct (proj1 (idle_framed _ _ Bl Af) Em)|reflexivity].
Qed.

(** ** Responses for requests that have come *)
(** An octet of request [j] is among what the server has received. *)
Definition Reached (j : nat) (t : list xev) : Prop := exists y, nth_error (begun t) j = Some y /\ qi_at y < len (ins ToServer t).
Lemma reached_dec j t : Reached j t \/ ~ Reached j t.
Proof.
  unfold Reached. destruct (nth_error (begun t) j) as [y|]; [|right; intros (y & N & _); discriminate N].
  destruct (Nat.lt_ge_cases (qi_at y) (len (ins ToServer t))) as [L|L]; [left; eauto|right; intros (y' & [= <-] & L'); lia].
Qed.
Lemma ins_more w t t' : len (ins w t) <= len (ins w (t ++ t')).
Proof. unfold ins. rewrite flat_map_app, length_app. lia. Qed.
Lemma reached_more j t t' : Reached j t -> Reached j (t ++ t').
Proof. intros (y & N & L). exists y. pose proof (ins_more ToServer t t'). split; [|lia]. rewrite begun_app, nth_error_app1 by (apply nth_error_Some; congruence). exact N. Qed.
Lemma seq_idled px lim lv a : forall l x m z, Sequence px lim lv x (l ++ [Idled a]) m z -> Sequence px lim lv x l Reading z.
Proof.
  induction l as [|b l IH]; intros x m z H; cbn [app] in H.
  - inversion H; subst. apply Q_here.
  - inversion H; subst; try (destruct l; discriminate); [eapply Q_take; eauto|eapply Q_pass; eauto].
Qed.

Section Came.
Context {c : ccfg} {d : scfg}.
Lemma cut_reached t k s j z bb : XRun c d t (k, s) -> s_all s ++ bb = concat (texts_ t) -> s_all s = concat (map qi_text (firstn j (begun t))) ++ z -> z <> [] -> Reached j t.
Proof.
  intros X E C Ne. pose proof (proj2 (run_std c d _ _) X) as Rs. assert (Lz : 0 < len z) by (destruct z; [now destruct Ne|cbn; lia]).
  destruct (nth_error (begun t) j) as [y|] eqn:Y.
  - exists y. split; [exact Y|]. destruct (proj2 (begun_place _ _ _ _ _ Rs) _ _ Y) as (_ & A & _). pose proof (ins_state ToServer _ _ _ _ X) as Ei. cbn [r_side snd] in Ei. rewrite <- Ei, A, <- len_concat, C, length_app. lia.
  - exfalso. apply nth_error_None in Y. rewrite firstn_all2 in C by exact Y. unfold texts_ in E. apply (f_equal (@List.length _)) in E, C. rewrite !length_app in *. lia.
Qed.
Lemma all_texts t k s : XRun c d t (k, s) -> exists bb, s_all s ++ bb = concat (texts_ t).
Proof.
  intros X. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X)) as (_ & _ & (b0 & B) & _). destruct (run_texts _ _ _ _ X) as (Tx & _). cbn [fst] in Tx. exists (b0 ++ c_left k). now rewrite app_assoc, <- B.
Qed.
Lemma next_reached t k s : XRun c d t (k, s) -> Opening (s_mode s) -> s_in s <> [] -> Reached (len (s_log s)) t.
Proof.
  intros X Op Ne. destruct (all_texts _ _ _ X) as (bb & E). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X)) as (_ & Rs & _). destruct (run_texts _ _ _ _ X) as (_ & St).
  exact (cut_reached _ _ _ _ _ _ X E (seq_cut _ _ _ _ _ _ _ _ _ (server_log _ _ Rs) Op St E) Ne).
Qed.
Lemma taken_reached t b : XRun c d t b -> forall i a, nth_error (s_log (snd b)) i = Some a -> (forall m, a <> Idled m) -> Reached i t.
Proof.
  induction 1 as [|t [k s] e b' X IH S]; intros i a N Ni; [destruct i; discriminate N|]. destruct S as (O & -> & _). change (snd (xapply e (k, s))) with (sapply e s) in N. cbn [snd] in IH.
  assert (Old : nth_error (s_log s) i = Some a -> Reached i (t ++ [e])) by (intros N0; apply reached_more; exact (IH _ _ N0 Ni)).
  destruct e; cbn [sapply s_log] in N; try exact (Old N). destruct (Nat.lt_ge_cases i (len (s_log s))) as [L|L]; [rewrite nth_error_app1 in N by exact L; exact (Old N)|].
  rewrite nth_error_app2 in N by exact L. destruct (i - len (s_log s)) as [|x] eqn:D; [|destruct x; discriminate N]. injection N as ->. replace i with (len (s_log s)) by lia. apply reached_more.
  unfold Occurs in O. cbn [server_ev SOccurs fst snd] in O. destruct O as ((_ & Rd & _) & _). apply (next_reached _ _ _ X).
  - inversion Rd; subst; unfold Opening; eauto; now left.
  - intros Z. rewrite Z in Rd. inversion Rd as [|q r c0 m0 z0 Rq _|st a1 m0 z0 r Rf _| |z0 a1 B| |q r c0 m0 z0 Rq _|]; subst; first [exact (req_empty _ _ _ _ Rq)|exact (Ni _ eq_refl)|destruct Rf as (u & y & er & Ez & (Nu & _) & _); symmetry in Ez; apply app_eq_nil in Ez as [-> _]; now apply Nu].
Qed.
Lemma idle_last px lim lv x l m z i a : Sequence px lim lv x l m z -> nth_error l i = Some (Idled a) -> exists l0, l = l0 ++ [Idled a] /\ i = len l0.
Proof.
  intros Q. revert i. induction Q; intros i N; try (destruct i; discriminate N); try (destruct i as [|[|i]]; discriminate N).
  - destruct i as [|i]; [discriminate N|]. destruct (IHQ i N) as (l0 & -> & ->). exists (Took q :: l0). auto.
  - destruct i as [|i]; [discriminate N|]. destruct (IHQ i N) as (l0 & -> & ->). exists (Refused st a0 :: l0). auto.
  - destruct i as [|[|i]]; try discriminate N. injection N as ->. exists []. auto.
Qed.
Lemma idled_reached t k s i m : XRun c d t (k, s) -> nth_error (s_log s) i = Some (Idled m) -> s_in s <> [] -> Reached i t.
Proof.
  intros X N Ne. destruct (all_texts _ _ _ X) as (bb & E). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X)) as (_ & Rs & _). destruct (run_texts _ _ _ _ X) as (_ & St).
  pose proof (server_log _ _ Rs) as Q. destruct (idle_last _ _ _ _ _ _ _ _ _ Q N) as (l0 & El & ->). rewrite El in Q.
  exact (cut_reached _ _ _ _ _ _ X E (seq_cut _ _ _ _ _ _ _ _ _ (seq_idled _ _ _ _ _ _ _ _ Q) (or_introl eq_refl) St E) Ne).
Qed.
Lemma bodying_in px lim lv x l q z : Sequence px lim lv x l (Bodying q) z -> z <> [].
Proof.
  remember (Bodying q) as m eqn:Em. intros Q. induction Q; try discriminate Em; auto. intros ->. match goal with H : HeadOf _ _ |- _ => destruct H as (x1 & H & _) end.
  destruct (head_cut _ _ _ _ _ H) as (u & E & Nu & _). symmetry in E. apply app_eq_nil in E as [-> _]. now apply Nu.
Qed.

(** What a response answers: a request of which something has come, or a
    wait. *)
Lemma gen_entry t k s e b' g : XRun c d t (k, s) -> XStep c d (k, s) e b' -> In g (ev_gens e) ->
  Reached (ri_group g) t \/ exists gs w m, e = XsAnswer (ri_group g) gs w /\ nth_error (s_log s) (ri_group g) = Some (Idled m).
Proof.
  intros X (O & _ & Fa) I. unfold Occurs in O. cbn [fst snd] in *.
  assert (Gr : forall i gs, HFXRun.Answers s i gs -> In g gs -> ri_group g = i) by (intros i gs (_ & _ & E & _) J; rewrite E in J; exact (proj1 (insts_in _ _ _ _ _ _ J))).
  destruct e; cbn [ev_gens] in I; try (destruct I; fail); cbn [server_ev SOccurs xfacts fst snd] in *; destruct O as (O & _).
  - rewrite (Gr _ _ Fa I). destruct Fa as (_ & Ei & _). destruct O as (_ & _ & a & kk & Na & _). rewrite <- Ei in Na. destruct a as [q|st m|m]; [left; exact (taken_reached _ _ X _ _ Na ltac:(discriminate))|left; exact (taken_reached _ _ X _ _ Na ltac:(discriminate))|right; eauto 6].
  - left. rewrite (Gr _ _ Fa I). destruct Fa as (_ & Ei & _). destruct O as (_ & _ & a & Na & _ & Rp & _). rewrite <- Ei in Na. apply (taken_reached _ _ X _ _ Na). intros m ->. exact (idled_not_tunnel _ _ _ Rp).
  - left. destruct I as [<-|[]]. destruct Fa as (_ & Gd & Ed & _). rewrite Gd, Ed. destruct O as (_ & _ & _ & _ & q & kk & M & _). apply (next_reached _ _ _ X); [right; eauto|].
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X)) as (_ & Rs & _). pose proof (server_log _ _ Rs) as Q. rewrite M in Q. exact (bodying_in _ _ _ _ _ _ _ Q).
Qed.
Lemma sreplay_run t k s : XRun c d t (k, s) -> sreplay (sevs t) = s.
Proof. intros X. pose proof (xrun_state _ _ _ _ X) as E. rewrite <- replay_server, <- E. reflexivity. Qed.
(** Nothing is given for a wait on which nothing has come. *)
Theorem given_reached t b : XRun c d t b -> Every (IdleStep WMake) (sevs t) -> forall g, In g (gens t) -> Reached (ri_group g) t.
Proof.
  induction 1 as [|t [k s] e b' X IH S]; intros Ev g I; [destruct I|]. rewrite sevs_app in Ev. specialize (IH (every_front _ _ _ Ev)). rewrite gens_app in I. apply reached_more. apply in_app_or in I as [I|I]; [exact (IH _ I)|].
  unfold gens in I. cbn [flat_map] in I. rewrite app_nil_r in I. destruct (gen_entry _ _ _ _ _ _ X S I) as [Y|(gs & w & m & -> & N)]; [exact Y|].
  rewrite sevs_one in Ev. cbn [server_ev] in Ev. apply every_snoc in Ev as (_ & Ev). specialize (Ev _ _ _ eq_refl). unfold Unheard in Ev. rewrite (sreplay_run _ _ _ X) in Ev. apply (idled_reached _ _ _ _ _ X N). intros Z. apply Ev. eauto.
Qed.
Lemma gen_kind t b : XRun c d t b -> forall g, In g (gens t) -> Reached (ri_group g) t \/ exists m, nth_error (s_log (snd b)) (ri_group g) = Some (Idled m).
Proof.
  induction 1 as [|t [k s] e b' X IH S]; intros g I; [destruct I|]. rewrite gens_app in I. unfold gens in I at 2. cbn [flat_map] in I. rewrite app_nil_r in I.
  assert (Ml : forall i a, nth_error (s_log s) i = Some a -> nth_error (s_log (snd b')) i = Some a) by (destruct S as (_ & -> & _); change (snd (xapply e (k, s))) with (sapply e s); intros i a N; destruct e; cbn [sapply s_log]; try exact N; rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact N).
  apply in_app_or in I as [I|I]; [destruct (IH g I) as [L|(m & N)]; [left; now apply reached_more|right; eauto]|]. destruct (gen_entry _ _ _ _ _ _ X S I) as [Y|(gs & w & m & -> & N)]; [left; now apply reached_more|right; eauto].
Qed.
Lemma put_only e : (exists v, e = XsWrite v) \/ HFXOctets.put ToClient e = [].
Proof. destruct e; cbn; eauto. Qed.
Lemma wrote_snoc t e : wrote_ (t ++ [e]) = wrote_ t + len (HFXOctets.put ToClient e).
Proof. unfold wrote_, outs. rewrite flat_map_app, length_app. cbn [flat_map]. now rewrite app_nil_r. Qed.
(** Nor is anything sent. *)
Theorem send_reached t b : XRun c d t b -> Every (IdleStep WSend) (sevs t) -> forall g, In g (gens t) -> ri_at g < wrote_ t -> Reached (ri_group g) t.
Proof.
  induction 1 as [|t b e b' X IH S]; intros Ev g I L; [destruct I|]. pose proof (proj2 (run_std c d _ _) X) as Rs. pose proof (xrun_state _ _ _ _ X) as Eb. pose proof (proj2 (run_std c d _ _) (XR_step _ _ _ _ _ _ X S)) as Rs'.
  assert (Ev0 : Every (IdleStep WSend) (sevs t)) by (rewrite sevs_app in Ev; exact (every_front _ _ _ Ev)). specialize (IH Ev0).
  destruct (gens_lie _ _ _ (solid_std d) _ _ Rs) as [_ T0]. pose proof (wrote_more t [e]) as Mo.
  assert (Wb : wrote_ t <= len (bk_back (book_of t))) by (pose proof (sd_len _ _ (sound _ _ _ (so_head _ (solid_std d)) _ _ Rs)) as Ls; pose proof (state_outs _ _ _ ToClient _ _ Rs) as Eo; cbn [s_side] in Eo; unfold wrote_; rewrite <- Eo; lia).
  destruct (Nat.lt_ge_cases (ri_at g) (wrote_ t)) as [Q|Q].
  - assert (I0 : In g (gens t)).
    { unfold gens in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [exact I|exfalso]. destruct (gens_lie _ _ _ (solid_std d) _ _ Rs') as [T _]. unfold gens in T. rewrite flat_map_app, map_app in T. apply tiles_app in T as [_ T].
      pose proof (proj1 (tiles_low _ _ _ T (in_map IRsp _ _ I))) as Lo. cbn [mi_at] in Lo. unfold gens in T0. lia. }
    apply reached_more. exact (IH g I0 Q).
  - rewrite wrote_snoc in L. destruct (put_only e) as [(v & ->)|Z]; [|rewrite Z in L; cbn [List.length] in L; lia]. cbn [HFXOctets.put] in L.
    assert (I0 : In g (gens t)) by (unfold gens in I; rewrite flat_map_app in I; cbn in I; rewrite app_nil_r in I; exact I).
    apply reached_more. destruct (gen_kind _ _ X g I0) as [G|(m & N)]; [exact G|].
    rewrite sevs_app, sevs_one in Ev. cbn [server_ev] in Ev. apply every_snoc in Ev as (_ & Ev). specialize (Ev v g eq_refl).
    assert (Es : sreplay (sevs t) = snd b) by (rewrite Eb; symmetry; apply replay_server).
    assert (Wo : len (s_out (snd b)) = wrote_ t) by (pose proof (state_outs _ _ _ ToClient _ _ Rs) as Eo; cbn [s_side] in Eo; rewrite Eo; reflexivity).
    assert (St : Starts (sevs t) v g).
    { split; [rewrite gens_sevs; exact I0|]. rewrite Es, Wo. split; [exact Q|exact L]. }
    specialize (Ev St). unfold Unheard in Ev. rewrite Es in Ev. destruct b as [k s]. cbn [fst snd] in *.
    assert (Ne : s_in s <> []) by (intros Z; apply Ev; eauto). exact (idled_reached _ _ _ _ _ X N Ne).
Qed.
Lemma reached_sent t b j : XRun c d t b -> Reached j t -> j < len (c_sent (fst b)).
Proof. destruct b as [k s]. intros X (y & N & _). pose proof (proj1 (begun_back _ _ _ _ _ _ _ X N)) as Z. cbn [fst]. apply nth_error_Some. congruence. Qed.
End Came.

(** ** Reading a response to a HEAD *)
Lemma head_end rp eof x r x' k : Resp rp eof s_HEAD x r x' k -> exists ver st rs fs x1, RHead rp x ver st rs fs x1 /\ rsp_status r = st /\ (st <> 101 -> x' = x1).
Proof.
  intros R. inversion R as [x0 maj minor st rs fs x1 body tr x2 c0 c1 H M Bd C]; subst. exists (1, minor), st, rs, fs, x1. split; [exact H|]. split; [reflexivity|]. intros N.
  pose proof (HSDOut.tunnel_head _ N) as Tn. inversion Bd; subst; try congruence; exfalso; match goal with Y : no_body s_HEAD _ = false |- _ => vm_compute in Y; discriminate Y end.
Qed.
Lemma head_whole u minor st rs fs : st <> 101 -> RHead rstrict u (1, minor) st rs fs [] -> Whole_for s_HEAD u.
Proof.
  intros N H. destruct (rhead_cut _ _ _ _ _ _ _ H) as (v & Ev & Nv & Hv). rewrite app_nil_r in Ev. subst v.
  exists (mkResponse (1, minor) st rs fs [] []), (conn_exec CKeep minor fs). intros eof. split; [exact Nv|]. intros z.
  apply (Rs_intro rstrict eof s_HEAD (u ++ z) 1 minor st rs fs z [] [] z CKeep); [exact (Hv z)|reflexivity| |apply conn_exec_ok].
  apply RB_nobody; [exact (HSDOut.tunnel_head _ N)|reflexivity].
Qed.

Section Std.
Variables (c : ccfg) (d : scfg).

(** ** Three facts of [HSDEndsH], for one response *)
Lemma asked_at t k s g q : XRun c d t (k, s) -> FramedAt (ri_group g) k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q ->
  (exists h, RspOctets rstrict (req_method q) (ri_text g) (ri_rsp g) h) \/ ByClose rstrict (req_method q) (ri_text g) (ri_rsp g).
Proof.
  intros R Fg I Q. destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ I) as (ws & Nw & _). destruct (HFXInst.gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & Cs).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:Nu; [|apply nth_error_None in Nu; assert (ri_group g < len (vgroups s)) by (apply nth_error_Some; congruence); lia].
  destruct (Cs _ _ _ Nw Nu) as (m & C & A & B). apply in_group in I. rewrite E in I. pose proof (glay_nth 0 0 _ _ _ _ _ L Nw Nu) as G. cbn [Nat.add] in G. rewrite G in I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _).
  exact (cut_in _ _ _ _ _ _ (cut_client_at _ _ _ _ _ _ _ _ _ _ R Fg Nw Q C A B) N1 N2).
Qed.
Lemma closes_at t k s g q : XRun c d t (k, s) -> FramedAt (ri_group g) k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q -> ByClose rstrict (req_method q) (ri_text g) (ri_rsp g) ->
  stop g = len (texts (map IRsp (gens t))).
Proof.
  intros R Fg I Q C. unfold gens in I. apply in_flat_map in I as (e & Ie & Ig). apply in_split in Ie as (t1 & t2 & ->).
  pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & b1 & R0 & S). pose proof (Run_step _ _ _ _ _ _ _ R0 S) as R1. replace (t1 ++ e :: t2) with ((t1 ++ [e]) ++ t2) in * by (now rewrite <- app_assoc).
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (run_std c d _ _) R1) as X1. pose proof (xrun_jrun _ _ _ _ R) as J.
  assert (Gr : HFMulti.Kept b0 (k, s)) by (rewrite <- app_assoc in R; exact (kept_front c d _ _ _ _ X0 R)). pose proof (kept_front c d _ _ _ _ X1 R) as Gr1.
  destruct b0 as [k0 s0]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *.
  assert (End : forall gs l, ev_gens e = gs -> gs = l ++ [g] -> s_write (sapply e s0) <> WOpen -> stop g = len (texts (map IRsp (gens ((t1 ++ [e]) ++ t2))))).
  { intros gs l E1 E2 Nw. destruct (no_more _ _ _ _ _ _ _ R1 Rs Nw) as [_ Eg]. rewrite Eg. destruct (gens_lie _ _ _ (solid_std d) _ _ R1) as [T _]. unfold gens in *. rewrite flat_map_app in *. cbn [flat_map] in *. rewrite app_nil_r, E1, E2, app_assoc, map_app in *. apply tiles_app in T as [_ (T & _)]. unfold stop, texts in *. cbn [mi_at] in T. rewrite map_app, concat_app, length_app. cbn. rewrite app_nil_r. lia. }
  assert (Main : forall i gs a kk w, HFXRun.Answers s0 i gs -> gs = ev_gens e -> nth_error (s_log s0) (s_done s0) = Some a -> Replied a (map fst (s_pre s0) ++ news gs) w kk -> (kk = CClose -> s_write (sapply e s0) <> WOpen) -> stop g = len (texts (map IRsp (gens ((t1 ++ [e]) ++ t2))))).
  { intros i gs a kk w An Eg Na Rp Wr. rewrite <- Eg in Ig. destruct An as (_ & Ei & Ea & _). assert (Gi : ri_group g = s_done s0) by (rewrite Ea in Ig; rewrite (insts_group _ _ _ _ _ _ Ig); exact Ei). rewrite Gi in Q, Fg.
    destruct (group_client_at _ _ _ _ _ _ _ _ _ _ J Fg (grows_nth _ _ _ _ (proj1 Gr) Na) Q Rp) as (dd & W).
    assert (Kd : kk = CClose \/ kk <> CClose) by (destruct kk; (now left) || (right; discriminate)). destruct Kd as [Kc|Kc].
    2: { exfalso. exact (wrote_open _ _ _ _ _ _ _ _ W Kc (in_or_app _ _ _ (or_intror (in_map ri_rsp _ _ Ig))) C). }
    destruct (@exists_last _ gs) as (l & h & El); [intros ->; contradiction|]. rewrite El in Ig. apply in_app_or in Ig as [Il|[->|[]]].
    - exfalso. refine (wrote_front _ _ _ _ _ _ (ri_rsp g) _ (map fst (s_pre s0) ++ news l) (ri_rsp h) W _ _ C); [rewrite El; unfold news; rewrite map_app, app_assoc; reflexivity|apply in_or_app; right; exact (in_map ri_rsp _ _ Il)].
    - exact (End gs l (eq_sym Eg) El (Wr Kc)). }
  destruct e; cbn [ev_gens] in Ig; try contradiction; cbn [server_ev SAsks asks SOccurs xfacts fst snd] in *; destruct O as (O & _).
  - destruct O as (_ & _ & a & kk & Na & Rp & _ & Cl & _). refine (Main _ _ _ _ _ Fa eq_refl Na Rp _). intros X. cbn. rewrite (Cl X). discriminate.
  - destruct O as (_ & _ & a & Na & _ & Rp & _). refine (Main _ _ _ _ _ Fa eq_refl Na Rp _). discriminate.
  - destruct Ig as [->|[]]. exfalso. destruct Fa as (_ & Gd & _). destruct (jrun_prefrom _ _ _ (xrun_jrun _ _ _ _ X1)) as ((q' & Nq & W) & _); [cbn; destruct (s_pre s0); discriminate|].
    change (fst (xapply (XsEarly g cl) (k0, s0))) with k0 in *. cbn in Nq, W. pose proof (grows_nth _ _ _ _ (proj1 (proj2 (proj2 Gr))) Nq) as Q'. cbn [fst] in Q'. rewrite <- Gd, Q in Q'. injection Q' as <-.
    apply prewell_texts in W. rewrite !map_app in W. apply Forall2_app_inv_l in W as (l1 & l2 & _ & W & _). inversion W as [|? u ? ? (h & U) _]; subst. exact (keep_open _ _ _ _ _ U C).
Qed.
Lemma offered_at t k s g q : XRun c d t (k, s) -> FramedAt (ri_group g) k s -> In g (gens t) -> nth_error (c_sent k) (ri_group g) = Some q -> rsp_status (ri_rsp g) = 101 -> offers_upgrade q = true.
Proof.
  intros R Fg I Q C. unfold gens in I. apply in_flat_map in I as (e & Ie & Ig). apply in_split in Ie as (t1 & t2 & ->).
  pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & b1 & R0 & S). pose proof (Run_step _ _ _ _ _ _ _ R0 S) as R1.
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (run_std c d _ _) R1) as X1. pose proof (xrun_jrun _ _ _ _ R) as J. pose proof (kept_front c d _ _ _ _ X0 R) as Gr.
  destruct b0 as [k0 s0]. destruct S as (O & -> & Fa). unfold Asks in O. cbn [fst snd] in *.
  assert (Main : forall i gs a kk w, HFXRun.Answers s0 i gs -> gs = ev_gens e -> nth_error (s_log s0) (s_done s0) = Some a -> Replied a (map fst (s_pre s0) ++ news gs) w kk -> offers_upgrade q = true).
  { intros i gs a kk w An Eg Na Rp. rewrite <- Eg in Ig. destruct An as (_ & Ei & Ea & _). assert (Gi : ri_group g = s_done s0) by (rewrite Ea in Ig; rewrite (insts_group _ _ _ _ _ _ Ig); exact Ei). rewrite Gi in Q, Fg.
    destruct (group_client_at _ _ _ _ _ _ _ _ _ _ J Fg (grows_nth _ _ _ _ (proj1 Gr) Na) Q Rp) as (dd & W). exact (wrote_offered _ _ _ _ _ _ _ W (in_or_app _ _ _ (or_intror (in_map ri_rsp _ _ Ig))) C). }
  destruct e; cbn [ev_gens] in Ig; try contradiction; cbn [server_ev SAsks asks SOccurs xfacts fst snd] in *; destruct O as (O & _).
  - destruct O as (_ & _ & a & kk & Na & Rp & _). exact (Main _ _ _ _ _ Fa eq_refl Na Rp).
  - destruct O as (_ & _ & a & Na & _ & Rp & _). exact (Main _ _ _ _ _ Fa eq_refl Na Rp).
  - destruct Ig as [->|[]]. exfalso. destruct (jrun_prefrom _ _ _ (xrun_jrun _ _ _ _ X1)) as ((q' & Nq & W) & _); [cbn; destruct (s_pre s0); discriminate|].
    cbn in W. inversion W as [E|l r t0 k1 _ _ _ N _ E|l r t0 k1 _ _ _ _ N E]; [destruct (s_pre s0); discriminate E|..]; apply app_inj_tail in E as [_ E]; injection E as -> _; [rewrite C in N; discriminate N|contradiction].
Qed.

(** The server left HTTP with a final response just when it is a tunnel for
    the client's request. *)
Theorem gives_tunnel t k s g sw q : XRun c d t (k, s) -> In (g, true, sw) (gives_ t) -> nth_error (c_sent k) (ri_group g) = Some q ->
  sw = tunnel (req_method q) (rsp_status (ri_rsp g)).
Proof.
  intros X Ig Q. pose proof (xrun_jrun _ _ _ _ X) as J. pose proof (proj2 (run_std c d _ _) X) as Rs. pose proof (gives_in _ _ _ _ Ig) as Gg.
  assert (Al : req_method q = s_HEAD /\ rsp_status (ri_rsp g) <> 101 -> tunnel (req_method q) (rsp_status (ri_rsp g)) = false) by (intros (Hq & N); rewrite Hq; exact (HSDOut.tunnel_head _ N)).
  pose proof (framed_or _ _ _ _ _ _ _ X Gg Q) as Fh.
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
    destruct Fh as [Fg|(Hq & N)].
    + destruct (group_client_at _ _ _ _ _ _ _ _ _ _ J Fg Na' Q Rp) as (dd & W).
      destruct (wrote_fin _ _ _ _ _ _ _ _ W Ew) as [(u & U)|(u & _ & E)]; [symmetry; exact (proj1 (octets_tunnel _ _ _ _ _ U) eq_refl)|discriminate E].
    + exfalso. pose proof (tunnel_head _ N) as Th.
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

(** ** One response to a HEAD, read by the client *)
Lemma head_same t g u r h x' B' Y : SentHead t g -> (exists minor, rsp_version (ri_rsp g) = (1, minor)) -> rsp_status (ri_rsp g) <> 101 -> RspOctets rlenient s_HEAD u r h -> (u ++ x') ++ B' = ri_text g ++ Y ->
  rsp_status r = rsp_status (ri_rsp g) /\ Whole_for s_HEAD u /\ exists x, ri_text g = u ++ x /\ (x = [] \/ wrote_ t <= ri_at g + len u).
Proof.
  intros (h0 & x & Et & Hh & Lo) (minor & Ve) N U E. rewrite Ve in Hh. destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & Ev & _ & Hv).
  assert (v = h0) as -> by (rewrite Et in Ev; symmetry; exact (app_inv_tail _ _ _ Ev)).
  pose proof (Hv (x ++ Y)) as H1. pose proof (proj2 (U false) (x' ++ B')) as Z. cbv beta in Z. rewrite app_assoc, E, Et, <- app_assoc in Z.
  destruct (head_end _ _ _ _ _ _ Z) as (ver & st & rs & fs & x1 & H2 & St & Xe). destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) H1 H2) as [E1 E2].
  assert (St' : rsp_status r = rsp_status (ri_rsp g)) by congruence. specialize (Xe ltac:(congruence)). rewrite <- E2 in Xe.
  assert (Eu : u = h0) by (rewrite Et, <- !app_assoc, Xe in E; exact (app_inv_tail _ _ _ E)). subst u.
  split; [exact St'|]. split; [refine (head_whole h0 minor _ _ _ N _); pose proof (Hv []) as H3; rewrite app_nil_r in H3; exact H3|]. exists x. split; [exact Et|exact Lo].
Qed.

(** ** The ends *)
(** Of the response [g], which was made for a HEAD, its header section is
    written and no more. *)
Definition Head_only (t : list xev) (g : HFXRun.rinst) : Prop := exists y, nth_error (begun t) (ri_group g) = Some y /\ req_method (qi_req y) = s_HEAD /\ Whole_for s_HEAD (put_of t g).
Definition Ends2 (t : list xev) : Prop := forall g l s i a z f s', In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z ->
  ri_at g = a /\ ri_group g = i /\ l = f /\ z <= stop g /\ (Framed g -> stop g = z \/ z = wrote_ t /\ Head_only t g) /\ Nat.min (stop g) (wrote_ t) <= z /\ (f = true -> s = s').
Lemma row_up a l z x : Row a l z -> In x l -> snd (fst (fst x)) <= z.
Proof. revert a. induction l as [|[[[[i a'] z'] f] s] l IH]; intros a; [intros _ []|]. intros (-> & L & R) [<-|I]; [exact (row_le _ _ _ R)|exact (IH _ R I)]. Qed.
(** While the client has not come to all that was written, there is no such
    end yet. *)
Lemma ends2_before t k s : XRun c d t (k, s) -> Straight_ t -> Ends2 t -> kpos k < wrote_ t -> TRHop.Ends_ t.
Proof.
  intros X St En L g l s0 i a z f s' I J M. destruct (En _ _ _ _ _ _ _ _ I J M) as (E1 & _ & E3 & _ & Fr & Lo & _). split; [exact E1|]. split; [exact E3|]. split; [|exact Lo]. intros F. destruct (Fr F) as [Z|(Z & _)]; [exact Z|exfalso].
  destruct (TRNumber.client_counts _ _ _ _ _ (proj2 (run_std c d _ _) X)) as [_ Rw]. pose proof (row_up _ _ _ _ (Rw St) J) as Q. cbn [fst snd] in Q. lia.
Qed.
Lemma sent_front t t' : H1sent (t ++ t') -> H1sent t.
Proof.
  intros H g q I N M. destruct (H g q ltac:(rewrite gens_app; apply in_or_app; now left) (sent_app _ _ _ _ N) M) as (h & x & E & Hh & Lo). exists h, x. split; [exact E|]. split; [exact Hh|]. destruct Lo as [Z|Lo]; [now left|right]. pose proof (wrote_more t t') as Mo. unfold wrote_ in Mo. lia.
Qed.
Lemma straight_front t t' : Straight_ (t ++ t') -> Straight_ t.
Proof. unfold Straight_. rewrite forallb_app. intros H. now apply andb_true_iff in H. Qed.

(** What the next response read is. *)
Lemma place_at t1 k s g : XRun c d t1 (k, s) -> In g (gens t1) -> ri_at g = kpos k -> exists B Y, c_in k ++ B = ri_text g ++ Y /\ len (c_all k) + len B = wrote_ t1 + len (s_left s) /\ kpos k + len (c_in k) = len (c_all k).
Proof.
  intros X0 Gg Ag. pose proof (proj2 (run_std c d _ _) X0) as R0. destruct (gens_lie _ _ _ (solid_std d) _ _ R0) as [Ti _]. destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB.
  destruct (text_place t1 g Ti Gg) as (P & Y & Ex & Lp). exists (B ++ s_left s), Y.
  split; [|split; [|pose proof (proj2 (in_kept _ _ _ _ _ R0)); cbn [fst] in *; unfold kpos; lia]].
  - destruct (mades_tile ToClient _ _ _ _ X0) as [_ Tx]. rewrite <- (state_outs _ _ _ ToClient _ _ R0) in Tx. cbn [s_side to_go snd] in Tx. assert (Em : mades ToClient t1 = map IRsp (gens t1)) by (unfold mades, gens; clear; induction t1 as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Em, Ex, EB in Tx.
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Kr)) as (p & Ep). rewrite Ep, <- !app_assoc in Tx. symmetry. refine (same_front _ _ _ _ Tx _). rewrite Lp, Ag. unfold kpos. rewrite Ep, length_app. lia.
  - unfold wrote_. rewrite <- (state_outs _ _ _ ToClient _ _ R0). cbn [s_side snd]. rewrite EB, !length_app. lia.
Qed.
Theorem next_at t1 e t2 b i a z f w : XRun c d (t1 ++ e :: t2) b -> H1sent (t1 ++ e :: t2) -> Straight_ (t1 ++ e :: t2) -> Ends2 t1 -> In (i, a, z, f, w) (ev_files e) ->
  exists g l s, In (g, l, s) (gives_ t1) /\ ri_at g = a /\ ri_group g = i /\ l = f /\ z <= stop g /\ (Framed g -> stop g = z \/ z = wrote_ (t1 ++ e :: t2) /\ Head_only (t1 ++ e :: t2) g) /\ Nat.min (stop g) (wrote_ (t1 ++ e :: t2)) <= z.
Proof.
  intros R H1 St En0 I. pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as ([k s] & b1 & R0 & Sp). pose proof (proj1 (run_std c d _ _) R0) as X0.
  assert (St1 : Straight_ t1) by (unfold Straight_ in *; rewrite forallb_app in St; now apply andb_true_iff in St). pose proof (solid_std d) as So.
  assert (Laz : a < z) by (apply (file_some _ _ _ _ _ i a z f w Rs St); unfold files_; rewrite flat_map_app; apply in_or_app; right; cbn; apply in_or_app; now left).
  destruct (TRStandard.file_takes _ _ _ _ _ _ _ _ _ _ _ _ X0 (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) Sp) I) as (Ei & Ea & Lz & q & r & x' & Q & Lx & -> & T).
  destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB. assert (Wr : wrote_ t1 = len (s_out s)) by (unfold wrote_; now rewrite <- (state_outs _ _ _ ToClient _ _ R0)).
  assert (Lo : len (s_out s) = len (c_all k) + len B) by (now rewrite EB, length_app).
  pose proof (proj2 (TRNumber.client_counts _ _ _ _ _ R0) St1) as Rk. cbn [fst] in Rk. pose proof (ends2_before _ _ _ X0 St1 En0 ltac:(lia)) as En.
  destruct (next_start _ _ _ _ _ So R0 St1 En) as (g & l & s0 & Ig & Ag); [cbn [fst]; lia|]. cbn [fst] in Ag. pose proof (gives_in _ _ _ _ Ig) as Gg. pose proof (gen_some _ _ _ _ _ _ R0 Gg) as Sg. destruct (gens_lie _ _ _ So _ _ R0) as [Ti _].
  assert (Gn : ri_group g = i).
  { destruct (TRNumber.client_counts _ _ _ _ _ R0) as [Cf Rw]. pose proof (server_counts _ _ _ _ _ R0) as Cg. cbn [fst snd] in *. pose proof Ti as Ti'. rewrite <- gives_gens in Ti'.
    refine (both_count (files_ t1 ++ [(i, a, S a, l, false)]) (gives_ t1) 0 0 (if l then S i else i) _ (S a) (row_app _ _ _ _ (Rw St1) _ _) Ti' _ _ Cg _ g l s0 i (S a) l false Ig _).
    - cbn. repeat split; lia.
    - intros [[g1 l1] s1] J. exact (gens_text _ _ _ _ _ _ R0 (gives_in _ _ _ _ J)).
    - rewrite map_app. apply counts_app. exists i. split; [rewrite Ei; exact Cf|]. cbn. destruct l; auto.
    - intros g1 l1 s1 i1 a1 z1 f1 s1' J J' M. apply in_app_or in J' as [J'|[[= <- <- <- <- <-]|[]]]; [destruct (En _ _ _ _ _ _ _ _ J J' M) as (E1 & E2 & _); auto|].
      assert (E : g1 = g) by (apply (gen_same _ _ _ So _ _ _ _ a R0 (gives_in _ _ _ _ J) Gg); lia). subst g1. pose proof (give_same _ _ _ So _ _ _ _ R0 J Ig eq_refl) as E. injection E as -> ->. split; [lia|reflexivity].
    - apply in_or_app. right. left. rewrite Ag, Ea. reflexivity. }
  rewrite <- Gn in Q. destruct (text_place t1 g Ti Gg) as (P & Y & Ex & Lp).
  assert (Es : c_in k ++ B ++ s_left s = ri_text g ++ Y).
  { destruct (mades_tile ToClient _ _ _ _ X0) as [_ Tx]. rewrite <- (state_outs _ _ _ ToClient _ _ R0) in Tx. cbn [s_side to_go snd] in Tx. assert (Em : mades ToClient t1 = map IRsp (gens t1)) by (unfold mades, gens; clear; induction t1 as [|e t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Em, Ex, EB in Tx.
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Kr)) as (p & Ep). rewrite Ep, <- !app_assoc in Tx. symmetry. refine (same_front _ _ _ _ Tx _). rewrite Lp, Ag. unfold kpos. rewrite Ep, length_app. lia. }
  assert (Kp : kpos k + len (c_in k) = len (c_all k)) by (pose proof (proj2 (in_kept _ _ _ _ _ R0)); cbn [fst] in *; unfold kpos; lia).
  pose proof (grows_nth _ _ _ _ (proj1 (proj2 (proj2 (kept_front c d _ _ _ _ X0 R)))) Q) as Qt. cbn [fst] in Qt.
  assert (Ht : In g (gens (t1 ++ e :: t2))) by (rewrite gens_app; apply in_or_app; now left).
  assert (Of : rsp_status (ri_rsp g) = rsp_status r -> rsp_status (ri_rsp g) = 101 -> offers_upgrade q = true).
  { intros _ C1. destruct (framed_or _ _ _ _ _ _ _ X0 Gg Q) as [Fg|(_ & N)]; [exact (offered_at _ _ _ _ _ X0 Fg Gg Q C1)|contradiction]. }
  assert (Fin : rsp_status (ri_rsp g) = rsp_status r -> l = is_final q r) by (intros E; exact (TRStandard.mark_final _ _ _ _ _ _ _ _ _ R0 Ig E (Of E))).
  destruct (framed_or _ _ _ _ _ _ _ X0 Gg Q) as [Fg|(Hq & N101)].
  2: { destruct T as [(u & h' & Eu & U')|(Ef & C' & _)]; [|rewrite Hq in C'; destruct (head_close_no _ _ _ C')]. rewrite Hq in U'.
    assert (Sh : SentHead (t1 ++ e :: t2) g) by (apply (H1 g q Ht); [rewrite <- (xrun_state _ _ _ _ R); exact Qt|exact Hq]).
    destruct (made_rhead _ _ _ _ _ _ X0 Gg) as (mi & _ & Ve & _). rewrite Eu in Es. destruct (head_same _ _ _ _ _ _ _ _ Sh (ex_intro _ mi Ve) N101 U' Es) as (E1 & W & x & Et & Lo').
    assert (Zu : z = a + len u) by (rewrite Eu, length_app in Lx; lia). assert (Wz : z <= wrote_ (t1 ++ e :: t2)) by (pose proof (wrote_more t1 (e :: t2)); lia).
    assert (Sz : stop g = a + len u + len x) by (unfold stop; rewrite Et, length_app; lia).
    exists g, l, s0. split; [exact Ig|]. split; [lia|]. split; [exact Gn|]. split; [exact (Fin (eq_sym E1))|]. split; [lia|]. destruct Lo' as [->|Lo'].
    - cbn [List.length] in Sz. split; [intros _; left; lia|lia].
    - split; [|lia]. intros _. right. split; [lia|]. destruct b as [kb sb]. destruct (begun_nth _ _ _ _ _ _ _ R Qt) as (y & Yn & _ & Ry). exists y. split; [exact Yn|]. split; [rewrite Ry; exact Hq|].
      unfold put_of. replace (wrote_ (t1 ++ e :: t2) - ri_at g) with (len u) by lia. rewrite Et, firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. exact W. }
  exists g, l, s0. split; [exact Ig|]. split; [lia|]. split; [exact Gn|].
  assert (Le : forall x r, ByClose rlenient (req_method q) x r -> ByClose rlenient (req_method q) x r) by auto. pose proof (fun x r => byclose_mono (req_method q) x r) as Ls.
  destruct (asked_at _ _ _ _ _ X0 Fg Gg Q) as [(h & U)|C]; destruct T as [(u & h' & Eu & U')|(Ef & C' & ->)].
  - (* both end by themselves *)
    pose proof (proj2 (U false) Y) as Z1. pose proof (proj2 (U' false) (x' ++ B ++ s_left s)) as Z2. cbv beta in Z1, Z2. rewrite app_assoc, <- Eu, Es in Z2. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ Z1 Z2) as [Sm Er].
    assert (Zt : stop g = z). { unfold stop. apply (f_equal (@List.length _)) in Er, Es. rewrite !length_app in *. lia. }
    split; [exact (Fin (proj1 (proj2 Sm)))|]. split; [lia|]. split; [intros _; left; exact Zt|lia].
  - exfalso. exact (not_close _ _ _ _ _ _ _ _ _ _ U C' (eq_sym Es) (rprofile_le_lenient _) Le).
  - exfalso. rewrite Eu, <- app_assoc in Es. exact (not_close _ _ _ _ _ _ _ _ _ _ U' C Es (rprofile_le_lenient _) Ls).
  - (* both end with the connection *)
    destruct (saw_end _ _ _ _ _ R0 Ef) as [We Al]. cbn [fst snd] in We, Al. destruct (all_out _ _ _ _ _ _ _ R0 Rs We) as [_ Wn]. cbn [List.length] in Lx.
    pose proof (closes_at _ _ _ _ _ X0 Fg Gg Q C) as La. rewrite Ex in La. apply (f_equal (@List.length _)) in Es as Es'. rewrite !length_app in Es'; rewrite !length_app in La. unfold stop in La |- *.
    destruct C as (mi & st & rs & fs & hd & Hd & Eh & Nh & Er & Tn & Nb & Dn). destruct C' as (mi' & st' & rs' & fs' & hd' & Hd' & Eh' & Nh' & Er' & _).
    destruct (rhead_cut _ _ _ _ _ _ _ Hd) as (v & Ev & _ & Hv). destruct (rhead_cut _ _ _ _ _ _ _ Hd') as (v' & Ev' & _ & Hv').
    pose proof (Hv (rsp_body (ri_rsp g) ++ Y)) as G1. pose proof (Hv' (rsp_body r ++ B ++ s_left s)) as G2. rewrite app_assoc, <- Ev in G1. rewrite app_assoc, <- Ev', Es in G2.
    destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) G1 G2) as [Est Eb].
    split; [apply Fin; rewrite Er, Er'; exact Est|]. split; [lia|]. split; [|rewrite Wn, Wr, <- Al; lia].
    intros (m & h & U). left. pose proof (proj2 (U false) []) as R1. cbv beta in R1. rewrite app_nil_r, Er in R1. inversion R1 as [? maj minor' st1 rs1 fs1 x1 b0 tr ? c0 ? Hh' V Bd K]; subst.
    destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) Hd Hh') as [_ <-].
    assert (Nb0 : rsp_body (ri_rsp g) = []).
    { inversion Bd; subst; try congruence. exfalso. match goal with X : Body _ _ _ _ _ _ _ _, Y : _ \/ _ |- _ => apply Body_framing in X; destruct Dn as [(D1 & D3 & D4 & D2 & D5)|[D1 D2]] end; [|tauto].
      eapply (faulty_not_framed _ _ _ _ _ (fs_sim_refl _)); [left; split; eassumption|eassumption]. }
    rewrite Nb0 in *. cbn [app] in Eb. apply (f_equal (@List.length _)) in Eb. rewrite !length_app in Eb. cbn [List.length] in *. lia.
Qed.

(** They leave HTTP with the same response. *)
Theorem out_at t1 e t2 b i z w g : XRun c d (t1 ++ e :: t2) b -> H1sent (t1 ++ e :: t2) -> In (i, ri_at g, z, true, w) (ev_files e) -> forall sw, In (g, true, sw) (gives_ t1) -> ri_group g = i -> ri_at g < z -> sw = w.
Proof.
  intros R H1 Ie' sw Ig1 Gn Lz.
  pose proof (proj2 (run_std c d _ _) R) as Rs. pose proof (solid_std d) as So. destruct (run_at _ _ _ _ _ _ _ Rs) as ([k s] & b1 & R0 & Sp).
  pose proof (proj1 (run_std c d _ _) R0) as X0. pose proof (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) Sp) as S1.
  destruct (TRStandard.file_takes _ _ _ _ _ _ _ _ _ _ _ _ X0 S1 Ie') as (Ei & Ag & _). pose proof (gives_in _ _ _ _ Ig1) as Gg.
  destruct (both_begin _ _ _ _ _ R0) as [_ (B & EB)]. cbn [fst snd] in EB.
  destruct (gens_lie _ _ _ So _ _ R0) as [Ti _].
  destruct (text_place t1 g Ti Gg) as (P & Y & Ex & Lp).
  assert (Es : c_in k ++ B ++ s_left s = ri_text g ++ Y).
  { destruct (mades_tile ToClient _ _ _ _ X0) as [_ Tx]. rewrite <- (state_outs _ _ _ ToClient _ _ R0) in Tx. cbn [s_side to_go snd] in Tx. assert (Em : mades ToClient t1 = map IRsp (gens t1)) by (unfold mades, gens; clear; induction t1 as [|e0 t IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Em, Ex, EB in Tx.
    destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). destruct (ki_suffix _ _ (krun_inv _ _ _ (cfresh_inv c) Kr)) as (p & Ep). rewrite Ep, <- !app_assoc in Tx. symmetry. refine (same_front _ _ _ _ Tx _). rewrite Lp, Ag. unfold kpos. rewrite Ep, length_app. lia. }
  destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X0)) as (Kr & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Kr) as Ki. destruct (ki_waits _ _ Ki) as (dn & Ew).
  assert (Qw : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (ri_group g) = Some q) by (intros q0 os E0; rewrite Gn, Ei, (owner_at _ _ Ew), Ew, E0, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  assert (Mr : forall m, reads k -> switched (after_final m (c_mode k)) = false) by (intros m [M|M]; unfold after_final; destruct (says_close _); rewrite ?M; reflexivity).
  destruct S1 as (O & _ & _). unfold Occurs in O.
  destruct e; cbn [ev_files] in Ie'; try contradiction; destruct Ie' as [Ef|[]]; injection Ef as E1 E2 E3 E4 E5; subst; cbn [server_ev KOccurs fst snd] in O; destruct O as ((Rd & O) & _).
  - (* a response read *)
    destruct O as (q & os & ck & W & Cs & Fn & Em). pose proof (Qw _ _ W) as Q. match type of Cs with ClientSays _ _ _ _ (CRead _ ?x _) => set (x' := x) in * end. rewrite (gives_tunnel _ _ _ _ _ _ X0 Ig1 Q).
    destruct (framed_or _ _ _ _ _ _ _ X0 Gg Q) as [Fg|(Hq & N101)].
    2: { destruct (client_reads _ _ _ _ _ _ _ Cs) as [(u & Ec & U)|(_ & C & _ & _)]; [|rewrite Hq in C; destruct (head_close_no _ _ _ C)]. rewrite Hq in U.
      assert (Sh : SentHead t1 g) by (apply (sent_front _ _ H1 g q Gg); [rewrite <- (xrun_state _ _ _ _ X0); exact Q|exact Hq]).
      destruct (made_rhead _ _ _ _ _ _ X0 Gg) as (mi & _ & Ve & _). rewrite Ec in Es. destruct (head_same _ _ _ _ _ _ _ _ Sh (ex_intro _ mi Ve) N101 U Es) as (E1 & _).
      rewrite Hq, (HSDOut.tunnel_head _ N101). pose proof (octets_tunnel _ _ _ _ _ U) as T. rewrite E1, (HSDOut.tunnel_head _ N101) in T. subst m. destruct ck; [now rewrite (Mr _ Rd)|reflexivity|discriminate (proj1 T eq_refl)]. }
    destruct (asked_at _ _ _ _ _ X0 Fg Gg Q) as [(h & V)|Cv]; destruct (client_reads _ _ _ _ _ _ _ Cs) as [(u & Ec & U)|(_ & C & _ & ->)].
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
    destruct O as (q & os & W & Cs & _ & Fn & Em). pose proof (Qw _ _ W) as Q. rewrite (gives_tunnel _ _ _ _ _ _ X0 Ig1 Q). subst m. rewrite (Mr _ Rd).
    destruct (framed_or _ _ _ _ _ _ _ X0 Gg Q) as [Fg|(Hq & N101)]; [|rewrite Hq; exact (HSDOut.tunnel_head _ N101)].
    destruct (asked_at _ _ _ _ _ X0 Fg Gg Q) as [(h & V)|Cv]; [exfalso|exact (close_tunnel _ _ _ _ Cv)].
    inversion Cs as [| Ra _ | | | |]; subst. apply Ra. exists (B ++ s_left s), false, (ri_rsp g), Y, h. split; [|discriminate].
    rewrite Es. exact (Resp_mono _ _ (rprofile_le_strict_floor _) _ _ _ _ _ _ (proj2 (V false) Y)).
Qed.

Theorem ends_sent t b : XRun c d t b -> H1sent t -> Straight_ t -> Ends2 t.
Proof.
  revert b. remember (len t) as n eqn:En. revert t En. induction n as [n IH] using lt_wf_ind. intros t -> b R H St g l s i a z f s' I J M.
  unfold files_ in J. apply in_flat_map in J as (e & Ie & J). apply in_split in Ie as (t1 & t2 & ->). pose proof (proj2 (run_std c d _ _) R) as Rs. destruct (run_at _ _ _ _ _ _ _ Rs) as (b0 & _ & R0 & _). pose proof (proj1 (run_std c d _ _) R0) as X0.
  pose proof (IH (len t1) ltac:(rewrite length_app; cbn; lia) t1 eq_refl b0 X0 (sent_front _ _ H) (straight_front _ _ St)) as En1.
  destruct (next_at _ _ _ _ _ _ _ _ _ R H St En1 J) as (g1 & l1 & s1 & I1 & E1 & E2 & E3 & L1 & Fr & Wm). pose proof (gives_split _ (e :: t2) _ I1) as I2.
  assert (Eg : g = g1) by (apply (gen_same _ _ _ (solid_std d) _ _ _ _ (Nat.max (ri_at g) (ri_at g1)) Rs (gives_in _ _ _ _ I) (gives_in _ _ _ _ I2)); lia). subst g1. pose proof (give_same _ _ _ (solid_std d) _ _ _ _ Rs I I2 eq_refl) as Ex. injection Ex as -> ->.
  repeat (split; [assumption|]). intros ->. subst l1 a. refine (out_at _ _ _ _ _ _ _ _ R H J _ I1 E2 _). lia.
Qed.

(** ** Nothing is dropped and passed over *)
Lemma extra_step t k s a z b' : XRun c d t (k, s) -> XStep c d (k, s) (XcExtra a z) b' -> H1sent t -> Straight_ t ->
  c_wait k = [] /\ c_in k = skipn 0 (c_in k) /\ (a < z -> kpos k < wrote_ t /\ c_in k <> [] /\ exists g l s0, In (g, l, s0) (gives_ t) /\ ri_at g = kpos k /\ Ends2 t).
Proof.
  intros X (_ & _ & Fa) H St. cbn [xfacts fst] in Fa. destruct Fa as (-> & -> & W). split; [exact W|]. split; [reflexivity|]. intros L.
  pose proof (proj2 (run_std c d _ _) X) as Rs. pose proof (ends_sent _ _ X H St) as En.
  assert (Lw : kpos k < wrote_ t).
  { pose proof (state_outs _ _ _ ToClient _ _ Rs) as Eo. cbn [s_side snd] in Eo. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X)) as (_ & _ & _ & (b0 & B)). unfold wrote_. rewrite <- Eo, B, length_app. lia. }
  split; [exact Lw|]. split; [intros Z; unfold kpos in L; rewrite Z in L; cbn [List.length] in L; lia|].
  destruct (next_start _ _ _ _ _ (solid_std d) Rs St (ends2_before _ _ _ X St En Lw) Lw) as (g & l & s0 & Ig & Ea). eauto 8.
Qed.
Lemma straight_by (P : list xev -> Prop) : (forall t t', P (t ++ t') -> P t) ->
  (forall t k s a z b', XRun c d t (k, s) -> XStep c d (k, s) (XcExtra a z) b' -> H1sent t -> Straight_ t -> P (t ++ [XcExtra a z]) -> z <= a) ->
  forall t b, XRun c d t b -> H1sent t -> P t -> Straight_ t.
Proof.
  intros Fr Ex t b X. induction X as [|t b e b' X IH S]; intros H Pt; [reflexivity|]. pose proof (sent_front _ _ H) as H0. pose proof (IH H0 (Fr _ _ Pt)) as St.
  unfold Straight_ in *. rewrite forallb_app, St. cbn [forallb andb]. rewrite andb_true_r. destruct e; try reflexivity. cbn [no_extra_]. apply Nat.leb_le. destruct b as [k s]. exact (Ex _ _ _ _ _ _ X S H0 St Pt).
Qed.
(** RFC 9112 section 9.2: a client that closes when it has octets that are of
    no request.  CRLF it may drop, and no response begins with one. *)
Theorem should_straight t b : obeys (c_lv c) Should -> XRun c d t b -> H1sent t -> Straight_ t.
Proof.
  intros Ob X H. refine (straight_by (fun _ => True) (fun _ _ _ => I) _ t b X H I). clear t b X H. intros t k s a z b' X S H St _.
  destruct (Nat.le_gt_cases z a) as [L|L]; [exact L|exfalso]. destruct (extra_step _ _ _ _ _ _ X S H St) as (_ & _ & G). destruct (G L) as (Lw & Ne & g & l & s0 & Ig & Ag & _).
  destruct S as (O & _). unfold Occurs in O. cbn [server_ev KOccurs fst snd] in O. destruct O as ((_ & _ & _ & n & Un & Nn) & _).
  assert (Bl : blank (c_in k) = true) by (inversion Un as [|Bl|Na]; subst; [destruct (Nn eq_refl)|exact Bl|destruct (Na Ob)]).
  destruct (place_at _ _ _ _ X (gives_in _ _ _ _ Ig) Ag) as (B & Y & Es & _). destruct (made_rhead _ _ _ _ _ _ X (gives_in _ _ _ _ Ig)) as (mi & x & _ & Hh). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & Ev & _ & Hv).
  pose proof (Hv (x ++ Y)) as H1. rewrite app_assoc, <- Ev, <- Es in H1. exact (Ne (blank_rhead_nil _ _ _ _ _ _ _ _ Bl H1)).
Qed.
(** Or a server that sends responses only for requests that have come. *)
Theorem sent_straight (P : list xev -> Prop) : (forall t t', P (t ++ t') -> P t) -> (forall t b, XRun c d t b -> P t -> forall g, In g (gens t) -> ri_at g < wrote_ t -> Reached (ri_group g) t) ->
  forall t b, XRun c d t b -> H1sent t -> P t -> Straight_ t.
Proof.
  intros Fr Se. refine (straight_by P Fr _). intros t k s a z b' X S H St Pt.
  destruct (Nat.le_gt_cases z a) as [L|L]; [exact L|exfalso]. destruct (extra_step _ _ _ _ _ _ X S H St) as (W & _ & G). destruct (G L) as (Lw & _ & g & l & s0 & Ig & Ag & En).
  pose proof (proj2 (run_std c d _ _) X) as Rs. pose proof (reached_sent _ _ _ X (Se _ _ X (Fr _ _ Pt) g (gives_in _ _ _ _ Ig) ltac:(lia))) as Lt.
  destruct (TRNumber.client_counts _ _ _ _ _ Rs) as [Cf Rw]. destruct (gens_lie _ _ _ (solid_std d) _ _ Rs) as [T _]. rewrite <- gives_gens in T.
  assert (Ne : forall x, In x (gives_ t) -> ri_text (fst (fst x)) <> []) by (intros [[g' l'] s'] I; exact (gens_text _ _ _ _ _ _ Rs (gives_in _ _ _ _ I))).
  assert (Al : forall g l s i a z f s', In (g, l, s) (gives_ t) -> In (i, a, z, f, s') (files_ t) -> Nat.max (ri_at g) a < Nat.min (stop g) z -> ri_at g = a /\ l = f)
    by (intros g' l' s' i a0 z0 f w I J M; destruct (En _ _ _ _ _ _ _ _ I J M) as (E1 & _ & E2 & _); exact (conj E1 E2)).
  pose proof (after_count _ _ _ _ _ _ _ (Rw St) T Ne Cf (server_counts _ _ _ _ _ Rs) Al g l s0 Ig ltac:(cbn [fst]; lia)) as Ge. cbn [fst] in Ge, Lt. unfold c_owner in Ge. rewrite W in Ge. cbn [List.length] in Ge. lia.
Qed.
(** So is one that sends nothing for a request of which nothing came. *)
Theorem send_straight t b : XRun c d t b -> H1sent t -> Every (IdleStep WSend) (sevs t) -> Straight_ t.
Proof. refine (sent_straight (fun t => Every (IdleStep WSend) (sevs t)) _ (@send_reached c d) t b). intros u u' P. rewrite sevs_app in P. exact (every_front _ _ _ P). Qed.

(** ** No desync on the connection, and one count *)
Theorem wire_fine t b : XRun c d t b -> Ends2 t -> ~ Desync (cand_deeds (std d) c d t).
Proof.
  intros X En D. pose proof (proj2 (run_std c d _ _) X) as Rs. pose proof (solid_std d) as So. pose proof (run_shape _ _ _ _ _ So Rs) as Sh. apply (pledge_desync c d _ _ Rs) in D. unfold free_deeds in D.
  assert (Ov : forall a n, no_pledge a n -> 0 < n /\ exists i y, nth_error (begun t) i = Some y /\ qi_at y <= a < qi_at y + len (qi_text y)) by (intros a n []).
  assert (Dn : forall a z e a' z' v, Deeds2 no_for no_none t no_pledge (Put false a z e) -> Deeds2 no_for no_none t no_pledge (Got false a' z' v) -> exists g l s i f s', In (g, l, s) (gives_ t) /\ In (i, a', z', f, s') (files_ t) /\ ri_at g = a /\ ri_at g < stop g /\ a' < z' /\ z' <= wrote_ t /\ z = Nat.min (stop g) (wrote_ t) /\ (e = Cut -> Bound2 t g z Broken) /\ (Nat.max (ri_at g) a' < Nat.min (stop g) z' \/ Nat.min (stop g) z' <= Nat.max (ri_at g) a')).
  { intros a z e a' z' v P G. destruct (put_down _ _ _ _ _ _ _ P) as (g & l & s & I & E1 & E2 & E3). destruct (got_down _ _ _ _ _ _ _ G) as (L & i & f & s' & J). exists g, l, s, i, f, s'. split; [exact I|]. split; [exact J|]. split; [exact E1|].
    split; [exact (gen_some _ _ _ _ _ _ Rs (gives_in _ _ _ _ I))|]. split; [exact L|]. split; [exact (file_out _ _ _ _ _ _ _ _ _ _ Rs J)|]. split; [exact E2|]. split; [exact E3|]. lia. }
  assert (Up : forall a z e a' z' v, Deeds2 no_for no_none t no_pledge (Put true a z e) -> Deeds2 no_for no_none t no_pledge (Got true a' z' v) -> e = Over /\ a < z /\ exists y, In y (begun t) /\ a' = qi_at y /\ z' <= qi_at y + len (qi_text y) /\ (v = true -> z' = qi_at y + len (qi_text y)) /\
    0 < len (qi_text y) /\ (a = a' /\ z = qi_at y + len (qi_text y) \/ z <= qi_at y \/ qi_at y + len (qi_text y) <= a)).
  { intros a z e a' z' v P G. destruct (put_ask _ _ _ _ _ P) as (i & y & Y & -> & -> & ->). destruct (proj2 (begun_place _ _ _ _ _ Rs) _ _ Y) as (_ & _ & Ps). split; [reflexivity|]. split; [lia|].
    apply back_rest in G; [|reflexivity]. destruct G as [G|(? & ? & [] & _)]. apply dgot in G. inversion G as [| |t1 t2 a0 n f Et I| | | | | | | | |]; subst a' z' v.
    destruct (whole_front _ _ _ _ _ _ ltac:(rewrite <- Et; exact Rs)) as (b1 & R1). destruct (run_boundary _ _ _ _ (proj1 (run_std c d _ _) R1) _ _ _ I) as (y' & I' & <- & Le & Fu).
    assert (I2 : In y' (begun t)) by (rewrite Et, begun_app; apply in_or_app; now left). exists y'. split; [exact I2|]. split; [reflexivity|]. split; [lia|]. split; [intros F; rewrite (Fu F); reflexivity|].
    apply In_nth_error in I2 as (j & Y'). destruct (proj2 (begun_place _ _ _ _ _ Rs) _ _ Y') as (_ & _ & Ps'). split; [exact Ps'|].
    destruct (Nat.le_gt_cases (qi_at y + len (qi_text y)) (qi_at y')) as [A|A]; [auto|]. destruct (Nat.le_gt_cases (qi_at y' + len (qi_text y')) (qi_at y)) as [A'|A']; [auto|left].
    assert (i = j) as <- by (apply (of_one _ _ _ _ _ (Nat.max (qi_at y) (qi_at y')) _ _ Rs); [exists y|exists y']; (split; [assumption|lia])). rewrite Y in Y'. injection Y' as <-. auto. }
  destruct D as [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; destruct l;
      first [destruct (Up _ _ _ _ _ _ P G) as (Ee & Lz & y & _ & Ea & Le & Fu & Lt0 & Ca)|destruct (Dn _ _ _ _ _ _ P G) as (g & l0 & s0 & i & f & s' & I & J & E1 & Sg & Lf & Lw & E2 & Cu & [Ma|Ma]); [destruct (En _ _ _ _ _ _ _ _ I J Ma) as (F1 & F2 & F3 & F4 & F5 & F6 & F7)|]]; try lia.
    + discriminate Ee.
    + specialize (Cu eq_refl). inversion Cu as [| | | |Fr Shu Lt V]; subst z. destruct V as (y & Y & V). destruct (F5 Fr) as [Z|(_ & y' & Y' & Hm & Wh)]; [lia|]. rewrite Y in Y'. injection Y' as <-. rewrite Hm in V. exact (V Wh).
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & Md & _). apply back_rest in Md; [|reflexivity]. destruct Md as [Md|(? & ? & _ & Q)]; [|discriminate Q]. inversion Md as [d0 B _|g q0 _ Fg|]; subst; [discriminate B|destruct Fg].
  - assert (NoM : forall m q, ~ Deeds2 no_for no_none t no_pledge (Made_at m q)) by (intros m q Md; apply back_rest in Md; [|reflexivity]; destruct Md as [Md|(? & ? & _ & Q)]; [|discriminate Q]; inversion Md as [d0 B _|g q0 _ Fg|]; subst; [discriminate B|destruct Fg]).
    assert (NoU : forall m, ~ Deeds2 no_for no_none t no_pledge (Made_unasked m)) by (intros m Md; apply back_rest in Md; [|reflexivity]; destruct Md as [Md|(? & ? & _ & Q)]; [|discriminate Q]; inversion Md as [d0 B _| |g _ Fg]; subst; [discriminate B|destruct Fg]).
    destruct D as [m q n n' M _ _ _|l a z e p n _ _ M _|m r q q' q0 _ M _ _|m r q q' _ M _|m r q _ M]; first [exact (NoM _ _ M)|exact (NoU _ M)].
  - destruct D as (m & x & y & A & A' & N). apply then_out in A as (g & l & s & I & -> & ->). apply then_out in A' as (i & a & z & f & s' & J & L & [= Ea] & ->).
    pose proof (gen_some _ _ _ _ _ _ Rs (gives_in _ _ _ _ I)) as Sg. destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (_ & _ & <- & _ & _ & _ & F7). apply N. destruct l; [now rewrite (F7 eq_refl)|reflexivity].
Qed.
Theorem alike_fine t : Ends2 t -> FSThree.alike1 t.
Proof.
  intros En p n g (a & z & f & s & J & L) Ig Lp. rewrite <- gives_gens in Ig. apply in_map_iff in Ig as ([[g0 l] w] & <- & I). cbn [fst] in *.
  destruct (En _ _ _ _ _ _ _ _ I J ltac:(lia)) as (_ & E & _). now rewrite E.
Qed.
End Std.

(** ** On the conforming executions *)
(** The server sends nothing for a request of which nothing has come, under
    any of the three readings of when that is looked at. *)
Definition Heard_first (z : idle) : bool := idle_leb z WSend.
Lemma conf_sent Ls Lc si ci c d t : head_leb (head_of si) HSent = true -> Conf Ls Lc si ci c d t -> H1sent t.
Proof. intros H C. pose proof (conf_run _ _ _ _ _ _ _ C) as X. destruct C as (_ & (_ & _ & _ & _ & _ & S) & _ & J). exact (proj2 (head_mono _ _ _ _ _ H X (conj S J))). Qed.
Theorem conf_straight Ls Lc si ci c d t : head_leb (head_of si) HSent = true -> Lc = LShould \/ Heard_first (idle_of si) = true -> Conf Ls Lc si ci c d t -> Straight_ t.
Proof.
  intros H W C. pose proof (conf_sent _ _ _ _ _ _ _ H C) as Hs. pose proof (conf_run _ _ _ _ _ _ _ C) as X. destruct C as ((Ob & _) & (_ & _ & S & _ & Z & _) & _). destruct W as [W|W].
  - exact (should_straight c d _ _ (Ob W) X Hs).
  - exact (send_straight c d _ _ X Hs (idle_mono _ _ _ _ W S Z)).
Qed.
Theorem conf_fine Ls Lc si ci c d t : head_leb (head_of si) HSent = true -> Straight_ t -> Conf Ls Lc si ci c d t -> ~ Desync (cand_deeds (std d) c d t) /\ FSThree.alike1 t /\ Ends2 t.
Proof.
  intros H St C. pose proof (conf_run _ _ _ _ _ _ _ C) as X. pose proof (ends_sent c d _ _ X (conf_sent _ _ _ _ _ _ _ H C) St) as En.
  split; [exact (wire_fine c d _ _ X En)|]. split; [exact (alike_fine _ En)|exact En].
Qed.
(** Every formal reading, at either level of the server. *)
Corollary formal_fine Ls Lc si ci c d t : Formal si ci -> Lc = LShould \/ idle_of si <> WAny -> Conf Ls Lc si ci c d t -> ~ Desync (cand_deeds (std d) c d t) /\ FSThree.alike1 t /\ Ends2 t.
Proof.
  intros F W C. apply formal_is in F as (Z & H & _). assert (Hl : head_leb (head_of si) HSent = true) by (rewrite H; reflexivity).
  refine (conf_fine _ _ _ _ _ _ _ Hl (conf_straight _ _ _ _ _ _ _ Hl _ C) C). destruct W as [W|W]; [now left|right]. destruct Z as [Z|[Z|Z]]; [contradiction|rewrite Z; reflexivity|rewrite Z; reflexivity].
Qed.
