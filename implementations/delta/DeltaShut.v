(** * IV966 (file DeltaShut): an execution goes on after the server closed

    [DeltaDuo.lead] lets an execution grow along the counts of a connection;
    no end closes there.  Here the server has closed its side for writing
    ([XsShut]), and maybe the client has seen that ([XcEnd EFin]), and the
    execution still goes on: octets of the client arrive, the client
    receives what was written, reads the responses that are there, and as
    long as it has seen no end it may begin to write another request.

    - [Shut_at l ce n]: the execution [l] has the count [n], the server has
      closed, and [ce]: the client has seen it;
    - [shut_now], [end_now]: how one gets there, by one event each;
    - [Quiet]: what may lie between two counts then: the server takes,
      generates and writes nothing.  Two conditions are not about that:
      a client that has read the end of the connection, or seen it, begins
      no request;
    - [shut_on]: each such later count is reached from this execution;
    - [shut_more]: an execution for [qs] and [es] is one for longer lists.

    The octets that arrive at a server that closed are no message for it:
    it takes nothing any more.  No implementation is mentioned.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Mono Server SpRun Response RRole HFContext HFClientRead HFOctets HFServerRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QAFrame QARead QABound QAPace.
From IVDelta Require Import DeltaDuo.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The two events, and what an open connection does under them *)
Definition kend (ce : bool) (k : cconn) : cconn := if ce then kapply (XcEnd EFin) k else k.
Definition shs (s : sconn) : sconn := sapply XsShut s.
Definition soft (ce : bool) (e : xev) : Prop := match e with
  | XcWrite _ | XsArrive _ | XcRead _ _ _ _ _ _ => True
  | XcStart _ _ _ _ | XcArrive _ => ce = false
  | _ => False end.
Lemma resp_end m x r x' c : Resp rlenient false m x r x' c -> Resp rlenient true m x r x' c.
Proof. intros R. apply rsp_octets in R as (u & -> & O). exact (proj2 (O true) x'). Qed.
Lemma soft_step cd sd ce e k s b' : soft ce e -> XStep cd sd (k, s) e b' -> c_end k = EOpen -> XStep cd sd (kend ce k, shs s) e (kend ce (fst b'), shs (snd b')).
Proof.
  intros So (O & -> & X) Eo. split; [|split; [|]].
  - destruct e; cbn [soft] in So; try contradiction; try subst ce; unfold Occurs in *; cbn [server_ev fst snd] in *; destruct O as (O & B & F).
    + cbn in O, B, F |- *. rewrite Eo in *. split; [exact O|]. split; [exact B|intros _ Q; discriminate Q].
    + cbn in O, B, F |- *. rewrite Eo in *. split; [exact O|]. split; [exact B|intros _ Q; discriminate Q].
    + split; [destruct ce; exact O|]. split; [destruct ce; exact B|]. cbn. destruct ce; cbn; [intros Q; discriminate Q|rewrite Eo; intros _ Q; discriminate Q].
    + split; [|split; [destruct ce; exact B|cbn; destruct ce; cbn; [intros Q; discriminate Q|rewrite Eo; intros _ Q; discriminate Q]]].
      destruct ce; [|exact O]. cbn in O |- *. destruct O as (R & q & os & ck & W & C & Fi & M). split; [exact R|]. exists q, os, ck. split; [exact W|]. split; [|auto].
      rewrite Eo in C. inversion C; subst. constructor. cbn [finished] in *. apply resp_end. assumption.
    + destruct O as (O1 & O2). split; [split; [exact O1|cbn; discriminate]|]. split; [destruct ce; exact B|]. cbn. rewrite O1. intros _ Q. discriminate Q.
  - destruct e; cbn [soft] in So; try contradiction; try subst ce; try reflexivity; destruct ce; reflexivity.
  - destruct e; cbn [soft] in So; try contradiction; try subst ce; try exact X; destruct ce; exact X.
Qed.

Section Duo.
Variables (cd : ccfg) (sd : scfg) (qs : list (request * bytes)) (hd : request * bytes -> nat) (es : list itm).
Local Abbreviation txt := (@snd request bytes).
Local Abbreviation rq := (@fst request bytes).
Hypotheses (P1 : c_persist cd = true).
Hypotheses (Hq : Asks sd qs hd) (He : Says qs es).
Local Abbreviation TT := (TT qs).
Local Abbreviation RR := (RR es).
Local Abbreviation U := (U qs).
Local Abbreviation W := (W es).
Local Abbreviation fins := (fins es).
Local Abbreviation shut := (shut es).
Local Abbreviation kst := (kst qs es).
Local Abbreviation sst := (sst qs es).
Local Abbreviation Inv := (Inv qs es hd).

(** What was begun, taken, generated and read, as in [DeltaDuo.Told]. *)
Definition Tells (t : list xev) (m k g r : nat) : Prop :=
  begun t = map (qi_ qs) (num (firstn m qs)) /\ takes t = map (tk_ qs) (num (firstn k qs)) /\ gens t = map (ri_ es) (num (firstn g es)) /\ reads_in t = map (rd_ es) (num (firstn r es)).
Lemma tells_quiet t m k n r e : Tells t m k n r -> ev_begun e = [] -> ev_takes e = [] -> ev_gens e = [] -> ev_reads e = [] -> Tells (t ++ [e]) m k n r.
Proof.
  intros (A & B & C & D) E1 E2 E3 E4. unfold Tells, begun, takes, gens, reads_in in *. rewrite !flat_map_app. cbn [flat_map]. rewrite ?E1, ?E2, ?E3, ?E4, !app_nil_r. auto.
Qed.
Definition Grows (l : list xev) (ce : bool) (b : cconn * sconn) (m k n r : nat) : Prop := XRun cd sd l (kend ce (fst b), shs (snd b)) /\ Tells l m k n r.
Lemma one_ev l ce b m k n r e b' m' k' n' r' : Grows l ce b m k n r -> c_end (fst b) = EOpen -> soft ce e -> XStep cd sd b e b' -> Tells (l ++ [e]) m' k' n' r' -> Grows (l ++ [e]) ce b' m' k' n' r'.
Proof. intros (P & _) Eo So S T. split; [|exact T]. eapply XR_step; [exact P|]. destruct b as (b1 & b2). exact (soft_step _ _ _ _ _ _ _ So S Eo). Qed.

Definition Shut_at (l : list xev) (ce : bool) (n : duo) : Prop := exists m d,
  Inv m (u_sent n) (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n) (u_ar n) (u_rd n) /\
  Grows l ce (kst m (u_sent n) (u_ar n) (u_rd n), sst (u_in n) (u_done n) (u_body n) d (u_gen n) (u_wr n)) m (u_done n) (u_gen n) (u_rd n).
Theorem shut_now g b x y n : At cd sd qs hd es g b x y n -> Shut_at (erase g ++ [XsShut]) false n.
Proof.
  intros (m & d & -> & V & (P & [A B C D _]) & _). exists m, d. split; [exact V|]. apply pace_erase, QARead.run_std in P. split; [|apply tells_quiet; try reflexivity; unfold Tells; auto].
  eapply XR_step; [exact P|]. split; [|split; [reflexivity|exact I]]. pose proof (ins_outs ToServer _ _ _ _ P) as Q. rewrite <- (ins_state ToServer _ _ _ _ P), <- (outs_state ToServer _ _ _ _ P) in Q.
  unfold Occurs. cbn [server_ev]. split; [cbn; destruct (shut (u_gen n)); discriminate|]. split; [exact Q|]. intros _ X. discriminate X.
Qed.
Theorem end_now l n : Shut_at l false n -> u_ar n = u_wr n -> Shut_at (l ++ [XcEnd EFin]) true n.
Proof.
  intros (m & d & V & (P & T)) E. exists m, d. split; [exact V|]. split; [|apply tells_quiet; try reflexivity; exact T].
  eapply XR_step; [exact P|]. split; [|split; [reflexivity|exact I]]. unfold Occurs. cbn. rewrite E. split; [split; [reflexivity|discriminate]|]. split; [exists []; rewrite app_nil_r; reflexivity|]. intros _ _. split; [left; reflexivity|reflexivity].
Qed.

(** ** One event at a time; as in [DeltaDuo] *)
Local Ltac inv0 := match goal with V : DeltaDuo.Inv _ _ _ _ _ _ _ _ _ _ _ _ _ |- _ => pose proof (m_all sd qs hd es Hq He _ _ _ _ _ _ _ _ _ _ V) as (?Hkm & ?Hfm & ?Hrm & ?Hjm & ?Li & ?Ls & ?Lw & ?Ln); pose proof V as [?V1 ?V2 ?V3 ?V4 ?V5 ?V6 ?V7 ?V8 ?V9 ?V10 ?V11 ?V12 ?V13] end.
Section At.
Variables (ce : bool) (k d n w : nat) (bd : bool).
Lemma sh_write g m s i ar r s' : Grows g ce (kst m s ar r, sst i k bd d n w) m k n r -> Inv m s i k bd d n w ar r -> s <= s' <= U m -> (s' = s \/ shut r = false) ->
  exists g', Grows (g ++ g') ce (kst m s' ar r, sst i k bd d n w) m k n r /\ Inv m s' i k bd d n w ar r.
Proof.
  intros P V L [->|Sh]; [exists []; rewrite app_nil_r; auto|]. inv0. eexists. split; [|constructor; auto; lia].
  assert (E : skipn s (firstn (U m) TT) = skipn s (firstn s' TT) ++ skipn s' (firstn (U m) TT)) by (apply cut_at; lia).
  apply (one_ev _ _ _ _ _ _ _ (XcWrite (skipn s (firstn s' TT))) _ _ _ _ _ P); [reflexivity|exact I| |apply tells_quiet; try reflexivity; exact (proj2 P)].
  split; [|split].
  - unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. split; [split; [exact (rds qs es _ _ _ _ Sh)|eexists; exact E]|]. split; [exists (skipn ar (firstn w RR)); apply pfx; lia|intros _ Q; discriminate Q].
  - unfold xapply, DeltaDuo.kst. cbn. f_equal. f_equal; [apply pfx; lia|]. rewrite E at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - cbn. eexists. exact E.
Qed.
Lemma sh_start g m i ar r q : ce = false -> Grows g ce (kst m (U m) ar r, sst i k bd d n w) m k n r -> Inv m (U m) i k bd d n w ar r -> nth_error qs m = Some q -> shut r = false ->
  exists g', Grows (g ++ g') ce (kst (S m) (U m) ar r, sst i k bd d n w) (S m) k n r /\ Inv (S m) (U m) i k bd d n w ar r.
Proof.
  intros Ce P V E Sh. inv0. assert (Lm : m < len qs) by (apply nth_error_Some; congruence). destruct (Hq q (nth_error_In _ _ E)) as (Uq & _ & Sc & _). pose proof (u_next qs _ _ E) as Un.
  assert (Nf : firstn (S m) qs = firstn m qs ++ [q]) by exact (next_firstn _ _ _ E).
  assert (Le : skipn (U m) (firstn (U m) TT) = []) by apply cut_none.
  assert (In0 : fins r = m -> skipn (W r) (firstn ar RR) = []).
  { intros Fr. assert (r = n) as ->. { destruct (Nat.eq_dec r n) as [|Ne]; [assumption|]. destruct (nth_error es r) as [it|] eqn:Er; [|apply nth_error_None in Er; lia]. pose proof (Hjm r it ltac:(lia) Er). destruct (He _ _ Er) as (No & _). lia. }
    replace (W n) with ar by lia. apply cut_none. }
  eexists. split; [|constructor; auto; lia]. apply (one_ev _ _ _ _ _ _ _ (XcStart m (rq q) (txt q) (U m)) _ _ _ _ _ P); [reflexivity|exact Ce| |].
  - split; [|split].
    + unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. split; [|split; [exists (skipn ar (firstn w RR)); apply pfx; lia|intros _ Q; discriminate Q]]. cbn. rewrite Sh.
      split; [reflexivity|]. split; [exact Le|]. split; [reflexivity|]. split; [eexists; exact Uq|]. split; [unfold SaysAlways; rewrite P1; discriminate|].
      intros Z. apply In0. apply (f_equal (@List.length _)) in Z. rewrite length_skipn, length_map, length_firstn in Z. cbn in Z. lia.
    + unfold xapply, DeltaDuo.kst. cbn -[firstn]. rewrite Sc, Sh, Nf, map_app. f_equal. f_equal; [|exact (at_one _ _ _ (map_nth_error txt _ _ E))].
      rewrite skipn_app, length_map, length_firstn, (proj2 (Nat.sub_0_le (fins r) (Nat.min m (len qs)))) by lia. reflexivity.
    + cbn [xfacts fst snd]. cbn. rewrite ?length_map, !length_firstn. split; [lia|]. split; [lia|]. split; [exact Le|]. eexists. exact Uq.
  - destruct P as (_ & (A & B & C & D)). unfold Tells, begun, takes, gens, reads_in in *. rewrite !flat_map_app. cbn [flat_map ev_begun ev_takes ev_gens ev_reads app]. rewrite ?app_nil_r. split; [|auto].
    rewrite A, Nf, num_snoc, map_app. cbn. unfold qi_. cbn. rewrite length_firstn, Nat.min_l by lia. reflexivity.
Qed.
Lemma sh_sent s' i ar r : ce = false -> s' <= len TT -> forall j g m s, Grows g ce (kst m s ar r, sst i k bd d n w) m k n r -> Inv m s i k bd d n w ar r -> s <= s' -> (s' = s \/ shut r = false) -> len qs - m <= j ->
  exists g' m', Grows (g ++ g') ce (kst m' s' ar r, sst i k bd d n w) m' k n r /\ Inv m' s' i k bd d n w ar r.
Proof.
  intros Ce Lt. induction j as [|j IH]; intros g m s P V L1 [->|Sh] Lj; try (exists [], m; rewrite app_nil_r; auto; fail).
  - pose proof V as [A1 A2 _ _ _ _ _ _ _ _ _ _ _]. assert (m = len qs) as -> by lia. destruct (sh_write _ _ _ _ _ _ s' P V) as (g' & P'); [|auto|exists g', (len qs); exact P'].
    unfold DeltaDuo.U, DeltaDuo.TT in *. rewrite <- (length_map txt), at_all. rewrite <- (length_map txt), at_all in A2. lia.
  - pose proof V as [A1 A2 _ _ _ _ _ _ _ _ _ _ _]. destruct (Nat.le_gt_cases s' (U m)) as [L|L].
    + destruct (sh_write _ _ _ _ _ _ s' P V ltac:(lia) (or_intror Sh)) as (g' & P'). exists g', m. exact P'.
    + destruct (sh_write _ _ _ _ _ _ (U m) P V ltac:(lia) (or_intror Sh)) as (g1 & Q1 & V1).
      destruct (nth_error qs m) as [q|] eqn:E; [|apply nth_error_None in E; assert (m = len qs) as -> by lia; unfold DeltaDuo.U, DeltaDuo.TT in *; rewrite <- (length_map txt), at_all in L; lia].
      destruct (sh_start _ _ _ _ _ _ Ce Q1 V1 E Sh) as (g2 & Q2 & V2). destruct (IH _ _ _ Q2 V2 ltac:(lia) (or_intror Sh) ltac:(lia)) as (g3 & m' & Q3). exists (g1 ++ g2 ++ g3), m'. rewrite !app_assoc in *. exact Q3.
Qed.
Lemma sh_arrive g m s i ar r i' : Grows g ce (kst m s ar r, sst i k bd d n w) m k n r -> Inv m s i k bd d n w ar r -> i <= i' <= s ->
  exists g', Grows (g ++ g') ce (kst m s ar r, sst i' k bd d n w) m k n r /\ Inv m s i' k bd d n w ar r.
Proof.
  intros P V L. inv0. eexists. split; [|constructor; auto; try lia; intros B; destruct (V12 B) as (q & Eq & Lh); exists q; split; [exact Eq|lia]].
  apply (one_ev _ _ _ _ _ _ _ (XsArrive (skipn i (firstn i' TT))) _ _ _ _ _ P); [reflexivity|exact I| |apply tells_quiet; try reflexivity; exact (proj2 P)].
  split; [|split; [|exact I]].
  - unfold Occurs. cbn [server_ev SOccurs fst snd sapply]. split; [split; [reflexivity|]; cbn; destruct (shut n); discriminate|]. cbn [DeltaDuo.sst s_all DeltaDuo.kst c_out s_end]. rewrite <- (pfx TT i i') by lia. split; [exists (skipn i' (firstn s TT)); apply pfx; lia|intros _ Q; discriminate Q].
  - unfold xapply, DeltaDuo.sst. cbn. f_equal. rewrite <- (pfx _ i i') by lia. f_equal. rewrite (pfx _ i i') at 1 by lia. rewrite skipn_app, length_firstn, (proj2 (Nat.sub_0_le (U k) (Nat.min i (len TT)))) by lia. reflexivity.
Qed.
Lemma sh_come g m s i ar r a' : (ce = true -> a' = ar) -> Grows g ce (kst m s ar r, sst i k bd d n w) m k n r -> Inv m s i k bd d n w ar r -> ar <= a' <= w -> (a' = ar \/ shut r = false) ->
  exists g', Grows (g ++ g') ce (kst m s a' r, sst i k bd d n w) m k n r /\ Inv m s i k bd d n w a' r.
Proof.
  intros Ce P V L Sh. destruct (Nat.eq_dec a' ar) as [->|Na]; [exists []; rewrite app_nil_r; auto|]. destruct Sh as [Sh|Sh]; [contradiction|]. assert (Cf : ce = false) by (destruct ce; [destruct (Na (Ce eq_refl))|reflexivity]).
  inv0. eexists. split; [|constructor; auto; lia].
  apply (one_ev _ _ _ _ _ _ _ (XcArrive (skipn ar (firstn a' RR))) _ _ _ _ _ P); [reflexivity|exact Cf| |apply tells_quiet; try reflexivity; exact (proj2 P)].
  split; [|split; [|exact I]].
  - unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. cbn [DeltaDuo.kst c_end c_mode c_all DeltaDuo.sst s_out]. rewrite Sh, <- (pfx RR ar a') by lia. split; [split; [reflexivity|discriminate]|]. split; [apply (ar_ok es); lia|intros _ Q; discriminate Q].
  - unfold xapply, DeltaDuo.kst. cbn. f_equal. rewrite <- (pfx _ ar a') by lia. f_equal. rewrite (pfx _ ar a') at 1 by lia. rewrite skipn_app, (rr_len es), (proj2 (Nat.sub_0_le (W r) ar)) by lia. reflexivity.
Qed.
Lemma sh_read g m s i ar r it : Grows g ce (kst m s ar r, sst i k bd d n w) m k n r -> Inv m s i k bd d n w ar r -> r < n -> nth_error es r = Some it -> W (S r) <= ar ->
  exists g', Grows (g ++ g') ce (kst m s ar (S r), sst i k bd d n w) m k n (S r) /\ Inv m s i k bd d n w ar (S r).
Proof.
  intros P V Lr E L. inv0. pose proof (shut_open qs es He _ _ E) as Sh. pose proof (shut_next es _ _ E) as Sx. rewrite Sh in Sx. cbn [orb] in Sx. pose proof (fins_next es _ _ E) as Fx. pose proof (w_next es _ _ E) as Wx. pose proof (w_lt qs es He r (S r) ltac:(lia) ltac:(lia)) as Wl.
  destruct (He _ _ E) as (No & (q & Q & Ro) & St & _). pose proof (Hjm _ _ Lr E) as Nm. rewrite No in Q, Nm. destruct (Hq q (nth_error_In _ _ Q)) as (_ & _ & Sc & _).
  assert (Wt : skipn (fins r) (map rq (firstn m qs)) = rq q :: skipn (S (fins r)) (map rq (firstn m qs))).
  { assert (Q' : nth_error (map rq (firstn m qs)) (fins r) = Some (rq q)) by (apply map_nth_error; rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Nm); exact Q). destruct (nth_error_split _ _ Q') as (l1 & l2 & -> & <-). rewrite !skipn_app, Nat.sub_diag, !(skipn_all2 l1) by lia. replace (S (len l1) - len l1) with 1 by lia. reflexivity. }
  set (Z := skipn (W (S r)) (firstn ar RR)). assert (Zs : skipn (W (S r) - W r) (skipn (W r) (firstn ar RR)) = Z) by (rewrite skipn_skipn; unfold Z; f_equal; lia).
  assert (Si : skipn (W r) (firstn ar RR) = i_txt it ++ Z) by (rewrite (cut_at _ _ (W (S r))) by lia; f_equal; exact (at_one _ _ _ (map_nth_error i_txt _ _ E))).
  assert (Is : i_fin it = is_final (rq q) (i_rsp it)).
  { unfold is_final, interim_up. destruct (i_fin it); [|rewrite (proj1 St); reflexivity]. unfold interim. rewrite (proj2 (Nat.ltb_ge _ _) St), andb_false_r. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. rewrite ?andb_false_r. reflexivity. }
  assert (Nf : firstn (S r) es = firstn r es ++ [it]) by exact (next_firstn _ _ _ E).
  eexists. split; [|constructor; auto; lia].
  apply (one_ev _ _ _ _ _ _ _ (XcRead (fins r) (i_rsp it) (W r) (W (S r)) (i_fin it) (if shut (S r) then MClosed else MSend)) _ _ _ _ _ P); [reflexivity|exact I| |].
  - split; [|split].
    + unfold Occurs. cbn [server_ev KOccurs fst snd kapply]. split; [|cbn [DeltaDuo.kst c_all DeltaDuo.sst s_out c_end]; split; [apply (ar_ok es); lia|intros _ X; discriminate X]].
      split; [exact (rds qs es _ _ _ _ Sh)|]. exists (rq q), (skipn (S (fins r)) (map rq (firstn m qs))), (go (i_cl it)). cbn [DeltaDuo.kst c_wait c_in c_end c_mode]. split; [exact Wt|]. rewrite Zs, Si. split.
      { apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (Ro (finished EOpen)) Z)). }
      split; [exact Is|]. rewrite Sx, Sh. destruct (i_fin it).
      * destruct (i_cl it); cbn [go]; [reflexivity|]. unfold after_final. rewrite Sc. reflexivity.
      * destruct St as (_ & -> & ->). reflexivity.
    + unfold xapply. cbn [fst snd kapply sapply]. f_equal. unfold DeltaDuo.kst. cbn [c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode]. rewrite Zs, Nf, map_app, Fx. cbn [map]. rewrite No. f_equal.
      destruct (i_fin it); [rewrite Wt, Nat.add_1_r; reflexivity|rewrite Nat.add_0_r; reflexivity].
    + cbn [xfacts fst snd]. unfold c_owner, kpos. cbn [DeltaDuo.kst c_all c_in c_sent c_wait]. rewrite !length_skipn, (rr_len es), !length_map, length_firstn by lia. split; [lia|]. split; [lia|]. split; [lia|]. exists (rq q), (skipn (S (fins r)) (map rq (firstn m qs))). split; [exact Wt|exact Is].
  - destruct P as (_ & (A & B & C & D)). unfold Tells, begun, takes, gens, reads_in in *. rewrite !flat_map_app. cbn [flat_map ev_begun ev_takes ev_gens ev_reads app]. rewrite ?app_nil_r. do 3 (split; [assumption|]).
    rewrite D, Nf, num_snoc, map_app. cbn. unfold rd_. cbn. rewrite length_firstn, Nat.min_l, No by lia. reflexivity.
Qed.
Lemma sh_reads m s i ar : forall c g r, Grows g ce (kst m s ar r, sst i k bd d n w) m k n r -> Inv m s i k bd d n w ar r -> r + c <= n -> W (r + c) <= ar ->
  exists g', Grows (g ++ g') ce (kst m s ar (r + c), sst i k bd d n w) m k n (r + c) /\ Inv m s i k bd d n w ar (r + c).
Proof.
  induction c as [|c IH]; intros g r P V L Lw; [exists []; rewrite app_nil_r, Nat.add_0_r; auto|]. pose proof (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Lg.
  destruct (nth_error es r) as [it|] eqn:E; [|apply nth_error_None in E; lia]. pose proof (at_mono (map i_txt es) (S r) (r + S c) ltac:(lia)) as M. fold (W (S r)) in M. fold (W (r + S c)) in M.
  destruct (sh_read _ _ _ _ _ _ it P V ltac:(lia) E ltac:(lia)) as (g1 & Q1 & V1). rewrite Nat.add_succ_r in *. destruct (IH _ _ Q1 V1 L Lw) as (g2 & Q2). exists (g1 ++ g2). rewrite app_assoc. exact Q2.
Qed.
End At.

(** ** Any later count is reached from here *)
Record Quiet (ce : bool) (n n' : duo) : Prop := mkQuiet {
  qu_c : u_sent n <= u_sent n' /\ u_in n <= u_in n'; qu_r : u_ar n <= u_ar n' /\ u_rd n <= u_rd n';
  qu_s : u_done n' = u_done n /\ u_body n' = u_body n /\ u_gen n' = u_gen n /\ u_wr n' = u_wr n;
  qu_got : ce = true -> u_ar n' = u_ar n;
  qu_quit : shut (u_rd n) = true -> u_sent n' = u_sent n;
  (* of a client that has seen the end: only the request it is in *)
  qu_end : ce = true -> u_sent n' = u_sent n \/ exists j, U j < u_sent n /\ u_sent n' <= U (S j) }.
Theorem shut_on l ce n n' : Shut_at l ce n -> u_in n' <= u_sent n' <= len TT -> W (u_rd n') <= u_ar n' <= u_wr n' /\ u_rd n' <= u_gen n' -> Quiet ce n n' -> exists l', Shut_at (l ++ l') ce n'.
Proof.
  intros (m & d & V & P) B1 (B7 & B8) [(C1 & C2) (C3 & C4) (C5 & C6 & C7 & C8) C9 C10 C11]. destruct n as [s i k bd z g w ar r], n' as [s' i' k' bd' z' g' w' ar' r']. cbn [u_sent u_in u_done u_body u_at u_gen u_wr u_ar u_rd] in *. subst k' bd' g' w'.
  assert (Q0 : s' = s \/ shut r = false) by (destruct (shut r); auto).
  assert (H1 : exists g1 m', Grows (l ++ g1) ce (kst m' s' ar r, sst i k bd d g w) m' k g r /\ Inv m' s' i k bd d g w ar r).
  { destruct ce eqn:Ce; [|exact (sh_sent false _ _ _ _ _ s' i ar r eq_refl (proj2 B1) _ l m s P V C1 Q0 (le_n _))].
    assert (Lu : s' <= U m).
    { pose proof (v_s _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Vs. destruct (C11 eq_refl) as [->|(j & Lj & Lj')]; [exact Vs|]. destruct (Nat.le_gt_cases (S j) m) as [X|X]; [pose proof (at_mono (map txt qs) _ _ X); unfold DeltaDuo.U in *; lia|]. pose proof (at_mono (map txt qs) m j ltac:(lia)). unfold DeltaDuo.U in *. lia. }
    destruct (sh_write true _ _ _ _ _ _ _ _ _ _ _ s' P V ltac:(lia) Q0) as (g1 & X). exists g1, m. exact X. }
  destruct H1 as (g1 & m' & P2 & V2). destruct (sh_arrive _ _ _ _ _ _ _ _ _ _ _ _ i' P2 V2 ltac:(lia)) as (g2 & P3 & V3).
  assert (Q1 : ar' = ar \/ shut r = false).
  { destruct (shut r) eqn:Sr; [left|auto]. pose proof (v_ar _ _ _ _ _ _ _ _ _ _ _ _ _ V). pose proof (v_r _ _ _ _ _ _ _ _ _ _ _ _ _ V). pose proof (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ V). pose proof (shut_end qs es He r ltac:(lia) Sr). assert (g = r) as En by lia. pose proof (v_w _ _ _ _ _ _ _ _ _ _ _ _ _ V). rewrite En in *. lia. }
  destruct (sh_come _ _ _ _ _ _ _ _ _ _ _ _ ar' C9 P3 V3 ltac:(lia) Q1) as (g3 & P4 & V4).
  destruct (sh_reads _ _ _ _ _ _ _ _ _ _ (r' - r) _ _ P4 V4 ltac:(lia) ltac:(replace (r + (r' - r)) with r' by lia; lia)) as (g4 & P5 & V5). replace (r + (r' - r)) with r' in * by lia.
  exists (g1 ++ g2 ++ g3 ++ g4), m', d. rewrite !app_assoc in *. split; [exact V5|exact P5].
Qed.
End Duo.

(** ** Longer lists *)
Theorem shut_more cd sd hd qs q2 es e2 l ce n : Shut_at cd sd qs hd es l ce n -> Shut_at cd sd (qs ++ q2) hd (es ++ e2) l ce n.
Proof.
  intros (m & d & V & (P & (T1 & T2 & T3 & T4))). pose proof V as [A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13]. pose proof (u_top qs m). pose proof (w_top es (u_gen n)).
  exists m, d. split; [exact (inv_more _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ V)|]. split.
  - rewrite kst_app, sst_app by (try lia; intros B; destruct (A12 B) as (q & Eq & _); apply nth_error_Some; congruence). exact P.
  - assert (T : forall t0 : list xev, begun t0 = begun l -> takes t0 = takes l -> gens t0 = gens l -> reads_in t0 = reads_in l -> Tells (qs ++ q2) (es ++ e2) l m (u_done n) (u_gen n) (u_rd n)); [|exact (T l eq_refl eq_refl eq_refl eq_refl)]. intros _ _ _ _ _.
    unfold Tells. rewrite T1, T2, T3, T4, !fst_app by lia. repeat split; apply map_ext_in; intros p I; apply num_front in I as (I1 & I2).
    + unfold qi_. rewrite u_app by lia. reflexivity.
    + unfold tk_. rewrite !u_app by lia. reflexivity.
    + unfold ri_. rewrite grp_app, w_app by lia. reflexivity.
    + unfold rd_. rewrite !w_app by lia. reflexivity.
Qed.
