(** * HSD-III-B B05–B08: the whole class of responses made for no request

    The frozen SD 2.0 calls a response unasked ([TRDesync.Made_unasked])
    when, by the account of [TRBook], the server stood on no request when
    it made it: its octets of the way back are [Some None]
    ([TRDesync.H_unasked]).  Its one use in a desync is [DA_none]: an
    octet of such a response taken by the client for an answer.  (Its other
    use, [DA_passed_none], needs an intermediary's [Passed], which a single
    HTTP/1.1 connection has not.)

    - [BI], [bi_step] (B05): the account and the server's state agree:
      where the server stands and what has come, an entry of the log for
      each entry of the account, and an entry on no request is an
      [Idled] one (not a request taken with no octet, not a refusal: a
      refusal needs a request begun).
    - [unasked_idled] (B05–B06): on every run of HF, an octet of the way
      back on no request was made by an [XsAnswer] or [XsSwitch] for an
      entry that was [Idled] when it was made.  [switch_not_idled]: an
      [XsSwitch] is never for an [Idled] entry, since a 408 is not a
      switch.
    - [idled_no_unasked] (B07): under [HSDInterp.ServerIdled] no octet of
      the way back is on no request, so there is no deed [Made_unasked]
      among the frozen deeds, and no desync [DA_none] or [DA_passed_none].
    - [znone_no_unasked], [admitz_no_unasked] (B07–B08): the same for
      [S₂] judged at the decision ([ZRule ZNone]), in each domain and
      with either client.

    What this does not say: that there is no desync at all under [S₂].
    The other kinds ([D_message], [D_consumption], [DA_other], [D_state])
    are not looked at here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFDuplex HFServerConn HFClientConn HFConn HFXRun QARead TRLine TRBook TRHop TRCommon TRDesync HSDOne HSDInterp HSDZero.
From FvHttp Require TRPledge.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** B05: the account and the server *)
Record BI (b : book) (s : sconn) : Prop := {
  bi_in : bk_in b = len (s_all s);
  bi_pos : bk_pos b = spos s;
  bi_ent : len (bk_ent b) = len (s_log s);
  bi_none : forall j, nth_error (bk_ent b) j = Some None -> exists m, nth_error (s_log s) j = Some (Idled m);
  bi_some : forall j o, nth_error (bk_ent b) j = Some (Some o) -> o < len (bk_got b);
  bi_at : bk_at b = true -> bk_got b <> [];
  bi_body : forall q, s_mode s = Bodying q -> bk_got b <> [] }.

Lemma nonempty_len {A} (l : list A) : l <> [] <-> 0 < len l.
Proof. destruct l; cbn; split; intros H; try lia; try discriminate; now (exfalso; apply H). Qed.
Lemma removelast_snoc_len {A} (g : list A) x : g <> [] -> len (removelast g ++ [x]) = len g.
Proof. intros N. rewrite length_app. cbn. destruct (exists_last N) as (g' & y & ->). rewrite removelast_last, length_app. cbn. lia. Qed.

Lemma ent_snoc (en : list (option nat)) o j : nth_error (en ++ [o]) j = Some o -> j = len en \/ nth_error en j = Some o.
Proof.
  intros N. destruct (Nat.lt_ge_cases j (len en)) as [L|L]; [right; rewrite nth_error_app1 in N by exact L; exact N|left].
  rewrite nth_error_app2 in N by exact L. destruct (j - len en) as [|z] eqn:Z; [lia|destruct z; discriminate N].
Qed.
Lemma ent_snoc_any (en : list (option nat)) o j x : nth_error (en ++ [o]) j = Some x -> (j = len en /\ x = o) \/ nth_error en j = Some x.
Proof.
  intros N. destruct (Nat.lt_ge_cases j (len en)) as [L|L]; [right; rewrite nth_error_app1 in N by exact L; exact N|left].
  rewrite nth_error_app2 in N by exact L. destruct (j - len en) as [|z] eqn:Z; [|destruct z; discriminate N]. injection N as ->. split; [lia|reflexivity].
Qed.

(** What a take of nothing can be. *)
Lemma take_none px lim lv md z en m : Reads1 px lim lv md z (Some en) m z -> (exists a, en = Idled a) \/ (exists st a, en = Refused st a /\ z <> []).
Proof.
  intros R. inversion R as [|q r c m0 z0 Rq _|st a m0 z0 r Rf _|z0 r P|z0 a B|q z0 Hd|q r c m0 z0 Rq _|q z0]; subst.
  - exfalso. apply req_octets in Rq as (u & E & Nu & _). apply (f_equal (@List.length _)) in E. rewrite length_app in E. destruct u; [now apply Nu|cbn in E; lia].
  - right. exists st, a. split; [reflexivity|]. destruct Rf as (u & y & e & -> & (Nu & _) & _). destruct u; [exfalso; now apply Nu|discriminate].
  - left. exists a. reflexivity.
  - exfalso. apply req_octets in Rq as (u & E & Nu & _). apply (f_equal (@List.length _)) in E. rewrite length_app in E. destruct u; [now apply Nu|cbn in E; lia].
Qed.

Lemma spos_take (s : sconn) a e : len (s_in s) <= len (s_all s) -> a = spos s -> a <= e <= len (s_all s) -> len (s_all s) - len (skipn (e - a) (s_in s)) = e.
Proof. intros L -> (L1 & L2). unfold spos in *. rewrite length_skipn. lia. Qed.

Lemma removelast_snoc_ge {A} (g : list A) x : len g <= len (removelast g ++ [x]).
Proof. destruct g as [|y g]; [cbn; lia|]. rewrite removelast_snoc_len by discriminate. lia. Qed.
Lemma got_mono b e : len (bk_got b) <= len (bk_got (enter b e)).
Proof.
  destruct b as [i p g en w bk]. destruct e; cbn [enter bk_got]; try lia; try (rewrite length_app; cbn; lia).
  - destruct w; cbn [bk_got]; [apply removelast_snoc_ge|]. destruct (p <? e); cbn [bk_got]; [rewrite length_app; cbn; lia|].
    destruct (refused en0 && (p <? i)); cbn [bk_got]; [rewrite length_app; cbn; lia|lia].
Qed.

Lemma bi_fresh : BI book0 sfresh.
Proof. constructor; cbn; try reflexivity; try (intros [|j]; discriminate); try discriminate; try (intros q E; discriminate E). Qed.

Lemma bi_server d k s e b : BI b s -> len (s_in s) <= len (s_all s) -> server_ev e = true -> SOccurs d e s -> xfacts e (k, s) -> BI (enter b e) (sapply e s).
Proof.
  intros [Ii Ip Ie In Is Ia Ib] Ls Se O F. destruct b as [i p g en w bk]. cbn [bk_in bk_pos bk_ent bk_got bk_at] in *.
  destruct e; try discriminate Se; cbn [enter sapply SOccurs xfacts fst snd] in *.
  - (* XsArrive *) constructor; cbn; auto. + rewrite Ii, length_app. reflexivity. + rewrite Ip. unfold spos. cbn. rewrite !length_app. lia.
  - (* XsEnd *) constructor; cbn; auto.
  - (* XsTake *) rename i0 into j0, en0 into x, a into a0, e into z, m into md.
    destruct O as (_ & Rd & _). destruct F as (Fj & Fa & Fz).
    assert (Pz : spos (mkSconn (s_all s) (skipn (z - a0) (s_in s)) (s_end s) (s_log s ++ [x]) md due (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)) = z) by (unfold spos; cbn; exact (spos_take _ _ _ Ls Fa Fz)).
    assert (PZ : z = spos (mkSconn (s_all s) (skipn (z - a0) (s_in s)) (s_end s) (s_log s ++ [x]) md due (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s))) by (symmetry; exact Pz).
    assert (Old : forall j' m, nth_error en j' = Some None -> nth_error (s_log s) j' = Some (Idled m) -> nth_error (s_log s ++ [x]) j' = Some (Idled m))
      by (intros j' m _ Em; rewrite nth_error_app1 by (apply nth_error_Some; congruence); exact Em).
    assert (Le : forall o', len (en ++ [o']) = len (s_log s ++ [x])) by (intros o'; rewrite !length_app; cbn; lia).
    destruct w.
    + assert (Gn : g <> []) by exact (Ia eq_refl). constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode].
      * exact Ii.
      * exact PZ.
      * apply Le.
      * intros j' N. destruct (ent_snoc_any _ _ _ _ N) as [(_ & E)|N']; [discriminate E|]. destruct (In _ N') as (m & Em). exists m. exact (Old _ _ N' Em).
      * intros j' o N. rewrite removelast_snoc_len by exact Gn. destruct (ent_snoc_any _ _ _ _ N) as [(_ & E)|N']; [injection E as ->; apply nonempty_len in Gn; lia|exact (Is _ _ N')].
      * intros Hf; discriminate Hf.
      * intros q _. destruct (removelast g); discriminate.
    + destruct (p <? z) eqn:Lt.
      * constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode].
        -- exact Ii.
        -- exact PZ.
        -- apply Le.
        -- intros j' N. destruct (ent_snoc_any _ _ _ _ N) as [(_ & E)|N']; [discriminate E|]. destruct (In _ N') as (m & Em). exists m. exact (Old _ _ N' Em).
        -- intros j' o N. rewrite length_app. cbn. destruct (ent_snoc_any _ _ _ _ N) as [(_ & E)|N']; [injection E as ->; lia|specialize (Is _ _ N'); lia].
        -- intros Hf; discriminate Hf.
        -- intros q _. destruct g; discriminate.
      * apply Nat.ltb_ge in Lt. assert (Ez : z = a0) by (rewrite Ip in Lt; lia). subst z. rewrite Nat.sub_diag in Rd. cbn [skipn] in Rd.
        destruct (refused x && (p <? i)) eqn:Rf.
        -- constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode].
           ++ exact Ii.
           ++ exact PZ.
           ++ apply Le.
           ++ intros j' N. destruct (ent_snoc_any _ _ _ _ N) as [(_ & E)|N']; [discriminate E|]. destruct (In _ N') as (m & Em). exists m. exact (Old _ _ N' Em).
           ++ intros j' o N. rewrite length_app. cbn. destruct (ent_snoc_any _ _ _ _ N) as [(_ & E)|N']; [injection E as ->; lia|specialize (Is _ _ N'); lia].
           ++ intros _. destruct g; discriminate.
           ++ intros q _. destruct g; discriminate.
        -- constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode].
           ++ exact Ii.
           ++ exact PZ.
           ++ apply Le.
           ++ intros j' N. destruct (ent_snoc_any _ _ _ _ N) as [(Ej & _)|N'].
              ** destruct (take_none _ _ _ _ _ _ _ Rd) as [(m & ->)|(st & m & -> & Nz)]; [exists m; rewrite Ej, nth_error_app2, Ie, Nat.sub_diag by lia; reflexivity|].
                 exfalso. cbn [refused andb] in Rf. apply Nat.ltb_ge in Rf. rewrite Ip, Ii in Rf. unfold spos in Rf. assert (0 < len (s_in s)) by (destruct (s_in s); [now exfalso|cbn; lia]). lia.
              ** destruct (In _ N') as (m & Em). exists m. exact (Old _ _ N' Em).
           ++ intros j' o N. destruct (ent_snoc_any _ _ _ _ N) as [(_ & E)|N']; [discriminate E|exact (Is _ _ N')].
           ++ intros Hf; discriminate Hf.
           ++ intros q Mq. exfalso. inversion Rd; subst; try discriminate Mq; intuition congruence.
  - (* XsHead *) destruct F as (_ & Mr). constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode]; auto.
    + intros j' o N. rewrite length_app. cbn. specialize (Is _ _ N). lia.
    + intros _. destruct g; discriminate.
    + intros q' _. destruct g; discriminate.
  - (* XsDrop *) constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode]; auto. discriminate.
  - (* XsPass *) destruct F as (Fa & Fz & _). constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode]; auto.
    + unfold spos. cbn. symmetry. exact (spos_take _ _ _ Ls Fa Fz).
    + intros H. apply andb_true_iff in H as [H _]. exact (Ia H).
    + intros q Mq. exfalso. destruct O as (_ & [(_ & _ & ->)|(_ & _ & ->)]); discriminate Mq.
  - (* XsAnswer *) constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode]; auto.
    intros q Mq. destruct cl; [discriminate Mq|exact (Ib _ Mq)].
  - (* XsSwitch *) constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode]; auto. discriminate.
  - (* XsEarly *) constructor; cbn [bk_in bk_pos bk_ent bk_got bk_at s_all s_log s_mode]; auto.
    intros q Mq. destruct cl; [discriminate Mq|exact (Ib _ Mq)].
  - constructor; cbn; auto.
  - constructor; cbn; auto. discriminate.
  - constructor; cbn; auto.
Qed.

Lemma enter_client b e : server_ev e = false -> enter b e = b.
Proof. destruct b; destruct e; try discriminate; reflexivity. Qed.

Theorem run_bi c d t b : XRun c d t b -> BI (book_of t) (snd (replay t)).
Proof.
  induction 1 as [|t b e b' X IH S1]; [exact bi_fresh|]. rewrite book_snoc, replay_snoc. pose proof (xrun_state _ _ _ _ X) as Eb. subst b.
  destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & F). pose proof (proj1 S1) as O. unfold Occurs in O.
  assert (Ls : len (s_in (snd (replay t))) <= len (s_all (snd (replay t)))).
  { destruct (srun_suffix _ _ (run_server _ _ _ X)) as (v & E). rewrite E, length_app. lia. }
  destruct (replay t) as [k s] eqn:Rt. cbn [snd fst] in *. destruct (server_ev e) eqn:Se.
  - destruct O as (O & _). unfold xapply. cbn [snd]. exact (bi_server _ _ _ _ _ IH Ls Se O F).
  - rewrite enter_client by exact Se. unfold xapply. cbn [snd]. rewrite sapply_client by exact Se. exact IH.
Qed.

(** ** B05–B06: an octet on no request is of an answer to an [Idled] entry *)
Lemma told_in b o gs k x : nth_error (told_ b o gs) k = Some x -> x = rest_ b o.
Proof.
  intros N. apply nth_error_In in N. unfold told_ in N. apply in_flat_map in N as (g & _ & I). apply repeat_spec in I. exact I.
Qed.
Lemma back_snoc {A} (bk l : list A) p x : nth_error (bk ++ l) p = Some x -> nth_error bk p = Some x \/ exists k, nth_error l k = Some x.
Proof.
  intros N. destruct (Nat.lt_ge_cases p (len bk)) as [L|L]; [left; rewrite nth_error_app1 in N by exact L; exact N|right].
  rewrite nth_error_app2 in N by exact L. eexists. exact N.
Qed.
Lemma rest_some b j : (forall j o, nth_error (bk_ent b) j = Some (Some o) -> o < len (bk_got b)) -> j < len (bk_ent b) ->
  rest_ b (nth j (bk_ent b) None) = None -> nth_error (bk_ent b) j = Some None.
Proof.
  intros Is L R. destruct (nth_error (bk_ent b) j) as [o|] eqn:N; [|apply nth_error_None in N; lia].
  rewrite (nth_error_nth _ _ None N) in R. destruct o as [o|]; [|reflexivity]. exfalso. specialize (Is _ _ N).
  cbn in R. destruct (nth_error (bk_got b) o) eqn:G; [discriminate R|apply nth_error_None in G; lia].
Qed.

Definition IdledAnswer (t : list xev) (n j : nat) : Prop :=
  (exists gs w, nth_error t n = Some (XsAnswer j gs w)) \/ (exists gs, nth_error t n = Some (XsSwitch j gs)).

Theorem unasked_idled c d t b p : XRun c d t b -> nth_error (bk_back (book_of t)) p = Some None ->
  exists n j m, IdledAnswer t n j /\ nth_error (s_log (snd (replay (firstn n t)))) j = Some (Idled m).
Proof.
  intros X. revert p. induction X as [|t b e b' X IH S1]; intros p N; [destruct p; discriminate N|].
  pose proof (xrun_state _ _ _ _ X) as Eb. subst b. pose proof (run_bi _ _ _ _ X) as Bi.
  assert (Lift : forall n j m, IdledAnswer t n j -> nth_error (s_log (snd (replay (firstn n t)))) j = Some (Idled m) ->
    exists n j m, IdledAnswer (t ++ [e]) n j /\ nth_error (s_log (snd (replay (firstn n (t ++ [e]))))) j = Some (Idled m)).
  { intros n j m A E. assert (Ln : n < len t) by (destruct A as [(gs & w & A)|(gs & A)]; apply nth_error_Some; congruence).
    exists n, j, m. rewrite firstn_snoc_lt by lia. split; [|exact E].
    destruct A as [(gs & w & A)|(gs & A)]; [left; exists gs, w|right; exists gs]; rewrite nth_error_app1 by exact Ln; exact A. }
  assert (Here : forall j m, (IdledAnswer [e] 0 j) -> nth_error (s_log (snd (replay t))) j = Some (Idled m) ->
    exists n j m, IdledAnswer (t ++ [e]) n j /\ nth_error (s_log (snd (replay (firstn n (t ++ [e]))))) j = Some (Idled m)).
  { intros j m A E. exists (len t), j, m. rewrite firstn_snoc_len. split; [|exact E].
    destruct A as [(gs & w & A)|(gs & A)]; [left; exists gs, w|right; exists gs]; rewrite nth_error_app2, Nat.sub_diag by lia; exact A. }
  rewrite book_snoc in N. destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & F).
  destruct (book_of t) as [i0 p0 g en w0 bk] eqn:Bt. destruct Bi as [Ii Ip Ie In Is Ia Ib]. cbn [bk_in bk_pos bk_ent bk_got bk_at bk_back] in *.
  destruct e; cbn [enter bk_back] in N;
    try (destruct (IH p N) as (n1 & j1 & m1 & A1 & E1); exact (Lift _ _ _ A1 E1)).
  - (* XsTake *) repeat (match type of N with context [if ?c then _ else _] => destruct c end); cbn [bk_back] in N; destruct (IH p N) as (n1 & j1 & m1 & A1 & E1); exact (Lift _ _ _ A1 E1).
  - (* XsAnswer *) destruct (back_snoc _ _ _ _ N) as [N'|(k & N')]; [destruct (IH p N') as (n1 & j1 & m1 & A1 & E1); exact (Lift _ _ _ A1 E1)|].
    apply told_in in N'. cbn [xfacts] in F. destruct F as (_ & Ej & _ & en1 & El & _).
    assert (Lj : i < len en) by (rewrite Ie; apply nth_error_Some; congruence).
    pose proof (rest_some (Bk i0 p0 g en w0 bk) i Is Lj (eq_sym N')) as Nn. destruct (In _ Nn) as (m1 & Em).
    apply (Here i m1); [left; exists gs, cl; reflexivity|exact Em].
  - (* XsSwitch *) destruct (back_snoc _ _ _ _ N) as [N'|(k & N')]; [destruct (IH p N') as (n1 & j1 & m1 & A1 & E1); exact (Lift _ _ _ A1 E1)|].
    apply told_in in N'. cbn [xfacts] in F. destruct F as (_ & Ej & _ & en1 & El & _).
    assert (Lj : i < len en) by (rewrite Ie; apply nth_error_Some; congruence).
    pose proof (rest_some (Bk i0 p0 g en w0 bk) i Is Lj (eq_sym N')) as Nn. destruct (In _ Nn) as (m1 & Em).
    apply (Here i m1); [right; exists gs; reflexivity|exact Em].
  - (* XsEarly *) destruct (back_snoc _ _ _ _ N) as [N'|(k & N')]; [destruct (IH p N') as (n1 & j1 & m1 & A1 & E1); exact (Lift _ _ _ A1 E1)|].
    apply told_in in N'. cbn [xfacts] in F. destruct F as (_ & _ & _ & _ & _ & q & Mq & _). specialize (Ib _ Mq).
    exfalso. cbn [rest_ bk_got] in N'. destruct (nth_error g (len g - 1)) eqn:G; [discriminate N'|].
    apply nth_error_None in G. apply nonempty_len in Ib. lia.
Qed.

(** A 408 is not a switch. *)
Lemma idled_not_tunnel m ws w : ~ Replied (Idled m) ws w CTunnel.
Proof.
  intros (r & d & -> & St & W). inversion W as [r0 u k U I0 _|r0 u|r0 u k0 ws0 w0 d0 k U I0 _ W0]; subst.
  - pose proof (tunnel_status _ _ _ _ _ _ (proj2 (U false) [])) as T. rewrite St in T. unfold tunnel in T.
    replace (408 <? 300) with false in T by reflexivity. rewrite andb_false_r in T. discriminate T.
  - inversion W0.
Qed.
Theorem switch_not_idled c d t b n j gs m : XRun c d t b -> nth_error t n = Some (XsSwitch j gs) ->
  nth_error (s_log (snd (replay (firstn n t)))) j = Some (Idled m) -> False.
Proof.
  intros X N E. destruct (run_before _ _ _ _ _ _ X N) as (_ & S1). destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & F).
  pose proof (proj1 S1) as O. unfold Occurs in O. cbn [server_ev] in O. destruct O as (O & _). cbn [SOccurs] in O.
  destruct O as (_ & _ & a & Na & _ & Rp & _). cbn [xfacts] in F. destruct F as (_ & Ej & _). subst j.
  rewrite E in Na. injection Na as <-. exact (idled_not_tunnel _ _ _ Rp).
Qed.

(** ** B07–B08: under the strict server, nothing is made for no request *)
Theorem idled_no_back c d t b : XRun c d t b -> ServerIdled t -> forall p, nth_error (bk_back (book_of t)) p <> Some None.
Proof.
  intros X S p N. destruct (unasked_idled _ _ _ _ _ X N) as (n & j & m & [(gs & w & A)|(gs & A)] & E).
  - apply (S n _ A). exists j, gs, w, m. split; [reflexivity|exact E].
  - exact (switch_not_idled _ _ _ _ _ _ _ _ X A E).
Qed.
Theorem idled_no_unasked c d t b : XRun c d t b -> ServerIdled t -> forall x, ~ TRPledge.deeds_ (std d) c d t (Made_unasked x).
Proof.
  intros X S x [D|(a & n & _ & E)]; [|discriminate E]. inversion D as [| | | | | | | |g l s0 I Nb| | |]; subst.
  exact (idled_no_back _ _ _ _ X S _ Nb).
Qed.
Corollary idled_no_da_none c d t b : XRun c d t b -> ServerIdled t ->
  ~ (exists l a z e p n, TRPledge.deeds_ (std d) c d t (Put l a z e) /\ a <= p < z /\ TRPledge.deeds_ (std d) c d t (Made_unasked (l, a)) /\ TRPledge.deeds_ (std d) c d t (Used (l, p) n)) /\
  ~ (exists m r q, TRPledge.deeds_ (std d) c d t (Passed m r q) /\ TRPledge.deeds_ (std d) c d t (Made_unasked r)).
Proof.
  intros X S. split; [intros (l & a & z & e & p & n & _ & _ & U & _)|intros (m & r & q & _ & U)]; exact (idled_no_unasked _ _ _ _ X S _ U).
Qed.

Theorem znone_no_unasked c d t b : XRun c d t b -> ZRule ZNone t -> forall x, ~ TRPledge.deeds_ (std d) c d t (Made_unasked x).
Proof. intros X Z. apply (idled_no_unasked _ _ _ _ X). exact (proj2 (zero_idled_iff _ _ _ _ X) Z). Qed.
Corollary admitz_no_unasked L cx c d t : AdmitZ L ZNone cx c d t -> forall x, ~ TRPledge.deeds_ (std d) c d t (Made_unasked x).
Proof.
  intros (B & Z & _). assert (X : XRun c d t (replay t)) by (destruct L; [exact (proj1 (proj2 B))|exact (proj1 (proj2 (proj1 B)))]).
  exact (znone_no_unasked _ _ _ _ X Z).
Qed.
