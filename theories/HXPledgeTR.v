(** * HFX131 (file HXPledgeTR): the pledge of a server, here and in SD-TR

    [HXPledge.Reader_pledge] and those of [TRPledge] were written apart, the
    one over executions with five rules, the other over [QARead.Run], in
    which only the server's reading is free (HF-F336).  With the other four
    rules those of HF they are about the same executions.

    SD-TR has two.  [TRPledge.Held_here] looks at how this execution goes
    on; [TRPledge.Pledged], which the core uses, also at every other client
    and all that it may have done that the server did not see.

    - [pledge_tr]: a server's pledge to stop at [a + n] is [Held_here] for
      [n] octets;
    - [tr_pledge]: and back, if the server is in the content of the request.
      SD-TR's asks that it stands at a request, which its book says also
      when the request was refused, or given up, and nothing of it taken;
    - [pledge_iff];
    - [Firm_pledge]: ours, asked for all clients in the same way;
      [firm_iff]: that is [TRPledge.Pledged].  [firm_tr]: once made, it is
      what SD-TR puts in the book;
    - [not_firm]: ours alone is less: where this client is done, its end
      can be settled by what the client has sent, and the server is bound
      to nothing;
    - [sender_iff]: the sender's pledge is the claim that SD-TR writes down
      for a request, once an octet of it is written.  SD-TR has it from the
      start of the request;
    - [reader_sent]: that makes no difference where a server has read a
      header section: then an octet at that place is written. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QABound QARecv TRLine TRBook TRSafe TRCommon TRHop TRPledge HXWrite HXReply HXPledge.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition only (r : rule) (c : ccfg) (d : scfg) : rules := mkRules strictly r (kstd c) (sstd d) lstd.
Section Same.
Variables (hd : hrule) (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation g := (only r c d).
Local Abbreviation Run := (QARead.Run r c d).
Local Abbreviation run := (HRun hd g c d).
Lemma run_same t b : GRun g c d t b <-> Run t b.
Proof. unfold only. rewrite reply_std, write_std. apply recv_std. Qed.
Lemma run_strip t b : run t b -> Run (strip t) b.
Proof. intros R. apply run_same. exact (hrun_strip _ _ _ _ _ _ R). Qed.
Lemma state_same t b b' : run t b -> Run (strip t) b' -> b' = b.
Proof. intros R R'. apply run_same in R'. rewrite (reply_state _ _ _ _ _ R'). symmetry. exact (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R)). Qed.
(** What comes after is the same, too. *)
Lemma run_lift t b u b' : run t b -> Run (strip t ++ u) b' -> exists t', run (t ++ t') b' /\ strip t' = u.
Proof.
  intros R. revert b'. induction u as [|e u IH] using rev_ind; intros b' R'.
  - rewrite app_nil_r in R'. rewrite (state_same _ _ _ R R'). exists []. rewrite app_nil_r. auto.
  - rewrite app_assoc in R'. apply run_same in R'. inversion R' as [E|t0 b0 e0 b1 R0 S E]; [destruct (strip t ++ u); discriminate E|]. apply app_inj_tail in E as [-> ->]. apply run_same in R0. destruct (IH _ R0) as (t' & Rt & <-). destruct (is_early e) eqn:E.
    + destruct e; try discriminate E. pose proof S as ((_ & _ & q & M & _) & _). eexists (t' ++ [HEarly _ _ _]). rewrite app_assoc, strip_app. split; [|reflexivity]. econstructor; [exact Rt|]. split; [exact S|]. exists q. split; [exact M|reflexivity].
    + exists (t' ++ [HX e]). rewrite app_assoc, strip_app. split; [|reflexivity]. econstructor; [exact Rt|]. split; assumption.
Qed.

(** ** The book and the state *)
Lemma at_body t b q : Run t b -> s_mode (snd b) = Bodying q -> bk_at (book_of t) = true.
Proof.
  intros R. revert q. induction R as [|t [k s] e b' R IH S]; intros q M; [discriminate M|]. destruct S as (A & -> & _). rewrite book_snoc. cbn [snd xapply] in *. destruct (book_of t) as [i p g0 en w bk]. cbn [bk_at] in IH.
  unfold Asks, SAsks in A. destruct e; cbn [server_ev asks Reads fst snd sapply s_mode enter bk_at] in *; try exact (IH _ M); try discriminate M; try reflexivity.
  - destruct A as ((_ & N & _) & _). destruct (N _ M).
  - destruct A as ((_ & N & _) & _). destruct (N _ M).
  - destruct cl; [discriminate M|exact (IH _ M)].
  - destruct cl; [discriminate M|exact (IH _ M)].
Qed.
Hypothesis So : Solid r.
(** The octets of a request that was taken lie before the server. *)
Lemma whole_low t b a n : Run t b -> In (a, n, true) (bk_got (book_of t)) -> a + n <= spos (snd b).
Proof.
  intros R. revert a n. induction R as [|t [k s] e b' R IH S]; intros a n I; [destruct I|]. pose proof (sound _ _ _ (so_head _ So) _ _ R) as Sd. pose proof (sd_pos _ _ Sd) as P. pose proof (sd_le _ _ Sd) as L. destruct S as (_ & -> & Fa). rewrite book_snoc in I. unfold spos in *. cbn [snd xapply] in *.
  destruct (book_of t) as [i p g0 en w bk]. cbn [bk_got bk_pos] in *. destruct e as [y|ee|j q y a0|y|j r0 a0 z fin m|j st a0 z fin m|a0 z| | |y|ee|j x a0 z m due|j q|j q|a0 z m|j gs cl|j gs|x cl|y| |]; cbn [enter sapply s_in s_all bk_got] in *; try exact (IH _ _ I); try (rewrite !length_app; specialize (IH _ _ I); lia); cbn [xfacts snd] in Fa; unfold spos in Fa; rewrite ?length_skipn.
  - assert (Old : In (a, n, true) g0 -> a + n <= len (s_all s) - (len (s_in s) - (z - a0))) by (intros J; specialize (IH _ _ J); lia).
    destruct w; [|destruct (p <? z) eqn:X; [|destruct (_ && _)]]; cbn [bk_got] in I; try exact (Old I); apply in_app_or in I as [I|[I|[]]]; try discriminate I; try exact (Old I); try exact (Old (removelast_in _ _ I)); injection I as <- <- _; lia.
  - apply in_app_or in I as [I|[I|[]]]; [exact (IH _ _ I)|discriminate I].
  - specialize (IH _ _ I). lia.
Qed.
Lemma whole_stays t e b a n : Run (t ++ [e]) b -> In (a, n, true) (bk_got (book_of t)) -> In (a, n, true) (bk_got (book_of (t ++ [e]))).
Proof.
  intros R I. destruct (whole_front _ _ _ _ _ _ R) as (b0 & R0). pose proof (sd_at _ _ (sound _ _ _ (so_head _ So) _ _ R0)) as A. rewrite book_snoc. destruct (book_of t) as [i p g0 en w bk]. cbn [bk_got bk_at bk_pos] in *.
  destruct e; cbn [enter bk_got]; try exact I; try (apply in_or_app; now left). destruct w; [|destruct (_ <? _); [|destruct (_ && _)]]; cbn [bk_got]; try exact I; apply in_or_app; left; try exact I.
  destruct (A eq_refl) as (l & ->). rewrite removelast_last. apply in_app_or in I as [I|[I|[]]]; [exact I|discriminate I].
Qed.
Lemma take_whole t b i q a z m due : Run t b -> In (XsTake i (Took q) a z m due) t -> a < z /\ In (a, z - a, true) (bk_got (book_of t)).
Proof.
  revert b. induction t as [|e t IH] using rev_ind; intros b R I; [destruct I|]. destruct (whole_front _ _ _ _ _ _ R) as (b0 & R0). apply in_app_or in I as [I|[->|[]]].
  - destruct (IH _ R0 I) as (L & J). split; [exact L|exact (whole_stays _ _ _ _ _ R J)].
  - inversion R as [E|t0 b1 e0 b2 R1 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. pose proof (solid_step r c d So _ _ _ _ _ _ _ _ _ R1 S) as L. split; [exact L|]. pose proof (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ R1)) as P. destruct S as (_ & _ & Fa). cbn [xfacts] in Fa. destruct Fa as (_ & Ea & _).
    rewrite book_snoc. destruct (book_of t) as [i0 p g0 en w bk]. cbn [bk_pos] in P. rewrite <- P in Ea. subst a. cbn [enter]. destruct w; [cbn [bk_got]; apply in_or_app; right; now left|]. rewrite (proj2 (Nat.ltb_lt p z) L). cbn [bk_got]. apply in_or_app. right. now left.
Qed.
Lemma whole_since t b u b' a n : Run t b -> Run (t ++ u) b' -> In (a, n, true) (bk_got (book_of (t ++ u))) -> spos (snd b) <= a -> exists i q m due, In (XsTake i (Took q) a (a + n) m due) u.
Proof.
  intros R. revert b'. induction u as [|e u IH] using rev_ind; intros b' R' I L.
  - rewrite app_nil_r in *. pose proof (got_some _ _ _ So _ _ _ _ R I) as P. pose proof (whole_low _ _ _ _ R I). lia.
  - rewrite app_assoc in *. inversion R' as [E|t0 b1 e0 b2 R1 S E]; [destruct (t ++ u); discriminate E|]. apply app_inj_tail in E as [-> ->].
    assert (Old : In (a, n, true) (bk_got (book_of (t ++ u))) -> exists i q m due, In (XsTake i (Took q) a (a + n) m due) (u ++ [e])).
    { intros J. destruct (IH _ R1 J L) as (i & q & m & due & K). exists i, q, m, due. apply in_or_app. now left. }
    pose proof (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ R1)) as P. destruct S as (_ & _ & Fa). rewrite book_snoc in I. destruct (book_of (t ++ u)) as [i0 p g0 en w bk]. cbn [bk_got bk_pos] in *. destruct e as [y|ee|j q y a0|y|j r0 a0 z fin m|j st a0 z fin m|a0 z| | |y|ee|j x a0 z m due|j q|j q|a0 z m|j gs cl|j gs|x cl|y| |]; try exact (Old I); cbn [enter] in I.
    + cbn [xfacts] in Fa. destruct Fa as (_ & Ea & Le). rewrite <- P in Ea. subst a0.
      destruct w; [|destruct (p <? z) eqn:X; [|destruct (_ && _)]]; cbn [bk_got] in I; try exact (Old I); apply in_app_or in I as [I|[I|[]]]; try discriminate I; try exact (Old I); try exact (Old (removelast_in _ _ I)).
      all: injection I as <- <- T; destruct x as [q|? ?|?]; try discriminate T; exists j, q, m, due; apply in_or_app; right; left; f_equal; lia.
    + cbn [bk_got] in I. apply in_app_or in I as [I|[I|[]]]; [exact (Old I)|discriminate I].
Qed.
Lemma msgs_take t a z : In (a, z) (msgs ToServer t) <-> exists i q m due, In (XsTake i (Took q) a z m due) (strip t).
Proof.
  unfold msgs. rewrite in_flat_map. split.
  - intros (e & I & J). destruct e as [e| |]; try destruct J. destruct e; try destruct J. destruct en as [q|? ?|?]; [destruct J as [J|[]]|destruct J|destruct J]. injection J as <- <-. exists i, q, m, due. unfold strip. apply in_flat_map. eexists. split; [exact I|now left].
  - intros (i & q & m & due & I). unfold strip in I. apply in_flat_map in I as (e & I & J). exists e. split; [exact I|]. destruct e as [e| |]; [destruct J as [->|[]]; now left|destruct J as [J|[]]; discriminate J|destruct J].
Qed.

(** ** The same pledge *)
Theorem pledge_tr t a z : Reader_pledge hd g c d ToServer t a z -> a < z /\ Held_here r c d (strip t) a (z - a).
Proof.
  intros ((b & R & <- & q & M) & P & t' & b' & R' & I). cbn [stands] in *. pose proof (run_strip _ _ R) as Q. pose proof (run_strip _ _ R') as Q'. rewrite strip_app in Q'.
  apply msgs_take in I as (i & q' & m & due & I). destruct (take_whole _ _ _ _ _ _ _ _ Q' (in_or_app _ _ _ (or_intror I))) as (L & J). split; [exact L|]. split; [|split].
  - split; [exact (at_body _ _ _ Q M)|exact (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ Q))].
  - exists (strip t'), b'. split; [exact Q'|exact J].
  - intros u bu n Ru Iu. destruct (whole_since _ _ _ _ _ _ Q Ru Iu (le_n _)) as (i1 & q1 & m1 & due1 & I1). destruct (run_lift _ _ _ _ R Ru) as (tu & Rt & <-). rewrite <- (P tu bu (spos (snd b) + n) Rt); [lia|]. apply msgs_take. eauto 6.
Qed.
Theorem tr_pledge t b q a n : run t b -> s_mode (snd b) = Bodying q -> Held_here r c d (strip t) a n -> Reader_pledge hd g c d ToServer t a (a + n).
Proof.
  intros R M ((_ & A) & (u & bu & Ru & Iu) & P). pose proof (run_strip _ _ R) as Q. rewrite (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ Q)) in A. subst a. split; [|split].
  - exists b. split; [exact R|]. split; [reflexivity|eauto].
  - intros t' b' z' R' I. apply msgs_take in I as (i & q' & m & due & I). apply run_strip in R'. rewrite strip_app in R'. destruct (take_whole _ _ _ _ _ _ _ _ R' (in_or_app _ _ _ (or_intror I))) as (L & J). rewrite <- (P _ _ _ R' J). lia.
  - destruct (whole_since _ _ _ _ _ _ Q Ru Iu (le_n _)) as (i & q1 & m & due & I). destruct (run_lift _ _ _ _ R Ru) as (t' & R' & <-). exists t', bu. split; [exact R'|]. apply msgs_take. eauto 6.
Qed.
Corollary pledge_iff t b q a n : run t b -> s_mode (snd b) = Bodying q -> (Reader_pledge hd g c d ToServer t a (a + n) <-> Held_here r c d (strip t) a n).
Proof.
  intros R M. split; [|exact (tr_pledge _ _ _ _ _ R M)]. intros P. apply pledge_tr in P as (_ & P). now replace (a + n - a) with n in P by lia.
Qed.
(** ** The end that writes *)
Theorem sender_iff t b a z : run t b -> (Sender_pledge ToServer t a z <-> (exists i, Wire (strip t) (Says (@Claim nat bool (Some i) true a z Whole true))) /\ a < len (outs ToServer (strip t))).
Proof.
  intros R. split.
  - intros (m & (G & Lm & W) & <- & <-). unfold Generated, mades in G. apply in_flat_map in G as (e & Ie & G). cbn [made] in G. apply in_map_iff in G as (y & <- & G). assert (I : In y (begun (strip t))) by (apply in_flat_map; eauto).
    apply In_nth_error in I as (i & I). split; [exists i; exact (W_req _ _ _ I)|cbn in *; destruct W as [W|W]; [discriminate W|lia]].
  - intros ((i & W) & L). inversion W as [j y Y E| | | | | | |]; subst. exists (IReq y). split; [|split; reflexivity]. apply run_strip in R. destruct (proj2 (begun_place _ _ _ _ _ R) _ _ Y) as (_ & _ & Pn).
    split; [|split; [cbn; lia|right; cbn; lia]]. apply nth_error_In in Y. unfold begun in Y. apply in_flat_map in Y as (e & Ie & Y). unfold Generated, mades. apply in_flat_map. exists e. split; [exact Ie|]. now apply in_map.
Qed.
(** Where the server has read a header section, something is written. *)
Theorem reader_sent t a z : Reader_pledge hd g c d ToServer t a z -> a < len (outs ToServer (strip t)).
Proof.
  intros ((b & R & <- & q & M) & _). cbn [stands]. pose proof (run_strip _ _ R) as Q. pose proof (sound _ _ _ (so_head _ So) _ _ Q) as Sd. destruct (sd_at _ _ Sd (at_body _ _ _ Q M)) as (l & E).
  assert (J : In (bk_pos (book_of (strip t)), 0, false) (bk_got (book_of (strip t)))) by (rewrite E; apply in_elt). pose proof (sd_got _ _ Sd _ _ _ J) as K. unfold in_reach in K. cbn [fst snd] in K. rewrite (sd_pos _ _ Sd), (sd_in _ _ Sd) in K.
  pose proof (proj1 (proj2 (reply_octets _ _ _ ToServer _ _ (hrun_strip _ _ _ _ _ _ R)))) as O. cbn [r_side] in O. rewrite O in K. pose proof (proj2 (reached_low _ _ _ _ _ Q)). lia.
Qed.
End Same.
(** With HF's rule for the server these are the executions of HF. *)
Corollary pledge_hf hd c d t b q a n : HRun hd (ghf c d) c d t b -> s_mode (snd b) = Bodying q -> (Reader_pledge hd (ghf c d) c d ToServer t a (a + n) <-> Held_here (std d) c d (strip t) a n).
Proof. apply (pledge_iff hd (std d) c d (solid_std d)). Qed.

(** ** Whoever the client is *)
Section Firm.
Variables (hd : hrule) (r : rule) (d : scfg).
Hypothesis So : Solid r.
Definition Firm_pledge (c : ccfg) (t : list hev) (a z : nat) : Prop := Reader_pledge hd (only r c d) c d ToServer t a z /\
  forall c0 t0 t' b' z', Same_server (strip t) (strip t0) -> HRun hd (only r c0 d) c0 d (t0 ++ t') b' -> In (a, z') (msgs ToServer t') -> z' = z.
(** The server's state is what its own events made of it. *)
Lemma server_state c t b : QARead.Run r c d t b -> snd b = fold_left (fun s e => sapply e s) (filter server_ev t) sfresh.
Proof.
  induction 1 as [|t [k s] e b' _ IH (_ & -> & _)]; [reflexivity|]. rewrite filter_app, fold_left_app, <- IH. cbn [snd xapply filter]. destruct (server_ev e) eqn:E; [reflexivity|]. exact (sapply_client _ _ E).
Qed.
Lemma same_state c c0 t t0 b b0 : QARead.Run r c d t b -> QARead.Run r c0 d t0 b0 -> Same_server t t0 -> snd b0 = snd b.
Proof. intros R R0 S. rewrite (server_state _ _ _ R), (server_state _ _ _ R0), S. reflexivity. Qed.
Theorem firm_iff c t b q a n : HRun hd (only r c d) c d t b -> s_mode (snd b) = Bodying q -> (Firm_pledge c t a (a + n) <-> TRPledge.Pledged r c d (strip t) a n).
Proof.
  intros R M. pose proof (run_strip _ _ _ _ _ _ R) as Q. split.
  - intros (P & F). apply (pledge_iff hd r c d So _ _ _ _ _ R M) in P as (A & C & _). split; [exact A|exact C|]. intros c0 t0 u bu n' Sm Ru I.
    destruct (whole_front _ _ _ _ _ _ Ru) as (b0 & R0). destruct (run_lift hd r c0 d [] jfresh t0 b0 (HR_here _ _ _ _) R0) as (T0 & H0 & E0). cbn [app] in H0. rewrite <- E0 in *.
    destruct A as (_ & A). rewrite (sd_pos _ _ (sound _ _ _ (so_head _ So) _ _ Q)) in A. pose proof (same_state _ _ _ _ _ _ Q R0 Sm) as Es.
    destruct (whole_since r c0 d So _ _ _ _ _ _ R0 Ru I ltac:(rewrite Es, A; apply le_n)) as (i & q1 & m & due & J). destruct (run_lift hd r c0 d _ _ _ _ H0 Ru) as (tu & Ht & <-).
    pose proof (F c0 T0 tu bu (a + n') Sm Ht ltac:(apply msgs_take; eauto 6)). lia.
  - intros P. split; [apply (tr_pledge hd r c d So _ _ _ _ _ R M), pledged_here; exact P|]. intros c0 t0 t' b' z' Sm R' I. apply msgs_take in I as (i & q' & m & due & I). apply run_strip in R'. rewrite strip_app in R'.
    destruct (take_whole r c0 d So _ _ _ _ _ _ _ _ R' (in_or_app _ _ _ (or_intror I))) as (L & J). rewrite <- (pl_only _ _ _ _ _ _ P _ _ _ _ _ Sm R' J). lia.
Qed.
(** Made at some time. *)
Corollary firm_tr c t t' a z : Firm_pledge c t a z -> a < z /\ Bound_in r c d (strip (t ++ t')) a (z - a).
Proof.
  intros P. destruct P as (P0 & F). pose proof (pledge_tr _ _ _ _ So _ _ _ P0) as (L & _). split; [exact L|]. exists (strip t), (strip t'). split; [apply strip_app|]. destruct P0 as ((b & R & A & q & M) & P1). apply (firm_iff c t b q a (z - a) R M).
  replace (a + (z - a)) with z by lia. split; [split; [exists b; split; [exact R|split; [exact A|eauto]]|exact P1]|exact F].
Qed.
End Firm.
(** This execution alone may leave one end, and the server is not bound. *)
Theorem not_firm hd : exists t a z, Reader_pledge hd (only free_ cl2 px) cl2 px ToServer t a z /\ ~ Firm_pledge hd free_ px cl2 t a z /\ forall a n, ~ TRPledge.Pledged free_ cl2 px (strip t) a n.
Proof.
  assert (So : Solid free_) by apply sees_solid_. destruct fenced_free as ((b & R) & H & N). destruct (run_lift hd free_ cl2 px [] jfresh fenced b (HR_here _ _ _ _) R) as (t & Rt & E). cbn [app] in Rt.
  assert (M : s_mode (snd b) = Bodying with_length) by (rewrite (run_is _ _ _ _ _ R); vm_compute; reflexivity). exists t, 0, (0 + len ga). split; [apply (tr_pledge hd free_ cl2 px So _ _ _ _ _ Rt M); rewrite E; exact H|]. rewrite E. split; [|exact N].
  intros F. apply (firm_iff hd free_ px So _ _ _ _ _ _ Rt M) in F. rewrite E in F. exact (N _ _ F).
Qed.
