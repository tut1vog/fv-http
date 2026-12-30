(** * HSD-III-B B08 (part): the requests are cut rightly, on every run of HF

    [TRHop.hop_is]: on HTTP/1.1 the frozen core holds exactly where four
    things do, [BoundaryB], [HopB], [Ends_] and [Out_].  This file proves
    the first of them on every run of HF, whatever the server does with
    an idle connection.

    - [run_texts]: what the client has written and has still to write is
      its requests' octets, one after another, each of the strict grammar.
    - [seq_cut]: what the server has read, entry by entry, ends exactly at
      the end of the client's first requests, one for each entry.
    - [at_mode]: while the account stands within a request ([bk_at]), the
      server is not reading a new one.
    - [run_boundary]: [BoundaryB] on every run of HF. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFDuplex HFServerConn HFClientConn HFConn HFXRun HFXInst QARead TRLine TRBook HSDInterp HSDZero HSDUnasked.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition texts_ (t : list xev) : list bytes := map qi_text (begun t).
Definition Strict_ (t : list xev) : Prop := forall y, In y (begun t) -> exists cl, ReqOctets strict (qi_text y) (qi_req y) cl.

Lemma begun_snoc t e : begun (t ++ [e]) = begun t ++ ev_begun e.
Proof. unfold begun. apply flat_snoc. Qed.

(** ** What the client writes *)
Theorem run_texts c d t b : XRun c d t b -> c_out (fst b) ++ c_left (fst b) = concat (texts_ t) /\ Strict_ t.
Proof.
  induction 1 as [|t b e b' X (IH & Is) S1]; [split; [reflexivity|intros y []]|].
  destruct (xstep_parts _ _ _ _ _ S1) as (_ & -> & F). unfold texts_, Strict_ in *. rewrite begun_snoc, map_app, concat_app.
  destruct b as [k s]. unfold xapply. cbn [fst snd] in *.
  destruct e; cbn [ev_begun map concat kapply with_mode c_out c_left xfacts fst snd] in *; rewrite ?app_nil_r; try (split; [exact IH|exact Is]).
  - destruct F as (_ & _ & Lk & cl & U). split; [rewrite <- IH, Lk, app_nil_r; reflexivity|].
    intros y I. apply in_app_or in I as [I|[<-|[]]]; [exact (Is _ I)|exists cl; exact U].
  - destruct F as (u & Lk). split; [rewrite <- IH, Lk, <- app_assoc, skipn_app, skipn_all, Nat.sub_diag; reflexivity|].
    exact Is.
Qed.

(** ** What the server has read *)
Lemma req_empty p q r c : ~ Req p [] q r c.
Proof. intros R. apply req_octets in R as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. Qed.
Lemma passed_empty px r : ~ PassedBy px [] r.
Proof. intros P. destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. Qed.

Definition Opening (m : smode) : Prop := m = Reading \/ exists q, m = Bodying q.

Theorem seq_cut px lim lv l : forall x m y ys bb, Sequence px lim lv x l m y -> Opening m -> (forall y, In y ys -> exists cl, ReqOctets strict (qi_text y) (qi_req y) cl) ->
  x ++ bb = concat (map qi_text ys) -> x = concat (map qi_text (firstn (len l) ys)) ++ y.
Proof.
  induction l as [|a l IH]; intros x m y ys bb H Op Ys E.
  - inversion H; subst; try reflexivity; destruct Op as [M|(q & M)]; discriminate M.
  - inversion H as [|x0|x0 q r c l0 m0 z R G H' | x0 q r c R|x0 st a0 r l0 m0 z F P H'|x0 st a0 F|x0 st a0 F|x0 a0|x0 q Hh]; subst;
      try (destruct Op as [M|(q' & M)]; discriminate M).
    + destruct ys as [|y0 ys]; [cbn in E; apply app_eq_nil in E as [-> _]; destruct (req_empty _ _ _ _ R)|].
      destruct (Ys y0 (or_introl eq_refl)) as (cl0 & _ & R0). pose proof (R0 (concat (map qi_text ys))) as R1. cbn [map concat] in E. rewrite <- E in R1.
      destruct (req_one_cut _ _ _ _ _ _ _ _ _ R1 (req_more _ _ _ _ _ bb R)) as (Er & _).
      pose proof (IH r m y ys bb H' Op (fun y I => Ys y (or_intror I)) (eq_sym Er)) as Ir. destruct (proj1 (req_octets _ _ _ _ _) R) as (u & Ex & _).
      assert (Eu : u = qi_text y0) by (rewrite Ex, Er, <- app_assoc in E; exact (app_inv_tail _ _ _ E)).
      rewrite Ex, Eu, Ir. cbn [firstn map concat len]. rewrite app_assoc. reflexivity.
    + destruct ys as [|y0 ys]; [cbn in E; apply app_eq_nil in E as [-> _]; destruct (passed_empty _ _ P)|].
      destruct (Ys y0 (or_introl eq_refl)) as (cl0 & _ & R0). pose proof (R0 (concat (map qi_text ys))) as R1. cbn [map concat] in E. rewrite <- E in R1.
      pose proof (passed_end strict _ _ _ _ _ eq_refl R1 (passed_more _ _ bb (passed_by_passed _ _ _ P))) as Er.
      pose proof (IH r m y ys bb H' Op (fun y I => Ys y (or_intror I)) Er) as Ir. destruct (passed_by_cut _ _ _ P) as (u & Ex & _).
      assert (Eu : u = qi_text y0) by (rewrite Ex, <- Er, <- app_assoc in E; exact (app_inv_tail _ _ _ E)).
      rewrite Ex, Eu, Ir. cbn [firstn map concat len]. rewrite app_assoc. reflexivity.
Qed.

(** ** Where the server stands *)
Lemma req_self p x q c : ~ Req p x q x c.
Proof. intros R. apply req_octets in R as (u & E & Nu & _). apply (f_equal (@List.length _)) in E. rewrite length_app in E. destruct u; [now apply Nu|cbn in E; lia]. Qed.
Lemma passed_self px x : ~ PassedBy px x x.
Proof. intros P. destruct (passed_by_cut _ _ _ P) as (u & E & Nu & _). apply (f_equal (@List.length _)) in E. rewrite length_app in E. destruct u; [now apply Nu|cbn in E; lia]. Qed.
Lemma reads_self_reading px lim lv md z en : Reads1 px lim lv md z (Some en) Reading z -> False.
Proof.
  intros R. inversion R; subst; try discriminate;
    repeat match goal with H : _ \/ _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end; try discriminate;
    first [eapply req_self; eassumption|eapply passed_self; eassumption].
Qed.
Theorem at_mode c d t b : XRun c d t b -> bk_at (book_of t) = true -> s_mode (snd (replay t)) <> Reading.
Proof.
  induction 1 as [|t b e b' X IH S1]; [discriminate|]. pose proof (xrun_state _ _ _ _ X) as Eb. subst b.
  pose proof (run_bi _ _ _ _ X) as Bi. rewrite book_snoc, replay_snoc. destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & F).
  pose proof (proj1 S1) as O. unfold Occurs in O. destruct (book_of t) as [i0 p0 g en w0 bk] eqn:Bt. destruct Bi as [_ Ip _ _ _ _ _]. cbn [bk_pos] in Ip.
  destruct (replay t) as [k s] eqn:Rt. cbn [fst snd] in *. unfold xapply. cbn [snd].
  destruct e; cbn [enter bk_at sapply s_mode server_ev] in *; try exact IH; try (intros _; discriminate).
  - (* XsTake *) destruct O as ((_ & Rd & _) & _). destruct F as (_ & Fa & Fz).
    repeat (match goal with |- context [if ?c then _ else _] => destruct c eqn:? end); cbn [bk_at]; try discriminate.
    intros _ Mr. subst m. match goal with H : (p0 <? e) = false |- _ => apply Nat.ltb_ge in H end.
    cbn [fst snd] in Fa, Fz. assert (e = a) as -> by lia. rewrite Nat.sub_diag in Rd. cbn [skipn] in Rd.
    exact (reads_self_reading _ _ _ _ _ _ Rd).
  - (* XsPass *) destruct O as (O & _). destruct F as (Fa & Fz & _). intros H. apply andb_true_iff in H as [_ H]. apply negb_true_iff, Nat.ltb_ge in H.
    cbn [fst snd] in Fa, Fz. assert (e = a) as -> by lia. cbn [SOccurs] in O. rewrite Nat.sub_diag in O. cbn [skipn] in O. destruct O as (_ & [(_ & P & _)|(_ & _ & ->)]); [|discriminate].
    destruct (passed_self _ _ P).
  - destruct cl; [intros _; discriminate|exact IH].
  - destruct cl; [intros _; discriminate|exact IH].
Qed.

(** ** At a boundary of the client's requests *)
Lemma len_concat (l : list qinst) : len (concat (map qi_text l)) = list_sum (map (fun y => len (qi_text y)) l).
Proof. induction l as [|y l IH]; [reflexivity|]. cbn. rewrite length_app, IH. reflexivity. Qed.
Lemma skipn_cons_nth {A} (l : list A) j y r : skipn j l = y :: r -> nth_error l j = Some y.
Proof. revert l. induction j as [|j IH]; intros [|x l] E; cbn in *; try discriminate; [now injection E as -> _|exact (IH _ E)]. Qed.

Theorem boundary_here c d t : XRun c d t (replay t) -> Opening (s_mode (snd (replay t))) ->
  exists bb, s_in (snd (replay t)) ++ bb = concat (map qi_text (skipn (len (s_log (snd (replay t)))) (begun t))) /\
    forall y, nth_error (begun t) (len (s_log (snd (replay t)))) = Some y -> qi_at y = spos (snd (replay t)).
Proof.
  intros X Op. destruct (run_texts _ _ _ _ X) as (Tx & St). pose proof (xrun_jrun _ _ _ _ X) as J.
  destruct (replay t) as [k s] eqn:Rt. cbn [fst snd] in *. destruct (conn_ends _ _ _ _ J) as (_ & Rs & (b0 & Bo) & _).
  pose proof (server_log _ _ Rs) as Q. set (j := len (s_log s)).
  assert (E : s_all s ++ (b0 ++ c_left k) = concat (map qi_text (begun t))) by (rewrite app_assoc, <- Bo; exact Tx).
  pose proof (seq_cut _ _ _ _ _ _ _ _ _ Q Op St E) as C. fold j in C.
  exists (b0 ++ c_left k). split.
  - rewrite <- (firstn_skipn j (begun t)), map_app, concat_app, C, <- app_assoc in E. exact (app_inv_head _ _ _ E).
  - intros y N. pose proof (run_std c d t (k, s)) as Rr. apply Rr in X. destruct (proj2 (begun_place _ _ _ _ _ X) _ _ N) as (_ & A & _).
    rewrite A, <- len_concat. unfold spos. rewrite C, length_app. lia.
Qed.

Lemma in_removelast {A} (l : list A) x : In x (removelast l) -> In x l.
Proof. induction l as [|y [|z l] IH]; cbn; [tauto|tauto|]. intros [->|I]; [now left|right; exact (IH I)]. Qed.

Lemma skipn_same (z : bytes) k : k <= len z -> skipn k z = z -> k = 0.
Proof. intros L E. apply (f_equal (@List.length _)) in E. rewrite length_skipn in E. destruct (len z); lia. Qed.

(** ** [BoundaryB] on every run *)
Theorem run_boundary c d t b : XRun c d t b -> BoundaryB t.
Proof.
  induction 1 as [|t b e b' X IH S1]; [intros a n f []|]. pose proof (xrun_state _ _ _ _ X) as Eb. subst b.
  pose proof (run_bi _ _ _ _ X) as Bi. pose proof (at_mode _ _ _ _ X) as Am. pose proof (boundary_here _ _ _ X) as Bh. pose proof (proj2 (run_texts _ _ _ _ X)) as St.
  assert (Lift : forall a n f, (exists y, In y (begun t) /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y))) ->
    exists y, In y (begun (t ++ [e])) /\ qi_at y = a /\ n <= len (qi_text y) /\ (f = true -> n = len (qi_text y))).
  { intros a n f (y & I & H). exists y. split; [rewrite begun_snoc; apply in_or_app; now left|exact H]. }
  intros ga gn gf I. apply Lift. rewrite book_snoc in I. destruct (xstep_parts _ _ _ _ _ S1) as (_ & _ & F). pose proof (proj1 S1) as O. unfold Occurs in O.
  destruct (book_of t) as [i0 p0 g en w0 bk] eqn:Bt. destruct Bi as [Ii Ip _ _ _ _ _]. cbn [bk_pos bk_in bk_at] in Ip, Ii, Am.
  unfold BoundaryB in IH. rewrite Bt in IH. cbn [bk_got] in IH.
  destruct (replay t) as [k s] eqn:Rt. cbn [fst snd] in *.
  (* the next request, when something of it is in *)
  assert (Next : Opening (s_mode s) -> s_in s <> [] -> exists y rest bb, skipn (len (s_log s)) (begun t) = y :: rest /\ In y (begun t) /\ qi_at y = p0 /\
    s_in s ++ bb = qi_text y ++ concat (map qi_text rest)).
  { intros Op Ne. destruct (Bh Op) as (bb & E & A). destruct (skipn (len (s_log s)) (begun t)) as [|y rest] eqn:K.
    - cbn in E. apply app_eq_nil in E as [? _]. contradiction.
    - exists y, rest, bb. split; [reflexivity|]. pose proof (skipn_cons_nth _ _ _ _ K) as N. split; [exact (nth_error_In _ _ N)|]. split; [rewrite (A _ N); exact (eq_sym Ip)|exact E]. }
  destruct e; cbn [enter bk_got] in I; try exact (IH _ _ _ I).
  - (* XsTake *) destruct O as ((_ & Rd & _) & _). destruct F as (_ & Fa & Fz). rename en0 into x, a into a0, e into z. cbn [fst snd] in Fa, Fz.
    assert (Lz : z - a0 <= len (s_in s)) by (destruct (srun_suffix _ _ (proj1 (proj2 (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ X))))) as (v & Ev); cbn [fst snd] in Fa, Fz; unfold spos in Fa; rewrite Ev, length_app in Fa, Fz; lia).
    assert (Op : Opening (s_mode s)) by (inversion Rd; subst; first [now left|right; eexists; reflexivity|idtac]).
    (* the new entry *)
    assert (New : forall nn ff, (nn = z - p0 /\ ff = took x /\ p0 < z) \/ (nn = 0 /\ ff = false /\ refused x = true /\ p0 < i0) ->
      exists y, In y (begun t) /\ qi_at y = p0 /\ nn <= len (qi_text y) /\ (ff = true -> nn = len (qi_text y))).
    { intros nn ff H. assert (Ne : s_in s <> []).
      { intros Z. destruct H as [(_ & _ & L)|(_ & _ & _ & L)].
        - rewrite Z in Lz. cbn in Lz. lia.
        - rewrite Ii, Ip in L. unfold spos in L. rewrite Z in L. cbn in L. lia. }
      destruct (Next Op Ne) as (y & rest & bb & _ & Iy & Ay & Eb). exists y. split; [exact Iy|]. split; [exact Ay|].
      destruct (St y Iy) as (cl0 & _ & R0). pose proof (R0 (concat (map qi_text rest))) as R1. rewrite <- Eb in R1.
      destruct H as [(-> & -> & L)|(-> & -> & _)]; [|split; [lia|discriminate]].
      assert (Cons : len (qi_text y) = z - a0 -> z - p0 <= len (qi_text y) /\ (took x = true -> z - p0 = len (qi_text y))) by (intros; split; intros; lia).
      inversion Rd as [|q r c0 m0 z0 Rq _|st a1 m0 z0 r Rf Hr|z0 r P|z0 a1 B|q z0 Hd|q r c0 m0 z0 Rq _|q z0]; subst.
      - apply Cons. destruct (req_one_cut _ _ _ _ _ _ _ _ _ R1 (req_more _ _ _ _ _ bb Rq)) as (Ec & _).
        apply (f_equal (@List.length _)) in Eb, Ec. repeat rewrite length_app in Eb. repeat rewrite length_app in Ec. rewrite length_skipn in Ec. lia.
      - destruct Hr as [(Er & _)|(P & _)].
        + exfalso. first [apply skipn_same in Er; [lia|exact Lz]|symmetry in Er; apply skipn_same in Er; [lia|exact Lz]].
        + split; [|discriminate]. pose proof (passed_end strict _ _ _ _ _ eq_refl R1 (passed_more _ _ bb (passed_by_passed _ _ _ P))) as Ec.
          apply (f_equal (@List.length _)) in Eb, Ec. repeat rewrite length_app in Eb. repeat rewrite length_app in Ec. rewrite length_skipn in Ec. lia.
      - exfalso. match goal with Hs : skipn _ _ = _ |- _ => apply skipn_same in Hs; [lia|exact Lz] | Hs : _ = skipn _ _ |- _ => symmetry in Hs; apply skipn_same in Hs; [lia|exact Lz] end.
      - apply Cons. destruct (req_one_cut _ _ _ _ _ _ _ _ _ R1 (req_more _ _ _ _ _ bb Rq)) as (Ec & _).
        apply (f_equal (@List.length _)) in Eb, Ec. repeat rewrite length_app in Eb. repeat rewrite length_app in Ec. rewrite length_skipn in Ec. lia. }
    destruct w0.
    + apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [exact (IH _ _ _ (in_removelast _ _ I))|].
      (* standing within a request: the server is not reading, so it takes a request *)
      destruct (Nat.lt_ge_cases p0 z) as [L|L]; [exact (New _ _ (or_introl (conj eq_refl (conj eq_refl L))))|].
      assert (Ez : z = a0) by (rewrite Ip in L; lia). subst z. rewrite Nat.sub_diag in Rd. cbn [skipn] in Rd.
      specialize (Am eq_refl). assert (Hz : a0 - p0 = 0) by lia. rewrite Hz.
      inversion Rd as [|q r c0 m0 z0 Rq _|st a1 m0 z0 r Rf Hr|z0 r P|z0 a1 B|q z0 Hd|q r c0 m0 z0 Rq _|q z0]; subst.
      * exfalso. exact (req_self _ _ _ _ Rq).
      * assert (Ne : s_in s <> []) by (destruct Rf as (u & y0 & e0 & Eu & (Nu & _) & _); intros Z; rewrite Z in Eu; symmetry in Eu; apply app_eq_nil in Eu as [? _]; contradiction).
        destruct (Next Op Ne) as (y & rest & bb & _ & Iy & Ay & _). exists y. split; [exact Iy|]. split; [exact Ay|]. split; [lia|discriminate].
      * exfalso. exact (Am (eq_sym H)).
      * exfalso. exact (req_self _ _ _ _ Rq).
    + destruct (p0 <? z) eqn:L; [apply Nat.ltb_lt in L|].
      * apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [exact (IH _ _ _ I)|]. exact (New _ _ (or_introl (conj eq_refl (conj eq_refl L)))).
      * destruct (refused x && (p0 <? i0)) eqn:R; cbn [bk_got] in I; [|exact (IH _ _ _ I)].
        apply andb_true_iff in R as [R1 R2]. apply Nat.ltb_lt in R2.
        apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [exact (IH _ _ _ I)|]. exact (New _ _ (or_intror (conj eq_refl (conj eq_refl (conj R1 R2))))).
  - (* XsHead *) apply in_app_or in I as [I|[[= <- <- <-]|[]]]; [exact (IH _ _ _ I)|]. destruct O as ((_ & Mr & Hq) & _). cbn [xfacts] in F.
    destruct (Next (or_introl Mr)) as (y & rest & bb & _ & Iy & Ay & _).
    { destruct Hq as (x1 & Hh & _). destruct (head_cut _ _ _ _ _ Hh) as (u & Eu & Nu & _). intros Z. rewrite Z in Eu. symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
    exists y. split; [exact Iy|]. split; [exact Ay|]. split; [lia|discriminate].
Qed.
