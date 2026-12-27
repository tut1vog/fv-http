(** * IV701 to IV710: what nginx has read of a request that is not complete

    [NgxLife.scan] is where [b->pos] stands in the octets that the caller
    has read: behind the last octet that a parser or the body filter took.
    What is in the buffer behind it has arrived and has not been read.

    - [line_scan], [head_scan]: the parsers of nginx never go past the first
      empty line: as long as the header section is not at its end, no
      [LF CR LF] lies before the position;
    - [partial_in] (IV704, IV705): on octets that begin with a text [u] of
      one request, a caller that has not refused stands inside [u] or at its
      end, whatever follows [u] in the buffer.  In the header section this
      is the above; in a body by length the run is taken to its end, which
      is where [u] ends ([LifeHS.ngx_first_text]);
    - [carried] (IV706 to IV708): a kept object hands to the next one the
      octets behind its own request, neither more nor fewer;
    - [ngx_ip] (IV703, IV707): the reading in progress, from the state of
      [NgxJoint]; [ngx_ip_in] (IV709): it is in the text of the third
      request, and begins where that text begins.

    [Counted]: the body, if the caller is in one, is read by its length, and
    that length is below the bound of [NgxHF.Short].  No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser HFOctets.
From NginxFV Require SpecProcessLine SpecBodyEnd.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF.
From IVLife Require Import LifeHS NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxJoint HapToNgx HeadEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

(** ** The octets taken *)
Definition cut (a : Z) (w : list Z) : list Z := firstn (Z.to_nat a) w.
Lemma cut_more a b w : 0 <= a <= b -> cut b w = cut a w ++ firstn (Z.to_nat (b - a)) (skipn (Z.to_nat a) w).
Proof. intros H. unfold cut. replace (Z.to_nat b) with (Z.to_nat a + Z.to_nat (b - a))%nat by lia. apply CL.firstn_plus. Qed.
Lemma cut_app a w z : 0 <= a <= PL.blen w -> cut a (w ++ z) = cut a w.
Proof. intros H. unfold cut, PL.blen in *. rewrite firstn_app. replace (Z.to_nat a - length w)%nat with 0%nat by lia. rewrite firstn_O. apply app_nil_r. Qed.
Lemma cut_len a w : 0 <= a <= PL.blen w -> Z.of_nat (length (cut a w)) = a.
Proof. intros H. unfold cut, PL.blen in *. rewrite length_firstn. lia. Qed.

(** ** No empty line behind the position *)
Definition eol : list Z := [10; 13; 10].
Definition Open (p : list Z) : Prop := forall x y, p <> x ++ eol ++ y.
Definition E1 (p : list Z) : Prop := exists x, p = x ++ [10].
Definition E2 (p : list Z) : Prop := exists x, p = x ++ [10; 13].
Lemma snoc_inj (a b : list Z) x y : a ++ [x] = b ++ [y] -> a = b /\ x = y. Proof. apply app_inj_tail. Qed.
Lemma e1_snoc p c : E1 (p ++ [c]) <-> c = 10.
Proof. split; [intros (x & E); apply snoc_inj in E; apply E|intros ->; exists p; reflexivity]. Qed.
Lemma e2_snoc p c : E2 (p ++ [c]) <-> E1 p /\ c = 13.
Proof.
  split.
  - intros (x & E). change [10; 13] with ([10] ++ [13]) in E. rewrite app_assoc in E. apply snoc_inj in E as (-> & ->). split; [exists x; reflexivity|reflexivity].
  - intros ((x & ->) & ->). exists x. rewrite <- app_assoc. reflexivity.
Qed.
Lemma open_snoc p c : Open p -> ~ (E2 p /\ c = 10) -> Open (p ++ [c]).
Proof.
  intros O N x y E. destruct (exists_last (l := eol ++ y) ltac:(destruct y; discriminate)) as (l & b & El). rewrite El, app_assoc in E. apply snoc_inj in E as (E & Ec).
  destruct y as [|b0 y] using rev_ind.
  - rewrite app_nil_r in El. change eol with ([10; 13] ++ [10]) in El. apply snoc_inj in El as (<- & <-). apply N. split; [exists x; exact E|exact Ec].
  - rewrite app_assoc in El. apply snoc_inj in El as (<- & <-). exact (O x y E).
Qed.
Lemma open_short p x y z : Open p -> p ++ z = x ++ eol ++ y -> (length p < length x + 3)%nat.
Proof.
  intros O E. destruct (Nat.lt_ge_cases (length p) (length x + 3)) as [L|L]; [exact L|]. exfalso.
  apply (f_equal (firstn (length p))) in E. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r, app_assoc, firstn_app in E.
  rewrite (firstn_all2 (n := length p) (x ++ eol)) in E by (rewrite length_app; cbn [length eol]; lia). rewrite <- app_assoc in E. exact (O _ _ E).
Qed.

(** ** The request line *)
Lemma line_step bs k s c : RL.s_q s <> RL.QStart ->
  match RL.step bs k s c with RL.RCont s' => c <> 10 /\ RL.s_q s' <> RL.QStart | RL.RDone _ => c = 10 | RL.RErr _ _ => True end.
Proof.
  intros N. destruct (Z.eq_dec c 10) as [->|C].
  - unfold RL.step. destruct (RL.s_q s); try contradiction; cbn; unfold RL.host_start, RL.host, RL.host_end, RL.port, RL.port_start, RL.after_host, RL.uri_end; cbn;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; auto; try exact I.
  - destruct (RL.step bs k s c) as [s'|s'|rc s'] eqn:S; [split; [exact C|]| |exact I].
    + intros Q. unfold RL.step in S. destruct (RL.s_q s) eqn:Qs; try contradiction; unfold RL.host_start, RL.host, RL.host_end, RL.port, RL.port_start, RL.after_host, RL.uri_end in S;
        repeat match type of S with context [if ?b then _ else _] => destruct b | context [match ?o with Some _ => _ | None => _ end] => destruct o end; try discriminate S; injection S as <-; cbn in Q; congruence.
    + exfalso. unfold RL.step in S. destruct (RL.s_q s) eqn:Qs; try contradiction; unfold RL.host_start, RL.host, RL.host_end, RL.port, RL.port_start, RL.after_host, RL.uri_end in S;
        repeat match type of S with context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E | context [match ?o with Some _ => _ | None => _ end] => destruct o end; try discriminate S; apply C; now apply Z.eqb_eq.
Qed.
Lemma line_run bs l : forall k s, RL.s_q s <> RL.QStart ->
  match RL.run bs k l s with RL.OAgain _ s' => ~ In 10 l /\ RL.s_q s' <> RL.QStart | RL.ODone k' _ => exists a b, l = a ++ 10 :: b /\ ~ In 10 a /\ k' = k + Z.of_nat (length a) | RL.OErr _ _ => True end.
Proof.
  induction l as [|c l IH]; intros k s N; cbn [RL.run]; [split; [intros []|exact N]|]. pose proof (line_step bs k s c N) as S. destruct (RL.step bs k s c) as [s'|s'|rc s'].
  - destruct S as (C & N'). specialize (IH (k + 1) s' N'). destruct (RL.run _ _ _ _) as [k' s2|k' s2|rc s2]; [|destruct IH as (a & b & -> & Na & ->)|exact I].
    + split; [intros [E|E]; [congruence|exact (proj1 IH E)]|exact (proj2 IH)].
    + exists (c :: a), b. split; [reflexivity|]. split; [intros [E|E]; [congruence|exact (Na E)]|cbn [length]; lia].
  - subst c. exists [], l. split; [reflexivity|]. split; [intros []|cbn [length]; lia].
  - exact I.
Qed.
Lemma line_new bs c l k x : c <> 13 -> c <> 10 ->
  match RL.run bs k (c :: l) (PL.fresh_rs x) with RL.OAgain _ s' => ~ In 10 (c :: l) /\ RL.s_q s' <> RL.QStart | RL.ODone k' _ => exists a b, c :: l = a ++ 10 :: b /\ ~ In 10 a /\ k' = k + Z.of_nat (length a) | RL.OErr _ _ => True end.
Proof.
  intros N1 N2. apply Z.eqb_neq in N1 as N1'. apply Z.eqb_neq in N2 as N2'. cbn [RL.run]. unfold RL.step at 1. change (RL.s_q (PL.fresh_rs x)) with RL.QStart. cbv iota zeta. rewrite N1', N2'. cbn [orb].
  destruct (negb (RL.is_mchar c)); [exact I|]. match goal with |- match RL.run _ _ _ ?s with _ => _ end => pose proof (line_run bs l (k + 1) s ltac:(discriminate)) as IH; destruct (RL.run bs (k + 1) l s) as [k' s2|k' s2|rc s2] end; [| |exact I].
  - split; [intros [E|E]; [congruence|exact (proj1 IH E)]|exact (proj2 IH)].
  - destruct IH as (a & b & -> & Na & ->). exists (c :: a), b. split; [reflexivity|]. split; [intros [E|E]; [congruence|exact (Na E)]|cbn [length]; lia].
Qed.

(** ** The header *)
Definition Along (p : list Z) (q : HD.pst) : Prop := Open p /\ (E1 p <-> q = HD.SStart) /\ (E2 p <-> q = HD.SHAlmost).
Lemma head_step b k c m p : Along p (HD.st m) ->
  match HD.step false false b k c m with
  | HD.RCont m' => Along (p ++ [c]) (HD.st m')
  | HD.RDone _ => c = 10 /\ Along (p ++ [c]) HD.SStart
  | HD.RHDone _ => c = 10
  | HD.RInval _ => True
  end.
Proof.
  intros (O & A1 & A2).
  assert (G : forall q, (c = 10 <-> q = HD.SStart) -> (HD.st m = HD.SStart /\ c = 13 <-> q = HD.SHAlmost) -> (HD.st m = HD.SHAlmost -> c <> 10) -> Along (p ++ [c]) q).
  { intros q G1 G2 G3. split; [apply open_snoc; [exact O|]; intros (X & Y); apply A2 in X; exact (G3 X Y)|]. rewrite e1_snoc, e2_snoc, A1. auto. }
  destruct (Z.eq_dec c 10) as [->|N]; [|destruct (Z.eq_dec c 13) as [->|N3]].
  - destruct m as [q h i l iv x1 x2 x3 x4]. unfold HD.step. cbn [HD.st] in *. destruct q; cbn; auto; try (split; [reflexivity|]); try (apply G; intuition discriminate || congruence).
  - destruct m as [q h i l iv x1 x2 x3 x4]. unfold HD.step. cbn [HD.st] in *. destruct q; cbn; auto; try (apply G; intuition discriminate || congruence).
  - apply Z.eqb_neq in N as N'. apply Z.eqb_neq in N3 as N3'. destruct m as [q h i l iv x1 x2 x3 x4]. unfold HD.step. cbn [HD.st] in *.
    destruct q; rewrite ?N', ?N3', ?andb_false_r; cbv zeta;
      repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; auto; try (apply G; intuition discriminate || congruence).
Qed.
Lemma head_run b l : forall k m p, Along p (HD.st m) ->
  match HD.run false false b k l m with
  | HD.OAgain m' => Along (p ++ l) (HD.st m')
  | HD.ODone k' _ => exists l1 l2, l = l1 ++ 10 :: l2 /\ k' = k + Z.of_nat (length l1) /\ Along (p ++ l1 ++ [10]) HD.SStart
  | HD.OHDone k' _ => exists l1 l2, l = l1 ++ 10 :: l2 /\ k' = k + Z.of_nat (length l1) /\ Open (p ++ l1)
  | HD.OInval _ => True
  end.
Proof.
  induction l as [|c l IH]; intros k m p A; cbn [HD.run]; [rewrite app_nil_r; exact A|]. pose proof (head_step b k c m p A) as S. destruct (HD.step _ _ _ _ _ _) as [m'|m'|m'|m'].
  - specialize (IH (k + 1) m' _ S). destruct (HD.run _ _ _ _ _ _) as [m2|k' m2|k' m2|m2]; [rewrite <- app_assoc in IH; exact IH| | |exact I];
      destruct IH as (l1 & l2 & -> & -> & R); exists (c :: l1), l2; (split; [reflexivity|]; split; [cbn [length]; lia|]); rewrite <- app_assoc in R; exact R.
  - destruct S as (-> & S). exists [], l. split; [reflexivity|]. split; [cbn [length]; lia|exact S].
  - subst c. exists [], l. split; [reflexivity|]. split; [cbn [length]; lia|]. rewrite app_nil_r. apply A.
  - exact I.
Qed.

(** ** The caller *)
Section Scan.
  (** The first octet of the request; it is not that of an empty line, which
      the parser would skip. *)
  Definition Firm (w : list Z) : Prop := match w with a :: _ => a <> 13 /\ a <> 10 | [] => True end.
  Lemma line_whole c : CL.Inv 0 c -> Firm (CL.c_w c) -> CL.c_d c + CL.c_p0 c = 0 \/ CL.c_w c = [].
  Proof.
    intros (D & R & O0 & y & B) F. destruct R as (R1 & R2 & _). destruct (CL.c_w c) as [|a w] eqn:Ew; [right; reflexivity|left]. destruct (Z.eq_dec (CL.c_d c + CL.c_p0 c) 0) as [E|N]; [exact E|exfalso].
    unfold PL.seg in B. cbn [Z.to_nat skipn] in B. destruct (Z.to_nat (CL.c_d c + CL.c_p0 c - 0)) as [|n] eqn:En; [lia|]. cbn [firstn] in B. destruct F as (F1 & F2).
    pose proof (line_new (a :: w) a (firstn n w) 0 (RL.s_rs RL.fresh) F1 F2) as X. change (PL.fresh_rs (RL.s_rs RL.fresh)) with RL.fresh in X. rewrite B in X. apply (proj2 X). reflexivity.
  Qed.
  (** As long as the line is not at its end there is no line feed before the
      position; the line ends at the first one. *)
  Lemma line_scan c : CL.Inv 0 c -> Firm (CL.c_w c) ->
    ~ In 10 (cut (CL.c_d c + CL.c_pos c) (CL.c_w c)) /\
    forall k, RL.r_rc (line_call c) = RL.NGX_OK -> RL.r_pos (line_call c) = Some k -> exists a b, CL.c_w c = a ++ 10 :: b /\ ~ In 10 a /\ CL.c_d c + k = Z.of_nat (length a) + 1.
  Proof.
    intros Iv F. destruct (line_whole c Iv F) as [Z0|W0].
    - pose proof Iv as (D & R & _). pose proof R as (R1 & R2 & _ & R4). assert (Ed : CL.c_d c = 0) by lia. assert (Ep : CL.c_p0 c = 0) by lia. unfold CL.cbuf in *. rewrite Ed, Ep in *. cbn [Z.to_nat skipn] in *. split.
      + unfold cut. rewrite Z.add_0_l. unfold PL.seg in R4. cbn [Z.to_nat skipn] in R4. rewrite Z.sub_0_r in R4. destruct (CL.c_w c) as [|a w]; [rewrite firstn_nil; intros []|]. destruct (Z.to_nat (CL.c_pos c)) as [|n]; [intros []|]. cbn [firstn] in *.
        destruct F as (F1 & F2). pose proof (line_new (a :: w) a (firstn n w) 0 (CL.c_x c) F1 F2) as X. rewrite R4 in X. exact (proj1 X).
      + intros k Rc Rp. unfold line_call in *. rewrite (CL.line_buffer 0 c Iv) in Rc, Rp. unfold CL.cbuf in *. rewrite Ed, Ep in *. cbn [Z.to_nat skipn] in *. unfold RL.parse in *. cbn [Z.to_nat skipn] in *.
        clear R R4 Iv. destruct (CL.c_w c) as [|a w]; [discriminate Rc|]. destruct F as (F1 & F2). pose proof (line_new (a :: w) a w 0 (CL.c_x c) F1 F2) as X. destruct (RL.run _ _ _ _) as [k' s'|k' s'|rc s'].
        * discriminate Rc.
        * destruct X as (x & y & E & N & ->). cbn [RL.finish RL.r_pos] in Rp. injection Rp as <-. exists x, y. split; [exact E|]. split; [exact N|]. lia.
        * discriminate Rp.
    - split; [rewrite W0; unfold cut; rewrite firstn_nil; intros []|]. intros k Rc _. exfalso. unfold line_call, RL.parse, CL.cbuf in Rc. rewrite W0, !skipn_nil in Rc. discriminate Rc.
  Qed.

  Lemma cut_buf d pos n w : 0 <= d -> 0 <= pos -> 0 <= n -> cut (d + pos + n) w = cut (d + pos) w ++ firstn (Z.to_nat n) (skipn (Z.to_nat pos) (skipn (Z.to_nat d) w)).
  Proof. intros D P N. rewrite (cut_more (d + pos) (d + pos + n)) by lia. rewrite skipn_plus by lia. do 2 f_equal. lia. Qed.
  Lemma at_front l1 (b : Z) l2 : firstn (Z.to_nat (Z.of_nat (length l1) + 1)) (l1 ++ b :: l2) = l1 ++ [b].
  Proof. replace (Z.to_nat (Z.of_nat (length l1) + 1)) with (length l1 + 1)%nat by lia. rewrite firstn_app, firstn_all2 by lia. replace (length l1 + 1 - length l1)%nat with 1%nat by lia. reflexivity. Qed.
  Definition AlongH (h : HSC.hcfg) : Prop := Along (cut (HSC.h_d h + HSC.h_pos h) (HSC.h_w h)) (HD.st (HSC.h_m h)).
  Lemma head_scan_step h h' : HI h -> AlongH h -> HSC.HStep h h' -> AlongH h'.
  Proof.
    intros (D & P0 & P1 & _) A X. unfold AlongH in *. destruct X as [c1 more|c1 m1 G|c1 Pf Q0|c1 e Pf Q0 Ha|c1 k1 m1 G Fl]; cbn [HSC.h_d HSC.h_pos HSC.h_w HSC.h_m] in *.
    - unfold HSC.hbuf in P1. rewrite blen_skip in P1 by exact D. rewrite cut_app by lia. exact A.
    - pose proof (head_run (HSC.hbuf c1) (skipn (Z.to_nat (HSC.h_pos c1)) (HSC.hbuf c1)) (HSC.h_pos c1) _ _ A) as R. unfold HD.parse in G. rewrite G in R.
      replace (HSC.h_d c1 + HSC.blen (HSC.hbuf c1)) with (HSC.h_d c1 + HSC.h_pos c1 + (PL.blen (HSC.hbuf c1) - HSC.h_pos c1)) by (change HSC.blen with PL.blen; lia).
      rewrite cut_buf by lia. fold (HSC.hbuf c1). rewrite firstn_all2; [exact R|]. unfold PL.blen in *. rewrite length_skipn. lia.
    - rewrite Z.add_0_r. exact A.
    - replace (HSC.h_d c1 + e + (HSC.h_pos c1 - e)) with (HSC.h_d c1 + HSC.h_pos c1) by lia. exact A.
    - pose proof (head_run (HSC.hbuf c1) (skipn (Z.to_nat (HSC.h_pos c1)) (HSC.hbuf c1)) (HSC.h_pos c1) _ _ A) as R. unfold HD.parse in G. rewrite G in R. destruct R as (l1 & l2 & El & -> & R).
      replace (HSC.h_d c1 + (HSC.h_pos c1 + Z.of_nat (length l1) + 1)) with (HSC.h_d c1 + HSC.h_pos c1 + (Z.of_nat (length l1) + 1)) by lia.
      rewrite cut_buf by lia. fold (HSC.hbuf c1). rewrite El, at_front. exact R.
  Qed.
  Lemma head_scan c k ver h : Line c k ver -> Firm (CL.c_w c) -> HSC.HStar (head_of c k) h -> AlongH h.
  Proof.
    intros L F St. pose proof L as (Sl & Rc & Rp & _). assert (Iv : CL.Inv 0 c) by (destruct Sl as (w1 & Sl); exact (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold PL.blen; lia)) Sl)).
    assert (A0 : AlongH (head_of c k)).
    { destruct (proj2 (line_scan c Iv F) k Rc Rp) as (a & b & Ew & Na & Ek). unfold AlongH, head_of. cbn [HSC.h_d HSC.h_pos HSC.h_w HSC.h_m]. rewrite Ek, Ew. unfold cut. rewrite at_front.
      assert (Ne : ~ E1 a) by (intros (x & ->); apply Na, in_or_app; right; left; reflexivity).
      assert (Ne2 : ~ E2 a) by (intros (x & ->); apply Na, in_or_app; right; left; reflexivity).
      split; [apply open_snoc; [intros x y ->; apply Na, in_or_app; right; left; reflexivity|intros (X & _); exact (Ne2 X)]|]. rewrite e1_snoc, e2_snoc. change (HD.st HD.fresh) with HD.SStart. split; [tauto|]. split; [tauto|discriminate]. }
    assert (G : forall h1 h2, HSC.HStar h1 h2 -> HSC.HStar (head_of c k) h1 -> AlongH h1 -> AlongH h2).
    { induction 1 as [h1|h1 h2 h3 X _ IH]; intros S1 A1; [exact A1|]. apply IH; [exact (HSC.hstar_trans _ _ _ S1 (HSC.hstar_one _ _ X))|].
      exact (head_scan_step _ _ (proj1 (proj2 (proj2 (proj2 (proj2 (loop_stream c k ver h1 L S1)))))) A1 X). }
    exact (G _ _ St (HSC.HS0 _) A0).
  Qed.
  (** The end of the header section: one octet behind the last place that is
      before every empty line. *)
  Lemma head_end h k m : HI h -> AlongH h -> head_call h = HD.OHDone k m -> exists p, cut (HSC.h_d h + (k + 1)) (HSC.h_w h) = p ++ [10] /\ Open p.
  Proof.
    intros (D & P0 & P1 & _) A G. pose proof (head_run (HSC.hbuf h) (skipn (Z.to_nat (HSC.h_pos h)) (HSC.hbuf h)) (HSC.h_pos h) _ _ A) as R. unfold head_call, HD.parse in G. rewrite G in R. destruct R as (l1 & l2 & El & -> & R).
    replace (HSC.h_d h + (HSC.h_pos h + Z.of_nat (length l1) + 1)) with (HSC.h_d h + HSC.h_pos h + (Z.of_nat (length l1) + 1)) by lia.
    rewrite cut_buf by lia. fold (HSC.hbuf h). rewrite El, at_front. eexists. split; [rewrite app_assoc; reflexivity|exact R].
  Qed.
End Scan.

(** ** IV704, IV705: inside the text *)
Section In.
Variables (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR) (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Local Abbreviation Run := (CallerRun Q.conf_default V Call Disp PCall KR).

(** The domain of a body: by its length, which is not within ten octets of
    2^63 behind the start of the request. *)
Definition Counted (s : cst) : Prop :=
  match c_ph s with PChunk _ => False | PLen c => BSC.l_d c + BSC.l_p c + BSC.l_rest c <= SpecChunked.MAXOFF - 9 | _ => True end.
(** The header section is not at its end. *)
Definition in_head (s : cst) : Prop := match c_ph s with PLine _ | PHost _ _ | PHead _ => True | _ => False end.

Lemma text_z u q cl : ReqOctets strict u q cl -> exists x y, enc u = x ++ eol ++ y /\ forall z, Firm (enc u ++ z).
Proof.
  intros U. destruct (octets_end u q cl U) as (a & r & X & Y & E & N1 & N2 & E'). exists (enc X), (enc Y). split.
  - rewrite E'. unfold ReqLineStep.zs. rewrite !map_app. reflexivity.
  - intros z. rewrite E. cbn. split; intros Q; [apply N1|apply N2]; destruct a; try discriminate Q; reflexivity.
Qed.
Lemma firm_front a z : Firm (a ++ z) -> Firm a. Proof. destruct a; [intros _; exact I|exact (fun H => H)]. Qed.
Lemma cut_open a w z x y : 0 <= a <= PL.blen w -> w ++ z = x ++ eol ++ y -> Open (cut a w) -> a < Z.of_nat (length x) + 3.
Proof.
  intros A E O. pose proof (cut_len a w A) as L. assert (E' : cut a w ++ (skipn (Z.to_nat a) w ++ z) = x ++ eol ++ y) by (unfold cut; rewrite app_assoc, firstn_skipn; exact E).
  pose proof (open_short _ _ _ _ O E'). lia.
Qed.

(** At its end the request ends where the text does. *)
Lemma whole_in u q cl y s W pos out : ReqOctets strict u q cl -> NgxHF.Short (u ++ y) -> Run (enc (u ++ y)) s -> c_ph s = PEnd (EAcc W pos out) -> Z.of_nat (length u) = pos /\ pos <= PL.blen W.
Proof.
  intros U Sh Rn E. assert (Ex : u ++ y = xs [u; y]) by (cbn; rewrite app_nil_r; reflexivity). rewrite Ex in Sh, Rn.
  destruct (ngx_first_text on V Call Disp PCall KR u q cl [y] s W pos out CS U Sh Rn E) as (L & _).
  destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn E) as (hd & bd & lat & z & EW & _ & _ & Pp & Lp & _).
  split; [lia|]. rewrite EW, app_assoc, blen_app, Lp. pose proof (blen_pos lat). lia.
Qed.
Lemma rest_pos h kh n q0 c : BSC.LStarB (BSC.LC (HSC.h_w h) (HSC.h_d h) (kh + 1) n q0) c -> 0 <= n -> 0 <= BSC.l_rest c.
Proof.
  intros Sb Cl. remember (BSC.LC _ _ _ _ _) as c0 eqn:E. assert (R : 0 <= BSC.l_rest c0) by (rewrite E; exact Cl). clear E Cl.
  induction Sb as [c|c c1 c2 X _ IH]; [exact R|]. apply IH. destruct X; cbn [BSC.l_rest]; lia.
Qed.
(** A body by length can be taken to its end, whatever comes. *)
Lemma body_out c q ls tr more : LI c -> 0 <= BSC.l_rest c -> BSC.l_d c + BSC.l_p c + BSC.l_rest c <= PL.blen (BSC.l_w c ++ more) ->
  exists out, CStar Q.conf_default V Call Disp PCall KR (St (PLen c) q ls tr) (St (PEnd (EAcc (BSC.l_w c ++ more) (BSC.l_d c + BSC.l_p c + BSC.l_rest c) out)) q ls tr).
Proof.
  intros (D & P0) R B. set (c1 := BSC.LC (BSC.l_w c ++ more) (BSC.l_d c) (BSC.l_p c) (BSC.l_rest c) (BSC.l_out c)).
  assert (Lb : BSC.blen (BSC.lbuf c1) = PL.blen (BSC.l_w c ++ more) - BSC.l_d c). { unfold BSC.lbuf, c1. cbn [BSC.l_w BSC.l_d]. rewrite blen_app in *. pose proof (blen_pos more). change BSC.blen with PL.blen. rewrite blen_skip; rewrite blen_app; lia. }
  assert (S1 : CStar Q.conf_default V Call Disp PCall KR (St (PLen c) q ls tr) (St (PLen c1) q ls tr)) by (apply cstar_one, SLen, BSC.LRead).
  destruct (Z.eq_dec (BSC.l_rest c) 0) as [Z0|N].
  - eexists. eapply cstar_trans; [exact S1|]. rewrite Z0, Z.add_0_r. exact (cstar_one _ _ _ _ _ _ _ _ (SLenEnd _ _ _ _ _ _ c1 q ls tr Z0)).
  - eexists. eapply cstar_trans; [exact S1|]. eapply CS1; [apply SLen; apply (BSC.LTake c1 (BSC.l_rest c)); [cbn; lia|rewrite Lb; cbn; lia]|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out c1].
    match goal with |- CStar _ _ _ _ _ _ (St (PLen ?k) _ _ _) _ => pose proof (SLenEnd Q.conf_default V Call Disp PCall KR k q ls tr ltac:(cbn; lia)) as X end.
    cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out] in X. rewrite Z.add_assoc in X. exact (cstar_one _ _ _ _ _ _ _ _ X).
Qed.
Lemma pad_enc n : enc (repeat x00 n) = repeat 0 n. Proof. unfold ReqLineStep.zs. rewrite map_repeat. reflexivity. Qed.

Theorem partial_in u q cl y s a : ReqOctets strict u q cl -> NgxHF.Short (u ++ y) -> Run (enc (u ++ y)) s -> Counted s -> scan s = Some a ->
  0 <= a <= Z.of_nat (length u) /\ a <= PL.blen (got (c_ph s)) /\ (in_head s -> a < Z.of_nat (length u)).
Proof.
  intros U Sh Rn Ct Sc. pose proof Rn as (w1 & q0 & F & Sr & z & Ez).
  pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ Sr (at_start _ _ _ _ _ _ w1 q0 F)) as I0.
  destruct (text_z u q cl U) as (x & r & Ex & Fi). unfold ReqLineStep.zs in Ez. rewrite map_app in Ez. fold (enc u) in Ez. fold (enc y) in Ez.
  assert (Fg : Firm (got (c_ph s))) by (apply (firm_front _ z); rewrite <- Ez; apply Fi).
  assert (Ez' : got (c_ph s) ++ z = x ++ eol ++ (r ++ enc y)) by (rewrite <- Ez, Ex, <- !app_assoc; reflexivity).
  assert (Lx : Z.of_nat (length u) >= Z.of_nat (length x) + 3).
  { apply (f_equal (@length _)) in Ex. unfold ReqLineStep.zs in Ex. rewrite length_map, !length_app in Ex. cbn [length eol] in Ex. lia. }
  assert (B : is_end (c_ph s) = false -> 0 <= a <= PL.blen (got (c_ph s))) by (intros E; exact (scan_in Q.conf_default V Call Disp PCall KR s a I0 E Sc)).
  destruct s as [p q1 ls tr]. unfold scan, Counted, in_head, IVNgxCallerRun.At in *. cbn [c_ph c_rq c_ls c_tr got] in *.
  assert (H1 : Open (cut a (got p)) -> is_end p = false -> 0 <= a <= Z.of_nat (length u) /\ a <= PL.blen (got p) /\ a < Z.of_nat (length u)).
  { intros O E. specialize (B E). pose proof (cut_open _ _ _ _ _ B Ez' O). lia. }
  assert (H2 : (exists p0, cut a (got p) = p0 ++ [10] /\ Open p0) -> is_end p = false -> 0 <= a <= Z.of_nat (length u) /\ a <= PL.blen (got p)).
  { intros (p0 & E0 & O) E. specialize (B E). pose proof (cut_len a _ B) as L. rewrite E0, length_app in L. cbn [length] in L.
    assert (E' : p0 ++ ([10] ++ skipn (Z.to_nat a) (got p) ++ z) = x ++ eol ++ (r ++ enc y)).
    { rewrite <- Ez'. rewrite <- (firstn_skipn (Z.to_nat a) (got p)) at 2. fold (cut a (got p)). rewrite E0, <- !app_assoc. reflexivity. }
    pose proof (open_short _ _ _ _ O E'). lia. }
  destruct p as [c|c k|h|h k|h k|c|c|e]; cbn [got] in *.
  - injection Sc as <-. destruct I0 as (Sl & _). pose proof (proj1 (line_scan c (line_inv c Sl) Fg)) as N.
    destruct (H1 (fun x0 y0 E => N ltac:(rewrite E; apply in_or_app; right; left; reflexivity)) eq_refl). tauto.
  - injection Sc as <-. destruct I0 as (ver & q2 & (Sl & Rc & Rp & _) & _). destruct (proj2 (line_scan c (line_inv c Sl) Fg) k Rc Rp) as (a1 & b & Ew & Na & Ek).
    assert (O : Open (cut (CL.c_d c + k) (CL.c_w c))).
    { rewrite Ek, Ew. unfold cut. rewrite at_front. apply open_snoc; [intros x0 y0 ->; apply Na, in_or_app; right; left; reflexivity|intros ((x0 & ->) & _); apply Na, in_or_app; right; left; reflexivity]. }
    destruct (H1 O eq_refl). tauto.
  - injection Sc as <-. destruct I0 as (c & k & ver & Hg & _). pose proof Hg as [L _ _ Sh1 _ _ _].
    assert (Fc : Firm (CL.c_w c)). { destruct (loop_stream c k ver h L Sh1) as (_ & _ & _ & _ & _ & (m1 & E) & _). rewrite E in Fg. exact (firm_front _ _ Fg). }
    destruct (H1 (proj1 (head_scan c k ver h L Fc Sh1)) eq_refl). tauto.
  - injection Sc as <-. destruct I0 as (c & k1 & ver & m & Hg & Dl & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof Hg as [L _ _ Sh1 _ _ _].
    assert (Fc : Firm (CL.c_w c)). { destruct (loop_stream c k1 ver h L Sh1) as (_ & _ & _ & _ & _ & (m1 & E) & _). rewrite E in Fg. exact (firm_front _ _ Fg). }
    destruct (H2 (head_end h k m Hi (head_scan c k1 ver h L Fc Sh1) Dl) eq_refl). tauto.
  - injection Sc as <-. destruct I0 as ((c & k1 & ver & m & q3 & o & Hg & Dl & _) & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof Hg as [L _ _ Sh1 _ _ _].
    assert (Fc : Firm (CL.c_w c)). { destruct (loop_stream c k1 ver h L Sh1) as (_ & _ & _ & _ & _ & (m1 & E) & _). rewrite E in Fg. exact (firm_front _ _ Fg). }
    destruct (H2 (head_end h k m Hi (head_scan c k1 ver h L Fc Sh1) Dl) eq_refl). tauto.
  - injection Sc as <-. specialize (B eq_refl). destruct I0 as (h & kh & (q4 & r4 & Hd & _) & _ & Cl & Sb & _). destruct (headed_in _ _ _ _ _ _ _ _ _ Hd) as (Hi & Ek).
    pose proof (len_in _ _ _ _ _ Hi Ek Sb) as Li. pose proof (rest_pos _ _ _ _ _ Sb Cl) as R0. split; [|split; [apply B|intros []]].
    destruct (Z.le_gt_cases (PL.blen (BSC.l_w c)) (Z.of_nat (length u))) as [Le|Gt]; [lia|]. split; [lia|].
    destruct (cut_front _ _ _ _ _ eq_refl Ez ltac:(unfold ReqLineStep.zs; rewrite length_map; unfold PL.blen in Gt; lia)) as (g0 & Eg).
    assert (Eg' : exists g, BSC.l_w c = enc (u ++ g) /\ (length g <= length y)%nat).
    { exists (dec g0). rewrite Eg in Ez. rewrite <- app_assoc in Ez. apply app_inv_head in Ez. split.
      - rewrite Eg. unfold ReqLineStep.zs. rewrite map_app. fold (enc u). f_equal. pose proof (f_equal (firstn (length g0)) Ez) as X. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in X.
        rewrite <- X. unfold ReqLineStep.zs. rewrite firstn_map. fold (dec (enc (firstn (length g0) y))). fold (enc (firstn (length g0) y)). rewrite NgxHF.D.bs_zs. reflexivity.
      - unfold NgxHF.D.bs. rewrite length_map. apply (f_equal (@length _)) in Ez. unfold ReqLineStep.zs in Ez. rewrite length_map, length_app in Ez. lia. }
    destruct Eg' as (g & Ew & Lg). set (n := Z.to_nat (BSC.l_d c + BSC.l_p c + BSC.l_rest c - PL.blen (BSC.l_w c))).
    assert (Lw : PL.blen (BSC.l_w c) = Z.of_nat (length u + length g)) by (rewrite Ew; unfold PL.blen, ReqLineStep.zs; rewrite length_map, length_app; reflexivity).
    destruct (body_out c q1 ls tr (enc (repeat x00 n)) Li R0) as (out & Sx).
    { rewrite blen_app. unfold PL.blen at 2. unfold ReqLineStep.zs. rewrite length_map, repeat_length. lia. }
    assert (Rx : Run (enc (u ++ (g ++ repeat x00 n))) (St (PEnd (EAcc (BSC.l_w c ++ enc (repeat x00 n)) (BSC.l_d c + BSC.l_p c + BSC.l_rest c) out)) q1 ls tr)).
    { exists w1, q0. split; [exact F|]. split; [exact (cstar_trans _ _ _ _ _ _ _ _ _ Sr Sx)|]. exists []. cbn [c_ph got]. rewrite app_nil_r, Ew, app_assoc. unfold ReqLineStep.zs. rewrite (map_app _ (u ++ g)). reflexivity. }
    assert (Sh' : NgxHF.Short (u ++ (g ++ repeat x00 n))).
    { clear Rx Sx. unfold NgxHF.Short in *. rewrite !length_app, repeat_length. rewrite length_app in Sh. subst n. set (T := SpecChunked.MAXOFF - 9) in *. clearbody T. lia. }
    pose proof (whole_in u q cl (g ++ repeat x00 n) _ (BSC.l_w c ++ enc (repeat x00 n)) (BSC.l_d c + BSC.l_p c + BSC.l_rest c) out U Sh' Rx eq_refl) as (Eu & _). clear - Eu R0. lia.
  - destruct Ct.
  - destruct e as [| | | | | | |W pos out|]; try discriminate Sc. injection Sc as <-. destruct (whole_in u q cl y _ W pos out U Sh Rn eq_refl) as (<- & Lp). cbn [got]. split; [lia|]. split; [exact Lp|intros []].
Qed.

(** ** IV706 to IV708: from one request to the next *)
Lemma srel_scan K s t : srel K s t -> scan s = option_map (fun a => PL.blen K + a) (scan t).
Proof.
  intros [P _ _ _]. unfold scan. destruct (c_ph s) as [c|c k|h|h k|h k|c|c|e], (c_ph t) as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e']; cbn [prel] in P; try contradiction; cbn [option_map].
  1-7: destruct P as (j & P); f_equal; unfold Lrel, Hrel, al in P; intuition lia.
  subst e. destruct e'; reflexivity.
Qed.
Lemma counted_srel K s t : srel K s t -> Counted s -> match c_ph t with PEnd _ => True | _ => Counted t end.
Proof.
  intros [P _ _ _]. unfold Counted. destruct (c_ph s) as [c|c k|h|h k|h k|c|c|e], (c_ph t) as [c'|c' k'|h'|h' k'|h' k'|c'|c'|e']; cbn [prel] in P; try contradiction; try exact (fun _ => I).
  destruct P as (j & P). unfold al in P. pose proof (blen_pos K). intuition lia.
Qed.
Lemma in_head_srel K s t : srel K s t -> in_head s -> in_head t.
Proof. intros [P _ _ _]. unfold in_head. destruct (c_ph s), (c_ph t); cbn [prel] in P; tauto. Qed.
Lemma start_scan K r q : scan (start_in K r q) = Some (PL.blen K). Proof. reflexivity. Qed.

Section Run2.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Local Abbreviation LOk := (LifeOk Q.conf_default V Call Disp PCall KR).

(** What [ngx_http_set_keepalive] leaves for the next request is what was
    read behind the text of this one. *)
Theorem carried K r q l x q' u a cl rest W z : l_beg l = start_in K r q -> Q.Fresh q -> LOk l -> Handed BR l x -> InitRep (SH.hd_init (SE.kp_hand x)) q' ->
  ReqOctets strict u a cl -> NgxHF.Short (u ++ rest) -> got (c_ph (l_end l)) = K ++ W -> enc (u ++ rest) = W ++ z -> enc rest = SH.hd_next (SE.kp_hand x) ++ z.
Proof.
  intros Eb F [H1 (h & k & P) Bd Ac _] [Hb He Hs Hk] Ir U Sh Eg Ew. rewrite Eb in H1.
  destruct (request_here Q.conf_default V Call Disp PCall KR BR BRm BRi K r q (l_at l) x _ q' F H1 Hb He (kept_answer Q.conf_default V Call Disp PCall KR _ _ _ _ P Bd Ac) Hk Ir) as (t & W' & pos & out & St & Et & Eg' & Sk & Pp & _).
  rewrite <- Hs, Eg in Eg'. apply app_inv_head in Eg'. subst W'.
  assert (Rn : Run (enc (u ++ rest)) t) by (exists r, q; split; [exact F|]; split; [exact St|]; exists z; rewrite Et; exact Ew).
  destruct (whole_in u a cl rest t W pos out U Sh Rn Et) as (Lu & _). rewrite <- Lu, Nat2Z.id in Sk. rewrite <- Sk.
  pose proof (f_equal (skipn (length u)) Ew) as X. unfold PL.blen in Pp. rewrite skipn_app in X. replace (length u - length W)%nat with 0%nat in X by lia. cbn [skipn] in X. rewrite <- X.
  unfold ReqLineStep.zs. rewrite skipn_map, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** The third object, on the stream behind two texts. *)
Theorem third j l1 l2 o u1 a1 c1 u2 a2 c2 rest z : jrun Q.conf_default V Call Disp PCall KR IR BR K0 j -> j_lives j = [l1; l2] -> j_cur j = Some o -> o_left o = true ->
  ReqOctets strict u1 a1 c1 -> ReqOctets strict u2 a2 c2 -> NgxHF.Short (u1 ++ u2 ++ rest) -> enc (u1 ++ u2 ++ rest) = j_got j ++ z ->
  exists K r q d t, o_beg o = start_in K r q /\ Q.Fresh q /\ got (c_ph (o_req o)) = K ++ r ++ d /\ enc rest = (r ++ d) ++ z /\
    CStar Q.conf_default V Call Disp PCall KR (start r q) t /\ srel K (o_req o) t.
Proof.
  intros Rj El Eo Lo U1 U2 Sh Ew. pose proof (inv _ _ _ _ _ _ _ _ _ j Rj) as (Ch & Iv). rewrite Eo in Iv. rewrite El in *. destruct Iv as [Ro (d3 & G3 & T3) _ _ Op _]. specialize (Op Lo).
  apply (chain_snoc _ _ _ _ _ _ _ _ _ [l1] l2) in Ch. destruct Ch as (Ch & F2 & O2). apply (chain_snoc _ _ _ _ _ _ _ _ _ [] l1) in Ch. destruct Ch as (_ & F1 & O1).
  apply (follows_snoc _ _ _ [l1] l2) in Op. destruct Op as (x2 & Ha2 & B3 & Tb3). apply (follows_snoc _ _ _ [] l1) in F2. destruct F2 as (x1 & Ha1 & B2 & Tb2).
  inversion F1 as [s0 w1 B1 E0 E1 E2|? ? ? ? ? ? ? E]; [|match type of E with ?a ++ _ = _ => destruct a; discriminate E end].
  inversion B1 as [i q1 w' Ii Iq Ea Eb Ec|]; subst w'. inversion B2 as [|? q2 Iq2 Ea' Eb' Ec']. inversion B3 as [|? q3 Iq3 Ea3 Eb3 Ec3].
  assert (Fr : forall y qy, BR y -> InitRep (SH.hd_init (SE.kp_hand y)) qy -> Q.Fresh qy) by (intros y qy By Iy; apply init_fresh; rewrite <- (proj2 (proj2 (BRm y By))); exact Iy).
  pose proof O1 as [_ _ _ _ (d1 & G1 & Te1)]. pose proof O2 as [_ _ _ _ (d2 & G2 & Te2)].
  rewrite <- Eb in G1. cbn [start_in c_ph got CL.c_w] in G1. rewrite <- Eb' in G2. cbn [start_in c_ph got CL.c_w] in G2. rewrite <- Eb3 in G3. cbn [start_in c_ph got CL.c_w] in G3. rewrite <- app_assoc in G1, G2, G3.
  assert (S1 : j_got j = (w1 ++ d1) ++ d2 ++ d3).
  { apply (app_inv_head K0). rewrite T3, Tb3, Te2, Tb2, Te1, <- E2, <- !app_assoc. reflexivity. }
  rewrite S1, <- !app_assoc in Ew. rewrite (app_assoc w1) in Ew.
  pose proof (carried _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eb) (init_fresh _ ltac:(rewrite <- (IRm i Ii); exact Iq)) O1 Ha1 Iq2 U1 Sh G1 Ew) as X1.
  rewrite app_assoc in X1.
  assert (Sh2 : NgxHF.Short (u2 ++ rest)) by (unfold NgxHF.Short in *; rewrite length_app in Sh; rewrite Nat2Z.inj_add in Sh; pose proof (Nat2Z.is_nonneg (length u1)); eapply Z.le_trans; [|exact Sh]; apply Z.le_sub_le_add_r; rewrite Z.sub_diag; assumption || lia).
  pose proof (carried _ _ _ _ _ _ _ _ _ _ _ _ (eq_sym Eb') (Fr x1 q2 (ha_call _ _ _ Ha1) Iq2) O2 Ha2 Iq3 U2 Sh2 G2 X1) as X2. rewrite app_assoc in X2.
  pose proof (Fr x2 q3 (ha_call _ _ _ Ha2) Iq3) as F3. rewrite <- Eb3 in Ro.
  destruct (entry_refines _ _ _ _ _ _ _ _ _ _ F3 Ro) as (t & St & R). do 5 eexists. split; [reflexivity|]. split; [exact F3|]. split; [exact G3|]. split; [exact X2|]. split; [exact St|exact R].
Qed.

(** ** IV703, IV707, IV709: the reading in progress *)

(** How far the object at hand has come since it was created: [b->pos] now,
    less [b->pos] then. *)
Definition taken (o : obj) : nat := match scan (o_beg o), scan (o_req o) with Some a0, Some a1 => Z.to_nat (a1 - a0) | _, _ => 0%nat end.
(** What it has been given: the octets that the one before left, and those
    that it has received. *)
Definition given (o : obj) : nat := (length (got (c_ph (o_req o))) - match scan (o_beg o) with Some a0 => Z.to_nat a0 | None => 0 end)%nat.
(** [None]: there is no request object, or its request was read to the end
    and released to the handlers, or no octet was taken for it.  Octets that
    are in the buffer and were not taken do not count. *)
Definition ngx_ip (j : jst) : option (nat * nat) :=
  match j_cur j with
  | Some o => if o_left o then if (taken o =? 0)%nat then None else let b := (length (j_got j) - given o)%nat in Some (b, b + taken o)%nat else None
  | None => None
  end.
(** The domain: the request at hand was not refused or cut off, and its body
    is [Counted]. *)
Definition Going (j : jst) : Prop := forall o, j_cur j = Some o -> o_left o = true -> scan (o_req o) <> None /\ Counted (o_req o).

Theorem ngx_ip_in j l1 l2 u1 a1 c1 u2 a2 c2 us z : jrun Q.conf_default V Call Disp PCall KR IR BR K0 j -> j_lives j = [l1; l2] -> Going j ->
  ReqOctets strict u1 a1 c1 -> ReqOctets strict u2 a2 c2 -> Forall (fun u => exists a c, ReqOctets strict u a c) us -> NgxHF.Short (u1 ++ u2 ++ concat us) -> enc (u1 ++ u2 ++ concat us) = j_got j ++ z ->
  forall sp, ngx_ip j = Some sp -> exists u, nth_error us 0 = Some u /\
    fst sp = (length u1 + length u2)%nat /\ (fst sp < snd sp)%nat /\ (snd sp <= fst sp + length u)%nat /\ (snd sp <= length (j_got j))%nat /\
    (forall o, j_cur j = Some o -> in_head (o_req o) -> (snd sp < fst sp + length u)%nat).
Proof.
  intros Rj El Go U1 U2 Us Sh Ew sp Ei. unfold ngx_ip in Ei. destruct (j_cur j) as [o|] eqn:Eo; [|discriminate Ei]. destruct (o_left o) eqn:Lo; [|discriminate Ei]. destruct (Nat.eqb_spec (taken o) 0) as [|T0]; [discriminate Ei|].
  destruct (third j l1 l2 o u1 a1 c1 u2 a2 c2 _ z Rj El Eo Lo U1 U2 Sh Ew) as (K & r & q & d & t & Eb & F & G & Er & St & R). destruct (Go o Eo Lo) as (Sn & Ct).
  pose proof (srel_scan _ _ _ R) as Sc. destruct (scan t) as [a|] eqn:Ea; [|rewrite Sc in Sn; destruct (Sn eq_refl)]. cbn [option_map] in Sc.
  unfold taken in T0, Ei. rewrite Eb, start_scan, Sc in T0, Ei. replace (PL.blen K + a - PL.blen K) with a in * by lia.
  pose proof (srel_got _ _ _ R) as Gt. rewrite G in Gt. apply app_inv_head in Gt.
  assert (Gn : given o = length (r ++ d)) by (unfold given; rewrite Eb, start_scan, G, length_app; unfold PL.blen; lia).
  assert (Lj : (length (j_got j) = (length u1 + length u2) + given o)%nat).
  { apply (f_equal (@length _)) in Ew. apply (f_equal (@length _)) in Er. unfold ReqLineStep.zs in Ew, Er. rewrite length_map in Ew, Er. rewrite !length_app in Ew. rewrite length_app in Er. rewrite Gn. lia. }
  replace (length (j_got j) - given o)%nat with (length u1 + length u2)%nat in Ei by lia.
  assert (Rn : Run (enc (concat us)) t) by (exists r, q; split; [exact F|]; split; [exact St|]; exists z; rewrite <- Gt; exact Er).
  assert (Ct' : Counted t). { pose proof (counted_srel _ _ _ R Ct) as X. unfold Counted in *. destruct (c_ph t); exact X. }
  destruct Us as [|u us (a3 & c3 & U3) Us].
  - exfalso. cbn [concat] in *. symmetry in Er. apply app_eq_nil in Er as (E0 & _). rewrite E0 in Gt.
    pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ r q F)) as I0.
    destruct (is_end (c_ph t)) eqn:En.
    + unfold scan in Ea. destruct (c_ph t) as [| | | | | | |[| | | | | | |W pos out|]] eqn:Et; try discriminate Ea; try discriminate En. injection Ea as ->. cbn [got] in Gt.
      destruct (accept_parts _ _ _ _ _ _ _ _ _ _ _ Rn Et) as (hd & bd & lat & z' & EW & _ & _ & Pp & Lp & _). rewrite <- Gt in EW. symmetry in EW. rewrite app_assoc in EW. apply app_eq_nil in EW as (EW & _). rewrite EW in Lp. cbn in Lp. lia.
    + pose proof (scan_in Q.conf_default V Call Disp PCall KR t a I0 En Ea) as B. rewrite <- Gt in B. cbn in B. lia.
  - cbn [concat] in *. assert (Sh3 : NgxHF.Short (u ++ concat us)).
    { clear -Sh. unfold NgxHF.Short in *. rewrite !length_app in *. set (T := SpecChunked.MAXOFF - 9) in *. clearbody T. lia. }
    destruct (partial_in u a3 c3 (concat us) t a U3 Sh3 Rn Ct' Ea) as (A1 & A2 & A3). injection Ei as <-. cbn [fst snd]. exists u. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. split; [lia|]. split.
    + rewrite <- Gt in A2. unfold PL.blen in A2. rewrite <- Gn in A2. lia.
    + intros o' E' Ih. injection E' as <-. specialize (A3 (in_head_srel _ _ _ R Ih)). lia.
Qed.
(** A request that a handler has, and that is still read, was begun: the
    header section is not empty. *)
Theorem handed_begun j l1 l2 o u1 a1 c1 u2 a2 c2 rest z : jrun Q.conf_default V Call Disp PCall KR IR BR K0 j -> j_lives j = [l1; l2] -> Going j ->
  ReqOctets strict u1 a1 c1 -> ReqOctets strict u2 a2 c2 -> NgxHF.Short (u1 ++ u2 ++ rest) -> enc (u1 ++ u2 ++ rest) = j_got j ++ z ->
  j_cur j = Some o -> o_left o = true -> o_hand o = true -> ngx_ip j <> None.
Proof.
  intros Rj El Go U1 U2 Sh Ew Eo Lo Ho. destruct (third j l1 l2 o u1 a1 c1 u2 a2 c2 rest z Rj El Eo Lo U1 U2 Sh Ew) as (K & r & q & d & t & Eb & F & _ & _ & St & R). destruct (Go o Eo Lo) as (Sn & _).
  pose proof (inv _ _ _ _ _ _ _ _ _ j Rj) as (_ & Iv). rewrite Eo in Iv. destruct (ob_hand _ _ _ _ _ _ _ _ _ _ _ _ Iv Ho) as (s0 & _ & _ & _ & _ & Ib & _).
  pose proof (srel_scan _ _ _ R) as Sc. destruct (scan t) as [a|] eqn:Ea; [|rewrite Sc in Sn; destruct (Sn eq_refl)]. cbn [option_map] in Sc.
  pose proof (at_star Q.conf_default V Call Disp PCall KR _ _ St (at_start _ _ _ _ _ _ r q F)) as I0.
  assert (T : In CaPrh (c_tr t)).
  { assert (Tb : forall ls (tr : list call), tr = before ls ++ [CaPrh; CaClose] -> In CaPrh tr) by (intros ls tr ->; apply in_or_app; right; left; reflexivity).
    assert (Rt : Run (got (c_ph t)) t) by (exists r, q; split; [exact F|]; split; [exact St|]; exists []; symmetry; apply app_nil_r).
    pose proof (proj2 (caller_order _ _ _ _ _ _ _ t Rt)) as Od. destruct R as [P _ _ _]. destruct Ib as (_ & Ib). unfold scan in Ea. destruct t as [p q1 ls tr]. unfold IVNgxCallerRun.At in I0. cbn [c_ph c_rq c_ls c_tr] in *.
    destruct (c_ph (o_req o)) as [| | | | | | |e], p as [| | | | | | |e']; cbn [prel] in P; try contradiction.
    - destruct I0 as (h & kh & _ & _ & _ & _ & Et). exact (Tb _ _ Et).
    - destruct I0 as (h & kh & _ & _ & _ & Et). exact (Tb _ _ Et).
    - destruct e'; try discriminate Ea. exact (Tb _ _ Od). }
  assert (A0 : 0 < a) by (refine (head_pos _ _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ r q F) _ T a Ea); intros []).
  unfold ngx_ip. rewrite Eo, Lo. unfold taken. rewrite Eb, start_scan, Sc. destruct (Nat.eqb_spec (Z.to_nat (PL.blen K + a - PL.blen K)) 0); [lia|discriminate].
Qed.
End Run2.
End In.
