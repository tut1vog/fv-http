(** * CC06: the header-line loop as nginx runs it, with buffer moves

    [ngx_http_process_request_headers] calls [ngx_http_parse_header_line]
    once per line from a new state; when a call returns NGX_AGAIN it reads
    more bytes into the buffer and calls again from the state the last
    call saved in [*r]; when the buffer is full, it calls
    [ngx_http_alloc_large_header_buffer], which empties the buffer (no byte
    of the line read yet, [r->state = 0]) or moves
    [header_name_start .. pos) to the start of a new buffer and relocates
    [header_name_start], [header_name_end], [header_start], [header_end].

    IC05 ([HeaderReads.hreads_eq]) composed the reads, without the moves.
    Here a pure state machine over the client's byte stream covers both:

    - [HStep]: read ([HRead]), a call that returns NGX_AGAIN ([HAgain]),
      the emptied buffer ([HClear]), the moved one ([HMove]), a line done
      ([HLine], its name and value cut from the buffer);
    - [hinv_step]: each step keeps [HInv]: the state is what one call from
      a new line at the line's start gives, the line starts at
      [header_name_start], and the lines done so far are what
      [BridgeHeaders.hcaller] gives on the stream (on every extension of
      it);
    - [hline_eq]: the call returns, in the buffer's offsets, what one call
      on the whole stream from the line's start returns;
    - [header_caller]: when a call returns the end of the header section,
      the names, values and rest are [hcaller]'s on the stream.

    [call_merged]: the C call from the state saved in [*r]
    ([ParseResume.resume]) with the pointers it did not write kept
    ([ParseResume.omerge]) is the call from the whole state, which is
    what [HAgain] and [HLine] use.  The parser runs with
    [allow_underscores] and [r->upstream] off, as everywhere in fv-http. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecHeader SpecProcessLine.
From FvNgxBridge Require BridgeHeaders ParseResume HeaderReads.
From NginxFV Require SpecLineCaller.
Import ListNotations.

Module C := NginxFV.SpecHeader.
Module L := NginxFV.SpecProcessLine.
Module BH := FvNgxBridge.BridgeHeaders.
Module PR := FvNgxBridge.ParseResume.
Module HR := FvNgxBridge.HeaderReads.
Module CL := NginxFV.SpecLineCaller.

Local Open Scope Z_scope.

(** ** The parser under a shift of offsets *)

Definition oshift (a : Z) (o : option Z) : option Z := option_map (fun k => k - a) o.

Definition shiftm (a : Z) (m : C.pm) : C.pm :=
  C.PM (C.st m) (C.hsh m) (C.idx m) (C.lc m) (C.inv m)
       (oshift a (C.hns m)) (oshift a (C.hne m)) (oshift a (C.hvs m)) (oshift a (C.hve m)).

Definition shiftr (a : Z) (r : C.res) : C.res :=
  match r with
  | C.RCont m => C.RCont (shiftm a m) | C.RDone m => C.RDone (shiftm a m)
  | C.RHDone m => C.RHDone (shiftm a m) | C.RInval m => C.RInval (shiftm a m)
  end.

Definition shifto (a : Z) (o : C.out) : C.out :=
  match o with
  | C.OAgain m => C.OAgain (shiftm a m) | C.ODone k m => C.ODone (k - a) (shiftm a m)
  | C.OHDone k m => C.OHDone (k - a) (shiftm a m) | C.OInval m => C.OInval (shiftm a m)
  end.

Lemma shiftm_fresh a : shiftm a C.fresh = C.fresh.
Proof. reflexivity. Qed.

Lemma step_shift s s' a k c m :
  C.step false false s (k - a) c (shiftm a m) = shiftr a (C.step false false s' k c m).
Proof.
  unfold C.step. rewrite !andb_false_r. cbn [andb].
  destruct m as [q h i l iv x1 x2 x3 x4]. cbn [C.st shiftm].
  destruct q; repeat match goal with |- context [if ?e then _ else _] => destruct e end; reflexivity.
Qed.

Lemma run_shift s s' a : forall l k m,
  C.run false false s (k - a) l (shiftm a m) = shifto a (C.run false false s' k l m).
Proof.
  induction l as [|c l IH]; intros k m; cbn [C.run]; [reflexivity|].
  rewrite (step_shift s s'). destruct (C.step false false s' k c m); cbn [shiftr]; try reflexivity.
  replace (k - a + 1) with (k + 1 - a) by lia. apply IH.
Qed.

(** ** Where a line's state is *)

(** Inside a line: past its first byte, not in the state for an ignored
    line (only with [r->upstream]). *)
Definition NS (m : C.pm) : Prop := C.st m <> C.SStart /\ C.st m <> C.SIgnore.

Lemma step_ns s k c m m' : NS m -> C.step false false s k c m = C.RCont m' -> NS m' /\ C.hns m' = C.hns m.
Proof.
  unfold NS, C.step. rewrite !andb_false_r. cbn [andb]. intros (N1 & N2) S.
  destruct m as [q h i l iv x1 x2 x3 x4]. cbn [C.st] in *.
  destruct q; try congruence;
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-; cbn; repeat split; discriminate.
Qed.

Lemma step_fresh s k c m' : C.step false false s k c C.fresh = C.RCont m' -> NS m' /\ C.hns m' = Some k.
Proof.
  unfold NS, C.step. rewrite !andb_false_r. cbn [andb C.st C.fresh].
  intros S. repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-; cbn; repeat split; discriminate.
Qed.

Lemma run_ns s : forall l k m m1, NS m -> C.run false false s k l m = C.OAgain m1 -> NS m1 /\ C.hns m1 = C.hns m.
Proof.
  induction l as [|c l IH]; intros k m m1 N E; cbn [C.run] in E.
  - injection E as <-. split; [exact N|reflexivity].
  - destruct (C.step false false s k c m) as [m'|m'|m'|m'] eqn:S; try discriminate E.
    destruct (step_ns _ _ _ _ _ N S) as (N' & H'). destruct (IH _ _ _ N' E) as (N1 & H1).
    split; [exact N1|congruence].
Qed.

Lemma run_fresh s l k m1 : l <> [] -> C.run false false s k l C.fresh = C.OAgain m1 -> NS m1 /\ C.hns m1 = Some k.
Proof.
  destruct l as [|c l]; [intros N; exfalso; exact (N eq_refl)|]. intros _ E. cbn [C.run] in E.
  destruct (C.step false false s k c C.fresh) as [m'|m'|m'|m'] eqn:S; try discriminate E.
  destruct (step_fresh _ _ _ _ S) as (N' & H'). destruct (run_ns _ _ _ _ _ N' E) as (N1 & H1).
  split; [exact N1|congruence].
Qed.

(** The C call: from the state saved in [*r], the pointers it did not
    write kept. *)
Lemma call_merged s pos m : PR.Saved m ->
  PR.omerge m (C.parse false false s pos (PR.resume m)) = C.parse false false s pos m.
Proof.
  intros H. unfold C.parse. rewrite <- PR.run_merge. rewrite PR.merge_resume; [reflexivity|exact H].
Qed.

(** ** The caller *)

(** The stream; where the buffer starts in it; the line's start and
    [b->pos] in the buffer; the parser state (buffer offsets); the lines
    done and the names and values kept. *)
Record hcfg := HC { h_w : list Z; h_d : Z; h_p0 : Z; h_pos : Z; h_m : C.pm; h_n : nat;
                    h_fs : list (list Z * list Z) }.

Definition hbuf (c : hcfg) : list Z := skipn (Z.to_nat (h_d c)) (h_w c).

Definition field (b : list Z) (m : C.pm) : list (list Z * list Z) :=
  match C.hns m, C.hne m, C.hvs m, C.hve m, C.inv m with
  | Some a, Some e, Some v, Some t, Some z =>
      if z =? 0 then [(C.slice b a (e - a), C.slice b v (t - v))] else []
  | _, _, _, _, _ => []
  end.

Definition Fields (m : C.pm) : Prop :=
  exists a e v t z, C.hns m = Some a /\ C.hne m = Some e /\ C.hvs m = Some v /\ C.hve m = Some t /\ C.inv m = Some z.

Inductive HStep : hcfg -> hcfg -> Prop :=
  | HRead c more : HStep c (HC (h_w c ++ more) (h_d c) (h_p0 c) (h_pos c) (h_m c) (h_n c) (h_fs c))
  | HAgain c m1 : C.parse false false (hbuf c) (h_pos c) (h_m c) = C.OAgain m1 ->
      HStep c (HC (h_w c) (h_d c) (h_p0 c) (L.blen (hbuf c)) m1 (h_n c) (h_fs c))
  | HClear c : h_pos c = L.blen (hbuf c) -> C.st (h_m c) = C.SStart ->
      HStep c (HC (h_w c) (h_d c + h_pos c) 0 0 (h_m c) (h_n c) (h_fs c))
  | HMove c a : h_pos c = L.blen (hbuf c) -> C.st (h_m c) <> C.SStart -> C.hns (h_m c) = Some a ->
      HStep c (HC (h_w c) (h_d c + a) 0 (h_pos c - a) (shiftm a (h_m c)) (h_n c) (h_fs c))
  | HLine c k m1 : C.parse false false (hbuf c) (h_pos c) (h_m c) = C.ODone k m1 -> Fields m1 ->
      HStep c (HC (h_w c) (h_d c) (k + 1) (k + 1) C.fresh (S (h_n c)) (h_fs c ++ field (hbuf c) m1)).

Inductive HStar : hcfg -> hcfg -> Prop :=
  | HS0 c : HStar c c
  | HS1 c c' c'' : HStep c c' -> HStar c' c'' -> HStar c c''.

Definition appf (fs : list (list Z * list Z)) (r : BH.hcres) : BH.hcres :=
  match r with BH.HCDone fs' rest => BH.HCDone (fs ++ fs') rest | o => o end.

(** The lines done are [hcaller]'s, on any extension of the stream. *)
Definition Loop (o : Z) (c : hcfg) : Prop :=
  forall more f, BH.hcaller (h_n c + f) (h_w c ++ more) o =
                 appf (h_fs c) (BH.hcaller f (h_w c ++ more) (h_d c + h_p0 c)).

Definition HInv (o : Z) (c : hcfg) : Prop :=
  0 <= h_d c <= L.blen (h_w c) /\ 0 <= h_p0 c <= h_pos c /\ h_pos c <= L.blen (hbuf c) /\
  C.run false false (hbuf c) (h_p0 c) (L.seg (hbuf c) (h_p0 c) (h_pos c)) C.fresh = C.OAgain (h_m c) /\
  ((h_m c = C.fresh /\ h_pos c = h_p0 c) \/ (NS (h_m c) /\ C.hns (h_m c) = Some (h_p0 c))) /\
  0 <= o <= h_d c + h_p0 c /\ Loop o c.

(** ** The call on the buffer is the call on the stream *)

Theorem hline_eq o c : HInv o c ->
  C.parse false false (hbuf c) (h_pos c) (h_m c) = shifto (h_d c) (C.parse false false (h_w c) (h_d c + h_p0 c) C.fresh).
Proof.
  intros (Hd & Hp & Hpb & R & _ & _ & _).
  assert (Lb : L.blen (hbuf c) = L.blen (h_w c) - h_d c) by (apply CL.blen_skipn; lia).
  unfold C.parse.
  assert (E1 : skipn (Z.to_nat (h_p0 c)) (hbuf c) = L.seg (hbuf c) (h_p0 c) (h_pos c) ++ skipn (Z.to_nat (h_pos c)) (hbuf c))
    by (apply L.skipn_seg; lia).
  assert (E2 : C.run false false (hbuf c) (h_p0 c) (skipn (Z.to_nat (h_p0 c)) (hbuf c)) C.fresh =
               C.run false false (hbuf c) (h_pos c) (skipn (Z.to_nat (h_pos c)) (hbuf c)) (h_m c)).
  { rewrite E1, PR.run_app, R. f_equal. rewrite L.length_seg by lia. lia. }
  rewrite <- E2. unfold hbuf. rewrite CL.skipn_skipn_z by lia.
  rewrite <- (shiftm_fresh (h_d c)). replace (h_p0 c) with (h_d c + h_p0 c - h_d c) at 1 by lia.
  apply run_shift.
Qed.

(** ** CC06: the steps keep the invariant *)

Lemma appf_app fs x r : appf fs (match r with BH.HCDone fs2 rr => BH.HCDone (x :: fs2) rr | o => o end) =
                        appf (fs ++ [x]) r.
Proof. destruct r; cbn; try reflexivity. rewrite <- app_assoc. reflexivity. Qed.

Lemma slice_skipn d (w : list Z) a n : 0 <= d <= a -> C.slice (skipn (Z.to_nat d) w) (a - d) n = C.slice w a n.
Proof. intros H. unfold C.slice. rewrite CL.skipn_skipn_z by lia. f_equal. f_equal. f_equal. lia. Qed.

Lemma ole_le lo o k a : HR.ole lo o k -> o = Some a -> lo <= a <= k.
Proof. intros H ->. exact H. Qed.

Theorem hinv_step o c c' : HInv o c -> HStep c c' -> HInv o c'.
Proof.
  intros I St. pose proof I as (Hd & Hp & Hpb & R & D & Ho & Lp).
  assert (Lb : L.blen (hbuf c) = L.blen (h_w c) - h_d c) by (apply CL.blen_skipn; lia).
  destruct St as [c more|c m1 A|c Pf Q|c a Pf Q Ha|c k m1 Dn Fs]; unfold HInv, hbuf, Loop in *; cbn [h_w h_d h_p0 h_pos h_m h_n h_fs] in *.
  - (* read *)
    assert (Lw : L.blen (h_w c ++ more) = L.blen (h_w c) + L.blen more) by apply CL.blen_app.
    assert (Lm : 0 <= L.blen more) by (unfold L.blen; lia).
    assert (Sk : skipn (Z.to_nat (h_d c)) (h_w c ++ more) = skipn (Z.to_nat (h_d c)) (h_w c) ++ more).
    { rewrite skipn_app. replace (Z.to_nat (h_d c) - length (h_w c))%nat with 0%nat by (unfold L.blen in *; lia).
      reflexivity. }
    rewrite Sk. split; [lia|]. split; [lia|]. split; [rewrite CL.blen_app; lia|]. split.
    + rewrite <- (L.seg_prefix (skipn (Z.to_nat (h_d c)) (h_w c))) by
        (try lia; try (rewrite CL.blen_app; lia);
         rewrite firstn_app; replace (Z.to_nat (h_pos c) - length (skipn (Z.to_nat (h_d c)) (h_w c)))%nat with 0%nat
           by (unfold L.blen in *; lia); rewrite firstn_O, app_nil_r; reflexivity).
      rewrite (PR.run_buf _ (skipn (Z.to_nat (h_d c)) (h_w c))). exact R.
    + split; [exact D|]. split; [exact Ho|].
      intros more' f. rewrite <- app_assoc. exact (Lp (more ++ more') f).
  - (* NGX_AGAIN *)
    split; [lia|]. split; [lia|]. split; [lia|].
    assert (E : C.run false false (skipn (Z.to_nat (h_d c)) (h_w c)) (h_p0 c)
                  (L.seg (skipn (Z.to_nat (h_d c)) (h_w c)) (h_p0 c) (L.blen (skipn (Z.to_nat (h_d c)) (h_w c)))) C.fresh =
                C.OAgain m1).
    { rewrite (CL.seg_split _ (h_p0 c) (h_pos c)) by lia. rewrite PR.run_app, R.
      rewrite L.length_seg by lia. replace (h_p0 c + (h_pos c - h_p0 c)) with (h_pos c) by lia.
      rewrite L.seg_all by lia. exact A. }
    split; [exact E|]. split; [|split; [exact Ho|exact Lp]].
    destruct D as [(Em0 & Ep)|(N & Hn)].
    + destruct (L.seg (skipn (Z.to_nat (h_d c)) (h_w c)) (h_p0 c) (L.blen (skipn (Z.to_nat (h_d c)) (h_w c)))) as [|b l] eqn:Es.
      * cbn in E. injection E as <-. left. split; [reflexivity|].
        assert (Z.of_nat (length (L.seg (skipn (Z.to_nat (h_d c)) (h_w c)) (h_p0 c) (L.blen (skipn (Z.to_nat (h_d c)) (h_w c))))) =
                L.blen (skipn (Z.to_nat (h_d c)) (h_w c)) - h_p0 c) by (apply L.length_seg; lia).
        rewrite Es in H. cbn in H. lia.
      * right. eapply run_fresh; [|exact E]; rewrite ?Es; discriminate.
    + right. unfold C.parse in A. destruct (run_ns _ _ _ _ _ N A) as (N1 & H1). split; [exact N1|congruence].
  - (* emptied *)
    destruct D as [(Em & Ep)|((N1 & _) & _)]; [|exfalso; exact (N1 Q)].
    split; [lia|]. split; [lia|]. split; [unfold L.blen; lia|]. split.
    + unfold L.seg. cbn. rewrite Em. reflexivity.
    + split; [left; split; [exact Em|reflexivity]|]. split; [lia|].
      intros more f. replace (h_d c + h_pos c + 0) with (h_d c + h_p0 c) by lia. exact (Lp more f).
  - (* moved *)
    destruct D as [(Em & _)|(N & Hn)]; [exfalso; apply Q; rewrite Em; reflexivity|].
    rewrite Ha in Hn. injection Hn as Ea. subst a.
    assert (Sk : skipn (Z.to_nat (h_d c + h_p0 c)) (h_w c) = skipn (Z.to_nat (h_p0 c)) (skipn (Z.to_nat (h_d c)) (h_w c)))
      by (symmetry; apply CL.skipn_skipn_z; lia).
    rewrite Sk. split; [lia|]. split; [lia|].
    split; [rewrite CL.blen_skipn by lia; lia|]. split.
    + rewrite (CL.seg_skipn (h_p0 c) (skipn (Z.to_nat (h_d c)) (h_w c)) 0 (h_pos c - h_p0 c)) by lia.
      replace (h_p0 c + 0) with (h_p0 c) by lia. replace (h_p0 c + (h_pos c - h_p0 c)) with (h_pos c) by lia.
      replace 0 with (h_p0 c - h_p0 c) at 1 by lia. rewrite <- (shiftm_fresh (h_p0 c)).
      rewrite (run_shift _ (skipn (Z.to_nat (h_d c)) (h_w c))), R. reflexivity.
    + split; [right; split; [exact N|cbn; rewrite Ha; cbn; f_equal; lia]|]. split; [lia|].
      intros more f. replace (h_d c + h_p0 c + 0) with (h_d c + h_p0 c) by lia. exact (Lp more f).
  - (* a line *)
    pose proof (hline_eq o c I) as Eq. unfold hbuf in Eq. rewrite Dn in Eq.
    destruct (C.parse false false (h_w c) (h_d c + h_p0 c) C.fresh) as [mG|kG mG|kG mG|mG] eqn:G; cbn in Eq; try discriminate Eq.
    injection Eq as Ek Em. subst k m1.
    assert (Kb : kG - h_d c < L.blen (skipn (Z.to_nat (h_d c)) (h_w c))).
    { unfold C.parse in Dn. apply HR.run_done_lt in Dn. rewrite length_skipn in Dn. unfold L.blen in *.
      rewrite length_skipn in *. lia. }
    assert (Kl : h_pos c <= kG - h_d c) by (unfold C.parse in Dn; exact (HR.run_done_ge _ _ _ _ _ _ Dn)).
    assert (Bg : HR.obnd (h_d c + h_p0 c) (C.ODone kG mG)).
    { rewrite <- G. unfold C.parse. apply HR.run_bnd; [lia|apply HR.fresh_bnd]. }
    destruct Bg as (B1 & B2 & B3 & B4).
    split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold L.seg; rewrite Z.sub_diag; reflexivity|].
    split; [left; split; reflexivity|]. split; [lia|].
    intros more f. replace (S (h_n c) + f)%nat with (h_n c + S f)%nat by lia. rewrite (Lp more (S f)).
    assert (Gx : C.parse false false (h_w c ++ more) (h_d c + h_p0 c) C.fresh = C.ODone kG mG).
    { apply (PR.parse_prefix (h_w c) more (h_d c + h_p0 c) _ _ ltac:(unfold L.blen in *; lia) G). discriminate. }
    cbn [BH.hcaller]. rewrite Gx.
    destruct Fs as (a & e & v & t & z & Fa & Fe & Fv & Ft & Fz).
    cbn [shiftm C.hns C.hne C.hvs C.hve C.inv] in Fa, Fe, Fv, Ft, Fz.
    destruct (C.hns mG) as [aG|] eqn:Ea; [|discriminate Fa]. destruct (C.hne mG) as [eG|] eqn:Ee; [|discriminate Fe].
    destruct (C.hvs mG) as [vG|] eqn:Ev; [|discriminate Fv]. destruct (C.hve mG) as [tG|] eqn:Et; [|discriminate Ft].
    cbn in B1, B2, B3, B4.
    unfold field. cbn [shiftm C.hns C.hne C.hvs C.hve C.inv oshift option_map]. rewrite ?Ea, ?Ee, ?Ev, ?Et.
    cbn [option_map]. rewrite Fz.
    replace (h_d c + (kG - h_d c + 1)) with (kG + 1) by lia.
    destruct (z =? 0).
    + unfold oshift. cbn [option_map].
      assert (Lw : Z.of_nat (length (h_w c)) > kG) by (unfold L.blen in *; rewrite length_skipn in *; lia).
      rewrite (slice_skipn _ _ aG) by lia. rewrite (slice_skipn _ _ vG) by lia.
      replace (eG - h_d c - (aG - h_d c)) with (eG - aG) by lia. replace (tG - h_d c - (vG - h_d c)) with (tG - vG) by lia.
      rewrite (HR.slice_prefix _ _ aG eG kG), (HR.slice_prefix _ _ vG tG kG) by lia.
      destruct (BH.hcaller f (h_w c ++ more) (kG + 1)); cbn [appf]; [rewrite <- app_assoc|..]; reflexivity.
    + rewrite app_nil_r. reflexivity.
Qed.

Theorem hinv_star o c c' : HInv o c -> HStar c c' -> HInv o c'.
Proof. intros I S. induction S as [c|c c1 c2 St _ IH]; [exact I|]. exact (IH (hinv_step o c c1 I St)). Qed.

Lemma hinv_init o w : 0 <= o <= L.blen w -> HInv o (HC w 0 o o C.fresh 0 []).
Proof.
  intros H. unfold HInv, hbuf, Loop. cbn [h_w h_d h_p0 h_pos h_m h_n h_fs]. cbn [Z.to_nat skipn].
  split; [lia|]. split; [lia|]. split; [lia|]. split; [unfold L.seg; rewrite Z.sub_diag; reflexivity|].
  split; [left; split; reflexivity|]. split; [lia|].
  intros more f. cbn [Nat.add]. rewrite Z.add_0_l. destruct (BH.hcaller f (w ++ more) o); reflexivity.
Qed.

(** When a call returns the end of the header section, the names and
    values kept and the bytes after it are [hcaller]'s on the stream,
    whatever reads, NGX_AGAIN calls, emptied and moved buffers came
    before. *)
Theorem header_caller o w c k m1 : 0 <= o <= L.blen w -> HStar (HC w 0 o o C.fresh 0 []) c ->
  C.parse false false (hbuf c) (h_pos c) (h_m c) = C.OHDone k m1 ->
  forall more, BH.hcaller (S (h_n c)) (h_w c ++ more) o = BH.HCDone (h_fs c) (skipn (Z.to_nat (h_d c + k + 1)) (h_w c ++ more)).
Proof.
  intros H St Dn more. pose proof (hinv_star o _ c (hinv_init o w H) St) as I.
  pose proof (hline_eq o c I) as Eq. rewrite Dn in Eq. pose proof I as (Hd & Hp & Hpb & _ & _ & _ & Lp). unfold Loop in Lp.
  assert (Lb : L.blen (hbuf c) = L.blen (h_w c) - h_d c) by (apply CL.blen_skipn; lia).
  destruct (C.parse false false (h_w c) (h_d c + h_p0 c) C.fresh) as [mG|kG mG|kG mG|mG] eqn:G; cbn in Eq; try discriminate Eq.
  injection Eq as Ek _. subst k.
  replace (S (h_n c)) with (h_n c + 1)%nat by lia. rewrite (Lp more 1%nat).
  assert (Gx : C.parse false false (h_w c ++ more) (h_d c + h_p0 c) C.fresh = C.OHDone kG mG).
  { apply (PR.parse_prefix (h_w c) more (h_d c + h_p0 c) _ _ ltac:(unfold L.blen in *; lia) G). discriminate. }
  cbn [BH.hcaller]. rewrite Gx. cbn [appf]. rewrite app_nil_r. do 3 f_equal. lia.
Qed.
