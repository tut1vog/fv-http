(** * HF-X-VIII, HFX74 (file HFXH3Static): the static table alone
    Before a writer may use the dynamic table, its largest capacity is 0
    (RFC 9204 §3.2.3: until the peer's SETTINGS arrive in 1-RTT, or when a
    client remembers 0 in 0-RTT).  A writer playing [Out] with capacity 0
    sends no encoder instruction, and every field section it writes has
    Required Insert Count 0, which every reader reconstructs as 0 whatever
    its own capacity.  So the reader decodes what the writer meant:
    - [static_quiet]: such a writer says no encoder instruction;
    - [same_parse_zero]: a field block with Required Insert Count 0 is
      parsed the same with any two tables;
    - [static_fields], [static_consistent]: [Consistent3] for a writer of
      capacity 0 and any conforming reader, with any capacity of its own,
      with no count window, no capacity agreement, no [Final], and no
      condition on the other direction. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life.
Import ListNotations.
Set Default Goal Selector "!".

Lemma said_ins_one w e : said_ins w [e] = match e with XSay v _ _ (UIns c) _ => if same_side v w then [c] else [] | _ => [] end.
Proof. unfold said_ins. cbn. rewrite app_nil_r. reflexivity. Qed.

Theorem static_quiet p q b w t o : Out p q 0 b w t o -> said_ins w t = [].
Proof.
  induction 1 as [|t o sid txt ty H IH R E|t o sid txt c e' H IH L R U|t o sid txt blk s fs e' H IH K R P Em|t o sid txt f H IH N R|t o sid txt f H IH R
    |t o sid txt ty H IH R E|t o sid txt f e' H IH L R Rs|t o sid txt u H IH N1 N2|t o op j H IH|t o e H IH Q]; try reflexivity;
    rewrite said_ins_app, IH, said_ins_one; cbn [app]; try reflexivity.
  - exfalso. destruct U as [M _]. rewrite (built_maximum _ _ _ (oi_built _ _ _ _ (out_inv _ _ _ _ _ _ _ H))) in M. cbn in M. lia.
  - destruct e as [v sid txt u fs| | | | | | | |]; try reflexivity.
    cbn in Q. destruct u; try reflexivity. destruct (same_side v w); [discriminate|reflexivity].
Qed.

Lemma reconstruct_zero m total e : reconstruct m total e = Some 0 -> e = 0.
Proof.
  unfold reconstruct. destruct e as [|e]; [reflexivity|]. destruct (e <? _); [|discriminate].
  match goal with |- context [if ?x =? 0 then _ else _] => destruct (Nat.eqb_spec x 0) end; congruence.
Qed.

(** Required Insert Count 0 reads the same with any two tables. *)
Theorem same_parse_zero p1 p2 t u id x s s' : parse_section p1 t id x = Some s -> parse_section p2 u id x = Some s' -> ric s = 0 -> s' = s.
Proof.
  intros A B Z. apply parse_free in A, B. revert A B. unfold parse_section.
  destruct (number unlimited 8 x) as [[e [|b tail]]|]; try discriminate.
  destruct (reconstruct (maximum t) (inserted t) e) as [c|] eqn:R1; [|discriminate].
  destruct (number unlimited 7 (b :: tail)) as [[d rest]|]; [|discriminate].
  destruct (section_base c _ _) as [b'|] eqn:SB; [|discriminate]. destruct (read_lines _ _ rest) as [ls|]; [|discriminate].
  intros H. injection H as <-. cbn [ric] in Z. subst c. rewrite (reconstruct_zero _ _ _ R1). cbn [reconstruct]. rewrite SB.
  intros H. injection H as <-. reflexivity.
Qed.

Theorem static_fields t st w p1 q1 b1 o p2 q2 m2 b2 i : XRun t st -> Out p1 q1 0 b1 w t o -> In_ p2 q2 m2 b2 (opposite w) t i ->
  forall t1 t2 s fs f j, t = t1 ++ XDec (opposite w) (Deliver s fs f) j :: t2 ->
  exists txt blk, nth_error (sayings w (stream s) t) j = Some (txt, UFrame (FHeaders blk), Some fs).
Proof.
  intros R O I t1 t2 s fs f j Et.
  assert (Ip : exists i1, In_ p2 q2 m2 b2 (opposite w) (t1 ++ [XDec (opposite w) (Deliver s fs f) j]) i1).
  { rewrite Et in I. change (XDec (opposite w) (Deliver s fs f) j :: t2) with ([XDec (opposite w) (Deliver s fs f) j] ++ t2) in I.
    rewrite app_assoc in I. exact (in_prefix _ _ _ _ _ _ _ _ I). }
  destruct Ip as [i1 Ip]. destruct (in_last_deliver _ _ _ _ _ _ _ _ _ _ _ Ip) as [i0 [rest [d' [I0 [T D]]]]].
  destruct (in_inv _ _ _ _ _ _ _ I0) as [Bi Li Si Gi].
  destruct (Gi _ _ (proj1 (take_src_incl _ _ _ _ T))) as [a1 [a2 [txt [blk [D0 [Ea [Ej [B0 P0]]]]]]]].
  set (sid := stream s) in *.
  assert (Hh : nth_error (heard (opposite w) sid t) j = Some (txt, UFrame (FHeaders blk))).
  { rewrite Et, Ea, Ej, <- app_assoc. cbn [app]. apply heard_at. }
  pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid) as Ua. rewrite Ua in Hh. apply nth_firstn in Hh.
  rewrite said_sayings, nth_error_map in Hh. destruct (nth_error (sayings w sid t) j) as [y|] eqn:Ny; [|discriminate].
  cbn in Hh. injection Hh as Hy. destruct y as [[txt0 u0] fs0]. cbn in Hy. injection Hy as -> ->.
  destruct (split_saying _ _ _ _ _ Ny) as [u1 [u2 [Eu Lu]]]. cbn [fst snd] in Eu.
  assert (Op : exists o1, Out p1 q1 0 b1 w (u1 ++ [XSay w sid txt (UFrame (FHeaders blk)) fs0]) o1).
  { rewrite Eu in O. change (XSay w sid txt (UFrame (FHeaders blk)) fs0 :: u2) with ([XSay w sid txt (UFrame (FHeaders blk)) fs0] ++ u2) in O.
    rewrite app_assoc in O. exact (out_prefix _ _ _ _ _ _ _ _ O). }
  destruct Op as [o1 Op]. destruct (out_last_head _ _ _ _ _ _ _ _ _ _ _ Op) as [oo [sE [fsE [e' [O0 [-> [PE Em]]]]]]].
  exists txt, blk. enough (fsE = fs) as -> by reflexivity.
  destruct (out_inv _ _ _ _ _ _ _ O0) as [Bo _ _ _].
  (* Required Insert Count 0: nothing has been inserted *)
  assert (Z : ric sE = 0).
  { pose proof (emit_available _ _ _ _ Em) as Av. rewrite (built_count _ _ _ Bo), (static_quiet _ _ _ _ _ _ O0) in Av. cbn in Av. lia. }
  assert (Es : s = sE) by exact (same_parse_zero _ _ _ _ _ _ _ _ PE P0 Z). subst sE.
  destruct Em as [_ [Ex _]]. destruct (delivered _ _ _ _ _ D) as [policy Dd].
  symmetry. apply (same_fields (dynamic (o_enc oo)) (resident_table (i_dec i0)) policy s fsE fs); [|exact Ex|exact Dd].
  intros k g1 g2 L1 L2. apply (same_entry_either 0 m2 (said_ins w u1) (heard_ins (opposite w) t1) _ _ k g1 g2 Bo Bi); [|exact L1|exact L2].
  apply (prefix_either _ _ (said_ins w t)).
  - exists (said_ins w (XSay w sid txt (UFrame (FHeaders blk)) (Some fsE) :: u2)). rewrite Eu, said_ins_app. reflexivity.
  - apply (prefix_trans _ (heard_ins (opposite w) t)).
    + exists (heard_ins (opposite w) (XDec (opposite w) (Deliver s fs f) j :: t2)). rewrite Et, heard_ins_app. reflexivity.
    + destruct (in_inv _ _ _ _ _ _ _ I) as [_ LI SI _]. destruct (out_inv _ _ _ _ _ _ _ O) as [_ LO _ YO].
      rewrite LI, LO. destruct (i_elane i) as [sid'|] eqn:Ei; [|exists (said_ins w t); rewrite LO; reflexivity].
      assert (Os : o_elane o = Some sid').
      { apply YO. destruct (SI _ eq_refl) as [x [ty [rs [Hx En]]]]. pose proof (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid') as U'.
        rewrite Hx in U'. destruct (said w sid' t) as [|y ys]; [discriminate|]. cbn in U'. injection U' as <- _. exists x, ty, ys. auto. }
      rewrite Os. cbn. rewrite (units_agree _ _ _ _ _ _ _ _ _ _ _ _ _ R O I sid'). apply ins_firstn.
Qed.

(** The static phase: a writer of capacity 0 and any conforming reader. *)
Theorem static_consistent t st w p1 q1 b1 o p2 q2 m2 b2 i : XRun t st -> Out p1 q1 0 b1 w t o -> In_ p2 q2 m2 b2 (opposite w) t i -> Consistent3 w t.
Proof.
  intros R O I. split.
  - exact (units_agree t st w _ _ _ _ o _ _ _ _ i R O I).
  - exact (static_fields t st w _ _ _ o _ _ _ _ i R O I).
Qed.
