(** * The body filters across input buffers and calls (CH07, CH08)

    [RbProj] projects one call of the chunked filter ([kfinal_proj]) and
    one input link of the length filter ([ostep_proj]).  Between two
    links, or two calls, the buffer the filter is given next is either the
    same buffer with more bytes read into it after [last], at the same
    [pos] ([BMore]), or, when the earlier one was read to its end, a buffer
    whose bytes all come after it, read from its start ([BFresh]):
    [BCont].  This is what ngx_http_read_client_request_body and
    ngx_http_do_read_client_request_body do with [rb->buf] between calls;
    they have no contract here, so [BCont] is a premise, stated on the
    C buffers.

    - [lcont], [kcont]: a [BCont] is [LRead] (after [LReset]) or [KRead]
      (after [KReset]) of the caller, and the representation holds again;
    - [lplan_proj] (CH07): the length filter over a whole input chain whose
      links follow each other by [BCont] is one [LStarB] run taking the
      bytes of every output buffer;
    - [kcalls_proj] (CH08): calls of the chunked filter, each but the last
      returning NGX_AGAIN and the next one given a [BCont] buffer with the
      parser state saved in [*rb->chunked], the last returning NGX_DONE,
      are one [KStar] run to the caller's NGX_DONE, taking the data of
      every call. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecChunked VerifLib RbModel RbModelChunked RbProj.
From NginxFV Require Import RbChainLib RbSpecLength.
From NginxFV Require SpecBodyCaller.
Module SB := NginxFV.SpecBodyCaller.
Local Open Scope Z_scope.

(** ** The next buffer *)

Inductive BCont (s s' : list byte) (p p' : Z) : Prop :=
  | BMore more : s' = s ++ more -> p' = p -> BCont s s' p p'
  | BFresh : p = Zlength s -> p' = 0 -> BCont s s' p p'.

Lemma bytes_app (a b : list byte) : bytes (a ++ b) = bytes a ++ bytes b.
Proof. unfold bytes. apply map_app. Qed.

Lemma blen_app (a b : list Z) : SB.blen (a ++ b) = SB.blen a + SB.blen b.
Proof. unfold SB.blen. rewrite length_app. lia. Qed.

Lemma skipn_app_le {A} n (a b : list A) : (n <= length a)%nat -> skipn n (a ++ b) = skipn n a ++ b.
Proof. intros H. rewrite skipn_app. replace (n - length a)%nat with 0%nat by lia. reflexivity. Qed.

Lemma length_bytes l : length (bytes l) = length l.
Proof. unfold bytes. apply length_map. Qed.

Lemma blen_bytes l : SB.blen (bytes l) = Zlength l.
Proof. unfold SB.blen. rewrite length_bytes, Zlength_correct. reflexivity. Qed.

(** A window [skipn d w] with the buffer's bytes from [p] on: with
    [more] appended to both, the same. *)
Lemma win_more (w : list Z) d p s more : 0 <= d <= SB.blen w -> 0 <= p <= Zlength s ->
  SB.blen (skipn (Z.to_nat d) w) = Zlength s ->
  skipn (Z.to_nat p) (bytes s) = skipn (Z.to_nat p) (skipn (Z.to_nat d) w) ->
  SB.blen (skipn (Z.to_nat d) (w ++ bytes more)) = Zlength (s ++ more) /\
  skipn (Z.to_nat p) (bytes (s ++ more)) = skipn (Z.to_nat p) (skipn (Z.to_nat d) (w ++ bytes more)).
Proof.
  intros Hd Hp L E. unfold SB.blen in *. rewrite length_skipn in L.
  rewrite skipn_app_le by lia. split.
  - rewrite length_app, length_skipn, length_bytes, Zlength_app, (Zlength_correct more). lia.
  - rewrite bytes_app, (skipn_app_le (Z.to_nat p) (bytes s)) by (rewrite length_bytes, <- ZtoNat_Zlength; lia).
    rewrite (skipn_app_le (Z.to_nat p) (skipn (Z.to_nat d) w)) by (rewrite length_skipn; lia).
    rewrite E. reflexivity.
Qed.

(** After a reset at the end of the window, the window is the new bytes. *)
Lemma win_fresh (w : list Z) d s' : 0 <= d <= SB.blen w ->
  skipn (Z.to_nat (d + SB.blen (skipn (Z.to_nat d) w))) (w ++ bytes s') = bytes s'.
Proof.
  intros Hd. unfold SB.blen in *. rewrite length_skipn.
  replace (Z.to_nat (d + Z.of_nat (length w - Z.to_nat d))) with (length w) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity.
Qed.

(** ** Content-Length *)

Definition LW (c : SB.lcfg) : Prop := 0 <= SB.l_d c <= SB.blen (SB.l_w c).

Lemma lstep_lw c c' : SB.LStep c c' -> LW c -> LW c'.
Proof.
  intros S H. unfold LW in *. destruct S as [c more|c t _ _|c Hp]; cbn [SB.l_d SB.l_w SB.l_p] in *.
  - rewrite blen_app. unfold SB.blen in *. lia.
  - exact H.
  - unfold SB.lbuf, SB.blen in *. rewrite length_skipn in Hp. lia.
Qed.

Lemma lstarb_lw c c' : SB.LStarB c c' -> LW c -> LW c'.
Proof. induction 1 as [c|c c1 c2 S _ IH]; intros H; [exact H|]. exact (IH (lstep_lw _ _ S H)). Qed.

(** The next link, from a caller state at [b->pos = p] of the earlier
    link's buffer [s]. *)
Lemma lcont s p x' rest c : LW c -> SB.l_p c = p -> SB.l_rest c = rest -> 0 <= p <= Zlength s ->
  SB.blen (SB.lbuf c) = Zlength s -> skipn (Z.to_nat p) (bytes s) = skipn (Z.to_nat p) (SB.lbuf c) ->
  BCont s (i_s x') p (i_pos x') -> 0 <= i_pos x' <= Zlength (i_s x') ->
  exists c', SB.LStarB c c' /\ LRel x' rest c' /\ SB.l_out c' = SB.l_out c /\ LW c'.
Proof.
  intros Hw Ep Er Hp Hl Hb B Hp'. destruct B as [more Es Ep'|Ep0 Ep'].
  - set (c' := SB.LC (SB.l_w c ++ bytes more) (SB.l_d c) (SB.l_p c) (SB.l_rest c) (SB.l_out c)).
    exists c'. assert (St : SB.LStarB c c') by exact (SB.lstarb_one _ _ (SB.LRead c (bytes more))).
    split; [exact St|]. split; [|split; [reflexivity|exact (lstarb_lw _ _ St Hw)]].
    destruct (win_more (SB.l_w c) (SB.l_d c) p s more Hw Hp Hl Hb) as (L' & B').
    unfold LRel, SB.lbuf. cbn [SB.l_p SB.l_rest SB.l_d SB.l_w SB.l_out c'].
    rewrite Es, Ep'. repeat split; auto; try lia.
    rewrite Es in Hp'. lia.
  - assert (R : SB.l_p c = SB.blen (SB.lbuf c)) by lia.
    set (c1 := SB.LC (SB.l_w c) (SB.l_d c + SB.l_p c) 0 (SB.l_rest c) (SB.l_out c)).
    set (c' := SB.LC (SB.l_w c ++ bytes (i_s x')) (SB.l_d c + SB.l_p c) 0 (SB.l_rest c) (SB.l_out c)).
    assert (St : SB.LStarB c c').
    { apply (SB.LB1 _ c1); [exact (SB.LReset c R)|]. exact (SB.lstarb_one _ _ (SB.LRead c1 (bytes (i_s x')))). }
    exists c'. split; [exact St|]. split; [|split; [reflexivity|exact (lstarb_lw _ _ St Hw)]].
    assert (Ew : SB.lbuf c' = bytes (i_s x')).
    { unfold SB.lbuf, c'. cbn [SB.l_w SB.l_d]. rewrite R. unfold SB.lbuf. exact (win_fresh _ _ _ Hw). }
    unfold LRel. rewrite Ew. cbn [SB.l_p SB.l_rest SB.l_out c'].
    repeat split; auto; try lia. exact (blen_bytes _).
Qed.

(** The bytes the length filter passes on for the chain [L] from [rest]. *)
Fixpoint lbytes (rest : Z) (L : list ib) (nb tag : val) : list Z :=
  match L with
  | [] => []
  | x :: L' =>
      if rest =? 0 then []
      else let e := ostep x rest nb tag in
           bytes (sublist (i_pos x) (ppos e) (i_s x)) ++ lbytes (prest e) L' nb tag
  end.

(** The links follow each other: each one after a link that left bytes
    to take is a [BCont] of it. *)
Fixpoint lchain (rest : Z) (L : list ib) (nb tag : val) : Prop :=
  match L with
  | [] => True
  | x :: L' =>
      0 <= i_pos x <= Zlength (i_s x) /\
      (rest =? 0 = false ->
       let e := ostep x rest nb tag in
       match L' with
       | x' :: _ => prest e <> 0 -> BCont (i_s x) (i_s x') (ppos e) (i_pos x')
       | [] => True
       end /\ lchain (prest e) L' nb tag)
  end.

Lemma ostep_rest x rest nb tag : 0 <= i_pos x <= Zlength (i_s x) -> 0 < rest ->
  let e := ostep x rest nb tag in
  i_pos x <= ppos e <= Zlength (i_s x) /\ 0 <= prest e <= rest /\ (prest e <> 0 -> ppos e = Zlength (i_s x)).
Proof.
  intros H Hr e. unfold e, ostep, ppos, prest.
  destruct (Z.ltb_spec (Zlength (i_s x) - i_pos x) rest); cbn; lia.
Qed.

(** CH07: the whole chain. *)
Theorem lplan_proj nb tag : forall L rest c x,
  hd_error L = Some x -> LRel x rest c -> LW c -> 0 <= rest -> lchain rest L nb tag ->
  exists c', SB.LStarB c c' /\ SB.l_out c' = SB.l_out c ++ lbytes rest L nb tag /\
    SB.l_rest c' = plast (lplan rest L nb tag) rest /\ LW c'.
Proof.
  induction L as [|x L IH]; intros rest c x0 Hx R Hw Hr Ch; [discriminate Hx|].
  injection Hx as <-. cbn [lbytes lplan plast lchain] in *.
  destruct (Z.eqb_spec rest 0) as [E0|E0].
  - exists c. split; [constructor|]. rewrite app_nil_r. split; [reflexivity|].
    split; [exact (proj1 (proj2 R))|exact Hw].
  - destruct Ch as (Hp & Ch). specialize (Ch eq_refl). destruct Ch as (Hn & Ch).
    destruct (ostep_proj x rest nb tag c R ltac:(lia)) as (c1 & St1 & O1 & P1 & R1 & B1).
    set (e := ostep x rest nb tag) in *.
    pose proof (ostep_rest x rest nb tag Hp ltac:(lia)) as (Q1 & Q2 & Q3). fold e in Q1, Q2, Q3.
    pose proof (lstarb_lw _ _ St1 Hw) as Hw1.
    destruct (Z.eqb_spec (prest e) 0) as [Z0|Z0].
    + destruct L as [|x' L'].
      * exists c1. cbn [lbytes lplan plast]. rewrite app_nil_r.
        split; [exact St1|]. split; [exact O1|]. split; [exact R1|exact Hw1].
      * exists c1. cbn [lbytes lplan plast]. rewrite Z0, Z.eqb_refl. cbn [plast]. rewrite app_nil_r.
        split; [exact St1|]. split; [exact O1|]. split; [rewrite R1; exact Z0|exact Hw1].
    + destruct L as [|x' L'].
      * exists c1. cbn [lbytes lplan plast]. rewrite app_nil_r.
        split; [exact St1|]. split; [exact O1|]. split; [exact R1|exact Hw1].
      * specialize (Hn Z0). destruct R as (E1 & E2 & E3 & E4 & E5).
        assert (Bb : skipn (Z.to_nat (ppos e)) (bytes (i_s x)) = skipn (Z.to_nat (ppos e)) (SB.lbuf c1)).
        { rewrite B1. apply (skipn_mono (i_pos x)); [lia|exact E5]. }
        pose proof Ch as (Hp' & _).
        destruct (lcont (i_s x) (ppos e) x' (prest e) c1 Hw1 P1 R1 ltac:(lia) ltac:(rewrite B1; exact E3) Bb Hn Hp')
          as (c2 & St2 & R2 & O2 & Hw2).
        destruct (IH (prest e) c2 x' eq_refl R2 Hw2 ltac:(lia) Ch) as (c' & St' & O' & P' & Hw').
        exists c'. split; [exact (SB.lstarb_trans _ _ _ St1 (SB.lstarb_trans _ _ _ St2 St'))|].
        split; [rewrite O', O2, O1, app_assoc; reflexivity|]. split; [exact P'|exact Hw'].
Qed.


(** ** Chunked *)

Definition KW (c : SB.kcfg) : Prop := 0 <= SB.k_d c <= SB.blen (SB.k_w c).

Lemma kstep_kw c c' : SB.KStep c c' -> KW c -> KW c'.
Proof.
  intros S H. unfold KW in *.
  destruct S as [c more _|c k q1 sz1 _|c k q1 sz1 _|c t _ _ _|c Hp]; cbn [SB.k_d SB.k_w SB.k_p] in *;
    try exact H.
  - rewrite blen_app. unfold SB.blen in *. lia.
  - unfold SB.kbuf, SB.blen in *. rewrite length_skipn in Hp. lia.
Qed.

Lemma kstar_kw c c' : SB.KStar c c' -> KW c -> KW c'.
Proof. induction 1 as [c|c c1 c2 S _ IH]; intros H; [exact H|]. exact (IH (kstep_kw _ _ S H)). Qed.

(** The next call's buffer, from a caller state at [b->pos = p] of the
    earlier buffer [s]; the parser state and the data taken are kept. *)
Lemma kcont s p s' p' c : KW c -> SB.k_p c = p -> 0 <= p <= Zlength s ->
  SB.blen (SB.kbuf c) = Zlength s -> skipn (Z.to_nat p) (bytes s) = skipn (Z.to_nat p) (SB.kbuf c) ->
  BCont s s' p p' -> 0 <= p' <= Zlength s' ->
  exists c', SB.KStar c c' /\ SB.k_p c' = p' /\ SB.k_q c' = SB.k_q c /\ SB.k_sz c' = SB.k_sz c /\
    SB.k_out c' = SB.k_out c /\ SB.blen (SB.kbuf c') = Zlength s' /\
    skipn (Z.to_nat p') (bytes s') = skipn (Z.to_nat p') (SB.kbuf c') /\ KW c'.
Proof.
  intros Hw Ep Hp Hl Hb B Hp'. destruct B as [more Es Ep'|Ep0 Ep'].
  - set (c' := SB.KC (SB.k_w c ++ bytes more) (SB.k_d c) (SB.k_p c) (SB.k_q c) (SB.k_sz c) (SB.k_out c)).
    assert (St : SB.KStar c c') by exact (SB.kstar_one _ _ (SB.KRead c (bytes more) (bytes_ok_bytes more))).
    exists c'. split; [exact St|].
    destruct (win_more (SB.k_w c) (SB.k_d c) p s more Hw Hp Hl Hb) as (L' & B').
    unfold SB.kbuf. cbn [SB.k_p SB.k_q SB.k_sz SB.k_out SB.k_d SB.k_w c']. subst s' p'.
    split; [exact Ep|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact L'|]. split; [exact B'|exact (kstar_kw _ _ St Hw)].
  - assert (R : SB.k_p c = SB.blen (SB.kbuf c)) by lia.
    set (c1 := SB.KC (SB.k_w c) (SB.k_d c + SB.k_p c) 0 (SB.k_q c) (SB.k_sz c) (SB.k_out c)).
    set (c' := SB.KC (SB.k_w c ++ bytes s') (SB.k_d c + SB.k_p c) 0 (SB.k_q c) (SB.k_sz c) (SB.k_out c)).
    assert (St : SB.KStar c c').
    { apply (SB.KS1 _ c1); [exact (SB.KReset c R)|].
      exact (SB.kstar_one _ _ (SB.KRead c1 (bytes s') (bytes_ok_bytes s'))). }
    assert (Ew : SB.kbuf c' = bytes s').
    { unfold SB.kbuf, c'. cbn [SB.k_w SB.k_d]. rewrite R. exact (win_fresh _ _ _ Hw). }
    exists c'. split; [exact St|]. rewrite Ew. cbn [SB.k_p SB.k_q SB.k_sz SB.k_out c'].
    split; [lia|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact (blen_bytes _)|]. split; [reflexivity|exact (kstar_kw _ _ St Hw)].
Qed.

(** A call that returns NGX_AGAIN leaves a well-formed parser state. *)
Lemma kfinal_again cmbs : forall n st st', (kfuel st <= n)%nat -> kok st -> kbok st ->
  kfinal cmbs st = KAgain st' -> cwf (k_q st') (k_sz st').
Proof.
  induction n as [|n IH]; intros st st' Hn Hk Hb H.
  { destruct Hk as [Hp _]. unfold kfuel in Hn. lia. }
  destruct (kfinal_step cmbs st Hk Hb) as [_ Hs].
  destruct (kstep cmbs st) as [o|st1] eqn:E.
  - rewrite Hs in H. subst o. pose proof Hk as [Hp Hw].
    pose proof (pc_facts (k_s st) (k_pos st) (k_q st) (k_sz st) Hp Hw) as (_ & _ & _ & _ & FAG & _).
    unfold kstep in E. set (r := pc (k_s st) (k_pos st) (k_q st) (k_sz st)) in *.
    destruct (r_rc r =? NGX_OK).
    { destruct (k_ok _ _) as [[[?|?]|?]|]; try discriminate E; injection E as E'; discriminate E'. }
    destruct (r_rc r =? NGX_DONE) eqn:E2.
    { destruct (alloc _) as [[|] ?]; injection E as E'; discriminate E'. }
    destruct (r_rc r =? NGX_AGAIN) eqn:E3; [|injection E as E'; discriminate E'].
    injection E as <-. apply Z.eqb_eq in E3.
    destruct (FAG E3) as (_ & Hw' & _). exact Hw'.
  - rewrite Hs in H.
    pose proof (kstep_progress cmbs st st1 Hk Hb E) as (Hk1 & Hlt & Hl).
    pose proof (kstep_kbok cmbs st st1 Hk Hb E) as Hb1.
    apply (IH st1 st'); auto. unfold kfuel in *. pose proof Hk1 as [Hp1 _]. lia.
Qed.

(** One call's input: the buffer, [b->pos], and what the projection does
    not look at ([ctx->length], [content_length_n], the allocations). *)
Record kin := KI { ki_s : list byte; ki_pos : Z; ki_len : val; ki_cln : Z; ki_or : list bool }.

Definition kres (cmbs : Z) (q : cst) (sz : Z) (x : kin) : kout :=
  kfinal cmbs (mkck (ki_s x) (ki_pos x) q sz (ki_len x) (ki_cln x) None [] (ki_or x) [] false).

(** Calls of the filter on one body, the parser state passed in
    [*rb->chunked] from each to the next: all but the last return NGX_AGAIN
    and the next is given a [BCont] buffer; the last returns NGX_DONE.
    [out] is the data passed on. *)
Inductive KCalls (cmbs : Z) : cst -> Z -> list kin -> list Z -> Prop :=
  | KC_last q sz x st :
      0 <= ki_pos x <= Zlength (ki_s x) -> kres cmbs q sz x = KDone st ->
      KCalls cmbs q sz [x] (flat (k_s st) (k_outs st))
  | KC_more q sz x y rest st out :
      0 <= ki_pos x <= Zlength (ki_s x) -> kres cmbs q sz x = KAgain st ->
      BCont (k_s st) (ki_s y) (k_pos st) (ki_pos y) ->
      KCalls cmbs (k_q st) (k_sz st) (y :: rest) out ->
      KCalls cmbs q sz (x :: y :: rest) (flat (k_s st) (k_outs st) ++ out).

(** CH08: the calls are one run of the caller to its NGX_DONE. *)
Theorem kcalls_proj cmbs : forall q sz calls out, KCalls cmbs q sz calls out -> cwf q sz ->
  forall c x, hd_error calls = Some x -> KW c ->
  SB.k_p c = ki_pos x -> SB.k_q c = q -> SB.k_sz c = sz -> SB.blen (SB.kbuf c) = Zlength (ki_s x) ->
  skipn (Z.to_nat (ki_pos x)) (bytes (ki_s x)) = skipn (Z.to_nat (ki_pos x)) (SB.kbuf c) ->
  exists c' kb sz1, SB.KStar c c' /\ SB.kcall c' = ODone kb sz1 /\ SB.k_out c' = SB.k_out c ++ out.
Proof.
  induction 1 as [q sz x st Hp D|q sz x y rest st out Hp D B _ IH]; intros Hw c x0 Hx Kw E1 E2 E3 E4 E5;
    injection Hx as <-.
  - destruct (kfinal_proj cmbs (ki_s x) (ki_pos x) q sz (ki_len x) (ki_cln x) (ki_or x) c Hp Hw E1 E2 E3 E4 E5)
      as (c' & St & O). unfold kres in D. rewrite D in O. destruct O as (Eo & kb & sz1 & Dn & _).
    exists c', kb, sz1. split; [exact St|]. split; [exact Dn|]. exact Eo.
  - destruct (kfinal_proj cmbs (ki_s x) (ki_pos x) q sz (ki_len x) (ki_cln x) (ki_or x) c Hp Hw E1 E2 E3 E4 E5)
      as (c1 & St1 & O). unfold kres in D. rewrite D in O. cbn [kst'] in O.
    destruct O as (Eo & R & Hend). destruct R as (R1 & R2 & R3 & R4 & R5 & _ & _).
    assert (Hk0 : kok (mkck (ki_s x) (ki_pos x) q sz (ki_len x) (ki_cln x) None [] (ki_or x) [] false))
      by (split; assumption).
    assert (Hb0 : kbok (mkck (ki_s x) (ki_pos x) q sz (ki_len x) (ki_cln x) None [] (ki_or x) [] false))
      by (intros bl Eb; discriminate Eb).
    pose proof (kfinal_again cmbs _ _ st (le_n _) Hk0 Hb0 D) as Hw1.
    pose proof (kstar_kw _ _ St1 Kw) as Kw1.
    assert (Hp1 : 0 <= k_pos st <= Zlength (k_s st)) by (rewrite <- R1, Hend, R4; pose proof (Zlength_nonneg (k_s st)); lia).
    assert (Hy : 0 <= ki_pos y <= Zlength (ki_s y)).
    { destruct B as [more Es Ep|Ep0 Ep]; [rewrite Es, Ep, Zlength_app; pose proof (Zlength_nonneg more); lia|].
      rewrite Ep. pose proof (Zlength_nonneg (ki_s y)). lia. }
    destruct (kcont (k_s st) (k_pos st) (ki_s y) (ki_pos y) c1 Kw1 R1 Hp1 R4 R5 B Hy)
      as (c2 & St2 & P2 & Q2 & Z2 & O2 & L2 & B2 & Kw2).
    destruct (IH Hw1 c2 y eq_refl Kw2 P2 ltac:(rewrite Q2; exact R2) ltac:(rewrite Z2; exact R3) L2 B2)
      as (c' & kb & sz1 & St' & Dn & O').
    exists c', kb, sz1. split; [exact (SB.kstar_trans _ _ _ St1 (SB.kstar_trans _ _ _ St2 St'))|].
    split; [exact Dn|]. rewrite O', O2, Eo, app_assoc. reflexivity.
Qed.
