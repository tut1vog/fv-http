(** * SD-2.1-B (file TRTurn2): on HTTP/2 a server that keeps the rules
      never answers before it has read something of the request

    On HTTP/3 the stream of a request can be there before anything on it
    is read, and SD 2.0 takes an answer given then for one made for none
    ([TRMade3Ex.early_old]).  On HTTP/2 a stream that a client opens is
    there for the server when it reads HEADERS on it, and not before.  So
    this cannot come about with a server that behaves as
    [HFXH2Into.Behaves] says, whatever the client does: [behaves_turn].

    Server push is not in [HFXH2Unit.item]; a pushed response is on a
    stream on which no request is ever read, and none of this is of it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Accept HFXH2Into TRFreeTwo TRFreeRun.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition Read_on (t : list iev) (i : nat) (st : state) : Prop := (st = Idle /\ own i (took2 t true) = []) \/ st = Closed \/ had2 t i <> [].
Lemma took_snoc t e : took2 (t ++ [e]) true = took2 t true ++ frames_of (len (octets (iread Server t))) (iread Server [e]).
Proof. unfold took2. change (other (from_ true)) with Server. now rewrite iread_app, frames_app. Qed.
Lemma had_more t e i : had2 t i <> [] -> had2 (t ++ [e]) i <> [].
Proof.
  unfold had2. rewrite took_snoc, own_app. intros H E. destruct (mess_of true (own i (took2 t true))) as [|m l] eqn:Q; [now destruct H|].
  assert (Rw : Row 0 (own i (took2 t true) ++ own i (frames_of (len (octets (iread Server t))) (iread Server [e])))) by (rewrite <- own_app, <- took_snoc; apply rows_own, frames_rows; lia).
  destruct (mess_more true _ _ 0 0 m Rw ltac:(now rewrite Q)) as (m' & N & _). rewrite E in N. discriminate N.
Qed.
Lemma own_not i l : (forall a z k, ~ In (a, z, i, k) l) -> own i l = [].
Proof. intros H. destruct (own i l) as [|[[a z] k] r] eqn:Q; [reflexivity|]. destruct (H a z k). apply own_in. rewrite Q. now left. Qed.
(** What the book has of the other streams after a step on [i]. *)
Lemma view_other b i t j : j <> i -> view (write b i t) j = view b j \/ view (write b i t) j = Closed.
Proof.
  intros N. unfold write. cbn [view]. destruct (Nat.eqb_spec j i) as [E|_]; [now destruct N|]. destruct (_ && _); [|now left]. destruct (view b j); auto.
Qed.
Lemma turn_other t e j st st' : Read_on t j st -> own j (took2 (t ++ [e]) true) = own j (took2 t true) -> st' = st \/ st' = Closed -> Read_on (t ++ [e]) j st'.
Proof. intros [[-> E]|[->|H]] O [->| ->]; unfold Read_on, had2 in *; rewrite O; auto. Qed.
Lemma quiet_own t e j : iread Server [e] = [] -> own j (took2 (t ++ [e]) true) = own j (took2 t true).
Proof. intros E. rewrite took_snoc, E. cbn. now rewrite app_nil_r. Qed.
Lemma say_open st op t x : op_of x = Some op -> advance Server st Local op = Some t -> st <> Idle /\ st <> Closed.
Proof. intros O A. destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in O; try discriminate O; injection O as <-; destruct st; cbn in A; try discriminate A; split; discriminate. Qed.
Theorem behaves_reads pol limit t l : Behaves pol limit Server t l -> forall i, Read_on t i (view (p_book (l_peer l)) i).
Proof.
  induction 1 as [|t l pc k c x q B IH F Sz U Sp|t l pc k c x kept q B IH F Sz U Le|t l B IH|t l B IH|t l e B IH N]; intros j.
  - left. split; reflexivity.
  - assert (O : own j (took2 (t ++ [ISay Server (pc_text pc) x]) true) = own j (took2 t true)) by (apply quiet_own; reflexivity). cbn [l_peer]. destruct Sp as [_ Sp]. destruct x as [[i y]|]; [|subst q; exact (turn_other _ _ _ _ _ (IH j) O (or_introl eq_refl))].
    destruct Sp as [st (op & Op & A & _) _|g _ _]; [|exact (turn_other _ _ _ _ _ (IH j) O (or_introl eq_refl))]. cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N]; [|exact (turn_other _ _ _ _ _ (IH j) O (view_other _ _ _ _ N))].
    destruct (say_open _ _ _ _ Op A) as [N1 N2]. right. right. apply had_more. destruct (IH i) as [[E _]|[E|H]]; [now destruct N1|now destruct N2|exact H].
  - cbn [l_peer]. destruct Le as [_ Le].
    assert (Off_ : (forall a z kd, ~ In (a, z, j, kd) (frames_of (len (octets (iread Server t))) [(pc_text pc, x)])) -> own j (took2 (t ++ [IRead Server (pc_text pc) x kept]) true) = own j (took2 t true)).
    { intros H. rewrite took_snoc, own_app. change (iread Server [IRead Server (pc_text pc) x kept]) with [(pc_text pc, x)]. rewrite (own_not _ _ H). apply app_nil_r. }
    pose proof (framed_some _ _ F) as Ne.
    destruct x as [[i y]|].
    2: { destruct Le as [-> _]. refine (turn_other _ _ _ _ _ (IH j) (Off_ _) (or_introl eq_refl)). intros a z kd I. cbn in I. destruct (pc_text pc); exact I. }
    assert (Els : j <> i -> forall a z kd, ~ In (a, z, j, kd) (frames_of (len (octets (iread Server t))) [(pc_text pc, Some (i, y))])).
    { intros N a z kd I. cbn [frames_of] in I. destruct (pc_text pc) as [|b bs]; [exact I|]. destruct (kind_of (Some (i, y))) as [[i' k']|] eqn:K; [|exact I]. destruct I as [I|[]]. injection I as _ _ E _. subst i'. apply N.
      cbn in K. destruct y as [[[? | ?] ?|? ? ?|]| |]; try discriminate K; now injection K. }
    destruct Le as [st (op & Op & A & _)|Cl _|g E Ey _].
    + cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N]; [|exact (turn_other _ _ _ _ _ (IH j) (Off_ (Els N)) (view_other _ _ _ _ N))]. rewrite write_here.
      destruct (IH i) as [[E Z]|[E|H]]; [| |right; right; now apply had_more].
      * right. right. rewrite E in A. unfold had2. rewrite took_snoc, own_app, Z. cbn [app]. match goal with |- context [IRead Server _ _ ?kp] => change (iread Server [IRead Server (pc_text pc) (Some (i, y)) kp]) with [(pc_text pc, Some (i, y))] end. cbn [frames_of].
        destruct (pc_text pc) as [|b bs]; [now destruct Ne|]. destruct y as [[[f|pr] fs|f d z0|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; try discriminate A.
        cbn [kind_of]. unfold own. cbn [flat_map]. rewrite Nat.eqb_refl. cbn. destruct f; discriminate.
      * exfalso. rewrite E in A. destruct y as [[[f|pr] fs|f d z0|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; discriminate A.
    + destruct (Nat.eq_dec j i) as [->|N]; [right; now left|exact (turn_other _ _ _ _ _ (IH j) (Off_ (Els N)) (or_introl eq_refl))].
    + refine (turn_other _ _ _ _ _ (IH j) (Off_ _) (or_introl eq_refl)). intros a z kd I. subst y. cbn in I. destruct (pc_text pc); exact I.
  - refine (turn_other _ _ _ _ _ (IH j) (quiet_own _ _ _ _) (or_introl eq_refl)). reflexivity.
  - refine (turn_other _ _ _ _ _ (IH j) (quiet_own _ _ _ _) (or_introl eq_refl)). reflexivity.
  - refine (turn_other _ _ _ _ _ (IH j) (quiet_own _ _ _ _) (or_introl eq_refl)). destruct e as [| | |w tx x kp| | | |]; try reflexivity. cbn in N |- *. now rewrite N.
Qed.
Lemma behaves_front pol limit who a b l : Behaves pol limit who (a ++ b) l -> exists l0, Behaves pol limit who a l0.
Proof. revert l. induction b as [|e b IH] using rev_ind; intros l B; [rewrite app_nil_r in B; eauto|]. rewrite app_assoc in B. apply behaves_last in B as (l0 & B & _). eauto. Qed.
Theorem behaves_turn pol limit t l : Behaves pol limit Server t l -> In_turn2 t.
Proof.
  intros B m (t1 & (txt & x & k & t2 & -> & _ & K & _) & H). change (ISay Server txt x :: t2) with ([ISay Server txt x] ++ t2) in B. rewrite app_assoc in B. apply behaves_front in B as (l' & B). apply behaves_last in B as (l0 & B & D).
  pose proof (behaves_reads _ _ _ _ B (fst m)) as Q. cbn [Did] in D. rewrite is_end_same in D. destruct D as (pc & k0 & c & q & _ & _ & _ & _ & [_ Sp] & _).
  assert (Kx : exists y op, x = Some (fst m, y) /\ op_of y = Some op) by (destruct x as [[i [[[f|pr] fs|f d z|]| |g]]|]; cbn in K; try discriminate K; injection K as <- _; eexists _, _; split; reflexivity). destruct Kx as (y & op & -> & Op).
  destruct Sp as [st (op' & Op' & A & _) _|g _ E]; [|subst y; discriminate Op]. destruct (say_open _ _ _ _ Op' A) as [N1 N2]. destruct Q as [[E _]|[E|Q]]; [now destruct N1|now destruct N2|exact (Q H)].
Qed.
