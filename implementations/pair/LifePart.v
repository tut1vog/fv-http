(** * DELTA-D2-C2-B (file LifePart): a response that is given in part (D2-36)

    Of a response there are four lengths, and each has its own holder: what the
    program has made ([NgxFacts.texts] of [s_resp]), what it has given to the
    system ([wrote]), what has arrived at the other system ([arrived]), and what
    the program there has read ([took]).

    - [ladder]: each is no more than the one before;
    - [end_fixed], [told_fixed]: behind an end nothing is written any more, so a
      response that was in part stays so; and the one who finds the end has all
      that there will ever be;
    - [cut_marks]: when nginx gives up an attempt in the body of a response, it
      marks that response as cut, and writes nothing: no octet says so to the
      client;
    - [one_hop]: nginx ends its sending to a client and gives up a connection to
      an origin in two steps, never in one; so neither end tells of the other.

    That the client can not take a part for the whole, if the length was given,
    is [WholeLined] and [JoinLined].  A response that only the end of the
    connection delimits has no such mark; none of the origins here sends one.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
Module NB := DMNginx.NgxChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TryConn TcpLine TcpWorld TcpFacts TcpLift LifeWorld LifeEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Module W := DMNgxProxy.NgxProxyWide.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

Lemma moves_text cd n n' : XL.moves cd n n' -> NgxFacts.Text n -> NgxFacts.Text n'.
Proof. intros [S|h b u A|x u A]; [exact (NgxFacts.side_text _ _ _ S)|exact (NgxFacts.answer_text _ _ _ _ _ A)|exact (XF.piece_text _ _ _ _ A)]. Qed.
Lemma answer9_text b u n n' : W.answer9 b u n n' -> NgxFacts.Text n -> NgxFacts.Text n'.
Proof.
  intros A (T & Q). destruct A. unfold NgxFacts.Text, NgxFacts.waits in *. cbn [a D.s_cur D.s_out D.s_wire D.s_resp D.o_rest D.o_sent] in *. specialize (Q eq_refl). rewrite Q, app_nil_r in T. split; [|discriminate].
  unfold NgxFacts.texts in *. rewrite map_app, concat_app. rewrite T. cbn. apply app_eq_nil in Q as (-> & _). now rewrite app_nil_r.
Qed.
Section WORLD.
Context {Tm : times}.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).

(** ** Made, written, arrived, read *)
Definition made (n : D.st) : nat := len (NgxFacts.texts (D.s_resp n)).
Lemma pool_text s : brun cd1 (zs hostv) s -> forall k, NgxFacts.Text (q_n (m_cl s k)).
Proof.
  induction 1 as [|s k p' _ IH S _]; intros j; [exact NgxFacts.text0|]. destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; apply IH]. rewrite after_at. cbn [q_n]. specialize (IH k). change (q_n (m_cl s k)) with (X.p_n (as_one s k)) in IH. revert IH. generalize dependent (as_one s k). intros p S T.
  destruct S as [W _|n' C ->]; [|eapply NgxChunk.chunk_text; eassumption].
  destruct W as [s1 s2 S _|n n' cs sr L _|n cs sr a b _ _ _ _ _|n n' cs sr Ni|n n' cs sr no x1 p0 i c0 u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f A|n n' cs sr _ (m & r & A & _)|n n' cs sr no x1 p0 i c0 u _ _ (m & r & A & _)|n n' cs sr no x1 p0 _ (m & r & A & _)]; cbn [X.p_n] in *;
    try exact (answer9_text _ _ _ _ A T).
  - destruct (XL.pstep_moves _ _ _ _ S) as [->|M]; [exact T|exact (moves_text _ _ _ M T)].
  - exact (NgxRefuse.last_text _ _ _ L T).
  - exact T.
  - destruct Ni. exact T.
Qed.
Theorem ladder h M n : Lhist h M -> n <= M ->
  (forall k, took (l_w (h n)) (Dn k) Front <= arrived (h n) (Dn k) Back /\ arrived (h n) (Dn k) Back <= wrote (l_w (h n)) (Dn k) Back /\ wrote (l_w (h n)) (Dn k) Back <= made (side_o (l_w (h n)) k)) /\
  (forall c, took (l_w (h n)) (Up c) Front <= arrived (h n) (Up c) Back /\ arrived (h n) (Up c) Back <= wrote (l_w (h n)) (Up c) Back /\ wrote (l_w (h n)) (Up c) Back <= made (o_or (l_w (h n)) c)).
Proof.
  intros H L. destruct (under_all _ _ _ _ _ _ n H L) as [F _ B _ _].
  split; intros i; (split; [exact (fi_read _ F _ Front)|]; split; [exact (fi_in _ F _ _)|]); cbn [wrote]; unfold made.
  - destruct (pool_text _ (bo_px _ _ _ _ B) i) as (T & _). change (w_px (shown (l_w (h n)))) with (o_px (l_w (h n))) in T. unfold side_o. rewrite T, length_app. lia.
  - pose proof (NB.body_text _ _ (bo_or _ _ _ _ B i)) as T. change (w_or (shown (l_w (h n)))) with (o_or (l_w (h n))) in T. rewrite T, length_app. lia.
Qed.

(** ** Behind an end *)
Theorem end_fixed h M i s n m : Lhist h M -> n <= m -> m <= M -> quit (l_w (h n)) i s = true -> quit (l_w (h m)) i s = true /\ wrote (l_w (h m)) i s = wrote (l_w (h n)) i s /\ arrived (h m) i s <= wrote (l_w (h n)) i s.
Proof.
  intros H L Lm Q. assert (A : quit (l_w (h m)) i s = true /\ wrote (l_w (h m)) i s = wrote (l_w (h n)) i s).
  { induction L as [|m L IH]; [auto|]. destruct (IH ltac:(lia)) as (Q1 & W1). destruct (Hist.hi_step _ _ _ _ H m Lm) as [j t d _|j _|j d _ _ _ _|j _ _ _|w' N S La _]; cbn [l_w]; auto. split; [exact (quit_stays _ _ _ _ _ _ _ _ S Q1)|]. destruct (la_write _ _ La i s) as [->|(Q2 & _)]; [exact W1|congruence]. }
  destruct A as (A & B). do 2 (split; [assumption|]). rewrite <- B. exact (fi_in _ (fit_all _ _ _ _ _ _ m H Lm) i s).
Qed.
Theorem told_fixed h M i s n m : Lhist h M -> n <= m -> m <= M -> told (h n) i s = Some Fin -> arrived (h n) i s = wrote (l_w (h n)) i s /\ arrived (h m) i s = arrived (h n) i s.
Proof.
  intros H L Lm T. destruct (fi_fin _ (fit_all _ _ _ _ _ _ n H ltac:(lia)) i s T) as (Q & A). split; [exact A|]. destruct (end_fixed _ _ _ _ _ _ H L Lm Q) as (_ & _ & B). pose proof (lt_in _ _ (later_all _ _ _ _ _ _ _ _ H L Lm) i s). lia.
Qed.

(** ** What a cut writes *)
Theorem cut_marks w w' k c : brun cd1 (zs hostv) (o_px w) -> Step w w' -> Ends w w' k c -> fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = FCut ->
  (exists a e e', D.s_resp (side_o w k) = a ++ [e] /\ D.s_resp (side_o w' k) = a ++ [e'] /\ D.e_upto e = D.Open /\ D.e_upto e' = D.Cut /\ D.e_text e' = D.e_text e /\ D.e_no e' = D.e_no e) /\ wrote w' (Dn k) Back = wrote w (Dn k) Back /\ quit w' (Dn k) Back = quit w (Dn k) Back.
Proof.
  intros R S E F. destruct (TcpFail.ends_who _ _ _ _ _ _ _ _ S E) as (p' & P & -> & T' & Aa). destruct E as (T & _). unfold tx_of in T. cbn [o_px] in F. rewrite Aa in F.
  assert (Fi : FineAt (as_one (o_px w) k) c). { destruct (fine_at _ _ w k c (pool_fine _ _ _ R) R) as [(j & N & Tj)|Q]; [destruct (N (body_single _ _ _ R _ _ _ Tj T))|exact Q]. }
  cbn [wrote quit]. unfold side_o. cbn [o_px]. rewrite after_at. cbn [q_n]. change (q_n (m_cl (o_px w) k)) with (X.p_n (as_one (o_px w) k)). change (q_tx (m_cl (o_px w) k)) with (X.p_tx (as_one (o_px w) k)) in T. clear Aa S R. revert P T T' F Fi. generalize (as_one (o_px w) k). intros p P T T' F Fi.
  destruct P as [W0 _|n' _ ->]; [destruct W0 as [s1 s2 S _|n n' cs sr _ _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p0 i c0 u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f _|n n' cs sr _ _|n n' cs sr no x1 p0 i c0 u _ _ _|n n' cs sr no x1 p0 _ _]|]; cbn [X.p_tx X.p_n X.p_cs] in *; try discriminate T; try congruence; try (unfold fate_of in F; cbn [X.p_tx X.t_ph X.p_n] in F; destruct (D.s_shut _); discriminate F); try (destruct (X.over f); discriminate T').
  destruct S; cbn [X.p_tx X.p_n X.p_cs] in *; try discriminate T; try discriminate T'; try congruence; try (unfold fate_of in F; cbn [X.p_tx X.t_ph X.p_n] in F; try discriminate F; destruct (D.s_shut _); discriminate F); try (cbn in T, T'; congruence); try (match type of T' with context [X.over ?g] => destruct (X.over g); discriminate T' end).
  - (* its end *) exfalso. cbn in T. injection T as ->. pose proof (fc_on _ _ _ (Fi u H) _ eq_refl eq_refl) as O. unfold XL.On in O. cbn [X.t_ph] in O. destruct O as (_ & _ & l & r & El & _ & Er & _).
    unfold fate_of in F. cbn [X.p_tx X.t_ph X.p_n X.p_cs] in F. destruct (D.s_shut n); [discriminate F|]. unfold last_ended in F. rewrite (XF.setn_at _ _ _ _ H) in F. cbn [X.closed X.reads X.u_rd] in F. rewrite El, XF.fin_snoc, rev_app_distr, Er in F. discriminate F.
  - (* cut *) match goal with Q : X.piece _ _ _ _ |- _ => destruct Q end. cbn. split; [|auto]. do 3 eexists. split; [reflexivity|]. split; [reflexivity|]. cbn. rewrite app_nil_r. auto.
  - (* the client is gone *) unfold fate_of in F. cbn [X.p_tx X.p_n] in F. match goal with Q : D.s_shut n = true |- _ => rewrite Q in F end. destruct (X.t_ph t); discriminate F.
Qed.

(** ** One connection at a time *)
Lemma quiet_answer h b u n n' : D.answer h b u n n' -> no_more n' = no_more n. Proof. intros A. destruct A. reflexivity. Qed.
Lemma quiet_piece x u n n' : X.piece x u n n' -> no_more n' = no_more n. Proof. intros A. destruct A. reflexivity. Qed.
Theorem one_hop p p' : Y.pbody cd1 (zs hostv) p p' -> no_more (X.p_n p) = false -> no_more (X.p_n p') = true -> X.p_cs p' = X.p_cs p /\ X.p_tx p' = X.p_tx p.
Proof.
  intros S A B. destruct S as [W0 _|n' _ ->]; [destruct W0 as [s1 s2 S _|n n' cs sr L _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p0 i c0 u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f An|n n' cs sr _ _|n n' cs sr no x1 p0 i c0 u _ _ (m & r & An & _)|n n' cs sr no x1 p0 _ (m & r & An & _)]|]; cbn [X.p_n X.p_cs X.p_tx] in *; auto; try (exfalso; destruct An; unfold no_more in *; cbn in *; congruence).
  destruct S; cbn [X.p_n X.p_cs X.p_tx] in *; auto; try congruence; exfalso;
    repeat match goal with Q : X.own _ _ |- _ => destruct Q as (? & ? & ? & ? & Q & _) end;
    try match goal with Q : D.answer _ _ _ _ _ |- _ => rewrite (quiet_answer _ _ _ _ _ Q) in B; congruence end;
    try match goal with Q : X.piece _ _ _ _ |- _ => rewrite (quiet_piece _ _ _ _ Q) in B; congruence end.
  destruct (X.over f').
  - match goal with Q : X.piece _ _ _ _ |- _ => rewrite (quiet_piece _ _ _ _ Q) in B; congruence end.
  - match goal with Q : _ \/ _ |- _ => destruct Q as [(_ & ->)|(_ & Q)]; [congruence|rewrite (quiet_piece _ _ _ _ Q) in B; congruence] end.
Qed.
End WORLD.
