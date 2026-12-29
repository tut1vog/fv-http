(** * IV963 and IV966, the part of the protocol (file DeltaSide): one
      connection, open or closed by its server

    [DeltaDuo] lets an execution of HF-X grow along the counts of an open
    connection, and [DeltaShut] along those of one that the server closed.
    [Side sh ce l n] is both: the execution [l] has the count [n]; [sh]: the
    server has closed its side; [ce]: the client has seen that.

    - [side_start], [side_on], [side_shuts], [side_ends]: from the start,
      through each later count, and through the two closings, always by
      events after those that are there;
    - [side_more]: for longer lists of requests and responses;
    - [side_shows]: what such an execution has, in the terms of HF-X: octets
      written and arrived on each side, messages taken, generated and read
      with their numbers and places, and which ends were closed or seen.

    No implementation is mentioned.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Mono Server SpRun Response RRole HFContext HFClientRead HFOctets HFServerRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QAFrame QARead QABound QAPace.
From IVDelta Require Import DeltaDuo DeltaShut.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition Side (cd : ccfg) (sd : scfg) (qs : list (request * bytes)) (hd : request * bytes -> nat) (es : list itm) (sh ce : bool) (l : list xev) (n : duo) : Prop :=
  if sh then Shut_at cd sd qs hd es l ce n else exists g b x y, l = erase g /\ At cd sd qs hd es g b x y n.
(** The server closed; and the client saw that. *)
Definition Closes (l : list xev) : Prop := s_write (snd (replay l)) = WShut.
Definition Sees (l : list xev) : Prop := c_end (fst (replay l)) = EFin.

Theorem side_start cd sd qs hd es ce : Side cd sd qs hd es false ce [] none.
Proof. exists [], jf, 0, 0. split; [reflexivity|]. apply lead_start. Qed.
Theorem side_more cd sd qs hd es q2 e2 sh ce l n : Side cd sd qs hd es sh ce l n -> Side cd sd (qs ++ q2) hd (es ++ e2) sh ce l n.
Proof. destruct sh; [apply shut_more|]. intros (g & b & x & y & E & A). exists g, b, x, y. split; [exact E|apply at_more; exact A]. Qed.

Section SIDE.
Variables (cd : ccfg) (sd : scfg) (qs : list (request * bytes)) (hd : request * bytes -> nat) (es : list itm).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (Lv : k_lv sd = Must).
Hypotheses (Hq : Asks sd qs hd) (He : Says qs es).
Local Abbreviation Sd := (Side cd sd qs hd es).
(** What may lie between two counts. *)
Definition Next (sh ce : bool) (n n' : duo) : Prop := if sh then Quiet qs es ce n n' else Before es n n'.
Theorem side_on sh ce l n n' : Sd sh ce l n -> Fits qs hd es n -> Fits qs hd es n' -> Next sh ce n n' -> exists l', Sd sh ce (l ++ l') n'.
Proof.
  destruct sh; cbn [Next Side].
  - intros A _ [F1 _ _ _ _ _ F7] Q. eapply shut_on; eassumption.
  - intros (g & b & x & y & -> & A) F F' B. destruct (lead cd sd qs hd es P1 P2 Lv Hq He g b x y n n' A F F' B) as (g' & b' & x' & y' & A'). exists (erase g'), (g ++ g'), b', x', y'. split; [symmetry; apply erase_app|exact A'].
Qed.
Theorem side_shuts ce l n : Sd false ce l n -> Sd true false (l ++ [XsShut]) n.
Proof. intros (g & b & x & y & -> & A). eapply shut_now; eassumption. Qed.
Theorem side_ends l n : Sd true false l n -> u_ar n = u_wr n -> Sd true true (l ++ [XcEnd EFin]) n.
Proof. apply end_now; assumption. Qed.
Lemma front_len {T : Type} (l : list T) n : n <= len l -> len (firstn n l) = n. Proof. intros. rewrite length_firstn. lia. Qed.
Theorem side_shows sh ce l n : Sd sh ce l n -> XRun cd sd l (replay l) /\
  (outs ToServer l = firstn (u_sent n) (TT qs) /\ ins ToServer l = firstn (u_in n) (TT qs)) /\
  (outs ToClient l = firstn (u_wr n) (RR es) /\ ins ToClient l = firstn (u_ar n) (RR es)) /\
  (takes l = map (tk_ qs) (num (firstn (u_done n) qs)) /\ gens l = map (ri_ es) (num (firstn (u_gen n) es)) /\ reads_in l = map (rd_ es) (num (firstn (u_rd n) es))) /\
  (Closes l <-> sh = true) /\ (Sees l <-> sh = true /\ ce = true).
Proof.
  unfold Closes, Sees. destruct sh; cbn [Side].
  - intros (m & d & V & (P & (_ & T2 & T3 & T4))). pose proof (xrun_state _ _ _ _ P) as Eb. rewrite <- Eb. split; [exact P|].
    rewrite <- (outs_state ToServer _ _ _ _ P), <- (ins_state ToServer _ _ _ _ P), <- (outs_state ToClient _ _ _ _ P), <- (ins_state ToClient _ _ _ _ P). destruct ce; cbn; repeat split; auto; try discriminate; intros (_ & X); discriminate X.
  - intros (g & b & x & y & -> & (m & d & -> & V & (P & [_ T2 T3 T4 _]) & _)). apply pace_erase, QARead.run_std in P. pose proof (xrun_state _ _ _ _ P) as Eb. rewrite <- Eb. split; [exact P|].
    rewrite <- (outs_state ToServer _ _ _ _ P), <- (ins_state ToServer _ _ _ _ P), <- (outs_state ToClient _ _ _ _ P), <- (ins_state ToClient _ _ _ _ P). cbn. repeat split; auto; try discriminate; try (intros (X & _); discriminate X). destruct (DeltaDuo.shut es (u_gen n)); discriminate.
Qed.
End SIDE.
