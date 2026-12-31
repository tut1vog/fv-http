(** * IV1405, IV1406 (file OneRead): what a reading end has, at any moment

    [OneLine.Reading_end] asks how many responses were read to their end, and
    how far the next one was read before anything else happened to it.

    - [reading_end] (IV1405): it is enough that at each moment those before a
      number [cn k] are whole, that nothing is read behind it, and that of
      number [cn k] there is one part at most;
    - [client_end] (IV1406): so it is of each client on its own connection,
      whichever connections the proxy has got the responses from.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn JoinLined ClientTold PageAfter WideLined PartNgx OneLine.
From IVPair Require PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.

Section READ.
Variables (n : nat -> D.st) (M : nat) (Rd : nat -> nat -> nat -> nat -> CommFacts.grade -> bool -> Prop) (cn : nat -> nat).
Hypothesis Sh : forall k, k < M -> Shows (n k) (n (S k)).
Hypothesis Of : forall k i a z g fin, k <= M -> Rd k i a z g fin -> exists e, nth_error (D.s_resp (n k)) i = Some e /\ fin = D.e_final e /\ a = upto (D.s_resp (n k)) i /\ z <= upto (D.s_resp (n k)) (S i) /\ z <= len (D.s_wire (n k)) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto (D.s_resp (n k)) (S i)).
Hypotheses (Up : forall k, k <= M -> cn k <= cn M) (Fu : forall k i a z fin, k <= M -> Rd k i a z Complete fin -> i < cn k) (Ea : forall i, i < cn M -> exists a z fin, Rd M i a z Complete fin) (Pa : forall k i a z g fin, k <= M -> Rd k i a z g fin -> i <= cn k).
Hypotheses (Dc : forall k, k <= M -> (exists z f a g, Rd k (cn k) a z g f /\ a < z) \/ ~ exists z f a g, Rd k (cn k) a z g f /\ a < z) (One : forall k a z g f a' z' g' f', k <= M -> Rd k (cn k) a z g f -> Rd k (cn k) a' z' g' f' -> z = z').
(** IV1405 *)
Theorem reading_end : exists pa, Reading_end n M Rd (cn M) pa.
Proof.
  destruct (farthest (fun k z f => k <= M /\ cn k = cn M /\ exists a g, Rd k (cn M) a z g f /\ a < z) M) as (pa & A & B).
  - intros k K. destruct (Nat.eq_dec (cn k) (cn M)) as [En|Ne]; [|right; intros (z & f & _ & Q & _); contradiction]. destruct (Dc k K) as [(z & f & a & g & Q)|N]; [left; exists z, f; rewrite <- En; eauto 6|].
    right. intros (z & f & _ & _ & a & g & Q). apply N. rewrite En. eauto 6.
  - intros k z f z' f' (K & En & a & g & Q & _) (_ & _ & a' & g' & Q' & _). rewrite <- En in Q, Q'. exact (One _ _ _ _ _ _ _ _ _ K Q Q').
  - intros k k' z f z' f' (K & _ & a & g & Q & _) (K' & _ & a' & g' & Q' & _). destruct (Of _ _ _ _ _ _ K Q) as (e & N & -> & _), (Of _ _ _ _ _ _ K' Q') as (e' & N' & -> & _).
    refine (proj2 (given_start n M Sh k k' (cn M) _ _ _ _ _ _ _ _ K K' _ _)); unfold resp_at; [rewrite N|rewrite N']; reflexivity.
  - exists pa. constructor; [exact Of| | | |].
    + intros k i a z fin K Q. pose proof (Fu _ _ _ _ _ K Q). pose proof (Up k K). lia.
    + intros i Li. destruct (Ea i Li) as (a & z & fin & Q). exists M, a, z, fin. auto.
    + intros k i a z g f K Q Lz. pose proof (Pa _ _ _ _ _ _ K Q). pose proof (Up k K). destruct (Nat.eq_dec i (cn M)) as [->|Ne]; [right; split; [reflexivity|]|left; lia]. apply (A k z f K). split; [exact K|]. split; [lia|]. eauto.
    + intros z f E. destruct (B z f E) as (k & K & _ & _ & a & g & Q & Lz). exists k, a, g. auto.
Qed.
End READ.

(** ** A client *)
Section STATE.
Variables (c : ccfg) (t : list xev) (k : cconn) (n : D.st).
Hypotheses (Rd : Reads t k n) (Ro : Rows n) (Tx : exists w, texts (D.s_resp n) = D.s_wire n ++ w) (Fu : PairInst.Full n) (Wt : exists done, c_sent k = done ++ c_wait k).
Lemma half_dec : (exists a z g fin, Halfway c k a z g fin) \/ ~ exists a z g fin, Halfway c k a z g fin.
Proof.
  assert (Dn : c_in k = [] \/ c_in k <> []) by (destruct (c_in k); [left; reflexivity|right; discriminate]). destruct Dn as [Z|Ne]; [right; intros (a & z & g & fin & q & os & v & mi & st & rs & fs & x1 & _ & Ne & _); contradiction|].
  destruct (seen_now _ _ _ Rd Ro Tx Wt Ne) as (e & q & os & _ & Ew & _ & full & code & Tf & _ & V). pose proof (client_says_ok (c_role c) (c_end k) (req_method q) (c_in k)) as Cs. destruct V as [(y & _ & -> & Ey)|(y & y1 & Ny & Ey & _)].
  - right. intros (a & z & g & fin & q' & os' & v & mi & st & rs & fs & x1 & Ew' & _ & Cs' & Hv & _). rewrite Ew in Ew'. injection Ew' as <- <-. rewrite Ey in Cs' at 1. destruct (read_whole _ _ _ _ _ Tf y _ Cs') as (r & ck & Q & _). destruct Hv; congruence.
  - destruct (headed_dec (c_in k)) as [(minor & st & rs & fs & x1 & Hd)|N]; [left|right; intros (a & z & g & fin & q' & os' & v & mi & st & rs & fs & x1 & _ & _ & _ & _ & _ & Hd & _); apply N; do 5 eexists; exact Hd].
    set (v := client_says _ _ _ _) in *. assert (Hv : v = CWait \/ v = CIncomplete) by exact (read_part _ _ _ _ _ Tf _ y _ Ey Ne Ny Cs). pose proof (rr_mode _ _ _ Rd) as Nm.
    assert (Cl : c_mode k = MClosed \/ c_mode k <> MClosed) by (destruct (c_mode k); auto; right; discriminate).
    assert (B : exists g, g = GivenUp /\ (v = CIncomplete \/ c_mode k = MClosed) \/ g = SoFar /\ v = CWait /\ c_mode k <> MClosed) by (destruct Hv as [Q|Q]; [destruct Cl as [Cl|Cl]; [exists GivenUp; auto|exists SoFar; auto]|exists GivenUp; auto]).
    destruct B as (g & B). do 2 eexists. exists g. eexists. exists q, os, v, minor, st, rs, fs, x1. repeat (split; [eassumption||reflexivity|]). exact B.
Qed.
Lemma took_of i a z g fin : took_msg c t k i a z g fin -> exists e, nth_error (D.s_resp n) i = Some e /\ fin = D.e_final e /\ a = upto (D.s_resp n) i /\ z <= upto (D.s_resp n) (S i) /\ z <= len (D.s_wire n) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto (D.s_resp n) (S i)).
Proof.
  intros T. destruct (took_is c t k n Rd Ro Tx Fu Wt i a z g fin T) as (e & Ee & Ff & Ea & _ & L1 & L2 & Q & _). exists e. pose proof (wire_made _ _ _ Rd Tx) as (L3 & _). repeat (split; [assumption||lia|]). exact Q.
Qed.
Lemma took_where i a z g fin : took_msg c t k i a z g fin -> i <= len (taken_of t) /\ (g = Complete -> i < len (taken_of t)) /\ (i = len (taken_of t) -> z = len (c_all k)).
Proof.
  intros [(-> & j & N)|(-> & Hf)].
  - assert (i < len (taken_of t)) by (apply nth_error_Some; congruence). repeat split; lia.
  - destruct (half_is c _ _ _ Rd Ro Tx Wt _ _ _ _ Hf) as (e & y & y1 & _ & _ & _ & _ & _ & Ez & _ & _ & _ & Ng & _). split; [apply le_n|]. split; [intros Q; contradiction|auto].
Qed.
End STATE.
Section CLIENT.
Variables (c : ccfg) (t : nat -> list xev) (kc : nat -> cconn) (n : nat -> D.st) (M : nat).
Hypotheses (Rd : forall k, k <= M -> Reads (t k) (kc k) (n k)) (Ro : forall k, k <= M -> Rows (n k)) (Tx : forall k, k <= M -> exists w, texts (D.s_resp (n k)) = D.s_wire (n k) ++ w) (Fu : forall k, k <= M -> PairInst.Full (n k)) (Wt : forall k, k <= M -> exists done, c_sent (kc k) = done ++ c_wait (kc k)).
Hypotheses (Sh : forall k, k < M -> Shows (n k) (n (S k))) (Go : forall k, k <= M -> len (taken_of (t k)) <= len (taken_of (t M))).
(** IV1406 *)
Theorem client_end : exists pa, Reading_end n M (fun k => took_msg c (t k) (kc k)) (len (taken_of (t M))) pa.
Proof.
  apply (reading_end n M _ (fun k => len (taken_of (t k))) Sh).
  - intros k i a z g fin K. exact (took_of c _ _ _ (Rd k K) (Ro k K) (Tx k K) (Fu k K) (Wt k K) i a z g fin).
  - exact Go.
  - intros k i a z fin K T. exact (proj1 (proj2 (took_where c _ _ _ (Rd k K) (Ro k K) (Tx k K) (Wt k K) _ _ _ _ _ T)) eq_refl).
  - intros i Li. destruct (nth_error (taken_of (t M)) i) as [[[[j a] z] fin]|] eqn:N; [|apply nth_error_None in N; lia]. exists a, z, fin. left. split; [reflexivity|]. eauto.
  - intros k i a z g fin K T. exact (proj1 (took_where c _ _ _ (Rd k K) (Ro k K) (Tx k K) (Wt k K) _ _ _ _ _ T)).
  - intros k K. destruct (half_dec c _ _ _ (Rd k K) (Ro k K) (Tx k K) (Wt k K)) as [(a & z & g & f & Hf)|N].
    + left. exists z, f, a, g. split; [right; auto|]. destruct (half_is c _ _ _ (Rd k K) (Ro k K) (Tx k K) (Wt k K) _ _ _ _ Hf) as (e & y & y1 & _ & _ & _ & _ & _ & _ & Lz & _). exact Lz.
    + right. intros (z & f & a & g & [(_ & j & Q)|(_ & Hf)] & _); [assert (len (taken_of (t k)) < len (taken_of (t k))) by (apply nth_error_Some; congruence); lia|apply N; eauto].
  - intros k a z g f a' z' g' f' K T T'. rewrite (proj2 (proj2 (took_where c _ _ _ (Rd k K) (Ro k K) (Tx k K) (Wt k K) _ _ _ _ _ T)) eq_refl). symmetry. exact (proj2 (proj2 (took_where c _ _ _ (Rd k K) (Ro k K) (Tx k K) (Wt k K) _ _ _ _ _ T')) eq_refl).
Qed.
End CLIENT.
