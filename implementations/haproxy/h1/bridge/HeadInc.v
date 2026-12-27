(** * IV295, IV297: the premises about HAProxy's header calls, for the semantics of [MachInc]

    [conformance/HapHF.v] and [lifecycle/] speak of stages [C] that can be
    called again ([HapInc.istages]).  For the label machine's, [mach_inc]:

    - [mach_inc_reads], [mach_inc_flags]: [HeadReads (whole0 C)] and
      [HeadFlags (whole0 C)], from [HeadMain];
    - [mach_init]: the first state of the parser is the one that
      [h1m_init_req] and [h1s_new] write ([HapNext.InitOk]);
    - [mach_inc_stops]: [HeadStop.HeadStops], from [MachStop]: how far a
      waiting parser has looked.  It is not part of [mach_premises].

    With [MachInc.mach_inc_ok] and [MachCatch.mach_quiet_ok] these are all
    the premises that those files have about the stages
    ([mach_premises]). *)
From Stdlib Require Import List ZArith NArith Lia Bool.
From FvHttp Require Import Bytes.
From compcert Require Import Coqlib Integers.
From FvH1 Require Import MachStage MachInc MachCatch.
From HapFV Require Import HapOct HapState HapInc HapDemuxSem.
From FvHapBridge Require Import HeadSpec HeadStop HapNext.
From FvH1B Require Import HeadHd HeadMain MachStop.
Import ListNotations.
Local Open Scope Z_scope.

Section INC.
Variables (g : mcfg) (P : mpost).
Hypothesis OK : mcfg_ok g.
Hypothesis RD : CcRead (m_cc g).
Hypothesis PR : PostRead P.

Lemma first_call (c x : bytes) r : st_head (whole0 int (mach_inc g P)) (c ++ x) r -> (exists n st fl len l hs, r = HrDone n st fl len l hs) -> st_head (mach_stages (set_fl g FL0) P) (c ++ x) r.
Proof.
  intros (y & H) (n & st & fl & len & l & hs & ->). cbn [st_head mach_stages is_parse mach_inc is_first sv_keep] in *. unfold mparse in H. destruct (c ++ x) as [|a w] eqn:E; [destruct H as (H & _); discriminate H|].
  apply mach_head_ne; [discriminate|]. destruct H as (n1 & n2 & H & _). exists n1, n2. exact H.
Qed.
Theorem mach_inc_reads : HeadReads (whole0 int (mach_inc g P)).
Proof.
  intros c x st fl len l hs H Hn. apply (mach_reads (set_fl g FL0) P (set_fl_ok g FL0 OK fl_ok0) RD PR c x st fl len l hs); [|exact Hn].
  apply first_call; [exact H|do 6 eexists; reflexivity].
Qed.
(** IV316: a new request's first call finds no flag of the last one. *)
Theorem mach_inc_flags : HeadFlags (whole0 int (mach_inc g P)).
Proof.
  intros c x st fl len l hs H Hn N. apply (mach_flags (set_fl g FL0) P (set_fl_ok g FL0 OK fl_ok0) RD PR eq_refl eq_refl c x st fl len l hs); [|exact Hn|exact N].
  apply first_call; [exact H|do 6 eexists; reflexivity].
Qed.

Lemma n_fl_inj a b : n_fl a = n_fl b -> a = b.
Proof.
  unfold n_fl. intros E. pose proof (Int.unsigned_range a). pose proof (Int.unsigned_range b). apply Z2N.inj in E; [|lia|lia].
  rewrite <- (Int.repr_unsigned a), <- (Int.repr_unsigned b), E. reflexivity.
Qed.
Theorem mach_init : InitOk int (mach_inc g P) n_fl.
Proof. constructor; try reflexivity. intros k E. apply n_fl_inj. exact E. Qed.

(** IV-X-D2, IV-O411: a waiting call has not looked past an empty line.
    [m_fl g = FL0] as in [MachCatch.mach_catchup]: a request begins with no
    flag, and so does [mach_inc]. *)
Theorem mach_inc_stops : m_fl g = FL0 -> HeadStops int (mach_inc g P) Kq0.
Proof. intros Fl h s c r X Y Q E C1 C2 El. exact (mach_stops g P OK Fl h s c r X Y Q E C1 C2 El). Qed.

Theorem mach_premises : let C := mach_inc g P in IncOk int fl_ok C /\ QuietOk int fl_ok C Kq0 /\ InitOk int C n_fl /\ HeadReads (whole0 int C) /\ HeadFlags (whole0 int C).
Proof. split; [exact (mach_inc_ok g P OK)|]. split; [exact (mach_quiet_ok g P)|]. split; [exact mach_init|]. split; [exact mach_inc_reads|exact mach_inc_flags]. Qed.
End INC.
