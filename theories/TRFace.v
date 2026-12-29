(** * SD-2.0, the HTTP/1.1 instance: what others may cite (SD2-F09, SD2-F10)

    One client connection, any number of upstream ones, all HTTP/1.1, and
    any program between them; the rule by which requests are read may be
    another than HF's, on either side.  This file proves nothing new.  It
    writes the main statements out in full, so that a change of any of
    them, or of what they are about, is seen here; and next to them the
    executions that must stay on their side.

    [Secure] is the one to conclude safety from.  [SafeW] alone says that
    nothing is out of step, and not that enough is known.

    This is the older interface.  It is kept, with the results that rest
    on it; [TRPublic] is the one by cause, and has no [own].

    [own] is the number by which the intermediary's own requests are told
    from the client's, and nothing here keeps it from being one of the
    client's: see [TRActualEx.borrowed_secure].  That nothing is out of
    step in fact follows from [Secure] only together with both of these,
    on an execution whose requests are read by [Solid] rules, and by one
    that [TRStand.Stops] on the client's side
    ([TRActual.secure_actual], [TRPublic.public_old]):

    - [TRAcross.Agreed]: on every connection the ends of the responses
      agree ([TRHop.Ends_]) and the client threw nothing away;
    - [TRAcross.Fresh]: no exchange answered has the number [own], and
      every status given is at least 100.

    What [face_right] says of whose request a response answers is said by
    number, and is no statement of cause; [TRPublic.public_right] is. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerConn HFClientConn HFXRun HFXInst HFXOctets HFXProxy TREnd TRRep TRConv TRMach TREarly TRGround TRJoint TRSync TRServe TRReader TRStory TRMend TREach QARead QAPair QABound TRLine TREnds TRBook TRSafe TRSame TRPairs TRWhole.
From FvHttp Require HFExpectConnEx HFMultiEx HFXPairEx QACross QADiffer QATold TRPairsEx TRWholeEx.
Import ListNotations.
Set Default Goal Selector "!".

Section Face.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variables (G : program F) (own : nat) (ref : nat -> list Init.Byte.byte -> option (bool * nat)).
Hypothesis (Sd : Solid rd) (Su : Solid ru).
Local Abbreviation run_ := (Pair rd ru cd sd cu su G).
Local Abbreviation told t := (tell cd sd own t).
Local Abbreviation Secure_ := (Secure cd sd own ref).
Local Abbreviation Desync_ := (Desync cd sd own ref).
Local Abbreviation Unsettled_ := (Unsettled cd sd own ref).
Local Abbreviation SafeW_ := (SafeW cd sd own ref).

(** ** What the answers are *)
Theorem face_safe t s : run_ t s -> (SafeW_ t <->
  (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) /\ GivenBack cd sd own t /\ FinalToo cd sd t /\
  TRDown.Living (tale_of (told t)) /\ Consistent ref (story_of (told t)) /\
  BoundaryB (down_ev (F := F) t) /\ HopB (down_ev (F := F) t) /\ Level (down_ev (F := F) t)).
Proof. intros R. unfold SafeW, DownE. rewrite (whole_safe _ _ _ _ _ _ _ own ref _ _ R). tauto. Qed.
Theorem face_secure t s : run_ t s -> (Secure_ t <-> SafeW_ t /\ Read_whole cd sd t /\ Straight cd sd t).
Proof. intros R. split; [intros [H E]; split; [exact H|apply (enough_is _ _ _ _ _ _ _ own ref _ _ R H); exact E]|intros [H E]; split; [exact H|apply (enough_is _ _ _ _ _ _ _ own ref _ _ R H); exact E]]. Qed.
Theorem face_three t s : run_ t s -> ~ (Secure_ t /\ Desync_ t) /\ ~ (Secure_ t /\ Unsettled_ t) /\ ~ (Desync_ t /\ Unsettled_ t) /\ (~ Desync_ t -> ~ ~ (Secure_ t \/ Unsettled_ t)).
Proof.
  intros R. destruct (one_of_three cd sd own ref t) as (A & B & C). repeat (split; [assumption|]). intros N Q. apply N. intros H. exact (Q (secure_or_not _ _ _ _ _ _ _ own ref _ _ R H)).
Qed.
(** ** They do not come and go *)
Theorem face_stays t t' s : run_ (t ++ t') s -> (Desync_ t -> Desync_ (t ++ t')) /\ (Secure_ (t ++ t') -> ~ Desync_ t /\ ~ Unsettled_ t).
Proof. intros R. split; [exact (desync_stays _ _ _ _ _ _ _ own ref Sd Su _ _ _ R)|exact (secure_back _ _ _ _ _ _ _ own ref Sd Su _ _ _ R)]. Qed.
(** ** What secure gives: of every octet that the client reads *)
Theorem face_right t s : run_ t s -> Secure_ t -> forall i a z p, In (i, a, z) (took_in (down_ev (F := F) t)) -> a <= p < z ->
  exists x src, In (x, src) (gives (F := F) t) /\ ri_at x <= p < ends x /\ nth_error (outs ToClient (down_ev (F := F) t)) p = nth_error (ri_text x) (p - ri_at x) /\ ri_group x = i /\
    ((src = HFXProxy.Own \/ exists k, src = InPlace k) \/
     exists k h n r, src = OfHand k /\ nth_error (picks t) k = Some h /\ h_view h = HFXProxy.Read n r /\ Sent_for cd sd own t h i /\
       exists y, nth_error (reads_in (up_ev (h_conn h) t)) n = Some y /\ rd_owner y = h_for h /\ rd_rsp y = r /\ forall q, rd_from y <= q < rd_to y -> RestsFor (ups (told t)) (h_conn h) q i).
Proof.
  intros R H i a z p I L. destruct (secure_right _ _ _ _ _ _ _ own ref _ _ R H _ _ _ _ I L) as (x & src & (Gx & _ & At & O) & _ & Eg & Fr & _). exists x, src. do 4 (split; [assumption|]).
  destruct Fr as [[Ow _]|(h & n & r & [(k & ->) Rd] & Sf & Y)]; [now left|right]. destruct (read_there _ _ _ _ _ _ _ _ _ _ _ _ _ R Rd) as (k' & _ & _ & [= <-] & N & V & _). exists k, h, n, r. auto.
Qed.
(** ** SD-2.0's boundary, of every history that says the same *)
Theorem face_boundary t s h : run_ t s -> Secure_ t -> QATold.Told_as (QATold.tag_up cd sd t) h -> Boundary h.
Proof. intros R [[H _] _]. exact (whole_boundary _ _ _ _ _ _ _ own ref Su _ _ _ R H). Qed.
End Face.
(** ** On one upstream connection it is the adopted core *)
Theorem face_core {B} (parse ref : nat -> list B -> option (bool * nat)) r c d t u : Orderly r -> Exec parse l0 (lstep r c d) t u -> (SafeE ref t <-> CoreN ref (story_of t)).
Proof. intros Or. exact (safe_core parse ref r c d Or t u). Qed.

(** ** What must stay as it is judged *)
Local Abbreviation F2 := (h1_front HFMultiEx.cl2 HFExpectConnEx.px).
Local Abbreviation judged ru rd G := (fun (P : (nat -> list Init.Byte.byte -> option (bool * nat)) -> list (pev F2) -> Prop) ref t => (exists s, Pair rd ru HFMultiEx.cl2 HFExpectConnEx.px HFXPairEx.cx HFMultiEx.origin2 G t s) /\ P ref t).
Local Abbreviation stdd := (std HFExpectConnEx.px).
Local Abbreviation stdu := (std HFMultiEx.origin2).
Local Abbreviation secure_ := (fun ref t => Secure HFMultiEx.cl2 HFExpectConnEx.px 9 ref t).
Local Abbreviation desync_ := (fun ref t => Desync HFMultiEx.cl2 HFExpectConnEx.px 9 ref t).
Local Abbreviation unsettled_ := (fun ref t => Unsettled HFMultiEx.cl2 HFExpectConnEx.px 9 ref t).
(** The right response given back. *)
Theorem stays_secure : judged stdu stdd HFXPairEx.copier secure_ TRPairsEx.by_ok3 (HFXPairEx.tale 0).
Proof. destruct TRWholeEx.right_secure as (s & R & H). split; [eauto|exact H]. Qed.
(** The other one, over two connections and over one. *)
Theorem stays_desync : judged stdu stdd HFXPairEx.copier desync_ TRPairsEx.by_ok3 (HFXPairEx.tale 1) /\ judged stdu stdd HFXPairEx.copier desync_ TRPairsEx.by_ok3 QACross.whole1.
Proof. exact (conj (conj (proj1 TRPairsEx.wrong_seen) (proj1 TRWholeEx.wrong_desync)) (conj (proj1 TRPairsEx.cross_seen) (proj2 TRWholeEx.wrong_desync))). Qed.
(** The client's own requests cut wrongly, and nothing else. *)
Theorem stays_misread ref : exists t, judged (QADiffer.off HFMultiEx.origin2 (fun n => n)) (QADiffer.off HFExpectConnEx.px S) HFXPairEx.copier desync_ ref t.
Proof. destruct (TRWholeEx.down_misread ref) as (t & s & R & _ & D). exists t. split; [eauto|exact D]. Qed.
(** Handed on before it was all there, for the wrong request: neither
    answer is given. *)
Theorem stays_unsettled : judged stdu stdd TRWholeEx.eager unsettled_ TRWholeEx.by_hello TRWholeEx.early.
Proof. destruct TRWholeEx.early_unsettled as (s & R & U & _). split; [eauto|exact U]. Qed.
