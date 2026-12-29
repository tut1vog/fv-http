(** * SD-2.0, the HTTP/1.1 instance by cause: what others may cite
      (SD2-F20, SD2-F24, SD2-F27)

    A candidate, and not a fixed interface.  It takes the place of
    [TRFace], which is kept for the results that rest on it.

    One client connection, any number of upstream ones, any program
    between them.  There is no number for the intermediary's own requests:
    who asked is an [Origin], [ProxyOwn] or [ClientRequest i].

    - [InStep] is the condition: each connection in step, and what is given
      for a request made of the answer to one sent for it.
    - [public_exact]: that is the common core; [public_is]: with it
      [TRCommon.Known] holds too: nothing is at odds, and no origin is
      missing.
    - [public_right]: what it gives of every response the client reads.
    - [public_wrong]: a response filed under a request that it does not
      answer is a breach of it.
    - [public_stays]: facts at odds stay at odds.
    - [public_old]: from the older interface, with all it takes.
    - [public_ends]: where the ends of the responses agree by themselves.

    What it rests on, each written where it is used: requests are read by
    a [Solid] rule on either side, and by one that [Stops] and [Moves] on
    the client's; the client threw nothing away ([Straight_]); and what the
    intermediary declares its own is its own ([TRTrust]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRWhole TRCommon TRHop TRNumber TRStand TROnePlace TRAcross TROrigin TRActual TRFound TRCause TRLinked TRTrust TRStandard.
Import ListNotations.
Set Default Goal Selector "!".

Section Public.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Hypothesis (Sd : Solid rd) (Su : Solid ru) (Pd : Stops rd) (Mv : Moves rd).
Local Abbreviation run_ := (Pair rd ru cd sd cu su G).
Local Abbreviation InStep_ := (InStep cd sd).
Local Abbreviation Actual_ := (Actual cd sd).
Local Abbreviation hop t h := (TRAcross.hop_ev cd sd t h).

(** ** The condition *)
Theorem public_step t : InStep_ t <->
  (forall h, BoundaryB (hop t h) /\ HopB (hop t h) /\ Ends_ (hop t h) /\ Out_ (hop t h)) /\
  (forall x src h, Began cd sd t x src -> hand_of cd sd t src = Some h -> Asked_ (down_ev (F := F) t) (ri_at x) -> Caused cd sd t h (ClientRequest (ri_group x))).
Proof. reflexivity. Qed.
Theorem public_exact t s : run_ t s -> (forall c, Straight_ (up_ev (F := F) c t)) -> (InStep_ t <-> Core (Actual_ t)).
Proof. exact (instep_exact _ _ _ _ _ _ _ Sd Su Pd Mv t s). Qed.
Theorem public_is t s : run_ t s -> (forall c, Straight_ (up_ev (F := F) c t)) -> (InStep_ t <-> Core (Actual_ t) /\ Known (Actual_ t)).
Proof. exact (instep_is _ _ _ _ _ _ _ Sd Su Pd Mv t s). Qed.
Theorem public_core t s : run_ t s -> InStep_ t -> ~ ActualDesync cd sd t.
Proof. intros R I N. exact (N (instep_core _ _ _ _ _ _ _ Sd Su Pd _ _ R I)). Qed.

(** ** What it gives *)
Theorem public_right t s : run_ t s -> InStep_ t -> Straight_ (down_ev (F := F) t) -> forall i a z, In (i, a, z) (took_in (down_ev (F := F) t)) -> a < z ->
  exists x src b y m, In (x, src) (gives (F := F) t) /\ ri_at x = a /\ (z = Nat.min (ends x) (wrote cd sd t) /\ (Framed x -> z = ends x)) /\ ri_group x = i /\
    (forall p, a <= p < z -> nth_error (outs ToClient (down_ev (F := F) t)) p = nth_error (ri_text x) (p - a)) /\
    nth_error (begun (down_ev (F := F) t)) i = Some y /\ qi_at y = b /\ Stand (down_ev (F := F) t) (p_dn s) i b /\
    Source_of cd sd t src m /\ ((m = SelfMade /\ g_own G x) \/ (exists k h, m = Substitute k /\ nth_error (picks t) k = Some h /\ g_instead G h x) \/ exists h, m = AnswerTo h (ClientRequest i) /\ g_pass G h x).
Proof.
  intros R I St i a z J L. destruct (instep_right _ _ _ _ _ _ _ Sd Pd _ _ R I St _ _ _ J L) as (x & src & b & y & Gx & A1 & A2 & A3 & A4 & A5 & A6 & A7 & Fr). destruct (declared _ _ _ _ _ _ _ _ _ _ _ R Gx) as (D1 & D2 & D3).
  assert (M : exists m, Source_of cd sd t src m /\ ((m = SelfMade /\ g_own G x) \/ (exists k h, m = Substitute k /\ nth_error (picks t) k = Some h /\ g_instead G h x) \/ exists h, m = AnswerTo h (ClientRequest i) /\ g_pass G h x)).
  { destruct Fr as [N|(h & H & C)]; [|exists (AnswerTo h (ClientRequest i)); split; [split; assumption|right; right; exists h; auto]].
    destruct src as [|k|k]; [exists SelfMade; split; [reflexivity|left; auto]| |destruct (D2 _ eq_refl) as (h & Nh & Q); exists (Substitute k); split; [reflexivity|right; left; exists k, h; auto]].
    pose proof (given_from _ _ _ _ _ _ _ _ _ _ _ R Gx) as (h & Nh & _). cbn in N. congruence. }
  destruct M as (m & M1 & M2). exists x, src, b, y, m. auto 12.
Qed.
Theorem public_wrong t s : run_ t s -> (forall h, Straight_ (hop t h)) -> Wrongly_filed cd sd t -> ~ InStep_ t /\ ~ (Core (Actual_ t) /\ Known (Actual_ t)).
Proof. intros R St W. split; [intros I; exact (instep_not_wrong _ _ _ _ _ _ _ Sd Pd _ _ R I (St None) W)|exact (wrong_known _ _ _ _ _ _ _ Sd Su Pd Mv _ _ R St W)]. Qed.

(** ** It does not go away *)
Lemma actual_more t t' f : Actual_ t f -> Actual_ (t ++ t') f.
Proof.
  intros J. destruct J as [h c Q|h m q Q|h m Q|h m b Q|m r M|m M]; try (constructor; rewrite hop_more; apply wire_more; exact Q).
  - constructor. inversion M as [f M'|x src h (t1 & w & t2 & E & H) K]; subst f || idtac.
    + assert (X : Facts cd sd t (Relays m r)) by (now constructor). apply (facts_more _ _ _ t') in X. apply join_relays in X. now apply A_made.
    + apply (A_rsp _ _ _ x src h); [exists t1, w, (t2 ++ t'); split; [rewrite E; now rewrite <- app_assoc|exact H]|]. destruct src as [|k|k]; try discriminate K. cbn [hand_of] in *. unfold picks in *. rewrite flat_map_app. now apply nth_more.
  - constructor. inversion M as [f M'|]; subst. assert (X : Facts cd sd t (Own m)) by (now constructor). apply (facts_more _ _ _ t') in X. apply join_own in X. now apply A_made.
Qed.
Theorem public_stays t t' : ActualDesync cd sd t -> ActualDesync cd sd (t ++ t').
Proof. apply conflict_stays. intros f. apply actual_more. Qed.

(** ** From the older interface

    [TRFace.Secure] is by number and [own] is taken from outside.  It
    leads here only with both of the others: the ends of the responses
    agree and nothing was thrown away, on every connection ([Agreed]); no
    exchange has the number [own], and every status is one ([Fresh]). *)
Theorem public_old own ref t s : run_ t s -> Secure cd sd own ref t -> Agreed cd sd t -> Fresh cd sd own t -> InStep_ t /\ ~ ActualDesync cd sd t.
Proof.
  intros R Se Ag Fr. assert (N : ~ ActualDesync cd sd t) by exact (secure_actual _ _ _ _ _ _ _ Sd Su Pd _ _ _ _ R Se Ag Fr). split; [|exact N].
  destruct Se as [H En]. apply fair_instep. destruct (proj1 (whole_safe _ _ _ _ _ _ _ own ref _ _ R) (proj1 H)) as (A & B & C & _). apply (fun X => proj1 (read_fair _ _ _ _ _ _ _ Sd Su _ _ own R (proj2 H) A B C Ag Fr X)). exact (proj1 (proj1 (enough_is _ _ _ _ _ _ _ own ref _ _ R H) En)).
Qed.
End Public.

(** ** One connection, by HF's own rules *)
Theorem public_ends c d t b : XRun c d t b -> Framings (fst b) (snd b) -> Straight_ t -> Ends_ t.
Proof. exact (ends_standard c d t b). Qed.
