(** * IV1012, IV1015 (file DeltaHalf): the core, the backing and the source of
      what is taken, with the messages that are not read to their ends

    [Pt k c w i a z]: at the moment [k] the reader of the line [(c, w)] is in
    the message of exchange [i] that begins at [a], and has looked at the
    octets before [z] ([DeltaPartial.Halfway]).  Two things are asked of it,
    and proved in DeltaNoDesync: the sender has a message there, for the same
    exchange, that goes at least so far and was sent so far.

    [Did_h], [Took_h], [Said_h]: the deeds, the octets taken and the claims of
    DeltaFactTR and DeltaCore, with those of such a reading: it got a message
    from [a] on, so far to [z]; of a response it used each octet; and each
    octet is taken for its exchange.  A reader does not say whether more is to
    come for the same request before it has read the head; so its claim has
    there what is claimed of that message already.

    No clause of the core is a premise.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes RRole HFSeq HFXOctets.
From IVDelta Require Import DeltaFact DeltaLaid DeltaFactTR DeltaCore.
From FvHttp Require TRCommon TRDesync TRUnits TRTwice TRHistMade.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation tfact := (@TRCommon.fact xid line).
Local Abbreviation tdeed := (TRDesync.deed line).
Local Abbreviation req c := ((c, ToServer) : line).
Local Abbreviation rsp c := ((c, ToClient) : line).
Section OF.
Variables (F : nat -> ifact -> Prop) (M : nat).
Hypothesis L : Laid F M.
Variable Pt : nat -> conn -> dir -> nat -> nat -> nat -> Prop.
Inductive Said_h : tfact -> Prop :=
| SH_said f : Said F f -> Said_h f
| SH_half k c w i a z d : Pt k c w i a z -> Said F (TRCommon.Says d) -> TRCommon.c_at d = ((c, w), a) -> TRCommon.Some_unit d ->
    Said_h (TRCommon.Says (TRCommon.Claim (Some (who c i)) (c, w) a z TRCommon.Part (TRCommon.c_last d))).
Inductive Did_h : tdeed -> Prop :=
| DH_did d : Did F d -> Did_h d
| DH_got k c w i a z : Pt k c w i a z -> Did_h (TRDesync.Got (c, w) a z false)
| DH_used k c i a z x : Pt k c ToClient i a z -> a <= x < z -> Did_h (TRDesync.Used (rsp c, x) (who c i)).
Inductive Took_h : line -> nat -> xid -> Prop :=
| TH_took l x n : Took_ F l x n -> Took_h l x n
| TH_half k c w i a z x : Pt k c w i a z -> a <= x < z -> Took_h (c, w) x (who c i).
Definition Unsent_h (l : line) (x : nat) : Prop := TRHistMade.Nowhere Did_h l x.
Lemma unsent_h l x : Unsent_h l x <-> Unsent_ F l x.
Proof. split; intros N a z e D R; [exact (N a z e (DH_did _ D) R)|]. inversion D as [d D'| |]; subst. exact (N a z e D' R). Qed.

Hypothesis Ask : forall k c i a z, Pt k c ToServer i a z -> exists n s, F k (FPut c i a n) /\ F k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s.
Hypothesis Rsp : forall k c i a z, Pt k c ToClient i a z -> exists s, F k (FSent c ToClient s) /\ a < z <= length s /\
  ((exists p t fin, F k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ F k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g)).
(** The sender claims the message, for the same exchange and at least so far. *)
Lemma half_base k c w i a z : Pt k c w i a z -> a < z /\ exists d, Said F (TRCommon.Says d) /\ TRCommon.c_line d = (c, w) /\ TRCommon.c_from d = a /\ z <= TRCommon.c_to d /\ TRCommon.c_who d = Some (who c i).
Proof.
  intros P. destruct w.
  - destruct (Rsp _ _ _ _ _ P) as (s & S & (L1 & L2) & [(p & t & fin & G & L3)|(g & -> & G & <- & <- & L3)]); (split; [exact L1|]); eexists.
    + split; [eapply S_gave; [exact G|exact S|lia]|]. cbn. repeat split. lia.
    + split; [eapply S_going; [exact G|exact S|lia]|]. cbn. repeat split. lia.
  - destruct (Ask _ _ _ _ _ P) as (n & s & P1 & S & (L1 & L2) & L3). split; [exact L1|]. eexists. split; [eapply S_put; [exact P1|exact S]|]. cbn. repeat split. lia.
Qed.
(** So each claim is one of before, or a front part of one. *)
Lemma says_base c : Said_h (TRCommon.Says c) -> exists d, Said F (TRCommon.Says d) /\ TRCommon.c_line c = TRCommon.c_line d /\ TRCommon.c_from c = TRCommon.c_from d /\ TRCommon.c_to c <= TRCommon.c_to d /\
  TRCommon.c_who c = TRCommon.c_who d /\ TRCommon.c_last c = TRCommon.c_last d /\ (c = d \/ TRCommon.c_ext c = TRCommon.Part).
Proof.
  intros S. inversion S as [f S'|k c0 w i a z d P Sd Ed Ud]; subst.
  - exists c. repeat split; auto.
  - destruct (half_base _ _ _ _ _ _ P) as (La & d0 & S0 & E1 & E2 & Lz & W). unfold TRCommon.c_at in Ed. injection Ed as D1 D2. exists d0. cbn. repeat split; auto.
    assert (A : TRCommon.Agree d d0) by (eapply line_iv; [exact L|exact Sd|exact S0|]; split; [congruence|]; unfold TRCommon.Some_unit in Ud; lia). exact (proj1 (proj2 (proj2 A))).
Qed.
Lemma said_other f : Said_h f -> (forall c, f <> TRCommon.Says c) -> Said F f.
Proof. intros S N. inversion S; subst; [assumption|]. destruct (N _ eq_refl). Qed.
Theorem core_half : TRCommon.Core Said_h.
Proof.
  destruct (core_of F M L) as [C1 C2 C3 C4 C5]. constructor.
  - intros c d Sc Sd (El & Mt). destruct (says_base _ Sc) as (c0 & Sc0 & A1 & A2 & A3 & A4 & A5 & A6), (says_base _ Sd) as (d0 & Sd0 & B1 & B2 & B3 & B4 & B5 & B6).
    destruct (C1 c0 d0 Sc0 Sd0) as (X1 & X2 & X3 & X4 & X5); [split; [congruence|lia]|].
    split; [rewrite A4, B4; exact X1|]. split; [congruence|]. split; [congruence|]. split.
    + intros W. destruct A6 as [->|Q]; [|congruence]. destruct (X4 W) as (Y1 & Y2). split; [lia|]. destruct B6 as [->|Q]; [exact Y2|rewrite Q; discriminate].
    + intros W. destruct B6 as [->|Q]; [|congruence]. destruct (X5 W) as (Y1 & Y2). split; [lia|]. destruct A6 as [->|Q]; [exact Y2|rewrite Q; discriminate].
  - intros m q c d x y A Sc Sd Ec Ed Uc Ud. destruct (says_base _ Sc) as (c0 & Sc0 & A1 & A2 & A3 & A4 & _), (says_base _ Sd) as (d0 & Sd0 & B1 & B2 & B3 & B4 & _). rewrite A4, B4. unfold TRCommon.Some_unit, TRCommon.c_at in *.
    apply (C2 m q c0 d0 x y); auto; unfold TRCommon.Some_unit, TRCommon.c_at; first [congruence|lia|apply said_other; [exact A|discriminate]].
  - intros m q r A R. apply said_other in A, R; try discriminate. destruct (C3 m q r A R) as (N & K). split; [intros S; apply N, said_other; [exact S|discriminate]|]. intros q' A'. apply said_other in A'; [|discriminate]. destruct (K q' A') as (N' & K').
    split; [intros S; apply N', said_other; [exact S|discriminate]|]. intros q0 S. apply K', said_other; [exact S|discriminate].
  - intros m c S. apply said_other in S; [|discriminate]. destruct (no_stray _ _ S).
  - intros m b b' S S'. apply said_other in S, S'; try discriminate. exact (C5 m b b' S S').
Qed.
(** ** The deeds are backed *)
Lemma half_says k c w i a z : Pt k c w i a z -> exists b, Said_h (TRCommon.Says (TRCommon.Claim (Some (who c i)) (c, w) a z TRCommon.Part b)).
Proof.
  intros P. destruct (half_base _ _ _ _ _ _ P) as (La & d & S & E1 & E2 & Lz & _). exists (TRCommon.c_last d). eapply SH_half; [exact P|exact S|unfold TRCommon.c_at; rewrite E1, E2; reflexivity|unfold TRCommon.Some_unit; lia].
Qed.
Lemma way_there b p i a fin k g : b = Front -> Reply F b p i a fin -> F k (FGoing g) -> go_at g <= a < go_at g + length (go_text g) -> go_at g = a.
Proof.
  intros -> [k0 t G|k0 g0 _ G -> -> -> ->] G' Q.
  - destruct (ld_way _ _ L _ _ _ _ _ _ _ _ G' G) as (N & [(_ & _ & E & _)|O]); [auto|]. destruct (ld_rsp _ _ L _ _ _ _ _ _ _ _ _ _ _ _ _ G G) as (N' & _). destruct O; lia.
  - destruct (ld_ways _ _ L _ _ _ _ G G') as (N & [(_ & _ & E & _)|O]); [auto|]. destruct O; lia.
Qed.
Theorem backed_half : TRTwice.Backed Said_h Did_h.
Proof.
  destruct (backed_of F M L) as [B1 B2 B3 B4 B5 B6 B7 B8 B9 B10 B11].
  assert (Up : forall (X : TRCommon.claim -> Prop), (exists c, Said F (TRCommon.Says c) /\ X c) -> exists c, Said_h (TRCommon.Says c) /\ X c) by (intros X (c & S & H); exists c; split; [apply SH_said; exact S|exact H]).
  constructor.
  - intros l a z e D. inversion D as [d D'| |]; subst. apply Up. exact (B1 _ _ _ _ D').
  - intros l a z v D. inversion D as [d D'|k c w i a0 z0 P|]; subst; [apply Up; exact (B2 _ _ _ _ D')|]. destruct (half_says _ _ _ _ _ _ P) as (b & S). pose proof (proj1 (half_base _ _ _ _ _ _ P)) as La. eexists. split; [exact S|]. cbn. repeat split; auto; discriminate.
  - intros r m x D. inversion D as [d D'| |]; subst. destruct (B3 _ _ _ D') as (H1 & H2). split; [apply Up; exact H1|intros Q; apply SH_said; exact (H2 Q)].
  - intros q n D. inversion D as [d D'| |]; subst. apply Up. exact (B4 _ _ D').
  - intros m q D. inversion D as [d D'| |]; subst. apply SH_said. exact (B5 _ _ D').
  - intros m D. inversion D as [d D'| |]; subst. apply SH_said. exact (B6 _ D').
  - intros l p n D. inversion D as [d D'| |k c i a z x P R]; subst; [apply Up; exact (B7 _ _ _ D')|]. destruct (half_says _ _ _ _ _ _ P) as (b & S). eexists. split; [exact S|]. cbn. auto.
  - intros m r q D. inversion D as [d D'| |]; subst. destruct (B8 _ _ _ D'). split; apply SH_said; assumption.
  - intros q' q D. inversion D as [d D'| |]; subst. apply SH_said. exact (B9 _ _ D').
  - intros q D. inversion D as [d D'| |]; subst. apply SH_said. exact (B10 _ D').
  - intros l a q n Dm Du. inversion Dm as [d Dm'| |]; subst. inversion Du as [d Du'| |k c i a0 z x P R]; subst; [destruct (B11 _ _ _ _ Dm' Du') as (z & e & D & Lz); exists z, e; split; [apply DH_did; exact D|exact Lz]|].
    destruct (made_reply _ _ _ _ Dm') as (p' & i' & fin' & Rp). destruct (Rsp _ _ _ _ _ P) as (s & S & (L1 & L2) & [(p & t & fin & G & L3)|(g & Ec & G & <- & <- & L3)]).
    + pose proof (reply_there _ _ L _ _ _ _ _ _ _ _ _ _ _ Rp G ltac:(lia)) as ->. eexists _, _. split; [apply DH_did; eapply D_gave; [exact G|exact S|lia]|lia].
    + pose proof (way_there _ _ _ _ _ _ _ Ec Rp G ltac:(lia)) as Q. subst c. rewrite <- Q in *. eexists _, _. split; [apply DH_did; eapply D_going; [exact G|exact S|lia]|lia].
Qed.
(** ** What is taken *)
Lemma took_says l x n : Took_h l x n -> exists c, Said_h (TRCommon.Says c) /\ TRCommon.c_line c = l /\ TRCommon.c_from c <= x < TRCommon.c_to c /\ TRCommon.c_who c = Some n.
Proof.
  intros [l0 x0 n0 T|k c w i a z x0 P R].
  - destruct T as [k c p i a e fin x0 H R|k m j a l0 b n0 x0 H R|k c i a e x0 H R].
    + eexists. split; [apply SH_said; eapply S_read; exact H|]. cbn. auto.
    + eexists. split; [apply SH_said; eapply S_reads; exact H|]. cbn. auto.
    + destruct (ld_took _ _ L _ _ _ _ _ H) as (La & P & (z & Z & Lz)). eexists. split; [apply SH_said; eapply S_put; [exact P|exact Z]|]. cbn. repeat split; lia.
  - destruct (half_says _ _ _ _ _ _ P) as (b & S). eexists. split; [exact S|]. cbn. auto.
Qed.
(** An octet is taken for one exchange, read whole or not. *)
Lemma took_one_h l x n n' : Took_h l x n -> Took_h l x n' -> n = n'.
Proof.
  intros T T'. destruct (took_says _ _ _ T) as (c & S & E & R & W), (took_says _ _ _ T') as (c' & S' & E' & R' & W').
  assert (A : TRCommon.Agree c c') by (apply (TRCommon.k_line _ core_half); [exact S|exact S'|]; split; [congruence|lia]). exact (proj1 A _ _ W W').
Qed.
Theorem sourced_half l x n : Took_h l x n -> ~ Unsent_h l x.
Proof.
  rewrite unsent_h. intros [l0 x0 n0 T|k c w i a z x0 P R]; [exact (sourced_iv F M L _ _ _ T)|]. intros N. destruct w.
  - destruct (Rsp _ _ _ _ _ P) as (s & S & (L1 & L2) & [(p & t & fin & G & L3)|(g & -> & G & <- & <- & L3)]); (eapply N; [first [eapply D_gave; [exact G|exact S|lia]|eapply D_going; [exact G|exact S|lia]]|lia]).
  - destruct (Ask _ _ _ _ _ P) as (n9 & s & P1 & S & (L1 & L2) & L3). eapply N; [eapply D_put; [exact P1|exact S]|lia].
Qed.
Theorem units_half : TRCommon.Core (TRUnits.With_units Said_h Took_h Unsent_h).
Proof.
  pose proof (TRTwice.five_enough _ _ backed_half core_half) as N. apply (TRUnits.units_core Said_h Did_h Took_h Unsent_h took_one_h); [split; intros _; [exact N|exact core_half]|].
  rewrite TRUnits.desync_u_is. intros [X|(l & p & n & T & U)]; [exact (N X)|exact (sourced_half _ _ _ T U)].
Qed.
End OF.
