(** * IV1234 to IV1238 (file ClientTold): what the client does with the octets
      that came, and that what it does is told (IV-F601)

    [WholeSafe.whole_seen] goes from a fact to the judgement.  Here is the
    way from the client to its facts: the state of HF's client and each of its
    steps, and what [client_facts] has of them.

    An octet that came is in one of three ways, and in no two of them
    ([octet_is], IV1234):

    - taken: it is before the place where the client reads on; it is of a
      response that was read whole, and is told as got, as used and as for the
      request that the response was counted for;
    - part of a response of which the client has the head: told as got for a
      part ([SoFar], [GivenUp]) and as for the request that is next;
    - only there: no response has been read from the octets since that place,
      or the head is not there to its end.  No fact that it was got or used
      covers it then.

    Of the third way, when the head is not complete:

    - [head_open] (IV1235): the client has looked, and what it can say is
      only that more has to come, or, at the end of the line, that it does
      not; it can neither read a response nor refuse one, and no step of
      its takes an octet or gives a response to a request;
    - [head_open_none] (IV1236): in all that the three did up to then there
      is no deed of SD 2.0 of the client about such an octet: it did not get
      it, and used it for no request;
    - [held_later] (IV1237): if a response is read from there later, it is
      told from the same first octet and for the request that waited first,
      so no octet is left out when its response is got.

    - [quit_told]: octets that are left when the client closes, or when the
      line has ended before their response has, are told as a response given
      up ([Quit]), also when the head was not complete;
    - [step_told] (IV1238): what each step of the client adds, step by step.
      A step that tells nothing is one that does nothing to a message: the
      client will send no more ([XcQuiet]), or the line ended with nothing
      there.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Server ESBytesRFC Exec.
From FvHttp Require TRCommon TRDesync.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined WholeSafe.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** The head of a response is there to its end. *)
Definition Headed (x : bytes) : Prop := exists minor st rs fs x1, RHead rlenient x (1, minor) st rs fs x1.
Lemma headed_dec x : Headed x \/ ~ Headed x.
Proof.
  assert (No : (forall ver st rs fs x1, rhead_exec rlenient (S (len x)) x = Exec.Ok (ver, st, rs, fs) x1 -> fst ver <> 1) -> ~ Headed x).
  { intros N (minor & st & rs & fs & x1 & Hd). destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hd (S (len x))) as (f & E & _); [lia|]. exact (N _ _ _ _ _ E eq_refl). }
  destruct (rhead_exec rlenient (S (len x)) x) as [[[[[maj minor] st] rs] fs] x1| | |] eqn:E; try (right; apply No; discriminate).
  destruct (Nat.eq_dec maj 1) as [->|N]; [left; do 5 eexists; exact (rhead_exec_sound _ _ _ _ _ _ _ _ E)|right; apply No; intros ver st0 rs0 fs0 x0 [= <- _ _ _ _]; exact N].
Qed.
Lemma headed_app x y : Headed x -> Headed (x ++ y).
Proof. intros (minor & st & rs & fs & x1 & Hd). do 5 eexists. exact (ESBytesRFC.rhead_app _ _ _ _ _ _ _ y Hd). Qed.

(** That the client will send no more is no fact about a message. *)
Lemma half_quiet c k a z g fin : c_mode k = MSend -> Halfway c (kapply XcQuiet k) a z g fin <-> Halfway c k a z g fin.
Proof.
  intros Q. assert (Q1 : MQuiet = MClosed <-> MSend = MClosed) by (split; discriminate). assert (Q2 : MQuiet = MSwitched <-> MSend = MSwitched) by (split; discriminate).
  unfold Halfway, kpos. cbn [kapply with_mode c_wait c_in c_end c_mode c_all]. rewrite Q. setoid_rewrite Q1. setoid_rewrite Q2. reflexivity.
Qed.
Lemma quiet_same c t k f : c_mode k = MSend -> client_facts c (t ++ [XcQuiet]) (kapply XcQuiet k) f <-> client_facts c t k f.
Proof.
  intros Q. assert (Et : taken_of (t ++ [XcQuiet]) = taken_of t) by (rewrite taken_snoc; apply app_nil_r). assert (Es : starts_of (t ++ [XcQuiet]) = starts_of t) by (rewrite starts_snoc; apply app_nil_r).
  assert (T : forall i a z g fin, took_msg c (t ++ [XcQuiet]) (kapply XcQuiet k) i a z g fin <-> took_msg c t k i a z g fin) by (intros; unfold took_msg; rewrite Et; pose proof (half_quiet c k a z g fin Q); tauto).
  assert (Q1 : MQuiet = MClosed <-> c_mode k = MClosed) by (rewrite Q; split; discriminate).
  destruct f; try reflexivity; try (destruct l as [[|u] []]; try reflexivity); cbn [client_facts].
  - setoid_rewrite T. reflexivity.
  - assert (Z : In (XcExtra 0 0) [XcQuiet] -> False) by (intros [Z|[]]; discriminate Z). split; intros (a & z & I & B); exists a, z; (split; [|exact B]); [apply in_app_iff in I as [I|[I|[]]]; [exact I|discriminate I]|apply in_or_app; auto].
  - rewrite Es. reflexivity.
  - apply T.
  - rewrite Et. unfold GaveUp. cbn [kapply with_mode c_wait c_in c_end c_mode]. rewrite Q1. reflexivity.
  - setoid_rewrite T. reflexivity.
  - destruct c0 as [|u]; [|reflexivity]. rewrite Et. setoid_rewrite (fun a z g fin => half_quiet c k a z g fin Q). reflexivity.
  - exact Q1.
Qed.

Lemma nth_error_Some_lt {T : Type} (l : list T) i x : nth_error l i = Some x -> i < len l.
Proof. intros E. apply nth_error_Some. congruence. Qed.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Domain_w cd1 cd2 hostv (h M)).
Local Abbreviation F := (Upto cd1 cd2 hostv (fun k => w_j (h k)) M).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation csays k := (client_facts c (w_t (h k)) (w_k (h k))).
Local Abbreviation K_ k := (w_k (h k)).
Local Abbreviation num k := (len (taken_of (w_t (h k)))).
Local Abbreviation Jo := (jo_k c cd1 cd2 hostv h M H).
Local Abbreviation Dk := (do_k c cd1 cd2 hostv h M H Do).
Local Abbreviation Rk := (rd_k c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Ln := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation took k := (took_is c cd1 cd2 hostv (h k)).
Local Abbreviation E_ k := (D.s_resp (X.p_n (jo_px (w_j (h k))))).

(** What the client can say of the octets that wait, for the request [q]. *)
Definition Verdict (k : nat) (q : request) (v : cverdict) : Prop := ClientSays (c_role c) (c_end (K_ k)) (req_method q) (c_in (K_ k)) v.
(** The response is there to its end and was not taken yet. *)
Definition Ready (k : nat) : Prop := exists q os r y ck, c_wait (K_ k) = q :: os /\ Verdict k q (CRead r y ck) /\ forall v, Verdict k q v -> exists r' ck', v = CRead r' y ck'.
(** It is not: whatever the client says, it is that more has to come. *)
Definition Lacking (k : nat) : Prop := exists q os, c_wait (K_ k) = q :: os /\ forall v, Verdict k q v -> v = CWait /\ c_end (K_ k) = EOpen \/ v = CIncomplete /\ c_end (K_ k) <> EOpen.
Lemma ready_or k : k <= M -> c_in (K_ k) <> [] -> Ready k \/ Lacking k.
Proof.
  intros K Ne. destruct (sees_now c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k K Ne) as (e & q & os & _ & Ew & full & code & Tf & _ & V). destruct V as [(y & _ & -> & Ey)|(y & y1 & Ny & Ey & _)].
  - left. pose proof (client_says_ok (c_role c) (c_end (K_ k)) (req_method q) (c_in (K_ k))) as Cs. pose proof Cs as Cs0. rewrite Ey in Cs at 1. destruct (read_whole _ _ _ _ _ Tf y _ Cs) as (r & ck & Q & _). rewrite Q in Cs0. exists q, os, r, y, ck. split; [exact Ew|]. split; [exact Cs0|].
    intros v V. unfold Verdict in V. rewrite Ey in V. destruct (read_whole _ _ _ _ _ Tf y _ V) as (r' & ck' & Q' & _). eauto.
  - right. exists q, os. split; [exact Ew|]. intros v V. destruct (read_part _ _ _ _ _ Tf _ y _ Ey Ne Ny V) as [->| ->]; [left|right; split; [reflexivity|exact (part_ended _ _ _ _ _ Tf _ y Ey V)]]. split; [reflexivity|]. inversion V; assumption.
Qed.
Lemma not_both k : Ready k -> ~ Lacking k.
Proof. intros (q & os & r & y & ck & Ew & V & _) (q' & os' & Ew' & U). assert (q' = q) as -> by congruence. destruct (U _ V) as [(Q & _)|(Q & _)]; discriminate Q. Qed.
Lemma ready_headed k : Ready k -> Headed (c_in (K_ k)).
Proof. intros (q & os & r & y & ck & _ & V & _). inversion V as [r0 x0 c0 R| | | | |]; subst. inversion R; subst. do 5 eexists. eassumption. Qed.
(** Having the head of one that is not there to its end, it holds a part. *)
Lemma half_told k : k <= M -> c_in (K_ k) <> [] -> Lacking k -> Headed (c_in (K_ k)) -> exists g fin, Halfway c (K_ k) (kpos (K_ k)) (len (c_all (K_ k))) g fin.
Proof.
  intros K Ne (q & os & Ew & U) (minor & st & rs & fs & x1 & Hd). pose proof (client_says_ok (c_role c) (c_end (K_ k)) (req_method q) (c_in (K_ k))) as V. pose proof (rr_mode _ _ _ (Rk k K)) as Nm. set (v := client_says _ _ _ _) in *.
  assert (Cl : c_mode (K_ k) = MClosed \/ c_mode (K_ k) <> MClosed) by (destruct (c_mode (K_ k)); auto; right; discriminate).
  assert (B : exists g, g = GivenUp /\ (v = CIncomplete \/ c_mode (K_ k) = MClosed) \/ g = SoFar /\ v = CWait /\ c_mode (K_ k) <> MClosed).
  { destruct (U _ V) as [(Q & _)|(Q & _)]; [destruct Cl as [Cl|Cl]; [exists GivenUp; auto|exists SoFar; auto]|exists GivenUp; auto]. }
  destruct B as (g & B). exists g. eexists. exists q, os, v, minor, st, rs, fs, x1. split; [exact Ew|]. split; [exact Ne|]. split; [exact V|]. split; [destruct (U _ V) as [(Q & _)|(Q & _)]; auto|]. split; [exact Nm|]. split; [exact Hd|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact B.
Qed.
Lemma half_lacks k a z g fin : k <= M -> Halfway c (K_ k) a z g fin -> c_in (K_ k) <> [] /\ Lacking k /\ Headed (c_in (K_ k)) /\ a = kpos (K_ k) /\ z = len (c_all (K_ k)).
Proof.
  intros K (q & os & v & minor & st & rs & fs & x1 & Ew & Ne & Cs & Hv & _ & Hd & _ & Ea & Ez & _). split; [exact Ne|]. split; [|split; [do 5 eexists; exact Hd|auto]]. destruct (ready_or k K Ne) as [(q' & os' & r & y & ck & Ew' & _ & U)|L]; [|exact L].
  exfalso. assert (q' = q) as -> by congruence. destruct (U _ Cs) as (r' & ck' & Q). destruct Hv as [Hv|Hv]; congruence.
Qed.

(** ** Where the client reads on *)
Lemma at_pos k : k <= M -> kpos (K_ k) = upto (E_ k) (num k). Proof. intros K. exact (pos_is _ _ _ (Rk k K)). Qed.
Lemma pos_len k : k <= M -> kpos (K_ k) + len (c_in (K_ k)) = len (c_all (K_ k)).
Proof. intros K. destruct (rr_in _ _ _ (Rk k K)) as (u & A & _). unfold kpos. rewrite A, length_app. lia. Qed.
Lemma in_up (E : list D.out_ev) n p : n <= len E -> p < upto E n -> exists i, i < n /\ upto E i <= p < upto E (S i).
Proof.
  induction n as [|n IH]; intros L P; [cbn in P; lia|]. destruct (Nat.lt_ge_cases p (upto E n)) as [Q|Q]; [destruct (IH ltac:(lia) Q) as (i & Li & B); exists i; split; [lia|exact B]|]. exists n. split; [lia|]. split; assumption.
Qed.
Lemma taken_told k p : k <= M -> p < kpos (K_ k) -> exists i j a z fin, csays k (Got to_client i a z Complete fin) /\ csays k (Paired Down i j) /\ a <= p < z /\ z <= kpos (K_ k).
Proof.
  intros K. rewrite (at_pos k K). intros P.
  assert (Le : num k <= len (E_ k)).
  { destruct (num k) as [|n] eqn:N; [lia|]. destruct (nth_error (taken_of (w_t (h k))) n) as [x|] eqn:X; [|apply nth_error_None in X; lia]. destruct (rr_rows _ _ _ (Rk k K) _ _ X) as (e & Ee & _). apply nth_error_Some_lt in Ee. lia. }
  destruct (in_up _ _ _ Le P) as (i & Li & B). destruct (nth_error (taken_of (w_t (h k))) i) as [x|] eqn:X; [|apply nth_error_None in X; lia].
  destruct (rr_rows _ _ _ (Rk k K) _ _ X) as (e & Ee & _ & Q). unfold row in Q. subst x. exists i, (D.e_no e), (upto (E_ k) i), (upto (E_ k) (S i)), (D.e_final e). split; [left; split; [reflexivity|eexists; exact X]|]. split; [left; do 3 eexists; exact X|]. split; [exact B|exact (upto_le _ (S i) (num k) Li)].
Qed.
Lemma whole_before k i a z fin : k <= M -> csays k (Got to_client i a z Complete fin) -> z <= kpos (K_ k).
Proof.
  intros K C. destruct (took k (Jo k K) (Dk k K) (Rk k K) _ _ _ _ _ C) as (e & _ & _ & _ & _ & _ & _ & W & _). destruct (W eq_refl) as (_ & ->). rewrite (at_pos k K). apply upto_le.
  destruct C as [(_ & j & T)|(_ & Hf)]; [apply nth_error_Some_lt in T; exact T|]. destruct (half_is c cd1 cd2 hostv _ (Jo k K) (Dk k K) (Rk k K) _ _ _ _ Hf) as (? & ? & ? & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ng & _). destruct (Ng eq_refl).
Qed.
Lemma part_from k i a z g fin : k <= M -> g <> Complete -> csays k (Got to_client i a z g fin) -> i = num k /\ Halfway c (K_ k) a z g fin.
Proof. intros K Ng [(Q & _)|Hf]; [destruct (Ng Q)|exact Hf]. Qed.

(** ** Each octet that came *)
Definition Taken (k p : nat) : Prop := p < kpos (K_ k) /\ exists i j a z fin, csays k (Got to_client i a z Complete fin) /\ csays k (Paired Down i j) /\ csays k (Consumed to_client p) /\ a <= p < z.
Definition Parted (k p : nat) : Prop := kpos (K_ k) <= p /\ Lacking k /\ Headed (c_in (K_ k)) /\ exists g fin, g <> Complete /\ csays k (Got to_client (num k) (kpos (K_ k)) (len (c_all (K_ k))) g fin) /\ csays k (Paired Down (num k) (c_owner (K_ k))) /\ csays k (Consumed to_client p).
Definition There (k p : nat) : Prop := kpos (K_ k) <= p /\ (Ready k \/ Lacking k /\ ~ Headed (c_in (K_ k))) /\ ~ csays k (Consumed to_client p) /\ (forall i a z g fin, csays k (Got to_client i a z g fin) -> z <= p) /\ forall j, ~ csays k (Paired Down (num k) j).
(** IV1234 *)
Theorem octet_is k p : k <= M -> p < len (c_all (K_ k)) -> csays k (Arrived to_client (S p)) /\ (Taken k p \/ Parted k p \/ There k p) /\ ~ (Taken k p /\ Parted k p) /\ ~ (Taken k p /\ There k p) /\ ~ (Parted k p /\ There k p).
Proof.
  intros K L. split; [exact L|]. split.
  - destruct (Nat.lt_ge_cases p (kpos (K_ k))) as [P|P].
    { left. split; [exact P|]. destruct (taken_told k p K P) as (i & j & a & z & fin & T & Pr & B & _). exists i, j, a, z, fin. split; [exact T|]. split; [exact Pr|]. split; [|exact B]. exists i, a, z, Complete, fin. auto. }
    right. assert (Ne : c_in (K_ k) <> []) by (intros Q; pose proof (pos_len k K) as Z; rewrite Q in Z; cbn in Z; lia).
    assert (Th : (Ready k \/ Lacking k /\ ~ Headed (c_in (K_ k))) -> There k p).
    { intros Rl. assert (Nf : forall a z g fin, ~ Halfway c (K_ k) a z g fin) by (intros a z g fin Hf; destruct (half_lacks k _ _ _ _ K Hf) as (_ & La & Hd & _); destruct Rl as [R|(_ & N)]; [exact (not_both k R La)|exact (N Hd)]).
      assert (Bf : forall i a z g fin, csays k (Got to_client i a z g fin) -> z <= p) by (intros i a z g fin T; pose proof T as T0; destruct T as [(-> & _)|(_ & Hf)]; [pose proof (whole_before k _ _ _ _ K T0); lia|destruct (Nf _ _ _ _ Hf)]).
      split; [exact P|]. split; [exact Rl|]. split; [intros (i & a & z & g & fin & T & B); specialize (Bf _ _ _ _ _ T); lia|]. split; [exact Bf|].
      intros j [(a & z & fin & T)|(_ & _ & a & z & g & fin & Hf)]; [apply nth_error_Some_lt in T; lia|exact (Nf _ _ _ _ Hf)]. }
    destruct (ready_or k K Ne) as [R|La]; [right; auto|]. destruct (headed_dec (c_in (K_ k))) as [Hd|N]; [left|right; auto].
    split; [exact P|]. split; [exact La|]. split; [exact Hd|]. destruct (half_told k K Ne La Hd) as (g & fin & Hf). exists g, fin. split; [destruct Hf as (? & ? & ? & ? & ? & ? & ? & ? & Hf); destruct Hf as (_ & _ & _ & _ & _ & _ & _ & _ & _ & [(-> & _)|(-> & _)]); discriminate|].
    assert (T : csays k (Got to_client (num k) (kpos (K_ k)) (len (c_all (K_ k))) g fin)) by (right; auto). split; [exact T|]. split; [right; split; [reflexivity|]; split; [reflexivity|]; do 4 eexists; exact Hf|]. do 5 eexists. split; [exact T|lia].
  - split; [intros ((A & _) & (B & _)); lia|]. split; [intros ((A & _) & (B & _)); lia|]. intros ((_ & _ & _ & g & fin & _ & _ & _ & A) & (_ & _ & B & _)). exact (B A).
Qed.

(** ** The head is not there to its end *)
Definition Open_head (k : nat) : Prop := c_in (K_ k) <> [] /\ ~ Headed (c_in (K_ k)).
Lemma open_lacks k : k <= M -> Open_head k -> Lacking k.
Proof. intros K (Ne & N). destruct (ready_or k K Ne) as [R|L]; [destruct (N (ready_headed k R))|exact L]. Qed.
(** No event but one that takes nothing is possible: it reads no response and
    refuses none, and which request is next stays as it is. *)
(** IV1235 *)
Theorem head_open k : k <= M -> Open_head k ->
  (exists q os, c_wait (K_ k) = q :: os /\ (forall v, Verdict k q v -> v = CWait /\ c_end (K_ k) = EOpen \/ v = CIncomplete /\ c_end (K_ k) <> EOpen) /\ (forall r y ck, ~ Verdict k q (CRead r y ck)) /\ ~ Verdict k q CRefuse) /\
  forall e, Kstep c e (K_ k) -> taken_ev e = [] /\ refused_ev e = false /\ kpos (kapply e (K_ k)) = kpos (K_ k) /\ c_got (kapply e (K_ k)) = c_got (K_ k) /\ (exists y, c_in (kapply e (K_ k)) = c_in (K_ k) ++ y) /\ (exists os, c_wait (kapply e (K_ k)) = c_wait (K_ k) ++ os) /\ c_owner (kapply e (K_ k)) = c_owner (K_ k).
Proof.
  intros K Op. destruct (open_lacks k K Op) as (q & os & Ew & U). assert (Nr : forall r y ck, ~ Verdict k q (CRead r y ck)) by (intros r y ck V; destruct (U _ V) as [(Q & _)|(Q & _)]; discriminate Q). assert (Nx : ~ Verdict k q CRefuse) by (intros V; destruct (U _ V) as [(Q & _)|(Q & _)]; discriminate Q).
  split; [exists q, os; auto|]. intros e (Se & Oc & Fa). pose proof (pos_len k K) as Pl. assert (Nl : forall x : bytes, exists y, x = x ++ y) by (intros x; exists []; symmetry; apply app_nil_r). assert (Nw : exists o, c_wait (K_ k) = c_wait (K_ k) ++ o) by (exists []; symmetry; apply app_nil_r).
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd] in Oc, Fa; cbn [taken_ev refused_ev kapply with_mode c_got c_in c_wait]; try (repeat (split; [reflexivity|]); split; [apply Nl|]; split; [exact Nw|reflexivity]).
  - split; [reflexivity|]. split; [reflexivity|]. split; [unfold kpos; cbn [c_all c_in]; rewrite !length_app; lia|]. split; [reflexivity|]. split; [eexists; reflexivity|]. split; [exact Nw|reflexivity].
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply Nl|]. split; [eexists; reflexivity|]. unfold c_owner. cbn [c_sent c_wait]. rewrite !length_app. cbn. destruct (jn_own _ _ _ _ (Jo k K)) as [_ _ _ _ (d & Wt)]. rewrite Wt, length_app. lia.
  - destruct Oc as (_ & q' & os' & ck & Ew' & Cs & _). assert (q' = q) as -> by congruence. destruct (Nr _ _ _ Cs).
  - destruct Oc as (_ & q' & os' & Ew' & Cs & _). assert (q' = q) as -> by congruence. destruct (Nx Cs).
  - destruct Oc as (_ & Ew' & _). congruence.
Qed.

(** ** From one time to a later one *)
Lemma goes_on k k' : k <= k' -> k' <= M -> num k <= num k' /\ exists y, c_all (K_ k') = c_all (K_ k) ++ y.
Proof.
  induction 1 as [|k' L IH]; intros K; [split; [lia|exists []; symmetry; apply app_nil_r]|]. destruct (IH ltac:(lia)) as (A & y & B). destruct (hi_step _ _ _ _ H k' ltac:(lia)) as [e k2 Ks _ _|j' _ _]; cbn [w_t w_k]; [|split; [exact A|exists y; exact B]].
  rewrite taken_snoc, length_app. split; [lia|]. destruct (kapply_grows _ _ _ Ks) as (_ & _ & (x & Q) & _). fold k2 in Q. exists (y ++ x). rewrite Q, B, app_assoc. reflexivity.
Qed.
Lemma put_now k i e : k <= M -> nth_error (E_ k) i = Some e -> G k (Put to_client i (upto (E_ k) i) (upto (E_ k) (S i)) (grade_of (D.e_upto e)) (D.e_final e)) /\ G k (Answer Down i (D.e_no e)).
Proof. intros K Ee. destruct (proxy_put cd1 cd2 hostv (h k) i e Ee) as (A & B). split; (split; [exact K|left; assumption]). Qed.
(** Of all that was told before, nothing covers an octet that only came. *)
Lemma none_covers k k' i a z g fin p : k' <= k -> k <= M -> Open_head k -> kpos (K_ k) <= p -> csays k' (Got to_client i a z g fin) -> z <= p.
Proof.
  intros L K (Ne & Nh') P T. assert (K' : k' <= M) by lia. destruct (took k' (Jo k' K') (Dk k' K') (Rk k' K') _ _ _ _ _ T) as (e' & Ee' & _ & Ea' & _ & Lz & _ & Wg & _). destruct (goes_on k' k L K) as (Ln' & y & Al).
  destruct (put_now k' i e' K' Ee') as (P' & _).
  assert (Dn : i < num k -> z <= p).
  { intros Li. destruct (nth_error (taken_of (w_t (h k))) i) as [x|] eqn:X; [|apply nth_error_None in X; lia]. destruct (rr_rows _ _ _ (Rk k K) _ _ X) as (e & Ee & Wh & _). destruct (put_now k i e K Ee) as (P0 & _). rewrite Wh in P0. cbn [grade_of] in P0.
    destruct (li_full _ Ln _ _ _ _ _ _ _ _ _ _ _ P0 P') as (Q & _). pose proof (upto_le (E_ k) (S i) (num k) Li) as Q2. rewrite <- (at_pos k K) in Q2. lia. }
  destruct T as [(-> & j & Tk)|(-> & Hf)].
  - apply Dn. apply nth_error_Some_lt in Tk. lia.
  - destruct (Nat.eq_dec (num k') (num k)) as [Q|Q]; [|apply Dn; lia]. exfalso. apply Nh'. destruct (half_lacks k' _ _ _ _ K' Hf) as (_ & _ & Hd & _).
    destruct (sees_now c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do k K Ne) as (e & _ & _ & Ee & _). rewrite <- Q in Ee. destruct (put_now k _ e K Ee) as (P0 & _). destruct (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ P0 P') as (Es & _).
    destruct (rr_in _ _ _ (Rk k' K')) as (u' & A' & U'), (rr_in _ _ _ (Rk k K)) as (u & A & U). rewrite <- Q, Es, <- U' in U. rewrite Al, A', <- app_assoc in A. symmetry in A. apply cut_same in A; [|exact U]. rewrite A. apply headed_app. exact Hd.
Qed.
(** IV1237 *)
Theorem held_later k k' a z g fin : k <= k' -> k' <= M -> c_in (K_ k) <> [] -> csays k' (Got to_client (num k) a z g fin) -> a = kpos (K_ k) /\ csays k' (Paired Down (num k) (c_owner (K_ k))) /\ forall p, a <= p < len (c_all (K_ k)) -> p < z \/ g = Complete /\ z <= kpos (K_ k').
Proof.
  intros L K' Ne T. assert (K : k <= M) by lia. destruct (took k' (Jo k' K') (Dk k' K') (Rk k' K') _ _ _ _ _ T) as (e' & Ee' & _ & Ea' & _ & _ & _ & _ & Pr).
  destruct (seen_now cd1 cd2 hostv _ (Jo k K) (Dk k K) (Rk k K) Ne) as (e & q & os & Ee & _ & No & _). destruct (put_now k _ e K Ee) as (P0 & A0), (put_now k' _ e' K' Ee') as (P1 & A1). destruct (li_start _ Ln _ _ _ _ _ _ _ _ _ _ _ _ P1 P0) as (Es & _). pose proof (li_answer _ Ln _ _ _ _ _ _ A1 A0) as En.
  split; [rewrite (at_pos k K); congruence|]. split; [rewrite <- No, <- En; exact Pr|]. intros p B. pose proof T as T0. destruct T as [(-> & _)|(_ & Hf)]; [right; split; [reflexivity|exact (whole_before k' _ _ _ _ K' T0)]|left].
  destruct (half_lacks k' _ _ _ _ K' Hf) as (_ & _ & _ & _ & ->). destruct (goes_on k k' L K') as (_ & y & ->). rewrite length_app. lia.
Qed.

(** ** What the client gives up *)
Theorem quit_told k : k <= M -> c_in (K_ k) <> [] -> c_mode (K_ k) = MClosed \/ Lacking k /\ c_end (K_ k) <> EOpen -> csays k (Quit to_client (num k)).
Proof.
  intros K Ne B. split; [reflexivity|]. split; [exact Ne|]. destruct B as [B|((q & os & Ew & U) & Ce)]; [left; exact B|right]. exists q, os. split; [exact Ew|]. pose proof (client_says_ok (c_role c) (c_end (K_ k)) (req_method q) (c_in (K_ k))) as V. destruct (U _ V) as [(_ & Q)|(Q & _)]; [contradiction|]. rewrite <- Q. exact V.
Qed.

(** ** Each step *)
Definition Told (k : nat) (e : xev) : Prop := let k' := S k in match e with
| XcArrive y => c_all (K_ k') = c_all (K_ k) ++ y /\ csays k' (Arrived to_client (len (c_all (K_ k) ++ y)))
| XcStart _ q u a => csays k' (Put from_client (len (starts_of (w_t (h k)))) a (a + len u) Complete true) /\ csays k' (Generated from_client (a + len u))
| XcWrite v => csays k' (Written from_client (len (c_out (K_ k)) + len v))
| XcRead i r a z fin _ => csays k' (Got to_client (num k) a z Complete fin) /\ csays k' (Decided to_client (num k) a z) /\ csays k' (Paired Down (num k) i) /\ i = c_owner (K_ k) /\ a = kpos (K_ k) /\ forall p, a <= p < z -> csays k' (Consumed to_client p)
| XcEnd e => c_end (K_ k') <> EOpen /\ (c_in (K_ k') = [] \/ Ready k' \/ csays k' (Quit to_client (num k')))
| XcClose => csays k' (Shuts from_client) /\ (c_in (K_ k') = [] \/ csays k' (Quit to_client (num k')))
| XcQuiet => forall f, csays k' f <-> csays k f
| XcSkip _ _ _ _ _ _ => False
| XcExtra a z => a = z
| _ => False end.
(** IV1238 *)
Theorem step_told k : S k <= M -> (exists e, w_t (h (S k)) = w_t (h k) ++ [e] /\ K_ (S k) = kapply e (K_ k) /\ Told k e) \/ (w_t (h (S k)) = w_t (h k) /\ K_ (S k) = K_ k /\ jo_step (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) Nobody (w_j (h k)) (w_j (h (S k)))).
Proof.
  intros K. pose proof (Rk _ K) as Rn. pose proof (quit_told _ K) as Qt. pose proof (ready_or _ K) as Ro. assert (W : exists w, w = h (S k)) by eauto. destruct W as (w & Hw). pose proof (hi_step _ _ _ _ H k ltac:(lia)) as St. rewrite <- Hw in St.
  destruct St as [e k2 Ks _ _|j' Sj _]; [left; exists e|right; cbn [w_t w_k w_j]; rewrite <- Hw; auto]. rewrite <- Hw. cbn [w_t w_k]. split; [reflexivity|]. split; [reflexivity|]. pose proof Ks as (Se & Oc & Fa).
  assert (Et : w_t (h (S k)) = w_t (h k) ++ [e]) by (rewrite <- Hw; reflexivity). assert (Ek : K_ (S k) = kapply e (K_ k)) by (rewrite <- Hw; reflexivity).
  pose proof (rr_no _ _ _ Rn e ltac:(rewrite Et; apply in_or_app; right; left; reflexivity)) as Ne. clear Hw.
  assert (Ls : forall x : nat * nat * nat * bool, taken_ev e = [x] -> nth_error (taken_of (w_t (h (S k)))) (num k) = Some x) by (intros x Q; rewrite Et, taken_snoc, Q, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd] in Oc, Fa; unfold Told; try exact Ne.
  - rewrite Ek. split; [reflexivity|]. cbn. lia.
  - assert (Ce : c_end (K_ (S k)) <> EOpen) by (rewrite Ek; exact (proj2 Oc)). split; [exact Ce|]. destruct (c_in (K_ (S k))) as [|b0 x0] eqn:Ei; [left; reflexivity|right]. destruct (Ro ltac:(discriminate)) as [R|La]; [left; exact R|right; apply Qt; [discriminate|right; auto]].
  - destruct Fa as (_ & -> & _). rewrite Ek, Et. cbn [client_facts]. rewrite starts_snoc. split; cbn; [|rewrite length_app; lia]. split; [reflexivity|]. split; [reflexivity|]. eexists. rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|]. auto.
  - rewrite Ek. cbn. rewrite length_app. lia.
  - destruct Fa as (-> & Fa2 & _). specialize (Ls _ eq_refl). assert (T : csays (S k) (Got to_client (num k) a e Complete fin)) by (left; split; [reflexivity|eexists; exact Ls]). split; [exact T|]. split; [exists fin; exact T|]. split; [left; do 3 eexists; exact Ls|]. split; [reflexivity|]. split; [exact Fa2|]. intros p B. do 5 eexists. split; [exact T|exact B].
  - intros f. rewrite Ek, Et. exact (quiet_same c _ _ f Oc).
  - rewrite Ek. split; [reflexivity|]. destruct (c_in (kapply XcClose (K_ k))) as [|b0 x0] eqn:Ei; [left; reflexivity|right]. rewrite <- Ek in Ei. rewrite <- Ek. apply Qt; [rewrite Ei; discriminate|left; rewrite Ek; reflexivity].
Qed.
End WHOLE.

(** ** In the words of SD 2.0 *)
Section AS_OF.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Variables (h : nat -> whole cd1 cd2 hostv) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Domain_w cd1 cd2 hostv (h M)).
(** IV1236.  The execution is looked at up to the time [M] at which the
    octets are only there; an execution that goes on is one with a later
    [M]. *)
Theorem head_open_none p : Open_head cd1 cd2 hostv h M -> kpos (w_k (h M)) <= p -> let G := Upto_w c cd1 cd2 hostv h M in
  (forall a z v, Did G (TRDesync.Got to_client a z v) -> z <= p) /\ (forall q, ~ Did G (TRDesync.Used (to_client, p) q)) /\ (forall k, ~ G k (Consumed to_client p)) /\ (p < len (c_all (w_k (h M))) -> G M (Arrived to_client (S p)) /\ G M (Written to_client (S p))).
Proof.
  intros Op P G. assert (Cv : forall k i a z g fin, G k (Got to_client i a z g fin) -> z <= p).
  { intros k i a z g fin (K & [J|C]); [discriminate J|]. exact (none_covers c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do M k i a z g fin p K (le_n M) Op P C). }
  split; [intros a z v D; inversion D; subst; eapply Cv; eassumption|]. split; [intros q D; inversion D; subst; match goal with T : G _ (Got _ _ _ _ _ _) |- _ => apply Cv in T; lia end|].
  split; [intros k (K & [J|(i & a & z & g & fin & T & B)]); [discriminate J|specialize (Cv k i a z g fin (conj K (or_intror T))); lia]|].
  intros L. assert (Ar : client_facts c (w_t (h M)) (w_k (h M)) (Arrived to_client (S p))) by exact L. split; [split; [apply le_n|right; exact Ar]|]. exact (lift c cd1 cd2 hostv h M _ _ (proj1 (proj2 (client_shown c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do M _ (le_n M) Ar)))).
Qed.
End AS_OF.
