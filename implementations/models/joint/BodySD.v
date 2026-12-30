(** * DELTA39, DELTA78: the facts of a communication in the words of SD 2.0

    With [PairSD], which is the same for the older domain, and its witness
    [PairSDWit], the only file of DELTA that names SD 2.0 ([TRCommon.fact],
    [TRDesync.deed], [TRUnits]).  No model and no other
    proof of DELTA depends on it, and nothing here is assumed of a judgement.

    - [Said F], [Did F]: the facts for the core, and the deeds for the desync
      that is defined by itself, each taken from the facts of [CommFacts] on
      its own.  [F k f]: at moment [k] the state said [f];
    - [Took_D], [Unsent_D]: which octets a reader took for which exchange, and
      which it has although no writer made them.  [none_unsent]: on the
      connection between the two nginx there is no octet of the second kind;
    - [Facts_D], [Deeds_D]: all this of a history of the joint system.
      [facts_d_kept], [deeds_d_kept]: a longer history keeps them;
    - [exchange_told]: an exchange that went through whole leaves every link of
      it among the facts and the deeds.  So the mapping is not empty where
      there is something to tell.

    What a writer says of a message goes no farther than what it has written.
    A decision on the framing ([Decided]) is not turned into a claim: SD 2.0 has
    none for a message that was not read yet.

    A body in chunks has no fact of its own here: a message goes from its first
    octet to its last, framing and all, and which of its octets are content is
    said in [BodyBytes].  A response to a refused request is an answer to a
    request that was [Quit]; [S_answer] tells of it only if at some moment a part
    of the request had been got, since there is no place to point to otherwise.

    There is no claim here that the facts satisfy the core, or that they back
    the deeds, or that there is no desync.  That is for IV to show; what it has
    to add is in docs/delta-ii-c.md.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia.
From Stdlib Require Cantor.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser FwdSer ReqFwd Pair ReqFwdSp HFOctets.
From FvHttp Require TRCommon TRDesync TRUnits.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun RespHead PassOn.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PartRead ReadEnd ChunkPass BodyPair BodyAgree BodySide BodyFacts BodyCause BodyStop.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation answering := (Line (Up 0) ToClient).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** The names *)
(** An exchange is a connection and the number of the request on it, as one
    number. *)
Definition xid (c : conn) (i : nat) : nat := match c with Down => 2 * i | Up k => 2 * Cantor.to_nat (k, i) + 1 end.
Lemma xid_one c i c' i' : xid c i = xid c' i' -> c = c' /\ i = i'.
Proof.
  destruct c as [|k], c' as [|k']; unfold xid; intros H; [split; [reflexivity|lia]|exfalso; lia|exfalso; lia|]. assert (E : Cantor.to_nat (k, i) = Cantor.to_nat (k', i')) by lia. apply Cantor.to_nat_inj in E. injection E as -> ->. auto.
Qed.
Local Abbreviation tfact := (@TRCommon.fact nat line).
Local Abbreviation tdeed := (TRDesync.deed line).

Section OF.
Variable F : nat -> cfact -> Prop.
(** Whose exchange a message is of, as its writer has it: a request opens its
    own, a response is of the request at which it was given. *)
Definition Of (k : nat) (l : line) (i x : nat) : Prop := match ln_way l with ToServer => x = xid (ln_conn l) i | ToClient => exists j, F k (Answer (ln_conn l) i j) /\ x = xid (ln_conn l) j end.
(** The request [j] begins at [q], as the server of the connection reads it. *)
Definition Stands (c : conn) (j q : nat) : Prop := exists k z g fin, F k (Got (Line c ToServer) j q z g fin).
(** Given up: by its writer, or because the connection was closed before the
    rest was made or written. *)
Definition Broke (k : nat) (l : line) (i a z : nat) (g : grade) (fin : bool) : Prop := F k (Put l i a z g fin) /\ (g = GivenUp \/ (F k (Shuts l) /\ (g = SoFar \/ ~ F k (Written l z)))).
Definition read_ext (g : grade) : TRCommon.ext := match g with Complete => TRCommon.Whole | _ => TRCommon.Part end.

Inductive Said : tfact -> Prop :=
| S_part k l i a z g fin n x : F k (Put l i a z g fin) -> F k (Written l n) -> a < n -> n <= z -> Of k l i x -> Said (TRCommon.Says (TRCommon.Claim (Some x) l a n TRCommon.Part fin))
| S_whole k l i a z fin x : F k (Put l i a z Complete fin) -> F k (Written l z) -> a < z -> Of k l i x -> Said (TRCommon.Says (TRCommon.Claim (Some x) l a z TRCommon.Whole fin))
| S_broken k l i a z g fin n x : Broke k l i a z g fin -> F k (Written l n) -> a < n -> n <= z -> Of k l i x -> Said (TRCommon.Says (TRCommon.Claim (Some x) l a n TRCommon.Broken fin))
| S_took k c i a z g fin : F k (Got (Line c ToServer) i a z g fin) -> a < z -> Said (TRCommon.Says (TRCommon.Claim None (Line c ToServer) a z (read_ext g) fin))
| S_read k c i j a z g fin : F k (Got (Line c ToClient) i a z g fin) -> F k (Paired c i j) -> a < z -> Said (TRCommon.Says (TRCommon.Claim (Some (xid c j)) (Line c ToClient) a z (read_ext g) fin))
| S_answer k c i j a z g fin q : F k (Answer c i j) -> F k (Put (Line c ToClient) i a z g fin) -> Stands c j q -> Said (TRCommon.Answers (Line c ToClient, a) (Line c ToServer, q))
| S_from k k' i u m a z g fin a' z' g' fin' : F k (Source i u m) -> F k (Put to_client i a z g fin) -> F k' (Put (Line (Up u) ToClient) m a' z' g' fin') -> Said (TRCommon.Relays (to_client, a) (Line (Up u) ToClient, a'))
| S_behalf k u j n a z g fin q : F k (Behalf u j n) -> F k (Put (Line (Up u) ToServer) j a z g fin) -> Stands Down n q -> Said (TRCommon.Relays (Line (Up u) ToServer, a) (from_client, q))
| S_own k i a z g fin : F k (SelfMade i) -> F k (Put to_client i a z g fin) -> Said (TRCommon.Own (to_client, a))
(** The models have no step that leaves HTTP: 101 and CONNECT are outside. *)
| S_over k c i a z g : F k (Put (Line c ToClient) i a z g true) -> Said (TRCommon.Exits (Line c ToClient, a) false)
| S_over_read k c i a z g : F k (Got (Line c ToClient) i a z g true) -> Said (TRCommon.Exits (Line c ToClient, a) false).

Definition then_ (fin : bool) : TRDesync.fate := if fin then TRDesync.Ends_ else TRDesync.Goes_on.
Inductive Did : tdeed -> Prop :=
| D_part k l i a z g fin n : F k (Put l i a z g fin) -> F k (Written l n) -> a < n -> n <= z -> Did (TRDesync.Put l a n TRDesync.Open_)
| D_whole k l i a z fin : F k (Put l i a z Complete fin) -> F k (Written l z) -> a < z -> Did (TRDesync.Put l a z TRDesync.Over)
| D_broken k l i a z g fin n : Broke k l i a z g fin -> F k (Written l n) -> a < n -> n <= z -> Did (TRDesync.Put l a n TRDesync.Cut)
| D_got k l i a z g fin : F k (Got l i a z g fin) -> a < z -> Did (TRDesync.Got l a z (match g with Complete => true | _ => false end))
| D_asked k c i a z g fin n : F k (Put (Line c ToServer) i a z g fin) -> F k (Written (Line c ToServer) n) -> a < n -> a < z -> Did (TRDesync.Asked (Line c ToServer, a) (xid c i))
| D_then k c i a z g fin n : F k (Put (Line c ToClient) i a z g fin) -> F k (Written (Line c ToClient) n) -> a < n -> a < z -> Did (TRDesync.Then_ false (Line c ToClient, a) (then_ fin))
| D_then_read k c i a z g fin : F k (Got (Line c ToClient) i a z g fin) -> a < z -> Did (TRDesync.Then_ true (Line c ToClient, a) (then_ fin))
| D_made k c i j a z g fin q : F k (Answer c i j) -> F k (Put (Line c ToClient) i a z g fin) -> Stands c j q -> Did (TRDesync.Made_at (Line c ToClient, a) (Line c ToServer, q))
| D_used k c i j a z g fin p : F k (Got (Line c ToClient) i a z g fin) -> F k (Paired c i j) -> a <= p < z -> Did (TRDesync.Used (Line c ToClient, p) (xid c j))
| D_passed k k' i u m n a z g fin a' z' g' fin' q : F k (Source i u m) -> F k (Put to_client i a z g fin) -> F k (Answer Down i n) -> F k' (Put (Line (Up u) ToClient) m a' z' g' fin') -> Stands Down n q -> Did (TRDesync.Passed (to_client, a) (Line (Up u) ToClient, a') (from_client, q))
| D_behalf k u j n a z g fin q : F k (Behalf u j n) -> F k (Put (Line (Up u) ToServer) j a z g fin) -> Stands Down n q -> Did (TRDesync.Behalf (Line (Up u) ToServer, a) (from_client, q)).

(** For the wider desync, of units: what a requester took, and what is there
    for a reader and was made by nobody. *)
Definition Took_D (l : line) (p x : nat) : Prop := exists k c i j a z g fin, l = Line c ToClient /\ F k (Got l i a z g fin) /\ F k (Paired c i j) /\ a <= p < z /\ x = xid c j.
Definition Unsent_D (l : line) (p : nat) : Prop := exists k, F k (Arrived l (S p)) /\ ~ F k (Generated l (S p)).
End OF.

(** *** More to look at *)
(** [F'] tells of more moments, and of those of [F] nothing else. *)
Definition Goes (F F' : nat -> cfact -> Prop) : Prop := (forall k f, F k f -> F' k f) /\ forall k f g, F k f -> F' k g -> F k g.
Section MORE.
Variables F F' : nat -> cfact -> Prop.
Hypothesis G : Goes F F'.
Lemma of_more k l i x : Of F k l i x -> Of F' k l i x.
Proof. destruct G as (A & _). unfold Of. destruct (ln_way l); [auto|]. intros (j & H & E). eauto. Qed.
Lemma stands_more c j q : Stands F c j q -> Stands F' c j q.
Proof. destruct G as (A & _). intros (k & z & g & fin & H). exists k, z, g, fin. auto. Qed.
Lemma broke_more k l i a z g fin : Broke F k l i a z g fin -> Broke F' k l i a z g fin.
Proof. destruct G as (A & R). intros (P & [E|(S & [E|N])]); (split; [auto|]); [auto|right; auto|]. right. split; [auto|]. right. intros X. exact (N (R _ _ _ P X)). Qed.
Theorem said_more x : Said F x -> Said F' x.
Proof. pose proof (proj1 G) as A. pose proof of_more as O. pose proof stands_more as T. pose proof broke_more as K. intros S. destruct S; [eapply S_part|eapply S_whole|eapply S_broken|eapply S_took|eapply S_read|eapply S_answer|eapply S_from|eapply S_behalf|eapply S_own|eapply S_over|eapply S_over_read]; eauto. Qed.
Theorem did_more x : Did F x -> Did F' x.
Proof. pose proof (proj1 G) as A. pose proof stands_more as T. pose proof broke_more as K. intros S. destruct S; [eapply D_part|eapply D_whole|eapply D_broken|eapply D_got|eapply D_asked|eapply D_then|eapply D_then_read|eapply D_made|eapply D_used|eapply D_passed|eapply D_behalf]; eauto. Qed.
End MORE.

Section PAIR.
Variables (cd1 cd2 : D.code) (hostv : bytes) (Cl : bytes -> bytes -> bytes -> Prop) (B : bytes).
Local Abbreviation Jt := (joint (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2)).
Local Abbreviation Dom := (BodyDomain cd1 cd2 hostv Cl B).
Local Abbreviation History := (jo_hist (Y.nginx_proxy_body cd1 (zs hostv)) (NB.nginx_body cd2) Cl B).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation jsays := (jsays cd1 cd2 hostv).
Local Abbreviation inv j Do := (pair_inv cd1 cd2 hostv Cl B Ct1 Ct2 Nh Ex j Do).
Local Abbreviation good_of := (good_of cd1 cd2 hostv Cl B).

(** ** Of a history *)
Definition Upto (h : nat -> Jt) (M k : nat) (f : cfact) : Prop := k <= M /\ jsays (h k) f.
Definition Facts_D (h : nat -> Jt) (M : nat) : tfact -> Prop := Said (Upto h M).
Definition Deeds_D (h : nat -> Jt) (M : nat) : tdeed -> Prop := Did (Upto h M).
Definition Units_D (h : nat -> Jt) (M : nat) : line -> nat -> nat -> Prop := Took_D (Upto h M).
Definition Loose_D (h : nat -> Jt) (M : nat) : line -> nat -> Prop := Unsent_D (Upto h M).
Lemma upto_goes h h' M N : Same h h' M -> M <= N -> Goes (Upto h M) (Upto h' N).
Proof. intros E L. split; [intros k f (K & X); split; [lia|]; rewrite <- (E k K); exact X|]. intros k f g (K & _) (_ & X). split; [exact K|]. rewrite (E k K). exact X. Qed.
Theorem facts_d_kept h h' M N x : Same h h' M -> M <= N -> Facts_D h M x -> Facts_D h' N x.
Proof. intros E L. exact (said_more _ _ (upto_goes _ _ _ _ E L) x). Qed.
Theorem deeds_d_kept h h' M N x : Same h h' M -> M <= N -> Deeds_D h M x -> Deeds_D h' N x.
Proof. intros E L. exact (did_more _ _ (upto_goes _ _ _ _ E L) x). Qed.
(** The connection between the two brings nothing that was not made. *)
Theorem none_unsent h M w p : History h M -> Dom (h M) -> ~ Loose_D h M (Line (Up 0) w) p.
Proof.
  intros H Do (k & (K & A) & N). apply N. split; [exact K|]. pose proof (sent_up _ _ _ _ _ Ct1 Ct2 Nh Ex (h k) w (hist_dom _ _ _ _ _ h M H Do k K)) as (U1 & U2 & U3). unfold jsays, BodyFacts.jsays in *. cbn [says] in *. lia.
Qed.

(** ** An exchange that went through *)
(** [qc], [qo]: where the client's request and the proxy's begin, [zo] the end
    of the second; the origin's response goes from [ro] to [yo], and the
    response to the client from [rc] to [yc]. *)
Record Told (S : tfact -> Prop) (D : tdeed -> Prop) (m n qc qo zo ro yo rc yc : nat) : Prop := mkTold {
  to_some : qo < zo /\ ro < yo /\ rc < yc;
  to_ask : S (TRCommon.Says (TRCommon.Claim (Some (xid (Up 0) m)) asking qo zo TRCommon.Whole true)) /\ S (TRCommon.Says (TRCommon.Claim None asking qo zo TRCommon.Whole true));
  to_reply : S (TRCommon.Says (TRCommon.Claim (Some (xid (Up 0) m)) answering ro yo TRCommon.Whole true));
  to_down : S (TRCommon.Says (TRCommon.Claim (Some (xid Down n)) to_client rc yc TRCommon.Whole true));
  to_answers : S (TRCommon.Answers (answering, ro) (asking, qo)) /\ S (TRCommon.Answers (to_client, rc) (from_client, qc));
  to_relays : S (TRCommon.Relays (asking, qo) (from_client, qc)) /\ S (TRCommon.Relays (to_client, rc) (answering, ro));
  to_over : S (TRCommon.Exits (answering, ro) false) /\ S (TRCommon.Exits (to_client, rc) false);
  to_put : D (TRDesync.Put asking qo zo TRDesync.Over) /\ D (TRDesync.Put answering ro yo TRDesync.Over) /\ D (TRDesync.Put to_client rc yc TRDesync.Over);
  to_got : D (TRDesync.Got asking qo zo true) /\ D (TRDesync.Got answering ro yo true);
  to_made : D (TRDesync.Asked (asking, qo) (xid (Up 0) m)) /\ D (TRDesync.Made_at (answering, ro) (asking, qo)) /\ forall p, ro <= p < yo -> D (TRDesync.Used (answering, p) (xid (Up 0) m));
  to_then : D (TRDesync.Then_ false (answering, ro) TRDesync.Ends_) /\ D (TRDesync.Then_ true (answering, ro) TRDesync.Ends_);
  to_passed : D (TRDesync.Behalf (asking, qo) (from_client, qc)) /\ D (TRDesync.Passed (to_client, rc) (answering, ro) (from_client, qc)) }.
Theorem exchange_told h M i m qo zo ro yo rc yc : Dom (h M) -> qo < zo -> ro < yo -> rc < yc -> jsays (h M) (Source i 0 m) -> jsays (h M) (Got asking m qo zo Complete true) -> jsays (h M) (Got answering m ro yo Complete true) ->
  jsays (h M) (Put to_client i rc yc Complete true) -> jsays (h M) (Written to_client yc) -> exists n qc, jsays (h M) (Behalf 0 m n) /\ jsays (h M) (Answer Down i n) /\ Told (Facts_D h M) (Deeds_D h M) m n qc qo zo ro yo rc yc.
Proof.
  intros Do Lq Lr Lc Sr Gq Gr Pc Wc. destruct (passed_cause _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ Do Sr) as (_ & n & [(a & z & qc & zc & [As Af Ac] & _) Ga Tk _ Fo _]).
  destruct (whole_was_written _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ _ _ Do Gq) as (Pq & _ & Wq). destruct (whole_was_written _ _ _ _ _ Ct1 Ct2 Nh Ex _ _ _ _ _ _ Do Gr) as (Pr & _ & Wr).
  exists n, qc. split; [exact Af|]. split; [exact Fo|]. assert (U : forall f, jsays (h M) f -> Upto h M M f) by (intros f X; split; [apply le_n|exact X]). apply U in Sr, Gq, Gr, Pc, Wc, As, Af, Ac, Ga, Tk, Fo, Pq, Wq, Pr, Wr.
  assert (S1 : Stands (Upto h M) (Up 0) m qo) by (exists M; eauto 8). assert (S2 : Stands (Upto h M) Down n qc) by (exists M; eauto 8). unfold Facts_D, Deeds_D. split.
  - auto.
  - split; [eapply S_whole; eauto; reflexivity|]. exact (S_took _ _ _ _ _ _ _ _ Gq Lq).
  - exact (S_read _ _ _ _ _ _ _ _ _ Gr Tk Lr).
  - eapply S_whole; eauto. exists n. auto.
  - split; eapply S_answer; eauto.
  - split; [eapply S_behalf; eauto|eapply S_from; eauto].
  - split; eapply S_over; eauto.
  - split; [|split]; eapply D_whole; eauto.
  - split; [exact (D_got _ _ _ _ _ _ _ _ Gq Lq)|exact (D_got _ _ _ _ _ _ _ _ Gr Lr)].
  - split; [eapply D_asked; eauto|]. split; [eapply D_made; eauto|]. intros p L. eapply D_used; eauto.
  - split; [exact (D_then _ _ _ _ _ _ _ _ _ Pr Wr Lr Lr)|exact (D_then_read _ _ _ _ _ _ _ _ Gr Lr)].
  - split; [eapply D_behalf; eauto|eapply D_passed; eauto].
Qed.
End PAIR.
