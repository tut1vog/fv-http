(** * HS-IV-R: the normal prefix and the one record at the end

    [theories/HSNeed.v] cut the question down: the property needs only
    [HFMulti.GotInv] (HS370), and only the filing and answering steps can
    break it (HS371).  [HFMulti.GotInv] is stated index by index, so the
    separation HS372 asks for is available directly: the indices other
    than one exceptional [n], and the clause at [n] itself.

    What this file adds is the two directions of that split and the case
    that makes it worth having: where the client has filed nothing at the
    exceptional index and that index is not below its own, the clause at
    [n] is vacuous, so the whole invariant follows from the prefix.  That
    is the shape the timeout entries of HS-IV-Q have -- the connection's
    own 408 sits at or past the client's index, with no record filed
    there -- and it is why [HSNeed.idle_head_minvc] went through by
    computation.

    No new execution domain is added, and nothing here weakens what a
    step asks for: the steps still take the whole of [HSIdle.MInvC].
    Carrying the split through the induction is HS375 onwards. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HSGot HSFree HSIdle HSLimit HSClose HSFixed HSRHead HSAlign HSMinv HSPlace HSAhead HSTimeout HSNeed HFDuplexEx HFMultiEx SORead SOResp.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS372: the invariant, split at one index

    [GotAt] is [HFMulti.GI]'s clause at a single index, [GotInvBut] is
    the conjunction of all the others. *)
Definition GotAt (i : nat) (k : cconn) (s : sconn) : Prop :=
  exists ws, nth_error (vgroups s) i = Some ws /\
    Forall2 SentAs (firstn (length (got_of i (c_got k))) ws) (got_of i (c_got k)) /\
    (i < c_owner k -> length (got_of i (c_got k)) = length ws).

Definition GotInvBut (n : nat) (k : cconn) (s : sconn) : Prop :=
  forall i, i <> n -> got_of i (c_got k) <> [] \/ i < c_owner k -> GotAt i k s.

Theorem gotinv_at k s : GotInv k s <-> forall i, (got_of i (c_got k) <> [] \/ i < c_owner k) -> GotAt i k s.
Proof. split; intros H i; exact (H i). Qed.

Theorem gotinv_but n k s : GotInv k s -> GotInvBut n k s.
Proof. intros G i _ H. exact (G i H). Qed.

Theorem gotinv_tail n k s : GotInv k s -> got_of n (c_got k) <> [] \/ n < c_owner k -> GotAt n k s.
Proof. intros G H. exact (G n H). Qed.

Theorem gotinv_of_but n k s : GotInvBut n k s ->
  (got_of n (c_got k) <> [] \/ n < c_owner k -> GotAt n k s) -> GotInv k s.
Proof.
  intros B T i H. destruct (Nat.eq_dec i n) as [->|Ne]; [exact (T H)|exact (B i Ne H)].
Qed.

(** ** HS373: when the clause at the exceptional index is vacuous

    Nothing filed there, and the index not below the client's own.  Then
    the prefix alone gives the invariant -- no condition on that index's
    group, its framing, or its method. *)
Theorem gotinv_of_but_quiet n k s : GotInvBut n k s -> got_of n (c_got k) = [] -> c_owner k <= n ->
  GotInv k s.
Proof.
  intros B Z Le. apply (gotinv_of_but n k s B). intros [N|Lt]; [destruct (N Z)|lia].
Qed.

(** The index the connection's own record sits at has that shape as soon
    as the client has filed nothing there and has not passed it. *)
Corollary gotinv_tail_free n k s : GotInvBut n k s -> (forall r, ~ In (n, r) (c_got k)) ->
  c_owner k <= n -> GotInv k s.
Proof.
  intros B Ni Le.
  assert (Z : got_of n (c_got k) = []).
  { destruct (got_of n (c_got k)) as [|r l] eqn:E; [reflexivity|].
    exfalso. apply (Ni r). apply in_got_of. rewrite E. left. reflexivity. }
  exact (gotinv_of_but_quiet n k s B Z Le).
Qed.

(** ** HS374: the timeout entries have that shape

    On the idle-head state the exceptional index is 0, the client has
    filed nothing, and its own index is 0 as well -- which is why
    [HSNeed.idle_head_minvc]'s first component came out by computation.
    Stated through the split, so the next round can use it on runs
    rather than on that one state. *)
Theorem idle_head_gotinv_split m : GotInvBut 0 dk3 (ref_s2 m) -> GotInv dk3 (ref_s2 m).
Proof.
  intros B. apply (gotinv_of_but_quiet 0 dk3 (ref_s2 m) B); [reflexivity|].
  unfold c_owner. cbn [c_sent c_wait dk3 length]. lia.
Qed.

(** And the split is not vacuous in the other direction either: at that
    state every index is exceptional in the weak sense -- the prefix
    condition holds for every [n] -- so the invariant there rests on no
    group at all. *)
Theorem idle_head_but m n : GotInvBut n dk3 (ref_s2 m).
Proof.
  intros i _ [N|Lt]; [cbn [c_got dk3 got_of] in N; destruct (N eq_refl)|].
  exfalso. revert Lt. unfold c_owner. cbn [c_sent c_wait dk3 length]. lia.
Qed.

(** ** What the split does not do

    It is a restatement of [HFMulti.GotInv], index by index, and nothing
    more: the steps of [HSIdle] still take the whole of [HSIdle.MInvC],
    and [HSNeed.GotInvKept]'s premise is still undecided.  What it gives
    is the place to put a weaker clause at the exceptional index once the
    induction is rebuilt -- and the proof that where nothing is filed
    there, no clause is needed at all. *)
Theorem gotinv_split_roundtrip n k s :
  GotInv k s <-> (GotInvBut n k s /\ (got_of n (c_got k) <> [] \/ n < c_owner k -> GotAt n k s)).
Proof.
  split.
  - intros G. split; [exact (gotinv_but n k s G)|exact (gotinv_tail n k s G)].
  - intros (B & T). exact (gotinv_of_but n k s B T).
Qed.
