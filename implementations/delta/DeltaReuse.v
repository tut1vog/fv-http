(** * IV1017 (file DeltaReuse): what a pair of implementations has to show

    [no_desync_any]: whatever two implementations are behind one client, let
    [F k f] be the facts that are read from their states and [Pt] the
    messages that a reader is in the midst of.  Then three things are enough
    for no desync in the sense of SD 2.0:
    - [Laid F M]: the facts lie in order on the lines ([DeltaLaid]);
    - of a request that is read in part, the sender has a message there, for
      the same exchange, that goes and was sent at least so far;
    - the same of a response.
    HAProxy with nginx is one instance ([DeltaNoDesync]).  The statement and
    its proof use no constant of an implementation; scripts/check-iv-xi.sh
    checks it.  That the facts are those of the program, and that none is left
    out, is no part of it: each instance has to show that by itself.
    No axiom. *)
From Stdlib Require Import List Arith.
From FvHttp Require Import Bytes RRole HFSeq HFXOctets.
From IVDelta Require Import DeltaFact DeltaLaid DeltaFactTR DeltaCore DeltaHalf.
From FvHttp Require TRUnits TRHistMade.
Local Open Scope nat_scope.

Theorem no_desync_any (F : nat -> ifact -> Prop) (M : nat) (Pt : nat -> conn -> dir -> nat -> nat -> nat -> Prop) :
  Laid F M ->
  (forall k c i a z, Pt k c ToServer i a z -> exists n s, F k (FPut c i a n) /\ F k (FSent c ToServer s) /\ a < z <= a + n /\ z <= length s) ->
  (forall k c i a z, Pt k c ToClient i a z -> exists s, F k (FSent c ToClient s) /\ a < z <= length s /\
    ((exists p t fin, F k (FGave c p i a t fin) /\ z <= a + length t) \/ exists g, c = Front /\ F k (FGoing g) /\ go_at g = a /\ go_no g = i /\ z <= a + length (go_text g))) ->
  ~ TRUnits.Desync_u (Did_h F Pt) (Took_h F Pt) (Unsent_h F Pt).
Proof. intros L Ask Rsp. exact (TRHistMade.five_enough_u _ _ _ _ (backed_half F M L Pt Ask Rsp) (units_half F M L Pt Ask Rsp)). Qed.
