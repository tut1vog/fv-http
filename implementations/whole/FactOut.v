(** * FS88 (file FactOut): an execution that the strict grammar of HF keeps
      out

    The facts of the connection between the two servers are about those
    histories whose requests there are of the strict grammar
    ([OverNgx.Writes]).  This is not true of every history of the functions:
    [PoolWideWit.odd_strict] has one, with the name [a@b] in the
    configuration of the proxy.

    - [odd_out]: no execution of HF has a client that writes those octets,
      whatever follows them, its configuration, and what its server does.
      So there is no fact of HF to compare with: what is lost is the whole
      connection, and it is HF that does not have it;
    - [odd_apart]: one such history of the functions, in their domain, and
      with the judgement of the wide record of DELTA on it.

    The configuration is one of the model; no claim is made that nginx takes
    such a name.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun Response RRole HFContext HFOctets HFServerRead HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets.
From DMCommon Require Import Facts Compose.
From IVPair Require Import PoolView PoolUp PoolSeen.
From IVPair Require PoolWorld.
From DMNgxProxy Require Import NgxProxy.
From DMJoint Require Import PairTwo.
From DMJoint Require ReqMade.
From FvHttp Require Main TRLinkReal.
From IVPair Require WholeWit.
From IVWhole Require Import PoolWide PoolWideWit.
Import ListNotations.
Set Default Goal Selector "!".

Lemma odd_read v : match spec strict (upw ++ v) with OAccept _ _ _ => False | _ => True end.
Proof. vm_compute. exact I. Qed.
Lemma odd_text u q cl v w : ReqOctets strict u q cl -> u ++ v <> upw ++ w.
Proof.
  intros U E. pose proof (proj2 U v) as R. cbv beta in R. rewrite E in R.
  destruct (Main.spec_complete strict _ _ _ _ R) as (r & c & S & _). pose proof (odd_read w) as O. rewrite S in O. exact O.
Qed.
(** ** What is out on the side of HF *)
Theorem odd_out c d t b : XRun c d t b -> forall v, c_out (fst b) <> upw ++ v.
Proof.
  destruct b as [k s]. intros X v E. cbn [fst] in E. destruct (begun_sent _ _ _ _ _ X) as (us & _ & _ & Ec & F).
  rewrite E in Ec. inversion F as [A B|q u qs us' (cl & U) _ A B]; subst us.
  - discriminate Ec.
  - cbn [concat] in Ec. rewrite <- app_assoc in Ec. exact (odd_text _ _ _ _ _ U Ec).
Qed.
(** ** And what is there on the side of the functions *)
Theorem odd_apart (ro : rrole) (lv : level) : let cc := (fun _ : nat => WholeWit.cw ro lv) in
  exists h M, PoolWorld.phist_w cc cdp cdr hostw h M /\ Odd (h M) /\ ReqMade.HostOk hostw /\ (forall qu, ~ Up_asks hostw h M 0 qu) /\
    (forall c d t b, XRun c d t b -> forall v, c_out (fst b) <> upw ++ v) /\
    forall ck sc, c_persist ck = true /\ k_persist sc = true /\ k_lv sc = Must ->
      exists g N Ls w1 w2 Ws K t, Joint_wide cc cdp cdr hostw ck sc h M g N Ls w1 w2 Ws K t /\
        TRLinkReal.Registers _ _ t (real_wide cdp cdr ck sc h M t) /\ ~ TRLinkReal.Real_desync _ _ (real_wide cdp cdr ck sc h M t).
Proof.
  intros cc. destruct (odd_strict ro lv) as (h & M & H & O_ & Hk & No & _ & W). exists h, M. split; [exact H|]. split; [exact O_|]. split; [exact Hk|]. split; [exact No|]. split; [intros c d t b; apply odd_out|].
  intros ck sc Pc. exact (proj2 (W ck sc Pc)).
Qed.
