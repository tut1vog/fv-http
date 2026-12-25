(** * HS-IV-L D: a response that has only partly arrived

    [HSTrack] and [HSChain] assume the group's octets are already in the
    client's buffer.  The way to lift that is to show what a client can
    and cannot do while only part of the first response has arrived: it
    cannot read that response, and it cannot refuse and skip it.  Both
    come straight out of HF, as the cross review pointed out — no new
    machinery, and in particular no claim that the client must wait: it
    may still close, send another request, or do anything else its own
    steps allow. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS243: a proper prefix of the first response cannot be read

    A successful read off [xs] consumes exactly the first response's
    octets: [xs = u ++ x'].  So the input is at least as long as that
    response. *)
Theorem front_cut ro e m u r k0 v xs b r' x' k' : RspOctets rstrict m u r k0 -> u ++ v = xs ++ b ->
  ClientSays ro e m xs (CRead r' x' k') -> xs = u ++ x' /\ length u <= length xs.
Proof.
  intros U E C. destruct (front_read ro e m u r k0 v xs b r' x' k' U E C) as (_ & Ev & _).
  assert (Ex : u ++ x' = xs).
  { apply (app_inv_tail b). rewrite <- app_assoc, <- Ev. exact E. }
  split; [symmetry; exact Ex|]. rewrite <- Ex, length_app. lia.
Qed.

Corollary no_early_read ro e m u r k0 v xs b : RspOctets rstrict m u r k0 -> u ++ v = xs ++ b ->
  length xs < length u -> forall r' x' k', ~ ClientSays ro e m xs (CRead r' x' k').
Proof.
  intros U E L r' x' k' C. destruct (front_cut _ _ _ _ _ _ _ _ _ _ _ _ U E C) as (_ & Lu). lia.
Qed.

(** ** HS244: nor can it be refused and skipped

    [HFMulti.no_refuse] already says this for an input that is any prefix
    of the response's octets, so a partly arrived response is covered. *)
Corollary no_early_skip ro e m u r k0 v xs b : RspOctets rstrict m u r k0 -> u ++ v = xs ++ b ->
  ~ ClientSays ro e m xs CRefuse.
Proof. intros U E. exact (no_refuse ro e m u r k0 v xs b U E). Qed.

(** Put together on the client's own steps: while only a proper prefix of
    the group's first response has arrived, no step of the client files a
    record, none moves the owner index, and the waiting request stays at
    the head of the queue.  The client may still take any other step —
    bytes arriving, another request sent, writing, going quiet, learning
    the end of the input, closing. *)
Theorem partial_no_record c k k2 q os ws w h u r0 k0 w0 : reads k -> c_wait k = q :: os ->
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  w = u ++ w0 -> RspOctets rstrict (req_method q) u r0 k0 ->
  (exists bb, u = c_in k ++ bb /\ bb <> []) ->
  KStep c k k2 -> c_got k2 = c_got k /\ c_owner k2 = c_owner k /\ exists os2, c_wait k2 = q :: os2.
Proof.
  intros Rd Ew W Ewf U (bb & Eu & Nb) S0.
  assert (E0 : u ++ w0 = c_in k ++ (bb ++ w0)) by (rewrite Eu, app_assoc; reflexivity).
  assert (Lu : length (c_in k) < length u)
    by (rewrite Eu, length_app; destruct bb; [contradiction|cbn [length]; lia]).
  destruct S0 as [y ? ?|e0 ? ?|q0 u1 cl ? ? ? ? ? J|v u1 ? ?|q0 os0 r1 x0 k1 ? Ew0 Cs Ff|q0 os0 r1 x0 k1 ? Ew0 Cs Ff|q0 os0 st x0 ? Ew0 Cr Sk|n0 ? Ew0 ? ?|?|];
    cbn [c_got c_wait c_sent c_in];
    try (split; [reflexivity|]; split; [reflexivity|exists os; exact Ew]).
  - (* K_start: the queue grows behind, the owner index does not move *)
    split; [reflexivity|]. split.
    + unfold c_owner. cbn [c_sent c_wait]. rewrite !length_app. cbn [length]. lia.
    + exists (os ++ [q0]). rewrite Ew. reflexivity.
  - (* K_interim: needs the whole first response *)
    exfalso. rewrite Ew in Ew0. assert (Eq : q0 = q) by congruence. subst q0.
    exact (no_early_read (c_role c) (c_end k) (req_method q) u r0 k0 w0 (c_in k) (bb ++ w0) U E0 Lu r1 x0 k1 Cs).
  - (* K_final: the same *)
    exfalso. rewrite Ew in Ew0. assert (Eq : q0 = q) by congruence. subst q0.
    exact (no_early_read (c_role c) (c_end k) (req_method q) u r0 k0 w0 (c_in k) (bb ++ w0) U E0 Lu r1 x0 k1 Cs).
  - (* K_skip: cannot refuse a response whose octets are arriving *)
    exfalso. rewrite Ew in Ew0. assert (Eq : q0 = q) by congruence. subst q0.
    exact (no_early_skip (c_role c) (c_end k) (req_method q) u r0 k0 w0 (c_in k) (bb ++ w0) U E0 Cr).
  - (* K_extra: needs an empty queue *)
    exfalso. rewrite Ew in Ew0. discriminate Ew0.
Qed.
