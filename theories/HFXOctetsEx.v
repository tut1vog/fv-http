(** * HF-X, HFX-F04: a response cut short and read as whole
      (file HFXOctetsEx)

    A server answers with a response that ends with the connection
    (RFC 9112 §6.3: no length), of five octets of content.  It writes
    three, and shuts.  Everything it wrote arrives, and the client sees
    the end of the connection as an ordinary one.

    [cut_short]: the client reads a complete response, with three octets
    of content.  It is not the one the server generated, and it is in the
    record as what it is: the message was generated and written in part,
    never whole, on this and every later execution; the span the client
    read ends before the message does.  So "the client read a whole
    response" does not say that a response was written whole, and the
    condition [HXTail.tr_whole] of HS610 (when the client has seen the
    end, the server has nothing left to write) is not idle: here it
    fails. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".

Definition chead : bytes := lines [B "HTTP/1.1 200 OK"; B "Connection: close"; []].
Definition whole_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Connection", B "close")] (B "hello") [].
Definition part_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Connection", B "close")] (B "hel") [].
Definition whole_t := chead ++ B "hello". Definition part_t := chead ++ B "hel".
Definition gw := mkRinst 0 0 whole_r whole_t 0.
Definition short : list xev :=
  [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (length ga) Reading false; XsAnswer 0 [gw] true; XsWrite part_t; XsShut;
   XcArrive part_t; XcEnd EFin; XcRead 0 part_r 0 (length part_t) true MClosed].

Definition cfs : list field := [(B "Connection", B "close")].
Lemma by_close (b : bytes) : RHead rstrict (chead ++ b) (1, 1) 200 (B "OK") cfs b -> ByClose rstrict (B "GET") (chead ++ b) (mkResponse (1, 1) 200 (B "OK") cfs b []).
Proof.
  intros H. exists 1, 200, (B "OK"), cfs, chead. cbn [rsp_body]. split; [exact H|]. split; [reflexivity|]. split; [discriminate|]. split; [reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. right. split; vm_compute; reflexivity.
Qed.
Lemma whole_close : ByClose rstrict (B "GET") whole_t whole_r.
Proof. apply (by_close (B "hello")). apply (rhead_exec_sound rstrict 200). vm_compute. reflexivity. Qed.
Lemma part_read ro : ClientSays ro EFin (B "GET") part_t (CRead part_r [] CClose).
Proof. apply CS_read. apply (resp_exec_sound rlenient (finished EFin) 200). vm_compute. reflexivity. Qed.

Ltac step e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b) in
  assert (X : XStep c d b e b'); [clear R|let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X] end.
Ltac side := match goal with |- XStep ?c ?d (?k, ?s) ?e _ => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _)
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _)
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _)
    | XsArrive ?y => refine (x_sarrive c d k s y _ _ _)
    | XsTake _ (Took ?q) _ _ _ _ => refine (x_take c d k s q _ _ _ _ _ _ _ _)
    | XsWrite ?v => refine (x_swrite c d k s v _ _ _ _) end end; yes.
Ltac plain := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|]]|].

Lemma short_run : exists b, XRun cl2 origin2 short b /\ c_end (fst b) = EFin /\ s_left (snd b) = B "lo" /\ s_write (snd b) = WShut /\ c_got (fst b) = [(0, part_r)].
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 qa ga 0). { side. } step (XcWrite ga). { side. } step (XsArrive ga). { side. } step (XsTake 0 (Took qa) 0 (length ga) Reading false). { side. }
  step (XsAnswer 0 [gw] true).
  { plain; [|exact (fin_same _ _ _ _)|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Took qa), CClose. split; [reflexivity|]. split; [exists true; exact (W_close _ _ _ _ whole_close)|].
      split; [discriminate|]. split; [reflexivity|]. split; [discriminate|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took qa). split; [reflexivity|]. exact (Cut_close _ _ _ whole_close). }
  step (XsWrite part_t).
  { plain; [|exact (fin_same _ _ _ _)|exists (B "lo"); vm_compute; reflexivity]. split; [exists (B "lo"); vm_compute; reflexivity|auto]. }
  step XsShut. { plain; [discriminate|exact (fin_same _ _ _ _)|exact I]. }
  step (XcArrive part_t). { side. }
  step (XcEnd EFin). { plain; [split; [reflexivity|discriminate]| |exact I]. intros _ _. split; [left; reflexivity|vm_compute; reflexivity]. }
  step (XcRead 0 part_r 0 (length part_t) true MClosed).
  { plain; [|exact (fin_same _ _ _ _)|].
    - split; [left; reflexivity|]. exists qa, [], CClose. split; [reflexivity|]. split; [exact (part_read RoleUA)|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists qa, []. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|]; repeat split; vm_compute; reflexivity end.
Qed.

Theorem cut_short : exists b, XRun cl2 origin2 short b /\
  reads_in short = [mkReading 0 part_r 0 (length part_t) true] /\ gens short = [gw] /\ rsp_body part_r <> rsp_body whole_r /\
  WrittenPrefix ToClient short (IRsp gw) (length part_t) /\ ArrivedPrefix ToClient short (IRsp gw) (length part_t) /\ length part_t < length whole_t /\
  c_end (fst b) = EFin /\ s_left (snd b) <> [] /\
  forall t b', XRun cl2 origin2 (short ++ t) b' -> ~ WrittenWhole ToClient (short ++ t) (IRsp gw) /\ forall a z, In (a, z) (overs ToClient (short ++ t)) -> z < length whole_t.
Proof.
  destruct short_run as (b & R & E & L & W & _). exists b. split; [exact R|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [discriminate|].
  assert (G : Generated ToClient short (IRsp gw)) by (left; reflexivity).
  split; [split; [exact G|split; [vm_compute; lia|right; vm_compute; lia]]|]. split; [split; [exact G|split; [vm_compute; lia|right; vm_compute; lia]]|]. split; [vm_compute; lia|].
  split; [exact E|]. split; [rewrite L; discriminate|]. intros t b' R'.
  refine (stopped_unwritten ToClient _ _ _ _ _ _ (IRsp gw) R (or_introl W) G _ R'). intros [_ X]. vm_compute in X. lia.
Qed.
