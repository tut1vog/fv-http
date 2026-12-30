(** One in-flight GET. The origin has a clock, knows the error type,
    and uses HFAgent's one-byte representation of a temporary error. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound
 Response RRole H1Ser RSer Conditional Origin HFUri HFContext HFOctets
 HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq
 HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXPairEx
 HFGenerate HFMedia HFStatus HFAgent HFRequestFields.
Import ListNotations String.StringSyntax.
From FvHttp Require Import HYIdle HYIdleStep HYBlank HYTimeout HY408Run HY408Audit HFH1Lifetime.
Definition closed := (used [] ++ [XsShut]) ++ [XcClose].
Theorem complete : exec closed.
Proof.
  apply extend; [apply extend; [exact (proj1 revised)|]|].
  - split; [split; [discriminate|split; [exists (ser query);reflexivity|apply fin_same]]|split;reflexivity].
  - split; [split; [exact I|split; [exists [];vm_compute;reflexivity|apply fin_same]]|split;reflexivity].
Qed.
(** Only the client has a request to pair with the response. An
    unsolicited server reply must not be given a fictitious request. *)
Definition lifetime t := flat_map (fun x => match x with
  | XcStart _ q _ _ => [Start q]
  | XcWrite w => [WriteRequest w]
  | XcRead i r _ _ true _ =>
      match nth_error (c_sent (fst (replay (firstn 1 t)))) i with
      | Some q => [Observed r; Complete q r] | None => [] end
  | XcClose => [Closed] | _ => [] end) t.
Theorem shutdown :
  ~client_lifetime (lifetime (used [])) /\ client_lifetime (lifetime closed) /\
  s_write (snd (replay closed)) = WShut /\ c_mode (fst (replay closed)) = MClosed /\
  c_got (fst (replay closed)) = [(0,timeout)].
Proof.
  split.
  - intros (_ & _ & K). destruct (K [Start query;WriteRequest (ser query);Observed timeout]
      query timeout [] eq_refl (or_introl eq_refl)) as [_ [N|N]];contradiction.
  - split;[|repeat split].
    change (client_lifetime [Start query;WriteRequest (ser query);Observed timeout;
       Complete query timeout;Closed]).
    unfold client_lifetime. split;[|split].
    all: intros [|a [|b [|c [|d [|e [|f l]]]]]] ;intros;try discriminate.
    all: match goal with H : Start _ :: _ = _ |- _ => injection H;intros;subst end.
    all: unfold stopped,writing,own,end_by in *;cbn [In] in *; intuition (try (subst;match goal with X : ex _ |- _ => destruct X end; discriminate);try discriminate).
Qed.

Definition current t n i g :=
  nth_error t n = Some (XsAnswer i [g] true) /\
  decision_at t n = Some g /\
  nth_error (s_log (snd (replay (firstn n t)))) i = Some (Idled (B "GET")).
Definition entry server client t :=
  audited server client t /\ current t 3 0 packet /\
  c_wait (fst (replay (firstn 3 t))) = [query] /\
  c_got (fst (replay (firstn 3 t))) = [] /\
  c_in (fst (replay (firstn 6 t))) = text.
Theorem timed server client :
  (entry server client (used []) <-> server = false /\ client = false) /\
  (entry server client (received []) <-> server = false) /\
  ~ current (used [x47]) 4 0 packet /\ ~current (used []) 2 0 packet.
Proof.
  split.
  - split;[intros [H _];exact (proj1 (proj2 (changed _ _)) H)|].
    intros H. split;[exact (proj2 (proj2 (changed _ _)) H)|repeat split].
  - split.
    + split;[intros [[A _] _];exact (proj1 (proj2 (matrix _ _)) A)|].
      intros E. split;[split;[exact (proj2 (proj2 (matrix _ _)) E)|]|repeat split].
      split; [exact (proj1 timer)|]. split;[reflexivity|]. split;[reflexivity|exact revised_fields].
    + split; [intros [_ [N _]]|intros [N _]];discriminate.
Qed.
Theorem exclusive t n i j g h : current t n i g -> current t n j h -> i = j /\ g = h.
Proof. intros [H _] [K _]. rewrite H in K. now injection K. Qed.
Theorem late_fields :
  ~ Explains (fun _ => None) Should true query (to_resp timeout) /\
  Explains (fun _ => None) Must true query (to_resp timeout) /\
  (forall q, req_method q = s_HEAD_c ->
   Explains (fun _ => None) Should true q (to_resp timeout)).
Proof.
  split; [intros S;discriminate (S eq_refl ltac:(change (400<=408<600);lia) ltac:(discriminate))|].
  split;[intros E;discriminate|intros q H _ _ N;contradiction].
Qed.
