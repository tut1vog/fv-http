(** A connection receives arbitrary fragments. Every committed record
    consumes exactly one whole frame. A declined request is committed
    here only if it has actually been drained. An early refusal without
    draining can stop at the current cursor. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun HFSeq HFH1Detail HFIngress.
Import ListNotations.

Inductive mode := Open | Ended | Tunnel.
Record state := State { input : bytes; log : list record; buffer : bytes; phase : mode }.
Definition fresh := State [] [] [] Open.
Section Session.
Variable decode : list field -> bytes -> bytes -> Prop.
Variable stays : request -> handling -> Prop.
Variable px : bool.
Variable refuse : request -> Prop.
Variable established : request -> handling -> Prop.

Definition next q how close m :=
  match m with
  | Open => MayGoOn px q close /\ stays q how
  | Tunnel => established q how
  | Ended => True end.

Inductive step : state -> state -> Prop :=
| Feed x h b part :
    step (State x h b Open) (State (x ++ part) h (b ++ part) Open)
| Commit x h b p q r c how m :
    ws_colon p = false -> FramedRequest p b q r c ->
    eligible decode refuse q how -> next q how c m ->
    step (State x h b Open) (State x (h ++ [(q,how)]) r m)
| Stop x h b : step (State x h b Open) (State x h b Ended).
Inductive reachable : state -> Prop :=
| Begin : reachable fresh
| Advance s t : reachable s -> step s t -> reachable t.

(** A composable suffix certificate: future requests can be consumed
    only when the current phase permits further HTTP reads. *)
Definition inv s := forall suffix z,
  (suffix <> [] -> phase s = Open) ->
  prefix decode stays px refuse (buffer s) suffix z ->
  prefix decode stays px refuse (input s) (log s ++ suffix) z.

(** The certificate for a fixed buffer alone cannot justify future
    arrivals. Quantify over arbitrary continuations as well. *)
Definition stable s := forall more suffix z,
  (suffix <> [] -> phase s = Open) ->
  prefix decode stays px refuse (buffer s ++ more) suffix z ->
  prefix decode stays px refuse (input s ++ more) (log s ++ suffix) z.
Theorem invariant s : reachable s -> stable s.
Proof.
  induction 1 as [|s t R IH S]; [intros more suffix z _ P; exact P|].
  destruct S; intros more suffix z G P; cbn [input buffer log phase] in *.
  - rewrite <-app_assoc in P |- *. exact (IH _ _ _ G P).
  - rewrite <-app_assoc. apply IH; [reflexivity|].
    econstructor; [exact H|eapply request_more; exact H0|exact H1| |exact P].
    intros N. specialize (G N). subst m. exact H2.
  - apply IH; [reflexivity|exact P].
Qed.

Theorem observed s : reachable s -> inv s.
Proof.
  intros R suffix z G P.
  pose proof (invariant _ R [] suffix z G) as H. now rewrite !app_nil_r in H; auto.
Qed.
Theorem consumed s : reachable s ->
  prefix decode stays px refuse (input s) (log s) (buffer s).
Proof.
  intros R. pose proof (observed _ R [] _ ltac:(congruence)
    (Finished _ _ _ _ (buffer s))) as P. now rewrite app_nil_r in P.
Qed.
Theorem same_boundary s t :
  reachable s -> reachable t -> input s = input t -> length (log s) = length (log t) ->
  buffer s = buffer t /\ Forall2 req_sim (map fst (log s)) (map fst (log t)).
Proof.
  intros S T E L. pose proof (consumed _ S) as P. rewrite E in P.
  eapply boundaries; [exact P|exact (consumed _ T)|exact L].
Qed.
Theorem handed_off s : phase s = Tunnel -> forall t, ~step s t.
Proof. intros H t S. destruct S; discriminate. Qed.
Theorem unread_after_switch x h b :
  reachable (State x h b Tunnel) ->
  exists q how old, h = old ++ [(q,how)] /\ established q how.
Proof.
  intros R. inversion R; subst. match goal with
  | S : step _ _ |- _ => inversion S; subst; cbn [next] in *; eauto 8 end.
Qed.
End Session.
