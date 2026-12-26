(** RFC 9110 §10.1.1. A single request, from the first observation
    containing its complete head. Events record sends, not decisions.
    Reverse order makes the previous prefix explicit at every check. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFContext HFOctets HFServerRead
  HFH1Detail HFProxy HFRequestFields HFRequestPolicyFields HFIngressDecisionRun HFIngressReview.
Import ListNotations.

Inductive tick :=
| Receive (part : bytes)
| AwaitContent
| Local100
| SendHead (upstream : request) (wire : bytes)
| Relay100 (received sent : response)
| Processed
| SendFinal (r : resp) (plan : intention) (notice : option intention)
| Interrupted.

Fixpoint input (x : bytes) (h : list tick) :=
  match h with
  | [] => x
  | Receive part :: t => input x t ++ part
  | _ :: t => input x t
  end.

Definition sent100 h :=
  In Local100 h \/ exists u v, In (Relay100 u v) h.
Definition sent_head h := exists p w, In (SendHead p w) h.
Definition answered h := exists r i n, In (SendFinal r i n) h.
Definition full x q := exists rest c, FramedRequest lenient_req x q rest c.

(** Freeze the trigger at recognition. Later arrivals cannot retroactively
    turn the origin's duty into the permission to omit a 100. *)
Definition paid (who : option proxy) x q h :=
  answered h \/
  match who with
  | None => due x q -> sent100 h
  | Some _ => Owed q (indicates (req_fields q)) -> sent_head h
  end.

Section Exchange.
Variable lv : level.
Variable who : option proxy.
Variable old : bool.
Variable by_head : request -> resp -> Prop.
Variable x : bytes.
Variable q : request.

(** Additional business and wire constraints can be imposed separately.
    A relay tick pairs a fresh upstream input with its downstream send.
    A local 100 is issued once per request in this scheduling policy. *)
Definition allowed h e :=
  ~ In Interrupted h /\
  match e with
  | Receive _ | AwaitContent => paid who x q h
  | Processed => paid who x q h /\ ~ In Processed h /\ full (input x h) q
  | Local100 => ~ answered h /\ ~ sent100 h /\
      early_action lv who old false by_head x q Continue /\
      Forall (fun e => exists p w, e = SendHead p w) h
  | SendHead p w => ~ answered h /\ ~ sent_head h /\
      (exists px, who = Some px /\ FwdReq lv px q p) /\
      Head strict w (req_method p,req_target p,req_version p) (req_fields p) []
  | Relay100 u v => ~ answered h /\ sent_head h /\
      1 <= snd (req_version q) /\ rsp_status u = 100 /\
      exists px, who = Some px /\ FwdResp lv px (req_method q) u v
  | SendFinal r i n => ~ answered h /\ 200 <= status r < 600 /\
      (req_method q = s_CONNECT -> 300 <= status r) /\
      (paid who x q h \/ final_by by_head q r) /\
      early_final lv (~ full (input x h) q) i n
  | Interrupted => True
  end.

Inductive history : list tick -> Prop :=
| start data : header x q data -> history []
| more h e : history h -> allowed h e -> history (e :: h).

Theorem prefix t h : history (t ++ h) -> history h.
Proof.
  induction t; cbn; [auto|]. intro H. inversion H; auto.
Qed.

Theorem at_event t h e : history (t ++ e :: h) -> allowed h e.
Proof. intro H. pose proof (prefix _ _ H) as P. inversion P; assumption. Qed.

Theorem no_resend t h : history (t ++ Local100 :: h) ->
  ~ sent100 h /\ 1 <= snd (req_version q) /\ (forall px, who = Some px -> old = true).
Proof.
  intro H. destruct (at_event _ _ _ H) as [_ [_ [N [A _]]]].
  split; [exact N|eapply early_continue; exact A].
Qed.

Theorem relay_source t h u v : history (t ++ Relay100 u v :: h) ->
  sent_head h /\ rsp_status u = 100 /\ rsp_status v = 100.
Proof.
  intro H. destruct (at_event _ _ _ H) as [_ [_ [S [_ [E (px&_&F)]]]]].
  destruct (fr_status _ _ _ _ _ F) as [R|[_ [R _]]]; [rewrite R; auto|congruence].
Qed.

Theorem final_once t h r i n : history (t ++ SendFinal r i n :: h) ->
  ~ answered h /\ (~ paid who x q h -> final_by by_head q r) /\
  (lv = Should -> ~ full (input x h) q -> n = Some i).
Proof.
  intro H. destruct (at_event _ _ _ H) as [_ [N [_ [_ [B A]]]]].
  unfold early_final in A. tauto.
Qed.

Theorem content_boundary t h e :
  history (t ++ e :: h) ->
  (e = AwaitContent \/ (exists part, e = Receive part) \/ e = Processed) ->
  paid who x q h.
Proof.
  intros H [->|[[part ->]| ->]]; destruct (at_event _ _ _ H) as [_ P];
    first [exact P|exact (proj1 P)].
Qed.

(** A finite prefix may still owe the final. Only a completed trace
    must have discharged that obligation or been cut short. *)
Definition settled h :=
  history h /\ (In Interrupted h \/
    (paid who x q h /\ (sent100 h -> In Processed h -> answered h))).

Theorem final_required h : settled h ->
  terminal (sent100 h) (In Processed h) (In Interrupted h) (answered h).
Proof. unfold terminal, settled. tauto. Qed.

Theorem can_interrupt h : history h -> ~ In Interrupted h -> settled (Interrupted :: h).
Proof. intros H N. split; [apply more; auto; split; auto|left; now left]. Qed.
End Exchange.

Theorem origin_boundary x q h : due x q -> paid None x q h ->
  answered h \/ sent100 h.
Proof. unfold paid. tauto. Qed.

Theorem proxy_boundary px x q h :
  Owed q (indicates (req_fields q)) -> paid (Some px) x q h ->
  answered h \/ sent_head h.
Proof. unfold paid. tauto. Qed.

Theorem v10_free who x q h : snd (req_version q) = 0 -> paid who x q h.
Proof.
  intros V. right. destruct who; [intros [_ [M _]]|intros (d&_&[_ [M _]]&_)]; lia.
Qed.

Theorem content_arrived x q data :
  header x q data -> some_content (req_fields q) data ->
  paid None x q [].
Proof.
  intros [H _] G. right. intros (d&[K _]&_&N).
  destruct (head_one _ _ _ _ _ _ _ _ H K) as [_ [_ E]]. subst d. contradiction.
Qed.

(** A fragment split inside the head has no effect. A caller recording
    separate arrivals must not silently coalesce the first complete
    head with the following content. *)
Inductive recognition (q : request) : bytes -> list bytes -> bytes -> Prop :=
| recognize x data : header x q data -> recognition q x [] x
| preceding a part parts x :
    (forall d, ~ header a q d) ->
    recognition q (a ++ part) parts x ->
    recognition q a (part :: parts) x.

Theorem first_complete q a parts x :
  recognition q a parts x ->
  x = a ++ concat parts /\
  (forall pre b post, parts = pre ++ b :: post ->
     forall d, ~ header (a ++ concat pre) q d).
Proof.
  intro H. induction H as [x d E|a p ps x N R [I L]].
  - split; [now rewrite app_nil_r|]. intros [|u pre] b post; discriminate.
  - split; [cbn; now rewrite app_assoc|].
    intros [|u pre] b post E; cbn.
    + now rewrite app_nil_r.
    + injection E as -> F. rewrite app_assoc. now apply (L pre b post).
Qed.

Definition scheduled lv who old by_head q parts h :=
  exists x, recognition q [] parts x /\ history lv who old by_head x q h.

Theorem cannot_coalesce lv who old by_head q head body h d :
  header head q d ->
  ~ scheduled lv who old by_head q [head;body] h.
Proof.
  intros H (x&R&_). destruct (first_complete _ _ _ _ R) as [_ P].
  apply (P [head] body [] eq_refl d). cbn. now rewrite app_nil_r.
Qed.

Theorem v10_silent lv who old by_head x q h :
  snd (req_version q) = 0 -> history lv who old by_head x q h -> ~ sent100 h.
Proof.
  intros V H [L|(u&v&L)]; apply in_split in L as (a&b&->).
  - destruct (no_resend _ _ _ _ _ _ _ _ H) as [_ [M _]]. lia.
  - destruct (at_event _ _ _ _ _ _ _ _ _ H) as [_ [_ [_ [M _]]]]. lia.
Qed.

Theorem local_prompt lv who old by_head x q t h :
  history lv who old by_head x q (t ++ Local100 :: h) ->
  h = [] \/ exists p w, h = [SendHead p w].
Proof.
  intro H. destruct (at_event _ _ _ _ _ _ _ _ _ H) as [_ [_ [_ [_ F]]]].
  destruct h as [|e h]; [auto|]. right.
  inversion F as [|? ? (p&w&E) G]; subst.
  exists p,w. destruct h as [|e h]; [reflexivity|].
  inversion G as [|? ? (u&z&E) _]; subst.
  change (history lv who old by_head x q (t ++ [Local100] ++ SendHead p w :: SendHead u z :: h)) in H.
  rewrite app_assoc in H.
  destruct (at_event _ _ _ _ _ _ _ _ _ H) as [_ [_ [N _]]].
  exfalso. apply N. exists u,z. now left.
Qed.
