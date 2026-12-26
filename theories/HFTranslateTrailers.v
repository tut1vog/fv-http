(** RFC 9110 §§6.5 and 7.6.1. Removing a connection option acts on
    BOTH sections before a translation. The recipient may keep, merge
    by the field definition, or drop. Generating fields on the next hop
    has its own constraints. No inference from "Trailer" alone. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFContext HFField HFTrailer
  HFFieldPolicyRoute HFH2Fields HFH3Fields HFH3Message HFTranslateFields.
Import ListNotations.

Inductive destination :=
| One (chunked : bool)
| Two (policy : HFH2Fields.policy) (request : bool)
| Three (ext : additional) (hop : bytes -> Prop).
Definition enabled dest :=
  match dest with One b => b | _ => true end.
Definition allowed dest (out : list field) :=
  match dest with
  | One b => (out <> [] -> b = true) /\
      Forall (fun f => matches field_name (fst f) /\ matches field_value (snd f)) out
  | Two c req => send c (if req then RequestTrailer else ResponseTrailer) out
  | Three ext hop => trailers ext hop (Some out)
  end.

(** A policy for a relay that sends retained trailer fields separately
    and does not synthesize additional ones. The per-field oracle
    justifies forwarding with the original meaning. Unknown fields need
    no permission to be received and kept separately. *)
Definition copied (can_forward : field -> Prop) dest kept out :=
  Forall can_forward kept /\
  (out = kept \/ out = encode_names kept) /\ allowed dest out.
Definition transfer d can_forward dest hd tr changed out :=
  exists kept,
    TrailerUse d (ClearHop hd hd) (ClearHop hd tr) changed kept /\
    copied can_forward dest kept out.
Definition generated lv d needed dest hd tr :=
  TrailerGen lv d (enabled dest) needed hd tr /\ allowed dest tr.

Theorem not_promoted d auth dest hd tr changed out n :
  transfer d auth dest hd tr changed out -> merges d n = false ->
  field_values n changed = field_values n (ClearHop hd hd).
Proof. intros [kept [U _]] N. eapply not_merged; eauto. Qed.
Theorem unknown_stays_separate d auth dest hd tr changed out n :
  transfer d auth dest hd tr changed out -> d n = None ->
  field_values n changed = field_values n (ClearHop hd hd).
Proof. intros T E. eapply not_promoted; [exact T|]. unfold merges. now rewrite E. Qed.
Theorem unknown_not_generated lv d needed dest hd tr k v :
  generated lv d needed dest hd tr -> d (lower k) = None -> ~In (k,v) tr.
Proof.
  intros [G _] E I. pose proof (tg_permitted _ _ _ _ _ _ G _ I) as P.
  unfold permitted,key in P. cbn [fst] in P. rewrite E in P. discriminate.
Qed.
Theorem ordered d auth dest hd tr changed out n :
  transfer d auth dest hd tr changed out ->
  Sub (field_values n out) (field_values n (ClearHop hd tr)).
Proof.
  intros [kept [U [_ [[-> | ->] _]]]]; [|rewrite encode_values]; eapply kept_order; eauto.
Qed.
Theorem nominated d auth dest hd tr changed out n :
  transfer d auth dest hd tr changed out -> HopName hd n ->
  field_values n out = [].
Proof.
  intros T N. pose proof (ordered _ _ _ _ _ _ _ n T) as S.
  rewrite (stripped hd tr n N) in S. inversion S; reflexivity.
Qed.
Theorem no_framing d auth hd tr changed out :
  transfer d auth (One false) hd tr changed out -> out = [].
Proof.
  intros [k [_ [_ [_ [F _]]]]]. destruct out; [reflexivity|].
  discriminate (F ltac:(discriminate)).
Qed.

(** A willingness signal describes the whole downstream chain. It
    does not require the application to interpret any specific value. *)
Definition willing (sent : list field) (downstream : list bool) :=
  wants_trailers sent = true -> Forall (fun accepts => accepts = true) downstream.
Theorem no_promise sent downstream :
  In false downstream -> willing sent downstream -> wants_trailers sent = false.
Proof.
  intros I W. destruct (wants_trailers sent) eqn:E; [|reflexivity].
  specialize (W E). rewrite Forall_forall in W. discriminate (W _ I).
Qed.
