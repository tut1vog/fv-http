(** RFC 9110 §16. Design and review are separate from use. Evidence
    about the text of an extension is supplied by the document reviewer. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFContext HFMethod HFRegistry
  HFAuth HFEndAudit HFEndCompletion HFH1TransferEnd.
Import ListNotations.

Inductive topic :=
| ResourceGenerality | ContentMeaning | FieldChanges | StatusChanges
| Storage | Reuse | FailedConditions | Partial | Causes | Dependencies
| Scope | Association | CacheDefault | Context | Refinements | Intermediary
| TrailerUse | ConnectionUse | Privacy | Selection | StoredOnPut | Redirect
| Sending | Receiving | DuplicateLines | Commas | UnknownParameters
| UsableRoles | Caching | ResponseRisk (name : bytes).
Definition covers (evidence : specification -> topic -> Prop) doc topics :=
  Forall (evidence doc) topics.
Definition advice lv (p : Prop) := lv = Should -> p.
Inductive content_policy := Ordinary | RequireEmpty.
Definition respects rule fs (body : bytes) :=
  match rule with Ordinary => True | RequireEmpty => single_length fs 0 /\ body = [] end.
Definition ordinary_form t := matches origin_form t \/ matches absolute_form t.
Definition method {Result} lv evidence entry facts
    (base modified : bytes -> Result) (targets : bytes -> Prop) :=
  method_ok entry /\ HFExtension.available_method (method_name entry) /\
  safe entry = c_safe facts /\ idempotent entry = c_idempotent facts /\
  (forall input, modified input = base input) /\
  (forall t, targets t -> ordinary_form t) /\
  covers evidence (method_spec entry) [ContentMeaning;FieldChanges;StatusChanges] /\
  advice lv (covers evidence (method_spec entry)
    ([ResourceGenerality;FailedConditions;Partial] ++
     if c_cacheable facts then [Storage;Reuse] else [])).
Theorem unchanged {A} lv ev entry facts (base modified : bytes -> A) targets :
  method lv ev entry facts base modified targets ->
  (forall x, modified x = base x) /\ (forall t, targets t -> ordinary_form t).
Proof. intros [_ [_ [_ [_ [B [T _]]]]]]. auto. Qed.
Theorem document_reuse {A} ev entry facts (base modified : bytes -> A) targets :
  method Should ev entry facts base modified targets -> c_cacheable facts = true ->
  ev (method_spec entry) Storage /\ ev (method_spec entry) Reuse.
Proof.
  intros [_ [_ [_ [_ [_ [_ [_ D]]]]]]] C. specialize (D eq_refl).
  unfold covers in D. rewrite C,Forall_forall in D. split; apply D; cbn; tauto.
Qed.

Definition draft lv (widely_used consensus : Prop) (proposed : option nat) :=
  advice lv (~ widely_used -> ~ consensus -> proposed = None).
Definition status lv ev entry wider :=
  status_ok entry /\ (wider -> ev (status_spec entry) Scope) /\
  advice lv (covers ev (status_spec entry)
    ([ResourceGenerality;Causes;Dependencies;Association] ++
    if 200 <=? code entry then [CacheDefault] else [])).
Theorem final_status ev entry wider :
  status Should ev entry wider -> 200 <= code entry -> ev (status_spec entry) CacheDefault.
Proof.
  intros [_ [_ D]] L. specialize (D eq_refl). apply Nat.leb_le in L.
  unfold covers in D. rewrite L,Forall_forall in D. apply D. cbn; tauto.
Qed.

Inductive applicant := Author | ThirdParty | DesignatedExpert.
Definition requestable (_ : applicant) := True.
Definition on_behalf (unregistered widespread delayed : Prop) :=
  unregistered /\ widespread /\ delayed.
Inductive decision := Keep | Remove | Promote (docs : list specification).
Definition expert_action (appointed consulted in_use : Prop) f act :=
  appointed /\ match act with
  | Keep => True
  | Remove => state f = Provisional /\ consulted /\ ~in_use
  | Promote docs => state f = Provisional /\ docs <> [] end.
Theorem cannot_erase appointed consulted f :
  ~expert_action appointed consulted True f Remove.
Proof. unfold expert_action. tauto. Qed.
Theorem promotion appointed consulted in_use f docs :
  appointed -> state f = Provisional -> docs <> [] ->
  expert_action appointed consulted in_use f (Promote docs).
Proof. unfold expert_action. auto. Qed.
Definition aspects := [Context;Refinements;Scope;Intermediary;TrailerUse;ConnectionUse;
  Privacy;Selection;StoredOnPut;Redirect;Sending;Receiving;DuplicateLines;Commas].
Definition documented lv ev (doc : specification) (relevant considered : topic -> Prop) :=
  advice lv (forall aspect, In aspect aspects ->
    considered aspect /\ (relevant aspect -> ev doc aspect)).
Theorem repeated_lines ev doc relevant considered :
  documented Should ev doc relevant considered -> relevant DuplicateLines -> ev doc DuplicateLines.
Proof. intros D R. apply (proj2 (D eq_refl DuplicateLines ltac:(cbn; tauto))). exact R. Qed.

Definition scheme_contract {Result} lv ev entry notes
    (authenticate : list request -> request -> Result) meaning
    (parse : list bytes -> list chal) (credentials : list bytes -> option chal) :=
  auth_ok entry /\ independent authenticate /\ reserved meaning /\
  (forall xs, parse xs = read_challenges xs /\ credentials xs = read_creds xs) /\
  (authorization_field notes = false -> cache_prohibition notes <> None /\
    ev (auth_spec entry) Caching) /\
  ev (auth_spec entry) UsableRoles /\
  (forall h, In h (response_headers notes) ->
      risks notes h <> None /\ ev (auth_spec entry) (ResponseRisk h)) /\
  advice lv (ev (auth_spec entry) UnknownParameters).
Theorem shared_grammar {A} lv ev entry notes (auth : list request -> request -> A)
    meaning parse credentials xs :
  scheme_contract lv ev entry notes auth meaning parse credentials ->
  parse xs = read_challenges xs /\ credentials xs = read_creds xs.
Proof. intros [_ [_ [_ [P _]]]]. apply P. Qed.
