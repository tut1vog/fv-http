(** RFC 9110 §17. These are implementation choices and interface
    obligations where HTTP delegates policy to the deployment. None is
    an extra wire error at the recipient. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec HFUri HFOrigin.
Import ListNotations.

(** Path mapping is checked on the actual resolved object. The platform
    supplies permitted objects and the full resolver including aliases. *)
Section Platform.
Context {Object : Type}.
Variable resolve_object : bytes -> option Object.
Variable allowed : Object -> bool.
Definition expose path :=
  match resolve_object path with
  | Some obj => if allowed obj then Some obj else None
  | None => None end.
Theorem allowed_only path obj : expose path = Some obj -> allowed obj = true.
Proof.
  unfold expose. destruct (resolve_object path) as [v|]; [|discriminate].
  destruct (allowed v) eqn:A; [|discriminate]. intros E. injection E as <-. auto.
Qed.
End Platform.

(** The sink grammar, not HTTP token syntax, controls quoting for text
    stored and later reused. Retention can change over time. *)
Definition literal_use {Command : Type} (parse : bytes -> option Command)
    (as_data : bytes -> Command) (serialize : bytes -> bytes) :=
  forall input, parse (serialize input) = Some (as_data input).
Definition minimize {Item : Type} (needed : Item -> bool) (log : list Item) :=
  filter needed log.
Theorem remaining {Item} needed (log : list Item) item :
  In item (minimize needed log) <-> In item log /\ needed item = true.
Proof. apply filter_In. Qed.

(** If a platform maps different header names to the same variable,
    one implementation may withhold *all* conflicting spellings. *)
Definition unambiguous (variable : bytes -> bytes) names n :=
  forall m, In m names -> variable m = variable n -> lower m = lower n.
Definition exports variable (fs : list field) out :=
  forall n v, In (n,v) out -> In (n,v) fs /\ unambiguous variable (map fst fs) n.
Theorem no_collision variable fs out n m v w :
  exports variable fs out -> In (n,v) out -> In (m,w) out ->
  variable m = variable n -> lower m = lower n.
Proof.
  intros H N M E. destruct (H _ _ N) as [_ U]. apply U; [|assumption].
  apply in_map_iff. exists (m,w). split; [reflexivity|exact (proj1 (H _ _ M))].
Qed.

Definition block_inheritance loc :=
  mkRef (u_sch loc) (u_auth loc) (u_path loc) (u_qry loc)
        (match u_frag loc with None => Some [] | present => present end).
Theorem no_fragment_leak orig loc :
  u_frag loc = None -> u_frag (redirect_to orig (block_inheritance loc)) = Some [].
Proof. intros E. apply (proj1 (redirect_fragment _ _)). cbn. now rewrite E. Qed.

Definition cache_reset {Item : Type} (changed : bool) (old : list Item) :=
  if changed then [] else old.
Theorem after_reset {Item} (old : list Item) item : ~In item (cache_reset true old).
Proof. auto. Qed.
Definition exchange_credentials (per_user secured sending : bool) :=
  per_user = true -> sending = true -> secured = true.
Definition relay_credentials (trusted automatically_reused : bool) :=
  trusted = false -> automatically_reused = false.
Definition reveal (approved : field -> bool) fs := filter approved fs.
Theorem limited_detail approved fs f : In f (reveal approved fs) -> approved f = true.
Proof. intros H. now apply filter_In in H as [_ H]. Qed.
