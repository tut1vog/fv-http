(** RFC 9110 §17. Optional mitigations, not conditions on HTTP message
    grammar. Trust, deployment budgets, audit observations and the
    usability of a user interface are supplied by the deployment. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec HFContext HFPrivacy HFEndCompletion.
Import ListNotations.

Record navigation := Navigate {
  target : bytes; inspect : bytes; userinfo : bool; highlighted : bool;
  accepted : bool; known_referrer : bool; trusted_referrer : bool;
  stored_credentials : bool; stored_cookies : bool
}.
Definition precaution a :=
  inspect a = target a /\
  (userinfo a = true -> highlighted a = true \/ accepted a = false) /\
  (stored_credentials a = true \/ stored_cookies a = true ->
    known_referrer a = true /\ trusted_referrer a = true).
Theorem unknown_reference a :
  precaution a -> known_referrer a = false \/ trusted_referrer a = false ->
  stored_credentials a = false /\ stored_cookies a = false.
Proof.
  intros [_ [_ H]] U. destruct (stored_credentials a),(stored_cookies a);
    intuition congruence.
Qed.

Record hop := Via {
  trusted : bool; encrypted : bool; private_fields : list field;
  emitted : list field; reviewed_defaults : bool
}.
Definition relay_ok h :=
  reviewed_defaults h = true /\
  forall f, In f (private_fields h) -> In f (emitted h) ->
    trusted h = true /\ encrypted h = true.
Theorem each_hop chain h f :
  Forall relay_ok chain -> In h chain ->
  In f (private_fields h) -> In f (emitted h) ->
  trusted h = true /\ encrypted h = true.
Proof. rewrite Forall_forall. intros H I. exact (proj2 (H _ I) f). Qed.

(** Numeric steps use mathematical naturals. A bounded implementation
    first tests room by subtraction and division before multiplying. *)
Definition extend cap radix acc digit :=
  if (digit <=? cap) && (acc <=? (cap - digit) / radix)
  then Some (acc * radix + digit) else None.
Theorem fits cap radix acc digit :
  0 < radix ->
  (extend cap radix acc digit = Some (acc * radix + digit) <->
   acc * radix + digit <= cap).
Proof.
  intros R. unfold extend. destruct (_ && _) eqn:G.
  - apply andb_true_iff in G as [D L]. apply Nat.leb_le in D,L.
    split; [|reflexivity]. intros _. pose proof (Nat.mul_le_mono_r _ _ radix L) as B. pose proof (Nat.div_mod (cap-digit) radix ltac:(lia)) as Q. rewrite Nat.mul_comm in B. nia.
  - split; [discriminate|]. intros L. exfalso. apply Bool.diff_true_false.
    rewrite <- G. symmetry. apply andb_true_iff. split; apply Nat.leb_le; [lia|].
    apply Nat.div_le_lower_bound; nia.
Qed.
Inductive element := Method | Reason | FieldName | Number | ChunkSize | Additional (n : nat).
Record sample := Sample { part : element; octets : nat; elapsed : nat; allocated : nat }.
Definition bounded max_wait (limit memory : element -> nat) rate burst s :=
  elapsed s <= max_wait /\ octets s <= limit (part s) /\
  allocated s <= memory (part s) /\ rate * elapsed s <= octets s + burst.
Theorem no_stall deadline limit memory rate burst samples s :
  Forall (bounded deadline limit memory rate burst) samples ->
  In s samples -> octets s = 0 -> rate * elapsed s <= burst.
Proof. rewrite Forall_forall. intros B I E. specialize (B _ I). unfold bounded in B. lia. Qed.

Inductive exposure := Address | Referral | Log | Software | Version | Preferences.
Definition disclosure {A} (allowed : exposure -> A -> bool) channel (items : list A) :=
  filter (allowed channel) items.
Theorem withheld {A} (allowed : exposure -> A -> bool) channel items item :
  allowed channel item = false -> ~In item (disclosure allowed channel items).
Proof. unfold disclosure. rewrite filter_In. intuition congruence. Qed.
Definition destinations (sensitive : bytes -> bool) uri referer log :=
  Forall (fun v => sensitive v = false) (uri ++ referer ++ log).
Theorem no_disclosure sensitive uri referer log v :
  destinations sensitive uri referer log -> sensitive v = true ->
  ~In v uri /\ ~In v referer /\ ~In v log.
Proof.
  unfold destinations. rewrite Forall_forall. intros D E.
  specialize (D v). rewrite !in_app_iff in D. intuition congruence.
Qed.
Definition client_privacy lv (privacy_proxy configurable warned : bool)
    (necessary : field -> bool) preferences :=
  lv = Should ->
  (privacy_proxy = true -> Forall (fun f => necessary f = true) preferences) /\
  (configurable = true -> warned = true).
Theorem conservative necessary fs :
  client_privacy Should true true true necessary fs ->
  disclosure (fun _ => necessary) Preferences fs = fs.
Proof.
  intros P. destruct (P eq_refl) as [H _]. specialize (H eq_refl).
  clear P. unfold disclosure. induction H; cbn; auto. now rewrite H,IHForall.
Qed.
Definition clear_control {A} (accessible : maintenance -> Prop)
    (run : maintenance -> list A -> list A) :=
  accessible ClearSaved /\ forall saved, run ClearSaved saved = maintain ClearSaved saved.
Theorem user_clear {A} accessible (run : maintenance -> list A -> list A) saved :
  clear_control accessible run -> accessible ClearSaved /\ run ClearSaved saved = [].
Proof. intros [I H]. rewrite H. auto. Qed.
