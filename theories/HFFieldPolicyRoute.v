(** RFC 9110 §§7.1-7.7. At the forwarding boundary the input is
    interpreted first. Newly generated fields are a later step. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFContext HFVia HFUri.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Inductive target := HostPort | Star | Ordinary.
Definition ProperTarget (method : bytes) (t : target) :=
  match t with
  | HostPort => method = s_CONNECT
  | Star => method = s_OPTIONS
  | Ordinary => True
  end.
Definition HostSent (lv : level) (pseudo : bool) (fs : list field) :=
  (pseudo = true \/ field_values s_host fs <> []) /\
  (lv = Should -> field_values s_host fs <> [] ->
    exists n v tail, fs = (n,v)::tail /\ lower n = s_host).
Lemma missing_host lv fs : HostSent lv false fs -> field_values s_host fs <> [].
Proof. intros [[E|N] _]; [discriminate|auto]. Qed.
Definition OriginAdmission (trusted schemeRequirements https covered served : bool) :=
  served = true -> trusted = true \/
     (schemeRequirements = true /\ (https = true -> covered = true)).
Lemma reject_wrong_origin scheme served :
  OriginAdmission false scheme true false served -> served = false.
Proof. destruct served; [intros H; specialize (H eq_refl); intuition discriminate|auto]. Qed.
Definition ContinueSending (lv : level) (explicitStop continued : bool) :=
  lv = Should -> explicitStop = false -> continued = true.
Definition NoLoop (self protected : bool) := self = true -> protected = true.

Definition Listed (control : bytes -> Prop) (fs : list field) :=
  forall n, n <> s_connection -> control n -> In n (conn_options fs).
Definition HopName (fs : list field) (n : bytes) :=
  n = s_connection \/ In n (conn_options fs).
Definition ClearHop (fs section : list field) :=
  filter (fun f => negb (existsb (bytes_eqb (lower (fst f)))
    (s_connection :: conn_options fs))) section.
Lemma named_false n l : In n l -> existsb (bytes_eqb n) l = true.
Proof.
  intros H. apply existsb_exists. exists n. split; [assumption|].
  apply bytes_eqb_eq. reflexivity.
Qed.
Lemma stripped fs section n : HopName fs n ->
  field_values n (ClearHop fs section) = [].
Proof.
  intros H. assert (I : In n (s_connection :: conn_options fs)).
  { destruct H as [->|H]; [left|right]; auto. }
  unfold ClearHop, field_values. induction section as [|[a v] tail IH]; [reflexivity|].
  cbn [filter fst]. destruct (bytes_eqb (lower a) n) eqn:E.
  - apply bytes_eqb_eq in E. rewrite E,(named_false _ _ I). exact IH.
  - destruct (existsb _ _); [exact IH|]. cbn [filter negb fst]. rewrite E. exact IH.
Qed.
Definition Removed (fs trailers h t : list field) :=
  h = ClearHop fs fs /\ t = ClearHop fs trailers.
Lemma both_sections fs trailers h t n : Removed fs trailers h t ->
  HopName fs n -> field_values n h = [] /\ field_values n t = [].
Proof. intros [-> ->] N. split; apply stripped; auto. Qed.
Definition KnownHop (lv : level) (known regenerated : bytes -> Prop)
    (out : list field) :=
  lv = Should -> forall n, known n -> field_values n out = [] \/ regenerated n.
Inductive max_action := FinalHere | ForwardMax (n : nat) | IgnoreMax.
Inductive MaxForwards (applies : bool) (cap : nat) : nat -> max_action -> Prop :=
| MaxZero : MaxForwards applies cap 0 FinalHere
| MaxNext n : MaxForwards applies cap (S n) (ForwardMax (Nat.min n cap))
| MaxOther n : applies = false -> MaxForwards applies cap n IgnoreMax.
Lemma must_stop cap a : MaxForwards true cap 0 a -> a = FinalHere.
Proof. inversion 1; congruence. Qed.

Inductive role := Proxy | Gateway.
Definition ViaRequired (who : role) (request added : bool) :=
  who = Proxy \/ request = true -> added = true.
Example gateway_choice : ViaRequired Gateway false false /\ ViaRequired Gateway false true.
Proof. unfold ViaRequired. intuition discriminate. Qed.
Definition ByName (sensitive : bool) (real alias sent : bytes) :=
  sent = real \/ (sensitive = true /\ matches token alias /\ sent = alias).
Definition ViaPort (default declared interpreted : option nat) :=
  match declared with Some p => interpreted = Some p
                    | None => interpreted = None \/ interpreted = default end.
Definition ViaComment (received sent : option bytes) :=
  sent = received \/ sent = None.
Definition Firewall (lv : level) (enabled inside : bool) (alias : bytes -> bytes -> Prop)
    (real sent : bytes) :=
  lv = Should -> enabled = false -> inside = true -> alias real sent /\ sent <> real.
Record Hop := mkHop {
  protocol : bytes; organization : nat; pseudonym : bool
}.
Definition Collapse (lv : level) (a : Hop) (others : list Hop) (out : Hop) :=
  others <> [] /\
  Forall (fun x => protocol x = protocol out) (a :: others) /\
  (lv = Should -> Forall (fun x => organization x = organization a /\ pseudonym x = true)
                         (a :: others)).
Lemma same_protocol lv a b rest out :
  Collapse lv a (b :: rest) out -> protocol a = protocol b.
Proof.
  intros [_ [F _]]. rewrite Forall_forall in F.
  rewrite (F a (or_introl eq_refl)), (F b (or_intror (or_introl eq_refl))). auto.
Qed.
Lemma pseudonyms a others out : Collapse Should a others out -> pseudonym a = true.
Proof. intros [_ [_ S]]. specialize (S eq_refl). inversion S. tauto. Qed.

(** The deployment classifies names as fully qualified or relative.
    The only path/query exception is a required protocol conversion. *)
Definition HostEdit (fqdn : bool) (host ownDomain out : bytes) :=
  out = host \/ (fqdn = false /\ out = host ++ x2e :: ownDomain).
Lemma qualified_unchanged h d out : HostEdit true h d out -> out = h.
Proof. intros [H|[H _]]; [auto|discriminate]. Qed.
Definition PathEdit (required : bytes -> option bytes -> bytes -> option bytes -> Prop)
    (p : bytes) (q : option bytes) (p' : bytes) (q' : option bytes) :=
  (p = p' /\ q = q') \/ required p q p' q'.
Definition Transform (forbidden : bool) (input output : bytes) (status next : nat) :=
  (forbidden = true -> output = input) /\
  (next = status \/ (forbidden = false /\ status = 200 /\ next = 203)).
Lemma unchanged x y st n :
  Transform true x y st n -> y = x /\ n = st.
Proof. intros [H [E|[E _]]]; [auto|discriminate]. Qed.
Example changed : Transform false [x61] [x62] 200 203.
Proof. split; [discriminate|right; auto]. Qed.
Definition ProtectedEdit (lv : level) (sensitive allowed privacy security : bool)
    (before after : list bytes) :=
  lv = Should -> sensitive = true -> before = after \/
    allowed = true \/ privacy = true \/ security = true.
