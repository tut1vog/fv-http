(** RFC 9111 §§5.2.2, 7. Response duties across sequences of actions. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From Stdlib Require String.
From FvHttp Require Import HFCacheStorage Server HFProxy Bytes Abnf Grammar Spec H1Ser Conditional Range Cache CacheMore
  Origin Client206 HFContext HFReceive HFPartial HFUri HFVia HFSyntax HFFieldPolicyDate
  HFCacheAge HFCacheAgeFresh HFCacheAgeServe HFCacheRangeHeaders HFCacheRange
  HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate
  HFCachePolicy HFCachePolicyStore HFCachePolicyUse HFCacheReview HFCachePolicyEx HFCacheAudit.
From FvHttp Require Import HFCacheCompletion.
Import ListNotations String.StringSyntax.

(** One policy for the whole trace. Grants name both the original
    directive and the obligation that the extension modifies. *)
Record policy_set := PolicySet {
  impl : implementation; ext : extensions; limits : rules;
  changes : list grant; additions : list (directive * (stored -> Prop))
}.
Definition registered p :=
  bounded (ext p) (changes p) /\ permits_listed (ext p) (additions p).
Definition witness p st k :=
  exists g, In g (changes p) /\ obligation g = k /\ applicable g st /\
    active (ext p) st (trigger g) /\ In (original_directive g) (cc (s_resp st)) /\
    d_name (trigger g) <> d_name (original_directive g).
Lemma checked_rule p st k P :
  registered p -> check (ext p) st k P -> P \/ witness p st k.
Proof.
  intros [B _] [A|(d&b&A&I&N&M)]; [auto|right].
  destruct (B _ _ _ _ M) as (g&G&<-&<-&K&X). exists g. auto 8.
Qed.

Record insertion := Insert {
  admitted_slot : slot; admitted_policy : field_policy; ignored : bool; reason : Prop;
  features : capability; ask : request; reply : resp; complete : bool;
  kept : list field; partial : option entry
}.
Definition save p i :=
  let st := value (admitted_slot i) in
  store (impl p) (ext p) (limits p) st (admitted_policy i) (ignored i) (reason i)
    (features i) (ask i) (reply i) (complete i) (Some (kept i, partial i)) /\
  named_policy (ext p) (config (limits p)) st (kept i).

Definition listed_fields p st fs :=
  forall d n, In d (cc (s_resp st)) ->
    field_duty (config (limits p)) d n -> field_values n fs <> [] ->
    exists g, In g (changes p) /\ applicable g st /\ active (ext p) st (trigger g) /\
      original_directive g = d /\ obligation g = field_rule d.
Definition supported_basis p st :=
  let c := config (limits p) in
  basis (impl p) standard c st \/
  (exists d applies, active (ext p) st d /\ In (d,applies) (additions p) /\ applies st) \/
  witness p st Basis.
Lemma basis_check p st :
  registered p -> check (ext p) st Basis (basis (impl p) (ext p) (config (limits p)) st) ->
  supported_basis p st.
Proof.
  intros [G B] [H|H].
  - unfold basis in H. destruct H as [H|[H|[H|[(d&A&K)|H]]]].
    all: try (left; unfold basis; tauto).
    destruct (B _ _ K) as (f&I&F). right. left. exists d,f. auto.
  - right. right. destruct H as (d&b&A&I&N&M).
    (* An extension changing the storage basis needs its own grant. *)
    destruct (G _ _ _ _ M) as (g&W&<-&<-&K&X). exists g. auto 8.
Qed.
Definition admitted_rules p i :=
  let st := value (admitted_slot i) in
  let c := config (limits p) in
  (method_rule (impl p) c st \/ witness p st Method) /\
  (200 <= s_status st < 600 \/ witness p st Final) /\
  (status_rule (impl p) c st \/ witness p st Status) /\
  (release (impl p) c st (ignored i) (reason i) \/ witness p st NoStore) /\
  (limited c (s_resp st) (kept i) \/ witness p st Private) /\
  (grant_policy (ext p) (limits p) st \/ witness p st Authorization) /\
  supported_basis p st /\ listed_fields p st (kept i).
Theorem save_rules p i : registered p -> save p i -> admitted_rules p i.
Proof.
  intros G [S N]. apply admitted in S.
  destruct S as (M&F&T&R&L&A&B). unfold admitted_rules. cbn zeta.
  do 6 (split; [apply checked_rule; assumption|]).
  split; [apply basis_check; assumption|].
  intros d n I K E. exact (waiver _ _ _ _ _ _ _ (proj1 G) N I K E).
Qed.

Definition use p e s before after :=
  let st := value s in
  policy_rules e = limits p /\
  permission_to_use (ext p) (limits p) (req_target (incoming e)) (req_method (incoming e))
    (req_fields (incoming e)) (verified e) (observation_at e) s (result_fields e) /\
  content_policy ToUser false (s_resp st) before after /\
  (verified e s (result_fields e) ->
   content_policy ToUser false (rfields (upstream e)) before after) /\
  (~ verified e s (result_fields e) ->
   named_policy (ext p) (config (limits p)) st (result_fields e)).
Definition direct_rules p e s :=
  let st := value s in let c := config (limits p) in let out := result_fields e in
  let obs := observation_at e in let fp := freshness_policy obs in
  invalid s = false /\ k_clock c = true /\
  (all_no_cache c (s_resp st) out \/ witness p st Validation) /\
  exists v life,
    let age := current (arithmetic fp) (age_model obs) (timeline fp st (at_time obs)) v in
    direct (ext p) (evidence obs) fp c (req_fields (incoming e)) st
      (at_time obs) (age_model obs) (wishes obs) v life out /\
    field_values s_age out = [wire age] /\
    ((duration life <= age)%N -> ~ forbids_stale c (s_resp st) \/ witness p st Freshness).
Definition reuse_rules p e s (before after : bytes) :=
  let st := value s in let c := config (limits p) in
  (Cache.has s_no_transform (cc (s_resp st)) = true -> before = after) /\
  (verified e s (result_fields e) ->
     Cache.has s_no_transform (cc (rfields (upstream e))) = true -> before = after) /\
  (grant_policy (ext p) (limits p) st \/ witness p st Authorization) /\
  (~ verified e s (result_fields e) -> listed_fields p st (result_fields e)) /\
  ((verified e s (result_fields e) /\ status (upstream e) = 304 /\
    In st (matches304 e)) \/ direct_rules p e s).
Theorem serve_rules p e s before after :
  registered p -> use p e s before after -> reuse_rules p e s before after.
Proof.
  intros G (_&[(_&_&_&A&_) R]&T&U&N). unfold reuse_rules. cbn zeta.
  split; [exact (any_intermediary _ _ _ _ T)|].
  split; [intros V; exact (any_intermediary _ _ _ _ (U V))|].
  split; [apply checked_rule; assumption|].
  split; [intros Z d n I K E; exact (waiver _ _ _ _ _ _ _ (proj1 G) (N Z) I K E)|].
  destruct R as [V|(I&L&v&life&D)].
  - left. split; [exact V|]. destruct V as [_ [_ [[updated [[H M] _]] _]]].
    split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ H)|].
    exact (proj1 (changed_only _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H M)).
  - right. pose proof D as (_&_&_&_&_&_&_&_&K&[_ F]&_&Age).
    split; [exact I|]. split; [exact K|]. split; [apply checked_rule; assumption|].
    exists v,life. split; [exact D|]. split; [exact Age|]. intros B.
    destruct (checked_rule _ _ _ _ G F) as [[Y|[_ [Y _]]]|Y]; auto.
    unfold fresh_at in Y. lia.
Qed.

Record refusal := Refusal {
  declined : stored; ignore_store : bool; justification : Prop;
  copies : HFCacheStorage.observation -> Prop;
  cleanup : HFCacheStorage.observation -> nat -> nat -> Prop;
  input : bytes; output : bytes; lifetime : lifetime_result; age : N;
  better : nat -> Prop; why : Prop; code : nat
}.
Definition refused p f :=
  miss (config (limits p)) (declined f) (ignore_store f) (justification f)
    (copies f) (cleanup f) (input f) (output f) (lifetime f) (age f)
    (better f) (why f) (code f).
Definition refusal_rules p f :=
  let st := declined f in let fs := s_resp st in let c := config (limits p) in
  (Cache.has s_no_transform (cc fs) = true -> input f = output f) /\
  offline_duty c fs (lifetime f) (age f) (better f) (why f) (code f) /\
  (enforced (cc_view (cc fs)) (ignore_store f) = true ->
   forall o, copies f o -> HFCacheStorage.origin o = NewResponse ->
     respectful (cleanup f o) o /\ ~ reused_for_another o).
Lemma refused_rules p f : refused p f -> refusal_rules p f.
Proof.
  intros H. pose proof H as [_ [T D]]. split; [exact (any_intermediary _ _ _ _ T)|].
  split; [exact D|]. intros A o I X. eapply blocked_copy; eauto.
Qed.

(** Slot values record the original response for policy decisions.
    The retained fields of a full or partial insertion live in [kept]. *)
Inductive operation :=
| Retain (i : insertion)
| Serve (e : exchange) (s : slot) (before after : bytes)
| Decline (f : refusal)
| Forward (st : stored) (fields : list field) (before after : bytes)
| Remove (pick : slot -> bool).
Definition source op :=
  match op with
  | Retain i => Some (value (admitted_slot i))
  | Serve _ s _ _ => Some (value s)
  | Decline f => Some (declined f)
  | Forward st _ _ _ => Some st
  | Remove _ => None
  end.
Definition seen p st := local ToUser (knows (ext p)) (cc (s_resp st)).
Definition action p db op :=
  match op with
  | Retain i => save p i
  | Serve e s b a => In s db /\ use p e s b a
  | Decline f => refused p f
  | Forward st fields b a =>
      forwards (s_resp st) fields /\ content_policy ToUser false (s_resp st) b a
  | Remove _ => True
  end.
Definition update (db : list slot) op :=
  match op with
  | Retain i => admitted_slot i :: db
  | Remove pick => filter (fun s => negb (pick s)) db
  | _ => db
  end.
Inductive trace p : list slot -> list operation -> list slot -> Prop :=
| stop db : trace p db [] db
| next db op rest final :
    action p db op -> trace p (update db op) rest final ->
    trace p db (op::rest) final.
Definition lawful p op :=
  match op with
  | Retain i => admitted_rules p i
  | Serve e s b a => reuse_rules p e s b a /\
      exists i, admitted_slot i = s /\ admitted_rules p i
  | Decline f => refusal_rules p f
  | Forward st fields b a =>
      incl (cc (s_resp st)) (cc fields) /\
      (Cache.has s_no_transform (cc (s_resp st)) = true -> b = a)
  | Remove _ => True
  end.
Definition resident p db :=
  forall s, In s db -> exists i, admitted_slot i = s /\ admitted_rules p i.
Lemma step_law p db op :
  registered p -> resident p db -> action p db op ->
  lawful p op /\ resident p (update db op).
Proof.
  intros G R. destruct op as [i|e s b a|f|st fields b a|pick]; cbn [lawful action update].
  - intros H. pose proof (save_rules _ _ G H) as A. split; [exact A|].
    intros t [<-|I]; [exists i; auto|apply R; exact I].
  - intros [I H]. split; [split; [apply serve_rules; assumption|apply R; exact I]|exact R].
  - intros F. split; [apply refused_rules; exact F|exact R].
  - intros [F T]. split; [split; [apply retained; exact F|exact (any_intermediary _ _ _ _ T)]|exact R].
  - split; [trivial|]. intros s I. apply filter_In in I. now apply R.
Qed.
Theorem trace_law p db ops final :
  registered p -> resident p db -> trace p db ops final ->
  Forall (lawful p) ops /\ resident p final.
Proof.
  intros G R H. induction H as [db|db op rest final F H IH]; [auto|].
  destruct (step_law _ _ _ G R F) as [A B]. destruct (IH B). auto.
Qed.
Theorem response_duties p ops final op st d :
  registered p -> trace p [] ops final -> In op ops -> source op = Some st ->
  In d (cc (s_resp st)) -> In (d_name d) responses ->
  In d (seen p st) /\ lawful p op /\ resident p final.
Proof.
  intros G H I S D M.
  destruct (trace_law p [] ops final G ltac:(intros s F; contradiction) H) as [L R].
  rewrite Forall_forall in L. split; [apply applies_response; [exact D|now apply HFStatus.mem_In]|auto].
Qed.

Theorem unvalidated_rule p ops final e s b a :
  registered p -> trace p [] ops final -> In (Serve e s b a) ops ->
  In (mkDir d_no_cache None) (cc (s_resp (value s))) ->
  (verified e s (result_fields e) /\ status (upstream e) = 304 /\
   In (value s) (matches304 e)) \/ witness p (value s) Validation.
Proof.
  intros G H I N.
  destruct (trace_law p [] ops final G ltac:(intros t F; contradiction) H) as [A _].
  rewrite Forall_forall in A.
  destruct (A _ I) as [[_ [_ [_ [_ [R|[_ [_ [K _]]]]]]]] _]; [auto|].
  destruct K as [K|W]; [|auto]. destruct (K None N) as [v [E _]]. discriminate.
Qed.
Theorem trace_standard ops final op st d impl0 rules0 :
  trace (PolicySet impl0 standard rules0 [] []) [] ops final ->
  In op ops -> source op = Some st -> In d (cc (s_resp st)) ->
  In (d_name d) responses ->
  let p := PolicySet impl0 standard rules0 [] [] in
  lawful p op /\ forall k, ~ witness p st k.
Proof.
  intros H I S D M p.
  assert (G : registered p).
  { split; [intros x y k t X|intros x t X]; exact (False_rect _ X). }
  split; [exact (proj1 (proj2 (response_duties _ _ _ _ _ _ G H I S D M)))|].
  intros k (g&F&_). contradiction.
Qed.

(** Confidentiality of retained copies. Abstract media include volatile
    buffers, persistent data, indexes and any additional deployment
    channel. Reading a copy through the cache is separate from raw
    access to the medium. A shared response also needs a validated
    cache-use decision for this user and request. *)
Inductive medium := Memory | Disk | Snapshot | Index | Additional (id : nat).
Inductive audience := Single (owner : nat) | Shared (partition : nat).
Record copy := Copy {
  location : medium; label : audience; object : slot;
  payload : bytes
}.
Record controls := Controls {
  isolated : medium -> bool;
  member : nat -> nat -> bool;
  trusted : medium -> nat -> bool;
  session_user : exchange -> nat
}.
Definition owner_gate ctl user a :=
  match a with
  | Single owner => user =? owner
  | Shared group => member ctl group user
  end.
Definition protected_copy ctl c :=
  isolated ctl (location c) = true /\
  match label c with
  | Single _ => True
  | Shared _ => ~ In (mkDir d_private None) (cc (s_resp (value (object c))))
  end.
Definition relabel_medium c dst := Copy dst (label c) (object c) (payload c).
Inductive retain_step ctl (db : list copy) : list copy -> Prop :=
| receive_copy c : protected_copy ctl c -> retain_step ctl db (c::db)
| replicate c dst : In c db -> isolated ctl dst = true ->
    retain_step ctl db (relabel_medium c dst::db)
| purge_copies keep : retain_step ctl db (filter keep db)
| idle : retain_step ctl db db.
Inductive retention ctl : list copy -> Prop :=
| start_empty : retention ctl []
| keep_next db db' : retention ctl db -> retain_step ctl db db' -> retention ctl db'.
Theorem all_media ctl db :
  retention ctl db -> forall c, In c db -> protected_copy ctl c.
Proof.
  intros R. induction R as [|db db' R IH H]; [intros c F; contradiction|].
  destruct H as [x P|x dst I D|k|].
  - intros c [<-|J]; auto.
  - intros c [<-|J]; [split; [exact D|exact (proj2 (IH x I))]|auto].
  - intros c J. apply filter_In in J. now apply IH.
  - exact IH.
Qed.

Definition raw_view ctl operator medium_id db :=
  if trusted ctl medium_id operator
  then filter (fun c => match location c,medium_id with
        | Memory,Memory | Disk,Disk | Snapshot,Snapshot | Index,Index => true
        | Additional i,Additional j => i =? j | _,_ => false end) db
  else [].
Theorem untrusted_media ctl user m db db' :
  trusted ctl m user = false -> raw_view ctl user m db = raw_view ctl user m db' /\
    raw_view ctl user m db = [].
Proof. intros N. unfold raw_view. now rewrite N. Qed.

Definition expose ctl p user e c out :=
  owner_gate ctl user (label c) = true /\
  (match label c with Single _ => k_shared (config (limits p)) = false
                    | Shared _ => k_shared (config (limits p)) = true end) /\
  session_user ctl e = user /\
  (exists i, admitted_slot i = object c /\ save p i) /\
  use p e (object c) (payload c) out.
Inductive access ctl p user e db : list bytes -> Prop :=
| no_result : access ctl p user e db []
| result c out : In c db -> expose ctl p user e c out -> access ctl p user e db [out].
Theorem protected_read ctl p db user e out :
  registered p -> retention ctl db -> access ctl p user e db [out] ->
  exists c, In c db /\ isolated ctl (location c) = true /\
    session_user ctl e = user /\
    (exists i, admitted_slot i = object c /\ admitted_rules p i) /\
    reuse_rules p e (object c) (payload c) out /\
    match label c with
    | Single owner => user = owner /\ k_shared (config (limits p)) = false
    | Shared group => member ctl group user = true /\ k_shared (config (limits p)) = true /\
        ~ In (mkDir d_private None) (cc (s_resp (value (object c))))
    end.
Proof.
  intros G R A. inversion A as [|c y I [O [M (J&[i [K Z]]&U)]]]; subst.
  destruct (all_media _ _ R c I) as [D P]. exists c.
  split; [exact I|]. split; [exact D|]. split; [reflexivity|].
  split; [exists i; split; [exact K|apply save_rules; assumption]|].
  split; [eapply serve_rules; eauto|].
  unfold owner_gate in O. destruct (label c); [now apply Nat.eqb_eq in O|auto].
Qed.
Theorem unauthorized_empty ctl p user e db outputs :
  (forall c, In c db -> owner_gate ctl user (label c) = false) ->
  access ctl p user e db outputs -> outputs = [].
Proof.
  intros N A. destruct A as [|c out I [O _]]; [reflexivity|].
  specialize (N _ I). congruence.
Qed.

(** Observable results for one user are independent of the number,
    medium and contents of other tenants' inaccessible copies. *)
Definition visible ctl user db :=
  filter (fun c => owner_gate ctl user (label c)) db.
Theorem access_projection ctl p user e db outputs :
  access ctl p user e db outputs <->
  access ctl p user e (visible ctl user db) outputs.
Proof.
  split; intros H; destruct H as [|c out I X]; try constructor.
  - eapply result; [apply filter_In; split; [exact I|exact (proj1 X)]|exact X].
  - apply filter_In in I. eapply result; [exact (proj1 I)|exact X].
Qed.
Theorem cross_tenant ctl p user e db db' outputs :
  visible ctl user db = visible ctl user db' ->
  (access ctl p user e db outputs <-> access ctl p user e db' outputs).
Proof.
  intros V. rewrite (access_projection ctl p user e db),
    (access_projection ctl p user e db'),V. reflexivity.
Qed.
Definition retain_for user (choose : stored -> bool) c :=
  match label c with
  | Single owner => negb ((user =? owner) && choose (value (object c)))
  | Shared _ => true
  end.
Theorem purge_everywhere ctl db user pick :
  retention ctl db ->
  let kept := filter (retain_for user pick) db in
  retention ctl kept /\
  (forall c, label c = Single user -> pick (value (object c)) = true -> ~ In c kept) /\
  (forall c, In c db -> label c <> Single user -> In c kept).
Proof.
  intros R kept. split; [eapply keep_next; [exact R|constructor]|]. split.
  - intros c L P I. apply filter_In in I as [_ I].
    unfold retain_for in I. rewrite L,Nat.eqb_refl,P in I. discriminate.
  - intros c I L. apply filter_In. split; [exact I|].
    unfold retain_for. destruct (label c) as [n|g]; [|reflexivity].
    rewrite (proj2 (Nat.eqb_neq user n) ltac:(congruence)). reflexivity.
Qed.
Theorem no_unprotected_replica ctl db c :
  retention ctl db -> isolated ctl (location c) = false -> ~ In c db.
Proof.
  intros R F I. destruct (all_media _ _ R c I) as [A _]. congruence.
Qed.
