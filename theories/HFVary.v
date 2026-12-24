(** * HF-II-E, what a response was selected by: Vary (HF88; RFC 9110 §12.5.5)

    Written for two readers.  The origin server that negotiates
    ([HFNegotiate]) says with Vary which fields its choice depends on; a
    cache (HF-IV) decides from it whether a stored response may answer
    another request (RFC 9111 §4.1).  What is between them is stated here
    once:

    - [Basis]: requests that agree in these fields get the same choice;
    - [SelectedBy]: the Vary of a response names a basis, but for the
      variance the server chose not to tell;
    - [vary_reuse]: then a request that [Cache.vary_match] accepts for a
      stored response is one for which the server would have made the same
      choice.

    Whether the cache may use the response at all, for how long, and
    which other values it may take for equal, is for HF-IV. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFProcessing HFStatus HFMethod HFExchange HFUri HFVia HFSyntax HFField HFMedia HFRepr HFAuth HFRequestFields HFAccept.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** The basis of a choice

    [pick]: what the server chooses for a request, of whatever kind; as
    it is a function, all else it looks at (its state, the address of the
    client) is fixed.  [same]: the requests the question is about, those
    with one method and one target URI: these are not named in Vary. *)
(** *** When two requests have the same in a field

    RFC 9111 §4.1 lets a cache match after changing white space where the
    syntax allows it, after combining lines, and after normalizing what
    the field's definition says is the same.  How much of that a cache
    does is open, so the equality is a parameter: the lines of a field in
    one request, and in the other. *)
Definition field_eq := bytes -> list bytes -> list bytes -> Prop.   (* by the name in lower case *)
Definition Wider (E E' : field_eq) : Prop := forall n v w, E n v w -> E' n v w.
(** The narrow one, of [Cache.vary_match]: line by line, but for white
    space around each. *)
Definition exact_eq : field_eq := fun _ v w => map trim v = map trim w.
(** What the RFC allows: that, or the same members in however many lines
    if the field is a list ([d]: the definitions known), or the same
    meaning ([sem]: as far as the cache knows it). *)
Definition rfc_eq (d : defs) (sem : field_eq) : field_eq := fun n v w =>
  exact_eq n v w \/ ((exists f, d n = Some f /\ d_kind f = KList) /\ v <> [] /\ w <> [] /\ list_elems v = list_elems w) \/ sem n v w.
Theorem rfc_wider d sem : Wider exact_eq (rfc_eq d sem).
Proof. intros n v w H. left. exact H. Qed.
Definition Agree (E : field_eq) (ns : list bytes) (a b : list field) : Prop := forall n, In n ns -> E n (field_values n a) (field_values n b).
Theorem agree_more E ns ms a b : incl ns ms -> Agree E ms a b -> Agree E ns a b.
Proof. intros I H n J. exact (H n (I n J)). Qed.
Theorem agree_wider E E' ns a b : Wider E E' -> Agree E ns a b -> Agree E' ns a b.
Proof. intros W H n J. exact (W _ _ _ (H n J)). Qed.

Section Basis.
Context {T : Type} (same : request -> request -> Prop) (pick : request -> T).
Definition Basis (E : field_eq) (ns : list bytes) : Prop := forall q q', same q q' -> Agree E ns (req_fields q) (req_fields q') -> pick q = pick q'.
(** The variance is told in full, or for all but the fields [quiet]: §12.5.5
    lets a server leave out what matters less to it than reuse, and
    Authorization, which has a rule of its own.  "*" tells that there is
    more than fields. *)
Definition SelectedBy (E : field_eq) (quiet : list bytes) (fs : list field) : Prop := In star (vary_names fs) \/ Basis E (vary_names fs ++ quiet).

(** More fields do no harm but to reuse. *)
Theorem basis_more E ns ms : incl ns ms -> Basis E ns -> Basis E ms.
Proof. intros I H q q' S0 A. exact (H q q' S0 (agree_more E ns ms _ _ I A)). Qed.
(** A basis for a wide equality is one for a narrow equality.  Not the
    other way: who matches more owes a new proof ([narrow_not_wide]). *)
Theorem basis_wider E E' ns : Wider E E' -> Basis E' ns -> Basis E ns.
Proof. intros W H q q' S0 A. exact (H q q' S0 (agree_wider E E' ns _ _ W A)). Qed.
(** If it does not depend on the request, no Vary is a true one. *)
Theorem basis_constant E ns : (forall q q', same q q' -> pick q = pick q') -> Basis E ns.
Proof. intros H q q' S0 _. exact (H q q' S0). Qed.

(** ** The hand-over to HF-IV

    [Matches]: the rule of RFC 9111 §4.1 for one stored response, for
    the equality the cache uses. *)
Definition Matches (E : field_eq) (q : list field) (st : stored) : Prop := ~ In star (vary_names (s_resp st)) /\ Agree E (vary_names (s_resp st)) q (s_req st).
Theorem match_agrees q st : vary_match q st = true <-> Matches exact_eq q st.
Proof.
  unfold vary_match, Matches, Agree, exact_eq. rewrite andb_true_iff, negb_true_iff, forallb_forall. split; intros [N H]; split.
  - intros I. apply not_true_iff_false in N. apply N. apply existsb_exists. exists star. split; [exact I|reflexivity].
  - intros n I. specialize (H n I). revert H. generalize (map trim (field_values n q)) (map trim (field_values n (s_req st))). intros a. induction a as [|x a IH]; intros [|y b] H; try discriminate H; [reflexivity|].
    cbn [lb_eqb] in H. apply andb_true_iff in H as [X H]. apply bytes_eqb_eq in X. rewrite X, (IH b H). reflexivity.
  - apply not_true_iff_false. intros X. apply existsb_exists in X as (x & I & E). apply bytes_eqb_eq in E. subst x. exact (N I).
  - intros n I. rewrite (H n I). generalize (map trim (field_values n (s_req st))). intros b. induction b as [|y b IH]; [reflexivity|]. cbn [lb_eqb]. rewrite IH, (proj2 (bytes_eqb_eq y y) eq_refl). reflexivity.
Qed.
(** [Cache.vary_match] is conservative: what it matches, every wider
    equality matches. *)
Theorem match_conservative E q st : Wider exact_eq E -> vary_match q st = true -> Matches E q st.
Proof. intros W H. apply match_agrees in H as [N A]. split; [exact N|exact (agree_wider _ _ _ _ _ W A)]. Qed.
(** A cache that keeps the rule for Vary gives out what the server would
    have chosen; provided that the Vary is a true one for the equality of
    this cache, and that the request agrees, too, in what the server kept
    quiet about. *)
Theorem vary_reuse E quiet st q0 q : SelectedBy E quiet (s_resp st) -> s_req st = req_fields q0 -> same q q0 -> Matches E (req_fields q) st ->
  Agree E quiet (req_fields q) (req_fields q0) -> pick q = pick q0.
Proof.
  intros [I|H] X S0 [N M] A; [contradiction|]. rewrite X in M. apply H; [exact S0|]. intros n I. apply in_app_iff in I as [I|I]; [exact (M n I)|exact (A n I)].
Qed.
(** And the other way: a request in which nothing named has changed is
    matched, unless there is a "*". *)
Theorem vary_hit st q0 q : ~ In star (vary_names (s_resp st)) -> s_req st = req_fields q0 -> Agree exact_eq (vary_names (s_resp st)) (req_fields q) (req_fields q0) -> vary_match (req_fields q) st = true.
Proof. intros N E A. apply match_agrees. unfold Matches. rewrite E. split; assumption. Qed.
End Basis.
(** With "*" there is never a match, for only the server can tell. *)
Theorem star_no_match E q st : In star (vary_names (s_resp st)) -> ~ Matches E q st.
Proof. intros I [N _]. exact (N I). Qed.
(** Two lines and the same two members in one: the RFC matches them, the
    narrow equality does not. *)
Theorem lines_differ : let two := [(B "Accept", B "text/html"); (B "Accept", B "application/json")] in let one := [(B "Accept", B "text/html, application/json")] in
  ~ Agree exact_eq [B "accept"] two one /\ forall sem, Agree (rfc_eq (std false) sem) [B "accept"] two one.
Proof.
  split; [intros H; specialize (H _ (or_introl eq_refl)); vm_compute in H; discriminate H|]. intros sem n [<-|[]]. right. left.
  split; [eexists; split; [vm_compute; reflexivity|reflexivity]|]. split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|vm_compute; reflexivity].
Qed.
(** So a Vary that is true for the narrow equality need not be for the
    wide one: a server that looks at the number of lines. *)
Theorem narrow_not_wide : let pick q := length (field_values (B "accept") (req_fields q)) in let same := fun _ _ : request => True in
  Basis same pick exact_eq [B "accept"] /\ forall sem, ~ Basis same pick (rfc_eq (std false) sem) [B "accept"].
Proof.
  intros pick same. split.
  - intros q q' _ A. specialize (A _ (or_introl eq_refl)). unfold exact_eq in A. apply (f_equal (@length bytes)) in A. rewrite !length_map in A. exact A.
  - intros sem H. set (rq fs := mkRequest s_GET [x2f] (1, 1) fs [] []).
    specialize (H (rq [(B "Accept", B "text/html"); (B "Accept", B "application/json")]) (rq [(B "Accept", B "text/html, application/json")]) I (proj2 lines_differ sem)). vm_compute in H. discriminate H.
Qed.

(** ** The field as it is sent

      Vary = #( "*" / field-name )

    "*" is a token too, so a member is a token.  [here]: who writes it.
    A proxy MUST NOT add a "*"; one that is there it passes on. *)
Inductive vary_by := ByOrigin (wish : bool) | ByProxy (before : list field).
Record VarySent (lv : level) (who : vary_by) (fs : list field) : Prop := mkVarySent {
  vs_text : exists l, ListField (fun x w => w = x /\ matches token w) l (field_values s_vary fs) /\ SentLines (matches token) (field_values s_vary fs) \/ field_values s_vary fs = [];
  vs_proxy : forall b, who = ByProxy b -> In star (vary_names fs) -> In star (vary_names b);
  (* a cacheable response that the origin server wishes to be selectively reused *)
  vs_origin : lv = Should -> who = ByOrigin true -> vary_names fs <> []
}.
Theorem vary_sent_obeys a b who fs : obeys a b -> VarySent a who fs -> VarySent b who fs.
Proof. intros O [H1 H2 H3]. destruct (obeys_facts a b O) as (_ & _ & F). constructor; auto. Qed.
Lemma vary_solid (x w : bytes) : w = x /\ matches token w -> Solid COMMA w.
Proof. intros [_ M]. exact (proj1 (solid_token w M)). Qed.
Definition vary_field (l : list bytes) : list field := match l with [] => [] | _ => [(B "Vary", join_list l)] end.
Lemma vary_field_names l fs : field_values s_vary fs = [] -> Forall (matches token) l -> vary_names (vary_field l ++ fs) = map lower l.
Proof.
  intros N F. unfold vary_names. rewrite fv_app, N, app_nil_r. destruct l as [|x l]; [reflexivity|]. change (field_values s_vary (vary_field (x :: l))) with [join_list (x :: l)].
  destruct (field_written (fun x w => w = x /\ matches token w) (matches token) (fun x => x) (x :: l)) as [W _]; [eapply Forall_impl; [|exact F]; intros y M; auto|]. rewrite map_id in W.
  pose proof (field_reads _ vary_solid (fun w => w) _ _ (fun a w H => proj1 H) W) as R. rewrite map_id in R. rewrite R. reflexivity.
Qed.
Theorem vary_written lv l fs : field_values s_vary fs = [] -> Forall (matches token) l -> l <> [] -> VarySent lv (ByOrigin true) (vary_field l ++ fs).
Proof.
  intros N F E. constructor; [|discriminate|].
  - exists l. rewrite fv_app, N, app_nil_r. destruct l as [|x l]; [contradiction|]. left. change (field_values s_vary (vary_field (x :: l))) with [join_list (x :: l)].
    pose proof (field_written (fun x w => w = x /\ matches token w) (matches token) (fun x => x) (x :: l)) as W. rewrite map_id in W. apply W. eapply Forall_impl; [|exact F]. intros y M. auto.
  - intros _ _. rewrite (vary_field_names l fs N F). destruct l; [contradiction|discriminate].
Qed.
(** Combined lines say the same. *)
Theorem vary_combined {T} same (pick : request -> T) E d quiet fs fs' : Combines d fs fs' -> vary_names fs' = vary_names fs /\ (SelectedBy same pick E quiet fs' <-> SelectedBy same pick E quiet fs).
Proof. intros C. assert (X : vary_names fs' = vary_names fs) by (unfold vary_names; rewrite (proj1 (combine_elems d fs fs' C s_vary)); reflexivity). split; [exact X|]. unfold SelectedBy. rewrite X. reflexivity. Qed.
(** A 304 and a 206 have the Vary of the 200 (§15.4.5, §15.3.7), so what
    it says of the choice stays true. *)
Theorem vary_partial {T} same (pick : request -> T) E quiet a b : SameFields keep304 a b -> vary_names a = vary_names b /\ (SelectedBy same pick E quiet a <-> SelectedBy same pick E quiet b).
Proof. intros H. assert (X : vary_names a = vary_names b) by (unfold vary_names; rewrite (H s_vary); [reflexivity|unfold keep304; cbn; tauto]). split; [exact X|]. unfold SelectedBy. rewrite X. reflexivity. Qed.
