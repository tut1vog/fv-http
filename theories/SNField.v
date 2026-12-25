(** * SD344-F to SD350 (file SNField): fields, content and method of [R3]

    SD-II-N, second round (docs/sd-ii-n-v2.md).  The question: when two
    components see the fields or the content of one message differently,
    when is that a violation?  The answer is stated through HF:

    - SD344-F, what [HIHttp.hnf] keeps of a field: the lines of one name,
      in order, case-insensitive in the name, each value trimmed and with
      SP runs squeezed ([SDSemPolicy.fnorm]).  HF reads a field otherwise
      ([HFField]): a list field by its members ([Spec.list_elems]), so
      that lines a recipient combines (RFC 9110 §5.3, [HFField.Combines])
      say the same; every other field by its values octet for octet (RFC
      9110 §5.6.4: inside a quoted string every octet counts;
      [HFMessage.Means]).  [FKeep n fs fs']: field [n] says the same.
    - SD346-F, who may change what: on a wire hop nothing is changed, so
      every field is compared ([covered]); a proxy forwards the
      end-to-end fields ([e2e], RFC 9110 §7.6.1, [HFProxy.EndToEnd]) and
      makes the others anew (Connection and what it names, hop-by-hop
      fields, Host, Via, Max-Forwards, Content-Length, credentials for
      the proxy: [HFProxy.remade_req]); whether it does so as RFC 9110
      requires is [HFProxy.FwdReq], a protocol requirement.
    - SD344-C, content: [HFMessage.ms_content], the content after the
      transfer coding is removed; how it is framed on the wire (chunked or
      a length) is not content, how it is to be read (Content-Encoding,
      Content-Type) is in fields.  [ContentIntegrity]: the content is the
      same unless the step is granted it (a transforming proxy, RFC 9110
      §7.7).
    - SD349, [R3h] = [SourceExists] /\ [MethodKept] /\ [TargetIntegrity]
      (SD-II-N first round) /\ [FieldIntegrity] /\ [ContentIntegrity].

    SD345-F, SD345-C, SD347-F, SD347-C, the witnesses:
    - [fwd_misjudged]: a request forwarded by HF's own proxy
      ([HFProxy.relay_req], which [HFProxy.relay_req_ok] shows meets
      [FwdReq]): Connection and the option it names removed, chunked
      replaced by a length, Via added.  Every policy admissible for a
      proxy fails [R3keep] on it; [R3h] holds;
    - [combine_misjudged]: a reader that combines two Accept lines fails
      [R3keep], meets [R3h];
    - [quote_missed]: two SP inside a quoted string read as one meets
      [R3keep], fails [R3h];
    - [wire_te]: a Transfer-Encoding that only the reader sees, on a
      wire hop, fails [R3h]; framing fields are compared on wire hops;
    - [keep_h_apart]: neither of [R3keep] and [R3h] implies the other.

    SD348, the decisions: a difference counts exactly when some decision
    of the kind HTTP allows can see it.  [content_decision]: the content
    differs if and only if some guard that reads only the content holds of
    one view and not of the other.  [field_decision]: a list field says the
    same if and only if every reading of its members does
    ([HFField.generic_ok]).  These two only say that a
    difference can be observed: the guard is built from the views compared
    (SDII-F95).  A decision fixed in advance by HTTP, content coding (RFC
    9110 §12.5.3, [ae_ok]): [R3h] keeps it ([ae_hop]); a difference does
    not always change it ([ae_dup]); its change is a protocol decision, not
    a security authorization.  Review fixes: [ae_missed] (Accept-Encoding
    absent and empty, SDII-F94), [regen_unchecked] (a field the proxy makes
    anew is not compared, SDII-F96), [vcontent_ms] (SDII-F97), [ph24_inst]
    and [ph30_inst] (SDII-F98).

    The historical units of [R3keep]: [method_differs] (PH-29),
    [content_differs] (PH-24), [wire_field_differs] (PH-10, PH-30, on a
    wire hop, any field but Host). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec TwoHop HIHttp HISem SMCore SNTarget.
From FvHttp Require NgxReq HFProxy HFField HFContext HFMessage HIAdmit H1Ser SDSemPolicy.
From Stdlib Require String.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Local Definition s2b := NgxReq.s2b.

(** ** SD344-F: what a field says *)
Definition memb (n : bytes) (l : list bytes) : bool := existsb (bytes_eqb n) l.
Lemma memb_in n l : memb n l = true <-> In n l.
Proof.
  unfold memb. rewrite existsb_exists. split.
  - intros (x & I & E). apply bytes_eqb_eq in E. subst. exact I.
  - intros I. exists n. split; [exact I|apply bytes_eqb_eq; reflexivity].
Qed.

(** [FKeep0], the first version (a0c75ae): a list field by its members
    only.  [Spec.list_elems] drops empty members, so a list field that is
    absent and one that is present with an empty value compare equal
    (SDII-F94, [ae_missed]).  For Accept-Encoding the two mean different
    things (RFC 9110 §12.5.3): absent, any coding is acceptable; empty, no
    coding but identity.  [presence_lists]: the list fields whose presence
    the RFC gives a meaning of its own; for now Accept-Encoding only.  Other
    list fields are not decided here (docs/sd-ii-n-v2.md §11). *)
Definition FKeep0 (n : bytes) (fs fs' : list field) : Prop :=
  if memb n HFField.std_lists then list_elems (field_values n fs') = list_elems (field_values n fs)
  else field_values n fs' = field_values n fs.

Definition s_ae : bytes := s2b "accept-encoding".
Definition presence_lists : list bytes := [s_ae].

Definition FKeep (n : bytes) (fs fs' : list field) : Prop :=
  if memb n HFField.std_lists then list_elems (field_values n fs') = list_elems (field_values n fs) /\
    (memb n presence_lists = true -> is_nil_list (field_values n fs') = is_nil_list (field_values n fs))
  else field_values n fs' = field_values n fs.

Lemma fkeep_eq n fs fs' : field_values n fs' = field_values n fs -> FKeep n fs fs'.
Proof. intros E. unfold FKeep. destruct (memb _ _); rewrite E; [split; reflexivity|reflexivity]. Qed.

Lemma fkeep_old n fs fs' : FKeep n fs fs' -> FKeep0 n fs fs'.
Proof. unfold FKeep, FKeep0. destruct (memb _ _); [intros [E _]; exact E|exact (fun E => E)]. Qed.

(** A field seen by one side only: a list field with a non-empty member, or
    one of [presence_lists], or any other field, is not kept (PH-10).  A
    list field that appears with empty members only is not caught. *)
Lemma appear_differs n fs fs' : field_values n fs = [] ->
  (if memb n HFField.std_lists then list_elems (field_values n fs') <> [] \/ (memb n presence_lists = true /\ field_values n fs' <> []) else field_values n fs' <> []) ->
  ~ FKeep n fs fs'.
Proof.
  intros A. unfold FKeep. rewrite A. destruct (memb n HFField.std_lists).
  - intros [N|[M N]] [E P]; [apply N; rewrite E; reflexivity|]. specialize (P M).
    destruct (field_values n fs') as [|x l]; [exact (N eq_refl)|discriminate P].
  - intros N E. exact (N E).
Qed.

(** ** SD346-F: which fields a step must keep *)
Definition e2e (opts : list bytes) (n : bytes) : bool :=
  negb (memb n opts) && negb (memb n HFProxy.hop_known) && negb (memb n HFProxy.remade_req).

Lemma e2e_end px opts n : HFProxy.px_blocks px n = false -> e2e opts n = true -> HFProxy.EndToEnd px HFProxy.remade_req opts n.
Proof.
  intros B E. unfold e2e in E. apply andb_true_iff in E as [E C]. apply andb_true_iff in E as [A H]. apply negb_true_iff in A, H, C.
  repeat split; [intros I; apply memb_in in I; congruence|intros I; apply memb_in in I; congruence|intros I; apply memb_in in I; congruence|exact B].
Qed.

Definition covered (r : HIAdmit.role) (opts : list bytes) (n : bytes) : bool :=
  match r with HIAdmit.Wire => true | _ => e2e opts n end.

Definition vfs (v : fview) : list field := match v with (_, _, fs, _) => fs end.
Definition vcontent (v : fview) : bytes := match v with (_, _, _, c) => c end.

Section R3h.
  Context {Q : Type}.
  Variables (cx : nat -> HFTargetUri.inbound) (roles : nat -> HIAdmit.role) (P : @policy fview ha (list bytes) Q).

  Definition MethodKept (e : @exec fview Q) : Prop :=
    forall k j i, k < p_last P -> j < msgs e (S k) -> src e k j i -> ~ granted (p_st P k) HMethod ->
      hnf HMethod (view e (S k) j) = hnf HMethod (view e k i).
  Definition FieldIntegrity (e : @exec fview Q) : Prop :=
    forall k j i n, k < p_last P -> j < msgs e (S k) -> src e k j i -> n <> s_host ->
      covered (roles k) (conn_options (vfs (view e k i))) n = true -> ~ granted (p_st P k) (HField n) ->
      FKeep n (vfs (view e k i)) (vfs (view e (S k) j)).
  Definition ContentIntegrity (e : @exec fview Q) : Prop :=
    forall k j i, k < p_last P -> j < msgs e (S k) -> src e k j i -> ~ granted (p_st P k) HContent ->
      vcontent (view e (S k) j) = vcontent (view e k i).

  Definition R3h (e : @exec fview Q) : Prop :=
    SourceExists P e /\ MethodKept e /\ TargetIntegrity cx P e /\ FieldIntegrity e /\ ContentIntegrity e.

  (** The historical units: a difference in the method, in the content, or
      on a wire hop in a field other than Host. *)
  Theorem method_differs e : 0 < p_last P -> 0 < msgs e 1 -> ~ granted (p_st P 0) HMethod ->
    (forall i, src e 0 0 i -> hnf HMethod (view e 1 0) <> hnf HMethod (view e 0 i)) -> ~ R3h e.
  Proof.
    intros L M G D (Se & Mk & _). destruct (Se 0 0 L M) as (i & _ & Si). exact (D i Si (Mk 0 0 i L M Si G)).
  Qed.
  Theorem content_differs e : 0 < p_last P -> 0 < msgs e 1 -> ~ granted (p_st P 0) HContent ->
    (forall i, src e 0 0 i -> vcontent (view e 1 0) <> vcontent (view e 0 i)) -> ~ R3h e.
  Proof.
    intros L M G D (Se & _ & _ & _ & C). destruct (Se 0 0 L M) as (i & _ & Si). exact (D i Si (C 0 0 i L M Si G)).
  Qed.
  Theorem wire_field_differs e n : 0 < p_last P -> 0 < msgs e 1 -> roles 0 = HIAdmit.Wire -> n <> s_host -> ~ granted (p_st P 0) (HField n) ->
    (forall i, src e 0 0 i -> ~ FKeep n (vfs (view e 0 i)) (vfs (view e 1 0))) -> ~ R3h e.
  Proof.
    intros L M W H G D (Se & _ & _ & F & _). destruct (Se 0 0 L M) as (i & _ & Si).
    apply (D i Si). apply (F 0 0 i n L M Si H); [rewrite W; reflexivity|exact G].
  Qed.
End R3h.

Definition fview_of (q : request) : fview := (req_method q, req_target q, req_fields q, req_body q).

(** ** SD348: the decisions a difference can invalidate *)
Theorem content_decision a b :
  vcontent a <> vcontent b <-> exists G : fview -> Prop, Reads hnf G (fun x => x = HContent) /\ G a /\ ~ G b.
Proof.
  split.
  - intros N. exists (fun v => vcontent v = vcontent a). split; [|split; [reflexivity|intros E; exact (N (eq_sym E))]].
    intros u w H E. specialize (H HContent eq_refl). destruct u as [[[? ?] ?] cu], w as [[[? ?] ?] cw]. cbn in H, E |- *.
    injection H as H. congruence.
  - intros (G & R & Ga & Nb) E. apply Nb. apply (R a b); [|exact Ga]. intros x ->.
    destruct a as [[[? ?] ?] ca], b as [[[? ?] ?] cb]. cbn in E |- *. rewrite E. reflexivity.
Qed.

Theorem field_decision n fs fs' : memb n HFField.std_lists = true -> memb n presence_lists = false ->
  FKeep n fs fs' <-> forall (V : Type) (g : list bytes -> V), g (list_elems (field_values n fs')) = g (list_elems (field_values n fs)).
Proof.
  intros M N. unfold FKeep. rewrite M, N. split; [intros [E _] V g; rewrite E; reflexivity|intros H; split; [exact (H _ (fun x => x))|discriminate]].
Qed.

(** SDII-F95: [content_decision] and [field_decision] say only that a
    difference can be observed: the guard each builds is made from the
    views compared.  A decision fixed in advance, of HTTP and not of the
    candidate: may the response use content coding [c]?  RFC 9110 §12.5.3:
    with no Accept-Encoding any coding is acceptable; with one, identity
    and the codings it lists (or [*]).  Weights are not read: a member with
    parameters is outside this fragment ([None]).  [c] is in lower case. *)
Definition s_identity : bytes := s2b "identity".
Definition s_star : bytes := s2b "*".
Definition bare (el : bytes) : bool := is_nil_list (snd (span is_tchar el)).
Definition ae_list (els : list bytes) (c : bytes) : option bool :=
  if forallb bare els then Some (bytes_eqb c s_identity || existsb (fun el => bytes_eqb (lower el) c || bytes_eqb el s_star) els) else None.
Definition ae_ok (fs : list field) (c : bytes) : option bool :=
  if is_nil_list (field_values s_ae fs) then Some true else ae_list (list_elems (field_values s_ae fs)) c.

(** What [FKeep] keeps, this decision cannot tell apart. *)
Theorem ae_decided fs fs' : FKeep s_ae fs fs' -> forall c, ae_ok fs' c = ae_ok fs c.
Proof.
  unfold FKeep. replace (memb s_ae HFField.std_lists) with true by (vm_compute; reflexivity).
  intros [E P] c. specialize (P ltac:(vm_compute; reflexivity)). unfold ae_ok. rewrite P, E. reflexivity.
Qed.

(** So on any hop where Accept-Encoding is to be kept, [R3h] keeps the
    decision: what the next component decides is what this one would. *)
Theorem ae_hop {Q} cx roles (P : @policy fview ha (list bytes) Q) e k j i : R3h cx roles P e -> k < p_last P -> j < msgs e (S k) -> src e k j i ->
  covered (roles k) (conn_options (vfs (view e k i))) s_ae = true -> ~ granted (p_st P k) (HField s_ae) ->
  forall c, ae_ok (vfs (view e (S k) j)) c = ae_ok (vfs (view e k i)) c.
Proof.
  intros (_ & _ & _ & F & _) Lk Lj Si C G. apply ae_decided. apply (F k j i s_ae Lk Lj Si); [vm_compute; discriminate|exact C|exact G].
Qed.

(** And the converse fails: a difference [FKeep] sees that the decision
    does not ([R3h] is not exact for this decision). *)
Theorem ae_dup :
  let a := [(s_host, s2b "a"); (s2b "accept-encoding", s2b "gzip")] in
  let b := [(s_host, s2b "a"); (s2b "accept-encoding", s2b "gzip, gzip")] in
  ~ FKeep s_ae a b /\ forall c, ae_ok b c = ae_ok a c.
Proof.
  intros a b. split; [vm_compute; intros [E _]; discriminate E|intros c].
  unfold ae_ok. replace (field_values s_ae b) with [s2b "gzip, gzip"] by (vm_compute; reflexivity).
  replace (field_values s_ae a) with [s2b "gzip"] by (vm_compute; reflexivity). cbn [is_nil_list].
  replace (list_elems [s2b "gzip, gzip"]) with [s2b "gzip"; s2b "gzip"] by (vm_compute; reflexivity).
  replace (list_elems [s2b "gzip"]) with [s2b "gzip"] by (vm_compute; reflexivity).
  unfold ae_list. cbn [forallb existsb]. replace (bare (s2b "gzip")) with true by (vm_compute; reflexivity).
  replace (bytes_eqb (s2b "gzip") s_star) with false by (vm_compute; reflexivity). cbn [andb orb].
  destruct (bytes_eqb (lower (s2b "gzip")) c), (bytes_eqb c s_identity); reflexivity.
Qed.

(** SDII-F97: the view's content and fields are HF's. *)
Theorem vcontent_ms cx q m : HFMessage.request_msg cx q = Some m ->
  HFMessage.ms_content m = vcontent (fview_of q) /\ HFMessage.ms_headers m = vfs (fview_of q).
Proof.
  unfold HFMessage.request_msg. destruct (HFTargetUri.target_of cx q); cbn; intros H; [injection H as <-; split; reflexivity|discriminate H].
Qed.

(** ** The witnesses *)

Definition px0 : HFProxy.proxy :=
  HFProxy.mkPx (s2b "p") (fun _ => false) (fun _ => false) 10 (fun _ => false) (fun _ => false) (fun _ => []) (fun _ _ => false) false None.

Definition q0 : request :=
  mkRequest (s2b "GET") (s2b "/x") (1, 1)
    [(s2b "Host", s2b "a"); (s2b "Connection", s2b "x-foo"); (s2b "X-Foo", s2b "1"); (s2b "Transfer-Encoding", s2b "chunked"); (s2b "Accept", s2b "text/html")]
    (s2b "hi") [].

Definition s_via : bytes := s2b "via".

Definition qb : request :=
  mkRequest (req_method q0) (req_target q0) (req_version q0) (req_fields q0 ++ [(s2b "Content-Length", s2b "5")]) (req_body q0) (req_trailers q0).

Lemma fv_app n fs m v : bytes_eqb (lower m) n = false -> field_values n (fs ++ [(m, v)]) = field_values n fs.
Proof. intros B. unfold field_values. rewrite filter_app, map_app. cbn [filter fst]. rewrite B. cbn. apply app_nil_r. Qed.

Section Witness.
  Variables (g : bool -> nat -> fview -> Prop) (d : bool -> nat -> ha -> Prop) (rn : bool -> nat -> Prop).

  Lemma src2 a b k j i : k < p_last (hpol hid g d rn) -> j < msgs (e2 a b) (S k) -> src (e2 a b) k j i -> k = 0 /\ j = 0 /\ i = 0.
  Proof. intros Lk Lj Si. cbn in Lk, Si. destruct j; [|cbn in Lj; lia]. lia. Qed.

  Theorem fwd_misjudged : exists q', HFProxy.relay_req px0 q0 = Some q' /\ HFProxy.FwdReq HFContext.Should px0 q0 q' /\
    (forall (t : @step fview ha), HIAdmit.Admissible (fun _ => HIAdmit.Proxy) (hpol t g d rn) -> ~ R3keep (hpol t g d rn) (e2 (fview_of q0) (fview_of q'))) /\
    R3h (fun _ => cxh) (fun _ => HIAdmit.Proxy) (hpol hid g d rn) (e2 (fview_of q0) (fview_of q')).
  Proof.
    destruct (HFProxy.relay_req px0 q0) as [q'|] eqn:Rq; [|vm_compute in Rq; discriminate Rq].
    pose proof (HFProxy.relay_req_ok px0 q0 q' ltac:(vm_compute; reflexivity) Rq) as F.
    vm_compute in Rq. injection Rq as <-. eexists. split; [reflexivity|]. split; [exact F|]. split.
    - intros t A K. assert (G : ~ granted (p_st (hpol t g d rn) 0) (HField s_via)).
      { apply (HIAdmit.not_granted _ _ 0 _ A); [cbn; lia|vm_compute; reflexivity]. }
      destruct (K 0 0 ltac:(cbn; lia) ltac:(cbn; lia)) as [_ T]. specialize (T 0 (HField s_via) eq_refl G).
      vm_compute in T. discriminate T.
    - split; [|split; [|split; [|split]]].
      + intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j; [|cbn in Lj; lia]. exists 0; cbn; split; [lia|reflexivity].
      + intros k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). vm_compute. reflexivity.
      + intros k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). split; [vm_compute; reflexivity|].
        intros a b A B dd _. cbn in A, B. vm_compute in A, B. injection A as <-. injection B as <-. apply compeq_refl.
      + intros k j i n Lk Lj Si _ C _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). apply fkeep_eq.
        cbn [view e2 fview_of vfs]. apply (HFProxy.fq_fields _ _ _ _ F n). apply e2e_end; [reflexivity|exact C].
      + intros k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). cbn [view e2 fview_of vcontent].
        exact (HFProxy.fq_body _ _ _ _ F eq_refl).
  Qed.

  Lemma wire_h a b : SourceExists (hpol hid g d rn) (e2 a b) -> hnf HMethod b = hnf HMethod a -> TargetIntegrity (fun _ => cxh) (hpol hid g d rn) (e2 a b) ->
    (forall n, n <> s_host -> FKeep n (vfs a) (vfs b)) -> vcontent b = vcontent a ->
    R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b).
  Proof.
    intros S M T F C. split; [exact S|split; [|split; [exact T|split]]].
    - intros k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). exact M.
    - intros k j i n Lk Lj Si H _ _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). exact (F n H).
    - intros k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). exact C.
  Qed.

  Lemma src_ex a b : SourceExists (hpol hid g d rn) (e2 a b).
  Proof. intros [|k] j Lk Lj; cbn in Lk; [|lia]. destruct j; [|cbn in Lj; lia]. exists 0; cbn; split; [lia|reflexivity]. Qed.

  Lemma ti_same a b : IdentT cxh b -> hident cxh a = hident cxh b -> TargetIntegrity (fun _ => cxh) (hpol hid g d rn) (e2 a b).
  Proof.
    intros V E k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). split; [exact V|].
    intros a' b' A B dd _. cbn in A, B. rewrite E, B in A. injection A as <-. apply compeq_refl.
  Qed.

  Definition v_f (fs : list field) : fview := (s2b "GET", s2b "/x", fs, []).

  Lemma other_names n ls fs : ~ In n ls -> Forall (fun f => In (lower (fst f)) ls) fs -> field_values n fs = [].
  Proof.
    intros N F. induction F as [|[m v] fs E F IH]; [reflexivity|]. cbn in E. unfold field_values in *. cbn [filter fst].
    destruct (bytes_eqb (lower m) n) eqn:B; [apply bytes_eqb_eq in B; subst; contradiction|exact IH].
  Qed.

  (** A reader that combines two lines of a list field. *)
  Theorem combine_misjudged :
    let a := v_f [(s_host, s2b "a"); (s2b "accept", s2b "text/html"); (s2b "accept", s2b "text/plain")] in
    let b := v_f [(s_host, s2b "a"); (s2b "accept", s2b "text/html, text/plain")] in
    ~ R3keep (hpol hid g d rn) (e2 a b) /\ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b).
  Proof.
    intros a b. split; [apply (nkeep2 g d rn _ _ (HField (s2b "accept"))); vm_compute; discriminate|].
    apply wire_h; [apply src_ex|reflexivity|apply ti_same; vm_compute; reflexivity|..|reflexivity].
    intros n H. destruct (bytes_eqb n (s2b "accept")) eqn:E.
    - apply bytes_eqb_eq in E. subst n. vm_compute. split; [reflexivity|intros P; discriminate P].
    - apply fkeep_eq. assert (Nn : n <> s2b "accept") by (intros ->; vm_compute in E; discriminate E).
      assert (NI : ~ In n [s_host; s2b "accept"]) by (intros [I|[I|[]]]; congruence).
      unfold vfs, a, b, v_f.
      rewrite (other_names n [s_host; s2b "accept"]) by (exact NI || (repeat constructor; vm_compute; auto)).
      rewrite (other_names n [s_host; s2b "accept"]) by (exact NI || (repeat constructor; vm_compute; auto)).
      reflexivity.
  Qed.

  (** Two SP inside a quoted string read as one. *)
  Theorem quote_missed :
    let a := v_f [(s_host, s2b "a"); (s2b "content-disposition", s2b "attachment; filename=""a  b""")] in
    let b := v_f [(s_host, s2b "a"); (s2b "content-disposition", s2b "attachment; filename=""a b""")] in
    R3keep (hpol hid g d rn) (e2 a b) /\ R3sem (hpol hid g d rn) (e2 a b) /\
    ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b).
  Proof.
    intros a b. assert (K : R3keep (hpol hid g d rn) (e2 a b)).
    { apply keep2. intros x. destruct x as [| | | |nm|]; try (vm_compute; reflexivity).
      unfold a, b, v_f. cbn [hnf]. unfold field_values. cbn [filter fst].
      destruct (bytes_eqb (lower s_host) nm); destruct (bytes_eqb (lower (s2b "content-disposition")) nm); vm_compute; reflexivity. }
    split; [exact K|split; [exact (proj1 (sem2 g d rn a b) K)|]].
    apply (wire_field_differs (fun _ => cxh) (fun _ => HIAdmit.Wire) _ _ (s2b "content-disposition")); [cbn; lia|cbn; lia|reflexivity|intros H; vm_compute in H; discriminate H|intros []|].
    intros i Si. cbn in Si. subst i. vm_compute. discriminate.
  Qed.

  (** A Transfer-Encoding only the reader sees, on a wire hop. *)
  Theorem wire_te :
    ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn)
        (e2 (v_f [(s_host, s2b "a")]) (v_f [(s_host, s2b "a"); (s2b "transfer-encoding", s2b "chunked")])).
  Proof.
    apply (wire_field_differs (fun _ => cxh) (fun _ => HIAdmit.Wire) _ _ (s2b "transfer-encoding")); [cbn; lia|cbn; lia|reflexivity|intros H; vm_compute in H; discriminate H|intros []|].
    intros i Si. cbn in Si. subst i. vm_compute. intros [E _]. discriminate E.
  Qed.

  (** SDII-F94: Accept-Encoding absent, and present with an empty value.
      [FKeep0] (the first version) keeps every field between them, both
      ways; the decision of RFC 9110 §12.5.3 differs; [FKeep] and [R3h]
      tell them apart; [hnf] did too, so [R3keep] fails. *)
  Theorem ae_missed :
    let a := v_f [(s_host, s2b "a")] in
    let b := v_f [(s_host, s2b "a"); (s2b "accept-encoding", [])] in
    (forall n, n <> s_host -> FKeep0 n (vfs a) (vfs b) /\ FKeep0 n (vfs b) (vfs a)) /\
    ae_ok (vfs a) (s2b "gzip") = Some true /\ ae_ok (vfs b) (s2b "gzip") = Some false /\
    ~ FKeep s_ae (vfs a) (vfs b) /\ ~ R3keep (hpol hid g d rn) (e2 a b) /\
    ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b).
  Proof.
    intros a b. split; [|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [|split]]]].
    - intros n H. destruct (bytes_eqb n s_ae) eqn:E.
      + apply bytes_eqb_eq in E. subst n. vm_compute. split; reflexivity.
      + assert (NI : ~ In n [s_host; s_ae]) by (intros [I|[I|[]]]; [congruence|subst n; vm_compute in E; discriminate E]).
        unfold FKeep0, vfs, a, b, v_f.
        rewrite !(other_names n [s_host; s_ae]) by (exact NI || (repeat constructor; vm_compute; auto)).
        destruct (memb _ _); split; reflexivity.
    - vm_compute. intros [_ P]. discriminate (P eq_refl).
    - apply (nkeep2 g d rn _ _ (HField s_ae)). vm_compute. discriminate.
    - apply (wire_field_differs (fun _ => cxh) (fun _ => HIAdmit.Wire) _ _ s_ae); [cbn; lia|cbn; lia|reflexivity|intros H; vm_compute in H; discriminate H|intros []|].
      intros i Si. cbn in Si. subst i. vm_compute. intros [_ P]. discriminate (P eq_refl).
  Qed.

  (** The normal combination still passes: two Accept-Encoding lines made one. *)
  Theorem ae_combine :
    FKeep s_ae [(s_host, s2b "a"); (s2b "accept-encoding", s2b "gzip"); (s2b "accept-encoding", s2b "br")] [(s_host, s2b "a"); (s2b "accept-encoding", s2b "gzip, br")] /\
    FKeep s_ae [(s_host, s2b "a"); (s2b "accept-encoding", s2b "gzip, br")] [(s_host, s2b "a"); (s2b "accept-encoding", s2b "gzip"); (s2b "accept-encoding", s2b "br")].
  Proof. split; vm_compute; split; reflexivity. Qed.

  (** SDII-F96: a field the proxy makes anew is not compared on a proxy hop,
      whatever it says.  [qb]: [q0] forwarded with a Content-Length of 5
      added to its chunked body of 2.  Not [FwdReq] ([fq_length]); [R3h]
      holds when the hop is a proxy, fails when it is a wire hop. *)
  Theorem regen_unchecked :
    ~ HFProxy.FwdReq HFContext.Should px0 q0 qb /\
    R3h (fun _ => cxh) (fun _ => HIAdmit.Proxy) (hpol hid g d rn) (e2 (fview_of q0) (fview_of qb)) /\
    ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 (fview_of q0) (fview_of qb)).
  Proof.
    split; [intros F; destruct (HFProxy.fq_length _ _ _ _ F) as [E|(v & E & _ & D)]; vm_compute in E; [discriminate E|injection E as <-; vm_compute in D; discriminate D]|split].
    - split; [apply src_ex|split; [|split; [|split]]].
      + intros k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). vm_compute. reflexivity.
      + apply ti_same; vm_compute; reflexivity.
      + intros k j i n Lk Lj Si _ C _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). apply fkeep_eq.
        unfold qb. cbn [view e2 fview_of vfs req_fields]. apply fv_app.
        destruct (bytes_eqb (lower (s2b "Content-Length")) n) eqn:B; [|reflexivity].
        apply bytes_eqb_eq in B. subst n. vm_compute in C. discriminate C.
      + intros k j i Lk Lj Si _. destruct (src2 _ _ _ _ _ Lk Lj Si) as (-> & -> & ->). vm_compute. reflexivity.
    - apply (wire_field_differs (fun _ => cxh) (fun _ => HIAdmit.Wire) _ _ s_content_length); [cbn; lia|cbn; lia|reflexivity|intros H; vm_compute in H; discriminate H|intros []|].
      intros i Si. cbn in Si. subst i. vm_compute. discriminate.
  Qed.

  (** SDII-F98, the historical units with their premise met.
      PH-24: the content read from a different start differs. *)
  Theorem ph24_inst :
    ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn)
        ((fun a b => e2 a b) (s2b "GET", s2b "/x", [(s_host, s2b "a")], s2b "xy") (s2b "GET", s2b "/x", [(s_host, s2b "a")], s2b "y")).
  Proof.
    apply (content_differs (fun _ => cxh) (fun _ => HIAdmit.Wire)); [cbn; lia|cbn; lia|intros []|].
    intros i Si. cbn in Si. subst i. vm_compute. discriminate.
  Qed.

  (** PH-30: a line whose name starts with SP read as a continuation of the
      Accept line before it: Accept reads otherwise, and the line is gone. *)
  Theorem ph30_inst :
    let a := v_f [(s_host, s2b "a"); (s2b "accept", s2b "text/html"); (s2b " x-foo", s2b "1")] in
    let b := v_f [(s_host, s2b "a"); (s2b "accept", s2b "text/html x-foo: 1")] in
    ~ FKeep (s2b "accept") (vfs a) (vfs b) /\ ~ FKeep (s2b " x-foo") (vfs a) (vfs b) /\
    ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b).
  Proof.
    intros a b. split; [vm_compute; intros [E _]; discriminate E|split; [vm_compute; discriminate|]].
    apply (wire_field_differs (fun _ => cxh) (fun _ => HIAdmit.Wire) _ _ (s2b "accept")); [cbn; lia|cbn; lia|reflexivity|intros H; vm_compute in H; discriminate H|intros []|].
    intros i Si. cbn in Si. subst i. vm_compute. intros [E _]. discriminate E.
  Qed.

  (** SD347: neither implies the other. *)
  Theorem keep_h_apart :
    (exists a b, R3keep (hpol hid g d rn) (e2 a b) /\ ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b)) /\
    (exists a b, R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b) /\ ~ R3keep (hpol hid g d rn) (e2 a b)).
  Proof.
    split.
    - destruct quote_missed as (K & _ & N). eexists _, _. split; [exact K|exact N].
    - destruct combine_misjudged as (N & H). eexists _, _. split; [exact H|exact N].
  Qed.
End Witness.

(** ** SD345-C, an authorization control (SDII-F97): a step granted the
    content is exempt.  This shows the grant takes effect; it is not a
    content transformation HTTP gives a meaning to (HF has none yet). *)
Definition t_content : @step fview ha := Step (fun v => v) (fun x => x = HContent).

Theorem content_grant g d rn :
  let a := v_f [(s_host, s2b "a"); (s2b "content-encoding", s2b "gzip")] in
  let b := (s2b "GET", s2b "/x", [(s_host, s2b "a"); (s2b "content-encoding", s2b "gzip")], s2b "zz") : fview in
  ~ R3h (fun _ => cxh) (fun _ => HIAdmit.Wire) (hpol hid g d rn) (e2 a b) /\
  ContentIntegrity (hpol t_content g d rn) (e2 a b).
Proof.
  intros a b. split.
  - apply (content_differs (fun _ => cxh) (fun _ => HIAdmit.Wire)); [cbn; lia|cbn; lia|intros []|].
    intros i Si. cbn in Si. subst i. vm_compute. discriminate.
  - intros k j i _ _ _ G. exfalso. apply G. reflexivity.
Qed.

(** ** For HS: what [HFProxy.FwdReq] gives [R3h] on a proxy hop *)
Theorem fwdreq_keeps lv px q q' : HFProxy.FwdReq lv px q q' -> (forall n, HFProxy.px_blocks px n = false) -> HFProxy.px_transforms px = false ->
  hnf HMethod (fview_of q') = hnf HMethod (fview_of q) /\
  (forall n, covered HIAdmit.Proxy (conn_options (req_fields q)) n = true -> FKeep n (req_fields q) (req_fields q')) /\
  vcontent (fview_of q') = vcontent (fview_of q).
Proof.
  intros F B T. split; [cbn; rewrite (HFProxy.fq_method _ _ _ _ F); reflexivity|split].
  - intros n C. apply fkeep_eq. apply (HFProxy.fq_fields _ _ _ _ F n). apply e2e_end; [apply B|exact C].
  - cbn. exact (HFProxy.fq_body _ _ _ _ F T).
Qed.
