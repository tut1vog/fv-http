(** * SD-II-R-V (R116–R120): field values, content and trailers in the core observation

    The fourth round's core observation compared fields by their names
    ([RHop4.cview]'s [cf]) and took the fields a relay may change from a
    fixed list ([RHop4.hop_names]).  The review asked to reuse SD-II-N
    instead:

    - a field is compared by what HF reads of it ([SNField.FKeep]): a list
      field by its members, so that lines a recipient may combine say the
      same (RFC 9110 §5.3); every other field by its values octet for
      octet, so that two SP inside a quoted string read as one are a
      difference (RFC 9110 §5.6.4; [SNField.quote_missed]);
    - the fields a relay must keep are HF's end-to-end fields
      ([SNField.e2e]): not named by the received Connection, not a known
      hop-by-hop field, not one HF's proxy makes anew (RFC 9110 §7.6.1);
    - content is the content after the transfer coding is removed
      ([SNField.vcontent], [HFMessage.ms_content]): framing is not content;
    - trailer fields are compared like fields; a relay keeps the
      end-to-end ones.

    Each comparison exposes a conflict of message identity or protocol
    interpretation: the same bytes read as different fields, or a relay
    that changes what the next hop is asked to do.  None of it states that
    a component processes fields correctly. *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Spec HFUri RHccI RHop4 RHop5 RCore5.
From FvHttp Require SNField HFField RHop3 SNTarget.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** F177: [qs] is the start of the content relative to the start of the
    message as the component framed it (the fourth round's [cr]): the
    message role of the octets.  PH-24 (F-035) is a disagreement on it
    with neither content value established ([RHop3Ex.v_role_i]).  It is
    compared on one connection; a relay reframes, so it is not compared
    across one. *)
Record qview := QV {
  qm : option bytes; qt : option tview; qf : option (list field); qc : option bytes; qtr : option (list field); qs : option nat }.

Definition fsame (fs fs' : list field) : Prop := forall n, SNField.FKeep n fs fs'.

Definition s_conn : bytes := B "connection".
Definition opts_of (fs : list field) : list bytes := map lower (list_elems (field_values s_conn fs)).

Definition fkept (opts : list bytes) (fs fs' : list field) : Prop := forall n, SNField.e2e opts n = true -> SNField.FKeep n fs fs'.

(** On one connection. *)
Definition qok (a b : qview) : Prop :=
  agree eq (qm a) (qm b) /\ agree eq (qt a) (qt b) /\ agree fsame (qf a) (qf b) /\
  agree eq (qc a) (qc b) /\ agree fsame (qtr a) (qtr b) /\ agree eq (qs a) (qs b).

(** Across a relay: the read view [a] and the written view [b]. *)
Definition qfwd (a b : qview) : Prop :=
  agree eq (qm a) (qm b) /\ agree eq (qt a) (qt b) /\ agree (fun fs fs' => fkept (opts_of fs) fs fs') (qf a) (qf b) /\
  agree eq (qc a) (qc b) /\ agree (fkept []) (qtr a) (qtr b).

(** F179: the target must be a determined identity, not merely a class:
    a target whose class is observed but whose identity HF cannot make
    ([SNTarget.TNoAuth], or out of the domain) leaves the observation
    incomplete. *)
Definition qfull (a : qview) : Prop :=
  qm a <> None /\ (exists t i, qt a = Some t /\ tcls t = SNTarget.TIdent /\ tid t = Some i) /\
  qf a <> None /\ qc a <> None /\ qtr a <> None /\ qs a <> None.

Definition QSafe := Safe5 qok qok qfwd qfull.
Definition QViol := Viol5 qok qok qfwd.

(** A relay that changes what it must keep is a violation of the
    candidate, whatever the rest of the observation. *)
Theorem fwd_conflict {V} (ok1 ok2 fwdok : V -> V -> Prop) e : WF5 e -> forall c i k v v',
  In ((c, i), k) (fq (h4 e)) -> cval (h4 e) c i = Some v -> pval (h4 e) k = Some v' -> ~ fwdok v v' -> Viol5 ok1 ok2 fwdok e.
Proof. intros W c i k v v' I Ec Ep N. split; [exact W|intros (_ & _ & F & _); exact (N (F c i k v v' I Ec Ep))]. Qed.

(** ** Deciding [fsame] and [fkept] on finite observations *)
Lemma out_names (N : list bytes) fs fs' n : (forall f, In f (fs ++ fs') -> In (lower (fst f)) N) -> ~ In n N -> SNField.FKeep n fs fs'.
Proof.
  intros C Nn. apply SNField.fkeep_eq.
  assert (Z : forall l, (forall f, In f l -> In (lower (fst f)) N) -> field_values n l = []).
  { induction l as [|f l IH]; intros Cl; [reflexivity|]. unfold field_values. cbn.
    destruct (bytes_eqb (lower (fst f)) n) eqn:E.
    - apply bytes_eqb_eq in E. exfalso. apply Nn. rewrite <- E. apply Cl. left. reflexivity.
    - apply IH. intros g I. apply Cl. right. exact I. }
  rewrite (Z fs), (Z fs'); [reflexivity| |]; intros f I; apply C, in_or_app; [right|left]; exact I.
Qed.

Lemma fsame_by (N : list bytes) fs fs' : (forall f, In f (fs ++ fs') -> In (lower (fst f)) N) ->
  Forall (fun n => SNField.FKeep n fs fs') N -> fsame fs fs'.
Proof.
  intros C F n. destruct (SNField.memb n N) eqn:M.
  - apply SNField.memb_in in M. rewrite Forall_forall in F. exact (F n M).
  - apply (out_names N); [exact C|intros I; apply SNField.memb_in in I; congruence].
Qed.

Lemma fkept_by (N : list bytes) o fs fs' : (forall f, In f (fs ++ fs') -> In (lower (fst f)) N) ->
  Forall (fun n => SNField.e2e o n = true -> SNField.FKeep n fs fs') N -> fkept o fs fs'.
Proof.
  intros C F n E. destruct (SNField.memb n N) eqn:M.
  - apply SNField.memb_in in M. rewrite Forall_forall in F. exact (F n M E).
  - apply (out_names N); [exact C|intros I; apply SNField.memb_in in I; congruence].
Qed.

Ltac names := intros f I; cbn in I; repeat (destruct I as [<-|I]; [vm_compute; repeat (first [left; reflexivity|right])|]); destruct I.
Ltac keeps := repeat constructor; unfold SNField.FKeep; vm_compute;
  first [reflexivity|split; [reflexivity|intros; reflexivity]|intros; first [reflexivity|split; [reflexivity|intros; reflexivity]|discriminate]].

(** ** Field values *)
Definition h_a : field := (B "Host", B "a").

(** Two Accept lines and their combination say the same (RFC 9110 §5.3). *)
Theorem combine_same :
  fsame [h_a; (B "Accept", B "text/html"); (B "Accept", B "text/plain")] [h_a; (B "Accept", B "text/html, text/plain")].
Proof. apply (fsame_by [B "host"; B "accept"]); [names|keeps]. Qed.

(** Two SP inside a quoted string read as one are a difference. *)
Definition cd (v : bytes) : list field := [h_a; (B "Content-Disposition", v)].

Theorem quote_differs : ~ fsame (cd (B "attachment; filename=""a  b""")) (cd (B "attachment; filename=""a b""")).
Proof. intros S. specialize (S (B "content-disposition")). vm_compute in S. discriminate S. Qed.

(** The same, for a field outside HF's lists: lines of a field that is not
    a list are not combined. *)
Theorem single_not_combined : ~ fsame [h_a; (B "X-A", B "1"); (B "X-A", B "2")] [h_a; (B "X-A", B "1, 2")].
Proof. intros S. specialize (S (B "x-a")). vm_compute in S. discriminate S. Qed.

(** ** Relay: HF's end-to-end fields instead of a fixed list *)
Definition rd : list field := [h_a; (B "Connection", B "x-o"); (B "X-O", B "1"); (B "X-A", B "1")].

(** The proxy drops the option the received Connection names, and remakes
    Connection and Host: it keeps what it must. *)
Theorem drop_option_ok : fkept (opts_of rd) rd [(B "Host", B "a"); (B "X-A", B "1")].
Proof. apply (fkept_by [B "host"; B "connection"; B "x-o"; B "x-a"]); [names|keeps]. Qed.

(** The fixed list of the fourth round did not know [X-O] is named by
    Connection: it judged the same relay a change. *)
Theorem fixed_list_misjudged :
  e2e_names (map fst rd) <> e2e_names (map fst [(B "Host", B "a"); (B "X-A", B "1")]).
Proof. vm_compute. discriminate. Qed.

(** The fourth round compared names only: a relay that changes an
    end-to-end value passed. *)
Definition rd2 : list field := [h_a; (B "X-A", B "2")].

Theorem value_change_missed :
  e2e_names (map fst [h_a; (B "X-A", B "1")]) = e2e_names (map fst rd2) /\ ~ fkept (opts_of [h_a; (B "X-A", B "1")]) [h_a; (B "X-A", B "1")] rd2.
Proof.
  split; [vm_compute; reflexivity|].
  intros K. specialize (K (B "x-a") ltac:(vm_compute; reflexivity)). vm_compute in K. discriminate K.
Qed.

(** A relay that adds an end-to-end field the client did not send. *)
Theorem added_field : ~ fkept (opts_of [h_a]) [h_a] [h_a; (B "X-A", B "1")].
Proof. intros K. specialize (K (B "x-a") ltac:(vm_compute; reflexivity)). vm_compute in K. discriminate K. Qed.

(** ** Content and trailers *)
Definition qv (fs : list field) (c : bytes) (tr : list field) : qview := QV (Some (B "GET")) None (Some fs) (Some c) (Some tr) (Some 0).

(** Content is compared after the transfer coding is removed: the same
    content framed by a length or chunked is the same view. *)
Theorem content_differs : ~ qok (qv [h_a] (B "ab") []) (qv [h_a] (B "ax") []).
Proof. intros (_ & _ & _ & C & _). specialize (C _ _ eq_refl eq_refl). discriminate C. Qed.

Theorem trailer_differs : ~ qok (qv [h_a] [] [(B "X-T", B "1")]) (qv [h_a] [] [(B "X-T", B "2")]).
Proof. intros (_ & _ & _ & _ & T & _). specialize (T _ _ eq_refl eq_refl (B "x-t")). vm_compute in T. discriminate T. Qed.

Theorem trailer_relay_ok : qfwd (qv rd (B "ab") [(B "X-T", B "1")]) (qv [h_a; (B "X-A", B "1")] (B "ab") [(B "X-T", B "1")]).
Proof.
  split; [intros p q E F; cbn in E, F; congruence|split; [intros p q E; discriminate E|split; [|split]]].
  - intros fs fs' E F. cbn in E, F. injection E as <-. injection F as <-.
    apply (fkept_by [B "host"; B "connection"; B "x-o"; B "x-a"]); [names|keeps].
  - intros p q E F. cbn in E, F. congruence.
  - intros fs fs' E F. cbn in E, F. injection E as <-. injection F as <-. apply (fkept_by [B "x-t"]); [names|keeps].
Qed.
