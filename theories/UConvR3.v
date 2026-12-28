(** * SD-II-VI, F296 to F298 (file UConvR3): the Content-Length check
      with its context, three outcomes, and evidence

    The user's ruling on [UConvR2.CLOk] (#880, section 三):

    - F296: what Content-Length means depends on the request method and
      the response status (RFC 9110 8.6): the length of the content; for a
      HEAD or 304 response the length the GET or 200 response would have;
      for 1xx, 204 and a 2xx to CONNECT none may be sent.  [clctx] carries
      the method (from the exchange's request) and the status;
    - F297: a conversion is right ([COK]), contradicts the evidence
      ([CConflict]), or cannot be decided on the evidence ([CUnknown]);
      only [CConflict] is a conflict, [CUnknown] leaves a Gap;
    - F298: a new length for a response without content is accepted only
      on evidence of the proxy's own computation ([ev_len]); the value
      written is not evidence of itself ([written_not_evidence]).

    A field sent where none may be sent (1xx, 204, 2xx to CONNECT) is a
    breach of the sender's obligations, not a disagreement between the
    hops: it is reported apart ([cl_noncompliant]), and the conversion
    outcome is [COK] when the value is kept or removed.

    Results: [cl_conflict_sound] (a conflict only where the written value
    contradicts either the forwarded content or the evidence),
    [cl_unknown_iff] (Unknown exactly for a changed length without
    content and without evidence), [cl_ok_kept], [cl_ok_removed], and the
    regressions [r_recomputed], [r_wrong_len], [r_head_noev],
    [r_head_ev], [r_head_badev], [r_204]. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec Response.
From FvHttp Require Grammar H1Ser.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".
Local Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.

Inductive cverdict := COK | CConflict | CUnknown.

Record clctx := ClCtx { cx_meth : bytes; cx_status : nat }.

(** Evidence from the execution: the length the proxy computed for the
    representation it serves (a transformed one included), if any. *)
Record clev := ClEv { ev_len : option nat }.

Definition bodiless_meaning (x : clctx) : bool :=
  bytes_eqb (cx_meth x) s_HEAD || (cx_status x =? 304).
Definition forbidden (x : clctx) : bool :=
  (cx_status x <? 200) || (cx_status x =? 204) || (bytes_eqb (cx_meth x) Grammar.s_CONNECT && (200 <=? cx_status x) && (cx_status x <? 300)).

Definition list_eqb (a b : list bytes) : bool := if list_eq_dec (list_eq_dec Byte.byte_eq_dec) a b then true else false.

(** [a]: the values upstream, [b]: downstream, [c]: the content forwarded. *)
Definition cl_judge (x : clctx) (e : clev) (a b : list bytes) (c : bytes) : cverdict :=
  if list_eqb b a then COK
  else match b with
  | [] => COK
  | [v] =>
      if forbidden x then COK
      else if bodiless_meaning x then
        match ev_len e with
        | Some n => if bytes_eqb v (H1Ser.dec n) then COK else CConflict
        | None => CUnknown
        end
      else if bytes_eqb v (H1Ser.dec (length c)) then COK else CConflict
  | _ => CConflict
  end.

Definition cl_noncompliant (x : clctx) (b : list bytes) : bool := forbidden x && negb (match b with [] => true | _ => false end).

Lemma list_eqb_true a b : list_eqb a b = true <-> a = b.
Proof. unfold list_eqb. destruct (list_eq_dec (list_eq_dec Byte.byte_eq_dec) a b); split; congruence. Qed.

Theorem cl_ok_kept x e a c : cl_judge x e a a c = COK.
Proof. unfold cl_judge. rewrite (proj2 (list_eqb_true a a) eq_refl). reflexivity. Qed.

Theorem cl_ok_removed x e a c : cl_judge x e a [] c = COK.
Proof. unfold cl_judge. destruct (list_eqb [] a); reflexivity. Qed.

Theorem cl_unknown_iff x e a b c : cl_judge x e a b c = CUnknown <->
  b <> a /\ (exists v, b = [v]) /\ forbidden x = false /\ bodiless_meaning x = true /\ ev_len e = None.
Proof.
  unfold cl_judge. destruct (list_eqb b a) eqn:Q.
  - apply list_eqb_true in Q. split; [discriminate|intros (N & _); contradiction].
  - assert (N : b <> a) by (intros E; subst; rewrite (proj2 (list_eqb_true a a) eq_refl) in Q; discriminate).
    destruct b as [|v [|w l]].
    + split; [discriminate|intros (_ & (v & E) & _); discriminate E].
    + destruct (forbidden x) eqn:F; [split; [discriminate|intros (_ & _ & E & _); discriminate E]|].
      destruct (bodiless_meaning x) eqn:B.
      * destruct (ev_len e) eqn:L; [destruct (bytes_eqb v _); split; try discriminate; intros (_ & _ & _ & _ & E); discriminate E|].
        split; [intros _; split; [exact N|split; [eauto|auto]]|reflexivity].
      * destruct (bytes_eqb v _); split; try discriminate; intros (_ & _ & _ & E & _); discriminate E.
    + split; [discriminate|intros (_ & (v' & E) & _); discriminate E].
Qed.

(** A conflict needs a contradiction: several values, or one value that is
    neither the forwarded content's length nor the evidence. *)
Theorem cl_conflict_sound x e a b c : cl_judge x e a b c = CConflict ->
  b <> a /\ ((exists v w l, b = v :: w :: l) \/
   (exists v, b = [v] /\ forbidden x = false /\
     ((bodiless_meaning x = false /\ v <> H1Ser.dec (length c)) \/
      (bodiless_meaning x = true /\ exists n, ev_len e = Some n /\ v <> H1Ser.dec n)))).
Proof.
  unfold cl_judge. destruct (list_eqb b a) eqn:Q; [discriminate|].
  assert (N : b <> a) by (intros E; subst; rewrite (proj2 (list_eqb_true a a) eq_refl) in Q; discriminate).
  intros C. split; [exact N|]. destruct b as [|v [|w l]]; [discriminate|right|left; eauto].
  exists v. split; [reflexivity|]. destruct (forbidden x) eqn:F; [discriminate|split; [reflexivity|]].
  destruct (bodiless_meaning x) eqn:B.
  - right. split; [reflexivity|]. destruct (ev_len e) as [n|]; [|discriminate]. exists n. split; [reflexivity|].
    destruct (bytes_eqb v (H1Ser.dec n)) eqn:E; [discriminate|]. intros ->. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in E. discriminate.
  - left. split; [reflexivity|]. destruct (bytes_eqb v _) eqn:E; [discriminate|]. intros ->. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in E. discriminate.
Qed.

(** F298: the value written is not evidence of itself.  With no evidence
    of the proxy's own computation, a changed length on a HEAD or 304
    response is never accepted, whatever it is. *)
Theorem written_not_evidence x a v c : forbidden x = false -> bodiless_meaning x = true -> [v] <> a ->
  cl_judge x (ClEv None) a [v] c = CUnknown.
Proof. intros F B N. apply cl_unknown_iff. split; [exact N|split; [eauto|split; [exact F|split; [exact B|reflexivity]]]]. Qed.

(** ** Regressions *)
Definition get200 := ClCtx (s2b "GET") 200.
Definition head200 := ClCtx s_HEAD 200.
Definition get204 := ClCtx (s2b "GET") 204.

Theorem r_recomputed : cl_judge get200 (ClEv None) [s2b "9"] [s2b "5"] (s2b "hello") = COK.
Proof. vm_compute. reflexivity. Qed.
Theorem r_wrong_len : cl_judge get200 (ClEv None) [s2b "5"] [s2b "7"] (s2b "hello") = CConflict.
Proof. vm_compute. reflexivity. Qed.
(** A transforming proxy's new HEAD length: Gap without evidence, right
    with evidence of the computed length, a conflict when the evidence
    says otherwise. *)
Theorem r_head_noev : cl_judge head200 (ClEv None) [s2b "5"] [s2b "3"] [] = CUnknown.
Proof. vm_compute. reflexivity. Qed.
Theorem r_head_ev : cl_judge head200 (ClEv (Some 3)) [s2b "5"] [s2b "3"] [] = COK.
Proof. vm_compute. reflexivity. Qed.
Theorem r_head_badev : cl_judge head200 (ClEv (Some 4)) [s2b "5"] [s2b "3"] [] = CConflict.
Proof. vm_compute. reflexivity. Qed.
(** An empty GET response: Content-Length 0 added by recomputation would
    be [dec 0] of the empty content, so it is right. *)
Theorem r_empty_get : cl_judge get200 (ClEv None) [] [s2b "0"] [] = COK.
Proof. vm_compute. reflexivity. Qed.
(** 204 with a Content-Length: a breach of the sender's obligations,
    reported apart, not a conversion conflict. *)
Theorem r_204 : cl_judge get204 (ClEv None) [] [s2b "0"] [] = COK /\ cl_noncompliant get204 [s2b "0"] = true.
Proof. split; vm_compute; reflexivity. Qed.
