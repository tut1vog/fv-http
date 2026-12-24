(** * HF-II-F, extensions and verified errata (HF96, HF98; RFC 9110 §16, §14.1.1, §15.4.9)

    What a recipient does with what it does not know is where the element
    is: methods [HFMethod.RefusalCode] and [HFMethod.RegOk], status codes
    [HFStatus.interpret], fields [HFField.Ignores] and
    [HFField.unknown_req_forwarded], range units
    [HFProcessing.unknown_unit_ignored], trailer fields
    [HFTrailer.permitted].  Here is the other side: what a new definition
    may not do, so that these stay right.

    - [NewMethod]: not one of the names there are; messages are read as
      those of GET ([method_framed], [method_target]);
    - [NewStatus]: in a class; who does not know it finds the same content
      ([status_same_content]) and never takes an interim response for a
      final one ([status_same_interim]);
    - [NewField]: its name; [extend]: the definitions with one more;
      [extend_old]: the others keep their meaning, and who does not know
      the field reads the message as before ([extend_unseen]);
    - errata of RFC 9110: [ranges_ows] (EID 7306), [permanent_keeps]
      (EID 7109). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFUri HFResource HFTargetUri HFVia HFSyntax HFProxy HFField HFTrailer.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Methods (§16.1) *)
Definition NewMethod (lv : level) (m : bytes) : Prop :=
  matches token m /\ is_standard_method m = false /\ (lv = Should -> forall r, m <> B "M-" ++ r).
Lemma not_standard m n : is_standard_method m = false -> In n standard_methods -> bytes_eqb m n = false.
Proof. intros F I. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. subst n. apply mem_In in I. unfold is_standard_method in F. congruence. Qed.
Lemma new_bodiless lv m st : NewMethod lv m -> bodiless m st = bodiless s_GET st /\ no_cl m st = no_cl s_GET st.
Proof.
  intros (_ & F & _). pose proof (not_standard m s_HEAD_c F ltac:(cbn; tauto)) as H. pose proof (not_standard m s_CONNECT_c F ltac:(cbn; tauto)) as C. change s_HEAD_c with s_HEAD in H. change s_CONNECT_c with s_CONNECT in C.
  unfold bodiless, no_cl, no_body, tunnel. rewrite H, C. split; reflexivity.
Qed.
(** "definitions of new methods cannot change the parsing algorithm or
    prohibit the presence of content". *)
Theorem method_framed lv m r : NewMethod lv m -> (Framed m r <-> Framed s_GET r).
Proof. intros N. destruct (new_bodiless lv m (status r) N) as [E1 E2]. split; intros [F1 F2 F3]; constructor; rewrite ?E1, ?E2 in *; assumption. Qed.
(** "new methods cannot use the special host:port and asterisk forms". *)
Theorem method_target lv p m t : NewMethod lv m -> target_ok p m t = true -> form_of m t = FOrigin \/ form_of m t = FAbsolute.
Proof.
  intros (_ & F & _) OK. destruct (form_ok p m t OK) as (_ & A & S). destruct (form_of m t); auto; exfalso.
  - rewrite (proj1 A eq_refl) in F. discriminate F.
  - rewrite (S eq_refl) in F. discriminate F.
Qed.

(** ** Status codes (§16.2) *)
Definition NewStatus (st : nat) : Prop := 100 <= st < 600 /\ is_standard st = false.
Lemma new_not st n : NewStatus st -> In n standard_status -> (st =? n) = false.
Proof.
  intros [_ F] I. apply Nat.eqb_neq. intros ->. unfold is_standard in F. assert (X : existsb (Nat.eqb n) standard_status = true) by (apply existsb_exists; exists n; split; [exact I|apply Nat.eqb_refl]). congruence.
Qed.
Lemma x00_range st : 100 <= st < 600 -> x00 (recv_class st) <= st < x00 (recv_class st) + 100.
Proof.
  intros H. unfold recv_class, sclass_of. destruct (Nat.ltb_spec st 100); [lia|]. destruct (Nat.ltb_spec st 200); [cbn; lia|]. destruct (Nat.ltb_spec st 300); [cbn; lia|]. destruct (Nat.ltb_spec st 400); [cbn; lia|]. destruct (Nat.ltb_spec st 500); [cbn; lia|]. destruct (Nat.ltb_spec st 600); [cbn; lia|lia].
Qed.
(** "new status codes cannot disallow content": one that is not interim
    has content where the x00 of its class has it. *)
Theorem status_same_content st m : NewStatus st -> bodiless m st = bodiless m (interpret is_standard st) /\ no_cl m st = no_cl m (interpret is_standard st).
Proof.
  intros N. pose proof (new_not st 101 N ltac:(cbn; tauto)) as E1. pose proof (new_not st 204 N ltac:(cbn; tauto)) as E2. pose proof (new_not st 304 N ltac:(cbn; tauto)) as E3. destruct N as [R F].
  unfold interpret. rewrite F. pose proof (x00_range st R) as X. unfold bodiless, no_cl, no_body, tunnel. rewrite E1, E2, E3.
  assert (C : (200 <=? st) = (200 <=? x00 (recv_class st)) /\ (st <? 300) = (x00 (recv_class st) <? 300) /\ (100 <=? st) = (100 <=? x00 (recv_class st)) /\ (st <? 200) = (x00 (recv_class st) <? 200) /\
    (x00 (recv_class st) =? 101) = false /\ (x00 (recv_class st) =? 204) = false /\ (x00 (recv_class st) =? 304) = false).
  { destruct (recv_class st); cbn [x00] in *; repeat split; try reflexivity; repeat match goal with |- (?a <=? ?b) = _ => destruct (Nat.leb_spec a b) | |- (?a <? ?b) = _ => destruct (Nat.ltb_spec a b) end; try reflexivity; lia. }
  destruct C as (C1 & C2 & C3 & C4 & C5 & C6 & C7). rewrite C1, C2, C3, C4, C5, C6, C7. split; reflexivity.
Qed.
Theorem status_same_interim st : NewStatus st -> interim st = interim (interpret is_standard st).
Proof.
  intros N. pose proof (new_not st 101 N ltac:(cbn; tauto)) as E1. destruct N as [R F]. unfold interpret. rewrite F. pose proof (x00_range st R) as X. unfold interim. rewrite E1.
  destruct (recv_class st); cbn [x00] in *; destruct (Nat.leb_spec 100 st), (Nat.ltb_spec st 200); try reflexivity; lia.
Qed.

(** ** Fields (§16.3) *)
Definition name_char (b : byte) : bool := let n := bnat b in ((97 <=? n) && (n <=? 122)) || ((65 <=? n) && (n <=? 90)) || ((48 <=? n) && (n <=? 57)) || (n =? 45) || (n =? 46).
Definition letter (b : byte) : bool := let n := bnat b in ((97 <=? n) && (n <=? 122)) || ((65 <=? n) && (n <=? 90)).
(** The registry asks for letters, digits and hyphen, §16.3.2.1 lets a
    full stop pass as well: both are a SHOULD, and this is the wider. *)
Definition NewField (lv : level) (n : bytes) : Prop :=
  matches field_name n /\ (forall au, std au (lower n) = None) /\ (lv = Should -> forallb name_char n = true /\ match n with b :: _ => letter b = true | [] => False end).
Definition extend (d : defs) (n : bytes) (k : fdef) : defs := fun m => if bytes_eqb m (lower n) then Some k else d m.
Theorem extend_old lv au n k m : NewField lv n -> std au m <> None -> extend (std au) n k m = std au m.
Proof. intros (_ & F & _) H. unfold extend. destruct (bytes_eqb m (lower n)) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. subst m. destruct (H (F au)). Qed.
(** Whatever is read by the definitions there were reads the same with
    the new field in the message. *)
Theorem extend_unseen lv au {T : Type} (f : list field -> T) n v fs gs : NewField lv n -> Ignores (std au) f -> f (fs ++ (n, v) :: gs) = f (fs ++ gs).
Proof.
  intros (_ & F & _) I. rewrite <- (I (fs ++ (n, v) :: gs)), <- (I (fs ++ gs)). unfold drop_unknown. rewrite !filter_app. cbn [filter fst]. unfold known at 2. rewrite (F au). reflexivity.
Qed.
(** "If the field is allowable in trailers; by default, it will not be." *)
Theorem extend_trailer lv au n : NewField lv n -> permitted (std au) (lower n) = false.
Proof. intros (_ & F & _). unfold permitted. rewrite (F au). reflexivity. Qed.
Example ex_new : NewMethod Should (B "PURGE") /\ ~ NewMethod Must (B "GET") /\ NewStatus 429 /\ interpret is_standard 429 = 400 /\ ~ NewStatus 204 /\ NewField Should (B "Foo-Desc") /\ ~ NewField Should (B "foo_desc") /\ NewField Must (B "foo_desc") /\ ~ NewField Must (B "ETag").
Proof.
  split; [split; [apply matchb_spec; vm_compute; reflexivity|split; [vm_compute; reflexivity|intros _ r; discriminate]]|]. split; [intros (_ & H & _); vm_compute in H; discriminate H|].
  split; [split; [lia|vm_compute; reflexivity]|]. split; [vm_compute; reflexivity|]. split; [intros [_ H]; vm_compute in H; discriminate H|].
  split; [split; [apply matchb_spec; vm_compute; reflexivity|split; [intros []; vm_compute; reflexivity|intros _; split; vm_compute; reflexivity]]|].
  split; [intros (_ & _ & H); destruct (H eq_refl) as [X _]; vm_compute in X; discriminate X|]. split; [split; [apply matchb_spec; vm_compute; reflexivity|split; [intros []; vm_compute; reflexivity|discriminate]]|].
  intros (_ & H & _). specialize (H true). vm_compute in H. discriminate H.
Qed.

(** ** Verified errata of RFC 9110

    EID 7306, §14.1.1: ranges-specifier = range-unit "=" OWS range-set;
    the example "bytes= 0-999, 4500-5499, -1000" of the RFC needs it. *)
Lemma elems_ows o w : Blank o -> list_elems [o ++ w] = list_elems [w].
Proof.
  intros B0. unfold list_elems. cbn [flat_map]. rewrite !app_nil_r, !qsplit_comma. rewrite (blank_whole COMMA eq_refl eq_refl o B0 w).
  destruct (qsplit COMMA false false w) as [|h t] eqn:Q.
  - exfalso. clear -Q. revert Q. destruct w as [|b w]; cbn; [discriminate|]. repeat match goal with |- context [if ?c then _ else _] => destruct c end; try discriminate; unfold cons_hd; destruct (qsplit _ _ _ _); discriminate.
  - rewrite onto_cons. cbn [map filter]. replace (trim (o ++ h)) with (trim h); [reflexivity|].
    unfold trim. f_equal. induction B0 as [|b o X _ IH]; [reflexivity|]. cbn [List.app ltrim]. rewrite X. exact IH.
Qed.
Theorem ranges_ows (unit o set : bytes) : ~ In x3d unit -> Blank o -> parse_ranges (unit ++ [x3d] ++ o ++ set) = parse_ranges (unit ++ [x3d] ++ set).
Proof.
  intros N BO. unfold parse_ranges. cbn [List.app]. rewrite !split_first_app by exact N. pose proof (elems_ows o set BO) as E. unfold bytes in *. rewrite E. reflexivity. Qed.
Example ranges_example : parse_ranges (B "bytes= 0-999, 4500-5499, -1000") = parse_ranges (B "bytes=0-999,4500-5499,-1000") /\ exists l, parse_ranges (B "bytes= 0-999, 4500-5499, -1000") = RBytes l /\ length l = 3.
Proof. split; [vm_compute; reflexivity|]. eexists. split; vm_compute; reflexivity. Qed.
(** EID 7109, §15.4.9: as with 307, the user agent MUST NOT change the
    method when it follows a 308 by itself. *)
Theorem permanent_keeps lv res q v q' : Follows lv 307 res q v q' \/ Follows lv 308 res q v q' -> req_method q' = req_method q /\ req_body q' = req_body q.
Proof.
  intros [F|F]; (assert (M : req_method q' = req_method q) by (eapply follow_keeps_method; [exact F|discriminate|discriminate|discriminate])); (split; [exact M|]); destruct F as (_ & _ & _ & _ & BD & _); exact (BD M).
Qed.
