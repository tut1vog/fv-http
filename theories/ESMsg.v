(** * ES-VI-D2, part 1: HTTP/2 response message semantics (ES222–ES226)

    ES-VI-D1 ([ESFrame]) assembles an [xmsg] from frames: interim field
    blocks, the final field block, the body, the trailers.  It never
    asks whether the result is a well-formed HTTP response.  This file
    gives that question an answer that does not mention frames at all:

    - [RespValid] is a declarative predicate on a message and the method
      of the request it answers.  It is stated with list shapes,
      [Forall] and arithmetic, not with the frame automaton [sauto] or
      the receiver [ESFrame.rout], so soundness of the frame layer
      against it (ES228) is not circular.
    - [resp_check] is the executable check, built from the existing
      response layer [H2Resp.accept_resp] (status, field and
      Content-Length checks of RFC 9113 §8, the method context of RFC
      9110 §6.4.1) and [H2Resp.split_status] for interim responses.
    - [resp_check_iff]: the two agree.

    The common field checks ([H2Msg.name_ok], [H2Msg.value_ok],
    [H2Msg.field_allowed]) are reused as they are: they are the byte-
    class and connection-specific-field rules shared by both directions.

    ES223 [:status]: exactly one, first, three digits
    ([status_sec_iff], [status_code_iff]).  ES224 fields and trailers:
    the common field checks; no pseudo-header in trailers.  ES225
    Content-Length: at most one, a decimal equal to the body length,
    unless the response has no content.  ES226 method context: HEAD, 1xx,
    204, 304 carry no content; the Content-Length check is off for
    every response without content (and a 2xx to CONNECT). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require Spec Downgrade H2Msg H2Resp.
From FvHttp Require Import ESFrame.
Import ListNotations.

Definition status_name := H2Resp.status_name.
Definition np (f : field) : Prop := H2Msg.is_pseudo (fst f) = false.

(** ** ES223: the status pseudo-header *)

Definition dig (b : byte) : nat := bnat b - 48.
Definition DigitB (b : byte) : Prop := H2Msg.is_digit b = true.

(** The three-digit status code, declaratively. *)
Definition StatusVal (v : bytes) (c : nat) : Prop :=
  exists a b d, v = [a; b; d] /\ DigitB a /\ DigitB b /\ DigitB d /\ c = dig a * 100 + dig b * 10 + dig d.

(** A field section of a response: [:status] first, then only regular
    fields. *)
Definition StatusSec (fs : list field) (s : bytes) (rest : list field) : Prop :=
  fs = (status_name, s) :: rest /\ Forall np rest.

Lemma status_pseudo : H2Msg.is_pseudo status_name = true.
Proof. reflexivity. Qed.

Lemma split_true st fs st' rest :
  H2Resp.split_status true st fs = Some (st', rest) <-> st' = st /\ rest = fs /\ Forall np fs.
Proof.
  revert st' rest. induction fs as [|[n v] fs IH]; intros st' rest; cbn.
  - split; [intros H; injection H as <- <-; auto|intros (-> & -> & _); reflexivity].
  - destruct (H2Msg.is_pseudo n) eqn:P.
    + split; [discriminate|intros (_ & _ & F); inversion F as [|? ? Hp]; unfold np in Hp; cbn in Hp; congruence].
    + destruct (H2Resp.split_status true st fs) as [[st1 r1]|] eqn:E.
      * destruct (proj1 (IH st1 r1) eq_refl) as (-> & -> & F). split.
        -- intros H. injection H as <- <-. split; [reflexivity|]. split; [reflexivity|]. constructor; [exact P|exact F].
        -- intros (-> & -> & _). reflexivity.
      * split; [discriminate|]. intros (-> & -> & F). inversion F as [|? ? _ F']; subst.
        pose proof (proj2 (IH st fs) (conj eq_refl (conj eq_refl F'))) as G. discriminate G.
Qed.

Lemma split_some v fs st' rest :
  H2Resp.split_status false (Some v) fs = Some (st', rest) <-> st' = Some v /\ rest = fs /\ Forall np fs.
Proof.
  destruct fs as [|[n w] fs]; cbn.
  - split; [intros H; injection H as <- <-; auto|intros (-> & -> & _); reflexivity].
  - destruct (H2Msg.is_pseudo n) eqn:P.
    + destruct (Bytes.bytes_eqb n H2Resp.status_name); (split; [discriminate|]);
        intros (_ & _ & F); inversion F as [|? ? Hp]; unfold np in Hp; cbn in Hp; congruence.
    + destruct (H2Resp.split_status true (Some v) fs) as [[st1 r1]|] eqn:E.
      * apply split_true in E. destruct E as (-> & -> & F). split.
        -- intros H. injection H as <- <-. split; [reflexivity|]. split; [reflexivity|]. constructor; [exact P|exact F].
        -- intros (-> & -> & _). reflexivity.
      * split; [discriminate|]. intros (-> & -> & F). inversion F as [|? ? _ F']; subst.
        assert (G : H2Resp.split_status true (Some v) fs = Some (Some v, fs)) by (apply split_true; auto). congruence.
Qed.

Theorem status_sec_iff fs s rest :
  H2Resp.split_status false None fs = Some (Some s, rest) <-> StatusSec fs s rest.
Proof.
  unfold StatusSec. destruct fs as [|[n w] fs]; cbn.
  - split; [discriminate|intros (H & _); discriminate].
  - destruct (H2Msg.is_pseudo n) eqn:P.
    + destruct (Bytes.bytes_eqb n H2Resp.status_name) eqn:B.
      * apply Bytes.bytes_eqb_eq in B. subst n. rewrite split_some. split.
        -- intros (Hs & -> & F). injection Hs as ->. auto.
        -- intros (Hf & F). injection Hf as -> ->. auto.
      * split; [discriminate|]. intros (Hf & _). injection Hf as -> _ _.
        unfold status_name in B. rewrite (proj2 (Bytes.bytes_eqb_eq _ _) eq_refl) in B. discriminate.
    + destruct (H2Resp.split_status true None fs) as [[st1 r1]|] eqn:E.
      * apply split_true in E. destruct E as (-> & _ & _). split; [discriminate|].
        intros (Hf & _). injection Hf as -> _ _. rewrite status_pseudo in P. discriminate.
      * split; [discriminate|]. intros (Hf & _). injection Hf as -> _ _. rewrite status_pseudo in P. discriminate.
Qed.

Theorem status_code_iff v c : H2Resp.status_code v = Some c <-> StatusVal v c.
Proof.
  unfold StatusVal, DigitB, dig. split.
  - destruct v as [|a [|b [|d [|? ?]]]]; cbn; try discriminate.
    destruct (H2Msg.is_digit a) eqn:A; [|discriminate]. destruct (H2Msg.is_digit b) eqn:B; [|discriminate].
    destruct (H2Msg.is_digit d) eqn:Dd; [|discriminate]. intros H. injection H as <-.
    exists a, b, d. repeat split; auto. lia.
  - intros (a & b & d & -> & A & B & Dd & ->). cbn. rewrite A, B, Dd. f_equal. lia.
Qed.

(** ** ES224: fields and trailers *)

Definition FieldOK (p : H2Msg.mprofile) (f : field) : Prop :=
  H2Msg.name_ok (H2Msg.mp_name p) (fst f) = true /\ H2Msg.value_ok (H2Msg.mp_value p) (snd f) = true /\
  H2Msg.field_allowed f = true.

Lemma field_checks_iff p fs : H2Msg.field_checks p fs = true <-> Forall (FieldOK p) fs.
Proof.
  unfold H2Msg.field_checks, FieldOK. rewrite forallb_forall, Forall_forall.
  split; intros H f Hf; specialize (H f Hf).
  - apply andb_true_iff in H as (H & C). apply andb_true_iff in H as (A & B). auto.
  - destruct H as (A & B & C). rewrite A, B, C. reflexivity.
Qed.

Lemma no_pseudo_iff (tr : list field) : existsb (fun f => H2Msg.is_pseudo (fst f)) tr = false <-> Forall np tr.
Proof.
  unfold np. induction tr as [|f tr IH]; cbn; [split; auto|].
  rewrite orb_false_iff, IH. split; [intros (A & B); constructor; auto|intros F; inversion F; auto].
Qed.

(** ** ES225: Content-Length *)

Definition DecVal (v : bytes) (n : nat) : Prop :=
  v <> [] /\ Forall DigitB v /\ n = fold_left (fun a b => a * 10 + dig b) v 0.

Lemma fold_dec v a : fold_left (fun acc b => match acc with
    | None => None | Some n => if H2Msg.is_digit b then Some (n * 10 + (bnat b - 48)) else None end) v (Some a) =
  if forallb H2Msg.is_digit v then Some (fold_left (fun a b => a * 10 + dig b) v a) else None.
Proof.
  revert a. induction v as [|b v IH]; intros a; cbn; [reflexivity|].
  destruct (H2Msg.is_digit b); cbn; [apply IH|].
  clear IH. induction v as [|c v IH]; cbn; auto.
Qed.

Theorem decimal_iff v n : H2Msg.decimal v = Some n <-> DecVal v n.
Proof.
  unfold H2Msg.decimal, DecVal, DigitB. destruct v as [|b v]; [split; [discriminate|intros (H & _); contradiction]|].
  rewrite fold_dec. destruct (forallb H2Msg.is_digit (b :: v)) eqn:F.
  - assert (F' : forall x, In x (b :: v) -> H2Msg.is_digit x = true) by (apply forallb_forall; exact F). split.
    + intros H. injection H as <-. split; [discriminate|]. split; [apply Forall_forall; exact F'|reflexivity].
    + intros (_ & _ & ->). reflexivity.
  - split; [discriminate|]. intros (_ & G & _). rewrite Forall_forall in G.
    assert (forallb H2Msg.is_digit (b :: v) = true) by (apply forallb_forall; exact G). congruence.
Qed.

Definition is_cl (f : field) : bool := Bytes.bytes_eqb (fst f) H2Msg.cl_name.

(** No Content-Length, or exactly one whose value is the body length. *)
Definition CLOK (fs : list field) (n : nat) : Prop :=
  filter is_cl fs = [] \/ exists v, filter is_cl fs = [(H2Msg.cl_name, v)] /\ DecVal v n.

Theorem cl_consistent_iff fs body : H2Msg.cl_consistent fs [body] = true <-> CLOK fs (length body).
Proof.
  unfold H2Msg.cl_consistent, CLOK. cbn [concat]. rewrite app_nil_r.
  assert (Eq : filter (fun f : bytes * bytes => Bytes.bytes_eqb (fst f) H2Msg.cl_name) fs = filter is_cl fs) by reflexivity.
  rewrite Eq. destruct (filter is_cl fs) as [|[n v] [|g rest]] eqn:E.
  - split; [auto|reflexivity].
  - assert (N : n = H2Msg.cl_name).
    { assert (In (n, v) (filter is_cl fs)) as I by (rewrite E; left; reflexivity).
      apply filter_In in I as (_ & I). unfold is_cl in I. apply Bytes.bytes_eqb_eq in I. exact I. }
    subst n. cbn [snd]. destruct (H2Msg.decimal v) as [m|] eqn:Dv.
    + apply decimal_iff in Dv. split.
      * intros H. apply Nat.eqb_eq in H. subst m. right. exists v. auto.
      * intros [H|(w & H & Dw)]; [discriminate|]. injection H as <-.
        destruct Dv as (_ & _ & ->). destruct Dw as (_ & _ & ->). apply Nat.eqb_refl.
    + split; [discriminate|]. intros [H|(w & H & Dw)]; [discriminate|]. injection H as <-.
      apply decimal_iff in Dw. congruence.
  - split; [discriminate|]. intros [H|(w & H & _)]; discriminate.
Qed.

(** ** ES226: the method context (RFC 9110 §6.4.1) *)

Definition Info (c : nat) : Prop := 100 <= c <= 199.
Definition NoContentStatus (c : nat) : Prop := Info c \/ c = 204 \/ c = 304.
Definition Succ (c : nat) : Prop := 200 <= c <= 299.
Definition NoContent (m : bytes) (c : nat) : Prop :=
  NoContentStatus c \/ m = H2Resp.head_method \/ (m = H2Resp.connect_m /\ Succ c).

Lemma informational_iff c : H2Resp.informational c = true <-> Info c.
Proof. unfold H2Resp.informational, Info. rewrite andb_true_iff, !Nat.leb_le. reflexivity. Qed.

Lemma no_content_status_iff c : H2Resp.no_content_status c = true <-> NoContentStatus c.
Proof.
  unfold H2Resp.no_content_status, NoContentStatus. rewrite !orb_true_iff, informational_iff, !Nat.eqb_eq. tauto.
Qed.

Lemma is_head_iff m : H2Resp.is_head m = true <-> m = H2Resp.head_method.
Proof. apply Bytes.bytes_eqb_eq. Qed.

Lemma no_content_iff m c : H2Resp.no_content m c = true <-> NoContent m c.
Proof.
  unfold H2Resp.no_content, NoContent, H2Resp.connect_tunnel, H2Resp.successful, Succ.
  rewrite !orb_true_iff, no_content_status_iff, is_head_iff, andb_true_iff, Bytes.bytes_eqb_eq, andb_true_iff, !Nat.leb_le.
  tauto.
Qed.

(** ** ES222: a valid response message, declaratively *)

(** An interim response: a [:status] section with an informational
    code other than 101 (RFC 9113 §8.6), and valid fields. *)
Definition InterimOK (p : H2Msg.mprofile) (fs : list field) : Prop :=
  exists s c rest, StatusSec fs s rest /\ StatusVal s c /\ Info c /\ c <> 101 /\ Forall (FieldOK p) rest.

Record RespValid (p : H2Msg.mprofile) (m : bytes) (x : xmsg) : Prop := {
  rv_interim : Forall (InterimOK p) (minfo x);
  rv_final : exists s c rest, StatusSec (mhead x) s rest /\ StatusVal s c /\ ~ Info c /\
    Forall (FieldOK p) rest /\
    (~ NoContent m c -> CLOK rest (length (mbody x))) /\
    ((NoContentStatus c \/ m = H2Resp.head_method) -> mbody x = []);
  rv_trailers : Forall np (mtrail x) /\ Forall (FieldOK p) (mtrail x) }.

(** ** The executable check *)

Definition interim_b (p : H2Msg.mprofile) (fs : list field) : bool :=
  match H2Resp.split_status false None fs with
  | Some (Some s, rest) =>
      match H2Resp.status_code s with
      | Some c => H2Resp.informational c && negb (Nat.eqb c 101) && H2Msg.field_checks p rest
      | None => false
      end
  | _ => false
  end.

Definition final_code (fs : list field) : option nat :=
  match H2Resp.split_status false None fs with
  | Some (Some s, _) => H2Resp.status_code s
  | _ => None
  end.

Definition resp_check (p : H2Msg.mprofile) (m : bytes) (x : xmsg) : bool :=
  forallb (interim_b p) (minfo x) &&
  match final_code (mhead x) with
  | Some c => negb (H2Resp.informational c) &&
      match H2Resp.accept_resp p m (mhead x) [mbody x] (mtrail x) with Some _ => true | None => false end
  | None => false
  end.

Lemma interim_b_iff p fs : interim_b p fs = true <-> InterimOK p fs.
Proof.
  unfold interim_b, InterimOK. split.
  - destruct (H2Resp.split_status false None fs) as [[[s|] rest]|] eqn:E; try discriminate.
    destruct (H2Resp.status_code s) as [c|] eqn:C; [|discriminate].
    intros H. apply andb_true_iff in H as (H & F). apply andb_true_iff in H as (I & N).
    exists s, c, rest. apply status_sec_iff in E. apply status_code_iff in C. apply informational_iff in I.
    apply field_checks_iff in F. apply negb_true_iff, Nat.eqb_neq in N. auto.
  - intros (s & c & rest & E & C & I & N & F). apply status_sec_iff in E. apply status_code_iff in C.
    rewrite E, C. apply informational_iff in I. apply field_checks_iff in F. rewrite I, F.
    apply Nat.eqb_neq in N. rewrite N. reflexivity.
Qed.

Lemma content_ok_iff m c body : H2Resp.resp_content_ok m c [body] = true <->
  ((NoContentStatus c \/ m = H2Resp.head_method) -> body = []).
Proof.
  unfold H2Resp.resp_content_ok. cbn [concat]. rewrite app_nil_r.
  destruct (H2Resp.no_content_status c || H2Resp.is_head m) eqn:E.
  - apply orb_true_iff in E. rewrite no_content_status_iff, is_head_iff in E.
    rewrite Nat.eqb_eq, length_zero_iff_nil. tauto.
  - apply orb_false_iff in E as (A & B). split; [intros _ [H|H]|reflexivity].
    + apply no_content_status_iff in H. congruence.
    + apply is_head_iff in H. congruence.
Qed.

Lemma cl_resp_iff m c rest body : H2Resp.cl_consistent_resp m c rest [body] = true <->
  (~ NoContent m c -> CLOK rest (length body)).
Proof.
  unfold H2Resp.cl_consistent_resp. destruct (H2Resp.no_content m c) eqn:E.
  - apply no_content_iff in E. tauto.
  - rewrite cl_consistent_iff. split; [tauto|]. intros H. apply H. intros N. apply no_content_iff in N. congruence.
Qed.

Theorem resp_check_iff p m x : resp_check p m x = true <-> RespValid p m x.
Proof.
  unfold resp_check, final_code, H2Resp.accept_resp, H2Resp.project_resp. split.
  - intros H. apply andb_true_iff in H as (I & H).
    destruct (H2Resp.split_status false None (mhead x)) as [[[s|] rest]|] eqn:E; try discriminate.
    destruct (H2Resp.status_code s) as [c|] eqn:C; [|discriminate].
    apply andb_true_iff in H as (Ni & H).
    destruct (existsb (fun f => H2Msg.is_pseudo (fst f)) (mtrail x)) eqn:T; [discriminate|].
    cbn [H2Resp.p_fields H2Resp.p_trailers] in H.
    destruct (H2Msg.field_checks p rest && H2Msg.field_checks p (mtrail x) &&
              H2Resp.cl_consistent_resp m c rest [mbody x] && H2Resp.resp_content_ok m c [mbody x]) eqn:G; [|discriminate].
    apply andb_true_iff in G as (G & Co). apply andb_true_iff in G as (G & Cl). apply andb_true_iff in G as (Fr & Ft).
    constructor.
    + apply Forall_forall. intros fs Hf. apply interim_b_iff. rewrite forallb_forall in I. exact (I fs Hf).
    + exists s, c, rest. apply status_sec_iff in E. apply status_code_iff in C.
      split; [exact E|]. split; [exact C|]. split; [intros Ic; apply informational_iff in Ic; rewrite Ic in Ni; discriminate|].
      split; [apply field_checks_iff; exact Fr|]. split; [apply cl_resp_iff; exact Cl|apply content_ok_iff; exact Co].
    + split; [apply no_pseudo_iff; exact T|apply field_checks_iff; exact Ft].
  - intros [I (s & c & rest & E & C & Ni & Fr & Cl & Co) (T & Ft)].
    apply andb_true_iff. split.
    + apply forallb_forall. intros fs Hf. apply interim_b_iff. rewrite Forall_forall in I. exact (I fs Hf).
    + apply status_sec_iff in E. apply status_code_iff in C. rewrite E, C.
      assert (Nb : H2Resp.informational c = false) by (destruct (H2Resp.informational c) eqn:Q; [apply informational_iff in Q; contradiction|reflexivity]).
      rewrite Nb. apply no_pseudo_iff in T. rewrite T. cbn [negb andb H2Resp.p_fields H2Resp.p_trailers].
      apply field_checks_iff in Fr, Ft. apply cl_resp_iff in Cl. apply content_ok_iff in Co. rewrite Fr, Ft, Cl, Co. reflexivity.
Qed.

(** ** ES227 (part): the response a message denotes *)

Record rmsg := mkRM { r_interim : list (nat * list field); r_status : nat; r_fields : list field;
  r_body : bytes; r_trailers : list field }.

Definition sec (fs : list field) : option (nat * list field) :=
  match H2Resp.split_status false None fs with
  | Some (Some s, rest) => match H2Resp.status_code s with Some c => Some (c, rest) | None => None end
  | _ => None
  end.

Fixpoint secs (l : list (list field)) : option (list (nat * list field)) :=
  match l with
  | [] => Some []
  | fs :: l' => match sec fs, secs l' with Some a, Some b => Some (a :: b) | _, _ => None end
  end.

Definition to_rmsg (x : xmsg) : option rmsg :=
  match secs (minfo x), sec (mhead x) with
  | Some ivs, Some (c, rest) => Some (mkRM ivs c rest (mbody x) (mtrail x))
  | _, _ => None
  end.

Lemma sec_of fs s c rest : StatusSec fs s rest -> StatusVal s c -> sec fs = Some (c, rest).
Proof. intros E C. unfold sec. apply status_sec_iff in E. apply status_code_iff in C. rewrite E, C. reflexivity. Qed.

(** Every valid message denotes a response; the projection keeps the
    regular fields in the order the decoder produced them, after the
    one [:status] (INV112, INV113). *)
Theorem valid_project p m x : RespValid p m x ->
  exists r s, to_rmsg x = Some r /\ mhead x = (status_name, s) :: r_fields r /\ StatusVal s (r_status r) /\
    ~ Info (r_status r) /\ Forall np (r_fields r) /\ r_body r = mbody x /\ r_trailers r = mtrail x /\
    Forall np (r_trailers r) /\ length (r_interim r) = length (minfo x) /\
    Forall (fun ic => Info (fst ic) /\ fst ic <> 101 /\ Forall np (snd ic)) (r_interim r).
Proof.
  intros [I (s & c & rest & E & C & Ni & Fr & _ & _) (T & _)].
  assert (S : exists ivs, secs (minfo x) = Some ivs /\ length ivs = length (minfo x) /\
            Forall (fun ic => Info (fst ic) /\ fst ic <> 101 /\ Forall np (snd ic)) ivs).
  { induction I as [|fs l (s1 & c1 & r1 & E1 & C1 & I1 & N1 & _) _ IH].
    - exists []. auto.
    - destruct IH as (ivs & Hs & Hl & Hf). exists ((c1, r1) :: ivs). cbn. rewrite (sec_of _ _ _ _ E1 C1), Hs.
      split; [reflexivity|]. split; [cbn; f_equal; exact Hl|]. constructor; [|exact Hf]. cbn. destruct E1 as (_ & F1). auto. }
  destruct S as (ivs & Hs & Hl & Hf).
  exists (mkRM ivs c rest (mbody x) (mtrail x)), s. unfold to_rmsg. rewrite Hs, (sec_of _ _ _ _ E C).
  destruct E as (E & F). cbn. repeat split; auto.
Qed.

(** INV113: in a valid message the head carries exactly one pseudo-
    header, [:status], in first position; the trailers carry none. *)
Theorem valid_pseudo p m x : RespValid p m x ->
  filter (fun f => H2Msg.is_pseudo (fst f)) (mhead x) = [hd (status_name, []) (mhead x)] /\
  fst (hd (status_name, []) (mhead x)) = status_name /\
  filter (fun f => H2Msg.is_pseudo (fst f)) (mtrail x) = [].
Proof.
  intros [_ (s & c & rest & (E & F) & _) (T & _)]. rewrite E. cbn. clear E. split; [|split; [reflexivity|]].
  - f_equal. induction F as [|f l Hf _ IH]; [reflexivity|]. cbn. unfold np in Hf. rewrite Hf. exact IH.
  - clear F. induction T as [|f l Hf _ IH]; [reflexivity|]. cbn. unfold np in Hf. rewrite Hf. exact IH.
Qed.

(** INV116: special responses carry no content. *)
Theorem valid_no_content p m x : RespValid p m x ->
  forall s c rest, StatusSec (mhead x) s rest -> StatusVal s c ->
  (NoContentStatus c \/ m = H2Resp.head_method) -> mbody x = [].
Proof.
  intros [_ (s & c & rest & E & C & _ & _ & _ & Co) _] s' c' rest' E' C' N.
  destruct E as (E & _), E' as (E' & _). rewrite E in E'. injection E' as <- <-.
  destruct C as (a & b & d & -> & _ & _ & _ & ->), C' as (a' & b' & d' & H & _ & _ & _ & ->).
  injection H as <- <- <-. exact (Co N).
Qed.
