(** * SD-TR: one representation behind a HEAD response (TR40, TR41)

    A gateway that answers HEAD may serve the representation of the
    response it relays, or one that it made itself, recoded for example.
    The coding (Content-Encoding) and the length (Content-Length) then have
    to be those of one and the same representation ([Describes]); which
    one it is, is what the gateway did ([op]), and is not to be guessed
    from what it wrote.

    HCC-X checks the two fields apart: [UConvR.fwd1r] keeps the coding
    ([fwd1r_code]), [UConvR3.cl_judge] compares the length with a length
    that the gateway computed ([Checks]).

    - [get_joint]: for a response with content nothing is missing.  The
      content is there on both sides, and settles coding and length
      together.
    - [checks_exact]: for HEAD nothing is missing where a representation is
      relayed, or made in the coding of the relayed one with its length
      written.
    - [same_log]: otherwise there is.  A gateway that computes the length
      of a representation in another coding and leaves the coding as it
      was passes.  So does one that made it in the coding it says, with
      the same length, the same fields and the same log; and that one is
      right.  So the log of lengths does not decide it ([length_no_judge]).
    - [old_length]: another matter, with the coding right.  The length of
      the relayed response passes, whatever was made.  Here nothing is
      missing from the log: it has the length of what was made, and the
      check does not hold the kept length against it.  With that the
      check is exact ([kept_length]).
    - [recoded_refused]: a gateway that writes the new coding and the new
      length is refused, as the coding is to be kept.
    - [joint_exact]: a log that gives coding and length of what was made
      decides [Describes], and no more is needed.
    - [rep_lossless], [rep_lossy]: the same by [TRJoin]: checks of coding
      and length are enough if both look at what was done, and are not if
      neither does.

    No execution of [RTSys] or REF makes a representation: these are
    outcomes that the rules let pass, not executions that were found. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec XOne XOneView XTwo TRJoin.
From FvHttp Require RHop4 HFField SNField H1Ser RField5 UConvR UConvR3 UObsC HFProxy.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Local Definition B (s : String.string) : bytes := String.list_byte_of_string s.
Local Abbreviation len := List.length.

Definition ce_name : bytes := B "content-encoding".
Definition coding (fs : list field) : list bytes := list_elems (field_values ce_name fs).
Definition lens (fs : list field) : list bytes := field_values UObsC.cl_name fs.
Record rep := Rep { r_coding : list bytes; r_data : bytes }.
Inductive op := Relay_ | Made (r : rep).
(** [up]: the fields read upstream, [out]: the fields written. *)
Definition Describes (up : list field) (o : op) (out : list field) : Prop :=
  match o with
  | Relay_ => coding out = coding up /\ (lens out = lens up \/ lens out = [])
  | Made r => coding out = r_coding r /\ (lens out = [H1Ser.dec (len (r_data r))] \/ lens out = []) end.

(** ** HCC-X's checks *)
Definition log_len (o : op) : option nat := match o with Relay_ => None | Made r => Some (len (r_data r)) end.
Definition Checks (x : UConvR3.clctx) (up out : list field) (ev : option nat) (c : bytes) : Prop :=
  coding out = coding up /\ UConvR3.cl_judge x (UConvR3.ClEv ev) (lens up) (lens out) c = UConvR3.COK.
Theorem fwd1r_code a b f g : UConvR.fwd1r a b -> vf a = Some f -> vf b = Some g -> SNField.memb ce_name (RField5.opts_of f) = false -> coding g = coding f.
Proof.
  intros (_ & _ & _ & H & _) Ea Eb N. rewrite Ea, Eb in H. specialize (H _ _ eq_refl eq_refl ce_name). cbv beta in H. unfold UConvR.e2e_r in H. rewrite N in H.
  assert (K : SNField.FKeep ce_name f g) by (apply H; vm_compute; reflexivity). unfold SNField.FKeep in K. replace (SNField.memb ce_name HFField.std_lists) with true in K by (vm_compute; reflexivity). exact (proj1 K).
Qed.

(** ** With content *)
Theorem get_joint x ev up out c : UConvR3.bodiless_meaning x = false -> UConvR3.forbidden x = false -> lens up = [] \/ lens up = [H1Ser.dec (len c)] ->
  (Checks x up out ev c <-> Describes up (Made (Rep (coding up) c)) out).
Proof.
  intros Nb Nf Wu. unfold Checks, Describes. cbn [r_coding r_data]. split; intros [E J]; (split; [exact E|]).
  - unfold UConvR3.cl_judge in J. destruct (UConvR3.list_eqb _ _) eqn:Q; [apply UConvR3.list_eqb_true in Q; rewrite Q; tauto|]. rewrite Nf, Nb in J. destruct (lens out) as [|v [|w l]]; [now right| |discriminate J].
    destruct (bytes_eqb v _) eqn:Bq; [|discriminate J]. apply bytes_eqb_eq in Bq. subst v. now left.
  - destruct J as [J|J]; rewrite J; [|apply UConvR3.cl_ok_removed]. unfold UConvR3.cl_judge. destruct (UConvR3.list_eqb _ _); [reflexivity|]. rewrite Nf, Nb. now rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
Qed.

(** ** HEAD *)
Local Abbreviation hd200 := UConvR3.head200.
Theorem relay_exact up out : Checks hd200 up out None [] <-> Describes up Relay_ out.
Proof.
  unfold Checks, Describes. split; intros [E J]; (split; [exact E|]).
  - unfold UConvR3.cl_judge in J. destruct (UConvR3.list_eqb _ _) eqn:Q; [apply UConvR3.list_eqb_true in Q; now left|]. cbn in J. destruct (lens out) as [|v [|w l]]; [now right|discriminate J|discriminate J].
  - destruct J as [->| ->]; [apply UConvR3.cl_ok_kept|apply UConvR3.cl_ok_removed].
Qed.
Theorem made_checks up out n : Checks hd200 up out (Some n) [] <-> coding out = coding up /\ (lens out = lens up \/ lens out = [H1Ser.dec n] \/ lens out = []).
Proof.
  unfold Checks. split; intros [E J]; (split; [exact E|]).
  - unfold UConvR3.cl_judge in J. destruct (UConvR3.list_eqb _ _) eqn:Q; [apply UConvR3.list_eqb_true in Q; now left|]. cbn in J. destruct (lens out) as [|v [|w l]]; [auto| |discriminate J].
    destruct (bytes_eqb v _) eqn:Bq; [|discriminate J]. apply bytes_eqb_eq in Bq. subst v. auto.
  - destruct J as [->|[->| ->]]; [apply UConvR3.cl_ok_kept| |apply UConvR3.cl_ok_removed]. unfold UConvR3.cl_judge. destruct (UConvR3.list_eqb _ _); [reflexivity|]. cbn. now rewrite (proj2 (bytes_eqb_eq _ _) eq_refl).
Qed.
(** What the checks leave open: the coding of what was made, and whether
    the length is still the relayed one. *)
Theorem checks_exact up out r : r_coding r = coding up -> lens out <> lens up \/ lens up = [H1Ser.dec (len (r_data r))] \/ lens up = [] ->
  (Checks hd200 up out (log_len (Made r)) [] <-> Describes up (Made r) out).
Proof. intros C L. cbn [log_len]. rewrite made_checks. unfold Describes. rewrite C. intuition congruence. Qed.

(** The relayed response is of 5 octets, coded with gzip. *)
Definition f_ce (v : bytes) : field := (B "Content-Encoding", v).
Definition f_cl (n : nat) : field := (H1Ser.s_Content_Length, H1Ser.dec n).
Definition up5 : list field := [f_ce (B "gzip"); f_cl 5].
Definition out3 : list field := [f_ce (B "gzip"); f_cl 3].
Definition recoded3 : list field := [f_ce (B "br"); f_cl 3].
Definition in_gzip := Rep [B "gzip"] (B "abc").
Definition in_br := Rep [B "br"] (B "xyz").
Theorem same_log : UConvR.fwd1r (fnview up5 [] []) (fnview out3 [] []) /\ log_len (Made in_gzip) = log_len (Made in_br) /\
  Checks hd200 up5 out3 (log_len (Made in_br)) [] /\ Describes up5 (Made in_gzip) out3 /\ ~ Describes up5 (Made in_br) out3.
Proof.
  split; [|split; [reflexivity|split; [split; vm_compute; reflexivity|split; [split; [vm_compute; reflexivity|left; vm_compute; reflexivity]|intros [E _]; vm_compute in E; discriminate E]]]].
  split; [reflexivity|]. repeat split; intros x y Ex Ey; cbn in Ex, Ey; try congruence; injection Ex as <-; injection Ey as <-; [|now left].
  intros n E. apply SNField.fkeep_eq. unfold up5, out3, field_values. cbn [filter].
  change (fst (f_cl 5)) with H1Ser.s_Content_Length. change (fst (f_cl 3)) with H1Ser.s_Content_Length. destruct (bytes_eqb (lower H1Ser.s_Content_Length) n) eqn:Q; [|reflexivity].
  apply bytes_eqb_eq in Q. subst n. vm_compute in E. discriminate E.
Qed.
Theorem length_no_judge : ~ exists J : list field -> list field -> option nat -> Prop, forall up o out, J up out (log_len o) <-> Describes up o out.
Proof. intros (J & H). destruct same_log as (_ & E & _ & D & N). apply N, H. rewrite <- E. now apply H. Qed.
Theorem old_length : Checks hd200 up5 up5 (log_len (Made in_gzip)) [] /\ ~ Describes up5 (Made in_gzip) up5.
Proof. split; [split; vm_compute; reflexivity|]. intros [_ [E|E]]; vm_compute in E; discriminate E. Qed.
Theorem kept_length up out r : r_coding r = coding up ->
  (Describes up (Made r) out <-> Checks hd200 up out (log_len (Made r)) [] /\ (lens out = lens up -> lens up = [] \/ lens up = [H1Ser.dec (len (r_data r))])).
Proof.
  intros C. cbn [log_len]. rewrite made_checks. unfold Describes. rewrite C. split.
  - intros [E L]. split; [tauto|]. intros K. rewrite <- K. tauto.
  - intros [[E L] K]. split; [exact E|]. destruct L as [L|L]; [|tauto]. rewrite L. destruct (K L); tauto.
Qed.
Theorem recoded_refused : Describes up5 (Made in_br) recoded3 /\ (forall ev, ~ Checks hd200 up5 recoded3 ev []) /\ ~ UConvR.fwd1r (fnview up5 [] []) (fnview recoded3 [] []).
Proof.
  split; [split; [vm_compute; reflexivity|left; vm_compute; reflexivity]|]. assert (N : coding recoded3 <> coding up5) by (vm_compute; discriminate). split; [intros ev [E _]; exact (N E)|].
  intros F. apply N. exact (fwd1r_code _ _ _ _ F eq_refl eq_refl eq_refl).
Qed.

(** ** One log for both fields *)
Definition log_both (o : op) : option (list bytes * nat) := match o with Relay_ => None | Made r => Some (r_coding r, len (r_data r)) end.
Definition Joint (up out : list field) (ev : option (list bytes * nat)) : Prop :=
  match ev with
  | None => coding out = coding up /\ (lens out = lens up \/ lens out = [])
  | Some (e, n) => coding out = e /\ (lens out = [H1Ser.dec n] \/ lens out = []) end.
Theorem joint_exact up o out : Joint up out (log_both o) <-> Describes up o out.
Proof. now destruct o. Qed.
(** It asks more than the checks only of a gateway that made something, and
    lets the new coding pass. *)
Theorem joint_checks up o out : Joint up out (log_both o) -> coding out = coding up -> Checks hd200 up out (log_len o) [].
Proof. destruct o as [|r]; cbn [log_both log_len Joint]; intros [E L] C; [now apply relay_exact|]. apply made_checks. tauto. Qed.

(** ** By TRJoin *)
Inductive part := POp | PCode | PLen.
Inductive val := VOp (o : op) | VList (l : list bytes).
Definition fine_code (up : list field) (o l : val) : Prop := match o, l with VOp Relay_, VList l => l = coding up | VOp (Made r), VList l => l = r_coding r | _, _ => False end.
Definition fine_len (up : list field) (o l : val) : Prop := match o, l with VOp Relay_, VList l => l = lens up \/ l = [] | VOp (Made r), VList l => l = [H1Ser.dec (len (r_data r))] \/ l = [] | _, _ => False end.
Definition RepR up (y : part -> val) : Prop := fine_code up (y POp) (y PCode) /\ fine_len up (y POp) (y PLen).
Definition written (o : op) (out : list field) (p : part) : val := match p with POp => VOp o | PCode => VList (coding out) | PLen => VList (lens out) end.
Theorem rep_is up o out : RepR up (written o out) <-> Describes up o out.
Proof. destruct o; reflexivity. Qed.
(** Each check sees what was done. *)
Definition WithOp (g : part -> Prop) : Prop := (forall p, g p <-> p <> PLen) \/ (forall p, g p <-> p <> PCode).
Theorem rep_lossless up : Lossless WithOp (RepR up).
Proof.
  intros y. split; [|apply join_more]. intros J. split.
  - destruct (J (fun p => p <> PLen)) as (r & [H _] & E); [left; reflexivity|]. rewrite (E POp), (E PCode) by discriminate. exact H.
  - destruct (J (fun p => p <> PCode)) as (r & [_ H] & E); [right; reflexivity|]. rewrite (E POp), (E PLen) by discriminate. exact H.
Qed.
(** Neither does: coding by itself, length by itself. *)
Theorem rep_lossy : let y := written (Made in_br) out3 in Join Each (RepR up5) y /\ ~ RepR up5 y.
Proof.
  cbn zeta. split; [|rewrite rep_is; exact (proj2 (proj2 (proj2 (proj2 same_log))))]. intros g ([| |] & Gi).
  - exists (written (Made in_br) recoded3). split; [apply rep_is; exact (proj1 recoded_refused)|]. intros p H. apply Gi in H. now subst p.
  - exists (written (Made in_gzip) out3). split; [apply rep_is; exact (proj1 (proj2 (proj2 (proj2 same_log))))|]. intros p H. apply Gi in H. now subst p.
  - exists (written (Made in_gzip) out3). split; [apply rep_is; exact (proj1 (proj2 (proj2 (proj2 same_log))))|]. intros p H. apply Gi in H. now subst p.
Qed.
