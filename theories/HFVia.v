(** * HF-II-A, the Via field as its grammar has it (HF-F30, RFC 9110 §5.6.5, §7.6.3)

      Via = #( received-protocol RWS received-by [ RWS comment ] )

    RWS is any run of spaces and tabs, and a comment may hold commas,
    quotes and further comments: [via_elems] splits a list so, and
    [via_proto], [via_rcv], [via_comment] read a member.  [via_reads]:
    they find the parts of whatever the grammar allows. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFResource.
Import ListNotations.

(** ** Comments (§5.6.5)

      comment = "(" *( ctext / quoted-pair / comment ) ")" *)
Definition OPEN : byte := x28.
Definition CLOSE : byte := x29.
Definition BSL : byte := x5c.
Definition ctext : rule := RAlts [RChar HTAB; RChar SP; RRange x21 x27; RRange x2a x5b; RRange x5d x7e; obs_text].
Definition pair_char : rule := RAlts [RChar HTAB; RChar SP; VCHAR; obs_text].
Inductive Inner : bytes -> Prop :=
| In_nil : Inner []
| In_text b u : matches ctext [b] -> Inner u -> Inner (b :: u)
| In_pair b u : matches pair_char [b] -> Inner u -> Inner (BSL :: b :: u)
| In_nest v u : Inner v -> Inner u -> Inner (OPEN :: v ++ CLOSE :: u).
Definition Comment (c : bytes) : Prop := exists v, Inner v /\ c = OPEN :: v ++ [CLOSE].

(** ** Members *)
Definition received_protocol : rule := RSeq token (ROpt (RSeq (RChar x2f) token)).
Definition received_by : rule := RSeq token (ROpt (RSeq (RChar x3a) port)).
Inductive ViaMember (p b : bytes) : option bytes -> bytes -> Prop :=
| VM_plain w : matches received_protocol p -> matches RWS w -> matches received_by b -> ViaMember p b None (p ++ w ++ b)
| VM_comment w w2 c : matches received_protocol p -> matches RWS w -> matches received_by b -> matches RWS w2 -> Comment c ->
    ViaMember p b (Some c) (p ++ w ++ b ++ w2 ++ c).
(** One way to write it. *)
Definition via_text (p b : bytes) (c : option bytes) : bytes := p ++ SP :: b ++ match c with Some c => SP :: c | None => [] end.

(** ** Reading a member *)
Definition ink (b : byte) : bool := negb (is_sp_htab b).
Definition word (u : bytes) : bytes := fst (span ink u).
Definition after (u : bytes) : bytes := ltrim (snd (span ink u)).
Definition via_proto (e : bytes) : bytes := word e.
Definition via_rcv (e : bytes) : option bytes := match word (after e) with [] => None | b => Some b end.
Definition via_comment (e : bytes) : option bytes := match after (after e) with [] => None | c => Some c end.

Definition Blank (w : bytes) : Prop := Forall (fun b => is_sp_htab b = true) w.
Definition Starts (u : bytes) : Prop := match u with [] => True | b :: _ => ink b = true end.
Lemma rws_blank w : matches RWS w -> w <> [] /\ Blank w.
Proof.
  intros M. split; [intros ->; apply matchb_spec in M; discriminate M|]. apply (alpha_ok_sound is_sp_htab RWS); [vm_compute; reflexivity|exact M].
Qed.
Lemma ltrim_blank w u : Blank w -> Starts u -> ltrim (w ++ u) = u.
Proof.
  intros B S. induction B as [|b w H _ IH]; cbn [List.app ltrim]; [|rewrite H; exact IH]. destruct u as [|b u]; [reflexivity|]. cbn [ltrim]. cbn in S. unfold ink in S.
  apply negb_true_iff in S. rewrite S. reflexivity.
Qed.
Lemma span_word p t : Forall (fun b => ink b = true) p -> match t with [] => True | b :: _ => ink b = false end -> span ink (p ++ t) = (p, t).
Proof.
  intros F T. induction F as [|b p H _ IH]; cbn [List.app span].
  - destruct t as [|b t]; [reflexivity|]. cbn [span]. rewrite T. reflexivity.
  - rewrite H, IH. reflexivity.
Qed.
Lemma word_blank p w u : Forall (fun b => ink b = true) p -> w <> [] -> Blank w -> Starts u -> word (p ++ w ++ u) = p /\ after (p ++ w ++ u) = u.
Proof.
  intros P N B S. assert (E : span ink (p ++ w ++ u) = (p, w ++ u)).
  { apply span_word; [exact P|]. destruct B as [|b w H B]; [congruence|]. cbn. unfold ink. rewrite H. reflexivity. }
  unfold word, after. rewrite E. split; [reflexivity|]. apply ltrim_blank; assumption.
Qed.
Lemma word_end p : Forall (fun b => ink b = true) p -> word p = p /\ after p = [].
Proof. intros P. unfold word, after. pose proof (span_word p [] P I) as E. rewrite app_nil_r in E. rewrite E. auto. Qed.
Lemma ink_starts u r : u <> [] -> Forall (fun b => ink b = true) u -> Starts (u ++ r).
Proof. intros N F. destruct F; [congruence|assumption]. Qed.
Lemma proto_ink p : matches received_protocol p -> p <> [] /\ Forall (fun b => ink b = true) p.
Proof.
  intros M. split; [intros ->; apply matchb_spec in M; vm_compute in M; discriminate M|]. apply (alpha_ok_sound ink received_protocol); [vm_compute; reflexivity|exact M].
Qed.
Lemma by_ink b : matches received_by b -> b <> [] /\ Forall (fun b => ink b = true) b.
Proof.
  intros M. split; [intros ->; apply matchb_spec in M; vm_compute in M; discriminate M|]. apply (alpha_ok_sound ink received_by); [vm_compute; reflexivity|exact M].
Qed.
Lemma comment_starts c : Comment c -> c <> [] /\ Starts c.
Proof. intros (v & _ & ->). split; [discriminate|reflexivity]. Qed.

Theorem via_reads p b c e : ViaMember p b c e -> via_proto e = p /\ via_rcv e = Some b /\ via_comment e = c.
Proof.
  intros [w P W B|w w2 c' P W B W2 C]; destruct (proto_ink p P) as [NP IP]; destruct (by_ink b B) as [NB IB]; destruct (rws_blank w W) as [NW BW]; unfold via_proto, via_rcv, via_comment.
  - assert (S : Starts b) by (rewrite <- (app_nil_r b); apply ink_starts; assumption).
    destruct (word_blank p w b IP NW BW S) as [-> ->]. destruct (word_end b IB) as [-> ->]. destruct b; [congruence|auto].
  - destruct (rws_blank w2 W2) as [NW2 BW2]. destruct (comment_starts c' C) as [NC SC].
    destruct (word_blank p w (b ++ w2 ++ c') IP NW BW (ink_starts b _ NB IB)) as [-> ->]. destruct (word_blank b w2 c' IB NW2 BW2 SC) as [-> ->].
    destruct b; [congruence|]. destruct c'; [congruence|auto].
Qed.
(** All spellings of a member say the same as the one with single spaces. *)
Theorem via_text_member p b c : matches received_protocol p -> matches received_by b -> match c with Some c => Comment c | None => True end -> ViaMember p b c (via_text p b c).
Proof.
  intros P B C. assert (W : matches RWS [SP]) by (apply matchb_spec; reflexivity). unfold via_text. destruct c as [c|].
  - change (p ++ SP :: b ++ SP :: c) with (p ++ [SP] ++ b ++ [SP] ++ c). constructor; assumption.
  - rewrite app_nil_r. change (p ++ SP :: b) with (p ++ [SP] ++ b). constructor; assumption.
Qed.
Theorem via_same_reading p b c e : ViaMember p b c e -> via_proto e = via_proto (via_text p b c) /\ via_rcv e = via_rcv (via_text p b c) /\ via_comment e = via_comment (via_text p b c).
Proof.
  intros M. destruct (via_reads _ _ _ _ M) as (-> & -> & ->). assert (T : ViaMember p b c (via_text p b c)) by (destruct M; apply via_text_member; auto).
  destruct (via_reads _ _ _ _ T) as (-> & -> & ->). auto.
Qed.

(** ** Splitting the list

    A comma inside a comment does not end a member. *)
Fixpoint vsplit (d : nat) (e : bool) (u : bytes) : list bytes :=
  match u with
  | [] => [[]]
  | b :: r =>
      match d with
      | 0 => if byte_eqb b COMMA then [] :: vsplit 0 false r else cons_hd b (vsplit (if byte_eqb b OPEN then 1 else 0) false r)
      | S d' => cons_hd b (if e then vsplit d false r else if byte_eqb b BSL then vsplit d true r else if byte_eqb b OPEN then vsplit (S d) false r
                           else if byte_eqb b CLOSE then vsplit d' false r else vsplit d false r)
      end
  end.
Definition via_elems (vals : list bytes) : list bytes := filter (fun u => negb (is_nil u)) (map trim (flat_map (vsplit 0 false) vals)).
Lemma via_elems_app a b : via_elems (a ++ b) = via_elems a ++ via_elems b.
Proof. unfold via_elems. rewrite flat_map_app, map_app, filter_app. reflexivity. Qed.

Definition onto (v : bytes) (l : list bytes) : list bytes := fold_right cons_hd l v.
Lemma onto_app a b l : onto (a ++ b) l = onto a (onto b l).
Proof. unfold onto. apply fold_right_app. Qed.
Lemma onto_cons v t l : onto v (t :: l) = (v ++ t) :: l.
Proof. induction v as [|b v IH]; [reflexivity|]. cbn [onto fold_right]. fold (onto v (t :: l)). rewrite IH. reflexivity. Qed.
Lemma ctext_plain b : matches ctext [b] -> byte_eqb b BSL = false /\ byte_eqb b OPEN = false /\ byte_eqb b CLOSE = false.
Proof. intros M. apply matchb_spec in M. destruct b; vm_compute in M; try discriminate M; auto. Qed.
Lemma inner_split v : Inner v -> forall d u, vsplit (S d) false (v ++ u) = onto v (vsplit (S d) false u).
Proof.
  induction 1 as [|b v M _ IH|b v M _ IH|v w _ IH1 _ IH2]; intros d u; [reflexivity|..].
  - destruct (ctext_plain b M) as (A & B & C). cbn [List.app vsplit]. rewrite A, B, C, IH. reflexivity.
  - cbn [List.app vsplit]. change (byte_eqb BSL BSL) with true. cbv iota. rewrite IH. reflexivity.
  - rewrite <- !app_comm_cons, <- app_assoc. cbn [vsplit]. change (byte_eqb OPEN BSL) with false. change (byte_eqb OPEN OPEN) with true. cbv iota. rewrite IH1.
    change ((CLOSE :: w) ++ u) with (CLOSE :: w ++ u). cbn [vsplit]. change (byte_eqb CLOSE BSL) with false. change (byte_eqb CLOSE OPEN) with false. change (byte_eqb CLOSE CLOSE) with true. cbv iota.
    rewrite IH2. cbn [onto fold_right]. fold (onto (v ++ CLOSE :: w) (vsplit (S d) false u)). rewrite onto_app. reflexivity.
Qed.
Lemma comment_split c u : Comment c -> vsplit 0 false (c ++ u) = onto c (vsplit 0 false u).
Proof.
  intros (v & V & ->). rewrite <- app_comm_cons, <- app_assoc. cbn [vsplit]. change (byte_eqb OPEN COMMA) with false. change (byte_eqb OPEN OPEN) with true. cbv iota.
  rewrite (inner_split v V). cbn [List.app vsplit]. change (byte_eqb CLOSE BSL) with false. change (byte_eqb CLOSE OPEN) with false. change (byte_eqb CLOSE CLOSE) with true. cbv iota.
  cbn [onto fold_right]. fold (onto (v ++ [CLOSE]) (vsplit 0 false u)). rewrite onto_app. reflexivity.
Qed.
Definition plain (b : byte) : bool := negb (byte_eqb b COMMA) && negb (byte_eqb b OPEN).
Lemma plain_split p u : Forall (fun b => plain b = true) p -> vsplit 0 false (p ++ u) = onto p (vsplit 0 false u).
Proof.
  induction 1 as [|b p H _ IH]; [reflexivity|]. cbn [List.app vsplit]. apply andb_true_iff in H as [A B]. apply negb_true_iff in A, B. rewrite A, B, IH. reflexivity.
Qed.
Lemma member_split p b c e u : ViaMember p b c e -> vsplit 0 false (e ++ u) = onto e (vsplit 0 false u).
Proof.
  assert (PP : forall p, matches received_protocol p -> Forall (fun b => plain b = true) p) by (intros q; apply alpha_ok_sound; vm_compute; reflexivity).
  assert (PB : forall p, matches received_by p -> Forall (fun b => plain b = true) p) by (intros q; apply alpha_ok_sound; vm_compute; reflexivity).
  assert (PW : forall p, matches RWS p -> Forall (fun b => plain b = true) p) by (intros q; apply alpha_ok_sound; vm_compute; reflexivity).
  intros [w P W B|w w2 c' P W B W2 C].
  - apply plain_split. apply Forall_app. split; [auto|]. apply Forall_app. auto.
  - replace ((p ++ w ++ b ++ w2 ++ c') ++ u) with ((p ++ w ++ b ++ w2) ++ c' ++ u) by (rewrite <- !app_assoc; reflexivity).
    rewrite plain_split, comment_split by (assumption || (repeat (apply Forall_app; split); auto)).
    replace (p ++ w ++ b ++ w2 ++ c') with ((p ++ w ++ b ++ w2) ++ c') by (rewrite <- !app_assoc; reflexivity). rewrite !onto_app. reflexivity.
Qed.

Lemma member_ends p b c e : ViaMember p b c e -> exists x u y v, e = x :: u /\ is_sp_htab x = false /\ e = v ++ [y] /\ is_sp_htab y = false.
Proof.
  intros M. assert (K : forall q, Forall (fun b => ink b = true) q -> q <> [] -> (exists x u, q = x :: u /\ is_sp_htab x = false) /\ exists v y, q = v ++ [y] /\ is_sp_htab y = false).
  { intros q F N. split; [destruct F as [|x u H F]; [congruence|]; exists x, u; split; [reflexivity|apply negb_true_iff; exact H]|].
    destruct (exists_last N) as (v & y & ->). apply Forall_app in F as [_ F]. inversion F; subst. exists v, y. split; [reflexivity|apply negb_true_iff; assumption]. }
  destruct M as [w P W B|w w2 c' P W B W2 C]; destruct (proto_ink p P) as [NP IP]; destruct (by_ink b B) as [NB IB]; destruct (K p IP NP) as [(x & u & -> & X) _].
  - destruct (K b IB NB) as [_ (v & y & -> & Y)]. exists x, (u ++ w ++ v ++ [y]), y, ((x :: u) ++ w ++ v). rewrite <- !app_assoc. auto.
  - destruct C as (i & _ & ->). exists x, (u ++ w ++ b ++ w2 ++ OPEN :: i ++ [CLOSE]), CLOSE, ((x :: u) ++ w ++ b ++ w2 ++ OPEN :: i). split; [reflexivity|]. split; [exact X|].
    split; [rewrite <- !app_assoc; reflexivity|reflexivity].
Qed.
Lemma trim_member e w1 w2 x u y v : e = x :: u -> is_sp_htab x = false -> e = v ++ [y] -> is_sp_htab y = false -> Blank w1 -> Blank w2 -> trim (w1 ++ e ++ w2) = e.
Proof.
  intros E1 X E2 Y B1 B2. unfold trim. rewrite ltrim_blank by (assumption || (rewrite E1; cbn; unfold ink; rewrite X; reflexivity)). unfold rtrim. rewrite rev_app_distr, ltrim_blank.
  - apply rev_involutive.
  - unfold Blank in *. apply Forall_rev. exact B2.
  - rewrite E2, rev_app_distr. cbn. unfold ink. rewrite Y. reflexivity.
Qed.
(** A member with what may surround it in a list, §5.6.1. *)
Theorem via_elems_member p b c e w1 w2 r : ViaMember p b c e -> Blank w1 -> Blank w2 -> via_elems ((w1 ++ e ++ w2 ++ COMMA :: r) :: []) = e :: via_elems [r].
Proof.
  intros M B1 B2. assert (PL : forall w, Blank w -> Forall (fun b => plain b = true) w).
  { intros w B. eapply Forall_impl; [|exact B]. intros x H. destruct x; vm_compute in H; try discriminate H; reflexivity. }
  unfold via_elems. cbn [flat_map]. rewrite !app_nil_r. rewrite (plain_split w1) by auto. rewrite (member_split _ _ _ _ _ M), (plain_split w2) by auto.
  cbn [vsplit]. change (byte_eqb COMMA COMMA) with true. cbv iota. rewrite !onto_cons, app_nil_r. cbn [map filter].
  destruct (member_ends _ _ _ _ M) as (x & u & y & v & E1 & X & E2 & Y). rewrite (trim_member e w1 w2 x u y v) by assumption. rewrite E1 at 1. reflexivity.
Qed.
Theorem via_elems_last p b c e w1 w2 : ViaMember p b c e -> Blank w1 -> Blank w2 -> via_elems [w1 ++ e ++ w2] = [e].
Proof.
  intros M B1 B2. assert (PL : forall w, Blank w -> Forall (fun b => plain b = true) w).
  { intros w B. eapply Forall_impl; [|exact B]. intros x H. destruct x; vm_compute in H; try discriminate H; reflexivity. }
  unfold via_elems. cbn [flat_map]. rewrite app_nil_r, (plain_split w1) by auto. rewrite (member_split _ _ _ _ _ M). rewrite <- (app_nil_r w2) at 1. rewrite (plain_split w2) by auto.
  cbn [vsplit]. rewrite !onto_cons, app_nil_r. cbn [map filter].
  destruct (member_ends _ _ _ _ M) as (x & u & y & v & E1 & X & E2 & Y). rewrite (trim_member e w1 w2 x u y v) by assumption. rewrite E1 at 1. reflexivity.
Qed.
Corollary via_elems_one p b c e : ViaMember p b c e -> via_elems [e] = [e].
Proof. intros M. pose proof (via_elems_last p b c e [] [] M (Forall_nil _) (Forall_nil _)) as H. cbn [List.app] in H. rewrite app_nil_r in H. exact H. Qed.

(** Without comments and quotes it is the general splitting of lists. *)
Theorem vsplit_split_list u : Forall (fun b => byte_eqb b OPEN = false /\ byte_eqb b x22 = false) u -> vsplit 0 false u = split_list u.
Proof.
  unfold split_list. induction 1 as [|b u [A B] _ IH]; [reflexivity|]. cbn [vsplit split_list_aux]. rewrite A, B, IH. reflexivity.
Qed.

(** The example of §7.6.3, spaced otherwise; and a comma in a comment,
    which the general splitting would take for the end of a member. *)
From Stdlib Require String.
Import String.StringSyntax.
Example via_example : via_elems [B "1.0 fred, 1.1	p.example.net   (a, (b) c)"] = [B "1.0 fred"; B "1.1	p.example.net   (a, (b) c)"] /\
  via_rcv (B "1.1	p.example.net   (a, (b) c)") = Some (B "p.example.net") /\ via_comment (B "1.1	p.example.net   (a, (b) c)") = Some (B "(a, (b) c)") /\
  length (list_elems [B "1.0 fred, 1.1	p.example.net   (a, (b) c)"]) = 3.
Proof. repeat split; vm_compute; reflexivity. Qed.
