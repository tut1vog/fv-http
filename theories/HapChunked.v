(** * HAProxy 3.5.0 chunked parser: a model and its refinement.

    The model transcribes, from haproxy v3.5.0 (commit cf7df90c):
    - [h1_parse_chunk_size] and [h1_parse_chunk_ext]
      (include/haproxy/h1.h): 1*HEXDIG, at most 13 significant hex digits
      ([chunk & 0xF0000000000000] rejects 2^52 and above), then the strictly
      checked extensions up to CR, then LF;
    - the data and its CRLF ([h1_parse_chunk], [h1_skip_chunk_crlf] and the
      fast path [h1_parse_full_contig_chunks] in src/h1_htx.c, which apply
      the same checks to contiguous input);
    - the trailers ([h1_parse_msg_tlrs]): the field machine of
      [h1_headers_to_hdr_list] in the trailer state ([HapHeaders] with
      [tlr = true]) and then [http_trailers_to_htx], which rejects the names
      that affect framing or routing.

    The model sees the whole input at once; [CMore] means "more bytes
    needed".  Buffer sizes and the HTX room checks are not modelled: they
    only make HAProxy wait or reject.

    Main results:
    - [ext_refines]: the extension scanner accepts exactly [chunk_ext].
    - [hap_chunked_refines]: the parser accepts exactly [HapChunked], which
      is [Spec.Chunked hap_profile] with the size limit and the trailer
      filter ([hap_chunked_spec], [spec_hap_chunked]).  There is no
      deviation in HAProxy's chunked parser: only restrictions. *)

From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation HapReqLine HapHeaders.
Import ListNotations.

(** ** ABNF toolkit *)

Lemma seq_iff a c w : matches (RSeq a c) w <-> exists u v, w = u ++ v /\ matches a u /\ matches c v.
Proof.
  split; [intros H; inversion H; subst; eauto|intros (u & v & -> & H1 & H2); constructor; auto].
Qed.

Lemma alt_iff a c w : matches (RAlt a c) w <-> matches a w \/ matches c w.
Proof.
  split; [intros H; inversion H; subst; auto|intros [H|H]; [apply MAltL|apply MAltR]; auto].
Qed.

Lemma assoc_iff a b c w : matches (RSeq (RSeq a b) c) w <-> matches (RSeq a (RSeq b c)) w.
Proof.
  rewrite !seq_iff. split.
  - intros (u & v & -> & H1 & H2). apply seq_iff in H1 as (u1 & u2 & -> & H3 & H4).
    exists u1, (u2 ++ v). split; [rewrite app_assoc; reflexivity|split; [exact H3|apply seq_iff; eauto]].
  - intros (u & v & -> & H1 & H2). apply seq_iff in H2 as (u1 & u2 & -> & H3 & H4).
    exists (u ++ u1), u2. split; [rewrite app_assoc; reflexivity|split; [apply seq_iff; eauto|exact H4]].
Qed.

Lemma seq_congr a c d w : (forall v, matches c v <-> matches d v) ->
  (matches (RSeq a c) w <-> matches (RSeq a d) w).
Proof.
  intros H. rewrite !seq_iff. split; intros (u & v & -> & H1 & H2); exists u, v; repeat split; auto; apply H; auto.
Qed.

Lemma altseq_iff a b c w : matches (RSeq (RAlt a b) c) w <-> matches (RSeq a c) w \/ matches (RSeq b c) w.
Proof.
  rewrite !seq_iff. split.
  - intros (u & v & -> & H1 & H2). apply alt_iff in H1 as [H1|H1]; [left|right]; eauto.
  - intros [(u & v & -> & H1 & H2)|(u & v & -> & H1 & H2)]; exists u, v; (split; [reflexivity|split; [apply alt_iff|exact H2]]); auto.
Qed.

Lemma opt_iff a c w : matches (RSeq (ROpt a) c) w <-> matches (RSeq a c) w \/ matches c w.
Proof.
  unfold ROpt. rewrite altseq_iff. rewrite (seq_iff REps). split.
  - intros [H|(u & v & -> & H1 & H2)]; [left; exact H|right]. inversion H1; subst. exact H2.
  - intros [H|H]; [left; exact H|right]. exists [], w. split; [reflexivity|split; [constructor|exact H]].
Qed.

Lemma cls_cons c r b w : charclass c = true ->
  (matches (RSeq c r) (b :: w) <-> matchb c [b] = true /\ matches r w).
Proof.
  intros Hc. rewrite seq_iff. split.
  - intros (u & v & E & H1 & H2). destruct (charclass_single _ _ Hc H1) as [b' ->].
    injection E as -> ->. split; [apply matchb_spec; exact H1|exact H2].
  - intros [H1 H2]. exists [b], w. split; [reflexivity|split; [apply matchb_spec; exact H1|exact H2]].
Qed.

Lemma cls_nil c r : charclass c = true -> ~ matches (RSeq c r) [].
Proof.
  intros Hc H. apply seq_iff in H as (u & v & E & H1 & _). destruct (charclass_single _ _ Hc H1) as [b ->].
  discriminate.
Qed.

Lemma star_iff a w : matches (RStar a) w <-> w = [] \/ exists u v, u <> [] /\ w = u ++ v /\ matches a u /\ matches (RStar a) v.
Proof.
  split.
  - intros H. apply star_ne_of in H. destruct H as [|u v Hu Ha Hv]; [left; reflexivity|right].
    exists u, v. repeat split; auto. clear Hu Ha. induction Hv; [constructor|constructor; auto].
  - intros [->|(u & v & _ & -> & H1 & H2)]; constructor; auto.
Qed.

Lemma starseq_nil a r : matches (RSeq (RStar a) r) [] <-> matches r [].
Proof.
  rewrite seq_iff. split.
  - intros (u & v & E & _ & H). destruct u, v; try discriminate. exact H.
  - intros H. exists [], []. split; [reflexivity|split; [constructor|exact H]].
Qed.

Lemma starseq_cons a r b w :
  matches (RSeq (RStar a) r) (b :: w) <->
  (exists u v, u <> [] /\ b :: w = u ++ v /\ matches a u /\ matches (RSeq (RStar a) r) v) \/ matches r (b :: w).
Proof.
  rewrite seq_iff. split.
  - intros (u & v & E & H1 & H2). apply star_iff in H1 as [->|(u1 & u2 & Hne & -> & H3 & H4)].
    + right. simpl in E. subst v. exact H2.
    + left. exists u1, (u2 ++ v). split; [exact Hne|split; [rewrite E, app_assoc; reflexivity|split; [exact H3|]]].
      apply seq_iff. eauto.
  - intros [(u & v & Hne & E & H1 & H2)|H].
    + apply seq_iff in H2 as (v1 & v2 & -> & H3 & H4). exists (u ++ v1), v2.
      split; [rewrite E, app_assoc; reflexivity|split; [constructor; auto|exact H4]].
    + exists [], (b :: w). split; [reflexivity|split; [constructor|exact H]].
Qed.

Lemma starcls_cons c r b w : charclass c = true ->
  (matches (RSeq (RStar c) r) (b :: w) <->
   (matchb c [b] = true /\ matches (RSeq (RStar c) r) w) \/ matches r (b :: w)).
Proof.
  intros Hc. rewrite starseq_cons. split.
  - intros [(u & v & Hne & E & H1 & H2)|H]; [left|right; exact H].
    destruct (charclass_single _ _ Hc H1) as [b' ->]. injection E as -> ->.
    split; [apply matchb_spec; exact H1|exact H2].
  - intros [[H1 H2]|H]; [left|right; exact H]. exists [b], w.
    split; [discriminate|split; [reflexivity|split; [apply matchb_spec; exact H1|exact H2]]].
Qed.

Lemma star_unfold a w : matches (RStar a) w <-> w = [] \/ matches (RSeq a (RStar a)) w.
Proof.
  rewrite star_iff, seq_iff. split.
  - intros [->|(u & v & _ & -> & H1 & H2)]; [left; reflexivity|right; eauto].
  - intros [->|(u & v & -> & H1 & H2)]; [left; reflexivity|].
    destruct u as [|b u]; [simpl; apply star_iff in H2; exact H2|].
    right. exists (b :: u), v. repeat split; auto. discriminate.
Qed.

(** ** Byte classes *)

(** [HTTP_IS_CTL] *)
Definition hap_ctl (b : byte) : bool := (bnat b <? 32) || (bnat b =? 127).
(** The quoted-string loop condition [!HTTP_IS_CTL(c) || HTTP_IS_SPHT(c)]. *)
Definition q_ok (b : byte) : bool := negb (hap_ctl b) || hap_spht b.

Definition QA : rule := RAlt qdtext quoted_pair.
Definition QPC : rule := RAlts [HTAB_r; SP_r; VCHAR; obs_text].

Lemma m_wsp b : matchb WSP [b] = hap_spht b. Proof. destruct b; reflexivity. Qed.
Lemma m_tchar b : matchb tchar [b] = hap_tok b. Proof. destruct b; reflexivity. Qed.
Lemma m_char c b : matchb (RChar c) [b] = byte_eqb b c.
Proof. unfold matchb. simpl. unfold in_range, RChar. destruct (byte_eqb b c) eqn:E.
  - apply byte_eqb_eq in E. subst. rewrite Nat.leb_refl. reflexivity.
  - destruct (bnat c <=? bnat b) eqn:E1, (bnat b <=? bnat c) eqn:E2; try reflexivity.
    apply Nat.leb_le in E1, E2. exfalso. assert (bnat b = bnat c) by lia.
    apply bnat_inj in H. subst. rewrite (proj2 (byte_eqb_eq c c) eq_refl) in E. discriminate.
Qed.
Lemma m_qpc b : matchb QPC [b] = q_ok b. Proof. destruct b; reflexivity. Qed.
Lemma m_qd b : matchb qdtext [b] = q_ok b && negb (byte_eqb b x22) && negb (byte_eqb b x5c).
Proof. destruct b; reflexivity. Qed.

Lemma cc_wsp : charclass WSP = true. Proof. reflexivity. Qed.
Lemma cc_tchar : charclass tchar = true. Proof. reflexivity. Qed.
Lemma cc_char c : charclass (RChar c) = true. Proof. reflexivity. Qed.
Lemma cc_qpc : charclass QPC = true. Proof. reflexivity. Qed.
Lemma cc_qd : charclass qdtext = true. Proof. reflexivity. Qed.

(** ** The extension scanner: [h1_parse_chunk_ext]

    The C function keeps three flags ([bws], [equal], [quote]) and walks
    nested loops; the states below name its program points.  [ETop bws] is
    the head of the outer loop ([bws]: blanks were just skipped there or
    after a name); a CR there ends the extensions, and is valid only
    without pending blanks.  [equal] is never set at the head of the loop
    (a value always follows '=' or the scan fails), and [quote] is set
    there only after a quoted string that did not close, which the
    scanner rejects. *)
Inductive est := ETop (bws : bool) | ESemi | EName | ENameB | EEq | EVal | EQuo (bs : bool).

(** The outer loop's branches, on anything but CR. *)
Definition top_step (b : byte) : option est :=
  if byte_eqb b x3b then Some ESemi              (* ';' *)
  else if hap_spht b then Some (ETop true)      (* skip spaces *)
  else None.                                    (* all other characters *)

Definition estep (st : est) (b : byte) : option est :=
  match st with
  | ETop _ => top_step b
  | ESemi =>                                    (* BWS before the name, then the name *)
      if hap_spht b then Some ESemi else if hap_tok b then Some EName else None
  | EName =>                                    (* name; BWS; '=' or back to the loop head *)
      if hap_tok b then Some EName else if hap_spht b then Some ENameB
      else if byte_eqb b x3d then Some EEq else top_step b
  | ENameB =>
      if hap_spht b then Some ENameB else if byte_eqb b x3d then Some EEq else top_step b
  | EEq =>                                      (* BWS after '=', then token or quoted string *)
      if hap_spht b then Some EEq else if hap_tok b then Some EVal
      else if byte_eqb b x22 then Some (EQuo false) else None
  | EVal => if hap_tok b then Some EVal else top_step b
  | EQuo false =>
      if q_ok b then
        if byte_eqb b x22 then Some (ETop false)
        else if byte_eqb b x5c then Some (EQuo true) else Some (EQuo false)
      else None
  | EQuo true => if q_ok b then Some (EQuo false) else None
  end.

(** At CR: [!(bws || equal || quote)]. *)
Definition eacc (st : est) : bool :=
  match st with ETop false | EName | EVal => true | _ => false end.

Fixpoint erun (st : est) (u : bytes) : bool :=
  match u with
  | [] => eacc st
  | b :: u' => match estep st b with Some st' => erun st' u' | None => false end
  end.

(** *** What is left to match from each state *)

Definition OPTV : rule := ROpt (RSeq BWS (RSeq (RChar x3d) (RSeq BWS chunk_ext_val))).
Definition ELT : rule := RSeq BWS (RSeq (RChar x3b) (RSeq BWS (RSeq token OPTV))).
Definition RS : rule := RSeq BWS (RSeq token (RSeq OPTV chunk_ext)).
Definition E1 : rule := RSeq BWS (RSeq (RChar x3b) RS).
Definition RV : rule := RSeq BWS (RSeq (RChar x3d) (RSeq BWS (RSeq chunk_ext_val chunk_ext))).
Definition REq : rule := RSeq BWS (RSeq chunk_ext_val chunk_ext).
Definition RQ : rule := RSeq (RStar QA) (RSeq DQUOTE chunk_ext).

Definition resid (st : est) (w : bytes) : Prop :=
  match st with
  | ETop false => matches chunk_ext w
  | ETop true => matches E1 w
  | ESemi => matches RS w
  | EName => matches (RSeq (RStar tchar) (RSeq OPTV chunk_ext)) w
  | ENameB => matches RV w \/ matches E1 w
  | EEq => matches REq w
  | EVal => matches (RSeq (RStar tchar) chunk_ext) w
  | EQuo false => matches RQ w
  | EQuo true => matches (RSeq QPC RQ) w
  end.

Lemma elt_e1 w : matches (RSeq ELT chunk_ext) w <-> matches E1 w.
Proof.
  unfold ELT, E1, RS. rewrite !assoc_iff. rewrite !seq_iff. split.
  - intros (u & v & -> & H1 & H2). exists u, v. split; [reflexivity|split; [exact H1|]].
    rewrite assoc_iff in H2. apply seq_iff in H2 as (u2 & v2 & -> & H3 & H4). apply seq_iff. exists u2, v2.
    split; [reflexivity|split; [exact H3|]]. rewrite assoc_iff in H4. apply seq_iff in H4 as (u3 & v3 & -> & H5 & H6).
    apply seq_iff. exists u3, v3. split; [reflexivity|split; [exact H5|]]. rewrite assoc_iff in H6. exact H6.
  - intros (u & v & -> & H1 & H2). exists u, v. split; [reflexivity|split; [exact H1|]].
    rewrite assoc_iff. apply seq_iff in H2 as (u2 & v2 & -> & H3 & H4). apply seq_iff. exists u2, v2.
    split; [reflexivity|split; [exact H3|]]. rewrite assoc_iff. apply seq_iff in H4 as (u3 & v3 & -> & H5 & H6).
    apply seq_iff. exists u3, v3. split; [reflexivity|split; [exact H5|]]. rewrite assoc_iff. exact H6.
Qed.

Lemma x_iff w : matches chunk_ext w <-> w = [] \/ matches E1 w.
Proof. unfold chunk_ext. rewrite star_unfold. fold OPTV. fold ELT. rewrite elt_e1. reflexivity. Qed.

Lemma e1_nil : ~ matches E1 [].
Proof. unfold E1, BWS, OWS. rewrite starseq_nil. apply cls_nil, cc_char. Qed.

Lemma x_cons b w : matches chunk_ext (b :: w) <-> matches E1 (b :: w).
Proof. rewrite x_iff. split; [intros [H|H]; [discriminate|exact H]|right; exact H]. Qed.

Lemma e1_cons b w : matches E1 (b :: w) <->
  (hap_spht b = true /\ matches E1 w) \/ (byte_eqb b x3b = true /\ matches RS w).
Proof.
  unfold E1 at 1. unfold BWS, OWS. rewrite (starcls_cons _ _ _ _ cc_wsp), m_wsp, (cls_cons _ _ _ _ (cc_char _)), m_char.
  reflexivity.
Qed.

Lemma token_cons r b w : matches (RSeq token r) (b :: w) <-> hap_tok b = true /\ matches (RSeq (RStar tchar) r) w.
Proof. unfold token, RPlus. rewrite assoc_iff, (cls_cons _ _ _ _ cc_tchar), m_tchar. reflexivity. Qed.

Lemma token_nil r : ~ matches (RSeq token r) [].
Proof. unfold token, RPlus. rewrite assoc_iff. apply cls_nil, cc_tchar. Qed.

Lemma rs_cons b w : matches RS (b :: w) <->
  (hap_spht b = true /\ matches RS w) \/ (hap_tok b = true /\ matches (RSeq (RStar tchar) (RSeq OPTV chunk_ext)) w).
Proof. unfold RS at 1, BWS, OWS. rewrite (starcls_cons _ _ _ _ cc_wsp), m_wsp, token_cons. reflexivity. Qed.

Lemma rs_nil : ~ matches RS [].
Proof. unfold RS, BWS, OWS. rewrite starseq_nil. apply token_nil. Qed.

Lemma optv_iff w : matches (RSeq OPTV chunk_ext) w <-> matches RV w \/ matches chunk_ext w.
Proof.
  unfold OPTV. rewrite opt_iff. unfold RV. rewrite assoc_iff.
  assert (E : forall v, matches (RSeq (RSeq (RChar x3d) (RSeq BWS chunk_ext_val)) chunk_ext) v <->
                    matches (RSeq (RChar x3d) (RSeq BWS (RSeq chunk_ext_val chunk_ext))) v).
  { intros v. rewrite assoc_iff. apply seq_congr. intros v'. apply assoc_iff. }
  rewrite (seq_congr _ _ _ w E). reflexivity.
Qed.

Lemma rv_cons b w : matches RV (b :: w) <->
  (hap_spht b = true /\ matches RV w) \/ (byte_eqb b x3d = true /\ matches REq w).
Proof.
  unfold RV at 1, BWS, OWS. rewrite (starcls_cons _ _ _ _ cc_wsp), m_wsp, (cls_cons _ _ _ _ (cc_char _)), m_char.
  reflexivity.
Qed.

Lemma rv_nil : ~ matches RV [].
Proof. unfold RV, BWS, OWS. rewrite starseq_nil. apply cls_nil, cc_char. Qed.

Lemma val_cons b w : matches (RSeq chunk_ext_val chunk_ext) (b :: w) <->
  (hap_tok b = true /\ matches (RSeq (RStar tchar) chunk_ext) w) \/ (byte_eqb b x22 = true /\ matches RQ w).
Proof.
  unfold chunk_ext_val. rewrite altseq_iff, token_cons. unfold quoted_string, DQUOTE.
  rewrite assoc_iff, (cls_cons _ _ _ _ (cc_char _)), m_char, assoc_iff. reflexivity.
Qed.

Lemma val_nil : ~ matches (RSeq chunk_ext_val chunk_ext) [].
Proof.
  unfold chunk_ext_val. rewrite altseq_iff. intros [H|H]; [exact (token_nil _ H)|].
  unfold quoted_string in H. rewrite assoc_iff in H. exact (cls_nil _ _ (cc_char _) H).
Qed.

Lemma req_cons b w : matches REq (b :: w) <->
  (hap_spht b = true /\ matches REq w) \/
  (hap_tok b = true /\ matches (RSeq (RStar tchar) chunk_ext) w) \/ (byte_eqb b x22 = true /\ matches RQ w).
Proof. unfold REq at 1, BWS, OWS. rewrite (starcls_cons _ _ _ _ cc_wsp), m_wsp, val_cons. reflexivity. Qed.

Lemma req_nil : ~ matches REq [].
Proof. unfold REq, BWS, OWS. rewrite starseq_nil. apply val_nil. Qed.

Lemma qa_cons b w : matches QA (b :: w) <->
  (w = [] /\ matchb qdtext [b] = true) \/ (byte_eqb b x5c = true /\ exists c, w = [c] /\ matchb QPC [c] = true).
Proof.
  unfold QA. rewrite alt_iff. split.
  - intros [H|H].
    + left. destruct (charclass_single _ _ cc_qd H) as [b' E]. injection E as -> ->.
      split; [reflexivity|apply matchb_spec; exact H].
    + right. unfold quoted_pair in H. change (b :: w) with ([b] ++ w) in H.
      apply seq_iff in H as (u & v & E & H1 & H2). destruct (charclass_single _ _ (cc_char _) H1) as [b' ->].
      injection E as -> ->. split; [rewrite <- m_char; apply matchb_spec; exact H1|].
      destruct (charclass_single _ _ cc_qpc H2) as [c ->]. exists c. split; [reflexivity|apply matchb_spec; exact H2].
  - intros [[-> H]|[H (c & -> & Hc)]]; [left; apply matchb_spec; exact H|right].
    change [b; c] with ([b] ++ [c]). constructor; apply matchb_spec; [rewrite m_char; exact H|exact Hc].
Qed.

Lemma rq_cons b w : matches RQ (b :: w) <->
  (matchb qdtext [b] = true /\ matches RQ w) \/ (byte_eqb b x5c = true /\ matches (RSeq QPC RQ) w) \/
  (byte_eqb b x22 = true /\ matches chunk_ext w).
Proof.
  unfold RQ at 1. rewrite starseq_cons. fold RQ. unfold DQUOTE. rewrite (cls_cons _ _ _ _ (cc_char _)), m_char. split.
  - intros [(u & v & Hne & E & H1 & H2)|H]; [|right; right; exact H].
    destruct u as [|b' u]; [congruence|]. injection E as <- ->. apply qa_cons in H1 as [[-> H1]|[H1 (c & -> & Hc)]].
    + left. split; assumption.
    + right; left. split; [exact H1|]. cbn [app]. rewrite (cls_cons _ _ _ _ cc_qpc). split; assumption.
  - intros [[H1 H2]|[[H1 H2]|H]]; [left|left|right; exact H].
    + exists [b], w. split; [discriminate|split; [reflexivity|split; [apply qa_cons; left; split; [reflexivity|exact H1]|exact H2]]].
    + destruct w as [|c w]; [exfalso; exact (cls_nil _ _ cc_qpc H2)|].
      apply (cls_cons _ _ _ _ cc_qpc) in H2 as [Hc H2]. exists [b; c], w.
      split; [discriminate|split; [reflexivity|split; [apply qa_cons; right; split; [exact H1|exists c; split; [reflexivity|exact Hc]]|exact H2]]].
Qed.

Lemma rq_nil : ~ matches RQ [].
Proof. unfold RQ. rewrite starseq_nil. apply cls_nil, cc_char. Qed.

(** *** One byte at a time *)

Lemma top_step_ok b st w : top_step b = Some st -> (matches E1 (b :: w) <-> resid st w).
Proof.
  unfold top_step. rewrite e1_cons. intros H.
  destruct (byte_eqb b x3b) eqn:E1b.
  - injection H as <-. simpl. assert (hap_spht b = false) by (apply byte_eqb_eq in E1b; subst; reflexivity).
    rewrite H. intuition discriminate.
  - destruct (hap_spht b); [injection H as <-; simpl; intuition discriminate|discriminate].
Qed.

Lemma top_step_bad b w : top_step b = None -> ~ matches E1 (b :: w).
Proof.
  unfold top_step. rewrite e1_cons. destruct (byte_eqb b x3b), (hap_spht b); intuition discriminate.
Qed.

(** Disjointness of the classes, by computation over all bytes. *)
Lemma tok_not_spht b : hap_tok b = true -> hap_spht b = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma tok_not_semi b : hap_tok b = true -> byte_eqb b x3b = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma tok_not_eq b : hap_tok b = true -> byte_eqb b x3d = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma tok_not_dq b : hap_tok b = true -> byte_eqb b x22 = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma spht_not_eq b : hap_spht b = true -> byte_eqb b x3d = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma spht_not_semi b : hap_spht b = true -> byte_eqb b x3b = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma spht_not_dq b : hap_spht b = true -> byte_eqb b x22 = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma eq_not_semi b : byte_eqb b x3d = true -> byte_eqb b x3b = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma spht_not_tok b : hap_spht b = true -> hap_tok b = false. Proof. destruct b; vm_compute; congruence. Qed.
Lemma qok_dq : q_ok x22 = true. Proof. reflexivity. Qed.
Lemma qok_bs : q_ok x5c = true. Proof. reflexivity. Qed.

Ltac bfacts :=
  repeat match goal with
  | H : hap_tok ?b = true |- _ =>
      let a := fresh in let c := fresh in let d := fresh in let e := fresh in
      pose proof (tok_not_spht b H) as a; pose proof (tok_not_semi b H) as c;
      pose proof (tok_not_eq b H) as d; pose proof (tok_not_dq b H) as e; revert H
  | H : hap_spht ?b = true |- _ =>
      let a := fresh in let c := fresh in let d := fresh in let e := fresh in
      pose proof (spht_not_eq b H) as a; pose proof (spht_not_semi b H) as c; pose proof (spht_not_dq b H) as d;
      pose proof (spht_not_tok b H) as e; revert H
  end; intros.

Lemma estep_ok st b st' w : estep st b = Some st' -> (resid st (b :: w) <-> resid st' w).
Proof.
  intros H. destruct st as [bws| | | | | |bs]; simpl in H.
  - assert (Hr : resid (ETop bws) (b :: w) <-> matches E1 (b :: w)) by (destruct bws; simpl; [reflexivity|apply x_cons]).
    rewrite Hr. apply top_step_ok, H.
  - simpl. rewrite rs_cons.
    destruct (hap_spht b) eqn:Es; [injection H as <-; simpl; bfacts; intuition congruence|].
    destruct (hap_tok b) eqn:Et; [injection H as <-; simpl; intuition congruence|discriminate].
  - simpl. rewrite (starcls_cons _ _ _ _ cc_tchar), m_tchar, optv_iff, rv_cons, x_cons.
    destruct (hap_tok b) eqn:Et; [injection H as <-; simpl; rewrite e1_cons; bfacts; intuition congruence|].
    destruct (hap_spht b) eqn:Es; [injection H as <-; simpl; rewrite e1_cons; bfacts; intuition congruence|].
    destruct (byte_eqb b x3d) eqn:Eq.
    + injection H as <-. simpl. rewrite e1_cons, Es, (eq_not_semi b Eq). intuition congruence.
    + rewrite <- (top_step_ok b st' w H). intuition congruence.
  - simpl. rewrite rv_cons.
    destruct (hap_spht b) eqn:Es; [injection H as <-; simpl; rewrite e1_cons; bfacts; intuition congruence|].
    destruct (byte_eqb b x3d) eqn:Eq.
    + injection H as <-. simpl. rewrite e1_cons, Es, (eq_not_semi b Eq). intuition congruence.
    + rewrite <- (top_step_ok b st' w H). intuition congruence.
  - simpl. rewrite req_cons.
    destruct (hap_spht b) eqn:Es; [injection H as <-; simpl; bfacts; intuition congruence|].
    destruct (hap_tok b) eqn:Et; [injection H as <-; simpl; bfacts; intuition congruence|].
    destruct (byte_eqb b x22) eqn:Ed; [injection H as <-; simpl; intuition congruence|discriminate].
  - simpl. rewrite (starcls_cons _ _ _ _ cc_tchar), m_tchar, x_cons.
    destruct (hap_tok b) eqn:Et.
    + injection H as <-. simpl. rewrite e1_cons. bfacts. intuition congruence.
    + rewrite <- (top_step_ok b st' w H). intuition congruence.
  - destruct bs; simpl.
    + destruct (q_ok b) eqn:Eq; [injection H as <-; simpl|discriminate].
      rewrite (cls_cons _ _ _ _ cc_qpc), m_qpc, Eq. intuition.
    + rewrite rq_cons, m_qd. destruct (q_ok b) eqn:Eq; [|discriminate].
      destruct (byte_eqb b x22) eqn:Ed; [injection H as <-; simpl|].
      { apply byte_eqb_eq in Ed. subst b. simpl. intuition discriminate. }
      destruct (byte_eqb b x5c) eqn:Eb; injection H as <-; simpl; intuition discriminate.
Qed.

Lemma estep_bad st b w : estep st b = None -> ~ resid st (b :: w).
Proof.
  intros H. destruct st as [bws| | | | | |bs]; simpl in H.
  - intros Hr. apply (top_step_bad b w H). destruct bws; simpl in Hr; [exact Hr|apply x_cons, Hr].
  - simpl. rewrite rs_cons. destruct (hap_spht b), (hap_tok b); first [discriminate | intuition discriminate].
  - simpl. rewrite (starcls_cons _ _ _ _ cc_tchar), m_tchar, optv_iff, rv_cons, x_cons.
    destruct (hap_tok b), (hap_spht b), (byte_eqb b x3d); try discriminate.
    pose proof (top_step_bad b w H). intuition discriminate.
  - simpl. rewrite rv_cons. destruct (hap_spht b), (byte_eqb b x3d); try discriminate.
    pose proof (top_step_bad b w H). intuition discriminate.
  - simpl. rewrite req_cons. destruct (hap_spht b), (hap_tok b), (byte_eqb b x22); first [discriminate | intuition discriminate].
  - simpl. rewrite (starcls_cons _ _ _ _ cc_tchar), m_tchar, x_cons. destruct (hap_tok b); [discriminate|].
    pose proof (top_step_bad b w H). intuition discriminate.
  - destruct bs; simpl.
    + rewrite (cls_cons _ _ _ _ cc_qpc), m_qpc. destruct (q_ok b); [discriminate|intuition discriminate].
    + rewrite rq_cons, m_qd. destruct (q_ok b) eqn:Eq.
      * destruct (byte_eqb b x22), (byte_eqb b x5c); discriminate.
      * assert (byte_eqb b x22 = false) by (destruct (byte_eqb b x22) eqn:E; [apply byte_eqb_eq in E; subst; discriminate|reflexivity]).
        assert (byte_eqb b x5c = false) by (destruct (byte_eqb b x5c) eqn:E; [apply byte_eqb_eq in E; subst; discriminate|reflexivity]).
        simpl. intuition congruence.
Qed.

Lemma eacc_ok st : eacc st = true <-> resid st [].
Proof.
  destruct st as [[|]| | | | | |[|]]; simpl; split; intros H; try discriminate; try reflexivity.
  - exfalso. exact (e1_nil H).
  - apply x_iff. left. reflexivity.
  - exfalso. exact (rs_nil H).
  - rewrite starseq_nil, optv_iff. right. apply x_iff. left. reflexivity.
  - exfalso. destruct H as [H|H]; [exact (rv_nil H)|exact (e1_nil H)].
  - exfalso. exact (req_nil H).
  - rewrite starseq_nil. apply x_iff. left. reflexivity.
  - exfalso. exact (cls_nil _ _ cc_qpc H).
  - exfalso. exact (rq_nil H).
Qed.

Lemma erun_ok u : forall st, erun st u = true <-> resid st u.
Proof.
  induction u as [|b u IH]; intros st; simpl; [apply eacc_ok|].
  destruct (estep st b) as [st'|] eqn:E.
  - rewrite IH. symmetry. apply estep_ok, E.
  - split; [discriminate|intros H; exfalso; exact (estep_bad st b u E H)].
Qed.

(** [h1_parse_chunk_ext] accepts exactly the RFC's [chunk-ext]. *)
Theorem ext_refines u : erun (ETop false) u = true <-> matches chunk_ext u.
Proof. apply erun_ok. Qed.

(** ** The chunk-size line: [h1_parse_chunk_size] *)

From FvHttp Require NgxChunked Mono.

(** [hex2i] / [hextable] *)
Definition hexval (c : byte) : option N :=
  if is_hexdig c then Some (N.of_nat (hex_digit_value c)) else None.

(** [chunk & 0xF0000000000000ULL] after each digit: the size must stay
    below 2^52 (13 hex digits). *)
Definition chunk_max : N := (2 ^ 52)%N.

Inductive szres := SzOk (n : N) (rest : bytes) | SzErr | SzMore.

Fixpoint hsize (acc : N) (x : bytes) : szres :=
  match x with
  | [] => SzMore
  | c :: x' =>
      match hexval c with
      | Some d => let a := (acc * 16 + d)%N in if (chunk_max <=? a)%N then SzErr else hsize a x'
      | None => SzOk acc x
      end
  end.

Inductive exres := ExCR (rest : bytes) | ExErr | ExMore.

(** The scan up to CR.  The C code calls [h1_parse_chunk_ext] only when the
    byte after the size is not CR; starting the scan at the loop head
    instead is the same, since a CR there with no pending blanks ends the
    extensions at once. *)
Fixpoint escan (st : est) (x : bytes) : exres :=
  match x with
  | [] => ExMore
  | b :: x' =>
      if byte_eqb b CR then (if eacc st then ExCR x' else ExErr)
      else match estep st b with Some st' => escan st' x' | None => ExErr end
  end.

Inductive lnres := LnOk (n : N) (rest : bytes) | LnErr | LnMore.

Definition chunk_line (x : bytes) : lnres :=
  match x with
  | [] => LnMore
  | c :: _ =>
      if is_hexdig c then                     (* empty size not allowed *)
        match hsize 0 x with
        | SzMore => LnMore
        | SzErr => LnErr
        | SzOk n y =>
            match escan (ETop false) y with
            | ExMore => LnMore
            | ExErr => LnErr
            | ExCR z =>                         (* CR must be followed by LF *)
                match z with
                | [] => LnMore
                | d :: z' => if byte_eqb d LF then LnOk n z' else LnErr
                end
            end
        end
      else LnErr
  end.

(** ** Trailers: [h1_parse_msg_tlrs] and [http_trailers_to_htx] *)

Local Open Scope string_scope.
Import String.StringSyntax.
Definition s_proxy_connection : bytes := s2b "proxy-connection".
Definition s_te : bytes := s2b "te".

(** "All field names affecting decoding or routing are forbidden in
    trailers." *)
Definition forbidden_tlr (n : bytes) : bool :=
  ieq n s_host || ieq n s_content_length || ieq n s_connection || ieq n s_proxy_connection ||
  ieq n s_keep_alive || ieq n s_upgrade || ieq n s_te || ieq n s_transfer_encoding.

Inductive cres := CDone (body : bytes) (tr : list field) (rest : bytes) | CErr | CMore.

(** The trailer parser starts from fresh flags ([tlr_h1m]). *)
Definition trailers (x : bytes) : cres :=
  match hap_headers true ix0 x with
  | HDone _ fs r => if existsb (fun f => forbidden_tlr (fst f)) fs then CErr else CDone [] fs r
  | HErr => CErr
  | HMore => CMore
  end.

(** ** The chunk loop: data, then [h1_skip_chunk_crlf] *)

Fixpoint crun (fuel : nat) (x : bytes) : cres :=
  match fuel with
  | 0 => CMore
  | S f =>
      match chunk_line x with
      | LnMore => CMore
      | LnErr => CErr
      | LnOk n y =>
          if (n =? 0)%N then trailers y
          else
            let k := N.to_nat n in
            match skipn k y with
            | [] => CMore
            | a :: z =>
                if byte_eqb a CR then
                  match z with
                  | [] => CMore
                  | b :: z' =>
                      if byte_eqb b LF then
                        match crun f z' with
                        | CDone body tr r => CDone (firstn k y ++ body) tr r
                        | e => e
                        end
                      else CErr
                  end
                else CErr
            end
      end
  end.

Definition hap_chunked (x : bytes) : cres := crun (S (length x)) x.

(** *** Smoke tests *)
Example chunked_smoke1 :
  hap_chunked (s2b "3;a=b;c=""d\""""" ++ [CR; LF] ++ s2b "xyz" ++ [CR; LF] ++ s2b "0" ++ [CR; LF] ++ s2b "T: v" ++ [CR; LF; CR; LF] ++ s2b "R")
  = CDone (s2b "xyz") [(s2b "T", s2b "v")] (s2b "R").
Proof. vm_compute. reflexivity. Qed.

Example chunked_smoke_bws : hap_chunked (s2b "3 " ++ [CR; LF] ++ s2b "xyz" ++ [CR; LF] ++ s2b "0" ++ [CR; LF; CR; LF]) = CErr.
Proof. vm_compute. reflexivity. Qed.

Example chunked_smoke_tlr : hap_chunked (s2b "0" ++ [CR; LF] ++ s2b "Content-Length: 1" ++ [CR; LF; CR; LF]) = CErr.
Proof. vm_compute. reflexivity. Qed.

Example chunked_smoke_big : hap_chunked (s2b "10000000000000" ++ [CR; LF]) = CErr.
Proof. vm_compute. reflexivity. Qed.

Example chunked_smoke_lf : hap_chunked (s2b "1" ++ [LF] ++ s2b "x" ++ [CR; LF] ++ s2b "0" ++ [CR; LF; CR; LF]) = CErr.
Proof. vm_compute. reflexivity. Qed.

(** ** Refinement of the chunk-size line *)

Definition hstepN (a : N) (b : byte) : N := (a * 16 + N.of_nat (hex_digit_value b))%N.
Definition all_hex := NgxChunked.all_hex.

Lemma hstepN_nat u : forall acc, fold_left hstepN u (N.of_nat acc) =
  N.of_nat (fold_left (fun a b => a * 16 + hex_digit_value b) u acc).
Proof.
  induction u as [|b u IH]; intros acc; [reflexivity|]. simpl. rewrite <- IH. f_equal.
  unfold hstepN. rewrite Nat2N.inj_add, Nat2N.inj_mul. reflexivity.
Qed.

Lemma hex_value_N u : fold_left hstepN u 0%N = N.of_nat (hex_value u).
Proof. apply (hstepN_nat u 0). Qed.

Lemma fold_hstepN_ge u : forall acc, (acc <= fold_left hstepN u acc)%N.
Proof. induction u as [|b u IH]; intros acc; simpl; [lia|]. specialize (IH (hstepN acc b)). unfold hstepN in *. lia. Qed.

Lemma hexval_hex c : is_hexdig c = true -> hexval c = Some (N.of_nat (hex_digit_value c)).
Proof. unfold hexval. intros ->. reflexivity. Qed.
Lemma hexval_nonhex c : is_hexdig c = false -> hexval c = None.
Proof. unfold hexval. intros ->. reflexivity. Qed.

Lemma hsize_fwd u : forall acc y, all_hex u -> (fold_left hstepN u acc < chunk_max)%N ->
  (match y with [] => False | c :: _ => is_hexdig c = false end) ->
  hsize acc (u ++ y) = SzOk (fold_left hstepN u acc) y.
Proof.
  induction u as [|b u IH]; intros acc y Hu Hlt Hy.
  - destruct y as [|c y]; [contradiction|]. simpl. rewrite hexval_nonhex by exact Hy. reflexivity.
  - inversion Hu as [|? ? Hb Hu']; subst. simpl. rewrite hexval_hex by exact Hb.
    simpl in Hlt. pose proof (fold_hstepN_ge u (hstepN acc b)) as Hge. unfold hstepN in Hge, Hlt.
    replace ((chunk_max <=? acc * 16 + N.of_nat (hex_digit_value b))%N) with false by (symmetry; apply N.leb_gt; lia).
    apply IH; assumption.
Qed.

Lemma hsize_back x : forall acc n y, (acc < chunk_max)%N -> hsize acc x = SzOk n y ->
  exists u, x = u ++ y /\ all_hex u /\ n = fold_left hstepN u acc /\ (n < chunk_max)%N /\
    match y with [] => False | c :: _ => is_hexdig c = false end.
Proof.
  induction x as [|c x IH]; intros acc n y Ha H; simpl in H; [discriminate|].
  unfold hexval in H. destruct (is_hexdig c) eqn:Ec.
  - destruct (chunk_max <=? acc * 16 + N.of_nat (hex_digit_value c))%N eqn:Em; [discriminate|].
    apply N.leb_gt in Em. destruct (IH _ _ _ Em H) as (u & -> & Hu & -> & Hn & Hy).
    exists (c :: u). split; [reflexivity|split; [constructor; assumption|split; [reflexivity|split; assumption]]].
  - injection H as <- <-. exists []. split; [reflexivity|split; [constructor|split; [reflexivity|split; [exact Ha|exact Ec]]]].
Qed.

Lemma escan_fwd u : forall st z, ~ In CR u -> erun st u = true -> escan st (u ++ CR :: z) = ExCR z.
Proof.
  induction u as [|b u IH]; intros st z Hn H; simpl in *.
  - rewrite H. reflexivity.
  - assert (byte_eqb b CR = false) by (destruct (byte_eqb b CR) eqn:E; [apply byte_eqb_eq in E; subst; tauto|reflexivity]).
    rewrite H0. destruct (estep st b) as [st'|]; [|discriminate]. apply IH; tauto.
Qed.

Lemma escan_back x : forall st z, escan st x = ExCR z -> exists u, x = u ++ CR :: z /\ ~ In CR u /\ erun st u = true.
Proof.
  induction x as [|b x IH]; intros st z H; simpl in H; [discriminate|].
  destruct (byte_eqb b CR) eqn:E.
  - apply byte_eqb_eq in E. subst. destruct (eacc st) eqn:Ea; [|discriminate]. injection H as <-.
    exists []. split; [reflexivity|split; [simpl; tauto|exact Ea]].
  - destruct (estep st b) as [st'|] eqn:Es; [|discriminate].
    destruct (IH _ _ H) as (u & -> & Hn & Hu). exists (b :: u). split; [reflexivity|split].
    + intros [Hb|Hb]; [subst; rewrite (proj2 (byte_eqb_eq CR CR) eq_refl) in E; discriminate|tauto].
    + simpl. rewrite Es. exact Hu.
Qed.

Definition lff (b : byte) : bool := negb (byte_eqb b LF).
Lemma lff_chunk_ext : alpha_ok lff chunk_ext = true. Proof. vm_compute. reflexivity. Qed.
Lemma lff_chunk_size : alpha_ok lff chunk_size = true. Proof. vm_compute. reflexivity. Qed.

Lemma noin_of (P : byte -> bool) c u : Forall (fun b => P b = true) u -> P c = false -> ~ In c u.
Proof. intros H Hc Hi. rewrite Forall_forall in H. rewrite (H c Hi) in Hc. discriminate. Qed.

Lemma ext_no_cr u : matches chunk_ext u -> ~ In CR u.
Proof. intros H. apply (noin_of Mono.crf); [exact (Mono.crfree_of _ _ Mono.crf_chunk_ext H)|reflexivity]. Qed.
Lemma ext_no_lf u : matches chunk_ext u -> ~ In LF u.
Proof. intros H. apply (noin_of lff); [exact (alpha_ok_sound _ _ _ lff_chunk_ext H)|reflexivity]. Qed.

Lemma hex_of_size hs : matches chunk_size hs -> hs <> [] /\ all_hex hs.
Proof. intros H. exact (plus_charclass _ _ (eq_refl : charclass HEXDIG = true) H). Qed.

Lemma size_of_hex hs : hs <> [] -> all_hex hs -> matches chunk_size hs.
Proof. intros Hn Hh. apply plus_of; [exact Hn|exact Hh]. Qed.

Lemma hex_no_lf u : all_hex u -> ~ In LF u.
Proof. intros H. apply (noin_of is_hexdig); [exact H|reflexivity]. Qed.

Lemma ext_head ext z : matches chunk_ext ext ->
  match ext ++ CR :: z with [] => False | c :: _ => is_hexdig c = false end.
Proof.
  intros H. destruct ext as [|b ext]; [reflexivity|]. simpl.
  pose proof (first_ok_sound _ _ _ _ chunk_ext_first H) as Hb. unfold not_hexdig in Hb.
  destruct (is_hexdig b); [discriminate|reflexivity].
Qed.

(** The chunk-size line, as the spec reads it: content [hs ++ ext] before
    CRLF, with the size below 2^52. *)
Definition CLine (x : bytes) (hs ext z : bytes) : Prop :=
  line false false x = LOk (hs ++ ext) z /\ matches chunk_size hs /\ matches chunk_ext ext /\
  (N.of_nat (hex_value hs) < chunk_max)%N.

Lemma chunk_line_fwd x hs ext z : CLine x hs ext z -> chunk_line x = LnOk (N.of_nat (hex_value hs)) z.
Proof.
  intros (E & Hs & He & Hlt). rewrite Spec.line_nocr in E.
  apply NgxChunked.next_line_inv in E as [-> _]. destruct (hex_of_size hs Hs) as [Hne Hh].
  rewrite <- app_assoc. destruct hs as [|c hs']; [congruence|]. cbn [app chunk_line].
  inversion Hh as [|? ? Hc _]; subst. rewrite Hc. change (c :: hs' ++ ext ++ CR :: LF :: z) with ((c :: hs') ++ ext ++ CR :: LF :: z).
  rewrite <- hex_value_N in Hlt |- *. rewrite (hsize_fwd (c :: hs') 0 _ Hh Hlt (ext_head ext _ He)).
  rewrite (escan_fwd ext (ETop false) (LF :: z) (ext_no_cr _ He) (proj2 (ext_refines ext) He)). reflexivity.
Qed.

Lemma chunk_line_back x n z : chunk_line x = LnOk n z ->
  exists hs ext, CLine x hs ext z /\ n = N.of_nat (hex_value hs).
Proof.
  unfold chunk_line. destruct x as [|c x']; [discriminate|]. destruct (is_hexdig c) eqn:Ec; [|discriminate].
  destruct (hsize 0 (c :: x')) as [n0 y| |] eqn:Hs; try discriminate.
  destruct (escan (ETop false) y) as [z0| |] eqn:Ee; try discriminate.
  destruct z0 as [|d z0]; [discriminate|]. destruct (byte_eqb d LF) eqn:Ed; [|discriminate].
  apply byte_eqb_eq in Ed. subst d. intros H. injection H as <- <-.
  destruct (hsize_back _ _ _ _ (eq_refl : (0 < chunk_max)%N) Hs) as (u & Ex & Hu & -> & Hlt & Hy).
  destruct (escan_back _ _ _ Ee) as (ext & -> & Hn & Hr). apply ext_refines in Hr.
  assert (Hne : u <> []) by (intros ->; simpl in Ex; rewrite <- Ex in Hy; simpl in Hy; congruence).
  exists u, ext. rewrite <- hex_value_N. split; [|reflexivity]. split; [|split; [apply size_of_hex; assumption|split; [exact Hr|rewrite <- hex_value_N; exact Hlt]]].
  rewrite Ex, Spec.line_nocr, app_assoc. apply NgxChunked.next_line_crlf.
  intros Hi. apply in_app_or in Hi as [Hi|Hi]; [exact (hex_no_lf u Hu Hi)|exact (ext_no_lf ext Hr Hi)].
Qed.

(** ** The relation: [Spec.Chunked hap_profile], with the size limit and
    the trailer filter *)

Definition tlr_ok (tr : list field) : bool := negb (existsb (fun f => forbidden_tlr (fst f)) tr).

Inductive HapChunked : bytes -> bytes -> list field -> bytes -> Prop :=
| HC_last x zs ext x1 tr0 s tr x' :
    CLine x zs ext x1 -> matches zeros zs ->
    Fields hap_profile PTrailer None false x1 tr0 x' ->
    index_all true ix0 tr0 = Some (s, tr) -> tlr_ok tr = true ->
    HapChunked x [] tr x'
| HC_chunk x hs ext x1 d x2 data tr x' :
    CLine x hs ext x1 -> 0 < hex_value hs -> length d = hex_value hs ->
    x1 = d ++ CR :: LF :: x2 -> HapChunked x2 data tr x' -> HapChunked x (d ++ data) tr x'.

Lemma trailers_iff y b tr r : trailers y = CDone b tr r <->
  b = [] /\ exists tr0 s, Fields hap_profile PTrailer None false y tr0 r /\ index_all true ix0 tr0 = Some (s, tr) /\
                    tlr_ok tr = true.
Proof.
  unfold trailers, tlr_ok. split.
  - destruct (hap_headers true ix0 y) as [s fs r0| |] eqn:E; try discriminate.
    destruct (existsb (fun f => forbidden_tlr (fst f)) fs) eqn:Ex; [discriminate|]. intros H. injection H as <- <- <-.
    apply (hap_headers_refines true ix0 y s fs r0 false) in E as (fs0 & HF & Hi).
    split; [reflexivity|]. exists fs0, s. repeat split; auto. rewrite Ex. reflexivity.
  - intros [-> (tr0 & s & HF & Hi & Hok)].
    assert (E : hap_headers true ix0 y = HDone s tr r) by (apply (hap_headers_refines true ix0 y s tr r false); exists tr0; split; assumption).
    rewrite E. destruct (existsb (fun f => forbidden_tlr (fst f)) tr); [discriminate|reflexivity].
Qed.

Lemma zeros_value zs : matches zeros zs -> hex_value zs = 0.
Proof.
  intros H. apply hex_value_zeros. destruct (plus_charclass _ _ (cc_char x30) H) as [_ Hf].
  eapply Forall_impl; [|exact Hf]. intros b Hb. change (matchb (RChar x30) [b] = true) in Hb. rewrite m_char in Hb. apply byte_eqb_eq, Hb.
Qed.

Lemma zeros_size zs : matches zeros zs -> matches chunk_size zs.
Proof.
  intros H. destruct (plus_charclass _ _ (cc_char x30) H) as [Hn Hf]. apply size_of_hex; [exact Hn|].
  eapply Forall_impl; [|exact Hf]. intros b Hb. change (matchb (RChar x30) [b] = true) in Hb. rewrite m_char in Hb. apply byte_eqb_eq in Hb. subst. reflexivity.
Qed.

Lemma cline_split x hs ext z : CLine x hs ext z -> x = (hs ++ ext) ++ CR :: LF :: z.
Proof. intros (E & _). rewrite Spec.line_nocr in E. apply NgxChunked.next_line_inv in E as [-> _]. reflexivity. Qed.

Lemma skipn_app_len (d y : bytes) : skipn (length d) (d ++ y) = y.
Proof. induction d; simpl; auto. Qed.
Lemma firstn_app_len (d y : bytes) : firstn (length d) (d ++ y) = d.
Proof. induction d; simpl; f_equal; auto. Qed.

Lemma crun_fwd x b tr r : HapChunked x b tr r -> forall f, length x < f -> crun f x = CDone b tr r.
Proof.
  induction 1 as [x zs ext x1 tr0 s tr x' Hl Hz HF Hi Hok|x hs ext x1 d x2 data tr x' Hl Hpos Hd -> _ IH];
    intros [|f] Hf; try (simpl in Hf; lia); cbn [crun].
  - rewrite (chunk_line_fwd _ _ _ _ Hl), (zeros_value _ Hz). simpl. apply trailers_iff.
    split; [reflexivity|]. exists tr0, s. repeat split; assumption.
  - rewrite (chunk_line_fwd _ _ _ _ Hl). pose proof (cline_split _ _ _ _ Hl) as Ex.
    replace (N.of_nat (hex_value hs) =? 0)%N with false by (symmetry; apply N.eqb_neq; lia).
    rewrite Nat2N.id, <- Hd, skipn_app_len, firstn_app_len. simpl.
    rewrite IH; [reflexivity|]. subst x. rewrite !length_app in Hf. simpl in Hf. rewrite length_app in Hf. simpl in Hf. lia.
Qed.

Lemma crun_back f : forall x b tr r, crun f x = CDone b tr r -> HapChunked x b tr r.
Proof.
  induction f as [|f IH]; intros x b tr r H; [discriminate|]. cbn [crun] in H.
  destruct (chunk_line x) as [n y| |] eqn:El; try discriminate.
  destruct (chunk_line_back _ _ _ El) as (hs & ext & Hl & ->).
  destruct (N.of_nat (hex_value hs) =? 0)%N eqn:Ez.
  - apply N.eqb_eq in Ez. apply trailers_iff in H as [-> (tr0 & s & HF & Hi & Hok)].
    assert (Hz : hex_value hs = 0) by lia. destruct Hl as (E & Hs & He & Hlt).
    eapply HC_last; [split; [exact E|split; [exact Hs|split; assumption]]| |exact HF|exact Hi|exact Hok].
    destruct (hex_of_size hs Hs) as [Hne Hh]. exact (NgxChunked.hex_zero_zeros hs Hne Hh Hz).
  - apply N.eqb_neq in Ez. rewrite Nat2N.id in H.
    destruct (skipn (hex_value hs) y) as [|a z] eqn:Es; [discriminate|].
    destruct (byte_eqb a CR) eqn:Ea; [|discriminate]. apply byte_eqb_eq in Ea. subst a.
    destruct z as [|c z']; [discriminate|]. destruct (byte_eqb c LF) eqn:Ec; [|discriminate].
    apply byte_eqb_eq in Ec. subst c.
    destruct (crun f z') as [body tr1 r1| |] eqn:Er; try discriminate. injection H as <- <- <-.
    assert (Hy : y = firstn (hex_value hs) y ++ CR :: LF :: z') by (rewrite <- Es; symmetry; apply firstn_skipn).
    eapply HC_chunk; [exact Hl|lia| |exact Hy|exact (IH _ _ _ _ Er)].
    apply firstn_length_le. destruct (Nat.le_gt_cases (hex_value hs) (length y)) as [Hle|Hgt]; [exact Hle|].
    rewrite skipn_all2 in Es by lia. discriminate.
Qed.

(** HAProxy's chunked parser accepts exactly [HapChunked], with the same
    body, trailers and remainder. *)
Theorem hap_chunked_refines x b tr r : hap_chunked x = CDone b tr r <-> HapChunked x b tr r.
Proof.
  split; [apply crun_back|intros H; apply (crun_fwd _ _ _ _ H); lia].
Qed.

(** ** Against the RFC relation *)

(** Everything HAProxy accepts is a chunked body under [hap_profile]: the
    size limit and the trailer filter only remove inputs. *)
Theorem hap_chunked_spec x b tr r : HapChunked x b tr r -> exists tr0, Chunked hap_profile x b tr0 r.
Proof.
  induction 1 as [x zs ext x1 tr0 s tr x' (E & Hs & He & _) Hz HF _ _|x hs ext x1 d x2 data tr x' (E & Hs & He & _) Hpos Hd -> _ (tr0 & IH)].
  - exists tr0. eapply C_last; [exact E|exact Hz|exact He|exact HF].
  - exists tr0. eapply C_chunk; [exact E|exact Hs|exact He|exact Hpos|exact Hd|reflexivity|exact IH].
Qed.

(** Framing agreement: when HAProxy and a receiver with any profile both
    accept a chunked body at the same position, they read the same data and
    stop at the same byte. *)
Theorem hap_chunked_agree q x b tr r b' tr' r' :
  HapChunked x b tr r -> Chunked q x b' tr' r' -> b = b' /\ r = r'.
Proof.
  intros H1 H2. destruct (hap_chunked_spec _ _ _ _ H1) as (tr0 & H1').
  apply (Mono.Chunked_mono _ _ (Mono.profile_le_lenient _)) in H1'.
  apply (Mono.Chunked_mono _ _ (Mono.profile_le_lenient _)) in H2.
  destruct (Complete.chunk_loop_complete _ _ _ _ _ H1' (S (length x)) ltac:(lia)) as (t1 & E1 & _).
  destruct (Complete.chunk_loop_complete _ _ _ _ _ H2 (S (length x)) ltac:(lia)) as (t2 & E2 & _).
  rewrite E1 in E2. injection E2 as -> _ ->. split; reflexivity.
Qed.
