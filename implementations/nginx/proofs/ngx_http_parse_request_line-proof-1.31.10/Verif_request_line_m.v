(** * VST proof of ngx_http_parse_request_line, part 6: [sw_method],
    definitions.

    At the space after the method the function compares the bytes
    [m[0] .. m[len - 1]] ([m = r->request_start], [len = p - m]) with the
    method names, by length.  The lemmas about each length are in
    [Verif_request_line_m1.v] and [Verif_request_line_m2.v], the state
    itself in [Verif_request_line_m3.v].  Here: what the comparisons mean in
    the model, the assertions used inside the [if (p - m == ..)] chain, and
    the tactics. *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import SpecRequestLine VerifLib ngx_http_parse_request_line
  Verif_request_line_defs.

(** ** The model at the space *)

(** [methods], as numbers. *)
Lemma methods_eq :
  methods =
  [ ([71; 69; 84], M_GET); ([80; 85; 84], M_PUT); ([80; 79; 83; 84], M_POST);
    ([67; 79; 80; 89], M_COPY); ([77; 79; 86; 69], M_MOVE); ([76; 79; 67; 75], M_LOCK);
    ([72; 69; 65; 68], M_HEAD); ([77; 75; 67; 79; 76], M_MKCOL);
    ([80; 65; 84; 67; 72], M_PATCH); ([84; 82; 65; 67; 69], M_TRACE);
    ([68; 69; 76; 69; 84; 69], M_DELETE); ([85; 78; 76; 79; 67; 75], M_UNLOCK);
    ([79; 80; 84; 73; 79; 78; 83], M_OPTIONS); ([67; 79; 78; 78; 69; 67; 84], M_CONNECT);
    ([80; 82; 79; 80; 70; 73; 78; 68], M_PROPFIND);
    ([80; 82; 79; 80; 80; 65; 84; 67; 72], M_PROPPATCH) ].
Proof. reflexivity. Qed.

Lemma lookup_none l tbl :
  (forall nm v, In (nm, v) tbl -> l <> nm) -> lookup l tbl = None.
Proof.
  induction tbl as [|[nm v] tbl IH]; intro H; simpl; [reflexivity|].
  destruct (leqb l nm) eqn:E.
  - apply leqb_eq in E. exfalso. apply (H nm v); [left; reflexivity | exact E].
  - apply IH. intros nm' v' Hin. apply (H nm' v'). right. exact Hin.
Qed.

(** No method name is the byte string [l]. *)
Lemma method_of_none l :
  (forall nm v, In (nm, v) methods -> l <> nm) -> method_of l = None.
Proof. apply lookup_none. Qed.

(** The result of the iteration at the space after the method bytes [l],
    with fields [m1] ([r->method_end] already stored). *)
Definition mres (m1 : st) (l : list Z) : res :=
  match method_of l with
  | Some x => RCont (set_q (set_method m1 x) (if x =? M_CONNECT then QSpHost else QSpUri))
  | None => RCont (set_q m1 QSpUri)
  end.

Lemma step_method_sp bs k m a :
  s_q m = QMethod -> s_rs m = PAt a -> 0 <= a <= k ->
  step bs k m 32 = mres (set_me m (PAt (k - 1))) (sublist a k bs).
Proof.
  intros Hq Ha Hk. unfold step, mres. rewrite Hq, Ha.
  change (32 =? 32) with true. cbv iota. unfold mbytes, sublist.
  rewrite firstn_skipn_comm. rewrite <- Z2Nat.inj_add by lia.
  replace (a + (k - a)) with k by lia. reflexivity.
Qed.

Lemma mres_none m1 l : method_of l = None -> mres m1 l = RCont (set_q m1 QSpUri).
Proof. unfold mres. intros ->. reflexivity. Qed.

(** A method has 3 to 9 bytes. *)
Lemma method_of_len l : Zlength l < 3 \/ 9 < Zlength l -> method_of l = None.
Proof.
  intro H. apply method_of_none. intros nm v Hin E. subst nm.
  rewrite methods_eq in Hin. cbn [In] in Hin.
  repeat (destruct Hin as [Hin|Hin];
          [injection Hin as <- _; rewrite Zlength_correct in H; simpl in H; lia|]).
  contradiction.
Qed.

(** ** Parts of the AST *)

Definition ifthen (s : statement) : statement :=
  match s with Sifthenelse _ a _ => a | _ => Sskip end.
Definition ifelse (s : statement) : statement :=
  match s with Sifthenelse _ _ b => b | _ => Sskip end.

(** The body of [if (ch == ' ')]. *)
Definition m_body : statement :=
  Eval cbv [sub ifthen cs_method] in ifthen (sub [Lft] cs_method).
(** The [if (p - m == 3) .. else if (p - m == 4) ..] chain. *)
Definition m_chain : statement :=
  Eval cbv [sub m_body] in sub [Rgt; Rgt; Rgt; Lft] m_body.
(** The code for each length, and the rest of the chain after it. *)
Definition m_b3 := Eval cbv [ifthen m_chain] in ifthen m_chain.
Definition m_r3 := Eval cbv [ifelse m_chain] in ifelse m_chain.
Definition m_b4 := Eval cbv [ifthen m_r3] in ifthen m_r3.
Definition m_r4 := Eval cbv [ifelse m_r3] in ifelse m_r3.
Definition m_b5 := Eval cbv [ifthen m_r4] in ifthen m_r4.
Definition m_r5 := Eval cbv [ifelse m_r4] in ifelse m_r4.
Definition m_b6 := Eval cbv [ifthen m_r5] in ifthen m_r5.
Definition m_r6 := Eval cbv [ifelse m_r5] in ifelse m_r5.
Definition m_b7 := Eval cbv [ifthen m_r6] in ifthen m_r6.
Definition m_r7 := Eval cbv [ifelse m_r6] in ifelse m_r6.
Definition m_b8 := Eval cbv [ifthen m_r7] in ifthen m_r7.
Definition m_r8 := Eval cbv [ifelse m_r7] in ifelse m_r7.
Definition m_b9 := Eval cbv [ifthen m_r8] in ifthen m_r8.

(** ** Assertions inside the chain *)

(** [*r] with fields [m1]; the method bytes [xs] as an array of their own
    at [buf + a]; [F] is everything else (the rest of the buffer, [*b], the
    table). *)
Definition MSEP (shr shs : share) (r buf : val) (m0 : st) (fx : fixed) (m1 : st) (a : Z)
    (xs : list Z) (F : mpred) : list mpred :=
  req_at shr fx buf (vl (sst_code (s_q m0))) (f_ver fx) m1 r
  ++ [dat shs (tarray tuchar (Zlength xs)) (map vs xs) (offset_val a buf); F].

(** In the chain: [m = buf + a], [p = buf + k], [state = stv], and a fact
    [P]. *)
Definition PREMP (P : Prop) (shr shs : share) (r b buf : val) (m0 : st) (fx : fixed)
    (gv : globals) (F : mpred) (k : Z) (m1 : st) (a : Z) (xs : list Z) (stv : Z)
    : environ -> mpred :=
  PROPx [P]
  (LOCALx [temp _m (offset_val a buf); temp _p (offset_val k buf); temp _state (vs stv);
           gvars gv; temp _r r; temp _b b]
  (SEPx (MSEP shr shs r buf m0 fx m1 a xs F))).

(** At a [break] in the chain: the iteration's result [rr] is [RCont m']. *)
Definition BRKM (shr shs : share) (r b buf : val) (m0 : st) (fx : fixed) (gv : globals)
    (F : mpred) (k : Z) (rr : res) (a : Z) (xs : list Z) : environ -> mpred :=
  EX m' : st,
  PROPx [rr = RCont m']
  (LOCALx [temp _p (offset_val k buf); temp _state (vs (sst_code (s_q m')));
           gvars gv; temp _r r; temp _b b]
  (SEPx (MSEP shr shs r buf m0 fx m' a xs F))).

(** [Zlength] and [Znth] of a list given by its elements. *)
Ltac zlen :=
  repeat match goal with
  | |- context [Zlength (?x :: ?l)] =>
      let v := eval compute in (Zlength (x :: l)) in change (Zlength (x :: l)) with v
  end.
Ltac nth_lit i l :=
  lazymatch i with
  | 0 => lazymatch l with ?a :: _ => a end
  | _ => lazymatch l with _ :: ?l' => let j := eval compute in (i - 1) in nth_lit j l' end
  end.
Ltac znth_tac :=
  repeat match goal with
  | |- context [Znth ?i (?a :: ?l)] =>
      let v := nth_lit i (a :: l) in change (Znth i (a :: l)) with v
  end.

Ltac m_simpl :=
  try unfold MSEP in *; rl_simpl; cbn [map] in *; zlen.

(** [t = m[i];] *)
Ltac mload :=
  forward; znth_tac;
  try solve [entailer!!; znth_tac; unfold vs; simpl; rewrite ?Int.unsigned_repr by rep_lia;
             rep_lia].

(** ** The buffer in three pieces *)

Lemma fc_prefix n k p :
  field_compatible (tarray tuchar n) [] p -> 0 <= k <= n ->
  field_compatible (tarray tuchar k) [] p.
Proof.
  intros (Hp & Hc & Hsz & Hal & Hn) Hk. destruct p; try contradiction.
  repeat split; auto.
  - simpl in *. rewrite Z.mul_1_l in *. rewrite Z.max_r in * by lia. lia.
  - simpl. apply align_compatible_rec_Tarray. intros j Hj.
    eapply align_compatible_rec_by_value; [reflexivity|]. simpl. apply Z.divide_1_l.
Qed.

Lemma buf_split3 sh n (l : list byte) buf a k :
  field_compatible (tarray tuchar n) [] buf ->
  0 <= a <= k -> k <= n -> Zlength l = n ->
  dat sh (tarray tuchar n) (map Vubyte l) buf =
  (dat sh (tarray tuchar a) (map Vubyte (sublist 0 a l)) buf *
   (dat sh (tarray tuchar (k - a)) (map Vubyte (sublist a k l)) (offset_val a buf) *
    dat sh (tarray tuchar (n - k)) (map Vubyte (sublist k n l)) (offset_val k buf)))%logic.
Proof.
  intros FC Ha Hk Hl.
  assert (FCk : field_compatible (tarray tuchar k) [] buf) by (apply (fc_prefix n); auto; lia).
  rewrite (split2_data_at_Tarray_tuchar sh n k) by (rewrite ?Zlength_map; lia).
  rewrite (split2_data_at_Tarray_tuchar sh k a)
    by (rewrite ?Zlength_sublist, ?Zlength_map; rewrite ?Zlength_map; lia).
  rewrite !sublist_map. rewrite sublist_sublist by lia. rewrite sublist_sublist by lia.
  rewrite !Z.add_0_r.
  rewrite (field_address0_offset (Tarray tuchar n noattr)) by auto with field_compatible.
  rewrite (field_address0_offset (Tarray tuchar k noattr)) by auto with field_compatible.
  simpl. rewrite !Z.mul_1_l, !Z.add_0_l.
  rewrite sepcon_assoc. reflexivity.
Qed.

(** ** Tactics *)

(** The comparisons with integer constants, without the splitting of
    boolean hypotheses that [zhyps] does. *)
Ltac ihyps :=
  repeat match goal with
  | H : context [Int.unsigned (Int.repr ?x)] |- _ => rewrite (Int.unsigned_repr x) in H by rep_lia
  | H : context [Int.signed (Int.repr ?x)] |- _ => rewrite (Int.signed_repr x) in H by rep_lia
  | H : Int.repr ?a = Int.repr ?b |- _ =>
      apply repr_inj_unsigned in H; [|rep_lia|rep_lia]
  | H : Int.repr ?a <> Int.repr ?b |- _ =>
      let E := fresh in assert (E : a <> b) by (intro; subst; apply H; reflexivity); clear H
  end.

(** Finish the value of a comparison step. *)
Ltac cmp_fin :=
  unfold bool2val; rewrite ?int_eq_repr by rep_lia;
  try match goal with
      | H : context [if ?b then Int.one else _] |- _ =>
          destruct b eqn:?; try discriminate; try contradiction;
          try (exfalso; apply H; reflexivity)
      end;
  ihyps; use_ne;
  repeat match goal with
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  | |- context [zeq ?a ?b] => destruct (zeq a b)
  end;
  try reflexivity; try lia; try contradiction.

(** [.. && m[i] == c && ..]: the first byte has been loaded and compared
    ([b] is the comparison so far); [l] lists the remaining bytes and
    constants.  Each step is
    [if (t) { t' = m[i]; t'' = (t' == c); } else t'' = 0;]. *)
Ltac cmp_steps b l :=
  lazymatch l with
  | nil => idtac
  | (?x, ?c) :: ?l' =>
      repeat (apply -> seq_assoc);
      lazymatch goal with
      | |- semax _ _ (Ssequence (Sifthenelse _ (Ssequence (Sset _ _) (Sset ?t _)) (Sset ?t _)) _) _ =>
          fif t (Vint (if (b && (x =? c))%bool then Int.one else Int.zero))
      | |- semax _ _ (Sifthenelse _ (Ssequence (Sset _ _) (Sset ?t _)) (Sset ?t _)) _ =>
          fif t (Vint (if (b && (x =? c))%bool then Int.one else Int.zero))
      end;
      [ mload; forward; entailer!!; cmp_fin
      | forward; entailer!!; cmp_fin
      | cmp_steps (b && (x =? c))%bool l' ]
  end.

(** [x0 = c0 /\ ..] from a true comparison chain; then the method is known. *)
Ltac m_pos :=
  repeat match goal with H : _ = false |- _ => clear H end;
  zhyps; subst; unfold mres;
  match goal with |- context [method_of ?l] =>
    let v := eval vm_compute in (method_of l) in change (method_of l) with v
  end;
  reflexivity.

(** No name matches: for each name, the lengths differ, or a comparison
    that failed would have succeeded. *)
Ltac no_method :=
  apply method_of_none;
  let nm := fresh "nm" in let v := fresh "v" in let Hin := fresh "Hin" in let E := fresh "E" in
  intros nm v Hin E; rewrite methods_eq in Hin; cbn [In] in Hin;
  repeat (destruct Hin as [Hin|Hin];
          [ injection Hin as <- _;
            first [ discriminate E
                  | injection E; intros; subst;
                    first [ lia | congruence
                          | match goal with H : ?b = false |- _ =>
                              is_cbool b; vm_compute in H; discriminate H end ] ]
          | ]);
  contradiction.

(** A marker for the result [rr] of this iteration, for the tactics. *)
Definition RRM (rr : res) : Prop := True.

Ltac m_norm :=
  unfold M_GET, M_HEAD, M_POST, M_PUT, M_DELETE, M_MKCOL, M_COPY, M_MOVE, M_OPTIONS,
         M_PROPFIND, M_PROPPATCH, M_LOCK, M_UNLOCK, M_PATCH, M_TRACE, M_CONNECT;
  repeat match goal with
  | |- context [Int.signed (Int.repr ?x)] =>
      is_znum x;
      let v := eval compute in (Int.signed (Int.repr x)) in
      change (Int.signed (Int.repr x)) with v
  end.

(** [break] after a method has been recognised and stored: fields [m']. *)
Ltac mcont m' :=
  lazymatch goal with HR : RRM ?rr |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : rr = RCont m') by m_pos;
    repeat forward;
    unfold BRKM; Exists m'; m_simpl; m_norm;
    entailer!!
  end.

(** [break] with no method recognised. *)
Ltac mcont_none :=
  lazymatch goal with HR : RRM (mres ?m1 ?l) |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : mres m1 l = RCont (set_q m1 QSpUri)) by (apply mres_none; ihyps; no_method);
    repeat forward;
    unfold BRKM; Exists (set_q m1 QSpUri); m_simpl; m_norm;
    entailer!!
  end.

Lemma sameblock_buf p k a : isptr p -> is_true (sameblock (offset_val k p) (offset_val a p)).
Proof.
  intro H. destruct p; try contradiction. simpl. destruct (peq b b); [reflexivity | congruence].
Qed.

(** The value of [p - m == L]. *)
Lemma len_test n buf k a L :
  field_compatible (tarray tuchar n) [] buf -> 0 <= a <= k -> k <= n -> 0 <= L <= 100 ->
  match
    both_long (fun n1 n2 : int64 => Some (bool2val (Int64.eq n1 n2)))
      sem_cast_pointer (sem_cast_i2l Signed)
      (force_val (sem_sub_pp tuchar (offset_val k buf) (offset_val a buf)))
      (Vint (Int.repr L))
  with
  | Some v' => v'
  | None => Vundef
  end = bool2val (k - a =? L).
Proof.
  intros FC Ha Hk HL. pose proof (array_len_fits _ _ FC) as Hn.
  rewrite (sub_buf n) by auto. simpl.
  rewrite Int.signed_repr by rep_lia. rewrite int64_eq_repr by rep_lia. reflexivity.
Qed.

(** The end of a branch of the chain with no method recognised. *)
Ltac mjoin_none :=
  lazymatch goal with HR : RRM (mres ?m1 ?l) |- _ =>
    let Hn := fresh "Hn" in
    assert (Hn : method_of l = None) by (ihyps; no_method);
    try forward;
    unfold PREMP; m_simpl; entailer!!
  end.

(** [break] when [method_of l = None] is a hypothesis. *)
Ltac mcont_hn :=
  lazymatch goal with HR : RRM (mres ?m1 ?l), Hn : method_of ?l = None |- _ =>
    let Hs := fresh "Hs" in
    assert (Hs : mres m1 l = RCont (set_q m1 QSpUri)) by (apply mres_none; exact Hn);
    repeat forward;
    unfold BRKM; Exists (set_q m1 QSpUri); m_simpl; m_norm;
    entailer!!
  end.

(** Case split on the comparison whose value the newest temporary holds. *)
Ltac split_cmp E :=
  lazymatch goal with
  | |- semax _ (PROPx _ (LOCALx (temp _ (Vint (if ?bb then Int.one else Int.zero)) :: _) _)) _ _ =>
      destruct bb eqn:E
  end.

(** A branch of an [if] on a known condition that is not taken. *)
Ltac dead_branch :=
  exfalso;
  first [ contradiction | discriminate
        | match goal with H : _ |- _ => solve [inversion H | apply H; reflexivity] end ].

(** To the join after an [if] without [break]: state [PREMP]. *)
Ltac to_premp := unfold PREMP; m_simpl; m_norm; entailer!!.

(** Two [SEP] lists with the same content after a common part. *)
Lemma sep_swap (P : list Prop) (Q : list localdef) (L R1 R2 : list mpred) :
  fold_right_sepcon R1 = fold_right_sepcon R2 ->
  PROPx P (LOCALx Q (SEPx (L ++ R1))) = PROPx P (LOCALx Q (SEPx (L ++ R2))).
Proof.
  intro H. unfold PROPx, LOCALx, SEPx. extensionality rho.
  rewrite !fold_right_sepcon_app, H. reflexivity.
Qed.
