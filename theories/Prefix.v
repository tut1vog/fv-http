(** * Prefix monotonicity of the executable layer: once [spec p] accepts
    or rejects a prefix, more input does not change the verdict (and an
    accepted request keeps its boundary). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Complete Dead.
Import ListNotations.

Definition settled {A} (r : res A) : Prop :=
  match r with Ok _ _ | Err _ => True | _ => False end.

Definition extend {A} (y : bytes) (r : res A) : res A :=
  match r with Ok a x => Ok a (x ++ y) | e => e end.

Lemma settled_map {A B} (f : A -> B) r : settled (res_map f r) -> settled r.
Proof. destruct r; simpl; auto. Qed.

Lemma extend_map {A B} (f : A -> B) y r : extend y (res_map f r) = res_map f (extend y r).
Proof. destruct r; reflexivity. Qed.

Lemma next_line_app_ok b x y c x1 :
  next_line b x = LOk c x1 -> next_line b (x ++ y) = LOk c (x1 ++ y).
Proof.
  unfold next_line. destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  rewrite (split_lf_app _ _ _ _ E). destruct (strip_cr raw); [intros H; inversion H; auto|].
  destruct b; intros H; inversion H; auto.
Qed.

Lemma next_line_app_bad b x y : next_line b x = LBad -> next_line b (x ++ y) = LBad.
Proof.
  unfold next_line. destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  rewrite (split_lf_app _ _ _ _ E). destruct (strip_cr raw); [discriminate|].
  destruct b; [discriminate|reflexivity].
Qed.

Lemma line_app_ok blf bcr x y c x1 :
  line blf bcr x = LOk c x1 -> line blf bcr (x ++ y) = LOk c (x1 ++ y).
Proof.
  unfold line. destruct (next_line blf x) as [c0 x0| |] eqn:E; try discriminate.
  rewrite (next_line_app_ok _ _ _ _ _ E). intros H. injection H as <- <-. reflexivity.
Qed.

Lemma line_app_bad blf bcr x y : line blf bcr x = LBad -> line blf bcr (x ++ y) = LBad.
Proof.
  unfold line. destruct (next_line blf x) as [c0 x0| |] eqn:E; try discriminate.
  rewrite (next_line_app_bad _ _ _ E). reflexivity.
Qed.

Ltac prefix_step E :=
  match goal with
  | E : pline _ _ ?x = LBad |- _ => unfold pline in E |- *; rewrite (line_app_bad _ _ _ _ E); reflexivity
  | E : pline _ _ ?x = LOk _ _ |- _ => unfold pline in E |- *; rewrite (line_app_ok _ _ _ _ _ _ E)
  | E : line _ _ ?x = LBad |- _ => rewrite (line_app_bad _ _ _ _ E); reflexivity
  | E : line _ _ ?x = LOk _ _ |- _ => rewrite (line_app_ok _ _ _ _ _ _ E)
  end.

Lemma skipn_nth_cons {A} n (l : list A) d : n < length l -> skipn n l = nth n l d :: skipn (S n) l.
Proof.
  revert l; induction n as [|n IH]; intros [|a l] H; cbn in H |- *; try lia; [reflexivity|].
  apply IH. lia.
Qed.

Section Prefix.
  Variable p : Profile.

  Lemma fields_loop_prefix pos n : forall m cur first x y, n <= m ->
    settled (fields_loop p pos n cur first x) ->
    fields_loop p pos m cur first (x ++ y) = extend y (fields_loop p pos n cur first x).
  Proof.
    induction n as [|n IH]; intros [|m] cur first x y Hle Hs; [destruct Hs|destruct Hs|lia|].
    cbn [fields_loop] in *.
    destruct (pline p pos x) as [c x1| |] eqn:E; [|prefix_step E|].
    2: { destruct (name_dead x) eqn:D; [|destruct Hs]. exact (fields_loop_dead_app p pos m cur first x y E D). }
    prefix_step E. destruct c as [|b c].
    - destruct (flush p pos cur); reflexivity.
    - destruct (is_sp_htab b).
      + destruct cur as [[n0 r]|].
        * destruct (unfold_obs_fold p pos); [apply IH; auto; lia|reflexivity].
        * destruct (first && consume_ws_lines p); [apply IH; auto; lia|reflexivity].
      + destruct (split_first COLON (b :: c)) as [[n0 r]|]; [|reflexivity].
        destruct (matchb field_name n0).
        * destruct (flush p pos cur); [|reflexivity].
          rewrite extend_map. f_equal. apply IH; [lia|]. eapply settled_map; eauto.
        * destruct (ws_colon_at p pos && ws_name_ok n0); [|reflexivity].
          destruct (flush p pos cur); [|reflexivity].
          rewrite extend_map. f_equal. apply IH; [lia|]. eapply settled_map; eauto.
  Qed.

  Lemma head_loop_prefix n : forall m x y, n <= m ->
    settled (head_loop p n x) -> head_loop p m (x ++ y) = extend y (head_loop p n x).
  Proof.
    induction n as [|n IH]; intros [|m] x y Hle Hs; [destruct Hs|destruct Hs|lia|].
    cbn [head_loop] in *.
    destruct (pline p PStart x) as [c x1| |] eqn:E; [|prefix_step E|].
    2: { destruct (start_dead x) eqn:D; [|destruct Hs]. exact (head_loop_dead_app p m x y E D). }
    prefix_step E. destruct c as [|b c].
    - destruct (skip_leading_empty p); [apply IH; auto; lia|reflexivity].
    - destruct (reqline_exec p (b :: c)); [|reflexivity].
      rewrite extend_map. f_equal. apply fields_loop_prefix; [lia|]. eapply settled_map; eauto.
  Qed.

  Lemma chunk_loop_prefix n : forall m x y, n <= m ->
    settled (chunk_loop p n x) -> chunk_loop p m (x ++ y) = extend y (chunk_loop p n x).
  Proof.
    induction n as [|n IH]; intros [|m] x y Hle Hs; [destruct Hs|destruct Hs|lia|].
    cbn [chunk_loop] in *.
    destruct (line false (bare_cr_chunk p) x) as [c x1| |] eqn:E; [|prefix_step E|].
    2: { destruct (chunk_line_dead x) eqn:D; [|destruct Hs]. exact (chunk_loop_dead_app p m x y E D). }
    prefix_step E. destruct (span is_hexdig c) as [hs ext].
    destruct (negb (matchb chunk_size hs && matchb chunk_ext ext)); [reflexivity|].
    destruct (hex_value hs =? 0).
    - destruct (matchb zeros hs); [|reflexivity].
      rewrite extend_map. f_equal. apply fields_loop_prefix; [lia|]. eapply settled_map; eauto.
    - destruct (length x1 <? hex_value hs + 2) eqn:L.
      { destruct ((hex_value hs <? length x1) && negb (byte_eqb (nth (hex_value hs) x1 x00) CR)) eqn:D;
          [|destruct Hs].
        cbn [extend]. apply andb_true_iff in D as [D1 D2]. apply Nat.ltb_lt in D1.
        destruct (length (x1 ++ y) <? hex_value hs + 2) eqn:L2.
        - rewrite app_nth1 by lia. rewrite D2, andb_true_r.
          replace (hex_value hs <? length (x1 ++ y)) with true
            by (symmetry; apply Nat.ltb_lt; rewrite length_app; lia).
          reflexivity.
        - apply Nat.ltb_ge in L2. rewrite skipn_app, (skipn_nth_cons _ x1 x00 D1). cbn [app].
          apply negb_true_iff in D2. rewrite D2. cbn [andb].
          destruct (skipn (S (hex_value hs)) x1 ++ skipn (hex_value hs - length x1) y) eqn:Er;
            [|reflexivity].
          exfalso. apply (f_equal (@length byte)) in Er.
          rewrite length_app, !length_skipn in Er. rewrite length_app in L2. cbn in Er. lia. }
      apply Nat.ltb_ge in L.
      assert (L2 : (length (x1 ++ y) <? hex_value hs + 2) = false)
        by (apply Nat.ltb_ge; rewrite length_app; lia).
      rewrite L2.
      rewrite skipn_app. replace (hex_value hs - length x1) with 0 by lia. simpl skipn at 2.
      rewrite firstn_app. replace (hex_value hs - length x1) with 0 by lia. simpl firstn at 2.
      rewrite app_nil_r.
      destruct (skipn (hex_value hs) x1) as [|b1 [|b2 x2]]; try destruct Hs.
      simpl. destruct (byte_eqb b1 CR && byte_eqb b2 LF); [|reflexivity].
      rewrite extend_map. f_equal. apply IH; [lia|]. eapply settled_map; eauto.
  Qed.

  Lemma body_exec_prefix fuel fuel' minor fs x y : fuel <= fuel' ->
    settled (body_exec p fuel minor fs x) ->
    body_exec p fuel' minor fs (x ++ y) = extend y (body_exec p fuel minor fs x).
  Proof.
    intros Hle Hs. unfold body_exec in *.
    destruct (field_values s_transfer_encoding fs) as [|e te].
    - destruct (field_values s_content_length fs) as [|e cl]; [reflexivity|].
      destruct (is_nil_list (cl_elems (e :: cl))); [reflexivity|].
      destruct (negb (forallb (matchb content_length) (cl_elems (e :: cl)))); [reflexivity|].
      destruct (negb (forallb _ _)); [reflexivity|].
      destruct (_ && negb (cl_duplicates p)); [reflexivity|].
      destruct (length x <? decimal_value (hd [] (cl_elems (e :: cl)))) eqn:L; [destruct Hs|].
      apply Nat.ltb_ge in L.
      assert (L2 : (length (x ++ y) <? decimal_value (hd [] (cl_elems (e :: cl)))) = false)
        by (apply Nat.ltb_ge; rewrite length_app; lia).
      rewrite L2. simpl. rewrite firstn_app, skipn_app.
      replace (decimal_value (hd [] (cl_elems (e :: cl))) - length x) with 0 by lia.
      simpl. rewrite app_nil_r. reflexivity.
    - destruct (is_nil_list (list_elems (e :: te))); [reflexivity|].
      destruct (negb (forallb _ _)); [reflexivity|].
      destruct (negb (bytes_eqb _ _)); [reflexivity|].
      destruct (_ && negb (te_with_cl p)); [reflexivity|].
      destruct (_ && negb (te_in_http10 p)); [reflexivity|].
      destruct (_ && negb (other_codings p)); [reflexivity|].
      destruct (_ && negb (chunked_params p)); [reflexivity|].
      destruct (_ && negb (comp_params p)); [reflexivity|].
      rewrite extend_map. f_equal. apply chunk_loop_prefix; auto. eapply settled_map; eauto.
  Qed.

  Lemma req_body_exec_prefix fuel fuel' mt minor fs x y : fuel <= fuel' ->
    settled (req_body_exec p fuel mt minor fs x) ->
    req_body_exec p fuel' mt minor fs (x ++ y) = extend y (req_body_exec p fuel mt minor fs x).
  Proof.
    unfold req_body_exec. destruct (bytes_eqb mt s_CONNECT); [|apply body_exec_prefix; assumption].
    intros _ _. unfold framing_exec.
    destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)|];
      repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.
  Qed.

  (** ** The checks before the header section ends *)

  Lemma fields_pre_app pos n : forall m cur first x y, n <= m ->
    exists z, fields_pre p pos m cur first (x ++ y) = fields_pre p pos n cur first x ++ z.
  Proof.
    induction n as [|n IH]; intros [|m] cur first x y Hle; try lia; [eexists; reflexivity|eexists; reflexivity|].
    cbn [fields_pre].
    destruct (pline p pos x) as [c x1| |] eqn:E.
    - unfold pline in E |- *. rewrite (line_app_ok _ _ _ _ _ _ E). destruct c as [|b c]; [exists []; reflexivity|].
      destruct (is_sp_htab b).
      + destruct cur as [[n0 r]|].
        * destruct (unfold_obs_fold p pos); [apply IH; lia|exists []; reflexivity].
        * destruct (first && consume_ws_lines p); [apply IH; lia|exists []; reflexivity].
      + destruct (split_first COLON (b :: c)) as [[n0 r]|]; [|exists []; reflexivity].
        destruct (matchb field_name n0).
        * destruct (flush p pos cur) as [o|]; [|exists []; reflexivity].
          destruct (IH m (Some (n0, r)) false x1 y) as [z ->]; [lia|]. exists z. apply app_assoc.
        * destruct (ws_colon_at p pos && ws_name_ok n0); [|exists []; reflexivity].
          destruct (flush p pos cur) as [o|]; [|exists []; reflexivity].
          destruct (IH m (Some (rtrim n0, r)) false x1 y) as [z ->]; [lia|]. exists z. apply app_assoc.
    - unfold pline in E |- *. rewrite (line_app_bad _ _ _ _ E). exists []. reflexivity.
    - eexists. reflexivity.
  Qed.

  Lemma head_pre_app n : forall m x y rl fs, n <= m -> head_pre p n x = Some (rl, fs) ->
    exists z, head_pre p m (x ++ y) = Some (rl, fs ++ z).
  Proof.
    induction n as [|n IH]; intros [|m] x y rl fs Hle H; try lia; cbn [head_pre] in H |- *; [discriminate|discriminate|].
    destruct (pline p PStart x) as [c x1| |] eqn:E; try discriminate.
    unfold pline in E |- *. rewrite (line_app_ok _ _ _ _ _ _ E). destruct c as [|b c].
    - destruct (skip_leading_empty p); [|discriminate]. apply IH; [lia|exact H].
    - destruct (reqline_exec p (b :: c)); [|discriminate]. injection H as <- <-.
      destruct (fields_pre_app PFields n m None true x1 y) as [z ->]; [lia|]. eauto.
  Qed.

  Lemma fields_pre_settled pos n : forall m cur first x y, n <= m ->
    settled (fields_loop p pos n cur first x) ->
    fields_pre p pos m cur first (x ++ y) = fields_pre p pos n cur first x.
  Proof.
    induction n as [|n IH]; intros [|m] cur first x y Hle Hs; [destruct Hs|destruct Hs|lia|].
    cbn [fields_loop] in Hs. cbn [fields_pre].
    destruct (pline p pos x) as [c x1| |] eqn:E.
    - unfold pline in E |- *. rewrite (line_app_ok _ _ _ _ _ _ E). destruct c as [|b c]; [reflexivity|].
      destruct (is_sp_htab b).
      + destruct cur as [[n0 r]|].
        * destruct (unfold_obs_fold p pos); [apply IH; auto; lia|reflexivity].
        * destruct (first && consume_ws_lines p); [apply IH; auto; lia|reflexivity].
      + destruct (split_first COLON (b :: c)) as [[n0 r]|]; [|reflexivity].
        destruct (matchb field_name n0).
        * destruct (flush p pos cur); [|reflexivity].
          f_equal. apply IH; [lia|]. eapply settled_map; eauto.
        * destruct (ws_colon_at p pos && ws_name_ok n0); [|reflexivity].
          destruct (flush p pos cur); [|reflexivity].
          f_equal. apply IH; [lia|]. eapply settled_map; eauto.
    - unfold pline in E |- *. rewrite (line_app_bad _ _ _ _ E). reflexivity.
    - destruct (name_dead x) eqn:D; [|destruct Hs].
      unfold pline in E |- *. pose proof (line_more_split _ _ _ E) as Hx.
      destruct (line (bare_lf p pos) (bare_cr p pos) (x ++ y)) as [c x1| |] eqn:E'; [|reflexivity|reflexivity].
      destruct (line_app_more _ _ _ _ _ _ Hx E') as (x' & w & Hx' & ->).
      destruct (name_dead_fails x x' w (bare_cr p pos) D Hx') as (b & c & -> & Hsp & Hf). rewrite Hsp.
      destruct (split_first COLON (b :: c)) as [[n0 r]|]; [|reflexivity].
      destruct Hf as [Hm Hw]. rewrite Hm, Hw, andb_false_r. reflexivity.
  Qed.

  Lemma head_pre_settled n : forall m x y, n <= m ->
    settled (head_loop p n x) -> head_pre p m (x ++ y) = head_pre p n x.
  Proof.
    induction n as [|n IH]; intros [|m] x y Hle Hs; [destruct Hs|destruct Hs|lia|].
    cbn [head_loop] in Hs. cbn [head_pre].
    destruct (pline p PStart x) as [c x1| |] eqn:E.
    - unfold pline in E |- *. rewrite (line_app_ok _ _ _ _ _ _ E). destruct c as [|b c].
      + destruct (skip_leading_empty p); [apply IH; auto; lia|reflexivity].
      + destruct (reqline_exec p (b :: c)); [|reflexivity].
        f_equal. f_equal. apply fields_pre_settled; [lia|]. eapply settled_map; eauto.
    - unfold pline in E |- *. rewrite (line_app_bad _ _ _ _ E). reflexivity.
    - destruct (start_dead x) eqn:D; [|destruct Hs].
      unfold pline in E |- *. pose proof (line_more_split _ _ _ E) as Hx.
      destruct (line (bare_lf p PStart) (bare_cr p PStart) (x ++ y)) as [c x1| |] eqn:E'; [|reflexivity|reflexivity].
      destruct (line_app_more _ _ _ _ _ _ Hx E') as (x' & w & Hx' & ->).
      pose proof (start_dead_nonempty x x' w (bare_cr p PStart) D Hx') as Hne.
      destruct (sb (bare_cr p PStart) (x' ++ w)) as [|b c] eqn:Ec; [contradiction|].
      destruct (reqline_exec p (b :: c)) as [rl|] eqn:R; [|reflexivity].
      exfalso. rewrite <- Ec in R. exact (start_dead_content p x x' w _ rl D Hx' (reqline_exec_sound p _ _ R)).
  Qed.

  Lemma early_app n m x y s : n <= m -> early p n x = Some s -> early p m (x ++ y) = Some s.
  Proof.
    unfold early. destruct (head_pre p n x) as [[[[mt t] [maj minor]] fs]|] eqn:H; [|discriminate].
    intros Hle. destruct (head_pre_app _ _ _ y _ _ Hle H) as [z ->].
    destruct (negb (maj =? 1)); [auto|].
    rewrite conn_noctl_app. intros E.
    destruct (negb (target_ok p mt t)); [exact E|]. cbn [orb] in E |- *.
    destruct (host_bad fs) eqn:Hb; [rewrite (host_bad_app _ _ Hb); exact E|].
    destruct (conn_noctl fs); [discriminate|]. cbn. rewrite orb_true_r. exact E.
  Qed.

  Lemma exec_fuel_prefix n m x y : n <= m -> settled (exec_fuel p n x) ->
    exec_fuel p m (x ++ y) = extend y (exec_fuel p n x).
  Proof.
    intros Hle Hs. unfold exec_fuel in *.
    destruct (early p n x) as [s|] eqn:Ee; [rewrite (early_app _ _ _ y _ Hle Ee); reflexivity|].
    assert (Hh : settled (head_loop p n x)).
    { unfold exec_core in Hs. destruct (head_loop p n x); try destruct Hs; exact I. }
    assert (Ee' : early p m (x ++ y) = None).
    { unfold early in *. rewrite (head_pre_settled _ _ _ _ Hle Hh). exact Ee. }
    rewrite Ee'. unfold exec_core in *.
    destruct (head_loop p n x) as [[[[mt tt] [maj minor]] fs] x1| | |] eqn:H; try destruct Hs.
    - rewrite (head_loop_prefix _ _ _ y Hle) by (rewrite H; exact I). rewrite H. simpl.
      destruct (negb (maj =? 1)); [reflexivity|].
      destruct (negb (target_ok p mt tt)); [reflexivity|].
      destruct (negb (host_ok minor fs)); [reflexivity|].
      destruct (negb (conn_noctl fs)); [reflexivity|].
      rewrite extend_map. f_equal. apply req_body_exec_prefix; auto. eapply settled_map; eauto.
    - rewrite (head_loop_prefix _ _ _ y Hle) by (rewrite H; exact I). rewrite H. reflexivity.
  Qed.
End Prefix.

Theorem spec_prefix_accept p x y r rest close :
  spec p x = OAccept r rest close -> spec p (x ++ y) = OAccept r (rest ++ y) close.
Proof.
  unfold spec. intros H.
  destruct (exec_fuel p (S (length x)) x) as [[r0 c0] x0| | |] eqn:E; inversion H; subst.
  rewrite (exec_fuel_prefix p (S (length x)) (S (length (x ++ y))) x y);
    [rewrite E; reflexivity|rewrite length_app; lia|rewrite E; exact I].
Qed.

Theorem spec_prefix_reject p x y s :
  spec p x = OReject s -> spec p (x ++ y) = OReject s.
Proof.
  unfold spec. intros H.
  destruct (exec_fuel p (S (length x)) x) as [[r0 c0] x0| | |] eqn:E; inversion H; subst.
  rewrite (exec_fuel_prefix p (S (length x)) (S (length (x ++ y))) x y);
    [rewrite E; reflexivity|rewrite length_app; lia|rewrite E; exact I].
Qed.
