(** * An independent request parser and its contract (BK04–BK07)

    [indep] is a conservative HTTP/1.1 request parser written for this
    file: it does not call [Exec] (the executable reference reader) or
    any function defined from it.  Its modules are proved against the
    relations of Spec.v only, and the contract follows from those local
    facts through ContractEvidence.v's composition.

    - [get_line], [parse_rl], [fields_loop], [head3]: the head (CRLF lines
      only, request line split on SP and checked against the grammar,
      one field line at a time); [body3]: no Transfer-Encoding, no
      CONNECT, at most one all-digit Content-Length; [indep]: the
      composition with the checks between head and body.  Modules return
      [r3]: a result, "need more" or "bad".
    - BK05 [pline_strict], [parse_rl_sound], [fields_sound], [head_sound],
      [body_sound]: local semantic evidence ([Head strict],
      [ReqBody strict]).
    - BK06 [indep_stable], [indep_wellformed]: with three-valued modules
      the composition keeps acceptance and refusal under more input;
      [mod_run_not_stable]: the option-valued composition of
      ContractEvidence.v refuses a prefix of an input it accepts.
    - BK07 [indep_contract], [indep_trace]: the contract, for every upper
      bound, with no premise; so every profile covers [indep].
    - BL02 [indep_cps], [indep_wfplus]: the consumed prefix suffices,
      from the cut lemmas [get_line_cut], [fields_cut], [head_cut],
      [body_cut].
    - BK04: scripts/check-indep.py checks, on the proof terms, that the
      parser and its local evidence reach only Bytes, Abnf, Grammar,
      Viable, Spec, and that [indep_contract] reaches no coverage
      statement. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
From FvHttp Require ImplContract ContractEvidence ParserSpace SpecStructure Stream Coverage CloseCoverage BehaviourOrder PrefixSufficient.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** The parser (no use of Exec, Sound or any executable reading of Spec) *)

Inductive lres := Got (c rest : bytes) | LNeed | LBad.

(** A line ends in CR LF; a bare CR or a bare LF is refused. *)
Fixpoint get_line (x : bytes) : lres :=
  match x with
  | [] => LNeed
  | b :: x' =>
      if byte_eqb b LF then LBad
      else if byte_eqb b CR then
        match x' with
        | [] => LNeed
        | b2 :: x'' => if byte_eqb b2 LF then Got [] x'' else LBad
        end
      else match get_line x' with Got c r => Got (b :: c) r | o => o end
  end.

Fixpoint split_at (sep : byte) (u : bytes) : option (bytes * bytes) :=
  match u with
  | [] => None
  | b :: u' =>
      if byte_eqb b sep then Some ([], u')
      else match split_at sep u' with Some (a, z) => Some (b :: a, z) | None => None end
  end.

Definition parse_rl (c : bytes) : option reqline :=
  match split_at SP c with
  | Some (m, r1) =>
      match split_at SP r1 with
      | Some (t, v) =>
          if matchb method_r m && matchb request_target t && matchb HTTP_version v
          then Some (m, t, version_of v) else None
      | None => None
      end
  | None => None
  end.

Inductive r3 (A : Type) := Ok3 (a : A) | Need3 | Bad3.
Arguments Ok3 {A} a.
Arguments Need3 {A}.
Arguments Bad3 {A}.

(** The field section: one field line at a time, each checked when read. *)
Fixpoint fields_loop (fuel : nat) (x : bytes) : r3 (list field * bytes) :=
  match fuel with
  | 0 => Need3
  | S f =>
      match get_line x with
      | LNeed => Need3
      | LBad => Bad3
      | Got [] r => Ok3 ([], r)
      | Got l r =>
          match split_at COLON l with
          | Some (n, v) =>
              if matchb field_name n && matchb field_line_rest v then
                match fields_loop f r with
                | Ok3 (fs, r') => Ok3 ((n, trim v) :: fs, r')
                | Need3 => Need3
                | Bad3 => Bad3
                end
              else Bad3
          | None => Bad3
          end
      end
  end.

Definition head3 (x : bytes) : r3 (reqline * list field * bytes) :=
  match get_line x with
  | LNeed => Need3
  | LBad => Bad3
  | Got c x1 =>
      match parse_rl c with
      | None => Bad3
      | Some rl =>
          match fields_loop (S (length x1)) x1 with
          | Ok3 (fs, x') => Ok3 (rl, fs, x')
          | Need3 => Need3
          | Bad3 => Bad3
          end
      end
  end.

Fixpoint lookup (name : bytes) (fs : list field) : list bytes :=
  match fs with
  | [] => []
  | (n, v) :: fs' => if bytes_eqb (lower n) name then v :: lookup name fs' else lookup name fs'
  end.

Definition all_digits (v : bytes) : bool := negb (is_nil v) && forallb is_digit_s v.

(** No Transfer-Encoding; at most one Content-Length line, digits only;
    CONNECT refused. *)
Definition body3 (m : bytes) (minor : nat) (fs : list field) (x : bytes) : r3 (bytes * list field * bytes * bool) :=
  if bytes_eqb m s_CONNECT then Bad3 else
  match lookup s_transfer_encoding fs with
  | _ :: _ => Bad3
  | [] =>
      match lookup s_content_length fs with
      | [] => Ok3 ([], [], x, false)
      | [v] =>
          if all_digits v && matchb content_length v then
            if decimal_value v <=? length x then Ok3 (firstn (decimal_value v) x, [], skipn (decimal_value v) x, false)
            else Need3
          else Bad3
      | _ => Bad3
      end
  end.

Definition indep (x : bytes) : outcome :=
  match head3 x with
  | Need3 => ONeedMore
  | Bad3 => OReject 400
  | Ok3 ((m, t, (maj, minor)), fs, x1) =>
      if (maj =? 1) && target_ok strict m t && host_ok minor fs && conn_noctl fs then
        match body3 m minor fs x1 with
        | Ok3 (b, tr, x', f) => OAccept (mkRequest m t (maj, minor) fs b tr) x' (f || negb (persistent minor fs))
        | Need3 => ONeedMore
        | Bad3 => OReject 400
        end
      else OReject 400
  end.

(** ** BK05: local semantic evidence, against Spec's relations only *)

Lemma get_line_shape x c r :
  get_line x = Got c r -> x = c ++ CR :: LF :: r /\ forallb (fun b => negb (byte_eqb b LF)) c = true.
Proof.
  revert c r. induction x as [|b x IH]; intros c r H; cbn in H; [discriminate|].
  destruct (byte_eqb b LF) eqn:BL; [discriminate|].
  destruct (byte_eqb b CR) eqn:BC.
  - apply byte_eqb_eq in BC as ->. destruct x as [|b2 x]; [discriminate|].
    destruct (byte_eqb b2 LF) eqn:B2; [|discriminate]. apply byte_eqb_eq in B2 as ->.
    injection H as <- <-. split; reflexivity.
  - destruct (get_line x) as [c' r'| |] eqn:E; try discriminate. injection H as <- <-.
    destruct (IH _ _ eq_refl) as [-> F]. split; [reflexivity|]. cbn. rewrite BL, F. reflexivity.
Qed.

Lemma split_lf_app c z : forallb (fun b => negb (byte_eqb b LF)) c = true -> split_lf (c ++ LF :: z) = Some (c, z).
Proof.
  induction c as [|b c IH]; intros H; [reflexivity|]. cbn in H |- *. apply andb_true_iff in H as [Hb H].
  apply negb_true_iff in Hb. rewrite Hb, (IH H). reflexivity.
Qed.

Lemma strip_cr_snoc c : strip_cr (c ++ [CR]) = Some c.
Proof. unfold strip_cr. rewrite rev_app_distr. cbn. rewrite rev_involutive. reflexivity. Qed.

Lemma pline_strict pos x c r : get_line x = Got c r -> pline strict pos x = LOk c r.
Proof.
  intros H. destruct (get_line_shape _ _ _ H) as [-> F].
  assert (L : bare_lf strict pos = false) by (destruct pos; reflexivity).
  assert (C : bare_cr strict pos = false) by (destruct pos; reflexivity).
  unfold pline. rewrite L, C, line_nocr. unfold next_line.
  replace (c ++ CR :: LF :: r) with ((c ++ [CR]) ++ LF :: r) by (rewrite <- app_assoc; reflexivity).
  rewrite split_lf_app, strip_cr_snoc; [reflexivity|]. rewrite forallb_app, F. reflexivity.
Qed.

Lemma split_at_shape s u a z : split_at s u = Some (a, z) -> u = a ++ s :: z.
Proof.
  revert a z. induction u as [|b u IH]; intros a z H; cbn in H; [discriminate|].
  destruct (byte_eqb b s) eqn:B.
  - apply byte_eqb_eq in B as ->. injection H as <- <-. reflexivity.
  - destruct (split_at s u) as [[a' z']|] eqn:E; [|discriminate]. injection H as <- <-.
    rewrite (IH _ _ eq_refl). reflexivity.
Qed.

Lemma parse_rl_sound c rl : parse_rl c = Some rl -> ReqLine strict c rl.
Proof.
  unfold parse_rl. destruct (split_at SP c) as [[m r1]|] eqn:E1; [|discriminate].
  destruct (split_at SP r1) as [[t v]|] eqn:E2; [|discriminate].
  destruct (matchb method_r m) eqn:M; [|discriminate]. destruct (matchb request_target t) eqn:T; [|discriminate].
  destruct (matchb HTTP_version v) eqn:V; [|discriminate]. cbn. intros H. injection H as <-.
  rewrite (split_at_shape _ _ _ _ E1), (split_at_shape _ _ _ _ E2).
  apply RL_strict; apply matchb_spec; assumption.
Qed.

Lemma flush_strict n v : matchb field_line_rest v = true -> flush strict PFields (Some (n, v)) = Some [(n, trim v)].
Proof. intros H. unfold flush, fvalue, frule. cbn [nul_sp ctl_ok nul_sp_fields ctl_fields strict]. rewrite H. reflexivity. Qed.

Lemma fields_sound f : forall x fs x', fields_loop f x = Ok3 (fs, x') ->
  forall cur first o, flush strict PFields cur = Some o -> Fields strict PFields cur first x (o ++ fs) x'.
Proof.
  induction f as [|f IH]; intros x fs x' H cur first o Fo; cbn [fields_loop] in H; [discriminate|].
  destruct (get_line x) as [l r| |] eqn:G; try discriminate.
  pose proof (pline_strict PFields _ _ _ G) as P.
  destruct l as [|b l].
  - injection H as <- <-. rewrite app_nil_r. exact (F_end _ _ _ _ _ _ _ P Fo).
  - destruct (split_at COLON (b :: l)) as [[n v]|] eqn:S; [|discriminate].
    destruct (matchb field_name n) eqn:Nm; [|discriminate]. destruct (matchb field_line_rest v) eqn:Vr; [|discriminate].
    cbn [andb] in H. destruct (fields_loop f r) as [[fs' r']| |] eqn:E; try discriminate. injection H as <- <-.
    rewrite (split_at_shape _ _ _ _ S) in P.
    pose proof (IH _ _ _ E (Some (n, v)) false _ (flush_strict n v Vr)) as HF.
    change (o ++ (n, trim v) :: fs') with (o ++ [(n, trim v)] ++ fs').
    eapply F_field; [exact P|apply matchb_spec; exact Nm|exact Fo|exact HF].
Qed.

Theorem head_sound x rl fs x1 : head3 x = Ok3 (rl, fs, x1) -> Head strict x rl fs x1.
Proof.
  unfold head3. destruct (get_line x) as [c r| |] eqn:G; try discriminate.
  destruct (parse_rl c) as [rl0|] eqn:Pr; [|discriminate].
  destruct (fields_loop (S (length r)) r) as [[fs0 r0]| |] eqn:F; try discriminate. intros H. injection H as <- <- <-.
  eapply H_start; [exact (pline_strict PStart _ _ _ G)|exact (parse_rl_sound _ _ Pr)|].
  exact (fields_sound _ _ _ _ F None true [] eq_refl).
Qed.

Lemma lookup_fv name fs : lookup name fs = field_values name fs.
Proof.
  induction fs as [|[n v] fs IH]; [reflexivity|]. unfold field_values in *. cbn [lookup filter fst].
  destruct (bytes_eqb (lower n) name); cbn [map snd]; rewrite IH; reflexivity.
Qed.

Lemma digit_not_comma b : is_digit_s b = true -> byte_eqb b COMMA = false.
Proof. destruct b; vm_compute; congruence. Qed.

Lemma digit_not_ws b : is_digit_s b = true -> is_sp_htab b = false.
Proof. destruct b; vm_compute; congruence. Qed.

Lemma split_on_none c u : forallb (fun b => negb (byte_eqb b c)) u = true -> split_on c u = [u].
Proof.
  induction u as [|b u IH]; intros H; [reflexivity|]. cbn in H |- *. apply andb_true_iff in H as [Hb H].
  apply negb_true_iff in Hb. rewrite Hb, (IH H). reflexivity.
Qed.

Lemma ltrim_id u : forallb (fun b => negb (is_sp_htab b)) u = true -> ltrim u = u.
Proof. destruct u as [|b u]; intros H; [reflexivity|]. cbn in H |- *. apply andb_true_iff in H as [Hb _]. apply negb_true_iff in Hb. rewrite Hb. reflexivity. Qed.

Lemma trim_id u : forallb (fun b => negb (is_sp_htab b)) u = true -> trim u = u.
Proof.
  intros H. unfold trim, rtrim. rewrite (ltrim_id u H), ltrim_id, rev_involutive; [reflexivity|].
  rewrite forallb_forall in H |- *. intros b Hb. apply H, in_rev, Hb.
Qed.

Lemma digits_pieces v : all_digits v = true -> cl_pieces [v] = [v] /\ cl_elems [v] = [v].
Proof.
  unfold all_digits. intros H. apply andb_true_iff in H as [Nn D].
  assert (C : forallb (fun b => negb (byte_eqb b COMMA)) v = true).
  { rewrite forallb_forall in D |- *. intros b Hb. rewrite (digit_not_comma _ (D b Hb)). reflexivity. }
  assert (W : forallb (fun b => negb (is_sp_htab b)) v = true).
  { rewrite forallb_forall in D |- *. intros b Hb. rewrite (digit_not_ws _ (D b Hb)). reflexivity. }
  unfold cl_elems, cl_pieces. cbn [flat_map]. rewrite (split_on_none _ _ C). cbn. rewrite (trim_id _ W), Nn. split; reflexivity.
Qed.

Theorem body_sound m minor fs x b tr x' f :
  body3 m minor fs x = Ok3 (b, tr, x', f) -> ReqBody strict m minor fs x b tr x' f.
Proof.
  unfold body3, ReqBody. destruct (bytes_eqb m s_CONNECT); [discriminate|].
  rewrite !lookup_fv. destruct (field_values s_transfer_encoding fs) eqn:Te; [|discriminate].
  destruct (field_values s_content_length fs) as [|v [|v' vs]] eqn:Cl; try discriminate.
  - intros H. injection H as <- <- <- <-. apply B_none; assumption.
  - destruct (all_digits v) eqn:Ad; [|discriminate]. destruct (matchb content_length v) eqn:Mc; [|discriminate].
    cbn [andb]. destruct (decimal_value v <=? length x) eqn:Le; [|discriminate].
    intros H. injection H as <- <- <- <-. apply Nat.leb_le in Le.
    destruct (digits_pieces v Ad) as [Pc Ec].
    eapply (B_length strict minor fs x (decimal_value v)).
    + exact Te.
    + rewrite Cl, Ec. discriminate.
    + rewrite Cl, Ec. constructor; [apply matchb_spec; exact Mc|constructor].
    + rewrite Cl, Ec. constructor; [reflexivity|constructor].
    + rewrite Cl, Pc. cbn. lia.
    + symmetry. apply firstn_skipn.
    + apply firstn_length_le. exact Le.
Qed.

(** ** BK07: the contract, from the local evidence and the composition *)

Definition indep_mod : ContractEvidence.ModImpl :=
  ContractEvidence.mkMod
    (fun x => match head3 x with Ok3 (rl, fs, x1) => Some (rl, fs, x1, strict) | _ => None end)
    (fun m minor fs x => match body3 m minor fs x with Ok3 (b, tr, x', f) => Some (b, tr, x', f, strict) | _ => None end)
    strict.

Lemma indep_head_sound : ContractEvidence.HeadSound (ContractEvidence.mi_head indep_mod).
Proof.
  intros x rl fs x1 d. cbn. destruct (head3 x) as [[[rl0 fs0] x0]| |] eqn:E; try discriminate.
  intros H. injection H as <- <- <- <-. exact (head_sound _ _ _ _ E).
Qed.

Lemma indep_body_sound : ContractEvidence.BodySound (ContractEvidence.mi_body indep_mod).
Proof.
  intros m minor fs x1 b tr x' f d. cbn. destruct (body3 m minor fs x1) as [[[[b0 tr0] x0] f0]| |] eqn:E; try discriminate.
  intros H. injection H as <- <- <- <- <-. exact (body_sound _ _ _ _ _ _ _ _ E).
Qed.

Lemma indep_head_bound b : ContractEvidence.HeadBound (ContractEvidence.mi_head indep_mod) b.
Proof.
  intros x rl fs x1 d. cbn. destruct (head3 x) as [[[rl0 fs0] x0]| |]; try discriminate.
  intros H. injection H as _ _ _ <-. intros i _. apply ContractEvidence.strict_below.
Qed.

Lemma indep_body_bound b : ContractEvidence.BodyBound (ContractEvidence.mi_body indep_mod) b.
Proof.
  intros m minor fs x1 o d. cbn. destruct (body3 m minor fs x1) as [[[[b0 tr0] x0] f0]| |]; try discriminate.
  intros H. injection H as _ <-. intros i _. apply ContractEvidence.strict_below.
Qed.

Theorem indep_mod_contract b : ImplContract.Contract ImplContract.all_inputs (ContractEvidence.mod_run indep_mod) b.
Proof.
  apply ContractEvidence.mod_contract.
  - exact indep_head_sound.
  - exact indep_body_sound.
  - apply indep_head_bound.
  - apply indep_body_bound.
  - intros i _. apply ContractEvidence.strict_below.
Qed.

(** A parser that accepts only where another accepts, with the same
    result, inherits its contract. *)
Lemma contract_same_accepts D (I J : Coverage.parser) b :
  (forall x r rest c, J x = OAccept r rest c -> I x = OAccept r rest c) ->
  ImplContract.Contract D I b -> ImplContract.Contract D J b.
Proof.
  intros H (f & R & B). exists f. split; [|exact B].
  intros x r rest c Dx E. exact (R x r rest c Dx (H _ _ _ _ E)).
Qed.

Lemma indep_accepts x r rest c : indep x = OAccept r rest c -> ContractEvidence.mod_run indep_mod x = OAccept r rest c.
Proof.
  unfold indep, ContractEvidence.mod_run. cbn [indep_mod ContractEvidence.mi_head ContractEvidence.mi_body ContractEvidence.mi_check].
  destruct (head3 x) as [[[[[m t] [maj minor]] fs] x1]| |]; try discriminate.
  destruct ((maj =? 1) && target_ok strict m t && host_ok minor fs && conn_noctl fs); [|discriminate].
  destruct (body3 m minor fs x1) as [[[[b tr] x'] f]| |]; try discriminate. auto.
Qed.

(** BK07: the contract of [indep] for every upper bound, hence (taking
    [b := strict]) coverage by every profile. *)
Theorem indep_contract b : ImplContract.Contract ImplContract.all_inputs indep b.
Proof. exact (contract_same_accepts _ _ _ b indep_accepts (indep_mod_contract b)). Qed.

(** Every profile covers [indep], on connections too (the traces of
    CloseCoverage.v): the contract is a premise-free theorem here. *)
Corollary indep_trace t : CloseCoverage.TraceCoverage indep t.
Proof. exact (ImplContract.contract_confirmed indep t t (indep_contract t) (BehaviourOrder.accept_le_refl t)). Qed.

(** ** BK06: interfaces, intermediate states and failures

    The composition of ContractEvidence.v ([mod_run]) has modules that
    return [option]: an incomplete input and an invalid one are both
    [None], and both become 400.  So it refuses a prefix of an input it
    accepts ([mod_run_not_stable]).  [indep] keeps the three outcomes
    apart ([r3]): [Need3] waits, [Bad3] refuses, and a module refuses only
    on what it has read.  [indep_stable]: acceptance and refusal survive
    more input. *)

Lemma get_line_app x y c r : get_line x = Got c r -> get_line (x ++ y) = Got c (r ++ y).
Proof.
  revert c r. induction x as [|b x IH]; intros c r H; cbn in H |- *; [discriminate|].
  destruct (byte_eqb b LF); [discriminate|]. destruct (byte_eqb b CR).
  - destruct x as [|b2 x]; [discriminate|]. cbn. destruct (byte_eqb b2 LF); [|discriminate].
    injection H as <- <-. reflexivity.
  - destruct (get_line x) as [c' r'| |] eqn:E; try discriminate. injection H as <- <-.
    rewrite (IH _ _ eq_refl). reflexivity.
Qed.

Lemma get_line_bad x y : get_line x = LBad -> get_line (x ++ y) = LBad.
Proof.
  induction x as [|b x IH]; intros H; cbn in H |- *; [discriminate|].
  destruct (byte_eqb b LF); [reflexivity|]. destruct (byte_eqb b CR).
  - destruct x as [|b2 x]; [discriminate|]. cbn. destruct (byte_eqb b2 LF); [discriminate|reflexivity].
  - destruct (get_line x) eqn:E; try discriminate. rewrite (IH eq_refl). reflexivity.
Qed.

Lemma fields_app f : forall x y f' fs r, f <= f' ->
  (fields_loop f x = Ok3 (fs, r) -> fields_loop f' (x ++ y) = Ok3 (fs, r ++ y)) /\
  (fields_loop f x = Bad3 -> fields_loop f' (x ++ y) = Bad3).
Proof.
  induction f as [|f IH]; intros x y f' fs r Le; cbn [fields_loop]; [split; discriminate|].
  destruct f' as [|f']; [lia|]. cbn [fields_loop].
  destruct (get_line x) as [l r0| |] eqn:G.
  - rewrite (get_line_app _ y _ _ G). destruct l as [|b l].
    + split; [intros H; injection H as <- <-; reflexivity|discriminate].
    + destruct (split_at COLON (b :: l)) as [[n v]|]; [|split; [discriminate|reflexivity]].
      destruct (matchb field_name n && matchb field_line_rest v); [|split; [discriminate|reflexivity]].
      split.
      * destruct (fields_loop f r0) as [[fs' r']| |] eqn:E; try discriminate. intros H. injection H as <- <-.
        rewrite (proj1 (IH r0 y f' fs' r' ltac:(lia)) E). reflexivity.
      * destruct (fields_loop f r0) as [[fs' r']| |] eqn:E; try discriminate. intros _.
        rewrite (proj2 (IH r0 y f' fs r ltac:(lia)) E). reflexivity.
  - split; discriminate.
  - rewrite (get_line_bad _ y G). split; [discriminate|reflexivity].
Qed.

Lemma head_app x y rl fs x1 : head3 x = Ok3 (rl, fs, x1) -> head3 (x ++ y) = Ok3 (rl, fs, x1 ++ y).
Proof.
  unfold head3. destruct (get_line x) as [c r| |] eqn:G; try discriminate. rewrite (get_line_app _ y _ _ G).
  destruct (parse_rl c); [|discriminate].
  destruct (fields_loop (S (length r)) r) as [[fs0 r1]| |] eqn:F; try discriminate. intros H. injection H as <- <- <-.
  rewrite (proj1 (fields_app (S (length r)) r y (S (length (r ++ y))) fs0 r1 ltac:(rewrite length_app; lia)) F).
  reflexivity.
Qed.

Lemma head_bad x y : head3 x = Bad3 -> head3 (x ++ y) = Bad3.
Proof.
  unfold head3. destruct (get_line x) as [c r| |] eqn:G; try discriminate.
  - rewrite (get_line_app _ y _ _ G). destruct (parse_rl c); [|reflexivity].
    destruct (fields_loop (S (length r)) r) as [[fs0 r1]| |] eqn:F; try discriminate. intros _.
    rewrite (proj2 (fields_app (S (length r)) r y (S (length (r ++ y))) [] [] ltac:(rewrite length_app; lia)) F).
    reflexivity.
  - intros _. rewrite (get_line_bad _ y G). reflexivity.
Qed.

Lemma body_app m minor fs x y b tr x' f :
  body3 m minor fs x = Ok3 (b, tr, x', f) -> body3 m minor fs (x ++ y) = Ok3 (b, tr, x' ++ y, f).
Proof.
  unfold body3. destruct (bytes_eqb m s_CONNECT); [discriminate|]. destruct (lookup s_transfer_encoding fs); [|discriminate].
  destruct (lookup s_content_length fs) as [|v [|v' vs]]; try discriminate.
  - intros H. injection H as <- <- <- <-. reflexivity.
  - destruct (all_digits v && matchb content_length v); [|discriminate].
    destruct (decimal_value v <=? length x) eqn:Le; [|discriminate]. intros H. injection H as <- <- <- <-.
    apply Nat.leb_le in Le. replace (decimal_value v <=? length (x ++ y)) with true
      by (symmetry; apply Nat.leb_le; rewrite length_app; lia).
    rewrite firstn_app, skipn_app. replace (decimal_value v - length x) with 0 by lia. cbn. rewrite !app_nil_r. reflexivity.
Qed.

Lemma body_bad m minor fs x y : body3 m minor fs x = Bad3 -> body3 m minor fs (x ++ y) = Bad3.
Proof.
  unfold body3. destruct (bytes_eqb m s_CONNECT); [reflexivity|]. destruct (lookup s_transfer_encoding fs); [|reflexivity].
  destruct (lookup s_content_length fs) as [|v [|v' vs]]; try discriminate; [|reflexivity].
  destruct (all_digits v && matchb content_length v); [|reflexivity].
  destruct (decimal_value v <=? length x); discriminate.
Qed.

Theorem indep_stable : ParserSpace.Stable indep.
Proof.
  split.
  - intros x y r rest c. unfold indep. destruct (head3 x) as [[[[[m t] [maj minor]] fs] x1]| |] eqn:H; try discriminate.
    rewrite (head_app _ y _ _ _ H).
    destruct ((maj =? 1) && target_ok strict m t && host_ok minor fs && conn_noctl fs); [|discriminate].
    destruct (body3 m minor fs x1) as [[[[b tr] x'] f]| |] eqn:Bd; try discriminate.
    rewrite (body_app _ _ _ _ y _ _ _ _ Bd). intros E. injection E as <- <- <-. reflexivity.
  - intros x y s. unfold indep. destruct (head3 x) as [[[[[m t] [maj minor]] fs] x1]| |] eqn:H; try discriminate.
    + rewrite (head_app _ y _ _ _ H).
      destruct ((maj =? 1) && target_ok strict m t && host_ok minor fs && conn_noctl fs); [|exact (fun E => E)].
      destruct (body3 m minor fs x1) as [[[[b tr] x'] f]| |] eqn:Bd; try discriminate.
      rewrite (body_bad _ _ _ _ y Bd). exact (fun E => E).
    + rewrite (head_bad _ y H). exact (fun E => E).
Qed.

(** Suffix and progress come with any contract over all inputs: the rest
    of an accept is the reference's rest. *)
Lemma contract_suffix_progress I b :
  ImplContract.Contract ImplContract.all_inputs I b -> ParserSpace.Suffix I /\ ParserSpace.Progress I.
Proof.
  intros (f & R & _). split.
  - intros x r rest c E. destruct (R x r rest c eq_refl E) as (r' & c' & E' & _). exact (SpecStructure.spec_suffix _ _ _ _ _ E').
  - intros x r rest c E. destruct (R x r rest c eq_refl E) as (r' & c' & E' & _). exact (Stream.spec_consumes _ _ _ _ _ E').
Qed.

Theorem indep_wellformed : ParserSpace.WellFormed indep.
Proof.
  destruct (contract_suffix_progress indep strict (indep_contract strict)) as [Su Pr].
  split; [exact Su|split; [exact Pr|exact indep_stable]].
Qed.

Definition s2b (s : String.string) : bytes := String.list_byte_of_string s.
Local Open Scope string_scope.
Definition w_line : bytes := s2b "GET / HTTP/1.1" ++ [CR; LF].
Definition w_host : bytes := s2b "Host: a" ++ [CR; LF; CR; LF].

Theorem mod_run_not_stable :
  ContractEvidence.mod_run indep_mod w_line = OReject 400 /\
  (exists r c, ContractEvidence.mod_run indep_mod (w_line ++ w_host) = OAccept r [] c) /\
  indep w_line = ONeedMore /\
  ~ ParserSpace.Stable (ContractEvidence.mod_run indep_mod).
Proof.
  assert (A : ContractEvidence.mod_run indep_mod w_line = OReject 400) by (vm_compute; reflexivity).
  assert (B : exists r c, ContractEvidence.mod_run indep_mod (w_line ++ w_host) = OAccept r [] c)
    by (do 2 eexists; vm_compute; reflexivity).
  split; [exact A|split; [exact B|split; [vm_compute; reflexivity|]]].
  intros [_ SR]. destruct B as (r & c & E). rewrite (SR _ w_host _ A) in E. discriminate.
Qed.

(** ** BL02: the consumed prefix suffices *)

Lemma get_line_nocr x c r : get_line x = Got c r -> forallb (fun b => negb (byte_eqb b CR)) c = true.
Proof.
  revert c r. induction x as [|b x IH]; intros c r H; cbn in H; [discriminate|].
  destruct (byte_eqb b LF) eqn:BL; [discriminate|].
  destruct (byte_eqb b CR) eqn:BC.
  - destruct x as [|b2 x]; [discriminate|]. destruct (byte_eqb b2 LF); [|discriminate]. injection H as <- <-. reflexivity.
  - destruct (get_line x) as [c' r'| |] eqn:E; try discriminate. injection H as <- <-.
    cbn. rewrite BC, (IH _ _ eq_refl). reflexivity.
Qed.

Lemma get_line_of c r :
  forallb (fun b => negb (byte_eqb b LF)) c = true -> forallb (fun b => negb (byte_eqb b CR)) c = true ->
  get_line (c ++ CR :: LF :: r) = Got c r.
Proof.
  induction c as [|b c IH]; intros L C; [reflexivity|]. cbn in L, C |- *.
  apply andb_true_iff in L as [Lb L]. apply andb_true_iff in C as [Cb C].
  apply negb_true_iff in Lb, Cb. rewrite Lb, Cb, (IH L C). reflexivity.
Qed.

Lemma get_line_cut u z c r : get_line (u ++ z) = Got c r -> forall q, r = q ++ z -> get_line u = Got c q.
Proof.
  intros G q ->. destruct (get_line_shape _ _ _ G) as [E L]. pose proof (get_line_nocr _ _ _ G) as C.
  assert (U : u = c ++ CR :: LF :: q).
  { apply (app_inv_tail z). rewrite E, <- app_assoc. reflexivity. }
  rewrite U. exact (get_line_of _ _ L C).
Qed.

Lemma fields_suffix f : forall x fs r, fields_loop f x = Ok3 (fs, r) -> exists p, x = p ++ r.
Proof.
  induction f as [|f IH]; intros x fs r H; cbn [fields_loop] in H; [discriminate|].
  destruct (get_line x) as [l r1| |] eqn:G; try discriminate. destruct (get_line_shape _ _ _ G) as [E _].
  destruct l as [|b l].
  - injection H as _ <-. exists [CR; LF]. exact E.
  - destruct (split_at COLON (b :: l)) as [[n v]|]; [|discriminate].
    destruct (matchb field_name n && matchb field_line_rest v); [|discriminate].
    destruct (fields_loop f r1) as [[fs' r']| |] eqn:F; try discriminate. injection H as _ <-.
    destruct (IH _ _ _ F) as [p ->]. exists ((b :: l) ++ CR :: LF :: p). rewrite E, <- app_assoc. reflexivity.
Qed.

Lemma fields_fuel f : forall x fs r, fields_loop f x = Ok3 (fs, r) -> fields_loop (S (length x)) x = Ok3 (fs, r).
Proof.
  induction f as [|f IH]; intros x fs r H; [discriminate|]. cbn [fields_loop] in H |- *.
  destruct (get_line x) as [l r1| |] eqn:G; try discriminate. destruct (get_line_shape _ _ _ G) as [E _].
  destruct l as [|b l]; [exact H|].
  destruct (split_at COLON (b :: l)) as [[n v]|]; [|discriminate].
  destruct (matchb field_name n && matchb field_line_rest v); [|discriminate].
  destruct (fields_loop f r1) as [[fs' r']| |] eqn:F; try discriminate.
  assert (Lx : S (length r1) <= length x) by (rewrite E, length_app; cbn; lia).
  pose proof (proj1 (fields_app (S (length r1)) r1 [] (length x) fs' r' Lx) (IH _ _ _ F)) as F'.
  rewrite !app_nil_r in F'. rewrite F'. exact H.
Qed.

Lemma fields_cut f : forall u z fs m, fields_loop f (u ++ z) = Ok3 (fs, m ++ z) -> fields_loop f u = Ok3 (fs, m).
Proof.
  induction f as [|f IH]; intros u z fs m H; cbn [fields_loop] in H |- *; [discriminate|].
  destruct (get_line (u ++ z)) as [l r| |] eqn:G; try discriminate.
  destruct l as [|b l].
  - injection H as <- E. rewrite (get_line_cut _ _ _ _ G m E). reflexivity.
  - destruct (split_at COLON (b :: l)) as [[n v]|] eqn:Sp; [|discriminate].
    destruct (matchb field_name n && matchb field_line_rest v) eqn:Ck; [|discriminate].
    destruct (fields_loop f r) as [[fs' r']| |] eqn:F; try discriminate. injection H as <- ->.
    destruct (fields_suffix _ _ _ _ F) as [p Ep].
    rewrite (get_line_cut _ _ _ _ G (p ++ m) ltac:(rewrite Ep, app_assoc; reflexivity)), Sp, Ck.
    rewrite (IH (p ++ m) z fs' m ltac:(rewrite <- app_assoc, <- Ep; exact F)). reflexivity.
Qed.

Lemma head_cut u z rl fs m : head3 (u ++ z) = Ok3 (rl, fs, m ++ z) -> head3 u = Ok3 (rl, fs, m).
Proof.
  unfold head3. destruct (get_line (u ++ z)) as [c x1| |] eqn:G; try discriminate.
  destruct (parse_rl c) as [rl0|] eqn:Pr; [|discriminate].
  destruct (fields_loop (S (length x1)) x1) as [[fs0 r0]| |] eqn:F; try discriminate. intros H. injection H as <- <- E.
  subst r0. destruct (fields_suffix _ _ _ _ F) as [p Ep].
  rewrite (get_line_cut _ _ _ _ G (p ++ m) ltac:(rewrite Ep, app_assoc; reflexivity)).
  pose proof (fields_cut _ (p ++ m) z fs0 m ltac:(rewrite <- app_assoc, <- Ep; exact F)) as F'.
  rewrite Pr, (fields_fuel _ _ _ _ F'). reflexivity.
Qed.

Lemma body_suffix m minor fs x b tr x' f : body3 m minor fs x = Ok3 (b, tr, x', f) -> exists p, x = p ++ x'.
Proof.
  unfold body3. destruct (bytes_eqb m s_CONNECT); [discriminate|]. destruct (lookup s_transfer_encoding fs); [|discriminate].
  destruct (lookup s_content_length fs) as [|v [|v' vs]]; try discriminate.
  - intros H. injection H as _ _ <- _. exists []. reflexivity.
  - destruct (all_digits v && matchb content_length v); [|discriminate].
    destruct (decimal_value v <=? length x); [|discriminate]. intros H. injection H as _ _ <- _.
    exists (firstn (decimal_value v) x). symmetry. apply firstn_skipn.
Qed.

Lemma body_cut m minor fs u z b tr q f :
  body3 m minor fs (u ++ z) = Ok3 (b, tr, q ++ z, f) -> body3 m minor fs u = Ok3 (b, tr, q, f).
Proof.
  unfold body3. destruct (bytes_eqb m s_CONNECT); [discriminate|]. destruct (lookup s_transfer_encoding fs); [|discriminate].
  destruct (lookup s_content_length fs) as [|v [|v' vs]]; try discriminate.
  - intros H. injection H as <- <- E <-. rewrite (app_inv_tail _ _ _ E). reflexivity.
  - destruct (all_digits v && matchb content_length v); [|discriminate].
    destruct (decimal_value v <=? length (u ++ z)) eqn:Le; [|discriminate]. intros H. injection H as <- <- E <-.
    assert (Ln : decimal_value v <= length u).
    { pose proof (f_equal (@length byte) E) as L. rewrite length_skipn, !length_app in L. apply Nat.leb_le in Le.
      rewrite length_app in Le. lia. }
    rewrite skipn_app in E. replace (decimal_value v - length u) with 0 in E by lia. cbn in E.
    apply app_inv_tail in E. replace (decimal_value v <=? length u) with true by (symmetry; apply Nat.leb_le; exact Ln).
    rewrite firstn_app. replace (decimal_value v - length u) with 0 by lia. cbn. rewrite app_nil_r, E. reflexivity.
Qed.

Theorem indep_cps : PrefixSufficient.ConsumedPrefixSufficient indep.
Proof.
  intros x r rest c u. unfold indep. destruct (head3 x) as [[[[[m t] [maj minor]] fs] x1]| |] eqn:H; try discriminate.
  destruct ((maj =? 1) && target_ok strict m t && host_ok minor fs && conn_noctl fs) eqn:Ck; [|discriminate].
  destruct (body3 m minor fs x1) as [[[[b tr] x'] f]| |] eqn:Bd; try discriminate.
  intros E Hx. injection E as <- <- <-. destruct (body_suffix _ _ _ _ _ _ _ _ Bd) as [p ->]. subst x.
  rewrite (head_cut _ _ _ _ _ H), Ck.
  rewrite (body_cut m minor fs p x' b tr [] f Bd). reflexivity.
Qed.

Theorem indep_wfplus : PrefixSufficient.WellFormedPlus indep.
Proof. split; [exact indep_wellformed|exact indep_cps]. Qed.
