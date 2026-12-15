(** * nginx 1.31.10 header lines: a byte-level model and its refinement.

    [hstep]/[hrun] transcribe [ngx_http_parse_header_line] from
    src/http/ngx_http_parse.c together with its caller's loop in
    [ngx_http_process_request_headers] (src/http/ngx_http_request.c), on
    the request path with the default configuration:
    underscores_in_headers off, ignore_invalid_headers on, no upstream (so
    the IIS "HTTP/" branch is dead).  The pointers [header_name_start],
    [header_start] and [header_end] are replaced by the bytes they delimit:
    the name and value are accumulated in reverse, and the trailing spaces
    of a value are counted ([HSpAfter]) until they are known to be inner
    spaces.  Hashing and lowercasing only serve lookup and are left out;
    header buffer sizes and max_headers are implementation limits.

    Main results:
    - [ngx_headers_refines]: nginx reads a field section exactly as
      [XFields nginx_hdev p PFields] does, for every profile with bare LF
      and CTLs allowed in fields and NUL not replaced;
    - [ngx_*_needed]: the two deviations (names outside token dropped,
      only SP trimmed) are used;
    - [ngx_value_ctl_rfc], [ngx_cr_run_rfc]: retaining CTLs in values and
      ending a line with CR+ LF are RFC choices (RFC 9110 §5.5, RFC 9112
      §2.2), not deviations. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Facts Deviation NgxChunked.
Import ListNotations.

(** ** The model *)

Inductive hst :=
| HStart
| HName (n : bytes) (inv : bool)                    (* name, reversed *)
| HSpBefore (n : bytes) (inv : bool)
| HValue (n : bytes) (inv : bool) (v : bytes)       (* value, reversed *)
| HSpAfter (n : bytes) (inv : bool) (v : bytes) (k : nat)
| HAlmost (n : bytes) (inv : bool) (v : bytes)
| HHdrAlmost.

Inductive hstep_res := HNext (st : hst) | HLine (n : bytes) (inv : bool) (v : bytes) | HEnd | HInvalid.

Definition hstep (st : hst) (ch : byte) : hstep_res :=
  match st with
  | HStart =>
      if byte_eqb ch CR then HNext HHdrAlmost
      else if byte_eqb ch LF then HEnd
      else if alnum_dash ch then HNext (HName [ch] false)
      else if byte_eqb ch x5f then HNext (HName [ch] true)   (* '_' *)
      else if ctl_or_sp ch || byte_eqb ch COLON then HInvalid
      else HNext (HName [ch] true)
  | HName n inv =>
      if alnum_dash ch then HNext (HName (ch :: n) inv)
      else if byte_eqb ch x5f then HNext (HName (ch :: n) true)
      else if byte_eqb ch COLON then HNext (HSpBefore n inv)
      else if ctl_or_sp ch then HInvalid
      else HNext (HName (ch :: n) true)
  | HSpBefore n inv =>
      if byte_eqb ch SP then HNext (HSpBefore n inv)
      else if byte_eqb ch CR then HNext (HAlmost n inv [])
      else if byte_eqb ch LF then HLine n inv []
      else if byte_eqb ch x00 then HInvalid
      else HNext (HValue n inv [ch])
  | HValue n inv v =>
      if byte_eqb ch SP then HNext (HSpAfter n inv v 1)
      else if byte_eqb ch CR then HNext (HAlmost n inv v)
      else if byte_eqb ch LF then HLine n inv v
      else if byte_eqb ch x00 then HInvalid
      else HNext (HValue n inv (ch :: v))
  | HSpAfter n inv v k =>
      if byte_eqb ch SP then HNext (HSpAfter n inv v (S k))
      else if byte_eqb ch CR then HNext (HAlmost n inv v)
      else if byte_eqb ch LF then HLine n inv v
      else if byte_eqb ch x00 then HInvalid
      else HNext (HValue n inv (ch :: repeat SP k ++ v))
  | HAlmost n inv v =>
      if byte_eqb ch LF then HLine n inv v
      else if byte_eqb ch CR then HNext (HAlmost n inv v)
      else HInvalid
  | HHdrAlmost => if byte_eqb ch LF then HEnd else HInvalid
  end.

Inductive hres := HDone (fs : list field) (rest : bytes) | HErr | HMore.

(** The caller: a line with [invalid_header] set is dropped. *)
Definition emit (inv : bool) (n v : bytes) (o : hres) : hres :=
  if inv then o
  else match o with HDone fs r => HDone ((rev n, rev v) :: fs) r | o => o end.

Fixpoint hrun (fuel : nat) (st : hst) (x : bytes) : hres :=
  match fuel with
  | 0 => HMore
  | S f =>
      match x with
      | [] => HMore
      | ch :: x' =>
          match hstep st ch with
          | HNext st' => hrun f st' x'
          | HLine n inv v => emit inv n v (hrun f HStart x')
          | HEnd => HDone [] x'
          | HInvalid => HErr
          end
      end
  end.

Definition ngx_headers (x : bytes) : hres := hrun (S (length x)) HStart x.

Definition nginx_hdev : HeaderDev := mkHeaderDev true true true false false false.

(** ** Step lemmas, by computation over all bytes *)

Definition name_inv (b : byte) (inv : bool) : bool := if alnum_dash b then inv else true.

Lemma hstep_start b :
  hstep HStart b =
  if byte_eqb b CR then HNext HHdrAlmost
  else if byte_eqb b LF then HEnd
  else if name_byte b then HNext (HName [b] (name_inv b false)) else HInvalid.
Proof. destruct b; reflexivity. Qed.

Lemma hstep_name n inv b :
  hstep (HName n inv) b =
  if byte_eqb b COLON then HNext (HSpBefore n inv)
  else if name_byte b then HNext (HName (b :: n) (name_inv b inv)) else HInvalid.
Proof. destruct inv, b; reflexivity. Qed.

Lemma hstep_almost n inv v b :
  hstep (HAlmost n inv v) b =
  if byte_eqb b LF then HLine n inv v else if byte_eqb b CR then HNext (HAlmost n inv v) else HInvalid.
Proof. reflexivity. Qed.

(** The value phase: [u] is the reversed value read so far, without
    leading SP. *)
Fixpoint lead_sp (u : bytes) : nat :=
  match u with b :: u' => if byte_eqb b SP then S (lead_sp u') else 0 | [] => 0 end.

Definition vstate (n : bytes) (inv : bool) (u : bytes) : hst :=
  match u with
  | [] => HSpBefore n inv
  | b :: _ => if byte_eqb b SP then HSpAfter n inv (ltrim_sp u) (lead_sp u) else HValue n inv u
  end.

Definition vext (u : bytes) (b : byte) : bytes :=
  match u with [] => if byte_eqb b SP then [] else [b] | _ => b :: u end.

Lemma lead_sp_split u : u = repeat SP (lead_sp u) ++ ltrim_sp u.
Proof.
  induction u as [|b u IH]; [reflexivity|]. simpl.
  destruct (byte_eqb b SP) eqn:E; [|reflexivity].
  apply byte_eqb_eq in E. subst. simpl. f_equal. exact IH.
Qed.

Lemma hstep_v n inv u b :
  hstep (vstate n inv u) b =
  if byte_eqb b CR then HNext (HAlmost n inv (ltrim_sp u))
  else if byte_eqb b LF then HLine n inv (ltrim_sp u)
  else if byte_eqb b x00 then HInvalid
  else HNext (vstate n inv (vext u b)).
Proof.
  destruct u as [|c u]; [destruct b; reflexivity|].
  destruct (byte_eqb c SP) eqn:Ec.
  - apply byte_eqb_eq in Ec. subst c.
    destruct b; cbn; try reflexivity; rewrite <- (lead_sp_split u); reflexivity.
  - destruct b; cbn; rewrite ?Ec; reflexivity.
Qed.

Lemma ltrim_sp_snoc w b :
  ltrim_sp (w ++ [b]) = match ltrim_sp w with [] => ltrim_sp [b] | l => l ++ [b] end.
Proof.
  induction w as [|c w IH]; [reflexivity|]. simpl.
  destruct (byte_eqb c SP); [exact IH|reflexivity].
Qed.

Lemma vext_ltrim w b : vext (rev (ltrim_sp w)) b = rev (ltrim_sp (w ++ [b])).
Proof.
  rewrite ltrim_sp_snoc. destruct (ltrim_sp w) as [|c l].
  - simpl. destruct (byte_eqb b SP); reflexivity.
  - cbn [rev]. rewrite rev_app_distr. simpl.
    destruct (rev l ++ [c]) eqn:E; [destruct (rev l); discriminate|reflexivity].
Qed.

Lemma fold_vext s : forall w, fold_left vext s (rev (ltrim_sp w)) = rev (ltrim_sp (w ++ s)).
Proof.
  induction s as [|b s IH]; intros w; simpl; [rewrite app_nil_r; reflexivity|].
  rewrite vext_ltrim, IH, <- app_assoc. reflexivity.
Qed.

Lemma value_of_fold s : rev (ltrim_sp (fold_left vext s [])) = sp_trim s.
Proof. pose proof (fold_vext s []) as H. simpl in H. rewrite H. reflexivity. Qed.

(** ** Lines *)

Definition vbyte (b : byte) : Prop := b <> x00 /\ b <> CR /\ b <> LF.

Lemma drop_crs_split u : exists j, u = repeat CR j ++ drop_crs u.
Proof.
  induction u as [|b u [j IH]]; [exists 0; reflexivity|]. simpl.
  destruct (byte_eqb b CR) eqn:E; [|exists 0; reflexivity].
  apply byte_eqb_eq in E. subst. exists (S j). simpl. f_equal. exact IH.
Qed.

Lemma drop_crs_nocr u : ~ In CR u -> drop_crs (repeat CR 0 ++ u) = u.
Proof.
  destruct u as [|b u]; intros Hn; [reflexivity|]. simpl.
  rewrite byte_eqb_false by (intros ->; apply Hn; left; reflexivity). reflexivity.
Qed.

Lemma drop_crs_repeat k u : ~ In CR u -> drop_crs (repeat CR k ++ u) = u.
Proof.
  intros Hn. induction k as [|k IH]; [exact (drop_crs_nocr u Hn)|]. simpl. try rewrite beq_refl. exact IH.
Qed.

Lemma split_lf_nolf l x1 : ~ In LF l -> split_lf (l ++ LF :: x1) = Some (l, x1).
Proof.
  induction l as [|a l IH]; intros Hn; [reflexivity|]. simpl.
  rewrite byte_eqb_false by (intros ->; apply Hn; left; reflexivity).
  rewrite IH by (intros H; apply Hn; right; exact H). reflexivity.
Qed.

Lemma no_lf_crs c k : ~ In LF c -> ~ In LF (c ++ repeat CR k).
Proof.
  intros Hn H. apply in_app_or in H as [H|H]; [exact (Hn H)|].
  apply repeat_spec in H. discriminate H.
Qed.

Lemma strip_cr_snoc u : strip_cr (u ++ [CR]) = Some u.
Proof. exact (strip_cr_app u). Qed.

Lemma strip_cr_nocr u : ~ In CR u -> strip_cr u = None.
Proof.
  intros Hn. unfold strip_cr. destruct (rev u) as [|c r] eqn:E; [reflexivity|].
  rewrite byte_eqb_false; [reflexivity|]. intros ->. apply Hn. apply in_rev. rewrite E. left. reflexivity.
Qed.

Lemma rev_repeat {A} (a : A) k : rev (repeat a k) = repeat a k.
Proof.
  induction k as [|k IH]; [reflexivity|]. simpl. rewrite IH.
  change [a] with (repeat a 1). rewrite <- repeat_app. rewrite Nat.add_comm. reflexivity.
Qed.

(** A content without CR or LF, then CR* LF. *)
Lemma next_line_crs_of c k x1 : ~ In LF c -> ~ In CR c ->
  next_line_crs true (c ++ repeat CR k ++ LF :: x1) = LOk c x1.
Proof.
  intros Hl Hc. unfold next_line_crs. rewrite app_assoc, split_lf_nolf by (apply no_lf_crs; exact Hl).
  destruct k as [|k].
  - rewrite app_nil_r, strip_cr_nocr by exact Hc. reflexivity.
  - replace (c ++ repeat CR (S k)) with ((c ++ repeat CR k) ++ [CR])
      by (rewrite <- app_assoc; f_equal; change [CR] with (repeat CR 1);
          rewrite <- repeat_app, Nat.add_comm; reflexivity).
    rewrite strip_cr_snoc, rev_app_distr, rev_repeat, drop_crs_repeat, rev_involutive.
    + reflexivity.
    + intros H. apply Hc. apply in_rev. exact H.
Qed.

Lemma next_line_crs_inv blf x c x1 : next_line_crs blf x = LOk c x1 ->
  exists k, x = c ++ repeat CR k ++ LF :: x1 /\ ~ In LF c.
Proof.
  unfold next_line_crs. intros H.
  destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [-> Hn].
  destruct (strip_cr raw) as [c0|] eqn:Hs.
  - injection H as <- <-.
    assert (Hr : raw = c0 ++ [CR]).
    { unfold strip_cr in Hs. destruct (rev raw) as [|c1 r] eqn:R; [discriminate|].
      destruct (byte_eqb c1 CR) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c1.
      injection Hs as <-. rewrite <- (rev_involutive raw), R. reflexivity. }
    subst raw. destruct (drop_crs_split (rev c0)) as [j Hj].
    assert (Hc0 : c0 = rev (drop_crs (rev c0)) ++ repeat CR j).
    { rewrite <- (rev_involutive c0) at 1. rewrite Hj at 1. rewrite rev_app_distr, rev_repeat. reflexivity. }
    exists (S j). split.
    + assert (Hrep : repeat CR j ++ [CR] = repeat CR (S j)).
      { change [CR] with (repeat CR 1). rewrite <- repeat_app, Nat.add_comm. reflexivity. }
      rewrite Hc0 at 1. rewrite <- !app_assoc. f_equal.
      rewrite app_assoc, Hrep. reflexivity.
    + intros Hin. apply Hn. apply in_or_app. left. rewrite Hc0. apply in_or_app. left. exact Hin.
  - destruct blf; [|discriminate]. injection H as <- <-. exists 0. split; [reflexivity|exact Hn].
Qed.

Lemma next_line_true_empty x x' : next_line true x = LOk [] x' -> x = CR :: LF :: x' \/ x = LF :: x'.
Proof.
  unfold next_line. intros H.
  destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [-> _].
  destruct (strip_cr raw) as [c0|] eqn:Hs.
  - injection H as -> <-. left.
    unfold strip_cr in Hs. destruct (rev raw) as [|c1 r] eqn:R; [discriminate|].
    destruct (byte_eqb c1 CR) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c1.
    injection Hs as Hr. apply (f_equal (@rev byte)) in Hr. rewrite rev_involutive in Hr. subst r.
    rewrite <- (rev_involutive raw), R. reflexivity.
  - injection H as -> <-. right. reflexivity.
Qed.

(** ** Running the model *)

Lemma hrun_cons f st c x :
  hrun (S f) st (c :: x) =
  match hstep st c with
  | HNext st' => hrun f st' x
  | HLine n inv v => emit inv n v (hrun f HStart x)
  | HEnd => HDone [] x
  | HInvalid => HErr
  end.
Proof. reflexivity. Qed.

(** *** Forwards *)

Lemma name_fwd n : forall acc inv x f, Forall (fun b => name_byte b = true) n -> length (n ++ x) < f ->
  exists f', length x < f' /\
    hrun f (HName acc inv) (n ++ x) = hrun f' (HName (rev n ++ acc) (if forallb alnum_dash n then inv else true)) x.
Proof.
  induction n as [|b n IH]; intros acc inv x f Hn Hl.
  - exists f. split; [exact Hl|reflexivity].
  - inversion Hn as [|? ? Hb Hn']; subst. destruct f as [|f]; [simpl in Hl; lia|].
    rewrite <- app_comm_cons, hrun_cons, hstep_name.
    rewrite byte_eqb_false by (intros ->; discriminate Hb). rewrite Hb. cbv beta iota.
    destruct (IH (b :: acc) (name_inv b inv) x f Hn' ltac:(simpl in Hl; lia)) as (f' & Hl' & E).
    exists f'. split; [exact Hl'|]. rewrite E. simpl. rewrite <- app_assoc. simpl.
    unfold name_inv. destruct (alnum_dash b), (forallb alnum_dash n); reflexivity.
Qed.

Lemma value_fwd nm inv t : forall u x f, Forall vbyte t -> length (t ++ x) < f ->
  exists f', length x < f' /\ hrun f (vstate nm inv u) (t ++ x) = hrun f' (vstate nm inv (fold_left vext t u)) x.
Proof.
  induction t as [|b t IH]; intros u x f Ht Hl.
  - exists f. split; [exact Hl|reflexivity].
  - inversion Ht as [|? ? (H0 & H1 & H2) Ht']; subst. destruct f as [|f]; [simpl in Hl; lia|].
    rewrite <- app_comm_cons, hrun_cons, hstep_v.
    rewrite (byte_eqb_false _ _ H1), (byte_eqb_false _ _ H2), (byte_eqb_false _ _ H0). cbv beta iota.
    exact (IH (vext u b) x f Ht' ltac:(simpl in Hl; lia)).
Qed.

Lemma almost_fwd nm inv v k x f : length (repeat CR k ++ LF :: x) < f ->
  exists f', length x < f' /\ hrun f (HAlmost nm inv v) (repeat CR k ++ LF :: x) = emit inv nm v (hrun f' HStart x).
Proof.
  revert f. induction k as [|k IH]; intros f Hl; destruct f as [|f]; simpl in Hl; try lia.
  - exists f. split; [lia|reflexivity].
  - simpl repeat. rewrite <- app_comm_cons, hrun_cons, hstep_almost. simpl (byte_eqb CR LF).
    rewrite beq_refl. apply IH. lia.
Qed.

Lemma end_fwd nm inv u k x f : length (repeat CR k ++ LF :: x) < f ->
  exists f', length x < f' /\
    hrun f (vstate nm inv u) (repeat CR k ++ LF :: x) = emit inv nm (ltrim_sp u) (hrun f' HStart x).
Proof.
  intros Hl. destruct f as [|f]; [simpl in Hl; lia|]. destruct k as [|k].
  - simpl app. rewrite hrun_cons, hstep_v. simpl (byte_eqb LF CR). rewrite beq_refl.
    exists f. split; [simpl in Hl; lia|reflexivity].
  - simpl repeat. rewrite <- app_comm_cons, hrun_cons, hstep_v, beq_refl.
    apply almost_fwd. simpl in Hl. lia.
Qed.

(** One field line, forwards. *)
Lemma line_fwd n s k x1 f :
  n <> [] -> Forall (fun b => name_byte b = true) n -> Forall vbyte s ->
  length (n ++ COLON :: s ++ repeat CR k ++ LF :: x1) < f ->
  exists f', length x1 < f' /\
    hrun f HStart (n ++ COLON :: s ++ repeat CR k ++ LF :: x1) =
    emit (negb (forallb alnum_dash n)) (rev n) (rev (sp_trim s)) (hrun f' HStart x1).
Proof.
  intros Hne Hn Hs Hl. destruct n as [|b n]; [congruence|].
  inversion Hn as [|? ? Hb Hn']; subst. destruct f as [|f]; [simpl in Hl; lia|].
  rewrite <- app_comm_cons, hrun_cons, hstep_start.
  rewrite byte_eqb_false by (intros ->; discriminate Hb).
  rewrite byte_eqb_false by (intros ->; discriminate Hb). rewrite Hb. cbv beta iota.
  destruct (name_fwd n [b] (name_inv b false) (COLON :: s ++ repeat CR k ++ LF :: x1) f Hn' ltac:(simpl in Hl; lia)) as (f1 & Hl1 & E1).
  rewrite E1. clear E1. destruct f1 as [|f1]; [simpl in Hl1; lia|].
  rewrite hrun_cons, hstep_name, beq_refl. cbv beta iota.
  change (HSpBefore (rev n ++ [b]) (if forallb alnum_dash n then name_inv b false else true))
    with (vstate (rev n ++ [b]) (if forallb alnum_dash n then name_inv b false else true) []).
  destruct (value_fwd (rev n ++ [b]) (if forallb alnum_dash n then name_inv b false else true) s []
              (repeat CR k ++ LF :: x1) f1 Hs ltac:(simpl in Hl1; lia)) as (f2 & Hl2 & E2).
  rewrite E2. clear E2.
  destruct (end_fwd (rev n ++ [b]) (if forallb alnum_dash n then name_inv b false else true)
              (fold_left vext s []) k x1 f2 Hl2) as (f3 & Hl3 & E3).
  rewrite E3. exists f3. split; [exact Hl3|].
  replace (rev n ++ [b]) with (rev (b :: n)) by reflexivity.
  rewrite <- (value_of_fold s), rev_involutive.
  f_equal. unfold name_inv. simpl. destruct (alnum_dash b), (forallb alnum_dash n); reflexivity.
Qed.

Lemma emit_done inv n v f x fs r :
  hrun f HStart x = HDone fs r ->
  emit inv (rev n) (rev v) (hrun f HStart x) = HDone ((if inv then [] else [(n, v)]) ++ fs) r.
Proof. intros ->. destruct inv; simpl; rewrite ?rev_involutive; reflexivity. Qed.

Lemma vbyte_nocr s : Forall vbyte s -> ~ In CR s.
Proof. intros H Hin. apply (proj1 (Forall_forall _ _) H) in Hin as (_ & Hc & _). exact (Hc eq_refl). Qed.
Lemma vbyte_nolf s : Forall vbyte s -> ~ In LF s.
Proof. intros H Hin. apply (proj1 (Forall_forall _ _) H) in Hin as (_ & _ & Hc). exact (Hc eq_refl). Qed.
Lemma name_nocr n : Forall (fun b => name_byte b = true) n -> ~ In CR n.
Proof. intros H Hin. apply (proj1 (Forall_forall _ _) H) in Hin. discriminate Hin. Qed.
Lemma name_nolf n : Forall (fun b => name_byte b = true) n -> ~ In LF n.
Proof. intros H Hin. apply (proj1 (Forall_forall _ _) H) in Hin. discriminate Hin. Qed.

(** nginx's values: any bytes but NUL, CR and LF.  With CTLs retained and
    NUL not replaced (RFC 9110 §5.5), these are exactly the RFC values. *)
Definition not_ctl_end (b : byte) : bool := negb (byte_eqb b x00 || byte_eqb b CR || byte_eqb b LF).

Lemma vbyte_not_ctl_end b : vbyte b <-> not_ctl_end b = true.
Proof.
  unfold vbyte, not_ctl_end. rewrite negb_true_iff, !orb_false_iff. split.
  - intros (H0 & H1 & H2). repeat split; apply byte_eqb_false; assumption.
  - intros [[H0 H1] H2]. split; [|split]; apply byte_eqb_neq; assumption.
Qed.

Lemma ws_wsp b : is_sp_htab b = true -> matchb WSP [b] = true.
Proof. destruct b; vm_compute; intros H; first [reflexivity | discriminate H]. Qed.
Lemma vc_ctl b : not_ctl_end b = true -> is_sp_htab b = false -> matchb field_vchar_ctl [b] = true.
Proof. destruct b; vm_compute; intros H1 H2; first [reflexivity | discriminate H1 | discriminate H2]. Qed.
Lemma inner_ctl b : not_ctl_end b = true -> matchb (RAlts [SP_r; HTAB_r; field_vchar_ctl]) [b] = true.
Proof. destruct b; vm_compute; intros H1; first [reflexivity | discriminate H1]. Qed.

Lemma first_nonws r : Forall (fun b => is_sp_htab b = true) r \/
  exists w b m, r = w ++ b :: m /\ Forall (fun b => is_sp_htab b = true) w /\ is_sp_htab b = false.
Proof.
  induction r as [|a r IH]; [left; constructor|].
  destruct (is_sp_htab a) eqn:Ea.
  - destruct IH as [H | (w & b & m & -> & Hw & Hb)]; [left; constructor; assumption|].
    right. exists (a :: w), b, m. split; [reflexivity|split; [constructor; assumption|exact Hb]].
  - right. exists [], a, r. split; [reflexivity|split; [constructor|exact Ea]].
Qed.

Lemma ows_of w : Forall (fun b => is_sp_htab b = true) w -> matches OWS w.
Proof. intros H. apply charclass_star_of. eapply Forall_impl; [|exact H]. exact ws_wsp. Qed.

Lemma vc_one b : not_ctl_end b = true -> is_sp_htab b = false -> matches (field_content_g field_vchar_ctl) [b].
Proof.
  intros H1 H2. change [b] with ([b] ++ []). constructor; [apply matchb_spec, vc_ctl; assumption|].
  apply MAltR. constructor.
Qed.

Lemma flr_ctl_all r : Forall vbyte r -> matches field_line_rest_ctl r.
Proof.
  intros Hr. assert (Hr' : Forall (fun b => not_ctl_end b = true) r)
    by (eapply Forall_impl; [|exact Hr]; intros b; apply vbyte_not_ctl_end).
  clear Hr. unfold field_line_rest_ctl, field_line_rest_g.
  destruct (first_nonws r) as [Hw | (w1 & b & m & -> & Hw1 & Hb)].
  - rewrite <- (app_nil_r r). constructor; [apply ows_of; exact Hw|].
    change (@nil byte) with (@nil byte ++ []). constructor; constructor.
  - apply Forall_app in Hr' as [_ Hbm]. constructor; [apply ows_of; exact Hw1|].
    destruct (first_nonws (rev (b :: m))) as [Hw | (w2 & e & m' & E & Hw2 & He)].
    + exfalso. apply Forall_rev in Hw. rewrite rev_involutive in Hw.
      inversion Hw; subst. congruence.
    + apply (f_equal (@rev byte)) in E. rewrite rev_involutive, rev_app_distr in E. simpl in E.
      rewrite E in Hbm |- *.
      apply Forall_app in Hbm as [Hm' _]. apply Forall_app in Hm' as [Hm' He'].
      inversion He' as [|? ? He1 _]; subst.
      constructor; [|apply ows_of; apply Forall_rev; exact Hw2].
      set (mr := rev m') in *. clearbody mr.
      destruct mr as [|b0 mm].
      * change ([] ++ [e]) with ([e] ++ []). constructor; [apply vc_one; assumption|constructor].
      * simpl in E. injection E as Eb _. subst b. inversion Hm' as [|? ? Hb0 Hmm]; subst.
        destruct mm as [|c mm'].
        -- change ([b0] ++ [e]) with ([b0] ++ [e] ++ []).
           constructor; [apply vc_one; assumption|].
           constructor; [apply vc_one; assumption|constructor].
        -- replace ((b0 :: c :: mm') ++ [e]) with (((b0 :: c :: mm') ++ [e]) ++ []) by apply app_nil_r.
           constructor; [|constructor].
           change ((b0 :: c :: mm') ++ [e]) with ([b0] ++ ((c :: mm') ++ [e])).
           constructor; [apply matchb_spec, vc_ctl; assumption|].
           apply MAltL. constructor; [|apply matchb_spec, vc_ctl; assumption].
           apply plus_of; [discriminate|]. eapply Forall_impl; [|exact Hmm]. exact inner_ctl.
Qed.

Lemma field_rest_ctl_vbyte : alpha_ok not_ctl_end field_line_rest_ctl = true.
Proof. vm_compute. reflexivity. Qed.

Lemma value_ok_ngx p r : ctl_ok p PFields = true -> nul_sp p PFields = false ->
  value_ok p PFields r <-> Forall vbyte r.
Proof.
  intros Hc Hn. unfold value_ok, frule, fvalue. rewrite Hc, Hn. split.
  - intros H. pose proof (alpha_ok_sound _ _ _ field_rest_ctl_vbyte H) as Hf.
    eapply Forall_impl; [|exact Hf]. intros b. apply vbyte_not_ctl_end.
  - apply flr_ctl_all.
Qed.

Lemma vtrim_ngx p r : nul_sp p PFields = false -> vtrim nginx_hdev p PFields r = sp_trim r.
Proof. intros Hn. unfold vtrim, fvalue. rewrite Hn. reflexivity. Qed.

Lemma pline_nil p pos x x' : pline p pos x = LOk [] x' <-> next_line (bare_lf p pos) x = LOk [] x'.
Proof.
  unfold pline, line. destruct (next_line (bare_lf p pos) x) as [c y| |]; try (split; discriminate).
  destruct (bare_cr p pos); [|reflexivity]. destruct c; simpl; split; intros H; inversion H; reflexivity.
Qed.

Lemma content_no c n s : c = n ++ COLON :: s -> ~ In CR n -> ~ In CR s -> ~ In LF n -> ~ In LF s ->
  ~ In CR c /\ ~ In LF c.
Proof.
  intros -> H1 H2 H3 H4. split; intros H; apply in_app_or in H as [H|[H|H]]; auto; discriminate H.
Qed.

Lemma ngx_headers_complete p x fs x' :
  bare_lf p PFields = true -> ctl_ok p PFields = true -> nul_sp p PFields = false ->
  XFields nginx_hdev p PFields x fs x' -> forall f, length x < f -> hrun f HStart x = HDone fs x'.
Proof.
  intros Hb Hct Hnu. induction 1 as [x x' E | x x1 n r fs x' E Hn Hv _ IH | x x1 x2 n r r' fs x' Hx _ _ _ _ _ _]; intros f Hf;
    [| |discriminate Hx].
  - apply pline_nil in E. rewrite Hb in E. apply next_line_true_empty in E as [->| ->];
      destruct f as [|[|f]]; simpl in Hf; try lia; reflexivity.
  - unfold xline in E. rewrite Hb in E. cbn [cr_run nginx_hdev] in E.
    apply next_line_crs_inv in E as (k & -> & _).
    destruct Hn as [Hne Hn]. apply (value_ok_ngx p r Hct Hnu) in Hv.
    rewrite <- app_assoc in Hf. simpl in Hf |- *. rewrite <- app_assoc. simpl.
    destruct (line_fwd n r k x1 f Hne Hn Hv Hf) as (f' & Hl' & ->).
    rewrite vtrim_ngx by exact Hnu. unfold name_kept. simpl. rewrite (IH f' Hl').
    destruct (forallb alnum_dash n); simpl; rewrite ?rev_involutive; reflexivity.
Qed.

(** *** Backwards *)

Lemma hrun_done_inv f st x fs r : hrun f st x = HDone fs r ->
  exists f0 c x', f = S f0 /\ x = c :: x' /\
    match hstep st c with
    | HNext st' => hrun f0 st' x' = HDone fs r
    | HLine n inv v => emit inv n v (hrun f0 HStart x') = HDone fs r
    | HEnd => fs = [] /\ r = x'
    | HInvalid => False
    end.
Proof.
  intros H. destruct f as [|f0]; [discriminate|]. destruct x as [|c x']; [discriminate|].
  exists f0, c, x'. split; [reflexivity|split; [reflexivity|]].
  rewrite hrun_cons in H. destruct (hstep st c); auto; [injection H as <- <-; auto|discriminate].
Qed.

Lemma almost_back nm inv v fs r x : forall f, hrun f (HAlmost nm inv v) x = HDone fs r ->
  exists k x1 f', f' < f /\ x = repeat CR k ++ LF :: x1 /\ emit inv nm v (hrun f' HStart x1) = HDone fs r.
Proof.
  induction x as [|c x IH]; intros f H.
  - apply hrun_done_inv in H as (f0 & c & x' & _ & E & _). discriminate.
  - apply hrun_done_inv in H as (f0 & c' & x' & -> & E & H). injection E as <- <-.
    rewrite hstep_almost in H.
    destruct (byte_eqb c LF) eqn:Elf; cbv beta iota in H.
    + apply byte_eqb_eq in Elf. subst. exists 0, x, f0. split; [lia|split; [reflexivity|exact H]].
    + destruct (byte_eqb c CR) eqn:Ecr; cbv beta iota in H; [|destruct H].
      apply byte_eqb_eq in Ecr. subst.
      destruct (IH _ H) as (k & x1 & f' & Hf & -> & H'). exists (S k), x1, f'.
      split; [lia|split; [reflexivity|exact H']].
Qed.

Lemma value_back nm inv fs r x : forall f u, hrun f (vstate nm inv u) x = HDone fs r ->
  exists t k x1 f', f' < f /\ x = t ++ repeat CR k ++ LF :: x1 /\ Forall vbyte t /\
    emit inv nm (ltrim_sp (fold_left vext t u)) (hrun f' HStart x1) = HDone fs r.
Proof.
  induction x as [|c x IH]; intros f u H.
  - apply hrun_done_inv in H as (f0 & c & x' & _ & E & _). discriminate.
  - apply hrun_done_inv in H as (f0 & c' & x' & -> & E & H). injection E as <- <-.
    rewrite hstep_v in H.
    destruct (byte_eqb c CR) eqn:Ecr; cbv beta iota in H.
    + apply byte_eqb_eq in Ecr. subst.
      destruct (almost_back _ _ _ _ _ _ _ H) as (k & x1 & f' & Hf & -> & H').
      exists [], (S k), x1, f'. split; [lia|split; [reflexivity|split; [constructor|exact H']]].
    + destruct (byte_eqb c LF) eqn:Elf; cbv beta iota in H.
      * apply byte_eqb_eq in Elf. subst. exists [], 0, x, f0.
        split; [lia|split; [reflexivity|split; [constructor|exact H]]].
      * destruct (byte_eqb c x00) eqn:E0; cbv beta iota in H; [destruct H|].
        destruct (IH _ _ H) as (t & k & x1 & f' & Hf & -> & Ht & H').
        exists (c :: t), k, x1, f'. split; [lia|split; [reflexivity|split; [|exact H']]].
        constructor; [|exact Ht]. split; [|split]; apply byte_eqb_neq; assumption.
Qed.

Lemma name_back fs r x : forall f acc inv, hrun f (HName acc inv) x = HDone fs r ->
  exists n x' f', f' < f /\ x = n ++ COLON :: x' /\ Forall (fun b => name_byte b = true) n /\
    hrun f' (HSpBefore (rev n ++ acc) (if forallb alnum_dash n then inv else true)) x' = HDone fs r.
Proof.
  induction x as [|c x IH]; intros f acc inv H.
  - apply hrun_done_inv in H as (f0 & c & x' & _ & E & _). discriminate.
  - apply hrun_done_inv in H as (f0 & c' & x' & -> & E & H). injection E as <- <-.
    rewrite hstep_name in H.
    destruct (byte_eqb c COLON) eqn:Ec; cbv beta iota in H.
    + apply byte_eqb_eq in Ec. subst. exists [], x, f0.
      split; [lia|split; [reflexivity|split; [constructor|exact H]]].
    + destruct (name_byte c) eqn:Eb; cbv beta iota in H; [|destruct H].
      destruct (IH _ _ _ H) as (n & x1 & f' & Hf & -> & Hn & H').
      exists (c :: n), x1, f'. split; [lia|split; [reflexivity|split; [constructor; assumption|]]].
      rewrite <- H'. simpl. rewrite <- app_assoc. simpl. unfold name_inv.
      destruct (alnum_dash c), (forallb alnum_dash n); reflexivity.
Qed.

Lemma line_back f x fs r : hrun f HStart x = HDone fs r ->
  (fs = [] /\ (x = CR :: LF :: r \/ x = LF :: r)) \/
  exists n s k x1 f' fs', f' < f /\ x = n ++ COLON :: s ++ repeat CR k ++ LF :: x1 /\ n <> [] /\
    Forall (fun b => name_byte b = true) n /\ Forall vbyte s /\ hrun f' HStart x1 = HDone fs' r /\
    fs = (if forallb alnum_dash n then [(n, sp_trim s)] else []) ++ fs'.
Proof.
  intros H. apply hrun_done_inv in H as (f0 & c & x' & -> & -> & H).
  rewrite hstep_start in H.
  destruct (byte_eqb c CR) eqn:Ecr; cbv beta iota in H.
  - apply byte_eqb_eq in Ecr. subst. left.
    apply hrun_done_inv in H as (f1 & d & x'' & -> & -> & H). simpl in H.
    destruct (byte_eqb d LF) eqn:Elf; [|destruct H]. apply byte_eqb_eq in Elf. subst.
    destruct H as [-> ->]. split; [reflexivity|left; reflexivity].
  - destruct (byte_eqb c LF) eqn:Elf; cbv beta iota in H.
    + apply byte_eqb_eq in Elf. subst. left. destruct H as [-> ->]. split; [reflexivity|right; reflexivity].
    + destruct (name_byte c) eqn:Eb; cbv beta iota in H; [|destruct H].
      destruct (name_back _ _ _ _ _ _ H) as (n & x1 & f1 & Hf1 & -> & Hn & H1).
      change (HSpBefore (rev n ++ [c]) (if forallb alnum_dash n then name_inv c false else true))
        with (vstate (rev n ++ [c]) (if forallb alnum_dash n then name_inv c false else true) []) in H1.
      destruct (value_back _ _ _ _ _ _ _ H1) as (t & k & x2 & f2 & Hf2 & -> & Ht & H2).
      right. destruct (hrun f2 HStart x2) as [fs' r'| |] eqn:E2;
        [|destruct (forallb alnum_dash n), (name_inv c false); discriminate
         |destruct (forallb alnum_dash n), (name_inv c false); discriminate].
      assert (Hr : r' = r /\ fs = (if forallb alnum_dash (c :: n) then [(c :: n, sp_trim t)] else []) ++ fs').
      { unfold name_inv in H2. pose proof (value_of_fold t) as Hv.
        destruct (alnum_dash c) eqn:Ea, (forallb alnum_dash n) eqn:En; simpl in H2;
          injection H2 as Hfs Hr'; subst; (split; [reflexivity|]); simpl; rewrite ?Ea, ?En; simpl;
          rewrite ?Hv, ?rev_app_distr, ?rev_involutive; reflexivity. }
      destruct Hr as [-> ->]. exists (c :: n), t, k, x2, f2, fs'.
      split; [lia|split; [reflexivity|split; [discriminate|split; [constructor; assumption|]]]].
      split; [exact Ht|split; [exact E2|reflexivity]].
Qed.

Lemma ngx_headers_sound p :
  bare_lf p PFields = true -> ctl_ok p PFields = true -> nul_sp p PFields = false ->
  forall f x fs r, hrun f HStart x = HDone fs r -> XFields nginx_hdev p PFields x fs r.
Proof.
  intros Hb Hct Hnu f. induction f as [f IH] using lt_wf_ind. intros x fs r H.
  destruct (line_back _ _ _ _ H) as [[-> [-> | ->]] | (n & s & k & x1 & f' & fs' & Hf & -> & Hne & Hn & Hs & H' & ->)].
  - apply XF_end. apply pline_nil. rewrite Hb. reflexivity.
  - apply XF_end. apply pline_nil. rewrite Hb. reflexivity.
  - rewrite <- (vtrim_ngx p s Hnu). apply (XF_line nginx_hdev p PFields _ x1 n s fs' r).
    + unfold xline. rewrite Hb. cbn [cr_run nginx_hdev].
      replace (n ++ COLON :: s ++ repeat CR k ++ LF :: x1) with ((n ++ COLON :: s) ++ repeat CR k ++ LF :: x1)
        by (rewrite <- app_assoc; reflexivity).
      destruct (content_no (n ++ COLON :: s) n s eq_refl (name_nocr n Hn) (vbyte_nocr s Hs)
                  (name_nolf n Hn) (vbyte_nolf s Hs)) as [Hc Hl].
      exact (next_line_crs_of _ k x1 Hl Hc).
    + split; assumption.
    + apply value_ok_ngx; assumption.
    + exact (IH f' Hf x1 fs' r H').
Qed.

(** nginx reads a field section exactly as [XFields nginx_hdev]. *)
Theorem ngx_headers_refines p x fs r :
  bare_lf p PFields = true -> ctl_ok p PFields = true -> nul_sp p PFields = false ->
  ngx_headers x = HDone fs r <-> XFields nginx_hdev p PFields x fs r.
Proof.
  intros Hb Hct Hnu. split.
  - apply ngx_headers_sound; assumption.
  - intros H. apply (ngx_headers_complete p x fs r Hb Hct Hnu H). lia.
Qed.

(** ** Each deviation is used *)

Lemma fields_first p pos first x fs x' : Fields p pos None first x fs x' ->
  exists c x1, pline p pos x = LOk c x1 /\
    (c = [] \/
     (exists n r, c = n ++ COLON :: r /\ matches field_name n /\ Fields p pos (Some (n, r)) false x1 fs x') \/
     (exists b c', c = b :: c' /\ is_sp_htab b = true) \/
     (exists l b r, split_first COLON c = Some (l ++ [b], r) /\ is_sp_htab b = true)).
Proof.
  intros H. remember None as cur eqn:Ec.
  destruct H as [cur first x x' o E Hfl | cur first x x1 n r o fs x' E Hn Hfl HF
                | cur first x x1 n w r o fs x' _ E Hn Hw Hwf _ _
                | x x1 b c fs x' _ E Hb _ | first x x1 n r b c k fs x' _ E _ _].
  - exists [], x'. split; [exact E|left; reflexivity].
  - subst cur. simpl in Hfl. injection Hfl as <-.
    exists (n ++ COLON :: r), x1. split; [exact E|right; left; exists n, r; auto].
  - exists (n ++ w ++ COLON :: r), x1. split; [exact E|right; right; right].
    exists (n ++ removelast w), (last w x00), r. split.
    + rewrite <- app_assoc, <- (app_removelast_last x00 Hw), app_assoc. apply split_first_app.
      intros Hin. apply in_app_or in Hin as [Hin|Hin].
      * pose proof (alpha_ok_sound _ _ _ token_not_colon Hn) as Hc.
        apply (proj1 (Forall_forall _ _) Hc) in Hin. vm_compute in Hin. discriminate Hin.
      * eapply forallb_forall in Hwf; [|exact Hin]. vm_compute in Hwf. discriminate Hwf.
    + apply (proj1 (forallb_forall _ _) Hwf). rewrite (app_removelast_last x00 Hw) at 2.
      apply in_or_app. right. left. reflexivity.
  - exists (b :: c), x1. split; [exact E|right; right; left; eauto].
  - discriminate Ec.
Qed.

Lemma fields_pending p pos n r first x fs x' x1 :
  Fields p pos (Some (n, r)) first x fs x' -> pline p pos x = LOk [] x1 ->
  matchb (frule p pos) (fvalue p pos r) = true /\ exists fs', fs = (n, trim (fvalue p pos r)) :: fs'.
Proof.
  intros H E0. remember (Some (n, r)) as cur eqn:Ec.
  destruct H as [cur first x x' o E Hfl | cur first x x2 n' r' o fs x' E Hn Hfl HF
                | cur first x x2 n' w r' o fs x' _ E Hn _ _ _ _
                | x x2 b c fs x' _ E Hb _ | first x x2 n' r' b c k fs x' _ E _ _].
  - subst cur. simpl in Hfl. destruct (matchb (frule p pos) (fvalue p pos r)); [|discriminate].
    injection Hfl as <-. split; [reflexivity|exists []; reflexivity].
  - rewrite E0 in E. injection E as E. destruct n'; discriminate E.
  - rewrite E0 in E. injection E as E. destruct n', w; discriminate E.
  - discriminate Ec.
  - rewrite E0 in E. discriminate E.
Qed.

Lemma field_name_split n r c : matches field_name n -> c = n ++ COLON :: r -> split_first COLON c = Some (n, r).
Proof.
  intros Hn ->. apply split_first_app. intros Hin.
  pose proof (alpha_ok_sound _ _ _ token_not_colon Hn) as H.
  apply (proj1 (Forall_forall _ _) H) in Hin. vm_compute in Hin. discriminate Hin.
Qed.

(** "a@b: 1": a name that is not a token.  nginx drops the line. *)
Definition w_name : bytes := [x61; x40; x62; x3a; SP; x31; CR; LF; CR; LF].

Theorem ngx_ignore_bad_names_needed :
  ngx_headers w_name = HDone [] [] /\ forall p fs x', ~ Fields p PFields None true w_name fs x'.
Proof.
  split; [reflexivity|]. intros p fs x' H.
  apply fields_first in H as (c & x1 & E & Hc).
  assert (E0 : pline p PFields w_name = LOk [x61; x40; x62; x3a; SP; x31] [CR; LF])
    by (unfold pline; destruct (bare_lf p PFields), (bare_cr p PFields); reflexivity).
  rewrite E0 in E. injection E as <- <-.
  destruct Hc as [Hc | [(n & r & Hc & Hn & _) | [(b & c' & Hc & Hb) | (l & b & r & Hs & Hb)]]].
  - discriminate Hc.
  - pose proof (field_name_split _ _ _ Hn Hc) as Hs. vm_compute in Hs. injection Hs as <- <-.
    apply matchb_spec in Hn. vm_compute in Hn. discriminate Hn.
  - injection Hc as <- _. discriminate Hb.
  - vm_compute in Hs. injection Hs as Hl _. apply (f_equal (fun u => last u x00)) in Hl.
    rewrite last_last in Hl. subst b. discriminate Hb.
Qed.

(** "a: \x01": a CTL in a value.  nginx keeps it.  This is not a
    deviation: RFC 9110 §5.5 lets a recipient retain CTLs, and a profile
    that does ([ctl_fields]) reads the same field; only profiles that do
    not reject the line. *)
Definition w_ctl : bytes := [x61; x3a; SP; x01; CR; LF; CR; LF].

Theorem ngx_value_ctl_rfc :
  ngx_headers w_ctl = HDone [([x61], [x01])] [] /\
  Fields lenient PFields None true w_ctl [([x61], [x01])] [] /\
  forall p fs x', ctl_ok p PFields = false -> ~ Fields p PFields None true w_ctl fs x'.
Proof.
  split; [reflexivity|split].
  - change [([x61], [x01])] with ([] ++ [([x61], [x01])]).
    apply (F_field lenient PFields None true w_ctl [CR; LF] [x61] [SP; x01]);
      [reflexivity|apply matchb_spec; reflexivity|reflexivity|].
    apply F_end; reflexivity.
  - intros p fs x' Hct H.
    apply fields_first in H as (c & x1 & E & Hc).
    assert (E0 : pline p PFields w_ctl = LOk [x61; x3a; SP; x01] [CR; LF])
      by (unfold pline; destruct (bare_lf p PFields), (bare_cr p PFields); reflexivity).
    rewrite E0 in E. injection E as <- <-.
    destruct Hc as [Hc | [(n & r & Hc & Hn & HF) | [(b & c' & Hc & Hb) | (l & b & r & Hs & Hb)]]].
    + discriminate Hc.
    + pose proof (field_name_split _ _ _ Hn Hc) as Hs. vm_compute in Hs. injection Hs as <- <-.
      assert (E1 : pline p PFields [CR; LF] = LOk [] [])
        by (unfold pline; destruct (bare_lf p PFields), (bare_cr p PFields); reflexivity).
      destruct (fields_pending _ _ _ _ _ _ _ _ _ HF E1) as [M _].
      unfold frule, fvalue in M. rewrite Hct in M. destruct (nul_sp p PFields); vm_compute in M; discriminate M.
    + injection Hc as <- _. discriminate Hb.
    + vm_compute in Hs. injection Hs as Hl _. apply (f_equal (fun u => last u x00)) in Hl.
      rewrite last_last in Hl. subst b. discriminate Hb.
Qed.

(** "a: b" CR CR LF: a field line ending in two CRs.  nginx reads value
    "b".  Not a deviation either: RFC 9112 §2.2 lets a recipient replace a
    bare CR by SP ([bare_cr_fields]), which gives the same field after
    trimming; only profiles that treat bare CR as invalid reject it. *)
Definition w_cr : bytes := [x61; x3a; SP; x62; CR; CR; LF; CR; LF].

Theorem ngx_cr_run_rfc :
  ngx_headers w_cr = HDone [([x61], [x62])] [] /\
  Fields lenient PFields None true w_cr [([x61], [x62])] [] /\
  forall p fs x', bare_cr p PFields = false -> ~ Fields p PFields None true w_cr fs x'.
Proof.
  split; [reflexivity|split].
  - change [([x61], [x62])] with ([] ++ [([x61], [x62])]).
    apply (F_field lenient PFields None true w_cr [CR; LF] [x61] [SP; x62; SP]);
      [reflexivity|apply matchb_spec; reflexivity|reflexivity|].
    apply F_end; reflexivity.
  - intros p fs x' Hcr H.
    apply fields_first in H as (c & x1 & E & Hc).
    assert (E0 : pline p PFields w_cr = LOk [x61; x3a; SP; x62; CR] [CR; LF])
      by (unfold pline; rewrite Hcr; destruct (bare_lf p PFields); reflexivity).
    rewrite E0 in E. injection E as <- <-.
    destruct Hc as [Hc | [(n & r & Hc & Hn & HF) | [(b & c' & Hc & Hb) | (l & b & r & Hs & Hb)]]].
    + discriminate Hc.
    + pose proof (field_name_split _ _ _ Hn Hc) as Hs. vm_compute in Hs. injection Hs as <- <-.
      assert (E1 : pline p PFields [CR; LF] = LOk [] [])
        by (unfold pline; rewrite Hcr; destruct (bare_lf p PFields); reflexivity).
      destruct (fields_pending _ _ _ _ _ _ _ _ _ HF E1) as [M _].
      unfold frule, fvalue in M.
      destruct (ctl_ok p PFields), (nul_sp p PFields); vm_compute in M; discriminate M.
    + injection Hc as <- _. discriminate Hb.
    + vm_compute in Hs. injection Hs as Hl _. apply (f_equal (fun u => last u x00)) in Hl.
      rewrite last_last in Hl. subst b. discriminate Hb.
Qed.

(** "a:" HTAB "b": nginx keeps the HTAB in the value; every RFC profile
    trims it. *)
Definition w_tab : bytes := [x61; x3a; HTAB; x62; CR; LF; CR; LF].

Theorem ngx_trim_sp_only_needed :
  ngx_headers w_tab = HDone [([x61], [HTAB; x62])] [] /\
  forall p fs x', Fields p PFields None true w_tab fs x' -> fs <> [([x61], [HTAB; x62])].
Proof.
  split; [reflexivity|]. intros p fs x' H.
  apply fields_first in H as (c & x1 & E & Hc).
  assert (E0 : pline p PFields w_tab = LOk [x61; x3a; HTAB; x62] [CR; LF])
    by (unfold pline; destruct (bare_lf p PFields), (bare_cr p PFields); reflexivity).
  rewrite E0 in E. injection E as <- <-.
  destruct Hc as [Hc | [(n & r & Hc & Hn & HF) | [(b & c' & Hc & Hb) | (l & b & r & Hs & Hb)]]].
  - discriminate Hc.
  - pose proof (field_name_split _ _ _ Hn Hc) as Hs. vm_compute in Hs. injection Hs as <- <-.
    assert (E1 : pline p PFields [CR; LF] = LOk [] [])
      by (unfold pline; destruct (bare_lf p PFields), (bare_cr p PFields); reflexivity).
    destruct (fields_pending _ _ _ _ _ _ _ _ _ HF E1) as [_ [fs' ->]].
    intros E2. injection E2 as E2 _. unfold fvalue in E2.
    destruct (nul_sp p PFields); vm_compute in E2; discriminate E2.
  - injection Hc as <- _. discriminate Hb.
  - vm_compute in Hs. injection Hs as Hl _. apply (f_equal (fun u => last u x00)) in Hl.
    rewrite last_last in Hl. subst b. discriminate Hb.
Qed.

(** ** Agreement with RFC receivers

    When an RFC receiver that neither unfolds obs-fold, consumes
    whitespace-preceded lines, replaces bare CR nor replaces NUL in fields
    reads a field section, nginx reads
    it too: it ends at the same byte, and after trimming HTAB nginx's
    fields are the RFC fields minus the lines whose names it ignores
    ([nginx_fields_agree]). *)

Definition ws (b : byte) : bool := is_sp_htab b.

Lemma ltrim_sp_nil_ltrim w : ltrim_sp w = [] -> ltrim w = [].
Proof.
  induction w as [|b w IH]; [reflexivity|]. simpl.
  destruct (byte_eqb b SP) eqn:E; [|discriminate]. apply byte_eqb_eq in E. subst. exact IH.
Qed.

Lemma ltrim_sp_nil_rev w : ltrim_sp w = [] -> ltrim_sp (rev w) = [].
Proof.
  induction w as [|b w IH]; [reflexivity|]. simpl.
  destruct (byte_eqb b SP) eqn:E; [|discriminate]. apply byte_eqb_eq in E. subst. intros H.
  rewrite ltrim_sp_snoc, (IH H). reflexivity.
Qed.

Lemma ltrim_nonws b u : is_sp_htab b = false -> ltrim (b :: u) = b :: u.
Proof. intros H. simpl. rewrite H. reflexivity. Qed.

Lemma ltrim_rtrim_sp u : ltrim (rev (ltrim_sp (rev u))) = rev (ltrim_sp (rev (ltrim u))).
Proof.
  induction u as [|b u IH]; [reflexivity|]. cbn [rev]. rewrite ltrim_sp_snoc.
  destruct (is_sp_htab b) eqn:Eb.
  - assert (Hl : ltrim (b :: u) = ltrim u) by (simpl; rewrite Eb; reflexivity). rewrite Hl.
    destruct (ltrim_sp (rev u)) as [|c l] eqn:E.
    + assert (Hu : ltrim u = []).
      { apply ltrim_sp_nil_ltrim. rewrite <- (rev_involutive u). apply ltrim_sp_nil_rev. exact E. }
      rewrite Hu. unfold is_sp_htab in Eb. simpl.
      destruct (byte_eqb b SP) eqn:E1; [reflexivity|]. simpl in Eb. apply byte_eqb_eq in Eb. subst. reflexivity.
    + rewrite <- IH. rewrite rev_app_distr. simpl. rewrite Eb. reflexivity.
  - assert (Hl : ltrim (b :: u) = b :: u) by (apply ltrim_nonws; exact Eb). rewrite Hl.
    cbn [rev]. rewrite ltrim_sp_snoc.
    assert (Hsp : byte_eqb b SP = false).
    { destruct (byte_eqb b SP) eqn:E; [|reflexivity]. unfold is_sp_htab in Eb. rewrite E in Eb. discriminate. }
    destruct (ltrim_sp (rev u)) as [|c l].
    + simpl. rewrite Hsp. simpl. rewrite Eb. reflexivity.
    + rewrite rev_app_distr. simpl. rewrite Eb. reflexivity.
Qed.

Lemma ltrim_ltrim_sp u : ltrim (ltrim_sp u) = ltrim u.
Proof.
  induction u as [|b u IH]; [reflexivity|]. simpl.
  destruct (byte_eqb b SP) eqn:E; [|reflexivity]. apply byte_eqb_eq in E. subst. simpl. exact IH.
Qed.

Lemma trim_sp_trim u : trim (sp_trim u) = trim u.
Proof.
  unfold trim, sp_trim, rtrim.
  rewrite ltrim_rtrim_sp, ltrim_ltrim_sp, rev_involutive, ltrim_ltrim_sp. reflexivity.
Qed.

Lemma next_line_any_inv b x c x1 : next_line b x = LOk c x1 ->
  (x = c ++ CR :: LF :: x1 \/ x = c ++ LF :: x1) /\ ~ In LF c.
Proof.
  unfold next_line. intros H.
  destruct (split_lf x) as [[raw z]|] eqn:E; [|discriminate].
  apply split_lf_spec in E as [-> Hn].
  destruct (strip_cr raw) as [c0|] eqn:Hs.
  - injection H as <- <-.
    unfold strip_cr in Hs. destruct (rev raw) as [|c1 r] eqn:R; [discriminate|].
    destruct (byte_eqb c1 CR) eqn:Ec; [|discriminate]. apply byte_eqb_eq in Ec. subst c1.
    injection Hs as <-.
    assert (Hr : raw = rev r ++ [CR]) by (rewrite <- (rev_involutive raw), R; reflexivity).
    subst raw. split; [left; rewrite <- app_assoc; reflexivity|].
    intros Hin. apply Hn. apply in_or_app. left. exact Hin.
  - destruct b; [|discriminate]. injection H as <- <-. split; [right; reflexivity|exact Hn].
Qed.

Lemma token_name_byte : alpha_ok name_byte token = true.
Proof. vm_compute. reflexivity. Qed.
Lemma field_rest_vbyte : alpha_ok not_ctl_end field_line_rest = true.
Proof. vm_compute. reflexivity. Qed.

Definition nview (fs : list field) : list field :=
  filter (fun f => forallb alnum_dash (fst f)) fs.

Lemma rfc_to_nginx_fields p p' x fs x' :
  bare_cr p PFields = false -> nul_sp p PFields = false ->
  bare_lf p' PFields = true -> ctl_ok p' PFields = true -> nul_sp p' PFields = false ->
  XFields rfc_hdev p PFields x fs x' ->
  exists fsn, XFields nginx_hdev p' PFields x fsn x' /\
    map (fun f => (fst f, trim (snd f))) fsn = nview fs.
Proof.
  intros Hcr Hnu Hb' Hct' Hnu'. induction 1 as [x x' E | x x1 n r fs x' E Hn Hv _ [fsn [HX Hm]] | ? ? ? ? ? ? ? ? Hxd _ _ _ _ _ _]; try discriminate Hxd.
  - exists []. split; [|reflexivity]. apply XF_end. apply pline_nil. rewrite Hb'.
    apply pline_nil in E. apply next_line_any_inv in E as [[-> | ->] _]; reflexivity.
  - unfold value_ok, frule, fvalue in Hv. rewrite Hnu in Hv. unfold name_ok in Hn. simpl in Hn.
    pose proof (alpha_ok_sound _ _ _ token_name_byte Hn) as Hnb.
    assert (Hvb : Forall (fun b => not_ctl_end b = true) r).
    { destruct (ctl_ok p PFields).
      - exact (alpha_ok_sound _ _ _ field_rest_ctl_vbyte Hv).
      - exact (alpha_ok_sound _ _ _ field_rest_vbyte Hv). }
    assert (Hvb' : Forall vbyte r).
    { eapply Forall_impl; [|exact Hvb]. intros b. apply vbyte_not_ctl_end. }
    exists ((if forallb alnum_dash n then [(n, sp_trim r)] else []) ++ fsn). split.
    + rewrite <- (vtrim_ngx p' r Hnu').
      apply (XF_line nginx_hdev p' PFields x x1 n r fsn x'); [| |apply value_ok_ngx; assumption|exact HX].
      * unfold xline. rewrite Hb'. cbn [cr_run nginx_hdev]. unfold xline in E. cbn [cr_run rfc_hdev] in E.
        unfold pline in E. rewrite Hcr, line_nocr in E.
        destruct (content_no (n ++ COLON :: r) n r eq_refl (name_nocr n Hnb) (vbyte_nocr r Hvb')
                    (name_nolf n Hnb) (vbyte_nolf r Hvb')) as [Hc Hl].
        apply next_line_any_inv in E as [[-> | ->] _].
        -- exact (next_line_crs_of _ 1 x1 Hl Hc).
        -- exact (next_line_crs_of _ 0 x1 Hl Hc).
      * split; [exact (not_nullable_nonempty _ _ token_nn Hn)|exact Hnb].
    + unfold vtrim, fvalue. rewrite Hnu. cbn [trim_sp_only rfc_hdev name_kept ignore_bad_names].
      unfold nview. simpl. destruct (forallb alnum_dash n) eqn:Ek; simpl; rewrite ?Ek; [|exact Hm].
      rewrite trim_sp_trim. f_equal. exact Hm.
Qed.

(** A profile under which nginx's field reading is exact: bare LF and CTLs
    accepted, NUL not replaced. *)
Definition ngx_fields_profile : Profile :=
  mkProfile true true true true true true true true true true true true
            true true true true false true true true true true false true.

(** When nginx and such an RFC receiver both read a field section, they
    stop at the same byte, and nginx's fields (HTAB trimmed) are the RFC's
    minus the names nginx ignores. *)
Theorem nginx_fields_agree p x fs x' fsn r :
  unfold_obs_fold p PFields = false -> consume_ws_lines p = false ->
  bare_cr p PFields = false -> nul_sp p PFields = false -> ws_colon p = false ->
  Fields p PFields None true x fs x' -> ngx_headers x = HDone fsn r ->
  r = x' /\ map (fun f => (fst f, trim (snd f))) fsn = nview fs.
Proof.
  intros Hu Hc Hcr Hnu Hw HF Hn.
  apply (xfields_rfc_iff p PFields x fs x' Hu Hc Hw) in HF.
  destruct (rfc_to_nginx_fields p ngx_fields_profile x fs x' Hcr Hnu eq_refl eq_refl eq_refl HF)
    as (fsn' & HX & Hm).
  apply (ngx_headers_refines ngx_fields_profile x fsn' x' eq_refl eq_refl eq_refl) in HX.
  rewrite HX in Hn. injection Hn as <- <-. auto.
Qed.
