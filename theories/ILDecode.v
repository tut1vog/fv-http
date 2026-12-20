(** * IL-IV-D1: the HTTP interoperability languages are computable and
    online realizable (IL101–IL110)

    [ILRecv] described the receiver language of the strict profile by
    parse trees and showed that a valid tree is determined by its bytes
    ([tree_unique]).  Uniqueness is not a computation.  Here:

    - IL102 [rvalid_b_iff]: the tree checker is exact.
    - IL103 [decode_tree]: a function from bytes to trees, which splits the
      input at separators and by chunk lengths, and checks its result.
    - IL104 [decode_sound], IL105 [decode_complete]; together
      [decode_iff]: [decode_tree x = Some T <-> RValid T /\ ryield T = x].
      The tree keeps the raw field lines (before trimming).
    - IL106 [recv_tbl_exact]: an exact table for the receiver language.
    - IL107 [send_tbl_exact], [qw_ok_table]: an exact table for the sender
      language, hence for [qw_ok].
    - IL108 [recv_code], [send_code], [qw_ok_recv_code], [sat_code], [ilp_code]:
      non-empty, prefix-free, coherent.
    - IL109 [recv_online], [send_online], [qw_ok_online]: instances of
      [ILFinite.online_char].
    - IL110 [decode_closure].

    Online realizability is the property of [ILOnline]: zero lookahead,
    commitment at the last byte, soundness on every input.  The decoders
    have unbounded buffers; nothing here is about finite memory or
    efficiency. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Exec Grammar Main Sound Dead SpRun Complete H1Ser FwdSer ReqFwd
  ILCore ILCode ILOnline ILFinite ILByte ILProfile ILSender ILSyntax ILRecv.
Import ListNotations.

(** ** IL102: the tree checker is exact *)

Lemma is_nil_list_false {A} (l : list A) : l <> [] -> is_nil_list l = false.
Proof. destruct l; [congruence|reflexivity]. Qed.

Lemma lbeq_refl l : lbeq l l = true.
Proof. apply lbeq_eq. reflexivity. Qed.

Lemma flok_b_complete fls : Forall FlOk fls -> forallb flok_b fls = true.
Proof.
  intros H. apply forallb_forall. intros f Hf. apply (proj1 (Forall_forall _ _) H) in Hf as [H1 H2].
  unfold flok_b. apply andb_true_iff. split; apply matchb_spec; assumption.
Qed.

Lemma techunk_b_complete minor fs : TEchunk minor fs -> techunk_b minor fs = true.
Proof.
  unfold TEchunk, techunk_b. cbv zeta. intros (H1 & H2 & H3 & H4 & H5 & H6).
  rewrite H2, H3, H4, H5. rewrite lbeq_refl. cbn.
  replace (forallb (matchb transfer_coding) _) with true.
  - cbn. destruct minor; [congruence|reflexivity].
  - symmetry. apply forallb_forall. intros e He. apply matchb_spec. exact (proj1 (Forall_forall _ _) H1 e He).
Qed.

Lemma cllen_b_complete fs n : CLlen fs n -> cllen_b fs n = true.
Proof.
  unfold CLlen, cllen_b. cbv zeta. intros (H1 & H2 & H3 & H4 & H5).
  rewrite H1, (is_nil_list_false _ H2). cbn.
  replace (forallb (matchb content_length) _) with true.
  - replace (forallb (fun e => decimal_value e =? n) _) with true; [apply Nat.leb_le, H5|].
    symmetry. apply forallb_forall. intros e He. apply Nat.eqb_eq. exact (proj1 (Forall_forall _ _) H4 e He).
  - symmetry. apply forallb_forall. intros e He. apply matchb_spec. exact (proj1 (Forall_forall _ _) H3 e He).
Qed.

Lemma noframe_b_complete fs : NoFrame fs -> noframe_b fs = true.
Proof. intros [H1 H2]. unfold noframe_b. rewrite H1, H2. reflexivity. Qed.

Lemma cllen_hd fs n : CLlen fs n ->
  CLlen fs (decimal_value (hd [] (cl_elems (field_values s_content_length fs)))).
Proof.
  intros H. pose proof H as (_ & Hne & _ & Hd & _). cbv zeta in Hne, Hd.
  destruct (cl_elems (field_values s_content_length fs)) as [|e es] eqn:E; [congruence|].
  cbn [hd]. rewrite (proj1 (Forall_forall _ _) Hd e (or_introl eq_refl)). exact H.
Qed.

Lemma payok_b_complete m minor fs P : PayOk m minor fs P -> payok_b m minor fs P = true.
Proof.
  destruct P as [|b|cps zs ext tls]; cbn [PayOk payok_b].
  - destruct (bytes_eqb m s_CONNECT).
    + intros [H|[(n & H)|H]].
      * rewrite (techunk_b_complete _ _ H). reflexivity.
      * rewrite (cllen_b_complete _ _ (cllen_hd _ _ H)). rewrite !orb_true_r. reflexivity.
      * rewrite (noframe_b_complete _ H). rewrite orb_true_r. reflexivity.
    + apply noframe_b_complete.
  - intros [H1 H2]. rewrite H1, (cllen_b_complete _ _ H2). reflexivity.
  - intros (H1 & H2 & H3 & H4 & H5 & H6). rewrite H1, (techunk_b_complete _ _ H2), (flok_b_complete _ H6).
    apply matchb_spec in H4, H5. rewrite H4, H5. rewrite !andb_true_r. cbn.
    apply forallb_forall. intros [[s e] d] Hc. apply (proj1 (Forall_forall _ _) H3) in Hc.
    cbn in Hc. destruct Hc as (A1 & A2 & A3 & A4). unfold cpiece_b.
    apply matchb_spec in A1, A2. apply Nat.ltb_lt in A3. rewrite A1, A2, A3, A4, Nat.eqb_refl. reflexivity.
Qed.

Theorem rvalid_b_complete T : RValid T -> rvalid_b T = true.
Proof.
  unfold RValid, rvalid_b. intros (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9).
  apply matchb_spec in H1, H2, H3. rewrite H1, H2, H3, H4, (flok_b_complete _ H5), H6, H7, H8.
  rewrite (payok_b_complete _ _ _ _ H9). reflexivity.
Qed.

Theorem rvalid_b_iff T : rvalid_b T = true <-> RValid T.
Proof. split; [apply rvalid_b_sound|apply rvalid_b_complete]. Qed.

(** ** IL103: reading a tree off the bytes *)

(** The bytes before the first [c], and those after it. *)
Fixpoint dsplit (c : byte) (l : bytes) : option (bytes * bytes) :=
  match l with
  | [] => None
  | b :: l' =>
      if byte_eqb b c then Some ([], l')
      else match dsplit c l' with Some (p, r) => Some (b :: p, r) | None => None end
  end.

(** A line: the bytes before the first CR, which must be followed by LF. *)
Definition dline (l : bytes) : option (bytes * bytes) :=
  match dsplit CR l with
  | Some (a, b :: z) => if byte_eqb b LF then Some (a, z) else None
  | _ => None
  end.

(** Field lines up to the empty line. *)
Fixpoint dfields (fuel : nat) (r : bytes) : option (list field * bytes) :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match dline r with
      | None => None
      | Some ([], z) => Some ([], z)
      | Some (l, z) =>
          match dsplit COLON l with
          | None => None
          | Some f => match dfields fuel' z with Some (fs, z') => Some (f :: fs, z') | None => None end
          end
      end
  end.

(** Chunks up to and including the last-chunk line: the size is the
    longest hexadecimal prefix of the line, the data is taken by length. *)
Fixpoint dchunks (fuel : nat) (r : bytes) : option (list (bytes * bytes * bytes) * bytes * bytes * bytes) :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match dline r with
      | None => None
      | Some (l, z) =>
          let (s, e) := span hexb l in
          let n := hex_value s in
          if n =? 0 then Some ([], s, e, z)
          else match skipn n z with
               | a :: b :: z' =>
                   if byte_eqb a CR && byte_eqb b LF then
                     match dchunks fuel' z' with
                     | Some (cps, zs, ext, z'') => Some ((s, e, firstn n z) :: cps, zs, ext, z'')
                     | None => None
                     end
                   else None
               | _ => None
               end
      end
  end.

(** The payload kind is chosen by the (trimmed) framing fields. *)
Definition parse_tree (x : bytes) : option rtree :=
  let fuel := S (length x) in
  match dsplit SP x with
  | None => None
  | Some (m, r1) =>
  match dsplit SP r1 with
  | None => None
  | Some (t, r2) =>
  match dline r2 with
  | None => None
  | Some (v, r3) =>
  match dfields fuel r3 with
  | None => None
  | Some (fls, r4) =>
      let fs := map trimf fls in
      if bytes_eqb m s_CONNECT then Some (mkRT m t v fls PNone)
      else if negb (is_nil_list (field_values s_transfer_encoding fs)) then
        match dchunks fuel r4 with
        | None => None
        | Some (cps, zs, ext, r5) =>
            match dfields fuel r5 with
            | None => None
            | Some (tls, _) => Some (mkRT m t v fls (PChunk cps zs ext tls))
            end
        end
      else if negb (is_nil_list (field_values s_content_length fs)) then Some (mkRT m t v fls (PLen r4))
      else Some (mkRT m t v fls PNone)
  end end end end.

(** The result is checked: valid, and its yield is the input. *)
Definition decode_tree (x : bytes) : option rtree :=
  match parse_tree x with
  | Some T => if rvalid_b T && bytes_eqb (ryield T) x then Some T else None
  | None => None
  end.

(** ** IL104: soundness *)

Theorem decode_sound x T : decode_tree x = Some T -> RValid T /\ ryield T = x.
Proof.
  unfold decode_tree. destruct (parse_tree x) as [T'|]; [|discriminate].
  destruct (rvalid_b T' && bytes_eqb (ryield T') x) eqn:E; [|discriminate].
  intros H. injection H as <-. apply andb_true_iff in E as [E1 E2].
  split; [apply rvalid_b_sound, E1|apply bytes_eqb_eq, E2].
Qed.

(** ** IL105: completeness *)

Lemma dsplit_app c s z : Forall (fun b => not_b c b = true) s -> dsplit c (s ++ c :: z) = Some (s, z).
Proof.
  induction s as [|b s IH]; intros H; cbn.
  - rewrite (proj2 (byte_eqb_eq c c) eq_refl). reflexivity.
  - inversion H as [|? ? Hb Hs]; subst. unfold not_b in Hb. apply negb_true_iff in Hb. rewrite Hb.
    rewrite (IH Hs). reflexivity.
Qed.

Lemma dline_app a z : Forall (fun b => not_b CR b = true) a -> dline (a ++ CRLF_b ++ z) = Some (a, z).
Proof. intros H. unfold dline, CRLF_b. cbn [app]. rewrite (dsplit_app CR a _ H). reflexivity. Qed.

Lemma ncr_app (a b : bytes) : Forall (fun c => not_b CR c = true) a -> Forall (fun c => not_b CR c = true) b ->
  Forall (fun c => not_b CR c = true) (a ++ b).
Proof. intros. apply Forall_app. auto. Qed.

Lemma dfields_ok fls z fuel : Forall FlOk fls -> length fls < fuel ->
  dfields fuel (flat_map ser_field fls ++ CRLF_b ++ z) = Some (fls, z).
Proof.
  revert fuel. induction fls as [|[n r] fls IH]; intros [|fuel] H L; cbn [length] in L; try lia.
  - cbn [flat_map]. cbn [dfields]. rewrite (dline_app [] z (Forall_nil _)). reflexivity.
  - inversion H as [|? ? [Hn Hr] Hok]; subst. cbn [fst snd] in Hn, Hr.
    cbn [dfields flat_map]. unfold ser_field at 1. cbn [fst snd].
    assert (F : Forall (fun b => not_b CR b = true) (n ++ COLON :: r)).
    { apply ncr_app; [exact (ok_sound _ _ _ ncr_name Hn)|constructor; [reflexivity|exact (ok_sound _ _ _ ncr_flr Hr)]]. }
    match goal with |- context [dline ?X] =>
      replace X with ((n ++ COLON :: r) ++ CRLF_b ++ (flat_map ser_field fls ++ CRLF_b ++ z))
      by (rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity) end.
    rewrite (dline_app _ _ F).
    destruct n as [|b n']; [exfalso; exact (name_nonempty Hn)|]. cbn [app].
    change (b :: n' ++ COLON :: r) with ((b :: n') ++ COLON :: r).
    rewrite (dsplit_app COLON (b :: n') r (ok_sound _ _ _ ncol_name Hn)).
    rewrite (IH fuel Hok ltac:(lia)). reflexivity.
Qed.

Lemma span_hex s e : Forall (fun b => hexb b = true) s -> (forall b w, e = b :: w -> hexb b = false) ->
  span hexb (s ++ e) = (s, e).
Proof.
  intros H1 H2. apply span_app; [exact H1|]. destruct e as [|b w]; [exact I|exact (H2 b w eq_refl)].
Qed.

Lemma dchunks_ok cps zs ext z fuel :
  Forall CPieceOk cps -> matches zeros zs -> matches chunk_ext ext -> length cps < fuel ->
  dchunks fuel (flat_map cpiece cps ++ zs ++ ext ++ CRLF_b ++ z) = Some (cps, zs, ext, z).
Proof.
  intros Hc Hz He. revert fuel. induction cps as [|[[s e] d] cps IH]; intros [|fuel] L; cbn [length] in L; try lia.
  - cbn [flat_map app dchunks]. rewrite (app_assoc zs ext).
    rewrite (dline_app _ _ (ncr_app _ _ (ok_sound _ _ _ ncr_zeros Hz) (ok_sound _ _ _ ncr_ext He))).
    rewrite (span_hex zs ext (ok_sound _ _ _ hex_zeros Hz) (ext_not_hex' _ He)).
    rewrite (zeros_value _ Hz). reflexivity.
  - inversion Hc as [|? ? Hp Hc1]; subst. cbn in Hp. destruct Hp as (Hs & He1 & Hpos & Hv).
    cbn [dchunks flat_map]. unfold cpiece at 1.
    match goal with |- context [dline ?X] =>
      replace X with ((s ++ e) ++ CRLF_b ++ (d ++ CRLF_b ++ (flat_map cpiece cps ++ zs ++ ext ++ CRLF_b ++ z)))
      by (rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity) end.
    rewrite (dline_app _ _ (ncr_app _ _ (ok_sound _ _ _ ncr_size Hs) (ok_sound _ _ _ ncr_ext He1))).
    rewrite (span_hex s e (ok_sound _ _ _ hex_size Hs) (ext_not_hex' _ He1)).
    destruct (hex_value s =? 0) eqn:E0; [apply Nat.eqb_eq in E0; lia|].
    set (rest := flat_map cpiece cps ++ zs ++ ext ++ CRLF_b ++ z).
    rewrite Hv. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
    unfold CRLF_b. cbn [app]. rewrite (proj2 (byte_eqb_eq CR CR) eq_refl), (proj2 (byte_eqb_eq LF LF) eq_refl).
    cbn [andb]. unfold rest. rewrite (IH Hc1 fuel ltac:(lia)).
    rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

Lemma len_fields fls : length fls <= length (flat_map ser_field fls).
Proof.
  induction fls as [|f fls IH]; cbn [flat_map length]; [lia|]. rewrite length_app.
  assert (1 <= length (ser_field f)) by (unfold ser_field; rewrite length_app; cbn [length]; lia). lia.
Qed.

Lemma len_chunks cps : length cps <= length (flat_map cpiece cps).
Proof.
  induction cps as [|[[s e] d] cps IH]; cbn [flat_map length]; [lia|]. rewrite length_app.
  assert (1 <= length (cpiece (s, e, d))) by (unfold cpiece; rewrite !length_app; unfold CRLF_b; cbn [length]; lia). lia.
Qed.

Lemma list_elems_nil : list_elems [] = []. Proof. reflexivity. Qed.
Lemma cl_elems_nil : cl_elems [] = []. Proof. reflexivity. Qed.

Lemma parse_complete T : RValid T -> parse_tree (ryield T) = Some T.
Proof.
  intros HT. pose proof HT as (Hm & Ht & Hv & _ & Hfl & _ & _ & _ & Hp).
  destruct T as [m t v fls P]. cbn [rt_m rt_t rt_v rt_fls rt_p] in *.
  unfold parse_tree. set (fuel := S (length (ryield (mkRT m t v fls P)))).
  assert (Lf : length fls < fuel /\ (forall c, (exists cps zs ext tls, P = PChunk cps zs ext tls /\
               (c = length cps \/ c = length tls)) -> c < fuel)).
  { unfold fuel, ryield. cbn [rt_m rt_t rt_v rt_fls rt_p]. rewrite !length_app. cbn [length].
    rewrite !length_app. cbn [length]. rewrite !length_app. pose proof (len_fields fls). split; [lia|].
    intros c (cps & zs & ext & tls & -> & Hc). cbn [pay_bytes]. rewrite !length_app.
    pose proof (len_chunks cps). pose proof (len_fields tls). destruct Hc; subst; lia. }
  destruct Lf as [Lf Lc].
  unfold ryield. cbn [rt_m rt_t rt_v rt_fls rt_p].
  rewrite (dsplit_app SP m _ (ok_sound _ _ _ nsp_method Hm)).
  rewrite (dsplit_app SP t _ (ok_sound _ _ _ nsp_target Ht)).
  rewrite (dline_app v _ (ok_sound _ _ _ ncr_version Hv)).
  rewrite (dfields_ok fls _ fuel Hfl Lf).
  unfold PayOk, rminor, rfs in Hp. cbn [rt_m rt_t rt_v rt_fls rt_p] in Hp.
  destruct P as [|b|cps zs ext tls].
  - destruct (bytes_eqb m s_CONNECT); [reflexivity|].
    destruct Hp as [H1 H2]. rewrite H1, H2. reflexivity.
  - destruct Hp as [Ec (H1 & H2 & _)]. rewrite Ec, H1. cbn [is_nil_list negb].
    destruct (field_values s_content_length (map trimf fls)) eqn:E; [rewrite cl_elems_nil in H2; congruence|].
    reflexivity.
  - destruct Hp as (Ec & Hte & Hc & Hz & He & Htl). rewrite Ec.
    destruct (te_nonempty _ _ Hte) as [Hne _]. rewrite (is_nil_list_false _ Hne). cbn [negb pay_bytes].
    rewrite (dchunks_ok cps zs ext _ fuel Hc Hz He (Lc _ ltac:(do 4 eexists; split; [reflexivity|left; reflexivity]))).
    replace (flat_map ser_field tls ++ CRLF_b) with (flat_map ser_field tls ++ CRLF_b ++ []) by (rewrite app_nil_r; reflexivity).
    rewrite (dfields_ok tls [] fuel Htl (Lc _ ltac:(do 4 eexists; split; [reflexivity|right; reflexivity]))).
    reflexivity.
Qed.

Theorem decode_complete T : RValid T -> decode_tree (ryield T) = Some T.
Proof.
  intros HT. unfold decode_tree. rewrite (parse_complete T HT), (rvalid_b_complete T HT).
  rewrite (proj2 (bytes_eqb_eq _ _) eq_refl). reflexivity.
Qed.

Theorem decode_iff x T : decode_tree x = Some T <-> RValid T /\ ryield T = x.
Proof. split; [apply decode_sound|intros [H <-]; apply decode_complete, H]. Qed.

(** ** IL106: an exact table for the receiver language *)

Definition recv_tbl (x : bytes) : option obs := option_map rview (decode_tree x).

Theorem recv_tbl_exact x v : recv_tbl x = Some v <-> RecvBO x v.
Proof.
  unfold recv_tbl. split.
  - destruct (decode_tree x) as [T|] eqn:E; cbn; [|discriminate]. intros H. injection H as <-.
    apply decode_sound in E as [HT <-]. exists T. auto.
  - intros (T & HT & <- & <-). rewrite (decode_complete T HT). reflexivity.
Qed.

(** The same as an exact table of the tree language in the sense of
    [ILCode]. *)
Theorem recv_exact_table : ExactTable byte obs rtree ryield rview RValid recv_tbl.
Proof. intros x v. rewrite recv_tbl_exact. reflexivity. Qed.

(** Membership in the receiver language is decidable. *)
Corollary recv_dec x v : {RecvBO x v} + {~ RecvBO x v}.
Proof.
  destruct (recv_tbl x) as [v'|] eqn:E.
  - destruct (bytes_eqb (fst (fst v')) (fst (fst v)) && bytes_eqb (snd (fst v')) (snd (fst v)) &&
              bytes_eqb (snd v') (snd v)) eqn:B.
    + left. apply recv_tbl_exact. rewrite E. destruct v' as [[a b] c], v as [[a' b'] c']. cbn in B.
      repeat rewrite andb_true_iff in B. destruct B as [[B1 B2] B3].
      apply bytes_eqb_eq in B1, B2, B3. subst. reflexivity.
    + right. intros H. apply recv_tbl_exact in H. rewrite E in H. injection H as ->.
      destruct v as [[a b] c]. cbn in B. rewrite !(proj2 (bytes_eqb_eq _ _) eq_refl) in B. discriminate B.
  - right. intros H. apply recv_tbl_exact in H. congruence.
Qed.

(** ** IL107: an exact table for the sender language *)

Definition send_tbl (x : bytes) : option obs :=
  match decode_tree x with
  | Some T => if canon_b T then Some (rview T) else None
  | None => None
  end.

Theorem send_tbl_exact x v : send_tbl x = Some v <-> SendBO x v.
Proof.
  unfold send_tbl. split.
  - destruct (decode_tree x) as [T|] eqn:E; [|discriminate].
    destruct (canon_b T) eqn:C; [|discriminate]. intros H. injection H as <-.
    apply decode_sound in E as [HT <-]. apply send_of_tree; assumption.
  - intros H. apply send_canon in H as [(T & HT & Ex & Ev) Hc].
    subst x v. rewrite (decode_complete T HT), (Hc T HT eq_refl). reflexivity.
Qed.

Definition SendTree (T : rtree) : Prop := RValid T /\ canon_b T = true.

Theorem send_exact_table : ExactTable byte obs rtree ryield rview SendTree send_tbl.
Proof.
  intros x v. rewrite send_tbl_exact, send_canon. split.
  - intros [(T & HT & Ex & Ev) Hc]. exists T. split; [split; [exact HT|exact (Hc T HT Ex)]|auto].
  - intros (T & [HT Hc] & Ex & Ev). split; [exists T; auto|].
    intros T' HT' Ex'. rewrite (tree_unique T' T HT' HT (eq_trans Ex' (eq_sym Ex))). exact Hc.
Qed.

(** The writer's language [qw_ok] has the same table. *)
Theorem qw_ok_table : ExactTable byte obs qwrite qw_bytes qw_view qw_ok send_tbl.
Proof.
  intros x v. rewrite send_tbl_exact. split; [apply send_complete|].
  intros (w & Hw & <- & <-). apply send_sound, Hw.
Qed.

Theorem sat_table : ExactTable byte obs qwrite qw_bytes qw_view (Sat qw_ok) send_tbl.
Proof.
  intros x v. rewrite send_tbl_exact. split.
  - intros H. destruct (send_complete x v H) as (w & Hw & Ex & Ev). exists w.
    split; [apply sat_send; rewrite Ex, Ev; exact H|auto].
  - intros (w & Hw & <- & <-). apply sat_send, Hw.
Qed.

(** ** IL108: code properties *)

Lemma recv_nonempty x v : RecvBO x v -> x <> [].
Proof.
  intros (T & _ & <- & _). unfold ryield. destruct (rt_m T); discriminate.
Qed.

(** The receiver language is a prefix code at the byte level.  The proof
    goes through the bridge to the strict parser ([recv_obs],
    [obs_req_bridge]) and its suffix stability ([be_spec_suffix]). *)
Lemma recv_prefix x v s v' : RecvBO x v -> RecvBO (x ++ s) v' -> s = [] /\ v = v'.
Proof.
  intros H H'. apply recv_obs, obs_req_bridge in H, H'. destruct v as [[m t] b].
  pose proof (be_spec_suffix strict x s m t b [] H) as E. cbn in E. rewrite H' in E.
  injection E as Ev Es. split; [exact (eq_sym Es)|congruence].
Qed.

(** Any language whose writes are read by the receiver language is a
    non-empty coherent prefix code. *)
Theorem recv_code_of {W : Type} (enc : W -> bytes) (view : W -> obs) (L : W -> Prop) :
  (forall w, L w -> RecvBO (enc w) (view w)) ->
  NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L.
Proof.
  intros H. split; [|split].
  - intros w Hw. exact (recv_nonempty _ _ (H w Hw)).
  - intros w1 w2 s H1 H2 E. pose proof (H w2 H2) as R2. rewrite <- E in R2.
    exact (proj1 (recv_prefix _ _ _ _ (H w1 H1) R2)).
  - intros w1 w2 H1 H2 E. pose proof (H w2 H2) as R2. rewrite <- E in R2.
    pose proof (H w1 H1) as R1. rewrite <- (app_nil_r (enc w1)) in R2.
    exact (proj2 (recv_prefix _ _ _ _ R1 R2)).
Qed.

Theorem recv_code : NonEmpty ryield RValid /\ PrefixFree ryield RValid /\ Coherent ryield rview RValid.
Proof. apply recv_code_of. intros T HT. exists T. auto. Qed.

Theorem send_code : NonEmpty ryield SendTree /\ PrefixFree ryield SendTree /\ Coherent ryield rview SendTree.
Proof. apply recv_code_of. intros T [HT _]. exists T. auto. Qed.

Theorem qw_ok_recv_code : NonEmpty qw_bytes qw_ok /\ PrefixFree qw_bytes qw_ok /\ Coherent qw_bytes qw_view qw_ok.
Proof. apply recv_code_of. intros w Hw. apply send_canon, send_sound, Hw. Qed.

Theorem sat_code : NonEmpty qw_bytes (Sat qw_ok) /\ PrefixFree qw_bytes (Sat qw_ok) /\
                   Coherent qw_bytes qw_view (Sat qw_ok).
Proof. apply recv_code_of. intros w Hw. apply send_canon, sat_send, Hw. Qed.

Theorem ilp_code : NonEmpty qw_bytes (ILp fam_spec) /\ PrefixFree qw_bytes (ILp fam_spec) /\
                   Coherent qw_bytes qw_view (ILp fam_spec).
Proof. apply recv_code_of. intros w Hw. apply ilp_recv, Hw. Qed.

(** ** IL109: online realizability *)

Theorem recv_online : exists D, OnlineRealizes byte obs rtree ryield rview D RValid.
Proof.
  apply online_char. destruct recv_code as (H1 & H2 & H3).
  split; [exact H1|split; [exact H2|split; [exact H3|exists recv_tbl; exact recv_exact_table]]].
Qed.

Theorem send_online : exists D, OnlineRealizes byte obs rtree ryield rview D SendTree.
Proof.
  apply online_char. destruct send_code as (H1 & H2 & H3).
  split; [exact H1|split; [exact H2|split; [exact H3|exists send_tbl; exact send_exact_table]]].
Qed.

Theorem qw_ok_online : exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D qw_ok.
Proof.
  apply online_char. destruct qw_ok_recv_code as (H1 & H2 & H3).
  split; [exact H1|split; [exact H2|split; [exact H3|exists send_tbl; exact qw_ok_table]]].
Qed.

Theorem sat_online : exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D (Sat qw_ok).
Proof.
  apply online_char. destruct sat_code as (H1 & H2 & H3).
  split; [exact H1|split; [exact H2|split; [exact H3|exists send_tbl; exact sat_table]]].
Qed.

(** For the persistent language the table is the open part: an exact
    table for [ILp fam_spec] exists iff [ILp fam_spec] is online
    realizable, and [recv_tbl] is one exactly when every received pair is
    representable. *)
Theorem ilp_online_iff :
  (exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D (ILp fam_spec)) <->
  exists tbl, ExactTable byte obs qwrite qw_bytes qw_view (ILp fam_spec) tbl.
Proof.
  rewrite online_char. destruct ilp_code as (H1 & H2 & H3). split.
  - intros (_ & _ & _ & H). exact H.
  - intros H. auto.
Qed.

Theorem ilp_recv_tbl :
  ExactTable byte obs qwrite qw_bytes qw_view (ILp fam_spec) recv_tbl <-> (forall x v, RecvBO x v -> Repr x v).
Proof.
  split.
  - intros H x v Hr. apply recv_tbl_exact, H in Hr as (w & _ & Ex & Ev). exists w. auto.
  - intros H x v. rewrite recv_tbl_exact. split.
    + intros Hr. destruct (H x v Hr) as (w & Ex & Ev). exists w. split; [apply ilp_recv; rewrite Ex, Ev; exact Hr|auto].
    + intros (w & Hw & <- & <-). apply ilp_recv, Hw.
Qed.

(** and that is false: HTTP/1.0 is received but not representable. *)
Corollary ilp_not_recv_tbl : ~ ExactTable byte obs qwrite qw_bytes qw_view (ILp fam_spec) recv_tbl.
Proof.
  rewrite ilp_recv_tbl. intros H. apply x10_not_repr, H. exists t_version. split; [|split; reflexivity].
  destruct t_version_iso as [HT _]. exact HT.
Qed.

(** ** IL110: closure *)

Theorem decode_closure :
  (forall T, rvalid_b T = true <-> RValid T) /\
  (forall x T, decode_tree x = Some T <-> RValid T /\ ryield T = x) /\
  (forall x v, recv_tbl x = Some v <-> RecvBO x v) /\
  (forall x v, send_tbl x = Some v <-> SendBO x v) /\
  ExactTable byte obs qwrite qw_bytes qw_view qw_ok send_tbl /\
  (NonEmpty ryield RValid /\ PrefixFree ryield RValid /\ Coherent ryield rview RValid) /\
  (NonEmpty ryield SendTree /\ PrefixFree ryield SendTree /\ Coherent ryield rview SendTree) /\
  (exists D, OnlineRealizes byte obs rtree ryield rview D RValid /\
             forall cs, run_chunks byte obs D (oinit D) cs = run D (oinit D) (concat cs)) /\
  (exists D, OnlineRealizes byte obs rtree ryield rview D SendTree /\
             forall cs, run_chunks byte obs D (oinit D) cs = run D (oinit D) (concat cs)) /\
  (exists D, OnlineRealizes byte obs qwrite qw_bytes qw_view D qw_ok /\
             forall cs, run_chunks byte obs D (oinit D) cs = run D (oinit D) (concat cs)) /\
  ~ ExactTable byte obs qwrite qw_bytes qw_view (ILp fam_spec) recv_tbl.
Proof.
  split; [exact rvalid_b_iff|]. split; [exact decode_iff|]. split; [exact recv_tbl_exact|].
  split; [exact send_tbl_exact|]. split; [exact qw_ok_table|]. split; [exact recv_code|].
  split; [exact send_code|].
  split; [destruct recv_online as (D & H); exists D; split; [exact H|intros cs; apply chunk_invariance]|].
  split; [destruct send_online as (D & H); exists D; split; [exact H|intros cs; apply chunk_invariance]|].
  split; [destruct qw_ok_online as (D & H); exists D; split; [exact H|intros cs; apply chunk_invariance]|].
  exact ilp_not_recv_tbl.
Qed.
