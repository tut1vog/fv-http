(** * IL-IV-C2: an independent receiver grammar and the gap decomposition (IL91–IL100)

    IL-IV-C1 described the receiver language only as [ObsReq], the
    observation of [Req strict].  Here it is described independently, as
    the yield of a parse tree:

    - [rtree]: request line (method, target, version), raw field lines
      (name, the bytes after the colon), and a payload: none, a
      length-delimited body, or chunk pieces (size, extension, data), a
      last-chunk line and raw trailer lines;
    - [ryield], [rview]: the bytes and the observation of a tree;
    - [RValid]: ABNF membership of each element and the field semantics
      (trimmed values, [target_ok], [host_ok], [conn_noctl], the strict
      framing rules).

    [RValid], [ryield] and [rview] do not mention [spec], [exec_fuel],
    [be_spec], [Req], [Head], [Body], [Fields], [Chunked], [pline] or
    [line]; they use ABNF rules, byte operations ([ser_field], [trim],
    [version_of], [hex_value], [decimal_value]) and the field-semantics
    functions of [Spec] ([field_values], [list_elems], [cl_elems],
    [coding_name], [target_ok], [host_ok], [conn_noctl]).

    Results.

    - IL95 [recv_sound]: a valid tree's yield is accepted completely.
    - IL96 [recv_complete]: every complete acceptance is the yield of a
      valid tree.  [recv_obs]: [RecvBO = ObsReq].
    - IL97: [canon_b], seven decidable clauses on a tree, none of which
      mentions the sender grammar, [qw_ok], [Sat] or an IL.
    - [tree_unique]: valid trees with the same yield are equal (the
      receiver grammar is unambiguous).
    - IL98 [send_canon]: [SendBO = RecvBO ∧ Canonical].
    - IL99 [recv_gap], [gap_classes], [ilp_gap]: a received string is
      outside the sender language exactly when its (unique) tree breaks one
      of the seven clauses ([canon_classes]: the clauses are exhaustive);
      [classes_independent]: each clause is broken by a valid tree that
      keeps the other six.  Persistent writes outside the sender language:
      [w_ows_gap], [w_conn_gap], [w_tec_gap], [w_ext_gap], [w_trl_gap]
      ([w_ext_not_sat] settles the IL-IV-B candidate).  [repr_version]: the
      version class has no representable member; the size class has the
      received witness [x_inc], whose representability is open.
    - IL100 [recv_closure]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Exec Grammar Main Sound Dead SpRun Complete H1Ser FwdSer ReqFwd
  ILCore ILCode ILByte ILProfile ILSender ILSyntax.
Import ListNotations.

(** ** IL92: lines, fields and their normalization *)

Definition trimf (f : field) : field := (fst f, trim (snd f)).

(** A raw field line: its name and the bytes after the colon. *)
Definition FlOk (f : field) : Prop := matches field_name (fst f) /\ matches field_line_rest (snd f).

(** ** IL93–IL94: the parse tree *)

Inductive rpay :=
| PNone
| PLen (b : bytes)
| PChunk (cps : list (bytes * bytes * bytes)) (zs ext : bytes) (tls : list field).

Record rtree := mkRT { rt_m : bytes; rt_t : bytes; rt_v : bytes; rt_fls : list field; rt_p : rpay }.

Definition cpiece (c : bytes * bytes * bytes) : bytes :=
  let '(s, e, d) := c in s ++ e ++ CRLF_b ++ d ++ CRLF_b.
Definition cdata (c : bytes * bytes * bytes) : bytes := let '(_, _, d) := c in d.
Definition CPieceOk (c : bytes * bytes * bytes) : Prop :=
  let '(s, e, d) := c in
  matches chunk_size s /\ matches chunk_ext e /\ 0 < hex_value s /\ hex_value s = length d.

Definition pay_bytes (P : rpay) : bytes :=
  match P with
  | PNone => []
  | PLen b => b
  | PChunk cps zs ext tls =>
      flat_map cpiece cps ++ zs ++ ext ++ CRLF_b ++ flat_map ser_field tls ++ CRLF_b
  end.

Definition pay_body (P : rpay) : bytes :=
  match P with PNone => [] | PLen b => b | PChunk cps _ _ _ => concat (map cdata cps) end.

Definition ryield (T : rtree) : bytes :=
  rt_m T ++ SP :: rt_t T ++ SP :: rt_v T ++ CRLF_b ++ flat_map ser_field (rt_fls T) ++ CRLF_b ++
  pay_bytes (rt_p T).

Definition rview (T : rtree) : obs := (rt_m T, rt_t T, pay_body (rt_p T)).
Definition rminor (T : rtree) : nat := snd (version_of (rt_v T)).
Definition rfs (T : rtree) : list field := map trimf (rt_fls T).

(** The strict framing rules (RFC 9112 §6). *)
Definition TEchunk (minor : nat) (fs : list field) : Prop :=
  let te := list_elems (field_values s_transfer_encoding fs) in
  Forall (matches transfer_coding) te /\ map coding_name te = [s_chunked] /\
  has_semi (last te []) = false /\ existsb comp_param te = false /\
  field_values s_content_length fs = [] /\ minor <> 0.

Definition CLlen (fs : list field) (n : nat) : Prop :=
  let cl := field_values s_content_length fs in
  field_values s_transfer_encoding fs = [] /\ cl_elems cl <> [] /\
  Forall (matches content_length) (cl_elems cl) /\ Forall (fun e => decimal_value e = n) (cl_elems cl) /\
  length (cl_pieces cl) <= 1.

Definition NoFrame (fs : list field) : Prop :=
  field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs = [].

(** CONNECT: no content, whatever the framing fields (which must still be
    valid). *)
Definition PayOk (m : bytes) (minor : nat) (fs : list field) (P : rpay) : Prop :=
  match P with
  | PNone =>
      if bytes_eqb m s_CONNECT then TEchunk minor fs \/ (exists n, CLlen fs n) \/ NoFrame fs
      else NoFrame fs
  | PLen b => bytes_eqb m s_CONNECT = false /\ CLlen fs (length b)
  | PChunk cps zs ext tls =>
      bytes_eqb m s_CONNECT = false /\ TEchunk minor fs /\ Forall CPieceOk cps /\
      matches zeros zs /\ matches chunk_ext ext /\ Forall FlOk tls
  end.

Definition RValid (T : rtree) : Prop :=
  matches method_r (rt_m T) /\ matches request_target (rt_t T) /\ matches HTTP_version (rt_v T) /\
  fst (version_of (rt_v T)) = 1 /\ Forall FlOk (rt_fls T) /\
  target_ok strict (rt_m T) (rt_t T) = true /\ host_ok (rminor T) (rfs T) = true /\
  conn_noctl (rfs T) = true /\ PayOk (rt_m T) (rminor T) (rfs T) (rt_p T).

Definition RecvBO (x : bytes) (v : obs) : Prop := exists T, RValid T /\ ryield T = x /\ rview T = v.

(** ** IL95: soundness *)

Lemma flush_strict_raw pos n r : matches field_line_rest r ->
  flush strict pos (Some (n, r)) = Some [(n, trim r)].
Proof.
  intros H. apply matchb_spec in H. unfold flush, fvalue, frule.
  destruct pos; simpl; rewrite ?H; reflexivity.
Qed.

Lemma fields_build pos fls : forall cur o first z,
  flush strict pos cur = Some o -> Forall FlOk fls ->
  Fields strict pos cur first (flat_map ser_field fls ++ CRLF_b ++ z) (o ++ map trimf fls) z.
Proof.
  induction fls as [|[n r] fls IH]; intros cur o first z Hf Hok.
  - cbn. rewrite app_nil_r. eapply F_end; [|exact Hf].
    exact (pline_strict pos [] z (Forall_nil _)).
  - inversion Hok as [|? ? [Hn Hr] Hok']; subst. cbn [fst snd] in Hn, Hr.
    match goal with |- Fields _ _ _ _ ?X _ _ =>
      assert (E : X = (n ++ COLON :: r) ++ CR :: LF :: (flat_map ser_field fls ++ CRLF_b ++ z))
        by (cbn [flat_map]; unfold ser_field, CRLF_b; cbn [fst snd]; rewrite <- ?app_assoc; cbn [app];
            rewrite <- ?app_assoc; reflexivity) end.
    rewrite E.
    change (o ++ map trimf ((n, r) :: fls)) with (o ++ ([(n, trim r)] ++ map trimf fls)).
    eapply (F_field strict pos cur first _ _ n r).
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hn)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_flr Hr)].
    + exact Hn.
    + exact Hf.
    + exact (IH _ _ false z (flush_strict_raw pos n r Hr) Hok').
Qed.

Lemma lff_zeros : alpha_ok lff zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma lff_chunk_ext : alpha_ok lff chunk_ext = true. Proof. vm_compute. reflexivity. Qed.

Lemma chunks_build cps zs ext tls y :
  Forall CPieceOk cps -> matches zeros zs -> matches chunk_ext ext -> Forall FlOk tls ->
  Chunked strict (pay_bytes (PChunk cps zs ext tls) ++ y) (concat (map cdata cps)) (map trimf tls) y.
Proof.
  intros Hok Hz He Ht. induction cps as [|[[s e] d] cps IH].
  - cbn [pay_bytes flat_map concat map app].
    apply (C_last strict _ (flat_map ser_field tls ++ CRLF_b ++ y) zs ext).
    + replace ((zs ++ ext ++ CRLF_b ++ flat_map ser_field tls ++ CRLF_b) ++ y)
        with ((zs ++ ext) ++ CR :: LF :: (flat_map ser_field tls ++ CRLF_b ++ y))
        by (unfold CRLF_b; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity).
      apply line_strict_chunk. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_zeros Hz)|exact (alpha_ok_sound _ _ _ lff_chunk_ext He)].
    + exact Hz.
    + exact He.
    + change (map trimf tls) with ([] ++ map trimf tls). apply fields_build; [reflexivity|exact Ht].
  - inversion Hok as [|? ? Hc Hok']; subst. cbn in Hc. destruct Hc as (Hs & He' & Hp & Hv). specialize (IH Hok').
    cbn [pay_bytes] in IH |- *. cbn [flat_map concat map cdata].
    set (rest := flat_map cpiece cps ++ zs ++ ext ++ CRLF_b ++ flat_map ser_field tls ++ CRLF_b) in *.
    rewrite <- (app_assoc (cpiece (s, e, d))). fold rest.
    replace ((cpiece (s, e, d) ++ rest) ++ y) with ((s ++ e) ++ CR :: LF :: (d ++ CR :: LF :: (rest ++ y)))
      by (unfold cpiece, CRLF_b; rewrite <- ?app_assoc; cbn [app]; rewrite <- ?app_assoc; reflexivity).
    eapply (C_chunk strict _ _ s e d).
    + apply line_strict_chunk. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_chunk_size Hs)|exact (alpha_ok_sound _ _ _ lff_chunk_ext He')].
    + exact Hs.
    + exact He'.
    + exact Hp.
    + symmetry. exact Hv.
    + reflexivity.
    + exact IH.
Qed.

Lemma te_nonempty minor fs : TEchunk minor fs ->
  field_values s_transfer_encoding fs <> [] /\ list_elems (field_values s_transfer_encoding fs) <> [].
Proof.
  intros (_ & Hc & _). split; intros E.
  - rewrite E in Hc. discriminate Hc.
  - rewrite E in Hc. discriminate Hc.
Qed.

Lemma last_one (l : list bytes) : l = [s_chunked] -> last l [] = s_chunked.
Proof. intros ->. reflexivity. Qed.

Lemma te_framing minor fs : TEchunk minor fs ->
  exists f, Framing strict minor fs f.
Proof.
  intros Ht. pose proof (te_nonempty _ _ Ht) as [N1 N2]. destruct Ht as (Hf & Hc & Hs & Hp & Hcl & Hm).
  eexists. apply FR_chunked; first [assumption | apply last_one; exact Hc
    | intros H; exfalso; first [contradiction | congruence]
    | intros H; rewrite ?Hs, ?Hp in H; discriminate H].
Qed.

Lemma te_chunked_body minor fs x b tr : TEchunk minor fs -> Chunked strict x b tr [] ->
  exists f, Body strict minor fs x b tr [] f.
Proof.
  intros Ht HC. pose proof (te_nonempty _ _ Ht) as [N1 N2]. destruct Ht as (Hf & Hc & Hs & Hp & Hcl & Hm).
  eexists. apply B_chunked; first [assumption | exact HC | apply last_one; exact Hc
    | intros H; exfalso; first [contradiction | congruence]
    | intros H; rewrite ?Hs, ?Hp in H; discriminate H].
Qed.

Lemma cllen_framing minor fs n : CLlen fs n -> Framing strict minor fs false.
Proof.
  intros (Hte & Hne & Hm & Hd & Hp). eapply FR_length; eauto. intros H. lia.
Qed.

Lemma cllen_body minor fs b : CLlen fs (length b) -> Body strict minor fs (b ++ []) b [] [] false.
Proof.
  intros (Hte & Hne & Hm & Hd & Hp). eapply B_length; eauto. intros H. lia.
Qed.

Theorem recv_sound T : RValid T -> ObsReq (ryield T) (rview T).
Proof.
  destruct T as [m t v fls P]. unfold RValid, rminor, rfs. cbn [rt_m rt_t rt_v rt_fls rt_p].
  intros (Hm & Ht & Hv & Hmaj & Hfl & Htg & Hho & Hcn & Hp).
  destruct (version_of v) as [maj minor] eqn:Ever. cbn in Hmaj, Hho, Hp. subst maj.
  assert (Hh : Head strict (ryield (mkRT m t v fls P)) (m, t, (1, minor)) (map trimf fls) (pay_bytes P)).
  { unfold ryield. cbn [rt_m rt_t rt_v rt_fls rt_p].
    match goal with |- Head _ ?X _ _ _ =>
      assert (E : X = (m ++ SP :: t ++ SP :: v) ++ CR :: LF :: (flat_map ser_field fls ++ CRLF_b ++ pay_bytes P))
        by (unfold CRLF_b; repeat (cbn [app]; repeat rewrite <- app_assoc); reflexivity) end.
    rewrite E.
    rewrite <- Ever. eapply H_start.
    - apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_method Hm)|].
      constructor; [reflexivity|]. apply Forall_app.
      split; [exact (alpha_ok_sound _ _ _ lff_target Ht)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_version Hv)].
    - exact (RL_strict strict m t v Hm Ht Hv).
    - change (map trimf fls) with ([] ++ map trimf fls). apply fields_build; [reflexivity|exact Hfl]. }
  apply obs_req_unfold. unfold rview. cbn [rt_m rt_t rt_p].
  destruct P as [|b|cps zs ext tls]; cbn [PayOk pay_body pay_bytes] in Hp, Hh |- *.
  - destruct (bytes_eqb m s_CONNECT) eqn:Ec.
    + assert (Hf : exists f, Framing strict minor (map trimf fls) f).
      { destruct Hp as [Hte|[(n & Hcl)|(Hte & Hcl)]].
        - exact (te_framing _ _ Hte).
        - exists false. exact (cllen_framing _ _ _ Hcl).
        - exists false. apply FR_none; assumption. }
      destruct Hf as (f & Hf).
      exists 1, minor, (map trimf fls), [], [], f. repeat split; auto.
      unfold ReqBody. rewrite Ec. auto.
    + destruct Hp as (Hte & Hcl).
      exists 1, minor, (map trimf fls), [], [], false. repeat split; auto.
      unfold ReqBody. rewrite Ec. apply B_none; assumption.
  - destruct Hp as (Ec & Hcl).
    exists 1, minor, (map trimf fls), b, [], false. repeat split; auto.
    unfold ReqBody. rewrite Ec. pose proof (cllen_body minor _ b Hcl) as HB. rewrite app_nil_r in HB. exact HB.
  - destruct Hp as (Ec & Hte & Hok & Hz & He & Htl).
    pose proof (chunks_build cps zs ext tls [] Hok Hz He Htl) as HC. rewrite app_nil_r in HC.
    destruct (te_chunked_body _ _ _ _ _ Hte HC) as (f & HB).
    exists 1, minor, (map trimf fls), (pay_bytes (PChunk cps zs ext tls)), (map trimf tls), f.
    repeat split; auto. unfold ReqBody. rewrite Ec. exact HB.
Qed.

(** ** IL96: completeness *)

Lemma line_inv x c x1 : line false false x = LOk c x1 -> x = c ++ CR :: LF :: x1.
Proof.
  rewrite line_nocr. unfold next_line. destruct (split_lf x) as [[raw x']|] eqn:E; try discriminate.
  destruct (strip_cr raw) as [c'|] eqn:Es; try discriminate. intros H. injection H as <- <-.
  apply split_lf_spec in E as [-> _]. apply strip_cr_some in Es. subst raw. rewrite <- app_assoc. reflexivity.
Qed.

Lemma pline_strict_eq pos x : pline strict pos x = line false false x.
Proof. destruct pos; reflexivity. Qed.

Lemma flush_strict_inv pos n r o : flush strict pos (Some (n, r)) = Some o ->
  matches field_line_rest r /\ o = [(n, trim r)].
Proof.
  unfold flush, fvalue, frule. destruct pos; simpl; destruct (matchb field_line_rest r) eqn:E; intros H;
    try discriminate H; injection H as <-; split; [apply matchb_spec; exact E|reflexivity|
    apply matchb_spec; exact E|reflexivity|apply matchb_spec; exact E|reflexivity].
Qed.

Lemma fields_inv pos cur first x fs x' : Fields strict pos cur first x fs x' ->
  exists o fls, flush strict pos cur = Some o /\ x = flat_map ser_field fls ++ CRLF_b ++ x' /\
    Forall FlOk fls /\ fs = o ++ map trimf fls.
Proof.
  induction 1 as [cur first x x' o Hl Hf|cur first x x1 n r o fs x' Hl Hn Hf HF IH
                 |cur first x x1 n w r o fs x' Hw|x x1 b c fs x' Hc|first x x1 n r b c k fs x' Hu].
  - rewrite pline_strict_eq in Hl. apply line_inv in Hl. exists o, []. split; [exact Hf|].
    split; [exact Hl|]. split; [constructor|]. rewrite app_nil_r. reflexivity.
  - destruct IH as (o1 & fls & Hf1 & Ex1 & Hok & Efs). apply flush_strict_inv in Hf1 as [Hr ->].
    rewrite pline_strict_eq in Hl. apply line_inv in Hl.
    exists o, ((n, r) :: fls). split; [exact Hf|]. split.
    + rewrite Hl, Ex1. cbn [flat_map]. unfold ser_field, CRLF_b. cbn [fst snd].
      repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity.
    + split; [constructor; [split; assumption|exact Hok]|]. rewrite Efs. reflexivity.
  - exfalso. destruct pos; discriminate Hw.
  - exfalso. discriminate Hc.
  - exfalso. destruct pos; discriminate Hu.
Qed.

Lemma chunked_inv x d tr x' : Chunked strict x d tr x' ->
  exists cps zs ext tls, x = pay_bytes (PChunk cps zs ext tls) ++ x' /\ Forall CPieceOk cps /\
    matches zeros zs /\ matches chunk_ext ext /\ Forall FlOk tls /\ d = concat (map cdata cps) /\
    tr = map trimf tls.
Proof.
  induction 1 as [x x1 zs ext tr x' E Hz He HF|x x1 hs ext d x2 data tr x' E Hh He Hp Hl Hx1 HC IH].
  - change (bare_cr_chunk strict) with false in E. apply line_inv in E.
    destruct (fields_inv _ _ _ _ _ _ HF) as (o & fls & Hf & Ex1 & Hok & Etr). cbn in Hf. injection Hf as <-.
    exists [], zs, ext, fls. split.
    + rewrite E, Ex1. cbn [pay_bytes flat_map]. unfold CRLF_b. repeat (cbn [app]; repeat rewrite <- app_assoc).
      reflexivity.
    + repeat split; auto.
  - change (bare_cr_chunk strict) with false in E. apply line_inv in E.
    destruct IH as (cps & zs & ext' & tls & Ex2 & Hok & Hz & He' & Ht & Ed & Etr).
    exists ((hs, ext, d) :: cps), zs, ext', tls. split.
    + rewrite E, Hx1, Ex2. cbn [pay_bytes flat_map cpiece]. unfold CRLF_b.
      repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity.
    + split; [constructor; [cbn; repeat split; auto|exact Hok]|]. repeat split; auto.
      cbn [map concat cdata]. rewrite Ed. reflexivity.
Qed.

Lemma te_of minor fs :
  let tel := list_elems (field_values s_transfer_encoding fs) in
  Forall (matches transfer_coding) tel ->
  (field_values s_content_length fs <> [] -> te_with_cl strict = true) ->
  (minor = 0 -> te_in_http10 strict = true) ->
  (map coding_name tel <> [s_chunked] -> other_codings strict = true) ->
  (has_semi (last tel []) = true -> chunked_params strict = true) ->
  (existsb comp_param tel = true -> comp_params strict = true) ->
  TEchunk minor fs.
Proof.
  intros tel Hf Hcl Hm Ho Hs Hc. unfold TEchunk. cbv zeta. change (list_elems (field_values s_transfer_encoding fs)) with tel. split; [exact Hf|]. split.
  { destruct (map coding_name tel) as [|c [|c' l]] eqn:Em.
    - exfalso. specialize (Ho ltac:(discriminate)). discriminate Ho.
    - destruct (bytes_eqb c s_chunked) eqn:Eb; [apply bytes_eqb_eq in Eb; subst; reflexivity|].
      exfalso. assert (N : [c] <> [s_chunked]).
      { intros E. injection E as ->. rewrite (proj2 (bytes_eqb_eq s_chunked s_chunked) eq_refl) in Eb.
        discriminate Eb. }
      specialize (Ho N). discriminate Ho.
    - exfalso. specialize (Ho ltac:(discriminate)). discriminate Ho. }
  split; [destruct (has_semi (last tel [])); [specialize (Hs eq_refl); discriminate Hs|reflexivity]|].
  split; [destruct (existsb comp_param tel); [specialize (Hc eq_refl); discriminate Hc|reflexivity]|].
  split.
  - destruct (field_values s_content_length fs); [reflexivity|].
    exfalso. specialize (Hcl ltac:(discriminate)). discriminate Hcl.
  - intros E. specialize (Hm E). discriminate Hm.
Qed.

Lemma cl_of fs n :
  field_values s_transfer_encoding fs = [] ->
  cl_elems (field_values s_content_length fs) <> [] ->
  Forall (matches content_length) (cl_elems (field_values s_content_length fs)) ->
  Forall (fun e => decimal_value e = n) (cl_elems (field_values s_content_length fs)) ->
  (1 < length (cl_pieces (field_values s_content_length fs)) -> cl_duplicates strict = true) ->
  CLlen fs n.
Proof.
  intros Hte Hne Hm Hd Hdup. repeat split; auto.
  destruct (Nat.lt_ge_cases 1 (length (cl_pieces (field_values s_content_length fs)))) as [H|H]; [|exact H].
  specialize (Hdup H). discriminate Hdup.
Qed.

Lemma reqline_inv c rl : ReqLine strict c rl ->
  exists m t v, c = m ++ SP :: t ++ SP :: v /\ matches method_r m /\ matches request_target t /\
    matches HTTP_version v /\ fst (fst rl) = m /\ snd (fst rl) = t /\ snd rl = version_of v.
Proof.
  destruct 1 as [m t v Hm Ht Hv|w0 m w1 t w2 v w3 Hl]; [|discriminate Hl].
  exists m, t, v. repeat split; auto.
Qed.

Theorem recv_complete x v : ObsReq x v -> RecvBO x v.
Proof.
  destruct v as [[m t] b]. intros H.
  apply obs_req_unfold in H as (maj & minor & fs & x1 & tr & forced & Hh & Hmaj & Htg & Hho & Hcn & Hrb).
  inversion Hh as [x0 x1' rl fs0 x'' Hs|x0 c x1' rl fs0 x'' Hpl Hrl HF]; [discriminate Hs|]. subst.
  destruct (reqline_inv _ _ Hrl) as (m0 & t0 & v0 & -> & Hm & Ht & Hv & E1 & E2 & Ever).
  cbn [fst snd] in E1, E2, Ever. subst m0 t0.
  rewrite pline_strict_eq in Hpl. apply line_inv in Hpl.
  destruct (fields_inv _ _ _ _ _ _ HF) as (o & fls & Hf & Ex1 & Hok & Efs). cbn in Hf. injection Hf as <-.
  cbn in Efs. subst fs.
  assert (HP : exists P, PayOk m minor (map trimf fls) P /\ pay_bytes P = x1 /\ pay_body P = b).
  { unfold ReqBody in Hrb. destruct (bytes_eqb m s_CONNECT) eqn:Ec.
    - destruct Hrb as (-> & -> & <- & HFr). exists PNone. cbn [PayOk pay_bytes pay_body]. rewrite Ec.
      split; [|auto]. inversion HFr as [? ? ? ? ? ? ? ? ? Hf2|n ? ? ? ? ?|]; subst.
      + left. eapply te_of; eauto.
      + right. left. exists n. eapply cl_of; eauto.
      + right. right. split; assumption.
    - inversion Hrb as [x2 b2 tr2 x2' ? ? ? ? ? ? ? ? ? HC|x2 n b2 x2' ? ? ? ? ? Hx Hn|x2 ? ?]; subst.
      + destruct (chunked_inv _ _ _ _ HC) as (cps & zs & ext & tls & Ex & Hc & Hz & He & Ht' & Ed & Etr).
        exists (PChunk cps zs ext tls). rewrite app_nil_r in Ex. split; [|auto].
        cbn [PayOk]. split; [exact Ec|]. split; [eapply te_of; eauto|]. auto.
      + exists (PLen b). cbn [PayOk pay_bytes pay_body]. split; [split; [exact Ec|eapply cl_of; eauto]|].
        rewrite app_nil_r. auto.
      + exists PNone. cbn [PayOk pay_bytes pay_body]. rewrite Ec. repeat split; auto. }
  destruct HP as (P & Hp & Ex & Eb).
  exists (mkRT m t v0 fls P). unfold RValid, rminor, rfs, ryield, rview. cbn [rt_m rt_t rt_v rt_fls rt_p].
  rewrite <- Ever. cbn [fst snd]. split; [repeat split; auto|]. split; [|rewrite Eb; reflexivity].
  rewrite Hpl, Ex1, Ex. unfold CRLF_b. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity.
Qed.

Theorem recv_obs x v : RecvBO x v <-> ObsReq x v.
Proof. split; [intros (T & H & <- & <-); apply recv_sound, H|apply recv_complete]. Qed.

Theorem ilp_recv w : ILp fam_spec w <-> RecvBO (qw_bytes w) (qw_view w).
Proof. rewrite recv_obs. apply ilp_obs. Qed.

(** ** The receiver grammar is unambiguous *)

Definition not_b (c b : byte) : bool := negb (byte_eqb b c).
Definition hexb (b : byte) : bool := matchb HEXDIG [b].
Definition zerob (b : byte) : bool := byte_eqb b x30.

Lemma nsp_method : alpha_ok (not_b SP) method_r = true. Proof. vm_compute. reflexivity. Qed.
Lemma nsp_target : alpha_ok (not_b SP) request_target = true. Proof. vm_compute. reflexivity. Qed.
Lemma ncr_version : alpha_ok (not_b CR) HTTP_version = true. Proof. vm_compute. reflexivity. Qed.
Lemma ncol_name : alpha_ok (not_b COLON) field_name = true. Proof. vm_compute. reflexivity. Qed.
Lemma ncr_name : alpha_ok (not_b CR) field_name = true. Proof. vm_compute. reflexivity. Qed.
Lemma ncr_flr : alpha_ok (not_b CR) field_line_rest = true. Proof. vm_compute. reflexivity. Qed.
Lemma ncr_size : alpha_ok (not_b CR) chunk_size = true. Proof. vm_compute. reflexivity. Qed.
Lemma ncr_ext : alpha_ok (not_b CR) chunk_ext = true. Proof. vm_compute. reflexivity. Qed.
Lemma ncr_zeros : alpha_ok (not_b CR) zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma hex_size : alpha_ok hexb chunk_size = true. Proof. vm_compute. reflexivity. Qed.
Lemma hex_zeros : alpha_ok hexb zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma zero_zeros : alpha_ok zerob zeros = true. Proof. vm_compute. reflexivity. Qed.
Lemma ext_first : first_ok (fun b => negb (hexb b)) chunk_ext = true. Proof. vm_compute. reflexivity. Qed.

Lemma name_nonempty : ~ matches field_name [].
Proof. intros H. apply matchb_spec in H. vm_compute in H. discriminate H. Qed.

Lemma split_sep c s s' z z' :
  Forall (fun b => not_b c b = true) s -> Forall (fun b => not_b c b = true) s' ->
  s ++ c :: z = s' ++ c :: z' -> s = s' /\ z = z'.
Proof.
  assert (Hc : not_b c c = false) by (unfold not_b; rewrite (proj2 (byte_eqb_eq c c) eq_refl); reflexivity).
  revert s'. induction s as [|b s IH]; intros [|b' s'] H H' E; cbn in E.
  - injection E as ->. auto.
  - injection E as Eb _. subst b'. inversion H' as [|? ? Hb _]. congruence.
  - injection E as Eb _. subst b. inversion H as [|? ? Hb _]. congruence.
  - injection E as -> E. inversion H; inversion H'; subst.
    destruct (IH s' ltac:(assumption) ltac:(assumption) E) as [-> ->]. auto.
Qed.

Lemma prefix_unique (P : byte -> bool) s s' e e' :
  Forall (fun b => P b = true) s -> Forall (fun b => P b = true) s' ->
  (forall b w, e = b :: w -> P b = false) -> (forall b w, e' = b :: w -> P b = false) ->
  s ++ e = s' ++ e' -> s = s' /\ e = e'.
Proof.
  revert s'. induction s as [|b s IH]; intros [|b' s'] H H' He He' E; cbn in E.
  - auto.
  - inversion H' as [|? ? Hb _]. rewrite (He b' (s' ++ e') E) in Hb. discriminate Hb.
  - inversion H as [|? ? Hb _]. rewrite (He' b (s ++ e) (eq_sym E)) in Hb. discriminate Hb.
  - injection E as -> E. inversion H; inversion H'; subst.
    destruct (IH s' ltac:(assumption) ltac:(assumption) He He' E) as [-> ->]. auto.
Qed.

Lemma app_same_len (a a' b b' : bytes) : length a = length a' -> a ++ b = a' ++ b' -> a = a' /\ b = b'.
Proof.
  revert a'. induction a as [|c a IH]; intros [|c' a'] L E; cbn in *; try discriminate L; auto.
  injection E as -> E. injection L as L. destruct (IH a' L E) as [-> ->]. auto.
Qed.

Lemma ok_sound P r w : alpha_ok P r = true -> matches r w -> Forall (fun b => P b = true) w.
Proof. apply alpha_ok_sound. Qed.

(** Field lines followed by the empty line. *)
Lemma fields_unique fls fls' z z' : Forall FlOk fls -> Forall FlOk fls' ->
  flat_map ser_field fls ++ CRLF_b ++ z = flat_map ser_field fls' ++ CRLF_b ++ z' -> fls = fls' /\ z = z'.
Proof.
  revert fls'. induction fls as [|[n r] fls IH]; intros [|[n' r'] fls'] H H' E.
  - cbn in E. injection E as ->. auto.
  - exfalso. inversion H' as [|? ? [Hn _] _]. cbn [fst] in Hn.
    pose proof (ok_sound _ _ _ ncr_name Hn) as F. destruct n' as [|b n']; [exact (name_nonempty Hn)|].
    cbn in E. injection E as Eb _. inversion F as [|? ? Fb _]. subst b. discriminate Fb.
  - exfalso. inversion H as [|? ? [Hn _] _]. cbn [fst] in Hn.
    pose proof (ok_sound _ _ _ ncr_name Hn) as F. destruct n as [|b n]; [exact (name_nonempty Hn)|].
    cbn in E. injection E as Eb _. inversion F as [|? ? Fb _]. subst b. discriminate Fb.
  - inversion H as [|? ? [Hn Hr] Hok]; inversion H' as [|? ? [Hn' Hr'] Hok']; subst. cbn [fst snd] in *.
    cbn [flat_map] in E. unfold ser_field in E. cbn [fst snd] in E. rewrite <- !app_assoc in E. cbn [app] in E.
    destruct (split_sep COLON n n' _ _ (ok_sound _ _ _ ncol_name Hn) (ok_sound _ _ _ ncol_name Hn') E) as [-> E1].
    unfold CRLF_b in E1. rewrite <- !app_assoc in E1. cbn [app] in E1.
    destruct (split_sep CR r r' _ _ (ok_sound _ _ _ ncr_flr Hr) (ok_sound _ _ _ ncr_flr Hr') E1) as [-> E2].
    injection E2 as E2. destruct (IH fls' Hok Hok' E2) as [-> ->]. auto.
Qed.

Lemma line_split a a' z z' : a ++ CRLF_b ++ z = a' ++ CRLF_b ++ z' ->
  Forall (fun b => not_b CR b = true) a -> Forall (fun b => not_b CR b = true) a' -> a = a' /\ z = z'.
Proof.
  intros E H H'. unfold CRLF_b in E. cbn [app] in E. destruct (split_sep CR a a' _ _ H H' E) as [-> E1].
  injection E1 as ->. auto.
Qed.

Lemma ext_not_hex e : matches chunk_ext e -> forall b w, e = b :: w -> negb (hexb b) = true.
Proof. intros H b w ->. exact (first_ok_sound _ _ _ _ ext_first H). Qed.

Lemma ext_not_hex' e : matches chunk_ext e -> forall b w, e = b :: w -> hexb b = false.
Proof. intros H b w E. pose proof (ext_not_hex e H b w E). destruct (hexb b); [discriminate|reflexivity]. Qed.

Lemma zeros_value zs : matches zeros zs -> hex_value zs = 0.
Proof.
  intros H. apply hex_value_zeros. pose proof (ok_sound _ _ _ zero_zeros H) as F.
  eapply Forall_impl; [|exact F]. intros b Hb. apply byte_eqb_eq. exact Hb.
Qed.

Lemma chunks_unique cps zs ext tls cps' zs' ext' tls' :
  Forall CPieceOk cps -> matches zeros zs -> matches chunk_ext ext -> Forall FlOk tls ->
  Forall CPieceOk cps' -> matches zeros zs' -> matches chunk_ext ext' -> Forall FlOk tls' ->
  pay_bytes (PChunk cps zs ext tls) = pay_bytes (PChunk cps' zs' ext' tls') ->
  cps = cps' /\ zs = zs' /\ ext = ext' /\ tls = tls'.
Proof.
  intros Hc Hz He Ht Hc' Hz' He' Ht'. cbn [pay_bytes]. revert cps' Hc'.
  induction cps as [|[[s e] d] cps IH]; intros [|[[s' e'] d'] cps'] Hc' E; cbn [flat_map app] in E.
  - rewrite <- ?app_assoc in E.
    rewrite (app_assoc zs ext), (app_assoc zs' ext') in E.
    assert (F1 : Forall (fun b => not_b CR b = true) (zs ++ ext)) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_zeros Hz)|exact (ok_sound _ _ _ ncr_ext He)]).
    assert (F2 : Forall (fun b => not_b CR b = true) (zs' ++ ext')) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_zeros Hz')|exact (ok_sound _ _ _ ncr_ext He')]).
    destruct (line_split _ _ _ _ E F1 F2) as [E1 E2].
    destruct (prefix_unique hexb zs zs' ext ext' (ok_sound _ _ _ hex_zeros Hz) (ok_sound _ _ _ hex_zeros Hz')
                  (ext_not_hex' _ He) (ext_not_hex' _ He') E1) as [-> ->].
    assert (E3 : flat_map ser_field tls ++ CRLF_b ++ [] = flat_map ser_field tls' ++ CRLF_b ++ [])
      by (rewrite !app_nil_r; exact E2).
    destruct (fields_unique tls tls' [] [] Ht Ht' E3) as [-> _].
      auto.
  - exfalso. inversion Hc' as [|? ? Hp _]; subst. cbn in Hp. destruct Hp as (Hs' & He'' & Hp & _).
    unfold cpiece in E. rewrite <- ?app_assoc in E.
    rewrite (app_assoc zs ext), (app_assoc s' e') in E.
    assert (F1 : Forall (fun b => not_b CR b = true) (zs ++ ext)) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_zeros Hz)|exact (ok_sound _ _ _ ncr_ext He)]).
    assert (F2 : Forall (fun b => not_b CR b = true) (s' ++ e')) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_size Hs')|exact (ok_sound _ _ _ ncr_ext He'')]).
    destruct (line_split _ _ _ _ E F1 F2) as [E1 _].
    destruct (prefix_unique hexb zs s' ext e' (ok_sound _ _ _ hex_zeros Hz) (ok_sound _ _ _ hex_size Hs')
                  (ext_not_hex' _ He) (ext_not_hex' _ He'') E1) as [<- _].
      rewrite (zeros_value _ Hz) in Hp. lia.
  - exfalso. inversion Hc as [|? ? Hp _]; subst. cbn in Hp. destruct Hp as (Hs & He'' & Hp & _).
    unfold cpiece in E. rewrite <- ?app_assoc in E.
    rewrite (app_assoc s e), (app_assoc zs' ext') in E.
    assert (F1 : Forall (fun b => not_b CR b = true) (s ++ e)) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_size Hs)|exact (ok_sound _ _ _ ncr_ext He'')]).
    assert (F2 : Forall (fun b => not_b CR b = true) (zs' ++ ext')) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_zeros Hz')|exact (ok_sound _ _ _ ncr_ext He')]).
    destruct (line_split _ _ _ _ E F1 F2) as [E1 _].
    destruct (prefix_unique hexb s zs' e ext' (ok_sound _ _ _ hex_size Hs) (ok_sound _ _ _ hex_zeros Hz')
                  (ext_not_hex' _ He'') (ext_not_hex' _ He') E1) as [-> _].
      rewrite (zeros_value _ Hz') in Hp. lia.
  - inversion Hc as [|? ? Hp Hc1]; inversion Hc' as [|? ? Hp' Hc1']; subst. cbn in Hp, Hp'.
    destruct Hp as (Hs & He1 & _ & Hv). destruct Hp' as (Hs' & He1' & _ & Hv').
    unfold cpiece in E. rewrite <- ?app_assoc in E.
    rewrite (app_assoc s e), (app_assoc s' e') in E.
    assert (F1 : Forall (fun b => not_b CR b = true) (s ++ e)) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_size Hs)|exact (ok_sound _ _ _ ncr_ext He1)]).
    assert (F2 : Forall (fun b => not_b CR b = true) (s' ++ e')) by (apply Forall_app; split; [exact (ok_sound _ _ _ ncr_size Hs')|exact (ok_sound _ _ _ ncr_ext He1')]).
    destruct (line_split _ _ _ _ E F1 F2) as [E1 E2].
    destruct (prefix_unique hexb s s' e e' (ok_sound _ _ _ hex_size Hs) (ok_sound _ _ _ hex_size Hs')
                  (ext_not_hex' _ He1) (ext_not_hex' _ He1') E1) as [-> ->].
      rewrite <- ?app_assoc in E2.
      destruct (app_same_len d d' _ _ ltac:(congruence) E2) as [-> E3].
      unfold CRLF_b in E3. cbn [app] in E3. injection E3 as E3.
      destruct (IH Hc1 cps' Hc1' E3) as (-> & -> & -> & ->). auto.
Qed.

Lemma nf_cl fs n : NoFrame fs -> CLlen fs n -> False.
Proof. intros [_ Hcl] (_ & Hne & _). rewrite Hcl in Hne. apply Hne. reflexivity. Qed.

Lemma nf_te minor fs : NoFrame fs -> TEchunk minor fs -> False.
Proof. intros [Hte _] (_ & Hc & _). rewrite Hte in Hc. discriminate Hc. Qed.

Lemma cl_te minor fs n : CLlen fs n -> TEchunk minor fs -> False.
Proof. intros (Hte & _) (_ & Hc & _). rewrite Hte in Hc. discriminate Hc. Qed.

Lemma pay_unique m minor fs P P' : PayOk m minor fs P -> PayOk m minor fs P' -> pay_bytes P = pay_bytes P' -> P = P'.
Proof.
  intros Hp Hp' E. destruct P as [|b|cps zs ext tls]; destruct P' as [|b'|cps' zs' ext' tls'];
    cbn [PayOk pay_bytes] in Hp, Hp', E; try reflexivity.
  - destruct Hp' as [Ec Hcl]. rewrite Ec in Hp. exfalso. exact (nf_cl _ _ Hp Hcl).
  - destruct Hp' as (Ec & Hte & _). rewrite Ec in Hp. exfalso. exact (nf_te _ _ Hp Hte).
  - destruct Hp as [Ec Hcl]. rewrite Ec in Hp'. exfalso. exact (nf_cl _ _ Hp' Hcl).
  - rewrite E. reflexivity.
  - destruct Hp as [_ Hcl]. destruct Hp' as (_ & Hte & _). exfalso. exact (cl_te _ _ _ Hcl Hte).
  - destruct Hp as (Ec & Hte & _). rewrite Ec in Hp'. exfalso. exact (nf_te _ _ Hp' Hte).
  - destruct Hp' as [_ Hcl]. destruct Hp as (_ & Hte & _). exfalso. exact (cl_te _ _ _ Hcl Hte).
  - destruct Hp as (_ & _ & Hc & Hz & He & Ht). destruct Hp' as (_ & _ & Hc' & Hz' & He' & Ht').
    destruct (chunks_unique _ _ _ _ _ _ _ _ Hc Hz He Ht Hc' Hz' He' Ht' E) as (-> & -> & -> & ->).
    reflexivity.
Qed.

Theorem tree_unique T T' : RValid T -> RValid T' -> ryield T = ryield T' -> T = T'.
Proof.
  destruct T as [m t v fls P]; destruct T' as [m' t' v' fls' P'].
  unfold RValid, ryield, rminor, rfs. cbn [rt_m rt_t rt_v rt_fls rt_p].
  intros (Hm & Ht & Hv & _ & Hfl & _ & _ & _ & Hp) (Hm' & Ht' & Hv' & _ & Hfl' & _ & _ & _ & Hp') E.
  destruct (split_sep SP m m' _ _ (ok_sound _ _ _ nsp_method Hm) (ok_sound _ _ _ nsp_method Hm') E) as [-> E1].
  destruct (split_sep SP t t' _ _ (ok_sound _ _ _ nsp_target Ht) (ok_sound _ _ _ nsp_target Ht') E1) as [-> E2].
  destruct (line_split v v' _ _ E2 (ok_sound _ _ _ ncr_version Hv) (ok_sound _ _ _ ncr_version Hv')) as [-> E3].
  destruct (fields_unique fls fls' _ _ Hfl Hfl' E3) as [-> E4].
  rewrite (pay_unique _ _ _ _ _ Hp Hp' E4). reflexivity.
Qed.

(** ** IL97: canonicality, clause by clause *)

Fixpoint lbeq (l l' : list bytes) : bool :=
  match l, l' with
  | [], [] => true
  | a :: l, a' :: l' => bytes_eqb a a' && lbeq l l'
  | _, _ => false
  end.

Lemma lbeq_eq l l' : lbeq l l' = true <-> l = l'.
Proof.
  revert l'. induction l as [|a l IH]; intros [|a' l']; cbn; split; intros H; try discriminate; auto.
  - apply andb_true_iff in H as [H1 H2]. apply bytes_eqb_eq in H1. apply IH in H2. congruence.
  - injection H as -> ->. rewrite (proj2 (bytes_eqb_eq a' a') eq_refl). apply IH. reflexivity.
Qed.

Definition trimmed (fls : list field) : bool := forallb (fun f => bytes_eqb (trim (snd f)) (snd f)) fls.

(** K1: the version is HTTP/1.1. *)
Definition k_version (T : rtree) : bool := bytes_eqb (rt_v T) s_HTTP11.
(** K2: header field values carry no surrounding whitespace. *)
Definition k_trim (T : rtree) : bool := trimmed (rt_fls T).
(** K3: not CONNECT. *)
Definition k_connect (T : rtree) : bool := negb (bytes_eqb (rt_m T) s_CONNECT).
(** K4: a chunked message says exactly "transfer-encoding: chunked". *)
Definition k_te (T : rtree) : bool :=
  match rt_p T with
  | PChunk _ _ _ _ => lbeq (field_values s_transfer_encoding (rfs T)) [s_chunked]
  | _ => true
  end.
(** K5: chunk lines carry no extension, and the last chunk is "0". *)
Definition k_lines (T : rtree) : bool :=
  match rt_p T with
  | PChunk cps zs ext _ => forallb (fun c => is_nil (snd (fst c))) cps && bytes_eqb zs [x30] && is_nil ext
  | _ => true
  end.
(** K6: chunks of one length have one size line. *)
Definition k_size (T : rtree) : bool :=
  match rt_p T with
  | PChunk cps _ _ _ =>
      forallb (fun c => forallb (fun c' => negb (length (cdata c) =? length (cdata c')) ||
                                           bytes_eqb (fst (fst c)) (fst (fst c'))) cps) cps
  | _ => true
  end.
(** K7: trailer field values carry no surrounding whitespace. *)
Definition k_trailer (T : rtree) : bool :=
  match rt_p T with PChunk _ _ _ tls => trimmed tls | _ => true end.

Definition canon_b (T : rtree) : bool :=
  k_version T && k_trim T && k_connect T && k_te T && k_lines T && k_size T && k_trailer T.

(** A string is canonical when every valid tree for it is (there is at
    most one, [tree_unique]). *)
Definition Canonical (x : bytes) : Prop := forall T, RValid T -> ryield T = x -> canon_b T = true.

(** ** IL98: the sender language is the canonical part of the receiver language *)

Lemma trimmed_id fls : trimmed fls = true -> map trimf fls = fls.
Proof.
  induction fls as [|[n r] fls IH]; intros H; [reflexivity|]. unfold trimmed in H. cbn [forallb] in H.
  apply andb_true_iff in H as [H1 H2]. apply bytes_eqb_eq in H1. cbn [map].
  rewrite (IH H2). unfold trimf at 1. cbn [fst snd] in *. rewrite H1. reflexivity.
Qed.

Lemma field_ok_parts f : field_ok f = true <-> FlOk f /\ bytes_eqb (trim (snd f)) (snd f) = true.
Proof.
  unfold field_ok, FlOk. rewrite !andb_true_iff, !matchb_spec. tauto.
Qed.

Lemma send_fields fs : Forall (fun f => field_ok f = true) fs -> Forall FlOk fs /\ trimmed fs = true.
Proof.
  intros H. split.
  - eapply Forall_impl; [|exact H]. intros f Hf. apply field_ok_parts in Hf. tauto.
  - unfold trimmed. apply forallb_forall. intros f Hi. rewrite Forall_forall in H.
    pose proof (H f Hi) as Hf. apply field_ok_parts in Hf. tauto.
Qed.

Lemma recv_fields fs : Forall FlOk fs -> trimmed fs = true -> Forall (fun f => field_ok f = true) fs.
Proof.
  intros H Ht. unfold trimmed in Ht. rewrite forallb_forall in Ht. rewrite Forall_forall in H |- *.
  intros f Hi. apply field_ok_parts. auto.
Qed.

Definition cps_of (ps : list (bytes * bytes)) : list (bytes * bytes * bytes) :=
  map (fun p => (fst p, [], snd p)) ps.

Lemma cps_of_bytes ps : flat_map cpiece (cps_of ps) = flat_map chunk_piece ps.
Proof.
  induction ps as [|[s d] ps IH]; [reflexivity|]. unfold cps_of in *. cbn [map flat_map]. rewrite IH.
  reflexivity.
Qed.

Lemma cps_of_body ps : concat (map cdata (cps_of ps)) = concat (map snd ps).
Proof.
  induction ps as [|[s d] ps IH]; [reflexivity|]. unfold cps_of in *. cbn [map concat]. rewrite IH.
  reflexivity.
Qed.

Lemma te_canonical fs : field_values s_transfer_encoding fs = [s_chunked] ->
  field_values s_content_length fs = [] -> TEchunk 1 fs.
Proof.
  intros Hte Hcl. unfold TEchunk. rewrite Hte, te_chunked_elems.
  split; [constructor; [apply matchb_spec; reflexivity|constructor]|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [exact Hcl|discriminate].
Qed.

Lemma tree_of_send x v : SendBO x v ->
  exists T, RValid T /\ ryield T = x /\ rview T = v /\ canon_b T = true.
Proof.
  destruct v as [[m t] b]. intros (fs & pay & Ex & (Hm & Ht & Htg & Hf & Hho & Hc) & Hp).
  destruct (send_fields fs Hf) as [Hfl Htr]. pose proof (trimmed_id fs Htr) as Etr.
  assert (Hcn : conn_noctl fs = true) by (apply conn_noctl_fields, forallb_forall, Forall_forall, Hf).
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  assert (Ec : bytes_eqb m s_CONNECT = false)
    by (destruct (bytes_eqb m s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]).
  assert (HP : exists P, PayOk m 1 fs P /\ pay_bytes P = pay /\ pay_body P = b /\
                 canon_b (mkRT m t s_HTTP11 fs P) = true).
  { destruct Hp as [(Hte & Hcl & ->)|(Hte & Hcl & ps & tr & Hok & Hcons & Htrl & -> & ->)].
    - unfold cl_ok in Hcl. destruct (field_values s_content_length fs) as [|u [|u' us]] eqn:Ecl; try discriminate.
      + apply is_nil_true in Hcl. subst b. exists PNone. cbn [PayOk pay_bytes pay_body]. rewrite Ec.
        split; [split; assumption|]. split; [reflexivity|]. split; [reflexivity|].
        unfold canon_b, k_version, k_trim, k_connect, k_te, k_lines, k_size, k_trailer. cbn [rt_v rt_fls rt_m rt_p].
        rewrite Htr, Ec. reflexivity.
      + apply andb_true_iff in Hcl as [Hcu Hn]. apply matchb_spec in Hcu. apply Nat.eqb_eq in Hn.
        exists (PLen b). cbn [PayOk pay_bytes pay_body]. split.
        * split; [exact Ec|]. unfold CLlen. rewrite Ecl, (cl_elems_single u Hcu), (cl_pieces_single u Hcu).
          repeat split; auto; try discriminate; try (constructor; [exact Hcu|constructor]); try (constructor; [exact Hn|constructor]).
        * split; [reflexivity|]. split; [reflexivity|].
          unfold canon_b, k_version, k_trim, k_connect, k_te, k_lines, k_size, k_trailer. cbn [rt_v rt_fls rt_m rt_p].
          rewrite Htr, Ec. reflexivity.
    - exists (PChunk (cps_of ps) [x30] [] tr). cbn [PayOk pay_bytes pay_body].
      destruct (send_fields tr Htrl) as [Htfl Httr]. split.
      + split; [exact Ec|]. split; [exact (te_canonical fs Hte Hcl)|].
        split.
        * unfold cps_of. apply Forall_map. eapply Forall_impl; [|exact Hok].
          intros [s d] (Hne & Hs & Hhv). cbn in *. repeat split; auto; [apply ext_nil|].
          destruct d; [congruence|cbn in *; lia].
        * split; [apply matchb_spec; reflexivity|]. split; [apply ext_nil|exact Htfl].
      + split; [unfold chunk_bytes; rewrite cps_of_bytes; reflexivity|]. split; [apply cps_of_body|].
        unfold canon_b, k_version, k_trim, k_connect, k_te, k_lines, k_size, k_trailer, rfs.
        cbn [rt_v rt_fls rt_m rt_p]. rewrite Htr, Ec, Etr, Httr, Hte. cbn [lbeq].
        rewrite (proj2 (bytes_eqb_eq s_chunked s_chunked) eq_refl). cbn [andb].
        assert (L : forallb (fun c => is_nil (snd (fst c))) (cps_of ps) = true)
          by (unfold cps_of; apply forallb_forall; intros c Hi; apply in_map_iff in Hi as (p & <- & _); reflexivity).
        assert (S : forallb (fun c => forallb (fun c' => negb (length (cdata c) =? length (cdata c')) ||
                       bytes_eqb (fst (fst c)) (fst (fst c'))) (cps_of ps)) (cps_of ps) = true).
        { apply forallb_forall. intros c Hi. apply forallb_forall. intros c' Hi'.
          unfold cps_of in Hi, Hi'. apply in_map_iff in Hi as (p & <- & Hp). apply in_map_iff in Hi' as (p' & <- & Hp').
          cbn. destruct (length (snd p) =? length (snd p')) eqn:El; [|reflexivity]. apply Nat.eqb_eq in El.
          rewrite (Hcons p p' Hp Hp' El). cbn. apply bytes_eqb_eq. reflexivity. }
        rewrite L, S. reflexivity. }
  destruct HP as (P & Hp' & Epay & Eb & Hcan).
  exists (mkRT m t s_HTTP11 fs P). unfold RValid, rminor, rfs, ryield, rview. cbn [rt_m rt_t rt_v rt_fls rt_p].
  rewrite Etr. change (version_of s_HTTP11) with (1, 1). cbn [fst snd].
  split; [repeat split; auto|]. split; [rewrite Epay, Ex; reflexivity|]. split; [rewrite Eb; reflexivity|exact Hcan].
Qed.

Lemma andb7 a b c d e f g : a && b && c && d && e && f && g = true ->
  a = true /\ b = true /\ c = true /\ d = true /\ e = true /\ f = true /\ g = true.
Proof. rewrite !andb_true_iff. tauto. Qed.

Lemma send_of_tree T : RValid T -> canon_b T = true -> SendBO (ryield T) (rview T).
Proof.
  destruct T as [m t v fls P]. unfold RValid, rminor, rfs, ryield, rview, canon_b.
  unfold k_version, k_trim, k_connect, k_te, k_lines, k_size, k_trailer, rfs. cbn [rt_m rt_t rt_v rt_fls rt_p].
  intros (Hm & Ht & Hv & Hmaj & Hfl & Htg & Hho & Hcn & Hp) Hc.
  apply andb7 in Hc as (K1 & K2 & K3 & K4 & K5 & K6 & K7).
  apply bytes_eqb_eq in K1. subst v. rewrite (trimmed_id fls K2) in *.
  change (version_of s_HTTP11) with (1, 1) in *. cbn [snd] in Hho, Hp.
  apply negb_true_iff in K3.
  exists fls, (pay_bytes P). split; [reflexivity|]. split.
  { repeat split; auto. apply recv_fields; auto. intros E. subst m. discriminate K3. }
  destruct P as [|b|cps zs ext tls]; cbn [PayOk pay_bytes pay_body] in *; rewrite ?K3 in Hp.
  - left. destruct Hp as [Hte Hcl]. split; [exact Hte|]. split; [unfold cl_ok; rewrite Hcl; reflexivity|reflexivity].
  - left. destruct Hp as (_ & Hte & Hne & Hmc & Hd & Hpc). split; [exact Hte|]. split; [|reflexivity].
    apply (cl_ok_of_length fls fls b (length b)); auto.
    + apply forallb_forall, Forall_forall, recv_fields; auto.
    + apply fs_sim_refl.
    + intros H. lia.
  - right. destruct Hp as (_ & (Htf & Hmap & Hsemi & Hcomp & Hcl & Hmin) & Hc & Hz & He & Htl).
    apply lbeq_eq in K4. apply andb_true_iff in K5 as [K5 K5e]. apply andb_true_iff in K5 as [K5c K5z].
    apply bytes_eqb_eq in K5z. destruct ext; [|discriminate K5e]. subst zs.
    split; [exact K4|]. split; [exact Hcl|].
    exists (map (fun c => (fst (fst c), cdata c)) cps), tls. split.
    + apply Forall_map. eapply Forall_impl; [|exact Hc]. intros [[s e] d] Hp. cbn in Hp. destruct Hp as (Hs & _ & Hpos & Hhv).
      unfold PieceOk; cbn [fst snd cdata]. split; [intros E; rewrite E in Hhv; cbn in Hhv; lia|]. auto.
    + split.
      * intros p q Hp Hq E. apply in_map_iff in Hp as (c & <- & Hcin). apply in_map_iff in Hq as (c' & <- & Hcin').
        cbn in E |- *. rewrite forallb_forall in K6. specialize (K6 c Hcin). rewrite forallb_forall in K6.
        specialize (K6 c' Hcin'). rewrite E, Nat.eqb_refl in K6. cbn in K6. apply bytes_eqb_eq. exact K6.
      * split; [apply recv_fields; auto|]. split.
        -- unfold chunk_bytes. f_equal. rewrite forallb_forall in K5c. clear -K5c.
           induction cps as [|[[s e] d] cps IH]; [reflexivity|]. cbn [flat_map map].
           assert (He : e = []) by (destruct e; [reflexivity|discriminate (K5c _ (or_introl eq_refl))]).
           subst e. rewrite IH; [reflexivity|intros c Hi; apply K5c; right; exact Hi].
        -- rewrite map_map. induction cps as [|[[s e] d] cps IH]; [reflexivity|]. reflexivity.
Qed.

Theorem send_canon x v : SendBO x v <-> RecvBO x v /\ Canonical x.
Proof.
  split.
  - intros H. destruct (tree_of_send x v H) as (T & HT & Ex & Ev & Hc). split; [exists T; auto|].
    intros T' HT' Ex'. rewrite (tree_unique T' T HT' HT (eq_trans Ex' (eq_sym Ex))). exact Hc.
  - intros [(T & HT & <- & <-) Hc]. apply send_of_tree; [exact HT|]. apply Hc; [exact HT|reflexivity].
Qed.

(** ** IL99: the gap between the receiver and the sender languages *)

(** The seven canonicality clauses as explicit classes. *)
Inductive gclass := GVersion | GTrim | GConnect | GTe | GLines | GSize | GTrailer.

Definition all_gclass : list gclass := [GVersion; GTrim; GConnect; GTe; GLines; GSize; GTrailer].

Lemma all_gclass_full c : In c all_gclass.
Proof. destruct c; cbn; tauto. Qed.

Definition kc (c : gclass) : rtree -> bool :=
  match c with
  | GVersion => k_version | GTrim => k_trim | GConnect => k_connect | GTe => k_te
  | GLines => k_lines | GSize => k_size | GTrailer => k_trailer
  end.

(** Exhaustiveness: a tree is canonical exactly when it is in no class. *)
Theorem canon_classes T : canon_b T = true <-> forall c, kc c T = true.
Proof.
  unfold canon_b. split.
  - intros H. repeat rewrite andb_true_iff in H.
    destruct H as ((((((H1 & H2) & H3) & H4) & H5) & H6) & H7). intros []; assumption.
  - intros H. pose proof (H GVersion) as H1. pose proof (H GTrim) as H2. pose proof (H GConnect) as H3.
    pose proof (H GTe) as H4. pose proof (H GLines) as H5. pose proof (H GSize) as H6.
    pose proof (H GTrailer) as H7. cbn [kc] in *. rewrite H1, H2, H3, H4, H5, H6, H7. reflexivity.
Qed.

Lemma canon_false T : canon_b T = false <-> exists c, kc c T = false.
Proof.
  split.
  - intros H. destruct (kc GVersion T) eqn:E1; [|exists GVersion; exact E1].
    destruct (kc GTrim T) eqn:E2; [|exists GTrim; exact E2].
    destruct (kc GConnect T) eqn:E3; [|exists GConnect; exact E3].
    destruct (kc GTe T) eqn:E4; [|exists GTe; exact E4].
    destruct (kc GLines T) eqn:E5; [|exists GLines; exact E5].
    destruct (kc GSize T) eqn:E6; [|exists GSize; exact E6].
    destruct (kc GTrailer T) eqn:E7; [|exists GTrailer; exact E7].
    cbn in *. unfold canon_b in H. rewrite E1, E2, E3, E4, E5, E6, E7 in H. discriminate.
  - intros (c & Hc). destruct (canon_b T) eqn:E; [|reflexivity].
    rewrite (proj1 (canon_classes T) E c) in Hc. discriminate.
Qed.

(** On a string the receiver accepts, non-canonicality is decided by its
    unique tree. *)
Lemma not_canonical x T : RValid T -> ryield T = x -> (~ Canonical x <-> canon_b T = false).
Proof.
  intros HT Ex. split.
  - intros H. destruct (canon_b T) eqn:E; [|reflexivity]. exfalso. apply H.
    intros T' HT' Ex'. rewrite (tree_unique T' T HT' HT (eq_trans Ex' (eq_sym Ex))). exact E.
  - intros H Hc. rewrite (Hc T HT Ex) in H. discriminate.
Qed.

(** The gap in logical form. *)
Theorem recv_gap x v :
  RecvBO x v /\ ~ SendBO x v <-> RecvBO x v /\ ~ Canonical x.
Proof.
  split.
  - intros [H Hn]. split; [exact H|]. intros Hc. apply Hn, send_canon. auto.
  - intros [H Hn]. split; [exact H|]. intros Hs. apply Hn, (proj1 (send_canon x v) Hs).
Qed.

(** The gap by classes: a string is in the gap exactly when its tree is in
    one of the seven classes. *)
Theorem gap_classes x v :
  RecvBO x v /\ ~ SendBO x v <->
  exists T c, RValid T /\ ryield T = x /\ rview T = v /\ kc c T = false.
Proof.
  rewrite recv_gap. split.
  - intros [(T & HT & Ex & Ev) Hn]. apply (not_canonical x T HT Ex), canon_false in Hn as (c & Hc).
    exists T, c. auto.
  - intros (T & c & HT & Ex & Ev & Hc). split; [exists T; auto|].
    apply (not_canonical x T HT Ex), canon_false. exists c. exact Hc.
Qed.

(** The gap of the persistent language. *)
Theorem ilp_gap x v :
  proj_bo (ILp fam_spec) (x, v) /\ ~ SendBO x v <-> Repr x v /\ RecvBO x v /\ ~ Canonical x.
Proof.
  rewrite ilp_proj_char. split.
  - intros [[Hr Ho] Hn]. apply recv_obs in Ho. split; [exact Hr|]. apply recv_gap. auto.
  - intros (Hr & Ho & Hn). split; [split; [exact Hr|apply recv_obs, Ho]|].
    apply (proj2 (recv_gap x v)). auto.
Qed.

(** *** A checker for valid trees, used by the witnesses *)

Definition flok_b (f : field) : bool := matchb field_name (fst f) && matchb field_line_rest (snd f).

Definition techunk_b (minor : nat) (fs : list field) : bool :=
  let te := list_elems (field_values s_transfer_encoding fs) in
  forallb (matchb transfer_coding) te && lbeq (map coding_name te) [s_chunked] &&
  negb (has_semi (last te [])) && negb (existsb comp_param te) &&
  is_nil_list (field_values s_content_length fs) && negb (minor =? 0).

Definition cllen_b (fs : list field) (n : nat) : bool :=
  let cl := field_values s_content_length fs in
  is_nil_list (field_values s_transfer_encoding fs) && negb (is_nil_list (cl_elems cl)) &&
  forallb (matchb content_length) (cl_elems cl) && forallb (fun e => decimal_value e =? n) (cl_elems cl) &&
  (length (cl_pieces cl) <=? 1).

Definition noframe_b (fs : list field) : bool :=
  is_nil_list (field_values s_transfer_encoding fs) && is_nil_list (field_values s_content_length fs).

Definition cpiece_b (c : bytes * bytes * bytes) : bool :=
  let '(s, e, d) := c in
  matchb chunk_size s && matchb chunk_ext e && (0 <? hex_value s) && (hex_value s =? length d).

Definition payok_b (m : bytes) (minor : nat) (fs : list field) (P : rpay) : bool :=
  match P with
  | PNone =>
      if bytes_eqb m s_CONNECT
      then techunk_b minor fs || noframe_b fs ||
           cllen_b fs (decimal_value (hd [] (cl_elems (field_values s_content_length fs))))
      else noframe_b fs
  | PLen b => negb (bytes_eqb m s_CONNECT) && cllen_b fs (length b)
  | PChunk cps zs ext tls =>
      negb (bytes_eqb m s_CONNECT) && techunk_b minor fs && forallb cpiece_b cps &&
      matchb zeros zs && matchb chunk_ext ext && forallb flok_b tls
  end.

Definition rvalid_b (T : rtree) : bool :=
  matchb method_r (rt_m T) && matchb request_target (rt_t T) && matchb HTTP_version (rt_v T) &&
  (fst (version_of (rt_v T)) =? 1) && forallb flok_b (rt_fls T) &&
  target_ok strict (rt_m T) (rt_t T) && host_ok (rminor T) (rfs T) && conn_noctl (rfs T) &&
  payok_b (rt_m T) (rminor T) (rfs T) (rt_p T).

Lemma is_nil_list_true {A} (l : list A) : is_nil_list l = true -> l = [].
Proof. destruct l; cbn; congruence. Qed.

Lemma flok_b_sound fls : forallb flok_b fls = true -> Forall FlOk fls.
Proof.
  intros H. apply Forall_forall. intros f Hf. apply forallb_forall with (x := f) in H; [|exact Hf].
  apply andb_true_iff in H as [H1 H2]. split; apply matchb_spec; assumption.
Qed.

Lemma techunk_b_sound minor fs : techunk_b minor fs = true -> TEchunk minor fs.
Proof.
  unfold techunk_b, TEchunk. cbv zeta. intros H. repeat rewrite andb_true_iff in H.
  destruct H as (((((H1 & H2) & H3) & H4) & H5) & H6).
  split; [apply Forall_forall; intros e He; apply matchb_spec, (proj1 (forallb_forall _ _) H1 e He)|].
  split; [apply lbeq_eq, H2|]. split; [apply negb_true_iff, H3|]. split; [apply negb_true_iff, H4|].
  split; [apply is_nil_list_true, H5|]. apply negb_true_iff, Nat.eqb_neq in H6. exact H6.
Qed.

Lemma cllen_b_sound fs n : cllen_b fs n = true -> CLlen fs n.
Proof.
  unfold cllen_b, CLlen. cbv zeta. intros H. repeat rewrite andb_true_iff in H.
  destruct H as ((((H1 & H2) & H3) & H4) & H5).
  split; [apply is_nil_list_true, H1|].
  split; [intros E; rewrite E in H2; discriminate|].
  split; [apply Forall_forall; intros e He; apply matchb_spec, (proj1 (forallb_forall _ _) H3 e He)|].
  split; [apply Forall_forall; intros e He; apply Nat.eqb_eq, (proj1 (forallb_forall _ _) H4 e He)|].
  apply Nat.leb_le, H5.
Qed.

Lemma noframe_b_sound fs : noframe_b fs = true -> NoFrame fs.
Proof. unfold noframe_b. intros H. apply andb_true_iff in H as [H1 H2]. split; apply is_nil_list_true; auto. Qed.

Lemma payok_b_sound m minor fs P : payok_b m minor fs P = true -> PayOk m minor fs P.
Proof.
  destruct P as [|b|cps zs ext tls]; cbn [payok_b PayOk].
  - destruct (bytes_eqb m s_CONNECT).
    + intros H. repeat rewrite orb_true_iff in H. destruct H as [[H|H]|H].
      * left. apply techunk_b_sound, H.
      * right. right. apply noframe_b_sound, H.
      * right. left. eexists. apply cllen_b_sound, H.
    + apply noframe_b_sound.
  - intros H. apply andb_true_iff in H as [H1 H2]. apply negb_true_iff in H1. split; [exact H1|].
    apply cllen_b_sound, H2.
  - intros H. repeat rewrite andb_true_iff in H. destruct H as (((((H1 & H2) & H3) & H4) & H5) & H6).
    apply negb_true_iff in H1. split; [exact H1|]. split; [apply techunk_b_sound, H2|].
    split.
    { apply Forall_forall. intros [[s e] d] Hc. apply forallb_forall with (x := (s, e, d)) in H3; [|exact Hc].
      cbn in H3 |- *. repeat rewrite andb_true_iff in H3. destruct H3 as (((A1 & A2) & A3) & A4).
      split; [apply matchb_spec, A1|]. split; [apply matchb_spec, A2|].
      split; [apply Nat.ltb_lt, A3|apply Nat.eqb_eq, A4]. }
    split; [apply matchb_spec, H4|]. split; [apply matchb_spec, H5|]. apply flok_b_sound, H6.
Qed.

Theorem rvalid_b_sound T : rvalid_b T = true -> RValid T.
Proof.
  unfold rvalid_b, RValid. intros H. repeat rewrite andb_true_iff in H.
  destruct H as ((((((((H1 & H2) & H3) & H4) & H5) & H6) & H7) & H8) & H9).
  split; [apply matchb_spec, H1|]. split; [apply matchb_spec, H2|]. split; [apply matchb_spec, H3|].
  split; [apply Nat.eqb_eq, H4|]. split; [apply flok_b_sound, H5|].
  split; [exact H6|]. split; [exact H7|]. split; [exact H8|]. apply payok_b_sound, H9.
Qed.

(** *** Witnesses: every class is inhabited, each by a tree that is in that
    class alone *)

Definition Isolates (c : gclass) (T : rtree) : Prop :=
  RValid T /\ kc c T = false /\ forall c', c' <> c -> kc c' T = true.

Ltac isolate := split; [apply rvalid_b_sound; vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|]; intros [] Hne; first [congruence | vm_compute; reflexivity].

(** HTTP/1.0 ([x10]). *)
Definition t_version : rtree := mkRT s_GET [x2f] s_HTTP10 [] PNone.
Lemma t_version_iso : Isolates GVersion t_version. Proof. isolate. Qed.
Lemma t_version_yield : ryield t_version = x10 /\ rview t_version = v10.
Proof. split; reflexivity. Qed.

(** Whitespace around a header value ([w_ows]). *)
Definition t_trim : rtree := mkRT s_GET [x2f] s_HTTP11 [(s_host, [SP; x61])] PNone.
Lemma t_trim_iso : Isolates GTrim t_trim. Proof. isolate. Qed.

(** CONNECT ([w_conn]). *)
Definition t_connect : rtree :=
  mkRT s_CONNECT [x61; COLON; x31] s_HTTP11 [(s_host, [x61; COLON; x31])] PNone.
Lemma t_connect_iso : Isolates GConnect t_connect. Proof. isolate. Qed.

(** A transfer coding written other than "chunked" ([w_tec]). *)
Definition t_te : rtree :=
  mkRT s_POST [x2f] s_HTTP11 [(s_host, [x61]); (s_transfer_encoding, s_CHUNKED)]
       (PChunk [([x31], [], [x58])] [x30] [] []).
Lemma t_te_iso : Isolates GTe t_te. Proof. isolate. Qed.

(** A chunk extension ([w_ext]). *)
Definition t_lines : rtree :=
  mkRT s_POST [x2f] s_HTTP11 [(s_host, [x61]); (s_transfer_encoding, s_chunked)]
       (PChunk [([x31], [x3b; x61], [x58])] [x30] [] []).
Lemma t_lines_iso : Isolates GLines t_lines. Proof. isolate. Qed.

(** Two size lines for one length ([x_inc]). *)
Definition t_size : rtree :=
  mkRT s_POST' [x2f] s_HTTP11 fs_inc (PChunk [([x31], [], [x41]); ([x30; x31], [], [x42])] [x30] [] []).
Lemma t_size_iso : Isolates GSize t_size. Proof. isolate. Qed.
Lemma t_size_yield : ryield t_size = x_inc /\ rview t_size = v_inc.
Proof. split; reflexivity. Qed.

(** Whitespace around a trailer value. *)
Definition w_trl : qwrite :=
  mkQw hex s_POST [x2f] [(s_host, [x61]); (s_transfer_encoding, s_chunked)]
       (QChunk [[x58]] [([x78], [SP; x62])]) [x58].
Definition t_trailer : rtree :=
  mkRT s_POST [x2f] s_HTTP11 [(s_host, [x61]); (s_transfer_encoding, s_chunked)]
       (PChunk [([x31], [], [x58])] [x30] [] [([x78], [SP; x62])]).
Lemma t_trailer_iso : Isolates GTrailer t_trailer. Proof. isolate. Qed.

(** Every class is inhabited by a tree in that class alone: no clause is
    implied by the others. *)
Theorem classes_independent c : exists T, Isolates c T.
Proof.
  destruct c; eexists;
    first [exact t_version_iso | exact t_trim_iso | exact t_connect_iso | exact t_te_iso
          | exact t_lines_iso | exact t_size_iso | exact t_trailer_iso].
Qed.

(** A write whose bytes have a valid tree in class [c] is a persistent write
    outside the sender language. *)
Lemma ilp_gap_witness w T c :
  RValid T -> ryield T = qw_bytes w -> rview T = qw_view w -> kc c T = false ->
  ILp fam_spec w /\ ~ SendBO (qw_bytes w) (qw_view w).
Proof.
  intros HT Ex Ev Hc. split.
  - apply ilp_recv. exists T. auto.
  - intros Hs. assert (H : RecvBO (qw_bytes w) (qw_view w) /\ ~ SendBO (qw_bytes w) (qw_view w)).
    { apply gap_classes. exists T, c. auto. }
    exact (proj2 H Hs).
Qed.

Ltac gap_wit T c := apply (ilp_gap_witness _ T c); [apply rvalid_b_sound|..]; vm_compute; reflexivity.

Theorem w_ows_gap : ILp fam_spec w_ows /\ ~ SendBO (qw_bytes w_ows) (qw_view w_ows).
Proof. gap_wit t_trim GTrim. Qed.
Theorem w_conn_gap : ILp fam_spec w_conn /\ ~ SendBO (qw_bytes w_conn) (qw_view w_conn).
Proof. gap_wit t_connect GConnect. Qed.
Theorem w_tec_gap : ILp fam_spec w_tec /\ ~ SendBO (qw_bytes w_tec) (qw_view w_tec).
Proof. gap_wit t_te GTe. Qed.
Theorem w_ext_gap : ILp fam_spec w_ext /\ ~ SendBO (qw_bytes w_ext) (qw_view w_ext).
Proof. gap_wit t_lines GLines. Qed.
Theorem w_trl_gap : ILp fam_spec w_trl /\ ~ SendBO (qw_bytes w_trl) (qw_view w_trl).
Proof. gap_wit t_trailer GTrailer. Qed.

(** [w_ext] was only a candidate in IL-IV-B ([w_ext_ilp]); it is now proved
    outside every satisfying write. *)
Corollary w_ext_not_sat : ~ Sat qw_ok w_ext.
Proof. intros H. apply (proj2 w_ext_gap), sat_send, H. Qed.

(** Two classes stay outside the representable gap or open: the version
    class has a witness that no write represents ([x10_not_repr]); the size
    class has a witness whose representability is open. *)
Theorem class_status :
  (RecvBO x10 v10 /\ ~ SendBO x10 v10 /\ ~ Repr x10 v10) /\
  (RecvBO x_inc v_inc /\ ~ SendBO x_inc v_inc).
Proof.
  split.
  - assert (H : RecvBO x10 v10 /\ ~ SendBO x10 v10).
    { apply gap_classes. exists t_version, GVersion. destruct t_version_iso as (HT & Hc & _). auto. }
    destruct H as [H1 H2]. split; [exact H1|]. split; [exact H2|exact x10_not_repr].
  - apply gap_classes. exists t_size, GSize. destruct t_size_iso as (HT & Hc & _).
    destruct t_size_yield. auto.
Qed.

(** The version class contains no representable string at all: the view
    fixes method and target, and a write always says HTTP/1.1. *)
Theorem repr_version x v T : Repr x v -> RValid T -> ryield T = x -> rview T = v -> k_version T = true.
Proof.
  intros (w & Ex & Ev) HT Ey Evw. subst x v. destruct w as [hx m t fs fr body].
  unfold rview, qw_view in Evw. cbn in Evw. injection Evw as Em Et _. subst m t.
  unfold ryield, qw_bytes, qser in Ey. cbn [qw_m qw_t] in Ey.
  apply app_inv_head in Ey. injection Ey as Ey. apply app_inv_head in Ey. injection Ey as Ey.
  destruct HT as (_ & _ & Hv & _).
  assert (E : rt_v T ++ CRLF_b ++ (flat_map ser_field (rt_fls T) ++ CRLF_b ++ pay_bytes (rt_p T)) =
              s_HTTP11 ++ CRLF_b ++ (flat_map ser_field fs ++ CRLF_b ++ qpayload hx fr body)) by exact Ey.
  destruct (line_split _ _ _ _ E (ok_sound _ _ _ ncr_version Hv) ltac:(vm_compute; repeat constructor))
    as [Ev _].
  unfold k_version. rewrite Ev. reflexivity.
Qed.

Corollary ilp_gap_version x v T :
  proj_bo (ILp fam_spec) (x, v) -> RValid T -> ryield T = x -> rview T = v -> k_version T = true.
Proof. intros H. apply ilp_proj_char in H as [Hr _]. exact (repr_version x v T Hr). Qed.

(** ** IL100: closure *)

(** The receiver side and the sender side of the persistent language of
    the strict profile, each described by a grammar of its own, and the
    difference between them described by seven explicit, independent
    classes. *)
Theorem recv_closure :
  (forall x v, RecvBO x v <-> ObsReq x v) /\
  (forall w, ILp fam_spec w <-> RecvBO (qw_bytes w) (qw_view w)) /\
  (forall T T', RValid T -> RValid T' -> ryield T = ryield T' -> T = T') /\
  (forall w, Sat qw_ok w <-> SendBO (qw_bytes w) (qw_view w)) /\
  (forall x v, SendBO x v <-> RecvBO x v /\ Canonical x) /\
  (forall x v, proj_bo (ILp fam_spec) (x, v) /\ ~ SendBO x v <-> Repr x v /\ RecvBO x v /\ ~ Canonical x) /\
  (forall x v, RecvBO x v /\ ~ SendBO x v <->
               exists T c, RValid T /\ ryield T = x /\ rview T = v /\ kc c T = false) /\
  (forall T, canon_b T = true <-> forall c, kc c T = true) /\
  (forall c, exists T, Isolates c T) /\
  (forall x v T, Repr x v -> RValid T -> ryield T = x -> rview T = v -> k_version T = true).
Proof.
  split; [exact recv_obs|]. split; [exact ilp_recv|]. split; [exact tree_unique|].
  split; [exact sat_send|]. split; [exact send_canon|]. split; [exact ilp_gap|].
  split; [exact gap_classes|]. split; [exact canon_classes|]. split; [exact classes_independent|]. exact repr_version.
Qed.
