(** * IL-IV-C1: declarative receiver and sender languages (IL81–IL90)

    IL-IV-A reduced [ILp fam_spec] to one run of the executable parser.
    This file replaces the parser by declarative descriptions, on two
    levels that are kept apart:

    - receiver side, declarative level only: [ObsReq] is the relation
      [Req strict] (an inductive specification, no [spec], [exec_fuel] or
      [be_spec]) projected to the observation.  It is the parser's
      specification, not an independent grammar; an independent
      description of [Head] and [Body] is not attempted here.
    - sender side, independent level: [SendBO] describes the byte strings
      a canonical writer emits, by message structure (request line, field
      lines, payload), field grammar and framing semantics, with an
      explicit chunk-piece list and the size-consistency condition that a
      single chunk-size writer imposes.  It does not mention [qw_ok],
      [Sat] or any IL.

    Results.

    - IL82–IL83: [ObsReq] and [obs_req_bridge] (equivalent to one complete
      strict acceptance).
    - IL84: [ilp_obs] for every [qwrite]; [ilp_proj_char] separates the
      acceptance language from the bytes a [qwrite] can represent
      ([x10_obs], [x10_not_repr]).
    - IL85: [SendBO] with [SizeConsistent].
    - IL86: [send_sound]: qw_ok writes satisfy it.
    - IL87: [send_complete]: a constructive reconstruction of a [qw_ok]
      write with the same raw bytes and observation.
    - IL88: [sat_send]: [Sat qw_ok] is exactly the sender relation.
    - IL89: [send_obs]: sender ⊆ receiver proved on the declarative level,
      without [qw_ok]; [sat_ilp_decl].
    - Size consistency is needed at the byte level too: [consistency_bytes]
      ("1" and "01" for two one-byte chunks: accepted, in [SendFree], not
      in [SendBO]).
    - IL90: [syntax_char]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Exec Grammar Main Sound SpRun Complete Ambiguity H1Ser FwdSer ReqFwd
  ILCore ILCode ILByte ILProfile ILSender.
Import ListNotations.

(** ** IL82: the observable request language (declarative) *)

Definition ObsReq (x : bytes) (v : obs) : Prop :=
  exists r c, Req strict x r [] c /\ (req_method r, req_target r, req_body r) = v.

(** Unfolded: a head, the semantic head conditions and a body reading
    that consumes the input exactly.  The close flag is free. *)
Lemma obs_req_unfold x m t b :
  ObsReq x (m, t, b) <->
  exists maj minor fs x1 tr forced,
    Head strict x (m, t, (maj, minor)) fs x1 /\ maj = 1 /\ target_ok strict m t = true /\
    host_ok minor fs = true /\ conn_noctl fs = true /\ ReqBody strict m minor fs x1 b tr [] forced.
Proof.
  split.
  - intros (r & c & H & E). inversion H; subst. cbn in E. injection E as Em Et Eb. subst.
    do 6 eexists. repeat split; eassumption.
  - intros (maj & minor & fs & x1 & tr & forced & Hh & Hm & Ht & Hho & Hc & Hb).
    exists (mkRequest m t (maj, minor) fs b tr), true. split; [|reflexivity].
    eapply R_intro; eauto. discriminate.
Qed.

(** ** IL83: the bridge to strict acceptance *)

Theorem obs_req_bridge x v : ObsReq x v <-> be_spec strict x = Some (v, []).
Proof.
  split.
  - intros (r & c & H & <-). destruct (spec_complete strict _ _ _ _ H) as (r' & c' & E & S).
    unfold be_spec. rewrite E. destruct S as (Hm & Ht & _ & _ & Hb & _). rewrite Hm, Ht, Hb. reflexivity.
  - unfold be_spec. destruct (spec strict x) as [r rest c| |] eqn:E; try discriminate.
    intros H. injection H as Hv Hr. subst rest. exists r, c. split; [exact (spec_accept _ _ _ _ _ E)|exact Hv].
Qed.

(** ** IL84: the persistent IL, declaratively *)

Theorem ilp_obs w : ILp fam_spec w <-> ObsReq (qw_bytes w) (qw_view w).
Proof. rewrite ilp_spec_char, obs_req_bridge. reflexivity. Qed.

(** What a [qwrite] can represent: any bytes of the form [qser]. *)
Definition Repr (x : bytes) (v : obs) : Prop := exists w, qw_bytes w = x /\ qw_view w = v.

Theorem ilp_proj_char x v : proj_bo (ILp fam_spec) (x, v) <-> Repr x v /\ ObsReq x v.
Proof.
  split.
  - intros (w & H & E & V). cbn in E, V. split; [exists w; auto|]. subst. apply ilp_obs, H.
  - intros [(w & E & V) H]. exists w. split; [apply ilp_obs; rewrite E, V; exact H|auto].
Qed.

(** The acceptance language is larger than what a [qwrite] represents:
    an HTTP/1.0 request is accepted completely, and no [qser] output
    has fewer than two '1' bytes ("HTTP/1.1"). *)
Definition x10 : bytes := [x47; x45; x54; SP; x2f; SP; x48; x54; x54; x50; x2f; x31; x2e; x30; CR; LF; CR; LF].
Definition v10 : obs := ([x47; x45; x54], [x2f], []).

Lemma x10_obs : ObsReq x10 v10.
Proof. apply obs_req_bridge. vm_compute. reflexivity. Qed.

Fixpoint cnt (b : byte) (l : bytes) : nat :=
  match l with [] => 0 | c :: l' => (if byte_eqb c b then 1 else 0) + cnt b l' end.

Lemma cnt_app b l1 l2 : cnt b (l1 ++ l2) = cnt b l1 + cnt b l2.
Proof. induction l1 as [|c l1 IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.

Lemma cnt_cons b c l : cnt b l <= cnt b (c :: l).
Proof. cbn. lia. Qed.

Lemma cnt_qser w : 2 <= cnt x31 (qw_bytes w).
Proof.
  unfold qw_bytes, qser. rewrite cnt_app. eapply Nat.le_trans; [|apply Nat.le_add_l].
  eapply Nat.le_trans; [|apply cnt_cons]. rewrite cnt_app. eapply Nat.le_trans; [|apply Nat.le_add_l].
  eapply Nat.le_trans; [|apply cnt_cons]. rewrite cnt_app. cbn [s_HTTP11]. vm_compute. lia.
Qed.

Theorem x10_not_repr : ~ Repr x10 v10.
Proof. intros (w & E & _). pose proof (cnt_qser w) as H. rewrite E in H. vm_compute in H. lia. Qed.

(** ** IL85: the sender byte grammar *)

(** A chunk piece: its size line and its data. *)
Definition chunk_piece (p : bytes * bytes) : bytes := fst p ++ CRLF_b ++ snd p ++ CRLF_b.

Definition chunk_bytes (ps : list (bytes * bytes)) (tr : list field) : bytes :=
  flat_map chunk_piece ps ++ x30 :: CRLF_b ++ flat_map ser_field tr ++ CRLF_b.

Definition PieceOk (p : bytes * bytes) : Prop :=
  snd p <> [] /\ matches chunk_size (fst p) /\ hex_value (fst p) = length (snd p).

(** One write has one size encoding per length. *)
Definition SizeConsistent (ps : list (bytes * bytes)) : Prop :=
  forall p q, In p ps -> In q ps -> length (snd p) = length (snd q) -> fst p = fst q.

Definition SendHead (m t : bytes) (fs : list field) : Prop :=
  matches method_r m /\ matches request_target t /\ target_ok strict m t = true /\
  Forall (fun f => field_ok f = true) fs /\ host_ok 1 fs = true /\ m <> s_CONNECT.

Definition SendChunks (cons_ok : list (bytes * bytes) -> Prop) (fs : list field) (b pay : bytes) : Prop :=
  field_values s_transfer_encoding fs = [s_chunked] /\ field_values s_content_length fs = [] /\
  exists ps tr, Forall PieceOk ps /\ cons_ok ps /\ Forall (fun f => field_ok f = true) tr /\
    pay = chunk_bytes ps tr /\ b = concat (map snd ps).

Definition SendLen (fs : list field) (b pay : bytes) : Prop :=
  field_values s_transfer_encoding fs = [] /\ cl_ok fs b = true /\ pay = b.

Definition SendBOg (cons_ok : list (bytes * bytes) -> Prop) (x : bytes) (v : obs) : Prop :=
  let '(m, t, b) := v in
  exists fs pay,
    x = m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b ++ pay /\
    SendHead m t fs /\ (SendLen fs b pay \/ SendChunks cons_ok fs b pay).

(** The sender language; [SendFree] drops size consistency. *)
Definition SendBO : bytes -> obs -> Prop := SendBOg SizeConsistent.
Definition SendFree : bytes -> obs -> Prop := SendBOg (fun _ => True).

Lemma send_free x v : SendBO x v -> SendFree x v.
Proof.
  destruct v as [[m t] b]. intros (fs & pay & E & H & HP). exists fs, pay.
  split; [exact E|]. split; [exact H|].
  destruct HP as [L|(Te & Cl & ps & tr & P & _ & T & Ep & Eb)]; [left; exact L|right].
  split; [exact Te|]. split; [exact Cl|]. exists ps, tr. auto.
Qed.

Lemma send_head_qser m t fs : SendHead m t fs <-> qser_ok m t fs = true.
Proof.
  unfold SendHead, qser_ok. rewrite !andb_true_iff, !matchb_spec, forallb_forall, Forall_forall,
    negb_true_iff.
  split.
  - intros (Hm & Ht & Htg & Hf & Hh & Hc). repeat split; auto.
    destruct (bytes_eqb m s_CONNECT) eqn:E; [|reflexivity]. apply bytes_eqb_eq in E. contradiction.
  - intros (((((Hm & Ht) & Htg) & Hf) & Hh) & Hc). repeat split; auto.
    intros E. apply bytes_eqb_eq in E. congruence.
Qed.

(** ** IL86: soundness *)

Definition pieces_of (hx : nat -> bytes) (cs : list bytes) : list (bytes * bytes) :=
  map (fun d => (hx (length d), d)) (filter (fun d => negb (is_nil d)) cs).

Lemma pieces_bytes hx cs : flat_map (chunk1 hx) cs = flat_map chunk_piece (pieces_of hx cs).
Proof.
  induction cs as [|[|b d] cs IH]; [reflexivity|exact IH|]. cbn. rewrite IH. reflexivity.
Qed.

Lemma pieces_concat hx cs : concat cs = concat (map snd (pieces_of hx cs)).
Proof. induction cs as [|[|b d] cs IH]; [reflexivity|exact IH|]. cbn. rewrite IH. reflexivity. Qed.

Lemma pieces_ok hx cs : hx_ok hx -> Forall PieceOk (pieces_of hx cs).
Proof.
  intros Hx. unfold pieces_of. apply Forall_map, Forall_forall. intros d Hd.
  apply filter_In in Hd as [_ Hn]. destruct d as [|b d]; [discriminate|].
  destruct (Hx (length (b :: d))) as [Hs Hv]; [cbn; lia|]. split; [discriminate|auto].
Qed.

Lemma pieces_cons hx cs : SizeConsistent (pieces_of hx cs).
Proof.
  intros p q Hp Hq E. unfold pieces_of in Hp, Hq. apply in_map_iff in Hp as (d & <- & _).
  apply in_map_iff in Hq as (e & <- & _). cbn in *. rewrite E. reflexivity.
Qed.

Theorem send_sound w : qw_ok w -> SendBO (qw_bytes w) (qw_view w).
Proof.
  destruct w as [hx m t fs fr body]. intros (Hx & Hq & Hf). cbn in *.
  exists fs, (qpayload hx fr body). split; [reflexivity|]. split; [apply send_head_qser, Hq|].
  destruct fr as [|cs tr].
  - left. destruct Hf as [Hte Hcl]. repeat split; auto.
  - right. destruct Hf as (Hte & Hcl & Hc & Ht). repeat split; auto.
    exists (pieces_of hx cs), tr. repeat split.
    + apply pieces_ok, Hx.
    + apply pieces_cons.
    + apply Forall_forall. apply forallb_forall. exact Ht.
    + cbn. unfold chunk_enc, chunk_bytes. rewrite pieces_bytes. reflexivity.
    + rewrite <- Hc. apply pieces_concat.
Qed.

(** ** IL87: constructive completeness *)

Definition hx_of (ps : list (bytes * bytes)) (n : nat) : bytes :=
  match find (fun p => length (snd p) =? n) ps with Some p => fst p | None => hex n end.

Lemma hx_of_ok ps : Forall PieceOk ps -> hx_ok (hx_of ps).
Proof.
  intros H n Hn. unfold hx_of. destruct (find (fun p => length (snd p) =? n) ps) as [p|] eqn:E; [|apply hex_hx_ok, Hn].
  apply find_some in E as [Hi E]. apply Nat.eqb_eq in E. rewrite Forall_forall in H.
  destruct (H p Hi) as (_ & Hs & Hv). split; [exact Hs|]. exact (eq_trans Hv E).
Qed.

Lemma hx_of_at ps p : SizeConsistent ps -> In p ps -> hx_of ps (length (snd p)) = fst p.
Proof.
  intros Hc Hp. unfold hx_of. destruct (find (fun q => length (snd q) =? length (snd p)) ps) as [q|] eqn:E.
  - apply find_some in E as [Hq E]. apply Nat.eqb_eq in E. exact (Hc q p Hq Hp E).
  - exfalso. eapply (find_none _ _ E) in Hp. rewrite Nat.eqb_refl in Hp. discriminate.
Qed.

Lemma hx_of_bytes ps : Forall PieceOk ps -> SizeConsistent ps ->
  flat_map (chunk1 (hx_of ps)) (map snd ps) = flat_map chunk_piece ps.
Proof.
  intros Hok Hc.
  assert (G : forall l, incl l ps -> Forall PieceOk l ->
            flat_map (chunk1 (hx_of ps)) (map snd l) = flat_map chunk_piece l).
  { induction l as [|[s d] l IH]; intros Hi Hl; [reflexivity|].
    inversion Hl as [|? ? (Hne & _) Hl']; subst. cbn [map flat_map]. f_equal.
    - destruct d as [|b d]; [cbn in Hne; congruence|]. unfold chunk1, chunk_piece.
      pose proof (hx_of_at ps (s, b :: d) Hc (Hi _ (or_introl eq_refl))) as Hh. cbn [fst snd] in Hh |- *.
      rewrite Hh. reflexivity.
    - apply IH; [intros q Hq; apply Hi; right; exact Hq|exact Hl']. }
  apply G; [intros q Hq; exact Hq|exact Hok].
Qed.

Theorem send_complete x v : SendBO x v -> exists w, qw_ok w /\ qw_bytes w = x /\ qw_view w = v.
Proof.
  destruct v as [[m t] b]. intros (fs & pay & Ex & Hh & [(Hte & Hcl & ->)|(Hte & Hcl & ps & tr & Hok & Hc & Ht & -> & ->)]).
  - exists (mkQw hex m t fs QLen b). split; [|split; [subst x; reflexivity|reflexivity]].
    split; [apply hex_hx_ok|]. split; [apply send_head_qser, Hh|]. split; assumption.
  - exists (mkQw (hx_of ps) m t fs (QChunk (map snd ps) tr) (concat (map snd ps))).
    split; [|split; [|reflexivity]].
    + split; [apply hx_of_ok, Hok|]. split; [apply send_head_qser, Hh|].
      cbn. repeat split; auto. apply forallb_forall, Forall_forall, Ht.
    + subst x. unfold qw_bytes, qser. cbn. unfold chunk_enc. rewrite hx_of_bytes by assumption. reflexivity.
Qed.

(** Size consistency is what makes the chunk-piece list a single writer's:
    a list that uses two encodings for one length is the chunk list of no
    chunk-size writer. *)
Definition ps_inc : list (bytes * bytes) := [([x31], [x41]); ([x30; x31], [x42])].

Theorem consistency_needed :
  Forall PieceOk ps_inc /\ ~ SizeConsistent ps_inc /\
  forall hx cs, pieces_of hx cs <> ps_inc.
Proof.
  split; [repeat constructor; try discriminate; apply matchb_spec; reflexivity|].
  split.
  - intros H. specialize (H ([x31], [x41]) ([x30; x31], [x42]) (or_introl eq_refl)
      (or_intror (or_introl eq_refl)) eq_refl). discriminate H.
  - intros hx cs E. pose proof (pieces_cons hx cs) as C. rewrite E in C.
    specialize (C ([x31], [x41]) ([x30; x31], [x42]) (or_introl eq_refl)
      (or_intror (or_introl eq_refl)) eq_refl). discriminate C.
Qed.

(** ** IL88: the saturation is the sender relation *)

Theorem send_proj x v : proj_bo qw_ok (x, v) <-> SendBO x v.
Proof.
  split.
  - intros (w & H & E & V). cbn in E, V. subst. apply send_sound, H.
  - intros H. destruct (send_complete x v H) as (w & Hw & E & V). exists w. auto.
Qed.

Theorem sat_send w : Sat qw_ok w <-> SendBO (qw_bytes w) (qw_view w).
Proof.
  split.
  - intros (w' & H & [E V]). rewrite E, V. apply send_sound, H.
  - intros H. destruct (send_complete _ _ H) as (w' & Hw & E & V). exists w'. split; [exact Hw|].
    split; symmetry; assumption.
Qed.

(** ** IL89: sender ⊆ receiver, on the declarative level *)

Lemma piece_chunked ps tr y : Forall PieceOk ps -> forallb field_ok tr = true ->
  Chunked strict (chunk_bytes ps tr ++ y) (concat (map snd ps)) tr y.
Proof.
  intros Hok Htr. induction ps as [|[s d] ps IH].
  - unfold chunk_bytes. cbn [flat_map concat map app].
    assert (Hz : matches zeros [x30]) by (apply matchb_spec; reflexivity).
    apply (C_last strict _ (flat_map ser_field tr ++ CRLF_b ++ y) [x30] []).
    + rewrite app_nil_r. unfold CRLF_b. cbn [app]. rewrite <- ?app_assoc. cbn [app].
      apply (line_strict_chunk [x30]). constructor; [reflexivity|constructor].
    + exact Hz.
    + exact ext_nil.
    + change tr with ([] ++ tr) at 2. apply ser_fields_pos; [reflexivity|exact Htr].
  - inversion Hok as [|? ? (Hne & Hs & Hv) Hok']; subst. specialize (IH Hok').
    unfold chunk_bytes in IH |- *. cbn [flat_map concat map]. cbn [fst snd] in *.
    set (rest := flat_map chunk_piece ps ++ x30 :: CRLF_b ++ flat_map ser_field tr ++ CRLF_b) in *.
    assert (E : (chunk_piece (s, d) ++ rest) ++ y = (s ++ []) ++ CR :: LF :: (d ++ CR :: LF :: (rest ++ y))).
    { unfold chunk_piece. cbn [fst snd]. rewrite app_nil_r. unfold CRLF_b. rewrite <- ?app_assoc. cbn [app].
      rewrite <- ?app_assoc. reflexivity. }
    replace (concat (map snd ((s, d) :: ps))) with (d ++ concat (map snd ps)) by reflexivity.
    rewrite <- (app_assoc (chunk_piece (s, d))). fold rest. rewrite E. eapply C_chunk.
    + apply line_strict_chunk. rewrite app_nil_r. exact (alpha_ok_sound _ _ _ lff_chunk_size Hs).
    + exact Hs.
    + exact ext_nil.
    + rewrite Hv. destruct d; [congruence|cbn; lia].
    + symmetry. exact Hv.
    + reflexivity.
    + exact IH.
Qed.

(** No size consistency needed: every [SendFree] string is accepted. *)
Theorem send_free_obs x v : SendFree x v -> ObsReq x v.
Proof.
  destruct v as [[m t] b]. intros (fs & pay & Ex & Hh & Hp). subst x.
  pose proof Hh as (Hm & Ht & Htg & Hf & Hho & Hc).
  assert (Hfs : forallb field_ok fs = true) by (apply forallb_forall, Forall_forall, Hf).
  assert (HB : exists tr, Body strict 1 fs (pay ++ []) b tr [] false).
  { destruct Hp as [(Hte & Hcl & ->)|(Hte & Hcl & ps & tr & Hok & _ & Htr & -> & ->)].
    - exists []. rewrite app_nil_r. unfold cl_ok in Hcl.
      destruct (field_values s_content_length fs) as [|u [|u' us]] eqn:Ecl; try discriminate.
      + apply is_nil_true in Hcl. subst b. apply B_none; assumption.
      + apply andb_true_iff in Hcl as [Hcu Hn]. apply matchb_spec in Hcu. apply Nat.eqb_eq in Hn.
        replace b with (b ++ []) at 1 by apply app_nil_r.
        eapply B_length; auto; rewrite Ecl; rewrite ?(cl_elems_single u Hcu), ?(cl_pieces_single u Hcu).
        * discriminate.
        * constructor; [exact Hcu|constructor].
        * constructor; [exact Hn|constructor].
        * simpl. lia.
    - exists tr. replace false with (negb (is_nil_list (field_values s_content_length fs)) || (1 =? 0))
        by (rewrite Hcl; reflexivity).
      apply B_chunked; rewrite ?Hte, ?te_chunked_elems.
      + discriminate.
      + discriminate.
      + constructor; [apply matchb_spec; reflexivity|constructor].
      + reflexivity.
      + intros HH; exfalso; apply HH; exact Hcl.
      + discriminate.
      + intros HH; exfalso; apply HH; reflexivity.
      + cbn. discriminate.
      + cbn. discriminate.
      + apply piece_chunked; [exact Hok|apply forallb_forall, Forall_forall, Htr]. }
  destruct HB as (tr & HB). rewrite app_nil_r in HB.
  apply obs_req_unfold. exists 1, 1, fs, pay, tr, false.
  split; [apply head_canon; [apply matchb_spec, Hm|apply matchb_spec, Ht|exact Hfs]|].
  split; [reflexivity|]. split; [exact Htg|]. split; [exact Hho|].
  split; [exact (conn_noctl_fields fs Hfs)|].
  unfold ReqBody. destruct (bytes_eqb m s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; contradiction|exact HB].
Qed.

Theorem send_obs x v : SendBO x v -> ObsReq x v.
Proof. intros H. apply send_free_obs, send_free, H. Qed.

(** [ok_pers_spec] again, now through the two declarative languages. *)
Theorem sat_ilp_decl : sub (Sat qw_ok) (ILp fam_spec).
Proof. intros w H. apply ilp_obs, send_obs, sat_send, H. Qed.

(** The same at the byte level: a chunked message whose two one-byte
    chunks carry the sizes "1" and "01" is accepted, is a [SendFree]
    string, and is not a [SendBO] string, so no [qw_ok] write produces
    it. *)
Definition ncr (b : byte) : bool := negb (byte_eqb b CR).

Lemma ncr_chunk_size : alpha_ok ncr chunk_size = true.
Proof. vm_compute. reflexivity. Qed.

Lemma split_cr s s' z z' :
  Forall (fun b => ncr b = true) s -> Forall (fun b => ncr b = true) s' ->
  s ++ CR :: z = s' ++ CR :: z' -> s = s' /\ z = z'.
Proof.
  revert s'. induction s as [|c s IH]; intros [|c' s'] H H' E; cbn in E.
  - injection E as ->. auto.
  - injection E as Ec _. subst c'. inversion H' as [|? ? Hc _]. vm_compute in Hc. discriminate Hc.
  - injection E as Ec _. subst c. inversion H as [|? ? Hc _]. vm_compute in Hc. discriminate Hc.
  - injection E as -> E. inversion H; inversion H'; subst.
    destruct (IH s' ltac:(assumption) ltac:(assumption) E) as [-> ->]. auto.
Qed.

Definition s_POST' : bytes := [x50; x4f; x53; x54].
Definition fs_inc : list field := [(s_host, [x61]); (s_transfer_encoding, s_chunked)].
Definition pay_inc : bytes :=
  [x31; CR; LF; x41; CR; LF; x30; x31; CR; LF; x42; CR; LF; x30; CR; LF; CR; LF].
Definition x_inc : bytes :=
  s_POST' ++ SP :: [x2f] ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs_inc ++ CRLF_b ++ pay_inc.
Definition v_inc : obs := (s_POST', [x2f], [x41; x42]).

Lemma piece_ncr p : PieceOk p -> Forall (fun b => ncr b = true) (fst p).
Proof. intros (_ & Hs & _). exact (alpha_ok_sound _ _ _ ncr_chunk_size Hs). Qed.

Lemma pay_inc_not ps tr : Forall PieceOk ps -> SizeConsistent ps -> chunk_bytes ps tr <> pay_inc.
Proof.
  intros Hok Hc E. unfold chunk_bytes, pay_inc in E.
  destruct ps as [|[s1 d1] [|[s2 d2] ps]]; cbn [flat_map] in E; [discriminate E| |].
  - inversion Hok as [|? ? H1 _]; subst. unfold chunk_piece in E. cbn [fst snd] in E.
    rewrite <- !app_assoc in E. cbn [app] in E.
    destruct (split_cr s1 [x31] _ _ (piece_ncr _ H1) ltac:(repeat constructor) E) as [-> E1].
    destruct H1 as (_ & _ & Hv). cbn in Hv.
    destruct d1 as [|a [|a' d1]]; cbn in Hv; try lia. cbn in E1. discriminate E1.
  - inversion Hok as [|? ? H1 Hok2]; subst. inversion Hok2 as [|? ? H2 _]; subst.
    unfold chunk_piece in E. cbn [fst snd] in E. rewrite <- !app_assoc in E. cbn [app] in E.
    destruct (split_cr s1 [x31] _ _ (piece_ncr _ H1) ltac:(repeat constructor) E) as [-> E1].
    pose proof H1 as (_ & _ & Hv1). cbn in Hv1.
    destruct d1 as [|a [|a' d1]]; cbn in Hv1; try lia. cbn in E1. injection E1 as _ E1.
    cbn [app] in E1. rewrite <- ?app_assoc in E1. cbn [app] in E1.
    destruct (split_cr s2 [x30; x31] _ _ (piece_ncr _ H2) ltac:(repeat constructor) E1) as [-> _].
    pose proof H2 as (_ & _ & Hv2). cbn in Hv2.
    specialize (Hc ([x31], [a]) ([x30; x31], d2) (or_introl eq_refl) (or_intror (or_introl eq_refl))).
    cbn in Hc. rewrite <- Hv2 in Hc. specialize (Hc eq_refl). discriminate Hc.
Qed.

Theorem consistency_bytes : SendFree x_inc v_inc /\ ~ SendBO x_inc v_inc /\ ObsReq x_inc v_inc.
Proof.
  assert (Hh : SendHead s_POST' [x2f] fs_inc).
  { apply send_head_qser. vm_compute. reflexivity. }
  assert (F : SendFree x_inc v_inc).
  { exists fs_inc, pay_inc. split; [reflexivity|]. split; [exact Hh|]. right.
    split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
    exists [([x31], [x41]); ([x30; x31], [x42])], []. split.
    - repeat constructor; try discriminate; apply matchb_spec; reflexivity.
    - split; [exact I|]. split; [constructor|]. split; reflexivity. }
  split; [exact F|]. split; [|exact (send_free_obs _ _ F)].
  intros (fs & pay & Ex & Hh' & Hp).
  pose proof Hh' as (Hm & Ht & _ & Hf & _).
  assert (Hfs : forallb field_ok fs = true) by (apply forallb_forall, Forall_forall, Hf).
  pose proof (head_canon _ _ fs pay (proj2 (matchb_spec _ _) Hm) (proj2 (matchb_spec _ _) Ht) Hfs) as H1.
  rewrite <- Ex in H1.
  assert (H2 : Head strict x_inc (s_POST', [x2f], (1, 1)) fs_inc pay_inc)
    by (apply head_canon; vm_compute; reflexivity).
  destruct (head_det2 _ _ _ _ _ _ _ _ H1 H2) as (_ & Hs & ->).
  destruct Hp as [(Hte & _)|(_ & _ & ps & tr & Hok & Hc & _ & Ep & _)].
  - pose proof (field_values_sim s_transfer_encoding _ _ Hs) as V. rewrite Hte in V.
    vm_compute in V. discriminate V.
  - exact (pay_inc_not ps tr Hok Hc (eq_sym Ep)).
Qed.

(** ** IL90: summary *)

Theorem syntax_char :
  (forall w, ILp fam_spec w <-> ObsReq (qw_bytes w) (qw_view w)) /\
  (forall x v, ObsReq x v <-> be_spec strict x = Some (v, [])) /\
  (forall x v, proj_bo (ILp fam_spec) (x, v) <-> Repr x v /\ ObsReq x v) /\
  ObsReq x10 v10 /\ ~ Repr x10 v10 /\
  (forall x v, proj_bo qw_ok (x, v) <-> SendBO x v) /\
  (forall w, Sat qw_ok w <-> SendBO (qw_bytes w) (qw_view w)) /\
  (forall x v, SendFree x v -> ObsReq x v) /\
  (SendFree x_inc v_inc /\ ~ SendBO x_inc v_inc /\ ObsReq x_inc v_inc) /\
  ObsReq (qw_bytes w_ows) (qw_view w_ows) /\ ~ SendBO (qw_bytes w_ows) (qw_view w_ows).
Proof.
  split; [exact ilp_obs|]. split; [exact obs_req_bridge|]. split; [exact ilp_proj_char|].
  split; [exact x10_obs|]. split; [exact x10_not_repr|]. split; [exact send_proj|].
  split; [exact sat_send|]. split; [exact send_free_obs|]. split; [exact consistency_bytes|].
  split; [apply ilp_obs, w_ows_ilp|]. intros H. apply ows_not_sat, sat_send, H.
Qed.
