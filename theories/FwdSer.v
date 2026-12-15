(** * What a proxy writes back: chunked re-encoding and the general response writer

    [RSer] covers the canonical sender: HTTP/1.1, framed by
    Content-Length.  Real intermediaries do more: when the length is not
    known in advance they re-encode the content as chunked for an
    HTTP/1.1 client, or delimit it by closing the connection; they keep
    the upstream's Content-Length on a bodiless response; and some keep
    the upstream's version.  This file gives one writer for all of that.

    - [hex n]: the chunk size in lowercase hexadecimal, as nginx
      ("%xO") and HAProxy write it.  [hex_ok]: it is a [chunk_size] whose
      value is [n].
    - [chunk_enc hx cs tr]: the chunks [cs] (empty ones are skipped: a
      zero size would end the body), the last chunk "0", the trailer
      fields [tr], then the final CRLF.  The size writer [hx] is a
      parameter: any writer that produces a [chunk_size] of the right value
      (leading zeros included) will do ([hx_ok]).
      [chunk_roundtrip]: a strict reader decodes exactly the concatenation
      of [cs] and the trailers [tr], and stops right after them.
    - [oser hx v code rs fs fr body]: status line with version [v], the
      field lines [fs] as given, and the content framed by [fr]
      (bodiless, Content-Length, chunked, or close).
      [oser_roundtrip]: when the framing fields in [fs] agree with [fr]
      ([ofr_ok]), a strict client reads back the status, the reason, the
      fields, the content and the trailers, and stops where the writer
      stopped; [oser_all_profiles] extends it to every client profile.
      This is the "no response splitting" half of a forwarding model: the
      per-server files only have to show that the server's framing choice
      satisfies [ofr_ok]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser RSer.
Import ListNotations.

(** ** Hexadecimal chunk sizes *)

Definition hexd (k : nat) : byte :=
  match Byte.of_nat (if k <? 10 then 48 + k else 87 + k) with Some b => b | None => x30 end.

Lemma hexd_ok k : k < 16 -> matchb HEXDIG [hexd k] = true /\ hex_digit_value (hexd k) = k.
Proof. intros H. do 16 (destruct k as [|k]; [split; vm_compute; reflexivity|]). lia. Qed.

Fixpoint hexs (fuel n : nat) : bytes :=
  match fuel with
  | 0 => []
  | S f => if n <? 16 then [hexd n] else hexs f (n / 16) ++ [hexd (n mod 16)]
  end.

Definition hex (n : nat) : bytes := hexs (S n) n.

Lemma hex_value_snoc u b : hex_value (u ++ [b]) = hex_value u * 16 + hex_digit_value b.
Proof. unfold hex_value. rewrite fold_left_app. reflexivity. Qed.

Lemma hexs_ok fuel : forall n, n < fuel ->
  hexs fuel n <> [] /\ Forall (fun b => matchb HEXDIG [b] = true) (hexs fuel n) /\ hex_value (hexs fuel n) = n.
Proof.
  induction fuel as [|fuel IH]; intros n Hn; [lia|]. cbn [hexs].
  destruct (n <? 16) eqn:L.
  - apply Nat.ltb_lt in L. destruct (hexd_ok n L) as [Hd Hv].
    split; [discriminate|]. split; [constructor; [exact Hd|constructor]|].
    unfold hex_value. cbn [fold_left]. rewrite Hv. reflexivity.
  - apply Nat.ltb_ge in L.
    destruct (hexd_ok (n mod 16) (Nat.mod_upper_bound n 16 ltac:(lia))) as [Hd Hv].
    destruct (IH (n / 16)) as (_ & F & Hval); [assert (n / 16 < n) by (apply Nat.div_lt; lia); lia|].
    split; [intros E; apply app_eq_nil in E as [_ E]; discriminate E|].
    split; [apply Forall_app; split; [exact F|constructor; [exact Hd|constructor]]|].
    rewrite hex_value_snoc, Hval, Hv. pose proof (Nat.div_mod_eq n 16). lia.
Qed.

Lemma hex_ok n : matches chunk_size (hex n) /\ hex_value (hex n) = n.
Proof.
  destruct (hexs_ok (S n) n ltac:(lia)) as (Hne & F & Hv).
  split; [apply plus_of; assumption|exact Hv].
Qed.

(** A chunk-size writer is acceptable when it writes a [chunk_size] of the
    right value for every positive size. *)
Definition hx_ok (hx : nat -> bytes) : Prop :=
  forall n, 0 < n -> matches chunk_size (hx n) /\ hex_value (hx n) = n.

Lemma hex_hx_ok : hx_ok hex.
Proof. intros n _. apply hex_ok. Qed.

(** ** Chunked encoding *)

Definition chunk1 (hx : nat -> bytes) (d : bytes) : bytes :=
  match d with [] => [] | _ :: _ => hx (length d) ++ CRLF_b ++ d ++ CRLF_b end.

Definition chunk_enc (hx : nat -> bytes) (cs : list bytes) (tr : list field) : bytes :=
  flat_map (chunk1 hx) cs ++ x30 :: CRLF_b ++ flat_map ser_field tr ++ CRLF_b.

Lemma lff_chunk_size : alpha_ok lff chunk_size = true. Proof. vm_compute. reflexivity. Qed.

Lemma flush_strict_pos pos n v : field_ok (n, v) = true ->
  flush strict pos (Some (n, v)) = Some [(n, v)].
Proof.
  unfold field_ok. simpl. intros H. rewrite !andb_true_iff in H. destruct H as [[_ Hv] Ht].
  apply bytes_eqb_eq in Ht. unfold flush, fvalue, frule.
  destruct pos; simpl; rewrite ?Hv, ?Ht; reflexivity.
Qed.

Lemma flush_none p pos : flush p pos None = Some [].
Proof. reflexivity. Qed.

(** [ser_fields_ok] for any position (the trailer section in particular). *)
Lemma ser_fields_pos pos fs : forall cur o first z,
  flush strict pos cur = Some o -> forallb field_ok fs = true ->
  Fields strict pos cur first (flat_map ser_field fs ++ CRLF_b ++ z) (o ++ fs) z.
Proof.
  induction fs as [|[n v] fs IH]; intros cur o first z Hf Hok.
  - simpl. rewrite app_nil_r. eapply F_end; [|exact Hf].
    exact (pline_strict pos [] z (Forall_nil _)).
  - simpl in Hok |- *. apply andb_true_iff in Hok as [Hn Hfs].
    pose proof Hn as Hn'. unfold field_ok in Hn'. simpl in Hn'.
    rewrite !andb_true_iff in Hn'. destruct Hn' as [[Hname Hval] _].
    apply matchb_spec in Hname, Hval.
    replace ((ser_field (n, v) ++ flat_map ser_field fs) ++ CR :: LF :: z)
      with ((n ++ COLON :: v) ++ CR :: LF :: (flat_map ser_field fs ++ CR :: LF :: z))
      by (unfold ser_field, CRLF_b; cbn [fst snd]; rewrite <- !app_assoc; cbn [app];
          rewrite <- !app_assoc; reflexivity).
    change (o ++ (n, v) :: fs) with (o ++ ([(n, v)] ++ fs)).
    eapply F_field.
    + apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_name Hname)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_flr Hval)].
    + exact Hname.
    + exact Hf.
    + exact (IH _ _ false z (flush_strict_pos pos n v Hn) Hfs).
Qed.

Lemma line_strict_chunk c z : Forall (fun b => lff b = true) c ->
  line false (bare_cr_chunk strict) (c ++ CR :: LF :: z) = LOk c z.
Proof. intros H. change (bare_cr_chunk strict) with false. rewrite line_nocr. apply next_line_crlf. exact H. Qed.

Lemma ext_nil : matches chunk_ext [].
Proof. apply matchb_spec. reflexivity. Qed.

Theorem chunk_roundtrip hx cs tr y : hx_ok hx -> forallb field_ok tr = true ->
  Chunked strict (chunk_enc hx cs tr ++ y) (concat cs) tr y.
Proof.
  intros Hx Htr. induction cs as [|d cs IH].
  - unfold chunk_enc. cbn [flat_map concat app].
    assert (Hz : matches zeros [x30]) by (apply matchb_spec; reflexivity).
    apply (C_last strict _ (flat_map ser_field tr ++ CRLF_b ++ y) [x30] []).
    + rewrite app_nil_r. unfold CRLF_b. cbn [app]. rewrite <- ?app_assoc. cbn [app].
      apply (line_strict_chunk [x30]). constructor; [reflexivity|constructor].
    + exact Hz.
    + exact ext_nil.
    + change tr with ([] ++ tr) at 2. apply ser_fields_pos; [reflexivity|exact Htr].
  - unfold chunk_enc in IH |- *. cbn [flat_map concat]. destruct d as [|b d'].
    + cbn [chunk1 app]. exact IH.
    + destruct (Hx (length (b :: d')) ltac:(simpl; lia)) as [Hs Hv].
      rewrite <- (app_assoc (chunk1 hx (b :: d'))).
      set (hs := hx (length (b :: d'))) in *.
      set (rest := flat_map (chunk1 hx) cs ++ x30 :: CRLF_b ++ flat_map ser_field tr ++ CRLF_b) in *.
      assert (E : (chunk1 hx (b :: d') ++ rest) ++ y =
                  (hs ++ []) ++ CR :: LF :: ((b :: d') ++ CR :: LF :: (rest ++ y))).
      { unfold chunk1. fold hs. rewrite app_nil_r. unfold CRLF_b. rewrite <- ?app_assoc. cbn [app].
        rewrite <- ?app_assoc. reflexivity. }
      rewrite E. eapply C_chunk.
      * apply line_strict_chunk. rewrite app_nil_r. exact (alpha_ok_sound _ _ _ lff_chunk_size Hs).
      * exact Hs.
      * exact ext_nil.
      * rewrite Hv. simpl. lia.
      * symmetry. exact Hv.
      * reflexivity.
      * exact IH.
Qed.

(** ** The general writer *)

(** How the content is delimited:
    - [OBodiless]: nothing follows the header section (HEAD, 1xx, 204, 304);
    - [OLen]: Content-Length;
    - [OChunk cs tr]: chunked, with chunks [cs] and trailers [tr];
    - [OClose]: the content runs until the connection closes. *)
Inductive ofr := OBodiless | OLen | OChunk (cs : list bytes) (tr : list field) | OClose.

Definition opayload (hx : nat -> bytes) (fr : ofr) (body : bytes) : bytes :=
  match fr with
  | OBodiless => []
  | OLen | OClose => body
  | OChunk cs tr => chunk_enc hx cs tr
  end.

Definition obody (fr : ofr) (body : bytes) : bytes := match fr with OBodiless => [] | _ => body end.
Definition otr (fr : ofr) : list field := match fr with OChunk _ tr => tr | _ => [] end.

Definition oser (hx : nat -> bytes) (v : bytes) (code : nat) (rs : bytes) (fs : list field) (fr : ofr) (body : bytes) : bytes :=
  v ++ SP :: st_bytes code ++ SP :: rs ++ CRLF_b ++ flat_map ser_field fs ++ CRLF_b ++ opayload hx fr body.

Definition s_HTTP10 : bytes := [x48; x54; x54; x50; x2f; x31; x2e; x30].

(** The framing fields agree with the framing.  [eof] and [y] are what the
    client sees after the response: a close-delimited response is the
    last thing on its connection. *)
Definition ofr_ok (m : bytes) (code minor : nat) (fs : list field) (fr : ofr) (body : bytes) (eof : bool) (y : bytes) : Prop :=
  tunnel m code = false /\
  match fr with
  | OBodiless => no_body m code = true
  | OLen => no_body m code = false /\ field_values s_transfer_encoding fs = [] /\
            exists w, field_values s_content_length fs = [w] /\ matches content_length w /\ decimal_value w = length body
  | OChunk cs tr => no_body m code = false /\ minor = 1 /\
            field_values s_transfer_encoding fs = [s_chunked] /\ field_values s_content_length fs = [] /\
            concat cs = body /\ forallb field_ok tr = true
  | OClose => no_body m code = false /\ field_values s_transfer_encoding fs = [] /\
            field_values s_content_length fs = [] /\ eof = true /\ y = []
  end.

Definition ver_ok (v : bytes) (minor : nat) : Prop := (v = s_HTTP11 /\ minor = 1) \/ (v = s_HTTP10 /\ minor = 0).

Lemma ver_ok_facts v minor : ver_ok v minor ->
  matches HTTP_version v /\ version_of v = (1, minor) /\ Forall (fun b => lff b = true) v.
Proof.
  intros [[-> ->]|[-> ->]]; (split; [apply matchb_spec; reflexivity|split; [reflexivity|]]);
    repeat constructor.
Qed.

Theorem oser_roundtrip hx m v minor code rs fs fr body eof y :
  hx_ok hx -> ver_ok v minor -> code < 1000 ->
  matchb reason_phrase rs = true -> bytes_eqb (trim_lws (SP :: rs)) rs = true ->
  forallb field_ok fs = true ->
  ofr_ok m code minor fs fr body eof y ->
  exists c, Resp rstrict eof m (oser hx v code rs fs fr body ++ y)
              (mkResponse (1, minor) code rs fs (obody fr body) (otr fr)) y c.
Proof.
  intros Hx Hv Hc Hr Htr Hfs [Htn Hfr].
  apply matchb_spec in Hr. apply bytes_eqb_eq in Htr.
  destruct (ver_ok_facts v minor Hv) as (Hvm & Hvv & Hvl).
  destruct (st_bytes_ok code Hc) as [Hs Hsv].
  pose proof (SL_strict rstrict v (st_bytes code) rs Hvm Hs Hr) as HSL.
  rewrite Hsv, Htr, Hvv in HSL.
  assert (E : oser hx v code rs fs fr body ++ y =
              (v ++ SP :: st_bytes code ++ SP :: rs) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ opayload hx fr body ++ y)).
  { unfold oser. repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E.
  assert (HH : RHead rstrict ((v ++ SP :: st_bytes code ++ SP :: rs) ++ CR :: LF ::
              (flat_map ser_field fs ++ CRLF_b ++ opayload hx fr body ++ y)) (1, minor) code rs fs
              (opayload hx fr body ++ y)).
  { eapply RH_intro; [|exact HSL|].
    - apply pline_strict. apply Forall_app. split; [exact Hvl|].
      constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_status Hs)|].
      constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_reason Hr)].
    - exact (ser_fields_ok fs None [] true (opayload hx fr body ++ y) eq_refl Hfs). }
  destruct fr as [| |cs tr|]; cbn [opayload obody otr].
  - exists CClose. eapply Rs_intro; [exact HH|reflexivity|apply RB_nobody; assumption|left; reflexivity].
  - destruct Hfr as (Hnb & Hte & w & Hcl & Hw & Hwv).
    exists CClose. eapply Rs_intro; [exact HH|reflexivity| |].
    + eapply RB_framed with (forced := false); auto.
      * right. rewrite Hcl. discriminate.
      * eapply B_length; auto; rewrite Hcl; rewrite ?(cl_elems_single w Hw), ?(cl_pieces_single w Hw).
        -- discriminate.
        -- constructor; [exact Hw|constructor].
        -- constructor; [exact Hwv|constructor].
        -- simpl. lia.
    + simpl. left. reflexivity.
  - destruct Hfr as (Hnb & -> & Hte & Hcl & <- & Ht).
    exists CClose. eapply Rs_intro; [exact HH|reflexivity| |].
    + eapply RB_framed; auto.
      * left. rewrite Hte. discriminate.
      * apply B_chunked; rewrite ?Hte, ?Hcl;
          first [ exact (chunk_roundtrip hx cs tr y Hx Ht)
                | discriminate
                | (intros H; discriminate H)
                | (intros H; exfalso; apply H; reflexivity)
                | (intros H; vm_compute in H; discriminate H)
                | (replace (list_elems [s_chunked]) with [s_chunked] by reflexivity;
                   constructor; [apply matchb_spec; reflexivity|constructor])
                | (vm_compute; reflexivity) ].
    + rewrite Hcl. simpl. left. reflexivity.
  - destruct Hfr as (Hnb & Hte & Hcl & -> & ->).
    exists CClose. rewrite app_nil_r in HH |- *.
    eapply Rs_intro; [exact HH|reflexivity|apply RB_eof; auto|reflexivity].
Qed.

Corollary oser_all_profiles rq hx m v minor code rs fs fr body eof y :
  hx_ok hx -> ver_ok v minor -> code < 1000 ->
  matchb reason_phrase rs = true -> bytes_eqb (trim_lws (SP :: rs)) rs = true ->
  forallb field_ok fs = true ->
  ofr_ok m code minor fs fr body eof y ->
  exists r' c', spec_resp rq eof m (oser hx v code rs fs fr body ++ y) = RAccept r' y c' /\
    rsp_status r' = code /\ rsp_reason r' = rs /\ rsp_body r' = obody fr body.
Proof.
  intros Hx Hv Hc Hr Htr Hfs Hfr.
  destruct (oser_roundtrip hx m v minor code rs fs fr body eof y Hx Hv Hc Hr Htr Hfs Hfr) as [c Hc'].
  destruct (spec_resp_complete rq _ _ _ _ _ _ (Resp_mono rstrict rq (rprofile_le_strict rq) _ _ _ _ _ _ Hc'))
    as (r' & c' & E & (_ & Hs & Hrs & _ & Hb & _)).
  exists r', c'. cbn [rsp_status rsp_reason rsp_body] in Hs, Hrs, Hb. auto.
Qed.
