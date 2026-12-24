(** * HF-III-A, when chunked content is over (HF95, HF96; RFC 9112 §7.1, §8)

    [Spec.ChunksDead] names chunked content that no more octets can save
    as long as its last line is still open: "zz" is dead.  The same line
    with its CRLF is not in it, nor is a line that ends with LF alone, nor
    a trailer section that is complete: [Spec.Allowed] lets a recipient
    wait after them, for nothing.  [ChunksOver] adds these.

    [req_wait_not_over], [rsp_wait_not_over]: no profile waits there, so a
    recipient that must not is possible.  [HFServerRead] and
    [HFClientRead] use it as a condition for waiting. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Viable Grammar Facts Spec SpRun Exec Mono Sound Complete Wait Dead Response.
Import ListNotations.

Inductive ChunksOver : bytes -> Prop :=
| CO_dead x : ChunksDead x -> ChunksOver x
| CO_lf x : next_line false x = LBad -> ChunksOver x
| CO_line x c x1 : next_line false x = LOk c x1 -> matchb chunk_rule (map (sub_byte CR SP) c) = false -> ChunksOver x
| CO_data x c x1 hs ext : next_line false x = LOk c x1 -> span is_hexdig c = (hs, ext) -> 0 < hex_value hs ->
    S (hex_value hs) < length x1 -> nth (S (hex_value hs)) x1 x00 <> LF -> ChunksOver x
| CO_trailer x c x1 hs ext : next_line false x = LOk c x1 -> span is_hexdig c = (hs, ext) -> hex_value hs = 0 ->
    FieldsDead x1 \/ FieldsEnded x1 -> ChunksOver x
| CO_chunk x c x1 hs ext d x2 : next_line false x = LOk c x1 -> span is_hexdig c = (hs, ext) -> 0 < hex_value hs ->
    length d = hex_value hs -> x1 = d ++ CR :: LF :: x2 -> ChunksOver x2 -> ChunksOver x.

Section Waits.
  Variable p : Profile.

  Lemma chunks_over_not_more : forall x, ChunksOver x -> forall k, chunk_loop p k x = More -> False.
  Proof.
    induction 1 as [x D|x E|x c x1 E M|x c x1 hs ext E Sp Hpos Hlt Hnth|x c x1 hs ext E Sp Z F|x c x1 hs ext d x2 E Sp Hpos Hd Hx1 _ IH];
      intros [|k] H; try (exact (chunks_dead_not_more p _ D _ H)); cbn [chunk_loop] in H; try discriminate.
    - unfold line in H. rewrite E in H. discriminate.
    - rewrite (line_next_false _ _ _ _ E) in H. destruct (span is_hexdig (sb (bare_cr_chunk p) c)) as [hs ext] eqn:Sp.
      destruct (matchb chunk_size hs && matchb chunk_ext ext) eqn:K; [|discriminate]. apply andb_true_iff in K as [K1 K2]. apply matchb_spec in K1, K2.
      apply not_true_iff_false in M. apply M. apply matchb_spec. rewrite <- (map_sub_sb (bare_cr_chunk p)). apply cr_sp_map; [exact cr_sp_chunk|].
      rewrite (span_spec _ _ _ _ Sp). constructor; assumption.
    - rewrite (line_next_false _ _ _ _ E), (span_hex_sb _ _ _ _ Sp) in H. destruct (negb _); [discriminate|].
      replace (hex_value hs =? 0) with false in H by (symmetry; apply Nat.eqb_neq; lia).
      replace (length x1 <? hex_value hs + 2) with false in H by (symmetry; apply Nat.ltb_ge; lia).
      rewrite (skipn_nth_cons_d (hex_value hs) x1 x00 ltac:(lia)), (skipn_nth_cons_d (S (hex_value hs)) x1 x00 Hlt) in H.
      replace (byte_eqb (nth (S (hex_value hs)) x1 x00) LF) with false in H by (symmetry; apply not_true_iff_false; intros Q; apply byte_eqb_eq in Q; contradiction).
      rewrite andb_false_r in H. discriminate.
    - rewrite (line_next_false _ _ _ _ E), (span_hex_sb _ _ _ _ Sp), Z in H. destruct (negb _); [discriminate|]. cbn [Nat.eqb] in H.
      destruct (matchb zeros hs); [|discriminate]. apply res_map_more in H. destruct F as [F|F]; [exact (fields_dead_not_more p _ _ F _ _ _ H)|exact (fields_loop_more p _ _ _ _ _ H F)].
    - rewrite (line_next_false _ _ _ _ E), (span_hex_sb _ _ _ _ Sp) in H.
      destruct (negb _); [discriminate|].
      replace (hex_value hs =? 0) with false in H by (symmetry; apply Nat.eqb_neq; lia).
      subst x1. rewrite length_app in H. cbn [length] in H.
      replace (length d + S (S (length x2)) <? hex_value hs + 2) with false in H by (symmetry; apply Nat.ltb_ge; lia).
      rewrite <- Hd, skipn_app, skipn_all, Nat.sub_diag in H. cbn [skipn List.app] in H.
      rewrite byte_eqb_refl, byte_eqb_refl in H. cbn [andb] in H.
      apply res_map_more in H. exact (IH _ H).
  Qed.
End Waits.

(** A request, and a response to [m], whose chunked content is over. *)
Definition ReqOver (x : bytes) : Prop :=
  exists m t minor fs x1, Head lenient_req x (m, t, (1, minor)) fs x1 /\ bytes_eqb m s_CONNECT = false /\ field_values s_transfer_encoding fs <> [] /\ ChunksOver x1.
Definition RspOver (m x : bytes) : Prop :=
  exists minor st rs fs x1, RHead rlenient x (1, minor) st rs fs x1 /\ tunnel m st = false /\ no_body m st = false /\ field_values s_transfer_encoding fs <> [] /\
    last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [] = s_chunked /\ ChunksOver x1.

Theorem req_wait_not_over p x : spec p x = ONeedMore -> ~ ReqOver x.
Proof.
  intros W (m & t & minor & fs & x1 & Hh & Hc & Hte & Hd). assert (H : exec_fuel p (S (length x)) x = More).
  { unfold spec in W. destruct (exec_fuel p (S (length x)) x) as [[? ?] ?|?| |] eqn:E; try discriminate W; [reflexivity|destruct (exec_fuel_no_oof p x E)]. }
  unfold exec_fuel in H. destruct (early p (S (length x)) x); [discriminate|]. unfold exec_core in H.
  destruct (head_loop p (S (length x)) x) as [[[[m' t'] [maj minor']] fs'] x1'| | |] eqn:Eh; try discriminate.
  - destruct (head_lenient_same p _ _ _ _ _ _ _ (head_loop_sound p _ _ _ _ _ Eh) Hh) as (Erl & -> & Ete). injection Erl as -> -> -> ->.
    repeat match goal with H : (if ?b then _ else _) = More |- _ => destruct b; [discriminate|] end.
    apply res_map_more in H. unfold req_body_exec in H. rewrite Hc in H. unfold body_exec in H. cbv zeta in H.
    assert (Hne : field_values s_transfer_encoding fs' <> []) by (intros E; apply Hte, Ete, E).
    destruct (field_values s_transfer_encoding fs') eqn:Ef; [contradiction|].
    repeat match goal with H : (if ?c then _ else _) = More |- _ => destruct c; [discriminate|] end.
    apply res_map_more in H. exact (chunks_over_not_more p _ Hd _ H).
  - exact (head_loop_more p _ _ Eh (Head_ended _ _ _ _ _ Hh)).
Qed.

Theorem rsp_wait_not_over m x : spec_resp rlenient false m x = RNeedMore -> ~ RspOver m x.
Proof.
  intros W (minor' & st' & rs' & fs' & x1' & Hh' & Tn & Nb & Hte & Hlast & Hd).
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hh' (S (length x))) as (fs & EB & SB); [lia|].
  unfold spec_resp, resp_exec in W. rewrite EB in W. cbn [Nat.eqb negb] in W.
  pose proof (field_values_sim s_transfer_encoding _ _ SB) as VA.
  assert (Hte0 : field_values s_transfer_encoding fs <> []) by (intros E0; apply Hte, (map_sq_nil _ _ VA), E0).
  assert (Els : map coding_name (list_elems (field_values s_transfer_encoding fs')) = map coding_name (list_elems (field_values s_transfer_encoding fs))).
  { apply map_sq_coding. rewrite <- !list_elems_sq, VA. reflexivity. }
  rewrite Els in Hlast. unfold rbody_exec in W. rewrite Tn, Nb in W.
  assert (Tc : te_close_b (rp_base rlenient) minor' fs = false).
  { apply not_true_iff_false. intros Tc. apply te_close_b_iff in Tc as (_ & _ & _ & L & _). exact (L Hlast). }
  rewrite Tc in W. cbn [orb] in W. destruct (field_values s_transfer_encoding fs) eqn:Ete; [contradiction|]. cbn [is_nil_list andb] in W.
  unfold body_exec in W. rewrite Ete in W. cbv zeta in W.
  repeat match goal with H : context [if ?c then Err _ else _] |- _ => destruct c; [discriminate|] end.
  pose proof (chunks_over_not_more (rp_base rlenient) _ Hd (S (length x))) as N. pose proof (Resp_mono) as _.
  destruct (chunk_loop (rp_base rlenient) (S (length x)) x1') as [[? ?] ?|?| |] eqn:C; try discriminate W; [exact (N eq_refl)|].
  apply (chunk_loop_fuel) in C. pose proof (RHead_length _ _ _ _ _ _ _ Hh'). lia.
Qed.
