(** * Lemmas for the body functions: octets, offsets, folding *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.ExtLemmas FvHap.Verif.Ring FvHap.Verif.BufSpecs FvHap.Verif.BodySpecs FvHap.Verif.Verif_buf.
Require HapFV.HapOct HapFV.HapChunk.
Require Import HapFV.HapState HapFV.HapBody.
Local Open Scope logic.

Lemma repr_zmod x : Int.repr (Int64.Z_mod_modulus x) = Int.repr x.
Proof. exact (loword_repr x). Qed.

Lemma ring_fold b size area head cv l : at_ring size head cv l -> 2 * size <= Int.max_signed ->
  bufst b size area (Zlength l) head * data_at Ews (tarray tschar size) cv area |-- ring b size l.
Proof. intros. unfold ring, ringat. Exists area head cv. entailer!. Qed.

Lemma ringat_fold b size area head cv l : ringat b size area head cv l |-- ring b size l.
Proof. unfold ring. Exists area head cv. apply derives_refl. Qed.

Lemma ring_len b size l : ring b size l |-- !! (Zlength l <= size /\ 2 * size <= Int.max_signed).
Proof. unfold ring, ringat. Intros area head cv. destruct H as (_ & _ & L & _). entailer!. Qed.

(** ** Counting octets *)
Lemma zlen_nn x : 0 <= zlen x.
Proof. apply Zlength_nonneg. Qed.

Lemma zlen_app h1 h2 : zlen (b_used (h1 ++ h2)) = zlen (b_used h1) + zlen (b_used h2).
Proof. unfold zlen, b_used. rewrite List.flat_map_app, Zlength_app. reflexivity. Qed.

Lemma pay_app h1 h2 : b_pay (h1 ++ h2) = b_pay h1 ++ b_pay h2.
Proof. apply List.flat_map_app. Qed.

Lemma zlen_first r (x : HapFV.HapOct.octs) : 0 <= r <= Zlength x -> zlen (firstn (Z.to_nat r) x ++ []) = r.
Proof.
  intros H. unfold zlen. rewrite app_nil_r. rewrite Zlength_correct in *. rewrite length_firstn. lia.
Qed.

Lemma W_skip l x k : 0 <= x -> 0 <= k -> W l (x + k) = skipn (Z.to_nat k) (W l x).
Proof.
  intros Hx Hk. unfold W, tobs. rewrite skipn_map. f_equal.
  destruct (zlt (Zlength l) (x + k)) as [L|L].
  - rewrite sublist_nil_gen by lia. destruct (zlt (Zlength l) x); [rewrite sublist_nil_gen by lia; rewrite skipn_nil; reflexivity|].
    symmetry. apply skipn_all2. pose proof (Zlength_correct (sublist x (Zlength l) l)) as E. rewrite Zlength_sublist in E by lia. lia.
  - rewrite (sublist_split x (x + k) (Zlength l)) by lia.
    pose proof (Zlength_correct (sublist x (x + k) l)) as E. rewrite Zlength_sublist in E by lia.
    rewrite skipn_app. rewrite skipn_all2 by lia. replace (Z.to_nat k - _)%nat with 0%nat by lia. reflexivity.
Qed.

Lemma tobs_first l x k : 0 <= x -> 0 <= k -> x + k <= Zlength l -> tobs (sublist x (x + k) l) = firstn (Z.to_nat k) (W l x).
Proof.
  intros Hx Hk Hl. unfold W, tobs. rewrite firstn_map. f_equal. rewrite (sublist_split x (x + k) (Zlength l)) by lia.
  pose proof (Zlength_correct (sublist x (x + k) l)) as E. rewrite Zlength_sublist in E by lia.
  rewrite List.firstn_app. replace (Z.to_nat k - _)%nat with 0%nat by lia. rewrite firstn_all2 by lia. simpl. rewrite app_nil_r. reflexivity.
Qed.

Lemma repr0_64 z : 0 <= z <= Int64.max_unsigned -> Int64.repr z = Int64.zero -> z = 0.
Proof. intros H E. apply (f_equal Int64.unsigned) in E. rewrite Int64.unsigned_repr in E by lia. exact E. Qed.

Lemma brep_app C l l1 l2 ofs u q1 ev q2 : 0 <= ofs -> 0 <= u -> BRep l l1 ofs u q1 -> BodyRun C q1 ev q2 ->
  Zlength l2 = Zlength l1 -> W l2 (ofs + u + zlen (b_used ev)) = W l1 (ofs + u + zlen (b_used ev)) -> BRep l l2 ofs (u + zlen (b_used ev)) q2.
Proof.
  intros Ho Hu (L1 & L2 & L3) (_ & _ & _ & B & _) E1 E2. pose proof (zlen_nn (b_used ev)) as N. rewrite B in L3.
  assert (X : zlen (b_used ev) <= Zlength l1 - (ofs + u)).
  { rewrite <- (Zlength_W l1 (ofs + u)) by lia. rewrite L3, Zlength_app. unfold zlen. pose proof (Zlength_nonneg (q_buf q2)). lia. }
  split; [lia|]. split; [lia|]. rewrite Z.add_assoc, E2, W_skip, L3 by lia. unfold zlen. rewrite Zlength_correct, Nat2Z.id.
  rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** [size], read back from the area's length. *)
Ltac fix_trash := match goal with X : at_ring _ _ _ _ |- trashb _ ?a |-- trashb _ ?b => replace a with b by (symmetry; exact (proj1 X)) end; apply derives_refl.

Lemma htxp_fold HB hb dst p d f : field_at Ews t_htx (DOT _flags) (Vint f) p * HB hb p d * data_at Ews (tptr t_htx) p dst |-- htxp HB hb dst d f.
Proof. unfold htxp. Exists p. cancel. Qed.

Lemma brep_trans l l1 l2 ofs u u2 q1 q2 : BRep l l1 ofs u q1 -> BRep l1 l2 (ofs + u) u2 q2 -> BRep l l2 ofs (u + u2) q2.
Proof. intros (A1 & A2 & A3) (B1 & B2 & B3). unfold BRep. rewrite Z.add_assoc. split; [lia|split; [lia|exact B3]]. Qed.

Lemma err_rep_trans err ofs u u2 f' ep es ep' es' r : err_rep err (ofs + u) u2 f' ep es ep' es' r ->
  err_rep err ofs (u + u2) f' ep es ep' es' (match err with None => u + r | Some _ => 0 end).
Proof.
  unfold err_rep. destruct err as [(s, p)|]; intros (A & B & D & E); [|repeat split; auto; lia].
  repeat split; auto. rewrite D || rewrite E. f_equal. f_equal. lia.
Qed.

Lemma pay_rep_trans err d d1 d2 h1 h2 : d1 = d ++ b_pay h1 -> pay_rep err d1 d2 h2 -> pay_rep err d d2 (h1 ++ h2).
Proof. intros -> H E. rewrite (H E), pay_app, app_assoc. reflexivity. Qed.

(** The states between two calls. *)
Definition is_part (q : hapreq) : Prop := is_body q \/ q_state q = MTlr.

(** What the parser and the message hold when the loop ends. *)
Lemma empty_stop C l1 o q1 : o = Zlength l1 -> W l1 o = q_buf q1 -> q_err q1 = None -> BInv q1 -> hflag F_CHNK (q_flags q1) = true -> is_part q1 -> BStop C q1.
Proof.
  intros -> W1 E I K [B|T]; [|right; right; left; exact T]. rewrite W_end in W1. left. apply wait_empty; auto.
  destruct B as [S|[S|S]]; auto. right; right. split; [exact S|]. unfold BInv in I. rewrite S in I. exact (I K).
Qed.

Lemma part_uchar q : is_part q -> tc_val tuchar (Vint (Int.repr (zst (q_state q)))).
Proof. intros [[E|[E|E]]|E]; rewrite E; simpl; rewrite Int.unsigned_repr; rep_lia. Qed.

Lemma past_uchar C q h q' : BodyRun C q h q' -> is_body q -> tc_val tuchar (Vint (Int.repr (zst (q_state q')))).
Proof.
  intros (R & _) B. assert (N : forall k, q_state q' <> MHdr k).
  { apply (run_past C q h q' R). intros k. destruct B as [E|[E|E]]; rewrite E; discriminate. }
  destruct (q_state q') as [k| | | | |]; [exfalso; exact (N k eq_refl)|..]; simpl; rewrite Int.unsigned_repr; rep_lia.
Qed.

Definition h1mv (q : hapreq) (nx ec ep es : val) : reptype t_h1m :=
  (Vint (Int.repr (zst (q_state q))), (Vint (Int.repr (Z.of_N (q_flags q))),
    (Vlong (Int64.repr (Z.of_N (q_curr q))), (Vlong (Int64.repr (Z.of_N (q_body q))), (nx, (ec, (ep, es))))))).
Lemma h1mv_fold h q nx ec ep es : data_at Ews t_h1m (Vint (Int.repr (zst (q_state q))), (Vint (Int.repr (Z.of_N (q_flags q))),
    (Vlong (Int64.repr (Z.of_N (q_curr q))), (Vlong (Int64.repr (Z.of_N (q_body q))), (nx, (ec, (ep, es))))))) h |-- h1m h q nx ec ep es.
Proof. apply derives_refl. Qed.

