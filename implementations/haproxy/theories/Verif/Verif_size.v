(** * [h1_parse_chunk_size]: the size line on a buffer that may wrap

    The body is the loop around [h1_chunk_size_line] ([Verif_line]).  A
    line that crosses the end of the area is parsed again after
    [b_slow_realign_ofs], which is assumed. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs FvHap.Verif.Lib FvHap.Verif.ExtLemmas FvHap.Verif.Tac.
Require Import FvHap.Verif.Ring FvHap.Verif.BufSpecs FvHap.Verif.Verif_buf.
Require HapFV.HapOct HapFV.HapChunk.
Local Open Scope logic.

Definition Gsize : funspecs := [b_wrap_spec; b_peek_spec; h1_chunk_size_line_spec; b_slow_realign_ofs_spec; h1_parse_chunk_size_spec].

(** What the loop returns, from what the helper reports on the first [a] of
    the octets. *)
Lemma size_ret_part l s a ret m z : 0 <= s -> 0 <= a -> s + a <= Zlength l ->
  HapFV.HapChunk.size_line (tobs (sublist s (s + a) l)) = HapFV.HapChunk.SzLine m z -> ret = a - Zlength z ->
  HapFV.HapChunk.SizeRet (W l s) ret m /\ 0 <= Zlength z <= a.
Proof.
  intros Hs Ha Hl E ->.
  assert (X : W l s = tobs (sublist s (s + a) l) ++ tobs (sublist (s + a) (Zlength l) l)).
  { unfold W, tobs. rewrite <- map_app. f_equal. rewrite <- sublist_split by lia. reflexivity. }
  assert (L : Zlength (tobs (sublist s (s + a) l)) = a) by (unfold tobs; rewrite Zlength_map, Zlength_sublist; lia).
  pose proof (HapFV.HapChunk.size_line_len _ _ _ E) as Lz. pose proof (Zlength_nonneg z).
  rewrite Zlength_correct in L. rewrite (Zlength_correct z) in *.
  split; [|lia]. unfold HapFV.HapChunk.SizeRet. rewrite X, (HapFV.HapChunk.size_line_app_ok _ _ _ _ E). split; [|reflexivity].
  rewrite !length_app. lia.
Qed.

Lemma size_bad_part l s a ret : 0 <= s -> 0 <= a -> s + a <= Zlength l ->
  HapFV.HapChunk.size_line (tobs (sublist s (s + a) l)) = HapFV.HapChunk.SzBad -> ret < 0 ->
  HapFV.HapChunk.SizeRet (W l s) ret 0%N.
Proof.
  intros Hs Ha Hl E Hr.
  assert (X : W l s = tobs (sublist s (s + a) l) ++ tobs (sublist (s + a) (Zlength l) l)).
  { unfold W, tobs. rewrite <- map_app. f_equal. rewrite <- sublist_split by lia. reflexivity. }
  unfold HapFV.HapChunk.SizeRet. rewrite X, (HapFV.HapChunk.size_line_app_err _ _ E). exact Hr.
Qed.

Lemma add_ptr_long p a : isptr p -> force_val (sem_binary_operation' Oadd (tptr tschar) tlong p (Vlong (Int64.repr a))) = offset_val a p.
Proof.
  destruct p; try contradiction. intros _. simpl. unfold sem_add_ptr_long, Cop.sem_add_ptr_long. simpl. do 2 f_equal.
  rewrite ptrofs_of_int64_int64_repr by reflexivity. rewrite ptrofs_mul_repr, Z.mul_1_l. reflexivity.
Qed.

Lemma repr_loword_add x y : Int.repr (Int64.Z_mod_modulus (x + Int64.unsigned (Int64.repr y))) = Int.repr (x + y).
Proof.
  change (Int.repr (Int64.Z_mod_modulus (x + Int64.unsigned (Int64.repr y)))) with (Int64.loword (Int64.repr (x + Int64.unsigned (Int64.repr y)))).
  replace (Int64.repr (x + Int64.unsigned (Int64.repr y))) with (Int64.repr (x + y)); [apply loword_repr|].
  apply Int64.eqm_samerepr. apply Int64.eqm_add; [apply Int64.eqm_refl|apply Int64.eqm_unsigned_repr].
Qed.

(** The area around the [a] contiguous octets at offset [s]. *)
Definition seg_rest (size p a : Z) (cv : list val) (area : val) : mpred :=
  data_at Ews (tarray tschar p) (sublist 0 p cv) area *
  data_at Ews (tarray tschar (size - (p + a))) (sublist (p + a) size cv) (offset_val (p + a) area).

Lemma ring_area size head cv l s a area : at_ring size head cv l -> 0 <= s -> 0 <= a -> s + a <= Zlength l ->
  rpos size head s + a <= size -> field_compatible (tarray tschar size) [] area ->
  data_at Ews (tarray tschar size) cv area =
  data_at Ews (tarray tschar a) (map Vbyte (sublist s (s + a) l)) (offset_val (rpos size head s) area) * seg_rest size (rpos size head s) a cv area.
Proof.
  intros R Hs Ha Hl Hp FC. pose proof R as (Hc & Hh & Hz & _). pose proof (rpos_range size head s Hh ltac:(lia)).
  rewrite <- (ring_seg size head cv l s a) by (auto; lia).
  etransitivity; [apply (arr_seg size (rpos size head s) a cv area); auto; lia|]. unfold seg_rest. apply pred_ext; cancel.
Qed.

Lemma body_parse_chunk_size : semax_body Vprog Gsize f_h1_parse_chunk_size h1_parse_chunk_size_spec.
Proof.
  start_function. unfold ring. Intros area head cv.
  forward_loop (EX area : val, EX head : Z, EX cv : list val, EX v1 : val, EX v2 : val, EX v3 : val,
    PROP () LOCAL (lvar _chunk tulong v_chunk; lvar _ridx tlong v_ridx; gvars gv; temp _buf b; temp _start (Vint (Int.repr s));
      temp _stop (Vint (Int.repr (Zlength l))); temp _res res)
    SEP (ringat b size area head cv l; classes Ers gv; trashb gv size; data_at shr tulong v1 res;
         data_at Tsh tlong v2 v_ridx; data_at Tsh tulong v3 v_chunk)).
  { Exists area head cv (default_val tulong) (default_val tlong) (default_val tulong). entailer!. }
  clear area head cv. Intros area head cv v1 v2 v3. unfold ringat. Intros. rename H0 into HR. pose proof HR as (Hc & Hh & Hl & Hn).
  assert_PROP (isptr area) as Pa by entailer!.
  assert_PROP (field_compatible (tarray tschar size) [] area) as FC by entailer!.
  pose proof (rpos_range size head s Hh ltac:(lia)) as Hp.
  pose proof (contig_range size head s (Zlength l) Hh ltac:(lia) ltac:(lia)) as (Ha0 & Ha1 & Ha2).
  forward. forward_call (b, size, area, Zlength l, head). forward_call (b, size, area, Zlength l, head, s).
  forward.
  { entailer!. rewrite ptr_same by auto. apply prop_right; exact I. }
  assert (Ed : force_val (sem_sub_pp tschar (offset_val size area) (offset_val (rpos size head s) area)) = Vlong (Int64.repr (size - rpos size head s)))
    by (apply ptr_diff64; auto; rep_lia).
  match goal with |- context [temp _wraps ?v] =>
    assert (Ew : v = Vint (if zlt (size - rpos size head s) (Zlength l - s) then Int.one else Int.zero)) end.
  { change (force_val (both_long (fun n1 n2 : int64 => Some (bool2val (Int64.lt n2 n1))) sem_cast_pointer sem_cast_pointer
      (Vlong (Int64.repr (Int.signed (Int.sub (Int.repr (Zlength l)) (Int.repr s)))))
      (force_val (sem_sub_pp tschar (offset_val size area) (offset_val (rpos size head s) area)))) =
      Vint (if zlt (size - rpos size head s) (Zlength l - s) then Int.one else Int.zero)).
    rewrite Ed, sub_repr, Int.signed_repr by rep_lia. simpl. unfold Int64.lt. rewrite !Int64.signed_repr by rep_lia. destruct (zlt _ _); reflexivity. }
  rewrite Ew. clear Ew. rewrite sub_repr, Int.signed_repr by rep_lia.
  forward_if (PROP () LOCAL (lvar _chunk tulong v_chunk; lvar _ridx tlong v_ridx; gvars gv; temp _buf b; temp _start (Vint (Int.repr s));
      temp _stop (Vint (Int.repr (Zlength l))); temp _res res; temp _avail (Vlong (Int64.repr (contig size head s (Zlength l))));
      temp _wraps (Vint (if zlt (size - rpos size head s) (Zlength l - s) then Int.one else Int.zero)))
    SEP (bufst b size area (Zlength l) head; data_at Ews (tarray tschar size) cv area; classes Ers gv; trashb gv size; data_at shr tulong v1 res;
         data_at Tsh tlong v2 v_ridx; data_at Tsh tulong v3 v_chunk)).
  { destruct (zlt (size - rpos size head s) (Zlength l - s)) as [Lw|Lw]; [|exfalso; match goal with X : _ <> Int.zero |- _ => apply X; reflexivity end].
    forward_call (b, size, area, Zlength l, head). forward_call (b, size, area, Zlength l, head, s). forward.
    { entailer!. rewrite ptr_same by auto. apply prop_right; exact I. }
    entailer!. unfold eval_binop, liftx, sem_binary_operation'. simpl. rewrite ptr_diff64 by (auto; rep_lia). unfold contig. rewrite Z.min_r by lia. reflexivity. }
  { destruct (zlt (size - rpos size head s) (Zlength l - s)) as [Lw|Lw]; [exfalso; match goal with X : Int.one = _ |- _ => discriminate X end|].
    forward. entailer!. unfold contig. rewrite Z.min_l by lia. reflexivity. }
  assert (Ca : size - rpos size head s >= Zlength l - s -> contig size head s (Zlength l) = Zlength l - s) by (unfold contig; lia).
  forget (contig size head s (Zlength l)) as a.
  forward_call (b, size, area, Zlength l, head, s). forward.
  assert (Ls : Zlength (sublist s (s + a) l) = a) by (rewrite Zlength_sublist; lia).
  rewrite (ring_area size head cv l s a area) by (auto; lia). Intros.
  rewrite add_ptr_long by auto.
  forward_call (Ews, offset_val (rpos size head s) area, sublist s (s + a) l, Ers, gv, Tsh, v_ridx, v_chunk).
  { entailer!. rewrite Ls. split; reflexivity. }
  { rewrite Ls. cancel. }
  Intros vret. destruct vret as ((r, vr), vc). cbn [fst snd] in *. rewrite Ls in *.
  assert (Back : data_at Ews (tarray tschar a) (map Vbyte (sublist s (s + a) l)) (offset_val (rpos size head s) area) *
    seg_rest size (rpos size head s) a cv area |-- data_at Ews (tarray tschar size) cv area)
    by (rewrite (ring_area size head cv l s a area) by (auto; lia); apply derives_refl).
  match goal with X : line_post _ _ _ _ _ |- _ => rename X into LP end.
  destruct (HapFV.HapChunk.size_line (tobs (sublist s (s + a) l))) as [m z| |] eqn:E; cbn [line_post] in LP.
  - destruct LP as (-> & -> & ->). forward_if; [|exfalso; lia].
    destruct (size_ret_part l s a (a - Zlength z) m z ltac:(lia) ltac:(lia) ltac:(lia) E eq_refl) as (Sr & Lz).
    forward. forward. forward. forward.
    Exists (a - Zlength z) m (Vlong (Int64.repr (Z.of_N m))). unfold ring. Exists area head cv. unfold ringat. entailer!.
    { f_equal. apply repr_loword_add. }
    apply Back.
  - destruct LP as (-> & d & Hd & ->). forward_if; [exfalso; lia|]. forward_if; [|exfalso; lia].
    forward. forward. forward.
    Exists (- d - (Zlength l - s - a)) 0%N (Vlong (Int64.repr 0)). unfold ring. Exists area head cv. unfold ringat. entailer!.
    { fold (W l s). split; [exact (size_bad_part l s a (- d - (Zlength l - s - a)) ltac:(lia) ltac:(lia) ltac:(lia) E ltac:(lia))|]. f_equal.
      change Int64.Z_mod_modulus with (fun z => Int64.unsigned (Int64.repr z)). cbv beta.
      match goal with |- Int.repr (Int64.unsigned (Int64.repr ?u)) = Int.repr ?v => change (Int64.loword (Int64.repr u) = Int.repr v);
        replace (Int64.repr u) with (Int64.repr v); [apply loword_repr|] end.
      apply Int64.eqm_samerepr. apply Int64.eqm_sub; [apply Int64.eqm_unsigned_repr|]. apply Int64.eqm_unsigned_repr_r.
      apply Int64.eqm_sub; apply Int64.eqm_unsigned_repr. }
    apply Back.
  - subst r. forward_if; [exfalso; lia|]. forward_if; [exfalso; lia|].
    forward_if.
    + destruct (zlt (size - rpos size head s) (Zlength l - s)) as [Lw|Lw]; [exfalso; match goal with X : Int.one = _ |- _ => discriminate X end|].
      specialize (Ca ltac:(lia)). subst a.
      forward. Exists 0 0%N v1. unfold ring. Exists area head cv. unfold ringat. entailer!.
      { unfold HapFV.HapChunk.SizeRet. replace (s + (Zlength l - s)) with (Zlength l) in E by lia. rewrite E. reflexivity. }
      apply Back.
    + unfold trashb at 1. Intros ta ts td th. forward.
      sep_apply Back.
      forward_call (b, size, area, head, cv, l, ta, 0).
      { unfold ringat. entailer!. }
      Intros cv'. Exists area 0 cv' v1 vr vc. unfold trashb. Exists ta ts td th. entailer!.
Qed.
