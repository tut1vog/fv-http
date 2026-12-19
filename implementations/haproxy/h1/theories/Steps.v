(** * Statement steps on the abstract state

    The state of a running function is described by hypotheses:
    [temps le L] for its temporaries, [minv m0 fpw R m] for its memory.
    Each lemma here takes one statement and gives the continuation a fresh
    [le] or [m] with its updated description, so that goals stay small. *)

From Stdlib Require Import List ZArith Lia Bool.
From compcert Require Import Coqlib Integers Values Memory AST Globalenvs Events Smallstep Maps Ctypes Cop Clight Separation.
From FvH1.Clight Require Import hap_h1.
From FvH1 Require Import Lib Exec Sep.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sep_scope.

Lemma cmv_bytes_undef n : repeat Undef n = cmv (repeat (Mint8unsigned, Vundef) n).
Proof. induction n as [|n IH]; [reflexivity|]. simpl. rewrite cmv_cons, <- IH. reflexivity. Qed.

(** ** Loads *)

Lemma minv_get m0 fpw L m i X : minv m0 fpw L m -> nth_error L i = Some X -> m |= X.
Proof. intros Hm Hn. eapply seps_nth; [exact (minv_seps _ _ _ _ Hm)|exact Hn]. Qed.

Lemma mb_loadv m p b o cs kk ch v pre post :
  m |= mb p b o (cmv cs) ->
  csplit cs kk (size_chunk_nat ch) = Some (pre, [(ch, v)], post) ->
  (align_chunk ch | o + Z.of_nat kk) ->
  Mem.loadv ch m (Vptr b (Ptrofs.repr (o + Z.of_nat kk))) = Some (Val.load_result ch v).
Proof.
  intros (Hlo & Hhi & Hr) Hs Hal.
  pose proof (csplit_ok _ _ _ _ _ _ Hs) as (E & Hk & Hmid).
  assert (length (cmv cs) = (length (cmv pre) + length (cmv [(ch, v)]) + length (cmv post))%nat)
    by (rewrite E, !cmv_app, !length_app; lia).
  assert (length (cmv [(ch, v)]) = size_chunk_nat ch) by (rewrite cmv_cons, length_app, encode_val_length; simpl; lia).
  assert (size_chunk_nat ch > 0)%nat by apply size_chunk_nat_pos.
  cbv beta iota delta [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia).
  destruct (zle _ _); [|assert (size_chunk ch = Z.of_nat (size_chunk_nat ch)) by (destruct ch; reflexivity); lia]. eapply rgp_load_at; [exact Hr|exact Hs|reflexivity|exact Hal].
Qed.

Lemma mb_loadv_byte m p b o Lb j x ch :
  m |= mb p b o Lb ->
  nth_error Lb (Z.to_nat j) = Some (Byte x) -> 0 <= j ->
  ch = Mint8signed \/ ch = Mint8unsigned ->
  Mem.loadv ch m (Vptr b (Ptrofs.repr (o + j))) = Some (decode_val ch [Byte x]).
Proof.
  intros (Hlo & Hhi & Hr) Hx Hj Hch.
  assert (Z.to_nat j < length Lb)%nat by (apply nth_error_Some; congruence).
  cbv beta iota delta [Mem.loadv]. rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia).
  destruct (zle _ _); [|destruct Hch as [-> | ->]; simpl in *; lia].
  eapply rgp_load_byte; eassumption.
Qed.

Lemma mb_loadbytes m p b o cs kk n pre mid post :
  m |= mb p b o (cmv cs) -> csplit cs kk n = Some (pre, mid, post) ->
  Mem.loadbytes m b (o + Z.of_nat kk) (Z.of_nat n) = Some (cmv mid).
Proof. intros (_ & _ & Hr) Hs. eapply rgp_loadbytes_at; [exact Hr|exact Hs|reflexivity]. Qed.

(** ** Statements *)

Section STEPS.
Variable P : state -> Prop.

Lemma r_set_g f id a k e le m L v v' :
  temps le L -> eval_expr ge e le m a v -> v = v' ->
  (forall le', temps le' ((id, v') :: rm id L) -> reaches (State f Sskip k e le' m) P) ->
  reaches (State f (Sset id a) k e le m) P.
Proof.
  intros HL He -> Hk. eapply r_set; [exact He|]. apply Hk. apply temps_set. exact HL.
Qed.

Lemma r_if_g f a s1 s2 k e le m v b b' :
  eval_expr ge e le m a v -> bool_val v (typeof a) m = Some b -> b = b' ->
  reaches (State f (if b' then s1 else s2) k e le m) P ->
  reaches (State f (Sifthenelse a s1 s2) k e le m) P.
Proof. intros H1 H2 ->. eapply r_if; eassumption. Qed.

Lemma r_store_g f a1 a2 k e le m m0 fpw R b ofs v2 v v' ch i p o cs kk pre mid post :
  eval_lvalue ge e le m a1 b ofs Full -> eval_expr ge e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v -> v = v' ->
  access_mode (typeof a1) = By_value ch ->
  minv m0 fpw R m -> nth_error R i = Some (mb p b o (cmv cs)) -> perm_order p Writable ->
  ofs = Ptrofs.repr (o + Z.of_nat kk) ->
  csplit cs kk (size_chunk_nat ch) = Some (pre, mid, post) ->
  (align_chunk ch | o + Z.of_nat kk) ->
  wr_ok m0 fpw b (o + Z.of_nat kk) (o + Z.of_nat kk + size_chunk ch) ->
  (forall m', minv m0 fpw (set_nth i (mb p b o (cmv (pre ++ (ch, v') :: post))) R) m' ->
              reaches (State f Sskip k e le m') P) ->
  reaches (State f (Sassign a1 a2) k e le m) P.
Proof.
  intros H1 H2 H3 <- H4 Hm Hn Hp -> Hs Hal Hw Hk.
  pose proof (seps_bounds _ _ _ _ _ _ _ (minv_seps _ _ _ _ Hm) Hn) as [Hlo Hhi].
  pose proof (csplit_ok _ _ _ _ _ _ Hs) as (E & Hkk & Hmid).
  assert (length (cmv cs) = (length (cmv pre) + length (cmv mid) + length (cmv post))%nat)
    by (rewrite E, !cmv_app, !length_app; lia).
  assert (size_chunk ch = Z.of_nat (size_chunk_nat ch)) by (destruct ch; reflexivity).
  assert (size_chunk_nat ch > 0)%nat by apply size_chunk_nat_pos.
  destruct (minv_store _ _ _ _ _ _ _ _ _ _ _ v _ _ _ _ Hm Hn Hp Hs eq_refl Hal Hw) as [m' [Hst Hm']].
  assert (Hu : Ptrofs.unsigned (Ptrofs.repr (o + Z.of_nat kk)) = o + Z.of_nat kk)
    by (rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia); reflexivity).
  eapply r_assign; [exact H1|exact H2|exact H3|exact H4| |rewrite Hu; exact Hst|apply Hk; exact Hm'].
  rewrite Hu. lia.
Qed.

(** A store of one byte into a region of raw bytes. *)
Lemma r_store_byte_g f a1 a2 k e le m m0 fpw R b ofs v2 v ch i p o Lb j :
  eval_lvalue ge e le m a1 b ofs Full -> eval_expr ge e le m a2 v2 ->
  sem_cast v2 (typeof a2) (typeof a1) m = Some v ->
  access_mode (typeof a1) = By_value ch -> (ch = Mint8signed \/ ch = Mint8unsigned) ->
  minv m0 fpw R m -> nth_error R i = Some (mb p b o Lb) -> perm_order p Writable ->
  ofs = Ptrofs.repr (o + j) -> 0 <= j < Z.of_nat (length Lb) ->
  wr_ok m0 fpw b (o + j) (o + j + 1) ->
  (forall m', minv m0 fpw (set_nth i (mb p b o (splice Lb (Z.to_nat j) (encode_val ch v))) R) m' ->
              reaches (State f Sskip k e le m') P) ->
  reaches (State f (Sassign a1 a2) k e le m) P.
Proof.
  intros H1 H2 H3 H4 Hch Hm Hn Hp -> Hj Hw Hk.
  pose proof (seps_bounds _ _ _ _ _ _ _ (minv_seps _ _ _ _ Hm) Hn) as [Hlo Hhi].
  assert (Hl1 : length (encode_val ch v) = 1%nat) by (rewrite encode_val_length; destruct Hch as [-> | ->]; reflexivity).
  destruct (minv_storebytes_raw _ _ _ _ _ _ _ _ _ (o + j) (encode_val ch v) Hm Hn Hp) as [m' [Hst Hm']];
    [lia|rewrite Hl1; lia|rewrite Hl1; exact Hw|].
  replace (o + j - o) with j in Hm' by lia.
  assert (Hsz : size_chunk ch = 1) by (destruct Hch as [-> | ->]; reflexivity).
  eapply r_assign; [exact H1|exact H2|exact H3|exact H4| | |apply Hk; exact Hm'].
  - rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia). lia.
  - rewrite Ptrofs.unsigned_repr by (unfold Ptrofs.max_unsigned; lia).
    apply Mem.storebytes_store; [exact Hst|]. destruct Hch as [-> | ->]; apply Z.divide_1_l.
Qed.

(** A structure copy between two regions of cells. *)
Lemma r_copy_g f a1 a2 k e le m m0 fpw R b ofs b' ofs' i p o cs kk pre mid post p' o' cs' kk' pre' mid' post' :
  eval_lvalue ge e le m a1 b ofs Full -> eval_expr ge e le m a2 (Vptr b' ofs') ->
  typeof a2 = typeof a1 -> access_mode (typeof a1) = By_copy ->
  minv m0 fpw R m -> nth_error R i = Some (mb p b o (cmv cs)) -> perm_order p Writable ->
  m |= mb p' b' o' (cmv cs') ->
  ofs' = Ptrofs.repr (o' + Z.of_nat kk') ->
  csplit cs' kk' (Z.to_nat (sizeof ge (typeof a1))) = Some (pre', mid', post') ->
  ofs = Ptrofs.repr (o + Z.of_nat kk) ->
  csplit cs kk (length (cmv mid')) = Some (pre, mid, post) ->
  0 < sizeof ge (typeof a1) ->
  (alignof_blockcopy ge (typeof a1) | o' + Z.of_nat kk') ->
  (alignof_blockcopy ge (typeof a1) | o + Z.of_nat kk) ->
  (b' <> b \/ o' + Z.of_nat kk' = o + Z.of_nat kk
          \/ o' + Z.of_nat kk' + sizeof ge (typeof a1) <= o + Z.of_nat kk
          \/ o + Z.of_nat kk + sizeof ge (typeof a1) <= o' + Z.of_nat kk') ->
  wr_ok m0 fpw b (o + Z.of_nat kk) (o + Z.of_nat kk + Z.of_nat (length (cmv mid'))) ->
  (forall m', minv m0 fpw (set_nth i (mb p b o (cmv (pre ++ mid' ++ post))) R) m' ->
              reaches (State f Sskip k e le m') P) ->
  reaches (State f (Sassign a1 a2) k e le m) P.
Proof.
  intros H1 H2 Ht Hacc Hm Hn Hp HX' -> Hs' -> Hs Hpos Ha1 Ha2 Hov Hw Hk.
  pose proof (seps_bounds _ _ _ _ _ _ _ (minv_seps _ _ _ _ Hm) Hn) as [Hlo Hhi].
  destruct HX' as (Hlo' & Hhi' & Hr').
  pose proof (csplit_ok _ _ _ _ _ _ Hs) as (E & Hkk & Hmid).
  pose proof (csplit_ok _ _ _ _ _ _ Hs') as (E' & Hkk' & Hmid').
  assert (length (cmv cs) = (length (cmv pre) + length (cmv mid) + length (cmv post))%nat)
    by (rewrite E, !cmv_app, !length_app; lia).
  assert (length (cmv cs') = (length (cmv pre') + length (cmv mid') + length (cmv post'))%nat)
    by (rewrite E', !cmv_app, !length_app; lia).
  assert (Hsz : 0 <= sizeof ge (typeof a1)) by (pose proof (sizeof_pos ge (typeof a1)); lia).
  destruct (minv_storebytes _ _ _ _ _ _ _ _ _ _ mid' _ _ _ _ Hm Hn Hp Hs eq_refl Hw) as [m' [Hst Hm']].
  assert (Z.of_nat (length (cmv mid')) = sizeof ge (typeof a1)) by lia.
  assert (Hu1 : Ptrofs.unsigned (Ptrofs.repr (o + Z.of_nat kk)) = o + Z.of_nat kk)
    by (apply Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; lia).
  assert (Hu2 : Ptrofs.unsigned (Ptrofs.repr (o' + Z.of_nat kk')) = o' + Z.of_nat kk')
    by (apply Ptrofs.unsigned_repr; unfold Ptrofs.max_unsigned; lia).
  eapply r_assign_copy; [exact H1|exact H2|exact Ht|exact Hacc| | | | | |apply Hk; exact Hm'];
  rewrite ?Hu1, ?Hu2.
  - exact Ha1.
  - exact Ha2.
  - exact Hov.
  - pose proof (rgp_loadbytes_at _ _ _ _ _ _ _ _ _ _ _ Hr' Hs' eq_refl) as HL.
    rewrite Z2Nat.id in HL by exact Hsz. exact HL.
  - replace (sizeof ge (typeof a1)) with (Z.of_nat (length (cmv mid'))) by lia. exact Hst.
Qed.

End STEPS.

(** ** Freeing the locals at a return *)

Fixpoint frees (m0 : mem) (fpw : block -> Z -> Prop) (R : list massert) (m : mem)
    (bl : list (block * Z * Z)) (Q : list massert -> mem -> Prop) : Prop :=
  match bl with
  | [] => Q R m
  | (b, lo, hi) :: bl' =>
      exists i Lb, nth_error R i = Some (mb Freeable b 0 Lb) /\ lo = 0 /\ hi = Z.of_nat (length Lb) /\
        ~ Mem.valid_block m0 b /\
        forall m', minv m0 fpw (rm_nth i R) m' -> frees m0 fpw (rm_nth i R) m' bl' Q
  end.

Lemma frees_ok m0 fpw bl : forall R m Q, minv m0 fpw R m -> frees m0 fpw R m bl Q ->
  exists R' m', Mem.free_list m bl = Some m' /\ minv m0 fpw R' m' /\ Q R' m'.
Proof.
  induction bl as [|[[b lo] hi] bl IH]; intros R m Q Hm Hf; simpl in Hf.
  - exists R, m. split; [reflexivity|split; assumption].
  - destruct Hf as (i & Lb & Hn & -> & -> & Hv & Hk).
    destruct (minv_free _ _ _ _ _ _ _ Hm Hn Hv) as [m1 [Hfr Hm1]].
    destruct (IH _ _ _ Hm1 (Hk _ Hm1)) as (R' & m' & H1 & H2 & H3).
    exists R', m'. split; [simpl; rewrite Hfr; exact H1|split; assumption].
Qed.

Section RET.
Variable P : state -> Prop.

Lemma r_return_g f a k e le m m0 fpw R v v' v'' :
  eval_expr ge e le m a v -> sem_cast v (typeof a) (fn_return f) m = Some v' -> v' = v'' ->
  minv m0 fpw R m ->
  frees m0 fpw R m (blocks_of_env ge e) (fun R' m' => minv m0 fpw R' m' -> P (Returnstate v'' (call_cont k) m')) ->
  reaches (State f (Sreturn (Some a)) k e le m) P.
Proof.
  intros H1 H2 <- Hm Hf. destruct (frees_ok _ _ _ _ _ _ Hm Hf) as (R' & m' & Hfl & Hm' & HQ).
  eapply r_return1; [exact H1|exact H2|exact Hfl|apply HQ; exact Hm'].
Qed.

Lemma r_return0_g f k e le m m0 fpw R :
  minv m0 fpw R m ->
  frees m0 fpw R m (blocks_of_env ge e) (fun R' m' => minv m0 fpw R' m' -> P (Returnstate Vundef (call_cont k) m')) ->
  reaches (State f (Sreturn None) k e le m) P.
Proof.
  intros Hm Hf. destruct (frees_ok _ _ _ _ _ _ Hm Hf) as (R' & m' & Hfl & Hm' & HQ).
  eapply r_return0; [exact Hfl|apply HQ; exact Hm'].
Qed.

Lemma r_skip_call_g f k e le m m0 fpw R :
  is_call_cont k -> minv m0 fpw R m ->
  frees m0 fpw R m (blocks_of_env ge e) (fun R' m' => minv m0 fpw R' m' -> P (Returnstate Vundef k m')) ->
  reaches (State f Sskip k e le m) P.
Proof.
  intros Hc Hm Hf. destruct (frees_ok _ _ _ _ _ _ Hm Hf) as (R' & m' & Hfl & Hm' & HQ).
  eapply r_skip_call; [exact Hc|exact Hfl|apply HQ; exact Hm'].
Qed.

End RET.

(** ** Calls, by the callee's specification *)

Definition opt_upd (optid : option ident) (v : val) (L : list (ident * val)) : list (ident * val) :=
  match optid with Some id => (id, v) :: rm id L | None => L end.

Lemma temps_opt le L optid v : temps le L -> temps (set_opttemp optid v le) (opt_upd optid v L).
Proof. destruct optid as [id|]; simpl; [apply temps_set|tauto]. Qed.

Lemma r_call_spec P f optid a al k e le m L vf vargs fd tyargs tyres cc (R : val -> mem -> Prop) :
  temps le L ->
  classify_fun (typeof a) = fun_case_f tyargs tyres cc ->
  eval_expr ge e le m a vf -> eval_exprlist ge e le m al tyargs vargs ->
  reaches (Callstate fd vargs (Kcall optid f e le k) m)
    (fun S => exists v m', S = Returnstate v (Kcall optid f e le k) m' /\ R v m') ->
  Genv.find_funct ge vf = Some fd -> type_of_fundef fd = Tfunction tyargs tyres cc ->
  (forall v m', R v m' -> forall le', temps le' (opt_upd optid v L) -> reaches (State f Sskip k e le' m') P) ->
  reaches (State f (Scall optid a al) k e le m) P.
Proof.
  intros HL H1 H2 H3 H4 H5 H6 Hk.
  eapply r_call; [exact H1|exact H2|exact H3|exact H5|exact H6|exact H4|].
  intros S (v & m' & -> & HR). apply r_returnstate. eapply Hk; [exact HR|]. apply temps_opt. exact HL.
Qed.
