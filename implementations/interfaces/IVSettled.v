(** * IV166-IV170: nginx's accepted requests do not depend on how the bytes came

    [IVBoth.Settled] for nginx: two accepted requests on inputs that are
    beginnings of one stream have the same observation and the same body,
    and leave the same octets of that stream.  The reads, the buffers
    moved or emptied and the calls that wait may differ between the two.

    - the header lines: [hrun] calls the header-line parser once per line
      on the whole stream; [hstar_hrun]: any run of the caller that
      reaches the end of the header section stored [hrun]'s lines and
      stopped at its position;
    - the body: [kdec] reads the chunked coding octet by octet;
      [kstar_kdec]: any run of the body filter took [kdec]'s data and
      stopped where it does; [body_fun]: so for the three kinds of body;
    - the request: [Reading W x r] says what the stream [W] gives, with no
      caller in it; [reading_fun]: at most one [x] and [r];
      [accepted_reading]: every accepted request is it, on any longer
      stream; [ngx_settled]: [Settled].

    The premise is [Calls], what the contracts of the called functions
    say, as for [IVNgxSemObs.obs_state]; the configuration needs none.
    Nothing is said of an input that is not accepted.

    No axiom. *)
From Stdlib Require Import String.
From Stdlib Require Import List ZArith Lia Bool.
From FvNgxBridge Require IVNgxReqState IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From NginxFV Require SpecRequestLine SpecProcessLine SpecHeader SpecHeadersIn SpecChunked SpecTarget SpecKeepalive SpecLineCaller SpecHeaderCaller SpecBodyCaller.
From IVClients Require Import IVBoth IVConsume.
Import ListNotations.
Local Open Scope Z_scope.

Module K := NginxFV.SpecChunked.
Module S := NginxFV.SpecHeadersIn.
Module ST := NginxFV.SpecTarget.
Module PL := NginxFV.SpecProcessLine.
Local Abbreviation blen := PL.blen.
Local Abbreviation from p l := (skipn (Z.to_nat p) l).

(** ** The header lines *)

Lemma step_shift s s' a k c m :
  HD.step false false s (k - a) c (HSC.shiftm a m) =
  match HD.step false false s' k c m with
  | HD.RCont m => HD.RCont (HSC.shiftm a m) | HD.RDone m => HD.RDone (HSC.shiftm a m)
  | HD.RHDone m => HD.RHDone (HSC.shiftm a m) | HD.RInval m => HD.RInval (HSC.shiftm a m)
  end.
Proof.
  unfold HD.step. rewrite !andb_false_r. cbn [andb].
  destruct m as [q h i l iv x1 x2 x3 x4]. cbn [HD.st HSC.shiftm].
  destruct q; repeat match goal with |- context [if ?e then _ else _] => destruct e end; reflexivity.
Qed.

(** What the caller does with an answer: [go] at the next line. *)
Definition answer (W : list Z) (fs : list S.line) (o : HD.out) (go : Z -> list S.line -> option (list S.line * Z)) : option (list S.line * Z) :=
  match o with
  | HD.ODone k m => go (k + 1) (fs ++ HSC.field W m)
  | HD.OHDone k _ => Some (fs, k + 1)
  | HD.OAgain _ | HD.OInval _ => None
  end.

(** The lines from [p] on, one call for each, on the whole stream. *)
Fixpoint hrun (n : nat) (W : list Z) (p : Z) (fs : list S.line) : option (list S.line * Z) :=
  match n with O => None | Datatypes.S n => answer W fs (HD.run false false W p (from p W) HD.fresh) (hrun n W) end.

Lemma hrun_more n W : forall p fs x g, hrun n W p fs = Some x -> hrun (n + g) W p fs = Some x.
Proof.
  induction n as [|n IH]; intros p fs x g E; [discriminate E|]. cbn [hrun Nat.add] in *. destruct (HD.run _ _ _ _ _ _); cbn [answer] in *; try exact E. exact (IH _ _ _ g E).
Qed.

Lemma hrun_det n1 n2 W p fs x1 x2 : hrun n1 W p fs = Some x1 -> hrun n2 W p fs = Some x2 -> x1 = x2.
Proof. intros E1 E2. apply (hrun_more _ _ _ _ _ n2) in E1. apply (hrun_more _ _ _ _ _ n1) in E2. rewrite Nat.add_comm in E2. congruence. Qed.

Lemma answer_obs W fs o o' go : HSC.oobs o = HSC.oobs o' -> answer W fs o go = answer W fs o' go.
Proof.
  intros E. destruct o as [m|k m|k m|m], o' as [m'|k' m'|k' m'|m']; try discriminate E; try reflexivity.
  - cbn [HSC.oobs] in E. assert (Em : HSC.obsD m = HSC.obsD m') by congruence. assert (k = k') as -> by congruence. cbn [answer]. rewrite (HSC.field_obsD W m m' Em). reflexivity.
  - cbn [HSC.oobs] in E. assert (k = k') as -> by congruence. reflexivity.
Qed.

(** A call on the buffer, which holds [l] and [u] from [b->pos] on where
    the stream has [l ++ t]. *)
Lemma run_buf W b a t : forall l k m,
  match HD.run false false b k l m with
  | HD.OAgain m1 => HD.run false false W (k + a) (l ++ t) (HSC.shiftm (- a) m) = HD.run false false W (k + a + Z.of_nat (length l)) t (HSC.shiftm (- a) m1)
  | HD.ODone k1 m1 => HD.run false false W (k + a) (l ++ t) (HSC.shiftm (- a) m) = HD.ODone (k1 + a) (HSC.shiftm (- a) m1)
  | HD.OHDone k1 m1 => HD.run false false W (k + a) (l ++ t) (HSC.shiftm (- a) m) = HD.OHDone (k1 + a) (HSC.shiftm (- a) m1)
  | HD.OInval m1 => HD.run false false W (k + a) (l ++ t) (HSC.shiftm (- a) m) = HD.OInval (HSC.shiftm (- a) m1)
  end.
Proof.
  induction l as [|c l IH]; intros k m; cbn [HD.run app].
  - cbn [length]. f_equal. lia.
  - pose proof (step_shift W b (- a) k c m) as E. replace (k - - a) with (k + a) in E by lia. rewrite E.
    destruct (HD.step false false b k c m) as [m'|m'|m'|m']; try reflexivity.
    specialize (IH (k + 1) m'). replace (k + 1 + a) with (k + a + 1) in IH by lia.
    destruct (HD.run false false b (k + 1) l m'); try exact IH. rewrite IH. f_equal. cbn [length]. lia.
Qed.

Lemma field_buf W b a t lo k m : 0 <= a -> from a W = b ++ t -> 0 <= lo -> k < blen b -> HSC.FieldsIn lo k m -> HSC.field W (HSC.shiftm (- a) m) = HSC.field b m.
Proof.
  intros A E L Kb (x & e & v & u & z & H1 & H2 & H3 & H4 & H5 & R1 & R2 & R3 & R4).
  unfold HSC.field, HSC.shiftm, HSC.oshift. cbn [HD.hns HD.hne HD.hvs HD.hve HD.inv]. rewrite H1, H2, H3, H4, H5. cbn [option_map].
  assert (G : forall i j, lo <= i <= k -> lo <= j <= k -> HD.slice W (i - - a) (j - - a - (i - - a)) = HD.slice b i (j - i)).
  { intros i j Hi Hj. unfold HD.slice. replace (j - - a - (i - - a)) with (j - i) by lia. replace (i - - a) with (a + i) by lia.
    rewrite <- (NR.skipn_plus a i) by lia. rewrite E, NR.skipn_app_z by lia. rewrite firstn_app, length_skipn. unfold PL.blen in Kb.
    replace (Z.to_nat (j - i) - (length b - Z.to_nat i))%nat with O by lia. cbn [firstn]. apply app_nil_r. }
  rewrite (G x e), (G v u) by lia. reflexivity.
Qed.

Section HEAD.
  (** The stream, and where the header reader's first buffer starts. *)
  Variables (W : list Z) (D o : Z).
  Hypothesis D0 : 0 <= D.

  Definition Stands (c : HSC.hcfg) : Prop := let a := D + HSC.h_d c in forall g,
    hrun (HSC.h_n c + Datatypes.S g) W o [] =
    answer W (HSC.h_fs c) (HD.run false false W (HSC.h_pos c + a) (from (HSC.h_pos c + a) W) (HSC.shiftm (- a) (HSC.h_m c))) (hrun g W).

  Lemma stream_buf c t : 0 <= HSC.h_d c <= blen (HSC.h_w c) -> from D W = HSC.h_w c ++ t -> from (D + HSC.h_d c) W = HSC.hbuf c ++ t.
  Proof. intros H E. rewrite <- NR.skipn_plus, E, NR.skipn_app_z by lia. reflexivity. Qed.

  Lemma pos_buf c t : NR.HI c -> from D W = HSC.h_w c ++ t -> from (HSC.h_pos c + (D + HSC.h_d c)) W = from (HSC.h_pos c) (HSC.hbuf c) ++ t.
  Proof.
    intros (H & P0 & Pb & _) E. rewrite (Z.add_comm (HSC.h_pos c)), <- NR.skipn_plus by lia. rewrite (stream_buf c t H E), NR.skipn_app_z by lia. reflexivity.
  Qed.

  Lemma stands_step c c' t : NR.HI c -> from D W = HSC.h_w c' ++ t -> HSC.HStep c c' -> Stands c -> Stands c'.
  Proof.
    intros I E X H. pose proof I as (Dd & P0 & Pb & _). destruct X as [c more|c m1 A|c Pf Q|c a Pf Q Ha|c k m1 A F]; unfold Stands in *; cbv zeta in *; cbn [HSC.h_w HSC.h_d HSC.h_pos HSC.h_m HSC.h_n HSC.h_fs] in *.
    - exact H.
    - intros g. rewrite H. pose proof (pos_buf c t I E) as Ep. pose proof (run_buf W (HSC.hbuf c) (D + HSC.h_d c) t (from (HSC.h_pos c) (HSC.hbuf c)) (HSC.h_pos c) (HSC.h_m c)) as R.
      unfold HD.parse in A. rewrite A in R. rewrite Ep, R. rewrite length_skipn. change (HSC.blen (HSC.hbuf c)) with (blen (HSC.hbuf c)).
      replace (HSC.h_pos c + (D + HSC.h_d c) + Z.of_nat (length (HSC.hbuf c) - Z.to_nat (HSC.h_pos c))) with (blen (HSC.hbuf c) + (D + HSC.h_d c)) by (unfold PL.blen in *; lia).
      do 2 f_equal. rewrite Z.add_comm, <- NR.skipn_plus by (try apply NR.blen_pos; lia). rewrite (stream_buf c t Dd E), NR.skipn_app_z by (split; [apply NR.blen_pos|lia]).
      rewrite NR.skipn_all_z by lia. reflexivity.
    - intros g. rewrite H. replace (0 + (D + (HSC.h_d c + HSC.h_pos c))) with (HSC.h_pos c + (D + HSC.h_d c)) by lia.
      apply answer_obs. apply HSC.run_obs. rewrite !HSC.obs_shift, (HSC.obs_start _ Q). reflexivity.
    - intros g. rewrite H. replace (HSC.h_pos c - a + (D + (HSC.h_d c + a))) with (HSC.h_pos c + (D + HSC.h_d c)) by lia. do 2 f_equal.
      destruct (HSC.h_m c) as [q h i l iv x1 x2 x3 x4]. unfold HSC.shiftm. cbn [HD.st HD.hsh HD.idx HD.lc HD.inv HD.hns HD.hne HD.hvs HD.hve].
      f_equal; match goal with |- HSC.oshift _ ?x = _ => destruct x end; cbn [HSC.oshift option_map]; try reflexivity; f_equal; lia.
    - intros g. replace (Datatypes.S (HSC.h_n c) + Datatypes.S g)%nat with (HSC.h_n c + Datatypes.S (Datatypes.S g))%nat by lia. rewrite H.
      pose proof (pos_buf c t I E) as Ep. pose proof (run_buf W (HSC.hbuf c) (D + HSC.h_d c) t (from (HSC.h_pos c) (HSC.hbuf c)) (HSC.h_pos c) (HSC.h_m c)) as R.
      pose proof (NR.head_call_run c I) as T. unfold NC.head_call in T. rewrite A in T. unfold HD.parse in A. rewrite A in R. rewrite Ep, R. cbn [answer hrun].
      destruct T as (T1 & T2). rewrite (field_buf W (HSC.hbuf c) (D + HSC.h_d c) t (HSC.h_p0 c) k m1); [|lia|exact (stream_buf c t Dd E)|lia|lia|exact T2].
      replace (k + (D + HSC.h_d c) + 1) with (k + 1 + (D + HSC.h_d c)) by lia. reflexivity.
  Qed.

  Lemma stands_star c c' t : HSC.HStar c c' -> NR.HI c -> from D W = HSC.h_w c' ++ t -> Stands c -> Stands c'.
  Proof.
    induction 1 as [c|c c1 c2 X Y IH]; intros I E H; [exact H|]. destruct (NR.hi_step c c1 I X) as (I1 & _).
    destruct (NR.from_star 0 _ _ Y ltac:(destruct I1; lia) I1) as (_ & _ & _ & m & Em).
    apply IH; [exact I1|exact E|]. apply (stands_step c c1 (m ++ t) I); [rewrite E, Em, <- app_assoc; reflexivity|exact X|exact H].
  Qed.
End HEAD.

(** However the lines were read, they are the stream's, and the header
    section ends where it does in the stream. *)
Theorem hstar_hrun W D b k c t kh m : 0 <= D -> NR.HI (HSC.HC b 0 k k HD.fresh 0 []) -> HSC.HStar (HSC.HC b 0 k k HD.fresh 0 []) c ->
  from D W = HSC.h_w c ++ t -> NC.head_call c = HD.OHDone kh m -> hrun (Datatypes.S (HSC.h_n c)) W (D + k) [] = Some (HSC.h_fs c, D + HSC.h_d c + (kh + 1)).
Proof.
  intros D0 I St E Hc.
  assert (H : Stands W D (D + k) c).
  { apply (stands_star W D (D + k) D0 _ c t St I E). intros g. cbn [HSC.h_n HSC.h_d HSC.h_pos HSC.h_m HSC.h_fs Nat.add hrun].
    replace (k + (D + 0)) with (D + k) by lia. reflexivity. }
  specialize (H O). rewrite Nat.add_comm in H. cbn [Nat.add] in H. rewrite H. clear H.
  pose proof (hi_star _ _ St I) as I1. pose proof (pos_buf W D D0 c t I1 E) as Ep.
  pose proof (run_buf W (HSC.hbuf c) (D + HSC.h_d c) t (from (HSC.h_pos c) (HSC.hbuf c)) (HSC.h_pos c) (HSC.h_m c)) as R.
  unfold NC.head_call, HD.parse in Hc. rewrite Hc in R. rewrite Ep, R. cbn [answer]. do 2 f_equal. lia.
Qed.

(** ** The body *)

(** The chunked coding, octet by octet, from the filter's state: the data
    and what follows. *)
Fixpoint kdec (l : list Z) (q : K.cst) (sz : Z) : option (list Z * list Z) :=
  match l with
  | [] => None
  | b :: l' =>
      match K.adjust q sz with
      | K.CData => option_map (fun x => (b :: fst x, snd x)) (kdec l' K.CData (sz - 1))
      | q' => match K.step false q' sz b with
              | K.RCont q1 sz1 => kdec l' q1 sz1
              | K.RDone => Some ([], l')
              | K.RData | K.RInval => None
              end
      end
  end.

Lemma kdec_adjust l q sz : kdec l (K.adjust q sz) sz = kdec l q sz.
Proof. destruct l as [|b l]; [reflexivity|]. cbn [kdec]. destruct q; try reflexivity. cbn [K.adjust]. destruct (sz =? 0) eqn:E; cbn [K.adjust]; rewrite ?E; reflexivity. Qed.

(** One call of the parser. *)
Lemma run_kdec t : forall l k q sz,
  match K.run false k l q sz with
  | K.OEnd _ k1 q1 sz1 => kdec (l ++ t) q sz = kdec (from (k1 - k) l ++ t) q1 sz1
  | K.ODone k1 _ => kdec (l ++ t) q sz = Some ([], from (k1 + 1 - k) l ++ t)
  | K.OInval _ => True
  end.
Proof.
  induction l as [|b l IH]; intros k q sz; cbn [K.run].
  - rewrite Z.sub_diag. reflexivity.
  - destruct (K.step false q sz b) as [q1 sz1| | |] eqn:E.
    + assert (H : kdec ((b :: l) ++ t) q sz = kdec (l ++ t) q1 sz1).
      { cbn [app kdec]. destruct q; try discriminate E; cbn [K.adjust]; rewrite E; reflexivity. }
      rewrite H. specialize (IH (k + 1) q1 sz1). destruct (K.run false (k + 1) l q1 sz1) as [rc k2 q2 sz2|k2 sz2|sz2] eqn:R; [| |exact I].
      * pose proof (NR.chunk_pos _ _ _ _ _ _ _ _ _ R). rewrite IH. replace (Z.to_nat (k2 - k)) with (Datatypes.S (Z.to_nat (k2 - (k + 1)))) by lia. reflexivity.
      * pose proof (NR.chunk_done_pos _ _ _ _ _ _ _ R). rewrite IH. replace (Z.to_nat (k2 + 1 - k)) with (Datatypes.S (Z.to_nat (k2 + 1 - (k + 1)))) by lia. reflexivity.
    + rewrite Z.sub_diag. reflexivity.
    + replace (Z.to_nat (k + 1 - k)) with 1%nat by lia. cbn [app kdec skipn]. destruct q; try discriminate E; cbn [K.adjust]; rewrite E; reflexivity.
    + exact I.
Qed.

Definition after (out : list Z) (x : option (list Z * list Z)) : option (list Z * list Z) := option_map (fun x => (out ++ fst x, snd x)) x.

Lemma after_app a b x : after a (after b x) = after (a ++ b) x.
Proof. destruct x as [[u v]|]; cbn; [rewrite app_assoc|]; reflexivity. Qed.

Lemma kdec_take : forall u l sz, blen u <= sz -> kdec (u ++ l) K.CData sz = after u (kdec l K.CData (sz - blen u)).
Proof.
  induction u as [|b u IH]; intros l sz H.
  - cbn [app]. replace (sz - blen []) with sz by (unfold PL.blen; cbn; lia). destruct (kdec l K.CData sz) as [[? ?]|]; reflexivity.
  - assert (Eb : blen (b :: u) = blen u + 1) by (unfold PL.blen; cbn [length]; lia). pose proof (NR.blen_pos u).
    cbn [app kdec K.adjust]. rewrite (proj2 (Z.eqb_neq sz 0)) by lia. rewrite IH by lia. rewrite Eb. replace (sz - (blen u + 1)) with (sz - 1 - blen u) by lia.
    destruct (kdec l K.CData (sz - 1 - blen u)) as [[? ?]|]; reflexivity.
Qed.

Definition kleft (c : BSC.kcfg) : list Z := from (BSC.k_p c) (BSC.kbuf c).

Lemma kstep_kdec c c' t : NR.KI c -> BSC.KStep c c' -> exists u, BSC.k_w c' = BSC.k_w c ++ u /\
  after (BSC.k_out c) (kdec (kleft c ++ u ++ t) (BSC.k_q c) (BSC.k_sz c)) = after (BSC.k_out c') (kdec (kleft c' ++ t) (BSC.k_q c') (BSC.k_sz c')).
Proof.
  intros (D & P) X. unfold kleft.
  assert (Call : forall rc k q1 sz1, BSC.kcall c = K.OEnd rc k q1 sz1 -> kdec (from (BSC.k_p c) (BSC.kbuf c) ++ t) (BSC.k_q c) (BSC.k_sz c) = kdec (from k (BSC.kbuf c) ++ t) q1 sz1).
  { intros rc k q1 sz1 A. unfold BSC.kcall in A. pose proof (run_kdec t (from (BSC.k_p c) (BSC.kbuf c)) (BSC.k_p c) (K.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c)) as R.
    rewrite A in R. rewrite kdec_adjust in R. rewrite R. pose proof (NR.chunk_pos _ _ _ _ _ _ _ _ _ A). rewrite NR.skipn_plus by lia. do 3 f_equal. lia. }
  destruct X as [c more _|c k q1 sz1 A|c k q1 sz1 A|c n Q R T|c Pf]; cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out].
  - exists more. split; [reflexivity|]. unfold BSC.kbuf in *. cbn [BSC.k_w BSC.k_d]. rewrite NR.skipn_app_z by exact D. rewrite NR.skipn_app_z by exact P. rewrite <- app_assoc. reflexivity.
  - exists []. split; [symmetry; apply app_nil_r|]. cbn [app]. rewrite (Call _ _ _ _ A). reflexivity.
  - exists []. split; [symmetry; apply app_nil_r|]. cbn [app]. rewrite (Call _ _ _ _ A). reflexivity.
  - exists []. split; [symmetry; apply app_nil_r|]. cbn [app]. rewrite Q. change (BSC.blen (BSC.kbuf c)) with (blen (BSC.kbuf c)) in T. change BSC.seg with PL.seg.
    rewrite (PL.skipn_seg (BSC.kbuf c) (BSC.k_p c) (BSC.k_p c + n)) by lia. rewrite <- app_assoc.
    assert (Ls : blen (PL.seg (BSC.kbuf c) (BSC.k_p c) (BSC.k_p c + n)) = n) by (unfold PL.blen; rewrite PL.length_seg by lia; lia).
    rewrite kdec_take by lia. rewrite Ls, after_app. reflexivity.
  - exists []. split; [symmetry; apply app_nil_r|]. cbn [app Z.to_nat skipn]. rewrite Pf. unfold BSC.kbuf. cbn [BSC.k_w BSC.k_d]. change BSC.blen with PL.blen. fold (BSC.kbuf c).
    rewrite NR.skipn_all_z by lia. rewrite <- NR.skipn_plus by (try apply NR.blen_pos; lia). fold (BSC.kbuf c). rewrite NR.skipn_all_z by lia. reflexivity.
Qed.

Theorem kstar_kdec c c' t : NR.KI c -> BSC.KStar c c' -> exists u, BSC.k_w c' = BSC.k_w c ++ u /\
  after (BSC.k_out c) (kdec (kleft c ++ u ++ t) (BSC.k_q c) (BSC.k_sz c)) = after (BSC.k_out c') (kdec (kleft c' ++ t) (BSC.k_q c') (BSC.k_sz c')).
Proof.
  intros I X. revert I. induction X as [c|c c1 c2 Y _ IH]; intros I; [exists []; split; [symmetry; apply app_nil_r|reflexivity]|].
  destruct (NR.fromK_step 0 c c1 ltac:(destruct I; lia) I Y) as (_ & _ & I1 & _). destruct (IH I1) as (u2 & E2 & H2).
  destruct (kstep_kdec c c1 (u2 ++ t) I Y) as (u1 & E1 & H1). exists (u1 ++ u2). split; [rewrite E2, E1, app_assoc; reflexivity|]. rewrite <- app_assoc, H1. exact H2.
Qed.

(** The body, from the octet after the empty line on. *)
Definition body_of (cl ch : Z) (l : list Z) : option (list Z * list Z) :=
  if ch =? 1 then kdec l K.CStart 0 else if cl <? 0 then Some ([], l) else Some (firstn (Z.to_nat cl) l, from cl l).

Theorem body_fun cl ch w p r out e t : 0 <= p <= blen w -> N.BodyRun cl ch w p r out e ->
  body_of cl ch (from p (r ++ t)) = Some (out, from e (r ++ t)).
Proof.
  intros P B. unfold body_of. destruct B as [H1 H2|c H1 H2 St Z0|c kb sz1 H1 _ St A].
  - rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.ltb_lt _ _) H2). reflexivity.
  - rewrite (proj2 (Z.eqb_neq _ _) H1), (proj2 (Z.ltb_ge _ _) H2).
    assert (G : NR.LenAt w p cl c).
    { assert (I0 : NR.LenAt w p cl (BSC.LC w 0 p cl [])).
      { split; [split; cbn [BSC.l_d BSC.l_w BSC.l_p BSC.lbuf]; [pose proof (NR.blen_pos w); lia|exact P]|]. cbn [BSC.l_w BSC.l_d BSC.l_p BSC.l_rest BSC.l_out]. split; [lia|]. split; [lia|]. split; [lia|].
        unfold PL.seg. rewrite Z.add_0_l, Z.sub_diag. reflexivity. }
      assert (G : forall c0 c1, BSC.LStarB c0 c1 -> NR.LenAt w p cl c0 -> NR.LenAt w p cl c1); [|exact (G _ _ St I0)].
      clear - P. induction 1 as [c|c c1 c2 X _ IH]; intros I0; [exact I0|]. apply IH. exact (NR.len_step w p cl c c1 ltac:(lia) I0 X). }
    destruct G as ((D & Pp) & A1 & A2 & A3 & A4). rewrite Z0 in A3.
    assert (Lb : blen (BSC.lbuf c) = blen (BSC.l_w c) - BSC.l_d c) by (apply NR.blen_skip; exact D).
    rewrite NR.skipn_plus by lia. replace (p + cl) with (BSC.l_d c + BSC.l_p c) by lia. do 2 f_equal. rewrite A4. unfold PL.seg.
    replace (BSC.l_d c + BSC.l_p c - p) with cl by lia. rewrite NR.skipn_app_z by lia. rewrite firstn_app, length_skipn. unfold PL.blen in *.
    replace (Z.to_nat cl - (length (BSC.l_w c) - Z.to_nat p))%nat with O by lia. cbn [firstn]. apply app_nil_r.
  - rewrite H1, Z.eqb_refl. assert (I0 : NR.KI (BSC.KC w 0 p K.CStart 0 [])) by (split; cbn; [pose proof (NR.blen_pos w); lia|exact P]).
    destruct (kstar_kdec _ _ t I0 St) as (u & Eu & H). destruct (NR.bodyK_star 0 _ _ St ltac:(cbn; lia) I0) as (_ & _ & (D & Pp) & _).
    unfold kleft at 1 in H. cbn [BSC.k_w BSC.k_d BSC.k_p BSC.k_q BSC.k_sz BSC.k_out BSC.kbuf] in H, Eu. unfold BSC.kbuf in H at 1. cbn [BSC.k_w BSC.k_d Z.to_nat skipn] in H.
    unfold BSC.kcall in A. pose proof (run_kdec t (from (BSC.k_p c) (BSC.kbuf c)) (BSC.k_p c) (K.adjust (BSC.k_q c) (BSC.k_sz c)) (BSC.k_sz c)) as R. rewrite A, kdec_adjust in R.
    unfold kleft in H. rewrite R in H. cbn [after option_map fst snd] in H. rewrite app_nil_r in H.
    pose proof (NR.chunk_done_pos _ _ _ _ _ _ _ A) as Kb. rewrite length_skipn in Kb.
    assert (Lb : blen (BSC.kbuf c) = blen (BSC.k_w c) - BSC.k_d c) by (apply NR.blen_skip; exact D).
    rewrite Eu at 1. rewrite <- app_assoc, NR.skipn_app_z by exact P. destruct (kdec _ K.CStart 0) as [[a b]|]; cbn in H; [|discriminate H]. injection H as -> ->. do 2 f_equal.
    rewrite NR.skipn_plus by lia. rewrite NR.skipn_app_z by (unfold PL.blen in *; lia). f_equal. unfold BSC.kbuf. rewrite NR.skipn_plus by lia. do 2 f_equal. lia.
Qed.

Lemma skip_first d (l r : list Z) : 0 <= d <= blen l -> from d (firstn (Z.to_nat d) l ++ r) = r.
Proof.
  intros H. unfold PL.blen in H. assert (E : length (firstn (Z.to_nat d) l) = Z.to_nat d) by (rewrite length_firstn; lia).
  rewrite <- E at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

(** The body ends inside what was read. *)
Lemma body_end cl ch w p r out e : 0 <= p <= blen w -> N.BodyRun cl ch w p r out e -> 0 <= e <= blen r.
Proof.
  intros P B. destruct B as [H1 H2|c H1 H2 St Z0|c kb sz1 H1 _ St A]; [exact P| |].
  - destruct (NR.bodyL_star 0 _ _ St ltac:(cbn; lia)) as (_ & _ & (D & Pp) & _); [split; cbn; [pose proof (NR.blen_pos w); lia|exact P]|].
    assert (Lb : blen (BSC.lbuf c) = blen (BSC.l_w c) - BSC.l_d c) by (apply NR.blen_skip; exact D). lia.
  - destruct (NR.bodyK_star 0 _ _ St ltac:(cbn; lia)) as (_ & _ & (D & Pp) & _); [split; cbn; [pose proof (NR.blen_pos w); lia|exact P]|].
    unfold BSC.kcall in A. pose proof (NR.chunk_done_pos _ _ _ _ _ _ _ A) as Kb. rewrite length_skipn in Kb.
    assert (Lb : blen (BSC.kbuf c) = blen (BSC.k_w c) - BSC.k_d c) by (apply NR.blen_skip; exact D). unfold PL.blen in *. lia.
Qed.

(** ** The request *)

Section REQUEST.
Variable on : S.guard -> bool.

(** What a request shows, from the stream and its header lines. *)
Definition shows (W : list Z) (ver : Z) (ls : list S.line) (h : S.hst) : N.obs :=
  let m := RL.r_st (RL.parse W 0 RL.fresh) in
  let cl := Q.first h "content_length"%string in let te := Q.first h "transfer_encoding"%string in
  let cln := match cl with Some v => N.num v | None => -1 end in let chn := match te with Some _ => 1 | None => 0 end in
  N.mkObs (N.lobs_of W m ver (ST.target_history W)) ls (Q.first h "host"%string) cl te (S.ctype h) cln chn (N.bdec_of cln chn)
    (NginxFV.SpecKeepalive.handler_keepalive (NginxFV.SpecKeepalive.mkKaIn (RL.s_method m) (S.ctype h) ver 0) =? 0).

(** The stream [W] is a request that shows [fst x], with the body [snd x],
    and then [r].  No caller, no read, no buffer. *)
Definition Reading (W : list Z) (x : N.obs * list Z) (r : list Z) : Prop :=
  let l := RL.parse W 0 RL.fresh in exists ver k n p ls h,
    RL.r_version l = Some ver /\ RL.r_pos l = Some k /\ hrun n W k [] = Some (ls, p) /\
    IVNgxSemRun.lines_fun on ls S.hst0 = Some h /\ fst x = shows W ver ls h /\
    body_of (N.ob_cl_n (fst x)) (N.ob_chunked (fst x)) (from p W) = Some (snd x, r).

Theorem reading_fun W x r x' r' : Reading W x r -> Reading W x' r' -> x = x' /\ r = r'.
Proof.
  intros (ver & k & n & p & ls & h & A1 & A2 & A3 & A4 & A5 & A6) (ver' & k' & n' & p' & ls' & h' & B1 & B2 & B3 & B4 & B5 & B6).
  assert (ver' = ver) as -> by congruence. assert (k' = k) as -> by congruence. pose proof (hrun_det _ _ _ _ _ _ _ A3 B3) as E. injection E as <- <-.
  assert (h' = h) as -> by congruence. rewrite <- A5 in B5. rewrite B5 in B6. rewrite A6 in B6. injection B6 as Eb ->.
  split; [|reflexivity]. destruct x, x'. cbn [fst snd] in *. congruence.
Qed.

Variables (C : Q.conf) (Srv : Q.srvR) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR).
Variables (PCall : NginxFV.SpecPrhHeader.prh_in -> NginxFV.SpecPrhHeader.prh_out -> Prop) (TgtR : list Z -> list Z -> Prop) (KR : NginxFV.SpecKeepalive.ka_in -> Z -> Prop).
Hypothesis CS : IVNgxSemCall.Calls on V Call Disp PCall TgtR KR.

(** An accepted request is made of octets. *)
Lemma accepted_octets w x rest : ngx_accepts C Srv V Call Disp PCall TgtR KR w x rest -> Forall ST.isb w.
Proof.
  destruct x as [r body]. intros H. unfold ngx_accepts in H. cbn [fst snd] in H. remember (N.RsAcc r body rest) as y eqn:E.
  destruct H as [| w1 c1 z j _ _ _ _ [-> |(t & ->)]| | | |w1 c1 k1 c2 kh m r3 out e3 z q t o c L Rc Ps St Hc W J Bd]; try discriminate E.
  destruct (N.obs_state on C Srv V Call Disp PCall TgtR KR CS _ _ _ _ _ _ J) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (f & T & _) & _). exact T.
Qed.

(** Every accepted request is the reading of its input, and of any longer
    one. *)
Theorem accepted_reading w x rest y : ngx_accepts C Srv V Call Disp PCall TgtR KR w x rest -> Forall ST.isb (w ++ y) -> Reading (w ++ y) x (rest ++ y).
Proof.
  destruct x as [r body]. intros H By. unfold ngx_accepts in H. cbn [fst snd] in H. remember (N.RsAcc r body rest) as u eqn:E.
  destruct H as [| w1 c1 z j _ _ _ _ [-> |(t & ->)]| | | |w1 c1 k1 c2 kh m r3 out e3 z q t o c L Rc Ps St Hc W J Bd]; try discriminate E.
  cbn [N.view] in E. injection E as Er <- <-.
  destruct (N.obs_state on C Srv V Call Disp PCall TgtR KR CS _ _ _ _ _ _ J) as (ver & h & Rw & Vw & _ & _ & Lf & Eh & Ol & T & Of & Oh & Oc & Ot & Oy & On & Ok & Os). rewrite Er in *.
  pose proof (start_ok _ _ _ L Rc Ps) as I0. pose proof (hi_star _ _ St I0) as I. pose proof I as (Dh & P0 & _).
  pose proof (NR.empty_in _ _ _ I Hc) as Ek. pose proof (NR.head_call_run c2 I) as R. change (NC.head_call c2) with (N.head_call c2) in R. rewrite Hc in R.
  assert (Pk : 0 < kh + 1 <= blen (HSC.hbuf c2)) by lia. destruct (body_ahead _ _ _ _ _ _ _ Pk Bd) as (_ & more & Em).
  destruct (NR.from_star 0 _ _ St ltac:(cbn; lia) I0) as (_ & _ & _ & m1 & E1). cbn [N.head_start HSC.h_w] in E1.
  assert (Ln : exists v, NR.Line c1 k1 v).
  { change N.line_call with NC.line_call in *. destruct (NR.line_cases c1) as [X|[(_ & k & v & X & Y)|(_ & X)]]; [rewrite Rc in X; discriminate X| |contradiction].
    exists v. split; [exists w1; exact L|]. repeat split; assumption. }
  destruct Ln as (v & Ln).
  (* the pieces of the stream *)
  assert (Eh2 : firstn (Z.to_nat (HSC.h_d c2)) (HSC.h_w c2) ++ HSC.hbuf c2 = HSC.h_w c2) by apply firstn_skipn.
  assert (Ec1 : firstn (Z.to_nat (CL.c_d c1)) (CL.c_w c1) ++ CL.cbuf c1 = CL.c_w c1) by apply firstn_skipn.
  assert (Ew : w = CL.c_w c1 ++ (m1 ++ more ++ z)).
  { rewrite W. unfold N.stream. rewrite Em. rewrite <- Ec1 at 2. rewrite <- !app_assoc. f_equal. rewrite (app_assoc (firstn _ _)), Eh2, E1, <- app_assoc. reflexivity. }
  assert (Bw : Forall ST.isb w) by (apply Forall_app in By; apply By).
  assert (By' : Forall ST.isb (CL.c_w c1 ++ (m1 ++ more ++ z) ++ y)) by (rewrite app_assoc, <- Ew; exact By).
  rewrite Ew in Bw.
  destruct (NR.line_continuity c1 k1 v ((m1 ++ more ++ z) ++ y) Ln) as (Ry & Vy & Py & _ & _ & D & _).
  destruct (NR.line_continuity c1 k1 v (m1 ++ more ++ z) Ln) as (_ & Vw' & _). rewrite <- Ew, Vw in Vw'. injection Vw' as <-.
  assert (ELobs : N.lobs_of w (RL.r_st (RL.parse w 0 RL.fresh)) ver (ST.target_history w) = N.lobs_of (w ++ y) (RL.r_st (RL.parse (w ++ y) 0 RL.fresh)) ver (ST.target_history (w ++ y))).
  { assert (Et : ST.target_history w = ST.target_history (w ++ y)).
    { destruct (NR.target_continuity c1 k1 ver _ Bw Ln) as ((f & a & e & Sp) & Tw). destruct (NR.target_continuity c1 k1 ver _ By' Ln) as (_ & Ty).

      pose proof (ST.target_hist _ _ (Tw f a e Sp)) as X1. pose proof (ST.target_hist _ _ (Ty f a e Sp)) as X2. rewrite app_assoc, <- Ew in X2. rewrite <- Ew in X1. congruence. }
    rewrite <- Et. pose proof (NR.lobs_continuity c1 k1 ver _ Bw Ln (ST.target_history w)) as X1. pose proof (NR.lobs_continuity c1 k1 ver _ By' Ln (ST.target_history w)) as X2.
    rewrite app_assoc, <- Ew in X2. rewrite <- Ew in X1. congruence. }
  assert (Em' : RL.r_st (RL.parse (w ++ y) 0 RL.fresh) = RL.r_st (RL.parse w 0 RL.fresh)) by (rewrite NR.parse_ext; [reflexivity|rewrite Rw; discriminate]).
  rewrite app_assoc, <- Ew in Vy, Py, Ry.
  assert (Ed : from (CL.c_d c1) (w ++ y) = HSC.h_w c2 ++ (more ++ z ++ y)).
  { rewrite W. unfold N.stream. rewrite Em, <- !app_assoc, skip_first by exact D. rewrite app_assoc, Eh2. reflexivity. }
  pose proof (hstar_hrun (w ++ y) (CL.c_d c1) (CL.cbuf c1) k1 c2 _ kh m (proj1 D) I0 St Ed Hc) as Hr.
  exists ver, (CL.c_d c1 + k1), (Datatypes.S (HSC.h_n c2)), (CL.c_d c1 + HSC.h_d c2 + (kh + 1)), (HSC.h_fs c2), h.
  split; [exact Vy|]. split; [exact Py|]. split; [exact Hr|]. split; [exact Lf|]. cbn [fst snd].
  assert (Es : r = shows (w ++ y) ver (HSC.h_fs c2) h).
  { assert (Ob : N.ob_body r = N.bdec_of (N.ob_cl_n r) (N.ob_chunked r)) by (rewrite <- Er; reflexivity).
    transitivity (N.mkObs (N.ob_line r) (N.ob_fields r) (N.ob_host r) (N.ob_cl r) (N.ob_te r) (N.ob_ctype r) (N.ob_cl_n r) (N.ob_chunked r) (N.ob_body r) (N.ob_closes r)); [destruct r; reflexivity|].
    rewrite Ob, On, Ok, Os, Ol, Of, Oh, Oc, Ot, Oy. unfold shows. rewrite <- ELobs, Em'. reflexivity. }
  split; [exact Es|].
  assert (Eq1 : N.ob_cl_n r = Q.rq_cl q) by (rewrite <- Er; reflexivity). assert (Eq2 : N.ob_chunked r = Q.rq_ch q) by (rewrite <- Er; reflexivity). rewrite Eq1, Eq2.
  replace (from (CL.c_d c1 + HSC.h_d c2 + (kh + 1)) (w ++ y)) with (from (kh + 1) (r3 ++ z ++ y)).
  - rewrite (body_fun _ _ _ _ _ _ _ (z ++ y) (conj (Z.lt_le_incl _ _ (proj1 Pk)) (proj2 Pk)) Bd). do 2 f_equal.
    pose proof (body_end _ _ _ _ _ _ _ (conj (Z.lt_le_incl _ _ (proj1 Pk)) (proj2 Pk)) Bd) as E9. rewrite app_assoc.
    apply NR.skipn_app_z. rewrite NR.blen_app. pose proof (NR.blen_pos z). lia.
  - rewrite <- (NR.skipn_plus (CL.c_d c1 + HSC.h_d c2)) by lia. rewrite <- (NR.skipn_plus (CL.c_d c1)) by lia. rewrite Ed, (NR.skipn_app_z (HSC.h_d c2) (HSC.h_w c2)) by exact Dh. fold (HSC.hbuf c2). rewrite Em, <- !app_assoc. reflexivity.
Qed.

(** IV169: what is accepted does not depend on how the bytes came. *)
Theorem ngx_settled : Settled (ngx_accepts C Srv V Call Disp PCall TgtR KR).
Proof.
  assert (G : forall w x1 r1 y x2 r2, ngx_accepts C Srv V Call Disp PCall TgtR KR w x1 r1 -> ngx_accepts C Srv V Call Disp PCall TgtR KR (w ++ y) x2 r2 -> x1 = x2 /\ r1 ++ y = r2).
  { intros w x1 r1 y x2 r2 H1 H2. pose proof (accepted_octets _ _ _ H2) as B. pose proof (accepted_reading _ _ _ y H1 B) as R1.
    pose proof (accepted_reading _ _ _ [] H2) as R2. rewrite !app_nil_r in R2. exact (reading_fun _ _ _ _ _ R1 (R2 B)). }
  intros w1 x1 r1 w2 x2 r2 z1 z2 H1 H2 E. destruct (app_eq_app _ _ _ _ E) as (l & [[-> ->]|[-> ->]]).
  - destruct (G _ _ _ _ _ _ H2 H1) as [-> <-]. split; [reflexivity|]. symmetry. apply app_assoc.
  - destruct (G _ _ _ _ _ _ H1 H2) as [-> <-]. split; [reflexivity|]. apply app_assoc.
Qed.
End REQUEST.

(** With the function models for the called functions, in any fixed
    configuration, only the table of header handlers is a premise. *)
Theorem ngx_settled_models on T C Srv : S.RunTable on T ->
  Settled (ngx_accepts C Srv IVNgxSemCall.gHost (IVNgxSemCall.gCall 1001) (IVNgxSemCall.gDisp T) IVNgxSemCall.gPrh ST.TargetP IVNgxSemCall.gKeep).
Proof. intros H. exact (ngx_settled on C Srv _ _ _ _ _ _ (IVNgxSemCall.g_calls on T H)). Qed.

(** Not empty: whatever follows the request of [IVNgxSemObs.ex_post], and
    however it was read, an accepted request is that one, and leaves
    "GET" and what follows. *)
Theorem ngx_settled_used z x rest :
  ngx_accepts Q.conf_default Q.any_srv IVNgxSemCall.gHost (IVNgxSemCall.gCall 1001) (IVNgxSemCall.gDisp IVNgxSemRun.gT) IVNgxSemCall.gPrh ST.TargetP IVNgxSemCall.gKeep (N.ex_post ++ z) x rest ->
  x = (N.ex_post_obs, RL.str "hi"%string) /\ rest = RL.str "GET"%string ++ z.
Proof.
  intros H. pose proof (ngx_settled_models IVNgxSemRun.no_mod IVNgxSemRun.gT Q.conf_default Q.any_srv (S.run_table_exists IVNgxSemRun.no_mod)) as X.
  destruct (X _ _ _ N.ex_post (N.ex_post_obs, RL.str "hi"%string) (RL.str "GET"%string) [] z H N.wire_example (app_nil_r _)) as [E1 E2].
  rewrite app_nil_r in E2. split; assumption.
Qed.
