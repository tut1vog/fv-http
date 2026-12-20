(** * ES-VI-D2, part 2: stream-level reassembly, framing invariance,
      realizability (ES227, ES229, INV118)

    The frame-level operational semantics of one stream, factored in
    three steps that mirror [ESFrame]'s receiver:

    - [lscan]: the receiver's framing.  HEADERS opens a field block,
      CONTINUATION frames extend it, END_HEADERS completes it; padding is
      dropped.  The result is a list of logical events [lev]: complete
      field blocks (raw bytes and END_STREAM) and DATA contents.
    - [ldec]: the abstract decoder, threaded through the blocks in order
      (connection-level state [D], as in [ESFrame]).
    - [mfold]: message assembly, one step per decoded event: [mblock]
      and [mdata] are the message part of [ESFrame.on_block] and
      [ESFrame.on_data] ([on_block_mblock], [on_data_mdata]).

    [reasm] is the composite.  The main results:

    - INV118 [framing_invariance]: the reframing relation [Refr] (split
      or merge a field block's fragments, split or merge DATA, change
      padding, in any context) preserves the reassembled message, the
      decoder's final state, acceptance by the sender automaton [sauto],
      and the total content length; only padding, i.e. flow-control
      consumption and the number of frames, may differ.
    - ES229 [realize]: every valid response message ([ESMsg.RespValid])
      is the reassembly of a canonical frame sequence, given an encoder
      that the decoder inverts ([EncOK]); with [framing_invariance] so is
      every reframing of it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require H2Msg H2Resp.
From FvHttp Require Import ESFrame ESMsg.
Import ListNotations.

Definition nsumL (l : list nat) : nat := fold_right Nat.add 0 l.

Lemma nsumL_app a b : nsumL (a ++ b) = nsumL a + nsumL b.
Proof. unfold nsumL. induction a as [|x a IH]; cbn; [reflexivity|rewrite IH; lia]. Qed.

(** ** Message steps *)

Section Steps.
Variable info : list field -> bool.

Definition mblock (st : rph * xmsg) (es : bool) (fs : list field) : rph * xmsg :=
  let '(r, m) := st in
  match r with
  | RHead => if info fs then (if es then (RBad, m) else (RHead, add_info m fs))
             else ((if es then RDone else RBody), set_head m fs)
  | RBody => if es && negb (existsb (fun p => H2Msg.is_pseudo (fst p)) fs) then (RDone, set_trail m fs) else (RBad, m)
  | _ => (RBad, m)
  end.

Definition mdata (st : rph * xmsg) (es : bool) (d : bytes) : rph * xmsg :=
  match st with
  | (RBody, m) => ((if es then RDone else RBody), add_body m d)
  | (_, m) => (RBad, m)
  end.

Inductive dev := DBlk (es : bool) (fs : list field) | DDat (es : bool) (d : bytes).

Definition mev (st : rph * xmsg) (e : dev) : rph * xmsg :=
  match e with DBlk es fs => mblock st es fs | DDat es d => mdata st es d end.

Definition mfold (st : rph * xmsg) (E : list dev) : rph * xmsg := fold_left mev E st.

Lemma mfold_app st E1 E2 : mfold st (E1 ++ E2) = mfold (mfold st E1) E2.
Proof. unfold mfold. apply fold_left_app. Qed.

Lemma mdata_split st d1 d2 es : mdata (mdata st false d1) es d2 = mdata st es (d1 ++ d2).
Proof.
  destruct st as [[| | |] m]; cbn; try reflexivity.
  unfold add_body. cbn. rewrite app_assoc. reflexivity.
Qed.

Lemma mfold_dsplit st es d1 d2 E :
  mfold st (DDat es (d1 ++ d2) :: E) = mfold st (DDat false d1 :: DDat es d2 :: E).
Proof. unfold mfold. cbn [fold_left mev]. rewrite mdata_split. reflexivity. Qed.

End Steps.

(** The message part of [ESFrame]'s receiver steps. *)
Theorem on_block_mblock {Q} info k sid y es fs :
  let '(_, r, m, _, _) := @on_block Q info k sid y es fs in (r, m) = mblock info (rp y, racc y) es fs.
Proof.
  unfold on_block, mblock. destruct (rp y); try reflexivity.
  - destruct (info fs); [destruct es|]; reflexivity.
  - destruct (es && _); reflexivity.
Qed.

Theorem on_data_mdata {Q} k sid y d es :
  let '(_, r, m, _, _) := @on_data Q k sid y d es in (r, m) = mdata (rp y, racc y) es d.
Proof. unfold on_data, mdata. destruct (rp y); reflexivity. Qed.

(** ** Framing *)

Inductive lev := LBlk (es : bool) (raw : bytes) | LDat (es : bool) (d : bytes).

Definition lcons (e : lev) (r : option (list lev * option (bool * bytes))) :=
  match r with Some (L, ob) => Some (e :: L, ob) | None => None end.

Fixpoint lscan (ob : option (bool * bytes)) (F : list xframe) : option (list lev * option (bool * bytes)) :=
  match F with
  | [] => Some ([], ob)
  | f :: F' =>
      match ob, xk f with
      | None, XHead fr eh es _ => if eh then lcons (LBlk es fr) (lscan None F') else lscan (Some (es, fr)) F'
      | Some (es, acc), XCont fr eh =>
          if eh then lcons (LBlk es (acc ++ fr)) (lscan None F') else lscan (Some (es, acc ++ fr)) F'
      | None, XData d es _ => lcons (LDat es d) (lscan None F')
      | _, _ => None
      end
  end.

Definition strip (ro : option (nat * bool * bytes)) : option (bool * bytes) :=
  match ro with Some (_, e, a) => Some (e, a) | None => None end.

(** The receiver's [ESFrame.rnext], on a frame that passes the
    connection's contiguity check, is a step of [lscan]. *)
Theorem rnext_lscan {D} (xc : xconn D) f F : cstep (rst xc) f <> None ->
  lscan (strip (ropen xc)) (f :: F) =
    match rnext xc f with
    | (_, Some (e, raw)) => lcons (LBlk e raw) (lscan None F)
    | (ro', None) => if isdata f then lcons (LDat (xes f) (dcon f)) (lscan None F) else lscan (strip ro') F
    end.
Proof.
  unfold rst, rnext, strip. intros C. destruct (ropen xc) as [[[s e] a]|];
    destruct f as [sid [fr eh es p|fr eh|d es p]]; cbn in *; try (destruct eh); try reflexivity;
    try (destruct (Nat.eqb sid s)); try congruence.
Qed.

Lemma lscan_app ob F1 F2 :
  lscan ob (F1 ++ F2) =
  match lscan ob F1 with
  | Some (L1, ob1) => match lscan ob1 F2 with Some (L2, ob2) => Some (L1 ++ L2, ob2) | None => None end
  | None => None
  end.
Proof.
  revert ob. induction F1 as [|f F1 IH]; intros ob; cbn.
  - destruct (lscan ob F2) as [[L ob2]|]; reflexivity.
  - destruct ob as [[es acc]|]; destruct (xk f) as [fr eh e p|fr eh|d e p]; try reflexivity;
      try (destruct eh); rewrite ?IH; unfold lcons;
      try (destruct (lscan _ F1) as [[L1 ob1]|]; [destruct (lscan ob1 F2) as [[L2 ob2]|]|]; reflexivity).
Qed.

(** ** Decoding *)

Section Dec.
Context {D : Type}.
Variable dec : D -> bytes -> option (D * list field).

Fixpoint ldec (d : D) (L : list lev) : option (D * list dev) :=
  match L with
  | [] => Some (d, [])
  | LBlk es raw :: L' =>
      match dec d raw with
      | Some (d1, fs) => match ldec d1 L' with Some (d2, E) => Some (d2, DBlk es fs :: E) | None => None end
      | None => None
      end
  | LDat es x :: L' => match ldec d L' with Some (d2, E) => Some (d2, DDat es x :: E) | None => None end
  end.

Lemma ldec_app d L1 L2 :
  ldec d (L1 ++ L2) = match ldec d L1 with
                      | Some (d1, E1) => match ldec d1 L2 with Some (d2, E2) => Some (d2, E1 ++ E2) | None => None end
                      | None => None end.
Proof.
  revert d. induction L1 as [|[es raw|es x] L1 IH]; intros d; cbn.
  - destruct (ldec d L2) as [[? ?]|]; reflexivity.
  - destruct (dec d raw) as [[d1 fs]|]; [|reflexivity]. rewrite IH.
    destruct (ldec d1 L1) as [[d3 E1]|]; [|reflexivity]. destruct (ldec d3 L2) as [[? ?]|]; reflexivity.
  - rewrite IH. destruct (ldec d L1) as [[d3 E1]|]; [|reflexivity]. destruct (ldec d3 L2) as [[? ?]|]; reflexivity.
Qed.

Variable info : list field -> bool.

Definition s0 : rph * xmsg := (RHead, m0).

(** The reassembly of a whole stream: framing must end with no open
    block.  [None] is a framing error or a decoding error. *)
Definition reasm (d : D) (F : list xframe) : option (D * (rph * xmsg)) :=
  match lscan None F with
  | Some (L, None) => match ldec d L with Some (d', E) => Some (d', mfold info s0 E) | None => None end
  | _ => None
  end.

End Dec.

(** ** INV118: reframing *)

(** One reframing step: split a HEADERS or CONTINUATION fragment in two
    (adding a CONTINUATION), split DATA in two, or change the padding.
    [Refr] closes it under contexts, symmetry and transitivity. *)
Inductive refr1 : list xframe -> list xframe -> Prop :=
| RfHead sid fr1 fr2 eh es p p' :
    refr1 [mkXF sid (XHead (fr1 ++ fr2) eh es p)] [mkXF sid (XHead fr1 false es p'); mkXF sid (XCont fr2 eh)]
| RfCont sid fr1 fr2 eh :
    refr1 [mkXF sid (XCont (fr1 ++ fr2) eh)] [mkXF sid (XCont fr1 false); mkXF sid (XCont fr2 eh)]
| RfData sid d1 d2 es p p1 p2 :
    refr1 [mkXF sid (XData (d1 ++ d2) es p)] [mkXF sid (XData d1 false p1); mkXF sid (XData d2 es p2)]
| RfPadH sid fr eh es p p' : refr1 [mkXF sid (XHead fr eh es p)] [mkXF sid (XHead fr eh es p')]
| RfPadD sid d es p p' : refr1 [mkXF sid (XData d es p)] [mkXF sid (XData d es p')].

Inductive Refr : list xframe -> list xframe -> Prop :=
| RCtx pre X Y post : refr1 X Y -> Refr (pre ++ X ++ post) (pre ++ Y ++ post)
| RSym F G : Refr F G -> Refr G F
| RRefl F : Refr F F
| RTrans F G H : Refr F G -> Refr G H -> Refr F H.

(** What a reframing step keeps, for every starting framing state:
    the logical events up to splitting DATA. *)
Inductive lsame : option (list lev * option (bool * bytes)) -> option (list lev * option (bool * bytes)) -> Prop :=
| LsEq r : lsame r r
| LsData L ob d1 d2 es :
    lsame (Some (LDat es (d1 ++ d2) :: L, ob)) (Some (LDat false d1 :: LDat es d2 :: L, ob)).

Lemma refr1_lscan X Y ob post : refr1 X Y -> lsame (lscan ob (X ++ post)) (lscan ob (Y ++ post)).
Proof.
  intros R. destruct R; cbn.
  - destruct ob as [[e a]|]; [constructor|]. destruct eh; cbn; [|constructor].
    destruct (lscan None post) as [[L o]|]; cbn; constructor.
  - destruct ob as [[e a]|]; [|constructor]. rewrite app_assoc. destruct eh; cbn; constructor.
  - destruct ob as [[e a]|]; [constructor|]. cbn. destruct (lscan None post) as [[L o]|]; cbn; constructor.
  - destruct ob as [[e a]|]; constructor.
  - destruct ob as [[e a]|]; constructor.
Qed.

Section Inv.
Context {D : Type}.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.

(** The meaning of a framing that is complete or not: the open block at
    the end, the decoder state and the message state. *)
Definition sem (d : D) (r : option (list lev * option (bool * bytes))) : option (option (bool * bytes) * D * (rph * xmsg)) :=
  match r with
  | Some (L, ob) => match ldec dec d L with Some (d', E) => Some (ob, d', mfold info s0 E) | None => None end
  | None => None
  end.

Lemma lsame_sem d r1 r2 : lsame r1 r2 -> sem d r1 = sem d r2.
Proof.
  intros [r|L ob d1 d2 es]; [reflexivity|]. unfold sem. cbn.
  destruct (ldec dec d L) as [[d' E]|]; [|reflexivity]. rewrite mfold_dsplit. reflexivity.
Qed.

(** [sem] of a framing with a prefix depends on the rest only through
    [sem]... of the rest started in the prefix's state.  We need it in
    the form: equal [lsame] suffixes give equal [sem]. *)
Lemma sem_prefix d ob pre s1 s2 :
  (forall ob', lsame (lscan ob' s1) (lscan ob' s2)) ->
  sem d (lscan ob (pre ++ s1)) = sem d (lscan ob (pre ++ s2)).
Proof.
  intros H. rewrite !lscan_app. destruct (lscan ob pre) as [[L1 ob1]|]; [|reflexivity].
  specialize (H ob1). unfold sem.
  destruct H as [r|L ob2 d1 d2 es]; [reflexivity|].
  rewrite !(ldec_app dec). destruct (ldec dec d L1) as [[dA EA]|]; [|reflexivity]. cbn.
  destruct (ldec dec dA L) as [[dB EB]|]; [|reflexivity]. cbn.
  rewrite !mfold_app. cbn [app]. rewrite mfold_dsplit. reflexivity.
Qed.

Lemma refr_sem d F G : Refr F G -> forall ob, sem d (lscan ob F) = sem d (lscan ob G).
Proof.
  induction 1 as [pre X Y post R|F G _ IH|F|F G H _ IH1 _ IH2]; intros ob.
  - apply sem_prefix. intros ob'. exact (refr1_lscan X Y ob' post R).
  - symmetry. apply IH.
  - reflexivity.
  - rewrite IH1. apply IH2.
Qed.

(** The sender automaton sees the same thing. *)
Lemma refr1_sfold X Y p post : refr1 X Y -> sfold p (X ++ post) = sfold p (Y ++ post).
Proof.
  intros R. destruct R; cbn; destruct p as [|b|]; cbn; try reflexivity;
    try (destruct eh; reflexivity); try (destruct es; reflexivity); try (destruct eh, b; reflexivity);
    try (destruct eh, es; reflexivity).
Qed.

Lemma refr_sfold F G : Refr F G -> forall p, sfold p F = sfold p G.
Proof.
  induction 1 as [pre X Y post R|F G _ IH|F|F G H _ IH1 _ IH2]; intros p.
  - rewrite !sfold_app. destruct (sfold p pre) as [q|]; [|reflexivity]. apply refr1_sfold. exact R.
  - symmetry. apply IH.
  - reflexivity.
  - rewrite IH1. apply IH2.
Qed.

Lemma refr_clen F G : Refr F G -> nsumL (map clen F) = nsumL (map clen G).
Proof.
  induction 1 as [pre X Y post R|F G _ IH|F|F G H _ IH1 _ IH2].
  - rewrite !map_app, !nsumL_app. f_equal. f_equal. destruct R; unfold clen, dcon; cbn; rewrite ?length_app; lia.
  - symmetry. exact IH.
  - reflexivity.
  - congruence.
Qed.

Lemma reasm_sem d F : reasm dec info d F =
  match sem d (lscan None F) with Some (None, d', st) => Some (d', st) | _ => None end.
Proof.
  unfold reasm, sem. destruct (lscan None F) as [[L [ob|]]|]; try (destruct (ldec dec d L) as [[? ?]|]); reflexivity.
Qed.

(** INV118: reframing changes neither the message nor the decoder's
    final state nor the sender's verdict nor the content length.  Flow
    control sees content plus padding ([ESFrame.len3]), so what may
    differ is the padding, hence the window consumption, and the number
    of frames. *)
Theorem framing_invariance d F G : Refr F G ->
  reasm dec info d F = reasm dec info d G /\ sfold SP0 F = sfold SP0 G /\
  nsumL (map clen F) = nsumL (map clen G) /\
  nsumL (map fclen F) = nsumL (map clen F) + nsumL (map fpad F) /\
  nsumL (map fclen G) = nsumL (map clen G) + nsumL (map fpad G).
Proof.
  intros R. split; [rewrite !reasm_sem, (refr_sem d F G R None); reflexivity|].
  split; [apply refr_sfold; exact R|]. split; [apply refr_clen; exact R|].
  assert (L : forall H, nsumL (map fclen H) = nsumL (map clen H) + nsumL (map fpad H)).
  { unfold nsumL. induction H as [|f H IH]; cbn; [reflexivity|]. rewrite IH, (len3 f). lia. }
  auto.
Qed.

End Inv.

(** ** ES229: realizability *)

Section Real.
Context {D : Type}.
Variable dec : D -> bytes -> option (D * list field).
Variable enc : D -> list field -> D * bytes.

(** The decoder inverts the encoder, state included: the HPACK contract
    of a conforming encoder. *)
Definition EncOK : Prop := forall d fs, dec d (snd (enc d fs)) = Some (fst (enc d fs), fs).

(** The status-based classifier of interim responses. *)
Definition info_st (fs : list field) : bool :=
  match sec fs with Some (c, _) => H2Resp.informational c | None => false end.

Definition hframe (sid : nat) (raw : bytes) (es : bool) : xframe := mkXF sid (XHead raw true es None).

(** The canonical framing of a message: one HEADERS frame per field
    block, one DATA frame for the body. *)
Fixpoint canon_info (sid : nat) (d : D) (l : list (list field)) : D * list xframe :=
  match l with
  | [] => (d, [])
  | fs :: l' => let '(d1, raw) := enc d fs in let '(d2, F) := canon_info sid d1 l' in (d2, hframe sid raw false :: F)
  end.

Definition canon (sid : nat) (d : D) (x : xmsg) : D * list xframe :=
  let '(d1, Fi) := canon_info sid d (minfo x) in
  let '(d2, rh) := enc d1 (mhead x) in
  match mtrail x with
  | [] => match mbody x with
          | [] => (d2, Fi ++ [hframe sid rh true])
          | b => (d2, Fi ++ [hframe sid rh false; mkXF sid (XData b true None)])
          end
  | tr => let '(d3, rt) := enc d2 tr in
          (d3, Fi ++ [hframe sid rh false] ++
                 (match mbody x with [] => [] | b => [mkXF sid (XData b false None)] end) ++ [hframe sid rt true])
  end.

Hypothesis E : EncOK.

Fixpoint craws (d : D) (l : list (list field)) : D * list bytes :=
  match l with
  | [] => (d, [])
  | fs :: l' => let '(d1, raw) := enc d fs in let '(d2, R) := craws d1 l' in (d2, raw :: R)
  end.

Lemma canon_info_eq sid d l : canon_info sid d l = (fst (craws d l), map (fun r => hframe sid r false) (snd (craws d l))).
Proof.
  revert d. induction l as [|fs l IH]; intros d; cbn; [reflexivity|].
  destruct (enc d fs) as [d1 raw]. rewrite IH. destruct (craws d1 l) as [d2 R]. reflexivity.
Qed.

Lemma scan_info sid R post :
  lscan None (map (fun r => hframe sid r false) R ++ post) =
  match lscan None post with Some (L, ob) => Some (map (LBlk false) R ++ L, ob) | None => None end.
Proof.
  induction R as [|r R IH]; cbn; [destruct (lscan None post) as [[? ?]|]; reflexivity|].
  rewrite IH. destruct (lscan None post) as [[? ?]|]; reflexivity.
Qed.

Lemma dec_info d l : ldec dec d (map (LBlk false) (snd (craws d l))) = Some (fst (craws d l), map (DBlk false) l).
Proof.
  revert d. induction l as [|fs l IH]; intros d; cbn; [reflexivity|].
  destruct (enc d fs) as [d1 raw] eqn:En. destruct (craws d1 l) as [d2 R] eqn:Cr. cbn.
  pose proof (E d fs) as Ed. rewrite En in Ed. cbn in Ed. rewrite Ed.
  specialize (IH d1). rewrite Cr in IH. cbn in IH. rewrite IH. reflexivity.
Qed.

Lemma fold_info ivs m : Forall (fun fs => info_st fs = true) ivs ->
  mfold info_st (RHead, m) (map (DBlk false) ivs) = (RHead, mkXM (minfo m ++ ivs) (mhead m) (mbody m) (mtrail m)).
Proof.
  revert m. induction ivs as [|fs l IH]; intros m F; cbn.
  - rewrite app_nil_r. destruct m; reflexivity.
  - inversion F as [|? ? Hf Fl]; subst. unfold mfold in *. cbn. rewrite Hf. rewrite IH by exact Fl.
    unfold add_info. cbn. rewrite <- app_assoc. reflexivity.
Qed.

Lemma info_interim p fs : InterimOK p fs -> info_st fs = true.
Proof.
  intros (s & c & rest & Ss & Sv & I & _). unfold info_st. rewrite (sec_of _ _ _ _ Ss Sv).
  apply informational_iff. exact I.
Qed.

Lemma info_final p m x : RespValid p m x -> info_st (mhead x) = false.
Proof.
  intros [_ (s & c & rest & Ss & Sv & Ni & _) _]. unfold info_st. rewrite (sec_of _ _ _ _ Ss Sv).
  destruct (H2Resp.informational c) eqn:I; [apply informational_iff in I; contradiction|reflexivity].
Qed.

Lemma no_pseudo_b (tr : list field) : Forall np tr -> existsb (fun p => H2Msg.is_pseudo (fst p)) tr = false.
Proof. apply no_pseudo_iff. Qed.

(** ES229: a valid response is the reassembly of its canonical framing,
    which the sender automaton accepts and leaves at [SPEnd]. *)
Theorem realize p m x sid d : RespValid p m x ->
  let '(d', F) := canon sid d x in
  reasm dec info_st d F = Some (d', (RDone, x)) /\ sfold SP0 F = Some SPEnd /\ Forall (fun f => xsid f = sid) F.
Proof.
  intros V. pose proof (info_final p m x V) as Hf.
  assert (Hi : Forall (fun fs => info_st fs = true) (minfo x)).
  { destruct V as [I _ _]. eapply Forall_impl; [|exact I]. intros fs. apply info_interim. }
  assert (Ht : Forall np (mtrail x)) by (destruct V as [_ _ (T & _)]; exact T).
  destruct x as [ivs hd bd tr]. cbn [minfo mhead mbody mtrail] in *.
  pose proof (dec_info d ivs) as Di. destruct (craws d ivs) as [d1 R] eqn:Cr. cbn [fst snd] in Di.
  assert (Mi : mfold info_st s0 (map (DBlk false) ivs) = (RHead, mkXM ivs [] [] [])).
  { unfold s0. rewrite fold_info by exact Hi. reflexivity. }
  assert (Sf : forall post, sfold SP0 (map (fun r => hframe sid r false) R ++ post) = sfold SP0 post).
  { intros post. clear Cr Di. induction R as [|r R' IH]; [reflexivity|]. cbn. exact IH. }
  assert (Sd : forall post, Forall (fun f => xsid f = sid) post ->
     Forall (fun f => xsid f = sid) (map (fun r => hframe sid r false) R ++ post)).
  { intros post Fp. apply Forall_app. split; [|exact Fp].
    apply Forall_forall; intros f Hf'; apply in_map_iff in Hf' as (r & <- & _); reflexivity. }
  assert (Gen : forall post Lp d' E',
     lscan None post = Some (Lp, None) -> ldec dec d1 Lp = Some (d', E') ->
     reasm dec info_st d (map (fun r => hframe sid r false) R ++ post) =
       Some (d', mfold info_st (RHead, mkXM ivs [] [] []) E')).
  { intros post Lp d' E' Hs Hd. unfold reasm. rewrite scan_info, Hs. rewrite (ldec_app dec), Di, Hd.
    rewrite mfold_app, Mi. reflexivity. }
  unfold canon. rewrite canon_info_eq. cbn [minfo mhead mbody mtrail]. rewrite Cr. cbn [fst snd].
  destruct (enc d1 hd) as [d2 rh] eqn:Eh. pose proof (E d1 hd) as Dh. rewrite Eh in Dh. cbn in Dh.
  destruct tr as [|t tr'].
  - destruct bd as [|b bd'].
    + split; [|split; [rewrite Sf; reflexivity|apply Sd; repeat constructor]].
      rewrite (Gen [hframe sid rh true] [LBlk true rh] d2 [DBlk true hd]) by (try reflexivity; cbn; rewrite Dh; reflexivity).
      unfold mfold. cbn. rewrite Hf. reflexivity.
    + split; [|split; [rewrite Sf; reflexivity|apply Sd; repeat constructor]].
      rewrite (Gen [hframe sid rh false; mkXF sid (XData (b :: bd') true None)] [LBlk false rh; LDat true (b :: bd')] d2
                 [DBlk false hd; DDat true (b :: bd')]) by (try reflexivity; cbn; rewrite Dh; reflexivity).
      unfold mfold. cbn. rewrite Hf. reflexivity.
  - destruct (enc d2 (t :: tr')) as [d3 rt] eqn:Et. pose proof (E d2 (t :: tr')) as Dt. rewrite Et in Dt. cbn in Dt.
    pose proof (no_pseudo_b _ Ht) as Np.
    destruct bd as [|b bd']; cbn [app].
    + split; [|split; [rewrite Sf; reflexivity|apply Sd; repeat constructor]].
      rewrite (Gen [hframe sid rh false; hframe sid rt true] [LBlk false rh; LBlk true rt] d3
                 [DBlk false hd; DBlk true (t :: tr')]) by (try reflexivity; cbn; rewrite Dh, Dt; reflexivity).
      unfold mfold. cbn -[existsb]. rewrite Hf. cbn -[existsb]. rewrite Np. reflexivity.
    + split; [|split; [rewrite Sf; reflexivity|apply Sd; repeat constructor]].
      rewrite (Gen [hframe sid rh false; mkXF sid (XData (b :: bd') false None); hframe sid rt true]
                 [LBlk false rh; LDat false (b :: bd'); LBlk true rt] d3
                 [DBlk false hd; DDat false (b :: bd'); DBlk true (t :: tr')]) by (try reflexivity; cbn; rewrite Dh, Dt; reflexivity).
      unfold mfold. cbn -[existsb]. rewrite Hf. cbn -[existsb]. rewrite Np. reflexivity.
Qed.

(** Every reframing of the canonical framing realizes the same message. *)
Corollary realize_refr p m x sid d G : RespValid p m x -> Refr (snd (canon sid d x)) G ->
  reasm dec info_st d G = Some (fst (canon sid d x), (RDone, x)) /\ sfold SP0 G = Some SPEnd.
Proof.
  intros V R. pose proof (realize p m x sid d V) as H. destruct (canon sid d x) as [d' F] eqn:C. cbn in *.
  destruct H as (H1 & H2 & _). destruct (framing_invariance dec info_st d F G R) as (A & B & _).
  split; congruence.
Qed.

End Real.
