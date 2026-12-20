(** * ES-VI-E1-B, part 2: the byte-level front end refines ES's request receiver (ES255, ES256; B1)

    The concrete front end is [H2Chain]'s: wire frames ([H2Wire.frame])
    received by the RFC 9113 connection state machine, each stream's input
    ([H2Chain.sin]) read by [H2Chain.in_frame] with HPACK's decoder
    [Hpack.hdecode_st].  ES's request direction ([ESBi]) receives abstract
    frames ([ESFrame.xframe]) with ES's framing guard [ESFrame.cstep],
    decodes with the abstract decoder interface through [ESBi.qrout], and
    assembles each stream's message with [ESMsgFrame.mev] ([ESReq.nf]).

    - ES255 [hq]: HPACK is an instance of ES's decoder interface, the same
      function with the pair swapped ([hq_iff]).
    - [absf]: the abstraction of a wire frame (HEADERS without padding and
      priority, CONTINUATION, DATA without padding; other frames are not
      request frames).  [rstep] / [rrun]: ES's receiver on one connection,
      built from [ESFrame.cstep] and [ESBi.qrout] over [absf]; it records
      each stream's decoded events.  [dok]: the framing discipline alone
      (field blocks contiguous), without decoding.
    - INV141 [RInv]: the correspondence: the same HPACK state; for every
      stream, the concrete input and the fold [sfold] of ES's events agree
      on the header section, the DATA list and the trailer section; the
      field block ES has open is the one the concrete input is
      assembling.  INV142 [rinv_init]; INV143 [rinv_step]: one accepted
      frame keeps it, and ES's step exists whenever the concrete step
      does and the discipline holds.
    - [glue_dok]: every frame sequence [H2Wire.glue] assembles satisfies
      the discipline.
    - ES256 [b1_run]: on every reachable state of the concrete joint run
      whose frames were all accepted and are assembled by [glue], ES's
      receiver runs on the same frames, ends in the run's HPACK state,
      and relates to the run's stream inputs; the same holds at every
      prefix ([b1_prefix]), in particular at every commit ([b1_log]).
    - INV144 [msg_rel]: when ES's message of a stream is complete
      ([RDone]), the concrete input has its header section and the
      concatenation of its DATA is its body ([b1_msg]).

    One direction only: concrete runs to ES's receiver.  ES's full step
    ([ESBi.bstep]) also has the core lifecycle, the flow-control windows
    and the sender's automaton; [sid_sep] shows the core's stream
    identities are not the client's: the concrete connection accepts a
    first stream with id 3, while ES's core numbers the streams of a slot
    1, 3, 5, ...  The identity map is therefore a renaming in general. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec ReqFwd H2Chain ESMux ESFrame ESMsgFrame ESReq ESBi.
From FvHttp Require H2Wire H2Frame H2State Hpack H2Glue H2Run.
Import ListNotations.

Definition carries (f : H2Wire.frame) : bool :=
  Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS || Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION ||
  Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA.

Definition absf (f : H2Wire.frame) : option xframe :=
  let fl := H2Wire.f_flags f in let s := H2Wire.f_sid f in
  if Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS then
    match H2Wire.strip_headers false fl (H2Wire.f_payload f) with
    | Some fr => Some (mkXF s (XHead fr (H2Wire.has_flag fl H2Wire.FL_END_HEADERS) (H2Wire.has_flag fl H2Wire.FL_END_STREAM) None))
    | None => None
    end
  else if Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION then
    Some (mkXF s (XCont (H2Wire.f_payload f) (H2Wire.has_flag fl H2Wire.FL_END_HEADERS)))
  else if Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA then
    match H2Wire.strip_pad false (H2Wire.has_flag fl H2Wire.FL_PADDED) (H2Wire.f_payload f) with
    | Some d => Some (mkXF s (XData d (H2Wire.has_flag fl H2Wire.FL_END_STREAM) None))
    | None => None
    end
  else None.

Lemma absf_sid f xf : absf f = Some xf -> xsid xf = H2Wire.f_sid f.
Proof.
  unfold absf. destruct (Nat.eqb _ H2Wire.FT_HEADERS); [destruct (H2Wire.strip_headers _ _ _); intros E; [injection E as <-; reflexivity|discriminate]|].
  destruct (Nat.eqb _ H2Wire.FT_CONTINUATION); [intros E; injection E as <-; reflexivity|].
  destruct (Nat.eqb _ H2Wire.FT_DATA); [destruct (H2Wire.strip_pad _ _ _); intros E; [injection E as <-; reflexivity|discriminate]|discriminate].
Qed.

(** ** The framing discipline *)
Definition cst (o : option nat) : H2Frame.cont_state := match o with Some s => H2Frame.CExpect s | None => H2Frame.CNone end.
Definition ocst (c : H2Frame.cont_state) : option nat := match c with H2Frame.CExpect s => Some s | H2Frame.CNone => None end.

Definition dnext (o : option nat) (f : H2Wire.frame) : option (option nat) :=
  if carries f then
    match absf f with
    | Some xf => option_map ocst (cstep (cst o) xf)
    | None => None
    end
  else match o with None => Some None | Some _ => None end.

Fixpoint dok (o : option nat) (fs : list H2Wire.frame) : bool :=
  match fs with
  | [] => true
  | f :: fs' => match dnext o f with Some o' => dok o' fs' | None => false end
  end.

Lemma dok_app o l1 l2 : dok o (l1 ++ l2) = true -> dok o l1 = true.
Proof.
  revert o. induction l1 as [|f l1 IH]; intros o; cbn; [reflexivity|].
  destruct (dnext o f); [apply IH|discriminate].
Qed.

Lemma cont_dok sid fs : forall acc raw rest, H2Wire.continuation sid acc fs = Some (raw, rest) ->
  dok (Some sid) fs = dok None rest.
Proof.
  induction fs as [|f fs IH]; intros acc raw rest E; [discriminate E|].
  cbn [H2Wire.continuation] in E.
  destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION) eqn:Tc; cbn in E; [|discriminate E].
  destruct (Nat.eqb (H2Wire.f_sid f) sid) eqn:Ts; cbn in E; [|discriminate E].
  apply Nat.eqb_eq in Tc. apply Nat.eqb_eq in Ts.
  assert (Ca : carries f = true) by (unfold carries; rewrite Tc; reflexivity).
  assert (Ab : absf f = Some (mkXF (H2Wire.f_sid f) (XCont (H2Wire.f_payload f) (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS)))).
  { unfold absf. rewrite Tc. reflexivity. }
  cbn [dok]. unfold dnext. rewrite Ca, Ab. cbn [cst cstep xk xsid]. rewrite Ts, Nat.eqb_refl.
  destruct (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS); cbn.
  - injection E as _ <-. reflexivity.
  - exact (IH _ _ _ E).
Qed.

Lemma glue_dok fuel : forall fs us, H2Wire.glue_fuel false fuel fs = H2Wire.GOk us -> dok None fs = true.
Proof.
  induction fuel as [|fuel IH]; intros fs us G; [discriminate G|].
  destruct fs as [|f fs]; [reflexivity|]. cbn [H2Wire.glue_fuel] in G. cbn [dok]. unfold dnext, carries, absf.
  destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS) eqn:Th; cbn.
  - destruct (H2Wire.strip_headers false (H2Wire.f_flags f) (H2Wire.f_payload f)) as [fr|]; [|discriminate G]. cbn.
    destruct (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS); cbn.
    + destruct (H2Wire.glue_fuel false fuel fs) eqn:G'; try discriminate G. exact (IH _ _ G').
    + destruct (H2Wire.continuation (H2Wire.f_sid f) fr fs) as [[raw rest]|] eqn:C; [|discriminate G].
      destruct (H2Wire.glue_fuel false fuel rest) eqn:G'; try discriminate G.
      rewrite (cont_dok _ _ _ _ _ C). exact (IH _ _ G').
  - destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION) eqn:Tc; cbn; [discriminate G|].
    destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA) eqn:Td; cbn.
    + destruct (H2Wire.strip_pad false _ (H2Wire.f_payload f)) as [d|]; [|discriminate G]. cbn.
      destruct (H2Wire.glue_fuel false fuel fs) eqn:G'; try discriminate G. exact (IH _ _ G').
    + destruct (H2Wire.glue_fuel false fuel fs) eqn:G'; try discriminate G. exact (IH _ _ G').
Qed.

Section Run.
Variable hp : Hpack.hprofile.

(** ** ES255: HPACK as ES's decoder *)
Definition hq (h : Hpack.hstate) (b : bytes) : option (Hpack.hstate * list field) :=
  match Hpack.hdecode_st hp h b with Some (fs, h') => Some (h', fs) | None => None end.

Theorem hq_iff h b h' fs : hq h b = Some (h', fs) <-> Hpack.hdecode_st hp h b = Some (fs, h').
Proof.
  unfold hq. destruct (Hpack.hdecode_st hp h b) as [[fs0 h0]|]; split; intros E; try discriminate E;
    injection E as <- <-; reflexivity.
Qed.

(** ** ES's receiver on one connection *)
Record rst := RS { r_ro : option (nat * bool * bytes); r_e : Hpack.hstate; r_ev : nat -> list dev }.

Definition rqc (st : rst) : qconn Hpack.hstate := mkQC [] H2Frame.CNone (r_ro st) (r_e st) 0 0 [] 0 0 0 0 false.

Definition eupd (Ev : nat -> list dev) (s : nat) (l : list dev) : nat -> list dev := fun s' => if Nat.eqb s' s then l else Ev s'.

Definition rstep (st : rst) (f : H2Wire.frame) : option rst :=
  if carries f then
    match absf f with
    | Some xf =>
        match cstep (qrst (rqc st)) xf with
        | Some _ =>
            match qrout hq (rqc st) xf with
            | QOk ro' e' ev _ =>
                Some (RS ro' e' (match ev with Some v => eupd (r_ev st) (xsid xf) (r_ev st (xsid xf) ++ [v]) | None => r_ev st end))
            | QErr _ => None
            end
        | None => None
        end
    | None => None
    end
  else match r_ro st with None => Some st | Some _ => None end.

Fixpoint rrun (st : rst) (fs : list H2Wire.frame) : option rst :=
  match fs with
  | [] => Some st
  | f :: fs' => match rstep st f with Some st' => rrun st' fs' | None => None end
  end.

Definition rinit : rst := RS None (Hpack.hstate0 hp) (fun _ => []).

(** The stream input that a list of decoded events gives. *)
Definition sev (x : sin) (v : dev) : sin :=
  match v with
  | DBlk _ fs => match i_fs x with
                 | None => SIn (i_blk x) (Some fs) (i_data x) (i_tr x)
                 | Some _ => SIn (i_blk x) (i_fs x) (i_data x) (Some fs)
                 end
  | DDat _ d => SIn (i_blk x) (i_fs x) (i_data x ++ [d]) (i_tr x)
  end.

Definition sfold (E : list dev) : sin := fold_left sev E sin0.

Definition fe (x y : sin) : Prop := i_fs x = i_fs y /\ i_data x = i_data y /\ i_tr x = i_tr y.

Definition oro (st : rst) : option nat := match r_ro st with Some (s, _, _) => Some s | None => None end.

(** INV141: the correspondence. *)
Definition RInv (c : Hpack.hstate * (nat -> sin)) (st : rst) : Prop :=
  r_e st = fst c /\ (forall s, fe (snd c s) (sfold (r_ev st s))) /\
  (forall sid es acc, r_ro st = Some (sid, es, acc) -> i_blk (snd c sid) = acc).

(** INV142 *)
Theorem rinit_inv : RInv (in0 hp) rinit.
Proof.
  split; [reflexivity|]. split; [intros s; split; [|split]; reflexivity|]. intros sid es acc E; discriminate E.
Qed.

Lemma sfold_snoc E v : sfold (E ++ [v]) = sev (sfold E) v.
Proof. unfold sfold. rewrite fold_left_app. reflexivity. Qed.

Lemma fe_upd (I : nat -> sin) Ev s x E :
  (forall s', fe (I s') (sfold (Ev s'))) -> fe x (sfold E) ->
  forall s', fe (upd_in I s x s') (sfold (eupd Ev s E s')).
Proof.
  intros F Fx s'. unfold upd_in, eupd. destruct (Nat.eqb s' s); [exact Fx|exact (F s')].
Qed.

Lemma fe_sev x y v : fe x y -> fe (sev x v) (sev y v).
Proof.
  intros (E1 & E2 & E3). destruct v as [es fs|es d]; cbn.
  - rewrite E1. destruct (i_fs y); (split; [|split]); cbn; auto.
  - split; [|split]; cbn; [exact E1|rewrite E2; reflexivity|exact E3].
Qed.

Lemma upd_in_eq (I : nat -> sin) s x : upd_in I s x s = x.
Proof. unfold upd_in. rewrite Nat.eqb_refl. reflexivity. Qed.

Lemma upd_in_neq (I : nat -> sin) s x s' : s' <> s -> upd_in I s x s' = I s'.
Proof. intros N. unfold upd_in. destruct (Nat.eqb_spec s' s); [contradiction|reflexivity]. Qed.

Lemma eupd_eq Ev s l : eupd Ev s l s = l.
Proof. unfold eupd. rewrite Nat.eqb_refl. reflexivity. Qed.

(** The closing of a field block, on both sides. *)
Lemma close_rel h I st s es raw :
  RInv (h, I) st ->
  forall h' I', close_blk hp h I s raw true = Some (h', I') ->
  exists fs, hq h raw = Some (h', fs) /\
    RInv (h', I') (RS None h' (eupd (r_ev st) s (r_ev st s ++ [DBlk es fs]))).
Proof.
  intros (Ee & F & B) h' I' C. unfold close_blk in C. cbn in C.
  destruct (Hpack.hdecode_st hp h raw) as [[fs h1]|] eqn:D; [|discriminate C]. injection C as <- <-.
  exists fs. split; [apply hq_iff; exact D|]. split; [reflexivity|]. split; [|intros sid es' acc E; discriminate E].
  apply fe_upd; [exact F|]. rewrite sfold_snoc.
  destruct (F s) as (E1 & E2 & E3). cbn [fst snd] in E1, E2, E3. unfold sev. rewrite <- E1.
  destruct (i_fs (I s)) eqn:Ei; (split; [|split]); cbn; auto.
Qed.

(** INV143: one accepted frame keeps the correspondence, and ES's step
    exists whenever the concrete step does and the discipline holds. *)
Theorem rinit_step h I st f o' :
  RInv (h, I) st -> dnext (oro st) f = Some o' ->
  forall h' I', in_frame0 hp h I f = Some (h', I') ->
  exists st', rstep st f = Some st' /\ RInv (h', I') st' /\ oro st' = o'.
Proof.
  intros R Dn h' I' Fr. pose proof R as (Ee & F & B).
  unfold dnext in Dn. unfold rstep. destruct (carries f) eqn:Ca.
  2:{ assert (Nh : Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS = false) by (unfold carries in Ca; destruct (Nat.eqb _ H2Wire.FT_HEADERS); [discriminate|reflexivity]).
      assert (Nc : Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION = false)
        by (unfold carries in Ca; rewrite Nh in Ca; destruct (Nat.eqb _ H2Wire.FT_CONTINUATION); [discriminate|reflexivity]).
      assert (Nd : Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA = false)
        by (unfold carries in Ca; rewrite Nh, Nc in Ca; exact Ca).
      unfold in_frame0 in Fr. rewrite Nh, Nc, Nd in Fr. injection Fr as <- <-.
      unfold oro in Dn |- *. destruct (r_ro st) as [[[s es] acc]|] eqn:Ro; [discriminate Dn|]. injection Dn as <-.
      exists st. split; [reflexivity|]. split; [exact R|]. rewrite Ro. reflexivity. }
  destruct (absf f) as [xf|] eqn:Ab; [|discriminate Dn].
  assert (Qr : qrst (rqc st) = cst (oro st)) by (unfold qrst, rqc, oro; cbn; destruct (r_ro st) as [[[]]|]; reflexivity).
  rewrite Qr. destruct (cstep (cst (oro st)) xf) as [c'|] eqn:Cs; [|discriminate Dn]. cbn in Dn. injection Dn as <-.
  pose proof (absf_sid _ _ Ab) as Sx.
  unfold absf in Ab. unfold in_frame0 in Fr.
  destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS) eqn:Th.
  - (* HEADERS *)
    destruct (H2Wire.strip_headers false (H2Wire.f_flags f) (H2Wire.f_payload f)) as [fr|] eqn:Sh; [|discriminate Ab].
    injection Ab as <-. cbn [xk xsid] in *.
    destruct (oro st) as [s0|] eqn:Os; cbn [cst cstep] in Cs; [discriminate Cs|].
    assert (Ro : r_ro st = None) by (unfold oro in Os; destruct (r_ro st) as [[[]]|]; [discriminate|reflexivity]).
    unfold qrout, qnext, rqc. cbn [qro qdst xk]. try rewrite Ro.
    destruct (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS) eqn:Eh.
    + destruct (close_rel h I st (H2Wire.f_sid f) (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_STREAM) fr R h' I' Fr)
        as (fs & Hq & R').
      rewrite Ee. cbn [fst]. rewrite Hq. cbn [xsid]. eexists. split; [reflexivity|]. split; [exact R'|].
      injection Cs as <-. reflexivity.
    + injection Cs as <-. unfold close_blk in Fr. cbn in Fr. injection Fr as <- <-.
      eexists. split; [reflexivity|]. split; [|reflexivity].
      split; [exact Ee|]. split.
      * intros s'. destruct (Nat.eq_dec s' (H2Wire.f_sid f)) as [->|N].
        -- cbn [snd r_ev]. rewrite upd_in_eq. destruct (F (H2Wire.f_sid f)) as (E1 & E2 & E3). cbn [snd] in E1, E2, E3. split; [|split]; cbn; assumption.
        -- cbn [snd r_ev]. rewrite upd_in_neq by exact N. exact (F s').
      * intros sid es acc E. cbn in E. injection E as <- _ <-. cbn [snd]. rewrite upd_in_eq. reflexivity.
  - destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION) eqn:Tc.
    + (* CONTINUATION *)
      injection Ab as <-. cbn [xk xsid] in *.
      destruct (oro st) as [s0|] eqn:Os; unfold cst, cstep in Cs; cbn [xk xsid] in Cs; [|discriminate Cs].
      destruct (Nat.eqb (H2Wire.f_sid f) s0) eqn:Es; [|discriminate Cs]. apply Nat.eqb_eq in Es. subst s0.
      unfold oro in Os. destruct (r_ro st) as [[[s1 es] acc]|] eqn:Ro; [|discriminate Os]. injection Os as Es1. subst s1.
      pose proof (B _ _ _ eq_refl) as Bk. cbn [snd] in Bk.
      unfold qrout, qnext, rqc. cbn [qro qdst xk]. try rewrite Ro. rewrite Bk in Fr.
      destruct (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_HEADERS) eqn:Eh.
      * destruct (close_rel h I st (H2Wire.f_sid f) es (acc ++ H2Wire.f_payload f) R h' I' Fr) as (fs & Hq & R').
        rewrite Ee. cbn [fst]. rewrite Hq. cbn [xsid]. eexists. split; [reflexivity|]. split; [exact R'|].
        injection Cs as <-. reflexivity.
      * injection Cs as <-. unfold close_blk in Fr. cbn in Fr. injection Fr as <- <-.
        eexists. split; [reflexivity|]. split; [|reflexivity].
        split; [exact Ee|]. split.
        -- intros s'. destruct (Nat.eq_dec s' (H2Wire.f_sid f)) as [->|N].
           ++ cbn [snd r_ev]. rewrite upd_in_eq. destruct (F (H2Wire.f_sid f)) as (E1 & E2 & E3). cbn [snd] in E1, E2, E3. split; [|split]; cbn; assumption.
           ++ cbn [snd r_ev]. rewrite upd_in_neq by exact N. exact (F s').
        -- intros sid es' acc' E. cbn in E. injection E as <- _ <-. cbn [snd]. rewrite upd_in_eq. reflexivity.
    + destruct (Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA) eqn:Td; [|discriminate Ab].
      (* DATA *)
      destruct (H2Wire.strip_pad false (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_PADDED) (H2Wire.f_payload f)) as [d|] eqn:Sp;
        [|discriminate Ab].
      injection Ab as <-. cbn [xk xsid] in *.
      destruct (oro st) as [s0|] eqn:Os; cbn [cst cstep] in Cs; [discriminate Cs|]. injection Cs as <-.
      assert (Ro : r_ro st = None) by (unfold oro in Os; destruct (r_ro st) as [[[]]|]; [discriminate|reflexivity]).
      injection Fr as <- <-. unfold qrout, rqc. cbn [xk qdst]. eexists. split; [reflexivity|]. split; [|reflexivity].
      split; [exact Ee|]. split; [|intros sid es acc E; discriminate E].
      apply fe_upd; [exact F|]. rewrite sfold_snoc. exact (fe_sev (I (H2Wire.f_sid f)) _ (DDat (H2Wire.has_flag (H2Wire.f_flags f) H2Wire.FL_END_STREAM) d) (F (H2Wire.f_sid f))).
Qed.

Fixpoint okl (l : list H2Wire.frame) : list (H2Wire.frame * bool) :=
  match l with [] => [] | f :: l' => (f, true) :: okl l' end.

Lemma okl_map (l : list (H2Wire.frame * bool)) : forallb snd l = true -> okl (map fst l) = l.
Proof.
  induction l as [|[f b] l IH]; cbn; [reflexivity|]. intros H. apply andb_true_iff in H as [-> H]. rewrite (IH H). reflexivity.
Qed.

Theorem rrun_rel l : forall c st, RInv c st -> dok (oro st) l = true ->
  forall c', in_run hp c (okl l) = Some c' -> exists st', rrun st l = Some st' /\ RInv c' st'.
Proof.
  induction l as [|f l IH]; intros [h I] st R D c' Er.
  - injection Er as <-. exists st. split; [reflexivity|exact R].
  - cbn [okl in_run fst snd] in Er. rewrite H2Glue.in_frame_true in Er.
    destruct (in_frame0 hp h I f) as [[h1 I1]|] eqn:Fr; [|discriminate Er].
    cbn [dok] in D. destruct (dnext (oro st) f) as [o'|] eqn:Dn; [|discriminate D].
    destruct (rinit_step h I st f o' R Dn h1 I1 Fr) as (st1 & S1 & R1 & O1).
    rewrite <- O1 in D. destruct (IH (h1, I1) st1 R1 D c' Er) as (st' & S' & R').
    exists st'. split; [cbn; rewrite S1; exact S'|exact R'].
Qed.

(** ** INV144: a complete ES message and the concrete input *)
Definition PRel (st : rph * xmsg) (x : sin) : Prop :=
  match fst st with
  | RHead => i_fs x = None /\ i_data x = [] /\ i_tr x = None /\ mbody (snd st) = [] /\ mtrail (snd st) = []
  | RBody => i_fs x = Some (mhead (snd st)) /\ concat (i_data x) = mbody (snd st) /\ i_tr x = None /\ mtrail (snd st) = []
  | RDone => i_fs x = Some (mhead (snd st)) /\ concat (i_data x) = mbody (snd st) /\
             ((i_tr x = None /\ mtrail (snd st) = []) \/ i_tr x = Some (mtrail (snd st)))
  | RBad => True
  end.

Lemma prel_step st x v : PRel st x -> PRel (mev nf st v) (sev x v).
Proof.
  destruct st as [[| | |] m]; cbn [fst snd]; intros P; destruct v as [es fs|es d]; cbn.
  - destruct P as (E1 & E2 & E3 & E4 & E5). rewrite E1. destruct es; cbn; [|split; [|split; [|split]]];
      [split; [reflexivity|split; [rewrite E2; cbn; symmetry; exact E4|left; auto]]|reflexivity|rewrite E2; cbn; symmetry; exact E4|exact E3|exact E5].
  - exact I.
  - destruct P as (E1 & E2 & E3 & E4). destruct (es && negb (existsb (fun p => H2Msg.is_pseudo (fst p)) fs)); cbn; [|exact I].
    rewrite E1. cbn. split; [reflexivity|split; [exact E2|right; reflexivity]].
  - destruct P as (E1 & E2 & E3 & E4). destruct es; cbn; (split; [exact E1|split; [rewrite concat_app, E2; cbn; rewrite app_nil_r; reflexivity|]]);
      [left; auto|split; [exact E3|exact E4]].
  - exact I.
  - exact I.
  - exact I.
  - exact I.
Qed.

Lemma prel_fold E : forall st x, PRel st x -> PRel (mfold nf st E) (fold_left sev E x).
Proof.
  induction E as [|v E IH]; intros st x P; [exact P|]. cbn. apply IH. apply prel_step. exact P.
Qed.

Theorem msg_rel E m : mfold nf s0 E = (RDone, m) ->
  i_fs (sfold E) = Some (mhead m) /\ concat (i_data (sfold E)) = mbody m.
Proof.
  intros M. pose proof (prel_fold E s0 sin0 ltac:(cbn; auto)) as P. unfold sfold. rewrite M in P. cbn in P.
  destruct P as (E1 & E2 & _). auto.
Qed.

Definition emsg (st : rst) (s : nat) : rph * xmsg := mfold nf s0 (r_ev st s).

Theorem b1_msg c st s m : RInv c st -> emsg st s = (RDone, m) ->
  i_fs (snd c s) = Some (mhead m) /\ concat (i_data (snd c s)) = mbody m.
Proof.
  intros (_ & F & _) M. destruct (msg_rel _ _ M) as (E1 & E2). destruct (F s) as (F1 & F2 & _).
  rewrite F1, F2. auto.
Qed.

End Run.

(** ** ES256 on the concrete joint run *)
Section Joint.
Variables (p : H2State.sprofile) (r : H2State.role) (limit : nat) (early : bool).
Variables (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (hp : Hpack.hprofile) (ch : nat -> bool).
Variables (wb : qwrite -> bytes) (mr2 : CompStream.mreader request byte).

Local Abbreviation HR := (HReach p r limit early hostv buffering part hp ch wb mr2).

(** The scope: every frame accepted, every frame inside a unit [glue]
    assembles. *)
Definition Scope (S : hj) : Prop :=
  forallb snd (h_fr S) = true /\ exists us, H2Wire.glue false (map fst (h_fr S)) = H2Wire.GOk us.

Theorem b1_prefix S k : HR S -> Scope S ->
  exists c st, in_run hp (in0 hp) (firstn k (h_fr S)) = Some c /\ rrun hp (rinit hp) (firstn k (map fst (h_fr S))) = Some st /\
    RInv c st.
Proof.
  intros H (Ok & us & G). destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (Ei & _).
  pose proof (glue_dok _ _ _ G) as D.
  rewrite <- (firstn_skipn k (map fst (h_fr S))) in D. apply dok_app in D.
  rewrite <- (firstn_skipn k (h_fr S)) in Ei. rewrite H2Glue.in_run_app2 in Ei.
  destruct (in_run hp (in0 hp) (firstn k (h_fr S))) as [c|] eqn:Ek; [|discriminate Ei].
  assert (Okk : forallb snd (firstn k (h_fr S)) = true).
  { rewrite <- (firstn_skipn k (h_fr S)) in Ok. rewrite forallb_app in Ok. apply andb_true_iff in Ok. tauto. }
  rewrite firstn_map in D. rewrite <- (okl_map _ Okk) in Ek.
  destruct (rrun_rel hp (map fst (firstn k (h_fr S))) (in0 hp) (rinit hp) (rinit_inv hp) D c Ek) as (st & Rr & R).
  exists c, st. split; [first [reflexivity|exact Ek]|]. split; [rewrite firstn_map; exact Rr|exact R].
Qed.

Theorem b1_run S : HR S -> Scope S ->
  exists st, rrun hp (rinit hp) (map fst (h_fr S)) = Some st /\ RInv (h_hp S, h_in S) st.
Proof.
  intros H Sc. destruct (b1_prefix S (length (h_fr S)) H Sc) as (c & st & Ec & Rr & R).
  destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (Ei & _).
  rewrite firstn_all in Ec. rewrite Ei in Ec. injection Ec as <-.
  rewrite <- (length_map fst (h_fr S)), firstn_all in Rr. exists st. auto.
Qed.

(** At every commit: the logged input is the concrete input of a prefix,
    and ES's receiver on that prefix relates to it. *)
Theorem b1_log S i s x : HR S -> Scope S -> nth_error (h_log S) i = Some (s, x) ->
  exists k st, k <= length (h_fr S) /\ rrun hp (rinit hp) (firstn k (map fst (h_fr S))) = Some st /\
    fe x (sfold (r_ev st s)) /\
    forall m, emsg st s = (RDone, m) -> i_fs x = Some (mhead m) /\ concat (i_data x) = mbody m.
Proof.
  intros H Sc El. destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (_ & _ & _ & Lg).
  destruct (Lg i s x El) as (k & hst & I & Lk & Ek & ->).
  destruct (b1_prefix S k H Sc) as (c & st & Ec & Rr & R). rewrite Ek in Ec. injection Ec as <-.
  exists k, st. split; [exact Lk|]. split; [exact Rr|]. split; [exact (proj1 (proj2 R) s)|].
  intros m M. exact (b1_msg _ _ s m R M).
Qed.

(** The final HPACK state. *)
Theorem b1_hpack S : HR S -> Scope S ->
  exists st, rrun hp (rinit hp) (map fst (h_fr S)) = Some st /\ r_e st = h_hp S.
Proof. intros H Sc. destruct (b1_run S H Sc) as (st & Rr & R). exists st. split; [exact Rr|exact (proj1 R)]. Qed.

End Joint.

(** ** B1 is a renaming of streams, not the identity *)
Definition f_first3 : H2Wire.frame := H2Run.f_req3.

Theorem sid_sep :
  (exists c', H2State.conn_recv H2State.p_lenient H2State.RServer 100 H2State.conn0 f_first3 = H2State.CStepOk c' /\
     H2Wire.f_sid f_first3 = 3) /\
  (forall (Q R : Type) lim (s s' : mst Q) (l : lbl Q R) g k sl,
     @mstep Q R lim s (MStart g k) = Some (s', l) -> nth_error (mslots s) k = Some sl ->
     In ((k, sgen sl, 2 * snext sl + 1), ECreate) (lfx l)).
Proof.
  split.
  - eexists. split; [vm_compute; reflexivity|reflexivity].
  - intros Q R lim s s' l g k sl M Es. cbn in M. rewrite Es in M.
    destruct (_ && _ && _ && _); [|discriminate M]. injection M as _ <-. left; reflexivity.
Qed.
