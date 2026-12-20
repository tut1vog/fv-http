(** * Online decoding and chunk invariance (IL21–IL30)

    Nothing here is about HTTP; codes, encodings and observations are
    those of [ILCode].

    - IL21 model.  An online decoder ([odec]) has a state type, an
      initial state and a step on one symbol with three distinct
      outcomes ([ores]): [RNeed] (keep reading), [RCommit v] (an
      observation is committed, irrevocably, and the decoder continues
      in a new state), [RReject] (the connection is refused; nothing more
      is ever committed).  There is no end-of-input signal: a decoder
      cannot wait for EOF, it can only commit inside a step.
    - IL22 execution.  [run] feeds a list of symbols; [feed] continues a
      run with one more chunk, [run_chunks] feeds a list of chunks,
      [run_bytes] one symbol per chunk.
    - IL23 chunk invariance ([chunk_invariance], [bytes_invariance]):
      any chunking, empty chunks included, gives the same committed
      observations and the same final status (state or rejection), as
      an equality.  It is proved from [run_app] by induction, not put
      into the definitions.
    - IL24 output monotonicity ([output_monotone]): more input never
      withdraws a commitment; rejection is absorbing ([reject_absorbing]).
    - Online realizability ([OnlineRealizes]) of a language [L]:
      completeness with zero lookahead (a codeword alone commits exactly
      its observation and returns to the initial state), no early commit
      on a proper prefix of a codeword, and soundness on every input,
      in the language or not (every committed observation sequence is
      that of codewords lying, in order, at the start of the input).
    - IL25–IL26: [online_seq] (every sequence of codewords is read in
      full, no lookahead), [online_sound_prefix].
    - IL27–IL28: [odec_of] builds an online decoder from an exact table
      and an extension test; [tbl_odec_realizes] with any exact table
      (never rejects), [fin_odec_realizes] for a finite prefix code
      (rejects as soon as no codeword can follow).  Buffers are
      unbounded; resources are IL-III-B.
    - IL29: [online_offline] turns an online decoder into an offline one
      ([ILCode.Realizes]); [online_code] gives the three code properties.
    - IL30: [finite_online_char]: for a finite language, online
      realizable iff non-empty, prefix-free and coherent iff offline
      realizable ([finite_online_offline]).  For infinite languages the
      table construction is sufficient; necessity is open, as in IL-II. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import ILCode.
Import ListNotations.

Section Online.
  Variables (A V W : Type) (enc : W -> list A) (view : W -> V).

  (** ** IL21: the model *)

  Inductive ores (S : Type) : Type :=
  | RNeed (s : S)
  | RCommit (v : V) (s : S)
  | RReject.
  Arguments RNeed {S}.
  Arguments RCommit {S}.
  Arguments RReject {S}.

  Record odec := mkOdec { ost : Type; oinit : ost; ostep : ost -> A -> ores ost }.

  Inductive status (S : Type) : Type := SRun (s : S) | SRej.
  Arguments SRun {S}.
  Arguments SRej {S}.

  (** ** IL22: execution *)

  Fixpoint run (D : odec) (s : ost D) (x : list A) : list V * status (ost D) :=
    match x with
    | [] => ([], SRun s)
    | a :: x' =>
        match ostep D s a with
        | RNeed s' => run D s' x'
        | RCommit v s' => let '(o, st) := run D s' x' in (v :: o, st)
        | RReject => ([], SRej)
        end
    end.

  (** Continue a run with one more chunk. *)
  Definition feed (D : odec) (r : list V * status (ost D)) (c : list A) : list V * status (ost D) :=
    match r with
    | (o, SRun s) => let '(o', st) := run D s c in (o ++ o', st)
    | (o, SRej) => (o, SRej)
    end.

  Definition run_chunks (D : odec) (s : ost D) (cs : list (list A)) : list V * status (ost D) :=
    fold_left (feed D) cs ([], SRun s).

  Definition run_bytes (D : odec) (s : ost D) (x : list A) : list V * status (ost D) :=
    run_chunks D s (map (fun a => [a]) x).

  (** ** IL23: chunk invariance *)

  Lemma run_app D : forall x s y, run D s (x ++ y) = feed D (run D s x) y.
  Proof.
    induction x as [|a x IH]; intros s y.
    - cbn. destruct (run D s y) as [o st]. reflexivity.
    - cbn. destruct (ostep D s a) as [s'|v s'|].
      + apply IH.
      + rewrite IH. destruct (run D s' x) as [o [s''|]]; cbn.
        * destruct (run D s'' y) as [o' st]. reflexivity.
        * reflexivity.
      + reflexivity.
  Qed.

  Lemma feed_app D r x y : feed D (feed D r x) y = feed D r (x ++ y).
  Proof.
    destruct r as [o [s|]]; cbn; [|reflexivity].
    rewrite run_app. destruct (run D s x) as [o1 [s1|]]; cbn.
    - destruct (run D s1 y) as [o2 st]. rewrite app_assoc. reflexivity.
    - reflexivity.
  Qed.

  Lemma feed_nil D r : feed D r [] = r.
  Proof. destruct r as [o [s|]]; cbn; [rewrite app_nil_r|]; reflexivity. Qed.

  Lemma fold_feed D cs : forall r, fold_left (feed D) cs r = feed D r (concat cs).
  Proof.
    induction cs as [|c cs IH]; intros r; cbn; [symmetry; apply feed_nil|].
    rewrite IH, feed_app. reflexivity.
  Qed.

  (** Any chunking, empty chunks and any cut points included, gives the
      same commitments and the same final status as the whole input. *)
  Theorem chunk_invariance D s cs : run_chunks D s cs = run D s (concat cs).
  Proof.
    unfold run_chunks. rewrite fold_feed. cbn. destruct (run D s (concat cs)). reflexivity.
  Qed.

  Corollary bytes_invariance D s x : run_bytes D s x = run D s x.
  Proof.
    unfold run_bytes. rewrite chunk_invariance. f_equal.
    induction x as [|a x IH]; [reflexivity|]. cbn. f_equal. exact IH.
  Qed.

  (** Two chunkings of the same input agree. *)
  Corollary chunkings_agree D s cs1 cs2 : concat cs1 = concat cs2 -> run_chunks D s cs1 = run_chunks D s cs2.
  Proof. intros E. rewrite !chunk_invariance, E. reflexivity. Qed.

  (** ** IL24: output monotonicity *)

  Definition oprefix (o1 o2 : list V) : Prop := exists o, o2 = o1 ++ o.

  Theorem output_monotone D s x y : oprefix (fst (run D s x)) (fst (run D s (x ++ y))).
  Proof.
    rewrite run_app. destruct (run D s x) as [o [s'|]]; cbn.
    - destruct (run D s' y) as [o' st]. exists o'. reflexivity.
    - exists []. rewrite app_nil_r. reflexivity.
  Qed.

  Theorem reject_absorbing D s x y o : run D s x = (o, SRej) -> run D s (x ++ y) = (o, SRej).
  Proof. intros E. rewrite run_app, E. reflexivity. Qed.

  (** ** Online realizability *)

  Definition OnlineRealizes (D : odec) (L : W -> Prop) : Prop :=
    (* completeness, zero lookahead: a codeword alone commits its
       observation and the decoder is back in its initial state *)
    (forall w, L w -> run D (oinit D) (enc w) = ([view w], SRun (oinit D))) /\
    (* no early commit *)
    (forall w p q, L w -> enc w = p ++ q -> q <> [] -> fst (run D (oinit D) p) = []) /\
    (* soundness on every input: what is committed is the observations
       of codewords lying, in order, at the start of the input *)
    (forall x, exists ws z, Forall L ws /\ map view ws = fst (run D (oinit D) x) /\ x = encs enc ws ++ z).

  (** ** IL25–IL26 *)

  Theorem online_seq D L : OnlineRealizes D L ->
    forall ws, Forall L ws -> run D (oinit D) (encs enc ws) = (map view ws, SRun (oinit D)).
  Proof.
    intros (Hc & _ & _) ws F. induction F as [|w ws Hw F IH]; [reflexivity|].
    change (encs enc (w :: ws)) with (enc w ++ encs enc ws). rewrite run_app, (Hc w Hw). cbn.
    rewrite IH. reflexivity.
  Qed.

  (** A codeword is committed exactly when its last symbol arrives. *)
  Theorem online_boundary D L w : OnlineRealizes D L -> L w ->
    forall p q, enc w = p ++ q -> (q = [] -> fst (run D (oinit D) p) = [view w]) /\ (q <> [] -> fst (run D (oinit D) p) = []).
  Proof.
    intros (Hc & Hn & _) Hw p q E. split.
    - intros ->. rewrite app_nil_r in E. rewrite <- E, (Hc w Hw). reflexivity.
    - intros Hq. exact (Hn w p q Hw E Hq).
  Qed.

  Theorem online_sound_prefix D L x : OnlineRealizes D L ->
    exists ws z, Forall L ws /\ map view ws = fst (run D (oinit D) x) /\ x = encs enc ws ++ z.
  Proof. intros (_ & _ & Hs). apply Hs. Qed.

  (** ** IL29: online to offline *)

  Fixpoint first_commit (D : odec) (s : ost D) (x : list A) : option (V * list A) :=
    match x with
    | [] => None
    | a :: x' =>
        match ostep D s a with
        | RNeed s' => first_commit D s' x'
        | RCommit v _ => Some (v, x')
        | RReject => None
        end
    end.

  Definition offline_of (D : odec) : dec A V := first_commit D (oinit D).

  Lemma first_commit_silent D : forall p s s' z,
    run D s p = ([], SRun s') -> first_commit D s (p ++ z) = first_commit D s' z.
  Proof.
    induction p as [|a p IH]; intros s s' z E.
    - cbn in E. injection E as ->. reflexivity.
    - cbn in E |- *. destruct (ostep D s a) as [s1|v s1|]; [apply IH, E| |discriminate].
      destruct (run D s1 p). discriminate.
  Qed.

  Theorem online_offline D L : OnlineRealizes D L -> Realizes enc view (offline_of D) L.
  Proof.
    intros H. pose proof H as (Hc & Hn & _). split; [reflexivity|].
    intros w Hw y. unfold offline_of.
    assert (Hne : enc w <> []) by (intros E; specialize (Hc w Hw); rewrite E in Hc; discriminate Hc).
    destruct (exists_last Hne) as (p & a & Ew).
    assert (Hp : fst (run D (oinit D) p) = []) by (apply (Hn w p [a] Hw Ew); discriminate).
    pose proof (Hc w Hw) as Hfull. rewrite Ew, run_app in Hfull.
    destruct (run D (oinit D) p) as [o [s'|]] eqn:Rp; cbn in Hp; subst o; cbn in Hfull; [|discriminate].
    rewrite Ew, <- app_assoc. cbn [app]. rewrite (first_commit_silent D p (oinit D) s' (a :: y) Rp). cbn.
    destruct (ostep D s' a) as [s1|v s1|]; cbn in Hfull; try discriminate.
    injection Hfull as -> _. reflexivity.
  Qed.

  Corollary online_code D L : OnlineRealizes D L -> NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L.
  Proof. intros H. apply (realizes_code A V W enc view (offline_of D) L), online_offline, H. Qed.

  (** ** IL27–IL28: construction *)

  Variable eqA : forall a b : A, {a = b} + {a <> b}.

  (** State: the symbols read since the last commitment.  On each symbol,
      commit if the buffer is a codeword the table knows, reject if no
      codeword can extend it, otherwise keep reading. *)
  Definition odec_of (tbl : list A -> option V) (ext : list A -> bool) : odec :=
    mkOdec (list A) [] (fun buf a =>
      let b := buf ++ [a] in
      match tbl b with
      | Some v => RCommit v []
      | None => if ext b then RNeed b else RReject
      end).

  (** No false rejection: [ext] holds on every proper prefix of a codeword. *)
  Definition ExtOk (L : W -> Prop) (ext : list A -> bool) : Prop :=
    forall w p q, L w -> enc w = p ++ q -> q <> [] -> ext p = true.

  (** On a codeword, from a buffer [buf] that is a prefix of it. *)
  Lemma odec_codeword L tbl ext w :
    NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> ExactTable A V W enc view L tbl -> ExtOk L ext -> L w ->
    forall q buf, enc w = buf ++ q -> q <> [] ->
      run (odec_of tbl ext) buf q = ([view w], SRun []).
  Proof.
    intros Hne Hpf Hco Ht He Hw. induction q as [|a q IH]; intros buf E Hq; [congruence|].
    cbn. destruct (tbl (buf ++ [a])) as [v|] eqn:T.
    - apply Ht in T as (w' & Hw' & E' & <-).
      assert (Hq' : q = []).
      { apply (Hpf w' w q Hw' Hw). rewrite E', E, <- app_assoc. reflexivity. }
      subst q. cbn. f_equal. f_equal. apply Hco; [exact Hw'|exact Hw|rewrite E', E; reflexivity].
    - destruct q as [|a' q'].
      + exfalso. assert (T' : tbl (buf ++ [a]) = Some (view w)) by (apply Ht; exists w; auto). congruence.
      + rewrite (He w (buf ++ [a]) (a' :: q') Hw ltac:(rewrite E, <- app_assoc; reflexivity) ltac:(discriminate)).
        apply IH; [rewrite E, <- app_assoc; reflexivity|discriminate].
  Qed.

  (** The invariant: the buffer and the input together start with the
      committed codewords. *)
  Lemma odec_sound_gen L tbl ext : ExactTable A V W enc view L tbl ->
    forall x buf, exists ws z, Forall L ws /\ map view ws = fst (run (odec_of tbl ext) buf x) /\
      (ws = [] \/ buf ++ x = encs enc ws ++ z).
  Proof.
    intros Ht. induction x as [|a x IH]; intros buf.
    - exists [], []. cbn. auto.
    - cbn. destruct (tbl (buf ++ [a])) as [v|] eqn:T.
      + apply Ht in T as (w & Hw & E & <-).
        destruct (IH []) as (ws & z & F & Ev & Ex).
        destruct (run (odec_of tbl ext) [] x) as [o st] eqn:R. cbn in Ev |- *.
        destruct Ex as [->|Ex].
        * exists [w], x. split; [repeat constructor; exact Hw|]. split; [cbn in Ev |- *; rewrite <- Ev; reflexivity|].
          right. change (encs enc [w]) with (enc w ++ []). rewrite app_nil_r, E, <- app_assoc. reflexivity.
        * exists (w :: ws), z. split; [constructor; assumption|]. split; [cbn; f_equal; exact Ev|].
          right. change (encs enc (w :: ws)) with (enc w ++ encs enc ws).
          rewrite E. cbn in Ex. rewrite Ex, <- !app_assoc. reflexivity.
      + destruct (ext (buf ++ [a])).
        * destruct (IH (buf ++ [a])) as (ws & z & F & Ev & Ex). exists ws, z. split; [exact F|]. split; [exact Ev|].
          rewrite <- app_assoc in Ex. exact Ex.
        * exists [], []. cbn. auto.
  Qed.

  Theorem odec_realizes L tbl ext :
    NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> ExactTable A V W enc view L tbl -> ExtOk L ext ->
    OnlineRealizes (odec_of tbl ext) L.
  Proof.
    intros Hne Hpf Hco Ht He. split; [|split].
    - intros w Hw. apply (odec_codeword L tbl ext w Hne Hpf Hco Ht He Hw (enc w) []); [reflexivity|apply Hne, Hw].
    - intros w p q Hw E Hq. change (oinit (odec_of tbl ext)) with (@nil A).
      (* reading [p] from [] commits nothing: run the codeword in two parts *)
      pose proof (odec_codeword L tbl ext w Hne Hpf Hco Ht He Hw (enc w) [] eq_refl (Hne w Hw)) as Full.
      rewrite E, run_app in Full.
      destruct (run (odec_of tbl ext) [] p) as [o [s|]] eqn:R; cbn in Full |- *.
      + destruct (run (odec_of tbl ext) s q) as [o' st] eqn:R'. injection Full as Eo _.
        destruct o as [|v o]; [reflexivity|]. exfalso.
        (* a commitment inside [p]: by soundness it is a codeword that is a
           prefix of [p], hence a proper prefix of [enc w] *)
        destruct (odec_sound_gen L tbl ext Ht p []) as (ws & z & F & Ev & [->|Ex]); rewrite R in Ev; cbn in Ev; [discriminate|].
        destruct ws as [|w' ws]; [discriminate|]. inversion F as [|? ? Hw' _]; subst.
        change (encs enc (w' :: ws)) with (enc w' ++ encs enc ws) in Ex. cbn in Ex.
        assert (Hnil : encs enc ws ++ z ++ q = []).
        { apply (Hpf w' w); [exact Hw'|exact Hw|]. rewrite E, Ex, <- !app_assoc. reflexivity. }
        apply app_eq_nil in Hnil as [_ Hnil]. apply app_eq_nil in Hnil as [_ Hnil]. exact (Hq Hnil).
      + discriminate.
    - intros x. destruct (odec_sound_gen L tbl ext Ht x []) as (ws & z & F & Ev & [->|Ex]).
      + exists [], x. auto.
      + exists ws, z. auto.
  Qed.

  (** IL28: any exact table, never rejecting. *)
  Corollary tbl_odec_realizes L tbl :
    NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> ExactTable A V W enc view L tbl ->
    OnlineRealizes (odec_of tbl (fun _ => true)) L.
  Proof. intros H1 H2 H3 H4. apply odec_realizes; auto. intros w p q _ _ _. reflexivity. Qed.

  (** IL27: a finite language given as a list.  The table finds a
      codeword equal to the buffer; the extension test asks whether the
      buffer is a prefix of some codeword, so the decoder rejects as soon
      as nothing in the code can follow. *)
  Fixpoint ftbl (ws : list W) (x : list A) : option V :=
    match ws with
    | [] => None
    | w :: ws' => match cstrip A eqA (enc w) x with Some [] => Some (view w) | _ => ftbl ws' x end
    end.

  Definition fext (ws : list W) (p : list A) : bool :=
    existsb (fun w => match cstrip A eqA p (enc w) with Some _ => true | None => false end) ws.

  Lemma cstrip_exact p x : cstrip A eqA p x = Some [] <-> x = p.
  Proof.
    split.
    - intros E. apply (cstrip_some A eqA) in E. rewrite app_nil_r in E. exact E.
    - intros ->. rewrite <- (app_nil_r p) at 2. apply cstrip_app.
  Qed.

  Lemma ftbl_exact ws : Coherent enc view (fun w => In w ws) -> ExactTable A V W enc view (fun w => In w ws) (ftbl ws).
  Proof.
    intros Hco x v.
    assert (Gen : forall ws0, (forall w, In w ws0 -> In w ws) ->
      (ftbl ws0 x = Some v <-> exists w, In w ws0 /\ enc w = x /\ view w = v)).
    { induction ws0 as [|w0 ws0 IH]; intros Sub.
      - cbn. split; [discriminate|intros (w & [] & _)].
      - cbn. specialize (IH (fun w I => Sub w (or_intror I))).
        destruct (cstrip A eqA (enc w0) x) as [[|b r]|] eqn:S.
        + apply cstrip_exact in S. split.
          * intros E. injection E as <-. exists w0. auto.
          * intros (w & [<-|I] & E1 & <-); [reflexivity|].
            f_equal. apply Hco; [apply Sub; left; reflexivity|apply Sub; right; exact I|congruence].
        + rewrite IH. split; intros (w & I & E1 & E2).
          * exists w. auto.
          * destruct I as [E0|I]; [|exists w; auto]. subst w0.
            exfalso. rewrite <- E1 in S. pose proof (cstrip_exact (enc w) (enc w)) as [_ K].
            rewrite K in S by reflexivity. discriminate.
        + rewrite IH. split; intros (w & I & E1 & E2).
          * exists w. auto.
          * destruct I as [E0|I]; [|exists w; auto]. subst w0.
            exfalso. rewrite <- E1 in S. pose proof (cstrip_exact (enc w) (enc w)) as [_ K].
            rewrite K in S by reflexivity. discriminate. }
    apply Gen. auto.
  Qed.

  Lemma fext_ok ws : ExtOk (fun w => In w ws) (fext ws).
  Proof.
    intros w p q I E _. unfold fext. apply existsb_exists. exists w. split; [exact I|].
    rewrite E, cstrip_app. reflexivity.
  Qed.

  (** [fext] rejects exactly when no codeword extends the buffer. *)
  Lemma fext_exact ws p : fext ws p = true <-> exists w q, In w ws /\ enc w = p ++ q.
  Proof.
    unfold fext. rewrite existsb_exists. split.
    - intros (w & I & H). destruct (cstrip A eqA p (enc w)) as [q|] eqn:S; [|discriminate].
      exists w, q. split; [exact I|]. apply (cstrip_some A eqA), S.
    - intros (w & q & I & E). exists w. split; [exact I|]. rewrite E, cstrip_app. reflexivity.
  Qed.

  Definition fin_odec (ws : list W) : odec := odec_of (ftbl ws) (fext ws).

  Theorem fin_odec_realizes ws :
    let L := fun w => In w ws in
    NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> OnlineRealizes (fin_odec ws) L.
  Proof.
    intros L H1 H2 H3. apply odec_realizes; auto; [apply ftbl_exact, H3|apply fext_ok].
  Qed.

  (** ** IL30: characterization *)

  Theorem finite_online_char ws :
    let L := fun w => In w ws in
    (exists D, OnlineRealizes D L) <-> NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L.
  Proof.
    intros L. split.
    - intros (D & H). apply (online_code D L H).
    - intros (H1 & H2 & H3). exists (fin_odec ws). apply fin_odec_realizes; assumption.
  Qed.

  Corollary finite_online_offline ws :
    let L := fun w => In w ws in
    (exists D, OnlineRealizes D L) <-> (exists D, Realizes enc view D L).
  Proof.
    intros L. pose proof (finite_online_char ws) as H1. pose proof (finite_char A V W enc view eqA ws) as H2.
    cbv zeta in H1, H2. split; intros H; [apply H2, H1, H|apply H1, H2, H].
  Qed.

  (** Any language: online realizability gives the code properties; an
      exact table gives an online decoder. *)
  Theorem online_table_char L :
    ((exists D, OnlineRealizes D L) -> NonEmpty enc L /\ PrefixFree enc L /\ Coherent enc view L) /\
    (forall tbl, NonEmpty enc L -> PrefixFree enc L -> Coherent enc view L -> ExactTable A V W enc view L tbl ->
       exists D, OnlineRealizes D L).
  Proof.
    split.
    - intros (D & H). apply (online_code D L H).
    - intros tbl H1 H2 H3 H4. exists (odec_of tbl (fun _ => true)). apply tbl_odec_realizes; assumption.
  Qed.
End Online.
