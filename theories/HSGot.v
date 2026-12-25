(** * HS-IV-L D: the recording invariant, strengthened to [rsp_sim]

    [HFMulti.conn_responses] associates responses by position, but the
    relation it carries is [HFDuplex.SentAs], which lets the body be cut
    short and says nothing about trailers.  The cross review asked for
    the same statement with [Response.rsp_sim], whose body is equal.

    The witness is already in HF: [HFMulti.read_case] hands out an
    [RspOctets] for the octets the client consumed in every case but a
    final read that closes the connection or switches protocol, and
    [HFDuplex.front_read] turns that witness into [rsp_sim].  Those two
    excluded cases leave the client unable to read again ([MClosed],
    [MSwitched]), which is why [reads] appears in the hypotheses: it is
    inherited backwards along a run ([reads_run]), so a state that still
    reads was never reached through one of them. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSRead HSPipe HSTrack HSChain HSAttrib HSPartial HFDuplexEx HFMultiEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS245: a client that still reads has always read

    Every step whose result is in [MSend] or [MQuiet] either keeps the
    mode it found or requires that mode of its own starting state. *)
Lemma reads_back c k k' : KStep c k k' -> reads k' -> reads k.
Proof.
  destruct 1 as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - intros X; exact X.
  - intros X; exact X.
  - intros _. left. exact M0.
  - intros _. exact Rd.
  - intros _. exact Rd.
  - intros _. exact Rd.
  - intros _. exact Rd.
  - intros _. exact Rd.
  - intros _. left. exact M0.
  - intros [X|X]; discriminate X.
Qed.

Lemma reads_run c k k' : KRun c k k' -> reads k' -> reads k.
Proof. induction 1 as [|k1 k2 _ IH S1]; [intros X; exact X|intros Rd; exact (IH (reads_back _ _ _ S1 Rd))]. Qed.

Lemma jreads_back c d b b' : JStep c d b b' -> reads (fst b') -> reads (fst b).
Proof. destruct 1 as [k k' s H B F|k s s' H B F]; cbn [fst]; [exact (reads_back _ _ _ H)|intros X; exact X]. Qed.

(** ** HS261, HS262: a weaker condition than [HFClientConn.reads]

    [reads] excluded every final read that closes the connection or
    switches protocol.  [HFMulti.final_case] shows that is coarser than
    the facts warrant: its left branch carries an [RspOctets] witness and
    says nothing about how the client ended the exchange, and only its
    right branch -- a response delimited by the close itself -- has none.
    A close-delimited read forces [MClosed], so excluding that one branch
    needs no more than the client not having closed. *)
Definition opens (k : cconn) : Prop := c_mode k <> MClosed.

Lemma reads_opens k : reads k -> opens k.
Proof. intros [E|E] X; rewrite E in X; discriminate X. Qed.

Lemma opens_back c k k' : KStep c k k' -> opens k' -> opens k.
Proof.
  destruct 1 as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - intros X; exact X.
  - intros X; exact X.
  - intros _. unfold opens. rewrite M0. discriminate.
  - intros _. exact (reads_opens _ Rd).
  - intros _. exact (reads_opens _ Rd).
  - intros _. exact (reads_opens _ Rd).
  - intros _. exact (reads_opens _ Rd).
  - intros _. exact (reads_opens _ Rd).
  - intros _. unfold opens. rewrite M0. discriminate.
  - unfold opens. cbn [c_mode]. intros X. destruct (X eq_refl).
Qed.

Lemma opens_run c k k' : KRun c k k' -> opens k' -> opens k.
Proof. induction 1 as [|k1 k2 _ IH S1]; [intros X; exact X|intros Op; exact (IH (opens_back _ _ _ S1 Op))]. Qed.

Lemma jopens_back c d b b' : JStep c d b b' -> opens (fst b') -> opens (fst b).
Proof. destruct 1 as [k k' s H B F|k s s' H B F]; cbn [fst]; [exact (opens_back _ _ _ H)|intros X; exact X]. Qed.

(** HS-F126: weaker still.  By [HFClientRead.client_reads] a read
    delimited by the close needs [EFin], so a client that has not seen
    the end cannot have read one — whatever it then does with its own
    side.  [byclose_read_fin] below turns that into the fact the step
    needs, reading the contradiction out of [HFClientRead.byclose_only]
    exactly as [HFDuplex.cut_read] does.  So the condition to carry is
    the disjunction: the client has not closed its own side, **or** it
    has not seen the end. *)
Definition live (k : cconn) : Prop := opens k \/ c_end k <> EFin.

Lemma opens_live k : opens k -> live k.
Proof. intros Op. left. exact Op. Qed.

Lemma reads_live k : reads k -> live k.
Proof. intros Rd. exact (opens_live _ (reads_opens _ Rd)). Qed.

(** Where the server's group is delimited by the close, the client that
    read it had seen the end. *)
Lemma byclose_read_fin ro e m xs b r r' x' ck : ByClose rstrict m (xs ++ b) r ->
  ClientSays ro e m xs (CRead r' x' ck) -> e = EFin.
Proof.
  intros B H. destruct (client_reads _ _ _ _ _ _ _ H) as [(u & -> & W)|(E & _)]; [|exact E].
  destruct (byclose_only _ _ _ _ _ _ (byclose_mono _ _ _ B)
    (eq_ind _ (fun z => Resp rlenient false m z _ _ _) (proj2 (W false) (x' ++ b)) _ (app_assoc _ _ _))).
Qed.

Lemma live_back c k k' : KStep c k k' -> live k' -> live k.
Proof.
  destruct 1 as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - intros _. left. exact M0.
  - intros _. right. rewrite E0. discriminate.
  - intros _. exact (reads_live _ (or_introl M0)).
  - intros _. exact (reads_live _ Rd).
  - intros _. exact (reads_live _ Rd).
  - intros _. exact (reads_live _ Rd).
  - intros _. exact (reads_live _ Rd).
  - intros _. exact (reads_live _ Rd).
  - intros _. unfold live, opens. rewrite M0. left. discriminate.
  - intros [X|X]; [destruct (X eq_refl)|right; exact X].
Qed.

Lemma live_run c k k' : KRun c k k' -> live k' -> live k.
Proof. induction 1 as [|k1 k2 _ IH S1]; [intros X; exact X|intros Lv; exact (IH (live_back _ _ _ S1 Lv))]. Qed.

Lemma jlive_back c d b b' : JStep c d b b' -> live (fst b') -> live (fst b).
Proof. destruct 1 as [k k' s H B F|k s s' H B F]; cbn [fst]; [exact (live_back _ _ _ H)|intros X; exact X]. Qed.

(** ** The recording invariant over an arbitrary relation

    [HFMulti.GI] with the relation left open: the proofs of its two
    structural lemmas never look at it. *)
Section Rel.
Variable R : response -> response -> Prop.

Definition GIR (said : list (list response)) (got : list (nat * response)) (owner : nat) : Prop :=
  forall i, got_of i got <> [] \/ i < owner -> exists ws, nth_error said i = Some ws /\
    Forall2 R (firstn (length (got_of i got)) ws) (got_of i got) /\ (i < owner -> length (got_of i got) = length ws).

Lemma gir_fresh : GIR (vgroups sfresh) (c_got cfresh) (c_owner cfresh).
Proof. intros i [N|N]; [destruct N; reflexivity|cbn in N; lia]. Qed.

Lemma gir_prefix said got j ws : GIR said got j -> nth_error said j = Some ws -> Forall2 R (firstn (length (got_of j got)) ws) (got_of j got).
Proof.
  intros G W. destruct (got_of j got) as [|a l] eqn:E; [constructor|]. assert (Ne : got_of j got <> []) by (rewrite E; discriminate).
  destruct (G j (or_introl Ne)) as (ws' & W' & F & _). rewrite W in W'. injection W' as <-. rewrite E in F. exact F.
Qed.

Lemma gir_add said got j ws r t r' (fin : bool) : GIR said got j -> (forall i x, In (i, x) got -> i <= j) -> nth_error said j = Some ws ->
  ws = firstn (length (got_of j got)) ws ++ r :: t -> R r r' -> (fin = true -> t = []) -> GIR said (got ++ [(j, r')]) (if fin then S j else j).
Proof.
  intros G O W E V T i Hi. rewrite got_of_snoc in *. destruct (Nat.eqb_spec j i) as [Ej|N]; [subst i|].
  - pose proof (gir_prefix _ _ _ _ G W) as F0. pose proof (Forall2_length F0) as L0. exists ws. split; [exact W|]. rewrite length_app. cbn [length].
    replace (length (got_of j got) + 1) with (S (length (got_of j got))) by lia. rewrite (firstn_next _ _ _ _ L0 E). split; [apply Forall2_app; [exact F0|constructor; [exact V|constructor]]|].
    intros X. destruct fin; [|lia]. rewrite (T eq_refl) in E. apply (f_equal (@length _)) in E. rewrite length_app, L0 in E. cbn in E. lia.
  - rewrite app_nil_r in *. assert (Hi' : got_of i got <> [] \/ i < j) by (destruct fin; destruct Hi; [auto|right; lia|auto|right; lia]).
    destruct (G i Hi') as (ws' & W' & F & L). exists ws'. split; [exact W'|]. split; [exact F|]. intros X. apply L. destruct fin; [|exact X].
    destruct (Nat.eq_dec i j); [congruence|]. destruct Hi as [Hi|Hi]; [|lia]. destruct (got_of i got) as [|x l] eqn:Eg; [contradiction|].
    assert (I0 : In x (got_of i got)) by (rewrite Eg; left; reflexivity). apply in_got_of in I0. specialize (O _ _ I0). lia.
Qed.

Lemma gir_grows said said' got owner : Grows said said' -> GIR said got owner -> GIR said' got owner.
Proof. intros G H i Hi. destruct (H i Hi) as (ws & W & F & L). exists ws. split; [exact (grows_nth _ _ _ _ G W)|split; [exact F|exact L]]. Qed.

End Rel.

(** ** HS248: the strengthened invariant *)
Definition SimInv (k : cconn) (s : sconn) : Prop := GIR rsp_sim (vgroups s) (c_got k) (c_owner k).

(** HF-R4: a server step adds a group or more of the last one
    ([HFMulti.VExt]), past the client's place. *)
Lemma sim_server_step c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> MInv k s -> SimInv k s -> SimInv k s'.
Proof.
  intros R H M G. unfold SimInv in *. destruct (sstep_vext _ _ _ _ _ R H M) as [E|[(ws & E & O)|(l & ws & ws' & E1 & E2 & O)]].
  - rewrite E. exact G.
  - (* HF-R4: a group appended *)
    rewrite E. intros i Hi. destruct (G i Hi) as (v & W & F & L). exists v. rewrite nth_error_app1 by (apply nth_error_Some; congruence). auto.
  - (* HF-R4: the last group extended, at or after the owner *)
    rewrite E2. rewrite E1 in G. intros i Hi. destruct (G i Hi) as (v & W & F & L). destruct (Nat.lt_ge_cases i (length l)) as [Lt|Ge].
    + exists v. rewrite nth_error_app1 in * by exact Lt. auto.
    + assert (Ei : i = length l) by (assert (X : i < length (l ++ [ws])) by (apply nth_error_Some; congruence); rewrite length_app in X; cbn in X; lia). subst i.
      rewrite nth_error_app2, Nat.sub_diag in W by lia. injection W as <-. exists (ws ++ ws').
      rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|]. pose proof (Forall2_length F) as Lf. rewrite length_firstn in Lf.
      rewrite firstn_app_le by lia. split; [exact F|intros X; lia].
Qed.

Lemma sim_client_step_live c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> live k' -> MInv k s -> SimInv k s -> SimInv k' s.
Proof.
  intros R H Lv (G & Po & Ob & P) Gs. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _ & (b0 & Eb)). pose proof (krun_inv _ _ _ (cfresh_inv c) R1) as KI.
  destruct (ki_waits _ _ KI) as (done & Wd). pose proof (owner_at _ _ Wd) as Eo. pose proof (ki_owns _ _ KI) as Ow. pose proof (said_done _ _ R2) as Ls.
  assert (Sh : reads k -> exists cons T, c_all k = cons ++ c_in k /\ s_out s ++ s_left s = cons ++ T /\ Ahead k s T /\ T = c_in k ++ (b0 ++ s_left s)).
  { intros Rk. destruct (P Rk) as (cons & T & E1 & E2 & A). exists cons, T. do 3 (split; [assumption|]). rewrite Eb, E1, <- !app_assoc in E2. symmetry. exact (app_inv_head _ _ _ E2). }
  assert (Hq : forall q os, c_wait k = q :: os -> nth_error (c_sent k) (c_owner k) = Some q) by (intros q os Wq; rewrite Eo, Wd, Wq, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  unfold SimInv in *.
  destruct H as [y E0 M0|e E0 Ne|q u cl M0 L0 Rq Sa Wc|v u Rd L0|q os r x' ck Rd Wq Hr Fi|q os r x' ck Rd Wq Hr Fi|q os st x' Rd Wq Hr Sk|n Rd Wq Un Nn|M0|].
  - exact Gs.
  - exact Gs.
  - assert (Eo' : c_owner (mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)) = c_owner k)
      by (unfold c_owner; cbn [c_sent c_wait]; rewrite !length_app; cbn; lia).
    rewrite Eo'. exact Gs.
  - exact Gs.
  - (* a 1xx: the octets it was read off are the server's own *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct (Nat.eq_dec (c_owner k) (vdone s)) as [J|J].
    + (* of the group begun early *)
      assert (A1 : length (got_of (c_owner k) (c_got k)) <= length (vopen s) /\ T = pre_text (skipn (length (got_of (c_owner k) (c_got k))) (vopen s))).
      { destruct A as [(_ & L & Et)|(J' & _)]; [auto|lia]. }
      destruct A1 as [Lg ET0]. destruct (read_open _ _ _ _ _ _ _ _ _ Nq Po J Hr ET ET0) as (r0 & t & rest & Sk & Eop & Ed & V & _ & Nc & Ec & ET1).
      assert (Np : s_pre s <> []) by (intros Y; rewrite Eop, Y, skipn_nil in Sk; discriminate Sk).
      assert (Nv : nth_error (vgroups s) (c_owner k) = Some (map fst (vopen s))).
      { unfold vgroups. rewrite Eop. destruct (s_pre s) as [|e l] eqn:Ep; [contradiction|]. rewrite J, Ed, nth_error_app2, Ls, Nat.sub_diag by lia. reflexivity. }
      assert (Ew : map fst (vopen s) = firstn (length (got_of (c_owner k) (c_got k))) (map fst (vopen s)) ++ r0 :: map fst rest).
      { rewrite <- (firstn_skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) at 1. rewrite map_app, Sk, map_firstn. reflexivity. }
      destruct (Po Np) as (q0 & Q0 & W0). rewrite J, Ed, Q0 in Nq. injection Nq as <-.
      assert (Pf : pre_final (s_pre s) = false) by (unfold vopen in Eop; destruct (pre_final (s_pre s)); [symmetry in Eop; contradiction|reflexivity]).
      pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pf)) as Fo. rewrite <- Eop, Sk in Fo.
      apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U.
      assert (Ea : t ++ x' = c_in k ++ []) by (rewrite app_nil_r; symmetry; exact Ec).
      destruct (front_read (c_role c) (c_end k) (req_method q0) t r0 k0 x' (c_in k) [] r x' ck U Ea Hr) as (V2 & _ & _).
      exact (gir_add rsp_sim _ _ _ _ r0 (map fst rest) r false Gs (fun i x I1 => proj2 (Ow i x I1)) Nv Ew V2 (fun X => ltac:(discriminate X))).
    + assert (Lo : c_owner k < vdone s) by (pose proof (ahead_le _ _ _ A); lia).
      destruct (read_case c k s T _ q r x' ck Nq Lo Hr ET A) as (ws & r0 & t & W & Eq & V & _ & Nc & Ti & _).
      destruct (Ti Fi) as (u & w' & gs & dd & kk & Ec & ET' & Nt & Wr & D & L & k0 & U & I0 & Nc0).
      assert (Ea : u ++ x' = c_in k ++ []) by (rewrite app_nil_r; symmetry; exact Ec).
      destruct (front_read (c_role c) (c_end k) (req_method q) u r0 k0 x' (c_in k) [] r x' ck U Ea Hr) as (V2 & _ & _).
      exact (gir_add rsp_sim _ _ _ ws r0 t r false Gs (fun i x I1 => proj2 (Ow i x I1)) W Eq V2 (fun X => ltac:(discriminate X))).
  - (* the final response: by [HFMulti.final_case], not by how it ended *)
    destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq.
    destruct (final_case c k s T _ q r x' ck Nq Po Hr ET A Fi) as (_ & ws & r0 & W & Eq & V & [(u & k0 & Ec & U & I0 & Up)|(Ex & Eck & C)]).
    + assert (Ea : u ++ x' = c_in k ++ []) by (rewrite app_nil_r; symmetry; exact Ec).
      destruct (front_read (c_role c) (c_end k) (req_method q) u r0 k0 x' (c_in k) [] r x' ck U Ea Hr) as (V2 & _ & _).
      assert (Eo' : c_owner (mkCconn (c_all k) x' (c_end k) (c_sent k) os (c_got k ++ [(c_owner k, r)]) (c_out k) (c_left k)
        (match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)) = S (c_owner k))
        by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wd, Wq, length_app; cbn; lia).
      rewrite Eo'. exact (gir_add rsp_sim _ _ _ ws r0 [] r true Gs (fun i x I1 => proj2 (Ow i x I1)) W Eq V2 (fun _ => eq_refl)).
    + exfalso. subst ck.
      assert (Ne : c_end k <> EFin) by (destruct Lv as [Op|Ne]; [destruct (Op eq_refl)|cbn [c_end] in Ne; exact Ne]).
      exact (Ne (byclose_read_fin _ _ _ _ _ _ _ _ _ C Hr)).
  - (* a refusal: what the server wrote is never refused *)
    exfalso. destruct (Sh Rd) as (cons & T & E1 & E2 & A & ET). pose proof (Hq _ _ Wq) as Nq. pose proof (refuse_allowed _ _ _ _ Hr) as Ha.
    destruct A as [(J & Lg & ET0)|(J & q1 & ws & rest & w & dd & kk & gs & Q1 & W & Eq & Nr & Wr & D & L & ET0)].
    + rewrite ET0 in ET. destruct (skipn (length (got_of (c_owner k) (c_got k))) (vopen s)) as [|[r0 t] rest] eqn:Sk0.
      * cbn in ET. symmetry in ET. apply app_eq_nil in ET as [Ec _]. rewrite Ec in Ha. exact (empty_not_refused _ _ Ha).
      * assert (Ne : vopen s <> []) by (intros Y; rewrite Y, skipn_nil in Sk0; discriminate Sk0).
        destruct (pre_final (s_pre s)) eqn:Pr; [unfold vopen in Ne; rewrite Pr in Ne; contradiction|]. rewrite (vopen_open _ Pr) in Sk0, Ne.
        destruct (Po Ne) as (q0 & Q0 & W0). rewrite J, (vdone_open _ Pr), Q0 in Nq. injection Nq as <-.
        pose proof (forall_skipn _ (length (got_of (c_owner k) (c_got k))) _ (prewell_open _ _ W0 Pr)) as Fo. rewrite Sk0 in Fo.
        apply Forall_cons_iff in Fo as [((k0 & U) & _ & _) _]. cbn [fst snd] in U. cbn [pre_text map concat] in ET.
        exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
    + rewrite Nq in Q1. injection Q1 as <-. rewrite ET0 in ET.
      inversion Wr as [r u k0 U I0 J0|r u C|r u k0 ws' w' dd' kk' U I0 NC W']; subst.
      * exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
      * destruct (D eq_refl) as [-> Wl]. destruct (wleft_closed _ Wl) as [Eo0 _]. rewrite Eo0 in ET. cbn in ET. rewrite app_nil_r in ET. rewrite ET in C. exact (no_refuse_close _ _ _ _ _ _ C Hr).
      * rewrite <- !app_assoc in ET. exact (no_refuse _ _ _ _ _ _ _ _ _ U ET Hr).
  - assert (Eo' : c_owner (mkCconn (c_all k) [] (c_end k) (c_sent k) [] (c_got k) (c_out k) (c_left k) (c_mode k)) = c_owner k) by (unfold c_owner; cbn [c_sent c_wait]; rewrite Wq; reflexivity).
    rewrite Eo'. exact Gs.
  - exact Gs.
  - (* the client closes its own side: the record it keeps does not move *)
    exact Gs.
Qed.

Corollary sim_client_step c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> reads k' -> MInv k s -> SimInv k s -> SimInv k' s.
Proof. intros R H Rd'. exact (sim_client_step_live _ _ _ _ _ R H (reads_live _ Rd')). Qed.

Theorem steady_siminv_live c d b : Steady c d b -> Framings (fst b) (snd b) -> live (fst b) -> SimInv (fst b) (snd b).
Proof.
  induction 1 as [|b b' Sy IH H Dn]; intros F Op; [exact (gir_fresh rsp_sim)|].
  pose proof (steady_run _ _ _ Sy) as R. pose proof (framings_back _ _ _ _ H F) as F0.
  pose proof (jlive_back _ _ _ _ H Op) as Ok. pose proof (IH F0 Ok) as Gs. pose proof (steady_minv _ _ _ Sy F0) as M.
  destruct b as [k s]. cbn [fst snd] in *.
  inversion H as [k0 k' s0 S1 B Fk|k0 s0 s' S1 B Fs]; subst; cbn [fst snd] in *.
  - exact (sim_client_step_live _ _ _ _ _ R S1 Op M Gs).
  - exact (sim_server_step _ _ _ _ _ R S1 M Gs).
Qed.

Corollary steady_siminv c d b : Steady c d b -> Framings (fst b) (snd b) -> reads (fst b) -> SimInv (fst b) (snd b).
Proof. intros Sy F Rd. exact (steady_siminv_live _ _ _ Sy F (reads_live _ Rd)). Qed.

(** ** HS249: every response of an answered request, body and all

    The same statement as [HFMulti.conn_responses]'s second half, with
    [rsp_sim] in place of [SentAs]: the bodies are equal, and the
    trailers are related field by field. *)
Corollary steady_said_sim_live c d k s i : Steady c d (k, s) -> Framings k s -> live k -> i < c_owner k ->
  exists ws, nth_error (vgroups s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).
Proof.
  intros Sy F Op Li. destruct (steady_siminv_live c d (k, s) Sy F Op i (or_intror Li)) as (ws & W & P & L).
  exists ws. split; [exact W|]. rewrite (L Li), firstn_all in P. exact P.
Qed.

Corollary steady_said_sim c d k s i : Steady c d (k, s) -> Framings k s -> reads k -> i < c_owner k ->
  exists ws, nth_error (vgroups s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).
Proof. intros Sy F Rd. exact (steady_said_sim_live _ _ _ _ _ Sy F (reads_live _ Rd)). Qed.

(** ** HS250: attribution with semantic equality

    [HSAnswer.RespAttrib] and [HSAnswer.RespExact] with [rsp_sim] in
    place of [HFDuplex.SentAs].  Both follow from the invariant, and both
    imply the [SentAs] versions through [HFDuplex.sim_sent], so this is a
    strengthening of the association, not a different statement. *)
Definition SimAttrib (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' -> exists r, RespDecided s i r /\ rsp_sim r r'.
Definition SimExact (k : cconn) (s : sconn) : Prop :=
  forall i, i < c_owner k -> exists ws, nth_error (vgroups s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).

Theorem steady_sim_attrib_live c d k s : Steady c d (k, s) -> Framings k s -> live k -> SimAttrib k s /\ SimExact k s.
Proof.
  intros Sy F Op. pose proof (steady_siminv_live c d (k, s) Sy F Op) as G. cbn [fst snd] in G. split.
  - intros i r' I0. apply in_got_of in I0. assert (N : got_of i (c_got k) <> []) by (intros E; rewrite E in I0; destruct I0).
    destruct (G i (or_introl N)) as (ws & W & F2 & _). destruct (forall2_right _ _ _ _ F2 I0) as (r & I1 & V).
    exists r. split; [exists ws; split; [exact W|exact (in_firstn _ _ _ I1)]|exact V].
  - intros i L. exact (steady_said_sim_live c d k s i Sy F Op L).
Qed.

Corollary steady_sim_attrib c d k s : Steady c d (k, s) -> Framings k s -> reads k -> SimAttrib k s /\ SimExact k s.
Proof. intros Sy F Rd. exact (steady_sim_attrib_live _ _ _ _ Sy F (reads_live _ Rd)). Qed.

Corollary sim_attrib_resp k s : SimAttrib k s -> RespAttrib k s.
Proof. intros A i r' Rr. destruct (A i r' Rr) as (r & D & V). exists r. split; [exact D|exact (sim_sent _ _ V)]. Qed.
Lemma forall2_mono {A B : Type} (R R' : A -> B -> Prop) l l' : (forall a b, R a b -> R' a b) -> Forall2 R l l' -> Forall2 R' l l'.
Proof. intros I H. induction H as [|a b l1 l2 V _ IH]; [apply Forall2_nil|apply Forall2_cons; [exact (I _ _ V)|exact IH]]. Qed.

Corollary sim_exact_resp k s : SimExact k s -> RespExact k s.
Proof.
  intros A i L. destruct (A i L) as (ws & W & F). exists ws. split; [exact W|].
  exact (forall2_mono rsp_sim SentAs _ _ sim_sent F).
Qed.

(** The request-level attribution of [HSAttrib], with the same semantic
    equality: on a run where no record of the client's falls on the
    connection's own log entry, every response it took is one the server
    wrote for that request's own request-level entry, equal in body. *)
Definition RequestSim (k : cconn) (s : sconn) : Prop :=
  forall i r', RespRead k i r' -> exists q r a, nth_error (c_sent k) i = Some q /\
    nth_error (s_log s) i = Some a /\ asked a = true /\ RespDecided s i r /\ rsp_sim r r'.

Theorem request_sim c d k s : Steady c d (k, s) -> Framings k s -> reads k -> NoPre s -> NoIdleRead k s -> RequestSim k s.
Proof.
  intros Sy F Rd Np Ni i r' Rr.
  destruct (proj2 (request_iff_no_idle_read _ _ _ _ Sy Np (framings_head_known _ _ F)) Ni i r' Rr) as (q & r1 & a & Q & Aa & Ask & _ & _).
  destruct (proj1 (steady_sim_attrib _ _ _ _ Sy F Rd) i r' Rr) as (r & D & V).
  exists q, r, a. split; [exact Q|]. split; [exact Aa|]. split; [exact Ask|]. split; [exact D|exact V].
Qed.

Corollary request_sim_no_idled c d k s : Steady c d (k, s) -> Framings k s -> reads k -> NoPre s -> NoIdled (s_log s) -> RequestSim k s.
Proof.
  intros Sy F Rd Np Nd. apply (request_sim _ _ _ _ Sy F Rd Np). intros i r m Rr E.
  pose proof (request_attrib_no_idled _ _ _ _ (steady_run _ _ _ Sy) Np (framings_head_known _ _ F) Nd) as Ra.
  destruct (Ra i r Rr) as (q & r0 & a & _ & Aa & Ask & _). rewrite E in Aa. injection Aa as <-. discriminate Ask.
Qed.

(** ** HS-F118: [Framings] is not a stronger hypothesis than [HeadKnown]

    The report missed [HSRefuse.head_known_iff]: on a reachable run the
    two are equivalent, and [HFMulti.steady_run] gives that run.  So the
    statements above hold with [HeadKnown], which is what the cross
    review's target asked for, and nothing was weakened by proving them
    with [Framings]. *)
Corollary steady_sim_head c d k s : Steady c d (k, s) -> HeadKnown k s -> reads k -> SimAttrib k s /\ SimExact k s.
Proof. intros Sy Hk Rd. exact (steady_sim_attrib _ _ _ _ Sy (conn_framings _ _ _ _ (steady_run _ _ _ Sy) Hk) Rd). Qed.

Corollary steady_said_sim_head c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k ->
  exists ws, nth_error (vgroups s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).
Proof. intros Sy Hk Rd L. exact (steady_said_sim _ _ _ _ _ Sy (conn_framings _ _ _ _ (steady_run _ _ _ Sy) Hk) Rd L). Qed.

(** ** HS-F122: the same without [HFMulti.Steady]

    [HSAttrib.jrun_steady_no_idled] recovers it, so a run with no
    connection-level record needs only [HFConn.JRun]. *)
Theorem request_sim_jrun c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> reads k -> NoPre s -> NoIdled (s_log s) -> RequestSim k s.
Proof.
  intros R Hk Rd Np Nd.
  exact (request_sim_no_idled _ _ _ _ (jrun_steady_no_idled _ _ _ _ R Nd) (conn_framings _ _ _ _ R Hk) Rd Np Nd).
Qed.

(** The [HeadKnown] and [JRun] forms of HS-F118 and HS-F122, at [opens]
    rather than [HFClientConn.reads]: a client that has not closed the
    connection, protocol switch included. *)
Corollary steady_sim_head_live c d k s : Steady c d (k, s) -> HeadKnown k s -> live k -> SimAttrib k s /\ SimExact k s.
Proof. intros Sy Hk Op. exact (steady_sim_attrib_live _ _ _ _ Sy (conn_framings _ _ _ _ (steady_run _ _ _ Sy) Hk) Op). Qed.

Theorem request_sim_live c d k s : Steady c d (k, s) -> Framings k s -> live k -> NoPre s -> NoIdleRead k s -> RequestSim k s.
Proof.
  intros Sy F Op Np Ni i r' Rr.
  destruct (proj2 (request_iff_no_idle_read _ _ _ _ Sy Np (framings_head_known _ _ F)) Ni i r' Rr) as (q & r1 & a & Q & Aa & Ask & _ & _).
  destruct (proj1 (steady_sim_attrib_live _ _ _ _ Sy F Op) i r' Rr) as (r & D & V).
  exists q, r, a. split; [exact Q|]. split; [exact Aa|]. split; [exact Ask|]. split; [exact D|exact V].
Qed.

Theorem request_sim_jrun_live c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> live k -> NoPre s -> NoIdled (s_log s) -> RequestSim k s.
Proof.
  intros R Hk Op Np Nd. pose proof (jrun_steady_no_idled _ _ _ _ R Nd) as Sy.
  apply (request_sim_live _ _ _ _ Sy (conn_framings _ _ _ _ R Hk) Op Np).
  intros i r m Rr E. destruct (request_attrib_no_idled _ _ _ _ R Np Hk Nd i r Rr) as (q & r0 & a & _ & Aa & Ask & _).
  rewrite E in Aa. injection Aa as <-. discriminate Ask.
Qed.

(** The [opens] forms, as they read before HS-F126: the client has not
    closed its own side.  Each follows by [opens_live]. *)
Corollary sim_client_step_open c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> opens k' -> MInv k s -> SimInv k s -> SimInv k' s.
Proof. intros R H Op. exact (sim_client_step_live _ _ _ _ _ R H (opens_live _ Op)). Qed.

Corollary steady_siminv_open c d b : Steady c d b -> Framings (fst b) (snd b) -> opens (fst b) -> SimInv (fst b) (snd b).
Proof. intros Sy F Op. exact (steady_siminv_live _ _ _ Sy F (opens_live _ Op)). Qed.

Corollary steady_said_sim_open c d k s i : Steady c d (k, s) -> Framings k s -> opens k -> i < c_owner k ->
  exists ws, nth_error (vgroups s) i = Some ws /\ Forall2 rsp_sim ws (got_of i (c_got k)).
Proof. intros Sy F Op. exact (steady_said_sim_live _ _ _ _ _ Sy F (opens_live _ Op)). Qed.

Corollary steady_sim_attrib_open c d k s : Steady c d (k, s) -> Framings k s -> opens k -> SimAttrib k s /\ SimExact k s.
Proof. intros Sy F Op. exact (steady_sim_attrib_live _ _ _ _ Sy F (opens_live _ Op)). Qed.

Corollary steady_sim_head_open c d k s : Steady c d (k, s) -> HeadKnown k s -> opens k -> SimAttrib k s /\ SimExact k s.
Proof. intros Sy Hk Op. exact (steady_sim_head_live _ _ _ _ Sy Hk (opens_live _ Op)). Qed.

Corollary request_sim_open c d k s : Steady c d (k, s) -> Framings k s -> opens k -> NoPre s -> NoIdleRead k s -> RequestSim k s.
Proof. intros Sy F Op. exact (request_sim_live _ _ _ _ Sy F (opens_live _ Op)). Qed.

Corollary request_sim_jrun_open c d k s : JRun c d jfresh (k, s) -> HeadKnown k s -> opens k -> NoPre s -> NoIdled (s_log s) -> RequestSim k s.
Proof. intros R Hk Op. exact (request_sim_jrun_live _ _ _ _ R Hk (opens_live _ Op)). Qed.

(** HS-F126's target, written out: a normally framed response read by a
    client that has not seen the end — [CClose] included — is compared
    with the group the server decided for the same request. *)
Corollary steady_sim_head_unclosed c d k s : Steady c d (k, s) -> HeadKnown k s -> c_end k <> EFin -> SimAttrib k s /\ SimExact k s.
Proof. intros Sy Hk Ne. exact (steady_sim_head_live _ _ _ _ Sy Hk (or_intror Ne)). Qed.
