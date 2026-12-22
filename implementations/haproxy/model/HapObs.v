(** * IV98: what a run of HAProxy's stages observes

    Observations of [HapState] runs, read only from the results of the
    calls.  No reference decision, no profile and no reader of a request
    appears: the facts say what the calls consumed and handed on.

    - [hrun_account]: every octet received is either consumed, in order, or
      still in the buffer.
    - [HChunks]: complete chunks as HAProxy's own functions delimit them,
      with their data.
    - [hrun_done]: a finished request is the header section and then
      nothing, exactly [body_len] octets given to the stream, or chunks,
      the last size line and the trailers, with the data of the chunks
      given to the stream ([HBody]).
    - [hrun_result]: the result does not depend on how the octets arrived or
      on the size of the pieces: two finished runs on the same stream
      consumed the same octets and gave the stream the same.
    - [hrun_err_final], [stage_err_keeps], [hrun_streamed]: after an error nothing more is
      done, and what the stream was given before it stays given: the stream
      starts at the end of the header section, before the body.

    - [hstage_progress]: with stages that answer on every buffer
      ([StageTotal]), a request that is neither finished nor in error has a
      next call.  [hstage_result_kind]: with stages that give one answer
      ([StageFun]), two calls on the same request both wait, both fail or
      both go on.

    [hrun_result] is about two runs that are both finished.  It does not
    say that a run finishes: not for every input, and not for another
    segmentation of an input on which one finished.  The sequence of events
    and the whole state are not unique either ([SData] chooses the size of
    a piece).

    Runs are finite and start at an empty request; that the program makes
    these runs is not proved here (H8j). *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct HapChunk HapState.
Import ListNotations.

Definition h_recvd (h : list hapev) : octs := flat_map hev_recv h.
Definition h_used (h : list hapev) : octs := flat_map hev_used h.

Lemma flat_snoc {A} (f : A -> octs) h e : flat_map f (h ++ [e]) = flat_map f h ++ f e.
Proof. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

(** ** Accounting *)
Lemma stage_account C q e q' : HStage C q e q' -> q_buf q ++ hev_recv e = hev_used e ++ q_buf q'.
Proof. destruct 1; cbn; rewrite ?app_nil_r, ?firstn_skipn; reflexivity. Qed.

Theorem hrun_account C b h q : HapRun C (hapreq0 b) h q -> b ++ h_recvd h = h_used h ++ q_buf q.
Proof.
  intros H. remember (hapreq0 b) as q0 eqn:E. induction H as [|q h q1 e q2 H IH St]; [subst; cbn; apply app_nil_r|].
  specialize (IH E). unfold h_recvd, h_used in *. rewrite !flat_snoc, app_assoc, IH, <- !app_assoc. f_equal.
  exact (stage_account _ _ _ _ St).
Qed.

(** ** Chunks, as HAProxy's functions delimit them *)
Inductive HChunks : octs -> octs -> Prop :=
| HCh0 : HChunks [] []
| HChS w d l n p : HChunks w d -> size_line l = SzLine n [] -> (0 < n)%N -> N.of_nat (length p) = n ->
    HChunks (w ++ l ++ p ++ [oCR; oLF]) (d ++ p).

(** The same, from the first chunk on. *)
Inductive HChunks' : octs -> octs -> Prop :=
| HCi0 : HChunks' [] []
| HCiS l n p w d : size_line l = SzLine n [] -> (0 < n)%N -> N.of_nat (length p) = n -> HChunks' w d ->
    HChunks' (l ++ p ++ [oCR; oLF] ++ w) (p ++ d).

Lemma hchunks_snoc w d l n p : HChunks' w d -> size_line l = SzLine n [] -> (0 < n)%N -> N.of_nat (length p) = n ->
  HChunks' (w ++ l ++ p ++ [oCR; oLF]) (d ++ p).
Proof.
  intros H Hl Hn Hp. induction H as [|l0 n0 p0 w d H1 H2 H3 H IH].
  - cbn [app]. replace p with (p ++ @nil byte) at 2 by apply app_nil_r.
    replace (l ++ p ++ [oCR; oLF]) with (l ++ p ++ [oCR; oLF] ++ []) by reflexivity.
    exact (HCiS _ _ _ _ _ Hl Hn Hp HCi0).
  - rewrite <- !app_assoc. exact (HCiS _ _ _ _ _ H1 H2 H3 IH).
Qed.

Lemma hchunks_front w d : HChunks w d -> HChunks' w d.
Proof. induction 1; [constructor|]. eapply hchunks_snoc; eassumption. Qed.

(** A sequence of chunks, the last size line, and what follows, is read in
    one way. *)
Lemma hchunks_unique w1 d1 : HChunks' w1 d1 -> forall w2 d2 l1 l2 r1 r2, HChunks' w2 d2 ->
  size_line l1 = SzLine 0 [] -> size_line l2 = SzLine 0 [] ->
  w1 ++ l1 ++ r1 = w2 ++ l2 ++ r2 -> w1 = w2 /\ d1 = d2 /\ l1 = l2 /\ r1 = r2.
Proof.
  assert (L : forall l l' n n' x x', size_line l = SzLine n [] -> size_line l' = SzLine n' [] -> l ++ x = l' ++ x' ->
            n = n' /\ l = l' /\ x = x').
  { intros l l' n n' x x' H H' E. pose proof (size_line_app_ok _ _ _ x H) as K. pose proof (size_line_app_ok _ _ _ x' H') as K'.
    rewrite E, K' in K. cbn in K. injection K as <- <-. apply app_inv_tail in E. auto. }
  induction 1 as [|l n p w1 d1 H1 H2 H3 H IH]; intros w2 d2 l1 l2 r1 r2 G Hl1 Hl2 E; destruct G as [|l' n' p' w2 d2 G1 G2 G3 G].
  - cbn [app] in E. destruct (L _ _ _ _ _ _ Hl1 Hl2 E) as (_ & -> & ->). auto.
  - cbn [app] in E. rewrite <- app_assoc in E. destruct (L _ _ _ _ _ _ Hl1 G1 E) as (<- & _). lia.
  - cbn [app] in E. rewrite <- app_assoc in E. destruct (L _ _ _ _ _ _ H1 Hl2 E) as (-> & _). lia.
  - rewrite <- !app_assoc in E. destruct (L _ _ _ _ _ _ H1 G1 E) as (<- & <- & E1).
    assert (Ep : p = p' /\ [oCR; oLF] ++ w1 ++ l1 ++ r1 = [oCR; oLF] ++ w2 ++ l2 ++ r2).
    { assert (Lp : length p = length p') by lia. clear -E1 Lp. revert p' Lp E1.
      induction p as [|a p IHp]; intros [|a' p'] Lp E1; cbn in Lp; try discriminate; [auto|].
      injection E1 as <- E1. destruct (IHp p' ltac:(lia) E1) as [-> K]. auto. }
    destruct Ep as [<- E2]. cbn [app] in E2. injection E2 as E2.
    destruct (IH _ _ _ _ _ _ G Hl1 Hl2 E2) as (-> & -> & -> & ->). auto.
Qed.

(** ** What a request has consumed, by the state reached *)
Section Obs.
  Variable C : hstages.
  Hypothesis OK : StagesOk C.

  (** The header section: [c] is its octets, and the same call on them and
      anything after them gives the same. *)
  Definition HHead (c : octs) (st : hmst) (fl len : N) (l : hline) (hs : list hfield) : Prop :=
    exists x, st_head C (c ++ x) (HrDone (length c) st fl len l hs).

  (** [RqInv q u]: [u] is what the calls of this request consumed. *)
  Definition RqInv (q : hapreq) (u : octs) : Prop :=
    match q_state q with
    | MHdr _ => u = [] /\ q_line q = None /\ q_hdrs q = [] /\ q_data q = [] /\ q_tlrs q = []
    | s => exists c st len l, HHead c st (q_flags q) len l (q_hdrs q) /\ q_line q = Some l /\
        match st with
        | MDone => s = MDone /\ u = c /\ q_data q = [] /\ q_tlrs q = []
        | MData => (s = MData \/ s = MDone) /\ u = c ++ q_data q /\ (N.of_nat (length (q_data q)) + q_curr q = len)%N /\
                   (s = MDone -> q_curr q = 0%N) /\ q_tlrs q = []
        | _ => st = MSize /\ exists w d, HChunks w d /\
            match s with
            | MSize => u = c ++ w /\ q_data q = d /\ q_tlrs q = []
            | MData => exists g n p, size_line g = SzLine n [] /\ u = c ++ w ++ g ++ p /\ q_data q = d ++ p /\
                         (N.of_nat (length p) + q_curr q = n)%N /\ (0 < q_curr q)%N /\ q_tlrs q = []
            | MCrlf => exists g n p, size_line g = SzLine n [] /\ u = c ++ w ++ g ++ p /\ q_data q = d ++ p /\
                         N.of_nat (length p) = n /\ (0 < n)%N /\ q_tlrs q = []
            | MTlr => exists g, size_line g = SzLine 0 [] /\ u = c ++ w ++ g /\ q_data q = d /\ q_tlrs q = []
            | MDone => exists g t x, size_line g = SzLine 0 [] /\ u = c ++ w ++ g ++ t /\ q_data q = d /\
                         st_tlr C (t ++ x) (TrDone (length t) (q_tlrs q))
            | MHdr _ => False
            end
        end
    end.

  Lemma rq_init b : RqInv (hapreq0 b) [].
  Proof. cbn. auto. Qed.

  Lemma firstn_app_l (x y : octs) : firstn (length x) (x ++ y) = x.
  Proof. rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r. Qed.

  Lemma stage_inv q u e q' : RqInv q u -> HStage C q e q' -> RqInv q' (u ++ hev_used e).
  Proof.
    intros I St. destruct St; cbn [hev_used]; rewrite ?app_nil_r.
    - exact I.
    - unfold RqInv in *. rewrite H0 in I. exact I.
    - unfold RqInv in *. rewrite H0 in I. exact I.
    - unfold RqInv in I. rewrite H0 in I. destruct I as (-> & _). cbn [app].
      pose proof (head_bound C OK _ _ _ _ _ _ _ H1) as Hn. pose proof (head_state C OK _ _ _ _ _ _ _ H1) as Hs.
      assert (Hh : HHead (firstn n (q_buf q)) st fl len l hs).
      { exists (skipn n (q_buf q)). rewrite firstn_skipn, length_firstn, Nat.min_l by lia. exact H1. }
      unfold RqInv. cbn [q_state q_flags q_line q_hdrs q_data q_tlrs q_curr].
      destruct st; cbn in Hs; try contradiction; exists (firstn n (q_buf q)); eexists; exists len, l; (split; [exact Hh|]); (split; [reflexivity|]).
      + split; [reflexivity|]. exists [], []. rewrite app_nil_r. repeat split; constructor.
      + rewrite app_nil_r. repeat split; auto; discriminate.
      + repeat split.
    - (* data *)
      unfold RqInv in *. rewrite H0 in I. cbn [q_state q_flags q_line q_hdrs q_data q_tlrs q_curr].
      destruct I as (c & st & len & l & Hh & Hl & I).
      assert (Lk : length (firstn k (q_buf q)) = k) by (rewrite length_firstn; lia).
      destruct Hh as (x & Hh). pose proof (head_state C OK _ _ _ _ _ _ _ Hh) as Hs.
      assert (Hh' : HHead c st (q_flags q) len l (q_hdrs q)) by (exists x; exact Hh).
      destruct st; try (destruct I as (I & _); discriminate I).
      + destruct I as (_ & w & d & Hw & g & n & p & Hg & -> & Hd & Hp & Hc & Ht). cbn in Hs. destruct Hs as (Fl & _). rewrite Fl.
        destruct ((q_curr q - N.of_nat k =? 0)%N) eqn:E; [apply N.eqb_eq in E|apply N.eqb_neq in E];
          exists c, MSize, len, l; (split; [exact Hh'|]); (split; [exact Hl|]); (split; [reflexivity|]); exists w, d;
          (split; [exact Hw|]); exists g, n, (p ++ firstn k (q_buf q)); rewrite length_app, Lk, Hd, <- !app_assoc;
          repeat split; auto; lia.
      + destruct I as (_ & -> & Hc & _ & Ht). cbn in Hs. destruct Hs as (Fl & _). rewrite Fl.
        destruct ((q_curr q - N.of_nat k =? 0)%N) eqn:E; [apply N.eqb_eq in E|apply N.eqb_neq in E];
          exists c, MData, len, l; (split; [exact Hh'|]); (split; [exact Hl|]); rewrite length_app, Lk, <- app_assoc;
          repeat split; auto; try discriminate; lia.
    - (* end of a counted body *)
      unfold RqInv in *. rewrite H0 in I. cbn [q_eat q_state q_flags q_line q_hdrs q_data q_tlrs q_curr].
      destruct I as (c & st & len & l & Hh & Hl & I). exists c, st, len, l. split; [exact Hh|]. split; [exact Hl|].
      destruct st; try (destruct I as (I & _); discriminate I).
      + destruct I as (_ & w & d & Hw & g & n & p & Hg & -> & Hd & Hp & Hc & Ht). lia.
      + destruct I as (_ & -> & Hc & _ & Ht). auto 6.
    - exact I.
    - (* size line *)
      unfold RqInv in *. rewrite H0 in I. destruct I as (c & st & len & l & Hh & Hl & I).
      destruct (size_ret_ok _ _ _ H1 H2) as (Hr & Hm & Hz).
      assert (Hg : size_line (firstn (Z.to_nat r) (q_buf q)) = SzLine n []).
      { destruct (size_line_own _ _ _ Hz) as (g & Eg & Hg). specialize (Hg []). rewrite app_nil_r in Hg.
        rewrite <- (firstn_skipn (Z.to_nat r) (q_buf q)) in Eg at 1. apply app_inv_tail in Eg. rewrite Eg. exact Hg. }
      cbn [q_state q_flags q_line q_hdrs q_data q_tlrs q_curr].
      assert (Est : st = MSize) by (destruct st; try (destruct I as (I & _)); try discriminate; try reflexivity; destruct I; discriminate).
      subst st. destruct I as (_ & w & d & Hw & -> & Hd & Ht).
      destruct ((n =? 0)%N) eqn:E; [apply N.eqb_eq in E; subst n|apply N.eqb_neq in E];
        exists c, MSize, len, l; (split; [exact Hh|]); (split; [exact Hl|]); (split; [reflexivity|]); exists w, d; (split; [exact Hw|]);
        eexists.
      + split; [exact Hg|]. rewrite <- !app_assoc. auto.
      + exists n, []. split; [exact Hg|]. rewrite !app_nil_r, <- !app_assoc. cbn. repeat split; auto; lia.
    - exact I.
    - exact I.
    - (* CRLF *)
      unfold RqInv in *. rewrite H0 in I. destruct I as (c & st & len & l & Hh & Hl & I).
      cbn [q_eat q_state q_flags q_line q_hdrs q_data q_tlrs q_curr].
      assert (Est : st = MSize) by (destruct st; try (destruct I as (I & _)); try discriminate; try reflexivity; destruct I; discriminate).
      subst st. destruct I as (_ & w & d & Hw & g & n & p & Hg & -> & Hd & Hp & Hn & Ht).
      unfold CrlfRet in H1. destruct (crlf_scan (q_buf q)) as [y| |] eqn:Ec; [|lia|lia]. subst r. apply crlf_scan_ok in Ec. rewrite Ec.
      exists c, MSize, len, l. split; [exact Hh|]. split; [exact Hl|]. split; [reflexivity|].
      exists (w ++ g ++ p ++ [oCR; oLF]), (d ++ p). split; [exact (HChS _ _ _ _ _ Hw Hg Hn Hp)|].
      rewrite <- !app_assoc. auto.
    - exact I.
    - exact I.
    - (* trailers *)
      unfold RqInv in *. rewrite H0 in I. destruct I as (c & st & len & l & Hh & Hl & I).
      cbn [q_state q_flags q_line q_hdrs q_data q_tlrs q_curr].
      assert (Est : st = MSize) by (destruct st; try (destruct I as (I & _)); try discriminate; try reflexivity; destruct I; discriminate).
      subst st. destruct I as (_ & w & d & Hw & g & Hg & -> & Hd & Ht). pose proof (tlr_bound C OK _ _ _ H1) as Hn.
      exists c, MSize, len, l. split; [exact Hh|]. split; [exact Hl|]. split; [reflexivity|]. exists w, d. split; [exact Hw|].
      exists g, (firstn n (q_buf q)), (skipn n (q_buf q)). split; [exact Hg|]. rewrite <- !app_assoc. split; [reflexivity|].
      split; [exact Hd|]. rewrite firstn_skipn, length_firstn, Nat.min_l by lia. exact H1.
    - exact I.
    - exact I.
  Qed.

  Theorem hap_run_inv b h q : HapRun C (hapreq0 b) h q -> RqInv q (h_used h).
  Proof.
    intros H. remember (hapreq0 b) as q0 eqn:E. induction H as [|q h q1 e q2 H IH St]; [subst; exact (rq_init b)|].
    unfold h_used. rewrite flat_snoc. exact (stage_inv _ _ _ _ (IH E) St).
  Qed.

  (** ** A finished request *)
  Inductive HBody (fl len : N) (st : hmst) : octs -> octs -> list hfield -> Prop :=
  | BoNone : st = MDone -> HBody fl len st [] [] []
  | BoCount d : st = MData -> N.of_nat (length d) = len -> HBody fl len st d d []
  | BoChunk w d g t x ts : st = MSize -> HChunks w d -> size_line g = SzLine 0 [] -> st_tlr C (t ++ x) (TrDone (length t) ts) ->
      HBody fl len st (w ++ g ++ t) d ts.

  Theorem hrun_done b h q : HapRun C (hapreq0 b) h q -> q_state q = MDone ->
    exists c w st len l, HHead c st (q_flags q) len l (q_hdrs q) /\ q_line q = Some l /\
      h_used h = c ++ w /\ b ++ h_recvd h = c ++ w ++ q_buf q /\ HBody (q_flags q) len st w (q_data q) (q_tlrs q).
  Proof.
    intros H Hd. pose proof (hap_run_inv _ _ _ H) as I. pose proof (hrun_account _ _ _ _ H) as A. unfold RqInv in I. rewrite Hd in I.
    destruct I as (c & st & len & l & Hh & Hl & I).
    assert (K : exists w, h_used h = c ++ w /\ HBody (q_flags q) len st w (q_data q) (q_tlrs q)).
    { destruct st; try (destruct I as (I & _); discriminate I).
      - destruct I as (_ & w & d & Hw & g & t & x & Hg & -> & -> & Ht). exists (w ++ g ++ t). split; [reflexivity|].
        exact (BoChunk _ _ _ _ _ _ _ _ _ eq_refl Hw Hg Ht).
      - destruct I as (_ & -> & Hc & Hz & ->). exists (q_data q). split; [reflexivity|]. apply BoCount; [reflexivity|]. rewrite (Hz eq_refl) in Hc. lia.
      - destruct I as (_ & -> & -> & ->). exists []. rewrite app_nil_r. split; [reflexivity|]. apply BoNone. reflexivity. }
    destruct K as (w & Hu & Hb). exists c, w, st, len, l. rewrite A, Hu, <- app_assoc. auto 6.
  Qed.

  Lemma app_cut (c1 c2 r1 r2 : octs) : c1 ++ r1 = c2 ++ r2 -> length c1 <= length c2 -> exists e, c2 = c1 ++ e.
  Proof.
    revert c2. induction c1 as [|a c1 IH]; intros c2 E L; [exists c2; reflexivity|].
    destruct c2 as [|a' c2]; [cbn in L; lia|]. injection E as <- E. destruct (IH c2 E ltac:(cbn in L; lia)) as (e & ->). exists e. reflexivity.
  Qed.

  Lemma hhead_unique c1 st1 fl1 len1 l1 hs1 c2 st2 fl2 len2 l2 hs2 r1 r2 :
    HHead c1 st1 fl1 len1 l1 hs1 -> HHead c2 st2 fl2 len2 l2 hs2 -> c1 ++ r1 = c2 ++ r2 ->
    c1 = c2 /\ st1 = st2 /\ fl1 = fl2 /\ len1 = len2 /\ l1 = l2 /\ hs1 = hs2 /\ r1 = r2.
  Proof.
    revert c1 st1 fl1 len1 l1 hs1 c2 st2 fl2 len2 l2 hs2 r1 r2.
    assert (K : forall c1 st1 fl1 len1 l1 hs1 c2 st2 fl2 len2 l2 hs2 r1 r2, length c1 <= length c2 ->
      HHead c1 st1 fl1 len1 l1 hs1 -> HHead c2 st2 fl2 len2 l2 hs2 -> c1 ++ r1 = c2 ++ r2 ->
      c1 = c2 /\ st1 = st2 /\ fl1 = fl2 /\ len1 = len2 /\ l1 = l2 /\ hs1 = hs2 /\ r1 = r2).
    { intros c1 st1 fl1 len1 l1 hs1 c2 st2 fl2 len2 l2 hs2 r1 r2 L (x1 & H1) (x2 & H2) E.
      destruct (app_cut _ _ _ _ E L) as (e & ->). rewrite <- app_assoc in H2.
      pose proof (head_own C OK _ _ _ _ _ _ _ _ _ H1 H2) as K. injection K as K1 -> -> -> -> ->.
      assert (e = []) by (rewrite length_app in K1; destruct e; [reflexivity|cbn in K1; lia]). subst e.
      rewrite app_nil_r in *. apply app_inv_head in E. auto 8. }
    intros. destruct (Nat.le_ge_cases (length c1) (length c2)) as [L|L]; [eapply K; eassumption|].
    destruct (K _ _ _ _ _ _ _ _ _ _ _ _ _ _ L H0 H (eq_sym H1)) as (-> & -> & -> & -> & -> & -> & ->). auto 8.
  Qed.

  Lemma tlr_unique t1 x1 ts1 t2 x2 ts2 r1 r2 :
    st_tlr C (t1 ++ x1) (TrDone (length t1) ts1) -> st_tlr C (t2 ++ x2) (TrDone (length t2) ts2) -> t1 ++ r1 = t2 ++ r2 ->
    t1 = t2 /\ ts1 = ts2 /\ r1 = r2.
  Proof.
    revert t1 x1 ts1 t2 x2 ts2 r1 r2.
    assert (K : forall t1 x1 ts1 t2 x2 ts2 r1 r2, length t1 <= length t2 ->
      st_tlr C (t1 ++ x1) (TrDone (length t1) ts1) -> st_tlr C (t2 ++ x2) (TrDone (length t2) ts2) -> t1 ++ r1 = t2 ++ r2 ->
      t1 = t2 /\ ts1 = ts2 /\ r1 = r2).
    { intros t1 x1 ts1 t2 x2 ts2 r1 r2 L H1 H2 E. destruct (app_cut _ _ _ _ E L) as (e & ->). rewrite <- app_assoc in H2.
      pose proof (tlr_own C OK _ _ _ _ _ H1 H2) as K. injection K as K1 ->.
      assert (e = []) by (rewrite length_app in K1; destruct e; [reflexivity|cbn in K1; lia]). subst e.
      rewrite app_nil_r in *. apply app_inv_head in E. auto. }
    intros. destruct (Nat.le_ge_cases (length t1) (length t2)) as [L|L]; [eapply K; eassumption|].
    destruct (K _ _ _ _ _ _ _ _ L H0 H (eq_sym H1)) as (-> & -> & ->). auto.
  Qed.

  (** Two finished runs on streams of which one is a part of the other
      (any arrivals, any pieces): the same octets were consumed, and the
      stream was given the same request. *)
  Theorem hrun_result b1 h1 q1 b2 h2 q2 z1 z2 :
    HapRun C (hapreq0 b1) h1 q1 -> q_state q1 = MDone -> HapRun C (hapreq0 b2) h2 q2 -> q_state q2 = MDone ->
    b1 ++ h_recvd h1 ++ z1 = b2 ++ h_recvd h2 ++ z2 ->
    h_used h1 = h_used h2 /\ q_line q1 = q_line q2 /\ q_hdrs q1 = q_hdrs q2 /\ q_flags q1 = q_flags q2 /\
    q_data q1 = q_data q2 /\ q_tlrs q1 = q_tlrs q2.
  Proof.
    intros R1 D1 R2 D2 E.
    destruct (hrun_done _ _ _ R1 D1) as (c1 & w1 & s1 & n1 & l1 & H1 & L1 & U1 & A1 & B1).
    destruct (hrun_done _ _ _ R2 D2) as (c2 & w2 & s2 & n2 & l2 & H2 & L2 & U2 & A2 & B2).
    rewrite !app_assoc in E. rewrite A1, A2 in E. rewrite <- !app_assoc in E.
    destruct (hhead_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ H1 H2 E) as (<- & <- & Ef & <- & <- & Eh & E').
    rewrite U1, U2, L1, L2, Ef, Eh.
    assert (K : w1 = w2 /\ q_data q1 = q_data q2 /\ q_tlrs q1 = q_tlrs q2).
    { clear -OK B1 B2 E'. inversion B1; subst; inversion B2; subst; try congruence.
      - auto.
      - assert (Ln : length (q_data q1) = length (q_data q2)) by lia.
        assert (Ed : q_data q1 = q_data q2); [|rewrite Ed; auto].
        apply (f_equal (firstn (length (q_data q1)))) in E'. rewrite firstn_app_l, Ln, firstn_app_l in E'. exact E'.
      - rewrite <- !app_assoc in E'.
        match goal with Ha : HChunks _ (q_data q1), Hb : HChunks _ (q_data q2), Ga : size_line ?g = SzLine 0 [], Gb : size_line ?g' = SzLine 0 [] |- _ =>
          destruct (hchunks_unique _ _ (hchunks_front _ _ Ha) _ _ _ _ _ _ (hchunks_front _ _ Hb) Ga Gb E') as (-> & -> & -> & E2) end.
        match goal with Ta : st_tlr C _ (TrDone _ (q_tlrs q1)), Tb : st_tlr C _ (TrDone _ (q_tlrs q2)) |- _ =>
          destruct (tlr_unique _ _ _ _ _ _ _ _ Ta Tb E2) as (-> & -> & _) end. auto. }
    destruct K as (-> & -> & ->). auto 8.
  Qed.

  (** ** Errors and waits *)

  (** After an error no call is made. *)
  Theorem hrun_err_final q h q' : q_err q <> None -> HapRun C q h q' -> h = [] /\ q' = q.
  Proof.
    intros He H. induction H as [|q h q1 e q2 H IH St]; [auto|]. destruct (IH He) as (-> & ->).
    exfalso. apply He. destruct St; assumption.
  Qed.

  (** An error stage never takes back what the stream was given, and keeps
      the buffer. *)
  Theorem stage_err_keeps q s p q' : HStage C q (EvErr s p) q' ->
    q_buf q' = q_buf q /\ q_line q' = q_line q /\ q_hdrs q' = q_hdrs q /\ q_data q' = q_data q /\ q_err q' = Some (s, p).
  Proof. inversion 1; subst; cbn; repeat split; congruence. Qed.

  (** A wait consumes nothing and gives nothing. *)
  Theorem stage_wait_keeps q s q' : HStage C q (EvWait s) q' ->
    q_buf q' = q_buf q /\ q_line q' = q_line q /\ q_hdrs q' = q_hdrs q /\ q_data q' = q_data q /\ q_err q' = None.
  Proof. inversion 1; subst; cbn; auto 6. Qed.

  (** The stream has the header section before the first payload octet, and
      so before a body error can be seen. *)
  Theorem hrun_streamed b h q : HapRun C (hapreq0 b) h q -> q_data q <> [] \/ (forall k, q_state q <> MHdr k) -> q_line q <> None.
  Proof.
    intros H K. pose proof (hap_run_inv _ _ _ H) as I. unfold RqInv in I. destruct (q_state q) eqn:E;
      [destruct I as (_ & _ & _ & D & _); destruct K as [K|K]; [congruence|exfalso; exact (K _ eq_refl)]|..];
      destruct I as (c & st & len & l & _ & -> & _); discriminate.
  Qed.
End Obs.

(** ** Whether there is a next call *)

Definition hev_call (e : hapev) : bool := match e with EvRecv _ => false | _ => true end.

(** A call is possible in every state that a run reaches but the end and an
    error.  This is the coverage of the step relation, not the termination
    of the C code, and a run may consist of waits. *)
Theorem hstage_progress C b h q : StagesOk C -> StageTotal C -> HapRun C (hapreq0 b) h q ->
  q_err q = None -> q_state q <> MDone -> exists e q', HStage C q e q' /\ hev_call e = true.
Proof.
  intros OK [Th Tt] R He Hd. pose proof (hap_run_inv C OK _ _ _ R) as I.
  destruct (q_state q) as [k| | | | |] eqn:Es; [| | | | |congruence].
  - destruct (Th (q_buf q)) as ([k' p|k' p|n st fl len l hs] & Hr); do 2 eexists;
      (split; [first [eapply SHeadWait; eassumption | eapply SHeadErr; eassumption | eapply SHead; eassumption]|reflexivity]).
  - destruct (size_ret_ex (q_buf q)) as (r & n & Hr). destruct (Z.lt_trichotomy r 0) as [L|[L|L]]; do 2 eexists;
      (split; [first [eapply SSizeErr; eassumption | eapply SSizeWait; eassumption | eapply SSize; eassumption]|reflexivity]).
  - destruct (N.eq_dec (q_curr q) 0) as [Z|Z].
    + unfold RqInv in I. rewrite Es in I. destruct I as (c & st & len & l & (x & Hh) & _ & I).
      pose proof (head_state C OK _ _ _ _ _ _ _ Hh) as Hs.
      destruct st; try (destruct I as (I & _); discriminate I).
      * destruct I as (_ & w & d & _ & g & n & p & _ & _ & _ & _ & Hc & _). lia.
      * do 2 eexists. split; [eapply SDataEnd; [exact He|exact Es|exact Z|exact (proj1 Hs)]|reflexivity].
    + destruct (q_buf q) as [|a x] eqn:Eb; do 2 eexists.
      * split; [eapply SDataWait; eassumption|reflexivity].
      * split; [apply SData with (k := 1); [exact He|exact Es|lia|rewrite Eb; cbn; lia|lia]|reflexivity].
  - destruct (crlf_ret_ex (q_buf q)) as (r & Hr). destruct (Z.lt_trichotomy r 0) as [L|[L|L]]; do 2 eexists;
      (split; [first [eapply SCrlfErr; eassumption | eapply SCrlfWait; eassumption | eapply SCrlf; eassumption]|reflexivity]).
  - destruct (Tt (q_buf q)) as ([|p|n ts] & Hr); do 2 eexists;
      (split; [first [eapply STlrWait; eassumption | eapply STlrErr; eassumption | eapply STlr; eassumption]|reflexivity]).
Qed.

Inductive hkind := KRecv | KWait | KErr | KGo.
Definition hev_kind (e : hapev) : hkind :=
  match e with EvRecv _ => KRecv | EvWait _ => KWait | EvErr _ _ => KErr | _ => KGo end.

(** Waiting, failing and going on exclude each other, for calls on one
    request.  How much goes on (a piece of data) and the position of an
    error in a size line stay open. *)
Theorem hstage_kind C q e1 q1 e2 q2 : StageFun C -> HStage C q e1 q1 -> HStage C q e2 q2 ->
  hev_call e1 = true -> hev_call e2 = true -> hev_kind e1 = hev_kind e2.
Proof.
  intros [Fh Ft] H1 H2 C1 C2.
  destruct H1; try discriminate C1; destruct H2; try discriminate C2; try congruence; try reflexivity; cbn [hev_kind].
  all: repeat match goal with
    | A : st_head _ ?x ?r, B : st_head _ ?x ?r' |- _ => pose proof (Fh _ _ _ A B); clear B
    | A : st_tlr _ ?x ?r, B : st_tlr _ ?x ?r' |- _ => pose proof (Ft _ _ _ A B); clear B
    | A : SizeRet ?x ?r ?n, B : SizeRet ?x ?r' ?n' |- _ =>
        unfold SizeRet in A, B; destruct (size_line x)
    | A : CrlfRet ?x ?r, B : CrlfRet ?x ?r' |- _ =>
        unfold CrlfRet in A, B; destruct (crlf_scan x)
    end; try congruence; try lia.
  all: match goal with E : q_buf ?q = [], L : _ <= length (q_buf ?q) |- _ => rewrite E in L; cbn in L; lia end.
Qed.
