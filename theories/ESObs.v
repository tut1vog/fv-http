(** * ES61-ES68 (file ESObs): what the front end observes, and retry policies built on it

    ES61, levels of observation ([lvl]).  Of an attempt's state
    ([ESRetryConc.ZObs] and the commit), the front end sees directly its
    own decisions and its own write side: the logical request served,
    the kind, whether the attempt is current, what it wrote, whether it
    aborted.  The rest needs evidence from outside the front end: how
    many bytes were delivered (transport feedback, [ldlv]), whether the
    back end closed its read side ([lcls]), whether the back end
    committed ([lcom], trusted confirmation).  The four levels of the
    review: [O0] (own events), [O1] (+ deliveries), [O2] (+ closes),
    [O3] (+ commit confirmations).

    ES62, observations ([oev], [ohist]).  Each concrete step yields a
    list of observations: the front end's own steps always, a back-end
    step only the changes its level shows (a delivery count that moved,
    a read side that closed, a commit); a read that only waits for more
    bytes yields nothing.  [ohist lv h z] is the observation history of
    a run.

    ES63, observation equivalence.  Two runs are equivalent at a level
    when their histories are equal ([ObsEq]); it is an equivalence
    relation; histories grow by the observations of the last step
    ([ohist_snoc]); a lower level is a projection of a higher one
    ([ohist_proj]), so equivalence at a higher level implies it at every
    lower one ([obseq_mono]).  The history determines the front end's
    view of every attempt ([es_recon]: [recon] of the history is the
    view of the state); in particular whether a retry may be decided
    ([Idle], [zn]) is observable ([obseq_decision]).

    ES65, policies on observations ([OPol]): a predicate on the history
    and the logical request.  By its type it depends only on the
    observations; that alone does not make it decidable or executable
    (ES71, [ESObsDec.Executable]).  It is
    sound ([Sound]) when it allows a retry only where [SafeRetry] does on
    the true state; then every run it authorizes ([ZOAuth]) is
    authorized by [SafeRetry] and commits every logical request at most
    once ([es_obs_amo]).

    ES66, exact implementation: at [O3] the history determines [deadb]
    of every attempt, so [SafeRetry] is a function of the history
    ([es_o3_exact]).  Below [O3] it is not: [ESObsWitness].

    ES67-ES68, the knowledge policy [KS lv o l]: every run consistent
    with [o], at a state where a retry can be decided, allows the retry
    by [SafeRetry].  It is sound ([ks_sound]) and maximal: every sound
    policy is contained in it ([ks_maximal]).  It grows with the level
    ([ks_mono]).  [KD] is a computable lower bound read off the view
    ([kd_sound], [kd_ks]): an aborted or cancelled attempt is dead at
    every level; at [O2] also an attempt whose read side closed before
    its request was delivered whole; at [O3] exactly the dead ones.

    The maximality is relative to [SafeRetry], not to logical
    at-most-once.  Model only: nothing is run against an implementation. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDMsg ESClose ESRetry ESRetrySim ESRetryConc.
Import ListNotations.

(** ** ES61: levels *)
Record lvl := Lv { ldlv : bool; lcls : bool; lcom : bool }.
Definition O0 := Lv false false false.
Definition O1 := Lv true false false.
Definition O2 := Lv true true false.
Definition O3 := Lv true true true.

Definition lle (a b : lvl) : Prop :=
  (ldlv a = true -> ldlv b = true) /\ (lcls a = true -> lcls b = true) /\ (lcom a = true -> lcom b = true).

(** ** ES62: observations *)
Inductive oev := OFront | OFirst | ORetry (l : nat) | OWrite (i n : nat) | OAbort (i : nat) | OEnd (i : nat)
               | ODlv (i d : nat) | OClose (i : nat) | OCommit (i : nat).

(** What the front end knows of an attempt. *)
Record vw := VW { v_lid : nat; v_kind : akind; v_cur : bool; v_wl : option nat; v_ab : bool;
                  v_dlv : nat; v_bcl : bool; v_com : bool }.

Definition vfresh (l : nat) (k : akind) : vw := VW l k true None false 0 false false.

Definition vupd (vs : list vw) (i : nat) (f : vw -> vw) : list vw :=
  match nth_error vs i with Some v => upd vs i (f v) | None => vs end.

Definition vstep (st : nat * list vw) (o : oev) : nat * list vw :=
  let (n, vs) := st in
  match o with
  | OFront => (n, vs)
  | OFirst => (S n, vs ++ [vfresh n AFirst])
  | ORetry l => (n, vs ++ [vfresh l ARetry])
  | OWrite i m => (n, vupd vs i (fun v => VW (v_lid v) (v_kind v) (v_cur v) (Some m) (v_ab v) (v_dlv v) (v_bcl v) (v_com v)))
  | OAbort i => (n, vupd vs i (fun v => VW (v_lid v) (v_kind v) (v_cur v) (v_wl v) true (v_dlv v) (v_bcl v) (v_com v)))
  | OEnd i => (n, vupd vs i (fun v => VW (v_lid v) (v_kind v) false (v_wl v) (v_ab v) (v_dlv v) (v_bcl v) (v_com v)))
  | ODlv i d => (n, vupd vs i (fun v => VW (v_lid v) (v_kind v) (v_cur v) (v_wl v) (v_ab v) d (v_bcl v) (v_com v)))
  | OClose i => (n, vupd vs i (fun v => VW (v_lid v) (v_kind v) (v_cur v) (v_wl v) (v_ab v) (v_dlv v) true (v_com v)))
  | OCommit i => (n, vupd vs i (fun v => VW (v_lid v) (v_kind v) (v_cur v) (v_wl v) (v_ab v) (v_dlv v) (v_bcl v) true))
  end.

Definition recon (o : list oev) : nat * list vw := fold_left vstep o (0, []).

(** Whether an attempt is dead, read off a full view. *)
Definition deadv (v : vw) : bool :=
  if v_com v then false
  else match v_wl v with
       | Some _ => v_bcl v
       | None => if v_ab v then true else if v_cur v then v_bcl v else true
       end.

(** Known dead at a level: a lower bound. *)
Definition KD (lv : lvl) (v : vw) : bool :=
  if ldlv lv && lcls lv && lcom lv then deadv v
  else v_ab v || (negb (v_cur v) && match v_wl v with None => true | Some _ => false end) ||
       (ldlv lv && lcls lv && v_bcl v && match v_wl v with Some n => Nat.ltb (v_dlv v) n | None => false end).

Definition keep (lv : lvl) (o : oev) : bool :=
  match o with ODlv _ _ => ldlv lv | OClose _ => lcls lv | OCommit _ => lcom lv | _ => true end.

Section Obs.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.

  Local Abbreviation St := (CompTrace.st A W Q').
  Local Abbreviation Stp := (CompTrace.Step A W Q' wb P mr).
  Local Abbreviation got s := (s_got A W Q' s).
  Local Abbreviation fwds s := (s_fwd A W Q' s).
  Local Abbreviation dlv s := (s_dlv A W Q' s).
  Local Abbreviation fcl s := (s_fclosed A W Q' s).
  Local Abbreviation bcl s := (s_bclosed A W Q' s).
  Local Abbreviation zat := (zat A W Q').
  Local Abbreviation zs := (zs A W Q' L).
  Local Abbreviation zev := (zev W L).
  Local Abbreviation ZS := (ZS A W Q' L).
  Local Abbreviation za := (za A W Q' L).
  Local Abbreviation zn := (zn A W Q' L).
  Local Abbreviation zk := (zk A W Q' L).
  Local Abbreviation z_s := (z_s A W Q').
  Local Abbreviation z_cur := (z_cur A W Q').
  Local Abbreviation z_lid := (z_lid A W Q').
  Local Abbreviation z_kind := (z_kind A W Q').
  Local Abbreviation zmove := (zmove A W Q').
  Local Abbreviation zend := (zend A W Q').
  Local Abbreviation zfresh := (zfresh A W Q').
  Local Abbreviation ZStep := (ZStep A W Q' L wb P mr fwd).
  Local Abbreviation ZRun := (ZRun A W Q' L wb P mr fwd).
  Local Abbreviation abs := (abs A W Q' L wb).
  Local Abbreviation babs := (babs A W Q' wb).
  Local Abbreviation Idle := (Idle A W Q').

  Definition wl (x : zat) : option nat :=
    match fwds (z_s x) with w :: _ => Some (length (wb w)) | [] => None end.

  (** *** ES62 *)
  Definition oback (lv : lvl) (i : nat) (x x' : zat) : list oev :=
    (if ldlv lv && negb (Nat.eqb (dlv (z_s x)) (dlv (z_s x'))) then [ODlv i (dlv (z_s x'))] else []) ++
    (if lcls lv && (negb (bcl (z_s x)) && bcl (z_s x')) then [OClose i] else []) ++
    (if lcom lv && Nat.ltb (length (got (z_s x))) (length (got (z_s x'))) then [OCommit i] else []).

  Definition oev_of (lv : lvl) (z : zs) (e : zev) (z' : zs) : list oev :=
    match e with
    | ZEFront _ _ _ => [OFront]
    | ZEFirst _ _ => [OFirst]
    | ZERetry _ _ l => [ORetry l]
    | ZEWrite _ _ i => match nth_error (za z') i with
                       | Some x => match wl x with Some m => [OWrite i m] | None => [] end
                       | None => [] end
    | ZEAbort _ _ i _ => [OAbort i]
    | ZEEnd _ _ i => [OEnd i]
    | ZEBack _ _ i _ => match nth_error (za z) i, nth_error (za z') i with
                        | Some x, Some x' => oback lv i x x'
                        | _, _ => [] end
    end.

  Fixpoint ohist (lv : lvl) (h : list (zs * zev)) (zf : zs) : list oev :=
    match h with
    | [] => []
    | (z, e) :: r => oev_of lv z e (match r with (z', _) :: _ => z' | [] => zf end) ++ ohist lv r zf
    end.

  Lemma ohist_snoc lv h z e z' : ohist lv (h ++ [(z, e)]) z' = ohist lv h z ++ oev_of lv z e z'.
  Proof.
    induction h as [|[a b] r IH]; [cbn; rewrite app_nil_r; reflexivity|].
    cbn [app ohist]. rewrite IH, app_assoc. f_equal. f_equal. destruct r as [|[c d] r']; reflexivity.
  Qed.

  (** *** ES63: equivalence, projection *)
  Definition ObsEq (lv : lvl) (z : zs) (h : list (zs * zev)) (z' : zs) (h' : list (zs * zev)) : Prop :=
    ohist lv h z = ohist lv h' z'.

  Lemma obseq_refl lv z h : ObsEq lv z h z h. Proof. reflexivity. Qed.
  Lemma obseq_sym lv z h z' h' : ObsEq lv z h z' h' -> ObsEq lv z' h' z h. Proof. intros E. symmetry. exact E. Qed.
  Lemma obseq_trans lv z h z' h' z'' h'' : ObsEq lv z h z' h' -> ObsEq lv z' h' z'' h'' -> ObsEq lv z h z'' h''.
  Proof. intros E E'. exact (eq_trans E E'). Qed.

  Lemma filt1 lo o b c : (keep lo o = true -> b = true) ->
    filter (keep lo) (if b && c then [o] else []) = if keep lo o && c then [o] else [].
  Proof. intros H. destruct (keep lo o) eqn:K, b, c; cbn; rewrite ?K; try reflexivity. discriminate (H eq_refl). Qed.

  Lemma proj_oev lo hi z e z' : lle lo hi -> filter (keep lo) (oev_of hi z e z') = oev_of lo z e z'.
  Proof.
    intros (D & C & K). destruct e as [q| |l|i|i k|i e|i]; cbn [oev_of]; try reflexivity.
    - destruct (nth_error (za z') i) as [x|]; [|reflexivity]. destruct (wl x); reflexivity.
    - destruct (nth_error (za z) i) as [x|]; [|reflexivity]. destruct (nth_error (za z') i) as [x'|]; [|reflexivity].
      unfold oback. rewrite !filter_app, !filt1 by assumption. reflexivity.
  Qed.

  Theorem ohist_proj lo hi h z : lle lo hi -> filter (keep lo) (ohist hi h z) = ohist lo h z.
  Proof.
    intros Le. induction h as [|[a b] r IH]; [reflexivity|]. cbn [ohist]. rewrite filter_app, IH, proj_oev by exact Le. reflexivity.
  Qed.

  Corollary obseq_mono lo hi z h z' h' : lle lo hi -> ObsEq hi z h z' h' -> ObsEq lo z h z' h'.
  Proof. intros Le E. unfold ObsEq. rewrite <- (ohist_proj lo hi h z Le), <- (ohist_proj lo hi h' z' Le), E. reflexivity. Qed.

  (** *** ES63: the history determines the view *)
  Definition zview (lv : lvl) (x : zat) : vw :=
    VW (z_lid x) (z_kind x) (z_cur x) (wl x) (fcl (z_s x))
       (if ldlv lv then dlv (z_s x) else 0) (if lcls lv then bcl (z_s x) else false)
       (if lcom lv then Nat.ltb 0 (length (got (z_s x))) else false).

  Definition vst (lv : lvl) (z : zs) : nat * list vw := (zn z, map (zview lv) (za z)).

  Lemma map_upd {T U} (f : T -> U) a i x : map f (upd a i x) = upd (map f a) i (f x).
  Proof. unfold upd. rewrite map_app, firstn_map, skipn_map. reflexivity. Qed.

  Lemma vupd_map lv a i x x' f : nth_error a i = Some x -> f (zview lv x) = zview lv x' ->
    vupd (map (zview lv) a) i f = map (zview lv) (upd a i x').
  Proof. intros E F. unfold vupd. rewrite nth_error_map, E. cbn. rewrite F, map_upd. reflexivity. Qed.

  Lemma stp_read s e s' : Stp s e s' -> e = ERead W ->
    fwds s' = fwds s /\ fcl s' = fcl s /\ dlv s' = dlv s /\ (bcl s = true -> bcl s' = true).
  Proof. intros St Ee. destruct St; try discriminate Ee; cbn; repeat split; auto; intros B; congruence. Qed.

  Lemma upd_same {T} (l : list T) i v : nth_error l i = Some v -> upd l i v = l.
  Proof.
    revert l. induction i as [|i IH]; intros [|y l] E; try discriminate E; cbn in E |- *.
    - injection E as ->. reflexivity.
    - unfold upd in *. cbn. f_equal. exact (IH l E).
  Qed.

  Lemma upd_upd {T} (l : list T) i v v' : i < length l -> upd (upd l i v) i v' = upd l i v'.
  Proof.
    revert l. induction i as [|i IH]; intros [|y l] Li; cbn in Li; try lia; [reflexivity|].
    unfold upd in *. cbn. f_equal. apply IH. lia.
  Qed.

  Definition vapply (v : vw) (o : oev) : vw :=
    match o with
    | ODlv _ d => VW (v_lid v) (v_kind v) (v_cur v) (v_wl v) (v_ab v) d (v_bcl v) (v_com v)
    | OClose _ => VW (v_lid v) (v_kind v) (v_cur v) (v_wl v) (v_ab v) (v_dlv v) true (v_com v)
    | OCommit _ => VW (v_lid v) (v_kind v) (v_cur v) (v_wl v) (v_ab v) (v_dlv v) (v_bcl v) true
    | _ => v
    end.

  Definition AtI (i : nat) (o : oev) : Prop := match o with ODlv j _ | OClose j | OCommit j => j = i | _ => False end.

  Lemma fold_vupd i os : Forall (AtI i) os -> forall n vs v, i < length vs ->
    fold_left vstep os (n, upd vs i v) = (n, upd vs i (fold_left vapply os v)).
  Proof.
    induction 1 as [|o os Ao Fo IH]; intros n vs v Li; [reflexivity|]. cbn [fold_left].
    assert (St : vstep (n, upd vs i v) o = (n, upd vs i (vapply v o))).
    { destruct o; cbn in Ao |- *; try contradiction; subst; unfold vupd;
      rewrite nth_upd, Nat.eqb_refl by exact Li; rewrite upd_upd by exact Li; reflexivity. }
    rewrite St. apply IH. exact Li.
  Qed.

  Lemma oback_at lv i x x' : Forall (AtI i) (oback lv i x x').
  Proof.
    unfold oback. apply Forall_app. split; [destruct (_ && _); [constructor; [reflexivity|constructor]|constructor]|].
    apply Forall_app. split; (destruct (_ && _); [constructor; [reflexivity|constructor]|constructor]).
  Qed.

  Lemma back_view lv i x x' : z_lid x' = z_lid x -> z_kind x' = z_kind x -> z_cur x' = z_cur x -> wl x' = wl x ->
    fcl (z_s x') = fcl (z_s x) -> (bcl (z_s x) = true -> bcl (z_s x') = true) ->
    (length (got (z_s x')) = length (got (z_s x)) \/ length (got (z_s x)) < length (got (z_s x'))) ->
    fold_left vapply (oback lv i x x') (zview lv x) = zview lv x'.
  Proof.
    intros El Ek Ec Ew Ef Bm Gg. unfold oback, zview. rewrite El, Ek, Ec, Ew, Ef.
    destruct (bcl (z_s x)) eqn:B0, (bcl (z_s x')) eqn:B1;
      [| discriminate (Bm eq_refl) | |].
    all: destruct (ldlv lv), (lcls lv), (lcom lv);
         destruct (Nat.eqb_spec (dlv (z_s x)) (dlv (z_s x'))) as [Dd|Dd];
         destruct (Nat.ltb_spec (length (got (z_s x))) (length (got (z_s x')))) as [Lt|Ge];
         cbn [andb negb app fold_left vapply v_lid v_kind v_cur v_wl v_ab v_dlv v_bcl v_com];
         rewrite ?Dd; try reflexivity; f_equal;
         try (symmetry; apply Nat.ltb_lt; lia);
         destruct Gg as [Gg|Gg]; try lia; rewrite Gg; reflexivity.
  Qed.

  Lemma vstep_step lv z e z' : ZStep z e z' -> fold_left vstep (oev_of lv z e z') (vst lv z) = vst lv z'.
  Proof.
    intros St. destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k i x r s' E Cu F0 Er Sw
                                |c n a k i x r k0 s' E Cu F0 Er Sa|c n a k i x e s' E B Sb Eg|c n a k i x q s' E Sr Eg
                                |c n a k i x E Cu]; unfold vst; cbn [oev_of za zn].
    - reflexivity.
    - cbn. rewrite map_app. cbn. unfold zview, vfresh, wl. cbn. destruct (ldlv lv), (lcls lv), (lcom lv); reflexivity.
    - cbn. rewrite map_app. cbn. unfold zview, vfresh, wl. cbn. destruct (ldlv lv), (lcls lv), (lcom lv); reflexivity.
    - destruct (stp_write _ _ _ _ _ _ _ _ _ Sw) as (Ef & Eg & Fc & Fc' & _ & Ed & Eb).
      assert (Li : i < length a) by exact (nth_some_lt _ _ _ E).
      rewrite nth_upd, Nat.eqb_refl by exact Li. unfold wl at 1. cbn [zmove z_s]. rewrite Ef, F0. cbn.
      f_equal. apply (vupd_map lv a i x (zmove x s')); [exact E|].
      unfold zview, wl. cbn [zmove z_s z_lid z_kind z_cur v_lid v_kind v_cur v_ab v_dlv v_bcl v_com].
      rewrite Ef, F0, Eg, Fc, Fc', Ed, Eb. reflexivity.
    - destruct (stp_abort _ _ _ _ _ _ _ _ _ _ Sa) as (Ef & Eg & Fc & Fc' & Eb).
      cbn. f_equal. apply (vupd_map lv a i x (zmove x s')); [exact E|].
      assert (Ed : dlv s' = dlv (z_s x)) by (inversion Sa; reflexivity).
      unfold zview, wl. cbn [zmove z_s z_lid z_kind z_cur v_lid v_kind v_cur v_wl v_ab v_dlv v_bcl v_com].
      rewrite Ef, Eg, Fc', Ed, Eb. reflexivity.
    - destruct (stp_bev _ _ _ _ _ _ _ _ _ Sb B) as (Ef & Efc & _ & _ & Bm).
      assert (Li : i < length a) by exact (nth_some_lt _ _ _ E).
      rewrite E, nth_upd, Nat.eqb_refl by exact Li.
      rewrite <- (upd_same (map (zview lv) a) i (zview lv x)) by (rewrite nth_error_map, E; reflexivity).
      rewrite fold_vupd by (exact (oback_at lv i x (zmove x s')) || (rewrite length_map; exact Li)).
      rewrite map_upd. f_equal. f_equal. apply back_view; try reflexivity; cbn [zmove z_s].
      + unfold wl. cbn. rewrite Ef. reflexivity.
      + exact Efc.
      + exact Bm.
      + left. rewrite Eg. reflexivity.
    - destruct (stp_read _ _ _ Sr eq_refl) as (Ef & Efc & _ & Bm).
      assert (Li : i < length a) by exact (nth_some_lt _ _ _ E).
      rewrite E, nth_upd, Nat.eqb_refl by exact Li.
      rewrite <- (upd_same (map (zview lv) a) i (zview lv x)) by (rewrite nth_error_map, E; reflexivity).
      rewrite fold_vupd by (exact (oback_at lv i x (zmove x s')) || (rewrite length_map; exact Li)).
      rewrite map_upd. f_equal. f_equal. apply back_view; try reflexivity; cbn [zmove z_s].
      + unfold wl. cbn. rewrite Ef. reflexivity.
      + exact Efc.
      + exact Bm.
      + right. rewrite Eg, length_app. cbn. lia.
    - cbn. f_equal. apply (vupd_map lv a i x (zend x)); [exact E|]. reflexivity.
  Qed.

  Theorem es_recon lv z h : ZRun z h -> recon (ohist lv h z) = vst lv z.
  Proof.
    induction 1 as [|z z' h e Zr IH St]; [reflexivity|].
    unfold recon. rewrite ohist_snoc, fold_left_app. fold (recon (ohist lv h z)). rewrite IH. exact (vstep_step lv z e z' St).
  Qed.

  Corollary obseq_view lv z h z' h' : ZRun z h -> ZRun z' h' -> ObsEq lv z h z' h' -> vst lv z = vst lv z'.
  Proof. intros Rz Rz' E. rewrite <- (es_recon lv z h Rz), <- (es_recon lv z' h' Rz'). f_equal. exact E. Qed.

  (** Whether a retry can be decided is observable. *)
  Lemma idle_view lv z : Idle (za z) <-> forall v, In v (snd (vst lv z)) -> v_cur v = false.
  Proof.
    unfold vst. cbn [snd]. split.
    - intros I v Iv. apply in_map_iff in Iv as (x & <- & Ix). exact (I x Ix).
    - intros H x Ix. exact (H (zview lv x) (in_map _ _ _ Ix)).
  Qed.

  Theorem obseq_decision lv z h z' h' l : ZRun z h -> ZRun z' h' -> ObsEq lv z h z' h' ->
    (Idle (za z) /\ l < zn z) <-> (Idle (za z') /\ l < zn z').
  Proof.
    intros Rz Rz' E. pose proof (obseq_view lv z h z' h' Rz Rz' E) as V.
    rewrite (idle_view lv z), (idle_view lv z'), V. unfold vst in V. injection V as Vn _. rewrite Vn. tauto.
  Qed.

  (** *** [deadb] read off the view at [O3] *)
  Lemma deadb_view x : deadb (babs x) = deadv (zview O3 x).
  Proof.
    unfold babs, deadb, deadv, zview, cst, wl. cbn [a_st a_rcl v_com v_wl v_ab v_cur v_bcl O3 ldlv lcls lcom].
    destruct (Nat.ltb 0 (length (got (z_s x)))); [reflexivity|].
    destruct (fwds (z_s x)) as [|w r]; [|destruct (Nat.leb _ _); reflexivity].
    destruct (fcl (z_s x)); [reflexivity|]. destruct (z_cur x); reflexivity.
  Qed.

  Lemma safe_view z l : rp_allow SafeRetry (ra _ _ (abs z)) l <->
    forall v, In v (snd (vst O3 z)) -> v_lid v = l -> deadv v = true.
  Proof.
    unfold vst. cbn [abs ra snd rp_allow SafeRetry]. split.
    - intros H v Iv El. apply in_map_iff in Iv as (x & <- & Ix). rewrite <- deadb_view. exact (H (babs x) (in_map _ _ _ Ix) El).
    - intros H y Iy El. apply in_map_iff in Iy as (x & <- & Ix). rewrite deadb_view. exact (H (zview O3 x) (in_map _ _ _ Ix) El).
  Qed.

  (** *** ES65: policies on observations *)
  Definition OPol := list oev -> nat -> Prop.

  Definition Sound (lv : lvl) (Pol : OPol) : Prop :=
    forall z h l, ZRun z h -> Idle (za z) -> l < zn z -> Pol (ohist lv h z) l -> rp_allow SafeRetry (ra _ _ (abs z)) l.

  (** A concrete run is authorized by [Pol] when every retry is allowed on the history observed before it. *)
  Definition ZOAuth (lv : lvl) (Pol : OPol) (h : list (zs * zev)) : Prop :=
    forall h1 z0 l h2, h = h1 ++ (z0, ZERetry W L l) :: h2 -> Pol (ohist lv h1 z0) l.

  Lemma zoauth_nth lv Pol h : (forall j z0 l, nth_error h j = Some (z0, ZERetry W L l) -> Pol (ohist lv (firstn j h) z0) l) ->
    ZOAuth lv Pol h.
  Proof.
    intros H h1 z0 l h2 E. specialize (H (length h1) z0 l). rewrite E in H.
    rewrite nth_error_app2, Nat.sub_diag in H by lia. rewrite firstn_app, Nat.sub_diag, firstn_O, app_nil_r, firstn_all in H.
    exact (H eq_refl).
  Qed.

  Lemma zrun_split z h : ZRun z h -> forall h1 z0 e h2, h = h1 ++ (z0, e) :: h2 -> ZRun z0 h1 /\ exists z1, ZStep z0 e z1.
  Proof.
    induction 1 as [|z z' h e Zr IH St]; intros h1 z0 e0 h2 E; [destruct h1; discriminate E|].
    destruct (List.rev h2) as [|p r] eqn:Rh.
    - apply (f_equal (@List.rev _)) in Rh. rewrite List.rev_involutive in Rh. cbn in Rh. subst h2.
      apply app_inj_tail in E as (-> & Ep). injection Ep as -> ->. split; [exact Zr|exists z'; exact St].
    - apply (f_equal (@List.rev _)) in Rh. rewrite List.rev_involutive in Rh. cbn in Rh. subst h2.
      rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as (E & _). exact (IH h1 z0 e0 (List.rev r) E).
  Qed.

  Theorem es_obs_auth lv Pol z h : Sound lv Pol -> ZRun z h -> ZOAuth lv Pol h -> ZAuth A W Q' L wb SafeRetry h.
  Proof.
    intros S Zr Au z0 l I. apply in_split in I as (h1 & h2 & E). destruct (zrun_split z h Zr h1 z0 _ h2 E) as (R0 & z1 & St).
    assert (D : Idle (za z0) /\ l < zn z0).
    { inversion St; subst. cbn. split; assumption. }
    exact (S z0 h1 l R0 (proj1 D) (proj2 D) (Au h1 z0 l h2 E)).
  Qed.

  (** *** ES67-ES68: the knowledge policy *)
  Definition KS (lv : lvl) : OPol := fun o l =>
    forall z h, ZRun z h -> ohist lv h z = o -> Idle (za z) -> l < zn z -> rp_allow SafeRetry (ra _ _ (abs z)) l.

  Theorem ks_sound lv : Sound lv (KS lv).
  Proof. intros z h l Rz I Lt K. exact (K z h Rz eq_refl I Lt). Qed.

  Theorem ks_maximal lv Pol : Sound lv Pol -> forall o l, Pol o l -> KS lv o l.
  Proof. intros S o l Po z h Rz E I Lt. subst o. exact (S z h l Rz I Lt Po). Qed.

  Theorem ks_mono lo hi z h l : lle lo hi -> ZRun z h -> KS lo (ohist lo h z) l -> KS hi (ohist hi h z) l.
  Proof.
    intros Le Rz K z' h' Rz' E. apply (K z' h' Rz'). rewrite <- (ohist_proj lo hi h' z' Le), E, (ohist_proj lo hi h z Le). reflexivity.
  Qed.

  (** ES66, possibility: at [O3], [SafeRetry] is a function of the history. *)
  Theorem es_o3_exact z h l : ZRun z h -> Idle (za z) -> l < zn z ->
    (KS O3 (ohist O3 h z) l <-> rp_allow SafeRetry (ra _ _ (abs z)) l).
  Proof.
    intros Rz I Lt. split; [intros K; exact (K z h Rz eq_refl I Lt)|].
    intros S z' h' Rz' E I' Lt'. apply safe_view. pose proof (obseq_view O3 z' h' z h Rz' Rz E) as V. rewrite V. apply safe_view. exact S.
  Qed.

  (** An aborted connection carries no complete write. *)
  Lemma es_z_abort_nofwd z h : ZRun z h -> forall x, In x (za z) -> fcl (z_s x) = true -> fwds (z_s x) = [].
  Proof.
    induction 1 as [|z z' h e Zr IH St]; [intros x []|].
    destruct St as [c n a k q|c n a k Id Ln|c n a k l Id Ll|c n a k i x r s' E Cu F0 Er Sw
                   |c n a k i x r k0 s' E Cu F0 Er Sa|c n a k i x e s' E B Sb Eg|c n a k i x q s' E Sr Eg
                   |c n a k i x E Cu]; cbn [za] in *; intros y Iy Fy.
    - exact (IH y Iy Fy).
    - apply in_app_or in Iy as [Iy|[<-|[]]]; [exact (IH y Iy Fy)|discriminate Fy].
    - apply in_app_or in Iy as [Iy|[<-|[]]]; [exact (IH y Iy Fy)|discriminate Fy].
    - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy Fy)]. cbn in Fy.
      destruct (stp_write _ _ _ _ _ _ _ _ _ Sw) as (_ & _ & _ & Fc' & _). congruence.
    - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy Fy)]. cbn.
      destruct (stp_abort _ _ _ _ _ _ _ _ _ _ Sa) as (Ef & _). rewrite Ef. exact F0.
    - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy Fy)]. cbn in Fy |- *.
      destruct (stp_bev _ _ _ _ _ _ _ _ _ Sb B) as (Ef & Efc & _). rewrite Ef. rewrite Efc in Fy.
      exact (IH x (nth_error_In _ _ E) Fy).
    - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy Fy)]. cbn in Fy |- *.
      destruct (stp_read _ _ _ Sr eq_refl) as (Ef & Efc & _). rewrite Ef. rewrite Efc in Fy.
      exact (IH x (nth_error_In _ _ E) Fy).
    - apply in_upd in Iy as [->|Iy]; [|exact (IH y Iy Fy)]. exact (IH x (nth_error_In _ _ E) Fy).
  Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    (** [KD] is sound: what it calls dead is dead. *)
    Lemma kd_dead lv z h x : ZRun z h -> In x (za z) -> KD lv (zview lv x) = true -> deadb (babs x) = true.
    Proof.
      intros Zr Ix K. unfold KD in K.
      destruct (ldlv lv && lcls lv && lcom lv) eqn:Full.
      { apply andb_true_iff in Full as (F12 & F3). apply andb_true_iff in F12 as (F1 & F2).
        rewrite deadb_view. unfold zview in K |- *. rewrite F1, F2, F3 in K. exact K. }
      destruct (es_zinv _ _ _ _ _ _ _ _ _ _ _ Hf Hs _ _ Zr) as (_ & Ok & _). destruct (Ok x Ix) as (_ & Xe & L1 & _).
      pose proof (got_le_fwds _ _ _ _ _ _ _ _ _ Hf Hs _ _ Xe) as Lg.
      pose proof (es_z_abort_nofwd z h Zr x Ix) as AbF.
      unfold zview, wl in K. cbn [v_ab v_cur v_wl v_bcl v_dlv] in K. unfold babs, deadb, cst. cbn [a_st a_rcl].
      destruct (fwds (z_s x)) as [|w [|w' r']] eqn:Fx; cbn [length] in Lg, L1; try lia.
      - assert (G0 : Nat.ltb 0 (length (got (z_s x))) = false) by (apply Nat.ltb_ge; lia). rewrite G0.
        destruct (fcl (z_s x)); [reflexivity|]. destruct (z_cur x); cbn in K; [|reflexivity].
        destruct (ldlv lv), (lcls lv); cbn in K; rewrite ?andb_false_r in K; discriminate K.
      - assert (Fc : fcl (z_s x) = false) by (destruct (fcl (z_s x)); [discriminate (AbF eq_refl)|reflexivity]).
        rewrite Fc in K. cbn [orb negb andb] in K.
        destruct (ldlv lv) eqn:D1, (lcls lv) eqn:D2; cbn [andb orb negb] in K; rewrite ?andb_false_r, ?orb_false_l in K; try discriminate K.
        apply andb_true_iff in K as (B & Lt). apply Nat.ltb_lt in Lt.
        destruct (Nat.ltb_spec 0 (length (got (z_s x)))) as [Gp|G0].
        + exfalso. pose proof (committed_delivered _ _ _ _ wb view R P mr Hf Hs _ 0 (exec_reach _ _ _ _ _ _ _ _ Xe) Gp) as D.
          rewrite Fx in D. cbn in D. rewrite app_nil_r in D. lia.
        + destruct (Nat.leb_spec (length (wb w)) (dlv (z_s x))); [lia|exact B].
    Qed.

    Theorem kd_sound lv : Sound lv (fun o l => forall v, In v (snd (recon o)) -> v_lid v = l -> KD lv v = true).
    Proof.
      intros z h l Zr _ _ K a Ia El. rewrite (es_recon lv z h Zr) in K. cbn [abs ra] in Ia.
      apply in_map_iff in Ia as (x & <- & Ix). apply (kd_dead lv z h x Zr Ix).
      apply K; [exact (in_map _ _ _ Ix)|exact El].
    Qed.

    Corollary kd_ks lv o l : (forall v, In v (snd (recon o)) -> v_lid v = l -> KD lv v = true) -> KS lv o l.
    Proof. exact (ks_maximal lv _ (kd_sound lv) o l). Qed.

    Theorem es_obs_logical lv Pol z h : Sound lv Pol -> ZRun z h -> ZOAuth lv Pol h -> ZLogicalAMO A W Q' L z.
    Proof. intros S Zr Au. exact (es_z_safe _ _ _ _ _ _ _ _ _ _ _ Hf Hs z h Zr (es_obs_auth lv Pol z h S Zr Au)). Qed.
  End Contract.
End Obs.
