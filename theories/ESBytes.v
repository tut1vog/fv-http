(** * ES152-ES159 (file ESBytes): response bytes under the generation model

    ES-V-G.  In [ESGen] (ES-V-F) a response is an abstract value [Rsp]
    with a flag [fin]; the front end receives the value the back end
    generated.  Here the back end writes bytes and the front end parses
    them; which response the front end obtains, and where it ends, come
    from the bytes.

    ES152 the state [bstate]: per slot, the back end's unflushed bytes
    [b_out], the bytes on the wire not yet consumed [b_wire], whether the
    back end closed ([b_eof]), whether the front end stopped reading
    ([b_stop]), the parsed deliveries [b_dl]; ghost: the contexts the back
    end wrote with ([b_wc]) and whether it wrote a close-delimited
    response ([b_last]).  The front end reads none of the ghost fields.
    ES153 parametric writer [ser cx x] and reader [rd cx eof bytes]
    (response, rest, keep-reading); the context [cx] is what the request
    tells about its response (in HTTP, the method).  The back end takes
    it from its commit ([qctx]); the front end from the request it
    dispatched ([lctx]), found by its own dispatch record.
    ES154 the framing contract [RdOnline]: on any prefix of a
    well-formed write ([wok]) followed by later writes, the reader either
    waits/refuses or returns the written response (up to [eqv]) and stops
    exactly at its end.  It has no EOF condition: that a close-delimited
    response ([cls]) is read only once the back end closed is the separate
    contract [ESTerm.RdEof] (ES163); that it is the last write is [BGen]'s
    guard ([ESTerm.cls_last]).  [Hcx]: the back end's context
    of a commit is the front end's context of the request it is related
    to ([R]).
    ES155 the RFC instance and the exchange mapping are in [ESBytesRFC].
    ES156 incremental delivery: [BFlush k n] moves any number of bytes to
    the wire; [bread_enabled]: a read the front end can perform (its own
    guard) is a read of [ESGen]; the queue update by the parsed
    response's [fin] is the abstract one ([bread_fin]).
    ES157 [bytes_proj]: an [INVEvent.ObsFwdSim] into [ESGen];
    [bytes_resp_proj]: composed with [ESGen.gen_proj] by
    [INVInterval.obsfwdsim_compose], into [ESResp].
    ES158 [binv]: the unread bytes of a slot are exactly the writes of
    the generated, unread responses; [bread_exact]: a read consumes the
    write of the response at the read position and returns it;
    [bytes_tiling], [bytes_owned]: in a slot's byte stream every
    position belongs to exactly one generated response ([INVInterval]).
    ES159 [bytes_queue], [bytes_e2e], [bytes_e2e_full]: [gen_queue],
    [gen_e2e], [gen_e2e_full] for byte-level runs, with the parsed
    response related to the generated one.
    [stop_no_read], [stop_persist]: after a response that does not keep
    the connection in HTTP (a tunnel, a close), the front end reads
    nothing more from that slot until it is opened again.

    No HTTP/2, retry or failure recovery; the reader contract and [Hcx]
    are premises.  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp
  INVCore INVEvent INVChain INVInterval ESGen.
Import ListNotations.

Definition fupd {T} (f : nat -> T) (k : nat) (x : T) : nat -> T := fun j => if Nat.eqb j k then x else f j.
Lemma fupd_same {T} (f : nat -> T) k x : fupd f k x k = x.
Proof. unfold fupd. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma fupd_other {T} (f : nat -> T) k x j : j <> k -> fupd f k x j = f j.
Proof. intros N. unfold fupd. destruct (Nat.eqb_spec j k); [contradiction|reflexivity]. Qed.

Section Bytes.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.
  Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
  Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
  Variable eqv : Rsp -> Rsp -> Prop.
  Variables (qctx : Q' -> Ctx) (lctx : L -> Ctx).

  Local Abbreviation F := (fstate A W Q' L Rsp).
  Local Abbreviation FE := (fev W L Rsp).
  Local Abbreviation FSt := (FStep A W Q' L wb P mr fwd Rsp fin).
  Local Abbreviation FI := (fun f : F => f = finit A W Q' L N Rsp).
  Local Abbreviation FReach := (Reach F FE FI FSt).
  Local Abbreviation VSt := (VStep A W Q' L wb P mr fwd Rsp fin).
  Local Abbreviation fv := (f_v A W Q' L Rsp).
  Local Abbreviation fgen := (f_gen A W Q' L Rsp).
  Local Abbreviation fbn := (f_bn A W Q' L Rsp).
  Local Abbreviation frd := (f_rd A W Q' L Rsp).
  Local Abbreviation vu := (v_u A W Q' L Rsp).
  Local Abbreviation vr := (v_r A W Q' L Rsp).
  Local Abbreviation vsent := (v_sent A W Q' L Rsp).
  Local Abbreviation vdl := (v_dl A W Q' L Rsp).
  Local Abbreviation uslots := (u_slots A W Q' L).
  Local Abbreviation ulog := (u_log A W Q' L).
  Local Abbreviation udisp := (u_disp A W Q' L).
  Local Abbreviation usub := (u_sub A W Q' L).
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation rgen := (r_gen A W Q').
  Local Abbreviation rin := (rin Rsp).
  Local Abbreviation rpos := (rpos Rsp).
  Local Abbreviation rq := (rq Rsp).
  Local Abbreviation rg := (rg Rsp).
  Local Abbreviation fc := (fc Rsp fin).
  Local Abbreviation drsp := (d_rsp Rsp).

  (** ** ES152-ES153: state, events, steps *)
  Record bstate := BS { b_f : F; b_out : nat -> list B; b_wire : nat -> list B; b_eof : nat -> bool; b_stop : nat -> bool;
                        b_wc : nat -> list Ctx; b_last : nat -> bool; b_dl : list Rsp }.
  Definition binit : bstate := BS (finit A W Q' L N Rsp) (fun _ => []) (fun _ => []) (fun _ => false) (fun _ => false)
                                  (fun _ => []) (fun _ => false) [].

  Inductive bev := BReq (e : uev W L) | BGen (k : nat) (x : Rsp) | BFlush (k n : nat) | BClose (k : nat) | BRead (k : nat).

  Inductive BStep : bstate -> bev -> bstate -> Prop :=
  | BSReq f f' o w eo st wc la dl e : FSt f (FEV W L Rsp (VEU W L Rsp e)) f' -> (forall k, e <> UEOpen W L k) ->
      BStep (BS f o w eo st wc la dl) (BReq e) (BS f' o w eo st wc la dl)
  | BSOpen f f' o w eo st wc la dl k : FSt f (FEV W L Rsp (VEU W L Rsp (UEOpen W L k))) f' ->
      BStep (BS f o w eo st wc la dl) (BReq (UEOpen W L k))
            (BS f' (fupd o k []) (fupd w k []) (fupd eo k false) (fupd st k false) (fupd wc k []) (fupd la k false) dl)
  (** The back end answers the commit it is at ([FGen]'s guard), with
      that commit's context, by a well-formed write. *)
  | BSGen f f' o w eo st wc la dl k x g c m le : FSt f (FEGen W L Rsp k x) f' ->
      nth_error (uslots (vu (fv f))) k = Some (SL g (Some c)) -> nth_error (ulog (vu (fv f))) m = Some le ->
      l_slot Q' le = k -> l_gen Q' le = rgen c -> l_idx Q' le = fbn f k ->
      la k = false -> eo k = false -> wok (qctx (l_q Q' le)) x ->
      BStep (BS f o w eo st wc la dl) (BGen k x)
            (BS f' (fupd o k (o k ++ ser (qctx (l_q Q' le)) x)) w eo st (fupd wc k (wc k ++ [qctx (l_q Q' le)]))
                (fupd la k (cls (qctx (l_q Q' le)) x)) dl)
  | BSFlush f o w eo st wc la dl k n :
      BStep (BS f o w eo st wc la dl) (BFlush k n) (BS f (fupd o k (skipn n (o k))) (fupd w k (w k ++ firstn n (o k))) eo st wc la dl)
  | BSClose f o w eo st wc la dl k : o k = [] ->
      BStep (BS f o w eo st wc la dl) (BClose k) (BS f o w (fupd eo k true) st wc la dl)
  (** The front end reads with the context of the request at the head of
      its queue, found by its dispatch record. *)
  | BSRead f f' o w eo st wc la dl k g c j cl rest p g0 r x rest' kp :
      nth_error (uslots (vu (fv f))) k = Some (SL g (Some c)) -> rq (vr (fv f) k) = (j, cl) :: rest ->
      In (k, rg (vr (fv f) k), j, p) (vsent (fv f)) -> nth_error (udisp (vu (fv f))) p = Some (g0, r) ->
      st k = false -> rd (lctx r) (eo k) (w k) = Some (x, rest', kp) ->
      FSt f (FEV W L Rsp (VERead W L Rsp k)) f' ->
      BStep (BS f o w eo st wc la dl) (BRead k) (BS f' o (fupd w k rest') eo (fupd st k (negb kp)) wc la (dl ++ [x])).

  Local Abbreviation BI := (fun b : bstate => b = binit).
  Local Abbreviation BReach := (Reach bstate bev BI BStep).

  (** ** ES157: projection to [ESGen] *)
  Definition bobs (e : bev) : option FE :=
    match e with
    | BReq e0 => Some (FEV W L Rsp (VEU W L Rsp e0))
    | BGen k x => Some (FEGen W L Rsp k x)
    | BRead k => Some (FEV W L Rsp (VERead W L Rsp k))
    | _ => None
    end.

  Theorem bytes_proj : ObsFwdSim F FE bstate bev FE FI FSt BI BStep (fun e => Some e) bobs (fun b f => f = b_f b).
  Proof.
    split; [intros b ->; exists (finit A W Q' L N Rsp); split; reflexivity|].
    intros b f e b' _ -> St. destruct St; cbn [b_f bobs];
      solve [ eexists [_], _; split; [eapply STStep; [eassumption|apply STRefl]|split; reflexivity]
            | exists [], f; split; [apply STRefl|split; reflexivity] ].
  Qed.

  Theorem bytes_freach b : BReach b -> FReach (b_f b).
  Proof.
    intros H. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ (obsfwdsim_star _ _ _ _ _ _ _ _ _ _ _ _ bytes_proj) b H) as (f & Hf & ->). exact Hf.
  Qed.

  (** Into [ESResp], through [ESGen]. *)
  Definition bobsv (e : bev) : option (vev W L Rsp) := match bobs e with Some e0 => fobs W L Rsp e0 | None => None end.

  Theorem bytes_proj_v : ObsFwdSim F FE bstate bev (vev W L Rsp) FI FSt BI BStep (fobs W L Rsp) bobsv (fun b f => f = b_f b).
  Proof.
    split; [intros b ->; exists (finit A W Q' L N Rsp); split; reflexivity|].
    intros b f e b' _ -> St. destruct St; cbn [b_f bobsv bobs];
      solve [ eexists [_], _; split; [eapply STStep; [eassumption|apply STRefl]|split; reflexivity]
            | exists [], f; split; [apply STRefl|split; reflexivity] ].
  Qed.

  Theorem bytes_resp_proj : ObsFwdSim (vst A W Q' L Rsp) (vev W L Rsp) bstate bev (vev W L Rsp)
    (fun v => v = vinit A W Q' L N Rsp) VSt BI BStep (fun e => Some e) bobsv
    (RC (vst A W Q' L Rsp) F FE bstate FI FSt (fun b f => f = b_f b) (fun f v => v = fv f)).
  Proof. exact (obsfwdsim_compose _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bytes_proj_v (gen_proj A W Q' L wb P mr fwd N Rsp fin)). Qed.

  (** ** Step shapes of [ESGen] *)
  Lemma fstep_read f k f' : FSt f (FEV W L Rsp (VERead W L Rsp k)) f' ->
    exists v', VSt (fv f) (VERead W L Rsp k) v' /\ f' = FS A W Q' L Rsp v' (fgen f) (fbn f) (frd f ++ [rpos (vr (fv f) k)]).
  Proof. intros St. inversion St; subst. eexists. split; [eassumption|reflexivity]. Qed.

  Lemma fstep_gen f k x f' : FSt f (FEGen W L Rsp k x) f' ->
    exists v', VSt (fv f) (VEResp W L Rsp k x) v' /\ fv f' = v'.
  Proof. intros St. inversion St; subst. eexists. split; [eassumption|reflexivity]. Qed.

  Lemma fstep_req f e f' : FSt f (FEV W L Rsp (VEU W L Rsp e)) f' -> VSt (fv f) (VEU W L Rsp e) (fv f').
  Proof. intros St. inversion St; subst; assumption. Qed.

  (** ** ES158: the byte invariant *)
  Definition sers (l : list (Ctx * Rsp)) : list B := concat (map (fun p => ser (fst p) (snd p)) l).

  Lemma sers_app a b : sers (a ++ b) = sers a ++ sers b.
  Proof. unfold sers. rewrite map_app, concat_app. reflexivity. Qed.

  Lemma combine_snoc {X Y} (a : list X) (b : list Y) x y : length a = length b -> combine (a ++ [x]) (b ++ [y]) = combine a b ++ [(x, y)].
  Proof. revert b. induction a as [|u t IH]; intros [|v s] E; cbn in *; try discriminate; [reflexivity|]. rewrite IH by lia. reflexivity. Qed.

  Lemma skipn_combine_nth {X Y} (a : list X) (b : list Y) i x y : nth_error a i = Some x -> nth_error b i = Some y ->
    skipn i (combine a b) = (x, y) :: skipn (S i) (combine a b).
  Proof. revert b i. induction a as [|u t IH]; intros [|v s] [|i] Ea Eb; cbn in *; try discriminate; [congruence|exact (IH s i Ea Eb)]. Qed.

  Lemma skipn_app_le {X} n (l m : list X) : n <= length l -> skipn n (l ++ m) = skipn n l ++ m.
  Proof. revert n. induction l as [|a t IH]; intros [|n] Ln; cbn in *; try lia; try reflexivity. apply IH. lia. Qed.

  Lemma nth_combine {X Y} (a : list X) (b : list Y) i x y : nth_error (combine a b) i = Some (x, y) -> nth_error a i = Some x /\ nth_error b i = Some y.
  Proof. revert b i. induction a as [|u t IH]; intros [|v s0] [|i] E; cbn in *; try discriminate; [injection E as -> ->; auto|exact (IH s0 i E)]. Qed.

  Definition BSlot (b : bstate) (k : nat) (c : rconn A W Q') : Prop :=
    let y := vr (fv (b_f b)) k in
    length (b_wc b k) = length (rin y) /\
    b_wire b k ++ b_out b k = sers (skipn (rpos y) (combine (b_wc b k) (rin y))) /\
    (forall i cx x, nth_error (b_wc b k) i = Some cx -> nth_error (rin y) i = Some x ->
       wok cx x /\ (cls cx x = true -> S i = length (rin y)) /\ (b_last b k = false -> cls cx x = false) /\
       exists mm le, nth_error (ulog (vu (fv (b_f b)))) mm = Some le /\ l_slot Q' le = k /\ l_gen Q' le = rgen c /\
         l_idx Q' le = fc i (rin y) /\ cx = qctx (l_q Q' le)) /\
    (b_eof b k = true -> b_out b k = []).

  Definition BInv (b : bstate) : Prop :=
    (forall k g c, nth_error (uslots (vu (fv (b_f b)))) k = Some (SL g (Some c)) -> BSlot b k c) /\
    Forall2 (fun x d => eqv x (drsp d)) (b_dl b) (vdl (fv (b_f b))).

  Lemma bslot_keep b b' k c c' :
    rin (vr (fv (b_f b')) k) = rin (vr (fv (b_f b)) k) -> rpos (vr (fv (b_f b')) k) = rpos (vr (fv (b_f b)) k) ->
    b_wc b' k = b_wc b k -> b_wire b' k = b_wire b k -> b_out b' k = b_out b k -> b_eof b' k = b_eof b k ->
    b_last b' k = b_last b k -> (exists l, ulog (vu (fv (b_f b'))) = ulog (vu (fv (b_f b))) ++ l) -> rgen c' = rgen c ->
    BSlot b k c -> BSlot b' k c'.
  Proof.
    intros Ei Ep Ec Ew Eo Ee El Lg Gc (S1 & S2 & S3 & S4). unfold BSlot. cbv zeta.
    rewrite Ei, Ep, Ec, Ew, Eo, Ee, El. split; [exact S1|split; [exact S2|split; [|exact S4]]].
    intros i cx x E1 E2. destruct (S3 i cx x E1 E2) as (H1 & H2 & H3 & mm & le & Em & G1 & G2 & G3 & G4).
    split; [exact H1|split; [exact H2|split; [exact H3|]]]. exists mm, le. split; [exact (log_keep_ex A W Q' L _ _ Lg mm le Em)|].
    rewrite Gc. auto.
  Qed.
  Arguments bslot_keep b b' k c c' : clear implicits.

  Lemma binv_init : BInv binit.
  Proof.
    split; [|constructor]. intros k g c Ek. cbn in Ek. apply nth_error_In in Ek. apply repeat_spec in Ek. discriminate Ek.
  Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    (** ES154: the framing contract and the context agreement. *)
    Definition RdOnline : Prop :=
      (forall cx eof, rd cx eof [] = None) /\
      forall cx x y w z eof x' rest kp, wok cx x -> (cls cx x = true -> y = []) -> w ++ z = ser cx x ++ y ->
        (eof = true -> z = []) -> rd cx eof w = Some (x', rest, kp) -> eqv x' x /\ rest ++ z = y.

    Hypotheses (Hrd : RdOnline) (Hfin : forall a b, eqv a b -> fin a = fin b) (Hcx : forall q l, R q (view (fwd l)) -> qctx q = lctx l).

    Lemma log_src' f mm le : FReach f -> nth_error (ulog (vu (fv f))) mm = Some le -> exists p, l_src Q' le = Some p.
    Proof. exact (log_src A W Q Q' L wb view R P mr fwd N Rsp fin Hf Hs f mm le). Qed.

    (** The front end's context for the head of a slot's queue is the
        context the back end wrote the response at the read position with. *)
    Lemma head_ctx b k g c j cl rest p g0 r i cx :
      BReach b -> BSlot b k c -> nth_error (uslots (vu (fv (b_f b)))) k = Some (SL g (Some c)) ->
      rq (vr (fv (b_f b)) k) = (j, cl) :: rest -> In (k, rg (vr (fv (b_f b)) k), j, p) (vsent (fv (b_f b))) ->
      nth_error (udisp (vu (fv (b_f b)))) p = Some (g0, r) ->
      i = rpos (vr (fv (b_f b)) k) -> nth_error (b_wc b k) i = Some cx -> i < length (rin (vr (fv (b_f b)) k)) -> cx = lctx r.
    Proof.
      intros H (S1 & S2 & S3 & S4) Ek Eq Is Ed -> Ec Li. set (f := b_f b) in *. pose proof (bytes_freach b H) as Hfr. fold f in Hfr.
      destruct (nth_error (rin (vr (fv f) k)) (rpos (vr (fv f) k))) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia].
      destruct (S3 _ cx x Ec Ex) as (_ & _ & _ & mm & le & Em & E1 & E2 & E3 & ->).
      destruct (ginv A W Q' L wb P mr fwd N Rsp fin f Hfr) as (Sg & _). destruct (Sg k _ Ek) as (_ & G2).
      destruct (G2 c eq_refl) as (_ & _ & _ & G4 & _). cbn [ESRes.s_conn] in G4. fold f in G4. rewrite Eq in G4. cbn [map fst] in G4.
      match type of G4 with _ = seq _ ?n => destruct n; cbn in G4; [discriminate G4|injection G4 as Ej _] end.
      pose proof (gen_vinv A W Q' L wb P mr fwd N Rsp fin f Hfr) as Vi. destruct Vi as (VS1 & _ & _ & Nd & _ & Lo & _).
      destruct (VS1 k _ Ek) as (_ & _ & T). destruct (T c eq_refl) as (_ & Erg & _).
      destruct (log_src' f mm le Hfr Em) as (p0 & Es). pose proof (Lo mm le p0 Em Es) as I0.
      rewrite E1, E2, E3 in I0. rewrite Erg in Is. rewrite <- Ej in I0.
      pose proof (keys_in _ _ Nd Is _ I0 eq_refl) as E. injection E as ->.
      destruct (proj1 (resp_usafe A W Q Q' L wb view R P mr fwd N Rsp fin Hf Hs (fv f) (gen_vreach A W Q' L wb P mr fwd N Rsp fin f Hfr)) mm le Em)
        as (p1 & g1 & cl1 & r1 & Ep1 & Eg1 & _ & Rq). rewrite Es in Ep1. injection Ep1 as <-. rewrite Ed in Eg1. injection Eg1 as <- <-.
      exact (Hcx _ _ Rq).
    Qed.


    Lemma uev_disp (e : uev W L) : (exists k g, e = UEDispatch W L k g) \/ (forall k g, e <> UEDispatch W L k g).
    Proof. destruct e; [right; intros ? ? ?; discriminate|right; intros ? ? ?; discriminate|left; eauto|..]; right; intros ? ? ?; discriminate. Qed.

    Lemma sers_cons cx x l : sers ((cx, x) :: l) = ser cx x ++ sers l.
    Proof. reflexivity. Qed.

    Theorem binv b : BReach b -> BInv b.
    Proof.
      intros H. induction H as [b ->|b e b' H IH St]; [exact binv_init|].
      pose proof (bytes_freach b H) as Hfr. destruct IH as (Sl & Dl).
      destruct (ginv A W Q' L wb P mr fwd N Rsp fin _ Hfr) as (Sg & _).
      destruct St as [f f' o w eo st wc la dl e Sf No|f f' o w eo st wc la dl k Sf
                     |f f' o w eo st wc la dl k x g c m le Sf Ek Em E1 E2 E3 La Eo Wk|f o w eo st wc la dl k n|f o w eo st wc la dl k Eo
                     |f f' o w eo st wc la dl k g c j cl rest p g0 r x rest' kp Ek Eq Is Ed Stp Er Sf]; cbn [b_f b_dl] in *; unfold BInv; cbn [b_f b_dl].
      - (* request side, not an open *)
        pose proof (fstep_req f e f' Sf) as Sv. destruct (uev_disp e) as [(k & g & ->)|Nd].
        + destruct (vstep_disp A W Q' L wb P mr fwd Rsp fin _ k g _ Sv) as (sb & ds & sl & lg & fr & sn & dl0 & gn & c & cl & r & s' & Ek & Eg & Ev & Ev').
          pose proof (nth_some_lt _ _ _ Ek) as Lk. split.
          * intros k' g' c' Ek'. cbn [b_f] in Ek'. rewrite Ev' in Ek'. cbn [v_u u_slots] in Ek'. rewrite nth_upd in Ek' by exact Lk.
            destruct (Nat.eqb_spec k' k) as [->|Nk].
            -- injection Ek' as <- <-.
               apply (bslot_keep (BS f o w eo st wc la dl) _ k c (rassign A W Q' c (length ds) s')); cbn [b_f b_wc b_wire b_out b_eof b_last]; try reflexivity.
               ++ rewrite Ev, Ev'. cbn. rewrite rset_same. reflexivity.
               ++ rewrite Ev, Ev'. cbn. rewrite rset_same. reflexivity.
               ++ rewrite Ev, Ev'. exists []. rewrite app_nil_r. reflexivity.
               ++ apply (Sl k gn c). rewrite Ev. exact Ek.
            -- apply (bslot_keep (BS f o w eo st wc la dl) _ k' c' c'); cbn [b_f b_wc b_wire b_out b_eof b_last]; try reflexivity.
               ++ rewrite Ev, Ev'. cbn. rewrite rset_other by assumption. reflexivity.
               ++ rewrite Ev, Ev'. cbn. rewrite rset_other by assumption. reflexivity.
               ++ rewrite Ev, Ev'. exists []. rewrite app_nil_r. reflexivity.
               ++ apply (Sl k' g' c'). rewrite Ev. exact Ek'.
          * rewrite Ev'. rewrite Ev in Dl. exact Dl.
        + destruct (vstep_other A W Q' L wb P mr fwd Rsp fin _ e _ Sv No Nd) as (u' & Su & Ev').
          destruct (uother A W Q' L wb P mr fwd _ _ u' Su No Nd) as (_ & _ & (_ & Kp) & Lg).
          assert (Lp : exists l, ulog u' = ulog (vu (fv f)) ++ l) by
            (destruct Lg as [El|(_ & _ & _ & le0 & _ & _ & _ & _ & El)]; [exists []; rewrite El, app_nil_r; reflexivity|exists [le0]; exact El]).
          split.
          * intros k' g' c' Ek'. cbn [b_f] in Ek'. rewrite Ev' in Ek'. cbn [v_u] in Ek'. destruct (Kp k' _ Ek') as ([g0 [c0|]] & Ek0 & _ & Kc);
              destruct (Kc c' eq_refl) as (c1 & Ec1 & Gc & _); cbn in Ec1; [|discriminate Ec1]. injection Ec1 as <-.
            apply (bslot_keep (BS f o w eo st wc la dl) _ k' c0 c'); cbn [b_f b_wc b_wire b_out b_eof b_last]; try reflexivity.
            -- rewrite Ev'. reflexivity.
            -- rewrite Ev'. reflexivity.
            -- rewrite Ev'. exact Lp.
            -- exact Gc.
            -- exact (Sl k' g0 c0 Ek0).
          * rewrite Ev'. exact Dl.
      - (* open *)
        pose proof (fstep_req f _ f' Sf) as Sv.
        destruct (vstep_open A W Q' L wb P mr fwd Rsp fin _ k _ Sv) as (sb & ds & sl & lg & fr & sn & dl0 & g & Ek & Ev & Ev').
        pose proof (nth_some_lt _ _ _ Ek) as Lk. split.
        + intros k' g' c' Ek'. cbn [b_f] in Ek'. rewrite Ev' in Ek'. cbn [v_u u_slots] in Ek'. rewrite nth_upd in Ek' by exact Lk.
          destruct (Nat.eqb_spec k' k) as [->|Nk].
          * injection Ek' as <- <-. unfold BSlot. cbv zeta. cbn [b_f b_wc b_wire b_out b_eof b_last]. rewrite !fupd_same, Ev'. cbn. rewrite rset_same. cbn.
            split; [reflexivity|split; [reflexivity|split; [intros i cx x E; destruct i; discriminate E|intros D; discriminate D]]].
          * apply (bslot_keep (BS f o w eo st wc la dl) _ k' c' c'); cbn [b_f b_wc b_wire b_out b_eof b_last]; try (rewrite fupd_other by exact Nk; reflexivity); try reflexivity.
            -- rewrite Ev, Ev'. cbn. rewrite rset_other by exact Nk. reflexivity.
            -- rewrite Ev, Ev'. cbn. rewrite rset_other by exact Nk. reflexivity.
            -- rewrite Ev, Ev'. exists []. rewrite app_nil_r. reflexivity.
            -- apply (Sl k' g' c'). rewrite Ev. exact Ek'.
        + rewrite Ev'. rewrite Ev in Dl. exact Dl.
      - (* generation *)
        destruct (fstep_gen f k x f' Sf) as (v' & Sv & Ef). pose proof (vstep_resp A W Q' L wb P mr fwd Rsp fin _ k x _ Sv) as Ev'. rewrite Ev' in Ef. clear Ev'.
        destruct (Sg k _ Ek) as (_ & G2). destruct (G2 c eq_refl) as (_ & H2 & H3 & _). cbn [ESRes.s_conn] in H2, H3.
        set (y := vr (fv f) k) in *. set (cx := qctx (l_q Q' le)) in *. split.
        + intros k' g' c' Ek'. cbn [b_f] in Ek'. rewrite Ef in Ek'. cbn [v_u] in Ek'. destruct (Nat.eqb_spec k' k) as [->|Nk].
          * rewrite Ek in Ek'. injection Ek' as <- <-. destruct (Sl k g c Ek) as (S1 & S2 & S3 & S4). cbn [b_f b_wc b_wire b_out b_eof b_last] in S1, S2, S3, S4. fold y in S1, S2, S3.
            unfold BSlot. cbv zeta. cbn [b_f b_wc b_wire b_out b_eof b_last]. rewrite !fupd_same, Ef. cbn [v_r v_u]. rewrite rset_same. cbn [rin rpos].
            assert (Lr : length (combine (wc k) (rin y)) = length (rin y)) by (rewrite length_combine; lia).
            split; [rewrite !length_app; cbn; lia|split; [|split; [|intros D; rewrite Eo in D; discriminate D]]].
            -- rewrite combine_snoc by exact S1. rewrite skipn_app_le by lia. rewrite sers_app, app_assoc, S2. cbn. rewrite app_nil_r. reflexivity.
            -- intros i cx' x' Ec Ex. destruct (Nat.lt_ge_cases i (length (rin y))) as [Li|Li].
               ++ rewrite nth_error_app1 in Ec by lia. rewrite nth_error_app1 in Ex by exact Li.
                  destruct (S3 i cx' x' Ec Ex) as (W1 & _ & W3 & mm & le' & Em' & F1 & F2 & F3 & F4).
                  assert (Cf : cls cx' x' = false) by exact (W3 La).
                  split; [exact W1|split; [rewrite Cf; discriminate|split; [intros _; exact Cf|]]].
                  exists mm, le'. cbn [v_u]. rewrite fc_app by lia. auto.
               ++ rewrite nth_error_app2 in Ec by lia. rewrite nth_error_app2 in Ex by exact Li.
                  assert (i = length (rin y)) as -> by (pose proof (nth_some_lt _ _ _ Ex); cbn in *; lia).
                  rewrite S1, Nat.sub_diag in Ec. rewrite Nat.sub_diag in Ex. cbn in Ec, Ex. injection Ec as <-. injection Ex as <-.
                  split; [exact Wk|split; [intros _; rewrite length_app; cbn; lia|split; [intros C; exact C|]]].
                  exists m, le. cbn [v_u]. rewrite fc_app by lia. split; [exact Em|split; [exact E1|split; [exact E2|split; [rewrite E3; exact H2|reflexivity]]]].
          * apply (bslot_keep (BS f o w eo st wc la dl) _ k' c' c'); cbn [b_f b_wc b_wire b_out b_eof b_last]; try (rewrite fupd_other by exact Nk; reflexivity); try reflexivity.
            -- rewrite Ef. cbn. rewrite rset_other by exact Nk. reflexivity.
            -- rewrite Ef. cbn. rewrite rset_other by exact Nk. reflexivity.
            -- rewrite Ef. exists []. rewrite app_nil_r. reflexivity.
            -- exact (Sl k' g' c' Ek').
        + rewrite Ef. exact Dl.
      - (* flush *)
        split; [|exact Dl]. intros k' g' c' Ek'. cbn [b_f] in Ek'. destruct (Sl k' g' c' Ek') as (S1 & S2 & S3 & S4).
        unfold BSlot. cbv zeta. cbn [b_f b_wc b_wire b_out b_eof b_last] in *. destruct (Nat.eqb_spec k' k) as [->|Nk].
        + rewrite !fupd_same. split; [exact S1|split; [rewrite <- app_assoc, firstn_skipn; exact S2|split; [exact S3|]]].
          intros D. rewrite (S4 D). destruct n; reflexivity.
        + rewrite !fupd_other by exact Nk. auto.
      - (* close *)
        split; [|exact Dl]. intros k' g' c' Ek'. cbn [b_f] in Ek'. destruct (Sl k' g' c' Ek') as (S1 & S2 & S3 & S4).
        unfold BSlot. cbv zeta. cbn [b_f b_wc b_wire b_out b_eof b_last] in *. destruct (Nat.eqb_spec k' k) as [->|Nk].
        + rewrite fupd_same. auto.
        + rewrite fupd_other by exact Nk. auto.
      - (* read *)
        destruct (fstep_read f k f' Sf) as (v' & Sv & Ef).
        destruct (vstep_read A W Q' L wb P mr fwd Rsp fin _ k _ Sv) as (g1 & c1 & j1 & cl1 & rest1 & x0 & Ek1 & Eq1 & Ex & Ev').
        rewrite Ek in Ek1. injection Ek1 as <- <-. rewrite Eq in Eq1. injection Eq1 as <- <- <-.
        set (y := vr (fv f) k) in *. destruct (Sl k g c Ek) as (S1 & S2 & S3 & S4). cbn [b_f b_wc b_wire b_out b_eof b_last] in S1, S2, S3, S4. fold y in S1, S2, S3.
        assert (Lp : rpos y < length (rin y)) by exact (nth_some_lt _ _ _ Ex).
        destruct (nth_error (wc k) (rpos y)) as [cx0|] eqn:Ec; [|apply nth_error_None in Ec; lia].
        assert (Hc : cx0 = lctx r).
        { exact (head_ctx (BS f o w eo st wc la dl) k g c j cl rest p g0 r (rpos y) cx0 H (Sl k g c Ek) Ek Eq Is Ed eq_refl Ec Lp). }
        destruct (S3 _ _ _ Ec Ex) as (W1 & W2 & _ & _).
        rewrite (skipn_combine_nth _ _ _ _ _ Ec Ex), sers_cons in S2.
        assert (Yc : cls cx0 x0 = true -> sers (skipn (S (rpos y)) (combine (wc k) (rin y))) = []).
        { intros C. rewrite (W2 C). rewrite skipn_all2; [reflexivity|rewrite length_combine; lia]. }
        subst cx0. destruct (proj2 Hrd (lctx r) x0 _ (w k) (o k) (eo k) x rest' kp W1 Yc S2 S4 Er) as (Eqv & Rest).
        split.
        + intros k' g' c' Ek'. cbn [b_f] in Ek'. rewrite Ef in Ek'. cbn [f_v] in Ek'. rewrite Ev' in Ek'. cbn [v_u] in Ek'.
          destruct (Nat.eqb_spec k' k) as [->|Nk].
          * rewrite Ek in Ek'. injection Ek' as <- <-. unfold BSlot. cbv zeta. cbn [b_f b_wc b_wire b_out b_eof b_last].
            rewrite Ef. cbn [f_v]. rewrite Ev'. cbn [v_r v_u]. rewrite rset_same. cbn [rin rpos]. fold y. rewrite fupd_same.
            split; [exact S1|split; [exact Rest|split; [|exact S4]]]. exact S3.
          * apply (bslot_keep (BS f o w eo st wc la dl) _ k' c' c'); cbn [b_f b_wc b_wire b_out b_eof b_last]; try (rewrite fupd_other by exact Nk; reflexivity); try reflexivity.
            -- rewrite Ef. cbn [f_v]. rewrite Ev'. cbn. rewrite rset_other by exact Nk. reflexivity.
            -- rewrite Ef. cbn [f_v]. rewrite Ev'. cbn. rewrite rset_other by exact Nk. reflexivity.
            -- rewrite Ef. cbn [f_v]. rewrite Ev'. exists []. rewrite app_nil_r. reflexivity.
            -- exact (Sl k' g' c' Ek').
        + rewrite Ef. cbn [f_v]. rewrite Ev'. cbn [v_dl]. apply Forall2_app; [exact Dl|constructor; [exact Eqv|constructor]].
    Qed.

    (** ** ES156: a read the front end can perform is a read of [ESGen] *)
    Theorem bread_enabled b k g c j cl rest r x rest' kp : BReach b ->
      nth_error (uslots (vu (fv (b_f b)))) k = Some (SL g (Some c)) -> rq (vr (fv (b_f b)) k) = (j, cl) :: rest ->
      rd (lctx r) (b_eof b k) (b_wire b k) = Some (x, rest', kp) ->
      exists f', FSt (b_f b) (FEV W L Rsp (VERead W L Rsp k)) f'.
    Proof.
      intros H Ek Eq Er. destruct (binv b H) as (Sl & _). destruct (Sl k g c Ek) as (S1 & S2 & _ & _).
      assert (Nw : b_wire b k <> []) by (intros E; rewrite E, (proj1 Hrd) in Er; discriminate Er).
      assert (Lp : rpos (vr (fv (b_f b)) k) < length (rin (vr (fv (b_f b)) k))).
      { destruct (Nat.lt_ge_cases (rpos (vr (fv (b_f b)) k)) (length (rin (vr (fv (b_f b)) k)))) as [Lt|Ge]; [exact Lt|].
        exfalso. rewrite skipn_all2 in S2 by (rewrite length_combine; lia). destruct (b_wire b k); [contradiction|discriminate S2]. }
      destruct (nth_error (rin (vr (fv (b_f b)) k)) (rpos (vr (fv (b_f b)) k))) as [x0|] eqn:Ex; [|apply nth_error_None in Ex; lia].
      destruct (b_f b) as [v gs bn rdl] eqn:Eb. cbn [f_v] in *. destruct v as [u fr sn dl].
      eexists. eapply FRead. eapply VRead; eassumption.
    Qed.

    (** ** ES158: a read consumes exactly one write and returns it *)
    Theorem bread_exact b k b' : BReach b -> BStep b (BRead k) b' ->
      exists cx x0 x, nth_error (b_wc b k) (rpos (vr (fv (b_f b)) k)) = Some cx /\
        nth_error (rin (vr (fv (b_f b)) k)) (rpos (vr (fv (b_f b)) k)) = Some x0 /\
        b_wire b k = ser cx x0 ++ b_wire b' k /\ b_dl b' = b_dl b ++ [x] /\ eqv x x0 /\ fin x = fin x0.
    Proof.
      intros H St. pose proof (binv b H) as (Sl & _).
      inversion St as [| | | | |f f' o w eo st wc la dl k0 g c j cl rest p g0 r x rest' kp Ek Eq Is Ed Stp Er Sf E0 E1 E2]; subst.
      cbn [b_f b_wc b_wire b_dl b_eof] in *.
      destruct (fstep_read f k f' Sf) as (v' & Sv & _).
      destruct (vstep_read A W Q' L wb P mr fwd Rsp fin _ k _ Sv) as (g1 & c1 & j1 & cl1 & rest1 & x0 & _ & _ & Ex & _).
      destruct (Sl k g c Ek) as (S1 & S2 & S3 & S4). cbn [b_f b_wc b_wire b_out b_eof b_last] in S1, S2, S3, S4.
      set (y := vr (fv f) k) in *. assert (Lp : rpos y < length (rin y)) by exact (nth_some_lt _ _ _ Ex).
      destruct (nth_error (wc k) (rpos y)) as [cx0|] eqn:Ec; [|apply nth_error_None in Ec; lia].
      pose proof (head_ctx (BS f o w eo st wc la dl) k g c j cl rest p g0 r (rpos y) cx0 H (Sl k g c Ek) Ek Eq Is Ed eq_refl Ec Lp) as Hc.
      destruct (S3 _ _ _ Ec Ex) as (W1 & W2 & _ & _).
      rewrite (skipn_combine_nth _ _ _ _ _ Ec Ex), sers_cons in S2.
      assert (Yc : cls cx0 x0 = true -> sers (skipn (S (rpos y)) (combine (wc k) (rin y))) = []).
      { intros C. rewrite (W2 C). rewrite skipn_all2; [reflexivity|rewrite length_combine; lia]. }
      subst cx0. destruct (proj2 Hrd (lctx r) x0 _ (w k) (o k) (eo k) x rest' kp W1 Yc S2 S4 Er) as (Eqv & Rest).
      exists (lctx r), x0, x. split; [first [exact Ec|reflexivity]|split; [first [exact Ex|reflexivity]|split; [|split; [reflexivity|split; [exact Eqv|exact (Hfin _ _ Eqv)]]]]].
      rewrite fupd_same. rewrite <- Rest, app_assoc in S2. exact (app_inv_tail _ _ _ S2).
    Qed.

    (** The front end's queue update, by the parsed response, is the
        abstract one. *)
    Corollary bread_fin b k b' : BReach b -> BStep b (BRead k) b' ->
      exists x0 x, nth_error (rin (vr (fv (b_f b)) k)) (rpos (vr (fv (b_f b)) k)) = Some x0 /\ last (b_dl b') x = x /\ fin x = fin x0.
    Proof.
      intros H St. destruct (bread_exact b k b' H St) as (cx & x0 & x & _ & Ex & _ & Ed & _ & Ef).
      exists x0, x. rewrite Ed, last_last. auto.
    Qed.

    (** ** ES158: positions in a slot's byte stream *)
    Definition bstream (b : bstate) (k : nat) : list B := sers (combine (b_wc b k) (rin (vr (fv (b_f b)) k))).
    Definition bsegs (b : bstate) (k : nat) : list Iv := segs 0 (map (fun p => ser (fst p) (snd p)) (combine (b_wc b k) (rin (vr (fv (b_f b)) k)))).

    Lemma sers_split n l : sers l = sers (firstn n l) ++ sers (skipn n l).
    Proof. rewrite <- sers_app, firstn_skipn. reflexivity. Qed.

    (** The unread bytes are the stream from the start of the response at
        the read position. *)
    Theorem bytes_unread b k g c : BReach b -> nth_error (uslots (vu (fv (b_f b)))) k = Some (SL g (Some c)) ->
      b_wire b k ++ b_out b k = skipn (length (sers (firstn (rpos (vr (fv (b_f b)) k)) (combine (b_wc b k) (rin (vr (fv (b_f b)) k)))))) (bstream b k).
    Proof.
      intros H Ek. destruct (binv b H) as (Sl & _). destruct (Sl k g c Ek) as (_ & S2 & _ & _). rewrite S2.
      unfold bstream. set (l := combine (b_wc b k) (rin (vr (fv (b_f b)) k))). set (n := rpos (vr (fv (b_f b)) k)).
      rewrite (sers_split n l) at 1. rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity.
    Qed.

    Hypothesis Hne : forall cx x, wok cx x -> ser cx x <> [].

    Theorem bytes_tiling b k g c : BReach b -> nth_error (uslots (vu (fv (b_f b)))) k = Some (SL g (Some c)) -> Tiling 0 (bsegs b k).
    Proof.
      intros H Ek. destruct (binv b H) as (Sl & _). destruct (Sl k g c Ek) as (_ & _ & S3 & _). apply segs_tiling.
      apply Forall_forall. intros l I. apply in_map_iff in I as ([cx x] & <- & I). apply In_nth_error in I as (i & Ei).
      destruct (nth_combine _ _ _ _ _ Ei) as (E1 & E2). exact (Hne _ _ (proj1 (S3 i cx x E1 E2))).
    Qed.

    (** Every byte of the stream belongs to exactly one generated response. *)
    Theorem bytes_owned b k g c q : BReach b -> nth_error (uslots (vu (fv (b_f b)))) k = Some (SL g (Some c)) ->
      q < length (bstream b k) -> Owned nat nat (fun i q0 => IvAt (bsegs b k) i q0) (seq 0 (length (bsegs b k))) q.
    Proof.
      intros H Ek Lq. apply (tiling_owned 0); [exact (bytes_tiling b k g c H Ek)|]. unfold bsegs. rewrite segs_tend. unfold bstream, sers in Lq. lia.
    Qed.

    (** ** ES159: the end-to-end results at the byte level *)
    Lemma bytes_dl b m d : BReach b -> nth_error (vdl (fv (b_f b))) m = Some d -> exists x, nth_error (b_dl b) m = Some x /\ eqv x (drsp d).
    Proof.
      intros H Em. destruct (binv b H) as (_ & Dl). revert m Em. clear -Dl. induction Dl as [|x d0 l l' Hx _ IH]; intros [|m] Em; try discriminate.
      - injection Em as <-. exists x. auto.
      - exact (IH m Em).
    Qed.

    Theorem bytes_queue b m d p : BReach b -> nth_error (vdl (fv (b_f b))) m = Some d ->
      GeneratedFor A W Q' L Rsp (b_f b) m p <-> Corresponds A W Q' L Rsp (fv (b_f b)) d p.
    Proof. intros H Em. exact (gen_queue A W Q Q' L wb view R P mr fwd N Rsp fin Hf Hs (b_f b) m d p (bytes_freach b H) Em). Qed.

    Theorem bytes_e2e b m cl : BReach b -> Delivered A W Q' L Rsp (b_f b) m cl ->
      (exists! p, GeneratedFor A W Q' L Rsp (b_f b) m p /\ Origin A W Q' L Rsp (b_f b) p cl) /\
      exists x d, nth_error (b_dl b) m = Some x /\ nth_error (vdl (fv (b_f b))) m = Some d /\ eqv x (drsp d).
    Proof.
      intros H Dl. split; [exact (gen_e2e A W Q Q' L wb view R P mr fwd N Rsp fin Hf Hs (b_f b) m cl (bytes_freach b H) Dl)|].
      destruct Dl as (d & Em & _). destruct (bytes_dl b m d H Em) as (x & Ex & Eq). exists x, d. auto.
    Qed.

    Theorem bytes_e2e_full b m cl : BReach b -> Delivered A W Q' L Rsp (b_f b) m cl ->
      exists p g r d pos mm le x, nth_error (vdl (fv (b_f b))) m = Some d /\ d_cl Rsp d = cl /\ nth_error (frd (b_f b)) m = Some pos /\
        nth_error (usub (vu (fv (b_f b)))) g = Some (cl, r) /\ nth_error (udisp (vu (fv (b_f b)))) p = Some (g, r) /\
        nth_error (ulog (vu (fv (b_f b)))) mm = Some le /\ l_src Q' le = Some p /\ R (l_q Q' le) (view (fwd r)) /\
        In (d_k Rsp d, d_g Rsp d, pos, l_idx Q' le) (fgen (b_f b)) /\ l_slot Q' le = d_k Rsp d /\ l_gen Q' le = d_g Rsp d /\
        nth_error (b_dl b) m = Some x /\ eqv x (drsp d) /\ qctx (l_q Q' le) = lctx r.
    Proof.
      intros H Dl. destruct (gen_e2e_full A W Q Q' L wb view R P mr fwd N Rsp fin Hf Hs (b_f b) m cl (bytes_freach b H) Dl)
        as (p & g & r & d & pos & mm & le & Em & Ec & Ep & Eg & Ed & El & Es & Rq & Ig & E1 & E2).
      destruct (bytes_dl b m d H Em) as (x & Ex & Eq). exists p, g, r, d, pos, mm, le, x. repeat split; auto.
    Qed.
  End Contract.

  (** ** Tunnels and closes: the front end stops reading a slot *)
  Theorem stop_no_read b k b' : b_stop b k = true -> ~ BStep b (BRead k) b'.
  Proof. intros T St. inversion St; subst. cbn in T. congruence. Qed.

  Theorem stop_persist b e b' k : BStep b e b' -> b_stop b k = true -> e <> BReq (UEOpen W L k) -> b_stop b' k = true.
  Proof.
    intros St T Ne. destruct St; cbn in *; try exact T.
    - destruct (Nat.eqb_spec k k0) as [->|Nk]; [exfalso; exact (Ne eq_refl)|rewrite fupd_other by exact Nk; exact T].
    - destruct (Nat.eqb_spec k k0) as [->|Nk]; [congruence|rewrite fupd_other by exact Nk; exact T].
  Qed.

  (** If a read leaves the slot not stopped, or else the reader returned
      "stop" for the context of some dispatch record.  The direction
      "the reader returns stop => the next state is stopped" is
      [ESTerm.reader_stop_next]. *)
  Theorem stop_after b k b' : BStep b (BRead k) b' -> (exists x rest r, rd (lctx r) (b_eof b k) (b_wire b k) = Some (x, rest, false)) \/ b_stop b' k = false.
  Proof.
    intros St. inversion St; subst. cbn. rewrite fupd_same. destruct kp; [right; reflexivity|left; eauto].
  Qed.

End Bytes.
