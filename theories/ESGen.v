(** * ES141-ES149 (file ESGen): which request a response was generated for

    ES-V-F.  In [ESResp] (ES-V-E) the back end may write any response on
    a live connection ([VResp]), and the front end gives it to the client
    at the head of the slot's queue.  [resp_owner] is therefore about the
    queue: the response goes to the client whose request the queue names.
    It says nothing about the request the back end produced the response
    for.  This file adds that.

    ES142 [f_gen]: the back end's generation record (slot, generation,
    position in the response stream, index of the committed request it
    answers); [f_bn]: the index the back end is answering on each slot;
    [f_rd]: for each delivery, the stream position it was read from.
    None of them is read by the front end; [f_rd] is written by a read,
    [f_gen] and [f_bn] by the back end.
    ES143 the back-end contract is the guard of [FGen]: the response is
    for the request with index [f_bn k], which the back end has already
    committed on this (slot, generation) (source existence); answers go in
    commit order (generation order); an interim response keeps the index,
    a final one moves to the next (interim/final).
    ES144 [gen_proj]: forgetting the records is an [INVEvent.ObsFwdSim]
    into [ESResp]; every ES-V-E and ES-V-D result holds ([gen_vreach]).
    ES145 [gen_src]: a generated response has a commit with a unique
    source.
    ES146 [gen_stream], [gen_read]: generation records number the response
    stream (the i-th response answers the request whose index is the
    number of final responses before it); every delivery was read at a
    generated position.
    ES147 [gen_queue]: the request a response was generated for is the one
    the front end's queue associated with it.
    ES148 [gen_e2e]: [Delivered m c -> exists! p, GeneratedFor m p /\
    Origin p c], where [GeneratedFor] is read from the generation record
    and the commit log only; [gen_e2e_full]: the whole chain, client
    request, dispatch, back-end commit (related by [R]), generation,
    read, delivery.
    INV39 [gen_owned]: the same uniqueness by [INVChain.owned_comp], with
    the commits as intermediate events.
    ES149 [ESRespWitness.resp_multi] is an ES-V-E run in which delivered
    responses have no commit at all: without the contract there is no
    generation source.

    Finite prefixes: a request need not be answered.  No HTTP/2, retry,
    response failure recovery or application permission; responses are
    abstract.  Model only. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine CompTrace SDH1 SDMsg SDSpec ESRetry ESPool ESRes ESUnify ESResp INVCore INVEvent INVChain.
Import ListNotations.

Section Gen.
  Variables (A W Q Q' L : Type).
  Variables (wb : W -> list A) (view : W -> Q) (R : Q' -> Q -> Prop) (P : W -> Prop) (mr : mreader Q' A).
  Variable fwd : L -> W.
  Variable N : nat.
  Variable Rsp : Type.
  Variable fin : Rsp -> bool.

  Local Abbreviation slot := (slot A W Q').
  Local Abbreviation SL := (SL A W Q').
  Local Abbreviation sgen := (s_gen A W Q').
  Local Abbreviation sconn := (s_conn A W Q').
  Local Abbreviation rgen := (r_gen A W Q').
  Local Abbreviation rreqs := (r_reqs A W Q').
  Local Abbreviation ust := (ust A W Q' L).
  Local Abbreviation uev := (uev W L).
  Local Abbreviation usub := (u_sub A W Q' L).
  Local Abbreviation udisp := (u_disp A W Q' L).
  Local Abbreviation uslots := (u_slots A W Q' L).
  Local Abbreviation ulog := (u_log A W Q' L).
  Local Abbreviation USt := (UStep A W Q' L wb P mr fwd).
  Local Abbreviation V := (vst A W Q' L Rsp).
  Local Abbreviation vev := (vev W L Rsp).
  Local Abbreviation VSt := (VStep A W Q' L wb P mr fwd Rsp fin).
  Local Abbreviation VI := (fun v : V => v = vinit A W Q' L N Rsp).
  Local Abbreviation VReach := (Reach V vev VI VSt).
  Local Abbreviation vu := (v_u A W Q' L Rsp).
  Local Abbreviation vr := (v_r A W Q' L Rsp).
  Local Abbreviation vsent := (v_sent A W Q' L Rsp).
  Local Abbreviation vdl := (v_dl A W Q' L Rsp).
  Local Abbreviation VS := (VS A W Q' L Rsp).
  Local Abbreviation US := (US A W Q' L).
  Local Abbreviation rside := (rside Rsp).
  Local Abbreviation RSd := (RSd Rsp).
  Local Abbreviation rg := (rg Rsp).
  Local Abbreviation rq := (rq Rsp).
  Local Abbreviation rin := (rin Rsp).
  Local Abbreviation rpos := (rpos Rsp).
  Local Abbreviation rset := (rset Rsp).
  Local Abbreviation dlv := (dlv Rsp).
  Local Abbreviation DL := (DL Rsp).
  Local Abbreviation dk := (d_k Rsp).
  Local Abbreviation dg := (d_g Rsp).
  Local Abbreviation dj := (d_j Rsp).
  Local Abbreviation dcl := (d_cl Rsp).

  (** Final responses among the first [i] of a stream: the index of the
      request the [i]-th response answers. *)
  Definition fc (i : nat) (l : list Rsp) : nat := length (filter fin (firstn i l)).

  Lemma fc_app i l m : i <= length l -> fc i (l ++ m) = fc i l.
  Proof. intros Li. unfold fc. rewrite firstn_app. replace (i - length l) with 0 by lia. rewrite app_nil_r. reflexivity. Qed.

  Lemma firstn_snoc_nth {T} (l : list T) i x : nth_error l i = Some x -> firstn (S i) l = firstn i l ++ [x].
  Proof.
    revert i. induction l as [|a t IH]; intros i E; [destruct i; discriminate E|].
    destruct i as [|i]; cbn in E |- *; [injection E as ->; reflexivity|]. change (a :: firstn (S i) t = a :: firstn i t ++ [x]). rewrite (IH i E). reflexivity.
  Qed.

  Lemma fc_step i l x : nth_error l i = Some x -> fc (S i) l = fc i l + (if fin x then 1 else 0).
  Proof. intros E. unfold fc. rewrite (firstn_snoc_nth l i x E), filter_app, length_app. cbn. destruct (fin x); reflexivity. Qed.

  (** ** ES142: the state *)
  Record fstate := FS { f_v : V; f_gen : list (nat * nat * nat * nat); f_bn : nat -> nat; f_rd : list nat }.
  Definition nset (f : nat -> nat) (k x : nat) : nat -> nat := fun j => if Nat.eqb j k then x else f j.
  Definition finit : fstate := FS (vinit A W Q' L N Rsp) [] (fun _ => 0) [].

  Inductive fev := FEV (e : vev) | FEGen (k : nat) (x : Rsp).

  (** ** ES143-ES144: the steps; [FGen]'s guard is the back-end contract *)
  Inductive FStep : fstate -> fev -> fstate -> Prop :=
  | FOpen v v' gs bn rd k : VSt v (VEU W L Rsp (UEOpen W L k)) v' ->
      FStep (FS v gs bn rd) (FEV (VEU W L Rsp (UEOpen W L k))) (FS v' gs (nset bn k 0) rd)
  | FReq v e v' gs bn rd : VSt v (VEU W L Rsp e) v' -> (forall k, e <> UEOpen W L k) ->
      FStep (FS v gs bn rd) (FEV (VEU W L Rsp e)) (FS v' gs bn rd)
  | FGen v v' gs bn rd k g c x m le : nth_error (uslots (vu v)) k = Some (SL g (Some c)) ->
      nth_error (ulog (vu v)) m = Some le -> l_slot Q' le = k -> l_gen Q' le = rgen c -> l_idx Q' le = bn k ->
      VSt v (VEResp W L Rsp k x) v' ->
      FStep (FS v gs bn rd) (FEGen k x)
        (FS v' (gs ++ [(k, rgen c, length (rin (vr v k)), bn k)]) (nset bn k (bn k + if fin x then 1 else 0)) rd)
  | FRead v v' gs bn rd k : VSt v (VERead W L Rsp k) v' ->
      FStep (FS v gs bn rd) (FEV (VERead W L Rsp k)) (FS v' gs bn (rd ++ [rpos (vr v k)])).

  Local Abbreviation FI := (fun f : fstate => f = finit).
  Local Abbreviation FReach := (Reach fstate fev FI FStep).

  (** The request a delivery was generated for: from the read position,
      the generation record and the commit log; no queue, no client. *)
  Definition GeneratedFor (f : fstate) (m p : nat) : Prop :=
    exists d pos idx mm le, nth_error (vdl (f_v f)) m = Some d /\ nth_error (f_rd f) m = Some pos /\
      In (dk d, dg d, pos, idx) (f_gen f) /\ nth_error (ulog (vu (f_v f))) mm = Some le /\
      l_slot Q' le = dk d /\ l_gen Q' le = dg d /\ l_idx Q' le = idx /\ l_src Q' le = Some p.
  Definition Delivered (f : fstate) (m cl : nat) : Prop := exists d, nth_error (vdl (f_v f)) m = Some d /\ dcl d = cl.
  Definition Origin (f : fstate) (p cl : nat) : Prop := ReqOrigin A W Q' L Rsp (f_v f) p cl.

  (** ** ES144: projection *)
  Definition fobs (e : fev) : option vev := match e with FEV e0 => Some e0 | FEGen k x => Some (VEResp W L Rsp k x) end.

  Theorem gen_proj : ObsFwdSim V vev fstate fev vev VI VSt FI FStep (fun e => Some e) fobs (fun f v => v = f_v f).
  Proof.
    split; [intros f ->; exists (vinit A W Q' L N Rsp); split; reflexivity|].
    intros f v e f' _ -> St. destruct St as [v v' gs bn rd k Sv|v e v' gs bn rd Sv _|v v' gs bn rd k g c x m le _ _ _ _ _ Sv|v v' gs bn rd k Sv];
      (eexists [_], v'; split; [eapply STStep; [exact Sv|apply STRefl]|split; reflexivity]).
  Qed.

  Theorem gen_vreach f : FReach f -> VReach (f_v f).
  Proof.
    intros H. destruct (sim_reach_star _ _ _ _ _ _ _ _ _ (obsfwdsim_star _ _ _ _ _ _ _ _ _ _ _ _ gen_proj) f H) as (v & Hv & ->). exact Hv.
  Qed.

  Lemma gen_vinv f : FReach f -> VInv A W Q' L Rsp (f_v f).
  Proof. intros H. exact (vinv A W Q' L wb P mr fwd N Rsp fin _ (gen_vreach f H)). Qed.

  (** ** Shapes of the [ESResp] steps *)
  Lemma vstep_open v k v' : VSt v (VEU W L Rsp (UEOpen W L k)) v' ->
    exists sb ds sl lg fr sn dl g, nth_error sl k = Some (SL g None) /\ v = VS (US sb ds sl lg) fr sn dl /\
      v' = VS (US sb ds (upd sl k (SL (S g) (Some (rfresh A W Q' g)))) lg) (rset fr k (rempty Rsp g)) sn dl.
  Proof.
    intros St. inversion St; subst; [eexists _, _, _, _, _, _, _, _; split; [eassumption|split; reflexivity]|].
    exfalso. match goal with H : forall k0 : nat, UEOpen _ _ _ <> UEOpen _ _ k0 |- _ => exact (H k eq_refl) end.
  Qed.

  Lemma vstep_disp v k g v' : VSt v (VEU W L Rsp (UEDispatch W L k g)) v' ->
    exists sb ds sl lg fr sn dl gn c cl r s', nth_error sl k = Some (SL gn (Some c)) /\ nth_error sb g = Some (cl, r) /\
      v = VS (US sb ds sl lg) fr sn dl /\
      v' = VS (US sb (ds ++ [(g, r)]) (upd sl k (SL gn (Some (rassign A W Q' c (length ds) s')))) lg)
              (rset fr k (RSd (rg (fr k)) (rq (fr k) ++ [(length (rreqs c), cl)]) (rin (fr k)) (rpos (fr k))))
              (sn ++ [(k, rgen c, length (rreqs c), length ds)]) dl.
  Proof.
    intros St. inversion St; subst; [eexists _, _, _, _, _, _, _, _, _, _, _, _; split; [eassumption|split; [eassumption|split; reflexivity]]|].
    exfalso. match goal with H : forall k0 g0 : nat, UEDispatch _ _ _ _ <> UEDispatch _ _ k0 g0 |- _ => exact (H k g eq_refl) end.
  Qed.

  Lemma vstep_other v e v' : VSt v (VEU W L Rsp e) v' -> (forall k, e <> UEOpen W L k) -> (forall k g, e <> UEDispatch W L k g) ->
    exists u', USt (vu v) e u' /\ v' = VS u' (vr v) (vsent v) (vdl v).
  Proof. intros St No Nd. inversion St; subst; [exfalso; eapply No; reflexivity|exfalso; eapply Nd; reflexivity|eauto]. Qed.

  Lemma vstep_resp v k x v' : VSt v (VEResp W L Rsp k x) v' ->
    v' = VS (vu v) (rset (vr v) k (RSd (rg (vr v k)) (rq (vr v k)) (rin (vr v k) ++ [x]) (rpos (vr v k)))) (vsent v) (vdl v).
  Proof. intros St. inversion St; subst. reflexivity. Qed.

  Lemma vstep_read v k v' : VSt v (VERead W L Rsp k) v' ->
    exists g c j cl rest x, nth_error (uslots (vu v)) k = Some (SL g (Some c)) /\ rq (vr v k) = (j, cl) :: rest /\
      nth_error (rin (vr v k)) (rpos (vr v k)) = Some x /\
      v' = VS (vu v) (rset (vr v) k (RSd (rg (vr v k)) (if fin x then rest else (j, cl) :: rest) (rin (vr v k)) (S (rpos (vr v k)))))
              (vsent v) (vdl v ++ [DL cl k (rg (vr v k)) j x (fin x)]).
  Proof. intros St. inversion St; subst. cbn. eexists _, _, _, _, _, _. split; [eassumption|split; [eassumption|split; [eassumption|reflexivity]]]. Qed.

  (** ** The invariant *)
  Definition SlotG (f : fstate) (k : nat) (s : slot) : Prop :=
    (forall g i idx, In (k, g, i, idx) (f_gen f) -> g < sgen s) /\
    forall c, sconn s = Some c ->
      let y := vr (f_v f) k in
      (forall i idx, In (k, rgen c, i, idx) (f_gen f) <-> i < length (rin y) /\ idx = fc i (rin y)) /\
      f_bn f k = fc (length (rin y)) (rin y) /\
      rpos y <= length (rin y) /\
      map fst (rq y) = seq (fc (rpos y) (rin y)) (length (rreqs c) - fc (rpos y) (rin y)) /\
      fc (rpos y) (rin y) <= length (rreqs c).

  Definition GInv (f : fstate) : Prop :=
    (forall k s, nth_error (uslots (vu (f_v f))) k = Some s -> SlotG f k s) /\
    NoDup (map key (f_gen f)) /\
    (forall k g i idx, In (k, g, i, idx) (f_gen f) ->
       exists mm le, nth_error (ulog (vu (f_v f))) mm = Some le /\ l_slot Q' le = k /\ l_gen Q' le = g /\ l_idx Q' le = idx) /\
    length (f_rd f) = length (vdl (f_v f)) /\
    (forall m d pos, nth_error (vdl (f_v f)) m = Some d -> nth_error (f_rd f) m = Some pos -> In (dk d, dg d, pos, dj d) (f_gen f)).

  Lemma ginv_init : GInv finit.
  Proof.
    split; [|split; [constructor|split; [intros k g i idx []|split; [reflexivity|intros m d pos E; destruct m; discriminate E]]]].
    intros k s Ek. cbn in Ek. apply nth_error_In in Ek. apply repeat_spec in Ek. subst s.
    split; [intros g i idx []|intros c [=]].
  Qed.

  Lemma slotg_keep f f' k s s' :
    (forall g i idx, In (k, g, i, idx) (f_gen f') <-> In (k, g, i, idx) (f_gen f)) ->
    vr (f_v f') k = vr (f_v f) k -> f_bn f' k = f_bn f k -> sgen s' = sgen s ->
    (forall c', sconn s' = Some c' -> exists c, sconn s = Some c /\ rgen c' = rgen c /\ rreqs c' = rreqs c) ->
    SlotG f k s -> SlotG f' k s'.
  Proof.
    intros Eg Er Eb Gs Kc (G1 & G2). split.
    - intros g i idx I. rewrite Gs. exact (G1 g i idx (proj1 (Eg g i idx) I)).
    - intros c' Ec'. destruct (Kc c' Ec') as (c & Ec & G & Rq). cbv zeta. rewrite Er, Eb, G, Rq.
      destruct (G2 c Ec) as (H1 & H2 & H3 & H4 & H5). split; [|exact (conj H2 (conj H3 (conj H4 H5)))].
      intros i idx. split; intros I; [apply H1, Eg, I|apply Eg, H1, I].
  Qed.

  Lemma log_keep_ex u u' : (exists l, ulog u' = ulog u ++ l) ->
    forall mm le, nth_error (ulog u) mm = Some le -> nth_error (ulog u') mm = Some le.
  Proof. intros (l & E) mm le Em. rewrite E. rewrite nth_error_app1; [exact Em|exact (nth_some_lt _ _ _ Em)]. Qed.

  Theorem ginv_step f e f' : VInv A W Q' L Rsp (f_v f) -> GInv f -> FStep f e f' -> GInv f'.
  Proof.
    intros Vi (Sg & Nd & Lx & Lr & Rd) St.
    destruct Vi as (VS1 & _ & _ & _ & _ & _ & _).
    destruct St as [v v' gs bn rd k Sv|v e v' gs bn rd Sv No|v v' gs bn rd k g c x m le Ek Em Es Eg Ei Sv|v v' gs bn rd k Sv];
      cbn [f_v f_gen f_bn f_rd] in *.
    - (* open *)
      destruct (vstep_open v k v' Sv) as (sb & ds & sl & lg & fr & sn & dl & g & Ek & -> & ->). cbn [v_u v_r v_sent v_dl u_slots u_log] in *.
      pose proof (nth_some_lt _ _ _ Ek) as Lk.
      split; [|split; [exact Nd|split; [exact Lx|split; [exact Lr|exact Rd]]]].
      intros j s' Ej. cbn [f_v v_u u_slots] in Ej. rewrite nth_upd in Ej by exact Lk. destruct (Nat.eqb_spec j k) as [->|Nj].
      + injection Ej as <-. destruct (Sg k _ Ek) as (G1 & _). cbn [s_gen f_gen] in G1. split.
        * intros g0 i idx I. pose proof (G1 g0 i idx I). cbn. lia.
        * intros c [= <-]. cbv zeta. cbn [f_v v_r f_bn f_gen]. rewrite rset_same. unfold nset. rewrite Nat.eqb_refl. cbn.
          split; [intros i idx; split; [intros I; pose proof (G1 g i idx I); lia|intros (Li & _); lia]|].
          repeat split; unfold fc; cbn; lia.
      + apply (slotg_keep (FS (VS (US sb ds sl lg) fr sn dl) gs bn rd) _ j s' s').
        * intros; reflexivity.
        * cbn [f_v v_r]. rewrite rset_other by exact Nj. reflexivity.
        * cbn [f_bn]. unfold nset. destruct (Nat.eqb_spec j k); [contradiction|reflexivity].
        * reflexivity.
        * intros c' E'. exists c'. auto.
        * exact (Sg j s' Ej).
    - (* request side *)
      destruct e as [cl r|k|k g|k|k ev|k|k|k]; [| exfalso; exact (No k eq_refl) | |..].
      2: { (* dispatch *)
        destruct (vstep_disp v k g v' Sv) as (sb & ds & sl & lg & fr & sn & dl & gn & c & cl & r & s' & Ek & Eg & -> & ->).
        cbn [v_u v_r v_sent v_dl u_slots u_log] in *. pose proof (nth_some_lt _ _ _ Ek) as Lk.
        split; [|split; [exact Nd|split; [exact Lx|split; [exact Lr|exact Rd]]]].
        intros j s0 Ej. cbn [f_v v_u u_slots] in Ej. rewrite nth_upd in Ej by exact Lk. destruct (Nat.eqb_spec j k) as [->|Nj].
        - injection Ej as <-. destruct (Sg k _ Ek) as (G1 & G2). destruct (G2 c eq_refl) as (H1 & H2 & H3 & H4 & H5).
          cbn [f_v v_r f_gen f_bn s_gen s_conn] in G1, H1, H2, H3, H4, H5. split; [exact G1|].
          intros c2 [= <-]. cbv zeta. cbn [f_v v_r f_gen f_bn]. rewrite rset_same. cbn [rg rq rin rpos r_gen r_reqs rassign].
          split; [exact H1|split; [exact H2|split; [exact H3|split]]].
          + rewrite map_app, H4, length_app. cbn [length map fst].
            replace (length (rreqs c) + 1 - fc (rpos (fr k)) (rin (fr k))) with (S (length (rreqs c) - fc (rpos (fr k)) (rin (fr k)))) by lia.
            rewrite seq_S. f_equal. f_equal. lia.
          + rewrite length_app. cbn. lia.
        - apply (slotg_keep (FS (VS (US sb ds sl lg) fr sn dl) gs bn rd) _ j s0 s0).
          + intros; reflexivity.
          + cbn [f_v v_r]. rewrite rset_other by exact Nj. reflexivity.
          + reflexivity.
          + reflexivity.
          + intros c' E'. exists c'. auto.
          + exact (Sg j s0 Ej). }
      all: destruct (vstep_other v _ v' Sv No ltac:(intros ? ? ?; discriminate)) as (u' & Su & ->);
        destruct (uother A W Q' L wb P mr fwd _ _ u' Su No ltac:(intros ? ? ?; discriminate)) as (_ & _ & (Ln & Kp) & Lg);
        assert (Lp : exists l, ulog u' = ulog (vu v) ++ l) by
          (destruct Lg as [El|(_ & _ & _ & le0 & _ & _ & _ & _ & El)]; [exists []; rewrite El, app_nil_r; reflexivity|exists [le0]; exact El]);
        cbn [v_u v_r v_sent v_dl] in *;
        (split; [|split; [exact Nd|split; [|split; [exact Lr|exact Rd]]]]);
        [ intros j s' Ej; destruct (Kp j s' Ej) as (s & Ej0 & Gs & Kc);
          exact (slotg_keep (FS v gs bn rd) (FS (VS u' (vr v) (vsent v) (vdl v)) gs bn rd) j s s' (fun _ _ _ => conj (fun I => I) (fun I => I))
                   eq_refl eq_refl Gs Kc (Sg j s Ej0))
        | intros k0 g0 i idx I; destruct (Lx k0 g0 i idx I) as (mm & le & Em & E1 & E2 & E3);
          exists mm, le; split; [exact (log_keep_ex _ _ Lp mm le Em)|auto] ].
    - (* generation *)
      pose proof (vstep_resp v k x v' Sv) as ->. cbn [v_u v_r v_sent v_dl] in *.
      pose proof (nth_some_lt _ _ _ Ek) as Lk.
      destruct (Sg k _ Ek) as (G1 & G2). destruct (G2 c eq_refl) as (H1 & H2 & H3 & H4 & H5). cbn [f_v f_gen f_bn] in G1, H1, H2, H3, H4, H5.
      destruct (VS1 k _ Ek) as (_ & _ & T). destruct (T c eq_refl) as (T1 & _).
      cbn [s_gen] in T1.
      set (y := vr v k) in *.
      assert (Fresh : forall idx, ~ In (k, rgen c, length (rin y), idx) gs) by (intros idx I; apply H1 in I as (Li & _); lia).
      split; [|split; [|split; [|split; [exact Lr|]]]].
      + intros j s0 Ej. cbn [f_v v_u] in Ej. destruct (Nat.eqb_spec j k) as [->|Nj].
        * rewrite Ek in Ej. injection Ej as <-. split.
          -- intros g0 i idx I. apply in_app_or in I as [I|[E|[]]]; [exact (G1 g0 i idx I)|injection E as <- _ _; cbn; lia].
          -- intros c2 [= <-]. cbv zeta. cbn [f_v v_r f_gen f_bn]. rewrite rset_same. cbn [rg rq rin rpos]. fold y.
             rewrite length_app. cbn [length]. unfold nset. rewrite Nat.eqb_refl.
             split; [|split; [|split; [lia|split; [rewrite fc_app by lia; exact H4|rewrite fc_app by lia; exact H5]]]].
             ++ intros i idx. split.
                ** intros I. apply in_app_or in I as [I|[E|[]]].
                   --- apply H1 in I as (Li & ->). split; [lia|]. rewrite fc_app by lia. reflexivity.
                   --- injection E as <- <-. split; [lia|]. rewrite fc_app by lia. exact H2.
                ** intros (Li & ->). destruct (Nat.eq_dec i (length (rin y))) as [->|Ni].
                   --- apply in_or_app. right. left. rewrite fc_app by lia. rewrite H2. reflexivity.
                   --- apply in_or_app. left. apply H1. split; [lia|]. rewrite fc_app by lia. reflexivity.
             ++ replace (length (rin y) + 1) with (S (length (rin y))) by lia.
                rewrite H2, (fc_step (length (rin y)) (rin y ++ [x]) x) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
                rewrite fc_app by lia. reflexivity.
        * apply (slotg_keep (FS v gs bn rd) _ j s0 s0).
          -- intros g0 i idx. cbn. split; intros I; [|apply in_or_app; left; exact I].
             apply in_app_or in I as [I|[E|[]]]; [exact I|injection E as E1 _ _ _; congruence].
          -- cbn [f_v v_r]. rewrite rset_other by exact Nj. reflexivity.
          -- cbn [f_bn]. unfold nset. destruct (Nat.eqb_spec j k); [contradiction|reflexivity].
          -- reflexivity.
          -- intros c' E'. exists c'. auto.
          -- exact (Sg j s0 Ej).
      + cbn [f_gen]. rewrite map_app. apply nodup_snoc; [exact Nd|]. intros I. apply in_map_iff in I as ([[[k0 g0] i0] idx0] & E & I).
        cbn in E. injection E as -> -> ->. exact (Fresh idx0 I).
      + intros k0 g0 i idx I. cbn [f_gen f_v v_u] in I |- *. apply in_app_or in I as [I|[E|[]]]; [exact (Lx k0 g0 i idx I)|].
        injection E as <- <- _ <-. exists m, le. auto.
      + intros m0 d pos Em0 Ep0. cbn [f_gen]. apply in_or_app. left. exact (Rd m0 d pos Em0 Ep0).
    - (* read *)
      destruct (vstep_read v k v' Sv) as (g & c & j & cl & rest & x & Ek & Eq & Ex & ->). cbn [v_u v_r v_sent v_dl] in *.
      destruct (Sg k _ Ek) as (G1 & G2). destruct (G2 c eq_refl) as (H1 & H2 & H3 & H4 & H5). cbn [f_v f_gen f_bn] in G1, H1, H2, H3, H4, H5.
      destruct (VS1 k _ Ek) as (_ & _ & T). destruct (T c eq_refl) as (_ & T2 & _).
      set (y := vr v k) in *. rewrite Eq in H4. cbn [map fst] in H4.
      assert (Lp : rpos y < length (rin y)) by exact (nth_some_lt _ _ _ Ex).
      assert (Ln : 0 < length (rreqs c) - fc (rpos y) (rin y)) by (destruct (length (rreqs c) - fc (rpos y) (rin y)); [discriminate H4|lia]).
      destruct (length (rreqs c) - fc (rpos y) (rin y)) as [|n] eqn:En; [lia|]. cbn [seq] in H4. injection H4 as Ej Hr.
      split; [|split; [exact Nd|split; [exact Lx|split; [cbn [f_rd f_v v_dl]; rewrite !length_app; cbn; lia|]]]].
      + intros j0 s0 Ej0. cbn [f_v v_u] in Ej0. destruct (Nat.eqb_spec j0 k) as [->|Nj].
        * rewrite Ek in Ej0. injection Ej0 as <-. split; [exact G1|].
          intros c2 [= <-]. cbv zeta. cbn [f_v v_r f_gen f_bn]. rewrite rset_same. cbn [rg rq rin rpos]. fold y.
          split; [exact H1|split; [exact H2|split; [lia|]]]. rewrite (fc_step _ _ x Ex).
          destruct (fin x) eqn:Fx; cbn [map fst].
          -- rewrite Hr. split; [f_equal; lia|lia].
          -- rewrite Ej, Hr, Nat.add_0_r, En. cbn. split; [reflexivity|lia].
        * apply (slotg_keep (FS v gs bn rd) _ j0 s0 s0).
          -- intros; reflexivity.
          -- cbn [f_v v_r]. rewrite rset_other by exact Nj. reflexivity.
          -- reflexivity.
          -- reflexivity.
          -- intros c' E'. exists c'. auto.
          -- exact (Sg j0 s0 Ej0).
      + intros m d pos Em Ep. cbn in Em.
        apply nth_snoc_inv in Em as [(Em & Lm)|(-> & ->)]; apply nth_snoc_inv in Ep as [(Ep & Lm')|(Ep & ->)].
        * exact (Rd m d pos Em Ep).
        * lia.
        * lia.
        * cbn [d_k d_g d_j]. rewrite T2. apply H1. split; [exact Lp|]. exact Ej.
  Qed.

  Theorem ginv : Invariant fstate fev FI FStep GInv.
  Proof.
    apply (rel_invariant _ _ _ _ (fun f => VInv A W Q' L Rsp (f_v f))).
    - intros f H. exact (gen_vinv f H).
    - intros f ->. exact ginv_init.
    - intros f e f' Vi Gi St. exact (ginv_step f e f' Vi Gi St).
  Qed.

  (** ** ES146: the stream and the reads *)
  Theorem gen_stream f k g c : FReach f -> nth_error (uslots (vu (f_v f))) k = Some (SL g (Some c)) ->
    (forall i idx, In (k, rgen c, i, idx) (f_gen f) <-> i < length (rin (vr (f_v f) k)) /\ idx = fc i (rin (vr (f_v f) k))) /\
    f_bn f k = fc (length (rin (vr (f_v f) k))) (rin (vr (f_v f) k)).
  Proof.
    intros H Ek. destruct (ginv f H) as (Sg & _). destruct (proj2 (Sg k _ Ek) c eq_refl) as (H1 & H2 & _). auto.
  Qed.

  Theorem gen_read f m d pos : FReach f -> nth_error (vdl (f_v f)) m = Some d -> nth_error (f_rd f) m = Some pos ->
    In (dk d, dg d, pos, dj d) (f_gen f).
  Proof. intros H. exact (proj2 (proj2 (proj2 (proj2 (ginv f H)))) m d pos). Qed.

  Lemma gen_rd f m d : FReach f -> nth_error (vdl (f_v f)) m = Some d -> exists pos, nth_error (f_rd f) m = Some pos.
  Proof.
    intros H Em. destruct (ginv f H) as (_ & _ & _ & Ln & _). destruct (nth_error (f_rd f) m) as [pos|] eqn:E; [eauto|].
    apply nth_error_None in E. pose proof (nth_some_lt _ _ _ Em). lia.
  Qed.

  Section Contract.
    Hypotheses (Hf : faithful_tr wb view R P mr) (Hs : accept_stable mr).

    Lemma log_src f mm le : FReach f -> nth_error (ulog (vu (f_v f))) mm = Some le -> exists p, l_src Q' le = Some p.
    Proof.
      intros H Em. pose proof (res_src A W Q Q' L wb view R P mr fwd N Hf Hs _
        (unify_qreach A W Q' L wb P mr fwd N _ (resp_unify_reach A W Q' L wb P mr fwd N Rsp fin _ (gen_vreach f H)))) as Fs.
      rewrite Forall_forall in Fs. destruct (l_src Q' le) as [p|] eqn:Ep; [eauto|]. exfalso. exact (Fs le (nth_error_In _ _ Em) Ep).
    Qed.

    (** Two commits at one (slot, generation, index) have one source. *)
    Lemma src_fun f mm mm' le le' p p' : FReach f -> nth_error (ulog (vu (f_v f))) mm = Some le -> nth_error (ulog (vu (f_v f))) mm' = Some le' ->
      l_slot Q' le = l_slot Q' le' -> l_gen Q' le = l_gen Q' le' -> l_idx Q' le = l_idx Q' le' -> l_src Q' le = Some p -> l_src Q' le' = Some p' -> p = p'.
    Proof.
      intros H Em Em' E1 E2 E3 Ep Ep'. destruct (gen_vinv f H) as (_ & _ & _ & Nd & _ & Lo & _).
      pose proof (Lo mm le p Em Ep) as I. pose proof (Lo mm' le' p' Em' Ep') as I'. rewrite E1, E2, E3 in I.
      pose proof (keys_in _ _ Nd I _ I' eq_refl) as E. injection E as ->. reflexivity.
    Qed.

    (** ** ES145: a generated response has a commit with a unique source *)
    Theorem gen_src f k g i idx : FReach f -> In (k, g, i, idx) (f_gen f) ->
      exists! p, exists mm le, nth_error (ulog (vu (f_v f))) mm = Some le /\ l_slot Q' le = k /\ l_gen Q' le = g /\
        l_idx Q' le = idx /\ l_src Q' le = Some p.
    Proof.
      intros H I. destruct (ginv f H) as (_ & _ & Lx & _). destruct (Lx k g i idx I) as (mm & le & Em & E1 & E2 & E3).
      destruct (log_src f mm le H Em) as (p & Ep). exists p. split; [exists mm, le; auto|].
      intros p' (mm' & le' & Em' & E1' & E2' & E3' & Ep'). exact (src_fun f mm mm' le le' p p' H Em Em' ltac:(congruence) ltac:(congruence) ltac:(congruence) Ep Ep').
    Qed.

    (** ** ES147: the generation source is the request the queue named *)
    Theorem gen_queue f m d p : FReach f -> nth_error (vdl (f_v f)) m = Some d ->
      GeneratedFor f m p <-> Corresponds A W Q' L Rsp (f_v f) d p.
    Proof.
      intros H Em. destruct (gen_vinv f H) as (_ & _ & _ & Nd & _ & Lo & _). destruct (ginv f H) as (_ & Ng & Lx & _).
      destruct (gen_rd f m d H Em) as (pos & Ep). pose proof (gen_read f m d pos H Em Ep) as Ig. split.
      - intros (d0 & pos0 & idx & mm & le & Ed & Epos & Ig0 & Eml & E1 & E2 & E3 & Es). rewrite Em in Ed. injection Ed as <-.
        rewrite Ep in Epos. injection Epos as <-.
        pose proof (keys_in _ _ Ng Ig _ Ig0 eq_refl) as E. injection E as ->.
        pose proof (Lo mm le p Eml Es) as I. rewrite E1, E2, E3 in I. exact I.
      - intros C. destruct (Lx _ _ _ _ Ig) as (mm & le & Eml & E1 & E2 & E3). destruct (log_src f mm le H Eml) as (p' & Es).
        pose proof (Lo mm le p' Eml Es) as I. rewrite E1, E2, E3 in I. pose proof (keys_in _ _ Nd C _ I eq_refl) as E.
        injection E as ->. exists d, pos, (dj d), mm, le. auto 10.
    Qed.

    (** ** ES148: end to end *)
    Theorem gen_e2e f m cl : FReach f -> Delivered f m cl -> exists! p, GeneratedFor f m p /\ Origin f p cl.
    Proof.
      intros H (d & Em & <-). destruct (resp_owner A W Q' L wb P mr fwd N Rsp fin (f_v f) d (dcl d) (gen_vreach f H)
        (conj (nth_error_In _ _ Em) eq_refl)) as (p & (C & O) & _).
      exists p. split; [split; [exact (proj2 (gen_queue f m d p H Em) C)|exact O]|].
      intros p' (G' & _).
      apply (corr_fun A W Q' L Rsp (f_v f) d); [exact (gen_vinv f H)|exact C|exact (proj1 (gen_queue f m d p' H Em) G')].
    Qed.

    (** The whole chain: the client's submission, its dispatch, the back
        end's commit (whose request is related to the forwarded one), the
        generation, the read, the delivery to that client. *)
    Theorem gen_e2e_full f m cl : FReach f -> Delivered f m cl ->
      exists p g r d pos mm le, nth_error (vdl (f_v f)) m = Some d /\ dcl d = cl /\ nth_error (f_rd f) m = Some pos /\
        nth_error (usub (vu (f_v f))) g = Some (cl, r) /\ nth_error (udisp (vu (f_v f))) p = Some (g, r) /\
        nth_error (ulog (vu (f_v f))) mm = Some le /\ l_src Q' le = Some p /\ R (l_q Q' le) (view (fwd r)) /\
        In (dk d, dg d, pos, l_idx Q' le) (f_gen f) /\ l_slot Q' le = dk d /\ l_gen Q' le = dg d.
    Proof.
      intros H Dl. destruct (gen_e2e f m cl H Dl) as (p & ((d & pos & idx & mm & le & Em & Ep & Ig & Eml & E1 & E2 & E3 & Es) & O) & _).
      destruct Dl as (d0 & Em0 & Ec). rewrite Em in Em0. injection Em0 as <-.
      destruct (proj1 (resp_usafe A W Q Q' L wb view R P mr fwd N Rsp fin Hf Hs (f_v f) (gen_vreach f H)) mm le Eml)
        as (p0 & g0 & cl0 & r0 & Ep0 & Eg0 & Es0 & Rq).
      rewrite Es in Ep0. injection Ep0 as <-. destruct O as (g & r & Ed & Eu). rewrite Ed in Eg0. injection Eg0 as <- <-.
      exists p, g, r, d, pos, mm, le. subst idx. auto 20.
    Qed.

    (** ** INV39: the same uniqueness by composing two correspondences *)
    Definition GenRel (f : fstate) (le : lent Q') (m : nat) : Prop :=
      exists d pos, nth_error (vdl (f_v f)) m = Some d /\ nth_error (f_rd f) m = Some pos /\
        In (dk d, dg d, pos, l_idx Q' le) (f_gen f) /\ l_slot Q' le = dk d /\ l_gen Q' le = dg d.

    Theorem gen_owned f m d : FReach f -> nth_error (vdl (f_v f)) m = Some d ->
      Owned nat nat (Comp nat (lent Q') nat (fun p le => l_src Q' le = Some p) (GenRel f) (ulog (vu (f_v f))))
        (seq 0 (length (udisp (vu (f_v f))))) m.
    Proof.
      intros H Em. destruct (ginv f H) as (_ & Ng & Lx & _).
      destruct (gen_rd f m d H Em) as (pos & Ep). pose proof (gen_read f m d pos H Em Ep) as Ig.
      destruct (Lx _ _ _ _ Ig) as (mm & le & Eml & E1 & E2 & E3).
      pose proof (res_ids A W Q' L wb P mr fwd N _
        (unify_qreach A W Q' L wb P mr fwd N _ (resp_unify_reach A W Q' L wb P mr fwd N Rsp fin _ (gen_vreach f H)))) as Id.
      apply owned_comp.
      - exists le. split; [exact (nth_error_In _ _ Eml)|split; [exists d, pos; rewrite E3; auto|]].
        intros le' I' (d' & pos' & Ed' & Ep' & Ig' & E1' & E2'). rewrite Em in Ed'. injection Ed' as <-. rewrite Ep in Ep'. injection Ep' as <-.
        pose proof (keys_in _ _ Ng Ig _ Ig' eq_refl) as E. injection E as E. apply In_nth_error in I' as (mm' & Em').
        assert (mm' = mm) as ->; [|congruence].
        exact (Id mm' mm le' le Em' Eml ltac:(congruence) ltac:(congruence) ltac:(congruence)).
      - intros le' I' _. apply In_nth_error in I' as (mm' & Em'). destruct (log_src f mm' le' H Em') as (p & Es).
        exists p. split.
        + destruct (proj1 (resp_usafe A W Q Q' L wb view R P mr fwd N Rsp fin Hf Hs (f_v f) (gen_vreach f H)) mm' le' Em')
            as (p0 & g0 & cl0 & r0 & Ep0 & Eg0 & _). rewrite Es in Ep0. injection Ep0 as Ep0. subst p0. apply in_seq. pose proof (nth_some_lt _ _ _ Eg0). lia.
        + split; [exact Es|]. intros p' _ Es'. congruence.
    Qed.
  End Contract.
End Gen.
