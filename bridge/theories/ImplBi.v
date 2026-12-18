(** * EA3-09: a two-way implementation model with its own state

    [ImplRaw] has only the request direction.  [bst] adds, on its own
    state, what one upstream connection needs for responses: the bytes
    the back end wrote and its answers ([b_y]), the responses handed to
    the client ([b_ev]), and whether the connection is leased to the
    client ([b_busy]).  There is one client and one upstream connection,
    no pool, no log, no client index, no ids beyond positions: the id of
    a request is its position in [n_reqs], and nginx's request [k] is
    recomputed from [n_reqs] ([bfr]).

    - [BStep]: an [ImplRaw] step that accepts nothing ([BRaw]); accepting
      a request on the free connection, which leases it ([BAccept]);
      returning it ([BRelease]); the back end's interim and final
      answers, other bytes, close ([BAnsI], [BAnsF], [BJunk], [BFin]);
      nginx reading an exchange for the oldest waiting id ([BRead]).
    - [BEmb]: the relation to the request/response model ([ImplRR]).
    - [bi_fsim]: a forward simulation with model steps ([FSimStd]); every
      implementation step is matched by one model step.
    - [boi], [bi_obs_preserved]: the implementation's own two-way
      observation equals the model's observation of connection 0.
    - [bi_impl_secure]: every reachable state in its deployment is
      [BSafe]: both directions, on the implementation's own state. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope HeaderLowcase ImplRaw ImplPool ImplRR ImplSD
  ImplEA ImplEA2 ImplEA3.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2
  FvNgxBridge.ImplEA3.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.

Record bst := BS { b_c : R.rst; b_y : rup; b_ev : list ev; b_busy : bool }.

Definition binit : bst := BS R.rinit rfresh [] false.

Definition q0 : D.creq := D.CReq [] [] 0 [] [].

(** Nothing waiting, nothing unread, nginx still using the connection, the
    back end has not closed it. *)
Definition bidle (y : rup) : Prop :=
  r_pend y = [] /\ r_dead y = false /\ r_pos y = length (r_in y) /\ r_fin y = false.

Definition setb (x : bst) (y : rup) : bst := BS (b_c x) y (b_ev x) (b_busy x).

Section Step.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable xr : xreader.

  (** The request nginx wrote for id [k]. *)
  Definition bfr (c : R.rst) (k : nat) : request := qw_full (I.fw hostv part (T.fwq (nth k (I.n_reqs (R.rn c)) q0))).
  (** The back end's [k]-th request. *)
  Definition bgot (c : R.rst) (k : nat) : request := nth k (I.u_got (R.ru c)) rq0.
  Definition bwrite (n : I.nst) (q : D.creq) : list Z :=
    I.cwrite_k hostv (T.set_t q (T.c_uri (I.cbuf n))) (HeaderLowcase.c_keys (I.cbuf n)).

  Inductive BStep : bst -> bst -> Prop :=
  | BRaw x c' : R.RStep early hostv mr2 (b_c x) c' -> I.n_reqs (R.rn c') = I.n_reqs (R.rn (b_c x)) ->
      BStep x (BS c' (b_y x) (b_ev x) (b_busy x))
  | BAccept k n u y ev q r cl : I.n_closed n = false -> D.c_req early (I.cbuf n) = D.CAcc q r cl ->
      T.c_em (I.cbuf n) = false -> bidle y ->
      BStep (BS (R.RS k n u) y ev false)
            (BS (R.RS k (I.Nn (I.n_in n) (I.n_pos n + (length (I.cbuf n) - length r)) (I.n_reqs n ++ [q]) cl
                              (I.n_fq n ++ [T.fwq q]) (I.n_out n ++ bwrite n q)) u)
                (setpend y [length (I.n_reqs n)]) ev true)
  | BRelease c y ev : bidle y -> BStep (BS c y ev true) (BS c y ev false)
  | BAnsI x r : r_fin (b_y x) = false -> length (r_ans (b_y x)) < length (I.u_got (R.ru (b_c x))) ->
      interim (rsp_status r) = true -> one_ok (bgot (b_c x) (length (r_ans (b_y x)))) r = true ->
      BStep x (setb x (let y := b_y x in
                 RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y) (r_cur y ++ [r]) (r_bad y)))
  | BAnsF x r : r_fin (b_y x) = false -> length (r_ans (b_y x)) < length (I.u_got (R.ru (b_c x))) ->
      interim (rsp_status r) = false ->
      server_ok (bgot (b_c x) (length (r_ans (b_y x)))) (r_cur (b_y x) ++ [r]) = true ->
      BStep x (setb x (let y := b_y x in
                 RU (r_in y ++ rser r) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y ++ [r_cur y ++ [r]]) [] (r_bad y)))
  | BJunk x b : r_fin (b_y x) = false ->
      BStep x (setb x (let y := b_y x in
                 RU (r_in y ++ b) (r_pos y) (r_pend y) (r_dead y) (r_fin y) (r_ans y) (r_cur y) true))
  | BFin x :
      BStep x (setb x (let y := b_y x in
                 RU (r_in y) (r_pos y) (r_pend y) (r_dead y) true (r_ans y) (r_cur y) (r_bad y)))
  | BRead x k ks rs cn x' : b_busy x = true -> r_pend (b_y x) = k :: ks -> r_dead (b_y x) = false ->
      xr (r_fin (b_y x)) (offers_upgrade (bfr (b_c x) k)) (req_method (bfr (b_c x) k))
         (skipn (r_pos (b_y x)) (r_in (b_y x))) = Ok (rs, cn) x' ->
      BStep x (let y := b_y x in
               BS (b_c x)
                  (RU (r_in y) (length (r_in y) - length x') ks (negb (is_keep cn)) (r_fin y) (r_ans y) (r_cur y) (r_bad y))
                  (b_ev x ++ [EV 0 k 0 rs cn (r_pos y) (length (r_in y) - length x')])
                  (b_busy x)).
End Step.

(** ** The relation to [ImplRR] *)

Definition lof (b : bool) : lease := if b then LBusy 0 else LIdle.

(** The model state has one client and one upstream connection, holding
    the implementation's client state, requests, bytes written and back
    end; the forwarding record is the requests, all from client 0 on
    connection 0; the response side of connection 0 and the responses
    handed out are the implementation's. *)
Definition BEmb (x : bst) (s : rrs) : Prop :=
  let c := b_c x in let p := r_p s in
  p_nc p = 1 /\ p_nu p = 1 /\
  p_cl p 0 = CC (R.rkk c) (I.n_in (R.rn c)) (I.n_pos (R.rn c)) (I.n_reqs (R.rn c)) (I.n_closed (R.rn c)) /\
  p_up p 0 = CU (map (pair 0) (I.n_reqs (R.rn c))) (I.n_out (R.rn c)) (R.ru c) (lof (b_busy x)) /\
  p_log p = map (fun q => (0, 0, q)) (I.n_reqs (R.rn c)) /\
  r_u s 0 = b_y x /\ r_ev s = b_ev x.

Lemma fr_bfr hostv part p c k : p_log p = map (fun q => (0, 0, q)) (I.n_reqs (R.rn c)) ->
  fr hostv part p k = bfr hostv part c k.
Proof.
  intros El. unfold fr, bfr. rewrite El.
  change d0 with ((fun q => (0, 0, q)) q0). rewrite map_nth. reflexivity.
Qed.

Section Sim.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.
  Variable xr : xreader.
  Abbreviation RSt := (RRStep early hostv part mr2 xr).
  Abbreviation BSt := (BStep early hostv part mr2 xr).

  Lemma one s s' x' : RSt s s' -> BEmb x' s' -> exists s'', MStar rrs RSt s s'' /\ BEmb x' s''.
  Proof. intros St E. exists s'. split; [exact (MS1 _ _ s s' s' St (MS0 _ _ s'))|exact E]. Qed.

  Definition s0 : rrs :=
    RR (PS 1 (fset (fun _ => cfresh) 0 cfresh) 1 (fset (fun _ => ufresh) 0 ufresh) []) (fun _ => rfresh) [] [].

  Lemma init_star : MStar rrs RSt rinit s0.
  Proof.
    set (p1 := PS 1 (fset (fun _ => cfresh) 0 cfresh) 0 (fun _ => ufresh) []).
    apply (MS1 _ _ rinit (setp rinit p1)).
    { apply (RPool early hostv part mr2 xr rinit p1); [exact (PConnect early hostv mr2 pinit)|reflexivity|].
      intros u Hu. cbn in Hu. lia. }
    apply (MS1 _ _ (setp rinit p1) s0); [|apply MS0].
    apply (RPool early hostv part mr2 xr (setp rinit p1) _); [exact (PUpOpen early hostv mr2 p1)|reflexivity|].
    intros u Hu. cbn in Hu. lia.
  Qed.

  Lemma init_emb : BEmb binit s0.
  Proof. unfold BEmb. cbn. repeat split. Qed.

  (** Every step of the implementation is matched by one step of the
      model from the related state. *)
  Theorem bi_step x x' s : BSt x x' -> BEmb x s -> exists s', MStar rrs RSt s s' /\ BEmb x' s'.
  Proof.
    intros St E. destruct s as [p uu evs mk].
    destruct E as (Nc & Nu & E1 & E2 & El & Ey & Ev). cbn [r_p r_u r_ev] in *.
    assert (H0c : 0 < p_nc p) by lia. assert (H0u : 0 < p_nu p) by lia.
    destruct St as [[c y ev bz] c' St Hn|k n u y ev q r cl Cl Ec Em Id|c y ev Id
                   |[c y ev bz] r Fi Lg Ir Ok|[c y ev bz] r Fi Lg Ir Ok|[c y ev bz] b Fi|[c y ev bz]
                   |[c y ev bz] k ks rs cn x' Bz Pe De X];
      cbn [b_c b_y b_ev b_busy setb] in *.
    - (* an [ImplRaw] step that accepts nothing: a pool step *)
      destruct St as [w net n u b|w net n u|k n u d L1 L2|k n u d Cl L1 L2
                     |k n u q r cl Cl Ec Em|k n u q r cl w Cl Ec Em|k n u Cl Ec|k n u|k n u d L1 L2
                     |k n u q r cl B Ec|k n u B Ec|k n u];
        cbn [R.rkk R.rn R.ru] in E1, E2, El, Hn |- *.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PSend early hostv mr2 p 0 b H0c); cbn; rewrite E1; reflexivity|reflexivity|reflexivity]|].
        unfold BEmb, setp, setc, setk; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E1. cbn. auto 10.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PFin early hostv mr2 p 0 H0c); cbn; rewrite E1; reflexivity|reflexivity|reflexivity]|].
        unfold BEmb, setp, setc, setk; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E1. cbn. auto 10.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PNet early hostv mr2 p 0 d H0c); cbn; rewrite E1; assumption|reflexivity|reflexivity]|].
        unfold BEmb, setp, setc, setk; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E1. cbn. destruct k. auto 10.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PRecv early hostv mr2 p 0 d H0c); cbn; rewrite E1; assumption|reflexivity|reflexivity]|].
        unfold BEmb, setp, setc; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E1. cbn. auto 10.
      + cbn [I.n_reqs] in Hn. apply (f_equal (@length _)) in Hn. rewrite length_app in Hn. cbn in Hn. lia.
      + cbn [I.n_reqs] in Hn. apply (f_equal (@length _)) in Hn. rewrite length_app in Hn. cbn in Hn. lia.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PReject early hostv mr2 p 0 H0c); cbn; rewrite E1; assumption|reflexivity|reflexivity]|].
        unfold BEmb, setp, setc; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E1. cbn. auto 10.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PClose early hostv mr2 p 0 H0c)|reflexivity|reflexivity]|].
        unfold BEmb, setp, setc; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E1. cbn. auto 10.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PUDeliver early hostv mr2 p 0 d H0u); cbn; rewrite E2; assumption|reflexivity|]|].
        { intros v Hv. cbn in Hv |- *. assert (v = 0) by lia. subst v. rewrite fset_eq, E2. reflexivity. }
        unfold BEmb, setp, setu, setbe; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E2. cbn. auto 10.
      + assert (Ea : uavail (p_up p 0) = I.cavail2 n u) by (rewrite E2; reflexivity).
        eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PURead early hostv mr2 p 0 q r cl H0u); [cbn; rewrite E2; exact B|rewrite Ea; exact Ec]
                       |reflexivity|]|].
        { intros v Hv. cbn in Hv |- *. assert (v = 0) by lia. subst v. rewrite fset_eq, E2. reflexivity. }
        unfold BEmb, setp, setu, setbe; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, Ea, E2. cbn. auto 10.
      + assert (Ea : uavail (p_up p 0) = I.cavail2 n u) by (rewrite E2; reflexivity).
        eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PURej early hostv mr2 p 0 H0u); [cbn; rewrite E2; exact B|rewrite Ea; exact Ec]
                       |reflexivity|]|].
        { intros v Hv. cbn in Hv |- *. assert (v = 0) by lia. subst v. rewrite fset_eq, E2. reflexivity. }
        unfold BEmb, setp, setu, setbe; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E2. cbn. auto 10.
      + eapply one; [eapply (RPool early hostv part mr2 xr (RR p uu evs mk));
                       [apply (PUClose early hostv mr2 p 0 H0u)|reflexivity|]|].
        { intros v Hv. cbn in Hv |- *. assert (v = 0) by lia. subst v. rewrite fset_eq, E2. reflexivity. }
        unfold BEmb, setp, setu, setbe; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
        rewrite fset_eq, E2. cbn. auto 10.
    - (* accept: commit and lease *)
      cbn [R.rkk R.rn R.ru] in E1, E2, El.
      destruct Id as (Pe & De & Po & Fi).
      assert (Eb : ccbuf (p_cl p 0) = I.cbuf n) by (rewrite E1; reflexivity).
      assert (Fr : FreeOf p 0) by (intros v Hv; replace v with 0 by lia; rewrite E2; discriminate).
      assert (Li : u_lease (p_up p 0) = LIdle) by (rewrite E2; reflexivity).
      assert (W : bwrite hostv n q = I.cwrite_k hostv (T.set_t q (T.c_uri (ccbuf (p_cl p 0)))) (HeaderLowcase.c_keys (ccbuf (p_cl p 0))))
        by (rewrite Eb; reflexivity).
      eapply one.
      { apply (RAccept early hostv part mr2 xr (RR p uu evs mk) 0 0 q r cl (bwrite hostv n q)); cbn [r_p r_u];
          try (rewrite Ey; assumption).
        - exact H0u.
        - rewrite W. apply (PAccept early hostv mr2 p 0 0 q r cl H0c H0u); try rewrite Eb; try assumption.
          rewrite E1. exact Cl. }
      unfold BEmb, commit; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log R.rkk R.rn R.ru].
      rewrite !fset_eq, E1, E2, El, Ey. cbn [c_k c_in c_pos c_reqs u_fq u_out u_be lof].
      cbn. rewrite ?map_app, ?length_map. cbn. auto 10.
    - (* release *)
      eapply one.
      { destruct Id as (Pe & De & Po & Fi).
        apply (RRelease early hostv part mr2 xr (RR p uu evs mk) 0); cbn [r_p r_u]; try (rewrite Ey; assumption).
        - exact H0u.
        - apply (PRelease early hostv mr2 p 0 0 H0u). rewrite E2. reflexivity. }
      unfold BEmb, setp, setu, setl; cbn [r_p r_u r_ev b_c b_y b_ev b_busy p_nc p_nu p_cl p_up p_log].
      rewrite fset_eq, E2. cbn. auto 10.
    - (* interim answer *)
      eapply one.
      { apply (RAnsI early hostv part mr2 xr (RR p uu evs mk) 0 r H0u); cbn [r_p r_u]; rewrite ?Ey; [exact Fi| |exact Ir|].
        - rewrite E2. exact Lg.
        - unfold got. rewrite E2. exact Ok. }
      unfold BEmb, setr; cbn [r_p r_u r_ev b_c b_y b_ev b_busy]. rewrite fset_eq, Ey. auto 10.
    - (* final answer *)
      eapply one.
      { apply (RAnsF early hostv part mr2 xr (RR p uu evs mk) 0 r H0u); cbn [r_p r_u]; rewrite ?Ey; [exact Fi| |exact Ir|].
        - rewrite E2. exact Lg.
        - unfold got. rewrite E2. exact Ok. }
      unfold BEmb, setr; cbn [r_p r_u r_ev b_c b_y b_ev b_busy]. rewrite fset_eq, Ey. auto 10.
    - eapply one.
      { apply (RJunk early hostv part mr2 xr (RR p uu evs mk) 0 b H0u); cbn [r_p r_u]; rewrite Ey; exact Fi. }
      unfold BEmb, setr; cbn [r_p r_u r_ev b_c b_y b_ev b_busy]. rewrite fset_eq, Ey. auto 10.
    - eapply one; [apply (RFin early hostv part mr2 xr (RR p uu evs mk) 0 H0u)|].
      unfold BEmb, setr; cbn [r_p r_u r_ev b_c b_y b_ev b_busy]. rewrite fset_eq, Ey. auto 10.
    - (* nginx reads an exchange *)
      subst bz.
      eapply one.
      { apply (RRead early hostv part mr2 xr (RR p uu evs mk) 0 k ks 0 rs cn x' H0u); cbn [r_p r_u].
        - rewrite Ey. exact Pe.
        - rewrite Ey. exact De.
        - rewrite E2. reflexivity.
        - rewrite Ey, (fr_bfr hostv part p c k El). exact X. }
      unfold BEmb; cbn [r_p r_u r_ev b_c b_y b_ev b_busy]. rewrite fset_eq, Ey, Ev. auto 10.
  Qed.

  Theorem bi_fsim : FSimStd bst rrs BEmb binit BSt rinit RSt.
  Proof.
    split; [exists s0; split; [exact init_star|exact init_emb]|].
    intros x x' s _ _ E St. exact (bi_step x x' s St E).
  Qed.
End Sim.

(** ** The implementation's own observation *)

Definition boi (x : bst) : BObs :=
  let c := b_c x in let n := R.rn c in let u := R.ru c in let y := b_y x in
  BO 1 (map (fun q => (0, q, R.r_wire (R.rkk c), I.n_reqs n)) (I.n_reqs n)) (map (pair 0) (I.n_reqs n)) (I.n_out n)
     (I.u_dlv u) (I.u_got u) (I.u_pos u) (I.u_bclosed u) (b_ev x) (r_in y) (r_ans y) (r_bad y).

(** Every response handed out is on connection 0. *)
Lemma bi_ev_on early hostv part mr2 xr x : IR bst binit (BStep early hostv part mr2 xr) x ->
  forall e, In e (b_ev x) -> e_u e = 0.
Proof.
  induction 1 as [|x x' _ IH St]; [intros e []|].
  destruct St; cbn [b_ev setb] in *; try exact IH.
  intros e He. apply in_app_or in He as [He|[<-|[]]]; [exact (IH e He)|reflexivity].
Qed.

Lemma filter_log0 l : filter (up_is 0) (map (fun q : D.creq => (0, 0, q)) l) = map (fun q => (0, 0, q)) l.
Proof. induction l as [|q l IH]; [reflexivity|]. cbn. rewrite IH. reflexivity. Qed.

Lemma filter_ev0 l : (forall e, In e l -> e_u e = 0) -> filter (ev_on 0) l = l.
Proof.
  induction l as [|e l IH]; intros H; [reflexivity|]. cbn [filter]. unfold ev_on at 1.
  rewrite (H e (or_introl eq_refl)). cbn [Nat.eqb]. rewrite IH; [reflexivity|]. intros e' He'. exact (H e' (or_intror He')).
Qed.

Section Secure.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Variables (rp : RProfile) (xr : xreader).
  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RSt := (RRStep early hostv part mr xr).
  Abbreviation BSt := (BStep early hostv part mr xr).

  Theorem bi_obs_preserved :
    ObsPreserved bst rrs BObs (IR bst binit BSt) (MR rrs rinit RSt) BEmb boi (fun s => bo s 0).
  Proof.
    intros x s Rx _ (Nc & Nu & E1 & E2 & El & Ey & Ev).
    pose proof (bi_ev_on early hostv part mr xr x Rx) as Eo.
    unfold boi, bo. rewrite Nc, El, E2, Ey, Ev, filter_log0, map_map, (filter_ev0 _ Eo).
    unfold lent, cwire. cbn [fst snd u_fq u_out u_be]. rewrite E1. reflexivity.
  Qed.

  (** The implementation's deployment: the client's bytes are shorter than
      10^64 and every accepted request is in [RawScope]. *)
  Definition DepB (x : bst) : Prop := DepI (b_c x).

  Theorem bi_deploy_transfer :
    DeployTransfer bst rrs (IR bst binit BSt) (MR rrs rinit RSt) BEmb DepB (DepRR 0).
  Proof.
    intros x s _ _ (Nc & Nu & E1 & _) (Hb & Hs). split; [split|lia].
    - intros i Hi. rewrite Nc in Hi. assert (i = 0) by lia. subst i. unfold cwire. rewrite E1. exact Hb.
    - intros i q Hi Hq. rewrite Nc in Hi. assert (i = 0) by lia. subst i. rewrite E1 in Hq. exact (Hs q Hq).
  Qed.

  (** EA3-08, EA3-09: both directions, on the implementation's own state. *)
  Theorem bi_impl_secure x : Deploy hostv part rp xr -> IR bst binit BSt x -> DepB x ->
    BSafe early hostv part prof (boi x).
  Proof.
    intros Dp Rx Dx.
    exact (rr_transfer early hostv part prof rp xr bst binit BSt BEmb boi DepB 0 Dp
             (bi_fsim early hostv part mr xr) bi_obs_preserved bi_deploy_transfer x Rx Dx).
  Qed.
End Secure.
