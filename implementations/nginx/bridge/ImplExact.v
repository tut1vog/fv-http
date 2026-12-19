(** * IC09: whole output and global request identity in the two-way result

    [ImplEA3.BSafe] says what the back end consumed is the forwarded
    requests, and that each response handed out on a connection answers
    the request at the same position on that connection.  Two things were
    left out of the observation:

    - the whole output: [BSafe] does not say that the bytes nginx wrote on
      the connection, including those the back end never read, are the
      serialisation of the forwarded requests ([OutExact]);
    - the global identity of a request: [v_ev] carries the global id
      [e_id] of each response, but [BObs] does not carry the global ids of
      the requests on the connection, so "position [j] on this connection"
      could not be tied back to the global forwarding record.

    [XObs] adds [x_ids], the global ids of the requests carried on the
    connection, in order.  [XSafe] is [BSafe] plus [OutExact], plus: the
    [j]-th response handed out on the connection carries the [j]-th id
    on it ([IdsExact]), and no id is used twice.

    - [xo], [rr_model_xsafe]: the model ([ImplRR]) satisfies [XSafe] on
      every connection of every reachable state in its environment.
    - [xr_transfer]: any implementation that simulates into the model
      with model steps ([FSimStd]) and keeps [XObs] gets [XSafe] on its
      own states.
    - [boix], [bi_impl_secure_exact]: the instance for [ImplBi].  There
      the id of a request is its position, and [x_ids] is [seq 0 n].

    [ImplBi] is a separate state representation, not a separate
    implementation of the parsers: it reuses the same decoder, forwarder,
    back-end reader and step relations of [ImplRaw]/[ImplConn] (see
    docs/impl-closure.md, "ImplBi independence"). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompTrace ReqFwd ReqFwdSp InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDControls SDSpec.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplRaw ImplPool ImplRR ImplSD
  ImplEA ImplEA2 ImplEA3 ImplBi.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD FvNgxBridge.ImplEA FvNgxBridge.ImplEA2
  FvNgxBridge.ImplEA3 FvNgxBridge.ImplBi.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module R := FvNgxBridge.ImplRaw.

(** The two-way observation of a connection, with the global ids of the
    requests it carried. *)
Record XObs := XO { x_b : BObs; x_ids : list nat }.

Definition xo (s : rrs) (u : nat) : XObs := XO (bo s u) (ids_on (p_log (r_p s)) u).

Section XSafe.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).

  (** All bytes written on the connection are the forwarded requests. *)
  Definition OutExact (o : BObs) : Prop := D.bs (v_out o) = flat_map qw_bytes_sp (map (wr hostv part) (v_fq o)).

  (** IC09 (P1 [BSafe] without [OutputExact]): *)
  Definition BSafeExact (o : BObs) : Prop := BSafe early hostv part prof o /\ OutExact o.

  (** The [j]-th response on the connection carries the [j]-th global id
      on it. *)
  Definition IdsExact (o : XObs) : Prop :=
    forall j e, nth_error (v_ev (x_b o)) j = Some e -> nth_error (x_ids o) j = Some (e_id e).

  Definition XSafe (o : XObs) : Prop := BSafeExact (x_b o) /\ IdsExact o /\ NoDup (x_ids o).

  Lemma ids_exact_app (f : list ev) p j e : nth_error f j = Some e -> nth_error (map e_id f ++ p) j = Some (e_id e).
  Proof.
    intros H. assert (j < length f) by (apply nth_error_Some; rewrite H; discriminate).
    rewrite nth_error_app1 by (rewrite length_map; lia). rewrite nth_error_map, H. reflexivity.
  Qed.

  Variables (rp : RProfile) (xr : xreader).
  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RSt := (RRStep early hostv part mr xr).

  (** The model: every open connection of every reachable state in its
      environment. *)
  Theorem rr_model_xsafe u0 : Deploy hostv part rp xr ->
    ModelSecure rrs XObs (MR rrs rinit RSt) (fun s => xo s u0) XSafe (DepRR u0).
  Proof.
    intros Dp s Rs D0. pose proof Dp as [Hc Hp Hx].
    pose proof (rr_model_secure early hostv part prof rp xr u0 Dp s Rs D0) as Bs.
    destruct D0 as ((Bd & Sc) & Hu). apply rrreach_mr in Rs.
    split; [split; [exact Bs|]|split].
    - destruct (pu_reach early hostv part mr Hc Hp (r_p s) (rr_pool early hostv part mr xr s Rs) Bd Sc u0 Hu)
        as (Ho & _).
      unfold OutExact. cbn [xo x_b bo v_out v_fq]. rewrite Ho, D.bs_zs. reflexivity.
    - intros j e He. cbn [xo x_b x_ids bo v_ev] in *.
      destruct (rr_queue early hostv part mr xr s u0 Rs Hu) as (Q & _).
      rewrite Q. exact (ids_exact_app _ _ _ _ He).
    - cbn [xo x_ids]. apply ids_on_nodup.
  Qed.

  Variables (Im : Type) (init : Im) (step : Im -> Im -> Prop) (Rel : Im -> rrs -> Prop).
  Variables (ob : Im -> XObs) (DepI : Im -> Prop) (u0 : nat).

  (** IC09: the two-way transfer with the whole output and global ids. *)
  Theorem xr_transfer : Deploy hostv part rp xr ->
    FSimStd Im rrs Rel init step rinit RSt ->
    ObsPreserved Im rrs XObs (IR Im init step) (MR rrs rinit RSt) Rel ob (fun s => xo s u0) ->
    DeployTransfer Im rrs (IR Im init step) (MR rrs rinit RSt) Rel DepI (DepRR u0) ->
    ImplSecure Im XObs (IR Im init step) ob XSafe DepI.
  Proof.
    intros Dp F Op Dt.
    exact (ea3_transfer Im rrs XObs Rel ob (fun s => xo s u0) XSafe DepI (DepRR u0)
             init step rinit RSt F Op (rr_model_xsafe u0 Dp) Dt).
  Qed.
End XSafe.

(** ** The [ImplBi] instance *)

(** The id of the [k]-th request is [k]. *)
Definition boix (x : bst) : XObs := XO (boi x) (seq 0 (length (I.n_reqs (R.rn (b_c x))))).

Lemma ids_on_log0 (l : list D.creq) : ids_on (map (fun q => (0, 0, q)) l) 0 = seq 0 (length l).
Proof.
  unfold ids_on. rewrite length_map.
  rewrite (filter_ext_in _ (fun _ => true)); [apply forallb_filter_id, forallb_forall; reflexivity|].
  intros k _. unfold up_is.
  destruct (nth_in_or_default k (map (fun q => (0, 0, q)) l) d0) as [H|H].
  - apply in_map_iff in H as (q & <- & _). reflexivity.
  - rewrite H. reflexivity.
Qed.

Section BiX.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Variables (rp : RProfile) (xr : xreader).
  Abbreviation mr := (spec_full_mr prof).
  Abbreviation RSt := (RRStep early hostv part mr xr).
  Abbreviation BSt := (BStep early hostv part mr xr).

  Theorem bi_xobs_preserved :
    ObsPreserved bst rrs XObs (IR bst binit BSt) (MR rrs rinit RSt) BEmb boix (fun s => xo s 0).
  Proof.
    intros x s Rx Rs E. pose proof E as (_ & _ & _ & _ & El & _).
    unfold boix, xo. rewrite (bi_obs_preserved early hostv part prof xr x s Rx Rs E), El, ids_on_log0.
    reflexivity.
  Qed.

  (** IC09: both directions, the whole output, and the global ids, on the
      implementation's own state. *)
  Theorem bi_impl_secure_exact x : Deploy hostv part rp xr -> IR bst binit BSt x -> DepB x ->
    XSafe early hostv part prof (boix x).
  Proof.
    intros Dp Rx Dx.
    exact (xr_transfer early hostv part prof rp xr bst binit BSt BEmb boix DepB 0 Dp
             (bi_fsim early hostv part mr xr) bi_xobs_preserved
             (bi_deploy_transfer early hostv part prof xr) x Rx Dx).
  Qed.
End BiX.
