(** * P3-128: nginx's PC evidence read as Profile 3.0 ordered inclusion

    The generic adapter is [FvHttp.P3PC]; this file instantiates it with
    the nginx results of the main line, without re-proving any of them.

    - [nio]: nginx's profile events classified into inputs (the client's
      writes and aborts) and outputs (everything nginx decides:
      deliveries, forwards, stops, the mid-stream signal, close).  It is
      injective, so nothing observable is lost.
    - [ngx_impl_p3]: any implementation with [PCEvid.Evidence] against
      [PCNginxComp.CNStep] whose environment keeps every committed request
      [Fwdable] has its ordered observations, on that environment, among
      those of the front-end profile [NStep]
      ([PCEvidNginx.ngx_impl_profile], then [P3PC.conforms_oobs]).
    - [ngx_impl_p3_iff]: on that environment, PC conformance and P3
      ordered inclusion are the same statement ([P3PC.conforms_iff_oobs]).
    - [ngx_contract_p3]: the connection model with any request decision
      contained in [D.c_req] ([PCEvidNginx.ngx_contract_profile]).
    - [ngx_impl_vobs], [ngx_impl_safe]: the visible projection and the
      transfer of ordered safety properties.

    The evidence edge from the C code to an implementation model is not
    touched: [Evidence] is a hypothesis here, as in [PCEvidNginx].  The
    connection-level implementation [PCNgxConn.IStep] (main-line PC79)
    instantiates [ngx_impl_p3] once its [ngx_conn_evidence] is
    available.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Spec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp PCEvid P3Core P3Compose P3ADec P3Ord P3PC.
From FvNgxBridge Require ImplDecide ImplConn PCNginxComp PCEvidNginx.
Import ListNotations.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module NC := FvNgxBridge.PCNginxComp.
Module EN := FvNgxBridge.PCEvidNginx.

Definition nio (e : nev) : nev + nev :=
  match e with NWrite _ | NAbort _ _ => inl e | _ => inr e end.

Lemma nio_inj x y : nio x = nio y -> x = y.
Proof. destruct x, y; cbn; intros E; congruence. Qed.

Section Ngx.
  Variable early : bytes -> bytes -> bool.
  Variable hostv : bytes.
  Variable part : bytes -> list bytes.
  Hypothesis Hh : hostv <> [].
  Hypothesis Hp : forall b, concat (part b) = b.

  Abbreviation xn := (I.kst * I.nst)%type.
  Abbreviation NProf := (lsp SInit (NStep D.lim early hostv) (@Some nev) nio).

  Section Impl.
    Variables (SI EI : Type) (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option (option nev)).
    Variables (pi : SI -> xn) (Inv Env : SI -> Prop).

    Abbreviation NImpl := (lsp InitI StepI (obind EI (option nev) nev lab (fun l => l)) nio).

    Theorem ngx_impl_p3 :
      Evidence SI EI xn (option nev) InitI StepI lab NC.CNInit (NC.CNStep early hostv) pi Inv Env ->
      (forall i, Env i -> NC.AllFwdableN hostv (pi i)) ->
      OObsLeOn NImpl NProf Env.
    Proof.
      intros Ev Hd. apply conforms_oobs.
      exact (EN.ngx_impl_profile early hostv part Hh Hp SI EI InitI StepI lab pi Inv Env Ev Hd).
    Qed.

    Theorem ngx_impl_p3_iff :
      ConformsOn SI EI st nev nev InitI StepI (obind EI (option nev) nev lab (fun l => l))
        SInit (NStep D.lim early hostv) (@Some nev) (fun _ i => Env i) <->
      OObsLeOn NImpl NProf Env.
    Proof. apply conforms_iff_oobs, nio_inj. Qed.

    Theorem ngx_impl_vobs :
      Evidence SI EI xn (option nev) InitI StepI lab NC.CNInit (NC.CNStep early hostv) pi Inv Env ->
      (forall i, Env i -> NC.AllFwdableN hostv (pi i)) ->
      forall s xs ys s', InitI s -> SRunTo NImpl s xs ys s' -> Env s' -> VObs NProf (flat xs) (flat ys).
    Proof.
      intros Ev Hd s xs ys s' Is T Es. pose proof (runto_len NImpl s xs ys s' T) as L.
      assert (O1 : OObs NProf (oev (combine xs ys))) by (apply (ngx_impl_p3 Ev Hd); exists s, xs, ys, s'; auto).
      pose proof (oobs_vobs NProf _ O1) as V. rewrite (ins_oev xs ys L), (outs_oev xs ys L) in V. exact V.
    Qed.

    Theorem ngx_impl_safe (Sf : list (nev + nev) -> Prop) :
      Evidence SI EI xn (option nev) InitI StepI lab NC.CNInit (NC.CNStep early hostv) pi Inv Env ->
      (forall i, Env i -> NC.AllFwdableN hostv (pi i)) -> SafeO Sf NProf ->
      forall h, OObsOn NImpl Env h -> Sf h.
    Proof. intros Ev Hd Sa h O1. exact (Sa h (ngx_impl_p3 Ev Hd h O1)). Qed.
  End Impl.

  Theorem ngx_contract_p3 (g : list Z -> D.cout -> Prop) : (forall x y, g x y -> y = D.c_req early x) ->
    OObsLeOn (lsp NC.CNInit (EN.CNStepG hostv g) (obind (option nev) (option nev) nev (@Some (option nev)) (fun l => l)) nio)
      NProf (NC.AllFwdableN hostv).
  Proof. intros Hg. apply conforms_oobs. exact (EN.ngx_contract_profile early hostv part Hh Hp g Hg). Qed.
End Ngx.
