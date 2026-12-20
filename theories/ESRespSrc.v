(** * ES-VI-E3-B, part 3: one response-source interface, two paths

    The full-buffering path ([ESXRoute], ES250 underneath) and the
    streaming path ([ESStreamRoute], ES300 underneath) record forwarded
    responses differently.  [RespSource] is what both provide, stated on
    an abstract item type:

    - [rs_owner]: every forwarded response has exactly one owner request;
    - [rs_inj]: two responses go to the same stream iff they have the
      same owner;
    - [rs_commit]: a response that is not early answers a position with
      a back-end commit (full buffering: a dispatch position with its
      identity [JId]; streaming: a back-end commit at the position it
      answers);
    - [rs_nocommit]: an early response answers a position without one.

    [fb_source] proves it from [ESXRoute.route_chain] and
    [ESXRoute.route_same_owner]; [st_source] from
    [ESStreamRoute.final_route] and [ESStreamRoute.early_route].

    Bridge obligation (ES-VI-F): the streaming path's stream identities
    are the front end's own record, not ES240 stream keys; its forwarding
    is not yet connected to HTTP/2 frames as [ESXResp] does for the
    full-buffering path. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec.
From FvHttp Require Import CompStream ESResp ESJoint INVJLife ESMux ESBi ESXJoint ESXMain ESXRoute.
From FvHttp Require ESStream ESStreamLife ESStreamResp ESStreamRoute.
Import ListNotations.

Section Iface.
Variables (Item K : Type).
Variable In_i : Item -> Prop.
Variable stream : Item -> K.
Variable owner : Item -> nat -> Prop.
Variable early : Item -> bool.
Variable commit : Item -> Prop.

Record RespSource : Prop := {
  rs_owner : forall a, In_i a -> exists g, owner a g /\ forall g', owner a g' -> g' = g;
  rs_inj : forall a b g g', In_i a -> In_i b -> owner a g -> owner b g' -> (stream a = stream b <-> g = g');
  rs_commit : forall a, In_i a -> early a = false -> commit a;
  rs_nocommit : forall a, In_i a -> early a = true -> ~ commit a }.
End Iface.

(** ** The full-buffering instance *)
Section FB.
Context {Q D E : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list ESFrame.field).
Variable info : list ESFrame.field -> bool.
Variable qd0 : E.
Variable qdec : E -> bytes -> option (E * list ESFrame.field).
Variable p : H2Msg.mprofile.
Variable W2 : nat.
Variable t : H2Trans.tprofile.
Variables (A Wr Q' : Type) (wb : Wr -> list A) (P : Wr -> Prop) (mr : mreader Q' A).
Variable fwd : request -> Wr.
Variable N : nat.
Variable Rsp : Type.
Variable fin : Rsp -> bool.
Variables (B Ctx : Type) (ser : Ctx -> Rsp -> list B) (wok : Ctx -> Rsp -> Prop) (cls : Ctx -> Rsp -> bool).
Variable rd : Ctx -> bool -> list B -> option (Rsp * list B * bool).
Variables (qctx : Q' -> Ctx) (lctx : request -> Ctx).

Local Abbreviation xst := (@ESXJoint.xst Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xh1 := (@ESXJoint.xh1 Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation vdl := (fun J : xst => v_dl A Wr Q' request Rsp (ESGen.f_v A Wr Q' request Rsp (ESBytes.b_f A Wr Q' request Rsp B Ctx (xh1 J)))).
Local Abbreviation XRRx := (XRR lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx).
Local Abbreviation xj := (@ESXRoute.xj Q D E A Wr Q' Rsp B Ctx).
Local Abbreviation xrt := (@ESXRoute.xrt Q D E A Wr Q' Rsp B Ctx).

Definition fb_in (S : @xrs Q D E A Wr Q' Rsp B Ctx) (a : key * dlv Rsp) : Prop :=
  exists n b, nth_error (xrt S) n = Some (fst a, b) /\ nth_error (vdl (xj S)) n = Some (snd a).
Definition fb_owner (S : @xrs Q D E A Wr Q' Rsp B Ctx) (a : key * dlv Rsp) (g : nat) : Prop :=
  Owner A Wr Q' request Rsp B Ctx (xh1 (xj S)) (snd a) g.
Definition fb_commit (S : @xrs Q D E A Wr Q' Rsp B Ctx) (a : key * dlv Rsp) : Prop :=
  exists g pp k gn j, fb_owner S a g /\ dpos g (jdisp A Wr Q' request Rsp B Ctx (xh1 (xj S))) = Some pp /\
    JId A Wr Q' request Rsp B Ctx (xh1 (xj S)) g pp k gn j.

Theorem fb_source S : XRRx S -> RespSource (key * dlv Rsp) key (fb_in S) fst (fb_owner S) (fun _ => false) (fb_commit S).
Proof.
  intros H. pose proof (xrinv_reach lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx S H)
    as (Xr & _ & Ent).
  assert (Rt : forall a, fb_in S a -> In (snd a) (vdl (xj S)) /\ route A Wr Q' Rsp B Ctx (xj S) (snd a) = Some (fst a)).
  { intros (x, d) (n & b & E1 & E2). cbn in *. destruct (Ent n x b E1) as (d' & Ed & Er). rewrite E2 in Ed. injection Ed as <-.
    split; [exact (nth_error_In _ _ E2)|exact Er]. }
  split.
  - intros a Ia. destruct (Rt a Ia) as (Id & _).
    destruct (route_chain lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ _ Xr Id)
      as (g1 & pp & k & gn & j & x1 & q1 & m1 & g2 & Ow & Cl & Dp & Ji & Pos & Em & Ro & Rv & Rm & U). exists g1. split; [exact Ow|]. exact U.
  - intros a b g g' Ia Ib Oa Ob. destruct (Rt a Ia) as (Ida & Ra). destruct (Rt b Ib) as (Idb & Rb). split.
    + intros Es. rewrite Es in Ra.
      exact (route_same_owner lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx
               _ _ _ _ _ _ Xr Ida Idb Ra Rb Oa Ob).
    + intros Eg. subst g'.
      destruct (route_chain lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ _ Xr Ida)
        as (g1 & pp1 & k1 & gn1 & j1 & x1 & q1 & m1 & g21 & Ow1 & Cl1 & Dp1 & Ji1 & Pos1 & Em1 & Ro1 & Rv1 & Rm1 & U1).
      destruct (route_chain lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ _ Xr Idb)
        as (g2 & pp2 & k2 & gn2 & j2 & x2 & q2 & m2 & g22 & Ow2 & Cl2 & Dp2 & Ji2 & Pos2 & Em2 & Ro2 & Rv2 & Rm2 & U2).
      pose proof (U1 _ Oa) as Ea1. pose proof (U2 _ Ob) as Eb2. assert (G : g1 = g2) by congruence. rewrite <- G in Em2. rewrite Em1 in Em2. injection Em2 as Ex _. congruence.
  - intros a Ia _. destruct (Rt a Ia) as (Id & _).
    destruct (route_chain lim d0 dec info qd0 qdec p W2 t A Wr Q' wb P mr fwd N Rsp fin B Ctx ser wok cls rd qctx lctx _ _ Xr Id)
      as (g1 & pp & k & gn & j & x1 & q1 & m1 & g2 & Ow & Cl & Dp & Ji & Pos & Em & Ro & Rv & Rm & U). exists g1, pp, k, gn, j. auto.
  - intros a _ C. discriminate C.
Qed.
End FB.

(** ** The streaming instance *)
Section ST.
Variables (X H R T B P K : Type).
Variable fin : H -> bytes -> T -> option R.
Variable Tf : R -> bytes.
Variable Tp : H -> bytes -> bytes.
Variable lim : H -> nat.
Variable Obs : R -> B -> Prop.
Variable rf : B -> P.

Local Abbreviation srs := (ESStreamRoute.srs H R B P K).
Local Abbreviation sfw := (ESStreamRoute.sfw H R B P K).
Local Abbreviation sm := (ESStreamRoute.sm H R B P K).
Local Abbreviation sr := (ESStreamRoute.sr H R B P K).
Local Abbreviation rl := (ESStreamResp.r_l H R B P).
Local Abbreviation s_ids := (ESStreamLife.s_ids H R B).
Local Abbreviation s_bc := (ESStreamLife.s_bc H R B).
Local Abbreviation look := (ESStreamRoute.look K).

Definition st_item := (K * P * bool * bool)%type.
Definition st_stream (a : st_item) : K := let '(x, _, _, _) := a in x.
Definition st_early (a : st_item) : bool := let '(_, _, e, _) := a in e.
Definition st_owner (W : srs) (a : st_item) (j : nat) : Prop := look (sm W) j = Some (st_stream a).
(** The position a forwarded response answers: the early one the first
    uncommitted position, a final one a position with a response. *)
Definition st_commit (W : srs) (a : st_item) : Prop :=
  exists b g n j, nth_error (s_ids (rl (sr W)) b g) n = Some j /\ look (sm W) j = Some (st_stream a) /\
    (st_early a = true -> n = length (s_bc (rl (sr W)) b g)) /\ nth_error (s_bc (rl (sr W)) b g) n <> None.

Theorem st_source W : ESStreamRoute.SRInv H R T B P K fin Tf Tp lim Obs rf W ->
  RespSource st_item K (fun a => In a (sfw W)) st_stream (st_owner W) st_early (st_commit W).
Proof.
  intros I. assert (Own : forall a, In a (sfw W) -> exists j, look (sm W) j = Some (st_stream a) /\ forall j', look (sm W) j' = Some (st_stream a) -> j' = j).
  { intros (((x, pp), e), el) Ia. apply In_nth_error in Ia as (k & Ek). cbn.
    destruct e.
    - destruct (ESStreamRoute.early_route H R T B P K fin Tf Tp lim Obs rf W k x pp el I Ek) as (b & g & j & r & _ & _ & _ & _ & _ & _ & _ & _ & Lj & U).
      exists j. auto.
    - destruct (ESStreamRoute.final_route H R T B P K fin Tf Tp lim Obs rf W k x pp el I Ek)
        as (b & g & n & j & r & q & m & a & e & _ & _ & _ & _ & _ & _ & _ & _ & Lj & U). exists j. auto. }
  split.
  - intros a Ia. destruct (Own a Ia) as (j & Lj & U). exists j. split; [exact Lj|]. intros g' Og. exact (U g' Og).
  - intros a b g g' Ia Ib Oa Ob. unfold st_owner in *. split.
    + intros Es. rewrite Es in Oa. destruct (Own b Ib) as (j & _ & U). rewrite (U g Oa), (U g' Ob). reflexivity.
    + intros Eg. subst g'. rewrite Oa in Ob. injection Ob as Ob. exact Ob.
  - intros (((x, pp), e), el) Ia Ne. cbn in Ne. subst e. apply In_nth_error in Ia as (k & Ek).
    destruct (ESStreamRoute.final_route H R T B P K fin Tf Tp lim Obs rf W k x pp el I Ek)
      as (b & g & n & j & r & q & m & a & e & Ej & _ & Eb & _ & _ & _ & _ & _ & Lj & _).
    exists b, g, n, j. split; [exact Ej|]. split; [exact Lj|]. split; [intros C; discriminate C|]. rewrite Eb. discriminate.
  - intros a _ Ea (b & g & n & j & _ & _ & Pn & Nb). apply Nb. rewrite (Pn Ea). apply nth_error_None. lia.
Qed.
End ST.
