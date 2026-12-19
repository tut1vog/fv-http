(** * EA: end-to-end assurance on top of INT

    - EA02 [exact_msgfaithful], [exact_me_ce], [pool_sd_me]: the message
      end is observed independently of the consumption end.  Any message
      end function [me] meeting [SDMsg.MsgFaithful] yields, on every
      execution of the back end, the record [recm me h]; for the exact
      reader of the back end it equals the consumption record [recf h],
      which equals the write ends.  So the configuration
      ([req_cs], [recf h], [recm me h]) is the INT configuration, with
      [me] a separate observation and [me = ce] a theorem.
    - EA03, EA04 [Sufficient]: an observation [pi] suffices for a property
      when two objects with the same observation agree on it.  On SD
      configurations: the offset observation suffices for K1, K3, K5 and
      [SmugglingFree] ([off_sufficient_*]); it does not suffice for K4
      ([off_not_sufficient_k4]), nor for which client a message belongs to
      ([off_not_sufficient_owner]); adding owners suffices for that.  On
      the pool: the back-end record is a function of the state
      ([pool_record_function]), so no history beyond the state is needed;
      [SDMsg.runrec_not_unique] shows that this fails for unstable readers.
    - EA05 [SDSafe], [ReqSafe], [RespSafe], [IntSafe], [int_safe]: one
      predicate for K1, K3, K5, the source of every back-end request and
      the owner of every response, on every connection.
    - EA06-EA08 [Deploy], [CoveredRR], [sim_covered], [impl_secure]: an
      implementation, given as a transition system with a relation to the
      model, whose reachable states are covered by reachable model
      states, has for each reachable state a related reachable model
      state satisfying [IntSafe].  The conclusion is about the model
      state; without a relation that keeps the observation it can be
      vacuous ([ImplEA2.degenerate_impl_secure]).  [ImplEA2.ea2_transfer]
      is the implementation-level form.
    - EA09 [raw_req_safe]: the single-connection implementation model
      [ImplRaw] (the one refined to the C model) is covered by the pool,
      and every one of its reachable states has a request direction that
      satisfies [ReqSafe]. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes Exec Spec SpRun CompSpec CompStream CompRefine CompTrace ReqFwd ReqFwdSp
  InstH1 SpFull Response RSer Server.
From FvHttp Require Import SDExecution SDCorrespondence SDCarrier SDH1 SDMsg SDContract SDSyntax SDControls SDSpec SDCausal.
From FvNgxBridge Require ImplDecide ImplTarget ImplConn ImplScope ImplTiles ImplRaw ImplPool ImplRR ImplSD.
Import ListNotations.
Import FvNgxBridge.ImplPool FvNgxBridge.ImplRR FvNgxBridge.ImplSD.

Module D := FvNgxBridge.ImplDecide.
Module I := FvNgxBridge.ImplConn.
Module S := FvNgxBridge.ImplScope.
Module T := FvNgxBridge.ImplTarget.
Module R := FvNgxBridge.ImplRaw.

(** ** EA02: message ends as a separate observation *)

Section ExactMe.
  Variables (A W Q Q' : Type) (wbytes : W -> list A) (view : W -> Q) (R0 : Q' -> Q -> Prop) (P : W -> Prop).
  Variable mr : mreader Q' A.
  Hypotheses (Hx : faithful_exact A W Q Q' wbytes view R0 P mr) (Hs : accept_stable mr).

  (** An exact reader's consumption end is a faithful message end, closing
      reads included. *)
  Lemma exact_msgfaithful : MsgFaithful A W Q' wbytes P mr (cons_end mr).
  Proof.
    intros w y q r c Pw E. unfold cons_end. rewrite E. destruct Hx as [_ H1].
    destruct (H1 w y q r c Pw E) as [_ ->]. rewrite length_app. lia.
  Qed.

  (** Any faithful message-end observation agrees with the consumption
      record on every execution. *)
  Theorem exact_me_ce me h s t : MsgFaithful A W Q' wbytes P mr me -> Exec A W Q' wbytes P mr h -> h = s :: t ->
    recm A W Q' wbytes me h = recf A W Q' h /\
    forall j, j < length (recf A W Q' h) -> nth j (recf A W Q' h) 0 = cum A W wbytes (s_fwd A W Q' s) (S j).
  Proof.
    intros Hm X E.
    destruct (exec_ends_nms _ _ _ _ wbytes view R0 P mr (exact_tr _ _ _ _ _ _ _ _ mr Hx) Hs me Hm h X s t E)
      as (Lm & Lf & H).
    pose proof (exec_runrec _ _ _ _ _ _ h X s t E) as Hr.
    destruct (exact_runrec _ _ _ _ _ _ _ _ mr Hx Hs s _ Hr) as (_ & Hf).
    split; [|exact Hf].
    apply (nth_ext _ _ 0 0); [congruence|]. intros j Lj. rewrite Lm in Lj.
    rewrite (proj1 (H j Lj)), (Hf j ltac:(lia)). reflexivity.
  Qed.
End ExactMe.

Section PoolMe.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  Abbreviation mr := (spec_full_mr prof).

  (** EA02 on the pool: the back end has an execution; on every execution
      and for every faithful message-end observation [me], the consumption
      record is the INT record [es] and the message record equals it; the
      configuration with [me] observed separately has no K3 violation. *)
  Theorem pool_sd_me p u : PReach early hostv mr p -> Bound p -> Scope p -> u < p_nu p ->
    exists es, RecU hostv part prof p u es /\
      (exists h, Exec byte qwrite request qw_bytes_sp qw_ok mr (betau hostv part (p_up p u) :: h)) /\
      MsgFaithful byte qwrite request qw_bytes_sp qw_ok mr (cons_end mr) /\
      forall me h, MsgFaithful byte qwrite request qw_bytes_sp qw_ok mr me ->
        Exec byte qwrite request qw_bytes_sp qw_ok mr (betau hostv part (p_up p u) :: h) ->
        recf byte qwrite request (betau hostv part (p_up p u) :: h) = es /\
        recm byte qwrite request qw_bytes_sp me (betau hostv part (p_up p u) :: h) = es /\
        ~ MsgViolation (req_cs hostv part p u) (recf byte qwrite request (betau hostv part (p_up p u) :: h))
            (recm byte qwrite request qw_bytes_sp me (betau hostv part (p_up p u) :: h)).
  Proof.
    intros Rp Bd Sc Hu.
    pose proof (spec_full_exact_sp prof) as Ex. pose proof (spec_full_stable prof) as St.
    destruct (pool_sd_k3 early hostv part prof Hc Hp p u Rp Bd Sc Hu) as (es & Hr & Un & _ & _ & K).
    destruct (pu_reach early hostv part mr Hc Hp p Rp Bd Sc u Hu) as [_ R2].
    exists es. split; [exact Hr|]. split; [exact (reach_exec _ _ _ _ _ _ _ R2)|].
    split; [exact (exact_msgfaithful _ _ _ _ _ _ _ _ mr Ex)|].
    intros me h Hm X.
    assert (Ef : recf byte qwrite request (betau hostv part (p_up p u) :: h) = es)
      by (apply Un; exact (exec_runrec _ _ _ _ _ _ _ X _ h eq_refl)).
    destruct (exact_me_ce _ _ _ _ _ _ _ _ mr Ex St me _ _ h Hm X eq_refl) as (Em & _).
    rewrite Em, Ef. split; [reflexivity|]. split; [reflexivity|exact K].
  Qed.
End PoolMe.

(** ** EA05: one safety predicate *)

(** The SD part: K3 (as [SmugglingFree]), K5 and K1. *)
Definition SDSafe (cs ce me : list nat) : Prop :=
  SmugglingFree cs ce me /\ ~ Swallowed cs ce me /\ ~ Desync cs ce.

Section Safe.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).

  (** The request direction of connection [u]: the back end's record is
      [es], the configuration is SD-safe, and message [j] is exactly the
      bytes nginx wrote for the [j]-th log entry on [u], a request some
      client committed from its own bytes, read by the back end as an
      image of that write. *)
  Definition ReqSafe (p : pst) (u : nat) (es : list nat) : Prop :=
    RecU hostv part prof p u es /\ (forall es', RecU hostv part prof p u es' -> es' = es) /\
    SDSafe (req_cs hostv part p u) es es /\
    forall j, j < length es -> exists i q a,
      nth_error (filter (up_is u) (p_log p)) j = Some (i, u, q) /\
      i < p_nc p /\ In q (c_reqs (p_cl p i)) /\ R.FromWire early (cwire (p_cl p i)) q /\
      nth_error (I.u_got (u_be (p_up p u))) j = Some a /\ req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
      firstn (nth j es 0 - prev es j) (skipn (prev es j) (D.bs (u_out (p_up p u)))) =
        qw_bytes_sp (I.fw hostv part (T.fwq q)).

  (** The response direction of [u], when the back end wrote only answers:
      SD-safe, and every response handed out on [u] is the back end's
      answer to the request at the same position, which came from the
      response's own client. *)
  Definition RespSafe (s : rrs) (u : nat) (es : list nat) : Prop :=
    r_bad (r_u s u) = false ->
    SDSafe (rends (r_ans (r_u s u))) (resp_ce s u) (resp_ce s u) /\
    forall e, In e (r_ev s) -> e_u e = u ->
      exists j q a ans,
        nth_error (filter (ev_on u) (r_ev s)) j = Some e /\
        nth_error (filter (up_is u) (p_log (r_p s))) j = Some (e_cl e, u, q) /\
        R.FromWire early (cwire (p_cl (r_p s) (e_cl e))) q /\
        firstn (nth j es 0 - prev es j) (skipn (prev es j) (D.bs (u_out (p_up (r_p s) u)))) =
          qw_bytes_sp (I.fw hostv part (T.fwq q)) /\
        nth_error (I.u_got (u_be (p_up (r_p s) u))) j = Some a /\
        req_sim a (qw_full (I.fw hostv part (T.fwq q))) /\
        prev (resp_ce s u) j = e_s e /\ nth j (resp_ce s u) 0 = e_t e /\
        nth_error (r_ans (r_u s u)) j = Some ans /\
        firstn (e_t e - e_s e) (skipn (e_s e) (r_in (r_u s u))) = concat (map rser ans) /\
        server_ok a ans = true /\ Forall2 rsp_sim ans (e_rs e).

  Definition IntSafe (s : rrs) : Prop :=
    forall u, u < p_nu (r_p s) -> exists es, ReqSafe (r_p s) u es /\ RespSafe s u es.

  Hypothesis Hc : S.HostCfg hostv.
  Hypothesis Hp : forall b, concat (part b) = b.
  Abbreviation mr := (spec_full_mr prof).

  Theorem pool_req_safe p u : PReach early hostv mr p -> Bound p -> Scope p -> u < p_nu p ->
    exists es, ReqSafe p u es.
  Proof.
    intros Rp Bd Sc Hu.
    destruct (pool_sd_k3 early hostv part prof Hc Hp p u Rp Bd Sc Hu) as (es & Hr & Un & _ & _ & K).
    destruct (pool_sd_k5 early hostv part prof p u es Hc Hp Rp Bd Sc Hu Hr) as (K5 & D & _).
    exists es. split; [exact Hr|]. split; [exact Un|]. split; [split; [exact (not_violation_free _ _ _ K)|split; assumption]|].
    intros j Lj.
    destruct (pool_sd_instance early hostv part prof Hc Hp p u es j Rp Bd Sc Hu Hr Lj)
      as (i & q & a & El & Hi & Hq & Fw & Ea & Sa & _ & _ & Sl).
    exists i, q, a. split; [exact El|]. split; [exact Hi|]. split; [exact Hq|]. split; [exact Fw|].
    split; [exact Ea|]. split; [exact Sa|exact Sl].
  Qed.

  Variables (rp : RProfile) (xr : xreader).
  Hypothesis Hx : ReadContractOn early hostv part prof rp xr.

  (** EA05: under the INT premises every connection is [ReqSafe] and
      [RespSafe] with the same record. *)
  Theorem int_safe_rc s : RRReach early hostv part mr xr s -> Bound (r_p s) -> Scope (r_p s) -> IntSafe s.
  Proof.
    intros Rs Bd Sc u Hu.
    pose proof (rr_pool early hostv part mr xr s Rs) as Rp.
    destruct (int_secure_rc early hostv part prof rp xr Hc Hp Hx s u Rs Bd Sc Hu) as (es & Hr & Un & _ & HR).
    destruct (pool_req_safe (r_p s) u Rp Bd Sc Hu) as (es' & Hr' & Un' & Sf & Src).
    assert (E : es' = es) by exact (Un es' Hr'). subst es'.
    exists es. split; [split; [exact Hr'|split; [exact Un'|split; [exact Sf|exact Src]]]|].
    intros Hb. destruct (HR Hb) as (K3 & Own).
    destruct (rr_sd_k5_resp_rc early hostv part prof rp xr s u Hc Hp Hx Rs Bd Sc Hu Hb) as (K5 & D).
    split; [split; [exact (not_violation_free _ _ _ K3)|split; assumption]|exact Own].
  Qed.
End Safe.

(** SR3: [Safe] under [BoundaryContentOn ResponseDomain] (the SR2 statement). *)
Definition int_safe_bc early hostv part prof Hc Hp rp xr (Hx : BoundaryContentOn ResponseDomain xr rp) :=
  int_safe_rc early hostv part prof Hc Hp rp xr (bc_rc early hostv part prof rp xr Hx).

(** SR2: [Safe] under the full contract. *)
Definition int_safe early hostv part prof Hc Hp rp xr (Hx : ExchangeRefinesOn ResponseDomain xr rp) :=
  int_safe_bc early hostv part prof Hc Hp rp xr (refines_bc _ _ _ Hx).


(** ** EA03, EA04: observation sufficiency *)

(** [pi] suffices for [Pr] when objects with the same observation agree on
    [Pr].  (SD's [SDPoint.Determined] is the same notion on well-formed
    configurations only.) *)
Definition Sufficient {X O : Type} (pi : X -> O) (Pr : X -> Prop) : Prop :=
  forall x y, pi x = pi y -> (Pr x <-> Pr y).

Lemma sufficient_factor {X O : Type} (pi : X -> O) (Pr : X -> Prop) (f : O -> Prop) :
  (forall x, Pr x <-> f (pi x)) -> Sufficient pi Pr.
Proof. intros H x y E. rewrite (H x), (H y), E. reflexivity. Qed.

(** An SD configuration with the owner of each request attached. *)
Record ACfg := AC { a_cs : list nat; a_hs : list nat; a_ce : list nat; a_me : list nat; a_gs : list nat; a_own : list nat }.

(** What the INT projection observes: offsets of request ends, consumption
    ends and message ends. *)
Definition off (x : ACfg) : list nat * list nat * list nat := (a_cs x, a_ce x, a_me x).
Definition off_own (x : ACfg) : (list nat * list nat * list nat) * list nat := (off x, a_own x).

Definition K3x (x : ACfg) : Prop := MsgViolation (a_cs x) (a_ce x) (a_me x).
Definition K5x (x : ACfg) : Prop := Swallowed (a_cs x) (a_ce x) (a_me x).
Definition K1x (x : ACfg) : Prop := Desync (a_cs x) (a_ce x).
Definition Freex (x : ACfg) : Prop := SmugglingFree (a_cs x) (a_ce x) (a_me x).
Definition K4x (x : ACfg) : Prop := RefViolation (a_cs x) (a_hs x) (a_ce x) (a_me x) (a_gs x).
(** Message [j] has an owner, and it is client [c].  (Out of range, no
    message is owned by anyone: [nth_error], not [nth] with a default.) *)
Definition OwnedBy (j c : nat) (x : ACfg) : Prop := nth_error (a_own x) j = Some c.

Theorem off_sufficient_k3 : Sufficient off K3x.
Proof. apply (sufficient_factor _ _ (fun o => MsgViolation (fst (fst o)) (snd (fst o)) (snd o))). reflexivity. Qed.
Theorem off_sufficient_k5 : Sufficient off K5x.
Proof. apply (sufficient_factor _ _ (fun o => Swallowed (fst (fst o)) (snd (fst o)) (snd o))). reflexivity. Qed.
Theorem off_sufficient_k1 : Sufficient off K1x.
Proof. apply (sufficient_factor _ _ (fun o => Desync (fst (fst o)) (snd (fst o)))). reflexivity. Qed.
Theorem off_sufficient_free : Sufficient off Freex.
Proof. apply (sufficient_factor _ _ (fun o => SmugglingFree (fst (fst o)) (snd (fst o)) (snd o))). reflexivity. Qed.

(** The offsets do not decide K4: the same offsets with a different
    downstream head end. *)
Theorem off_not_sufficient_k4 : ~ Sufficient off K4x.
Proof.
  intros H.
  assert (E : off (AC [10] [5] [10] [10] [5] []) = off (AC [10] [5] [10] [10] [6] [])) by reflexivity.
  destruct (H _ _ E) as [_ H2]. 
  assert (V : K4x (AC [10] [5] [10] [10] [6] [])).
  { exists 0. split; [cbn; lia|]. intros (i & Li & _ & G & _). cbn in Li. assert (i = 0) by lia. subst i. cbn in G. lia. }
  destruct (H2 V) as (j & Lj & N). cbn in Lj. assert (j = 0) by lia. subst j.
  apply N. exists 0. cbn. unfold ms. cbn. lia.
Qed.

(** The offsets do not decide whose request a message is. *)
Theorem off_not_sufficient_owner : ~ Sufficient off (OwnedBy 0 0).
Proof.
  intros H. assert (E : off (AC [10] [5] [10] [10] [5] [0]) = off (AC [10] [5] [10] [10] [5] [1])) by reflexivity.
  destruct (H _ _ E) as [H1 _]. unfold OwnedBy in H1. cbn in H1. discriminate (H1 eq_refl).
Qed.

(** EA2-01: out of range nothing is owned, not even by client 0. *)
Theorem owned_by_out_of_range j c x : length (a_own x) <= j -> ~ OwnedBy j c x.
Proof. intros L H. unfold OwnedBy in H. rewrite (proj2 (nth_error_None _ _) L) in H. discriminate. Qed.

Theorem off_own_sufficient_owner j c : Sufficient off_own (OwnedBy j c).
Proof. apply (sufficient_factor _ _ (fun o => nth_error (snd o) j = Some c)). reflexivity. Qed.

(** EA04 on the pool: the back end's record, hence the whole request
    projection, is a function of the state; no history is needed beyond
    it (for an unstable reader it would be, [SDMsg.runrec_not_unique]). *)
Theorem pool_record_function hostv part prof p u es1 es2 :
  RecU hostv part prof p u es1 -> RecU hostv part prof p u es2 -> es1 = es2.
Proof.
  intros H1 H2.
  symmetry. exact (exact_record_unique _ _ _ _ _ _ _ _ _ (spec_full_exact_sp prof) (spec_full_stable prof) _ es1 es2 H1 H2).
Qed.

(** ** EA06-EA08: implementations covered by the model *)

(** EA08: the deployment assumptions the theorems use, in one place.  The
    back end's request reader is [spec_full_mr prof] by the type of the
    model; that the back end only writes answers ([r_bad = false]) is a
    per-connection premise inside [RespSafe]. *)
Record Deploy (hostv : bytes) (part : bytes -> list bytes) (rp : RProfile) (xr : xreader) : Prop := {
  d_host : S.HostCfg hostv;
  d_part : forall b, concat (part b) = b;
  d_reader : ExchangeRefinesOn ResponseDomain xr rp }.

(** RC04, RC09: a reader that meets the universal contract gives a
    deployment; [d_reader] itself asks only for [ResponseDomain]. *)
Lemma deploy_universal hostv part rp xr :
  S.HostCfg hostv -> (forall b, concat (part b) = b) -> ExchangeRefines xr rp -> Deploy hostv part rp xr.
Proof. intros Hc Hp Hx. exact (Build_Deploy _ _ _ _ Hc Hp (refines_on _ _ _ Hx)). Qed.

(** The environment of one state: every client connection is shorter than
    10^64 bytes, and every request nginx committed is in [RawScope]. *)
Definition Env (s : rrs) : Prop := Bound (r_p s) /\ Scope (r_p s).

Lemma rrstar_reach early hostv part mr2 xr s s' :
  RRReach early hostv part mr2 xr s -> RRStar early hostv part mr2 xr s s' -> RRReach early hostv part mr2 xr s'.
Proof. intros R S'. induction S' as [s|s s1 s2 St _ IH]; [exact R|]. apply IH. exact (RR1 _ _ _ _ _ _ _ R St). Qed.

Section Covered.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (prof : Profile).
  Variables (rp : RProfile) (xr : xreader).
  Abbreviation mr := (spec_full_mr prof).

  (** EA06: an implementation is any state type with a set of reachable
      states and a relation to model states.  It is covered when every
      reachable implementation state is related to a reachable model
      state. *)
  Variables (Sig : Type) (IReach : Sig -> Prop) (Rel : Sig -> rrs -> Prop).

  Definition CoveredRR : Prop := forall x, IReach x -> exists s, RRReach early hostv part mr xr s /\ Rel x s.

  (** EA07: every reachable state of a covered implementation is related
      to a reachable model state satisfying [IntSafe], under the
      deployment assumptions and the environment of the related model
      state.  [IntSafe] is of the model state, not of [x]. *)
  Theorem impl_secure x : Deploy hostv part rp xr -> CoveredRR -> IReach x -> (forall s, Rel x s -> Env s) ->
    exists s, Rel x s /\ RRReach early hostv part mr xr s /\ IntSafe early hostv part prof s.
  Proof.
    intros [Hc Hp Hx] Cv Hr He. destruct (Cv x Hr) as (s & Rs & Rx). destruct (He s Rx) as [Bd Sc].
    exists s. split; [exact Rx|]. split; [exact Rs|]. exact (int_safe early hostv part prof Hc Hp rp xr Hx s Rs Bd Sc).
  Qed.
End Covered.

(** EA06: the usual way to establish coverage, a forward simulation in
    which one implementation step is matched by zero or more model steps. *)
Section Sim.
  Variables (early : bytes -> bytes -> bool) (hostv : bytes) (part : bytes -> list bytes) (mr2 : mreader request byte).
  Variable xr : xreader.
  Variables (Sig : Type) (init : Sig) (step : Sig -> Sig -> Prop) (Rel : Sig -> rrs -> Prop).

  Inductive TReach : Sig -> Prop :=
  | T0 : TReach init
  | T1 x x' : TReach x -> step x x' -> TReach x'.

  Definition FSim : Prop :=
    Rel init rinit /\
    forall x x' s, TReach x -> RRReach early hostv part mr2 xr s -> Rel x s -> step x x' ->
      exists s', RRStar early hostv part mr2 xr s s' /\ Rel x' s'.

  Theorem sim_covered : FSim -> forall x, TReach x -> exists s, RRReach early hostv part mr2 xr s /\ Rel x s.
  Proof.
    intros [H0 H1]. induction 1 as [|x x' Tx IH St].
    - exists rinit. split; [apply RR0|exact H0].
    - destruct IH as (s & Rs & Rx). destruct (H1 x x' s Tx Rs Rx St) as (s' & S' & Rx').
      exists s'. split; [exact (rrstar_reach _ _ _ _ _ _ _ Rs S')|exact Rx'].
  Qed.
End Sim.

Theorem self_fsim early hostv part mr2 xr :
  FSim early hostv part mr2 xr rrs rinit (RRStep early hostv part mr2 xr) eq.
Proof.
  split; [reflexivity|]. intros x x' s _ _ <- St. exists x'. split; [|reflexivity].
  exact (RS1 _ _ _ _ _ _ _ _ St (RS0 _ _ _ _ _ _)).
Qed.

(** ** EA09: the single-connection implementation model *)

(** Every reachable state of [ImplRaw] -- the connection model whose
    request handling is refined to the C model ([impl_raw_secure]) -- is
    embedded in a reachable pool state ([raw_embeds]), and within the
    scope of [impl_raw_secure] its request direction is [ReqSafe]. *)
Theorem raw_req_safe early hostv part prof c :
  S.HostCfg hostv -> (forall b, concat (part b) = b) ->
  R.RReach early hostv (spec_full_mr prof) c ->
  (Z.of_nat (length (R.r_wire (R.rkk c))) < 10 ^ 64)%Z ->
  (forall r, In r (I.n_reqs (R.rn c)) -> R.RawScope r = true) ->
  exists p es, PReach early hostv (spec_full_mr prof) p /\ Emb c p /\ ReqSafe early hostv part prof p 0 es.
Proof.
  intros Hc Hp Rc Hb Hs.
  destruct (raw_embeds early hostv (spec_full_mr prof) c Rc) as (p & Rp & Em).
  pose proof Em as (Nc & Nu & E1 & _).
  assert (Bd : Bound p).
  { intros i Hi. rewrite Nc in Hi. assert (i = 0) by lia. subst i. unfold cwire. rewrite E1. exact Hb. }
  assert (Sc : Scope p).
  { intros i q Hi Hq. rewrite Nc in Hi. assert (i = 0) by lia. subst i. rewrite E1 in Hq. exact (Hs q Hq). }
  destruct (pool_req_safe early hostv part prof Hc Hp p 0 Rp Bd Sc ltac:(lia)) as (es & H).
  exists p, es. split; [exact Rp|]. split; [exact Em|exact H].
Qed.
