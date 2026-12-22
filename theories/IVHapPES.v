(** * IV-I (IV03, IV05 to IV08): HAProxy's reader model in the PES slots,
    and the acceptance condition of the PC chain discharged

    [PESChain.pes140_impl] turns PC conformance to the chain
    [PCChain.JStepL ... mr2] into the PES guarantees [GuarE], [CausalE]
    on hop 2.  It has two readers: [mr2], the back end of the chain, and
    [B], the reference reader of the two-sided execution [JSys Wc B].
    Its premises on [mr2] are [faithful_tr], [accept_stable] and
    [ViewAgree]; on [B] they are [RAcc] and [SysC]; and each forwarded
    request must meet the acceptance condition [KA].  This file settles
    each of them for HAProxy's model [HapFull.hap_full_mr] (PES-O50-4,
    model part):

    - IV05 [view_hap]: [HapFull.R_hap] satisfies [ViewAgree].
    - IV06 [BackReader], [hap_reader], [rfc_reader]: the three premises on
      [mr2] as one record, for HAProxy and for the RFC back end.
    - IV07 [fwd_no_conn], [ka_fwd]: [PESChainInst.KA_s] holds for *every*
      forward nginx's profile writes ([ok_of]): nginx drops Connection,
      so the strict reader keeps the connection open.  PES-F13 left the
      keep-open flag as the unproved part.  [pesh_ok]: every request
      forwarded on a chain trace is [ok_of].  Hence the [KA] premise of
      [pes140_impl] is a theorem at [KA_s].
    - IV07 [racc_hap], [hap_no_contract], [sysc_hap_false]: taking
      HAProxy's own parser as [B] is not possible: [RAcc] holds on its own
      acceptance condition [KA_h], but [SysC] is *false* for every
      writer, language and bound, because HAProxy accepts a request line
      no profile accepts ([HapReq.hap_dev_target]).  The reference reader
      therefore stays [PESChainInst.B_s]; [GuarE] and [CausalE] do not
      mention [B].  [ka_h_not_all]: [KA_h] is not implied by [ok_of]:
      HAProxy refuses some forwards.  A refusal commits nothing, so it
      does not contradict the guarantees.
    - IV08 [chain_pes], [chain_trace_pes], [chain_impl_pes]: the chain
      theorems for any [BackReader], with no [KA], [RAcc] or [SysC]
      premise.

    What stays outside: that a C program behaves as the model, and any
    statement that a back end does commit what was forwarded (the
    guarantees are safety only).  Model only.  No axiom. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Main SpRun CloseExec CompStream CompRefine CompTrace ReqFwd Pair ReqFwdSp InstH1 SpFull Middle RelayClose ChainTrace
  INVCore INVEvent PCCore PCChain HapReq HapFull HapTrace.
From FvHttp Require Import Coverage H1Infer ParserSpace ImplContract.
From FvHttp Require Import PESH1 PESWriter P3Core P3Embed P3Compose P3System P3Joint PESState PESJoint PESObs P3Ord P3PC P3Async P3ADec PESSys PESCorr PESChain PESChainInst.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

(** ** IV05 *)
Theorem view_hap : ViewAgree R_hap.
Proof. intros r w (Hm & Ht & _ & Hb & _). unfold vw. rewrite Hm, Ht, Hb. reflexivity. Qed.

(** ** IV06: what the chain asks of its back-end reader *)
Record BackReader (mr : mreader request byte) (Rb : request -> request -> Prop) : Prop := {
  br_faithful : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr;
  br_stable : accept_stable mr;
  br_view : ViewAgree Rb
}.

Theorem hap_reader : BackReader hap_full_mr R_hap.
Proof. exact (Build_BackReader _ _ hap_full_tr_sp hap_full_stable view_hap). Qed.

Theorem rfc_reader q : BackReader (spec_full_mr q) req_sim.
Proof. exact (Build_BackReader _ _ (spec_full_tr_sp q) (spec_full_stable q) view_rfc). Qed.

(** ** IV07: the acceptance condition *)
Lemma fwd_no_conn hostv buffering part q : field_values s_connection (qw_fs (fwdf hostv buffering part q)) = [].
Proof.
  unfold fwdf, fwd_of, ngx_fwd.
  destruct (chunked_of (req_fields q) && negb buffering); cbn [qw_fs];
    rewrite !fv_cons_other by reflexivity; rewrite drop_names_values; reflexivity.
Qed.

Theorem ka_fwd hostv buffering part q : (forall b, concat (part b) = b) -> ok_of hostv q = true ->
  KA_s (fwdf hostv buffering part q).
Proof.
  intros Hp Ok. pose proof (fwd_of_ok hostv buffering part q Hp Ok) as W.
  pose proof (fwd_no_conn hostv buffering part q) as Nc.
  unfold KA_s. rewrite qw_bytes_sp_w. fold (fwdf hostv buffering part q) in W.
  destruct (fwdf hostv buffering part q) as [hx m t fs fr body]. destruct W as (Hx & Hok & Hfr).
  unfold qw_bytes_sp. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body] in *.
  destruct (spec_complete_close _ _ _ _ _ (qser_sp_roundtrip hx m t fs fr body [] Hx Hok Hfr)) as (r & c & E & _ & Hc).
  rewrite app_nil_r in E. exists r. rewrite E. destruct c; [|reflexivity].
  specialize (Hc eq_refl). unfold persistent, conn_options in Hc. rewrite Nc in Hc. discriminate Hc.
Qed.

(** ** IV07: HAProxy's own parser as the reference reader *)
Definition hap_pr : Coverage.parser := fun x =>
  match hap_req x with
  | RAccept m u v fs b tr r c => OAccept (mkRequest m u (version_of v) fs b tr) r c
  | RErr => OReject 400
  | RMore => ONeedMore
  end.

Definition B_hap : HP3 := of_parser hap_pr.

(** HAProxy takes the whole forward and keeps the connection open. *)
Definition KA_h (w : qwrite) : Prop := exists rq, hap_pr (qw_bytes (sp_w w)) = OAccept rq [] false.

Theorem ka_h_model w : KA_h w <-> exists r, hap_full_mr (qw_bytes_sp w) = MAcc r [] false.
Proof.
  unfold KA_h, hap_pr, hap_full_mr. rewrite <- qw_bytes_sp_w.
  destruct (hap_req (qw_bytes (sp_w w))) as [m u v fs b tr r c| |]; split; intros (x & E); try discriminate E;
    injection E as <- -> ->; eexists; reflexivity.
Qed.

Theorem racc_hap hostv buffering part :
  RAcc B_hap (P2c hostv buffering part KA_h) (mu hostv buffering part) (fun _ _ => True).
Proof.
  split.
  - intros t2 _. exists tt. split; exact Logic.I.
  - intros t2 r m o t2' _ _ (_ & rq & E). exists rq, tt. split; [exact E|exact Logic.I].
Qed.

Theorem hap_no_contract b : ~ PContract hap_pr b.
Proof.
  intros (_ & C). destruct hap_dev_target as (A & N).
  assert (F : facc b w_target = true).
  { apply (contract_accept_cov hap_pr b C w_target). unfold hap_pr. revert A.
    destruct (hap_req w_target); intros A; [reflexivity|destruct A|destruct A]. }
  revert F. unfold facc. destruct (spec b w_target) as [r rest c| |] eqn:E; [|discriminate|discriminate].
  intros _. apply (N b). exists r, rest, c. exact (spec_accept _ _ _ _ _ E).
Qed.

Theorem sysc_hap_false {X} (W : @SP X qwrite) Lw prof b : ~ SysC W B_hap Lw prof b.
Proof.
  intros (_ & C & _). destruct (scontract_live _ _ _ C tt (RInit _ _ _ _ tt Logic.I)) as ((M & (Wf & ch & Ra & Bd) & G) & _).
  assert (E : forall x, M x = hap_pr x) by (intros x; exact (G x (hap_pr x) tt eq_refl)).
  apply (hap_no_contract (prof tt)). destruct Wf as (Su & Pr & [Sa Sr]). split; [split; [|split; [|split]]|].
  - intros x r rest c Ex. rewrite <- E in Ex. exact (Su _ _ _ _ Ex).
  - intros x r rest c Ex. rewrite <- E in Ex. exact (Pr _ _ _ _ Ex).
  - intros x y r rest c Ex. rewrite <- E in Ex. rewrite <- E. exact (Sa _ _ _ _ _ Ex).
  - intros x y n Ex. rewrite <- E in Ex. rewrite <- E. exact (Sr _ _ _ Ex).
  - exists ch. split; [|exact Bd]. intros x r rest c Dx Ex. rewrite <- E in Ex. exact (Ra x r rest c Dx Ex).
Qed.

(** An absolute-form target whose authority is not the configured Host:
    a well-formed forward, read by the strict reader, refused by HAProxy. *)
Definition q_abs : request :=
  mkRequest (s2b "GET") (s2b "http://b/") (1, 1) [(s2b "Host", s2b "b")] [] [].

Theorem ka_h_not_all : exists hostv q, hostv <> [] /\ ok_of hostv q = true /\
  KA_s (fwdf hostv true (fun b => [b]) q) /\ ~ KA_h (fwdf hostv true (fun b => [b]) q).
Proof.
  exists (s2b "a"), q_abs. split; [discriminate|]. assert (Ok : ok_of (s2b "a") q_abs = true) by (vm_compute; reflexivity).
  split; [exact Ok|]. split; [exact (ka_fwd _ true (fun b => [b]) _ (fun b => app_nil_r b) Ok)|].
  intros (rq & E). vm_compute in E. discriminate E.
Qed.

(** ** IV08: the chain with any such back-end reader *)
Section Chain.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Hypothesis Hp : forall b, concat (part b) = b.
  Variables (mr2 : mreader request byte) (Rb : request -> request -> Prop).
  Hypothesis Br : BackReader mr2 Rb.

  Local Abbreviation CS := (CSys lim early hostv buffering part mr2).
  Local Abbreviation WcM := (Wc hostv buffering part).
  Local Abbreviation JStepLM := (PCChain.JStepL lim early hostv buffering part mr2).

  Lemma crun_ok S xs ys S' : SRunTo CS S xs ys S' -> Forall (fun q => ok_of hostv q = true) (flat xs).
  Proof.
    induction 1 as [S|S x y S1 xs ys S2 St _ IH]; [constructor|].
    destruct (cstep_fwd _ _ _ _ _ _ _ _ _ _ St) as (_ & Ok). destruct x as [q|]; [|exact IH].
    constructor; [exact (Ok q eq_refl)|exact IH].
  Qed.

  Lemma crun_dka xs ys S : SRunTo CS ChainTrace.jinit xs ys S -> DKA KA_s S.
  Proof.
    intros T. destruct (crun_counts _ _ _ _ _ _ _ _ _ _ T) as (Ef & _). unfold DKA. rewrite Ef. cbn. apply Forall_map.
    refine (Forall_impl _ _ (crun_ok _ _ _ _ T)). intros q Ok. exact (ka_fwd hostv buffering part q Hp Ok).
  Qed.

  (** The chain's ordered observations, on all its runs. *)
  Theorem chain_pes : OObsLeOn CS (JSys WcM B_s) (fun _ => True) /\
    forall h, OObsOn CS (fun _ => True) h -> GuarE WcM h /\ CausalE h.
  Proof.
    destruct Br as [F St V].
    destruct (pes138 lim early hostv buffering part mr2 KA_s Rb F St V B_s (fun _ _ => True) qw_ok_sp (fun _ => strict) strict
                (racc_rfc _ _ _) (sysc_rfc _ _ _ Hp)) as (Le & Sf).
    assert (D : forall h, OObsOn CS (fun _ => True) h -> OObsOn CS (DKA KA_s) h).
    { intros h (s & xs & ys & s' & Is & T & _ & E). exists s, xs, ys, s'. split; [exact Is|]. split; [exact T|].
      split; [|exact E]. cbn in Is. unfold PCChain.JInit in Is. subst s. exact (crun_dka _ _ _ T). }
    split; [intros h O; exact (Le h (D h O))|intros h O; exact (Sf h (D h O))].
  Qed.

  Lemma trace_oobs t : FinTrace ChainTrace.jst PCChain.obs PCChain.obs PCChain.JInit JStepLM (@Some PCChain.obs) t ->
    OObsOn CS (fun _ => True) (pesh t).
  Proof.
    intros (hh & S & H & Et). rewrite proj_some in Et. subst t.
    destruct (hreach_crun _ _ _ _ _ _ hh S H) as (xs & ys & T & Eo & _).
    exists ChainTrace.jinit, xs, ys, S. split; [reflexivity|]. split; [exact T|]. split; [exact Logic.I|exact Eo].
  Qed.

  (** Every request forwarded on a chain trace is one nginx's profile can
      forward, so it meets [KA_s]. *)
  Theorem pesh_ok t : FinTrace ChainTrace.jst PCChain.obs PCChain.obs PCChain.JInit JStepLM (@Some PCChain.obs) t ->
    Forall (fun q => ok_of hostv q = true /\ KA_s (fwdf hostv buffering part q)) (ins (pesh t)).
  Proof.
    intros H. destruct (trace_oobs t H) as (s & xs & ys & s' & _ & T & _ & <-).
    rewrite (ins_oev xs ys (runto_len _ _ _ _ _ T)). refine (Forall_impl _ _ (crun_ok _ _ _ _ T)).
    intros q Ok. split; [exact Ok|exact (ka_fwd hostv buffering part q Hp Ok)].
  Qed.

  Theorem chain_trace_pes t : FinTrace ChainTrace.jst PCChain.obs PCChain.obs PCChain.JInit JStepLM (@Some PCChain.obs) t ->
    OObs (JSys WcM B_s) (pesh t) /\ GuarE WcM (pesh t) /\ CausalE (pesh t).
  Proof.
    intros H. pose proof (trace_oobs t H) as O. split; [exact (proj1 chain_pes _ O)|exact (proj2 chain_pes _ O)].
  Qed.

  (** [pes140_impl] with its [KA], [RAcc] and [SysC] premises discharged. *)
  Theorem chain_impl_pes {SI EI : Type} (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option PCChain.obs)
      (Dom : list (tr SI EI) -> SI -> Prop) :
    PCCore.ConformsOn SI EI ChainTrace.jst PCChain.obs PCChain.obs InitI StepI lab PCChain.JInit JStepLM (@Some PCChain.obs) Dom ->
    forall hh c, HReach SI EI InitI StepI hh c -> Dom hh c ->
      let h := pesh (INVEvent.proj PCChain.obs lab (evs hh)) in
      OObs (JSys WcM B_s) h /\ GuarE WcM h /\ CausalE h.
  Proof. intros Co hh c H Dc. exact (chain_trace_pes _ (Co hh c H Dc)). Qed.
End Chain.
