(** * PC32, PC36, PC39: the evidence an HAProxy implementation needs

    [hap_impl_profile]: an implementation with [PCEvid.Evidence] against
    the connection model [PCHap.HBStep hfull], in an environment that
    keeps the model state in [DomH], conforms to the back-end profile
    [BStep hap_full_mr].  Nothing here is about HAProxy's C: the
    obligations of [Evidence] are what remains to be shown for it (see
    [docs/pc-evidence.tsv]).

    - PC32 [relh_gave], [relh_net]: the abstraction [RelH] does not read
      [h_gave], and keeps holding when [h_net] moves within its two bounds; a projection
      to [hst] must still produce both, because [HBStep] reads them.
    - PC36 [HBStepG]: [HBStep] with [hap_req] replaced by a relation
      [g]; [hbstepg_graph]: with [graph hap_req] it is [HBStep];
      [hap_contract_profile]: every [g] that only returns [hap_req]'s
      value conforms (partial correctness of the request parser is
      enough, PC08).
    - [hfull] stays a parameter.  [DomH]'s [h_gave = false] is read on
      the model state the implementation projects to; that the deployed
      configuration ([tune.bufsize]) keeps it is not proved (PC-F03).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec CompStream CompTrace ReqFwd Pair ReqFwdSp ChainTrace
  INVCore INVEvent PCCore PCChain PCComp HapReq HapFull PCHap PCEvid.
Import ListNotations.

Section EvHap.
  Variable hfull : bytes -> bool.

  (** ** PC32 *)
  Lemma relh_gave x s b :
    RelH (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) b) s <-> RelH x s.
  Proof. destruct x. reflexivity. Qed.

  Lemma relh_net x s n : h_rcvd x <= n -> n <= length (hwire x) ->
    RelH x s -> RelH (HS (h_ws x) n (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x)) s.
  Proof.
    intros L1 L2. destruct x as [ws nt rc bf rq cl gv]. unfold RelH, hwire in *. cbn in *.
    intros (F & T & C & Dv & G & Bc & P & Bu & _ & _). repeat split; assumption.
  Qed.

  (** ** PC39 *)
  Section Impl.
    Variables (SI EI : Type) (InitI : SI -> Prop) (StepI : SI -> EI -> SI -> Prop) (lab : EI -> option (option bev)).
    Variables (pi : SI -> hst) (Inv Env : SI -> Prop).

    Theorem hap_impl_conn :
      Evidence SI EI hst (option bev) InitI StepI lab HInitP (HBStep hfull) pi Inv Env ->
      ConformsOn SI EI hst (option bev) (option bev) InitI StepI lab HInitP (HBStep hfull) (@Some (option bev))
        (fun _ i => Env i).
    Proof. apply evidence_sufficient. Qed.

    Theorem hap_impl_profile :
      Evidence SI EI hst (option bev) InitI StepI lab HInitP (HBStep hfull) pi Inv Env ->
      (forall i, Env i -> DomH (pi i)) ->
      ConformsOn SI EI st bev bev InitI StepI (obind EI (option bev) bev lab (fun l => l))
        SInit (BStep hap_full_mr) (@Some bev) (fun _ i => Env i).
    Proof.
      intros Ev Hd. exact (evidence_to_profile SI EI hst (option bev) InitI StepI lab HInitP (HBStep hfull) pi Inv Env
        st bev bev SInit (BStep hap_full_mr) (fun l => l) (@Some bev) DomH Ev Hd (hap_backend_conforms hfull)).
    Qed.
  End Impl.

  (** ** PC36 *)
  Inductive HBStepG (g : bytes -> rres -> Prop) : hst -> option bev -> hst -> Prop :=
  | GRecv x w :
      HBStepG g x (Some (BRecv w)) (HS (h_ws x ++ [w]) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x))
  | GKernel x d : h_net x <= d -> d <= length (hwire x) ->
      HBStepG g x None (HS (h_ws x) d (h_rcvd x) (h_buf x) (h_reqs x) (h_closed x) (h_gave x))
  | GRcv x d : h_closed x = false -> h_rcvd x <= d -> d <= h_net x ->
      HBStepG g x (Some (BDlv d))
        (HS (h_ws x) (h_net x) d (h_buf x ++ firstn (d - h_rcvd x) (skipn (h_rcvd x) (hwire x))) (h_reqs x) (h_closed x) (h_gave x))
  | GAcc x m u v fs b tr r c : h_closed x = false -> g (h_buf x) (RAccept m u v fs b tr r c) ->
      HBStepG g x (Some (BRead (h_reqs x ++ [hreq_of m u v fs b tr]) c))
        (HS (h_ws x) (h_net x) (h_rcvd x) (skipn (length (h_buf x) - length r) (h_buf x))
            (h_reqs x ++ [hreq_of m u v fs b tr]) c (h_gave x))
  | GRej x : h_closed x = false -> g (h_buf x) RErr ->
      HBStepG g x (Some (BRead (h_reqs x) true)) (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x))
  | GGive x : h_closed x = false -> g (h_buf x) RMore -> hfull (h_buf x) = true ->
      HBStepG g x (Some (BRead (h_reqs x) true)) (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true true)
  | GClose x :
      HBStepG g x (Some BClose) (HS (h_ws x) (h_net x) (h_rcvd x) (h_buf x) (h_reqs x) true (h_gave x)).

  Lemma hbstepg_mono (g g' : bytes -> rres -> Prop) : (forall x y, g x y -> g' x y) ->
    forall s e s', HBStepG g s e s' -> HBStepG g' s e s'.
  Proof. intros W s e s' St. destruct St; econstructor; eauto. Qed.

  Theorem hbstepg_graph x l x' : HBStepG (graph bytes rres hap_req) x l x' <-> HBStep hfull x l x'.
  Proof.
    split; intros St; destruct St; unfold graph in *; econstructor; eauto.
  Qed.

  Lemma hap_id_evidence :
    Evidence hst (option bev) hst (option bev) HInitP (HBStepG (graph bytes rres hap_req)) (@Some (option bev))
      HInitP (HBStep hfull) (fun x => x) (fun _ => True) DomH.
  Proof.
    split.
    - intros x Ix. split; [exact Ix|exact I].
    - intros i e i' _ _ _ L. discriminate L.
    - intros i e i' v _ St _ L. injection L as <-. split; [apply hbstepg_graph; exact St|exact I].
    - intros i e i' St. apply (domh_back hfull i e i'). apply hbstepg_graph. exact St.
  Qed.

  Theorem hap_contract_profile (g : bytes -> rres -> Prop) : (forall x y, g x y -> y = hap_req x) ->
    ConformsOn hst (option bev) st bev bev HInitP (HBStepG g) (obind (option bev) (option bev) bev (@Some (option bev)) (fun l => l))
      SInit (BStep hap_full_mr) (@Some bev) (fun _ x => DomH x).
  Proof.
    intros Hg. apply (hap_impl_profile hst (option bev) HInitP (HBStepG g) (@Some (option bev)) (fun x => x) (fun _ => True) DomH).
    - exact (evidence_contract hst (option bev) hst (option bev) bytes rres HInitP HBStepG (@Some (option bev))
        HInitP (HBStep hfull) (fun x => x) (fun _ => True) DomH hbstepg_mono g hap_req Hg hap_id_evidence).
    - intros i Di. exact Di.
  Qed.
End EvHap.
