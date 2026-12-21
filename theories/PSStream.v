(** * PS-III-D2 (PS91–PS99): weakest preconditions on message streams

    Protocol Security branch, phase PS-III-D2 ([docs/ps-v10.md]).
    PS-III-D1 ([PSWlp]) gave the weakest precondition of a relation.  A
    hop of [PSCompose] is a function on streams, [list M -> list N], and
    delivers a prefix.  Here the precondition is stated on streams
    directly ([StreamPre]), without decidable equality of messages: the
    quantifiers are those of [PSCompose.PolicyPres].  The question that
    is new on streams is whether the weakest stream condition can be
    checked message by message ([Decomp]).

    - PS91 [StreamPre], [policypres_iff_streampre].
    - PS92 [spre], [spre_greatest], [spre_unique]: the weakest stream
      condition; [policypres_iff_forall_spre].
    - PS93 [integ_streampre]: [Integ] and the relational [WLP] give a
      per-message sufficient condition.
    - PS94/PS95 [Decomp], [decomp_iff] (nil and append), [DecompOn],
      [decomp_on_iff] (on a [Forall W] domain), witnesses
      [decomp_needs_nil], [decomp_needs_app].
    - PS96 [streampre_map], [policypres_map_iff], [complete_iff]: complete
      delivery of a per-message function.
    - PS97 [integ_graph_prefix], [streampre_prefix_iff]: prefix delivery;
      [prefix_not_decomp], [prefix_not_necessary]: what is lost.
    - PS98 [host_stream_pre], [host_stream_complete]: the Host chains of
      [PSH1Defense].
    - PS99 [FieldExpr], [field_expr_decomp], [method_not_field_expr]: the
      three expression classes. *)

From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec FwdSer ReqFwd Pair.
From FvHttp Require PSCompose PSH1Field PSH1Defense PSWlp ILCore IPCompose TwoHop NgxReq.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.

Import PSH1Field PSH1Defense PSWlp.

(** ** PS91: stream preconditions *)

Section Stream.
Context {M N : Type}.
Implicit Types (W P : M -> Prop) (Q : N -> Prop) (xs ys : list M).

(** Every message the hop delivers on [xs] satisfies [Q]. *)
Definition StreamPre (h : PSCompose.hop M N) Q xs : Prop := Forall Q (h xs).

Theorem policypres_iff_streampre W P Q h :
  PSCompose.PolicyPres W P Q h <-> (forall xs, Forall W xs -> Forall P xs -> StreamPre h Q xs).
Proof. reflexivity. Qed.

(** ** PS92: the weakest stream condition *)

Definition spre W (h : PSCompose.hop M N) Q xs : Prop := Forall W xs -> StreamPre h Q xs.

Definition SSuff W (h : PSCompose.hop M N) Q (S : list M -> Prop) : Prop := forall xs, Forall W xs -> S xs -> StreamPre h Q xs.

Theorem spre_greatest W h Q : ILCore.greatest (SSuff W h Q) (spre W h Q).
Proof. split; [intros xs Hw H; exact (H Hw)|intros S H xs Hs Hw; exact (H xs Hw Hs)]. Qed.

Theorem ssuff_union_closed W h Q : ILCore.union_closed (SSuff W h Q).
Proof. intros J Ss H xs Hw (j & Hj). exact (H j xs Hw Hj). Qed.

Theorem spre_unique W h Q S :
  ILCore.maximal (SSuff W h Q) S -> forall xs, S xs <-> spre W h Q xs.
Proof.
  intros Mx. apply (ILCore.maximal_greatest _ _ S (ssuff_union_closed W h Q)) in Mx.
  destruct (ILCore.greatest_unique _ _ S _ Mx (spre_greatest W h Q)) as [S1 S2].
  intros xs. split; [apply S1|apply S2].
Qed.

(** A per-message front-end policy is sufficient iff its stream lift is
    below the weakest stream condition. *)
Theorem policypres_iff_forall_spre W P Q h :
  PSCompose.PolicyPres W P Q h <-> (forall xs, Forall P xs -> spre W h Q xs).
Proof. split; [intros K xs Hp Hw; exact (K xs Hw Hp)|intros K xs Hw Hp; exact (K xs Hp Hw)]. Qed.

(** ** PS93: relations and streams *)

Theorem integ_streampre W (R : N -> M -> Prop) h Q xs :
  PSCompose.Integ W R h -> Forall W xs -> Forall (WLP R Q) xs -> StreamPre h Q xs.
Proof.
  intros Hi Hw Hq. destruct (Hi xs Hw) as (k & _ & F).
  pose proof (PSCompose.forall_firstn _ k xs Hq) as Hk. unfold StreamPre. clear Hi Hw Hq.
  revert F Hk. generalize (firstn k xs). intros l F.
  induction F as [|y x l1 l2 Hr F IH]; intros Hl; constructor; inversion Hl; subst; auto.
Qed.

(** ** PS94, PS95: per-message decomposability *)

Definition Decomp (S : list M -> Prop) : Prop := exists P, forall xs, S xs <-> Forall P xs.

Theorem decomp_iff (S : list M -> Prop) :
  Decomp S <-> S [] /\ (forall xs ys, S (xs ++ ys) <-> S xs /\ S ys).
Proof.
  split.
  - intros (P & H). split; [apply H; constructor|]. intros xs ys. rewrite !H, Forall_app. reflexivity.
  - intros [H0 Ha]. exists (fun x => S [x]). intros xs. induction xs as [|x xs IH]; [split; auto|].
    change (x :: xs) with ([x] ++ xs). rewrite Ha, IH. split; [intros [A B]; constructor; auto|intros F; inversion F; auto].
Qed.

(** On a domain [Forall W] (closed under append and its parts). *)
Definition DecompOn W (S : list M -> Prop) : Prop := exists P, forall xs, Forall W xs -> (S xs <-> Forall P xs).

Theorem decomp_on_iff W (S : list M -> Prop) :
  DecompOn W S <->
  S [] /\ (forall xs ys, Forall W xs -> Forall W ys -> (S (xs ++ ys) <-> S xs /\ S ys)).
Proof.
  split.
  - intros (P & H). split; [apply H; constructor|]. intros xs ys Hx Hy.
    rewrite (H _ (proj2 (Forall_app _ _ _) (conj Hx Hy))), (H _ Hx), (H _ Hy), Forall_app. reflexivity.
  - intros [H0 Ha]. exists (fun x => S [x]). intros xs Hw. induction Hw as [|x xs Hx Hxs IH]; [split; auto|].
    change (x :: xs) with ([x] ++ xs). rewrite (Ha [x] xs (Forall_cons _ Hx (Forall_nil _)) Hxs), IH.
    split; [intros [A B]; constructor; auto|intros F; inversion F; auto].
Qed.

Theorem decomp_on_true (S : list M -> Prop) : DecompOn (fun _ => True) S <-> Decomp S.
Proof.
  split; intros (P & H); exists P; [intros xs; apply H; induction xs; constructor; auto|intros xs _; apply H].
Qed.

End Stream.

(** Both conditions are needed. *)
Theorem decomp_needs_nil :
  (forall xs ys : list bool, (fun _ => False) (xs ++ ys) <-> (fun _ => False) xs /\ (fun _ : list bool => False) ys) /\
  ~ Decomp (fun _ : list bool => False).
Proof. split; [intros; tauto|intros (P & H); exact (proj2 (H []) (Forall_nil _))]. Qed.

Theorem decomp_needs_app :
  (fun xs : list bool => length xs <= 1) [] /\ ~ Decomp (fun xs : list bool => length xs <= 1).
Proof.
  split; [cbn; lia|]. intros D. apply decomp_iff in D as [_ A].
  assert (L := proj2 (A [true] [true]) (conj (le_n 1) (le_n 1))). cbn in L. lia.
Qed.

(** ** PS96: complete delivery of a per-message function *)

Theorem streampre_map {M N} (f : M -> N) (Q : N -> Prop) xs :
  StreamPre (map f) Q xs <-> Forall (fun x => Q (f x)) xs.
Proof. unfold StreamPre. rewrite Forall_map. reflexivity. Qed.

Theorem policypres_map_iff {M N} (W P : M -> Prop) (f : M -> N) (Q : N -> Prop) :
  PSCompose.PolicyPres W P Q (map f) <-> (forall x, W x -> P x -> Q (f x)).
Proof.
  split.
  - intros H x Hw Hp. assert (F := H [x] (Forall_cons _ Hw (Forall_nil _)) (Forall_cons _ Hp (Forall_nil _))).
    inversion F; assumption.
  - intros H xs Hw Hp. apply streampre_map. induction Hw; constructor; inversion Hp; subst; auto.
Qed.

(** The stream condition of a complete per-message hop decomposes. *)
Theorem map_decomp {M N} (f : M -> N) (Q : N -> Prop) : Decomp (StreamPre (map f) Q).
Proof. exists (fun x => Q (f x)). intros xs. apply streampre_map. Qed.

(** ** PS97: prefix delivery *)

(** A hop with prefix integrity for the graph of [f] delivers [f] of a
    prefix; [k] depends on the stream. *)
Theorem integ_graph_prefix {M N K} (W : M -> Prop) (R : N -> M -> Prop) (p : N -> K) (f : M -> K) h xs :
  PSCompose.Integ W R h -> (forall y x, R y x -> p y = f x) -> Forall W xs ->
  exists k, k <= length xs /\ map p (h xs) = map f (firstn k xs).
Proof.
  intros I G Hw. destruct (I xs Hw) as (k & Hk & F). exists k. split; [exact Hk|].
  clear I Hw Hk. revert F. generalize (firstn k xs). intros l F. induction F; cbn; [reflexivity|].
  rewrite (G _ _ H), IHF. reflexivity.
Qed.

Theorem streampre_prefix_iff {M N K} (W : M -> Prop) (R : N -> M -> Prop) (p : N -> K) (f : M -> K) h (Q : K -> Prop) xs :
  PSCompose.Integ W R h -> (forall y x, R y x -> p y = f x) -> Forall W xs ->
  exists k, k <= length xs /\
    (StreamPre h (fun y => Q (p y)) xs <-> Forall (fun x => Q (f x)) (firstn k xs)).
Proof.
  intros I G Hw. destruct (integ_graph_prefix W R p f h xs I G Hw) as (k & Hk & E).
  exists k. split; [exact Hk|]. unfold StreamPre. rewrite <- (Forall_map p Q), E, Forall_map. reflexivity.
Qed.

(** With complete delivery the prefix is everything. *)
Theorem complete_iff {M N K} (W : M -> Prop) (R : N -> M -> Prop) (p : N -> K) (f : M -> K) h (Q : K -> Prop) xs :
  PSCompose.Integ W R h -> (forall y x, R y x -> p y = f x) -> Forall W xs -> length (h xs) = length xs ->
  (StreamPre h (fun y => Q (p y)) xs <-> Forall (fun x => Q (f x)) xs).
Proof.
  intros I G Hw L. destruct (integ_graph_prefix W R p f h xs I G Hw) as (k & Hk & E).
  assert (Ek : firstn k xs = xs).
  { apply (f_equal (@length _)) in E. rewrite !length_map, L, length_firstn in E. apply firstn_all2. lia. }
  unfold StreamPre. rewrite <- (Forall_map p Q), E, Ek, Forall_map. reflexivity.
Qed.

(** What prefix delivery loses: the weakest stream condition is not
    per-message (a hop that delivers only the first message), and the
    per-message condition is not necessary (a hop that delivers nothing). *)
Definition first1 {M} (xs : list M) : list M := firstn 1 xs.

Theorem first1_integ {M} (W : M -> Prop) : PSCompose.Integ W eq (@first1 M).
Proof.
  intros [|x xs] _; [exists 0; split; [lia|constructor]|].
  exists 1. split; [cbn; lia|]. cbn. constructor; [reflexivity|constructor].
Qed.

Theorem prefix_not_decomp :
  PSCompose.Integ (fun _ => True) eq (@first1 bool) /\ ~ Decomp (StreamPre (@first1 bool) (fun b => b = true)).
Proof.
  split; [apply first1_integ|]. intros D. apply decomp_iff in D as [_ A].
  assert (H : StreamPre first1 (fun b => b = true) ([true] ++ [false])) by (repeat constructor).
  apply A in H as [_ H]. inversion H. discriminate.
Qed.

Theorem prefix_not_necessary {M N} (W : M -> Prop) (f : M -> N) (Q : N -> Prop) x :
  W x -> ~ Q (f x) ->
  PSCompose.Integ W (fun y x => y = f x) (fun _ => []) /\ StreamPre (fun _ => []) Q [x] /\ ~ Forall (fun x => Q (f x)) [x].
Proof.
  intros Hw Hn. split; [exact (proj1 (empty_hop_policy W (fun _ => True) _ Q))|split; [constructor|]].
  intros F. inversion F. contradiction.
Qed.

(** ** PS98: Host chains *)

Lemma ngx_ffaithful_wh lim : TwoHop.ffaithful_on WH TwoHop.nview_rel (TwoHop.fbe_ngx lim).
Proof. destruct (TwoHop.ffaithful_ngx lim) as [Nn F]. split; [exact Nn|]. intros w y [Hw _]. exact (F w y Hw). Qed.

Definition host_hop (hops : list hop4) (lim fuel : nat) : PSCompose.hop qwrite fview :=
  fun ws => fwire (TwoHop.fbe_ngx lim) fuel (PSCompose.run (map fhop (map fst (hk_rs hops))) ws).

Lemma host_hop_integ hops lim fuel :
  HopsOk hops -> PSCompose.Integ WH (E2E s_host (fk_rel FExact) (tcomp (map snd (hk_rs hops)))) (host_hop hops lim fuel).
Proof.
  intros H. exact (http_field_chain WH s_host (hk_rs hops) _ _ _ fuel (hk_chain_ok _ H) (ngx_ffaithful_wh lim)
                    (ngx_reader_exact s_host alnum_host)).
Qed.

(** The exact stream condition of a Host chain: the Host policy of the
    composed Host function, on the delivered prefix. *)
Theorem host_stream_pre hops lim fuel (Q : list bytes -> Prop) ws :
  HopsOk hops -> Forall WH ws ->
  exists k, k <= length ws /\
    (StreamPre (host_hop hops lim fuel) (fun o => Q (svals s_host o)) ws <->
     Forall (fun w => Q (map (gcomp (map hk_g hops)) (fval s_host w))) (firstn k ws)).
Proof.
  intros H Hw. apply (streampre_prefix_iff WH _ (svals s_host) (fun w => map (gcomp (map hk_g hops)) (fval s_host w)) _ Q ws (host_hop_integ hops lim fuel H)); [|exact Hw].
  intros o w [_ T]. exact (ngx_e2e hops _ _ T).
Qed.

Theorem host_stream_complete hops lim fuel (Q : list bytes -> Prop) ws :
  HopsOk hops -> Forall WH ws -> length (host_hop hops lim fuel ws) = length ws ->
  (StreamPre (host_hop hops lim fuel) (fun o => Q (svals s_host o)) ws <->
   Forall (fun w => Q (map (gcomp (map hk_g hops)) (fval s_host w))) ws).
Proof.
  intros H Hw L. apply (complete_iff WH _ (svals s_host) (fun w => map (gcomp (map hk_g hops)) (fval s_host w)) _ Q ws (host_hop_integ hops lim fuel H)); [|exact Hw|exact L].
  intros o w [_ T]. exact (ngx_e2e hops _ _ T).
Qed.

(** On the PS-III-C2 instances the delivery is complete, so the stream
    condition is the per-message Host policy. *)
Theorem host_stream_instances :
  length (host_hop fwd_hops 4096 2 [wq h_b]) = 1 /\ length (host_hop mixed_hops 4096 2 [wq h_b]) = 1 /\
  StreamPre (host_hop mixed_hops 4096 2) (fun o => svals s_host o = [h_a]) [wq h_b] /\
  ~ StreamPre (host_hop fwd_hops 4096 2) (fun o => svals s_host o = [h_a]) [wq h_b].
Proof.
  split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split]].
  - vm_compute. repeat constructor.
  - vm_compute. intros F. inversion F as [|x l Hx _]. discriminate Hx.
Qed.

(** ** PS99: expression classes *)

(** Field-policy language: a per-message predicate that reads only the
    values of field [n]. *)
Definition FieldExpr (n : bytes) (P : qwrite -> Prop) : Prop :=
  exists Pf : list bytes -> Prop, forall w, P w <-> Pf (fval n w).

(** Field policies are per-message, so their stream lifts decompose. *)
Theorem field_expr_decomp n (Pf : list bytes -> Prop) :
  FieldExpr n (fun w => Pf (fval n w)) /\ Decomp (Forall (fun w => Pf (fval n w))).
Proof. split; [exists Pf; reflexivity|exists (fun w => Pf (fval n w)); reflexivity]. Qed.

Definition wq_post (h : bytes) : qwrite := mkQw hex (NgxReq.s2b "POST") (NgxReq.s2b "/") [host_hdr h] QLen [].

(** A per-message policy on the method is not a Host field policy. *)
Theorem method_not_field_expr : ~ FieldExpr s_host (fun w => qw_m w = NgxReq.s2b "GET").
Proof.
  intros (Pf & H). assert (E : fval s_host (wq h_a) = fval s_host (wq_post h_a)) by (vm_compute; reflexivity).
  assert (G : qw_m (wq h_a) = NgxReq.s2b "GET") by reflexivity.
  apply H in G. rewrite E in G. apply H in G. vm_compute in G. discriminate G.
Qed.

(** The Host chain condition is a Host field policy. *)
Theorem host_pre_field_expr hops (Q : list bytes -> Prop) :
  FieldExpr s_host (fun w => Q (map (gcomp (map hk_g hops)) (fval s_host w))).
Proof. exists (fun x => Q (map (gcomp (map hk_g hops)) x)). reflexivity. Qed.
