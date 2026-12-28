(** * SD-II-VI, F309 (file UObsCE): the length evidence from the proxy's
      own generation

    [UObsC.oc_len] is a log of (write instance, length).  F309 asks that
    it is bound to what the proxy did.  [genrep]: the proxy's generation
    record, the representation it produced for a write instance (for a
    HEAD or 304 response, the content a GET or 200 would have carried).
    [EvFrom c g]: the log is exactly the lengths of those representations,
    for the responses written on hop A, in order.  Then:

    - [evfrom_bound]: the log is [UObsC.EvBound] (one entry per write,
      only for writes), given that write instances are distinct;
    - [lookup_rep]: the length looked up for a write is the length of the
      representation the proxy produced for it;
    - [ok_rep]: where the judgement accepts a changed Content-Length on a
      response without content, the value written is the decimal length
      of the proxy's own representation: the written value is never its
      own evidence ([UConvR3.written_not_evidence]), and a value the proxy
      did not compute is not accepted.

    What a given proxy records in [genrep] is that proxy's obligation (for
    a proxy that transforms representations, its transformation); RT's
    gateway does not change a relayed response's length, so it needs no
    entry. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec XOne XOneView XTwo.
From FvHttp Require H1Ser UConvR3 UObsC UObsD UV02T XOneH1B.
Import ListNotations.

Set Default Goal Selector "!".

Record genrep := GenRep { g_rep : iid -> option bytes }.

Definition log_of (g : genrep) (ws : list iid) : list (iid * nat) :=
  flat_map (fun i => match g_rep g i with Some b => [(i, List.length b)] | None => [] end) ws.

Local Notation cut c := (UObsD.od_cut (UObsC.oc_obs c)).
Definition writesA (c : UObsC.obsC) : list iid := map wi (w (rsp (oa UV02T.J21q (cut c)))).
Definition EvFrom (c : UObsC.obsC) (g : genrep) : Prop := UObsC.oc_len c = log_of g (writesA c).

Lemma log_fst g ws : map fst (log_of g ws) = filter (fun i => match g_rep g i with Some _ => true | None => false end) ws.
Proof. induction ws as [|i ws IH]; [reflexivity|]. cbn. destruct (g_rep g i); cbn; [f_equal|]; exact IH. Qed.

Lemma log_in g ws i n : In (i, n) (log_of g ws) -> In i ws /\ exists b, g_rep g i = Some b /\ n = List.length b.
Proof.
  unfold log_of. intros I. apply in_flat_map in I as (j & J & I). destruct (g_rep g j) as [b|] eqn:R; [|destruct I].
  destruct I as [E|[]]. injection E as <- <-. split; [exact J|]. exists b. auto.
Qed.

Theorem evfrom_bound c g : NoDup (writesA c) -> EvFrom c g -> UObsC.EvBound c.
Proof.
  intros N E. split.
  - rewrite E, log_fst. apply NoDup_filter. exact N.
  - intros i n I. rewrite E in I. destruct (log_in _ _ _ _ I) as (W & _). unfold writesA in W. apply in_map_iff in W as (y & <- & Y). exists y. auto.
Qed.

Lemma lookup_some i l n : UObsC.lookup i l = Some n -> In (i, n) l.
Proof.
  induction l as [|[j m] l IH]; [discriminate|]. cbn. destruct (iid_dec i j) as [->|_]; [intros [= ->]; left; reflexivity|intros L; right; exact (IH L)].
Qed.

Theorem lookup_rep c g i n : EvFrom c g -> UObsC.lookup i (UObsC.oc_len c) = Some n -> exists b, g_rep g i = Some b /\ n = List.length b.
Proof. intros E L. apply lookup_some in L. rewrite E in L. exact (proj2 (log_in _ _ _ _ L)). Qed.

(** A changed length on a response without content is accepted only as
    the length of the proxy's own representation. *)
Theorem ok_rep c g y x m st v fsB fsA b vB :
  EvFrom c g -> XOneH1B.v1of (rv x) = Some vB -> vf vB = Some fsB -> vf (wv y) = Some fsA -> vc (wv y) = Some b ->
  field_values UObsC.cl_name fsA = [v] -> [v] <> field_values UObsC.cl_name fsB ->
  UConvR3.forbidden (UConvR3.ClCtx m st) = false -> UConvR3.bodiless_meaning (UConvR3.ClCtx m st) = true ->
  UObsC.judge_at c y x m st = UConvR3.COK -> exists r, g_rep g (wi y) = Some r /\ v = H1Ser.dec (List.length r).
Proof.
  intros E V1 F1 F2 C1 A N Fb Bm J. unfold UObsC.judge_at in J. rewrite V1, F2, C1, F1 in J. unfold UConvR3.cl_judge in J. rewrite A in J.
  destruct (UConvR3.list_eqb [v] (field_values UObsC.cl_name fsB)) eqn:Q; [apply UConvR3.list_eqb_true in Q; contradiction|].
  rewrite Fb, Bm in J. cbn [UConvR3.ev_len] in J. destruct (UObsC.lookup (wi y) (UObsC.oc_len c)) as [n|] eqn:L; [|discriminate J].
  destruct (bytes_eqb v (H1Ser.dec n)) eqn:Bq; [|discriminate J]. apply bytes_eqb_eq in Bq. subst v.
  destruct (lookup_rep _ _ _ _ E L) as (r & R & ->). exists r. auto.
Qed.
