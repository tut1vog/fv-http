(** * SD-II-VI, F299 (file UObsC): the Content-Length judgement wired into
      the two-hop verdicts

    [UV02T.J21q] judges a relayed response by [UConvR.fwd1r], which leaves
    Content-Length out (it is in [HFProxy.remade_resp]).  F299 puts
    [UConvR3.cl_judge] in its place for that field:

    - the context ([CLAt]) is bound to the execution: the response [y]
      the proxy wrote on hop A, relayed from [x] read on hop B; the method
      of hop A's request for the same exchange ([wk y]); the status from
      [y]'s own view;
    - the evidence is the proxy's generation log [oc_len] (write instance,
      length it computed), part of the observation.  [EvBound]: every
      entry names a response the proxy wrote on hop A, at most one entry
      per write.  The written value is never consulted for evidence;
    - [CConflict] is a conflict ([CLConf], in [CConf]); [CUnknown] is a
      Gap ([CLUnk]: [CSafe] needs its absence, [CGap] holds with it).

    Results: [cverdicts] (exclusive), [csafe_dsafe] (a [CSafe] desk is
    [UObsD.DSafe]: no conflict is relaxed), [dviol_cviol] (every v0.1 or
    [UObsD] violation stays one), [unknown_gap] (Unknown alone is a Gap,
    not a violation), [cl_conflict_viol]. *)
From Stdlib Require Import List Bool Arith.
From FvHttp Require Import Bytes Spec XOne XOneView XTwo.
From FvHttp Require H1Ser UConvR3 UObsD UV02T UCand2 XOneH1B.
Import ListNotations.

Set Default Goal Selector "!".

Record obsC := ObsC { oc_obs : UObsD.obsD; oc_len : list (iid * nat) }.
Local Notation cut c := (UObsD.od_cut (oc_obs c)).

Definition cl_name : bytes := lower H1Ser.s_Content_Length.

Fixpoint lookup (i : iid) (l : list (iid * nat)) : option nat :=
  match l with [] => None | (j, n) :: l' => if iid_dec i j then Some n else lookup i l' end.

(** The response [y] written on hop A, relayed from [x] read on hop B,
    with the method of hop A's request for its exchange and its status. *)
Definition CLAt (c : obsC) y x (m : bytes) (st : nat) : Prop :=
  In y (w (rsp (oa UV02T.J21q (cut c)))) /\ (exists i, In (wi y, Relayed i) (fr (cut c)) /\
    In x (r (rsp (ob UV02T.J21q (cut c)))) /\ rs x = Some i) /\
  (exists kA q, wk y = Some kA /\ In q (r (rqs (oa UV02T.J21q (cut c)))) /\ rk q = Some kA /\ vm (rv q) = Some m) /\
  vm (wv y) = Some (H1Ser.dec st).

(** F307: an unknown input is not taken for an absent field or an empty
    content: the judgement is [CUnknown]. *)
Definition judge_at (c : obsC) y x m st : UConvR3.cverdict :=
  match XOneH1B.v1of (rv x), vf (wv y), vc (wv y) with
  | Some v, Some fs', Some b =>
      match vf v with
      | Some fs => UConvR3.cl_judge (UConvR3.ClCtx m st) (UConvR3.ClEv (lookup (wi y) (oc_len c)))
                     (field_values cl_name fs) (field_values cl_name fs') b
      | None => UConvR3.CUnknown
      end
  | _, _, _ => UConvR3.CUnknown
  end.

Definition CLConf (c : obsC) : Prop := exists y x m st, CLAt c y x m st /\ judge_at c y x m st = UConvR3.CConflict.
Definition CLUnk (c : obsC) : Prop := exists y x m st, CLAt c y x m st /\ judge_at c y x m st = UConvR3.CUnknown.

(** F308: a relayed response whose context (method, status) cannot be
    found is not checked; Safe asks that every one has it ([CLCover]),
    and without it the verdict is Gap. *)
Definition RelayAt (c : obsC) y x : Prop :=
  In y (w (rsp (oa UV02T.J21q (cut c)))) /\ (exists i, In (wi y, Relayed i) (fr (cut c)) /\
    In x (r (rsp (ob UV02T.J21q (cut c)))) /\ rs x = Some i).
Definition CLCover (c : obsC) : Prop := forall y x, RelayAt c y x -> exists m st, CLAt c y x m st.

(** F298: the log names only responses the proxy wrote on hop A, once each. *)
Definition EvBound (c : obsC) : Prop :=
  NoDup (map fst (oc_len c)) /\
  forall i n, In (i, n) (oc_len c) -> exists y, In y (w (rsp (oa UV02T.J21q (cut c)))) /\ wi y = i.

Definition CValid c := UObsD.DValid (oc_obs c) /\ EvBound c.
Definition CConf c := UObsD.DConf (oc_obs c) \/ CLConf c.
Definition CSafe c := CValid c /\ ~ CConf c /\ UObsD.DDone (oc_obs c) /\ ~ CLUnk c /\ CLCover c.
Definition CViol c := CValid c /\ CConf c.
Definition CGap c := CValid c /\ ~ CConf c /\ (~ UObsD.DDone (oc_obs c) \/ CLUnk c \/ ~ CLCover c).
Definition CIll c := ~ CValid c.

Theorem cverdicts c : ~ (CSafe c /\ CViol c) /\ ~ (CSafe c /\ CGap c) /\ ~ (CViol c /\ CGap c) /\
  (CIll c -> ~ CSafe c /\ ~ CViol c /\ ~ CGap c).
Proof. unfold CSafe, CViol, CGap, CIll. tauto. Qed.

Theorem csafe_dsafe c : CSafe c -> UObsD.DSafe (oc_obs c).
Proof. intros ((V & _) & N & D & _). split; [exact V|split; [intros C; apply N; left; exact C|exact D]]. Qed.

Theorem dviol_cviol c : EvBound c -> UObsD.DViol (oc_obs c) -> CViol c.
Proof. intros E (V & C). split; [split; assumption|left; exact C]. Qed.

Theorem cl_conflict_viol c : CValid c -> CLConf c -> CViol c.
Proof. intros V C. split; [exact V|right; exact C]. Qed.

(** Unknown alone does not make a violation: with nothing else wrong the
    verdict is Gap. *)
Theorem unknown_gap c : CValid c -> ~ UObsD.DConf (oc_obs c) -> ~ CLConf c -> CLUnk c -> CGap c /\ ~ CViol c.
Proof. intros V N1 N2 U. split; [split; [exact V|split; [intros [C|C]; contradiction|right; left; exact U]]|intros (_ & [C|C]); contradiction]. Qed.

(** F308: on a Safe desk every relayed response was checked with its
    context, and the check was right. *)
Theorem safe_covered c : CSafe c -> forall y x, RelayAt c y x -> exists m st, CLAt c y x m st /\ judge_at c y x m st = UConvR3.COK.
Proof.
  intros (_ & N & _ & U & M) y x R. destruct (M y x R) as (m & st & A). exists m, st. split; [exact A|].
  destruct (judge_at c y x m st) eqn:J; [reflexivity|exfalso; apply N; right; exists y, x, m, st; auto|exfalso; apply U; exists y, x, m, st; auto].
Qed.

(** F307: an unknown input gives [CUnknown], never [COK]. *)
Theorem unknown_in c y x m st : (XOneH1B.v1of (rv x) = None \/ vf (wv y) = None \/ vc (wv y) = None \/ exists v, XOneH1B.v1of (rv x) = Some v /\ vf v = None) ->
  judge_at c y x m st = UConvR3.CUnknown.
Proof.
  unfold judge_at. intros [E|[E|[E|(v & E & F)]]]; rewrite E; [reflexivity|destruct (XOneH1B.v1of (rv x)); reflexivity|destruct (XOneH1B.v1of (rv x)), (vf (wv y)); reflexivity|].
  rewrite F. destruct (vf (wv y)), (vc (wv y)); reflexivity.
Qed.

(** The judgement at a relayed response whose Content-Length is kept is
    right, whatever the context and the log. *)
Theorem kept_ok c y x m st v fs fs' b : XOneH1B.v1of (rv x) = Some v -> vf v = Some fs -> vf (wv y) = Some fs' -> vc (wv y) = Some b ->
  field_values cl_name fs = field_values cl_name fs' -> judge_at c y x m st = UConvR3.COK.
Proof. intros E1 E2 E3 E4 E. unfold judge_at. rewrite E1, E3, E4, E2, E. apply UConvR3.cl_ok_kept. Qed.
