(** * E03: how a profile refines, and what each kind of profile change keeps

    End-to-End Composition & Proof Migration, item E03.  [CompRefine]
    states refinement for a reader that accepts *exactly* as the model
    where it accepts ([accept_subset]).  Real profile relations are looser
    in one place: two RFC profiles may read the same request up to
    [SpRun.req_sim] (an obs-fold read as more or fewer SP).  This file
    gives the relational form and classifies profile changes by what they
    keep.

    Three notions, kept apart (see [docs/profile-refinement.md]):

    - *semantic refinement* [RefinesBy S mr' mr]: wherever the concrete
      reader [mr'] accepts, the abstract [mr] accepts too, leaves the same
      remainder and close flag, and the two requests are related by the
      observation map [S];
    - *observation refinement*: [CompObs.obsby_weaken] and
      [CompSpec.prefix_by_impl] (unchanged);
    - *safety preservation* [safety_preservation]:
      [RefinesBy S mr' mr /\ Safe_R(mr) -> Safe_{S;R}(mr')], for the hop
      property [prefix_by R (mstream _ fuel x) s] -- a property closed
      under taking a prefix of the receiver's list, which is what makes
      inclusion of behaviours enough.

    The five kinds of profile:

    - an RFC legal choice ([rfc_choice_agree]): two profiles that both
      accept read the same request up to [req_sim] and stop at the same
      byte; neither refines the other, every pair theorem is stated for
      all of them;
    - a stricter implementation ([stricter_refines]): [profile_le p q]
      makes [spec p] a refinement of [spec q] up to [req_sim]; every
      profile refines [lenient] and is refined by [strict]
      ([strict_refines_all], [all_refine_lenient]);
    - a compatibility extension: accepts more than the model; not a
      refinement and not sound by refinement alone
      ([extension_not_refinement], from [CompRefine.over_accept_unsound]);
      the one in this repository, [ws_colon], is outside the request
      profiles ([ProfileSets.raw_not_rfc_req]);
    - an implementation deviation: an independent reader with its own
      faithful lemma (nginx, HAProxy, llhttp, Pingora); it enters the
      pair theorems through [Refine.gamma], not through refinement of a
      profile ([deviation_enters_by_gamma]);
    - an unknown behaviour: a class of back ends ([go_be], [envoy_be],
      [tomcat_be], [apache_be]) taken as a premise; membership of the
      real program is an external assumption ([unknown_is_premise]
      records that the pair theorem is a theorem about the class). *)

From Stdlib Require Import List Arith Lia.
From FvHttp Require Import Bytes Spec Exec Main Mono SpRun Ambiguity ProfileSets ReqFwd Refine
  CompSpec CompStream CompRefine CompInst InstH1.
Import ListNotations.

(** ** Semantic refinement with an observation map *)
Definition RefinesBy {Q' Q A} (S : Q' -> Q -> Prop) (mr' : mreader Q' A) (mr : mreader Q A) : Prop :=
  forall x q' r c, mr' x = MAcc q' r c -> exists q, mr x = MAcc q r c /\ S q' q.

Theorem refines_eq {Q A} (mr' mr : mreader Q A) : accept_subset mr' mr -> RefinesBy eq mr' mr.
Proof. intros H x q r c E. exists q. split; [exact (H _ _ _ _ E)|reflexivity]. Qed.

Theorem refines_trans {Q'' Q' Q A} (S1 : Q'' -> Q' -> Prop) (S2 : Q' -> Q -> Prop)
    (mr'' : mreader Q'' A) mr' mr :
  RefinesBy S1 mr'' mr' -> RefinesBy S2 mr' mr ->
  RefinesBy (fun a c => exists b, S1 a b /\ S2 b c) mr'' mr.
Proof.
  intros H1 H2 x q r c E. destruct (H1 _ _ _ _ E) as (q1 & E1 & Hs1).
  destruct (H2 _ _ _ _ E1) as (q2 & E2 & Hs2). exists q2. split; [exact E2|eauto].
Qed.

Theorem mstream_refines {Q' Q A} (S : Q' -> Q -> Prop) (mr' : mreader Q' A) (mr : mreader Q A) :
  RefinesBy S mr' mr -> forall fuel x, prefix_by S (mstream mr' fuel x) (mstream mr fuel x).
Proof.
  intros H. induction fuel as [|f IH]; intros x; [apply prefix_by_nil|]. cbn [mstream].
  destruct (mr' x) as [q' r c| |] eqn:E; try apply prefix_by_nil.
  destruct (H _ _ _ _ E) as (q & -> & Hs). apply prefix_by_cons; [exact Hs|].
  destruct c; [apply prefix_by_nil|apply IH].
Qed.

(** Safety preservation: a hop property proved for the abstract reader
    holds for the concrete one, through the observation map. *)
Theorem safety_preservation {Q' Q Y A} (S : Q' -> Q -> Prop) (R : Q -> Y -> Prop)
    (mr' : mreader Q' A) (mr : mreader Q A) fuel x (s : list Y) :
  RefinesBy S mr' mr -> prefix_by R (mstream mr fuel x) s ->
  prefix_by (fun a y => exists b, S a b /\ R b y) (mstream mr' fuel x) s.
Proof. intros H P. exact (prefix_by_trans _ _ _ _ _ (mstream_refines S mr' mr H fuel x) P). Qed.

(** ** RFC legal choices *)
Theorem rfc_choice_agree p q x r1 rest1 c1 r2 rest2 c2 :
  spec p x = OAccept r1 rest1 c1 -> spec q x = OAccept r2 rest2 c2 -> req_sim r1 r2 /\ rest1 = rest2.
Proof. intros H1 H2. exact (req_unique p q x _ _ _ _ _ _ (spec_accept _ _ _ _ _ H1) (spec_accept _ _ _ _ _ H2)). Qed.

(** ** Stricter profiles refine *)

(** The full-request reader at profile [p] with the close flag of the
    parser at [p]: refining profile [q] changes the request only up to
    [req_sim], keeps the remainder, and may change the close flag.  The
    close flag is part of [mres], so the relational refinement is stated
    on the reader that forgets it ([open_mr]); the lifecycle part is
    [stricter_close] below. *)
Definition open_mr (q : Profile) : mreader request byte := fun x =>
  match spec q x with OAccept r rest _ => MAcc r rest false | OReject _ => MRej | ONeedMore => MMore end.

Theorem stricter_refines p q : profile_le p q -> RefinesBy req_sim (open_mr p) (open_mr q).
Proof.
  intros Hle x r rest c E. unfold open_mr in *.
  destruct (spec p x) as [r0 rest0 c0| |] eqn:Ep; try discriminate E. injection E as <- <- <-.
  destruct (spec_complete q _ _ _ _ (Req_mono p q Hle _ _ _ _ (spec_accept _ _ _ _ _ Ep))) as (r' & c' & Eq & Hs).
  rewrite Eq. exists r'. auto.
Qed.

Corollary strict_refines_all q : RefinesBy req_sim (open_mr strict) (open_mr q).
Proof. apply stricter_refines, profile_le_strict. Qed.

Corollary all_refine_lenient p : RefinesBy req_sim (open_mr p) (open_mr lenient).
Proof. apply stricter_refines, profile_le_lenient. Qed.

(** What the stricter profile keeps of the lifecycle: when it accepts,
    the laxer one accepts with the same remainder.  The close flag is not
    constrained: it is outside the refinement. *)
Theorem stricter_close p q x r rest c :
  profile_le p q -> spec p x = OAccept r rest c ->
  exists r' c', spec q x = OAccept r' rest c' /\ req_sim r r'.
Proof. intros Hle E. exact (spec_complete q _ _ _ _ (Req_mono p q Hle _ _ _ _ (spec_accept _ _ _ _ _ E))). Qed.

(** A profile update that is stricter keeps every hop property of the
    old profile, up to [req_sim]: the reuse that E03 is about. *)
Corollary profile_update_keeps {Y} p q (R : request -> Y -> Prop) fuel x (s : list Y) :
  profile_le p q -> prefix_by R (mstream (open_mr q) fuel x) s ->
  prefix_by (fun a y => exists b, req_sim a b /\ R b y) (mstream (open_mr p) fuel x) s.
Proof. intros Hle. apply safety_preservation, stricter_refines, Hle. Qed.

(** ** Compatibility extensions are not refinements *)
Theorem extension_not_refinement :
  exists (mr' mr : mreader nat nat),
    faithful_mr (fun w => [w]) (fun w => w) eq (fun _ => True) mr /\
    ~ RefinesBy eq mr' mr /\
    ~ prefix_by eq (mstream mr' 1 (carrier (fun w => [w]) [0])) (map (fun w => w) [0]).
Proof.
  destruct over_accept_unsound as (Hf & Hn & Hb). exists mr_eat, mr_refuse. split; [exact Hf|]. split; [|exact Hb].
  intros H. destruct (H [0] 7 [] false eq_refl) as (q & E & _). discriminate E.
Qed.

(** ** Deviations and unknown behaviour *)

(** A deviating implementation enters a pair theorem through its own
    faithful lemma, i.e. membership of [Refine.gamma] of the write class;
    no profile refinement is involved. *)
Theorem deviation_enters_by_gamma (F W : qwrite -> Prop) be :
  (forall w, F w -> W w) -> gamma W be -> NoSmuggle F be.
Proof. apply compose. Qed.

(** An unknown behaviour is a class of back ends: the pair theorem holds
    for every member, and nothing in Rocq says the real program is one.
    Any class whose members are refinements of a [gamma] member is
    covered ([accept_subset_nosmuggle]); the converse direction is not. *)
Theorem unknown_is_premise (C : backend -> Prop) (W : qwrite -> Prop) :
  (forall be, C be -> gamma W be) -> forall be, C be -> NoSmuggle W be.
Proof. intros H be Hc. apply (compose W W be (fun w Hw => Hw)), H, Hc. Qed.
