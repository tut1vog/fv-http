(** * SD-II-U-I review corrections (F238-F242)

    The object is still the frozen HCC-X v0.1 (its HTTP/1.1 instance
    [XOneH1B]); nothing of it changes.

    - F239: reading facts with an unfinished take.  The review asked
      that PH-06 and PH-33 not require the reader's take to be complete.
      [crosses_x] (a take, complete or in progress, has passed the start
      of a written message: PH-06, F-095) and [starts_inside_x] (a take,
      complete or in progress, began strictly inside a written message:
      PH-33's Varnish instance, F-073, the same mechanism as the strict
      PH-08) are the HCC-X counterparts of [SHist3.CrossesO] and
      [SHist3.StartsInsideO], with the take in progress allowed.
    - F241: safe histories that keep the facts.  Each unit's facts keep
      the mechanism the sources confirm; a fact HCC-X does not observe is
      kept in a supplementary record beside the observation, with the
      premise that links it to the observation stated.  Where the
      candidate is safe with every fact kept, the unit is a gap of the
      observation or the definition, not a shortage of evidence
      ([w15], [w53]); where the facts leave the writer or the values
      open, the safe history is the evidence shortage ([w04], [w54]),
      with the converse for an honest forwarder ([f04_forwarder]).
    - F242: [o_early] has a well-formed complete extension that keeps
      every record ([early_ext]), and every such extension is a
      violation ([early_ext_all]): the result of [UHist1.early_end] is
      not vacuous. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require Import Bytes Spec Response HFUri RCore5 RHop4 RField5 RResp5 XOneView XOne XOneDec XOneH1B XOneH1Ex UHist1.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** F239: takes in progress *)

Theorem boundary_q_viol o : HWF o -> Boundary (hq o) -> HViol o.
Proof. intros W B. split; [exact W|split; [right; left; exact B|intros k _; right; left; exact B]]. Qed.

Lemma seq_start_inside (l : list (nat * nat)) a b : Seq l -> In a l -> In b l -> fst a < fst b < snd a -> False.
Proof. intros S A Bn R. exact (seq_inside l a b S A R Bn). Qed.

(** A take, complete or in progress, that has passed the start of a
    written message. *)
Definition CrossesX (o : hobs) : Prop :=
  bwc (hq o) = true /\ exists y, In y (bw (hq o)) /\
    ((exists x, In x (br (hq o)) /\ fst (bsp x) < fst (bsp y) < snd (bsp x)) \/
     (exists p, bp (hq o) = Some p /\ fst (bsp p) < fst (bsp y) < snd (bsp p))).

(** A take, complete or in progress, that began strictly inside a
    written message. *)
Definition StartsInsideX (o : hobs) : Prop :=
  bwc (hq o) = true /\ exists y, In y (bw (hq o)) /\
    ((exists x, In x (br (hq o)) /\ fst (bsp y) < fst (bsp x) < snd (bsp y)) \/
     (exists p, bp (hq o) = Some p /\ fst (bsp y) < fst (bsp p) < snd (bsp y))).

Theorem crosses_x o : HWF o -> CrossesX o -> HViol o.
Proof.
  intros W (C & y & Y & H). apply (boundary_q_viol o W). split; [exact C|].
  destruct W as (_ & (Sw & _) & _). destruct H as [(x & X & R)|(p & P & R)].
  - left. exists x. split; [exact X|]. intros M. apply in_map_iff in M as (z & E & Z).
    apply (seq_start_inside _ (bsp z) (bsp y) Sw (in_map _ _ _ Z) (in_map _ _ _ Y)). rewrite E. exact R.
  - right. exists p. split; [exact P|]. intros (z & Z & F & L).
    apply (seq_start_inside _ (bsp z) (bsp y) Sw (in_map _ _ _ Z) (in_map _ _ _ Y)). lia.
Qed.

Theorem starts_inside_x o : HWF o -> StartsInsideX o -> HViol o.
Proof.
  intros W (C & y & Y & H). apply (boundary_q_viol o W). split; [exact C|].
  destruct W as (_ & (Sw & _) & _). destruct H as [(x & X & R)|(p & P & R)].
  - left. exists x. split; [exact X|]. exact (seq_inside _ _ _ Sw (in_map _ _ _ Y) R).
  - right. exists p. split; [exact P|]. intros (z & Z & F & L).
    apply (seq_start_inside _ (bsp y) (bsp z) Sw (in_map _ _ _ Y) (in_map _ _ _ Z)). lia.
Qed.

Corollary crosses_x_unsafe o : CrossesX o -> ~ HSafe o.
Proof. intros F. apply viol_not_safe. intros W. exact (crosses_x o W F). Qed.
Corollary starts_inside_x_unsafe o : StartsInsideX o -> ~ HSafe o.
Proof. intros F. apply viol_not_safe. intros W. exact (starts_inside_x o W F). Qed.

(** ** F242: [o_early] has complete extensions, all violations *)

(** [o'] keeps every record of [o]: the same takes, the same responses
    and lifecycles, every write of [o], and a complete writer record. *)
Definition Ext (o o' : hobs) : Prop :=
  br (hq o') = br (hq o) /\ bp (hq o') = bp (hq o) /\ incl (bw (hq o)) (bw (hq o')) /\ bwc (hq o') = true /\
  hr o' = hr o /\ hcomp o' = hcomp o.

Definition o_early_c : hobs :=
  HObs (BDir [((0, 10), Some 0, qa)] [((0, 6), Some 0, qa)] None true true) (hr o_early)
       [] fin1 fin1 fin1 fin1 External External false.

Theorem early_ext : Ext o_early o_early_c /\ HWF o_early_c /\ HViol o_early_c.
Proof.
  assert (W : HWF o_early_c) by (split; [apply wfb_ok; vm_compute; reflexivity|split; excl]).
  split; [repeat split; try reflexivity; intros a A; exact A|split; [exact W|]].
  apply early_end; [exact W|]. split; [reflexivity|].
  exists ((0, 10), Some 0, qa), ((0, 6), Some 0, qa). split; [left; reflexivity|split; [left; reflexivity|split; cbn; lia]].
Qed.

Theorem early_ext_all o' : Ext o_early o' -> HWF o' -> HViol o'.
Proof.
  intros (R & _ & I & C & _) W. apply early_end; [exact W|]. split; [exact C|].
  exists ((0, 10), Some 0, qa), ((0, 6), Some 0, qa). split; [apply I; left; reflexivity|].
  split; [rewrite R; left; reflexivity|split; cbn; lia].
Qed.

Corollary early_ext_unsafe o' : Ext o_early o' -> ~ HSafe o'.
Proof. intros E. apply viol_not_safe. intros W. exact (early_ext_all o' E W). Qed.

(** ** F241: safe histories that keep the facts *)

Definition two_obs (q1 q2 : hv) (s1 s2 : nat * nat) : hobs :=
  HObs (BDir [(s1, Some 0, q1); (s2, Some 1, q2)] [(s1, Some 0, q1); (s2, Some 1, q2)] None true true)
       (BDir [((0, 5), Some 0, r200 false); ((5, 10), Some 1, r200 false)] [((0, 5), Some 0, r200 false); ((5, 10), Some 1, r200 false)] None true true)
       [] fin2 fin2 fin2 fin2 External External false.

(** PH-04 (F-242): gevent and Eventlet drop the first line of the trailer
    section and treat the rest as a new request.  The facts kept: the
    first take ends where the dropped line ends ([a, b) lies in it and
    ends it), the line is not in its trailer view, and the second take
    begins right after it.  The writer is not given. *)
Definition Facts04F (o : hobs) : Prop :=
  exists x1 x2 a b, nth_error (br (hq o)) 0 = Some x1 /\ nth_error (br (hq o)) 1 = Some x2 /\
    fst (bsp x1) <= a < b /\ snd (bsp x1) = b /\ h1tr (bval x1) = Some [] /\ fst (bsp x2) = b.

(** A writer that wrote the first request ending at the dropped line and
    the rest as a second request (the client itself, with that line not
    a trailer field in its own message): safe. *)
Definition o04 : hobs := two_obs qa qa (0, 20) (20, 30).
Theorem w04 : Facts04F o04 /\ HSafe o04.
Proof.
  split.
  - exists ((0, 20), Some 0, qa), ((20, 30), Some 1, qa), 14, 20. repeat split; cbn; try lia; reflexivity.
  - apply hsafe_of_safe.
    + apply (safe_run hok hfull hfinal hfullb hfullb_ok hok_refl); vm_compute; reflexivity.
    + meth.
    + reflexivity.
    + reflexivity.
    + excl.
    + excl.
    + nobound.
    + nobound.
    + nocomp.
Qed.

(** The converse: a writer (a forwarder, F-198) whose message keeps the
    rest as part of the first request makes every history with the
    facts a violation. *)
Theorem f04_forwarder o : HWF o -> bwc (hq o) = true -> Facts04F o ->
  (exists y x1, In y (bw (hq o)) /\ nth_error (br (hq o)) 0 = Some x1 /\ fst (bsp y) = fst (bsp x1) /\ snd (bsp x1) < snd (bsp y)) ->
  HViol o.
Proof.
  intros W C _ (y & x1 & Y & X & F & L). apply (same_start_viol o x1 y W C Y (nth_error_In _ _ X) (eq_sym F)). lia.
Qed.

(** PH-54 (F-224, F-225): one side takes the host from the Host field
    and ignores a malformed absolute URI, the other takes it from the
    URI and ignores the Host field.  Kept beside the observation; the
    link: equal hosts give equal target views. *)
Record hostobs := HO { malformed : bool; uri_host : bytes; host_hdr : bytes; host_a : bytes; host_b : bytes }.
Definition Facts54 (o : hobs) (s : hostobs) : Prop :=
  malformed s = true /\ host_a s = host_hdr s /\ host_b s = uri_host s /\ (host_a s = host_b s -> SameTarget o).
Definition s54 : hostobs := HO true (HFUri.B "a") (HFUri.B "a") (HFUri.B "a") (HFUri.B "a").
Theorem w54 : Facts54 pipe s54 /\ HSafe pipe.
Proof. split; [repeat split; intros _; exact (proj1 w_same_target)|exact h1b_pipeline]. Qed.

(** PH-15 (F-205, F-206): the proxy does not take the path as /admin and
    forwards it unchanged; the back end trims the at-sign and serves
    /admin.  Kept beside the observation: the target bytes on both sides
    and each side's route.  The link: the same target bytes give the same
    target view (HCC-X's target identity is a fixed function of the
    parsed target).  Every fact kept, the candidate is safe: the
    divergence lies in the route, which HCC-X does not observe. *)
Record routeobs := RO { tgt_a : bytes; tgt_b : bytes; route_a : bytes; route_b : bytes }.
Definition Facts15 (o : hobs) (s : routeobs) : Prop :=
  tgt_a s = tgt_b s /\ route_a s <> HFUri.B "/admin" /\ route_b s = HFUri.B "/admin" /\ (tgt_a s = tgt_b s -> SameTarget o).
Definition s15 : routeobs := RO (HFUri.B "/@admin") (HFUri.B "/@admin") (HFUri.B "/@admin") (HFUri.B "/admin").
Theorem w15 : Facts15 pipe s15 /\ HSafe pipe.
Proof. split; [split; [reflexivity|split; [discriminate|split; [reflexivity|intros _; exact (proj1 w_same_target)]]]|exact h1b_pipeline]. Qed.

(** PH-53 (F-220 to F-222): the cache takes the whole path as a static
    resource, the application framework serves the path before the last
    segment.  The same kept record; the routes differ while the target
    bytes are the same. *)
Definition Facts53 (o : hobs) (s : routeobs) : Prop :=
  tgt_a s = tgt_b s /\ route_a s = tgt_a s /\ route_b s <> route_a s /\ (tgt_a s = tgt_b s -> SameTarget o).
Definition s53 : routeobs :=
  RO (HFUri.B "/account.php/image.png") (HFUri.B "/account.php/image.png") (HFUri.B "/account.php/image.png") (HFUri.B "/account.php").
Theorem w53 : Facts53 pipe s53 /\ HSafe pipe.
Proof. split; [split; [reflexivity|split; [reflexivity|split; [discriminate|intros _; exact (proj1 w_same_target)]]]|exact h1b_pipeline]. Qed.
