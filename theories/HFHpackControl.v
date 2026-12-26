(** RFC 7541 §§4.2, 6.3, 7.1.1. Confirmations before local startup
    are emitted following the first SETTINGS. *)
From Stdlib Require Import List Arith NArith Lia.
From FvHttp Require Import HFOrigin HFH2Control HFH2ControlSync HFH2Compression
  HFHpackTable HFHpack HFHpackLimits HFHpackReplay HFHpackAudit.
Import ListNotations.

Lemma delayed who a trace b :
  path who a trace b -> started a = false -> deferred a > 0 ->
  started b = false /\ deferred b > 0 \/
  exists before ps rest after, trace = before ++ (Advertise ps, Settings ps :: Ack :: rest)::after /\
    Forall (fun e => fst e <> SendOther) before.
Proof.
  induction 1 as [s|s e out t tail u P T IH]; intros F L; [auto|].
  destruct (started t) eqn:E.
  - destruct (first_sent _ _ _ _ _ F P E) as [ps [-> ->]].
    destruct (deferred s) as [|n]; [lia|].
    right. exists [],ps,(repeat Ack n),tail. split; constructor.
  - assert (D : deferred t > 0).
    { inversion P; subst; cbn [publish started] in E; try discriminate.
      all: cbn [adopt confirm deferred]; try rewrite F; lia. }
    destruct (IH eq_refl D) as [N|(before & ps & rest & after & -> & A)]; [auto|].
    right. exists ((e,out)::before),ps,rest,after. split; [reflexivity|].
    constructor; [cbn; intro V; subst e; inversion P; congruence|exact A].
Qed.

Theorem startup_ack who s ps writes t trace u out v k c es d w fs x r :
  started s = false ->
  progress who s (Incoming (Settings ps)) writes t ->
  path who t trace u -> progress who u SendOther out v ->
  send c (confirmed_event t k :: es) d w fs x r ->
  k <> capacity (current c) ->
  writes = [] /\
  (exists before params tail after,
    trace = before ++ (Advertise params,Settings params :: Ack :: tail)::after /\
    Forall (fun e => fst e <> SendOther) before) /\
  exists n, starts_with arbitrary d x n.
Proof.
  intros F P T W S K. destruct (proj2 (proj2 (settings_now _ _ _ _ _ P)) F) as [A D].
  split; [exact A|]. split.
  - assert (B : started t = false) by (inversion P; subst; exact F).
    destruct (delayed _ _ _ _ T B ltac:(lia)) as [[N _]|R]; [inversion W; congruence|exact R].
  - eapply next_sent_block with (event := confirmed_event t k); [exact S|now left|exact K].
Qed.

Theorem confirmed_limit who p s :
  reachable who p s -> ceiling (decoder s) = limit (confirmed (control s)).
Proof. intros H. exact (proj1 (HFH2Compression.invariant _ _ _ H)). Qed.

(** Unknown origins do not obtain another principal's private entries.
    A relay may use per-client principals instead of URI origins. *)
Definition access (labels : list (option HFOrigin.origin)) u i :=
  may_use permitted labels (origin_of u) i.
Theorem distinct_sources labels u v i owner :
  ~ SameOrigin u v -> (62 <= i)%N ->
  nth_error labels (N.to_nat (i-62)) = Some owner ->
  access labels u i -> access labels v i -> owner = None.
Proof.
  intros N L E [A|[_ [a [P X]]]] [B|[_ [b [Q Y]]]]; try lia.
  rewrite E in P,Q. injection P as <-. injection Q as <-.
  unfold permitted in *. destruct owner as [o|]; [|reflexivity].
  exfalso. apply N. exists o. split; intuition congruence.
Qed.
