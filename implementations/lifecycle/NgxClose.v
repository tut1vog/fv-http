(** * IV631 to IV640: why nginx makes no response behind one that says "close"

    [NgxRespGen] has the responses and their objects.  It does not say how
    what a response announces is tied to what becomes of the connection:
    that was IV-O404.  In nginx 1.31.10 both come from one bit of the
    request object, [r->keepalive] (IV-O406, read in the source):

    - [ngx_http_create_request] makes the object with every field zero;
    - [ngx_http_handler], once for a request ([r->internal] is not set
      then), gives the bit its value, by the version and "Connection" of
      the request.  An internal redirect, a named location and a subrequest
      come with [r->internal] set and do not;
    - from there on the code only ever clears it: [ngx_http_core_module]
      ([keepalive_timeout], [keepalive_requests], [keepalive_time], ...),
      special responses, a body without a length, a worker that ends, an
      upstream that breaks off;
    - [ngx_http_header_filter] writes "Connection: close" if the bit is
      clear, and "keep-alive" if it is set;
    - [ngx_http_finalize_connection] calls [ngx_http_set_keepalive], which
      frees the object and lets the next request in, only if the bit is
      set.  It may be set and the connection end all the same.

    [crun s k a]: a run of [NgxRespGen.nstep], unchanged, with the bit [k]
    beside it.  [a] is a record of the past: for each response the bit at
    the time its header was made.  No step looks at [a], nor at what a
    response before announced.

    [crules]: the three facts can be switched off, one by one
    ([HccCloseWit]):
    - [c_head]: the header says what the bit is;
    - [c_down]: the bit is given a value once, then only cleared;
    - [c_use]: the connection goes on only with the bit set.

    [A i b t]: [t] is a response that a handler may make for request [i]
    when the bit is [b]; the texts are in [HccClose].

    Results:
    - [crun_n]: such a run is one of [nrun]; so all of [NgxRespGen] holds;
    - [ann_says]: with [c_head], response [i] was made under bit [i] of [a];
    - [ngx_last] (IV638): with [c_down] and [c_use], a response made with
      the bit clear is the last one of the connection.
    Not claimed: that the connection goes on if the bit is set, that it is
    closed at once if not, or that a response is ever made.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
From IVLife Require Import NgxRespGen.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Record crules := CRules { c_head : bool; c_down : bool; c_use : bool }.
Definition as_read : crules := CRules true true true.

Lemma nstep_more g n (T T' : nat -> bytes -> Prop) s s' : (forall i t, T i t -> T' i t) -> nstep g n T s s' -> nstep g n T' s s'.
Proof. intros M S. destruct S; try (econstructor; eassumption). eapply NHead; try eassumption. apply M. eassumption. Qed.
Lemma nrun_more g n (T T' : nat -> bytes -> Prop) s : (forall i t, T i t -> T' i t) -> nrun g n T s -> nrun g n T' s.
Proof. intros M. induction 1 as [|s s' _ IH S]; [constructor|exact (NRS _ _ _ _ _ IH (nstep_more _ _ _ _ _ _ M S))]. Qed.

Section RUN.
Variables (v : crules) (greq : nat) (A : nat -> bool -> bytes -> Prop).
(** What may be made under the bit [k]. *)
Definition Under (k : bool) (i : nat) (t : bytes) : Prop := exists b, A i b t /\ (c_head v = true -> b = k).

Inductive crun : nst -> bool -> list bool -> Prop :=
| CR0 : crun ns0 false []
| CRS s k a s' k' : crun s k a -> nstep ngx greq (Under k) s s' ->
    (* the object is freed and the connection goes on *)
    (c_use v = true -> n_obj s <> None -> n_obj s' = None -> k = true) ->
    (* ngx_http_handler gives the value; otherwise it stays with its object, or is cleared *)
    (c_down v = true -> k' = true -> (k = true /\ n_obj s' = n_obj s) \/ (n_hand s = false /\ n_hand s' = true)) ->
    crun s' k' (if length (n_gen s') =? length (n_gen s) then a else a ++ [k]).

Theorem crun_n s k a : crun s k a -> nrun ngx greq (fun i t => exists b, A i b t) s.
Proof. induction 1 as [|s k a s' k' _ IH S _ _]; [constructor|]. apply (NRS _ _ _ _ _ IH). refine (nstep_more _ _ _ _ _ _ _ S). intros i t (b & X & _). exists b. exact X. Qed.

(** The records go together. *)
Lemma gen_grows s s' T : nstep ngx greq T s s' -> n_gen s' = n_gen s \/ exists sid i t, n_gen s' = n_gen s ++ [(sid, t)] /\ n_obj s = Some sid /\ nth_error (n_own s) i = Some sid /\ T i t.
Proof. destruct 1; try (left; reflexivity). right. exists sid, i, (h ++ b). auto. Qed.
Lemma len_same (l : list (nat * bytes)) x : (length (l ++ [x]) =? length l) = false.
Proof. apply Nat.eqb_neq. rewrite length_app. cbn. lia. Qed.
Theorem ann_len s k a : crun s k a -> length a = length (n_gen s).
Proof.
  induction 1 as [|s k a s' k' _ IH S _ _]; [reflexivity|]. destruct (gen_grows _ _ _ S) as [E|(sid & i & t & E & _)]; rewrite E.
  - rewrite Nat.eqb_refl. exact IH.
  - rewrite len_same, !length_app, IH. reflexivity.
Qed.
(** The number of a response is that of its object ([gen_source]). *)
Lemma number_at s k a s' : crun s k a -> nstep ngx greq (Under k) s s' -> forall sid i t, n_gen s' = n_gen s ++ [(sid, t)] -> nth_error (n_own s) i = Some sid -> i = length (n_gen s).
Proof.
  intros R S sid i t G Ei. assert (R' : nrun ngx greq (fun i t => exists b, A i b t) s') by (apply (NRS _ _ _ _ _ (crun_n _ _ _ R)); refine (nstep_more _ _ _ _ _ _ _ S); intros i0 t0 (b & X & _); exists b; exact X).
  assert (Q : nth_error (n_gen s') (length (n_gen s)) = Some (sid, t)) by (rewrite G, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (gen_source _ _ _ _ _ _ R' Q) as (_ & _ & U & _). apply U. destruct S; cbn [n_own n_gen] in *; try exact Ei; apply (f_equal (@length _)) in G; rewrite length_app in G; cbn in G; lia.
Qed.
(** *** IV635: the header is made under the bit *)
Theorem ann_says s k a i sid t : crun s k a -> nth_error (n_gen s) i = Some (sid, t) -> exists k0 b, nth_error a i = Some k0 /\ A i b t /\ (c_head v = true -> b = k0).
Proof.
  intros R. induction R as [|s k a s' k' R IH S U D]; intros E; [destruct i; discriminate E|]. pose proof (ann_len _ _ _ R) as La. destruct (gen_grows _ _ _ S) as [G|(sid' & i' & t' & G & Eo & Ei & Ut)]; rewrite G in *.
  - rewrite Nat.eqb_refl. exact (IH E).
  - rewrite len_same. apply snoc_at in E as [E|(-> & X)].
    + destruct (IH E) as (k0 & b & X & Y). exists k0, b. split; [|exact Y]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact X.
    + injection X as -> ->. destruct Ut as (b & Ab & Hb). exists k, b. split; [rewrite <- La, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [|exact Hb].
      replace (length (n_gen s)) with i'; [exact Ab|]. exact (number_at s k a s' R S sid' i' t' G Ei).
Qed.

(** *** IV637, IV638: nothing behind a response made with the bit clear

    Its object stays in place: to be freed for a next request the bit must
    be set, and nothing sets it again. *)
Lemma last_state s k a i : c_down v = true -> c_use v = true -> crun s k a -> nth_error a i = Some false -> S i = length a /\ n_obj s <> None /\ n_hand s = true /\ n_sent s = true /\ k = false.
Proof.
  intros V1 V2 R. revert i. induction R as [|s k a s' k' R IH St U D]; intros i E; [destruct i; discriminate E|]. specialize (U V2). specialize (D V1).
  assert (Dn : n_hand s = true -> k = false -> k' = false) by (intros Hh ->; destruct k'; [destruct (D eq_refl) as [(X & _)|(X & _)]; congruence|reflexivity]).
  destruct St; cbn [n_gen n_obj n_hand n_sent] in *; rewrite ?Nat.eqb_refl, ?len_same in *; try (destruct (IH i E) as (L & Ob & Ha & Se & Kf)); try congruence.
  all: try (repeat split; auto; discriminate).
  all: try (rewrite (U ltac:(congruence) eq_refl) in Kf; discriminate Kf).
  apply snoc_at in E as [E|(-> & Kf)]; [destruct (IH i E) as (_ & _ & _ & Se & _); rewrite (H4 eq_refl) in Se; discriminate Se|]. split; [rewrite length_app; cbn; lia|]. repeat split; auto; discriminate.
Qed.
Theorem ngx_last s k a i : c_down v = true -> c_use v = true -> crun s k a -> nth_error a i = Some false -> S i = length (n_gen s).
Proof. intros V1 V2 R E. rewrite <- (ann_len _ _ _ R). exact (proj1 (last_state _ _ _ _ V1 V2 R E)). Qed.
End RUN.
