(** * IV592 to IV598: how nginx comes to make a response

    [IVNgxCaller] follows a request up to its end and stops there: its state
    has [r->keepalive], but no response.  This file has what the code of
    nginx 1.31.10 keeps of a response between two requests of one
    connection, written by reading it (IV-O400, IV-O401):

    - [n_obj]: the request object, [c->data].  Its identity is its address;
      as for HAProxy's streams the model never uses one again, which is more
      than addresses give.  An object is made by [ngx_http_create_request],
      with every field zero, and there is one at a time;
    - [n_hand]: [ngx_http_handler] was called for it;
    - [n_left]: its body was not read or discarded to its end
      ([r->discard_body], [r->reading_body], and [r->count] above 1);
    - [n_sent]: [r->header_sent];
    - [n_rest]: what the handler has still to pass of the response whose
      header it sent;
    - [n_out]: [r->out], passed and not taken by the kernel
      ([r->buffered], [c->buffered]);
    - [n_over]: the connection is given up.

    [n_wire] is what the kernel took.  [n_own], [n_acc], [n_gen] are records
    of the past: the objects made, those whose request was read to its end,
    and the responses begun, each with the object it was begun for.  [n_own] is used to
    keep names fresh, and [length n_acc] to stop at the requests of the
    execution.

    Where a number comes from (IV-F151).  [NHead] does have one: the [i]
    with [nth_error (n_own s) i = Some sid], that is, the place of the
    object among the objects made, looked up by its identity.  It is used
    for one thing, to say which text the handler may make, [T i u].  The
    step does not take the number of requests accepted, nor of responses
    begun, and does not compare [i] with them.  That the three numbers are
    the same is proved ([gen_source], [gen_order]).  That object [i] holds
    the [i]-th request of the caller's execution is not proved: it is
    IV-O401b.

    [greq n]: [n] is how many requests the caller's execution accepts.
    [T i u]: [u] is a response that a handler may make for request [i]; the
    text itself is in [NgxRespText].

    [grules]: four conditions that can be switched off:
    - [g_once]: a second header is not sent ([ngx_http_send_header],
      [ngx_http_header_filter] on [r->header_sent]);
    - [g_drain]: the connection goes on only when [r->out] is empty
      ([ngx_http_finalize_request] on [r->buffered], [c->buffered]);
    - [g_full]: and only when the handler has passed a whole response.
      The code does NOT test this: it is what a content handler owes
      (IV-O400);
    - [g_wait]: the header is sent only behind the end of the request's
      body.  The code does not do this in general: a static file or
      "return" answers while the body is still being discarded.  It is a
      restriction of the domain (IV-O402).
    That the object goes only when its body is at its end
    ([ngx_http_finalize_connection] on [r->count]) is in the step [NKeep].

    Results, for every run with all four:
    - [gen_source] (IV596): each response begun has one object, and response
      [i] has the object of request [i];
    - [gen_order] (IV597): so the responses are for the first requests, one
      for each, in order; a request without one may remain;
    - [gen_step] (IV595): a response is begun only for a request that has
      been accepted, and it is the next one;
    - [gen_bound] (IV598): never more responses than accepted requests;
      [gen_bound_early]: without [g_wait], at most one more;
    - [gen_octets]: the octets taken by the kernel begin the texts, one
      behind the other.

    Nothing says that a response is ever made.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Record grules := GRules { g_once : bool; g_drain : bool; g_full : bool; g_wait : bool }.
Definition ngx : grules := GRules true true true true.

Record nst := Nst {
  (* what the program holds *)
  n_obj : option nat; n_hand : bool; n_left : bool; n_sent : bool;
  n_rest : bytes; n_out : bytes; n_over : bool;
  (* records of the past *)
  n_wire : bytes; n_own : list nat; n_acc : list nat; n_gen : list (nat * bytes) }.
Definition ns0 : nst := Nst None false false false [] [] false [] [] [] [].

Section RUN.
Variables (u : grules) (greq : nat) (T : nat -> bytes -> Prop).

Inductive nstep : nst -> nst -> Prop :=
(* ngx_http_create_request *)
| NNew s sid : n_over s = false -> n_obj s = None -> ~ In sid (n_own s) ->
    nstep s (Nst (Some sid) false true false [] (n_out s) false (n_wire s) (n_own s ++ [sid]) (n_acc s) (n_gen s))
(* ngx_http_process_request calls ngx_http_handler *)
| NHand s sid : n_over s = false -> n_obj s = Some sid -> n_hand s = false ->
    nstep s (Nst (Some sid) true (n_left s) (n_sent s) (n_rest s) (n_out s) false (n_wire s) (n_own s) (n_acc s) (n_gen s))
(* the body is at its end: the caller accepts *)
| NBody s sid : n_over s = false -> n_obj s = Some sid -> n_hand s = true -> n_left s = true -> length (n_acc s) < greq ->
    nstep s (Nst (Some sid) true false (n_sent s) (n_rest s) (n_out s) false (n_wire s) (n_own s) (n_acc s ++ [sid]) (n_gen s))
(* ngx_http_header_filter; what is behind the header comes with [NPass] *)
| NHead s sid i h b : n_over s = false -> n_obj s = Some sid -> n_hand s = true -> n_rest s = [] -> h <> [] ->
    (g_once u = true -> n_sent s = false) -> (g_wait u = true -> n_left s = false) -> nth_error (n_own s) i = Some sid -> T i (h ++ b) ->
    nstep s (Nst (Some sid) true (n_left s) true b (n_out s ++ h) false (n_wire s) (n_own s) (n_acc s) (n_gen s ++ [(sid, h ++ b)]))
(* ngx_http_output_filter *)
| NPass s sid a b : n_over s = false -> n_obj s = Some sid -> n_rest s = a ++ b -> a <> [] ->
    nstep s (Nst (Some sid) (n_hand s) (n_left s) (n_sent s) b (n_out s ++ a) false (n_wire s) (n_own s) (n_acc s) (n_gen s))
(* ngx_http_write_filter, c->send_chain *)
| NSend s a b : n_over s = false -> n_out s = a ++ b -> a <> [] ->
    nstep s (Nst (n_obj s) (n_hand s) (n_left s) (n_sent s) (n_rest s) b false (n_wire s ++ a) (n_own s) (n_acc s) (n_gen s))
(* ngx_http_finalize_connection, ngx_http_set_keepalive: the object is freed *)
| NKeep s sid : n_over s = false -> n_obj s = Some sid -> n_hand s = true -> n_left s = false ->
    (g_drain u = true -> n_out s = []) -> (g_full u = true -> n_sent s = true /\ n_rest s = []) ->
    nstep s (Nst None false false false [] [] false (n_wire s) (n_own s) (n_acc s) (n_gen s))
(* any end of the connection, also in the middle of a response *)
| NClose s : n_over s = false ->
    nstep s (Nst (n_obj s) (n_hand s) (n_left s) (n_sent s) (n_rest s) (n_out s) true (n_wire s) (n_own s) (n_acc s) (n_gen s)).
Inductive nrun : nst -> Prop :=
| NR0 : nrun ns0
| NRS s s' : nrun s -> nstep s s' -> nrun s'.

(** ** Objects *)
Record Objs (s : nst) : Prop := mkObjs {
  oj_once : NoDup (n_own s);
  oj_cur : forall sid, n_obj s = Some sid -> exists l, n_own s = l ++ [sid];
  oj_acc : n_acc s = firstn (length (n_acc s)) (n_own s);
  oj_len : length (n_own s) = length (n_acc s) + match n_obj s with Some _ => if n_left s then 1 else 0 | None => 0 end;
  oj_max : length (n_acc s) <= greq }.
Lemma snoc_at {S : Type} (l : list S) x i y : nth_error (l ++ [x]) i = Some y -> nth_error l i = Some y \/ i = length l /\ y = x.
Proof.
  intros E. destruct (Nat.lt_ge_cases i (length l)) as [L|L]; [rewrite nth_error_app1 in E by exact L; auto|]. right.
  rewrite nth_error_app2 in E by exact L. destruct (i - length l) as [|d] eqn:D; [|destruct d; discriminate E]. injection E as ->. split; [lia|reflexivity].
Qed.
Lemma front_app {S : Type} (l : list S) x n : n <= length l -> firstn n (l ++ [x]) = firstn n l.
Proof. intros L. rewrite firstn_app. replace (n - length l) with 0 by lia. apply app_nil_r. Qed.
Lemma front_next {S : Type} (a l : list S) x : a = firstn (length a) (l ++ [x]) -> length (l ++ [x]) = length a + 1 -> a ++ [x] = firstn (length (a ++ [x])) (l ++ [x]).
Proof.
  intros E L. rewrite !length_app in *. cbn [length] in *. assert (La : length a = length l) by lia. rewrite La in *. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r in E. subst a.
  symmetry. apply firstn_all2. rewrite length_app. cbn. lia.
Qed.
Lemma fresh_snoc (l : list nat) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof. intros N I. apply NoDup_rev in N. rewrite <- (rev_involutive (l ++ [x])), rev_app_distr. apply NoDup_rev. cbn. constructor; [rewrite <- in_rev; exact I|exact N]. Qed.
Theorem objs s : nrun s -> Objs s.
Proof.
  induction 1 as [|s s' _ [O C A L M] S]; [split; cbn; try discriminate; try constructor; lia|].
  destruct S; split; cbn [n_own n_obj n_acc n_left] in *; rewrite ?H0, ?H2 in *; try assumption; try discriminate; try lia.
  - exact (fresh_snoc _ _ O H1).
  - intros j E. injection E as <-. exists (n_own s). reflexivity.
  - rewrite front_app by lia. exact A.
  - rewrite length_app. cbn. lia.
  - destruct (C sid eq_refl) as (l & E). rewrite E in *. exact (front_next _ _ _ A L).
  - rewrite length_app. cbn. lia.
  - rewrite length_app. cbn. lia.
Qed.

(** The number of the object at work. *)
Lemma cur_number s sid i : Objs s -> n_obj s = Some sid -> nth_error (n_own s) i = Some sid -> S i = length (n_own s).
Proof.
  intros [O C _ _ _] E Ei. destruct (C _ E) as (l & El). rewrite El in *. rewrite length_app. cbn. enough (i = length l) by lia.
  apply (proj1 (NoDup_nth_error _) O); [apply nth_error_Some; congruence|]. rewrite Ei, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.

(** ** Responses *)
Record Gens (s : nst) : Prop := mkGens {
  ge_obj : map fst (n_gen s) = firstn (length (n_gen s)) (n_own s);
  ge_len : length (n_own s) = length (n_gen s) + match n_obj s with Some _ => if n_sent s then 0 else 1 | None => 0 end;
  ge_idle : n_obj s = None \/ n_sent s = false -> n_rest s = [] /\ n_out s = [];
  ge_hand : n_obj s <> None -> n_sent s = true -> n_hand s = true;
  ge_text : forall i x, nth_error (n_gen s) i = Some x -> T i (snd x);
  ge_octs : concat (map snd (n_gen s)) = n_wire s ++ n_out s ++ n_rest s }.
Theorem gens s : g_once u = true -> g_drain u = true -> g_full u = true -> nrun s -> Gens s.
Proof.
  intros U1 U2 U3. induction 1 as [|s s' R [Ob L I Hd Tx Oc] S].
  { split; cbn; auto; try discriminate. intros [|i]; discriminate. }
  pose proof (objs s R) as Oj. destruct S; split; cbn [n_own n_obj n_gen n_sent n_rest n_out n_wire n_hand] in *; rewrite ?H0 in *; try assumption; try discriminate; try tauto; try congruence.
  - rewrite front_app by lia. exact Ob.
  - rewrite length_app. cbn. lia.
  - destruct (I (or_introl eq_refl)) as (E & _). rewrite E in Oc. exact Oc.
  - rewrite (H4 U1) in L. destruct (oj_cur _ Oj sid H0) as (l & El). rewrite map_app, length_app. cbn [map fst length].
    replace (length (n_gen s) + 1) with (length (map fst (n_gen s) ++ [sid])) by (rewrite length_app, length_map; reflexivity). rewrite El in *. apply front_next; rewrite length_map; [exact Ob|lia].
  - rewrite (H4 U1) in L. rewrite length_app. cbn. lia.
  - intros [E|E]; discriminate E.
  - intros j x E. apply snoc_at in E as [E|(-> & ->)]; [exact (Tx j x E)|]. pose proof (cur_number _ _ _ Oj H0 H6) as N. rewrite (H4 U1) in L. replace (length (n_gen s)) with i by lia. exact H7.
  - rewrite map_app, concat_app, Oc, H2. cbn. rewrite !app_nil_r, <- !app_assoc. reflexivity.
  - intros [E|E]; [discriminate E|]. destruct (I (or_intror E)) as (Z & _). rewrite Z in H1. symmetry in H1. apply app_eq_nil in H1 as (Z1 & _). contradiction.
  - rewrite Oc, H1, <- !app_assoc. reflexivity.
  - intros E. destruct (I E) as (_ & Z). apply app_eq_nil in Z as (Z1 & _). contradiction.
  - rewrite Oc, <- !app_assoc. reflexivity.
  - destruct (H4 U3) as (E & _). rewrite E in L. exact L.
  - rewrite Oc, (H3 U2), (proj2 (H4 U3)). reflexivity.
Qed.
End RUN.

Section CODE.
Variables (greq : nat) (T : nat -> bytes -> Prop).
Local Abbreviation run := (nrun ngx greq T).

(** A header behind the body's end only. *)
Lemma sent_after s : run s -> n_obj s <> None -> n_sent s = true -> n_left s = false.
Proof.
  induction 1 as [|s s' R IH S]; [intros E; destruct (E eq_refl)|]. destruct S; cbn [n_obj n_sent n_left] in *; intros E1 E2; try discriminate; try congruence.
  - apply IH; congruence.
  - exact (H5 eq_refl).
  - apply IH; congruence.
  - apply IH; assumption.
  - apply IH; assumption.
Qed.

(** *** IV598 *)
Theorem gen_bound s : run s -> length (n_gen s) <= length (n_acc s) /\ length (n_acc s) <= greq.
Proof.
  intros R. pose proof (objs _ _ _ _ R) as [_ _ _ L M]. pose proof (gens ngx _ _ s eq_refl eq_refl eq_refl R) as [_ L' _ _ _ _]. split; [|exact M].
  pose proof (sent_after s R) as Z. destruct (n_obj s); [|lia]. destruct (n_sent s); [rewrite (Z ltac:(discriminate) eq_refl) in L|]; destruct (n_left s); lia.
Qed.
(** *** IV596: one object for each response, and it is the one that read
    the request of the same number *)
Theorem gen_source s i sid t : run s -> nth_error (n_gen s) i = Some (sid, t) ->
  nth_error (n_own s) i = Some sid /\ nth_error (n_acc s) i = Some sid /\ (forall j, nth_error (n_own s) j = Some sid -> j = i) /\ (forall j t', nth_error (n_gen s) j = Some (sid, t') -> j = i /\ t' = t) /\ T i t.
Proof.
  intros R E. pose proof (objs _ _ _ _ R) as [O _ A _ _]. pose proof (gens ngx _ _ s eq_refl eq_refl eq_refl R) as [Ob _ _ _ Tx _]. destruct (gen_bound s R) as (B & _).
  assert (At : forall j y, nth_error (n_gen s) j = Some y -> nth_error (n_own s) j = Some (fst y)).
  { intros j y Ej. assert (Lj : j < length (n_gen s)) by (apply nth_error_Some; congruence). apply (map_nth_error fst) in Ej. rewrite Ob, nth_error_firstn in Ej. apply Nat.ltb_lt in Lj. rewrite Lj in Ej. exact Ej. }
  pose proof (At _ _ E) as Eo. cbn [fst] in Eo. assert (Li : i < length (n_gen s)) by (apply nth_error_Some; congruence). split; [exact Eo|]. split.
  { rewrite A, nth_error_firstn. destruct (Nat.ltb_spec i (length (n_acc s))); [exact Eo|lia]. }
  assert (U : forall j, nth_error (n_own s) j = Some sid -> j = i) by (intros j Ej; apply (proj1 (NoDup_nth_error _) O); [apply nth_error_Some; congruence|congruence]).
  split; [exact U|]. split; [|exact (Tx _ _ E)]. intros j t' Ej. pose proof (U j (At _ _ Ej)) as ->. split; [reflexivity|congruence].
Qed.
(** *** IV597 *)
Theorem gen_order s : run s -> map fst (n_gen s) = firstn (length (n_gen s)) (n_own s) /\ map fst (n_gen s) = firstn (length (n_gen s)) (n_acc s).
Proof.
  intros R. pose proof (gens ngx _ _ s eq_refl eq_refl eq_refl R) as [Ob _ _ _ _ _]. split; [exact Ob|]. destruct (gen_bound s R) as (B & _). pose proof (oj_acc _ _ (objs _ _ _ _ R)) as A.
  rewrite A, firstn_firstn, Nat.min_l by exact B. exact Ob.
Qed.
(** *** IV595: step by step, not only at the end *)
Theorem gen_step s s' : run s -> nstep ngx greq T s s' -> n_gen s' = n_gen s \/
  exists sid t, n_gen s' = n_gen s ++ [(sid, t)] /\ n_obj s = Some sid /\ nth_error (n_acc s) (length (n_gen s)) = Some sid /\ T (length (n_gen s)) t.
Proof.
  intros R S. pose proof (NRS _ _ _ _ _ R S) as R'. destruct S as [| | |s sid i h b| | | |]; try (left; reflexivity). right. exists sid, (h ++ b). split; [reflexivity|]. split; [assumption|].
  destruct (gen_source _ (length (n_gen s)) sid (h ++ b) R' ltac:(cbn [n_gen]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)) as (_ & A & _ & _ & X). exact (conj A X).
Qed.
(** *** The octets *)
Theorem gen_octets s : run s -> concat (map snd (n_gen s)) = n_wire s ++ n_out s ++ n_rest s.
Proof. intros R. exact (ge_octs _ _ (gens ngx _ _ s eq_refl eq_refl eq_refl R)). Qed.
End CODE.

(** Without [g_wait]: the one response more is that of the object at work. *)
Theorem gen_bound_early greq T s : nrun (GRules true true true false) greq T s -> length (n_gen s) <= S (length (n_acc s)).
Proof.
  intros R. pose proof (objs _ _ _ _ R) as [_ _ _ L _]. pose proof (gens (GRules true true true false) _ _ s eq_refl eq_refl eq_refl R) as [_ L' _ _ _ _]. destruct (n_obj s), (n_left s), (n_sent s); lia.
Qed.
