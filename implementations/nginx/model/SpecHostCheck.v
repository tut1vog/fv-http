(** * The Host check of the request line, as a relation (IV42)

    [ngx_http_process_request_line], after a parse that returned NGX_OK:

<<
    if (r->host_start && r->host_end) {
        host.len = r->host_end - r->host_start;
        host.data = r->host_start;
        rc = ngx_http_validate_host(&host, &port, r->pool, 0);
        if (rc == NGX_DECLINED) { ...; ngx_http_finalize_request(r, NGX_HTTP_BAD_REQUEST); break; }
        if (rc == NGX_ERROR) { ngx_http_close_request(r, NGX_HTTP_INTERNAL_SERVER_ERROR); break; }
>>

    (src/http/ngx_http_request.c).  [HostP V s m b]: on the line [s], with
    the parser's pointers in [m], the check lets the request go on
    ([b = true]) or refuses it with 400.  [V] is the answer of the calls
    of [ngx_http_validate_host]: here a parameter, in e2e/HostLink.v read
    off the postcondition of its VST contract.  The relation names neither
    a function that decides a host nor the profile.

    A call that found no memory for the lowercased copy (NGX_ERROR, the
    request is closed with 500) has no answer in [V]: it is not a decision
    about the name.  The same holds for [ngx_http_set_virtual_server],
    which comes after the check. *)
From Stdlib Require Import ZArith List Lia.
From NginxFV Require Import SpecRequestLine.
From NginxFV Require SpecProcessLine SpecProcessLineOk SpecHost.
Import ListNotations.
Open Scope Z_scope.

Module RL := SpecRequestLine.
Module OK := SpecProcessLineOk.

Section HostP.
  (** The answers of [ngx_http_validate_host] on a name, with no copy
      asked for ([alloc = 0]): accepted or declined. *)
  Variable V : list Z -> bool -> Prop.

  Inductive HostP (s : list Z) (m : RL.st) : bool -> Prop :=
  | HpNone : RL.s_hs m = RL.PNull \/ RL.s_he m = RL.PNull -> HostP s m true
  | HpSome hs he b : RL.s_hs m = RL.PAt hs -> RL.s_he m = RL.PAt he ->
      0 <= hs <= he -> he <= SpecProcessLine.blen s ->
      V (SpecProcessLine.seg s hs he) b -> HostP s m b.
End HostP.

(** The contract of the callee: what [V] has to satisfy. *)
Definition HostCheck (V : list Z -> bool -> Prop) : Prop :=
  forall h b, V h b -> b = match SpecHost.host_model h with Some _ => true | None => false end.

(** The callee answers on every segment of the line: memory for the copy
    is found. *)
Definition HostTotal (V : list Z -> bool -> Prop) (s : list Z) : Prop :=
  forall i j, exists b, V (SpecProcessLine.seg s i j) b.

Lemma hostp_mono (V W : list Z -> bool -> Prop) s m b :
  (forall h c, V h c -> W h c) -> HostP V s m b -> HostP W s m b.
Proof. intros I H. destruct H as [H|hs he b H1 H2 R1 R2 H3]; [now apply HpNone|]. eapply HpSome; eauto. Qed.

Lemma hostp_fun V s m b b' : HostCheck V -> HostP V s m b -> HostP V s m b' -> b = b'.
Proof.
  intros C H H'. destruct H as [H|hs he b H1 H2 _ _ H3]; destruct H' as [H'|hs' he' b' H1' H2' _ _ H3']; try congruence;
    try (destruct H; congruence); try (destruct H'; congruence).
  rewrite H1 in H1'. rewrite H2 in H2'. injection H1' as <-. injection H2' as <-. rewrite (C _ _ H3), (C _ _ H3'). reflexivity.
Qed.

(** ** The pointers after NGX_OK *)

Local Ltac unfold_step := unfold step, port_start, port, uri_end, host_start, host, host_end, after_host.

(** [host_start] and [host_end] point into the bytes read so far. *)
Definition Hb (k : Z) (s : st) : Prop :=
  (forall h, s_hs s = PAt h -> 0 <= h <= k) /\ (forall z, s_he s = PAt z -> 0 <= z <= k) /\ s_he s <> PKeep.

Lemma step_hb bs k s c : 0 <= k -> Hb k s ->
  match step bs k s c with RCont s' => Hb (k + 1) s' | RDone s' => Hb k s' | RErr _ _ => True end.
Proof.
  intros K (H1 & H2 & H3). unfold_step.
  destruct (s_q s) eqn:Q;
    repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
    end;
    try exact I; unfold Hb; st_simpl; rewrite ?Q in *;
    (split; [|split]); try discriminate; try exact H3; intros x E;
    try (injection E as <-; lia); try discriminate; try (specialize (H1 x E); lia); try (specialize (H2 x E); lia).
Qed.

Lemma run_hb bs l : forall k s, 0 <= k -> Hb k s ->
  match run bs k l s with
  | OAgain k' s' | ODone k' s' => Hb k' s' /\ k' <= k + Z.of_nat (length l)
  | OErr _ _ => True end.
Proof.
  induction l as [|c l IH]; intros k s K O; cbn [run length]; [split; [exact O|lia]|].
  pose proof (step_hb bs k s c K O) as S.
  destruct (step bs k s c) as [s'|s'|rc s']; [|split; [exact S|lia]|exact I].
  specialize (IH (k + 1) s' ltac:(lia) S). destruct (run bs (k + 1) l s'); try exact I;
    destruct IH as [A B]; (split; [exact A|lia]).
Qed.

(** After NGX_OK on a new request: no host, or a segment of the line. *)
Theorem host_seg s : RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK ->
  let m := RL.r_st (RL.parse s 0 RL.fresh) in
  RL.s_he m = RL.PNull \/
  exists hs he, RL.s_hs m = RL.PAt hs /\ RL.s_he m = RL.PAt he /\ 0 <= hs <= he /\ he <= SpecProcessLine.blen s.
Proof.
  intros Hr. cbv zeta. destruct (OK.ord_ok s 0 Hr) as [O _].
  assert (B : Hb (SpecProcessLine.blen s) (r_st (parse s 0 fresh))).
  { revert Hr. unfold parse. pose proof (run_hb s (skipn (Z.to_nat 0) s) 0 fresh ltac:(lia)) as R.
    assert (F : Hb 0 fresh) by (unfold Hb, fresh; cbn; repeat split; intros; discriminate). specialize (R F).
    change (skipn (Z.to_nat 0) s) with s in *.
    destruct (run s 0 s fresh) as [k m|k m|rc m] eqn:E; cbn [finish r_st r_rc]; [discriminate| |].
    - intros _. destruct R as [(H1 & H2 & H3) L]. unfold SpecProcessLine.blen.
      destruct (s_re m); unfold Hb; st_simpl; (split; [|split]); try exact H3; intros x X;
        first [specialize (H1 x X) | specialize (H2 x X)]; lia.
    - intros X. apply run_err_rc in E. unfold NGX_OK in X. lia. }
  destruct B as (B1 & B2 & B3). destruct (s_he (r_st (parse s 0 fresh))) as [| |z] eqn:Z; [contradiction|left; reflexivity|].
  right. destruct (O z eq_refl) as (h & Hh & L). exists h, z. specialize (B1 h Hh). specialize (B2 z eq_refl).
  repeat split; auto; lia.
Qed.

(** ** On every line the parser accepts, the check answers *)
Theorem hostp_total V s : HostTotal V s -> RL.r_rc (RL.parse s 0 RL.fresh) = RL.NGX_OK ->
  exists b, HostP V s (RL.r_st (RL.parse s 0 RL.fresh)) b.
Proof.
  intros T Hr. destruct (host_seg s Hr) as [N|(hs & he & H1 & H2 & R & L)].
  - exists true. apply HpNone. right. exact N.
  - destruct (T hs he) as [b Hv]. exists b. exact (HpSome V s _ hs he b H1 H2 R L Hv).
Qed.
