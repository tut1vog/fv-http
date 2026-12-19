(** * ngx_http_process_request_line: what it relies on after NGX_OK

    No C here.  Two invariants of [SpecRequestLine.step], for a request that
    starts as nginx starts it:
    - [Nest]: [schema_end] is set only after [schema_start], [host_end] only
      after [host_start].  ngx_http_process_request_line computes
      [host_end - host_start] and [schema_end - schema_start] when the
      second pointer is set, and ngx_http_alloc_large_header_buffer
      relocates [schema_end] ([host_end]) only when [schema_start]
      ([host_start]) is set ([nest_ok], [reach_nest]).
    - [U]: [args_start] is the byte after a [?] of the URI, and the URI
      starts with [/], or with [?] when [empty_path_in_uri] is set
      ([uri_ok]).  ngx_http_process_request_uri relies on both
      (nginx/ngx_http_process_request_uri-ideal-exten-dots, its contract's
      [args_pre] and first byte); ngx_http_parse_request_line's ideal does
      not state them. *)

From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require Import SpecRequestLine SpecProcessLine.
From NginxFV Require SpecRequestLineProps.
Import ListNotations.
Open Scope Z_scope.

Module P := SpecRequestLineProps.

Local Ltac unfold_step := unfold step, port_start, port, uri_end, host_start, host, host_end, after_host.

(** ** Nesting of the scheme and host pointers *)

Definition hostin (q : sst) : bool :=
  match q with QHost | QHostEnd | QIpLit | QPortStart | QPort => true | _ => false end.

Definition Nest (s : st) : Prop :=
  (s_se s <> PNull -> s_ss s <> PNull) /\ (s_he s <> PNull -> s_hs s <> PNull) /\
  (s_q s = QSchema -> s_ss s <> PNull) /\ (hostin (s_q s) = true -> s_hs s <> PNull) /\
  s_ss s <> PKeep /\ s_hs s <> PKeep.

Lemma step_nest bs k s c :
  Nest s -> match step bs k s c with RCont s' | RDone s' => Nest s' | RErr _ _ => True end.
Proof.
  intros (N1 & N2 & N3 & N4 & N5 & N6). unfold_step.
  destruct (s_q s) eqn:Q;
    repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
    end;
    try exact I; unfold Nest; st_simpl; rewrite ?Q in *;
    repeat split; auto; try discriminate; intros;
    try (apply N4; reflexivity); try (apply N3; reflexivity);
    try (match goal with |- context [if ?b then _ else _] => destruct b end; discriminate);
    try discriminate.
Qed.

Lemma run_nest bs l : forall k s, Nest s ->
  match run bs k l s with OAgain _ s' | ODone _ s' => Nest s' | OErr _ _ => True end.
Proof.
  induction l as [|c l IH]; intros k s N; simpl; [exact N|].
  pose proof (step_nest bs k s c N) as S.
  destruct (step bs k s c); [exact (IH _ _ S) | exact S | exact I].
Qed.

Lemma nest_fresh x : notkeep x -> Nest (fresh_rs x).
Proof. intros _. unfold Nest, fresh_rs, fresh. st_simpl. repeat split; intros; try congruence; discriminate. Qed.

Lemma reach_nest bs p0 x pos m : Reach bs p0 x pos m -> Nest m.
Proof.
  intros (_ & _ & N & E). pose proof (run_nest bs (seg bs p0 pos) p0 (fresh_rs x) (nest_fresh x N)) as R.
  rewrite E in R. exact R.
Qed.

Theorem nest_ok bs p0 : Nest (r_st (parse bs p0 fresh)) \/ r_rc (parse bs p0 fresh) <> NGX_OK.
Proof.
  unfold parse.
  pose proof (run_nest bs (skipn (Z.to_nat p0) bs) p0 fresh (nest_fresh PNull (or_introl eq_refl))) as R.
  destruct (run bs p0 (skipn (Z.to_nat p0) bs) fresh) as [k s|k s|rc s] eqn:E0; cbn [finish r_st r_rc].
  - right. discriminate.
  - left. destruct R as (N1 & N2 & N3 & N4 & N5 & N6).
    destruct (s_re s); unfold Nest; st_simpl; repeat split; auto; intros; discriminate.
  - right. intro E. apply run_err_rc in E0. unfold NGX_OK in E. lia.
Qed.

(** ** Order: host_start <= host_end, schema_start <= schema_end, both
    starts at or before the current byte *)

Definition prehost (q : sst) : bool :=
  match q with
  | QStart | QMethod | QSpUri | QSchema | QSchemaSl | QSchemaSlSl | QSpHost | QHostStart => true
  | _ => false
  end.
Definition preschema (q : sst) : bool :=
  match q with QStart | QMethod | QSpUri | QSchema => true | _ => false end.

Definition Ord (k : Z) (s : st) : Prop :=
  (forall h, s_hs s = PAt h -> h <= k) /\
  (forall z, s_he s = PAt z -> exists h, s_hs s = PAt h /\ h <= z) /\
  (forall a, s_ss s = PAt a -> a <= k) /\
  (forall e, s_se s = PAt e -> exists a, s_ss s = PAt a /\ a <= e) /\
  (prehost (s_q s) = true -> s_he s = PNull) /\
  (preschema (s_q s) = true -> s_se s = PNull).

Lemma step_ord bs k s c :
  Nest s -> Ord k s ->
  match step bs k s c with RCont s' => Ord (k + 1) s' | RDone s' => Ord k s' | RErr _ _ => True end.
Proof.
  intros (N1 & N2 & N3 & N4 & N5 & N6) (O1 & O2 & O3 & O4 & O5 & O6). unfold_step.
  destruct (s_q s) eqn:Q;
    repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
    end;
    try exact I; unfold Ord; st_simpl; rewrite ?Q in *;
    try specialize (O5 eq_refl); try specialize (O6 eq_refl).
  all: repeat split; intros; try reflexivity; try discriminate; try congruence.
  all: try (match goal with H : PAt _ = PAt _ |- _ => injection H as <- end).
  all: try (match goal with H : s_hs ?s = PAt ?h, O1 : forall h, s_hs ?s = PAt h -> _ |- _ => specialize (O1 h H) end).
  all: try (match goal with H : s_ss ?s = PAt ?h, O3 : forall h, s_ss ?s = PAt h -> _ |- _ => specialize (O3 h H) end).
  all: try lia.
  all: try (match goal with H : s_he ?s = PAt ?z, O2 : forall z, s_he ?s = PAt z -> _ |- _ =>
              destruct (O2 z H) as (h0 & Hh0 & Hle); exists h0; split; [exact Hh0 | lia] end).
  all: try (match goal with H : s_se ?s = PAt ?z, O4 : forall z, s_se ?s = PAt z -> _ |- _ =>
              destruct (O4 z H) as (h0 & Hh0 & Hle); exists h0; split; [exact Hh0 | lia] end).
  all: try (eexists; split; [reflexivity | lia]).
  all: try (destruct (s_hs s) as [| |h0] eqn:Eh;
            [exfalso; apply N6; reflexivity
            | exfalso; first [apply N4; reflexivity | apply N2; discriminate | idtac]
            | exists h0; split; [reflexivity | specialize (O1 h0 eq_refl); lia]]).
  all: try (destruct (s_ss s) as [| |h0] eqn:Eh;
            [exfalso; apply N5; reflexivity
            | exfalso; first [apply N3; reflexivity | apply N1; discriminate | idtac]
            | exists h0; split; [reflexivity | specialize (O3 h0 eq_refl); lia]]).
Qed.

Lemma run_ord bs l : forall k s, Nest s -> Ord k s ->
  match run bs k l s with
  | OAgain k' s' => Ord k' s' | ODone k' s' => Ord k' s' | OErr _ _ => True end.
Proof.
  induction l as [|c l IH]; intros k s N O; simpl; [exact O|].
  pose proof (step_ord bs k s c N O) as S. pose proof (step_nest bs k s c N) as S'.
  destruct (step bs k s c); [exact (IH _ _ S' S) | exact S | exact I].
Qed.

Lemma ord_fresh k x : Ord k (fresh_rs x).
Proof. unfold Ord, fresh_rs, fresh. st_simpl. repeat split; intros; try reflexivity; discriminate. Qed.

Lemma reach_ord bs p0 x pos m : Reach bs p0 x pos m -> Ord pos m.
Proof.
  intros (_ & _ & N & E).
  pose proof (run_ord bs (seg bs p0 pos) p0 (fresh_rs x) (nest_fresh x N) (ord_fresh p0 x)) as R.
  rewrite E in R. exact R.
Qed.

Theorem ord_ok bs p0 :
  r_rc (parse bs p0 fresh) = NGX_OK ->
  let f := r_st (parse bs p0 fresh) in
  (forall z, s_he f = PAt z -> exists h, s_hs f = PAt h /\ h <= z) /\
  (forall e, s_se f = PAt e -> exists a, s_ss f = PAt a /\ a <= e).
Proof.
  unfold parse.
  pose proof (run_ord bs (skipn (Z.to_nat p0) bs) p0 fresh (nest_fresh PNull (or_introl eq_refl))
                (ord_fresh p0 PNull)) as R.
  destruct (run bs p0 (skipn (Z.to_nat p0) bs) fresh) as [k s|k s|rc s] eqn:E0; cbn [finish r_st r_rc].
  - discriminate.
  - intros _. destruct R as (O1 & O2 & O3 & O4 & O5 & O6).
    destruct (s_re s); st_simpl; split; auto.
  - intro E. apply run_err_rc in E0. unfold NGX_OK in E. lia.
Qed.


(** The call from a new request whose [request_start] is [x] returns what
    the call from [fresh] returns: the first byte sets [request_start]. *)
Lemma parse_fresh_rs bs p0 x :
  0 <= p0 < blen bs -> parse bs p0 (fresh_rs x) = parse bs p0 fresh.
Proof.
  intro H. unfold parse.
  change fresh with (fresh_rs PNull).
  destruct (skipn (Z.to_nat p0) bs) as [|c l] eqn:E.
  - exfalso. apply (f_equal (@length Z)) in E. rewrite length_skipn in E. simpl in E.
    unfold blen in H. lia.
  - simpl. rewrite !step_start. reflexivity.
Qed.

(** ** The URI after NGX_OK *)

Section Uri.
Variable bs : list Z.
Hypothesis Hbs : bytes_ok bs.
Variable p0 : Z.

Local Notation Bb := (P.B bs).

Definition uriq (q : sst) : bool :=
  match q with QAfterSlash | QCheckUri | QUri => true | _ => false end.

Definition U0 (k : Z) (s : st) : Prop :=
  (forall x, s_as s = PAt x -> exists u, s_us s = PAt u /\ u < x <= k /\ Bb (x - 1) = 63 /\
                                   forall v, s_ue s = PAt v -> x <= v) /\
  (forall u, s_us s = PAt u -> Bb u = (if s_em s then 63 else 47)) /\
  (s_method s = M_CONNECT -> s_as s = PNull /\ s_em s = false).

Definition U (k : Z) (s : st) : Prop := U0 k s /\ (uriq (s_q s) = true -> s_ue s = PNull).

Lemma U_fresh : U p0 fresh.
Proof.
  unfold U, U0, fresh. st_simpl. repeat split; intros; discriminate.
Qed.

Ltac uhyps :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  | H : P.pristine _ |- _ => unfold P.pristine, P.flags_clear in H
  | H : P.ver0 _ |- _ => unfold P.ver0 in H
  end.

Ltac ugoal :=
  unfold U, U0; st_simpl;
  repeat match goal with |- _ /\ _ => split end;
  intros;
  repeat match goal with
  | H : PAt _ = PAt _ |- _ => injection H as <-
  | H : PNull = PAt _ |- _ => discriminate H
  | H : PAt _ = PNull |- _ => discriminate H
  | H : ?p = PAt _, E : ?p = PNull |- _ => rewrite E in H; discriminate H
  end;
  try discriminate; auto.

Lemma step_U k s s' :
  0 <= p0 <= k -> k < P.blen bs -> P.Iall bs p0 k s -> U k s ->
  (step bs k s (Bb k) = RCont s' -> U (k + 1) s') /\ (step bs k s (Bb k) = RDone s' -> U0 k s').
Proof.
  intros Hk Hk' (IA & (_ & IB) & IC & ID) ((U1 & U2 & U3) & U4).
  unfold P.Ia, P.Ic, P.Id in *. split; intro S; revert S; unfold_step;
  destruct (s_q s) eqn:Q; intro S;
    repeat match type of S with
    | context [if ?b then _ else _] => let E := fresh "E" in destruct b eqn:E
    | context [match ?o with Some _ => _ | None => _ end] => let E := fresh "E" in destruct o eqn:E
    end;
    try discriminate S; injection S as <-; st_simpl; zb; uhyps.
  all: ugoal.
  all: repeat match goal with H : s_em ?s = _ |- context [s_em ?s] => rewrite H end; cbn.
  all: try congruence.
  all: try (match goal with Q : s_q ?s = _, H : uriq (s_q ?s) = true |- _ =>
              rewrite Q in H; discriminate end).
  all: try solve [eexists; split; [reflexivity|]; split; [lia|]; split;
                  [match goal with |- Bb ?e = _ => replace e with k by lia end; assumption|];
                  intros v Hv; congruence].
  all: try (match goal with Hx : s_as ?s = PAt ?x, U1 : forall x, s_as ?s = PAt x -> _ |- exists u, _ =>
         destruct (U1 x Hx) as (u0 & Hu1 & Hu2 & Hu3 & Hu4);
         exists u0; split; [assumption|]; split; [lia|]; split; [assumption|];
         let v := fresh "v" in let Hv := fresh "Hv" in intros v Hv;
         first [ apply Hu4; assumption | injection Hv as <-; lia | congruence ] end).
  all: try (match goal with Hu : s_us ?s = PAt ?u, U2 : forall u, s_us ?s = PAt u -> _ |- Bb ?u = _ =>
         rewrite (U2 u Hu); repeat (match goal with H : s_em ?s = _ |- _ => rewrite H end);
         reflexivity end).
  all: try (apply U4; reflexivity).
  all: try assumption.
  all: try (match goal with H6 : P.hostctx _ _ _ ?s, H31 : padd (s_se ?s) 1 = PAt ?u |- Bb ?u = _ =>
         destruct H6 as [C | (y & Hy & _ & _ & Hb)]; [contradiction|];
         rewrite Hy in H31; cbn in H31; injection H31 as <-; exact Hb end).
  all: try (match goal with Hu : s_us ?s = PAt ?u0 |- exists u, s_us ?s = PAt u /\ _ =>
         exists u0; split; [exact Hu|]; split; [lia|]; split;
         [match goal with |- Bb ?e = _ => replace e with k by lia end; assumption|];
         let v := fresh "v" in let Hv := fresh "Hv" in intros v Hv;
         first [ rewrite U4 in Hv by reflexivity; discriminate | congruence ] end).
  all: try (match goal with Hc : s_method ?s = M_CONNECT, U3 : s_method ?s = M_CONNECT -> _ |- _ =>
         destruct (U3 Hc) as [U3a U3b]; first [congruence | rewrite U3b; assumption] end).
Qed.

Lemma step_IU k s s' :
  0 <= k < P.blen bs -> (P.Iall bs p0 k s /\ U k s /\ p0 <= k) ->
  step bs k s (Bb k) = RCont s' -> (P.Iall bs p0 (k + 1) s' /\ U (k + 1) s' /\ p0 <= k + 1).
Proof.
  intros Hk (I & Hu & Hp) S. split; [eapply P.step_Iall; eauto|].
  split; [|lia].
  assert (Hp0 : 0 <= p0) by (destruct I as (_ & (Hp0 & _) & _); lia).
  destruct (step_U k s s') as [H _]; [lia | lia | exact I | exact Hu | exact (H S)].
Qed.

(** After NGX_OK from a new request: [args_start] follows a [?] inside the
    URI, and the URI starts with [/] ([?] with [empty_path_in_uri]). *)
Theorem uri_ok :
  0 <= p0 <= P.blen bs -> r_rc (parse bs p0 fresh) = NGX_OK ->
  let f := r_st (parse bs p0 fresh) in
  (forall x, s_as f = PAt x ->
     exists u v, s_us f = PAt u /\ s_ue f = PAt v /\ u < x <= v /\ Bb (x - 1) = 63) /\
  (forall u, s_us f = PAt u -> Bb u = (if s_em f then 63 else 47)).
Proof.
  intros Hp R f.
  destruct (P.ok_line bs Hbs p0 Hp R) as (k & a & e & u & v & ver & H). cbv zeta in H.
  destruct H as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HU & HV & _).
  subst f. revert R HU HV. unfold parse.
  pose proof (P.run_inv bs (fun k s => P.Iall bs p0 k s /\ U k s /\ p0 <= k) step_IU
                (Z.to_nat (P.blen bs - p0)) p0 fresh eq_refl Hp
                (conj (P.Iall_fresh bs p0 (proj1 Hp)) (conj U_fresh (Z.le_refl p0)))) as RI.
  destruct (run bs p0 (skipn (Z.to_nat p0) bs) fresh) as [k1 s1|k1 s1|rc s1] eqn:E;
    cbn [finish r_rc r_st]; intro R; try discriminate R.
  2: { apply run_err_rc in E. unfold NGX_OK in R. lia. }
  destruct RI as (s0 & Hk & (I & Hu & Hp0) & S).
  destruct (step_U k1 s0 s1) as [_ D]; [lia | lia | exact I | exact Hu |].
  specialize (D S). destruct D as (D1 & D2 & D3).
  intros HU HV.
  assert (G : forall s', s_as s' = s_as s1 -> s_us s' = s_us s1 -> s_ue s' = s_ue s1 ->
            s_em s' = s_em s1 ->
            (forall x, s_as s' = PAt x ->
               exists u v, s_us s' = PAt u /\ s_ue s' = PAt v /\ u < x <= v /\ Bb (x - 1) = 63) /\
            (forall u, s_us s' = PAt u -> Bb u = (if s_em s' then 63 else 47))).
  { intros s' E1 E2 E3 E4. rewrite E1, E2, E3, E4. split.
    - intros x Hx. destruct (D1 x Hx) as (u0 & Hu0 & Hx0 & Hb & Hv).
      destruct (s_ue s1) as [| |v0] eqn:Ev.
      + exfalso. revert HV. destruct (s_re s1); cbn; rewrite Ev; congruence.
      + exfalso. revert HV. destruct (s_re s1); cbn; rewrite Ev; congruence.
      + exists u0, v0. split; [exact Hu0|]. split; [reflexivity|].
        specialize (Hv v0 eq_refl). split; [lia | exact Hb].
    - exact D2. }
  destruct (s_re s1); cbn [set_q set_re s_as s_us s_ue s_em] in *; apply G; reflexivity.
Qed.

End Uri.

(** ** http_protocol.data is before the end of the line

    ngx_http_process_request_line computes
    [request_end - http_protocol.data] when the second pointer is set
    ([hp_ok]: it is not negative). *)

Definition Hpb (k : Z) (s : st) : Prop := forall h, s_hp s = PAt h -> h < k.

Lemma step_hpb bs k s c :
  Hpb k s ->
  match step bs k s c with RCont s' => Hpb (k + 1) s' | RDone s' => Hpb k s' | RErr _ _ => True end.
Proof.
  intros H. unfold_step.
  destruct (s_q s) eqn:Q;
    repeat match goal with
    | |- context [if ?b then _ else _] => destruct b
    | |- context [match ?o with Some _ => _ | None => _ end] => destruct o
    end;
    try exact I; unfold Hpb in *; st_simpl; intros h Hh;
    first [ injection Hh as <-; lia | specialize (H h Hh); lia ].
Qed.

Lemma run_hpb bs l : forall k s, Hpb k s ->
  match run bs k l s with OAgain k' s' | ODone k' s' => Hpb k' s' | OErr _ _ => True end.
Proof.
  induction l as [|c l IH]; intros k s H; simpl; [exact H|].
  pose proof (step_hpb bs k s c H) as S.
  destruct (step bs k s c); [exact (IH _ _ S) | exact S | exact I].
Qed.

(** After NGX_OK from a new request, with the LF that ends the line at
    [k]: [http_protocol.data] is before it. *)
Theorem hp_ok bs p0 :
  r_rc (parse bs p0 fresh) = NGX_OK ->
  forall h k, s_hp (r_st (parse bs p0 fresh)) = PAt h -> r_pos (parse bs p0 fresh) = Some (k + 1) ->
  h < k.
Proof.
  unfold parse.
  assert (H0 : Hpb p0 fresh) by (intros h Hh; discriminate Hh).
  pose proof (run_hpb bs (skipn (Z.to_nat p0) bs) p0 fresh H0) as R.
  destruct (run bs p0 (skipn (Z.to_nat p0) bs) fresh) as [k s|k s|rc s] eqn:E0;
    cbn [finish r_st r_rc r_pos].
  - discriminate.
  - intros _ h k' Hh Hk. injection Hk as Hk. assert (k' = k) by lia. subst k'.
    apply R. revert Hh. destruct (s_re s); st_simpl; auto.
  - intro E. apply run_err_rc in E0. unfold NGX_OK in E. lia.
Qed.
