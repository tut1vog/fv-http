(** * ngx_http_parse_request_line: what an accepted request line looks like

    Properties of the model [SpecRequestLine.parse] for a request that
    starts as nginx starts it ([fresh]: all fields zero,
    [r->method = NGX_HTTP_UNKNOWN]) with [b->pos] at offset [p0].  [B i] is
    the byte at offset [i] of the buffer.

    On NGX_OK ([ok_line]):
    - the method: [request_start .. method_end] are method characters
      ([A-Z], [_], [-]), a space follows, and [r->method] is the value of the
      method they spell ([method_of]), or NGX_HTTP_UNKNOWN.
    - [ok_uri] (the class of CVE-2013-4547): [uri_start < uri_end], both in
      the consumed bytes, and no byte of [uri_start .. uri_end) is a space, a
      control character, NUL or DEL.
    - the version: [http_version] is 9 (no version in the line; then the
      method is GET) or [1000 + minor] with [minor <= 999].
    - [ok_normal]: if none of [complex_uri], [quoted_uri],
      [empty_path_in_uri] is set, the path is in normal form
      ([normal_path]: starts with [/], no [%], [#] or [?], no [//], no
      segment that starts with a dot), [args_start] is the byte after the
      first [?] or NULL, [uri_ext] is where a scan of the path puts it
      ([ext_scan]), there is no [#] in the arguments, and [plus_in_uri] is
      set exactly when the path has a [+].  This is what
      ngx_http_process_request_uri relies on when it skips
      ngx_http_parse_complex_uri.
    [ok_uri] and [ok_normal] are corollaries of [ok_line].
    [ok_connect_port]: on NGX_OK for CONNECT, [host_start .. host_end) is a
    host, a [:] and at least one digit.  At the end:
    the host of an absolute-form or CONNECT request compared with
    ngx_http_validate_host on examples ([host_*]), and what is accepted
    beyond RFC 9112 ([lax_*]). *)

From Stdlib Require Import String Ascii ZArith List Bool Lia.
From NginxFV Require SpecHost.
From NginxFV Require Import SpecRequestLine.
Import ListNotations.
Open Scope Z_scope.

(** ** Bytes of the buffer *)

Definition B (bs : list Z) (i : Z) : Z := nth (Z.to_nat i) bs 0.
Definition blen (bs : list Z) : Z := Z.of_nat (length bs).
(** The bytes [i .. j). *)
Definition sub (bs : list Z) (i j : Z) : list Z :=
  firstn (Z.to_nat (j - i)) (skipn (Z.to_nat i) bs).
(** Every byte in [i .. j) satisfies [P]. *)
Definition allb (P : Z -> bool) (bs : list Z) (i j : Z) : Prop :=
  forall x, i <= x < j -> P (B bs x) = true.

Lemma allb_nil P bs i : allb P bs i i.
Proof. intros x Hx. lia. Qed.

Lemma allb_snoc P bs i j :
  allb P bs i j -> P (B bs j) = true -> allb P bs i (j + 1).
Proof.
  intros H Hj x Hx. destruct (Z.eq_dec x j) as [->|N]; [exact Hj | apply H; lia].
Qed.

Lemma allb_one P bs j : P (B bs j) = true -> allb P bs j (j + 1).
Proof. intro H. apply allb_snoc; [apply allb_nil | exact H]. Qed.

Lemma skipn_nth (l : list Z) (n : nat) :
  (n < length l)%nat -> skipn n l = nth n l 0 :: skipn (S n) l.
Proof.
  revert l. induction n as [|n IH]; intros l H; destruct l as [|a l]; simpl in *; try lia.
  - reflexivity.
  - apply IH. lia.
Qed.

Lemma skipn_B bs k :
  0 <= k < blen bs -> skipn (Z.to_nat k) bs = B bs k :: skipn (Z.to_nat (k + 1)) bs.
Proof.
  intro H. unfold B, blen in *. rewrite (skipn_nth bs (Z.to_nat k)) by lia.
  replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia. reflexivity.
Qed.

Lemma B_range bs k : bytes_ok bs -> 0 <= k < blen bs -> 0 <= B bs k <= 255.
Proof.
  unfold bytes_ok, B, blen. intros H Hk. rewrite Forall_forall in H. apply H.
  apply nth_In. lia.
Qed.

Lemma sub_snoc bs i j :
  0 <= i <= j -> j < blen bs -> sub bs i (j + 1) = sub bs i j ++ [B bs j].
Proof.
  intros Hi Hj. unfold sub.
  replace (Z.to_nat (j + 1 - i)) with (S (Z.to_nat (j - i))) by lia.
  assert (G : forall (l : list Z) (n : nat), (n < length l)%nat ->
              firstn (S n) l = firstn n l ++ [nth n l 0]).
  { induction l as [|a l IH]; intros n Hn; simpl in *; [lia|].
    destruct n as [|n]; [reflexivity|]. simpl. f_equal. apply IH. lia. }
  rewrite G by (rewrite length_skipn; unfold blen in *; lia).
  f_equal. f_equal. unfold B. rewrite nth_skipn. f_equal. lia.
Qed.

Lemma sub_nil bs i : sub bs i i = [].
Proof. unfold sub. rewrite Z.sub_diag. reflexivity. Qed.

Lemma sub_one bs i : 0 <= i < blen bs -> sub bs i (i + 1) = [B bs i].
Proof. intro H. rewrite sub_snoc by lia. rewrite sub_nil. reflexivity. Qed.

(** ** The loop, with an invariant *)

Lemma run_inv bs (I : Z -> st -> Prop) :
  (forall k s s', 0 <= k < blen bs -> I k s -> step bs k s (B bs k) = RCont s' -> I (k + 1) s') ->
  forall (m : nat) k s, m = Z.to_nat (blen bs - k) -> 0 <= k <= blen bs -> I k s ->
  match run bs k (skipn (Z.to_nat k) bs) s with
  | OAgain k' s' => k' = blen bs /\ I k' s'
  | ODone k' s' => exists s1, k <= k' < blen bs /\ I k' s1 /\ step bs k' s1 (B bs k') = RDone s'
  | OErr rc s' =>
      exists k' s1, k <= k' < blen bs /\ I k' s1 /\ step bs k' s1 (B bs k') = RErr rc s'
  end.
Proof.
  intros Hstep. induction m as [|m IH]; intros k s Hm Hk Hi.
  - assert (k = blen bs) by lia. subst k.
    unfold blen. rewrite Nat2Z.id, skipn_all. simpl. auto.
  - rewrite skipn_B by lia. cbn [run].
    destruct (step bs k s (B bs k)) as [s'|s'|rc s'] eqn:S.
    + specialize (IH (k + 1) s' ltac:(lia) ltac:(lia) (Hstep k s s' ltac:(lia) Hi S)).
      destruct (run bs (k + 1) (skipn (Z.to_nat (k + 1)) bs) s') as [k2 s2|k2 s2|rc s2]; auto.
      * destruct IH as (s1 & ? & ?). exists s1. split; [lia | auto].
      * destruct IH as (k' & s1 & ? & ?). exists k', s1. split; [lia | auto].
    + exists s. repeat split; auto; lia.
    + exists k, s. repeat split; auto; lia.
Qed.

(** ** Character classes *)

(** Not a space, not a control character (NUL included), not DEL. *)
Definition uric (c : Z) : bool := (32 <? c) && negb (c =? 127).
Definition is_sp (c : Z) : bool := c =? 32.

Lemma usual_uric c : 0 <= c <= 255 -> is_usual c = true -> uric c = true.
Proof.
  intros H U. rewrite usual_spec in U by auto. unfold unusual, uric in *.
  destruct (Z.ltb_spec c 32), (Z.eqb_spec c 32), (Z.eqb_spec c 127), (Z.ltb_spec 32 c);
    simpl in *; try discriminate; try lia; rewrite ?orb_true_r in U; try discriminate;
    reflexivity.
Qed.

(** A byte that is not "usual" is one of the listed ones. *)
Lemma not_usual c :
  0 <= c <= 255 -> is_usual c = false ->
  c < 32 \/ c = 32 \/ c = 35 \/ c = 37 \/ c = 43 \/ c = 46 \/ c = 47 \/ c = 63 \/ c = 127.
Proof.
  intros H U. rewrite usual_spec in U by auto. apply negb_false_iff in U. unfold unusual in U.
  repeat (apply orb_true_iff in U; destruct U as [U|U]);
    try (apply Z.eqb_eq in U); try (apply Z.ltb_lt in U); lia.
Qed.

Lemma usual_not c x :
  0 <= c <= 255 -> is_usual c = true ->
  (x = 32 \/ x = 35 \/ x = 37 \/ x = 43 \/ x = 46 \/ x = 47 \/ x = 63) -> c <> x.
Proof.
  intros H U Hx E. subst c. rewrite usual_spec in U by auto.
  destruct Hx as [->|[->|[->|[->|[->|[->| ->]]]]]]; discriminate U.
Qed.

(** ** Tactics for one step *)

Ltac unfold_step := unfold step, port_start, port, uri_end, host_start, host, host_end, after_host.

(** All the ways a step from the state of [Q] can go on ([S : .. = RCont _]
    or [RDone _]). *)
Ltac step_inv S :=
  step_cases S; try discriminate S; injection S as <-; st_simpl; zb.

(** ** The method *)

(** [r->method] for the method bytes [l]. *)
Definition mval (l : list Z) : Z :=
  match method_of l with Some x => x | None => M_UNKNOWN end.

(** ** Normal form of a path *)

(** One byte of a scan for [//], a segment that starts with a dot, [%],
    [#] and [?]; the state is "the previous byte was [/]", [None] once one
    of them has been seen. *)
Definition nstep (st : option bool) (c : Z) : option bool :=
  match st with
  | None => None
  | Some ps =>
      if c =? 47 then (if ps then None else Some true)
      else if c =? 46 then (if ps then None else Some false)
      else if (c =? 37) || (c =? 35) || (c =? 63) then None
      else Some false
  end.
Definition nscan (l : list Z) : option bool := fold_left nstep l (Some false).

(** A path that ngx_http_parse_complex_uri would copy unchanged: it starts
    with [/] and has no [%], [#], [?], no [//] and no segment that starts
    with a dot (so no [/./], [/../], and no [/.] or [/..] at the end). *)
Definition normal_path (l : list Z) : Prop := hd 0 l = 47 /\ nscan l <> None.

(** Where [r->uri_ext] ends up when the path [l] at offset [u] is scanned
    the way ngx_http_parse_complex_uri scans a normal path: after the last
    dot of the last segment, NULL if that segment has no dot. *)
Definition estep (st : pv * Z) (c : Z) : pv * Z :=
  ((if c =? 47 then PNull else if c =? 46 then PAt (snd st + 1) else fst st), snd st + 1).
Definition ext_scan (u : Z) (l : list Z) : pv := fst (fold_left estep l (PNull, u)).

Definition has_plus (l : list Z) : bool := existsb (fun c => c =? 43) l.

Lemma nscan_snoc l c : nscan (l ++ [c]) = nstep (nscan l) c.
Proof. unfold nscan. rewrite fold_left_app. reflexivity. Qed.

Lemma estep_snd l st : snd (fold_left estep l st) = snd st + Z.of_nat (length l).
Proof.
  revert st. induction l as [|c l IH]; intro st; simpl length; simpl fold_left; [lia|].
  rewrite IH. unfold estep. simpl snd. lia.
Qed.

Lemma ext_scan_snoc u l c :
  ext_scan u (l ++ [c]) =
  if c =? 47 then PNull else if c =? 46 then PAt (u + Z.of_nat (length l) + 1) else ext_scan u l.
Proof.
  unfold ext_scan. rewrite fold_left_app. simpl.
  destruct (fold_left estep l (PNull, u)) as [e i] eqn:E.
  pose proof (estep_snd l (PNull, u)) as Hs. rewrite E in Hs. simpl in Hs. subst i.
  unfold estep. simpl. reflexivity.
Qed.

Lemma has_plus_snoc l c : has_plus (l ++ [c]) = has_plus l || (c =? 43).
Proof. unfold has_plus. rewrite existsb_app. simpl. rewrite orb_false_r. reflexivity. Qed.

(** What [normal_path] excludes, said directly. *)
Lemma nstep_none l : fold_left nstep l None = None.
Proof. induction l; simpl; auto. Qed.

Lemma nscan_app_none l1 l2 : nscan l1 = None -> nscan (l1 ++ l2) = None.
Proof. unfold nscan. intro H. rewrite fold_left_app, H. apply nstep_none. Qed.

Theorem normal_path_no l :
  normal_path l ->
  ~ In 37 l /\ ~ In 35 l /\ ~ In 63 l /\
  (forall l1 l2, l <> l1 ++ [47; 47] ++ l2) /\ (forall l1 l2, l <> l1 ++ [47; 46] ++ l2).
Proof.
  intros [_ H].
  assert (G1 : forall c, (c =? 37) || (c =? 35) || (c =? 63) = true -> ~ In c l).
  { intros c Hc Hin. apply in_split in Hin. destruct Hin as (l1 & l2 & ->). apply H.
    replace (l1 ++ c :: l2) with ((l1 ++ [c]) ++ l2) by (rewrite <- app_assoc; reflexivity).
    apply nscan_app_none. rewrite nscan_snoc. unfold nstep.
    destruct (nscan l1) as [ps|]; [|reflexivity].
    destruct (c =? 47) eqn:E1; [apply Z.eqb_eq in E1; subst; discriminate Hc|].
    destruct (c =? 46) eqn:E2; [apply Z.eqb_eq in E2; subst; discriminate Hc|].
    rewrite Hc. reflexivity. }
  assert (G2 : forall c l1 l2, c = 47 \/ c = 46 -> l <> l1 ++ [47; c] ++ l2).
  { intros c l1 l2 Hc E. apply H. rewrite E.
    replace (l1 ++ [47; c] ++ l2) with (((l1 ++ [47]) ++ [c]) ++ l2)
      by (rewrite <- !app_assoc; reflexivity).
    apply nscan_app_none. rewrite !nscan_snoc. unfold nstep.
    destruct (nscan l1) as [[|]|]; simpl; destruct Hc as [-> | ->]; reflexivity. }
  repeat split.
  - apply G1. reflexivity.
  - apply G1. reflexivity.
  - apply G1. reflexivity.
  - intros. apply G2. auto.
  - intros. apply G2. auto.
Qed.

Section Props.
Variable bs : list Z.
Hypothesis Hbs : bytes_ok bs.
(** Offset of [b->pos] when the request starts. *)
Variable p0 : Z.

Local Notation Bb := (B bs).
Local Notation allbb P := (allb P bs).

Definition Ia (k : Z) (s : st) : Prop :=
  match s_q s with
  | QStart =>
      p0 <= k /\ s_method s = M_UNKNOWN /\ allbb (fun c => (c =? 13) || (c =? 10)) p0 k
  | QMethod =>
      exists a, s_rs s = PAt a /\ p0 <= a < k /\ allbb is_mchar a k /\ s_method s = M_UNKNOWN
                /\ allbb (fun c => (c =? 13) || (c =? 10)) p0 a
  | _ =>
      exists a e, s_rs s = PAt a /\ s_me s = PAt e /\ p0 <= a <= e /\ e + 1 < k /\
                  allbb is_mchar a (e + 1) /\ Bb (e + 1) = 32 /\
                  s_method s = mval (sub bs a (e + 1)) /\
                  allbb (fun c => (c =? 13) || (c =? 10)) p0 a
  end.

(** After the method, [request_start], [method_end] and [r->method] are
    not written again. *)
Lemma step_frame_a k s c s' :
  s_q s <> QStart -> s_q s <> QMethod ->
  step bs k s c = RCont s' \/ step bs k s c = RDone s' ->
  s_rs s' = s_rs s /\ s_me s' = s_me s /\ s_method s' = s_method s /\
  s_q s' <> QStart /\ s_q s' <> QMethod.
Proof.
  intros N1 N2. unfold_step.
  destruct (s_q s) eqn:Q; try contradiction; intros [S|S]; step_inv S;
    rewrite ?Q; repeat split; auto; discriminate.
Qed.

Lemma Ia_frame k s k' s' :
  s_q s <> QStart -> s_q s <> QMethod -> k <= k' ->
  s_rs s' = s_rs s -> s_me s' = s_me s -> s_method s' = s_method s ->
  s_q s' <> QStart -> s_q s' <> QMethod -> Ia k s -> Ia k' s'.
Proof.
  unfold Ia. intros N1 N2 Hk E1 E2 E3 N1' N2' H.
  assert (G : exists a e, s_rs s = PAt a /\ s_me s = PAt e /\ p0 <= a <= e /\ e + 1 < k /\
                allbb is_mchar a (e + 1) /\ Bb (e + 1) = 32 /\
                s_method s = mval (sub bs a (e + 1)) /\
                allbb (fun c => (c =? 13) || (c =? 10)) p0 a)
    by (destruct (s_q s); try contradiction; exact H).
  destruct G as (a & e & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8).
  assert (G' : exists a e, s_rs s' = PAt a /\ s_me s' = PAt e /\ p0 <= a <= e /\ e + 1 < k' /\
                allbb is_mchar a (e + 1) /\ Bb (e + 1) = 32 /\
                s_method s' = mval (sub bs a (e + 1)) /\
                allbb (fun c => (c =? 13) || (c =? 10)) p0 a).
  { exists a, e. rewrite E1, E2, E3. repeat split; auto; lia. }
  destruct (s_q s'); try contradiction; exact G'.
Qed.

Lemma step_Ia k s s' :
  0 <= k < blen bs -> Ia k s -> step bs k s (Bb k) = RCont s' -> Ia (k + 1) s'.
Proof.
  intros Hk H S.
  destruct (s_q s) eqn:Q.
  1: { (* sw_start *)
       unfold Ia in H. rewrite Q in H. destruct H as (Hp & Hm & Hcr).
       revert S. unfold step. rewrite Q. intro S. step_inv S; unfold Ia; st_simpl; rewrite ?Q.
       - split; [lia|]. split; [exact Hm|]. apply allb_snoc; auto.
         apply orb_true_iff. assumption.
       - exists k. split; [reflexivity|]. split; [lia|]. split; [apply allb_one; assumption|].
         split; assumption. }
  1: { (* sw_method *)
       unfold Ia in H. rewrite Q in H. destruct H as (a & Ha & Hak & Hall & Hm & Hcr).
       revert S. unfold step. rewrite Q, Ha. intro S. step_inv S; unfold Ia; st_simpl;
         rewrite ?Q, ?Ha.
       all: try solve [exists a, (k - 1); replace (k - 1 + 1) with k by lia;
                       repeat split; auto; try lia;
                       unfold mval, sub; unfold mbytes in *;
                       match goal with E0 : method_of _ = _ |- _ => rewrite E0 end; auto].
       exists a. repeat split; auto; try lia. apply allb_snoc; auto. }
  all: destruct (step_frame_a k s (Bb k) s') as (E1 & E2 & E3 & N1 & N2);
       [rewrite Q; discriminate | rewrite Q; discriminate | left; exact S |];
       eapply (Ia_frame k s); eauto; try lia; rewrite Q; discriminate.
Qed.

(** ** The URI and the version *)

(** [A]: the URI has been recorded: it is not empty and has no space,
    control character or DEL. *)
Definition uri_set (k : Z) (s : st) : Prop :=
  exists u v, s_us s = PAt u /\ s_ue s = PAt v /\ p0 <= u < v /\ v <= k /\ allbb uric u v.
(** CONNECT before ["HTTP/"]: no URI yet. *)
Definition uri_connect (s : st) : Prop := s_method s = M_CONNECT /\ s_us s = PNull.
(** Nothing of the version yet. *)
Definition ver0 (s : st) : Prop :=
  s_major s = 0 /\ s_minor s = 0 /\ s_hp s = PNull /\ s_re s = PNull.
(** In the host states: CONNECT, or the scheme was followed by [:/]. *)
Definition hostctx (k : Z) (s : st) : Prop :=
  s_method s = M_CONNECT \/
  exists y, s_se s = PAt y /\ p0 <= y /\ y + 2 < k /\ Bb (y + 1) = 47.

Definition Ib (k : Z) (s : st) : Prop :=
  0 <= p0 <= k /\
  match s_q s with
  | QStart | QMethod => s_us s = PNull /\ s_ue s = PNull /\ ver0 s /\ s_method s = M_UNKNOWN
  | QSpUri | QSchema =>
      s_us s = PNull /\ s_ue s = PNull /\ ver0 s /\ s_method s <> M_CONNECT
  | QSpHost => s_us s = PNull /\ s_ue s = PNull /\ ver0 s /\ s_method s = M_CONNECT
  | QSchemaSl =>
      s_us s = PNull /\ s_ue s = PNull /\ ver0 s /\ exists y, s_se s = PAt y /\ p0 <= y /\ k = y + 1
  | QSchemaSlSl =>
      s_us s = PNull /\ s_ue s = PNull /\ ver0 s /\
      exists y, s_se s = PAt y /\ p0 <= y /\ k = y + 2 /\ Bb (y + 1) = 47
  | QHostStart | QHost | QHostEnd | QIpLit | QPortStart | QPort =>
      s_us s = PNull /\ s_ue s = PNull /\ ver0 s /\ hostctx k s
  | QAfterSlash | QCheckUri | QUri =>
      (exists u, s_us s = PAt u /\ p0 <= u < k /\ allbb uric u k) /\ ver0 s /\
      s_method s <> M_CONNECT
  | QHttp09 => ((s_method s <> M_CONNECT /\ uri_set k s) \/ uri_connect s) /\ ver0 s
  | QH | QHT | QHTT | QHTTP =>
      ((s_method s <> M_CONNECT /\ uri_set k s) \/ uri_connect s) /\
      s_major s = 0 /\ s_minor s = 0 /\ s_re s = PNull /\ s_hp s <> PNull
  | QFirstMajor =>
      uri_set k s /\ s_major s = 0 /\ s_minor s = 0 /\ s_re s = PNull /\ s_hp s <> PNull
  | QMajor | QFirstMinor =>
      uri_set k s /\ s_major s = 1 /\ s_minor s = 0 /\ s_re s = PNull /\ s_hp s <> PNull
  | QMinor | QSpAfterDigit =>
      uri_set k s /\ s_major s = 1 /\ 0 <= s_minor s <= 999 /\ s_re s = PNull /\ s_hp s <> PNull
  | QAlmost =>
      s_re s = PNull /\
      ((uri_set k s /\ s_major s = 1 /\ 0 <= s_minor s <= 999 /\ s_hp s <> PNull) \/
       (((s_method s <> M_CONNECT /\ uri_set k s) \/ uri_connect s) /\
        s_major s = 0 /\ s_minor s = 9 /\ s_hp s = PNull))
  end.

Lemma uri_set_mono k k' s s' :
  k <= k' -> s_us s' = s_us s -> s_ue s' = s_ue s -> uri_set k s -> uri_set k' s'.
Proof.
  intros Hk E1 E2 (u & v & H1 & H2 & H3 & H4 & H5). exists u, v. rewrite E1, E2.
  repeat split; auto; lia.
Qed.

Lemma uri_connect_eq s s' :
  s_method s' = s_method s -> s_us s' = s_us s -> uri_connect s -> uri_connect s'.
Proof. unfold uri_connect. intros -> ->. auto. Qed.

Lemma hostctx_mono k s s' :
  s_method s' = s_method s -> s_se s' = s_se s -> hostctx k s -> hostctx (k + 1) s'.
Proof.
  unfold hostctx. intros -> ->. intros [H|(y & H1 & H2 & H3 & H4)]; [left; auto|].
  right. exists y. repeat split; auto; lia.
Qed.

Lemma uri_set_new k s' u :
  s_us s' = PAt u -> s_ue s' = PAt k -> p0 <= u < k -> allbb uric u k -> uri_set (k + 1) s'.
Proof. intros. exists u, k. repeat split; auto; lia. Qed.

Lemma uric_val c : 32 < c -> c <> 127 -> uric c = true.
Proof.
  intros. unfold uric. apply andb_true_iff. split; [apply Z.ltb_lt; lia|].
  apply negb_true_iff, Z.eqb_neq. lia.
Qed.

Lemma allb_one' P i j : j = i + 1 -> P (Bb i) = true -> allbb P i j.
Proof. intros -> H. apply allb_one. exact H. Qed.

(** [uric (Bb k)] from what the branch knows about the byte. *)
Ltac uric_tac :=
  first [ apply usual_uric; [lia | assumption]
        | apply uric_val; lia ].

Ltac open_hyps :=
  repeat match goal with
  | H : hostctx _ _ |- _ => unfold hostctx in H
  | H : uri_set _ _ |- _ => unfold uri_set in H
  | H : uri_connect _ |- _ => unfold uri_connect in H
  | H : ver0 _ |- _ => unfold ver0 in H
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  end; st_simpl;
  repeat match goal with H : s_se ?s = PAt _ |- context [s_se ?s] => rewrite H end;
  cbn [padd].

Ltac ib_atom :=
  first [ assumption | reflexivity | lia | congruence | discriminate
        | solve [unfold M_UNKNOWN, M_CONNECT in *; lia]
        | match goal with H : Bb ?k = 47 |- Bb ?e = 47 => replace e with k by lia; exact H end
        | solve [apply allb_one; uric_tac]
        | solve [apply allb_one'; [lia | uric_tac]]
        | solve [apply allb_snoc; [assumption | uric_tac]] ].

Ltac ib_goal :=
  unfold ver0, uri_connect; st_simpl;
  lazymatch goal with
  | |- _ /\ _ => split; ib_goal
  | |- _ \/ _ => first [left; solve [ib_goal] | right; solve [ib_goal]]
  | |- exists u, PAt ?k = PAt u /\ _ =>
      exists k; repeat match goal with |- _ /\ _ => split end; ib_atom
  | |- exists u, s_us _ = PAt u /\ _ =>
      eexists; split; [eassumption|]; repeat match goal with |- _ /\ _ => split end; ib_atom
  | |- exists y, s_se _ = PAt y /\ _ =>
      eexists; split; [eassumption|]; repeat match goal with |- _ /\ _ => split end; ib_atom
  | |- hostctx _ _ =>
      unfold hostctx; st_simpl;
      first [ left; ib_atom
            | right; eexists; split; [first [reflexivity | eassumption]|];
              repeat match goal with |- _ /\ _ => split end; ib_atom ]
  | |- uri_set _ _ =>
      unfold uri_set; st_simpl;
      do 2 eexists; split; [first [reflexivity | eassumption]|];
      split; [first [reflexivity | eassumption]|];
      repeat match goal with |- _ /\ _ => split end; ib_atom
  | |- _ => ib_atom
  end.

(** Branches that cannot be taken. *)
Ltac ib_dead :=
  exfalso;
  first [ congruence | lia
        | solve [unfold M_UNKNOWN, M_CONNECT in *; lia]
        | solve [repeat match goal with H : s_major _ = _ |- _ => rewrite H in * end;
                 rewrite Z.mod_small in * by lia; lia] ].

Lemma step_Ib k s s' :
  0 <= k < blen bs -> Ib k s -> step bs k s (Bb k) = RCont s' -> Ib (k + 1) s'.
Proof.
  intros Hk [Hp0 H] S.
  pose proof (B_range bs k Hbs Hk) as Hc.
  split; [lia|].
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    unfold is_ctl, is_digit in *; st_simpl; zb;
    repeat match goal with |- context [if ?b then _ else _] =>
      let E := fresh "E" in destruct b eqn:E end;
    st_simpl; zb; rewrite ?Q; open_hyps; rewrite ?Q;
    first [ solve [ib_goal] | solve [ib_dead] ].
Qed.

(** ** The flags and the normal form *)

Definition flags_clear (s : st) : Prop := s_cx s = false /\ s_qu s = false /\ s_em s = false.
(** Nothing of the URI recorded yet. *)
Definition pristine (s : st) : Prop :=
  flags_clear s /\ s_as s = PNull /\ s_ux s = PNull /\ s_pl s = false.
(** The path [u .. pe): normal, with [r->uri_ext] and [r->plus_in_uri] as a
    scan of it gives them. *)
Definition pathfacts (s : st) (u pe : Z) : Prop :=
  Bb u = 47 /\ nscan (sub bs u pe) <> None /\ s_ux s = ext_scan u (sub bs u pe) /\
  s_pl s = has_plus (sub bs u pe).
Definition nohash (c : Z) : bool := negb (c =? 35).
(** The URI is complete: if no flag is set, the path is normal and
    [args_start] is NULL, or the byte after the first [?]. *)
Definition fin_c (k : Z) (s : st) : Prop :=
  flags_clear s ->
  exists u v, s_us s = PAt u /\ s_ue s = PAt v /\ 0 <= u < v /\ v <= k /\
    ((s_as s = PNull /\ pathfacts s u v) \/
     (exists x, s_as s = PAt x /\ u < x <= v /\ Bb (x - 1) = 63 /\ pathfacts s u (x - 1) /\
                allbb nohash x v)).

Definition Ic (k : Z) (s : st) : Prop :=
  match s_q s with
  | QStart | QMethod | QSpUri | QSchema | QSchemaSl | QSchemaSlSl | QSpHost | QHostStart
  | QHost | QHostEnd | QIpLit | QPortStart | QPort => pristine s
  | QAfterSlash =>
      flags_clear s ->
      exists u, s_us s = PAt u /\ 0 <= u < k /\ s_as s = PNull /\ Bb u = 47 /\
        (exists ps, nscan (sub bs u k) = Some ps) /\
        s_ux s = ext_scan u (sub bs u k) /\ s_pl s = has_plus (sub bs u k)
  | QCheckUri =>
      flags_clear s ->
      exists u, s_us s = PAt u /\ 0 <= u < k /\ s_as s = PNull /\ Bb u = 47 /\
        nscan (sub bs u k) = Some false /\
        s_ux s = ext_scan u (sub bs u k) /\ s_pl s = has_plus (sub bs u k)
  | QUri =>
      flags_clear s ->
      exists u x, s_us s = PAt u /\ 0 <= u /\ s_as s = PAt x /\ u < x <= k /\ Bb (x - 1) = 63 /\
        pathfacts s u (x - 1) /\ allbb nohash x k
  | _ => (s_us s = PNull /\ pristine s) \/ fin_c k s
  end.

Lemma sub_length i j :
  0 <= i <= j -> j <= blen bs -> Z.of_nat (length (sub bs i j)) = j - i.
Proof.
  intros Hi Hj. unfold sub, blen in *. rewrite length_firstn, length_skipn. lia.
Qed.

Lemma fin_c_mono k k' s s' :
  k <= k' ->
  s_us s' = s_us s -> s_ue s' = s_ue s -> s_as s' = s_as s -> s_ux s' = s_ux s ->
  s_pl s' = s_pl s -> s_cx s' = s_cx s -> s_qu s' = s_qu s -> s_em s' = s_em s ->
  fin_c k s -> fin_c k' s'.
Proof.
  unfold fin_c, flags_clear, pathfacts. intros Hk E1 E2 E3 E4 E5 E6 E7 E8 H.
  rewrite E1, E2, E3, E4, E5, E6, E7, E8. intro FC.
  destruct (H FC) as (u & v & H1 & H2 & H3 & H4 & H5).
  exists u, v. repeat split; auto; lia.
Qed.

Lemma pristine_eq s s' :
  s_as s' = s_as s -> s_ux s' = s_ux s ->
  s_pl s' = s_pl s -> s_cx s' = s_cx s -> s_qu s' = s_qu s -> s_em s' = s_em s ->
  pristine s -> pristine s'.
Proof.
  unfold pristine, flags_clear. intros -> -> -> -> -> ->. auto.
Qed.

(** The single [/] that stands for the URI of an absolute-form request
    without path, and of a CONNECT request. *)
Lemma slash_facts s' u :
  0 <= u < blen bs -> Bb u = 47 -> s_ux s' = PNull -> s_pl s' = false ->
  pathfacts s' u (u + 1).
Proof.
  intros Hu Hb Hx Hp. unfold pathfacts. rewrite sub_one by lia. rewrite Hb, Hx, Hp.
  repeat split; auto. discriminate.
Qed.

Lemma path_ext s u k ps :
  0 <= u < k -> k < blen bs ->
  nscan (sub bs u k) = Some ps -> s_ux s = ext_scan u (sub bs u k) ->
  s_pl s = has_plus (sub bs u k) ->
  nscan (sub bs u (k + 1)) = nstep (Some ps) (Bb k) /\
  ext_scan u (sub bs u (k + 1)) =
    (if Bb k =? 47 then PNull else if Bb k =? 46 then PAt (k + 1) else s_ux s) /\
  has_plus (sub bs u (k + 1)) = s_pl s || (Bb k =? 43).
Proof.
  intros Hu Hk Hn Hx Hpl. rewrite sub_snoc by lia.
  rewrite nscan_snoc, ext_scan_snoc, has_plus_snoc, Hn, <- Hx, <- Hpl.
  rewrite sub_length by lia. replace (u + (k - u) + 1) with (k + 1) by lia. auto.
Qed.

Lemma nstep_plain ps c :
  c <> 47 -> c <> 46 -> c <> 37 -> c <> 35 -> c <> 63 -> nstep (Some ps) c = Some false.
Proof.
  intros. unfold nstep.
  destruct (Z.eqb_spec c 47), (Z.eqb_spec c 46), (Z.eqb_spec c 37), (Z.eqb_spec c 35),
           (Z.eqb_spec c 63); try lia; reflexivity.
Qed.

(** The first [/] of a path. *)
Lemma enter_slash k s' :
  0 <= k < blen bs -> Bb k = 47 -> s_us s' = PAt k -> s_as s' = PNull -> s_ux s' = PNull ->
  s_pl s' = false ->
  exists u, s_us s' = PAt u /\ 0 <= u < k + 1 /\ s_as s' = PNull /\ Bb u = 47 /\
    (exists ps, nscan (sub bs u (k + 1)) = Some ps) /\
    s_ux s' = ext_scan u (sub bs u (k + 1)) /\ s_pl s' = has_plus (sub bs u (k + 1)).
Proof.
  intros Hk Hb Hu Ha Hx Hp. exists k. rewrite sub_one by lia. rewrite Hb, Hx, Hp.
  repeat split; auto; try lia. exists true. reflexivity.
Qed.

(** A branch that sets one of the three flags: nothing to show. *)
Ltac flag_set :=
  let F := fresh "F" in
  intro F; unfold flags_clear in F; st_simpl; destruct F as (F1 & F2 & F3); discriminate.

Lemma pathfacts_some s u pe ps :
  Bb u = 47 -> nscan (sub bs u pe) = Some ps -> s_ux s = ext_scan u (sub bs u pe) ->
  s_pl s = has_plus (sub bs u pe) -> pathfacts s u pe.
Proof. intros H1 H2 H3 H4. unfold pathfacts. rewrite H2. repeat split; auto. discriminate. Qed.

Lemma pathfacts_eq s s' u pe :
  s_ux s' = s_ux s -> s_pl s' = s_pl s -> pathfacts s u pe -> pathfacts s' u pe.
Proof. unfold pathfacts. intros -> ->. auto. Qed.

(** The three URI states. *)
Lemma ic_after_slash k s s' u :
  0 <= k < blen bs -> s_q s = QAfterSlash -> s_us s = PAt u -> 0 <= u < k ->
  Ic k s -> step bs k s (Bb k) = RCont s' -> Ic (k + 1) s'.
Proof.
  intros Hk Q Hu Huk H S.
  pose proof (B_range bs k Hbs Hk) as Hc.
  unfold Ic in H. rewrite Q in H.
  revert S. unfold_step. rewrite Q. intro S.
  step_cases S; try discriminate S; injection S as <-; unfold is_ctl in *; unfold Ic; st_simpl; zb;
    rewrite ?Q; try solve [flag_set].
  all: try (exfalso; destruct (not_usual (Bb k) Hc ltac:(assumption))
              as [?|[?|[?|[?|[?|[?|[?|[?|?]]]]]]]]; lia).
  all: try (right; unfold fin_c; st_simpl).
  all: intro FC; destruct (H FC) as (u' & Hu' & Hu2 & Has & Hb & [ps Hn] & Hx & Hpl);
       rewrite Hu in Hu'; injection Hu' as <-;
       destruct (path_ext s u k ps ltac:(lia) ltac:(lia) Hn Hx Hpl) as (N1 & N2 & N3).
  - (* usual: sw_check_uri *)
    exists u. rewrite N1, N2, N3.
    assert (P : nstep (Some ps) (Bb k) = Some false)
      by (apply nstep_plain; apply usual_not; auto 10).
    rewrite P.
    replace (Bb k =? 47) with false by (symmetry; apply Z.eqb_neq; apply usual_not; auto 10).
    replace (Bb k =? 46) with false by (symmetry; apply Z.eqb_neq; apply usual_not; auto 10).
    replace (Bb k =? 43) with false by (symmetry; apply Z.eqb_neq; apply usual_not; auto 10).
    rewrite orb_false_r. repeat split; auto; lia.
  - (* space *)
    exists u, k. repeat split; auto; try lia. left. split; [exact Has|].
    eapply pathfacts_some; eauto.
  - (* CR *)
    exists u, k. repeat split; auto; try lia. left. split; [exact Has|].
    eapply pathfacts_some; eauto.
  - (* '?' *)
    exists u, (k + 1). replace (k + 1 - 1) with k by lia.
    repeat split; auto; try lia; try (eapply pathfacts_some; eauto).
    apply allb_nil.
  - (* '+' *)
    exists u. rewrite N1, N2, N3.
    match goal with E : Bb k = 43 |- _ => rewrite E end.
    repeat split; auto; try lia. exists false. reflexivity.
Qed.

Lemma ic_check_uri k s s' u :
  0 <= k < blen bs -> s_q s = QCheckUri -> s_us s = PAt u -> 0 <= u < k ->
  Ic k s -> step bs k s (Bb k) = RCont s' -> Ic (k + 1) s'.
Proof.
  intros Hk Q Hu Huk H S.
  pose proof (B_range bs k Hbs Hk) as Hc.
  unfold Ic in H. rewrite Q in H.
  revert S. unfold_step. rewrite Q. intro S.
  step_cases S; try discriminate S; injection S as <-; unfold is_ctl in *; unfold Ic; st_simpl; zb;
    rewrite ?Q; try solve [flag_set].
  all: try (exfalso; destruct (not_usual (Bb k) Hc ltac:(assumption))
              as [?|[?|[?|[?|[?|[?|[?|[?|?]]]]]]]]; lia).
  all: try (right; unfold fin_c; st_simpl).
  all: intro FC; destruct (H FC) as (u' & Hu' & Hu2 & Has & Hb & Hn & Hx & Hpl);
       rewrite Hu in Hu'; injection Hu' as <-;
       destruct (path_ext s u k false ltac:(lia) ltac:(lia) Hn Hx Hpl) as (N1 & N2 & N3).
  - (* usual *)
    exists u. rewrite N1, N2, N3.
    assert (P : nstep (Some false) (Bb k) = Some false)
      by (apply nstep_plain; apply usual_not; auto 10).
    rewrite P.
    replace (Bb k =? 47) with false by (symmetry; apply Z.eqb_neq; apply usual_not; auto 10).
    replace (Bb k =? 46) with false by (symmetry; apply Z.eqb_neq; apply usual_not; auto 10).
    replace (Bb k =? 43) with false by (symmetry; apply Z.eqb_neq; apply usual_not; auto 10).
    rewrite orb_false_r. repeat split; auto; lia.
  - (* '/' *)
    exists u. rewrite N1, N2, N3.
    match goal with E : Bb k = 47 |- _ => rewrite E end.
    rewrite orb_false_r. repeat split; auto; try lia. exists true. reflexivity.
  - (* '.' *)
    exists u. rewrite N1, N2, N3.
    match goal with E : Bb k = 46 |- _ => rewrite E end.
    rewrite orb_false_r. repeat split; auto; lia.
  - (* space *)
    exists u, k. repeat split; auto; try lia. left. split; [exact Has|].
    eapply pathfacts_some; eauto.
  - (* CR *)
    exists u, k. repeat split; auto; try lia. left. split; [exact Has|].
    eapply pathfacts_some; eauto.
  - (* '?' *)
    exists u, (k + 1). replace (k + 1 - 1) with k by lia.
    repeat split; auto; try lia; try (eapply pathfacts_some; eauto).
    apply allb_nil.
  - (* '+' *)
    exists u. rewrite N1, N2, N3.
    match goal with E : Bb k = 43 |- _ => rewrite E end.
    repeat split; auto; lia.
Qed.

Lemma ic_uri k s s' u :
  0 <= k < blen bs -> s_q s = QUri -> s_us s = PAt u -> 0 <= u < k ->
  Ic k s -> step bs k s (Bb k) = RCont s' -> Ic (k + 1) s'.
Proof.
  intros Hk Q Hu Huk H S.
  pose proof (B_range bs k Hbs Hk) as Hc.
  unfold Ic in H. rewrite Q in H.
  revert S. unfold_step. rewrite Q. intro S.
  step_cases S; try discriminate S; injection S as <-; unfold is_ctl in *; unfold Ic; st_simpl; zb;
    rewrite ?Q; try solve [flag_set].
  all: try (right; unfold fin_c; st_simpl).
  all: intro FC; destruct (H FC) as (u' & x & Hu' & Hu2 & Has & Hx & Hq & Hp & Hh);
       rewrite Hu in Hu'; injection Hu' as <-.
  - (* usual *)
    exists u, x. split; [auto|]. split; [lia|]. split; [auto|]. split; [lia|].
    split; [auto|]. split; [exact Hp|].
    apply allb_snoc; auto. unfold nohash. apply negb_true_iff, Z.eqb_neq.
    apply usual_not; auto 10.
  - (* space *)
    exists u, k. split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    right. exists x. split; [auto|]. split; [lia|]. split; [auto|]. split; [exact Hp|auto].
  - (* CR *)
    exists u, k. split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    right. exists x. split; [auto|]. split; [lia|]. split; [auto|]. split; [exact Hp|auto].
  - (* another byte *)
    exists u, x. split; [auto|]. split; [lia|]. split; [auto|]. split; [lia|].
    split; [auto|]. split; [exact Hp|].
    apply allb_snoc; auto. unfold nohash. apply negb_true_iff, Z.eqb_neq. assumption.
Qed.

Lemma slash_facts' s' u v :
  v = u + 1 -> 0 <= u < blen bs -> Bb u = 47 -> s_ux s' = PNull -> s_pl s' = false ->
  pathfacts s' u v.
Proof. intros ->. apply slash_facts. Qed.

Lemma enter_slash' k (a x : pv) (pl : bool) :
  0 <= k < blen bs -> Bb k = 47 -> a = PNull -> x = PNull -> pl = false ->
  exists u, PAt k = PAt u /\ 0 <= u < k + 1 /\ a = PNull /\ Bb u = 47 /\
    (exists ps, nscan (sub bs u (k + 1)) = Some ps) /\
    x = ext_scan u (sub bs u (k + 1)) /\ pl = has_plus (sub bs u (k + 1)).
Proof.
  intros Hk Hb -> -> ->. exists k. rewrite sub_one by lia. rewrite Hb.
  repeat split; auto; try lia. exists true. reflexivity.
Qed.

Ltac prist := unfold pristine, flags_clear in *; st_simpl; tauto.

(** The URI is the single [/] at [u]. *)
Ltac one_slash :=
  right; unfold fin_c; intros _; st_simpl;
  do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; split; [lia|];
  left; split; [prist|];
  apply slash_facts'; first [lia | assumption | prist].

Ltac ic_fin :=
  first
  [ solve [left; split; [st_simpl; assumption | prist]]
  | solve [right; eapply fin_c_mono; [ .. | eassumption]; st_simpl; first [reflexivity | lia]]
  | solve [one_slash]
  | solve [right; unfold fin_c in *; st_simpl;
           let FC := fresh "FC" in intro FC;
           match goal with Hf : flags_clear _ -> exists u v, _ |- _ =>
             destruct (Hf FC) as (? & ? & ? & _) end; congruence] ].

Ltac ic_solve :=
  lazymatch goal with
  | |- pristine _ => prist
  | |- flags_clear _ -> exists u, _ /\ _ /\ _ /\ _ /\ (exists ps, _) /\ _ =>
      first [ solve [flag_set]
            | intros _; apply enter_slash'; first [lia | assumption | reflexivity | prist] ]
  | |- flags_clear _ -> _ => flag_set
  | |- _ \/ _ => ic_fin
  end.

Lemma step_Ic k s s' :
  0 <= k < blen bs -> Ib k s -> Ic k s -> step bs k s (Bb k) = RCont s' -> Ic (k + 1) s'.
Proof.
  intros Hk HB H S.
  pose proof (B_range bs k Hbs Hk) as Hc.
  destruct (s_q s) eqn:Q.
  14: { destruct HB as [Hp0 HB]. rewrite Q in HB. destruct HB as ((u & Hu & Hu2 & _) & _).
        eapply ic_after_slash; eauto. lia. }
  14: { destruct HB as [Hp0 HB]. rewrite Q in HB. destruct HB as ((u & Hu & Hu2 & _) & _).
        eapply ic_check_uri; eauto. lia. }
  14: { destruct HB as [Hp0 HB]. rewrite Q in HB. destruct HB as ((u & Hu & Hu2 & _) & _).
        eapply ic_uri; eauto. lia. }
  all: destruct HB as [Hp0 HB]; rewrite Q in HB; unfold Ic in H; rewrite Q in H;
       revert S; unfold_step; rewrite Q; intro S;
       step_cases S; try discriminate S; injection S as <-;
       unfold is_ctl, is_digit in *; unfold Ic; st_simpl; zb;
       repeat match goal with |- context [if ?b then _ else _] =>
         let E := fresh "E" in destruct b eqn:E end;
       st_simpl; zb; rewrite ?Q; open_hyps; rewrite ?Q;
       first [ solve [ic_solve] | solve [ib_dead] ].
Qed.

(** ** Order of the method and the URI *)

Definition Id (k : Z) (s : st) : Prop :=
  match s_q s with
  | QStart | QMethod => s_us s = PNull /\ s_se s = PNull
  | _ =>
      exists e, s_me s = PAt e /\ e + 1 < k /\
        (forall u, s_us s = PAt u -> e + 1 < u) /\ (forall y, s_se s = PAt y -> e + 1 < y)
  end.

Ltac id_ptr :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx;
  first [ discriminate Hx
        | solve [injection Hx as <-; lia]
        | solve [match goal with H : forall u, _ = PAt u -> _ |- _ => apply H; exact Hx end]
        | solve [match goal with
                 | H : forall y, s_se ?s = PAt y -> _, Hx : padd (s_se ?s) _ = PAt _ |- _ =>
                     destruct (s_se s) as [| |y0] eqn:Ey; cbn [padd] in Hx;
                     [discriminate Hx | discriminate Hx |
                      injection Hx as <-; specialize (H y0 eq_refl); lia]
                 end]
        | solve [congruence] ].

Lemma step_Id k s s' :
  0 <= k -> Id k s -> step bs k s (Bb k) = RCont s' -> Id (k + 1) s'.
Proof.
  intros Hk H S. unfold Id in H.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    unfold Id; st_simpl;
    repeat match goal with |- context [if ?b then _ else _] =>
      let E := fresh "E" in destruct b eqn:E end;
    st_simpl; rewrite ?Q;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    end;
    first [ solve [split; assumption]
          | solve [eexists; split; [first [reflexivity | eassumption]|]; split; [lia|];
                   split; id_ptr] ].
Qed.

Lemma done_Id k s s' : Id k s -> step bs k s (Bb k) = RDone s' -> Id k (set_q s' QHttp09).
Proof.
  intros H S. unfold Id in H.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    unfold Id; st_simpl;
    repeat match goal with
    | H : _ /\ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    end;
    (eexists; split; [eassumption|]; split; [lia|]; split; id_ptr).
Qed.

(** ** At the LF that ends the line *)

Lemma done_not_start k s s' :
  step bs k s (Bb k) = RDone s' -> s_q s <> QStart /\ s_q s <> QMethod.
Proof.
  unfold_step. destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S;
    split; discriminate.
Qed.

Lemma done_lf k s s' : step bs k s (Bb k) = RDone s' -> Bb k = 10.
Proof.
  unfold_step. destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; zb; assumption.
Qed.

(** The URI and the version at [goto done]. *)
Definition Dfin (k : Z) (s' : st) : Prop :=
  (uri_set k s' /\ s_major s' = 1 /\ 0 <= s_minor s' <= 999 /\ s_hp s' <> PNull) \/
  (((s_method s' <> M_CONNECT /\ uri_set k s') \/ uri_connect s') /\
   s_major s' = 0 /\ s_minor s' = 9 /\ s_hp s' = PNull).

Lemma uri_set_now k s' u :
  s_us s' = PAt u -> s_ue s' = PAt k -> p0 <= u < k -> allbb uric u k -> uri_set k s'.
Proof. intros. exists u, k. repeat split; auto; lia. Qed.

Lemma done_Ib k s s' :
  0 <= k < blen bs -> Ib k s -> step bs k s (Bb k) = RDone s' -> Dfin k s'.
Proof.
  intros Hk [Hp0 H] S.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    unfold Dfin; st_simpl; zb; open_hyps;
    first [ solve [left; ib_goal]
          | solve [right; ib_goal]
          | solve [right; split; [left; split; [assumption | eapply uri_set_now; st_simpl; eauto; lia]|];
                   ib_goal]
          | solve [ib_dead] ].
Qed.

(** The flags at [goto done]. *)
Lemma done_Ic k s s' :
  0 <= k < blen bs -> Ib k s -> Ic k s -> step bs k s (Bb k) = RDone s' ->
  (s_us s' = PNull /\ pristine s') \/ fin_c k s'.
Proof.
  intros Hk [Hp0 HB] H S.
  unfold Ic in H.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    st_simpl; zb.
  - (* sw_after_slash_in_uri *)
    destruct HB as ((u & Hu & Hu2 & _) & _).
    right. unfold fin_c. st_simpl. intro FC.
    destruct (H FC) as (u' & Hu' & Hu3 & Has & Hb & [ps Hn] & Hx & Hpl).
    rewrite Hu in Hu'. injection Hu' as <-.
    exists u, k. split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    left. split; [exact Has|]. eapply pathfacts_some; eauto.
  - (* sw_check_uri *)
    destruct HB as ((u & Hu & Hu2 & _) & _).
    right. unfold fin_c. st_simpl. intro FC.
    destruct (H FC) as (u' & Hu' & Hu3 & Has & Hb & Hn & Hx & Hpl).
    rewrite Hu in Hu'. injection Hu' as <-.
    exists u, k. split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    left. split; [exact Has|]. eapply pathfacts_some; eauto.
  - (* sw_uri *)
    destruct HB as ((u & Hu & Hu2 & _) & _).
    right. unfold fin_c. st_simpl. intro FC.
    destruct (H FC) as (u' & x & Hu' & Hu3 & Has & Hx & Hq & Hp & Hh).
    rewrite Hu in Hu'. injection Hu' as <-.
    exists u, k. split; [auto|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    right. exists x. split; [auto|]. split; [lia|]. split; [auto|]. split; [exact Hp|auto].
  - (* sw_http_09 *)
    destruct H as [[H1 H2]|H]; [left; split; [exact H1 | prist] |].
    right. eapply fin_c_mono; [ | | | | | | | | | exact H]; st_simpl; first [reflexivity | lia].
  - (* sw_minor_digit *)
    destruct H as [[H1 H2]|H]; [left; split; [exact H1 | prist] |].
    right. exact H.
  - (* sw_spaces_after_digit *)
    destruct H as [[H1 H2]|H]; [left; split; [exact H1 | prist] |].
    right. exact H.
  - (* sw_almost_done *)
    destruct H as [[H1 H2]|H]; [left; split; [exact H1 | prist] |].
    right. eapply fin_c_mono; [ | | | | | | | | | exact H]; st_simpl; first [reflexivity | lia].
Qed.

Lemma done_re k s s' :
  Ib k s -> step bs k s (Bb k) = RDone s' -> s_re s' = PNull \/ s_re s' = PAt (k - 1).
Proof.
  intros [Hp0 H] S.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    st_simpl; open_hyps; auto.
Qed.

(** ** A whole request line *)

Definition Iall (k : Z) (s : st) : Prop := Ia k s /\ Ib k s /\ Ic k s /\ Id k s.

Lemma Iall_fresh : 0 <= p0 -> Iall p0 fresh.
Proof.
  intro H. unfold Iall, Ia, Ib, Ic, Id, fresh, ver0, pristine, flags_clear. st_simpl.
  repeat split; auto; try lia. apply allb_nil.
Qed.

Lemma step_Iall k s s' :
  0 <= k < blen bs -> Iall k s -> step bs k s (Bb k) = RCont s' -> Iall (k + 1) s'.
Proof.
  intros Hk (A & Bq & C & D) S. unfold Iall.
  split; [eapply step_Ia; eauto|]. split; [eapply step_Ib; eauto|].
  split; [eapply step_Ic; eauto | eapply step_Id; eauto; lia].
Qed.

(** What the parser has established when it returns NGX_OK for a request
    that started with [b->pos] at [p0] and the fields of a new request.
    [k] is the offset of the LF that ends the line. *)
Theorem ok_line :
  0 <= p0 <= blen bs ->
  r_rc (parse bs p0 fresh) = NGX_OK ->
  exists k a e u v ver,
    let r := parse bs p0 fresh in
    let f := r_st r in
    (* the end of the line *)
    r_pos r = Some (k + 1) /\ r_state r = Some 0 /\ p0 <= k < blen bs /\ Bb k = 10 /\
    (s_re f = PAt k \/ s_re f = PAt (k - 1)) /\
    (* the method: CR and LF, then method characters, then a space *)
    s_rs f = PAt a /\ s_me f = PAt e /\ p0 <= a <= e /\ e + 1 < u /\
    allbb (fun c => (c =? 13) || (c =? 10)) p0 a /\ allbb is_mchar a (e + 1) /\
    Bb (e + 1) = 32 /\ s_method f = mval (sub bs a (e + 1)) /\
    (* the URI: not empty; no space, control character, NUL or DEL *)
    s_us f = PAt u /\ s_ue f = PAt v /\ u < v <= k /\ allbb uric u v /\
    (* the version *)
    r_version r = Some ver /\
    ((ver = 9 /\ s_method f = M_GET /\ s_hp f = PNull) \/
     (1000 <= ver <= 1999 /\ s_hp f <> PNull)) /\
    (* the flags *)
    fin_c k f.
Proof.
  intros Hp R. revert R. unfold parse.
  pose proof (run_inv bs Iall step_Iall (Z.to_nat (blen bs - p0)) p0 fresh eq_refl Hp
                (Iall_fresh ltac:(lia))) as RI.
  destruct (run bs p0 (skipn (Z.to_nat p0) bs) fresh) as [k s|k s'|rc s] eqn:E;
    cbn [finish r_rc r_st r_pos r_state r_version]; intro R.
  - discriminate R.
  - destruct RI as (s1 & Hk & (A & Bq & C & D) & S).
    pose proof (done_lf k s1 s' S) as Hlf.
    destruct (done_not_start k s1 s' S) as [N1 N2].
    destruct (step_frame_a k s1 (Bb k) s' N1 N2 (or_intror S)) as (F1 & F2 & F3 & _ & _).
    pose proof (done_Ib k s1 s' ltac:(lia) Bq S) as DB.
    pose proof (done_Ic k s1 s' ltac:(lia) Bq C S) as DC.
    pose proof (done_Id k s1 s' D S) as DD.
    pose proof (done_re k s1 s' Bq S) as DR.
    (* the method *)
    assert (GA : exists a e, s_rs s1 = PAt a /\ s_me s1 = PAt e /\ p0 <= a <= e /\ e + 1 < k /\
                  allbb is_mchar a (e + 1) /\ Bb (e + 1) = 32 /\
                  s_method s1 = mval (sub bs a (e + 1)) /\
                  allbb (fun c => (c =? 13) || (c =? 10)) p0 a)
      by (unfold Ia in A; destruct (s_q s1); try contradiction; exact A).
    destruct GA as (a & e & A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8).
    rewrite <- F1 in A1. rewrite <- F2 in A2. rewrite <- F3 in A7.
    (* the URI and the version *)
    assert (GB : uri_set k s' /\
                 ((s_major s' * 1000 + s_minor s' = 9 /\ s_method s' = M_GET /\ s_hp s' = PNull) \/
                  (1000 <= s_major s' * 1000 + s_minor s' <= 1999 /\ s_hp s' <> PNull))).
    { destruct DB as [(U & M1 & M2 & M3)|(U & M1 & M2 & M3)].
      - split; [exact U|]. right. split; [lia | exact M3].
      - rewrite M1, M2 in R. change (0 * 1000 + 9 =? 9) with true in R. cbn [andb] in R.
        destruct (s_method s' =? M_GET) eqn:EG; [|discriminate R].
        apply Z.eqb_eq in EG.
        destruct U as [[_ U]|[U _]]; [|rewrite EG in U; discriminate U].
        split; [exact U|]. left. rewrite M1, M2. auto. }
    destruct GB as ((u & v & U1 & U2 & U3 & U4 & U5) & GV).
    (* the order of the method and the URI *)
    assert (GD : e + 1 < u).
    { unfold Id in DD. st_simpl. destruct DD as (e' & D1 & _ & D2 & _).
      rewrite A2 in D1. injection D1 as <-. apply D2. exact U1. }
    (* the flags *)
    assert (GC : fin_c k s').
    { destruct DC as [[C1 _]|C1]; [rewrite U1 in C1; discriminate C1 | exact C1]. }
    exists k, a, e, u, v, (s_major s' * 1000 + s_minor s'). cbv zeta.
    assert (Hfin : forall re', fin_c k (set_q (set_re s' re') QStart)).
    { intro re'. eapply fin_c_mono; [ | | | | | | | | | exact GC]; st_simpl;
        first [reflexivity | lia]. }
    destruct DR as [DR|DR]; rewrite DR; st_simpl;
      repeat match goal with |- _ /\ _ => split end; auto; try lia;
      try (eapply fin_c_mono; [ | | | | | | | | | exact GC]; st_simpl; first [reflexivity | lia]).
  - exfalso. apply run_err_rc in E. unfold NGX_OK in R. lia.
Qed.

Lemma sub_hd u pe : 0 <= u < pe -> pe <= blen bs -> hd 0 (sub bs u pe) = Bb u.
Proof.
  intros Hu Hp. unfold sub. rewrite skipn_B by lia.
  replace (Z.to_nat (pe - u)) with (S (Z.to_nat (pe - u - 1))) by lia. reflexivity.
Qed.

(** The class of CVE-2013-4547: the URI handed to the rest of nginx is not
    empty and has no space, no control character (NUL included) and no
    DEL. *)
Corollary ok_uri :
  0 <= p0 <= blen bs ->
  r_rc (parse bs p0 fresh) = NGX_OK ->
  exists u v,
    s_us (r_st (parse bs p0 fresh)) = PAt u /\ s_ue (r_st (parse bs p0 fresh)) = PAt v /\
    p0 <= u < v /\ v < blen bs /\
    forall x, u <= x < v -> 32 < Bb x /\ Bb x <> 127.
Proof.
  intros Hp R. destruct (ok_line Hp R) as (k & a & e & u & v & ver & H). cbv zeta in H.
  destruct H as (_ & _ & Hk & _ & _ & _ & _ & Ha & He & _ & _ & _ & _ & U1 & U2 & U3 & U4 & _).
  exists u, v. repeat split; auto; try lia.
  - specialize (U4 x ltac:(lia)). unfold uric in U4. apply andb_true_iff in U4.
    destruct U4 as [U4 _]. apply Z.ltb_lt in U4. exact U4.
  - specialize (U4 x ltac:(lia)). unfold uric in U4. apply andb_true_iff in U4.
    destruct U4 as [_ U4]. apply negb_true_iff, Z.eqb_neq in U4. exact U4.
Qed.

(** What ngx_http_process_request_uri relies on when none of
    [complex_uri], [quoted_uri], [empty_path_in_uri] is set and it uses the
    URI as it is: the path [u .. pe) is in normal form, [args_start] is NULL
    (then the path is the whole URI) or the byte after the [?] at [pe]
    (then there is no [#] after it), and [uri_ext] and [plus_in_uri] are
    what a scan of the path gives. *)
Corollary ok_normal :
  0 <= p0 <= blen bs ->
  r_rc (parse bs p0 fresh) = NGX_OK ->
  let f := r_st (parse bs p0 fresh) in
  s_cx f = false -> s_qu f = false -> s_em f = false ->
  exists u v pe,
    s_us f = PAt u /\ s_ue f = PAt v /\ u < pe <= v /\
    normal_path (sub bs u pe) /\
    s_ux f = ext_scan u (sub bs u pe) /\ s_pl f = has_plus (sub bs u pe) /\
    ((s_as f = PNull /\ pe = v) \/
     (s_as f = PAt (pe + 1) /\ Bb pe = 63 /\ allbb nohash (pe + 1) v)).
Proof.
  intros Hp R f F1 F2 F3. subst f.
  destruct (ok_line Hp R) as (k & a & e & u & v & ver & H). cbv zeta in H.
  destruct H as (_ & _ & Hk & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & U1 & U2 & U3 & _ & _ & _ & FC).
  destruct (FC (conj F1 (conj F2 F3))) as (u' & v' & V1 & V2 & V3 & V4 & V5).
  rewrite U1 in V1. injection V1 as <-. rewrite U2 in V2. injection V2 as <-.
  destruct V5 as [(Has & Pb & Pn & Px & Pp)|(x & Has & Hx & Hq & (Pb & Pn & Px & Pp) & Hh)].
  - exists u, v, v. repeat split; auto; try lia.
    rewrite sub_hd by lia. exact Pb.
  - assert (u <> x - 1) by (intro E; rewrite <- E in Hq; lia).
    exists u, v, (x - 1). replace (x - 1 + 1) with x by lia.
    repeat split; auto; try lia.
    rewrite sub_hd by lia. exact Pb.
Qed.

(** ** CONNECT: the port *)

(** [h .. z) is a host, a [:] at [j] and at least one digit. *)
Definition port_ok (h z : Z) : Prop :=
  exists j, h <= j /\ j + 1 < z /\ Bb j = 58 /\ allbb is_digit (j + 1) z.

(** For CONNECT: where [host_start] is, and from [sw_port] on, the [:] and
    the digits before [p] or before [host_end]. *)
Definition Ie (k : Z) (s : st) : Prop :=
  s_method s = M_CONNECT ->
  match s_q s with
  | QHost | QHostEnd | QIpLit => exists h, s_hs s = PAt h /\ h < k
  | QPortStart => exists h, s_hs s = PAt h /\ h < k /\ Bb (k - 1) = 58
  | QPort => exists h, s_hs s = PAt h /\ port_ok h k
  | QHttp09 | QH | QHT | QHTT | QHTTP | QFirstMajor | QMajor | QFirstMinor | QMinor
  | QSpAfterDigit | QAlmost => exists h z, s_hs s = PAt h /\ s_he s = PAt z /\ port_ok h z
  | _ => True
  end.

Ltac ie_solve k :=
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  | H : exists _, _ |- _ => destruct H
  end;
  first [ exact I
        | solve [exfalso; first [congruence | unfold M_UNKNOWN, M_CONNECT in *; lia]]
        | solve [eexists; split; [first [reflexivity | eassumption] | lia]]
        | solve [eexists; split; [first [reflexivity | eassumption]|];
                 split; [lia | replace (k + 1 - 1) with k by lia; assumption]]
        | solve [eexists; split; [eassumption|];
                 exists (k - 1); split; [lia|]; split; [lia|]; split; [assumption|];
                 replace (k - 1 + 1) with k by lia; apply allb_one; assumption]
        | solve [eexists; split; [eassumption|];
                 match goal with H : port_ok _ _ |- _ =>
                   let j := fresh "j" in destruct H as (j & ? & ? & ? & ?); exists j end;
                 split; [lia|]; split; [lia|]; split; [assumption|];
                 apply allb_snoc; assumption]
        | solve [do 2 eexists; split; [eassumption|]; split; [reflexivity|]; assumption]
        | solve [do 2 eexists; split; [eassumption|]; split; [eassumption|]; assumption] ].

Lemma step_Ie k s s' :
  0 <= k < blen bs -> Ib k s -> Ie k s -> step bs k s (Bb k) = RCont s' -> Ie (k + 1) s'.
Proof.
  intros Hk [Hp0 HB] H S. unfold Ie in H |- *.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    st_simpl; zb; try rewrite Q in HB; try rewrite Q in H; intro HM; rewrite ?Q;
    try specialize (H HM); ie_solve k.
Qed.

Lemma done_Ie k s s' :
  Ib k s -> Ie k s -> step bs k s (Bb k) = RDone s' ->
  s_method s' = M_CONNECT -> exists h z, s_hs s' = PAt h /\ s_he s' = PAt z /\ port_ok h z.
Proof.
  intros [Hp0 HB] H S. unfold Ie in H.
  revert S. unfold_step.
  destruct (s_q s) eqn:Q; intro S; step_cases S; try discriminate S; injection S as <-;
    st_simpl; zb; try rewrite Q in HB; try rewrite Q in H; intro HM; rewrite ?Q;
    try specialize (H HM); ie_solve k.
Qed.

(** CONNECT needs a port (RFC 9110 9.3.6, RFC 9112 3.2.3: authority-form
    = uri-host ":" port): on NGX_OK for a CONNECT request, the bytes
    [host_start .. host_end) are a host [h .. j) (possibly empty), the [:]
    at [j] and at least one digit, up to [host_end]. *)
Theorem ok_connect_port :
  0 <= p0 <= blen bs ->
  r_rc (parse bs p0 fresh) = NGX_OK ->
  s_method (r_st (parse bs p0 fresh)) = M_CONNECT ->
  exists h j z,
    s_hs (r_st (parse bs p0 fresh)) = PAt h /\ s_he (r_st (parse bs p0 fresh)) = PAt z /\
    h <= j /\ j + 1 < z /\ Bb j = 58 /\ allbb is_digit (j + 1) z.
Proof.
  intros Hp. unfold parse.
  assert (Step : forall k s s', 0 <= k < blen bs -> (Ib k s /\ Ie k s) ->
                   step bs k s (Bb k) = RCont s' -> Ib (k + 1) s' /\ Ie (k + 1) s').
  { intros k s s' Hk [B E] S. split; [eapply step_Ib | eapply step_Ie]; eauto. }
  assert (I0 : Ib p0 fresh /\ Ie p0 fresh).
  { destruct (Iall_fresh ltac:(lia)) as (_ & B & _ & _). split; [exact B|].
    unfold Ie, fresh. st_simpl. intros _. exact I. }
  pose proof (run_inv bs (fun k s => Ib k s /\ Ie k s) Step (Z.to_nat (blen bs - p0)) p0 fresh
                eq_refl Hp I0) as RI.
  destruct (run bs p0 (skipn (Z.to_nat p0) bs) fresh) as [k s|k s'|rc s] eqn:E;
    cbn [finish r_rc r_st]; intros R HM.
  - discriminate R.
  - destruct RI as (s1 & Hk & (B1 & E1) & S).
    assert (HM' : s_method s' = M_CONNECT) by (destruct (s_re s'); st_simpl; exact HM).
    destruct (done_Ie k s1 s' B1 E1 S HM') as (h & z & H1 & H2 & (j & J1 & J2 & J3 & J4)).
    exists h, j, z. destruct (s_re s'); st_simpl; repeat split; auto.
  - exfalso. apply run_err_rc in E. unfold NGX_OK in R. lia.
Qed.

End Props.

(** ** The host of an absolute-form or CONNECT request *)

(** In [sw_host] the parser takes letters, digits, [.] and [-]; in
    [sw_host_ip_literal], between [[] and []], also [:], [_], [~] and the
    sub-delims [! $ & ' ( ) * + , ; =]; after either, [:] and digits.  The
    bytes [host_start .. host_end) then go through ngx_http_validate_host
    ([SpecHost.host_model]), which is laxer about a name (it takes [_], [~],
    the sub-delims and [%] outside brackets too) and stricter about the
    rest: it declines an empty host, two dots in a row and a port above
    65535, which the request-line parser accepts.  [host_of] is the host
    the parser records for a request line; [None] if it rejects the line or
    records no host. *)
Definition host_of (line : string) : option (list Z) :=
  let l := str line in
  let r := parse l 0 fresh in
  if r_rc r =? NGX_OK then
    match s_hs (r_st r), s_he (r_st r) with
    | PAt h, PAt z => Some (sub l h z)
    | _, _ => None
    end
  else None.

Definition host_then (line : string) : option (list Z * option (Z * Z * bool)) :=
  match host_of line with
  | Some h => Some (h, SpecHost.host_model h)
  | None => None
  end.

Local Open Scope string_scope.

(** Accepted by both. *)
Example host_plain :
  host_then ("GET http://example.com:8080/ HTTP/1.1" ++ CRLF)
  = Some (str "example.com:8080", Some (11, 8080, false)).
Proof. vm_compute. reflexivity. Qed.
Example host_connect :
  host_then ("CONNECT example.com:443 HTTP/1.1" ++ CRLF)
  = Some (str "example.com:443", Some (11, 443, false)).
Proof. vm_compute. reflexivity. Qed.
Example host_empty_literal :
  host_then ("GET http://[]/ HTTP/1.1" ++ CRLF) = Some (str "[]", Some (2, 0, false)).
Proof. vm_compute. reflexivity. Qed.
Example host_empty_port :
  host_then ("GET http://h:/ HTTP/1.1" ++ CRLF) = Some (str "h:", Some (1, 0, false)).
Proof. vm_compute. reflexivity. Qed.

(** Accepted by the request-line parser, declined by ngx_http_validate_host
    (the request gets 400): an empty host, two dots, a port above 65535. *)
Example host_empty : host_then ("GET http:///x HTTP/1.1" ++ CRLF) = Some ([], None).
Proof. vm_compute. reflexivity. Qed.
Example host_dots : host_then ("GET http://a..b/ HTTP/1.1" ++ CRLF) = Some (str "a..b", None).
Proof. vm_compute. reflexivity. Qed.
Example host_port : host_then ("GET http://h:99999/ HTTP/1.1" ++ CRLF) = Some (str "h:99999", None).
Proof. vm_compute. reflexivity. Qed.

(** Rejected by the request-line parser although ngx_http_validate_host
    takes the same bytes in a Host header: [_] and [%] in a name. *)
Example host_underscore :
  (host_of ("GET http://a_b/ HTTP/1.1" ++ CRLF), SpecHost.host_model (str "a_b"))
  = (None, Some (3, 0, false)).
Proof. vm_compute. reflexivity. Qed.
Example host_percent :
  (host_of ("GET http://a%41/ HTTP/1.1" ++ CRLF), SpecHost.host_model (str "a%41"))
  = (None, Some (4, 0, false)).
Proof. vm_compute. reflexivity. Qed.

(** CONNECT needs a port; a scheme may be anything that looks like one. *)
Example connect_no_port : r_rc (ex ("CONNECT example.com HTTP/1.1" ++ CRLF)) = INVALID_REQUEST.
Proof. vm_compute. reflexivity. Qed.
(** Nor an empty one, nor one that does not start with a digit (since
    1.31.0); other methods still take both. *)
Example connect_empty_port :
  map (fun l => r_rc (ex (l ++ CRLF)))
      ["CONNECT example.com: HTTP/1.1"; "CONNECT example.com:x1 HTTP/1.1";
       "CONNECT [::1]: HTTP/1.1"; "CONNECT example.com:1 HTTP/1.1";
       "GET http://example.com:/ HTTP/1.1"; "GET http://example.com:x/ HTTP/1.1"]
  = [INVALID_REQUEST; INVALID_REQUEST; INVALID_REQUEST; NGX_OK; NGX_OK; INVALID_REQUEST].
Proof. vm_compute. reflexivity. Qed.
Example any_scheme : r_rc (ex ("GET h2+x.-://host/ HTTP/1.1" ++ CRLF)) = NGX_OK.
Proof. vm_compute. reflexivity. Qed.

(** ** Accepted beyond RFC 9112 (request-line = method SP request-target SP
    HTTP-version, HTTP-version = "HTTP/" DIGIT "." DIGIT, method = token) *)

Definition LFs' : string := String (ascii_of_nat 10) EmptyString.
Definition CRs : string := String (ascii_of_nat 13) EmptyString.

(** CR and LF in any mix before the request line. *)
Example lax_leading : r_rc (ex (CRLF ++ LFs' ++ CRs ++ CRLF ++ "GET / HTTP/1.1" ++ CRLF)) = NGX_OK.
Proof. vm_compute. reflexivity. Qed.
(** No version at all (HTTP/0.9), for GET only. *)
Example lax_09 : r_version (ex ("GET /" ++ CRLF)) = Some 9.
Proof. vm_compute. reflexivity. Qed.
(** Several spaces between the parts, and after the version; then
    [request_end] (the CR at 16) is after them: [$server_protocol] is
    ["HTTP/1.1  "]. *)
Example lax_spaces :
  let r := ex ("GET  /   HTTP/1.1  " ++ CRLF) in
  (r_rc r, s_hp (r_st r), s_re (r_st r)) = (NGX_OK, PAt 9, PAt 19).
Proof. vm_compute. reflexivity. Qed.
(** A bare LF ends the line. *)
Example lax_lf : r_rc (ex ("GET / HTTP/1.1" ++ LFs')) = NGX_OK.
Proof. vm_compute. reflexivity. Qed.
(** One to three digits of minor version: 1.999 is 1999, 1.01 is 1001. *)
Example lax_minor :
  map (fun v => r_version (ex ("GET / HTTP/" ++ v ++ CRLF))) ["1.999"; "1.01"; "1.00"; "1.9"]
  = [Some 1999; Some 1001; Some 1000; Some 1009].
Proof. vm_compute. reflexivity. Qed.
(** A method is any string of [A-Z], [_] and [-]; lower case and digits
    are rejected although RFC 9110 allows them. *)
Example lax_methods :
  map (fun m => r_rc (ex (m ++ " / HTTP/1.1" ++ CRLF))) ["_"; "-"; "M-SEARCH"; "get"; "PROPFIND2"]
  = [NGX_OK; NGX_OK; NGX_OK; INVALID_METHOD; INVALID_METHOD].
Proof. vm_compute. reflexivity. Qed.
(** A recognised method must match exactly; others keep NGX_HTTP_UNKNOWN. *)
Example lax_method_values :
  map (fun m => s_method (r_st (ex (m ++ " / HTTP/1.1" ++ CRLF)))) ["GET"; "GETX"; "GE"; "DELETE"; "DELETX"]
  = [M_GET; M_UNKNOWN; M_UNKNOWN; M_DELETE; M_UNKNOWN].
Proof. vm_compute. reflexivity. Qed.
(** Bytes from 0x80, and the double quote, [<], [>], backslash, [^],
    backquote, [{], [|] and [}] in the URI. *)
Example lax_bytes :
  r_rc (parse (str "GET /" ++ [128; 255; 34; 60; 62; 92; 94; 96; 123; 124; 125]
               ++ str (" HTTP/1.1" ++ CRLF)) 0 fresh) = NGX_OK.
Proof. vm_compute. reflexivity. Qed.
(** A tab is not a separator: after the method it is a bad method
    character, after the space a bad request. *)
Example strict_tab :
  (r_rc (ex ("GET" ++ String (ascii_of_nat 9) "/ HTTP/1.1" ++ CRLF)),
   r_rc (ex ("GET " ++ String (ascii_of_nat 9) "/ HTTP/1.1" ++ CRLF)))
  = (INVALID_METHOD, INVALID_REQUEST).
Proof. vm_compute. reflexivity. Qed.

