(** * The nginx request line, byte by byte (see [BridgeReqLine]).

    The simulation relation [R] between the two models' states and its
    preservation by one byte ([step_ok]).  The documentation of the
    result is in [BridgeReqLine.v].

    Original header:

    The nginx request line: the fv-http model is what the C code computes.

    Two models of [ngx_http_parse_request_line] (nginx 1.31.10) exist:
    - [NgxReqLine.ngx_reqline] (fv-http), read from the source by hand; its
      refinement to the deviation grammar [NgxRL] and the profile
      theorems are stated about it;
    - [SpecRequestLine.parse] (fv-nginx, pinned in [bridge/nginx/]), which
      the VST proof [Verif_request_line.body_ngx_http_parse_request_line]
      shows the compiled C code computes, call by call.

    [reqline_bridge]: on a whole request line, starting from a new request
    ([fresh]) at offset 0, the two agree on everything fv-http uses: the
    outcome (accept, reject, need more bytes), the bytes consumed, the
    method bytes ([request_start .. method_end]), the version, and the
    host that [ngx_http_process_request_line] hands to
    [ngx_http_validate_host] ([host_start .. host_end], [NgxReq.rl_host]).

    With [SpecProcessLine.reach_parse] (fv-nginx) a line that arrives in
    several reads, or is moved to a larger buffer, gives the same result
    as one call on the whole line, so this covers the caller too. *)

From Stdlib Require Import String List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require NgxReqLine NgxReq.
From NginxFV Require Import SpecRequestLine.
Import ListNotations.
Local Open Scope list_scope.

Module N := FvHttp.NgxReqLine.
Local Open Scope nat_scope.

(** ** Bytes as the C model sees them *)

Definition bz (b : byte) : Z := Z.of_nat (Byte.to_nat b).
Definition zs (x : bytes) : list Z := map bz x.
(** The bytes [i .. j) of [x]. *)
Definition sl (x : bytes) (i j : nat) : bytes := firstn (j - i) (skipn i x).

Lemma sl_snoc x i j : i <= j -> j < length x -> sl x i (S j) = sl x i j ++ [nth j x x00].
Proof.
  intros Hi Hj. unfold sl. replace (S j - i) with (S (j - i)) by lia.
  assert (G : forall (l : bytes) n, n < length l -> firstn (S n) l = firstn n l ++ [nth n l x00]).
  { induction l as [|a l IH]; intros n Hn; simpl in *; [lia|].
    destruct n as [|n]; [reflexivity|]. simpl. f_equal. apply IH. lia. }
  rewrite G by (rewrite length_skipn; lia). f_equal. f_equal.
  rewrite nth_skipn. f_equal. lia.
Qed.

Lemma sl_nil x i : sl x i i = [].
Proof. unfold sl. rewrite Nat.sub_diag. reflexivity. Qed.

Lemma sl_one x i : i < length x -> sl x i (S i) = [nth i x x00].
Proof. intro H. rewrite sl_snoc, sl_nil by lia. reflexivity. Qed.

Lemma sl_app x i j l : i <= j -> j <= l -> sl x i l = sl x i j ++ sl x j l.
Proof.
  intros H1 H2. unfold sl.
  rewrite <- (firstn_skipn (j - i) (firstn (l - i) (skipn i x))).
  rewrite firstn_firstn. replace (Init.Nat.min (j - i) (l - i)) with (j - i) by lia.
  f_equal. rewrite skipn_firstn_comm, skipn_skipn. f_equal; [lia|]. f_equal. lia.
Qed.

Lemma sl_cons x i j : i < j -> j <= length x -> sl x i j = nth i x x00 :: sl x (S i) j.
Proof.
  intros H1 H2. rewrite (sl_app x i (S i) j) by lia. rewrite sl_one by lia. reflexivity.
Qed.

Lemma length_sl x i j : j <= length x -> length (sl x i j) = j - i.
Proof. intro H. unfold sl. rewrite length_firstn, length_skipn. lia. Qed.

Lemma zs_app a b : zs (a ++ b) = zs a ++ zs b.
Proof. apply map_app. Qed.

Lemma mbytes_sl x r0 k :
  r0 <= k -> mbytes (zs x) (PAt (Z.of_nat r0)) (Z.of_nat k) = zs (sl x r0 k).
Proof.
  intro H. unfold mbytes, sl, zs. rewrite Nat2Z.id.
  replace (Z.to_nat (Z.of_nat k - Z.of_nat r0)) with (k - r0) by lia.
  rewrite <- firstn_map, <- skipn_map. reflexivity.
Qed.

Lemma skipn_cons_nth (x : bytes) k : k < length x -> skipn k x = nth k x x00 :: skipn (S k) x.
Proof.
  revert x. induction k as [|k IH]; intros [|a x] H; simpl in *; try lia; auto.
  apply IH. lia.
Qed.

(** ** Methods *)

(** The value [r->method] gets for the method bytes [l]. *)
Definition mval (l : bytes) : Z :=
  match method_of (zs l) with Some v => v | None => M_UNKNOWN end.

Lemma zs_inj (a b : bytes) : zs a = zs b -> a = b.
Proof.
  revert b. induction a as [|c a IH]; intros [|d b] H; simpl in H; try discriminate; auto.
  injection H as H1 H2. f_equal; [|auto].
  unfold bz in H1. apply Nat2Z.inj in H1.
  assert (E : Some c = Some d) by (rewrite <- (Byte.of_to_nat c), <- (Byte.of_to_nat d), H1; reflexivity).
  congruence.
Qed.

Lemma lookup_val l v : method_of l = Some v ->
  exists n, In (n, v) methods /\ l = n.
Proof.
  unfold method_of. generalize methods as tbl. induction tbl as [|[n w] tbl IH]; simpl; [discriminate|].
  destruct (leqb l n) eqn:E.
  - intro H. injection H as <-. exists n. split; [left; reflexivity|]. apply leqb_eq. exact E.
  - intro H. destruct (IH H) as (n' & Hin & ->). exists n'. split; [right|]; auto.
Qed.

Lemma in_connect n : In (n, M_CONNECT) methods -> n = str "CONNECT"%string.
Proof.
  unfold methods. cbn [In].
  intro H; repeat (destruct H as [H|H]; [injection H; intros; subst; first [reflexivity | discriminate]|]);
  contradiction.
Qed.

Lemma in_get n : In (n, M_GET) methods -> n = str "GET"%string.
Proof.
  unfold methods. cbn [In].
  intro H; repeat (destruct H as [H|H]; [injection H; intros; subst; first [reflexivity | discriminate]|]);
  contradiction.
Qed.

Lemma unknown_not_in n : ~ In (n, M_UNKNOWN) methods.
Proof.
  unfold methods. cbn [In].
  intro H; repeat (destruct H as [H|H]; [injection H; intros; subst; discriminate|]);
  contradiction.
Qed.

Lemma mval_connect_iff l : (mval l =? M_CONNECT)%Z = true <-> zs l = str "CONNECT"%string.
Proof.
  unfold mval. split.
  - destruct (method_of (zs l)) as [w|] eqn:E; intro Hw; apply Z.eqb_eq in Hw; [|discriminate].
    subst w. destruct (lookup_val _ _ E) as (n & Hn & ->). apply in_connect, Hn.
  - intro H. rewrite H. reflexivity.
Qed.

Lemma mval_get_iff l : (mval l =? M_GET)%Z = true <-> zs l = str "GET"%string.
Proof.
  unfold mval. split.
  - destruct (method_of (zs l)) as [w|] eqn:E; intro Hw; apply Z.eqb_eq in Hw; [|discriminate].
    subst w. destruct (lookup_val _ _ E) as (n & Hn & ->). apply in_get, Hn.
  - intro H. rewrite H. reflexivity.
Qed.

Lemma bytes_eqb_iff a b : bytes_eqb a b = true <-> a = b.
Proof. apply bytes_eqb_eq. Qed.

Lemma str_connect : str "CONNECT"%string = zs (rev N.connect_rev).
Proof. vm_compute. reflexivity. Qed.
Lemma str_get : str "GET"%string = zs N.get_bytes.
Proof. vm_compute. reflexivity. Qed.

Lemma is_connect_mval m : N.is_connect m = (mval (rev m) =? M_CONNECT)%Z.
Proof.
  apply eq_true_iff_eq. rewrite mval_connect_iff, str_connect.
  unfold N.is_connect. rewrite bytes_eqb_iff. split.
  - intros ->. reflexivity.
  - intro H. apply zs_inj in H. rewrite <- (rev_involutive m), H, rev_involutive. reflexivity.
Qed.

Lemma is_get_mval m : bytes_eqb m N.get_bytes = (mval m =? M_GET)%Z.
Proof.
  apply eq_true_iff_eq. rewrite mval_get_iff, str_get, bytes_eqb_iff. split.
  - intros ->. reflexivity.
  - intro H. apply zs_inj in H. exact H.
Qed.

(** What the QMethod state stores at the space. *)
Lemma method_store l :
  match method_of (zs l) with
  | Some v => v = mval l /\ (v =? M_CONNECT)%Z = N.is_connect (rev l)
  | None => mval l = M_UNKNOWN /\ N.is_connect (rev l) = false
  end.
Proof.
  rewrite is_connect_mval, rev_involutive. unfold mval.
  destruct (method_of (zs l)); split; reflexivity.
Qed.

(** ** Byte classes that do not compute well symbolically *)

Lemma bz_range c : (0 <= bz c <= 255)%Z.
Proof. unfold bz. pose proof (Byte.to_nat_bounded c). lia. Qed.

Lemma usual_bz c : is_usual (bz c) = negb (unusual (bz c)).
Proof. apply usual_spec, bz_range. Qed.

Lemma n_usual c : N.usual c = negb (unusual (bz c)).
Proof. destruct c; vm_compute; reflexivity. Qed.

Lemma n_alpha c : N.is_alpha c = is_alpha (bz c).
Proof. destruct c; vm_compute; reflexivity. Qed.

(** ** The simulation *)

(** Bytes of a scheme: neither [:] nor [/]. *)
Definition nocs (u : bytes) : Prop := Forall (fun b => b <> x3a /\ b <> x2f) u.
(** Bytes of a host and port: neither [/] nor [?]. *)
Definition nopq (u : bytes) : Prop := Forall (fun b => b <> x2f /\ b <> x3f) u.
Definition css : bytes := [x3a; x2f; x2f].

Section Sim.
Variable x : bytes.
Local Notation B k := (nth k x x00).
Local Notation Zn := Z.of_nat.

(** No host fields yet. *)
Definition Pre (s : st) : Prop := s_ss s = PNull /\ s_hs s = PNull /\ s_he s = PNull.

(** The method, once its space has been read. *)
Definition MF (m : bytes) (s : st) : Prop :=
  exists r0, s_rs s = PAt (Zn r0) /\ s_me s = PAt (Zn (r0 + length m) - 1)%Z /\
    rev m = sl x r0 (r0 + length m) /\ s_method s = mval (rev m) /\ m <> [].

(** A host being read (states [sw_host_start] to [sw_port]). *)
Definition HostF (m t : bytes) (k : nat) (s : st) : Prop :=
  s_he s = PNull /\ exists ts, ts + length t = k /\ rev t = sl x ts k /\
  if N.is_connect m then s_ss s = PNull /\ s_hs s = PAt (Zn ts)
  else exists h sch, s_ss s = PAt (Zn ts) /\ s_hs s = PAt (Zn h) /\ h <= k /\
         rev t = sch ++ css ++ sl x h k /\ sch <> [] /\ nocs sch /\ nopq (sl x h k).

(** A path being read (no CONNECT here). *)
Definition PathF (t : bytes) (k : nat) (s : st) : Prop :=
  exists ts, ts + length t = k /\ rev t = sl x ts k /\
  ((Pre s /\ exists u, rev t = x2f :: u) \/
   (exists h z sch, s_ss s = PAt (Zn ts) /\ s_hs s = PAt (Zn h) /\ s_he s = PAt (Zn z) /\
      h <= z < k /\ rev t = sch ++ css ++ sl x h k /\ sch <> [] /\ nocs sch /\
      nopq (sl x h z) /\ (B z = x2f \/ B z = x3f))).

(** The target has been read. *)
Definition EndF (m t : bytes) (s : st) : Prop :=
  if N.is_connect m then
    exists ts, s_ss s = PNull /\ s_hs s = PAt (Zn ts) /\ s_he s = PAt (Zn (ts + length t)) /\
      rev t = sl x ts (ts + length t)
  else (Pre s /\ exists u, rev t = x2f :: u) \/
       (exists h z sch r, s_hs s = PAt (Zn h) /\ s_he s = PAt (Zn z) /\
          rev t = sch ++ css ++ r /\ sch <> [] /\ nocs sch /\ NgxReq.upto_path r = sl x h z).

Definition Maj0 (s : st) : Prop := s_major s = 0%Z.

Definition R (k : nat) (r : N.rst) (s : st) : Prop :=
  match r with
  | N.RStart => s_q s = QStart /\ Pre s /\ Maj0 s /\ s_method s = M_UNKNOWN
  | N.RMethod m => s_q s = QMethod /\ Pre s /\ Maj0 s /\ s_method s = M_UNKNOWN /\
      exists r0, s_rs s = PAt (Zn r0) /\ r0 + length m = k /\ rev m = sl x r0 k /\ m <> []
  | N.RSpBeforeUri m => s_q s = QSpUri /\ Pre s /\ Maj0 s /\ MF m s /\ N.is_connect m = false
  | N.RSpBeforeHost m => s_q s = QSpHost /\ Pre s /\ Maj0 s /\ MF m s /\ N.is_connect m = true
  | N.RSchema m t => s_q s = QSchema /\ Maj0 s /\ MF m s /\ N.is_connect m = false /\
      s_hs s = PNull /\ s_he s = PNull /\
      exists ts, s_ss s = PAt (Zn ts) /\ ts + length t = k /\ rev t = sl x ts k /\ t <> [] /\ nocs t
  | N.RSchemaSlash m t => s_q s = QSchemaSl /\ Maj0 s /\ MF m s /\ N.is_connect m = false /\
      s_hs s = PNull /\ s_he s = PNull /\
      exists ts sch, s_ss s = PAt (Zn ts) /\ ts + length t = k /\ rev t = sl x ts k /\
        rev t = sch ++ [x3a] /\ sch <> [] /\ nocs sch
  | N.RSchemaSlash2 m t => s_q s = QSchemaSlSl /\ Maj0 s /\ MF m s /\ N.is_connect m = false /\
      s_hs s = PNull /\ s_he s = PNull /\
      exists ts sch, s_ss s = PAt (Zn ts) /\ ts + length t = k /\ rev t = sl x ts k /\
        rev t = sch ++ [x3a; x2f] /\ sch <> [] /\ nocs sch
  | N.RHostStart m t => s_q s = QHostStart /\ Maj0 s /\ MF m s /\ N.is_connect m = false /\
      s_hs s = PNull /\ s_he s = PNull /\
      exists ts sch, s_ss s = PAt (Zn ts) /\ ts + length t = k /\ rev t = sl x ts k /\
        rev t = sch ++ css /\ sch <> [] /\ nocs sch
  | N.RHost m t => s_q s = QHost /\ Maj0 s /\ MF m s /\ HostF m t k s
  | N.RHostEnd m t => s_q s = QHostEnd /\ Maj0 s /\ MF m s /\ HostF m t k s
  | N.RHostIp m t => s_q s = QIpLit /\ Maj0 s /\ MF m s /\ HostF m t k s
  | N.RPortStart m t => s_q s = QPortStart /\ Maj0 s /\ MF m s /\ HostF m t k s
  | N.RPort m t => s_q s = QPort /\ Maj0 s /\ MF m s /\ HostF m t k s
  | N.RAfterSlash m t => s_q s = QAfterSlash /\ Maj0 s /\ MF m s /\ N.is_connect m = false /\ PathF t k s
  | N.RCheckUri m t => s_q s = QCheckUri /\ Maj0 s /\ MF m s /\ N.is_connect m = false /\ PathF t k s
  | N.RUri m t => s_q s = QUri /\ Maj0 s /\ MF m s /\ N.is_connect m = false /\ PathF t k s
  | N.RHttp09 m t => s_q s = QHttp09 /\ Maj0 s /\ MF m s /\ EndF m t s
  | N.RH m t => s_q s = QH /\ Maj0 s /\ MF m s /\ EndF m t s
  | N.RHT m t => s_q s = QHT /\ Maj0 s /\ MF m s /\ EndF m t s
  | N.RHTT m t => s_q s = QHTT /\ Maj0 s /\ MF m s /\ EndF m t s
  | N.RHTTP m t => s_q s = QHTTP /\ Maj0 s /\ MF m s /\ EndF m t s
  | N.RFirstMajor m t => s_q s = QFirstMajor /\ Maj0 s /\ MF m s /\ EndF m t s
  | N.RMajor m t maj => s_q s = QMajor /\ s_major s = Zn maj /\ maj <= 1 /\ MF m s /\ EndF m t s
  | N.RFirstMinor m t maj => s_q s = QFirstMinor /\ s_major s = Zn maj /\ MF m s /\ EndF m t s
  | N.RMinor m t maj mi => s_q s = QMinor /\ s_major s = Zn maj /\ s_minor s = Zn mi /\ MF m s /\ EndF m t s
  | N.RSpAfterDigit m t maj mi =>
      s_q s = QSpAfterDigit /\ s_major s = Zn maj /\ s_minor s = Zn mi /\ MF m s /\ EndF m t s
  | N.RAlmost m t maj mi => s_q s = QAlmost /\ s_major s = Zn maj /\ s_minor s = Zn mi /\ MF m s /\ EndF m t s
  end.

(** At the LF that ends the line. *)
Definition Fin (m t : bytes) (maj mi : nat) (s : st) : Prop :=
  s_major s = Zn maj /\ s_minor s = Zn mi /\ MF m s /\ EndF m t s.

Definition step_rel (k : nat) (r : N.rst) (s : st) : Prop :=
  match N.rstep r (B k), step (zs x) (Zn k) s (bz (B k)) with
  | N.RNext r', RCont s' => R (S k) r' s'
  | N.RDone m t maj mi, RDone s' => Fin m t maj mi s'
  | N.RInvalid, RErr _ _ => True
  | _, _ => False
  end.


(** *** Moving the facts along *)

Lemma beq_ne a b : a <> b -> byte_eqb a b = false.
Proof. intro H. destruct (byte_eqb a b) eqn:E; [apply byte_eqb_eq in E; congruence|reflexivity]. Qed.

Lemma upto_path_nopq u : nopq u -> NgxReq.upto_path u = u.
Proof.
  induction 1 as [|b u [H1 H2] _ IH]; [reflexivity|]. cbn [NgxReq.upto_path].
  rewrite (beq_ne _ _ H1), (beq_ne _ _ H2). simpl. f_equal. exact IH.
Qed.

Lemma upto_path_stop u b v : nopq u -> (b = x2f \/ b = x3f) -> NgxReq.upto_path (u ++ b :: v) = u.
Proof.
  intros Hu Hb. induction Hu as [|a u [H1 H2] _ IH].
  - destruct Hb as [-> | ->]; reflexivity.
  - cbn [NgxReq.upto_path app].
    rewrite (beq_ne _ _ H1), (beq_ne _ _ H2). simpl. f_equal. exact IH.
Qed.

Lemma nopq_snoc u c : nopq u -> c <> x2f -> c <> x3f -> nopq (u ++ [c]).
Proof. intros H H1 H2. apply Forall_app. split; [exact H|]. constructor; [split; assumption|constructor]. Qed.

Lemma nocs_snoc u c : nocs u -> c <> x3a -> c <> x2f -> nocs (u ++ [c]).
Proof. intros H H1 H2. apply Forall_app. split; [exact H|]. constructor; [split; assumption|constructor]. Qed.

Lemma rev_cons_sl t c ts k : k < length x -> ts <= k -> c = B k -> rev t = sl x ts k ->
  rev (c :: t) = sl x ts (S k).
Proof. intros Hk Hts -> H. simpl. rewrite H, sl_snoc by lia. reflexivity. Qed.

Lemma mf_keep m s s' : MF m s -> s_rs s' = s_rs s -> s_me s' = s_me s -> s_method s' = s_method s -> MF m s'.
Proof. intros (r0 & H1 & H2 & H3 & H4 & H5) E1 E2 E3. exists r0. rewrite E1, E2, E3. auto. Qed.

Lemma maj_keep s s' : Maj0 s -> s_major s' = s_major s -> Maj0 s'.
Proof. unfold Maj0. congruence. Qed.

Lemma pre_keep s s' : Pre s -> s_ss s' = s_ss s -> s_hs s' = s_hs s -> s_he s' = s_he s -> Pre s'.
Proof. unfold Pre. intros (? & ? & ?) ? ? ?. repeat split; congruence. Qed.

Lemma endf_keep m t s s' : EndF m t s -> s_ss s' = s_ss s -> s_hs s' = s_hs s -> s_he s' = s_he s -> EndF m t s'.
Proof.
  unfold EndF. intros H E1 E2 E3. rewrite E1, E2, E3. destruct (N.is_connect m); [exact H|].
  destruct H as [[P H]|H]; [left; split; [eapply pre_keep; eauto|exact H]|right].
  exact H.
Qed.

Lemma pathf_snoc k t s s' c : k < length x -> c = B k -> PathF t k s ->
  s_ss s' = s_ss s -> s_hs s' = s_hs s -> s_he s' = s_he s -> PathF (c :: t) (S k) s'.
Proof.
  intros Hk Hc (ts & L & T & H) E1 E2 E3. exists ts. simpl length.
  split; [lia|]. split; [apply (rev_cons_sl t c ts k); auto; lia|].
  destruct H as [[P (u & U)] | (h & z & sch & H1 & H2 & H3 & Hz & U & Hs & Hn & Hq & Hb)].
  - left. split; [eapply pre_keep; eauto|]. exists (u ++ [c]). simpl. rewrite U. reflexivity.
  - right. exists h, z, sch. rewrite E1, E2, E3.
    repeat split; auto; try lia.
    simpl. rewrite U, sl_snoc by lia. subst c. rewrite <- !app_assoc. reflexivity.
Qed.

Lemma pathf_end k m t s s' : k <= length x -> PathF t k s -> N.is_connect m = false ->
  s_ss s' = s_ss s -> s_hs s' = s_hs s -> s_he s' = s_he s -> EndF m t s'.
Proof.
  intros Hk (ts & L & T & H) Hc E1 E2 E3. unfold EndF. rewrite Hc.
  destruct H as [[P U] | (h & z & sch & H1 & H2 & H3 & Hz & U & Hs & Hn & Hq & Hb)].
  - left. split; [eapply pre_keep; eauto|exact U].
  - right. exists h, z, sch, (sl x h k). rewrite E2, E3. repeat split; auto.
    rewrite (sl_app x h z k) by lia. rewrite (sl_cons x z k) by lia.
    apply upto_path_stop; assumption.
Qed.

(** Entering the path after a host. *)
Lemma host_path k m t s s' c : k < length x -> c = B k -> (c = x2f \/ c = x3f) ->
  HostF m t k s -> N.is_connect m = false ->
  s_ss s' = s_ss s -> s_hs s' = s_hs s -> s_he s' = PAt (Z.of_nat k) -> PathF (c :: t) (S k) s'.
Proof.
  intros Hk Hc Hpq (He & ts & L & T & H) Hm E1 E2 E3. rewrite Hm in H.
  destruct H as (h & sch & H1 & H2 & Hh & U & Hs & Hn & Hq).
  exists ts. simpl length. split; [lia|]. split; [apply (rev_cons_sl t c ts k); auto; lia|].
  right. exists h, k, sch. rewrite E1, E2, E3. repeat split; auto; try lia.
  - simpl. rewrite U, sl_snoc by lia. subst c. rewrite <- !app_assoc. reflexivity.
  - subst c. exact Hpq.
Qed.

(** The target ends after a host (a space). *)
Lemma host_end k m t s s' : k <= length x -> HostF m t k s ->
  s_ss s' = s_ss s -> s_hs s' = s_hs s -> s_he s' = PAt (Z.of_nat k) -> EndF m t s'.
Proof.
  intros Hk (He & ts & L & T & H) E1 E2 E3. unfold EndF. rewrite E1, E2, E3.
  destruct (N.is_connect m).
  - destruct H as (H1 & H2). exists ts. rewrite H1, H2, <- L. repeat split; auto. rewrite L. exact T.
  - destruct H as (h & sch & H1 & H2 & Hh & U & Hs & Hn & Hq).
    right. exists h, k, sch, (sl x h k). rewrite H2. repeat split; auto.
    apply upto_path_nopq, Hq.
Qed.

Lemma hostf_snoc k m t s s' c : k < length x -> c = B k -> c <> x2f -> c <> x3f ->
  HostF m t k s -> s_ss s' = s_ss s -> s_hs s' = s_hs s -> (s_he s' = PNull \/ s_he s' = s_he s) ->
  HostF m (c :: t) (S k) s'.
Proof.
  intros Hk Hc H1 H2 (He & ts & L & T & H) E1 E2 E3. split; [destruct E3 as [E3|E3]; congruence|].
  exists ts. simpl length. split; [lia|]. split; [apply (rev_cons_sl t c ts k); auto; lia|].
  rewrite E1, E2. destruct (N.is_connect m); [exact H|].
  destruct H as (h & sch & G1 & G2 & Hh & U & Hs & Hn & Hq).
  exists h, sch. repeat split; auto; try lia.
  - simpl. rewrite U, sl_snoc by lia. subst c. rewrite <- !app_assoc. reflexivity.
  - rewrite sl_snoc by lia. subst c. apply nopq_snoc; assumption.
Qed.

Lemma mf_method m s : MF m s -> s_method s = mval (rev m).
Proof. intros (r0 & _ & _ & _ & H & _). exact H. Qed.

(** The method's space. *)
Lemma mf_new m s s' r0 k : s_rs s = PAt (Z.of_nat r0) -> r0 + length m = k -> rev m = sl x r0 k -> m <> [] ->
  s_rs s' = s_rs s -> s_me s' = PAt (Z.of_nat k - 1) -> s_method s' = mval (rev m) -> MF m s'.
Proof.
  intros H1 H2 H3 H4 E1 E2 E3. exists r0. rewrite E1, E2, E3, H2. auto.
Qed.

Lemma method_first (v : pv) k c : k < length x -> c = B k -> v = PAt (Z.of_nat k) ->
  exists r0, v = PAt (Z.of_nat r0) /\ r0 + length [c] = S k /\ rev [c] = sl x r0 (S k) /\ [c] <> [].
Proof.
  intros Hk -> E. exists k. rewrite E. simpl. rewrite sl_one by exact Hk.
  split; [reflexivity|split; [lia|split; [reflexivity|discriminate]]].
Qed.

Lemma method_more m s (v : pv) k c r0 : k < length x -> c = B k -> s_rs s = PAt (Z.of_nat r0) ->
  r0 + length m = k -> rev m = sl x r0 k -> v = s_rs s ->
  exists r1, v = PAt (Z.of_nat r1) /\ r1 + length (c :: m) = S k /\ rev (c :: m) = sl x r1 (S k) /\ c :: m <> [].
Proof.
  intros Hk Hc E L T E'. exists r0. rewrite E', E. simpl length.
  split; [reflexivity|split; [lia|split; [apply rev_cons_sl; auto; lia|discriminate]]].
Qed.

Lemma path_origin s' k c : k < length x -> c = B k -> c = x2f -> Pre s' -> PathF [c] (S k) s'.
Proof.
  intros Hk Hc E P. exists k. simpl length. split; [lia|]. split.
  - simpl. rewrite sl_one by exact Hk. rewrite Hc. reflexivity.
  - left. split; [exact P|]. exists []. rewrite E. reflexivity.
Qed.

Lemma nocs_one c : c <> x3a -> c <> x2f -> nocs [c].
Proof. intros. constructor; [split; assumption|constructor]. Qed.

Lemma schema_first k c : k < length x -> c = B k ->
  k + length [c] = S k /\ rev [c] = sl x k (S k) /\ [c] <> [].
Proof. intros Hk ->. simpl. rewrite sl_one by exact Hk. split; [lia|split; [reflexivity|discriminate]]. Qed.

Lemma nocs_rev t : nocs t -> nocs (rev t).
Proof. unfold nocs. intro H. apply Forall_rev, H. Qed.

Lemma schema_more t k c ts : k < length x -> c = B k -> ts + length t = k -> rev t = sl x ts k ->
  ts + length (c :: t) = S k /\ rev (c :: t) = sl x ts (S k).
Proof. intros Hk Hc L T. simpl length. split; [lia|]. apply rev_cons_sl; auto; lia. Qed.

Lemma hoststart_hostf m t k s' ts sch : N.is_connect m = false ->
  ts + length t = k -> rev t = sl x ts k -> rev t = sch ++ css -> sch <> [] -> nocs sch ->
  s_ss s' = PAt (Z.of_nat ts) -> s_hs s' = PAt (Z.of_nat k) -> s_he s' = PNull -> HostF m t k s'.
Proof.
  intros Hc L T U Hs Hn E1 E2 E3. split; [exact E3|]. exists ts. repeat split; auto.
  rewrite Hc. exists k, sch. rewrite sl_nil, app_nil_r. repeat split; auto. constructor.
Qed.

Lemma connect_hostf m k s' : N.is_connect m = true -> k <= length x ->
  s_ss s' = PNull -> s_hs s' = PAt (Z.of_nat k) -> s_he s' = PNull -> HostF m [] k s'.
Proof.
  intros Hc Hk E1 E2 E3. split; [exact E3|]. exists k. rewrite Hc, sl_nil, Nat.add_0_r.
  repeat split; auto.
Qed.

Lemma schema_start (v : pv) k c : k < length x -> c = B k -> c <> x3a -> c <> x2f -> v = PAt (Z.of_nat k) ->
  exists ts, v = PAt (Z.of_nat ts) /\ ts + length [c] = S k /\ rev [c] = sl x ts (S k) /\ [c] <> [] /\ nocs [c].
Proof.
  intros Hk Hc H1 H2 E. exists k. destruct (schema_first k c Hk Hc) as (A & B' & C).
  repeat split; auto. apply nocs_one; assumption.
Qed.

Lemma schema_step (v : pv) t k c ts : k < length x -> c = B k -> c <> x3a -> c <> x2f ->
  ts + length t = k -> rev t = sl x ts k -> t <> [] -> nocs t -> v = PAt (Z.of_nat ts) ->
  exists ts, v = PAt (Z.of_nat ts) /\ ts + length (c :: t) = S k /\ rev (c :: t) = sl x ts (S k) /\
    c :: t <> [] /\ nocs (c :: t).
Proof.
  intros Hk Hc H1 H2 L T Hne Hn E. exists ts. destruct (schema_more t k c ts Hk Hc L T) as (A & B').
  repeat split; auto. discriminate. constructor; [split; assumption|exact Hn].
Qed.

Lemma schema_colon (v : pv) t k c ts : k < length x -> c = B k -> c = x3a ->
  ts + length t = k -> rev t = sl x ts k -> t <> [] -> nocs t -> v = PAt (Z.of_nat ts) ->
  exists ts sch, v = PAt (Z.of_nat ts) /\ ts + length (c :: t) = S k /\ rev (c :: t) = sl x ts (S k) /\
    rev (c :: t) = sch ++ [x3a] /\ sch <> [] /\ nocs sch.
Proof.
  intros Hk Hc Ec L T Hne Hn E. exists ts, (rev t). destruct (schema_more t k c ts Hk Hc L T) as (A & B').
  repeat split; auto.
  - simpl. rewrite Ec. reflexivity.
  - intro H. apply Hne. rewrite <- (rev_involutive t), H. reflexivity.
  - apply nocs_rev, Hn.
Qed.

Lemma schema_slash (v : pv) t k c ts sch suf : k < length x -> c = B k ->
  ts + length t = k -> rev t = sl x ts k -> rev t = sch ++ suf -> sch <> [] -> nocs sch ->
  v = PAt (Z.of_nat ts) ->
  exists ts sch', v = PAt (Z.of_nat ts) /\ ts + length (c :: t) = S k /\ rev (c :: t) = sl x ts (S k) /\
    rev (c :: t) = sch' ++ suf ++ [c] /\ sch' <> [] /\ nocs sch'.
Proof.
  intros Hk Hc L T U Hs Hn E. exists ts, sch. destruct (schema_more t k c ts Hk Hc L T) as (A & B').
  repeat split; auto. simpl. rewrite U, app_assoc. reflexivity.
Qed.

End Sim.

(** *** One byte *)

Arguments sl : simpl never.
Arguments mval : simpl never.
Arguments zs : simpl never.

Lemma z99 mi : (99 <? Z.of_nat mi)%Z = (99 <? mi).
Proof. apply eq_true_iff_eq. rewrite Z.ltb_lt, Nat.ltb_lt. lia. Qed.

Ltac prep Q :=
  unfold step_rel, step; rewrite Q;
  unfold N.rstep, N.host_start_step, N.host_step, N.host_end_step, N.port_step, N.port_rest, N.ip_char;
  rewrite ?usual_bz, ?n_usual, ?n_alpha.

Ltac pre_split :=
  match goal with
  | P : Pre ?s |- _ => let P1 := fresh "P" in let P2 := fresh "P" in let P3 := fresh "P" in
                          pose proof P as (P1 & P2 & P3)
  end.

Ltac close x k :=
  cbn [R]; try unfold Fin; repeat match goal with |- _ /\ _ => split end; st_simpl;
  try reflexivity; try assumption; try discriminate; try (unfold Maj0 in *; lia);
  first
  [ solve [eapply mf_keep; [eassumption|reflexivity|reflexivity|reflexivity]]
  | solve [eapply (pathf_snoc x k); [eassumption|eassumption|eassumption|reflexivity|reflexivity|reflexivity]]
  | solve [eapply (pathf_end x k); [lia|eassumption|eassumption|reflexivity|reflexivity|reflexivity]]
  | solve [eapply endf_keep; [eassumption|reflexivity|reflexivity|reflexivity]]
  | solve [eapply pre_keep; [eassumption|reflexivity|reflexivity|reflexivity]]
  | solve [eapply (hostf_snoc x k); [eassumption|eassumption|discriminate|discriminate|eassumption
                                    |reflexivity|reflexivity|first [right; reflexivity|left; st_simpl; first [reflexivity|assumption]]]]
  | solve [eapply (host_path x k); [eassumption|eassumption|first [left; reflexivity|right; reflexivity]
                                   |eassumption|assumption|reflexivity|reflexivity|reflexivity]]
  | solve [eapply (host_end x k); [lia|eassumption|reflexivity|reflexivity|reflexivity]]
  | idtac ].

Ltac byte_cases k c Ec := remember (nth k _ x00) as c eqn:Ec; destruct c.


(** One state at a time: every byte, by computation, then the facts. *)

Lemma st_start x k s : k < length x -> R x k N.RStart s -> step_rel x k N.RStart s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & P & M0 & Hm). pre_split. prep Q. byte_cases k c Ec; cbn. all: close x k.
    all: solve [eapply (method_first x _ k); [lia|eassumption|reflexivity]].
Qed.

Lemma st_method x k m s : k < length x -> R x k (N.RMethod m) s -> step_rel x k (N.RMethod m) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & P & M0 & Hm & r0 & Hrs & L & T & Hne). pre_split. prep Q.
    rewrite Hrs, mbytes_sl, <- T by lia.
    pose proof (method_store (rev m)) as MS. rewrite rev_involutive in MS.
    destruct (method_of (zs (rev m))) as [v|] eqn:Emo; destruct MS as [Mv Mc];
      [rewrite Mc|]; destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn.
    all: close x k.
    all: first
      [ solve [eapply (mf_new x m s _ r0 k); [eassumption|lia|eassumption|eassumption|reflexivity|reflexivity
                                            |st_simpl; congruence]]
      | solve [eapply (method_more x m s _ k _ r0); [lia|eassumption|eassumption|lia|eassumption|st_simpl; first [reflexivity|assumption]]] ].
Qed.

Lemma st_spuri x k m s : k < length x -> R x k (N.RSpBeforeUri m) s -> step_rel x k (N.RSpBeforeUri m) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & P & M0 & HM & Hc). pre_split. prep Q.
    all: byte_cases k c Ec; cbn.
    all: close x k.
    all: first
      [ solve [eapply (path_origin x); [lia|eassumption|reflexivity|eapply pre_keep; [eassumption|reflexivity..]]]
      | solve [eapply (schema_start x _ k); [lia|eassumption|discriminate|discriminate|reflexivity]] ].
Qed.

Lemma st_schema x k m t s : k < length x -> R x k (N.RSchema m t) s -> step_rel x k (N.RSchema m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & Hc & Hhs & Hhe & ts & Hss & L & T & Hne & Hn). prep Q.
    all: byte_cases k c Ec; cbn.
    all: close x k.
    all: first
      [ solve [eapply (schema_step x _ t k _ ts); [lia|eassumption|discriminate|discriminate|eassumption..]]
      | solve [eapply (schema_colon x _ t k _ ts); [lia|eassumption|reflexivity|eassumption..]] ].
Qed.

Lemma st_schema1 x k m t s : k < length x -> R x k (N.RSchemaSlash m t) s -> step_rel x k (N.RSchemaSlash m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & Hc & Hhs & Hhe & ts & sch & Hss & L & T & U & Hs & Hn). prep Q.
    all: byte_cases k c Ec; cbn.
    all: close x k.
    all: solve [eapply (schema_slash x _ t k _ ts sch [x3a]); [lia|eassumption..]].
Qed.

Lemma st_schema2 x k m t s : k < length x -> R x k (N.RSchemaSlash2 m t) s -> step_rel x k (N.RSchemaSlash2 m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & Hc & Hhs & Hhe & ts & sch & Hss & L & T & U & Hs & Hn). prep Q.
    all: byte_cases k c Ec; cbn.
    all: close x k.
    all: solve [eapply (schema_slash x _ t k _ ts sch [x3a; x2f]); [lia|eassumption..]].
Qed.

Lemma st_hoststart x k m t s : k < length x -> R x k (N.RHostStart m t) s -> step_rel x k (N.RHostStart m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & Hc & Hhs & Hhe & ts & sch & Hss & L & T & U & Hs & Hn).
    assert (HF : HostF x m t k (set_hs s (PAt (Z.of_nat k)))) by (apply (hoststart_hostf x m t k _ ts sch Hc L T U Hs Hn); st_simpl; [exact Hss|reflexivity|exact Hhe]).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_sphost x k m s : k < length x -> R x k (N.RSpBeforeHost m) s -> step_rel x k (N.RSpBeforeHost m) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & P & M0 & HM & Hc).
    pre_split. assert (HF : HostF x m [] k (set_hs s (PAt (Z.of_nat k)))) by (apply connect_hostf; st_simpl; auto; lia).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_host x k m t s : k < length x -> R x k (N.RHost m t) s -> step_rel x k (N.RHost m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HF).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_hostend x k m t s : k < length x -> R x k (N.RHostEnd m t) s -> step_rel x k (N.RHostEnd m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HF).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_hostip x k m t s : k < length x -> R x k (N.RHostIp m t) s -> step_rel x k (N.RHostIp m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HF).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_portstart x k m t s : k < length x -> R x k (N.RPortStart m t) s -> step_rel x k (N.RPortStart m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HF).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_port x k m t s : k < length x -> R x k (N.RPort m t) s -> step_rel x k (N.RPort m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HF).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_afterslash x k m t s : k < length x -> R x k (N.RAfterSlash m t) s -> step_rel x k (N.RAfterSlash m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & Hc & HP).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_checkuri x k m t s : k < length x -> R x k (N.RCheckUri m t) s -> step_rel x k (N.RCheckUri m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & Hc & HP).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_uri x k m t s : k < length x -> R x k (N.RUri m t) s -> step_rel x k (N.RUri m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & Hc & HP).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_h09 x k m t s : k < length x -> R x k (N.RHttp09 m t) s -> step_rel x k (N.RHttp09 m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HE).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_h x k m t s : k < length x -> R x k (N.RH m t) s -> step_rel x k (N.RH m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HE).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_ht x k m t s : k < length x -> R x k (N.RHT m t) s -> step_rel x k (N.RHT m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HE).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_htt x k m t s : k < length x -> R x k (N.RHTT m t) s -> step_rel x k (N.RHTT m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HE).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_http x k m t s : k < length x -> R x k (N.RHTTP m t) s -> step_rel x k (N.RHTTP m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HE).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_fmaj x k m t s : k < length x -> R x k (N.RFirstMajor m t) s -> step_rel x k (N.RFirstMajor m t) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & M0 & HM & HE).
    assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
    prep Q. destruct (N.is_connect m) eqn:Hc.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_maj x k m t maj s : k < length x -> R x k (N.RMajor m t maj) s -> step_rel x k (N.RMajor m t maj) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & Hmaj & Hle & HM & HE).
    prep Q. rewrite Hmaj. destruct maj as [|[|maj]]; [| |lia].
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_fmin x k m t maj s : k < length x -> R x k (N.RFirstMinor m t maj) s -> step_rel x k (N.RFirstMinor m t maj) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & Hmaj & HM & HE).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_min x k m t maj mi s : k < length x -> R x k (N.RMinor m t maj mi) s -> step_rel x k (N.RMinor m t maj mi) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & Hmaj & Hmi & HM & HE).
    prep Q. rewrite Hmi, z99. destruct (99 <? mi) eqn:E99.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_spd x k m t maj mi s : k < length x -> R x k (N.RSpAfterDigit m t maj mi) s -> step_rel x k (N.RSpAfterDigit m t maj mi) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & Hmaj & Hmi & HM & HE).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.

Lemma st_almost x k m t maj mi s : k < length x -> R x k (N.RAlmost m t maj mi) s -> step_rel x k (N.RAlmost m t maj mi) s.
Proof.
  intros Hk HR. cbn [R] in HR.
    destruct HR as (Q & Hmaj & Hmi & HM & HE).
    prep Q.
    all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.
    all: close x k.
Qed.


Lemma step_ok x k r s : k < length x -> R x k r s -> step_rel x k r s.
Proof.
  intros Hk HR. destruct r.
  all: first [ apply st_start | apply st_method | apply st_spuri | apply st_schema | apply st_schema1
             | apply st_schema2 | apply st_sphost | apply st_hoststart | apply st_host | apply st_hostend
             | apply st_hostip | apply st_portstart | apply st_port | apply st_afterslash | apply st_checkuri
             | apply st_uri | apply st_h09 | apply st_h | apply st_ht | apply st_htt | apply st_http
             | apply st_fmaj | apply st_maj | apply st_fmin | apply st_min | apply st_spd | apply st_almost ];
    assumption.
Qed.

