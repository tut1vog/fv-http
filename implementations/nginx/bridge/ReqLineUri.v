(** * IR2-T4: the target bytes nginx keeps, from the C code

    [ReqLineStep] relates [NgxReqLine]'s state to the C model's
    ([SpecRequestLine], VST-proven) on the method, the host pointers and
    the version.  The URI pointers [r->uri_start], [r->uri_end] and the
    flag [r->empty_path_in_uri] were not in the relation, so the target
    the rest of the chain used ([ImplDecide.t_target]) came from the
    fv-http model alone (trusted item T4).

    Here they are added, as a second relation [U] carried along [R]:

    - [reqline_uri]: on an accepted request line that is not CONNECT,
      [uri_start .. uri_end) is [uri_of t], where [t] is
      [NgxReqLine]'s target, and [empty_path_in_uri] is [em_of t].
      [uri_of] is the target itself for origin-form, and the path and
      query of an absolute-form target ("/" when it has neither).

    This is what [ngx_http_process_request_uri] stores as
    [r->unparsed_uri] (src/http/ngx_http_request.c:
    [r->unparsed_uri.data = r->uri_start],
    [r->valid_unparsed_uri = r->empty_path_in_uri ? 0 : 1]) and what
    [ngx_http_proxy_create_request] copies for [proxy_pass] without a URI
    part when [valid_unparsed_uri] is set.  So for an absolute-form
    request nginx does not forward the target it received: it forwards
    its path ([uri_of_abs]). *)

From Stdlib Require Import String List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require NgxReqLine NgxReq.
From NginxFV Require Import SpecRequestLine.
From FvNgxBridge Require Import ReqLineStep BridgeReqLine.
Import ListNotations.
Local Open Scope list_scope.

Module N := FvHttp.NgxReqLine.
Local Open Scope nat_scope.

(** ** The forwarded part of a target *)

Definition path_part (r : bytes) : bytes := skipn (length (NgxReq.upto_path r)) r.

Definition uri_of (tt : bytes) : bytes :=
  match tt with
  | [] => []
  | b :: _ =>
      if byte_eqb b x2f then tt
      else match NgxReq.after_scheme tt with
           | Some r => match path_part r with [] => [x2f] | p => p end
           | None => tt
           end
  end.

Definition em_of (tt : bytes) : bool :=
  match tt with
  | [] => false
  | b :: _ =>
      if byte_eqb b x2f then false
      else match NgxReq.after_scheme tt with
           | Some r => match path_part r with q :: _ => byte_eqb q x3f | [] => false end
           | None => false
           end
  end.

Lemma uri_of_origin u : uri_of (x2f :: u) = x2f :: u.
Proof. reflexivity. Qed.

Lemma em_of_origin u : em_of (x2f :: u) = false.
Proof. reflexivity. Qed.

Lemma path_part_stop u b v : nopq u -> (b = x2f \/ b = x3f) -> path_part (u ++ b :: v) = b :: v.
Proof.
  intros Hu Hb. unfold path_part. rewrite (upto_path_stop u b v Hu Hb).
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity.
Qed.

Lemma path_part_nopq u : nopq u -> path_part u = [].
Proof. intros Hu. unfold path_part. rewrite (upto_path_nopq u Hu). apply skipn_all. Qed.

Lemma sch_head sch r : sch <> [] -> nocs sch ->
  exists b l, sch ++ r = b :: l /\ byte_eqb b x2f = false.
Proof.
  intros Hs Hn. destruct sch as [|b sch]; [congruence|]. inversion Hn as [|? ? [H1 H2] _]; subst.
  exists b, (sch ++ r). split; [reflexivity|]. destruct (byte_eqb b x2f) eqn:E; [|reflexivity].
  apply byte_eqb_eq in E. congruence.
Qed.

(** Absolute-form: scheme, ["://"], host (and port), then the path. *)
Lemma uri_of_abs sch u p : sch <> [] -> nocs sch -> nopq u ->
  (p = [] \/ exists b v, p = b :: v /\ (b = x2f \/ b = x3f)) ->
  uri_of (sch ++ css ++ u ++ p) = match p with [] => [x2f] | _ => p end /\
  em_of (sch ++ css ++ u ++ p) = match p with b :: _ => byte_eqb b x3f | [] => false end.
Proof.
  intros Hs Hn Hu Hp. destruct (sch_head sch (css ++ u ++ p) Hs Hn) as (b & l & E & Hb).
  unfold uri_of, em_of. rewrite E, Hb. rewrite <- E, (after_scheme_css sch (u ++ p) Hn).
  destruct Hp as [->|(c & v & -> & Hc)].
  - rewrite app_nil_r, (path_part_nopq u Hu). split; reflexivity.
  - rewrite (path_part_stop u c v Hu Hc). split; reflexivity.
Qed.

(** ** The relation *)

Section U.
Variable x : bytes.
Local Notation B k := (nth k x x00).
Local Notation Zn := Z.of_nat.

(** In a path state: [uri_start] is where the forwarded part starts. *)
Definition UPath (t : bytes) (k : nat) (s : st) : Prop :=
  exists u, s_us s = PAt (Zn u) /\ u < k /\ sl x u k = uri_of (rev t) /\ s_em s = em_of (rev t).

(** After the target. *)
Definition UEnd (t : bytes) (s : st) : Prop :=
  exists u e, s_us s = PAt (Zn u) /\ s_ue s = PAt (Zn e) /\ u <= e /\ e <= length x /\
    sl x u e = uri_of (rev t) /\ s_em s = em_of (rev t).

(** In a host state: [schema_end] is at the [:] of ["://"]. *)
Definition USe (k : nat) (s : st) : Prop :=
  exists e, s_se s = PAt (Zn e) /\ S (S e) < k /\ B (S e) = x2f.

Definition U (k : nat) (r : N.rst) (s : st) : Prop :=
  match r with
  | N.RStart | N.RMethod _ | N.RSpBeforeUri _ | N.RSchema _ _ => s_em s = false
  | N.RSpBeforeHost _ => True
  | N.RSchemaSlash _ _ => s_em s = false /\ exists e, s_se s = PAt (Zn e) /\ S e = k
  | N.RSchemaSlash2 _ _ => s_em s = false /\ exists e, s_se s = PAt (Zn e) /\ S (S e) = k /\ B (S e) = x2f
  | N.RHostStart _ _ => s_em s = false /\ USe k s
  | N.RHost m _ | N.RHostEnd m _ | N.RHostIp m _ | N.RPortStart m _ | N.RPort m _ =>
      if N.is_connect m then True else s_em s = false /\ USe k s
  | N.RAfterSlash _ t | N.RCheckUri _ t | N.RUri _ t => UPath t k s
  | N.RHttp09 m t | N.RH m t | N.RHT m t | N.RHTT m t | N.RHTTP m t | N.RFirstMajor m t
  | N.RMajor m t _ | N.RFirstMinor m t _ | N.RMinor m t _ _ | N.RSpAfterDigit m t _ _
  | N.RAlmost m t _ _ => if N.is_connect m then True else UEnd t s
  end.

Definition ustep_rel (k : nat) (r : N.rst) (s : st) : Prop :=
  match N.rstep r (B k), step (zs x) (Zn k) s (bz (B k)) with
  | N.RNext r', RCont s' => U (S k) r' s'
  | N.RDone m t _ _, RDone s' => if N.is_connect m then True else UEnd t s'
  | _, _ => True
  end.

(** *** Moving the facts along *)

Lemma uri_snoc t k s c : k <= length x -> PathF x t k s ->
  uri_of (rev t ++ [c]) = uri_of (rev t) ++ [c] /\ em_of (rev t ++ [c]) = em_of (rev t).
Proof.
  intros Hk (ts & L & T & H).
  destruct H as [[P (v & V)] | (h & z & sch & H1 & H2 & H3 & Hz & V & Hs & Hn & Hq & Hb)].
  - rewrite V. split; reflexivity.
  - assert (Ez : sl x h k = sl x h z ++ B z :: sl x (S z) k) by (rewrite (sl_app x h z k), (sl_cons x z k) by lia; reflexivity).
    rewrite V, Ez.
    assert (Hp : forall p, p = [] \/ exists b v, B z :: p = b :: v /\ (b = x2f \/ b = x3f)).
    { intros p. right. exists (B z), p. split; [reflexivity|exact Hb]. }
    replace ((sch ++ css ++ sl x h z ++ B z :: sl x (S z) k) ++ [c])
      with (sch ++ css ++ sl x h z ++ B z :: (sl x (S z) k ++ [c])) by (rewrite <- !app_assoc; reflexivity).
    destruct (uri_of_abs sch (sl x h z) (B z :: (sl x (S z) k ++ [c])) Hs Hn Hq ltac:(right; eauto)) as [E1 E2].
    destruct (uri_of_abs sch (sl x h z) (B z :: sl x (S z) k) Hs Hn Hq ltac:(right; eauto)) as [E3 E4].
    rewrite E1, E2, E3, E4. split; reflexivity.
Qed.

Lemma up_snoc t k s s' c : k < length x -> c = B k -> PathF x t k s -> UPath t k s ->
  s_us s' = s_us s -> s_em s' = s_em s -> UPath (c :: t) (S k) s'.
Proof.
  intros Hk Hc HP (u & Hu & Lu & Su & Em) E1 E2.
  destruct (uri_snoc t k s c ltac:(lia) HP) as [F1 F2].
  exists u. rewrite E1, E2. split; [exact Hu|]. split; [lia|].
  change (rev (c :: t)) with (rev t ++ [c]). rewrite F1, F2, sl_snoc, Su, Hc by lia.
  split; [reflexivity|exact Em].
Qed.

Lemma up_origin k s' : k < length x -> x2f = B k -> s_us s' = PAt (Zn k) -> s_em s' = false ->
  UPath [x2f] (S k) s'.
Proof.
  intros Hk Hc E1 E2. exists k. rewrite E1, E2, sl_one, <- Hc by exact Hk.
  repeat split; lia.
Qed.

Lemma up_host m t k s s' c : k < length x -> c = B k -> (c = x2f \/ c = x3f) ->
  HostF x m t k s -> N.is_connect m = false ->
  s_us s' = PAt (Zn k) -> s_em s' = byte_eqb c x3f -> UPath (c :: t) (S k) s'.
Proof.
  intros Hk Hc Hpq (He & ts & L & T & H) Hm E1 E2. rewrite Hm in H.
  destruct H as (h & sch & H1 & H2 & Hh & V & Hs & Hn & Hq).
  unfold UPath. change (rev (c :: t)) with (rev t ++ [c]). rewrite V, <- !app_assoc.
  destruct (uri_of_abs sch (sl x h k) [c] Hs Hn Hq ltac:(right; exists c, []; split; [reflexivity|exact Hpq]))
    as [F1 F2].
  exists k. rewrite E1, E2, F1, F2, sl_one, <- Hc by exact Hk. repeat split; lia.
Qed.

Lemma ue_path t k s s' : k <= length x -> UPath t k s ->
  s_us s' = s_us s -> s_ue s' = PAt (Zn k) -> s_em s' = s_em s -> UEnd t s'.
Proof.
  intros Hk (u & Hu & Lu & Su & Em) E1 E2 E3. exists u, k. rewrite E1, E2, E3.
  repeat split; auto; lia.
Qed.

Lemma ue_keep t s s' : UEnd t s -> s_us s' = s_us s -> s_ue s' = s_ue s -> s_em s' = s_em s -> UEnd t s'.
Proof. intros (u & e & H) E1 E2 E3. exists u, e. rewrite E1, E2, E3. exact H. Qed.

Lemma ue_host m t k s1 s s' : s_us s' = padd (s_se s) 1 -> s_ue s' = padd (s_se s) 2 -> s_em s' = false ->
  k <= length x -> HostF x m t k s1 -> N.is_connect m = false -> USe k s -> UEnd t s'.
Proof.
  intros E1 E2 E3 Hk (He & ts & L & T & H) Hm (e & Hse & Le & Be). rewrite Hm in H.
  destruct H as (h & sch & H1 & H2 & Hh & V & Hs & Hn & Hq).
  rewrite Hse in E1, E2. cbn [padd] in E1, E2.
  destruct (uri_of_abs sch (sl x h k) [] Hs Hn Hq ltac:(left; reflexivity)) as [F1 F2].
  rewrite app_nil_r in F1, F2.
  exists (S e), (S (S e)). rewrite E1, E2, E3, V, F1, F2, sl_one, Be by lia.
  repeat split; try (f_equal; lia); lia.
Qed.

Lemma use_keep k s s' : USe k s -> s_se s' = s_se s -> USe (S k) s'.
Proof. intros (e & H1 & H2 & H3) E. exists e. rewrite E. repeat split; auto; lia. Qed.

Lemma use_start k s' e : s_se s' = PAt (Zn e) -> S (S e) = k -> B (S e) = x2f -> USe (S k) s'.
Proof. intros H1 H2 H3. exists e. repeat split; auto; lia. Qed.

End U.

(** *** One byte *)

Ltac uprep Q :=
  unfold ustep_rel, step; rewrite Q;
  unfold N.rstep, N.host_start_step, N.host_step, N.host_end_step, N.port_step, N.port_rest, N.ip_char;
  rewrite ?usual_bz, ?n_usual, ?n_alpha.

Ltac usolve x k :=
  cbn [U]; try match goal with H : N.is_connect ?m = false |- context [N.is_connect ?m] => rewrite H end;
  repeat match goal with |- _ /\ _ => split end;
  st_simpl; try exact I; try reflexivity; try assumption;
  first
  [ solve [eapply (up_snoc x _ k); [eassumption|eassumption|eassumption|eassumption|st_simpl; reflexivity|st_simpl; reflexivity]]
  | solve [eapply (up_origin x k); [eassumption|eassumption|st_simpl; reflexivity|st_simpl; assumption]]
  | solve [eapply (up_host x _ _ k); [eassumption|eassumption|first [left; reflexivity|right; reflexivity]
                                     |eassumption|assumption|st_simpl; reflexivity
                                     |st_simpl; first [reflexivity|match goal with H : s_em _ = false |- _ => rewrite H; reflexivity end]]]
  | solve [eapply (ue_path x _ k); [lia|eassumption|st_simpl; reflexivity|st_simpl; reflexivity|st_simpl; reflexivity]]
  | solve [eapply ue_keep; [eassumption|st_simpl; reflexivity|st_simpl; reflexivity|st_simpl; reflexivity]]
  | solve [eapply (ue_host x _ _ k); [st_simpl; reflexivity|st_simpl; reflexivity|st_simpl; first [reflexivity|assumption]
                                     |lia|eassumption|assumption|eassumption]]
  | solve [eapply use_keep; [eassumption|st_simpl; reflexivity]]
  | solve [eapply use_start; [st_simpl; eassumption|eassumption|eassumption]]
  | solve [eexists; split; [reflexivity|lia]]
  | solve [eexists; split; [st_simpl; eassumption|split; [lia|match goal with H : S ?e = ?k |- nth (S ?e) _ _ = _ => rewrite H; congruence end]]] ].

Lemma ust_start x k s : k < length x -> R x k N.RStart s -> U x k N.RStart s -> ustep_rel x k N.RStart s.
Proof.
  intros Hk HR Hem. cbn [R U] in HR, Hem. destruct HR as (Q & _).
  uprep Q. byte_cases k c Ec; cbn. all: usolve x k.
Qed.

Lemma ust_method x k m s : k < length x -> R x k (N.RMethod m) s -> U x k (N.RMethod m) s ->
  ustep_rel x k (N.RMethod m) s.
Proof.
  intros Hk HR Hem. cbn [R U] in HR, Hem. destruct HR as (Q & _).
  uprep Q. destruct (method_of _) as [v|]; [destruct (v =? M_CONNECT)%Z|]; destruct (N.is_connect m) eqn:Hc0.
  all: byte_cases k c Ec; cbn. all: usolve x k.
Qed.

Lemma ust_spuri x k m s : k < length x -> R x k (N.RSpBeforeUri m) s -> U x k (N.RSpBeforeUri m) s ->
  ustep_rel x k (N.RSpBeforeUri m) s.
Proof.
  intros Hk HR Hem. cbn [R U] in HR, Hem. destruct HR as (Q & _).
  uprep Q. byte_cases k c Ec; cbn. all: usolve x k.
Qed.

Lemma ust_schema x k m t s : k < length x -> R x k (N.RSchema m t) s -> U x k (N.RSchema m t) s ->
  ustep_rel x k (N.RSchema m t) s.
Proof.
  intros Hk HR Hem. cbn [R U] in HR, Hem. destruct HR as (Q & _).
  uprep Q. byte_cases k c Ec; cbn. all: usolve x k.
Qed.

Lemma ust_schema1 x k m t s : k < length x -> R x k (N.RSchemaSlash m t) s -> U x k (N.RSchemaSlash m t) s ->
  ustep_rel x k (N.RSchemaSlash m t) s.
Proof.
  intros Hk HR HU. cbn [R U] in HR, HU. destruct HR as (Q & _). destruct HU as (Hem & e & He & Le).
  uprep Q. byte_cases k c Ec; cbn. all: usolve x k.
Qed.

Lemma ust_schema2 x k m t s : k < length x -> R x k (N.RSchemaSlash2 m t) s -> U x k (N.RSchemaSlash2 m t) s ->
  ustep_rel x k (N.RSchemaSlash2 m t) s.
Proof.
  intros Hk HR HU. cbn [R U] in HR, HU. destruct HR as (Q & _). destruct HU as (Hem & e & He & Le & Be).
  uprep Q. byte_cases k c Ec; cbn. all: usolve x k.
Qed.

Lemma ust_sphost x k m s : k < length x -> R x k (N.RSpBeforeHost m) s -> U x k (N.RSpBeforeHost m) s ->
  ustep_rel x k (N.RSpBeforeHost m) s.
Proof.
  intros Hk HR HU. cbn [R U] in HR, HU. destruct HR as (Q & P & M0 & HM & Hc).
  assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
  uprep Q. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k.
Qed.

Lemma ust_hoststart x k m t s : k < length x -> R x k (N.RHostStart m t) s -> U x k (N.RHostStart m t) s ->
  ustep_rel x k (N.RHostStart m t) s.
Proof.
  intros Hk HR HU. cbn [R U] in HR, HU.
  destruct HR as (Q & M0 & HM & Hc & Hhs & Hhe & ts & sch & Hss & L & T & V & Hs & Hn). destruct HU as (Hem & HSe).
  assert (HF : HostF x m t k (set_hs s (PAt (Z.of_nat k)))) by (apply (hoststart_hostf x m t k _ ts sch Hc L T V Hs Hn); st_simpl; [exact Hss|reflexivity|exact Hhe]).
  assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval).
  uprep Q. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k.
Qed.

Ltac host_state m s k :=
  intros Hk HR HU; cbn [R U] in HR, HU; destruct HR as (Q & M0 & HM & HF);
  assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m) by (rewrite (mf_method _ _ _ HM); symmetry; apply is_connect_mval);
  uprep Q; destruct (N.is_connect m) eqn:Hc;
  [ | destruct HU as (Hem & HSe) ];
  let c := fresh "c" in let Ec := fresh "Ec" in
  byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn.

Lemma ust_host x k m t s : k < length x -> R x k (N.RHost m t) s -> U x k (N.RHost m t) s ->
  ustep_rel x k (N.RHost m t) s.
Proof. host_state m s k. all: usolve x k. Qed.

Lemma ust_hostend x k m t s : k < length x -> R x k (N.RHostEnd m t) s -> U x k (N.RHostEnd m t) s ->
  ustep_rel x k (N.RHostEnd m t) s.
Proof. host_state m s k. all: usolve x k. Qed.

Lemma ust_hostip x k m t s : k < length x -> R x k (N.RHostIp m t) s -> U x k (N.RHostIp m t) s ->
  ustep_rel x k (N.RHostIp m t) s.
Proof. host_state m s k. all: usolve x k. Qed.

Lemma ust_portstart x k m t s : k < length x -> R x k (N.RPortStart m t) s -> U x k (N.RPortStart m t) s ->
  ustep_rel x k (N.RPortStart m t) s.
Proof. host_state m s k. all: usolve x k. Qed.

Lemma ust_port x k m t s : k < length x -> R x k (N.RPort m t) s -> U x k (N.RPort m t) s ->
  ustep_rel x k (N.RPort m t) s.
Proof. host_state m s k. all: usolve x k. Qed.

Ltac path_state k :=
  intros Hk HR HU; cbn [R U] in HR, HU; destruct HR as (Q & M0 & HM & Hc & HP);
  uprep Q; let c := fresh "c" in let Ec := fresh "Ec" in byte_cases k c Ec; cbn; rewrite ?Hc; cbn.

Lemma ust_afterslash x k m t s : k < length x -> R x k (N.RAfterSlash m t) s -> U x k (N.RAfterSlash m t) s ->
  ustep_rel x k (N.RAfterSlash m t) s.
Proof. path_state k. all: usolve x k. Qed.

Lemma ust_checkuri x k m t s : k < length x -> R x k (N.RCheckUri m t) s -> U x k (N.RCheckUri m t) s ->
  ustep_rel x k (N.RCheckUri m t) s.
Proof. path_state k. all: usolve x k. Qed.

Lemma ust_uri x k m t s : k < length x -> R x k (N.RUri m t) s -> U x k (N.RUri m t) s ->
  ustep_rel x k (N.RUri m t) s.
Proof. path_state k. all: usolve x k. Qed.

Ltac end_state m s :=
  intros Hk HR HU; cbn [R U] in HR, HU;
  assert (HCm : (s_method s =? M_CONNECT)%Z = N.is_connect m)
    by (clear HU; repeat match goal with H : _ /\ _ |- _ => destruct H end;
        match goal with H : MF _ _ _ |- _ => rewrite (mf_method _ _ _ H); symmetry; apply is_connect_mval end);
  let Q := fresh "Q" in destruct HR as (Q & HR);
  uprep Q; destruct (N.is_connect m) eqn:Hc; rewrite ?Hc in HU.

Lemma ust_h09 x k m t s : k < length x -> R x k (N.RHttp09 m t) s -> U x k (N.RHttp09 m t) s ->
  ustep_rel x k (N.RHttp09 m t) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_h x k m t s : k < length x -> R x k (N.RH m t) s -> U x k (N.RH m t) s ->
  ustep_rel x k (N.RH m t) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_ht x k m t s : k < length x -> R x k (N.RHT m t) s -> U x k (N.RHT m t) s ->
  ustep_rel x k (N.RHT m t) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_htt x k m t s : k < length x -> R x k (N.RHTT m t) s -> U x k (N.RHTT m t) s ->
  ustep_rel x k (N.RHTT m t) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_http x k m t s : k < length x -> R x k (N.RHTTP m t) s -> U x k (N.RHTTP m t) s ->
  ustep_rel x k (N.RHTTP m t) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_fmaj x k m t s : k < length x -> R x k (N.RFirstMajor m t) s -> U x k (N.RFirstMajor m t) s ->
  ustep_rel x k (N.RFirstMajor m t) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_maj x k m t maj s : k < length x -> R x k (N.RMajor m t maj) s -> U x k (N.RMajor m t maj) s ->
  ustep_rel x k (N.RMajor m t maj) s.
Proof.
  end_state m s. all: destruct HR as (Hmaj & Hle & _); rewrite Hmaj; destruct maj as [|[|maj]]; [| |lia].
  all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k.
Qed.

Lemma ust_fmin x k m t maj s : k < length x -> R x k (N.RFirstMinor m t maj) s -> U x k (N.RFirstMinor m t maj) s ->
  ustep_rel x k (N.RFirstMinor m t maj) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_min x k m t maj mi s : k < length x -> R x k (N.RMinor m t maj mi) s -> U x k (N.RMinor m t maj mi) s ->
  ustep_rel x k (N.RMinor m t maj mi) s.
Proof.
  end_state m s. all: destruct HR as (Hmaj & Hmi & _); rewrite Hmi, z99; destruct (99 <? mi).
  all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k.
Qed.

Lemma ust_spd x k m t maj mi s : k < length x -> R x k (N.RSpAfterDigit m t maj mi) s ->
  U x k (N.RSpAfterDigit m t maj mi) s -> ustep_rel x k (N.RSpAfterDigit m t maj mi) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ust_almost x k m t maj mi s : k < length x -> R x k (N.RAlmost m t maj mi) s ->
  U x k (N.RAlmost m t maj mi) s -> ustep_rel x k (N.RAlmost m t maj mi) s.
Proof. end_state m s. all: byte_cases k c Ec; cbn; rewrite ?HCm, ?Hc; cbn. all: usolve x k. Qed.

Lemma ustep_ok x k r s : k < length x -> R x k r s -> U x k r s -> ustep_rel x k r s.
Proof.
  intros Hk HR HU. destruct r.
  all: first [ apply ust_start | apply ust_method | apply ust_spuri | apply ust_schema | apply ust_schema1
             | apply ust_schema2 | apply ust_sphost | apply ust_hoststart | apply ust_host | apply ust_hostend
             | apply ust_hostip | apply ust_portstart | apply ust_port | apply ust_afterslash | apply ust_checkuri
             | apply ust_uri | apply ust_h09 | apply ust_h | apply ust_ht | apply ust_htt | apply ust_http
             | apply ust_fmaj | apply ust_maj | apply ust_fmin | apply ust_min | apply ust_spd | apply ust_almost ];
    assumption.
Qed.

(** ** The loop *)

Lemma usim x : forall fuel k r s, length x - k < fuel -> k <= length x -> R x k r s -> U x k r s ->
  forall m t v x', N.rrun fuel r (skipn k x) = N.LDone (m, t, v) x' -> N.is_connect (rev m) = false ->
  match run (zs x) (Z.of_nat k) (zs (skipn k x)) s with
  | ODone _ s' => UEnd x (rev t) s'
  | _ => False
  end.
Proof.
  induction fuel as [|f IH]; intros k r s Hf Hk HR HU m t v x' Er Hm; [lia|].
  destruct (Nat.eq_dec k (length x)) as [->|Hlt].
  - rewrite skipn_all in Er. discriminate Er.
  - assert (Hk' : k < length x) by lia.
    rewrite (skipn_cons_nth x k Hk') in Er |- *.
    change (zs (nth k x x00 :: skipn (S k) x)) with (bz (nth k x x00) :: zs (skipn (S k) x)). cbn [run].
    rewrite N.rrun_cons in Er.
    pose proof (step_ok x k r s Hk' HR) as Hs0. unfold step_rel in Hs0.
    pose proof (ustep_ok x k r s Hk' HR HU) as Hu0. unfold ustep_rel in Hu0.
    destruct (N.rstep r (nth k x x00)) as [r'|m0 t0 maj mi|];
      destruct (step (zs x) (Z.of_nat k) s (bz (nth k x x00))) as [s'|s'|rc s']; try contradiction;
      try discriminate Er.
    + replace (Z.of_nat k + 1)%Z with (Z.of_nat (S k)) by lia.
      exact (IH (S k) r' s' ltac:(lia) ltac:(lia) Hs0 Hu0 m t v x' Er Hm).
    + unfold N.rfin in Er. destruct (_ && _); [discriminate Er|].
      injection Er as <- <- _ _. rewrite rev_involutive in Hm |- *. rewrite Hm in Hu0. exact Hu0.
Qed.

(** ** The theorem *)

Theorem reqline_uri x m t v x' :
  N.ngx_reqline x = N.LDone (m, t, v) x' -> N.is_connect (rev m) = false ->
  let s := r_st (parse (zs x) 0 fresh) in
  exists u e, s_us s = PAt (Z.of_nat u) /\ s_ue s = PAt (Z.of_nat e) /\ u <= e /\ e <= length x /\
    sl x u e = uri_of t /\ s_em s = em_of t.
Proof.
  intros E Hm. cbv zeta. unfold N.ngx_reqline in E. unfold parse.
  assert (HR : R x 0 N.RStart fresh).
  { cbn [R]. unfold Pre, Maj0, fresh. st_simpl. repeat split; reflexivity. }
  assert (HU : U x 0 N.RStart fresh) by reflexivity.
  pose proof (usim x (S (length x)) 0 N.RStart fresh ltac:(lia) ltac:(lia) HR HU m t v x') as H.
  rewrite skipn_O in H. specialize (H E Hm). change (Z.of_nat 0) with 0%Z in H.
  change (Z.to_nat 0) with 0%nat. rewrite skipn_O.
  destruct (run (zs x) 0 (zs x) fresh) as [k s|k s|rc s]; try contradiction.
  destruct H as (u & e & H1 & H2 & H3 & H4 & H5 & H6). rewrite rev_involutive in H5, H6.
  exists u, e. cbn [finish r_st]. destruct (s_re s); st_simpl; repeat split; assumption.
Qed.
