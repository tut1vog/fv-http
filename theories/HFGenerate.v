(** * HF-II-B, generating a message (HF59, HF60; RFC 9110 §5.3, §6.6.1)

    - [OriginDate]: when an origin server writes Date, and what;
      [stamp] does it, and [write_stamped] is a legal way to send the
      answer [r] that the application chose;
    - [agent_date], [extension_sent]: Date and unknown fields in a request;
    - [write_lines], [relay_lines], [relay_req_lines]: no name is repeated
      that may not be, at the server and at the proxy;
    - [generated_direct], [generated_relay]: whole trips, straight and
      through a proxy, whose messages obey all of this. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono SpRun Exec Prefix Response H1Ser RSer Proxy LastHop Conditional Range Cache CacheMore Origin Server ClientReq SenderRules
  HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFCheck HFProxy HFReceive HFRelay HFTrip HFPartial HFUri HFSyntax HFField.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Date (§6.6.1) *)

(** [Clock a b]: the server has a clock (§5.6.7); by it the message was
    begun at [a] and is sent at [b]. *)
Inductive clock := NoClock | Clock (a b : civil).
Definition ClockOk (k : clock) : Prop := match k with NoClock => True | Clock a b => civil_ok b = true /\ to_seconds a <= to_seconds b end.
Record OriginDate (lv : level) (k : clock) (st : nat) (fs : list field) : Prop := mkOriginDate {
  od_none : k = NoClock -> field_values s_date fs = [];
  od_must : k <> NoClock -> 200 <= st < 500 -> field_values s_date fs <> [];
  od_form : forall v, In v (field_values s_date fs) -> exists t, v = imf_render t /\ civil_ok t = true;
  (* the best approximation: a time while the message was made *)
  od_near : lv = Should -> forall a b v, k = Clock a b -> In v (field_values s_date fs) -> exists t, v = imf_render t /\ to_seconds a <= to_seconds t <= to_seconds b
}.
Theorem origin_date_obeys x y k st fs : obeys x y -> OriginDate x k st fs -> OriginDate y k st fs.
Proof. intros O []. destruct (obeys_facts x y O) as (_ & _ & F). constructor; auto. Qed.
(** What is written is read back as that time. *)
Theorem origin_date_reads lv k st fs v y : OriginDate lv k st fs -> In v (field_values s_date fs) -> exists t, http_date y v = Some (to_seconds t) /\ v = imf_render t.
Proof.
  intros O I. destruct (od_form _ _ _ _ O v I) as (t & -> & C). exists t. split; [|reflexivity]. apply http_date_render; [exact C|].
  unfold civil_ok in C. rewrite !andb_true_iff in C. destruct C as [[[[[[[C _] _] _] _] _] _] _]. apply Nat.leb_le in C. change (10 ^ 4) with (S 9999). lia.
Qed.

Lemma pad_digits k n : n < 10 ^ k -> Forall (fun b => exists d, d < 10 /\ b = dgt d) (pad k n).
Proof.
  revert n. induction k as [|k IH]; intros n L; [constructor|]. cbn [pad]. assert (P : 10 ^ k <> 0) by (apply Nat.pow_nonzero; lia).
  constructor; [exists (n / 10 ^ k); split; [|reflexivity]; apply Nat.Div0.div_lt_upper_bound; rewrite Nat.pow_succ_r' in L; lia|apply IH, Nat.mod_upper_bound; exact P].
Qed.
Theorem date_field_ok c : civil_ok c = true -> field_ok (s_Date, imf_render c) = true.
Proof.
  intros C. unfold civil_ok in C. rewrite !andb_true_iff in C. destruct C as [[[[[[[Y M1] M2] D1] D2] H] MI] SE]. apply Nat.leb_le in Y, M1, M2, D1, D2, H, MI, SE.
  pose proof (month_days_le (c_year c) (c_month c)) as DM.
  assert (Y4 : c_year c < 10 ^ 4) by (change (10 ^ 4) with (S 9999); apply Nat.lt_succ_r; exact Y).
  assert (W : weekday c < 7) by (apply Nat.mod_upper_bound; lia).
  assert (G : forall k n, n < 10 ^ k -> Forall (fun b => vbyte_g field_vchar b = true) (pad k n)).
  { intros k n L. eapply Forall_impl; [|exact (pad_digits k n L)]. intros b (d & Ld & ->). do 10 (destruct d as [|d]; [vm_compute; reflexivity|]). lia. }
  assert (DN : exists x u, nth (weekday c) day_names [] = x :: u /\ is_sp_htab x = false /\ Forall (fun b => vbyte_g field_vchar b = true) (x :: u)).
  { revert W. generalize (weekday c). intros i W. do 7 (destruct i as [|i]; [eexists; eexists; split; [reflexivity|split; [reflexivity|repeat (constructor; [vm_compute; reflexivity|]); constructor]]|]). lia. }
  assert (MN : Forall (fun b => vbyte_g field_vchar b = true) (nth (c_month c - 1) months [])).
  { assert (L : c_month c - 1 < 12) by lia. revert L. generalize (c_month c - 1). intros i L. do 12 (destruct i as [|i]; [repeat (constructor; [vm_compute; reflexivity|]); constructor|]). lia. }
  destruct DN as (x & u & DN & X & FU). unfold imf_render. rewrite DN.
  assert (LIT : forall l, forallb (vbyte_g field_vchar) l = true -> Forall (fun b => vbyte_g field_vchar b = true) l) by (intros l F; apply Forall_forall; apply forallb_forall; exact F).
  match goal with |- field_ok (_, ?v) = true => set (w := v) end.
  assert (F : Forall (fun b => vbyte_g field_vchar b = true) w).
  { subst w. repeat (apply Forall_app; split); lazymatch goal with
      | |- Forall _ (pad 4 _) => apply G; exact Y4
      | |- Forall _ (pad 2 _) => apply G; change (10 ^ 2) with 100; lia
      | |- Forall _ (nth _ months []) => exact MN
      | |- Forall _ (_ :: _) => first [exact FU|apply LIT; vm_compute; reflexivity] end. }
  assert (E : exists z, w = x :: z ++ [x54]) by (subst w; eexists; rewrite <- app_comm_cons; f_equal; rewrite !app_assoc; change (SP :: s_GMT) with ([SP; x47; x4d] ++ [x54]); rewrite app_assoc; reflexivity).
  apply field_ok_value; [vm_compute; reflexivity|]. split; [apply matchb_spec; exact (flr_g_all field_vchar w vchar_not_ws F)|]. destruct E as (z & ->). apply trim_ends; [exact X|reflexivity].
Qed.

(** The server's way: one line, with the time of sending. *)
Definition stamp (k : clock) (st : nat) (fs : list field) : list field :=
  match k with Clock _ b => if (200 <=? st) && (st <? 500) then fs ++ [(s_Date, imf_render b)] else fs | NoClock => fs end.
Lemma stamp_other k st fs n : n <> s_date -> field_values n (stamp k st fs) = field_values n fs.
Proof.
  intros N. unfold stamp. destruct k as [|a b]; [reflexivity|]. destruct (_ && _); [|reflexivity]. rewrite fv_app, fv_cons. change (lower s_Date) with s_date.
  replace (bytes_eqb s_date n) with false; [apply app_nil_r|]. symmetry. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. congruence.
Qed.
Lemma stamp_date k st fs : field_values s_date fs = [] -> field_values s_date (stamp k st fs) = match k with Clock _ b => if (200 <=? st) && (st <? 500) then [imf_render b] else [] | NoClock => [] end.
Proof. intros E. unfold stamp. destruct k as [|a b]; [exact E|]. destruct (_ && _); [|exact E]. rewrite fv_app, E. exact (field_values_date1 _). Qed.
Theorem stamp_ok k st fs : ClockOk k -> field_values s_date fs = [] -> OriginDate Should k st (stamp k st fs).
Proof.
  intros K E. pose proof (stamp_date k st fs E) as D. constructor.
  - intros ->. exact E.
  - intros N L. rewrite D. destruct k as [|a b]; [congruence|]. replace ((200 <=? st) && (st <? 500)) with true; [discriminate|].
    symmetry. apply andb_true_iff. split; [apply Nat.leb_le|apply Nat.ltb_lt]; lia.
  - intros v I. rewrite D in I. destruct k as [|a b]; [destruct I|]. destruct (_ && _); [|destruct I]. destruct I as [<-|[]]. exists b. split; [reflexivity|apply K].
  - intros _ a b v -> I. rewrite D in I. destruct (_ && _); [|destruct I]. destruct I as [<-|[]]. exists b. split; [reflexivity|]. split; [apply K|lia].
Qed.
(** An answer without a clock has none, and one with a clock too few: the
    relation refuses both. *)
Example date_wrong : let b := mkCivil 2026 12 24 6 0 0 in
  ~ OriginDate Must NoClock 200 [(s_Date, imf_render b)] /\ (forall a, ~ OriginDate Must (Clock a b) 404 []) /\ (forall a, OriginDate Must (Clock a b) 500 []) /\
  forall k, ~ OriginDate Must k 200 [(s_Date, B "yesterday")].
Proof.
  cbv zeta. split; [intros [H _ _ _]; discriminate (H eq_refl)|]. split; [intros a [_ H _ _]; apply (H ltac:(discriminate) ltac:(lia)); reflexivity|]. split.
  - intros a. constructor; try discriminate; [intros _ L; lia|intros v []].
  - intros k [_ _ H _]. destruct (H _ (or_introl eq_refl)) as (t & E & C). pose proof (http_date_render 2020 t C) as R. rewrite <- E in R. vm_compute (http_date _ _) in R.
    unfold civil_ok in C. rewrite !andb_true_iff in C. destruct C as [[[[[[[C _] _] _] _] _] _] _]. apply Nat.leb_le in C. discriminate (R ltac:(change (10 ^ 4) with (S 9999); lia)).
Qed.

(** *** With the rest of the answer *)
Definition write_stamped (k : clock) (m : bytes) (r : resp) : response :=
  let w := write m r in mkResponse (1, 1) (status r) [] (stamp k (status r) (rsp_fields w)) (rbody r) [].
Theorem stamped_writes k m r : values s_date r = [] -> Writes r (write_stamped k m r).
Proof.
  intros E. destruct (write_writes m r) as (_ & _ & _ & W4 & W5 & W6). assert (E' : field_values s_date (rsp_fields (write m r)) = []) by (rewrite write_others by discriminate; exact E).
  unfold Writes, write_stamped. cbn [rsp_version rsp_status rsp_body rsp_fields]. do 3 (split; [reflexivity|]). split; [|split].
  - intros n N N'. rewrite stamp_other by exact N'. exact (W4 n N N').
  - rewrite (stamp_date _ _ _ E'), E. destruct k as [|a b]; [left; reflexivity|]. destruct (_ && _); [right|left; reflexivity]. split; [reflexivity|]. eexists. reflexivity.
  - intros N. rewrite stamp_other by discriminate. exact (W6 N).
Qed.
(** An added Date changes nothing HTTP/1.1 checks. *)
Theorem stamped_ok q r k : ClockOk k -> one_ok q (write (req_method q) r) = true -> one_ok q (write_stamped k (req_method q) r) = true.
Proof.
  intros K O. unfold write_stamped. set (w := write (req_method q) r) in *. change (status r) with (rsp_status w) in *. change (rbody r) with (rsp_body w).
  set (fs := stamp k (rsp_status w) (rsp_fields w)).
  assert (V : forall n, n <> s_date -> field_values n fs = field_values n (rsp_fields w)) by (intros n N; exact (stamp_other _ _ _ n N)).
  assert (FO : forallb field_ok (rsp_fields w) = true -> forallb field_ok fs = true).
  { intros F. subst fs. unfold stamp. destruct k as [|a b]; [exact F|]. destruct (_ && _); [|exact F]. rewrite forallb_app, F. cbn [forallb]. rewrite (date_field_ok b (proj1 K)). reflexivity. }
  assert (NE : no_empty_elems fs = no_empty_elems (rsp_fields w)).
  { unfold no_empty_elems. apply eq_true_iff_eq. rewrite !forallb_forall. split; intros H n I; specialize (H n I); (rewrite V in * || rewrite <- V in *); try exact H;
      cbn in I; repeat (destruct I as [<-|I]; [discriminate|]); destruct I. }
  unfold one_ok, rser_ok, rframe_ok, cl_fwd_ok, cl_ok, elems_lower, conn_options, required_fields, sender_lists_ok, cc_delta_ok in *.
  cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers] in *. rewrite NE, !V by discriminate.
  cbv zeta in *. rewrite !andb_true_iff in O |- *. intuition.
Qed.

(** ** Fields a client may add (§5.1, §6.6.1) *)
Lemma add_date_line lv c q t : civil_ok t = true -> field_values s_date (req_fields q) = [] -> req_method q <> s_TRACE_c -> req_method q <> s_OPTIONS_c ->
  ClientReq lv c q -> ClientReq lv c (with_field (s_Date, imf_render t) q).
Proof.
  intros C N M1 M2 K. apply with_field_ok; try assumption; [intros J; cbn in J; repeat (destruct J as [J|J]; [discriminate J|]); exact J|exact (date_field_ok t C)|].
  unfold no_empty_elems. apply forallb_forall. intros n I. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.
(** A user agent MAY send Date. *)
Definition agent_date := add_date_line.
(** And any field no one has defined yet. *)
Theorem extension_sent au lv c q n v : std au (lower n) = None -> field_ok (n, v) = true -> field_values (lower n) (req_fields q) = [] ->
  req_method q <> s_TRACE_c -> req_method q <> s_OPTIONS_c -> ClientReq lv c q -> ClientReq lv c (with_field (n, v) q).
Proof.
  intros U F N M1 M2 K. assert (H : forall l, forallb (known (std au)) l = true -> ~ In (lower n) l).
  { intros l G I. rewrite forallb_forall in G. specialize (G _ I). unfold known in G. rewrite U in G. discriminate G. }
  apply with_field_ok; try assumption; [apply H; destruct au; vm_compute; reflexivity|]. unfold no_empty_elems. apply forallb_forall. intros m I. rewrite fv_cons.
  replace (bytes_eqb (lower n) m) with false; [reflexivity|]. symmetry. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. subst m.
  exact (H sl_list_names ltac:(destruct au; vm_compute; reflexivity) I).
Qed.

(** ** No name twice that may not be (§5.3) *)
Lemma lines_sim d fs gs : fs_sim fs gs -> LinesOk d fs -> LinesOk d gs.
Proof. intros S L n K. apply L. pose proof (f_equal (@length bytes) (field_values_sim n _ _ S)) as E. rewrite !length_map in E. rewrite E. exact K. Qed.
Theorem write_lines au m r : LinesOk (std au) (rfields r) -> LinesOk (std au) (rsp_fields (write m r)).
Proof.
  intros L. cbn [write rsp_fields]. destruct (_ || _) eqn:E; [rewrite app_nil_r; exact L|]. apply orb_false_iff in E as [_ E]. apply append_line; [exact L|left].
  change (lower s_Content_Length) with s_content_length. unfold values in E. destruct (field_values s_content_length (rfields r)); [reflexivity|discriminate E].
Qed.
Theorem stamp_lines d k st fs : field_values s_date fs = [] -> LinesOk d fs -> LinesOk d (stamp k st fs).
Proof. intros N L. unfold stamp. destruct k; [exact L|]. destruct (_ && _); [|exact L]. apply append_line; [exact L|left; exact N]. Qed.

(** The proxy of [HFProxy] keeps the rule in what it writes. *)
Theorem relay_req_lines au px q q' : NameOk px -> relay_req px q = Some q' -> LinesOk (std au) (req_fields q) -> LinesOk (std au) (req_fields q').
Proof.
  intros NK R L n K. pose proof (relay_req_ok px q q' NK R) as F. pose proof (relay_req_ser _ _ _ R) as SO. apply ser_ok_host_one in SO.
  destruct (bytes_eqb s_via_n n) eqn:EV; [apply bytes_eqb_eq in EV; subst n; destruct au; vm_compute; reflexivity|].
  destruct (bytes_eqb s_host n) eqn:EH; [apply bytes_eqb_eq in EH; subst n; exfalso; destruct (field_values s_host (req_fields q')) as [|? [|? ?]]; cbn in K; try lia; discriminate SO|].
  destruct (bytes_eqb s_content_length n) eqn:EC; [apply bytes_eqb_eq in EC; subst n; exfalso; destruct (fq_length _ _ _ _ F) as [E|E]; rewrite E in K; cbn in K; lia|].
  unfold relay_req in R. destruct (_ && _ && _ && _); [|discriminate R]. destruct (mf_cap px q) as [[q1 new]|] eqn:MC; [|discriminate R]. cbv zeta in R. destruct (ser_ok _); [|discriminate R].
  injection R as <-. cbn [req_fields fwd] in K. rewrite field_values_app, fwd_values, EV, EC in K.
  assert (NH : n <> s_host) by (intros ->; discriminate EH). rewrite (host_set_other q1 n NH) in K.
  assert (Z : (if is_nil (req_body (host_set q1)) then @nil bytes else []) = []) by (destruct (is_nil _); reflexivity). rewrite Z, app_nil_r in K. cbn [List.app] in K. rewrite ?app_nil_r in K.
  destruct (bytes_eqb s_max_forwards n) eqn:EM.
  - apply bytes_eqb_eq in EM. subst n. unfold mf_cap in MC. destruct (mf_applies _); [destruct (mf_value _) as [[|k]|]|]; try discriminate MC; injection MC as <- <-.
    + cbn [req_fields] in K. rewrite Proxy.field_values_drop, fv_one in K. destruct (hop _ _); destruct (bytes_eqb _ _); cbn in K; lia.
    + apply L. change (field_values s_max_forwards []) with (@nil bytes) in K. rewrite app_nil_r in K. destruct (hop _ _); [cbn in K; lia|exact K].
    + apply L. change (field_values s_max_forwards []) with (@nil bytes) in K. rewrite app_nil_r in K. destruct (hop _ _); [cbn in K; lia|exact K].
  - assert (NM : n <> s_max_forwards) by (intros ->; discriminate EM). destruct (proj2 (mf_cap_spec _ _ _ _ MC) n NM) as [E1 E2]. rewrite E1, E2, app_nil_r in K.
    apply L. destruct (hop _ _); [cbn in K; lia|exact K].
Qed.
Theorem relay_resp_lines au px m r r' : relay_resp px m r = Some r' -> LinesOk (std au) (rsp_fields r) -> LinesOk (std au) (rsp_fields r').
Proof.
  intros R L. unfold relay_resp in R. destruct (_ && _); [|discriminate R].
  assert (B : LinesOk (std au) (rfwd_fields (px_name px) m r)).
  { intros n K. rewrite rfwd_values in K. destruct (bytes_eqb s_via_n n) eqn:EV; [apply bytes_eqb_eq in EV; subst n; destruct au; vm_compute; reflexivity|].
    destruct (bytes_eqb s_content_length n) eqn:EC.
    - apply bytes_eqb_eq in EC. subst n. rewrite (proj2 (hop_spec _ s_content_length)) in K by (left; cbn; tauto). cbn [List.app] in K.
      destruct (bodiless _ _); [destruct (no_cl _ _); [cbn in K; lia|exact (L _ K)]|cbn in K; lia].
    - cbn [List.app] in K. rewrite app_nil_r in K. destruct (hop _ _); [cbn in K; lia|exact (L n K)]. }
  destruct (px_clock px) as [[y now]|]; injection R as <-; [|exact B]. cbn [rfwd_dated rsp_fields]. intros n K. destruct (bytes_eqb s_date n) eqn:ED.
  - apply bytes_eqb_eq in ED. subst n. unfold add_date in K. destruct (date_field _ _ _) eqn:DF; [exact (B _ K)|]. rewrite Cache.field_values_app, field_values_drop_same, field_values_date1 in K. cbn in K. lia.
  - assert (N : n <> s_date) by (intros ->; discriminate ED). rewrite add_date_other in K by exact N. exact (B n K).
Qed.

(** ** Whole trips (HF60) *)
Section Generated.
Context {St : Type} (A : app St) (L : local).

(** A server with the clock [k] stamps what it writes; the client reads
    that Date, and no field is repeated that may not be. *)
Theorem generated_direct au k c p rp s q : ClientReq Should c q -> AppOk A -> AppWire A s -> (forall k a, exists b, a_side A k a b) -> ClockOk k ->
  exists q' n s' r w seen f, PreFrom A s q' n /\ DirectVia A (with_pre n L) Should c p rp s q q' [] s' r seen /\
    Writes r w /\ OriginDate Should k (rsp_status w) (rsp_fields w) /\ Sees rp q [w] seen /\ final_of seen = Some f /\ rsp_status f = status r /\
    (LinesOk (std au) (rfields r) -> LinesOk (std au) (rsp_fields f)) /\
    (k <> NoClock -> 200 <= rsp_status f < 500 -> exists t, http_date 0 (hd [] (field_values s_date (rsp_fields w))) = Some t /\ map sq (field_values s_date (rsp_fields f)) = map sq (field_values s_date (rsp_fields w))).
Proof.
  intros C K W T CK. destruct (reads_exists p q (client_ok_ser _ (proj1 C))) as (q' & R & S). destruct (pre_exists A s q') as (n & P & N).
  destruct (exchange_wire A L s q' n K W T P N) as (s' & r & X & WR). set (w := write_stamped k (req_method q') r).
  assert (ND : values s_date r = []) by (apply WR; cbn; auto 9).
  assert (OK : one_ok q' w = true).
  { apply stamped_ok; [exact CK|]. apply write_one_ok; [exact (exchange_framed _ _ _ _ _ _ _ X)|exact (exchange_final _ _ _ _ _ _ _ X)|exact (exchange_required _ _ _ _ _ _ _ X)|exact (wire_sendable q' r WR)]. }
  assert (SO : server_ok q' ([] ++ [w]) = true) by (apply single_ok; [exact OK|exact (exchange_final _ _ _ _ _ _ _ X)]).
  assert (E' : field_values s_date (rsp_fields (write (req_method q') r)) = []) by (rewrite write_others by discriminate; exact ND).
  assert (OD : OriginDate Should k (rsp_status w) (rsp_fields w)) by (exact (stamp_ok k (status r) _ CK E')).
  destruct (server_seen rp q q' _ S SO) as (seen & V & F). inversion F as [|? f ? l SF F0]; subst. inversion F0; subst.
  exists q', n, s', r, w, [f], f. split; [exact P|]. split; [eapply D_trip; eauto using stamped_writes|]. split; [exact (stamped_writes k _ r ND)|]. split; [exact OD|]. split; [exact V|].
  destruct SF as (_ & S1 & _ & S2 & _). split; [reflexivity|]. split; [symmetry; exact S1|]. split.
  - intros LO. apply (lines_sim _ _ _ S2). apply stamp_lines; [exact E'|]. apply write_lines. exact LO.
  - intros NC RG. rewrite <- S1 in RG. pose proof (od_must _ _ _ _ OD NC RG) as M. destruct (field_values s_date (rsp_fields w)) as [|v l] eqn:EV; [contradiction|].
    destruct (origin_date_reads _ _ _ _ v 0 OD) as (t & H & _); [rewrite EV; left; reflexivity|]. exists (to_seconds t). split; [exact H|]. rewrite <- EV. symmetry. exact (field_values_sim s_date _ _ S2).
Qed.

(** Behind a proxy with a clock the client always finds a Date. *)
Theorem relay_dated lv c px p1 p2 rp1 rp2 s q s' r seen : Relay A L lv c px p1 p2 rp1 rp2 s q s' r seen -> px_clock px <> None ->
  exists f, final_of seen = Some f /\ field_values s_date (rsp_fields f) <> [].
Proof.
  intros (q1 & q2 & q3 & ls & [w ws2 ws3 _ _ _ S1 _ _ _ S2 _ _ K V2 FA K3 V3]) PC.
  destruct (sims_last _ _ _ (sees_sim _ _ _ _ _ S2 K V2)) as (l2 & a & -> & _ & _). destruct (fwd_all_final _ _ _ _ _ _ _ FA) as (l & a0 & l' & a' & _ & -> & FR & _).
  destruct (sims_last _ _ _ (sees_sim _ _ _ _ _ S1 K3 V3)) as (l3 & f & -> & (_ & _ & _ & B2 & _) & _). exists f. split; [apply last_app|].
  pose proof (fr_dated _ _ _ _ _ FR PC) as D. pose proof (field_values_sim s_date _ _ B2) as E. destruct (field_values s_date (rsp_fields a')); [congruence|]. destruct (field_values s_date (rsp_fields f)); [discriminate E|discriminate].
Qed.

(** Through a proxy: the origin's answer [w] carries its Date, the proxy
    writes [w3] of it, and no message repeats a field that may not be. *)
Theorem generated_relay au k c px p1 p2 rp1 rp2 s q : ClientReq Should c q -> c_direct c = false -> PxFields px ->
  (forall q1, req_sim q q1 -> exists q2, relay_req px q1 = Some q2) -> LinesOk (std au) (req_fields q) ->
  AppOk A -> AppWire A s -> (forall k a, exists b, a_side A k a b) -> ClockOk k ->
  exists q1 q2 q3 n s' r w w3 seen, PreFrom A s q3 n /\ RelayVia A (with_pre n L) Should c px p1 p2 rp1 rp2 s q q1 q2 q3 [] s' r seen /\
    Writes r w /\ OriginDate Should k (rsp_status w) (rsp_fields w) /\ relay_resp px (req_method q1) w = Some w3 /\ Sees rp2 q [w3] seen /\
    LinesOk (std au) (req_fields q2) /\ LinesOk (std au) (req_fields q3) /\ (LinesOk (std au) (rfields r) -> LinesOk (std au) (rsp_fields w) /\ LinesOk (std au) (rsp_fields w3)).
Proof.
  intros C D PF H LQ K W T CK. destruct (relay_reaches c px p1 p2 q C PF H) as (q1 & q2 & q3 & R1 & S1 & F & R2 & S2 & _).
  destruct (pre_exists A s q3) as (n & P & N). destruct (exchange_wire A L s q3 n K W T P N) as (s' & r & X & WR). set (w := write_stamped k (req_method q3) r).
  assert (WF : forall m, In m wire_free -> field_values m (rfields r) = []) by apply WR.
  assert (ND : values s_date r = []) by (apply WF; cbn; auto 9).
  assert (OK : one_ok q3 w = true).
  { apply stamped_ok; [exact CK|]. apply write_one_ok; [exact (exchange_framed _ _ _ _ _ _ _ X)|exact (exchange_final _ _ _ _ _ _ _ X)|exact (exchange_required _ _ _ _ _ _ _ X)|exact (wire_sendable q3 r WR)]. }
  assert (E' : field_values s_date (rsp_fields (write (req_method q3) r)) = []) by (rewrite write_others by discriminate; exact ND).
  destruct (relay_complete A (with_pre n L) c px p1 p2 rp1 rp2 s q q1 q2 q3 s' r w C D PF R1 S1 F R2 S2 X (stamped_writes k _ r ND) OK (wire_sendable q3 r WR)) as (w3 & seen & RR & V3 & V).
  - apply WR.
  - intros m _. rewrite (wire_options r WR). intros [].
  - unfold values. rewrite WF by (cbn; auto 9). reflexivity.
  - assert (L2 : LinesOk (std au) (req_fields q2)) by (apply (relay_req_lines au px q1 q2 (proj1 PF) F); apply (lines_sim _ (req_fields q)); [apply S1|exact LQ]).
    exists q1, q2, q3, n, s', r, w, w3, seen. split; [exact P|]. split; [exact V|]. split; [exact (stamped_writes k _ r ND)|]. split; [exact (stamp_ok k (status r) _ CK E')|].
    split; [exact RR|]. split; [exact V3|]. split; [exact L2|]. split; [apply (lines_sim _ (req_fields q2)); [apply S2|exact L2]|].
    intros LO. assert (LW : LinesOk (std au) (rsp_fields w)) by (apply stamp_lines; [exact E'|apply write_lines; exact LO]). split; [exact LW|exact (relay_resp_lines au px _ _ _ RR LW)].
Qed.
End Generated.
