(** * RT-II: a right gateway, and an execution that is over

    [RTSys] lets the gateway take any operand.  This file says, of the
    events and the state of an execution alone, when its choices are right
    ([CorrectProxy]) and when nothing is left to be done
    ([CompleteExec]).  Neither names HCC-X, an observation of it or one of
    its conditions.  [CorrectProxy] is sufficient in this system.  It is no
    definition of a compliant proxy: one that repeats a request where RFC
    9110 allows it, or answers from a cache, is not covered.

    [Paired], the premise of [RTGen.paired_no_assoc], is less than
    [CorrectProxy]: it speaks of relayed responses only.  It does not say
    that a request is sent upstream once ([paired_not_right]), nor that
    the response that a stream's own answer replaces was the one to that
    stream's request, nor that the gateway's own answer is one that it may
    give.

    What the two do not say is what [step] already ensures: a response is
    relayed in its conversion and only when it has one, a request that
    has a conversion is not answered by the gateway alone, a stream is
    settled once ([RTSys.Facts]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response SpRun HFUri RSer HFClientConn HFConn HFSeq HFServerConn RefClient RefServer HFH2AuditSession RefH2Watch RefH2Run XOneView RTSys RTObs RTGen RTConv.
From FvHttp Require H1Ser XRun RefBridge RefPolicy RefH2App RefH2Safe RefH2Duo RefH2Message RefH2Wire H2Resp HFH2Message HFH2Fields HFDuplex Conditional.
Import ListNotations String.StringSyntax.
Local Abbreviation U := HFUri.B.
Local Abbreviation length := List.length.

(** ** Definitions *)
Definition Paired (t : list event) := forall i n, relays t i n -> In (i, n) (fwd_pairs t).
(** An answer that says that the gateway did not serve the request. *)
Definition refusal (a : list field * bytes) := exists m st, 400 <= st < 600 /\ a = own_of m st.
Record CorrectProxy (t : list event) (y : core) : Prop := {
  (** The response relayed to a stream is the one to its own request. *)
  cp_relay : Paired t;
  (** The response that a stream's own answer stands in for, too. *)
  cp_replace : forall i n, In (EReplace i n) t -> In (i, n) (fwd_pairs t);
  (** No request is sent upstream twice. *)
  cp_once : NoDup (map fst (fwd_pairs t));
  (** What the gateway answers by itself is a refusal. *)
  cp_own : forall i a, In (EOwn i) t \/ (exists n, In (EReplace i n) t) -> slot (y_g y) i = Some (i, a) -> refusal a }.

Record CompleteExec (t : list event) (y : core) : Prop := {
  (** The client has the answers to all its jobs and has reported them. *)
  ce_client : mux_next (y_c y) = H2Finished;
  (** Every request that the gateway has read is settled. *)
  ce_settled : forall i, whole (y_g y) i <> None -> slot (y_g y) i <> None;
  (** The answer to every request sent upstream was put to use. *)
  ce_used : forall i n, In (i, n) (fwd_pairs t) -> exists k, In (ERelay k n) t \/ In (EReplace k n) t;
  (** Nothing waits to be sent to the client.  Upstream this follows from
      the next condition ([RTRight.nothing_waits]). *)
  ce_sent : k_left (g_dn (y_g y)) = [];
  (** No request upstream waits for its response. *)
  ce_awaits : c_wait (g_up (y_g y)) = [] }.

(** ** A right execution was right at every moment before *)
Lemma pairs_app t es : fwd_pairs (t ++ es) = fwd_pairs t ++ fwd_pairs es.
Proof. apply flat_map_app. Qed.
Lemma fwd_pair_of jobs t y n : Reach jobs t y -> n < length (c_sent (g_up (y_g y))) -> exists i, In (i, n) (fwd_pairs t).
Proof.
  intros X L. destruct (exec_facts _ _ _ X) as [F _]. pose proof (proj1 (fa_fwds _ _ F)) as E. rewrite <- pairs_fwds in E.
  assert (I : In n (map snd (fwd_pairs t))) by (rewrite E; apply in_seq; lia). apply in_map_iff in I as ([i j] & <- & I). eauto.
Qed.
Lemma got_sent jobs t y n x : Reach jobs t y -> fetched (g_up (y_g y)) n = Some x -> n < length (c_sent (g_up (y_g y))) /\ exists r, nth_error (c_got (g_up (y_g y))) n = Some (n, r) /\ nth_error (c_sent (g_up (y_g y))) n = Some (fst x) /\ r = snd x /\ 200 <= rsp_status r.
Proof.
  intros X F. unfold fetched in F. destruct (nth_error (c_got (g_up (y_g y))) n) as [[j r]|] eqn:G; [|discriminate]. destruct (source_found _ _ _ _ _ _ X G) as (_ & -> & _).
  destruct (nth_error (c_sent (g_up (y_g y))) n) as [q|] eqn:S; [|discriminate]. destruct (200 <=? rsp_status r) eqn:L; [|discriminate]. injection F as <-. split; [apply nth_error_Some; congruence|]. exists r. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. now apply Nat.leb_le.
Qed.
Lemma fwd_pair_back jobs t es y y' i n : Reach jobs t y -> Reach jobs (t ++ es) y' -> n < length (c_sent (g_up (y_g y))) -> In (i, n) (fwd_pairs (t ++ es)) -> In (i, n) (fwd_pairs t).
Proof.
  intros X X' L I. destruct (fwd_pair_of _ _ _ _ X L) as (k & K). assert (K' : In (k, n) (fwd_pairs (t ++ es))) by (rewrite pairs_app; apply in_or_app; now left).
  now rewrite (fwd_pair_once _ _ _ _ _ _ X' I K').
Qed.
Theorem right_before jobs t y m y' es : Exec jobs t y -> step m y = Some (y', es) -> CorrectProxy (t ++ es) y' -> CorrectProxy t y.
Proof.
  intros X S [A B C D]. pose proof (X_step _ _ _ _ _ _ X S) as X'. pose proof (step_grows _ _ _ _ (fun i x => whole_stays _ _ _ _ _ _ _ _ X S) S) as G. destruct (exec_facts _ _ _ X) as [F _].
  assert (More : forall e, In e t -> In e (t ++ es)) by (intros e I; apply in_or_app; now left).
  constructor.
  - intros i n R. apply (fwd_pair_back _ _ _ _ _ _ _ X X'); [|exact (A _ _ (More _ R))]. apply (fa_true _ _ F) in R. cbn [true_of] in R. destruct R as (q & r & a & R & _). exact (proj1 (got_sent _ _ _ _ _ X R)).
  - intros i n R. apply (fwd_pair_back _ _ _ _ _ _ _ X X'); [|exact (B _ _ (More _ R))]. apply (fa_true _ _ F) in R. cbn [true_of] in R. destruct R as (q & r & a & R & _). exact (proj1 (got_sent _ _ _ _ _ X R)).
  - rewrite pairs_app, map_app in C. exact (NoDup_app_remove_r _ _ C).
  - intros i a I Sl. apply (D i a); [destruct I as [I|[n I]]; [left|right; exists n]; now apply More|]. exact (slot_grows _ _ _ _ G Sl).
Qed.

(** ** What is settled can be sent *)
Definition Fit m (fs : list field) (b : bytes) := exists r, fs = RefH2App.section_of r /\ b = rsp_body r /\ RefH2App.fitting m r /\ Response.tunnel m (rsp_status r) = false /\ rsp_status r < 600.

Definition solid (f : field) : bool := negb (existsb (byte_eqb SP) (snd f)).
Lemma solid_same fs gs : fs_sim fs gs -> forallb solid fs = true -> gs = fs.
Proof.
  induction 1 as [|[n u] [m v] fs gs [E Q] _ IH]; [reflexivity|]. cbn [forallb fst snd] in *. intros H. apply andb_true_iff in H as [H T]. rewrite (IH T). subst m. f_equal. f_equal.
  assert (N : forall w, ~ In SP w -> sq w = w) by exact sq_nosp. assert (Nu : ~ In SP u).
  { intros I. unfold solid in H. cbn [snd] in H. apply negb_true_iff in H. assert (X : existsb (byte_eqb SP) u = true) by (apply existsb_exists; exists SP; split; [exact I|now apply byte_eqb_eq]). congruence. }
  assert (Nv : ~ In SP v) by (intros I; apply In_SP_sq in I; rewrite <- Q, (N _ Nu) in I; contradiction). rewrite <- (N _ Nu), <- (N _ Nv). now symmetry.
Qed.
Lemma digits_solid n : forallb solid [(s_content_length, H1Ser.dec n)] = true.
Proof.
  cbn [forallb]. rewrite andb_true_r. unfold solid. cbn [snd]. apply negb_true_iff. destruct (existsb _ _) eqn:E; [|reflexivity]. apply existsb_exists in E as (c & I & E). apply byte_eqb_eq in E. subst c.
  destruct (RefH2App.dec_plain n) as (D & _). rewrite forallb_forall in D. specialize (D _ I). discriminate D.
Qed.
(** The answers of the origin to GET and POST that go through: an error,
    or a content after 200. *)
Lemma origin_says q r0 w r fs b : reply q false = (r0, w, CKeep) -> rsp_sim r0 r -> down_of (req_method q) r = Some (fs, b) ->
  (exists p, p <> RefPolicy.NotModified /\ r0 = problem_reply (req_method q) false p) \/ exists b0, b0 <> [] /\ r0 = echo false b0.
Proof.
  intros R Sm D. destruct (down_is _ _ _ _ D) as (_ & _ & T & _ & M & N & _). destruct Sm as (_ & St & _ & _ & _ & Tr). rewrite T in Tr.
  assert (Mh : bytes_eqb (req_method q) s_CONNECT = false /\ bytes_eqb (req_method q) s_HEAD = false) by (unfold RefBridge.simple in M; apply orb_true_iff in M as [M|M]; apply bytes_eqb_eq in M; rewrite M; split; reflexivity). destruct Mh as [M1 M2].
  unfold reply in R. destruct (RefPolicy.policy q) as [p|].
  - injection R as <- _. left. exists p. split; [|reflexivity]. intros ->. cbn [problem_reply rsp_status] in St. rewrite <- St in N. unfold H2Resp.no_content in N. rewrite !orb_false_iff in N. destruct N as [[N _] _]. discriminate N.
  - rewrite M1 in R. destruct (can_upgrade q); [discriminate|]. rewrite M2 in R. destruct (_ && _).
    + injection R as <- _. inversion Tr.
    + unfold plain in R. injection R as <- _. right. exists (echo_body q). split; [|reflexivity]. unfold echo_body. destruct (bytes_eqb (req_method q) Conditional.s_GET); [intros Z; vm_compute in Z; discriminate Z|]. destruct (req_body q); intros Z; [vm_compute in Z|]; discriminate Z.
Qed.
Lemma relay_fit q r0 w r fs b : reply q false = (r0, w, CKeep) -> rsp_sim r0 r -> down_of (req_method q) r = Some (fs, b) -> Fit (req_method q) fs b /\ rsp_fields r = rsp_fields r0 /\ plain_hop (rsp_fields r) = true.
Proof.
  intros R Sm D. pose proof (origin_says _ _ _ _ _ _ R Sm D) as O. destruct (down_is _ _ _ _ D) as (-> & -> & _ & _ & M & _). destruct Sm as (_ & St & _ & Fs & Bd & _). rewrite <- St, <- Bd. clear D R.
  assert (S : forallb solid (rsp_fields r0) = true) by (destruct O as [(p & _ & ->)|(b0 & _ & ->)]; [destruct p; vm_compute; reflexivity|exact (digits_solid (length b0))]). rewrite (solid_same _ _ Fs S). clear S Fs St Bd.
  split; [|split; [reflexivity|destruct O as [(p & _ & ->)|(b0 & _ & ->)]; [destruct p; vm_compute; reflexivity|reflexivity]]].
  assert (K : req_method q = U "GET" \/ req_method q = U "POST") by (unfold RefBridge.simple in M; apply orb_true_iff in M as [M|M]; apply bytes_eqb_eq in M; auto). clear M.
  destruct O as [(p & Np & ->)|(b0 & Nb & ->)].
  - exists (mkResponse (1, 1) (RefPolicy.code p) [] (RefBridge.regular (problem_fields p)) (st_bytes (RefPolicy.code p)) []).
    destruct K as [-> | ->]; (destruct p; [..|now destruct Np|idtac|idtac|idtac|idtac]);
      (split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|split; [|split; [vm_compute; reflexivity|cbn; lia]]]]; constructor; try (vm_compute; (reflexivity || discriminate)); try (split; vm_compute; (reflexivity || lia || discriminate))).
  - exists (mkResponse (1, 1) 200 [] [] b0 []). split; [reflexivity|]. split; [reflexivity|]. split; [|split; [destruct K as [-> | ->]; reflexivity|cbn; lia]].
    destruct K as [-> | ->]; (constructor; try (vm_compute; (reflexivity || discriminate)); try (split; vm_compute; (reflexivity || lia || discriminate))).
Qed.
Lemma own_fit m st : bytes_eqb m s_CONNECT = false -> 400 <= st < 600 -> Fit m (fst (own_of m st)) (snd (own_of m st)).
Proof.
  intros C [L1 L2]. eexists. split; [reflexivity|]. split; [reflexivity|]. cbv zeta.
  assert (T : forallb (fun c => let s := RefH2App.section_of (mkResponse (1, 1) c [] [(H1Ser.s_Content_Length, H1Ser.dec 3)] [] []) in
    RefH2Message.section_ok (HFH2Fields.Response c) s && bytes_eqb (hd [] (field_values (U ":status") s)) (st_bytes c) && (length (field_values (U ":status") s) =? 1) && (decimal_value (st_bytes c) =? c) && forallb RefH2Wire.brief s && (length s <=? 5)) (seq 400 200) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in T. specialize (T st ltac:(apply in_seq; lia)). cbv zeta in T. rewrite !andb_true_iff in T. destruct T as [[[[[T1 T2] T3] T4] T5] T6]. apply bytes_eqb_eq in T2. apply Nat.eqb_eq in T3, T4. apply Nat.leb_le in T6.
  assert (Nb : no_body m st = bytes_eqb m s_HEAD) by (unfold no_body; replace (st <? 200) with false by (symmetry; apply Nat.ltb_ge; lia); replace (st =? 204) with false by (symmetry; apply Nat.eqb_neq; lia); replace (st =? 304) with false by (symmetry; apply Nat.eqb_neq; lia); rewrite andb_false_r, !orb_false_r; reflexivity).
  split; [|split; [unfold tunnel; rewrite C; cbn [rsp_status andb orb]; apply Nat.eqb_neq; lia|exact L2]].
  constructor; cbn [rsp_status rsp_body].
  - exact T1.
  - split; [|exact T4]. change (field_values (U ":status") (RefH2App.section_of (mkResponse (1, 1) st [] [(H1Ser.s_Content_Length, H1Ser.dec 3)] [] [])) = [st_bytes st]). destruct (field_values _ _) as [|v [|? ?]]; try discriminate T3. cbn [hd] in T2. now rewrite T2.
  - split; [exact T5|exact T6].
  - lia.
  - rewrite Nb. now intros ->.
  - rewrite Nb. intros ->. intros es E. unfold RefH2Message.length_fits. rewrite <- HFH2Message.data_sum, E. reflexivity.
Qed.
