(** * HF-X-IV, HFX39 (file HXRtUnits): the HTTP/2 connection of RT's round
      trip that is cut short, as an execution of streams

    [RTAbort] models the HTTP/2 connection by its frames, without octets.
    Each of its runs has a history of [HFXH2Unit]: the client is the end
    [Client], the gateway the end [Server];

        AAsk, AAnswer         a unit of a message said          [USay]
        ACancel, AReset       RST_STREAM said                   [USay]
        AHearC, AHearG        the next unit is read             [URead]
          with InFlight       of a stream this end has reset    [URead], not kept
          nothing noted       RST_STREAM on a closed stream     [URead], not kept

    - [cut_units]: the books of both ends, the streams they have reset,
      what is under way and what either has said and kept are the same;
    - [cut_never]: a stream that is closed for an end which has not kept
      the whole message on it brings that end none, whatever the other
      had said there and whatever comes. *)

From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Response HFH2Frames HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2AuditSession RefH2Watch RefH2Run RTSys RTAbort HFXH2Unit HFXH2Ends HFXH2Wire HFXH2Msg HXRefH2.
From FvHttp Require RefH2Safe RefH2Duo.
Import ListNotations.

Set Default Goal Selector "!".

Section Units.
Variable jobs : list job.
Definition item_of_unit (u : unit_) : item := match u with RTAbort.Piece e => Msg e | RTAbort.Rst => HFXH2Unit.Rst end.
Definition items_of (w : wire) : list (nat * item) := map (fun x => (fst x, item_of_unit (snd x))) w.

(** What an end has, and what the history says of it. *)
Record Sided (us : list uev) (s : ust) who (w : watch) (coming : wire) : Prop := {
  sd_seen : seen (p_book (u_end s who)) = seen (streams (w_snap w));
  sd_view : forall j, view (p_book (u_end s who)) j = view (streams (w_snap w)) j;
  sd_bye : p_bye (u_end s who) = None /\ received (w_snap w) = None;
  sd_rst : p_rst (u_end s who) = resets (w_snap w);
  sd_flags : p_says (u_end s who) = true /\ p_hears (u_end s who) = true;
  sd_said : half Local (w_seen w) = msgs (u_said s who);
  sd_kept : half Remote (w_seen w) = msgs (keeps who us);
  sd_way : skipn (u_read s who) (u_said s (other who)) = items_of coming }.
Definition Both us s (c g : watch) (up down : wire) : Prop := URun us s /\ Sided us s Client c down /\ Sided us s Server g up.

Lemma keeps_say who us w n i x : keeps who (us ++ [USay w n i x]) = keeps who us.
Proof. unfold keeps. rewrite hears_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma keeps_read who us w n i x k : keeps who (us ++ [URead w n i x k]) = keeps who us ++ if is_end w who && k then [(i, x)] else [].
Proof. unfold keeps. rewrite hears_app, filter_app, map_app. cbn. destruct (is_end w who), k; reflexivity. Qed.
Lemma step_of who w os w' : RTAbort.noted who w os = Some w' -> takes_ who (w_snap w) os = Some (w_snap w') /\ w_seen w' = w_seen w ++ os.
Proof. unfold RTAbort.noted. destruct (takes_ _ _ _) as [s|]; [|discriminate]. intros [= <-]. auto. Qed.
Lemma one_book who d i op n b' (p : peer) (s0 : snapshot) : seen (p_book p) = seen (streams s0) -> (forall j, view (p_book p) j = view (streams s0) j) -> book_move who d i op (streams s0) = Some n -> b' = n ->
  exists t, advance who (view (p_book p) i) d op = Some t /\ identifier who d (p_book p) i t /\ seen (write (p_book p) i t) = seen b' /\ forall j, view (write (p_book p) i t) j = view b' j.
Proof.
  intros Sn V M ->. destruct (book_move_ok _ _ _ _ _ _ M) as (t & A & I & ->). exists t. rewrite V. split; [exact A|]. split; [exact (identifier_same _ _ _ _ _ _ Sn (V i) I)|]. exact (write_same _ _ i t Sn V).
Qed.

(** An end says a unit. *)
Lemma unit_said us s who w wo way back i u w' : URun us s -> Sided us s who w back -> Sided us s (other who) wo way -> RTAbort.noted who w (sends i u) = Some w' ->
  exists us' s', URun us' s' /\ Sided us' s' who w' back /\ Sided us' s' (other who) wo (way ++ [(i, u)]).
Proof.
  intros R [A1 A2 [A3 A3'] A4 [A5 A6] A7 A8 A9] [B1 B2 B3 B4 B5 B6 B7 B8] N. destruct (step_of _ _ _ _ N) as [T W].
  assert (M : exists op n, op_of (item_of_unit u) = Some op /\ book_move who Local i op (streams (w_snap w)) = Some n /\ w_snap w' = Snap n (received (w_snap w)) (match item_of_unit u with HFXH2Unit.Rst => i :: resets (w_snap w) | _ => resets (w_snap w) end) /\ half Local (w_seen w') = half Local (w_seen w) ++ msgs [(i, item_of_unit u)] /\ half Remote (w_seen w') = half Remote (w_seen w)).
  { rewrite W. unfold half. rewrite !flat_map_app. destruct u as [e|]; cbn [sends takes_ item_of_unit] in *.
    - cbn [take go] in T. destruct (message_op e) as [op|] eqn:O; [|discriminate T]. destruct (_ && _ && _); [discriminate T|]. destruct (book_move _ _ _ _ _) as [n|] eqn:M; [|discriminate T]. cbn in T. injection T as T. exists op, n.
      split; [destruct e as [[|]| |]; try discriminate O; exact O|]. split; [exact M|]. split; [rewrite <- T; reflexivity|]. cbn. rewrite app_nil_r. auto.
    - cbn [take] in T. destruct (book_move _ _ _ _ _) as [n|] eqn:M; [|discriminate T]. cbn in T. injection T as T. exists Reset, n. split; [reflexivity|]. split; [exact M|]. split; [rewrite <- T; reflexivity|]. cbn. rewrite !app_nil_r. auto. }
  destruct M as (op & n & Op & M & Sn & Hl & Hr). destruct (one_book who Local i op n n (u_end s who) (w_snap w) A1 A2 M eq_refl) as (t & Ad & Id & W1 & W2).
  eexists (us ++ [_]), _. split; [eapply UR_step; [exact R|apply (US_say s who i (item_of_unit u) t); [exact A5|exists op; auto|rewrite A3; intros _; reflexivity]]|]. split.
  - constructor; cbn [say_ u_end u_said u_read]; unfold now_; rewrite ?at_here, ?at_other, ?Sn; cbn [moved p_book p_bye p_rst p_says p_hears streams received resets]; auto.
    + rewrite A4. reflexivity.
    + rewrite Hl, A7, msgs_app. reflexivity.
    + rewrite Hr, keeps_say. exact A8.
  - rewrite other_other in B8. constructor; cbn [say_ u_end u_said u_read]; unfold now_; rewrite ?at_other, ?other_other, ?at_here; auto; [rewrite keeps_say; exact B7|].
    destruct (read_said _ _ (other who) R) as (_ & _ & _ & L). rewrite other_other in L. rewrite skipn_app, B8. replace (u_read s (other who) - length (u_said s who)) with 0 by lia. unfold items_of. rewrite map_app. reflexivity.
Qed.
(** An end reads the next unit. *)
Lemma unit_read us s who w wo way i u rest w' : URun us s -> Sided us s who w ((i, u) :: rest) -> Sided us s (other who) wo way -> RTAbort.noted who w (reads_ (w_snap w) i u) = Some w' ->
  exists us' s', URun us' s' /\ Sided us' s' who w' rest /\ Sided us' s' (other who) wo way.
Proof.
  intros R [A1 A2 [A3 A3'] A4 [A5 A6] A7 A8 A9] [B1 B2 B3 B4 B5 B6 B7 B8] N. destruct (step_of _ _ _ _ N) as [T W].
  assert (Nx : nth_error (u_said s (other who)) (u_read s who) = Some (i, item_of_unit u)) by (rewrite <- (Nat.add_0_r (u_read s who)), <- nth_error_skipn, A9; reflexivity).
  assert (Rs : skipn (S (u_read s who)) (u_said s (other who)) = items_of rest) by (rewrite <- (Nat.add_1_l (u_read s who)), <- skipn_skipn, A9; reflexivity).
  assert (Oth : forall k p, Sided (us ++ [URead who (u_read s who) i (item_of_unit u) k]) (read_ s who p) (other who) wo way).
  { intros k p. constructor; cbn [read_ u_end u_said u_read]; unfold now_; rewrite ?at_other; auto. rewrite keeps_read, (proj2 (other_not who)). cbn [andb]. rewrite app_nil_r. exact B7. }
  assert (Late : w_snap w' = w_snap w -> half Local (w_seen w') = half Local (w_seen w) -> half Remote (w_seen w') = half Remote (w_seen w) -> view (streams (w_snap w)) i = Closed -> (In i (resets (w_snap w)) /\ is_msg (item_of_unit u) = true \/ item_of_unit u = HFXH2Unit.Rst) ->
    exists us' s', URun us' s' /\ Sided us' s' who w' rest /\ Sided us' s' (other who) wo way).
  { intros Sn Hl Hr V C. eexists (us ++ [_]), _. split; [eapply UR_step; [exact R|apply (US_late s who i (item_of_unit u)); [exact A6|exact Nx|rewrite A2; exact V|rewrite A4; exact C]]|]. split; [|apply Oth].
    constructor; cbn [read_ u_end u_said u_read]; unfold now_; rewrite ?at_here, ?Sn; auto; [congruence|]. rewrite keeps_read, andb_false_r, app_nil_r, Hr. exact A8. }
  assert (Kept_one : forall op n, op_of (item_of_unit u) = Some op -> book_move who Remote i op (streams (w_snap w)) = Some n -> w_snap w' = advance_book (w_snap w) n -> half Local (w_seen w') = half Local (w_seen w) -> half Remote (w_seen w') = half Remote (w_seen w) ++ msgs [(i, item_of_unit u)] ->
    exists us' s', URun us' s' /\ Sided us' s' who w' rest /\ Sided us' s' (other who) wo way).
  { intros op n Op M Sn Hl Hr. destruct (one_book who Remote i op n n (u_end s who) (w_snap w) A1 A2 M eq_refl) as (t & Ad & Id & W1 & W2). eexists (us ++ [_]), _. split; [eapply UR_step; [exact R|apply (US_read s who i (item_of_unit u) t); [exact A6|exact Nx|exists op; auto]]|]. split; [|apply Oth].
    constructor; cbn [read_ u_end u_said u_read]; unfold now_; rewrite ?at_here, ?Sn; cbn [moved p_book p_bye p_rst p_says p_hears advance_book streams received resets]; auto; [congruence|]. rewrite keeps_read, is_end_same. cbn [andb]. rewrite msgs_app, Hr, A8. reflexivity. }
  rewrite W in *. unfold half in *. rewrite !flat_map_app in *. destruct u as [e|]; cbn [reads_ item_of_unit] in *.
  - destruct (member i (resets (w_snap w))) eqn:Mb; cbn [takes_] in T.
    + apply Late.
      * cbn [take] in T. destruct e as [[f|id] fs|f d z|]; try discriminate T; (destruct (_ && _); [|discriminate T]); injection T as <-; reflexivity.
      * cbn. rewrite app_nil_r. reflexivity.
      * cbn. rewrite app_nil_r. reflexivity.
      * cbn [take] in T. rewrite Mb in T. cbn [andb] in T. unfold shut in T. destruct (view (streams (w_snap w)) i); try reflexivity; destruct e as [[f|id] fs|f d z|]; discriminate T.
      * left. split; [|reflexivity]. unfold member in Mb. apply existsb_exists in Mb as (j & I & E). apply Nat.eqb_eq in E. subst j. exact I.
    + cbn [take go] in T. destruct (message_op e) as [op|] eqn:O; [|discriminate T]. cbn [remote negb andb] in T. destruct (book_move _ _ _ _ _) as [n|] eqn:M; [|discriminate T]. cbn in T. injection T as T.
      apply (Kept_one op n); [destruct e as [[|]| |]; try discriminate O; exact O|exact M|symmetry; exact T|cbn; rewrite app_nil_r; reflexivity|reflexivity].
  - destruct (shut (streams (w_snap w)) i) eqn:Sh; cbn [takes_] in T.
    + apply Late; try (cbn; rewrite app_nil_r; reflexivity); [injection T as <-; reflexivity|unfold shut in Sh; destruct (view _ i); try discriminate Sh; reflexivity|right; reflexivity].
    + cbn [take go remote] in T. destruct (book_move _ _ _ _ _) as [n|] eqn:M; [|discriminate T]. cbn in T. injection T as T. apply (Kept_one Reset n); [reflexivity|exact M|symmetry; exact T|cbn; rewrite app_nil_r; reflexivity|cbn; rewrite !app_nil_r; reflexivity].
Qed.

Lemma start_blank y : start jobs = Some y -> w_snap (c_watch y) = HFH2AuditSession.start /\ w_seen (c_watch y) = [] /\ w_snap (g_watch y) = HFH2AuditSession.start /\ w_seen (g_watch y) = [].
Proof.
  unfold start. destruct (mux_client jobs) as [c|] eqn:M; [|discriminate]. destruct gate_link as [k|] eqn:L; [|discriminate]. intros [= <-]. unfold mux_client in M. destruct (_ && _); [|discriminate M]. unfold mux_open in M.
  pose proof (RefH2Duo.started_as Client) as E. cbn iota in E, M. destruct (say _ _ _ _) as [kc|]; [|discriminate M]. injection M as <-. injection E as E.
  assert (E' : option_map (fun k => (w_snap (k_watch k), w_seen (k_watch k))) gate_link = Some (HFH2AuditSession.start, [])) by (vm_compute; reflexivity).
  rewrite L in E'. injection E' as E1 E2. unfold c_watch, g_watch, watch_of. cbn [y_c y_g m_link g_dn]. rewrite E, E1, E2. auto.
Qed.
(** Every run. *)
Theorem cut_units t u x : RTAbort.Run jobs t u x -> exists us s, Both us s (c_watch (x_core x)) (g_watch (x_core x)) (x_up x) (x_down x).
Proof.
  induction 1 as [x B|t u x a x' es ns _ (us & s & R & Sc & Sg) A].
  - unfold begin in B. destruct (start jobs) as [y|] eqn:S; [|discriminate B]. injection B as <-. exists [], ust0.
    destruct (start_blank _ S) as (W1 & W2 & W3 & W4). split; [constructor|]. cbn [x_core x_up x_down]. split; constructor; rewrite ?W1, ?W2, ?W3, ?W4; try reflexivity; split; reflexivity.
  - assert (Same : c_watch (x_core x') = c_watch (x_core x) -> g_watch (x_core x') = g_watch (x_core x) -> x_up x' = x_up x -> x_down x' = x_down x -> exists us s, Both us s (c_watch (x_core x')) (g_watch (x_core x')) (x_up x') (x_down x')) by (intros -> -> -> ->; exists us, s; split; auto).
    destruct a as [m|i n|i| |i n|i| | | |i st|i n]; cbn [acts] in A.
    + destruct (allowed x m) eqn:Al; [|discriminate A]. destruct (step m (x_core x)) as [[y' es']|] eqn:S; [|discriminate A]. injection A as <- <- <-. destruct (upward_h2 _ _ _ _ (allowed_up _ _ Al) S) as [Ec El]. apply Same; try reflexivity; cbn [on_core x_core]; [unfold c_watch; rewrite Ec; reflexivity|unfold g_watch, watch_of; rewrite El; reflexivity].
    + destruct (job_of jobs i) as [j|]; [|discriminate A]. destruct (job_ok j); [|discriminate A]. destruct (next_unit _ _ _ _) as [e|]; [|discriminate A]. unfold c_does in A. destruct (RTAbort.noted _ _ _) as [w|] eqn:N; [|discriminate A]. injection A as <- <- <-.
      destruct (unit_said _ _ Client _ _ _ _ _ _ _ R Sc Sg N) as (us' & s' & R' & Sc' & Sg'). exists us', s'. split; [exact R'|]. auto.
    + unfold c_does in A. destruct (RTAbort.noted _ _ _) as [w|] eqn:N; [|discriminate A]. injection A as <- <- <-. destruct (unit_said _ _ Client _ _ _ _ _ _ _ R Sc Sg N) as (us' & s' & R' & Sc' & Sg'). exists us', s'. split; [exact R'|]. auto.
    + destruct (x_down x) as [|[i u0] l] eqn:Dn; [discriminate A|]. unfold c_does in A. destruct (RTAbort.noted _ _ _) as [w|] eqn:N; [|discriminate A]. injection A as <- <- <-. destruct (unit_read _ _ Client _ _ _ _ _ _ _ R Sc Sg N) as (us' & s' & R' & Sc' & Sg'). exists us', s'. split; [exact R'|]. auto.
    + destruct (whole _ i); [|discriminate A]. destruct (answer_of x i) as [[fs b]|]; [|discriminate A]. destruct (next_unit _ _ _ _) as [e|]; [|discriminate A]. unfold g_does in A. destruct (RTAbort.noted _ _ _) as [w|] eqn:N; [|discriminate A]. injection A as <- <- <-.
      destruct (unit_said _ _ Server _ _ _ _ _ _ _ R Sg Sc N) as (us' & s' & R' & Sg' & Sc'). exists us', s'. split; [exact R'|]. auto.
    + unfold g_does in A. destruct (RTAbort.noted _ _ _) as [w|] eqn:N; [|discriminate A]. injection A as <- <- <-. destruct (unit_said _ _ Server _ _ _ _ _ _ _ R Sg Sc N) as (us' & s' & R' & Sg' & Sc'). exists us', s'. split; [exact R'|]. auto.
    + destruct (x_up x) as [|[i u0] l] eqn:Up; [discriminate A|]. unfold g_does in A. destruct (RTAbort.noted _ _ _) as [w|] eqn:N; [|discriminate A]. injection A as <- <- <-. destruct (unit_read _ _ Server _ _ _ _ _ _ _ R Sg Sc N) as (us' & s' & R' & Sg' & Sc'). exists us', s'. split; [exact R'|]. auto.
    + destruct (x_shut x); [discriminate A|]. injection A as <- <- <-. apply Same; reflexivity.
    + destruct (_ && _ && _); [|discriminate A]. injection A as <- <- <-. apply Same; reflexivity.
    + destruct (whole _ i) as [[fs b]|]; [|discriminate A]. destruct (answer_of x i); [discriminate A|]. destruct (_ && _); [|discriminate A]. injection A as <- <- <-. apply Same; reflexivity.
    + destruct (answer_of x i); [discriminate A|]. destruct (fetched _ _); [|discriminate A]. injection A as <- <- <-. apply Same; reflexivity.
Qed.
Lemma got_ended who i us : Got who i us -> RefH2Duo.ended (project i (msgs (keeps who us))) = true.
Proof.
  intros (n & x & I & F). destruct (fin_msg _ F) as (e & ->). apply existsb_exists.
  assert (K : In (i, Msg e) (keeps who us)) by (unfold keeps; apply in_map_iff; exists ((i, Msg e), true); split; [reflexivity|]; apply filter_In; split; [|reflexivity]; unfold hears; apply in_flat_map; exists (URead who n i (Msg e) true); split; [exact I|]; rewrite is_end_same; left; reflexivity).
  assert (Q : In (i, e) (msgs (keeps who us))) by (unfold msgs; apply in_flat_map; exists (i, Msg e); split; [exact K|left; reflexivity]).
  destruct e as [[f|id] fs|f d z|]; try discriminate F; cbn in F; subst f; [exists (Head true fs)|exists (Chunk true d)]; (split; [|reflexivity]); unfold project; apply in_flat_map; eexists; (split; [exact Q|]); unfold for_stream; cbn [fst snd]; rewrite Nat.eqb_refl; left; reflexivity.
Qed.
Theorem cut_never t u x : RTAbort.Run jobs t u x -> exists us s, Both us s (c_watch (x_core x)) (g_watch (x_core x)) (x_up x) (x_down x) /\ forall i,
  (shut (streams (w_snap (c_watch (x_core x)))) i = true -> RefH2Duo.ended (c_read (x_core x) i) = false -> NeverU us (Got Client i)) /\
  (shut (streams (w_snap (g_watch (x_core x)))) i = true -> RefH2Duo.ended (g_read (x_core x) i) = false -> NeverU us (Got Server i)).
Proof.
  intros R. destruct (cut_units _ _ _ R) as (us & s & B). exists us, s. split; [exact B|]. destruct B as (U & Sc & Sg). intros i.
  assert (One : forall who w way, Sided us s who w way -> shut (streams (w_snap w)) i = true -> RefH2Duo.ended (project i (half Remote (w_seen w))) = false -> NeverU us (Got who i)).
  { intros who w way [_ A2 _ _ _ _ A7 _] Sh En. apply (never_got _ s _ _ U).
    - right. unfold sv. rewrite A2. unfold shut in Sh. destruct (view _ i); try discriminate Sh. exact Logic.I.
    - intros Gt. apply got_ended in Gt. rewrite A7, Gt in En. discriminate En. }
  split; [exact (One _ _ _ Sc)|exact (One _ _ _ Sg)].
Qed.
End Units.
