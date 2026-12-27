(** The closed system: the HTTP/2 client and the origin server of this
    repository on one connection.

    What one writes is what the other reads, in order; everything else is
    open: how much of what is offered is written at a time, how the octets
    are cut when they are read, how the steps of the two are mixed, and,
    if [cuts] is on, when a side finds the connection gone. In no such run
    does either program fail ([joined]): whatever is read is a prefix of
    the frames that the other has said, and each of them is taken. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Conform RefH2Notes RefH2Way RefH2Duo RefH2Rest.
From FvHttp Require HFH2Envelope RefH2.
Import ListNotations.
Module E := HFH2Envelope.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).

(** ** Octets that are not yet all there *)
Lemma extract_stuck x y f : E.extract 16384 x = E.Error f -> E.extract 16384 (x ++ y) = E.Error f.
Proof.
  destruct x as [|a [|b [|c [|t [|g [|i [|j [|k [|l x]]]]]]]]]; try discriminate. cbn [app E.extract].
  destruct (E.check _ _); [auto|]. cbv zeta. destruct (Nat.ltb _ _); discriminate.
Qed.
Lemma expect_start p : forall x y z, x ++ y = p ++ z -> match expect false p x with Wait => True | Read _ r => x = p ++ r /\ r ++ y = z | HFH2Control.Failed _ => False end.
Proof.
  induction p as [|b p IH]; intros x y z E; cbn [expect]; [destruct x; auto|]. destruct x as [|c x]; [exact I|]. injection E as -> E. rewrite (proj2 (byte_eqb_eq b b) eq_refl).
  specialize (IH _ _ _ E). destruct (expect false p x); auto. destruct IH as [-> H]. auto.
Qed.
Lemma octets_app who a b : octets who (a ++ b) = octets who a ++ octets who b.
Proof. apply flat_map_app. Qed.
Lemma octets_none who xs : octets who xs = [] -> xs = [].
Proof. destruct xs as [|x xs]; [auto|]. unfold octets. cbn [flat_map]. destruct (put who x) as [[[? ?] ?] ?]. discriminate. Qed.

(** ** The closed system *)
(** What a program does next. [v] is what the other has written and this
    side not read, and [gone] says when it may find the connection ended. *)
Inductive does (gone : Prop) (v : bytes) m : act -> mux -> Prop :=
| D_write w n : mux_next m = H2Write w -> 0 < n -> n <= length w -> does gone v m (Out (firstn n w)) (mux_did m (H2Wrote n))
| D_read y r : mux_next m = H2Read -> y <> [] -> v = y ++ r -> does gone v m (Inn y) (mux_did m (H2Came y))
| D_gone : mux_next m = H2Read -> gone -> does gone v m End (mux_did m H2Gone)
| D_show rs : mux_next m = H2Report rs -> does gone v m (Show rs) (mux_shown m).
Definition by_side who (t : list (endpoint * act)) := flat_map (fun x => if same_end who (fst x) then [snd x] else []) t.
Definition unread who t := skipn (length (came (by_side who t))) (wrote (by_side (other who) t)).
(** One history [t] of both. Without [cuts] only the server finds the
    connection ended, and only after the client has finished and it has
    read all. *)
Inductive closed (cuts : bool) c0 s0 : list (endpoint * act) -> mux -> mux -> Prop :=
| J_open : closed cuts c0 s0 [] c0 s0
| J_client t c s a c' : closed cuts c0 s0 t c s -> does (cuts = true) (unread Client t) c a c' -> closed cuts c0 s0 (t ++ [(Client,a)]) c' s
| J_server t c s a s' : closed cuts c0 s0 t c s -> does (cuts = true \/ mux_next c = H2Finished /\ unread Server t = []) (unread Server t) s a s' -> closed cuts c0 s0 (t ++ [(Server,a)]) c s'.

(** ** One side *)
(** [D a b P Q]: this side's watch, the other's, what this side has said
    and the other not heard, and what the other has said and this side not
    heard. [T] is a toll that every step pays. *)
Section Side.
Variables (who : endpoint) (jobs : list job) (D : watch -> watch -> list note -> list note -> Prop) (T : watch -> watch -> list note -> list note -> nat).
Hypothesis fits : fit_jobs who jobs.
Hypothesis is_well : forall a b P Q, D a b P Q -> well who jobs a.
Hypothesis says : forall a b P Q f, D a b P Q -> next_out who jobs a = Some f -> exists x a', f = put who x /\ fine x /\
  say_frames (length (octets_of f)) who (judge who) (octets_of f) a = Some a' /\ D a' b (P ++ [x]) Q /\ T a' b (P ++ [x]) Q < T a b P Q.
Hypothesis hears : forall a b P y Q, D a b P (y :: Q) -> w_due a = [] -> fine y /\ exists a',
  observe who (judge who) Remote (top_of (put (other who) y)) (load_of (put (other who) y)) a = Some a' /\ D a' b P Q /\ T a' b P Q < T a b P (y :: Q).
Hypothesis leaves : forall a b P Q, D a b P Q -> through who jobs a = true -> exists x, farewell who 0 a = put who x /\
  say_frames (length (octets_of (farewell who 0 a))) who (judge who) (octets_of (farewell who 0 a)) a = Some a /\ D a b (P ++ [x]) Q /\ T a b (P ++ [x]) Q = S (T a b P Q).

Definition early k := if k_magic k then magic else [].
Definition awaited k (u : bytes) Q := k_rest k ++ u = early k ++ octets (other who) Q.
Definition ahead k b P Q := T (k_watch k) b P Q + if k_magic k then 1 else 0.
Lemma hear_next k b P Q u : D (k_watch k) b P Q -> w_due (k_watch k) = [] -> awaited k u Q -> match hear who (judge who) k with
  | Waiting => u = [] -> k_magic k = false /\ k_rest k = [] /\ Q = []
  | Stop _ => False
  | Took k' => k_heard k' = k_heard k /\ k_said k' = k_said k /\ k_left k' = k_left k /\ k_magic k' = false /\ exists Q', D (k_watch k') b P Q' /\ awaited k' u Q' /\ ahead k' b P Q' < ahead k b P Q end.
Proof.
  intros A Du W. unfold hear, awaited, early, ahead in *. destruct (k_magic k) eqn:M.
  - pose proof (expect_start _ _ _ _ W) as X. destruct (expect false magic (k_rest k)) as [|e|b0 r] eqn:Ex; [|exact X|].
    + intros ->. exfalso. rewrite app_nil_r in W. rewrite W in Ex. assert (Y : expect false magic (magic ++ octets (other who) Q) = Read tt (octets (other who) Q)) by (now apply expect_exact). rewrite Y in Ex. discriminate.
    + destruct X as [_ X]. cbn [k_watch k_heard k_said k_left k_magic k_rest]. repeat (split; [reflexivity|]). exists Q. split; [exact A|]. split; [exact X|]. lia.
  - cbn [Datatypes.app] in W. destruct Q as [|y Q].
    + cbn [octets flat_map] in W. apply app_eq_nil in W as [W1 W2]. rewrite W1. cbn [E.extract]. auto.
    + destruct (hears _ _ _ _ _ A Du) as (Fy & a' & O & A' & L). destruct (put_reads (other who) y (octets (other who) Q) Fy) as (X & _). change (octets_of (put (other who) y) ++ octets (other who) Q) with (octets (other who) (y :: Q)) in X.
      rewrite <- W in X. destruct (E.extract 16384 (k_rest k)) as [|f|h pl rest] eqn:Ex.
      * intros ->. rewrite app_nil_r in X. congruence.
      * rewrite (extract_stuck _ u _ Ex) in X. discriminate.
      * rewrite (extract_more _ u _ _ _ Ex) in X. injection X as -> -> R. rewrite O. cbn [k_watch k_heard k_said k_left k_magic k_rest]. repeat (split; [reflexivity|]). exists Q. split; [exact A'|]. split; [exact R|]. lia.
Qed.

(** What one [pump] comes to. *)
Record moved_on b P Q u k k' (ph : phase) P1 Q' : Prop := {
  mo_heard : k_heard k' = k_heard k;
  mo_said : k_said k' = k_said k ++ octets who P1; mo_left : k_left k' = k_left k ++ octets who P1;
  mo_still : D (k_watch k') b (P ++ P1) Q'; mo_waits : awaited k' u Q';
  mo_ends : ph = Live /\ (k' = k /\ P1 = [] /\ Q' = Q \/ ahead k' b (P ++ P1) Q' < ahead k b P Q) \/ ph = Done /\ through who jobs (k_watch k') = true /\ ahead k' b (P ++ P1) Q' <= S (ahead k b P Q) }.
Lemma pump_on fuel b P u : forall k Q k' ph, D (k_watch k) b P Q -> awaited k u Q -> size_of k < fuel -> pump fuel who jobs k = (k',ph) -> exists P1 Q', moved_on b P Q u k k' ph P1 Q'.
Proof.
  induction fuel as [|n IH]; intros k Q k' ph A W L E; [lia|]. cbn [pump] in E. destruct (next_out who jobs (k_watch k)) as [f|] eqn:N.
  - destruct (says _ _ _ _ _ A N) as (x & a' & -> & Fx & S & A' & Lt). destruct (say_does _ _ _ _ _ S) as (k2 & S2 & E2 & L2). rewrite S2 in E. injection E as <- <-.
    destruct (say_fields _ _ _ _ _ S2) as (H1 & H2 & H3 & H4 & H5). exists [x],Q. assert (Ox : octets who [x] = octets_of (put who x)) by (unfold octets; cbn; now rewrite app_nil_r).
    constructor; rewrite ?Ox, ?E2; auto; [unfold awaited, early; now rewrite H4, H5|]. left. split; [reflexivity|]. right. unfold ahead. rewrite E2, H4. lia.
  - pose proof (quiet_due _ _ _ N) as Du. destruct (through who jobs (k_watch k)) eqn:Th.
    + destruct (leaves _ _ _ _ A Th) as (x & Ef & S & A' & Lt). injection E as <- <-. unfold leave. destruct (say_does _ _ _ _ _ S) as (k2 & S2 & E2 & L2). rewrite S2.
      destruct (say_fields _ _ _ _ _ S2) as (H1 & H2 & H3 & H4 & H5). exists [x],Q. assert (Ox : octets who [x] = octets_of (farewell who 0 (k_watch k))) by (rewrite Ef; unfold octets; cbn; now rewrite app_nil_r).
      constructor; rewrite ?Ox, ?E2; auto; [unfold awaited, early; now rewrite H4, H5|]. right. split; [reflexivity|]. split; [exact Th|]. unfold ahead. rewrite E2, H4. lia.
    + pose proof (hear_next _ _ _ _ _ A Du W) as H. destruct (hear who (judge who) k) as [|r|k2] eqn:Hk; [|destruct H|].
      * injection E as <- <-. exists [],Q. constructor; cbn [octets flat_map]; rewrite ?app_nil_r; auto 7.
      * destruct H as (H1 & H2 & H3 & _ & Q2 & A2 & W2 & L2). destruct (hear_well _ _ _ _ (is_well _ _ _ _ A) N Hk) as [_ Sz].
        destruct (IH _ _ _ _ A2 W2 ltac:(lia) E) as (P1 & Q' & [B1 B2 B3 B4 B5 B6]). exists P1,Q'. constructor; try congruence.
        destruct B6 as [(-> & [(-> & -> & ->)|B])|(-> & B7 & B)]; [left; split; [reflexivity|]; right; rewrite app_nil_r; exact L2|left; split; [reflexivity|]; right; lia|right; split; [reflexivity|]; split; [exact B7|lia]].
Qed.

(** The program after a step that lets it go on. *)
Definition seat m := m_who m = who /\ m_jobs m = jobs.
Record gone_on b P Q u k m' P1 Q' : Prop := {
  go_seat : seat m'; go_on : moved_on b P Q u k (m_link m') (m_phase m') P1 Q';
  go_quiet : m_phase m' = Live -> P1 = [] -> quiet who jobs (m_link m'); go_show : m_phase m' = Live -> m_show m' = [] }.
Lemma forward_on m k b P Q u : seat m -> k_left k = [] -> D (k_watch k) b P Q -> awaited k u Q -> exists P1 Q', gone_on b P Q u k (go_forward m k) P1 Q'.
Proof.
  intros [S1 S2] Lf A W. unfold go_forward. rewrite S1, S2. destruct (pump _ _ _ _) as [k' ph] eqn:E. assert (Sz : size_of k < fuel_for k) by (unfold fuel_for, size_of; destruct (k_magic k); lia).
  destruct (pump_on _ _ _ _ _ _ _ _ A W Sz E) as (P1 & Q' & M). exists P1,Q'. constructor; cbn [m_who m_jobs m_link m_phase m_show]; [split; auto|exact M| |].
  - intros -> ->. destruct (pump_well _ _ _ fits _ _ _ (is_well _ _ _ _ A) Sz E) as [_ X]. destruct (X eq_refl) as [_ Y]. apply Y. rewrite (mo_left _ _ _ _ _ _ _ _ _ M), Lf. reflexivity.
  - now intros ->.
Qed.

(** ** A step of one side *)
Definition live m := match m_phase m with Live => true | _ => false end.
Definition height m b P Q := ahead (m_link m) b P Q + if live m then 2 else 0.
Definition offer m := length (k_left (m_link m)) + match m_show m with [] => 0 | _ => 1 end.
Record placed_side b P Q u m : Prop := {
  ps_seat : seat m; ps_still : D (k_watch (m_link m)) b P Q; ps_waits : awaited (m_link m) u Q;
  ps_never : forall r, m_phase m <> Failed r; ps_show : m_phase m = Live -> m_show m = [] }.
Record stepped b P Q u m a m' P1 Q' u' : Prop := {
  st_place : placed_side b (P ++ P1) Q' u' m';
  st_said : k_said (m_link m') = k_said (m_link m) ++ octets who P1;
  st_read : u = came [a] ++ u';
  st_done : m_phase m' = Done -> m_phase m = Done /\ k_watch (m_link m') = k_watch (m_link m) \/ a = End \/ through who jobs (k_watch (m_link m')) = true;
  st_down : height m' b (P ++ P1) Q' < height m b P Q \/ P1 = [] /\ Q' = Q /\ height m' b P Q = height m b P Q /\ (offer m' < offer m /\ u' = u \/ offer m' = offer m /\ length u' < length u) }.
Lemma idle_reads m : mux_next m = H2Read -> m_phase m = Live /\ k_left (m_link m) = [].
Proof. unfold mux_next. destruct (k_left _); [|discriminate]. destruct (m_phase m); auto; destruct (m_show m); discriminate. Qed.
Lemma went_on b P Q u v m a k m' P1 Q' : placed_side b P Q u m -> m_phase m = Live -> k_watch k = k_watch (m_link m) -> k_said k = k_said (m_link m) -> k_magic k = k_magic (m_link m) -> k_left k = [] ->
  gone_on b P Q v k m' P1 Q' -> u = came [a] ++ v -> (0 < length (k_left (m_link m)) /\ came [a] = [] \/ k_left (m_link m) = [] /\ came [a] <> []) -> exists P1 Q' u', stepped b P Q u m a m' P1 Q' u'.
Proof.
  intros [S A W Nv Sh] Lv Ew Es Em Lf [G1 [M1 M2 M3 M4 M5 M6] _ G4] R K. exists P1,Q',v. assert (Ah : ahead k b P Q = ahead (m_link m) b P Q) by (unfold ahead; now rewrite Ew, Em).
  constructor; auto.
  - constructor; auto. intros r X. destruct M6 as [[Y _]|[Y _]]; congruence.
  - now rewrite M2, Es.
  - intros X. destruct M6 as [[Y _]|[_ [Y _]]]; [congruence|auto].
  - unfold height, live, offer. rewrite Lv, (Sh Lv). rewrite Ah in M6. destruct M6 as [[Y [(E1 & -> & ->)|L]]|(Y & _ & L)]; rewrite Y; [|left; lia|left; lia].
    right. rewrite (G4 Y), E1. assert (ahead k b P Q = ahead (m_link m) b P Q) as -> by exact Ah. repeat (split; [reflexivity|]). rewrite Lf.
    destruct K as [[K1 K2]|[K1 K2]]; [left; split; [cbn; lia|now rewrite R, K2]|right; rewrite K1; split; [reflexivity|]]. rewrite R, length_app. destruct (came [a]); [now destruct K2|cbn; lia].
Qed.
Lemma side_steps gone v more b P Q u m a m' : placed_side b P Q u m -> u = v ++ more -> does gone v m a m' -> exists P1 Q' u', stepped b P Q u m a m' P1 Q' u'.
Proof.
  intros Pl Ev X. pose proof Pl as [S A W Nv Sh]. inversion X as [w n N N0 Ln|y r N Ny Er|N G|rs N]; subst.
  - assert (Lf : k_left (m_link m) = w) by (unfold mux_next in N; destruct (k_left (m_link m)); [destruct (m_phase m); try discriminate; destruct (m_show m); discriminate|now injection N as <-]).
    assert (Same : forall m', m' = Mux (m_who m) (m_jobs m) (written n (m_link m)) (m_show m) (m_phase m) -> exists P1 Q' u', stepped b P Q (v ++ more) m (Out (firstn n w)) m' P1 Q' u').
    { intros ? ->. exists [],Q,(v ++ more). constructor; cbn [m_link written k_said k_watch m_phase octets flat_map]; rewrite ?app_nil_r; auto.
      - constructor; auto.
      - right. repeat (split; [reflexivity|]). left. split; [|reflexivity]. unfold offer. cbn [m_link written k_left m_show]. rewrite Lf, length_skipn. lia. }
    unfold mux_did in *. destruct (m_phase m) eqn:Ph; [|now apply Same..]. destruct (k_left (written n (m_link m))) eqn:Lw; [|now apply Same]. clear Same.
    destruct (forward_on m (written n (m_link m)) b P Q (v ++ more) S Lw A W) as (P1 & Q' & G0). eapply went_on; try exact G0; auto. left. split; [rewrite Lf; lia|reflexivity].
  - destruct (idle_reads _ N) as [Ph Lf]. unfold mux_did in *. rewrite Ph, Lf in *. rewrite <- app_assoc in *.
    assert (W' : awaited (came_in y (m_link m)) (r ++ more) Q) by (unfold awaited in *; cbn [came_in k_rest k_magic early]; rewrite <- app_assoc; exact W).
    destruct (forward_on m (came_in y (m_link m)) b P Q (r ++ more) S Lf A W') as (P1 & Q' & G0). eapply went_on; try exact G0; auto; [cbn; now rewrite app_nil_r|]. right. split; [exact Lf|]. cbn. now rewrite app_nil_r.
  - destruct (idle_reads _ N) as [Ph Lf]. unfold mux_did in *. rewrite Ph, Lf in *. exists [],Q,(v ++ more). constructor; cbn [m_link m_phase octets flat_map]; rewrite ?app_nil_r; auto.
    + constructor; auto; discriminate.
    + left. unfold height, live. cbn [m_link m_phase]. rewrite Ph. lia.
  - assert (K : m_phase m = Done /\ m_show m = rs /\ rs <> []).
    { unfold mux_next in N. destruct (k_left _); [|discriminate]. destruct (m_phase m) eqn:Ph; try discriminate; [|now destruct (Nv r)]. destruct (m_show m); [discriminate|]. injection N as <-. repeat split; discriminate. }
    destruct K as (Ph & Es & Ne). exists [],Q,(v ++ more). constructor; cbn [mux_shown m_link m_phase octets flat_map]; rewrite ?app_nil_r; auto.
    + constructor; auto.
    + right. repeat (split; [reflexivity|]). left. split; [|reflexivity]. unfold offer. cbn [mux_shown m_link m_show]. rewrite Es. destruct rs; [now destruct Ne|lia].
Qed.
(** Nothing on the way, and nothing to do: nothing is left to say either. *)
Lemma side_rests b P Q m : placed_side b P Q [] m -> (m_phase m = Live -> k_left (m_link m) = [] -> quiet who jobs (m_link m)) -> mux_next m = H2Read -> Q = [] /\ next_out who jobs (k_watch (m_link m)) = None /\ k_magic (m_link m) = false.
Proof.
  intros [S A W _ _] Qu N. destruct (idle_reads _ N) as [Ph Lf]. destruct (Qu Ph Lf) as (N0 & _ & H). pose proof (hear_next _ _ _ _ _ A (quiet_due _ _ _ N0) W) as X. rewrite H in X. destruct (X eq_refl) as (? & _ & ?). auto.
Qed.
End Side.

(** ** Both sides *)
Definition of_client jobs (a b : watch) P Q := Duo jobs a b P Q.
Definition of_server jobs (a b : watch) P Q := Duo jobs b a Q P.
Definition toll_c jobs a b P Q := toll jobs a b P Q.
Definition toll_s jobs a b P Q := toll jobs b a Q P.
Section Both.
Variable jobs : list job.
Hypothesis J : jobs_fine jobs.
Lemma c_fits : fit_jobs Client jobs. Proof. intros _. exact J. Qed.
Lemma s_fits : fit_jobs Server []. Proof. intros X. discriminate X. Qed.
Lemma c_well a b P Q : of_client jobs a b P Q -> well Client jobs a. Proof. apply du_client. Qed.
Lemma s_well a b P Q : of_server jobs a b P Q -> well Server [] a. Proof. apply du_server. Qed.
Lemma c_says a b P Q f : of_client jobs a b P Q -> next_out Client jobs a = Some f -> exists x a', f = put Client x /\ fine x /\
  say_frames (length (octets_of f)) Client (judge Client) (octets_of f) a = Some a' /\ of_client jobs a' b (P ++ [x]) Q /\ toll_c jobs a' b (P ++ [x]) Q < toll_c jobs a b P Q.
Proof. intros A N. destruct (client_says _ _ _ _ _ _ A N) as (x & a' & E & Sp & Fx & S & Ef & A'). exists x,a'. repeat (split; [assumption|]). exact (toll_client_says _ _ _ _ _ _ _ Ef Sp Fx A'). Qed.
Lemma s_says a b P Q f : of_server jobs a b P Q -> next_out Server [] a = Some f -> exists x a', f = put Server x /\ fine x /\
  say_frames (length (octets_of f)) Server (judge Server) (octets_of f) a = Some a' /\ of_server jobs a' b (P ++ [x]) Q /\ toll_s jobs a' b (P ++ [x]) Q < toll_s jobs a b P Q.
Proof. intros A N. destruct (server_says _ _ _ _ _ _ A N) as (x & a' & E & Sp & Fx & S & Ef & A'). exists x,a'. repeat (split; [assumption|]). exact (toll_server_says _ _ _ _ _ _ _ Ef Sp Fx A'). Qed.
Lemma c_hears a b P y Q : of_client jobs a b P (y :: Q) -> w_due a = [] -> fine y /\ exists a',
  observe Client (judge Client) Remote (top_of (put (other Client) y)) (load_of (put (other Client) y)) a = Some a' /\ of_client jobs a' b P Q /\ toll_c jobs a' b P Q < toll_c jobs a b P (y :: Q).
Proof.
  intros A Du. split; [exact (Forall_inv (wy_fine _ _ _ _ _ (du_down _ _ _ _ _ A)))|]. destruct (client_takes _ _ _ _ _ _ A) as (a' & O). exists a'. split; [exact O|].
  destruct (client_hears _ _ _ _ _ _ _ A Du O) as [Ef A']. split; [exact A'|]. exact (toll_client_hears _ _ _ _ _ _ _ Ef Du).
Qed.
Lemma s_hears a b P y Q : of_server jobs a b P (y :: Q) -> w_due a = [] -> fine y /\ exists a',
  observe Server (judge Server) Remote (top_of (put (other Server) y)) (load_of (put (other Server) y)) a = Some a' /\ of_server jobs a' b P Q /\ toll_s jobs a' b P Q < toll_s jobs a b P (y :: Q).
Proof.
  intros A Du. split; [exact (Forall_inv (wy_fine _ _ _ _ _ (du_up _ _ _ _ _ A)))|]. destruct (server_takes _ _ _ _ _ _ A) as (a' & O). exists a'. split; [exact O|].
  destruct (server_hears _ _ _ _ _ _ _ A Du O) as [Ef A']. split; [exact A'|]. exact (toll_server_hears _ _ _ _ _ _ _ Ef Du).
Qed.
Lemma c_leaves a b P Q : of_client jobs a b P Q -> through Client jobs a = true -> exists x, farewell Client 0 a = put Client x /\
  say_frames (length (octets_of (farewell Client 0 a))) Client (judge Client) (octets_of (farewell Client 0 a)) a = Some a /\ of_client jobs a b (P ++ [x]) Q /\ toll_c jobs a b (P ++ [x]) Q = S (toll_c jobs a b P Q).
Proof. intros A _. destruct (client_leaves _ _ _ _ _ A) as (E & S & A'). exists (Bye 0 0). repeat (split; [assumption|]). apply toll_bye. Qed.
Lemma s_leaves a b P Q : of_server jobs a b P Q -> through Server [] a = true -> exists x, farewell Server 0 a = put Server x /\
  say_frames (length (octets_of (farewell Server 0 a))) Server (judge Server) (octets_of (farewell Server 0 a)) a = Some a /\ of_server jobs a b (P ++ [x]) Q /\ toll_s jobs a b (P ++ [x]) Q = S (toll_s jobs a b P Q).
Proof. discriminate. Qed.
Definition c_placed b P Q u m := placed_side Client jobs (of_client jobs) b P Q u m.
Definition s_placed b P Q u m := placed_side Server [] (of_server jobs) b P Q u m.

Record joined t c s P Q u d : Prop := {
  jo_c : c_placed (k_watch (m_link s)) P Q d c;
  jo_s : s_placed (k_watch (m_link c)) Q P u s;
  jo_up : came (by_side Server t) ++ u = k_said (m_link c);
  jo_down : came (by_side Client t) ++ d = k_said (m_link s);
  jo_read_s : exists z, wrote (by_side Client t) = came (by_side Server t) ++ z;
  jo_read_c : exists z, wrote (by_side Server t) = came (by_side Client t) ++ z;
  jo_done : m_phase c = Done -> In End (by_side Client t) \/ through Client jobs (k_watch (m_link c)) = true;
  jo_done_s : m_phase s = Done -> In End (by_side Server t) }.
Lemma side_snoc who t x a : by_side who (t ++ [(x,a)]) = by_side who t ++ if same_end who x then [a] else [].
Proof. unfold by_side. rewrite flat_map_app. cbn. now rewrite app_nil_r. Qed.
Lemma came_app a b : came (a ++ b) = came a ++ came b. Proof. apply flat_map_app. Qed.
Lemma wrote_app a b : wrote (a ++ b) = wrote a ++ wrote b. Proof. apply flat_map_app. Qed.
Lemma does_runs gone v m0 t m a m' : runs m0 t m -> does gone v m a m' -> runs m0 (t ++ [a]) m'.
Proof. intros R X. inversion X; subst; econstructor; eauto. Qed.
Lemma closed_runs cuts c0 s0 t c s : closed cuts c0 s0 t c s -> runs c0 (by_side Client t) c /\ runs s0 (by_side Server t) s.
Proof.
  induction 1 as [|t c s a c' _ [A B] X|t c s a s' _ [A B] X]; [split; constructor|..]; rewrite !side_snoc; cbn [same_end]; rewrite app_nil_r; split; auto; eapply does_runs; eauto.
Qed.

(** What goes down with every step: what is to be said and heard, then
    what is to be written and shown, then what is to be read. *)
Definition level c s P Q := toll jobs (k_watch (m_link c)) (k_watch (m_link s)) P Q + (if k_magic (m_link c) then 1 else 0) + (if k_magic (m_link s) then 1 else 0) + (if live c then 2 else 0) + (if live s then 2 else 0).
Definition lower (a b : nat * nat * nat) := let '(x,y,z) := a in let '(x',y',z') := b in x < x' \/ x = x' /\ (y < y' \/ y = y' /\ z < z').
Definition cost c s P Q (u d : bytes) := (level c s P Q, offer c + offer s, length u + length d).
Lemma lower_wf : well_founded lower.
Proof.
  intros [[x y] z]. revert y z. induction x as [x IHx] using lt_wf_ind. intros y. induction y as [y IHy] using lt_wf_ind. intros z. induction z as [z IHz] using lt_wf_ind.
  constructor. intros [[x' y'] z'] L. cbn in L. destruct L as [L|[-> [L|[-> L]]]]; auto.
Qed.
Lemma not_read m0 t m x d z : opened m0 -> runs m0 t m -> x ++ d = k_said (m_link m) -> wrote t = x ++ z -> skipn (length x) (wrote t) = z /\ d = z ++ k_left (m_link m).
Proof.
  intros O R A B. pose proof (he_out _ _ (runs_held _ _ _ O R)) as H. split; [rewrite B, skipn_app, skipn_all, Nat.sub_diag; reflexivity|]. rewrite B, <- A, <- app_assoc in H. now apply app_inv_head in H.
Qed.
Lemma awaited_more who k u P P1 : awaited who k u P -> awaited who k (u ++ octets (other who) P1) (P ++ P1).
Proof. unfold awaited. intros A. now rewrite octets_app, app_assoc, A, app_assoc. Qed.
Variables c0 s0 : mux.
Hypothesis Oc : mux_client jobs = Some c0.
Hypothesis Os : mux_server = Some s0.
Lemma open_c : opened c0. Proof. right. eauto. Qed.
Lemma open_s : opened s0. Proof. now left. Qed.
Lemma client_step cuts t c s P Q u d a c' : closed cuts c0 s0 t c s -> joined t c s P Q u d -> does (cuts = true) (unread Client t) c a c' ->
  exists P' Q' u' d', joined (t ++ [(Client,a)]) c' s P' Q' u' d' /\ lower (cost c' s P' Q' u' d') (cost c s P Q u d).
Proof.
  intros C [Jc Js Ju Jd [zs Rs] [zc Rc] Dc Ds] X. destruct (closed_runs _ _ _ _ _ _ C) as [Hc Hs].
  destruct (not_read _ _ _ _ _ _ open_s Hs Jd Rc) as (U & V). assert (U' : unread Client t = zc) by exact U. rewrite U' in X.
  destruct (side_steps Client jobs _ _ c_fits c_well c_says c_hears c_leaves _ _ _ _ _ _ _ _ _ _ Jc V X) as (P1 & Q' & d' & [Sp Sa Sr Sd Sw]).
  exists (P ++ P1),Q',(u ++ octets Client P1),d'. pose proof Js as [Js1 Js2 Js3 Js4 Js5]. split.
  - constructor.
    + exact Sp.
    + constructor; auto; [exact (ps_still _ _ _ _ _ _ _ _ Sp)|exact (awaited_more Server _ _ _ _ Js3)].
    + rewrite side_snoc. cbn [same_end]. rewrite app_nil_r, app_assoc, Ju. now rewrite Sa.
    + rewrite side_snoc. cbn [same_end]. rewrite came_app, <- app_assoc, <- Sr. exact Jd.
    + rewrite !side_snoc, wrote_app, app_nil_r. cbn [same_end]. rewrite Rs, <- app_assoc. eauto.
    + rewrite !side_snoc, came_app, app_nil_r. cbn [same_end]. rewrite Rc. inversion X as [w n N N0 Ln|y r N Ny Er|N G|rs N]; subst; cbn [came flat_map]; rewrite ?app_nil_r; eauto. exists r. rewrite <- app_assoc. f_equal. congruence.
    + rewrite side_snoc. cbn [same_end]. intros Y. destruct (Sd Y) as [[Y1 Y2]|[->|Y1]]; [|left; apply in_or_app; right; now left|now right]. rewrite Y2. destruct (Dc Y1) as [Y3|Y3]; [left; apply in_or_app; now left|now right].
    + rewrite side_snoc. cbn [same_end]. rewrite app_nil_r. exact Ds.
  - unfold cost, lower, level. unfold height, ahead, toll_c in Sw. destruct Sw as [Sw|(-> & -> & Sw & Of)]; [left; lia|]. rewrite app_nil_r in *. right. split; [lia|]. cbn [octets flat_map]. rewrite app_nil_r. destruct Of as [[Of ->]|[Of Lt]]; lia.
Qed.
Lemma server_step cuts t c s P Q u d a s' : closed cuts c0 s0 t c s -> joined t c s P Q u d -> does (cuts = true \/ mux_next c = H2Finished /\ unread Server t = []) (unread Server t) s a s' ->
  exists P' Q' u' d', joined (t ++ [(Server,a)]) c s' P' Q' u' d' /\ lower (cost c s' P' Q' u' d') (cost c s P Q u d).
Proof.
  intros C [Jc Js Ju Jd [zs Rs] [zc Rc] Dc Ds] X. destruct (closed_runs _ _ _ _ _ _ C) as [Hc Hs].
  destruct (not_read _ _ _ _ _ _ open_c Hc Ju Rs) as (U & V). assert (U' : unread Server t = zs) by exact U. rewrite U' in X.
  destruct (side_steps Server [] _ _ s_fits s_well s_says s_hears s_leaves _ _ _ _ _ _ _ _ _ _ Js V X) as (Q1 & P' & u' & [Sp Sa Sr Sd Sw]).
  exists P',(Q ++ Q1),u',(d ++ octets Server Q1). pose proof Jc as [Js1 Js2 Js3 Js4 Js5]. split.
  - constructor.
    + constructor; auto; [exact (ps_still _ _ _ _ _ _ _ _ Sp)|exact (awaited_more Client _ _ _ _ Js3)].
    + exact Sp.
    + rewrite side_snoc. cbn [same_end]. rewrite came_app, <- app_assoc, <- Sr. exact Ju.
    + rewrite side_snoc. cbn [same_end]. rewrite app_nil_r, app_assoc, Jd. now rewrite Sa.
    + rewrite !side_snoc, came_app, app_nil_r. cbn [same_end]. rewrite Rs. inversion X as [w n N N0 Ln|y r N Ny Er|N G|rs N]; subst; cbn [came flat_map]; rewrite ?app_nil_r; eauto. exists r. rewrite <- app_assoc. f_equal. congruence.
    + rewrite !side_snoc, wrote_app, app_nil_r. cbn [same_end]. rewrite Rc, <- app_assoc. eauto.
    + rewrite side_snoc. cbn [same_end]. rewrite app_nil_r. exact Dc.
    + rewrite side_snoc. cbn [same_end]. intros Y. destruct (Sd Y) as [[Y1 Y2]|[->|Y1]]; [|apply in_or_app; right; now left|discriminate Y1]. apply in_or_app. left. auto.
  - unfold cost, lower, level. unfold height, ahead, toll_s in Sw. destruct Sw as [Sw|(-> & -> & Sw & Of)]; [left; lia|]. rewrite app_nil_r in *. right. split; [lia|]. cbn [octets flat_map]. rewrite app_nil_r. destruct Of as [[Of ->]|[Of Lt]]; lia.
Qed.
Lemma opens_joined : exists P Q u d, joined [] c0 s0 P Q u d.
Proof.
  destruct (start_duo jobs J) as (kc & ks & Sc & Ss & Du & A1 & A2 & A3 & A4 & A5 & A6). pose proof Oc as X. unfold mux_client in X. destruct (_ && _); [|discriminate]. unfold mux_open in X. cbn iota in X. rewrite Sc in X. injection X as X.
  pose proof Os as Y. unfold mux_server, mux_open in Y. rewrite Ss in Y. injection Y as Y. exists [Hello],[Hello],(k_said kc),(k_said ks).
  destruct (say_fields _ _ _ _ _ Sc) as (_ & Zc & _). destruct (say_fields _ _ _ _ _ Ss) as (_ & Zs & _).
  rewrite <- X, <- Y. constructor; cbn [m_link m_phase]; try reflexivity; try discriminate; try (exists []; reflexivity).
  - constructor; cbn [m_link m_phase m_show]; [split; reflexivity|exact Du| |discriminate|reflexivity]. unfold awaited, early. rewrite A1, A3, Zs. reflexivity.
  - constructor; cbn [m_link m_phase m_show]; [split; reflexivity|exact Du| |discriminate|reflexivity]. unfold awaited, early. rewrite A2, A4, Zc. reflexivity.
Qed.
Theorem closed_joined cuts t c s : closed cuts c0 s0 t c s -> exists P Q u d, joined t c s P Q u d.
Proof.
  induction 1 as [|t c s a c' C (P & Q & u & d & H) X|t c s a s' C (P & Q & u & d & H) X]; [exact opens_joined|..].
  - destruct (client_step _ _ _ _ _ _ _ _ _ _ C H X) as (P' & Q' & u' & d' & H' & _). eauto.
  - destruct (server_step _ _ _ _ _ _ _ _ _ _ C H X) as (P' & Q' & u' & d' & H' & _). eauto.
Qed.
End Both.
