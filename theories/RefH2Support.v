(** The input on which the client and the origin server of this repository
    are shown to serve each other over HTTP/2 ([support_duty], REF-F21).

    [served_jobs] is a test on the jobs alone, made before anything is
    sent: the client takes them, and there is at least one. It takes a GET
    with a POST of any content up to 1000 octets on one connection, and
    much more. The plain schedule of [RefH2Ex.play] is one run of the
    closed system, and it reaches the end that [closed_done] describes;
    [RefH2Closed.closed_ends] and [closed_done] say the same of every other
    schedule and every other cut of the octets. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Conform RefH2Notes RefH2Way RefH2Duo RefH2Rest RefH2Pair RefH2Origin RefH2Closed RefH2Ex.
From FvHttp Require RefH2 Response.
From Stdlib Require String.
From FvHttp Require H1Ser SenderRules RefAim.
Import ListNotations String.StringSyntax.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).

(** ** Many steps *)
Section Play.
Variables (jobs : list job) (c0 s0 : mux).
Hypothesis Oc : mux_client jobs = Some c0.
Hypothesis Os : mux_server = Some s0.
Definition config := (list (endpoint * act) * mux * mux)%type.
Inductive leads : config -> config -> Prop :=
| L_here x : leads x x
| L_more x y z : onward false x y -> leads y z -> leads x z.
Lemma leads_app x y z : leads x y -> leads y z -> leads x z.
Proof. induction 1; [auto|]. intros. eapply L_more; eauto. Qed.
Definition fine_at (x : config) := let '(t,c,s) := x in closed false c0 s0 t c s /\ ~ In End (by_side Server t).
Lemma leads_closed x y : leads x y -> closed false c0 s0 (fst (fst x)) (snd (fst x)) (snd x) -> closed false c0 s0 (fst (fst y)) (snd (fst y)) (snd y).
Proof.
  induction 1 as [x|[[t c] s] [[t' c'] s'] z O _ IH]; intros C; [exact C|]. apply IH. cbn [fst snd] in *. exact (onward_closed _ _ _ _ _ _ _ _ _ C O).
Qed.
Lemma long_way (F : config -> Prop) : (forall x, closed false c0 s0 (fst (fst x)) (snd (fst x)) (snd x) -> (forall y z, onward false x y -> leads y z -> F z) -> F x) ->
  forall x, closed false c0 s0 (fst (fst x)) (snd (fst x)) (snd x) -> F x.
Proof.
  intros H x C. destruct x as [[t c] s]. pose proof (closed_ends _ _ _ _ Oc Os _ _ _ C) as A. cbn [fst snd] in A, C.
  apply (Acc_ind (R := fun y x => onward false x y) (fun x => closed false c0 s0 (fst (fst x)) (snd (fst x)) (snd x) -> forall z, leads x z -> F z)) with (x := (t,c,s)); [|exact A|exact C|constructor].
  intros x1 _ IH C'.
  assert (K : forall y z, onward false x1 y -> leads y z -> F z) by (intros y z O L; apply (IH y O); [exact (leads_closed _ _ (L_more _ _ _ O (L_here _)) C')|exact L]).
  intros z L. destruct L as [x2|x2 y z O L]; [exact (H _ C' K)|exact (K _ _ O L)].
Qed.

(** ** One program by itself *)
Definition put_side (who : endpoint) (u : list act) := map (pair who) u.
Lemma side_put who x u : by_side who (put_side x u) = if same_end who x then u else [].
Proof. unfold by_side, put_side. induction u as [|a u IH]; cbn [map flat_map fst snd]; [now destruct (same_end who x)|]. rewrite IH. now destruct (same_end who x). Qed.
Lemma side_app who a b : by_side who (a ++ b) = by_side who a ++ by_side who b.
Proof. apply flat_map_app. Qed.
Lemma unread_said who t u : came u = [] -> unread who (t ++ put_side who u) = unread who t.
Proof. intros E. unfold unread. rewrite !side_app, !side_put. replace (same_end who who) with true by (now destruct who). replace (same_end (other who) who) with false by (now destruct who). now rewrite came_app, E, !app_nil_r. Qed.
Lemma unread_wrote who t u : length (came (by_side who t)) <= length (wrote (by_side (other who) t)) -> unread who (t ++ put_side (other who) u) = unread who t ++ wrote u.
Proof.
  intros L. unfold unread. rewrite !side_app, !side_put. replace (same_end (other who) (other who)) with true by (now destruct who). replace (same_end who (other who)) with false by (now destruct who).
  rewrite wrote_app, app_nil_r, skipn_app. replace (length _ - length _) with 0 by lia. reflexivity.
Qed.
Definition quiet_now m := mux_next m = H2Read \/ mux_next m = H2Finished.
Lemma never_broken t c s : closed false c0 s0 t c s -> (forall r, mux_next c <> H2Broken r) /\ (forall r, mux_next s <> H2Broken r).
Proof.
  intros C. pose proof (cl_never _ _ _ _ (closed_holds _ _ _ _ Oc Os _ _ _ C)) as Nv.
  split; intros r N; unfold mux_next in N; destruct (k_left _); try discriminate; [destruct (m_phase c) eqn:Ph|destruct (m_phase s) eqn:Ph]; try discriminate; try (destruct (m_show _); discriminate); now destruct (Nv r0).
Qed.
Lemma speak_client : forall x, closed false c0 s0 (fst (fst x)) (snd (fst x)) (snd x) -> let '(t,c,s) := x in
  exists N u c', (forall n, N <= n -> speak n c = (u,c')) /\ came u = [] /\ quiet_now c' /\ leads (t,c,s) (t ++ put_side Client u,c',s).
Proof.
  apply long_way. intros [[t c] s] C IH. cbn [fst snd] in C. destruct (never_broken _ _ _ C) as [Nb _].
  assert (Go : forall a c', does (false = true) (unread Client t) c a c' -> came [a] = [] -> (forall n, speak (S n) c = let (u,m') := speak n c' in (a :: u,m')) ->
    exists N u c', (forall n, N <= n -> speak n c = (u,c')) /\ came u = [] /\ quiet_now c' /\ leads (t,c,s) (t ++ put_side Client u,c',s)).
  { intros a c' X Ca E. pose proof (O_client false t c s a c' X) as O. destruct (IH _ _ O (L_here _)) as (N & u & c2 & Sp & Cu & Q & L). exists (S N),(a :: u),c2.
    split; [intros [|n] Ln; [lia|]; rewrite E, Sp by lia; reflexivity|]. split; [change (came ([a] ++ u) = []); now rewrite came_app, Ca, Cu|]. split; [exact Q|]. eapply L_more; [exact O|]. now rewrite <- app_assoc in L. }
  destruct (mux_next c) as [w| |rs| |r] eqn:N; [| | | |now destruct (Nb r)].
  - assert (Nw : 0 < length w) by (unfold mux_next in N; destruct (k_left (m_link c)); [destruct (m_phase c); try discriminate; destruct (m_show c); discriminate|]; injection N as <-; cbn; lia).
    apply (Go (Out w) (mux_did c (H2Wrote (length w)))); [|reflexivity|intros n; cbn [speak]; now rewrite N]. rewrite <- (firstn_all w) at 1. apply D_write; [exact N|exact Nw|lia].
  - exists 0,[],c. split; [intros [|n] _; cbn [speak]; now rewrite ?N|]. split; [reflexivity|]. split; [now left|]. cbn. rewrite app_nil_r. constructor.
  - apply (Go (Show rs) (mux_shown c)); [now apply D_show|reflexivity|intros n; cbn [speak]; now rewrite N].
  - exists 0,[],c. split; [intros [|n] _; cbn [speak]; now rewrite ?N|]. split; [reflexivity|]. split; [now right|]. cbn. rewrite app_nil_r. constructor.
Qed.
Lemma speak_server : forall x, closed false c0 s0 (fst (fst x)) (snd (fst x)) (snd x) -> let '(t,c,s) := x in
  exists N u s', (forall n, N <= n -> speak n s = (u,s')) /\ came u = [] /\ ~ In End u /\ quiet_now s' /\ leads (t,c,s) (t ++ put_side Server u,c,s').
Proof.
  apply long_way. intros [[t c] s] C IH. cbn [fst snd] in C. destruct (never_broken _ _ _ C) as [_ Nb].
  assert (Go : forall a s', does (false = true \/ mux_next c = H2Finished /\ unread Server t = []) (unread Server t) s a s' -> came [a] = [] -> a <> End -> (forall n, speak (S n) s = let (u,m') := speak n s' in (a :: u,m')) ->
    exists N u s', (forall n, N <= n -> speak n s = (u,s')) /\ came u = [] /\ ~ In End u /\ quiet_now s' /\ leads (t,c,s) (t ++ put_side Server u,c,s')).
  { intros a s' X Ca Ne E. pose proof (O_server false t c s a s' X) as O. destruct (IH _ _ O (L_here _)) as (N & u & s2 & Sp & Cu & Nu & Q & L). exists (S N),(a :: u),s2.
    split; [intros [|n] Ln; [lia|]; rewrite E, Sp by lia; reflexivity|]. split; [change (came ([a] ++ u) = []); now rewrite came_app, Ca, Cu|]. split; [intros [I|I]; auto|]. split; [exact Q|]. eapply L_more; [exact O|]. now rewrite <- app_assoc in L. }
  destruct (mux_next s) as [w| |rs| |r] eqn:N; [| | | |now destruct (Nb r)].
  - assert (Nw : 0 < length w) by (unfold mux_next in N; destruct (k_left (m_link s)); [destruct (m_phase s); try discriminate; destruct (m_show s); discriminate|]; injection N as <-; cbn; lia).
    apply (Go (Out w) (mux_did s (H2Wrote (length w)))); [|reflexivity|discriminate|intros n; cbn [speak]; now rewrite N]. rewrite <- (firstn_all w) at 1. apply D_write; [exact N|exact Nw|lia].
  - exists 0,[],s. split; [intros [|n] _; cbn [speak]; now rewrite ?N|]. split; [reflexivity|]. split; [intros []|]. split; [now left|]. cbn. rewrite app_nil_r. constructor.
  - apply (Go (Show rs) (mux_shown s)); [now apply D_show|reflexivity|discriminate|intros n; cbn [speak]; now rewrite N].
  - exists 0,[],s. split; [intros [|n] _; cbn [speak]; now rewrite ?N|]. split; [reflexivity|]. split; [intros []|]. split; [now right|]. cbn. rewrite app_nil_r. constructor.
Qed.

(** ** Turns *)
Lemma less_read t c s : closed false c0 s0 t c s -> (exists z, wrote (by_side Client t) = came (by_side Server t) ++ z) /\ (exists z, wrote (by_side Server t) = came (by_side Client t) ++ z).
Proof. intros C. destruct (closed_joined jobs (jobs_are_fine _ _ Oc) c0 s0 Oc Os _ _ _ _ C) as (P & Q & u & d & [_ _ _ _ A B _ _]). auto. Qed.
Lemma read_all who t y : (exists z, wrote (by_side (other who) t) = came (by_side who t) ++ z) -> y = unread who t -> unread who (t ++ put_side who [Inn y]) = [].
Proof.
  intros (z & Z0) ->. assert (E : unread who t = z) by (unfold unread; rewrite Z0, skipn_app, skipn_all, Nat.sub_diag; reflexivity). rewrite E.
  unfold unread. rewrite !side_app, !side_put. replace (same_end who who) with true by (now destruct who). replace (same_end (other who) who) with false by (now destruct who).
  rewrite came_app, app_nil_r. cbn [came flat_map]. rewrite app_nil_r, Z0. apply skipn_all.
Qed.
Lemma turn_client t c s y : closed false c0 s0 t c s -> y = unread Client t -> exists N u c', (forall n, N <= n -> turn n y c = (u,c')) /\ quiet_now c' /\ leads (t,c,s) (t ++ put_side Client u,c',s) /\
  (mux_next c' = H2Read -> unread Client (t ++ put_side Client u) = []).
Proof.
  intros C Y. destruct (speak_client (t,c,s) C) as (N & u & c1 & S & Cu & Q & L). pose proof (leads_closed _ _ L C) as C1. cbn [fst snd] in C1.
  assert (U1 : unread Client (t ++ put_side Client u) = y) by (rewrite unread_said by exact Cu; now symmetry). destruct y as [|b y0] eqn:Ey.
  - exists N,u,c1. split; [intros n Ln; unfold turn; now rewrite S|]. auto.
  - rewrite <- Ey in *. destruct Q as [Q|Q].
    + assert (X : does (false = true) (unread Client (t ++ put_side Client u)) c1 (Inn y) (mux_did c1 (H2Came y))) by (apply (D_read _ _ _ y []); [exact Q|now rewrite Ey|now rewrite app_nil_r]).
      pose proof (O_client false _ _ s _ _ X) as O. pose proof (onward_closed _ _ _ _ _ _ _ _ _ C1 O) as C2. destruct (speak_client (_,_,s) C2) as (N2 & v & c2 & S2 & Cv & Q2 & L2).
      exists (max N N2),(u ++ Inn y :: v),c2. assert (T : t ++ put_side Client (u ++ Inn y :: v) = ((t ++ put_side Client u) ++ [(Client,Inn y)]) ++ put_side Client v) by (unfold put_side; rewrite map_app; cbn [map]; now rewrite <- !app_assoc).
      split; [intros n Ln; unfold turn; rewrite S, Q, S2 by lia; now rewrite Ey|]. split; [exact Q2|]. rewrite T. split; [eapply leads_app; [exact L|eapply L_more; [exact O|exact L2]]|].
      intros _. rewrite unread_said by exact Cv. apply (read_all Client); [exact (proj2 (less_read _ _ _ C1))|now symmetry].
    + exists N,u,c1. split; [intros n Ln; unfold turn; rewrite S, Q by exact Ln; now rewrite Ey|]. split; [now right|]. split; [exact L|]. congruence.
Qed.
Lemma turn_server t c s y : closed false c0 s0 t c s -> y = unread Server t -> exists N u s', (forall n, N <= n -> turn n y s = (u,s')) /\ quiet_now s' /\ ~ In End u /\ leads (t,c,s) (t ++ put_side Server u,c,s') /\
  (mux_next s' = H2Read -> unread Server (t ++ put_side Server u) = []).
Proof.
  intros C Y. destruct (speak_server (t,c,s) C) as (N & u & s1 & S & Cu & Nu & Q & L). pose proof (leads_closed _ _ L C) as C1. cbn [fst snd] in C1.
  assert (U1 : unread Server (t ++ put_side Server u) = y) by (rewrite unread_said by exact Cu; now symmetry). destruct y as [|b y0] eqn:Ey.
  - exists N,u,s1. split; [intros n Ln; unfold turn; now rewrite S|]. auto.
  - rewrite <- Ey in *. destruct Q as [Q|Q].
    + assert (X : does (false = true \/ mux_next c = H2Finished /\ unread Server (t ++ put_side Server u) = []) (unread Server (t ++ put_side Server u)) s1 (Inn y) (mux_did s1 (H2Came y))) by (apply (D_read _ _ _ y []); [exact Q|now rewrite Ey|now rewrite app_nil_r]).
      pose proof (O_server false _ c _ _ _ X) as O. pose proof (onward_closed _ _ _ _ _ _ _ _ _ C1 O) as C2. destruct (speak_server (_,_,_) C2) as (N2 & v & s2 & S2 & Cv & Nv & Q2 & L2).
      exists (max N N2),(u ++ Inn y :: v),s2. assert (T : t ++ put_side Server (u ++ Inn y :: v) = ((t ++ put_side Server u) ++ [(Server,Inn y)]) ++ put_side Server v) by (unfold put_side; rewrite map_app; cbn [map]; now rewrite <- !app_assoc).
      split; [intros n Ln; unfold turn; rewrite S, Q, S2 by lia; now rewrite Ey|]. split; [exact Q2|]. split; [intros I; apply in_app_or in I as [I|[I|I]]; [auto|discriminate I|auto]|]. rewrite T. split; [eapply leads_app; [exact L|eapply L_more; [exact O|exact L2]]|].
      intros _. rewrite unread_said by exact Cv. apply (read_all Server); [exact (proj1 (less_read _ _ _ C1))|now symmetry].
    + exists N,u,s1. split; [intros n Ln; unfold turn; rewrite S, Q by exact Ln; now rewrite Ey|]. split; [now right|]. split; [exact Nu|]. split; [exact L|]. congruence.
Qed.

(** ** The plain schedule is one run of the closed system, and it ends *)
Theorem play_ends : forall x, closed false c0 s0 (fst (fst x)) (snd (fst x)) (snd x) -> let '(t,c,s) := x in unread Server t = [] -> ~ In End (by_side Server t) ->
  exists R N, forall n, N <= n -> let '(tc,c',(ts,s')) := play R n (unread Client t) (by_side Client t) (by_side Server t) c s in
    mux_next c' = H2Finished /\ exists t', closed false c0 s0 t' c' s' /\ by_side Client t' = tc /\ by_side Server t' = ts /\ mux_next s' = H2Read /\ came ts = wrote tc.
Proof.
  apply long_way. intros [[t c] s] C IH Us Ne. cbn [fst snd] in C.
  destruct (turn_client t c s _ C eq_refl) as (N1 & u & c1 & T1 & Q1 & L1 & U1). pose proof (leads_closed _ _ L1 C) as C1. cbn [fst snd] in C1.
  assert (Uw : unread Server (t ++ put_side Client u) = wrote u). { change Client with (other Server). rewrite unread_wrote; [now rewrite Us|]. destruct (less_read _ _ _ C) as [(z & Z0) _]. cbn [other]. rewrite Z0, length_app. lia. }
  destruct (turn_server _ _ _ _ C1 (eq_sym Uw)) as (N2 & v & s1 & T2 & Q2 & Nv & L2 & U2). pose proof (leads_closed _ _ L2 C1) as C2. cbn [fst snd] in C2.
  set (t2 := (t ++ put_side Client u) ++ put_side Server v) in *.
  assert (Sc : by_side Client t2 = by_side Client t ++ u) by (unfold t2; rewrite !side_app, !side_put; cbn [same_end]; now rewrite app_nil_r).
  assert (Ss : by_side Server t2 = by_side Server t ++ v) by (unfold t2; rewrite !side_app, !side_put; cbn [same_end]; now rewrite app_nil_r).
  assert (Ne2 : ~ In End (by_side Server t2)) by (rewrite Ss; intros I; apply in_app_or in I as [I|I]; auto).
  assert (Rs : mux_next s1 = H2Read).
  { destruct Q2 as [Q2|Q2]; [exact Q2|]. exfalso. apply Ne2. destruct (closed_joined jobs (jobs_are_fine _ _ Oc) c0 s0 Oc Os _ _ _ _ C2) as (P & Q & u' & d & [_ Js _ _ _ _ _ Ds]). apply Ds.
    unfold mux_next in Q2. destruct (k_left _); [|discriminate]. destruct (m_phase s1) eqn:Ph; [discriminate|reflexivity|]. now destruct (ps_never _ _ _ _ _ _ _ _ Js r). }
  specialize (U2 Rs). assert (Al : came (by_side Server t2) = wrote (by_side Client t2)).
  { destruct (less_read _ _ _ C2) as [(z & Z0) _]. unfold unread in U2. cbn [other] in U2. rewrite Z0, skipn_app, skipn_all, Nat.sub_diag in U2. cbn in U2. rewrite Z0, U2. now rewrite app_nil_r. }
  destruct Q1 as [Q1|Q1].
  - specialize (U1 Q1). assert (Uc : unread Client t2 = wrote v).
    { unfold t2. change Server with (other Client). rewrite unread_wrote; [now rewrite U1|]. destruct (less_read _ _ _ C1) as [_ (z & Z0)]. cbn [other]. rewrite Z0, length_app. lia. }
    assert (Go : exists y, onward false (t,c,s) y /\ leads y (t2,c1,s1)).
    { pose proof (leads_app _ _ _ L1 L2) as L. remember (t2,c1,s1) as e eqn:Ee. remember (t,c,s) as b eqn:Eb. destruct L as [x|x y z O L']; [|eauto]. exfalso. rewrite Eb in Ee. assert (E : t2 = t) by congruence. assert (E1 : c = c1 /\ s = s1) by (split; congruence). destruct E1 as [<- <-].
      destruct (closed_done _ _ _ Oc Os _ _ _ C) as [[y O]|(F & _)]; [|congruence].
      rewrite E in Uc, U2. assert (Ev : v = [] /\ u = []). { unfold t2 in E. rewrite <- app_assoc in E. rewrite <- (app_nil_r t) in E at 2. apply app_inv_head in E. unfold put_side in E. destruct u; [|discriminate E]. destruct v; [auto|discriminate E]. }
      destruct Ev as [-> ->]. clearbody t2. cbn [wrote flat_map] in Uc. inversion O as [? ? ? a c' X|? ? ? a s' X]; subst; inversion X as [w n N|y0 r N Ny Er|N G|rs N]; subst; try congruence.
      - rewrite Uc in Er. destruct y0; [now destruct Ny|discriminate Er].
      - rewrite Us in Er. destruct y0; [now destruct Ny|discriminate Er].
      - destruct G as [G|[G _]]; congruence. }
    destruct Go as (y & O & L). destruct (IH _ _ O L U2 Ne2) as (R & N & H). exists (S R),(max N (max N1 N2)). intros n Ln. cbn [play]. rewrite T1, T2 by lia. rewrite <- Uc, <- Sc, <- Ss. apply H. lia.
  - exists 1,(max N1 N2). intros n Ln. cbn [play]. rewrite T1, T2 by lia. split; [exact Q1|]. exists t2. rewrite <- Sc, <- Ss. auto.
Qed.
End Play.

(** ** REF-F21 *)
Definition served_jobs (jobs : list job) : bool := match mux_client jobs with Some _ => true | None => false end && negb (match jobs with [] => true | _ => false end).
Lemma served_open jobs : served_jobs jobs = true -> jobs <> [] /\ exists c0 s0, mux_client jobs = Some c0 /\ mux_server = Some s0.
Proof.
  unfold served_jobs. intros H. apply andb_true_iff in H as [H N]. split; [now destruct jobs|]. destruct (mux_client jobs) as [c0|]; [|discriminate].
  destruct (opening Server) as (k & S & _). unfold mux_server, mux_open. rewrite S. cbn. eauto.
Qed.
(** What is served does not depend on the content beyond its length: the
    client takes every job that [job_ok] passes. *)
Lemma served_if jobs : jobs <> [] -> forallb job_ok jobs = true -> (Z.of_nat (length jobs) < 1073741824)%Z -> served_jobs jobs = true.
Proof.
  intros N J L. unfold served_jobs, mux_client. rewrite J, (proj2 (Z.ltb_lt _ _) L). cbn [andb]. unfold mux_open. destruct (opening Client) as (k & S & _). cbn iota in S. rewrite S. cbn. now destruct jobs.
Qed.
Lemma post_line v : RefH2Message.line_ok (s_content_length,v) = true -> brief (s_content_length,v) = true ->
  let fs := [(HFUri.B ":method",HFUri.B "POST");(HFUri.B ":scheme",http_s);(HFUri.B ":authority",HFUri.B "a");(HFUri.B ":path",HFUri.B "/");(s_content_length,v)] in
  RefAim.aimed (HFUri.B "POST") http_s (HFUri.B "a") (HFUri.B "/") fs = true /\ section_ok (Request (HFUri.B "POST")) fs = true /\ forallb brief fs = true.
Proof.
  intros L Br fs. split; [vm_compute; reflexivity|]. split.
  - unfold section_ok, fs. cbn [forallb]. rewrite L. vm_compute. reflexivity.
  - unfold fs. cbn [forallb]. rewrite Br. vm_compute. reflexivity.
Qed.
Theorem post_served b : brief (s_content_length,H1Ser.dec (length b)) = true -> job_ok (HFUri.B "POST",HFUri.B "a",HFUri.B "/",b) = true.
Proof.
  intros Br. destruct (dec_plain (length b)) as (D & _). assert (L : RefH2Message.line_ok (s_content_length,H1Ser.dec (length b)) = true) by (apply digits_line; [reflexivity..|exact D]).
  destruct (post_line _ L Br) as (A & S & F). assert (E : ask_fields (HFUri.B "POST",HFUri.B "a",HFUri.B "/",b) = [(HFUri.B ":method",HFUri.B "POST");(HFUri.B ":scheme",http_s);(HFUri.B ":authority",HFUri.B "a");(HFUri.B ":path",HFUri.B "/");(s_content_length,H1Ser.dec (length b))]).
  { unfold ask_fields. replace (SenderRules.anticipates_content (HFUri.B "POST")) with true by (vm_compute; reflexivity). now rewrite orb_true_r. }
  unfold job_ok. cbv zeta. rewrite E, A, S, F. replace (SenderRules.anticipates_content (HFUri.B "POST")) with true by (vm_compute; reflexivity). rewrite orb_true_r. reflexivity.
Qed.
Lemma lengths_brief n : n <= 1000 -> brief (s_content_length,H1Ser.dec n) = true.
Proof.
  intros L. assert (A : forallb (fun n => brief (s_content_length,H1Ser.dec n)) (seq 0 1001) = true) by (vm_compute; reflexivity). rewrite forallb_forall in A. apply A. apply in_seq. lia.
Qed.
(** A GET and a POST of any content whose length can be written in the
    126 digits that the encoder takes. *)
Theorem get_post_served b : brief (s_content_length,H1Ser.dec (length b)) = true -> served_jobs [(HFUri.B "GET",HFUri.B "a",HFUri.B "/",[]);(HFUri.B "POST",HFUri.B "a",HFUri.B "/",b)] = true.
Proof. intros Br. apply served_if; [discriminate| |reflexivity]. cbn [forallb]. rewrite (post_served _ Br). vm_compute. reflexivity. Qed.

Theorem support : support_duty.
Proof.
  exists served_jobs. split; [intros b L; apply get_post_served, lengths_brief, L|]. intros jobs F. destruct (served_open _ F) as (Nj & c0 & s0 & Oc & Os).
  assert (C : closed false c0 s0 [] c0 s0) by constructor. destruct (play_ends _ _ _ Oc Os ([],c0,s0) C eq_refl (fun X => X)) as (R & N & H). specialize (H N (le_n _)). exists c0,s0,R,N. split; [exact Oc|]. split; [exact Os|].
  change (unread Client []) with (@nil Byte.byte) in H. change (by_side Client []) with (@nil act) in H. change (by_side Server []) with (@nil act) in H.
  destruct (play R N [] [] [] c0 s0) as [[tc c] [ts s]]. destruct H as (Fc & t' & C' & Sc & Ss & Rs & _). split; [exact Fc|]. pose proof (closed_holds _ _ _ _ Oc Os _ _ _ C') as Hh.
  split; [intros r; exact (cl_never _ _ _ _ Hh r)|]. pose proof (client_through _ _ _ Oc Os _ _ _ C' Fc Nj) as S. rewrite Sc in S.
  exists (map (fun ij => (fst ij,right_answer (snd ij))) (asks jobs)). split.
  - assert (I : In (map (fun ij => (fst ij,right_answer (snd ij))) (asks jobs)) (shows tc)) by (rewrite S; now left). unfold shows in I. apply in_flat_map in I as (a & Ia & I). destruct a; try destruct I as [->|[]]; [destruct I..|exact Ia].
  - clear. induction (asks jobs) as [|x l IH]; constructor; [reflexivity|exact IH].
Qed.
