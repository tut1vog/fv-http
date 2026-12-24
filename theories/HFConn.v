(** * HF-III-C, one connection, both ends (HF119; RFC 9112 §9)

    A client ([HFClientConn]) and a server ([HFServerConn]) on one
    connection.  Each takes its own steps; what has arrived at one end is
    a beginning of what the other has written, and either end may see the
    connection end at any time ([ending]).

    - [conn_requests]: the [i]-th thing the server makes of its input is
      about the [i]-th request the client sent; what it takes is that
      request, and the responses it writes in that place are for it;
    - [conn_request_close]: a request with "close" that is taken is the
      last at both ends, and after the response the server closes;
    - [trip_conn]: every exchange of HF-III-A is a run here.

    That the [i]-th response read is also the [i]-th that was written is
    shown for one exchange in HF-III-A ([HFDuplex.trip_source]); for many it
    belongs to HF-III-D. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn.
Import ListNotations.

Definition Begins (x y : bytes) : Prop := exists b, y = x ++ b.

Inductive JStep (c : ccfg) (d : scfg) : cconn * sconn -> cconn * sconn -> Prop :=
| J_client k k' s : KStep c k k' -> Begins (c_all k') (s_out s) -> JStep c d (k, s) (k', s)
| J_server k s s' : SStep d s s' -> Begins (s_all s') (c_out k) -> JStep c d (k, s) (k, s').
Inductive JRun (c : ccfg) (d : scfg) (a : cconn * sconn) : cconn * sconn -> Prop :=
| JR_here : JRun c d a a
| JR_step b b' : JRun c d a b -> JStep c d b b' -> JRun c d a b'.
Lemma jrun_trans c d a b b' : JRun c d a b -> JRun c d b b' -> JRun c d a b'.
Proof. intros H. induction 1 as [|b1 b2 _ IH S1]; [exact H|exact (JR_step _ _ _ _ _ IH S1)]. Qed.

Definition jfresh : cconn * sconn := (cfresh, sfresh).

(** ** What is common to the two ends *)
Lemma begins_more x y z : Begins x y -> Begins x (y ++ z).
Proof. intros (b & ->). exists (b ++ z). symmetry. apply app_assoc. Qed.
Lemma kstep_out c k k' : KStep c k k' -> Begins (c_out k) (c_out k') /\ Begins (c_all k) (c_all k').
Proof.
  intros H. assert (E : forall x : bytes, Begins x x) by (intros x; exists []; symmetry; apply app_nil_r).
  destruct H; cbn [c_out c_all]; try (split; [apply E|apply E]).
  - split; [apply E|exists y; reflexivity].
  - split; [exists v; reflexivity|apply E].
  - destruct (interim_up (offers_upgrade q) st); split; apply E.
Qed.
Lemma sstep_out d s s' : SStep d s s' -> Begins (s_out s) (s_out s') /\ Begins (s_all s) (s_all s').
Proof.
  intros H. assert (E : forall x : bytes, Begins x x) by (intros x; exists []; symmetry; apply app_nil_r).
  destruct H; cbn [s_out s_all]; try (split; [apply E|apply E]).
  - split; [apply E|exists y; reflexivity].
  - split; [exists v; reflexivity|apply E].
Qed.
Lemma begins_trans x y z : Begins x y -> Begins y z -> Begins x z.
Proof. intros (a & ->) (b & ->). exists (a ++ b). symmetry. apply app_assoc. Qed.

Theorem conn_ends c d k s : JRun c d jfresh (k, s) -> KRun c cfresh k /\ SRun d sfresh s /\ Begins (s_all s) (c_out k) /\ Begins (c_all k) (s_out s).
Proof.
  intros R. remember (k, s) as b eqn:E. revert k s E. induction R as [|b1 b2 _ IH H]; intros k s E.
  - unfold jfresh in E. injection E as <- <-. split; [apply KR_here|]. split; [apply SR_here|]. split; exists []; reflexivity.
  - subst b2. inversion H as [k0 k' s0 S1 B|k0 s0 s' S1 B]; subst; destruct (IH _ _ eq_refl) as (R1 & R2 & B1 & B2).
    + split; [exact (KR_step _ _ _ _ R1 S1)|]. split; [exact R2|]. split; [exact (begins_trans _ _ _ B1 (proj1 (kstep_out _ _ _ S1)))|exact B].
    + split; [exact R1|]. split; [exact (SR_step _ _ _ _ R2 S1)|]. split; [exact B|exact (begins_trans _ _ _ B2 (proj1 (sstep_out _ _ _ S1)))].
Qed.

(** ** The requests *)
Theorem conn_requests c d k s i q' : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Took q') ->
  exists q, nth_error (c_sent k) i = Some q /\ req_sim q q' /\
    forall ws, nth_error (s_said s) i = Some ws -> exists w h, Replied (Took q) ws w h.
Proof.
  intros R N. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _).
  destruct (sequence_sent _ _ _ _ _ _ _ _ _ (b ++ c_left k) (server_log _ _ R2) (client_texts _ _ R1) ltac:(rewrite B, <- app_assoc; reflexivity) i q' N) as (q & Nq & X).
  exists q. split; [exact Nq|]. split; [exact X|]. intros ws Nw. destruct (server_reply _ _ _ _ R2 Nw) as (a & w & h & Na & Rp & _). rewrite N in Na. injection Na as <-. destruct Rp as (x & W).
  rewrite <- (offers_sim _ _ X), <- (proj1 X) in W. exists w, h, x. exact W.
Qed.

(** ** A run of the connection is single exchanges, one after another

    The [i]-th thing the server did with its input is one reading of what
    was left there ([HFSeq.ReadAt]: a request, as [ServerSays] of those
    octets alone, or a refusal), and what was left is what follows the
    client's first [i] requests exactly; the entries before it are kept as
    they were read.  The responses are associated in the same way
    (HF-III-D). *)
Theorem conn_split c d k s i a : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some a ->
  exists u y, s_all s = u ++ y /\ Texts (firstn i (c_sent k)) u /\
    Sequence (k_proxy d) (k_lim d) (k_lv d) (s_all s) (firstn i (s_log s)) Reading y /\ ReadAt (k_lim d) (k_lv d) y a.
Proof.
  intros R N. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _).
  exact (sequence_texts _ _ _ _ _ _ _ _ _ (b ++ c_left k) _ _ (server_log _ _ R2) (client_texts _ _ R1) ltac:(rewrite B, <- app_assoc; reflexivity) N).
Qed.

(** ** "close" in a request (§9.6) *)
Theorem conn_request_close c d k s i q' : JRun c d jfresh (k, s) -> nth_error (s_log s) i = Some (Took q') -> says_close (req_fields q') = true ->
  S i = length (c_sent k) /\ c_mode k <> MSend /\ S i = length (s_log s) /\ s_mode s = Halted /\
  (s_done s = length (s_log s) -> Closing (s_write s) \/ s_write s = WSwitched).
Proof.
  intros R N C. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & _). destruct (conn_requests _ _ _ _ _ _ R N) as (q & Nq & X & _).
  assert (Cq : says_close (req_fields q) = true) by (rewrite (says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 X))))); exact C).
  destruct (close_sent_last _ _ _ _ R1 Nq Cq) as [L M]. split; [exact L|]. split; [exact M|].
  assert (NP : ~ ReqPersists (k_proxy d) q') by (intros P; apply persists_close in P; congruence).
  destruct (nth_error_split _ _ N) as (l1 & l2 & E & Li). pose proof (server_log _ _ R2) as Q. rewrite E in Q. destruct (sequence_last _ _ _ _ _ _ _ _ _ Q NP) as [-> Mh].
  split; [rewrite E, length_app; cbn; lia|]. split; [exact Mh|]. intros D. exact (due_closes _ _ _ _ R2 E NP D).
Qed.

(** ** HF-III-A inside *)
Lemma lift_server c d k s s' : SRun d s s' -> Begins (s_all s') (c_out k) -> JRun c d (k, s) (k, s').
Proof.
  induction 1 as [|s1 s2 _ IH H]; intros B; [apply JR_here|]. exact (JR_step _ _ _ _ _ (IH (begins_trans _ _ _ (proj2 (sstep_out _ _ _ H)) B)) (J_server _ _ _ _ _ H B)).
Qed.
Lemma lift_client c d k k' s : KRun c k k' -> Begins (c_all k') (s_out s) -> JRun c d (k, s) (k', s).
Proof.
  induction 1 as [|k1 k2 _ IH H]; intros B; [apply JR_here|]. exact (JR_step _ _ _ _ _ (IH (begins_trans _ _ _ (proj2 (kstep_out _ _ _ H)) B)) (J_client _ _ _ _ _ H B)).
Qed.

(** The exchange with nothing behind it, neither octets of later requests
    nor of their responses, is a run: whatever part arrives and however
    each end sees the connection. *)
Theorem trip_conn lim lv ro q u es xq got ws w d sn ec xs seen left : Trip lim lv ro q u [] es xq got ws w d sn [] ec xs seen left ->
  exists k s, JRun (mkCcfg ro true lv) (mkScfg false true lim lv (fun _ => True)) jfresh (k, s) /\ c_sent k = [q] /\ c_out k = u /\ s_all s = xq /\ s_end s = es /\
    concat (s_said s) = ws /\ s_out s = w /\ Stands sn s /\ c_all k = xs /\ c_got k = seen /\ c_wait k = fst left /\
    match snd left with CNext x' => c_in k = x' /\ (c_mode k = MClosed <-> Completed left /\ says_close (req_fields q) = true) | CStop => c_mode k = MClosed | CSwitched x' => c_in k = x' /\ c_mode k = MSwitched | CAdrift => False end.
Proof.
  intros [(c0 & U) (b1 & Up) A (b2 & Dn) _ An]. rewrite app_nil_r in Up, Dn. set (c := mkCcfg ro true lv). set (dd := mkScfg false true lim lv (fun _ => True)).
  set (m := if says_close (req_fields q) then MQuiet else MSend).
  assert (Rm : m = MSend \/ m = MQuiet) by (unfold m; destruct (says_close (req_fields q)); auto).
  pose (k1 := mkCconn [] [] EOpen [q] [q] [] u [] m).
  assert (R1 : KRun c cfresh k1).
  { eapply KR_step; [eapply KR_step; [apply KR_here|exact (K_start c cfresh q u c0 eq_refl eq_refl eq_refl U ltac:(discriminate) ltac:(reflexivity))]|].
    refine (K_write c (mkCconn [] [] EOpen [q] [q] [] [] u m) u [] Rm _). symmetry. apply app_nil_r. }
  destruct (acts_run _ _ _ _ _ _ _ _ _ A) as (s & R2 & E1 & E2 & E3 & E4 & E5 & E6).
  pose (k2 := mkCconn xs xs ec [q] [q] [] u [] m).
  assert (R3 : KRun c k1 k2).
  { assert (R : KRun c k1 (mkCconn xs xs EOpen [q] [q] [] u [] m)) by (eapply KR_step; [apply KR_here|refine (K_arrive c k1 xs eq_refl _); cbn; destruct Rm as [-> | ->]; discriminate]).
    unfold k2. destruct ec; [exact R| |]; (eapply KR_step; [exact R|]); apply (K_end c (mkCconn xs xs EOpen [q] [q] [] u [] m)); reflexivity || discriminate. }
  pose proof (krun_trans _ _ _ _ R1 R3) as R03.
  destruct (answers_run c k2 [q] xs seen left R03 Rm eq_refl eq_refl An) as (k & R4 & F1 & F2 & F3 & F4).
  cbn [k2 c_sent c_got c_all c_out c_end c_mode app] in F1, F3, F4. destruct F4 as ((G1 & G2 & _) & F4).
  exists k, s. split.
  { apply (jrun_trans _ _ _ (k1, sfresh)); [apply lift_client; [exact R1|exists []; reflexivity]|].
    apply (jrun_trans _ _ _ (k1, s)); [apply lift_server; [exact R2|exists b1; rewrite E1; exact Up]|].
    apply lift_client; [exact (krun_trans _ _ _ _ R3 R4)|]. exists b2. rewrite G1, E3. exact Dn. }
  do 10 (split; [assumption|]). destruct left as [os n]. cbn [fst snd] in *. destruct n as [x'| |x'|]; try exact F4.
  destruct F4 as [F4 F5]. split; [exact F4|]. split.
  - intros M. destruct F5 as [F5|(_ & C0 & q0 & I0 & C)]; [rewrite M in F5; destruct Rm; congruence|]. destruct I0 as [<-|[]]. split; [exact C0|exact C].
  - intros [C Cq]. unfold Completed in C. cbn in C. subst os.
    destruct (close_sent_closes c k 0 q (krun_trans _ _ _ _ R03 R4)) as [K|K]; [rewrite F1; reflexivity|exact Cq|unfold c_owner; rewrite F1, C; cbn; lia|exact K|].
    destruct F5 as [F5|(F5 & _)]; [rewrite F5 in K; destruct Rm; congruence|exact F5].
Qed.
