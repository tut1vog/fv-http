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

(** ** The end of one direction (HS-O44a; RFC 9293 §3.6, RFC 9112 §9.8)

    [EFin] at one end is the other end's orderly close of its sending:
    the peer sends nothing more, and all it sent has arrived.  Sending and
    reading end apart (a half-close): a client that has ended its sending
    may still read ([send_ended_reads]), and so may a server that has shut
    its write side ([HFServerConn.WShut]).  Neither state is the end of
    the connection both ways ([MClosed], [WGone]), though each may be.

    - the client has ended its sending when it has closed, or when it
      sends no more requests and has nothing left to write
      ([send_ended_stays]: then nothing more is written);
    - the server has, when its write side is shut ([write_ended_stays]).

    [ELost] has no such condition: an error, an incomplete close, or a
    recipient that gave up waiting (§9.5) says nothing of what the peer
    sent.  Nor have the ends' own closes and timeouts, which are their
    own steps or events ([K_close], [W_shut], [k_late]).  So a server may
    still close an idle connection while a request is on its way (§9.5). *)
Definition SendEnded (k : cconn) : Prop := c_mode k = MClosed \/ (c_mode k = MQuiet /\ c_left k = []).
Definition WriteEnded (s : sconn) : Prop := s_write s = WShut \/ s_write s = WGone.
Definition FinFrom (e e' : ending) (ended : Prop) (got sent : bytes) : Prop := e = EOpen -> e' = EFin -> ended /\ got = sent.

Inductive JStep (c : ccfg) (d : scfg) : cconn * sconn -> cconn * sconn -> Prop :=
| J_client k k' s : KStep c k k' -> Begins (c_all k') (s_out s) -> FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> JStep c d (k, s) (k', s)
| J_server k s s' : SStep d s s' -> Begins (s_all s') (c_out k) -> FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> JStep c d (k, s) (k, s').

(** A step that leaves the ending as it was has no condition. *)
Lemma fin_same e P x y : FinFrom e e P x y.
Proof. intros -> E. discriminate E. Qed.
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

(** Before HS-O44a a server could see [EFin] on a fresh connection, while
    the client had sent nothing and could still send.  Now it cannot. *)
Theorem fin_needs_end c d k s s' : JStep c d (k, s) (k, s') -> s_end s = EOpen -> s_end s' = EFin -> SendEnded k /\ s_all s' = c_out k.
Proof. intros H E0 E1. inversion H as [k0 k' s0 S1 B F|k0 s0 s1 S1 B F]; subst; [congruence|exact (F E0 E1)]. Qed.
Corollary fresh_no_fin c d s' : ~ (JStep c d jfresh (cfresh, s') /\ s_end s' = EFin).
Proof. intros [H E]. destruct (fin_needs_end _ _ _ _ _ H eq_refl E) as [[M|[M _]] _]; discriminate M. Qed.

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

(** HF-R4: a header section the server has read before the content is
    that of the client's next request. *)
Theorem conn_head c d k s q : JRun c d jfresh (k, s) -> s_mode s = Bodying q ->
  exists q', nth_error (c_sent k) (length (s_log s)) = Some q' /\ req_method q' = req_method q /\ req_target q' = req_target q /\ req_version q' = req_version q.
Proof.
  intros R M. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _). pose proof (server_log _ _ R2) as Q. rewrite M in Q.
  exact (sequence_head _ _ _ _ _ _ _ _ _ (b ++ c_left k) Q (client_texts _ _ R1) ltac:(rewrite B, <- app_assoc; reflexivity)).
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
Lemma kended c k k' : KRun c k k' -> c_end k <> EOpen -> c_all k' = c_all k /\ c_end k' = c_end k.
Proof.
  induction 1 as [|k1 k2 _ IH H]; intros N; [auto|]. destruct (IH N) as [A1 E1]. rewrite <- E1 in N.
  destruct H as [y E0 _|e E0 _| | | | | | | |]; cbn; try contradiction; try (destruct (interim_up _ _); cbn); split; congruence.
Qed.
Lemma lift_server c d k s s' : SRun d s s' -> Begins (s_all s') (c_out k) -> FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> JRun c d (k, s) (k, s').
Proof.
  induction 1 as [|s1 s2 R IH H]; intros B F; [apply JR_here|].
  assert (F1 : FinFrom (s_end s) (s_end s1) (SendEnded k) (s_all s1) (c_out k)).
  { intros E0 E1. destruct (ended_input d s1 s2 (SR_step _ _ _ _ (SR_here _ _) H) ltac:(rewrite E1; discriminate)) as [A2 E2].
    rewrite <- A2. apply F; [exact E0|congruence]. }
  apply (JR_step _ _ _ _ _ (IH (begins_trans _ _ _ (proj2 (sstep_out _ _ _ H)) B) F1)). apply J_server; [exact H|exact B|].
  intros E1 E2. apply F; [|exact E2]. destruct (s_end s) eqn:Es; [reflexivity| |];
    exfalso; destruct (ended_input d s s1 R ltac:(rewrite Es; discriminate)) as [_ Q]; congruence.
Qed.
Lemma lift_client c d k k' s : KRun c k k' -> Begins (c_all k') (s_out s) -> FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> JRun c d (k, s) (k', s).
Proof.
  induction 1 as [|k1 k2 R IH H]; intros B F; [apply JR_here|].
  assert (F1 : FinFrom (c_end k) (c_end k1) (WriteEnded s) (c_all k1) (s_out s)).
  { intros E0 E1. destruct (kended c k1 k2 (KR_step _ _ _ _ (KR_here _ _) H) ltac:(rewrite E1; discriminate)) as [A2 E2].
    rewrite <- A2. apply F; [exact E0|congruence]. }
  apply (JR_step _ _ _ _ _ (IH (begins_trans _ _ _ (proj2 (kstep_out _ _ _ H)) B) F1)). apply J_client; [exact H|exact B|].
  intros E1 E2. apply F; [|exact E2]. destruct (c_end k) eqn:Es; [reflexivity| |];
    exfalso; destruct (kended c k k1 R ltac:(rewrite Es; discriminate)) as [_ Q]; congruence.
Qed.

(** ** What the end of one direction means (HS-O44a) *)

(** A client that writes nothing more: closed, switched, or quiet with
    nothing left.  Once so, it stays so, and its octets stay as they are. *)
Definition Silent (k : cconn) : Prop := c_mode k = MClosed \/ c_mode k = MSwitched \/ (c_mode k = MQuiet /\ c_left k = []).
Lemma send_ended_silent k : SendEnded k -> Silent k.
Proof. intros [E|E]; unfold Silent; auto. Qed.
Theorem send_ended_stays c k k' : KStep c k k' -> Silent k -> Silent k' /\ c_out k' = c_out k.
Proof.
  intros H S. unfold Silent in *. destruct H as [y E0 _|e E0 _|q u cl M|v u Rd L|q os r x' k0 Rd|q os r x' k0 Rd|q os st x' Rd|n Rd|M|];
    cbn [c_mode c_left c_out] in *; try (split; [exact S|reflexivity]).
  - exfalso. destruct S as [S|[S|[S _]]]; congruence.
  - destruct Rd as [Rd|Rd]; [exfalso; destruct S as [S|[S|[S _]]]; congruence|]. destruct S as [S|[S|[_ S]]]; try congruence.
    rewrite S in L. symmetry in L. apply app_eq_nil in L as [-> ->]. rewrite app_nil_r. auto.
  - destruct (says_close (rsp_fields r)); auto.
  - destruct k0; [unfold after_final; destruct (says_close (req_fields q)); auto|auto|auto].
  - destruct (interim_up (offers_upgrade q) st); cbn [c_mode c_left c_out]; [auto|unfold after_final; destruct (says_close (req_fields q)); auto].
  - exfalso. destruct S as [S|[S|[S _]]]; congruence.
  - auto.
Qed.
(** It ended its sending, not its reading: a quiet client still reads. *)
Lemma send_ended_reads k : c_mode k = MQuiet -> reads k.
Proof. intros E. right. exact E. Qed.

(** A server whose write side is shut writes nothing more, and still
    reads while the client's octets come. *)
Theorem write_ended_stays d s s' : SStep d s s' -> WriteEnded s -> WriteEnded s' /\ s_out s' = s_out s.
Proof.
  intros H W. unfold WriteEnded in *. destruct H as [y E0 G|e E0 Ne|a m z b O|m z O|a ws w k0 cl O|a ws w O| |v u L O|G|G];
    cbn [s_write s_out] in *; try (split; [exact W|reflexivity]).
  1,2,3: exfalso; destruct W as [W|W]; congruence.
  - exfalso. destruct W as [W|W]; destruct O as [O|[O|O]]; congruence.
  - auto.
  - auto.
Qed.
Lemma write_shut_reads d s y : s_write s = WShut -> s_end s = EOpen ->
  SStep d s (mkSconn (s_all s ++ y) (s_in s ++ y) EOpen (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)).
Proof. intros W E. apply W_arrive; [exact E|congruence]. Qed.

(** On a run: when the server has seen the client's orderly close, all
    the client has sent has arrived, and it sends nothing more; and the
    other way round. *)
Theorem conn_fin c d k s : JRun c d jfresh (k, s) ->
  (s_end s = EFin -> s_all s = c_out k /\ Silent k) /\ (c_end k = EFin -> c_all k = s_out s /\ WriteEnded s).
Proof.
  intros R. remember (k, s) as b eqn:E. revert k s E. induction R as [|b1 b2 _ IH H]; intros k s E.
  - unfold jfresh in E. injection E as <- <-. split; intros X; discriminate X.
  - subst b2. inversion H as [k0 k' s0 S1 B F|k0 s0 s' S1 B F]; subst; destruct (IH _ _ eq_refl) as [IH1 IH2].
    + split.
      * intros Es. destruct (IH1 Es) as [A Sk]. destruct (send_ended_stays _ _ _ S1 Sk) as [Sk' O]. rewrite O. auto.
      * intros Ek. destruct (c_end k0) eqn:E0.
        { destruct (F eq_refl Ek) as [W A]. auto. }
        all: destruct (kended _ _ _ (KR_step _ _ _ _ (KR_here _ _) S1) ltac:(rewrite E0; discriminate)) as [A1 E1]; rewrite Ek in E1;
          rewrite A1; apply IH2; congruence.
    + split.
      * intros Es. destruct (s_end s0) eqn:E0.
        { destruct (F eq_refl Es) as [Sk A]. split; [exact A|exact (send_ended_silent _ Sk)]. }
        all: destruct (ended_input _ _ _ (SR_step _ _ _ _ (SR_here _ _) S1) ltac:(rewrite E0; discriminate)) as [A1 E1]; rewrite Es in E1;
          rewrite A1; apply IH1; congruence.
      * intros Ek. destruct (IH2 Ek) as [A W]. destruct (write_ended_stays _ _ _ S1 W) as [W' O]. rewrite O. auto.
Qed.

(** The exchange with nothing behind it, neither octets of later requests
    nor of their responses, is a run: whatever part arrives and however
    each end sees the connection, with what HS-O44 asks of it.  An end
    sees the other's orderly close only when all the other wrote is in,
    and, for the client, only after the server has stopped writing
    ([JStep]); an answer before any request has begun is the server's own
    408, which ends the connection ([HFServerConn.IdleAnswer]). *)
Theorem trip_conn lim lv ro q u es xq got ws w d sn ec xs seen left : Trip lim lv ro q u [] es xq got ws w d sn [] ec xs seen left ->
  (es = EFin -> xq = u) -> (ec = EFin -> xs = w /\ sn = Stop) -> IdleAnswer lv xq got ws sn ->
  (forall q' y, got = Some q' -> sn = Switched y -> SwitchOk q' ws) ->
  exists k s, JRun (mkCcfg ro true lv) (mkScfg false true lim lv (fun _ => True)) jfresh (k, s) /\ c_sent k = [q] /\ c_out k = u /\ s_all s = xq /\ s_end s = es /\
    concat (s_said s) = ws /\ s_out s = w /\ Stands sn s /\ c_all k = xs /\ c_got k = seen /\ c_wait k = fst left /\
    match snd left with CNext x' => c_in k = x' /\ (c_mode k = MClosed <-> Completed left /\ says_close (req_fields q) = true) | CStop => c_mode k = MClosed | CSwitched x' => c_in k = x' /\ c_mode k = MSwitched | CAdrift => False end.
Proof.
  intros [(c0 & U) (b1 & Up) A (b2 & Dn) _ An] Fs Fc IA SW. rewrite app_nil_r in Up, Dn. set (c := mkCcfg ro true lv). set (dd := mkScfg false true lim lv (fun _ => True)).
  set (m0 := if says_close (req_fields q) then MQuiet else MSend).
  assert (Rm0 : m0 = MSend \/ m0 = MQuiet) by (unfold m0; destruct (says_close (req_fields q)); auto).
  assert (R0 : KRun c cfresh (mkCconn [] [] EOpen [q] [q] [] u [] m0)).
  { eapply KR_step; [eapply KR_step; [apply KR_here|exact (K_start c cfresh q u c0 eq_refl eq_refl eq_refl U ltac:(discriminate) ltac:(reflexivity))]|].
    refine (K_write c (mkCconn [] [] EOpen [q] [q] [] [] u m0) u [] Rm0 _). symmetry. apply app_nil_r. }
  (* before the server sees its orderly close, the client has ended its sending *)
  assert (Q : exists m, (m = MSend \/ m = MQuiet) /\ (es = EFin -> m = MQuiet) /\ KRun c cfresh (mkCconn [] [] EOpen [q] [q] [] u [] m)).
  { destruct Rm0 as [Em|Em]; [|exists m0; auto]. destruct es; [exists m0; split; [auto|split; [discriminate|exact R0]]| |exists m0; split; [auto|split; [discriminate|exact R0]]].
    exists MQuiet. split; [auto|split; [auto|]]. exact (KR_step _ _ _ _ R0 (K_quiet c (mkCconn [] [] EOpen [q] [q] [] u [] m0) Em)). }
  destruct Q as (m & Rm & Qe & R1). pose (k1 := mkCconn [] [] EOpen [q] [q] [] u [] m).
  destruct (acts_run _ _ _ _ _ _ _ _ _ A IA SW) as (s0 & R2' & E1 & E2 & E3 & E4 & E5 & E6').
  (* before the client sees the server's orderly close, the server has shut its write side *)
  assert (Sh : exists s, SRun dd sfresh s /\ s_all s = s_all s0 /\ s_end s = s_end s0 /\ s_said s = s_said s0 /\ s_out s = s_out s0 /\ Stands sn s /\ (ec = EFin -> WriteEnded s)).
  { destruct ec; [exists s0; split; [exact R2'|]; do 4 (split; [reflexivity|]); split; [exact E6'|discriminate]| |exists s0; split; [exact R2'|]; do 4 (split; [reflexivity|]); split; [exact E6'|discriminate]].
    destruct (Fc eq_refl) as [_ ->]. destruct E6' as [Ws|[Ws|Ws]]; [| |exists s0; split; [exact R2'|]; do 4 (split; [reflexivity|]); split; [right; right; exact Ws|intros _; right; exact Ws]].
    all: eexists; split; [exact (SR_step _ _ _ _ R2' (W_shut dd s0 ltac:(congruence)))|]; cbn [s_all s_end s_said s_out s_write Stands];
      do 4 (split; [reflexivity|]); split; [right; left; reflexivity|intros _; left; reflexivity]. }
  destruct Sh as (s & R2 & S1 & S2 & S3 & S4 & E6 & Wf). rewrite <- S1 in E1. rewrite <- S2 in E2. rewrite <- S3 in E5. rewrite <- S4 in E3. clear R2' E6' E4 S1 S2 S3 S4.
  pose (k2 := mkCconn xs xs ec [q] [q] [] u [] m).
  assert (R3 : KRun c k1 k2).
  { assert (R : KRun c k1 (mkCconn xs xs EOpen [q] [q] [] u [] m)) by (eapply KR_step; [apply KR_here|refine (K_arrive c k1 xs eq_refl _); cbn; destruct Rm as [-> | ->]; discriminate]).
    unfold k2. destruct ec; [exact R| |]; (eapply KR_step; [exact R|]); apply (K_end c (mkCconn xs xs EOpen [q] [q] [] u [] m)); reflexivity || discriminate. }
  pose proof (krun_trans _ _ _ _ R1 R3) as R03.
  destruct (answers_run c k2 [q] xs seen left R03 Rm eq_refl eq_refl An) as (k & R4 & F1 & F2 & F3 & F4).
  cbn [k2 c_sent c_got c_all c_out c_end c_mode app] in F1, F3, F4. destruct F4 as ((G1 & G2 & G3) & F4).
  exists k, s. split.
  { apply (jrun_trans _ _ _ (k1, sfresh)); [apply lift_client; [exact R1|exists []; reflexivity|apply fin_same]|].
    apply (jrun_trans _ _ _ (k1, s)); [apply lift_server; [exact R2|exists b1; rewrite E1; exact Up|]|].
    { intros _ Es. rewrite E2 in Es. split; [right; split; [exact (Qe Es)|reflexivity]|]. rewrite E1. exact (Fs Es). }
    apply lift_client; [exact (krun_trans _ _ _ _ R3 R4)|exists b2; rewrite G1, E3; exact Dn|].
    intros _ Ek. rewrite G3 in Ek. cbn [k2 c_end] in Ek. split; [exact (Wf Ek)|]. rewrite G1, E3. exact (proj1 (Fc Ek)). }
  do 10 (split; [assumption|]). destruct left as [os n]. cbn [fst snd] in *. destruct n as [x'| |x'|]; try exact F4.
  destruct F4 as [F4 F5]. split; [exact F4|]. split.
  - intros M. destruct F5 as [F5|(_ & C0 & q0 & I0 & C)]; [rewrite M in F5; destruct Rm; congruence|]. destruct I0 as [<-|[]]. split; [exact C0|exact C].
  - intros [C Cq]. unfold Completed in C. cbn in C. subst os.
    destruct (close_sent_closes c k 0 q (krun_trans _ _ _ _ R03 R4)) as [K|K]; [rewrite F1; reflexivity|exact Cq|unfold c_owner; rewrite F1, C; cbn; lia|exact K|].
    destruct F5 as [F5|(F5 & _)]; [rewrite F5 in K; destruct Rm; congruence|exact F5].
Qed.
