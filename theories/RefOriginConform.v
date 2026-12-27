(** One statement for a connection of the HTTP/1.1 origin server, at any
    moment: while it reads, in the middle of a write, after a change of
    protocol, and once it has closed.

    There is one run of the program, one session of exchanges
    ([RefTrace.traced]) and one run of HF's server machine with all its
    states ([RefWalk.Walk]).  They have the same input, the same output,
    the same requests and the same responses; every further conclusion
    ([origin_duties]) is about that run of the machine. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerConn HFSeq HFLimits HFExpectConn HFH1Lifetime HFStatus
  RefServer RefRender RefLife RefTimed RefTrace RefOutcome RefConform RefWalk RefOriginRun RefDesk.
From FvHttp Require RefEntries HFPipe HFIngressTransaction HFDuplex.
Import ListNotations.
Local Abbreviation asked := HFIngressTransaction.message.

Definition dutiful q r := exists d, reply_duties d q r /\ RefEntries.entry_duties q r.
Definition answers_with := matched dutiful.

(** What the run of the machine gives ([RefWalk.duties]). *)
Definition origin_duties := duties origin early_decision.
Definition walk_duties s ss : Walk origin early_decision (s :: ss) -> origin_duties s ss := walk_gives origin early_decision s ss no_limits_ok.

(** Where the program is: between two outputs, or in one.  [more]: what
    came after the change of protocol, which is no longer HTTP. [settled]: every
    request begun has its final response, which is so at rest unless a 100 was
    sent for the next. *)
Inductive place (i o : bytes) evs e x p t ps qs (xs : list HFIngressTransaction.exchange) (s : sconn) (settled : Prop) : list (request * response) -> Prop :=
| At_rest : got evs = i -> put evs = o -> s_out s = o -> s_left s = [] -> s_log s = map Took (map asked xs) -> (p = None -> settled) ->
    place i o evs e x p t ps qs xs s settled []
| At_output d w n log last sent rest more : drive_with (timestamp d) e x p = Output w n ->
    ending_with (timestamp d) t e x p ps qs w n -> next_by (timestamp d) e x p log last w n ->
    s_log s = map Took (map asked xs) ++ log ->
    s_out s = put evs ++ firstn (length sent) w -> s_left s = skipn (length sent) w ->
    got evs ++ more = i -> put evs ++ sent = o -> whole e x n w ++ more = sent ++ rest ->
    (more <> [] -> exists z, n = Handoff z) -> place i o evs e x p t ps qs xs s settled last.

Record origin_run (i o : bytes) (over : bool) evs e x p xs ws t ps qs s ss rs last : Prop := {
  or_run : Run clocked evs e x p;
  or_session : traced clocked evs x p xs ws t ps qs;
  or_machine : Walk origin early_decision (s :: ss);
  or_input : s_all s = got evs /\ s_end s = e;
  or_answers : finished_in (s :: ss) = rs ++ last /\ Forall2 answers_with xs rs;
  or_place : place i o evs e x p t ps qs xs s (length (finished_in (s :: ss)) = length (begun_in (s :: ss))) last;
  or_over : over = true -> shut (s_write s) = true;
  (** every final response so far, the one being written too *)
  or_concluded : forall q r, In (q,r) (finished_in (s :: ss)) -> RefEntries.concluded q r;
  or_duties : origin_duties s ss }.
Definition origin_conforms i o over := exists evs e x p xs ws t ps qs s ss rs last,
  origin_run i o over evs e x p xs ws t ps qs s ss rs last.

Lemma replies_dutiful f q cl r u k : clocked f -> reply q cl = (r,u,k) -> k <> CTunnel -> dutiful q (message f r).
Proof. intros (d & ->) A N. exists d. split; [exact (final_duties d _ _ _ _ _ A N)|exact (RefEntries.entries_met d _ _ _ _ _ A N)]. Qed.

Lemma all_concluded xs rs : Forall2 answers_with xs rs -> forall q r, In (q,r) rs -> RefEntries.concluded q r.
Proof. induction 1 as [|a [q0 r0] xs rs (E & _ & (d & _ & D)) _ IH]; intros q r; [intros []|]. intros [[= <- <-]|I]; [cbn [fst snd] in *; subst; now constructor|now apply IH]. Qed.
Lemma last_concluded d e x p log last w n : next_by (timestamp d) e x p log last w n -> forall q r, In (q,r) last -> RefEntries.concluded q r.
Proof.
  destruct 1 as [|q0 z c r0 u E cl A|q0 z c r0 u P E A|q0 P H U|st m P E|h st P E]; intros q r; try (intros []; fail); intros [[= <- <-]|[]].
  - constructor. exact (RefEntries.entries_met d _ _ _ _ _ A ltac:(destruct cl; discriminate)).
  - exact (RefEntries.switch_concludes d _ _ _ _ A).
  - constructor. exact (RefEntries.early_met d _ U).
  - destruct (HFDuplex.says_status _ _ _ _ E) as (j & J & I). injection J as <-. exact (RefEntries.CC_malformed _ _ d st I eq_refl).
Qed.

(** The state between two outputs. *)
Lemma resting evs e x p : Run clocked evs e x p -> exists xs ws t ps qs s ss,
  traced clocked evs x p xs ws t ps qs /\ walking dutiful evs e x p xs /\ tended (s :: ss) /\ s_all s = got evs /\ s_end s = e /\ s_out s = put evs /\ s_left s = [] /\
  s_write s = WOpen /\ s_log s = map Took (map asked xs) /\ Forall2 answers_with xs (finished_in (s :: ss)) /\
  (p = None -> length (finished_in (s :: ss)) = length (begun_in (s :: ss))).
Proof.
  intros R. destruct (run_walking clocked dutiful replies_dutiful _ _ _ _ R) as (xs & ws & t & ps & qs & T & W).
  assert (Z : exists h, walks dutiful (got evs) x e (put evs) h xs /\ (p = None -> h = None)).
  { destruct p as [h|]; [|exists None; split; [exact W|auto]]. exists (Some h). split; [apply (proj2 W); exact (proj1 W)|discriminate]. }
  destruct Z as (h & (g & ss & Td & F) & Hn). exists xs,ws,t,ps,qs. eexists. exists ss. split; [exact T|]. split; [exact W|]. split; [exact Td|]. do 6 (split; [reflexivity|]). split; [exact F|].
  intros N. rewrite (Hn N) in *. refine (between_done _ _ _ _ (proj1 Td) eq_refl _ eq_refl (all_asked xs)). reflexivity.
Qed.
Lemma may_shut s ss xs rs last : tended (s :: ss) -> s_write s <> WGone -> finished_in (s :: ss) = rs ++ last -> Forall2 answers_with xs rs ->
  exists s' ss', tended (s' :: ss') /\ s_all s' = s_all s /\ s_end s' = s_end s /\ s_out s' = s_out s /\ s_left s' = s_left s /\ s_log s' = s_log s /\ shut (s_write s') = true /\
    finished_in (s' :: ss') = rs ++ last /\ begun_in (s' :: ss') = begun_in (s :: ss).
Proof. intros T W E F. destruct (close_now _ _ T W) as [T1 F1]. exists (closed s),(s :: ss). split; [exact T1|]. do 6 (split; [reflexivity|]). split; [now rewrite F1|].
  unfold begun_in. rewrite along_step, begun_same by auto. apply app_nil_r. Qed.

Lemma split_at {A} (w u : list A) sent rest : w ++ u = sent ++ rest -> w = firstn (length sent) w ++ skipn (length sent) w.
Proof. intros _. symmetry. apply firstn_skipn. Qed.

Theorem at_rest over evs e x p : Run clocked evs e x p -> origin_conforms (got evs) (put evs) over.
Proof.
  intros R. destruct (resting _ _ _ _ R) as (xs & ws & t & ps & qs & s & ss & T & _ & Td & A & E & O & L & W & Lg & F & Se).
  destruct over.
  - destruct (may_shut s ss xs _ [] Td ltac:(rewrite W; discriminate) (eq_sym (app_nil_r _)) F) as (s' & ss' & Td' & A' & E' & O' & L' & Lg' & Sh & F' & B').
    exists evs,e,x,p,xs,ws,t,ps,qs,s',ss',(finished_in (s :: ss)),[]. constructor; auto; try congruence.
    + exact (proj1 Td').
    + split; congruence.
    + apply At_rest; try congruence. rewrite F', B', app_nil_r. exact Se.
    + rewrite F', app_nil_r. exact (all_concluded _ _ F).
    + apply walk_duties. exact (proj1 Td').
  - exists evs,e,x,p,xs,ws,t,ps,qs,s,ss,(finished_in (s :: ss)),[]. constructor; auto; try discriminate.
    + exact (proj1 Td).
    + split; [now rewrite app_nil_r|exact F].
    + apply At_rest; try congruence. exact Se.
    + exact (all_concluded _ _ F).
    + apply walk_duties. exact (proj1 Td).
Qed.
Theorem at_output over evs e x p d w n sent rest more : Run clocked evs e x p -> drive_with (timestamp d) e x p = Output w n ->
  whole e x n w ++ more = sent ++ rest -> (more <> [] -> exists z, n = Handoff z) -> origin_conforms (got evs ++ more) (put evs ++ sent) over.
Proof.
  intros R D Wh M. destruct (resting _ _ _ _ R) as (xs & ws & t & ps & qs & _ & _ & T & J & _).
  destruct (next_walking dutiful (timestamp d) _ _ _ _ _ _ _ J D) as (s & ss & log & rs & last & Td & (A & E & O & L & N) & Lg & F & Fr & Nx).
  pose proof (next_action _ _ _ _ _ _ _ _ _ (tr_pending _ _ _ _ _ _ _ _ _ T) D) as En.
  assert (Wr : s_write s = WOpen \/ s_write s = WLast \/ s_write s = WSwitched) by (destruct n; [left; apply N|auto|right; right; apply N]).
  destruct (write_part s ss (firstn (length sent) w) (skipn (length sent) w) Td ltac:(rewrite L; symmetry; apply firstn_skipn) Wr) as [T1 F1].
  assert (P : forall s1 se, s_out s1 = put evs ++ firstn (length sent) w -> s_left s1 = skipn (length sent) w -> s_log s1 = s_log s ->
    place (got evs ++ more) (put evs ++ sent) evs e x p t ps qs xs s1 se last) by (intros s1 se O1 L1 G1; eapply At_output; eauto; congruence).
  assert (Cc : forall q r, In (q,r) (rs ++ last) -> RefEntries.concluded q r)
    by (intros q r I; apply in_app_iff in I as [I|I]; [exact (all_concluded _ _ Fr _ _ I)|exact (last_concluded _ _ _ _ _ _ _ _ Nx _ _ I)]).
  destruct over.
  - destruct (may_shut _ _ xs rs last T1 ltac:(cbn [sofar s_write]; destruct Wr as [->|[->| ->]]; discriminate) (eq_trans F1 F) Fr) as (s' & ss' & Td' & A' & E' & O' & L' & Lg' & Sh & F' & _).
    exists evs,e,x,p,xs,ws,t,ps,qs,s',ss',rs,last. cbn [sofar s_all s_end s_out s_left s_log] in *. constructor; auto; try congruence.
    + exact (proj1 Td').
    + split; congruence.
    + apply P; congruence.
    + rewrite F'. exact Cc.
    + apply walk_duties. exact (proj1 Td').
  - exists evs,e,x,p,xs,ws,t,ps,qs. do 2 eexists. exists rs,last. constructor; [exact R|exact T|exact (proj1 T1)|split; [exact A|exact E]|split; [exact (eq_trans F1 F)|exact Fr]| |discriminate|intros q r I; apply Cc; rewrite <- F, <- F1; exact I|apply walk_duties; exact (proj1 T1)].
    apply P; cbn [sofar s_out s_left s_log]; congruence.
Qed.

(** Every connection that the program attends. *)
Definition over_now k := match k with Over => true | _ => false end.
Theorem origin_holds t k : attends t k -> origin_conforms (in_of t) (out_of t) (over_now k).
Proof.
  intros A. destruct (desk_attended _ _ A) as [evs e x p R G P|evs e x p d w n sent rest R D G W P|evs e x p d w z more sent rest [R D] G M P].
  - rewrite <- G, <- P. now apply at_rest with (e := e) (x := x) (p := p).
  - rewrite <- G, <- P, <- (app_nil_r (got evs)). eapply at_output; [exact R|exact D|rewrite app_nil_r; exact W|congruence].
  - rewrite <- G, <- P. eapply (at_output _ _ _ _ _ _ _ _ _ rest); [exact R|exact D|cbn [whole]; rewrite M, <- !app_assoc; reflexivity|eauto].
Qed.
