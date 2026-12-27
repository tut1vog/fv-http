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
From FvHttp Require HFPipe HFIngressTransaction.
Import ListNotations.
Local Abbreviation asked := HFIngressTransaction.message.

Definition dutiful q r := exists d, reply_duties d q r.
Definition answers_with := matched dutiful.

(** What the run of the machine gives. *)
Record origin_duties (s : sconn) (ss : list sconn) : Prop := {
  (** refusals are framed for the method that is fixed, and no limit is
      met without its ground; *)
  od_refusals : RfcRefusalPath origin (s :: ss);
  (** the 100, or a final response, is sent while the header section is
      still alone, and early decisions are the program's own; *)
  od_expects : EPath origin early_decision BySent (s :: ss);
  (** the order of requests, responses and closing: complete once the
      server closes, and as it stands when it has closed; *)
  od_life : server_lifetime Should (events (s :: ss) ++ [Initiate]);
  od_closed : shut (s_write s) = true -> server_lifetime Should (events (s :: ss));
  (** the processing as it happened, and of which requests: those in the
      record, and one more if its content never came. *)
  od_process : forall reg, HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss)) \/
    exists k, length (begun_in (s :: ss)) = S k /\ HFPipe.MayProcess reg (begun_in (s :: ss)) (schedule (s :: ss) ++ [HFPipe.Finish k]);
  od_begun : begun_in (s :: ss) = taken_of (s_log s) \/ exists q, begun_in (s :: ss) = taken_of (s_log s) ++ [q] }.
Theorem walk_duties s ss : Walk origin early_decision (s :: ss) -> origin_duties s ss.
Proof.
  intros W. constructor.
  - eapply walk_refusals; [exact no_limits_ok|exact W].
  - now apply walk_expects.
  - eapply walk_life. exact W.
  - now apply (walk_closed _ _ _ _ W).
  - intros reg. exact (walk_process _ _ _ _ reg W).
  - apply (walk_begun _ _ _ _ W).
Qed.

(** Where the program is: between two outputs, or in one.  [more]: what
    came after the change of protocol, which is no longer HTTP. *)
Inductive place (i o : bytes) evs e x p t ps qs (xs : list HFIngressTransaction.exchange) (s : sconn) : list (request * response) -> Prop :=
| At_rest : got evs = i -> put evs = o -> s_out s = o -> s_left s = [] -> s_log s = map Took (map asked xs) ->
    place i o evs e x p t ps qs xs s []
| At_output d w n log last sent rest more : drive_with (timestamp d) e x p = Output w n ->
    ending_with (timestamp d) t e x p ps qs w n -> next_by (timestamp d) e x p log last w n ->
    s_log s = map Took (map asked xs) ++ log ->
    s_out s = put evs ++ firstn (length sent) w -> s_left s = skipn (length sent) w ->
    got evs ++ more = i -> put evs ++ sent = o -> whole e x n w ++ more = sent ++ rest ->
    (more <> [] -> exists z, n = Handoff z) -> place i o evs e x p t ps qs xs s last.

Record origin_run (i o : bytes) (over : bool) evs e x p xs ws t ps qs s ss rs last : Prop := {
  or_run : Run clocked evs e x p;
  or_session : traced clocked evs x p xs ws t ps qs;
  or_machine : Walk origin early_decision (s :: ss);
  or_input : s_all s = got evs /\ s_end s = e;
  or_answers : finished_in (s :: ss) = rs ++ last /\ Forall2 answers_with xs rs;
  or_place : place i o evs e x p t ps qs xs s last;
  or_over : over = true -> shut (s_write s) = true;
  or_duties : origin_duties s ss }.
Definition origin_conforms i o over := exists evs e x p xs ws t ps qs s ss rs last,
  origin_run i o over evs e x p xs ws t ps qs s ss rs last.

Lemma replies_dutiful f q cl r u k : clocked f -> reply q cl = (r,u,k) -> k <> CTunnel -> dutiful q (message f r).
Proof. intros (d & ->) A N. exists d. exact (final_duties d _ _ _ _ _ A N). Qed.

(** The state between two outputs. *)
Lemma resting evs e x p : Run clocked evs e x p -> exists xs ws t ps qs s ss,
  traced clocked evs x p xs ws t ps qs /\ walking dutiful evs e x p xs /\ tended (s :: ss) /\ s_all s = got evs /\ s_end s = e /\ s_out s = put evs /\ s_left s = [] /\
  s_write s = WOpen /\ s_log s = map Took (map asked xs) /\ Forall2 answers_with xs (finished_in (s :: ss)).
Proof.
  intros R. destruct (run_walking clocked dutiful replies_dutiful _ _ _ _ R) as (xs & ws & t & ps & qs & T & W).
  assert (Z : exists h, walks dutiful (got evs) x e (put evs) h xs).
  { destruct p as [h|]; [|exists None; exact W]. exists (Some h). apply (proj2 W). exact (proj1 W). }
  destruct Z as (h & g & ss & Td & F). exists xs,ws,t,ps,qs. eexists. exists ss. split; [exact T|]. split; [exact W|]. split; [exact Td|]. repeat (split; [reflexivity|]). exact F.
Qed.
Lemma may_shut s ss xs rs last : tended (s :: ss) -> s_write s <> WGone -> finished_in (s :: ss) = rs ++ last -> Forall2 answers_with xs rs ->
  exists s' ss', tended (s' :: ss') /\ s_all s' = s_all s /\ s_end s' = s_end s /\ s_out s' = s_out s /\ s_left s' = s_left s /\ s_log s' = s_log s /\ shut (s_write s') = true /\
    finished_in (s' :: ss') = rs ++ last.
Proof. intros T W E F. destruct (close_now _ _ T W) as [T1 F1]. exists (closed s),(s :: ss). split; [exact T1|]. repeat (split; [reflexivity|]). now rewrite F1. Qed.

Lemma split_at {A} (w u : list A) sent rest : w ++ u = sent ++ rest -> w = firstn (length sent) w ++ skipn (length sent) w.
Proof. intros _. symmetry. apply firstn_skipn. Qed.

Theorem at_rest over evs e x p : Run clocked evs e x p -> origin_conforms (got evs) (put evs) over.
Proof.
  intros R. destruct (resting _ _ _ _ R) as (xs & ws & t & ps & qs & s & ss & T & _ & Td & A & E & O & L & W & Lg & F).
  destruct over.
  - destruct (may_shut s ss xs _ [] Td ltac:(rewrite W; discriminate) (eq_sym (app_nil_r _)) F) as (s' & ss' & Td' & A' & E' & O' & L' & Lg' & Sh & F').
    exists evs,e,x,p,xs,ws,t,ps,qs,s',ss',(finished_in (s :: ss)),[]. constructor; auto; try congruence.
    + exact (proj1 Td').
    + split; congruence.
    + apply At_rest; congruence.
    + apply walk_duties. exact (proj1 Td').
  - exists evs,e,x,p,xs,ws,t,ps,qs,s,ss,(finished_in (s :: ss)),[]. constructor; auto; try discriminate.
    + exact (proj1 Td).
    + split; [now rewrite app_nil_r|exact F].
    + apply At_rest; congruence.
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
  assert (P : forall s1, s_out s1 = put evs ++ firstn (length sent) w -> s_left s1 = skipn (length sent) w -> s_log s1 = s_log s ->
    place (got evs ++ more) (put evs ++ sent) evs e x p t ps qs xs s1 last) by (intros s1 O1 L1 G1; eapply At_output; eauto; congruence).
  destruct over.
  - destruct (may_shut _ _ xs rs last T1 ltac:(cbn [sofar s_write]; destruct Wr as [->|[->| ->]]; discriminate) (eq_trans F1 F) Fr) as (s' & ss' & Td' & A' & E' & O' & L' & Lg' & Sh & F').
    exists evs,e,x,p,xs,ws,t,ps,qs,s',ss',rs,last. cbn [sofar s_all s_end s_out s_left s_log] in *. constructor; auto; try congruence.
    + exact (proj1 Td').
    + split; congruence.
    + apply P; congruence.
    + apply walk_duties. exact (proj1 Td').
  - exists evs,e,x,p,xs,ws,t,ps,qs. do 2 eexists. exists rs,last. constructor; [exact R|exact T|exact (proj1 T1)|split; [exact A|exact E]|split; [exact (eq_trans F1 F)|exact Fr]| |discriminate|apply walk_duties; exact (proj1 T1)].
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
