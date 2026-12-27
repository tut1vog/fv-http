(** One statement for a run of the HTTP/1.1 server: the entries of the
    final role list that apply to it hold of the same execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Origin HFResource HFRepr Origin Cache.
From FvHttp Require Import Bytes Spec Exec Response SpRun Mono HFOctets HFServerRead HFServerConn HFSeq HFLimits HFDuplex
  HFIngressTransaction HFStatus HFGenerate HFTrailer HFSend HFField HFMethod HFExchange HFAuthority HFH1Lifetime HFPipe HFPersist
  RefServer RefRender RefLife RefIngress RefTrace RefCalendar RefTimed RefFields RefApp RefDuty RefVerdict RefOutcome.
Import ListNotations.
Local Abbreviation asked := HFIngressTransaction.message.

(** ** The two logs *)
Lemma head_open px lim lv x l q z : Sequence px lim lv x l (Bodying q) z -> Sequence px lim lv x l Reading z.
Proof.
  intros H. remember (Bodying q) as m eqn:M. induction H; try discriminate; try constructor.
  - eapply Q_take; [eassumption|eassumption|auto].
  - eapply Q_pass; [eassumption|eassumption|auto].
Qed.

Lemma req_shorter x q r c : Req lenient_req x q r c -> length r < length x.
Proof.
  intros H. destruct (proj1 (req_octets _ _ _ _ _) H) as (u & -> & N & _).
  rewrite length_app. destruct u; [contradiction|cbn; lia].
Qed.
Lemma shorter px lim lv y : forall l x, Sequence px lim lv x l Reading y -> only_taken l ->
  length y + length l <= length x.
Proof.
  induction l as [|a l IH]; intros x H T.
  - inversion H; subst. cbn. lia.
  - inversion T as [|? ? (q & ->) T']; subst.
    apply reading_uncons in H as (r & (c & Q) & K). apply req_shorter in Q.
    specialize (IH _ K T'). cbn [length]. lia.
Qed.

(** Two readings of the same octets that stop at the same place took the
    same requests, up to the unfolding of obsolete line folding. *)
Theorem same_requests lim1 lim2 lv1 lv2 y : forall qs x l,
  Sequence false lim1 lv1 x (map Took qs) Reading y -> Sequence false lim2 lv2 x l Reading y ->
  only_taken l -> exists ps, l = map Took ps /\ Forall2 req_sim qs ps.
Proof.
  assert (TT : forall qs, only_taken (map Took qs)).
  { induction qs; constructor; eauto. }
  induction qs as [|q qs IH]; intros x [|a l] A B T.
  - exists []. split; [reflexivity|constructor].
  - inversion A; subst. apply (shorter _ _ _ _ _ _ B) in T. cbn in T. lia.
  - inversion B; subst. apply shorter in A; [cbn in A; lia|exact (TT (q :: qs))].
  - inversion T as [|? ? (q' & ->) T']; subst.
    apply reading_uncons in A as (r & (c & Q) & K). apply reading_uncons in B as (r' & (c' & Q') & K').
    destruct (req_one_cut _ _ _ _ _ _ _ _ _ Q Q') as [<- S].
    destruct (IH _ _ K K' T') as (ps & -> & F). exists (q' :: ps). split; [reflexivity|now constructor].
Qed.

(** ** Refusals *)
Lemma taken_before l a : only_taken (l ++ a) -> only_taken l.
Proof. apply Forall_app. Qed.
Lemma taken_path s : SRun origin sfresh s -> only_taken (s_log s) -> exists ss, RfcRefusalPath origin (s :: ss).
Proof.
  intros R. induction R as [|s1 s2 R IH H]; intros T.
  - exists []. split; [exact no_limits_ok|constructor].
  - destruct (sstep_log _ _ _ H) as [E|(a & E)]; rewrite E in T.
    + destruct (IH T) as (ss & L & K). exists (s1 :: ss). split; [exact L|].
      apply KP_step; [exact K|exact H|exact (proj1 (refusal_quiet origin _ _ E))].
    + destruct (IH (taken_before _ _ T)) as (ss & L & K). exists (s1 :: ss). split; [exact L|].
      apply KP_step; [exact K|exact H|]. intros b B. rewrite E in B. apply app_inv_head in B. injection B as <-.
      apply Forall_app in T as [_ T]. inversion T as [|? ? (q & ->) _]; subst. exact I.
Qed.
Lemma quiet_step c s ss t : RfcRefusalPath c (s :: ss) -> SStep c s t -> s_log t = s_log s ->
  RfcRefusalPath c (t :: s :: ss).
Proof. intros [L K] H E. split; [exact L|]. apply KP_step; [exact K|exact H|exact (proj1 (refusal_quiet c _ _ E))]. Qed.

(** A message refused for its form. The log names a method for the
    refusal; whichever one the octets allow, and it has to be the one they
    already fix, what the server wrote is a response framed for it. *)
Theorem refused_path f a e x o st m : Running a e x o None ->
  server_says reader e x = SRefuse (Some st) -> AnswersFor x m -> RefusalEntry x (Refused st m) ->
  exists s ss l, RfcRefusalPath origin (s :: ss) /\ s_all s = a /\ s_log s = l ++ [Refused st m] /\ only_taken l /\
    s_out s = o ++ wire f (bare_answer st) (rser (bare_answer st)) /\ s_write s = WLast.
Proof.
  intros R E M F. destruct (live_now _ _ _ _ _ (running_sound _ _ _ _ _ R)) as (l & g & S & T).
  destruct (taken_path _ S T) as (ss & P).
  destruct (refused_steps f a x e l g o st m E M) as (t & u & H & L & U & V & W & _ & A & O & Z).
  pose proof (W_write origin u (s_left u) [] (eq_sym (app_nil_r _)) (or_intror (or_introl Z))) as Y.
  assert (P1 : RfcRefusalPath origin (t :: cursor a x e l g o None :: ss)).
  { destruct P as [Lo K]. split; [exact Lo|]. apply KP_step; [exact K|exact H|].
    intros b B. cbn [cursor s_log s_in] in B |- *. rewrite L in B. apply app_inv_head in B. injection B as <-. exact F. }
  pose proof (quiet_step _ _ _ _ (quiet_step _ _ _ _ P1 U V) Y eq_refl) as P2.
  do 2 eexists. exists l. split; [exact P2|]. cbn [s_all s_log s_out s_write].
  split; [exact A|]. split; [now rewrite V,L|]. split; [exact T|]. split; [now rewrite O,W|exact Z].
Qed.
(** There is such a method. *)
Lemma some_method x st : blank x = false -> ~ ~ exists m, AnswersFor x m /\ RefusalEntry x (Refused st m).
Proof.
  intros B N. destruct (answers_for x) as (m & M). apply N. exists m. split; [exact M|].
  intros _ f F. exfalso. apply N. exists f. split; [now apply rfc_answers|].
  intros _ g G. destruct F as [(y & t & v & z & F1) _], G as [_ G2]. exact (G2 _ _ _ _ _ F1).
Qed.

(** ** What holds of each response *)
Definition clocked : renderer -> Prop := fun f => exists d, f = timestamp d.

Record reply_duties d q r : Prop := {
  rd_exchange : exists choice, HFExchange.Exchange ordinary_app choice Should tt q tt (to_resp r);
  rd_date : OriginDate Should (date_clock d) (rsp_status r) (rsp_fields r);
  rd_framing : ref_framing q r;
  rd_trailers : TrailerGen Should ref_defs (negb (is_nil_list (field_values s_transfer_encoding (rsp_fields r))))
    (fun _ => false) (rsp_fields r) (rsp_trailers r);
  rd_coding : HFRepr.EncodingSent Should [] (rsp_fields r);
  (** No validator is sent, so no tag can be called strong or weak. *)
  rd_untagged : field_values Origin.s_etag_o (rsp_fields r) = [] }.

Lemma dated_on d r : exists o, dated d r = with_date o r.
Proof.
  destruct d as [t|]; [|exists None; reflexivity]. unfold dated, stamp.
  destruct r as [v s rs fs b tr]. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers].
  destruct (date_clock _) as [|a c]; [exists None; reflexivity|].
  destruct (_ && _); [|exists None; reflexivity]. exists (Some (Origin.imf_render c)). reflexivity.
Qed.

Lemma framing_values q st fs gs :
  field_values s_transfer_encoding fs = field_values s_transfer_encoding gs ->
  field_values s_content_length fs = field_values s_content_length gs ->
  RspFraming Should true q st fs -> RspFraming Should true q st gs.
Proof.
  intros T L [A B C D E].
  assert (K : codings gs = codings fs) by (unfold HFSend.codings; now rewrite T).
  assert (X : rsp_kind (req_method q) st gs = rsp_kind (req_method q) st fs).
  { unfold rsp_kind, coded_kind, last_coding. now rewrite T, L. }
  constructor; rewrite <- ?T, <- ?L, ?X; auto. unfold once. now rewrite K.
Qed.
Lemma undated q cl r w k : reply q cl = (r,w,k) ->
  field_values Cache.s_date (rsp_fields r) = [] /\ field_values HFRepr.s_ce (rsp_fields r) = [] /\
  field_values Origin.s_etag_o (rsp_fields r) = [].
Proof.
  unfold reply. destruct (policy q) as [p|]; [intros [= <- _ _]; destruct p, cl; repeat split; reflexivity|].
  destruct (bytes_eqb (req_method q) s_CONNECT); [intros [= <- _ _]; destruct (says_close (req_fields q)); repeat split; reflexivity|].
  destruct (can_upgrade q); [intros [= <- _ _]; repeat split; reflexivity|].
  destruct (bytes_eqb (req_method q) s_HEAD); [intros [= <- _ _]; destruct cl; repeat split; reflexivity|].
  destruct (_ && _); intros [= <- _ _]; destruct cl; repeat split; reflexivity.
Qed.

Lemma duties_of d q r : (forall o, exists choice, HFExchange.Exchange ordinary_app choice Should tt q tt (on o r)) ->
  field_values Cache.s_date (rsp_fields r) = [] /\ field_values HFRepr.s_ce (rsp_fields r) = [] /\
    field_values Origin.s_etag_o (rsp_fields r) = [] ->
  field_values Cache.s_date (rsp_trailers r) = [] -> ref_framing q r ->
  TrailerGen Should ref_defs (negb (is_nil_list (field_values s_transfer_encoding (rsp_fields r))))
    (fun _ => false) (rsp_fields r) (rsp_trailers r) -> reply_duties d q (dated d r).
Proof.
  intros Ex (N & C & G) Z F T.
  assert (V : forall n, n <> Cache.s_date -> field_values n (rsp_fields (dated d r)) = field_values n (rsp_fields r)).
  { intros n M. now apply dated_other. }
  constructor.
  - destruct (dated_on d r) as (o & ->). apply Ex.
  - rewrite dated_status. now apply dated_origin.
  - unfold ref_framing. rewrite dated_status.
    apply (framing_values q _ (rsp_fields r)); [symmetry; now apply V|symmetry; now apply V|exact F].
  - rewrite V by discriminate. destruct T as [T1 T2 T3 T4 T5].
    assert (B : rsp_trailers (dated d r) = rsp_trailers r) by (destruct d; reflexivity). rewrite B.
    constructor; auto.
    + unfold MessageLinesOk in *. rewrite dated_fields. intros n M. unfold stamp in M.
      destruct (date_clock d); [now apply T3|]. destruct (_ && _); [|now apply T3].
      destruct (bytes_eqb n Cache.s_date) eqn:E.
      * apply bytes_eqb_eq in E. subst n. exfalso. revert M. rewrite !fv_app, N.
        rewrite Z. cbn. lia.
      * apply T3. rewrite !fv_app, fv_cons in M. change (lower Origin.s_Date) with Cache.s_date in M.
        replace (bytes_eqb Cache.s_date n) with false in M; [|symmetry; apply not_true_iff_false; intros X;
          apply bytes_eqb_eq in X; subst n; rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in E; discriminate].
        cbn [List.app] in M. change (field_values n []) with (@nil bytes) in M. rewrite app_nil_r in M. now rewrite fv_app.
    + intros O f I. unfold elems_lower. rewrite V by discriminate. exact (T5 O f I).
  - constructor; [rewrite V by discriminate; rewrite C; constructor| |intros _ []].
    unfold HFRepr.codings. rewrite V by discriminate. now rewrite C.
  - rewrite V by discriminate. exact G.
Qed.
Lemma no_dated_trailer q cl r w k : reply q cl = (r,w,k) -> field_values Cache.s_date (rsp_trailers r) = [].
Proof.
  unfold reply. destruct (policy q); [intros [= <- _ _]; reflexivity|].
  destruct (bytes_eqb (req_method q) s_CONNECT); [intros [= <- _ _]; reflexivity|].
  destruct (can_upgrade q); [intros [= <- _ _]; reflexivity|].
  destruct (bytes_eqb (req_method q) s_HEAD); [intros [= <- _ _]; reflexivity|].
  destruct (_ && _); intros [= <- _ _]; reflexivity.
Qed.
Theorem final_duties d q cl r w k : reply q cl = (r,w,k) -> k <> CTunnel -> reply_duties d q (dated d r).
Proof.
  intros A K. destruct (reply_framing _ _ _ _ _ A) as [F T].
  apply duties_of; [|exact (undated _ _ _ _ _ A)|exact (no_dated_trailer _ _ _ _ _ A)|exact F|exact T].
  intros o. eexists. exact (final_exchange o _ _ _ _ _ A K).
Qed.
Theorem early_duties d q : early_upload q = true -> reply_duties d q (dated d early413).
Proof.
  intros U. apply duties_of; [|repeat split; reflexivity|reflexivity| |].
  - intros o. eexists. exact (early_exchange o q U).
  - unfold ref_framing. constructor; try reflexivity.
    + unfold no_cl, tunnel. cbn. destruct (bytes_eqb _ _); discriminate.
    + intros X. contradiction.
    + intros X. contradiction.
    + apply Nat.leb_le; reflexivity.
    + intros _ _. unfold rsp_kind, tunnel, no_body. cbn. destruct (bytes_eqb (req_method q) s_CONNECT), (bytes_eqb (req_method q) s_HEAD); discriminate.
  - apply no_trailers, lines_ok_iff. vm_compute. reflexivity.
Qed.

(** ** The life of the connection *)
Lemma persists_open q : ReqPersists false q -> ~ own q.
Proof. intros P C. apply persists_close in P. unfold own in C. congruence. Qed.
Fixpoint life (rs : list (request * response)) : list HFH1Lifetime.event :=
  match rs with
  | [] => []
  | (q,r) :: rs => HFH1Lifetime.Start q :: HFH1Lifetime.Complete q r :: life rs end.
Definition goes_on (qr : request * response) := ~ own (fst qr) /\ ~ peer_close (snd qr).

Lemma life_goes rs tail : Forall goes_on rs -> server_lifetime Should tail ->
  server_lifetime Should (life rs ++ tail).
Proof.
  intros F [T1 T2]. induction F as [|[q r] rs [A B] F [I1 I2]]; [split; assumption|]. cbn [fst snd] in A,B.
  cbn [life List.app]. split.
  - intros [|e1 [|e2 pre]] q0 tl E O; cbn [List.app] in E; try discriminate.
    + injection E as -> _. contradiction.
    + injection E as _ _ E. eapply I1; eassumption.
  - intros [|e1 [|e2 pre]] q0 r0 tl E; cbn [List.app] in E; try discriminate.
    + injection E as _ -> -> _. split; [intros [O _]; contradiction|intros [O|[O _]]; contradiction].
    + injection E as _ _ E. eapply I2; eassumption.
Qed.
Lemma life_open : server_lifetime Should [].
Proof. split; intros [|? ?]; discriminate. Qed.
Lemma life_closes q r : peer_close r -> server_lifetime Should [HFH1Lifetime.Start q; HFH1Lifetime.Complete q r; HFH1Lifetime.Initiate].
Proof.
  intros C. split.
  - intros [|e1 [|e2 [|e3 pre]]] q0 tl E O; cbn [List.app] in E; try discriminate; [|destruct pre; discriminate].
    injection E as _ <-. intros q' [I|[I|[]]]; discriminate.
  - intros [|e1 [|e2 [|e3 pre]]] q0 r0 tl E; cbn [List.app] in E; try discriminate; [|destruct pre; discriminate].
    injection E as _ -> -> <-. split; [auto|]. intros _. split; [left; now left|]. intros q' [I|[]]; discriminate.
Qed.

(** ** A run of the server *)
Definition answers_with (a : HFIngressTransaction.exchange) (qr : request * response) :=
  fst qr = asked a /\ last_words a (to_resp (snd qr)) /\ exists d, reply_duties d (asked a) (snd qr).

(** Everything below is about one run: the session of exchanges with the
    octets of each, the run of the connection machine that takes the same
    input and gives the same output, the requests both of them read, the
    responses, and the order of events. *)
Record server_conforms evs e x p xs ws t ps qs s ss rs : Prop := {
  sc_session : traced clocked evs x p xs ws t ps qs;
  sc_run : RfcRefusalPath origin (s :: ss);
  sc_same : s_all s = got evs /\ s_in s = x /\ s_end s = e /\ s_out s = put evs /\ s_done s = length (s_log s);
  sc_requests : exists ls, s_log s = map Took ls /\ Forall2 req_sim (map asked xs) ls;
  sc_replies : Forall2 answers_with xs rs;
  sc_open : Forall goes_on rs;
  sc_life : server_lifetime Should (life rs);
  sc_order : forall reg, MayProcess reg (map asked xs) (serial (length xs)) }.

Lemma turn_replies xs ws : Forall2 (Turn clocked) xs ws ->
  Forall (fun a => ReqPersists false (asked a) /\ must_close a = false) xs ->
  exists rs, Forall2 answers_with xs rs /\ Forall goes_on rs.
Proof.
  induction 1 as [|a w xs ws (f & p & (d & ->) & r & u & cl & post & A & C & M & T & _) F IH]; intros K.
  - exists []. split; constructor.
  - inversion K as [|? ? [P N] K']; subst. destruct (IH K') as (rs & I1 & I2).
    exists ((asked a, dated d r) :: rs). split; constructor; auto.
    + split; [reflexivity|]. split; [do 3 eexists; exact T|]. exists d.
      apply (final_duties d _ _ _ _ _ A). unfold keep; match goal with |- context [if ?b then _ else _] => destruct b end; discriminate.
    + split; [now apply persists_open|]. unfold peer_close. cbn [snd]. rewrite dated_close; congruence.
Qed.

Theorem server_running evs e x p : Run clocked evs e x p ->
  exists xs ws t ps qs s ss rs, server_conforms evs e x p xs ws t ps qs s ss rs.
Proof.
  intros R. destruct (run_traced _ _ _ _ _ R) as (xs & ws & t & ps & qs & T).
  destruct (logged_execution _ _ _ _ _ (run_running _ _ _ _ _ R)) as (s & S & A & I & E & O & M & K & D).
  destruct (taken_path _ S K) as (ss & P).
  destruct (turn_replies _ _ (tr_turns _ _ _ _ _ _ _ _ _ T) (tr_on _ _ _ _ _ _ _ _ _ T)) as (rs & F & G).
  exists xs,ws,t,ps,qs,s,ss,rs. constructor; auto.
  - pose proof (si_reads _ _ (run_inv _ _ _ (fresh_inv origin) S)) as Q.
    rewrite A, I, M in Q. cbn [origin k_proxy k_lim k_lv] in Q.
    assert (Q' : Sequence false no_limits Should (got evs) (s_log s) Reading x)
      by (destruct p; [exact (head_open _ _ _ _ _ _ _ Q)|exact Q]).
    pose proof (sequence_more _ _ _ _ _ _ _ (concat ps ++ concat qs) (tr_log _ _ _ _ _ _ _ _ _ T)) as L.
    rewrite <- (tr_got _ _ _ _ _ _ _ _ _ T) in L.
    destruct (tr_pending _ _ _ _ _ _ _ _ _ T) as (_ & X & _). rewrite <- X in L.
    exact (same_requests _ _ _ _ _ _ _ _ L Q' K).
  - rewrite <- (app_nil_r (life rs)). exact (life_goes _ _ G life_open).
  - intros reg. rewrite <- (length_map asked xs). apply serial_may.
Qed.

(** ** The last action of a run *)

(** What closes the connection, with the request it is about if that is
    known.  A refusal for form has no request, and the order of events
    only records that the server closes. *)
Definition last_events (a : option (request * response)) :=
  match a with
  | Some (q,r) => [HFH1Lifetime.Start q; HFH1Lifetime.Complete q r; HFH1Lifetime.Initiate]
  | None => [HFH1Lifetime.Initiate] end.
Lemma life_last a : match a with Some (_,r) => peer_close r | None => True end ->
  server_lifetime Should (last_events a).
Proof.
  destruct a as [[q r]|]; [apply life_closes|]. intros _.
  split; intros [|? [|? ?]] ? ? E; try discriminate; destruct tail; discriminate.
Qed.

(** The last answer: to a request, or to octets that are none. *)
Definition last_ok d e x w (a : option (request * response)) :=
  match a with
  | Some (q,r) => reply_duties d q r /\ peer_close r
  | None => exists st, sound_verdict e x (SRefuse (Some st)) /\
      w = dated_wire d (bare_answer st) (rser (bare_answer st)) /\
      OriginDate Should (date_clock d) st (rsp_fields (dated d (bare_answer st)))
  end.

Theorem server_last d evs e x p w xs ws t ps qs s ss rs : Run clocked evs e x p ->
  server_conforms evs e x p xs ws t ps qs s ss rs ->
  drive_with (timestamp d) e x p = Output w Last ->
  ending_with (timestamp d) t e x p ps qs w Last /\
  exists a, last_ok d e x w a /\ server_lifetime Should (life rs ++ last_events a).
Proof.
  intros R C D. pose proof (next_action _ _ _ _ _ _ _ _ _ (tr_pending _ _ _ _ _ _ _ _ _ (sc_session _ _ _ _ _ _ _ _ _ _ _ _ C)) D) as E.
  split; [exact E|]. assert (X : exists a, last_ok d e x w a).
  { clear D. remember Last as n eqn:N. destruct E as [q pre _ _ _|a r u z n Cp T A _ _ ->|q pre post r u c _ _ _ L B _ _ _|st V|]; try discriminate.
    - destruct A as [A L]. exists (Some (asked a, dated d r)).
      destruct (must_close a) eqn:Mc; [|discriminate]. split.
      + apply (final_duties d _ _ _ _ _ A). discriminate.
      + unfold peer_close. rewrite dated_close. exact L.
    - exists (Some (q, dated d r)). split; [|unfold peer_close; rewrite dated_close; exact L].
      destruct B as [B|[B ->]]; [apply (final_duties d _ _ _ _ _ B); discriminate|now apply early_duties].
    - exists None. exists st. split; [exact V|]. split; [reflexivity|].
      exact (dated_origin d (bare_answer st) eq_refl). }
  destruct X as (a & X). exists a. split; [exact X|].
  apply life_goes; [exact (sc_open _ _ _ _ _ _ _ _ _ _ _ _ C)|]. apply life_last.
  destruct a as [[q r]|]; [exact (proj2 X)|exact I].
Qed.

(** The same write on the connection machine. Unless a message is refused
    for its form, the log still holds complete requests only; if one is,
    [refused_path] applies. *)
Theorem last_path d evs e x p w n : Run clocked evs e x p ->
  drive_with (timestamp d) e x p = Output w n -> (n = Last \/ exists z, n = Handoff z) ->
  (forall st, server_says reader e x <> SRefuse (Some st)) ->
  exists s ss, RfcRefusalPath origin (s :: ss) /\ s_all s = got evs /\ s_out s = put evs ++ w /\
    represents e n s.
Proof.
  intros R D N Nr. destruct (terminal_log _ _ _ _ _ _ _ _ (run_running _ _ _ _ _ R) D N Nr) as (s & S & A & O & E & T).
  destruct (taken_path _ S T) as (ss & P). eauto 7.
Qed.
