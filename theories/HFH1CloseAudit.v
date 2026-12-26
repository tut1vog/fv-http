(** RFC 9112 §§9–11. Concrete policies over the existing machines.
    A terminating continuation witnesses progress without assuming
    fairness of arbitrary finite prefixes of KRun or SRun. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext
  HFMethod HFClient HFOctets HFServerRead HFClientRead HFAssoc HFDuplex
  HFPersist HFSeq HFClientConn HFServerConn HFPipe HFH1CoverageLifecycle
  HFH1Recovery HFH1DetailEnvelope HFH1DetailTransport.
From FvHttp Require HFOrigin HFUri.
Import ListNotations.

(** §9.6. Both branches in the old invariant allow an immediate
    close. Only the first is a closure without another step. *)
Definition stop_client s := mkCconn (c_all s) (c_in s) (c_end s)
  (c_sent s) (c_wait s) (c_got s) (c_out s) (c_left s) MClosed.

Definition terminal_client c s :=
  KStep c s (stop_client s) /\
  (c_mode s <> MSwitched -> c_mode s = MClosed) /\
  forall t, KRun c (stop_client s) t ->
    c_mode t = MClosed /\ c_got t = c_got s /\
    c_sent t = c_sent s /\ c_out t = c_out s.

Lemma finish_client c s :
  c_mode s = MClosed \/ c_mode s = MSwitched -> terminal_client c s.
Proof.
  intros M. split; [constructor|]. split; [tauto|].
  intros t T. destruct (closed_ends c (stop_client s) t eq_refl T) as (A&B&C&_&D).
  now repeat split.
Qed.

Theorem final_after_own_close c s i q r :
  KRun c cfresh s -> nth_error (c_sent s) i = Some q ->
  says_close (req_fields q) = true -> In (i,r) (c_got s) ->
  is_final q r = true -> S i = length (c_sent s) /\ terminal_client c s.
Proof.
  intros R Q C I F. split; [exact (proj1 (close_sent_last _ _ _ _ R Q C))|].
  apply finish_client. apply (close_sent_closes _ _ _ _ R Q C).
  exact (ki_final _ _ (krun_inv _ _ _ (cfresh_inv c) R) i r q I Q F).
Qed.

(** At each observation the sender sees the actual receive buffer.
    The sender cannot start or write while a closing head is pending.
    The error probe uses only a status line, before any content. *)
Definition closing_head x :=
  exists v st reason fs body, RHead rlenient x v st reason fs body /\
    says_close fs = true.
Definition error_line x st :=
  exists line tail minor reason,
    pline (rp_base rlenient) PStart x = LOk line tail /\
    StatusLine rlenient line (1,minor) st reason /\ 400 <= st < 600.

Inductive monitored (c : ccfg) : cconn -> list (bytes * option nat) -> cconn -> Prop :=
| M_idle s : monitored c s [] s
| M_poll s u t events observation :
    KStep c s u ->
    (closing_head (c_in s) -> c_sent u = c_sent s /\ c_out u = c_out s) ->
    (forall st, observation = Some st <-> error_line (c_in s) st) ->
    monitored c u events t ->
    monitored c s ((c_in s,observation)::events) t.

Theorem probes_before_write c s events t :
  monitored c s events t -> KRun c s t /\
    Forall (fun sample => forall st, snd sample = Some st <->
      error_line (fst sample) st) events /\
    (c_out s <> c_out t -> exists obs rest, events = (c_in s,obs)::rest).
Proof.
  induction 1 as [s|s u t ev o K _ P _ [R [A _]]].
  - split; [constructor|]. split; [constructor|congruence].
  - split; [eapply krun_trans; [eapply KR_step; [constructor|exact K]|exact R]|].
    split; [constructor; assumption|eauto].
Qed.

(** The waiting interval ends when the response is consumed. Each
    intermediate state still has the pending head at its input. *)
Definition pending_close events :=
  Forall (fun sample : bytes * option nat => closing_head (fst sample)) events.

Theorem cease_on_head c s events u i r :
  KRun c cfresh s -> monitored c s events u -> pending_close events ->
  In (i,r) (c_got u) -> says_close (rsp_fields r) = true ->
  c_sent u = c_sent s /\ c_out u = c_out s /\ terminal_client c u.
Proof.
  intros R P A I C. split; [|split].
  - clear R I C. induction P; auto. inversion A; subst. cbn in *.
    rewrite IHP by assumption. apply H0. assumption.
  - clear R I C. induction P; auto. inversion A; subst. cbn in *.
    rewrite IHP by assumption. apply H0. assumption.
  - apply finish_client. eapply close_got_shut; [|exact I|exact C].
    eapply krun_trans; [exact R|exact (proj1 (probes_before_write _ _ _ _ P))].
Qed.

(** A deterministic two-step server continuation flushes all remaining
    bytes before initiating half-close. *)
Definition flush s := mkSconn (s_all s) (s_in s) (s_end s) (s_log s)
  (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s ++ s_left s)
  [] (s_write s) (s_pre s).
Definition half s := mkSconn (s_all s) (s_in s) (s_end s) (s_log s)
  Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WShut (s_pre s).
Definition staged c s :=
  SStep c s (flush s) /\ SStep c (flush s) (half (flush s)) /\
  s_write (half (flush s)) = WShut /\ s_left (half (flush s)) = [] /\
  s_out (half (flush s)) = s_out s ++ s_left s /\
  forall t, SRun c (half (flush s)) t ->
    s_log t = s_log s /\ s_said t = s_said s /\ s_out t ++ s_left t = s_out s ++ s_left s.

Lemma flush_then_shut c s :
  s_write s = WLast \/ s_write s = WSwitched -> staged c s.
Proof.
  intros W. split; [apply W_write; [now rewrite app_nil_r|tauto]|].
  split; [apply W_shut; cbn; intuition congruence|].
  repeat split; try reflexivity; intros.
  - exact (proj1 (server_shut c (half (flush s)) t eq_refl H)).
  - exact (proj1 (proj2 (closing_run c (half (flush s)) t (or_intror (or_introl eq_refl)) H))).
  - destruct (closing_run c (half (flush s)) t (or_intror (or_introl eq_refl)) H) as (_&_&_&E).
    cbn in E. now rewrite app_nil_r in E.
Qed.

Lemma nonpersistent_close px q :
  says_close (req_fields q) = true -> ~ ReqPersists px q.
Proof.
  intros C P. apply persists_iff in P as [P _].
  unfold persistent in P. unfold says_close in C. now rewrite C in P.
Qed.

Lemma due_at c s : SRun c sfresh s -> DueInv c s.
Proof.
  induction 1 as [|s u R I K]; [intros q E; discriminate|].
  exact (due_step _ _ _ (run_inv _ _ _ (fresh_inv c) R) I K).
Qed.

Theorem answer_to_close c s t q :
  SRun c sfresh s -> nth_error (s_log s) (s_done s) = Some (Took q) ->
  says_close (req_fields q) = true -> SStep c s t ->
  s_done t = S (s_done s) -> s_write t <> WSwitched ->
  s_write t = WLast /\ staged c t /\
  (k_lv c = Should -> exists ws, s_said t = s_said s ++ [ws] /\
    says_close (rsp_fields (last ws none_yet)) = true).
Proof.
  intros R N C K D W. pose proof (nonpersistent_close (k_proxy c) _ C) as NP.
  destruct (request_halts _ _ _ R (nth_error_In _ _ N) NP) as [_ [l E]].
  assert (L : S (s_done s) = length (s_log s)).
  { assert (U : s_done s < length (s_log s)) by (apply nth_error_Some; congruence).
    assert (V : s_done s >= length l).
    { destruct (lt_dec (s_done s) (length l)) as [B|B]; [|lia].
      rewrite E,nth_error_app1 in N by exact B.
      destruct (in_split _ _ (nth_error_In _ _ N)) as (a&b&F).
      pose proof (server_log _ _ R) as Z. rewrite E,F,<- app_assoc in Z.
      destruct (sequence_last _ _ _ _ _ _ _ _ _ Z NP) as [X _].
      apply app_eq_nil in X as [_ X]. discriminate. }
    rewrite E,length_app in *. cbn in *. lia. }
  assert (B : s_due s = true).
  { apply (proj1 (due_at _ _ R q (eq_trans (f_equal (fun x => last x (Refused 0 [])) E)
      (last_last _ _ _)) NP)). }
  destruct K as [| | | |a ws w k cl O J A Rep T X Y Told0 _ _| | | | |];
    cbn in D,W; try lia; try congruence.
  specialize (Y B L). subst cl. split; [reflexivity|].
  split; [apply flush_then_shut; left; reflexivity|].
  intros H. eexists. split; [reflexivity|]. apply Told0; [rewrite H; exact I|reflexivity].
Qed.

Theorem answer_says_close c s i ws r :
  SRun c sfresh s -> nth_error (s_said s) i = Some ws ->
  In r ws -> says_close (rsp_fields r) = true ->
  s_write s <> WShut -> s_write s <> WGone ->
  S i = s_done s /\ staged c s.
Proof.
  intros R N I C A B. destruct (close_said_closes _ _ _ _ _ R N I C) as [D [_ W]].
  split; auto. apply flush_then_shut. unfold Closing in W. tauto.
Qed.

Definition probe x :=
  match pline (rp_base rlenient) PStart x with
  | LOk line _ =>
    match statusline_exec rlenient line with
    | Some ((1,_),st,_) => if (400 <=? st) && (st <? 600) then Some st else None
    | _ => None end
  | _ => None end.

Theorem probe_exact x st : probe x = Some st <-> error_line x st.
Proof.
  unfold probe. split.
  - destruct (pline _ _ _) as [line tail| |] eqn:E; try discriminate.
    destruct (statusline_exec _ _) as [[[[[|[|a]] b] n] r]|] eqn:S; try discriminate.
    destruct ((400 <=? n) && (n <? 600)) eqn:B; try discriminate.
    injection 1 as ->. apply andb_true_iff in B as [L U].
    exists line,tail,b,r. split; [assumption|]. split.
    + now apply statusline_exec_sound.
    + apply Nat.leb_le in L. apply Nat.ltb_lt in U. auto.
  - intros (l&t&m&r&E&S&L&U). rewrite E,(statusline_exec_complete _ _ _ _ _ S).
    apply Nat.leb_le in L. apply Nat.ltb_lt in U. now rewrite L,U.
Qed.

(** §9.3. All accepted responses on a still reusable connection,
    including interim responses. The exact cut works for any suffix. *)
Definition independent r :=
  exists method wire k, RspOctets rlenient method wire r k.
Lemma open_reads c s : KRun c cfresh s -> c_end s = EOpen ->
  Forall (fun p => independent (snd p)) (c_got s).
Proof.
  induction 1 as [|s t R I K]; [constructor|].
  destruct K as [y E G|e E N| | |q os r x k A B D F|q os r x k A B D F| | | |];
    cbn; intros O; try solve [apply I; congruence|congruence].
  3: destruct (interim_up _ _); cbn in *; auto.
  all: apply Forall_app; split; [auto|constructor; [|constructor]];
    destruct (client_reads _ _ _ _ _ _ _ D) as [(u&_&U)|[X _]];
    [cbn; unfold independent; eauto|congruence].
Qed.
Theorem reusable_boundaries c s :
  KRun c cfresh s -> c_end s = EOpen ->
  Forall (fun p => independent (snd p)) (c_got s) /\
  forall i q, nth_error (c_sent s) i = Some q ->
    exists pre wire post cl, c_out s ++ c_left s = pre ++ wire ++ post /\
      forall z, Req strict (wire ++ z) q z cl.
Proof.
  intros R E. split; [exact (open_reads _ _ R E)|].
  intros i q N. destruct (sent_position _ _ (client_texts _ _ R) i q N)
    as (a&u&b&cl&X&_&[_ F]&_). exists a,u,b,cl. auto.
Qed.

(** §§9.3.1,9.8. A failed connection may have drained some responses
    after transport loss and before planning the retry. *)
Definition loss s := mkCconn (c_all s) (c_in s) ELost (c_sent s)
  (c_wait s) (c_got s) (c_out s) (c_left s) (c_mode s).
Definition recovered_path c reg kn again recovers s k plan t :=
  KRun c cfresh s /\ c_end s = EOpen /\ KRun c (loss s) k /\
    finished_retry c reg kn again recovers k plan true t.

Theorem recover_after_loss c reg kn again recovers s k plan t :
  recovered_path c reg kn again recovers s k plan t ->
  c_lv c = Should ->
  KStep c s (loss s) /\ c_end k = tls_end false /\ c_sent k = c_sent s /\
  (forall j, In j plan -> c_owner k <= j /\ again j = false) /\
  forall j q, c_owner k <= j -> nth_error (c_sent s) j = Some q ->
    MayRetry Should reg HFClient.RClient (kn j) (again j) q ->
    exists i a u b cl, nth_error plan i = Some j /\
      c_out t = a ++ u ++ b /\ ReqOctets strict u q cl.
Proof.
  intros (R&E&K&F) L.
  destruct (ended_no_start _ _ _ K ltac:(discriminate)) as [A B].
  split; [apply K_end; congruence|]. split; [exact A|]. split; [exact B|]. split.
  - destruct F as [[_ [_ [P _]]] _]. rewrite L in P.
    intros j J. split; [exact (proj1 (proj1 (proj2 P) j J))|].
    exact (retry_once _ _ _ _ _ _ P J).
  - intros j q O N Y. change (c_sent k = c_sent s) in B. rewrite <- B in N.
    destruct (sent_retry _ _ _ _ _ _ _ _ _ _ _ F L O N Y)
      as (i&a&u&b&cl&H&X&_&W&_). exists i,a,u,b,cl. auto.
Qed.

Definition lost_input s := mkSconn (s_all s) (s_in s) (tls_end false)
  (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s)
  (s_left s) (s_write s) (s_pre s).
Theorem incomplete_peer c s :
  s_end s = EOpen -> SStep c s (lost_input s) /\
  (forall q r cl, ServerSays (k_lim c) (k_lv c) (s_end (lost_input s))
      (s_in (lost_input s)) (SRead q r cl) <->
    ServerSays (k_lim c) (k_lv c) EOpen (s_in s) (SRead q r cl)) /\
  (NoRequest (s_in s) -> ReqBegun (k_lv c) (s_in s) ->
    ServerSays (k_lim c) (k_lv c) (s_end (lost_input s))
      (s_in (lost_input s)) (SRefuse (Some 400))).
Proof.
  intro E. split; [apply W_end; [assumption|discriminate]|].
  split; [intros; split; inversion 1; subst; constructor; assumption|].
  intros. apply SS_incomplete; auto; discriminate.
Qed.

(** §9. One configured proxy or a direct origin. Retire closed
    lifetimes from the pool without affecting other transports. *)
Definition route (resolve : HFOrigin.origin -> nat) (proxy : option nat)
    (uri : bytes) b :=
  exists o, HFOrigin.origin_of (HFUri.parse_ref uri) = Some o /\
    peer b = match proxy with Some p => p | None => resolve o end.
Inductive acquire limit resolve proxy uri live : binding -> list binding -> Prop :=
| Reuse b : In b live -> route resolve proxy uri b ->
    acquire limit resolve proxy uri live b live
| Dial b : ~ In b live -> route resolve proxy uri b -> can_open limit live b ->
    acquire limit resolve proxy uri live b (b :: live).
Definition retire b := filter (fun x => negb (http_id b =? http_id x)).
Theorem managed limit resolve proxy uri live b active c s :
  established live -> within limit live -> acquire limit resolve proxy uri live b active ->
  KRun c cfresh s -> c_end s <> EOpen ->
  route resolve proxy uri b /\ In b active /\ established active /\ within limit active /\
  KStep c s (stop_client s) /\
  (forall t, KRun c s t -> c_sent t = c_sent s) /\
  (forall x, In x (retire b active) <-> In x active /\ http_id b <> http_id x).
Proof.
  intros E W A R L. assert (P : route resolve proxy uri b /\ In b active /\
      established active /\ within limit active).
  { destruct A; unfold can_open in *; cbn; intuition. }
  destruct P as (X&Y&Z&V). split; [exact X|]. split; [exact Y|].
  split; [exact Z|]. split; [exact V|]. split; [constructor|]. split.
  - intros t T. exact (proj2 (ended_no_start _ _ _ T L)).
  - intros x. unfold retire. now rewrite filter_In,negb_true_iff,Nat.eqb_neq.
Qed.

(** §10. Bounded physical lines including a possibly unterminated
    final line. The 998 octets exclude CRLF. *)
Definition mime_octet enc b :=
  b <> CR /\ b <> LF /\
  match enc with
  | SevenBit => 0 < bnat b < 128
  | EightBit => b <> x00
  | Binary => True
  end.
Definition physical enc line :=
  length line <= 998 /\ Forall (mime_octet enc) line.
Inductive bounded enc : bytes -> Prop :=
| LastLine line : physical enc line -> bounded enc line
| NextLine line tail : physical enc line -> bounded enc tail ->
    bounded enc (line ++ CR :: LF :: tail).
Definition envelope p rp params m enc x :=
  message_http p rp params m bounded enc x.
Lemma physical_prefix enc line tail :
  bounded enc (line ++ tail) -> Forall (fun b => b <> CR) line -> length line <= 998.
Proof.
  intros B F. remember (line ++ tail) as x.
  destruct B as [l [L _]|l rest [L _] _].
  - subst. rewrite length_app in L. lia.
  - assert (length line <= length l).
    { clear L. revert line F Heqx. induction l; intros [|b line] F E; cbn in *; try lia.
      - inversion F; congruence.
      - inversion F; subst. injection E as _ E. apply le_n_S. auto. }
    lia.
Qed.
Theorem envelope_bound p rp params m enc line tail :
  envelope p rp params m enc (line ++ tail) ->
  Forall (fun b => b <> CR) line -> length line <= 998.
Proof. intros (i&_&B&_) F. exact (physical_prefix _ _ _ B F). Qed.

(** A concrete mail profile for already mail-safe pipelines. No
    conversion of arbitrary binary inputs is claimed. *)
Definition seven := [x37;x62;x69;x74].
Definition identity_mail name raw wire :=
  name = seven /\ bounded SevenBit raw /\ wire = raw.
Definition mail_pipeline p rp params methods items raw name delivered :=
  application_http p rp params methods items raw /\
    application_email identity_mail name raw delivered.
Theorem deliver_mail p rp params methods items raw :
  application_http p rp params methods items raw -> bounded SevenBit raw ->
  mail_pipeline p rp params methods items raw seven (concat (map octets items)).
Proof.
  intros P B. split; [exact P|]. split; [apply matchb_spec; vm_compute; reflexivity|].
  destruct P as (i&rest&_&_&_&_&E). unfold identity_mail. auto.
Qed.

(** §11.1. The only application input is a list of typed fields.
    A line is accepted only when it is the grammar-checked encoding
    of that field. Rejection has no output alternative. *)
Definition core_fields (fields : list field) out :=
  exists lines, Forall2 line_of fields lines /\ out = concat lines ++ [CR;LF].
Theorem core_boundary fs out :
  core_fields fs out ->
  exists raw, length raw = length fs /\
    Forall (fun l => ~ In CR l /\ ~ In LF l) raw /\
    out = concat (map (fun l => l ++ [CR;LF]) raw) ++ [CR;LF].
Proof.
  intros (lines&F&->). induction F.
  - exists []. repeat split; constructor.
  - destruct IHF as (raw&L&A&E). destruct (field_without_breaks _ _ H) as (r&C&->).
    exists (r::raw). cbn. split; [congruence|]. split; [constructor; assumption|].
    now rewrite <- !app_assoc,E.
Qed.

(** Quoted-printable binary profile. Escape every octet, including
    CR and LF, and place a soft break between adjacent escapes. *)
Definition hexd n := nth n
  [x30;x31;x32;x33;x34;x35;x36;x37;x38;x39;x41;x42;x43;x44;x45;x46] x30.
Definition hi b := hexd (bnat b / 16).
Definition lo b := hexd (bnat b mod 16).
Definition qp_name :=
  [x71;x75;x6f;x74;x65;x64;x2d;x70;x72;x69;x6e;x74;x61;x62;x6c;x65].
Fixpoint qp raw : bytes :=
  match raw with
  | [] => []
  | b::rest => x3d :: hi b :: lo b ::
      match rest with [] => [] | _ => x3d :: CR :: LF :: qp rest end
  end.
Inductive unquote : bytes -> bytes -> Prop :=
| Q0 : unquote [] []
| Q1 h l b : hex_value [h;l] = bnat b ->
    unquote [x3d;h;l] [b]
| Qn h l b t r : hex_value [h;l] = bnat b -> unquote t r ->
    unquote (x3d::h::l::x3d::CR::LF::t) (b::r).

Lemma digits_roundtrip b : hex_value [hi b;lo b] = bnat b.
Proof. destruct b; reflexivity. Qed.
Lemma qp_roundtrip raw : unquote (qp raw) raw.
Proof.
  induction raw as [|b rest I]; [constructor|].
  destruct rest; [apply Q1|apply Qn]; auto using digits_roundtrip.
Qed.
Lemma printable_digit b :
  mime_octet SevenBit (hi b) /\ mime_octet SevenBit (lo b).
Proof.
  assert (D : forall n, mime_octet SevenBit (hexd n)).
  { intros n. do 16 (destruct n as [|n]; [unfold mime_octet; cbn; repeat split; first [discriminate|lia]|]).
    destruct n; unfold mime_octet; cbn; repeat split; first [discriminate|lia]. }
  split; apply D.
Qed.
Lemma qp_safe raw : bounded SevenBit (qp raw).
Proof.
  induction raw as [|b rest I].
  - constructor. split; [cbn; lia|constructor].
  - destruct (printable_digit b) as [H L].
    assert (Q : mime_octet SevenBit x3d) by (unfold mime_octet; cbn; repeat split; first [discriminate|lia]).
    destruct rest.
    + apply LastLine. split; [reflexivity || (cbn; lia)|]. repeat (apply Forall_cons; [assumption|]); apply Forall_nil.
    + apply (NextLine _ [x3d;hi b;lo b;x3d] _); [|exact I].
      split; [cbn; lia|]. repeat (apply Forall_cons; [assumption|]); apply Forall_nil.
Qed.
Definition quoted name raw wire :=
  name = qp_name /\ wire = qp raw /\ bounded SevenBit wire /\ unquote wire raw.
Theorem mail_binary p rp params methods items raw :
  application_http p rp params methods items raw ->
  application_email quoted qp_name (concat (map octets items)) (qp raw).
Proof.
  intros (i&rest&_&_&_&_&E). rewrite <- E. split.
  - apply matchb_spec. vm_compute. reflexivity.
  - unfold quoted. auto using qp_roundtrip,qp_safe.
Qed.

(** An early final before the request content has ended can be
    closed without ever placing it in s_said. *)
Theorem close_early c s q r wire k :
  s_write s = WOpen -> s_left s = [] -> s_mode s = Bodying q ->
  s_done s = length (s_log s) -> pre_final (s_pre s) = false ->
  RspOctets rstrict (req_method q) wire r k -> k <> CTunnel ->
  interim (rsp_status r) = false -> says_close (rsp_fields r) = true ->
  exists t, SStep c s t /\ s_pre t = s_pre s ++ [(r,wire)] /\ staged c t.
Proof.
  intros O L M D F R N I C. eexists. split.
  - eapply W_early with (cl:=true) (q:=q) (k:=k) (r:=r) (t:=wire); eauto.
    + congruence.
    + intros _. split; [intros _ _; now rewrite last_last|intros _; exact C].
  - split; [reflexivity|]. apply flush_then_shut. left. reflexivity.
Qed.
