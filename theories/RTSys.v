(** * RT-I: an HTTP/2 client, a gateway and an HTTP/1.1 origin server as one execution

    The round trip H2 client -> gateway -> H1 origin -> gateway -> H2
    client.  The two ends are what is there already: the client is the
    HTTP/2 program of REF ([RefH2Run.mux_client]), the origin reads and
    answers with REF's HTTP/1.1 server ([RefServer.server]) and moves as
    HF's server machine ([HFServerConn.sconn]).  Between them stands a
    gateway: towards the client an HTTP/2 connection under HF's audit
    ([RefH2Run.link], in the role of the server), towards the origin HF's
    HTTP/1.1 client machine ([HFClientConn.cconn]) on one persistent
    connection that all streams share, and a table of the answers settled
    so far.

    [step] is what one move does.  A move of the gateway names its
    operands: [GFwd i] converts the request that stands on stream [i] and
    sends it upstream; [GRelay i n] settles stream [i] with the [n]-th
    response read upstream.  WHICH operands are chosen is open, so right
    and wrong gateways are all schedules of this one system.  What a move
    did with its operands is an [event]; the events are the only source of
    the proxy records in [RTObs].  They are given out by [step] and never
    read by it: the state [core] has no place for them.

    Octets: what one side reads is the next part of what the other has
    written, in any cut.  Neither connection breaks in this model.

    [exec_h1]: in every execution the HTTP/1.1 hop is a run of HF's joint
    machine.  [exec_h2]: the client is a run of its program, the
    gateway's side an HF audit log of the octets, and each has read a
    beginning of what the other wrote.  [exec_facts]: what the events say
    is true of the data ([Facts]), and no request sent upstream and no
    settled stream is without its event. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Spec Response RRole HFH2Frames HFH2State HFH2Push HFH2Control HFH2AuditSession HFClientRead HFClientConn HFContext HFReceive HFOctets HFServerRead HFSeq HFServerConn HFConn
  RefClient RefServer RefLife RefH2Watch RefH2Fault RefH2Wire RefH2Run.
From FvHttp Require H2Msg H2Enc H1Ser RSer HFH2Message RefCore RefH2App RefH2Duo RefBridge RefRelay XOneView.
Import ListNotations String.StringSyntax.

(** ** Conversions
    [RefBridge]'s, for one complete message; [None] where it has none. *)
Definition up_of (fs : list field) (b : bytes) : option (bytes * request) :=
  match H2Msg.accept H2Enc.mp_strictest fs [b] [] with
  | Some q => match RefBridge.collect23 q with
              | Some p => match RefBridge.to1 false p with Some u => Some (u, RefBridge.pack1 p) | None => None end
              | None => None end
  | None => None end.
Definition down_of (m : bytes) (r : response) : option (list field * bytes) :=
  match RefBridge.answer1 m r with Some p => RefBridge.to23r m p | None => None end.
(** An answer of the gateway's own. *)
Definition own_of (m : bytes) (st : nat) : list field * bytes :=
  let r := mkResponse (1, 1) st [] [(H1Ser.s_Content_Length, H1Ser.dec 3)] (if bytes_eqb m s_HEAD then [] else RSer.st_bytes st) [] in
  (RefH2App.section_of r, rsp_body r).

(** ** The state *)
Record gate := Gate {
  g_dn : link;                                  (* the HTTP/2 connection, as its server *)
  g_up : cconn;                                 (* the HTTP/1.1 connection, as its client *)
  g_ans : list (nat * (list field * bytes)) }.  (* the answers settled, by stream *)
Record core := Core { y_c : mux; y_g : gate; y_o : sconn }.

(** The gateway's answers are judged by no service: what it may answer is
    not part of the model. *)
Definition any : service := fun _ _ _ _ => true.
Definition wr (k : link) : bytes := firstn (length (k_said k) - length (k_left k)) (k_said k).
Definition watch_of (g : gate) := k_watch (g_dn g).
Definition asked (g : gate) i := request_of Server i (w_seen (watch_of g)).
Definition slot (g : gate) i := find (fun p => fst p =? i) (g_ans g).
Definition piece (g : gate) i : option out :=
  let w := watch_of g in
  match view (streams_of w) i, slot g i with
  | HalfRemote, Some (_, (fs, b)) =>
      match skim (reply_of Server i (w_seen w)) with
      | [] => Some (heading (w_out w) (is_nil b) i fs)
      | rp => chunk w i (skipn (length (HFH2Message.body rp)) b) end
  | _, _ => None end.
Definition g_out (g : gate) : option out :=
  match w_due (watch_of g) with
  | x :: _ => Some (due_frame x)
  | [] => first_of (piece g) (rev (seen (streams_of (watch_of g)))) end.

(** ** Moves and events *)
Inductive move :=
| CliWrite (n : nat) | CliRead (n : nat) | CliShow
| GWrite (n : nat) | GRead (n : nat) | GSay | GHear
| GFwd (i : nat) | GUpWrite (n : nat) | GUpRead (n : nat) | GPoll
| GRelay (i n : nat) | GOwn (i st : nat) | GReplace (i n st : nat)
| OServe | OWrite (n : nat) | ORead (n : nat).

(** An interval [a, b) counts octets from the start of the HTTP/1.1
    connection in its direction: for a message written, where its octets
    stand; for a message read, the octets that its reader took. *)
Inductive event :=
| EFwd (i j a b : nat)       (* stream i's request sent upstream as request j *)
| ETake (j a b : nat)        (* the origin read request j *)
| ESaid (j a b : nat)        (* the origin wrote its answer to request j *)
| EGot (n a b : nat)         (* the gateway read its n-th response *)
| ERelay (i n : nat)         (* stream i answered with the n-th response read *)
| EOwn (i : nat)             (* stream i answered by the gateway alone *)
| EReplace (i n : nat).      (* the n-th response read dropped, stream i answered by the gateway *)

(** The next [n] octets of what was [sent] after what [came]. *)
Definition part (n : nat) (came sent : bytes) : option bytes :=
  let v := skipn (length came) sent in if (0 <? n) && (n <=? length v) then Some (firstn n v) else None.
Definition some_of (n : nat) (w : bytes) := (0 <? n) && (n <=? length w).

Definition up_poll (k : cconn) : option cconn :=
  match c_mode k, c_wait k with
  | (MSend | MQuiet), q :: os =>
      match client_says RoleProxy (c_end k) (req_method q) (c_in k) with
      | CRead r z c => Some (RefClient.answer k q os r z c) | _ => None end
  | _, _ => None end.
Definition up_wrote n k := mkCconn (c_all k) (c_in k) (c_end k) (c_sent k) (c_wait k) (c_got k) (c_out k ++ firstn n (c_left k)) (skipn n (c_left k)) (c_mode k).
Definition up_came y k := mkCconn (c_all k ++ y) (c_in k ++ y) EOpen (c_sent k) (c_wait k) (c_got k) (c_out k) (c_left k) (c_mode k).

(** The origin takes one whole request and settles on its answer; it does
    so when the last answer is written, on a connection that stays open. *)
Definition serve (s : sconn) : option (sconn * request * bytes) :=
  match s_write s, s_left s, s_mode s, s_due s, s_pre s with
  | WOpen, [], Reading, false, [] =>
      if s_done s =? length (s_log s) then
        match server_says RefCore.reader (s_end s) (s_in s) with
        | SRead q z cl =>
            if connection_close q cl then None else
            match reply q false with
            | (r, w, CKeep) =>
                Some (mkSconn (s_all s) z (s_end s) (s_log s ++ [HFSeq.Took q]) Reading false (S (s_done s)) (s_said s ++ [[r]]) (s_out s) w WOpen [], q, w)
            | _ => None end
        | _ => None end
      else None
  | _, _, _, _, _ => None end.
Definition o_wrote n s := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s ++ firstn n (s_left s)) (skipn n (s_left s)) (s_write s) (s_pre s).
Definition o_came y s := mkSconn (s_all s ++ y) (s_in s ++ y) EOpen (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s).

Definition set_c y c := Core c (y_g y) (y_o y).
Definition set_dn y k := Core (y_c y) (Gate k (g_up (y_g y)) (g_ans (y_g y))) (y_o y).
Definition set_up y k := Core (y_c y) (Gate (g_dn (y_g y)) k (g_ans (y_g y))) (y_o y).
Definition set_o y s := Core (y_c y) (y_g y) s.
Definition settle_with y i a := Core (y_c y) (Gate (g_dn (y_g y)) (g_up (y_g y)) (g_ans (y_g y) ++ [(i, a)])) (y_o y).

Definition quiet (y : core) : option (core * list event) := Some (y, []).
(** The n-th response read: the request it was read for, and itself. *)
Definition fetched (k : cconn) n : option (request * response) :=
  match nth_error (c_got k) n with
  | Some (j, r) => match nth_error (c_sent k) j with Some q => if 200 <=? rsp_status r then Some (q, r) else None | None => None end
  | None => None end.
Definition whole (g : gate) i : option (list field * bytes) :=
  if RefH2Duo.ended (asked g i) then match XOneView.h2heads (asked g i) with [fs] => Some (fs, HFH2Message.body (asked g i)) | _ => None end else None.

Definition step (m : move) (y : core) : option (core * list event) :=
  let c := y_c y in let g := y_g y in let dn := g_dn g in let k := g_up g in let s := y_o y in
  match m with
  | CliWrite n => match mux_next c with H2Write w => if some_of n w then quiet (set_c y (mux_did c (H2Wrote n))) else None | _ => None end
  | CliRead n => match mux_next c, part n (k_heard (m_link c)) (wr dn) with H2Read, Some x => quiet (set_c y (mux_did c (H2Came x))) | _, _ => None end
  | CliShow => match mux_next c with H2Report _ => quiet (set_c y (mux_shown c)) | _ => None end
  | GWrite n => if some_of n (k_left dn) then quiet (set_dn y (written n dn)) else None
  | GRead n => match part n (k_heard dn) (wr (m_link c)) with Some x => quiet (set_dn y (came_in x dn)) | None => None end
  | GSay => match k_left dn, g_out g with [], Some f => match say Server any (octets_of f) dn with Some dn' => quiet (set_dn y dn') | None => None end | _, _ => None end
  | GHear => match hear Server any dn with RefH2Run.Took dn' => quiet (set_dn y dn') | _ => None end
  | GFwd i =>
      match whole g i with
      | Some (fs, b) =>
          match up_of fs b with
          | Some (u, q) => if ready k then
              let a := length (c_out k ++ c_left k) in Some (set_up y (enqueue k u q), [EFwd i (length (c_sent k)) a (a + length u)]) else None
          | None => None end
      | None => None end
  | GUpWrite n => match c_mode k with
      | MSend | MQuiet => if some_of n (c_left k) then quiet (set_up y (up_wrote n k)) else None | _ => None end
  | GUpRead n => match c_mode k, c_end k, part n (c_all k) (s_out s) with
      | (MSend | MQuiet), EOpen, Some x => quiet (set_up y (up_came x k)) | _, _, _ => None end
  | GPoll => match up_poll k with
      | Some k' => Some (set_up y k', [EGot (length (c_got k)) (length (c_all k) - length (c_in k)) (length (c_all k') - length (c_in k'))]) | None => None end
  | GRelay i n => match slot g i, fetched k n with
      | None, Some (q, r) => match down_of (req_method q) r with Some a => Some (settle_with y i a, [ERelay i n]) | None => None end
      | _, _ => None end
  | GOwn i st => match slot g i, whole g i with
      | None, Some (fs, b) => match up_of fs b with None => Some (settle_with y i (own_of (RefH2App.the (HFUri.B ":method") fs) st), [EOwn i]) | Some _ => None end
      | _, _ => None end
  | GReplace i n st => match slot g i, fetched k n with
      | None, Some (q, r) => match down_of (req_method q) r with None => Some (settle_with y i (own_of (req_method q) st), [EReplace i n]) | Some _ => None end
      | _, _ => None end
  | OServe => match serve s with
      | Some (s', q, w) => Some (set_o y s', [ETake (length (s_log s)) (length (s_all s) - length (s_in s)) (length (s_all s') - length (s_in s'));
                                              ESaid (length (s_log s)) (length (s_out s)) (length (s_out s) + length w)]) | None => None end
  | OWrite n => match s_write s with WOpen => if some_of n (s_left s) then quiet (set_o y (o_wrote n s)) else None | _ => None end
  | ORead n => match s_write s, s_end s, part n (s_all s) (c_out k) with WOpen, EOpen, Some x => quiet (set_o y (o_came x s)) | _, _, _ => None end
  end.

Definition gate_link : option link := say Server any (octets_of (settings_frame Server)) (blank_link Server true).
Definition start (jobs : list job) : option core :=
  match mux_client jobs, gate_link with Some c, Some k => Some (Core c (Gate k cfresh []) sfresh) | _, _ => None end.

Inductive Exec (jobs : list job) : list event -> core -> Prop :=
| X_start y : start jobs = Some y -> Exec jobs [] y
| X_step t y m y' es : Exec jobs t y -> step m y = Some (y', es) -> Exec jobs (t ++ es) y'.

Fixpoint moves (ms : list move) (t : list event) (y : core) : option (list event * core) :=
  match ms with [] => Some (t, y) | m :: ms => match step m y with Some (y', es) => moves ms (t ++ es) y' | None => None end end.
Definition plays (jobs : list job) (ms : list move) : option (list event * core) := match start jobs with Some y => moves ms [] y | None => None end.
Theorem plays_exec jobs ms t y : plays jobs ms = Some (t, y) -> Exec jobs t y.
Proof.
  unfold plays. destruct (start jobs) as [y0|] eqn:S; [|discriminate]. pose proof (X_start _ _ S) as X. revert X. generalize (@nil event) as t0. generalize y0 as z. clear S y0.
  induction ms as [|m ms IH]; intros z t0 X E; cbn [moves] in E; [injection E as <- <-; exact X|].
  destruct (step m z) as [[z' es]|] eqn:S; [|discriminate]. exact (IH _ _ (X_step _ _ _ _ _ _ X S) E).
Qed.

(** Take the cases of [step] apart. *)
Ltac stepped H := unfold step, quiet in H; cbv zeta in H;
  repeat match type of H with
  | match ?x with _ => _ end = Some _ => let E := fresh "E" in destruct x eqn:E; try discriminate H
  | Some _ = Some _ => injection H as <- <-
  end;
  repeat match goal with E : ?p = (_, _) |- _ => is_var p; subst p end.

(** ** Parts of octets *)
Lemma some_ok n w : some_of n w = true -> 0 < n <= length w.
Proof. unfold some_of. rewrite andb_true_iff, Nat.ltb_lt, Nat.leb_le. tauto. Qed.
Lemma part_ok n came sent x : part n came sent = Some x -> Begins came sent -> Begins (came ++ x) sent /\ x <> [].
Proof.
  unfold part. intros E (b & ->). rewrite skipn_app, skipn_all, Nat.sub_diag in E. cbn [Datatypes.app skipn] in E.
  destruct (_ && _) eqn:G; [|discriminate]. injection E as <-. apply (some_ok n b) in G as [G1 G2]. split.
  - exists (skipn n b). now rewrite <- app_assoc, firstn_skipn.
  - intros N. apply (f_equal (@length _)) in N. rewrite length_firstn in N. cbn in N. lia.
Qed.

(** ** The HTTP/1.1 hop *)
Lemma up_of_ok fs b u q : up_of fs b = Some (u, q) -> exists c, ReqOctets strict u q c.
Proof.
  unfold up_of. destruct (H2Msg.accept _ _ _ _) as [p|]; [|discriminate]. destruct (RefBridge.collect23 p) as [r|]; [|discriminate].
  destruct (RefBridge.to1 false r) as [v|] eqn:T; [|discriminate]. intros [= <- <-]. exact (proj2 (RefBridge.to1_sound _ _ _ T)).
Qed.
Lemma up_poll_step k k' : up_poll k = Some k' -> KStep RefRelay.upc k k' /\ exists r, c_got k' = c_got k ++ [(c_owner k, r)] /\ c_sent k' = c_sent k /\ c_all k' = c_all k /\ c_out k' = c_out k /\ c_left k' = c_left k.
Proof.
  unfold up_poll. intros H. assert (R : reads k) by (unfold reads; destruct (c_mode k); auto; discriminate).
  assert (H' : match c_wait k with q :: os => match client_says RoleProxy (c_end k) (req_method q) (c_in k) with CRead r z c => Some (RefClient.answer k q os r z c) | _ => None end | [] => None end = Some k')
    by (destruct (c_mode k); (exact H || discriminate H)).
  clear H. destruct (c_wait k) as [|q os] eqn:W; [discriminate|]. pose proof (client_says_ok RoleProxy (c_end k) (req_method q) (c_in k)) as S.
  destruct (client_says _ _ _ _) as [r z c| | | |]; try discriminate. injection H' as <-. split; [|exists r; auto 6].
  unfold RefClient.answer. destruct (is_final q r) eqn:F; [exact (K_final RefRelay.upc k q os r z c R W S F)|]. rewrite W. rewrite <- W. exact (K_interim RefRelay.upc k q os r z c R W S F).
Qed.
Lemma up_poll_end k k' : up_poll k = Some k' -> c_end k' = c_end k.
Proof.
  unfold up_poll. destruct (c_mode k), (c_wait k) as [|q os]; try discriminate; destruct (client_says _ _ _ _); try discriminate; intros [= <-]; reflexivity.
Qed.
Lemma serve_run s s' q w : serve s = Some (s', q, w) -> SRun RefLife.origin s s' /\ s_all s' = s_all s /\ s_end s' = s_end s /\ s_out s' = s_out s /\ s_left s = [] /\ s_left s' = w /\ s_log s' = s_log s ++ [HFSeq.Took q].
Proof.
  destruct s as [a x e l m d n g o v wm p]. unfold serve. cbn [s_write s_left s_mode s_due s_pre s_done s_log s_end s_in s_all s_said s_out].
  destruct wm; try discriminate. destruct v; [|discriminate]. destruct m; try discriminate. destruct d; [discriminate|]. destruct p; [|discriminate].
  destruct (Nat.eqb_spec n (length l)) as [->|]; [|discriminate]. destruct (server_says _ _ _) as [q0 z c| | |] eqn:E; try discriminate.
  destruct (connection_close q0 c) eqn:C; [discriminate|]. destruct (reply q0 false) as [[r w0] k0] eqn:A. destruct k0; try discriminate. intros [= <- <- <-].
  split; [|cbn; auto 9]. pose proof (reply_good _ _ _ _ _ A) as [W G].
  assert (R : Req lenient_req x q0 z false).
  { pose proof (server_says_ok no_limits RefCore.reader e x eq_refl eq_refl) as H. rewrite E in H. apply safer_read in H. rewrite C in H. inversion H; assumption. }
  eapply SR_step; [eapply SR_step; [constructor|exact (take_step a x e l g o None q0 z false (or_introl eq_refl) R)]|].
  exact (W_answer RefLife.origin (RefLife.taken a z e l g o None q0 false) (HFSeq.Took q0) [r] w0 CKeep false eq_refl eq_refl (idx l _) (group_ok None _ _ _ _ W)
    ltac:(discriminate) ltac:(discriminate) (fun D _ => D) ltac:(intros _ X; discriminate X) ltac:(discriminate) ltac:(discriminate)).
Qed.

Lemma serve_more s s' q w : serve s = Some (s', q, w) -> exists r, s_said s' = s_said s ++ [[r]] /\ exists v, s_in s = v ++ s_in s' /\ ReqOctets lenient_req v q false /\ reply q false = (r, w, CKeep).
Proof.
  destruct s as [a x e l m d n g o v wm p]. unfold serve. cbn [s_write s_left s_mode s_due s_pre s_done s_log s_end s_in s_all s_said s_out].
  destruct wm; try discriminate. destruct v; [|discriminate]. destruct m; try discriminate. destruct d; [discriminate|]. destruct p; [|discriminate].
  destruct (n =? length l); [|discriminate]. destruct (server_says _ _ _) as [q0 z c| | |] eqn:E; try discriminate.
  destruct (connection_close q0 c) eqn:C; [discriminate|]. destruct (reply q0 false) as [[r w0] k0] eqn:A. destruct k0; try discriminate. intros [= <- <- <-].
  exists r. split; [reflexivity|]. pose proof (server_says_ok no_limits RefCore.reader e x eq_refl eq_refl) as H. rewrite E in H. apply safer_read in H. rewrite C in H.
  destruct (server_reads _ _ _ _ _ _ _ H) as (y & Y & O). exists y. auto.
Qed.

(** One move of the system is a run of HF's machine on the HTTP/1.1
    connection: both ends' own steps, in the order of the moves. *)
Lemma client_move y k : JRun RefRelay.upc RefLife.origin jfresh (g_up (y_g y), y_o y) -> KStep RefRelay.upc (g_up (y_g y)) k ->
  Begins (c_all k) (s_out (y_o y)) -> c_end k = c_end (g_up (y_g y)) -> JRun RefRelay.upc RefLife.origin jfresh (k, y_o y).
Proof. intros J S B E. eapply JR_step; [exact J|]. apply J_client; [exact S|exact B|]. rewrite E. apply fin_same. Qed.
Lemma origin_move y s : JRun RefRelay.upc RefLife.origin jfresh (g_up (y_g y), y_o y) -> SRun RefLife.origin (y_o y) s ->
  Begins (s_all s) (c_out (g_up (y_g y))) -> s_end s = s_end (y_o y) -> JRun RefRelay.upc RefLife.origin jfresh (g_up (y_g y), s).
Proof. intros J S B E. eapply jrun_trans; [exact J|]. apply lift_server; [exact S|exact B|]. rewrite E. apply fin_same. Qed.
Theorem step_h1 m y y' es : step m y = Some (y', es) -> JRun RefRelay.upc RefLife.origin jfresh (g_up (y_g y), y_o y) ->
  JRun RefRelay.upc RefLife.origin jfresh (g_up (y_g y'), y_o y').
Proof.
  intros H J. pose proof (conn_ends _ _ _ _ J) as (_ & _ & Bu & Bd).
  destruct m as [n|n| |n|n| | |i|n|n| |i n|i st|i n st| |n|n];
    try (stepped H; cbn [set_c set_dn settle_with y_g y_o g_up]; exact J).
  - (* a request sent *)
    stepped H. cbn [set_up y_g y_o g_up]. apply client_move; [exact J| |exact Bd|reflexivity].
    match goal with E : up_of _ _ = Some _ |- _ => destruct (up_of_ok _ _ _ _ E) as (c & R) end.
    match goal with E : ready _ = true |- _ => revert E end. unfold ready, enqueue.
    destruct (c_mode _) eqn:M; try discriminate. destruct (c_left _) eqn:L; [|discriminate]. destruct (c_end _) eqn:Q; try discriminate. intros V.
    rewrite <- Q. eapply HFClientConn.K_start; [exact M|exact L|exact Q|exact R|intros X; discriminate X|].
    intros W. rewrite W in V. destruct (c_in _); [reflexivity|discriminate].
  - (* octets written *)
    assert (S : reads (g_up (y_g y)) /\ some_of n (c_left (g_up (y_g y))) = true /\ y' = set_up y (up_wrote n (g_up (y_g y))))
      by (stepped H; unfold reads; auto).
    destruct S as (R & S & ->). cbn [set_up y_g y_o g_up]. apply client_move; [exact J| |exact Bd|reflexivity].
    unfold up_wrote. apply K_write; [exact R|symmetry; apply firstn_skipn].
  - (* octets read *)
    assert (S : exists x, reads (g_up (y_g y)) /\ c_end (g_up (y_g y)) = EOpen /\ part n (c_all (g_up (y_g y))) (s_out (y_o y)) = Some x /\ y' = set_up y (up_came x (g_up (y_g y))))
      by (stepped H; unfold reads; eauto 8).
    destruct S as (x & R & Q & S & ->). cbn [set_up y_g y_o g_up]. apply part_ok in S as [S _]; [|exact Bd].
    apply client_move; [exact J| |exact S|symmetry; exact Q].
    unfold up_came. apply K_arrive; [exact Q|]. destruct R as [R|R]; rewrite R; discriminate.
  - (* a response read *)
    stepped H. match goal with E : up_poll _ = Some _ |- _ => pose proof (up_poll_step _ _ E) as (S & r & _ & _ & A & _); pose proof (up_poll_end _ _ E) as Ce end.
    cbn [set_up y_g y_o g_up]. apply client_move; [exact J|exact S|now rewrite A|].
    exact Ce.
  - (* the origin takes a request and answers *)
    stepped H. match goal with E : serve _ = Some _ |- _ => destruct (serve_run _ _ _ _ E) as (S & A & Q & _) end.
    cbn [set_o y_g y_o]. apply origin_move; [exact J|exact S|now rewrite A|exact Q].
  - (* octets written *)
    stepped H. cbn [set_o y_g y_o]. apply origin_move; [exact J| |exact Bu|reflexivity].
    eapply SR_step; [constructor|]. unfold o_wrote. apply W_write; [symmetry; apply firstn_skipn|auto].
  - (* octets read *)
    stepped H. cbn [set_o y_g y_o]. match goal with E : part _ _ _ = Some _ |- _ => apply part_ok in E as [B _]; [|exact Bu] end.
    apply origin_move; [exact J| |exact B|symmetry; assumption].
    eapply SR_step; [constructor|]. unfold o_came. apply W_arrive; [assumption|congruence].
Qed.
Theorem exec_h1 jobs t y : Exec jobs t y -> JRun RefRelay.upc RefLife.origin jfresh (g_up (y_g y), y_o y).
Proof.
  induction 1 as [y S|t y m y' es _ IH S]; [|exact (step_h1 _ _ _ _ S IH)].
  unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link; [|discriminate]. injection S as <-. constructor.
Qed.

(** ** The HTTP/2 hop *)
Record hop2 (jobs : list job) (y : core) : Prop := {
  h2_client : exists m0 t, mux_client jobs = Some m0 /\ runs m0 t (y_c y);
  h2_gate : linked Server any (g_dn (y_g y));
  h2_wrote : exists v, k_said (g_dn (y_g y)) = v ++ k_left (g_dn (y_g y));
  h2_up : Begins (k_heard (g_dn (y_g y))) (wr (m_link (y_c y)));
  h2_down : Begins (k_heard (m_link (y_c y))) (wr (g_dn (y_g y))) }.
Lemma wr_eq k v : k_said k = v ++ k_left k -> wr k = v.
Proof. unfold wr. intros E. rewrite E at 2. rewrite E, length_app, Nat.add_sub. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r. Qed.
Lemma runs_wr m0 t m : opened m0 -> runs m0 t m -> wr (m_link m) = wrote t /\ k_heard (m_link m) = came t.
Proof. intros O R. destruct (runs_held _ _ _ O R) as [_ A B]. split; [apply wr_eq; now symmetry|now symmetry]. Qed.
Lemma written_wr n k v : k_said k = v ++ k_left k -> k_said (written n k) = (v ++ firstn n (k_left k)) ++ k_left (written n k).
Proof. intros E. cbn [written k_said k_left]. rewrite <- app_assoc, firstn_skipn. exact E. Qed.

Theorem exec_h2 jobs t y : Exec jobs t y -> hop2 jobs y.
Proof.
  induction 1 as [y S|t y m y' es _ [(m0 & a & M & R) G (v & V) U D] S].
  - unfold start in S. destruct (mux_client jobs) as [c|] eqn:M; [|discriminate]. destruct gate_link as [k|] eqn:K; [|discriminate]. injection S as <-.
    unfold gate_link in K. destruct (say_linked _ _ _ _ _ (blank_linked Server any) K) as (L & H & A & B).
    assert (O : opened c) by (right; eauto). destruct (runs_wr c [] c O (R_open _)) as [_ W].
    constructor; cbn [y_g y_c g_dn]; [exists c, []; split; [exact M|constructor]|exact L| | |].
    + exists []. rewrite A, B. reflexivity.
    + rewrite H. exists (wr (m_link c)). reflexivity.
    + rewrite W. exists (wr k). reflexivity.
  - assert (O : opened m0) by (right; eauto). destruct (runs_wr _ _ _ O R) as [Wc Hc]. pose proof (wr_eq _ _ V) as Wg.
    assert (Cl : forall a' c', runs m0 a' c' -> Begins (wrote a) (wrote a') -> Begins (came a') (wr (g_dn (y_g y))) -> hop2 jobs (set_c y c')).
    { intros a' c' R' B1 B2. destruct (runs_wr _ _ _ O R') as [W' H']. constructor; cbn [set_c y_g y_c]; [eauto|exact G|eauto| |now rewrite H'].
      rewrite W'. eapply begins_trans; [exact U|]. now rewrite Wc. }
    assert (St : forall k, hop2 jobs y -> hop2 jobs (set_up y k)) by (intros k [X1 X2 X3 X4 X5]; constructor; assumption).
    assert (So : forall s, hop2 jobs y -> hop2 jobs (set_o y s)) by (intros s [X1 X2 X3 X4 X5]; constructor; assumption).
    assert (Sa : forall i x, hop2 jobs y -> hop2 jobs (settle_with y i x)) by (intros i x [X1 X2 X3 X4 X5]; constructor; assumption).
    assert (Y : hop2 jobs y) by (constructor; eauto).
    assert (Dn : forall k w, linked Server any k -> k_said k = w ++ k_left k -> Begins (k_heard k) (wr (m_link (y_c y))) -> Begins v w -> hop2 jobs (set_dn y k)).
    { intros k w L W B1 B2. constructor; cbn [set_dn y_g y_c g_dn]; [eauto|exact L|eauto|exact B1|]. rewrite (wr_eq _ _ W). eapply begins_trans; [exact D|]. now rewrite Wg. }
    assert (Rf : forall x : bytes, Begins x x) by (intros x; exists []; now rewrite app_nil_r).
    destruct m as [n|n| |n|n| | |i|n|n| |i n|i st|i n st| |n|n];
      try (stepped S; first [apply St|apply So|apply Sa]; exact Y).
    + stepped S. match goal with E : mux_next _ = H2Write _, F : some_of _ _ = true |- _ => apply some_ok in F as [_ F]; pose proof (R_write _ _ _ _ n R E F) as R' end.
      apply (Cl _ _ R'); unfold wrote, came; rewrite flat_map_app.
      * eexists; reflexivity.
      * cbn [flat_map]. rewrite app_nil_r. change (flat_map _ a) with (came a). now rewrite <- Hc.
    + stepped S. match goal with E : mux_next _ = H2Read, F : part _ _ _ = Some ?x |- _ => destruct (part_ok _ _ _ _ F D) as [F1 _]; pose proof (R_read _ _ _ x R E) as R' end.
      apply (Cl _ _ R'); unfold wrote, came; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r.
      * apply Rf.
      * change (flat_map _ a) with (came a). now rewrite <- Hc.
    + stepped S. match goal with E : mux_next _ = H2Report _ |- _ => pose proof (R_show _ _ _ _ R E) as R' end.
      apply (Cl _ _ R'); unfold wrote, came; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r.
      * apply Rf.
      * change (flat_map _ a) with (came a). now rewrite <- Hc.
    + stepped S. eapply (Dn _ _ (written_linked _ _ n _ G) (written_wr n _ _ V)); [exact U|eexists; reflexivity].
    + stepped S. match goal with F : part _ _ _ = Some ?x |- _ => destruct (part_ok _ _ _ _ F U) as [F1 _]; apply (Dn _ v (came_linked _ _ x _ G)) end; [exact V|exact F1|apply Rf].
    + stepped S. match goal with F : say _ _ _ _ = Some _ |- _ => destruct (say_linked _ _ _ _ _ G F) as (L & H1 & H2 & H3) end.
      apply (Dn _ v L); [rewrite H2, H3, V, E, <- app_assoc; reflexivity|now rewrite H1|apply Rf].
    + stepped S. match goal with F : hear _ _ _ = _ |- _ => destruct (hear_linked _ _ _ _ G F) as (L & H1 & H2 & H3) end.
      apply (Dn _ v L); [now rewrite H2, H3|now rewrite H1|apply Rf].
Qed.

(** ** A whole request stays as it is
    Once the peer has ended its side of a stream, nothing more is read on
    it: what the gateway converts is the request, not a part of it. *)
Definition done_in (s : state) := s = HalfRemote \/ s = HFH2Push.Closed.
Definition in_of i os := project i (half Remote os).
Lemma in_of_app i a b : in_of i (a ++ b) = in_of i a ++ in_of i b.
Proof. unfold in_of, half. rewrite flat_map_app. unfold project. apply flat_map_app. Qed.
Lemma in_of_one i o : in_of i [o] <> [] -> exists e, o = Frame Remote i e /\ e <> Management.
Proof.
  unfold in_of, half. cbn [flat_map]. rewrite app_nil_r. destruct o as [[] j e|? ? ?|?|? ? ?]; try (intros N; now destruct N).
  unfold project. cbn [flat_map]. unfold for_stream. cbn [fst snd]. rewrite app_nil_r. destruct (Nat.eqb_spec i j) as [<-|]; [|intros N; now destruct N].
  destruct e; intros N; try (now destruct N); eexists; (split; [reflexivity|discriminate]).
Qed.
Lemma go_done who s o t i : go who s o = Some t -> done_in (view (streams s) i) -> done_in (view (streams t) i) /\ in_of i [o] = [].
Proof.
  intros G D.
  assert (K : forall d j op n, book_move who d j op (streams s) = Some n -> done_in (view n i) /\ (j = i -> d = Remote -> op = Priority \/ op = Update \/ op = Reset)).
  { intros d j op n B. apply moved_view in B as (u & A & V & O). destruct (Nat.eq_dec j i) as [->|N].
    - rewrite V. destruct D as [D|D]; rewrite D in A; unfold done_in; destruct op as [[]|[]| | | |], d; cbn [advance HFH2State.ending] in A; try discriminate A; try (destruct (initiator who _); discriminate A); injection A as <-; split; auto; intros _ X; discriminate X.
    - split; [|intros E; now destruct N]. rewrite O; [exact D|congruence|]. destruct D as [D|D]; rewrite D; discriminate. }
  destruct o as [d j e|d j op|g|]; cbn [go] in G; try discriminate.
  - destruct (message_op e) as [op|] eqn:M; [|discriminate]. destruct (_ && _); [discriminate|]. destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G as <-.
    destruct (K _ _ _ _ B) as [K1 K2]. split; [exact K1|]. destruct (in_of i [Frame d j e]) eqn:Q; [reflexivity|]. exfalso.
    destruct (in_of_one i (Frame d j e)) as (e' & [= -> -> ->] & _); [rewrite Q; discriminate|]. destruct e' as [[|] ?|? ? ?|]; try discriminate M; injection M as <-; destruct (K2 eq_refl eq_refl) as [X|[X|X]]; discriminate X.
  - split; [|reflexivity]. assert (G' : option_map (advance_book s) (book_move who d j op (streams s)) = Some t) by (destruct op; try discriminate; try exact G; destruct d; [discriminate|exact G]).
    destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G' as <-. exact (proj1 (K _ _ _ _ B)).
  - split; [|reflexivity]. destruct (_ && _); [|discriminate]. injection G as <-. exact D.
Qed.
Lemma goes_done who i : forall os s t, goes who s os = Some t -> done_in (view (streams s) i) -> done_in (view (streams t) i) /\ in_of i os = [].
Proof.
  induction os as [|o os IH]; intros s t G D; cbn [goes] in G; [injection G as <-; auto|]. destruct (go who s o) as [u|] eqn:E; [|discriminate].
  destruct (go_done _ _ _ _ _ E D) as [D1 N1]. destruct (IH _ _ G D1) as [D2 N2]. split; [exact D2|]. change (o :: os) with ([o] ++ os). now rewrite in_of_app, N1, N2.
Qed.
Lemma in_of_here i e : in_of i [Frame Remote i e] = match e with HFH2Frames.Fields (HFH2Frames.Headers f) fs => [HFH2Frames.Head f fs] | Payload f d _ => [HFH2Frames.Chunk f d] | _ => [] end.
Proof. unfold in_of, half, project. cbn. unfold for_stream. cbn. rewrite Nat.eqb_refl. destruct e as [[f|p] fs|f d n|]; reflexivity. Qed.
Lemma go_ends s o t i : go Server s o = Some t -> RefH2Duo.ended (in_of i [o]) = true -> done_in (view (streams t) i).
Proof.
  intros G E. destruct (in_of_one i o) as (e & -> & _); [intros X; rewrite X in E; discriminate|].
  cbn [go] in G. destruct (message_op e) as [op|] eqn:M; [|discriminate]. destruct (_ && _); [discriminate|]. destruct (book_move _ _ _ _ _) as [n|] eqn:B; [|discriminate]. injection G as <-.
  apply moved_view in B as (u & A & V & _). cbn [advance_book streams]. rewrite V. revert E. rewrite in_of_here.
  destruct e as [[f|?] ?|f ? ?|]; try discriminate M; injection M as <-; cbn; rewrite orb_false_r; intros ->; unfold done_in;
    destruct (view (streams s) i); cbn in A; try discriminate A; injection A as <-; auto.
Qed.
Theorem goes_ended i : forall os s t, goes Server s os = Some t -> RefH2Duo.ended (in_of i os) = true -> done_in (view (streams t) i).
Proof.
  induction os as [|o os IH]; intros s t G E; [discriminate|]. cbn [goes] in G. destruct (go Server s o) as [u|] eqn:Q; [|discriminate].
  change (o :: os) with ([o] ++ os) in E. rewrite in_of_app, RefH2Duo.ended_app in E. apply orb_true_iff in E as [E|E]; [|eauto].
  exact (proj1 (goes_done _ _ _ _ _ G (go_ends _ _ _ _ Q E))).
Qed.
Lemma linked_goes app k : linked Server app k -> goes Server HFH2AuditSession.start (w_seen (k_watch k)) = Some (w_snap (k_watch k)).
Proof. intros [(l & K & _)]. exact (kept_goes _ _ _ _ K). Qed.

(** The gateway's record of a request only grows, and not once it is whole. *)
Lemma say_seen app fuel : forall x w v, say_frames fuel Server app x w = Some v -> exists os, w_seen v = w_seen w ++ os.
Proof.
  induction fuel as [|n IH]; intros x w v H; destruct x; cbn [say_frames] in H; try discriminate; try (injection H as <-; exists []; now rewrite app_nil_r).
  destruct (HFH2Envelope.extract _ _) as [| |h pl rest]; try discriminate. destruct (tidy _); [|discriminate]. destruct (observe _ _ _ _ _ _) as [u|] eqn:O; [|discriminate].
  apply observed in O. destruct (pa_frame _ _ _ _ _ _ _ O) as (_ & _ & _ & os & _ & _ & _ & _ & E & _). destruct (IH _ _ _ H) as [os' E']. exists (os ++ os'). now rewrite E', E, app_assoc.
Qed.
Lemma hear_seen app k k' : hear Server app k = RefH2Run.Took k' -> exists os, w_seen (k_watch k') = w_seen (k_watch k) ++ os.
Proof.
  unfold hear. destruct (k_magic k).
  - destruct (expect _ _ _) as [| |[] z]; try discriminate. intros [= <-]. exists []. now rewrite app_nil_r.
  - destruct (HFH2Envelope.extract _ _) as [| |h pl rest]; try discriminate. destruct (observe _ _ _ _ _ _) as [u|] eqn:O; [|discriminate]. intros [= <-].
    apply observed in O. destruct (pa_frame _ _ _ _ _ _ _ O) as (_ & _ & _ & os & _ & _ & _ & _ & E & _). exists os. exact E.
Qed.
Lemma step_seen m y y' es : step m y = Some (y', es) -> exists os, w_seen (watch_of (y_g y')) = w_seen (watch_of (y_g y)) ++ os.
Proof.
  intros S. assert (N : exists os, w_seen (watch_of (y_g y)) = w_seen (watch_of (y_g y)) ++ os) by (exists []; now rewrite app_nil_r).
  destruct m; stepped S; try exact N.
  - match goal with F : say _ _ _ _ = Some _ |- _ => unfold say in F; destruct (say_frames _ _ _ _ _) eqn:Q; [|discriminate]; injection F as <-; exact (say_seen _ _ _ _ _ Q) end.
  - match goal with F : hear _ _ _ = _ |- _ => exact (hear_seen _ _ _ F) end.
Qed.
Lemma whole_stays jobs t y m y' es i x : Exec jobs t y -> step m y = Some (y', es) -> whole (y_g y) i = Some x -> whole (y_g y') i = Some x.
Proof.
  intros X S W. destruct (step_seen _ _ _ _ S) as [os E]. pose proof (linked_goes _ _ (h2_gate _ _ (exec_h2 _ _ _ X))) as G. pose proof (linked_goes _ _ (h2_gate _ _ (exec_h2 _ _ _ (X_step _ _ _ _ _ _ X S)))) as G'.
  fold (watch_of (y_g y)) in G. fold (watch_of (y_g y')) in G'. rewrite E, goes_app, G in G'.
  assert (A : asked (y_g y') i = asked (y_g y) i).
  { unfold whole in W. destruct (RefH2Duo.ended _) eqn:Q; [|discriminate]. unfold asked, request_of in *. cbn [asking] in *. rewrite E. fold (in_of i (w_seen (watch_of (y_g y)) ++ os)). rewrite in_of_app.
    rewrite (proj2 (goes_done _ i _ _ _ G' (goes_ended _ _ _ _ G Q))). apply app_nil_r. }
  unfold whole in *. now rewrite A.
Qed.

(** Nothing is said on stream 0. *)
Lemma goes_frame who i e : forall os s u, goes who s os = Some u -> In (i, e) (half HFH2State.Remote os) -> i <> 0.
Proof.
  induction os as [|o os IH]; intros s u G I; [destruct I|]. cbn [goes] in G. destruct (go who s o) as [v|] eqn:Q; [|discriminate].
  change (o :: os) with ([o] ++ os) in I. unfold half in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [|exact (IH _ _ G I)].
  destruct o as [[] j e'|? ? ?|?|? ? ?]; cbn in I; try contradiction. destruct I as [I|[]]. injection I as -> ->.
  cbn [go] in Q. destruct (message_op e) as [op|]; [|discriminate]. destruct (_ && _); [discriminate|]. unfold book_move in Q. destruct (HFH2State.advance _ _ _ _); [|discriminate].
  intros ->. cbn in Q. discriminate.
Qed.

(** ** The HTTP/1.1 hop and the decisions, whatever the HTTP/2 hop does
    What follows does not look at how the HTTP/2 connection got to where it
    is.  It asks two things of a move: a request that the gateway has whole
    stays as it is, and no request stands on stream 0.  [Reach] has the
    moves of [step] and, besides, any change of the HTTP/2 hop alone.
    [Exec] is the case where every move is one of [step]
    ([exec_reach]); a system in which the HTTP/2 hop does more is
    another. *)
Definition keeps_whole (y y' : core) := forall i x, whole (y_g y) i = Some x -> whole (y_g y') i = Some x.
Definition no_zero (y : core) := whole (y_g y) 0 = None.
Inductive Reach (jobs : list job) : list event -> core -> Prop :=
| Re_start y : start jobs = Some y -> Reach jobs [] y
| Re_step t y m y' es : Reach jobs t y -> step m y = Some (y', es) -> keeps_whole y y' -> no_zero y' -> Reach jobs (t ++ es) y'
| Re_h2 t y c dn : Reach jobs t y -> let y' := Core c (Gate dn (g_up (y_g y)) (g_ans (y_g y))) (y_o y) in keeps_whole y y' -> no_zero y' -> Reach jobs t y'.
Lemma start_whole jobs y i : start jobs = Some y -> whole (y_g y) i = None.
Proof. unfold start. destruct (mux_client jobs); [|discriminate]. destruct gate_link as [k|] eqn:G; [|discriminate]. intros [= <-]. vm_compute in G. injection G as <-. reflexivity. Qed.
Lemma exec_no_zero jobs t y : Exec jobs t y -> no_zero y.
Proof.
  intros X. unfold no_zero, whole. destruct (RefH2Duo.ended _) eqn:E; [|reflexivity]. exfalso. pose proof (linked_goes _ _ (h2_gate _ _ (exec_h2 _ _ _ X))) as G. fold (watch_of (y_g y)) in G.
  pose proof (goes_ended _ _ _ _ G E) as D. unfold asked, request_of in E. cbn [asking] in E. unfold HFH2Frames.project in E. destruct (flat_map _ _) as [|u z] eqn:Z; [discriminate E|].
  assert (I : In u (u :: z)) by now left. rewrite <- Z in I. apply in_flat_map in I as ([j e] & I & J). unfold HFH2Frames.for_stream in J. cbn [fst snd] in J. destruct (Nat.eqb_spec 0 j) as [<-|]; [|destruct J].
  exact (goes_frame _ _ _ _ _ _ G I eq_refl).
Qed.
Theorem exec_reach jobs t y : Exec jobs t y -> Reach jobs t y.
Proof.
  induction 1 as [y S|t y m y' es X IH S]; [now constructor|]. eapply Re_step; [exact IH|exact S|intros i x; exact (whole_stays _ _ _ _ _ _ _ _ X S)|exact (exec_no_zero _ _ _ (X_step _ _ _ _ _ _ X S))].
Qed.
Coercion exec_reach : Exec >-> Reach.
Theorem reach_h1 jobs t y : Reach jobs t y -> JRun RefRelay.upc RefLife.origin jfresh (g_up (y_g y), y_o y).
Proof.
  induction 1 as [y S|t y m y' es _ IH S _ _|t y c dn _ IH]; [|exact (step_h1 _ _ _ _ S IH)|exact IH].
  unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link; [|discriminate]. injection S as <-. constructor.
Qed.
Lemma reach_no_zero jobs t y : Reach jobs t y -> no_zero y.
Proof. destruct 1; auto. exact (start_whole _ _ _ H). Qed.

(** ** What the events say is true *)
Definition span := (nat * nat)%type.
Definition cut_at (s : span) (x : bytes) := firstn (snd s - fst s) (skipn (fst s) x).
Definition within (s : span) (x : bytes) := fst s <= snd s <= length x.
(** All that one end has decided to write on the HTTP/1.1 connection: the
    octets sent, and after them those that wait to be sent.  A message has
    its interval here from the decision on, before any of it is sent. *)
Definition said_up (k : cconn) := c_out k ++ c_left k.
Definition said_o (s : sconn) := s_out s ++ s_left s.
Definition fwds (t : list event) := flat_map (fun e => match e with EFwd i j a b => [(j, (a, b))] | _ => [] end) t.
Definition takes (t : list event) := flat_map (fun e => match e with ETake j a b => [(j, (a, b))] | _ => [] end) t.
Definition saids (t : list event) := flat_map (fun e => match e with ESaid j a b => [(j, (a, b))] | _ => [] end) t.
Definition gots (t : list event) := flat_map (fun e => match e with EGot n a b => [(n, (a, b))] | _ => [] end) t.
Definition settles (t : list event) := flat_map (fun e => match e with ERelay i _ | EOwn i | EReplace i _ => [i] | _ => [] end) t.
(** Intervals one after another, from [a] to [b]. *)
Fixpoint chain (a : nat) (l : list (nat * span)) (b : nat) : Prop :=
  match l with [] => a = b | (_, (x, y)) :: l => a = x /\ x <= y /\ chain y l b end.

Definition true_of (y : core) (e : event) : Prop :=
  let g := y_g y in let k := g_up g in let s := y_o y in
  match e with
  (** The j-th request sent upstream is the conversion of the whole request
      that the gateway read on stream i, and [a, b) holds its octets. *)
  | EFwd i j a b => within (a, b) (said_up k) /\ exists fs bd q, whole g i = Some (fs, bd) /\
      up_of fs bd = Some (cut_at (a, b) (said_up k), q) /\ nth_error (c_sent k) j = Some q
  (** The origin's j-th take, from the octets [a, b) that it has read. *)
  | ETake j a b => within (a, b) (s_all s) /\ exists q, nth_error (s_log s) j = Some (HFSeq.Took q) /\ ReqOctets lenient_req (cut_at (a, b) (s_all s)) q false
  (** The origin's answer to its j-th take, and the octets of it. *)
  | ESaid j a b => within (a, b) (said_o s) /\ exists q r, nth_error (s_log s) j = Some (HFSeq.Took q) /\ nth_error (s_said s) j = Some [r] /\
      reply q false = (r, cut_at (a, b) (said_o s), CKeep)
  (** The n-th response read upstream, read for request j. *)
  | EGot n a b => within (a, b) (c_all k) /\ exists j q r c, nth_error (c_got k) n = Some (j, r) /\ nth_error (c_sent k) j = Some q /\ RspOctets rlenient (req_method q) (cut_at (a, b) (c_all k)) r c
  (** The answer settled on stream i is the conversion of the n-th
      response read upstream, a final one; or that response has no
      conversion and the answer is the gateway's own; or the request has
      none. *)
  | ERelay i n => exists q r a, fetched k n = Some (q, r) /\ down_of (req_method q) r = Some a /\ slot g i = Some (i, a)
  | EReplace i n => exists q r st, fetched k n = Some (q, r) /\ down_of (req_method q) r = None /\ slot g i = Some (i, own_of (req_method q) st)
  | EOwn i => exists fs bd st, whole g i = Some (fs, bd) /\ up_of fs bd = None /\ slot g i = Some (i, own_of (RefH2App.the (HFUri.B ":method") fs) st)
  end.
Record Facts (t : list event) (y : core) : Prop := {
  fa_true : forall e, In e t -> true_of y e;
  (** No request upstream, no take, no answer, no response read and no
      settled stream without its event, each once and in order; the
      intervals of each kind follow one another without a gap. *)
  fa_fwds : map fst (fwds t) = seq 0 (length (c_sent (g_up (y_g y)))) /\ chain 0 (fwds t) (length (said_up (g_up (y_g y))));
  fa_takes : map fst (takes t) = seq 0 (length (s_log (y_o y))) /\ chain 0 (takes t) (length (s_all (y_o y)) - length (s_in (y_o y)));
  fa_saids : map fst (saids t) = seq 0 (length (s_said (y_o y))) /\ chain 0 (saids t) (length (said_o (y_o y)));
  fa_gots : map fst (gots t) = seq 0 (length (c_got (g_up (y_g y)))) /\ chain 0 (gots t) (length (c_all (g_up (y_g y))) - length (c_in (g_up (y_g y))));
  fa_settles : settles t = map fst (g_ans (y_g y));
  fa_once : NoDup (settles t) }.

(** *** Everything only grows *)
Definition longer {A} (l l' : list A) := exists z, l' = l ++ z.
Lemma longer_refl {A} (l : list A) : longer l l.
Proof. exists []. now rewrite app_nil_r. Qed.
Lemma longer_snoc {A} (l z : list A) : longer l (l ++ z).
Proof. now exists z. Qed.
Lemma longer_nth {A} (l l' : list A) n x : longer l l' -> nth_error l n = Some x -> nth_error l' n = Some x.
Proof. intros (z & ->) N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Lemma longer_cut s (l l' : bytes) : longer l l' -> within s l -> within s l' /\ cut_at s l' = cut_at s l.
Proof.
  destruct s as [a b]. intros (z & ->) [H1 H2]. unfold within, cut_at in *. cbn [fst snd] in *. split; [rewrite length_app; lia|].
  rewrite skipn_app, firstn_app. replace (b - a - length (skipn a l)) with 0 by (rewrite length_skipn; lia). cbn [firstn]. apply app_nil_r.
Qed.
Record grows (y y' : core) : Prop := {
  gr_whole : forall i x, whole (y_g y) i = Some x -> whole (y_g y') i = Some x;
  gr_up : longer (said_up (g_up (y_g y))) (said_up (g_up (y_g y')));
  gr_sent : longer (c_sent (g_up (y_g y))) (c_sent (g_up (y_g y')));
  gr_got : longer (c_got (g_up (y_g y))) (c_got (g_up (y_g y')));
  gr_all : longer (c_all (g_up (y_g y))) (c_all (g_up (y_g y')));
  gr_ans : longer (g_ans (y_g y)) (g_ans (y_g y'));
  gr_log : longer (s_log (y_o y)) (s_log (y_o y'));
  gr_said : longer (s_said (y_o y)) (s_said (y_o y'));
  gr_oall : longer (s_all (y_o y)) (s_all (y_o y'));
  gr_o : longer (said_o (y_o y)) (said_o (y_o y')) }.
Lemma fetched_grows y y' n x : grows y y' -> fetched (g_up (y_g y)) n = Some x -> fetched (g_up (y_g y')) n = Some x.
Proof.
  intros G. unfold fetched. destruct (nth_error (c_got (g_up (y_g y))) n) as [[j r]|] eqn:N; [|discriminate]. rewrite (longer_nth _ _ _ _ (gr_got _ _ G) N).
  destruct (nth_error (c_sent (g_up (y_g y))) j) as [q|] eqn:M; [|discriminate]. now rewrite (longer_nth _ _ _ _ (gr_sent _ _ G) M).
Qed.
Lemma find_more {A} (f : A -> bool) l z : find f (l ++ z) = match find f l with Some x => Some x | None => find f z end.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn. now destruct (f x). Qed.
Lemma slot_grows y y' i x : grows y y' -> slot (y_g y) i = Some x -> slot (y_g y') i = Some x.
Proof. intros G. unfold slot. destruct (gr_ans _ _ G) as (z & ->). rewrite find_more. now intros ->. Qed.
Lemma true_grows y y' e : grows y y' -> true_of y e -> true_of y' e.
Proof.
  intros G. destruct e as [i j a b|j a b|j a b|n a b|i n|i|i n]; cbn [true_of].
  - intros (W & fs & bd & q & A & B & C). destruct (longer_cut _ _ _ (gr_up _ _ G) W) as [W' E]. split; [exact W'|]. exists fs, bd, q. rewrite E.
    split; [exact (gr_whole _ _ G _ _ A)|split; [exact B|exact (longer_nth _ _ _ _ (gr_sent _ _ G) C)]].
  - intros (W & q & A & B). destruct (longer_cut _ _ _ (gr_oall _ _ G) W) as [W' E]. split; [exact W'|]. exists q. rewrite E. split; [exact (longer_nth _ _ _ _ (gr_log _ _ G) A)|exact B].
  - intros (W & q & r & A & B & C). destruct (longer_cut _ _ _ (gr_o _ _ G) W) as [W' E]. split; [exact W'|]. exists q, r. rewrite E.
    split; [exact (longer_nth _ _ _ _ (gr_log _ _ G) A)|split; [exact (longer_nth _ _ _ _ (gr_said _ _ G) B)|exact C]].
  - intros (W & j & q & r & c & A & B & C). destruct (longer_cut _ _ _ (gr_all _ _ G) W) as [W' E]. split; [exact W'|]. exists j, q, r, c. rewrite E.
    split; [exact (longer_nth _ _ _ _ (gr_got _ _ G) A)|split; [exact (longer_nth _ _ _ _ (gr_sent _ _ G) B)|exact C]].
  - intros (q & r & a & A & B & C). exists q, r, a. eauto using fetched_grows, slot_grows.
  - intros (fs & bd & st & A & B & C). exists fs, bd, st. eauto using slot_grows, gr_whole.
  - intros (q & r & st & A & B & C). exists q, r, st. eauto using fetched_grows, slot_grows.
Qed.
Lemma ready_left k : ready k = true -> c_left k = [].
Proof. unfold ready. destruct (c_mode k); try discriminate. now destruct (c_left k). Qed.
Lemma step_grows m y y' es : keeps_whole y y' -> step m y = Some (y', es) -> grows y y'.
Proof.
  intros W S. unfold keeps_whole in W.
  assert (V : forall (o l : bytes) n, longer (o ++ l) ((o ++ firstn n l) ++ skipn n l)) by (intros o l n; rewrite <- app_assoc, firstn_skipn; apply longer_refl).
  destruct m; stepped S; (constructor; [exact W|..]); clear W; cbn [set_c set_dn set_up set_o settle_with y_g y_o g_up g_ans]; try apply longer_refl; try apply longer_snoc; try apply V.
  - match goal with E : ready _ = true |- _ => apply ready_left in E as L end.
    unfold said_up, enqueue. cbn [c_out c_left]. rewrite L, app_nil_r. apply longer_snoc.
  - match goal with E : up_poll _ = Some _ |- _ => destruct (proj2 (up_poll_step _ _ E)) as (r & _ & _ & _ & A & B) end. unfold said_up. rewrite A, B. apply longer_refl.
  - match goal with E : up_poll _ = Some _ |- _ => destruct (proj2 (up_poll_step _ _ E)) as (r & _ & A & _) end. rewrite A. apply longer_refl.
  - match goal with E : up_poll _ = Some _ |- _ => destruct (proj2 (up_poll_step _ _ E)) as (r & A & _) end. rewrite A. apply longer_snoc.
  - match goal with E : up_poll _ = Some _ |- _ => destruct (proj2 (up_poll_step _ _ E)) as (r & _ & _ & A & _) end. rewrite A. apply longer_refl.
  - match goal with E : serve _ = Some _ |- _ => destruct (proj2 (serve_run _ _ _ _ E)) as (_ & _ & _ & _ & _ & A) end. rewrite A. apply longer_snoc.
  - match goal with E : serve _ = Some _ |- _ => destruct (serve_more _ _ _ _ E) as (r1 & A & _) end. rewrite A. apply longer_snoc.
  - match goal with E : serve _ = Some _ |- _ => destruct (proj2 (serve_run _ _ _ _ E)) as (A & _) end. rewrite A. apply longer_refl.
  - match goal with E : serve _ = Some _ |- _ => destruct (proj2 (serve_run _ _ _ _ E)) as (_ & _ & A & L & _) end. unfold said_o. rewrite A, L, app_nil_r. apply longer_snoc.
Qed.

(** *** The places of the octets *)
Record placed (y : core) : Prop := {
  pl_up : exists u, c_all (g_up (y_g y)) = u ++ c_in (g_up (y_g y));
  pl_o : exists u, s_all (y_o y) = u ++ s_in (y_o y);
  pl_even : length (s_said (y_o y)) = length (s_log (y_o y));
  pl_open : c_end (g_up (y_g y)) = EOpen }.
Lemma cut_mid (u v z : bytes) : let x := u ++ v ++ z in let s := (length x - length (v ++ z), length x - length z) in within s x /\ cut_at s x = v /\ fst s <= snd s.
Proof.
  cbv zeta. unfold within, cut_at. cbn [fst snd]. rewrite !length_app. split; [lia|]. split; [|lia].
  replace (length u + (length v + length z) - (length v + length z)) with (length u) by lia. replace (length u + (length v + length z) - length z - length u) with (length v) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn Datatypes.app]. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn]. apply app_nil_r.
Qed.
Lemma cut_end (x v : bytes) : let s := (length x, length x + length v) in within s (x ++ v) /\ cut_at s (x ++ v) = v.
Proof.
  cbv zeta. unfold within, cut_at. cbn [fst snd]. rewrite length_app. split; [lia|]. replace (length x + length v - length x) with (length v) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn Datatypes.app]. apply firstn_all.
Qed.
Lemma up_poll_reads k k' : up_poll k = Some k' -> c_end k = EOpen -> (exists w, c_sent k = w ++ c_wait k) -> c_end k' = EOpen /\
  exists q r c v, nth_error (c_sent k) (c_owner k) = Some q /\ c_got k' = c_got k ++ [(c_owner k, r)] /\ c_in k = v ++ c_in k' /\ RspOctets rlenient (req_method q) v r c.
Proof.
  unfold up_poll. intros H Q (w & Sn).
  assert (H' : match c_wait k with q :: os => match client_says RoleProxy (c_end k) (req_method q) (c_in k) with CRead r z c => Some (RefClient.answer k q os r z c) | _ => None end | [] => None end = Some k')
    by (destruct (c_mode k); (exact H || discriminate H)).
  clear H. destruct (c_wait k) as [|q os] eqn:W; [discriminate|]. pose proof (client_says_ok RoleProxy (c_end k) (req_method q) (c_in k)) as S.
  destruct (client_says _ _ _ _) as [r z c| | | |]; try discriminate. injection H' as <-. split; [exact Q|].
  destruct (client_reads _ _ _ _ _ _ _ S) as [(v & E & R)|(E & _)]; [|congruence]. exists q, r, c, v. cbn [RefClient.answer c_got c_in]. split; [|auto].
  unfold c_owner. rewrite W, Sn, length_app. replace (length w + length (q :: os) - length (q :: os)) with (length w) by lia. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Lemma step_placed m y y' es : step m y = Some (y', es) -> (exists w, c_sent (g_up (y_g y)) = w ++ c_wait (g_up (y_g y))) -> placed y -> placed y'.
Proof.
  intros S Sn [(u & U) (v & V) L Q]. destruct m; stepped S; constructor; cbn [set_c set_dn set_up set_o settle_with y_g y_o g_up]; try exact L; try exact Q; eauto;
    try (match goal with E : up_poll _ = Some _ |- _ => destruct (up_poll_reads _ _ E Q Sn) as (Q' & q0 & r0 & c0 & w & _ & _ & I & _); destruct (proj2 (up_poll_step _ _ E)) as (_ & _ & _ & A & _) end;
         first [exact Q'|exists (u ++ w); now rewrite A, <- app_assoc, <- I]);
    try (exists u; unfold up_came; cbn [c_all c_in]; rewrite U; symmetry; apply app_assoc).
  - match goal with E : serve _ = Some _ |- _ => destruct (serve_more _ _ _ _ E) as (_ & _ & w & I & _); destruct (proj2 (serve_run _ _ _ _ E)) as (A & _) end. exists (v ++ w). now rewrite A, <- app_assoc, <- I.
  - match goal with E : serve _ = Some _ |- _ => destruct (serve_more _ _ _ _ E) as (r1 & B & _); destruct (proj2 (serve_run _ _ _ _ E)) as (_ & _ & _ & _ & _ & A) end. rewrite A, B, !length_app, L. reflexivity.
  - unfold o_came. cbn [s_all s_in]. exists v. now rewrite V, app_assoc.
Qed.

Lemma chain_snoc l : forall a b j c d, chain a l b -> b = c -> c <= d -> chain a (l ++ [(j, (c, d))]) d.
Proof. induction l as [|[i [x y]] l IH]; intros a b j c d H E L; cbn [chain Datatypes.app] in *; [subst; auto|]. destruct H as (A & B & C). split; [exact A|split; [exact B|eauto]]. Qed.
Lemma places (l : list (nat * span)) n j c d : map fst l = seq 0 n -> j = n -> map fst (l ++ [(j, (c, d))]) = seq 0 (S n).
Proof. intros E ->. rewrite map_app, seq_S, E. reflexivity. Qed.
Lemma slot_none g i : slot g i = None -> ~ In i (map fst (g_ans g)).
Proof. unfold slot. intros F I. apply in_map_iff in I as (x & <- & I). pose proof (find_none _ _ F _ I) as E. cbn in E. now rewrite Nat.eqb_refl in E. Qed.
Lemma slot_new g i a : slot g i = None -> find (fun p : nat * (list field * bytes) => fst p =? i) (g_ans g ++ [(i, a)]) = Some (i, a).
Proof. unfold slot. intros F. rewrite find_more, F. cbn. now rewrite Nat.eqb_refl. Qed.
Lemma once l i : NoDup l -> ~ In i l -> NoDup (l ++ [i] : list nat).
Proof. intros N I. apply NoDup_app; [exact N|constructor; [intros []|constructor]|]. intros x A [<-|[]]. contradiction. Qed.

Lemma h2_grows y c dn : let y' := Core c (Gate dn (g_up (y_g y)) (g_ans (y_g y))) (y_o y) in keeps_whole y y' -> grows y y'.
Proof. cbv zeta. intros W. constructor; [exact W|..]; apply longer_refl. Qed.
Theorem exec_facts jobs t y : Reach jobs t y -> Facts t y /\ placed y.
Proof.
  induction 1 as [y S|t y m y' es X [F P] S W Z0|t y c dn X [F P] y' W Z0]; [| |split; [|destruct P; constructor; assumption]; pose proof (h2_grows y c dn W) as G; destruct F as [T F1 F2 F3 F4 F5 F6]; constructor; try assumption; intros e I; exact (true_grows _ _ _ G (T _ I))].
  - unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link; [|discriminate]. injection S as <-.
    split; constructor; cbn; auto; try (exists []; reflexivity); try (intros e []). constructor.
  - assert (Sn : exists w, c_sent (g_up (y_g y)) = w ++ c_wait (g_up (y_g y))).
    { destruct (y_o y) as [] eqn:O. pose proof (reach_h1 _ _ _ X) as J. destruct (conn_ends _ _ _ _ J) as (K & _). exact (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv _) K)). }
    split; [|exact (step_placed _ _ _ _ S Sn P)]. pose proof (step_grows _ _ _ _ W S) as G. destruct F as [T [F1 F2] [K1 K2] [D1 D2] [H1 H2] Z N]. destruct P as [(u & U) (v & V) L Q].
    assert (T' : (forall e, In e es -> true_of y' e) -> forall e, In e (t ++ es) -> true_of y' e).
    { intros E e I. apply in_app_or in I as [I|I]; [exact (true_grows _ _ _ G (T _ I))|exact (E _ I)]. }
    assert (E0 : forall (A : Type) (f : event -> list A), flat_map f (t ++ es) = flat_map f t ++ flat_map f es) by (intros; apply flat_map_app).
    unfold fwds, takes, saids, gots, settles in *.
    assert (Q0 : es = [] -> c_sent (g_up (y_g y')) = c_sent (g_up (y_g y)) -> length (said_up (g_up (y_g y'))) = length (said_up (g_up (y_g y))) ->
      s_log (y_o y') = s_log (y_o y) -> length (s_all (y_o y')) - length (s_in (y_o y')) = length (s_all (y_o y)) - length (s_in (y_o y)) ->
      s_said (y_o y') = s_said (y_o y) -> length (said_o (y_o y')) = length (said_o (y_o y)) -> c_got (g_up (y_g y')) = c_got (g_up (y_g y)) ->
      length (c_all (g_up (y_g y'))) - length (c_in (g_up (y_g y'))) = length (c_all (g_up (y_g y))) - length (c_in (g_up (y_g y))) -> g_ans (y_g y') = g_ans (y_g y) -> Facts (t ++ es) y').
    { intros -> E1 E2 E3 E4 E5 E6 E7 E8 E9. rewrite app_nil_r in *. constructor; unfold fwds, takes, saids, gots, settles; [apply T'; intros e []|..]; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6, ?E7, ?E8, ?E9; auto. }
    assert (Q1 : forall (o l : bytes) n, length ((o ++ firstn n l) ++ skipn n l) = length (o ++ l)) by (intros o l n; now rewrite <- app_assoc, firstn_skipn).
    assert (Q2 : forall b a, length ((a ++ b) : bytes) - length ((c_in (g_up (y_g y)) ++ b) : bytes) = length a - length (c_in (g_up (y_g y)))) by (intros b a; rewrite !length_app; lia).
    assert (Q3 : forall b a, length ((a ++ b) : bytes) - length ((s_in (y_o y) ++ b) : bytes) = length a - length (s_in (y_o y))) by (intros b a; rewrite !length_app; lia).
    assert (St : forall i a e, es = [e] -> y' = settle_with y i a -> slot (y_g y) i = None -> settles [e] = [i] -> fwds [e] = [] -> takes [e] = [] -> saids [e] = [] -> gots [e] = [] ->
      true_of y' e -> Facts (t ++ es) y').
    { intros i a e -> -> Sl E1 E2 E3 E4 E5 Te. unfold fwds, takes, saids, gots, settles in *. constructor; unfold fwds, takes, saids, gots, settles.
      - apply T'. intros e' [<-|[]]. exact Te.
      - rewrite E0, E2, app_nil_r. auto.
      - rewrite E0, E3, app_nil_r. auto.
      - rewrite E0, E4, app_nil_r. auto.
      - rewrite E0, E5, app_nil_r. auto.
      - rewrite E0, E1. cbn [settle_with y_g g_ans]. rewrite map_app, Z. reflexivity.
      - rewrite E0, E1. apply once; [exact N|]. rewrite Z. exact (slot_none _ _ Sl). }
    destruct m; stepped S; try (apply Q0; try reflexivity; cbn [set_up set_o y_g y_o g_up]; unfold said_up, said_o, up_wrote, o_wrote, up_came, o_came; cbn [c_out c_left c_all c_in s_out s_left s_all s_in]; rewrite ?Q1, ?Q2, ?Q3; reflexivity).
    + (* a request sent *)
      match goal with E : ready _ = true |- _ => apply ready_left in E as Lf end.
      constructor; unfold fwds, takes, saids, gots, settles; rewrite ?E0; cbn [flat_map Datatypes.app]; rewrite ?app_nil_r; auto; cbn [set_up y_g y_o g_up enqueue c_sent].
      * apply T'. intros e [<-|[]]. cbn [true_of set_up y_g y_o g_up]. unfold said_up. rewrite Lf, app_nil_r. cbn [enqueue c_out c_left c_sent].
        match goal with |- context [length ?x + length ?v] => destruct (cut_end x v) as [W1 W2] end.
        split; [exact W1|]. do 3 eexists. split; [exact (gr_whole _ _ G _ _ E)|]. rewrite W2. split; [eassumption|]. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
      * rewrite (length_app (c_sent _)). cbn [length]. rewrite Nat.add_1_r. split; [exact (places _ _ _ _ _ F1 eq_refl)|].
        unfold said_up in *. rewrite Lf, app_nil_r in *. cbn [enqueue c_out c_left]. rewrite length_app. eapply chain_snoc; [exact F2|reflexivity|lia].
    + (* a response read *)
      match goal with E : up_poll _ = Some ?k' |- _ => destruct (up_poll_reads _ _ E Q Sn) as (_ & q1 & r1 & c1 & w1 & N1 & N2 & I1 & R1); destruct (proj2 (up_poll_step _ _ E)) as (r2 & _ & A1 & A2 & _); rename k' into kk end.
      destruct (cut_mid u w1 (c_in kk)) as (W1 & W2 & W3). rewrite <- I1, <- U in *. cbn [fst snd] in *.
      constructor; unfold fwds, takes, saids, gots, settles; rewrite ?E0; cbn [flat_map Datatypes.app]; rewrite ?app_nil_r; auto; cbn [set_up y_g y_o g_up].
      * apply T'. intros e [<-|[]]. cbn [true_of set_up y_g y_o g_up]. rewrite A2. split; [exact W1|]. exists (c_owner (g_up (y_g y))), q1, r1, c1. rewrite N2, A1, W2.
        split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|split; [exact N1|exact R1]].
      * rewrite A1. pose proof (gr_up _ _ G) as (z & Gz). cbn [set_up y_g g_up] in Gz. destruct (proj2 (up_poll_step _ _ E)) as (_ & _ & _ & _ & A3 & A4). unfold said_up in *. rewrite A3, A4. auto.
      * rewrite N2, (length_app (c_got _)). cbn [length]. rewrite Nat.add_1_r. split; [exact (places _ _ _ _ _ H1 eq_refl)|]. rewrite A2. eapply chain_snoc; [exact H2|reflexivity|exact W3].
    + eapply (St i _ _ eq_refl eq_refl); try reflexivity; [assumption|]. cbn [true_of settle_with y_g g_up]. do 3 eexists. split; [eassumption|split; [eassumption|]]. now apply slot_new.
    + eapply (St i _ _ eq_refl eq_refl); try reflexivity; [assumption|]. cbn [true_of settle_with y_g g_up]. do 3 eexists. split; [match goal with W : whole _ _ = Some _ |- _ => exact (gr_whole _ _ G _ _ W) end|split; [eassumption|]]. now apply slot_new.
    + eapply (St i _ _ eq_refl eq_refl); try reflexivity; [assumption|]. cbn [true_of settle_with y_g g_up]. do 3 eexists. split; [eassumption|split; [eassumption|]]. now apply slot_new.
    + (* the origin takes a request and answers it *)
      match goal with E : serve _ = Some (?s', ?q0, ?w0) |- _ => destruct (serve_more _ _ _ _ E) as (r1 & B1 & v1 & B2 & B3 & B4); destruct (proj2 (serve_run _ _ _ _ E)) as (A1 & A2 & A3 & A4 & A5 & A6); rename s' into ss end.
      destruct (cut_mid v v1 (s_in ss)) as (W1 & W2 & W3). rewrite <- B2, <- V in *. cbn [fst snd] in *.
      constructor; unfold fwds, takes, saids, gots, settles; rewrite ?E0; cbn [flat_map Datatypes.app]; rewrite ?app_nil_r; auto; cbn [set_o y_g y_o].
      * apply T'. intros e [<-|[<-|[]]]; cbn [true_of set_o y_g y_o].
        -- rewrite A1, W2, A6. split; [exact W1|]. eexists. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact B3].
        -- unfold said_o. rewrite A3, A5. match goal with |- context [length ?x + length ?v] => destruct (cut_end x v) as [X1 X2] end. rewrite X2, A6, B1. split; [exact X1|].
           do 2 eexists. split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [rewrite <- L, nth_error_app2, Nat.sub_diag by lia; reflexivity|exact B4].
      * rewrite A6, (length_app (s_log _)). cbn [length]. rewrite Nat.add_1_r. split; [exact (places _ _ _ _ _ K1 eq_refl)|]. rewrite A1. eapply chain_snoc; [exact K2|reflexivity|exact W3].
      * rewrite B1, (length_app (s_said _)). cbn [length]. rewrite Nat.add_1_r. split; [exact (places _ _ _ _ _ D1 (eq_sym L))|]. unfold said_o in *. rewrite A3, A5. rewrite A4, app_nil_r in D2. rewrite length_app. eapply chain_snoc; [exact D2|reflexivity|lia].
Qed.
