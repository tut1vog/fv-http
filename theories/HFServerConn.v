(** * HF-III-C, the life of a connection at the server (HF115, HF116; RFC 9112 §9.3, §9.5, §9.6)

    A connection is a run of steps ([SStep]) from [sfresh].  In a state

    - [s_all] has arrived, [s_in] of it is unused, [s_log] and [s_mode]
      are what was made of the rest ([HFSeq.Sequence]);
    - the first [s_done] entries of the log are answered, each by the
      responses in [s_said], the texts of which are [s_out ++ s_left]:
      written, and still to be written;
    - [s_due]: the last entry ends the connection;
    - [s_write] is the server's own side of it.

    Reading, answering and writing are steps of their own.  So a server
    may take a request before it has answered the last one, or while a
    response is being written; it answers in the order of the log
    ([server_replies]).  It may stop between any two octets ([W_shut]):
    "MAY close the transport connection at any time" (§9.5).

    What §9.3 and §9.6 forbid is what has no step:

    - [server_shut]: once it has halted, no request is taken and none is
      refused, whatever arrives;
    - [due_closes], [close_said_closes]: after its response to a request
      that ends the connection, or a response with "close", all that is
      left is to finish that text and to close;
    - [no_persist_one]: a server that does not support persistence answers
      one request;
    - [server_goes_on]: and it is never stuck. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFIncr.
Import ListNotations.

(** What a server is configured to: whether it is a proxy, whether it
    supports persistent connections, its limits, how much of the RFC it
    follows, and [k_late]: the inputs on which it has waited as long as it
    is prepared to (RFC 9110 §15.5.9).  That is an external event, given
    and not computed: no clock is modelled ([HFIncr.halt], HF-F68). *)
Record scfg := mkScfg { k_proxy : bool; k_persist : bool; k_lim : limits; k_lv : level; k_late : bytes -> Prop }.

(** [WLast]: it closes when the text is out.  [WShut]: its write side is
    closed; it may still read, to let the client have the last response
    (§9.6).  [WGone]: closed on both sides.  [WSwitched]: HTTP/1.1 is
    over on this connection. *)
Inductive wmode := WOpen | WLast | WShut | WGone | WSwitched.

Record sconn := mkSconn {
  s_all : bytes; s_in : bytes; s_end : ending;
  s_log : list entry; s_mode : smode; s_due : bool;
  s_done : nat; s_said : list (list response); s_out : bytes; s_left : bytes; s_write : wmode;
  s_pre : list (response * bytes) }.
(** [s_pre] (HF-III-H1, HF-R4): the responses already written, each with
    its text, to the request whose header section the server has read and
    whose content it has not ([Bodying]): a 1xx, or a final response before
    the content (RFC 9110 §10.1.1, §15.2; RFC 9112 §9.3).  They open the
    group that answers that request ([W_answer]).  In every run that has no
    [W_early] step it stays empty. *)
Definition sfresh : sconn := mkSconn [] [] EOpen [] Reading false 0 [] [] [] WOpen [].
Definition pre_text (d : list (response * bytes)) : bytes := concat (map snd d).
Definition pre_final (d : list (response * bytes)) : bool := existsb (fun e => negb (interim (rsp_status (fst e)))) d.
(** What the client may read of the connection (HF-R4): the groups of the
    entries answered, then the one begun early, if any ([vgroups]); of
    them, [vdone] are complete: the early one is once its final response
    is in. *)
Definition vgroups (s : sconn) : list (list response) := s_said s ++ (match s_pre s with [] => [] | _ :: _ => [map fst (s_pre s)] end).
Definition vdone (s : sconn) : nat := s_done s + (if pre_final (s_pre s) then 1 else 0).
Lemma vgroups_nopre s : s_pre s = [] -> vgroups s = s_said s.
Proof. unfold vgroups. intros ->. apply app_nil_r. Qed.
Lemma vdone_nopre s : s_pre s = [] -> vdone s = s_done s.
Proof. unfold vdone. intros ->. cbn. lia. Qed.

(** *** The responses to one entry *)
Definition Replied (a : entry) (ws : list response) (w : bytes) (k : conn) : Prop :=
  match a with
  | Took q => exists d, Wrote (req_method q) (offers_upgrade q) ws w d k
  | Refused st m => exists r d, ws = [r] /\ rsp_status r = st /\ Wrote m false [r] w d k
  | Idled m => exists r d, ws = [r] /\ rsp_status r = 408 /\ Wrote m false [r] w d k
  end.

(** The entry just made, on what is there now: a refusal is one that
    [ServerSays] permits here, of a request that has begun by now
    (HF-F89: the same moment as the rest, so that the octets in when the
    entry is made, not only some earlier part of them, are not idle:
    [refused_begun]).  The last argument: it ends the connection. *)
Definition MayRefuse (c : scfg) (e : ending) (x : bytes) (st : nat) (a : bytes) : Prop :=
  ServerSays (k_lim c) (k_lv c) e x (SRefuse (Some st)) /\ AnswersFor x a /\ (st = 408 -> k_late c x) /\ ReqBegun (k_lv c) x.
Inductive Ends (c : scfg) (e : ending) (x : bytes) : entry -> smode -> bool -> Prop :=
| E_took q m b : (~ ReqPersists (k_proxy c) q -> b = true) -> (b = true -> m = Halted) -> Ends c e x (Took q) m b
| E_goes st a : MayRefuse c e x st a -> Ends c e x (Refused st a) Reading false
| E_waits st a : MayRefuse c e x st a -> ServerThen (k_lv c) x (SRefuse (Some st)) Drain -> Ends c e x (Refused st a) Passing false
| E_stops st a : MayRefuse c e x st a -> Ends c e x (Refused st a) Halted true
| E_adrift st a : MayRefuse c e x st a -> ServerThen (k_lv c) x (SRefuse (Some st)) Adrift -> Ends c e x (Refused st a) Halted false
  (* HS-O44c: no request has begun, and the server has waited as long as
     it is prepared to: its 408 has a source of its own, and it ends the
     connection (HF's choice of model: RFC 9110 §15.5.9 does not ask for
     "close", the server sends it because it gives up on the connection).
     It is framed as [AnswersFor] says: there is no request-line, so not
     for a HEAD or a CONNECT ([idle_framed]). *)
| E_idle a : blank x = true -> k_late c x -> AnswersFor x a -> Ends c e x (Idled a) Halted true.

Inductive SStep (c : scfg) (s : sconn) : sconn -> Prop :=
| W_arrive y : s_end s = EOpen -> s_write s <> WGone ->
    SStep c s (mkSconn (s_all s ++ y) (s_in s ++ y) EOpen (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s))
| W_end e : s_end s = EOpen -> e <> EOpen ->
    SStep c s (mkSconn (s_all s) (s_in s) e (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s))
| W_take a m z b : s_write s = WOpen -> Reads1 (k_proxy c) (k_lim c) (k_lv c) (s_mode s) (s_in s) (Some a) m z -> Ends c (s_end s) (s_in s) a m b ->
    SStep c s (mkSconn (s_all s) z (s_end s) (s_log s ++ [a]) m b (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s))
| W_pass m z : s_write s = WOpen -> Reads1 (k_proxy c) (k_lim c) (k_lv c) (s_mode s) (s_in s) None m z ->
    SStep c s (mkSconn (s_all s) z (s_end s) (s_log s) m (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s))
| W_answer a ws w k (cl : bool) : s_write s = WOpen -> s_left s = [] -> nth_error (s_log s) (s_done s) = Some a ->
    Replied a (map fst (s_pre s) ++ ws) (pre_text (s_pre s) ++ w) k -> k <> CTunnel ->
    (k = CClose -> cl = true) ->                                                  (* its length or "close" ends the connection *)
    (s_due s = true -> S (s_done s) = length (s_log s) -> cl = true) ->            (* the request does (§9.3, §9.6) *)
    Told (k_lv c) (map fst (s_pre s) ++ ws) (if cl then Stop else Next []) ->
    SaysAlways (k_persist c) (rsp_fields (last (map fst (s_pre s) ++ ws) none_yet)) ->
    (pre_final (s_pre s) = true -> ws = [] /\ w = []) ->                           (* HF-R4: answered early *)
    SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if cl then Halted else s_mode s) (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ ws]) (s_out s) w (if cl then WLast else WOpen) [])
| W_switch a ws w : s_write s = WOpen -> s_left s = [] -> nth_error (s_log s) (s_done s) = Some a -> S (s_done s) = length (s_log s) ->
    Replied a (map fst (s_pre s) ++ ws) (pre_text (s_pre s) ++ w) CTunnel ->
    (rsp_status (last (map fst (s_pre s) ++ ws) none_yet) <> 101 -> SaysAlways (k_persist c) (rsp_fields (last (map fst (s_pre s) ++ ws) none_yet))) ->   (* §9.3: but for a 1xx *)
    (forall q, a = Took q -> SwitchOk q (map fst (s_pre s) ++ ws)) ->                  (* HF-III-G *)
    pre_final (s_pre s) = false ->
    SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ ws]) (s_out s) w WSwitched [])
(* HF-R4: with the header section of [q] read and its content not, a 1xx
   (never to HTTP/1.0, never one that closes: RFC 9110 §15.2), or the final
   response, as an application may decide on what has come (§10.1.1);
   not a 101 or a 2xx to CONNECT, which switch after the request
   ([W_switch], HF-III-G).  A final response that closes the connection
   ends the reading, as [W_answer] would (RFC 9112 §9.6). *)
| W_early q r t k (cl : bool) : s_write s = WOpen -> s_left s = [] -> s_mode s = Bodying q -> s_done s = length (s_log s) ->
    pre_final (s_pre s) = false -> RspOctets rstrict (req_method q) t r k -> k <> CTunnel ->
    (interim (rsp_status r) = true -> 1 <= snd (req_version q) /\ says_close (rsp_fields r) = false /\ cl = false) ->
    (k = CClose -> cl = true) ->
    (cl = true -> Told (k_lv c) (map fst (s_pre s) ++ [r]) Stop /\ SaysAlways (k_persist c) (rsp_fields r)) ->
    SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if cl then Halted else s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) t (if cl then WLast else WOpen) (s_pre s ++ [(r, t)]))
| W_write v u : s_left s = v ++ u -> s_write s = WOpen \/ s_write s = WLast \/ s_write s = WSwitched ->
    SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s ++ v) u (s_write s) (s_pre s))
| W_shut : s_write s <> WGone ->
    SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WShut (s_pre s))
| W_gone : s_write s = WShut ->
    SStep c s (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WGone (s_pre s)).

Inductive SRun (c : scfg) (s : sconn) : sconn -> Prop :=
| SR_here : SRun c s s
| SR_step s1 s2 : SRun c s s1 -> SStep c s1 s2 -> SRun c s s2.
Lemma srun_trans c s s1 s2 : SRun c s s1 -> SRun c s1 s2 -> SRun c s s2.
Proof. intros H. induction 1 as [|s2 s3 _ IH S1]; [exact H|exact (SR_step _ _ _ _ IH S1)]. Qed.

(** ** The answers, in the order of the requests (§9.3.2) *)
Inductive Replies : list entry -> list (list response) -> bytes -> conn -> Prop :=
| RP_none : Replies [] [] [] CKeep
| RP_next l rs v a ws w k : Replies l rs v CKeep -> Replied a ws w k -> Replies (l ++ [a]) (rs ++ [ws]) (v ++ w) k.

Definition s_owed (s : sconn) : list entry := skipn (s_done s) (s_log s).

Lemma firstn_snoc {A : Type} (l : list A) n a : nth_error l n = Some a -> firstn (S n) l = firstn n l ++ [a].
Proof. revert l. induction n as [|n IH]; intros [|b l] E; try discriminate E; cbn [nth_error] in E; [injection E as ->; reflexivity|]. cbn [firstn app]. f_equal. exact (IH l E). Qed.

Record SInv (c : scfg) (s : sconn) : Prop := {
  si_reads : Sequence (k_proxy c) (k_lim c) (k_lv c) (s_all s) (s_log s) (s_mode s) (s_in s);
  si_done : s_done s <= length (s_log s);
  si_said : exists k u, s_out s ++ s_left s = u ++ pre_text (s_pre s) /\ Replies (firstn (s_done s) (s_log s)) (s_said s) u k /\ (s_write s = WOpen \/ s_pre s <> [] -> k = CKeep);
  si_mode : s_write s <> WOpen -> s_mode s = Halted;
  si_due : s_due s = true -> s_mode s = Halted
}.

Lemma sequence_halt px lim lv x l m z : Sequence px lim lv x l m z -> Sequence px lim lv x l Halted z.
Proof. intros H. exact (sequence_step _ _ _ _ _ _ _ _ _ _ H (R1_halt _ _ _ _ _)). Qed.

Lemma pre_text_app d d' : pre_text (d ++ d') = pre_text d ++ pre_text d'.
Proof. unfold pre_text. rewrite map_app, concat_app. reflexivity. Qed.

Lemma step_inv c s s' : SInv c s -> SStep c s s' -> SInv c s'.
Proof.
  intros [Q D (k & u & U & P & K) M Du] H.
  destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sa Sw|q r t k0 cl O L Mq Dn F Ro T Ir Cc Cl|v u0 L O|G|G];
    constructor; cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre]; auto.
  - exact (sequence_more _ _ _ _ _ _ _ y Q).
  - eauto.
  - eauto.
  - exact (sequence_step _ _ _ _ _ _ _ _ _ _ Q R).
  - rewrite length_app. lia.
  - exists k, u. split; [exact U|]. split; [|exact K]. rewrite firstn_app. replace (s_done s - length (s_log s)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. exact P.
  - congruence.
  - intros ->. inversion En; subst; auto.
  - exact (sequence_step _ _ _ _ _ _ _ _ _ _ Q R).
  - eauto.
  - congruence.
  - intros B. rewrite (Du B) in R. inversion R; reflexivity.
  - destruct cl; [exact (sequence_halt _ _ _ _ _ _ _ Q)|exact Q].
  - apply nth_error_Some. congruence.
  - rewrite L, app_nil_r in U. rewrite (K (or_introl O)) in P. exists k0, (u ++ (pre_text (s_pre s) ++ w)). split; [rewrite U, app_assoc; cbn; rewrite !app_nil_r; reflexivity|].
    rewrite (firstn_snoc _ _ _ N). split; [exact (RP_next _ _ _ _ _ _ _ P Rp)|].
    destruct cl; [intros [X|X]; [discriminate X|destruct (X eq_refl)]|]. intros _. destruct k0; [reflexivity|discriminate (Cc eq_refl)|contradiction].
  - destruct cl; [auto|contradiction].
  - destruct cl; auto.
  - exact (sequence_halt _ _ _ _ _ _ _ Q).
  - rewrite <- Ls. lia.
  - rewrite L, app_nil_r in U. rewrite (K (or_introl O)) in P. exists CTunnel, (u ++ (pre_text (s_pre s) ++ w)). split; [rewrite U, app_assoc; cbn; rewrite !app_nil_r; reflexivity|].
    rewrite (firstn_snoc _ _ _ N). split; [exact (RP_next _ _ _ _ _ _ _ P Rp)|intros [X|X]; [discriminate X|destruct (X eq_refl)]].
  - destruct cl; [exact (sequence_halt _ _ _ _ _ _ _ Q)|exact Q].
  - rewrite L, app_nil_r in U. exists k, u. split; [rewrite U, pre_text_app, app_assoc; cbn; rewrite app_nil_r; reflexivity|]. split; [exact P|].
    intros _; exact (K (or_introl O)).
  - destruct cl; [auto|contradiction].
  - destruct cl; auto.
  - exists k, u. split; [rewrite <- app_assoc, <- L; exact U|]. split; [exact P|exact K].
  - exact (sequence_halt _ _ _ _ _ _ _ Q).
  - exists k, u. split; [exact U|]. split; [exact P|intros [X|X]; [discriminate X|exact (K (or_intror X))]].
  - exists k, u. split; [exact U|]. split; [exact P|intros [X|X]; [discriminate X|exact (K (or_intror X))]].
  - intros _. apply M. congruence.
Qed.

Lemma fresh_inv c : SInv c sfresh.
Proof. constructor; [apply Q_here|apply le_n|exists CKeep, []; split; [reflexivity|]; split; [apply RP_none|auto]|intros N; destruct (N eq_refl)|discriminate]. Qed.
Theorem run_inv c s s' : SInv c s -> SRun c s s' -> SInv c s'.
Proof. intros I. induction 1 as [|s1 s2 _ IH S1]; [exact I|exact (step_inv _ _ _ IH S1)]. Qed.

(** What the server has made of its input, at any time. *)
Theorem server_log c s : SRun c sfresh s -> Sequence (k_proxy c) (k_lim c) (k_lv c) (s_all s) (s_log s) (s_mode s) (s_in s).
Proof. intros R. exact (si_reads _ _ (run_inv _ _ _ (fresh_inv c) R)). Qed.

(** What it has written: the responses to the first entries, one after
    the other and in their order; the one that is being written may be cut
    short.  After them come the responses already written to a request
    whose content has not been read ([s_pre], HF-R4): none, but in a run
    with a [W_early] step. *)
Theorem server_replies c s : SRun c sfresh s -> exists k u,
  s_out s ++ s_left s = u ++ pre_text (s_pre s) /\ Replies (firstn (s_done s) (s_log s)) (s_said s) u k /\ s_log s = firstn (s_done s) (s_log s) ++ s_owed s.
Proof.
  intros R. destruct (si_said _ _ (run_inv _ _ _ (fresh_inv c) R)) as (k & u & U & P & _). exists k, u. split; [exact U|]. split; [exact P|]. symmetry. apply firstn_skipn.
Qed.
(** The form of HF-III-C, where nothing was written early. *)
Corollary server_replies_nopre c s : SRun c sfresh s -> s_pre s = [] -> exists k,
  Replies (firstn (s_done s) (s_log s)) (s_said s) (s_out s ++ s_left s) k /\ s_log s = firstn (s_done s) (s_log s) ++ s_owed s.
Proof. intros R N. destruct (server_replies _ _ R) as (k & u & U & P & E). rewrite N, app_nil_r in U. rewrite U. eauto. Qed.
Lemma replies_nth l rs w k i ws : Replies l rs w k -> nth_error rs i = Some ws ->
  exists a v k', nth_error l i = Some a /\ Replied a ws v k' /\ (S i < length l -> k' = CKeep) /\ (S i = length l -> k' = k).
Proof.
  intros R. revert i ws. induction R as [|l rs v a ws0 w k R IH Rp]; intros i ws N; [destruct i; discriminate N|].
  assert (L : length rs = length l). { clear - R. induction R; [reflexivity|]. rewrite !length_app. cbn. congruence. }
  destruct (Nat.lt_trichotomy i (length rs)) as [I|[I|I]].
  - rewrite nth_error_app1 in N by exact I. destruct (IH _ _ N) as (a' & v' & k' & N' & Rp' & K1 & K2). exists a', v', k'.
    split; [rewrite nth_error_app1 by lia; exact N'|]. split; [exact Rp'|]. rewrite length_app. cbn [length].
    split; [intros _; destruct (Nat.lt_ge_cases (S i) (length l)); [auto|apply K2; lia]|lia].
  - subst i. rewrite nth_error_app2, Nat.sub_diag in N by lia. injection N as <-. exists a, w, k. rewrite nth_error_app2, L, Nat.sub_diag by lia. rewrite length_app. cbn [length].
    split; [reflexivity|]. split; [exact Rp|]. split; [lia|reflexivity].
  - exfalso. assert (nth_error (rs ++ [ws0]) i <> None) as X by congruence. apply nth_error_Some in X. rewrite length_app in X. cbn in X. lia.
Qed.
Theorem server_reply c s i ws : SRun c sfresh s -> nth_error (s_said s) i = Some ws ->
  exists a w k, nth_error (s_log s) i = Some a /\ Replied a ws w k /\ (S i < s_done s -> k = CKeep).
Proof.
  intros R N. pose proof (run_inv _ _ _ (fresh_inv c) R) as [_ D (k & u & _ & P & _) _ _]. destruct (replies_nth _ _ _ _ _ _ P N) as (a & w & k' & N' & Rp & K & _).
  exists a, w, k'. rewrite length_firstn, Nat.min_l in K by exact D. split; [|auto].
  rewrite <- (firstn_skipn (s_done s) (s_log s)), nth_error_app1; [exact N'|]. apply nth_error_Some. congruence.
Qed.

(** ** What has no step *)

(** Nothing more is taken once it has halted. *)
Lemma halted_step c s s' : s_mode s = Halted -> SStep c s s' -> s_log s' = s_log s /\ s_mode s' = Halted.
Proof.
  intros M H. inversion H as [| |a m z b O R En|m z O R|a ws w k0 cl| | | | |]; subst; cbn [s_log s_mode]; auto.
  - rewrite M in R. inversion R.
  - rewrite M in R. inversion R. auto.
  - destruct cl; auto.
  - destruct cl; auto.
Qed.
Theorem server_shut c s s' : s_mode s = Halted -> SRun c s s' -> s_log s' = s_log s /\ s_mode s' = Halted.
Proof. intros M. induction 1 as [|s1 s2 _ [L M'] S1]; [auto|]. destruct (halted_step _ _ _ M' S1) as [L' M2]. split; congruence. Qed.

(** It halts by the request: "close", HTTP/1.0 without "keep-alive", an
    HTTP/1.0 client of a proxy. *)
Theorem request_halts c s q : SRun c sfresh s -> In (Took q) (s_log s) -> ~ ReqPersists (k_proxy c) q ->
  s_mode s = Halted /\ exists l, s_log s = l ++ [Took q].
Proof.
  intros R I0 N. apply in_split in I0 as (l1 & l2 & E). pose proof (server_log _ _ R) as Q. rewrite E in Q. destruct (sequence_last _ _ _ _ _ _ _ _ _ Q N) as [-> M]. rewrite E. eauto.
Qed.

(** Closing: the text it has begun, and then the end. *)
Definition Closing (w : wmode) : Prop := w = WLast \/ w = WShut \/ w = WGone.
Lemma closing_step c s s' : Closing (s_write s) -> SStep c s s' ->
  Closing (s_write s') /\ s_said s' = s_said s /\ s_done s' = s_done s /\ s_out s' ++ s_left s' = s_out s ++ s_left s.
Proof.
  intros [M|[M|M]] H; inversion H as [| | | | | | |v u L O| |]; subst; cbn [s_write s_said s_done s_out s_left]; try congruence; unfold Closing;
    try (rewrite L, app_assoc); auto 6.
Qed.
Theorem closing_run c s s' : Closing (s_write s) -> SRun c s s' ->
  Closing (s_write s') /\ s_said s' = s_said s /\ s_done s' = s_done s /\ s_out s' ++ s_left s' = s_out s ++ s_left s.
Proof.
  intros C. induction 1 as [|s1 s2 _ (C1 & E1 & E2 & E3) S1]; [auto|]. destruct (closing_step _ _ _ C1 S1) as (C2 & F1 & F2 & F3). split; [exact C2|]. repeat split; congruence.
Qed.

(** With the text out, only closing is left of what the server itself
    does to the connection. *)
Theorem closing_ends c s s' : s_write s = WLast -> s_left s = [] -> s_mode s = Halted -> SStep c s s' -> s_out s' = s_out s /\ s_log s' = s_log s /\ s_said s' = s_said s /\ (s_write s' = WLast \/ s_write s' = WShut).
Proof.
  intros W L M H. inversion H as [| | | | | | |v u L' O| |]; subst; cbn [s_write s_said s_log s_out s_left]; try congruence; auto.
  rewrite L in L'. symmetry in L'. apply app_eq_nil in L' as [-> _]. rewrite app_nil_r. auto.
Qed.

(** §9.3, §9.6: "after it sends the final response" to a request that
    ends the connection, unless that response is a switch. *)
Definition DueInv (c : scfg) (s : sconn) : Prop :=
  forall q, last (s_log s) (Refused 0 []) = Took q -> ~ ReqPersists (k_proxy c) q -> s_due s = true /\ (s_done s = length (s_log s) -> s_write s <> WOpen).
Lemma due_step c s s' : SInv c s -> DueInv c s -> SStep c s s' -> DueInv c s'.
Proof.
  intros I D H. destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw|q0 r0 t0 k1 cl0 O0 L0 Mq Dn F0 Ro T0 Ir Cc0 Cl0|v u L O|G|G];
    intros q Lq Nq; cbn [s_log s_due s_done s_write] in *; try exact (D q Lq Nq).
  - rewrite last_last in Lq. subst a. pose proof (si_done _ _ I). rewrite length_app. cbn [length]. split; [|lia]. inversion En; subst; auto.
  - destruct (D q Lq Nq) as [D1 _]. split; [exact D1|]. intros E. rewrite (Cd D1 E). discriminate.
  - destruct (D q Lq Nq) as [D1 _]. split; [exact D1|]. discriminate.
  - destruct (D q Lq Nq) as [D1 D2]. destruct (D2 Dn O0).
  - destruct (D q Lq Nq) as [D1 _]. split; [exact D1|]. discriminate.
  - destruct (D q Lq Nq) as [D1 _]. split; [exact D1|]. discriminate.
Qed.
Theorem due_closes c s q l : SRun c sfresh s -> s_log s = l ++ [Took q] -> ~ ReqPersists (k_proxy c) q -> s_done s = length (s_log s) ->
  Closing (s_write s) \/ s_write s = WSwitched.
Proof.
  intros R E N L. assert (D : DueInv c s).
  { clear - R. pose proof (fresh_inv c) as I. induction R as [|s1 s2 R IH S1]; [intros q E; discriminate E|]. exact (due_step _ _ _ (run_inv _ _ _ (fresh_inv c) R) IH S1). }
  destruct (D q) as [_ K]; [rewrite E; apply last_last|exact N|]. specialize (K L). unfold Closing. destruct (s_write s); auto; contradiction.
Qed.

(** §9.6: and after a response with "close", whichever it is. *)
Lemma replied_close a ws w k r : Replied a ws w k -> In r ws -> says_close (rsp_fields r) = true -> k <> CKeep.
Proof.
  destruct a as [q|st m|m]; [intros (d & W)|intros (r0 & d & -> & _ & W)|intros (r0 & d & -> & _ & W)]; intros I0 C; exact (wrote_says_close _ _ _ _ _ _ _ W I0 C).
Qed.
Theorem close_said_closes c s i ws r : SRun c sfresh s -> nth_error (s_said s) i = Some ws -> In r ws -> says_close (rsp_fields r) = true ->
  S i = s_done s /\ s_mode s = Halted /\ (Closing (s_write s) \/ s_write s = WSwitched).
Proof.
  intros R N I0 C. pose proof (run_inv _ _ _ (fresh_inv c) R) as [_ D (k & u & _ & P & K) M _]. destruct (replies_nth _ _ _ _ _ _ P N) as (a & w & k' & N' & Rp & K1 & K2).
  assert (I : i < length (firstn (s_done s) (s_log s))) by (apply nth_error_Some; congruence). rewrite length_firstn, Nat.min_l in * by exact D.
  pose proof (replied_close _ _ _ _ _ Rp I0 C) as NK. destruct (Nat.lt_ge_cases (S i) (s_done s)) as [J|J]; [destruct (NK (K1 J))|].
  assert (Ei : S i = s_done s) by lia. split; [exact Ei|]. assert (O : s_write s <> WOpen) by (intros O; rewrite (K2 Ei), (K (or_introl O)) in NK; contradiction).
  split; [exact (M O)|]. unfold Closing. destruct (s_write s); auto; contradiction.
Qed.

(** §9.3: a server without persistence says "close" in its first final
    response, and that is the last. *)
Lemma replied_last a ws w k : Replied a ws w k -> In (last ws none_yet) ws.
Proof.
  assert (K : forall m up ws w d k, Wrote m up ws w d k -> In (last ws none_yet) ws).
  { intros m up ws' w' d k' W. destruct (wrote_last _ _ _ _ _ _ W) as (l0 & f & E & L & _). rewrite L, E. apply in_or_app. right. left. reflexivity. }
  destruct a as [q|st m|m]; [intros (d & W)|intros (r0 & d & -> & _ & W)|intros (r0 & d & -> & _ & W)]; eauto.
Qed.
Theorem no_persist_one c s : k_persist c = false -> SRun c sfresh s -> s_done s <= 1.
Proof.
  intros P R. assert (G : s_done s = 0 \/ (s_done s = 1 /\ s_write s <> WOpen)); [|lia].
  induction R as [|s1 s2 R IH H]; [left; reflexivity|].
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw| |v u L O|G|G]; cbn [s_done s_write] in *;
    try exact IH; try (destruct IH as [IH|[IH _]]; [left; exact IH|right; split; [exact IH|discriminate]]).
  - destruct IH as [IH|[_ IH]]; [|contradiction]. right. rewrite IH. split; [reflexivity|]. specialize (Sa P). pose proof (replied_close _ _ _ _ _ Rp (replied_last _ _ _ _ Rp) Sa) as NK.
    rewrite (Cc ltac:(destruct k0; congruence)). discriminate.
  - destruct IH as [IH|[_ IH]]; [|contradiction]. right. rewrite IH. split; [reflexivity|discriminate].
  - destruct IH as [IH|[_ IH]]; [left; exact IH|contradiction].
Qed.

(** ** It can always go on *)
Lemma bare_refusal m st : In st [301; 400; 408; 411; 413; 414; 417; 431; 501; 505] -> Wrote m false [bare_answer st] (rser (bare_answer st)) false CClose.
Proof.
  intros H. destruct (refused_framing m st H) as [T N].
  assert (O : rser_ok m (bare_answer st) = true).
  { unfold rser_ok, rframe_ok, bodiless, no_cl, tunnel, no_body, bare_answer. cbn [rsp_status rsp_body rsp_version rsp_reason rsp_fields rsp_trailers].
    clear T N. cbn [In] in H. repeat (destruct H as [<-|H]; [destruct (bytes_eqb m s_HEAD), (bytes_eqb m s_CONNECT); vm_compute; reflexivity|]). destruct H. }
  pose proof (octets_of m _ O) as U. cbn [bare_answer rsp_status rsp_fields] in U. rewrite T in U.
  change (persistent 1 [(s_Content_Length, dec 0); (s_connection, s_close)]) with false in U. cbn iota in U.
  apply W_final; [exact U| |]; cbn [bare_answer rsp_status]; cbn [In] in H; repeat (destruct H as [<-|H]; [reflexivity || discriminate|]); destruct H.
Qed.
Lemma refused_in px lim lv x l m z st a : Sequence px lim lv x l m z -> In (Refused st a) l -> exists y, RefusedAt lim lv y st.
Proof.
  induction 1 as [| |x q r c l m z _ _ _ IH|x q r c _|x st0 a0 r l m z E _ _ IH|x st0 a0 E|x st0 a0 E|x a0|x qh Hh]; intros I0; try (destruct I0; fail).
  - destruct I0 as [I0|I0]; [discriminate I0|exact (IH I0)].
  - destruct I0 as [I0|[]]; discriminate I0.
  - destruct I0 as [I0|I0]; [injection I0 as <- _; eauto|exact (IH I0)].
  - destruct I0 as [I0|[]]. injection I0 as <- _. eauto.
  - destruct I0 as [I0|[]]. injection I0 as <- _. eauto.
  - destruct I0 as [I0|[]]. discriminate I0.
Qed.

(** ** A refusal in the log was permitted, and a 408 was a timeout (HF-F68)

    Each refusal in the log is one that [ServerSays] permitted on the
    octets there were, framed as [AnswersFor] says; and a 408 is in the log
    only where the server's wait had run out.  Read with the cause of the
    ending, it is a [Judged] verdict. *)
Theorem log_refused c s st a : SRun c sfresh s -> In (Refused st a) (s_log s) -> exists e x, MayRefuse c e x st a.
Proof.
  induction 1 as [|s1 s2 _ IH H]; [intros []|]. intros I0.
  destruct H as [y _ _|e0 _ _|a0 m z b _ _ En|m z _ _|a0 ws w k cl _ _ _ _ _ _ _ _ _|a0 ws w _ _ _ _ _ _| |v u _ _|_|_]; cbn [s_log] in I0; try exact (IH I0).
  apply in_app_or in I0 as [I0|[I0|[]]]; [exact (IH I0)|subst a0]. inversion En; subst; eauto.
Qed.
Definition halt_of (e : ending) : halt := match e with EOpen => HOpen | EFin => HPeer | ELost => HFault end.
Theorem log_judged c s st a : SRun c sfresh s -> In (Refused st a) (s_log s) ->
  exists x h, Judged (k_lim c) (k_lv c) h x (SRefuse (Some st)) /\ (st = 408 -> h = HTimeout /\ k_late c x).
Proof.
  intros R I0. destruct (log_refused _ _ _ _ R I0) as (e & x & S & _ & L & _). exists x. destruct (Nat.eq_dec st 408) as [->|N].
  - exists HTimeout. split; [|auto]. destruct e; [exact (timeout_judged _ _ EOpen _ _ ltac:(discriminate) S)| |exact (timeout_judged _ _ ELost _ _ ltac:(discriminate) S)].
    apply (timeout_judged _ _ ELost _ _ ltac:(discriminate)). apply says_lost. exact S.
  - exists (halt_of e). split; [|intros X; contradiction]. apply says_judged; [destruct e; exact S|intros X; injection X as X; contradiction].
Qed.
(** A server whose wait never runs out never refuses with 408. *)
Corollary never_late_408 c s a : (forall x, ~ k_late c x) -> SRun c sfresh s -> ~ In (Refused 408 a) (s_log s).
Proof. intros N R I0. destruct (log_refused _ _ _ _ R I0) as (e & x & _ & _ & L & _). exact (N x (L eq_refl)). Qed.

(** ** The connection's own 408 (HS-O44c)

    Its source is its own: nothing of a request had come and the server's
    wait had run out ([log_idled]).  It is the last entry ([HFSeq.sequence_idled_last]),
    and once it is answered the server writes nothing more for this
    connection but that text, and closes ([idled_closes]). *)
Lemma idle_framed x a : blank x = true -> AnswersFor x a -> a <> s_HEAD /\ a <> s_CONNECT.
Proof.
  intros B [_ A]. destruct A as [X|(Bf & _)]; [intros m' t v x1; exact (blank_no_start _ _ _ _ B)|exact X|congruence].
Qed.
Theorem log_idled c s a : SRun c sfresh s -> In (Idled a) (s_log s) -> exists x, blank x = true /\ k_late c x /\ AnswersFor x a.
Proof.
  induction 1 as [|s1 s2 _ IH H]; [intros []|]. intros I0.
  destruct H as [y _ _|e0 _ _|a0 m z b _ _ En|m z _ _|a0 ws w k cl _ _ _ _ _ _ _ _ _|a0 ws w _ _ _ _ _ _| |v u _ _|_|_]; cbn [s_log] in I0; try exact (IH I0).
  apply in_app_or in I0 as [I0|[I0|[]]]; [exact (IH I0)|subst a0]. inversion En; subst; eauto.
Qed.

(** A server whose wait never runs out never gives up on a connection. *)
Corollary never_late_idle c s a : (forall x, ~ k_late c x) -> SRun c sfresh s -> ~ In (Idled a) (s_log s).
Proof. intros N R I0. destruct (log_idled _ _ _ R I0) as (x & _ & L & _). exact (N x L). Qed.

Lemma tunnel_status rp eof m x r x' : Resp rp eof m x r x' CTunnel -> tunnel m (rsp_status r) = true.
Proof.
  intros R. remember CTunnel as c eqn:Ec. destruct R as [? maj minor st rs fs x1 b tr ? c0 ? H M B K]. subst c. cbn [rsp_status].
  destruct c0; [destruct K as [K|[K _]]; discriminate K|discriminate K|]. clear - B. remember CTunnel as c eqn:Ec. destruct B; try discriminate Ec; [assumption|destruct forced; discriminate Ec].
Qed.
(** HF-F88: the connection's own 408 cannot switch protocols: it is not a
    101, and it is not framed for a CONNECT. *)
Lemma idled_no_tunnel m ws w : m <> s_CONNECT -> ~ Replied (Idled m) ws w CTunnel.
Proof.
  intros Nc (r & d & -> & St & W). inversion W as [r0 u k U I0 _|r0 u|r0 u k0 ws0 w0 d0 k U I0 _ W0]; subst.
  - pose proof (tunnel_status _ _ _ _ _ _ (proj2 (U false) [])) as T. rewrite St in T. unfold tunnel in T.
    destruct (bytes_eqb m s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; contradiction|]. cbn in T. discriminate T.
  - inversion W0.
Qed.

Definition IdleInv (s : sconn) : Prop :=
  forall a, In (Idled a) (s_log s) ->
    s_due s = true /\ (s_done s = length (s_log s) -> s_write s <> WOpen) /\ s_write s <> WSwitched /\ a <> s_CONNECT.
Lemma idle_step c s s' : SInv c s -> IdleInv s -> SStep c s s' -> IdleInv s'.
Proof.
  intros I D H. destruct H as [y E G|e E Ne|a m z b O R En|m z O R|a ws w k0 cl O L N Rp T Cc Cd To Sa|a ws w O L N Ls Rp Sw|q0 r0 t0 k1 cl0 O0 L0 Mq Dn F0 Ro T0 Ir Cc0 Cl0|v u L O|G|G];
    intros a0 Ia; cbn [s_log s_due s_done s_write] in *; try exact (D a0 Ia).
  - pose proof (si_done _ _ I) as Ld. apply in_app_or in Ia as [Ia|[Ia|[]]].
    + exfalso. destruct (in_split _ _ Ia) as (l1 & l2 & El). pose proof (si_reads _ _ I) as Q. rewrite El in Q.
      assert (Nl : nth_error (l1 ++ Idled a0 :: l2) (length l1) = Some (Idled a0)) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
      destruct (sequence_idled_last _ _ _ _ _ _ _ _ _ Q Nl) as [_ M]. rewrite M in R. inversion R.
    + subst a. rewrite length_app. cbn [length]. rewrite O. inversion En; subst.
      destruct (idle_framed _ _ H0 H2) as [_ Nc]. split; [reflexivity|]. split; [lia|]. split; [discriminate|exact Nc].
  - destruct (D a0 Ia) as (D1 & _ & _ & Nc). split; [exact D1|]. split; [intros E; rewrite (Cd D1 E); discriminate|]. split; [destruct cl; discriminate|exact Nc].
  - exfalso. destruct (D a0 Ia) as (_ & _ & _ & Nc). destruct (in_split _ _ Ia) as (l1 & l2 & El). pose proof (si_reads _ _ I) as Q. rewrite El in Q.
    assert (Nl : nth_error (l1 ++ Idled a0 :: l2) (length l1) = Some (Idled a0)) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
    destruct (sequence_idled_last _ _ _ _ _ _ _ _ _ Q Nl) as [Le _]. rewrite El, length_app in Ls. rewrite length_app in Le. cbn [length] in Le, Ls.
    assert (Ed : s_done s = length l1) by lia. rewrite El, Ed, Nl in N. injection N as <-. exact (idled_no_tunnel _ _ _ Nc Rp).
  - destruct (D a0 Ia) as (_ & D2 & _). destruct (D2 Dn O0).
  - destruct (D a0 Ia) as (D1 & _ & _ & Nc). split; [exact D1|]. split; [discriminate|]. split; [discriminate|exact Nc].
  - destruct (D a0 Ia) as (D1 & _ & _ & Nc). split; [exact D1|]. split; [discriminate|]. split; [discriminate|exact Nc].
Qed.

(** HF-F88: three stages.  Deciding to close: the entry is the last, and
    the server reads no more ([s_mode s = Halted]).  The response written:
    once it is answered ([s_done s = length (s_log s)]) the server writes
    nothing more for this connection but that text ([Closing]: [WLast],
    then [WShut] or [WGone]; never [WSwitched]).  Closing itself is the
    step [W_shut]: [idle_shut] is a run that takes it. *)
Theorem idled_closes c s a : SRun c sfresh s -> In (Idled a) (s_log s) ->
  s_mode s = Halted /\ (exists l, s_log s = l ++ [Idled a]) /\ s_write s <> WSwitched /\ (s_done s = length (s_log s) -> Closing (s_write s)).
Proof.
  intros R Ia. assert (D : IdleInv s).
  { clear Ia. induction R as [|s1 s2 R IH S1]; [intros a0 []|]. exact (idle_step _ _ _ (run_inv _ _ _ (fresh_inv c) R) IH S1). }
  destruct (in_split _ _ Ia) as (l1 & l2 & El). pose proof (server_log _ _ R) as Q. rewrite El in Q.
  assert (Nl : nth_error (l1 ++ Idled a :: l2) (length l1) = Some (Idled a)) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (sequence_idled_last _ _ _ _ _ _ _ _ _ Q Nl) as [Ls M]. rewrite length_app in Ls. cbn [length] in Ls.
  destruct (D a Ia) as (_ & K & Sw & _).
  split; [exact M|]. split; [exists l1; rewrite El; destruct l2; [reflexivity|cbn [length] in Ls; lia]|]. split; [exact Sw|].
  intros Ed. specialize (K Ed). unfold Closing. destruct (s_write s); auto; contradiction.
Qed.

(** An entry that is owed can be answered, whatever it is, within every
    SHOULD of §9.3 and §9.6. *)
Theorem server_goes_on c s : SRun c sfresh s -> s_write s = WOpen -> s_left s = [] -> s_pre s = [] -> s_done s < length (s_log s) ->
  exists s', SStep c s s' /\ s_done s' = S (s_done s).
Proof.
  intros R O L Pn D. destruct (nth_error (s_log s) (s_done s)) as [a|] eqn:N; [|apply nth_error_None in N; lia].
  assert (G : exists st, Replied a [bare_answer st] (rser (bare_answer st)) CClose).
  { destruct a as [q|st m|m].
    - exists 501, false. apply bare_wrote. cbn. tauto.
    - exists st, (bare_answer st), false. split; [reflexivity|]. split; [reflexivity|]. apply bare_refusal.
      destruct (refused_in _ _ _ _ _ _ _ _ _ (server_log _ _ R) (nth_error_In _ _ N)) as (y & u & v & e & _ & _ & H). exact (refused_status _ _ _ _ _ H).
    - exists 408, (bare_answer 408), false. split; [reflexivity|]. split; [reflexivity|]. apply bare_refusal. cbn. tauto. }
  destruct G as (st & G0). assert (G : Replied a (map fst (s_pre s) ++ [bare_answer st]) (pre_text (s_pre s) ++ rser (bare_answer st)) CClose) by (rewrite Pn; exact G0). eexists. split; [refine (W_answer c s a _ _ CClose true O L N G _ _ _ _ _ _); [discriminate|auto|auto|rewrite Pn; intros _ _; reflexivity|rewrite Pn; intros _; reflexivity|rewrite Pn; discriminate]|reflexivity].
Qed.

(** And where it reads, there is something it may make of what is there:
    it waits, or there is an entry to make, or the client has ended. *)
Theorem server_reads_on c s : s_write s = WOpen -> s_mode s = Reading ->
  (s_end s = EOpen /\ MayWait (s_in s)) \/ (s_end s <> EOpen /\ (blank (s_in s) = true \/ NoRequest (s_in s))) \/
  exists s' a, SStep c s s' /\ s_log s' = s_log s ++ [a].
Proof.
  intros O M. destruct (begun_dec (k_lv c) (s_in s)) as [Bg|Id].
  2:{ (* idle: it may wait, or the client has ended between requests *)
    destruct (s_end s) eqn:Es; [left; split; [reflexivity|apply idle_may_wait; destruct Id as [->|[_ ->]]; auto]|right; left; split; [discriminate|left; exact (idle_blank _ _ Id)]..]. }
  destruct (server_exists (k_lim c) (k_lv c) (s_end s) (s_in s)) as (v & _ & H & _).
  assert (RF : forall st, ServerSays (k_lim c) (k_lv c) (s_end s) (s_in s) (SRefuse (Some st)) -> st <> 408 -> exists s' a, SStep c s s' /\ s_log s' = s_log s ++ [a]).
  { intros st H1 N8. destruct (answers_for (s_in s)) as (m & Am). eexists. exists (Refused st m).
    split; [apply (W_take c s (Refused st m) Halted (s_in s) true O); [|apply E_stops; exact (conj H1 (conj Am (conj (fun X => False_ind _ (N8 X)) Bg)))]|reflexivity]. rewrite M. apply R1_refuse; [|left; split; [reflexivity|right; reflexivity]].
    exists (s_in s), [], (s_end s). rewrite app_nil_r. auto. }
  pose proof H as H0. inversion H as [q r cl R|st F|W1 W2|a N NR|N B]; subst; auto.
  - right. right. eexists. exists (Took q). split; [apply (W_take c s (Took q) Halted r true O); [rewrite M; exact (R1_take _ _ _ _ _ _ _ _ R (or_introl eq_refl))|apply E_took; auto]|reflexivity].
  - destruct (Nat.eq_dec st 408) as [->|N8]; [|right; right; exact (RF _ H0 N8)].
    (* a 408 is for a server that could wait: so it may wait, or the client has ended and no request is in *)
    destruct F as (_ & _ & _ & W8 & _). destruct (W8 eq_refl) as [Al Ov].
    destruct (s_end s) eqn:Es; [left; split; [reflexivity|split; assumption]|right; left; split; [discriminate|right; exact (proj1 Al)]..].
Qed.

(** ** One exchange is such a run (HF-III-A)

    What [HFDuplex.ServerActs] lets a server do with its input is reached
    from the beginning of a connection; [n] of HF-III-A is where it then
    stands. *)
Definition Stands (n : next) (s : sconn) : Prop :=
  match n with
  | Next r => s_write s = WOpen /\ s_mode s = Reading /\ s_in s = r
  | Drain => s_write s = WOpen /\ s_mode s = Passing
  | Adrift => s_write s = WOpen /\ s_mode s = Halted
  | Stop => Closing (s_write s)
  | Switched r => s_write s = WSwitched /\ s_in s = r
  end.

(** HS-O44c: an answer on an idle connection is not about a request.
    Where one exchange of HF-III-A refuses before any request has begun,
    the run records the connection's own 408, which ends it; any other
    answer there has no place in a run. *)
Definition IdleAnswer (lv : level) (x : bytes) (got : option request) (ws : list response) (n : next) : Prop :=
  got = None -> ws <> [] -> ReqBegun lv x \/ (n = Stop /\ map rsp_status ws = [408]).
Lemma idle_not_begun lv x : x = [] \/ (obeys lv Should /\ x = [CR; LF]) -> ~ ReqBegun lv x.
Proof. intros [->|[O ->]] [N C]; [exact (N eq_refl)|exact (C O eq_refl)]. Qed.

(** HF-F89: a request-level refusal is made at the moment its octets
    have begun a request: [ReqBegun] of what is in at the step that logs
    it.  So not on zero octets, and not, at a server that follows the
    SHOULD of §2.2, on the one empty line it ignores, whatever was
    decided on a part of them ([refused_idle]).  A refusal once logged
    keeps its source: the octets that come later change no entry
    ([arrive_log]), and a refusal permitted on a part is still one on the
    whole ([HFSeq.refused_at_more]). *)
Theorem refused_begun c s s' st a : SStep c s s' -> s_log s' = s_log s ++ [Refused st a] -> ReqBegun (k_lv c) (s_in s).
Proof.
  intros H. assert (Nl : forall l (x : entry), l <> l ++ [x]) by (intros l x E; apply (f_equal (@length _)) in E; rewrite length_app in E; cbn in E; lia).
  destruct H as [y E G|e E Ne|a0 m z b O R En|m z O R|a0 ws w k0 cl O L N Rp T Cc Cd To Sa|a0 ws w O L N Ls Rp Sw| |v u L O|G|G];
    cbn [s_log]; intros El; try (destruct (Nl _ _ El)).
  apply app_inv_head in El. injection El as ->. inversion En; subst; match goal with M : MayRefuse _ _ _ _ _ |- _ => exact (proj2 (proj2 (proj2 M))) end.
Qed.
Corollary refused_idle c s s' st a : s_in s = [] \/ (obeys (k_lv c) Should /\ s_in s = [CR; LF]) ->
  SStep c s s' -> s_log s' <> s_log s ++ [Refused st a].
Proof. intros Id H El. exact (idle_not_begun _ _ Id (refused_begun _ _ _ _ _ H El)). Qed.
Lemma arrive_log c s s' y : SStep c s s' -> s_all s' = s_all s ++ y -> y <> [] -> s_log s' = s_log s.
Proof.
  intros H. destruct H as [y0 E G|e E Ne|a0 m z b O R En|m z O R|a0 ws w k0 cl O L N Rp T Cc Cd To Sa|a0 ws w O L N Ls Rp Sw| |v u L O|G|G];
    cbn [s_all s_log]; intros Ea Ny; try reflexivity; exfalso; apply Ny; rewrite <- (app_nil_r (s_all s)) in Ea at 1; exact (eq_sym (app_inv_head _ _ _ Ea)).
Qed.

Theorem acts_run lim lv e x got ws w d n : ServerActs lim lv e x got ws w d n -> IdleAnswer lv x got ws n ->
  (forall q y, got = Some q -> n = Switched y -> SwitchOk q ws) ->
  exists s, SRun (mkScfg false true lim lv (fun _ => True)) sfresh s /\ s_all s = x /\ s_end s = e /\ s_out s = w /\ s_left s = [] /\ concat (s_said s) = ws /\ Stands n s.
Proof.
  set (c := mkScfg false true lim lv (fun _ => True)). intros A IA SW.
  set (s0 := mkSconn x x e [] Reading false 0 [] [] [] WOpen []).
  assert (R0 : SRun c sfresh s0).
  { assert (R : SRun c sfresh (mkSconn x x EOpen [] Reading false 0 [] [] [] WOpen [])) by (eapply SR_step; [apply SR_here|exact (W_arrive c sfresh x eq_refl ltac:(discriminate))]).
    destruct e; [exact R| |]; (eapply SR_step; [exact R|]); apply (W_end c (mkSconn x x EOpen [] Reading false 0 [] [] [] WOpen [])); reflexivity || discriminate. }
  assert (WR : forall s1, SRun c sfresh s1 -> s_out s1 = [] -> s_left s1 = w -> s_write s1 = WOpen \/ s_write s1 = WLast \/ s_write s1 = WSwitched ->
    exists s, SRun c sfresh s /\ s_all s = s_all s1 /\ s_end s = s_end s1 /\ s_out s = w /\ s_left s = [] /\ s_said s = s_said s1 /\ s_write s = s_write s1 /\ s_mode s = s_mode s1 /\ s_in s = s_in s1).
  { intros s1 R1 Eo El O. eexists. split; [eapply SR_step; [exact R1|refine (W_write c s1 w [] _ O); rewrite app_nil_r; exact El]|]. cbn. rewrite Eo. auto 12. }
  assert (CO : forall l : list response, concat [l] = l) by (intros l; apply app_nil_r).
  inversion A as [q r cl ws' w' d' k n' H W Hn To|st m r w' d' k n' H Am St W Tn Kn To|v Hv H|H]; subst.
  - assert (Rq : Req lenient_req x q r cl) by (inversion H; assumption).
    set (go := match k, cl with CKeep, false => true | _, _ => false end).
    set (m := if go then Reading else Halted). set (b := negb go).
    assert (S1 : SRun c sfresh (mkSconn x r e [Took q] m b 0 [] [] [] WOpen [])).
    { eapply SR_step; [exact R0|]. apply (W_take c s0 (Took q) m r b eq_refl).
      - apply R1_take with (c := cl); [exact Rq|]. unfold m, go. destruct k, cl; auto. right. split; [reflexivity|]. split; [reflexivity|exact (kept_req _ _ _ Rq)].
      - apply E_took; [|unfold m, b; destruct go; auto; discriminate]. intros N. unfold b, go. destruct k, cl; try reflexivity. destruct (N (kept_req _ _ _ Rq)). }
    destruct k.
    + destruct (WR (mkSconn x r e [Took q] m b 1 [ws] [] w (if cl then WLast else WOpen) [])) as (s & Rs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8); [|reflexivity|reflexivity|destruct cl; cbn; auto|].
      * eapply SR_step; [exact S1|]. pose proof (W_answer c (mkSconn x r e [Took q] m b 0 [] [] [] WOpen []) (Took q) ws w CKeep cl eq_refl eq_refl eq_refl (ex_intro _ d W) ltac:(discriminate) ltac:(discriminate)) as X. cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write app] in X.
        replace (if cl then Halted else m) with m in X by (unfold m, go; destruct cl; reflexivity). apply X; [unfold b, go; destruct cl; auto|destruct cl; [exact To|intros _ Y; discriminate Y]|discriminate|intros Y; discriminate Y].
      * exists s. rewrite E1, E2, E5. cbn [s_all s_end s_said]. do 5 (split; [assumption || reflexivity|]). split; [apply CO|]. cbn [s_write s_mode s_in] in *. unfold m, go in E7. destruct cl; cbn [Stands]; [rewrite E6; left; reflexivity|auto].
    + destruct (WR (mkSconn x r e [Took q] m b 1 [ws] [] w WLast [])) as (s & Rs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8); [|reflexivity|reflexivity|cbn; auto|].
      * eapply SR_step; [exact S1|]. exact (W_answer c (mkSconn x r e [Took q] m b 0 [] [] [] WOpen []) (Took q) ws w CClose true eq_refl eq_refl eq_refl (ex_intro _ d W) ltac:(discriminate) ltac:(auto) ltac:(auto) To ltac:(discriminate) ltac:(intros Y; discriminate Y)).
      * exists s. rewrite E1, E2, E5. do 5 (split; [assumption || reflexivity|]). split; [apply CO|]. cbn [Stands]. rewrite E6. left. reflexivity.
    + destruct (WR (mkSconn x r e [Took q] m b 1 [ws] [] w WSwitched [])) as (s & Rs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8); [|reflexivity|reflexivity|cbn; auto|].
      * eapply SR_step; [exact S1|]. exact (W_switch c (mkSconn x r e [Took q] m b 0 [] [] [] WOpen []) (Took q) ws w eq_refl eq_refl eq_refl eq_refl (ex_intro _ d W) ltac:(discriminate) (fun q0 E => ltac:(injection E as <-; exact (SW q r eq_refl eq_refl))) eq_refl).
      * exists s. rewrite E1, E2, E5. do 5 (split; [assumption || reflexivity|]). split; [apply CO|]. cbn [Stands]. rewrite E6, E8. auto.
  - pose proof (refused_status _ _ _ _ _ H) as I0. assert (NT : k <> CTunnel).
    { intros ->. pose proof (proj1 (refused_framing m _ I0)) as T. inversion W as [? ? ? U _ _|? ? C|? ? ? ? ? ? ? _ _ _ W']; subst; [|inversion W']. rewrite (tunnel_status _ _ _ _ _ _ (proj2 (U false) [])) in T. discriminate T. }
    destruct (begun_dec lv x) as [Bg|Id].
    2:{ (* the connection's own 408 *)
      destruct (IA eq_refl ltac:(discriminate)) as [Bg|[-> Ss]]; [destruct (idle_not_begun _ _ Id Bg)|]. injection Ss as Ss.
      assert (Bl : blank x = true) by exact (idle_blank _ _ Id).
      assert (S1 : SStep c s0 (mkSconn x x e [Idled m] Halted true 0 [] [] [] WOpen [])).
      { apply (W_take c s0 (Idled m) Halted x true eq_refl); [apply R1_idle; exact Bl|apply E_idle; [exact Bl|exact I|exact Am]]. }
      destruct (WR (mkSconn x x e [Idled m] Halted true 1 [[r]] [] w WLast [])) as (s & Rs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8); [|reflexivity|reflexivity|cbn; auto|].
      - eapply SR_step; [eapply SR_step; [exact R0|exact S1]|].
        exact (W_answer c (mkSconn x x e [Idled m] Halted true 0 [] [] [] WOpen []) (Idled m) [r] w k true eq_refl eq_refl eq_refl
          (ex_intro _ r (ex_intro _ d (conj eq_refl (conj Ss W)))) NT ltac:(auto) ltac:(auto) To ltac:(discriminate) ltac:(intros Y; discriminate Y)).
      - exists s. rewrite E1, E2, E5. do 5 (split; [assumption || reflexivity|]). split; [apply CO|]. cbn [Stands]. rewrite E6. left. reflexivity. }
    assert (MR : MayRefuse c e x (rsp_status r) m) by exact (conj H (conj Am (conj (fun _ => I) Bg))).
    assert (RA : RefusedAt lim lv x (rsp_status r)) by (exists x, [], e; rewrite app_nil_r; auto).
    assert (E1' : exists mo z b, SStep c s0 (mkSconn x z e [Refused (rsp_status r) m] mo b 0 [] [] [] WOpen []) /\ (b = true -> n = Stop /\ mo = Halted) /\ (n = Stop -> b = true) /\
      match n with Next r' => mo = Reading /\ z = r' | Drain => mo = Passing | Adrift => mo = Halted | _ => True end).
    { inversion Tn as [| |a|st' r' P|st' y r' N P|st' Ns N| |]; subst.
      - exists Halted, x, true. split; [apply (W_take c s0 (Refused _ m) Halted x true eq_refl); [apply R1_refuse; [exact RA|left; split; [reflexivity|auto]]|apply E_stops; exact MR]|auto].
      - exists Reading, r', false. split; [apply (W_take c s0 (Refused _ m) Reading r' false eq_refl); [apply R1_refuse; [exact RA|right; split; [apply passed_passed_by; assumption|reflexivity]]|apply E_goes; exact MR]|]. split; [discriminate|]. split; [discriminate|auto].
      - exists Passing, x, false. split; [apply (W_take c s0 (Refused _ m) Passing x false eq_refl); [apply R1_refuse; [exact RA|left; split; [reflexivity|auto]]|apply E_waits; assumption]|]. split; [discriminate|]. split; [discriminate|auto].
      - exists Halted, x, false. split; [apply (W_take c s0 (Refused _ m) Halted x false eq_refl); [apply R1_refuse; [exact RA|left; split; [reflexivity|auto]]|apply E_adrift; assumption]|]. split; [discriminate|]. split; [discriminate|auto]. }
    destruct E1' as (mo & z & b & S1 & B1 & B2 & Mo).
    destruct (WR (mkSconn x z e [Refused (rsp_status r) m] mo b 1 [[r]] [] w (if b then WLast else WOpen) [])) as (s & Rs & E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8); [|reflexivity|reflexivity|destruct b; cbn; auto|].
    + eapply SR_step; [eapply SR_step; [exact R0|exact S1]|].
      pose proof (W_answer c (mkSconn x z e [Refused (rsp_status r) m] mo b 0 [] [] [] WOpen []) (Refused (rsp_status r) m) [r] w k b eq_refl eq_refl eq_refl (ex_intro _ r (ex_intro _ d (conj eq_refl (conj eq_refl W)))) NT) as X.
      cbn [s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write app] in X. replace (if b then Halted else mo) with mo in X by (destruct b; [exact (proj2 (B1 eq_refl))|reflexivity]).
      apply X; [intros ->; apply B2, Kn; discriminate|auto|destruct b; [rewrite (proj1 (B1 eq_refl)) in To; exact To|intros _ Y; discriminate Y]|discriminate|intros Y; discriminate Y].
    + exists s. rewrite E1, E2, E5. do 5 (split; [assumption || reflexivity|]). split; [apply CO|]. cbn [s_write s_mode s_in] in *.
      destruct n; cbn [Stands].
      * destruct b; [destruct (B1 eq_refl); discriminate|]. destruct Mo as [-> ->]. auto.
      * destruct b; [destruct (B1 eq_refl); discriminate|]. rewrite Mo in E7. auto.
      * rewrite (B2 eq_refl) in E6. rewrite E6. left. reflexivity.
      * destruct b; [destruct (B1 eq_refl); discriminate|]. rewrite Mo in E7. auto.
      * inversion Tn.
  - exists (mkSconn x x e [] Halted false 0 [] [] [] WShut []). split; [eapply SR_step; [exact R0|exact (W_shut c s0 ltac:(discriminate))]|]. do 5 (split; [reflexivity|]). right. left. reflexivity.
  - exists s0. split; [exact R0|]. cbn. auto 10.
Qed.

(** ** After the end of the input (HF-F67)

    No octet arrives any more.  A refused message that is in the middle of
    being read past is never read past, unless all of it is in already:
    the server only halts. *)
Theorem ended_input c s s' : SRun c s s' -> s_end s <> EOpen -> s_all s' = s_all s /\ s_end s' = s_end s.
Proof.
  induction 1 as [|s1 s2 _ IH H]; intros N; [auto|]. destruct (IH N) as [A1 E1]. rewrite <- E1 in N.
  destruct H as [y E0 _|e E0 _| | | | | | | |]; cbn; try contradiction; split; congruence.
Qed.
Theorem ended_passing c s s' : SRun c s s' -> s_end s <> EOpen -> s_mode s = Passing -> (forall r, ~ PassedBy (k_proxy c) (s_in s) r) ->
  s_mode s' = Passing \/ s_mode s' = Halted.
Proof.
  intros R N M P. assert (G : (s_mode s' = Passing /\ s_in s' = s_in s /\ s_end s' <> EOpen) \/ s_mode s' = Halted).
  { induction R as [|s1 s2 _ IH H]; [left; auto|]. destruct IH as [(M1 & I1 & N1)|M1].
    - destruct H as [y E0 _|e E0 _|a m z b _ Rd _|m z _ Rd|a ws w k cl _ _ _ _ _ _ _ _ _|a ws w _ _ _ _ _ _| |v u _ _|_|_]; cbn; try contradiction.
      + rewrite M1 in Rd. inversion Rd.
      + rewrite M1, I1 in Rd. inversion Rd as [| | |z' r' Pz| | | |]; subst; [right; reflexivity|destruct (P _ Pz)].
      + destruct cl; [right; reflexivity|left; auto].
      + right; reflexivity.
      + destruct cl; [right; reflexivity|congruence].
      + left; auto.
      + right; reflexivity.
      + left; auto.
    - right. exact (proj2 (halted_step _ _ _ M1 H)). }
  destruct G as [(G & _)|G]; auto.
Qed.

(** ** A refusal in the log, where it was made (HF-F70)

    The [i]-th entry of the log, if a refusal, was made on octets [x] that
    begin where the first [i] entries end, as the connection then stood
    ([e]), for the method [AnswersFor] gives: the step that happened, not
    some refusal that the octets would permit. *)
Theorem log_refused_at c s i st a : SRun c sfresh s -> nth_error (s_log s) i = Some (Refused st a) ->
  exists e x z y, MayRefuse c e x st a /\ Sequence (k_proxy c) (k_lim c) (k_lv c) (s_all s) (firstn i (s_log s)) Reading y /\ y = x ++ z.
Proof.
  intros R. assert (G : forall i st a, nth_error (s_log s) i = Some (Refused st a) -> exists e x z, MayRefuse c e x st a /\
    forall y, Sequence (k_proxy c) (k_lim c) (k_lv c) (s_all s) (firstn i (s_log s)) Reading y -> y = x ++ z).
  { induction R as [|s1 s2 R1 IH H]; [intros i0 ? ? N; destruct i0; discriminate N|]. intros i0 st0 a0 N. pose proof (server_log _ _ R1) as Q1.
    destruct H as [y0 E0 _|e0 _ _|a1 m z b O Rd En|m z _ _|a1 ws w k cl _ _ _ _ _ _ _ _ _|a1 ws w _ _ _ _ _ _| |v u _ _|_|_]; cbn [s_all s_log] in N |- *;
      try exact (IH i0 st0 a0 N).
    - destruct (IH i0 st0 a0 N) as (e & x & z & M & U). exists e, x, (z ++ y0). split; [exact M|]. intros y K.
      destruct (sequence_split _ _ _ _ _ _ _ _ _ Q1 N) as (u & yo & _ & Ko & _).
      pose proof (sequence_more _ _ _ _ _ _ _ y0 Ko) as Ko'. rewrite (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ K Ko' eq_refl), (U _ Ko), <- app_assoc. reflexivity.
    - destruct (Nat.lt_ge_cases i0 (length (s_log s1))) as [L|L].
      + rewrite nth_error_app1 in N by exact L. rewrite firstn_app, (proj2 (Nat.sub_0_le i0 (length (s_log s1))) ltac:(lia)), app_nil_r. exact (IH i0 st0 a0 N).
      + rewrite nth_error_app2 in N by exact L. destruct (i0 - length (s_log s1)) as [|j] eqn:J; [|destruct j; discriminate N]. injection N as ->.
        assert (Ei : i0 = length (s_log s1)) by lia. subst i0. rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
        inversion En as [| st1 a1 MR| st1 a1 MR _| st1 a1 MR| st1 a1 MR _|]; subst. all: exists (s_end s1), (s_in s1), [].
        all: split; [assumption|]. all: intros y K.
        all: assert (Mr : s_mode s1 = Reading) by (inversion Rd; reflexivity). all: rewrite Mr in Q1.
        all: rewrite app_nil_r; exact (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ K Q1 eq_refl). }
  intros N. destruct (G i st a N) as (e & x & z & M & U). destruct (sequence_split _ _ _ _ _ _ _ _ _ (server_log _ _ R) N) as (u & y & _ & K & _).
  exists e, x, z, y. split; [exact M|]. split; [exact K|exact (U _ K)].
Qed.
