(** * HF-X-I, HFX02 and HFX07 (file HFXRun): a run of one HTTP/1.1
      connection, with the event of each step

    [HFConn.JStep] is HF's step of a connection with both ends in it.  A
    run of it says which states can be reached; what was done to reach
    them has to be read off afterwards.  Here each step comes with the
    event it is ([xev]), and an execution is the list of its events
    ([XRun]).

    No rule of the protocol is added.  A step is allowed when the action
    its event names is allowed by [HFConn.JStep], and by nothing else:

    - [xapply e b] is what event [e] does to the state [b], a function;
    - [xfacts e b] fixes what the event says beyond that: the number and
      the place of what was begun, read or generated.  They are functions
      of the state the step starts in, so no event can be given another
      number than the one it has;
    - [Occurs c d e b] is the conditions of the one HF action [e] names,
      for each of the 21 kinds of event, in the state it starts in;
    - [XStep] is the three together, and is a [JStep] by that very action
      ([xstep_jstep]).  An event cannot stand for another action that
      happens to leave the same state; [HFXEvents] has the cases.

    There is no condition on a run: not [HFMulti.Steady], nor anything
    about what a client should have read or a server should have written.

    - [xrun_jrun], [xstep_lift], [xlift]: every execution is a run of HF,
      and every step of every run of HF has its event, from the very
      states it was between ([xlift_from]: also when the first part is
      given);
    - [xrun_state]: the events alone give the state;
    - [xrun_split]: a beginning of an execution is an execution, and the
      rest leads from where it ended.

    This file and [HFXInst] do not know of any security definition. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti.
Import ListNotations.

Set Default Goal Selector "!".

(** ** One generated response

    [ri_group], [ri_ord]: the place of the group it belongs to, and its
    place in the group.  [ri_at]: where its text starts in the octets the
    server writes on this connection. *)
Record rinst := mkRinst { ri_group : nat; ri_ord : nat; ri_rsp : response; ri_text : bytes; ri_at : nat }.
Definition ri_span (g : rinst) : nat * nat := (ri_at g, ri_at g + length (ri_text g)).

(** The responses [ws] with the texts [us], one after another. *)
Fixpoint insts (i o a : nat) (ws : list response) (us : list bytes) : list rinst :=
  match ws, us with
  | r :: ws', u :: us' => mkRinst i o r u a :: insts i (S o) (a + length u) ws' us'
  | _, _ => []
  end.

(** [us] are texts of [ws], for a request of method [m]; only the last
    may end with the connection. *)
Inductive Cut (m : bytes) : list response -> list bytes -> Prop :=
| Cut_nil : Cut m [] []
| Cut_close r u : ByClose rstrict m u r -> Cut m [r] [u]
| Cut_cons r u k ws us : RspOctets rstrict m u r k -> Cut m ws us -> Cut m (r :: ws) (u :: us).

(** The method an entry's answer is written for. *)
Definition amethod (a : entry) : bytes := match a with Took q => req_method q | Refused _ m => m | Idled m => m end.

(** ** Events

    Client: octets come in; it sees the end; request [i] begins, its text
    from [a] on; octets go out; a response is read from [a] to [e] and
    recorded under request [i] ([fin]: the last one for it); one is
    refused and passed over; octets no request asked for are dropped; it
    sends no more; it closes.

    Server: octets come in; it sees the end; an entry of the log is made
    of the octets from [a] to [e]; the header section of request [i] is
    read; that request is given up before its content is in; octets are
    passed over; group [i] is answered with the new responses [gs]; or
    answered with a switch; one response is generated before the content
    is in; octets go out; the write side is shut; both are closed. *)
Inductive xev :=
| XcArrive (y : bytes) | XcEnd (e : ending)
| XcStart (i : nat) (q : request) (u : bytes) (a : nat)
| XcWrite (v : bytes)
| XcRead (i : nat) (r : response) (a e : nat) (fin : bool) (m : cmode)
| XcSkip (i st a e : nat) (fin : bool) (m : cmode)
| XcExtra (a e : nat)
| XcQuiet | XcClose
| XsArrive (y : bytes) | XsEnd (e : ending)
| XsTake (i : nat) (en : entry) (a e : nat) (m : smode) (due : bool)
| XsHead (i : nat) (q : request)
| XsDrop (i : nat) (q : request)
| XsPass (a e : nat) (m : smode)
| XsAnswer (i : nat) (gs : list rinst) (cl : bool)
| XsSwitch (i : nat) (gs : list rinst)
| XsEarly (g : rinst) (cl : bool)
| XsWrite (v : bytes)
| XsShut | XsGone.

(** The step is the client's or the server's. *)
Definition server_ev (e : xev) : bool :=
  match e with
  | XcArrive _ | XcEnd _ | XcStart _ _ _ _ | XcWrite _ | XcRead _ _ _ _ _ _ | XcSkip _ _ _ _ _ _ | XcExtra _ _ | XcQuiet | XcClose => false
  | _ => true
  end.

(** Where each end is in its input. *)
Definition kpos (k : cconn) : nat := length (c_all k) - length (c_in k).
Definition spos (s : sconn) : nat := length (s_all s) - length (s_in s).

(** ** What an event does *)
Definition with_mode (k : cconn) (m : cmode) : cconn :=
  mkCconn (c_all k) (c_in k) (c_end k) (c_sent k) (c_wait k) (c_got k) (c_out k) (c_left k) m.
Definition kapply (e : xev) (k : cconn) : cconn :=
  match e with
  | XcArrive y => mkCconn (c_all k ++ y) (c_in k ++ y) EOpen (c_sent k) (c_wait k) (c_got k) (c_out k) (c_left k) (c_mode k)
  | XcEnd e => mkCconn (c_all k) (c_in k) e (c_sent k) (c_wait k) (c_got k) (c_out k) (c_left k) (c_mode k)
  | XcStart _ q u _ => mkCconn (c_all k) (c_in k) (c_end k) (c_sent k ++ [q]) (c_wait k ++ [q]) (c_got k) (c_out k) u (if says_close (req_fields q) then MQuiet else MSend)
  | XcWrite v => mkCconn (c_all k) (c_in k) (c_end k) (c_sent k) (c_wait k) (c_got k) (c_out k ++ v) (skipn (length v) (c_left k)) (c_mode k)
  | XcRead i r a e fin m => mkCconn (c_all k) (skipn (e - a) (c_in k)) (c_end k) (c_sent k) (if fin then tl (c_wait k) else c_wait k) (c_got k ++ [(i, r)]) (c_out k) (c_left k) m
  | XcSkip _ _ a e fin m => mkCconn (c_all k) (skipn (e - a) (c_in k)) (c_end k) (c_sent k) (if fin then tl (c_wait k) else c_wait k) (c_got k) (c_out k) (c_left k) m
  | XcExtra a e => mkCconn (c_all k) (skipn (e - a) (c_in k)) (c_end k) (c_sent k) (c_wait k) (c_got k) (c_out k) (c_left k) (c_mode k)
  | XcQuiet => with_mode k MQuiet
  | XcClose => with_mode k MClosed
  | _ => k
  end.
Definition news (gs : list rinst) : list response := map ri_rsp gs.
Definition text_of (gs : list rinst) : bytes := concat (map ri_text gs).
Definition sapply (e : xev) (s : sconn) : sconn :=
  match e with
  | XsArrive y => mkSconn (s_all s ++ y) (s_in s ++ y) EOpen (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)
  | XsEnd e => mkSconn (s_all s) (s_in s) e (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)
  | XsTake _ en a e m b => mkSconn (s_all s) (skipn (e - a) (s_in s)) (s_end s) (s_log s ++ [en]) m b (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)
  | XsHead _ q => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (Bodying q) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)
  | XsDrop _ _ => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)
  | XsPass a e m => mkSconn (s_all s) (skipn (e - a) (s_in s)) (s_end s) (s_log s) m (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s)
  | XsAnswer _ gs cl => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if cl then Halted else s_mode s) (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ news gs]) (s_out s) (text_of gs) (if cl then WLast else WOpen) []
  | XsSwitch _ gs => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ news gs]) (s_out s) (text_of gs) WSwitched []
  | XsEarly g cl => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if cl then Halted else s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (ri_text g) (if cl then WLast else WOpen) (s_pre s ++ [(ri_rsp g, ri_text g)])
  | XsWrite v => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s ++ v) (skipn (length v) (s_left s)) (s_write s) (s_pre s)
  | XsShut => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WShut (s_pre s)
  | XsGone => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WGone (s_pre s)
  | _ => s
  end.
Definition xapply (e : xev) (b : cconn * sconn) : cconn * sconn := (kapply e (fst b), sapply e (snd b)).

(** ** What an event says *)
Definition Answers (s : sconn) (i : nat) (gs : list rinst) : Prop :=
  s_left s = [] /\ i = s_done s /\ gs = insts i (length (s_pre s)) (length (s_out s)) (news gs) (map ri_text gs) /\
  exists en, nth_error (s_log s) i = Some en /\ Cut (amethod en) (news gs) (map ri_text gs).
Definition xfacts (e : xev) (b : cconn * sconn) : Prop :=
  let k := fst b in let s := snd b in
  match e with
  | XcStart i q u a => i = length (c_sent k) /\ a = length (c_out k) /\ c_left k = [] /\ exists cl, ReqOctets strict u q cl
  | XcWrite v => exists u, c_left k = v ++ u
  | XcRead i r a e fin _ => i = c_owner k /\ a = kpos k /\ a < e <= length (c_all k) /\ exists q os, c_wait k = q :: os /\ fin = is_final q r
  | XcSkip i st a e fin _ => i = c_owner k /\ a = kpos k /\ a <= e <= length (c_all k) /\ exists q os, c_wait k = q :: os /\ fin = negb (interim_up (offers_upgrade q) st)
  | XcExtra a e => a = kpos k /\ e = length (c_all k) /\ c_wait k = []
  | XsTake i _ a e _ _ => i = length (s_log s) /\ a = spos s /\ a <= e <= length (s_all s)
  | XsHead i q => i = length (s_log s) /\ s_mode s = Reading
  | XsDrop i q => i = length (s_log s) /\ s_mode s = Bodying q
  | XsPass a e _ => a = spos s /\ a <= e <= length (s_all s) /\ forall q, s_mode s <> Bodying q
  | XsAnswer i gs _ => Answers s i gs
  | XsSwitch i gs => Answers s i gs
  | XsEarly g _ => s_left s = [] /\ ri_group g = s_done s /\ s_done s = length (s_log s) /\ ri_ord g = length (s_pre s) /\ ri_at g = length (s_out s) /\
      exists q, s_mode s = Bodying q /\ Cut (req_method q) [ri_rsp g] [ri_text g]
  | XsWrite v => exists u, s_left s = v ++ u
  | _ => True
  end.

(** ** When an event may be written down

    [KOccurs c e k] and [SOccurs d e s] are the conditions of the one
    action of [HFClientConn.KStep] or [HFServerConn.SStep] that [e] names,
    in the state the action starts in, about the very request, response,
    octets and mode [e] speaks of.  That a step has the effect [e] would
    have had is not enough: an empty write is not a response passed over,
    the reading of a header section is not octets passed over, and an
    arrival is not an ending.  Every event is listed; none is let through
    by a default. *)
Definition KOccurs (c : ccfg) (e : xev) (k : cconn) : Prop :=
  match e with
  | XcArrive _ => c_end k = EOpen /\ c_mode k <> MClosed
  | XcEnd e => c_end k = EOpen /\ e <> EOpen
  | XcStart _ q u _ => c_mode k = MSend /\ c_left k = [] /\ c_end k = EOpen /\ (exists cl, ReqOctets strict u q cl) /\
      SaysAlways (c_persist c) (req_fields q) /\ (c_wait k = [] -> c_in k = [])
  | XcWrite v => reads k /\ exists u, c_left k = v ++ u
  | XcRead _ r a e fin m => reads k /\ exists q os ck, c_wait k = q :: os /\
      ClientSays (c_role c) (c_end k) (req_method q) (c_in k) (CRead r (skipn (e - a) (c_in k)) ck) /\ fin = is_final q r /\
      m = (if fin then match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end
           else if says_close (rsp_fields r) then MClosed else c_mode k)
  | XcSkip _ st a e fin m => reads k /\ exists q os, c_wait k = q :: os /\
      ClientSays (c_role c) (c_end k) (req_method q) (c_in k) CRefuse /\ Skipped (req_method q) (c_in k) st (skipn (e - a) (c_in k)) /\
      fin = negb (interim_up (offers_upgrade q) st) /\ m = (if fin then after_final q (c_mode k) else c_mode k)
  | XcExtra a e => reads k /\ c_wait k = [] /\ skipn (e - a) (c_in k) = [] /\ exists n, Unowned (c_lv c) (c_in k) n /\ n <> CStop
  | XcQuiet => c_mode k = MSend
  | XcClose => True
  | XsArrive _ | XsEnd _ | XsTake _ _ _ _ _ _ | XsHead _ _ | XsDrop _ _ | XsPass _ _ _ | XsAnswer _ _ _ | XsSwitch _ _ | XsEarly _ _ | XsWrite _ | XsShut | XsGone => False
  end.
Definition SOccurs (d : scfg) (e : xev) (s : sconn) : Prop :=
  match e with
  | XsArrive _ => s_end s = EOpen /\ s_write s <> WGone
  | XsEnd e => s_end s = EOpen /\ e <> EOpen
  | XsTake _ en a e m due => s_write s = WOpen /\ Reads1 (k_proxy d) (k_lim d) (k_lv d) (s_mode s) (s_in s) (Some en) m (skipn (e - a) (s_in s)) /\
      Ends d (s_end s) (s_in s) en m due
  | XsHead _ q => s_write s = WOpen /\ s_mode s = Reading /\ HeadOf (s_in s) q
  | XsDrop _ q => s_write s = WOpen /\ s_mode s = Bodying q
  | XsPass a e m => s_write s = WOpen /\
      (s_mode s = Passing /\ PassedBy (k_proxy d) (s_in s) (skipn (e - a) (s_in s)) /\ m = Reading \/      (* a refused request, to its end *)
       (forall q, s_mode s <> Bodying q) /\ e = a /\ m = Halted)                                          (* it reads no further *)
  | XsAnswer _ gs cl => s_write s = WOpen /\ s_left s = [] /\ exists a k, nth_error (s_log s) (s_done s) = Some a /\
      Replied a (map fst (s_pre s) ++ news gs) (pre_text (s_pre s) ++ text_of gs) k /\ k <> CTunnel /\ (k = CClose -> cl = true) /\
      (s_due s = true -> S (s_done s) = length (s_log s) -> cl = true) /\
      Told (k_lv d) (map fst (s_pre s) ++ news gs) (if cl then Stop else Next []) /\
      SaysAlways (k_persist d) (rsp_fields (last (map fst (s_pre s) ++ news gs) none_yet)) /\
      (pre_final (s_pre s) = true -> news gs = [] /\ text_of gs = [])
  | XsSwitch _ gs => s_write s = WOpen /\ s_left s = [] /\ exists a, nth_error (s_log s) (s_done s) = Some a /\ S (s_done s) = length (s_log s) /\
      Replied a (map fst (s_pre s) ++ news gs) (pre_text (s_pre s) ++ text_of gs) CTunnel /\
      (rsp_status (last (map fst (s_pre s) ++ news gs) none_yet) <> 101 -> SaysAlways (k_persist d) (rsp_fields (last (map fst (s_pre s) ++ news gs) none_yet))) /\
      (forall q, a = Took q -> SwitchOk q (map fst (s_pre s) ++ news gs)) /\ pre_final (s_pre s) = false
  | XsEarly g cl => s_write s = WOpen /\ s_left s = [] /\ s_done s = length (s_log s) /\ pre_final (s_pre s) = false /\
      exists q k, s_mode s = Bodying q /\ RspOctets rstrict (req_method q) (ri_text g) (ri_rsp g) k /\ k <> CTunnel /\
      (interim (rsp_status (ri_rsp g)) = true -> 1 <= snd (req_version q) /\ says_close (rsp_fields (ri_rsp g)) = false /\ cl = false) /\
      (k = CClose -> cl = true) /\
      (cl = true -> Told (k_lv d) (map fst (s_pre s) ++ [ri_rsp g]) Stop /\ SaysAlways (k_persist d) (rsp_fields (ri_rsp g)))
  | XsWrite v => (exists u, s_left s = v ++ u) /\ (s_write s = WOpen \/ s_write s = WLast \/ s_write s = WSwitched)
  | XsShut => s_write s <> WGone
  | XsGone => s_write s = WShut
  | XcArrive _ | XcEnd _ | XcStart _ _ _ _ | XcWrite _ | XcRead _ _ _ _ _ _ | XcSkip _ _ _ _ _ _ | XcExtra _ _ | XcQuiet | XcClose => False
  end.
(** With what [HFConn.JStep] asks of the two ends together: what came in
    here is what went out there, and an ending seen is one that was made. *)
Definition Occurs (c : ccfg) (d : scfg) (e : xev) (b : cconn * sconn) : Prop :=
  let k := fst b in let s := snd b in let k' := kapply e k in let s' := sapply e s in
  if server_ev e
  then SOccurs d e s /\ Begins (s_all s') (c_out k) /\ FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k)
  else KOccurs c e k /\ Begins (c_all k') (s_out s) /\ FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s).

(** ** The execution

    [EventStep c d b e b']: from [b] to [b'] by the action [e] names.
    It does not mention [JStep]; that every such step is one of HF's is
    [xstep_jstep], and there the constructor used is the one named. *)
Definition EventStep (c : ccfg) (d : scfg) (b : cconn * sconn) (e : xev) (b' : cconn * sconn) : Prop :=
  Occurs c d e b /\ b' = xapply e b /\ xfacts e b.
Definition XStep := EventStep.

Lemma skipn_cut (u x : bytes) n : n = length u -> skipn n (u ++ x) = x.
Proof. intros ->. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Theorem kevent_step c e k s : KOccurs c e k -> xfacts e (k, s) -> KStep c k (kapply e k).
Proof.
  destruct e; cbn [KOccurs]; intros H Fa; try contradiction; cbn [kapply with_mode].
  - destruct H. apply K_arrive; assumption.
  - destruct H. apply K_end; assumption.
  - destruct H as (M & L & E & (cl & U) & Sa & J). exact (K_start _ _ _ _ _ M L E U Sa J).
  - destruct H as (Rd & u & L). rewrite L, skipn_cut by reflexivity. exact (K_write _ _ _ _ Rd L).
  - destruct H as (Rd & q & os & ck & W & Cs & Ef & ->). cbn [xfacts fst snd] in Fa. destruct Fa as (-> & _). destruct fin.
    + rewrite W. cbn [tl]. exact (K_final _ _ _ _ _ _ _ Rd W Cs (eq_sym Ef)).
    + exact (K_interim _ _ _ _ _ _ _ Rd W Cs (eq_sym Ef)).
  - destruct H as (Rd & q & os & W & Cs & Sk & Ef & ->). pose proof (K_skip _ _ _ _ _ _ Rd W Cs Sk) as X.
    destruct (interim_up (offers_upgrade q) st); cbn [negb] in Ef; subst fin; [exact X|]. rewrite W. cbn [tl]. exact X.
  - destruct H as (Rd & W & E & n & U & N). rewrite E, W. exact (K_extra _ _ _ Rd W U N).
  - exact (K_quiet _ _ H).
  - apply K_close.
Qed.
Theorem sevent_step d e k s : SOccurs d e s -> xfacts e (k, s) -> SStep d s (sapply e s).
Proof.
  destruct e; cbn [SOccurs]; intros H Fa; try contradiction; cbn [sapply].
  - destruct H. apply W_arrive; assumption.
  - destruct H. apply W_end; assumption.
  - destruct H as (O & Rd & En). exact (W_take _ _ _ _ _ _ O Rd En).
  - destruct H as (O & M & Hq). apply W_pass; [exact O|]. rewrite M. apply R1_head. exact Hq.
  - destruct H as (O & M). apply W_pass; [exact O|]. rewrite M. apply R1_drop.
  - destruct H as (O & [(M & P & ->)|(_ & -> & ->)]); (apply W_pass; [exact O|]).
    + rewrite M. apply R1_passed. exact P.
    + rewrite Nat.sub_diag. apply R1_halt.
  - destruct H as (O & L & a & k0 & N & Rp & T0 & Cc & Cd & To & Sa & Pf). exact (W_answer _ _ _ _ _ _ _ O L N Rp T0 Cc Cd To Sa Pf).
  - destruct H as (O & L & a & N & Ls & Rp & Sa & Sw & Pf). exact (W_switch _ _ _ _ _ O L N Ls Rp Sa Sw Pf).
  - destruct H as (O & L & Dq & Pf & q & k0 & M & Ro & T0 & Ir & Cc & Cl). exact (W_early _ _ _ _ _ _ _ O L M Dq Pf Ro T0 Ir Cc Cl).
  - destruct H as ((u & L) & O). rewrite L, skipn_cut by reflexivity. exact (W_write _ _ _ _ L O).
  - apply W_shut. exact H.
  - apply W_gone. exact H.
Qed.
Lemma kapply_server e k : server_ev e = true -> kapply e k = k.
Proof. destruct e; intros E; try discriminate E; reflexivity. Qed.
Lemma sapply_client e s : server_ev e = false -> sapply e s = s.
Proof. destruct e; intros E; try discriminate E; reflexivity. Qed.
(** The step of the end the event is of; the other end stays. *)
Lemma xstep_acts c d b e b' : XStep c d b e b' ->
  if server_ev e
  then fst b' = fst b /\ SStep d (snd b) (snd b') /\ Begins (s_all (snd b')) (c_out (fst b)) /\ FinFrom (s_end (snd b)) (s_end (snd b')) (SendEnded (fst b)) (s_all (snd b')) (c_out (fst b))
  else snd b' = snd b /\ KStep c (fst b) (fst b') /\ Begins (c_all (fst b')) (s_out (snd b)) /\ FinFrom (c_end (fst b)) (c_end (fst b')) (WriteEnded (snd b)) (c_all (fst b')) (s_out (snd b)).
Proof.
  destruct b as [k s]. intros (O & -> & Fa). unfold Occurs, xapply in *. cbn [fst snd] in *. destruct (server_ev e) eqn:E; destruct O as (O & B & F).
  - split; [exact (kapply_server _ _ E)|]. split; [exact (sevent_step _ _ _ _ O Fa)|auto].
  - split; [exact (sapply_client _ _ E)|]. split; [exact (kevent_step _ _ _ _ O Fa)|auto].
Qed.
Theorem xstep_jstep c d b e b' : XStep c d b e b' -> JStep c d b b'.
Proof.
  intros H%xstep_acts. destruct b as [k s], b' as [k' s']. cbn [fst snd] in H. destruct (server_ev e); destruct H as (-> & S1 & B & F).
  - exact (J_server _ _ _ _ _ S1 B F).
  - exact (J_client _ _ _ _ _ S1 B F).
Qed.
Lemma xstep_parts c d b e b' : XStep c d b e b' -> JStep c d b b' /\ b' = xapply e b /\ xfacts e b.
Proof. intros S1. split; [exact (xstep_jstep _ _ _ _ _ S1)|exact (proj2 S1)]. Qed.

Inductive XRun (c : ccfg) (d : scfg) : list xev -> cconn * sconn -> Prop :=
| XR_here : XRun c d [] jfresh
| XR_step t b e b' : XRun c d t b -> XStep c d b e b' -> XRun c d (t ++ [e]) b'.

Definition replay (t : list xev) : cconn * sconn := fold_left (fun b e => xapply e b) t jfresh.
Lemma replay_snoc t e : replay (t ++ [e]) = xapply e (replay t).
Proof. unfold replay. rewrite fold_left_app. reflexivity. Qed.

(** The steps the events were: the states before and after each. *)
Fixpoint steps_from (b : cconn * sconn) (t : list xev) : list ((cconn * sconn) * (cconn * sconn)) :=
  match t with [] => [] | e :: t => (b, xapply e b) :: steps_from (xapply e b) t end.
Definition steps (t : list xev) := steps_from jfresh t.
Lemma steps_from_app b t t' : steps_from b (t ++ t') = steps_from b t ++ steps_from (fold_left (fun b e => xapply e b) t b) t'.
Proof. revert b. induction t as [|e t IH]; intros b; [reflexivity|]. cbn [app steps_from fold_left]. f_equal. apply IH. Qed.
Lemma steps_snoc t e : steps (t ++ [e]) = steps t ++ [(replay t, xapply e (replay t))].
Proof. unfold steps. rewrite steps_from_app. reflexivity. Qed.

Theorem xrun_state c d t b : XRun c d t b -> b = replay t.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & _)]; [reflexivity|]. rewrite replay_snoc, <- IH. reflexivity. Qed.

(** *** Forgetting the events *)
Theorem xrun_jrun c d t b : XRun c d t b -> JRun c d jfresh b.
Proof. induction 1 as [|t b e b' _ IH H%xstep_jstep]; [apply JR_here|exact (JR_step _ _ _ _ _ IH H)]. Qed.

Theorem xrun_split c d t t' b : XRun c d (t ++ t') b -> exists b0, XRun c d t b0 /\ JRun c d b0 b.
Proof.
  revert b. induction t' as [|e t' IH] using rev_ind; intros b R.
  - rewrite app_nil_r in R. exists b. split; [exact R|apply JR_here].
  - rewrite app_assoc in R. inversion R as [E|t0 b0 e0 b1 R0 H%xstep_jstep E]; [destruct (t ++ t'); discriminate E|].
    apply app_inj_tail in E as [-> ->]. subst b1. destruct (IH _ R0) as (b2 & R2 & J). exists b2. split; [exact R2|exact (JR_step _ _ _ _ _ J H)].
Qed.
Lemma xrun_last c d t e b : XRun c d (t ++ [e]) b -> exists b0, XRun c d t b0 /\ XStep c d b0 e b.
Proof.
  intros R. inversion R as [E|t0 b0 e0 b1 R0 H E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto.
Qed.

(** *** Every step has its event *)
Lemma cut_wrote m up ws w dd k : Wrote m up ws w dd k -> exists us, Cut m ws us /\ concat us = w.
Proof.
  induction 1 as [r u k U _ _|r u C|r u k0 ws w dd k U _ _ _ (us & C & <-)].
  - exists [u]. split; [exact (Cut_cons _ _ _ _ _ _ U (Cut_nil _))|apply app_nil_r].
  - exists [u]. split; [exact (Cut_close _ _ _ C)|apply app_nil_r].
  - exists (u :: us). split; [exact (Cut_cons _ _ _ _ _ _ U C)|reflexivity].
Qed.
Lemma cut_len m ws us : Cut m ws us -> length ws = length us.
Proof. induction 1; cbn; congruence. Qed.

Lemma insts_rsp i o a ws us : length ws = length us -> news (insts i o a ws us) = ws.
Proof. revert o a us. induction ws as [|r ws IH]; intros o a [|u us] L; try discriminate L; [reflexivity|]. unfold news in *. cbn. f_equal. apply IH. cbn in L. lia. Qed.
Lemma insts_text i o a ws us : length ws = length us -> map ri_text (insts i o a ws us) = us.
Proof. revert o a us. induction ws as [|r ws IH]; intros o a [|u us] L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. cbn in L. lia. Qed.
Lemma insts_app i o a ws us ws' us' : length ws = length us ->
  insts i o a (ws ++ ws') (us ++ us') = insts i o a ws us ++ insts i (o + length ws) (a + length (concat us)) ws' us'.
Proof.
  revert o a us. induction ws as [|r ws IH]; intros o a [|u us] L; try discriminate L; cbn [app insts length concat].
  - rewrite !Nat.add_0_r. reflexivity.
  - f_equal. rewrite IH by (cbn in L; lia). rewrite length_app. f_equal. f_equal; lia.
Qed.

(** The responses written before the content belong to a request whose
    header section the server read; no other entry has any. *)
Definition PreFrom (k : cconn) (s : sconn) : Prop :=
  s_pre s <> [] -> (exists q, nth_error (c_sent k) (s_done s) = Some q /\ PreWell (req_method q) (s_pre s)) /\
    (forall a, nth_error (s_log s) (s_done s) = Some a -> exists q, a = Took q) /\ s_done s <= length (s_log s) /\
    (s_done s = length (s_log s) -> (exists q, s_mode s = Bodying q) \/ s_mode s = Halted).

Lemma prefrom_step c d b b' : JRun c d jfresh b -> JStep c d b b' -> PreFrom (fst b) (snd b) -> PreFrom (fst b') (snd b').
Proof.
  intros R H P. pose proof (JR_step _ _ _ _ _ R H) as R'. destruct H as [k k' s S1 B F|k s s' S1 B F]; cbn [fst snd] in *; unfold PreFrom in *; intros Np.
  - destruct (P Np) as ((q & Nq & W) & Rest). split; [|exact Rest]. exists q. split; [exact (grows_nth _ _ _ _ (kstep_grows _ _ _ S1) Nq)|exact W].
  - destruct S1 as [y E G0|e E Ne|a m z b O R0 En|m z O R0|a ws w kk cl O L N Rp T0 Cc Cd To Sa Pf|a ws w O L N Ls' Rp Sa Sw Pf|q r t k0 cl O L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O|G0|G0];
      cbn [s_pre s_log s_done s_mode] in *; try exact (P Np); try (destruct (Np eq_refl); fail).
    + destruct (P Np) as (Q & T & D & M). split; [exact Q|]. split; [|split; [rewrite length_app; lia|rewrite length_app; cbn [length]; lia]].
      intros a0 N0. destruct (Nat.eq_dec (s_done s) (length (s_log s))) as [E|E].
      * rewrite E, nth_error_app2, Nat.sub_diag in N0 by lia. injection N0 as <-.
        destruct (M E) as [(q & Mq)|Mq]; rewrite Mq in R0; inversion R0; subst; eauto.
      * rewrite nth_error_app1 in N0 by lia. exact (T _ N0).
    + destruct (P Np) as (Q & T & D & M). split; [exact Q|]. split; [exact T|]. split; [exact D|]. intros E.
      destruct (M E) as [(q & Mq)|Mq]; rewrite Mq in R0; inversion R0; auto.
    + destruct (conn_head _ _ _ _ _ R Mq) as (q' & Nq & Em & _). rewrite <- Dq in Nq.
      split; [|split; [intros a Na; rewrite Dq in Na; assert (X : nth_error (s_log s) (length (s_log s)) <> None) by congruence; apply nth_error_Some in X; lia|]].
      * exists q'. split; [exact Nq|]. rewrite Em.
        assert (W : PreWell (req_method q) (s_pre s)).
        { destruct (s_pre s) as [|x l] eqn:Ep; [constructor|]. destruct (P ltac:(discriminate)) as ((q1 & Nq1 & W) & _). rewrite Nq in Nq1. injection Nq1 as <-. rewrite <- Em. exact W. }
        apply (prewell_snoc _ _ _ _ k0 W Pf Ro); [intros X; exact (T0 (rsp101_tunnel' _ _ _ _ _ Ro X))|intros X; exact (proj1 (proj2 (Ir X)))].
      * split; [lia|]. intros _. destruct cl; eauto.
    + destruct (P Np) as (Q & T & D & M). auto.
Qed.
Theorem jrun_prefrom c d b : JRun c d jfresh b -> PreFrom (fst b) (snd b).
Proof. induction 1 as [|b b' R IH H]; [intros N; destruct (N eq_refl)|exact (prefrom_step _ _ _ _ R H IH)]. Qed.

(** The new part of an answered group, in its texts. *)
Lemma answer_cut c d k s a ws w kk : JRun c d jfresh (k, s) -> nth_error (s_log s) (s_done s) = Some a ->
  Replied a (map fst (s_pre s) ++ ws) (pre_text (s_pre s) ++ w) kk -> (pre_final (s_pre s) = true -> ws = [] /\ w = []) ->
  exists us, Cut (amethod a) ws us /\ concat us = w.
Proof.
  intros R N Rp Pf. pose proof (jrun_prefrom _ _ _ R) as P. cbn [fst snd] in P.
  destruct (pre_final (s_pre s)) eqn:F; [destruct (Pf eq_refl) as [-> ->]; exists []; split; [constructor|reflexivity]|].
  destruct (s_pre s) as [|x l] eqn:Ep.
  - cbn [map app pre_text concat] in Rp. destruct a as [q|st m|m]; [destruct Rp as (dd & W)|destruct Rp as (r & dd & -> & _ & W)|destruct Rp as (r & dd & -> & _ & W)]; exact (cut_wrote _ _ _ _ _ _ W).
  - rewrite <- Ep in *. destruct (P ltac:(rewrite Ep; discriminate)) as ((q & Nq & W) & T & _). destruct (T _ N) as (q' & ->).
    destruct (conn_requests _ _ _ _ _ _ R N) as (q0 & Nq0 & X & _). rewrite Nq in Nq0. injection Nq0 as <-. destruct Rp as (dd & Wr). cbn [amethod].
    rewrite (proj1 X) in W. exact (cut_wrote _ _ _ _ _ _ (wrote_strip _ _ _ _ _ _ _ _ (forall_itext _ _ (prewell_open _ _ W F)) Wr)).
Qed.

Lemma answers_insts s i a ws us : s_left s = [] -> i = s_done s -> nth_error (s_log s) i = Some a -> Cut (amethod a) ws us ->
  let gs := insts i (length (s_pre s)) (length (s_out s)) ws us in Answers s i gs /\ news gs = ws /\ text_of gs = concat us.
Proof.
  intros Lf E N C gs. pose proof (cut_len _ _ _ C) as L. unfold Answers, text_of, gs. rewrite (insts_rsp _ _ _ _ _ L), (insts_text _ _ _ _ _ L). eauto 10.
Qed.

(** What a server's read leaves is an end of what it had. *)
Lemma reads1_cut px lim lv m z o m' z' : Reads1 px lim lv m z o m' z' -> exists u, z = u ++ z'.
Proof.
  assert (Rq : forall z q r c, Req lenient_req z q r c -> exists u, z = u ++ r) by (intros ? ? ? ? H; apply req_octets in H as (u & E & _); eauto).
  intros R. destruct R as [m z|q r c m z H _|st a m z r _ [[-> _]|[P _]]|z r P|z a _|q z _|q r c m z H _|q z]; try (exists []; reflexivity).
  - exact (Rq _ _ _ _ H).
  - destruct (passed_by_cut _ _ _ P) as (u & E & _). eauto.
  - destruct (passed_by_cut _ _ _ P) as (u & E & _). eauto.
  - exact (Rq _ _ _ _ H).
Qed.

Lemma kpos_at k u : c_all k = u ++ c_in k -> kpos k = length u.
Proof. intros E. unfold kpos. rewrite E, length_app. lia. Qed.

(** The client takes [u] from its input: from where, to where, and what
    is left. *)
Lemma client_takes k u x' : (exists v, c_all k = v ++ c_in k) -> c_in k = u ++ x' ->
  kpos k <= kpos k + length u <= length (c_all k) /\ skipn (kpos k + length u - kpos k) (c_in k) = x'.
Proof.
  intros (v & E) Eu. rewrite (kpos_at _ _ E). split; [rewrite E, Eu, !length_app; lia|]. rewrite Eu. apply skipn_cut. lia.
Qed.
Lemma srun_suffix d s : SRun d sfresh s -> exists v, s_all s = v ++ s_in s.
Proof.
  induction 1 as [|s1 s2 _ (v & IH) H]; [exists []; reflexivity|].
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd| | | | | |]; cbn [s_all s_in]; try (exists v; exact IH).
  - exists v. rewrite IH, app_assoc. reflexivity.
  - destruct (reads1_cut _ _ _ _ _ _ _ _ Rd) as (u & Eu). exists (v ++ u). rewrite IH, Eu, app_assoc. reflexivity.
  - destruct (reads1_cut _ _ _ _ _ _ _ _ Rd) as (u & Eu). exists (v ++ u). rewrite IH, Eu, app_assoc. reflexivity.
Qed.
Lemma server_takes d s u z : SRun d sfresh s -> s_in s = u ++ z ->
  spos s <= spos s + length u <= length (s_all s) /\ skipn (spos s + length u - spos s) (s_in s) = z.
Proof.
  intros R Eu. destruct (srun_suffix _ _ R) as (v & E).
  assert (P : spos s = length v) by (unfold spos; rewrite E, length_app; lia).
  split; [rewrite P, E, Eu, !length_app; lia|]. rewrite Eu. apply skipn_cut. lia.
Qed.

Lemma client_takes_read ro e m x r x' k : ClientSays ro e m x (CRead r x' k) -> exists u, x = u ++ x' /\ u <> [].
Proof.
  intros H. destruct (client_reads _ _ _ _ _ _ _ H) as [(u & E & U)|(_ & _ & -> & _)]; [exists u; split; [exact E|exact (proj1 (U false))]|].
  exists x. split; [symmetry; apply app_nil_r|exact (read_nonempty _ _ _ _ _ _ _ H)].
Qed.
Lemma skipped_octets m x st x' : Skipped m x st x' -> exists u, x = u ++ x' /\ u <> [].
Proof.
  intros Sk. destruct Sk as (minor & rs & fs & x1 & b & tr & Hh & B & _). destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (v & E & Nv & _). remember CKeep as ck eqn:Ek.
  destruct B as [? _|? _ _|? _ _ _ _|? _ _ _ _ _|? ? ? ? f _ _ _ Bd]; try discriminate Ek; [exists v; auto|].
  destruct (body_cut _ _ _ _ _ _ _ _ Bd) as (w & -> & _). exists (v ++ w). rewrite E, <- app_assoc. split; [reflexivity|]. destruct v; [congruence|discriminate].
Qed.

(** One goal for each condition. *)
Local Ltac parts := repeat first [assumption|match goal with |- _ /\ _ => split end]; eauto.

Lemma kstep_event c k k' s : KInv c k -> KStep c k k' -> exists e, server_ev e = false /\ k' = kapply e k /\ sapply e s = s /\ xfacts e (k, s) /\ KOccurs c e k.
Proof.
  intros KI H. pose proof (ki_suffix _ _ KI) as Sx.
  destruct H as [y E G|e E Ne|q u cl M L Ee U Sa J|v u Rd L|q os r x' k0 Rd Ew Cs Ff|q os r x' k0 Rd Ew Cs Ff|q os st x' Rd Ew Cs Sk|n Rd Ew U N|M|].
  - exists (XcArrive y). cbn. parts.
  - exists (XcEnd e). cbn. parts.
  - exists (XcStart (length (c_sent k)) q u (length (c_out k))). cbn. parts.
  - exists (XcWrite v). cbn. rewrite L, skipn_cut by reflexivity. parts.
  - destruct (client_takes_read _ _ _ _ _ _ _ Cs) as (u & Eu & Nu). destruct (client_takes _ _ _ Sx Eu) as [Le Es].
    exists (XcRead (c_owner k) r (kpos k) (kpos k + length u) false (if says_close (rsp_fields r) then MClosed else c_mode k)).
    split; [reflexivity|]. cbn [kapply sapply xfacts fst snd]. cbn [KOccurs]. rewrite Es. split; [reflexivity|]. split; [reflexivity|].
    split; [split; [reflexivity|]; split; [reflexivity|]; split; [destruct u; [contradiction|cbn [length] in *; lia]|]; exists q, os; parts|].
    split; [exact Rd|]. exists q, os, k0. auto.
  - destruct (client_takes_read _ _ _ _ _ _ _ Cs) as (u & Eu & Nu). destruct (client_takes _ _ _ Sx Eu) as [Le Es].
    exists (XcRead (c_owner k) r (kpos k) (kpos k + length u) true (match k0 with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end)).
    split; [reflexivity|]. cbn [kapply sapply xfacts fst snd]. cbn [KOccurs]. rewrite Es, Ew. split; [reflexivity|]. split; [reflexivity|].
    split; [split; [reflexivity|]; split; [reflexivity|]; split; [destruct u; [contradiction|cbn [length] in *; lia]|]; exists q, os; parts|].
    split; [exact Rd|]. exists q, os, k0. auto.
  - destruct (skipped_octets _ _ _ _ Sk) as (u & Eu & _). destruct (client_takes _ _ _ Sx Eu) as [Le Es].
    exists (XcSkip (c_owner k) st (kpos k) (kpos k + length u) (negb (interim_up (offers_upgrade q) st)) (if interim_up (offers_upgrade q) st then c_mode k else after_final q (c_mode k))).
    split; [reflexivity|]. cbn [kapply sapply xfacts fst snd]. cbn [KOccurs]. rewrite Es, Ew. split; [destruct (interim_up _ _); reflexivity|]. split; [reflexivity|].
    split; [split; [reflexivity|]; split; [reflexivity|]; split; [exact Le|]; exists q, os; parts|].
    split; [exact Rd|]. exists q, os. split; [reflexivity|]. split; [exact Cs|]. split; [exact Sk|]. split; [reflexivity|]. destruct (interim_up _ _); reflexivity.
  - destruct (client_takes k (c_in k) [] Sx (eq_sym (app_nil_r _))) as [Le Es]. destruct Sx as (v & E).
    assert (Ea : kpos k + length (c_in k) = length (c_all k)) by (rewrite (kpos_at _ _ E), E, length_app; lia). rewrite Ea in *.
    exists (XcExtra (kpos k) (length (c_all k))). split; [reflexivity|]. cbn [kapply sapply xfacts fst snd]. cbn [KOccurs]. rewrite Es, Ew. parts.
  - exists XcQuiet. cbn. parts.
  - exists XcClose. cbn. parts.
Qed.

Lemma sstep_event c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> exists e, server_ev e = true /\ s' = sapply e s /\ kapply e k = k /\ xfacts e (k, s) /\ SOccurs d e s.
Proof.
  intros J H. destruct (conn_ends _ _ _ _ J) as (_ & R & _).
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w kk cl O L N Rp T0 Cc Cd To Sa Pf|a ws w O L N Ls Rp Sa Sw Pf|q r t k0 cl O L Mq Dq Pf Ro T0 Ir Cc Cl|v u L O|G|G].
  - exists (XsArrive y). cbn. parts.
  - exists (XsEnd e). cbn. parts.
  - destruct (reads1_cut _ _ _ _ _ _ _ _ Rd) as (u & Eu). destruct (server_takes _ _ _ _ R Eu) as [Le Es].
    exists (XsTake (length (s_log s)) a (spos s) (spos s + length u) m b). split; [reflexivity|]. cbn [kapply sapply xfacts fst snd SOccurs]. rewrite Es. parts.
  - destruct (reads1_cut _ _ _ _ _ _ _ _ Rd) as (u & Eu). destruct (server_takes _ _ _ _ R Eu) as [Le Es].
    assert (Q : (exists q, s_mode s = Bodying q) \/ forall q, s_mode s <> Bodying q) by (destruct (s_mode s); eauto; right; discriminate).
    destruct Q as [(q & Q)|Q].
    + exists (XsDrop (length (s_log s)) q). split; [reflexivity|]. cbn [kapply sapply xfacts fst snd]. cbn [SOccurs]. rewrite Q in Rd. inversion Rd; subst; parts.
    + assert (X : (exists q, m = Bodying q) \/ forall q, m <> Bodying q) by (destruct m; eauto; right; discriminate). destruct X as [(q & ->)|X].
      * exists (XsHead (length (s_log s)) q). split; [reflexivity|]. cbn [kapply sapply xfacts fst snd]. cbn [SOccurs]. inversion Rd as [| | | | |q0 z0 Hq Em| |]; subst. parts.
      * exists (XsPass (spos s) (spos s + length u) m). split; [reflexivity|]. assert (Lu : length (s_in s) = length u + length z) by (rewrite Eu; apply length_app). cbn [kapply sapply xfacts fst snd SOccurs]. rewrite Es. split; [reflexivity|]. split; [reflexivity|]. split; [auto|]. split; [exact O|].
        inversion Rd as [m0 z0 E1 E2 E3 Em Ez| | |z0 r P Em| |q0 z0 Hq Em| |q0 z0 Em]; subst; [right|left; auto|destruct (X _ eq_refl)|destruct (Q _ (eq_sym Em))].
        split; [exact Q|]. split; [|reflexivity]. apply (f_equal (@length byte)) in Ez. lia.
  - destruct (answer_cut _ _ _ _ _ _ _ _ J N Rp Pf) as (us & C & <-). destruct (answers_insts s _ _ _ _ L eq_refl N C) as (A & En & Et).
    exists (XsAnswer (s_done s) (insts (s_done s) (length (s_pre s)) (length (s_out s)) ws us) cl). split; [reflexivity|]. cbn [kapply sapply xfacts fst snd SOccurs]. rewrite En, Et. split; [reflexivity|]. split; [reflexivity|]. split; [exact A|]. split; [exact O|]. split; [exact L|]. exists a, kk. parts.
  - destruct (answer_cut _ _ _ _ _ _ _ _ J N Rp ltac:(congruence)) as (us & C & <-). destruct (answers_insts s _ _ _ _ L eq_refl N C) as (A & En & Et).
    exists (XsSwitch (s_done s) (insts (s_done s) (length (s_pre s)) (length (s_out s)) ws us)). split; [reflexivity|]. cbn [kapply sapply xfacts fst snd SOccurs]. rewrite En, Et. split; [reflexivity|]. split; [reflexivity|]. split; [exact A|]. split; [exact O|]. split; [exact L|]. exists a. parts.
  - exists (XsEarly (mkRinst (s_done s) (length (s_pre s)) r t (length (s_out s))) cl). cbn. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [split; [exact L|]; split; [reflexivity|]; split; [exact Dq|]; split; [reflexivity|]; split; [reflexivity|]; exists q; split; [exact Mq|exact (Cut_cons _ _ _ _ _ _ Ro (Cut_nil _))]|].
    split; [exact O|]. split; [exact L|]. split; [exact Dq|]. split; [exact Pf|]. exists q, k0. parts.
  - exists (XsWrite v). cbn. rewrite L, skipn_cut by reflexivity. parts.
  - exists XsShut. cbn. parts.
  - exists XsGone. cbn. parts.
Qed.

Lemma xstep_client c d k k' s : JRun c d jfresh (k, s) -> KStep c k k' -> Begins (c_all k') (s_out s) ->
  FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s) -> exists e, server_ev e = false /\ XStep c d (k, s) e (k', s).
Proof.
  intros R S1 B F. destruct (conn_ends _ _ _ _ R) as (Rk & _). destruct (kstep_event _ _ _ s (krun_inv _ _ _ (cfresh_inv c) Rk) S1) as (e & Sd & E1 & E2 & Fa & Oc).
  exists e. split; [exact Sd|]. split; [|split; [|exact Fa]; unfold xapply; cbn [fst snd]; congruence].
  unfold Occurs. rewrite Sd. cbn [fst snd]. rewrite <- E1. auto.
Qed.
Lemma xstep_server c d k s s' : JRun c d jfresh (k, s) -> SStep d s s' -> Begins (s_all s') (c_out k) ->
  FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) -> exists e, server_ev e = true /\ XStep c d (k, s) e (k, s').
Proof.
  intros R S1 B F. destruct (sstep_event _ _ _ _ _ R S1) as (e & Sd & E1 & E2 & Fa & Oc).
  exists e. split; [exact Sd|]. split; [|split; [|exact Fa]; unfold xapply; cbn [fst snd]; congruence].
  unfold Occurs. rewrite Sd. cbn [fst snd]. rewrite <- E1. auto.
Qed.
Lemma xstep_side c d b b' : JRun c d jfresh b -> JStep c d b b' -> exists e, XStep c d b e b' /\
  if server_ev e then fst b' = fst b /\ SStep d (snd b) (snd b') else snd b' = snd b /\ KStep c (fst b) (fst b').
Proof.
  intros R H. destruct H as [k k' s S1 B F|k s s' S1 B F].
  - destruct (xstep_client _ _ _ _ _ R S1 B F) as (e & Sd & X). exists e. rewrite Sd. auto.
  - destruct (xstep_server _ _ _ _ _ R S1 B F) as (e & Sd & X). exists e. rewrite Sd. auto.
Qed.

Theorem xstep_lift c d b b' : JRun c d jfresh b -> JStep c d b b' -> exists e, XStep c d b e b'.
Proof. intros R H. destruct (xstep_side _ _ _ _ R H) as (e & S1 & _). exists e. exact S1. Qed.

(** An execution goes on along any run of HF from where it is: the
    events so far stay as they are. *)
Theorem xlift_from c d t b b' : XRun c d t b -> JRun c d b b' -> exists t', XRun c d (t ++ t') b'.
Proof.
  intros X J. induction J as [|b1 b2 _ (t' & IH) H]; [exists []; rewrite app_nil_r; exact X|].
  destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ IH) H) as (e & S1). exists (t' ++ [e]). rewrite app_assoc. exact (XR_step _ _ _ _ _ _ IH S1).
Qed.
Corollary xlift c d b : JRun c d jfresh b -> exists t, XRun c d t b.
Proof. exact (xlift_from c d [] jfresh b (XR_here c d)). Qed.
