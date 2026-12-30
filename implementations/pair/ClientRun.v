(** * IV1216, IV1217 (file ClientRun): the pair with a client in front

    The client is the one of HF: its state is [HFClientConn.cconn], and each
    of its steps is one of [HFClientConn.KStep] with the event that it is
    ([HFXRun.KOccurs], [kapply], [xfacts]).  So it makes its own requests, at
    any time and before it has the responses to the earlier ones; it writes
    them in pieces; it reads responses by the rules of RFC 9112 from the
    octets that came, also when a response is not there to its end; and it
    alone decides which of its requests a response is for ([c_owner]).

    The proxy and the origin are those of DELTA, with their steps as they are
    ([Compose.jo_step]); no step of theirs looks at the state of the client.
    The two are joined by octets only: what the client wrote is what the proxy
    can read, what came to the client is a front part of what the proxy wrote
    ([HFConn.Begins]), and an end that the client sees was made by the proxy
    ([HFConn.FinFrom]).

    - [wrun_joint] (IV1216): without the client it is an execution of DELTA's
      composition, so all that is proved of that holds here;
    - [client_facts] (IV1217): what the client did, in the words of
      [CommFacts.cfact], read off its own events and its own state.  No field
      of the proxy is in that definition.  [Whole_says] are the facts of
      both.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Server.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxOrigin.
From DMNgxProxy Require NgxProxy.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module X := DMNgxProxy.NgxProxy.
Module D := DMNginx.NgxSide.

(** ** What the events of a client say *)
(** Its requests: the text of each, and where on the line it begins. *)
Definition start_ev (e : xev) : list (request * bytes * nat) := match e with XcStart _ q u a => [(q, u, a)] | _ => [] end.
Definition starts_of (t : list xev) : list (request * bytes * nat) := flat_map start_ev t.
Definition text_at (x : request * bytes * nat) : bytes := snd (fst x).
Definition asked_at (x : request * bytes * nat) : request := fst (fst x).
(** The messages that it took from the line: which request it holds each for,
    from where, to where, and if it is the last one for that request.  One
    that it refused and passed over is among them. *)
Definition taken_ev (e : xev) : list (nat * nat * nat * bool) := match e with XcRead i _ a z fin _ => [(i, a, z, fin)] | XcSkip i _ a z fin _ => [(i, a, z, fin)] | _ => [] end.
Definition taken_of (t : list xev) : list (nat * nat * nat * bool) := flat_map taken_ev t.
Definition refused_ev (e : xev) : bool := match e with XcSkip _ _ _ _ _ _ | XcExtra _ _ => true | _ => false end.
Lemma starts_snoc t e : starts_of (t ++ [e]) = starts_of t ++ start_ev e.
Proof. unfold starts_of. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma taken_snoc t e : taken_of (t ++ [e]) = taken_of t ++ taken_ev e.
Proof. unfold taken_of. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

(** A response of which it has the head and not the end: it holds what came
    for a part of it, while it waits, and when it gave up. *)
Definition Halfway (c : ccfg) (k : cconn) (a z : nat) (g : grade) (fin : bool) : Prop :=
  exists q os v minor st rs fs x1, c_wait k = q :: os /\ c_in k <> [] /\ ClientSays (c_role c) (c_end k) (req_method q) (c_in k) v /\ (v = CWait \/ v = CIncomplete) /\
    c_mode k <> MSwitched /\ RHead rlenient (c_in k) (1, minor) st rs fs x1 /\ fin = negb (interim_up (Server.offers_upgrade q) st) /\
    a = kpos k /\ z = len (c_all k) /\ (g = GivenUp /\ (v = CIncomplete \/ c_mode k = MClosed) \/ g = SoFar /\ v = CWait /\ c_mode k <> MClosed).

(** Octets of a response are there, and it will not take that response: it
    closed, or the line ended and no response can be read from them.  Whether
    they have a head that is complete does not matter here. *)
Definition GaveUp (c : ccfg) (k : cconn) : Prop := c_in k <> [] /\ (c_mode k = MClosed \/ exists q os, c_wait k = q :: os /\ ClientSays (c_role c) (c_end k) (req_method q) (c_in k) CIncomplete).

(** ** What it did, as facts *)
Definition took_msg (c : ccfg) (t : list xev) (k : cconn) (i a z : nat) (g : grade) (fin : bool) : Prop :=
  (g = Complete /\ exists j, nth_error (taken_of t) i = Some (j, a, z, fin)) \/ (i = len (taken_of t) /\ Halfway c k a z g fin).
Definition client_facts (c : ccfg) (t : list xev) (k : cconn) (f : cfact) : Prop := match f with
  | Generated (Line Down ToServer) n => n <= len (c_out k ++ c_left k)
  | Written (Line Down ToServer) n => n <= len (c_out k)
  | Shuts (Line Down ToServer) => c_mode k = MClosed
  | Put (Line Down ToServer) i a z g fin => g = Complete /\ fin = true /\ exists x, nth_error (starts_of t) i = Some x /\ a = snd x /\ z = a + len (text_at x)
  | Delivered (Line Down ToClient) n | Arrived (Line Down ToClient) n => n <= len (c_all k)
  | Got (Line Down ToClient) i a z g fin => took_msg c t k i a z g fin
  | Consumed (Line Down ToClient) p => exists i a z g fin, took_msg c t k i a z g fin /\ a <= p < z
  | Dropped (Line Down ToClient) p => exists a z, In (XcExtra a z) t /\ a <= p < z
  | Quit (Line Down ToClient) i => i = len (taken_of t) /\ GaveUp c k
  | Decided (Line Down ToClient) i a z => exists fin, took_msg c t k i a z Complete fin
  | Paired Down i j => (exists a z fin, nth_error (taken_of t) i = Some (j, a, z, fin)) \/ (i = len (taken_of t) /\ j = c_owner k /\ exists a z g fin, Halfway c k a z g fin)
  | _ => False end.

(** ** The client alone *)
Definition Kstep (c : ccfg) (e : xev) (k : cconn) : Prop := server_ev e = false /\ KOccurs c e k /\ xfacts e (k, sfresh).
(** Its requests lie on the line one behind the other, each a strict text. *)
Record Own (t : list xev) (k : cconn) : Prop := mkOwn {
  ow_line : concat (map text_at (starts_of t)) = c_out k ++ c_left k;
  ow_sent : map asked_at (starts_of t) = c_sent k;
  ow_text : Forall (fun x => exists cl, ReqOctets strict (text_at x) (asked_at x) cl) (starts_of t);
  ow_place : forall i x, nth_error (starts_of t) i = Some x -> snd x = len (concat (map text_at (firstn i (starts_of t))));
  ow_waits : exists done, c_sent k = done ++ c_wait k }.
Lemma own_fresh : Own [] cfresh.
Proof. split; try reflexivity; [constructor|intros [|i] x E; discriminate E|exists []; reflexivity]. Qed.
Lemma wait_tail k q os : (exists done, c_sent k = done ++ c_wait k) -> c_wait k = q :: os -> exists done, c_sent k = done ++ os.
Proof. intros (d & E) W. exists (d ++ [q]). rewrite E, W, <- app_assoc. reflexivity. Qed.
Lemma own_step c t k e : Kstep c e k -> Own t k -> Own (t ++ [e]) (kapply e k).
Proof.
  intros (Se & Oc & Fa) [L S T P W].
  assert (Q : start_ev e = [] -> c_out (kapply e k) ++ c_left (kapply e k) = c_out k ++ c_left k -> c_sent (kapply e k) = c_sent k -> (exists d, c_sent k = d ++ c_wait (kapply e k)) -> Own (t ++ [e]) (kapply e k)).
  { intros E1 E2 E3 E4. split; rewrite ?starts_snoc, ?E1, ?app_nil_r, ?E2, ?E3; assumption. }
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd] in Oc, Fa; try (apply Q; [reflexivity|reflexivity|reflexivity|exact W]).
  - clear Q. destruct Oc as (M & Le & E & (cl & U) & _). destruct Fa as (Fi & Fb & _). split; rewrite ?starts_snoc; cbn [start_ev kapply c_out c_left c_sent c_wait].
    + rewrite map_app, concat_app, L, Le, app_nil_r. cbn. rewrite app_nil_r. reflexivity.
    + rewrite map_app, S. reflexivity.
    + apply Forall_app. split; [exact T|]. constructor; [exists cl; exact U|constructor].
    + intros i0 x. destruct (Nat.lt_ge_cases i0 (len (starts_of t))) as [Lt|Lt].
      * rewrite nth_error_app1, firstn_app by exact Lt. replace (i0 - len (starts_of t)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. apply P.
      * rewrite nth_error_app2 by exact Lt. destruct (i0 - len (starts_of t)) as [|n] eqn:D0; [|destruct n; discriminate]. intros [= <-]. replace i0 with (len (starts_of t)) by lia. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn [firstn snd]. rewrite app_nil_r, L, Le, app_nil_r. exact Fb.
    + destruct W as (d & W). exists d. rewrite W, app_assoc. reflexivity.
  - destruct Oc as (_ & u & Eu). apply Q; [reflexivity| |reflexivity|exact W]. cbn [kapply c_out c_left]. rewrite Eu, skipn_cut, <- app_assoc by reflexivity. reflexivity.
  - destruct Oc as (_ & q & os & ck & Ew & _). apply Q; try reflexivity. cbn [kapply c_wait]. destruct fin; [rewrite Ew; cbn [tl]; exact (wait_tail _ _ _ W Ew)|exact W].
  - destruct Oc as (_ & q & os & Ew & _). apply Q; try reflexivity. cbn [kapply c_wait]. destruct fin; [rewrite Ew; cbn [tl]; exact (wait_tail _ _ _ W Ew)|exact W].
Qed.
(** What it wrote, and what it has begun, only grows. *)
Lemma kapply_grows c e k : Kstep c e k -> (exists x, c_out (kapply e k) = c_out k ++ x) /\ (exists x, c_out (kapply e k) ++ c_left (kapply e k) = (c_out k ++ c_left k) ++ x) /\ (exists x, c_all (kapply e k) = c_all k ++ x) /\ (c_mode k = MClosed -> c_out (kapply e k) = c_out k /\ c_mode (kapply e k) = MClosed).
Proof.
  intros (Se & Oc & Fa). assert (N : forall x : bytes, exists y, x = x ++ y) by (intros x; exists []; symmetry; apply app_nil_r).
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd kapply with_mode c_out c_left c_all c_mode] in *; try (repeat (split; [apply N|]); intros E; split; [reflexivity|]; try exact E; try reflexivity).
  - split; [apply N|]. split; [apply N|]. split; [eexists; reflexivity|]. intros E. destruct Oc as (_ & Oc). contradiction.
  - destruct Oc as (M & Le & _). split; [apply N|]. split; [exists u; rewrite Le, app_nil_r; reflexivity|]. split; [apply N|]. intros E. congruence.
  - destruct Oc as (Rd & u & Eu). split; [eexists; reflexivity|]. split; [exists []; rewrite Eu, skipn_cut, app_nil_r, <- app_assoc by reflexivity; reflexivity|]. split; [apply N|]. intros E. destruct Rd; congruence.
  - destruct Oc as ([Rd|Rd] & _); congruence.
  - destruct Oc as ([Rd|Rd] & _); congruence.
  - congruence.
Qed.

(** ** The whole *)
Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Px := (X.nginx_proxy cd1 (zs hostv)).
Local Abbreviation Or := (sized_origin cd2).
Local Abbreviation Jt := (joint Px Or).
Definition Nobody (_ _ _ : bytes) : Prop := False.
Definition Free (_ _ _ : bytes) : Prop := True.
Record whole := mkWhole { w_t : list xev; w_k : cconn; w_j : Jt }.
Definition wire_down (j : Jt) : bytes := D.s_wire (X.p_n (jo_px j)).
Definition written (k : cconn) (j : Jt) : Jt := Joint (c_out k) (jo_px j) (jo_net j) (jo_or j).
Inductive wstep (w : whole) : whole -> Prop :=
| WClient e : let k' := kapply e (w_k w) in Kstep c e (w_k w) -> HFConn.Begins (c_all k') (wire_down (w_j w)) -> HFConn.FinFrom (c_end (w_k w)) (c_end k') (D.s_shut (X.p_n (jo_px (w_j w))) = true) (c_all k') (wire_down (w_j w)) ->
    wstep w (mkWhole (w_t w ++ [e]) k' (written k' (w_j w)))
| WServer j' : jo_step Px Or Nobody (w_j w) j' -> Small (X.p_n (jo_px j')) -> wstep w (mkWhole (w_t w) (w_k w) j').
Definition wstart (w : whole) : Prop := w_t w = [] /\ w_k w = cfresh /\ jo_start Px Or [] (w_j w).
Definition whist : (nat -> whole) -> nat -> Prop := Hist wstart wstep.

Record Joined (w : whole) : Prop := mkJoined { jn_out : jo_client (w_j w) = c_out (w_k w); jn_own : Own (w_t w) (w_k w); jn_small : Small (X.p_n (jo_px (w_j w))) }.
Lemma server_client j j' : jo_step Px Or Nobody j j' -> jo_client j' = jo_client j.
Proof. intros S. destruct S; try reflexivity. destruct H. Qed.
Lemma server_free j j' : jo_step Px Or Nobody j j' -> jo_step Px Or Free j j'.
Proof. intros S. destruct S; [destruct H|apply JoProxy; assumption|apply JoNet; assumption|apply JoOrigin; assumption]. Qed.
Lemma joined_step w w' : wstep w w' -> Joined w -> Joined w'.
Proof.
  intros S [A B C]. destruct S as [e k' K _ _|j' S Sm]; split; cbn [w_t w_k w_j written jo_client jo_px].
  - reflexivity.
  - exact (own_step _ _ _ _ K B).
  - exact C.
  - rewrite (server_client _ _ S). exact A.
  - exact B.
  - exact Sm.
Qed.
Lemma joined_start w : wstart w -> Joined w.
Proof.
  intros (A & B & (p & o & Ip & _ & _ & E)). split; rewrite ?A, ?B, ?E; cbn [jo_client jo_px]; [reflexivity|exact own_fresh|]. cbn in Ip. subst p. intros o1 c1 Q. discriminate Q.
Qed.
Lemma whole_joined h M k : whist h M -> k <= M -> Joined (h k).
Proof. intros H K. exact (hist_all _ _ Joined h M joined_start (fun s s' J S => joined_step s s' S J) H k K). Qed.
(** IV1216 *)
Lemma step_joint w w' : Joined w -> wstep w w' -> jo_step Px Or Free (w_j w) (w_j w').
Proof.
  intros [A _ _] S. destruct S as [e k' K _ _|j' S _]; cbn [w_j]; [|exact (server_free _ _ S)]. destruct (kapply_grows _ _ _ K) as ((x & Ex) & _). fold k' in Ex. unfold written. destruct (w_j w) as [b p r o]. cbn [jo_client jo_px jo_net jo_or] in *. subst b. rewrite Ex. apply JoClient. exact Logic.I.
Qed.
Theorem wrun_joint h M : whist h M -> jo_hist Px Or Free [] (fun k => w_j (h k)) M.
Proof.
  intros H. split; [exact (proj2 (proj2 (hi_start _ _ _ _ H)))|]. intros k K. exact (step_joint _ _ (whole_joined h M k H ltac:(lia)) (hi_step _ _ _ _ H k K)).
Qed.

(** ** The domain, and the facts of all *)
(** What the proxy read of the client can be passed on, and the octets can be
    counted: that is DELTA's domain, and a bound on what the client sends. *)
Definition Domain_w (w : whole) : Prop := Domain cd1 cd2 hostv Free [] (w_j w) /\ NgxHF.Short (c_out (w_k w) ++ c_left (w_k w)).
Lemma short_front x y : NgxHF.Short (x ++ y) -> NgxHF.Short x.
Proof. unfold NgxHF.Short. rewrite length_app. set (T := (SpecChunked.MAXOFF - 9)%Z). clearbody T. lia. Qed.
Lemma domain_back w w' : Joined w -> jo_run Px Or Free [] (w_j w) -> wstep w w' -> Domain_w w' -> Domain_w w.
Proof.
  intros J R S (D1 & D2). split; [exact (domain_front _ _ _ _ _ _ _ R (step_joint _ _ J S) D1)|]. destruct S as [e k' K _ _|j' S _]; cbn [w_k] in D2; [|exact D2]. destruct (kapply_grows _ _ _ K) as (_ & (x & Ex) & _). fold k' in Ex. rewrite Ex in D2. exact (short_front _ _ D2).
Qed.
Lemma domain_all h M : whist h M -> Domain_w (h M) -> forall k, k <= M -> Domain_w (h k).
Proof.
  intros H. pose proof (hist_run _ _ _ _ _ _ (wrun_joint h M H)) as R. induction M as [|M IH]; intros Do k K; [replace k with 0 by lia; exact Do|]. destruct (Nat.eq_dec k (S M)) as [->|N]; [exact Do|].
  apply (IH (hist_front _ _ _ _ _ (Nat.le_succ_diag_r M) H)); [intros i I; apply R; lia| |lia]. exact (domain_back _ _ (whole_joined h _ M H ltac:(lia)) (R M ltac:(lia)) (hi_step _ _ _ _ H M ltac:(lia)) Do).
Qed.
(** IV1217 *)
Definition Whole_says (w : whole) (f : cfact) : Prop := PairFacts.jsays cd1 cd2 hostv (w_j w) f \/ client_facts c (w_t w) (w_k w) f.
Definition Upto_w (h : nat -> whole) (M k : nat) (f : cfact) : Prop := k <= M /\ Whole_says (h k) f.
End WHOLE.
Arguments w_t {cd1 cd2 hostv}. Arguments w_k {cd1 cd2 hostv}. Arguments w_j {cd1 cd2 hostv}. Arguments mkWhole {cd1 cd2 hostv}.
