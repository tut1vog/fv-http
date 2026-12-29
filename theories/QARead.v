(** * QA-II-A, QA11 to QA16 (file QARead): the connections of HF-X with
      the rule for reading requests taken out

    [QAFrame.no_cover]: an implementation that divides the octets of the
    requests in its own way has no execution in HF-X, since the rule that
    a server reads by is fixed inside [HFServerConn.SStep].  Here that
    rule, and nothing else, is a parameter.

    What a rule is ([rule]).  It is asked with what the server has at that
    moment ([given]): whether the input has ended, the entries made so
    far, the mode of the reading, and the octets that came in and were not
    gone over yet.  It says which entry
    may be made of them, in which mode the reading is then, whether the
    connection is to end, and which octets are left ([r_take]); of which
    request the header section is in ([r_head]); and what may be passed
    over without an entry ([r_pass]).

    What a rule can not touch.  That the entry gets the next number, that
    it is made of octets that came in and from the place where the reading
    stands, that nothing but these is changed: this is in
    [HFXRun.xapply] and [HFXRun.xfacts], which are used as they are.  And
    the content of a request is awaited only after its header section was
    read as such ([Reads]: no other reading leads to that mode).  So
    are all the other events, of either end ([other_same]).

    - [Step], [Run]: the execution, over the states and events of HF-X;
    - [std]: the rule of HF; [step_std], [run_std]: with it the executions
      are those of [HFXRun.XRun], with the same events and states, no
      fewer and no more (QA15, QA16);
    - [run_more]: a rule that allows more has more executions, so
      [stricter]: all that is proved of HF-X holds of a rule that only
      chooses among what HF allows;
    - [any]: the rule that allows everything; every execution of every
      rule is one of its ([run_any]).  What is proved of it holds
      whatever the rule is ([QAKeep]).

    Nothing here asks a rule for anything that has to do with safety. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun.
Import ListNotations.
Set Default Goal Selector "!".

(** ** The rule *)
Record given := mkGiven { v_end : ending; v_log : list entry; v_mode : smode; v_in : bytes }.
Record rule := mkRule {
  r_take : given -> entry -> smode -> bool -> bytes -> Prop;
  r_head : given -> request -> Prop;
  r_pass : given -> smode -> bytes -> Prop }.
Definition std (d : scfg) : rule := mkRule
  (fun v a m due z => Reads1 (k_proxy d) (k_lim d) (k_lv d) (v_mode v) (v_in v) (Some a) m z /\ Ends d (v_end v) (v_in v) a m due)
  (fun v q => HeadOf (v_in v) q)
  (fun v m z => v_mode v = Passing /\ PassedBy (k_proxy d) (v_in v) z /\ m = Reading \/ (forall q, v_mode v <> Bodying q) /\ z = v_in v /\ m = Halted).
Definition any : rule := mkRule (fun _ _ _ _ _ => True) (fun _ _ => True) (fun _ _ _ => True).
Definition Within (r r' : rule) : Prop :=
  (forall v a m due z, r_take r v a m due z -> r_take r' v a m due z) /\
  (forall v q, r_head r v q -> r_head r' v q) /\
  (forall v m z, r_pass r v m z -> r_pass r' v m z).

(** ** The execution

    Three kinds of event ask the rule.  The others are as they were:
    [HFXRun.SOccurs] itself, not a copy of it. *)
Definition asks (e : xev) : bool := match e with XsTake _ _ _ _ _ _ | XsHead _ _ | XsPass _ _ _ => true | _ => false end.
Definition view (s : sconn) : given := mkGiven (s_end s) (s_log s) (s_mode s) (s_in s).
Definition Reads (r : rule) (e : xev) (s : sconn) : Prop :=
  match e with
  | XsTake _ a i j m due => (forall q, m <> Bodying q) /\ r_take r (view s) a m due (skipn (j - i) (s_in s))
  | XsHead _ q => r_head r (view s) q
  | XsPass i j m => (forall q, m <> Bodying q) /\ r_pass r (view s) m (skipn (j - i) (s_in s))
  | _ => False end.
Definition SAsks (r : rule) (d : scfg) (e : xev) (s : sconn) : Prop := if asks e then s_write s = WOpen /\ Reads r e s else SOccurs d e s.
Definition Asks (r : rule) (c : ccfg) (d : scfg) (e : xev) (b : cconn * sconn) : Prop :=
  let k := fst b in let s := snd b in let k' := kapply e k in let s' := sapply e s in
  if server_ev e
  then SAsks r d e s /\ Begins (s_all s') (c_out k) /\ FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k)
  else KOccurs c e k /\ Begins (c_all k') (s_out s) /\ FinFrom (c_end k) (c_end k') (WriteEnded s) (c_all k') (s_out s).
Definition Step (r : rule) (c : ccfg) (d : scfg) (b : cconn * sconn) (e : xev) (b' : cconn * sconn) : Prop :=
  Asks r c d e b /\ b' = xapply e b /\ xfacts e b.
Inductive Run (r : rule) (c : ccfg) (d : scfg) : list xev -> cconn * sconn -> Prop :=
| Run_here : Run r c d [] jfresh
| Run_step t b e b' : Run r c d t b -> Step r c d b e b' -> Run r c d (t ++ [e]) b'.

(** ** The rest is untouched *)
Theorem other_same r c d b e b' : asks e = false -> (Step r c d b e b' <-> XStep c d b e b').
Proof. intros A. unfold Step, XStep, EventStep, Asks, Occurs, SAsks. rewrite A. tauto. Qed.

(** ** HF's rule gives HF-X back *)
(** The entry made of input that is gone over to its end or not at all,
    and so on: [skipn] is the only place where the two can differ. *)
Lemma none_left (x : bytes) n : n <= length x -> skipn n x = x -> n = 0.
Proof. intros L E. apply (f_equal (@length _)) in E. rewrite length_skipn in E. lia. Qed.
Theorem reads_std d e s k : asks e = true -> xfacts e (k, s) -> length (s_in s) <= length (s_all s) ->
  (s_write s = WOpen /\ Reads (std d) e s <-> SOccurs d e s).
Proof.
  intros A Fa L. destruct e; try discriminate A; cbn [Reads view std v_end v_log v_mode v_in r_take r_head r_pass SOccurs xfacts fst snd] in *.
  - split; [tauto|]. intros (O & R & E). split; [exact O|]. split; [|auto]. intros q0 ->. inversion R; intuition discriminate.
  - destruct Fa as (_ & M). tauto.
  - destruct Fa as (-> & Le & _). split.
    + intros (O & _ & [(M & P & E)|(M & E & ->)]); (split; [exact O|]); [left; auto|right]. split; [exact M|]. split; [|reflexivity]. unfold spos in *. apply none_left in E; lia.
    + intros (O & [(M & P & E)|(M & E & ->)]); (split; [exact O|]); (split; [subst; discriminate|]); [left; auto|right]. split; [exact M|]. rewrite E, Nat.sub_diag. auto.
Qed.
(** Of the state only this is needed, and it holds under any rule. *)
Definition Kept (b : cconn * sconn) : Prop := length (s_in (snd b)) <= length (s_all (snd b)).
Lemma kept_step e b : Kept b -> Kept (xapply e b).
Proof. unfold Kept. destruct b as [k s], e; cbn; intros L; rewrite ?length_app, ?length_skipn; lia. Qed.
Lemma run_kept r c d t b : Run r c d t b -> Kept b.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & _)]; [apply Nat.le_refl|exact (kept_step _ _ IH)]. Qed.
Theorem step_std c d b e b' : Kept b -> (Step (std d) c d b e b' <-> XStep c d b e b').
Proof.
  intros L. destruct (asks e) eqn:A; [|exact (other_same _ _ _ _ _ _ A)]. unfold Step, XStep, EventStep, Asks, Occurs, SAsks. rewrite A.
  assert (Sv : server_ev e = true) by (destruct e; try discriminate A; reflexivity). rewrite Sv. destruct b as [k s]. cbn [fst snd].
  split; intros ((O & T) & E & Fa); (split; [split; [apply (reads_std d e s k A Fa L); exact O|exact T]|auto]).
Qed.
(** QA15 and QA16: the same executions, event by event and state by
    state.  This is an equality and not a correspondence, as the states
    and the events are the same types. *)
Theorem run_embeds c d t b : XRun c d t b -> Run (std d) c d t b.
Proof. induction 1 as [|t b e b' _ IH S]; [apply Run_here|]. exact (Run_step _ _ _ _ _ _ _ IH (proj2 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ IH)) S)). Qed.
Theorem run_returns c d t b : Run (std d) c d t b -> XRun c d t b.
Proof. induction 1 as [|t b e b' R IH S]; [apply XR_here|]. exact (XR_step _ _ _ _ _ _ IH (proj1 (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R)) S)). Qed.
Theorem run_std c d t b : Run (std d) c d t b <-> XRun c d t b.
Proof. split; [apply run_returns|apply run_embeds]. Qed.
(** And with the runs of HF, which have no events. *)
Corollary run_hf c d b : JRun c d jfresh b <-> exists t, Run (std d) c d t b.
Proof. split; [intros J; destruct (xlift _ _ _ J) as (t & R); exists t; exact (run_embeds _ _ _ _ R)|intros (t & R); exact (xrun_jrun _ _ _ _ (run_returns _ _ _ _ R))]. Qed.

(** ** More rules, more executions *)
Lemma step_more r r' c d b e b' : Within r r' -> Step r c d b e b' -> Step r' c d b e b'.
Proof.
  intros (T & H & P) (O & X). split; [|exact X]. unfold Asks, SAsks in *. destruct (server_ev e); [|exact O]. destruct O as (O & Y). split; [|exact Y].
  destruct (asks e) eqn:A; [|exact O]. destruct O as (W & O). split; [exact W|]. destruct e; try discriminate A; cbn [Reads] in *; intuition auto.
Qed.
Theorem run_more r r' c d t b : Within r r' -> Run r c d t b -> Run r' c d t b.
Proof. intros W. induction 1 as [|t b e b' _ IH S]; [apply Run_here|exact (Run_step _ _ _ _ _ _ _ IH (step_more _ _ _ _ _ _ _ W S))]. Qed.
Corollary run_any r c d t b : Run r c d t b -> Run any c d t b.
Proof. apply run_more. repeat split. Qed.
(** So the weakest rule stands for all of them.  By this a property of
    executions is of the structure when it holds under [any], and of the
    protocol when it holds under [std] and fails under some rule. *)
Theorem every_rule (P : ccfg -> scfg -> list xev -> cconn * sconn -> Prop) :
  (forall c d t b, Run any c d t b -> P c d t b) <-> forall r c d t b, Run r c d t b -> P c d t b.
Proof. split; [intros H r c d t b R; exact (H _ _ _ _ (run_any _ _ _ _ _ R))|intros H c d t b; apply H]. Qed.
(** A rule that only chooses among what HF allows: all of HF-X holds. *)
Corollary stricter r c d t b : Within r (std d) -> Run r c d t b -> XRun c d t b.
Proof. intros W R. exact (run_returns _ _ _ _ (run_more _ _ _ _ _ _ W R)). Qed.
(** Two rules that say the same have the same executions. *)
Corollary run_same r r' c d t b : Within r r' -> Within r' r -> (Run r c d t b <-> Run r' c d t b).
Proof. intros W W'. split; apply run_more; assumption. Qed.
