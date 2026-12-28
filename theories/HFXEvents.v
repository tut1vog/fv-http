(** * HF-X-I, F01 and F02 (file HFXEvents): the events of an execution
      are the actions that were taken

    An execution of [HFXRun] is a list of events.  What it says happened
    has to be what happened: the state after an event is not enough to
    tell, since different actions can leave the same state.

    - [LooseStep] is the first definition of an execution's step, that of
      revision 84201f0: a step of [HFConn.JStep], the effect the event
      has, and the numbers and places it gives.  It let an event be
      written down for an action that was not taken, in three ways, each
      in a state that is reached: a header section read as octets passed
      over ([loose_pass]), an empty write as a response passed over
      ([loose_skip]), an empty write as the end of the input
      ([loose_end_client], [loose_end_server]);
    - [HFXRun.XStep] is inside it ([xstep_loose]) and has none of them
      ([pass_event], [skip_event], [end_event], and in every execution
      [no_false_event]), while every step of every run still has an event
      ([HFXRun.xstep_lift]);
    - [Authentic c d t1 e]: event [e] is one that takes place after the
      events [t1]: the conditions of the action it names hold in the state
      they led to, of the very data [e] carries.  In an execution every
      event is ([xrun_authentic]), and a list of events all of which are
      is an execution ([authentic_xrun]).

    It is not said that a step has one event only.  Where HF allows two
    actions with the same effect in the same state, either may be
    written down, and either did then take place. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HFExpect HFExpectEx HFDuplexEx HFMultiEx HFExpectConn HFExpectConnEx HFXRun.
Import HFClientConn ListNotations.

Set Default Goal Selector "!".

(** ** The first definition, and what it let through *)
Definition LooseStep (c : ccfg) (d : scfg) (b : cconn * sconn) (e : xev) (b' : cconn * sconn) : Prop :=
  JStep c d b b' /\ b' = xapply e b /\ xfacts e b.
Theorem xstep_loose c d b e b' : XStep c d b e b' -> LooseStep c d b e b'.
Proof. exact (xstep_parts c d b e b'). Qed.

(** The server has the header section of a request with content, and not
    the content. *)
Lemma ke2_e1 : JRun cl2 oe jfresh (ke2, e1).
Proof.
  assert (P : EPath oe dec_e BySent [e1; sfresh])
    by (apply EP_step; [apply EP_one|exact (W_arrive oe sfresh hd_e eq_refl ltac:(discriminate))|apply quiet; reflexivity|apply dec_same; reflexivity]).
  refine (ejpath_jrun _ _ _ _ _ _ (lift_epath cl2 oe dec_e BySent _ _ P (client_e _ _) _ _ _ eq_refl)); within.
Qed.
Lemma head_e1 : HeadOf (s_in e1) q_e.
Proof. change (s_in e1) with hd_e. rewrite <- (app_nil_r hd_e). exact (head_of_e []). Qed.

(** *** A header section read, written down as octets passed over *)
Theorem loose_pass : JRun cl2 oe jfresh (ke2, e1) /\ LooseStep cl2 oe (ke2, e1) (XsPass 0 0 (Bodying q_e)) (ke2, e2) /\
  XStep cl2 oe (ke2, e1) (XsHead 0 q_e) (ke2, e2) /\ s_mode e1 = Reading.
Proof.
  assert (B : Begins (s_all e2) (c_out ke2)) by (apply begins_firstn; vm_compute; reflexivity).
  split; [exact ke2_e1|]. split; [|split; [|reflexivity]].
  - split; [|split; [reflexivity|]].
    + refine (J_server cl2 oe ke2 e1 e2 _ B (fin_same _ _ _ _)). exact (W_pass oe e1 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e head_e1)).
    + cbn. split; [reflexivity|]. split; [lia|]. intros q. discriminate.
  - split; [|split; [reflexivity|split; reflexivity]]. split; [|split; [exact B|exact (fin_same _ _ _ _)]].
    split; [reflexivity|]. split; [reflexivity|exact head_e1].
Qed.

(** *** Nothing written, written down as a 100 passed over, by a client
    that has received no octet *)
Lemma write_nothing_client s : JRun cl2 oe jfresh (ke2, s) -> Begins (c_all ke2) (s_out s) -> JStep cl2 oe (ke2, s) (ke2, s).
Proof.
  intros _ B. refine (J_client cl2 oe ke2 ke2 s _ B (fin_same _ _ _ _)). exact (K_write cl2 ke2 [] [] (or_introl eq_refl) eq_refl).
Qed.
Theorem loose_skip : JRun cl2 oe jfresh (ke2, e1) /\ LooseStep cl2 oe (ke2, e1) (XcSkip 0 100 0 0 false MSend) (ke2, e1) /\ c_all ke2 = [].
Proof.
  split; [exact ke2_e1|]. split; [|reflexivity]. split; [exact (write_nothing_client _ ke2_e1 (ex_intro _ [] eq_refl))|]. split; [reflexivity|].
  cbn. split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. exists q_e, []. split; reflexivity.
Qed.

(** *** Nothing written, written down as the end of the input, which is
    still open *)
Theorem loose_end_client : LooseStep cl2 oe jfresh (XcEnd EOpen) jfresh /\ c_end (fst jfresh) = EOpen.
Proof.
  split; [|reflexivity]. split; [|split; [reflexivity|exact I]].
  refine (J_client cl2 oe cfresh cfresh sfresh _ (ex_intro _ [] eq_refl) (fin_same _ _ _ _)). exact (K_write cl2 cfresh [] [] (or_introl eq_refl) eq_refl).
Qed.
Theorem loose_end_server : LooseStep cl2 oe jfresh (XsEnd EOpen) jfresh /\ s_end (snd jfresh) = EOpen.
Proof.
  split; [|reflexivity]. split; [|split; [reflexivity|exact I]].
  refine (J_server cl2 oe cfresh sfresh sfresh _ (ex_intro _ [] eq_refl) (fin_same _ _ _ _)). exact (W_write oe sfresh [] [] eq_refl (or_introl eq_refl)).
Qed.

(** ** What such an event says now *)

(** Octets passed over are those of a refused request, at least one, and
    the server then reads on; or none, and it reads no further.  Never a
    header section. *)
Theorem pass_event c d b a e m b' : XStep c d b (XsPass a e m) b' ->
  (s_mode (snd b) = Passing /\ PassedBy (k_proxy d) (s_in (snd b)) (s_in (snd b')) /\ a < e /\ m = Reading) \/ (e = a /\ m = Halted).
Proof.
  destruct b as [k s]. intros (((O & [(M & P & ->)|(_ & -> & ->)]) & _) & -> & _); cbn [fst snd] in *; [left|right; auto].
  split; [exact M|]. split; [exact P|]. split; [|reflexivity]. destruct (passed_by_cut _ _ _ P) as (u & E & Nu & _).
  destruct (e - a) eqn:D; [|lia]. cbn [skipn] in E. apply (f_equal (@length _)) in E. rewrite length_app in E. destruct u; [contradiction|cbn [length] in E; lia].
Qed.
Corollary pass_not_head c d b a e q b' : ~ XStep c d b (XsPass a e (Bodying q)) b'.
Proof. intros [(_ & _ & _ & E)|(_ & E)]%pass_event; discriminate E. Qed.

(** A response passed over was there, was refused for the first request
    that waits, and has at least one octet. *)
Theorem skip_event c d b i st a e fin m b' : XStep c d b (XcSkip i st a e fin m) b' ->
  a < e <= length (c_all (fst b)) /\ exists q os, c_wait (fst b) = q :: os /\ ClientSays (c_role c) (c_end (fst b)) (req_method q) (c_in (fst b)) CRefuse /\
    Skipped (req_method q) (c_in (fst b)) st (c_in (fst b')).
Proof.
  destruct b as [k s]. intros (((_ & q & os & W & Cs & Sk & _) & _) & -> & Fa). cbn [fst snd xfacts] in *. destruct Fa as (_ & _ & Le & _).
  split; [|exists q, os; auto]. destruct (skipped_octets _ _ _ _ Sk) as (u & E & Nu).
  destruct (e - a) eqn:D; [|lia]. cbn [skipn] in E. apply (f_equal (@length _)) in E. rewrite length_app in E. destruct u; [contradiction|cbn [length] in E; lia].
Qed.
Corollary skip_needs_input c d k s i st a e fin m b' : c_in k = [] -> ~ XStep c d (k, s) (XcSkip i st a e fin m) b'.
Proof.
  intros N H. pose proof (skip_event _ _ _ _ _ _ _ _ _ _ H) as (_ & q & _ & _ & _ & Sk). cbn [fst] in Sk. destruct (skipped_octets _ _ _ _ Sk) as (u & E & Nu).
  rewrite N in E. destruct u; [contradiction|discriminate E].
Qed.

(** The end is seen once, while the input is open, and then it is not. *)
Theorem end_event c d b x b' : XStep c d b (XcEnd x) b' -> c_end (fst b) = EOpen /\ x <> EOpen /\ c_end (fst b') = x.
Proof. intros (((E & N) & _) & -> & _). auto. Qed.
Theorem end_event_server c d b x b' : XStep c d b (XsEnd x) b' -> s_end (snd b) = EOpen /\ x <> EOpen /\ s_end (snd b') = x.
Proof. intros (((E & N) & _) & -> & _). auto. Qed.

(** The three together, in every execution. *)
Definition false_event (e : xev) : Prop :=
  match e with
  | XsPass _ _ (Bodying _) => True
  | XcSkip _ _ a z _ _ => z <= a
  | XcEnd x | XsEnd x => x = EOpen
  | _ => False
  end.

(** ** Every event took place *)
Definition Authentic (c : ccfg) (d : scfg) (t1 : list xev) (e : xev) : Prop :=
  Occurs c d e (replay t1) /\ xfacts e (replay t1).
Theorem xrun_authentic c d t b : XRun c d t b -> forall t1 e t2, t = t1 ++ e :: t2 ->
  XRun c d t1 (replay t1) /\ Authentic c d t1 e /\ XStep c d (replay t1) e (replay (t1 ++ [e])).
Proof.
  induction 1 as [|t b e b' R IH S1]; intros t1 x t2 E; [destruct t1; discriminate E|].
  destruct t2 as [|y t2 _] using rev_ind.
  - apply app_inj_tail in E as [-> ->]. rewrite replay_snoc. pose proof (xrun_state _ _ _ _ R) as Eb. subst b. split; [exact R|]. destruct S1 as (O & -> & Fa).
    split; [split; assumption|]. split; [exact O|]. split; [reflexivity|exact Fa].
  - change (x :: t2 ++ [y]) with ((x :: t2) ++ [y]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [-> ->]. exact (IH _ _ _ eq_refl).
Qed.
Theorem authentic_xrun c d t : (forall t1 e t2, t = t1 ++ e :: t2 -> Authentic c d t1 e) -> XRun c d t (replay t).
Proof.
  induction t as [|e t IH] using rev_ind; intros H; [apply XR_here|]. destruct (H t e [] eq_refl) as (O & Fa). rewrite replay_snoc.
  apply (XR_step _ _ _ (replay t)); [apply IH; intros t1 x t2 ->; apply (H t1 x (t2 ++ [e])); rewrite <- app_assoc; reflexivity|].
  split; [exact O|]. split; [reflexivity|exact Fa].
Qed.
Corollary xrun_iff c d t b : XRun c d t b <-> b = replay t /\ forall t1 e t2, t = t1 ++ e :: t2 -> Authentic c d t1 e.
Proof.
  split.
  - intros R. split; [exact (xrun_state _ _ _ _ R)|]. intros t1 e t2 E. exact (proj1 (proj2 (xrun_authentic _ _ _ _ R _ _ _ E))).
  - intros [-> H]. exact (authentic_xrun _ _ _ H).
Qed.
Theorem no_false_event c d t b e : XRun c d t b -> In e t -> ~ false_event e.
Proof.
  intros R (t1 & t2 & E)%in_split F. destruct (xrun_authentic _ _ _ _ R _ _ _ E) as (_ & _ & S1).
  destruct e; try exact F; cbn [false_event] in F.
  - exact (proj1 (proj2 (end_event _ _ _ _ _ S1)) F).
  - pose proof (proj1 (skip_event _ _ _ _ _ _ _ _ _ _ S1)). lia.
  - exact (proj1 (proj2 (end_event_server _ _ _ _ _ S1)) F).
  - destruct m; try exact F. exact (pass_not_head _ _ _ _ _ _ _ S1).
Qed.
