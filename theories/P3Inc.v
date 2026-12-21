(** * P3-II-B (P322-P328, P330): incremental input and the connection lifecycle

    P3-I observes an HTTP profile on a fully received byte string
    ([P3Core.Obs] with [P3Embed.hcont]).  Here the bytes arrive in chunks.
    The semantics follows [ImplLifecycle.lstep] (BL07): bytes arrive, the
    profile reads a request (and the connection closes if the read says
    so), refuses (the connection fails), or, waiting for more, sees the
    input end.  It is stated for every stateful HTTP profile [HP3], not
    only for readers, and lives in [theories/]; the correspondence with
    [ImplLifecycle] is in the nginx bridge ([P3LifeBridge]).

    - P322 [ist], [icfg], [iev], [IStep], [IInit]: a configuration holds
      the profile's state, the bytes received and not yet consumed, the
      chunks still to arrive, and a status.  Events: a chunk arrives
      ([EIn]), the profile emits an outcome ([EOut]).  The input ends
      only after every chunk arrived and only where the profile waits
      ([ONeedMore]); the end is then the output [ONeedMore], as in the
      complete-input observation.  [view]: an outcome without its rest
      (the rest depends on what has arrived so far).
    - P323 [IRun], [IObs]: incremental runs to a terminal status and
      their views; [IPRun], [IPObs]: runs that may stop anywhere.
    - P324 [Accounted], [accounted_inv]: under the suffix condition
      [ISuffix] (a read consumes a prefix of the buffer), on every
      reachable configuration the consumed bytes, the buffer and the
      chunks to come make up the whole input; an [INVCore] invariant.
    - P325 [inc_complete]: every complete-input observation of the whole
      input is an incremental observation for every segmentation (wait for
      all chunks, then read); no condition.  [IStable]: reads that accept
      or refuse are kept when bytes are appended.  [inc_sound],
      [inc_psound]: under [IStable] every incremental (prefix)
      observation is the view of a complete-input (prefix) observation;
      [inc_iff]: so the two are equal.
    - P326 [seg_indep]: under [IStable] the incremental observations do
      not depend on the segmentation.  [seg_dep]: a reader that reads one
      byte as a closing request and two bytes as a refusal gives two
      segmentations different observations, so the condition cannot be
      dropped; [istable_necessary]: if no segmentation adds prefix views,
      a reader keeps the views of its accepts and refusals under
      extension (view stability; the rest is not constrained);
      [stable_istable]: for an embedded reader [IStable] is
      [ParserSpace.Stable]; [wellformed_inc]: a v2 well-formed reader
      meets [IStable] and [ISuffix]; [spec_inc_iff]: the reference reader
      [spec q] observes the same incrementally and on complete input.
    - P327 [wait_only], [istep_open]: while the profile can only wait, the
      only step is a chunk arriving or, after the last chunk, the end; a
      closed, failed or ended connection takes no step.
    - P328 [irun_terminal]: the terminal status is determined by the last
      output: a closing accept, a refusal, or the end while waiting;
      [ended_unread]: at the end the buffer is the unread suffix of the
      input, so an incomplete message ([ended_incomplete]) and a clean end
      differ by the buffer, not by the output.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Exec SpRun H1Infer Coverage ParserSpace INVCore P3Core P3Embed P3Refine.
Import ListNotations.

(** ** P322 *)
Inductive ist := IOpen | IClosed | IFailed (k : nat) | IEnded.

Record icfg (S : Type) := IC { i_st : S; i_buf : bytes; i_todo : list bytes; i_stat : ist }.
Arguments IC {S}. Arguments i_st {S}. Arguments i_buf {S}. Arguments i_todo {S}. Arguments i_stat {S}.

Inductive iev := EIn (y : bytes) | EOut (o : outcome).

Inductive IStep (P : HP3) : icfg (sp_st P) -> iev -> icfg (sp_st P) -> Prop :=
| I_in s b y t : IStep P (IC s b (y :: t) IOpen) (EIn y) (IC s (b ++ y) t IOpen)
| I_read s b t r rest c s' : sp_step P s b (OAccept r rest c) s' ->
    IStep P (IC s b t IOpen) (EOut (OAccept r rest c)) (IC s' rest t (if c then IClosed else IOpen))
| I_rej s b t k s' : sp_step P s b (OReject k) s' -> IStep P (IC s b t IOpen) (EOut (OReject k)) (IC s' b t (IFailed k))
| I_end s b s' : sp_step P s b ONeedMore s' -> IStep P (IC s b [] IOpen) (EOut ONeedMore) (IC s' b [] IEnded).

Definition IInit (P : HP3) (xs : list bytes) (c : icfg (sp_st P)) : Prop :=
  sp_init P (i_st c) /\ i_buf c = [] /\ i_todo c = xs /\ i_stat c = IOpen.

Inductive view := VAcc (r : request) (c : bool) | VRej (k : nat) | VMore.

Definition vw (o : outcome) : view :=
  match o with OAccept r _ c => VAcc r c | OReject k => VRej k | ONeedMore => VMore end.

(** ** P323 *)
Inductive IRun (P : HP3) : icfg (sp_st P) -> list outcome -> Prop :=
| IRDone c : i_stat c <> IOpen -> IRun P c []
| IRIn c y c' os : IStep P c (EIn y) c' -> IRun P c' os -> IRun P c os
| IROut c o c' os : IStep P c (EOut o) c' -> IRun P c' os -> IRun P c (o :: os).

Inductive IPRun (P : HP3) : icfg (sp_st P) -> list outcome -> Prop :=
| IPStop c : IPRun P c []
| IPIn c y c' os : IStep P c (EIn y) c' -> IPRun P c' os -> IPRun P c os
| IPOut c o c' os : IStep P c (EOut o) c' -> IPRun P c' os -> IPRun P c (o :: os).

Definition IObs (P : HP3) (xs : list bytes) (vs : list view) : Prop :=
  exists s os, sp_init P s /\ IRun P (IC s [] xs IOpen) os /\ vs = map vw os.

Definition IPObs (P : HP3) (xs : list bytes) (vs : list view) : Prop :=
  exists s os, sp_init P s /\ IPRun P (IC s [] xs IOpen) os /\ vs = map vw os.

Definition VObs (P : HP3) (x : bytes) (vs : list view) : Prop := exists os, Obs hcont P x os /\ vs = map vw os.
Definition VPObs (P : HP3) (x : bytes) (vs : list view) : Prop := exists os, PObs hcont P x os /\ vs = map vw os.

(** ** P327: lifecycle *)
Theorem istep_open P c e c' : IStep P c e c' -> i_stat c = IOpen.
Proof. destruct 1; reflexivity. Qed.

Theorem wait_only P s b t e c' :
  (forall o s', sp_step P s b o s' -> o = ONeedMore) -> IStep P (IC s b t IOpen) e c' ->
  (exists y t', t = y :: t' /\ e = EIn y) \/ (t = [] /\ e = EOut ONeedMore /\ i_stat c' = IEnded).
Proof.
  intros W H. inversion H as [s1 b1 y t1|s1 b1 t1 r rest c s2 St|s1 b1 t1 k s2 St|s1 b1 s2 St]; subst.
  - left. exists y, t1. split; reflexivity.
  - discriminate (W _ _ St).
  - discriminate (W _ _ St).
  - right. split; [reflexivity|split; reflexivity].
Qed.

(** ** P328 *)
Definition final (o : outcome) (st : ist) : Prop :=
  match o with
  | OAccept _ _ true => st = IClosed
  | OAccept _ _ false => False
  | OReject k => st = IFailed k
  | ONeedMore => st = IEnded
  end.

(** The last output fixes the terminal status. *)
Inductive IRunTo (P : HP3) : icfg (sp_st P) -> list outcome -> icfg (sp_st P) -> Prop :=
| ITDone c : i_stat c <> IOpen -> IRunTo P c [] c
| ITIn c y c' os c'' : IStep P c (EIn y) c' -> IRunTo P c' os c'' -> IRunTo P c os c''
| ITOut c o c' os c'' : IStep P c (EOut o) c' -> IRunTo P c' os c'' -> IRunTo P c (o :: os) c''.

Lemma irun_to P c os : IRun P c os <-> exists c', IRunTo P c os c'.
Proof.
  split.
  - induction 1 as [c N|c y c' os St _ (c'' & IH)|c o c' os St _ (c'' & IH)].
    + exists c. exact (ITDone P c N).
    + exists c''. exact (ITIn P c y c' os c'' St IH).
    + exists c''. exact (ITOut P c o c' os c'' St IH).
  - intros (c' & H). induction H as [c N|c y c' os c'' St _ IH|c o c' os c'' St _ IH].
    + exact (IRDone P c N).
    + exact (IRIn P c y c' os St IH).
    + exact (IROut P c o c' os St IH).
Qed.

Theorem irun_terminal P c os c' : IRunTo P c os c' -> i_stat c = IOpen ->
  exists o os0, os = os0 ++ [o] /\ final o (i_stat c') /\ Forall (fun o => hcont o <> None) os0.
Proof.
  induction 1 as [c N|c y c' os c'' St _ IH|c o c' os c'' St R IH]; intros Op.
  - contradiction.
  - inversion St; subst. exact (IH eq_refl).
  - inversion St as [|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; subst.
    + destruct cl.
      * inversion R as [c1 N1|c1 y1 c2 os1 c3 St1 _|c1 o1 c2 os1 c3 St1 _]; subst;
          [|inversion St1|inversion St1].
        exists (OAccept r rest true), []. split; [reflexivity|split; [reflexivity|constructor]].
      * destruct (IH eq_refl) as (o' & os0 & -> & F & Fa). exists o', (OAccept r rest false :: os0).
        split; [reflexivity|split; [exact F|constructor; [discriminate|exact Fa]]].
    + inversion R as [c1 N1|c1 y1 c2 os1 c3 St1 _|c1 o1 c2 os1 c3 St1 _]; subst; [|inversion St1|inversion St1].
      exists (OReject k), []. split; [reflexivity|split; [reflexivity|constructor]].
    + inversion R as [c1 N1|c1 y1 c2 os1 c3 St1 _|c1 o1 c2 os1 c3 St1 _]; subst; [|inversion St1|inversion St1].
      exists ONeedMore, []. split; [reflexivity|split; [reflexivity|constructor]].
Qed.

(** Paths with their outputs, for the correspondence with [lstep]. *)
Definition outs (e : iev) : list outcome := match e with EIn _ => [] | EOut o => [o] end.

Inductive IPath (P : HP3) : icfg (sp_st P) -> list outcome -> icfg (sp_st P) -> Prop :=
| IPRefl c : IPath P c [] c
| IPSnoc c os c' e c'' : IPath P c os c' -> IStep P c' e c'' -> IPath P c (os ++ outs e) c''.

(** The input ends only where the profile waits. *)
Theorem ended_waits P c os c' : IPath P c os c' -> i_stat c = IOpen -> i_stat c' = IEnded ->
  exists s, sp_step P s (i_buf c') ONeedMore (i_st c').
Proof.
  destruct 1 as [c|c os c' e c'' _ St]; intros Op E; [rewrite Op in E; discriminate|].
  destruct St as [s b y t|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; cbn in E; try discriminate.
  - destruct cl; discriminate.
  - exists s. exact Sp.
Qed.

(** ** P324: accounting for every byte *)

(** A read consumes a prefix of the buffer. *)
Definition ISuffix (P : HP3) : Prop :=
  forall s p r rest c s', sp_step P s p (OAccept r rest c) s' -> exists pre, p = pre ++ rest.

Definition Accounted (x : bytes) {S} (c : icfg S) : Prop :=
  exists consumed, consumed ++ i_buf c ++ concat (i_todo c) = x.

Theorem accounted_inv P xs : ISuffix P ->
  Invariant (icfg (sp_st P)) iev (IInit P xs) (IStep P) (Accounted (concat xs)).
Proof.
  intros Su. apply ind_invariant. split.
  - intros c (_ & Eb & Et & _). exists []. rewrite Eb, Et. reflexivity.
  - intros c e c' (k & Ek) St. destruct St as [s b y t|s b t r rest cl s' Sp|s b t k' s' Sp|s b s' Sp]; unfold Accounted; cbn in *.
    + exists k. rewrite <- Ek. rewrite ?app_assoc. reflexivity.
    + destruct (Su _ _ _ _ _ _ Sp) as (pre & ->). exists (k ++ pre). rewrite <- Ek. rewrite ?app_assoc. reflexivity.
    + exists k. exact Ek.
    + exists k. exact Ek.
Qed.

(** At the end the buffer is what is left unread of the input. *)
Theorem ended_unread P xs c : ISuffix P -> Reach (icfg (sp_st P)) iev (IInit P xs) (IStep P) c ->
  i_stat c = IEnded -> i_todo c = [] /\ exists consumed, consumed ++ i_buf c = concat xs.
Proof.
  intros Su R E. assert (T : i_todo c = []).
  { inversion R as [c1 I|c0 e c1 R0 St]; subst.
    - destruct I as (_ & _ & _ & S). rewrite S in E. discriminate.
    - inversion St; subst; cbn in *; try discriminate; try reflexivity.
      match goal with H : (if ?b then _ else _) = _ |- _ => destruct b; discriminate end. }
  split; [exact T|]. destruct (accounted_inv P xs Su c R) as (k & Ek). exists k. rewrite T, app_nil_r in Ek. exact Ek.
Qed.

(** ** P325 *)

(** Reads that accept or refuse are kept when bytes are appended. *)
Definition IStable (P : HP3) : Prop :=
  (forall s p y r rest c s', sp_step P s p (OAccept r rest c) s' -> sp_step P s (p ++ y) (OAccept r (rest ++ y) c) s') /\
  (forall s p y k s', sp_step P s p (OReject k) s' -> sp_step P s (p ++ y) (OReject k) s').

(** Deliver every chunk first. *)
Lemma deliver_all P s b t st os : IRun P (IC s (b ++ concat t) [] st) os -> st = IOpen -> IRun P (IC s b t st) os.
Proof.
  revert b. induction t as [|y t IH]; intros b H Op; [rewrite app_nil_r in H; exact H|]. subst st.
  apply (IRIn P _ y (IC s (b ++ y) t IOpen) os (I_in P s b y t)). apply IH; [|reflexivity].
  cbn in H. rewrite <- app_assoc. exact H.
Qed.

Lemma run_irun P s x os : Run hcont P s x os -> IRun P (IC s x [] IOpen) os.
Proof.
  induction 1 as [s x o s' St C|s x o y s' os St C _ IH].
  - destruct o as [r rest [|]|k|].
    + apply (IROut P _ _ (IC s' rest [] IClosed)); [exact (I_read P s x [] r rest true s' St)|apply IRDone; discriminate].
    + discriminate C.
    + apply (IROut P _ _ (IC s' x [] (IFailed k))); [exact (I_rej P s x [] k s' St)|apply IRDone; discriminate].
    + apply (IROut P _ _ (IC s' x [] IEnded)); [exact (I_end P s x s' St)|apply IRDone; discriminate].
  - destruct (hcont_some _ _ C) as (r & ->).
    exact (IROut P _ _ (IC s' y [] IOpen) os (I_read P s x [] r y false s' St) IH).
Qed.

Theorem inc_complete P xs vs : VObs P (concat xs) vs -> IObs P xs vs.
Proof.
  intros (os & (s & I & R) & ->). exists s, os. split; [exact I|split; [|reflexivity]].
  apply deliver_all; [|reflexivity]. exact (run_irun P s _ os R).
Qed.

Theorem inc_sound P xs vs : IStable P -> IObs P xs vs -> VObs P (concat xs) vs.
Proof.
  intros (Sa & Sr) (s0 & os & I & R & ->).
  assert (K : forall c os, IRun P c os -> i_stat c = IOpen ->
            exists os', Run hcont P (i_st c) (i_buf c ++ concat (i_todo c)) os' /\ map vw os' = map vw os).
  { clear -Sa Sr. induction 1 as [c N|c y c' os St _ IH|c o c' os St R IH]; intros Op; [contradiction|..].
    - inversion St; subst. cbn in *. destruct (IH eq_refl) as (os' & R' & E). exists os'. split; [|exact E].
      rewrite <- app_assoc in R'. exact R'.
    - inversion St as [|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; subst; cbn in *.
      + destruct cl.
        * inversion R as [c1 N1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
          exists [OAccept r (rest ++ concat t) true]. split; [|reflexivity].
          exact (RunEnd hcont P s _ _ s' (Sa _ _ _ _ _ _ _ Sp) eq_refl).
        * destruct (IH eq_refl) as (os' & R' & E). exists (OAccept r (rest ++ concat t) false :: os'). split; [|cbn; rewrite E; reflexivity].
          exact (RunCont hcont P s _ _ _ s' os' (Sa _ _ _ _ _ _ _ Sp) eq_refl R').
      + inversion R as [c1 N1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
        exists [OReject k]. split; [|reflexivity]. exact (RunEnd hcont P s _ _ s' (Sr _ _ _ _ _ Sp) eq_refl).
      + inversion R as [c1 N1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
        exists [ONeedMore]. split; [|reflexivity]. rewrite app_nil_r. exact (RunEnd hcont P s _ _ s' Sp eq_refl). }
  destruct (K _ os R eq_refl) as (os' & R' & E). exists os'. split; [exists s0; split; [exact I|exact R']|symmetry; exact E].
Qed.

Theorem inc_iff P xs vs : IStable P -> IObs P xs vs <-> VObs P (concat xs) vs.
Proof. intros H. split; [apply inc_sound; exact H|apply inc_complete]. Qed.

(** The prefix form. *)
Lemma prun_iprun P s x os : PRun hcont P s x os -> IPRun P (IC s x [] IOpen) os.
Proof.
  induction 1 as [s x|s x o s' St C|s x o y s' os St C _ IH]; [apply IPStop|..].
  - destruct o as [r rest [|]|k|].
    + exact (IPOut P _ _ (IC s' rest [] IClosed) [] (I_read P s x [] r rest true s' St) (IPStop P _)).
    + discriminate C.
    + exact (IPOut P _ _ (IC s' x [] (IFailed k)) [] (I_rej P s x [] k s' St) (IPStop P _)).
    + exact (IPOut P _ _ (IC s' x [] IEnded) [] (I_end P s x s' St) (IPStop P _)).
  - destruct (hcont_some _ _ C) as (r & ->).
    exact (IPOut P _ _ (IC s' y [] IOpen) os (I_read P s x [] r y false s' St) IH).
Qed.

Theorem inc_pcomplete P xs vs : VPObs P (concat xs) vs -> IPObs P xs vs.
Proof.
  intros (os & (s & I & R) & ->). exists s, os. split; [exact I|split; [|reflexivity]].
  apply prun_iprun in R. clear I.
  assert (D : forall t b, IPRun P (IC s (b ++ concat t) [] IOpen) os -> IPRun P (IC s b t IOpen) os).
  { clear. induction t as [|y t IH]; intros b H; [rewrite app_nil_r in H; exact H|].
    apply (IPIn P _ y (IC s (b ++ y) t IOpen) os (I_in P s b y t)). apply IH. cbn in H. rewrite <- app_assoc. exact H. }
  exact (D xs [] R).
Qed.

Theorem inc_psound P xs vs : IStable P -> IPObs P xs vs -> VPObs P (concat xs) vs.
Proof.
  intros (Sa & Sr) (s0 & os & I & R & ->).
  assert (K : forall c os, IPRun P c os -> i_stat c = IOpen ->
            exists os', PRun hcont P (i_st c) (i_buf c ++ concat (i_todo c)) os' /\ map vw os' = map vw os).
  { clear -Sa Sr. induction 1 as [c|c y c' os St _ IH|c o c' os St R IH]; intros Op.
    - exists []. split; [apply PNil|reflexivity].
    - inversion St; subst. cbn in *. destruct (IH eq_refl) as (os' & R' & E). exists os'. split; [|exact E].
      rewrite <- app_assoc in R'. exact R'.
    - inversion St as [|s b t r rest cl s' Sp|s b t k s' Sp|s b s' Sp]; subst; cbn in *.
      + inversion R as [c1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst;
          [|destruct cl; [inversion St1|]|destruct cl; [inversion St1|]].
        * exists [OAccept r (rest ++ concat t) cl]. split; [|reflexivity].
          destruct cl; [exact (PEnd hcont P s _ _ s' (Sa _ _ _ _ _ _ _ Sp) eq_refl)|].
          exact (PCont hcont P s _ _ _ s' [] (Sa _ _ _ _ _ _ _ Sp) eq_refl (PNil hcont P _ _)).
        * destruct (IH eq_refl) as (os' & R' & E). exists (OAccept r (rest ++ concat t) false :: os'). split; [|cbn; rewrite E; reflexivity].
          exact (PCont hcont P s _ _ _ s' os' (Sa _ _ _ _ _ _ _ Sp) eq_refl R').
        * destruct (IH eq_refl) as (os' & R' & E). exists (OAccept r (rest ++ concat t) false :: os'). split; [|cbn; rewrite E; reflexivity].
          exact (PCont hcont P s _ _ _ s' os' (Sa _ _ _ _ _ _ _ Sp) eq_refl R').
      + inversion R as [c1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
        exists [OReject k]. split; [|reflexivity]. exact (PEnd hcont P s _ _ s' (Sr _ _ _ _ _ Sp) eq_refl).
      + inversion R as [c1|c1 y1 c2 os1 St1 _|c1 o1 c2 os1 St1 _]; subst; [|inversion St1|inversion St1].
        exists [ONeedMore]. split; [|reflexivity]. rewrite app_nil_r. exact (PEnd hcont P s _ _ s' Sp eq_refl). }
  destruct (K _ os R eq_refl) as (os' & R' & E). exists os'. split; [exists s0; split; [exact I|exact R']|symmetry; exact E].
Qed.

(** ** P326: segmentation *)
Theorem seg_indep P xs ys vs : IStable P -> concat xs = concat ys -> IObs P xs vs <-> IObs P ys vs.
Proof. intros H E. rewrite !inc_iff by exact H. rewrite E. reflexivity. Qed.

Theorem stable_istable M : Stable M -> IStable (of_parser M).
Proof.
  intros (Sa & Sr). split.
  - intros [] p y r rest c [] H. exact (Sa p y r rest c H).
  - intros [] p y k [] H. exact (Sr p y k H).
Qed.

Theorem istable_stable M : IStable (of_parser M) -> Stable M.
Proof.
  intros (Sa & Sr). split.
  - intros x y r rest c H. exact (Sa tt x y r rest c tt H).
  - intros x y k H. exact (Sr tt x y k tt H).
Qed.

(** The counterexample: one byte is a closing request, two bytes are
    refused. *)
Definition r0 : request := mkRequest [] [] (1, 1) [] [] [].
Definition onebyte : parser := fun x => match x with [_] => OAccept r0 [] true | _ => OReject 400 end.

Theorem seg_dep :
  IObs (of_parser onebyte) [[x00]; [x01]] [VAcc r0 true] /\
  IObs (of_parser onebyte) [[x00; x01]] [VRej 400] /\
  ~ VObs (of_parser onebyte) [x00; x01] [VAcc r0 true] /\
  ~ IStable (of_parser onebyte).
Proof.
  assert (N : ~ VObs (of_parser onebyte) [x00; x01] [VAcc r0 true]).
  { intros (os & O & E). apply of_parser_obs in O. destruct (conn_head _ _ _ O) as (t & ->). discriminate E. }
  split; [|split; [|split; [exact N|]]].
  - exists tt, [OAccept r0 [] true]. split; [exact I|split; [|reflexivity]].
    eapply IRIn; [exact (I_in (of_parser onebyte) tt [] [x00] [[x01]])|]. cbn.
    eapply IROut; [exact (I_read (of_parser onebyte) tt [x00] [[x01]] r0 [] true tt eq_refl)|].
    apply IRDone. discriminate.
  - apply inc_complete. exists [OReject 400]. split; [|reflexivity].
    apply of_parser_obs. exact (CEnd onebyte [x00; x01] eq_refl).
  - intros (Sa & _). specialize (Sa tt [x00] [x01] r0 [] true tt eq_refl). discriminate Sa.
Qed.

(** If no segmentation adds prefix views, a reader keeps the views of
    its accepts and refusals when bytes are appended. *)
Theorem istable_necessary M :
  (forall xs vs, IPObs (of_parser M) xs vs -> VPObs (of_parser M) (concat xs) vs) ->
  (forall p y r rest c, M p = OAccept r rest c -> exists rest', M (p ++ y) = OAccept r rest' c) /\
  (forall p y k, M p = OReject k -> M (p ++ y) = OReject k).
Proof.
  intros H. assert (One : forall p y o, M p = o -> o <> ONeedMore -> exists o', M (p ++ y) = o' /\ vw o' = vw o).
  { intros p y o E Nm. assert (O : IPObs (of_parser M) [p; y] [vw o]).
    { exists tt, [o]. split; [exact I|split; [|reflexivity]].
      eapply IPIn; [exact (I_in (of_parser M) tt [] p [y])|]. cbn.
      destruct o as [r rest c|k|]; [| |contradiction].
      - eapply IPOut; [exact (I_read (of_parser M) tt p [y] r rest c tt E)|apply IPStop].
      - eapply IPOut; [exact (I_rej (of_parser M) tt p [y] k tt E)|apply IPStop]. }
    apply H in O. destruct O as (os & (u & _ & R) & Ev). cbn in R. rewrite app_nil_r in R.
    destruct os as [|o' os]; [discriminate Ev|]. injection Ev as Ev Eo.
    inversion R as [|s1 x1 o1 s' St _|s1 x1 o1 y1 s' os1 St _ _]; subst; exists o'; split; first [exact St|exact (eq_sym Ev)]. }
  split.
  - intros p y r rest c E. destruct (One p y _ E ltac:(discriminate)) as (o' & E' & V).
    destruct o' as [r' rest' c'| |]; cbn in V; try discriminate. injection V as <- <-. exists rest'. exact E'.
  - intros p y k E. destruct (One p y _ E ltac:(discriminate)) as (o' & E' & V).
    destruct o' as [| k'|]; cbn in V; try discriminate. injection V as <-. exact E'.
Qed.

(** An incomplete message: the input ends while the profile waits on a
    nonempty buffer. *)
Theorem ended_incomplete P xs c : ISuffix P -> Reach (icfg (sp_st P)) iev (IInit P xs) (IStep P) c ->
  i_stat c = IEnded -> i_buf c <> [] -> exists consumed, consumed ++ i_buf c = concat xs /\ length consumed < length (concat xs).
Proof.
  intros Su R E Nb. destruct (ended_unread P xs c Su R E) as (_ & k & Ek). exists k. split; [exact Ek|].
  rewrite <- Ek, length_app. destruct (i_buf c); [contradiction|cbn; lia].
Qed.

(** Well-formed readers (v2's [ParserSpace.WellFormed]), the reference
    reader [spec q] among them, meet both conditions. *)
Theorem suffix_isuffix M : Suffix M -> ISuffix (of_parser M).
Proof. intros H [] p r rest c [] E. exact (H p r rest c E). Qed.

Theorem wellformed_inc M : WellFormed M -> IStable (of_parser M) /\ ISuffix (of_parser M).
Proof. intros (Su & _ & St). exact (conj (stable_istable M St) (suffix_isuffix M Su)). Qed.

Theorem spec_inc_iff q xs vs : IObs (of_parser (spec q)) xs vs <-> VObs (of_parser (spec q)) (concat xs) vs.
Proof. apply inc_iff, stable_istable, spec_stable. Qed.

(** ** P330: the conservative extension, in one statement

    Incremental observation extends complete-input observation
    conservatively: the complete-input views are always incremental
    views (one way, no condition); under [IStable] the converse holds
    (equality, for complete and for prefix observations), and then the
    segmentation does not matter; the converse fails without it
    ([seg_dep]), and for readers prefix inclusion over all segmentations
    forces view stability ([istable_necessary]).  Byte accounting is an
    invariant under [ISuffix]. *)
Definition P3IncBaseline : Prop :=
  (forall P xs vs, VObs P (concat xs) vs -> IObs P xs vs) /\
  (forall P xs vs, VPObs P (concat xs) vs -> IPObs P xs vs) /\
  (forall P, IStable P -> forall xs vs, IObs P xs vs <-> VObs P (concat xs) vs) /\
  (forall P, IStable P -> forall xs vs, IPObs P xs vs -> VPObs P (concat xs) vs) /\
  (forall P, IStable P -> forall xs ys vs, concat xs = concat ys -> IObs P xs vs <-> IObs P ys vs) /\
  (forall M, IStable (of_parser M) <-> Stable M) /\
  (IObs (of_parser onebyte) [[x00]; [x01]] [VAcc r0 true] /\
   ~ VObs (of_parser onebyte) [x00; x01] [VAcc r0 true] /\ ~ IStable (of_parser onebyte)) /\
  (forall M, (forall xs vs, IPObs (of_parser M) xs vs -> VPObs (of_parser M) (concat xs) vs) ->
     (forall p y r rest c, M p = OAccept r rest c -> exists rest', M (p ++ y) = OAccept r rest' c) /\
     (forall p y k, M p = OReject k -> M (p ++ y) = OReject k)) /\
  (forall P xs, ISuffix P -> Invariant (icfg (sp_st P)) iev (IInit P xs) (IStep P) (Accounted (concat xs))).

Theorem p3_iib_baseline : P3IncBaseline.
Proof.
  split; [exact inc_complete|]. split; [exact inc_pcomplete|].
  split; [intros P H xs vs; exact (inc_iff P xs vs H)|].
  split; [intros P H xs vs; exact (inc_psound P xs vs H)|].
  split; [intros P H xs ys vs; exact (seg_indep P xs ys vs H)|].
  split; [intros M; split; [exact (istable_stable M)|exact (stable_istable M)]|].
  split; [destruct seg_dep as (A & _ & B & C); exact (conj A (conj B C))|].
  split; [exact istable_necessary|exact accounted_inv].
Qed.
