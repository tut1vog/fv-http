(** REF-IV. A compact server cursor. The unbounded transcript is ghost
    state, carried only by the simulation proof. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Export RefServer.
Import ListNotations.

Definition origin := mkScfg false true no_limits Should (fun _ => False).
Inductive cont := Again (x : bytes) (p : option request) | Last | Handoff (z : bytes).
Inductive action := Pull | Push (w : bytes) (n : cont) | Disconnect.
Definition on_wait x (p : option request) :=
  match p with
  | Some _ => Pull
  | None =>
    match preview x, early_reply x with
    | Some q, Some (r,true) => Push (rser r) Last
    | Some q, Some (r,false) =>
        if bytes_eqb (req_method q) s_CONNECT then Pull
        else Push (rser r) (Again x (Some q))
    | _, _ => Pull
    end
  end.
Definition route p w n :=
  match n with
  | Next z => Push w (Again z None)
  | Stop => Push w Last
  | Switched z => match p : option request with None => Push w (Handoff z) | _ => Disconnect end
  | _ => Disconnect
  end.
Definition drive e x p :=
  match server e x with
  | Finish => Disconnect
  | ReadMore => on_wait x p
  | Send None _ w _ => match p with None => Push w Last | _ => Disconnect end
  | Send (Some _) _ w n => route p w n
  end.

Definition mode p := match p with Some q => Bodying q | None => Reading end.
Definition pre (p : option request) :=
  match p with Some _ => [(interim100,rser interim100)] | None => [] end.
Definition cursor a x e l g o p :=
  mkSconn a x e l (mode p) false (length l) g o [] WOpen (pre p).
Definition represents e n s :=
  match n with
  | Again z p => exists a l g o, s = cursor a z e l g o p
  | Last => s_write s = WLast
  | Handoff z => s_write s = WSwitched /\ s_in s = z
  end.
Definition queued s e w n :=
  exists t, SRun origin s t /\ s_left t = w /\ s_all t = s_all s /\ s_out t = s_out s /\
    (s_write t = WOpen \/ s_write t = WLast \/ s_write t = WSwitched) /\
    represents e n (mkSconn (s_all t) (s_in t) (s_end t) (s_log t) (s_mode t)
      (s_due t) (s_done t) (s_said t) (s_out t ++ w) [] (s_write t) (s_pre t)).

Lemma write_prefix s e w n : queued s e w n ->
  forall v u, w = v ++ u -> exists t, SRun origin s t /\
    s_all t = s_all s /\ s_out t = s_out s ++ v /\ s_left t = u /\ (u = [] -> represents e n t).
Proof.
  intros (t & R & L & All & O & W & N) v u E. rewrite E in L,N.
  eexists. split; [eapply SR_step; [exact R|exact (W_write _ _ _ _ L W)]|].
  split; [exact All|]. cbn [s_out s_left]. split; [now rewrite O|]. split; [reflexivity|].
  intros ->. rewrite app_nil_r in N. exact N.
Qed.

Lemma drop_connection s : s_write s <> WGone ->
  exists t, SRun origin s t /\ s_write t = WGone /\ s_out t = s_out s.
Proof.
  intros A. eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact (W_shut _ _ A)]|apply W_gone; reflexivity]|auto].
Qed.

Lemma idx {A} (l : list A) a : nth_error (l ++ [a]) (length l) = Some a.
Proof. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. Qed.

Definition taken a z e l g o p q (cl : bool) :=
  mkSconn a z e (l ++ [Took q]) (if cl then Halted else Reading) cl
    (length l) g o [] WOpen (pre p).
Lemma take_step a x e l g o p q z cl : (p = None \/ p = Some q) -> Req lenient_req x q z cl ->
  SStep origin (cursor a x e l g o p) (taken a z e l g o p q cl).
Proof.
  intros P R. apply (W_take origin (cursor a x e l g o p) (Took q) (if cl then Halted else Reading) z cl eq_refl).
  - assert (G : (if cl then Halted else Reading) = Halted \/
        ((if cl then Halted else Reading) = Reading /\ MayGoOn false q cl)).
    { destruct cl; [auto|right; split; [reflexivity|split; [reflexivity|exact (kept_req _ _ _ R)]]]. }
    destruct P as [->| ->]; [apply R1_take with (c:=cl)|apply R1_rest with (c:=cl)]; assumption.
  - apply E_took; [destruct cl; [auto|intros N; destruct (N (kept_req _ _ _ R))]|intros ->; reflexivity].
Qed.

Lemma hundred m : RspOctets rstrict m (rser interim100) interim100 CKeep.
Proof.
  assert (O : rser_ok m interim100 = true).
  { unfold rser_ok,rframe_ok,bodiless,no_cl,tunnel,no_body.
    destruct (bytes_eqb _ s_CONNECT), (bytes_eqb _ s_HEAD); reflexivity. }
  pose proof (octets_of _ _ O) as U. unfold tunnel in U. destruct (bytes_eqb _ s_CONNECT); exact U.
Qed.
Lemma group_ok p q r w k : Wrote (req_method q) (offers_upgrade q) [r] w false k ->
  Replied (Took q) (map fst (pre p) ++ [r]) (pre_text (pre p) ++ w) k.
Proof.
  intros W. exists false. destruct p; [|exact W].
  change (Wrote (req_method q) (offers_upgrade q) [interim100;r] ((rser interim100 ++ []) ++ w) false k).
  rewrite app_nil_r. eapply W_interim; [apply hundred|reflexivity|reflexivity|exact W].
Qed.

Lemma regular a x e l g o p q z cl r w : (p = None \/ p = Some q) ->
  Req lenient_req x q z cl ->
  Wrote (req_method q) (offers_upgrade q) [r] w false (keep cl) ->
  says_close (rsp_fields r) = cl ->
  queued (cursor a x e l g o p) e w (if cl then Last else Again z None).
Proof.
  intros P R W C. set (t := taken a z e l g o p q cl).
  assert (T : Told Should (map fst (pre p) ++ [r]) (if cl then Stop else Next [])).
  { intros _ E. destruct cl; [destruct p; exact C|discriminate]. }
  pose proof (W_answer origin t (Took q) [r] w (keep cl) cl eq_refl eq_refl
    (idx l _) (group_ok p _ _ _ _ W) ltac:(destruct cl; discriminate)
    ltac:(destruct cl; congruence || discriminate) (fun D _ => D) T
    ltac:(discriminate) ltac:(destruct p; discriminate)) as A.
  eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact (take_step _ _ _ _ _ _ _ _ _ _ P R)]|exact A]|].
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [destruct cl; cbn; auto|].
  destruct cl; [reflexivity|].
  exists a,(l ++ [Took q]),(g ++ [map fst (pre p) ++ [r]]),(o ++ w).
  unfold cursor at 1. rewrite length_app. cbn [length]. rewrite Nat.add_1_r. reflexivity.
Qed.

Lemma switching a x e l g o q z cl r w :
  Req lenient_req x q z cl ->
  Wrote (req_method q) (offers_upgrade q) [r] w false CTunnel ->
  SwitchOk q [r] ->
  queued (cursor a x e l g o None) e w (Handoff z).
Proof.
  intros R W S. assert (P : @None request = None \/ None = Some q) by auto. set (t := taken a z e l g o None q cl).
  assert (L : Datatypes.S (length l) = length (l ++ [Took q])) by (rewrite length_app; cbn; lia).
  pose proof (W_switch origin t (Took q) [r] w eq_refl eq_refl (idx l _) L
    (group_ok None _ _ _ _ W) ltac:(discriminate) ltac:(intros q' [= <-]; exact S) eq_refl) as A.
  eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact (take_step _ _ _ _ _ _ _ _ _ _ P R)]|exact A]|].
  repeat split; auto.
Qed.

Lemma refusal a x e l g o st : server_says lenient_req e x = SRefuse (Some st) ->
  queued (cursor a x e l g o None) e (rser (bare_answer st)) Last.
Proof.
  intros E. pose proof (server_says_ok no_limits lenient_req e x eq_refl eq_refl) as H.
  rewrite E in H. destruct (says_status _ _ _ _ E) as (j & J & I). injection J as <-.
  destruct (answers_for x) as (m & M).
  assert (B : ReqBegun Should x).
  { destruct (begun_dec Should x) as [D|[->|[_ ->]]]; [exact D|destruct e; discriminate|destruct e; discriminate]. }
  set (t := mkSconn a x e (l ++ [Refused st m]) Halted true (length l) g o [] WOpen []).
  assert (T : SStep origin (cursor a x e l g o None) t).
  { apply (W_take origin (cursor a x e l g o None) (Refused st m) Halted x true eq_refl).
    - apply R1_refuse; [exists x,[],e; rewrite app_nil_r; auto|left; auto].
    - apply E_stops. split; [exact H|]. split; [exact M|]. split; [|exact B].
      intros D. destruct I as [I|[I|[I|[]]]]; subst st; discriminate. }
  pose proof (W_answer origin t (Refused st m) [bare_answer st] (rser (bare_answer st)) CClose true
    eq_refl eq_refl (idx l _) (ex_intro _ _ (ex_intro _ false (conj eq_refl (conj eq_refl (bare_wrote m false st I)))))
    ltac:(discriminate) ltac:(auto) ltac:(auto) ltac:(intros _ _; reflexivity)
    ltac:(discriminate) ltac:(discriminate)) as A.
  eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact T]|exact A]|].
  repeat split; auto.
Qed.

(** A header can be used with the eventual body in HF's Bodying state.
    The program never guesses that body. *)
Lemma earlier_head x y h q : HeadOf x h -> HeadOf (x ++ y) q ->
  HeadOf x q /\ req_version h = req_version q.
Proof.
  intros (z & H & _) (z' & G & P).
  destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & U).
  rewrite <- app_assoc in G.
  destruct (head_one _ _ _ _ _ _ _ _ (U (z ++ y)) G) as (E & _ & <-).
  destruct (head_cut _ _ _ _ _ G) as (v & A & _ & V).
  apply app_inv_tail in A. subst v. split; [exists z; auto|congruence].
Qed.

Lemma send_early a x e l g o q r cl :
  HeadOf x q -> 1 <= snd (req_version q) -> early_reply x = Some (r,cl) ->
  queued (cursor a x e l g o None) e (rser r) (if cl then Last else Again x (Some q)).
Proof.
  intros H V E.
  set (t := mkSconn a x e l (Bodying q) false (length l) g o [] WOpen []).
  assert (T : SStep origin (cursor a x e l g o None) t).
  { exact (W_pass origin (cursor a x e l g o None) (Bodying q) x eq_refl (R1_head _ _ _ _ _ H)). }
  unfold early_reply in E. destruct (preview x) as [h|]; try discriminate.
  destruct (bytes_eqb _ _); [|destruct (expects_continue h); [|discriminate]].
  - injection E as <- <-.
    assert (O : rser_ok (req_method q) early413 = true).
    { unfold rser_ok,rframe_ok,bodiless,no_cl,tunnel,no_body.
      destruct (bytes_eqb _ s_CONNECT), (bytes_eqb _ s_HEAD); reflexivity. }
    assert (F : RspOctets rstrict (req_method q) (rser early413) early413 CClose).
    { pose proof (octets_of _ _ O) as U. unfold tunnel in U. destruct (bytes_eqb _ s_CONNECT); exact U. }
    pose proof (W_early origin t q _ _ _ true eq_refl eq_refl eq_refl eq_refl eq_refl F
      ltac:(discriminate) ltac:(discriminate) ltac:(auto)
      ltac:(intros _; split; [intros _ _; reflexivity|discriminate])) as A.
    eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact T]|exact A]|].
    repeat split; auto.
  - injection E as <- <-.
    pose proof (W_early origin t q _ _ _ false eq_refl eq_refl eq_refl eq_refl eq_refl (hundred _)
      ltac:(discriminate) ltac:(intros _; split; [exact V|split; reflexivity])
      ltac:(discriminate) ltac:(discriminate)) as A.
    eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact T]|exact A]|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|].
    exists a,l,g,(o ++ rser interim100). reflexivity.
Qed.

Definition live a e x o p := exists l g, SRun origin sfresh (cursor a x e l g o p).
Definition tracks a e x o p :=
  match p with
  | None => live a e x o None
  | Some h => HeadOf x h /\ forall q, HeadOf x q -> live a e x o (Some q)
  end.
Lemma initial : tracks [] EOpen [] [] None.
Proof. exists [],[]. constructor. Qed.
Lemma live_now a e x o p : tracks a e x o p -> live a e x o p.
Proof. destruct p; [intros [H A]; auto|auto]. Qed.
Lemma arrival a x o p y : tracks a EOpen x o p -> tracks (a ++ y) EOpen (x ++ y) o p.
Proof.
  assert (A : forall h, live a EOpen x o h -> live (a ++ y) EOpen (x ++ y) o h).
  { intros h (l & g & R). exists l,g. eapply SR_step; [exact R|].
    exact (W_arrive origin (cursor a x EOpen l g o h) y eq_refl ltac:(discriminate)). }
  destruct p as [h|]; [|apply A]. intros [H G]. split; [now apply head_of_more|].
  intros q Q. apply A,G. exact (proj1 (earlier_head _ _ _ _ H Q)).
Qed.
Lemma ended a x o p e : tracks a EOpen x o p -> tracks a e x o p.
Proof.
  assert (A : forall h, live a EOpen x o h -> live a e x o h).
  { intros h (l & g & R). exists l,g. destruct e; [exact R| |];
    (eapply SR_step; [exact R|apply W_end; [reflexivity|discriminate]]). }
  destruct p; [intros [H G]; split; auto|apply A].
Qed.

Definition emitted a e x o w n :=
  exists l g h, SRun origin sfresh (cursor a x e l g o h) /\ queued (cursor a x e l g o h) e w n.
Definition produced a e x o w n :=
  match n with
  | Again z (Some h) => HeadOf z h /\ forall q, HeadOf z q -> emitted a e x o w (Again z (Some q))
  | _ => emitted a e x o w n
  end.

Theorem push_sound a e x o p w n : tracks a e x o p -> drive e x p = Push w n ->
  produced a e x o w n.
Proof.
  intros B. unfold drive,server.
  pose proof (server_says_ok no_limits lenient_req e x eq_refl eq_refl) as H.
  destruct (server_says _ _ _) as [q z cl|st| |] eqn:E; try discriminate.
  - assert (R : Req lenient_req x q z cl) by (inversion H; assumption).
    unfold dispatch. destruct (reply q cl) as [[r u] k] eqn:D.
    destruct (reply_good _ _ _ _ _ D) as [W [[-> C]|[-> S]]].
    + assert (L : exists h, live a e x o h /\ (h = None \/ h = Some q)).
      { destruct p as [h|]; [exists (Some q)|exists None; auto].
        split; [apply (proj2 B)|auto]. inversion R; subst. eexists. repeat split; eassumption. }
      destruct L as (h & (l & g & L) & P).
      pose proof (regular a x e l g o h q z cl r u P R W C) as A.
      destruct cl; intros [= <- <-]; exists l,g,h; auto.
    + destruct p; [discriminate|]. intros [= <- <-].
      destruct B as (l & g & L). exists l,g,None. split; [exact L|].
      exact (switching _ _ _ _ _ _ _ _ _ _ _ R W S).
  - destruct st as [st|]; [|discriminate]. destruct p; [discriminate|].
    intros [= <- <-]. destruct B as (l & g & L). exists l,g,None. split; [exact L|now apply refusal].
  - unfold on_wait. destruct p; [discriminate|]. destruct B as (l & g & L).
    destruct (preview x) as [h|] eqn:P; [|discriminate].
    destruct (preview_sound _ _ P) as [F V].
    destruct (early_reply x) as [[r cl]|] eqn:A; [|discriminate]. destruct cl.
    + intros [= <- <-]. exists l,g,None. split; [exact L|exact (send_early _ _ _ _ _ _ _ _ _ F V A)].
    + destruct (bytes_eqb _ _); [discriminate|]. intros [= <- <-].
      split; [exact F|]. intros q Q. exists l,g,None. split; [exact L|].
      assert (Z : req_version h = req_version q).
      { apply (proj2 (earlier_head _ [] _ _ F (head_of_more _ _ [] Q))). }
      rewrite Z in V. exact (send_early _ _ _ _ _ _ _ _ _ Q V A).
Qed.

Lemma delivered a e x o w n : emitted a e x o w n ->
  exists t, SRun origin sfresh t /\ s_all t = a /\ s_out t = o ++ w /\ represents e n t.
Proof.
  intros (l & g & h & R & Q).
  destruct (write_prefix _ _ _ _ Q w [] (eq_sym (app_nil_r _))) as (t & T & A & O & _ & N).
  exists t. split; [eapply srun_trans; eauto|]. auto.
Qed.
Lemma resume a e x o w z p : produced a e x o w (Again z p) ->
  tracks a e z (o ++ w) p.
Proof.
  assert (D : forall h, emitted a e x o w (Again z h) -> live a e z (o ++ w) h).
  { intros h E. destruct (delivered _ _ _ _ _ _ E) as (t & R & A & O & b & l & g & y & ->).
    cbn [cursor s_all s_out] in A,O. subst. exists l,g. exact R. }
  destruct p; [intros [H F]; split; auto|apply D].
Qed.

(** Executions record actual arrivals, end events and completed writes.
    Short/failed writes are handled at any boundary by [interrupted]. *)
Inductive Running : bytes -> ending -> bytes -> bytes -> option request -> Prop :=
| Fresh : Running [] EOpen [] [] None
| Arrive a x o p y : Running a EOpen x o p -> drive EOpen x p = Pull ->
    Running (a ++ y) EOpen (x ++ y) o p
| End a x o p e : Running a EOpen x o p -> drive EOpen x p = Pull ->
    Running a e x o p
| Flush a e x o p w z h : Running a e x o p -> drive e x p = Push w (Again z h) ->
    Running a e z (o ++ w) h.

Theorem running_sound a e x o p : Running a e x o p -> tracks a e x o p.
Proof.
  induction 1; [apply initial|now apply arrival|now apply ended|].
  eapply resume. eapply push_sound; eassumption.
Qed.

Theorem server_execution a e x o p : Running a e x o p ->
  exists s, SRun origin sfresh s /\ s_all s = a /\ s_in s = x /\ s_end s = e /\ s_out s = o.
Proof.
  intros R. destruct (live_now _ _ _ _ _ (running_sound _ _ _ _ _ R)) as (l & g & L).
  eexists. split; [exact L|]. auto.
Qed.
Theorem interrupted a e x o p w n v u : Running a e x o p ->
  drive e x p = Push w n -> w = v ++ u ->
  exists s, SRun origin sfresh s /\ s_all s = a /\ s_out s = o ++ v /\ s_left s = u.
Proof.
  intros R E F. pose proof (push_sound _ _ _ _ _ _ _ (running_sound _ _ _ _ _ R) E) as P.
  assert (M : emitted a e x o w n).
  { destruct n as [z [h|]| |]; try exact P. destruct P as [H K]. auto. }
  destruct M as (l & g & h & L & Q).
  destruct (write_prefix _ _ _ _ Q v u F) as (t & T & A & O & U & _).
  exists t. split; [eapply srun_trans; eauto|]. auto.
Qed.
Theorem terminated a e x o p : Running a e x o p ->
  exists t, SRun origin sfresh t /\ s_write t = WGone /\ s_out t = o.
Proof.
  intros R. destruct (live_now _ _ _ _ _ (running_sound _ _ _ _ _ R)) as (l & g & L).
  destruct (drop_connection (cursor a x e l g o p) ltac:(discriminate)) as (t & T & G & O).
  exists t. split; [eapply srun_trans; eauto|]. auto.
Qed.
Theorem terminal_write a e x o p w n : Running a e x o p ->
  drive e x p = Push w n -> (n = Last \/ exists z, n = Handoff z) ->
  exists t, SRun origin sfresh t /\ s_all t = a /\ s_out t = o ++ w /\ represents e n t.
Proof.
  intros R E N. apply delivered with (x:=x).
  pose proof (push_sound _ _ _ _ _ _ _ (running_sound _ _ _ _ _ R) E) as P.
  destruct N as [->|[z ->]]; exact P.
Qed.
