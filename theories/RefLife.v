(** REF-IV. A compact server cursor. The unbounded transcript is ghost
    state, carried only by the simulation proof. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Export RefRender.
From FvHttp Require HFIngressDecisionRun.
Import ListNotations.

Definition origin := mkScfg false true no_limits Should (fun _ => False).
Inductive cont := Again (x : bytes) (p : option request) | Last | Handoff (z : bytes).
Inductive action := Pull | Output (w : bytes) (n : cont) | Disconnect.
Definition wait_with f x (p : option request) :=
  match p with
  | Some _ => Pull
  | None =>
    match preview x, early_reply x with
    | Some q, Some (r,true) => Output (wire f r (rser r)) Last
    | Some q, Some (r,false) =>
        Output (wire f r (rser r)) (Again x (Some q))
    | _, _ => Pull
    end
  end.
Definition on_wait := Eval cbv beta delta [wait_with] in wait_with original.
Definition route p w n :=
  match n with
  | Next z => Output w (Again z None)
  | Stop => Output w Last
  | Switched z => match p : option request with None => Output w (Handoff z) | _ => Disconnect end
  | _ => Disconnect
  end.
(** An expectation is answered even when the content turns out to be
    empty and complete at once. Nothing of it arrived, so the 100 is owed.
    A CONNECT with content gets its final refusal on the head instead. *)
Definition owes_100 q (p : option request) :=
  match p with
  | Some _ => false
  | None => expects_continue q && negb (connect_payload q) && (1 <=? snd (req_version q)) &&
      HFIngressDecisionRun.indicates (req_fields q) && is_nil_list (req_body q)
  end.
Definition hundred_with f x q := Output (wire f interim100 (rser interim100)) (Again x (Some q)).
Definition drive_with f e x p :=
  match server e x with
  | Finish => Disconnect
  | ReadMore => wait_with f x p
  | Send None r w _ => Output (wire f r w) Last
  | Send (Some q) r w n => if owes_100 q p then hundred_with f x q else route p (wire f r w) n
  end.

Definition drive e x p :=
  match server e x with
  | Finish => Disconnect
  | ReadMore => on_wait x p
  | Send None _ w _ => Output w Last
  | Send (Some q) _ w n => if owes_100 q p then hundred_with original x q else route p w n
  end.
Lemma unadorned e x p : drive e x p = drive_with original e x p.
Proof. reflexivity. Qed.
Lemma pull_independent f e x p : drive_with f e x p = Pull <-> drive e x p = Pull.
Proof.
  unfold drive_with,drive. destruct (server e x) as [| |[q|] r w n]; try (split; discriminate); try tauto.
  - unfold on_wait,wait_with. destruct p, (preview x), (early_reply x) as [[rr cl]|];
      try destruct cl; intuition discriminate.
  - destruct (owes_100 q p); [split; discriminate|]. destruct n,p; intuition discriminate.
Qed.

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
(** The log holds complete requests only, until a message that has not
    been answered with a 100 is refused; the loop does not go on then. *)
Definition only_taken l := Forall (fun a => exists q, a = Took q) l.
Definition growth s t n :=
  only_taken (s_log s) ->
  match n with
  | Again _ _ => True
  | _ => s_mode s = Reading -> forall st, server_says reader (s_end s) (s_in s) <> SRefuse (Some st)
  end -> only_taken (s_log t).
Definition queued s e w n :=
  exists t, SRun origin s t /\ growth s t n /\ s_left t = w /\ s_end t = s_end s /\ s_all t = s_all s /\ s_out t = s_out s /\
    (s_write t = WOpen \/ s_write t = WLast \/ s_write t = WSwitched) /\
    represents e n (mkSconn (s_all t) (s_in t) (s_end t) (s_log t) (s_mode t)
      (s_due t) (s_done t) (s_said t) (s_out t ++ w) [] (s_write t) (s_pre t)).

Lemma write_prefix s e w n : queued s e w n ->
  forall v u, w = v ++ u -> exists t, SRun origin s t /\ growth s t n /\
    s_all t = s_all s /\ s_out t = s_out s ++ v /\ s_left t = u /\ (u = [] -> represents e n t).
Proof.
  intros (t & R & Gr & L & _ & All & O & W & N) v u E. rewrite E in L,N.
  eexists. split; [eapply SR_step; [exact R|exact (W_write _ _ _ _ L W)]|].
  split; [exact Gr|].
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
  split; [intros G _; destruct cl; (apply Forall_app; split; [exact G|]; constructor; [eauto|constructor])|].
  do 3 (split; [reflexivity|]). split; [reflexivity|]. split; [destruct cl; cbn; auto|].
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
  split; [intros G _; apply Forall_app; split; [exact G|]; constructor; [eauto|constructor]|].
  repeat split; auto.
Qed.

(** The refusal, logged for any method that the octets leave possible. *)
Definition refused_at a x e l (g : list (list response)) o st m := mkSconn a x e (l ++ [Refused st m]) Halted true (length l) g o [] WOpen [].
Definition refused_said f a x e l g o st m :=
  mkSconn a x e (l ++ [Refused st m]) Halted true (S (length l)) (g ++ [[message f (bare_answer st)]]) o (wire f (bare_answer st) (rser (bare_answer st))) WLast [].
Lemma refused_steps f a x e l g o st m : server_says reader e x = SRefuse (Some st) -> AnswersFor x m ->
  SStep origin (cursor a x e l g o None) (refused_at a x e l g o st m) /\
  SStep origin (refused_at a x e l g o st m) (refused_said f a x e l g o st m).
Proof.
  intros E M. pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as H.
  rewrite E in H. destruct (says_status _ _ _ _ E) as (j & J & I). injection J as <-.
  assert (B : ReqBegun Should x).
  { destruct (begun_dec Should x) as [D|[->|[_ ->]]]; [exact D|destruct e; discriminate|destruct e; discriminate]. }
  split.
  - apply (W_take origin (cursor a x e l g o None) (Refused st m) Halted x true eq_refl).
    + apply R1_refuse; [exists x,[],e; rewrite app_nil_r; auto|left; auto].
    + apply E_stops. split; [exact H|]. split; [exact M|]. split; [|exact B].
      intros D. destruct I as [I|[I|[I|[]]]]; subst st; discriminate.
  - pose proof (rendered_wrote f _ _ _ _ _ (bare_wrote m false st I)) as WR.
    exact (W_answer origin (refused_at a x e l g o st m) (Refused st m) [message f (bare_answer st)] (wire f (bare_answer st) (rser (bare_answer st))) CClose true
      eq_refl eq_refl (idx l _) (ex_intro _ _ (ex_intro _ false (conj eq_refl (conj (same_status f (bare_answer st)) WR))))
      ltac:(discriminate) ltac:(auto) ltac:(auto) ltac:(intros _ _; cbn [refused_at s_pre map app last]; rewrite same_close; reflexivity)
      ltac:(discriminate) ltac:(discriminate)).
Qed.
Lemma refusal f a x e l g o st : server_says reader e x = SRefuse (Some st) ->
  queued (cursor a x e l g o None) e (wire f (bare_answer st) (rser (bare_answer st))) Last.
Proof.
  intros E. destruct (answers_for x) as (m & M).
  destruct (refused_steps f a x e l g o st m E M) as (T & U).
  exists (refused_said f a x e l g o st m). split; [eapply SR_step; [eapply SR_step; [constructor|exact T]|exact U]|].
  split; [intros _ N; destruct (N eq_refl _ E)|]. repeat split; auto.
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

Lemma send_early f a x e l g o q r cl :
  HeadOf x q -> 1 <= snd (req_version q) -> early_reply x = Some (r,cl) ->
  queued (cursor a x e l g o None) e (wire f r (rser r)) (if cl then Last else Again x (Some q)).
Proof.
  intros H V E.
  set (t := mkSconn a x e l (Bodying q) false (length l) g o [] WOpen []).
  assert (T : SStep origin (cursor a x e l g o None) t).
  { exact (W_pass origin (cursor a x e l g o None) (Bodying q) x eq_refl (R1_head _ _ _ _ _ H)). }
  unfold early_reply in E. destruct (preview x) as [h|] eqn:Pr; try discriminate.
  destruct (_ && _) eqn:K; [|destruct (expects_continue h); [|discriminate]].
  - injection E as <- <-.
    assert (O : rser_ok (req_method q) early413 = true).
    { destruct (preview_sound _ _ Pr) as [(z & G & _) _].
      destruct H as (z' & R & _). destruct (head_one _ _ _ _ _ _ _ _ G R) as (M & _).
      apply andb_true_iff in K as [_ K]. apply bytes_eqb_eq in K.
      assert (req_method q = req_method h) by congruence. rewrite H,K. reflexivity. }
    assert (F : RspOctets rstrict (req_method q) (rser early413) early413 CClose).
    { pose proof (octets_of _ _ O) as U. unfold tunnel in U. destruct (bytes_eqb _ s_CONNECT); exact U. }
    pose proof (W_early origin t q _ _ _ true eq_refl eq_refl eq_refl eq_refl eq_refl (wire_ok f _ _ _ _ F)
      ltac:(discriminate) ltac:(rewrite same_status; discriminate) ltac:(auto)
      ltac:(intros _; split; [intros _ _; cbn [s_pre t map app last]; rewrite same_close; reflexivity|discriminate])) as A.
    eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact T]|exact A]|].
    split; [intros G _; exact G|]. repeat split; auto.
  - injection E as <- <-.
    rewrite (proj2 (same_information f interim100 (rser interim100) ltac:(cbn [interim100 rsp_status]; lia))).
    pose proof (W_early origin t q _ _ _ false eq_refl eq_refl eq_refl eq_refl eq_refl (hundred _)
      ltac:(discriminate) ltac:(intros _; split; [exact V|split; reflexivity])
      ltac:(discriminate) ltac:(discriminate)) as A.
    eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact T]|exact A]|]. split; [intros G _; exact G|].
    do 3 (split; [reflexivity|]). split; [reflexivity|]. split; [left; reflexivity|].
    exists a,l,g,(o ++ rser interim100). reflexivity.
Qed.

Lemma send_hundred f a x e l g o q : HeadOf x q -> 1 <= snd (req_version q) ->
  queued (cursor a x e l g o None) e (wire f interim100 (rser interim100)) (Again x (Some q)).
Proof.
  intros H V. set (t := mkSconn a x e l (Bodying q) false (length l) g o [] WOpen []).
  assert (T : SStep origin (cursor a x e l g o None) t).
  { exact (W_pass origin (cursor a x e l g o None) (Bodying q) x eq_refl (R1_head _ _ _ _ _ H)). }
  rewrite (proj2 (same_information f interim100 (rser interim100) ltac:(cbn [interim100 rsp_status]; lia))).
  pose proof (W_early origin t q _ _ _ false eq_refl eq_refl eq_refl eq_refl eq_refl (hundred _)
    ltac:(discriminate) ltac:(intros _; split; [exact V|split; reflexivity])
    ltac:(discriminate) ltac:(discriminate)) as A.
  eexists. split; [eapply SR_step; [eapply SR_step; [constructor|exact T]|exact A]|]. split; [intros G _; exact G|].
  do 3 (split; [reflexivity|]). split; [reflexivity|]. split; [left; reflexivity|].
  exists a,l,g,(o ++ rser interim100). reflexivity.
Qed.

(** Once 100 is on the wire a framing error can still be answered.
    The early final closes the connection without logging a complete request. *)
Lemma after_continue f a x e l g o h st :
  server_says reader e x = SRefuse (Some st) ->
  queued (cursor a x e l g o (Some h)) e (wire f (bare_answer st) (rser (bare_answer st))) Last.
Proof.
  intros E. destruct (says_status _ _ _ _ E) as (j & J & I). injection J as <-.
  destruct (bare_ok (req_method h) st I) as [O N].
  pose proof (octets_of _ _ O) as F. cbn [bare_answer rsp_status rsp_fields] in F. rewrite N in F.
  assert (K : RspOctets rstrict (req_method h) (rser (bare_answer st)) (bare_answer st) CClose) by exact F.
  pose proof (W_early origin (cursor a x e l g o (Some h)) h _ _ _ true
    eq_refl eq_refl eq_refl eq_refl eq_refl (wire_ok f _ _ _ _ K)
    ltac:(discriminate) ltac:(rewrite same_status; destruct I as [<-|[<-|[<-|[]]]]; discriminate)
    ltac:(auto) ltac:(intros _; split; [intros _ _; cbn [cursor s_pre pre map app last]; rewrite same_close; reflexivity|discriminate])) as A.
  eexists. split; [eapply SR_step; [constructor|exact A]|]. split; [intros G _; exact G|]. repeat split; auto.
Qed.

(** Parametric history permits the same local proof to be lifted to a
    coupled run without dropping the peer's state. *)
Section History.
Variable P : sconn -> Prop.
Definition live_from a e x o p := exists l g, P (cursor a x e l g o p).
Definition tracks_from a e x o p :=
  match p with
  | None => live_from a e x o None
  | Some h => HeadOf x h /\ forall q, HeadOf x q -> live_from a e x o (Some q)
  end.
Definition emitted_from a e x o w n :=
  exists l g h, P (cursor a x e l g o h) /\ queued (cursor a x e l g o h) e w n.
Definition produced_from a e x o w n :=
  match n with
  | Again z (Some h) => HeadOf z h /\ forall q, HeadOf z q -> emitted_from a e x o w (Again z (Some q))
  | _ => emitted_from a e x o w n
  end.

Theorem push_with f a e x o p w n : tracks_from a e x o p -> drive_with f e x p = Output w n ->
  produced_from a e x o w n.
Proof.
  intros B. unfold drive_with,server.
  pose proof (server_says_ok no_limits reader e x eq_refl eq_refl) as H.
  destruct (server_says _ _ _) as [q z cl|st| |] eqn:E; try discriminate.
  - apply safer_read in H. clear E. remember (connection_close q cl) as c. clear Heqc cl. rename c into cl.
    assert (R : Req lenient_req x q z cl) by (inversion H; assumption).
    unfold dispatch. destruct (reply q cl) as [[r u] k] eqn:D.
    destruct (owes_100 q p) eqn:Ow.
    { destruct p as [h|]; [discriminate|]. unfold owes_100 in Ow. rewrite !andb_true_iff in Ow.
      destruct Ow as [[[[_ _] V] _] _]. apply Nat.leb_le in V. unfold hundred_with.
      assert (H0 : HeadOf x q) by (inversion R; subst; eexists; repeat split; eassumption).
      destruct B as (l & g & L). intros [= <- <-]. split; [exact H0|].
      intros q' Q. exists l,g,None. split; [exact L|]. apply send_hundred; [exact Q|].
      rewrite <- (proj2 (earlier_head _ [] _ _ H0 (head_of_more _ _ [] Q))). exact V. }
    destruct (rendered_good f _ _ _ _ _ (reply_good _ _ _ _ _ D)) as [W [[-> C]|[-> S]]].
    + assert (L : exists h, live_from a e x o h /\ (h = None \/ h = Some q)).
      { destruct p as [h|]; [exists (Some q)|exists None; auto].
        split; [apply (proj2 B)|auto]. inversion R; subst. eexists. repeat split; eassumption. }
      destruct L as (h & (l & g & L) & Ph).
      pose proof (regular a x e l g o h q z cl _ _ Ph R W C) as A.
      destruct cl; intros [= <- <-]; exists l,g,h; auto.
    + destruct p; [discriminate|]. intros [= <- <-].
      destruct B as (l & g & L). exists l,g,None. split; [exact L|].
      exact (switching _ _ _ _ _ _ _ _ _ _ _ R W S).
  - destruct st as [st|]; [|discriminate]. intros [= <- <-]. destruct p as [h|].
    + destruct B as [HH G]. destruct (G h HH) as (l & g & L). exists l,g,(Some h).
      split; [exact L|now apply after_continue].
    + destruct B as (l & g & L). exists l,g,None. split; [exact L|now apply refusal].
  - unfold wait_with. destruct p; [discriminate|]. destruct B as (l & g & L).
    destruct (preview x) as [h|] eqn:Pr; [|discriminate].
    destruct (preview_sound _ _ Pr) as [F V].
    destruct (early_reply x) as [[r cl]|] eqn:A; [|discriminate]. destruct cl.
    + intros [= <- <-]. exists l,g,None. split; [exact L|exact (send_early f _ _ _ _ _ _ _ _ _ F V A)].
    + intros [= <- <-].
      split; [exact F|]. intros q Q. exists l,g,None. split; [exact L|].
      assert (Z : req_version h = req_version q).
      { apply (proj2 (earlier_head _ [] _ _ F (head_of_more _ _ [] Q))). }
      rewrite Z in V. exact (send_early f _ _ _ _ _ _ _ _ _ Q V A).
Qed.

Theorem push_from a e x o p w n : tracks_from a e x o p -> drive e x p = Output w n ->
  produced_from a e x o w n.
Proof. exact (push_with original _ _ _ _ _ _ _). Qed.

End History.

Definition reached s := SRun origin sfresh s /\ only_taken (s_log s).
Definition live := live_from reached.
Definition tracks := tracks_from reached.
Definition emitted := emitted_from reached.
Definition produced := produced_from reached.
Definition push_sound := push_from reached.

Lemma initial : tracks [] EOpen [] [] None.
Proof. exists [],[]. split; constructor. Qed.
Lemma live_now a e x o p : tracks a e x o p -> live a e x o p.
Proof. destruct p; [intros [H A]; exact (A _ H)|auto]. Qed.
Lemma arrival a x o p y : tracks a EOpen x o p -> tracks (a ++ y) EOpen (x ++ y) o p.
Proof.
  assert (A : forall h, live a EOpen x o h -> live (a ++ y) EOpen (x ++ y) o h).
  { intros h (l & g & R & G). exists l,g. split; [|exact G]. eapply SR_step; [exact R|].
    exact (W_arrive origin (cursor a x EOpen l g o h) y eq_refl ltac:(discriminate)). }
  destruct p as [h|]; [|apply A]. intros [H G]. split; [now apply head_of_more|].
  intros q Q. apply A,G. exact (proj1 (earlier_head _ _ _ _ H Q)).
Qed.
Lemma ended a x o p e : tracks a EOpen x o p -> tracks a e x o p.
Proof.
  assert (A : forall h, live a EOpen x o h -> live a e x o h).
  { intros h (l & g & R & G). exists l,g. split; [|exact G]. destruct e; [exact R| |];
    (eapply SR_step; [exact R|apply W_end; [reflexivity|discriminate]]). }
  destruct p; [intros [H G]; split; [exact H|intros q Q; apply A,G,Q]|apply A].
Qed.

Lemma delivered a e x o w n : emitted a e x o w n ->
  exists t, SRun origin sfresh t /\ s_all t = a /\ s_out t = o ++ w /\ represents e n t /\
    (match n with Again _ _ => True | _ => forall st, server_says reader e x <> SRefuse (Some st) end ->
     only_taken (s_log t)).
Proof.
  intros (l & g & h & (R & T0) & Q).
  destruct (write_prefix _ _ _ _ Q w [] (eq_sym (app_nil_r _))) as (t & T & Gr & A & O & _ & N).
  exists t. split; [eapply srun_trans; eauto|]. repeat (split; [auto|]). 
  intros N0. apply Gr; [exact T0|]. destruct n; [exact I|intros _; exact N0..].
Qed.
Lemma resume a e x o w z p : produced a e x o w (Again z p) ->
  tracks a e z (o ++ w) p.
Proof.
  assert (D : forall h, emitted a e x o w (Again z h) -> live a e z (o ++ w) h).
  { intros h E. destruct (delivered _ _ _ _ _ _ E) as (t & R & A & O & (b & l & g & y & ->) & T).
    cbn [cursor s_all s_out] in A,O. subst. exists l,g. split; [exact R|exact (T I)]. }
  destruct p; [intros [H F]; split; [exact H|intros q Q; apply D,F,Q]|apply D].
Qed.

(** Executions record actual arrivals, end events and completed writes.
    Short/failed writes are handled at any boundary by [interrupted]. *)
Inductive Running : bytes -> ending -> bytes -> bytes -> option request -> Prop :=
| Fresh : Running [] EOpen [] [] None
| Arrive a x o p y : Running a EOpen x o p -> drive EOpen x p = Pull ->
    Running (a ++ y) EOpen (x ++ y) o p
| End a x o p e : Running a EOpen x o p -> drive EOpen x p = Pull ->
    Running a e x o p
| Flush a e x o p w z h : Running a e x o p -> drive e x p = Output w (Again z h) ->
    Running a e z (o ++ w) h
| FlushWith f a e x o p w z h : Running a e x o p -> drive_with f e x p = Output w (Again z h) ->
    Running a e z (o ++ w) h.

Theorem running_sound a e x o p : Running a e x o p -> tracks a e x o p.
Proof.
  induction 1; [apply initial|now apply arrival|now apply ended| |].
  - eapply resume. eapply push_sound; eassumption.
  - eapply resume. eapply (push_with reached f); eassumption.
Qed.

Theorem logged_execution a e x o p : Running a e x o p ->
  exists s, SRun origin sfresh s /\ s_all s = a /\ s_in s = x /\ s_end s = e /\ s_out s = o /\
    s_mode s = mode p /\ only_taken (s_log s) /\ s_done s = length (s_log s).
Proof.
  intros R. destruct (live_now _ _ _ _ _ (running_sound _ _ _ _ _ R)) as (l & g & L & T).
  eexists. split; [exact L|]. repeat (split; [reflexivity|]). split; [exact T|reflexivity].
Qed.
Theorem server_execution a e x o p : Running a e x o p ->
  exists s, SRun origin sfresh s /\ s_all s = a /\ s_in s = x /\ s_end s = e /\ s_out s = o.
Proof.
  intros R. destruct (logged_execution _ _ _ _ _ R) as (s & S & A & I & E & O & _). exists s. auto.
Qed.
Theorem interrupted_with f a e x o p w n v u : Running a e x o p ->
  drive_with f e x p = Output w n -> w = v ++ u ->
  exists s, SRun origin sfresh s /\ s_all s = a /\ s_out s = o ++ v /\ s_left s = u.
Proof.
  intros R E F. pose proof (push_with reached f _ _ _ _ _ _ _ (running_sound _ _ _ _ _ R) E) as P.
  assert (M : emitted a e x o w n).
  { destruct n as [z [h|]| |]; try exact P. destruct P as [H K]. exact (K _ H). }
  destruct M as (l & g & h & (L & _) & Q).
  destruct (write_prefix _ _ _ _ Q v u F) as (t & T & _ & A & O & U & _).
  exists t. split; [eapply srun_trans; eauto|]. auto.
Qed.
Theorem terminated a e x o p : Running a e x o p ->
  exists t, SRun origin sfresh t /\ s_write t = WGone /\ s_out t = o.
Proof.
  intros R. destruct (live_now _ _ _ _ _ (running_sound _ _ _ _ _ R)) as (l & g & L & _).
  destruct (drop_connection (cursor a x e l g o p) ltac:(discriminate)) as (t & T & G & O).
  exists t. split; [eapply srun_trans; eauto|]. auto.
Qed.
Theorem terminal_log f a e x o p w n : Running a e x o p ->
  drive_with f e x p = Output w n -> (n = Last \/ exists z, n = Handoff z) ->
  (forall st, server_says reader e x <> SRefuse (Some st)) ->
  exists t, SRun origin sfresh t /\ s_all t = a /\ s_out t = o ++ w /\ represents e n t /\ only_taken (s_log t).
Proof.
  intros R E N Nr. assert (M : emitted a e x o w n).
  { pose proof (push_with reached f _ _ _ _ _ _ _ (running_sound _ _ _ _ _ R) E) as P.
    destruct N as [->|[z ->]]; exact P. }
  destruct (delivered _ _ _ _ _ _ M) as (t & T1 & T2 & T3 & T4 & T5).
  exists t. do 4 (split; [assumption|]). apply T5. destruct n; auto.
Qed.
Theorem terminal_write_with f a e x o p w n : Running a e x o p ->
  drive_with f e x p = Output w n -> (n = Last \/ exists z, n = Handoff z) ->
  exists t, SRun origin sfresh t /\ s_all t = a /\ s_out t = o ++ w /\ represents e n t.
Proof.
  intros R E N. cut (emitted a e x o w n).
  { intros M. destruct (delivered _ _ _ _ _ _ M) as (t & T1 & T2 & T3 & T4 & _). eauto. }
  pose proof (push_with reached f _ _ _ _ _ _ _ (running_sound _ _ _ _ _ R) E) as P.
  destruct N as [->|[z ->]]; exact P.
Qed.

Definition interrupted := interrupted_with original.
Definition terminal_write := terminal_write_with original.
