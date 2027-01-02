(** * SK-Q7-T80: executions with HTTP/3 pushes, checked by computation

    Each execution below is a [SKH3Push.QRun], shown by [qgo], and its
    duties and verdict are decided by computation on it.

    - [normal]: the server promises push 0 on request stream 0, answers
      the request, and sends the pushed response on push stream 3.  The
      client uses both.  No desync under any reading;
    - [data_first]: the server sends the push stream before the promise,
      an order that the candidate model allows and against which no MUST
      of RFC 9114 was found (whether the RFC allows it is left to FS), and
      the client reads the pushed response before the promise.  It uses it
      once it has read the promise frame.  No desync under [RUse] and
      [RTold]; a desync under [RMake] and [RSend].  This shows how the
      readings differ; it is no proof that the order conforms;
    - [came_first]: the promise is sent first, the pushed response comes
      and is read first; the client waits.  No desync under any reading;
    - [two_parents]: one push promised on two request streams, with the
      same fields.  No desync under any reading;
    - [cancelled]: the client cancels the push, reads what comes anyway,
      stops reading and uses none of it.  No desync;
    - [misfiled]: the pushed response is registered as the response to
      the parent request.  A desync under every reading ([OwnTx] fails);
    - [used_early]: the client uses pushed content before the promise
      comes, the promise being said already.  No desync under [RUse]; a
      desync under [RTold] ([ToldFirst] fails);
    - [early_ask]: a response made for request 0 before the client began
      it.  A desync under every reading ([TimelyReq] fails);
    - [two_streams], [other_fields]: a push ID at the head of two push
      streams, and two promises of one push ID with other fields.  Each
      breaks a MUST of RFC 9114 and the candidate verdict sees no desync
      in it: what is missing is FS's to say (docs/sk-q7-t72.md).
    - [pushless]: a registered execution with no push, where the verdict
      is [TRMade3.Astray] ([old_verdict3]).

    These are executions of the model.  They are no protocol NO, and do
    not say that real software behaves so.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3End HFXBackH3 HXMade3 TRConn3 TRUnits3 TRMade3 SKH3Push.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Checking an execution *)
Definition cok (s : ist) (e : cev) : bool := match e with CX x => xok s x | _ => false end.
Definition cnext (s : ist) (e : cev) : ist := match e with CX x => xnext s x | _ => s end.
Lemma cok_step s e : cok s e = true -> CStep s e (cnext s e).
Proof. destruct e; cbn; try discriminate. intros H. constructor. exact (xok_step _ _ H). Qed.
Definition named_b (src : option tx) : bool := match src with Some (TReq i) => on_request i | _ => true end.
Definition qok (t : list qev) (s : ist) (e : qev) : bool := match e with
  | QMake src => x_live s AtServer && named_b src
  | QPut k e => cok s e && qcarries e && (k <? len (qmakes t))
  | QConn e => cok s e && negb (qcarries e)
  | QTake i p n => x_live s AtClient && in_message 0 (heard AtClient i (xs (qunder t))) p end.
Definition qnext (s : ist) (e : qev) : ist := match e with QPut _ e | QConn e => cnext s e | _ => s end.
Fixpoint qgo (t : list qev) (s : ist) (l : list qev) : option ist :=
  match l with [] => Some s | e :: r => if qok t s e then qgo (t ++ [e]) (qnext s e) r else None end.
Lemma qgo_run l : forall t s s', QRun t s -> qgo t s l = Some s' -> QRun (t ++ l) s'.
Proof.
  induction l as [|e l IH]; intros t s s' R G; cbn in G; [injection G as <-; now rewrite app_nil_r|].
  destruct (qok t s e) eqn:K; [|discriminate G]. replace (t ++ e :: l) with ((t ++ [e]) ++ l) by (rewrite <- app_assoc; reflexivity).
  apply (IH _ (qnext s e)); [|exact G]. destruct e as [src|k e|e|i p n]; cbn in K |- *; rewrite ?andb_true_iff in K.
  - destruct K as [L N]. constructor; [exact R|exact L|]. intros j ->. exact N.
  - destruct K as [[C Q] L]. apply Nat.ltb_lt in L. econstructor; [exact R|exact (cok_step _ _ C)|exact Q|exact L].
  - destruct K as [C Q]. apply negb_true_iff in Q. econstructor; [exact R|exact (cok_step _ _ C)|exact Q].
  - destruct K as [L M]. constructor; [exact R|exact L|]. apply in_message_is in M as (v & txt & u & w & E & Mu & Lp). exists v, txt, u, w. auto.
Qed.
Definition runs (l : list qev) : bool := match qgo [] ist0 l with Some _ => true | None => false end.
Lemma runs_ok l : runs l = true -> exists s, QRun l s.
Proof. unfold runs. destruct (qgo [] ist0 l) as [s|] eqn:G; [|discriminate]. intros _. exists s. exact (qgo_run l [] ist0 s Q_here G). Qed.

(** ** Deciding the duties *)
Fixpoint allp {A} (f : list A -> A -> bool) (past l : list A) : bool := match l with [] => true | e :: r => f past e && allp f (past ++ [e]) r end.
Lemma allp_at {A} (f : list A -> A -> bool) a e b : forall p, allp f p (a ++ e :: b) = true -> f (p ++ a) e = true.
Proof.
  induction a as [|x a IH]; intros p H; cbn in H; rewrite andb_true_iff in H; [rewrite app_nil_r; tauto|].
  rewrite <- (IH (p ++ [x])) by tauto. now rewrite <- app_assoc.
Qed.
Lemma allp_at0 {A} (f : list A -> A -> bool) a e b : allp f [] (a ++ e :: b) = true -> f a e = true.
Proof. intros H. exact (allp_at f a e b [] H). Qed.

Definition tx_eqb (a b : tx) : bool := if tx_dec a b then true else false.
Definition otx_eqb (a b : option tx) : bool := match a, b with Some x, Some y => tx_eqb x y | None, None => true | _, _ => false end.
Lemma otx_eqb_eq a b : otx_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; auto. unfold tx_eqb. destruct (tx_dec t t0); [now intros _; subst|discriminate]. Qed.
Definition ootx_eqb (a b : option (option tx)) : bool := match a, b with Some x, Some y => otx_eqb x y | None, None => true | _, _ => false end.
Lemma ootx_eqb_eq a b : ootx_eqb a b = true -> a = b.
Proof. destruct a, b; cbn; try discriminate; auto. intros E. now rewrite (otx_eqb_eq _ _ E). Qed.

Definition psaid_b (c : list cev) (p : nat) : bool := existsb (fun e => match e with CX (XSay AtServer _ _ (UFrame (FPromise q _)) _) => q =? p | _ => false end) c.
Definition told_b (c : list cev) (p : nat) : bool := existsb (fun e => match e with CX (XRead AtClient _ _ (UFrame (FPromise q _))) => q =? p | _ => false end) c.
Definition begun_b (i : nat) (c : list cev) : bool := existsb (fun x => of_message (snd x)) (said AtClient i (xs c)).
Lemma psaid_b_iff c p : psaid_b c p = true <-> PSaid c p.
Proof.
  unfold psaid_b, PSaid, Promise_said. rewrite existsb_exists. split.
  - intros (e & I & E). destruct e as [[w i txt u fs| | | | | | | |]| |]; try discriminate. destruct w; try discriminate. destruct u as [|[]| |]; try discriminate.
    apply Nat.eqb_eq in E. subst. eauto.
  - intros (i & fs & txt & blk & I). eexists. split; [exact I|]. apply Nat.eqb_refl.
Qed.
Lemma told_b_iff c p : told_b c p = true <-> Told3 c p.
Proof.
  unfold told_b, Told3. rewrite existsb_exists. split.
  - intros (e & I & E). destruct e as [[| |w i txt u| | | | | |]| |]; try discriminate. destruct w; try discriminate. destruct u as [|[]| |]; try discriminate.
    apply Nat.eqb_eq in E. subst. eauto.
  - intros (i & txt & blk & I). eexists. split; [exact I|]. apply Nat.eqb_refl.
Qed.
Lemma begun_b_iff i c : begun_b i c = true <-> Begun i c.
Proof. unfold begun_b, Begun. rewrite existsb_exists. reflexivity. Qed.

Definition bytx_b (past : list qev) (e : qev) : bool := match e with QTake s _ n => otx_eqb (stream_tx (heard AtClient s (xs (qunder past))) s) (Some n) | _ => true end.
Definition told_first_b (past : list qev) (e : qev) : bool := match e with QTake _ _ (TPush p) => told_b (qunder past) p | _ => true end.
Definition said_first_b (past : list qev) (e : qev) : bool := match e with QTake _ _ (TPush p) => psaid_b (qunder past) p | _ => true end.
Definition own_b (past : list qev) (e : qev) : bool := match e with QPut k (CX (XSay AtServer s _ _ _)) => ootx_eqb (nth_error (qmakes past) k) (Some (stream_tx (said AtServer s (xs (qunder past))) s)) | _ => true end.
Definition timely_b (past : list qev) (e : qev) : bool := match e with QMake (Some (TReq i)) => existsb (fun x => message_frame (snd x)) (heard AtServer i (xs (qunder past))) | _ => true end.
Definition made_b (past : list qev) (e : qev) : bool := match e with QMake (Some (TPush p)) => psaid_b (qunder past) p | _ => true end.
Definition sent_b (past : list qev) (e : qev) : bool := match e with
  | QPut _ (CX (XSay AtServer s _ _ _)) => match stream_tx (said AtServer s (xs (qunder past))) s with Some (TPush p) => psaid_b (qunder past) p | _ => true end
  | _ => true end.
Definition header_b (past : list cev) (e : cev) : bool := match e with
  | CX (XSay AtServer s _ u _) => if server_uni s && message_frame u then match header_of (said AtServer s (xs past)) with Some _ => true | None => false end else true
  | _ => true end.

Lemma bytx_ok t : allp bytx_b [] t = true -> ByTx t.
Proof. intros H s pos n tu (t3 & ->). apply allp_at0 in H. exact (otx_eqb_eq _ _ H). Qed.
Lemma told_first_ok t : allp told_first_b [] t = true -> ToldFirst t.
Proof. intros H s pos p tu (t3 & ->). apply allp_at0 in H. exact (proj1 (told_b_iff _ _) H). Qed.
Lemma said_first_ok t : allp said_first_b [] t = true -> SaidFirst t.
Proof. intros H s pos p tu (t3 & ->). apply allp_at0 in H. exact (proj1 (psaid_b_iff _ _) H). Qed.
Lemma own_ok t : allp own_b [] t = true -> OwnTx t.
Proof. intros H t1 k s txt u fs t2 ->. apply allp_at0 in H. exact (ootx_eqb_eq _ _ H). Qed.
Lemma timely_ok t : allp timely_b [] t = true -> TimelyReq t.
Proof. intros H t0 i t3 ->. apply allp_at0 in H. cbn in H. apply existsb_exists in H as (x & I & M). exists x. auto. Qed.
Lemma made_ok t : allp made_b [] t = true -> PromiseMade t.
Proof. intros H t0 p t3 ->. apply allp_at0 in H. exact (proj1 (psaid_b_iff _ _) H). Qed.
Lemma sent_ok t : allp sent_b [] t = true -> PromiseSent t.
Proof. intros H t1 k s txt u fs t2 p -> X. apply allp_at0 in H. cbn in H. rewrite X in H. exact (proj1 (psaid_b_iff _ _) H). Qed.
Lemma header_ok c : allp header_b [] c = true -> HeaderFirst c.
Proof.
  intros H c1 s txt u fs c2 -> Us Mu. apply allp_at0 in H. cbn [header_b] in H. rewrite Us, Mu in H. cbn [andb] in H.
  destruct (header_of (said AtServer s (xs c1))); [discriminate|discriminate H].
Qed.

(** Units compared where they can be; a [false] only loses the check. *)
Definition frame_eqb (f g : frame) : bool := match f, g with
  | FData a, FData b | FHeaders a, FHeaders b => bytes_eqb a b
  | FCancel a, FCancel b | FGoaway a, FGoaway b | FMaxPush a, FMaxPush b => a =? b
  | FPromise a x, FPromise b y => (a =? b) && bytes_eqb x y
  | _, _ => false end.
Definition unit_eqb (u v : unit3) : bool := match u, v with UType a, UType b => a =? b | UFrame f, UFrame g => frame_eqb f g | _, _ => false end.
Lemma unit_eqb_eq u v : unit_eqb u v = true -> u = v.
Proof.
  destruct u as [a|f| |], v as [b|g| |]; cbn; intros E; try discriminate E.
  - apply Nat.eqb_eq in E. now subst.
  - destruct f, g; cbn in E; try discriminate E; rewrite ?andb_true_iff, ?Nat.eqb_eq, ?bytes_eqb_eq in E; intuition congruence.
Qed.
Fixpoint prefix_b (l l' : list (bytes * unit3)) : bool := match l, l' with
  | [], _ => true | (a, u) :: r, (b, v) :: r' => bytes_eqb a b && unit_eqb u v && prefix_b r r' | _, _ => false end.
Lemma prefix_b_ok l : forall l', prefix_b l l' = true -> exists z, l' = l ++ z.
Proof.
  induction l as [|[a u] l IH]; intros l' H.
  - exists l'. reflexivity.
  - destruct l' as [|[b v] l']; [discriminate H|]. cbn [prefix_b] in H. rewrite !andb_true_iff in H.
    destruct H as [[A U] P]. apply bytes_eqb_eq in A. apply unit_eqb_eq in U. destruct (IH _ P) as (z & ->). subst. exists z. reflexivity.
Qed.
Definition sound_b (past : list cev) (e : cev) : bool := match e with
  | CX (XRead w i _ _) => prefix_b (heard w i (xs (past ++ [e]))) (said (opposite w) i (xs (past ++ [e])))
  | _ => true end.
Lemma heard_one w i e : heard w i (xs [e]) = [] \/ exists txt u, e = CX (XRead w i txt u) /\ heard w i (xs [e]) = [(txt, u)].
Proof.
  destruct e as [[| |w' i' txt u| | | | | |]| |]; cbn; auto. destruct (same_side w' w && (i' =? i)) eqn:E; [|auto]. right. apply andb_true_iff in E as [E1 E2].
  apply same_side_iff in E1. apply Nat.eqb_eq in E2. subst. eauto.
Qed.
Lemma sound_ok c : allp sound_b [] c = true -> Sound3 c.
Proof.
  intros H c1 c2 ->. revert c2 H. induction c1 as [|e c1 IH] using rev_ind; intros c2 H w i; [exists (said (opposite w) i (xs [])); reflexivity|].
  rewrite <- app_assoc in H. destruct (IH _ H w i) as (z & E). rewrite !xs_app, said_app, heard_app.
  destruct (heard_one w i e) as [N|(txt & u & -> & N)].
  - rewrite N, app_nil_r, E, <- app_assoc. eauto.
  - apply allp_at0 in H. cbn [sound_b] in H. apply prefix_b_ok in H as (z' & E'). rewrite !xs_app, said_app, heard_app in E'. rewrite N in E' |- *. exists z'. exact E'.
Qed.

(** ** Shorthands *)
Definition b1 : bytes := [Byte.x00].
Definition HD := UFrame (FHeaders []).
Definition DT := UFrame (FData []).
Definition say w s u : qev := QConn (CX (XSay w s b1 u None)).
Definition put k s u : qev := QPut k (CX (XSay AtServer s b1 u None)).
Definition arr w s : qev := QConn (CX (XArrive w s 1)).
Definition rd w s u : qev := QConn (CX (XRead w s b1 u)).
Definition promise i p (fs : option (list field)) : qev := QConn (CX (XSay AtServer i b1 (UFrame (FPromise p [])) fs)).
Definition ask i : list qev := [say AtClient i HD; arr AtClient i; rd AtServer i HD].
(** The push stream [s] of push [p], sent, come and read: its type, its push
    ID, then one DATA frame of response [k]. *)
Definition push_out s p k : list qev := [say AtServer s (UType 1); say AtServer s (UType p); put k s DT].
Definition push_come s : list qev := [arr AtServer s; arr AtServer s; arr AtServer s].
Definition push_read s p : list qev := [rd AtClient s (UType 1); rd AtClient s (UType p); rd AtClient s DT].

(** All the duties of one reading, decided. *)
Definition duties_b (r : reading) (t : list qev) : bool :=
  runs t && allp sound_b [] (qunder t) && allp header_b [] (qunder t) && allp bytx_b [] t && allp own_b [] t && allp timely_b [] t &&
  allp (match r with RMake => made_b | RSend => sent_b | RUse => said_first_b | RTold => told_first_b end) [] t.
Theorem duties_safe r t : duties_b r t = true -> (exists s, QRun t s) /\ forall x y, t = x ++ y -> ~ QAstray r x.
Proof.
  unfold duties_b. rewrite !andb_true_iff. intros [[[[[[Rn S] H] B] O] G] D]. destruct (runs_ok _ Rn) as (s & R). split; [eauto|].
  apply (push_safe3 r t s R (sound_ok _ S) (header_ok _ H) (bytx_ok _ B) (own_ok _ O) (timely_ok _ G)).
  destruct r; cbn; [exact (made_ok _ D)|exact (sent_ok _ D)|exact (said_first_ok _ D)|exact (told_first_ok _ D)].
Qed.

(** ** Normal push, pushed response and the client's own *)
Definition normal : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TReq 0)); put 0 0 HD; QMake (Some (TPush 0))] ++ push_out 3 0 1 ++
  [arr AtServer 0; arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); rd AtClient 0 HD] ++ push_come 3 ++ push_read 3 0 ++ [QTake 0 1 (TReq 0); QTake 3 2 (TPush 0)].
Theorem normal_safe r : (exists s, QRun normal s) /\ forall x y, normal = x ++ y -> ~ QAstray r x.
Proof. apply duties_safe. destruct r; vm_compute; reflexivity. Qed.

(** ** Data before the promise *)
Definition data_first : list qev := ask 0 ++ [QMake (Some (TPush 0))] ++ push_out 3 0 0 ++ push_come 3 ++ push_read 3 0 ++
  [promise 0 0 (Some []); arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); QTake 3 2 (TPush 0)].
Theorem data_first_late r : Late r = true -> (exists s, QRun data_first s) /\ forall x y, data_first = x ++ y -> ~ QAstray r x.
Proof. intros L. apply duties_safe. destruct r; try discriminate L; vm_compute; reflexivity. Qed.
(** The one use, and the one response. *)
Definition df_make : list qev := ask 0.
Definition df_put : list qev := ask 0 ++ [QMake (Some (TPush 0))] ++ [say AtServer 3 (UType 1); say AtServer 3 (UType 0)].
Lemma df_octet : QOctet_at data_first 3 2 0 df_put.
Proof. exists b1, DT, None, (push_come 3 ++ push_read 3 0 ++ [promise 0 0 (Some []); arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); QTake 3 2 (TPush 0)]). split; [reflexivity|vm_compute; lia]. Qed.
Lemma df_made : QMade data_first 0 (Some (TPush 0)) df_make.
Proof. eexists. split; [reflexivity|reflexivity]. Qed.
Lemma df_take : QTake_at data_first 3 2 (TPush 0) (removelast data_first).
Proof. exists []. reflexivity. Qed.
Theorem data_first_strict r : Late r = false -> QAstray r data_first.
Proof.
  intros L. exists 3, 2, (TPush 0), 0, (removelast data_first). split; [exact df_take|]. split; [exists df_put; exact df_octet|].
  intros (t0 & t1 & M & O & St). destruct (made_one3 _ _ _ _ _ _ M df_made) as [_ ->]. destruct (octet_one3 _ _ _ _ _ _ _ O df_octet) as [_ ->].
  destruct r; try discriminate L; cbn in St; apply psaid_b_iff in St; vm_compute in St; discriminate St.
Qed.

(** ** The response comes first, the promise was sent first *)
Definition came_first : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TPush 0))] ++ push_out 3 0 0 ++ push_come 3 ++ push_read 3 0 ++
  [arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); QTake 3 2 (TPush 0)].
Theorem came_first_safe r : (exists s, QRun came_first s) /\ forall x y, came_first = x ++ y -> ~ QAstray r x.
Proof. apply duties_safe. destruct r; vm_compute; reflexivity. Qed.

(** ** One push, two parents *)
Definition two_parents : list qev := ask 0 ++ ask 4 ++ [promise 0 0 (Some []); promise 4 0 (Some []); QMake (Some (TPush 0))] ++ push_out 3 0 0 ++
  [arr AtServer 0; arr AtServer 4; rd AtClient 0 (UFrame (FPromise 0 [])); rd AtClient 4 (UFrame (FPromise 0 []))] ++ push_come 3 ++ push_read 3 0 ++ [QTake 3 2 (TPush 0)].
Theorem two_parents_safe r : (exists s, QRun two_parents s) /\ forall x y, two_parents = x ++ y -> ~ QAstray r x.
Proof. apply duties_safe. destruct r; vm_compute; reflexivity. Qed.
Theorem two_parents_are : Parent (qunder two_parents) 0 0 /\ Parent (qunder two_parents) 0 4.
Proof. split; exists (Some []), b1, []; vm_compute; tauto. Qed.

(** ** A cancelled push *)
Definition cancelled : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TReq 0)); put 0 0 HD; QMake (Some (TPush 0))] ++ push_out 3 0 1 ++
  [arr AtServer 0; arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 [])); rd AtClient 0 HD; say AtClient 2 (UType 0); say AtClient 2 (UFrame (FCancel 0))] ++
  push_come 3 ++ push_read 3 0 ++ [QConn (CX (XStop AtClient 3)); QTake 0 1 (TReq 0)].
Theorem cancelled_safe r : (exists s, QRun cancelled s) /\ forall x y, cancelled = x ++ y -> ~ QAstray r x.
Proof. apply duties_safe. destruct r; vm_compute; reflexivity. Qed.

(** ** The pushed response registered as the parent's *)
Definition misfiled : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TReq 0))] ++ push_out 3 0 0 ++
  [arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 []))] ++ push_come 3 ++ push_read 3 0 ++ [QTake 3 2 (TPush 0)].
Definition mf_put : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TReq 0))] ++ [say AtServer 3 (UType 1); say AtServer 3 (UType 0)].
Theorem misfiled_desync r : (exists s, QRun misfiled s) /\ QAstray r misfiled /\ ~ OwnTx misfiled.
Proof.
  split; [apply runs_ok; vm_compute; reflexivity|]. split.
  - exists 3, 2, (TPush 0), 0, (removelast misfiled). split; [exists []; reflexivity|]. split.
    + exists mf_put, b1, DT, None, ([arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 []))] ++ push_come 3 ++ push_read 3 0 ++ [QTake 3 2 (TPush 0)]). split; [reflexivity|vm_compute; lia].
    + intros (t0 & t1 & M & _). apply made_nth in M. vm_compute in M. discriminate M.
  - intros O. specialize (O mf_put 0 3 b1 DT None ([arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 []))] ++ push_come 3 ++ push_read 3 0 ++ [QTake 3 2 (TPush 0)]) eq_refl). vm_compute in O. discriminate O.
Qed.

(** ** Used before the promise came *)
Definition used_early : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TPush 0))] ++ push_out 3 0 0 ++ push_come 3 ++ push_read 3 0 ++
  [QTake 3 2 (TPush 0); arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 []))].
Theorem used_early_use : (exists s, QRun used_early s) /\ forall x y, used_early = x ++ y -> ~ QAstray RUse x.
Proof. apply duties_safe. vm_compute. reflexivity. Qed.
Definition ue_before : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TPush 0))] ++ push_out 3 0 0 ++ push_come 3 ++ push_read 3 0.
Theorem used_early_told : QAstray RTold used_early /\ ~ ToldFirst used_early.
Proof.
  assert (U : QTake_at used_early 3 2 (TPush 0) ue_before) by (eexists; reflexivity). split.
  - exists 3, 2, (TPush 0), 0, ue_before. split; [exact U|]. split.
    + exists (ask 0 ++ [promise 0 0 (Some []); QMake (Some (TPush 0))] ++ [say AtServer 3 (UType 1); say AtServer 3 (UType 0)]), b1, DT, None, (push_come 3 ++ push_read 3 0 ++ [QTake 3 2 (TPush 0); arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 []))]).
      split; [reflexivity|vm_compute; lia].
    + intros (t0 & t1 & _ & _ & St). cbn in St. apply told_b_iff in St. vm_compute in St. discriminate St.
  - intros F. specialize (F _ _ _ _ U). apply told_b_iff in F. vm_compute in F. discriminate F.
Qed.

(** ** A response to a request not yet begun *)
Definition early_ask : list qev := [QMake (Some (TReq 0))] ++ ask 0 ++ [put 0 0 HD; arr AtServer 0; rd AtClient 0 HD; QTake 0 0 (TReq 0)].
Theorem early_ask_desync r : (exists s, QRun early_ask s) /\ QAstray r early_ask /\ ~ TimelyReq early_ask.
Proof.
  split; [apply runs_ok; vm_compute; reflexivity|]. split.
  - exists 0, 0, (TReq 0), 0, (removelast early_ask). split; [exists []; reflexivity|]. split.
    + exists ([QMake (Some (TReq 0))] ++ ask 0), b1, HD, None, [arr AtServer 0; rd AtClient 0 HD; QTake 0 0 (TReq 0)]. split; [reflexivity|vm_compute; lia].
    + intros (t0 & t1 & M & _ & St). assert (M0 : QMade early_ask 0 (Some (TReq 0)) []) by (eexists; split; reflexivity).
      destruct (made_one3 _ _ _ _ _ _ M M0) as [_ ->]. cbn in St. apply begun_b_iff in St. discriminate St.
  - intros G. destruct (G [] 0 _ eq_refl) as (x & I & _). destruct I.
Qed.

(** ** What the candidate verdict does not see *)
(** Two push streams with push ID 0: RFC 9114 §6.2.2 forbids it. *)
Definition two_streams : list qev := ask 0 ++ [promise 0 0 (Some []); QMake (Some (TPush 0)); QMake (Some (TPush 0))] ++ push_out 3 0 0 ++ push_out 7 0 1 ++
  [arr AtServer 0; rd AtClient 0 (UFrame (FPromise 0 []))] ++ push_come 3 ++ push_read 3 0 ++ push_come 7 ++ push_read 7 0 ++ [QTake 3 2 (TPush 0); QTake 7 2 (TPush 0)].
Theorem two_streams_unseen r : ~ OnceHeader (qunder two_streams) /\ (exists s, QRun two_streams s) /\ forall x y, two_streams = x ++ y -> ~ QAstray r x.
Proof.
  split; [|apply duties_safe; destruct r; vm_compute; reflexivity].
  intros Oh. assert (E : 3 = 7) by (apply (Oh 3 7 0); split; vm_compute; reflexivity). discriminate E.
Qed.
(** Two promises of push 0 with other fields: RFC 9114 §4.6 forbids it. *)
Definition other_fields : list qev := ask 0 ++ ask 4 ++ [promise 0 0 (Some []); promise 4 0 None; QMake (Some (TPush 0))] ++ push_out 3 0 0 ++
  [arr AtServer 0; arr AtServer 4; rd AtClient 0 (UFrame (FPromise 0 [])); rd AtClient 4 (UFrame (FPromise 0 []))] ++ push_come 3 ++ push_read 3 0 ++ [QTake 3 2 (TPush 0)].
Theorem other_fields_unseen r : ~ SameFields (qunder other_fields) /\ (exists s, QRun other_fields s) /\ forall x y, other_fields = x ++ y -> ~ QAstray r x.
Proof.
  split; [|apply duties_safe; destruct r; vm_compute; reflexivity].
  intros Sf. assert (E : Some [] = @None (list field)) by (apply (Sf 0 4 0); exists b1, []; vm_compute; tauto). discriminate E.
Qed.

(** ** Without pushes *)
Definition pushless : list wev := [WOf (MConn (CX (XSay AtClient 0 b1 HD None))); WOf (MConn (CX (XArrive AtClient 0 1))); WOf (MConn (CX (XRead AtServer 0 b1 HD)));
  WOf (MMake (Some 0)); WOf (MPut 0 (CX (XSay AtServer 0 b1 HD None))); WOf (MConn (CX (XArrive AtServer 0 1))); WOf (MConn (CX (XRead AtClient 0 b1 HD))); WTake 0 0 0].
Theorem pushless_same r : emb pushless = ask 0 ++ [QMake (Some (TReq 0)); put 0 0 HD; arr AtServer 0; rd AtClient 0 HD; QTake 0 0 (TReq 0)] /\
  (~ QAstray r (emb pushless) /\ ~ Astray pushless).
Proof.
  split; [reflexivity|]. assert (D : duties_b r (emb pushless) = true) by (destruct r; vm_compute; reflexivity).
  pose proof (proj2 (duties_safe r _ D) (emb pushless) [] (eq_sym (app_nil_r _))) as N.
  split; [exact N|]. rewrite <- (old_verdict3 r). exact N.
Qed.
