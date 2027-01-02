(** * DELTA-D3-A (file HapPoolTwo): two clients, one connection

    - [two_clients]: an execution of [HapPool] with the writer, the parsers and
      the stage of [HapNormal].  Client 0 sends one request.  It is the first
      on its connection, so it gets a new connection to the server, number 0,
      which goes to the pool afterwards.  Client 1 sends its first request and
      gets connection 1, although connection 0 is free.  Its second request
      gets the oldest connection, number 0, and so does the response that
      comes there.  Everything is sent and read as in [hap_normal];
    - [alone_run]: the model with one client and one connection is there still:
      while a client and a connection have only to do with each other, what
      the two do is an execution of [HapProxy], whatever happens beside them.

    The octets that come from the server are chosen here; no model of a server
    is used, and no execution of a server that gives them is shown.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer HapReqLine HapHeaders HapReq.
From FvHttp Require HapResp HapFwd PCHapStage.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapCandFns IVHapCand HapNext HapHtx HapEmit HapBack.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy HapFacts HapNormal HapPool HapPoolLine HapPoolFacts.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation b := String.list_byte_of_string (only parsing).

(** ** The old model in the new one *)
Section ALONE.
Variables (K : Type) (Sg : istages K) (kf : K -> N) (cap : nat) (thr : nat -> nat) (tries : nat) (k c : nat).
Local Abbreviation Hstep := (hstep K Sg kf cap).
Lemma one_after m y L : Mine (m_up m c) k -> Hstep (as_one K m k c) y -> as_one K (after K m k c y L) k c = y.
Proof.
  intros A S. pose proof (for_up _ _ _ _ _ _ _ _ S) as F. unfold as_one. rewrite up_here. cbn [after m_cl]. rewrite put_at. unfold pair_of. rewrite F. destruct y as [cl [] []]. cbn. f_equal. unfold mine. cbn. destruct p_bcur as [a|]; cbn; [now rewrite Nat.eqb_refl|reflexivity].
Qed.
(** The executions in which [k] has no other connection, and [c] no other client. *)
Inductive alone : mst K -> Prop :=
| AlInit m : minit K Sg m -> alone m
| AlBoth m y L : alone m -> Mine (m_up m c) k -> Hstep (as_one K m k c) y -> turn K thr m k c y L -> Held K (after K m k c y L) k -> alone (after K m k c y L)
| AlElse m j d y L : alone m -> j <> k -> d <> c -> Mine (m_up m d) j -> Hstep (as_one K m j d) y -> turn K thr m j d y L -> Held K (after K m j d y L) j -> alone (after K m j d y L)
| AlMove m t l d f r : alone m -> l_line (m_pool m) t = l ++ (d, f) :: r ->
    alone (M (m_cl m) (m_up m) (Pool (put t (l ++ r ++ [(d, f)]) (l_line (m_pool m))) (l_sess (m_pool m)) (l_priv (m_pool m)) (l_gone (m_pool m))) (m_src m) (m_try m)).
Theorem alone_run m : alone m -> mrun K Sg kf cap thr tries m /\ hrun K Sg kf cap (as_one K m k c).
Proof.
  induction 1 as [m (B & ->)|m y L _ (R & H) A S T Hl|m j d y L _ (R & H) N D A S T Hl|m t l d f r _ (R & H) E].
  - split; [apply MR0; eexists; reflexivity|]. apply HR0. exists (B k). reflexivity.
  - split; [eapply MRS; [exact R|apply MRun; assumption]|]. rewrite one_after by assumption. exact (HRS _ _ _ _ _ _ H S).
  - split; [eapply MRS; [exact R|apply MRun; assumption]|]. unfold as_one. rewrite up_there by auto. cbn [after m_cl]. rewrite put_off by auto. exact H.
  - split; [eapply MRS; [exact R|apply MMove with (1 := E)]|exact H].
Qed.
End ALONE.

(** ** The state, as far as it is looked at *)
Local Abbreviation Cs := (cside unit).
Record view := View { vc0 : Cs; vc1 : Cs; vu0 : uside; vu1 : uside; vl : list (nat * bool) }.
Definition thr0 (_ : nat) : nat := 0.
Local Abbreviation Run := (mrun unit stg kfw 1024 thr0 3).
Local Abbreviation Hstep := (hstep unit stg kfw 1024).
Local Abbreviation Mstep := (mstep unit stg kfw 1024 thr0 3).
Definition getc (d : view) (k : bool) : Cs := if k then vc1 d else vc0 d.
Definition getu (d : view) (c : nat) : uside := match c with 0 => vu0 d | 1 => vu1 d | _ => us0 end.
Definition no (k : bool) : nat := if k then 1 else 0.
Definition seen (d : view) (k c : bool) : st unit := pair_of unit (getc d k) (getu d (no c)) (no k).
Definition next (d : view) (k c : bool) (y : st unit) (l : list (nat * bool)) : view :=
  let x := cl_of unit y in let u := up_of unit (getu d (no c)) (no k) y in
  View (if k then vc0 d else x) (if k then x else vc1 d) (if c then vu0 d else u) (if c then u else vu1 d) l.
Record Sees (m : mst unit) (d : view) : Prop := mkSees {
  se_run : Run m; se_cl : forall k, m_cl m (no k) = getc d k; se_up : forall c, m_up m c = getu d c; se_line : l_line (m_pool m) 0 = vl d;
  se_sess : forall k, l_sess (m_pool m) k = []; se_priv : forall c, l_priv (m_pool m) c = None; se_gone : forall c, l_gone (m_pool m) c = None }.
Definition held (d : view) (k : bool) : Prop := forall c a, u_own (getu d (no c)) = Some (no k, a) -> cs_heap (getc d k) a <> None.
Lemma no_eq a c : (no a =? no c) = Bool.eqb a c. Proof. destruct a, c; reflexivity. Qed.
Lemma see_step m d k c y L l : Sees m d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> turn unit thr0 m (no k) (no c) y L ->
  l_line L 0 = l -> (forall j, l_sess L j = []) -> (forall e, l_priv L e = None) -> (forall e, l_gone L e = None) -> held (next d k c y l) k -> exists m', Mstep m m' /\ Sees m' (next d k c y l).
Proof.
  intros [A B C D E F _] M S T H1 H2 H3 H4 Hl. set (m' := after unit m (no k) (no c) y L).
  assert (Cl : forall j, m_cl m' (no j) = getc (next d k c y l) j) by (intros j; cbn; unfold put; rewrite no_eq; destruct j, k; cbn; first [reflexivity|exact (B true)|exact (B false)]).
  assert (Up : forall e, m_up m' e = getu (next d k c y l) e) by (intros e; cbn; unfold put; rewrite C; destruct c; destruct e as [|[|e]]; cbn; first [reflexivity|apply C]).
  assert (St : Mstep m m').
  { apply MRun.
  - rewrite C. exact M.
  - unfold as_one. rewrite B, C. exact S.
  - exact T.
  - fold m'. intros e a O. rewrite Up in O. rewrite Cl. destruct e as [|[|e]]; [exact (Hl false a O)|exact (Hl true a O)|discriminate O]. }
  exists m'. split; [exact St|]. split; auto. exact (MRS _ _ _ _ _ _ _ _ A St).
Qed.
Lemma see_keep m d k c y : Sees m d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> Plain unit (getu d (no c)) (no k) y /\ (used (getu d (no c)) = false -> Still unit (getu d (no c)) y) ->
  held (next d k c y (vl d)) k -> exists m', Mstep m m' /\ Sees m' (next d k c y (vl d)).
Proof. intros V M S (P & Q) Hl. apply (see_step m d k c y (m_pool m)); try assumption; try apply V. apply TnKeep; rewrite (se_up _ _ V); assumption. Qed.
Lemma see_read m d k c y : Sees m d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> forall a s r why, mine (getu d (no c)) (no k) = Some a -> u_res (getu d (no c)) = false -> p_res (h_p y) = true ->
  p_heap (h_p y) a = Some s -> so_resp s = Some (r, why) -> must_bind r = false -> held (next d k c y (vl d)) k -> exists m', Mstep m m' /\ Sees m' (next d k c y (vl d)).
Proof. intros V M S a s r why X1 X2 X3 X4 X5 X6 Hl. apply (see_step m d k c y (m_pool m)); try assumption; try apply V. apply (TnRead _ _ _ _ _ _ a s r why); rewrite ?(se_up _ _ V); auto. now apply MkNot. Qed.
Lemma see_back m d k c y : Sees m d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> forall n, free (u_back (getu d (no c))) = false -> free (p_back (h_p y)) = true -> length (u_for (getu d (no c))) = n ->
  held (next d k c y (vl d ++ [(no c, 2 <=? n)])) k -> exists m', Mstep m m' /\ Sees m' (next d k c y (vl d ++ [(no c, 2 <=? n)])).
Proof.
  intros V M S n X1 X2 <- Hl. eapply (see_step m d k c y (join 0 (no c) _ (m_pool m))); try eassumption; try apply V.
  - apply TnBack; rewrite ?(se_up _ _ V); auto. apply GvLine. apply V.
  - cbn. unfold put. cbn. now rewrite (se_line _ _ V).
Qed.
(** A connection is taken: a new one, or the first in the line, which is
    unsafe. *)
Lemma see_take m d k c y : Sees m d -> Mine (getu d (no c)) (no k) -> Hstep (seen d k c) y -> forall a s, mine (getu d (no c)) (no k) = None -> p_bcur (h_p y) = Some a -> cs_heap (getc d k) a = Some s ->
  used (getu d (no c)) = false \/ (so_no s <> 0 /\ exists l, vl d = (no c, false) :: l) -> held (next d k c y (lacks (no c) (vl d))) k -> exists m', Mstep m m' /\ Sees m' (next d k c y (lacks (no c) (vl d))).
Proof.
  intros V M S a s X1 X2 X3 X4 Hl. apply (see_step m d k c y (leave (no c) (m_pool m))); try assumption.
  - apply (TnTake _ _ _ _ _ _ a s); rewrite ?(se_up _ _ V), ?(se_cl _ _ V); auto. destruct X4 as [X4|(X4 & l & E)]; [exact (TkNew _ _ _ _ _ _ X4)|].
    apply (TkOwn _ _ _ _ _ _ [] false l); [exact X4|apply V|unfold thr0; now rewrite (se_line _ _ V)|intros e []|discriminate].
  - cbn. now rewrite (se_line _ _ V).
  - intros j. cbn. now rewrite (se_sess _ _ V).
  - apply V.
  - apply V.
Qed.

(** ** The execution *)
Definition view0 : view := Eval vm_compute in View (cl_of unit (start unit stg wreq)) (cl_of unit (start unit stg wreq)) us0 us0 [].
Lemma start_seen : Sees (mstart_of unit stg (fun _ => wreq)) view0.
Proof.
  split; try reflexivity.
  - apply MR0. eexists. reflexivity.
  - intros []; vm_compute; reflexivity.
  - intros [|[|c]]; reflexivity.
Qed.
Lemma see_start : exists m, Sees m view0. Proof. exact (ex_intro _ _ start_seen). Qed.
Local Ltac sees V := let m := fresh "m" in destruct V as (m & V).
Local Ltac tidy V := match type of V with Sees ?m ?d => let d1 := eval vm_compute in d in let E := fresh in assert (E : d = d1) by (vm_compute; reflexivity); rewrite E in V; clear E end.
Local Ltac own := intros ? ? ?X; vm_compute in X; first [discriminate X|injection X as <- _; reflexivity].
Local Ltac holds := intros [] ? ?X; vm_compute in X; first [discriminate X|injection X as <-; vm_compute; discriminate].
Local Ltac plain := split; [split; vm_compute; intros; first [reflexivity|discriminate|assumption]|intros ?X; vm_compute in X; first [discriminate X|repeat split; vm_compute; reflexivity]].
(** One step [t] of [hstep] for client [k] on [c], and by [lem] what it does to the pool. *)
Local Ltac step V k c t lem :=
  match type of V with Sees _ ?d => let p := eval vm_compute in (seen d k c) in let S := fresh "S" in let V2 := fresh "V" in
    eassert (S : Hstep p _) by t; pose proof (lem _ d k c _ V ltac:(own) S) as V2; clear S V; rename V2 into V end.
Local Ltac done V := let m := fresh "m" in specialize (V ltac:(holds)); destruct V as (m & _ & V); tidy V.
Local Ltac keep V k c t := step V k c t see_keep; specialize (V ltac:(plain)); done V.
Local Ltac put V k c t := keep V k c ltac:(eapply HBack; [eapply BPut; [reflexivity|reflexivity|discriminate|cbn [s_p s_h s_c hx_eom]; t]|intros []|exact Logic.I]).
Local Ltac take V k c a := step V k c ltac:(eapply HTake with (ph := phi0); [reflexivity|reflexivity|eapply BAttach; reflexivity]) see_take;
  specialize (V a _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
(** Client [k] has its [n]-th request in the buffer; the stream is made at [a]. *)
Local Ltac ask V k c a :=
  keep V k c ltac:(eapply HFeed; [apply XEnter; reflexivity|left; reflexivity]);
  keep V k c ltac:(eapply HFeed; [eapply (XHead unit stg (no_undo unit) 1024 _ 0 0 (length wreq) MDone 16%N 0%N (HLine (b "GET") (b "/") (b "HTTP/1.1")) [whost]); [reflexivity|discriminate|split; [split; [vm_compute; reflexivity|vm_compute; repeat split; reflexivity]|reflexivity]]|left; reflexivity]);
  keep V k c ltac:(eapply (HStream _ _ _ _ _ _ _ a true); [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|right; reflexivity]);
  keep V k c ltac:(eapply HFeed; [eapply XDone; reflexivity|right; reflexivity]);
  keep V k c ltac:(eapply HFeed; [eapply XLeave; discriminate|right; reflexivity]).
(** The stream has the connection: the request goes out, the response comes,
    goes to the client, and the connection goes to the pool. *)
Local Ltac serve V k c a :=
  put V k c ltac:(eapply SReq; [reflexivity|vm_compute; reflexivity]); put V k c ltac:(eapply SHdr; [reflexivity|vm_compute; reflexivity]);
  put V k c ltac:(eapply SMode; reflexivity); put V k c ltac:(eapply SConn; reflexivity); put V k c ltac:(eapply SEnd; reflexivity);
  keep V k c ltac:(eapply HBack; [eapply (BSent _ _ []); [rewrite app_nil_r; reflexivity|discriminate|reflexivity|discriminate]|intros []|exact Logic.I]);
  keep V k c ltac:(eapply (HRecv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ wback));
  step V k c ltac:(eapply HFinal with (t := wback) (rest := []) (q11 := true) (r := wresp); [reflexivity|reflexivity|discriminate|rewrite app_nil_r; reflexivity|discriminate|split; [vm_compute; reflexivity|split; [do 3 eexists; vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]]|vm_compute; reflexivity]) see_read;
  specialize (V a _ _ _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)); done V;
  keep V k c ltac:(eapply HPut; [reflexivity|reflexivity|reflexivity|exact wresp_ok]);
  step V k c ltac:(eapply HBack with (v := EDetach (Rsp true true)); [eapply BDetach; reflexivity|intros []|split; intros _; vm_compute; reflexivity]) see_back;
  specialize (V _ ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)); done V;
  keep V k c ltac:(eapply HDone).

(** The next request of client [k] comes, [x]. *)
Local Ltac again V k c x :=
  match type of V with Sees _ ?d => let w0 := eval vm_compute in (snd (c_at (cs_cl (getc d k)))) in let w := fresh "w" in let N := fresh "N" in
    pose (w := w0); assert (N : Next 1024 (c_of w) x false (h1s_new junk (H1c x HapNext.CIdle false false None)));
    [ eapply NextNew; [reflexivity| | | | | |]; [|reflexivity|reflexivity|reflexivity|discriminate|intros (z & E); discriminate E];
      match goal with |- Idle _ ?q _ _ _ => change q with (H1c [] HapNext.CIdle false false None) end;
      exact (IdleRecv 1024 _ [] _ x (Idle0 1024 (H1c [] HapNext.CIdle false false None)) eq_refl eq_refl ltac:(discriminate) ltac:(apply Nat.leb_le; vm_compute; reflexivity))
    | keep V k c ltac:(eapply (HReuse _ _ _ _ _ _ _ _ _ _ _ (c_of w) x false _ (set_buf unit (dst0 unit stg) x)); [reflexivity|reflexivity|discriminate| |exact N| |apply Nat.leb_le; vm_compute; reflexivity];
        [constructor; [reflexivity|reflexivity|reflexivity|]; eexists; split; [reflexivity|]; split; [repeat split|split; reflexivity]
        |constructor; [reflexivity|reflexivity|reflexivity|]; eexists; split; [reflexivity|]; split; [repeat split|split; reflexivity]]); clear N; clear w ] end.

(** What is there at the end.  Everybody got what was made from the own
    request; connection 0 had requests of both clients. *)
Definition Shown (m : mst unit) : Prop := Run m /\
  from_client unit m 0 = wreq /\ to_client unit m 0 = wdown /\ from_client unit m 1 = wreq ++ wreq /\ to_client unit m 1 = wdown ++ wdown /\
  to_server unit m 0 = wup ++ wup /\ from_server unit m 0 = wback ++ wback /\ to_server unit m 1 = wup /\ from_server unit m 1 = wback /\
  u_for (m_up m 0) = [(0, 0); (1, 1)] /\ u_for (m_up m 1) = [(1, 0)] /\ l_line (m_pool m) 0 = [(1, false); (0, true)] /\
  let says k := m_says unit k m in
  says 0 (MadeFrom (uqc 0 0) (cq 0)) /\ says 0 (MadeFrom (cs 0) (usc 0 0)) /\ says 0 (Answers (cs 0) (cq 0)) /\
  says 1 (MadeFrom (uqc 1 0) (cq 0)) /\ says 1 (MadeFrom (cs 0) (usc 1 0)) /\ says 1 (Answers (cs 0) (cq 0)) /\
  says 1 (MadeFrom (uqc 0 1) (cq 1)) /\ says 1 (MadeFrom (cs 1) (usc 0 1)) /\ says 1 (Answers (cs 1) (cq 1)).
(** Read off the last state. *)
Lemma shown m d : Sees m d -> c_had (cs_cl (vc0 d)) = wreq -> cs_out (vc0 d) = wdown -> c_had (cs_cl (vc1 d)) = wreq ++ wreq -> cs_out (vc1 d) = wdown ++ wdown ->
  b_sent (u_back (vu0 d)) = wup ++ wup -> u_in (vu0 d) = wback ++ wback -> b_sent (u_back (vu1 d)) = wup -> u_in (vu1 d) = wback ->
  u_for (vu0 d) = [(0, 0); (1, 1)] -> u_for (vu1 d) = [(1, 0)] -> vl d = [(1, false); (0, true)] ->
  (exists p, cs_wr (vc0 d) = [WrEv 0 true p (Some 0)]) -> (exists p p', cs_wr (vc1 d) = [WrEv 0 true p (Some 0); WrEv 1 true p' (Some 1)]) -> Shown m.
Proof.
  intros [R Cl Up Li _ _] H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 (p0 & W0) (p1 & p2 & W1). pose proof (Cl false) as C0. pose proof (Cl true) as C1. pose proof (Up 0) as U0. pose proof (Up 1) as U1. cbn [no getc getu] in C0, C1, U0, U1.
  rewrite <- C0 in *. rewrite <- C1 in *. rewrite <- U0 in *. rewrite <- U1 in *. rewrite <- Li in *. unfold Shown, from_client, to_client, to_server, from_server. do 12 (split; [assumption|]). cbv zeta.
  assert (Src : forall k w j, In w (cs_wr (m_cl m k)) -> wv_src w = Some j -> exists i, nth_error (u_for (m_up m (m_src m k (wv_no w)))) i = Some (k, wv_no w)).
  { intros k w j I E. destruct (pool_paired _ _ _ _ _ _ _ _ _ _ R I E) as (e & _ & _ & X). eauto. }
  assert (At_ : forall c i x, nth_error (u_for (m_up m c)) i = Some x -> (c = 0 /\ (x = (0, 0) \/ x = (1, 1))) \/ (c = 1 /\ x = (1, 0))).
  { intros [|[|c]] i x; [rewrite H9|rewrite H10|rewrite Up; destruct i; discriminate]; [destruct i as [|[|i]]|destruct i as [|i]]; cbn; try (destruct i; discriminate); intros [= <-]; auto. }
  assert (S0 : m_src m 0 0 = 0) by (destruct (Src 0 (WrEv 0 true p0 (Some 0)) 0) as (i & X); [rewrite W0; left; reflexivity|reflexivity|]; cbn in X; destruct (At_ _ _ _ X) as [(Q & _)|(_ & Q)]; [exact Q|discriminate Q]).
  assert (S1 : m_src m 1 0 = 1) by (destruct (Src 1 (WrEv 0 true p1 (Some 0)) 0) as (i & X); [rewrite W1; left; reflexivity|reflexivity|]; cbn in X; destruct (At_ _ _ _ X) as [(_ & [Q|Q])|(Q & _)]; [discriminate Q|discriminate Q|exact Q]).
  assert (S2 : m_src m 1 1 = 0) by (destruct (Src 1 (WrEv 1 true p2 (Some 1)) 1) as (i & X); [rewrite W1; right; left; reflexivity|reflexivity|]; cbn in X; destruct (At_ _ _ _ X) as [(Q & _)|(_ & Q)]; [exact Q|discriminate Q]).
  assert (X0 : nth_error (cs_wr (m_cl m 0)) 0 = Some (WrEv 0 true p0 (Some 0))) by now rewrite W0.
  assert (X1 : nth_error (cs_wr (m_cl m 1)) 0 = Some (WrEv 0 true p1 (Some 0))) by now rewrite W1.
  assert (X2 : nth_error (cs_wr (m_cl m 1)) 1 = Some (WrEv 1 true p2 (Some 1))) by now rewrite W1.
  repeat apply conj.
  - apply MsFor. now rewrite H9.
  - pose proof (MsWrFrom _ _ _ _ _ _ X0 eq_refl) as Z. cbn [wv_no] in Z. rewrite S0 in Z. exact Z.
  - exact (MsWrFor _ _ _ _ _ X0).
  - apply MsFor. now rewrite H10.
  - pose proof (MsWrFrom _ _ _ _ _ _ X1 eq_refl) as Z. cbn [wv_no] in Z. rewrite S1 in Z. exact Z.
  - exact (MsWrFor _ _ _ _ _ X1).
  - apply MsFor. now rewrite H9.
  - pose proof (MsWrFrom _ _ _ _ _ _ X2 eq_refl) as Z. cbn [wv_no] in Z. rewrite S2 in Z. exact Z.
  - exact (MsWrFor _ _ _ _ _ X2).
Qed.
Theorem two_clients : exists m, Shown m.
Proof.
  destruct see_start as (m & V). unfold view0 in V.
  (* client 0, on a new connection *)
  ask V false false 0. take V false false 0. specialize (V (or_introl eq_refl)). done V. serve V false false 0.
  (* client 1, the first time *)
  ask V true true 0. take V true true 0. specialize (V (or_introl eq_refl)). done V. serve V true true 0.
  (* and the second time *)
  again V true false wreq. ask V true false 1. take V true false 1. specialize (V ltac:(right; split; [vm_compute; discriminate|eexists; vm_compute; reflexivity])). done V. serve V true false 1.
  match type of V with Sees ?m0 _ => exists m0 end. apply (shown _ _ V); try (vm_compute; reflexivity); repeat eexists.
Qed.
