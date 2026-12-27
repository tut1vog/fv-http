(** The three HTTP/1.1 programs as one closed system: the user, the proxy,
    and an origin server at the end of each of the proxy's connections.

    [moves]: one program carries out one order of its controller. Nothing
    else happens. What a program reads is what the one at the other end has
    written and it has not read yet, any part of it; it sees an orderly end
    only when the other end is through and all has been read; and a
    connection may be lost at any time. In which order the programs move is
    left open, and nothing says that one of them must.

    [closed_joint]: every such execution is one execution of HF's machines,
    the user's own connection with the downstream side of the proxy and the
    upstream sides with a run of HF's server each
    ([RefRelayJoint.Joint]). So the conditions that stand open when one
    program is looked at alone, that the peer is a run of HF's machine and
    that the octets are the peer's, are discharged by the programs
    themselves. [closed_runs]: and each program does in it only what it
    does alone. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response H1Ser HFContext HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFExpectConn HFLimits HFInterleave HFPipe HFSeq HFProxy.
From FvHttp Require Import RefServer RefLife RefTrace RefClient RefOutbound RefTransport RefDesk RefWalk RefOriginRun RefProxy RefRelay RefRelayJoint RefSeat.
From FvHttp Require RefUser Limits HFMulti RefRelayConform RefEntries HFTrailerRelay HFTranslateTrailers HFFieldPolicyRoute HFGiven.
Import ListNotations.

Local Abbreviation user := RefUser.user.
Local Abbreviation conn := RefUser.u_conn.
Local Abbreviation user_next := RefUser.user_next.
Local Abbreviation user_did := RefUser.user_did.

(** ** The system *)
(** [y_gone]: the user's program has ended, and its connection is closed. *)
Record system := Sys { y_user : user; y_gone : bool; y_trace : list event; y_relay : relay; y_desks : list (list desk_event * desk) }.
Definition system_open u := Sys u false [] relay_open [].
(** A connection that could not be opened has a place too; nothing comes
    there and nothing comes from there. *)
Definition joins ev (ds : list (list desk_event * desk)) := match ev with Opened | NotOpened => ds ++ [([],desk_open)] | _ => ds end.
(** The connection upstream that the proxy uses is the last one. *)
Definition nearest W (ds : list (list desk_event * desk)) v t k :=
  exists ups i ds0, d_ups W = ups ++ [(i,v)] /\ ds = ds0 ++ [(t,k)].
Definition arrives u gone W ds ev := match ev with
  | Came y => Begins (d_came W ++ y) (c_out (conn u))
  | Ended EFin => gone = true /\ d_came W = c_out (conn u)
  | UpCame y => exists v t k, nearest W ds v t k /\ Begins (u_came v ++ y) (out_of t)
  | UpEnded EFin => exists v t k, nearest W ds v t k /\ desk_next k = DStop /\ u_came v = out_of t
  | _ => True end.

Inductive moves : system -> system -> Prop :=
(** the user: a write, a read, the end of the connection, the clock, a
    response shown, and the end of the program; *)
| MV_user_writes u u' w n t r ds : user_next u = (RefUser.Write w,u') -> n <= length w -> moves (Sys u false t r ds) (Sys (user_did u' (RefUser.Wrote n)) false t r ds)
| MV_user_reads u u' b y t r ds : user_next u = (RefUser.Listen b,u') -> Begins (c_all (conn u) ++ y) (d_sent (ledger t)) ->
    moves (Sys u false t r ds) (Sys (user_did u' (RefUser.Came y)) false t r ds)
| MV_user_ends u u' b e t r ds : user_next u = (RefUser.Listen b,u') -> e <> EOpen -> (e = EFin -> fst (relay_next r) = Quit /\ c_all (conn u) = d_sent (ledger t)) ->
    moves (Sys u false t r ds) (Sys (user_did u' (RefUser.Gone e)) false t r ds)
| MV_user_tires u u' t r ds : user_next u = (RefUser.Listen true,u') -> moves (Sys u false t r ds) (Sys (user_did u' RefUser.TimedOut) false t r ds)
| MV_user_shows u u' i p b t r ds : user_next u = (RefUser.Report i p b,u') -> moves (Sys u false t r ds) (Sys u' false t r ds)
| MV_user_leaves u u' c t r ds : user_next u = (c,u') -> c = RefUser.Broken \/ (exists b, c = RefUser.Finished b) ->
    moves (Sys u false t r ds) (Sys u' true t r ds)
(** the proxy: a step of its own, or an order carried out; *)
| MV_relay u g t r ds : fst (relay_next r) = Proceed \/ fst (relay_next r) = Release -> moves (Sys u g t r ds) (Sys u g t (snd (relay_next r)) ds)
| MV_relay_does u g t r ds o ev : tells (fst (relay_next r)) o ev -> arrives u g (ledger t) ds ev -> moves (Sys u g t r ds) (Sys u g (t ++ [ev]) (relay_did r o) (joins ev ds))
(** one of the servers: a decision, at any reading of the clock, a write, a
    read, the end of the connection. *)
| MV_desk_decides u g t r l h k m d : desk_next k = DProceed -> moves (Sys u g t r (l ++ (h,k) :: m)) (Sys u g t r (l ++ (h,desk_decide d k) :: m))
| MV_desk_writes u g t r l h k m w n : desk_next k = DWrite w -> n <= length w -> moves (Sys u g t r (l ++ (h,k) :: m)) (Sys u g t r (l ++ (h ++ [EvOut (firstn n w)],desk_did k (DWrote n)) :: m))
| MV_desk_reads u g t r l h k m y i v : desk_next k = DRead -> nth_error (d_ups (ledger t)) (length l) = Some (i,v) -> Begins (in_of h ++ y) (u_sent v) ->
    moves (Sys u g t r (l ++ (h,k) :: m)) (Sys u g t r (l ++ (h ++ [EvIn y],desk_did k (DCame y)) :: m))
| MV_desk_ends u g t r l h k m e i v : desk_next k = DRead -> nth_error (d_ups (ledger t)) (length l) = Some (i,v) -> e <> EOpen ->
    (e = EFin -> released r (ledger t) (length l) /\ in_of h = u_sent v) ->
    moves (Sys u g t r (l ++ (h,k) :: m)) (Sys u g t r (l ++ (h ++ [EvEnd e],desk_did k (DGone e)) :: m)).
Inductive Closed u0 : system -> Prop :=
| CL_open : Closed u0 (system_open u0)
| CL_move y y' : Closed u0 y -> moves y y' -> Closed u0 y'.

(** The user's connection as the others see it: closed with the program. *)
Definition side y := if y_gone y then paced_client (conn (y_user y)) Abort else conn (y_user y).

(** ** Each program alone *)
Theorem closed_runs u0 y : Closed u0 y -> RefUser.URun u0 (y_user y) /\ RelayExec (y_trace y) (y_relay y) /\ Forall (fun p => attends (fst p) (snd p)) (y_desks y).
Proof.
  induction 1 as [|y y' _ (IU & IR & ID) M]; [split; [constructor|split; constructor]|].
  assert (N : forall u, RefUser.URun u0 u -> forall c u', user_next u = (c,u') -> RefUser.URun u0 u').
  { intros u U c u' E. eapply RefUser.UR_step; [exact U|]. replace u' with (snd (user_next u)) by now rewrite E. constructor. }
  assert (D : forall u o, RefUser.URun u0 u -> RefUser.URun u0 (user_did u o)) by (intros u o U; eapply RefUser.UR_step; [exact U|constructor]).
  destruct M; cbn [y_user y_trace y_relay y_desks] in *; try (split; [eauto|split; [exact IR|exact ID]]; fail).
  - split; [exact IU|]. split; [now constructor|exact ID].
  - split; [exact IU|]. split; [eapply RX_did; eassumption|]. destruct ev; cbn [joins]; try exact ID; apply Forall_app; split; try exact ID; repeat constructor.
  - split; [exact IU|]. split; [exact IR|]. apply Forall_app in ID as [D1 D2]. inversion D2; subst. apply Forall_app. split; [exact D1|]. constructor; [|assumption]. cbn [fst snd] in *. now constructor.
  - split; [exact IU|]. split; [exact IR|]. apply Forall_app in ID as [D1 D2]. inversion D2; subst. apply Forall_app. split; [exact D1|]. constructor; [|assumption]. cbn [fst snd] in *. now constructor.
  - split; [exact IU|]. split; [exact IR|]. apply Forall_app in ID as [D1 D2]. inversion D2; subst. apply Forall_app. split; [exact D1|]. constructor; [|assumption]. cbn [fst snd] in *. now constructor.
  - split; [exact IU|]. split; [exact IR|]. apply Forall_app in ID as [D1 D2]. inversion D2; subst. apply Forall_app. split; [exact D1|]. constructor; [|assumption]. cbn [fst snd] in *. now constructor.
Qed.

(** ** The user's connection *)
Lemma quiet_event k ev : (forall y, ev <> Input y) -> (forall e, ev <> RefClient.Ended e) -> c_all (paced_client k ev) = c_all k /\ c_end (paced_client k ev) = c_end k.
Proof.
  intros A B. assert (P : forall k, c_all (poll k) = c_all k /\ c_end (poll k) = c_end k).
  { intros k0. unfold poll. destruct (c_wait k0); [auto|]. destruct (client_says _ _ _ _); auto. }
  destruct ev; try (exfalso; eapply A; reflexivity); try (exfalso; eapply B; reflexivity); cbn [paced_client]; [destruct (may_start k); [|auto]|..];
    unfold client; destruct (c_mode k); auto; destruct (ready k); auto; destruct (check_q u); auto.
Qed.
Definition kept k k' := c_all k' = c_all k /\ c_end k' = c_end k.
Lemma kept_trans a b c : kept a b -> kept b c -> kept a c.
Proof. intros [A B] [C D]. split; congruence. Qed.
Lemma kept_poll k : kept k (fst (guarded_poll k)).
Proof.
  unfold guarded_poll. pose proof (quiet_event k Poll ltac:(discriminate) ltac:(discriminate)) as A.
  destruct (nth_error _ _) as [[i r]|]; [|exact A]. destruct (unsafe_reuse r); [|exact A]. eapply kept_trans; [exact A|]. apply quiet_event; discriminate.
Qed.
Lemma kept_receive u : kept (conn u) (conn (snd (RefUser.user_receive u))).
Proof.
  assert (Ab : forall k, kept k (paced_client k Abort)) by (intros; apply quiet_event; discriminate).
  unfold RefUser.user_receive. destruct (RefUser.u_fault u); [apply Ab|].
  destruct (c_wait (conn u)) as [|w ws]; [destruct (c_mode (conn u)); try apply Ab; now split|].
  pose proof (kept_poll (conn u)) as P. destruct (guarded_poll (conn u)) as [t [[i r]|]]; [exact P|].
  destruct (c_mode t); try exact P; (eapply kept_trans; [exact P|apply Ab]).
Qed.
Lemma kept_next u : kept (conn u) (conn (snd (user_next u))).
Proof.
  unfold RefUser.user_next. destruct (RefUser.writable u); [|now split]. destruct (RefUser.u_todo u) as [|x xs]; [apply kept_receive|]. destruct (_ || _); [|apply kept_receive].
  cbv zeta. assert (A : kept (conn u) (paced_client (conn u) (RefClient.Start x))) by (apply quiet_event; discriminate).
  assert (Ab : kept (conn u) (paced_client (conn u) Abort)) by (apply quiet_event; discriminate).
  destruct (RefUser.writable _); [exact Ab|]. destruct (RefUser.u_fault u); [exact Ab|exact A].
Qed.
Lemma abort_closes k : c_mode (paced_client k Abort) = MClosed /\ c_out (paced_client k Abort) = c_out k.
Proof. cbn [paced_client]. unfold client. destruct (c_mode k) eqn:E; auto. Qed.

(** ** Several steps of one machine *)
Section Several.
Variables (cd : ccfg) (sd : scfg) (dd : dec_t).
Local Abbreviation J := (Joint cd sd dd BySent).
Lemma joint_clients t r kd kd' svs : J t r kd svs -> KRun cd kd kd' -> Begins (c_all kd') (d_sent (ledger t)) ->
  FinFrom (c_end kd) (c_end kd') (fst (relay_next r) = Quit) (c_all kd') (d_sent (ledger t)) -> J t r kd' svs.
Proof.
  intros H. induction 1 as [|k1 k2 R IH S]; intros B F; [exact H|].
  assert (F1 : FinFrom (c_end kd) (c_end k1) (fst (relay_next r) = Quit) (c_all k1) (d_sent (ledger t))).
  { intros E0 E1. destruct (kended _ k1 k2 (KR_step _ _ _ _ (KR_here _ _) S) ltac:(rewrite E1; discriminate)) as [A2 E2]. rewrite <- A2. apply F; [exact E0|congruence]. }
  eapply JT_client; [exact (IH (begins_trans _ _ _ (proj2 (kstep_out _ _ _ S)) B) F1)|exact S|exact B|].
  intros E1 E2. apply F; [|exact E2]. destruct (c_end kd) eqn:Es; [reflexivity|..]; exfalso; destruct (kended _ kd k1 R ltac:(rewrite Es; discriminate)) as [_ Q]; congruence.
Qed.
Lemma walk_split s' past' new s past : Walk sd dd (s' :: past') -> s' :: past' = new ++ s :: past -> SRun sd s s'.
Proof.
  revert s' past'. induction new as [|a new IH]; intros s' past' W E; injection E as -> ->; [constructor|].
  assert (Y : exists s2 p2, new ++ s :: past = s2 :: p2) by (destruct new; cbn; eauto). destruct Y as (s2 & p2 & Y). rewrite Y in *.
  inversion W; subst. eapply SR_step; [eapply IH; [eassumption|reflexivity]|assumption].
Qed.
Lemma joint_servers t r kd l m i v s past new s' past' : J t r kd (l ++ (s,past) :: m) -> nth_error (d_ups (ledger t)) (length l) = Some (i,v) ->
  Walk sd dd (s' :: past') -> s' :: past' = new ++ s :: past -> Begins (s_all s') (u_sent v) ->
  FinFrom (s_end s) (s_end s') (released r (ledger t) (length l)) (s_all s') (u_sent v) -> J t r kd (l ++ (s',past') :: m).
Proof.
  intros H N. revert s' past'. induction new as [|a new IH]; intros s' past' W E B F; injection E as -> ->; [exact H|].
  assert (Y : exists s2 p2, new ++ s :: past = s2 :: p2) by (destruct new; cbn; eauto). destruct Y as (s2 & p2 & Y). rewrite Y in *.
  inversion W as [|? ? ? W0 St Ca Ex]; subst. pose proof (walk_split _ _ _ _ _ W0 (eq_sym Y)) as R.
  assert (F1 : FinFrom (s_end s) (s_end s2) (released r (ledger t) (length l)) (s_all s2) (u_sent v)).
  { intros E0 E1. destruct (ended_input sd s2 a (SR_step _ _ _ _ (SR_here _ _) St) ltac:(rewrite E1; discriminate)) as [A2 E2]. rewrite <- A2. apply F; [exact E0|congruence]. }
  eapply JT_server; [exact (IH s2 p2 W0 eq_refl (begins_trans _ _ _ (proj2 (sstep_out _ _ _ St)) B) F1)|exact N|exact St|exact Ex|exact (ca_early _ _ _ _ Ca)|exact B|].
  intros E1 E2. apply F; [|exact E2]. destruct (s_end s) eqn:Es; [reflexivity|..]; exfalso; destruct (ended_input sd s s2 R ltac:(rewrite Es; discriminate)) as [_ Q]; congruence.
Qed.
End Several.

(** ** What goes upstream *)
Definition pending r := match r_phase r with Calling _ w _ _ => calm w | _ => True end.
Definition carries r W c full := forall i v, nth_error (d_ups W) c = Some (i,v) ->
  Begins (u_sent v) full /\ match r_phase r with Asking _ w _ _ => S c = length (d_ups W) -> u_sent v ++ w = full | _ => True end.
Lemma forward_calm e x q w z cl : proxy_in e x = Forward q w z cl -> calm w.
Proof.
  unfold proxy_in. destruct (server_says _ _ _) as [b y k|[st|]| |]; try discriminate.
  destruct (expects_continue b) eqn:X; [discriminate|]. destruct (eligible b) eqn:E; [|discriminate].
  destruct (relay_req gateway b) as [a|] eqn:F; [|discriminate]. intros [= <- <- <- <-].
  exists a. split; [exact (relay_req_ser _ _ _ F)|]. split; [reflexivity|]. pose proof (relay_req_ok _ _ _ gateway_name F) as H.
  assert (Op : forall o, In o (conn_options (req_fields a)) -> o = s_close).
  { intros o I. pose proof (proj1 (fq_hop _ _ _ _ H) o I) as P. cbn in P. symmetry. now apply bytes_eqb_eq. }
  split; [|split].
  - destruct (expects_continue a) eqn:Y; [|reflexivity]. exfalso. apply expects_in in Y.
    destruct (in_dec Limits.bytes_dec s_expect (conn_options (req_fields b))) as [I|I].
    + destruct (proj1 (proj2 (fq_hop _ _ _ _ H)) _ I ltac:(no_space)) as [Z|[Z _]]; unfold elems_lower in Y; rewrite Z in Y; destruct Y.
    + unfold elems_lower in Y. rewrite (fq_fields _ _ _ _ H s_expect) in Y by (split; [exact I|split; [no_space|split; [no_space|reflexivity]]]). apply expects_in in Y. congruence.
  - rewrite (fq_method _ _ _ _ H). intros M. unfold eligible in E. rewrite M in E. destruct (destination b); discriminate E.
  - intros I. discriminate (Op _ I).
Qed.

Lemma order_phase r : match fst (relay_next r) with
  | Dial => exists q w z l, r_phase r = Calling q w z l
  | WriteUp w => exists q z l, r_phase r = Asking q w z l
  | ReadUp => exists q z l e x, r_phase r = Hearing q z l e x
  | ReadDown => r_phase r = Listening
  | _ => True end.
Proof.
  unfold relay_next. destruct (r_out r); [|exact I]. destruct (r_phase r) as [|q w z l|q w z l|q z l e x|]; try exact I; cbn [fst]; eauto 6.
  - destruct (proxy_in _ _); try exact I. destruct (proxy_early _); [exact I|reflexivity].
  - destruct w; [exact I|]. cbn. eauto.
  - destruct (proxy_out _ _ _ _) as [| |? ? []]; try exact I. cbn. eauto 6.
Qed.
Lemma pending_next r : pending r -> pending (snd (relay_next r)).
Proof.
  unfold pending, relay_next. intros P. destruct (r_out r); [|exact P]. destruct (r_phase r) as [|q w z l|q w z l|q z l e x|] eqn:E; cbn [snd r_phase]; rewrite ?E; try exact P; try exact I.
  - destruct (proxy_in _ _) eqn:F; cbn [snd r_phase]; try exact I; [|exact (forward_calm _ _ _ _ _ _ F)]. destruct (proxy_early _); cbn [snd r_phase]; rewrite ?E; exact I.
  - destruct w; cbn [snd r_phase]; rewrite ?E; exact I.
  - destruct (proxy_out _ _ _ _) as [| |? ? []]; cbn [snd r_phase]; rewrite ?E; try exact I. destruct l; exact I.
Qed.
Lemma carries_next r W c full : carries r W c full -> carries (snd (relay_next r)) W c full.
Proof.
  intros C i v N. destruct (C i v N) as [B D]. split; [exact B|]. revert D.
  unfold relay_next. destruct (r_out r); [|auto]. destruct (r_phase r) as [|q w z l|q w z l|q z l e x|] eqn:E; cbn [snd r_phase]; rewrite ?E; auto.
  - destruct (proxy_in _ _); cbn [snd r_phase]; auto. destruct (proxy_early _); cbn [snd r_phase]; rewrite ?E; auto.
  - destruct w; cbn [snd r_phase]; rewrite ?E; auto.
  - destruct (proxy_out _ _ _ _) as [| |? ? []]; cbn [snd r_phase]; rewrite ?E; auto. destruct l; auto.
Qed.

(** What an event changes in the connections upstream. *)
Lemma last_nth f ups i v c j u : nth_error (on_last (fun p : nat * upwire => (fst p, f (snd p))) (ups ++ [(i,v)])) c = Some (j,u) ->
  (c < length ups /\ nth_error (ups ++ [(i,v)]) c = Some (j,u)) \/ (c = length ups /\ j = i /\ u = f v).
Proof.
  rewrite on_last_app. cbn [fst snd]. intros N. destruct (Nat.lt_ge_cases c (length ups)) as [L|L].
  - left. split; [exact L|]. rewrite nth_error_app1 in * by exact L. exact N.
  - right. rewrite nth_error_app2 in N by exact L. destruct (c - length ups) as [|[|?]] eqn:E; try discriminate. injection N as <- <-. split; [lia|auto].
Qed.
Tactic Notation "lastly" hyp(N) "as" simple_intropattern(pat) := match type of N with nth_error (on_last ?g (?ups ++ [(?i,?v)])) ?c = Some (?j,?u) =>
  let H := fresh in pose proof (last_nth (fun x => snd (g (0,x))) ups i v c j u N) as H; cbn [fst snd] in H; clear N; destruct H as pat end.
Lemma ups_split W : d_ups W = [] \/ exists ups i v, d_ups W = ups ++ [(i,v)].
Proof. destruct (d_ups W) as [|p l] using rev_ind; [now left|]. destruct p as [i v]. right. eauto. Qed.
Lemma ups_grown W ev : length (d_ups (log1 W ev)) = length (d_ups W) + match ev with Opened | NotOpened => 1 | _ => 0 end.
Proof.
  assert (On : forall A (f : A -> A) l, length (on_last f l) = length l) by (intros A f l; induction l as [|a [|b l] IH]; cbn [on_last length] in *; congruence).
  destruct ev; cbn [log1 last_up open_up d_ups]; rewrite ?On, ?length_app; cbn [length]; lia.
Qed.
Lemma pending_did r o ev : tells (fst (relay_next r)) o ev -> pending r -> pending (relay_did r o).
Proof.
  unfold pending. intros _ P. destruct o as [| | | |y|e|y|e]; unfold relay_did; destruct (r_phase r) as [|? ? ? ?|? ? ? ?|? ? ? [] ?|] eqn:E; cbn [r_phase]; rewrite ?E; auto;
    destruct (r_dend r); try destruct e; cbn [r_phase]; rewrite ?E; auto.
Qed.
Lemma carries_did r o ev W c full : tells (fst (relay_next r)) o ev -> carries r W c full -> c < length (d_ups W) -> carries (relay_did r o) (log1 W ev) c full.
Proof.
  intros T C L j u N. pose proof (order_phase r) as P. rewrite ups_grown.
  destruct T as [| |w n Ln|w n Ln|w|y|e Ne|y|e Ne]; cbn [log1 last_up open_up d_ups] in *.
  - destruct P as (q & w & z & l & P). rewrite nth_error_app1 in N by exact L. destruct (C _ _ N) as [B _]. split; [exact B|]. unfold relay_did. rewrite P. cbn [r_phase]. lia.
  - destruct P as (q & w & z & l & P). lastly N as [[_ N]|[-> _]]; [|lia]. rewrite nth_error_app1 in N by exact L. destruct (C _ _ N) as [B _]. split; [exact B|]. unfold relay_did. rewrite P. cbn [r_phase]. exact I.
  - destruct (C _ _ N) as [B D]. split; [exact B|]. unfold relay_did. cbn [r_phase]. now rewrite Nat.add_0_r.
  - destruct P as (q & z & l & P). unfold carries in C. rewrite P in C. unfold relay_did. rewrite P. cbn [r_phase]. rewrite Nat.add_0_r.
    destruct (ups_split W) as [E|(ups & i & v & E)]; rewrite E in *; [cbn in L; lia|]. rewrite length_app in *. cbn [length] in *. lastly N as [[L1 N]|(-> & -> & ->)].
    + destruct (C _ _ N) as [B _]. split; [exact B|]. lia.
    + destruct (C i v) as [B D]; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. cbn [u_sent]. specialize (D ltac:(lia)).
      assert (Q : (u_sent v ++ firstn n w) ++ skipn n w = full) by (rewrite <- app_assoc, firstn_skipn; exact D). split; [exists (skipn n w); congruence|auto].
  - destruct P as (q & z & l & P). unfold relay_did. rewrite P. cbn [r_phase]. split; [|exact I].
    destruct (ups_split W) as [E|(ups & i & v & E)]; rewrite E in *; [cbn in L; lia|]. lastly N as [[L1 N]|(-> & -> & ->)]; [exact (proj1 (C _ _ ltac:(rewrite E; exact N)))|].
    refine (proj1 (C i v _)). rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - destruct (C _ _ N) as [B _]. split; [exact B|]. unfold relay_did. rewrite P. destruct (r_dend r); cbn [r_phase]; rewrite ?P; exact I.
  - destruct (C _ _ N) as [B _]. split; [exact B|]. unfold relay_did. rewrite P. destruct (r_dend r), e; cbn [r_phase]; rewrite ?P; exact I.
  - destruct P as (q & z & l & e & x & P). split; [|unfold relay_did; rewrite P; destruct e; cbn [r_phase]; rewrite ?P; exact I].
    destruct (ups_split W) as [E|(ups & i & v & E)]; rewrite E in *; [cbn in L; lia|]. lastly N as [[L1 N]|(-> & -> & ->)]; [exact (proj1 (C _ _ ltac:(rewrite E; exact N)))|].
    refine (proj1 (C i v _)). rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - destruct P as (q & z & l & e0 & x & P). split; [|unfold relay_did; rewrite P; destruct e0; cbn [r_phase]; rewrite ?P; exact I].
    destruct (ups_split W) as [E|(ups & i & v & E)]; rewrite E in *; [cbn in L; lia|]. lastly N as [[L1 N]|(-> & -> & ->)]; [exact (proj1 (C _ _ ltac:(rewrite E; exact N)))|].
    refine (proj1 (C i v _)). rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Lemma carries_new r o ev W : tells (fst (relay_next r)) o ev -> ev = Opened \/ ev = NotOpened -> pending r ->
  exists full, tame full /\ carries (relay_did r o) (log1 W ev) (length (d_ups W)) full.
Proof.
  intros T Ev Pd. pose proof (order_phase r) as P. destruct T; try (destruct Ev; discriminate); destruct P as (q & w & z & l & P); unfold pending in Pd; rewrite P in Pd.
  - exists w. split; [now right|]. intros j u N. cbn [log1 open_up d_ups] in N. rewrite nth_error_app2, Nat.sub_diag in N by lia. injection N as <- <-.
    unfold relay_did. rewrite P. cbn [r_phase u_sent]. split; [apply begins_nil|reflexivity].
  - exists []. split; [now left|]. intros j u N. cbn [log1 last_up open_up d_ups] in N. lastly N as [[L _]|(_ & -> & ->)]; [lia|].
    unfold relay_did. rewrite P. cbn [r_phase u_sent]. split; [apply begins_nil|exact I].
Qed.

(** ** What the proxy reads is what its peers wrote *)
Definition backed (kd : cconn) (svs : list (sconn * list sconn)) W ev := match ev with
  | Came y => Begins (d_came W ++ y) (c_out kd)
  | Ended EFin => SendEnded kd /\ d_came W = c_out kd
  | UpCame y => forall ups i v, d_ups W = ups ++ [(i,v)] -> Begins (u_came v ++ y) (s_out (fst (server_at svs (length ups))))
  | UpEnded EFin => forall ups i v, d_ups W = ups ++ [(i,v)] -> let s := fst (server_at svs (length ups)) in WriteEnded s /\ u_came v = s_out s
  | _ => True end.
Lemma server_joined ev svs c : server_at (joined ev svs) c = server_at svs c.
Proof.
  assert (Mo : server_at (svs ++ [fresh_server]) c = server_at svs c).
  { unfold server_at. destruct (Nat.lt_trichotomy c (length svs)) as [L|[->|L]]; [now rewrite app_nth1|rewrite app_nth2 by lia; rewrite Nat.sub_diag; symmetry; apply nth_overflow; lia|].
    rewrite !nth_overflow by (rewrite ?length_app; cbn; lia). reflexivity. }
  destruct ev; cbn [joined]; auto.
Qed.
Lemma fed_event W kd svs o r ev : tells (fst (relay_next r)) o ev -> fed W W kd svs -> backed kd svs W ev -> fed W (log1 W ev) kd (joined ev svs).
Proof.
  intros T [[A1 A2] B] K. constructor.
  - destruct ev as [y|e|w| | |w|y|e]; cbn [log1 last_up open_up d_came d_end]; try (split; [exact A1|exact A2]).
    + split; [exact K|]. intros X Y. congruence.
    + split; [exact A1|]. intros X Y. cbn in Y. subst e. exact K.
  - intros c i u N. cbv zeta. rewrite server_joined.
    assert (Old : forall j v, nth_error (d_ups W) c = Some (j,v) -> Begins (u_came v) (s_out (fst (server_at svs c))) /\ FinFrom (end_at W c) (u_end v) (WriteEnded (fst (server_at svs c))) (u_came v) (s_out (fst (server_at svs c)))).
    { intros j v M. exact (B _ _ _ M). }
    assert (New : forall v, u_came v = [] -> u_end v <> EFin -> Begins (u_came v) (s_out (fst (server_at svs c))) /\ FinFrom (end_at W c) (u_end v) (WriteEnded (fst (server_at svs c))) (u_came v) (s_out (fst (server_at svs c)))).
    { intros v -> Ne. split; [apply begins_nil|]. intros _ Y. contradiction. }
    assert (Lst : forall f, (forall ups j v, d_ups W = ups ++ [(j,v)] -> c = length ups -> let s := fst (server_at svs c) in Begins (u_came (f v)) (s_out s) /\ FinFrom (u_end v) (u_end (f v)) (WriteEnded s) (u_came (f v)) (s_out s)) ->
      nth_error (d_ups (last_up f W)) c = Some (i,u) -> Begins (u_came u) (s_out (fst (server_at svs c))) /\ FinFrom (end_at W c) (u_end u) (WriteEnded (fst (server_at svs c))) (u_came u) (s_out (fst (server_at svs c)))).
    { intros f F M. cbn [last_up d_ups] in M. destruct (ups_split W) as [E|(ups & j & v & E)]; [rewrite E in M; destruct c; discriminate|].
      rewrite E in M. lastly M as [[L1 M]|(-> & -> & ->)]; [eapply Old; rewrite E; exact M|].
      specialize (F _ _ _ E eq_refl). unfold end_at. rewrite E, nth_error_app2, Nat.sub_diag by lia. exact F. }
    destruct ev as [y|e|w| | |w|y|e]; cbn [log1] in N; try exact (Old _ _ N).
    + cbn [open_up d_ups] in N. destruct (Nat.lt_ge_cases c (length (d_ups W))) as [L|L]; [rewrite nth_error_app1 in N by exact L; exact (Old _ _ N)|].
      rewrite nth_error_app2 in N by exact L. destruct (c - length (d_ups W)) as [|[|?]]; try discriminate. injection N as _ <-. apply New; [reflexivity|discriminate].
    + cbn [last_up open_up d_ups] in N. lastly N as [[L N]|(_ & _ & ->)]; [rewrite nth_error_app1 in N by exact L; exact (Old _ _ N)|apply New; [reflexivity|discriminate]].
    + refine (Lst _ _ N). intros ups j v E -> s. destruct (Old j v) as [O _]; [rewrite E, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. cbn [u_came u_end]. split; [exact O|apply fin_same].
    + refine (Lst _ _ N). intros ups j v E -> s. cbn [u_came u_end]. split; [exact (K _ _ _ E)|apply fin_same].
    + refine (Lst _ _ N). intros ups j v E -> s. destruct (Old j v) as [O _]; [rewrite E, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. cbn [u_came u_end]. split; [exact O|].
      intros _ Y. subst e. exact (K _ _ _ E).
Qed.

(** ** The machines behind the system *)
Local Abbreviation J := (Joint ua origin early_decision BySent).
Definition reached W c (h : list desk_event) := forall i v, nth_error (d_ups W) c = Some (i,v) -> Begins (in_of h) (u_sent v).
(** Behind each server stands the run of HF's machine that the joint
    execution has in the same place. *)
Record behind y svs : Prop := {
  be_joint : J (y_trace y) (y_relay y) (side y) svs;
  be_count : length (y_desks y) = length svs;
  be_pending : pending (y_relay y);
  be_seats : forall c h k s past, nth_error (y_desks y) c = Some (h,k) -> nth_error svs c = Some (s,past) ->
    reached (ledger (y_trace y)) c h /\ exists full, seated full h k s past /\ carries (y_relay y) (ledger (y_trace y)) c full }.

Lemma reached_grows W ev c h : reached W c h -> c < length (d_ups W) -> reached (log1 W ev) c h.
Proof.
  intros R L j u N.
  assert (Lst : forall f, (forall v, Begins (u_sent v) (u_sent (f v))) -> nth_error (d_ups (last_up f W)) c = Some (j,u) -> Begins (in_of h) (u_sent u)).
  { intros f F M. cbn [last_up d_ups] in M. destruct (ups_split W) as [E|(ups & i & v & E)]; [rewrite E in L; cbn in L; lia|].
    rewrite E in M. lastly M as [[L1 M]|(-> & -> & ->)]; [eapply R; rewrite E; exact M|]. eapply begins_trans; [|apply F]. eapply R. rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
  destruct ev; cbn [log1] in N; try (eapply R; exact N).
  - cbn [open_up d_ups] in N. rewrite nth_error_app1 in N by exact L. eapply R; exact N.
  - cbn [last_up open_up d_ups] in N. lastly N as [[_ N]|(-> & _)]; [|lia]. rewrite nth_error_app1 in N by exact L. eapply R; exact N.
  - refine (Lst _ _ N). intros v. cbn. now eexists.
  - refine (Lst _ _ N). intros v. cbn. exists []. now rewrite app_nil_r.
  - refine (Lst _ _ N). intros v. cbn. exists []. now rewrite app_nil_r.
Qed.
Lemma behind_length y svs : behind y svs -> length (d_ups (ledger (y_trace y))) = length svs.
Proof. intros [A _ _ _]. symmetry. exact (proj2 (joint_exec _ _ _ _ _ _ _ _ A)). Qed.
Lemma behind_fed y svs : behind y svs -> fed (ledger (y_trace y)) (ledger (y_trace y)) (side y) svs.
Proof. intros [A _ _ _]. destruct (joint_together _ _ _ _ _ _ _ _ A) as (w & T). eapply quiet_fed; [exact T|reflexivity]. Qed.

(** *** The user goes on *)
Lemma user_goes u g t r ds svs u' g' : behind (Sys u g t r ds) svs -> KRun ua (side (Sys u g t r ds)) (side (Sys u' g' t r ds)) ->
  Begins (c_all (side (Sys u' g' t r ds))) (d_sent (ledger t)) ->
  FinFrom (c_end (side (Sys u g t r ds))) (c_end (side (Sys u' g' t r ds))) (fst (relay_next r) = Quit) (c_all (side (Sys u' g' t r ds))) (d_sent (ledger t)) ->
  behind (Sys u' g' t r ds) svs.
Proof. intros [A B C D] R Bg F. constructor; [exact (joint_clients _ _ _ _ _ _ _ _ A R Bg F)|exact B|exact C|exact D]. Qed.
Lemma read_so_far y svs : behind y svs -> Begins (c_all (side y)) (d_sent (ledger (y_trace y))).
Proof.
  intros [A _ _ _]. destruct (joint_runs _ _ _ _ _ _ _ _ A) as (_ & _ & w & _ & C & E & _).
  apply ejpath_jrun, conn_ends in E. destruct E as (_ & _ & _ & E). assert (Eo : s_out (w_srv w) = d_sent (ledger (y_trace y))); [|now rewrite Eo in E].
  change (s_out (w_srv w)) with (d_sent (wires_of w)). rewrite (co_wires _ _ _ C). now destruct (r_phase (y_relay y)).
Qed.

(** *** A server goes on *)
Lemma desk_goes u g t r l h k m h' k' svs : behind (Sys u g t r (l ++ (h,k) :: m)) svs ->
  (forall i v, nth_error (d_ups (ledger t)) (length l) = Some (i,v) -> Begins (in_of h) (u_sent v) -> forall full s past, seated full h k s past -> carries r (ledger t) (length l) full ->
    Begins (in_of h') (u_sent v) /\ exists s' past' new, seated full h' k' s' past' /\ s' :: past' = new ++ s :: past /\
      FinFrom (s_end s) (s_end s') (released r (ledger t) (length l)) (s_all s') (u_sent v)) ->
  exists svs', behind (Sys u g t r (l ++ (h',k') :: m)) svs'.
Proof.
  intros B X. pose proof (behind_length _ _ B) as Len. destruct B as [A Ct Pd St]. cbn [y_trace y_relay y_desks] in *.
  destruct (nth_error svs (length l)) as [[s past]|] eqn:N; [|apply nth_error_None in N; rewrite <- Ct, length_app in N; cbn in N; lia].
  destruct (nth_error (d_ups (ledger t)) (length l)) as [[i v]|] eqn:M; [|apply nth_error_None in M; rewrite Len, <- Ct, length_app in M; cbn in M; lia].
  destruct (St (length l) h k s past) as [Rc (full & Sd & Cr)]; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|exact N|].
  destruct (X _ _ eq_refl (Rc _ _ M) _ _ _ Sd Cr) as (Bg & s' & past' & new & Sd' & E & F).
  destruct (nth_error_split _ _ N) as (l' & m' & -> & Ll). exists (l' ++ (s',past') :: m').
  destruct (seated_facts _ _ _ _ _ Sd') as ([W _] & Al & _).
  constructor; cbn [y_trace y_relay y_desks].
  - eapply joint_servers; [exact A|rewrite Ll; exact M|exact W|exact E|rewrite Al; exact Bg|rewrite Ll; exact F].
  - rewrite !length_app in *. exact Ct.
  - exact Pd.
  - intros c h0 k0 s0 past0 N1 N2. destruct (nth_swap _ _ (h,k) _ _ _ N1) as [[-> D]|[Ne N1']].
    + injection D as -> ->. rewrite <- Ll, nth_error_app2, Nat.sub_diag in N2 by lia. injection N2 as <- <-. split; [|now exists full].
      intros i0 v0 M0. rewrite M in M0. injection M0 as <- <-. exact Bg.
    + destruct (nth_swap _ _ (s,past) _ _ _ N2) as [[-> _]|[_ N2']]; [congruence|]. exact (St _ _ _ _ _ N1' N2').
Qed.

Theorem closed_behind u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs, behind y svs.
Proof.
  intros U0. induction 1 as [|y y' _ (svs & B) M].
  { exists []. constructor; [unfold side; cbn [y_gone y_user system_open]; rewrite U0; constructor|reflexivity|exact I|intros [|c]; discriminate]. }
  assert (Go : forall u c u', user_next u = (c,u') -> KRun ua (conn u) (conn u') /\ kept (conn u) (conn u')).
  { intros u c u' E. replace u' with (snd (user_next u)) by now rewrite E. split; [|apply kept_next]. eapply prun_krun. apply RefUser.step_paced. constructor. }
  assert (Do : forall u o, KRun ua (conn u) (conn (user_did u o))) by (intros u o; eapply prun_krun; apply RefUser.step_paced; constructor).
  assert (Tr : forall a b c, KRun ua a b -> KRun ua b c -> KRun ua a c) by (intros a b c H; induction 1; [exact H|econstructor; eassumption]).
  destruct M as [u u' w n t r ds E L|u u' b y t r ds E L|u u' b e t r ds E Ne L|u u' t r ds E|u u' i p b t r ds E|u u' c t r ds E L|u g t r ds L|u g t r ds o ev T L
    |u g t r l h k m d N|u g t r l h k m w n N L|u g t r l h k m y i v N Nv L|u g t r l h k m e i v N Nv Ne L].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. cbn [side y_gone y_user y_trace] in *.
    assert (K : kept (conn u') (conn (user_did u' (RefUser.Wrote n)))) by (apply quiet_event; discriminate). destruct K as [K3 K4].
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact (Tr _ _ _ G (Do _ _))|rewrite K3, K1; exact Rs|rewrite K4, K2; apply fin_same].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. cbn [side y_gone y_user y_trace] in *.
    assert (K : (c_all (conn (user_did u' (RefUser.Came y))) = c_all (conn u') ++ y \/ c_all (conn (user_did u' (RefUser.Came y))) = c_all (conn u')) /\ c_end (conn (user_did u' (RefUser.Came y))) = c_end (conn u')).
    { cbn. unfold client. destruct (c_mode (conn u')), (c_end (conn u')) eqn:Ec; cbn; auto. }
    destruct K as [K3 K4]. eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact (Tr _ _ _ G (Do _ _))| |rewrite K4, K2; apply fin_same].
    destruct K3 as [-> | ->]; rewrite K1; [exact L|exact Rs].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. cbn [side y_gone y_user y_trace] in *.
    assert (K : c_all (conn (user_did u' (RefUser.Gone e))) = c_all (conn u') /\ (c_end (conn (user_did u' (RefUser.Gone e))) = c_end (conn u') \/ c_end (conn (user_did u' (RefUser.Gone e))) = e)).
    { cbn. unfold client. destruct (c_mode (conn u')), (c_end (conn u')) eqn:Ec, e; cbn; auto. }
    destruct K as [K3 K4]. eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact (Tr _ _ _ G (Do _ _))|rewrite K3, K1; exact Rs|].
    rewrite K3, K1. destruct K4 as [-> | ->]; [rewrite K2; apply fin_same|]. intros _ X. exact (L X).
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. cbn [side y_gone y_user y_trace] in *.
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user user_did conn]; [exact G|rewrite K1; exact Rs|rewrite K2; apply fin_same].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. cbn [side y_gone y_user y_trace] in *.
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [exact G|rewrite K1; exact Rs|rewrite K2; apply fin_same].
  - pose proof (read_so_far _ _ B) as Rs. destruct (Go _ _ _ E) as [G [K1 K2]]. exists svs. cbn [side y_gone y_user y_trace] in *.
    destruct (quiet_event (conn u') Abort ltac:(discriminate) ltac:(discriminate)) as [K3 K4].
    eapply user_goes; [exact B|..]; cbn [side y_gone y_user]; [|rewrite K3, K1; exact Rs|rewrite K4, K2; apply fin_same].
    refine (Tr _ _ _ G _). eapply prun_krun. apply RefUser.pace_one.
  - exists svs. destruct B as [A Ct Pd St]. cbn [y_trace y_relay y_desks] in *. constructor; cbn [y_trace y_relay y_desks]; [exact (JT_next _ _ _ _ _ _ _ _ A)|exact Ct|exact (pending_next _ Pd)|].
    intros c h k s past N1 N2. destruct (St _ _ _ _ _ N1 N2) as [R (full & S & C)]. split; [exact R|]. exists full. split; [exact S|now apply carries_next].
  - pose proof (behind_fed _ _ B) as Fd. pose proof (behind_length _ _ B) as Len. destruct B as [A Ct Pd St]. cbn [y_trace y_relay y_desks] in *.
    assert (Lg : ledger (t ++ [ev]) = log1 (ledger t) ev) by (unfold ledger; now rewrite fold_left_app).
    assert (Near : forall v h k, nearest (ledger t) ds v h k -> forall ups i v0, d_ups (ledger t) = ups ++ [(i,v0)] -> v0 = v /\ s_out (fst (server_at svs (length ups))) = out_of h /\ (desk_next k = DStop -> s_write (fst (server_at svs (length ups))) = WShut)).
    { intros v h k (ups1 & i1 & ds0 & E1 & E2) ups i v0 E0. rewrite E1 in E0. apply app_inj_tail in E0 as [-> [= -> ->]]. split; [reflexivity|].
      assert (Ld : length ds0 = length ups) by (rewrite E1, E2 in *; rewrite !length_app in *; cbn in *; lia).
      destruct (nth_error svs (length ups)) as [[s past]|] eqn:N; [|apply nth_error_None in N; rewrite <- Len, E1, length_app in N; cbn in N; lia].
      unfold server_at. rewrite (nth_error_nth _ _ _ N). cbn [fst].
      destruct (St (length ups) h k s past) as [_ (full & S & _)]; [rewrite E2, <- Ld, nth_error_app2, Nat.sub_diag by lia; reflexivity|exact N|].
      destruct (seated_facts _ _ _ _ _ S) as (_ & _ & O & _ & Ov). split; [exact O|]. intros D. apply Ov. destruct k as [| |[|b w0]| |]; try discriminate D; reflexivity. }
    assert (Bk : backed (side (Sys u g t r ds)) svs (ledger t) ev).
    { assert (Ot : c_out (side (Sys u g t r ds)) = c_out (conn u)) by (unfold side; cbn [y_gone y_user]; destruct g; [apply abort_closes|reflexivity]).
      destruct ev as [y|e|w| | |w|y|e]; cbn [backed arrives] in *; try exact I; [rewrite Ot; exact L| | |]; try destruct e; try exact I.
      - destruct L as [-> L]. split; [left; apply abort_closes|rewrite Ot; exact L].
      - destruct L as (v & h & k & Nr & Bg). intros ups i v0 E0. destruct (Near _ _ _ Nr _ _ _ E0) as (-> & -> & _). exact Bg.
      - destruct L as (v & h & k & Nr & Ds & Eq). intros ups i v0 E0. destruct (Near _ _ _ Nr _ _ _ E0) as (-> & O & Sh). split; [left; exact (Sh Ds)|]. now rewrite O. }
    exists (joined ev svs). constructor; cbn [y_trace y_relay y_desks].
    + refine (JT_did _ _ _ _ _ _ _ _ _ ev A T _). rewrite Lg. exact (fed_event _ _ _ _ _ _ T Fd Bk).
    + destruct ev; cbn [joins joined]; rewrite ?length_app; cbn [length]; congruence.
    + exact (pending_did _ _ _ T Pd).
    + rewrite Lg. assert (Oldc : forall c h k s past, nth_error ds c = Some (h,k) -> nth_error svs c = Some (s,past) -> reached (log1 (ledger t) ev) c h /\ exists full, seated full h k s past /\ carries (relay_did r o) (log1 (ledger t) ev) c full).
      { intros c h k s past N1 N2. assert (Lc : c < length (d_ups (ledger t))) by (rewrite Len; eapply nth_lt; exact N2). destruct (St _ _ _ _ _ N1 N2) as [R (full & S & C)].
        split; [now apply reached_grows|]. exists full. split; [exact S|now apply carries_did]. }
      assert (Newc : ev = Opened \/ ev = NotOpened -> forall c h k s past, nth_error (ds ++ [([],desk_open)]) c = Some (h,k) -> nth_error (svs ++ [fresh_server]) c = Some (s,past) ->
        reached (log1 (ledger t) ev) c h /\ exists full, seated full h k s past /\ carries (relay_did r o) (log1 (ledger t) ev) c full).
      { intros Ev c h k s past N1 N2. destruct (Nat.lt_ge_cases c (length ds)) as [Lc|Lc]; [rewrite nth_error_app1 in N1, N2 by lia; eauto|].
        rewrite nth_error_app2 in N1, N2 by lia. rewrite Ct in N1. destruct (c - length svs) as [|[|?]] eqn:Ec; try discriminate. injection N1 as <- <-. injection N2 as <- <-.
        assert (Ez : c = length (d_ups (ledger t))) by lia. subst c. split; [intros ? ? _; apply begins_nil|].
        destruct (carries_new _ _ _ (ledger t) T Ev Pd) as (full & Ta & C). exists full. split; [now apply seated_open|exact C]. }
      destruct ev; cbn [joins joined]; auto.
  - eapply desk_goes; [exact B|]. intros i v Nv Bg full s past S _. split; [exact Bg|]. destruct (seat_decides _ _ _ _ _ d S) as (s' & past' & S' & (new & E) & _ & En). exists s',past',new. split; [exact S'|]. split; [exact E|]. rewrite En. apply fin_same.
  - eapply desk_goes; [exact B|]. intros i v Nv Bg full s past S _. rewrite (proj1 (in_out _ _)). split; [exact Bg|]. destruct (seat_writes _ _ _ _ _ _ n S N) as (s' & past' & S' & (new & E) & _ & En). exists s',past',new. split; [exact S'|]. split; [exact E|]. rewrite En. apply fin_same.
  - eapply desk_goes; [exact B|]. intros i0 v0 Nv0 Bg full s past S C. rewrite Nv in Nv0. injection Nv0 as <- <-. rewrite in_snoc. split; [exact L|].
    assert (Rs : exists rest, full = (in_of h ++ y) ++ rest) by exact (begins_trans _ _ _ L (proj1 (C _ _ Nv))).
    destruct (seat_reads _ _ _ _ _ y S N Rs) as (s' & past' & S' & (new & E) & En). exists s',past',new. split; [exact S'|]. split; [exact E|]. rewrite En. apply fin_same.
  - eapply desk_goes; [exact B|]. intros i0 v0 Nv0 Bg full s past S C. rewrite Nv in Nv0. injection Nv0 as <- <-. rewrite in_snoc, app_nil_r. split; [exact Bg|].
    destruct (seat_ends _ _ _ _ _ e S N Ne) as (s' & past' & S' & (new & E) & Al & En). exists s',past',new. split; [exact S'|]. split; [exact E|].
    intros _ X. rewrite En in X. destruct (L X) as [L1 L2]. split; [exact L1|]. rewrite Al. destruct (seated_facts _ _ _ _ _ S) as (_ & Ai & _). congruence.
Qed.

(** ** One execution of HF *)
Theorem closed_joint u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs w, behind y svs /\
  RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  EJPath ua hop relay_dec BySent (side y,w_srv w) (w_srv w :: w_past w) /\
  (forall c i k, nth_error (w_ups w) c = Some (i,k) -> let s := server_at svs c in
    JRun upc origin jfresh (k,fst s) /\
    HFInterleave.run (link_to (line_down ua) (line_up origin early_decision BySent) w c i) (Pt (side y) (w_srv w) (w_past w)) (Pt k (fst s) (snd s))) /\
  (forall c h k s past, nth_error (y_desks y) c = Some (h,k) -> nth_error svs c = Some (s,past) ->
    attends h k /\ duties origin early_decision s past /\ s_all s = in_of h /\ s_out s = out_of h).
Proof.
  intros U C. destruct (closed_behind _ _ U C) as (svs & B). exists svs. pose proof (be_joint _ _ B) as A.
  destruct (RefRelayConform.joint_holds _ _ _ _ _ _ _ _ A) as (_ & w & R & D & Up). exists w. split; [exact B|]. split; [exact R|]. split; [exact D|]. split.
  - intros c i k N s. destruct (Up _ _ _ N) as (s0 & past & X & Rn).
    assert (E : s = (s0,past)). { unfold s, server_at. destruct X as [X|(-> & -> & ->)]; [exact (nth_error_nth _ _ _ X)|now rewrite nth_overflow]. }
    rewrite E. split; [exact (proj2 (connections _ _ _ Rn))|exact Rn].
  - intros c h k s past N1 N2. destruct (be_seats _ _ B _ _ _ _ _ N1 N2) as [_ (full & S & _)]. destruct (seated_facts _ _ _ _ _ S) as ([W _] & A1 & A2 & _).
    split; [|split; [exact (walk_gives origin early_decision _ _ no_limits_ok W)|auto]]. destruct (closed_runs _ _ C) as (_ & _ & F). exact (proj1 (Forall_forall _ _) F _ (nth_error_In _ _ N1)).
Qed.

(** ** What goes upstream comes back in form
    The REF origin server sends one message on such a connection, repeats
    no name in it and puts no Via there ([RefSeat.spoken]). So the proxy
    has no repeated line to pass on, and the condition that is left of
    HF's entry on relayed trailers ([RefEntries.trailers_relayed]) holds
    here for every table of definitions. *)
Lemma after_final_none c k : KRun c cfresh k -> forall l i r b q, c_got k = l ++ (i,r) :: b -> nth_error (c_sent k) i = Some q -> is_final q r = true ->
  forall j r', In (j,r') b -> i < j.
Proof.
  induction 1 as [|k k' R IH S]; intros l i r b q G Q F j r' I; [destruct l; discriminate G|].
  pose proof (krun_inv _ _ _ (cfresh_inv c) R) as V.
  assert (Old : forall i0 r0, In (i0,r0) (c_got k) -> forall q0, nth_error (c_sent k') i0 = Some q0 -> nth_error (c_sent k) i0 = Some q0).
  { intros i0 r0 I0 q0 Q0. destruct (ki_owns _ _ V _ _ I0) as [(q1 & e & x & x' & kk & Q1 & _) _].
    assert (P : exists u, c_sent k' = c_sent k ++ u) by (destruct S; try destruct (interim_up _ _); cbn [c_sent]; eauto; exists []; symmetry; apply app_nil_r).
    destruct P as (u & P). rewrite P, nth_error_app1 in Q0 by (apply nth_error_Some; congruence). exact Q0. }
  assert (New : c_got k' = c_got k \/ exists r0, c_got k' = c_got k ++ [(c_owner k,r0)]) by (destruct S; try destruct (interim_up _ _); cbn [c_got]; eauto).
  destruct New as [E|(r0 & E)]; rewrite E in G.
  - refine (IH _ _ _ _ q G (Old i r _ _ Q) F _ _ I). rewrite G. apply in_elt.
  - destruct b as [|z0 b0]; [destruct I|]. destruct (exists_last (l := z0 :: b0) ltac:(discriminate)) as (b' & z & Eb). rewrite Eb in *. rewrite app_comm_cons, app_assoc in G. apply app_inj_tail in G as [G Z]. subst z.
    assert (I1 : In (i,r) (c_got k)) by (rewrite G; apply in_elt).
    apply in_app_iff in I as [I|[I|[]]]; [exact (IH _ _ _ _ q G (Old i r I1 _ Q) F _ _ I)|]. injection I as <- _. exact (ki_final _ _ V _ _ _ I1 (Old i r I1 _ Q) F).
Qed.
Lemma heard_first e m x l z : heard e m x l z -> forall r l', l = r :: l' -> exists z' k, ClientSays RoleProxy e m x (CRead r z' k).
Proof.
  induction 1 as [|l y r z k H IH S]; intros r0 l' E; [discriminate|]. destruct l as [|r1 l]; [|injection E as -> _; exact (IH _ _ eq_refl)].
  injection E as -> _. inversion H as [|l0 ? ? ? ? ? ? E1]; [subst; eauto|]. destruct l0; discriminate E1.
Qed.
Lemma lone_sim fs gs : fs_sim fs gs -> lone fs -> lone gs.
Proof.
  intros S [L V]. assert (E : forall n, length (field_values n gs) = length (field_values n fs)) by (intros n; pose proof (f_equal (@length bytes) (field_values_sim n _ _ S)) as E; rewrite !length_map in E; congruence).
  split; [intros n; rewrite E; apply L|]. specialize (E s_via_n). rewrite V in E. now destruct (field_values s_via_n gs).
Qed.
Lemma first_read e m x y r z k : spoken (x ++ y) -> ClientSays RoleProxy e m x (CRead r z k) -> (interim (rsp_status r) = false /\ rsp_status r <> 101) /\ lone (rsp_fields r).
Proof.
  intros Sp C. inversion C as [r0 x' c H| | | | |]; subst. inversion H as [x0 maj mi st rs fs x1 bd tr x2 c0 c1 Hh Mj _ _]; subst. cbn [rsp_status rsp_fields].
  destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Eu & Nu & Hz). destruct Sp as [E|(m1 & r1 & k1 & O & I & L)].
  - apply app_eq_nil in E as [-> _]. symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction.
  - pose proof (proj2 (O false) []) as R1. rewrite app_nil_r in R1. apply (Resp_mono rstrict rlenient (rprofile_le_strict rlenient)) in R1.
    inversion R1 as [x3 maj3 mi3 st3 rs3 fs3 x4 bd3 tr3 x5 c3 c4 Hh3 Mj3 _ _]; subst. cbn [rsp_status rsp_fields] in I, L.
    specialize (Hz (x1 ++ y)). rewrite app_assoc in Hz. destruct (HFGiven.rhead_one _ _ _ _ _ _ _ _ _ _ _ Hz Hh3) as (_ & Es & _ & Sm & _). subst st3.
    split; [exact I|]. exact (lone_sim _ _ (fs_sim_sym _ _ Sm) L).
Qed.
Lemma reads_lone k q' y n u : KRun upc cfresh k -> spoke k -> c_sent k = [q'] -> spoken (c_all k ++ y) -> nth_error (c_got k) n = Some (0,u) -> lone (rsp_fields u).
Proof.
  intros R H S Sp N. destruct (c_got k) as [|[i r] b] eqn:G; [destruct n; discriminate|]. pose proof (krun_inv _ _ _ (cfresh_inv upc) R) as V.
  assert (Z : forall j r', In (j,r') (c_got k) -> j = 0).
  { intros j r' I. destruct (ki_owns _ _ V _ _ I) as [(q1 & _ & _ & _ & _ & Q1 & _) _]. rewrite S in Q1. destruct j as [|[|j]]; [reflexivity|discriminate..]. }
  specialize (H q' S). rewrite G in H, Z. cbn [map snd] in H. destruct (heard_first _ _ _ _ _ H _ _ eq_refl) as (z & kk & C).
  destruct (first_read _ _ _ _ _ _ _ Sp C) as [[I J] L]. pose proof (Z i r (or_introl eq_refl)) as Ei. subst i.
  destruct n as [|n]; [injection N as <-; exact L|]. exfalso. cbn [nth_error] in N. apply nth_error_In in N.
  pose proof (after_final_none _ _ R [] 0 r b q' G ltac:(now rewrite S) (final_interim _ _ I (fun X => False_ind _ (J X))) 0 u N). lia.
Qed.
(** The entry on relayed trailers, for a response passed on in this system. *)
Definition relays_trailers (a : request) (u d : response) := forall df valid chain needed, HFTrailerRelay.definitions df ->
  HFTrailerRelay.relay_response Should df needed (HFTranslateTrailers.One false) valid (req_fields a) chain (rsp_fields u) (rsp_trailers u)
    (HFFieldPolicyRoute.ClearHop (rsp_fields u) (rsp_fields u)) (rsp_fields d) (rsp_trailers d).
Lemma lone_relays a u d : RefEntries.response_duties a u d -> lone (rsp_fields u) -> relays_trailers a u d.
Proof.
  intros (_ & _ & T & P) [L V] df valid chain needed D. apply (T df valid chain needed D). intros n H. exfalso.
  destruct (P n H) as [[-> X]|[_ E]]; [exact (X V)|]. rewrite E in H. specialize (L n). lia.
Qed.
Lemma upstream_lone y svs w c i k a n u : behind y svs -> RefRelayConform.relay_run (y_trace y) (y_relay y) w ->
  nth_error (w_ups w) c = Some (i,k) -> JRun upc origin jfresh (k,fst (server_at svs c)) -> c_sent k = [a] -> nth_error (c_got k) n = Some (0,u) -> lone (rsp_fields u).
Proof.
  intros B R N Ju Z G. destruct (conn_ends _ _ _ _ Ju) as (R1 & _ & _ & (y0 & Bg)).
  pose proof (lk_heard _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) _ _ _ N) as Hd.
  assert (Sp : exists y1, spoken (c_all k ++ y1)).
  { unfold server_at in Bg. destruct (nth_error svs c) as [[s past]|] eqn:N2.
    - rewrite (nth_error_nth _ _ _ N2) in Bg. cbn [fst] in Bg. destruct (nth_error (y_desks y) c) as [[ev k1]|] eqn:N1; [|apply nth_error_None in N1; rewrite (be_count _ _ B) in N1; pose proof (nth_lt _ _ _ N2); lia].
      destruct (be_seats _ _ B _ _ _ _ _ N1 N2) as [_ (full & St & _)]. destruct (seated_facts _ _ _ _ _ St) as (_ & _ & Eo & _). destruct (seated_spoken _ _ _ _ _ St) as (y1 & Sp).
      exists (y0 ++ y1). rewrite app_assoc, <- Bg, Eo. exact Sp.
    - rewrite nth_overflow in Bg by (now apply nth_error_None). cbn in Bg. symmetry in Bg. apply app_eq_nil in Bg as [Bg _]. rewrite Bg. exists []. now left. }
  destruct Sp as (y1 & Sp). exact (reads_lone _ _ _ _ _ R1 Hd Z Sp G).
Qed.
Theorem closed_trailers u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  forall i h d c n, said_at (w_srv w) i h d -> w_org w i h = Some (c,n) ->
    exists k a u, nth_error (w_ups w) c = Some (i,k) /\ c_sent k = [a] /\ nth_error (c_got k) n = Some (0,u) /\ RefEntries.response_duties a u d /\ relays_trailers a u d.
Proof.
  intros U C. destruct (closed_joint _ _ U C) as (svs & w & B & R & _ & Up & _). exists svs, w. split; [exact B|]. split; [exact R|]. intros i h d c n S O.
  pose proof (proj2 (RefRelayConform.rr_decided _ _ _ R) _ _ _ S) as Y. rewrite O in Y. destruct Y as (k & q & a & u & N & Z & G & _ & _ & _ & _ & _ & Rd).
  exists k,a,u. do 4 (split; [assumption|]). apply lone_relays; [exact Rd|]. exact (upstream_lone _ _ _ _ _ _ _ _ _ B R N (proj1 (Up _ _ _ N)) Z G).
Qed.

(** ** From the server to the user
    A response that the user has read to its [i]-th request is the [h]-th
    that the proxy said there. The run of the proxy records where that one
    came from ([w_org]): from no connection, and then it has the form of
    an answer that the proxy makes itself; or it was the [n]-th response
    read on the connection [c], which was opened for that request and
    carried it alone, and there a server had written it.

    The request that the proxy took and the one that the user sent are the
    same ([req_sim]) once the proxy has recorded it whole, and it has when
    it passes on a final response. For an interim one, which goes out
    before that, method, target and version are the same. *)
Definition answered_by (y : system) w (svs : list (sconn * list sconn)) i (r : response) :=
  exists h d, said_at (w_srv w) i h d /\ SentAs d r /\
    match w_org w i h with
    | None => own_answer d
    | Some (c,n) => exists q0 q ev k s past up q' u h' v,
        nth_error (c_sent (side y)) i = Some q0 /\ seen w i q /\ same_start q0 q /\
        (interim (rsp_status d) = false -> nth_error (s_log (w_srv w)) i = Some (Took q) /\ req_sim q0 q) /\
        nth_error (w_ups w) c = Some (i,up) /\ c_sent up = [q'] /\ FwdReq Should gateway q q' /\ RefEntries.request_duties q q' /\
        nth_error (y_desks y) c = Some (ev,k) /\ nth_error svs c = Some (s,past) /\ (forall q2, nth_error (s_log s) 0 = Some (Took q2) -> req_sim q' q2) /\
        nth_error (c_got up) n = Some (0,u) /\ said_at s 0 h' v /\ SentAs v u /\
        FwdResp Should gateway (req_method q) u d /\ RefEntries.response_duties q' u d /\ relays_trailers q' u d end.

(** A server that refuses a message before its method is there cannot know
    of a HEAD. HF lets it answer with content, and then what the client
    reads need not be what was sent ([HFMulti.Framings]). The refusals of
    the REF programs have none, but HF's theorem on whose response is
    whose is about any server and asks for this premise. *)
Definition heads_known (k : cconn) (s : sconn) := forall i st m q, nth_error (s_log s) i = Some (Refused st m) -> nth_error (c_sent k) i = Some q -> req_method q = s_HEAD -> m = s_HEAD.
Lemma never_idle d s : (forall x, ~ k_late d x) -> SRun d sfresh s -> HFMulti.NoIdled (s_log s).
Proof. intros L R i m N. exact (never_late_idle d s m L R (nth_error_In _ _ N)). Qed.
Lemma steady_awake c d b : (forall x, ~ k_late d x) -> JRun c d jfresh b -> HFMulti.Steady c d b.
Proof.
  intros L. induction 1 as [|b b' R IH S]; [constructor|]. eapply HFMulti.SY_step; [exact IH|exact S|]. destruct b' as [k s]. cbn [fst snd].
  assert (R' : JRun c d jfresh (k,s)) by exact (JR_step _ _ _ _ _ R S). destruct (conn_ends _ _ _ _ R') as (_ & R2 & _).
  destruct (HFMulti.conn_log_split _ _ _ _ R') as (l & o & El & _ & Ll & Eo). pose proof (si_done _ _ (run_inv _ _ _ (fresh_inv d) R2)) as Ld.
  destruct Eo as [->|(m & -> & _)]; [rewrite El, app_nil_r in Ld; lia|]. exfalso. apply (never_idle _ _ L R2 (length l) m). rewrite El, nth_error_app2, Nat.sub_diag by lia. reflexivity.
Qed.
Lemma framings_known c d k s : (forall x, ~ k_late d x) -> JRun c d jfresh (k,s) -> heads_known k s -> HFMulti.Framings k s.
Proof.
  intros L R H i a m q N Fa Q. destruct (conn_ends _ _ _ _ R) as (R1 & R2 & (b & B) & _). destruct a as [q0|st m0|m0]; cbn [HFMulti.framed] in Fa; [discriminate| |destruct (never_idle _ _ L R2 _ _ N)]. injection Fa as ->.
  destruct (bytes_eqb (req_method q) s_HEAD) eqn:E; [apply bytes_eqb_eq in E; rewrite (H _ _ _ _ N Q E); now apply bytes_eqb_eq|].
  destruct (conn_split _ _ _ _ _ _ R N) as (u & y & Es & T & K & _). destruct (log_refused_at _ _ _ _ _ R2 N) as (e & x & z & y0 & M & K0 & Ey).
  pose proof (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ K0 K eq_refl) as <-.
  destruct (HFMulti.texts_nth _ _ _ _ (client_texts _ _ R1) Q) as (u0 & ui & rest & cl & Ev & T0 & Ui).
  assert (Ex : u ++ (y0 ++ b ++ c_left k) = u0 ++ (ui ++ rest)) by (rewrite <- Ev, B, Es, <- !app_assoc; reflexivity).
  pose proof (HFMulti.texts_unique _ _ _ _ _ T T0 Ex) as <-. apply app_inv_head in Ex. rewrite Ey, <- !app_assoc in Ex.
  destruct (HFDuplex.refused_method _ _ _ _ _ _ _ Ui (eq_sym Ex) (proj1 (proj2 M))) as [->|[Ne _]]; [exact E|].
  destruct (bytes_eqb m s_HEAD) eqn:Em; [apply bytes_eqb_eq in Em; contradiction|reflexivity].
Qed.
(** What the client reads is what the server wrote for that request. *)
Lemma read_written c d k s i r : (forall x, ~ k_late d x) -> JRun c d jfresh (k,s) -> heads_known k s -> In (i,r) (c_got k) ->
  exists g h v, nth_error (vgroups s) i = Some g /\ nth_error g h = Some v /\ SentAs v r.
Proof.
  intros L R H I. destruct (proj1 (HFMulti.conn_responses _ _ _ _ (steady_awake _ _ _ L R) (framings_known _ _ _ _ L R H)) i r I) as (g & v & G & V & S).
  apply In_nth_error in V as [h V]. eauto 6.
Qed.
Lemma seen_sent c d dec lv k s past w i q : EJPath c d dec lv (k,s) (s :: past) -> w_srv w = s -> w_past w = past -> seen w i q ->
  exists q0, nth_error (c_sent k) i = Some q0 /\ same_start q0 q.
Proof.
  intros E <- <- [T|(_ & s0 & I & L & M)]; unfold here, history in *; cbn [writer HFInterleave.past] in *.
  - destruct (conn_requests _ _ _ _ _ _ (ejpath_jrun _ _ _ _ _ _ E) T) as (x & X & (B & C & D & _) & _). exists x. unfold same_start. auto.
  - rewrite <- L. exact (historical _ _ _ _ _ _ E s0 q I M).
Qed.
Theorem closed_answers u0 y : conn u0 = cfresh -> Closed u0 y -> exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\
  EJPath ua hop relay_dec BySent (side y,w_srv w) (w_srv w :: w_past w) /\
  (heads_known (side y) (w_srv w) -> (forall c i k, nth_error (w_ups w) c = Some (i,k) -> heads_known k (fst (server_at svs c))) ->
   forall i r, In (i,r) (c_got (conn (y_user y))) -> answered_by y w svs i r).
Proof.
  intros U C. destruct (closed_joint _ _ U C) as (svs & w & B & R & D & Up & Ds). exists svs, w. split; [exact B|]. split; [exact R|]. split; [exact D|]. intros Hd Hu i r I.
  assert (Gt : c_got (side y) = c_got (conn (y_user y))) by (unfold side; destruct (y_gone y); [cbn [paced_client]; unfold client; destruct (c_mode (conn (y_user y))); reflexivity|reflexivity]).
  rewrite <- Gt in I.   destruct (read_written ua hop _ _ _ _ (fun _ X => X) (ejpath_jrun _ _ _ _ _ _ D) Hd I) as (g & h & d & G & Hh & Sd).
  exists h,d. assert (Said : said_at (w_srv w) i h d) by (exists g; auto). split; [exact Said|]. split; [exact Sd|].
  pose proof (lk_replies _ (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) i h d Said) as Y. destruct (w_org w i h) as [[c n]|]; [|exact Y].
  destruct Y as (up & q & q' & u & N & Sn & Sq & Gn & Fr & (Fq & Rq & Tk) & (b & last & Rb & Un & Ed) & Wh).
  assert (Dr : RefEntries.response_duties q' u d) by (rewrite Ed; exact (RefEntries.response_done _ _ _ _ _ last Rq Rb Un)).
  destruct (seen_sent _ _ _ _ _ _ _ _ _ _ D eq_refl eq_refl Sn) as (q0 & Q0 & Ss).
  destruct (Up _ _ _ N) as [Ju _]. pose proof (upstream_lone _ _ _ _ _ _ _ _ _ B R N Ju Sq Gn) as Lo.
  pose proof (read_written upc origin _ _ _ _ (fun _ X => X) Ju (Hu _ _ _ N) (nth_error_In _ _ Gn)) as (g1 & h1 & v & G1 & Hv & Sv).
  assert (Lc : c < length svs).
  { destruct (Nat.lt_ge_cases c (length svs)) as [X|X]; [exact X|]. unfold server_at in G1. rewrite nth_overflow in G1 by exact X. discriminate G1. }
  destruct (nth_error svs c) as [[s past]|] eqn:N2; [|apply nth_error_None in N2; lia].
  destruct (nth_error (y_desks y) c) as [[ev k]|] eqn:N1; [|apply nth_error_None in N1; rewrite (be_count _ _ B) in N1; lia].
  assert (E : server_at svs c = (s,past)) by exact (nth_error_nth _ _ _ N2). rewrite E in Ju, G1. cbn [fst] in Ju, G1.
  exists q0,q,ev,k,s,past,up,q',u,h1,v. split; [exact Q0|]. split; [exact Sn|]. split; [exact Ss|]. split.
  { intros X. specialize (Wh X). split; [exact Wh|]. destruct (conn_requests _ _ _ _ _ _ (ejpath_jrun _ _ _ _ _ _ D) Wh) as (x & X1 & X2 & _). rewrite Q0 in X1. injection X1 as <-. exact X2. }
  split; [exact N|]. split; [exact Sq|]. split; [exact Fq|]. split; [exact (RefEntries.request_done _ _ Rq Tk)|]. split; [first [reflexivity|exact N1]|]. split; [first [reflexivity|exact N2]|]. split.
  { intros q2 T. destruct (conn_requests _ _ _ _ _ _ Ju T) as (x & X & X2 & _). rewrite Sq in X. injection X as <-. exact X2. }
  split; [exact Gn|]. split; [exists g1; auto|]. split; [exact Sv|]. split; [exact Fr|]. split; [exact Dr|now apply lone_relays].
Qed.
(** REF-R1, open: does the conclusion of [closed_answers] hold without its
    premise on refused HEAD requests? It is stated here and not proved. The
    premise itself fails in a reachable execution
    ([RefClosedEx.head_cut_short]), so it is not a matter of deriving it. *)
Definition answers_without_premise := forall u0 y, conn u0 = cfresh -> Closed u0 y ->
  exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\ forall i r, In (i,r) (c_got (conn (y_user y))) -> answered_by y w svs i r.
(** A user that asks for no HEAD needs none of this said: all that it shows
    has such an origin. *)
Corollary closed_answers_get u0 y : conn u0 = cfresh -> Closed u0 y -> (forall q, In q (c_sent (conn (y_user y))) -> req_method q <> s_HEAD) ->
  exists svs w, behind y svs /\ RefRelayConform.relay_run (y_trace y) (y_relay y) w /\ forall i r, In (i,r) (c_got (conn (y_user y))) -> answered_by y w svs i r.
Proof.
  intros U C Nh. destruct (closed_answers _ _ U C) as (svs & w & B & R & D & A). exists svs, w. split; [exact B|]. split; [exact R|].
  assert (Se : c_sent (side y) = c_sent (conn (y_user y))) by (unfold side; destruct (y_gone y); [refine (RefOutbound.no_start _ Abort _); discriminate|reflexivity]).
  apply A.
  - intros i st m q _ Q M. destruct (Nh q); [|exact M]. rewrite <- Se. exact (nth_error_In _ _ Q).
  - intros c i k N j st m q' _ Q M. exfalso. pose proof (relays_linked _ (RefRelayConform.rr_world _ _ _ R)) as Lk.
    destruct (lk_requests _ Lk _ _ _ N) as [Z|(q & q1 & Z & Sn & F)]; rewrite Z in Q; [destruct j; discriminate|]. destruct j as [|[|j]]; try discriminate. injection Q as <-.
    destruct (seen_sent _ _ _ _ _ _ _ _ _ _ D eq_refl eq_refl Sn) as (q0 & Q0 & (Mm & _)). apply (Nh q0); [rewrite <- Se; exact (nth_error_In _ _ Q0)|].
    rewrite Mm, <- (fq_method _ _ _ _ (proj1 F)). exact M.
Qed.
