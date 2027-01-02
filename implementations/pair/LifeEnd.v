(** * DELTA-D2-C2-B (file LifeEnd): a worker stops (D2-37), and what it had is
      given back (D2-38)

    Stopping:
    - [life_silent]: a start, an accept, a quit, an exit, a kill, and the clock
      change nothing in the programs, on the connections, or in what any end has
      been told.  So no other system learns of it by that step;
    - [worker_apart]: clients of two workers never share a connection to the
      origin.  So a worker that stops takes no connection from a client of
      another;
    - [quit_connects], [quit_never_again]: a worker that winds up opens a new
      connection for each attempt, and such an attempt is never repeated;
    - [quit_says], [quit_closes]: it says "close" in each head that it makes
      after that, and keeps no connection;
    - [exit_clean]: when it exits of itself, it has no request in hand that
      waits for an origin or a client;
    - [dead_still]: one that is no more writes, reads and answers nothing.

    Giving back.  [fault_own], [fault_not_again]: a trouble of nginx itself, a
    failed allocation too, ends an attempt with an error of its own or with a
    cut, and never with a repetition.  [close_dn], [close_up], [close_tx],
    [close_idle]: whatever the state of a worker that was started, even [Dead],
    its sockets can be closed and the attempt given up, with no octet written;
    [release]: all of one client at once.  [no_leak]: a connection to the
    origin that no request uses has a timer, as long as its worker lives.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxOctets NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TryConn TcpLine TcpWorld TcpFail TcpFacts LifeWorld LifeTime.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Module YW := DMNgxProxy.NgxProxyWide.

(** ** A way to set the timers after a step *)
Definition set_to (clk : nat) (e : option ent) (k : option tkind) : option ent := match k with
  | None => None | Some k => match e with Some x => if tkind_eqb (e_kind x) k then Some x else Some (Ent k clk (put_due clk e k (hi k))) | None => Some (Ent k clk (put_due clk e k (hi k))) end end.
Lemma lo_hi k : lo k <= hi k. Proof. apply Nat.leb_le. destruct k; vm_compute; reflexivity. Qed.
Lemma set_to_reset clk e k : Reset clk e k (set_to clk e k).
Proof.
  unfold set_to. destruct k as [k|]; [|constructor]. destruct e as [x|]; [destruct (tkind_eqb (e_kind x) k) eqn:E|].
  - apply tkind_is in E as <-. now constructor.
  - constructor; [|apply lo_hi|lia]. intros y [= <-] Q. apply tkind_is in Q. congruence.
  - constructor; [discriminate|apply lo_hi|lia].
Qed.

(** An end closed with octets of its own left is still only its own. *)
Definition shut_now (n : D.st) : D.st := D.N (D.s_cur n) (D.s_next n) (D.s_out n) true (D.s_got n) (D.s_wire n) (D.s_test n) (D.s_ctl n) (D.s_lives n) (D.s_resp n) (D.s_octs n ++ [D.Closed]).
Lemma shut_side cd n : D.s_shut n = false -> D.side cd n (shut_now n).
Proof. destruct n as [cur nx out sh g w t k ls E F]. cbn. intros ->. exact (D.NShut cd cur nx out g w t k ls E F). Qed.
Lemma shut_reads n : D.read_to (shut_now n) = D.read_to n. Proof. unfold D.read_to, shut_now. cbn [D.s_got D.s_octs]. rewrite NgxOctets.lost_app. cbn. lia. Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Lhist := (lhist rd cd1 cd2 hostv).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Thist := (thist rd cd1 cd2 hostv).

(** ** What holds of the programs under it *)
Definition Sentful (l : lworld) : Prop := forall k, l_sent l k = true -> X.tx_on (tx_of (l_w l) k) <> None.
Lemma sentful_step l l' : Lstep l l' -> Sentful l -> Sentful l'.
Proof.
  intros S F. destruct S as [i s d _|i _|j c T _ _ _|j _ _ _|w' N S _ _]; intros k; cbn [l_w l_sent]; try apply F.
  - destruct (Nat.eq_dec k j) as [->|Nj]; [congruence|rewrite put_off by exact Nj; apply F].
  - unfold sent_next. destruct (X.tx_on (tx_of (l_w l) k)); [|discriminate]. destruct (X.tx_on (tx_of w' k)); discriminate.
Qed.
Record Under (l : lworld) : Prop := mkUnder { un_fit : Fit l; un_lined : Lined (l_w l); un_base : Basic_o cd1 cd2 hostv (shown (l_w l)); un_sent : Sentful l; un_last : Last_user (l_w l) }.
Theorem under_all h M n : Lhist h M -> n <= M -> Under (h n).
Proof.
  intros H L. split; [exact (fit_all _ _ _ _ _ _ n H L)| | | |].
  - destruct (lay_under _ _ _ _ _ _ H) as (g & N & f & G & Fm & Mo & A). rewrite <- (A n L). apply (took_wrote _ _ _ _ _ _ _ G). rewrite <- Fm. apply Mo; lia.
  - destruct (lay_under _ _ _ _ _ _ H) as (g & N & f & G & Fm & Mo & A). rewrite <- (A n L). apply (outer_base _ _ _ _ _ _ _ G). rewrite <- Fm. apply Mo; lia.
  - refine (Hist.hist_all _ _ Sentful h M _ (fun a b J S => sentful_step a b S J) H n L). intros l I k. rewrite (ls_sent _ I). discriminate.
  - refine (Hist.hist_all _ _ (fun l => Last_user (l_w l)) h M _ _ H n L); [intros l I; exact (last_start _ (ls_w _ I))|]. intros a b J S. destruct (line_silent _ _ _ _ _ _ S) as [->|(_ & _ & _ & Q)]; [exact J|exact (last_step _ _ _ _ _ _ Q J)].
Qed.
Theorem life_base h M n : Thist h M -> n <= M -> Under (t_l (h n)).
Proof. intros H L. destruct (life_under _ _ _ _ _ _ H) as (g & N & f & G & Fm & Mo & A). rewrite <- (A n L). apply (under_all _ _ _ G). rewrite <- Fm. apply Mo; lia. Qed.

(** ** What a process does is seen by no other *)
Theorem life_silent t t' : Tstep t t' -> t_ph t' <> t_ph t \/ t_now t' <> t_now t \/ t_acc t' <> t_acc t -> t_l t' = t_l t.
Proof. intros S. destruct S; cbn; intros Q; try reflexivity; destruct Q as [Q|[Q|Q]]; contradiction Q; reflexivity. Qed.

(** An end that no worker has accepted did nothing. *)
Theorem unaccepted h M n i : Thist h M -> n <= M -> t_acc (h n) i = None -> back (t_w (h n)) i = D.s0.
Proof.
  intros H L. refine (Hist.hist_all _ _ (fun t => t_acc t i = None -> back (t_w t) i = D.s0) h M _ _ H n L).
  - intros t [[[A B C] _ _ _ _ _] _ _ _ _ _ _] _. unfold t_w. destruct i as [k|c]; cbn [back]; [unfold side_o; rewrite B; reflexivity|apply C].
  - assert (Sb : forall w w' : oworld, same_end w w' i Back -> back w' i = back w i) by (intros w w'; destruct i as [k|c]; cbn [same_end back]; unfold side_o; intros ->; reflexivity).
    intros t t' J S. unfold t_w in *. destruct S as [l' S Q|V fire l' F t' S On Ca Ob Fi N|V P'|V j F t' P' Sv Na U N|V P'|V P' N|V F t' P' N|k Lk|V P' N|p y d F Ag L1 L2]; cbn [t_l t_acc]; auto.
    + intros A. destruct (qu_ends _ _ Q i Back) as [B|(k & B)]; [rewrite (Sb _ _ B); auto|discriminate B].
    + cbn [t' t_l t_acc]. intros A. destruct (On i Back) as [B|B]; [rewrite (Sb _ _ B); auto|]. assert (B' : t_acc t i = Some V) by (destruct i; exact B). congruence.
    + cbn [t' t_l t_acc]. destruct (conn_eqb i j); [discriminate|exact J].
Qed.

(** ** Workers share no connection *)
Theorem worker_apart h M n c j k : Thist h M -> n <= M -> In j (m_who (o_px (t_w (h n))) c) -> In k (m_who (o_px (t_w (h n))) c) -> t_acc (h n) (Dn j) = t_acc (h n) (Dn k) /\ t_acc (h n) (Dn j) <> None.
Proof. intros H L J K. pose proof (home_all _ _ _ _ _ _ n H L) as Ho. destruct (ho_who _ Ho _ _ J) as (A & B), (ho_who _ Ho _ _ K) as (_ & C). split; congruence. Qed.

(** ** A worker that winds up *)
Lemma work_case t t' : Tstep t t' -> t_l t' = t_l t \/ (t_ph t' = t_ph t /\ t_acc t' = t_acc t /\ (Quiet (t_l t) (t_l t') \/ exists W, Obeys t W (t_l t') /\ (forall i s, same_end (t_w t) (t_w t') i s \/ owner t' i s = Some W))).
Proof. intros S. destruct S as [l' S Q|W fire l' F t' S On Ca Ob Fi N| | | | | | | |]; cbn; auto. right. do 2 (split; [reflexivity|]). right. exists W. auto. Qed.
(** From [Quit] only to [Dead]; a client stays with its worker. *)
Lemma quit_on t t' W : Tstep t t' -> t_ph t W = Quit \/ t_ph t W = Dead -> (t_ph t' W = Quit \/ t_ph t' W = Dead) /\ (t_ph t W = Dead -> t_ph t' W = Dead).
Proof.
  intros S P. destruct S as [l' S Q|V fire l' F t' S On Ca Ob Fi N|V P'|V i F t' P' Sv Na U N|V P'|V P' N|V F t' P' N|k Lk|V P' N|p y d F A L1 L2]; try unfold t'; cbn [t_ph]; try (split; [exact P|auto]; fail);
    (destruct (wid_dec W V) as [->|Ne]; [rewrite set_w_at|rewrite set_w_off by exact Ne; auto]); destruct P as [P|P]; rewrite ?P in *; cbn in *; try discriminate; split; auto; intros; discriminate.
Qed.
Lemma acc_stays t t' i W : Tstep t t' -> t_acc t i = Some W -> t_acc t' i = Some W.
Proof.
  intros S A. destruct S as [l' S Q|V fire l' F t' S On Ca Ob Fi N|V P'|V j F t' P' Sv Na U N|V P'|V P' N|V F t' P' N|k Lk|V P' N|p y d F Ag L1 L2]; cbn [t_acc]; auto.
  cbn [t' t_acc]. destruct (conn_eqb i j) eqn:B; [|exact A]. apply conn_is in B as ->. congruence.
Qed.
Theorem quit_connects t t' W k c : Tstep t t' -> t_ph t W = Quit \/ t_ph t W = Dead -> t_acc t (Dn k) = Some W -> X.tx_on (tx_of (t_w t) k) = None -> X.tx_on (tx_of (t_w t') k) = Some c -> t_ph t W = Quit /\ con_o (t_w t) c = None.
Proof.
  intros S P A T T'. destruct (work_case _ _ S) as [E|(_ & Ea & [Q|(V & Ob & On)])]; [unfold t_w in *; rewrite E in T'; congruence| |].
  - destruct (qu_ends _ _ Q (Dn k) Back) as [B|(? & B)]; [|discriminate B]. cbn [same_end] in B. unfold t_w, tx_of in *. rewrite B in T'. congruence.
  - destruct (On (Dn k) Back) as [B|B]; [cbn [same_end] in B; unfold tx_of in *; rewrite B in T'; congruence|]. cbn in B. rewrite Ea, A in B. injection B as <-. unfold Obeys in Ob. destruct P as [P|P]; rewrite P in Ob.
    + split; [exact P|]. exact (wi_new _ _ _ _ Ob k c A T T').
    + destruct (hu_tx _ _ _ Ob k A) as [E|E]; unfold t_w, tx_of in *; rewrite E in T'; [congruence|discriminate T'].
Qed.
(** An attempt that begins on a new connection is one that the source does not
    repeat ([u->peer.cached]). *)
Definition Uncached (w : oworld) (k : nat) : Prop := forall x c ca, tx_of w k = Some x -> X.t_ph x = X.THead c ca -> ca = false.
Lemma cached_step w w' k : Step w w' -> Uncached w k -> (X.tx_on (tx_of w k) = None -> forall c, X.tx_on (tx_of w' k) = Some c -> con_o w c = None) -> Uncached w' k.
Proof.
  intros S U N. destruct S as [j e ev _ _ _ _|j p' S _ _ _|d u o' _ _ _]; try exact U. destruct (Nat.eq_dec k j) as [->|Nj]; [|unfold Uncached, tx_of; cbn [o_px]; rewrite after_off by exact Nj; exact U].
  intros x c ca E P. unfold tx_of in *. cbn [o_px] in *. rewrite after_at in E, N. cbn [q_tx] in E, N. unfold con_o in N. cbn [o_px] in N.
  assert (Ux : forall y, q_tx (m_cl (o_px w) j) = Some y -> X.t_ph y = X.THead c ca -> ca = false) by (intros y Ey; exact (U y c ca Ey)). clear U.
  assert (Old : X.p_tx p' = q_tx (m_cl (o_px w) j) -> ca = false) by (intros Q; apply (Ux x); congruence).
  assert (Cs : m_cs (o_px w) = X.p_cs (as_one (o_px w) j)) by reflexivity. assert (Tx : q_tx (m_cl (o_px w) j) = X.p_tx (as_one (o_px w) j)) by reflexivity. rewrite Cs, Tx in *. clear Cs Tx. revert E P Ux N Old. generalize dependent p'. generalize (as_one (o_px w) j) as p. intros p p' S E P Ux N Old.
  destruct S as [W0 _|n' _ ->]; [destruct W0 as [s1 s2 S _|n n' cs sr _ _|n cs sr a b _ _ _ _ _|n n' cs sr _|n n' cs sr no x1 p0 i c0 u h d m o l c1 fr mk _ _ _ _ _ _ _ _ _ _ _ f _|n n' cs sr _ _|n n' cs sr no x1 p0 i c0 u _ _ _|n n' cs sr no x1 p0 _ _]|]; cbn [X.p_tx X.p_cs] in *; try discriminate E; try (exact (Old eq_refl)).
  - destruct S; cbn [X.p_tx X.p_cs] in *; try discriminate E; try (exact (Old eq_refl)); try (injection E as <-; cbn in P); try discriminate P.
    + congruence.
    + injection P as -> <-. specialize (N eq_refl c eq_refl). congruence.
    + subst ph. exact (Ux _ eq_refl eq_refl).
    + destruct (X.over f); discriminate P.
    + destruct (X.over f'); discriminate P.
  - injection E as <-. cbn in P. destruct (X.over f); discriminate P.
Qed.
Theorem quit_never_again h M W k n : Thist h M -> t_acc (h n) (Dn k) = Some W -> t_ph (h n) W = Quit \/ t_ph (h n) W = Dead -> X.tx_on (tx_of (t_w (h n)) k) = None ->
  forall m, n <= m -> m <= M -> Uncached (t_w (h m)) k.
Proof.
  intros H A P T m L. enough (Q : m <= M -> t_acc (h m) (Dn k) = Some W /\ (t_ph (h m) W = Quit \/ t_ph (h m) W = Dead) /\ Uncached (t_w (h m)) k) by (intros Lm; apply (Q Lm)).
  induction L as [|m L IH]; intros Lm.
  - split; [exact A|]. split; [exact P|]. intros x c ca E Ph. rewrite E in T. cbn in T. rewrite Ph in T. discriminate T.
  - destruct (IH ltac:(lia)) as (A1 & P1 & U). pose proof (Hist.hi_step _ _ _ _ H m Lm) as S. split; [exact (acc_stays _ _ _ _ S A1)|]. split; [exact (proj1 (quit_on _ _ _ S P1))|].
    assert (Ls : t_w (h (Datatypes.S m)) = t_w (h m) \/ Step (t_w (h m)) (t_w (h (Datatypes.S m)))).
    { pose proof (life_step _ _ _ _ _ _ S) as St. unfold t_w. destruct (work_case _ _ S) as [->|_]; [auto|]. clear - S. destruct S as [l' S Q|V fire l' F t' S On Ca Ob Fi N| | | | | | | |]; cbn [t_l]; auto; destruct (line_silent _ _ _ _ _ _ S) as [E|(_ & _ & _ & E)]; auto. }
    destruct Ls as [->|Ls]; [exact U|]. apply (cached_step _ _ _ Ls U). intros T0 c T1. exact (proj2 (quit_connects _ _ _ _ _ S P1 A1 T0 T1)).
Qed.
Corollary quit_no_note h M W k n l x c ca f q b : Thist h M -> t_acc (h n) (Dn k) = Some W -> t_ph (h n) W = Quit \/ t_ph (h n) W = Dead -> X.tx_on (tx_of (t_w (h n)) k) = None ->
  forall m, n <= m -> m <= M -> l = t_l (h m) -> tx_of (l_w l) k = Some x -> X.t_ph x = X.THead c ca -> X.method_of (side_o (l_w l) k) b -> Why l k c x f q -> f <> FAgain.
Proof.
  intros H A P T m L Lm -> E Ph Me Wy ->. pose proof (again_iff _ _ _ _ _ _ _ _ Wy Ph Me) as Q. destruct (proj1 Q eq_refl) as (-> & _). discriminate (quit_never_again _ _ _ _ _ H A P T m L Lm x c true E Ph).
Qed.
Theorem quit_says t W l' i o o' : t_ph t W = Quit -> Obeys t W l' -> t_acc t i = Some W -> D.s_cur (back (t_w t) i) = Some o -> D.s_cur (back (l_w l') i) = Some o' -> D.o_sent o = false -> D.o_sent o' = true -> D.o_keep o' = false.
Proof. intros P Ob. unfold Obeys in Ob. rewrite P in Ob. apply (wi_says _ _ _ _ Ob). Qed.
Theorem quit_closes t W l' : t_ph t W = Quit -> Obeys t W l' -> (forall i, t_acc t i = Some W -> D.s_cur (back (t_w t) i) <> None -> D.s_cur (back (l_w l') i) <> None) /\
  (forall i, t_acc t i = Some W -> D.s_cur (back (t_w t) i) = None -> D.s_next (back (t_w t) i) <> None -> D.s_ctl (back (t_w t) i) = D.c0 -> D.s_shut (back (t_w t) i) = false -> same_end (t_w t) (l_w l') i Back \/ away (l_w l') i Back = true) /\
  (forall k c, t_acc t (Dn k) = Some W -> Ends (t_w t) (l_w l') k c -> quit (l_w l') (Up c) Front = true).
Proof.
  intros P Ob. unfold Obeys in Ob. rewrite P in Ob. destruct Ob as [A B _ C _]. split; [exact A|]. split; [|exact C]. intros i Ai E N Ct Sh. apply B; [exact Ai|]. unfold side_read, t_w in *. rewrite Sh, Ct. cbn. rewrite E. destruct (D.s_next _); [reflexivity|contradiction N; reflexivity].
Qed.
(** ngx_event_no_timers_left: every connection that still waits has a timer. *)
Theorem exit_clean t W : Tidy t -> alive (t_ph t W) = true -> (forall q, qowner t q = Some W -> t_ent t q = None) ->
  (forall i, t_acc t i = Some W -> let n := back (t_w t) i in D.s_shut n = true \/ (D.s_out n = [] /\ D.k_read (D.s_ctl n) = false /\ D.k_ling (D.s_ctl n) = false /\ exists o, D.s_cur n = Some o /\ (D.o_hand o = true \/ D.o_sent o = true))) /\
  (forall c, t_own t c = Some W -> quit (t_w t) (Up c) Front = true \/ exists k x, user (t_w t) c = Some k /\ tx_of (t_w t) k = Some x /\ ((exists ca, X.t_ph x = X.THead c ca /\ X.t_put x <> len (X.t_text x)) \/ exists cl, X.t_ph x = X.TDone c cl)).
Proof.
  intros T Al N. assert (K : forall q, qowner t q = Some W -> kind_of (t_l t) q = None).
  { intros q O. pose proof (td_right _ T q) as R. unfold Right in R. rewrite (N q O) in R. unfold has in R. rewrite O, Al in R. exact R. }
  split.
  - intros i A n. pose proof (K (Slot i Back false)) as Kr. pose proof (K (Slot i Back true)) as Kw. unfold qowner, kind_of in Kr, Kw. cbn [q_i q_s q_wr] in Kr, Kw. assert (O : owner t i Back = Some W) by (destruct i; exact A).
    specialize (Kr O). specialize (Kw O). assert (Kr' : side_read n = None) by (destruct i; exact Kr). assert (Kw' : side_write n = None) by (destruct i; exact Kw). clear Kr Kw. unfold side_read, side_write in *. destruct (D.s_shut n); [auto|]. right.
    destruct (D.s_out n); [|discriminate Kw']. destruct (D.k_ling (D.s_ctl n)); [discriminate Kr'|]. destruct (D.k_read (D.s_ctl n)); [discriminate Kr'|]. split; [reflexivity|]. do 2 (split; [reflexivity|]).
    destruct (D.k_disc (D.s_ctl n) && negb (D.k_resp (D.s_ctl n))); [discriminate Kr'|]. destruct (D.s_cur n) as [o|]; [|destruct (D.s_next n); discriminate Kr']. exists o. split; [reflexivity|]. destruct (D.o_hand o); [auto|]. destruct (D.o_sent o); [auto|discriminate Kr'].
  - intros c O. pose proof (K (Slot (Up c) Front false) O) as Kr. unfold kind_of, up_kind in Kr. cbn [q_i q_s q_wr] in Kr. change (l_w (t_l t)) with (t_w t) in Kr. destruct (quit (t_w t) (Up c) Front); [auto|]. right.
    destruct (user (t_w t) c) as [k|] eqn:U.
    + pose proof (user_is _ _ _ U) as Tx. destruct (tx_of (t_w t) k) as [x|] eqn:E; [|discriminate Tx]. exists k, x. split; [reflexivity|]. split; [exact E|]. unfold up_read in Kr. cbn in Tx. destruct (X.t_ph x) as [|d ca|d f co cl|d cl]; try discriminate Tx; try discriminate Kr; injection Tx as ->; [left|right; eauto].
      exists ca. split; [reflexivity|]. destruct (Nat.eqb_spec (X.t_put x) (len (X.t_text x))); [discriminate Kr|assumption].
    + destruct (con_o (t_w t) c) eqn:Ec; [discriminate Kr|]. apply (ho_own _ T) in Ec. congruence.
Qed.

(** ** A worker that is no more *)
Theorem dead_step t t' W : Tstep t t' -> t_ph t W = Dead -> (forall i s, owner t i s = Some W -> wrote (t_w t') i s = wrote (t_w t) i s /\ took (t_w t') i s = took (t_w t) i s) /\
  (forall i, t_acc t i = Some W -> D.s_resp (back (t_w t') i) = D.s_resp (back (t_w t) i)) /\ (forall i s, owner t i s = Some W -> owner t' i s = Some W).
Proof.
  intros S P. assert (Ow : forall i s, owner t i s = Some W -> owner t' i s = Some W).
  { intros i s. destruct i as [k|c], s; cbn; try (exact (fun A => A)); try (apply (acc_stays _ _ _ _ S)). intros O. destruct S as [| ? ? ? ? t1 | | ? ? ? t1 | | | ? ? t1 | | |]; try unfold t1; cbn [t_own]; auto. unfold own_next. now rewrite O. }
  split; [|split; [|exact Ow]].
  - intros i s O. destruct (work_case _ _ S) as [E|(_ & Ea & [Q|(V & Ob & On)])]; [unfold t_w; rewrite E; auto| |].
    + destruct (qu_ends _ _ Q i s) as [B|(k & [= -> ->])]; [destruct (same_all _ _ _ _ B) as (B1 & B2 & _); auto|discriminate O].
    + destruct (On i s) as [B|B]; [destruct (same_all _ _ _ _ B) as (B1 & B2 & _); auto|]. rewrite (Ow _ _ O) in B. injection B as <-. unfold Obeys in Ob. rewrite P in Ob. destruct (hu_ends _ _ _ Ob i s O) as (B1 & B2 & _). auto.
  - intros i A. destruct (work_case _ _ S) as [E|(_ & Ea & [Q|(V & Ob & On)])]; [unfold t_w; now rewrite E| |].
    + destruct (qu_ends _ _ Q i Back) as [B|(k & B)]; [|discriminate B]. destruct i as [k|c]; cbn [same_end back] in *; unfold side_o, t_w; now rewrite B.
    + destruct (On i Back) as [B|B]; [destruct i as [k|c]; cbn [same_end back] in *; unfold side_o; now rewrite B|]. assert (B' : t_acc t' i = Some V) by (destruct i; exact B). rewrite Ea, A in B'. injection B' as <-. unfold Obeys in Ob. rewrite P in Ob. exact (hu_resp _ _ _ Ob i A).
Qed.
Theorem dead_still h M W n m : Thist h M -> n <= m -> m <= M -> t_ph (h n) W = Dead -> t_ph (h m) W = Dead /\
  (forall i s, owner (h n) i s = Some W -> owner (h m) i s = Some W /\ wrote (t_w (h m)) i s = wrote (t_w (h n)) i s /\ took (t_w (h m)) i s = took (t_w (h n)) i s) /\
  (forall i, t_acc (h n) i = Some W -> D.s_resp (back (t_w (h m)) i) = D.s_resp (back (t_w (h n)) i)).
Proof.
  intros H L. induction L as [|m L IH]; intros Lm P; [auto 6|]. destruct (IH ltac:(lia) P) as (P1 & A & B). pose proof (Hist.hi_step _ _ _ _ H m Lm) as S. destruct (dead_step _ _ _ S P1) as (C & D & E). split; [exact (proj2 (quit_on _ _ _ S (or_intror P1)) P1)|]. split.
  - intros i s O. destruct (A i s O) as (O1 & W1 & T1). destruct (C i s O1) as (W2 & T2). split; [exact (E _ _ O1)|]. split; congruence.
  - intros i O. rewrite D; [exact (B i O)|]. destruct (A i Back) as (O1 & _); destruct i; auto.
Qed.

Theorem dead_star t t' W : star Tstep t t' -> t_ph t W = Dead -> t_ph t' W = Dead /\ (forall i s, owner t i s = Some W -> owner t' i s = Some W /\ wrote (t_w t') i s = wrote (t_w t) i s /\ took (t_w t') i s = took (t_w t) i s) /\
  (forall i, t_acc t i = Some W -> D.s_resp (back (t_w t') i) = D.s_resp (back (t_w t) i)).
Proof.
  intros St P. induction St as [|a b S _ IH]; [auto 6|]. destruct IH as (P1 & A & B). destruct (dead_step _ _ _ S P1) as (C & D & E). split; [exact (proj2 (quit_on _ _ _ S (or_intror P1)) P1)|]. split.
  - intros i s O. destruct (A i s O) as (O1 & W1 & T1). destruct (C i s O1) as (W2 & T2). split; [exact (E _ _ O1)|]. split; congruence.
  - intros i O. rewrite D; [exact (B i O)|]. destruct (A i Back) as (O1 & _); destruct i; auto.
Qed.

(** ** A trouble of nginx itself (D2-38) *)
Theorem fault_own l k c x f : Why l k c x f (Some Itself) -> f = FOwn \/ f = FCut.
Proof. intros W. inversion W as [| |f0 co cl q0 P Fo Nf|ca q0 P Fo Sa De|ca q0 m P Fo Sa Me De|]; subst; auto. discriminate De. Qed.
Theorem fault_not_again l k c x ca f m : Why l k c x f (Some Itself) -> X.t_ph x = X.THead c ca -> X.method_of (side_o (l_w l) k) m -> f = FOwn.
Proof. intros W P Me. destruct (fault_own _ _ _ _ _ W) as [->| ->]; [reflexivity|]. inversion W; subst. congruence. Qed.
(** It may have one at any time: before the head of a response was read, and
    behind it. *)
Theorem fault_any l k c x : tx_of (l_w l) k = Some x -> l_saw l k = false -> (forall ca, X.t_ph x = X.THead c ca -> Why l k c x FOwn (Some Itself)) /\ (forall f co cl, X.t_ph x = X.TBody c f co cl -> Why l k c x FCut (Some Itself)).
Proof. intros _ Sa. split; intros; [eapply WhOwn; eauto; exact I|eapply WhCut; eauto; [exact I|discriminate]]. Qed.

(** ** Closing *)
Lemma quiet_lawful l w' : Fit l -> (forall i s, took w' i s = took (l_w l) i s /\ wrote w' i s = wrote (l_w l) i s) -> (forall k, o_ev w' k = o_ev (l_w l) k) -> (forall i, D.k_gone (D.s_ctl (back w' i)) = D.k_gone (D.s_ctl (back (l_w l) i))) ->
  (forall k, tx_of w' k = tx_of (l_w l) k \/ tx_of w' k = None) -> (forall k, D.s_resp (side_o w' k) = D.s_resp (side_o (l_w l) k)) -> Lawful l w'.
Proof.
  intros F A Ev G T R. split.
  - intros i s. rewrite (proj1 (A i s)). apply (fi_read _ F).
  - intros i s. left. apply A.
  - intros k. left. now rewrite Ev.
  - intros i B C. rewrite G in C. congruence.
  - intros k _. split; [apply T|]. split; [apply R|]. intros c _. apply A.
Qed.
(** The step of a worker that only closes. *)
Record Gives (t : tworld) (W : wid) (l' : lworld) : Prop := mkGives {
  gv_ends : forall i s, same_end (t_w t) (l_w l') i s \/ (owner t i s = Some W /\ wrote (l_w l') i s = wrote (t_w t) i s /\ took (l_w l') i s = took (t_w t) i s /\ away (l_w l') i s = true);
  gv_tx : forall k, tx_of (l_w l') k = tx_of (t_w t) k \/ tx_of (l_w l') k = None;
  gv_end : forall k c, Ends (t_w t) (l_w l') k c -> quit (l_w l') (Up c) Front = true;
  gv_cur : forall i, D.s_cur (back (l_w l') i) = D.s_cur (back (t_w t) i) /\ D.s_resp (back (l_w l') i) = D.s_resp (back (t_w t) i);
  gv_sent : (forall k, l_sent l' k = l_sent (t_l t) k \/ (l_sent l' k = false /\ t_acc t (Dn k) = Some W)) /\ forall k, l_saw l' k = l_saw (t_l t) k;
  gv_log : exists N, l_log l' = l_log (t_l t) ++ N /\ Forall left_note N }.
Lemma gives_step t W l' : t_ph t W <> Off -> Home t -> Lstep (t_l t) l' -> Gives t W l' -> exists t', Tstep t t' /\ t_l t' = l' /\ t_ph t' = t_ph t /\ t_acc t' = t_acc t /\ t_now t' = t_now t /\ t_clk t' = t_clk t /\ (forall i s, owner t i s <> None -> owner t' i s = owner t i s).
Proof.
  intros P Ho S [A B C D [Es Ew] G]. assert (Ow : forall i s, owner t i s = Some W -> at_end (t_acc t) (own_next (t_own t) W (l_w l')) i s = Some W) by (intros [k|c] []; cbn; auto; intros O; unfold own_next; now rewrite O).
  set (t1 := fun E => TW l' (t_now t) (t_clk t) (t_ph t) (t_acc t) (own_next (t_own t) W (l_w l')) E). set (E := fun q => set_to (clk_at (t1 (t_ent t)) q) (t_ent t q) (has (t1 (t_ent t)) q)). exists (t1 E). split; [|split; [reflexivity|]].
  - apply (TsWork _ _ _ _ t W None l' E).
    + exact S.
    + intros i s. destruct (A i s) as [Q|(O & _)]; [auto|right; exact (Ow _ _ O)].
    + intros k. destruct (Es k) as [Q|(_ & Q)]; [left; split; [exact Q|apply Ew]|auto].
    + unfold Obeys. destruct (t_ph t W) eqn:Ph; [contradiction|exact Logic.I| |].
      * split.
        -- intros i _ N. rewrite (proj1 (D i)). exact N.
        -- intros i O _. destruct (A i Back) as [Q|(_ & _ & _ & Q)]; auto.
        -- intros k c _ T T'. destruct (B k) as [Q|Q]; unfold t_w in *; rewrite Q in T'; [congruence|discriminate T'].
        -- intros k c _. apply C.
        -- intros i o o' _ X1 X2 X3 X4. pose proof (proj1 (D i)) as Q. unfold t_w in Q. rewrite X1, X2 in Q. congruence.
      * split.
        -- intros i s O. destruct (A i s) as [Q|(_ & Q1 & Q2 & Q3)]; [destruct (same_all _ _ _ _ Q) as (Q1 & Q2 & _); auto|auto].
        -- intros k _. apply B.
        -- intros i _. apply D.
        -- split; [|exact Ew]. intros k Q. destruct (Es k) as [Q'|(Q' & _)]; congruence.
        -- exact G.
    + destruct G as (N & G & Fa). exists N. split; [exact G|]. revert Fa. apply Forall_impl. intros [c j k n f q|i r]; cbn; intros ->; reflexivity.
    + intros q. exact (set_to_reset _ _ _).
  - do 4 (split; [reflexivity|]). intros [k|c] []; cbn; auto. apply own_later.
Qed.

Lemma alone_self w k p' : brun cd1 (zs hostv) (o_px w) -> X.tx_on (X.p_tx p') = X.tx_on (q_tx (m_cl (o_px w) k)) \/ X.tx_on (X.p_tx p') = None -> (forall j c, j <> k -> X.tx_on (q_tx (m_cl (o_px w) j)) = Some c -> nth_error (X.p_cs p') c = nth_error (m_cs (o_px w)) c) -> Alone (o_px w) k p'.
Proof.
  intros R T A j c N Tj. split; [exact (A j c N Tj)|]. destruct T as [->| ->]; [|discriminate]. intros Tk. exact (N (body_single _ _ _ R _ _ _ Tj Tk)).
Qed.
Lemma cover_same l k n : Under l -> D.s_got n = D.s_got (side_o (l_w l) k) -> D.read_to n = D.read_to (side_o (l_w l) k) -> D.covers_down n (sent (o_ev (l_w l) k)).
Proof.
  intros [_ Ld Ba _ _] G R. unfold D.covers_down. rewrite G, R. split; [exact (bo_up _ _ _ _ Ba k)|]. pose proof (Ld (Dn k) Back) as Q. cbn in Q. lia.
Qed.
Lemma calls_same w' l : Sentful l -> (forall i s, wrote w' i s = wrote (l_w l) i s) -> (forall k, tx_of w' k = tx_of (l_w l) k) -> forall k, sent_next l w' k = l_sent l k.
Proof.
  intros F W T k. unfold sent_next. rewrite T. specialize (F k). destruct (X.tx_on (tx_of (l_w l) k)) as [c|]; [rewrite W, Nat.ltb_irrefl; apply orb_false_r|]. destruct (l_sent l k); [contradiction F; reflexivity|reflexivity].
Qed.
Lemma no_ends w w' : (forall k, tx_of w' k = tx_of w k) -> forall k c, ~ Ends w w' k c. Proof. intros T k c (A & B). rewrite T in B. congruence. Qed.


Lemma under_step l l' : Lstep l l' -> Under l -> Under l'.
Proof.
  intros S [A B C F L]. split; [exact (fit_step _ _ _ _ _ _ S A)| | |exact (sentful_step _ _ S F)|]; destruct (line_silent _ _ _ _ _ _ S) as [->|(_ & _ & _ & Q)]; auto.
  - exact (lined_step _ _ _ _ _ _ Q B).
  - exact (basic_step_any _ _ _ _ _ (step_shown _ _ _ _ _ _ Q) C).
  - exact (last_step _ _ _ _ _ _ Q L).
Qed.
(** What is kept from one closing to the next. *)
Record Same_rest (t t' : tworld) : Prop := mkSameRest {
  sr_ph : t_ph t' = t_ph t; sr_acc : t_acc t' = t_acc t; sr_now : t_now t' = t_now t; sr_dir : l_dir (t_l t') = l_dir (t_l t); sr_saw : l_saw (t_l t') = l_saw (t_l t); sr_own : forall i s, owner t i s <> None -> owner t' i s = owner t i s }.
Lemma same_rest_trans a b c : Same_rest a b -> Same_rest b c -> Same_rest a c.
Proof. intros [A1 A2 A3 A4 A5 A6] [B1 B2 B3 B4 B5 B6]. split; try congruence. intros i s N. rewrite B6; [auto|]. rewrite A6 by exact N. exact N. Qed.

(** *** A step of the proxy that only closes *)
Record Still (n n' : D.st) : Prop := mkStill {
  st_cur : D.s_cur n' = D.s_cur n; st_got : D.s_got n' = D.s_got n; st_wire : D.s_wire n' = D.s_wire n; st_resp : D.s_resp n' = D.s_resp n; st_read : D.read_to n' = D.read_to n; st_gone : D.k_gone (D.s_ctl n') = D.k_gone (D.s_ctl n) }.
Lemma still_refl n : Still n n. Proof. split; reflexivity. Qed.
Lemma still_shut n : Still n (shut_now n). Proof. split; try reflexivity. apply shut_reads. Qed.
Lemma pool_gives t W k p' N : let w := t_w t in let w' := OWorld (o_ev w) (after (o_px w) k p') (o_or w) in t_ph t W <> Off -> Home t -> Under (t_l t) -> Y.pbody cd1 (zs hostv) (as_one (o_px w) k) p' -> Alone (o_px w) k p' ->
  Still (side_o w k) (X.p_n p') -> X.p_tx p' = tx_of w k \/ X.p_tx p' = None ->
  (X.p_n p' = side_o w k /\ X.p_tx p' = tx_of w k /\ X.p_src p' = q_src (m_cl (o_px w) k)) \/ (t_acc t (Dn k) = Some W /\ D.s_shut (X.p_n p') = true) ->
  (forall c, nth_error (X.p_cs p') c = con_o w c \/ exists u, con_o w c = Some u /\ nth_error (X.p_cs p') c = Some (X.closed u) /\ t_own t c = Some W) ->
  (forall c, X.tx_on (tx_of w k) = Some c -> X.tx_on (X.p_tx p') = None -> exists u, nth_error (X.p_cs p') c = Some u /\ X.u_open u = false) ->
  notes (t_l t) w' N -> Forall left_note N -> exists t', Tstep t t' /\ t_w t' = w' /\ l_log (t_l t') = l_log (t_l t) ++ N /\ Same_rest t t'.
Proof.
  intros w w' P Ho U S Al St Tx Mv Cs Ed No Fa. set (l := t_l t) in *.
  assert (Cl : forall j, m_cl (o_px w') j = if j =? k then Cl (X.p_n p') (X.p_tx p') (X.p_src p') else m_cl (o_px w) j) by reflexivity.
  assert (Side : forall j, side_o w' j = if j =? k then X.p_n p' else side_o w j) by (intros j; unfold side_o; rewrite Cl; destruct (j =? k); reflexivity).
  assert (Txs : forall j, tx_of w' j = tx_of w j \/ tx_of w' j = None) by (intros j; unfold tx_of; rewrite Cl; destruct (Nat.eqb_spec j k) as [->|]; cbn [q_tx]; auto).
  assert (Con : forall c, con_o w' c = nth_error (X.p_cs p') c) by reflexivity.
  assert (Sm : forall i s, took w' i s = took w i s /\ wrote w' i s = wrote w i s).
  { intros i s. destruct i as [j|c], s; cbn [took wrote]; rewrite ?Side, ?Con; auto.
    - destruct (Nat.eqb_spec j k) as [->|]; [rewrite (st_read _ _ St), (st_wire _ _ St)|]; auto.
    - destruct (Cs c) as [->|(u & -> & -> & _)]; auto. }
  assert (Gone : forall i, D.k_gone (D.s_ctl (back w' i)) = D.k_gone (D.s_ctl (back w i)) /\ D.s_cur (back w' i) = D.s_cur (back w i) /\ D.s_resp (back w' i) = D.s_resp (back w i)).
  { intros [j|c]; cbn [back]; rewrite ?Side; auto. destruct (Nat.eqb_spec j k) as [->|]; [|auto]. destruct St as [A _ _ B _ C]. auto. }
  assert (Sp : Step w w').
  { apply OwPool; [exact S|exact Al|apply (cover_same l); [exact U|exact (st_got _ _ St)|exact (st_read _ _ St)]|]. intros c u E. pose proof (bo_got _ _ _ _ (un_base _ U) c) as Bg. destruct (Cs c) as [Q|(v & Q1 & Q2 & _)].
    - apply (Bg u). exact (eq_trans (eq_sym Q) E).
    - assert (u = X.closed v) as -> by congruence. exact (Bg v Q1). }
  assert (La : Lawful l w') by (apply quiet_lawful; [exact (un_fit _ U)|exact Sm|reflexivity|intros i; apply Gone|exact Txs|intros j; exact (proj2 (proj2 (Gone (Dn j))))]).
  pose proof (LsDo _ _ _ _ l w' _ Sp La No) as Ls. destruct (gives_step t W _ P Ho Ls) as (t' & St' & El & Ep & Ea & En & _ & Eo).
  - split; cbn [l_w l_sent l_saw l_log].
    + intros i s. destruct i as [j|c], s; try (left; reflexivity).
      * destruct (Nat.eq_dec j k) as [->|Nj]; [|left; cbn [same_end]; change (t_w t) with w; rewrite Cl; destruct (Nat.eqb_spec j k); [contradiction|reflexivity]].
        destruct Mv as [(M1 & M2 & M3)|(M1 & M2)].
        -- left. cbn [same_end]. change (t_w t) with w. rewrite Cl, Nat.eqb_refl, M1, M2, M3. unfold side_o, tx_of. destruct (m_cl (o_px w) k); reflexivity.
        -- right. split; [exact M1|]. split; [apply Sm|]. split; [apply Sm|]. cbn [away]. rewrite Side, Nat.eqb_refl. exact M2.
      * destruct (Cs c) as [Q|(u & Q1 & Q2 & Q3)]; [left; exact Q|]. right. split; [exact Q3|]. split; [apply Sm|]. split; [apply Sm|]. cbn [away]. rewrite Con, Q2. reflexivity.
    + exact Txs.
    + intros j c (E & E'). cbn [quit]. rewrite Con. unfold tx_of in E'. rewrite Cl in E'. destruct (Nat.eqb_spec j k) as [->|Nj]; [|unfold tx_of in E; change (t_w t) with w in E; congruence]. destruct (Ed c E E') as (u & -> & ->). reflexivity.
    + intros i. destruct (Gone i) as (_ & A & B). auto.
    + split; [|reflexivity]. intros j. assert (Q : tx_of w' j = tx_of w j -> sent_next l w' j = l_sent l j).
      { intros Q. unfold sent_next. change (l_w l) with w. rewrite Q. pose proof (un_sent _ U j) as F. change (l_w l) with w in F. destruct (X.tx_on (tx_of w j)) as [c|]; [rewrite (proj2 (Sm (Up c) Front)), Nat.ltb_irrefl; apply orb_false_r|]. destruct (l_sent l j); [contradiction F; reflexivity|reflexivity]. }
      destruct (Txs j) as [Q'|Q']; [auto|]. destruct (Nat.eq_dec j k) as [->|Nj].
      * destruct Mv as [(_ & M2 & _)|(M1 & _)]; [left; apply Q; unfold tx_of at 1; rewrite Cl, Nat.eqb_refl; exact M2|]. right. split; [|exact M1]. unfold sent_next. rewrite Q'. destruct (X.tx_on (tx_of (l_w l) k)); reflexivity.
      * left. apply Q. unfold tx_of. rewrite Cl. destruct (Nat.eqb_spec j k); [contradiction|reflexivity].
    + exists N. auto.
  - exists t'. split; [exact St'|]. unfold t_w. rewrite El. split; [reflexivity|]. split; [reflexivity|]. split; auto; now rewrite El.
Qed.

Lemma no_shut w k p' i : X.p_n p' = side_o w k -> ~ Shuts w (OWorld (o_ev w) (after (o_px w) k p') (o_or w)) i.
Proof.
  intros E (B & B'). destruct i as [j|d]; cbn [back o_or] in *; [|congruence]. unfold side_o in *. cbn [o_px after m_cl] in B'. destruct (Nat.eqb_spec j k) as [->|]; cbn [q_n] in B'; congruence.
Qed.
Lemma under_life t t' : Tstep t t' -> Under (t_l t) -> Under (t_l t').
Proof. intros S. pose proof (life_step _ _ _ _ _ _ S) as St. revert St. generalize (t_l t), (t_l t'). intros x y St. induction St as [|b c Sb _ IH]; auto. intros V. exact (under_step _ _ Sb (IH V)). Qed.
Definition plain_step (p p' : X.pst) : Prop := X.pstep cd1 (zs hostv) p p' /\ D.s_resp (X.p_n p') = D.s_resp (X.p_n p).
Lemma plain_body p p' : plain_step p p' -> Y.pbody cd1 (zs hostv) p p'.
Proof.
  intros (S & R). apply Y.YOld.
  - apply YW.WBase; [exact S|]. intros _ (h & b & u & An). destruct (XF.answer_no _ _ _ _ _ An) as (e & Q & _). rewrite R in Q. apply (f_equal (@List.length _)) in Q. rewrite length_app in Q. cbn in Q. lia.
  - intros o e x _ _ _ Q. rewrite R in Q. apply (f_equal (@List.length _)) in Q. rewrite length_app in Q. cbn in Q. lia.
Qed.

(** *** The connection of a client *)
Theorem close_dn t W k : t_ph t W <> Off -> Home t -> Under (t_l t) -> t_acc t (Dn k) = Some W -> away (t_w t) (Dn k) Back = false ->
  exists t', Tstep t t' /\ away (t_w t') (Dn k) Back = true /\ wrote (t_w t') (Dn k) Back = wrote (t_w t) (Dn k) Back /\ tx_of (t_w t') k = tx_of (t_w t) k /\ o_or (t_w t') = o_or (t_w t) /\ m_cs (o_px (t_w t')) = m_cs (o_px (t_w t)) /\ Same_rest t t'.
Proof.
  intros P Ho U A Sh. set (w := t_w t) in *. cbn [away] in Sh. set (n := side_o w k) in *. set (p' := X.P (shut_now n) (m_cs (o_px w)) (q_tx (m_cl (o_px w) k)) (q_src (m_cl (o_px w) k))). pose proof (bo_px _ _ _ _ (un_base _ U)) as Br.
  assert (Tx : forall j, tx_of (OWorld (o_ev w) (after (o_px w) k p') (o_or w)) j = tx_of w j) by (intros j; unfold tx_of; cbn [o_px after m_cl]; destruct (Nat.eqb_spec j k) as [->|]; reflexivity).
  destruct (pool_gives t W k p' [NtShut (Dn k) ReOther]) as (t' & S & Ew & _ & R); auto.
  - apply plain_body. split; [|reflexivity]. apply X.PSide. exact (shut_side _ _ Sh).
  - apply alone_self; [exact Br|left; reflexivity|reflexivity].
  - apply still_shut.
  - intros c T T'. unfold tx_of in T. cbn [p' X.p_tx] in T'. unfold w in *. congruence.
  - apply NsShut; [exact (no_ends _ _ Tx)|split; [exact Sh|cbn [back]; unfold side_o; cbn [o_px]; rewrite after_at; reflexivity]|exact Logic.I].
  - repeat constructor.
  - exists t'. split; [exact S|]. rewrite Ew. split; [cbn [away]; unfold side_o; cbn [o_px]; rewrite after_at; reflexivity|]. split; [cbn [wrote]; unfold side_o; cbn [o_px]; rewrite after_at; reflexivity|]. split; [apply Tx|]. do 2 (split; [reflexivity|]). exact R.
Qed.
(** *** The attempt of a client that is gone: its connection, and then what nginx
    has of it *)
Theorem close_up_front t W k c : t_ph t W <> Off -> Home t -> Under (t_l t) -> t_acc t (Dn k) = Some W -> away (t_w t) (Dn k) Back = true -> X.tx_on (tx_of (t_w t) k) = Some c -> away (t_w t) (Up c) Front = false ->
  exists t', Tstep t t' /\ away (t_w t') (Dn k) Back = true /\ away (t_w t') (Up c) Front = true /\ tx_of (t_w t') k = tx_of (t_w t) k /\ o_or (t_w t') = o_or (t_w t) /\ Same_rest t t'.
Proof.
  intros P Ho U A Sh T Op. set (w := t_w t) in *. cbn [away] in Sh, Op. pose proof (bo_px _ _ _ _ (un_base _ U)) as Br. destruct (ho_tx _ Ho k c T) as (O1 & O2). rewrite A in O2.
  destruct (con_o w c) as [u|] eqn:Eu; [|apply (ho_own _ Ho) in Eu; congruence].
  destruct (tx_of w k) as [x|] eqn:Ex; [|discriminate T]. set (p' := X.P (side_o w k) (X.setn c (X.closed u) (m_cs (o_px w))) (Some x) (q_src (m_cl (o_px w) k))).
  assert (Cs : forall d, nth_error (X.p_cs p') d = if d =? c then Some (X.closed u) else con_o w d) by (intros d; cbn [p' X.p_cs]; destruct (Nat.eqb_spec d c) as [->|N]; [exact (XF.setn_at _ _ _ _ Eu)|exact (XF.setn_off _ _ _ _ N)]).
  assert (Tx : forall j, tx_of (OWorld (o_ev w) (after (o_px w) k p') (o_or w)) j = tx_of w j) by (intros j; unfold tx_of; cbn [o_px after m_cl]; destruct (Nat.eqb_spec j k) as [->|]; [symmetry; exact Ex|reflexivity]).
  destruct (pool_gives t W k p' []) as (t' & S & Ew & _ & R); auto.
  - apply plain_body. split; [|reflexivity]. change (as_one (o_px (t_w t)) k) with (X.P (side_o w k) (m_cs (o_px w)) (tx_of w k) (q_src (m_cl (o_px w) k))). rewrite Ex. exact (X.PDrop _ _ _ _ _ _ _ _ Sh T Eu).
  - apply alone_self; [exact Br|left; cbn [p' X.p_tx]; change (q_tx (m_cl (o_px (t_w t)) k)) with (tx_of w k); now rewrite Ex|]. intros j d N Tj. cbn [p' X.p_cs]. apply XF.setn_off. intros ->. exact (N (body_single _ _ _ Br _ _ _ Tj (eq_trans (f_equal X.tx_on Ex) T))).
  - exact (still_refl _).
  - intros d. rewrite Cs. destruct (Nat.eqb_spec d c) as [->|N]; [|left; reflexivity]. right. exists u. split; [exact Eu|]. split; [reflexivity|now symmetry].
  - intros d T1 T2. cbn [p' X.p_tx] in T2. congruence.
  - apply NsNone; [exact (no_ends _ _ Tx)|]. intros i. exact (no_shut (t_w t) k p' i eq_refl).
  - exists t'. split; [exact S|]. rewrite Ew. cbn [away]. unfold side_o, con_o. cbn [o_px]. rewrite after_at. split; [exact Sh|]. cbn [after m_cs]. rewrite Cs, Nat.eqb_refl. split; [reflexivity|]. split; [now rewrite Tx|]. split; [reflexivity|exact R].
Qed.
Theorem close_tx t W k : t_ph t W <> Off -> Home t -> Under (t_l t) -> t_acc t (Dn k) = Some W -> away (t_w t) (Dn k) Back = true -> tx_of (t_w t) k <> None -> (forall c, X.tx_on (tx_of (t_w t) k) = Some c -> away (t_w t) (Up c) Front = true) ->
  exists t', Tstep t t' /\ away (t_w t') (Dn k) Back = true /\ tx_of (t_w t') k = None /\ o_or (t_w t') = o_or (t_w t) /\ Same_rest t t'.
Proof.
  intros P Ho U A Sh T Op. set (w := t_w t) in *. cbn [away] in Sh. pose proof (bo_px _ _ _ _ (un_base _ U)) as Br. destruct (tx_of w k) as [x|] eqn:Ex; [|contradiction T; reflexivity]. clear T.
  set (p' := X.P (side_o w k) (m_cs (o_px w)) None (q_src (m_cl (o_px w) k))). set (w' := OWorld (o_ev w) (after (o_px w) k p') (o_or w)).
  assert (Cl : forall c, X.tx_on (Some x) = Some c -> exists u, nth_error (m_cs (o_px w)) c = Some u /\ X.u_open u = false).
  { intros c T. specialize (Op c T). cbn [away] in Op. unfold con_o in Op. destruct (nth_error (m_cs (o_px w)) c) as [u|]; [|discriminate Op]. exists u. split; [reflexivity|]. now apply negb_true_iff in Op. }
  assert (Txk : tx_of w' k = None) by (unfold tx_of, w'; cbn [o_px]; rewrite after_at; reflexivity).
  assert (Txo : forall j, j <> k -> tx_of w' j = tx_of w j) by (intros j N; unfold tx_of, w'; cbn [o_px]; now rewrite after_off by exact N).
  assert (Nsh : forall i, ~ Shuts w w' i) by (intros i; exact (no_shut (t_w t) k p' i eq_refl)).
  assert (No : exists N, notes (t_l t) w' N /\ Forall left_note N).
  { destruct (X.tx_on (Some x)) as [c|] eqn:T.
    - eexists. split.
      + refine (NsEnd _ _ k c x _ None Ex (conj _ _) eq_refl _); [change (X.tx_on (tx_of w k) = Some c); now rewrite Ex|now rewrite Txk|]. change (l_w (t_l t)) with w.
        cbn in T. assert (F : fate_of (as_one (o_px w) k) (as_one (o_px w') k) c = match X.t_ph x with X.TDone _ _ => FDone | _ => FLeft end).
        { unfold fate_of. change (X.p_tx (as_one (o_px w) k)) with (tx_of w k). rewrite Ex. change (X.p_tx (as_one (o_px w') k)) with (tx_of w' k). rewrite Txk. change (X.p_n (as_one (o_px w) k)) with (side_o w k). rewrite Sh. destruct (X.t_ph x); reflexivity. }
        rewrite F. destruct (X.t_ph x) as [|d ca|d f co cl|d cl] eqn:Ph; try (apply WhLeft). injection T as ->. exact (WhDone _ _ _ _ cl Ph).
      + repeat constructor.
    - exists []. split; [|constructor]. apply NsNone; [|exact Nsh]. intros j c (B & B'). change (l_w (t_l t)) with w in B. destruct (Nat.eq_dec j k) as [->|N]; [rewrite Ex in B; congruence|rewrite (Txo _ N) in B'; congruence]. }
  destruct No as (N & No & Fa). destruct (pool_gives t W k p' N) as (t' & S & Ew & _ & R); auto.
  - apply plain_body. split; [|reflexivity]. change (as_one (o_px (t_w t)) k) with (X.P (side_o w k) (m_cs (o_px w)) (tx_of w k) (q_src (m_cl (o_px w) k))). rewrite Ex. exact (X.PAbort _ _ _ _ _ _ Sh Cl).
  - apply alone_self; [exact Br|right; reflexivity|reflexivity].
  - exact (still_refl _).
  - intros c T _. change (tx_of (t_w t) k) with (tx_of w k) in T. rewrite Ex in T. exact (Cl c T).
  - exists t'. split; [exact S|]. rewrite Ew. split; [cbn [away]; unfold side_o; cbn [o_px]; rewrite after_at; exact Sh|]. split; [exact Txk|]. split; [reflexivity|exact R].
Qed.
(** *** All that a client has in the proxy *)
Theorem release t W k : t_ph t W <> Off -> Home t -> Under (t_l t) -> t_acc t (Dn k) = Some W ->
  exists t', star Tstep t t' /\ away (t_w t') (Dn k) Back = true /\ tx_of (t_w t') k = None /\ o_or (t_w t') = o_or (t_w t) /\ Same_rest t t' /\ Under (t_l t').
Proof.
  intros P Ho U A.
  assert (S1 : exists a, star Tstep t a /\ away (t_w a) (Dn k) Back = true /\ o_or (t_w a) = o_or (t_w t) /\ Same_rest t a /\ Home a /\ Under (t_l a)).
  { destruct (away (t_w t) (Dn k) Back) eqn:Sh; [exists t; split; [apply star_refl|]; split; [exact Sh|]; split; [reflexivity|]; split; [split; auto|split; [exact Ho|exact U]]|]. destruct (close_dn t W k P Ho U A Sh) as (a & S & Q & _ & _ & Oa & _ & R). exists a. split; [exact (star_one _ _ _ S)|]. split; [exact Q|]. split; [exact Oa|]. split; [exact R|]. split; [exact (home_step _ _ _ _ _ _ S Ho)|].
    exact (under_life _ _ S U). }
  destruct S1 as (a & Sa & Q & Oa & R & Hoa & Ua). pose proof R as [Rp Ra _ _ _ _].
  assert (S2 : exists b, star Tstep a b /\ away (t_w b) (Dn k) Back = true /\ (forall c, X.tx_on (tx_of (t_w b) k) = Some c -> away (t_w b) (Up c) Front = true) /\ o_or (t_w b) = o_or (t_w a) /\ Same_rest a b /\ Home b /\ Under (t_l b)).
  { assert (Rf : Same_rest a a) by (split; auto). destruct (X.tx_on (tx_of (t_w a) k)) as [c|] eqn:T; [|exists a; split; [apply star_refl|]; split; [exact Q|]; split; [congruence|auto]].
    destruct (away (t_w a) (Up c) Front) eqn:Op; [exists a; split; [apply star_refl|]; split; [exact Q|]; split; [intros d; rewrite T; intros [= <-]; exact Op|auto]|].
    destruct (close_up_front a W k c) as (b & S & Q1 & Q2 & Q3 & Ob & R1); auto; [congruence|congruence|]. exists b. split; [exact (star_one _ _ _ S)|]. split; [exact Q1|]. split; [intros d; rewrite Q3, T; intros [= <-]; exact Q2|]. split; [exact Ob|]. split; [exact R1|]. split; [exact (home_step _ _ _ _ _ _ S Hoa)|].
    exact (under_life _ _ S Ua). }
  destruct S2 as (b & Sb & Q1 & Q2 & Ob & R1 & Hob & Ub). pose proof R1 as [Rp1 Ra1 _ _ _ _].
  destruct (tx_of (t_w b) k) as [x|] eqn:Ex; [|exists b; split; [exact (star_app _ _ _ _ Sa Sb)|]; split; [exact Q1|]; split; [exact Ex|]; split; [congruence|]; split; [exact (same_rest_trans _ _ _ R R1)|exact Ub]].
  destruct (close_tx b W k) as (d & S & D1 & D2 & Od & R2); auto; [congruence|congruence|congruence|rewrite Ex; exact Q2|]. exists d. split; [exact (star_app _ _ _ _ Sa (star_app _ _ _ _ Sb (star_one _ _ _ S)))|]. split; [exact D1|]. split; [exact D2|]. split; [congruence|]. split; [exact (same_rest_trans _ _ _ R (same_rest_trans _ _ _ R1 R2))|].
  exact (under_life _ _ S Ub).
Qed.
(** *** A connection to the origin that no request uses *)
Theorem close_idle t W c : t_ph t W <> Off -> Home t -> Under (t_l t) -> t_own t c = Some W -> (forall k, X.tx_on (tx_of (t_w t) k) <> Some c) -> exists t', Tstep t t' /\ away (t_w t') (Up c) Front = true /\ (forall i, back (t_w t') i = back (t_w t) i) /\ Same_rest t t'.
Proof.
  intros P Ho U O Fr. set (w := t_w t) in *. pose proof (bo_px _ _ _ _ (un_base _ U)) as Br. destruct (con_o w c) as [u|] eqn:Eu; [|apply (ho_own _ Ho) in Eu; congruence].
  set (p' := X.P (side_o w 0) (X.setn c (X.closed u) (m_cs (o_px w))) (tx_of w 0) (q_src (m_cl (o_px w) 0))).
  assert (Cs : forall d, nth_error (X.p_cs p') d = if d =? c then Some (X.closed u) else con_o w d) by (intros d; cbn [p' X.p_cs]; destruct (Nat.eqb_spec d c) as [->|N]; [exact (XF.setn_at _ _ _ _ Eu)|exact (XF.setn_off _ _ _ _ N)]).
  assert (Tx : forall j, tx_of (OWorld (o_ev w) (after (o_px w) 0 p') (o_or w)) j = tx_of w j) by (intros [|j]; reflexivity).
  destruct (pool_gives t W 0 p' []) as (t' & S & Ew & _ & R); auto.
  - apply plain_body. split; [|reflexivity]. exact (X.PIdle _ _ _ _ _ _ _ _ (Fr 0) Eu).
  - apply alone_self; [exact Br|left; reflexivity|]. intros j d _ Tj. cbn [p' X.p_cs]. apply XF.setn_off. intros ->. exact (Fr j Tj).
  - exact (still_refl _).
  - intros d. rewrite Cs. destruct (Nat.eqb_spec d c) as [->|N]; [|left; reflexivity]. right. exists u. auto.
  - intros d T1 T2. cbn [p' X.p_tx] in T2. unfold w in *. congruence.
  - apply NsNone; [exact (no_ends _ _ Tx)|]. intros i. exact (no_shut (t_w t) 0 p' i eq_refl).
  - exists t'. split; [exact S|]. rewrite Ew. split; [cbn [away]; unfold con_o; cbn [o_px after m_cs]; now rewrite Cs, Nat.eqb_refl|]. split; [intros [[|j]|d]; reflexivity|exact R].
Qed.
(** *** The side of an origin *)
Theorem close_up t W c : t_ph t W <> Off -> Home t -> Under (t_l t) -> t_acc t (Up c) = Some W -> con_o (t_w t) c <> None -> away (t_w t) (Up c) Back = false ->
  exists t', Tstep t t' /\ away (t_w t') (Up c) Back = true /\ wrote (t_w t') (Up c) Back = wrote (t_w t) (Up c) Back /\ t_w t' = OWorld (o_ev (t_w t)) (o_px (t_w t)) (put c (shut_now (o_or (t_w t) c)) (o_or (t_w t))) /\ Same_rest t t'.
Proof.
  intros P Ho U A Ne Sh. set (l := t_l t) in *. set (w := t_w t) in *. cbn [away] in Sh. destruct (con_o w c) as [u|] eqn:Eu; [|contradiction Ne; reflexivity]. set (n := o_or w c) in *. set (w' := OWorld (o_ev w) (o_px w) (put c (shut_now n) (o_or w))).
  assert (Or : forall d, o_or w' d = if d =? c then shut_now n else o_or w d) by (intros d; cbn [w' o_or]; destruct (Nat.eqb_spec d c) as [->|N]; [apply put_at|now apply put_off]).
  assert (Sm : forall i s, took w' i s = took w i s /\ wrote w' i s = wrote w i s).
  { intros i s. destruct i as [j|d], s; cbn [took wrote]; rewrite ?Or; auto. destruct (Nat.eqb_spec d c) as [->|]; [rewrite shut_reads|]; auto. }
  assert (Gone : forall i, D.k_gone (D.s_ctl (back w' i)) = D.k_gone (D.s_ctl (back w i)) /\ D.s_cur (back w' i) = D.s_cur (back w i) /\ D.s_resp (back w' i) = D.s_resp (back w i)).
  { intros [j|d]; cbn [back]; rewrite ?Or; auto. destruct (Nat.eqb_spec d c) as [->|]; auto. }
  assert (S : Step w w').
  { apply (OwOrigin _ _ _ _ w c u (shut_now n) Eu).
    - apply NB.BOld; [apply NgxRefuse.WBase, NgxOrigin.OSide; exact (shut_side _ _ Sh)|]. intros o e x _ _ _ Q. apply (f_equal (@List.length _)) in Q. rewrite length_app in Q. cbn in Q. change (D.s_resp (shut_now n)) with (D.s_resp n) in Q. unfold n in Q. lia.
    - exists (X.u_wire u). split; [apply starts_refl|]. split; [exact (bo_sent _ _ _ _ (un_base _ U) c u Eu)|]. rewrite shut_reads. pose proof (un_lined _ U (Up c) Back) as Q. cbn [took wrote other] in Q. change (l_w l) with w in Q. rewrite Eu in Q. fold n in Q. lia. }
  assert (La : Lawful l w') by (apply quiet_lawful; [exact (un_fit _ U)|exact Sm|reflexivity|intros i; apply Gone|left; reflexivity|reflexivity]).
  assert (No : notes l w' [NtShut (Up c) ReOther]) by (apply NsShut; [exact (no_ends _ _ (fun k => eq_refl))|split; [exact Sh|cbn [back]; rewrite Or, Nat.eqb_refl; reflexivity]|exact Logic.I]).
  pose proof (LsDo _ _ _ _ l w' _ S La No) as Ls. destruct (gives_step t W _ P Ho Ls) as (t' & St & El & Ep & Ea & En & _ & Eo).
  - split; cbn [l_w l_sent l_saw l_log].
    + intros i s. destruct i as [j|d], s; try (left; reflexivity). destruct (Nat.eq_dec d c) as [->|N]; [right|left; cbn [same_end]; rewrite Or; destruct (Nat.eqb_spec d c); [contradiction|reflexivity]].
      split; [exact A|]. split; [apply Sm|]. split; [apply Sm|]. cbn [away]. rewrite Or, Nat.eqb_refl. reflexivity.
    + left. reflexivity.
    + intros j d E. destruct (no_ends w w' (fun k => eq_refl) _ _ E).
    + intros i. destruct (Gone i) as (_ & X1 & X2). auto.
    + split; [|reflexivity]. intros j. left. apply calls_same; [exact (un_sent _ U)|intros i s; apply Sm|reflexivity].
    + exists [NtShut (Up c) ReOther]. split; [reflexivity|]. repeat constructor.
  - exists t'. split; [exact St|]. unfold t_w. rewrite El. cbn [l_w]. split; [cbn [away]; rewrite Or, Nat.eqb_refl; reflexivity|]. split; [apply Sm|]. split; [reflexivity|]. split; auto; now rewrite El.
Qed.

(** ** No connection is forgotten *)
Theorem no_leak t c W : Tidy t -> t_own t c = Some W -> alive (t_ph t W) = true -> quit (t_w t) (Up c) Front = false -> user (t_w t) c = None ->
  exists e, t_ent t (Slot (Up c) Front false) = Some e /\ e_kind e = KIdle /\ e_due e = e_set e + 60 * 1000 /\ e_set e <= t_clk t W.
Proof.
  intros T O Al Op Us. pose proof (td_right _ T (Slot (Up c) Front false)) as R. unfold Right, has, clk_at, qowner, owner in R. cbn [q_i q_s at_end] in R. rewrite O, Al in R. unfold kind_of, up_kind in R. cbn [q_i q_s q_wr] in R. change (l_w (t_l t)) with (t_w t) in R. rewrite Op, Us in R.
  destruct (con_o (t_w t) c) eqn:Ec; [|apply (ho_own _ T) in Ec; congruence]. destruct (t_ent t (Slot (Up c) Front false)) as [e|]; [|discriminate R]. destruct R as (K & So1 & _ & _ & So2). injection K as K. symmetry in K. exists e. rewrite K in So2. split; [reflexivity|]. split; [exact K|]. split; [exact (So2 eq_refl)|exact So1].
Qed.
End WORLD.
