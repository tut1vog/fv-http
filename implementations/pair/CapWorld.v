(** * DELTA-O93 (file CapWorld): for how long, and how often, a connection is used

    [LifeWorld.thist] has workers, a clock and timers.  Beside it nginx counts
    and compares: it keeps a connection only below a number of requests and an
    age, and it reads what it will not use only for a limited time in all.  Here
    these limits are put beside the steps; no step is added and none is changed
    ([cap_under]), so each limit only takes executions away.

    Of the source four records are kept, and nothing else:
    - [r_born i s]: c->start_time, the clock of the worker at the end [s] of
      connection [i] when it accepted or opened it;
    - [r_last i]: r->lingering_time, in whole seconds: when the reading of what is
      not used is to stop.  It is set when that reading begins behind the
      response and is not moved by what the client sends;
    - [r_ok i]: what ngx_http_update_location_config found when the head of the
      request on [i] was there: it may stay open;
    - c->requests is no record of its own: toward a client it is [reqs], toward
      the origin [asked_on], both read from the state.

    The rules ([Within]):
    - [wi_says]: the head of a response says that the connection is kept only if
      the request was not the last one allowed, and the connection not too old,
      when the head of the request was there ([r_ok]).  The source lowers
      r->keepalive at that moment; the layers below raise it there and can lower
      it in any later step, so here it is lowered at the latest before the head
      of the response is made.  Nothing reads the flag in between;
    - [wi_back]: when an attempt is over, its connection goes to the cache only if
      it is below the same two limits (ngx_http_upstream_free_keepalive_peer), and
      if there is room: nginx closes another one first;
    - [wi_read]: nothing more is read to be thrown away once the time is used up;
    - [wi_wait]: the timer of that reading is the shorter of 5 s and the rest.

    The limits are parameters ([caps]); [dcaps] are the defaults.  [ph]: where
    within a second the clock of the worker stands when the system's second
    begins; ngx_time counts whole seconds, ngx_current_msec does not.  Nothing is
    assumed of [ph], but that the two clocks go alike.

    Read by hand from nginx 1.31.10 (docs/delta-o93.md has the lines).

    - [cap_under]: each execution is one of [thist];
    - [fact_all]: what holds of the counts, ages and times in each state.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine TcpWorld TcpFacts LifeWorld LifeTime LifeEnd.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** The limits *)
Record caps := Caps { cp_req : nat; cp_ms : nat; cu_req : nat; cu_ms : nat; cu_room : nat; c_drain : nat }.
(** keepalive_requests 1000, keepalive_time 1h, for clients and in an upstream;
    the cache of an upstream: 32; lingering_time 30s. *)
Definition dcaps : caps := Caps 1000 (3600 * 1000) 1000 (3600 * 1000) 32 30.

(** ** What is counted *)
Definition is_kept (e : D.oct_ev) : bool := match e with D.Kept _ => true | _ => false end.
Definition kepts (n : D.st) : nat := len (filter is_kept (D.s_octs n)).
(** c->requests toward a client: the requests that were begun. *)
Definition reqs (n : D.st) : nat := kepts n + match D.s_cur n with Some _ => 1 | None => 0 end.
Lemma kepts_app F G : len (filter is_kept (F ++ G)) = len (filter is_kept F) + len (filter is_kept G). Proof. now rewrite filter_app, length_app. Qed.
Lemma kepts_came a b : len (filter is_kept (D.came a b)) = 0. Proof. unfold D.came. destruct (a <? b)%Z; reflexivity. Qed.
Lemma kepts_took n h a b : len (filter is_kept (D.took n h a b)) = 0. Proof. unfold D.took. destruct (a <? b)%Z; reflexivity. Qed.

(** One step toward a client, for the count and for what the object says. *)
Inductive deed (n n' : D.st) : Prop :=
| DeSame : D.s_cur n' = None -> D.s_cur n = None -> kepts n' = kepts n -> deed n n'
| DeNew o : D.s_cur n = None -> D.s_cur n' = Some o -> D.o_hand o = false -> D.o_keep o = false -> D.s_shut n' = false -> kepts n' = kepts n -> deed n n'
| DeOn o o' : D.s_cur n = Some o -> D.s_cur n' = Some o' -> (D.o_hand o = true -> D.o_hand o' = true) -> (D.o_keep o = D.o_keep o' \/ D.o_keep o' = false \/ (D.o_hand o = false /\ D.o_hand o' = true)) -> kepts n' = kepts n -> deed n n'
| DeKept o : D.s_cur n = Some o -> D.o_sent o = true -> D.o_keep o = true -> D.s_cur n' = None -> D.s_shut n' = false -> kepts n' = S (kepts n) -> deed n n'.
Ltac kcount := unfold kepts; cbn [D.s_octs]; rewrite ?kepts_app, ?kepts_came, ?kepts_took; cbn; lia.
Lemma deed_side cd n n' : D.side cd n n' -> deed n n'.
Proof.
  intros S. destruct S; subst; try (eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount]; fail); try (eapply DeKept; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|kcount]; fail).
  - eapply DeNew; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|kcount].
  - destruct cur as [o|]; [eapply DeOn; [reflexivity|reflexivity|auto|auto|kcount]|apply DeSame; [reflexivity|reflexivity|kcount]].
Qed.
Lemma deed_client cd n n' : NB.client cd n n' -> deed n n'.
Proof.
  intros [S|S|Sa|S|a b (o & E & _) Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->].
  - exact (deed_side _ _ _ S).
  - destruct S; subst; try (eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount]; fail). eapply DeKept; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|kcount].
  - destruct Sa as [(o & o' & E & E' & Sc) _ _ _ _ _ Oc]. destruct Sc as (_ & Hh & _ & _ & _ & _ & Kp). eapply DeOn; [exact E|exact E'|congruence|destruct (D.o_keep o) eqn:K; [destruct (D.o_keep o'); auto|right; left; exact (Kp eq_refl)]|unfold kepts; now rewrite Oc].
  - destruct S; subst; (eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount]).
  - eapply DeOn; [exact E|exact E|auto|auto|kcount].
  - eapply DeOn; [reflexivity|reflexivity|cbn; auto|cbn; auto|kcount].
Qed.

(** Between two requests. *)
Definition Rested (n : D.st) : Prop := D.s_cur n = None -> D.s_ctl n = D.c0 /\ (0 < kepts n -> D.s_next n <> None).
Lemma rested_side cd n n' : D.side cd n n' -> Rested n -> Rested n'.
Proof.
  intros S R. destruct S; subst; intros Q; cbn [D.s_cur D.s_next D.s_ctl] in *; try discriminate Q; try (split; [reflexivity|discriminate]).
  destruct (R Q) as (A & B). split; [exact A|]. cbn [D.s_next] in B. intros L. apply B. revert L. unfold kepts. cbn [D.s_octs]. rewrite kepts_app. cbn. lia.
Qed.
Lemma rested_client cd n n' : NB.client cd n n' -> Rested n -> Rested n'.
Proof.
  intros [S|S|[(o & o' & _ & E & _) _ _ _ _ _ _]|S|a b (o & E & _) Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->] R Q.
  - exact (rested_side _ _ _ S R Q).
  - destruct S; subst; cbn [D.s_cur D.s_next D.s_ctl] in *; try discriminate Q. split; [reflexivity|discriminate].
  - congruence.
  - destruct S; discriminate Q.
  - cbn in Q. congruence.
  - discriminate Q.
Qed.

(** One step on the connections to the origin. *)
Definition asks (w : oworld) (c : nat) : nat := asked_on (m_cs (o_px w)) c.
Definition Open (w : oworld) (c : nat) : Prop := exists u, con_o w c = Some u /\ X.u_open u = true.
Definition Free (w : oworld) (c : nat) : Prop := Open w c /\ forall k, X.tx_on (tx_of w k) <> Some c.
Lemma open_quit w c : Open w c -> quit w (Up c) Front = false. Proof. intros (u & E & O). cbn. now rewrite E, O. Qed.
Inductive lent_step (w w' : oworld) (c : nat) : Prop :=
| LnSame : asks w' c = asks w c -> (Free w' c -> Free w c \/ exists k, Ends w w' k c) -> (forall k, X.tx_on (tx_of w' k) = Some c -> X.tx_on (tx_of w k) = Some c) -> lent_step w w' c
| LnTake : asks w' c = S (asks w c) -> (con_o w c = None \/ Free w c) -> ~ Free w' c -> (exists k, X.tx_on (tx_of w k) = None /\ X.tx_on (tx_of w' k) = Some c) -> lent_step w w' c.

Section POOL.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Lemma lent_refl w c : lent_step w w c. Proof. apply LnSame; auto. Qed.
Theorem lent_all w w' c : Step w w' -> lent_step w w' c.
Proof.
  intros [k e ev _ _ _ _|k p' S Al _ _|d u o' _ _ _]; [apply LnSame; [reflexivity|intros F; left; exact F|intros j F; exact F]| |apply LnSame; [reflexivity|intros F; left; exact F|intros j F; exact F]]. pose proof (pbody_deal _ _ _ _ S) as De.
  set (v1 := OWorld (o_ev w) (after (o_px w) k p') (o_or w)).
  assert (Tk : tx_of v1 k = X.p_tx p') by (unfold tx_of; cbn [v1 o_px]; rewrite after_at; reflexivity). assert (To : forall j, j <> k -> tx_of v1 j = tx_of w j) by (intros j N; unfold tx_of; cbn [v1 o_px]; now rewrite after_off by exact N).
  assert (Cn : con_o v1 c = nth_error (X.p_cs p') c) by reflexivity. assert (As : asks v1 c = asked_on (X.p_cs p') c) by reflexivity.
  assert (Gg : forall d u v, Goes (as_one (o_px w) k) p' d u v -> asks v1 c = asks w c).
  { intros d u v [A B El At]. cbn [as_one X.p_cs] in *. rewrite As. unfold asks, asked_on. destruct (Nat.eq_dec c d) as [->|N]; [now rewrite A, B, At|now rewrite (El _ N)]. }
  (* the client keeps what it has, and nobody else changes *)
  assert (Kp : X.tx_on (X.p_tx p') = X.tx_on (tx_of w k) -> (forall j, X.tx_on (tx_of v1 j) <> Some c) -> forall j, X.tx_on (tx_of w j) <> Some c).
  { intros T F j. specialize (F j). destruct (Nat.eq_dec j k) as [->|N]; [rewrite Tk in F; congruence|now rewrite To in F by exact N]. }
  assert (Op : forall d u v, Goes (as_one (o_px w) k) p' d u v -> c <> d -> Open v1 c -> Open w c).
  { intros d u v [A B El At] N (x & E & O). exists x. split; [|exact O]. rewrite Cn, (El _ N) in E. exact E. }
  assert (Hd : X.tx_on (X.p_tx p') = X.tx_on (tx_of w k) -> forall j, X.tx_on (tx_of v1 j) = Some c -> X.tx_on (tx_of w j) = Some c).
  { intros T j E. destruct (Nat.eq_dec j k) as [->|N]; [rewrite Tk in E; congruence|now rewrite To in E by exact N]. }
  destruct De as [(T & _ & Z)|[(d & v & T & _ & T' & _ & V & _ & El & No & Was)|[(d & u & v & T & T' & G & _)|(d & u & Nt & T & _ & G)]]]; cbn [as_one X.p_cs X.p_tx] in *.
  - destruct Z as [E|(d & u & v & Td & G)].
    + apply LnSame; [unfold asks at 1; cbn [v1 o_px after m_cs]; rewrite E; reflexivity| |exact (Hd T)]. intros ((x & Ex & O) & F). left. split; [exists x; split; [rewrite Cn, E in Ex; exact Ex|exact O]|exact (Kp T F)].
    + apply LnSame; [exact (Gg _ _ _ G)| |exact (Hd T)]. intros (O & F). left. split; [|exact (Kp T F)]. destruct (Nat.eq_dec c d) as [->|N]; [|exact (Op _ _ _ G N O)]. exfalso. apply (F k). rewrite Tk, T. exact Td.
  - destruct (Nat.eq_dec c d) as [->|N].
    + apply LnTake; [rewrite As; unfold asks; rewrite !asked_len, No, length_app; cbn; lia| |intros (_ & F); apply (F k); rewrite Tk; exact T'|exists k; split; [exact T|rewrite Tk; exact T']].
      destruct Was as [W|(u & W & O & _)]; [left; exact W|right]. split; [exists u; auto|]. intros j Ej. destruct (Nat.eq_dec j k) as [->|Nj]; [unfold tx_of in Ej; congruence|]. exact (proj2 (Al j d Nj Ej) T').
    + apply LnSame; [rewrite As; unfold asks, asked_on; now rewrite (El _ N)| |intros j E; destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite Tk, T' in E; congruence|now rewrite To in E by exact Nj]]. intros ((x & Ex & O) & F). left. split; [exists x; split; [rewrite Cn, (El _ N) in Ex; exact Ex|exact O]|].
      intros j Ej. destruct (Nat.eq_dec j k) as [->|Nj]; [unfold tx_of in Ej; congruence|]. apply (F j). now rewrite To by exact Nj.
  - apply LnSame; [exact (Gg _ _ _ G)| |intros j E; destruct (Nat.eq_dec j k) as [->|Nj]; [rewrite Tk, T' in E; discriminate E|now rewrite To in E by exact Nj]]. intros (O & F). destruct (Nat.eq_dec c d) as [->|N]; [right; exists k; split; [exact T|rewrite Tk; exact T']|]. left. split; [exact (Op _ _ _ G N O)|].
    intros j Ej. destruct (Nat.eq_dec j k) as [->|Nj]; [unfold tx_of in Ej; congruence|]. apply (F j). now rewrite To by exact Nj.
  - apply LnSame; [exact (Gg _ _ _ G)| |exact (Hd ltac:(now rewrite T))]. intros (O & F). left. destruct (Nat.eq_dec c d) as [->|N]; [exfalso; destruct O as (x & Ex & O); rewrite Cn, (gs_is _ _ _ _ _ G) in Ex; injection Ex as <-; discriminate O|]. split; [exact (Op _ _ _ G N O)|]. apply Kp; [now rewrite T|exact F].
Qed.
End POOL.

(** ** What is read only to be thrown away *)
(** Behind the response: [Some true], the lingering close; [Some false], the
    rest of a body, or what follows a request that was refused. *)
Definition throws (n : D.st) : option bool := if D.s_shut n then None else if D.k_ling (D.s_ctl n) then Some true else if D.k_resp (D.s_ctl n) then None
  else if D.k_disc (D.s_ctl n) || match D.s_cur n with Some o => negb (D.o_hand o) && D.o_sent o | None => false end then Some false else None.
Definition drains (k : tkind) : bool := match k with KDrain | KLinger => true | _ => false end.
Lemma drains_throw n k : side_read n = Some k -> drains k = true -> throws n = Some (tkind_eqb k KLinger).
Proof.
  unfold side_read, throws. destruct (D.s_shut n); [discriminate|]. destruct (D.k_ling (D.s_ctl n)); [intros [= <-]; reflexivity|]. destruct (D.k_read (D.s_ctl n)); [intros [= <-]; discriminate|].
  destruct (D.k_disc (D.s_ctl n)), (D.k_resp (D.s_ctl n)); cbn [andb negb orb]; try (intros [= <-]; reflexivity); destruct (D.s_cur n) as [o|]; try (destruct (D.o_hand o || D.o_sent o)); try discriminate; try (destruct (D.s_next n)); intros [= <-]; discriminate.
Qed.

(** ** The state, and the rules *)
Record cworld := CW { r_t : tworld; r_born : conn -> endp -> option nat; r_last : conn -> option nat; r_ok : conn -> bool }.
Definition rs (i : conn) : slot := Slot i Back false.
Definition parked (t : tworld) (W : wid) (c : nat) : bool := match con_o (t_w t) c, t_own t c, user (t_w t) c with Some u, Some V, None => X.u_open u && wid_eqb V W | _, _, _ => false end.
(** What is in the cache of a worker. *)
Definition parks (t : tworld) (W : wid) : list nat := filter (parked t W) (seq 0 (len (m_cs (o_px (t_w t))))).

Section CAPS.
Variables (ca : caps) (ph : nat).
Definition sec (x : nat) : nat := (x + ph) / 1000.
Definition rest (clk x : nat) : nat := Nat.min (hi KLinger) ((x - sec clk) * 1000).
Definition born_next (c : cworld) (t' : tworld) (i : conn) (s : endp) : option nat := match r_born c i s with Some b => Some b | None => match owner t' i s with Some W => Some (t_clk t' W) | None => None end end.
(** When the reading passes into the lingering close, the time may begin anew:
    it does so in the source if the rest of the body came to its end. *)
Definition last_next (c : cworld) (t' : tworld) (i : conn) : option nat := match throws (back (t_w t') i) with
  | None => None
  | Some b => let new := Some (sec (clk_at t' (rs i)) + c_drain ca) in
    match throws (back (t_w (r_t c)) i) with Some b' => if Bool.eqb b b' then r_last c i else new | None => new end end.
Definition young (c : cworld) (i : conn) : bool := (reqs (back (t_w (r_t c)) i) <? cp_req ca) && match r_born c i Back with Some b => clk_at (r_t c) (rs i) <=? b + cp_ms ca | None => false end.
Definition ok_next (c : cworld) (t' : tworld) (i : conn) : bool := match D.s_cur (back (t_w (r_t c)) i), D.s_cur (back (t_w t') i) with
  | Some o, Some o' => if D.o_hand o' then (if D.o_hand o then r_ok c i else young c i) else false | _, _ => false end.
Definition next (c : cworld) (t' : tworld) : cworld := CW t' (born_next c t') (last_next c t') (ok_next c t').
Record Within (c : cworld) (t' : tworld) : Prop := mkWithin {
  wi_says : forall i o o', D.s_cur (back (t_w (r_t c)) i) = Some o -> D.s_cur (back (t_w t') i) = Some o' -> D.o_sent o = false \/ D.o_hand o = false -> D.o_sent o' = true -> D.o_keep o' = true -> ok_next c t' i = true;
  wi_back : forall k d, Ends (t_w (r_t c)) (t_w t') k d -> quit (t_w t') (Up d) Front = false ->
    asks (t_w (r_t c)) d < cu_req ca /\ exists W b, t_own (r_t c) d = Some W /\ r_born c (Up d) Front = Some b /\ t_clk (r_t c) W <= b + cu_ms ca /\ len (parks (r_t c) W) < cu_room ca;
  wi_read : forall i x, r_last c i = Some x -> took (t_w t') i Back <> took (t_w (r_t c)) i Back -> sec (clk_at (r_t c) (rs i)) < x;
  wi_wait : forall i x e, last_next c t' i = Some x -> t_ent t' (rs i) = Some e -> drains (e_kind e) = true -> t_ent (r_t c) (rs i) = Some e \/
    (sec (clk_at t' (rs i)) < x /\ e_due e = put_due (clk_at t' (rs i)) (t_ent (r_t c) (rs i)) (e_kind e) (rest (clk_at t' (rs i)) x)) }.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Lstep := (lstep rd cd1 cd2 hostv).
Local Abbreviation Tstep := (tstep rd cd1 cd2 hostv).
Local Abbreviation Thist := (thist rd cd1 cd2 hostv).
Inductive cstep (c : cworld) : cworld -> Prop := CsStep t' : Tstep (r_t c) t' -> Within c t' -> cstep c (next c t').
Record cstart (c : cworld) : Prop := mkCstart { cs_t : tstart (r_t c); cs_born : forall i s, r_born c i s = None; cs_last : forall i, r_last c i = None; cs_ok : forall i, r_ok c i = false }.
Definition chist : (nat -> cworld) -> nat -> Prop := Hist.Hist cstart cstep.

(** ** The same executions *)
Theorem cap_under h M : chist h M -> Thist (fun n => r_t (h n)) M.
Proof. intros [I S]. split; [exact (cs_t _ I)|]. intros n L. destruct (S n L) as [t' T _]. exact T. Qed.

(** ** One step of the layer below *)
Lemma t_or_l t t' : Tstep t t' -> t_l t' = t_l t \/ Lstep (t_l t) (t_l t').
Proof. intros S. destruct S; cbn; auto. Qed.
Lemma t_or_w t t' : Tstep t t' -> t_w t' = t_w t \/ pstep_o rd cd1 cd2 hostv (t_w t) (t_w t').
Proof. intros S. unfold t_w. destruct (t_or_l _ _ S) as [->|L]; [auto|]. destruct (line_silent _ _ _ _ _ _ L) as [->|(_ & _ & _ & Q)]; auto. Qed.
Lemma t_lent t t' c : Tstep t t' -> lent_step (t_w t) (t_w t') c.
Proof. intros S. destruct (t_or_w _ _ S) as [->|Q]; [apply lent_refl|exact (lent_all _ _ _ _ _ _ c Q)]. Qed.
Lemma t_side t t' i : Tstep t t' -> back (t_w t') i = back (t_w t) i \/ exists cd, NB.client cd (back (t_w t) i) (back (t_w t') i).
Proof.
  intros S. destruct (t_or_w _ _ S) as [->|Q]; [auto|]. destruct Q as [k e ev _ _ _ _|k p' B _ _ _|c u o' _ B _]; [auto| |]; destruct i as [j|d]; cbn [back]; auto; unfold side_o; cbn [o_px o_or].
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; auto]. rewrite after_at. cbn [q_n]. destruct (side_client cd1 hostv _ k p' B) as [->|C]; eauto.
  - destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; right; eexists; exact (NB.body_client _ _ _ B)|rewrite put_off by exact N; auto].
Qed.
Lemma t_deed t t' i : Tstep t t' -> back (t_w t') i = back (t_w t) i \/ deed (back (t_w t) i) (back (t_w t') i).
Proof. intros S. destruct (t_side _ _ i S) as [->|(cd & C)]; [auto|right; exact (deed_client _ _ _ C)]. Qed.
Lemma t_owner t t' i s W : Tstep t t' -> owner t i s = Some W -> owner t' i s = Some W.
Proof.
  intros S. destruct i as [k|c], s; cbn; try (exact (fun A => A)); try (apply (acc_stays _ _ _ _ _ _ _ _ S)). intros O. destruct S as [| ? ? ? ? t1 | | ? ? ? t1 | | | ? ? t1 | | |]; try unfold t1; cbn [t_own]; auto. unfold own_next. now rewrite O.
Qed.
Lemma t_clock t t' W : Tidy t -> Tstep t t' -> t_clk t W <= t_clk t' W.
Proof. intros T S. pose proof (td_clk _ T W). destruct S as [| |V P| | | | | |V P N|]; cbn; auto; (destruct (wid_dec W V) as [->|Ne]; [rewrite set_w_at; auto|rewrite set_w_off by exact Ne; auto]). Qed.
Lemma t_last t t' : Tstep t t' -> Last_user (t_w t) -> Last_user (t_w t').
Proof. intros S L. destruct (t_or_w _ _ S) as [->|Q]; [exact L|exact (last_step _ _ _ _ _ _ Q L)]. Qed.
Lemma t_clk_at t t' i W : Tidy t -> Tstep t t' -> owner t i Back = Some W -> clk_at t (rs i) <= clk_at t' (rs i).
Proof. intros T S O. unfold clk_at, qowner. cbn [rs q_i q_s]. rewrite O, (t_owner _ _ _ _ _ S O). exact (t_clock _ _ W T S). Qed.

(** ** What is in the cache *)
Lemma parked_is t W c : Last_user (t_w t) -> parked t W c = true <-> Free (t_w t) c /\ t_own t c = Some W.
Proof.
  intros L. unfold parked. split.
  - destruct (con_o (t_w t) c) as [u|] eqn:E; [|discriminate]. destruct (t_own t c) as [V|]; [|discriminate]. destruct (user (t_w t) c) eqn:U; [discriminate|]. rewrite andb_true_iff, wid_is. intros (O & ->). split; [|reflexivity]. split; [exists u; auto|]. intros k T. rewrite (user_has _ _ _ L T) in U. discriminate U.
  - intros (((u & E & O) & F) & ->). rewrite E. destruct (user (t_w t) c) as [k|] eqn:U; [destruct (F k (user_is _ _ _ U))|]. rewrite O. apply wid_is. reflexivity.
Qed.
Lemma parks_in t W c : Last_user (t_w t) -> In c (parks t W) <-> Free (t_w t) c /\ t_own t c = Some W.
Proof.
  clear. intros L. unfold parks. rewrite filter_In, (parked_is _ _ _ L), in_seq. split; [tauto|]. intros (F & O). split; [|auto]. destruct F as ((u & E & _) & _). split; [lia|]. cbn. apply nth_error_Some. unfold con_o in E. congruence.
Qed.
Lemma parks_nd t W : NoDup (parks t W). Proof. apply NoDup_filter, seq_NoDup. Qed.

(** ** What holds in each state *)
Definition Counted (ok : bool) (n : D.st) : Prop := kepts n < cp_req ca /\ forall o, D.s_cur n = Some o -> (D.o_hand o = false -> D.o_keep o = false) /\ (D.o_sent o = true -> D.o_keep o = true -> ok = true) /\ (ok = true -> S (kepts n) < cp_req ca).
Record Fact (c : cworld) : Prop := mkFact {
  fa_tidy :> Tidy (r_t c); fa_user : Last_user (t_w (r_t c));
  fa_born : forall i s W, owner (r_t c) i s = Some W -> exists b, r_born c i s = Some b /\ b <= t_clk (r_t c) W;
  fa_none : forall i s, owner (r_t c) i s = None -> r_born c i s = None;
  fa_dn : forall i, Counted (r_ok c i) (back (t_w (r_t c)) i); fa_rest : forall i, Rested (back (t_w (r_t c)) i);
  fa_up : forall d, asks (t_w (r_t c)) d <= cu_req ca /\ (Free (t_w (r_t c)) d -> asks (t_w (r_t c)) d < cu_req ca);
  fa_room : forall W, len (parks (r_t c) W) <= cu_room ca;
  fa_last : forall i, match throws (back (t_w (r_t c)) i) with None => r_last c i = None | Some _ => exists x, r_last c i = Some x /\ forall e, t_ent (r_t c) (rs i) = Some e -> drains (e_kind e) = true -> e_due e + ph < 1000 * (x + 1) + lazy_ms end }.
Lemma sec_le a b : a <= b -> sec a <= sec b. Proof. intros L. apply Nat.Div0.div_le_mono. lia. Qed.
Lemma sec_up a : a + ph < 1000 * (sec a + 1). Proof. clear. unfold sec. pose proof (Nat.div_mod_eq (a + ph) 1000). pose proof (Nat.mod_upper_bound (a + ph) 1000 ltac:(lia)). lia. Qed.
Lemma sec_down a : 1000 * sec a <= a + ph. Proof. unfold sec. apply Nat.Div0.mul_div_le. Qed.
Hypotheses (One : 0 < cp_req ca) (Two : 0 < cu_req ca).
Lemma counted0 ok : Counted ok D.s0. Proof. split; [exact One|discriminate]. Qed.
Lemma fact_start c : cstart c -> Fact c.
Proof.
  intros [T B L _]. pose proof (tidy_start rd _ T) as Td. destruct T as [[[E1 E2 E3] _ _ _ _ _] N C P A O E]. assert (Bk : forall i, back (t_w (r_t c)) i = D.s0) by (intros [k|d]; cbn [back]; unfold side_o, t_w; rewrite ?E2, ?E3; reflexivity).
  split; [exact Td|apply last_start; split; assumption| |intros; apply B| | | | |].
  - intros i s W Q. destruct i as [k|d], s; cbn in Q; rewrite ?A, ?O in Q; discriminate Q.
  - intros i. rewrite Bk. exact (counted0 _).
  - intros i. rewrite Bk. split; [reflexivity|cbn; lia].
  - intros d. unfold asks, t_w. rewrite E2. unfold asked_on. replace (nth_error (m_cs m0) d) with (@None X.uconn) by (destruct d; reflexivity). split; intros; [lia|exact Two].
  - intros W. unfold parks, t_w. rewrite E2. cbn. lia.
  - intros i. rewrite Bk. apply L.
Qed.
Lemma counted_step c t' i : Within c t' -> Counted (r_ok c i) (back (t_w (r_t c)) i) -> deed (back (t_w (r_t c)) i) (back (t_w t') i) -> Counted (ok_next c t' i) (back (t_w t') i).
Proof.
  clear rd cd1 cd2 hostv.
  intros R (K & F) De. pose proof (wi_says _ _ R i) as Sa. unfold ok_next in *. destruct De as [E E' Q|o E E' Ha Kp _ Q|o o' E E' Ha Kp Q|o E Se Kp E' _ Q]; unfold Counted; rewrite Q; rewrite E, E' in Sa; rewrite ?E, ?E'.
  - split; [exact K|discriminate].
  - split; [exact K|]. intros x [= <-]. split; [auto|]. split; [congruence|discriminate].
  - destruct (F o E) as (F1 & F2 & F3). split; [exact K|]. intros x [= <-]. split; [|split].
    + intros H. destruct Kp as [Kp|[Kp|(_ & Kp)]]; [|exact Kp|congruence]. destruct (D.o_hand o) eqn:Ho; [rewrite Ha in H by reflexivity; discriminate H|]. rewrite <- Kp. auto.
    + intros S1 K1. specialize (Sa o o' eq_refl eq_refl). destruct (D.o_sent o) eqn:So; [|auto]. destruct (D.o_hand o) eqn:Ho; [|auto]. rewrite Ha by reflexivity. apply F2; [reflexivity|]. destruct Kp as [Kp|[Kp|(H0 & _)]]; congruence.
    + destruct (D.o_hand o'); [|discriminate]. destruct (D.o_hand o); [exact F3|]. unfold young, reqs. rewrite E, andb_true_iff, Nat.ltb_lt. intros (L & _). lia.
  - destruct (F o E) as (_ & F2 & F3). split; [exact (F3 (F2 Se Kp))|discriminate].
Qed.
Lemma ends_one t t' j k c d : Tstep t t' -> Ends (t_w t) (t_w t') j c -> Ends (t_w t) (t_w t') k d -> c = d.
Proof.
  intros S (A & B) (A' & B'). destruct (t_or_w _ _ S) as [E|Q]; [rewrite E in B; congruence|]. destruct Q as [i e ev _ _ _ _|i p' _ _ _ _|i u o' _ _ _]; unfold tx_of in *; cbn [o_px] in *; try congruence.
  assert (j = i) as -> by (destruct (Nat.eq_dec j i) as [|N]; [assumption|rewrite after_off in B by exact N; congruence]). assert (k = i) as -> by (destruct (Nat.eq_dec k i) as [|N]; [assumption|rewrite after_off in B' by exact N; congruence]). congruence.
Qed.
Lemma parks_step c t' W : Tidy (r_t c) -> Tstep (r_t c) t' -> Within c t' -> Last_user (t_w (r_t c)) -> len (parks (r_t c) W) <= cu_room ca -> len (parks t' W) <= cu_room ca.
Proof.
  intros T S R L Le. set (t := r_t c) in *. pose proof (t_last _ _ S L) as L'.
  pose proof (td_home _ T) as Ho.
  assert (Was : forall d, In d (parks t' W) -> t_own t d = Some W /\ (In d (parks t W) \/ exists k, Ends (t_w t) (t_w t') k d)).
  { intros d I. apply (parks_in _ _ _ L') in I as (F & O). assert (Back_ : t_own t d <> None -> t_own t d = Some W).
    { intros N. destruct (t_own t d) as [V|] eqn:Od; [|contradiction N; reflexivity]. pose proof (t_owner t t' (Up d) Front V S Od) as Z. cbn in Z. congruence. }
    destruct (t_lent _ _ d S) as [_ Q _|_ _ Q _]; [|contradiction]. destruct (Q F) as [Fr|(k & E)].
    - assert (Od : t_own t d = Some W). { apply Back_. intros N. apply (ho_own _ Ho) in N. destruct Fr as ((u & E & _) & _). congruence. }
      split; [exact Od|left; apply (parks_in _ _ _ L); auto].
    - split; [apply Back_, (ho_tx _ Ho k d (proj1 E))|eauto]. }
  destruct (Forall_dec (fun d => In d (parks t W)) (fun d => in_dec Nat.eq_dec d _) (parks t' W)) as [A|A].
  - rewrite Forall_forall in A. refine (Nat.le_trans _ _ _ (NoDup_incl_length (parks_nd t' W) A) Le).
  - apply neg_Forall_Exists_neg in A; [|intros d; apply in_dec, Nat.eq_dec]. apply Exists_exists in A as (d & I & Nd). destruct (Was d I) as (Od & [Q|(k & E)]); [contradiction|].
    pose proof (proj1 (parks_in _ _ _ L') I) as (((u & Eu & Ou) & _) & _). destruct (wi_back _ _ R k d E) as (_ & V & b & Ov & _ & _ & Ro); [exact (open_quit _ _ (ex_intro _ u (conj Eu Ou)))|]. assert (V = W) as -> by (unfold t in *; congruence).
    assert (Inc : incl (parks t' W) (d :: parks t W)). { intros e Ie. destruct (Was e Ie) as (_ & [Q|(j & Ej)]); [right; exact Q|left]. exact (ends_one _ _ _ _ _ _ S E Ej). }
    pose proof (NoDup_incl_length (parks_nd t' W) Inc) as Z. cbn [List.length] in Z. unfold t in *. lia.
Qed.
Lemma asks_step c t' d : Fact c -> Tstep (r_t c) t' -> Within c t' -> asks (t_w t') d <= cu_req ca /\ (Free (t_w t') d -> asks (t_w t') d < cu_req ca).
Proof.
  intros F S R. destruct (fa_up _ F d) as (U1 & U2). destruct (t_lent _ _ d S) as [-> Q _| -> Q N _].
  - split; [exact U1|]. intros Fr. destruct (Q Fr) as [Q1|(k & E)]; [exact (U2 Q1)|]. exact (proj1 (wi_back _ _ R k d E (open_quit _ _ (proj1 Fr)))).
  - split; [|intros Fr; contradiction]. destruct Q as [Q|Q]; [|exact (U2 Q)]. unfold asks, asked_on. unfold con_o in Q. rewrite Q. lia.
Qed.
Lemma drain_flavour t i e : Right t (rs i) -> t_ent t (rs i) = Some e -> drains (e_kind e) = true -> throws (back (t_w t) i) = Some (tkind_eqb (e_kind e) KLinger).
Proof.
  unfold Right. intros R E D. rewrite E in R. destruct R as (H & _). unfold has in H. destruct (qowner t (rs i)) as [W|]; [|discriminate H]. destruct (alive (t_ph t W)); [|discriminate H]. apply drains_throw; [|exact D]. destruct i; exact H.
Qed.
Lemma last_step_ok c t' i : Fact c -> Tidy t' -> Tstep (r_t c) t' -> Within c t' ->
  match throws (back (t_w t') i) with None => last_next c t' i = None | Some _ => exists x, last_next c t' i = Some x /\ forall e, t_ent t' (rs i) = Some e -> drains (e_kind e) = true -> e_due e + ph < 1000 * (x + 1) + lazy_ms end.
Proof.
  intros F T' S R. pose proof (wi_wait _ _ R i) as Wt. destruct (throws (back (t_w t') i)) as [b|] eqn:Eb; [|unfold last_next; now rewrite Eb].
  pose proof (fa_last _ F i) as Fl. assert (Ex : exists x, last_next c t' i = Some x).
  { unfold last_next. rewrite Eb. destruct (throws (back (t_w (r_t c)) i)) as [b'|]; [|eauto]. destruct (Bool.eqb b b'); [|eauto]. destruct Fl as (x & E & _). eauto. }
  destruct Ex as (x & Ex). exists x. split; [exact Ex|]. intros e E D. destruct (Wt x e Ex E D) as [Same|(Lt & Du)].
  - pose proof (drain_flavour _ i e (td_right _ T' _) E D) as A. pose proof (drain_flavour _ i e (td_right _ (fa_tidy _ F) _) Same D) as B. unfold last_next in Ex. rewrite A, B, eqb_reflx in Ex. rewrite B in Fl. destruct Fl as (y & Ey & Fe). assert (y = x) as -> by congruence. exact (Fe e Same D).
  - set (k := clk_at t' (rs i)) in *. assert (Du1 : k + rest k x + ph < 1000 * (x + 1)). { pose proof (sec_up k). unfold rest. assert (Z : (x - sec k) * 1000 + 1000 * sec k = 1000 * x) by lia. lia. }
    rewrite Du. destruct (put_in rd k (t_ent (r_t c) (rs i)) (e_kind e) (rest k x)) as [->|(y & _ & -> & _ & Y & _)]; lia.
Qed.
Theorem fact_step c c' : cstep c c' -> Fact c -> Fact c'.
Proof.
  intros [t' S R] F. pose proof (tidy_step _ _ _ _ _ _ S F) as T'. split; cbn [next r_t r_born r_last r_ok].
  - exact T'.
  - exact (t_last _ _ S (fa_user _ F)).
  - intros i s W O. unfold born_next. destruct (owner (r_t c) i s) as [V|] eqn:Ov.
    + destruct (fa_born _ F _ _ _ Ov) as (b & -> & L). assert (V = W) as -> by (pose proof (t_owner _ _ _ _ _ S Ov); congruence). exists b. split; [reflexivity|]. exact (Nat.le_trans _ _ _ L (t_clock _ _ W F S)).
    + rewrite (fa_none _ F _ _ Ov), O. eauto.
  - intros i s O. unfold born_next. destruct (owner (r_t c) i s) as [V|] eqn:Ov; [pose proof (t_owner _ _ _ _ _ S Ov); congruence|]. now rewrite (fa_none _ F _ _ Ov), O.
  - intros i. destruct (t_deed _ _ i S) as [E|D]; [|exact (counted_step _ _ _ R (fa_dn _ F i) D)]. destruct (fa_dn _ F i) as (K & Fo). unfold Counted, ok_next. rewrite E. split; [exact K|]. intros o Eo. rewrite Eo. destruct (Fo o Eo) as (F1 & F2 & F3). destruct (D.o_hand o) eqn:Ho; [auto|]. split; [auto|]. split; [|discriminate]. rewrite F1 by reflexivity. discriminate.
  - intros i. destruct (t_side _ _ i S) as [->|(cd & C)]; [apply (fa_rest _ F)|exact (rested_client _ _ _ C (fa_rest _ F i))].
  - intros d. exact (asks_step _ _ d F S R).
  - intros W. exact (parks_step _ _ W F S R (fa_user _ F) (fa_room _ F W)).
  - intros i. exact (last_step_ok _ _ i F T' S R).
Qed.
Theorem fact_all h M n : chist h M -> n <= M -> Fact (h n).
Proof. intros H L. exact (Hist.hist_all _ _ Fact h M fact_start (fun a b J S => fact_step a b S J) H n L). Qed.
End WORLD.
End CAPS.
