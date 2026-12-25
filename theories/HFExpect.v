(** * HF-III-E, Expect and early responses (HF131 to HF140; RFC 9110 §10.1.1, §15.2; RFC 9112 §9.3, §9.5)

    One exchange, both ends, in time.  The client writes its request
    piece by piece and may hold the content back after the header section
    until it sees a 100 (Continue) or gives up waiting; the server
    receives what was written, acts on the header section as soon as it
    has it, decides interim and final responses, and writes them piece by
    piece; the client receives and reads them.  Either side may stop or
    close at any time.

    Each of the events the review asks to keep apart is a property of a
    state ([HeadSent], [HeadIn], [BodyBegun], [BodySent], [BodyIn],
    [Decided], [Written], [Received], [Stopped], [Ended]), and a step
    changes one thing at a time, so that one run shows them one after
    the other.

    - [XStep]: the steps, with what each side must or may do;
    - [xrun_inv]: on every run what was received was written, what the
      client read is what the server decided ([received_decided]), the
      responses decided are interim ones and at most one final, in that
      order ([decided_group]: a [HFDuplex.Wrote] group, as in HF-III-D);
    - [held_until]: a client that waits sends no content before it has a
      100, a final response, or has given up waiting;
    - [owed_answered]: a server that owes an answer to the expectation
      goes on only with a response decided, unless content has already
      come;
    - [next_needs_all]: a server that keeps the connection after its
      final response has read all of the request (RFC 9112 §9.3). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Server HFContext HFProxy HFRequestFields HFOctets HFServerRead HFClientRead HFDuplex HFGiven HFMulti.
Import ListNotations.

(** ** The request the client means to send

    [x_hd] is its header section and [x_bd] what follows it: the request
    is [x_hd ++ x_bd]. *)
Record xplan := mkPlan { x_q : request; x_hd : bytes; x_bd : bytes; x_cl : bool }.
Definition x_all (p : xplan) : bytes := x_hd p ++ x_bd p.
Definition PlanOk (p : xplan) : Prop :=
  ReqOctets strict (x_all p) (x_q p) (x_cl p) /\ x_hd p <> [] /\
  exists fs, forall z, Head strict (x_hd p ++ z) (req_method (x_q p), req_target (x_q p), req_version (x_q p)) fs z.
(** Content follows the header section. *)
Definition content (p : xplan) : bool := negb (is_nil (x_bd p)).

(** ** Both ends *)
Record xst := mkX {
  cw : bytes;        (* the client has written *)
  c_hold : bool;     (* it holds the content back *)
  c_timed : bool;    (* it gave up waiting *)
  c_stop : bool;     (* it sends no more *)
  c_shut : bool;     (* it closed the connection *)
  cr : bytes;        (* it has received *)
  cc : bytes;        (* it has read, of what it received *)
  got : list response;
  sr : bytes;        (* the server has received *)
  s_go : bool;       (* it acted on the header section *)
  dec : list (response * bytes);   (* the responses it decided, with their texts *)
  sw : bytes;        (* it has written *)
  s_shut : bool;     (* it closed *)
  s_next : bool      (* it is done with this exchange and keeps the connection *)
}.
Definition texts (d : list (response * bytes)) : bytes := concat (map snd d).
Definition final_of (d : list (response * bytes)) : bool := existsb (fun e => negb (interim (rsp_status (fst e)))) d.
Definition final_got (l : list response) : bool := existsb (fun r => negb (interim (rsp_status r))) l.
Definition is_100 (r : response) : bool := Nat.eqb (rsp_status r) 100.

Record xcfg := mkXcfg { x_lv : level; x_ro : rrole; x_wt : waiting }.
Definition xinit (c : xcfg) : xst := mkX [] (wt_waits (x_wt c)) false false false [] [] [] [] false [] [] false false.

(** The events, each a fact about a state. *)
Definition HeadSent (p : xplan) (s : xst) : Prop := Starts (x_hd p) (cw s).
Definition HeadIn (p : xplan) (s : xst) : Prop := Starts (x_hd p) (sr s).
Definition BodyBegun (p : xplan) (s : xst) : Prop := length (x_hd p) < length (cw s).
Definition BodySent (p : xplan) (s : xst) : Prop := cw s = x_all p.
Definition BodyIn (p : xplan) (s : xst) : Prop := sr s = x_all p.
Definition Decided (s : xst) (i : nat) : Prop := i < length (dec s).
Definition Written (s : xst) (i : nat) : Prop := i < length (dec s) /\ Starts (texts (firstn (S i) (dec s))) (sw s).
Definition Received (s : xst) (i : nat) : Prop := i < length (got s).
Definition ClosingSeen (s : xst) : Prop := exists r, In r (got s) /\ interim (rsp_status r) = false /\ says_close (rsp_fields r) = true.
Definition Stopped (s : xst) : Prop := c_stop s = true \/ c_shut s = true \/ s_shut s = true.
Definition Ended (s : xst) : Prop := c_shut s = true /\ s_shut s = true.

Section Steps.
Variable c : xcfg.
Variable p : xplan.
Let q := x_q p.
Let m := req_method (x_q p).

Inductive XStep (s : xst) : xst -> Prop :=
(** The client writes the next octets of its request; holding the
    content back, only of the header section.  At the SHOULD level it
    writes no more once it has read a final response that closes the
    connection (RFC 9112 §9.5). *)
| X_write v : c_stop s = false -> c_shut s = false -> v <> [] -> Starts (cw s ++ v) (x_all p) ->
    (c_hold s = true -> length (cw s ++ v) <= length (x_hd p)) -> (x_lv c = Should -> ~ ClosingSeen s) ->
    XStep s (mkX (cw s ++ v) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
(** It stops holding back: the server answered, ... *)
| X_go : c_hold s = true -> (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) ->
    XStep s (mkX (cw s) false (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
(** ... or it waited long enough, by its own clock (RFC 9110 §10.1.1:
    it need not wait any particular time). *)
| X_timeout : c_hold s = true -> wt_forever (x_wt c) = false ->
    XStep s (mkX (cw s) false true (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
| X_stop : XStep s (mkX (cw s) (c_hold s) (c_timed s) true (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
| X_cshut : XStep s (mkX (cw s) (c_hold s) (c_timed s) true true (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
(** Octets of the server arrive. *)
| X_crecv v : c_shut s = false -> v <> [] -> Starts (cr s ++ v) (sw s) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s ++ v) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
(** The client reads the next response from what it received and not yet
    read; it reads every 1xx before the final one (RFC 9110 §15.2). *)
| X_read r y x' k : c_shut s = false -> final_got (got s) = false -> cr s = cc s ++ y ++ x' ->
    ClientSays (x_ro c) EOpen m (y ++ x') (CRead r x' k) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s ++ y) (got s ++ [r]) (sr s) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
(** Octets of the client arrive. *)
| X_srecv v : v <> [] -> Starts (sr s ++ v) (cw s) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s ++ v) (s_go s) (dec s) (sw s) (s_shut s) (s_next s))
(** With the whole header section, the server decides an interim
    response: never to an HTTP/1.0 client, never one that closes. *)
| X_interim r t k : HeadIn p s -> s_shut s = false -> final_of (dec s) = false -> 1 <= snd (req_version q) ->
    interim (rsp_status r) = true -> says_close (rsp_fields r) = false -> RspOctets rstrict m t r k ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) true (dec s ++ [(r, t)]) (sw s) (s_shut s) (s_next s))
(** ... or its final response, at any time once it has the header
    section, whether or not the content has come.  A 101 only to a
    request that offers an upgrade, and after a 100 if the request
    expects one (RFC 9110 §7.8). *)
| X_final r t k : HeadIn p s -> s_shut s = false -> final_of (dec s) = false -> interim (rsp_status r) = false ->
    (rsp_status r = 101 -> offers_upgrade q = true /\ (expects q = true -> exists e, In e (dec s) /\ is_100 (fst e) = true)) ->
    RspOctets rstrict m t r k ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) true (dec s ++ [(r, t)]) (sw s) (s_shut s) (s_next s))
(** ... or it goes on reading without a response: not if it owes an
    answer to an expectation, unless some content has already come
    (RFC 9110 §10.1.1). *)
| X_readon : HeadIn p s -> s_go s = false -> (~ Owed q (content p) \/ length (x_hd p) < length (sr s)) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) true (dec s) (sw s) (s_shut s) (s_next s))
(** It writes the next octets of what it decided. *)
| X_swrite v : s_shut s = false -> v <> [] -> Starts (sw s ++ v) (texts (dec s)) ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s ++ v) (s_shut s) (s_next s))
| X_sshut : XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) true (s_next s))
(** It is done with the exchange and keeps the connection: its final
    response is all written, and it has read the whole request (RFC 9112
    §9.3: read the content or close). *)
| X_next : s_shut s = false -> s_go s = true -> final_of (dec s) = true -> sw s = texts (dec s) -> sr s = x_all p ->
    XStep s (mkX (cw s) (c_hold s) (c_timed s) (c_stop s) (c_shut s) (cr s) (cc s) (got s) (sr s) (s_go s) (dec s) (sw s) (s_shut s) true).
End Steps.

Inductive XRun (c : xcfg) (p : xplan) (s : xst) : xst -> Prop :=
| XR_here : XRun c p s s
| XR_step s1 s2 : XRun c p s s1 -> XStep c p s1 s2 -> XRun c p s s2.

(** ** What the server decided *)
Inductive DecOk (m : bytes) (up : bool) : list (response * bytes) -> Prop :=
| DO_nil : DecOk m up []
| DO_interim l r t k : DecOk m up l -> final_of l = false -> RspOctets rstrict m t r k -> interim (rsp_status r) = true -> says_close (rsp_fields r) = false ->
    DecOk m up (l ++ [(r, t)])
| DO_final l r t k : DecOk m up l -> final_of l = false -> RspOctets rstrict m t r k -> interim (rsp_status r) = false -> (rsp_status r = 101 -> up = true) ->
    DecOk m up (l ++ [(r, t)]).

Lemma texts_app l l' : texts (l ++ l') = texts l ++ texts l'.
Proof. unfold texts. rewrite map_app, concat_app. reflexivity. Qed.
Lemma texts_one r t : texts [(r, t)] = t.
Proof. unfold texts. cbn. apply app_nil_r. Qed.
Lemma final_of_snoc l r t : final_of (l ++ [(r, t)]) = final_of l || negb (interim (rsp_status r)).
Proof. unfold final_of. rewrite existsb_app. cbn. rewrite orb_false_r. reflexivity. Qed.
Lemma decok_itext m up d : DecOk m up d -> final_of d = false -> IText m (map fst d) (texts d).
Proof.
  induction 1 as [|l r t k D IH F U I N|l r t k D IH F U I Up]; intros G; [constructor| |].
  - rewrite map_app, texts_app, texts_one. exact (IT_snoc _ _ _ r t k (IH F) U I N).
  - rewrite final_of_snoc, F, I in G. discriminate G.
Qed.
Lemma decok_each m up d e : DecOk m up d -> In e d -> exists k, RspOctets rstrict m (snd e) (fst e) k.
Proof.
  induction 1 as [|l r t k D IH F U I N|l r t k D IH F U I Up]; [intros []| |]; intros X; apply in_app_or in X as [X|[<-|[]]]; auto; exists k; exact U.
Qed.

(** HF136, HF140: the responses decided for the request, once there is a
    final one, are one group as HF-III-D has it: interim ones that do not
    close, then the final one, and their texts in that order. *)
Theorem decided_group m up d : DecOk m up d -> final_of d = true -> exists k, Wrote m up (map fst d) (texts d) false k.
Proof.
  induction 1 as [|l r t k D IH F U I N|l r t k D IH F U I Up]; intros G; [discriminate G| |].
  - rewrite final_of_snoc, F, I in G. discriminate G.
  - exists k. rewrite map_app, texts_app, texts_one. exact (itext_wrote _ _ _ _ _ _ _ _ (decok_itext _ _ _ D F) (W_final _ _ r t k U I Up)).
Qed.

(** ** What holds on every run *)
Lemma starts_app (a b z : bytes) : Starts a b -> Starts a (b ++ z).
Proof. intros (t & ->). exists (t ++ z). symmetry. apply app_assoc. Qed.
Lemma starts_trans (a b d : bytes) : Starts a b -> Starts b d -> Starts a d.
Proof. intros (t & ->) (t' & ->). exists (t ++ t'). symmetry. apply app_assoc. Qed.
Lemma starts_len (a b : bytes) : Starts a b -> length a <= length b.
Proof. intros (t & ->). rewrite length_app. lia. Qed.
Lemma starts_refl (a : bytes) : Starts a a.
Proof. exists []. symmetry. apply app_nil_r. Qed.
Lemma starts_nil (a : bytes) : Starts [] a.
Proof. exists a. reflexivity. Qed.
Lemma texts_firstn_le d i n : i <= n -> Starts (texts (firstn i d)) (texts (firstn n d)).
Proof.
  intros L. rewrite <- (firstn_skipn i (firstn n d)), firstn_firstn, Nat.min_l by exact L. rewrite texts_app. exists (texts (skipn i (firstn n d))). reflexivity.
Qed.

Record XInv (c : xcfg) (p : xplan) (s : xst) : Prop := {
  xi_req : Starts (sr s) (cw s) /\ Starts (cw s) (x_all p);
  xi_rsp : Starts (sw s) (texts (dec s)) /\ Starts (cr s) (sw s) /\ Starts (cc s) (cr s);
  xi_read : length (got s) <= length (dec s) /\ cc s = texts (firstn (length (got s)) (dec s)) /\
    Forall2 rsp_sim (firstn (length (got s)) (map fst (dec s))) (got s);
  xi_hold : c_hold s = true -> length (cw s) <= length (x_hd p);
  xi_why : wt_waits (x_wt c) = true -> c_hold s = false -> (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) \/ c_timed s = true;
  xi_head : (dec s <> [] \/ s_go s = true) -> HeadIn p s;
  xi_dec : DecOk (req_method (x_q p)) (offers_upgrade (x_q p)) (dec s);
  xi_owed : s_go s = true -> dec s <> [] \/ ~ Owed (x_q p) (content p) \/ length (x_hd p) < length (sr s);
  xi_old : snd (req_version (x_q p)) = 0 -> forall e, In e (dec s) -> interim (rsp_status (fst e)) = false;
  xi_101 : forall e, In e (dec s) -> rsp_status (fst e) = 101 -> expects (x_q p) = true -> exists e', In e' (dec s) /\ is_100 (fst e') = true;
  xi_next : s_next s = true -> sr s = x_all p /\ final_of (dec s) = true
}.

Lemma xinv_init c p : XInv c p (xinit c).
Proof.
  split; cbn [cw sr sw cr cc got dec c_hold c_timed s_go s_next xinit].
  all: try solve [split; [apply starts_nil|apply starts_nil]|split; [apply starts_nil|split; apply starts_nil]|split; [cbn; lia|split; [reflexivity|constructor]]
    |intros; cbn; lia|intros H X; rewrite H in X; discriminate X|intros [X|X]; [contradiction|discriminate X]|intros X; discriminate X|constructor|intros _ _ []|intros _ []].
Qed.

Ltac xproj := cbn [cw c_hold c_timed c_stop c_shut cr cc got sr s_go dec sw s_shut s_next] in *.

Lemma read_step c p s r y x' k : XInv c p s -> cr s = cc s ++ y ++ x' -> ClientSays (x_ro c) EOpen (req_method (x_q p)) (y ++ x') (CRead r x' k) ->
  exists e, nth_error (dec s) (length (got s)) = Some e /\ snd e = y /\ rsp_sim (fst e) r.
Proof.
  intros I E Hr. destruct (xi_rsp _ _ _ I) as ((z1 & Ew) & (z2 & Ec) & _). destruct (xi_read _ _ _ I) as (Ln & Cc & _).
  set (n := length (got s)) in *.
  assert (T : texts (skipn n (dec s)) = y ++ x' ++ (z2 ++ z1)).
  { pose proof (firstn_skipn n (dec s)) as F. apply (f_equal texts) in F. rewrite texts_app, <- Cc, Ew, Ec, E in F. rewrite <- !app_assoc in F. apply app_inv_head in F. rewrite <- F. reflexivity. }
  destruct (skipn n (dec s)) as [|e rest] eqn:Sk.
  - exfalso. cbn in T. symmetry in T. apply app_eq_nil in T as [Ey T]. apply app_eq_nil in T as [Ex _]. subst. inversion Hr as [? ? ? R| | | | |]; subst. exact (resp_nonempty _ _ _ _ _ _ R).
  - assert (Ne : nth_error (dec s) n = Some e).
    { rewrite <- (firstn_skipn n (dec s)), Sk, nth_error_app2; rewrite length_firstn, Nat.min_l by lia; [rewrite Nat.sub_diag; reflexivity|lia]. }
    destruct (decok_each _ _ _ e (xi_dec _ _ _ I) (nth_error_In _ _ Ne)) as (k0 & U).
    unfold texts in T. cbn [map concat] in T. fold (texts rest) in T. rewrite app_assoc in T.
    destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U T Hr) as (V & Z & u' & Eu).
    assert (Ey : u' = y) by (symmetry; exact (app_inv_tail _ _ _ Eu)). subst u'.
    exists e. split; [exact Ne|]. split; [|exact V]. rewrite Z, <- app_assoc in T. exact (app_inv_tail _ _ _ T).
Qed.

Lemma xstep_inv c p s s' : XInv c p s -> XStep c p s s' -> XInv c p s'.
Proof.
  intros I H. destruct I as [[R1 R2] [W1 [W2 W3]] [D1 [D2 D3]] Ho Hw Hh Hd Hy Hl H101 Hn].
  destruct H as [v Cs Cx Nv Sv Hv Sh|Hc Ex|Hc Fv| | |v Cx Nv Sv|r y x' k Cx Fg E Hr|v Nv Sv|r t k Hi Sx Fd V I0 N0 U|r t k Hi Sx Fd I0 U01 U|Hi G0 Ow|v Sx Nv Sv| |Sx G0 Fd Ew Ea]; xproj.
  - (* write *) split; xproj; auto. split; [exact (starts_app _ _ _ R1)|exact Sv].
  - split; xproj; auto; try solve [intros X; discriminate X|intros _ _; left; exact Ex].
  - split; xproj; auto; try solve [intros X; discriminate X|intros _ _; right; reflexivity].
  - split; xproj; auto; try solve [split; auto].
  - split; xproj; auto; try solve [split; auto].
  - split; xproj; auto. split; [exact W1|split; [exact Sv|exact (starts_app _ _ _ W3)]].
  - (* read *)
    assert (I : XInv c p s) by (split; auto; split; auto).
    destruct (read_step _ _ _ _ _ _ _ I E Hr) as ((r0 & t0) & Ne & Et & V). cbn [fst snd] in *. subst t0.
    assert (Lt : length (got s) < length (dec s)) by (apply nth_error_Some; congruence).
    split; xproj; auto.
    + split; [exact W1|split; [exact W2|]]. rewrite E, app_assoc. exists x'. reflexivity.
    + rewrite length_app. cbn [length]. replace (length (got s) + 1) with (S (length (got s))) by lia. split; [lia|split].
      * rewrite (firstn_S_nth _ _ _ Ne), texts_app, texts_one, D2. reflexivity.
      * assert (Nm : nth_error (map fst (dec s)) (length (got s)) = Some r0) by (rewrite nth_error_map, Ne; reflexivity).
        rewrite (firstn_S_nth _ _ _ Nm). apply Forall2_app; [exact D3|constructor; [exact V|constructor]].
    + intros Wt Hc. destruct (Hw Wt Hc) as [(r1 & I1 & P1)|T]; [left; exists r1; split; [apply in_or_app; left; exact I1|exact P1]|right; exact T].
  - split; xproj; auto; try solve [intros X; unfold HeadIn in *; xproj; exact (starts_app _ _ _ (Hh X))
      |intros X; destruct (Hy X) as [Y|[Y|Y]]; [left; exact Y|right; left; exact Y|right; right; rewrite length_app; lia]].
    intros X. destruct (Hn X) as [Ea _]. exfalso. destruct Sv as (z & Ez). destruct R2 as (z' & Ez'). rewrite Ez, Ea in Ez'.
      apply (f_equal (@length _)) in Ez'. rewrite !length_app in Ez'. destruct v; [contradiction|cbn in Ez'; lia].
  - (* interim *) split; xproj; auto.
    all: try solve [split; [rewrite texts_app; exact (starts_app _ _ _ W1)|auto]
      |rewrite length_app; split; [lia|]; rewrite firstn_app_le by lia; split; [exact D2|]; rewrite map_app, firstn_app_le by (rewrite length_map; lia); exact D3
      |exact (DO_interim _ _ _ r t k Hd Fd U I0 N0)
      |intros _; exact Hi
      |intros _; left; intros X; destruct (dec s); discriminate X
      |intros Z e X; apply in_app_or in X as [X|[<-|[]]]; [exact (Hl Z e X)|cbn in *; lia]
      |intros X; destruct (Hn X) as [_ F]; rewrite F in Fd; discriminate Fd].
    intros e X S1 Ex. apply in_app_or in X as [X|[<-|[]]]; [destruct (H101 e X S1 Ex) as (e' & X' & P'); exists e'; split; [apply in_or_app; left; exact X'|exact P']|].
    cbn in S1. rewrite S1 in I0. discriminate I0.
  - (* final *) split; xproj; auto.
    all: try solve [split; [rewrite texts_app; exact (starts_app _ _ _ W1)|auto]
      |rewrite length_app; split; [lia|]; rewrite firstn_app_le by lia; split; [exact D2|]; rewrite map_app, firstn_app_le by (rewrite length_map; lia); exact D3
      |exact (DO_final _ _ _ r t k Hd Fd U I0 (fun X => proj1 (U01 X)))
      |intros _; exact Hi
      |intros _; left; intros X; destruct (dec s); discriminate X
      |intros Z e X; apply in_app_or in X as [X|[<-|[]]]; [exact (Hl Z e X)|exact I0]
      |intros X; destruct (Hn X) as [_ F]; rewrite F in Fd; discriminate Fd].
    intros e X S1 Ex. assert (G : exists e', In e' (dec s) /\ is_100 (fst e') = true).
    { apply in_app_or in X as [X|[<-|[]]]; [exact (H101 e X S1 Ex)|exact (proj2 (U01 S1) Ex)]. }
    destruct G as (e' & X' & P'). exists e'. split; [apply in_or_app; left; exact X'|exact P'].
  - (* read on *) split; xproj; auto; try solve [intros _; exact Hi|intros _; right; exact Ow].
  - split; xproj; auto; try solve [split; [exact Sv|split; [exact (starts_trans _ _ _ W2 (starts_app _ _ _ (starts_refl _)))|exact W3]]].
  - split; xproj; auto.
  - split; xproj; auto; try solve [intros _; split; assumption].
Qed.

Theorem xrun_inv c p s : XRun c p (xinit c) s -> XInv c p s.
Proof. induction 1 as [|s1 s2 _ IH H]; [apply xinv_init|exact (xstep_inv _ _ _ _ IH H)]. Qed.

(** ** The events come in order *)
Section Run.
Variables (c : xcfg) (p : xplan) (s : xst).
Hypothesis R : XRun c p (xinit c) s.
Let I := xrun_inv c p s R.

(** Received, the header section was sent; all of the request received,
    all of it was sent. *)
Theorem head_in_sent : HeadIn p s -> HeadSent p s.
Proof. intros H. exact (starts_trans _ _ _ H (proj1 (xi_req _ _ _ I))). Qed.
Theorem body_in_sent : BodyIn p s -> BodySent p s.
Proof.
  unfold BodyIn, BodySent. intros E. destruct (xi_req _ _ _ I) as [A B]. rewrite E in A.
  pose proof (starts_len _ _ A) as L1. pose proof (starts_len _ _ B) as L2. destruct A as (z & Ez). rewrite Ez, length_app in L2.
  destruct z; [rewrite app_nil_r in Ez; exact Ez|cbn in L2; lia].
Qed.
(** A response is decided only once the header section is in. *)
Theorem decided_head i : Decided s i -> HeadIn p s.
Proof. intros L. apply (xi_head _ _ _ I). left. intros E. unfold Decided in L. rewrite E in L. cbn in L. lia. Qed.
(** Received, it was written; written, it was decided. *)
Theorem received_written i : Received s i -> Written s i.
Proof.
  intros L. unfold Received in L. destruct (xi_read _ _ _ I) as (Ln & Cc & _). destruct (xi_rsp _ _ _ I) as (_ & A & B).
  split; [unfold Decided; lia|]. refine (starts_trans _ _ _ (texts_firstn_le _ (S i) (length (got s)) ltac:(lia)) _). rewrite <- Cc. exact (starts_trans _ _ _ B A).
Qed.
Theorem written_decided i : Written s i -> Decided s i.
Proof. intros [L _]. exact L. Qed.
(** HF136, HF140: what the client read is, response by response and
    octet by octet, what the server decided and wrote, in order: its i-th
    read response is the i-th decided one (up to how the fields are
    written), and it consumed exactly their texts. *)
Theorem received_decided : Forall2 rsp_sim (firstn (length (got s)) (map fst (dec s))) (got s) /\ cc s = texts (firstn (length (got s)) (dec s)) /\ Starts (cc s) (sw s).
Proof. destruct (xi_read _ _ _ I) as (_ & A & B). destruct (xi_rsp _ _ _ I) as (_ & C & D). split; [exact B|split; [exact A|exact (starts_trans _ _ _ D C)]]. Qed.
Theorem decided_one_group : final_of (dec s) = true -> exists k, Wrote (req_method (x_q p)) (offers_upgrade (x_q p)) (map fst (dec s)) (texts (dec s)) false k.
Proof. exact (decided_group _ _ _ (xi_dec _ _ _ I)). Qed.

(** ** The client and the expectation (HF132, HF134, HF135)

    A client that waits sends none of the content until it has a 100 or
    a final response, or it gave up waiting. *)
Theorem held_until : wt_waits (x_wt c) = true -> BodyBegun p s ->
  (exists r, In r (got s) /\ (is_100 r = true \/ interim (rsp_status r) = false)) \/ c_timed s = true.
Proof.
  intros Wt B. apply (xi_why _ _ _ I Wt). destruct (c_hold s) eqn:H; [|reflexivity]. pose proof (xi_hold _ _ _ I H). unfold BodyBegun in B. lia.
Qed.
(** At the SHOULD level a client that waits does not wait for ever: it
    may always stop waiting (RFC 9110 §10.1.1). *)
Theorem wait_ends lv q w : WaitOk lv q w -> lv = Should -> x_wt c = w -> c_hold s = true -> exists s', XStep c p s s' /\ c_hold s' = false.
Proof. intros [_ F] V E H. eexists. split; [apply X_timeout; [exact H|rewrite E; exact (F V)]|reflexivity]. Qed.

(** ** The server and the expectation (HF133)

    A server that owes an answer to the expectation goes past the header
    section only with a response decided, unless some content had come
    already (RFC 9110 §10.1.1: it does not wait for the content). *)
Theorem owed_answered : s_go s = true -> Owed (x_q p) (content p) -> dec s <> [] \/ length (x_hd p) < length (sr s).
Proof. intros G O. destruct (xi_owed _ _ _ I G) as [D|[N|L]]; [left; exact D|contradiction|right; exact L]. Qed.
(** No 1xx to an HTTP/1.0 client (RFC 9110 §15.2). *)
Theorem no_interim_old : snd (req_version (x_q p)) = 0 -> forall e, In e (dec s) -> interim (rsp_status (fst e)) = false.
Proof. exact (xi_old _ _ _ I). Qed.
(** A 100 before a 101 to a request that expects one (RFC 9110 §7.8). *)
Theorem continue_before_switch e : In e (dec s) -> rsp_status (fst e) = 101 -> expects (x_q p) = true -> exists e', In e' (dec s) /\ is_100 (fst e') = true.
Proof. exact (xi_101 _ _ _ I e). Qed.

(** ** After the final response (HF137 to HF139)

    A server that keeps the connection has read all of the request, and
    so all of it was sent: an early final response is followed by reading
    the rest, or by closing (RFC 9112 §9.3). *)
Theorem next_needs_all : s_next s = true -> BodyIn p s /\ BodySent p s /\ final_of (dec s) = true.
Proof. intros X. destruct (xi_next _ _ _ I X) as [A B]. split; [exact A|split; [exact (body_in_sent A)|exact B]]. Qed.
(** So a client that stopped before the end leaves the server no way but
    to close. *)
Theorem stopped_no_next s' : XStep c p s s' -> c_stop s = true -> ~ BodySent p s -> s_next s = false -> s_next s' = true -> False.
Proof.
  intros H St Nb Nn Nx. inversion H; subst; cbn [s_next] in *; try congruence. apply Nb. exact (body_in_sent ltac:(assumption)).
Qed.
End Run.

(** At the SHOULD level, a client that read a final response which
    closes the connection writes nothing more of its request (RFC 9112
    §9.5). *)
Theorem closing_stops c p s s' : x_lv c = Should -> ClosingSeen s -> XStep c p s s' -> cw s' = cw s.
Proof. intros V C H. destruct H; cbn [cw]; try reflexivity. exfalso. match goal with X : x_lv c = Should -> ~ ClosingSeen s |- _ => exact (X V C) end. Qed.
(** The client may read at any time, while it writes or holds back: it
    can watch for an error response (RFC 9112 §9.5). *)
Theorem read_any_time c p s r y x' k : c_shut s = false -> final_got (got s) = false -> cr s = cc s ++ y ++ x' ->
  ClientSays (x_ro c) EOpen (req_method (x_q p)) (y ++ x') (CRead r x' k) -> exists s', XStep c p s s' /\ got s' = got s ++ [r].
Proof. intros A B E Hr. eexists. split; [exact (X_read c p s r y x' k A B E Hr)|reflexivity]. Qed.
(** All the request, as written, is the request (HF140: the text that
    HF-III-C puts on the connection). *)
Theorem sent_request p s : PlanOk p -> BodySent p s -> ReqOctets strict (cw s) (x_q p) (x_cl p).
Proof. intros [O _] E. unfold BodySent in E. rewrite E. exact O. Qed.
