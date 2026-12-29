(** * HFX93 to HFX97 (file HXWrite): the rule by which requests are
      written taken out

    [HFXRun.xfacts] and [HFXRun.KOccurs] ask of [XcStart] that its octets
    are the request by [ReqOctets strict]; so no execution of HF-X, of
    [QARead] or of [QARecv] has a client that writes anything else.  Here
    that one clause is a parameter, beside the two rules that QA has made
    parameters: [QARead.rule] (how a server reads requests) and
    [QARecv.krule] (how a client reads responses).

    This is a semantics of differences, and no part of the standard one:
    in HF and HF-X a client still writes what the RFC allows and nothing
    else, no file of HF knows of this one, and an execution here does not
    say that the RFC allows it.  [write_back] is the line between the two.

    What a rule is ([wrule]).  [w q u]: a client of this kind sends the
    octets [u] when it means the request [q].  [q] is what the client
    takes itself to have asked; the responses it awaits are read by it.
    [u] is one request to the client, and ends where [u] ends.  Neither
    has to be a reading of the other.

    What a rule can not touch.  States, events and the effect of an event
    are HF-X's; every event but [XcStart] is a step of [QARecv.RStep]
    itself, not a copy.  Of [XcStart] all else is asked as before: the
    number, the place, that nothing is left to write, that the connection
    is in a state to send, and that a client which will not persist says
    so in the fields it means ([Starts]).

    - [write_std], [write_hf]: with [strictly] the executions are those of
      [QARecv.RRun], and with HF's rules on both ends those of
      [HFXRun.XRun], the same events and states, no fewer and no more;
    - [write_back]: under any rule, an execution is one of [QARecv.RRun]
      if and only if every request begun in it is written strictly.  So
      nothing but these octets is new;
    - [write_more], [write_any]: more allowed, more executions;
    - [begun_ruled], [writes]: what is begun obeys the rule, and all
      that the rule allows is written in some execution, any number of
      requests one behind the other, any part of which has come in;
    - [write_octets], [write_lies], [write_overs], [write_nums]: what is
      left of the facts of the connection under every rule;
    - [Written]: the same behind an intermediary, whatever its front is.
      It is [QAPair.Joint] again; [written_std], [written_up],
      [written_send]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFClientRead HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QARead QAKeep QAPair QARecv.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The rule *)
Definition wrule := request -> bytes -> Prop.
Definition strictly : wrule := fun q u => exists cl, ReqOctets strict u q cl.
Definition freely : wrule := fun _ _ => True.
Definition WWithin (w w' : wrule) : Prop := forall q u, w q u -> w' q u.

(** ** The execution *)
(** [HFXRun.xfacts] and [HFXRun.KOccurs] of [XcStart], with [w] for the
    octets. *)
Definition Starts (w : wrule) (c : ccfg) (i : nat) (q : request) (u : bytes) (a : nat) (k : cconn) : Prop :=
  i = len (c_sent k) /\ a = len (c_out k) /\ c_left k = [] /\ w q u /\ c_mode k = MSend /\ c_end k = EOpen /\
  SaysAlways (c_persist c) (req_fields q) /\ (c_wait k = [] -> c_in k = []).
Definition WStep (w : wrule) (h : krule) (r : rule) (c : ccfg) (d : scfg) (b : cconn * sconn) (e : xev) (b' : cconn * sconn) : Prop :=
  match e with
  | XcStart i q u a => Starts w c i q u a (fst b) /\ Begins (c_all (fst b)) (s_out (snd b)) /\ b' = xapply e b
  | _ => RStep h r c d b e b' end.
Inductive WRun (w : wrule) (h : krule) (r : rule) (c : ccfg) (d : scfg) : list xev -> cconn * sconn -> Prop :=
| WR_here : WRun w h r c d [] jfresh
| WR_step t b e b' : WRun w h r c d t b -> WStep w h r c d b e b' -> WRun w h r c d (t ++ [e]) b'.

(** ** The strict rule gives the executions back *)
Theorem wstep_other w h r c d b e b' : ev_begun e = [] -> (WStep w h r c d b e b' <-> RStep h r c d b e b').
Proof. destruct e; intros E; try discriminate E; reflexivity. Qed.
(** One step, any rule: it is a step of QA's if the octets are strict. *)
Theorem wstep_strict w h r c d b e b' : WStep w h r c d b e b' -> Forall (fun y => strictly (qi_req y) (qi_text y)) (ev_begun e) -> RStep h r c d b e b'.
Proof.
  destruct e; intros S F; try exact S. inversion F as [|? ? U _]; subst. cbn [qi_req qi_text] in U. destruct S as ((A & B & C & _ & D & E & G & J) & Bg & ->).
  split; [|split; [reflexivity|cbn; auto]]. split; [cbn; auto 7|]. split; [exact Bg|apply fin_same].
Qed.
Theorem rstep_write h r c d b e b' : RStep h r c d b e b' <-> WStep strictly h r c d b e b'.
Proof.
  split.
  - destruct e; intros S; try exact S. destruct S as ((O & Bg & _) & -> & (A & B & _)). cbn in O. split; [|split; [exact Bg|reflexivity]]. unfold Starts, strictly. tauto.
  - intros S. apply (wstep_strict _ _ _ _ _ _ _ _ S). destruct e; repeat constructor. cbn in *. exact (proj1 (proj2 (proj2 (proj2 (proj1 S))))).
Qed.
Theorem write_std h r c d t b : WRun strictly h r c d t b <-> RRun h r c d t b.
Proof. split; induction 1 as [|t b e b' _ IH S]; try constructor; (econstructor; [exact IH|]); now apply rstep_write. Qed.
Corollary write_hf c d t b : WRun strictly (kstd c) (std d) c d t b <-> XRun c d t b.
Proof. rewrite write_std. apply recv_hf. Qed.

(** ** More allowed, more executions *)
Lemma wstep_more w w' h h' r r' c d b e b' : WWithin w w' -> KWithin h h' -> Within r r' -> WStep w h r c d b e b' -> WStep w' h' r' c d b e b'.
Proof. intros W K R. destruct e; try exact (rstep_more _ _ _ _ _ _ _ _ _ K R). unfold WStep, Starts. specialize (W q u). tauto. Qed.
Theorem write_more w w' h h' r r' c d t b : WWithin w w' -> KWithin h h' -> Within r r' -> WRun w h r c d t b -> WRun w' h' r' c d t b.
Proof. intros W K R. induction 1 as [|t b e b' _ IH S]; [constructor|]. econstructor; [exact IH|exact (wstep_more _ _ _ _ _ _ _ _ _ _ _ W K R S)]. Qed.
Corollary write_any w h r c d t b : WRun w h r c d t b -> WRun freely kany any c d t b.
Proof. apply write_more; repeat split. Qed.
Corollary write_kept w h r c d t b : WWithin strictly w -> RRun h r c d t b -> WRun w h r c d t b.
Proof. intros W R. apply write_std in R. revert R. apply write_more; [exact W|split; auto|repeat split; auto]. Qed.

(** ** What is begun obeys the rule *)
Theorem begun_ruled w h r c d t b : WRun w h r c d t b -> Forall (fun y => w (qi_req y) (qi_text y)) (begun t).
Proof.
  induction 1 as [|t b e b' _ IH S]; [constructor|]. unfold begun in *. rewrite snoc_flat. apply Forall_app. split; [exact IH|]. destruct e; repeat constructor. cbn in *. exact (proj1 (proj2 (proj2 (proj2 (proj1 S))))).
Qed.
(** And if all of it is strict too, the execution was there before.  This
    is all the difference there is between the two. *)
Theorem write_back w h r c d t b : WRun w h r c d t b -> (RRun h r c d t b <-> Forall (fun y => strictly (qi_req y) (qi_text y)) (begun t)).
Proof.
  intros R. split; [intros R'; apply write_std in R'; exact (begun_ruled _ _ _ _ _ _ _ R')|]. induction R as [|t b e b' _ IH S]; [constructor|]. unfold begun in *. rewrite snoc_flat. intros (F & G)%Forall_app.
  econstructor; [exact (IH F)|exact (wstep_strict _ _ _ _ _ _ _ _ S G)].
Qed.
Corollary write_back_hf w c d t b : WRun w (kstd c) (std d) c d t b -> (XRun c d t b <-> Forall (fun y => strictly (qi_req y) (qi_text y)) (begun t)).
Proof. intros R. rewrite <- recv_hf. exact (write_back _ _ _ _ _ _ _ R). Qed.

(** ** What every event still says of itself
    [HFXRun.xfacts] without the clause on the octets of a request. *)
Definition wfacts (e : xev) (b : cconn * sconn) : Prop :=
  match e with XcStart i _ _ a => i = len (c_sent (fst b)) /\ a = len (c_out (fst b)) /\ c_left (fst b) = [] | _ => xfacts e b end.
Theorem wstep_facts w h r c d b e b' : WStep w h r c d b e b' -> b' = xapply e b /\ wfacts e b.
Proof. destruct e; try (intros (_ & E & F); split; assumption). intros ((A & B & C & _) & _ & E). split; [exact E|]. exact (conj A (conj B C)). Qed.
Theorem xfacts_w e b : xfacts e b <-> wfacts e b /\ Forall (fun y => strictly (qi_req y) (qi_text y)) (ev_begun e).
Proof.
  destruct e; try (cbn [wfacts ev_begun]; split; [intros F; split; [exact F|constructor]|intros (F & _); exact F]). unfold strictly. cbn. split.
  - intros (A & B & C & D). split; [auto|]. constructor; [exact D|constructor].
  - intros ((A & B & C) & D). inversion D; subst. cbn in *. auto.
Qed.

(** ** What holds under every rule *)
Section Any.
Variables (w : wrule) (h : krule) (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation run := (WRun w h r c d).
Lemma write_last t e b : run (t ++ [e]) b -> exists b0, run t b0 /\ WStep w h r c d b0 e b.
Proof. intros R. inversion R as [E|t0 b0 e0 b1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Lemma write_split t t' b : run (t ++ t') b -> exists b0, run t b0.
Proof.
  revert b. induction t' as [|e t' IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (write_last _ _ _ R) as (b0 & R0 & _). exact (IH _ R0).
Qed.
(** *** The octets: what was written, what came in, and that this is a
    beginning of the other *)
Lemma both_ways t b : run t b -> Begins (s_all (snd b)) (c_out (fst b)) /\ Begins (c_all (fst b)) (s_out (snd b)).
Proof.
  induction 1 as [|t [k s] e b' _ (A & B) S]; [split; exists []; reflexivity|]. destruct (ev_begun e) as [|y l] eqn:Eb.
  - apply (wstep_other _ _ _ _ _ _ _ _ Eb) in S as (O & -> & _). unfold RAsks, Asks, xapply in *. cbn [fst snd] in *. destruct (server_ev e) eqn:E; destruct O as (_ & O & _).
    + rewrite (kapply_server _ _ E). split; [exact O|]. destruct e; try discriminate E; cbn [sapply s_out]; try exact B. exact (begins_more _ _ _ B).
    + rewrite (sapply_client _ _ E). split; [|exact O]. destruct e; try discriminate E; cbn [kapply with_mode c_out]; try exact A. exact (begins_more _ _ _ A).
  - destruct e; try discriminate Eb. destruct S as (_ & _ & ->). split; assumption.
Qed.
Theorem write_octets v t b : run t b -> s_side v b = outs v t /\ r_side v b = ins v t /\ Begins (ins v t) (outs v t).
Proof.
  intros R. assert (E : s_side v b = outs v t /\ r_side v b = ins v t).
  { induction R as [|t b e b' _ (A & B) S]; [destruct v; split; reflexivity|]. destruct (wstep_facts _ _ _ _ _ _ _ _ S) as (-> & _). unfold outs, ins in *. rewrite !snoc_flat, <- A, <- B. destruct v, e; cbn; rewrite ?app_nil_r; split; reflexivity. }
  destruct E as (<- & <-). destruct (both_ways _ _ R). destruct v; auto.
Qed.
(** *** The messages one after another, each its whole length: the octets
    of a request that is not strict are still one message, from where the
    client began it to where it ended it *)
Theorem write_lies v t b : run t b -> Tiles 0 (mades v t) /\ texts (mades v t) = outs v t ++ to_go v b.
Proof.
  intros R. rewrite <- (proj1 (write_octets v _ _ R)). induction R as [|t [k s] e b' R (T & X) S]; [destruct v; split; [exact I|reflexivity|exact I|reflexivity]|].
  destruct (wstep_facts _ _ _ _ _ _ _ _ S) as (-> & Fa). clear S. rewrite mades_one, tiles_app, texts_app, X. cbn [Nat.add]. unfold xapply. cbn [fst snd] in *.
  assert (An : forall i gs, Answers s i gs -> Tiles (len (s_out s ++ s_left s)) (map IRsp gs) /\ texts (map IRsp gs) = text_of gs /\ s_left s = []).
  { intros i gs (L & -> & E & en & _ & C). rewrite L, app_nil_r. split; [rewrite E; apply tiles_insts|]. split; [|reflexivity]. unfold texts, text_of. rewrite map_map. reflexivity. }
  destruct v; cbn [s_side to_go fst snd] in *; destruct e; cbn [made ev_gens ev_begun map kapply sapply with_mode s_out s_left c_out c_left Tiles];
    try (split; [split; [exact T|exact I]|unfold texts; cbn; apply app_nil_r]); cbn [wfacts xfacts fst snd] in Fa.
  - destruct (An _ _ Fa) as (A & B & C). rewrite B, C, app_nil_r. rewrite C, app_nil_r in A. auto.
  - destruct (An _ _ Fa) as (A & B & C). rewrite B, C, app_nil_r. rewrite C, app_nil_r in A. auto.
  - destruct Fa as (L & _ & _ & _ & A & _). rewrite L, app_nil_r. split; [split; [exact T|]; split; [exact A|exact I]|]. unfold texts. cbn. rewrite app_nil_r. reflexivity.
  - destruct Fa as (u & L). rewrite L, skipn_cut by reflexivity. split; [split; [exact T|exact I]|]. unfold texts. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
  - destruct Fa as (_ & A & L). rewrite L, app_nil_r. split; [split; [exact T|]; split; [exact A|exact I]|]. unfold texts. cbn. rewrite app_nil_r. reflexivity.
  - destruct Fa as (u & L). rewrite L, skipn_cut by reflexivity. split; [split; [exact T|exact I]|]. unfold texts. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.
(** So an octet is of one message only. *)
Corollary write_one v t b m m' p : run t b -> Generated v t m -> Generated v t m' -> Of m p -> Of m' p -> m = m'.
Proof. intros R. exact (tile_one _ _ _ _ _ (proj1 (write_lies v _ _ R))). Qed.
(** *** What each end goes over: span after span, nothing left out, and
    nothing that has not come in *)
Lemma write_kept_in t b : run t b -> len (s_in (snd b)) <= len (s_all (snd b)) /\ len (c_in (fst b)) <= len (c_all (fst b)).
Proof. induction 1 as [|t [k s] e b' _ (A & B) S]; [split; apply Nat.le_refl|]. destruct (wstep_facts _ _ _ _ _ _ _ _ S) as (-> & _). clear S. destruct e; cbn in *; rewrite ?length_app, ?length_skipn; lia. Qed.
Theorem write_overs v t b : run t b -> Chain 0 (overs v t) (stands v b) /\ stands v b <= len (ins v t).
Proof.
  intros R. split.
  - induction R as [|t [k s] e b' R IH S]; [destruct v; reflexivity|]. destruct (write_kept_in _ _ R) as (L & L'). destruct (wstep_facts _ _ _ _ _ _ _ _ S) as (-> & Fa). clear S.
    unfold overs in *. rewrite snoc_flat. apply chain_app. exists (stands v (k, s)). split; [exact IH|].
    destruct v, e; cbn [over wfacts xfacts sapply kapply with_mode xapply stands fst snd Chain] in *; unfold spos, kpos in *; cbn [s_all s_in c_all c_in fst snd] in *; rewrite ?length_app, ?length_skipn; try lia; try reflexivity.
  - rewrite <- (proj1 (proj2 (write_octets v _ _ R))). destruct v; cbn [stands r_side]; unfold spos, kpos; lia.
Qed.
(** *** Who is who *)
Theorem write_nums t b : run t b -> map qi_req (begun t) = c_sent (fst b) /\ map qi_num (begun t) = seq 0 (len (begun t)) /\
  map tk_entry (takes t) = s_log (snd b) /\ map tk_num (takes t) = seq 0 (len (takes t)).
Proof.
  induction 1 as [|t [k s] e b' _ (A & B & C & D) S]; [repeat split; reflexivity|]. destruct (wstep_facts _ _ _ _ _ _ _ _ S) as (-> & Fa). clear S. unfold begun, takes in *. rewrite !flat_snoc, !map_app, A, B, C, D, !length_app. cbn [fst snd] in *.
  destruct e; cbn [ev_begun ev_takes map len kapply sapply with_mode xapply fst snd c_sent s_log]; rewrite ?app_nil_r, ?Nat.add_0_r; try (repeat split; reflexivity); cbn [wfacts xfacts fst snd] in Fa; destruct Fa as (-> & _); rewrite Nat.add_1_r, seq_S.
  - rewrite <- A, length_map. repeat split; reflexivity.
  - rewrite <- C, length_map. repeat split; reflexivity.
Qed.
End Any.

(** ** All that a rule allows is written
    Any requests, each in any octets the rule allows for it, one behind
    the other; and any beginning of it all has come in at the server. *)
Definition written (l : list (request * bytes)) : bytes := concat (map snd l).
Theorem writes w h r c d l : Forall (fun x => w (fst x) (snd x) /\ SaysAlways (c_persist c) (req_fields (fst x)) /\ says_close (req_fields (fst x)) = false) l ->
  exists t k, WRun w h r c d t (k, sfresh) /\ map (fun y => (qi_req y, qi_text y)) (begun t) = l /\ outs ToServer t = written l /\ takes t = [] /\ ins ToServer t = [] /\
    c_mode k = MSend /\ c_left k = [] /\ c_end k = EOpen /\ c_in k = [] /\ c_all k = [].
Proof.
  induction l as [|[q u] l IH] using rev_ind; intros F; [exists [], cfresh; split; [constructor|]; repeat split; reflexivity|].
  apply Forall_app in F as (F & G). inversion G as [|? ? (W & Sa & Nc) _]; subst. cbn [fst snd] in *. destruct (IH F) as (t & k & R & B & O & T & Is & M & L & E & In_ & Al).
  set (i := len (c_sent k)). set (a := len (c_out k)). exists ((t ++ [XcStart i q u a]) ++ [XcWrite u]), (kapply (XcWrite u) (kapply (XcStart i q u a) k)). split.
  - econstructor; [econstructor; [exact R|]|].
    + split; [unfold Starts; cbn [fst snd]; repeat split; auto|]. split; [cbn [fst snd]; rewrite Al; exists (s_out sfresh); reflexivity|reflexivity].
    + split; [|split; [reflexivity|cbn; exists []; now rewrite app_nil_r]]. split; [cbn; rewrite Nc; split; [now left|exists []; now rewrite app_nil_r]|]. split; [cbn; rewrite Al; exists []; reflexivity|apply fin_same].
  - unfold begun, takes, outs, ins, written in *. rewrite !flat_map_app, !map_app, B, O, T, Is, concat_app. cbn. rewrite Nc, !app_nil_r, skipn_all. repeat split; auto.
Qed.
Theorem write_arrives w h r c d l x : Forall (fun x => w (fst x) (snd x) /\ SaysAlways (c_persist c) (req_fields (fst x)) /\ says_close (req_fields (fst x)) = false) l -> Begins x (written l) ->
  exists t b, WRun w h r c d t b /\ map (fun y => (qi_req y, qi_text y)) (begun t) = l /\ outs ToServer t = written l /\ takes t = [] /\ ins ToServer t = x /\
    s_mode (snd b) = Reading /\ s_in (snd b) = x /\ s_all (snd b) = x /\ s_log (snd b) = [] /\ s_write (snd b) = WOpen /\ s_end (snd b) = EOpen.
Proof.
  intros F Bx. destruct (writes w h r c d l F) as (t & k & R & B & O & T & Is & _). exists (t ++ [XsArrive x]), (xapply (XsArrive x) (k, sfresh)). split.
  - econstructor; [exact R|]. split; [|split; [reflexivity|exact I]]. split; [split; [reflexivity|discriminate]|]. split; [cbn|apply fin_same].
    rewrite <- O in Bx. rewrite <- (proj1 (write_octets _ _ _ _ _ ToServer _ _ R)) in Bx. exact Bx.
  - unfold begun, takes, outs, ins in *. rewrite !flat_map_app, map_app, B, O, T, Is. cbn. rewrite !app_nil_r. repeat split; reflexivity.
Qed.
(** One request: the rule is just what can be begun first. *)
Corollary writes_one w h r c d q u : SaysAlways (c_persist c) (req_fields q) -> says_close (req_fields q) = false ->
  (w q u <-> exists t b, WRun w h r c d t b /\ map (fun y => (qi_req y, qi_text y)) (begun t) = [(q, u)]).
Proof.
  intros Sa Nc. split.
  - intros W. destruct (writes w h r c d [(q, u)]) as (t & k & R & B & _); [repeat constructor; assumption|eauto].
  - intros (t & b & R & B). pose proof (begun_ruled _ _ _ _ _ _ _ R) as F. destruct (begun t) as [|y [|]]; try discriminate B. injection B as <- <-. inversion F; assumption.
Qed.

(** ** Behind an intermediary, whatever its front is
    What it sends for what it received stays with its program
    ([HFXProxy.g_send]), which is any relation; how that is put in octets
    is the rule. *)
Section Behind.
Variable F : front.
Variables (dn : f_st F -> f_ev F -> f_st F -> Prop) (w : wrule) (h : krule) (r : rule) (cu : ccfg) (su : scfg) (d0 : f_st F).
Definition Written (G : program F) : list (pev F) -> pst F -> Prop := Joint dn (WStep w h r cu su) G cu su d0.
Variable G : program F.
Theorem written_up t s c : Written G t s -> exists b, WRun w h r cu su (up_ev c t) b /\ (c < len (p_up s) -> nth_error (p_up s) c = Some b).
Proof.
  intros R. destruct (joint_up _ _ _ _ _ _ _ _ _ R) as (H & N). destruct (nth_error (p_up s) c) as [b|] eqn:E.
  - exists b. split; [|reflexivity]. specialize (H _ _ E). clear -H. induction H as [|l b e b' _ IH S]; [constructor|econstructor; eassumption].
  - apply nth_error_None in E. exists jfresh. rewrite (N _ E). split; [constructor|lia].
Qed.
(** A request it sends: made as its program says, put in octets as the
    rule says, and one of the requests begun on that connection. *)
Theorem written_sent t s x : Written G t s -> In x (sends t) -> w (qi_req (sd_inst x)) (qi_text (sd_inst x)) /\ In (sd_inst x) (begun (up_ev (sd_conn x) t)) /\ MadeOf G t (sd_src x) (qi_req (sd_inst x)).
Proof.
  intros R Ix. assert (Ib : In (sd_inst x) (begun (up_ev (sd_conn x) t))).
  { rewrite <- (begun_recorded _ _ _ _ _ _ _ _ _ (sd_conn x) R). apply in_map, filter_In. split; [exact Ix|apply Nat.eqb_refl]. }
  split; [|split; [exact Ib|]].
  - destruct (written_up _ _ (sd_conn x) R) as (b & Rb & _). exact (proj1 (Forall_forall _ _) (begun_ruled _ _ _ _ _ _ _ Rb) _ Ib).
  - apply In_nth_error in Ix as (n & N). destruct (sent_before _ _ _ _ _ _ _ _ _ _ _ R N) as (t1 & e & t2 & -> & _ & _ & M). apply madeof_more. exact M.
Qed.
(** All of that can be sent: any request the program makes of one in hand,
    in any octets the rule allows, on a connection that is free. *)
Theorem written_send t d l k s m i v j q u : Written G t (mkPst d (l ++ (k, s) :: m)) -> nth_error (holds t) j = Some (i, v) -> g_send G v q -> w q u ->
  c_mode k = MSend -> c_left k = [] -> c_end k = EOpen -> SaysAlways (c_persist cu) (req_fields q) -> (c_wait k = [] -> c_in k = []) ->
  let e := XcStart (len (c_sent k)) q u (len (c_out k)) in Written G (t ++ [PSend (len l) e (Some j)]) (mkPst d (l ++ xapply e (k, s) :: m)).
Proof.
  intros R N Gs W M L E Sa J e. eapply Jt_step; [exact R|]. eapply (J_send _ _ _ _ _ _ _ d l (k, s) e _ m (mkQinst (len (c_sent k)) q u (len (c_out k)))); [|reflexivity|cbn; eauto].
  split; [unfold Starts; cbn [fst snd]; auto 8|]. split; [|reflexivity]. destruct (written_up _ _ (len l) R) as (b & Rb & Nb). cbn [p_up] in Nb. rewrite nth_self in Nb. rewrite length_app in Nb. cbn [len] in Nb. specialize (Nb ltac:(lia)). injection Nb as <-.
  exact (proj2 (both_ways _ _ _ _ _ _ _ Rb)).
Qed.
End Behind.
Theorem written_more F dn w w' h h' r r' cu su d0 (G : program F) t s : WWithin w w' -> KWithin h h' -> Within r r' -> Written F dn w h r cu su d0 G t s -> Written F dn w' h' r' cu su d0 G t s.
Proof. intros W K R. apply joint_more; [auto|]. intros l b e b' _. exact (wstep_more _ _ _ _ _ _ _ _ _ _ _ W K R). Qed.
(** With the strict rule upstream: QA's intermediary; and with HF's
    rules: HF-X's, with any front. *)
Theorem written_std F dn h r cu su d0 (G : program F) t s : Written F dn strictly h r cu su d0 G t s <-> Joint dn (RStep h r cu su) G cu su d0 t s.
Proof. split; apply joint_more; auto; intros l b e b' _; apply rstep_write. Qed.
Theorem written_hf F cu su d0 (G : program F) t s : Written F (f_step F) strictly (kstd cu) (std su) cu su d0 G t s <-> PRun G cu su d0 t s.
Proof.
  rewrite <- joint_std. unfold Written. assert (K : forall l b, URun (XStep cu su) l b -> Kept b).
  { intros l b U. apply (run_kept (std su) cu su l). apply run_embeds. induction U; econstructor; eassumption. }
  assert (K' : forall l b, URun (WStep strictly (kstd cu) (std su) cu su) l b -> Kept b).
  { intros l b U. assert (R : WRun strictly (kstd cu) (std su) cu su l b) by (induction U; econstructor; eassumption). exact (proj1 (write_kept_in _ _ _ _ _ _ _ R)). }
  split; apply joint_more; auto; intros l b e b' U S.
  - apply rstep_write, rstep_std in S. exact (proj1 (step_std _ _ _ _ _ (K' _ _ U)) S).
  - apply rstep_write, rstep_std. exact (proj2 (step_std _ _ _ _ _ (K _ _ U)) S).
Qed.
(** What was in hand stays so: more events, and what was written is still
    written; and if all is strict it was QA's before. *)
Theorem written_back F dn w h r cu su d0 (G : program F) t s : Written F dn w h r cu su d0 G t s ->
  (Joint dn (RStep h r cu su) G cu su d0 t s <-> Forall (fun x => strictly (qi_req (sd_inst x)) (qi_text (sd_inst x))) (sends t)).
Proof.
  intros R. split.
  - intros R'. apply written_std in R'. apply Forall_forall. intros x I. exact (proj1 (written_sent _ _ _ _ _ _ _ _ _ _ _ _ R' I)).
  - induction R as [|t s e s' R IH S]; [constructor|]. unfold sends in *. rewrite snoc_flat. intros (A & B)%Forall_app. econstructor; [exact (IH A)|].
    destruct S as [| |d l b e b' m X E|d l b e b' m x src X E M|s e s' In S]; [constructor; assumption..| | |apply J_own; assumption].
    + constructor; [|exact E]. exact (proj1 (wstep_other _ _ _ _ _ _ _ _ E) X).
    + econstructor; [|exact E|exact M]. apply (wstep_strict _ _ _ _ _ _ _ _ X). rewrite E in *. inversion B; subst. constructor; [assumption|constructor].
Qed.
