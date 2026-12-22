(** * JD12, JD13, JD16–JD18 (file JDProfile): what Profile v3's observations keep of D1

    Two observations of the frozen Profile v3, used as they are:
    - the connection observation [P3Core.Obs] of an HTTP profile
      ([P3Embed.hcont]): the bytes on the connection and the outcomes of the
      successive reads, each acceptance with the bytes it leaves;
    - the ordered observation [P3Ord.OObs] of an implementation read as a
      Profile object ([P3PC.lsp]).

    An execution of D1 is read off a connection by [conn_exec]: the writer's
    chunks give the written messages, the remainders give the consumption
    ends, and a list [me] gives the reader's message ends, which no
    outcome contains.
    - JD13 [conn_legal]: with a reader that consumes a nonempty prefix of its input
      ([P3Inc.ISuffix], [PProgress]) and [me] the consumption ends, the result
      is an execution of D1: the map is defined on every such observation.
      [spec_legal]: in particular for the reference reader.
    - JD17, JD18, one component alone: [reader_insufficient]: bytes and outcomes
      determine neither target; the same bytes can be written as one message or two.
    - both components, the writer's chunks and the reader's outcomes:
      [split_insufficient]: still neither target, because a closing read
      may discard bytes and no outcome says where its message ended;
      [split_sufficient]: both, when message ends are consumption ends ([Exact]);
      [split_decider]: by a closed boolean function of the observation;
      [view_insufficient]: neither, when an acceptance is seen without the
      bytes it leaves ([P3Inc.vw]).
    - JD-F06 [exact_excludes]: [Exact] leaves out legal executions of D1
      that the connection observation produces (a closing read that
      discards the rest), so it restricts the domain.
    - JD-F07, the Profile side of SD: under [Exact] the observation gives
      back the execution ([exact_pair_exec]), so SD v1.0's verdict on the
      generated carrier is right for Q-CROSS end to end
      ([exact_sd_cross]) and still not for Q-END ([exact_sd_not_end]);
      without [Exact] the carrier is not a function of the observation
      ([carrier_not_generated]).
    - [ordered_insufficient]: the two runs of [MTSDCarrier.reader_hidden] have
      one ordered observation as Profile v3 objects, for every
      classification of the events.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Coverage ParserSpace PrefixSufficient INVCore INVEvent PCCore PCComp P3Core P3Embed P3Inc P3Compose P3ADec P3Ord P3PC
  MTSufficiency MTHttp MTHttpBuf MTHttpCrit MTSDCarrier JDDomain JDCarrier.
Import ListNotations.

(** ** Reading a connection as an execution of D1 *)
Fixpoint wmsgs (p : nat) (ws : list bytes) : list (nat * nat) :=
  match ws with [] => [] | w :: ws => (p, p + length w) :: wmsgs (p + length w) ws end.

(** Consumption ends: [n] bytes were on the connection. *)
Fixpoint cends (n : nat) (os : list outcome) : list nat :=
  match os with OAccept _ rest _ :: os => (n - length rest) :: cends n os | _ => [] end.

Fixpoint rmsgs (p : nat) (ce me : list nat) : list (nat * nat * nat) :=
  match ce, me with c :: ce, m :: me => (p, m, c) :: rmsgs c ce me | _, _ => [] end.

Record conn := Cn { c_ws : list bytes; c_os : list outcome; c_me : list nat }.

Definition c_ends (x : conn) : list nat := cends (length (concat (c_ws x))) (c_os x).
Definition conn_exec (x : conn) : exec := Ex (wmsgs 0 (c_ws x)) (rmsgs 0 (c_ends x) (c_me x)).

(** The connections of D1 that some HTTP profile produces. *)
Definition CReach (x : conn) : Prop :=
  (exists P : HP3, ISuffix P /\ Obs hcont P (concat (c_ws x)) (c_os x)) /\ length (c_me x) = length (c_ends x) /\ Legal (conn_exec x).

Definition Exact (x : conn) : Prop := c_me x = c_ends x.

Definition obs_reader (x : conn) : bytes * list outcome := (concat (c_ws x), c_os x).
Definition obs_pair (x : conn) : list bytes * list outcome := (c_ws x, c_os x).

(** ** JD13: the map lands in D1 *)
Definition PProgress (P : HP3) : Prop :=
  forall s x r rest c s', sp_step P s x (OAccept r rest c) s' -> length rest < length x.

Lemma wmsgs_chain p ws : Forall (fun w => w <> []) ws -> WChain p (wmsgs p ws).
Proof.
  intros F. revert p. induction F as [|w ws N _ IH]; intros p; [exact I|]. cbn. split; [reflexivity|]. split; [|apply IH].
  destruct w; [congruence|cbn; lia].
Qed.

Lemma wmsgs_end p ws : ws <> [] -> wend (wmsgs p ws) = p + length (concat ws).
Proof.
  revert p. induction ws as [|w ws IH]; intros p N; [congruence|]. cbn [wmsgs concat]. rewrite length_app.
  destruct ws as [|w' ws]; [cbn; lia|]. specialize (IH (p + length w) ltac:(discriminate)).
  unfold wend in *. cbn [map] in *. cbn [last] in *. cbn [wmsgs map snd last] in IH |- *. rewrite IH. lia.
Qed.

Lemma run_chain (P : HP3) n s x os : ISuffix P -> PProgress P -> Run hcont P s x os -> length x <= n ->
  RChain (n - length x) (rmsgs (n - length x) (cends n os) (cends n os)) /\
  forall a m c, In (a, m, c) (rmsgs (n - length x) (cends n os) (cends n os)) -> c <= n.
Proof.
  intros Su Pr R. induction R as [s x o s' St C|s x o y s' os St C R IH]; intros L.
  - destruct o as [r rest c| |]; cbn; [|split; [exact I|intros ? ? ? []]|split; [exact I|intros ? ? ? []]].
    pose proof (Pr _ _ _ _ _ _ St). split; [repeat split; lia|]. intros a m c' [E|[]]. injection E as _ _ <-. lia.
  - destruct (hcont_some _ _ C) as (r & ->). pose proof (Pr _ _ _ _ _ _ St) as Lt. destruct (IH ltac:(lia)) as (IC & IR).
    cbn [cends rmsgs]. split; [cbn [RChain]; split; [reflexivity|]; split; [lia|]; split; [lia|exact IC]|].
    intros a m c' [E|I]; [injection E as _ _ <-; lia|exact (IR a m c' I)].
Qed.

Theorem conn_legal (P : HP3) ws os : ISuffix P -> PProgress P -> ws <> [] -> Forall (fun w => w <> []) ws ->
  Obs hcont P (concat ws) os -> Legal (conn_exec (Cn ws os (cends (length (concat ws)) os))).
Proof.
  intros Su Pr N F (s & _ & R). destruct (run_chain P (length (concat ws)) s _ os Su Pr R (le_n _)) as (C & B). rewrite Nat.sub_diag in C, B.
  split; [exact (wmsgs_chain 0 ws F)|]. split; [exact C|]. intros a m c I. cbn [wr conn_exec c_ws]. rewrite (wmsgs_end 0 ws N). exact (B a m c I).
Qed.

Corollary spec_legal b ws os : ws <> [] -> Forall (fun w => w <> []) ws -> Obs hcont (iota1 b) (concat ws) os ->
  CReach (Cn ws os (cends (length (concat ws)) os)) /\ Exact (Cn ws os (cends (length (concat ws)) os)).
Proof.
  intros N F O. destruct (spec_wellformed_plus b) as ((Su & Pr & _) & _). split; [|reflexivity].
  split; [exists (iota1 b); split; [exact (suffix_isuffix _ Su)|exact O]|]. split; [reflexivity|].
  apply (conn_legal (iota1 b)); [exact (suffix_isuffix _ Su)| |exact N|exact F|exact O].
  intros [] x r rest c [] E. exact (Pr x r rest c E).
Qed.

(** ** Witnesses *)
Definition q0 : request := mkRequest [] [] (1, 1) [] [] [].
Definition by1 : byte := Byte.x41.

(** Takes one byte as a message, as long as there is one. *)
Definition one_by_one : parser := fun x => match x with [] => ONeedMore | _ :: r => OAccept q0 r false end.
(** Takes a message, discards the rest and closes. *)
Definition take_close : parser := fun x => match x with [] => ONeedMore | _ :: _ => OAccept q0 [] true end.

Lemma one_suffix : ISuffix (of_parser one_by_one).
Proof. apply suffix_isuffix. intros [|b x] r rest c E; [discriminate|]. injection E as _ <- _. exists [b]. reflexivity. Qed.
Lemma close_suffix : ISuffix (of_parser take_close).
Proof. apply suffix_isuffix. intros [|b x] r rest c E; [discriminate|]. injection E as _ <- _. exists (b :: x). rewrite app_nil_r. reflexivity. Qed.

Definition os2 : list outcome := [OAccept q0 [by1] false; OAccept q0 [] false; ONeedMore].
Definition two_chunks : conn := Cn [[by1]; [by1]] os2 [1; 2].
Definition one_chunk : conn := Cn [[by1; by1]] os2 [1; 2].
Definition stops_at_1 : conn := Cn [[by1]; [by1]] [OAccept q0 [] true] [1].
Definition takes_both : conn := Cn [[by1]; [by1]] [OAccept q0 [] true] [2].

Lemma reach_one ws : concat ws = [by1; by1] -> Legal (conn_exec (Cn ws os2 [1; 2])) -> CReach (Cn ws os2 [1; 2]).
Proof.
  intros E L. split; [|split; [unfold c_ends; cbn [c_ws c_os]; rewrite E; reflexivity|exact L]].
  exists (of_parser one_by_one). split; [exact one_suffix|]. cbn [c_ws c_os]. rewrite E. apply of_parser_obs.
  eapply CCont; [reflexivity|]. eapply CCont; [reflexivity|]. apply CEnd. reflexivity.
Qed.

Lemma reach_close m : Legal (conn_exec (Cn [[by1]; [by1]] [OAccept q0 [] true] [m])) -> CReach (Cn [[by1]; [by1]] [OAccept q0 [] true] [m]).
Proof.
  intros L. split; [|split; [reflexivity|exact L]]. exists (of_parser take_close). split; [exact close_suffix|]. apply of_parser_obs. apply CEnd. reflexivity.
Qed.

(** ** JD17, JD18: the reader's own observation *)
Theorem reader_insufficient :
  ~ ObsSufficient conn (bytes * list outcome) (fun x => CReach x /\ Exact x) obs_reader (fun x => QCross (conn_exec x)) /\
  ~ ObsSufficient conn (bytes * list outcome) (fun x => CReach x /\ Exact x) obs_reader (fun x => QEnd (conn_exec x)).
Proof.
  assert (A : CReach two_chunks /\ Exact two_chunks) by (split; [apply reach_one; [reflexivity|legal]|reflexivity]).
  assert (B : CReach one_chunk /\ Exact one_chunk) by (split; [apply reach_one; [reflexivity|legal]|reflexivity]).
  split; apply obs_insufficient; exists one_chunk, two_chunks; (split; [exact B|split; [exact A|split; [reflexivity|split; byb]]]).
Qed.

(** ** The observations of both components *)
Theorem split_insufficient :
  ~ ObsSufficient conn (list bytes * list outcome) CReach obs_pair (fun x => QCross (conn_exec x)) /\
  ~ ObsSufficient conn (list bytes * list outcome) CReach obs_pair (fun x => QEnd (conn_exec x)).
Proof.
  assert (A : CReach stops_at_1) by (apply reach_close; legal).
  assert (B : CReach takes_both) by (apply reach_close; legal).
  split; apply obs_insufficient; exists takes_both, stops_at_1; (split; [exact B|split; [exact A|split; [reflexivity|split; byb]]]).
Qed.

(** *** Without the remainders
    The incremental observations ([P3Inc.IObs], [P3Inc.VObs]) show of an
    acceptance the request and the closing flag only ([P3Inc.vw]).  Then the
    writer's chunks do not help either, even with [Exact]. *)
Definition obs_view (x : conn) : list bytes * list view := (c_ws x, map vw (c_os x)).

Definition one_then_two : parser := fun x =>
  match x with [_; b; c] => OAccept q0 [b; c] false | [_; _] => OAccept q0 [] false | _ => ONeedMore end.
Definition two_then_one : parser := fun x =>
  match x with [_; _; c] => OAccept q0 [c] false | [_] => OAccept q0 [] false | _ => ONeedMore end.
Definition reads_1_2 : conn := Cn [[by1]; [by1; by1]] [OAccept q0 [by1; by1] false; OAccept q0 [] false; ONeedMore] [1; 3].
Definition reads_2_1 : conn := Cn [[by1]; [by1; by1]] [OAccept q0 [by1] false; OAccept q0 [] false; ONeedMore] [2; 3].

Theorem view_insufficient :
  ~ ObsSufficient conn (list bytes * list view) (fun x => CReach x /\ Exact x) obs_view (fun x => QCross (conn_exec x)) /\
  ~ ObsSufficient conn (list bytes * list view) (fun x => CReach x /\ Exact x) obs_view (fun x => QEnd (conn_exec x)).
Proof.
  assert (A : CReach reads_1_2 /\ Exact reads_1_2).
  { split; [|reflexivity]. split; [|split; [reflexivity|legal]]. exists (of_parser one_then_two). split.
    - apply suffix_isuffix. intros [|a [|b [|c [|d x]]]] r rest k E; try discriminate E; injection E as _ <- _; [exists [a; b]|exists [a]]; reflexivity.
    - apply of_parser_obs. eapply CCont; [reflexivity|]. eapply CCont; [reflexivity|]. apply CEnd. reflexivity. }
  assert (B : CReach reads_2_1 /\ Exact reads_2_1).
  { split; [|reflexivity]. split; [|split; [reflexivity|legal]]. exists (of_parser two_then_one). split.
    - apply suffix_isuffix. intros [|a [|b [|c [|d x]]]] r rest k E; try discriminate E; injection E as _ <- _; [exists [a]|exists [a; b]]; reflexivity.
    - apply of_parser_obs. eapply CCont; [reflexivity|]. eapply CCont; [reflexivity|]. apply CEnd. reflexivity. }
  split; apply obs_insufficient; exists reads_2_1, reads_1_2; (split; [exact B|split; [exact A|split; [reflexivity|split; byb]]]).
Qed.

Definition pair_exec (o : list bytes * list outcome) : exec :=
  conn_exec (Cn (fst o) (snd o) (cends (length (concat (fst o))) (snd o))).

Theorem split_decider x : Exact x ->
  (qcrossb (pair_exec (obs_pair x)) = true <-> QCross (conn_exec x)) /\ (qendb (pair_exec (obs_pair x)) = true <-> QEnd (conn_exec x)).
Proof.
  intros E. assert (X : pair_exec (obs_pair x) = conn_exec x) by (destruct x as [ws os me]; unfold Exact in E; cbn in E; subst me; reflexivity).
  rewrite X. split; [apply qcrossb_spec|apply qendb_spec].
Qed.

Corollary split_sufficient :
  ObsSufficient conn (list bytes * list outcome) (fun x => CReach x /\ Exact x) obs_pair (fun x => QCross (conn_exec x)) /\
  ObsSufficient conn (list bytes * list outcome) (fun x => CReach x /\ Exact x) obs_pair (fun x => QEnd (conn_exec x)).
Proof.
  split; [exists (fun o => qcrossb (pair_exec o) = true)|exists (fun o => qendb (pair_exec o) = true)]; intros x (_ & E); symmetry; apply (split_decider x E).
Qed.

(** ** The ordered observation of a component *)
Theorem ordered_insufficient (In Out : Type) (io : bev -> In + Out) :
  exists h : list (In + Out),
    OObs (lsp (fun b => b = binit) (hstepE (bufC mra)) (@Some bev) io) h /\
    OObs (lsp (fun b => b = binit) (hstepE (bufC mrb)) (@Some bev) io) h /\
    ~ QCross (rexec (mra, xa)) /\ QCross (rexec (mrb, xb)) /\ ~ QEnd (rexec (mra, xa)) /\ QEnd (rexec (mrb, xb)).
Proof.
  destruct hidden_pair as ((Ra & _) & (Rb & _) & E & (Na & Yb) & (Na' & Yb')). unfold rtrace in E. cbn [fst snd] in Ra, Rb, E.
  exists (map io (hbeta (bufC mra) xa)). split; [|split; [|auto]].
  - apply oobs_fintrace. exists (hbeta (bufC mra) xa). split; [|reflexivity]. exists (fst xa), (snd xa). split; [exact Ra|reflexivity].
  - apply oobs_fintrace. exists (hbeta (bufC mrb) xb). split; [|rewrite E; reflexivity]. exists (fst xb), (snd xb). split; [exact Rb|reflexivity].
Qed.

(** ** JD-F06, JD-F07: the domain of [Exact], and the Profile side of SD *)

(** [Exact] leaves out legal executions of D1: a closing read that discards the rest. *)
Theorem exact_excludes : CReach stops_at_1 /\ ~ Exact stops_at_1 /\ CReach takes_both /\ Exact takes_both.
Proof.
  split; [apply reach_close; legal|]. split; [intros E; vm_compute in E; discriminate E|].
  split; [apply reach_close; legal|reflexivity].
Qed.

(** Under [Exact] the observation gives back the execution, hence SD's carrier of it. *)
Theorem exact_pair_exec x : Exact x -> pair_exec (obs_pair x) = conn_exec x.
Proof. destruct x as [ws os me]. unfold Exact. cbn. intros ->. reflexivity. Qed.

Theorem exact_sd_cross x : CReach x -> Exact x ->
  (SDsafe (sd_hop (pair_exec (obs_pair x))) <-> ~ QCross (conn_exec x)).
Proof. intros (_ & _ & L) E. rewrite (exact_pair_exec x E). exact (cross_sd _ L). Qed.

(** Without [Exact] the carrier is not a function of the observation. *)
Theorem carrier_not_generated :
  obs_pair takes_both = obs_pair stops_at_1 /\
  EndDiffers (sd_hop (conn_exec takes_both)) /\ ~ EndDiffers (sd_hop (conn_exec stops_at_1)).
Proof.
  destruct exact_excludes as ((_ & _ & Ls) & _ & (_ & _ & Lt) & _).
  split; [reflexivity|]. rewrite (end_hop _ Lt), (end_hop _ Ls). split; byb.
Qed.

(** Reads the first byte of what is there, answers and closes: an early close that keeps the rest. *)
Definition first_close : parser := fun x => match x with [] => ONeedMore | _ :: r => OAccept q0 r true end.
Definition early1 : conn := Cn [[by1; by1]] [OAccept q0 [by1] true] [1].

Theorem exact_sd_not_end :
  CReach two_chunks /\ Exact two_chunks /\ CReach early1 /\ Exact early1 /\
  SDsafe (sd_hop (pair_exec (obs_pair two_chunks))) /\ SDsafe (sd_hop (pair_exec (obs_pair early1))) /\
  ~ QEnd (conn_exec two_chunks) /\ QEnd (conn_exec early1).
Proof.
  assert (A : CReach two_chunks) by (apply reach_one; [reflexivity|legal]).
  assert (B : CReach early1).
  { split; [|split; [reflexivity|legal]]. exists (of_parser first_close). split.
    - apply suffix_isuffix. intros [|a x] r rest c E; [discriminate|]. injection E as _ <- _. exists [a]. reflexivity.
    - apply of_parser_obs. apply CEnd. reflexivity. }
  split; [exact A|]. split; [reflexivity|]. split; [exact B|]. split; [reflexivity|].
  split; [apply (exact_sd_cross _ A eq_refl); byb|]. split; [apply (exact_sd_cross _ B eq_refl); byb|]. split; byb.
Qed.
