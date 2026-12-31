(** * FS-I-B, FS12 to FS14: one HTTP/1.1 connection as two ends and the
      octets between them

    [HFXRun.XRun] is a run of both ends at once.  Here it is taken apart:

    - [sevs], [kevs]: the events of a run that are the server's own, and
      the client's own; [sreplay], [kreplay]: the state of each end, from
      its own events alone ([replay_ends]);
    - [SLocal d], [KLocal c]: HF's rules for one end.  Their argument is a
      list of events and no run of the other end, so neither can depend on
      what the other end does;
    - [Net]: what the two have to do with each other: what comes in at one
      end is a beginning of what went out at the other, and an end that is
      seen was made;
    - [run_ends]: a list of events is a run of HF if and only if the
      server's part is [SLocal], the client's part is [KLocal], and [Net]
      holds.  So a server shown to keep to its part, whatever comes in,
      makes a run of HF with every client that keeps to its own.

    [Every P l]: [P] holds of each event of [l] and what came before it;
    [every_server], [every_client] move such a rule between a run and the
    events of one end.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Rules on an event and what came before it *)
Definition Every {A} (P : list A -> A -> Prop) (l : list A) : Prop := forall n e, nth_error l n = Some e -> P (firstn n l) e.
Lemma every_nil {A} (P : list A -> A -> Prop) : Every P [].
Proof. intros [|n] e N; discriminate N. Qed.
Lemma every_snoc {A} (P : list A -> A -> Prop) l e : Every P (l ++ [e]) <-> Every P l /\ P l e.
Proof.
  split.
  - intros H. split.
    + intros n x N. assert (L : n < len l) by (apply nth_error_Some; congruence). pose proof (H n x ltac:(rewrite nth_error_app1 by exact L; exact N)) as X.
      rewrite firstn_app in X. replace (n - len l) with 0 in X by lia. cbn in X. rewrite app_nil_r in X. exact X.
    + pose proof (H (len l) e ltac:(rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity)) as X. rewrite firstn_app, Nat.sub_diag, firstn_all in X. cbn in X. rewrite app_nil_r in X. exact X.
  - intros (H & He) n x N. destruct (Nat.lt_ge_cases n (len l)) as [L|G].
    + rewrite nth_error_app1 in N by exact L. rewrite firstn_app. replace (n - len l) with 0 by lia. cbn. rewrite app_nil_r. exact (H _ _ N).
    + rewrite nth_error_app2 in N by exact G. destruct (n - len l) as [|k] eqn:K; [|destruct k; discriminate N]. injection N as <-.
      assert (n = len l) as -> by lia. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn. rewrite app_nil_r. exact He.
Qed.
Lemma every_mono {A} (P Q : list A -> A -> Prop) l : (forall h e, P h e -> Q h e) -> Every P l -> Every Q l.
Proof. intros H E n e N. exact (H _ _ (E n e N)). Qed.
Lemma every_and {A} (P Q : list A -> A -> Prop) l : Every (fun h e => P h e /\ Q h e) l <-> Every P l /\ Every Q l.
Proof. split; [intros H; split; intros n e N; apply (H n e N)|intros (H & K) n e N; split; [exact (H n e N)|exact (K n e N)]]. Qed.
Lemma every_front {A} (P : list A -> A -> Prop) l l' : Every P (l ++ l') -> Every P l.
Proof. induction l' as [|e l' IH] using rev_ind; [rewrite app_nil_r; auto|]. rewrite app_assoc. intros H. apply every_snoc in H as (H & _). exact (IH H). Qed.

(** ** The events and the state of each end *)
Definition sevs (t : list xev) : list xev := filter server_ev t.
Definition kevs (t : list xev) : list xev := filter (fun e => negb (server_ev e)) t.
Definition sreplay (l : list xev) : sconn := fold_left (fun s e => sapply e s) l sfresh.
Definition kreplay (l : list xev) : cconn := fold_left (fun k e => kapply e k) l cfresh.
Lemma sreplay_snoc l e : sreplay (l ++ [e]) = sapply e (sreplay l).
Proof. unfold sreplay. rewrite fold_left_app. reflexivity. Qed.
Lemma kreplay_snoc l e : kreplay (l ++ [e]) = kapply e (kreplay l).
Proof. unfold kreplay. rewrite fold_left_app. reflexivity. Qed.
Lemma sevs_app a b : sevs (a ++ b) = sevs a ++ sevs b. Proof. apply filter_app. Qed.
Lemma kevs_app a b : kevs (a ++ b) = kevs a ++ kevs b. Proof. apply filter_app. Qed.
Lemma sevs_one e : sevs [e] = if server_ev e then [e] else []. Proof. unfold sevs. cbn. reflexivity. Qed.
Lemma kevs_one e : kevs [e] = if server_ev e then [] else [e]. Proof. unfold kevs. cbn. destruct (server_ev e); reflexivity. Qed.
Theorem replay_ends t : replay t = (kreplay (kevs t), sreplay (sevs t)).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite replay_snoc, IH, kevs_app, sevs_app, kevs_one, sevs_one. unfold xapply. cbn [fst snd].
  destruct (server_ev e) eqn:E; rewrite ?app_nil_r, ?sreplay_snoc, ?kreplay_snoc; [rewrite (kapply_server _ _ E)|rewrite (sapply_client _ _ E)]; reflexivity.
Qed.
Corollary replay_server t : snd (replay t) = sreplay (sevs t). Proof. rewrite replay_ends. reflexivity. Qed.
Corollary replay_client t : fst (replay t) = kreplay (kevs t). Proof. rewrite replay_ends. reflexivity. Qed.

(** ** Moving a rule between the run and the events of one end *)
Lemma every_part (f : xev -> bool) (P Q : list xev -> xev -> Prop) t :
  (forall h e, f e = false -> Q h e) -> (forall h e, f e = true -> (Q h e <-> P (filter f h) e)) -> (Every Q t <-> Every P (filter f t)).
Proof.
  intros F T. induction t as [|e t IH] using rev_ind; [split; intros _; apply every_nil|]. rewrite every_snoc, filter_app, IH. cbn [filter]. destruct (f e) eqn:E.
  - rewrite every_snoc, (T t e E). tauto.
  - rewrite app_nil_r. pose proof (F t e E). tauto.
Qed.
Lemma every_server (P Q : list xev -> xev -> Prop) t : (forall h e, server_ev e = false -> Q h e) -> (forall h e, server_ev e = true -> (Q h e <-> P (sevs h) e)) -> (Every Q t <-> Every P (sevs t)).
Proof. apply every_part. Qed.
Lemma every_client (P Q : list xev -> xev -> Prop) t : (forall h e, server_ev e = true -> Q h e) -> (forall h e, server_ev e = false -> (Q h e <-> P (kevs h) e)) -> (Every Q t <-> Every P (kevs t)).
Proof. intros F T. apply every_part; intros h e E; [apply F|apply T]; destruct (server_ev e); try reflexivity; discriminate E. Qed.
(** An event of the server's part is one of the run, at the same place. *)
Lemma part_split (f : xev -> bool) t h1 e h2 : filter f t = h1 ++ e :: h2 -> exists t1 t2, t = t1 ++ e :: t2 /\ filter f t1 = h1 /\ filter f t2 = h2.
Proof.
  revert h1. induction t as [|x t IH]; intros h1 E; [destruct h1; discriminate E|]. cbn [filter] in E. destruct (f x) eqn:Fx.
  - destruct h1 as [|y h1]; cbn in E; injection E as <- E.
    + exists [], t. auto.
    + destruct (IH _ E) as (t1 & t2 & -> & <- & <-). exists (x :: t1), t2. cbn. rewrite Fx. auto.
  - destruct (IH _ E) as (t1 & t2 & -> & <- & <-). exists (x :: t1), t2. cbn. rewrite Fx. auto.
Qed.

(** ** The rules of one end *)
(** [xfacts] of a server's event is about the server's state only, and
    the same for the client. *)
Definition sfacts (e : xev) (s : sconn) : Prop := xfacts e (cfresh, s).
Definition kfacts (e : xev) (k : cconn) : Prop := xfacts e (k, sfresh).
Lemma facts_server e b : server_ev e = true -> (xfacts e b <-> sfacts e (snd b)).
Proof. destruct e; intros E; try discriminate E; reflexivity. Qed.
Lemma facts_client e b : server_ev e = false -> (xfacts e b <-> kfacts e (fst b)).
Proof. destruct e; intros E; try discriminate E; reflexivity. Qed.
Definition SLocal (d : scfg) : list xev -> Prop := Every (fun h e => server_ev e = true /\ SOccurs d e (sreplay h) /\ sfacts e (sreplay h)).
Definition KLocal (c : ccfg) : list xev -> Prop := Every (fun h e => server_ev e = false /\ KOccurs c e (kreplay h) /\ kfacts e (kreplay h)).

(** ** What is between them *)
Definition Carried (b : cconn * sconn) (e : xev) : Prop :=
  if server_ev e
  then Begins (s_all (sapply e (snd b))) (c_out (fst b)) /\ FinFrom (s_end (snd b)) (s_end (sapply e (snd b))) (SendEnded (fst b)) (s_all (sapply e (snd b))) (c_out (fst b))
  else Begins (c_all (kapply e (fst b))) (s_out (snd b)) /\ FinFrom (c_end (fst b)) (c_end (kapply e (fst b))) (WriteEnded (snd b)) (c_all (kapply e (fst b))) (s_out (snd b)).
Definition Net : list xev -> Prop := Every (fun h e => Carried (replay h) e).

Lemma step_ends c d b e : XStep c d b e (xapply e b) <->
  Carried b e /\ (if server_ev e then SOccurs d e (snd b) /\ sfacts e (snd b) else KOccurs c e (fst b) /\ kfacts e (fst b)).
Proof.
  unfold XStep, EventStep, Occurs, Carried. destruct (server_ev e) eqn:E.
  - rewrite (facts_server _ _ E). tauto.
  - rewrite (facts_client _ _ E). tauto.
Qed.
Theorem run_ends c d t : XRun c d t (replay t) <-> KLocal c (kevs t) /\ SLocal d (sevs t) /\ Net t.
Proof.
  induction t as [|e t IH] using rev_ind.
  - split; [intros _; split; [|split]; apply every_nil|intros _; constructor].
  - assert (S1 : XRun c d (t ++ [e]) (replay (t ++ [e])) <-> XRun c d t (replay t) /\ XStep c d (replay t) e (xapply e (replay t))).
    { rewrite replay_snoc. split; [|intros (R & S); exact (XR_step _ _ _ _ _ _ R S)]. intros R. destruct (xrun_last _ _ _ _ _ R) as (b0 & R0 & S). pose proof (xrun_state _ _ _ _ R0). subst b0. auto. }
    rewrite S1, IH, step_ends. unfold KLocal, SLocal, Net. rewrite every_snoc, kevs_app, sevs_app, kevs_one, sevs_one, replay_server, replay_client.
    destruct (server_ev e) eqn:E; rewrite app_nil_r, every_snoc, E; tauto.
Qed.
Corollary run_ends_of c d t b : XRun c d t b -> KLocal c (kevs t) /\ SLocal d (sevs t) /\ Net t.
Proof. intros R. pose proof (xrun_state _ _ _ _ R) as ->. exact (proj1 (run_ends _ _ _) R). Qed.
(** One end may be put in the place of another that did the same. *)
Corollary run_mix c d c' d' t : XRun c d t (replay t) -> XRun c' d' t (replay t) -> XRun c d' t (replay t) /\ XRun c' d t (replay t).
Proof. rewrite !run_ends. tauto. Qed.
