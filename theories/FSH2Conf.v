(** * FS-II-B, FS34 to FS36: HTTP/2 conformance by reading, joined

    [EndConf v r pol limit who l]: the events [l] of one end, at a level
    [v], under a reading [r] of a negative window, with a policy and a
    limit of its own.  It is told nothing of the other end.  [Conf]: a
    connection whose two ends conform, each at its own level and under its
    own reading.  Between the ends there is only [HFXH2Free.IRun]: the
    octets that are read are the first of those written, and an event is
    of an end that still acts.  Nothing in it speaks of a transaction, of
    a source, of a use, or of a desync.

    - [conf_mix]: from two connections with the same events, each end's
      conformance may be taken from either: a reading is of one end;
    - [conf_normal], [conf_wired]: a run that conforms, at any level and
      under any reading, is in the domain [HSH2Origin.H2Normal], and is a
      [WRun] ([FSH2Dom]).  So what is proved of those domains holds here;
    - [conf_front]: what came before conforms;
    - [conf_exact], [conf_exact_sets]: one choice of levels and readings
      has all the runs of another if and only if it is wider at each end;
      and so with the sets of runs, whatever the policies and the limits.
      The configured sets and the sets of behaviour are ordered alike;
    - [readings_joint]: the three readings, and the unresolved one below
      them, are apart on connections that go on together: at each end, and
      with the other end under the narrowest;
    - [there_is]: a connection with a request, its response, GOAWAY and
      a close, that conforms at every level and under every reading.

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFH2DebtHistory FSWindow HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into HFXH2Ex HSH2Origin FSH2Dom FSH2Local.
From FvHttp Require HFH2Frames HFHpack.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation Free := HFHpack.arbitrary.

(** ** One end, and both *)
Definition EndConf (v : level) (r : reading_of) (pol : HFHpack.policy) (limit : Z) (who : endpoint) (l : list iev) : Prop :=
  (exists q, Behaves pol limit who l q) /\ flow_of r who l = true /\ ctl_of who l = true /\ level_of v l = true.
Definition Conf (v : endpoint -> level) (r : endpoint -> reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> Z) (t : list iev) : Prop :=
  (exists s, IRun t s) /\ forall who, EndConf (v who) (r who) (pol who) (limit who) who (own who t).

(** What the other end does is no part of it. *)
Lemma own_silent who t e : by_ who e = false -> own who (t ++ [e]) = own who t.
Proof. intros B. rewrite own_app. cbn. rewrite B. apply app_nil_r. Qed.
Lemma other_by who e : by_ (other who) e = true -> by_ who e = false.
Proof. destruct e as [w|w|w|w|w|w|w|w]; cbn; try discriminate; destruct w, who; cbn; congruence. Qed.
Theorem conf_mix v r v' r' pol limit pol' limit' t (pick : endpoint -> bool) : Conf v r pol limit t -> Conf v' r' pol' limit' t ->
  let c {A} (f g : endpoint -> A) := fun e => if pick e then f e else g e in Conf (c v v') (c r r') (c pol pol') (c limit limit') t.
Proof. intros (R & A) (_ & B). split; [exact R|]. intros who. cbn. destruct (pick who); auto. Qed.

(** ** Into the domains there are *)
Theorem conf_normal v r pol limit t : Conf v r pol limit t -> exists s L, H2Normal pol limit t s L.
Proof.
  intros ((s & R) & C). destruct (C Client) as ((qc & Bc) & _), (C Server) as ((qs & Bs) & _). exists s, (fun e => match e with Client => qc | Server => qs end). split; [exact R|]. intros []; now apply behaves_own.
Qed.
Corollary conf_conforming v r pol limit t : Conf v r pol limit t -> (exists s, IRun t s) /\ Conforming t.
Proof. intros C. destruct (conf_normal _ _ _ _ _ C) as (s & L & R & B). split; [now exists s|]. exists pol, limit, L. exact B. Qed.
Corollary conf_wired v r pol limit t : Conf v r pol limit t -> Wired Free (Z.max (limit Client) (limit Server)) t.
Proof. intros C. destruct (conf_normal _ _ _ _ _ C) as (s & L & R & B). apply (both_wired pol limit _ _ R). exists L. exact B. Qed.
Corollary conf_consistent v r pol limit t : Conf v r pol limit t -> forall who, Consistent who t.
Proof. intros C. destruct (conf_conforming _ _ _ _ _ C) as ((s & R) & D). exact (conforming_consistent _ _ R D). Qed.

(** ** Beginnings *)
Lemma behaves_front pol limit who t t' : forall q, Behaves pol limit who (t ++ t') q -> exists q0, Behaves pol limit who t q0.
Proof. induction t' as [|e t' IH] using rev_ind; intros q B; [rewrite app_nil_r in B; eauto|]. rewrite app_assoc in B. apply behaves_last in B as (q1 & B & _). exact (IH _ B). Qed.
Lemma flow_front r who a b : flow_of r who (a ++ b) = true -> flow_of r who a = true.
Proof. unfold flow_of. rewrite frames_app, frun_app. destruct (frun r who fresh (frames a)); auto. Qed.
Lemma crun_app who a b : forall seen c d, crun who seen c (a ++ b) = Some d -> exists d0, crun who seen c a = Some d0.
Proof. induction a as [|f a IH]; intros seen c d E; [cbn; eauto|]. cbn [app crun] in *. destruct (cstep who seen c f) as [c1|]; [exact (IH _ _ _ E)|discriminate E]. Qed.
Lemma ctl_front who a b : ctl_of who (a ++ b) = true -> ctl_of who a = true.
Proof. unfold ctl_of. rewrite frames_app. destruct (crun who [] ctl0 (frames a ++ frames b)) as [d|] eqn:E; [|discriminate]. intros _. apply crun_app in E as (d0 & ->). reflexivity. Qed.
Lemma bye_front a b : forall x, says_bye x (a ++ b) = true -> says_bye x a = true.
Proof. induction a as [|e a IH]; intros x E; [reflexivity|]. cbn [app says_bye] in *. apply andb_true_iff in E as [E1 E2]. rewrite E1, (IH _ E2). reflexivity. Qed.
Lemma level_front v a b : level_of v (a ++ b) = true -> level_of v a = true.
Proof. destruct v; [auto|apply bye_front]. Qed.
Lemma end_front v r pol limit who a b : EndConf v r pol limit who (a ++ b) -> EndConf v r pol limit who a.
Proof. intros ((q & B) & F & C & L). split; [exact (behaves_front _ _ _ _ _ _ B)|]. split; [exact (flow_front _ _ _ _ F)|]. split; [exact (ctl_front _ _ _ C)|exact (level_front _ _ _ L)]. Qed.
Theorem conf_front v r pol limit t t' : Conf v r pol limit (t ++ t') -> Conf v r pol limit t.
Proof. intros ((s & R) & C). split; [exact (irun_prefix _ _ _ R)|]. intros who. specialize (C who). rewrite own_app in C. exact (end_front _ _ _ _ _ _ _ C). Qed.

(** ** Wider *)
Theorem end_mono v r v' r' pol limit who l : lle v v' = true -> rle r r' = true -> EndConf v r pol limit who l -> EndConf v' r' pol limit who l.
Proof. intros V W (B & F & C & L). split; [exact B|]. split; [exact (flow_wider _ _ _ _ W F)|]. split; [exact C|exact (level_wider _ _ _ V L)]. Qed.
Definition conf_le (v : endpoint -> level) (r : endpoint -> reading_of) (v' : endpoint -> level) (r' : endpoint -> reading_of) : Prop := forall who, lle (v who) (v' who) = true /\ rle (r who) (r' who) = true.
Theorem conf_mono v r v' r' pol limit t : conf_le v r v' r' -> Conf v r pol limit t -> Conf v' r' pol limit t.
Proof. intros L (R & C). split; [exact R|]. intros who. destruct (L who) as [V W]. exact (end_mono _ _ _ _ _ _ _ _ V W (C who)). Qed.

(** ** Connections *)
Definition run_ (l : list act) : list iev := map shape (told l).
Lemma run_there l : goes l = true -> exists s, IRun (run_ l) s /\ forall who, exists q, Behaves lim HFXH2Ex.top who (own who (run_ l)) q.
Proof.
  intros G. pose proof (told_runs l G) as W. assert (Sz : Forall (fun e => sized (choice_of e)) (told l)).
  { unfold told. generalize wst0. clear. induction l as [|a l IH]; intros s; [constructor|]. cbn [drive]. destruct (drive1 s a) as [[e s1]|] eqn:D; [|constructor]. specialize (IH s1). destruct (drive s1 l) as [[t s2]|]; [|constructor]. constructor; [|exact IH].
    assert (N : choice_of e = None); [|rewrite N; discriminate].
    destruct a as [who text|who m|who m|who|who|who clean|who]; cbn [drive1] in D.
    - destruct (piece_from text) as [p|]; [|discriminate D]. destruct (understand _ _ _ _) as [[c x]|]; [|discriminate D]. destruct (if p_says _ then _ else _) in D; [|discriminate D]. injection D as <- _. reflexivity.
    - destruct (_ && _); [|discriminate D]. injection D as <- _. reflexivity.
    - destruct (_ && _); [|discriminate D]. injection D as <- _. reflexivity.
    - destruct (nth_error _ _) as [p|]; [|discriminate D]. destruct (_ <=? _); [|discriminate D]. destruct (understand _ _ _ _) as [[c x]|]; [|discriminate D]. destruct (if p_hears _ then _ else _) in D; [|discriminate D]. injection D as <- _. reflexivity.
    - destruct (p_says _); [|discriminate D]. injection D as <- _. reflexivity.
    - destruct (_ && _); [|discriminate D]. injection D as <- _. reflexivity.
    - destruct (p_hears _); [|discriminate D]. injection D as <- _. reflexivity. }
  destruct (from_wire _ _ _ _ W Sz) as (s & R & _ & B). exists s. split; [exact R|]. intros who. exists (loc_of (ends_in l) who). apply behaves_own. exact (B who).
Qed.
Definition fits (v : level) (r : reading_of) who (t : list iev) : bool := let l := own who t in flow_of r who l && ctl_of who l && level_of v l.
Lemma conf_there l v r : goes l = true -> (forall who, fits (v who) (r who) who (run_ l) = true) -> Conf v r (fun _ => lim) (fun _ => HFXH2Ex.top) (run_ l).
Proof.
  intros G F. destruct (run_there l G) as (s & R & B). split; [now exists s|]. intros who. destruct (B who) as (q & Bq). specialize (F who). unfold fits in F. apply andb_true_iff in F as [F L]. apply andb_true_iff in F as [F C]. split; [now exists q|]. auto.
Qed.
Lemma fits_of v r pol limit t who : Conf v r pol limit t -> fits (v who) (r who) who t = true.
Proof. intros (_ & C). destruct (C who) as (_ & F & D & L). unfold fits. now rewrite F, D, L. Qed.

Definition settings_ (w : nat) := frame_ 4 0 0 (map o [0; 4; 0; 0; 0; w]).
Definition acks_ := frame_ 4 1 0 [].
Definition grant_ i n := frame_ 8 0 i (map o [0; 0; 0; n]).
(** Both say their SETTINGS, with an initial window of 5, and each
    acknowledges the other's. *)
Definition hello : list act := pass_ Client magic_len (settings_ 5) ++ pass_ Server 0 (settings_ 5) ++ pass_ Client 0 acks_ ++ pass_ Server 0 acks_.
Definition farewell : list act := pass_ Server 0 (bye_ 1) ++ pass_ Client 0 (bye_ 0) ++ [Stop Server; End_ Client true; Leave Client].
Definition get1 := pass_ Client 0 (head_ 1 5 (get_ ++ auth (B "a"))).
Definition usual : list act := hello ++ get1 ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "hi")) ++ farewell.
Theorem there_is v r : Conf v r (fun _ => lim) (fun _ => HFXH2Ex.top) (run_ usual).
Proof. apply conf_there; [vm_compute; reflexivity|]. intros who. destruct who, (v _), (r _); vm_compute; reflexivity. Qed.

(** *** Where two choices part *)
(** [who] sends content on stream 1: three octets of a window of five,
    after which the other end sets the initial window to nothing, so that
    the window is three below zero. *)
Definition start_ (who : endpoint) : list act := hello ++ match who with
  | Client => pass_ Client 0 (head_ 1 4 (post_ ++ auth (B "a")))
  | Server => get1 ++ pass_ Server 0 (head_ 1 4 ok_) end ++ pass_ who 0 (data_ 1 0 (B "abc")) ++ pass_ (other who) 0 (settings_ 0).
Definition apart_ (who : endpoint) (r : reading_of) : list act := start_ who ++ match r with
  | Cau => []
  (* SETTINGS makes the window positive, then an update does too *)
  | Lit => pass_ (other who) 0 (settings_ 5) ++ pass_ (other who) 0 (grant_ 1 1) ++ pass_ who 0 (data_ 1 1 (B "de"))
  (* SETTINGS makes the window positive, and nothing else comes *)
  | Def => pass_ (other who) 0 (settings_ 5) ++ pass_ who 0 (data_ 1 1 (B "de"))
  (* updates bring it to zero, and the last frame is empty *)
  | Len => pass_ (other who) 0 (grant_ 1 3) ++ pass_ who 0 (data_ 1 1 []) end.
Definition leaves_ (who : endpoint) : list act := hello ++ [Stop who].
Lemma apart_goes who r : goes (apart_ who r) = true. Proof. destruct who, r; vm_compute; reflexivity. Qed.
Lemma leaves_goes who : goes (leaves_ who) = true. Proof. destruct who; vm_compute; reflexivity. Qed.
Lemma apart_fits who r r' v e : fits v (if is_end e who then r' else Cau) e (run_ (apart_ who r)) = (if is_end e who then rle r r' else true).
Proof. destruct who, e, r, r', v; vm_compute; reflexivity. Qed.
Lemma leaves_fits who v r e : fits v r e (run_ (leaves_ who)) = (if is_end e who then match v with LMust => true | LShould => false end else true).
Proof. destruct who, e, v, r; vm_compute; reflexivity. Qed.
Lemma rle_cau r : rle Cau r = true. Proof. destruct r; reflexivity. Qed.
Lemma fits_wider v r r' e t : rle r r' = true -> fits v r e t = true -> fits v r' e t = true.
Proof. unfold fits. intros L F. apply andb_true_iff in F as [F G]. apply andb_true_iff in F as [F C]. rewrite (flow_wider _ _ _ _ L F), C, G. reflexivity. Qed.
Theorem readings_joint who r v s : (forall e, s e = if is_end e who then r else s e) -> Conf v s (fun _ => lim) (fun _ => HFXH2Ex.top) (run_ (apart_ who r)) /\
  forall r', rle r r' = false -> forall v' s' pol limit, s' who = r' -> ~ Conf v' s' pol limit (run_ (apart_ who r)).
Proof.
  intros Es. split.
  - apply conf_there; [apply apart_goes|]. intros e. pose proof (apart_fits who r r (v e) e) as F. rewrite (Es e). destruct (is_end e who).
    + rewrite F. destruct r; reflexivity.
    + exact (fits_wider _ _ _ _ _ (rle_cau _) F).
  - intros r' N v' s' pol limit E C. apply (fits_of _ _ _ _ _ who) in C. rewrite E in C. pose proof (apart_fits who r r' (v' who) who) as F. rewrite is_end_same in F. congruence.
Qed.
Lemma conf_part v r v' r' : ~ conf_le v r v' r' -> exists t, Conf v r (fun _ => lim) (fun _ => HFXH2Ex.top) t /\ forall pol limit, ~ Conf v' r' pol limit t.
Proof.
  intros N. assert (D : exists who, rle (r who) (r' who) = false \/ v who = LMust /\ v' who = LShould).
  { assert (X : forall who, (lle (v who) (v' who) = true /\ rle (r who) (r' who) = true) \/ (rle (r who) (r' who) = false \/ v who = LMust /\ v' who = LShould)) by (intros who; destruct (v who), (v' who), (rle _ _); auto).
    destruct (X Client) as [A|A]; [|eauto]. destruct (X Server) as [B|B]; [|eauto]. destruct N. intros []; assumption. }
  destruct D as (who & [D|[D1 D2]]).
  - exists (run_ (apart_ who (r who))). destruct (readings_joint who (r who) v r) as [A B]; [intros e; destruct (is_end e who) eqn:E; [apply is_end_eq in E as ->|]; reflexivity|]. split; [exact A|]. intros pol limit. exact (B _ D _ _ _ _ eq_refl).
  - exists (run_ (leaves_ who)). split.
    + apply conf_there; [apply leaves_goes|]. intros e. rewrite leaves_fits. destruct (is_end e who) eqn:E; [apply is_end_eq in E as ->; now rewrite D1|reflexivity].
    + intros pol limit C. apply (fits_of _ _ _ _ _ who) in C. rewrite leaves_fits, is_end_same, D2 in C. discriminate C.
Qed.
Lemma conf_le_dec v r v' r' : conf_le v r v' r' \/ ~ conf_le v r v' r'.
Proof.
  unfold conf_le. destruct (lle (v Client) (v' Client)) eqn:A, (rle (r Client) (r' Client)) eqn:B, (lle (v Server) (v' Server)) eqn:C, (rle (r Server) (r' Server)) eqn:D;
    first [left; intros []; split; assumption|right; intros X; pose proof (X Client); pose proof (X Server); intuition congruence].
Qed.
Theorem conf_exact v r v' r' : conf_le v r v' r' <-> forall pol limit t, Conf v r pol limit t -> Conf v' r' pol limit t.
Proof.
  split; [intros L pol limit t; now apply conf_mono|]. intros H. destruct (conf_le_dec v r v' r') as [L|N]; [exact L|]. destruct (conf_part _ _ _ _ N) as (t & C & X). destruct (X _ _ (H _ _ _ C)).
Qed.
Definition Runs v r (t : list iev) : Prop := exists pol limit, Conf v r pol limit t.
Theorem conf_exact_sets v r v' r' : conf_le v r v' r' <-> forall t, Runs v r t -> Runs v' r' t.
Proof.
  split; [intros L t (pol & limit & C); exists pol, limit; exact (conf_mono _ _ _ _ _ _ _ L C)|]. intros H. apply conf_exact. intros pol limit t C.
  assert (L : conf_le v r v' r'); [|exact (conf_mono _ _ _ _ _ _ _ L C)].
  destruct (conf_le_dec v r v' r') as [L|N]; [exact L|]. destruct (conf_part _ _ _ _ N) as (t0 & C0 & X). destruct (H t0) as (p & l & C1); [eexists; eexists; exact C0|]. destruct (X _ _ C1).
Qed.
