(** * W02: the five properties on one composed execution

    [Security.chain_security] states the five properties on the batch
    model; [Security.ngx_rfc_connection_traces] states two separate
    reachability invariants, one per hop, with no relation between the
    two states.  Here the two hops and nginx in between are one system.

    A joint state is a pair of [CompTrace] states, hop 1 (front end ->
    nginx, nginx reading with its closing reader [ngx_close_mr lim early]
    on [qw_bytes]) and hop 2 (nginx -> back end, the back end reading
    with [mr2] on [qw_bytes_sp]).  The joint steps ([JStep]):

    - [JFront]: a front-end write, abort or delivery on hop 1;
    - [JFwd]: nginx reads and commits a request [q] on hop 1 and, in the
      same step, writes [fwd_of q] on hop 2 (store-and-forward: the
      write happens at the commit, after the whole request was read);
    - [JStop]: nginx commits [q], its policy check [ok_of q] fails, it
      forwards nothing and closes the client connection;
    - [JMidRead]: a read on hop 1 that commits nothing (reject, more);
    - [JMidClose]: nginx closes the client connection;
    - [JBack]: a delivery, read or close on hop 2.

    The joint invariant ([JInv]): each hop's [CompTrace.Inv]; nginx's
    writes on hop 2 are, position by position, [NgxPolicy] images of a
    prefix of its commits on hop 1, all of them unless nginx closed the
    client connection ([Mid]).  [chain_trace_safe]: every reachable joint
    state satisfies it, and the back end's commits are an [R_chain]
    prefix of the front end's writes.  [chain_trace_semantic]: at every
    reachable joint state, the back end's logical requests have the
    front end's meaning over [W_e2e hostv] / [N_chain Nb].

    As in [CompTrace], [Inv] bounds the consumed position only while the
    receiver is open, and its prefix clause is about the tail of an
    aborted write ([SecTight.reach_two_unread]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd Pair ReqFwdSp
  CompSpec CompStream CompRefine CompTrace Middle RelayClose InstH1 SpFull NgxFull NgxPolicy NgxE2E
  ScopeCompose ClosePolicy.
Import ListNotations.

Definition fwd_of (hostv : bytes) (buffering : bool) (part : bytes -> list bytes) (q : request) : qwrite :=
  ngx_fwd hostv buffering part (req_method q) (req_target q) (req_fields q) (chunked_of (req_fields q)) (req_body q).

Definition ok_of (hostv : bytes) (q : request) : bool := ngx_fwd_ok hostv (req_method q) (req_target q) (req_fields q).

Lemma fwd_of_policy hostv buffering part q : NgxPolicy hostv q (qw_full (fwd_of hostv buffering part q)).
Proof.
  destruct q as [m t v fs b tr]. exact (ngx_fwd_policy hostv buffering part m t v fs (chunked_of fs) b).
Qed.

Lemma fwd_of_ok hostv buffering part q :
  (forall b, concat (part b) = b) -> ok_of hostv q = true -> qw_ok (fwd_of hostv buffering part q).
Proof.
  intros Hp Ho. apply ngx_front_ok. do 8 eexists. split; [reflexivity|]. split; [exact Ho|]. intros _. apply Hp.
Qed.

Abbreviation st := (CompTrace.st byte qwrite request).

(** ** Facts about one hop's steps *)
Section StepFacts.
  Variable wb : qwrite -> bytes.
  Variable mr : mreader request byte.

  Abbreviation Step := (CompTrace.Step byte qwrite request wb qw_ok mr).

  Lemma step_read_open s s' : Step s (ERead qwrite) s' ->
    s_bclosed _ _ _ s = false /\ s_fwd _ _ _ s' = s_fwd _ _ _ s.
  Proof. intros H. inversion H; subst; cbn; auto. Qed.

  Lemma step_read_got s s' : Step s (ERead qwrite) s' ->
    s_got _ _ _ s' = s_got _ _ _ s \/ exists q, s_got _ _ _ s' = s_got _ _ _ s ++ [q].
  Proof. intros H. inversion H; subst; cbn; eauto. Qed.

  Lemma step_close s s' : Step s (EBClose qwrite) s' ->
    s_got _ _ _ s' = s_got _ _ _ s /\ s_bclosed _ _ _ s' = true /\ s_fwd _ _ _ s' = s_fwd _ _ _ s.
  Proof. intros H. inversion H; subst; cbn; auto. Qed.

  Lemma step_front s e s' : Step s e s' -> e <> ERead qwrite -> e <> EBClose qwrite ->
    s_got _ _ _ s' = s_got _ _ _ s /\ s_bclosed _ _ _ s' = s_bclosed _ _ _ s.
  Proof. intros H N1 N2. inversion H; subst; cbn; auto; congruence. Qed.

  Lemma step_back s e s' : Step s e s' -> (forall w, e <> EWrite qwrite w) -> (forall w k, e <> EAbort qwrite w k) ->
    s_fwd _ _ _ s' = s_fwd _ _ _ s.
  Proof. intros H N1 N2. inversion H; subst; cbn; auto; exfalso; first [eapply N1; reflexivity | eapply N2; reflexivity]. Qed.

  Lemma step_write s w s' : Step s (EWrite qwrite w) s' -> s_fwd _ _ _ s' = s_fwd _ _ _ s ++ [w].
  Proof. intros H. inversion H; subst; cbn; auto. Qed.

  (** Once closed, a receiver stays closed. *)
  Lemma step_bclosed s e s' : Step s e s' -> s_bclosed _ _ _ s = true -> s_bclosed _ _ _ s' = true.
  Proof. intros H C. inversion H; subst; cbn; auto; congruence. Qed.
End StepFacts.

(** ** The joint system *)
Section Joint.
  Variables (lim : nat) (early : bytes -> bytes -> bool) (hostv : bytes) (buffering : bool) (part : bytes -> list bytes).
  Variable mr2 : mreader request byte.

  Definition mr1 : mreader request byte := ngx_close_mr lim early.
  Abbreviation Step1 := (CompTrace.Step byte qwrite request qw_bytes qw_ok mr1).
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok mr2).
  Abbreviation Reach1 := (CompTrace.Reach byte qwrite request qw_bytes qw_ok mr1).
  Abbreviation Reach2 := (CompTrace.Reach byte qwrite request qw_bytes_sp qw_ok mr2).

  Record jst := J { j1 : st; j2 : st }.

  Definition jinit : jst := J (init _ _ _) (init _ _ _).

  Definition front_ev (e : ev qwrite) : Prop := match e with ERead _ | EBClose _ => False | _ => True end.
  Definition back_ev (e : ev qwrite) : Prop := match e with EWrite _ _ | EAbort _ _ _ => False | _ => True end.

  Inductive JStep : jst -> jst -> Prop :=
  | JFront s1 s1' s2 e : front_ev e -> Step1 s1 e s1' -> JStep (J s1 s2) (J s1' s2)
  | JFwd s1 s1' s2 s2' q : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q] ->
      ok_of hostv q = true -> Step2 s2 (EWrite qwrite (fwd_of hostv buffering part q)) s2' -> JStep (J s1 s2) (J s1' s2')
  | JStop s1 s1' s1'' s2 q : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 ++ [q] ->
      ok_of hostv q = false -> Step1 s1' (EBClose qwrite) s1'' -> JStep (J s1 s2) (J s1'' s2)
  | JMidRead s1 s1' s2 : Step1 s1 (ERead qwrite) s1' -> s_got _ _ _ s1' = s_got _ _ _ s1 -> JStep (J s1 s2) (J s1' s2)
  | JMidClose s1 s1' s2 : Step1 s1 (EBClose qwrite) s1' -> JStep (J s1 s2) (J s1' s2)
  | JBack s1 s2 s2' e : back_ev e -> Step2 s2 e s2' -> JStep (J s1 s2) (J s1 s2').

  Inductive JReach : jst -> Prop :=
  | JRInit : JReach jinit
  | JRStep S S' : JReach S -> JStep S S' -> JReach S'.

  (** nginx's writes against its commits. *)
  Definition Mid (S : jst) : Prop :=
    let got1 := s_got _ _ _ (j1 S) in let fwd2 := s_fwd _ _ _ (j2 S) in
    Forall2 (fun rin w => NgxPolicy hostv rin (qw_full w)) (firstn (length fwd2) got1) fwd2 /\
    (length fwd2 = length got1 \/ s_bclosed _ _ _ (j1 S) = true).

  Lemma front_ev_ne e : front_ev e -> e <> ERead qwrite /\ e <> EBClose qwrite.
  Proof. destruct e; cbn; intros H; try contradiction; split; discriminate. Qed.

  Lemma back_ev_ne e : back_ev e -> (forall w, e <> EWrite qwrite w) /\ (forall w k, e <> EAbort qwrite w k).
  Proof. destruct e; cbn; intros H; try contradiction; split; intros; discriminate. Qed.

  Lemma firstn_len_eq {X} (l : list X) n : n = length l -> firstn n l = l.
  Proof. intros ->. apply firstn_all. Qed.

  Theorem jreach_parts S : JReach S -> Reach1 (j1 S) /\ Reach2 (j2 S) /\ Mid S.
  Proof.
    induction 1 as [|S S' _ (R1 & R2 & M) St].
    - split; [apply CompTrace.RInit|]. split; [apply CompTrace.RInit|]. split; [constructor|left; reflexivity].
    - destruct M as [F L]. inversion St as [s1 s1' s2 e Fe S1 | s1 s1' s2 s2' q S1 G Ok S2 | s1 s1' s1'' s2 q S1 G Ok S1b
                                           | s1 s1' s2 S1 G | s1 s1' s2 S1 | s1 s2 s2' e Be S2]; subst; cbn [j1 j2] in *.
      + destruct (front_ev_ne e Fe) as [N1 N2]. destruct (step_front _ _ _ _ _ S1 N1 N2) as [Eg Eb].
        split; [eapply CompTrace.RStep; eassumption|]. split; [exact R2|]. unfold Mid. cbn [j1 j2]. rewrite Eg, Eb. split; assumption.
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1)) by (destruct L as [L|L]; [exact L|congruence]).
        split; [eapply CompTrace.RStep; eassumption|]. split; [eapply CompTrace.RStep; eassumption|].
        unfold Mid. cbn [j1 j2]. rewrite (step_write _ _ _ _ _ S2), G, !length_app, Le. cbn [length].
        split; [|left; reflexivity].
        rewrite firstn_len_eq by (rewrite length_app; reflexivity).
        apply Forall2_app; [|constructor; [apply fwd_of_policy|constructor]].
        rewrite firstn_len_eq in F by exact Le. exact F.
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1)) by (destruct L as [L|L]; [exact L|congruence]).
        destruct (step_close _ _ _ _ S1b) as (Eg & Ec & _).
        split; [eapply CompTrace.RStep; [eapply CompTrace.RStep; eassumption|eassumption]|]. split; [exact R2|].
        unfold Mid. cbn [j1 j2]. rewrite Eg, G, Ec. split; [|right; reflexivity].
        rewrite firstn_app, Le, Nat.sub_diag, firstn_O, app_nil_r. rewrite <- Le. exact F.
      + destruct (step_read_open _ _ _ _ S1) as [Open _].
        assert (Le : length (s_fwd _ _ _ s2) = length (s_got _ _ _ s1)) by (destruct L as [L|L]; [exact L|congruence]).
        split; [eapply CompTrace.RStep; eassumption|]. split; [exact R2|]. unfold Mid. cbn [j1 j2]. rewrite G. split; [exact F|left; exact Le].
      + destruct (step_close _ _ _ _ S1) as (Eg & Ec & _).
        split; [eapply CompTrace.RStep; eassumption|]. split; [exact R2|]. unfold Mid. cbn [j1 j2]. rewrite Eg, Ec. split; [exact F|right; reflexivity].
      + destruct (back_ev_ne e Be) as [N1 N2]. pose proof (step_back _ _ _ _ _ S2 N1 N2) as Ef.
        split; [exact R1|]. split; [eapply CompTrace.RStep; eassumption|]. unfold Mid. cbn [j1 j2]. rewrite Ef. split; assumption.
  Qed.

  Variable Rb : request -> request -> Prop.
  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full Rb qw_ok mr2.
  Hypothesis Hs2 : accept_stable mr2.

  Lemma mr1_tr : faithful_tr qw_bytes qw_full R_ngx qw_ok mr1.
  Proof. apply with_close_faithful, ngx_full_tr. Qed.

  Lemma mr1_stable : accept_stable mr1.
  Proof. apply with_close_stable, ngx_full_stable. Qed.

  Definition JInv (S : jst) : Prop :=
    Inv byte qwrite request request qw_bytes qw_full R_ngx qw_ok (j1 S) /\
    Inv byte qwrite request request qw_bytes_sp qw_full Rb qw_ok (j2 S) /\ Mid S.

  Theorem chain_trace_safe S :
    JReach S -> JInv S /\ prefix_by (R_chain Rb hostv) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))).
  Proof.
    intros H. destruct (jreach_parts S H) as (R1 & R2 & M).
    pose proof (trace_safe _ _ _ _ _ _ _ _ _ mr1_tr mr1_stable _ R1) as I1.
    pose proof (trace_safe _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ R2) as I2.
    split; [split; [exact I1|split; [exact I2|exact M]]|].
    destruct I1 as (_ & P1 & _), I2 as (_ & P2 & _), M as [F _].
    set (n := length (s_fwd _ _ _ (j2 S))) in F.
    assert (Pm : prefix_by (fun rout rin => NgxPolicy hostv rin rout) (map qw_full (s_fwd _ _ _ (j2 S))) (s_got _ _ _ (j1 S))).
    { exists n. split.
      - pose proof (Forall2_length F) as L. rewrite length_firstn in L. unfold n in *. lia.
      - clear -F. induction F; cbn; constructor; auto. }
    pose proof (prefix_by_trans _ _ _ _ _ (prefix_by_trans _ _ _ _ _ P2 Pm) P1) as T.
    eapply prefix_by_impl; [|exact T]. intros r3 r1 (rin & (rout & Hs & Hp) & Hn). exists rin, rout. auto.
  Qed.

  Variable Nb : bytes -> Prop.
  Hypothesis HB : BackSem Rb Nb.

  Section Lreqs.
    Variable O : Type.
    Variables (conn : nat) (orgs : nat -> O).

    Definition j_got (S : jst) : list (h1_lreq O) :=
      imap 0 (fun i r => h1_lreq_of conn orgs i r 0) (s_got _ _ _ (j2 S)).
    Definition j_fwd (S : jst) : list (h1_lreq O) :=
      imap 0 (fun i w => h1_lreq_of conn orgs i (qw_full w) 0) (s_fwd _ _ _ (j1 S)).

    Theorem chain_trace_semantic S :
      JReach S -> Semantic _ _ _ _ _ _ (W_e2e hostv) (N_chain Nb) (j_got S) (j_fwd S).
    Proof.
      intros H. destruct (chain_trace_safe S H) as [_ P].
      assert (V : Forall (fun r => req_version r = (1, 1)) (map qw_full (s_fwd _ _ _ (j1 S)))).
      { apply Forall_map. apply Forall_forall. intros w _. reflexivity. }
      pose proof (prefix_by_Forall_r _ _ _ _ P V) as P'. apply prefix_by_map_r in P'.
      unfold Semantic, j_got, j_fwd. refine (prefix_by_imap _ _ _ _ 0 _ _ _ P').
      intros i r w [Hr Hv]. eapply chain_meaning; eassumption.
    Qed.
  End Lreqs.
End Joint.

(** ** The RFC back end *)
Corollary ngx_rfc_chain_trace q lim early hostv buffering part S :
  JReach lim early hostv buffering part (spec_full_mr q) S ->
  JInv hostv req_sim S /\
  prefix_by (R_chain req_sim hostv) (s_got _ _ _ (j2 S)) (map qw_full (s_fwd _ _ _ (j1 S))).
Proof. apply chain_trace_safe; [apply spec_full_tr_sp|apply spec_full_stable]. Qed.
