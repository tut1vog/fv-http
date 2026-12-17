(** * Scheduled receivers, tunnels and aborted writes

    Continuation of [CompRefine.hop_safe] for the shapes of connection the
    pair theorems also use:

    - a receiver whose reader changes from one request to the next
      ([smr s], [snext]): a back end whose deviation depends on the
      position ([ConnState.be_cstream_prefix_on]), a client that reads
      each response knowing the method of the request it answers
      ([RPair.rd_stream_prefix]);
    - a connection that turns into a tunnel after a request both ends
      switch on ([stun] for the receiver, [ftun] for the sender): the
      WebSocket and generic-upgrade theorems
      ([Tunnel.tunnel_agree], [NgxTomcat.tunnel_agree_close]);
    - a sender that aborts a write part-way and closes
      ([EnvoyPair.abort_then_close_on] and the [*_abort] pair theorems).

    [sched_safe] covers the first two at once: the requests the receiver
    takes are, up to [R], a prefix of the requests the sender wrote before
    the tunnel, and if the receiver switches to a tunnel, what it passes
    on as tunnel bytes is what the sender sent as tunnel bytes (or nothing,
    if it closed).  [abort_safe] covers the third. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import CompSpec CompStream CompRefine.
Import ListNotations.

Section Sched.
  Variables (A W Q S : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.
  Variable R : Q -> Q -> Prop.

  (** The receiver: in state [s] it reads with [smr s]; after a request
      [q] it is in state [snext s q]; it switches to a tunnel after [q]
      when [stun q]. *)
  Variable smr : S -> mreader Q A.
  Variable snext : S -> Q -> S.
  Variable stun : Q -> bool.

  (** The sender: after a write [w] with [ftun w] it sends tunnel bytes,
      not requests. *)
  Variable ftun : W -> bool.

  Fixpoint tcarrier (ws : list W) (z : list A) : list A :=
    match ws with
    | [] => []
    | w :: ws' => wbytes w ++ (if ftun w then z else tcarrier ws' z)
    end.

  Fixpoint treqs (ws : list W) : list W :=
    match ws with
    | [] => []
    | w :: ws' => w :: (if ftun w then [] else treqs ws')
    end.

  Fixpoint sstream (fuel : nat) (s : S) (x : list A) : list Q * option (list A) :=
    match fuel with
    | 0 => ([], None)
    | Datatypes.S f =>
        match smr s x with
        | MAcc q r c =>
            if stun q then ([q], Some r)
            else if c then ([q], None)
            else let (qs, t) := sstream f (snext s q) r in (q :: qs, t)
        | _ => ([], None)
        end
    end.

  (** [Rr r y]: what the receiver may leave of the continuation [y] --
      [eq] for a receiver that stops exactly at the write's end, [r = y \/
      r = []] for one that may also consume the rest and close. *)
  Variable Rr : list A -> list A -> Prop.
  Hypothesis Rr_ok : forall r y, Rr r y -> r = y \/ r = [].

  (** Faithful in state [s], for the writes [P s] and the continuations
      [Yok w]. *)
  Variable P : S -> W -> Prop.
  Variable Yok : W -> list A -> Prop.

  Definition sfaithful : Prop :=
    (forall s q r c, smr s [] <> MAcc q r c) /\
    forall s w y q r c, P s w -> Yok w y -> smr s (wbytes w ++ y) = MAcc q r c ->
      R q (view w) /\ Rr r y /\ stun q = ftun w.

  (** The writes follow the receiver's states. *)
  Fixpoint chain (s : S) (ws : list W) (z : list A) : Prop :=
    match ws with
    | [] => True
    | w :: ws' =>
        P s w /\ Yok w (if ftun w then z else tcarrier ws' z) /\
        (ftun w = false -> forall q, R q (view w) -> chain (snext s q) ws' z)
    end.

  Lemma sstream_nil fuel s : (forall s q r c, smr s [] <> MAcc q r c) -> sstream fuel s [] = ([], None).
  Proof.
    intros N. destruct fuel; cbn; [reflexivity|].
    destruct (smr s []) as [q r c| |] eqn:E; [exfalso; exact (N s q r c E)|reflexivity|reflexivity].
  Qed.

  Theorem sched_safe :
    sfaithful -> forall fuel s ws z, chain s ws z ->
    prefix_by R (fst (sstream fuel s (tcarrier ws z))) (map view (treqs ws)) /\
    (forall tun, snd (sstream fuel s (tcarrier ws z)) = Some tun -> Rr tun z).
  Proof.
    intros [Hn Hf]. induction fuel as [|f IH]; intros s ws z Hc.
    { split; [apply prefix_by_nil|intros tun H; discriminate H]. }
    destruct ws as [|w ws].
    { cbn [tcarrier]. rewrite (sstream_nil (Datatypes.S f) s Hn). split; [apply prefix_by_nil|intros tun H; discriminate H]. }
    destruct Hc as (Hw & Hy & Hk). cbn [tcarrier treqs sstream map].
    destruct (smr s (wbytes w ++ (if ftun w then z else tcarrier ws z))) as [q r c| |] eqn:E;
      try (split; [apply prefix_by_nil|intros tun H; discriminate H]).
    destruct (Hf _ _ _ _ _ _ Hw Hy E) as (Hq & Hr & Ht). rewrite Ht.
    destruct (ftun w) eqn:Ef.
    - split; [apply prefix_by_cons; [exact Hq|apply prefix_by_nil]|].
      intros tun H. cbn in H. injection H as <-. exact Hr.
    - destruct c.
      + split; [apply prefix_by_cons; [exact Hq|apply prefix_by_nil]|intros tun H; discriminate H].
      + destruct (Rr_ok _ _ Hr) as [-> | ->].
        * destruct (IH (snext s q) ws z (Hk eq_refl q Hq)) as [H1 H2].
          destruct (sstream f (snext s q) (tcarrier ws z)) as [qs t]. cbn [fst snd] in *.
          split; [apply prefix_by_cons; [exact Hq|exact H1]|exact H2].
        * rewrite (sstream_nil f (snext s q) Hn). cbn.
          split; [apply prefix_by_cons; [exact Hq|apply prefix_by_nil]|intros tun H; discriminate H].
  Qed.
End Sched.

Arguments tcarrier {A W}. Arguments treqs {W}. Arguments sstream {A Q S}.
Arguments sfaithful {A W Q S}. Arguments chain {A W Q S}.

(** With no tunnel and one state, [sstream] is [mstream] and [chain] is
    [Forall]: [sched_safe] contains [hop_safe] for strict receivers. *)

(** ** Aborted writes

    The sender writes [ws], then the first part [a] of a write [w] it
    could not finish, and closes.  A faithful receiver whose acceptances
    are prefix stable takes nothing from [a]: it reads a prefix of [ws]. *)
Section Abort.
  Variables (A W Q Q' : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.
  Variable R : Q' -> Q -> Prop.
  Variable P : W -> Prop.
  Variable mr : mreader Q' A.

  Hypothesis Hf : faithful_mr wbytes view R P mr.
  Hypothesis Hs : forall x z q r c, mr x = MAcc q r c -> mr (x ++ z) = MAcc q (r ++ z) c.

  Lemma abort_none w a s q r c : P w -> wbytes w = a ++ s -> s <> [] -> mr a <> MAcc q r c.
  Proof.
    intros Hw Ha Ns E. apply Hs with (z := s) in E. rewrite <- Ha in E.
    rewrite <- (app_nil_r (wbytes w)) in E.
    destruct (proj2 Hf w [] _ _ _ Hw E) as [_ [H|H]];
      apply (f_equal (@length A)) in H; rewrite length_app in H; destruct s; cbn in H; [congruence|lia|congruence|lia].
  Qed.

  Theorem abort_safe fuel ws w a s :
    Forall P ws -> P w -> wbytes w = a ++ s -> s <> [] ->
    prefix_by R (mstream mr fuel (carrier wbytes ws ++ a)) (map view ws).
  Proof.
    intros Hws Hw Ha Ns. revert ws Hws. induction fuel as [|f IH]; intros ws Hws; [apply prefix_by_nil|].
    destruct ws as [|w1 ws].
    - unfold carrier. cbn [flat_map app mstream map].
      destruct (mr a) as [q r c| |] eqn:E; [exfalso; exact (abort_none w a s q r c Hw Ha Ns E)|apply prefix_by_nil|apply prefix_by_nil].
    - inversion Hws as [|? ? Hw1 Hws']; subst. unfold carrier. cbn [flat_map map mstream].
      rewrite <- app_assoc.
      destruct (mr (wbytes w1 ++ flat_map wbytes ws ++ a)) as [q r c| |] eqn:E; try apply prefix_by_nil.
      destruct (proj2 Hf _ _ _ _ _ Hw1 E) as [Hq [-> | ->]]; apply prefix_by_cons; auto.
      + destruct c; [apply prefix_by_nil|apply IH, Hws'].
      + destruct c; [apply prefix_by_nil|]. destruct f; cbn; [apply prefix_by_nil|].
        destruct (mr []) as [q' r' c'| |] eqn:E0; [|apply prefix_by_nil|apply prefix_by_nil].
        exfalso. exact (proj1 Hf q' r' c' E0).
  Qed.
End Abort.

(** ** Read loops

    A receiver that gets its input as a list of reads (however the
    network splits the carrier), keeps a buffer, asks its reader, and on
    "more" appends the next read -- nginx's read loop is an instance
    ([NgxNgx.ngx_rd_prefix]).  The sender writes [ws]; after a write it
    switches on, tunnel bytes [z]; if it never switches, possibly the
    start [a] of one more write it cut short and closed on.
    [rloop_safe]: however the carrier is split into reads, the receiver
    takes a prefix of the requests written, and its tunnel bytes are the
    sender's.  This is the functional form of [CompTrace.trace_prefix]
    with tunnels. *)
Section Reads.
  Variables (A W Q : Type).
  Variable wbytes : W -> list A.
  Variable view : W -> Q.
  Variable R : Q -> Q -> Prop.
  Variable mr : mreader Q A.
  Variable stun : Q -> bool.
  Variable ftun : W -> bool.
  Variable P : W -> Prop.

  Fixpoint rfeed (k : list A -> list (list A) -> list Q * option (list A)) (buf : list A) (reads : list (list A))
    {struct reads} : list Q * option (list A) :=
    match mr buf with
    | MAcc q r c =>
        if stun q then ([q], Some (r ++ concat reads))
        else if c then ([q], None)
        else let (qs, t) := k r reads in (q :: qs, t)
    | MRej => ([], None)
    | MMore =>
        match reads with
        | [] => ([], None)
        | x :: reads' => rfeed k (buf ++ x) reads'
        end
    end.

  Fixpoint rloop (fuel : nat) (buf : list A) (reads : list (list A)) : list Q * option (list A) :=
    match fuel with
    | 0 => ([], None)
    | Datatypes.S f => rfeed (rloop f) buf reads
    end.

  Fixpoint tconn (ws : list W) (z a : list A) : list A :=
    match ws with
    | [] => a
    | w :: ws' => wbytes w ++ (if ftun w then z else tconn ws' z a)
    end.

  Definition tail_ok (a : list A) : Prop :=
    a = [] \/ exists w s, P w /\ wbytes w = a ++ s /\ s <> [].

  Hypothesis Hf : faithful_mr wbytes view R P mr.
  Hypothesis Hs : forall x z q r c, mr x = MAcc q r c -> mr (x ++ z) = MAcc q (r ++ z) c.
  Hypothesis Ht : forall w q, R q (view w) -> stun q = ftun w.
  Hypothesis Hstrict : forall w y q r c, P w -> mr (wbytes w ++ y) = MAcc q r c -> r = y.

  Lemma tail_noacc a : tail_ok a -> forall a1 a2, a = a1 ++ a2 -> forall q r c, mr a1 <> MAcc q r c.
  Proof.
    intros [->|(w & s & Hw & Ha & Ns)] a1 a2 E q r c E1.
    - symmetry in E. apply app_eq_nil in E as [-> _]. exact (proj1 Hf q r c E1).
    - apply (Hs _ (a2 ++ s)) in E1. rewrite app_assoc, <- E, <- Ha in E1.
      rewrite <- (app_nil_r (wbytes w)) in E1. pose proof (Hstrict w [] _ _ _ Hw E1) as Hr.
      apply (f_equal (@length A)) in Hr. rewrite !length_app in Hr. destruct s; [congruence|cbn in Hr; lia].
  Qed.

  Theorem rloop_safe fuel z a :
    tail_ok a -> forall ws buf reads, Forall P ws -> buf ++ concat reads = tconn ws z a ->
    prefix_by R (fst (rloop fuel buf reads)) (map view (treqs ftun ws)) /\
    (forall tun, snd (rloop fuel buf reads) = Some tun -> tun = z).
  Proof.
    intros Ta. induction fuel as [|f IH]; intros ws buf reads Hws Hc.
    { split; [apply prefix_by_nil|intros tun H; discriminate H]. }
    cbn [rloop].
    assert (Acc : forall rs b q r c, b ++ concat rs = tconn ws z a -> mr b = MAcc q r c ->
      prefix_by R (fst (if stun q then ([q], Some (r ++ concat rs)) else if c then ([q], None)
                        else let (qs, t) := rloop f r rs in (q :: qs, t))) (map view (treqs ftun ws)) /\
      (forall tun, snd (if stun q then ([q], Some (r ++ concat rs)) else if c then ([q], None)
                        else let (qs, t) := rloop f r rs in (q :: qs, t)) = Some tun -> tun = z)).
    { intros rs b q r c Hb E. pose proof (Hs _ (concat rs) _ _ _ E) as E'. rewrite Hb in E'.
      destruct ws as [|w ws'].
      { exfalso. exact (tail_noacc a Ta b (concat rs) (eq_sym Hb) q r c E). }
      inversion Hws as [|? ? Hw Hws']; subst. cbn [tconn treqs map] in *.
      destruct (proj2 Hf _ _ _ _ _ Hw E') as [Hq _].
      pose proof (Hstrict _ _ _ _ _ Hw E') as Hr.
      rewrite (Ht w q Hq). destruct (ftun w).
      - split; [apply prefix_by_cons; [exact Hq|apply prefix_by_nil]|].
        intros tun H. cbn in H. injection H as <-. exact Hr.
      - destruct c.
        + split; [apply prefix_by_cons; [exact Hq|apply prefix_by_nil]|intros tun H; discriminate H].
        + destruct (IH ws' r rs Hws' Hr) as [H1 H2].
          destruct (rloop f r rs) as [qs t]. cbn [fst snd] in *.
          split; [apply prefix_by_cons; [exact Hq|exact H1]|exact H2]. }
    revert buf Hc. induction reads as [|x reads IHr]; intros buf Hc.
    - cbn [rfeed]. destruct (mr buf) as [q r c| |] eqn:E;
        [exact (Acc [] buf q r c Hc E)| |];
        (split; [apply prefix_by_nil|intros tun H; discriminate H]).
    - cbn [rfeed]. destruct (mr buf) as [q r c| |] eqn:E.
      + exact (Acc (x :: reads) buf q r c Hc E).
      + split; [apply prefix_by_nil|intros tun H; discriminate H].
      + apply IHr. rewrite <- app_assoc. exact Hc.
  Qed.
End Reads.
