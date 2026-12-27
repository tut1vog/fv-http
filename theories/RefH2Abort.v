(** Why an HTTP/2 connection is given up.

    The program reads with two readers, HF's audit [observe] and its own,
    and gives up as soon as one of them does not go on. [ground2] tells
    the reasons apart. The first three show what came from the peer: a
    preface that is not HTTP/2's, a frame that HF's envelope calls an
    error, a frame that the audit does not take. The audit is sound and not
    complete, so the third does not prove a fault of the peer, and neither
    do the others; nothing is sent that says so: the connection is closed
    without a GOAWAY and without an error code. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFH2State HFH2AuditSession RefH2 RefH2Message RefH2Watch RefH2Run RefH2Conform.
From FvHttp Require HFH2Envelope.
Import ListNotations.

Inductive ground2 m (y : bytes) : Prop :=
| G2_magic : k_magic (m_link m) = true -> (forall z, k_rest (m_link m) ++ y <> magic ++ z) -> (forall z, (k_rest (m_link m) ++ y) ++ z <> magic) -> ground2 m y
| G2_envelope x ps z f : x = k_rest (m_link m) ++ y \/ k_rest (m_link m) ++ y = magic ++ x -> carried x ps z -> HFH2Envelope.extract 16384%Z z = HFH2Envelope.Error f -> ground2 m y
| G2_frame x ps z h pl rest l v : x = k_rest (m_link m) ++ y \/ k_rest (m_link m) ++ y = magic ++ x -> carried x ps z ->
    HFH2Envelope.extract 16384%Z z = HFH2Envelope.Packet h pl rest -> Kept (m_who m) (judge (m_who m)) (l ++ map (fun p => (Remote,fst p,snd p)) ps) v ->
    observe (m_who m) (judge (m_who m)) Remote h pl v = None -> ground2 m y
(** Every frame passed the audit, and the program's own part ends here:
    it does not handle what was sent, or what it would answer did not pass
    its own audit. *)
| G2_own k : hear (m_who m) (judge (m_who m)) y (m_link m) = Some k -> ground2 m y.

Lemma extract_shorter x h pl rest : HFH2Envelope.extract 16384%Z x = HFH2Envelope.Packet h pl rest -> length rest < length x.
Proof.
  destruct x as [|a [|b [|c [|t [|f [|i [|j [|k [|l x]]]]]]]]]; try discriminate. cbn [HFH2Envelope.extract].
  destruct (HFH2Envelope.check _ _); [discriminate|]. cbv zeta. destruct (Nat.ltb _ _); [discriminate|]. intros [= _ _ <-]. rewrite length_skipn. match goal with |- ?a - ?b < _ => generalize b end. intros n. cbn [length]. lia.
Qed.
Lemma hear_stops who app fuel : forall x w l, length x < fuel -> Kept who app l w -> hear_frames fuel who app x w = None ->
  exists ps z, carried x ps z /\ ((exists f, HFH2Envelope.extract 16384%Z z = HFH2Envelope.Error f) \/
    exists h pl rest v, HFH2Envelope.extract 16384%Z z = HFH2Envelope.Packet h pl rest /\ Kept who app (l ++ map (fun p => (Remote,fst p,snd p)) ps) v /\ observe who app Remote h pl v = None).
Proof.
  induction fuel as [|n IH]; intros x w l L K H; [lia|]. cbn [hear_frames] in H. destruct (HFH2Envelope.extract _ _) as [|f|h pl rest] eqn:E; [discriminate| |].
  - exists [],x. split; [constructor|]. left. eauto.
  - destruct (observe _ _ _ _ _ _) as [v|] eqn:O.
    + pose proof (extract_shorter _ _ _ _ E) as Lr. pose proof (K_step _ _ _ _ _ _ _ _ K (observed _ _ _ _ _ _ _ O)) as K'.
      assert (Lr' : length rest < n) by lia. destruct (IH _ _ _ Lr' K' H) as (ps & z & C & D). exists ((h,pl) :: ps),z. split; [econstructor; eauto|]. rewrite <- app_assoc in D. exact D.
    + exists [],x. split; [constructor|]. right. exists h,pl,rest,w. split; [exact E|]. cbn [map]. rewrite app_nil_r. auto.
Qed.
Lemma expect_other p : forall x e, expect false p x = HFH2Control.Failed e -> (forall z, x <> p ++ z) /\ forall z, x ++ z <> p.
Proof.
  induction p as [|a p IH]; intros x e; cbn [expect]; [discriminate|]. destruct x as [|b x]; [discriminate|]. destruct (byte_eqb a b) eqn:E.
  - intros H. destruct (IH _ _ H) as [A B]. split; intros z Z; cbn [app] in Z; injection Z as _ Z; [exact (A _ Z)|exact (B _ Z)].
  - intros _. split; intros z Z; cbn [app] in Z; injection Z as Z _; subst b; rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in E; discriminate.
Qed.
Lemma step_grounded m y : linked (m_who m) (judge (m_who m)) (m_link m) -> mux_step m y = None -> ground2 m y.
Proof.
  intros [(l & K & _)] E. destruct (hear (m_who m) (judge (m_who m)) y (m_link m)) as [k|] eqn:H; [now apply (G2_own m y k)|]. clear E. unfold hear in H.
  assert (G : forall x, (x = k_rest (m_link m) ++ y \/ k_rest (m_link m) ++ y = magic ++ x) ->
    match hear_frames (Datatypes.S (length x)) (m_who m) (judge (m_who m)) x (k_watch (m_link m)) with
    | Some (w,r) => Some (Link w (k_heard (m_link m) ++ y) false r (k_said (m_link m)) (k_left (m_link m))) | None => None end = None -> ground2 m y).
  { intros x X F. match type of F with context [hear_frames ?f ?a ?b ?x ?q] => destruct (hear_frames f a b x q) as [[w r]|] eqn:Q end; [discriminate|].
    destruct (hear_stops _ _ _ _ _ _ (Nat.lt_succ_diag_r _) K Q) as (ps & z & C & [(f & D)|(h & pl & rest & v & D1 & D2 & D3)]); [eapply G2_envelope; eauto|eapply G2_frame; eauto]. }
  destruct (k_magic (m_link m)) eqn:M; [|apply (G _ (or_introl eq_refl) H)]. destruct (expect _ _ _) as [|e|[] z] eqn:P; [discriminate| |].
  - destruct (expect_other _ _ _ P) as [A B]. now apply G2_magic.
  - apply expect_exact in P. apply (G z); [right; exact P|exact H].
Qed.
(** What the run has at the moment it gives up: an event with a ground, or
    the end of the connection while the client waits for its answers; and
    nothing is written from then on. *)
Theorem gives_up m0 t m : opened m0 -> runs m0 t m -> m_phase m = Failed ->
  exists t1 m1 a t2, t = t1 ++ a :: t2 /\ runs m0 t1 m1 /\ m_phase m1 = Live /\ wrote t2 = [] /\
    ((exists y, a = Inn y /\ ground2 m1 y) \/ (a = End /\ m_who m1 = Client)).
Proof.
  intros O R. induction R as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N]; intros F.
  - exfalso. destruct O as [O|(js & O)]; [unfold mux_server in O; destruct (say _ _ _ _); [|discriminate]; injection O as <-; discriminate|].
    unfold mux_client in O. destruct (h2_open _); [|discriminate]; destruct (strip _ _); [|discriminate]. destruct (say _ _ _ _); [|discriminate]. destruct (aims _ _); [|discriminate]. injection O as <-. discriminate.
  - exfalso. unfold mux_next in N. unfold mux_did in F. destruct (m_phase m) eqn:P; [discriminate F|discriminate F|discriminate N].
  - unfold mux_next in N. unfold mux_did in F. destruct (m_phase m) eqn:P; [|destruct (k_left _); [destruct (m_show m)|]; discriminate|discriminate].
    destruct (k_left (m_link m)); [|discriminate]. destruct (mux_step m y) as [v|] eqn:S.
    + destruct (step_facts _ _ _ S) as [(_ & _ & Nf) _ _ _ _ _ _]. contradiction.
    + exists t,m,(Inn y),[]. split; [reflexivity|]. split; [exact R|]. split; [exact P|]. split; [reflexivity|]. left. exists y. split; [reflexivity|]. apply step_grounded; [|exact S].
      exact (he_link _ _ (runs_held _ _ _ O R)).
  - unfold mux_next in N. unfold mux_did in F. destruct (m_phase m) eqn:P; [|destruct (k_left _); [destruct (m_show m)|]; discriminate|discriminate].
    destruct (m_who m) eqn:W; [|discriminate]. exists t,m,End,[]. auto 10.
  - exfalso. unfold mux_next in N. cbn [mux_shown m_phase] in F. rewrite F in N. discriminate.
Qed.
