(** * FS-VI-B, FS116 (file FSPush23Use): one reading for the pushes of HTTP/2
      and of HTTP/3

    Over HTTP/2 the candidate asks that the promise is there when the octet
    is sent ([SKH2PushDuty.PRight false], [FSPush23.At_sending]).  Over
    HTTP/3 the candidate asks that it is there when the octet is used
    ([FSH3Push.RUse]).  Here the second is put beside the first over HTTP/2
    too.  [FSPush23.Viol23] is not changed: it goes by the time of sending,
    and [UAstray] is to compare with it.

    HTTP/2:
    - [UAstray]: a use of a wrong source, by the time of the use;
    - [send_use2]: what is right by the time of sending is right by the time
      of the use, of every execution.  The server's octets are one line, so
      nothing is read that was sent after what is used;
    - [same_use2]: where both ends conform and the client uses by the
      stream, the two are one.  So no verdict of SD 2.3 on such a connection
      changes ([verdict_use2]);
    - [use_stays2]: and it is not taken back by what comes.

    HTTP/3:
    - [same_use3]: where the server promises before it opens the push stream,
      and the client uses by the lane, the same two readings are one.

    So the time of sending is in the rules of the protocol and not in the
    meaning of a wrong source: where the order is a rule, the two readings
    are one, and where it is none the later one is left.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Free TRUnits2 TRFreeTwo TRMade2 FSH2Local FSH2Conf SKH2Push SKH2PushDuty.
From FvHttp Require HFXBackH3 FSPush23 HFHpack HFH3Control HFXBackH3 FSH3Local FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** HTTP/2 *)
Definition Blind_use (t : list rev2) (p n : nat) : Prop := exists a n' b, t = a ++ RTake p n' :: b /\ ~ FSPush23.Given (conn a) n.
Definition URight (t : list rev2) (p k n : nat) : Prop := exists t0, Made t k (Some n) t0 /\ (Begun2 n (conn t0) \/ FSPush23.Given (conn t) n /\ ~ Blind_use t p n).
Definition UAstray (t : list rev2) : Prop := exists p n k, Takes t p n /\ Octet t p k /\ ~ URight t p k n.
(** What is used at some point had been written by then. *)
Lemma used_written t s a p n b : PRun t s -> t = a ++ RTake p n :: b -> p < at2 (conn a).
Proof.
  intros R ->. change (RTake p n :: b) with ([RTake p n] ++ b) in R. rewrite app_assoc in R. destruct (prun_front _ _ _ R) as (s0 & R0). destruct (p_there _ _ p n R0 ltac:(apply in_or_app; right; now left)) as (j & H).
  destruct (prun_front _ _ _ R0) as (s1 & R1). rewrite conn_app in H. cbn [conn flat_map app] in H. rewrite app_nil_r in H. exact (took_written2 _ _ (j, false) _ _ (prun_i _ _ R1) (conj eq_refl H)).
Qed.
Theorem send_use2 t s p k n : PRun t s -> PRight false t p k n -> URight t p k n.
Proof.
  intros R (t0 & M & [B|(i & a & z & P & L)]); exists t0; (split; [exact M|]); [now left|right]. split; [now exists i, a, z|]. intros (x & n' & y & E & N). pose proof (used_written _ _ _ _ _ _ R E) as W. apply N.
  rewrite E, conn_app in P. apply promise_new_at in P as [P|P]; [now exists i, a, z|lia].
Qed.
Corollary astray_use2 t s : PRun t s -> UAstray t -> PAstray false t.
Proof. intros R (p & n & k & T & O & N). exists p, n, k. split; [exact T|]. split; [exact O|]. intros X. exact (N (send_use2 _ _ _ _ _ R X)). Qed.
Section Conform.
Variables (v : endpoint -> FSH2Local.level) (r : endpoint -> FSH2Local.reading_of) (pol : endpoint -> HFHpack.policy) (limit : endpoint -> BinInt.Z).
Local Abbreviation PC := (PConf21 v r pol limit).
Theorem same_use2 t : PC t -> By_filing t -> (UAstray t <-> PAstray false t).
Proof.
  intros C F. pose proof C as ((s & R) & _). split; [exact (astray_use2 _ _ R)|]. intros (p & n & k & T & (i & S) & N). pose proof (p_filed _ _ _ _ _ _ R (pc_co _ _ _ _ _ C Client) S (F _ _ T)) as ->.
  exists p, i, k. split; [exact T|]. split; [now exists i|]. intros (t0 & M & [B|[G _]]); apply N; exists t0; (split; [exact M|]); [now left|]. exact (pushed_stands _ _ _ _ _ _ _ _ _ C (FSPush23.given_promised _ _ G) S).
Qed.
Corollary verdict_use2 t : PC t -> By_filing t -> (FSPush23.Viol23 t <-> UAstray t).
Proof. intros C F. unfold FSPush23.Viol23. rewrite (push_verdict _ _ _ _ false _ C). symmetry. now apply same_use2. Qed.
End Conform.
Theorem use_stays2 x y s : PRun (x ++ y) s -> UAstray x -> UAstray (x ++ y).
Proof.
  intros R (p & n & k & T & O & N). destruct (prun_front _ _ _ R) as (s0 & R0). destruct (p_made _ _ _ _ R0 O) as (src & t0 & M0). exists p, n, k. split; [apply in_or_app; now left|]. split; [destruct O as (i & S); exists i; now apply spoken_stays|]. intros (t1 & M & H). apply N.
  destruct (made_one _ _ _ _ _ _ M (made_stays _ y _ _ _ M0)) as [E1 E2]. subst src t0. exists t1. split; [exact M0|]. destruct H as [B|[G U]]; [now left|right]. apply in_split in T as (a & b & E).
  assert (Ga : FSPush23.Given (conn a) n). { destruct (FSPush23.given_dec (conn a) n) as [Ga|Ga]; [exact Ga|]. destruct U. exists a, n, (b ++ y). split; [now rewrite E, <- app_assoc|exact Ga]. }
  split; [rewrite E, conn_app; now apply FSPush23.given_more|]. intros (a' & n' & b' & E' & N'). apply U. exists a', n', (b' ++ y). split; [now rewrite E', <- app_assoc|exact N'].
Qed.

(** ** HTTP/3 *)
Import HFH3Control HFXBackH3 FSH3Push FSH3Push23 FSH3PushConf FSH3PushMsg.
Theorem same_use3 P v r cfg t s : FSH3Push.QRun t s -> PushConf P PromiseFirst v r cfg (FSH3Push.conn t) -> By_lane t -> (AstrayQ RSend t <-> AstrayQ RUse t).
Proof.
  intros R C By. split; [|exact (proj1 (astray_chain _ _ R))]. intros A. apply (send_exact _ _ R) in A as [A|(i & p & q & k & T & O & _ & (a & e & b & E & (k' & txt & u & fs & -> & _) & N))]; [exact A|exfalso]. apply N.
  destruct (By _ _ _ T) as [B1 B2]. assert (L : exists q', Push_lane (FSH3Push.conn t) i q'). { destruct (octet_where P PromiseFirst v r cfg t s R C _ _ _ O) as [Q|L]; [discriminate (B1 Q)|exact L]. }
  destruct L as (q' & L). pose proof (B2 _ (seen_used P PromiseFirst v r cfg t s R C _ _ _ _ T L)) as Q. injection Q as <-.
  pose proof C as C0. rewrite E, FSH3Push.conn_app in C0. cbn [FSH3Push.conn flat_map app] in C0. destruct (head_rules _ _ _ _ _ _ _ _ C L) as [Np _].
  destruct (put_known _ _ _ _ _ _ R E) as [_ Q]. change (reply_lane i && HFXBackH3.message_frame u = true) in Q. apply andb_true_iff in Q as [_ Mf]. destruct u as [|g| |]; try discriminate Mf.
  destruct (frame_after_id _ _ _ _ _ _ _ _ _ _ _ C0 Np) as (q' & L'). apply push_front in C0.
  assert (q' = q) as -> by (refine (one_push_id (FSH3Push.conn t) i _ _ _ L); rewrite E, FSH3Push.conn_app; now apply push_lane_stays). exact (first_promised _ _ _ _ _ _ _ C0 L').
Qed.
