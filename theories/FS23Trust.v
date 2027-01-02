(** * FS-VI-C, FS123 (file FS23Trust): which safe verdicts may be relied on

    A direct connection with no desync and no open end is [Safe23_of].  If the
    client used a pushed response for an identifier that had been promised for
    two different requests, or the fields of a promise are not on record, then
    that verdict is by the identifier alone, and the record does not say which
    request was meant ([FS23Fields.unlike_both], [FS23Fields.known_is]).
    So it is not to be passed on as a finding that the connection was safe.

    - [Clear_of]: no use of a pushed response is of that kind: over HTTP/3, a
      promise was there, with its fields on record, and every promise of the
      Push ID had the same.  That the client has decoded them is not asked.  It is about
      the record, and no state beside the three;
    - [Trusted_of]: [Safe23_of] and [Clear_of];
    - [trusted_means2], [trusted_means3]: then a use and its response are for the same fields,
      and these are on record;
    - [clear_front]: what is clear was so at every moment before;
    - [conf_clear2], [conf_clear3]: both ends conform: it is clear
      (over HTTP/3, unless it is used before any promise, a desync);
      [conf_trusted2], [conf_trusted3]: so safe is enough there;
    - [old_trusted]: an execution of SD 2.2 is clear, so what was safe there
      may be relied on as before;
    - [covered_clear]: so is every connection of an execution with an
      intermediary that is [Covered]; so [Sd23_safe] needs nothing besides.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFConn HFXInst HFXOctets QARead QABound HFH2Control HFXH2Free HFXH3Free HFXBackH3 TRHop TRCommon TRGate TRDesync TRUnits TRSpots TRRelay TRSides TRTalk TRLink TRLinks FSEnd FSEnd21 FSCandSide FSCandState FSJoin FSJoinState FSJoinAsk FSJoinGap FSH3Side FSFinal FSFinalNine FS23Move FS23H2 FS23H2Old FSH3Push FSH3Push23 FSH3PushConf FS23Narrow FS23Kept FS23Fields FS23Nine.
From FvHttp Require TRMade1 TRMade2 TRMade3 HXMade3 SKH2Push FSPush23.
Import ListNotations.
Set Default Goal Selector "!".

(** ** HTTP/2 and HTTP/3 *)
Definition Use2 (t a : list hev) (p k q : nat) : Prop := exists b, t = a ++ HTake p (TPush q) :: b /\ Octet2 t p k.
Definition Clear2 (t : list hev) : Prop := forall a p k q, Use2 t a p k q -> Alike (Said2 (hconn a)) q.
Definition Clear3 (t : list qev) : Prop := forall a i p k q, Use3 t a i p k q -> Known3 (FSH3Push.conn a) q.
Lemma alike_less {F} (S S' : nat -> F -> Prop) q : (forall f, S q f -> S' q f) -> Alike S' q -> Alike S q.
Proof. intros H A f f' X Y. apply A; auto. Qed.
Theorem conf_clear2 v r pol limit t : SKH2Push.PConf v r pol limit (hconn t) -> Clear2 t.
Proof.
  intros C a p k q (b & E & _). apply (alike_less _ (Said2 (hconn t))); [|exact (conf_fields2 _ _ _ _ _ _ C)]. intros f S. rewrite E, hconn_app. now apply said2_more.
Qed.
(** Over HTTP/3 a conforming server may be used too early, before there is a
    promise.  That is a desync, and no promise is there to know. *)
Theorem conf_clear3 P o v r cfg t s : QRun t s -> PushConf P o v r cfg (FSH3Push.conn t) -> ~ AstrayQ RUse t -> Clear3 t.
Proof.
  intros R C N a i p k q U. pose proof U as (b & E & O). assert (Y : RightQ RUse t i p k (TPush q)).
  { destruct (right_dec RUse t s i p k (TPush q) R O) as [Y|Nr]; [exact Y|]. destruct N. exists i, p, (TPush q), k. split; [unfold Takes; rewrite E; apply in_elt|auto]. }
  apply (right_said RUse _ _ _ _ _ _ _ R (or_introl eq_refl) U), said3_promised in Y. rewrite E, FSH3Push.conn_app in C. apply push_front in C. exact (conf_known3 _ _ _ _ _ _ _ C Y).
Qed.
Lemma unused2 t : (forall p q, ~ In (HTake p (TPush q)) t) -> Clear2 t.
Proof. intros N a p k q (b & E & _). destruct (N p q). rewrite E. apply in_elt. Qed.
Lemma unused3 t : (forall i p q, ~ In (QTake i p (TPush q)) t) -> Clear3 t.
Proof. intros N a i p k q (b & E & _). destruct (N i p q). rewrite E. apply in_elt. Qed.

(** ** The three versions *)
Section Three.
Variables (r : rule) (cc : ccfg) (sc : scfg).
Local Abbreviation E := (engine23_of r cc sc).
Local Abbreviation E0 := (engine_of r cc sc).
Definition Clear_of (v : version) : list (g_ev (E v)) -> Prop := match v with Http1 => fun _ => True | Http2 => Clear2 | Http3 => Clear3 end.
Definition Trusted_of (v : version) (t : list (g_ev (E v))) : Prop := Safe23_of r cc sc v t /\ Clear_of v t.
Theorem clear_front v t t' : Clear_of v (t ++ t') -> Clear_of v t.
Proof.
  destruct v; cbn [Clear_of]; [auto| |].
  - intros C a p k q (b & E' & O). apply (C a p k q). exists (b ++ t'). split; [rewrite E', <- app_assoc; reflexivity|now apply octet2_more].
  - intros C a i p k q (b & E' & O). apply (C a i p k q). exists (b ++ t'). split; [rewrite E', <- app_assoc; reflexivity|now apply octet_more].
Qed.
Theorem old_clear v t : Clear_of v (into r cc sc v t).
Proof.
  destruct v; cbn [Clear_of]; [exact I| |].
  - apply unused2. intros p q I. unfold into in I. apply in_map_iff in I as (e & X & _). destruct e; discriminate X.
  - apply unused3. intros i p q I. unfold into in I. apply in_map_iff in I as (e & X & _). destruct e as [m|]; [destruct m|]; cbn in X; try discriminate X. all: repeat match type of X with context [match ?y with _ => _ end] => destruct y end; discriminate X.
Qed.
Theorem old_trusted v t : g_run (E0 v) t -> Keeps_of r cc sc v t -> g_good (E0 v) t -> (Trusted_of v (into r cc sc v t) <-> ~ Desync_on (sideF_of r cc sc v t) /\ ~ Unsettled_of v r cc sc t).
Proof.
  intros R K G. destruct (one_same r cc sc v t R K G) as (_ & _ & D & O). unfold Trusted_of, Safe23_of. rewrite D, O. pose proof (old_clear v t). tauto.
Qed.
Theorem plain_clear v t : Plain_of r cc sc v t -> Clear_of v t.
Proof. destruct v; cbn [Plain_of Clear_of]; [auto| |]; [intros (_ & _ & N)|intros (_ & _ & _ & _ & N)]; [now apply unused2|now apply unused3]. Qed.
End Three.

(** Where both ends conform a safe verdict may be relied on. *)
Theorem conf_trusted2 r cc sc v rd pol limit t : SKH2Push.PConf v rd pol limit (hconn t) -> Safe23_of r cc sc Http2 t -> Trusted_of r cc sc Http2 t.
Proof. intros C S. split; [exact S|exact (conf_clear2 _ _ _ _ _ C)]. Qed.
Theorem conf_trusted3 r cc sc P o v rd cfg t : g_run (engine23_of r cc sc Http3) t -> g_good (engine23_of r cc sc Http3) t -> PushConf P o v rd cfg (FSH3Push.conn t) -> Safe23_of r cc sc Http3 t -> Trusted_of r cc sc Http3 t.
Proof.
  intros (s & R) G C S. split; [exact S|]. apply (conf_clear3 _ _ _ _ _ _ _ R C). intros A. apply (proj1 S). apply (proj2 (desync23 RUse t s R G)). auto.
Qed.

(** What it is good for: the promise is there, its fields are on record, and
    the use and the response are for a request with these fields. *)
Theorem trusted_means2 t s a p k q : HRun t s -> ~ Astray2 t -> Clear2 t -> Use2 t a p k q -> exists F, Said2 (hconn a) q F /\ forall F', Said2 (hconn a) q F' -> F' = F.
Proof.
  intros R N C U. pose proof U as (b & E & O). assert (T : Takes2 t p (TPush q)) by (unfold Takes2; rewrite E; apply in_elt).
  assert (G : FSPush23.Given (hconn a) q).
  { destruct (FSPush23.given_dec (hconn a) q) as [G|G]; [exact G|]. destruct N. exists p, (TPush q), k. split; [exact T|]. split; [exact O|]. intros (t0 & _ & _ & L). apply L. exists a, (HTake p (TPush q)), b. eauto. }
  destruct (given_said2 _ _ G) as (F & X). exists F. split; [exact X|]. intros F' Y. exact (C _ _ _ _ U _ _ Y X).
Qed.
Theorem trusted_means3 t a i p k q : Clear3 t -> Use3 t a i p k q -> (exists F, Said3 (FSH3Push.conn a) q (Some F)) /\ forall m, Real3 (FSH3Push.conn a) q m -> fst m = snd m.
Proof.
  intros C U. pose proof (C _ _ _ _ _ U) as K. destruct K as (F & X & A). split; [now exists F|]. apply known_is; [apply said3_promised; now exists (Some F)|now exists F].
Qed.

(** ** Through an intermediary *)
Theorem covered_clear rd ru cd sd cu su vd vu t : Covered rd ru cd sd cu su vd vu t -> Clear_of rd cd sd vd (dn _ _ t) /\ forall c, Clear_of ru cu su vu (ups _ _ c t).
Proof. intros [A B]. split; [now apply plain_clear|intros c; apply plain_clear, B]. Qed.
