(** * FS-VI-C, FS122 and FS123 (file FS23Fields): one identifier, two
      promises; one identifier, two responses

    A promised request is known by its identifier: a Push ID, or a stream.
    What is asked for is in the fields of the promise.  If a server promises
    an identifier twice with other fields, then the identifier does not say
    which of the two requests is meant.

    For any identifiers and fields:
    - [Said_of]: what was promised of an identifier by some time;
    - [Meant]: to a response that was made for an identifier, and to a use
      for it, a reading gives one of the promises that there were;
    - [alike_apart]: if they have the same fields, then under every reading
      the response and the use are of the same request;
    - [unlike_both]: if not, then there is a reading in which they are, and
      one in which they are not.  The record does not say;
    - [never_certain]: no record of this kind shows by itself that they are
      not.

    HTTP/3: [Said3], [Known3]: there is a promise, its fields are on record,
    and all have the same ([known_is]).  [split3]: each use is wrong by the
    identifier, and stays so; or its fields are known; or some are missing or
    differ.  [conf_known3]: they are known where both ends conform.  [later3]: a promise that comes after
    the use does not change that.
    - [two_lanes]: two push streams for one Push ID break the protocol.  The
      source of an octet is that of its own response, whatever the other
      stream is for: a wrong one is found, a right one stays right;
    - [lanes_apart]: a request and a promise never have one identifier.
    HTTP/2: [Said2], [unclear2], [conf_fields2].  There the fields
    are part of the promise itself and cannot be missing ([given_said2]).

    Nothing is left out of the executions, and no execution is called a
    desync for the conflict alone.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Strings.Byte.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFXH3End HFXBackH3 TRConn3 HFH2Control HFXH2Unit HFXH2Free HFXH3Free HFXH3Units HFXH3End FSH3Push FSH3Push23 FSH3PushConf.
From FvHttp Require HFH2Frames SKH2Push SKH2PushDuty FSPush23 TRMade2 FS23H2 FS23H2Old.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** For any identifiers and fields *)
Section Any.
Context {F : Type}.
Variable Said_of : nat -> F -> Prop.       (* by the time of the use *)
Definition Alike (q : nat) : Prop := forall f f', Said_of q f -> Said_of q f' -> f = f'.
Definition Unlike (q : nat) : Prop := exists f f', Said_of q f /\ Said_of q f' /\ f <> f'.
(** [fst m]: what the response to [q] was made for; [snd m]: what it is used
    for. *)
Definition Meant (q : nat) (m : F * F) : Prop := Said_of q (fst m) /\ Said_of q (snd m).
Theorem alike_apart q : Alike q -> forall m, Meant q m -> fst m = snd m.
Proof. intros A m [H H']. exact (A _ _ H H'). Qed.
Theorem unlike_both q : Unlike q -> (exists m, Meant q m /\ fst m = snd m) /\ exists m, Meant q m /\ fst m <> snd m.
Proof. intros (f & f' & H & H' & N). split; [exists (f, f)|exists (f, f')]; split; try split; auto. Qed.
Theorem never_certain q : (exists f, Said_of q f) -> ~ forall m, Meant q m -> fst m <> snd m.
Proof. intros (f & H) N. exact (N (f, f) (conj H H) eq_refl). Qed.
Lemma alike_unlike q : Alike q -> ~ Unlike q.
Proof. intros A (f & f' & H & H' & N). exact (N (A _ _ H H')). Qed.
Lemma not_unlike q : (forall f f' : F, f = f' \/ f <> f') -> ~ Unlike q -> Alike q.
Proof. intros D N f f' H H'. destruct (D f f') as [E|E]; [exact E|destruct N; now exists f, f']. Qed.
End Any.

(** ** HTTP/3 *)
Lemma fields_dec (f f' : option (list field)) : {f = f'} + {f <> f'}.
Proof.
  assert (B : forall a b : bytes, {a = b} + {a <> b}) by (apply list_eq_dec; exact Strings.Byte.byte_eq_dec). assert (P : forall a b : field, {a = b} + {a <> b}) by (intros [a x] [b y]; destruct (B a b) as [->|N]; [destruct (B x y) as [->|N]; [now left|right; congruence]|right; congruence]).
  destruct f as [f|], f' as [f'|]; try (right; discriminate); [|now left]. destruct (list_eq_dec P f f') as [->|N]; [now left|right; congruence].
Qed.
Definition Said3 (c : list cev) (q : nat) (fs : option (list field)) : Prop := exists i txt blk, In (CX (XSay AtServer i txt (UFrame (FPromise q blk)) fs)) c.
Lemma said3_promised c q : Promised q c <-> exists fs, Said3 c q fs.
Proof. unfold Promised, Promised_on, Said3. split; [intros (i & txt & blk & fs & I); eauto|intros (fs & i & txt & blk & I); eauto 6]. Qed.
Lemma said3_more c c' q fs : Said3 c q fs -> Said3 (c ++ c') q fs.
Proof. intros (i & txt & blk & I). exists i, txt, blk. apply in_or_app. now left. Qed.
(** A use of a pushed response for the Push ID [q], at the time of [a]. *)
Definition Use3 (t : list qev) (a : list qev) (i p k q : nat) : Prop := exists b, t = a ++ QTake i p (TPush q) :: b /\ Octet t i p k.
Theorem right_said r t s a i p k q : QRun t s -> r = RUse \/ r = RTold -> Use3 t a i p k q -> RightQ r t i p k (TPush q) -> exists fs, Said3 (conn a) q fs.
Proof.
  intros R Er (b & E & O) (t0 & M & Kn & N). apply said3_promised. destruct (promised_dec q (conn a)) as [P|P]; [exact P|]. destruct N. destruct Er as [-> | ->]; exists a, (QTake i p (TPush q)), b; (split; [exact E|]; split; [eauto|]); cbn; tauto.
Qed.
(** What the record has to show of the promises of [q] (FS-F39): there is one,
    its fields are on record, and every other has the same.  [None] is a
    promise whose fields are not on record.  Nothing in an execution excludes
    it, and two of them are no evidence of one request.  [Alike] alone would
    accept them. *)
Definition Known3 (c : list cev) (q : nat) : Prop := exists F, Said3 c q (Some F) /\ forall f, Said3 c q f -> f = Some F.
(** The fields of a request that a promise on record can stand for: its own,
    and any at all if they are not there.  [m]: of the response, and of the
    use. *)
Definition Fits (f : option (list field)) (F : list field) : Prop := f = Some F \/ f = None.
Definition Real3 (c : list cev) (q : nat) (m : list field * list field) : Prop := exists f f', Said3 c q f /\ Said3 c q f' /\ Fits f (fst m) /\ Fits f' (snd m).
Theorem known_alike c q : Known3 c q -> Alike (Said3 c) q.
Proof. intros (F & _ & A) f f' X Y. now rewrite (A _ X), (A _ Y). Qed.
(** It is just what is needed for the response and the use to be for the same
    fields, whatever the promises stand for. *)
Theorem known_is c q : Promised q c -> (Known3 c q <-> forall m, Real3 c q m -> fst m = snd m).
Proof.
  intros P. split.
  - intros (F & _ & A) m (f & f' & X & Y & [Ef|Ef] & [Eg|Eg]); rewrite (A _ X) in Ef; rewrite (A _ Y) in Eg; congruence.
  - intros H. assert (No : ~ Said3 c q None).
    { intros X. specialize (H ([], [([], [])]) (ex_intro _ None (ex_intro _ None (conj X (conj X (conj (or_intror eq_refl) (or_intror eq_refl))))))). discriminate H. }
    apply said3_promised in P as ([F|] & X); [|destruct (No X)]. exists F. split; [exact X|]. intros [F'|] Y; [|destruct (No Y)].
    specialize (H (F', F) (ex_intro _ _ (ex_intro _ _ (conj Y (conj X (conj (or_introl eq_refl) (or_introl eq_refl))))))). cbn in H. now rewrite H.
Qed.
(** Each use is wrong by the identifier, and stays so; or the fields are
    known; or the record does not say: fields are missing, or there are two. *)
Theorem split3 t s a i p k q : QRun t s -> Use3 t a i p k q -> (~ RightQ RUse t i p k (TPush q) /\ AstrayQ RUse t) \/
  RightQ RUse t i p k (TPush q) /\ (Known3 (conn a) q \/ Said3 (conn a) q None \/ exists F F', Said3 (conn a) q (Some F) /\ Said3 (conn a) q (Some F') /\ F <> F').
Proof.
  intros R U. pose proof U as (b & E & O). assert (T : Takes t i p (TPush q)) by (unfold Takes; rewrite E; apply in_elt).
  destruct (right_dec RUse t s i p k (TPush q) R O) as [Y|N]; [right|left; split; [exact N|now exists i, p, (TPush q), k]]. split; [exact Y|].
  destruct (right_said RUse _ _ _ _ _ _ _ R (or_introl eq_refl) U Y) as (f0 & H0).
  assert (L : exists l, forall fs, In fs l <-> Said3 (conn a) q fs).
  { exists (flat_map (fun e => match e with CX (XSay AtServer _ _ (UFrame (FPromise q' _)) fs) => if q' =? q then [fs] else [] | _ => [] end) (conn a)). intros fs. rewrite in_flat_map. split.
    - intros (e & I & J). destruct e as [[[] i' txt [|f| |] fs'| | | | | | | |]| |]; try contradiction J. destruct f; try contradiction J. destruct (Nat.eqb_spec id q) as [->|]; [|contradiction J]. destruct J as [<-|[]]. eexists _, _, _. exact I.
    - intros (i' & txt & blk & I). eexists. split; [exact I|]. cbn. rewrite Nat.eqb_refl. now left. }
  destruct L as (l & L). destruct (in_dec fields_dec None l) as [I|No]; [right; left; now apply L|]. destruct f0 as [F|]; [|destruct No; now apply L].
  destruct (Forall_Exists_dec (fun f => f = Some F) (fun f => fields_dec f (Some F)) l) as [A|X].
  - left. exists F. split; [exact H0|]. intros f H. apply L in H. exact (proj1 (Forall_forall _ _) A _ H).
  - right; right. apply Exists_exists in X as (f & I & Ne). destruct f as [F'|]; [|destruct (No I)]. exists F', F. split; [now apply L|]. split; [exact H0|congruence].
Qed.
Theorem known_out c q : Known3 c q -> ~ Said3 c q None /\ ~ exists F F', Said3 c q (Some F) /\ Said3 c q (Some F') /\ F <> F'.
Proof. intros (F & _ & A). split; [intros X; discriminate (A _ X)|intros (G & G' & X & Y & N); apply A in X, Y; congruence]. Qed.
(** Of the third kind the record does not say: [unlike_both]. *)
Theorem unclear3 c q : Unlike (Said3 c) q -> (exists m, Meant (Said3 c) q m /\ fst m = snd m) /\ exists m, Meant (Said3 c) q m /\ fst m <> snd m.
Proof. apply unlike_both. Qed.
Theorem conf_fields3 P o v r cfg c q : PushConf P o v r cfg c -> Alike (Said3 c) q.
Proof.
  intros (_ & C) f f' (i & txt & blk & I) (i' & txt' & blk' & I'). destruct (push_parts _ _ _ _ _ _ _ (C AtServer)) as (_ & _ & U & _). apply (U q i txt blk _ i' txt' blk'); apply filter_In; (split; [assumption|reflexivity]).
Qed.
Theorem conf_known3 P o v r cfg c q : PushConf P o v r cfg c -> Promised q c -> Known3 c q.
Proof.
  intros C Pr. apply said3_promised in Pr as (f & X). assert (N : f <> None).
  { destruct X as (i & txt & blk & I). apply in_split in I as (a & b & E). rewrite E in C. exact (proj2 (proj2 (proj2 (proj2 (promise_rules _ _ _ _ _ _ _ _ _ _ _ _ C))))). }
  destruct f as [F|]; [|destruct (N eq_refl)]. exists F. split; [exact X|]. intros f' Y. exact (conf_fields3 _ _ _ _ _ _ _ C _ _ Y X).
Qed.
(** What is promised after the use does not count. *)
Theorem later3 c c' q : Alike (Said3 (c ++ c')) q -> Alike (Said3 c) q.
Proof. intros A f f' H H'. apply A; now apply said3_more. Qed.
Theorem known_later c c' q : Known3 (c ++ c') q -> Promised q c -> Known3 c q.
Proof.
  intros (F & _ & A) P. apply said3_promised in P as (f & X). pose proof (A _ (said3_more _ _ _ _ X)) as E. subst f. exists F. split; [exact X|]. intros f Y. apply A. now apply said3_more.
Qed.
(** Two push streams of one Push ID. *)
Theorem two_lanes r t s i j p p' k k' q t0 t0' : QRun t s -> i <> j -> Push_lane (conn t) i q -> Push_lane (conn t) j q ->
  Takes t i p (TPush q) -> Octet t i p k -> Made t k (Some (TPush q)) t0 -> Ready r t i p (TPush q) t0 -> forall src, Takes t j p' (TPush q) -> Octet t j p' k' -> Made t k' src t0' ->
  RightQ r t i p k (TPush q) /\ (src <> Some (TPush q) -> AstrayQ r t /\ ~ RightQ r t j p' k' (TPush q)).
Proof.
  intros R _ _ _ T O M Rd src T' O' M'. split; [now exists t0|]. intros N. assert (Nr : ~ RightQ r t j p' k' (TPush q)) by (intros (t1 & M1 & _); destruct (made_one _ _ _ _ _ _ M' M1) as [E _]; exact (N E)). split; [now exists j, p', (TPush q), k'|exact Nr].
Qed.
Theorem lanes_apart i : is_req i -> own_uni i = false.
Proof. unfold own_uni. intros H. change (i mod 4 = 0) in H. now rewrite H. Qed.

(** ** HTTP/2 *)
Local Abbreviation Promise_ q fs := (HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Promise q) fs)).
Definition Said2 (c : list iev) (q : nat) (fs : list field) : Prop := exists i txt, In (ISay Server txt (Some (i, Promise_ q fs))) c.
Lemma said2_more c c' q fs : Said2 c q fs -> Said2 (c ++ c') q fs.
Proof. intros (i & txt & I). exists i, txt. apply in_or_app. now left. Qed.
Theorem conf_fields2 v r pol limit c q : SKH2Push.PConf v r pol limit c -> Alike (Said2 c) q.
Proof.
  intros C f f' (i & txt & I) (i' & txt' & I'). apply in_split in I as (a & b & E). rewrite E in I'.
  assert (P : forall a0 i0 t0 f0, In (ISay Server t0 (Some (i0, Promise_ q f0))) a0 -> SKH2Push.Promised q a0) by (intros a0 i0 t0 f0 J; exists i0; now exists t0, f0).
  apply in_app_or in I' as [J|[J|J]].
  - rewrite E in C. destruct (SKH2Push.promise_once _ _ _ _ _ _ _ _ _ _ C (P _ _ _ _ J)).
  - now injection J.
  - apply in_split in J as (b1 & b2 & ->). rewrite E, app_comm_cons, app_assoc in C. destruct (SKH2Push.promise_once _ _ _ _ _ _ _ _ _ _ C). apply (P _ i txt f). apply in_elt.
Qed.
Theorem unclear2 c q : Unlike (Said2 c) q -> (exists m, Meant (Said2 c) q m /\ fst m = snd m) /\ exists m, Meant (Said2 c) q m /\ fst m <> snd m.
Proof. apply unlike_both. Qed.
Theorem given_said2 c q : FSPush23.Given c q -> exists fs, Said2 c q fs.
Proof.
  intros (i & a & z & I). apply SKH2PushDuty.prows_in in I as (l1 & txt & fs & l2 & E & _). exists fs, i, txt. assert (J : In (txt, Some (i, Promise_ q fs)) (isaid Server c)) by (rewrite E; apply in_elt).
  unfold isaid in J. apply in_flat_map in J as (e & Ie & J). destruct e; cbn in J; try contradiction J. destruct who; cbn in J; [destruct J|]. destruct J as [J|[]]. injection J as -> ->. exact Ie.
Qed.
