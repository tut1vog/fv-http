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

    HTTP/3: [Said3].  [split3]: each use is wrong by the identifier, and
    stays so; or its fields are clear; or they are not.  [conf_fields3]:
    they are where both ends conform.  [later3]: a promise that comes after
    the use does not change that.
    - [two_lanes]: two push streams for one Push ID break the protocol.  The
      source of an octet is that of its own response, whatever the other
      stream is for: a wrong one is found, a right one stays right;
    - [lanes_apart]: a request and a promise never have one identifier.
    HTTP/2: [Said2], [unclear2], [conf_fields2].

    Nothing is left out of the executions, and no execution is called a
    desync for the conflict alone.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require Strings.Byte.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFXH3End HFXBackH3 TRConn3 HFH2Control HFXH2Unit HFXH2Free HFXH3Free HFXH3Units HFXH3End FSH3Push FSH3Push23 FSH3PushConf.
From FvHttp Require HFH2Frames SKH2Push FSPush23 TRMade2 FS23H2 FS23H2Old.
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
Theorem split3 t s a i p k q : QRun t s -> Use3 t a i p k q -> (~ RightQ RUse t i p k (TPush q) /\ AstrayQ RUse t) \/
  RightQ RUse t i p k (TPush q) /\ ((forall m, Meant (Said3 (conn a)) q m -> fst m = snd m) \/ ~ Alike (Said3 (conn a)) q).
Proof.
  intros R U. pose proof U as (b & E & O). assert (T : Takes t i p (TPush q)) by (unfold Takes; rewrite E; apply in_elt).
  destruct (right_dec RUse t s i p k (TPush q) R O) as [Y|N]; [right|left; split; [exact N|now exists i, p, (TPush q), k]]. split; [exact Y|].
  assert (D : forall f f' : option (list field), {f = f'} + {f <> f'}) by (intros f f'; apply fields_dec).
  assert (X : Alike (Said3 (conn a)) q \/ ~ Alike (Said3 (conn a)) q); [|destruct X as [X|X]; [left; exact (alike_apart _ _ X)|now right]].
  assert (L : exists l, forall fs, In fs l <-> Said3 (conn a) q fs).
  { exists (flat_map (fun e => match e with CX (XSay AtServer _ _ (UFrame (FPromise q' _)) fs) => if q' =? q then [fs] else [] | _ => [] end) (conn a)). intros fs. rewrite in_flat_map. split.
    - intros (e & I & J). destruct e as [[[] i' txt [|f| |] fs'| | | | | | | |]| |]; try contradiction J. destruct f; try contradiction J. destruct (Nat.eqb_spec id q) as [->|]; [|contradiction J]. destruct J as [<-|[]]. eexists _, _, _. exact I.
    - intros (i' & txt & blk & I). eexists. split; [exact I|]. cbn. rewrite Nat.eqb_refl. now left. }
  destruct L as (l & L). assert (Y' : (forall f f', In f l -> In f' l -> f = f') \/ exists f f', In f l /\ In f' l /\ f <> f').
  { clear L. induction l as [|f l IH]; [left; intros f f' []|]. destruct IH as [IH|(g & g' & I & I' & Ne)]; [|right; exists g, g'; cbn; auto]. destruct l as [|g l]; [left; now intros f1 f2 [<-|[]] [<-|[]]|]. destruct (D f g) as [->|Ne]; [left|right; exists f, g; cbn; auto].
    intros f1 f2 [<-|I1] [<-|I2]; auto; apply IH; cbn; auto. }
  destruct Y' as [Y'|(f & f' & I & I' & Ne)]; [left; intros f f' H H'; apply Y'; now apply L|right; intros A; apply Ne, A; now apply L].
Qed.
(** Of the third kind the record does not say: [unlike_both]. *)
Theorem unclear3 c q : Unlike (Said3 c) q -> (exists m, Meant (Said3 c) q m /\ fst m = snd m) /\ exists m, Meant (Said3 c) q m /\ fst m <> snd m.
Proof. apply unlike_both. Qed.
Theorem conf_fields3 P o v r cfg c q : PushConf P o v r cfg c -> Alike (Said3 c) q.
Proof.
  intros (_ & C) f f' (i & txt & blk & I) (i' & txt' & blk' & I'). destruct (push_parts _ _ _ _ _ _ _ (C AtServer)) as (_ & _ & U & _). apply (U q i txt blk _ i' txt' blk'); apply filter_In; (split; [assumption|reflexivity]).
Qed.
(** What is promised after the use does not count. *)
Theorem later3 c c' q : Alike (Said3 (c ++ c')) q -> Alike (Said3 c) q.
Proof. intros A f f' H H'. apply A; now apply said3_more. Qed.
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
