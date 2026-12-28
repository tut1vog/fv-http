(** * HF-X-III, HFX22 and HFX25 to HFX28 (file HFXEnds): what is over on a
      connection

    A connection does not end at one moment.  There are eight things that
    can go on or be over, each by itself ([work]): new requests begun, new
    responses generated, and in each direction octets written, octets
    arriving, messages read.  [Over a b]: at the state [b] work [a] is
    over, which is a condition on the end that does it and on nothing
    else.  A half-close, a full close, an ending seen and a client that has
    closed are different sets of these ([shut_over], [gone_over],
    [client_closed_over], [end_seen_over]).

    - [over_step], [over_run]: what is over stays so, and no event of it
      follows, whatever the two ends do;
    - [Never]: a fact that holds in no continuation.  [Done], [Never] and
      [Open] (some continuation has it) exclude each other on executions
      ([never_not_done], [open_not_never]), and the first two stay
      ([never_stays], [done_stays]), so what has once become impossible
      does not come back;
    - that one of the three always holds is not said, and for all facts at
      once it would be the excluded middle ([HFXWhole.cover_classical]);
    - [never_written], [never_arrived], [never_read], [never_begun],
      [never_generated], [never_taken]: for each work that is over, what
      had not been done by it is never done;
    - [Unread], [unread_stays]: a request sent whole and not read by a
      server that reads no more (HFX26); [Answerless], [answerless_stays]:
      a request that was read and will get no final response (HFX25);
    - [settled]: with the three works of a direction over, what was
      written, what arrived and what was read of every message are final
      (HFX27).

    Nothing here says whether that is right or wrong of anybody, and
    nothing here says that an end knows it: see [HFXEndsEx]. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFGiven HFServerRead HFClientRead HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The works *)
Inductive work := Begins_ | Generates | Writes (w : dir) | Arrives (w : dir) | Reads (w : dir).

(** The event does some of it.  Going over no octet ([XsPass a a]) is no
    reading: it is how a server stops. *)
Definition does (a : work) (e : xev) : bool :=
  match a, e with
  | Begins_, XcStart _ _ _ _ => true
  | Generates, (XsAnswer _ _ _ | XsSwitch _ _ | XsEarly _ _) => true
  | Writes ToClient, XsWrite _ | Writes ToServer, XcWrite _ => true
  | Arrives ToClient, XcArrive _ | Arrives ToServer, XsArrive _ => true
  | Reads ToClient, (XcRead _ _ _ _ _ _ | XcSkip _ _ _ _ _ _ | XcExtra _ _) => true
  | Reads ToServer, (XsTake _ _ _ _ _ _ | XsHead _ _) => true
  | Reads ToServer, XsPass a e _ => a <? e
  | _, _ => false
  end.
Definition Over (a : work) (b : cconn * sconn) : Prop :=
  let k := fst b in let s := snd b in
  match a with
  | Begins_ => c_mode k <> MSend \/ c_end k <> EOpen
  | Generates => s_write s <> WOpen
  | Writes ToClient => s_write s = WShut \/ s_write s = WGone
  | Writes ToServer => c_mode k = MClosed \/ c_mode k = MSwitched
  | Arrives ToClient => c_end k <> EOpen \/ c_mode k = MClosed
  | Arrives ToServer => s_end s <> EOpen \/ s_write s = WGone
  | Reads ToClient => c_mode k = MClosed \/ c_mode k = MSwitched
  | Reads ToServer => s_mode s = Halted \/ s_write s <> WOpen
  end.

Lemma after_mode q m : after_final q m = MClosed \/ after_final q m = m.
Proof. unfold after_final. destruct (says_close _); auto. Qed.
Theorem over_step c d a b e b' : XStep c d b e b' -> Over a b -> Over a b' /\ does a e = false.
Proof.
  destruct b as [k s]. intros (Oc & -> & Fa) H. unfold Occurs in Oc. cbn [fst snd] in *.
  destruct e; cbn [server_ev] in Oc; destruct Oc as (Oc & _); cbn [KOccurs SOccurs] in Oc; destruct a as [| |[]|[]|[]]; cbn [does Over fst snd xapply kapply sapply with_mode c_mode c_end s_write s_end s_mode] in *;
    try (split; [assumption|reflexivity]); unfold reads in *;
    try (destruct Oc as (Rd & q & os & ck & _ & _ & _ & ->); destruct fin; [destruct ck; [destruct (after_mode q (c_mode k)) as [-> | ->]| |]|destruct (says_close _)]);
    try (destruct Oc as (Rd & q & os & _ & _ & _ & _ & ->); destruct fin; [destruct (after_mode q (c_mode k)) as [-> | ->]|]);
    try (destruct Oc as (Wo & [(Mo & _ & ->)|(_ & -> & ->)]); [|split; [auto|apply Nat.ltb_irrefl]]);
    try (destruct Oc as (Wo & Rs & _); destruct H as [H|H]; [rewrite H in Rs; destruct (halted_stays _ _ _ _ _ _ _ Rs) as (X & _); discriminate X|congruence]);
    try (destruct cl); try (split; [|reflexivity]); intuition congruence.
Qed.
Theorem over_run c d a t t' b b' : XRun c d t b -> Over a b -> XRun c d (t ++ t') b' -> Over a b' /\ forall e, In e t' -> does a e = false.
Proof.
  intros R H. revert b'. induction t' as [|e t' IH] using rev_ind; intros b' R'.
  - rewrite app_nil_r in R'. rewrite (xrun_state _ _ _ _ R'), <- (xrun_state _ _ _ _ R). split; [exact H|intros ? []].
  - rewrite app_assoc in R'. destruct (xrun_last _ _ _ _ _ R') as (b1 & R1 & S). destruct (IH _ R1) as (H1 & N). destruct (over_step _ _ _ _ _ _ S H1) as (H2 & N2).
    split; [exact H2|]. intros x I. apply in_app_or in I as [I|[<-|[]]]; auto.
Qed.
(** So a record that only this work makes has no more entries. *)
Lemma no_more {A} (f : xev -> list A) a t t' : (forall e, does a e = false -> f e = []) -> (forall e, In e t' -> does a e = false) -> flat_map f (t ++ t') = flat_map f t.
Proof.
  intros F N. rewrite flat_map_app. replace (flat_map f t') with (@nil A); [apply app_nil_r|]. symmetry. induction t' as [|e t' IH]; [reflexivity|]. cbn [flat_map].
  rewrite (F e), IH; [reflexivity|intros x I; apply N; right; exact I|apply N; left; reflexivity].
Qed.
Section After.
Variables (c : ccfg) (d : scfg) (t t' : list xev) (b b' : cconn * sconn).
Hypothesis R : XRun c d t b.
Hypothesis R' : XRun c d (t ++ t') b'.
Theorem no_begun : Over Begins_ b -> begun (t ++ t') = begun t.
Proof. intros H. apply (no_more _ Begins_); [intros []; try reflexivity; discriminate|exact (proj2 (over_run _ _ _ _ _ _ _ R H R'))]. Qed.
Theorem no_gens : Over Generates b -> gens (t ++ t') = gens t.
Proof. intros H. apply (no_more _ Generates); [intros []; try reflexivity; discriminate|exact (proj2 (over_run _ _ _ _ _ _ _ R H R'))]. Qed.
Theorem no_outs w : Over (Writes w) b -> outs w (t ++ t') = outs w t.
Proof. intros H. apply (no_more _ (Writes w)); [destruct w; intros []; try reflexivity; discriminate|exact (proj2 (over_run _ _ _ _ _ _ _ R H R'))]. Qed.
Theorem no_ins w : Over (Arrives w) b -> ins w (t ++ t') = ins w t.
Proof. intros H. apply (no_more _ (Arrives w)); [destruct w; intros []; try reflexivity; discriminate|exact (proj2 (over_run _ _ _ _ _ _ _ R H R'))]. Qed.
Theorem no_takes : Over (Reads ToServer) b -> takes (t ++ t') = takes t.
Proof. intros H. apply (no_more _ (Reads ToServer)); [intros []; try reflexivity; discriminate|exact (proj2 (over_run _ _ _ _ _ _ _ R H R'))]. Qed.
Theorem no_reads : Over (Reads ToClient) b -> reads_in (t ++ t') = reads_in t.
Proof. intros H. apply (no_more _ (Reads ToClient)); [intros []; try reflexivity; discriminate|exact (proj2 (over_run _ _ _ _ _ _ _ R H R'))]. Qed.
(** No octet more is gone over. *)
Theorem no_overs w : Over (Reads w) b -> forall a z, In (a, z) (overs w (t ++ t')) -> In (a, z) (overs w t) \/ a = z.
Proof.
  intros H a z I. unfold overs in *. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [auto|]. right. apply in_flat_map in I as (e & Ie & I).
  pose proof (proj2 (over_run _ _ _ _ _ _ _ R H R') _ Ie) as N. pose proof (in_or_app t t' e (or_intror Ie)) as It. apply in_split in It as (t1 & t2 & E). rewrite E in R'.
  pose proof (proj1 (over_origin _ _ _ _ _ _ _ _ _ R' I)) as L. destruct w, e; try contradiction I; try discriminate N; destruct I as [I|[]]; injection I as <- <-. cbn in N. apply Nat.ltb_ge in N. lia.
Qed.
End After.

(** ** The ways to end, as what they make over *)
Section Ways.
Variables (c : ccfg) (d : scfg) (t : list xev) (b : cconn * sconn).
(** The server closes its sending side: it reads no more either
    (RFC 9112 §9.6 as in HF); octets may still arrive. *)
Theorem shut_over : XRun c d (t ++ [XsShut]) b -> Over (Writes ToClient) b /\ Over Generates b /\ Over (Reads ToServer) b.
Proof. intros R. destruct (xrun_last _ _ _ _ _ R) as (b0 & _ & (_ & -> & _)). cbn. repeat split; auto; discriminate. Qed.
Theorem gone_over : XRun c d (t ++ [XsGone]) b -> Over (Writes ToClient) b /\ Over Generates b /\ Over (Reads ToServer) b /\ Over (Arrives ToServer) b.
Proof. intros R. destruct (xrun_last _ _ _ _ _ R) as (b0 & _ & (_ & -> & _)). cbn. repeat split; auto; try (right; discriminate); discriminate. Qed.
(** The client closes: all that it does is over, and nothing of what the
    server does. *)
Theorem client_closed_over : XRun c d (t ++ [XcClose]) b -> Over Begins_ b /\ Over (Writes ToServer) b /\ Over (Arrives ToClient) b /\ Over (Reads ToClient) b.
Proof. intros R. destruct (xrun_last _ _ _ _ _ R) as (b0 & _ & (_ & -> & _)). cbn. repeat split; auto; left; discriminate. Qed.
(** The client sees an ending: no octet comes and no request is begun; it
    may still read what has come, and write the rest of a request. *)
Theorem end_seen_over e : XRun c d (t ++ [XcEnd e]) b -> Over (Arrives ToClient) b /\ Over Begins_ b.
Proof. intros R. destruct (xrun_last _ _ _ _ _ R) as (b0 & _ & ((( _ & N) & _) & -> & _)). cbn. auto. Qed.
(** The server gives a request up with its content not in, or generates a
    response that closes: it reads no more; the writing goes on. *)
Theorem drop_over i q : XRun c d (t ++ [XsDrop i q]) b -> Over (Reads ToServer) b.
Proof. intros R. destruct (xrun_last _ _ _ _ _ R) as (b0 & _ & (_ & -> & _)). cbn. auto. Qed.
Theorem last_over i gs : XRun c d (t ++ [XsAnswer i gs true]) b -> Over (Reads ToServer) b /\ Over Generates b.
Proof. intros R. destruct (xrun_last _ _ _ _ _ R) as (b0 & _ & (_ & -> & _)). cbn. split; [auto|discriminate]. Qed.
(** A normal ending that is seen was made; a loss that is seen need not
    have been ([HFXEndsEx.loss_alone]). *)
Theorem fin_made t2 b2 : XRun c d (t ++ XcEnd EFin :: t2) b2 -> exists b1, XRun c d t b1 /\ Over (Writes ToClient) b1 /\ ins ToClient t = outs ToClient t.
Proof.
  intros R. pose proof (fin_all _ _ _ _ _ R) as E. change (XcEnd EFin :: t2) with ([XcEnd EFin] ++ t2) in R. rewrite app_assoc in R. destruct (xrun_split _ _ _ _ _ R) as (b1 & R1 & _).
  destruct (xrun_last _ _ _ _ _ R1) as (b0 & R0 & (((Q & _) & _ & Fi) & _)). exists b0. split; [exact R0|]. split; [exact (proj1 (Fi Q eq_refl))|exact E].
Qed.
End Ways.

(** ** Done, never, open *)
Section Status.
Variables (c : ccfg) (d : scfg).
Implicit Types (P : list xev -> Prop) (t : list xev).
Definition Never t P : Prop := forall t' b, XRun c d (t ++ t') b -> ~ P (t ++ t').
Definition Open t P : Prop := ~ P t /\ exists t' b, XRun c d (t ++ t') b /\ P (t ++ t').
Definition Stays P : Prop := forall t t', P t -> P (t ++ t').
Theorem never_not_done t b P : XRun c d t b -> Never t P -> ~ P t.
Proof. intros R N. specialize (N [] b). rewrite app_nil_r in N. exact (N R). Qed.
Theorem open_not_never t P : Open t P -> ~ Never t P.
Proof. intros (_ & t' & b & R & H) N. exact (N _ _ R H). Qed.
Theorem never_stays t t' P : Never t P -> Never (t ++ t') P.
Proof. intros N t2 b R. rewrite <- app_assoc in *. exact (N _ _ R). Qed.
Theorem done_stays t t' b P : Stays P -> XRun c d (t ++ t') b -> P t -> P (t ++ t') /\ ~ Never t P.
Proof. intros S R H. split; [exact (S _ _ H)|]. intros N. exact (N _ _ R (S _ _ H)). Qed.

(** *** What had not been done by a work that is over is never done *)
Lemma of_mades (w : dir) t m : Generated w t m -> forall t', Generated w (t ++ t') m.
Proof. intros G t'. exact (proj1 (stages_kept w t t' m) G). Qed.
(** The last octet of the message is gone over. *)
Definition ReadThrough w t m : Prop := Generated w t m /\ exists a z, In (a, z) (overs w t) /\ a < z /\ mi_end m <= z.
Definition Begun t j : Prop := In j (map qi_num (begun t)).
Definition Taken t j : Prop := In j (map tk_num (takes t)).
(** The request has a final response, generated; and read. *)
Definition Answered t j : Prop := exists g, In g (gens t) /\ ri_group g = j /\ interim (rsp_status (ri_rsp g)) = false.
Definition Received t j : Prop := exists y, In y (reads_in t) /\ rd_owner y = j /\ rd_final y = true.
Section Facts.
Variables (t : list xev) (b : cconn * sconn).
Hypothesis R : XRun c d t b.
Theorem never_begun j : Over Begins_ b -> ~ Begun t j -> Never t (fun u => Begun u j).
Proof. intros O N t' b' R' H. apply N. unfold Begun in *. rewrite (no_begun _ _ _ _ _ _ R R' O) in H. exact H. Qed.
Theorem never_taken j : Over (Reads ToServer) b -> ~ Taken t j -> Never t (fun u => Taken u j).
Proof. intros O N t' b' R' H. apply N. unfold Taken in *. rewrite (no_takes _ _ _ _ _ _ R R' O) in H. exact H. Qed.
Theorem never_answered j : Over Generates b -> ~ Answered t j -> Never t (fun u => Answered u j).
Proof. intros O N t' b' R' (g & I & H). apply N. rewrite (no_gens _ _ _ _ _ _ R R' O) in I. exists g. auto. Qed.
Theorem never_received j : Over (Reads ToClient) b -> ~ Received t j -> Never t (fun u => Received u j).
Proof. intros O N t' b' R' (y & I & H). apply N. rewrite (no_reads _ _ _ _ _ _ R R' O) in I. exists y. auto. Qed.
(** A message generated and not written whole; not come whole; not read
    through.  Each makes the next impossible as well.  That it is not
    written whole now is not enough: the writing has to be over. *)
Theorem never_read w m : Generated w t m -> Over (Reads w) b -> ~ ReadThrough w t m -> Never t (fun u => ReadThrough w u m).
Proof.
  intros G O N t' b' R' (_ & a & z & I & L & Z). destruct (no_overs _ _ _ _ _ _ R R' w O _ _ I) as [I0|E]; [|lia]. apply N. split; [exact G|]. exists a, z. auto.
Qed.
Lemma never_through w m : Never t (fun u => ArrivedWhole w u m) -> Never t (fun u => ReadThrough w u m).
Proof. intros N t' b' R' (G & a & z & I & _ & Z). apply (N _ _ R'). split; [exact G|]. pose proof (proj1 (over_written _ _ _ _ _ _ _ R' I)). lia. Qed.
Theorem never_arrived w m : Generated w t m -> Over (Arrives w) b -> ~ ArrivedWhole w t m -> Never t (fun u => ArrivedWhole w u m) /\ Never t (fun u => ReadThrough w u m).
Proof.
  intros G O N. assert (A : Never t (fun u => ArrivedWhole w u m)); [|split; [exact A|exact (never_through _ _ A)]].
  intros t' b' R' [_ L]. rewrite (no_ins _ _ _ _ _ _ R R' w O) in L. apply N. split; [exact G|exact L].
Qed.
Theorem never_written w m : Generated w t m -> Over (Writes w) b -> ~ WrittenWhole w t m ->
  Never t (fun u => WrittenWhole w u m) /\ Never t (fun u => ArrivedWhole w u m) /\ Never t (fun u => ReadThrough w u m).
Proof.
  intros G O N. assert (A : Never t (fun u => WrittenWhole w u m)).
  { intros t' b' R' [_ L]. rewrite (no_outs _ _ _ _ _ _ R R' w O) in L. apply N. split; [exact G|exact L]. }
  assert (B : Never t (fun u => ArrivedWhole w u m)) by (intros t' b' R' H; exact (A _ _ R' (proj1 (arrived_written _ _ _ _ _ m R') H))).
  split; [exact A|]. split; [exact B|exact (never_through _ _ B)].
Qed.

(** *** HFX27: how far each message came is final
    But for intervals of no octet, which may still be gone over
    ([HFXWhole.empty_pass]). *)
Definition put_of w (u : list xev) m := Nat.min (length (mi_text m)) (length (outs w u) - mi_at m).
Definition got_of_ w (u : list xev) m := Nat.min (length (mi_text m)) (length (ins w u) - mi_at m).
Theorem in_order w m : Generated w t m -> got_of_ w t m <= put_of w t m <= length (mi_text m).
Proof. intros _. pose proof (ins_outs w _ _ _ _ R) as B. apply begins_le in B. unfold put_of, got_of_. lia. Qed.
Theorem settled w : Over (Writes w) b -> Over (Arrives w) b -> Over (Reads w) b -> forall t' b', XRun c d (t ++ t') b' ->
  (forall m, put_of w (t ++ t') m = put_of w t m /\ got_of_ w (t ++ t') m = got_of_ w t m) /\ forall a z, In (a, z) (overs w (t ++ t')) -> In (a, z) (overs w t) \/ a = z.
Proof.
  intros O1 O2 O3 t' b' R'. split; [|exact (no_overs _ _ _ _ _ _ R R' w O3)]. intros m. unfold put_of, got_of_.
  rewrite (no_outs _ _ _ _ _ _ R R' w O1), (no_ins _ _ _ _ _ _ R R' w O2). auto.
Qed.
End Facts.

(** *** HFX26: sent, and not read by a server that reads no more *)
Record Unread t (x : qinst) : Prop := {
  ur_sent : WrittenWhole ToServer t (IReq x); ur_not : ~ Taken t (qi_num x); ur_over : exists b, XRun c d t b /\ Over (Reads ToServer) b }.
Theorem unread_stays t t' b' x : Unread t x -> XRun c d (t ++ t') b' -> Unread (t ++ t') x /\ ~ Committed (t ++ t') (qi_num x).
Proof.
  intros [A B (b & R & O)] R'. pose proof (never_taken _ _ R _ O B _ _ R') as N. split; [constructor|].
  - exact (proj1 (proj2 (stages_kept ToServer t t' _)) A).
  - exact N.
  - exists b'. split; [exact R'|exact (proj1 (over_run _ _ _ _ _ _ _ R O R'))].
  - intros (q & a & e & I). apply N. apply (in_map tk_num) in I. exact I.
Qed.

(** *** HFX25: read, and given no final response by a server that
    generates none any more *)
Record Answerless t (j : nat) : Prop := {
  al_read : Committed t j; al_not : ~ Answered t j; al_over : exists b, XRun c d t b /\ Over Generates b }.
Theorem answerless_stays t t' b' j : Answerless t j -> XRun c d (t ++ t') b' -> Answerless (t ++ t') j.
Proof.
  intros [(q & a & e & A) B (b & R & O)] R'. constructor.
  - exists q, a, e. unfold takes in *. rewrite flat_map_app. apply in_or_app. auto.
  - exact (never_answered _ _ R _ O B _ _ R').
  - exists b'. split; [exact R'|exact (proj1 (over_run _ _ _ _ _ _ _ R O R'))].
Qed.
End Status.
