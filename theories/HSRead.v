(** * HS-IV-K: the client's own reading of a response group's octets
      (HS217 to HS224)

    HS-IV-J left HS-O48 open: the span of a completed response group and
    the client's records were joined through the server's decision [ws],
    not through a parse of those octets.  This file takes the parse side as
    far as HF's existing results allow, and says exactly what is left.

    The route is [HFDuplex.wrote_all]: a [Wrote] witness — which
    [HSAnswer.RespSpan] already carries, with [d = false] — turns into an
    [HFAssoc.Answers] derivation over the group's octets followed by
    anything.  [HFClientConn.answers_run] then turns that derivation into
    an actual run, and [Response.exchange_unique] shows any other full
    reading of the same octets agrees with it and stops at the same byte.

    What stays open is the other direction: reading a run's **own**
    [K_interim] and [K_final] steps back as one [Answers] derivation.  Only
    [Answers -> run] exists today, and on an arbitrary run the records are
    tied to the decisions by [HFDuplex.SentAs], which is strictly weaker
    than equality ([sent_as_not_eq] below). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HFDuplexEx HFMultiEx.
From FvHttp Require HFExpectEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** ** HS218: the [Wrote] witness inside a span *)
Theorem resp_span_wrote k s i a b : RespSpan k s i a b ->
  exists w q ws h, nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ b - a = length w /\
    firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w.
Proof.
  intros (v0 & w & t & t' & q & ent & ws & h & h' & E1 & E2 & G & Rp & Nq & Ne & Nw & W & Rd & Ea & Eb).
  exists w, q, ws, h. split; [exact Nq|]. split; [exact Nw|]. split; [exact W|].
  assert (Eba : b - a = length w) by lia. split; [exact Eba|].
  rewrite Eba, Ea. split; [exact (span_block_at _ _ _ _ E1)|exact (span_block_at _ _ _ _ E2)].
Qed.

(** ** HS219: the octets of a group parse to exactly that group

    [Wrote … false h] is a complete group, so nothing is pending and the
    trailing octets [z] are free. *)
Theorem span_answers ro e kk q ws w h z : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  Answers ro e kk [q] (w ++ z) (map (pair kk) ws) ([], after z h).
Proof. intros W. exact (wrote_all ro e kk q ws w false h z W ltac:(discriminate)). Qed.

Corollary resp_span_answers k s i a b : RespSpan k s i a b ->
  exists w q ws h, nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    b - a = length w /\ firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w /\
    forall ro e kk z, Answers ro e kk [q] (w ++ z) (map (pair kk) ws) ([], after z h).
Proof.
  intros S0. destruct (resp_span_wrote _ _ _ _ _ S0) as (w & q & ws & h & Nq & Nw & W & Eba & E1 & E2).
  exists w, q, ws, h. split; [exact Nq|]. split; [exact Nw|]. split; [exact Eba|]. split; [exact E1|].
  split; [exact E2|]. intros ro e kk z. exact (span_answers ro e kk q ws w h z W).
Qed.

(** ** HS220: a run that records exactly that group *)
Lemma got_of_app i l t : got_of i (l ++ t) = got_of i l ++ got_of i t.
Proof. unfold got_of. rewrite filter_app, map_app. reflexivity. Qed.

Lemma got_of_pairs i ws : got_of i (map (pair i) ws) = ws.
Proof.
  induction ws as [|r ws IH]; [reflexivity|]. cbn [map]. unfold got_of in *. cbn [filter fst].
  rewrite Nat.eqb_refl. cbn [map snd]. rewrite IH. reflexivity.
Qed.

Lemma map_snd_pairs (i : nat) (ws : list response) : map snd (map (pair i) ws) = ws.
Proof. induction ws as [|r ws IH]; [reflexivity|]. cbn [map snd]. rewrite IH. reflexivity. Qed.

Theorem span_records c k q ws w h z : KRun c cfresh k -> reads k -> c_wait k = [q] -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h ->
  exists k', KRun c k k' /\ c_sent k' = c_sent k /\ c_wait k' = [] /\
    c_got k' = c_got k ++ map (pair (c_owner k)) ws /\
    c_all k' = c_all k /\ c_out k' = c_out k /\
    (h = CKeep -> c_in k' = z) /\ (h = CClose -> c_mode k' = MClosed) /\
    (h = CTunnel -> c_in k' = z /\ c_mode k' = MSwitched).
Proof.
  intros R Rd Ew Ex W.
  pose proof (span_answers (c_role c) (c_end k) (c_owner k) q ws w h z W) as A.
  rewrite <- Ex in A. rewrite <- Ew in A.
  destruct (answers_run c k (c_wait k) (c_in k) _ _ R Rd eq_refl eq_refl A) as (k' & R' & E1 & E2 & E3 & (E4 & E5 & _) & E6).
  exists k'. split; [exact R'|]. split; [exact E1|]. split; [cbn in E2; exact E2|]. split; [exact E3|].
  split; [exact E4|]. split; [exact E5|]. cbn [snd] in E6. destruct h; cbn [after] in E6.
  - split; [intros _; exact (proj1 E6)|]. split; [discriminate|discriminate].
  - split; [discriminate|]. split; [intros _; exact E6|discriminate].
  - split; [discriminate|]. split; [discriminate|intros _; exact (conj (proj1 E6) (proj2 E6))].
Qed.

(** With nothing yet recorded for this request, the records of the run are
    the group itself — not a copy of it up to [SentAs].

    The domain is narrow, and nothing below widens it: one request waiting
    ([c_wait k = [q]]), the client positioned at the group's first octet,
    and no record yet under that request.  It is **not** proved that every
    [HSAnswer.RespSpan] has a state of this shape before it, nor does any
    of this cover a pipeline with several requests outstanding. *)
Corollary span_got_exact c k q ws w h z : KRun c cfresh k -> reads k -> c_wait k = [q] -> c_in k = w ++ z ->
  Wrote (req_method q) (offers_upgrade q) ws w false h -> got_of (c_owner k) (c_got k) = [] ->
  exists k', KRun c k k' /\ got_of (c_owner k) (c_got k') = ws /\ c_sent k' = c_sent k.
Proof.
  intros R Rd Ew Ex W G0.
  destruct (span_records c k q ws w h z R Rd Ew Ex W) as (k' & R' & E1 & _ & E3 & _).
  exists k'. split; [exact R'|]. split; [|exact E1].
  rewrite E3, got_of_app, G0, got_of_pairs. reflexivity.
Qed.

(** ** HS221 and HS223: the parse side is determinate; the gap is elsewhere

    Two full readings of the same octets against the same request agree up
    to [rsp_sim] and stop at the same byte. *)
Theorem answers_one ro e kk q x l1 n1 l2 n2 :
  Answers ro e kk [q] x l1 ([], n1) -> Answers ro e kk [q] x l2 ([], n2) ->
  Forall2 rsp_sim (map snd l1) (map snd l2) /\
  exists x' c1 c2, Response.Exchange rlenient (finished e) (offers_upgrade q) (req_method q) x (map snd l1) x' c1 /\
    Response.Exchange rlenient (finished e) (offers_upgrade q) (req_method q) x (map snd l2) x' c2.
Proof.
  intros A1 A2.
  destruct (answers_exchange _ _ _ _ _ _ _ A1) as (x1 & c1 & X1 & _).
  destruct (answers_exchange _ _ _ _ _ _ _ A2) as (x2 & c2 & X2 & _).
  destruct (exchange_unique _ _ _ _ _ _ _ _ _ _ _ _ X1 X2) as (F & <-).
  split; [exact F|]. exists x1, c1, c2. split; [exact X1|exact X2].
Qed.

(** So any full reading of a completed group's octets reads that group
    back, up to [rsp_sim], and stops where the group ends. *)
Theorem span_read_back ro e kk q ws w h z l n : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  Answers ro e kk [q] (w ++ z) l ([], n) ->
  Forall2 rsp_sim ws (map snd l) /\
  exists x' c1 c2, Response.Exchange rlenient (finished e) (offers_upgrade q) (req_method q) (w ++ z) ws x' c1 /\
    Response.Exchange rlenient (finished e) (offers_upgrade q) (req_method q) (w ++ z) (map snd l) x' c2.
Proof.
  intros W A. destruct (answers_one ro e kk q (w ++ z) _ _ _ _ (span_answers ro e kk q ws w h z W) A) as (F & x' & c1 & c2 & X1 & X2).
  rewrite map_snd_pairs in F, X1. split; [exact F|]. exists x', c1, c2. split; [exact X1|exact X2].
Qed.

(** Any full reading of those octets leaves exactly [z] — where the
    reading's final state carries what is left at all.  [CStop] carries
    none, so a group that ends with the connection ([CClose]) says nothing
    here: that is a limit of the state, not of this proof. *)
Theorem span_rest ro e kk q ws w h z l n : Wrote (req_method q) (offers_upgrade q) ws w false h ->
  Answers ro e kk [q] (w ++ z) l ([], n) ->
  length l = length ws /\ (forall x', n = CNext x' \/ n = CSwitched x' -> x' = z).
Proof.
  intros W A.
  assert (E : w ++ z = (w ++ z) ++ []) by (rewrite app_nil_r; reflexivity).
  destruct (answers_wrote ro e kk q ws w false h z (w ++ z) [] l ([], n) W E ltac:(discriminate) A) as (_ & _ & G3).
  destruct (G3 eq_refl) as (Gl & _ & Gz). split; [exact Gl|].
  intros x' X. cbn [snd] in Gz. rewrite (Gz x' X), app_nil_r. reflexivity.
Qed.

(** The read position after the run of [span_records]: the group is
    consumed and nothing beyond it.  This one is about **that** run; the
    offsets of an arbitrary run are not settled here. *)
Corollary span_consumed c k q ws w h z u : KRun c cfresh k -> reads k -> c_wait k = [q] -> c_in k = w ++ z ->
  c_all k = u ++ w ++ z -> Wrote (req_method q) (offers_upgrade q) ws w false h -> h = CKeep ->
  exists k', KRun c k k' /\ c_all k' = c_all k /\ c_in k' = z /\
    length (c_all k') - length (c_in k') = length u + length w /\
    firstn (length w) (skipn (length u) (c_all k')) = w.
Proof.
  intros R Rd Ew Ex Ea W Eh.
  destruct (span_records c k q ws w h z R Rd Ew Ex W) as (k' & R' & _ & _ & _ & E4 & _ & Ek & _).
  exists k'. split; [exact R'|]. split; [exact E4|]. pose proof (Ek Eh) as Ez. split; [exact Ez|].
  split.
  - rewrite E4, Ez, Ea, !length_app. lia.
  - rewrite E4. exact (span_block_at _ _ _ _ Ea).
Qed.

(** [SentAs] is strictly weaker than equality **as a relation**: two
    abstract responses can stand in it and differ.  That is all this says.
    It does **not** exhibit such a pair inside a reachable run that meets
    the premises above (a completed group, read in full), and so it does
    not show that a cut content is what blocks HS-O50: it only shows that
    the record-level correspondence of an arbitrary run cannot, by itself,
    be read as equality. *)
Theorem sent_as_not_eq : exists r r', SentAs r r' /\ r <> r'.
Proof.
  exists (mkResponse (1, 1) 200 [] [] [SP] []), (mkResponse (1, 1) 200 [] [] [] []).
  split.
  - cbn. do 3 (split; [reflexivity|]). split; [apply fs_sim_refl|]. exists [SP]. reflexivity.
  - intros E. injection E as E'. discriminate E'.
Qed.

(** ** HS222: a group that holds an interim response is covered

    [Wrote] is built by [W_interim] as well, so [ws] may hold more than
    one response and the statements above are about the whole group.
    [HFExpectEx.group_e] is a concrete group of two — 100 Continue and
    then the final response — and its octets parse back to both records,
    in that order. *)
Theorem span_group_interim ro e kk z :
  Answers ro e kk [HFExpectEx.q_e] ((HFExpectEx.t100 ++ ok3) ++ z)
    [(kk, HFExpectEx.r100); (kk, ok3_r)] ([], after z CKeep).
Proof.
  assert (W : Wrote (req_method HFExpectEx.q_e) (offers_upgrade HFExpectEx.q_e)
                [HFExpectEx.r100; ok3_r] (HFExpectEx.t100 ++ ok3) false CKeep)
    by (change (req_method HFExpectEx.q_e) with (B "POST"); exact HFExpectEx.group_e).
  pose proof (span_answers ro e kk HFExpectEx.q_e _ _ CKeep z W) as A. cbn [map] in A. exact A.
Qed.

(** ** HS224: where HS-O48 stands

    Proved: the octets of a completed group parse to that group, any full
    reading of them agrees up to [rsp_sim] and stops at the same byte, and
    a client positioned at those octets has a continuation that records
    exactly that group.  Not proved: that the records of an **arbitrary**
    run over that span are the parse result — that needs a run-to-[Answers]
    direction, and [HSAnswer.RespExact] alone gives only [SentAs]. *)
Theorem hs_span_read c d k s i : Steady c d (k, s) -> HeadKnown k s -> reads k -> i < c_owner k -> i < s_done s ->
  exists a b w q ws h,
    RespSpan k s i a b /\ b - a = length w /\
    firstn (b - a) (skipn a (c_all k)) = w /\ firstn (b - a) (skipn a (s_out s)) = w /\
    nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\
    (forall ro e kk z, Answers ro e kk [q] (w ++ z) (map (pair kk) ws) ([], after z h)) /\
    (forall ro e kk z l n, Answers ro e kk [q] (w ++ z) l ([], n) -> Forall2 rsp_sim ws (map snd l)) /\
    (forall k0 z, KRun c cfresh k0 -> reads k0 -> c_wait k0 = [q] -> c_in k0 = w ++ z ->
       got_of (c_owner k0) (c_got k0) = [] -> exists k0', KRun c k0 k0' /\ got_of (c_owner k0) (c_got k0') = ws) /\
    Forall2 SentAs ws (got_of i (c_got k)).
Proof.
  intros Sy Hk Rk L Ld.
  destruct (resp_span_parsed _ _ _ _ _ Sy Hk Rk L Ld) as (a & b & w & q & ws & S0 & Eba & E1 & E2 & Nq & Nw & Fa).
  destruct (resp_span_wrote _ _ _ _ _ S0) as (w' & q' & ws' & h & Nq' & Nw' & W & Eba' & E1' & E2').
  rewrite Nq in Nq'. injection Nq' as <-. rewrite Nw in Nw'. injection Nw' as <-.
  assert (Ew : w' = w) by (rewrite <- E1, <- E1'; reflexivity). rewrite Ew in W.
  exists a, b, w, q, ws, h. split; [exact S0|]. split; [exact Eba|]. split; [exact E1|]. split; [exact E2|].
  split; [exact Nq|]. split; [exact Nw|]. split; [exact W|].
  split; [intros ro e kk z; exact (span_answers ro e kk q ws w h z W)|].
  split; [intros ro e kk z l n A; exact (proj1 (span_read_back ro e kk q ws w h z l n W A))|].
  split; [|exact Fa].
  intros k0 z R0 Rd0 Ew0 Ex0 G0. destruct (span_got_exact c k0 q ws w h z R0 Rd0 Ew0 Ex0 W G0) as (k0' & R' & Eg & _).
  exists k0'. split; [exact R'|exact Eg].
Qed.
