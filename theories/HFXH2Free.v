(** * HF-X-V, HFX41 to HFX43 and HFX49 (file HFXH2Free): one HTTP/2
      connection on which each end says for itself what a frame means

    [HFXH2Wire.WRun] has the reader make of each frame what the other end
    meant by it: [HFXH2Wire.Hears] takes a step of [HFXH2Unit], which asks
    that the item read is the next one that was said ([US_read]).  So what
    is proved there of the origin of a message holds where both ends agree
    already.  Here nothing of this is asked.

    An event has the octets, and what the end that acts holds them to
    mean.  The octets go through the connection; the meanings do not, and
    no step looks at them ([IStep]).  An end may be wrong about what it
    writes or reads, about where a frame ends, or refuse what it reads.

    - [SenderConforms], [ReceiverConforms]: one end alone, in one
      direction: its octets are frames, and what it holds of each is what
      HF's rules say, from the empty header table on, with limits and table
      sizes of its own.  Neither mentions the other end;
    - [read_octets]: whatever the ends do, the octets read are the first
      of those said;
    - [consistent]: if the one that writes conforms and the one that reads
      does, the frames read are the first of those said, cut at the same
      places and with the same meanings.  Nothing is asked of the sizes or
      limits of the two: they decide whether a frame is refused, and never
      what it means;
    - [tables_follow]: after the same number of frames the two header
      tables are the same. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFH2Control HFXH2Unit HFXH2Wire HFXH2Same.
From FvHttp Require HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

Definition meaning := option (nat * item).
(** Why an end reads no more: the octets are no frame of the protocol, a
    field block can not be decoded, the stream does not allow the frame,
    or it is more than this end takes. *)
Inductive refusal := NoFrame | NoFields | NoStream | TooMuch.

Record ist := Ist {
  i_txt : endpoint -> bytes;       (* the octets made by this end, the preface first *)
  i_put : endpoint -> nat;         (* how many of them are written *)
  i_come : endpoint -> nat;        (* how many of them have arrived *)
  i_took : endpoint -> nat;        (* how many of the other's this end has read *)
  i_says : endpoint -> bool;
  i_hears : endpoint -> bool;
  i_net : endpoint -> bool }.
Definition ist0 := Ist preface (fun _ => 0) (fun _ => 0) (fun who => length (preface (other who))) (fun _ => true) (fun _ => true) (fun _ => true).

Inductive iev :=
| ISay (who : endpoint) (txt : bytes) (x : meaning)
| IWrite (who : endpoint) (m : nat)
| IArrive (who : endpoint) (m : nat)
| IRead (who : endpoint) (txt : bytes) (x : meaning) (kept : bool)
| IRefuse (who : endpoint) (why : refusal)
| IStop (who : endpoint)
| IEnd (who : endpoint) (clean : bool)
| ILeave (who : endpoint).

Inductive IStep (s : ist) : iev -> ist -> Prop :=
| IS_say who txt x : i_says s who = true ->
    IStep s (ISay who txt x) (Ist (at_end (i_txt s) who (i_txt s who ++ txt)) (i_put s) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s))
| IS_write who m : i_says s who = true -> 0 < m -> i_put s who + m <= length (i_txt s who) ->
    IStep s (IWrite who m) (Ist (i_txt s) (at_end (i_put s) who (i_put s who + m)) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s))
| IS_arrive who m : i_hears s (other who) = true -> i_net s (other who) = true -> 0 < m -> i_come s who + m <= i_put s who ->
    IStep s (IArrive who m) (Ist (i_txt s) (i_put s) (at_end (i_come s) who (i_come s who + m)) (i_took s) (i_says s) (i_hears s) (i_net s))
| IS_read who txt x kept : i_hears s who = true -> i_took s who + length txt <= i_come s (other who) -> firstn (length txt) (skipn (i_took s who) (i_txt s (other who))) = txt ->
    IStep s (IRead who txt x kept) (Ist (i_txt s) (i_put s) (i_come s) (at_end (i_took s) who (i_took s who + length txt)) (i_says s) (i_hears s) (i_net s))
| IS_refuse who why : i_hears s who = true ->
    IStep s (IRefuse who why) (Ist (i_txt s) (i_put s) (i_come s) (i_took s) (i_says s) (at_end (i_hears s) who false) (i_net s))
| IS_stop who : i_says s who = true ->
    IStep s (IStop who) (Ist (i_txt s) (i_put s) (i_come s) (i_took s) (at_end (i_says s) who false) (i_hears s) (i_net s))
| IS_end who clean : i_hears s who = true -> i_net s who = true -> (clean = true -> i_says s (other who) = false /\ i_come s (other who) = i_put s (other who)) ->
    IStep s (IEnd who clean) (Ist (i_txt s) (i_put s) (i_come s) (i_took s) (i_says s) (i_hears s) (at_end (i_net s) who false))
| IS_leave who : i_says s who = true \/ i_hears s who = true ->
    IStep s (ILeave who) (Ist (i_txt s) (i_put s) (i_come s) (i_took s) (at_end (i_says s) who false) (at_end (i_hears s) who false) (i_net s)).
Inductive IRun : list iev -> ist -> Prop :=
| IR_here : IRun [] ist0
| IR_step t s e s' : IRun t s -> IStep s e s' -> IRun (t ++ [e]) s'.
Lemma irun_last t e s' : IRun (t ++ [e]) s' -> exists s, IRun t s /\ IStep s e s'.
Proof. intros R. inversion R as [E|t0 s e0 s1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Lemma irun_prefix t t' s' : IRun (t ++ t') s' -> exists s, IRun t s.
Proof. revert s'. induction t' as [|e t' IH] using rev_ind; intros s' R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. apply irun_last in R as (s & R & _). exact (IH _ R). Qed.

(** ** The records *)
Definition isaid who : list iev -> list (bytes * meaning) := flat_map (fun e => match e with ISay w t x => if is_end w who then [(t, x)] else [] | _ => [] end).
Definition iread who : list iev -> list (bytes * meaning) := flat_map (fun e => match e with IRead w t x _ => if is_end w who then [(t, x)] else [] | _ => [] end).
Definition octets (l : list (bytes * meaning)) : bytes := flat_map fst l.
Lemma isaid_app who t t' : isaid who (t ++ t') = isaid who t ++ isaid who t'. Proof. apply flat_map_app. Qed.
Lemma iread_app who t t' : iread who (t ++ t') = iread who t ++ iread who t'. Proof. apply flat_map_app. Qed.
Lemma octets_app a b : octets (a ++ b) = octets a ++ octets b. Proof. apply flat_map_app. Qed.
Record Carried (t : list iev) (s : ist) who : Prop := {
  ca_txt : i_txt s who = preface who ++ octets (isaid who t);
  ca_took : i_took s who = length (preface (other who)) + length (octets (iread who t));
  ca_read : exists z, octets (isaid (other who) t) = octets (iread who t) ++ z;
  ca_le : i_come s who <= i_put s who <= length (i_txt s who) }.
Theorem carried_there t s : IRun t s -> forall who, Carried t s who.
Proof.
  induction 1 as [|t s e s' R IH S]; intros who; [constructor; cbn; rewrite ?app_nil_r; auto; [exists []; reflexivity|lia]|].
  destruct (IH who) as [A B (z & C) D]. pose proof (ca_txt _ _ _ (IH (other who))) as A'. pose proof (ca_le _ _ _ (IH (other who))) as D'. destruct (other_not who) as [N1 N2].
  destruct S as [w tx x P|w m P M L|w m P N M L|w tx x k P L F|w y P|w P|w c P N Q|w P];
    constructor; cbn [i_txt i_put i_come i_took]; rewrite ?isaid_app, ?iread_app, ?octets_app; cbn [isaid iread flat_map app]; rewrite ?app_nil_r; eauto;
    try (unfold at_end; destruct (is_end who w) eqn:E; [apply is_end_eq in E as <-|]; auto; lia).
  - unfold at_end. destruct (is_end who w) eqn:E; [apply is_end_eq in E as <-; rewrite is_end_same; cbn; rewrite A, app_nil_r, <- app_assoc; reflexivity|]. assert (E' : is_end w who = false) by (destruct w, who; cbn in *; congruence). rewrite E'. cbn. rewrite app_nil_r. exact A.
  - rewrite C, <- app_assoc. eauto.
  - unfold at_end. destruct (is_end who w) eqn:E; [apply is_end_eq in E as <-; rewrite length_app; lia|exact D].
  - unfold at_end. destruct (is_end who w) eqn:E; [apply is_end_eq in E as <-; rewrite is_end_same, B, length_app; change (octets [(tx, x)]) with (tx ++ []); rewrite app_nil_r; lia|]. assert (E' : is_end w who = false) by (destruct w, who; cbn in *; congruence). rewrite E', app_nil_r. exact B.
  - destruct (is_end w who) eqn:E; [apply is_end_eq in E as ->|cbn; rewrite app_nil_r; eauto]. rewrite A', B, C, app_assoc, <- length_app, skipn_app, skipn_all, Nat.sub_diag in F. cbn [app skipn] in F.
    exists (skipn (length tx) z). cbn. rewrite app_nil_r, <- app_assoc. f_equal. rewrite C. f_equal. rewrite <- F at 1. symmetry. apply firstn_skipn.
Qed.
(** What is read is what was written, octet for octet. *)
Theorem read_octets t s who : IRun t s -> exists z, octets (isaid (other who) t) = octets (iread who t) ++ z.
Proof. intros R. exact (ca_read _ _ _ (carried_there _ _ R who)). Qed.

(** ** One end that conforms *)
(** These octets, with these meanings, are frames by HF's rules, for an
    end with limits [pol] and [limit]; the sizes are in [recs]. *)
Record Follows_ (pol : HFHpack.policy) (limit : Z) (recs : list frame_rec) (l : list (bytes * meaning)) (c : dec) : Prop := {
  fo_all : map (fun r => (pc_text (piece_of r), snd r)) recs = l;
  fo_framed : Forall (framed limit) (map piece_of recs);
  fo_reads : Decodes pol recs c }.
Definition SenderConforms who (t : list iev) : Prop := exists pol limit recs c, Follows_ pol limit recs (isaid who t) c.
Definition ReceiverConforms who (t : list iev) : Prop := exists pol limit recs c, Follows_ pol limit recs (iread who t) c.
Lemma follows_octets pol limit recs l c : Follows_ pol limit recs l c -> octets l = flat_map pc_text (map piece_of recs).
Proof. intros [<- _ _]. unfold octets. clear. induction recs as [|r recs IH]; [reflexivity|]. cbn [map flat_map fst]. rewrite IH. reflexivity. Qed.
(** The one that reads has the frames of the one that writes. *)
Theorem same_cuts p1 a l1 r1 c1 p2 b l2 r2 c2 z : Follows_ p1 a r1 l1 c1 -> Follows_ p2 b r2 l2 c2 -> octets l2 = octets l1 ++ z -> map piece_of r1 = firstn (length r1) (map piece_of r2) /\ l1 = firstn (length l1) l2.
Proof.
  intros A B E. pose proof (follows_octets _ _ _ _ _ A) as Ea. pose proof (follows_octets _ _ _ _ _ B) as Eb. rewrite Ea, Eb in E. pose proof (same_cut _ _ _ _ _ (fo_framed _ _ _ _ _ A) (fo_framed _ _ _ _ _ B) E) as C. rewrite length_map in C. split; [exact C|].
  pose proof (same_prefix _ _ _ _ _ _ _ (fo_reads _ _ _ _ _ B) (fo_reads _ _ _ _ _ A) C) as M. rewrite <- (fo_all _ _ _ _ _ A), <- (fo_all _ _ _ _ _ B), length_map. clear - C M. revert r2 C M. induction r1 as [|r r1 IH]; intros [|q r2] C M; try discriminate; try reflexivity.
  cbn [map length firstn] in *. injection C as C1 C2. injection M as M1 M2. rewrite C1, M1. f_equal. exact (IH _ C2 M2).
Qed.
(** Same octets, same meanings. *)
Definition Consistent who (t : list iev) : Prop := iread who t = firstn (length (iread who t)) (isaid (other who) t).
Theorem consistent t s who : IRun t s -> SenderConforms (other who) t -> ReceiverConforms who t -> Consistent who t.
Proof. intros R (p1 & a & r1 & c1 & A) (p2 & b & r2 & c2 & B). destruct (read_octets _ _ who R) as (z & E). exact (proj2 (same_cuts _ _ _ _ _ _ _ _ _ _ _ B A E)). Qed.
Theorem tables_follow t s who p1 a r1 c1 p2 b r2 c2 : IRun t s -> Follows_ p1 a r1 (isaid (other who) t) c1 -> Follows_ p2 b r2 (iread who t) c2 -> length (iread who t) = length (isaid (other who) t) -> Alike c1 c2.
Proof.
  intros R A B L. destruct (read_octets _ _ who R) as (z & E). destruct (same_cuts _ _ _ _ _ _ _ _ _ _ _ B A E) as [C _]. rewrite <- (fo_all _ _ _ _ _ A), <- (fo_all _ _ _ _ _ B), !length_map in L. rewrite L, <- (length_map piece_of r1), firstn_all in C.
  exact (proj2 (same_frames _ _ _ _ (fo_reads _ _ _ _ _ A) _ _ (fo_reads _ _ _ _ _ B) (eq_sym C))).
Qed.
(** Of every earlier moment too. *)
Lemma follows_firstn pol limit recs l c n : Follows_ pol limit recs l c -> exists b, Follows_ pol limit (firstn n recs) (firstn n l) b.
Proof. intros [A B C]. destruct (decodes_firstn _ _ _ n C) as (b & D). exists b. constructor; [rewrite <- A, firstn_map; reflexivity|rewrite <- firstn_map; apply Forall_forall; intros x I; rewrite Forall_forall in B; apply B; rewrite <- (firstn_skipn n (map piece_of recs)); apply in_or_app; auto|exact D]. Qed.
Theorem conforms_before t t' who : (SenderConforms who (t ++ t') -> SenderConforms who t) /\ (ReceiverConforms who (t ++ t') -> ReceiverConforms who t).
Proof.
  split; intros (p & a & r & c & F).
  - rewrite isaid_app in F. apply (follows_firstn _ _ _ _ _ (length (isaid who t))) in F as (b & F). rewrite firstn_app, Nat.sub_diag, firstn_all in F. cbn [firstn] in F. rewrite app_nil_r in F. exists p, a, (firstn (length (isaid who t)) r), b. exact F.
  - rewrite iread_app in F. apply (follows_firstn _ _ _ _ _ (length (iread who t))) in F as (b & F). rewrite firstn_app, Nat.sub_diag, firstn_all in F. cbn [firstn] in F. rewrite app_nil_r in F. exists p, a, (firstn (length (iread who t)) r), b. exact F.
Qed.
