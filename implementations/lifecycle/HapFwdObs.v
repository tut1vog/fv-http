(** * IV512 to IV519: what each side of HAProxy wrote, as places with values

    The client connection ([client_w]) and the connection to the server
    ([up_w]), from the execution of [HapOrigin]: the client's requests as it
    wrote them, and for every attached message the request [val] that HAProxy
    made of its record, at the places of the message's text.

    An attached message need not have been written, and a message partly
    written is still one request.  [Phase] names what the kernel had
    accepted of message [k]: all of it, a beginning, or nothing (IV516,
    IV517).  [begun n ts]: how many of the texts [ts] have an octet among
    the first [n].

    - [client_seq], [up_seq] (IV515): the places of each record are in
      order, apart and not empty;
    - [client_text], [up_text] (IV514): the octets at each place are the
      message's text, and the strict grammar reads the value there and
      nothing else, whatever follows;
    - [sent_phase], [begun_phase] (IV516, IV517): message [k] has begun if and
      only if [k < begun]; all before the last one that has begun are whole;
    - [up_cut], [cut_covers] (IV518, IV519): if the record of the writes and
      the record of what was forwarded ([HapFwdRec.fwds]) are cut at the
      same number, entry [k] of the one is entry [k] of the other, whatever
      the server has read or accepted.

    [val] is a function of HAProxy's record: it uses neither the client's
    list of requests nor anything of the server.  It does use the number in
    [x_who], as the forwarding record does; that it is what the message's own
    text says is [up_text] (IV-F132).  The place of a message
    that has begun is the place of its whole text; a part of it may not have
    been sent.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets H1Ser HSExec.
From FvHttp Require H1Joint SMCore.
From HapFV Require Import HapOct HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVLife Require ConnSafe HapForward.
From IVLife Require Import HapOutput HapMany HapSafe HapBackConn HapOrigin HapFwdRec.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Texts one behind the other *)
Definition place (ts : list bytes) (k : nat) : nat * nat := (xlen k ts, xlen (S k) ts).
Definition places (ts : list bytes) : list (nat * nat) := map (place ts) (seq 0 (length ts)).
Definition at_place (x : bytes) (s : nat * nat) : bytes := firstn (snd s - fst s) (skipn (fst s) x).
Fixpoint begun (n : nat) (ts : list bytes) : nat :=
  match ts with [] => 0 | t :: ts => if n =? 0 then 0 else S (begun (n - length t) ts) end.

Lemma places_nth ts k : nth_error (places ts) k = option_map (fun _ => place ts k) (nth_error ts k).
Proof.
  unfold places. rewrite nth_error_map, nth_seq. destruct (nth_error ts k) as [t|] eqn:E.
  - assert (L : k < length ts) by (apply nth_error_Some; congruence). apply Nat.ltb_lt in L. rewrite L. reflexivity.
  - apply nth_error_None in E. replace (k <? length ts) with false by (symmetry; apply Nat.ltb_ge; exact E). reflexivity.
Qed.
Lemma places_len ts : length (places ts) = length ts.
Proof. unfold places. rewrite length_map. apply length_seq. Qed.
Lemma xs_concat (l : list bytes) : xs l = concat l.
Proof. unfold xs. rewrite flat_map_concat_map, map_id. reflexivity. Qed.
Lemma text_at ts k t : nth_error ts k = Some t -> at_place (concat ts) (place ts k) = t.
Proof.
  intros E. unfold at_place, place. cbn [fst snd]. rewrite (xlen_next _ _ _ E). replace (xlen k ts + length t - xlen k ts) with (length t) by lia.
  destruct (nth_error_split _ _ E) as (l1 & l2 & -> & <-). unfold xlen. rewrite List.firstn_app, List.firstn_all, Nat.sub_diag, app_nil_r, xs_concat, concat_app.
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn concat]. rewrite List.firstn_app, List.firstn_all, Nat.sub_diag, firstn_O. apply app_nil_r.
Qed.
Lemma places_seq ts j : Forall (fun t => t <> []) ts -> H1Joint.Excl (firstn j (places ts)) /\ SMCore.NonEmptyReads (firstn j (places ts)).
Proof.
  intros N. assert (P : forall i, i < length (firstn j (places ts)) -> nth i (firstn j (places ts)) (0, 0) = place ts i /\ i < length ts).
  { intros i L. destruct (nth_error (firstn j (places ts)) i) as [s|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (nth_error_nth _ _ _ E).
    rewrite nth_error_firstn in E. destruct (i <? j); [|discriminate]. rewrite places_nth in E. unfold bytes in E. destruct (nth_error ts i) as [t0|] eqn:Et; cbn [option_map] in E; [|discriminate E]. injection E as <-.
    split; [reflexivity|apply nth_error_Some; congruence]. }
  split.
  - intros i k L Lk. rewrite (proj1 (P i ltac:(lia))), (proj1 (P k Lk)). exact (xlen_le _ _ _ L).
  - intros i L. destruct (P i L) as (-> & Lt). destruct (nth_error ts i) as [t|] eqn:E; [|apply nth_error_None in E; lia]. unfold place. cbn [fst snd]. rewrite (xlen_next _ _ _ E).
    rewrite Forall_forall in N. pose proof (N t (nth_error_In _ _ E)). destruct t; [contradiction|cbn; lia].
Qed.

(** ** Which of them have begun, for the first [n] octets *)
Lemma xlen_cons t ts k : xlen (S k) (t :: ts) = length t + xlen k ts.
Proof. unfold xlen. cbn [firstn]. rewrite xs_cons, length_app. reflexivity. Qed.
Lemma begun_iff ts : forall n k, k < length ts -> (k < begun n ts <-> xlen k ts < n).
Proof.
  induction ts as [|t ts IH]; intros n k L; [cbn in L; lia|]. cbn [begun]. destruct (Nat.eqb_spec n 0) as [->|N]; [lia|].
  destruct k as [|k]; [unfold xlen; cbn; lia|]. cbn [length] in L. specialize (IH (n - length t) k ltac:(lia)). rewrite xlen_cons. lia.
Qed.
Lemma begun_le ts : forall n, begun n ts <= length ts.
Proof. induction ts as [|t ts IH]; intros n; cbn [begun length]; [lia|]. destruct (n =? 0); [lia|]. specialize (IH (n - length t)). lia. Qed.
Lemma begun_mono ts : forall n n', n <= n' -> begun n ts <= begun n' ts.
Proof.
  induction ts as [|t ts IH]; intros n n' L; cbn [begun]; [lia|]. destruct (Nat.eqb_spec n 0), (Nat.eqb_spec n' 0); try lia. specialize (IH (n - length t) (n' - length t) ltac:(lia)). lia.
Qed.

(** What the first octets [out] hold of text [k]. *)
Inductive phase := Whole_out | Part_out | None_out.
Definition Phase (ts : list bytes) (out : bytes) (k : nat) (a : phase) : Prop :=
  match a with
  | Whole_out => snd (place ts k) <= length out
  | Part_out => fst (place ts k) < length out < snd (place ts k)
  | None_out => length out <= fst (place ts k) end.
Lemma phase_one ts out k a a' : Forall (fun t => t <> []) ts -> k < length ts -> Phase ts out k a -> Phase ts out k a' -> a = a'.
Proof.
  intros N L. destruct (nth_error ts k) as [t|] eqn:E; [|apply nth_error_None in E; lia]. rewrite Forall_forall in N. pose proof (N t (nth_error_In _ _ E)) as Nt.
  assert (0 < length t) by (destruct t; [contradiction|cbn; lia]). unfold Phase, place. cbn [fst snd]. rewrite (xlen_next _ _ _ E). destruct a, a'; intros; try reflexivity; lia.
Qed.

Section Front.
  Variables (ts : list bytes) (out r : bytes).
  Hypotheses (Ne : Forall (fun t => t <> []) ts) (E : concat ts = out ++ r).
  Lemma sent_phase k t : nth_error ts k = Some t ->
    (Phase ts out k Whole_out /\ at_place out (place ts k) = t) \/
    (Phase ts out k Part_out /\ exists p r', t = p ++ r' /\ p <> [] /\ r' <> [] /\ skipn (fst (place ts k)) out = p) \/
    (Phase ts out k None_out /\ skipn (fst (place ts k)) out = []).
  Proof.
    intros Et. pose proof (xlen_next _ _ _ Et) as Xn. pose proof (text_at ts k t Et) as At. unfold at_place, Phase, place in *. cbn [fst snd] in *. rewrite Xn in *.
    replace (xlen k ts + length t - xlen k ts) with (length t) in * by lia. rewrite E in At.
    destruct (Nat.le_gt_cases (xlen k ts + length t) (length out)) as [L|L]; [left|right; destruct (Nat.le_gt_cases (length out) (xlen k ts)) as [L'|L']; [right|left]].
    - split; [exact L|]. rewrite <- At at 2. rewrite skipn_app, firstn_app. replace (length t - length (skipn (xlen k ts) out)) with 0 by (rewrite length_skipn; lia). rewrite firstn_O, app_nil_r. reflexivity.
    - split; [exact L'|]. apply skipn_all2. exact L'.
    - split; [lia|]. rewrite skipn_app in At. replace (xlen k ts - length out) with 0 in At by lia. cbn [skipn] in At. rewrite List.firstn_app, firstn_all2 in At by (rewrite length_skipn; lia).
      eexists _, _. split; [symmetry; exact At|]. split; [|split; [|reflexivity]]; intros Z; apply (f_equal (@length _)) in Z; [rewrite length_skipn in Z; cbn in Z; lia|].
      apply (f_equal (@length _)) in At. rewrite length_app, Z, length_skipn in At. cbn in At. lia.
  Qed.
  Theorem begun_phase k : k < length ts -> (k < begun (length out) ts <-> ~ Phase ts out k None_out) /\ (S k < begun (length out) ts -> Phase ts out k Whole_out).
  Proof.
    intros L. unfold Phase, place. cbn [fst snd]. split; [rewrite (begun_iff ts _ k L); lia|]. intros L2. pose proof (begun_le ts (length out)) as Bl. apply (begun_iff ts _ (S k)) in L2; lia.
  Qed.
  (** The octets begin with the texts before the last that has begun. *)
  Lemma begun_out : exists z, concat (firstn (begun (length out) ts) ts) = out ++ z.
  Proof.
    set (j := begun (length out) ts). assert (L : length out <= length (concat (firstn j ts))).
    { change (concat (firstn j ts)) with (concat (firstn j ts)). rewrite <- xs_concat. change (length out <= xlen j ts). destruct (Nat.eq_dec j (length ts)) as [Ej|Nj].
      - unfold xlen. rewrite Ej, List.firstn_all, xs_concat, E, length_app. lia.
      - pose proof (begun_le ts (length out)) as Bl. fold j in Bl. destruct (begun_iff ts (length out) j ltac:(lia)) as (_ & I). fold j in I. lia. }
    assert (E' : concat (firstn j ts) ++ concat (skipn j ts) = out ++ r) by (rewrite <- concat_app, firstn_skipn; exact E).
    apply app_eq_app in E' as (l & [(E1 & _)|(E1 & _)]); [exists l; exact E1|]. exists []. rewrite app_nil_r. rewrite E1, length_app in L.
    destruct l; [rewrite app_nil_r in E1; symmetry; exact E1|cbn in L; lia].
  Qed.
End Front.

(** ** The two records *)
Lemma map_fst_combine {A B : Type} (l : list A) (l' : list B) : length l = length l' -> map fst (combine l l') = l.
Proof. revert l'. induction l as [|a l IH]; intros [|b l'] E; try discriminate E; [reflexivity|]. cbn. f_equal. apply IH. injection E as E. exact E. Qed.
Definition nobody : request := mkRequest [] [] (0, 0) [] [] [].
Section RECORDS.
Variables (K : Type) (e : exec K).
(** The request that HAProxy makes of its record number [n], for a message
    with the options [p]. *)
Definition val (n : nat) (p : phi) : option request :=
  match nth_error (ends K e) n with Some w => option_map (fwd_request p) (rec_of K w) | None => None end.
Definition vals (s : xst) : list request :=
  map (fun nx => match val (fst nx) (fst (snd nx)) with Some a => a | None => nobody end) (combine (x_who s) (b_log (x_back s))).
Definition texts (s : xst) : list bytes := map text (b_log (x_back s)).
Definition up_w (s : xst) : list ((nat * nat) * request) := combine (places (texts s)) (vals s).
Definition client_w (qs : list request) : list ((nat * nat) * request) := combine (places (map ser qs)) qs.

Lemma vals_nth s k n x : nth_error (x_who s) k = Some n -> nth_error (b_log (x_back s)) k = Some x ->
  nth_error (vals s) k = Some (match val n (fst x) with Some a => a | None => nobody end).
Proof. intros E1 E2. unfold vals. rewrite nth_error_map, nth_combine, E1, E2. reflexivity. Qed.
Lemma vals_len s : Bound K e s -> length (vals s) = length (b_log (x_back s)).
Proof. intros R. unfold vals. rewrite length_map, length_combine, (Forall2_length (proj2 R)). apply Nat.min_id. Qed.
Lemma up_len s : Bound K e s -> length (up_w s) = length (b_log (x_back s)).
Proof. intros R. unfold up_w. rewrite length_combine, places_len, (vals_len _ R). unfold texts. rewrite length_map. apply Nat.min_id. Qed.
Lemma up_nth s k x a : nth_error (b_log (x_back s)) k = Some x -> nth_error (vals s) k = Some a -> nth_error (up_w s) k = Some (place (texts s) k, a).
Proof. intros E1 E2. unfold up_w. rewrite nth_combine, places_nth. unfold texts. rewrite nth_error_map, E1. cbn. rewrite E2. reflexivity. Qed.
End RECORDS.

Lemma client_nth qs n q : nth_error qs n = Some q -> nth_error (client_w qs) n = Some (span qs n, q).
Proof. intros E. unfold client_w. rewrite nth_combine, places_nth, nth_error_map, E. reflexivity. Qed.
Lemma client_fst qs : map fst (client_w qs) = places (map ser qs).
Proof. unfold client_w. apply map_fst_combine. rewrite places_len, length_map. reflexivity. Qed.
Lemma client_len qs : length (client_w qs) = length qs.
Proof. rewrite <- (length_map fst), client_fst, places_len. apply length_map. Qed.
Theorem client_seq qs : Forall Plain qs -> H1Joint.Excl (map fst (client_w qs)) /\ SMCore.NonEmptyReads (map fst (client_w qs)).
Proof.
  intros P. rewrite client_fst, <- (List.firstn_all (places _)). apply places_seq. apply Forall_map. eapply Forall_impl; [|exact P]. intros q (O & _). exact (ConnSafe.ser_not_nil q O).
Qed.
Theorem client_text qs n q : Forall Plain qs -> nth_error qs n = Some q -> at_place (concat (map ser qs)) (span qs n) = ser q /\ exists c, ReqOctets strict (ser q) q c.
Proof.
  intros P E. split; [change (span qs n) with (place (map ser qs) n); apply text_at; rewrite nth_error_map, E; reflexivity|].
  rewrite Forall_forall in P. eexists. exact (ConnSafe.ser_octets q (proj1 (P q (nth_error_In _ _ E)))).
Qed.

Section DOMAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hc : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : octs) (e : exec K) (us : list bytes).
Hypotheses (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept e))) (LB : length B <= cap) (St : x_start e = begin K Q false B) (G : d_stat K (snd (x_end e)) = DBlk).
Hypotheses (X : Exe K Q (no_undo K) kf cap cap e) (W : Wrote K qs e us) (Fl : FlagsRead K qs e).

(** [HapOrigin.decided_source], with the value computed. *)
Theorem val_source n p h : Decided K e n h -> exists q a, nth_error qs n = Some q /\ val K e n p = Some a /\ Source K Kq C cap (p, h) q a.
Proof.
  intros (w & c & Ew & Rc & HD). destruct (forall2_at _ _ _ (reads_records K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W) _ _ Ew) as (q & Eq & y & r & rest & Cm & F & Rc').
  destruct (forall2_at _ _ _ Fl _ _ Ew) as (q' & Eq' & Fq). rewrite Eq in Eq'. injection Eq' as <-. rewrite Rc' in Rc. injection Rc as <-.
  exists q, (fwd_request p (HapForward.rec_from r (d_body K w))). split; [exact Eq|]. split; [unfold val; rewrite Ew, Rc'; reflexivity|].
  rewrite Forall_forall in Pq. destruct (Pq q (nth_error_In _ _ Eq)) as (Ok & Nc & _).
  split; [exact Ok|exact Nc|]. exists y, r, rest, (d_body K w). split; [exact Cm|]. split; [rewrite <- F; exact Fq|]. split; [exact HD|reflexivity].
Qed.

Variable s : xst.
Hypothesis R : Bound K e s.
Local Abbreviation ts := (texts s).

(** Message [k] with all that is recorded of it. *)
Record Entry (k n : nat) (x : phi * htx) (q a : request) : Prop := mkEntry {
  en_log : nth_error (b_log (x_back s)) k = Some x;
  en_who : nth_error (x_who s) k = Some n;
  en_req : nth_error qs n = Some q;
  en_val : nth_error (up_w K e s) k = Some (place ts k, a);
  en_src : Source K Kq C cap x q a }.
Theorem entry k : k < length (b_log (x_back s)) -> exists n x q a, Entry k n x q a.
Proof.
  intros L. destruct (nth_error (b_log (x_back s)) k) as [[p h]|] eqn:Ex; [|apply nth_error_None in Ex; lia].
  destruct (fwds_from K e 0 s k R L) as (n & I). pose proof I as I'. apply entries_in in I' as (_ & En).
  destruct (fwds_decided K e 0 s 0 n k R I) as (_ & x & Ex' & Dn). rewrite Ex in Ex'. injection Ex' as <-.
  destruct (val_source n p h Dn) as (q & a & Eq & Ev & S). exists n, (p, h), q, a. split; try assumption.
  apply (up_nth K e s k _ a Ex). rewrite (vals_nth K e s k n _ En Ex). cbn [fst]. rewrite Ev. reflexivity.
Qed.

Lemma all_texts : Forall Has_text (b_log (x_back s)).
Proof.
  apply Forall_forall. intros x I. apply In_nth_error in I as (k & E). destruct (entry k ltac:(apply nth_error_Some; congruence)) as (n & x' & q & a & [E' _ _ _ S]).
  rewrite E in E'. injection E' as <-. exact (proj1 (source_text K Kok Kq C cap OK QOK HR Hc _ _ _ S)).
Qed.
Lemma texts_ne : Forall (fun t => t <> []) ts.
Proof.
  apply Forall_forall. intros t I. apply In_nth_error in I as (k & E). unfold texts in E. rewrite nth_error_map in E. destruct (nth_error (b_log (x_back s)) k) as [x|] eqn:Ex; [|discriminate]. injection E as <-.
  destruct (entry k ltac:(apply nth_error_Some; congruence)) as (n & x' & q & a & [E' _ _ _ S]). rewrite Ex in E'. injection E' as <-.
  destruct (source_text K Kok Kq C cap OK QOK HR Hc _ _ _ S) as (_ & U & _). exact (proj1 U).
Qed.
(** What the kernel accepted begins the texts. *)
Lemma sent_front : exists r, concat ts = b_sent (x_back s) ++ r.
Proof. destruct (proj1 R) as (es & Rb). destruct (sent_arranged _ _ Rb all_texts) as (m & p & A). exact (arranged_prefix _ _ _ _ A). Qed.

(** ** The record of the writes to the server (IV514, IV515) *)
Theorem up_seq j : H1Joint.Excl (map fst (firstn j (up_w K e s))) /\ SMCore.NonEmptyReads (map fst (firstn j (up_w K e s))).
Proof.
  rewrite <- firstn_map. unfold up_w at 1 2. rewrite map_fst_combine by (rewrite places_len, (vals_len K e s R); apply length_map). exact (places_seq ts j texts_ne).
Qed.
Theorem up_text k sp a : nth_error (up_w K e s) k = Some (sp, a) ->
  exists t, nth_error ts k = Some t /\ at_place (concat ts) sp = t /\ ReqOctets strict t a (negb (persistent 1 (req_fields a))) /\ ser_ok a = true.
Proof.
  intros E. assert (L : k < length (b_log (x_back s))) by (rewrite <- (up_len K e s R); apply nth_error_Some; congruence).
  destruct (entry k L) as (n & x & q & a' & [Ex _ _ Ev S]). rewrite E in Ev. injection Ev as -> <-. exists (text x).
  assert (Et : nth_error ts k = Some (text x)) by (unfold texts; rewrite nth_error_map, Ex; reflexivity). split; [exact Et|]. split; [exact (text_at _ _ _ Et)|].
  destruct (source_text K Kok Kq C cap OK QOK HR Hc _ _ _ S) as (_ & U & Oa & _). auto.
Qed.

(** How many messages have begun: with an octet accepted by the kernel, with
    an octet in the output buffer, or attached. *)
Definition by_kernel : nat := begun (length (b_sent (x_back s))) ts.
Definition by_buffer : nat := begun (length (b_put (x_back s))) ts.
Definition by_stream : nat := length (b_log (x_back s)).
Theorem cuts_order : by_kernel <= by_buffer /\ by_buffer <= by_stream.
Proof.
  split; [|unfold by_buffer, by_stream; pose proof (begun_le ts (length (b_put (x_back s)))) as L; unfold texts in L at 2; rewrite length_map in L; exact L].
  destruct (proj1 R) as (es & Rb). apply begun_mono. rewrite (proj1 (order _ _ Rb all_texts)), length_app. lia.
Qed.
Theorem kernel_phase k : k < by_stream ->
  (k < by_kernel <-> ~ Phase ts (b_sent (x_back s)) k None_out) /\ (S k < by_kernel -> Phase ts (b_sent (x_back s)) k Whole_out).
Proof. intros L. apply begun_phase. unfold texts. rewrite length_map. exact L. Qed.

(** ** Both records cut at the same number (IV518, IV519) *)
Theorem up_cut c j k : j <= by_stream -> k < j ->
  exists n x q a, Entry k n x q a /\ In ((c, n), k) (firstn j (fwds c s)) /\ nth_error (firstn j (up_w K e s)) k = Some (place ts k, a).
Proof.
  intros Lj L. destruct (entry k ltac:(unfold by_stream in Lj; lia)) as (n & x & q & a & En). exists n, x, q, a. split; [exact En|]. destruct En as [_ Ew _ Ev _].
  assert (Lt : (k <? j) = true) by (apply Nat.ltb_lt; exact L). split.
  - apply (nth_error_In _ k). rewrite nth_error_firstn, Lt. unfold fwds. rewrite entries_nth, Ew. reflexivity.
  - rewrite nth_error_firstn, Lt. exact Ev.
Qed.
Theorem cut_covers c j k : j <= by_stream -> ((exists a, In (a, k) (firstn j (fwds c s))) <-> k < length (firstn j (up_w K e s))).
Proof.
  intros Lj. rewrite length_firstn, (up_len K e s R). fold by_stream. rewrite Nat.min_l by exact Lj. split.
  - intros ([a n] & I). unfold fwds in I. rewrite entries_firstn in I. apply entries_in in I as (_ & E). assert (k < length (firstn j (x_who s))) by (apply nth_error_Some; congruence). rewrite length_firstn in *. lia.
  - intros L. destruct (up_cut c j k Lj L) as (n & _ & _ & _ & _ & I & _). exists (c, n). exact I.
Qed.
End DOMAIN.
