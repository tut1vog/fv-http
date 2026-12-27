(** * IV533 to IV539: what HAProxy read on the client connection

    From the execution of [HapSafe], as the writers' records of [HapFwdObs]:

    - [hap_places] (IV533): for each request that HAProxy read whole, where
      it began and where it ended, counted from what was received and what
      was left in the buffer.  [places_reads]: these are the places that
      [HapSafe.readers] speaks of;
    - [held] (IV533): the request that HAProxy's record holds;
      [hap_ir]: places and records, one by one.  Neither the client's
      requests nor its writes occur in it;
    - [hap_reads] (IV535 to IV537): with the client's requests written as
      [HapOrigin] has it, the [n]-th read is at the place of the [n]-th
      request and holds it ([Held]);
    - [client_all] (IV538): the client's writes with everything that it
      wrote behind the requests read.  The first of them are [client_w];
    - [unread] (IV534, IV539): the octets that are in HAProxy's buffer behind
      the last request read.  They begin where the client's next write
      begins, and are a beginning of what it wrote from there on.  That is
      all the model has of a read that is not complete: an execution of
      [HapOrigin] ends when a request is complete, and there is no event for
      "HAProxy has begun to read the next one".

    No server, no definition of SD-II.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HSExec HapHeaders HapReq HFOctets.
From FvHttp Require Import SDGeneric.
From FvHttp Require H1Joint SMCore HapFull.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx.
From IVHF Require Import HapHF.
From IVLife Require ConnSafe LifeHS.
From IVLife Require Import HapForward HapMany HapSafe HapOrigin HapFwdRec HapFwdObs.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The record of the reads (IV533) *)
Definition held (c : hrec) : request :=
  mkRequest (hl_m (hr_line c)) (hl_u (hr_line c)) (if ver11 (hl_v (hr_line c)) then (1, 1) else (1, 0)) (hr_hdrs c) (hr_data c) [].
Section READS.
Variable K : Type.
Definition place_from (n : nat) (x : dst K) (n' : nat) (z : octs) : nat * nat := (n - length (d_buf K x), n' - length z).
Fixpoint places_log (n : nat) (x : dst K) (g : list (item K)) (tr : list (dev K)) (y : dloc * dst K) : list (nat * nat) :=
  match g with
  | [] => match d_stat K (snd y) with DBlk => [place_from n x (n + length (d_recvd K tr)) (LifeHS.left K y)] | _ => [] end
  | i :: g => let n' := n + length (d_recvd K (i_steps K i)) in place_from n x n' (d_buf K (i_end i)) :: places_log (n' + length (i_idle K i)) (i_next K i) g tr y
  end.
Definition hap_places (e : exec K) : list (nat * nat) := places_log (length (d_buf K (x_start e))) (x_start e) (x_kept e) (x_steps e) (x_end e).
Definition as_reader (p : nat * nat) : rmsg nat := RM (fst p) (iv (fst p) (snd p)).
Theorem places_reads e : readers K e = map as_reader (hap_places e).
Proof.
  unfold readers, hap_places. generalize (length (d_buf K (x_start e))) as n. generalize (x_start e) as x. induction (x_kept e) as [|i g IH]; intros x n; cbn [HapSafe.hap_reads places_log map].
  - destruct (d_stat K (snd (x_end e))); reflexivity.
  - rewrite IH. reflexivity.
Qed.
Definition hap_ir (e : exec K) : list ((nat * nat) * request) :=
  combine (hap_places e) (map (fun w => match rec_of K w with Some c => held c | None => nobody end) (ends K e)).
End READS.

Lemma some_inj {A : Type} (x y : A) : Some x = Some y -> x = y.
Proof. congruence. Qed.
Lemma place_exact p p' : as_reader p = RM (fst p') (iv (fst p') (snd p')) -> fst p' < snd p' -> p = p'.
Proof.
  destruct p as [a c], p' as [a' c']. cbn [fst snd as_reader]. unfold as_reader. cbn [fst snd]. intros E L. injection E as -> F.
  assert (H : forall u, iv a' c u <-> iv a' c' u) by (intros u; rewrite F; tauto). f_equal. unfold iv in H. pose proof (H (c' - 1)). pose proof (H (c - 1)). pose proof (H c). pose proof (H c'). lia.
Qed.

(** ** What is held of a request (IV537)

    Method, target, version and body, and the fields that [kept] selects:
    their names as written, values and order.  Not said of the others:
    Connection, Upgrade, TE, Transfer-Encoding, and names with "_", which
    HAProxy drops on reading. *)
Record Held (q v : request) : Prop := mkHeld {
  hd_method : req_method v = req_method q;
  hd_target : req_target v = req_target q;
  hd_version : req_version v = req_version q;
  hd_body : req_body v = req_body q;
  hd_fields : filter kept (req_fields v) = filter kept (req_fields q);
  hd_trailers : req_trailers v = [] }.

(** ** The client's writes, all of them (IV538)

    [us]: the texts behind the requests that HAProxy read, [vs]: what they
    are. *)
Definition client_all (qs : list request) (us : list bytes) (vs : list request) : list ((nat * nat) * request) := combine (places (map ser qs ++ us)) (qs ++ vs).
Lemma place_front ts us k : k < length ts -> place (ts ++ us) k = place ts k.
Proof. intros L. unfold place, xlen. rewrite !firstn_app. replace (k - length ts) with 0 by lia. replace (S k - length ts) with 0 by lia. rewrite !firstn_O, !app_nil_r. reflexivity. Qed.
Lemma client_all_nth qs us vs n q : nth_error qs n = Some q -> nth_error (client_all qs us vs) n = Some (span qs n, q).
Proof.
  intros E. assert (L : n < length qs) by (apply nth_error_Some; congruence). unfold client_all. rewrite nth_combine, places_nth, !nth_error_app1 by (rewrite ?length_map; exact L).
  rewrite nth_error_map, E. cbn [option_map]. rewrite place_front by (rewrite length_map; exact L). reflexivity.
Qed.
Lemma client_all_len qs us vs : length vs = length us -> length (client_all qs us vs) = length qs + length us.
Proof. intros L. unfold client_all. rewrite length_combine, places_len, !length_app, length_map, L. apply Nat.min_id. Qed.
Theorem client_all_front qs us vs : length vs = length us -> exists w, client_all qs us vs = client_w qs ++ w.
Proof.
  intros L. exists (skipn (length qs) (client_all qs us vs)). rewrite <- (List.firstn_skipn (length qs) (client_all qs us vs)) at 1. f_equal. apply nth_error_ext. intros k. rewrite nth_error_firstn.
  destruct (Nat.ltb_spec k (length qs)) as [Lk|Lk].
  - destruct (nth_error qs k) as [q|] eqn:E; [|apply nth_error_None in E; lia]. rewrite (client_all_nth _ _ _ _ _ E), (client_nth _ _ _ E). reflexivity.
  - symmetry. apply nth_error_None. rewrite client_len. exact Lk.
Qed.
Theorem client_all_seq qs us vs : length vs = length us -> Forall Plain qs -> Forall (fun u => u <> []) us ->
  H1Joint.Excl (map fst (client_all qs us vs)) /\ SMCore.NonEmptyReads (map fst (client_all qs us vs)).
Proof.
  intros L P N. unfold client_all. rewrite map_fst_combine by (rewrite places_len, !length_app, length_map, L; reflexivity). rewrite <- (List.firstn_all (places _)). apply places_seq. apply Forall_app. split; [|exact N].
  apply Forall_map. eapply Forall_impl; [|exact P]. intros q (O & _). exact (ConnSafe.ser_not_nil q O).
Qed.
Lemma client_all_next qs us vs u v : nth_error us 0 = Some u -> nth_error vs 0 = Some v -> nth_error (client_all qs us vs) (length qs) = Some ((length (xs (map ser qs)), length (xs (map ser qs)) + length u), v).
Proof.
  intros Eu Ev. assert (Et : nth_error (map ser qs ++ us) (length qs) = Some u).
  { rewrite <- (length_map ser qs) at 1. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. exact Eu. }
  assert (Eq : nth_error (qs ++ vs) (length qs) = Some v) by (rewrite nth_error_app2 by lia; rewrite Nat.sub_diag; exact Ev).
  unfold client_all. rewrite nth_combine, places_nth, Et, Eq. cbn [option_map]. unfold place. rewrite (xlen_next _ _ _ Et).
  replace (xlen (length qs) (map ser qs ++ us)) with (length (xs (map ser qs))); [reflexivity|].
  unfold xlen. rewrite <- (length_map ser qs), List.firstn_app, Nat.sub_diag, List.firstn_all, firstn_O, app_nil_r. reflexivity.
Qed.

Section DOMAIN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : istages K) (kf : K -> N).
Hypotheses (OK : IncOk K Kok C) (QOK : QuietOk K Kok C Kq) (IO : InitOk K C kf) (HR : HeadReads (whole0 K C)).
Local Abbreviation Q := (quiet_stages K Kq C).
Variable cap : nat.
Hypothesis Hc : (Z.of_nat cap <= 2147483647)%Z.
Variables (qs : list request) (B : octs) (e : exec K) (us : list bytes).
Hypotheses (Pq : Forall Plain qs) (Lq : length qs = S (length (x_kept e))) (LB : length B <= cap) (St : x_start e = begin K Q false B) (G : d_stat K (snd (x_end e)) = DBlk).
Hypotheses (X : Exe K Q (no_undo K) kf cap cap e) (W : Wrote K qs e us).

Lemma completes_held q y r rest len : ser_ok q = true -> req_method q <> m_connect -> Completes K Kq C cap (ser q ++ y) r rest -> Held q (held (rec_from r len)).
Proof.
  intros Ok Nc A. destruct (client_record K Kok Kq C cap OK QOK HR Hc _ _ _ _ Ok Nc A) as (_ & Em & Et & Ev & Ed & _ & s & Hi).
  destruct (ser_parts q Ok) as (NT & Ho & Ve & Fk & Cl & _).
  assert (H1 : length (field_values s_host (req_fields q)) <= 1) by (destruct (HapFull.host_one _ Ho) as (h & ->); cbn; lia).
  assert (L1 : length (field_values s_content_length (req_fields q)) <= 1 /\ Forall (matches content_length) (field_values s_content_length (req_fields q))).
  { unfold cl_ok in Cl. destruct (field_values s_content_length (req_fields q)) as [|v [|v2 vs]]; [cbn; auto|split; [cbn; lia|constructor; [apply matchb_spec; apply andb_true_iff in Cl as [Cl _]; exact Cl|constructor]]|discriminate Cl]. }
  destruct L1 as [L1 L2]. pose proof (index_all_kept _ _ _ _ Hi eq_refl (conj H1 (fun _ => eq_refl)) (conj L1 (fun _ => eq_refl)) L2) as Kp.
  split; cbn [held req_method req_target req_version req_body req_fields req_trailers rec_from hr_line hr_hdrs hr_data]; try assumption; [rewrite Ev; congruence|reflexivity].
Qed.

Lemma ends_len : length (ends K e) = length qs.
Proof. unfold ends. rewrite length_app, length_map, Lq. cbn [length]. lia. Qed.
Lemma places_len_ends : length (hap_places K e) = length (ends K e).
Proof.
  rewrite ends_len, <- (length_map as_reader), <- places_reads. destruct (reads_at K Kok Kq C kf OK QOK IO HR cap cap qs B e Hc Hc Pq Lq LB St G us X W) as (-> & _).
  generalize qs, 0. intros l. induction l as [|q l IH]; intros a; [reflexivity|]. cbn. f_equal. apply IH.
Qed.

(** ** The reads are the client's requests (IV535 to IV537) *)
Theorem hap_reads n q : nth_error qs n = Some q -> exists v, nth_error (hap_ir K e) n = Some (span qs n, v) /\ Held q v.
Proof.
  intros E. destruct (read_span_at K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W n q E) as (Rd & Es & Ls).
  rewrite places_reads, nth_error_map in Rd. destruct (nth_error (hap_places K e) n) as [sp|] eqn:Ep; [|discriminate]. cbn [option_map] in Rd. apply some_inj in Rd.
  assert (L : n < length (ends K e)) by (rewrite <- places_len_ends; apply nth_error_Some; congruence). destruct (nth_error (ends K e) n) as [w|] eqn:Ew; [|apply nth_error_None in Ew; lia].
  destruct (forall2_at _ _ _ (reads_records K Kok Kq C kf OK QOK IO HR cap Hc qs B e us Pq Lq LB St G X W) _ _ Ew) as (q' & Eq' & y & r & rest & Cm & _ & Rc). rewrite E in Eq'. injection Eq' as <-.
  destruct (proj1 (Forall_forall _ _) Pq q (nth_error_In _ _ E)) as (Ok & Nc & _). exists (held (rec_from r (d_body K w))). split; [|exact (completes_held _ _ _ _ _ Ok Nc Cm)].
  unfold hap_ir. rewrite nth_combine, Ep, nth_error_map, Ew. cbn [option_map]. rewrite Rc. repeat f_equal. exact (place_exact sp (span qs n) Rd Ls).
Qed.
Theorem hap_ir_len : length (hap_ir K e) = length qs.
Proof. unfold hap_ir. rewrite length_combine, length_map, places_len_ends, Nat.min_id. exact ends_len. Qed.

(** ** What was received and is not part of a request read (IV534, IV539) *)
Definition waiting : octs := LifeHS.left K (x_end e).
Theorem unread : arrived K e = xs (map ser qs) ++ waiting /\ exists z, xs us = waiting ++ z.
Proof.
  destruct (reads_at K Kok Kq C kf OK QOK IO HR cap cap qs B e Hc Hc Pq Lq LB St G us X W) as (_ & A). split; [exact A|].
  destruct W as (z & E). exists z. rewrite A, xs_app, <- app_assoc in E. exact (app_inv_head _ _ _ E).
Qed.
End DOMAIN.
