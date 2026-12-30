(** A per-attempt journal. Only reports actually received can inform
    the retry decision. A close or a cancellation can leave it unknown. *)
From Stdlib Require Import List Arith Lia.
From FvHttp Require Import HFH3Shutdown HFH3CancelWire HFH3SignalPolicy.
From FvHttp Require HFGoaway HFH2Push.
Import ListNotations.
Inductive version := H2 | H3.
Record attempt := Try { protocol : version; transaction : nat; serial : nat;
  connection : nat; stream : nat }.
Inductive cause := Reset (code : nat) | Stop (code : nat) | Shutdown (id : nat).
Inductive event := Work (p : progress_event) | Issue (why : cause)
 | Receive (why : cause) | Retry (fresh : attempt).
Definition progress := flat_map (fun e => match e with Work p => [p] | _ => [] end).
Definition excludes a r := match protocol a,r with
 | H2,Reset n => n = 7
 | H3,Reset n | H3,Stop n => n = 267
 | H2,Shutdown i => HFH2Push.guarantees (HFH2Push.Goaway i) (stream a)
 | H3,Shutdown i => HFGoaway.refused i (stream a)
 | _,_ => False end.
Definition honest a l r :=
  let p := processed (progress l) in
  match protocol a,r with
  | H2,Reset n => n = 7 -> HFH2Push.truthful (fun i => i = stream a /\ p)
                         (fun _ => False) (HFH2Push.RefusedStream (stream a))
  | H2,Stop _ => False
  | H2,Shutdown i => HFH2Push.truthful (fun j => j = stream a /\ p)
                         (fun _ => False) (HFH2Push.Goaway i)
  | H3,Reset n => origin_action (progress l) False (ResetSending n) False False
  | H3,Stop n => origin_action (progress l) False (StopReading n) False False
  | H3,Shutdown i => HFGoaway.send HFGoaway.Client None i (fun j => j = stream a /\ p)
  end.
Definition evidence a t := exists r, In (Receive r) t /\ excludes a r.
Definition next a b := transaction b = transaction a /\ serial b = S (serial a) /\
   connection b <> connection a.
Definition legal a t :=
  (forall l r u, t = l ++ Issue r :: u -> honest a l r /\
    (excludes a r -> Forall (fun e => match e with Work _ => False | _ => True end) u)) /\
  (forall l r u, t = l ++ Receive r :: u -> In (Issue r) l) /\
  (forall l b u, t = l ++ Retry b :: u -> evidence a l /\ next a b).

Theorem at_issue a l r : honest a l r -> excludes a r -> ~ processed (progress l).
Proof.
  destruct a as [[|] x y c i], r; cbn [honest excludes protocol stream]; intros H G P.
  - exact (proj1 (H G i eq_refl) (conj eq_refl P)).
  - contradiction.
  - exact (proj1 (H i G) (conj eq_refl P)).
  - exact (reject_only_before_work _ _ _ _ _ H G P).
  - exact (reject_only_before_work _ _ _ _ _ H G P).
  - destruct H as (_ & _ & F). specialize (F i (conj eq_refl P)).
    unfold HFGoaway.refused in G. lia.
Qed.

Lemma retired u : Forall (fun e => match e with Work _ => False | _ => True end) u ->
  progress u = [].
Proof. induction 1; [reflexivity|]. destruct x; [contradiction|exact IHForall|exact IHForall|exact IHForall]. Qed.

Theorem known a t : legal a t -> evidence a t -> ~ processed (progress t).
Proof.
  intros (S & D & _) (r & I & G). apply in_split in I as (l & u & E).
  specialize (D _ _ _ E). apply in_split in D as (p & q & ->).
  rewrite <- app_assoc in E. specialize (S _ _ _ E). destruct S as (H & K).
  pose proof (at_issue _ _ _ H G) as N. specialize (K G). apply retired in K. rewrite E.
  replace (progress (p ++ (Issue r :: q) ++ Receive r :: u)) with (progress p); [exact N|]. unfold progress. rewrite flat_map_app. change (progress p = progress p ++ progress (q ++ Receive r :: u)). change (progress (q ++ Receive r :: u) = []) in K. rewrite K. now rewrite app_nil_r.
Qed.
Theorem retry_identity a t l b u :
  legal a t -> t = l ++ Retry b :: u ->
  next a b /\ b <> a /\ ~ processed (progress t).
Proof.
  intros R E. destruct (proj2 (proj2 R) _ _ _ E) as ((r & I & G) & B).
  split; [exact B|]. split; [intros ->;unfold next in B;lia|].
  apply (known _ _ R). exists r. split; [rewrite E;apply in_or_app;auto|exact G].
Qed.

Definition a2 := Try H2 8 0 2 3.
Definition a3 := Try H3 8 0 2 4.
Definition fresh := Try H3 8 1 3 0.
Definition attempt_log r := [Work Buffered; Issue r; Receive r; Retry fresh].
Definition in_flight := [Work Buffered;Issue (Shutdown 4)].
Definition cancel p := [Work Buffered; Work (Passed p); Issue (Stop 268); Receive (Stop 268)].

Ltac positions := intros l r u E; try (do 5 (try (destruct l as [|? l]; [first [discriminate E|injection E; intros; subst]|try discriminate E]))); try discriminate.
Ltac check_log :=
  unfold legal, attempt_log, cancel,in_flight; split; [|split]; positions;
  cbn [honest protocol a2 a3 stream progress flat_map origin_action server_signal
    HFH3Lifecycle.server_code HFH3Lifecycle.advised excludes HFGoaway.send
    HFGoaway.refused HFH2Push.guarantees HFH2Push.truthful processed next fresh
    serial connection transaction In]; try solve [repeat constructor; intuition (discriminate || lia)].
Theorem rejected : legal a2 (attempt_log (Reset 7)) /\ legal a3 (attempt_log (Reset 267)).
Proof.
  split; check_log.
  all: try (split; [eexists;split; [right;right;left;reflexivity|reflexivity]|unfold next;cbn;lia]).
  all: split; [unfold HFH2Push.truthful,server_signal,HFH3Lifecycle.server_code,HFH3Lifecycle.advised,processed; cbn; firstorder discriminate|intros;repeat constructor].
Qed.

Theorem unresolved :
  legal a3 (cancel false) /\ legal a3 (cancel true) /\
  ~ processed (progress (cancel false)) /\ processed (progress (cancel true)) /\
  ~ evidence a3 (cancel true) /\
  (forall p, hear (View true true false false) (StopReading 268) =
    View false true false false /\ In (Receive (Stop 268)) (cancel p)).
Proof.
  assert (L : forall p, legal a3 (cancel p)).
  { intros p. check_log. all: intuition discriminate. }
  split; [apply L|]. split; [apply L|]. split; [unfold processed;cbn;intuition discriminate|].
  split; [left;right;now left|]. split.
  - intros (r & [E|[E|[E|[E|[]]]]] & H); try discriminate. injection E as <-. discriminate.
  - intros. split; [reflexivity|right;right;right;now left].
Qed.
Theorem in_transit :
  legal a3 in_flight /\ ~ evidence a3 in_flight /\
  evidence a3 (in_flight ++ [Receive (Shutdown 4)]) /\
  ~ legal a3 [Work (Passed true); Issue (Reset 267)].
Proof.
  split.
  - check_log. split; [|intros;constructor].
    unfold HFGoaway.send,processed. cbn. split; [reflexivity|]. split; [reflexivity|].
    intros i [_ H]. intuition discriminate.
  - split; [intros (r & [H|[H|[]]] & _);discriminate|]. split.
    + exists (Shutdown 4). split; [right;right;now left|apply Nat.le_refl].
    + intros [S _]. destruct (S [Work (Passed true)] (Reset 267) [] eq_refl) as [H _].
      apply (at_issue _ _ _ H eq_refl). left. now left.
Qed.
