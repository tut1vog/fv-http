(** * HF-III-C, one stream of octets as a sequence of messages (HF113, HF114; RFC 9112 §2.2, §9.3, §9.6)

    [HFServerRead.ServerSays] is about the first message in the input.
    [Sequence px lim lv x l m z]: a server, a proxy or not ([px]), has made
    [l] of the octets [x] of one connection, message by message, and stands
    in [m] with [z] unused.

    An entry of [l] is a request that was taken or one that was refused.
    [m] says how it goes on:

    - [Reading]: the next message begins at [z];
    - [Passing]: the message at [z] was refused, and has to come in as a
      whole before the next one can be read;
    - [Halted]: nothing more is read as a request.  A server may halt
      whenever it likes; it must after a request that ends the connection
      ([halts_after]) and after an error whose end is not known
      ([HFServerRead.ServerThen]).

    That a response was sent plays no part: a server may take the next
    request before it has answered the last (§9.3.2).

    - [sequence_agree]: two servers that read the same octets, each in any
      permitted way, have the same requests in the same places, and never
      disagree on where one begins;
    - [sequence_sent]: of the octets a client sends, the [i]-th entry is
      about the [i]-th request, whether taken or refused;
    - [sequence_exists]: the reference reader, one message after another,
      is such a server. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response HFContext HFOctets HFWaits HFServerRead HFPersist.
Import ListNotations.

(** A request that was taken, or a refusal: its status, and the method its
    response is framed for ([HFDuplex.AnswersFor]).  [Idled m]: no request
    had begun, and the server gave up waiting on the connection; its 408
    answers no request (HS-O44c, RFC 9110 §15.5.9, RFC 9112 §9.5).  It is
    an entry of the connection, not of a request: it consumes nothing, it
    is the last ([sequence_idled_last]), and it is not counted among the
    requests ([asked]).  That nothing is read after it is HF's choice of
    model: the server sends it because it gives up on the connection. *)
Inductive entry := Took (q : request) | Refused (st : nat) (m : bytes) | Idled (m : bytes).

(** Whether an entry is about a request. *)
Definition asked (a : entry) : bool := match a with Idled _ => false | _ => true end.
(** [Bodying q] (HF-III-H1, HF-R4): the server has taken the header
    section of [q] and not yet read its content; it may answer before it
    does (RFC 9110 §10.1.1, §15.2; RFC 9112 §9.5).  [q] is the request the
    content will complete: reading the content checks it ([R1_rest]). *)
Inductive smode := Reading | Passing | Halted | Bodying (q : request).

(** Whether the server may read on after a request (§9.3). *)
Definition MayGoOn (px : bool) (q : request) (c : bool) : Prop := c = false /\ ReqPersists px q.

(** A refused message the server reads past: its end is known
    ([HFServerRead.Passed]), and the connection persists after it for this
    recipient (§9.3), so that a proxy does not read on after a refused
    HTTP/1.0 request either (HF-F66). *)
Definition PassedBy (px : bool) (x r : bytes) : Prop :=
  exists m t minor fs x1 b tr, Head lenient_req x (m, t, (1, minor)) fs x1 /\ ReqBody lenient_req m minor fs x1 b tr r false /\
    Persists px false minor fs true.
Lemma passed_by_passed px x r : PassedBy px x r -> Passed x r.
Proof. intros (m & t & minor & fs & x1 & b & tr & H & B & P). apply persists_iff in P as [P _]. exists m, t, minor, fs, x1, b, tr. auto. Qed.
Lemma passed_passed_by x r : Passed x r -> PassedBy false x r.
Proof. intros (m & t & minor & fs & x1 & b & tr & H & B & P). exists m, t, minor, fs, x1, b, tr. split; [exact H|]. split; [exact B|]. apply persists_iff. auto. Qed.
Lemma passed_by_origin x r : PassedBy false x r <-> Passed x r.
Proof. split; [apply passed_by_passed|apply passed_passed_by]. Qed.
(** A proxy never reads past a refused HTTP/1.0 request. *)
Theorem proxy_10_not_passed x r m t fs x1 : Head lenient_req x (m, t, (1, 0)) fs x1 -> ~ PassedBy true x r.
Proof.
  intros H (m' & t' & minor & fs' & x1' & b & tr & H' & _ & P). destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & _). injection E as _ _ <-.
  discriminate (proxy_10_closes _ _ P).
Qed.

(** The status was permitted when it was chosen: on what had arrived. *)
Definition RefusedAt (lim : limits) (lv : level) (x : bytes) (st : nat) : Prop :=
  exists u y e, x = u ++ y /\ ReqBegun lv u /\ ServerSays lim lv e u (SRefuse (Some st)).

(** The header section of [q] is at the front of [x]: what the server
    can know of [q] before its content (HF-R4). *)
Definition HeadOf (x : bytes) (q : request) : Prop :=
  exists x1, Head lenient_req x (req_method q, req_target q, req_version q) (req_fields q) x1 /\ fst (req_version q) = 1 /\
    target_ok lenient_req (req_method q) (req_target q) = true /\ host_ok (snd (req_version q)) (req_fields q) = true /\ conn_noctl (req_fields q) = true.
Lemma head_of_more x q y : HeadOf x q -> HeadOf (x ++ y) q.
Proof.
  intros (x1 & H & A). destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & G). exists (x1 ++ y). split; [rewrite <- app_assoc; apply G|exact A].
Qed.

Inductive Sequence (px : bool) (lim : limits) (lv : level) : bytes -> list entry -> smode -> bytes -> Prop :=
| Q_here x : Sequence px lim lv x [] Reading x
| Q_halt x : Sequence px lim lv x [] Halted x
| Q_take x q r c l m z : Req lenient_req x q r c -> MayGoOn px q c -> Sequence px lim lv r l m z -> Sequence px lim lv x (Took q :: l) m z
| Q_last x q r c : Req lenient_req x q r c -> Sequence px lim lv x [Took q] Halted r
| Q_pass x st a r l m z : RefusedAt lim lv x st -> PassedBy px x r -> Sequence px lim lv r l m z -> Sequence px lim lv x (Refused st a :: l) m z
| Q_passing x st a : RefusedAt lim lv x st -> Sequence px lim lv x [Refused st a] Passing x
| Q_stop x st a : RefusedAt lim lv x st -> Sequence px lim lv x [Refused st a] Halted x
| Q_idle x a : Sequence px lim lv x [Idled a] Halted x
(* HF-R4: the header section of the next request is in, its content is
   not; the request is logged once its content is read *)
| Q_head x q : HeadOf x q -> Sequence px lim lv x [] (Bodying q) x.

(** ** Later octets *)
Lemma refused_later lim lv x st y : RefusedAt lim lv x st -> RefusedAt lim lv (x ++ y) st.
Proof. intros (u & w & e & -> & B & H). exists u, (w ++ y), e. rewrite app_assoc. auto. Qed.
Lemma passed_more x r y : Passed x r -> Passed (x ++ y) (r ++ y).
Proof. intros P. destruct (passed_cut _ _ P) as (u & -> & _ & G). rewrite <- app_assoc. apply G. Qed.
Lemma passed_by_cut px x r : PassedBy px x r -> exists u, x = u ++ r /\ u <> [] /\ forall z, PassedBy px (u ++ z) z.
Proof.
  intros (m & t & minor & fs & x1 & b & tr & H & B & K). destruct (head_cut _ _ _ _ _ H) as (u & -> & Nu & G).
  assert (X : exists v, x1 = v ++ r /\ forall z, ReqBody lenient_req m minor fs (v ++ z) b tr z false).
  { unfold ReqBody in *. destruct (bytes_eqb m s_CONNECT); [destruct B as (-> & -> & -> & F); exists []; auto|exact (body_cut _ _ _ _ _ _ _ _ B)]. }
  destruct X as (v & -> & Y). exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
  exists m, t, minor, fs, (v ++ z), b, tr. auto.
Qed.
Lemma passed_by_more px x r y : PassedBy px x r -> PassedBy px (x ++ y) (r ++ y).
Proof. intros P. destruct (passed_by_cut _ _ _ P) as (u & -> & _ & G). rewrite <- app_assoc. apply G. Qed.

(** What has been read stays, and what comes is behind what is unused. *)
Theorem sequence_more px lim lv x l m z y : Sequence px lim lv x l m z -> Sequence px lim lv (x ++ y) l m (z ++ y).
Proof.
  induction 1 as [x|x|x q r c l m z R G _ IH|x q r c R|x st a r l m z E P _ IH|x st a E|x st a E|x a|x q Hq].
  - apply Q_here.
  - apply Q_halt.
  - exact (Q_take _ _ _ _ _ _ _ _ _ _ (req_more _ _ _ _ _ y R) G IH).
  - exact (Q_last _ _ _ _ _ _ _ (req_more _ _ _ _ _ y R)).
  - exact (Q_pass _ _ _ _ _ _ _ _ _ _ (refused_later _ _ _ _ y E) (passed_by_more _ _ _ y P) IH).
  - apply Q_passing, refused_later, E.
  - apply Q_stop, refused_later, E.
  - apply Q_idle.
  - apply Q_head, head_of_more, Hq.
Qed.

(** ** One message more *)
Inductive Reads1 (px : bool) (lim : limits) (lv : level) : smode -> bytes -> option entry -> smode -> bytes -> Prop :=
| R1_halt m z : Reads1 px lim lv m z None Halted z
| R1_take q r c m z : Req lenient_req z q r c -> m = Halted \/ (m = Reading /\ MayGoOn px q c) -> Reads1 px lim lv Reading z (Some (Took q)) m r
| R1_refuse st a m z r : RefusedAt lim lv z st -> (r = z /\ (m = Passing \/ m = Halted)) \/ (PassedBy px z r /\ m = Reading) -> Reads1 px lim lv Reading z (Some (Refused st a)) m r
| R1_passed z r : PassedBy px z r -> Reads1 px lim lv Passing z None Reading r
  (* nothing of a request has come: the server may give up on the
     connection (HS-O44c); its own condition, that it has waited, is
     [HFServerConn.k_late] *)
| R1_idle z a : blank z = true -> Reads1 px lim lv Reading z (Some (Idled a)) Halted z
  (* HF-R4: the header section of a request, read before its content;
     then its content, which completes that very request *)
| R1_head q z : HeadOf z q -> Reads1 px lim lv Reading z None (Bodying q) z
| R1_rest q r c m z : Req lenient_req z q r c -> m = Halted \/ (m = Reading /\ MayGoOn px q c) -> Reads1 px lim lv (Bodying q) z (Some (Took q)) m r
  (* it may stop before the content is in (§9.6): the request is not taken *)
| R1_drop q z : Reads1 px lim lv (Bodying q) z None Halted z.

Definition with_entry (l : list entry) (o : option entry) : list entry := match o with Some a => l ++ [a] | None => l end.

Theorem sequence_step px lim lv x l m z o m' z' : Sequence px lim lv x l m z -> Reads1 px lim lv m z o m' z' -> Sequence px lim lv x (with_entry l o) m' z'.
Proof.
  intros H R. induction H as [x|x|x q r c l m z Rq G _ IH|x q r c Rq|x st a r l m z E P _ IH|x st a E|x st a E|x a|x q Hq].
  - inversion R as [|q r c ? ? Rq D|st a ? ? r E D| |? a|q0 ? Hq0| |]; subst; cbn [with_entry app].
    + apply Q_halt.
    + destruct D as [->|[-> G]]; [exact (Q_last _ _ _ _ _ _ _ Rq)|exact (Q_take _ _ _ _ _ _ _ _ _ _ Rq G (Q_here _ _ _ _))].
    + destruct D as [[-> [->| ->]]|[P ->]]; [exact (Q_passing _ _ _ _ _ a E)|exact (Q_stop _ _ _ _ _ a E)|exact (Q_pass _ _ _ _ _ a _ _ _ _ E P (Q_here _ _ _ _))].
    + apply Q_idle.
    + apply Q_head; assumption.
  - inversion R; subst. apply Q_halt.
  - specialize (IH R). destruct o; exact (Q_take _ _ _ _ _ _ _ _ _ _ Rq G IH).
  - inversion R; subst. exact (Q_last _ _ _ _ _ _ _ Rq).
  - specialize (IH R). destruct o; exact (Q_pass _ _ _ _ _ a _ _ _ _ E P IH).
  - inversion R as [| | |? r P| | | |]; subst; cbn [with_entry]; [exact (Q_stop _ _ _ _ _ a E)|exact (Q_pass _ _ _ _ _ a _ _ _ _ E P (Q_here _ _ _ _))].
  - inversion R; subst. exact (Q_stop _ _ _ _ _ a E).
  - inversion R; subst. apply Q_idle.
  - inversion R; subst; cbn [with_entry app]; try apply Q_halt.
    match goal with Rq : Req _ _ _ _ _, D : _ \/ _ |- _ =>
      destruct D as [->|[-> G]]; [exact (Q_last _ _ _ _ _ _ _ Rq)|exact (Q_take _ _ _ _ _ _ _ _ _ _ Rq G (Q_here _ _ _ _))] end.
Qed.

(** It may halt anywhere; and once it has, nothing is added (§9.6). *)
Theorem halted_stays px lim lv z o m' z' : Reads1 px lim lv Halted z o m' z' -> o = None /\ m' = Halted /\ z' = z.
Proof. intros H. inversion H. auto. Qed.

Theorem halts_after px lim lv z q m r : Reads1 px lim lv Reading z (Some (Took q)) m r -> ~ ReqPersists px q -> m = Halted.
Proof. intros H N. inversion H as [|? ? c ? ? _ [->|[_ [_ G]]]| | | | | |]; subst; [reflexivity|contradiction]. Qed.
(** The same when the content completes a request whose header section was read first. *)
Theorem rest_halts px lim lv z q q' m r : Reads1 px lim lv (Bodying q') z (Some (Took q)) m r -> ~ ReqPersists px q -> m = Halted.
Proof. intros H N. inversion H as [| | | | | |? ? c ? ? _ [->|[_ [_ G]]]|]; subst; [reflexivity|contradiction]. Qed.
Corollary close_halts px lim lv z q m r : Reads1 px lim lv Reading z (Some (Took q)) m r -> HFClientRead.says_close (req_fields q) = true -> m = Halted.
Proof. intros H C. apply (halts_after _ _ _ _ _ _ _ H). intros P. apply persists_close in P. congruence. Qed.
Corollary proxy_10_halts lim lv z q m r : Reads1 true lim lv Reading z (Some (Took q)) m r -> snd (req_version q) = 0 -> m = Halted.
Proof. intros H V. apply (halts_after _ _ _ _ _ _ _ H). unfold ReqPersists. rewrite V. intros P. discriminate (proxy_10_closes _ _ P). Qed.

(** In a sequence: a request that ends the connection is the last. *)
Theorem sequence_last px lim lv x l1 q l2 m z : Sequence px lim lv x (l1 ++ Took q :: l2) m z -> ~ ReqPersists px q -> l2 = [] /\ m = Halted.
Proof.
  intros H N. remember (l1 ++ Took q :: l2) as l eqn:E. revert l1 E. induction H as [x|x|x q0 r c l m z Rq [_ G] _ IH|x q0 r c Rq|x st a r l m z E0 P _ IH|x st a E0|x st a E0|x a|x q0 Hq]; intros l1 E.
  1,2: destruct l1; discriminate E.
  - destruct l1 as [|a0 l1]; injection E as E1 E2; [subst; contradiction|exact (IH l1 E2)].
  - destruct l1 as [|a0 [|? ?]]; [injection E as _ <-; auto|discriminate E..].
  - destruct l1 as [|a0 l1]; [discriminate E|]. injection E as _ E. exact (IH l1 E).
  - destruct l1 as [|a0 [|? ?]]; discriminate E.
  - destruct l1 as [|a0 [|? ?]]; discriminate E.
  - destruct l1 as [|a0 [|? ?]]; discriminate E.
  - destruct l1; discriminate E.
Qed.

(** ** Where a message ends is not the server's choice *)
Lemma passed_end p x q r c r' : ws_colon p = false -> Req p x q r c -> Passed x r' -> r' = r.
Proof.
  intros W R (m' & t' & minor' & fs' & x1' & b' & tr' & H' & B' & _). apply (Req_mono p lenient_req (profile_le_lenient_req p W)) in R.
  destruct R as [? m t maj minor fs x1 b tr ? forced ? H M _ _ _ B _]. rewrite M in H.
  destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & V & <-). injection E as <- <- <-. unfold ReqBody in B, B'.
  destruct (bytes_eqb m s_CONNECT); [destruct B as (_ & _ & -> & _), B' as (_ & _ & -> & _); reflexivity|].
  destruct (body_exec_complete _ _ _ _ _ _ _ _ _ B V (S (length x1))) as (w & E & _); [lia|].
  destruct (body_exec_complete _ _ _ _ _ _ _ _ _ B' (fs_sim_refl _) (S (length x1))) as (w' & E' & _); [lia|]. rewrite E in E'. injection E' as _ _ _ Er || injection E' as _ _ Er. symmetry. exact Er.
Qed.

(** Two entries for the same message. *)
Definition SameEntry (a b : entry) : Prop := match a, b with Took q, Took q' => req_sim q q' | _, _ => True end.
Inductive Agree : list entry -> list entry -> Prop :=
| G_left l : Agree [] l
| G_right l : Agree l []
| G_both a b l l' : SameEntry a b -> Agree l l' -> Agree (a :: l) (b :: l').

(** What an entry leaves for the next. *)
Lemma sequence_uncons px lim lv x a l m z : Sequence px lim lv x (a :: l) m z ->
  match a with Took q => exists r c, Req lenient_req x q r c /\ (l <> [] -> MayGoOn px q c) /\ (l = [] \/ Sequence px lim lv r l m z)
  | Refused st _ => RefusedAt lim lv x st /\ (l = [] \/ exists r, PassedBy px x r /\ Sequence px lim lv r l m z)
  | Idled _ => l = [] /\ m = Halted /\ z = x end.
Proof.
  intros H. remember (a :: l) as l0 eqn:E. destruct H as [x|x|x q r c l1 m z Rq G H|x q r c Rq|x st a0 r l1 m z E0 P H|x st a0 E0|x st a0 E0|x a0|xh qh Hh]; try discriminate E; injection E as <- <-.
  - exists r, c. auto.
  - exists r, c. split; [exact Rq|]. split; [intros N; destruct (N eq_refl)|auto].
  - split; [exact E0|]. right. eauto.
  - auto.
  - auto.
  - auto.
Qed.

Theorem sequence_agree px1 px2 lim1 lim2 lv1 lv2 x l1 l2 m1 m2 z1 z2 :
  Sequence px1 lim1 lv1 x l1 m1 z1 -> Sequence px2 lim2 lv2 x l2 m2 z2 -> Agree l1 l2.
Proof.
  revert x l2 m1 m2 z1 z2. induction l1 as [|a l1 IH]; intros x l2 m1 m2 z1 z2 H1 H2; [constructor|]. destruct l2 as [|b l2]; [constructor|].
  apply sequence_uncons in H1, H2. constructor.
  - destruct a, b; cbn [SameEntry]; auto. destruct H1 as (r & c & R & _), H2 as (r' & c' & R' & _). exact (proj2 (req_one_cut _ _ _ _ _ _ _ _ _ R R')).
  - assert (K : l1 = [] \/ l2 = [] \/ exists r, Sequence px1 lim1 lv1 r l1 m1 z1 /\ Sequence px2 lim2 lv2 r l2 m2 z2).
    { destruct a as [q|st a|a0]; [| |left; exact (proj1 H1)]; destruct b as [q'|st' a'|b0]; try (right; left; exact (proj1 H2)).
      - destruct H1 as (r & c & R & _ & [->|H1]); [auto|]. destruct H2 as (r' & c' & R' & _ & [->|H2]); [auto|]. destruct (req_one_cut _ _ _ _ _ _ _ _ _ R R') as [<- _]. eauto.
      - destruct H1 as (r & c & R & _ & [->|H1]); [auto|]. destruct H2 as (_ & [->|(r' & P & H2)]); [auto|]. rewrite (passed_end lenient_req _ _ _ _ _ eq_refl R (passed_by_passed _ _ _ P)) in H2. eauto.
      - destruct H2 as (r & c & R & _ & [->|H2]); [auto|]. destruct H1 as (_ & [->|(r' & P & H1)]); [auto|]. rewrite (passed_end lenient_req _ _ _ _ _ eq_refl R (passed_by_passed _ _ _ P)) in H1. eauto.
      - destruct H1 as (_ & [->|(r & P & H1)]); [auto|]. destruct H2 as (_ & [->|(r' & P' & H2)]); [auto|]. rewrite (passed_one _ _ _ (passed_by_passed _ _ _ P) (passed_by_passed _ _ _ P')) in H1. eauto. }
    destruct K as [->|[->|(r & K1 & K2)]]; [constructor|constructor|]. exact (IH _ _ _ _ _ _ K1 K2).
Qed.

(** ** The octets of a client *)
Inductive Texts : list request -> bytes -> Prop :=
| X_none : Texts [] []
| X_cons q u c qs v : ReqOctets strict u q c -> Texts qs v -> Texts (q :: qs) (u ++ v).
Lemma texts_app qs v q u c : Texts qs v -> ReqOctets strict u q c -> Texts (qs ++ [q]) (v ++ u).
Proof.
  induction 1 as [|q0 u0 c0 qs v U0 _ IH]; intros U; cbn [app].
  - rewrite <- (app_nil_r u). exact (X_cons _ _ _ _ _ U X_none).
  - rewrite <- app_assoc. exact (X_cons _ _ _ _ _ U0 (IH U)).
Qed.

(** The entries are about the requests, one by one: the octets [x] are
    the beginning of what the client sends, cut anywhere. *)
Theorem sequence_sent px lim lv x l m z qs v b : Sequence px lim lv x l m z -> Texts qs v -> v = x ++ b ->
  forall i q', nth_error l i = Some (Took q') -> exists q, nth_error qs i = Some q /\ req_sim q q'.
Proof.
  intros H T E. revert x l m z b H E. induction T as [|q u c qs v U T IH]; intros x l m z b H E i q' I0.
  - symmetry in E. apply app_eq_nil in E as [-> _]. exfalso.
    assert (N : forall q r c, ~ Req lenient_req [] q r c). { intros q r c R. apply req_octets in R as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
    assert (NP : forall r, ~ PassedBy px [] r). { intros r P. destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction. }
    destruct l as [|a l]; [destruct i; discriminate I0|]. apply sequence_uncons in H. destruct a as [q|st a|a0]; [destruct H as (r & c & R & _); exact (N _ _ _ R)| |destruct H as (-> & _); destruct i as [|[|i]]; discriminate I0].
    destruct H as (_ & [->|(r & P & _)]); [destruct i as [|[|i]]; discriminate I0|exact (NP _ P)].
  - pose proof (proj2 U v) as R0. cbv beta in R0. rewrite E in R0.
    destruct l as [|a l]; [destruct i; discriminate I0|]. apply sequence_uncons in H. destruct i as [|i].
    + injection I0 as ->. destruct H as (r & c' & R & _). exists q. split; [reflexivity|]. exact (proj2 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R))).
    + cbn [nth_error] in I0 |- *. assert (K : l = [] \/ exists r, v = r ++ b /\ Sequence px lim lv r l m z).
      { destruct a as [q0|st a|a0]; [| |left; exact (proj1 H)].
        - destruct H as (r & c' & R & _ & [->|H]); [auto|]. right. exists r. split; [|exact H]. exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R))).
        - destruct H as (_ & [->|(r & P & H)]); [auto|]. right. exists r. split; [|exact H]. symmetry. exact (passed_end strict _ _ _ _ _ eq_refl R0 (passed_more _ _ b (passed_by_passed _ _ _ P))). }
      destruct K as [->|(r & Ev & K)]; [destruct i; discriminate I0|]. exact (IH _ _ _ _ _ K Ev i q' I0).
Qed.

(** HF-R4: a header section read before its content is that of the
    client's next request: the same request-line. *)
Lemma req_head_line x q r c rl fs x1 : Req lenient_req x q r c -> Head lenient_req x rl fs x1 -> rl = (req_method q, req_target q, req_version q).
Proof.
  intros R H. inversion R as [? m' t' maj minor' fs' x1' b tr ? f ? H' _ _ _ _ _ _]; subst.
  destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & _). exact E.
Qed.
Theorem sequence_head px lim lv x l q z qs v b : Sequence px lim lv x l (Bodying q) z -> Texts qs v -> v = x ++ b ->
  exists q', nth_error qs (length l) = Some q' /\ req_method q' = req_method q /\ req_target q' = req_target q /\ req_version q' = req_version q.
Proof.
  intros H. remember (Bodying q) as m eqn:Em. revert qs v b. induction H as [x|x|x q1 r c l m z R G _ IH|x q1 r c R|x st a r l m z F P _ IH|x st a F|x st a F|x a|x q1 Hq];
    intros qs v b T E; try discriminate Em.
  - destruct T as [|q0 u c0 qs v U T]; [symmetry in E; apply app_eq_nil in E as [-> _]; apply req_octets in R as (u & Eu & Nu & _); symmetry in Eu; apply app_eq_nil in Eu as [-> _]; contradiction|].
    pose proof (proj2 U v) as R0. cbv beta in R0. rewrite E in R0. apply (Req_mono strict lenient_req (profile_le_strict lenient_req)) in R0.
    destruct (IH Em qs v b T (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R)))) as (q' & N & X). exists q'. exact (conj N X).
  - destruct T as [|q0 u c0 qs v U T]; [symmetry in E; apply app_eq_nil in E as [-> _]; destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & _); symmetry in Eu; apply app_eq_nil in Eu as [-> _]; contradiction|].
    pose proof (proj2 U v) as R0. cbv beta in R0. rewrite E in R0. apply (Req_mono strict lenient_req (profile_le_strict lenient_req)) in R0.
    assert (Ev : v = r ++ b) by (symmetry; exact (passed_end lenient_req _ _ _ _ _ eq_refl R0 (passed_more _ _ b (passed_by_passed _ _ _ P)))).
    destruct (IH Em qs v b T Ev) as (q' & N & X). exists q'. exact (conj N X).
  - injection Em as <-. destruct Hq as (x1 & Hd & _). destruct (head_cut _ _ _ _ _ Hd) as (u0 & -> & Nu & Gh).
    destruct T as [|q0 u c0 qs v U T]; [symmetry in E; apply app_eq_nil in E as [Ex _]; apply app_eq_nil in Ex as [-> _]; contradiction|].
    pose proof (proj2 U v) as R0. cbv beta in R0. rewrite E in R0. apply (Req_mono strict lenient_req (profile_le_strict lenient_req)) in R0.
    pose proof (Gh (x1 ++ b)) as Hd'. rewrite app_assoc in Hd'. pose proof (req_head_line _ _ _ _ _ _ _ R0 Hd') as Eq. injection Eq as E1 E2 E3.
    exists q0. cbn [length nth_error]. auto.
Qed.

(** ** The reference server reads such a sequence

    [Exec.spec], one message after another as long as it accepts and the
    connection persists. *)
Theorem sequence_exists p lim lv x : ws_colon p = false -> exists rs m z, Sequence false lim lv x (map Took rs) m z /\
  (m = Reading -> forall q r c, spec p z <> OAccept q r c).
Proof.
  intros W. remember (length x) as n eqn:E. revert x E. induction n as [n IH] using lt_wf_ind. intros x ->.
  destruct (spec p x) as [q r c|st|] eqn:Sp; [|exists [], Reading, x; split; [apply Q_here|intros _; congruence]..].
  apply spec_accept in Sp. apply (Req_mono p lenient_req (profile_le_lenient_req p W)) in Sp. destruct c.
  - exists [q], Halted, r. split; [exact (Q_last _ _ _ _ _ _ _ Sp)|discriminate].
  - assert (L : length r < length x).
    { destruct (proj1 (req_octets _ _ _ _ _) Sp) as (u & -> & N & _). rewrite length_app. destruct u; [contradiction|cbn; lia]. }
    destruct (IH _ L r eq_refl) as (rs & m & z & K & F). exists (q :: rs), m, z. split; [|exact F].
    exact (Q_take _ _ _ _ _ _ _ _ _ _ Sp (conj eq_refl (kept_req _ _ _ Sp)) K).
Qed.

(** ** A sequence is single reads, one after another

    The answer to the question how reading a connection relates to reading
    one message: the [i]-th entry is one reading of the octets that are
    left after the first [i] entries, exactly as if they were all there
    were ([HFServerRead.ServerSays], or [HFIncr.feed_once] when they come
    piece by piece); the first [i] entries are a sequence of their own that
    ends there, so that what was read before is kept. *)
Definition ReadAt (lim : limits) (lv : level) (y : bytes) (a : entry) : Prop :=
  match a with Took q => exists r c, Req lenient_req y q r c | Refused st _ => RefusedAt lim lv y st | Idled _ => True end.

Theorem sequence_split px lim lv x l m z i a : Sequence px lim lv x l m z -> nth_error l i = Some a ->
  exists u y, x = u ++ y /\ Sequence px lim lv x (firstn i l) Reading y /\ ReadAt lim lv y a.
Proof.
  intros H. revert i. induction H as [x|x|x q r c l m z R G H IH|x q r c R|x st a0 r l m z F P H IH|x st a0 F|x st a0 F|x a0|xh qh Hh]; intros i N.
  - destruct i; discriminate N.
  - destruct i; discriminate N.
  - destruct i as [|i].
    + injection N as <-. exists [], x. split; [reflexivity|]. split; [apply Q_here|]. exists r, c. exact R.
    + destruct (IH i N) as (u & y & E & K & A). destruct (proj1 (req_octets _ _ _ _ _) R) as (u0 & -> & _). exists (u0 ++ u), y.
      split; [rewrite E, app_assoc; reflexivity|]. split; [|exact A]. cbn [firstn]. exact (Q_take _ _ _ _ _ _ _ _ _ _ R G K).
  - destruct i as [|[|i]]; try discriminate N. injection N as <-. exists [], x. split; [reflexivity|]. split; [apply Q_here|]. exists r, c. exact R.
  - destruct i as [|i].
    + injection N as <-. exists [], x. split; [reflexivity|]. split; [apply Q_here|exact F].
    + destruct (IH i N) as (u & y & E & K & A). destruct (passed_by_cut _ _ _ P) as (u0 & -> & _). exists (u0 ++ u), y.
      split; [rewrite E, app_assoc; reflexivity|]. split; [|exact A]. cbn [firstn]. exact (Q_pass _ _ _ _ _ _ _ _ _ _ F P K).
  - destruct i as [|[|i]]; try discriminate N. injection N as <-. exists [], x. split; [reflexivity|]. split; [apply Q_here|exact F].
  - destruct i as [|[|i]]; try discriminate N. injection N as <-. exists [], x. split; [reflexivity|]. split; [apply Q_here|exact F].
  - destruct i as [|[|i]]; try discriminate N. injection N as <-. exists [], x. split; [reflexivity|]. split; [apply Q_here|exact I].
  - destruct i; discriminate N.
Qed.

(** A request taken in the sequence is what any server says of the octets
    left there, whatever the connection's state. *)
Corollary sequence_says px lim lv x l m z i q e : Sequence px lim lv x l m z -> nth_error l i = Some (Took q) ->
  exists u y r c, x = u ++ y /\ Sequence px lim lv x (firstn i l) Reading y /\ ServerSays lim lv e y (SRead q r c).
Proof.
  intros H N. destruct (sequence_split _ _ _ _ _ _ _ _ _ H N) as (u & y & E & K & (r & c & R)). exists u, y, r, c. split; [exact E|]. split; [exact K|]. apply SS_read. exact R.
Qed.

Lemma read_head px lim lv x a l m z : Sequence px lim lv x (a :: l) m z -> ReadAt lim lv x a.
Proof. intros H. apply sequence_uncons in H. destruct a as [q|st a|a]; [destruct H as (r & c & R & _); exists r, c; exact R|exact (proj1 H)|exact I]. Qed.

(** And on the octets of a client, the first [i] entries end exactly where
    the client's first [i] requests end. *)
Theorem sequence_texts px lim lv x l m z qs v b i a : Sequence px lim lv x l m z -> Texts qs v -> v = x ++ b -> nth_error l i = Some a ->
  exists u y, x = u ++ y /\ Texts (firstn i qs) u /\ Sequence px lim lv x (firstn i l) Reading y /\ ReadAt lim lv y a.
Proof.
  intros H T. revert x l m z b i H. induction T as [|q u0 c qs v U T IH]; intros x l m z b i H E N.
  - symmetry in E. apply app_eq_nil in E as [-> _]. destruct l as [|a0 l]; [destruct i; discriminate N|]. destruct i as [|i].
    { injection N as ->. exists [], []. split; [reflexivity|]. split; [constructor|]. split; [apply Q_here|exact (read_head _ _ _ _ _ _ _ _ H)]. }
    exfalso. apply sequence_uncons in H. destruct a0 as [q|st a0|a0]; [| |destruct H as (-> & _); destruct i; discriminate N].
    + destruct H as (r & c & R & _). apply req_octets in R as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction.
    + destruct H as (_ & [->|(r & P & _)]); [destruct i as [|[|i]]; discriminate N|]. destruct (passed_by_cut _ _ _ P) as (u & Eu & Nu & _). symmetry in Eu. apply app_eq_nil in Eu as [-> _]. contradiction.
  - pose proof (proj2 U v) as R0. cbv beta in R0. rewrite E in R0.
    destruct l as [|a0 l]; [destruct i; discriminate N|]. pose proof H as H0. apply sequence_uncons in H. destruct i as [|i].
    + injection N as ->. exists [], x. split; [reflexivity|]. split; [constructor|]. split; [apply Q_here|exact (read_head _ _ _ _ _ _ _ _ H0)].
    + cbn [nth_error firstn] in N |- *.
      assert (K : exists r ux, x = ux ++ r /\ v = r ++ b /\ (l <> [] -> Sequence px lim lv r l m z) /\ forall l' y, Sequence px lim lv r l' Reading y -> Sequence px lim lv x (a0 :: l') Reading y).
      { destruct a0 as [q0|st a0|a0]; [| |exfalso; destruct H as (-> & _); destruct i; discriminate N].
        - destruct H as (r & c' & R & G & K). exists r. destruct (proj1 (req_octets _ _ _ _ _) R) as (ux & Ex & _). exists ux. split; [exact Ex|].
          split; [exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R0 (req_more _ _ _ _ _ b R)))|]. split; [intros Nl; destruct K as [K|K]; [contradiction|exact K]|].
          intros l' y K'. destruct l as [|? ?]; [destruct i; discriminate N|]. exact (Q_take _ _ _ _ _ _ _ _ _ _ R (G ltac:(discriminate)) K').
        - destruct H as (F & K). destruct K as [->|(r & P & K)]; [destruct i; discriminate N|]. exists r. destruct (passed_by_cut _ _ _ P) as (ux & Ex & _). exists ux. split; [exact Ex|].
          split; [symmetry; exact (passed_end strict _ _ _ _ _ eq_refl R0 (passed_more _ _ b (passed_by_passed _ _ _ P)))|]. split; [intros _; exact K|].
          intros l' y K'. exact (Q_pass _ _ _ _ _ _ _ _ _ _ F P K'). }
      destruct K as (r & ux & Ex & Ev & K & Mk). assert (Nl : l <> []) by (intros ->; destruct i; discriminate N).
      destruct (IH r l m z b i (K Nl) Ev N) as (u & y & Er & Tu & Ky & A). exists (ux ++ u), y. split; [rewrite Ex, Er, app_assoc; reflexivity|].
      assert (Eu : u0 = ux) by (rewrite Ex, Ev in E; rewrite !app_assoc in E; exact (app_inv_tail _ _ _ (app_inv_tail _ _ _ E))).
      subst ux. split; [exact (X_cons _ _ _ _ _ U Tu)|]. split; [exact (Mk _ _ Ky)|exact A].
Qed.

(** ** A proxy and an HTTP/1.0 client (§9.3, HF-F66)

    Taken or refused, an HTTP/1.0 request is the last a proxy reads on
    the connection: it does not read past a refused one, and it does not
    go on after one it took. *)
Lemma req_head_minor x q r c mt t minor fs x1 : Req lenient_req x q r c -> Head lenient_req x (mt, t, (1, minor)) fs x1 -> snd (req_version q) = minor.
Proof.
  intros R H. inversion R as [? m' t' maj minor' fs' x1' b tr ? f ? H' _ _ _ _ _ _]; subst.
  destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & _). injection E as _ _ _ <-. reflexivity.
Qed.
Theorem proxy_10_reads lim lv mo z a m r mt t fs x1 : Head lenient_req z (mt, t, (1, 0)) fs x1 -> Reads1 true lim lv mo z a m r -> m <> Reading.
Proof.
  intros H R E. subst m. inversion R as [|q r' c m' z' Rq D|st a' m' z' r' F D|z' r' P| | |q r' c m' z' Rq D|]; subst.
  - destruct D as [D|[_ [_ G]]]; [discriminate D|]. unfold ReqPersists in G. rewrite (req_head_minor _ _ _ _ _ _ _ _ _ Rq H) in G.
    discriminate (proxy_10_closes _ _ G).
  - destruct D as [[_ [N|N]]|[P _]]; [discriminate N..|exact (proxy_10_not_passed _ _ _ _ _ _ H P)].
  - exact (proxy_10_not_passed _ _ _ _ _ _ H P).
  - destruct D as [D|[_ [_ G]]]; [discriminate D|]. unfold ReqPersists in G. rewrite (req_head_minor _ _ _ _ _ _ _ _ _ Rq H) in G.
    discriminate (proxy_10_closes _ _ G).
Qed.
Theorem proxy_10_first lim lv x a l m z mt t fs x1 : Head lenient_req x (mt, t, (1, 0)) fs x1 -> Sequence true lim lv x (a :: l) m z -> l = [].
Proof.
  intros H S. apply sequence_uncons in S. destruct a as [q|st a|a]; [| |exact (proj1 S)].
  - destruct S as (r & c & R & G & _). destruct l as [|? ?]; [reflexivity|]. destruct (G ltac:(discriminate)) as [_ P]. unfold ReqPersists in P.
    rewrite (req_head_minor _ _ _ _ _ _ _ _ _ R H) in P. discriminate (proxy_10_closes _ _ P).
  - destruct S as (_ & [->|(r & P & _)]); [reflexivity|]. destruct (proxy_10_not_passed _ _ _ _ _ _ H P).
Qed.

(** A request taken and kept is also read past, as a refusal would be. *)
Lemma req_passed x q r : Req lenient_req x q r false -> Passed x r.
Proof.
  intros R. inversion R as [? m t maj minor fs x1 b tr ? f ? H M _ _ _ B K]; subst. destruct (K eq_refl) as [-> P].
  exists m, t, minor, fs, x1, b, tr. auto.
Qed.
Lemma req_head x q r c : Req lenient_req x q r c -> exists fs x1, Head lenient_req x (req_method q, req_target q, (1, snd (req_version q))) fs x1.
Proof. intros R. inversion R as [? m t maj minor fs x1 b tr ? f ? H M _ _ _ B K]; subst. exists fs, x1. exact H. Qed.

(** ** Where two readings are after the same number of entries (HF-F70)

    Two servers, each reading in any permitted way, that have both read
    past their first [n] entries, stand at the same octet: the boundary is
    common, whether each entry was taken or refused. *)
Lemma reading_uncons px lim lv x a l y : Sequence px lim lv x (a :: l) Reading y ->
  exists r, (match a with Took q => exists c, Req lenient_req x q r c | Refused _ _ => PassedBy px x r | Idled _ => False end) /\ Sequence px lim lv r l Reading y.
Proof.
  intros H. remember (a :: l) as l0 eqn:E. remember Reading as m eqn:Em.
  destruct H as [|x0|x0 q r c l1 m z R _ K|x0 q r c R|x0 st a0 r l1 m z _ P K|x0 st a0 _|x0 st a0 _|x0 a0|x0 qh Hh]; try discriminate E; try discriminate Em; injection E as <- <-; subst.
  - exists r. split; [exists c; exact R|exact K].
  - exists r. split; [exact P|exact K].
Qed.
Theorem sequence_boundary px1 px2 lim1 lim2 lv1 lv2 x l1 l2 y1 y2 :
  Sequence px1 lim1 lv1 x l1 Reading y1 -> Sequence px2 lim2 lv2 x l2 Reading y2 -> length l1 = length l2 -> y1 = y2.
Proof.
  revert x l2. induction l1 as [|a l1 IH]; intros x l2 H1 H2 L.
  - destruct l2; [|discriminate L]. inversion H1; inversion H2; subst; reflexivity.
  - destruct l2 as [|b l2]; [discriminate L|]. injection L as L. apply reading_uncons in H1 as (r1 & A1 & K1). apply reading_uncons in H2 as (r2 & A2 & K2).
    assert (E : r1 = r2).
    { destruct a as [q|st a|a]; [| |destruct A1]; destruct b as [q'|st' b|b]; try (destruct A2; fail).
      - destruct A1 as (c & R), A2 as (c' & R'). exact (proj1 (req_one_cut _ _ _ _ _ _ _ _ _ R R')).
      - destruct A1 as (c & R). symmetry. exact (passed_end lenient_req _ _ _ _ _ eq_refl R (passed_by_passed _ _ _ A2)).
      - destruct A2 as (c & R). exact (passed_end lenient_req _ _ _ _ _ eq_refl R (passed_by_passed _ _ _ A1)).
      - exact (passed_one _ _ _ (passed_by_passed _ _ _ A1) (passed_by_passed _ _ _ A2)). }
    subst r2. exact (IH _ _ K1 K2 L).
Qed.
(** With [sequence_split]: past the [n]-th entry of each, both read on
    from the same octet. *)
Corollary sequence_agree_at px1 px2 lim1 lim2 lv1 lv2 x l1 l2 m1 m2 z1 z2 n a1 a2 :
  Sequence px1 lim1 lv1 x l1 m1 z1 -> Sequence px2 lim2 lv2 x l2 m2 z2 -> nth_error l1 n = Some a1 -> nth_error l2 n = Some a2 ->
  exists u y, x = u ++ y /\ Sequence px1 lim1 lv1 x (firstn n l1) Reading y /\ Sequence px2 lim2 lv2 x (firstn n l2) Reading y /\
    ReadAt lim1 lv1 y a1 /\ ReadAt lim2 lv2 y a2.
Proof.
  intros H1 H2 N1 N2. destruct (sequence_split _ _ _ _ _ _ _ _ _ H1 N1) as (u & y & E & K1 & A1). destruct (sequence_split _ _ _ _ _ _ _ _ _ H2 N2) as (u' & y' & _ & K2 & A2).
  assert (Ly : y' = y).
  { refine (sequence_boundary _ _ _ _ _ _ _ _ _ _ _ K2 K1 _). rewrite !length_firstn. assert (L1 : n < length l1) by (apply nth_error_Some; congruence). assert (L2 : n < length l2) by (apply nth_error_Some; congruence). lia. }
  subst y'. exists u, y. auto.
Qed.

(** ** The connection's entry and the requests' entries (HS-O44c)

    An [Idled] entry is the last one, and the server has halted there.  So
    a log is entries about requests, one after another, with at most one
    entry of the connection after them: the two are counted apart. *)
(** HF-F89: a refusal permitted on a part of the octets stays permitted
    as more of them come. *)
Lemma refused_at_more lim lv x y st : RefusedAt lim lv x st -> RefusedAt lim lv (x ++ y) st.
Proof. intros (u & z & e & -> & B & S). exists u, (z ++ y), e. rewrite app_assoc. auto. Qed.

Theorem sequence_idled_last px lim lv x l m z i a : Sequence px lim lv x l m z -> nth_error l i = Some (Idled a) -> S i = length l /\ m = Halted.
Proof.
  intros H. revert i. induction H as [x|x|x q r c l m z R G H IH|x q r c R|x st a0 r l m z F P H IH|x st a0 F|x st a0 F|x a0|xh qh Hh]; intros i N.
  1,2: destruct i; discriminate N.
  1,3: destruct i as [|i]; [discriminate N|]; destruct (IH i N) as [L M]; cbn [length]; split; [lia|exact M].
  1,2,3: destruct i as [|[|i]]; discriminate N.
  - destruct i as [|[|i]]; try discriminate N. split; reflexivity.
  - destruct i; discriminate N.
Qed.

Theorem sequence_asked px lim lv x l m z : Sequence px lim lv x l m z ->
  exists l' o, l = l' ++ o /\ Forall (fun a => asked a = true) l' /\ (o = [] \/ exists a, o = [Idled a] /\ m = Halted).
Proof.
  induction 1 as [x|x|x q r c l m z R G H IH|x q r c R|x st a0 r l m z F P H IH|x st a0 F|x st a0 F|x a0|xh qh Hh].
  1,2: exists [], []; auto.
  1,3: destruct IH as (l' & o & -> & A & O); eexists (_ :: l'), o; split; [reflexivity|]; split; [constructor; [reflexivity|exact A]|exact O].
  1,2,3: eexists [_], []; split; [reflexivity|]; split; [constructor; [reflexivity|constructor]|auto].
  - exists [], [Idled a0]. split; [reflexivity|]. split; [constructor|]. right. eauto.
  - exists [], []. auto.
Qed.
