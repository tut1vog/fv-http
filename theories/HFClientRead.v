(** * HF-III-A, the client reads (HF93, HF94, HF96, HF98; RFC 9112 §5, §6.3, §8, §9.8)

    The input of a client for one request of method [m]: the octets that
    have arrived and how the connection stands ([HFServerRead.ending]).

    - [CRead r x' c]: the next response, what is left, and what the
      connection carries after it;
    - [CRefuse]: what is there is no response;
    - [CIncomplete]: the beginning of a response that does not end well;
    - [CWait]: more is needed; [CNone]: the connection ended with nothing.

    [Response.RAllowed] decides, and is not changed, but the client does
    not wait on chunked content that is over ([HFWaits]).  It knows one way for
    a connection to end; here a connection can also be lost, and then a
    response that is delimited by the end of the connection is incomplete
    (§8, §9.8: [lost_incomplete]).

    [ClientThen] says what becomes of the connection, [ClientTells] what
    the user, or the client of a proxy, may be given. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole HFContext HFOctets HFWaits HFServerRead.
Import ListNotations.

Definition finished (e : ending) : bool := match e with EFin => true | _ => false end.

(** The header section was received and announces the chunked coding,
    alone: what goes wrong after it is the decoding (§8). *)
Definition ChunkedHead (ro : rrole) (m x : bytes) : Prop :=
  exists minor st rs fs x1 v, RHead (rfloor ro) x (1, minor) st rs fs x1 /\ tunnel m st = false /\ no_body m st = false /\ minor <> 0 /\
    field_values s_content_length fs = [] /\ list_elems (field_values s_transfer_encoding fs) = [v] /\ lower v = s_chunked.

(** What a recipient in role [ro] has to accept, on this input as it is. *)
Definition Complete (ro : rrole) (e : ending) (m x : bytes) : Prop := exists r x' c, Resp (rfloor ro) (finished e) m x r x' c.

Inductive cverdict := CRead (r : response) (rest : bytes) (c : conn) | CRefuse | CIncomplete | CWait | CNone.

Inductive ClientSays (ro : rrole) (e : ending) (m x : bytes) : cverdict -> Prop :=
| CS_read r x' c : Resp rlenient (finished e) m x r x' c -> ClientSays ro e m x (CRead r x' c)
| CS_refuse : RAllowed ro false m x RReject -> ~ ChunkedHead ro m x -> ClientSays ro e m x CRefuse
| CS_broken : RAllowed ro false m x RReject -> ChunkedHead ro m x -> ClientSays ro e m x CIncomplete
| CS_short : e <> EOpen -> x <> [] -> ~ Complete ro e m x -> ClientSays ro e m x CIncomplete
| CS_wait : e = EOpen -> RAllowed ro false m x RNeedMore -> ~ RspOver m x -> ClientSays ro e m x CWait
| CS_none : e <> EOpen -> x = [] -> ClientSays ro e m x CNone.

(** ** What becomes of the connection *)

(** The end of a response that is refused, when its framing is sound. *)
Definition RPassed (m x x' : bytes) : Prop :=
  exists minor st rs fs x1 b tr, RHead rlenient x (1, minor) st rs fs x1 /\ RBody (rp_base rlenient) false m st minor fs x1 b tr x' CKeep /\
    persistent minor fs = true.

(** [CNext x']: the next response is read from [x']; [CStop]: nothing more
    is read; [CSwitched x']: HTTP/1.1 is over and [x'] belongs to the
    tunnel or to the new protocol; [CAdrift]: open, but no octet is known
    to begin a response. *)
Inductive cnext := CNext (rest : bytes) | CStop | CSwitched (rest : bytes) | CAdrift.

Inductive ClientThen (m x : bytes) : cverdict -> cnext -> Prop :=
| CT_next r x' : ClientThen m x (CRead r x' CKeep) (CNext x')
| CT_last r x' : ClientThen m x (CRead r x' CClose) CStop
| CT_switched r x' : ClientThen m x (CRead r x' CTunnel) (CSwitched x')
| CT_close v : v = CRefuse \/ v = CIncomplete \/ v = CNone -> ClientThen m x v CStop
| CT_passed x' : RPassed m x x' -> ClientThen m x CRefuse (CNext x')
    (* no rule of RFC 9112 asks a client to close here; §2.2 is about servers *)
| CT_adrift : ~ (exists ver st rs fs x1, RHead rlenient x ver st rs fs x1) -> ClientThen m x CRefuse CAdrift
| CT_wait : ClientThen m x CWait (CNext x).

(** ** What is passed on *)
Inductive report :=
| Whole (r : response)       (* a response *)
| Part                       (* what there is, marked as incomplete *)
| BadGateway                 (* a proxy: 502 in its place *)
| Discarded                  (* a user agent: nothing *)
| Later.

Inductive ClientTells (ro : rrole) : cverdict -> report -> Prop :=
| TL_whole r x' c : ClientTells ro (CRead r x' c) (Whole r)
| TL_ua : ro = RoleUA -> ClientTells ro CRefuse Discarded          (* §6.3 *)
| TL_proxy : ro = RoleProxy -> ClientTells ro CRefuse BadGateway   (* §5.2, §6.3 *)
| TL_part : ClientTells ro CIncomplete Part                        (* §8 *)
| TL_none_ua : ro = RoleUA -> ClientTells ro CNone Discarded
| TL_none_proxy : ro = RoleProxy -> ClientTells ro CNone BadGateway
| TL_wait : ClientTells ro CWait Later.

(** ** Deliverables 1, 3 and 4 for responses *)
Theorem client_reads ro e m x r x' c : ClientSays ro e m x (CRead r x' c) ->
  (exists u, x = u ++ x' /\ RspOctets rlenient m u r c) \/ (e = EFin /\ ByClose rlenient m x r /\ x' = [] /\ c = CClose).
Proof.
  intros H. inversion H; subst. destruct (finished e) eqn:F.
  - match goal with X : Resp _ _ _ _ _ _ _ |- _ => apply rsp_octets_or_close in X as [X|X]; [left; exact X|right] end. destruct e; try discriminate F. auto.
  - left. apply rsp_octets. assumption.
Qed.

(** A response that says where it ends stays, whatever comes next; one
    that ends with the connection is not there while it is open. *)
Theorem client_keeps ro e e' m x r x' c y : ClientSays ro e m x (CRead r x' c) -> e <> EFin -> ClientSays ro e' m (x ++ y) (CRead r (x' ++ y) c).
Proof. intros H N. inversion H; subst. apply CS_read. apply rsp_more. destruct e; [assumption|congruence|assumption]. Qed.

Theorem client_agree ro1 ro2 e m x r1 r2 x1 x2 c1 c2 : ClientSays ro1 e m x (CRead r1 x1 c1) -> ClientSays ro2 e m x (CRead r2 x2 c2) ->
  x1 = x2 /\ rsp_sim r1 r2.
Proof. intros H1 H2. inversion H1; inversion H2; subst. eapply rsp_one_cut; eassumption. Qed.

(** ** Incomplete responses *)

(** §8, §9.8: where the content ends with the connection, it ends well or
    not at all: no response is read from a lost connection that would not
    have been there before it was lost. *)
Theorem lost_incomplete ro m x r x' c : ClientSays ro ELost m x (CRead r x' c) <-> ClientSays ro EOpen m x (CRead r x' c).
Proof. split; intros H; inversion H; subst; apply CS_read; assumption. Qed.

Lemma byclose_only m x r r' x' c : ByClose rlenient m x r -> ~ Resp rlenient false m x r' x' c.
Proof.
  intros (minor & st & rs & fs & h & Hh & _ & _ & _ & T & N & D) R. inversion R as [? maj minor' st' rs' fs' x1 b tr ? c0 ? Hh' V B K]; subst.
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hh (S (length x))) as (f1 & E1 & V1); [lia|].
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hh' (S (length x))) as (f2 & E2 & V2); [lia|]. rewrite E1 in E2. injection E2 as <- <- <- <- <-.
  pose proof (fs_sim_trans _ _ _ V1 (fs_sim_sym _ _ V2)) as V. inversion B; subst; try congruence.
  match goal with X : Body _ _ _ _ _ _ _ _, Y : _ \/ _ |- _ => apply Body_framing in X; destruct D as [(D1 & _ & _ & D2 & _)|[D1 D2]] end.
  - eapply (faulty_not_framed fs fs' _ _ _ V); [left; split; eassumption|eassumption].
  - rewrite (none_sim _ _ _ V) in D1. rewrite (none_sim _ _ _ V) in D2. tauto.
Qed.
Theorem byclose_lost ro m x r v : ByClose rlenient m x r -> ClientSays ro ELost m x v -> v = CIncomplete \/ v = CRefuse.
Proof.
  intros B H. inversion H as [r' x' c R| | | |E' _ _|_ X]; subst; auto; [destruct (byclose_only _ _ _ _ _ _ B R)|discriminate|].
  destruct B as (minor & st & rs & fs & h & _ & E & Nh & _). symmetry in E. apply app_eq_nil in E as [E _]. contradiction.
Qed.

(** ** Deliverable 2 *)
Theorem client_no_wait ro e m x : ClientSays ro e m x CWait -> e = EOpen /\ ~ Complete ro EOpen m x /\ (RHeadEnded x -> RHeadValid m x) /\ ~ RHeadDead x /\ ~ RBodyDead m x /\ ~ RspOver m x.
Proof. intros H. inversion H as [| | | |E (_ & W) O|]; subst. tauto. Qed.

Lemma resp_nonempty rp eof m r x' c : ~ Resp rp eof m [] r x' c.
Proof. intros R. pose proof (Resp_length _ _ _ _ _ _ _ R) as L. cbn in L. lia. Qed.

(** What every client of the role has to take is taken: it is neither
    refused nor called incomplete nor waited on. *)
Theorem complete_read ro e m x v : Complete ro e m x -> ClientSays ro e m x v -> exists r x' c, v = CRead r x' c.
Proof.
  intros C H. destruct C as (r0 & x0 & c0 & R). inversion H as [r x' c R'|N _|N _|_ _ N|E N _|_ E]; subst; eauto; exfalso.
  - apply N. exists [], (finished e), r0, x0, c0. rewrite app_nil_r. split; [exact R|discriminate].
  - apply N. exists [], (finished e), r0, x0, c0. rewrite app_nil_r. split; [exact R|discriminate].
  - apply N. exists r0, x0, c0. exact R.
  - destruct N as (_ & N & _). apply N. eauto.
  - exact (resp_nonempty _ _ _ _ _ _ R).
Qed.

(** ** Deliverable 6: errors *)

(** §6.3 item 5: an invalid length: "the user agent MUST close the
    connection to the server and discard the received response"; a proxy
    closes, and answers 502. *)
Theorem client_faulty ro m x minor st rs fs x1 n : RHead rstrict x (1, minor) st rs fs x1 -> tunnel m st = false -> no_body m st = false -> InvalidCL fs ->
  (forall r x' c e, ~ ClientSays ro e m x (CRead r x' c)) /\ (ClientThen m x CRefuse n -> n = CStop).
Proof.
  intros H T N I. pose proof (RHead_mono rstrict rlenient (rprofile_le_lenient _) _ _ _ _ _ _ H) as HL.
  assert (K : forall eof b tr x' c minor' st' rs' fs' x1', RHead rlenient x (1, minor') st' rs' fs' x1' -> ~ RBody (rp_base rlenient) eof m st' minor' fs' x1' b tr x' c).
  { intros eof b tr x' c minor' st' rs' fs' x1' Hh' B.
    destruct (rhead_exec_complete rlenient _ _ _ _ _ _ HL (S (length x))) as (f1 & E1 & V1); [lia|].
    destruct (rhead_exec_complete rlenient _ _ _ _ _ _ Hh' (S (length x))) as (f2 & E2 & V2); [lia|]. rewrite E1 in E2. injection E2 as <- <- <- <- <-.
    pose proof (fs_sim_trans _ _ _ V1 (fs_sim_sym _ _ V2)) as V. pose proof I as (I1 & I2 & _). inversion B; subst; try congruence.
    - match goal with X : TeClose _ _ _ |- _ => apply (proj1 X) end. apply (none_sim _ _ _ V). exact I1.
    - apply I2. apply (none_sim _ _ _ V). assumption.
    - match goal with X : Body _ _ _ _ _ _ _ _ |- _ => apply Body_framing in X end. eapply (faulty_not_framed fs fs' _ _ _ V); [right; exact I|eassumption]. }
  split.
  - intros r x' c e X. inversion X as [? ? ? R| | | | |]; subst. inversion R as [? maj minor' st' rs' fs' x1' b tr ? c0 ? Hh' M B _]; subst. exact (K _ _ _ _ _ _ _ _ _ _ Hh' B).
  - intros X. inversion X as [| | |v D|x' (minor' & st' & rs' & fs' & x1' & b & tr & Hh' & B & _)|A|]; subst; [reflexivity|destruct (K _ _ _ _ _ _ _ _ _ _ Hh' B)|].
    exfalso. apply A. eauto 10.
Qed.

(** An incomplete response, and one that ended with the connection, are
    the last thing read from it (§6.3, §9.3). *)
Theorem incomplete_stops m x n : ClientThen m x CIncomplete n -> n = CStop.
Proof. intros H. inversion H; reflexivity. Qed.
Theorem byclose_stops ro m x r r' x' c n : ClientSays ro EFin m x (CRead r' x' c) -> ByClose rlenient m x r -> ClientThen m x (CRead r' x' c) n -> n = CStop.
Proof.
  intros H B T. inversion H as [? ? ? R| | | | |]; subst. apply rsp_octets_or_close in R as [R|(_ & _ & ->)].
  - apply rsp_octets in R. destruct (byclose_only _ _ _ _ _ _ B R).
  - inversion T; reflexivity.
Qed.

(** What is read next is the end of what has arrived; nothing is read as
    HTTP/1.1 after a switch. *)
Theorem client_next_suffix ro e m x v x' : ClientSays ro e m x v -> ClientThen m x v (CNext x') \/ ClientThen m x v (CSwitched x') -> exists u, x = u ++ x'.
Proof.
  intros H [T|T]; inversion T as [r r'| |r r'| |r' (minor & st & rs & fs & x1 & b & tr & Hh & B & _)| |]; subst.
  - destruct (client_reads _ _ _ _ _ _ _ H) as [(u & E & _)|(_ & _ & _ & X)]; [eauto|discriminate X].
  - destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & -> & _). inversion B; subst; [eauto|].
    match goal with X : Body _ _ _ _ _ _ _ _ |- _ => destruct (body_cut _ _ _ _ _ _ _ _ X) as (v & -> & _) end. exists (u ++ v). apply app_assoc.
  - exists []. reflexivity.
  - destruct (client_reads _ _ _ _ _ _ _ H) as [(u & E & _)|(_ & _ & _ & X)]; [eauto|discriminate X].
Qed.

(** ** Existence *)
Lemma chunked_head_dec ro m x : {ChunkedHead ro m x} + {~ ChunkedHead ro m x}.
Proof.
  assert (NO : (forall minor st rs fs x1, rhead_exec (rfloor ro) (S (length x)) x <> Ok (1, minor, st, rs, fs) x1) -> ~ ChunkedHead ro m x).
  { intros N (minor & st & rs & fs & x1 & v & H & _). destruct (rhead_exec_complete _ _ _ _ _ _ _ H (S (length x))) as (fs' & E & _); [lia|]. exact (N _ _ _ _ _ E). }
  destruct (rhead_exec (rfloor ro) (S (length x)) x) as [[[[[maj minor] st] rs] fs] x1| | |] eqn:E; try (right; apply NO; discriminate).
  destruct (Nat.eq_dec maj 1) as [->|N]; [|right; apply NO; intros; congruence].
  destruct (tunnel m st || no_body m st || (minor =? 0) || negb (is_nil_list (field_values s_content_length fs)) ||
            negb match list_elems (field_values s_transfer_encoding fs) with [v] => bytes_eqb (lower v) s_chunked | _ => false end) eqn:T.
  - right. intros (minor' & st' & rs' & fs' & x1' & v & H & T1 & T2 & T3 & T4 & T5 & T6).
    destruct (rhead_exec_complete _ _ _ _ _ _ _ H (S (length x))) as (f & E' & V); [lia|]. rewrite E in E'. injection E' as <- <- <- <- <-.
    apply Nat.eqb_neq in T3. rewrite T1, T2, T3 in T. rewrite (none_sim _ _ _ V) in T4. rewrite T4 in T. cbn [orb is_nil_list negb] in T.
    pose proof (field_values_sim s_transfer_encoding _ _ V) as W. pose proof (list_elems_sq (field_values s_transfer_encoding fs)) as X.
    rewrite <- W, list_elems_sq, T5 in X. cbn [map] in X. destruct (list_elems (field_values s_transfer_encoding fs)) as [|w [|? ?]]; try discriminate X.
    injection X as X. assert (Y : lower w = s_chunked).
    { apply (sq_eq_nosp s_chunked (lower v)); [intros I; repeat (destruct I as [I|I]; [discriminate I|]); destruct I| |exact T6]. rewrite !sq_lower. congruence. }
    rewrite Y in T. discriminate T.
  - left. rewrite !orb_false_iff in T. destruct T as [[[[T1 T2] T3] T4] T5]. apply Nat.eqb_neq in T3. apply negb_false_iff in T4, T5.
    destruct (list_elems (field_values s_transfer_encoding fs)) as [|v [|? ?]] eqn:L; try discriminate T5. apply bytes_eqb_eq in T5.
    exists minor, st, rs, fs, x1, v. split; [exact (rhead_exec_sound _ _ _ _ _ _ _ _ E)|]. do 3 (split; [assumption|]). split; [|auto].
    destruct (field_values s_content_length fs); [reflexivity|discriminate T4].
Qed.

(** The reference algorithm. *)
Definition client_says (ro : rrole) (e : ending) (m x : bytes) : cverdict :=
  match spec_resp rlenient (finished e) m x with
  | RAccept r x' c => CRead r x' c
  | _ => match e with
         | EOpen => match spec_resp rlenient false m x with
                    | RReject => if chunked_head_dec ro m x then CIncomplete else CRefuse
                    | _ => CWait
                    end
         | _ => match x with [] => CNone | _ => CIncomplete end
         end
  end.

Theorem client_says_ok ro e m x : ClientSays ro e m x (client_says ro e m x).
Proof.
  unfold client_says. pose proof (rlenient_sound ro (finished e) m x) as A.
  destruct (spec_resp rlenient (finished e) m x) as [r x' c| |] eqn:E; [apply CS_read; exact A| |].
  - destruct e; cbn [finished] in *.
    + rewrite E. destruct (chunked_head_dec ro m x) as [C|C]; [exact (CS_broken _ _ _ _ A C)|exact (CS_refuse _ _ _ _ A C)].
    + destruct x as [|b x]; [apply CS_none; [discriminate|reflexivity]|]. apply CS_short; [discriminate|discriminate|].
      intros (r & x' & c & R). apply A. exists [], true, r, x', c. rewrite app_nil_r. auto.
    + destruct x as [|b x]; [apply CS_none; [discriminate|reflexivity]|]. apply CS_short; [discriminate|discriminate|].
      intros (r & x' & c & R). apply A. exists [], false, r, x', c. rewrite app_nil_r. split; [exact R|discriminate].
  - destruct A as (F & N & L). destruct e; cbn [finished] in *; [rewrite E; apply CS_wait; [reflexivity|split; [reflexivity|split; assumption]|exact (rsp_wait_not_over _ _ E)]|discriminate F|].
    destruct x as [|b x]; [apply CS_none; [discriminate|reflexivity]|]. apply CS_short; [discriminate|discriminate|exact N].
Qed.

Theorem client_exists ro e m x : exists v n t, ClientSays ro e m x v /\ ClientThen m x v n /\ ClientTells ro v t.
Proof.
  pose proof (client_says_ok ro e m x) as H. destruct (client_says ro e m x) as [r x' [| |]| | | |].
  1-3: do 3 eexists; split; [exact H|split; constructor].
  - exists CRefuse, CStop, (match ro with RoleUA => Discarded | RoleProxy => BadGateway end). split; [exact H|]. split; [apply CT_close; auto|]. destruct ro; constructor; reflexivity.
  - exists CIncomplete, CStop, Part. split; [exact H|]. split; [apply CT_close; auto|constructor].
  - exists CWait, (CNext x), Later. split; [exact H|]. split; constructor.
  - exists CNone, CStop, (match ro with RoleUA => Discarded | RoleProxy => BadGateway end). split; [exact H|]. split; [apply CT_close; auto|]. destruct ro; constructor; reflexivity.
Qed.

(** Where [RAllowed] speaks, the two agree. *)
Theorem client_allowed ro e m x v : ClientSays ro e m x v -> e <> ELost ->
  RAllowed ro (finished e) m x (match v with CRead r x' c => RAccept r x' c | CWait => RNeedMore | _ => RReject end).
Proof.
  intros H N. assert (Q : RAllowed ro false m x RReject -> RAllowed ro (finished e) m x RReject).
  { intros A (y & e' & r & x' & c & R & _). apply A. exists y, e', r, x', c. split; [exact R|discriminate]. }
  assert (X : e <> EOpen -> ~ Complete ro e m x -> RAllowed ro (finished e) m x RReject).
  { intros O C (y & e' & r & x' & c & R & K). destruct e; try contradiction. destruct (K eq_refl) as [-> ->]. rewrite app_nil_r in R. apply C. exists r, x', c. exact R. }
  inversion H as [? ? ? R|A|A|O _ C|E A _|O E]; subst; auto. apply X; [exact O|]. intros (r & x' & c & R).
  exact (resp_nonempty _ _ _ _ _ _ R).
Qed.
