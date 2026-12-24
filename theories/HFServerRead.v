(** * HF-III-A, the server reads (HF92, HF93, HF94, HF96, HF97; RFC 9112 §2.2, §3, §6, §8, §9.3)

    The input of a server is the octets that have arrived and how the
    connection stands ([ending]).  [ServerSays] relates it to what the
    server may make of it, and [ServerThen] that to what it may do with
    the connection:

    - [SRead q x' close]: the next request, and what is left;
    - [SRefuse a]: no request is taken; [a] is the status it answers with,
      if it answers;
    - [SWait]: more input is needed;
    - [SEnd]: the client has ended, between requests;
    - [Next x'], [Drain], [Stop], [Adrift]: the next message is read from
      [x']; the rest of the refused message has to come in first; nothing
      more is read; the connection stays open but no octet is known to be
      the beginning of a message ([Switched x'], that [x'] is no longer
      HTTP/1.1, is only for after an answer: [HFDuplex]).

    [Spec.Allowed] is what decides on one input; it is not changed.  It is
    looser than RFC 9112 in five places, which [Refusal] and [MayWait] state: a
    request that must be answered with 400 is not answered with 301, 411,
    417 or 501; one with a space before a colon is such a request (§5.1);
    408 is for a server that could still wait; 413, 414 and 431 are for a
    limit of its own that was met ([limits]); and it does not wait on
    chunked content that is over ([HFWaits]).

    [server_exists]: on every input, whatever has arrived, [Exec.spec] of
    every profile is an allowed server. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Early Dead Main Prefix Response HFContext HFOctets HFWaits.
Import ListNotations.

(** ** How the connection stands *)

(** [EFin]: the peer has closed it in the way the transport provides
    (with TLS, a closure alert: §9.8).  [ELost]: an error, an incomplete
    close, or the recipient has given up waiting (§6.3, §9.5). *)
Inductive ending := EOpen | EFin | ELost.

(** ** Requests that are answered with 400 *)

(** §5.1: whitespace between a field name and the colon. *)
Definition SpaceColon (x : bytes) : Prop :=
  (exists m t minor fs x1, Head lenient x (m, t, (1, minor)) fs x1) /\ ~ (exists rl fs x1, Head lenient_req x rl fs x1).
Definition Only400 (x : bytes) : Prop := Must400 x \/ SpaceColon x.

(** *** The server's own limits (RFC 9112 §3, RFC 9110 §5.4, §15.5.14)

    How much a server takes is its configuration.  [lim st u]: with the
    octets [u] in, it has met the limit it answers with [st].  Which
    limits it has, if any, is left to it. *)
Definition limits := nat -> bytes -> Prop.
Definition no_limits : limits := fun _ _ => False.
Definition limit (st : nat) : Prop := st = 413 \/ st = 414 \/ st = 431.

(** It stopped at a limit: at some octet the limit was met, and up to
    there the request had not shown the error that asks for 400.  An
    error that was seen before the limit is not undone by it. *)
Definition Stopped (lim : limits) (st : nat) (x : bytes) : Prop := exists u z, x = u ++ z /\ lim st u /\ ~ Only400 u.

Definition MayWait (x : bytes) : Prop := Allowed x ONeedMore /\ ~ ReqOver x.

(** No octets that may still come make it a request in the strict grammar. *)
Definition Hopeless (x : bytes) : Prop := ~ exists y q r c, Req strict (x ++ y) q r c.

Definition Refusal (lim : limits) (lv : level) (x : bytes) (st : nat) : Prop :=
  Allowed x (OReject st) /\
  (limit st -> Stopped lim st x) /\
  (Only400 x -> st = 400 \/ limit st) /\
  (st = 408 -> MayWait x) /\
  (* §2.2: at least one empty line before the request-line SHOULD be
     ignored: it is not what the request is refused for *)
  (obeys lv Should -> forall x', x = CR :: LF :: x' -> Hopeless x' \/ Allowed x' (OReject st)).

(** ** Incomplete requests (§8) *)
Fixpoint blank (x : bytes) : bool :=
  match x with [] => true | a :: r => match r with b :: r' => byte_eqb a CR && byte_eqb b LF && blank r' | [] => false end end.
Definition NoRequest (x : bytes) : Prop := ~ exists q r c, Req strict x q r c.

(** ** What the server makes of its input *)
Inductive sverdict := SRead (q : request) (rest : bytes) (close : bool) | SRefuse (answer : option nat) | SWait | SEnd.

Inductive ServerSays (lim : limits) (lv : level) (e : ending) (x : bytes) : sverdict -> Prop :=
| SS_read q r c : Req lenient_req x q r c -> ServerSays lim lv e x (SRead q r c)
| SS_refuse st : Refusal lim lv x st -> ServerSays lim lv e x (SRefuse (Some st))
| SS_wait : e = EOpen -> MayWait x -> ServerSays lim lv e x SWait
| SS_incomplete a : e <> EOpen -> NoRequest x ->
    (* §8: an error response MAY be sent before the connection is closed.
       That the request is incomplete is a reason for 400 and 408 only; a
       status with a condition of its own needs it here too ([SS_refuse]) *)
    a = None \/ a = Some 400 \/ a = Some 408 -> (Only400 x -> a = Some 400) ->
    ServerSays lim lv e x (SRefuse a)
| SS_end : e <> EOpen -> blank x = true -> ServerSays lim lv e x SEnd.

(** ** And what becomes of the connection *)

(** The message that is refused, and where it ends.  Its target, Host and
    the meaning of its fields play no part; its framing does. *)
Definition Passed (x r : bytes) : Prop :=
  exists m t minor fs x1 b tr, Head lenient_req x (m, t, (1, minor)) fs x1 /\ ReqBody lenient_req m minor fs x1 b tr r false /\
    persistent minor fs = true.

Inductive next := Next (rest : bytes) | Drain | Stop | Adrift | Switched (rest : bytes).

Inductive ServerThen (lv : level) (x : bytes) : sverdict -> next -> Prop :=
| ST_next q r : ServerThen lv x (SRead q r false) (Next r)
| ST_last q r : ServerThen lv x (SRead q r true) Stop
| ST_close a : ServerThen lv x (SRefuse a) Stop
    (* §9.3: read the entire message body or close *)
| ST_passed st r : Passed x r -> ServerThen lv x (SRefuse (Some st)) (Next r)
| ST_drain st y r : (forall r', ~ Passed x r') -> Passed (x ++ y) r -> ServerThen lv x (SRefuse (Some st)) Drain
    (* §2.2: respond with 400 and close is a SHOULD *)
| ST_adrift st : ~ obeys lv Should -> ~ (exists rl fs x1, Head lenient_req x rl fs x1) -> ServerThen lv x (SRefuse (Some st)) Adrift
| ST_wait : ServerThen lv x SWait (Next x)
| ST_end : ServerThen lv x SEnd Stop.

(** ** Deliverables 1, 3 and 4: which octets are used, and what is left *)
Theorem server_reads lim lv e x q r c : ServerSays lim lv e x (SRead q r c) -> exists u, x = u ++ r /\ ReqOctets lenient_req u q c.
Proof. intros H. inversion H; subst. apply req_octets. assumption. Qed.

(** More input, or the end of it, does not change a request that is there. *)
Theorem server_keeps lim lv e e' x q r c y : ServerSays lim lv e x (SRead q r c) -> ServerSays lim lv e' (x ++ y) (SRead q (r ++ y) c).
Proof. intros H. inversion H; subst. apply SS_read. apply req_more. assumption. Qed.

(** Two servers that both take a request take the same octets. *)
Theorem server_agree lim lv1 lv2 e1 e2 x q1 q2 r1 r2 c1 c2 : ServerSays lim lv1 e1 x (SRead q1 r1 c1) -> ServerSays lim lv2 e2 x (SRead q2 r2 c2) ->
  r1 = r2 /\ req_sim q1 q2.
Proof. intros H1 H2. inversion H1; inversion H2; subst. eapply req_one_cut; eassumption. Qed.

(** ** Deliverable 2: when it accepts, refuses, waits *)

Lemma blank_no_head x rl fs x1 : blank x = true -> ~ Head strict x rl fs x1.
Proof.
  intros N H. destruct x as [|a [|b x]]; [| |cbn [blank] in N; rewrite !andb_true_iff in N; destruct N as [[A B] _]; apply byte_eqb_eq in A, B; subst];
    inversion H as [? ? ? ? ? K|? c ? ? ? ? E L _]; subst; try discriminate.
  inversion L as [m t v _ _ _ E1|]; subst; [|discriminate]. cbn in E. injection E as E _. destruct m; discriminate E.
Qed.

(** A request in the strict grammar is neither waited on nor incomplete,
    and every refusal of it is one that the RFC names. *)
Theorem strict_settled lim lv e x q r c v : Req strict x q r c -> ServerSays lim lv e x v ->
  (exists q' c', v = SRead q' r c' /\ req_sim q q') \/
  (exists st, v = SRefuse (Some st) /\ ((limit st /\ Stopped lim st x) \/ st = 400 \/ st = 411 \/ st = 501 \/ st = 417 \/ st = 301)).
Proof.
  intros R H. assert (E : exists q0 r0 c0, Req strict x q0 r0 c0) by eauto. inversion H as [q' r' c' R'|st [A [LS [_ [T _]]]]|_ [[N _] _]|a _ N _ _|_ N]; subst.
  - left. destruct (req_one_cut _ _ _ _ _ _ _ _ _ R R') as [<- X]. eauto.
  - right. exists st. split; [reflexivity|]. unfold limit in *. cbn in A. destruct A as [[_ [N _]]|A]; [|intuition (subst; auto 10)].
    exfalso. apply N. exists []. rewrite app_nil_r. exact E.
  - contradiction.
  - contradiction.
  - exfalso. destruct R as [? ? ? ? ? ? ? ? ? ? ? ? Hh _ _ _ _ _ _]. exact (blank_no_head _ _ _ _ N Hh).
Qed.

(** A server never waits once the connection has ended (§6.3, §8), nor on
    input that no more octets can turn into a request. *)
Theorem no_wait lim lv e x : ServerSays lim lv e x SWait -> e = EOpen /\ (HeadEnded x -> HeadValid x) /\ ~ HeadDead x /\ ~ BodyDead x /\ ~ HeadEarlyBad x /\ ~ ReqOver x.
Proof. intros H. inversion H as [| |E [[_ W] O]| |]; subst. tauto. Qed.

(** Every end of input is settled: a request, a refusal, or no request at all. *)
Theorem ended_settled lim lv e x v : e <> EOpen -> ServerSays lim lv e x v -> v <> SWait.
Proof. intros N H ->. inversion H; subst; contradiction. Qed.

(** ** Deliverable 6: what an error asks of the server *)

(** §3.2, §5.1, §6.3: the answer is 400, unless the server stopped at a
    limit before it had seen the error. *)
Theorem only_400 lim lv e x a : Only400 x -> ServerSays lim lv e x (SRefuse a) -> a = Some 400 \/ exists st, a = Some st /\ limit st /\ Stopped lim st x.
Proof.
  intros O H. inversion H as [|st [_ [L [B _]]]| |a' _ _ _ C|]; subst; [|left; exact (C O)].
  destruct (B O) as [->|X]; [left; reflexivity|right; eauto].
Qed.

Lemma head_strict_lenient x rl fs x1 : Head strict x rl fs x1 -> Head lenient_req x rl fs x1.
Proof. apply Head_mono, profile_le_strict. Qed.

(** One reading of a header section, up to runs of spaces. *)
Lemma head_one p x rl1 fs1 r1 rl2 fs2 r2 : Head p x rl1 fs1 r1 -> Head p x rl2 fs2 r2 -> rl1 = rl2 /\ fs_sim fs1 fs2 /\ r1 = r2.
Proof.
  intros H1 H2. destruct (head_loop_complete p _ _ _ _ H1 (S (length x))) as (f1 & E1 & S1); [lia|].
  destruct (head_loop_complete p _ _ _ _ H2 (S (length x))) as (f2 & E2 & S2); [lia|]. rewrite E1 in E2. injection E2 as <- <- <-.
  split; [reflexivity|]. split; [|reflexivity]. exact (fs_sim_trans _ _ _ S1 (fs_sim_sym _ _ S2)).
Qed.

(** An error that asks for 400 stays, whatever comes after it. *)
Lemma only_400_more x y : Only400 x -> Only400 (x ++ y).
Proof.
  intros [(m & t & minor & fs & x1 & H & K)|[(m & t & minor & fs & x1 & H) N]].
  - left. destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & G). exists m, t, minor, fs, (x1 ++ y). rewrite <- app_assoc. split; [apply G|exact K].
  - right. split; [destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & G); exists m, t, minor, fs, (x1 ++ y); rewrite <- app_assoc; apply G|].
    intros (rl & fs' & x' & H'). apply N. pose proof (Head_mono lenient_req lenient (profile_le_lenient _) _ _ _ _ H') as HL.
    destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & G). rewrite <- app_assoc in HL, H'. destruct (head_one _ _ _ _ _ _ _ _ (G (x1 ++ y)) HL) as (_ & _ & <-).
    destruct (head_cut _ _ _ _ _ H') as (u' & E & _ & G'). apply app_inv_tail in E as <-. exists rl, fs', x1. apply G'.
Qed.

(** Once the octets that are in show it, and no limit was met on the way
    to them, the answer is 400 whatever limit is met later. *)
Theorem seen_is_400 lim lv e x y a : Only400 x -> (forall st u z, x = u ++ z -> limit st -> ~ lim st u) -> ServerSays lim lv e (x ++ y) (SRefuse a) -> a = Some 400.
Proof.
  intros O F H. destruct (only_400 _ _ _ _ _ (only_400_more x y O) H) as [E|(st & _ & L & u & z & E & R & N)]; [exact E|exfalso].
  destruct (Nat.le_gt_cases (length u) (length x)) as [K|K].
  - apply (F st u (skipn (length u) x)); [|exact L|exact R]. pose proof (f_equal (firstn (length u)) E) as X. rewrite !firstn_app, Nat.sub_diag, firstn_all in X.
    replace (length u - length x) with 0 in X by lia. cbn [firstn] in X. rewrite !app_nil_r in X. rewrite <- X at 1. symmetry. apply firstn_skipn.
  - apply N. pose proof (f_equal (firstn (length u)) E) as X. rewrite !firstn_app, Nat.sub_diag, firstn_all, app_nil_r in X. rewrite <- X.
    rewrite firstn_all2 by lia. apply only_400_more. exact O.
Qed.

(** A server that meets no limit on this input answers 400. *)
Corollary no_limit_400 lim lv e x a : Only400 x -> (forall st u z, x = u ++ z -> limit st -> ~ lim st u) -> ServerSays lim lv e x (SRefuse a) -> a = Some 400.
Proof. intros O F H. apply (seen_is_400 lim lv e x [] a O F). rewrite app_nil_r. exact H. Qed.

(** Without a limit that was met, 413, 414 and 431 are no answers, not
    even to an incomplete request. *)
Theorem limit_met lim lv e x st : ServerSays lim lv e x (SRefuse (Some st)) -> limit st -> Stopped lim st x.
Proof.
  intros H L. inversion H as [|st' [_ [K _]]| |a' _ _ B _|]; subst; [exact (K L)|]. exfalso.
  destruct B as [B|[B|B]]; [discriminate B|injection B as ->; destruct L as [L|[L|L]]; discriminate L..].
Qed.

(** The other statuses that come with a condition need it as well, whether
    the request is complete or not. *)
Theorem named_met lim lv e x st : ServerSays lim lv e x (SRefuse (Some st)) ->
  (st = 411 -> LengthRequired x) /\ (st = 417 -> ExpectOther x) /\ (st = 505 -> UnsupportedVersion x) /\ (st = 501 -> UnknownCoding x \/ UnimplementedMethod x) /\
  (st = 301 -> BadRequestLine x).
Proof.
  intros H. inversion H as [|st' [A _]| |a' _ _ B _|]; subst.
  - cbn [Allowed] in A. repeat split; intros ->; intuition (discriminate || auto).
  - destruct B as [B|[B|B]]; [discriminate B|injection B as ->; repeat split; discriminate..].
Qed.

Lemma te_sim fs fs' : fs_sim fs fs' -> map coding_name (list_elems (field_values s_transfer_encoding fs)) = map coding_name (list_elems (field_values s_transfer_encoding fs')).
Proof.
  intros V. apply map_sq_coding. rewrite <- !list_elems_sq, (field_values_sim s_transfer_encoding _ _ V). reflexivity.
Qed.
Lemma none_sim n fs fs' : fs_sim fs fs' -> field_values n fs = [] <-> field_values n fs' = [].
Proof. intros V. exact (map_sq_nil _ _ (field_values_sim n _ _ V)). Qed.
Lemma reqbody_framing p m minor fs x b tr r f : ReqBody p m minor fs x b tr r f -> Framing p minor fs f.
Proof. unfold ReqBody. destruct (bytes_eqb m s_CONNECT); [intros (_ & _ & _ & H); exact H|apply Body_framing]. Qed.

Lemma cl_elems_sim fs fs' : fs_sim fs fs' -> map sq (cl_elems (field_values s_content_length fs)) = map sq (cl_elems (field_values s_content_length fs')).
Proof. intros V. rewrite <- !cl_elems_sq, (field_values_sim s_content_length _ _ V). reflexivity. Qed.

(** What has no length has no end: the refused message is not passed over. *)
Lemma faulty_not_framed fs fs' p minor f : fs_sim fs fs' -> TeNotFinal fs \/ InvalidCL fs -> ~ Framing p minor fs' f.
Proof.
  intros V D F. destruct D as [[A B]|(A & B & C)]; inversion F as [H1 H2 H3 H4 _ _ _ _ _|n H1 H2 H3 H4 _|H1 H2]; subst.
  - rewrite (te_sim _ _ V) in B. contradiction.
  - apply (none_sim _ _ _ V) in H1. contradiction.
  - apply (none_sim _ _ _ V) in H1. contradiction.
  - apply (none_sim _ _ _ V) in A. contradiction.
  - apply C. exists n. pose proof (cl_elems_sim _ _ V) as W. split; [intros E; rewrite E in W; destruct (cl_elems (field_values s_content_length fs')); [contradiction|discriminate W]|].
    assert (E : cl_elems (field_values s_content_length fs) = cl_elems (field_values s_content_length fs')).
    { apply (map_sq_nosp (cl_elems (field_values s_content_length fs'))); [symmetry; exact W|]. eapply Forall_impl; [|exact H3]. intros u M.
      apply nsp_not_In. exact (alpha_ok_sound nsp content_length u nsp_content_length M). }
    rewrite E. auto.
  - apply (none_sim _ _ _ V) in H2. contradiction.
Qed.

(** §6.3 items 4 and 5: 400 "and then close the connection". *)
Theorem faulty_closes lv x m t minor fs x1 a n : Head strict x (m, t, (1, minor)) fs x1 -> TeNotFinal fs \/ InvalidCL fs ->
  ServerThen lv x (SRefuse a) n -> n = Stop.
Proof.
  intros H D T. pose proof (head_strict_lenient _ _ _ _ H) as HL.
  assert (NP : forall y r, ~ Passed (x ++ y) r).
  { intros y r (m' & t' & minor' & fs' & x1' & b & tr & H' & B & _). destruct (head_cut _ _ _ _ _ HL) as (u & -> & _ & G). rewrite <- app_assoc in H'.
    destruct (head_one _ _ _ _ _ _ _ _ (G _) H') as (_ & V & _). exact (faulty_not_framed _ _ _ _ _ V D (reqbody_framing _ _ _ _ _ _ _ _ _ B)). }
  inversion T as [| |a0|st r P|st y r _ P|st _ N| |]; subst; [reflexivity|..].
  - exfalso. apply (NP [] r). rewrite app_nil_r. exact P.
  - destruct (NP y r P).
  - exfalso. apply N. eauto.
Qed.

(** §6.1: with Content-Length besides Transfer-Encoding, or from HTTP/1.0,
    the connection ends whether the request is served or not. *)
Definition Suspect (minor : nat) (fs : list field) : Prop :=
  field_values s_transfer_encoding fs <> [] /\ (field_values s_content_length fs <> [] \/ minor = 0).

Lemma suspect_forced p minor fs f : Suspect minor fs -> Framing p minor fs f -> f = true.
Proof.
  intros [T D] F. destruct F; [|contradiction..]. destruct D as [D| ->]; [|rewrite Nat.eqb_refl; apply orb_true_r].
  destruct (field_values s_content_length fs); [contradiction|reflexivity].
Qed.

Theorem suspect_closes lim lv e x m t minor fs x1 v n : Head lenient_req x (m, t, (1, minor)) fs x1 -> Suspect minor fs ->
  ServerSays lim lv e x v -> ServerThen lv x v n -> v <> SWait -> n = Stop.
Proof.
  intros H D W T NW.
  assert (SM : forall fs', fs_sim fs fs' -> Suspect minor fs').
  { intros fs' V. destruct D as [D1 D2]. split; [rewrite <- (none_sim _ _ _ V); exact D1|]. destruct D2 as [D2|D2]; [left; rewrite <- (none_sim _ _ _ V); exact D2|auto]. }
  assert (NP : forall y r, ~ Passed (x ++ y) r).
  { intros y r (m' & t' & minor' & fs' & x1' & b & tr & H' & B & _). destruct (head_cut _ _ _ _ _ H) as (u & -> & _ & G). rewrite <- app_assoc in H'.
    destruct (head_one _ _ _ _ _ _ _ _ (G _) H') as (E & V & _). injection E as <- <- <-.
    discriminate (suspect_forced _ _ _ _ (SM _ V) (reqbody_framing _ _ _ _ _ _ _ _ _ B)). }
  inversion T as [q r|q r|a0|st r P|st y r _ P|st _ N| |]; subst; try reflexivity.
  - exfalso. inversion W as [? ? ? R| | | |]; subst. inversion R as [? m' t' maj minor' fs' x1' b tr ? forced ? H' M _ _ _ B K]; subst.
    destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & V & _). injection E as <- <- <-. destruct (K eq_refl) as [-> _].
    discriminate (suspect_forced _ _ _ _ (SM _ V) (reqbody_framing _ _ _ _ _ _ _ _ _ B)).
  - exfalso. apply (NP [] r). rewrite app_nil_r. exact P.
  - destruct (NP y r P).
  - exfalso. apply N. eauto.
  - contradiction.
Qed.

(** Where a refused message ends is not a matter of opinion either, and
    it ends where it would have ended, had it been accepted. *)
Lemma passed_cut x r : Passed x r -> exists u, x = u ++ r /\ u <> [] /\ forall z, Passed (u ++ z) z.
Proof.
  intros (m & t & minor & fs & x1 & b & tr & H & B & K). destruct (head_cut _ _ _ _ _ H) as (u & -> & Nu & G).
  assert (X : exists v, x1 = v ++ r /\ forall z, ReqBody lenient_req m minor fs (v ++ z) b tr z false).
  { unfold ReqBody in *. destruct (bytes_eqb m s_CONNECT); [destruct B as (-> & -> & -> & F); exists []; auto|exact (body_cut _ _ _ _ _ _ _ _ B)]. }
  destruct X as (v & -> & Y). exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
  exists m, t, minor, fs, (v ++ z), b, tr. auto.
Qed.

Theorem passed_one x r1 r2 : Passed x r1 -> Passed x r2 -> r1 = r2.
Proof.
  intros (m & t & minor & fs & x1 & b & tr & H & B & _) (m' & t' & minor' & fs' & x1' & b' & tr' & H' & B' & _).
  destruct (head_one _ _ _ _ _ _ _ _ H H') as (E & V & <-). injection E as <- <- <-. unfold ReqBody in B, B'.
  destruct (bytes_eqb m s_CONNECT); [destruct B as (_ & _ & -> & _), B' as (_ & _ & -> & _); reflexivity|].
  destruct (body_exec_complete _ _ _ _ _ _ _ _ _ B V (S (length x1))) as (w & E & _); [lia|].
  destruct (body_exec_complete _ _ _ _ _ _ _ _ _ B' (fs_sim_refl _) (S (length x1))) as (w' & E' & _); [lia|]. rewrite E in E'. injection E' as _ _ ->. reflexivity.
Qed.

Theorem passed_read p x q r r' : ws_colon p = false -> Req p x q r false -> Passed x r' -> r' = r.
Proof.
  intros W R P. apply (Req_mono p lenient_req (profile_le_lenient_req p W)) in R. inversion R as [? m t maj minor fs x1 b tr ? forced ? H M _ _ _ B K]; subst.
  destruct (K eq_refl) as [-> Q]. symmetry. apply (passed_one x); [|exact P]. exists m, t, minor, fs, x1, b, tr. auto.
Qed.

(** Draining comes to an end: once the rest is in, the next message is
    read from where the refused one ends. *)
Theorem drain_ends lv x st : ServerThen lv x (SRefuse (Some st)) Drain ->
  exists y r, Passed (x ++ y) r /\ ServerThen lv (x ++ y) (SRefuse (Some st)) (Next r) /\ exists v, y = v ++ r.
Proof.
  intros H. inversion H as [| | | |st' y r N P| | |]; subst. exists y, r. split; [exact P|]. split; [apply ST_passed; exact P|].
  destruct (passed_cut _ _ P) as (u & E & _ & G). (* the message is not over inside [x] *)
  destruct (Nat.le_gt_cases (length u) (length x)) as [L|L].
  - exfalso. apply (N (skipn (length u) x)). assert (U : u = firstn (length u) x).
    { pose proof (f_equal (firstn (length u)) E) as F. rewrite !firstn_app, Nat.sub_diag, firstn_all, app_nil_r in F.
      replace (length u - length x) with 0 in F by lia. cbn [firstn] in F. rewrite app_nil_r in F. symmetry. exact F. }
    rewrite <- (firstn_skipn (length u) x) at 1. rewrite <- U. apply G.
  - exists (skipn (length x) u). pose proof (f_equal (skipn (length x)) E) as F. rewrite !skipn_app, Nat.sub_diag, skipn_all in F.
    replace (length x - length u) with 0 in F by lia. cbn [skipn List.app] in F. exact F.
Qed.

(** ** Beside [Spec.Allowed]

    While the connection is open, all that [ServerSays] lets a server do
    [Allowed] lets it do; not the other way round ([HFDuplexEx.allowed_looser]).
    Once it has ended there is no such inclusion: [Allowed] knows no end, and
    does not let an unfinished request be refused with 400
    ([HFDuplexEx.ended_not_allowed]). *)
Theorem server_allowed lim lv x v : ServerSays lim lv EOpen x v ->
  match v with SRead q r c => Allowed x (OAccept q r c) | SRefuse (Some st) => Allowed x (OReject st) | SWait => Allowed x ONeedMore | _ => False end.
Proof. intros H. inversion H as [? ? ? R|st [A _]|_ [A _]|a N|N _]; subst; try assumption; destruct (N eq_refl). Qed.
Theorem server_allowed_ended lim lv e x v : ServerSays lim lv e x v ->
  match v with SRead q r c => Allowed x (OAccept q r c) | SRefuse (Some st) => Allowed x (OReject st) \/ (e <> EOpen /\ NoRequest x /\ st = 400) | SRefuse None | SEnd => e <> EOpen | SWait => Allowed x ONeedMore end.
Proof.
  intros H. inversion H as [? ? ? R|st [A _]|_ [A _]|a N NR B _|N _]; subst; auto. destruct a as [st|]; [|exact N].
  destruct B as [B|[B|B]]; [discriminate B|injection B as ->; auto|injection B as ->]. left. cbn [Allowed]. do 6 right. left. split; [reflexivity|exact NR].
Qed.

(** ** The reference algorithm is an allowed server *)
Lemma space_colon_status p x st : ws_colon p = false -> SpaceColon x -> spec p x = OReject st -> st = 400.
Proof.
  intros W ((m & t & minor & fs & x1 & H) & N) E. unfold spec in E. destruct (exec_fuel p (S (length x)) x) as [[? ?] ?|s| |] eqn:F; try discriminate E. injection E as ->.
  destruct (exec_fuel_err _ _ _ _ F) as [->|[[-> (m' & t' & maj & minor' & x2 & R & V)]|[-> (rl & fs' & x2 & H' & _)]]]; [reflexivity|exfalso..].
  - apply (ReqStart_mono p lenient (profile_le_lenient p)) in R. destruct (Head_start _ _ _ _ _ H) as (x3 & R').
    destruct (head_pre_complete _ _ _ _ R (S (length x)) ltac:(lia)) as (f & E1 & _). destruct (head_pre_complete _ _ _ _ R' (S (length x)) ltac:(lia)) as (f' & E2 & _).
    rewrite E1 in E2. injection E2 as _ _ X _. congruence.
  - apply N. exists rl, fs', x2. exact (Head_mono p lenient_req (profile_le_lenient_req p W) _ _ _ _ H').
Qed.

Lemma spec_refusal lim p x st : ws_colon p = false -> skip_leading_empty p = true -> spec p x = OReject st -> Refusal lim Should x st.
Proof.
  intros W K E. pose proof (spec_sound p x W) as A. rewrite E in A. split; [exact A|]. split; [|split; [|split]].
  - intros L. exfalso. unfold spec in E. destruct (exec_fuel p (S (length x)) x) as [[? ?] ?|s| |] eqn:F; try discriminate E. injection E as ->.
    destruct (exec_fuel_err _ _ _ _ F) as [->|[[-> _]|[-> _]]]; destruct L as [L|[L|L]]; discriminate L.
  - intros [M|C]; left; [|exact (space_colon_status _ _ _ W C E)].
    unfold spec in E. destruct (exec_fuel p (S (length x)) x) as [[? ?] ?|s| |] eqn:F; try discriminate E. injection E as ->. exact (must400_status p _ _ M F).
  - intros ->. exfalso. unfold spec in E. destruct (exec_fuel p (S (length x)) x) as [[? ?] ?|s| |] eqn:F; try discriminate E. injection E as ->.
    destruct (exec_fuel_err _ _ _ _ F) as [X|[[X _]|[X _]]]; discriminate X.
  - intros _ x' ->. left. intros (y & q & r & c & R). apply (Req_mono strict p (profile_le_strict p)) in R.
    assert (R' : Req p ((CR :: LF :: x') ++ y) q r c).
    { remember (x' ++ y) as z0 eqn:Z. destruct R as [z m t maj minor fs x1 b tr r forced close H V T Ho C B Q]. refine (R_intro p _ m t maj minor fs x1 b tr r forced close _ V T Ho C B Q).
      apply (H_skip_empty p _ z); [exact K| |exact H]. rewrite Z. unfold pline, line, next_line. cbn [List.app split_lf]. change (byte_eqb CR LF) with false. change (byte_eqb LF LF) with true.
      cbn. destruct (bare_cr_start p); reflexivity. }
    destruct (spec_complete _ _ _ _ _ R') as (q' & c' & E' & _). rewrite (spec_prefix_reject _ _ y _ E) in E'. discriminate E'.
Qed.

(** What the algorithm says, with the state of the connection. *)
Definition server_says (p : Profile) (e : ending) (x : bytes) : sverdict :=
  match spec p x with
  | OAccept q r c => SRead q r c
  | OReject st => SRefuse (Some st)
  | ONeedMore => match e with EOpen => SWait | _ => if blank x then SEnd else SRefuse (Some 400) end
  end.
Theorem server_says_ok lim p e x : ws_colon p = false -> skip_leading_empty p = true -> ServerSays lim Should e x (server_says p e x).
Proof.
  intros W K. pose proof (spec_sound p x W) as A. unfold server_says. destruct (spec p x) as [q r c|st|] eqn:E.
  - apply SS_read. exact A.
  - apply SS_refuse. exact (spec_refusal lim p x st W K E).
  - assert (I : e <> EOpen -> ServerSays lim Should e x (if blank x then SEnd else SRefuse (Some 400))).
    { intros N. destruct (blank x) eqn:B; [exact (SS_end _ _ _ _ N B)|]. apply SS_incomplete; [exact N|exact (proj1 A)|auto|reflexivity]. }
    destruct e; [apply SS_wait; [reflexivity|split; [exact A|exact (req_wait_not_over _ _ E)]]|apply I; discriminate..].
Qed.

Lemma says_lower lim lv e x v : ServerSays lim Should e x v -> ServerSays lim lv e x v.
Proof.
  intros H. destruct H as [q r c R|st (A & A' & B & C & D)| | |]; [apply SS_read; exact R| |constructor; assumption..].
  apply SS_refuse. split; [exact A|]. split; [exact A'|]. split; [exact B|]. split; [exact C|]. intros _. exact (D I).
Qed.

(** On every input the server has something to do that the RFC allows,
    including its SHOULDs, and something to do with the connection. *)
Theorem server_exists lim lv e x : exists v n, ServerSays lim lv e x v /\ ServerThen lv x v n.
Proof.
  pose proof (says_lower lim lv _ _ _ (server_says_ok lim lenient_req e x eq_refl eq_refl)) as H. exists (server_says lenient_req e x).
  destruct (server_says lenient_req e x) as [q r [|]|a| |]; eexists; (split; [exact H|constructor]).
Qed.

(** What is read next is the end of what has arrived, never anything else. *)
Theorem next_suffix lim lv e x v r : ServerSays lim lv e x v -> ServerThen lv x v (Next r) -> exists u, x = u ++ r /\ (u = [] <-> v = SWait).
Proof.
  intros H T. inversion T as [q r'| | |st r' P| | | |]; subst.
  - destruct (server_reads _ _ _ _ _ _ _ H) as (u & E & N & _). exists u. split; [exact E|]. split; [contradiction|discriminate].
  - destruct (passed_cut _ _ P) as (u & E & N & _). exists u. split; [exact E|]. split; [contradiction|discriminate].
  - exists []. split; [reflexivity|]. tauto.
Qed.
