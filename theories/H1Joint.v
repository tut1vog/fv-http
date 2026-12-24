(** * SD231-SD240 (file H1Joint): the HTTP/1.1 request-response joint execution and a
    first joint security property

    SD-II-D (docs/sd-ii-d-v1.md).  One HTTP/1.1 connection between a front
    end (the client of the connection) and a back end.  A candidate, not a
    frozen definition.

    SD231, the joint execution [jexec].  Events, recorded by where they are
    in the two byte streams of the connection:
    - [x_cw]: the spans of the requests the front end writes, in the
      request stream; [x_sr]: the spans of the requests the back end reads;
    - [x_prod], [x_fin]: for each response the back end writes, the read it
      was produced for and whether it is final; [x_sw]: its span in the
      response stream;
    - [x_cr]: the spans of the responses the front end reads; [x_cfin]:
      which of them it takes for final.
    SD232, SD233: [req_src] (the write a read comes from: the write with
    the same span), [resp_src] (the write a response read comes from),
    [actual] (the request a read response really answers: its write, the
    read it was produced for, that read's write).  SD235: [client], the
    request the front end gives it to (RFC 9112 §9.2: the first
    outstanding one; a final response ends the waiting, [cl_from]).
    SD237: [R7j], every response the front end reads is given to the
    request it really answers; both sides are computed from the events.

    SD234: [R1 w r] on spans: the writes are distinct and do not overlap,
    and the reads are exactly the first writes, start and end ([R1req],
    [R1resp]).  [req_spans], [resp_spans]: a faithful reader on what a
    writer of correct messages wrote reads such spans, for requests
    ([TwoHop.ffaithful_on]) and for responses ([RPair.rfaithful]).

    SD237: [r7_of_parts]: [R1req], [R1resp], a back end that answers in
    the order it read ([ServerOrder], RFC 9112 §9.3, N7-02: interim answers,
    then one final one, request by request) and a front end that knows a
    final response ([ClientFinal]) give [R7j].  None of them is R7: each
    can fail alone ([j_swapped] (PH-42), [j_interim_as_final] (PH-40),
    [j_extra_read] (PH-09, PH-23), [j_after_switch] (data after a protocol
    switch read as a response)); a close is fine ([j_close]).

    SD238-SD240.  [h1x]: the joint execution of the byte-level models: the
    front end writes [ws] ([qw_ok_ctl]), the back end reads with an RFC
    profile ([TwoHop.fbe_spec]), answers each read in turn with [serve]
    ([answers_f]: [rw_ok], for the method read; it closes after a
    close-delimited answer, [RPair.upto_close]), the front end reads the
    answers with a faithful reader, giving each the method of its
    outstanding request.  [h1_transport]: on every such run [R1req],
    [R1resp], [ServerOrder], [ClientFinal] and [R7j] hold; [ServerOrder]
    and [ClientFinal] are computed, not assumed.  [H1Integrity] is the
    first joint property: an admissible policy ([HIAdmit.Admissible], the
    hop is a wire), [R1req], [R1resp], [HISem.R3plus_live], R6
    ([HISem.Gated] from the front end) and [R7j], all on the same run
    ([fbe_spans_stream]: the view-level execution [HIHttp.hx] is the same
    reading).  [h1_integrity]: on every run, [H1Integrity] holds exactly
    when the front end's checks are made on its own view ([R3int]) and
    cover every request it forwards ([Gated]); [ungated_read]: a front end
    that leaves one request the back end reads unchecked fails it.

    Not in the model: what the back end does between reading and answering
    other than [serve]; interim responses on the wire (the byte-level
    responses are [rw_ok], status 200 to 999; interim ones are events of
    [jexec] only); a 101 or a tunnel (the HTTP exchange ends there: what
    follows is not a response); more than one connection; HTTP/2. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun FwdSer ReqFwd ReqFwdDev RPair TwoHop HIHttp HIAdmit.
From FvHttp Require HISem.
Import ListNotations.

(** ** SD231: spans *)
Notation span := (nat * nat)%type (only parsing).

Fixpoint spans_of (off : nat) (ls : list nat) : list span :=
  match ls with [] => [] | l :: ls' => (off, off + l) :: spans_of (off + l) ls' end.

Lemma length_spans_of off ls : length (spans_of off ls) = length ls.
Proof. revert off. induction ls as [|l ls IH]; intros off; cbn; [reflexivity|rewrite IH; reflexivity]. Qed.

Lemma spans_of_ge off ls s : In s (spans_of off ls) -> off <= fst s.
Proof.
  revert off. induction ls as [|l ls IH]; intros off I; cbn in I; [destruct I|].
  destruct I as [<-|I]; cbn; [lia|]. specialize (IH _ I). lia.
Qed.

Lemma spans_of_nodup off ls : Forall (fun l => 0 < l) ls -> NoDup (spans_of off ls).
Proof.
  revert off. induction ls as [|l ls IH]; intros off P; cbn; [constructor|]. inversion P; subst.
  constructor; [|apply IH; assumption]. intros I. apply spans_of_ge in I. cbn in I. lia.
Qed.

Definition Excl (l : list span) : Prop := forall i j, i < j -> j < length l -> snd (nth i l (0, 0)) <= fst (nth j l (0, 0)).

Lemma spans_of_excl off ls : Excl (spans_of off ls).
Proof.
  revert off. induction ls as [|l ls IH]; intros off i j L1 L2; cbn in L2; [lia|].
  destruct i as [|i], j as [|j]; try lia; cbn [nth spans_of snd].
  - apply (spans_of_ge (off + l) ls). apply nth_In. rewrite length_spans_of in L2 |- *. lia.
  - apply IH; [lia|]. rewrite length_spans_of in L2 |- *. lia.
Qed.

(** [R1 w r]: the writes are distinct and do not overlap; the reads are the first writes. *)
Definition R1 (w r : list span) : Prop := NoDup w /\ Excl w /\ exists k, k <= length w /\ r = firstn k w.

Fixpoint idx (s : span) (l : list span) : option nat :=
  match l with
  | [] => None
  | s' :: l' => if (fst s =? fst s') && (snd s =? snd s') then Some 0 else option_map S (idx s l')
  end.

Lemma idx_nth l : forall i, NoDup l -> i < length l -> idx (nth i l (0, 0)) l = Some i.
Proof.
  induction l as [|[a b] l IH]; intros i N L; cbn in L; [lia|]. inversion N as [|x y Na Nl]; subst.
  destruct i as [|i]; cbn [nth idx fst snd]; [rewrite !Nat.eqb_refl; reflexivity|].
  destruct (nth i l (0, 0)) as [c d] eqn:E. cbn [fst snd].
  destruct (Nat.eqb_spec c a), (Nat.eqb_spec d b); cbn [andb]; subst;
    try (rewrite <- E, (IH i Nl ltac:(lia)); reflexivity).
  exfalso. apply Na. rewrite <- E. apply nth_In. lia.
Qed.

(** ** SD231-SD235: the joint execution *)
Record jexec := JExec {
  x_cw : list span; x_sr : list span;
  x_prod : list nat; x_fin : list bool; x_sw : list span;
  x_cr : list span; x_cfin : list bool }.

Definition req_src (x : jexec) (j : nat) : option nat := idx (nth j (x_sr x) (0, 0)) (x_cw x).
Definition resp_src (x : jexec) (r : nat) : option nat := idx (nth r (x_cr x) (0, 0)) (x_sw x).
Definition actual (x : jexec) (r : nat) : option nat :=
  match resp_src x r with
  | Some w => match nth_error (x_prod x) w with
              | Some j => if j <? length (x_sr x) then req_src x j else None
              | None => None
              end
  | None => None
  end.

Fixpoint cl_from (fin : list bool) (k n : nat) : list (option nat) :=
  match fin with
  | [] => []
  | f :: fs => (if k <? n then Some k else None) :: cl_from fs (if f then S k else k) n
  end.
Definition client (x : jexec) (r : nat) : option nat := nth r (cl_from (x_cfin x) 0 (length (x_cw x))) None.

Definition R1req (x : jexec) : Prop := R1 (x_cw x) (x_sr x).
Definition R1resp (x : jexec) : Prop := R1 (x_sw x) (x_cr x).
Definition R7j (x : jexec) : Prop := forall r, r < length (x_cr x) -> exists i, actual x r = Some i /\ client x r = Some i.

Definition WF (x : jexec) : Prop :=
  length (x_sw x) = length (x_prod x) /\ length (x_fin x) = length (x_prod x) /\ length (x_cfin x) = length (x_cr x).

(** RFC 9112 §9.3: answers in the order of the requests, interim ones before the final one. *)
Inductive Serves (n : nat) : nat -> list nat -> list bool -> Prop :=
| sv_nil k : Serves n k [] []
| sv_interim k p f : k < n -> Serves n k p f -> Serves n k (k :: p) (false :: f)
| sv_final k p f : k < n -> Serves n (S k) p f -> Serves n k (k :: p) (true :: f).

Definition ServerOrder (x : jexec) : Prop := Serves (length (x_sr x)) 0 (x_prod x) (x_fin x).
Definition ClientFinal (x : jexec) : Prop := forall r, r < length (x_cr x) -> nth r (x_cfin x) false = nth r (x_fin x) false.

Lemma serves_below n k p f : Serves n k p f -> length p = length f /\ Forall (fun j => j < n) p.
Proof. induction 1 as [|k p f L _ [E F]|k p f L _ [E F]]; cbn; auto. Qed.

Lemma serves_cl n k p f : Serves n k p f -> forall cf m r,
  (forall r', r' < length cf -> nth r' cf false = nth r' f false) -> length cf <= length f ->
  r < length cf -> nth r p 0 < m -> nth r (cl_from cf k m) None = Some (nth r p 0).
Proof.
  induction 1 as [k|k p f L Sv IH|k p f L Sv IH]; intros cf m r A Lc Lr Lm; [cbn in Lc; lia| |];
    (destruct cf as [|c cf]; [cbn in Lr; lia|]); pose proof (A 0 ltac:(cbn; lia)) as A0; cbn in A0; subst c;
    (destruct r as [|r]; cbn [cl_from nth] in *; [destruct (Nat.ltb_spec k m); [reflexivity|lia]|]);
    (apply IH; [intros r' Lr'; exact (A (S r') ltac:(cbn; lia))|cbn in Lc; lia|cbn in Lr; lia|exact Lm]).
Qed.

(** ** SD237: the parts that give R7 *)
Theorem r7_of_parts x : WF x -> R1req x -> R1resp x -> ServerOrder x -> ClientFinal x -> R7j x.
Proof.
  intros (Lsw & Lfin & Lcf) (Nw & _ & k1 & Lk1 & Esr) (Ns & _ & k2 & Lk2 & Ecr) So Cf r Lr.
  pose proof Lr as Lr'. rewrite Ecr, length_firstn in Lr'.
  assert (Rs : resp_src x r = Some r).
  { unfold resp_src. rewrite Ecr, nth_firstn. destruct (Nat.ltb_spec r k2); [|lia]. apply idx_nth; [exact Ns|]. lia. }
  destruct (serves_below _ _ _ _ So) as [_ Fp].
  assert (Lp : r < length (x_prod x)) by lia.
  set (j := nth r (x_prod x) 0).
  assert (Hj : j < length (x_sr x)) by (apply (proj1 (Forall_forall _ _) Fp), nth_In, Lp).
  pose proof Hj as Hj'. rewrite Esr, length_firstn in Hj'.
  exists j. split.
  - unfold actual. rewrite Rs, (nth_error_nth' _ 0 Lp). fold j. destruct (Nat.ltb_spec j (length (x_sr x))); [|lia].
    unfold req_src. rewrite Esr, nth_firstn. destruct (Nat.ltb_spec j k1); [|lia]. apply idx_nth; [exact Nw|lia].
  - assert (Lc : length (x_cr x) <= length (x_sw x)) by (rewrite Ecr, length_firstn; lia).
    unfold client. apply (serves_cl _ _ _ _ So); [rewrite Lcf; exact Cf|lia|lia|lia].
Qed.

(** ** Each part is needed: four executions, one part fails in each *)
Definition j_two (prod : list nat) (fin cfin : list bool) : jexec :=
  JExec [(0, 1); (1, 2)] [(0, 1); (1, 2)] prod fin [(0, 1); (1, 2)] [(0, 1); (1, 2)] cfin.

Lemma r1_two : R1 [(0, 1); (1, 2)] [(0, 1); (1, 2)].
Proof.
  split; [repeat constructor; cbn; intuition discriminate|]. split; [|exists 2; split; [cbn; lia|reflexivity]].
  intros [|[|i]] [|[|j]] L1 L2; cbn in *; lia.
Qed.

(** PH-42: pipelined answers in the wrong order. *)
Theorem j_swapped : let x := j_two [1; 0] [true; true] [true; true] in
  WF x /\ R1req x /\ R1resp x /\ ClientFinal x /\ ~ ServerOrder x /\ ~ R7j x.
Proof.
  intros x. split; [repeat split|]. split; [exact r1_two|]. split; [exact r1_two|].
  split; [intros r _; reflexivity|]. split.
  - intros H. inversion H.
  - intros H. destruct (H 0 ltac:(cbn; lia)) as (i & A & C). vm_compute in A, C. congruence.
Qed.

(** PH-40: the front end takes a 100 for the final answer. *)
Theorem j_interim_as_final : let x := j_two [0; 0] [false; true] [true; true] in
  WF x /\ R1req x /\ R1resp x /\ ServerOrder x /\ ~ ClientFinal x /\ ~ R7j x.
Proof.
  intros x. split; [repeat split|]. split; [exact r1_two|]. split; [exact r1_two|].
  split; [repeat constructor; cbn; lia|]. split.
  - intros H. specialize (H 0 ltac:(cbn; lia)). discriminate H.
  - intros H. destruct (H 1 ltac:(cbn; lia)) as (i & A & C). vm_compute in A, C. congruence.
Qed.

(** PH-09, PH-23: the back end reads two requests where one was written. *)
Theorem j_extra_read :
  let x := JExec [(0, 2)] [(0, 1); (1, 2)] [0; 1] [true; true] [(0, 1); (1, 2)] [(0, 1); (1, 2)] [true; true] in
  WF x /\ ~ R1req x /\ R1resp x /\ ServerOrder x /\ ClientFinal x /\ ~ R7j x.
Proof.
  intros x. split; [repeat split|]. split.
  - intros (_ & _ & k & L & E). cbn in L. destruct k as [|[|k]]; cbn in E; discriminate E.
  - split; [exact r1_two|]. split; [repeat constructor; cbn; lia|]. split; [intros r _; reflexivity|].
    intros H. destruct (H 1 ltac:(cbn; lia)) as (i & A & _). vm_compute in A. discriminate A.
Qed.

(** After a protocol switch the bytes that follow are not responses. *)
Theorem j_after_switch :
  let x := JExec [(0, 1)] [(0, 1)] [0] [true] [(0, 1)] [(0, 1); (1, 3)] [true; true] in
  ~ R1resp x /\ ~ R7j x.
Proof.
  intros x. split.
  - intros (_ & _ & k & L & E). cbn in L. destruct k as [|[|k]]; cbn in E; discriminate E || lia.
  - intros H. destruct (H 1 ltac:(cbn; lia)) as (i & A & _). vm_compute in A. discriminate A.
Qed.

(** PH-51: the back end answers the first request and closes; the second stays unanswered. *)
Theorem j_close :
  let x := JExec [(0, 1); (1, 2)] [(0, 1); (1, 2)] [0] [true] [(0, 1)] [(0, 1)] [true] in
  WF x /\ R1req x /\ R1resp x /\ ServerOrder x /\ ClientFinal x /\ R7j x /\ length (x_cr x) < length (x_cw x).
Proof.
  intros x. assert (W : WF x) by (repeat split). assert (A : R1req x) by exact r1_two.
  assert (B : R1resp x).
  { split; [repeat constructor; intros []|]. split; [intros [|i] [|j] L1 L2; cbn in *; lia|exists 1; split; [cbn; lia|reflexivity]]. }
  assert (S : ServerOrder x) by (repeat constructor; cbn; lia).
  assert (C : ClientFinal x) by (intros r _; destruct r as [|[|r]]; reflexivity).
  split; [exact W|]. split; [exact A|]. split; [exact B|]. split; [exact S|]. split; [exact C|].
  split; [exact (r7_of_parts x W A B S C)|cbn; lia].
Qed.

(** ** SD234: byte-level R1 of the two readers *)
Fixpoint fbe_spans (be : fbackend) (fuel off : nat) (x : bytes) : list (span * fview) :=
  match fuel with
  | 0 => []
  | S f =>
      match be x with
      | Some (v, r) => ((off, off + (length x - length r)), v) :: fbe_spans be f (off + (length x - length r)) r
      | None => []
      end
  end.

Lemma fbe_spans_stream be fuel : forall off x, map snd (fbe_spans be fuel off x) = fbe_stream be fuel x.
Proof.
  induction fuel as [|f IH]; intros off x; [reflexivity|]. cbn [fbe_spans fbe_stream].
  destruct (be x) as [[v r]|]; [cbn [map snd]; rewrite IH; reflexivity|reflexivity].
Qed.

Lemma length_app_sub (a y : bytes) : length (a ++ y) - length y = length a.
Proof. rewrite length_app. lia. Qed.

Theorem req_spans (P : qwrite -> Prop) R be fuel : forall ws off, ffaithful_on P R be -> Forall P ws ->
  exists k, k <= length ws /\
    map fst (fbe_spans be fuel off (qstream ws)) = firstn k (spans_of off (map (fun w => length (qw_bytes w)) ws)) /\
    Forall2 (sees R) (map snd (fbe_spans be fuel off (qstream ws))) (firstn k ws).
Proof.
  induction fuel as [|f IH]; intros ws off F Hws; [exists 0; repeat split; [lia|constructor]|].
  destruct ws as [|w ws].
  - exists 0. cbn [fbe_spans qstream flat_map]. destruct F as [Hn _]. rewrite Hn. repeat split; [cbn; lia|constructor].
  - inversion Hws as [|w0 ws0 Pw Pws]; subst. change (qstream (w :: ws)) with (qw_bytes w ++ qstream ws).
    cbn [fbe_spans]. pose proof (proj2 F w (qstream ws) Pw) as Fw.
    destruct (be (qw_bytes w ++ qstream ws)) as [[v r]|]; [|exists 0; repeat split; [cbn; lia|constructor]].
    destruct Fw as [Sv ->]. rewrite length_app_sub.
    destruct (IH ws (off + length (qw_bytes w)) F Pws) as (k & Lk & E & G).
    exists (S k). split; [cbn; lia|]. cbn [map fst snd spans_of firstn]. rewrite E. split; [reflexivity|].
    constructor; [exact Sv|exact G].
Qed.

Fixpoint rd_spans (rd : rreader) (eof : bool) (ms : list bytes) (off : nat) (x : bytes) : list (span * (nat * bytes)) :=
  match ms with
  | [] => []
  | m :: ms' =>
      match rd eof m x with
      | Some (c, b, r, k) =>
          ((off, off + (length x - length r)), (c, b)) :: (if k then rd_spans rd eof ms' (off + (length x - length r)) r else [])
      | None => []
      end
  end.

Theorem resp_spans rd eof : forall ws extra off, rfaithful rd -> rs_ok eof ws ->
  exists k, k <= length ws /\
    map fst (rd_spans rd eof (map rw_m ws ++ extra) off (flat_map rw_bytes ws)) =
      firstn k (spans_of off (map (fun w => length (rw_bytes w)) ws)) /\
    map snd (rd_spans rd eof (map rw_m ws ++ extra) off (flat_map rw_bytes ws)) = map rw_view (firstn k ws).
Proof.
  intros ws extra off [Hn Hf]. revert extra off. induction ws as [|w ws IH]; intros extra off Hok.
  - exists 0. cbn [map app flat_map]. destruct extra as [|m extra]; cbn [rd_spans]; [repeat split; cbn; lia|].
    rewrite Hn. repeat split; cbn; lia.
  - destruct Hok as (Hw & Hc & Hws). cbn [map app flat_map rd_spans].
    assert (Hy : rw_fr w = OClose -> eof = true /\ flat_map rw_bytes ws = []).
    { intros E. destruct (Hc E) as [-> ->]. auto. }
    pose proof (Hf w eof (flat_map rw_bytes ws) Hw Hy) as Fw.
    destruct (rd eof (rw_m w) (rw_bytes w ++ flat_map rw_bytes ws)) as [[[[c b] r] kk]|];
      [|exists 0; repeat split; cbn; lia].
    destruct Fw as [Ev ->]. rewrite length_app_sub. destruct kk.
    + destruct (IH extra (off + length (rw_bytes w)) Hws) as (k & Lk & E1 & E2).
      exists (S k). split; [cbn; lia|]. cbn [map fst snd spans_of firstn]. rewrite E1, E2, Ev. split; reflexivity.
    + exists 1. split; [cbn; lia|]. cbn. rewrite Ev. split; reflexivity.
Qed.

Lemma qw_bytes_pos w : 0 < length (qw_bytes w).
Proof. unfold qw_bytes, qser. rewrite length_app. cbn [length]. lia. Qed.

Lemma rw_bytes_pos w : 0 < length (rw_bytes w).
Proof. unfold rw_bytes, oser. rewrite length_app. cbn [length]. lia. Qed.

Lemma spans_pos {X} (f : X -> nat) l : (forall a, 0 < f a) -> Forall (fun n => 0 < n) (map f l).
Proof. intros H. apply Forall_map, Forall_forall. intros a _. apply H. Qed.

(** ** SD238-SD240: the byte-level run *)
Definition meth (v : fview) : bytes := fst (fst (fst v)).

Definition answers_f (eof : bool) (serve : fview -> rwrite) : Prop :=
  forall v, rw_ok (serve v) /\ rw_m (serve v) = meth v /\ (rw_fr (serve v) = OClose -> eof = true).

Record h1run := H1Run { h_q : Profile; h_fuel : nat; h_ws : list qwrite; h_serve : fview -> rwrite; h_rd : rreader; h_eof : bool }.

Definition H1Exec (u : h1run) : Prop := Forall qw_ok_ctl (h_ws u) /\ rfaithful (h_rd u) /\ answers_f (h_eof u) (h_serve u).

Definition sreads (u : h1run) : list (span * fview) := fbe_spans (fbe_spec (h_q u)) (h_fuel u) 0 (qstream (h_ws u)).
Definition swrites (u : h1run) : list rwrite := upto_close (map (fun s => h_serve u (snd s)) (sreads u)).
Definition creads (u : h1run) : list (span * (nat * bytes)) :=
  rd_spans (h_rd u) (h_eof u) (map qw_m (h_ws u)) 0 (flat_map rw_bytes (swrites u)).

(** The back end answers its reads one after another: write [r] is produced for read [r]. *)
Definition h1x (u : h1run) : jexec :=
  JExec (spans_of 0 (map (fun w => length (qw_bytes w)) (h_ws u))) (map fst (sreads u))
    (seq 0 (length (swrites u))) (map (fun w => 200 <=? rw_code w) (swrites u))
    (spans_of 0 (map (fun w => length (rw_bytes w)) (swrites u)))
    (map fst (creads u)) (map (fun c => 200 <=? fst (snd c)) (creads u)).

Lemma sees_meth R : forall vs ws, Forall2 (sees R) vs ws -> map meth vs = map qw_m ws.
Proof.
  induction 1 as [|v w vs ws S _ IH]; [reflexivity|]. cbn [map]. rewrite IH. f_equal.
  destruct v as [[[m t] fs] b]. destruct S as (-> & _). reflexivity.
Qed.

Lemma serves_seq m : forall l k, Forall (fun w => 200 <= rw_code w) l -> k + length l <= m ->
  Serves m k (seq k (length l)) (map (fun w => 200 <=? rw_code w) l).
Proof.
  induction l as [|w l IH]; intros k F L; [constructor|]. inversion F; subst. cbn [length seq map].
  replace (200 <=? rw_code w) with true by (symmetry; apply Nat.leb_le; assumption).
  constructor; [cbn in L; lia|]. apply IH; [assumption|cbn in L; lia].
Qed.

Lemma rs_ok_codes eof : forall ws, rs_ok eof ws -> Forall (fun w => 200 <= rw_code w) ws.
Proof.
  induction ws as [|w ws IH]; intros H; [constructor|]. destruct H as ((_ & _ & [Hc _] & _) & _ & H).
  constructor; [exact Hc|exact (IH H)].
Qed.

Theorem h1_transport u : H1Exec u ->
  WF (h1x u) /\ R1req (h1x u) /\ R1resp (h1x u) /\ ServerOrder (h1x u) /\ ClientFinal (h1x u) /\ R7j (h1x u).
Proof.
  intros (Hws & Hrd & Hs).
  destruct (req_spans qw_ok_ctl fs_sim (fbe_spec (h_q u)) (h_fuel u) (h_ws u) 0 (ffaithful_spec _) Hws) as (k & Lk & Er & Gr).
  fold (sreads u) in Er, Gr. pose proof (Forall2_length Gr) as Lr. rewrite length_map, length_firstn in Lr.
  destruct (upto_close_firstn (map (fun s => h_serve u (snd s)) (sreads u))) as [n En].
  assert (Ew : swrites u = firstn n (map (fun s => h_serve u (snd s)) (sreads u))) by exact En.
  assert (La : length (swrites u) = Nat.min n k) by (rewrite Ew, length_firstn, length_map, Lr; lia).
  assert (Hok : rs_ok (h_eof u) (swrites u)).
  { unfold swrites. apply upto_close_ok. apply Forall_map, Forall_forall. intros s _. destruct (Hs (snd s)) as (H1 & _ & H3). auto. }
  assert (Em : map rw_m (swrites u) = map qw_m (firstn (length (swrites u)) (h_ws u))).
  { assert (E0 : map rw_m (swrites u) = firstn n (map meth (map snd (sreads u)))).
    { rewrite Ew, !firstn_map, !map_map. apply map_ext. intros s. exact (proj1 (proj2 (Hs (snd s)))). }
    rewrite E0, (sees_meth _ _ _ Gr), firstn_map, firstn_firstn, La. reflexivity. }
  assert (Ems : map qw_m (h_ws u) = map rw_m (swrites u) ++ map qw_m (skipn (length (swrites u)) (h_ws u))).
  { rewrite Em, <- map_app, firstn_skipn. reflexivity. }
  destruct (resp_spans (h_rd u) (h_eof u) (swrites u) (map qw_m (skipn (length (swrites u)) (h_ws u))) 0 Hrd Hok)
    as (k2 & Lk2 & E1 & E2).
  rewrite <- Ems in E1, E2. fold (creads u) in E1, E2.
  assert (Lcr : length (creads u) <= k2) by (rewrite <- (length_map snd), E2, length_map, length_firstn; lia).
  assert (W : WF (h1x u)).
  { split; [|split]; cbn [h1x x_sw x_prod x_fin x_cfin x_cr]; rewrite ?length_spans_of, ?length_map, ?length_seq; reflexivity. }
  assert (A : R1req (h1x u)).
  { split; [apply spans_of_nodup, spans_pos, qw_bytes_pos|]. split; [apply spans_of_excl|].
    exists k. split; [cbn [h1x x_cw]; rewrite length_spans_of, length_map; exact Lk|exact Er]. }
  assert (B : R1resp (h1x u)).
  { split; [apply spans_of_nodup, spans_pos, rw_bytes_pos|]. split; [apply spans_of_excl|].
    exists k2. split; [cbn [h1x x_sw]; rewrite length_spans_of, length_map; exact Lk2|exact E1]. }
  assert (S : ServerOrder (h1x u)).
  { unfold ServerOrder. cbn [h1x x_sr x_prod x_fin]. rewrite length_map. apply serves_seq; [exact (rs_ok_codes _ _ Hok)|].
    rewrite La, Lr. lia. }
  assert (Ecf : map (fun c => 200 <=? fst (snd c)) (creads u) = firstn k2 (map (fun w => 200 <=? rw_code w) (swrites u))).
  { transitivity (map (fun p => 200 <=? fst p) (map snd (creads u))); [rewrite map_map; reflexivity|].
    rewrite E2, map_map, firstn_map. reflexivity. }
  assert (C : ClientFinal (h1x u)).
  { intros r Lrr. cbn [h1x x_cfin x_fin x_cr] in *. rewrite length_map in Lrr. rewrite Ecf, nth_firstn.
    destruct (Nat.ltb_spec r k2); [reflexivity|lia]. }
  split; [exact W|]. split; [exact A|]. split; [exact B|]. split; [exact S|]. split; [exact C|].
  exact (r7_of_parts _ W A B S C).
Qed.

(** ** SD238-SD239: the first joint property, on the same run *)
Section Integrity.
  Context {Q : Type}.
  Variables (g : Q -> nat -> fview -> Prop) (d : Q -> nat -> ha -> Prop) (rn : Q -> nat -> Prop).

  (** The hop from the front end's writes to the back end's reads is a wire: the identity step. *)
  Definition P1 : @HISem.policy fview ha (list bytes) Q := hpol hid g d rn.
  Definition hxe (u : h1run) (chk : nat -> nat -> fview -> Q -> Prop) : @HISem.exec fview Q := hx (h_q u) (h_fuel u) (h_ws u) chk.

  Lemma same_reading u : map snd (sreads u) = back (h_q u) (h_fuel u) (h_ws u).
  Proof. apply fbe_spans_stream. Qed.

  Definition H1Integrity (u : h1run) (chk : nat -> nat -> fview -> Q -> Prop) : Prop :=
    Admissible (fun _ => Wire) P1 /\ R1req (h1x u) /\ R1resp (h1x u) /\
    HISem.R3plus_live P1 (hxe u chk) /\ (forall q, HISem.Gated P1 (hxe u chk) q 0) /\ R7j (h1x u).

  Lemma wire_admissible : Admissible (fun _ => Wire) P1.
  Proof. split; [intros k _ x a _; reflexivity|intros k x _ []]. Qed.

  (** SD240 *)
  Theorem h1_integrity u chk : H1Exec u ->
    H1Integrity u chk <-> HISem.R3int P1 (hxe u chk) /\ forall q, HISem.Gated P1 (hxe u chk) q 0.
  Proof.
    intros X. destruct (h1_transport u X) as (_ & A & B & _ & _ & R7). split.
    - intros (_ & _ & _ & (_ & _ & I & _) & G & _). auto.
    - intros (I & G). split; [exact wire_admissible|]. split; [exact A|]. split; [exact B|].
      split; [|split; [exact G|exact R7]].
      destruct (twohop_r3plus (h_q u) (h_fuel u) (h_ws u) g d rn chk (proj1 X) I) as (F & R).
      split; [exact F|exact (HISem.strict_live _ _ R)].
  Qed.

  (** A front end that leaves unchecked one request the back end reads. *)
  Theorem ungated_read u chk q i : i < length (back (h_q u) (h_fuel u) (h_ws u)) ->
    (forall v, ~ chk 0 i v q) -> ~ HISem.Gated P1 (hxe u chk) q 0.
  Proof.
    intros L N G. destruct (G i 1 i ltac:(lia)) as (v & C); [|exact (N v C)].
    apply (HISem.anc_step _ _ 0 i 0 i i); [constructor|cbn; lia|exact L|reflexivity].
  Qed.

  Corollary h1_integrity_fails u chk q i : H1Exec u -> i < length (back (h_q u) (h_fuel u) (h_ws u)) ->
    (forall v, ~ chk 0 i v q) -> ~ H1Integrity u chk.
  Proof. intros X L N H. apply (proj1 (h1_integrity u chk X)) in H as [_ G]. exact (ungated_read u chk q i L N (G q)). Qed.
End Integrity.

(** The domain is not empty of readers: every RFC response profile is one. *)
Lemma h1exec_rfc q fuel ws serve rp eof : Forall qw_ok_ctl ws -> answers_f eof serve -> H1Exec (H1Run q fuel ws serve (rd_spec rp) eof).
Proof. intros H S. split; [exact H|]. split; [apply rfaithful_spec|exact S]. Qed.
