(** * HS660: a single request that both ends really encode and decode

    HS657 and HS658 built their executions at the frame layer: the blocks
    of HS657 do not even parse (HS-F316), and those of HS658 parse but do
    not decode to the fields the writer declares (HS-F319).  The review
    made a compliant execution the acceptance condition of this round, so
    this file builds one.

    The client sets a capacity of 128 on its encoder stream and inserts
    [:authority: a] and [:path: //] with name references into the static
    table; its request block names those two insertions and the static
    entries for [:method: GET] and [:scheme: https], so the block decodes
    to exactly [HFH3Examples.query].  The server reads the frame before
    the insertions, so its section *waits* - this is the blocking of
    RFC 9204 - and is delivered once it has read the encoder stream.  It
    then owes a Section Acknowledgement and writes it on its own decoder
    stream.  The response goes the same way with one insertion
    ([content-length: 2]) and the static entry for [:status: 200], so it
    decodes to [HFH3Examples.answer].

    Both ends also write their SETTINGS on a control stream of their own
    and read the peer's, so the capacity each uses as an encoder is the
    one the other announced as a decoder (RFC 9204 section 3.2.3), the
    number of streams each may block is the one the other allowed
    (SETTINGS_QPACK_BLOCKED_STREAMS, default zero, RFC 9204 sections 5 and
    2.1.2 - HS-F332), and neither has a second control stream (RFC 9114
    section 6.2.1).
    - [fit_is_a_run]: this is a run of the transport;
    - [fit_writes_client], [fit_reads_server], [fit_writes_server],
      [fit_reads_client]: each end plays both of its parts
      ([HFXH3Plays.Out], [HFXH3Plays.In_]) with capacity [128];
    - [request_block_decodes], [response_block_decodes],
      [fit_blocks_then_delivers], [fit_acknowledges]: the blocks parse,
      the request's section waits and is then decoded to the declared
      fields, and each delivery's acknowledgement is written;
    - [fit_announces_client], [fit_adopts_server], [fit_announces_server],
      [fit_adopts_client], [fit_one_control_client],
      [fit_one_control_server], [fit_final]: the other duties of
      [HFXConform.H3Conforms];
    - [fit_says_both_client], [fit_takes_both_server] and the two like
      them: both ends announce and adopt the capacity *and* the budget
      ([HFXBudget.AnnouncesBoth], [HFXBudget.AdoptsBoth]).
      [HFXConform.H3Conforms] leaves the budget existential, which lets an
      execution block a stream the peer never allowed (HS-F332; HF closed
      that gap as [HFXBudget.H3Budgeted], HS-F333);
    - [fit_early_writes_server], [fit_early_writes_client],
      [fit_early_server], [fit_early_client]: until an end has read the
      peer's SETTINGS it writes as an encoder under both defaults
      ([HFXBudget.EarlyStatic]), which holds here because each end has
      written nothing but its own control stream by then.  With those,
      [fit_client_conforms] and [fit_server_conforms] give
      [HFXBudget.H3Budgeted] for the two ends;
    - [H3Fit]: the execution domain of this round.  It is HS659's
      [HSH3Same.H3Both] with [HFXH3Plays.CountWindow] *removed* and the
      two ends' [H3Budgeted] put in its place (HS-F327), so the capacities
      and the budgets of the two directions meet as the SETTINGS have them
      meet;
    - [fit_consistent_both]: on it, both directions read every field
      section as its writer meant it, and [fit_window] shows the count
      window follows rather than being assumed;
    - [fit_origin_server], [fit_origin_client]: a delivered section was
      written, with those fields, in the execution *before* the delivery
      (HS-F329);
    - [fit_is_a_pair], [fit_compliant_exchange]: the domain is not empty,
      and the execution in it is a whole HTTP exchange - one request, one
      response, both carried whole, both ends conforming at the unit,
      frame, QPACK and message layers (HS-F328).

    What this does not say.  Conformance here is conformance to the
    formal model's duties: the two RFCs say more than [H3Budgeted] does,
    so this is not a claim that the execution is RFC-compliant in every
    respect.  0-RTT is not covered, there as here.
    One request on one stream: the concurrent, reverse-order witness of
    HS658 is not yet QPACK-conforming, and nothing here says a field
    section is delivered at most once on a stream position (HS-F331),
    which needs the queue of [HFXH3Plays.In_]'s [i_src] to be kept in
    order.  [fit_blocks_then_delivers] states the decoder's tables as
    terms beside the event numbers rather than deriving them from the
    reading run (HS-F334).  Why the server wrote this response for this
    request is still outside [XRun] (F311, F312), so Safe, Viol and Gap
    stay OPEN on the domain. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXBudget HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Same.
From FvHttp Require XH3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The pieces *)

Definition qblk : bytes := [x03; x00; xd1; xd7; x81; x80].
Definition rblk : bytes := [x02; x00; xd9; x80].
Definition qhead : bytes := [x01; x06] ++ qblk.
Definition rhead : bytes := [x01; x04] ++ rblk.
Definition da : bytes := [x00; x01] ++ B "a".
Definition db : bytes := [x00; x01] ++ B "b".

Definition i_auth := WithName true 0 [x61].
Definition i_path := WithName true 1 [x2f; x2f].
Definition i_len := WithName true 4 [x32].
Definition b_auth : bytes := [xc0; x01; x61].
Definition b_path : bytes := [xc1; x02; x2f; x2f].
Definition b_len : bytes := [xc4; x01; x32].
Definition b_cap : bytes := [x3f; x61].

(** The SETTINGS each end writes on its control stream: identifier 1,
    SETTINGS_QPACK_MAX_TABLE_CAPACITY, with the value 128 as a two-octet
    variable-length integer, and identifier 7,
    SETTINGS_QPACK_BLOCKED_STREAMS, with the value 1 (RFC 9204 section 5).
    The second one is not decoration: its default is zero, an encoder must
    never block more streams than the decoder allowed, and this execution
    blocks one on purpose (HS-F332). *)
Definition s_pairs : settings_list := [(1, 128); (7, 1)].
Definition s_pl : bytes := [x01; x40; x80; x07; x01].
Definition s_frame : bytes := [x04; x05] ++ s_pl.

Definition qsec : section := SectionData 0 2 2 [Indexed (Static 17); Indexed (Static 23); Indexed (Before 1); Indexed (Before 0)].
Definition rsec : section := SectionData 0 1 1 [Indexed (Static 25); Indexed (Before 0)].

Definition step_table (t : table) (c : instruction) : table :=
  match apply_instruction t c with Some t' => t' | None => t end.
Definition cap128 := resize (start 128) 128.
Definition tA := step_table cap128 i_auth.
Definition tAP := step_table tA i_path.
Definition tL := step_table cap128 i_len.

(** ** The execution *)

(** The execution is cut at the two moments an end finishes reading the
    peer's SETTINGS, because that is where [HFXBudget.EarlyStatic] is
    settled: before it, an end writes as an encoder under both defaults. *)
Definition fit_hello : list xev :=
  [ XSay AtClient 10 [x00] (UType 0) None
  ; XSay AtClient 10 s_frame (UFrame (FSettings s_pairs)) None
  ; XSay AtServer 11 [x00] (UType 0) None
  ; XSay AtServer 11 s_frame (UFrame (FSettings s_pairs)) None
  ; XArrive AtClient 10 8
  ; XRead AtServer 10 [x00] (UType 0) ].
Definition hear_q : xev := XRead AtServer 10 s_frame (UFrame (FSettings s_pairs)).
Definition fit_mid : list xev :=
  [ XArrive AtServer 11 8
  ; XRead AtClient 11 [x00] (UType 0) ].
Definition hear_a : xev := XRead AtClient 11 s_frame (UFrame (FSettings s_pairs)).

Definition fit_body : list xev :=
  [ XSay AtClient 2 [x02] (UType 2) None
  ; XSay AtClient 2 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtClient 2 b_auth (UIns i_auth) None
  ; XSay AtClient 2 b_path (UIns i_path) None
  ; XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query)
  ; XFin AtClient 0
  ; XSay AtClient 6 [x03] (UType 3) None
  ; XArrive AtClient 0 8
  ; XRead AtServer 0 qhead (UFrame (FHeaders qblk))
  ; XArrive AtClient 2 10
  ; XRead AtServer 2 [x02] (UType 2)
  ; XRead AtServer 2 b_cap (UIns (SetCapacity 128))
  ; XRead AtServer 2 b_auth (UIns i_auth)
  ; XRead AtServer 2 b_path (UIns i_path)
  ; XDec AtServer (Deliver qsec query (Some (Ack 0))) 0
  ; XSay AtServer 7 [x03] (UType 3) None
  ; XSay AtServer 7 [x80] (UFeed (Ack 0)) None
  ; XSay AtServer 3 [x02] (UType 2) None
  ; XSay AtServer 3 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtServer 3 b_len (UIns i_len) None
  ; XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer)
  ; XSay AtServer 0 da (UFrame (FData (B "a"))) None
  ; XSay AtServer 0 db (UFrame (FData (B "b"))) None
  ; XFin AtServer 0
  ; XArrive AtServer 7 2
  ; XRead AtClient 7 [x03] (UType 3)
  ; XRead AtClient 7 [x80] (UFeed (Ack 0))
  ; XArrive AtServer 3 6
  ; XRead AtClient 3 [x02] (UType 2)
  ; XRead AtClient 3 b_cap (UIns (SetCapacity 128))
  ; XRead AtClient 3 b_len (UIns i_len)
  ; XArrive AtServer 0 12
  ; XRead AtClient 0 rhead (UFrame (FHeaders rblk))
  ; XRead AtClient 0 da (UFrame (FData (B "a")))
  ; XRead AtClient 0 db (UFrame (FData (B "b")))
  ; XDec AtClient (Deliver rsec answer (Some (Ack 0))) 0
  ; XSay AtClient 6 [x80] (UFeed (Ack 0)) None
  ; XArrive AtClient 6 2
  ; XRead AtServer 6 [x03] (UType 3)
  ; XRead AtServer 6 [x80] (UFeed (Ack 0)) ].

Definition fit_events : list xev :=
  [ XSay AtClient 10 [x00] (UType 0) None
  ; XSay AtClient 10 s_frame (UFrame (FSettings s_pairs)) None
  ; XSay AtServer 11 [x00] (UType 0) None
  ; XSay AtServer 11 s_frame (UFrame (FSettings s_pairs)) None
  ; XArrive AtClient 10 8
  ; XRead AtServer 10 [x00] (UType 0)
  ; XRead AtServer 10 s_frame (UFrame (FSettings s_pairs))
  ; XArrive AtServer 11 8
  ; XRead AtClient 11 [x00] (UType 0)
  ; XRead AtClient 11 s_frame (UFrame (FSettings s_pairs))
  ; XSay AtClient 2 [x02] (UType 2) None
  ; XSay AtClient 2 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtClient 2 b_auth (UIns i_auth) None
  ; XSay AtClient 2 b_path (UIns i_path) None
  ; XSay AtClient 0 qhead (UFrame (FHeaders qblk)) (Some query)
  ; XFin AtClient 0
  ; XSay AtClient 6 [x03] (UType 3) None
  ; XArrive AtClient 0 8
  ; XRead AtServer 0 qhead (UFrame (FHeaders qblk))
  ; XArrive AtClient 2 10
  ; XRead AtServer 2 [x02] (UType 2)
  ; XRead AtServer 2 b_cap (UIns (SetCapacity 128))
  ; XRead AtServer 2 b_auth (UIns i_auth)
  ; XRead AtServer 2 b_path (UIns i_path)
  ; XDec AtServer (Deliver qsec query (Some (Ack 0))) 0
  ; XSay AtServer 7 [x03] (UType 3) None
  ; XSay AtServer 7 [x80] (UFeed (Ack 0)) None
  ; XSay AtServer 3 [x02] (UType 2) None
  ; XSay AtServer 3 b_cap (UIns (SetCapacity 128)) None
  ; XSay AtServer 3 b_len (UIns i_len) None
  ; XSay AtServer 0 rhead (UFrame (FHeaders rblk)) (Some answer)
  ; XSay AtServer 0 da (UFrame (FData (B "a"))) None
  ; XSay AtServer 0 db (UFrame (FData (B "b"))) None
  ; XFin AtServer 0
  ; XArrive AtServer 7 2
  ; XRead AtClient 7 [x03] (UType 3)
  ; XRead AtClient 7 [x80] (UFeed (Ack 0))
  ; XArrive AtServer 3 6
  ; XRead AtClient 3 [x02] (UType 2)
  ; XRead AtClient 3 b_cap (UIns (SetCapacity 128))
  ; XRead AtClient 3 b_len (UIns i_len)
  ; XArrive AtServer 0 12
  ; XRead AtClient 0 rhead (UFrame (FHeaders rblk))
  ; XRead AtClient 0 da (UFrame (FData (B "a")))
  ; XRead AtClient 0 db (UFrame (FData (B "b")))
  ; XDec AtClient (Deliver rsec answer (Some (Ack 0))) 0
  ; XSay AtClient 6 [x80] (UFeed (Ack 0)) None
  ; XArrive AtClient 6 2
  ; XRead AtServer 6 [x03] (UType 3)
  ; XRead AtServer 6 [x80] (UFeed (Ack 0)) ].
Definition fit_t : list xev := snocs [] fit_events.

(** The two prefixes: what each end has written by the time it has read
    the peer's SETTINGS. *)
Definition early_s_t : list xev := snocs [] fit_hello.
Definition early_c_events : list xev :=
  [ XSay AtClient 10 [x00] (UType 0) None
  ; XSay AtClient 10 s_frame (UFrame (FSettings s_pairs)) None
  ; XSay AtServer 11 [x00] (UType 0) None
  ; XSay AtServer 11 s_frame (UFrame (FSettings s_pairs)) None
  ; XArrive AtClient 10 8
  ; XRead AtServer 10 [x00] (UType 0)
  ; XRead AtServer 10 s_frame (UFrame (FSettings s_pairs))
  ; XArrive AtServer 11 8
  ; XRead AtClient 11 [x00] (UType 0) ].
Definition early_c_t : list xev := snocs [] early_c_events.

Theorem fit_is_a_run : exists s, XRun fit_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

(** ** The blocks parse, wait, and decode to the declared fields *)

Theorem request_block_decodes :
  HFQpackWire.parse_section unlimited (start 128) 0 qblk = Some qsec
  /\ decode_section (start 128) false qsec = Wait
  /\ decode_section tAP false qsec = Decoded query.
Proof. split; [vm_compute; reflexivity|]. split; vm_compute; reflexivity. Qed.

Theorem response_block_decodes :
  HFQpackWire.parse_section unlimited tL 0 rblk = Some rsec
  /\ decode_section tL false rsec = Decoded answer.
Proof. split; vm_compute; reflexivity. Qed.

(** ** Each end plays both of its parts

    The two ends write and read by HF's rules, each with the largest table
    capacity [128] it announced and room for one blocked stream.  The
    tactics are [HFXH3JointEx]'s: each step is taken by the rule its event
    asks for and the state after it is computed. *)

(** The tactics of [HFXH3JointEx] take each step by the rule its event asks
    for.  They prove a rule's side condition on the lane already taken by
    computing it, which is enough when the end has not taken that lane yet.
    Here each end writes and reads both an encoder and a decoder stream, so
    one of the two conditions on each is vacuous instead: its premise is
    false, because a decoder stream's type is not an encoder's.  [side]
    proves both kinds. *)
Ltac side := intros Hs; first [vm_compute in Hs; discriminate Hs | comp].

Ltac fow := lazymatch goal with
  | |- Out _ _ _ _ _ [] _ => apply Ou_here
  | |- Out _ _ _ _ _ _ _ => eapply out_eq; [fos|comp]
  end
with fos := lazymatch goal with
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UType _) _]) _ => eapply Ou_type; [fow|comp|side]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UIns _) _]) _ => eapply Ou_ins; [fow|comp|comp|upd]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFrame (FHeaders _)) _]) _ =>
      eapply Ou_head; [fow|comp|comp|comp|split; [comp|split; [comp|split; [vlia|reflexivity]]]]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFrame _) _]) _ => eapply Ou_frame; [fow|comp|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFeed _) _]) _ => eapply Ou_feed; [fow|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UType _)]) _ => eapply Ou_rtype; [fow|comp|side]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFeed _)]) _ => eapply Ou_rfeed; [fow|comp|comp|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XRead ?w _ _ _]) _ => eapply Ou_rother; [fow|comp|comp]
  | |- Out _ _ _ _ ?w (_ ++ [XDec ?w _ _]) _ => eapply Ou_dec; fow
  | |- Out _ _ _ _ _ (_ ++ [_]) _ => eapply Ou_else; [fow|comp]
  end.

Ltac fir := lazymatch goal with
  | |- In_ _ _ _ _ _ [] _ => apply In_here
  | |- In_ _ _ _ _ _ _ _ => eapply in_eq; [fis|comp]
  end
with fis := lazymatch goal with
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UType _)]) _ => eapply In_rtype; [fir|comp|side]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UIns _)]) _ => eapply In_rins; [fir|comp|comp|eapply decoder_update; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFrame (FHeaders _))]) _ =>
      eapply In_rhead; [fir|comp|comp|comp|eapply begin_section; comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFrame _)]) _ => eapply In_rframe; [fir|comp|comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XRead ?w _ _ (UFeed _)]) _ => eapply In_rfeed; [fir|comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XDec ?w (Deliver ?sc ?fs _) _]) _ => eapply In_deliver; [fir|comp|eapply (deliver _ sc _ fs false); comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XDec ?w (Abandon _ _) _]) _ => eapply In_abandon; [fir|apply abandon; left; reflexivity]
  | |- In_ _ _ _ _ ?w (_ ++ [XDec ?w (Notify _) _]) _ => eapply In_notify; [fir|apply notify; vlia]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UType _) _]) _ => eapply In_stype; [fir|comp|side]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ (UFeed _) _]) _ => eapply In_sfeed; [fir|comp|comp|comp]
  | |- In_ _ _ _ _ ?w (_ ++ [XSay ?w _ _ _ _]) _ => eapply In_sother; [fir|comp|comp]
  | |- In_ _ _ _ _ _ (_ ++ [_]) _ => eapply In_else; [fir|comp]
  end.

Theorem fit_writes_client : exists o, Out unlimited unlimited 128 1 AtClient fit_t o.
Proof. eexists. cbv beta iota fix delta [fit_t snocs fit_events]. fow. Qed.

Theorem fit_reads_server : exists i, In_ unlimited unlimited 128 1 AtServer fit_t i.
Proof. eexists. cbv beta iota fix delta [fit_t snocs fit_events]. fir. Qed.

Theorem fit_writes_server : exists o, Out unlimited unlimited 128 1 AtServer fit_t o.
Proof. eexists. cbv beta iota fix delta [fit_t snocs fit_events]. fow. Qed.

Theorem fit_reads_client : exists i, In_ unlimited unlimited 128 1 AtClient fit_t i.
Proof. eexists. cbv beta iota fix delta [fit_t snocs fit_events]. fir. Qed.

(** ** The duties that are not about one lane *)

Lemma in_range_small n : n < 16 -> in_range n.
Proof. intros H. unfold in_range. change (2 ^ 62)%Z with 4611686018427387904%Z. lia. Qed.

Lemma fit_ids : forall i, In i (sids fit_t) -> in_range i.
Proof. intros i I. vm_compute in I. repeat (destruct I as [<-|I]; [apply in_range_small; lia|]). destruct I. Qed.

(** No stream is given up here, so the duty of [HFXH3Joint.Final] - once a
    reader has abandoned a stream it reads no field section on it - is kept
    by both ends for want of an occasion. *)
Definition is_abandon (e : xev) : bool := match e with XDec _ (Abandon _ _) _ => true | _ => false end.

Lemma fit_no_abandon : existsb is_abandon fit_t = false.
Proof. vm_compute. reflexivity. Qed.

Theorem fit_final r : Final r fit_t.
Proof.
  intros t1 t2 id f j txt blk E. exfalso.
  assert (I : In (XDec r (Abandon id f) j) fit_t) by (rewrite E; apply in_elt).
  pose proof fit_no_abandon as N.
  rewrite (proj2 (existsb_exists is_abandon fit_t)
    (ex_intro _ (XDec r (Abandon id f) j) (conj I eq_refl))) in N.
  discriminate N.
Qed.

(** Each end writes its SETTINGS on one control stream: the client on 10,
    the server on 11, and on no other. *)
Theorem fit_one_control_client : OneControl AtClient fit_t.
Proof.
  assert (K : forall s x rest, said AtClient s fit_t = (x, UType 0) :: rest -> s = 10).
  { intros s x rest E. do 12 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

Theorem fit_one_control_server : OneControl AtServer fit_t.
Proof.
  assert (K : forall s x rest, said AtServer s fit_t = (x, UType 0) :: rest -> s = 11).
  { intros s x rest E. do 13 (destruct s as [|s]; [vm_compute in E; first [discriminate E|reflexivity]|]).
    vm_compute in E. discriminate E. }
  intros s1 s2 (x1 & r1 & E1) (x2 & r2 & E2). rewrite (K _ _ _ E1), (K _ _ _ E2). reflexivity.
Qed.

(** ** The capacity is the one the peer announced *)

Definition fit_view : parameters :=
  fun i => if i =? 1 then Some 128 else if i =? 7 then Some 1 else default_value i.

Lemma fit_settings_sent : send_settings s_pairs True.
Proof.
  split; [repeat constructor; cbn; intuition discriminate|].
  split; [intros i x [E|[E|[]]]; injection E as <- <-; intros [H|[H|[H|[H|[]]]]]; discriminate H
         |right; exact I].
Qed.

Lemma fit_settings_applied : process_settings (fun _ => False) default_value s_pairs (Applied fit_view).
Proof.
  apply install.
  - intros i x [E|[E|[]]]; injection E as <- <-; intros [H|[H|[H|[H|[]]]]]; discriminate H.
  - intros i. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]]; cbn.
    + split; intros; reflexivity.
    + split; [intros _; left; reflexivity|intros M; exfalso; apply M; left; left; reflexivity].
    + split; intros; reflexivity.
    + split; intros; reflexivity.
    + split; intros; reflexivity.
    + split; intros; reflexivity.
    + split; intros; reflexivity.
    + split; [intros _; left; reflexivity
             |intros M; exfalso; apply M; left; right; right; left; reflexivity].
    + split; intros; reflexivity.
Qed.

Theorem fit_announces_client : Announces AtClient 10 fit_t 128.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|left; reflexivity].
Qed.

Theorem fit_announces_server : Announces AtServer 11 fit_t 128.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|left; reflexivity].
Qed.

Theorem fit_adopts_client : Adopts AtClient 11 fit_t 128.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|reflexivity].
Qed.

Theorem fit_adopts_server : Adopts AtServer 10 fit_t 128.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|reflexivity].
Qed.

(** ** The blocked-stream budget (HS-F332, HS-F333)

    [HFXConform.H3Conforms] ties the dynamic table capacity to the
    SETTINGS, but the blocked-stream budget of [HFXH3Plays.Out] and
    [HFXH3Plays.In_] is existential there: nothing in it says that the
    number of streams an encoder may block is the number the peer allowed.
    RFC 9204 section 5 gives SETTINGS_QPACK_BLOCKED_STREAMS the default
    zero and section 2.1.2 holds the encoder to it, so an execution that
    blocks a stream without that setting is not a conforming one.  Until
    HF closes the gap in its own interface (HS-F333, registered for HF),
    the budget is tied down here, in HS's own domain, with the same shape
    [HFXH3Cap] uses for the capacity. *)

Theorem fit_says_both_client : AnnouncesBoth AtClient 10 fit_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem fit_says_both_server : AnnouncesBoth AtServer 11 fit_t 128 1.
Proof.
  exists s_pairs, True. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_sent|]. split; left; reflexivity.
Qed.

Theorem fit_takes_both_client : AdoptsBoth AtClient 11 fit_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

Theorem fit_takes_both_server : AdoptsBoth AtServer 10 fit_t 128 1.
Proof.
  exists s_pairs, (fun _ => False), fit_view. split; [exists [x00], s_frame; split; vm_compute; reflexivity|].
  split; [exact fit_settings_applied|]. split; reflexivity.
Qed.

(** ** Nothing dynamic before the peer's SETTINGS (HFXBudget.EarlyStatic)

    An end that has not read the peer's SETTINGS must write as an encoder
    under both defaults - capacity zero and no blocked stream - so that it
    cannot risk a budget it was never granted.  Here each end has written
    nothing but its own control stream by then, so the prefix is a run of
    the writing part with both limits zero, and [HFXBudget.early_until]
    carries that to every earlier prefix. *)

Theorem fit_early_writes_server : exists o, Out unlimited unlimited 0 0 AtServer early_s_t o.
Proof. eexists. cbv beta iota fix delta [early_s_t snocs fit_hello]. fow. Qed.

Theorem fit_early_writes_client : exists o, Out unlimited unlimited 0 0 AtClient early_c_t o.
Proof. eexists. cbv beta iota fix delta [early_c_t snocs early_c_events]. fow. Qed.

Theorem fit_early_server : EarlyStatic AtServer fit_t.
Proof.
  destruct fit_early_writes_server as (o & O).
  assert (E : fit_t = early_s_t ++ hear_q :: (fit_mid ++ hear_a :: fit_body)) by reflexivity.
  rewrite E. refine (early_until AtServer early_s_t hear_q _ unlimited unlimited o 10 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

Theorem fit_early_client : EarlyStatic AtClient fit_t.
Proof.
  destruct fit_early_writes_client as (o & O).
  assert (E : fit_t = early_c_t ++ hear_a :: fit_body) by reflexivity.
  rewrite E. refine (early_until AtClient early_c_t hear_a _ unlimited unlimited o 11 s_pairs O _).
  exists [x00], s_frame. split; vm_compute; reflexivity.
Qed.

(** ** Each end conforms on its own *)

Theorem fit_client_conforms : H3Budgeted AtClient fit_t 128 1 128 1.
Proof.
  split; [destruct fit_writes_client as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct fit_reads_client as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (fit_final AtClient)|]. split; [exact fit_one_control_client|].
  split; [exists 10; exact fit_says_both_client|].
  split; [exists 11; exact fit_takes_both_client|exact fit_early_client].
Qed.

Theorem fit_server_conforms : H3Budgeted AtServer fit_t 128 1 128 1.
Proof.
  split; [destruct fit_writes_server as (o & O); exists unlimited, unlimited, o; exact O|].
  split; [destruct fit_reads_server as (i & I); exists unlimited, unlimited, i; exact I|].
  split; [exact (fit_final AtServer)|]. split; [exact fit_one_control_server|].
  split; [exists 11; exact fit_says_both_server|].
  split; [exists 10; exact fit_takes_both_server|exact fit_early_server].
Qed.

(** ** The domain, with no count window assumed (HS-F327)

    HS659's [HSH3Same.H3Both] took [HFXH3Plays.CountWindow] as a premise:
    the reader's count of insertions had to be in the window of the count
    the frame was written with.  That premise is not a duty anyone can
    read off the protocol, and the review asked for it to go.  It does go,
    because HF-X-VII derives it: [HFXH3Joint.count_window] gets it from
    the two parts of *both* directions together with [Final], and
    [HFXConform.h3_both] packs that into one statement per end.  So the
    domain below asks only that each end play its own two parts, keep
    abandoned streams abandoned, have one control stream, and announce and
    adopt the capacities - all duties of RFC 9114 and RFC 9204 - and the
    two directions' capacities meet as the protocol has them meet: what
    one end announces is what the other uses. *)

Record H3Fit (t : list xev) (s : ist) (c b d e : nat) : Prop := MkFit {
  ft_dom : H3Dom t s;
  ft_client : H3Budgeted AtClient t c b d e;
  ft_server : H3Budgeted AtServer t d e c b }.

Theorem fit_pair_run t s c b d e : H3Fit t s c b d e -> XRun t s.
Proof. intros H. exact (d_run _ _ (ft_dom _ _ _ _ _ _ H)). Qed.

(** Both directions are interpreted consistently, with no window premise. *)
Theorem fit_consistent_both t s c b d e : H3Fit t s c b d e ->
  Consistent3 AtClient t /\ Consistent3 AtServer t.
Proof.
  intros H. exact (h3_both t s AtClient c d d c (fit_pair_run _ _ _ _ _ _ H)
    (budgeted_conforms _ _ _ _ _ _ (ft_client _ _ _ _ _ _ H))
    (budgeted_conforms _ _ _ _ _ _ (ft_server _ _ _ _ _ _ H))).
Qed.

(** And the window itself follows, for both directions. *)
Theorem fit_window t s c b d e : H3Fit t s c b d e ->
  CountWindow c AtClient t /\ CountWindow d AtServer t.
Proof.
  intros H. pose proof (fit_pair_run _ _ _ _ _ _ H) as R.
  destruct (budgeted_conforms _ _ _ _ _ _ (ft_client _ _ _ _ _ _ H))
    as ((p1 & q1 & b1 & o1 & O1) & (p2 & q2 & b2 & i2 & I2) & F1 & _).
  destruct (budgeted_conforms _ _ _ _ _ _ (ft_server _ _ _ _ _ _ H))
    as ((p3 & q3 & b3 & o3 & O3) & (p4 & q4 & b4 & i4 & I4) & F2 & _).
  split.
  - exact (count_window _ _ _ _ AtClient _ _ _ _ _ _ _ R O1 I4
      (back_of _ _ _ _ AtClient _ _ _ _ _ _ _ _ R O3 I2) F2).
  - exact (count_window _ _ _ _ AtServer _ _ _ _ _ _ _ R O3 I2
      (back_of _ _ _ _ AtServer _ _ _ _ _ _ _ _ R O1 I4) F1).
Qed.

(** ** Where a delivered field section comes from (HS-F329)

    [HSH3Same.fields_as_declared] put the writer's HEADERS frame somewhere
    in the whole execution.  Here it is in the execution *before* the
    delivery: at the moment the reader interpreted the section, the writer
    had already written that frame with those fields.  This is what
    SD-2.0 asks of a commitment made at a moment. *)

Theorem fit_origin_server t s c b d e t1 t2 sc fs f j : H3Fit t s c b d e ->
  t = t1 ++ XDec AtServer (Deliver sc fs f) j :: t2 ->
  exists txt blk, nth_error (sayings AtClient (stream sc) t1) j = Some (txt, UFrame (FHeaders blk), Some fs).
Proof.
  intros H E. exact (h3_origin t s AtClient c d d c t1 t2 sc fs f j
    (fit_pair_run _ _ _ _ _ _ H) (budgeted_conforms _ _ _ _ _ _ (ft_client _ _ _ _ _ _ H))
    (budgeted_conforms _ _ _ _ _ _ (ft_server _ _ _ _ _ _ H)) E).
Qed.

Theorem fit_origin_client t s c b d e t1 t2 sc fs f j : H3Fit t s c b d e ->
  t = t1 ++ XDec AtClient (Deliver sc fs f) j :: t2 ->
  exists txt blk, nth_error (sayings AtServer (stream sc) t1) j = Some (txt, UFrame (FHeaders blk), Some fs).
Proof.
  intros H E. exact (h3_origin t s AtServer d c c d t1 t2 sc fs f j
    (fit_pair_run _ _ _ _ _ _ H) (budgeted_conforms _ _ _ _ _ _ (ft_server _ _ _ _ _ _ H))
    (budgeted_conforms _ _ _ _ _ _ (ft_client _ _ _ _ _ _ H)) E).
Qed.

(** ** The execution is in that domain (HS-F328) *)

Theorem fit_is_a_pair : exists s, H3Fit fit_t s 128 1 128 1.
Proof.
  destruct fit_is_a_run as (s & R). exists s. constructor.
  - constructor; [exact R|exact fit_ids].
  - exact fit_client_conforms.
  - exact fit_server_conforms.
Qed.

Theorem fit_consistent : Consistent3 AtClient fit_t /\ Consistent3 AtServer fit_t.
Proof. destruct fit_is_a_pair as (s & H). exact (fit_consistent_both _ _ _ _ _ _ H). Qed.

(** The two deliveries of the execution, each with its source in the
    execution that went before it (HS-F329 on this witness). *)
Theorem fit_request_origin : exists t1 t2 txt blk,
  fit_t = t1 ++ XDec AtServer (Deliver qsec query (Some (Ack 0))) 0 :: t2
  /\ nth_error (sayings AtClient 0 t1) 0 = Some (txt, UFrame (FHeaders blk), Some query).
Proof.
  destruct fit_is_a_pair as (s & H).
  destruct (nth_error_split fit_t 24 ltac:(vm_compute; reflexivity)) as (t1 & t2 & E & _).
  destruct (fit_origin_server _ _ _ _ _ _ t1 t2 qsec query (Some (Ack 0)) 0 H E) as (txt & blk & N).
  exists t1, t2, txt, blk. split; [exact E|exact N].
Qed.

Theorem fit_response_origin : exists t1 t2 txt blk,
  fit_t = t1 ++ XDec AtClient (Deliver rsec answer (Some (Ack 0))) 0 :: t2
  /\ nth_error (sayings AtServer 0 t1) 0 = Some (txt, UFrame (FHeaders blk), Some answer).
Proof.
  destruct fit_is_a_pair as (s & H).
  destruct (nth_error_split fit_t 45 ltac:(vm_compute; reflexivity)) as (t1 & t2 & E & _).
  destruct (fit_origin_client _ _ _ _ _ _ t1 t2 rsec answer (Some (Ack 0)) 0 H E) as (txt & blk & N).
  exists t1, t2, txt, blk. split; [exact E|exact N].
Qed.

(** ** A whole HTTP exchange, at the unit, frame and message layers *)

Theorem fit_units :
  Units unlimited (kind0 0) (said AtClient 0 fit_t)
  /\ Units unlimited (kind0 0) (heard AtServer 0 fit_t)
  /\ Units unlimited (kind0 0) (said AtServer 0 fit_t)
  /\ Units unlimited (kind0 0) (heard AtClient 0 fit_t).
Proof.
  assert (Q : Units unlimited (kind0 0) [(qhead, UFrame (FHeaders qblk))]).
  { apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FHeaders qblk))). apply Un_none. }
  assert (R : Units unlimited (kind0 0)
            [(rhead, UFrame (FHeaders rblk)); (da, UFrame (FData (B "a"))); (db, UFrame (FData (B "b")))]).
  { apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FHeaders rblk))).
    apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FData (B "a")))).
    apply Un_one with (k := kind0 0); [vm_compute; reflexivity|].
    vm_compute (next_kind (kind0 0) (UFrame (FData (B "b")))). apply Un_none. }
  split; [exact Q|]. split; [exact Q|]. split; exact R.
Qed.

Theorem fit_records :
  heard_frames AtServer 0 fit_t = said_frames AtClient 0 fit_t
  /\ heard_frames AtClient 0 fit_t = said_frames AtServer 0 fit_t
  /\ octets (heard AtServer 0 fit_t) = octets (said AtClient 0 fit_t)
  /\ octets (heard AtClient 0 fit_t) = octets (said AtServer 0 fit_t).
Proof. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity. Qed.

Theorem fit_both_ended : In (XFin AtClient 0) fit_t /\ In (XFin AtServer 0) fit_t.
Proof. split; vm_compute; tauto. Qed.

Theorem fit_request_events : said_events AtClient 0 fit_t = qstream.
Proof. reflexivity. Qed.

Theorem fit_response_events : said_events AtServer 0 fit_t = XH3.rs0.
Proof. reflexivity. Qed.

Theorem fit_exchange :
  exchange unextended no_hop no_extra 0 0
    (said_events AtClient 0 fit_t) (said_events AtServer 0 fit_t) get.
Proof. rewrite fit_request_events, fit_response_events. exact XH3.stream0. Qed.

(** ** Blocking, and what the reader owes (HS-F330)

    The server reads the HEADERS frame of stream 0 before it has read the
    insertions the block refers to, so at that moment its table cannot
    give the section its fields: [HFQpackSection.decode_section] gives
    [Wait], which is RFC 9204's blocked stream.  It reads the encoder
    stream next, and the same section then decodes to the fields the
    client declared.  Blocking is therefore not an assertion of this file
    but a step of the execution: the field section's position in the
    reader's queue is kept from the frame to the delivery, and the
    delivery owes a Section Acknowledgement, which the server writes on
    its own decoder stream.  No stream is cancelled here; the duty that
    goes with a cancellation - no field section is read on a stream once
    it has been abandoned - is [fit_final], kept by both ends. *)

Theorem fit_blocks_then_delivers :
  nth_error fit_t 18 = Some (XRead AtServer 0 qhead (UFrame (FHeaders qblk)))
  /\ nth_error fit_t 22 = Some (XRead AtServer 2 b_auth (UIns i_auth))
  /\ nth_error fit_t 23 = Some (XRead AtServer 2 b_path (UIns i_path))
  /\ nth_error fit_t 24 = Some (XDec AtServer (Deliver qsec query (Some (Ack 0))) 0)
  /\ decode_section (start 128) false qsec = Wait
  /\ decode_section tAP false qsec = Decoded query.
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; vm_compute; reflexivity.
Qed.

Theorem fit_acknowledges :
  acknowledge qsec = Some (Ack 0)
  /\ acknowledge rsec = Some (Ack 0)
  /\ In (XSay AtServer 7 [x80] (UFeed (Ack 0)) None) fit_t
  /\ In (XSay AtClient 6 [x80] (UFeed (Ack 0)) None) fit_t.
Proof.
  split; [reflexivity|]. split; [reflexivity|].
  split; vm_compute; tauto.
Qed.

(** ** The witness, in one statement (HS-F328) *)

(** One request and its response, carried whole over the transport, with
    both ends conforming as QPACK encoder and decoder at the capacity each
    announced, both field sections decoded to the fields their writer
    declared, each delivery with its source in the execution before it,
    and the two streams' records making an HTTP exchange. *)
Theorem fit_compliant_exchange :
  (exists s, H3Fit fit_t s 128 1 128 1)
  /\ H3Budgeted AtClient fit_t 128 1 128 1
  /\ H3Budgeted AtServer fit_t 128 1 128 1
  /\ AnnouncesBoth AtClient 10 fit_t 128 1
  /\ AdoptsBoth AtServer 10 fit_t 128 1
  /\ AnnouncesBoth AtServer 11 fit_t 128 1
  /\ AdoptsBoth AtClient 11 fit_t 128 1
  /\ Consistent3 AtClient fit_t
  /\ Consistent3 AtServer fit_t
  /\ HFQpackWire.parse_section unlimited (start 128) 0 qblk = Some qsec
  /\ decode_section (start 128) false qsec = Wait
  /\ decode_section tAP false qsec = Decoded query
  /\ decode_section tL false rsec = Decoded answer
  /\ Units unlimited (kind0 0) (said AtClient 0 fit_t)
  /\ Units unlimited (kind0 0) (heard AtServer 0 fit_t)
  /\ Units unlimited (kind0 0) (said AtServer 0 fit_t)
  /\ Units unlimited (kind0 0) (heard AtClient 0 fit_t)
  /\ heard_frames AtServer 0 fit_t = said_frames AtClient 0 fit_t
  /\ heard_frames AtClient 0 fit_t = said_frames AtServer 0 fit_t
  /\ In (XFin AtClient 0) fit_t
  /\ In (XFin AtServer 0) fit_t
  /\ exchange unextended no_hop no_extra 0 0
       (said_events AtClient 0 fit_t) (said_events AtServer 0 fit_t) get.
Proof.
  destruct fit_units as (U1 & U2 & U3 & U4).
  destruct fit_records as (R1 & R2 & _).
  destruct fit_both_ended as (E1 & E2).
  destruct fit_consistent as (C1 & C2).
  destruct request_block_decodes as (P1 & P2 & P3).
  split; [exact fit_is_a_pair|]. split; [exact fit_client_conforms|].
  split; [exact fit_server_conforms|].
  split; [exact fit_says_both_client|]. split; [exact fit_takes_both_server|].
  split; [exact fit_says_both_server|]. split; [exact fit_takes_both_client|].
  split; [exact C1|]. split; [exact C2|].
  split; [exact P1|]. split; [exact P2|]. split; [exact P3|].
  split; [exact (proj2 response_block_decodes)|].
  split; [exact U1|]. split; [exact U2|]. split; [exact U3|]. split; [exact U4|].
  split; [exact R1|]. split; [exact R2|]. split; [exact E1|]. split; [exact E2|].
  exact fit_exchange.
Qed.
