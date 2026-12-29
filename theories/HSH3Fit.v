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
    decodes to [HFH3Examples.answer]. *)

From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXConform HFXH3JointEx HSH3Dom HSH3Inst HSH3One HSH3Same.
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
    variable-length integer (RFC 9204 section 5). *)
Definition s_pairs : settings_list := [(1, 128)].
Definition s_pl : bytes := [x01; x40; x80].
Definition s_frame : bytes := [x04; x03] ++ s_pl.

Definition qsec : section := SectionData 0 2 2 [Indexed (Static 17); Indexed (Static 23); Indexed (Before 1); Indexed (Before 0)].
Definition rsec : section := SectionData 0 1 1 [Indexed (Static 25); Indexed (Before 0)].

Definition step_table (t : table) (c : instruction) : table :=
  match apply_instruction t c with Some t' => t' | None => t end.
Definition cap128 := resize (start 128) 128.
Definition tA := step_table cap128 i_auth.
Definition tAP := step_table tA i_path.
Definition tL := step_table cap128 i_len.

(** ** The execution *)

Definition fit_events : list xev :=
  [ XSay AtClient 10 [x00] (UType 0) None
  ; XSay AtClient 10 s_frame (UFrame (FSettings s_pairs)) None
  ; XSay AtServer 11 [x00] (UType 0) None
  ; XSay AtServer 11 s_frame (UFrame (FSettings s_pairs)) None
  ; XArrive AtClient 10 6
  ; XRead AtServer 10 [x00] (UType 0)
  ; XRead AtServer 10 s_frame (UFrame (FSettings s_pairs))
  ; XArrive AtServer 11 6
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
