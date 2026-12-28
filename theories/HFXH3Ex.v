(** * HF-X-VI, HFX56 and HFX57 (file HFXH3Ex): a field section that waits
      for its insertion, read by an end of its own
    The client writes its encoder stream (type, Set Dynamic Table Capacity
    64, one insertion), then on request stream 0 a HEADERS frame whose
    section refers to the inserted entry.  The server reads the frame
    first: its table is still empty, so the section waits
    ([decode_section] gives [Wait]).  Then it reads the encoder stream, and
    the section is delivered.
    - [example_run]: this is a run of the transport;
    - [client_writes], [server_reads]: the client plays its part as the
      one that writes, the server as the one that reads, each with
      [64] as its largest capacity and room for one blocked stream;
    - [waits_first]: when the server reads the frame, the section waits;
    - [example_agrees]: what the server decodes is what the client meant,
      by [HFXH3Plays.fields_agree], once [CountWindow] is checked. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport
  HFHpackWire HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode HFXH3Free HFXH3Units HFXH3Table HFXH3Plays.
Import ListNotations String.StringSyntax.
Set Default Goal Selector "!".

Definition ab : field := ([x61], [x62]).
Definition blk : bytes := [x02; x00; x80].
Definition sec : section := SectionData 0 1 1 [Indexed (Before 0)].
Definition t_type := XSay AtClient 2 [x02] (UType 2) None.
Definition t_cap := XSay AtClient 2 [x3f; x21] (UIns (SetCapacity 64)) None.
Definition t_ins := XSay AtClient 2 [x41; x61; x01; x62] (UIns (Insert ab)) None.
Definition t_head := XSay AtClient 0 ([x01; x03] ++ blk) (UFrame (FHeaders blk)) (Some [ab]).
Definition r_head := XRead AtServer 0 ([x01; x03] ++ blk) (UFrame (FHeaders blk)).
Definition r_type := XRead AtServer 2 [x02] (UType 2).
Definition r_cap := XRead AtServer 2 [x3f; x21] (UIns (SetCapacity 64)).
Definition r_ins := XRead AtServer 2 [x41; x61; x01; x62] (UIns (Insert ab)).
Definition r_dec := XDec AtServer (Deliver sec [ab] (Some (Ack 0))) 0.

Definition ex_t : list xev :=
  [t_type; t_cap; t_ins; t_head; XArrive AtClient 0 5; r_head; XArrive AtClient 2 7; r_type; r_cap; r_ins; r_dec].

(** The tables of the two ends. *)
Definition cap64 := resize (start 64) 64.
Definition one_entry := append cap64 ab.


Theorem example_run : exists s, XRun ex_t s.
Proof. eexists. apply xgo_ok. vm_compute. reflexivity. Qed.

Ltac comp := vm_compute; reflexivity.

Lemma cap_update : update (fresh 64 1) (SetCapacity 64) (Encoder cap64 0 [] 1).
Proof. split; [vm_compute; lia|]. exists cap64. split; [comp|]. split; [|reflexivity]. intros i A B. vm_compute in A, B. lia. Qed.
Lemma ins_update : update (Encoder cap64 0 [] 1) (Insert ab) (Encoder one_entry 0 [] 1).
Proof. split; [vm_compute; lia|]. exists one_entry. split; [comp|]. split; [|reflexivity]. intros i A B. vm_compute in A, B. lia. Qed.
Lemma sec_emit : emit (Encoder one_entry 0 [] 1) sec [ab] (Encoder one_entry 0 [sec] 1).
Proof. repeat split; vm_compute; try reflexivity; lia. Qed.

Definition ex_list : list xev :=
  ((((((((((([] ++ [t_type]) ++ [t_cap]) ++ [t_ins]) ++ [t_head]) ++ [XArrive AtClient 0 5]) ++ [r_head]) ++ [XArrive AtClient 2 7]) ++ [r_type]) ++ [r_cap]) ++ [r_ins]) ++ [r_dec]).
Lemma ex_list_t : ex_list = ex_t.
Proof. reflexivity. Qed.

Theorem client_writes : exists o, Out unlimited unlimited 64 1 AtClient ex_t o.
Proof.
  pose proof (Ou_here unlimited unlimited 64 1 AtClient) as R0.
  pose proof (Ou_type _ _ _ _ _ _ _ 2 [x02] 2 R0 ltac:(comp) (fun _ => eq_refl)) as R1.
  pose proof (Ou_ins _ _ _ _ _ _ _ 2 [x3f; x21] (SetCapacity 64) _ R1 eq_refl ltac:(comp) cap_update) as R2.
  pose proof (Ou_ins _ _ _ _ _ _ _ 2 [x41; x61; x01; x62] (Insert ab) _ R2 eq_refl ltac:(comp) ins_update) as R3.
  pose proof (Ou_head _ _ _ _ _ _ _ 0 ([x01; x03] ++ blk) blk sec [ab] _ R3 eq_refl ltac:(comp) ltac:(comp) sec_emit) as R4.
  eexists. rewrite <- ex_list_t. unfold ex_list.
  repeat (apply Ou_else; [|reflexivity]). exact R4.
Qed.

Definition dec1 := Decoder (start 64) 0 [sec] 1.
Theorem server_reads : exists i, In_ unlimited unlimited 64 1 AtServer ex_t i.
Proof.
  pose proof (In_here unlimited unlimited 64 1 AtServer) as R0.
  assert (R5 : In_ unlimited unlimited 64 1 AtServer ([] ++ [t_type] ++ [t_cap] ++ [t_ins] ++ [t_head] ++ [XArrive AtClient 0 5]) (in0 64 1)).
  { change ([] ++ [t_type] ++ [t_cap] ++ [t_ins] ++ [t_head] ++ [XArrive AtClient 0 5]) with (((((([] ++ [t_type]) ++ [t_cap]) ++ [t_ins]) ++ [t_head]) ++ [XArrive AtClient 0 5])).
    repeat (apply In_else; [|reflexivity]). exact R0. }
  pose proof (In_rhead _ _ _ _ _ _ _ 0 ([x01; x03] ++ blk) blk sec dec1 R5 eq_refl ltac:(comp) ltac:(comp) (begin_section (init_decoder 64 1) sec dec1 ltac:(comp))) as R6.
  pose proof (In_else _ _ _ _ _ _ _ (XArrive AtClient 2 7) R6 eq_refl) as R7.
  pose proof (In_rtype _ _ _ _ _ _ _ 2 [x02] 2 R7 ltac:(comp) (fun _ => eq_refl)) as R8.
  pose proof (In_rins _ _ _ _ _ _ _ 2 [x3f; x21] (SetCapacity 64) _ R8 eq_refl ltac:(comp) (decoder_update dec1 (SetCapacity 64) cap64 ltac:(comp))) as R9.
  pose proof (In_rins _ _ _ _ _ _ _ 2 [x41; x61; x01; x62] (Insert ab) _ R9 eq_refl ltac:(comp) (decoder_update (Decoder cap64 0 [sec] 1) (Insert ab) one_entry ltac:(comp))) as R10.
  pose proof (In_deliver _ _ _ _ _ _ _ sec [ab] (Some (Ack 0)) 0 [] _ R10 ltac:(comp) (deliver (Decoder one_entry 0 [sec] 1) sec [] [ab] false ltac:(comp) ltac:(comp))) as R11.
  eexists. rewrite <- ex_list_t. exact R11.
Qed.

(** When the server reads the frame, its table is empty, and the section
    waits; at the end it is decoded. *)
Theorem waits_first : decode_section (start 64) false sec = Wait /\ decode_section one_entry false sec = Decoded [ab].
Proof. split; comp. Qed.

Lemma nth_split {A : Type} (t t1 t2 : list A) x : t = t1 ++ x :: t2 -> nth_error t (length t1) = Some x /\ t1 = firstn (length t1) t.
Proof.
  intros ->. rewrite nth_error_app2, Nat.sub_diag by lia. split; [reflexivity|].
  rewrite firstn_app, Nat.sub_diag, firstn_O, firstn_all, app_nil_r. reflexivity.
Qed.

(** The counts keep to their window here: the only HEADERS frame is
    written after one insertion and read after none. *)
Lemma ex_window : CountWindow 64 AtClient ex_t.
Proof.
  intros t1 t2 sid txt b u1 u2 txt' fs e rest r E1 E2 L N R.
  destruct (nth_split _ _ _ _ E1) as [H1 F1]. destruct (nth_split _ _ _ _ E2) as [H2 F2].
  assert (A1 : length t1 = 5 /\ b = blk).
  { remember (length t1) as n. clear -H1. do 11 (destruct n as [|n]; [vm_compute in H1; try discriminate; injection H1; intros; subst; auto|]).
    destruct n; discriminate. }
  assert (A2 : length u1 = 3).
  { remember (length u1) as n. clear -H2. do 11 (destruct n as [|n]; [vm_compute in H2; try discriminate; auto|]).
    destruct n; discriminate. }
  destruct A1 as [A1 ->]. rewrite A1 in F1. rewrite A2 in F2. subst t1 u1.
  vm_compute in N. injection N as <- <-. vm_compute in R. injection R as <-.
  right. vm_compute. lia.
Qed.

(** What the server decodes is what the client meant. *)
Theorem example_agrees : exists txt b, nth_error (sayings AtClient 0 ex_t) 0 = Some (txt, UFrame (FHeaders b), Some [ab]).
Proof.
  destruct example_run as [st R]. destruct client_writes as [o O]. destruct server_reads as [i I].
  exact (fields_agree ex_t st AtClient _ _ _ _ o _ _ _ i R O I ex_window [t_type; t_cap; t_ins; t_head; XArrive AtClient 0 5; r_head; XArrive AtClient 2 7; r_type; r_cap; r_ins] [] sec [ab] (Some (Ack 0)) 0 eq_refl).
Qed.
