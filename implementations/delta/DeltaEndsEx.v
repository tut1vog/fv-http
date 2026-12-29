(** * IV-XII-A, IV947 (file DeltaEndsEx): the ends of a response cut short

    [HFXOctetsEx.cut_short]: a response that ends with the connection, of
    five octets of content; three are written, and the server shuts.  Its
    five ends ([DeltaEnds]):

    - generated: behind the five octets;
    - written: behind three; read and confirmed by the client: the same;
    - committed: none before the server shut, and behind three after it.

    So the sender's last word and the receiver's agree, and neither is the
    end that was generated.  With a Content-Length of five, three octets
    leave the committed end behind the five ([length_says]): the same
    octets missing, and another answer.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response RRole H1Ser HFUri HFOctets HFDuplex HFDuplexEx HFConn HFMulti HFMultiEx HFXRun HFXInst HFXOctets HFXProxy HFXPairEx HFXOctetsEx.
From IVDelta Require Import DeltaEnds.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Definition cg : bytes := B "GET".

Definition gm : minst := IRsp gw.
Definition before : list xev := firstn 6 short.                       (* up to the write; [XsShut] is the next event *)

Lemma part_head : RHead rlenient part_t (1, 1) 200 (B "OK") cfs (B "hel").
Proof. apply (rhead_exec_sound rlenient 200). vm_compute. reflexivity. Qed.
Lemma none_declared n : ~ Declared cg part_t n.
Proof. exact (close_undeclared cg part_t 1 200 (B "OK") cfs (B "hel") part_head ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) n). Qed.
Lemma part_short : part_of ToClient short gm = part_t /\ part_of ToClient before gm = part_t. Proof. split; vm_compute; reflexivity. Qed.
Theorem five_ends : (exists b, XRun cl2 origin2 short b) /\
  generated_end gm = len whole_t /\ written_through ToClient short gm = len part_t /\ read_through ToClient short gm = len part_t /\ Confirmed short gm (len part_t) /\
  (forall z, ~ Committed cg before gm z) /\ Committed cg short gm (len part_t) /\ len part_t < len whole_t.
Proof.
  split; [destruct cut_short as (b & R & _); eauto|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [eexists; split; [left; reflexivity|split; vm_compute; reflexivity]|]. destruct part_short as (E1 & E2). split; [|split; [|vm_compute; lia]].
  - intros z C. inversion C as [n D|S _ _]; subst.
    + rewrite E2 in D. exact (none_declared _ D).
    + unfold Shut in S. vm_compute in S. destruct S as [S|S]; discriminate S.
  - pose proof (C_shut cg short gm) as C. rewrite E1 in C. change (mi_at gm) with 0 in C. cbn [plus] in C. apply C; [left; vm_compute; reflexivity|exact none_declared|]. exists part_r.
    apply (resp_exec_sound rlenient true 200). vm_compute. reflexivity.
Qed.

Definition lhead : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 5"; []].
Definition five_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "5")] (B "hello") [].
(** Three of five octets, with the length said: whatever comes after them,
    the end is behind the five. *)
Theorem length_says : RspOctets rstrict cg (lhead ++ B "hello") five_r CKeep /\ Declared cg (lhead ++ B "hel") (len lhead + 5) /\ Declared cg lhead (len lhead + 5).
Proof.
  assert (H : RspOctets rstrict cg (lhead ++ B "hello") five_r CKeep).
  { assert (R : Resp rstrict false cg (lhead ++ B "hello") five_r [] CKeep) by (apply (resp_exec_sound rstrict false 200); vm_compute; reflexivity). apply rsp_octets in R as (u & E & O). rewrite app_nil_r in E. rewrite E. exact O. }
  split; [exact H|]. replace (len lhead + 5) with (len (lhead ++ B "hello")) by (vm_compute; reflexivity). split.
  - apply (declared_head _ _ _ _ _ (B "lo") (1, 1) 200 (B "OK") [(B "Content-Length", B "5")] (B "hel") H); [vm_compute; reflexivity|apply (rhead_exec_sound rlenient 200); vm_compute; reflexivity|left; vm_compute; reflexivity].
  - apply (declared_head _ _ _ _ _ (B "hello") (1, 1) 200 (B "OK") [(B "Content-Length", B "5")] [] H); [reflexivity|apply (rhead_exec_sound rlenient 200); vm_compute; reflexivity|left; vm_compute; reflexivity].
Qed.
