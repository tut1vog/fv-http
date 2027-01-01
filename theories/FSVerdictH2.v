(** * FS-V-A, FS82 over HTTP/2: what an interpretation admits, and what it
      does not decide

    An interpretation of RFC 9113 ([FSH2Conf.Conf], and the formal entry
    [FSH2Entry.MessageConf21]) says which executions are considered.  SD 2.2
    says of an execution whether it has a desync.  For any two readings of
    flow control of which the first is not within the second:
    - [h2_apart]: there is one connection that the first admits, messages
      included, and the second does not, with any limits and at any level;
      it has one execution that is safe and one with a desync;
    - [h2_not_judge]: so to be refused by a reading is neither to have a
      desync nor to be free of one;
    - [h2_formal]: and there are such readings among the formal ones.
    What differs between the two executions is which request the response
    was made for.  The verdict is the one of [FSFinalNine].
    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFWebTarget HFH2Control HFXH2Unit HFXH2Wire HFXH2Free HFXH2Into HFXH2Ex TRFreeTwo TRFreeRun TRMade2 TRMade2Ex FSH2Local FSH2Conf FSH2Msg FSH2Use FSH2Resp FSH2Entry.
From FvHttp Require HFH2Fields HFH2Message HFH2Frames HFHpack FSJoinState TRSides.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import HFH2Frames HFH2Message.
Local Abbreviation lims := (fun _ : endpoint => lim).
Local Abbreviation tops := (fun _ : endpoint => top).
Local Abbreviation base := HFH2Fields.base.

(** One request; the response comes in two frames of content, and between
    them the client has moved the window in the way that [r] allows. *)
Definition window_ (r : reading_of) : list iev := run_ (apart_ Server r).
Definition made_ (src : option nat) (r : reading_of) : list rev2 := put_next (window_ r) (first_answer (window_ r)) (fun _ => 0) [src] (use 24 46 1).
Lemma made_conn src r : conn (made_ src r) = window_ r.
Proof. destruct src as [[|[|n]]|], r; vm_compute; reflexivity. Qed.
Lemma more_response a b : response base (B "GET") 200 (status_ (B "200")) [Head false (status_ (B "200")); Chunk false a; Chunk true b].
Proof.
  destruct (ok_response b) as (V & L & T & _). split; [exact V|]. split; [exact L|]. split; [exact T|]. exists [], false, [Chunk false a; Chunk true b].
  split; [reflexivity|]. split; [constructor|]. split; [repeat constructor|]. split; [unfold trailer_free; lia|]. intros n [N _]. exfalso. apply N. reflexivity.
Qed.
Lemma window_messages r : r <> Cau -> Asks base (window_ r) /\ Answers base (window_ r).
Proof.
  intros N. split.
  - intros i. destruct (Nat.eq_dec i 1) as [->|N1].
    + replace (said_on Client 1 (window_ r)) with [Head true (get_by (B "a"))] by (destruct r; vm_compute; reflexivity). split; [intros f fs rest [= <- <- <-]; exists (B "GET"); apply get_valid; auto|]. intros _ _. eexists _, _. apply get_request. auto.
    + rewrite (said_quiet [1] Client i (window_ r)); [split; discriminate|destruct r; vm_compute; reflexivity|]. intros [<-|[]]; auto.
  - intros i m. destruct (Nat.eq_dec i 1) as [->|N1].
    + assert (S : exists b, said_on Server 1 (window_ r) = [Head false (status_ (B "200")); Chunk false (B "abc"); Chunk true b]) by (destruct r; [destruct (N eq_refl)|exists (B "de")|exists (B "de")|exists []]; vm_compute; reflexivity).
      destruct S as (b & ->). replace (heard_on Server 1 (window_ r)) with [Head true (get_by (B "a"))] by (destruct r; vm_compute; reflexivity).
      intros _ M _. replace m with (B "GET") by (vm_compute in M; injection M as <-; reflexivity). eexists _, _. apply more_response.
    + rewrite (said_quiet [1] Server i (window_ r)); [intros X; discriminate X|destruct r; vm_compute; reflexivity|]. intros [<-|[]]; auto.
Qed.

Definition Viol2 (t : list rev2) : Prop := Desync_plus t.
Definition Safe2 (t : list rev2) : Prop := ~ Desync_plus t /\ ~ FSJoinState.Open_end (TRSides.side2 t).
Theorem h2_apart (r r' : endpoint -> reading_of) v : rle (r Server) (r' Server) = false ->
  exists c ok bad, conn ok = c /\ conn bad = c /\ MessageConf21 base v r lims tops ok /\ MessageConf21 base v r lims tops bad /\ Safe2 ok /\ Viol2 bad /\
    forall v' pol limit, ~ Conf v' r' pol limit c.
Proof.
  intros Le. set (q := r Server) in *. assert (Nc : q <> Cau) by (intros E; rewrite E, rle_cau in Le; discriminate Le).
  destruct (readings_joint Server q v r) as [C N]; [intros []; reflexivity|].
  assert (Mk : forall src, src = Some 1 \/ src = None -> MessageConf21 base v r lims tops (made_ src q)).
  { intros src H. split; [split; [apply goes_run; destruct H as [->| ->], q; vm_compute; reflexivity|rewrite made_conn; exact C]|rewrite made_conn; exact (window_messages q Nc)]. }
  exists (window_ q), (made_ (Some 1) q), (made_ None q). split; [apply made_conn|]. split; [apply made_conn|]. pose proof (Mk (Some 1) (or_introl eq_refl)) as M1. pose proof (Mk None (or_intror eq_refl)) as M2.
  split; [exact M1|]. split; [exact M2|]. split; [split|split].
  - rewrite (msg_verdict _ _ _ _ _ _ M1). apply fine_ok. destruct q; vm_compute; reflexivity.
  - exact (FSJoinState.same_closed2 _ (conf21_consistent _ _ _ _ _ (proj1 M1))).
  - apply (msg_verdict _ _ _ _ _ _ M2). apply (astray_at _ 24 1 1); [destruct q; vm_compute; tauto|destruct q; vm_compute; reflexivity].
  - intros v' pol limit. exact (N (r' Server) Le v' r' pol limit eq_refl).
Qed.
Corollary h2_not_judge (r r' : endpoint -> reading_of) v : rle (r Server) (r' Server) = false ->
  ~ (forall rt, Conf21 v r lims tops rt -> ~ Conf21 v r' lims tops rt -> Viol2 rt) /\ ~ (forall rt, Conf21 v r lims tops rt -> ~ Conf21 v r' lims tops rt -> ~ Viol2 rt).
Proof.
  intros Le. destruct (h2_apart r r' v Le) as (c & ok & bad & E1 & E2 & M1 & M2 & [S _] & V & N).
  assert (X : forall rt, conn rt = c -> ~ Conf21 v r' lims tops rt) by (intros rt E [_ C]; rewrite E in C; exact (N _ _ _ C)).
  split; intros H; [exact (S (H _ (proj1 M1) (X _ E1)))|exact (H _ (proj1 M2) (X _ E2) V)].
Qed.
Theorem h2_formal : exists r r', Formals r /\ Formals r' /\ rle (r Server) (r' Server) = false.
Proof. exists (fun _ => Len), (fun _ => Lit). split; [intros who; discriminate|]. split; [intros who; discriminate|reflexivity]. Qed.
