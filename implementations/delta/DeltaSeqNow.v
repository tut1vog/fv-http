(** * IV1065, IV1070 (file DeltaSeqNow): what stands on the server connection
      at one moment

    From the invariant of [DeltaSeqPut], for any number of requests, by
    length or chunked:

    - [text_now]: what HAProxy has written there is a front part of whole
      messages, one behind the other, each a request of the strict grammar;
      all but the last have their ends there, and those of the messages with
      a decided length have the lengths of the record [hx_t];
    - [cur_now]: the message of the stream that has the connection is the
      last one, it begins behind the others, and it has the method of the
      stream's message.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser HFOctets HapReqLine HapHeaders HapReq.
From HapFV Require Import HapOct HapState HapInc HapDemux HapDemuxSem.
From FvHapBridge Require Import HapNext HapHtx HapEmit HapBack.
From IVLife Require Import HapOutput HapFeed HapWire HapBackConn.
From DMHaproxy Require Import HapProxy.
From DMHaproxy Require HapFacts.
From IVDelta Require Import DeltaAnyRead DeltaAnyText DeltaChunkOut DeltaChunkMsg DeltaChunkHead DeltaChunkRead DeltaSeqHap DeltaSeqMsg DeltaSeqPut.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := (map (@length byte)).
Lemma front_lens (T : list bytes) l : firstn (length T) (len T ++ l) = len T.
Proof. induction T as [|u T IH]; [reflexivity|]. cbn [length map app firstn]. f_equal. exact IH. Qed.
Lemma all_lens (T : list bytes) : firstn (length T) (len T) = len T.
Proof. pose proof (front_lens T []) as X. rewrite app_nil_r in X. exact X. Qed.

Lemma meth_shape pre d e d' e' : HapFeed.Headed pre -> meth_of (HapFeed.shape pre d e) = meth_of (HapFeed.shape pre d' e').
Proof. intros H. destruct pre as [|x pre]; [|reflexivity]. unfold HapFeed.Headed in H. firstorder congruence. Qed.

(** So many octets at most are still to come of a message, when the client
    sends no more than is under way: the header section, the piece, the last
    chunk. *)
Definition to_end (s : xst) : nat := match s with XSize => 5 | XOct k => k + 7 | XCr => 7 | XTlr => 2 | XDone => 0 end.
Definition room (c : option cw) : nat := match c with Some x => length (cw_h x) + to_end (cw_s x) | None => 0 end.
Lemma out_len s : live s -> s <> XDone -> exists o d, o <> [] /\ length o = to_end s /\ crun s o d [] XDone.
Proof.
  intros Lv N. assert (Z : crun XTlr crlf [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_over (CR0 _)).
  assert (S : crun XSize ((x30 :: crlf) ++ crlf) [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_zero Z).
  assert (Q : crun XCr (crlf ++ (x30 :: crlf) ++ crlf) [] [] XDone) by exact (CRS _ _ [] [] _ _ _ _ _ C_cr S).
  destruct s as [|k| | |]; [eexists _, []; split; [|split; [|exact S]]; [discriminate|reflexivity]| |eexists _, []; split; [|split; [|exact Q]]; [discriminate|reflexivity]|eexists _, []; split; [|split; [|exact Z]]; [discriminate|reflexivity]|congruence].
  destruct k as [|k]; [destruct (Lv eq_refl)|]. pose proof (C_oct (repeat x61 (Datatypes.S k)) (Datatypes.S k) ltac:(discriminate) ltac:(rewrite repeat_length; lia)) as T. rewrite repeat_length, Nat.eqb_refl in T.
  eexists _, _. split; [|split; [|exact (CRS _ _ _ [] _ _ _ _ _ T Q)]]; [discriminate|]. rewrite length_app, repeat_length. reflexivity.
Qed.

(** [t]: the texts of which the length is decided. *)
Inductive Text_now (b : bst) (c : option cw) (t : list bytes) : Prop :=
| TnWhole T y : Forall Okt T -> concat T = b_put b ++ y -> len t = len T -> Text_now b c t
| TnPart T u y : Forall Okt (T ++ [u]) -> concat (T ++ [u]) = b_put b ++ y -> y <> [] -> length (concat T) <= length (b_put b) -> len t = len T -> length y <= room c -> Text_now b c t.

Lemma part_on p r part z o d t s : Part_of p r part z o d t s -> s <> XDone -> exists y, y <> [] /\ length y = length z + to_end s /\ Okm (hl_m (hr_line r)) (part ++ y).
Proof.
  intros ((G1 & G2 & G3) & R & E & _) N. pose proof (live_run _ _ _ _ _ R) as Lv. destruct (out_len s (Lv ltac:(discriminate)) N) as (o' & d' & No & Lo & R'). pose proof (crun_app _ _ _ _ _ R _ _ _ _ R') as Rw.
  exists (z ++ o'). split; [intros X; apply app_eq_nil in X as (_ & X); exact (No X)|]. split; [rewrite length_app, Lo; reflexivity|]. rewrite app_assoc, E, <- app_assoc. do 2 eexists. split; [exact (proj1 (chunk_message p r G1 G2 G3 _ _ _ _ Rw) eq_refl)|]. split; [reflexivity|exact G3].
Qed.

Section ANY.
Variables (K : Type) (C : istages K).
Local Abbreviation Put := (Put K).
Theorem text_now L w b c t : Put L w b c t -> Text_now b c t.
Proof.
  intros P. destruct P as [sv T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv T x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv T k0 x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1 E2 E3 E4 E5|T y E1 E2 E3 E4 E5 E6|T part E1 E2 E3 E4 E5 E6 E7].
  - set (z := repeat x00 M). assert (Lz : length z = M) by apply repeat_length. destruct (E8 z Lz) as (Tx & Ot). destruct (E9 z Lz) as (cs & W1 & _). destruct (written_prefix _ _ _ _ _ Tx W1) as (y & Ey).
    refine (TnWhole _ _ _ (T ++ [H ++ d ++ z]) y _ _ _).
    + apply Forall_app. split; [exact E3|]. constructor; [eexists; exact Ot|constructor].
    + rewrite concat_snoc, Ey, E4, app_assoc. reflexivity.
    + rewrite E5, map_snoc, !length_app, Lz, Nat.add_assoc. reflexivity.
  - refine (TnWhole _ _ _ T [] E6 _ E8). rewrite app_nil_r. symmetry. exact E7.
  - destruct (part_on _ _ _ _ _ _ _ _ E6 E5) as (y & Ny & Ly & O). refine (TnPart _ _ _ T (s_put sv ++ y) y _ _ Ny _ E9 _); [apply Forall_app; split; [exact E7|]; constructor; [eexists; exact O|constructor]|rewrite concat_snoc, E8, app_assoc; reflexivity|rewrite E8, length_app; lia|rewrite E4; cbn [room]; lia].
  - refine (TnWhole _ _ _ (T ++ [s_put sv]) [] E6 _ E8). rewrite app_nil_r, concat_snoc. symmetry. exact E7.
  - refine (TnWhole _ _ _ T [] E2 _ E4). rewrite app_nil_r. symmetry. exact E3.
  - exact (TnWhole _ _ _ T y E3 E4 E5).
  - destruct E5 as [->|(p & x & -> & Pa & Nd)]; [refine (TnWhole _ _ _ T [] E3 _ E6); rewrite app_nil_r in *; symmetry; exact E4|].
    destruct (part_on _ _ _ _ _ _ _ _ Pa Nd) as (y & Ny & Ly & O). refine (TnPart _ _ _ T (part ++ y) y _ _ Ny _ E6 _); [apply Forall_app; split; [exact E3|]; constructor; [eexists; exact O|constructor]|rewrite concat_snoc, E4, app_assoc; reflexivity|rewrite E4, length_app; lia|cbn [room]; lia].
Qed.
(** The stream that has the connection. *)
Theorem cur_now L w b c t sv : Put L w b c t -> b_cur b = Some sv -> exists T y, b_put b = concat T ++ s_put sv /\ len T = firstn (length T) (len t) /\ length (b_log b) = S (length T) /\ (s_put sv = [] \/ Okm (meth_of (s_h sv)) (s_put sv ++ y)).
Proof.
  intros P Cu. destruct P as [sv0 T M H pre d E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|sv0 T E1 E2 E3 E4 E5 E6 E7 E8 E9 E10|sv0 T x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12|sv0 T k0 x E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11|T E1 E2 E3 E4 E5|T y E1 E2 E3 E4 E5 E6|T part E1 E2 E3 E4 E5 E6 E7]; try congruence; rewrite Cu in E1; injection E1 as <-.
  - set (z := repeat x00 M). assert (Lz : length z = M) by apply repeat_length. destruct (E8 z Lz) as (Tx & Ot). destruct (E9 z Lz) as (cs & W1 & _). destruct (written_prefix _ _ _ _ _ Tx W1) as (y & Ey).
    exists T, y. split; [exact E4|]. split; [rewrite E5, front_lens; reflexivity|]. split; [exact E11|]. right. rewrite <- Ey, E7, (meth_shape pre d _ [] true E6). exact Ot.
  - exists T, []. rewrite E4, app_nil_r. split; [exact E7|]. split; [rewrite E8, all_lens; reflexivity|]. split; [exact E10|left; reflexivity].
  - destruct (part_on _ _ _ _ _ _ _ _ E6 E5) as (y & Ny & Ly & O). exists T, y. split; [exact E8|]. split; [rewrite E9, all_lens; reflexivity|]. split; [exact E11|right; rewrite <- E12; exact O].
  - exists T, []. split; [exact E7|]. split; [rewrite E8, map_snoc, front_lens; reflexivity|]. split; [exact E10|right; rewrite app_nil_r; exact E11].
Qed.
End ANY.
