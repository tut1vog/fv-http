(** * HS678 to HS679 (file HSH3Lanes): one response a stream, and whose request it was *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFH3ControlWire HFH3Control HFH3Transport HFHpackWire
  QpackStatic HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackDecode
  HFUri HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle HFH3Examples
  HFH3ControlSettings HFXH3Free HFXH3Units HFXH3Table HFXH3Plays HFXH3Life HFXH3Joint HFXH3Cap
  HFXH3End HFXConform HFXBudget HFXH3JointEx HFXBackH3 HXMade3 HXMade3Ex HXMade3Put
  HSH3Dom HSH3Inst HSH3One HSH3Two HSH3Fit HSH3Once HSH3Byte HSH3Src
  HSH3Mix HSH3Cut HSH3Fin HSH3Blk HSH3Msg HSH3Read HSH3Hold HSH3Live HSH3Part HSH3Core HSH3Safe
  HSH3Why HSH3Early HSH3Made HSH3Turn HSH3Blind
  TRCommon TRGate TRDesync TRDesyncThree TRExact3 TRConn3 TRUnits TRUnits3 TRBreach TRBreach3 TRMade3.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** Where a response frame may begin

    [HXMade3Put.grounded_lanes] asks that the source of a stream's response
    be heard before every frame of it.  On a concrete connection that is a
    finite check: no server message frame on a request stream occurs before
    the index [k] ([frames_late]), and the source was heard by [k]. *)

Definition frame_at (c : list cev) (n : nat) : bool :=
  match nth_error c n with
  | Some (CX (XSay AtServer i _ u _)) => on_request i && message_frame u
  | _ => false
  end.

Definition frames_late (k : nat) (c : list cev) : bool :=
  forallb (fun n => negb (frame_at c n) || (k <=? n)) (seq 0 (length c)).

Definition stream_at (c : list cev) (n : nat) : nat :=
  match nth_error c n with Some (CX (XSay _ i _ _ _)) => i | _ => 0 end.

Definition frames_on (l : list nat) (c : list cev) : bool :=
  forallb (fun n => negb (frame_at c n) || existsb (Nat.eqb (stream_at c n)) l)
          (seq 0 (length c)).

Definition write_idx (c : list cev) : list nat :=
  filter (frame_at c) (seq 0 (length c)).

(** ** Where a response frame may begin, as a finite check *)

Lemma writes_prefix c c1 i : Writes c c1 i -> c1 = firstn (length c1) c.
Proof.
  intros (txt & u & fs & c2 & E & _). rewrite E, firstn_app, Nat.sub_diag.
  cbn [firstn]. now rewrite firstn_all, app_nil_r.
Qed.

Lemma writes_at c c1 i : Writes c c1 i ->
  frame_at c (length c1) = true /\ stream_at c (length c1) = i /\ length c1 < length c.
Proof.
  intros (txt & u & fs & c2 & E & R & M).
  assert (N : nth_error c (length c1) = Some (CX (XSay AtServer i txt u fs))).
  { rewrite E, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity. }
  split; [unfold frame_at; rewrite N; now rewrite R, M|].
  split; [unfold stream_at; now rewrite N|].
  rewrite E, length_app. cbn [length]. lia.
Qed.

Lemma writes_late k c c1 i : frames_late k c = true -> Writes c c1 i -> k <= length c1.
Proof.
  intros F W. destruct (writes_at _ _ _ W) as (A & _ & L).
  unfold frames_late in F. rewrite forallb_forall in F.
  specialize (F (length c1) ltac:(apply in_seq; lia)).
  rewrite A in F. cbn [negb orb] in F. now apply Nat.leb_le.
Qed.

Lemma writes_in l c c1 i : frames_on l c = true -> Writes c c1 i -> In i l.
Proof.
  intros F W. destruct (writes_at _ _ _ W) as (A & St & L).
  unfold frames_on in F. rewrite forallb_forall in F.
  specialize (F (length c1) ltac:(apply in_seq; lia)).
  rewrite A, St in F. cbn [negb orb] in F.
  rewrite existsb_exists in F. destruct F as (j & I & E).
  apply Nat.eqb_eq in E. rewrite E. exact I.
Qed.

(** Every frame write sits at or past [k], and what was heard by [k] was
    heard at every one of them. *)
Lemma heard_at_writes k c j : frames_late k c = true -> Heard_of j (firstn k c) ->
  forall c1 i, Writes c c1 i -> Heard_of j c1.
Proof.
  intros F H c1 i W. pose proof (writes_late _ _ _ _ F W) as K.
  rewrite (writes_prefix _ _ _ W).
  assert (E : firstn k c ++ skipn k (firstn (length c1) c) = firstn (length c1) c).
  { replace (firstn k c) with (firstn k (firstn (length c1) c))
      by (rewrite firstn_firstn; f_equal; lia). apply firstn_skipn. }
  rewrite <- E. apply heard_of_stays, H.
Qed.

(** A frame of a run is a write of its projection, so its stream is a
    request stream. *)
Lemma frame_writes t s i a n t1 : MRun t s -> Put_after t i a n t1 -> Writes (under t) (under t1) i.
Proof.
  intros R (txt & u & fs & t2 & -> & _). destruct (put_in_run _ _ _ _ _ R) as [C _].
  cbn [carries] in C. apply andb_true_iff in C as [Rq M].
  exists txt, u, fs, (under t2). rewrite under_app. cbn [under flat_map app].
  split; [reflexivity|split; [exact Rq|exact M]].
Qed.

Lemma source_exists t s i a n t1 : MRun t s -> Put_after t i a n t1 -> exists src, Source_of t i a src.
Proof.
  intros R P. destruct (made_before _ _ _ _ _ _ R P) as (src & _ & N).
  exists src, n. split; [exists t1; exact P|exact N].
Qed.

(** ** Two source maps

    [src_own] registers each response under the request stream it is
    written on; [src_four] registers every response under stream 4. *)

Definition src_own (i : nat) : option nat := if on_request i then Some i else None.
Definition src_four (i : nat) : option nat := if on_request i then Some 4 else None.

Lemma src_own_named i : Named (src_own i).
Proof.
  unfold src_own, Named. destruct (on_request i) eqn:E; intros j Hj; [|discriminate Hj].
  injection Hj as <-. exact E.
Qed.

Lemma src_four_named i : Named (src_four i).
Proof.
  unfold src_four, Named. destruct (on_request i) eqn:E; intros j Hj; [|discriminate Hj].
  injection Hj as <-. reflexivity.
Qed.

(** A source map that names the stream it is written on is [Own_stream]. *)
Lemma own_of_own t s : MRun t s ->
  (forall i a src, Source_of t i a src -> src = src_own i) -> Own_stream t.
Proof.
  intros R S i a src So. rewrite (S _ _ _ So). destruct So as (n & (t1 & P) & _).
  destruct (frame_writes _ _ _ _ _ _ R P) as (txt & u & fs & c2 & _ & Rq & _).
  unfold src_own. now rewrite Rq.
Qed.

(** ** HS678: two lanes, two sources, one connection

    On HS663's two-stream connection the server had read a frame of both
    requests before it wrote any response frame (index 26). *)

Lemma mix_frames_late : frames_late 26 mix_c = true.
Proof. vm_compute. reflexivity. Qed.

Lemma mix_frames_on : frames_on [0; 4] mix_c = true.
Proof. vm_compute. reflexivity. Qed.

Lemma mix_heard_zero : Heard_of 0 (firstn 26 mix_c).
Proof. eexists. split; [vm_compute; left; reflexivity|vm_compute; reflexivity]. Qed.

Lemma mix_heard_four : Heard_of 4 (firstn 26 mix_c).
Proof. eexists. split; [vm_compute; left; reflexivity|vm_compute; reflexivity]. Qed.

Lemma mix_own_ground c1 i j : Writes mix_c c1 i -> src_own i = Some j -> Heard_of j c1.
Proof.
  intros W E. unfold src_own in E.
  destruct (on_request i) eqn:R; [injection E as <-|discriminate E].
  pose proof (writes_in _ _ _ _ mix_frames_on W) as I.
  destruct I as [<-|[<-|[]]].
  - exact (heard_at_writes _ _ _ mix_frames_late mix_heard_zero _ _ W).
  - exact (heard_at_writes _ _ _ mix_frames_late mix_heard_four _ _ W).
Qed.

Lemma mix_four_ground c1 i j : Writes mix_c c1 i -> src_four i = Some j -> Heard_of j c1.
Proof.
  intros W E. unfold src_four in E.
  destruct (on_request i) eqn:R; [injection E as <-|discriminate E].
  exact (heard_at_writes _ _ _ mix_frames_late mix_heard_four _ _ W).
Qed.

(** Both maps give a grounded execution of the same connection, each with
    one response a stream; they disagree on where the response on stream 0
    came from, and only the first is [Own_stream]. *)
Theorem mix_two_sources : exists t1 t2 s,
  MRun t1 s /\ under t1 = mix_c /\ Grounded t1
  /\ (forall i a src, Source_of t1 i a src -> src = src_own i)
  /\ (forall i a n i' a' n', Frame_of t1 i a n -> Frame_of t1 i' a' n' -> (n = n' <-> i = i'))
  /\ Own_stream t1
  /\ MRun t2 s /\ under t2 = mix_c /\ Grounded t2
  /\ (forall i a src, Source_of t2 i a src -> src = src_four i)
  /\ (forall i a n i' a' n', Frame_of t2 i a n -> Frame_of t2 i' a' n' -> (n = n' <-> i = i'))
  /\ ~ Own_stream t2.
Proof.
  destruct mix_is_a_connection as (s & R & _).
  destruct (grounded_lanes _ _ _ R src_own_named mix_own_ground) as (t1 & M1 & U1 & G1 & S1 & L1).
  destruct (grounded_lanes _ _ _ R src_four_named mix_four_ground) as (t2 & M2 & U2 & G2 & S2 & L2).
  exists t1, t2, s. do 5 (split; [assumption|]).
  split; [exact (own_of_own _ _ M1 S1)|]. do 5 (split; [assumption|]).
  intros O. destruct mix_split as (txt & u & fs & SP & MF).
  assert (W : Writes (under t2) (map CX (firstn 40 mix_t)) 0)
    by (rewrite U2; exists txt, u, fs, (map CX (skipn 41 mix_t) ++ acts mix_acts);
        split; [exact SP|split; [vm_compute; reflexivity|exact MF]]).
  destruct (writes_put _ _ _ _ M2 W) as (n & t3 & P & _).
  destruct (source_exists _ _ _ _ _ _ M2 P) as (src & So).
  pose proof (S2 _ _ _ So) as E. rewrite (O _ _ _ So) in E.
  vm_compute in E. discriminate E.
Qed.

(** ** HS679: the blind answer, under each source model

    On [HSH3Blind.blind_c] the server writes the 200 before it has read
    anything on stream 0. *)

Lemma blind_split : exists txt u fs,
  blind_c = map CX (firstn 26 blind_events) ++ CX (XSay AtServer 0 txt u fs)
            :: (map CX (skipn 27 blind_events) ++ acts fit_acts)
  /\ message_frame u = true.
Proof. do 3 eexists. split; [vm_compute; reflexivity|vm_compute; reflexivity]. Qed.

Lemma blind_writes : Writes blind_c (map CX (firstn 26 blind_events)) 0.
Proof.
  destruct blind_split as (txt & u & fs & SP & MF).
  exists txt, u, fs, (map CX (skipn 27 blind_events) ++ acts fit_acts).
  split; [exact SP|split; [vm_compute; reflexivity|exact MF]].
Qed.

Lemma blind_unheard : ~ Heard_of 0 (map CX (firstn 26 blind_events)).
Proof. intros (x & I & _). vm_compute in I. exact I. Qed.

(** Any source label at all is reachable: the wire does not record it. *)
Theorem blind_any_source (src : option nat) : Named src ->
  exists t s, MRun t s /\ under t = blind_c /\ Source_of t 0 0 src.
Proof.
  intros N. destruct blind_is_a_connection as (s & R & _).
  destruct blind_split as (txt & u & fs & SP & MF).
  destruct (wire_blind blind_c s 0 txt u fs (map CX (firstn 26 blind_events))
              (map CX (skipn 27 blind_events) ++ acts fit_acts) src R SP
              ltac:(vm_compute; reflexivity) MF N) as (t & M & U & S).
  assert (A : at_octet 0 (map CX (firstn 26 blind_events)) = 0) by (vm_compute; reflexivity).
  rewrite A in S. exists t, s. split; [exact M|split; [exact U|exact S]].
Qed.

(** [Grounded] alone is reachable too: label the answer with no source. *)
Theorem blind_grounded : exists t s, MRun t s /\ under t = blind_c /\ Grounded t
  /\ forall i a src, Source_of t i a src -> src = None.
Proof.
  destruct blind_is_a_connection as (s & R & _).
  destruct (grounded_lanes blind_c s (fun _ => None) R
              (fun _ j E => ltac:(discriminate E))
              (fun c1 i j _ E => ltac:(discriminate E))) as (t & M & U & G & S & _).
  exists t, s. split; [exact M|split; [exact U|split; [exact G|exact S]]].
Qed.

(** [Grounded] together with [Own_stream] is not: the answer on stream 0
    would have to come from a request frame the server had not read. *)
Theorem blind_no_own t s : MRun t s -> under t = blind_c -> Grounded t -> ~ Own_stream t.
Proof.
  intros R U G O.
  assert (W : Writes (under t) (map CX (firstn 26 blind_events)) 0)
    by (rewrite U; exact blind_writes).
  destruct (writes_put _ _ _ _ R W) as (n & t1 & P & U1).
  pose proof (own_heard _ _ _ _ _ _ R G O P) as H. rewrite U1 in H.
  exact (blind_unheard H).
Qed.

(** Under [Grounded], the answer's source is some other stream, never
    stream 0 itself. *)
Theorem blind_answer_elsewhere t s : MRun t s -> under t = blind_c -> Grounded t ->
  exists src, Source_of t 0 0 src /\ src <> Some 0.
Proof.
  intros R U G.
  assert (W : Writes (under t) (map CX (firstn 26 blind_events)) 0)
    by (rewrite U; exact blind_writes).
  destruct (writes_put _ _ _ _ R W) as (n & t1 & P & U1).
  assert (A : at_octet 0 (map CX (firstn 26 blind_events)) = 0) by (vm_compute; reflexivity).
  rewrite A in P. destruct (made_before _ _ _ _ _ _ R P) as (src & _ & N).
  exists src. split; [exists n; split; [exists t1; exact P|exact N]|].
  intros ->. apply blind_unheard. rewrite <- U1.
  exact (grounded_heard _ _ _ _ _ _ _ R G P N).
Qed.

(** ** HS679 at the SD 2.1 level

    SD 2.1 judges by the source registered when the response was made.
    [TRMade3.own_fine] says that a grounded, own-stream registration gives
    both [~ Astray] and [TRConn3.In_turn]; on [HSH3Blind.blind_c] the
    second fails, and indeed the registration itself is out of reach. *)

Theorem blind_w_no_own t s : WRun t s -> conn t = blind_c ->
  Grounded (inner t) -> ~ Own_stream (inner t).
Proof. intros R C. unfold conn in C. exact (blind_no_own _ _ (wrun_m _ _ R) C). Qed.

Theorem mix_w_own_fine t s : WRun t s -> conn t = mix_c ->
  (forall w, Sound3 w (xs mix_c)) -> Grounded (inner t) -> Own_stream (inner t) ->
  By_stream t -> ~ Astray t /\ In_turn mix_c.
Proof.
  intros R C Sd G O B. rewrite <- C in Sd |- *. exact (own_fine _ _ R Sd G O B).
Qed.

(** ** HS679: what each source model decides, on both connections *)

Theorem lanes_verdict :
  (* SD 2.0, which reads sources off the wire *)
  (Core (Src3 mix_c) /\ ~ Desync3 mix_c) /\ Desync3 blind_c
  (* any source label: reachable on both, so it settles nothing *)
  /\ (forall src, Named src -> exists t s, MRun t s /\ under t = blind_c /\ Source_of t 0 0 src)
  (* grounded: reachable on both, and on mix with two different maps *)
  /\ (exists t s, MRun t s /\ under t = blind_c /\ Grounded t)
  /\ (exists t1 t2 s, MRun t1 s /\ MRun t2 s /\ under t1 = mix_c /\ under t2 = mix_c
       /\ Grounded t1 /\ Grounded t2 /\ Own_stream t1 /\ ~ Own_stream t2)
  (* grounded and own-stream together: reachable on mix, excluded on blind *)
  /\ (forall t s, MRun t s -> under t = blind_c -> Grounded t -> ~ Own_stream t).
Proof.
  split; [exact mix_verdict|]. split; [exact blind_desync3|].
  split; [exact blind_any_source|].
  split; [destruct blind_grounded as (t & s & M & U & G & _); now exists t, s|].
  split; [|exact blind_no_own].
  destruct mix_two_sources as (t1 & t2 & s & M1 & U1 & G1 & _ & _ & O1 & M2 & U2 & G2 & _ & _ & O2).
  exists t1, t2, s. repeat (split; [assumption|]). exact O2.
Qed.
