(** * SD-2.0-VII: executions behind an HTTP/2 client, right and wrong

    - [turned_right], [turned_wrong]: the two executions of [HFXH2PairEx].
      The connections are the same, frame for frame; the client reads on
      stream 1 a response given for stream 1.  In the one it was made of
      the answer to that request, and nothing is out of step; in the other
      of the answer to the request on stream 3, and the facts are at odds.
      So agreement on the stream is not agreement on whose response it is.
    - [frames_blind]: hence who sees the connections alone cannot settle it.
    - [early_through]: a final response given and read whole before the
      request has ended, and the stream then reset (RFC 9113 Section 8.1),
      is in step.
    - [refiled], [refiled_out]: the client files the response's frames
      under stream 3; [cut_head], [cut_head_out]: it takes the header
      section for the end of the response.  Neither is an execution of
      HF-X: they are what an endpoint would do that reads otherwise, and
      the facts are at odds in both.
    - [bare_fine], [cut_bare_out]: so they are where the response has no
      content and only an empty frame is left to end it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx QARead QAPair TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRObserve TRStreams HSH2Proj TRGate TRVia2.
From FvHttp Require HFH2Frames HFH2Message.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".

Local Abbreviation F := (h2_front lim top).
Local Abbreviation InStep_ := (InStep2 lim top).
Local Abbreviation All_ := (All2 lim top).
Definition ran2 (G : program F) (t : list (pev F)) : Prop := exists s, PRun (F := F) G cx origin2 hst0 t s.

(** ** Upstream, computed *)
Lemma up_fair u : (exists b, XRun cx origin2 u b) -> hop_fairb u = true -> Up_ok u.
Proof.
  intros (b & R) H. apply run_std in R. unfold hop_fairb in H. rewrite !andb_true_iff in H. destruct H as [[A B] C]. split; [now apply boundaryb_iff|]. split; [now apply hopb_right|]. apply (endsb_right _ C). intros g I. exact (gen_some _ _ _ _ _ _ R I).
Qed.
Lemma story_ups n t G : ran2 G t -> (forall c, n <= c -> up_ev c t = []) -> forallb (fun c => hop_fairb (up_ev c t)) (seq 0 n) = true -> forall c, Up_ok (up_ev c t).
Proof.
  intros (s & R) Z H c. rewrite forallb_forall in H. destruct (up_run _ _ _ _ _ _ _ c R) as (b & Rb). apply run_std in Rb. apply up_fair; [eauto|]. destruct (Nat.lt_ge_cases c n) as [L|L]; [apply H, in_seq; lia|]. rewrite (Z _ L). reflexivity.
Qed.

(** ** Which response was turned to stream 1 *)
Lemma story_more n c : 2 <= c -> up_ev c (story n) = [].
Proof. intros L. destruct c as [|[|c]]; [lia|lia|]. unfold story, up_ev. rewrite !flat_map_app. reflexivity. Qed.
Lemma story_straight n c : Straight_ (up_ev c (story n)).
Proof. destruct (Nat.lt_ge_cases c 2) as [L|L]; [|rewrite (story_more _ _ L); reflexivity]. destruct c as [|[|c]]; [| |lia]; (unfold story, up_ev; rewrite !flat_map_app; vm_compute; reflexivity). Qed.
Lemma story_caused n c : c < 2 -> forall h, h = (if c =? 0 then ha else hb) -> CausedBy F (story n) h (ClientRequest (if c =? 0 then 1 else 3)).
Proof.
  intros L h ->. assert (Uc : up_ev c (story n) = up_ev c (story 0)) by (unfold story, up_ev; rewrite !flat_map_app; reflexivity). assert (S : sends (story n) = sends (story 0)) by (unfold story, sends; rewrite !flat_map_app; reflexivity). assert (H : holds (story n) = holds (story 0)) by (unfold story, holds; rewrite !flat_map_app; reflexivity).
  destruct c as [|[|c]]; [| |lia]; cbn [Nat.eqb].
  - exists 0, (mkSending 0 (mkQinst 0 qa ga 0) (Some 0)). split; [change (h_conn ha) with 0; rewrite Uc; apply restsb_right; vm_compute; reflexivity|]. split; [unfold on_; rewrite S; vm_compute; reflexivity|unfold origin_; rewrite H; vm_compute; reflexivity].
  - exists 0, (mkSending 1 (mkQinst 0 qb gb 0) (Some 1)). split; [change (h_conn hb) with 1; rewrite Uc; apply restsb_right; vm_compute; reflexivity|]. split; [unfold on_; rewrite S; vm_compute; reflexivity|unfold origin_; rewrite H; vm_compute; reflexivity].
Qed.
Theorem turned_right : ran2 turner (story 0) /\ InStep_ (story 0).
Proof.
  pose proof (either_run 0 Nat.lt_0_2) as R. split; [exact R|]. split; [apply (story_ups 2 _ _ R (story_more 0)); vm_compute; reflexivity|]. split.
  - intros i k a src h v I H _. rewrite story_gives in I. destruct I as [I|[]]. injection I as <- <- <- <-. vm_compute in H. injection H as <-. exact (story_caused 0 0 Nat.lt_0_2 ha eq_refl).
  - intros x src h m c g l s I _ H _ _ _ _ Ig _. rewrite story_gives in I. destruct I as [I|[]]. injection I as <- <-. vm_compute in H. injection H as <-. vm_compute in Ig. destruct Ig as [Ig|[]]. now injection Ig.
Qed.
Theorem turned_wrong : ran2 turner (story 1) /\ ~ Core (All_ (story 1)) /\ ~ InStep_ (story 1) /\ conns (story 1) = conns (story 0).
Proof.
  destruct (either_run 1 Nat.lt_1_2) as (s & R). split; [exists s; exact R|]. assert (N : ~ Core (All_ (story 1))).
  { refine (via_wrong lim top _ _ _ (story 1) s 1 0 ans (OfHand 1) hb (ClientRequest 3) (0, 2, true, true) R (story_straight 1) _ _ _ (story_caused 1 1 Nat.lt_1_2 hb eq_refl) _); [rewrite story_gives; now left|vm_compute; reflexivity|vm_compute; reflexivity|discriminate]. }
  split; [exact N|]. split; [|symmetry; exact same_frames]. intros I. exact (N (via_core _ _ _ _ _ _ _ R I)).
Qed.
Theorem frames_blind : TRObserve.Unsettled (ran2 turner) (fun t o => conns t = o) (fun t => ~ Core (All_ t)) (conns (story 0)).
Proof.
  apply blind_unsettled. destruct turned_right as [R I]. destruct turned_wrong as (R' & N & _ & E). exists (story 1), (story 0). split; [split; [exact R'|exact E]|]. split; [split; [exact R|reflexivity]|]. split; [exact N|]. intros Q. destruct R as (s & R). exact (Q (via_core _ _ _ _ _ _ _ R I)).
Qed.

(** ** Read otherwise *)
Definition frames : list wev := told (two_asks ++ one_answer).
Definition refile (e : wev) : wev := match e with WRead Client n p k (Some (1, y)) b => WRead Client n p k (Some (3, y)) b | e => e end.
Definition refiled := map refile frames.
Definition shorten (e : wev) : wev := match e with WRead Client n p k (Some (1, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Headers false) fs))) b => WRead Client n p k (Some (1, HFXH2Unit.Msg (HFH2Frames.Fields (HFH2Frames.Headers true) fs))) b | e => e end.
Definition cut_head := removelast (map shorten frames).
Theorem frames_fine : Core (Conn2 frames).
Proof. refine (conn2_core lim top _ (ends_in (two_asks ++ one_answer)) _). apply told_runs. vm_compute. reflexivity. Qed.
Theorem refiled_out : ~ Core (Conn2 refiled).
Proof.
  destruct (uinsts (HFXH2Wire.said_ Server refiled)) as [|u us] eqn:E; [vm_compute in E; discriminate E|]. destruct (read_units Client refiled) as [|v vs] eqn:E'; [vm_compute in E'; discriminate E'|].
  apply (misfiled_out _ false u v); cbn [sender other]; [rewrite E; now left|rewrite E'; now left|..]; vm_compute in E, E'; injection E as <- _; injection E' as <- _; [cbn; lia|discriminate].
Qed.
Theorem cut_head_out : ~ Core (Conn2 cut_head).
Proof. apply (ended_out _ false 1 0 1 true 0 2 true true); [vm_compute; now left|vm_compute; now left|lia|lia]. Qed.

(** ** Before the request has ended *)
Definition half := pass_ Client magic_len (head_ 1 4 (post_ ++ auth (B "a"))).
Definition reply := pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 (B "no")) ++ out_ Server 0 (reset_ 1 0).
Definition no_ : answer2 := ([(B ":status", B "200")], B "no", []).
Definition maker : program F := mkProgram F (fun _ _ => False) (fun _ => False) (fun _ _ => False) (fun _ _ => False) (fun x => snd x = no_).
Definition rest_ : list wev := match drive (ends_in half) reply with Some (es, _) => es | None => [] end.
Definition last_ : wst := match drive (ends_in half) reply with Some (_, s) => s | None => wst0 end.
Definition soon : list (pev F) := (downs (told half) ++ [@PGive F (HGive 1 0 no_) [HFXProxy.Own]]) ++ downs rest_.
Lemma no_renders : Renders no_ [HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "no")].
Proof.
  unfold Renders, no_. replace (interim_fields [(B ":status", B "200")]) with false by (vm_compute; reflexivity). eexists _, _. split; [reflexivity|]. do 2 (split; [reflexivity|]).
  intros [|x [|y [|z l1]]] v l2 X; try discriminate X; injection X; intros; subst; cbn; split; intros H; congruence || reflexivity || discriminate H || idtac.
  all: match goal with X : _ ++ _ :: _ = [] |- _ => destruct (app_cons_not_nil _ _ _ (eq_sym X)) end.
Qed.
Theorem early_through : ran2 maker soon /\ InStep_ soon /\ Core (All_ soon) /\ down_conn lim top soon = told early /\ own_rst Server (told early) 1 = true /\
  DeliveredAs2 lim top soon 1 0 no_ /\ (forall m, ~ Delivered (told early) Server 1 0 m).
Proof.
  assert (R : ran2 maker soon).
  { pose proof (PR_here F maker cx origin2 hst0) as R. assert (D : drive wst0 half = Some (told half, ends_in half)).
    { assert (Go : goes half = true) by (vm_compute; reflexivity). unfold told, ends_in, goes in *. destruct (drive wst0 half) as [[? ?]|]; [reflexivity|discriminate Go]. }
    apply (acts_down _ _ _ _ _ _ _ _ _ _ _ R) in D; [|intros i; apply nothing_said; vm_compute; reflexivity]. clear R. cbn [app] in D. fold (downs (told half)) in D.
    assert (E : drive (ends_in half) reply = Some (rest_, last_)).
    { assert (Go : match drive (ends_in half) reply with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold rest_, last_. destruct (drive _ reply) as [[? ?]|]; [reflexivity|discriminate Go]. }
    assert (R' : PRun (F := F) maker cx origin2 hst0 (downs (told half) ++ [@PGive F (HGive 1 0 no_) [HFXProxy.Own]]) (mkPst (F := F) (Hst (told half) (ends_in half) ([] ++ [((1, 0), no_)])) [])).
    { refine (PR_step F _ _ _ hst0 _ _ _ _ D (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (HS_give lim top _ _ [] 1 no_)|discriminate|]. constructor; [reflexivity|constructor]. }
    eexists. unfold soon. refine (acts_down _ _ _ _ _ _ _ _ _ _ _ R' E _). intros [|[|i]].
    - exists [], []. split; [vm_compute; reflexivity|constructor].
    - exists [], [[HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "no")]]. split; [vm_compute; reflexivity|]. constructor; [exact no_renders|constructor].
    - exists [], []. split; [vm_compute; reflexivity|constructor]. }
  assert (I : InStep_ soon).
  { split; [intros c; apply (story_ups 0 _ _ R); [|reflexivity]; intros c0 _; unfold soon, up_ev; rewrite !flat_map_app; vm_compute; reflexivity|]. split.
    - intros i k a src h v J H _. vm_compute in J. destruct J as [J|[]]. injection J as <- <- <- <-. discriminate H.
    - intros x src h m c g l s J _ H. vm_compute in J. destruct J as [J|[]]. injection J as <- <-. discriminate H. }
  split; [exact R|]. split; [exact I|]. split; [destruct R as (s & R); exact (via_core _ _ _ _ _ _ _ R I)|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split.
  - exists (kept_units Client 1 (told early)). split; [exact (proj1 (proj2 answered_early))|]. replace (events_of _) with [HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "no")] by (vm_compute; reflexivity). exact no_renders.
  - intros m [N (m0 & u & -> & Fu)]. destruct (parts (kept_units Server 1 (told early))) as [|p ps] eqn:E; [discriminate N|]. injection N as N. vm_compute in E. injection E as E _. rewrite N in E. destruct m0 as [|a m0]; [|injection E as _ E; destruct (app_cons_not_nil _ _ _ E)].
    injection E as <-. destruct Fu as [Fu|[_ Fu]]; vm_compute in Fu; discriminate Fu.
Qed.

(** ** Nothing left but the end *)
(** The server's content is empty and only its last frame, without an
    octet, ends the response.  A client that takes the header section for
    all of it disagrees with the server, though no octet is at stake: the
    unit of these claims is the frame. *)
Definition bare : list wev := told (two_asks ++ pass_ Server 0 (head_ 1 4 ok_) ++ pass_ Server 0 (data_ 1 1 [])).
Definition cut_bare := removelast (map shorten bare).
Theorem bare_fine : Core (Conn2 bare) /\ HFH2Message.body (events_of (said_units Server 1 bare)) = [].
Proof. split; [refine (conn2_core lim top _ (ends_in _) _); apply told_runs; vm_compute; reflexivity|vm_compute; reflexivity]. Qed.
Theorem cut_bare_out : ~ Core (Conn2 cut_bare) /\ kept_units Client 1 cut_bare <> [].
Proof. split; [apply (ended_out _ false 1 0 1 true 0 2 true true); [vm_compute; now left|vm_compute; now left|lia|lia]|vm_compute; discriminate]. Qed.
