(** * HFX108 (file HXPledgeEx): the least that shows what [HXReply] and
      [HXPledge] add

    - [two_pledges]: a client writes a request and is done with it; the
      server has read its header section, and by its rule stops at any
      other place [n].  Nothing was taken and nothing was answered;
    - [two_pledges_back]: the same of a response;
    - [final_early]: the client has a response for the last one, while the
      server has not given its answer.

    Requests, responses, octets and [n] are variables. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFGiven HFServerRead HFClientRead HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** Whoever reads, reads messages of [n] octets. *)
Definition by_count (n : nat) : rules := mkRules freely (mkRule (fun v _ _ _ rest => len (v_in v) = n + len rest) (fun _ _ => True) (fun _ _ _ => True))
  (mkKrule (fun _ _ x _ rest _ => len x = n + len rest) (fun _ _ x _ rest => len x = n + len rest)) sany lany.
Definition hany : hrule := fun _ _ _ => True.
Definition some (n : nat) : bytes := repeat x00 n.

Ltac go e := match goal with R : HRun ?hd ?g ?c ?d ?t ?b |- _ => let S := fresh "S" in let R' := fresh "R" in
  assert (S : HStep hd g c d b (HX e) (xapply e b)); [|pose proof (HR_step _ _ _ _ _ _ _ _ R S) as R'; clear S; clear R; rename R' into R; cbn [app] in R] end.
Ltac tidy := match goal with R : HRun _ _ _ _ _ _ |- _ => unfold xapply in R; cbn [app kapply sapply fst snd c_all c_in c_end c_sent c_wait c_got c_out c_left c_mode s_all s_in s_end s_log s_mode s_due s_done s_said s_out s_left s_write s_pre with_mode text_of map concat ri_text ri_rsp news] in R; rewrite ?app_nil_r, ?skipn_all in R end.
Lemma some_len n : len (some n) = n. Proof. apply repeat_length. Qed.
Ltac whole := exists []; rewrite ?app_nil_r; reflexivity.
Ltac same := split; [whole|apply fin_same].

Section Two.
Variables (c : ccfg) (d : scfg) (q q' : request) (u : bytes) (n : nat).
Hypotheses (Sa : SaysAlways (c_persist c) (req_fields q)) (Nc : says_close (req_fields q) = false).
Local Abbreviation run := (HRun hany (by_count n) c d).
Definition asked : list hev := [HX (XcStart 0 q u 0); HX (XcWrite u); HX (XsArrive u); HX (XsHead 0 q')].
Definition k1 : cconn := mkCconn [] [] EOpen [q] [q] [] u [] MSend.
Definition s1 : sconn := mkSconn u u EOpen [] (Bodying q') false 0 [] [] [] WOpen [].
Lemma asked_run : run asked (k1, s1).
Proof.
  assert (R : run [] jfresh) by constructor. unfold jfresh, cfresh, sfresh in R.
  go (XcStart 0 q u 0). { split; [unfold Starts; cbn; repeat split; auto|]. split; [whole|reflexivity]. } tidy. rewrite Nc in R.
  go (XcWrite u). { split; [split; [cbn; split; [now left|whole]|cbn; same]|]. split; [reflexivity|cbn; whole]. } tidy.
  go (XsArrive u). { split; [split; [cbn; split; [reflexivity|discriminate]|cbn; same]|]. split; [reflexivity|exact I]. } tidy.
  go (XsHead 0 q'). { split; [split; [cbn; split; [reflexivity|exact I]|cbn; same]|]. split; [reflexivity|cbn; auto]. } tidy.
  exact R.
Qed.
Theorem two_pledges : u <> [] -> Sender_pledge ToServer asked 0 (len u) /\ Reader_pledge hany (by_count n) c d ToServer asked 0 n /\ takes (strip asked) = [] /\ gens (strip asked) = [].
Proof.
  intros Nu. split; [|split; [|split; reflexivity]].
  - exists (IReq (mkQinst 0 q u 0)). split; [|split; reflexivity]. assert (0 < len u) by (destruct u; [now destruct Nu|cbn; lia]). split; [now left|]. split; [cbn; lia|]. right. cbn. rewrite length_app. lia.
  - pose proof asked_run as R. split; [|split].
    + exists (k1, s1). split; [exact R|]. split; [cbn; unfold spos; cbn; lia|]. exists q'. reflexivity.
    + intros t' b' z' R' J. pose proof (server_settled hany (by_count n) c d _ _ n R (fun w _ _ _ rest _ T => T) t' b' z') as X. cbn [snd] in X. replace (spos s1) with 0 in X by (unfold spos; cbn; lia). exact (X R' J).
    + pose proof (some_len n) as Ln. set (u2 := some n) in *. exists [HX (XcStart 1 q u2 (len u)); HX (XcWrite u2); HX (XsArrive u2); HX (XsTake 0 (Took q') 0 n Reading false)].
      unfold k1, s1 in R.
      go (XcStart 1 q u2 (len u)). { split; [unfold Starts; cbn; repeat split; auto|]. split; [whole|reflexivity]. } tidy. rewrite Nc in R.
      go (XcWrite u2). { split; [split; [cbn; split; [now left|whole]|cbn; split; [exists []; reflexivity|apply fin_same]]|]. split; [reflexivity|cbn; whole]. } tidy.
      go (XsArrive u2). { split; [split; [cbn; split; [reflexivity|discriminate]|cbn; same]|]. split; [reflexivity|exact I]. } tidy.
      go (XsTake 0 (Took q') 0 n Reading false).
      { split; [split; [cbn; split; [reflexivity|]; split; [intros x X; discriminate X|]|cbn; same]|].
        - cbn. rewrite Nat.sub_0_r, length_skipn, length_app, Ln. lia.
        - split; [reflexivity|]. cbn. unfold spos. cbn. rewrite length_app, Ln. repeat split; lia. }
      eexists. split; [exact R|]. now left.
Qed.

(** The way back: the server writes [v] for a response before the content
    and is done with it; the client has read a header section, and stops
    at [n]. *)
Variables (r : response) (v : bytes) (h : shead).
Definition told : list hev := asked ++ [HX (XsEarly (mkRinst 0 0 r v 0) false); HX (XsWrite v); HX (XcArrive v); HHead 0 h 0].
Definition k2 : cconn := mkCconn v v EOpen [q] [q] [] u [] MSend.
Definition s2 : sconn := mkSconn u u EOpen [] (Bodying q') false 0 [] v [] WOpen [(r, v)].
Lemma told_run : run told (k2, s2).
Proof.
  pose proof asked_run as R. unfold k1, s1 in R. unfold told, asked in *.
  go (XsEarly (mkRinst 0 0 r v 0) false). { split; [|split; [cbn; whole|reflexivity]]. cbn. split; [repeat split|]. split; [reflexivity|]. exists q'. split; [reflexivity|exact I]. } tidy.
  go (XsWrite v). { split; [split; [cbn; split; [whole|now left]|cbn; same]|]. split; [reflexivity|cbn; whole]. } tidy.
  go (XcArrive v). { split; [split; [cbn; split; [reflexivity|discriminate]|cbn; same]|]. split; [reflexivity|exact I]. } tidy.
  pose proof (head_any hany _ _ _ _ _ h q [] R (or_introl eq_refl) eq_refl I) as R1. cbn [fst c_owner c_sent c_wait len] in R1. unfold kpos in R1. cbn [fst c_all c_in Nat.sub] in R1. rewrite Nat.sub_diag in R1. exact R1.
Qed.
Definition goes_on : list hev := [HX (XsEarly (mkRinst 0 1 r (some n) (len v)) false); HX (XsWrite (some n)); HX (XcArrive (some n)); HX (XcRead 0 r 0 n true (after_final q MSend))].
Lemma goes_run : 0 < n -> exists b, run (told ++ goes_on) b.
Proof.
  intros P. pose proof told_run as R. unfold k2, s2 in R. unfold goes_on, told, asked in *. pose proof (some_len n) as Ln. set (v2 := some n) in *.
  go (XsEarly (mkRinst 0 1 r v2 (len v)) false). { split; [|split; [cbn; whole|reflexivity]]. cbn. split; [repeat split|]. split; [reflexivity|]. exists q'. split; [reflexivity|exact I]. } tidy.
  go (XsWrite v2). { split; [split; [cbn; split; [whole|now left]|cbn; same]|]. split; [reflexivity|cbn; whole]. } tidy.
  go (XcArrive v2). { split; [split; [cbn; split; [reflexivity|discriminate]|cbn; same]|]. split; [reflexivity|exact I]. } tidy.
  go (XcRead 0 r 0 n true (after_final q MSend)).
  { split; [|split; [cbn; whole|reflexivity]]. cbn. unfold Stands, kpos. cbn. rewrite Nat.sub_diag. split; [split; reflexivity|]. split; [rewrite length_app, Ln; lia|]. split; [now left|]. exists q, [], CKeep. split; [reflexivity|]. split; [|split; [exact I|reflexivity]].
    rewrite Nat.sub_0_r, length_skipn, length_app, Ln. lia. }
  eexists. exact R.
Qed.
Theorem two_pledges_back : v <> [] -> 0 < n -> Sender_pledge ToClient told 0 (len v) /\ Reader_pledge hany (by_count n) c d ToClient told 0 n /\ msgs ToClient told = [].
Proof.
  intros Nv P. split; [|split; [|reflexivity]].
  - exists (IRsp (mkRinst 0 0 r v 0)). split; [|split; reflexivity]. assert (0 < len v) by (destruct v; [now destruct Nv|cbn; lia]). split; [now left|]. split; [cbn; lia|]. right. cbn. rewrite length_app. lia.
  - pose proof told_run as R. assert (K0 : kpos k2 = 0) by (unfold kpos; cbn; lia). split; [|split].
    + exists (k2, s2). split; [exact R|]. split; [exact K0|]. exists (asked ++ [HX (XsEarly (mkRinst 0 0 r v 0) false); HX (XsWrite v); HX (XcArrive v)]), 0, h, []. split; reflexivity.
    + intros t' b' z' R' J. pose proof (client_settled hany (by_count n) c d _ _ n R (fun _ _ _ _ _ T => match T with or_introl (ex_intro _ _ (ex_intro _ _ E)) => E | or_intror (ex_intro _ _ E) => E end) t' b' z') as X. cbn [fst] in X. rewrite K0 in X. exact (X R' J).
    + destruct (goes_run P) as (b & Rb). exists goes_on, b. split; [exact Rb|]. now left.
Qed.
(** The response the client has for the last one was given before the
    answer, which is still to come. *)
Theorem final_early : 0 < n -> (exists b, run (told ++ goes_on) b) /\ Client_final (strip (told ++ goes_on)) 0 /\ ~ Server_done (strip (told ++ goes_on)) 0.
Proof. intros P. split; [exact (goes_run P)|]. split; [now left|intros []]. Qed.
End Two.
