(** * HFX119 (file HXFinalEx): when the two ends differ on the last
      response, and when they do not

    - [early_agreed]: all by HF's rules.  A client writes a request with
      content; the server reads its header section, answers with the last
      response before the content, and the client reads it.  The server has
      settled nothing yet, but both hold the response for the last one:
      there is no difference here, and [Server_done] alone would show one;
    - [each_says]: one response, of which both have the same octets and the
      same end, and each end says for itself whether it is the last.  All
      four cases are executions; [client_alone] and [server_alone] are
      the two in which they differ.

    That they differ is a fact; what follows from it is not said here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFExpectEx HFExpectConnEx HFXRun HFXEvents HFXInst HFXOctets HFXPairEx HFXOctetsEx QARead QAKeep QARecv HXWrite HXReply HXPledge HXPledgeEx HXFinal.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** By HF's rules, before the content *)
Definition ge : rinst := mkRinst 0 0 ok3_r ok3 0.
Definition early_run : list xev := [XcStart 0 q_e (hd_e ++ bd) 0; XcWrite (hd_e ++ bd); XsArrive hd_e; XsHead 0 q_e; XsEarly ge false; XsWrite ok3; XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend].
Lemma fine_qe : Fine q_e.
Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma post_reads ro z : ClientSays ro EOpen (req_method q_e) (ok3 ++ z) (CRead ok3_r z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (u200 false) z)). Qed.
Lemma early_reached : exists b, XRun cl2 oe early_run b /\ s_done (snd b) = 0.
Proof.
  assert (R : XRun cl2 oe [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 q_e (hd_e ++ bd) 0).
  { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_start c d k s q_e _ _ _ fine_qe _ _ _) end; yes. }
  step (XcWrite (hd_e ++ bd)); [side|]. step (XsArrive hd_e); [side|].
  step (XsHead 0 q_e). { plain; [split; [reflexivity|split; [reflexivity|exact head_e1]]|exact (fin_same _ _ _ _)|split; reflexivity]. }
  step (XsEarly ge false).
  { plain; [|exact (fin_same _ _ _ _)|].
    - do 4 (split; [reflexivity|]). exists q_e, CKeep. split; [reflexivity|]. split; [exact u200|]. split; [discriminate|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|intros E; discriminate E].
    - do 5 (split; [reflexivity|]). exists q_e. split; [reflexivity|]. exact (Cut_cons _ _ _ _ _ _ u200 (Cut_nil _)). }
  step (XsWrite ok3); [side|]. step (XcArrive ok3); [side|].
  step (XcRead 0 ok3_r 0 (len ok3) true MSend).
  { match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_read c d k s q_e _ ok3_r ok3 [] _ _ _ _ _ _ _ _) end; first [intros z; exact (post_reads _ z)|yes]. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|reflexivity] end.
Qed.
Theorem early_agreed : exists t b, Runs (hf_exec cl2 oe t) b /\ strip t = early_run /\ Client_final (strip t) 0 /\ Server_final t 0 /\ ~ Server_done (strip t) 0.
Proof.
  destruct early_reached as (b & R & D). destruct (hf_hrun hstd _ _ _ _ R) as (t & Rt & E). exists t, b. split; [exact Rt|]. split; [exact E|]. rewrite E. split; [now left|]. split; [|intros []].
  apply (final_vdone hstd (ghf cl2 oe) cl2 oe eq_refl eq_refl _ _ _ Rt). rewrite (reply_state _ _ _ _ _ (proj2 (reply_hf _ _ _ _) R)). vm_compute. lia.
Qed.

(** ** Each end says for itself *)
Section Says.
Variables (c : ccfg) (d : scfg) (q q' : request) (u : bytes) (r : response) (v : bytes).
Hypotheses (Sa : SaysAlways (c_persist c) (req_fields q)) (Nc : says_close (req_fields q) = false) (Nv : v <> []).
Definition after (fin : bool) : cmode := if fin then after_final q MSend else if says_close (rsp_fields r) then MClosed else MSend.
(** [f]: what the server holds of its response; [fin]: what the client
    does. *)
Definition said (f fin : bool) : list hev := asked q q' u ++ [HEarly (mkRinst 0 0 r v 0) false f; HX (XsWrite v); HX (XcArrive v); HX (XcRead 0 r 0 (len v) fin (after fin))].
Theorem said_run f fin : exists b, HRun hany (by_count (len v)) c d (said f fin) b.
Proof.
  pose proof (asked_run c d q q' u (len v) Sa Nc) as R. unfold k1, s1 in R. unfold said, asked in *. assert (Lv : 0 < len v) by (destruct v; [now destruct Nv|cbn; lia]).
  early (mkRinst 0 0 r v 0) f. { split; [|split; [cbn; whole|reflexivity]]. cbn. split; [repeat split|]. split; [reflexivity|]. exists q'. split; [reflexivity|exact I]. } { exists q'. split; [reflexivity|exact I]. } tidy.
  go (XsWrite v). { split; [split; [cbn; split; [whole|now left]|cbn; same]|]. split; [reflexivity|cbn; whole]. } tidy.
  go (XcArrive v). { split; [split; [cbn; split; [reflexivity|discriminate]|cbn; same]|]. split; [reflexivity|exact I]. } tidy.
  go (XcRead 0 r 0 (len v) fin (after fin)).
  { split; [|split; [cbn; whole|reflexivity]]. cbn. unfold Stands, kpos. cbn. rewrite Nat.sub_diag. split; [split; reflexivity|]. split; [lia|]. split; [now left|]. exists q, [], CKeep. split; [reflexivity|]. split; [|split; [exact I|reflexivity]].
    rewrite Nat.sub_0_r, length_skipn. lia. }
  eexists. exact R.
Qed.
Theorem each_says f fin : (exists b, HRun hany (by_count (len v)) c d (said f fin) b) /\
  (Client_final (strip (said f fin)) 0 <-> fin = true) /\ (Server_final (said f fin) 0 <-> f = true) /\ ~ Server_done (strip (said f fin)) 0 /\
  gens (strip (said f fin)) = [mkRinst 0 0 r v 0] /\ msgs ToClient (said f fin) = [(0, len v)].
Proof.
  split; [apply said_run|]. split; [|split; [|split; [intros []|split; reflexivity]]].
  - destruct fin; [split; [reflexivity|now left]|split; [intros []|discriminate]].
  - destruct f; [split; [reflexivity|intros _; exists 0; now left]|split; [intros (o & [])|discriminate]].
Qed.
(** The client is done with the request, and for the server the last
    response is still to come. *)
Corollary client_alone : (exists b, HRun hany (by_count (len v)) c d (said false true) b) /\ Client_final (strip (said false true)) 0 /\ ~ Server_final (said false true) 0.
Proof. destruct (each_says false true) as (R & A & S & _). split; [exact R|]. split; [now apply A|]. intros F. apply S in F. discriminate F. Qed.
(** The server has given its last response, and the client, which has read
    it whole, waits for another. *)
Corollary server_alone : (exists b, HRun hany (by_count (len v)) c d (said true false) b) /\ Server_final (said true false) 0 /\ ~ Client_final (strip (said true false)) 0.
Proof. destruct (each_says true false) as (R & A & S & _). split; [exact R|]. split; [now apply S|]. intros F. apply A in F. discriminate F. Qed.
End Says.
