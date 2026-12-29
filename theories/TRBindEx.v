(** * SD-2.0-VI: when a server is held to an end (SD2-F29)

    - [bare_run]: a GET is answered with a response that has neither a
      length nor a coding, and no content; all of it is written, then the
      server closes, and the client has it whole.  This is an execution of
      HF's own reading rules;
    - [bare_framed]: read as the answer to HEAD that text would end itself;
    - [bare_open]: until the server closes it is held to no end, though
      all that it means to write is written; [bare_shut]: then it is;
      [bare_fine]: the common core holds;
    - [head_now], [none_now]: an answer to HEAD, and one with a length of
      zero, are whole as soon as they are written, with no close. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx TRSync TRSurplusEx QARead QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRNumber TREndsEx TRBind.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition bare_r : response := mkResponse (1, 1) 200 (B "OK") cfs [] [].
Definition gz := mkRinst 0 0 bare_r chead 0.
Definition bare1 : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [gz] true; XsWrite chead].
Definition bare2 := bare1 ++ [XsShut].
Definition bare3 := bare2 ++ [XcArrive chead; XcEnd EFin; XcRead 0 bare_r 0 (len chead) true MClosed].
Lemma bare_close : ByClose rstrict (B "GET") chead bare_r.
Proof. pose proof (by_close []) as C. rewrite app_nil_r in C. apply C. apply (rhead_exec_sound rstrict 200). vm_compute. reflexivity. Qed.
Lemma bare_read ro : ClientSays ro EFin (B "GET") chead (CRead bare_r [] CClose).
Proof. apply CS_read. apply (resp_exec_sound rlenient (finished EFin) 200). vm_compute. reflexivity. Qed.
Theorem bare_run : (exists b, XRun cl2 origin2 bare1 b) /\ (exists b, XRun cl2 origin2 bare2 b) /\ exists b, XRun cl2 origin2 bare3 b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 qa ga 0). { side. } step (XcWrite ga). { side. } step (XsArrive ga). { side. } step (XsTake 0 (Took qa) 0 (len ga) Reading false). { side. }
  step (XsAnswer 0 [gz] true).
  { plain; [|exact (fin_same _ _ _ _)|].
    - split; [reflexivity|]. split; [reflexivity|]. exists (Took qa), CClose. split; [reflexivity|]. split; [exists true; exact (W_close _ _ _ _ bare_close)|].
      split; [discriminate|]. split; [reflexivity|]. split; [discriminate|]. split; [intros _ _; vm_compute; reflexivity|]. split; [discriminate|discriminate].
    - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took qa). split; [reflexivity|]. exact (Cut_close _ _ _ bare_close). }
  step (XsWrite chead).
  { plain; [|exact (fin_same _ _ _ _)|exists []; vm_compute; reflexivity]. split; [exists []; vm_compute; reflexivity|auto]. }
  match goal with R : XRun _ _ ?t ?b |- _ => split; [exists b; exact R|] end.
  step XsShut. { plain; [discriminate|exact (fin_same _ _ _ _)|exact I]. }
  match goal with R : XRun _ _ ?t ?b |- _ => split; [exists b; exact R|] end.
  step (XcArrive chead). { side. }
  step (XcEnd EFin). { plain; [split; [reflexivity|discriminate]| |exact I]. intros _ _. split; [left; reflexivity|vm_compute; reflexivity]. }
  step (XcRead 0 bare_r 0 (len chead) true MClosed).
  { plain; [|exact (fin_same _ _ _ _)|].
    - split; [left; reflexivity|]. exists qa, [], CClose. split; [reflexivity|]. split; [exact (bare_read RoleUA)|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists qa, []. split; vm_compute; reflexivity. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.
Lemma octets_by m u r k : resp_exec rstrict false 200 m u = Exec.Ok (r, k) [] -> RspOctets rstrict m u r k.
Proof. intros E. pose proof (resp_exec_sound _ _ _ _ _ _ _ _ E) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (x & E' & W). rewrite app_nil_r in E'. now subst x. Qed.
Theorem bare_framed : Framed gz.
Proof. exists (B "HEAD"), CClose. apply octets_by. vm_compute. reflexivity. Qed.
Lemma bare_settled t : Settled (bare1 ++ t) gz (B "GET").
Proof. exists (firstn 4 bare1), (XsAnswer 0 [gz] true), (XsWrite chead :: t). split; [reflexivity|]. split; [now left|vm_compute; reflexivity]. Qed.
Theorem bare_open : wrote_ bare1 = stop gz /\ forall z, ~ Commits bare1 gz z Whole.
Proof.
  split; [vm_compute; reflexivity|]. intros z. destruct bare_run as [(b & R) _]. apply run_embeds in R. apply (no_end_yet _ _ _ _ _ _ _ _ z R (bare_settled []) bare_close).
  intros I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
Qed.
Theorem bare_shut : Commits bare2 gz (stop gz) Whole.
Proof.
  replace (stop gz) with (Nat.min (stop gz) (wrote_ bare2)) by (vm_compute; reflexivity). apply (end_then _ _ (B "GET") bare_r (bare_settled [XsShut])); [|apply Nat.ltb_lt; vm_compute; reflexivity|apply in_or_app; right; now left].
  replace (put_of bare2 gz) with chead by (vm_compute; reflexivity). exact bare_close.
Qed.
Theorem bare_fine : Core (Wire bare3).
Proof.
  destruct bare_run as (_ & _ & (b & R)). apply run_embeds in R. apply (hop_is _ _ _ (solid_std _) _ _ R). split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|]. split.
  - intros g l s i a z f s' [[= <- <- <-]|[]] [[= <- <- <- <- <-]|[]] _. split; [reflexivity|]. split; [reflexivity|]. split; [intros _; vm_compute; reflexivity|]. apply Nat.leb_le. vm_compute. reflexivity.
  - intros g s i z s' [[= <- <-]|[]] [[= <- <- <-]|[]] _. reflexivity.
Qed.

(** ** Whole without a close *)
Definition gh := mkRinst 0 0 got_h front_h 0.
Definition to_head : list xev := [XcStart 0 ask_h txt_h 0; XcWrite txt_h; XsArrive txt_h; XsTake 0 (Took ask_h) 0 (len txt_h) Reading false; XsAnswer 0 [gh] false; XsWrite front_h].
Theorem head_now : Commits to_head gh (len front_h) Whole /\ ~ In XsShut to_head.
Proof.
  split; [|intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I]. apply (C_done to_head gh (B "HEAD") CKeep); [|exact front_text|apply Nat.leb_le; vm_compute; reflexivity].
  exists (firstn 4 to_head), (XsAnswer 0 [gh] false), [XsWrite front_h]. split; [reflexivity|]. split; [now left|vm_compute; reflexivity].
Qed.
Definition zero_t : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: 0"; []].
Definition g0 := mkRinst 0 0 (mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "0")] [] []) zero_t 0.
Definition to_none : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [g0] false; XsWrite zero_t].
Theorem none_now : Commits to_none g0 (len zero_t) Whole /\ ~ In XsShut to_none.
Proof.
  split; [|intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I]. apply (C_done to_none g0 (B "GET") CKeep); [|apply octets_by; vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity].
  exists (firstn 4 to_none), (XsAnswer 0 [g0] false), [XsWrite zero_t]. split; [reflexivity|]. split; [now left|vm_compute; reflexivity].
Qed.
