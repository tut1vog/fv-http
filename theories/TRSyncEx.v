(** * SD-TR: executions, in step and out of step

    - [old_length_in_step], [same_seen_in_step], [refused_in_step],
      [stray_in_step], [astray_out]: the executions of [TRMakeEx], sorted
      again.  An old length on a HEAD answer, a coding that is not the one
      of what was made, a recoding, content of the gateway's own: in step,
      right or not.  The answer to another exchange: out of step.
    - [same_octets_apart]: two executions with the same octets on every
      connection and in every answer; one is right in all, the other is
      Desync, for the answer was made of the response to the other
      exchange.
    - [made_or_taken]: the same answer, made up by the gateway (in step,
      not right) and taken from another exchange (Desync).
    - [status_roles], [method_roles], [length_roles]: one element, two
      roles.  It is a matter of the core where it says how far a message
      goes or whether the exchange is over, and of content elsewhere.
    - [order_disputed]: the origin answers out of order and the gateway
      pairs by the octets.  [TRJoint.Good] accepts, [TransactionLink] does
      not.  A constructed history, not a reachable execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFClientRead HFAssoc HFDuplexEx HFClientConn HFFlowEx HFExpectConnEx HFMultiEx HFXRun HFXInst HFXPairEx XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJointEx TRMake TRMakeObs TRMakeJudge TRMakeEx TRMakeRev TRSync TRSyncMake.
From FvHttp Require UFinalI.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope.
Set Default Goal Selector "!".
Local Definition B (s : String.string) : bytes := String.list_byte_of_string s.
Local Abbreviation len := List.length.
Local Abbreviation J2 := [head_q; get_q].
Local Abbreviation R2 := (TRMake.Realizes J2 shelf editor).

(** ** The executions of [TRMakeEx], sorted again (TR70) *)
Lemma one_in_step shop (P : Proper J2 shop) able i o out : TRMake.Reached J2 shop able (ended_ i o out) -> SameKind (done_conv J2 shop (ended_ i o out) (Give i 0 o out)) -> InStep (TRMake.Realizes J2 shop able) (ended_ i o out).
Proof. intros (h & R) K. exists h. split; [exact R|]. apply (sync_is _ _ _ P _ _ R). intros g [<-|[]]. split; [reflexivity|exact K]. Qed.
Lemma crossed_out able o out : TRMake.Reached J2 shelf able (TRMakeEx.crossed o out) -> Desync (TRMake.Realizes J2 shelf able) (TRMakeEx.crossed o out).
Proof. intros (h & R). apply (desync_is _ _ _ proper_shelf _ _ R). intros S. destruct (proj1 (sync_is _ _ _ proper_shelf _ _ R) S _ (or_introl eq_refl)) as [M _]. discriminate M. Qed.
(** An execution in step of which no history is right on what is told. *)
Definition OnlyTold {X} (R : X -> hist -> Prop) (e : X) : Prop := InStep R e /\ forall May, ~ CommunicationIntegrity R May e.
Lemma not_right able e : ~ ExOK J2 shelf able e -> forall May, ~ CommunicationIntegrity (TRMake.Realizes J2 shelf able) May e.
Proof. intros N May (h & R & S & [Rp Fs _]). apply N. exists h. split; [exact R|]. apply (good_in_step _ _ _ proper_shelf _ _ R). auto. Qed.
(** The old length on a HEAD answer, and a coding that is not the one of
    what was made: both ends agree on every message and every exchange. *)
Theorem old_length_in_step : OnlyTold R2 (ended_ asks_head (Made in_gzip) kept5).
Proof. destruct old_length_reached as (R & _ & N & _). split; [now apply (one_in_step _ proper_shelf)|exact (not_right _ _ N)]. Qed.
Theorem same_seen_in_step : InStep R2 right_e /\ OnlyTold R2 wrong_e.
Proof. destruct same_seen as (R & W & _ & _ & N & _). split; [now apply (one_in_step _ proper_shelf)|]. split; [now apply (one_in_step _ proper_shelf)|exact (not_right _ _ N)]. Qed.
(** Refused by v0.2, and in step: the recoding that is described as it is,
    and content that the gateway made up. *)
Theorem refused_in_step i : i < 2 -> let e := ended_ i (Made in_br) (edit (jobq J2 i) (shelf (jobq J2 i)) (Made in_br) New New) in
  InStep (TRMake.Realizes J2 shelf careful) e /\ UFinalI.FViol (TRMakeObs.see J2 shelf e false).
Proof. intros L e. destruct (recoding_refused i L) as (R & _ & V). split; [|exact V]. apply (one_in_step _ proper_shelf); [exact R|]. destruct i as [|[|i]]; [reflexivity|reflexivity|lia]. Qed.
Definition stray_e := ended_ asks_get (Made stray) (edit get_q (shelf get_q) (Made stray) New New).
Theorem stray_in_step : InStep (TRMake.Realizes J2 shelf careful) stray_e /\ ~ CommunicationIntegrity (TRMake.Realizes J2 shelf careful) (Derived table) stray_e.
Proof.
  destruct stray_passes as (R & _ & _). split; [now apply (one_in_step _ proper_shelf)|]. intros (h & H & S & [Rp Fs Mk]). apply (proj2 revised_apart h H). split; [|exact Mk]. apply (good_in_step _ _ _ proper_shelf _ _ H). auto.
Qed.
(** The answer to another exchange is out of step, whatever it says. *)
Theorem astray_out : Desync R2 astray /\ Desync R2 astray5.
Proof. split; apply crossed_out; apply run_crossed; [now exists Old, Old|now exists New, Old]. Qed.

(** ** The same octets, another exchange (TR69) *)
Section Two.
Variables (q1 q2 : request) (shop : request -> response).
Definition any_way (_ : request) (_ : response) (_ : op) (_ : response) : Prop := True.
Local Abbreviation jobs := [q1; q2].
Hypothesis P : Proper jobs shop.
Local Abbreviation RR := (TRMake.Realizes jobs shop any_way).
(** Both exchanges sent, served and read; the first is answered, from the
    [k]-th response. *)
Definition two_done (k : nat) (o : op) (out : response) : ex := Ex [0; 1] 2 2 [Give 0 k o out].
Definition both_done : list mv := [MSend_ 0; MSend_ 1; MServe; MServe; MFetch; MFetch].
Definition two_hist (k : nat) (o : op) (out : response) : hist :=
  [turn_of jobs shop x_start (MSend_ 0); turn_of jobs shop (Ex [0] 0 0 []) (MSend_ 1); turn_of jobs shop (Ex [0; 1] 0 0 []) MServe; turn_of jobs shop (Ex [0; 1] 1 0 []) MServe;
   turn_of jobs shop (Ex [0; 1] 2 0 []) MFetch; turn_of jobs shop (Ex [0; 1] 2 1 []) MFetch; turn_of jobs shop (Ex [0; 1] 2 2 []) (MGive (Give 0 k o out))].
Lemma two_run k o out : k < 2 -> RR (two_done k o out) (two_hist k o out).
Proof.
  intros L. unfold two_hist, two_done.
  assert (R0 : RR x_start []) by constructor.
  assert (R1 : RR (Ex [0] 0 0 []) ([] ++ [turn_of jobs shop x_start (MSend_ 0)])) by (eapply Re_more; [exact R0|]; apply (S_send _ _ _ x_start 0); [cbn; lia|intros []]).
  assert (R2 : RR (Ex [0; 1] 0 0 []) (([] ++ [turn_of jobs shop x_start (MSend_ 0)]) ++ [turn_of jobs shop (Ex [0] 0 0 []) (MSend_ 1)])) by (eapply Re_more; [exact R1|]; apply (S_send _ _ _ (Ex [0] 0 0 []) 1); [cbn; lia|intros [E|[]]; discriminate E]).
  pose proof (Re_more _ _ _ _ _ _ _ R2 (S_serve _ _ _ (Ex [0; 1] 0 0 []) (ltac:(cbn; lia)))) as R3.
  pose proof (Re_more _ _ _ _ _ _ _ R3 (S_serve _ _ _ (Ex [0; 1] 1 0 []) (ltac:(cbn; lia)))) as R4.
  pose proof (Re_more _ _ _ _ _ _ _ R4 (S_fetch _ _ _ (Ex [0; 1] 2 0 []) (ltac:(cbn; lia)))) as R5.
  pose proof (Re_more _ _ _ _ _ _ _ R5 (S_fetch _ _ _ (Ex [0; 1] 2 1 []) (ltac:(cbn; lia)))) as R6.
  refine (Re_more _ _ _ _ _ _ _ R6 (S_give _ _ _ (Ex [0; 1] 2 2 []) (Give 0 k o out) _ _ _ _)); [now left|intros []|exact L|exact I].
Qed.
Lemma two_step k o out : k < 2 -> final_ (h1rsp out) -> final_ (h1rsp (shop q1)) -> (Desync RR (two_done k o out) <-> k = 1).
Proof.
  intros L F F1. pose proof (two_run k o out L) as R. rewrite (desync_is _ _ _ P _ _ R), (sync_is _ _ _ P _ _ R). split.
  - intros N. destruct k as [|[|k]]; [|reflexivity|lia]. exfalso. apply N. intros g [<-|[]]. split; [reflexivity|]. unfold SameKind. cbn [done_conv cv_in cv_out gv_out]. unfold final_ in *. rewrite F. exact F1.
  - intros -> S. destruct (S _ (or_introl eq_refl)) as [M _]. discriminate M.
Qed.
(** All that is on the wires, and what is written to whom, is the same
    for both sources. *)
Theorem two_alike k k' o o' out : (forall c, wire c (two_hist k o out) = wire c (two_hist k' o' out)) /\ map (fun v => (cv_to v, cv_out v)) (convs (two_hist k o out)) = map (fun v => (cv_to v, cv_out v)) (convs (two_hist k' o' out)).
Proof. split; [intros c; reflexivity|reflexivity]. Qed.
End Two.
(** Two requests for the same, and the same response to both.  Every octet
    of the two executions is the same.  In the one the first exchange has
    its own response, and all is right; in the other it has the response
    to the second. *)
Theorem same_octets_apart : let R := TRMake.Realizes [get_q; get_q] shelf any_way in let e := two_done 0 Relay_ (shelf get_q) in let e' := two_done 1 Relay_ (shelf get_q) in
  R e (two_hist get_q get_q shelf 0 Relay_ (shelf get_q)) /\ R e' (two_hist get_q get_q shelf 1 Relay_ (shelf get_q)) /\
  (forall c, wire c (two_hist get_q get_q shelf 0 Relay_ (shelf get_q)) = wire c (two_hist get_q get_q shelf 1 Relay_ (shelf get_q))) /\
  CommunicationIntegrity R (Derived table) e /\ Desync R e'.
Proof.
  assert (P : Proper [get_q; get_q] shelf) by (intros q I; apply proper_shelf; destruct I as [<-|[<-|[]]]; right; now left).
  intros R e e'. pose proof (two_run get_q get_q shelf 0 Relay_ (shelf get_q) (ltac:(lia))) as H. split; [exact H|]. split; [apply two_run; lia|]. split; [intros c; reflexivity|]. split; [|now apply (two_step _ _ _ P); [lia|reflexivity|reflexivity|]].
  exists (two_hist get_q get_q shelf 0 Relay_ (shelf get_q)). split; [exact H|].
  assert (F : Faithful (done_conv [get_q; get_q] shelf e (Give 0 0 Relay_ (shelf get_q)))) by exact (same_faithful 0 (0, 0) (shelf get_q)).
  assert (G : Good (two_hist get_q get_q shelf 0 Relay_ (shelf get_q))) by (apply (good_is _ _ _ P _ _ H); intros g [<-|[]]; split; [reflexivity|exact F]).
  destruct (proj1 (good_in_step _ _ _ P _ _ H) G) as (S & Rp & Fs). split; [exact S|]. split; [exact Rp|exact Fs|]. intros v I. rewrite (says_convs _ _ _ _ _ H) in I. destruct I as [<-|[]]. exact I.
Qed.
(** The same answer, once made up by the gateway and once the response to
    another exchange: the first is a matter of content, the second is
    not.  Between them only the source differs. *)
Definition get_b := mkRequest (B "GET") (B "/b") (1, 1) [(B "Host", B "a")] [] [].
Definition shop2 (q : request) : response := if bytes_eqb (req_target q) (B "/b") then coded (B "other") else coded (B "hello").
Theorem made_or_taken : let R := TRMake.Realizes [get_q; get_b] shop2 any_way in let e := two_done 0 (Made stray) (coded (B "other")) in let e' := two_done 1 Relay_ (coded (B "other")) in
  TRMake.Reached [get_q; get_b] shop2 any_way e /\ TRMake.Reached [get_q; get_b] shop2 any_way e' /\
  (forall c, wire c (two_hist get_q get_b shop2 0 (Made stray) (coded (B "other"))) = wire c (two_hist get_q get_b shop2 1 Relay_ (coded (B "other")))) /\
  InStep R e /\ ~ CommunicationIntegrity R (Derived table) e /\ Desync R e'.
Proof.
  assert (P : Proper [get_q; get_b] shop2).
  { assert (T : forall m t r, resp_exec rstrict false 200 m t = Ok (r, CKeep) [] -> RspOctets rstrict m t r CKeep).
    { intros m t r E. pose proof (resp_exec_sound rstrict false 200 m t r [] CKeep E) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E' & W). rewrite app_nil_r in E'. subst u. exact W. }
    intros q [<-|[<-|[]]]; (split; [apply fine; vm_compute; reflexivity|]; split; [apply HFPersist.persists_iff; split; [vm_compute; reflexivity|left; cbn; lia]|]; split; [discriminate|]; split; [reflexivity|]; split; [vm_compute; reflexivity|]; split; [vm_compute; reflexivity|]; apply T; vm_compute; reflexivity). }
  intros R e e'. pose proof (two_run get_q get_b shop2 0 (Made stray) (coded (B "other")) (ltac:(lia))) as H. pose proof (two_run get_q get_b shop2 1 Relay_ (coded (B "other")) (ltac:(lia))) as H'.
  split; [eexists; exact H|]. split; [eexists; exact H'|]. split; [intros c; reflexivity|]. split; [|split].
  - exists (two_hist get_q get_b shop2 0 (Made stray) (coded (B "other"))). split; [exact H|]. apply (sync_is _ _ _ P _ _ H). intros g [<-|[]]. split; reflexivity.
  - intros (h & Rh & _ & [_ _ M]). specialize (M (done_conv [get_q; get_b] shop2 e (Give 0 0 (Made stray) (coded (B "other"))))). rewrite (says_convs _ _ _ _ _ Rh) in M. specialize (M (or_introl eq_refl)). destruct (M eq_refl _ _ eq_refl eq_refl) as (d & E1 & E2). vm_compute in E1, E2. congruence.
  - now apply (two_step _ _ _ P); [lia|reflexivity|reflexivity|].
Qed.

(** ** One element, two roles (TR72) *)
Definition deny : response := mkResponse (1, 1) 403 (B "Forbidden") up5 (B "hello") [].
Definition early_ : response := mkResponse (1, 1) 100 (B "Continue") [] [] [].
(** Status: another final status is a matter of what is told; an interim
    one where a final one was read leaves the exchange open for one end
    and closed for the other. *)
Theorem status_roles : let R := TRMake.Realizes J2 shelf any_way in let e out := ended_ asks_get Relay_ out in
  OnlyTold R (e deny) /\ TRMake.Reached J2 shelf any_way (e early_) /\ Desync R (e early_).
Proof.
  intros R e. assert (Rd : TRMake.Reached J2 shelf any_way (e deny)) by (apply run_one; [apply Nat.ltb_lt; reflexivity|exact I]). assert (Re : TRMake.Reached J2 shelf any_way (e early_)) by (apply run_one; [apply Nat.ltb_lt; reflexivity|exact I]).
  split; [|split; [exact Re|]].
  - split; [now apply (one_in_step _ proper_shelf)|]. apply not_right. intros G. apply (ok_one _ proper_shelf any_way) in G; [|exact Rd]. destruct (fa_told _ G Status (Says (H1Ser.dec 200)) (Says (H1Ser.dec 403)) I eq_refl eq_refl) as [X|X]; [vm_compute; discriminate|exact X|exact X].
  - destruct Re as (h & Rh). apply (desync_is _ _ _ proper_shelf _ _ Rh). intros S. destruct (proj1 (sync_is _ _ _ proper_shelf _ _ Rh) S _ (or_introl eq_refl)) as [_ K]. vm_compute in K. discriminate K.
Qed.
(** The method and the length: the same octets of the way back, with a
    Content-Length of five and nothing after the header section, are a
    whole response to HEAD and none to GET. *)
Theorem method_roles : EndAt (asked TREndEx.qh) 0 0 (len (lines five)) true /\ forall z fin, ~ EndAt (asked qa) 0 0 z fin.
Proof. split; [exact head_end|exact get_no_end]. Qed.
(** For GET the length says where the response ends: the same content
    under two lengths, two ends. *)
Definition with_length (n : nat) : bytes := lines [B "HTTP/1.1 200 OK"; B "Content-Length: " ++ H1Ser.dec n; []].
Definition got_len (n : nat) (c : bytes) : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", H1Ser.dec n)] c [].
Theorem length_roles : resp_exec rstrict false 200 (B "GET") (with_length 5 ++ B "hello") = Ok (got_len 5 (B "hello"), CKeep) [] /\
  resp_exec rstrict false 200 (B "GET") (with_length 3 ++ B "hello") = Ok (got_len 3 (B "hel"), CKeep) (B "lo") /\
  resp_exec rstrict false 200 (B "HEAD") (with_length 5) = Ok (got_len 5 [], CKeep) [] /\ resp_exec rstrict false 200 (B "HEAD") (with_length 3) = Ok (got_len 3 [], CKeep) [].
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Where the link asks more than attribution (TR67)
    The origin answers its second request first, and the gateway hands on
    each response by its octets.  By the octets all is right ([Good]); by
    the order on the connection, which is all that the two ends of an
    HTTP/1.1 connection have to pair responses with requests (RFC 9112
    §9.3.2), each is at the wrong exchange.  [Sync] refuses the history. *)
Theorem order_disputed : Real swapped /\ Good swapped /\ ~ TransactionLink swapped /\ ~ Sync swapped.
Proof.
  destruct out_of_order as (R & G & _). assert (N : ~ TransactionLink swapped).
  { intros (s & E & L). specialize (L (Conv 1 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra))). unfold Linked in L. cbn [cv_key cv_to] in L.
    assert (Lg : st_log s = match TRJointEx.log_of swapped with Some l => l | None => [] end) by (unfold TRJointEx.log_of; now rewrite E). rewrite Lg in L. destruct L as (y & N & O); [vm_compute; tauto|vm_compute; tauto|]. vm_compute in N. injection N as <-. vm_compute in O. discriminate O. }
  split; [exact R|]. split; [exact G|]. split; [exact N|]. intros S. exact (N (sy_link _ S)).
Qed.
