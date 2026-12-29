(** * IV-XII-A, IV949 (file DeltaForkEx): one execution, four futures

    A client has written the header section of a POST and two of the five
    octets of its body; the server has read that far, said 100, and the
    client has read the 100.  From one and the same execution of HF-X with
    this history there go on:

    - [complete]: the rest of the body comes in, the server takes the
      request and only then answers it, the client reads the answer;
    - [answered]: the server answers early, and the client reads the answer
      while the request is still not taken; from there
      - [discarded]: the server reads the rest of the body and takes the
        request, and
      - [reused]: after that the same request comes once more on the
        connection and has its own answer;
    - [closed]: the server answers early and ends the connection; the
      request is never taken, whatever comes later.

    The prefix is fixed before any of the four.  The texts are those of the
    models of IV-X: [ser] of the client, nginx's 100 and nginx's response
    with and without keep-alive ([HccCloseWit.rep]).

    [same_texts_apart]: in [reused] the two requests have the same octets
    and the two final answers too; their numbers and places differ, and stay.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require SNTarget.
From FvHttp Require Import Bytes Grammar Spec Mono Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst H1Ser QAFrame QAPace.
From IVLife Require Import RespText NgxRespText NgxInterim HccInterimWit HccCloseWit.
From IVLife Require HapForward HccView.
From IVDelta Require Import DeltaText DeltaCover DeltaDuo DeltaMute DeltaUp.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition p1 : request * bytes := (q_exp, ser q_exp).
Definition mt : bytes := req_method q_exp.
Definition c100 (k : nat) : itm := Itm k false go_rsp s100 false.
Definition ans (k : nat) (keep : bool) : itm := Itm k true (ngx_rsp mt (rep keep)) (ngx_text mt (rep keep)) (negb keep).
Definition hl : nat := Eval vm_compute in head_size p1.                   (* the header section *)
Definition ql : nat := Eval vm_compute in len (ser q_exp).
Definition il : nat := Eval vm_compute in len s100.
Definition al : nat := Eval vm_compute in len (ngx_text mt (rep true)).
Definition cl : nat := Eval vm_compute in len (ngx_text mt (rep false)).

(** The counts. *)
Definition part : duo := Duo (hl + 2) (hl + 2) 0 true (hl + 2) 1 il il 1.
Definition taken_first : duo := Duo ql ql 1 false ql 1 il il 1.            (* taken, not answered *)
Definition complete : duo := Duo ql ql 1 false ql 2 (il + al) (il + al) 2.
Definition answered : duo := Duo (hl + 2) (hl + 2) 0 true (hl + 2) 2 (il + al) (il + al) 2.
Definition discarded : duo := complete.
Definition reused : duo := Duo (ql + ql) (ql + ql) 2 false (ql + ql) 3 (il + al + al) (il + al + al) 3.
Definition closed : duo := Duo (hl + 2) (hl + 2) 0 true (hl + 2) 2 (il + cl) (il + cl) 2.

Section Ex.
Variables (cd : ccfg) (sd : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist sd = true) (Lv : k_lv sd = Must).

Lemma q_ok : ser_ok q_exp = true. Proof. vm_compute. reflexivity. Qed.
Lemma q_dom : HccView.Dom SNTarget.cxh q_exp. Proof. split; vm_compute; reflexivity. Qed.
Lemma asks_all qs : (forall q, In q qs -> q = p1) -> Asks sd qs head_size.
Proof.
  intros H q I. rewrite (H q I). cbn [fst snd p1]. destruct (dom_reads _ _ q_dom q_ok) as (O & Ps). split; [exact O|]. split; [exact (persists_any _ _ q_ok Ps)|]. split; [vm_compute; reflexivity|].
  destruct (head_front _ _ _ O ltac:(vm_compute; reflexivity)) as (H1 & _). split; [exact H1|]. split; [apply Nat.leb_le; vm_compute; reflexivity|vm_compute; lia].
Qed.
Lemma nc : bytes_eqb mt s_CONNECT = false. Proof. vm_compute. reflexivity. Qed.
Lemma ans_says k keep : RspOctets rstrict mt (i_txt (ans k keep)) (i_rsp (ans k keep)) (go (i_cl (ans k keep))).
Proof. pose proof (ngx_item mt (rep keep) (rep_ok keep) nc) as I. destruct keep; exact I. Qed.
Lemma says_list qs es : (forall j it, nth_error es j = Some it -> i_no it = fins es j /\ i_no it < len qs /\ (it = c100 (i_no it) \/ it = ans (i_no it) true \/ it = ans (i_no it) false /\ S j = len es)) ->
  (forall q, In q qs -> q = p1) -> Says qs es.
Proof.
  intros H Q j it E. destruct (H j it E) as (N & L & D). split; [exact N|]. destruct (nth_error qs (i_no it)) as [q|] eqn:Eq; [|apply nth_error_None in Eq; lia]. pose proof (Q q (nth_error_In _ _ Eq)) as ->. split; [|split].
  - exists p1. split; [reflexivity|]. destruct D as [->|[->|(-> & _)]]; [exact (s100_item mt)|exact (ans_says _ true)|exact (ans_says _ false)].
  - destruct D as [->|[->|(-> & _)]]; [repeat split| |]; apply Nat.leb_le; vm_compute; reflexivity.
  - intros C. destruct D as [X|[X|(_ & X)]]; [rewrite X in C; discriminate C|rewrite X in C; discriminate C|exact X].
Qed.

Lemma few {A : Type} (P : nat -> A -> Prop) (l : list A) : (fix go k l := match l with [] => True | x :: l => P k x /\ go (S k) l end) 0 l -> forall j x, nth_error l j = Some x -> P j x.
Proof.
  enough (H : forall l k, (fix go k l := match l with [] => True | x :: l => P k x /\ go (S k) l end) k l -> forall j x, nth_error l j = Some x -> P (k + j) x) by (intros X j x E; exact (H l 0 X j x E)).
  clear. induction l as [|y l IH]; intros k X [|j] x E; try discriminate E; destruct X as (X & Y); [injection E as <-; rewrite Nat.add_0_r; exact X|]. rewrite Nat.add_succ_r. exact (IH (S k) Y j x E).
Qed.
Ltac number := first [lia | apply Nat.leb_le; vm_compute; reflexivity | vm_compute; reflexivity].
Ltac fits := split; [split; number|split; [number|split; number]|number|cbn [u_body]; first [discriminate|intros _; exists p1; split; [reflexivity|number]]|split; [number|unfold part, taken_first, complete, answered, reused, closed; cbn [u_gen u_done u_body]; intros j it Lj E; revert E; do 4 (destruct j as [|j]; [first [exfalso; lia|intros [= <-]; cbn; auto; lia]|]); exfalso; lia]|split; [number|unfold part, taken_first, complete, answered, reused, closed; cbn [u_gen]; intros j Lj; do 4 (destruct j as [|j]; [first [exfalso; lia|number]|]); exfalso; lia]|split; [split; number|number]].
Ltac before := split; [split; number|split; number|split; number|unfold Onward; cbn [u_done u_body u_at]; first [left; number|right; split; [reflexivity|]; first [left; split; [reflexivity|number]|right; split; reflexivity]]|vm_compute; first [discriminate|auto]|vm_compute; first [discriminate|auto]|cbn [u_gen u_done pred]; unfold part, taken_first, complete, answered, reused, closed; cbn [u_gen u_done pred]; intros it L E F; first [exfalso; lia|vm_compute in E; injection E as <-; first [discriminate F|cbn; lia]]].

Definition es0 : list itm := [c100 0].
Definition es1 : list itm := [c100 0; ans 0 true].
Definition es2 : list itm := [c100 0; ans 0 true; ans 1 true].
Definition esc : list itm := [c100 0; ans 0 false].
Local Abbreviation AT qs es := (At cd sd qs head_size es).

Lemma ones qs : (forall q, In q qs -> q = p1) -> forall q, In q qs -> q = p1. Proof. auto. Qed.
Lemma one_p : forall q, In q [p1] -> q = p1. Proof. intros q [<-|[]]. reflexivity. Qed.
Lemma two_p : forall q, In q [p1; p1] -> q = p1. Proof. intros q [<-|[<-|[]]]; reflexivity. Qed.
Lemma says0 : Says [p1] es0. Proof. apply says_list; [|exact one_p]. apply few. cbn. repeat split; auto. Qed.
Lemma says1 : Says [p1] es1. Proof. apply says_list; [|exact one_p]. apply few. cbn. repeat split; auto. Qed.
Lemma saysc : Says [p1] esc. Proof. apply says_list; [|exact one_p]. apply few. cbn. repeat split; auto. Qed.
Lemma says2 : Says [p1; p1] es2. Proof. apply says_list; [|exact two_p]. apply few. cbn. repeat split; auto. Qed.

Lemma part_fits : Fits [p1] head_size es0 part. Proof. fits. Qed.
Lemma taken_fits : Fits [p1] head_size es1 taken_first. Proof. fits. Qed.
Lemma complete_fits : Fits [p1] head_size es1 complete. Proof. fits. Qed.
Lemma answered_fits : Fits [p1] head_size es1 answered. Proof. fits. Qed.
Lemma closed_fits : Fits [p1] head_size esc closed. Proof. fits. Qed.
Lemma reused_fits : Fits [p1; p1] head_size es2 reused. Proof. fits. Qed.

(** The execution [g] is there first; each future is some [d] behind it. *)
Theorem four_futures : exists g b x y, AT [p1] es0 g b x y part /\
  (exists d b1 x1 y1, AT [p1] es1 (g ++ d) b1 x1 y1 taken_first /\ exists d' b2 x2 y2, AT [p1] es1 ((g ++ d) ++ d') b2 x2 y2 complete) /\
  (exists d b1 x1 y1, AT [p1] es1 (g ++ d) b1 x1 y1 answered /\ exists d' b2 x2 y2, AT [p1] es1 ((g ++ d) ++ d') b2 x2 y2 discarded /\
     exists d'' b3 x3 y3, AT [p1; p1] es2 (((g ++ d) ++ d') ++ d'') b3 x3 y3 reused) /\
  (exists d b1 x1 y1, AT [p1] esc (g ++ d) b1 x1 y1 closed /\ forall u b2, XRun cd sd (erase (g ++ d) ++ u) b2 -> takes u = [] /\ gens u = [] /\ begun u = []).
Proof.
  destruct (lead cd sd [p1] head_size es0 P1 P2 Lv (asks_all _ one_p) says0 _ _ _ _ _ part (lead_start cd sd [p1] head_size es0) (none_fits [p1] head_size es0) part_fits ltac:(before)) as (g & b & x & y & A).
  cbn [app] in A. exists g, b, x, y. split; [exact A|].
  pose proof (at_more cd sd head_size [p1] [] es0 [ans 0 true] _ _ _ _ _ A) as A1. pose proof (at_more cd sd head_size [p1] [] es0 [ans 0 false] _ _ _ _ _ A) as Ac.
  pose proof (fits_more head_size [p1] [] es0 [ans 0 true] _ part_fits) as F1. pose proof (fits_more head_size [p1] [] es0 [ans 0 false] _ part_fits) as Fc. cbn [app] in A1, Ac, F1, Fc.
  split; [|split].
  - destruct (lead cd sd _ _ _ P1 P2 Lv (asks_all _ one_p) says1 _ _ _ _ _ taken_first A1 F1 taken_fits ltac:(before)) as (d & b1 & x1 & y1 & B). exists d, b1, x1, y1. split; [exact B|].
    exact (lead cd sd _ _ _ P1 P2 Lv (asks_all _ one_p) says1 _ _ _ _ _ complete B taken_fits complete_fits ltac:(before)).
  - destruct (lead cd sd _ _ _ P1 P2 Lv (asks_all _ one_p) says1 _ _ _ _ _ answered A1 F1 answered_fits ltac:(before)) as (d & b1 & x1 & y1 & B). exists d, b1, x1, y1. split; [exact B|].
    destruct (lead cd sd _ _ _ P1 P2 Lv (asks_all _ one_p) says1 _ _ _ _ _ discarded B answered_fits complete_fits ltac:(before)) as (d' & b2 & x2 & y2 & C). exists d', b2, x2, y2. split; [exact C|].
    pose proof (at_more cd sd head_size [p1] [p1] es1 [ans 1 true] _ _ _ _ _ C) as C'. pose proof (fits_more head_size [p1] [p1] es1 [ans 1 true] _ complete_fits) as F'. cbn [app] in C', F'.
    exact (lead cd sd _ _ _ P1 P2 Lv (asks_all _ two_p) says2 _ _ _ _ _ reused C' F' reused_fits ltac:(before)).
  - destruct (lead cd sd _ _ _ P1 P2 Lv (asks_all _ one_p) saysc _ _ _ _ _ closed Ac Fc closed_fits ltac:(before)) as (d & b1 & x1 & y1 & B). exists d, b1, x1, y1. split; [exact B|].
    destruct B as (m & dd & -> & _ & (P & _) & _). intros u b2 R. pose proof (pace_run _ _ _ _ _ _ P) as R1.
    destruct (shut_silent _ _ _ _ _ _ R1 ltac:(vm_compute; discriminate) R) as (T & G & _). destruct (closed_silent _ _ _ _ _ _ R1 ltac:(vm_compute; reflexivity) R) as (N & _). auto.
Qed.
End Ex.

(** Two equal requests and two equal answers on one connection. *)
Theorem same_texts_apart cd sd g b x y : At cd sd [p1; p1] head_size es2 g b x y reused ->
  exists r1 r2 a1 a2, nth_error (begun (erase g)) 0 = Some r1 /\ nth_error (begun (erase g)) 1 = Some r2 /\ nth_error (gens (erase g)) 1 = Some a1 /\ nth_error (gens (erase g)) 2 = Some a2 /\
    qi_text r1 = qi_text r2 /\ qi_req r1 = qi_req r2 /\ ri_text a1 = ri_text a2 /\ ri_rsp a1 = ri_rsp a2 /\
    qi_num r1 = 0 /\ qi_num r2 = 1 /\ qi_at r1 < qi_at r2 /\ ri_group a1 = 0 /\ ri_group a2 = 1 /\ ri_at a1 < ri_at a2.
Proof.
  intros (m & d & _ & V & (_ & [B _ G _ _]) & _). destruct V as [V1 V2 V3 _ _ _ _ _ _ _ _ _ _]. assert (m = 2) as ->.
  { cbn [u_sent u_in u_done reused len] in *. destruct m as [|[|[|m]]]; [| |reflexivity|lia]; exfalso; assert (X : U [p1; p1] 1 < U [p1; p1] 2) by (apply Nat.ltb_lt; vm_compute; reflexivity); [assert (Y : U [p1; p1] 0 <= U [p1; p1] 1) by (apply at_mono; lia)|]; lia. }
  rewrite B, G. do 4 eexists. repeat (split; [reflexivity|]). repeat split; apply Nat.ltb_lt; vm_compute; reflexivity.
Qed.
