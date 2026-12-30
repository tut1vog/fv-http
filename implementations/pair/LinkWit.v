(** * IV1260, IV1261 (file LinkWit): the theorems of [WholeLinks] have cases,
      and what is on record decides

    The history is that of [WholeWit.whole_two]: a client sends a HEAD and a
    POST on one connection through the proxy to the origin, and reads both
    responses.

    - [link_two] (IV1260): with the records of [WholeLinks] it is an execution
      of [TRLink.JRun], in which the client uses octet [n1], the first of the
      second response, for its second request.  That octet has a list on
      record which is not empty, and what is in it was made by the origin
      for the request that was sent for that one.  There is no desync;
    - [link_wrong] (IV1261): the same history, moment by moment, with one
      thing changed: for the octets from [n1] on it is put on record that they
      were taken from octet 0 of the connection to the origin, wherever
      something was taken.  That one had come, so it is an execution of
      [TRLink.JRun] still, with every octet on record.  And it is a desync.

    So a wrong taking is not kept out by what an execution is: neither
    [ConnRun.Goes_on] nor [TRLink.JRun] asks if it is right; [whole_sd21] does.
    It shows a record that would be wrong, and no fault of nginx.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRCommon TROrigin TRDesync TRRelay TRLink TRLinkDuty.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require NgxProxy.
From DMJoint Require PairRun PairTwo.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientRun ConnSide ConnRun WholeConn LinkRun WholeLinks WholeWit.
From IVPair Require WholeLined PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Import PairRun PairTwo.
Set Default Goal Selector "!".
Local Abbreviation to_client := (Line Down ToClient).

Section WIT.
Variables (ro : rrole) (lv : level).
Local Abbreviation cw := (cw ro lv).
Local Abbreviation whole := (whole cdp cdr hostb).
Local Abbreviation says := (Whole_says cw cdp cdr hostb).
Local Abbreviation a := (front_ cw cdp cdr hostb).
Local Abbreviation b := (rear_ cw cdp cdr hostb).
Lemma host_there : hostb <> []. Proof. discriminate. Qed.
Local Abbreviation Dom := (Domain_w cdp cdr hostb).
Local Abbreviation Whist := (whist cw cdp cdr hostb).

(** The wrong record: from [n1] on, all is from octet 0. *)
Definition first_only (l : list (nat * (unit * nat))) : list (nat * (unit * nat)) := map (fun x => (fst x, (tt, 0))) l.
Definition wrong_w (h : nat -> whole) (k p : nat) : option (list (nat * (unit * nat))) := Some (if n1 <=? p then first_only (taken_w cdp cdr hostb h k) else taken_w cdp cdr hostb h k).
Definition wrong_links (h : nat -> whole) (n : nat) : list (TRLink.jev a b) :=
  links whole says (wstart cdp cdr hostb) (wstep cw cdp cdr hostb) Dom is_down is_up h 1 (sent_w cdp cdr hostb h) (wrong_w h) n.
Local Abbreviation right_links h n := (whole_links cw cdp cdr hostb 1 h n).

Section THIS.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : Whist h M) (Do : Dom (h M)) (La : Last (h M)).
Local Abbreviation Po := (whole_possible cw cdp cdr hostb cdp_contracts h M H Do 1 (le_n 1)).
Local Abbreviation Ch := (whole_chained cw cdp cdr hostb h M H Do 1 (le_n 1)).
Local Abbreviation Go := (goes_w cw cdp cdr hostb h M H Do).
Local Abbreviation Ls := (whole_lin cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting).
Local Abbreviation Fs := (fun l u R _ => whole_fir cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting l u R).
Local Abbreviation Da := (whole_dask cw cdp cdr hostb).
Local Abbreviation Dg := (whole_dgen cw cdp cdr hostb).
Local Abbreviation Ou := (fun u => ex_intro _ u eq_refl : is_up (Up u)).
Lemma wrong_possible : Possible whole says h 1 (sent_w cdp cdr hostb h) (wrong_w h) (S M).
Proof.
  destruct Po as [P1 P2]. constructor; [exact P1|]. intros k p l u y q K E I Nw. unfold wrong_w in E. destruct (n1 <=? p); injection E as <-; [|exact (P2 k p _ u y q K eq_refl I Nw)].
  apply in_map_iff in I as ([u' [y' q']] & [= -> _ <-] & I). destruct (P2 k p _ u y' q' K eq_refl I Nw) as (U & k' & K' & A). split; [exact U|]. exists k'. split; [exact K'|].
  destruct A as [A|[]]. left. unfold PairFacts.jsays in *. cbn [PairFacts.says] in *. lia.
Qed.
Lemma wrong_run n : n <= S M -> TRLink.JRun a b (wrong_links h n).
Proof. exact (links_run _ _ _ _ _ is_down is_up Ls Fs h 1 _ _ (S M) Go eq_refl Ou wrong_possible n). Qed.
Lemma wrong_record n : n <= S M -> TRLink.On_record a b (wrong_links h n).
Proof.
  intros L. split.
  - intros x p R. apply (rec_at _ _ _ _ _ is_down is_up Ls Fs h 1 _ _ (S M) Go eq_refl n x p None L) in R as (k & _ & E & _). discriminate E.
  - intros u j R. apply (sent_at _ _ _ _ _ is_down is_up h 1 _ _ (S M) n u j None L) in R as (k & K & U & E & Nw). destruct (ch_sent _ _ _ _ _ _ _ Ch k u j ltac:(lia) U Nw) as (i & Q & _). congruence.
Qed.
Lemma said f : client_facts cw WholeWit.t3 (kof WholeWit.t3) f -> says (h M) f.
Proof. destruct La as (Et & Ek & _). intros X. right. rewrite Et, Ek. exact X. Qed.
Lemma now_told f : says (h M) f -> told whole says (seen whole h (S M)) M f. Proof. intros X. apply told_at. split; [apply Nat.lt_succ_diag_r|exact X]. Qed.
Local Abbreviation any_links sent took n := (links whole says (wstart cdp cdr hostb) (wstep cw cdp cdr hostb) Dom is_down is_up h 1 sent took n).
Lemma sdn sent took n : TRLink.g_side a (TRLink.dn a b (any_links sent took n)) = conn_side (told whole says (seen whole h n)) Down.
Proof. exact (side_dn whole says _ _ _ is_down is_up h 1 sent took n). Qed.
Lemma sup sent took n : 0 < n -> TRLink.g_side b (TRLink.ups a b 0 (any_links sent took n)) = conn_side (told whole says (seen whole h n)) (Up 0).
Proof. exact (side_up whole says _ _ _ is_down is_up h 1 sent took 0 n (le_n 1)). Qed.
(** The client uses octet [n1] for its second request. *)
Lemma used_second (sent : nat -> nat -> nat -> option (TROrigin.Origin nat)) took : TRRelay.s_takes (TRLink.g_side a (TRLink.dn a b (any_links sent took (S M)))) tt n1 1.
Proof.
  rewrite sdn. cbn [conn_side TRRelay.s_takes]. exists M, 1, n1, (n1 + n2), Complete, true. split; [|split; [vm_compute; lia|]]; apply now_told, said.
  - left. split; [reflexivity|]. exists 1. vm_compute. reflexivity.
  - left. exists n1, (n1 + n2), true. vm_compute. reflexivity.
Qed.
Lemma second_taken k : k <= M -> Newly whole h (Made_at_ whole says n1) k -> exists q, In (0, (tt, q)) (taken_w cdp cdr hostb h k).
Proof.
  intros K Nw. destruct La as (_ & _ & Bo). assert (So : says (h M) (Source 1 0 1)) by (left; unfold PairFacts.jsays; cbn [PairFacts.says]; rewrite (bo_src _ Bo); right; left; reflexivity).
  destruct (source_first cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 1 0 1 So) as (x & z & g & fin & P & Q). assert (x = n1) as ->; [|exact (Q k K Nw)].
  destruct P as [P|P]; [|destruct P]. unfold PairFacts.jsays in P. cbn [PairFacts.says put] in P. unfold resp_at in P. rewrite (proj1 (bo_down _ Bo)) in P. vm_compute in P. injection P as <- _ _ _. reflexivity.
Qed.
Lemma right_case : exists l, l <> [] /\ TRLink.Rec_of a b (right_links h (S M)) tt n1 (Some l) /\ forall u y q, In (u, (y, q)) l -> exists q' j,
  TRRelay.s_for (TRLink.g_side b (TRLink.ups a b u (right_links h (S M)))) y q q' /\ TRRelay.s_deeds (TRLink.g_side b (TRLink.ups a b u (right_links h (S M)))) (TRDesync.Asked q' j) /\ TRLink.snt_ a b (right_links h (S M)) u j (TROrigin.ClientRequest 1).
Proof.
  destruct (whole_source cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 1 (le_n 1) (S M) tt n1 1 (le_n _) (used_second _ _)) as (l & R & W). exists l. split; [|split; [exact R|exact W]].
  apply (rec_at _ _ _ _ _ is_down is_up Ls Fs h 1 _ _ (S M) Go eq_refl (S M) tt n1 _ (le_n _)) in R as (k & K & E & Nw). injection E as ->. destruct (second_taken k ltac:(lia) Nw) as (q & I). intros X. rewrite X in I. destruct I.
Qed.
Lemma up_facts : says (h M) (Put (Line (Up 0) ToClient) 0 0 n1 Complete true) /\ says (h M) (Answer (Up 0) 0 0) /\ sent_for (jo_px (w_j (h M))) 0 0 = Some 0.
Proof.
  destruct La as (_ & _ & Bo). split; [|split].
  - left. unfold PairFacts.jsays. cbn [PairFacts.says put]. unfold resp_at. rewrite (proj1 (bo_origin _ Bo)). vm_compute. reflexivity.
  - left. unfold PairFacts.jsays. cbn [PairFacts.says gave_for]. rewrite (proj1 (bo_origin _ Bo)). reflexivity.
  - unfold sent_for, on_conn. rewrite (proj1 (bo_conn _ Bo)). reflexivity.
Qed.
Lemma down_facts : says (h M) (Put to_client 1 n1 (n1 + n2) Complete true) /\ says (h M) (Answer Down 1 1).
Proof.
  destruct La as (_ & _ & Bo). split.
  - left. unfold PairFacts.jsays. cbn [PairFacts.says put]. unfold resp_at. rewrite (proj1 (bo_down _ Bo)). vm_compute. reflexivity.
  - left. unfold PairFacts.jsays. cbn [PairFacts.says gave_for]. rewrite (proj1 (bo_down _ Bo)). reflexivity.
Qed.
Lemma wrong_case : TRLink.Link_desync a b (wrong_links h (S M)).
Proof.
  assert (Lw : TRLink.Lawful a) by exact (front_lawful cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting). assert (Lr : TRLink.Lawful b) by exact (rear_lawful cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting).
  pose proof (wrong_run (S M) (le_n _)) as R. apply (TRLink.link_is a b Lw Lr _ R (links_goods _ _ _ _ _ _ _ _ _ _ _ _)). right. right.
  pose proof (Ls _ Go) as L. pose proof (fun u => Fs _ u Go I) as Fm. destruct down_facts as (P1 & A1). destruct up_facts as (P0 & A0 & S0).
  destruct (fm_stands _ _ (Fm Down) _ _ _ (now_told _ A1)) as (x1 & T1). destruct (stands_ask _ Down (Fm Down) _ _ T1) as (k1 & z1 & Q1).
  destruct (fm_stands _ _ (Fm (Up 0)) _ _ _ (now_told _ A0)) as (x0 & T0). destruct (stands_ask _ (Up 0) (Fm (Up 0)) _ _ T0) as (k0 & z0 & Q0).
  assert (Fo : TRRelay.s_for (TRLink.g_side a (TRLink.dn a b (wrong_links h (S M)))) tt n1 (ToServer, x1)).
  { unfold wrong_links. rewrite sdn. exists M, 1, 1, x1. split; [do 4 eexists; split; [exact (now_told _ P1)|vm_compute; lia]|]. split; [exact (now_told _ A1)|]. split; [exact T1|reflexivity]. }
  assert (F0 : TRRelay.s_for (TRLink.g_side b (TRLink.ups a b 0 (wrong_links h (S M)))) tt 0 (ToServer, x0)).
  { unfold wrong_links. rewrite sup by lia. exists M, 0, 0, x0. split; [do 4 eexists; split; [exact (now_told _ P0)|vm_compute; lia]|]. split; [exact (now_told _ A0)|]. split; [exact T0|reflexivity]. }
  assert (As0 : TRRelay.s_deeds (TRLink.g_side b (TRLink.ups a b 0 (wrong_links h (S M)))) (TRDesync.Asked (ToServer, x0) 0)).
  { unfold wrong_links. rewrite sup by lia. exact (CD_asked _ _ _ _ _ _ Q0). }
  exists tt, n1, (ToServer, x1), 1, 0, tt, 0. split; [exact Fo|]. split; [unfold wrong_links; rewrite sdn; exact (CD_asked _ _ _ _ _ _ Q1)|]. split.
  - destruct (TRLink.rec_there a b Lw _ tt n1 R (or_introl (ex_intro _ _ Fo))) as (r & Rc). pose proof Rc as Rd. apply (rec_at _ _ _ _ _ is_down is_up Ls Fs h 1 _ _ (S M) Go eq_refl (S M) tt n1 _ (le_n _)) in Rd as (k & K & -> & Nw).
    unfold wrong_w in Rc. rewrite Nat.leb_refl in Rc. exists (first_only (taken_w cdp cdr hostb h k)). split; [exact Rc|]. destruct (second_taken k ltac:(lia) Nw) as (q & Iq). exact (in_map (fun x => (fst x, (tt, 0))) _ _ Iq).
  - right. exists (ToServer, x0), 0, (TROrigin.ClientRequest 0). split; [exact F0|]. split; [exact As0|]. split; [|discriminate].
    destruct (TRLink.sent_there a b Lr _ 0 0 R (ex_intro _ (ToServer, x0) As0)) as (r & Rs). pose proof Rs as Rd. apply (sent_at _ _ _ _ _ is_down is_up h 1 _ _ (S M) (S M) 0 0 r (le_n _)) in Rd as (k & K & _ & -> & Nw).
    destruct (ch_sent _ _ _ _ _ _ _ Ch k 0 0 ltac:(lia) ltac:(lia) Nw) as (i & E & B). rewrite E in Rs. replace i with 0 in Rs; [exact Rs|].
    destruct B as [B|[]]. pose proof (PairInst.last_so cdp cdr hostb Free [] cdp_contracts cdr_contracts host_there cdr_expecting (fun k => w_j (h k)) M (wrun_joint cw cdp cdr hostb h M H) (proj1 Do) k _ ltac:(lia) B eq_refl) as B'.
    unfold PairFacts.jsays in B'. cbn [PairFacts.says] in B'. rewrite S0 in B'. injection B' as <-. reflexivity.
Qed.
End THIS.

(** IV1260 *)
Theorem link_two : exists h M, Whist h M /\ Dom (h M) /\ TRLink.JRun a b (right_links h (S M)) /\ TRLink.On_record a b (right_links h (S M)) /\ ~ TRLink.Link_desync a b (right_links h (S M)) /\
  TRRelay.s_takes (TRLink.g_side a (TRLink.dn a b (right_links h (S M)))) tt n1 1 /\
  exists l, l <> [] /\ TRLink.Rec_of a b (right_links h (S M)) tt n1 (Some l) /\ forall u y q, In (u, (y, q)) l -> exists q' j,
    TRRelay.s_for (TRLink.g_side b (TRLink.ups a b u (right_links h (S M)))) y q q' /\ TRRelay.s_deeds (TRLink.g_side b (TRLink.ups a b u (right_links h (S M)))) (TRDesync.Asked q' j) /\ TRLink.snt_ a b (right_links h (S M)) u j (TROrigin.ClientRequest 1).
Proof.
  destruct (two_whole ro lv) as (h & M & H & Do & La). exists h, M. split; [exact H|]. split; [exact Do|].
  split; [exact (whole_run cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 1 (le_n 1) (S M) (le_n _))|].
  split; [exact (whole_record cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 1 (le_n 1) (S M) (le_n _))|].
  split; [exact (whole_sd21 cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 1 (le_n 1) (S M) (le_n _))|].
  split; [exact (used_second h M La _ _)|exact (right_case h M H Do La)].
Qed.
(** IV1261 *)
Theorem link_wrong : exists h M, Whist h M /\ Dom (h M) /\ TRLink.JRun a b (wrong_links h (S M)) /\ TRLink.On_record a b (wrong_links h (S M)) /\ TRLink.Link_desync a b (wrong_links h (S M)) /\
  ~ TRLink.Link_desync a b (right_links h (S M)) /\
  TRLink.dn a b (wrong_links h (S M)) = TRLink.dn a b (right_links h (S M)) /\ (forall u, TRLink.ups a b u (wrong_links h (S M)) = TRLink.ups a b u (right_links h (S M))) /\
  forall u j r, TRLink.Sent_as a b (wrong_links h (S M)) u j r -> exists k, k < S M /\ r = sent_w cdp cdr hostb h k u j.
Proof.
  destruct (two_whole ro lv) as (h & M & H & Do & La). exists h, M. split; [exact H|]. split; [exact Do|].
  split; [exact (wrong_run h M H Do (S M) (le_n _))|]. split; [exact (wrong_record h M H Do (S M) (le_n _))|]. split; [exact (wrong_case h M H Do La)|].
  split; [exact (whole_sd21 cw cdp cdr hostb cdp_contracts cdr_contracts host_there cdr_expecting h M H Do 1 (le_n 1) (S M) (le_n _))|].
  split; [exact (eq_trans (dn_links whole says _ _ _ is_down is_up h 1 _ _ (S M)) (eq_sym (dn_links whole says _ _ _ is_down is_up h 1 _ _ (S M))))|]. split; [intros u; exact (eq_trans (ups_links whole says _ _ _ is_down is_up h 1 _ _ u (S M)) (eq_sym (ups_links whole says _ _ _ is_down is_up h 1 _ _ u (S M))))|].
  intros u j r R. apply (sent_at _ _ _ _ _ is_down is_up h 1 _ _ (S M) (S M) u j r (le_n _)) in R as (k & K & _ & E & _). exists k. auto.
Qed.
End WIT.
