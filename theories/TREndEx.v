(** * SD-TR: ends said rightly and wrongly (TR43)

    The cases that a rule for the end of a response has to tell apart, by
    [TREnd].

    - [cut_short_right]: [HFXOctetsEx.cut_short], five octets generated,
      three delivered, the connection closed normally, the three read as a
      whole.  The end is rightly said, the response is never delivered.
      This is a loss, not a wrong end.
    - [early_bad], [late_grounds]: the same read before the connection has
      ended.  It is a wrong end and stays one, though the connection ends
      afterwards and the whole history has the grounds.  A test on the
      whole history would let it pass.
    - [reset_bad]: the same after the connection was lost.
    - [promised_bad]: five octets promised by the length, three came, the
      connection ended normally: no end can be said, now or later.
    - [given_up_run]: the client that says nothing in that case and closes
      is an execution of HF.  No wrong end; not delivered, ever; the
      connection is through.
    - [interim_ends], [interim_as_final], [only_interim]: two interim
      responses and a final one; an interim one taken for the final one is
      a wrong end; with nothing after the interim ones there is no end to
      say.
    - [head_end], [get_no_end]: the same octets end with the header section
      for HEAD and do not end for GET.  The ground is the request awaited;
      why the content is empty does not matter, only where the end is. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFFlowEx
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXEnds HFXOctetsEx TREnd.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation inp t := (ins ToClient t).

(** ** To compute *)
Lemma fits_exec t i a z q r c : nth_error (map qi_req (begun t)) i = Some q -> a < z <= len (inp t) ->
  resp_exec rlenient (finished (seen t)) (S (len (inp t))) (req_method q) (skipn a (inp t)) = Ok (r, c) (skipn z (inp t)) -> Fits t i a z q r c.
Proof. intros N L E. constructor; [exact N|exact L|]. exact (resp_exec_sound rlenient _ _ _ _ _ _ _ E). Qed.
Lemma fits_not t i a z q fin : nth_error (map qi_req (begun t)) i = Some q ->
  (forall r c x, resp_exec rlenient (finished (seen t)) (S (len (inp t))) (req_method q) (skipn a (inp t)) = Ok (r, c) x -> False) -> ~ MsgEnd t i a z fin.
Proof.
  intros N H (q' & r & c & [A _ C] & _). unfold request_at in A. rewrite N in A. injection A as <-. destruct (resp_exec_complete rlenient _ _ _ _ _ _ C (S (len (inp t)))) as (r' & c' & E & _); [rewrite length_skipn; lia|]. exact (H _ _ _ E).
Qed.
Lemma end_in t i a z fin : EndAt t i a z fin -> a < z <= len (inp t).
Proof. intros (t1 & t2 & -> & _ & q & r & c & [_ B _] & _). rewrite ins_app, length_app. lia. Qed.
Lemma end_by t i a z fin : Start t i a -> MsgEnd t i a z fin -> EndAt t i a z fin.
Proof. intros. exists t, []. now rewrite app_nil_r. Qed.
Lemma quiet_part t t' : Quiet (t ++ t') -> Quiet t.
Proof. intros Q t1 t2 -> S. rewrite <- app_assoc in Q. specialize (Q _ _ eq_refl S). rewrite ins_app in Q. now apply app_eq_nil in Q as [Q _]. Qed.
Lemma quiet_not t : (forall t1 t2, t = t1 ++ t2 -> seen t1 <> EFin) -> Quiet t.
Proof. intros H t1 t2 E S. now destruct (H _ _ E). Qed.
Lemma quiet_seen t : seen t <> EFin -> Quiet t.
Proof. intros N. apply quiet_not. intros t1 t2 -> S. apply N. rewrite seen_app; [exact S|congruence]. Qed.
Ltac no_exec := let r := fresh in let c := fresh in let x := fresh in let E := fresh in intros r c x E; vm_compute in E; discriminate E.
Ltac is_fit r c := eapply (fits_exec _ _ _ _ _ r c); [vm_compute; reflexivity|vm_compute; lia|vm_compute; reflexivity].

(** ** Cut short *)
Definition arrived : list xev := firstn 8 short.
Definition claim : xev := XcRead 0 part_r 0 (len part_t) true MClosed.
Lemma short_is : short = arrived ++ [XcEnd EFin; claim].
Proof. reflexivity. Qed.
Theorem cut_short_right : exists b, XRun cl2 origin2 short b /\ ~ BadEnd short /\ EndAt (arrived ++ [XcEnd EFin]) 0 0 (len part_t) true /\
  In gw (gens short) /\ forall t b', XRun cl2 origin2 (short ++ t) b' -> ~ BadEnd (short ++ t) /\ ~ Delivered (short ++ t) gw.
Proof.
  destruct cut_short as (b & R & _ & G & _ & _ & _ & _ & _ & _ & N). exists b. split; [exact R|]. split; [exact (run_no_bad _ _ _ _ R)|]. split.
  { rewrite short_is in R. change [XcEnd EFin; claim] with ([XcEnd EFin] ++ [claim]) in R. rewrite app_assoc in R. exact (run_grounded _ _ _ _ _ _ _ _ _ _ R (D_read _ _ _ _ _ _)). }
  split; [rewrite G; left; reflexivity|]. intros t b' R'. split; [exact (run_no_bad _ _ _ _ R')|]. intros (_ & y & I & A & Z). destruct (N _ _ R') as (_ & Lt).
  assert (O : In (rd_from y, rd_to y) (overs ToClient (short ++ t))).
  { unfold reads_in in I. apply in_flat_map in I as (e & Ie & I). apply in_flat_map. exists e. split; [exact Ie|]. destruct e; try contradiction I. destruct I as [<-|[]]. left. reflexivity. }
  apply Lt in O. rewrite Z in O. vm_compute in O. lia.
Qed.

(** ** Said before the end came *)
Lemma early_none z fin : ~ EndAt arrived 0 0 z fin.
Proof. intros H. apply end_there in H; [|apply quiet_seen; vm_compute; discriminate]. revert H. refine (fits_not _ _ _ _ qa _ _ _); [vm_compute; reflexivity|no_exec]. Qed.
Definition early : list xev := arrived ++ [claim; XcEnd EFin].
Theorem early_bad t : BadEnd (early ++ t).
Proof. apply bad_stays. exact (bad_when arrived claim [XcEnd EFin] _ _ _ _ (D_read _ _ _ _ _ _) (early_none _ _)). Qed.
Theorem late_grounds : EndAt early 0 0 (len part_t) true.
Proof.
  apply end_by.
  - exact (start_stays [] early 0 0 St_first).
  - exists qa, part_r, CClose. split; [is_fit part_r CClose|vm_compute; reflexivity].
Qed.
Theorem reset_bad t : BadEnd ((arrived ++ [XcEnd ELost]) ++ claim :: t).
Proof.
  apply (bad_when _ _ _ 0 0 (len part_t) true); [constructor|]. intros H. apply end_there in H; [|apply quiet_seen; vm_compute; discriminate]. revert H.
  refine (fits_not _ _ _ _ qa _ _ _); [vm_compute; reflexivity|no_exec].
Qed.

(** ** Five promised *)
Definition hel : bytes := lines five ++ B "hel".
Definition g5 := mkRinst 0 0 hello_r hello 0.
Definition cut5 : list xev :=
  [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [g5] false; XsWrite hel; XsShut; XcArrive hel; XcEnd EFin].
Definition given_up := cut5 ++ [XcClose].
Lemma given_up_is : exists b, XRun cl2 origin2 given_up b /\ Over (Reads ToClient) b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here. unfold jfresh, cfresh, sfresh in R.
  step (XcStart 0 qa ga 0). { side. } step (XcWrite ga). { side. } step (XsArrive ga). { side. } step (XsTake 0 (Took qa) 0 (len ga) Reading false). { side. }
  step (XsAnswer 0 [g5] false). { refine (x_answer cl2 origin2 _ _ qa hello_r hello _ _ _ _ _ _ _ _ _ _); yes. }
  step (XsWrite hel). { side. }
  step XsShut. { plain; [discriminate|exact (fin_same _ _ _ _)|exact I]. }
  step (XcArrive hel). { side. }
  step (XcEnd EFin). { plain; [split; [reflexivity|discriminate]| |exact I]. intros _ _. split; [left; reflexivity|vm_compute; reflexivity]. }
  step XcClose. { refine (x_close cl2 origin2 _ _ _). yes. }
  match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|left; reflexivity] end.
Qed.
Lemma promised_none z fin : ~ EndAt cut5 0 0 z fin.
Proof.
  intros H. apply end_there in H; [|destruct given_up_is as (b & R & _); exact (quiet_part _ _ (run_quiet _ _ _ _ R))]. revert H.
  refine (fits_not _ _ _ _ qa _ _ _); [vm_compute; reflexivity|no_exec].
Qed.
Theorem promised_bad e z fin t : Declares e 0 0 z fin -> BadEnd (cut5 ++ e :: t).
Proof. intros D. exact (bad_when _ _ _ _ _ _ _ D (promised_none _ _)). Qed.
Theorem given_up_run : exists b, XRun cl2 origin2 given_up b /\ Over (Reads ToClient) b /\ ~ BadEnd given_up /\ In g5 (gens given_up) /\
  forall t b', XRun cl2 origin2 (given_up ++ t) b' -> ~ BadEnd (given_up ++ t) /\ ~ Delivered (given_up ++ t) g5.
Proof.
  destruct given_up_is as (b & R & O). exists b. split; [exact R|]. split; [exact O|]. split; [exact (run_no_bad _ _ _ _ R)|]. split; [left; reflexivity|].
  intros t b' R'. split; [exact (run_no_bad _ _ _ _ R')|]. intros (_ & y & I & _). rewrite (no_reads _ _ _ _ _ _ R R' O) in I. destruct I.
Qed.

(** ** Interim responses *)
Definition hint : bytes := lines [B "HTTP/1.1 103 Early Hints"; []].
Definition hint_r : response := mkResponse (1, 1) 103 (B "Early Hints") [] [] [].
Local Abbreviation h := (len hint).
Definition hints : list xev := [XcStart 0 qa ga 0; XcArrive (hint ++ hint)].
Definition three : list xev := hints ++ [XcArrive ok3].
Lemma hints_go t : t = hints \/ t = three -> Goes t 0 0 h false /\ Goes t 0 h (2 * h) false.
Proof. intros [->| ->]; (split; exists qa, hint_r, CKeep; (split; [is_fit hint_r CKeep|split; vm_compute; reflexivity])). Qed.
Lemma hints_start t : t = hints \/ t = three -> Start t 0 h /\ Start t 0 (2 * h).
Proof.
  intros T. destruct (hints_go _ T) as [G1 G2]. assert (S1 : Start t 0 h) by exact (interim_stays _ _ _ _ (start_stays [] t 0 0 St_first) G1). split; [exact S1|exact (interim_stays _ _ _ _ S1 G2)].
Qed.
Lemma goes_end t i a z fin : Goes t i a z fin -> MsgEnd t i a z fin.
Proof. intros (q & r & c & F & E & _). exists q, r, c. auto. Qed.
Theorem interim_ends : EndAt three 0 0 h false /\ EndAt three 0 h (2 * h) false /\ EndAt three 0 (2 * h) (2 * h + len ok3) true /\ Start three 1 (2 * h + len ok3).
Proof.
  destruct (hints_go three (or_intror eq_refl)) as [G1 G2]. destruct (hints_start three (or_intror eq_refl)) as [S1 S2].
  assert (G3 : Goes three 0 (2 * h) (2 * h + len ok3) true) by (exists qa, ok3_r, CKeep; split; [is_fit ok3_r CKeep|split; [vm_compute; reflexivity|split; vm_compute; reflexivity]]).
  split; [exact (end_by _ _ _ _ _ (start_stays [] three 0 0 St_first) (goes_end _ _ _ _ _ G1))|]. split; [exact (end_by _ _ _ _ _ S1 (goes_end _ _ _ _ _ G2))|].
  split; [exact (end_by _ _ _ _ _ S2 (goes_end _ _ _ _ _ G3))|exact (final_moves _ _ _ _ S2 G3)].
Qed.
Theorem interim_as_final e z t : Declares e 0 0 z true -> BadEnd (three ++ e :: t).
Proof.
  intros D. apply (bad_when _ _ _ _ _ _ _ D). intros H. destruct (end_one _ _ _ _ _ _ _ (quiet_seen three ltac:(vm_compute; discriminate)) H (proj1 interim_ends)) as (_ & X). discriminate X.
Qed.
Theorem only_interim : Start (hints ++ [XcEnd EFin]) 0 (2 * h) /\ forall z fin, ~ EndAt (hints ++ [XcEnd EFin]) 0 (2 * h) z fin.
Proof. split; [apply start_stays; apply (hints_start hints); now left|]. intros z fin H. apply end_in in H. vm_compute in H. lia. Qed.

(** ** HEAD *)
Definition qh : request := mkRequest (B "HEAD") (B "/a") (1, 1) [(B "Host", B "a")] [] [].
Definition head_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "5")] [] [].
Definition asked (q : request) : list xev := [XcStart 0 q (ser q) 0; XcArrive (lines five)].
Theorem head_end : EndAt (asked qh) 0 0 (len (lines five)) true.
Proof. apply end_by; [exact (start_stays [] _ 0 0 St_first)|]. exists qh, head_r, CKeep. split; [is_fit head_r CKeep|vm_compute; reflexivity]. Qed.
Theorem get_no_end z fin : ~ EndAt (asked qa) 0 0 z fin.
Proof. intros H. apply end_there in H; [|apply quiet_seen; vm_compute; discriminate]. revert H. refine (fits_not _ _ _ _ qa _ _ _); [vm_compute; reflexivity|no_exec]. Qed.
