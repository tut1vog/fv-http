(** * SD-TR: where a response ends, as of the time it is said (TR42)

    [HFXRun.XRun] is the executions of one HTTP/1.1 connection with a
    client that reads as it should.  Here the client's word is not
    trusted.  A history is any list of events; that response of request
    [i] which begins at [a] is said to end at [z], and to be the final
    one or not, by the events of [Declares].  Whether there were grounds
    for it is asked of what was there before the event ([EndAt]):

    - the request it is awaited for ([request_at]);
    - the octets that had come in ([ins ToClient]);
    - the end of the connection, if one had been seen by then, and if it
      was a normal one ([seen]);
    - where the responses before it end ([Start]), by the same grounds.

    The framing is that of [Response.Resp] (RFC 9112 §6.3): no content for
    HEAD, 1xx, 204 and 304, the length, the chunked coding with its
    trailers, or the normal end of the connection.

    - [marks_free]: what the client says it read is not looked at.  An
      end cannot be its own evidence.  (The one event of the client that
      counts is [XcExtra], octets that no request asked for.)
    - [end_stays]: grounds are not lost.  [bad_stays]: an end that was
      said without grounds is a wrong one in every continuation; what
      comes later is evidence for later ([late_grounds] in [TREndEx]).
    - [end_one]: there is one end, and one answer to whether the response
      is final.
    - [own_end]: an end that does not need the end of the connection is
      in the octets, whatever follows.
    - [interim_stays], [final_moves]: after an interim response the same
      request is awaited, after a final one the next.
    - [run_grounded], [run_no_bad]: every end that is said in an
      execution of HF has its grounds.  So [BadEnd] rejects no execution
      that HF allows.

    Three things are not to be mixed up: that the end is rightly said
    ([EndAt], here); that the content generated was all delivered
    ([Delivered]); that the connection is through ([HFXEnds.Over]).

    Not here: HTTP/2 and HTTP/3; a switch of protocol or a tunnel, after
    which no response begins ([Goes]); a last response that answers no
    request (408 on an idle connection): [XcExtra]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXEnds.
Import ListNotations.
Set Default Goal Selector "!".

(** ** What is there *)
Definition see (o : ending) (e : xev) : ending := match o, e with EOpen, XcEnd e' => e' | _, _ => o end.
Definition seen (t : list xev) : ending := fold_left see t EOpen.
Definition request_at (t : list xev) (i : nat) (q : request) : Prop := nth_error (map qi_req (begun t)) i = Some q.
Local Abbreviation inp t := (ins ToClient t).
(** The octets from [a] to [z] are the response [r] to request [i]. *)
Record Fits (t : list xev) (i a z : nat) (q : request) (r : response) (c : conn) : Prop := {
  ft_req : request_at t i q; ft_place : a < z <= length (inp t);
  ft_resp : Resp rlenient (finished (seen t)) (req_method q) (skipn a (inp t)) r (skipn z (inp t)) c }.
Definition MsgEnd t i a z fin : Prop := exists q r c, Fits t i a z q r c /\ fin = is_final q r.
(** Another response follows. *)
Definition Goes t i a z fin : Prop := exists q r c, Fits t i a z q r c /\ fin = is_final q r /\
  (if fin then c = CKeep /\ says_close (req_fields q) = false else says_close (rsp_fields r) = false).
(** The responses to request [i], or what is left of them, begin at [a]. *)
Inductive Start : list xev -> nat -> nat -> Prop :=
| St_first : Start [] 0 0
| St_wait t e i a : Start t i a -> Start (t ++ [e]) i a
| St_next t i a z fin : Start t i a -> Goes t i a z fin -> Start t (if fin then S i else i) z
| St_extra t i a b : Start t i a -> i = length (begun t) -> Start (t ++ [XcExtra b (length (inp t))]) i (length (inp t)).
Definition EndAt (t : list xev) (i a z : nat) (fin : bool) : Prop := exists t1 t2, t = t1 ++ t2 /\ Start t1 i a /\ MsgEnd t1 i a z fin.

(** ** What is said *)
Inductive Declares : xev -> nat -> nat -> nat -> bool -> Prop :=
| D_read i r a z fin m : Declares (XcRead i r a z fin m) i a z fin
| D_skip i st a z fin m : Declares (XcSkip i st a z fin m) i a z fin.
Definition BadEnd (t : list xev) : Prop := exists t1 e t2 i a z fin, t = t1 ++ e :: t2 /\ Declares e i a z fin /\ ~ EndAt t1 i a z fin.

Lemma start_stays t t' i a : Start t i a -> Start (t ++ t') i a.
Proof. intros H. induction t' as [|e t' IH] using rev_ind; [now rewrite app_nil_r|]. rewrite app_assoc. now apply St_wait. Qed.
Theorem end_stays t t' i a z fin : EndAt t i a z fin -> EndAt (t ++ t') i a z fin.
Proof. intros (t1 & t2 & -> & H). exists t1, (t2 ++ t'). now rewrite app_assoc. Qed.
Theorem bad_stays t t' : BadEnd t -> BadEnd (t ++ t').
Proof. intros (t1 & e & t2 & i & a & z & fin & -> & H). exists t1, e, (t2 ++ t'), i, a, z, fin. split; [now rewrite <- app_assoc|exact H]. Qed.
(** Said without grounds at its time: it is so in the longer history too. *)
Theorem bad_when t e t' i a z fin : Declares e i a z fin -> ~ EndAt t i a z fin -> BadEnd (t ++ e :: t').
Proof. intros D N. exists t, e, t', i, a, z, fin. auto. Qed.

(** ** The client's own word is not used *)
Definition fact (e : xev) : bool := match e with XcRead _ _ _ _ _ _ | XcSkip _ _ _ _ _ _ => false | _ => true end.
Definition facts := filter fact.
Lemma facts_app t t' : facts (t ++ t') = facts t ++ facts t'.
Proof. apply filter_app. Qed.
Lemma facts_seen t : seen (facts t) = seen t.
Proof. induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite facts_app. unfold seen in *. rewrite !fold_left_app, IH. cbn. destruct e; cbn; try reflexivity; destruct (fold_left see t EOpen); reflexivity. Qed.
Lemma facts_begun t : begun (facts t) = begun t.
Proof. unfold begun. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn; congruence. Qed.
Lemma facts_ins t : inp (facts t) = inp t.
Proof. unfold ins. induction t as [|e t IH]; [reflexivity|]. destruct e; cbn; rewrite ?IH; reflexivity. Qed.
Lemma facts_fits t i a z q r c : Fits (facts t) i a z q r c <-> Fits t i a z q r c.
Proof. split; intros [A B C]; constructor; unfold request_at in *; rewrite ?facts_begun, ?facts_ins, ?facts_seen in *; assumption. Qed.
Lemma facts_goes t i a z fin : Goes (facts t) i a z fin <-> Goes t i a z fin.
Proof. split; intros (q & r & c & F & H); exists q, r, c; (split; [now apply facts_fits|exact H]). Qed.
Lemma facts_end t i a z fin : MsgEnd (facts t) i a z fin <-> MsgEnd t i a z fin.
Proof. split; intros (q & r & c & F & H); exists q, r, c; (split; [now apply facts_fits|exact H]). Qed.
Lemma facts_split t : forall u u', facts t = u ++ u' -> exists t1 t2, t = t1 ++ t2 /\ facts t1 = u /\ facts t2 = u'.
Proof.
  induction t as [|e t IH]; intros u u' E.
  - symmetry in E. apply app_eq_nil in E as [-> ->]. now exists [], [].
  - unfold facts in E. cbn [filter] in E. fold (facts t) in E. destruct (fact e) eqn:F.
    + destruct u as [|x u]; cbn in E.
      * exists [], (e :: t). split; [reflexivity|]. split; [reflexivity|]. unfold facts. cbn [filter]. now rewrite F.
      * injection E as <- E. destruct (IH _ _ E) as (t1 & t2 & -> & <- & <-). exists (e :: t1), t2. split; [reflexivity|]. split; [|reflexivity]. unfold facts. cbn [filter]. now rewrite F.
    + destruct (IH _ _ E) as (t1 & t2 & -> & <- & <-). exists (e :: t1), t2. split; [reflexivity|]. split; [|reflexivity]. unfold facts. cbn [filter]. now rewrite F.
Qed.
Lemma facts_one t e : facts t = [e] -> exists t1 t2, t = t1 ++ e :: t2 /\ facts t1 = [].
Proof.
  induction t as [|x t IH]; [discriminate|]. unfold facts. cbn [filter]. fold (facts t). destruct (fact x) eqn:F.
  - intros E. injection E as -> E. now exists [], t.
  - intros E. destruct (IH E) as (t1 & t2 & -> & N). exists (x :: t1), t2. split; [reflexivity|]. unfold facts. cbn [filter]. now rewrite F.
Qed.
Lemma facts_start t i a : Start (facts t) i a <-> Start t i a.
Proof.
  split.
  - intros H. remember (facts t) as u eqn:E. revert t E. induction H as [|u e i a H IH|u i a z fin H IH G|u i a b H IH L]; intros t E.
    + exact (start_stays [] t 0 0 St_first).
    + destruct (facts_split _ _ _ (eq_sym E)) as (t1 & t2 & -> & E1 & _). apply start_stays. now apply IH.
    + subst u. apply (St_next _ _ a); [now apply IH|now apply facts_goes].
    + destruct (facts_split _ _ _ (eq_sym E)) as (t1 & t2 & -> & E1 & E2). destruct (facts_one _ _ E2) as (t3 & t4 & -> & N).
      assert (E3 : facts (t1 ++ t3) = u) by (rewrite facts_app, N, app_nil_r; exact E1). rewrite app_assoc. change (?x :: t4) with ([x] ++ t4). rewrite app_assoc. apply start_stays.
      rewrite <- E3, facts_ins in *. apply (St_extra _ i a); [now apply IH|]. now rewrite facts_begun in L.
  - induction 1 as [|t e i a H IH|t i a z fin H IH G|t i a b H IH L].
    + exact St_first.
    + rewrite facts_app. now apply start_stays.
    + apply (St_next _ _ a); [exact IH|now apply facts_goes].
    + rewrite facts_app. change (facts [XcExtra b (length (inp t))]) with [XcExtra b (length (inp t))]. rewrite <- (facts_ins t). apply (St_extra _ i a); [exact IH|]. now rewrite facts_begun.
Qed.
Theorem marks_free t i a z fin : EndAt (facts t) i a z fin <-> EndAt t i a z fin.
Proof.
  split.
  - intros (u & u' & E & S & M). destruct (facts_split _ _ _ E) as (t1 & t2 & -> & <- & <-). exists t1, t2. split; [reflexivity|]. split; [now apply facts_start|now apply facts_end].
  - intros (t1 & t2 & -> & S & M). exists (facts t1), (facts t2). split; [apply facts_app|]. split; [now apply facts_start|now apply facts_end].
Qed.

(** ** One end *)
(** Nothing arrives after a normal end. *)
Definition Quiet (t : list xev) : Prop := forall t1 t2, t = t1 ++ t2 -> seen t1 = EFin -> inp t2 = [].
Lemma seen_app t t' : seen t <> EOpen -> seen (t ++ t') = seen t.
Proof. unfold seen. rewrite fold_left_app. generalize (fold_left see t EOpen). intros o N. revert N. induction t' as [|e t' IH]; intros N; [reflexivity|]. cbn. destruct o; [congruence| |]; apply IH, N. Qed.
Lemma ins_app t t' : inp (t ++ t') = inp t ++ inp t'.
Proof. unfold ins. apply flat_map_app. Qed.
Lemma request_stays t t' i q : request_at t i q -> request_at (t ++ t') i q.
Proof. unfold request_at, begun. intros N. rewrite flat_map_app, map_app, nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Lemma skip_in (x y : bytes) n : n <= length x -> skipn n (x ++ y) = skipn n x ++ y.
Proof. intros L. rewrite skipn_app. replace (n - length x) with 0 by lia. reflexivity. Qed.
Theorem own_end t t' i a z fin : seen t <> EFin -> MsgEnd t i a z fin -> MsgEnd (t ++ t') i a z fin.
Proof.
  intros N (q & r & c & [A B C] & E). exists q, r, c. split; [|exact E]. constructor; [now apply request_stays|rewrite ins_app, length_app; lia|].
  rewrite ins_app, !skip_in by lia. pose proof (client_keeps RoleUA (seen t) (seen (t ++ t')) _ _ _ _ _ (inp t') (CS_read RoleUA _ _ _ _ _ _ C) N) as K. inversion K; subst; assumption.
Qed.
Lemma end_now t t' i a z fin : Quiet (t ++ t') -> MsgEnd t i a z fin -> MsgEnd (t ++ t') i a z fin.
Proof.
  intros Q H. destruct (seen t) eqn:S; [apply own_end; congruence| |apply own_end; congruence]. destruct H as (q & r & c & [A B C] & E). exists q, r, c. split; [|exact E].
  pose proof (Q _ _ eq_refl S) as I. constructor; [now apply request_stays|rewrite ins_app, I, app_nil_r; exact B|]. rewrite seen_app by congruence. rewrite ins_app, I, app_nil_r. exact C.
Qed.
Theorem end_there t i a z fin : Quiet t -> EndAt t i a z fin -> MsgEnd t i a z fin.
Proof. intros Q (t1 & t2 & -> & _ & M). now apply end_now. Qed.
Lemma msg_one t i a z z' f f' : MsgEnd t i a z f -> MsgEnd t i a z' f' -> z = z' /\ f = f'.
Proof.
  intros (q & r & c & [A B C] & ->) (q' & r' & c' & [A' B' C'] & ->). unfold request_at in *. rewrite A in A'. injection A' as <-. destruct (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ C C') as (E & S).
  split; [|exact (is_final_sim _ _ _ S)]. apply (f_equal (@length _)) in E. rewrite !length_skipn in E. lia.
Qed.
Theorem end_one t i a z z' f f' : Quiet t -> EndAt t i a z f -> EndAt t i a z' f' -> z = z' /\ f = f'.
Proof. intros Q H H'. exact (msg_one _ _ _ _ _ _ _ (end_there _ _ _ _ _ Q H) (end_there _ _ _ _ _ Q H')). Qed.

(** ** After it *)
Theorem interim_stays t i a z : Start t i a -> Goes t i a z false -> Start t i z.
Proof. exact (St_next t i a z false). Qed.
Theorem final_moves t i a z : Start t i a -> Goes t i a z true -> Start t (S i) z.
Proof. exact (St_next t i a z true). Qed.
Theorem nothing_left t i fin z : ~ MsgEnd t i (length (inp t)) z fin.
Proof. intros (q & r & c & [_ B _] & _). lia. Qed.

(** ** Executions of HF *)
Lemma run_seen c d t k s : XRun c d t (k, s) -> seen t = c_end k.
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH S]; intros k s Eb; [injection Eb as <- <-; reflexivity|].
  destruct S as (O & -> & _). unfold seen in *. rewrite fold_left_app. cbn [fold_left]. rewrite (IH _ _ eq_refl). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as <- _.
  unfold Occurs in O. destruct e; cbn [server_ev kapply with_mode c_end fst snd KOccurs] in *; destruct O as (O & _); try (cbn; destruct (c_end k0); reflexivity); destruct O as (O & _); now rewrite O.
Qed.
Lemma run_quiet c d t b : XRun c d t b -> Quiet t.
Proof.
  intros R t1 t2 -> S. destruct (xrun_split _ _ _ _ _ R) as ([k s] & R1 & _). rewrite (run_seen _ _ _ _ _ R1) in S.
  assert (V : Over (Arrives ToClient) (k, s)) by (left; cbn; rewrite S; discriminate). pose proof (no_ins _ _ _ _ _ _ R1 R ToClient V) as E. rewrite ins_app in E. apply (app_inv_head (inp t1)). now rewrite E, app_nil_r.
Qed.
Lemma qinsts_reqs qs us i a : length qs = length us -> map qi_req (qinsts i a qs us) = qs.
Proof. revert us i a. induction qs as [|x qs IH]; intros [|y ys] i a L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. cbn in L. lia. Qed.
Lemma run_there c d t k s : XRun c d t (k, s) ->
  c_all k = inp t /\ map qi_req (begun t) = c_sent k /\ kpos k <= length (inp t) /\ c_in k = skipn (kpos k) (inp t) /\ forall q os, c_wait k = q :: os -> request_at t (c_owner k) q.
Proof.
  intros R. pose proof (ins_state ToClient _ _ _ _ R) as E. cbn in E. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). pose proof (krun_inv _ _ _ (cfresh_inv c) Rk) as KI.
  destruct (ki_suffix _ _ KI) as (u & Eu). assert (Ek : kpos k = length u) by (unfold kpos; rewrite Eu, length_app; lia).
  assert (B : map qi_req (begun t) = c_sent k) by (destruct (begun_sent _ _ _ _ _ R) as (us & L & -> & _); now apply qinsts_reqs).
  split; [exact E|]. split; [exact B|]. rewrite <- E, Eu, Ek. split; [rewrite length_app; lia|]. split; [now rewrite (skipn_cut u (c_in k) (length u) eq_refl)|].
  intros q os W. unfold request_at. rewrite B. destruct (ki_waits _ _ KI) as (dn & Ed). rewrite (owner_at _ _ Ed), Ed, nth_error_app2, Nat.sub_diag, W by lia. reflexivity.
Qed.
Lemma skipn_on (x : bytes) a z : a <= z -> skipn (z - a) (skipn a x) = skipn z x.
Proof. intros L. rewrite skipn_skipn. f_equal. lia. Qed.
Lemma skipped_resp m x st x' : Skipped m x st x' -> exists r, Resp rlenient false m x r x' CKeep /\ rsp_status r = st /\ says_close (rsp_fields r) = false.
Proof.
  intros (minor & rs & fs & x1 & b & tr & H & B & P). exists (mkResponse (1, minor) st rs fs b tr). split; [|split; [reflexivity|]].
  - apply (Rs_intro rlenient false m x 1 minor st rs fs x1 b tr x' CKeep CKeep H eq_refl B). right. auto.
  - unfold persistent in P. apply andb_true_iff in P as [P _]. now apply negb_true_iff in P.
Qed.
Lemma resp_eof m x r x' eof : Resp rlenient false m x r x' CKeep -> Resp rlenient eof m x r x' CKeep.
Proof.
  intros H. destruct eof; [|exact H]. pose proof (client_keeps RoleUA EOpen EFin _ _ _ _ _ [] (CS_read RoleUA EOpen _ _ _ _ _ H) ltac:(discriminate)) as K. rewrite !app_nil_r in K. inversion K; subst; assumption.
Qed.
(** What an execution says is so. *)
Lemma said_fits c d t k s e b i a z fin : XRun c d t (k, s) -> XStep c d (k, s) e b -> Declares e i a z fin ->
  i = c_owner k /\ a = kpos k /\ (exists q r ck, Fits t i a z q r ck /\ fin = is_final q r /\
    (reads (fst b) -> if fin then ck = CKeep /\ says_close (req_fields q) = false else says_close (rsp_fields r) = false)).
Proof.
  intros R (O & -> & Fa) D. destruct (run_there _ _ _ _ _ R) as (Ea & Es & Lk & Ei & Rq). unfold Occurs in O.
  destruct D as [i r a z fin m|i st a z fin m]; cbn [server_ev xfacts fst snd KOccurs] in *; destruct O as (O & _).
  - destruct O as (Rd & q & os & ck & W & Cs & Ef & Em). destruct Fa as (-> & -> & Le & _). split; [reflexivity|]. split; [reflexivity|]. exists q, r, ck.
    rewrite Ei, skipn_on in Cs by lia. split; [|split; [exact Ef|]].
    + constructor; [exact (Rq _ _ W)|rewrite <- Ea; lia|]. rewrite (run_seen _ _ _ _ _ R). inversion Cs; subst; assumption.
    + cbn [xapply fst kapply reads c_mode]. unfold reads. cbn [c_mode]. rewrite Em. intros Rd'. destruct fin.
      * destruct ck; [|destruct Rd'; discriminate|destruct Rd'; discriminate]. split; [reflexivity|]. unfold after_final in Rd'. destruct (says_close (req_fields q)); [destruct Rd'; discriminate|reflexivity].
      * destruct (says_close (rsp_fields r)); [destruct Rd'; discriminate|reflexivity].
  - destruct O as (Rd & q & os & W & _ & Sk & Ef & Em). destruct Fa as (-> & -> & Le & _). split; [reflexivity|]. split; [reflexivity|]. rewrite Ei, skipn_on in Sk by lia.
    destruct (skipped_resp _ _ _ _ Sk) as (r & Rs & <- & Nc). exists q, r, CKeep. split; [|split; [exact Ef|]].
    + pose proof (Resp_length _ _ _ _ _ _ _ Rs) as L. rewrite !length_skipn in L. constructor; [exact (Rq _ _ W)|rewrite Ea in Le; lia|now apply resp_eof].
    + cbn [xapply fst kapply]. unfold reads. cbn [c_mode]. rewrite Em. intros Rd'. destruct fin; [|exact Nc]. split; [reflexivity|]. unfold after_final in Rd'. destruct (says_close (req_fields q)); [destruct Rd'; discriminate|reflexivity].
Qed.
Theorem run_start c d t k s : XRun c d t (k, s) -> reads k -> Start t (c_owner k) (kpos k).
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH Stp]; intros k s Eb Rd; [injection Eb as <- <-; exact St_first|]. specialize (IH _ _ eq_refl).
  destruct (run_there _ _ _ _ _ R) as (Ea & Es & Lk & Ei & _). pose proof Stp as (O & Ex & Fa). rewrite Ex in Eb. unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as Ek _. unfold Occurs in O.
  destruct (server_ev e) eqn:Sv. { rewrite (kapply_server _ _ Sv) in Ek. subst k0. apply St_wait, IH, Rd. }
  destruct e; try discriminate Sv; cbn [fst snd KOccurs xfacts] in *; destruct O as (O & _); subst k.
  - cbn [kapply] in *. unfold kpos, c_owner in *. cbn [c_all c_in c_sent c_wait] in *. rewrite !length_app. replace (length (c_all k0) + length y - (length (c_in k0) + length y)) with (length (c_all k0) - length (c_in k0)) by lia. apply St_wait, IH. exact Rd.
  - apply St_wait, IH. exact Rd.
  - cbn [kapply] in *. unfold kpos, c_owner in *. cbn [c_all c_in c_sent c_wait] in *. rewrite !length_app. replace (length (c_sent k0) + length [q] - (length (c_wait k0) + length [q])) with (length (c_sent k0) - length (c_wait k0)) by lia. apply St_wait, IH. left. apply O.
  - apply St_wait, IH. exact Rd.
  - destruct (said_fits _ _ _ _ _ _ _ _ _ _ _ R Stp (D_read _ _ _ _ _ _)) as (Ei' & Ea' & q & r' & ck & F & Ef & G). rewrite Ex in G. specialize (G Rd). destruct O as (Rd0 & q' & os & _ & W & _).
    assert (Go : Goes t (c_owner k0) (kpos k0) e fin) by (rewrite Ei', Ea' in F; exists q, r', ck; auto). pose proof (St_next _ _ _ _ _ (IH Rd0) Go) as N. apply (St_wait _ (XcRead i r a e fin m)) in N.
    replace (c_owner (kapply (XcRead i r a e fin m) k0)) with (if fin then S (c_owner k0) else c_owner k0).
    2: { unfold c_owner. cbn [kapply c_sent c_wait]. destruct fin; [|reflexivity]. rewrite W. cbn [tl length]. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed). rewrite Ed, W, length_app. cbn [length]. lia. }
    replace (kpos (kapply (XcRead i r a e fin m) k0)) with e; [exact N|]. unfold kpos. cbn [kapply c_all c_in]. rewrite length_skipn, Ei, length_skipn, Ea. destruct F as [_ B _]. lia.
  - destruct (said_fits _ _ _ _ _ _ _ _ _ _ _ R Stp (D_skip _ _ _ _ _ _)) as (Ei' & Ea' & q & r' & ck & F & Ef & G). rewrite Ex in G. specialize (G Rd). destruct O as (Rd0 & q' & os & W & _).
    assert (Go : Goes t (c_owner k0) (kpos k0) e fin) by (rewrite Ei', Ea' in F; exists q, r', ck; auto). pose proof (St_next _ _ _ _ _ (IH Rd0) Go) as N. apply (St_wait _ (XcSkip i st a e fin m)) in N.
    replace (c_owner (kapply (XcSkip i st a e fin m) k0)) with (if fin then S (c_owner k0) else c_owner k0).
    2: { unfold c_owner. cbn [kapply c_sent c_wait]. destruct fin; [|reflexivity]. rewrite W. cbn [tl length]. destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (Rk & _). destruct (ki_waits _ _ (krun_inv _ _ _ (cfresh_inv c) Rk)) as (dn & Ed). rewrite Ed, W, length_app. cbn [length]. lia. }
    replace (kpos (kapply (XcSkip i st a e fin m) k0)) with e; [exact N|]. unfold kpos. cbn [kapply c_all c_in]. rewrite length_skipn, Ei, length_skipn, Ea. destruct F as [_ B _]. lia.
  - destruct O as (Rd0 & W & Sk & _). destruct Fa as (-> & -> & _). rewrite Ea.
    replace (kpos (kapply (XcExtra (kpos k0) (length (inp t))) k0)) with (length (inp t)) by (unfold kpos; cbn [kapply c_all c_in]; rewrite <- Ea; change (length (c_all k0) - length (c_in k0)) with (kpos k0); rewrite Sk; cbn; lia).
    apply (St_extra _ _ (kpos k0)); [exact (IH Rd0)|]. unfold c_owner. cbn [kapply c_sent c_wait]. rewrite W, <- Es, length_map. cbn. lia.
  - apply St_wait, IH. left. exact O.
  - destruct Rd as [Rd|Rd]; discriminate Rd.
Qed.
Theorem run_grounded c d t1 e t2 b i a z fin : XRun c d (t1 ++ e :: t2) b -> Declares e i a z fin -> EndAt t1 i a z fin.
Proof.
  intros R D. destruct (split_run _ _ _ _ _ _ R) as ([k s] & b1 & R0 & S). destruct (said_fits _ _ _ _ _ _ _ _ _ _ _ R0 S D) as (-> & -> & q & r & ck & F & Ef & _).
  exists t1, []. split; [now rewrite app_nil_r|]. split; [|exists q, r, ck; auto]. apply (run_start _ _ _ _ _ R0). destruct S as (O & _). unfold Occurs in O. destruct D; cbn in O; apply O.
Qed.
Theorem run_no_bad c d t b : XRun c d t b -> ~ BadEnd t.
Proof. intros R (t1 & e & t2 & i & a & z & fin & -> & D & N). exact (N (run_grounded _ _ _ _ _ _ _ _ _ _ R D)). Qed.

(** ** Delivery is another matter *)
(** The response generated is said to be read, with its first and its last octet. *)
Definition Delivered (t : list xev) (g : rinst) : Prop := In g (gens t) /\ exists y, In y (reads_in t) /\ rd_from y = ri_at g /\ rd_to y = snd (ri_span g).
Theorem delivered_stays t t' g : Delivered t g -> Delivered (t ++ t') g.
Proof. intros (G & y & I & P). unfold Delivered, gens, reads_in in *. rewrite !flat_map_app. split; [apply in_or_app; auto|]. exists y. split; [apply in_or_app; auto|exact P]. Qed.
