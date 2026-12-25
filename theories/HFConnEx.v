(** * HF-III-C, on concrete octets (HF111 to HF119) *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response RRole H1Ser RSer Server HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc
  HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Definition get_ (minor : nat) (l : list bytes) : bytes := lines ([B "GET / HTTP/1." ++ [if minor =? 0 then x30 else x31]; B "Host: a"] ++ l ++ [[]]).
Definition got_ (minor : nat) (l : list field) : request := mkRequest (B "GET") (B "/") (1, minor) ((B "Host", B "a") :: l) [] [].
Lemma req_by p x q r c : spec p x = OAccept q r c -> Req p x q r c.
Proof. apply spec_accept. Qed.

(** ** §9.3, the four cases *)
Example close_wins px rsp fs b : fs = [(B "Connection", B "keep-alive, Close")] -> Persists px rsp 1 fs b -> b = false.
Proof. intros -> H. inversion H as [|C ?|C ? ? ?|]; subst; try reflexivity; vm_compute in C; discriminate C. Qed.
Example old_client : Persists false false 0 [(B "Connection", B "Keep-Alive")] true /\ Persists false false 0 [(B "Connection", B "Keep-Alive")] false /\
  forall b, Persists true false 0 [(B "Connection", B "Keep-Alive")] b -> b = false.
Proof. split; [apply P_10; auto|]. split; [apply P_other; reflexivity|apply proxy_10_closes]. Qed.
(** Without "keep-alive" nobody goes on; a later minor version is as 1.1. *)
Example old_silent px rsp b : Persists px rsp 0 [] b -> b = false.
Proof. intros H. inversion H as [|? L|? ? K ?|]; subst; try reflexivity; [lia|discriminate K]. Qed.
Example later_version px rsp b : Persists px rsp 7 [] b -> b = true.
Proof. intros H. inversion H as [C|? ?|? ? ? ?|? Z]; subst; try reflexivity; [discriminate C|discriminate Z]. Qed.

(** ** One stream, several messages *)

(** The same octets, an HTTP/1.0 client that asks to go on, and another
    request: an origin server may take both, a proxy only the first. *)
Definition old_two : bytes := get_ 0 [B "Connection: keep-alive"] ++ get_ 1 [].
Definition old_first : request := got_ 0 [(B "Connection", B "keep-alive")].
Lemma old_reads : Req lenient_req old_two old_first (get_ 1 []) false.
Proof. apply req_by. vm_compute. reflexivity. Qed.
Example origin_takes_two : Sequence false no_limits Should old_two [Took old_first; Took (got_ 1 [])] Reading [].
Proof.
  apply (Q_take _ _ _ _ _ _ _ _ _ _ old_reads); [split; [reflexivity|exact (kept_req _ _ _ old_reads)]|].
  assert (R : Req lenient_req (get_ 1 []) (got_ 1 []) [] false) by (apply req_by; vm_compute; reflexivity).
  apply (Q_take _ _ _ _ _ _ _ _ _ _ R); [split; [reflexivity|exact (kept_req _ _ _ R)]|apply Q_here].
Qed.
Example proxy_takes_one lim lv q l m z : Sequence true lim lv old_two (Took q :: l) m z -> l = [] /\ m = Halted.
Proof.
  intros H. pose proof (sequence_uncons _ _ _ _ _ _ _ _ H) as (r & c & R & _). destruct (req_one_cut _ _ _ _ _ _ _ _ _ old_reads R) as [_ (_ & _ & V & _)].
  apply (sequence_last true lim lv old_two [] q l m z H). unfold ReqPersists. rewrite <- V. intros P. discriminate (proxy_10_closes _ _ P).
Qed.

(** After "close" the next request is not taken, whatever it is (§9.6). *)
(** The same holds when the proxy refuses the HTTP/1.0 request, at once or
    after draining it (HF-F66): reading on goes by the proxy's rule for
    that request, so no step leaves it reading. *)
Lemma old_head : exists fs x1, Head lenient_req old_two (B "GET", B "/", (1, 0)) fs x1.
Proof. exact (req_head _ _ _ _ old_reads). Qed.
Example proxy_refuses_one lim lv st a l m z : Sequence true lim lv old_two (Refused st a :: l) m z -> l = [].
Proof. destruct old_head as (fs & x1 & H). exact (proxy_10_first _ _ _ _ _ _ _ _ _ _ _ H). Qed.
Example proxy_stops_reading lim lv mo a m r : Reads1 true lim lv mo old_two a m r -> m <> Reading.
Proof. destruct old_head as (fs & x1 & H). exact (proxy_10_reads _ _ _ _ _ _ _ _ _ _ _ H). Qed.
Example proxy_drain_stops lim lv r : ~ Reads1 true lim lv Passing old_two None Reading r.
Proof. intros R. exact (proxy_stops_reading _ _ _ _ _ _ R eq_refl). Qed.
(** An origin server that drained the same request reads the next. *)
Example origin_drains_on lim lv : Reads1 false lim lv Passing old_two None Reading (get_ 1 []).
Proof. apply R1_passed, passed_passed_by, (req_passed _ _ _ old_reads). Qed.

Definition closing_two : bytes := get_ 1 [B "Connection: close"] ++ get_ 1 [].
Example after_close px lim lv q l m z : Sequence px lim lv closing_two (Took q :: l) m z -> l = [] /\ m = Halted.
Proof.
  intros H. pose proof (sequence_uncons _ _ _ _ _ _ _ _ H) as (r & c & R & _).
  assert (R0 : Req lenient_req closing_two (got_ 1 [(B "Connection", B "close")]) (get_ 1 []) true) by (apply req_by; vm_compute; reflexivity).
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ R0 R) as [_ (_ & _ & _ & V & _)].
  apply (sequence_last px lim lv closing_two [] q l m z H). intros P. apply persists_close in P. rewrite <- (says_close_sim _ _ V) in P. vm_compute in P. discriminate P.
Qed.

(** A request that is refused with 400 does not end the connection when its end
    is known: the next one is read behind it, in the second place. *)
Example refused_then_read : exists m, Sequence false no_limits Should (bad_host ++ get_ 1 []) [Refused 400 m; Took (got_ 1 [])] Reading [].
Proof.
  exists (B "GET"). apply (Q_pass _ _ _ _ _ _ (get_ 1 [])).
  - exists (bad_host ++ get_ 1 []), [], EOpen. split; [symmetry; apply app_nil_r|]. pose proof (server_says_ok no_limits lenient_req EOpen (bad_host ++ get_ 1 []) eq_refl eq_refl) as H.
    replace (server_says lenient_req EOpen (bad_host ++ get_ 1 [])) with (SRefuse (Some 400)) in H by (vm_compute; reflexivity). split; [apply blank_begun; vm_compute; reflexivity|exact H].
  - apply passed_passed_by. pose proof (bad_host_goes_on (get_ 1 [])) as T. inversion T; assumption.
  - assert (R : Req lenient_req (get_ 1 []) (got_ 1 []) [] false) by (apply req_by; vm_compute; reflexivity).
    apply (Q_take _ _ _ _ _ _ _ _ _ _ R); [split; [reflexivity|exact (kept_req _ _ _ R)]|apply Q_here].
Qed.

(** ** The server need not answer before it reads on (§9.3.2) *)
Definition origin_ : scfg := mkScfg false true no_limits Should (fun _ => False).
Example two_before_answer : exists s, SRun origin_ sfresh s /\ s_log s = [Took (got_ 1 []); Took (got_ 1 [])] /\ s_done s = 0 /\ s_out s = [] /\ s_write s = WOpen /\ s_mode s = Reading.
Proof.
  assert (R : forall y, Req lenient_req (get_ 1 [] ++ y) (got_ 1 []) y false).
  { intros y. pose proof (req_more lenient_req (get_ 1 []) (got_ 1 []) [] false y) as X. apply X. apply req_by. vm_compute. reflexivity. }
  assert (G : MayGoOn false (got_ 1 []) false) by (split; [reflexivity|exact (kept_req _ _ _ (R []))]).
  eexists. split.
  - eapply SR_step; [eapply SR_step; [eapply SR_step; [apply SR_here|exact (W_arrive origin_ sfresh (get_ 1 [] ++ get_ 1 []) eq_refl ltac:(discriminate))]|]|].
    + eapply (W_take origin_ _ (Took (got_ 1 [])) Reading (get_ 1 []) false); [reflexivity|exact (R1_take _ _ _ _ _ _ _ _ (R _) (or_intror (conj eq_refl G)))|].
      apply E_took; [intros N; destruct (N (proj2 G))|discriminate].
    + eapply (W_take origin_ _ (Took (got_ 1 [])) Reading [] false); [reflexivity| |].
      * pose proof (R []) as R0. rewrite app_nil_r in R0. exact (R1_take _ _ _ _ _ _ _ _ R0 (or_intror (conj eq_refl G))).
      * apply E_took; [intros N; destruct (N (proj2 G))|discriminate].
  - cbn. auto 8.
Qed.

(** ** What comes unasked is no response (§9.2)

    A whole response arrives while no request waits.  Until the client
    has closed it sends nothing, if it follows the SHOULD; the
    octets are never read as the response to a request that comes later. *)
Example unasked ro s : c_in s = ok3 -> c_wait s = [] -> forall s', KStep (mkCcfg ro true Should) s s' ->
  c_got s' = c_got s /\ c_sent s' = c_sent s /\ (c_mode s' = MClosed \/ exists y, c_in s' = ok3 ++ y).
Proof.
  intros Ei Ew s' H. assert (K : forall y, blank (ok3 ++ y) = false) by (intros y; reflexivity).
  destruct H as [y ? ?|e ? ?|q u cl ? ? ? ? ? J|v u ? ?|q os r x' k ? Ew' ? ?|q os r x' k ? Ew' ? ?|q os st x' ? Ew' ? ?|n ? ? U N|?|]; cbn [c_got c_sent c_mode c_in]; try congruence.
  - rewrite Ei. eauto.
  - rewrite Ei. split; [reflexivity|]. split; [reflexivity|]. right. exists []. symmetry. apply app_nil_r.
  - rewrite (J Ew) in Ei. discriminate Ei.
  - rewrite Ei. split; [reflexivity|]. split; [reflexivity|]. right. exists []. symmetry. apply app_nil_r.
  - exfalso. rewrite Ei in U. rewrite (unowned_should ok3 n eq_refl U) in N. exact (N eq_refl).
  - rewrite Ei. split; [reflexivity|]. split; [reflexivity|]. right. exists []. symmetry. apply app_nil_r.
  - auto.
Qed.

(** ** Requests that are left without an answer (§9.6)

    Two requests are sent; the response to the first has "close".  The
    client closes, and the second still waits. *)
Definition last_ok : bytes := lines [B "HTTP/1.1 200 OK"; B "Connection: close"; B "Content-Length: 3"; []] ++ B "abc".
Example second_unanswered ro : exists s, KRun (mkCcfg ro true Should) cfresh s /\ length (c_sent s) = 2 /\ map fst (c_got s) = [0] /\ length (c_wait s) = 1 /\ c_mode s = MClosed.
Proof.
  set (c := mkCcfg ro true Should). set (q := q_of (B "GET")). set (u := ser q).
  assert (V : ReqOctets strict u q false) by (split; [vm_compute; discriminate|]; intros z; exact (ser_roundtrip q z ltac:(vm_compute; reflexivity))).
  assert (NC : says_close (req_fields q) = false) by reflexivity.
  assert (H : exists r x' k, ClientSays ro EOpen (B "GET") last_ok (CRead r x' k) /\ is_final q r = true /\ k = CClose).
  { exists (mkResponse (1, 1) 200 (B "OK") [(B "Connection", B "close"); (B "Content-Length", B "3")] (B "abc") []), [], CClose.
    split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|split; reflexivity]. }
  destruct H as (r & x' & k & H & F & ->).
  pose (s1 := mkCconn [] [] EOpen [q] [q] [] u [] MSend). pose (s2 := mkCconn [] [] EOpen [q; q] [q; q] [] (u ++ u) [] MSend).
  assert (R1 : KRun c cfresh s1).
  { eapply KR_step; [eapply KR_step; [apply KR_here|exact (K_start c cfresh q u false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(reflexivity))]|].
    refine (K_write c (mkCconn [] [] EOpen [q] [q] [] [] u MSend) u [] (or_introl eq_refl) _). symmetry. apply app_nil_r. }
  assert (R2 : KRun c cfresh s2).
  { eapply KR_step; [eapply KR_step; [exact R1|exact (K_start c s1 q u false eq_refl eq_refl eq_refl V ltac:(discriminate) ltac:(discriminate))]|].
    refine (K_write c (mkCconn [] [] EOpen [q; q] [q; q] [] u u MSend) u [] (or_introl eq_refl) _). symmetry. apply app_nil_r. }
  assert (R3 : KRun c cfresh (mkCconn last_ok last_ok EOpen [q; q] [q; q] [] (u ++ u) [] MSend)) by (eapply KR_step; [exact R2|exact (K_arrive c s2 last_ok eq_refl ltac:(discriminate))]).
  eexists. split; [eapply KR_step; [exact R3|exact (K_final c (mkCconn last_ok last_ok EOpen [q; q] [q; q] [] (u ++ u) [] MSend) q [q] r x' CClose (or_introl eq_refl) eq_refl H F)]|].
  cbn. auto.
Qed.
