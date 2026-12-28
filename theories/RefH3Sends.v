(** What the HTTP/3 controller hands to the transport, write by write.

    [RefH3Safe] says what has been written on each stream in all. The layer
    with the dynamic table works on single writes, so here is each of them:
    the opening and the GOAWAY of the control stream, the decoder stream,
    or whole frames of a request stream: a field section that fits, with
    the content after it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Support RefH3Whole RefH3Dynamic RefH3Follow RefH3Link RefH3Inlet RefH3Lone.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).

Definition neat (sv : bool) a : Prop := match a with
  | H3Send id b fin => (id = my_control sv /\ fin = false /\ exists n, b = put_frame 7 (vint62 n)) \/ (id = my_decoder sv /\ fin = false) \/
      (req id /\ exists fs t, fits fs = true /\ b = put_message fs t)
  | _ => True end.
Lemma sendless_neat sv a : Forall sendless a -> Forall (neat sv) a. Proof. apply Forall_impl. now intros [| | | |]. Qed.

(** ** The streams that a server reads *)
Definition apt l := req (l_id l) /\ l_dir l = Request /\ scan (l_dir l) (l_events l) = Some (l_phase l).
Definition apts c := c_server c = true -> Forall apt (m_lanes (c_in c)).
Lemma tell_apt d l e r f d' ys l' : apt l -> tell d l e r f = Ate d' ys l' -> apt l'.
Proof. intros (A & B & C). unfold tell. destruct (step _ _ _) as [p|] eqn:S; [|discriminate]. intros [= _ _ <-]. split; [exact A|]. split; [exact B|]. exact (scan_snoc _ _ _ _ _ C S). Qed.
Lemma chew1_apt who d l d' ys l' : apt l -> chew1 who d l = Ate d' ys l' -> apt l'.
Proof.
  intros A. pose proof A as (A1 & A2 & A3). unfold chew1. destruct (l_quit l); [discriminate|]. destruct (l_halt l) as [s|].
  - destruct (decode_section _ _ _); try discriminate. destruct (step _ _ _) as [p|] eqn:S; [|discriminate]. intros [= _ _ <-]. split; [exact A1|]. split; [exact A2|]. exact (scan_snoc _ _ _ _ _ A3 S).
  - destruct (read_one _ _) as [| | | |f r]; try discriminate. destruct (placement _ _ _); [|discriminate]. destruct f; try discriminate; try (now apply tell_apt). destruct (parse_section _ _ _ _); [|discriminate]. destruct (enqueue _ _); [|discriminate]. intros [= _ _ <-]. exact A.
Qed.
Lemma chew_apt who : forall fuel d xs l d' xs' l', apt l -> chew fuel who d xs l = inl (d',xs',l') -> apt l'.
Proof.
  induction fuel as [|n IH]; intros d xs l d' xs' l' A; cbn [chew]; [now intros [= _ _ <-]|]. destruct (chew1 who d l) as [|f|d1 ys l1] eqn:C; [now intros [= _ _ <-]|discriminate|]. exact (IH _ _ _ _ _ _ (chew1_apt _ _ _ _ _ _ A C)).
Qed.
Lemma sweep_apt who : forall todo d xs past d' xs' ls, Forall apt past -> Forall apt todo -> sweep who d xs past todo = inl (d',xs',ls) -> Forall apt ls.
Proof.
  induction todo as [|l todo IH]; intros d xs past d' xs' ls P T; cbn [sweep]; [now intros [= _ _ <-]|]. inversion T as [|? ? T1 T2]; subst. destruct (chew _ _ _ _ _) as [[[d2 xs2] l2]|f] eqn:C; [|discriminate].
  apply IH; [|exact T2]. apply Forall_app. split; [exact P|]. constructor; [exact (chew_apt _ _ _ _ _ _ _ _ T1 C)|constructor].
Qed.
Lemma swept_apt who m m' : Forall apt (m_lanes m) -> swept who m = inl m' -> Forall apt (m_lanes (counted m')).
Proof.
  intros A. unfold swept. destruct (sweep _ _ _ _ _) as [[[d xs] ls]|] eqn:S; [|discriminate]. intros [= <-]. replace (m_lanes (counted _)) with ls by (unfold counted; now destruct (owes_count _)). exact (sweep_apt _ _ _ _ _ _ _ _ (Forall_nil _) A S).
Qed.
Lemma change_apt ls id f : (forall l, apt l -> apt (f l)) -> Forall apt ls -> Forall apt (change ls id f).
Proof. intros H. induction 1 as [|l ls A F IH]; [constructor|]. cbn [change map]. constructor; [destruct (_ =? _); auto|exact IH]. Qed.
Lemma enroll_apt m id : req id -> Forall apt (m_lanes m) -> Forall apt (m_lanes (enroll m id Request)).
Proof. intros R F. cbn [enroll m_lanes]. apply Forall_app. split; [exact F|]. constructor; [|constructor]. split; [exact R|]. split; reflexivity. Qed.
Lemma lane_apt ls id l : Forall apt ls -> lane_of ls id = Some l -> apt l /\ l_id l = id.
Proof. intros F L. apply lane_in in L as [I E]. rewrite Forall_forall in F. auto. Qed.

(** ** The writes of the server *)
Lemma say_out c id dir b fin c' a : say c id dir b fin = Goes c' a -> a = [H3Send id b fin] /\ c_in c' = c_in c /\ c_server c' = c_server c /\ c_name c' = c_name c.
Proof. unfold say. destruct (swept _ _); [|discriminate]. now intros [= <- <-]. Qed.
Lemma notice_whole fs : put_frame 1 (block_of fs) = put_message fs []. Proof. unfold put_message, block_of. change (put_content []) with (@nil byte). now rewrite app_nil_r. Qed.
Lemma serve3_neat c id c' a : c_server c = true -> Forall apt (m_lanes (c_in c)) -> serve3 c id = Goes c' a -> Forall (neat true) a /\ c_server c' = true /\ Forall apt (m_lanes (c_in c')).
Proof.
  intros Sv F. unfold serve3. destruct (lane_of _ id) as [l|] eqn:L; [|now intros [= <- <-]]. destruct (lane_apt _ _ _ F L) as [(R & D & Sc) Id]. rewrite Id in R.
  destruct (due c l) as [|m|h b stop|code] eqn:Du; [now intros [= <- <-]| | |intros [= <- <-]; split; [repeat constructor|auto]].
  - intros E. apply say_out in E as (-> & E1 & E2 & _). rewrite E1, E2. split; [|auto]. constructor; [|constructor]. right. right. split; [exact R|]. exists RefH2App.go_ahead, []. split; [vm_compute; reflexivity|]. apply notice_whole.
  - destruct (due_answer _ _ _ _ _ D Sc Du) as (_ & _ & _ & M & _). cbv zeta. destruct (say _ _ _ _ _) as [c1 a1|] eqn:Y; [|discriminate]. apply say_out in Y as (-> & E1 & E2 & _). cbn [and_then].
    assert (N : neat true (H3Send id (put_message (RefH2App.section_of (decide3 (c_name c) h b)) (rsp_body (decide3 (c_name c) h b))) true)) by (right; right; split; [exact R|]; do 2 eexists; split; [exact (answer_fits (c_name c) h b _ M)|reflexivity]).
    destruct stop as [code|]; cbn [leave]; intros [= <- <-].
    + split; [constructor; [exact N|constructor; [exact I|constructor]]|]. cbn [with_in c_server c_in cease m_lanes]. split; [congruence|]. rewrite E1. apply change_apt; [|exact F]. intros q (Q1 & Q2 & Q3). now split.
    + split; [constructor; [exact N|constructor]|]. rewrite E1, E2. auto.
Qed.
Lemma serves_neat ids : forall c c' a, c_server c = true -> Forall apt (m_lanes (c_in c)) -> each serve3 ids c = Goes c' a -> Forall (neat true) a.
Proof.
  induction ids as [|id ids IH]; intros c c' a Sv F; cbn [each]; [intros [= _ <-]; constructor|]. destruct (serve3 c id) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (each serve3 ids c1) as [c2 a2|] eqn:G; [|discriminate]. intros [= _ <-].
  destruct (serve3_neat _ _ _ _ Sv F E) as (A & B & C). apply Forall_app. split; [exact A|]. exact (IH _ _ _ B C G).
Qed.
Lemma settle_neat c c' a : apts c -> settle c = Goes c' a -> Forall (neat (c_server c)) a.
Proof.
  intros F. unfold settle. destruct (swept _ _) as [m|[id f]] eqn:S; [|discriminate]. cbv zeta. change (c_server (with_in c (counted m))) with (c_server c). destruct (c_server c) eqn:Sv.
  - apply serves_neat; [exact Sv|]. exact (swept_apt _ _ _ (F Sv) S).
  - destruct (each collect3 _ _) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (finish c1) as [c2 a2|] eqn:G; [|discriminate]. intros [= _ <-]. apply sendless_neat, Forall_app. split; [exact (collects_sendless _ _ _ _ E)|exact (finish_sendless _ _ _ G)].
Qed.
Theorem step_neat c e c' a : apts c -> running_step c e = Goes c' a -> Forall (neat (c_server c)) a.
Proof.
  intros F. assert (Idle : Goes c [] = Goes c' a -> Forall (neat (c_server c)) a) by (intros [= _ <-]; constructor).
  assert (Settle : forall c1, c_server c1 = c_server c -> apts c1 -> settle c1 = Goes c' a -> Forall (neat (c_server c)) a) by (intros c1 E G H; rewrite <- E; exact (settle_neat _ _ _ G H)).
  assert (Rf : forall c1 id stop, refuse3 c1 id stop = Goes c' a -> Forall (neat (c_server c)) a) by (intros c1 id stop E; apply sendless_neat; exact (refuse3_sendless _ _ _ _ _ E)).
  assert (Po : forall m id b f, Forall apt (m_lanes m) -> Forall apt (m_lanes (pour m id b f))) by (intros m id b f G; apply change_apt; [|exact G]; intros l (A & B & C); unfold poured; destruct (_ || _); split; auto).
  destruct e as [p|d|id code|id code| | |id]; cbn [running_step]; try discriminate; cbv zeta.
  - destruct (peer_uni _ _).
    + unfold uni_came. cbv zeta. destruct (uni_step _ _ _ _ _) as [dr|]; [|discriminate]. destruct (kind_of _ _) as [k|]; [|now apply Settle]. destruct k; try now apply Settle.
      * destruct (instruct _ _ _ _) as [[m z]|] eqn:I; [|discriminate]. apply Settle; [reflexivity|]. unfold apts. cbn [with_ins with_in with_door c_server c_in]. rewrite (instruct_lanes _ _ _ _ _ _ I). exact F.
      * destruct (attend _ _); [|discriminate]. intros [= _ <-]. constructor.
    + destruct (request_id _) eqn:Q; [|destruct (_ && _); discriminate]. apply request_right in Q. unfold request_step. cbv zeta. destruct (known _ _); [apply Settle; [reflexivity|]; intros Sv; apply Po, F, Sv|]. destruct (negb _); [discriminate|]. destruct (late _ _); [apply Rf|].
      apply Settle; [reflexivity|]. intros Sv. apply Po. now apply enroll_apt, F.
  - destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|exact Idle]|]. destruct (request_id _); [|destruct (_ && _); discriminate]. destruct (c_server c); [destruct (over3 _ _); [exact Idle|apply Rf]|].
    destruct (known _ _); [|discriminate]. destruct (got _ _); [exact Idle|]. intros E. apply sendless_neat. exact (finish_sendless _ _ _ E).
  - destruct (my_critical _ _); [discriminate|]. destruct (_ && _); [apply Rf|exact Idle].
  - unfold leave3. destruct (c_server c) eqn:S1, (c_cut c); try exact Idle. cbv zeta. destruct (_ <? _)%Z; [|exact Idle]. intros [= _ <-]. constructor; [|constructor]. left. split; [reflexivity|]. split; [reflexivity|]. eauto.
  - unfold cancel3. destruct (negb _); [exact Idle|]. destruct (c_server c); [destruct (over3 _ _); [exact Idle|apply Rf]|]. destruct (got _ _); [exact Idle|]. cbn [leave and_then]. destruct (finish _) as [c2 a2|] eqn:G; [|discriminate]. intros [= _ <-]. apply sendless_neat. constructor; [exact I|exact (finish_sendless _ _ _ G)].
Qed.

(** ** The requests of the client *)
Lemma asks_neat : forall ps c c' a, (forall k j, In (k,j) ps -> req (stream_of k) /\ job3_ok (c_name c) j = true) -> each ask_one ps c = Goes c' a -> Forall (neat false) a.
Proof.
  induction ps as [|[k j] ps IH]; intros c c' a J; cbn [each]; [intros [= _ <-]; constructor|]. destruct (ask_one c (k,j)) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then]. destruct (each ask_one ps c1) as [c2 a2|] eqn:G; [|discriminate]. intros [= _ <-].
  unfold ask_one in E. cbv zeta in E. apply say_out in E as (-> & _ & _ & N). destruct (J k j (or_introl eq_refl)) as [R Ok]. apply Forall_app. split.
  - constructor; [|constructor]. right. right. split; [exact R|]. do 2 eexists. split; [exact (proj1 (job_sent _ _ Ok))|reflexivity].
  - apply (IH c1 c2); [|exact G]. intros k' j' I. rewrite N. apply J. now right.
Qed.
Lemma opened_jobs c0 : opened3 c0 -> c_server c0 = false -> forall k j, In (k,j) (combine (seq 0 (length (c_jobs c0))) (c_jobs c0)) -> req (stream_of k) /\ job3_ok (c_name c0) j = true.
Proof.
  intros [(name & ->)|(name & jobs & E)]; [discriminate|]. intros _. unfold conn3_client in E. destruct (_ && _) eqn:B; [|discriminate]. injection E as <-. cbn [conn3_open c_jobs c_name]. apply andb_true_iff in B as [B1 B2]. apply Z.ltb_lt in B2.
  intros k j I. pose proof (in_combine_l _ _ _ _ I) as K. pose proof (in_combine_r _ _ _ _ I) as J. apply in_seq in K. split; [apply stream_right; lia|]. rewrite forallb_forall in B1. now apply B1.
Qed.
Lemma ends3_neat c w sv : Forall (neat sv) (snd (ends3 c w)).
Proof. apply sendless_neat. unfold ends3, lost. cbn [snd]. destruct (c_server c); repeat constructor. Qed.

(** ** Every run *)
Definition hello sv := [H3Send (my_control sv) my_hello false; H3Send (my_decoder sv) (vint 3) false].
Theorem runs_neat c0 t c e : opened3 c0 -> runs3 c0 t c ->
  (Forall (neat (c_server c)) (snd (conn3_did c e)) /\ (c_life c = Waiting3 -> (forall p, e = H3Begin p -> bytes_eqb p alpn_h3 = false) /\ Forall sendless (snd (conn3_did c e)))) \/
  (c_life c = Waiting3 /\ (exists p, e = H3Begin p /\ bytes_eqb p alpn_h3 = true) /\ exists rest, snd (conn3_did c e) = hello (c_server c) ++ rest /\ Forall (neat (c_server c)) rest).
Proof.
  intros Op R. assert (Lo : Forall sendless (lost c)) by (unfold lost; destruct (c_server c); repeat constructor).
  assert (En : forall w, Forall sendless (snd (ends3 c w))) by (intros w; unfold ends3; cbn [snd]; apply Forall_app; split; [exact Lo|repeat constructor]).
  destruct (c_life c) as [| | |w] eqn:L.
  - assert (Quiet : (forall p, e = H3Begin p -> bytes_eqb p alpn_h3 = false) -> Forall sendless (snd (conn3_did c e)) -> (Forall (neat (c_server c)) (snd (conn3_did c e)) /\ (Waiting3 = Waiting3 -> (forall p, e = H3Begin p -> bytes_eqb p alpn_h3 = false) /\ Forall sendless (snd (conn3_did c e)))) \/
      (Waiting3 = Waiting3 /\ (exists p, e = H3Begin p /\ bytes_eqb p alpn_h3 = true) /\ exists rest, snd (conn3_did c e) = hello (c_server c) ++ rest /\ Forall (neat (c_server c)) rest)).
    { intros N S. left. split; [now apply sendless_neat|auto]. }
    destruct (live_alive _ _ _ Op R (or_introl L)) as [[_ ->]|(_ & X & _)]; [|congruence]. pose proof (R3_step _ _ _ e R) as R1.
    destruct e; try (apply Quiet; [discriminate|]; unfold conn3_did; rewrite L; first [exact Lo|constructor|apply En]). destruct (bytes_eqb protocol alpn_h3) eqn:Al; [|apply Quiet; [intros p [= <-]; exact Al|unfold conn3_did; rewrite L, Al; apply En]]. clear Quiet.
    right. split; [reflexivity|]. split; [eauto|]. destruct (begin3 c0) as [c' a|w] eqn:B.
    2: { exfalso. pose proof (coursed _ _ _ Op R1) as C. unfold conn3_did in C. rewrite L, Al, B in C. cbn [ends3 fst snd] in C.
      remember (t ++ [(H3Begin protocol,lost c0 ++ [H3Close (code3 w)])]) as t1 eqn:Et. remember (with_life c0 (Failed3 w)) as c1 eqn:Ec. assert (F : c_life c1 = Failed3 w) by now rewrite Ec.
      destruct C as [t1 c1 [[[_ Wt] _]|(_ & X & _)]|t1 c1 _ X _|t1 c1 _|t1 c1 e1 w1 A St _|t1 c1 e1 _ _]; try congruence; try discriminate F.
      - rewrite Et, events3_snoc in Wt. apply Forall_app in Wt as [_ Wt]. inversion Wt as [|? ? [Wt1|(? & Wt1)] _]; discriminate Wt1.
      - apply app_inj_tail in Et as [-> Et]. injection Et as -> _. assert (Li : c_life c1 = Waiting3).
        { destruct A as [[_ ->]|(So1 & Rn1 & _)]; [exact L|]. exfalso. pose proof (so_told _ _ _ So1) as T. destruct (live_alive _ _ _ Op R (or_introl L)) as [[[T0 _] _]|(_ & X & _)]; [|congruence]. rewrite T0 in T. discriminate T. }
        unfold stopped in St. rewrite Li in St. destruct St as (_ & P & _). rewrite (P _ eq_refl) in Al. discriminate.
      - apply app_inj_tail in Et as [_ Et]. injection Et as _ Et. symmetry in Et. now apply app_eq_nil in Et as [_ Et]. }
    unfold conn3_did. rewrite L, Al, B. cbn [snd]. unfold begin3 in B. cbn [and_then with_life c_server c_jobs c_name] in B. destruct (c_server c0) eqn:Sv; [injection B as _ <-; exists []; split; [reflexivity|constructor]|].
    destruct (each ask_one _ _) as [c1 a1|] eqn:E; [|discriminate]. cbn [and_then] in B. destruct (finish c1) as [c2 a2|] eqn:G; [|discriminate]. injection B as _ <-. exists (a1 ++ a2). split; [reflexivity|].
    apply Forall_app. split; [|apply sendless_neat; exact (finish_sendless _ _ _ G)]. eapply asks_neat; [|exact E]. cbn [with_life c_name]. exact (opened_jobs _ Op Sv).
  - left. split; [|discriminate]. unfold conn3_did. rewrite L. assert (Ap : apts c).
    { intros Sv. destruct (live_alive _ _ _ Op R (or_intror L)) as [[_ ->]|(S & _)]; [rewrite (proj2 (opened_waits _ Op)); constructor|]. pose proof (so_core _ _ _ S) as [K Sd]. unfold side in Sd. rewrite Sv in Sd. pose proof (co_in _ _ _ K) as M.
      pose proof (he_lanes _ _ _ _ _ _ M) as Fl. rewrite Forall_forall in *. intros l I. pose proof (Fl _ I) as Ok. split; [exact (lo_id _ _ _ Ok)|]. split; [|exact (lo_scan _ _ _ Ok)].
      assert (La : lane_of (m_lanes (c_in c)) (l_id l) = Some l). { destruct (lane_of (m_lanes (c_in c)) (l_id l)) as [q|] eqn:Q; [|apply (proj1 (lane_out _ _)) in Q; destruct Q; now apply in_map]. f_equal. symmetry. exact (lane_unique _ _ _ _ (he_apart _ _ _ _ _ _ M) I eq_refl Q). }
      exact (proj1 (se_lanes _ Sd _ _ La)). }
    assert (Li : forall c' a, live_step c e = Goes c' a -> Forall (neat (c_server c)) a).
    { intros c' a. unfold live_step. destruct (running_step c e) as [c1 a1|] eqn:E; [|discriminate]. intros [= _ <-]. apply Forall_app. split; [|exact (step_neat _ _ _ _ Ap E)]. unfold tell_back. destruct (flat_map _ _); [constructor|]. constructor; [|constructor]. right. left. auto. }
    destruct e; try (now apply sendless_neat); (destruct (live_step c _) as [c' a|w] eqn:E; [exact (Li _ _ eq_refl)|apply sendless_neat, En]).
  - left. split; [|discriminate]. unfold conn3_did. rewrite L. constructor.
  - left. split; [|discriminate]. unfold conn3_did. rewrite L. constructor.
Qed.
