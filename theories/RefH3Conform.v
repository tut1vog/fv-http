(** The final HTTP/3 entries, for the two programs in every run.

    [RefH3Safe.sound] ties a state to the octets that have come and gone.
    Here it is put into the terms of HF: the control and QPACK streams of
    this side, the peer's unidirectional streams, the exchanges, the
    answers of the server, the requests and outcomes of the client, and
    GOAWAY.  [RefH3Acts.http3_holds] says that every run has such a state:
    its own, or, when the connection is over, the last one before the end. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFOrigin H3Stream2 HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Message HFH3Frames HFH3Lifecycle
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefAim RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe.
From FvHttp Require HFWebTarget HFTargetUri RefH2App HFH3RequestPath HFGoaway HFQpackTransit HFTranslateTarget HFLengthPolicy HFMultiplexPolicy HFGenerate HFContext RefEntries SenderRules.
Import ListNotations String.StringSyntax.

(** ** Field compression *)
(** Whatever limits the peer has announced and in whatever order the
    sections and the cancellations of streams go, the sections of this
    side are those of an encoder of HF, and a decoder takes each of them
    at once.  The encoder never uses the dynamic table; it is a choice
    that RFC 9204 §2.1 leaves to it. *)
Inductive dialogue cap bound : list (nat * list field) -> encoder -> decoder -> Prop :=
| DI_start : dialogue cap bound [] (fresh cap bound) (init_decoder cap bound)
| DI_section l e d id fs e' d1 d2 : dialogue cap bound l e d -> emit e (plain_section id fs) fs e' ->
    receive_block lim d id (block_of fs) (plain_section id fs) d1 -> decoder_step d1 (Deliver (plain_section id fs) fs None) d2 ->
    dialogue cap bound (l ++ [(id,fs)]) e' d2
| DI_cancel l e d id e' : dialogue cap bound l e d -> respond e (Cancel id) = Some e' -> dialogue cap bound l e' d.
Theorem dialogue_history cap bound l e d : dialogue cap bound l e d -> HFQpackTransit.history lim cap bound e [] d.
Proof.
  induction 1 as [|l e d id fs e' d1 d2 _ IH E [_ B] D|l e d id e' _ IH R]; [constructor| |now apply HFQpackTransit.read_report with (2 := R)].
  eapply HFQpackTransit.local_event; [|exact D|discriminate]. eapply HFQpackTransit.local_event; [|exact B|discriminate]. now apply HFQpackTransit.write_section with (2 := E).
Qed.
Lemma fits_tame fs : fits fs = true -> Forall tame (map plain_line fs).
Proof. unfold fits. intros F. apply andb_true_iff in F as [Sz _]. apply Forall_map, Forall_forall. intros f I. rewrite forallb_forall in Sz. now apply plain_tame, Sz. Qed.
Theorem spoken cap bound l : Forall (fun p => fits (snd p) = true) l -> dialogue cap bound l (fresh cap bound) (init_decoder cap bound).
Proof.
  induction l as [|[id fs] l IH] using rev_ind; intros F; [constructor|]. apply Forall_app in F as [F1 F2]. pose proof (Forall_inv F2) as Ft. cbn [snd] in Ft. clear F2.
  set (s := plain_section id fs). set (d := init_decoder cap bound).
  assert (N : needed s = 0) by (unfold needed, refs; cbn; now rewrite plain_none).
  eapply DI_section with (e := fresh cap bound) (d := d) (d1 := HFQpackDecode.Decoder (resident_table d) 0 [s] bound); [exact (IH F1)| | |].
  - split; [symmetry; exact N|]. split; [apply plain_says|]. split; [|reflexivity]. unfold remember. cbn. unfold within_limit, blocked_count, blocked_ids. cbn. lia.
  - split; [exact (plain_back (resident_table d) id _ (fits_tame _ Ft))|]. constructor. unfold enqueue. cbn [pending app d init_decoder]. fold s.
    replace (blocked_count _ [s]) with 0 by reflexivity. reflexivity.
  - assert (E : d = HFQpackDecode.Decoder (resident_table d) (Nat.max 0 (ric s)) [] bound) by reflexivity. rewrite E at 2.
    apply (deliver (HFQpackDecode.Decoder (resident_table d) 0 [s] bound) s [] fs false); [cbn [pending take_first]; change (stream s =? stream s) with (id =? id); now rewrite Nat.eqb_refl|apply plain_decoded].
Qed.
Corollary cancelled_too cap bound l id e d : dialogue cap bound l e d -> exists e', respond e (Cancel id) = Some e' /\ dialogue cap bound l e' d.
Proof. intros D. eexists. split; [reflexivity|]. eapply DI_cancel; [exact D|reflexivity]. Qed.

(** ** The streams of this side that carry no message *)
Lemma my_view : view_of my_settings 1 = Some table_room /\ view_of my_settings 7 = Some blocked_room /\ from_local (view_of my_settings) = m_dec fresh_in.
Proof. repeat split. Qed.
(** The peer, reading the control stream with the rules of HF, gets the
    settings and then, after a GOAWAY, its number; there is nothing else. *)
Lemma settings_back who r : read_one Open (put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings) ++ r) = Next (FSettings my_settings) r /\
  transition (plain who) NeedSettings (FSettings my_settings) (Live (Active (view_of my_settings) None None)).
Proof.
  split; [|exact (enter_right who NeedSettings (FSettings my_settings))].
  assert (E : put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings) = [x04;x05;x01;x50;x00;x07;x10]) by (vm_compute; reflexivity).
  rewrite E. unfold read_one, envelope, take_integer, my_settings. vm_compute. reflexivity.
Qed.
Record control_said who cut (octets : bytes) : Prop := {
  cs_reads : exists rest, RefH3Door.typed octets Control rest /\ drunk who NeedSettings rest (Active (view_of my_settings) cut None) [];
  cs_first : forall reason : Prop, reason -> send_settings my_settings reason }.
Lemma control_reads who cut : (forall n, cut = Some n -> who = AtClient /\ n mod 4 = 0 /\ in_range n) ->
  control_said who cut (my_hello ++ match cut with Some n => put_frame 7 (vint62 n) | None => [] end).
Proof.
  intros C. constructor.
  - set (g := match cut with Some n => put_frame 7 (vint62 n) | None => [] end). exists (put_frame 4 (flat_map (fun p => vint (fst p) ++ vint (snd p)) my_settings) ++ g).
    split; [unfold my_hello; rewrite <- app_assoc; unfold RefH3Door.typed, read_type; rewrite vint_read by (unfold vlimit; lia); reflexivity|].
    assert (U : undoubled (FSettings my_settings)) by (intros ps [= <-]; repeat constructor; cbn; lia).
    destruct (settings_back who g) as [R T]. unfold g in *. destruct cut as [n|].
    + destruct (C _ eq_refl) as (-> & M & Rg). eapply DR_next; [eapply DR_next; [apply DR_here|exact R|exact T|exact U]| | |].
      * rewrite <- (app_nil_r (put_frame 7 (vint62 n))). apply goaway62_back. unfold in_range in Rg. unfold top. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_mul, Nat2Z.inj_pow. change (Z.of_nat 64 * Z.of_nat 256 ^ Z.of_nat 7)%Z with (2 ^ 62)%Z. exact Rg.
      * unfold transition. cbn [receiver plain]. unfold goaway_update, HFGoaway.receive, HFGoaway.kind_ok, HFGoaway.decreasing, goaway_side. now rewrite M.
      * intros ps X. discriminate X.
    + eapply DR_next; [apply DR_here|exact R|exact T|exact U].
  - intros reason W. split; [repeat constructor; cbn; lia|]. split; [|now right]. intros i v [E|[E|[]]]; injection E as <- <-; intros X; cbn in X; lia.
Qed.

(** ** The exchanges *)
Definition requests c := if c_server c then c_in c else c_out c.
Definition responses c := if c_server c then c_out c else c_in c.
Definition events_of m id := match lane_of (m_lanes m) id with Some l => l_events l | None => [] end.
Definition method_at c id := match lane_of (m_lanes (responses c)) id with Some l => match l_dir l with Reply m => m | _ => [] end | None => [] end.
Definition traded c id := Transaction id id (events_of (requests c) id) (events_of (responses c) id) (method_at c id).
(** What came to a regular end: the server has answered, or the client has
    its answer.  A CONNECT is not among them; it is refused on its head
    ([turned_down]). *)
Definition ended3 c id := if c_server c then replied c id = true /\ method_at c id <> s_CONNECT else exists st b, In (id,Answered3 st b) (c_got c).
Record exchanged3 es acts c id : Prop := {
  ex_id : identifiers AtClient Bidi id;
  ex_valid : request_ok (method_at c id) (events_of (requests c) id) = true /\ reply_ok (method_at c id) (events_of (responses c) id) = true;
  ex_done : exists l o, lane_of (m_lanes (c_in c)) id = Some l /\ lane_of (m_lanes (c_out c)) id = Some o /\ whole l = true /\ whole o = true /\ sent acts id = l_seen o /\ exists z, heard es id = l_seen l ++ z }.
Definition honest c := Forall (fun j => job3_ok (c_name c) j = true) (c_jobs c).
Lemma answered_said name l h o : answered name l h o -> l_fin o = true -> exists i b, let r := decide3 name h b in
  (i = [] \/ i = [RefH2App.go_ahead]) /\ field_values (HFUri.B ":method") h = [method3 h] /\ closed_with o (Reply (method3 h)) i (RefH2App.section_of r) (rsp_body r) /\
  ((RefH2App.is_connect h = true /\ tunnel_ok h = true /\ b = []) \/ (RefH2App.is_connect h = false /\ whole l = true /\ request_ok (method3 h) (l_events l) = true /\ willing h = true /\ b = content_of l)).
Proof. intros [(i & I & A)] F. rewrite F in A. destruct A as (b & _ & M & C & X). exists i,b. split; [tauto|]. auto. Qed.
Lemma infos i : i = [] \/ i = [RefH2App.go_ahead] -> forallb info_ok i = true.
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.
Lemma connect_is h : field_values (HFUri.B ":method") h = [method3 h] -> RefH2App.is_connect h = bytes_eqb (method3 h) s_CONNECT.
Proof. intros M. unfold RefH2App.is_connect, method3, RefH2App.the. now rewrite M. Qed.
Theorem ended_right es acts n c id : core es acts n c -> n = count c -> honest c -> ended3 c id -> exchanged3 es acts c id.
Proof.
  intros [K S] -> J D. unfold ended3, side in *. destruct (c_server c) eqn:Sv.
  - destruct D as [R N]. unfold replied in R. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [|discriminate].
    destruct (se_said _ S _ _ O) as (l & h & L & H & A). destruct (answered_said _ _ _ _ A R) as (i & b & I & M & C & X). destruct (out_lane _ _ _ _ _ K O) as (Nu & Io & _).
    unfold method_at, responses in *. rewrite Sv, O, (cl_dir _ _ _ _ _ C) in N.
    destruct X as [(X & _)|(_ & W & Q & _ & ->)]; [rewrite (connect_is _ M) in X; apply bytes_eqb_eq in X; contradiction|].
    destruct (control_apart (c_server c) id Nu) as [N1 N2]. constructor.
    + exact Nu.
    + unfold method_at, requests, responses, events_of. rewrite Sv, L, O, (cl_dir _ _ _ _ _ C). split; [exact Q|]. rewrite (cl_events _ _ _ _ _ C).
      apply fitting_reply; [exact (proj1 (decided3 _ _ _ _ M))|exact N|now apply infos].
    + exists l,o. destruct (co_heard _ _ _ K _ _ L) as (z & Z & _). split; [exact L|]. split; [exact O|]. split; [exact W|]. split; [exact (cl_whole _ _ _ _ _ C)|]. split; [rewrite (co_said _ _ _ K _ N1 N2), O; reflexivity|eauto].
  - destruct D as (st & b & G). destruct (as_got _ _ _ S _ _ G) as (l & L & W & m & Dl & E). destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & _). destruct (asking_dir _ _ _ _ _ S L) as (k & j & Kj & Ek & Nj & Dj).
    destruct (as_jobs _ _ _ S _ _ Kj Nj) as (l' & o & L' & _ & O & C). rewrite <- Ek in L', O. assert (l' = l) as -> by congruence.
    assert (Jo : job3_ok (c_name c) j = true) by (unfold honest in J; rewrite Forall_forall in J; apply J; exact (nth_error_In _ _ Nj)).
    destruct (control_apart (c_server c) id Nu) as [N1 N2]. constructor.
    + exact Nu.
    + unfold method_at, requests, responses, events_of. rewrite Sv, L, O, Dj. split; [rewrite (cl_events _ _ _ _ _ C); exact (proj1 (proj2 (job_sent _ _ Jo)))|].
      rewrite Dj in Dl. injection Dl as <-. unfold outcome_of in E. destruct (reply_ok _ _); [reflexivity|discriminate].
    + exists l,o. destruct (co_heard _ _ _ K _ _ L) as (z & Z & _). split; [exact L|]. split; [exact O|]. split; [exact W|]. split; [exact (cl_whole _ _ _ _ _ C)|]. split; [rewrite (co_said _ _ _ K _ N1 N2), O; reflexivity|eauto].
Qed.
(** The two endpoints of the audit: this side as it has read, and a prompt
    peer as it reads what this side has sent. The peer has not promised
    any table to this side's encoder ([default_value]); it is not needed. *)
Definition audited c (s : endpoint AtServer) (k : endpoint AtClient) :=
  if c_server c then profile _ s = lim /\ registered s = d_kinds (c_door c) /\ advertised _ s = view_of my_settings /\ journal s = m_log (c_in c) /\ last_state s = m_dec (c_in c) /\
      registered k = my_streams true /\ journal k = m_log (c_out c)
  else profile _ k = lim /\ registered k = d_kinds (c_door c) /\ advertised _ k = view_of my_settings /\ journal k = m_log (c_in c) /\ last_state k = m_dec (c_in c) /\
      registered s = my_streams false /\ journal s = m_log (c_out c).
Theorem all_audited es acts c : core es acts (count c) c -> honest c -> exists s k, audited c s k /\
  forall ids, NoDup ids -> (forall id, In id ids -> ended3 c id) -> completed_set s k unextended nohop noweb nopush (map (traded c) ids).
Proof.
  intros K J. pose proof (proj1 K) as B. pose proof (dr_streams _ _ _ (co_door _ _ _ B)) as S1. pose proof (co_in _ _ _ B) as I1. pose proof (co_out _ _ _ B) as I2.
  assert (R1 : receiver_log lim (me c) (d_kinds (c_door c)) (view_of my_settings) (m_log (c_in c)) (m_dec (c_in c))) by (split; [exact S1|exact (he_trace _ _ _ _ _ _ I1)]).
  assert (R2 : receiver_log lim (peer c) (my_streams (c_server c)) default_value (m_log (c_out c)) (m_dec (c_out c))).
  { split; [|exact (he_trace _ _ _ _ _ _ I2)]. pose proof (opened_streams (c_server c)) as X. exact X. }
  assert (Go : forall ids, NoDup ids -> NoDup (List.map HFH3Audit.request_id (List.map (traded c) ids))) by (intros ids N; rewrite List.map_map; change (NoDup (List.map (fun x : nat => x) ids)); now rewrite List.map_id).
  assert (Co : forall id, ended3 c id -> in_range id /\ exchange unextended nohop noweb id id (events_of (requests c) id) (events_of (responses c) id) (method_at c id) /\
    completed id (m_log (c_in c)) (m_dec (c_in c)) nopush (events_of (c_in c) id) /\ completed id (m_log (c_out c)) (m_dec (c_out c)) nopush (events_of (c_out c) id)).
  { intros id E. destruct (ended_right _ _ _ _ _ K eq_refl J E) as [Nu [V1 V2] (l & o & L & O & W & W' & _)]. split; [exact (proj1 Nu)|]. split; [apply both_exchange; auto; apply Nat.eqb_eq; exact (proj2 Nu)|].
    unfold events_of. rewrite L, O. apply lane_in in L as [L El]. apply lane_in in O as [O Eo]. split.
    - rewrite <- El. exact (proj1 (whole_completed _ _ _ _ _ I1 L W)).
    - rewrite <- Eo. exact (proj1 (whole_completed _ _ _ _ _ I2 O W')). }
  unfold audited, peer, me, requests, responses in *. destruct (c_server c) eqn:Sv; cbn [side3 opposite] in *.
  - exists (Endpoint AtServer lim _ _ _ _ R1),(Endpoint AtClient lim _ _ _ _ R2). split; [repeat split|]. intros ids N A. split; [now apply Go|]. apply Forall_map, Forall_forall. intros id I. destruct (Co _ (A _ I)) as (C1 & C2 & C3 & C4).
    unfold paired, traded, requests, responses. rewrite Sv. cbn [HFH3Audit.request_id HFH3Audit.response_id request_events response_events method journal last_state]. auto.
  - exists (Endpoint AtServer lim _ _ _ _ R2),(Endpoint AtClient lim _ _ _ _ R1). split; [repeat split|]. intros ids N A. split; [now apply Go|]. apply Forall_map, Forall_forall. intros id I. destruct (Co _ (A _ I)) as (C1 & C2 & C3 & C4).
    unfold paired, traded, requests, responses. rewrite Sv. cbn [HFH3Audit.request_id HFH3Audit.response_id request_events response_events method journal last_state]. auto.
Qed.

(** ** What the server answers *)
Definition head_at c id := match lane_of (m_lanes (c_in c)) id with Some l => match head_of l with Some h => h | None => [] end | None => [] end.
(** The answer to a CONNECT is a final message all the same. *)
Lemma fitting_final m r i : fitting3 m r -> (m = s_CONNECT -> 300 <= rsp_status r) -> forallb info_ok i = true ->
  HFH3RequestPath.finished_message unextended nohop noweb (Reply m) (map Headers i ++ says (RefH2App.section_of r) (rsp_body r)) HFH3RequestPath.NormalFin.
Proof.
  intros F M I. split; [reflexivity|]. pose proof F as [A B0 _ [D1 D2] E G].
  assert (Sc : scan (Reply m) (map Headers i ++ says (RefH2App.section_of r) (rsp_body r)) = Some (Content i (RefH2App.section_of r) (pieces (rsp_body r)))).
  { unfold scan. enough (X : forall k, consume (Reply m) (Await k) (map Headers i ++ says (RefH2App.section_of r) (rsp_body r)) = Some (Content (k ++ i) (RefH2App.section_of r) (pieces (rsp_body r)))) by exact (X []).
    clear -I B0. induction i as [|x i IH]; intros k.
    - cbn [map app]. rewrite app_nil_r. apply says_scan. exact (final_next m _ _ B0).
    - cbn [map app consume step]. cbn [forallb] in I. apply andb_true_iff in I as [I1 I2]. unfold info_ok in I1. apply andb_true_iff in I1 as [_ I1].
      assert (X : next_is_interim (Reply m) x = true) by (cbn [next_is_interim]; unfold informational; destruct (field_values status_name x) as [|v [|]]; try discriminate; rewrite !andb_true_iff in I1; now destruct I1 as [[[_ ->] ->] _]).
      rewrite X, (IH I2), <- app_assoc. reflexivity. }
  exists i,(RefH2App.section_of r),(pieces (rsp_body r)). left. split; [exact Sc|]. destruct (replies_ok _ _ B0) as [P Gq].
  split; [apply Forall_forall; intros x X; rewrite forallb_forall in I; now apply info_right, I|]. exists (rsp_status r). split; [split; [now apply layout_right|exact P]|]. split; [exact Gq|].
  split; [exact Logic.I|]. split; [intros _; reflexivity|]. right. split; [intros [E1 E2]; specialize (M E1); lia|].
  unfold no_body in *. rewrite (proj2 (Nat.eqb_neq _ _) D2) in *. assert (Z : (rsp_status r <? 200) = false) by (apply Nat.ltb_ge; lia). rewrite Z, orb_false_r in *.
  rewrite pieces_size. destruct (bytes_eqb m s_HEAD) eqn:H; cbn [orb] in *.
  - left. split; [left; now apply bytes_eqb_eq|rewrite E; [reflexivity|now rewrite ?H]].
  - destruct (rsp_status r =? 304) eqn:T; [left; split; [right; right; right; now apply Nat.eqb_eq|rewrite E; [reflexivity|]; rewrite ?H, ?orb_true_r; reflexivity]|]. right. split; [|apply size_right, G; [now rewrite andb_false_r|apply pieces_size]].
    apply Nat.eqb_neq in T. intros [X|[X|[X|X]]]; try lia. subst m. discriminate.
Qed.
Record answer3 acts c id : Prop := {
  a3_id : identifiers AtClient Bidi id;
  a3_right : exists i b, let h := head_at c id in let m := method3 h in let r := decide3 (c_name c) h b in
    (i = [] \/ i = [RefH2App.go_ahead]) /\ field_values (HFUri.B ":method") h = [m] /\
    (** the octets, the message, and its end *)
    sent acts id = put_notes i ++ put_message (RefH2App.section_of r) (rsp_body r) /\ shut acts id = true /\
    HFH3RequestPath.finished_message unextended nohop noweb (Reply m) (map Headers i ++ says (RefH2App.section_of r) (rsp_body r)) HFH3RequestPath.NormalFin /\
    (** the service: the one of HTTP/1.1, with its duties *)
    RefEntries.entry_duties (as3 (c_name c) h b) r /\ HFGenerate.OriginDate HFContext.Should HFGenerate.NoClock (rsp_status r) (rsp_fields r) /\
    ((RefH2App.is_connect h = true /\ b = [] /\ 400 <= rsp_status r < 500) \/
     (ended3 c id /\ willing h = true /\ (forall l, lane_of (m_lanes (c_in c)) id = Some l -> b = content_of l) /\
       (RefEntries.granted r = true -> served3 (c_name c) h b))) }.
Lemma asked_path m h es : request_ok m es = true -> opening es = h -> (exists r, RefH2App.the (HFUri.B ":path") h = x2f :: r) \/ RefH2App.the (HFUri.B ":path") h = [x2a].
Proof.
  unfold request_ok. destruct (RefH3Message.settled (scan Request es)) as [[[[i h'] bs] tr]|] eqn:S; [|discriminate]. destruct i; [|discriminate]. rewrite !andb_true_iff. intros [[[_ A] _] _] <-.
  rewrite (opening_ok _ _ _ _ _ _ S eq_refl). unfold asks in A. rewrite !andb_true_iff in A. destruct A as [[_ A] _].
  destruct (field_values method_name h') as [|? [|]]; try discriminate. destruct (field_values scheme_name h') as [|? [|]]; try discriminate. destruct (field_values path_name h') as [|p [|]] eqn:P; try discriminate.
  rewrite !andb_true_iff in A. destruct A as [_ A]. unfold RefH2App.the. change (HFUri.B ":path") with path_name. rewrite P. cbn [hd].
  unfold HFWebTarget.web_pathb in A. apply orb_true_iff in A as [A|A]; [left; now apply HFTargetUri.origin_slash, matchb_spec|]. apply andb_true_iff in A as [_ A]. right. now apply bytes_eqb_eq.
Qed.
Lemma phase_opening d es s h : scan d es = Some s -> d = Request -> (match s with Content _ x _ | Ended _ x _ _ => Some x | Await _ => None end) = Some h -> (forall i x bs, s = Content i x bs \/ (exists t, s = Ended i x bs t) -> i = []) -> opening es = h.
Proof.
  intros S -> H I. destruct s as [i|i x bs|i x bs t]; try discriminate; injection H as ->.
  - apply (opening_ok Request es i h bs None); [now rewrite S|]. eapply I. left. reflexivity.
  - apply (opening_ok Request es i h bs (Some t)); [now rewrite S|]. eapply I. right. eauto.
Qed.
Theorem answers_right es acts n c id : core es acts n c -> n = count c -> c_server c = true -> replied c id = true -> answer3 acts c id.
Proof.
  intros K0 -> Sv R. pose proof K0 as [K S]. unfold side in S. rewrite Sv in S. pose proof R as R'. unfold replied in R'. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [|discriminate].
  destruct (se_said _ S _ _ O) as (l & h & L & H & A). destruct (answered_said _ _ _ _ A R') as (i & b & I & M & C & X). destruct (out_lane _ _ _ _ _ K O) as (Nu & Io & _).
  destruct (control_apart (c_server c) id Nu) as [N1 N2]. constructor; [exact Nu|]. exists i,b. unfold head_at. rewrite L, H. cbv zeta. split; [exact I|]. split; [exact M|].
  split; [rewrite (co_said _ _ _ K _ N1 N2), O; exact (cl_seen _ _ _ _ _ C)|]. split; [rewrite (co_shut _ _ _ K); apply over_in; now right|].
  assert (Cn : RefH2App.is_connect h = true -> 400 <= rsp_status (decide3 (c_name c) h b) < 500) by (intros Co; now apply connect_refused3).
  split.
  { apply fitting_final; [exact (proj1 (decided3 _ _ _ _ M))| |now apply infos]. intros E. enough (400 <= rsp_status (decide3 (c_name c) h b)) by lia. apply Cn. rewrite (connect_is _ M). now apply bytes_eqb_eq. }
  split; [exact (duties3 _ _ _ _ M)|]. split; [apply undated3|]. destruct X as [(X & _ & ->)|(X & W & Q & V & ->)]; [left; auto|]. right.
  split; [unfold ended3; rewrite Sv; split; [exact R|]; unfold method_at, responses; rewrite Sv, O, (cl_dir _ _ _ _ _ C); intros E; rewrite (connect_is _ M), E in X; discriminate|].
  split; [exact V|]. split; [intros l0 E; congruence|]. intros G. apply (granted_served _ _ _ _ M); [|exact G].
  destruct (in_lane _ _ _ _ _ K L) as (_ & _ & Ok). pose proof (lo_scan _ _ _ Ok) as Sc. destruct (se_lanes _ S _ _ L) as [Dl _]. rewrite Dl in Sc.
  apply (asked_path _ _ _ Q). unfold request_ok in Q. rewrite Sc in Q. eapply phase_opening; [exact Sc|reflexivity|unfold head_of in H; destruct (l_phase l); exact H|].
  intros j x bs [E|(t & E)]; rewrite E in Q; cbn [RefH3Message.settled] in Q; destruct j; [reflexivity|discriminate|reflexivity|discriminate].
Qed.

(** ** What the client asks, and what it reports *)
Record asked3 acts name k (j : job3) : Prop := {
  as_id : identifiers AtClient Bidi (stream_of k);
  as_octets : sent acts (stream_of k) = put_message (ask3 name j) (job_body j) /\ shut acts (stream_of k) = true;
  as_message : HFH3RequestPath.finished_message unextended nohop noweb Request (says (ask3 name j) (job_body j)) HFH3RequestPath.NormalFin;
  as_target : HFTranslateTarget.projected HFTranslateTarget.H3 (job_method j) (web_ref https name (job_path j)) (ask3 name j) /\ request_origin (ask3 name j) = site https name;
  as_length : HFLengthPolicy.ua_length (SenderRules.anticipates_content (job_method j) = true \/ job_body j <> []) (SenderRules.anticipates_content (job_method j) = true) (job_body j) (ask3 name j) False False }.
Lemma request_finished m es : request_ok m es = true -> m <> s_CONNECT /\ accepted unextended nohop noweb Request es.
Proof.
  intros Q. split; [|unfold request_ok in Q; destruct (RefH3Message.settled (scan Request es)) as [[[[i h] bs] tr]|] eqn:S; [|discriminate]; destruct i; [|discriminate]; rewrite !andb_true_iff in Q; destruct Q as [[[L A] T] Z]].
  - unfold request_ok in Q. destruct (RefH3Message.settled _) as [[[[i h] bs] tr]|]; [|discriminate]. destruct i; [|discriminate]. rewrite !andb_true_iff in Q. destruct Q as [[[_ A] _] _]. exact (proj1 (asks_ok _ _ A)).
  - destruct (asks_ok _ _ A) as [N C]. assert (W : HFH3Frames.whole unextended nohop noweb Request [] h bs tr).
    { split; [reflexivity|]. exists m. split; [split; [now apply layout_right|exact C]|]. split; [now apply tail_right|]. split; [contradiction|]. apply ordinary_size; [exact N|]. now apply size_right. }
    unfold RefH3Message.settled in S. destruct (scan _ _) as [[|i0 h' bs'|i0 h' bs' t]|] eqn:SC; try discriminate; injection S as -> -> -> <-; exists [],h,bs; [left; auto|right; eauto].
Qed.
(** An outcome of the report, for job [j] on stream [stream_of k]. *)
Definition told3 (es : list event3) acts c k (j : job3) x :=
  let id := stream_of k in
  match x with
  | Answered3 st b => ended3 c id /\ exchanged3 es acts c id /\ method_at c id = job_method j /\
      exists i h bs tr, RefH3Message.settled (scan (Reply (job_method j)) (events_of (c_in c) id)) = Some (i,h,bs,tr) /\ response_control h st /\ 200 <= st /\ b = concat bs
  | Malformed3 => exists l, lane_of (m_lanes (c_in c)) id = Some l /\ whole l = true /\ (exists z, heard es id = l_seen l ++ z) /\ framed (l_seen l) (l_frames l) [] /\
      ~ accepted unextended nohop noweb (Reply (job_method j)) (l_events l)
  | WasReset3 code => In (H3Reset id code) es
  | Unprocessed3 => exists n, peer_cut c = Some n /\ status_of (Some n) id = NotProcessed
  | Lost3 => got c id = false
  | Cancelled3 => In (H3Cancel id) es end.
Lemma reply_status m es i h bs tr : RefH3Message.settled (scan (Reply m) es) = Some (i,h,bs,tr) -> reply_ok m es = true -> exists st, replies h = Some st.
Proof. unfold reply_ok. intros ->. destruct (replies h); [eauto|]. now rewrite andb_false_r. Qed.
Lemma whole_phase es acts c id l : base es acts c -> lane_of (m_lanes (c_in c)) id = Some l -> whole l = true -> framed (l_seen l) (l_frames l) [] /\ scan (l_dir l) (l_events l) = Some (l_phase l).
Proof. intros K L W. apply lane_in in L as [I _]. exact (proj2 (whole_completed _ _ _ _ _ (co_in _ _ _ K) I W)). Qed.
Lemma settled_head d l i h bs tr : scan d (l_events l) = Some (l_phase l) -> RefH3Message.settled (scan d (l_events l)) = Some (i,h,bs,tr) -> head_of l = Some h /\ content_of l = concat bs.
Proof. intros S E. rewrite S in E. unfold head_of, content_of. cbn [RefH3Message.settled] in E. destruct (l_phase l); try discriminate; injection E as -> -> -> _; auto. Qed.
Theorem got_told es acts c k j x : core es acts (count c) c -> honest c -> c_server c = false -> nth_error (c_jobs c) k = Some j -> In (stream_of k,x) (c_got c) -> told3 es acts c k j x.
Proof.
  intros K0 J Sv Nj G. pose proof K0 as [K S]. unfold side in S. rewrite Sv in S. destruct (as_got _ _ _ S _ _ G) as (l & L & X). destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & _).
  assert (Kj : k < count c) by (unfold count; apply nth_error_Some; congruence). destruct (as_jobs _ _ _ S _ _ Kj Nj) as (l' & o & L' & Dl & O & C). assert (l' = l) as -> by congruence.
  assert (Jo : job3_ok (c_name c) j = true) by (unfold honest in J; rewrite Forall_forall in J; apply J; exact (nth_error_In _ _ Nj)).
  assert (NC : job_method j <> s_CONNECT) by exact (proj1 (request_finished _ _ (proj1 (proj2 (job_sent _ _ Jo))))).
  destruct x as [st b|code| | | |]; cbn [outcome_right told3] in *.
  - assert (E3 : ended3 c (stream_of k)) by (unfold ended3; rewrite Sv; eauto). destruct X as (W & m & Dm & E). rewrite Dl in Dm. injection Dm as <-.
    split; [exact E3|]. split; [exact (ended_right _ _ _ _ _ K0 eq_refl J E3)|]. split; [unfold method_at, responses; now rewrite Sv, L, Dl|].
    destruct (whole_phase _ _ _ _ _ K L W) as [_ Sc]. rewrite Dl in Sc. unfold outcome_of in E. destruct (reply_ok _ _) eqn:Q; [|discriminate].
    unfold events_of. rewrite L. destruct (RefH3Message.settled (scan (Reply (job_method j)) (l_events l))) as [[[[i h] bs] tr]|] eqn:T; [|unfold reply_ok in Q; rewrite T in Q; discriminate].
    destruct (settled_head _ _ _ _ _ _ Sc T) as [H1 H2]. rewrite H1 in E. destruct (replies h) as [st'|] eqn:P; [|discriminate]. injection E as -> ->. exists i,h,bs,tr. split; [reflexivity|]. destruct (replies_ok _ _ P) as [P1 P2]. auto.
  - rewrite Il in X. apply X.
  - rewrite Il in X. destruct X as (_ & n & P & Le). exists n. split; [exact P|]. now apply not_processed_above.
  - destruct X as (W & m & Dm & E). rewrite Dl in Dm. injection Dm as <-. destruct (whole_phase _ _ _ _ _ K L W) as [Fr Sc]. rewrite Dl in Sc.
    exists l. split; [exact L|]. split; [exact W|]. destruct (co_heard _ _ _ K _ _ L) as (z & Z & _). split; [eauto|]. split; [exact Fr|]. intros A.
    assert (T : exists i h bs tr, RefH3Message.settled (scan (Reply (job_method j)) (l_events l)) = Some (i,h,bs,tr)) by (destruct A as (i & h & bs & [[-> _]|(t & -> & _)]); cbn [RefH3Message.settled]; eauto).
    destruct T as (i & h & bs & tr & T). pose proof (reply_full _ _ _ _ _ _ _ A NC T) as Q. destruct (reply_status _ _ _ _ _ _ T Q) as [st P]. destruct (settled_head _ _ _ _ _ _ Sc T) as [H1 _].
    unfold outcome_of in E. rewrite Q, H1, P in E. discriminate.
  - destruct X.
  - rewrite Il in X. apply X.
Qed.
Lemma nth_combine {A} (l : list A) : forall n k p, nth_error (combine (seq n (length l)) l) k = Some p -> fst p = n + k /\ nth_error l k = Some (snd p).
Proof.
  induction l as [|x l IH]; intros n [|k] p; cbn; try discriminate; [intros [= <-]; cbn; split; [lia|reflexivity]|]. intros H. destruct (IH _ _ _ H) as [E1 E2]. split; [lia|exact E2].
Qed.
(** The report: one entry for each job, in their order. *)
Definition reported3 es acts c (rs : list (nat * outcome3)) := length rs = length (c_jobs c) /\
  forall k r, nth_error rs k = Some r -> exists j, nth_error (c_jobs c) k = Some j /\ fst r = stream_of k /\ told3 es acts c k j (snd r).
Theorem report_right es acts c : core es acts (count c) c -> honest c -> c_server c = false -> reported3 es acts c (outcomes c).
Proof.
  intros K J Sv. unfold reported3, outcomes. split; [rewrite !length_map, length_combine, length_seq; lia|]. intros k r H. rewrite map_map, nth_error_map in H.
  destruct (nth_error (combine _ _) k) as [[n j]|] eqn:E; [|discriminate]. cbn [option_map fst] in H. injection H as <-. destruct (nth_combine _ _ _ _ E) as [A B]. cbn [fst snd] in *. cbn [plus] in A. subst n.
  exists j. split; [exact B|]. split; [reflexivity|]. fold (stream_of k). destruct (find _ (c_got c)) as [[i x]|] eqn:F.
  - apply find_some in F as [F1 F2]. cbn [fst] in F2. apply Nat.eqb_eq in F2. subst i. cbn [snd]. now apply got_told.
  - cbn [told3]. unfold got. destruct (existsb _ _) eqn:X; [|reflexivity]. apply existsb_exists in X as (y & Y1 & Y2). pose proof (find_none _ _ F _ Y1) as Z. cbn beta in Z. congruence.
Qed.
Theorem asks_said es acts c : core es acts (count c) c -> honest c -> c_server c = false ->
  (forall k j, nth_error (c_jobs c) k = Some j -> asked3 acts (c_name c) k j) /\
  forall id, identifiers AtClient Bidi id -> sent acts id <> [] -> exists k j, nth_error (c_jobs c) k = Some j /\ id = stream_of k.
Proof.
  intros [K S] J Sv. unfold side in S. rewrite Sv in S. split.
  - intros k j Nj. assert (Kj : k < count c) by (unfold count; apply nth_error_Some; congruence). destruct (as_jobs _ _ _ S _ _ Kj Nj) as (l & o & L & _ & O & C).
    assert (Jo : job3_ok (c_name c) j = true) by (unfold honest in J; rewrite Forall_forall in J; apply J; exact (nth_error_In _ _ Nj)). destruct (job_sent _ _ Jo) as (_ & Q & P1 & P2).
    destruct (in_lane _ _ _ _ _ K L) as (Nu & _ & _). destruct (control_apart (c_server c) _ Nu) as [N1 N2]. constructor; auto.
    + split; [rewrite (co_said _ _ _ K _ N1 N2), O; exact (cl_seen _ _ _ _ _ C)|]. rewrite (co_shut _ _ _ K). apply over_in. right. unfold replied. rewrite O. exact (cl_fin _ _ _ _ _ C).
    + split; [reflexivity|exact (proj2 (request_finished _ _ Q))].
    + pose proof (job_length (c_name c) j) as X. destruct j as [[m p] b]. exact X.
  - intros id Nu Ne. destruct (control_apart (c_server c) _ Nu) as [N1 N2]. rewrite (co_said _ _ _ K _ N1 N2) in Ne. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [|contradiction].
    destruct (as_only _ _ _ S id o (or_intror O)) as (k & A & B & ->). destruct (nth_error (c_jobs c) k) as [j|] eqn:E; [eauto|]. apply nth_error_None in E. lia.
Qed.

(** ** GOAWAY *)
Lemma accumulated l : forall a, (Z.of_nat (fold_left accumulate l a) < (Z.of_nat a + 1) * 256 ^ Z.of_nat (length l))%Z.
Proof.
  induction l as [|b l IH]; intros a; cbn [fold_left length]; [cbn; lia|]. specialize (IH (accumulate a b)). unfold accumulate in *. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
  assert (B0 : bnat b < 256) by (destruct b; apply Nat.ltb_lt; reflexivity). assert (P : (0 < 256 ^ Z.of_nat (length l))%Z) by (apply Z.pow_pos_nonneg; lia). nia.
Qed.
Lemma integer_range x n y : take_integer x = Some (n,y) -> in_range n.
Proof.
  unfold take_integer, in_range. destruct x as [|b x]; [discriminate|]. set (w := width b - 1). set (a0 := bnat b mod 64). assert (M : a0 < 64) by (apply Nat.mod_upper_bound; lia). clearbody a0. destruct (w <=? length x) eqn:L; [|discriminate]. intros [= <- _]. apply Nat.leb_le in L.
  eapply Z.lt_le_trans; [apply accumulated|]. rewrite length_firstn, (Nat.min_l _ _ L).
  assert (W : w <= 7) by (unfold w, width; destruct (bnat b <? 64), (bnat b <? 128), (bnat b <? 192); lia). assert (P : (256 ^ Z.of_nat w <= 256 ^ 7)%Z) by (apply Z.pow_le_mono_r; lia).
  assert (P0 : (0 < 256 ^ Z.of_nat w)%Z) by (apply Z.pow_pos_nonneg; lia). change (2 ^ 62)%Z with (64 * 256 ^ 7)%Z. revert M P P0. generalize a0 (256 ^ Z.of_nat w)%Z (256 ^ 7)%Z. clear. intros a u v M P P0. nia.
Qed.
Lemma goaway_range e x n y : read_one e x = Next (FGoaway n) y -> in_range n.
Proof.
  unfold read_one. destruct (envelope x) as [[t z]|] eqn:E; [|destruct e, x; discriminate]. destruct (decode t) as [f|] eqn:D; [|discriminate]. intros [= -> _].
  assert (X : singleton FGoaway (HFH3ControlWire.payload t) = Some (FGoaway n)).
  { destruct t as [ty pl]. unfold decode in D. cbn [tag HFH3ControlWire.payload] in *.
    do 14 (destruct ty as [|ty]; [first [exact D|exfalso; unfold singleton in D; destruct (settings_payload pl), (take_integer pl) as [[? [|? ?]]|]; discriminate]|]). discriminate. }
  destruct (singleton_exact _ _ _ X) as (i & T & [= ->]). exact (integer_range _ _ _ T).
Qed.
Lemma last_cut who x st y : drunk who NeedSettings x st y -> forall p n m, st = Active p (Some n) m -> in_range n /\ exists old, HFGoaway.receive (goaway_side who) true old n = HFGoaway.Cut n.
Proof.
  induction 1 as [|st1 y f z st2 D IH R T U]; intros p n m E; [discriminate|]. subst st2. destruct st1 as [|p1 g1 m1].
  - destruct (first_is_settings _ _ _ T) as (fs & q & _ & _ & X). discriminate.
  - unfold transition in T. cbn [receiver plain] in T. destruct (placement who Control f); [|discriminate]. destruct f; try discriminate.
    + destruct T as [[_ T]|[_ T]]; [|discriminate]. injection T; intros; subst; eauto.
    + unfold goaway_update in T. destruct (HFGoaway.receive _ _ _ _) as [k| |] eqn:G; try discriminate. injection T as _ <- _.
      assert (id = n) as -> by (unfold HFGoaway.receive in G; destruct (_ && _); [now injection G|discriminate]). split; [exact (goaway_range _ _ _ _ R)|]. exists g1. exact G.
    + unfold increase in T. destruct (max_update m1 id); [|discriminate]. injection T; intros; subst; eauto.
    + injection T; intros; subst; eauto.
Qed.
Theorem cut_noticed es acts c n : base es acts c -> peer_cut c = Some n -> exists id old, notice_on (me c) (d_kinds (c_door c)) id old n.
Proof.
  intros K P. unfold peer_cut in P. destruct (d_st (c_door c)) as [|p [k|] m] eqn:S; try discriminate. injection P as ->. pose proof (co_door _ _ _ K) as G.
  destruct (RefH3Door.settled _ _ _ _ _ _ G S) as (id & rest & I & _ & D). destruct (last_cut _ _ _ _ D _ _ _ eq_refl) as (R & old & C). exists id,old. split; [split; [exact (dr_numbers _ _ _ G _ _ I)|exact I]|]. auto.
Qed.

(** ** One state *)
(** What is due has been done: every whole request, and every lawful
    CONNECT, has its answer or is refused; every whole response is in the report,
    and nothing waits for what a GOAWAY has ruled out. *)
Definition up_to_date c := forall id l, lane_of (m_lanes (c_in c)) id = Some l ->
  if c_server c then (whole l = true \/ (exists h, head_of l = Some h /\ RefH2App.is_connect h && tunnel_ok h = true)) -> replied c id = true \/ In id (c_gone c)
  else (whole l = true \/ exists n, peer_cut c = Some n /\ n <= id) -> got c id = true.
Lemma content_done es acts n c : core es acts n c -> (forall id, content1 c id) -> up_to_date c.
Proof.
  intros [K S] C id l L. specialize (C id l L). unfold side in S. destruct (in_lane _ _ _ _ _ K L) as (_ & Il & _). destruct (c_server c) eqn:Sv.
  - intros H. unfold due in C. rewrite Il in C. destruct (l_quit l) eqn:Q; cbn [orb] in C.
    + destruct (se_lanes _ S _ _ L) as [_ O]. apply O, over_in in Q. tauto.
    + destruct (over3 c id) eqn:O; [apply over_in in O; tauto|]. destruct (head_of l) as [h|] eqn:Hd.
      * destruct (RefH2App.is_connect h && tunnel_ok h) eqn:Co; [discriminate|]. destruct H as [W|(h' & E & X)]; [|congruence]. rewrite W in C. destruct (request_ok _ _ && _); discriminate.
      * destruct H as [W|(h' & E & _)]; [|discriminate]. rewrite W in C. discriminate.
  - intros H. destruct C as [C|[W C]]; [exact C|]. destruct H as [H|(i & P & Le)]; [congruence|]. specialize (C _ P). lia.
Qed.
(** Once the peer's SETTINGS have been read, its own half is no
    assumption any more: they came first on the one control stream that it
    has. [why]: what it has to say for leaving out a reserved setting. *)
Theorem peer_started who arr dr p g m : doored who arr dr -> d_st dr = Active p g m -> exists id ps rest, (forall j, In (j,Control) (d_kinds dr) <-> j = id) /\
  RefH3Door.typed (arr id) Control rest /\ (exists z, read_one Open rest = Next (FSettings ps) z) /\ forall why : Prop, why -> sender_start [id] (FSettings ps) True why.
Proof.
  intros G E. destruct (RefH3Door.settled _ _ _ _ _ _ G E) as (id & rest & I & T & D).
  assert (X : forall st y, drunk who NeedSettings rest st y -> st = NeedSettings /\ y = rest \/ exists ps z, read_one Open rest = Next (FSettings ps) z /\ undoubled (FSettings ps) /\ exists q, transition (plain who) NeedSettings (FSettings ps) (Live q)).
  { clear. induction 1 as [|st1 y f z st2 D IH R T U]; [now left|]. right. destruct IH as [[-> ->]|IH]; [|exact IH]. destruct (first_is_settings _ _ _ T) as (ps & q & -> & _). exists ps,z. eauto. }
  destruct (X _ _ D) as [[F _]|(ps & z & R & U & q & Tr)]; [discriminate|]. exists id,ps,rest. split.
  { intros j. split; [intros J; exact (unique_critical _ _ Control _ _ (dr_streams _ _ _ G) eq_refl J I)|intros ->; exact I]. }
  split; [exact T|]. split; [eauto|]. intros why W. split; [eauto|]. split; [exact Logic.I|]. exists ps. split; [reflexivity|]. split; [exact (U _ eq_refl)|]. split; [|now right].
  destruct (first_is_settings _ _ _ Tr) as (ps' & p' & [= <-] & [Pr _] & _). inversion Pr; subst. assumption.
Qed.
Record Facts3 es acts c : Prop := {
  (** This side's control stream, as the peer reads it by the rules of
      HF: SETTINGS first, then at most one GOAWAY. Together with the
      peer's half it is an established session; and that half holds as soon
      as its SETTINGS have been read. *)
  f3_control : identifiers (me c) Uni (my_control (c_server c)) /\ control_said (peer c) (c_cut c) (sent acts (my_control (c_server c)));
  f3_session : forall (reason : Prop) ids first started why, reason -> sender_start ids first started why ->
    if c_server c then established ids [my_control true] first (FSettings my_settings) started True why reason
    else established [my_control false] ids (FSettings my_settings) first True started reason why;
  f3_peer_half : forall p g m, d_st (c_door c) = Active p g m -> exists id ps rest, (forall j, In (j,Control) (d_kinds (c_door c)) <-> j = id) /\
    RefH3Door.typed (heard es id) Control rest /\ (exists z, read_one Open rest = Next (FSettings ps) z) /\ forall why : Prop, why -> sender_start [id] (FSettings ps) True why;
  (** Its decoder stream: what the decoder has to tell, by its log. *)
  f3_decoder : identifiers (me c) Uni (my_decoder (c_server c)) /\ RefH3Door.typed (sent acts (my_decoder (c_server c))) HFH3Control.Decoder (flat_map write_feedback (reports (m_log (c_in c))));
  (** There are no others but request streams. *)
  f3_streams : forall id, sent acts id <> [] -> id = my_control (c_server c) \/ id = my_decoder (c_server c) \/ identifiers AtClient Bidi id;
  f3_orderly : orderly acts;
  (** Its field sections, for any limits of the peer. *)
  f3_sections : forall cap bound l, (forall id fs, In (id,fs) l -> exists o, lane_of (m_lanes (c_out c)) id = Some o /\ In (Headers fs) (l_events o)) ->
    HFQpackTransit.history lim cap bound (fresh cap bound) [] (init_decoder cap bound) /\ dialogue cap bound l (fresh cap bound) (init_decoder cap bound);
  (** The peer's unidirectional streams, and its QPACK instructions. *)
  f3_peer : doored (me c) (heard es) (c_door c) /\ channels es c;
  (** Both directions of the request streams. *)
  f3_audit : exists s k, audited c s k /\ forall ids, NoDup ids -> (forall id, In id ids -> ended3 c id) -> completed_set s k unextended nohop noweb nopush (map (traded c) ids);
  f3_exchange : forall id, ended3 c id -> exchanged3 es acts c id;
  f3_prompt : up_to_date c;
  f3_server : c_server c = true -> (forall id, replied c id = true -> answer3 acts c id) /\
    forall n, c_cut c = Some n -> HFGoaway.send HFGoaway.Client None n (fun id => replied c id = true) /\ HFGoaway.history HFGoaway.Client [n] /\
      forall id l, lane_of (m_lanes (c_in c)) id = Some l -> HFGoaway.refused n id -> In id (c_gone c) /\ shut acts id = true;
  f3_client : c_server c = false -> (forall k j, nth_error (c_jobs c) k = Some j -> asked3 acts (c_name c) k j) /\
    (forall id, identifiers AtClient Bidi id -> sent acts id <> [] -> exists k j, nth_error (c_jobs c) k = Some j /\ id = stream_of k) /\
    reported3 es acts c (outcomes c) /\ (forall n, peer_cut c = Some n -> exists id old, notice_on AtClient (d_kinds (c_door c)) id old n);
  (** A client ends the connection when nothing is left to wait for, a
      server never by itself. *)
  f3_persistence : forall plan, plan = (match c_life c with Finished3 => HFMultiplexPolicy.End | _ => HFMultiplexPolicy.Keep end) ->
    if c_server c then HFMultiplexPolicy.server_advice False False plan
    else HFMultiplexPolicy.client_advice (exists k, k < count c /\ got c (stream_of k) = false) False plan }.
Theorem sound_facts es acts c : sound es acts c -> honest c -> Facts3 es acts c.
Proof.
  intros [K0 St Co Ch Lf To] J. pose proof K0 as [K S].
  assert (Cut : forall n, c_cut c = Some n -> peer c = AtClient /\ n mod 4 = 0 /\ in_range n).
  { intros n E. unfold side in S. destruct (c_server c) eqn:Sv; [|rewrite (proj2 (as_plain _ _ _ S)) in E; discriminate]. unfold peer, me. rewrite Sv. split; [reflexivity|]. destruct (se_cut _ S _ E) as (A & B & _). auto. }
  constructor.
  - split; [unfold me; destruct (c_server c); (split; [now vm_compute|reflexivity])|]. rewrite (co_control _ _ _ K). now apply control_reads.
  - intros reason ids first started why W H. assert (M : forall i, sender_start [i] (FSettings my_settings) True reason).
    { intros i. split; [eauto|]. split; [exact I|]. exists my_settings. split; [reflexivity|]. exact (cs_first _ _ _ (control_reads AtServer None ltac:(discriminate)) _ W). }
    destruct (c_server c); (split; [first [exact H|apply M]|first [exact H|apply M]]).
  - intros p g m. exact (peer_started _ _ _ _ _ _ (co_door _ _ _ K)).
  - split; [unfold me; destruct (c_server c); (split; [now vm_compute|reflexivity])|]. rewrite To. reflexivity.
  - intros id N. destruct (Nat.eq_dec id (my_control (c_server c))) as [|N1]; [now left|]. destruct (Nat.eq_dec id (my_decoder (c_server c))) as [|N2]; [right; now left|]. right. right.
    rewrite (co_said _ _ _ K _ N1 N2) in N. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [|contradiction]. exact (proj1 (out_lane _ _ _ _ _ K O)).
  - exact (co_orderly _ _ _ K).
  - intros cap bound l H. assert (D : dialogue cap bound l (fresh cap bound) (init_decoder cap bound)); [|split; [exact (dialogue_history _ _ _ _ _ D)|exact D]].
    apply spoken, Forall_forall. intros [id fs] I0. destruct (H _ _ I0) as (o & O & E). cbn [snd]. unfold side in S. destruct (c_server c) eqn:Sv.
    + destruct (se_said _ S _ _ O) as (x & h & _ & _ & [(i & I & A)]).
      assert (G : forall i', (i' = [] \/ i' = [RefH2App.go_ahead]) -> In (Headers fs) (map Headers i') -> fits fs = true) by (intros i' [-> | ->] E1; [destruct E1|destruct E1 as [E1|[]]; injection E1 as <-; vm_compute; reflexivity]).
      destruct (l_fin o); [destruct A as (b & _ & M & _ & [_ E1 _ _ _ _ E2])|destruct A as [_ [_ E1 _ _ _ _ _]]]; rewrite E1 in E; [|apply (G i); [tauto|exact E]].
      apply in_app_or in E as [E|E]; [apply (G i); [tauto|exact E]|]. unfold says in E. destruct E as [E|E]; [injection E as <-; exact E2|apply in_map_iff in E as (? & E & _); discriminate].
    + destruct (as_only _ _ _ S id o (or_intror O)) as (k & A & B & ->). destruct (nth_error (c_jobs c) k) as [j|] eqn:Nj; [|apply nth_error_None in Nj; lia]. destruct (as_jobs _ _ _ S _ _ A Nj) as (x & o' & _ & _ & O' & [_ E1 _ _ _ _ E2]).
      assert (o' = o) as -> by congruence. rewrite E1 in E. cbn [map app] in E. unfold says in E. destruct E as [E|E]; [injection E as <-; exact E2|apply in_map_iff in E as (? & E & _); discriminate].
  - split; [exact (co_door _ _ _ K)|exact Ch].
  - now apply all_audited with (es := es) (acts := acts).
  - intros id E. now apply ended_right with (n := count c).
  - now apply content_done with (es := es) (acts := acts) (n := count c).
  - intros Sv. split; [intros id R; now apply answers_right with (es := es) (n := count c)|]. intros n E. unfold side in S. rewrite Sv in S. destruct (se_cut _ S _ E) as (M & Rg & X).
    assert (Sd : HFGoaway.send HFGoaway.Client None n (fun id => replied c id = true)).
    { split; [now apply Nat.eqb_eq|]. split; [reflexivity|]. intros id R. destruct (Nat.lt_ge_cases id n) as [L|L]; [exact L|exfalso]. unfold replied in R. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [|discriminate].
      destruct (se_said _ S _ _ O) as (l & h & Li & _). destruct (X _ _ L Li) as [G _]. destruct (se_gone _ S _ G) as [Rp _]. unfold replied in Rp. rewrite O in Rp. congruence. }
    split; [exact Sd|]. split; [constructor; [constructor|exact (HFGoaway.sender_accepted _ _ _ _ Sd)]|]. intros id l Li Le. destruct (X _ _ Le Li) as [G _]. split; [exact G|]. rewrite (co_shut _ _ _ K). apply over_in. now left.
  - intros Sv. destruct (asks_said _ _ _ K0 J Sv) as [A B]. split; [exact A|]. split; [exact B|]. split; [now apply report_right|]. intros n P. destruct (cut_noticed _ _ _ _ K P) as (id & old & N). unfold me in N. rewrite Sv in N. eauto.
  - intros plan ->. unfold lifeful in Lf. unfold side in S. destruct (c_server c) eqn:Sv; rewrite Lf; [discriminate|]. destruct (all_got c) eqn:G; [|discriminate]. intros _. left. intros (k & Lk & N).
    destruct (nth_error (c_jobs c) k) as [j|] eqn:Nj; [|apply nth_error_None in Nj; unfold count in Lk; lia]. destruct (as_jobs _ _ _ S _ _ Lk Nj) as (l & _ & L & _).
    unfold all_got in G. rewrite forallb_forall in G. rewrite G in N; [discriminate|]. unfold lane_ids. apply lane_in in L as [L <-]. now apply in_map.
Qed.
