(** A run of an HTTP/3 program from the outside: how it was given up, whom
    its requests are for, and for whom its answers speak.

    [given_up] finds in the run of a connection that was given up the
    event at which that happened, with its ground in the terms of HF and
    on the octets up to there, and shows that afterwards nothing is done.
    [asked_origin] and [served_origin] are the two statements that tie a
    run to the origin the connection is about; the second goes with one
    exchange at a time, from the octets of the request to those of the
    response ([served_at]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFH3ControlWire HFH3ControlSettings HFH3Fields HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Origin RefAim.
From FvHttp Require RefEntries RefH2Fault HFOrigin HFTargetUri HFTranslateTarget HFResource HFH3BaseResume.
Import ListNotations.

(** ** Giving up *)
Record up_at c0 (t : trace3) c t1 c1 e w t2 : Prop := {
  ua_run : t = t1 ++ (e,lost c1 ++ [H3Close (code3 w)]) :: t2 /\ runs3 c0 t1 c1;
  (** Until then the connection was in order. *)
  ua_before : alive c0 t1 c1;
  ua_state : c = with_life c1 (Failed3 w);
  ua_ground : ground (events3 t1 ++ [e]) c1 e w;
  (** It is no failure of this program and no refusal without a reason. *)
  ua_cause : blame3 w <> OfThisSide /\ blame3 w <> OfPeer RefH2Fault.AuditOnly;
  (** What the client then reports is what it has got. *)
  ua_report : c_server c1 = false -> In (H3Give (outcomes c1)) (lost c1);
  ua_after : Forall (fun p => snd p = []) t2 }.
Lemma begins_well c0 c' : opened3 c0 -> forall w, begin3 c0 = c' -> c' <> Stops w.
Proof. intros Op w <- E. destruct (begin_right [] c0 alpn_h3 Op (fun _ => eq_refl)) as (c & a & F & _). congruence. Qed.
Theorem given_up c0 t c w : opened3 c0 -> runs3 c0 t c -> c_life c = Failed3 w -> exists t1 c1 e t2, up_at c0 t c t1 c1 e w t2.
Proof.
  intros Op R. induction R as [|t c e R IH]; intros F; [rewrite (proj1 (opened_fresh _ Op)) in F; discriminate|].
  assert (Over : (exists w', c_life c = Failed3 w') -> exists t1 c1 e0 t2, up_at c0 (t ++ [(e,snd (conn3_did c e))]) (fst (conn3_did c e)) t1 c1 e0 w t2).
  { intros (w' & L). unfold conn3_did in *. rewrite L in *. cbn [fst snd] in *. rewrite L in F. injection F as ->. destruct (IH eq_refl) as (t1 & c1 & e1 & t2 & [[-> A] B C D E G H]).
    exists t1,c1,e1,(t2 ++ [(e,[])]). constructor; auto; [split; [now rewrite <- app_assoc|exact A]|apply Forall_app; auto]. }
  assert (Now : alive c0 t c -> stopped c e w -> conn3_did c e = ends3 c w -> exists t1 c1 e0 t2, up_at c0 (t ++ [(e,snd (conn3_did c e))]) (fst (conn3_did c e)) t1 c1 e0 w t2).
  { intros A S E. rewrite E. cbn [ends3 fst snd]. exists t,c,e,[]. pose proof (stops_grounded _ _ _ _ _ Op A S) as G. constructor; auto.
    - split; [|apply no_audit_only]. destruct w as [| | | |? []| | | |]; try discriminate. destruct G.
    - intros Sv. unfold lost. rewrite Sv. now left. }
  pose proof (coursed _ _ _ Op R) as Co. destruct (c_life c) as [| | |w'] eqn:L; [| | |eauto].
  - assert (A : alive c0 t c) by (inversion Co as [t1 c1 A E1 E2|t1 c1 _ X _ E1 E2|t1 c1 A E1 E2|t1 c1 e1 w1 A B D E1 E2|t1 c1 e1 A [B|(w1 & B)] E1 E2]; subst; try congruence; try discriminate; exact A).
    assert (C0 : c = c0) by (destruct A as [[_ A]|(_ & A & _)]; [exact A|congruence]).
    pose proof F as F'. unfold conn3_did in F'. rewrite L in F'. pose proof (Now A) as N. unfold conn3_did, stopped in N. rewrite L in N.
    destruct e as [p|d|id code|id code| | |id]; cbn [ends3 fst with_life c_life] in F'; try (injection F' as <-); try discriminate; try congruence.
    + destruct (bytes_eqb p alpn_h3) eqn:P.
      * destruct (begin3 c) as [c' a|w1] eqn:B; [|rewrite C0 in B; destruct (begins_well _ _ Op _ B eq_refl)]. exfalso.
        rewrite C0 in B. destruct (begin_right (events3 []) c0 p Op (fun _ => eq_refl)) as (c2 & a2 & B2 & S & _). rewrite B2 in B. injection B as -> ->.
        pose proof (so_life _ _ _ S) as Lf. unfold lifeful in Lf. cbn [fst] in F'. destruct (c_server c'); [|destruct (all_got c')]; congruence.
      * cbn [ends3 fst with_life c_life] in F'. injection F' as <-. unfold conn3_did. rewrite L, P. apply N; [split; [reflexivity|]; split; [intros q [= <-]; exact P|split; [now intros [|(? & ?)]|discriminate]]|reflexivity].
    + unfold conn3_did. rewrite L. apply N; [repeat split; try discriminate; now intros [|(? & ?)]|reflexivity].
    + unfold conn3_did. rewrite L. apply N; [repeat split; try discriminate; now intros [|(? & ?)]|reflexivity].
    + unfold conn3_did. rewrite L. apply N; [repeat split; try discriminate; now intros [|(? & ?)]|reflexivity].
  - assert (A : alive c0 t c) by (inversion Co as [t1 c1 A E1 E2|t1 c1 _ X _ E1 E2|t1 c1 A E1 E2|t1 c1 e1 w1 A B D E1 E2|t1 c1 e1 A [B|(w1 & B)] E1 E2]; subst; try congruence; try discriminate; exact A).
    assert (So : sound (events3 t) (acts3 t) c) by (destruct A as [[_ ->]|(A & _)]; [rewrite (proj1 (opened_fresh _ Op)) in L; discriminate|exact A]).
    assert (E : e = H3Ends \/ e <> H3Ends) by (destruct e; auto; right; discriminate). destruct E as [->|E]; [unfold conn3_did in F; rewrite L in F; discriminate|].
    assert (D : conn3_did c e = match live_step c e with Goes c' a => (c',a) | Stops w => ends3 c w end) by (unfold conn3_did; rewrite L; destruct e; try reflexivity; contradiction).
    pose proof (live_right _ _ _ e So L) as Lr. rewrite D in F. destruct (live_step c e) as [c' a|w1] eqn:St.
    + exfalso. destruct Lr as [S _]. pose proof (so_life _ _ _ S) as Lf. unfold lifeful in Lf. cbn [fst] in F. destruct (c_server c'); [|destruct (all_got c')]; congruence.
    + cbn [ends3 fst with_life c_life] in F. injection F as <-. apply Now; [exact A|unfold stopped; now rewrite L|exact D].
  - unfold conn3_did in F. rewrite L in F. cbn [fst] in F. congruence.
Qed.

(** ** The settings of this side, and the notice *)
(** Its SETTINGS stand on their own: nothing is resumed, so what came
    before are the defaults. *)
Theorem settings_compliant : HFH3BaseResume.base_ok default_value (view_of my_settings) my_settings.
Proof.
  destruct (first_is_settings _ _ _ (proj2 (settings_back AtServer []))) as (fs & p & [= <-] & [A _] & [= <-]). split; [exact A|]. split; [split|].
  - apply HFH3BaseResume.all_limits. split; [apply Nat.le_0_l|]. split; [apply Nat.le_0_l|exact I].
  - intros i K N. now destruct N.
  - intros N. now destruct N.
Qed.
(** Told to take no more requests, an open server says so in a GOAWAY,
    unless it has said so before or there is no identifier left. *)
Definition used_up c := exists id, In id (lane_ids (c_in c)) /\ ~ in_range (id + 4).
Theorem leave_noticed c c' a : c_life c = Running3 -> c_server c = true -> conn3_did c H3Leave = (c',a) ->
  HFH3Session.advance_notice True (used_up c) (exists n, c_cut c' = Some n) False.
Proof.
  intros L Sv E _ Nu. left. unfold conn3_did in E. rewrite L in E. unfold live_step, running_step, leave3 in E. rewrite Sv in E. destruct (c_cut c) as [n|] eqn:Ct; [injection E as <- _; eauto|].
  destruct (_ <? _)%Z eqn:Z; [injection E as <- _; exists (last_id c); reflexivity|]. destruct Nu. apply Z.ltb_ge in Z. unfold last_id, used_up in *.
  induction (lane_ids (c_in c)) as [|i l IH]; cbn [map fold_right] in Z; [exfalso; cbn in Z; lia|]. destruct (Nat.max_spec (i + 4) (fold_right Nat.max 0 (map (fun id => id + 4) l))) as [[_ M]|[_ M]]; rewrite M in Z.
  - destruct (IH Z) as (j & J & K). exists j. split; [now right|exact K].
  - exists i. split; [now left|]. unfold in_range. lia.
Qed.

(** ** The origin *)
Lemma sent_still acts y id : Forall (fun a => ~ stream_act a) y -> sent (acts ++ y) id = sent acts id /\ shut (acts ++ y) id = shut acts id.
Proof.
  intros F. rewrite sent_app, shut_app. enough (X : sent y id = [] /\ shut y id = false) by (destruct X as [-> ->]; now rewrite app_nil_r, orb_false_r).
  induction F as [|a y H _ [A B]]; [auto|]. unfold sent, shut in *. cbn [flat_map existsb]. rewrite A, B. destruct a; cbn [stream_act] in H; try (destruct (H I)); auto.
Qed.
(** Every request the client has on the wire is one of its jobs, for the
    origin that the connection is about, at any moment of any run. *)
Definition asks_for c0 (t : trace3) o := forall id, identifiers AtClient Bidi id -> sent (acts3 t) id <> [] ->
  exists k j, id = stream_of k /\ nth_error (c_jobs c0) k = Some j /\ asked3 (acts3 t) (c_name c0) k j /\ request_origin (ask3 (c_name c0) j) = Some o.
Theorem asked_origin c0 t c o : opened3 c0 -> runs3 c0 t c -> c_server c0 = false -> site https (c_name c0) = Some o -> asks_for c0 t o.
Proof.
  intros Op R Sv St id Nu Ne. destruct (h3_state _ _ _ (http3_holds _ _ _ Op R)) as [[_ Q]|(es & acts & c1 & K & F & _)].
  - destruct Ne. exact (proj1 (sent_still [] _ id Q)).
  - destruct (ke_acts _ _ _ _ _ _ K) as (y & Y & Q). destruct (ke_forth _ _ _ _ _ _ K) as (F1 & F2 & F3 & _). rewrite Y in *. rewrite (proj1 (sent_still acts y id Q)) in Ne.
    destruct (f3_client _ _ _ F ltac:(congruence)) as (A & B & _). destruct (B _ Nu Ne) as (k & j & Nj & ->). pose proof (A _ _ Nj) as X. rewrite F2, F3 in *. exists k,j. split; [reflexivity|]. split; [exact Nj|].
    destruct X as [X1 X2 X3 X4 X5]. destruct (sent_still acts y (stream_of k) Q) as [S1 S2]. split; [constructor; auto; now rewrite S1, S2|]. rewrite (proj2 X4). exact St.
Qed.
(** One answer of the server, tied at both ends to what went over the
    connection.  [l] is the request stream, [h] the head on it, which is
    the instance [inst] of the octets that have come, [b] the content, and
    [decide3 name h b] the response whose octets are the ones written
    there.  The decision to grant, the target and its origin are about this
    [h] and this [b] and nothing else. *)
Lemma first_head : forall es s h, consume Request (Await []) es = Some s -> head_in s = Some h -> exists a b, es = a ++ Headers h :: b /\ head_count a = 0.
Proof.
  induction es as [|e es IH]; intros s h C H; cbn [consume] in C; [injection C as <-; discriminate|]. destruct (step Request (Await []) e) as [q|] eqn:S; [|discriminate].
  destruct e; cbn [step next_is_interim switched] in S; try discriminate.
  2-3: repeat match type of S with (if ?x then _ else _) = _ => destruct x end; try discriminate; injection S as <-; destruct (IH _ _ C H) as (a & b & -> & N); eexists (_ :: a),b; (split; [reflexivity|exact N]).
  injection S as <-. exists [],es. pose proof (head_consumed _ _ _ _ _ C eq_refl) as X. rewrite H in X. injection X as ->. auto.
Qed.
Record served_at name (t : trace3) c o id l h b i inst s : Prop := {
  sa_id : identifiers AtClient Bidi id;
  (** The request as it was read, and the octets it was read from. *)
  sa_stream : lane_of (m_lanes (c_in c)) id = Some l /\ exists z, heard (events3 t) id = l_seen l ++ z;
  sa_head : exists a y, l_events l = a ++ Headers h :: y /\ head_count a = 0;
  sa_instance : placed (m_log (c_in c)) id (heard (events3 t) id) 0 h inst s;
  (** The content of the whole request, which has come to its end; a
      CONNECT is refused on its head, before that. *)
  sa_content : RefH2App.is_connect h = true /\ b = [] \/
    RefH2App.is_connect h = false /\ whole l = true /\ request_ok (method3 h) (l_events l) = true /\ b = body_of (l_events l) /\
    exists t1 d t2, events3 t = t1 ++ H3Came d :: t2 /\ r3_sid d = id /\ r3_fin d = true /\ heard (t1 ++ [H3Came d]) id = l_seen l;
  (** The response to it is all that was written on the stream. *)
  sa_response : (i = [] \/ i = [RefH2App.go_ahead]) /\ shut (acts3 t) id = true /\
    let r := decide3 name h b in sent (acts3 t) id = put_notes i ++ put_message (RefH2App.section_of r) (rsp_body r);
  (** What it grants, it grants to a request for the origin [o]. *)
  sa_granted : RefEntries.granted (decide3 name h b) = true -> RefH2App.is_connect h = false /\
    exists u, HFTargetUri.target_of secured_in (as3 name h b) = Some u /\ HFOrigin.origin_of u = Some o }.
Definition serves_for c0 t c o := forall id, replied c id = true -> exists l h b i inst s, served_at (c_name c0) t c o id l h b i inst s.
Theorem served_origin c0 t c o : opened3 c0 -> runs3 c0 t c -> c_server c0 = true -> site https (c_name c0) = Some o -> serves_for c0 t c o.
Proof.
  intros Op R Sv St id Re. destruct (h3_state _ _ _ (http3_holds _ _ _ Op R)) as [[Q _]|(es & acts & c1 & K & F & _)].
  - exfalso. rewrite Q in Re. unfold replied in Re. change (c_out (with_life c0 (c_life c))) with (c_out c0) in Re.
    destruct Op as [(name & ->)|(name & jobs & E)]; [discriminate|]. unfold conn3_client in E. destruct (_ && _); [injection E as <-; discriminate Sv|discriminate].
  - pose proof (ke_state _ _ _ _ _ _ K) as Q. destruct (ke_forth _ _ _ _ _ _ K) as (F1 & F2 & _). destruct (ke_events _ _ _ _ _ _ K) as (x & Ex). destruct (ke_acts _ _ _ _ _ _ K) as (y & Ey & Qy).
    change (replied c id) with (replied c id) in Re. rewrite Q in Re. change (replied (with_life c1 (c_life c)) id) with (replied c1 id) in Re. assert (Sv1 : c_server c1 = true) by congruence.
    pose proof (so_core _ _ _ (ke_sound _ _ _ _ _ _ K)) as Co. pose proof Co as [Ba Si]. unfold side in Si. rewrite Sv1 in Si.
    destruct (proj1 (f3_server _ _ _ F Sv1) _ Re) as [Nu (i0 & b0 & A)]. cbv zeta in A.
    pose proof Re as R'. unfold replied in R'. destruct (lane_of (m_lanes (c_out c1)) id) as [ou|] eqn:O; [|discriminate].
    destruct (se_said _ Si _ _ O) as (l & h & L & H & An). destruct (answered_said _ _ _ _ An R') as (_ & b & _ & _ & _ & X).
    unfold head_at in A. rewrite L, H in A. destruct A as (I & M & Se & Sh & _ & _ & _ & Y).
    assert (Nm : ended3 c1 id -> RefH2App.is_connect h = false).
    { intros E3. unfold ended3 in E3. rewrite Sv1 in E3. destruct E3 as [_ E3]. rewrite (connect_is _ M). apply Bool.not_true_iff_false. intros C. apply E3. apply Bytes.bytes_eqb_eq in C. rewrite <- C.
      unfold method_at, responses. rewrite Sv1, O. destruct An as [(j & _ & An)]. unfold replied in Re. rewrite O in Re. rewrite Re in An. destruct An as (? & _ & _ & _ & D). now rewrite (cl_dir _ _ _ _ _ D). }
    assert (Eb : b0 = b).
    { destruct Y as [(C & -> & _)|(E3 & _ & Y & _)], X as [(C' & _ & ->)|(C' & _ & _ & _ & ->)]; auto; try congruence. rewrite (Nm E3) in C'. discriminate. }
    subst b0. destruct (co_heard _ _ _ Ba _ _ L) as (z & Z & _). destruct (in_lane _ _ _ _ _ Ba L) as (_ & Il & Lo).
    assert (Hh : heard (events3 t) id = l_seen l ++ z ++ heard x id) by (rewrite Ex, heard_app, Z; now rewrite <- app_assoc).
    pose proof (proj1 (se_lanes _ Si _ _ L)) as Di. pose proof (lo_scan _ _ _ Lo) as Sc. rewrite Di in Sc.
    destruct (first_head _ _ h Sc) as (a & e & Ea & Na); [unfold head_of in H; destruct (l_phase l); exact H|].
    destruct (lane_placed _ _ _ (z ++ heard x id) _ _ _ Lo Ea) as (inst & s & Pl). rewrite Il, <- Hh, Na in Pl. destruct (sent_still acts y id Qy) as [Sy1 Sy2].
    exists l,h,b,i0,inst,s. rewrite Q. constructor; change (c_in (with_life c1 (c_life c))) with (c_in c1).
    + exact Nu.
    + split; [exact L|]. eauto.
    + eauto.
    + exact Pl.
    + destruct X as [X|(X1 & X2 & X3 & _ & X4)]; [now left|right]. split; [exact X1|]. split; [exact X2|]. split; [exact X3|]. split.
      { rewrite X4. rewrite <- (body_scanned _ _ _ Sc). unfold content_of. now destruct (l_phase l). }
      assert (Fi : l_fin l = true) by (unfold whole in X2; destruct (l_fin l); [reflexivity|discriminate]).
      destruct (proj1 (ke_fins _ _ _ _ _ _ K) _ _ L Fi) as (t1 & d & t2 & E1 & E2 & E3 & E4). exists t1,d,(t2 ++ x). split; [rewrite Ex, E1; now rewrite <- app_assoc|auto].
    + rewrite Ey, Sy1, Sy2. rewrite <- F2. auto.
    + intros G. rewrite F2 in Y. destruct Y as [(C & _)|(E3 & _ & _ & V)].
      * exfalso. destruct (three_turns_down (c_name c0) _ b C) as (p & J & Y). unfold decide3 in G. rewrite Y in G. cbn [fst] in G. destruct J as [<-|[<-|[<-|[]]]]; discriminate.
      * split; [exact (Nm E3)|]. destruct (V G) as [_ (u & U & Ou)]. exists u. split; [exact U|congruence].
Qed.
