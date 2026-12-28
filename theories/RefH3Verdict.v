(** A run of an HTTP/3 program from the outside: how it was given up, whom
    its requests are for, and for whom its answers speak.

    [given_up] finds in the run of a connection that was given up the
    event at which that happened, with its ground in the terms of HF and
    on the octets up to there, and shows that afterwards nothing is done.
    [asked_origin] and [served_origin] are the two statements that tie a
    run to the origin the connection is about. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Grammar Spec Response HFH3ControlWire HFH3ControlSettings HFH3Fields HFH3Control HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH3 RefH3Message RefH3Door RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefAim.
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
    destruct e as [p|d|id code|id code| |]; cbn [ends3 fst with_life c_life] in F'; try (injection F' as <-); try discriminate; try congruence.
    + destruct (bytes_eqb p alpn_h3) eqn:P.
      * destruct (begin3 c) as [c' a|w1] eqn:B; [|rewrite C0 in B; destruct (begins_well _ _ Op _ B eq_refl)]. exfalso.
        rewrite C0 in B. destruct (begin_right (events3 []) c0 p Op (fun _ => eq_refl)) as (c2 & a2 & B2 & S & _). rewrite B2 in B. injection B as -> ->.
        pose proof (so_life _ _ _ S) as Lf. unfold lifeful in Lf. cbn [fst] in F'. destruct (c_server c'); [|destruct (all_got c')]; congruence.
      * cbn [ends3 fst with_life c_life] in F'. injection F' as <-. unfold conn3_did. rewrite L, P. apply N; [split; [reflexivity|]; split; [intros q [= <-]; exact P|split; discriminate]|reflexivity].
    + unfold conn3_did. rewrite L. apply N; [repeat split; discriminate|reflexivity].
    + unfold conn3_did. rewrite L. apply N; [repeat split; discriminate|reflexivity].
    + unfold conn3_did. rewrite L. apply N; [repeat split; discriminate|reflexivity].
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
(** Whatever the server has granted, it has granted for its own origin:
    the target of the request, read as RFC 9110 §7.1 says, is one there. *)
Definition serves_for c0 c o := forall id, replied c id = true -> exists h b, (forall l x, lane_of (m_lanes (c_in c)) id = Some l -> head_of l = Some x -> h = x) /\
  (RefEntries.granted (decide3 (c_name c0) h b) = true -> exists u, HFTargetUri.target_of secured_in (as3 (c_name c0) h b) = Some u /\ HFOrigin.origin_of u = Some o).
Theorem served_origin c0 t c o : opened3 c0 -> runs3 c0 t c -> c_server c0 = true -> site https (c_name c0) = Some o -> serves_for c0 c o.
Proof.
  intros Op R Sv St id Re. destruct (h3_state _ _ _ (http3_holds _ _ _ Op R)) as [[Q _]|(es & acts & c1 & K & F & _)].
  - exfalso. rewrite Q in Re. unfold replied in Re. change (c_out (with_life c0 (c_life c))) with (c_out c0) in Re.
    destruct Op as [(name & ->)|(name & jobs & E)]; [discriminate|]. unfold conn3_client in E. destruct (_ && _); [injection E as <-; discriminate Sv|discriminate].
  - pose proof (ke_state _ _ _ _ _ _ K) as Q. destruct (ke_forth _ _ _ _ _ _ K) as (F1 & F2 & _). rewrite Q in *.
    change (replied (with_life c1 (c_life c)) id) with (replied c1 id) in Re. change (c_in (with_life c1 (c_life c))) with (c_in c1).
    destruct (proj1 (f3_server _ _ _ F ltac:(congruence)) _ Re) as [_ (i & b & A)]. cbv zeta in A. exists (head_at c1 id),b. split; [intros l x L H; unfold head_at; now rewrite L, H|].
    intros G. rewrite F2 in A. destruct A as (_ & _ & _ & _ & _ & _ & _ & [(X & _)|(_ & _ & _ & X)]).
    + exfalso. destruct (three_turns_down (c_name c0) _ b X) as (p & I & Y). unfold decide3 in G. rewrite Y in G. cbn [fst] in G. destruct I as [<-|[<-|[<-|[]]]]; discriminate.
    + destruct (X G) as [_ (u & U & O)]. exists u. split; [exact U|congruence].
Qed.
