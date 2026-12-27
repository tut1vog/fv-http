(** Why an HTTP/3 connection is given up, and when it is not.

    [ground] says for each reason what the peer, the transport or the user
    did, in HF's words and on the octets that came. [stops_grounded]: the
    controller never gives up without it. [refused_grounded]: the same for
    a single request that gets no answer. [SupportedInput] is a condition
    on the events alone, without the controller; under it the connection
    of a server lives, and every request it is meant to serve is answered. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec HFUri H3Stream2 H3Send HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Fields HFH3Frames HFH3Lifecycle
  HFH3Transport HFH3Audit HFH3Session HFH3SessionPolicy RefH2 RefH3 RefH3Message RefH3Audit RefAim RefH3Door RefH3Run RefH3Conform.
Import ListNotations String.StringSyntax.

(** ** Frames of a request stream *)
(** [flawed who id x r]: past some frames of [x] that are in order there
    is one that is not; [None]: a field section that does not decode with
    the dynamic table that was announced, which has no room. *)
Inductive flawed who id : bytes -> option failure -> Prop :=
| FL_cut x : read_one Fin x = FrameError -> flawed who id x (Some BadFrame)
| FL_place x f y : read_one Fin x = Next f y -> placement who Requested f = false -> flawed who id x (Some Unexpected)
| FL_push x i b y : read_one Fin x = Next (FPromise i b) y -> flawed who id x (Some BadID)
| FL_section x b y : read_one Fin x = Next (FHeaders b) y -> section_of id b = None -> flawed who id x None
| FL_next x f y r : read_one Fin x = Next f y -> placement who Requested f = true -> flawed who id y r -> flawed who id x r.
Lemma flaw_right who id n : forall x r, flaw n who id x = Some r -> flawed who id x r.
Proof.
  induction n as [|n IH]; intros x r; cbn [flaw]; [discriminate|]. destruct (read_one Fin x) as [p| | | |f y] eqn:R; try discriminate.
  - intros [= <-]. now constructor.
  - destruct (placement who Requested f) eqn:P; [|intros [= <-]; eapply FL_place; eauto].
    assert (K : flaw n who id y = Some r -> flawed who id x r) by (intros H; eapply FL_next; eauto).
    destruct f; try exact K; [|intros [= <-]; eapply FL_push; eauto]. destruct (section_of id block) eqn:S; [exact K|]. intros [= <-]. eapply FL_section; eauto.
Qed.
Lemma flaw_found who id n : forall x, length x < n -> read_stream n id x = None -> flaw n who id x <> None.
Proof.
  induction n as [|n IH]; intros x L; [lia|]. cbn [read_stream flaw]. destruct (read_one Fin x) as [p| | | |f y] eqn:R; try discriminate.
  - unfold read_one in R. destruct (envelope x) as [[r y]|]; [destruct (decode r); discriminate|]. destruct x; discriminate.
  - unfold read_one in R. destruct (envelope x) as [[r y]|]; [destruct (decode r); discriminate|]. destruct x; discriminate.
  - destruct (exact_next _ _ _ _ R) as (_ & _ & _ & Ly). specialize (IH y ltac:(lia)).
    destruct (placement who Requested f) eqn:P; [|discriminate]. destruct (read_stream n id y) as [[[fs es] ps]|].
    + destruct f; try discriminate; try (destruct who; discriminate). destruct (section_of id block) as [[s h]|]; discriminate.
    + intros _. destruct f; try exact (IH eq_refl); try discriminate; try (destruct who; discriminate). destruct (section_of id block) as [[s h]|]; [exact (IH eq_refl)|discriminate].
Qed.
Lemma garbled_right who id x : heard id x = None -> exists r, garbled who id x = Garbled id r /\ flawed who id x r.
Proof.
  intros H. pose proof (flaw_found who id _ x (Nat.lt_succ_diag_r _) H) as F. unfold garbled. destruct (flaw _ _ _ _) as [r|] eqn:E; [|now destruct F].
  exists r. split; [reflexivity|]. eapply flaw_right; eauto.
Qed.

(** ** Grounds *)
Definition finishes id e := exists d, e = H3Came d /\ r3_sid d = id /\ r3_fin d = true.
Definition cut_off id e := finishes id e \/ exists k, e = H3Reset id k.
(** What the transport does not report about a connection of ours: ALPN
    comes first, once, and selects HTTP/3; streams have the numbers QUIC
    gives them (RFC 9000 §2.1). *)
Definition misreported c e :=
  match e with
  | H3Begin p => c_started c = true \/ p <> alpn_h3
  | H3Came {| r3_sid := id |} | H3Reset id _ => c_started c = false \/
      (~ identifiers (opposite (side3 (c_server c))) Uni id /\ (client_bidi id = false \/ c_server c = false /\ ~ In id (map o_id (c_own c))))
  | H3Stopped _ _ => c_started c = false
  | H3Ends => False end.
Definition any : nonweb := fun _ _ _ _ _ => True.
Definition owns c id m := exists o, In o (c_own c) /\ o_id o = id /\ m = ref3_method (fst (o_job o)).
Definition ground c (arr : nat -> bytes) e w : Prop :=
  match w with
  | Breach id b => identifiers (opposite (side3 (c_server c))) Uni id /\ faulted (side3 (c_server c)) (d_kinds (c_door c)) id (arr id) (cut_off id e) b
  | Choked => exists k, e = H3Stopped (my_control (c_server c)) k
  | Theirs id => c_server c = false /\ server_bidi id = true /\ concerns id e
  | Garbled id r => finishes id e /\ heard id (arr id) = None /\ flawed (side3 (c_server c)) id (arr id) r
  | Disordered id => finishes id e /\ exists d fs es ps, heard id (arr id) = Some (fs,es,ps) /\ (if c_server c then d = Request else exists m, d = Reply m /\ owns c id m) /\
      forall other, detected unextended nohop other d es (ConnectionError FrameUnexpected)
  | Malformed3 id => c_server c = false /\ finishes id e /\ exists m fs es ps, heard id (arr id) = Some (fs,es,ps) /\ owns c id m /\
      forall other, detected unextended nohop other (Reply m) es (StreamError MessageError)
  | Unwelcome id => c_server c = false /\ finishes id e /\ exists m fs es ps, heard id (arr id) = Some (fs,es,ps) /\ owns c id m /\
      forall h bs tr, RefH3Message.settled (scan (Reply m) es) = Some ([],h,bs,tr) -> field_values status_name h <> [H2Resp.n200]
  | Dropped id => c_server c = false /\ In id (map o_id (c_own c)) /\ ~ In id (ids c) /\ exists k, e = H3Reset id k
  | Disowned => c_server c = false /\ exists dr p n m o, doored (side3 (c_server c)) arr dr /\ d_st dr = Active p (Some n) m /\ In o (c_own c) /\ n <= o_id o /\ ~ In (o_id o) (ids c)
  | Unasked => c_server c = false /\ (prepare (c_name c) 0 (c_jobs c) = None \/ c_jobs c = [])
  | Left3 => e = H3Ends
  | Misused => misreported c e end.
(** Only these are said to be the peer's fault. *)
Definition accused w := match w with Breach _ _ | Choked | Theirs _ | Garbled _ _ | Disordered _ | Malformed3 _ => true | _ => false end.
Lemma code_blames w : accused w = false -> code3 w = 256 \/ code3 w = 258.
Proof. destruct w; try discriminate; intros _; [left|left|left|left|left|right]; reflexivity. Qed.

Lemma part3_none d es : part3 d es = None -> scan d es = None.
Proof. unfold part3. destruct (scan d es) as [[]|]; now intros. Qed.
Lemma part3_some d es : part3 d es = Some true -> complete_shape d es.
Proof. unfold part3, complete_shape. destruct (scan d es) as [s|]; [|discriminate]. exists s. split; [reflexivity|]. now destruct s. Qed.
Lemma not_connect p : ref3_method p <> s_CONNECT. Proof. destruct p; discriminate. Qed.
Lemma single_shape m a : single3 m a = true -> exists h bs tr, RefH3Message.settled (scan (Reply m) a) = Some ([],h,bs,tr).
Proof. unfold single3. destruct (RefH3Message.settled _) as [[[[[|] h] bs] tr]|]; try discriminate. eauto. Qed.
Lemma settled_shape d a x : RefH3Message.settled (scan d a) = Some x -> complete_shape d a.
Proof. unfold complete_shape. destruct (scan d a) as [[]|]; try discriminate; intros _; eexists; split; try reflexivity; exact I. Qed.
(** A response that the client takes for malformed is so for HF. *)
Lemma malformed_reply m a : m <> s_CONNECT -> single3 m a = true -> reply_ok m a = false -> forall other, malformed unextended nohop other (Reply m) a.
Proof.
  intros N S B other. destruct (single_shape _ _ S) as (h & bs & tr & E). split; [exact (settled_shape _ _ _ E)|]. intros A.
  rewrite (reply_full _ _ _ _ _ _ A N E) in B. discriminate.
Qed.
Lemma reply_single m a : reply_ok m a = true -> single3 m a = true.
Proof. unfold reply_ok, single3. destruct (RefH3Message.settled _) as [[[[[|] h] bs] tr]|]; now intros. Qed.
(** The one thing left to go wrong with a good response is its status. *)
Lemma own_row name jobs own o x fs a ps : prepare name 0 jobs = Some own -> In o own -> heard (o_id o) x = Some (fs,a,ps) -> reply_ok (ref3_method (fst (o_job o))) a = true ->
  row_ok (serve3 false) (Row (o_id o) (ref3_method (fst (o_job o))) (o_wire o) x (contents a)) = true.
Proof.
  intros P I H R. destruct (prepared _ _ _ _ P) as (F & _). clear P. revert I. induction F as [|j o' js own' (E & _ & Rs & fs' & q & ps' & H' & K & _) F IH]; [intros []|].
  intros [->|I]; [|exact (IH I)]. unfold row_ok. cbn [r_id r_method r_asked r_answered r_content]. rewrite Rs, H', H, R, E, K. unfold serve3. cbn [negb orb].
  rewrite (proj2 (bytes_eqb_eq _ _) eq_refl). destruct (bytes_eqb _ s_CONNECT) eqn:C; [apply bytes_eqb_eq in C; now destruct (not_connect _ C)|reflexivity].
Qed.

Theorem stops_grounded server name jobs t c e w : runs3 (conn3_open server name jobs) t c -> c_dead c = false -> conn3_step c e = Stops w ->
  ground c (fun id => arrived id t ++ came_in id e) e w.
Proof.
  intros R D E. destruct (run3_state _ _ _ _ _ R) as (_ & V & N & J & L). specialize (L D). unfold conn3_step in E. cbv zeta in E.
  destruct (c_started c) eqn:S; cbn [negb] in E.
  2: { destruct e as [p|[id x f]|id k|id k|]; try (injection E as <-; cbn; auto; fail).
       destruct (bytes_eqb p alpn_h3) eqn:P.
       - unfold begin3 in E. cbv zeta in E. destruct (c_server c) eqn:V'; [discriminate|]. destruct (prepare _ _ _) as [[|o l]|] eqn:Q; try discriminate; injection E as <-; cbn [ground]; auto.
         split; [exact V'|]. right. destruct (prepared _ _ _ _ Q) as (F & _). now inversion F.
       - injection E as <-. cbn. right. intros ->. now rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in P. }
  assert (Wh : forall id, peer_uni (c_server c) id = false -> ~ identifiers (opposite (side3 (c_server c))) Uni id) by (intros id U X; apply peer_uni_ok in X; congruence).
  assert (Far : forall id, peer_uni (c_server c) id = false -> client_bidi id = false -> (if negb (c_server c) && (id mod 4 =? 1) then Stops (Theirs id) else Stops Misused) = Stops w ->
    concerns id e -> (w = Misused -> misreported c e) -> ground c (fun id => arrived id t ++ came_in id e) e w).
  { intros id U B X Co M. destruct (_ && _) eqn:Y; injection X as <-; [|now apply M]. apply andb_true_iff in Y as [Y1 Y2]. apply negb_true_iff in Y1. cbn. auto. }
  destruct e as [p|d|id k|id k|]; [injection E as <-; cbn; now left| | | |injection E as <-; reflexivity].
  - destruct (peer_uni (c_server c) (r3_sid d)) eqn:U.
    + pose proof U as U'. apply peer_uni_ok in U'. pose proof (uni_right _ _ _ _ (r3_data d) (r3_fin d) (g_door _ _ _ L) U') as X. destruct (uni_step _ _ _ _ _) as [dr|b].
      * destruct (disowns _) eqn:Y; [|discriminate]. injection E as <-. unfold disowns in Y. cbn [with_door c_door c_server c_own c_rows] in Y.
        destruct (d_st dr) as [|p [n|] m] eqn:Z; try discriminate. apply andb_true_iff in Y as [Y1 Y2]. apply negb_true_iff in Y1. apply existsb_exists in Y2 as (o & Io & Y2).
        apply andb_true_iff in Y2 as [Y2 Y3]. apply Nat.leb_le in Y2. apply negb_true_iff in Y3. apply not_taken in Y3. split; [exact Y1|].
        exists dr,p,n,m,o. split; [exact (proj1 X)|auto].
      * injection E as <-. split; [exact U'|]. cbn beta in X. cbn [came_in]. rewrite Nat.eqb_refl.
        assert (Fc : r3_fin d = true -> cut_off (r3_sid d) (H3Came d)) by (intros F; left; exists d; auto).
        destruct b as [[]| |]; try exact X. destruct X as [X1 X2]. split; [exact (Fc X1)|exact X2].
    + destruct (client_bidi (r3_sid d)) eqn:CB; [|apply (Far _ U CB E); [reflexivity|intros _; destruct d; cbn; right; split; [exact (Wh _ U)|now left]]].
      unfold request_step in E. cbv zeta in E. destruct (over3 _ _) eqn:O; [discriminate|].
      assert (Ar : arrived (r3_sid d) t ++ came_in (r3_sid d) (H3Came d) = part_of (c_in c) (r3_sid d) ++ r3_data d).
      { cbn [came_in]. rewrite Nat.eqb_refl. f_equal. exact (g_buffer _ _ _ L _ CB O). }
      set (x := part_of (c_in c) (r3_sid d) ++ r3_data d) in *.
      destruct (c_server c) eqn:V'.
      * destruct (r3_fin d) eqn:F; [|discriminate]. assert (Fi : finishes (r3_sid d) (H3Came d)) by (exists d; auto). unfold serve_step in E. destruct (heard _ x) as [[[fs q] ps]|] eqn:H.
        -- destruct (part3 Request q) as [[|]|] eqn:P; [destruct (_ && _); [destruct (answer3 _ _); [destruct (row_ok _ _); discriminate|discriminate]|discriminate]|discriminate|].
           injection E as <-. split; [exact Fi|]. exists Request,fs,q,ps. rewrite Ar, V'. split; [exact H|]. split; [reflexivity|]. intros other. constructor. now apply part3_none.
        -- destruct (garbled_right AtServer _ _ H) as (r & G1 & G2). rewrite G1 in E. injection E as <-. cbn [ground]. rewrite Ar, V'. auto.
      * destruct (find _ _) as [o|] eqn:Q.
        2: { injection E as <-. destruct d as [id x0 f]. cbn [misreported ground r3_sid] in *. right. rewrite V'. split; [exact (Wh _ U)|]. right. split; [reflexivity|]. intros I.
             apply in_map_iff in I as (o & I1 & I2). pose proof (find_none _ _ Q _ I2) as Y. cbn beta in Y. now rewrite I1, Nat.eqb_refl in Y. }
        apply find_some in Q as [Io Q]. apply Nat.eqb_eq in Q. destruct (r3_fin d) eqn:F; [|discriminate]. assert (Fi : finishes (r3_sid d) (H3Came d)) by (exists d; auto).
        assert (Ow : owns c (r3_sid d) (ref3_method (fst (o_job o)))) by (exists o; auto).
        unfold take_step in E. cbv zeta in E. rewrite Q in E. destruct (heard _ x) as [[[fs a] ps]|] eqn:H.
        -- destruct (part3 _ a) as [bb|] eqn:P.
           2: { injection E as <-. split; [exact Fi|]. exists (Reply (ref3_method (fst (o_job o)))),fs,a,ps. rewrite Ar, V'. split; [exact H|]. split; [eauto|]. intros other. constructor. now apply part3_none. }
           destruct (reply_ok _ a) eqn:Rk.
           ++ destruct (is_200 a) eqn:Z.
              ** cbn [andb] in E. destruct (g_own _ _ _ L V' S) as [Pr _]. pose proof (own_row _ _ _ _ _ _ _ _ Pr Io (eq_trans (f_equal (fun i => heard i x) Q) H) Rk) as W. rewrite Q in W. rewrite W in E. discriminate.
              ** cbn [andb] in E. injection E as <-. split; [exact V'|]. split; [exact Fi|]. exists (ref3_method (fst (o_job o))),fs,a,ps. rewrite Ar. split; [exact H|]. split; [exact Ow|].
                 intros h bs tr T Y. unfold is_200, head3 in Z. rewrite (opening_ok _ _ _ _ _ _ T eq_refl), Y in Z. discriminate.
           ++ destruct (single3 _ a) eqn:Si; injection E as <-; (split; [exact V'|]); (split; [exact Fi|]); exists (ref3_method (fst (o_job o))),fs,a,ps; rewrite Ar; (split; [exact H|]); (split; [exact Ow|]).
              ** intros other. constructor. apply malformed_reply; auto. apply not_connect.
              ** intros h bs tr T. unfold single3 in Si. rewrite T in Si. discriminate.
        -- destruct (garbled_right AtClient _ _ H) as (r & G1 & G2). rewrite G1 in E. injection E as <-. cbn [ground]. rewrite Ar, V'. auto.
  - destruct (peer_uni (c_server c) id) eqn:U.
    + destruct (uni_reset _ _) as [b|] eqn:X; [|discriminate]. injection E as <-. split; [now apply peer_uni_ok|]. unfold uni_reset in X. destruct (kind_of _ id) as [q|] eqn:K; [|discriminate].
      cbn [ended_stream] in X. destruct (critical q) eqn:Cq; [|now destruct q]. assert (b = Broke ClosedCritical) as -> by (destruct q; try discriminate; now injection X as <-).
      split; [right; eauto|]. exists q. split; [exact Cq|]. left. now apply kind_in.
    + destruct (client_bidi id) eqn:CB; [|apply (Far _ U CB E); [reflexivity|intros _; cbn; right; split; [exact (Wh _ U)|now left]]].
      destruct (over3 c id) eqn:O; [discriminate|]. destruct (c_server c) eqn:V'; [discriminate|]. destruct (existsb _ _) eqn:X; injection E as <-.
      * split; [exact V'|]. apply existsb_exists in X as (o & Io & X). apply Nat.eqb_eq in X. split; [rewrite <- X; now apply in_map|]. split; [now apply not_over|eauto].
      * cbn. right. rewrite V'. split; [exact (Wh _ U)|]. right. split; [reflexivity|]. intros I. apply in_map_iff in I as (o & I1 & I2). apply (proj2 (not_true_iff_false _) X). apply existsb_exists. exists o. split; [exact I2|now apply Nat.eqb_eq].
  - destruct (_ =? _) eqn:X; [|destruct (_ && _); discriminate]. injection E as <-. apply Nat.eqb_eq in X. subst id. cbn. eauto.
Qed.
