(** Why an HTTP/3 connection is given up, and when it is not.

    [ground] says for each reason what the peer, the transport or the user
    did, in HF's words and on the octets that came. [stops_grounded]: the
    controller never gives up without it. [refused_grounded]: the same for
    a single request that gets no answer. [SupportedInput] is a condition
    on the events alone, without the controller; under it the connection
    of a server lives, and every request it is meant to serve is answered. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require HFH3SignalPolicy HFH3Shutdown HFH3CancelWire.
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

(** ** Requests without an answer *)
(** What this server is for: requests to its own https authority, GET, or
    POST with a content of less than 2^14 octets. *)
Definition served name (q : list event) :=
  addressed name q && request_ok (method3 q) q && (bytes_eqb (method3 q) (ref3_method false) || (bytes_eqb (method3 q) (ref3_method true) && vi_ok (length (contents q)))).
Lemma take_vi n r : vi_ok n = true -> take_integer (vi n ++ r) = Some (n,r).
Proof.
  unfold vi_ok. rewrite Nat.ltb_lt. intros L. unfold vi. destruct (Nat.ltb_spec n 64) as [S|S].
  - cbn [app]. unfold take_integer, width. rewrite H2Enc.blen_nat by lia. rewrite (proj2 (Nat.ltb_lt _ _) S). cbn [Nat.sub Nat.leb firstn skipn fold_left].
    now rewrite Nat.mod_small.
  - assert (D : n / 256 < 64) by (apply Nat.Div0.div_lt_upper_bound; lia). assert (M : n mod 256 < 256) by (apply Nat.mod_upper_bound; lia).
    cbn [app]. unfold take_integer, width. rewrite H2Enc.blen_nat by lia.
    rewrite (proj2 (Nat.ltb_ge _ _)) by lia. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. cbn [Nat.sub Nat.leb length firstn skipn fold_left].
    unfold accumulate. rewrite H2Enc.blen_nat by exact M. f_equal. f_equal.
    replace ((64 + n / 256) mod 64) with (n / 256); [rewrite (Nat.div_mod_eq n 256) at 3; lia|].
    replace (64 + n / 256) with (n / 256 + 1 * 64) by lia. rewrite Nat.Div0.mod_add. symmetry. now apply Nat.mod_small.
Qed.
Lemma read_frame e t pl r f : vi_ok t = true -> vi_ok (length pl) = true -> decode (Raw t pl) = Some f -> read_one e (vi t ++ vi (length pl) ++ pl ++ r) = Next f r.
Proof.
  intros T L D. unfold read_one, envelope. rewrite (take_vi _ _ T), (take_vi _ _ L), length_app, (proj2 (Nat.leb_le _ _)) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r, D, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
Definition ok_block : bytes := match ref3_block [(H2Resp.status_name,H2Resp.n200)] with Some b => b | None => [] end.
Lemma ok_section id : exists s, section_of id ok_block = Some (s,[(status_name,H2Resp.n200)]).
Proof.
  unfold section_of.
  match goal with |- context [HFQpackWire.parse_section ?a ?b ?c ?d] => let r := eval vm_compute in (HFQpackWire.parse_section a b c d) in
    replace (HFQpackWire.parse_section a b c d) with r by (vm_compute; reflexivity) end.
  match goal with |- context [HFQpackSection.decode_section ?a ?b ?c] => let r := eval vm_compute in (HFQpackSection.decode_section a b c) in
    replace (HFQpackSection.decode_section a b c) with r by (vm_compute; reflexivity) end.
  cbn. rewrite Nat.eqb_refl. eexists. reflexivity.
Qed.
Lemma answer_heard id b w : ref3_response b = Some w -> exists fs ps, heard id w = Some (fs,[Headers [(status_name,H2Resp.n200)]; Data b],ps).
Proof.
  unfold ref3_response, ref3_emit. destruct (ref3_block _) as [h|] eqn:B; [|discriminate]. assert (h = ok_block) as -> by (unfold ok_block; now rewrite B). cbv zeta.
  destruct (forallb _ _) eqn:F; [|discriminate]. intros W. unfold ref3_frames in *. cbn [forallb] in F. rewrite !andb_true_iff in F. destruct F as (F1 & F2 & _).
  unfold frame_small in F1, F2. cbn [H3Wire.h3_type H3Wire.h3_payload] in F1, F2. apply andb_true_iff in F1 as [_ F1]. apply andb_true_iff in F2 as [_ F2].
  assert (E : w = vi 1 ++ vi (length ok_block) ++ ok_block ++ (vi 0 ++ vi (length b) ++ b ++ [])).
  { apply (f_equal (fun o => match o with Some x => x | None => w end)) in W. cbv beta iota in W. rewrite <- W. cbn [emit_frames]. unfold emit_frame. cbn [H3Wire.h3_type H3Wire.h3_payload].
    rewrite <- !app_assoc, !app_nil_r. reflexivity. }
  rewrite E. unfold heard. set (n := length (vi 1 ++ _)). assert (N : exists m, n = Datatypes.S (Datatypes.S m)).
  { unfold n. rewrite !length_app. change (length (vi 1)) with 1. change (length (vi 0)) with 1. exists (length (vi (length ok_block)) + (length ok_block + (length (vi (length b)) + (length b + 0)))). cbn [length]. lia. }
  destruct N as [m ->]. destruct (ok_section id) as [s S].
  change (read_stream (Datatypes.S (Datatypes.S (Datatypes.S m))) id ?x) with (read_stream (Datatypes.S (Datatypes.S (Datatypes.S m))) id x).
  remember (Datatypes.S m) as k eqn:K. cbn [read_stream]. rewrite (read_frame Fin 1 ok_block _ (FHeaders ok_block)) by (reflexivity || exact F1).
  subst k. remember m as j. cbn [read_stream]. rewrite (read_frame Fin 0 b [] (FData b)) by (reflexivity || exact F2). cbn [read_one envelope take_integer]. rewrite S. eauto.
Qed.
Lemma answer_good m b : m <> s_CONNECT -> bytes_eqb m Response.s_HEAD = false -> reply_ok m [Headers [(status_name,H2Resp.n200)]; Data b] = true.
Proof.
  intros C H. unfold reply_ok. cbn [scan consume step next_is_interim]. change (informational [(status_name,H2Resp.n200)]) with false. cbn [consume step RefH3Message.settled app].
  assert (Sw : bytes_eqb m s_CONNECT = false) by (destruct (bytes_eqb m s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]). rewrite Sw.
  change (layout_ok ResponseHead [(status_name,H2Resp.n200)]) with true. change (replies [(status_name,H2Resp.n200)]) with (Some 200). cbn [negb andb tail_ok]. rewrite H. reflexivity.
Qed.
Lemma serves c id fs q ps x : request_stream id = true -> heard id x = Some (fs,q,ps) -> served (c_name c) q = true -> exists c' w, serve_step c id x = Goes c' [H3Send id w true] /\ In id (ids c').
Proof.
  intros I H V. unfold served in V. rewrite !andb_true_iff in V. destruct V as [[A R] M]. unfold serve_step. rewrite H.
  assert (P : part3 Request q = Some true).
  { unfold request_ok in R. unfold part3. destruct (scan Request q) as [[]|]; try discriminate; reflexivity. }
  rewrite P. cbv zeta. rewrite A, R. cbn [andb].
  assert (X : exists b w, answer3 (method3 q) (contents q) = Some w /\ ref3_response b = Some w /\ serve3 true (method3 q) (contents q) b = true /\ method3 q <> s_CONNECT /\ bytes_eqb (method3 q) Response.s_HEAD = false).
  { unfold answer3, serve3. cbn [negb orb]. apply orb_true_iff in M as [M|M].
    - apply bytes_eqb_eq in M. rewrite M. destruct (ref3_response_total (HFUri.B "REF") eq_refl) as [w W]. exists (HFUri.B "REF"), w. rewrite W. repeat split; discriminate.
    - apply andb_true_iff in M as [M L]. apply bytes_eqb_eq in M. rewrite M. destruct (ref3_response_total _ L) as [w W]. exists (contents q), w.
      change (bytes_eqb (ref3_method true) (ref3_method true)) with true. cbv iota. rewrite W, (proj2 (bytes_eqb_eq _ _) eq_refl). repeat split; discriminate. }
  destruct X as (b & w & X1 & X2 & X3 & X4 & X5). rewrite X1. destruct (answer_heard id _ _ X2) as (fs' & ps' & Hw).
  assert (K : contents [Headers [(status_name,H2Resp.n200)]; Data b] = b) by (cbn; apply app_nil_r).
  assert (Ro : row_ok (serve3 true) (Row id (method3 q) x w match heard id w with Some (_,a,_) => contents a | None => [] end) = true).
  { unfold row_ok. cbn [r_id r_method r_asked r_answered r_content]. rewrite H, Hw, K, I, R, (answer_good _ b X4 X5), X3, (proj2 (bytes_eqb_eq _ _) eq_refl).
    destruct (bytes_eqb (method3 q) s_CONNECT) eqn:E; [apply bytes_eqb_eq in E; contradiction|reflexivity]. }
  rewrite Ro. eexists _, w. split; [reflexivity|]. unfold ids. cbn [with_row c_rows]. rewrite map_app. apply in_or_app. right. now left.
Qed.

(** What the server says when it does not answer: the peer took the
    request back; or, on the whole stream, it has no HEADERS (269); or it
    is malformed for HF, whatever the schemes that are not http and https
    may mean (270); or it is in order but not one of [served] (267). *)
Definition refusal_ground name (x : bytes) id e k :=
  (k = rejected_code /\ exists code, e = H3Reset id code) \/
  finishes id e /\ exists fs q ps, heard id x = Some (fs,q,ps) /\ (served name q = true -> ~ identifiers AtClient Bidi id) /\
    ((k = incomplete_code /\ exists i, scan Request q = Some (Await i)) \/
     (k = malformed_code /\ forall other, malformed unextended nohop other Request q) \/
     (k = rejected_code /\ complete_shape Request q)).
Lemma malformed_request q : complete_shape Request q -> refusal q = malformed_code -> forall other, malformed unextended nohop other Request q.
Proof.
  intros C E other. split; [exact C|]. intros A. unfold refusal in E. destruct (_ || _) eqn:Z; [discriminate|]. rewrite !orb_false_iff in Z. destruct Z as [[Z1 Z2] Z3].
  assert (N : method3 q <> s_CONNECT) by (intros X; now rewrite (proj2 (bytes_eqb_eq _ _) X) in Z1). rewrite (request_full other (method3 q) q A N) in Z2; [discriminate|].
  intros h bs S.
  assert (S' : exists tr, RefH3Message.settled (scan Request q) = Some ([],h,bs,tr)) by (destruct S as [S|[t S]]; eauto). destruct S' as [tr S'].
  assert (O : head3 q = h) by exact (opening_ok _ _ _ _ _ _ S' eq_refl). rewrite O in Z3. split; [|exact Z3].
  unfold method3. rewrite O. destruct A as (i & h' & bs' & D).
  assert (M : exists m, field_values method_name h = [m]).
  { destruct D as [[D W]|(t & D & W)]; rewrite D in S'; injection S' as -> -> -> _; destruct W as (_ & m & [_ [W _]] & _); eauto. }
  destruct M as [m M]. now rewrite M.
Qed.
Theorem refused_grounded name jobs t c e c' a id k : runs3 (conn3_open true name jobs) t c -> c_dead c = false -> conn3_step c e = Goes c' a -> In (H3Drop id k) a ->
  refusal_ground name (arrived id t ++ came_in id e) id e k.
Proof.
  intros R D E I. destruct (run3_state _ _ _ _ _ R) as (_ & V & N & _ & L). specialize (L D). unfold conn3_step in E. cbv zeta in E.
  destruct (c_started c) eqn:S; cbn [negb] in E.
  2: { destruct e as [p|d|j k'|j k'|]; try discriminate. destruct (bytes_eqb _ _); [|discriminate]. unfold begin3 in E. rewrite V in E. injection E as <- <-. destruct I as [I|[]]; discriminate. }
  destruct e as [p|d|j k'|j k'|]; try discriminate.
  - destruct (peer_uni _ _); [destruct (uni_step _ _ _ _ _); [|discriminate]; destruct (disowns _); [discriminate|]; injection E as <- <-; destruct I|].
    destruct (client_bidi _) eqn:CB; [|destruct (_ && _); discriminate]. unfold request_step in E. cbv zeta in E. destruct (over3 _ _) eqn:O; [injection E as <- <-; destruct I|].
    rewrite V in E. destruct (r3_fin d) eqn:F; [|injection E as <- <-; destruct I].
    assert (Ar : arrived (r3_sid d) t ++ came_in (r3_sid d) (H3Came d) = part_of (c_in c) (r3_sid d) ++ r3_data d).
    { cbn [came_in]. rewrite Nat.eqb_refl. f_equal. exact (g_buffer _ _ _ L _ CB O). }
    set (x := part_of (c_in c) (r3_sid d) ++ r3_data d) in *. pose proof (serves c (r3_sid d)) as Sv. unfold serve_step in E, Sv. rewrite N in E, Sv.
    destruct (heard _ x) as [[[fs q] ps]|] eqn:H; [|discriminate].
    pose proof (fun Q X => Sv fs q ps x Q H X) as Sv'. rewrite H in Sv'. clear Sv. rename Sv' into Sv.
    assert (Nd : served name q = true -> ~ identifiers AtClient Bidi (r3_sid d)).
    { intros X [Q1 Q2]. assert (Q : request_stream (r3_sid d) = true) by (unfold request_stream; rewrite Q2, andb_true_r; now apply Z.ltb_lt).
      destruct (Sv Q X) as (c1 & w & Y & _). rewrite Y in E. injection E as _ <-. destruct I as [I|[]]; discriminate. }
    destruct (part3 Request q) as [[|]|] eqn:P; [| |discriminate].
    + assert (Dr : forall k', Goes (with_gone c (r3_sid d)) [H3Drop (r3_sid d) k'] = Goes c' a -> id = r3_sid d /\ k = k').
      { intros k' [= <- <-]. destruct I as [[= <- <-]|[]]. auto. }
      assert (W : id = r3_sid d /\ k = refusal q).
      { destruct (_ && _); [|exact (Dr _ E)]. destruct (answer3 _ _); [|exact (Dr _ E)]. destruct (row_ok _ _); [|exact (Dr _ E)]. injection E as <- <-. destruct I as [I|[]]; discriminate. }
      destruct W as [-> ->]. right. split; [exists d; auto|]. rewrite Ar. exists fs,q,ps. split; [exact H|]. split; [exact Nd|].
      pose proof (part3_some _ _ P) as Sh. right. destruct (Nat.eq_dec (refusal q) malformed_code) as [M|M].
      * left. split; [exact M|]. exact (malformed_request _ Sh M).
      * right. split; [|exact Sh]. unfold refusal in *. now destruct (_ || _).
    + injection E as <- <-. destruct I as [[= <- <-]|[]]. right. split; [exists d; auto|]. rewrite Ar. exists fs,q,ps. split; [exact H|]. split; [exact Nd|].
      left. split; [reflexivity|]. unfold part3 in P. destruct (scan Request q) as [[i| |]|]; try discriminate. eauto.
  - destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|]; injection E as <- <-; destruct I|].
    destruct (client_bidi _); [|destruct (_ && _); discriminate]. destruct (over3 _ _); [injection E as <- <-; destruct I|]. rewrite V in E. injection E as <- <-.
    destruct I as [[= <- <-]|[]]. left. eauto.
  - destruct (_ =? _); [discriminate|]. destruct (_ && _); injection E as <- <-; destruct I.
Qed.

(** ** Supported input *)
(** The octets that the events of [es] bring on stream [id]. *)
Definition brought id (es : list event3) := flat_map (came_in id) es.
Definition critical_fine (x : bytes) k rest :=
  match k with
  | Control => (forall ps z, read_one Open rest = Next (FSettings ps) z -> NoDup (map fst ps)) /\ exists st y p, drunk AtServer NeedSettings rest st y /\ read_one Open y = More p
  | Encoder => rest = []
  | Decoder => cancels false rest <> None
  | Pushed => False
  | _ => True end.
(** A condition on what the transport brings, and on nothing else: ALPN
    selects HTTP/3; streams have the numbers QUIC gives them and nothing
    follows a FIN; there is one control stream at most, its frames are
    accepted by HF and its SETTINGS repeats no identifier (HF lets a
    receiver choose there, RFC 9114 §7.2.4), and so for the two QPACK streams, on which a peer that
    was given no dynamic table has almost nothing to say; these three are
    not ended, nor ours refused; streams of other types bring anything;
    and a request stream that ends has frames in order and sections that
    decode. What the requests say is left open. *)
Record SupportedInput (es : list event3) : Prop := {
  si_first : exists l, es = H3Begin alpn_h3 :: l /\ Forall (fun e => match e with
    | H3Begin _ | H3Ends => False
    | H3Came {| r3_sid := id |} | H3Reset id _ => identifiers AtClient Uni id \/ client_bidi id = true
    | H3Stopped id _ => id <> my_control true end) l;
  si_last : forall l d m, es = l ++ H3Came d :: m -> r3_fin d = true -> brought (r3_sid d) m = [];
  si_uni : forall id k rest, identifiers AtClient Uni id -> typed (brought id es) k rest -> critical_fine (brought id es) k rest /\
    (critical k = true -> (forall e, In e es -> ~ cut_off id e) /\ forall id' rest', identifiers AtClient Uni id' -> typed (brought id' es) k rest' -> id' = id);
  si_request : forall id e, client_bidi id = true -> In e es -> finishes id e -> exists fs q ps, heard id (brought id es) = Some (fs,q,ps) /\ scan Request q <> None }.
(** Requests that are answered: in full, [served], and not taken back. *)
Definition to_answer name (es : list event3) id :=
  identifiers AtClient Bidi id /\ (exists e, In e es /\ finishes id e) /\ (forall e, In e es -> concerns id e -> exists d, e = H3Came d) /\
  exists fs q ps, heard id (brought id es) = Some (fs,q,ps) /\ served name q = true.

(** *** What HF accepts it does not refuse *)
Definition alike a b := match a,b with NeedSettings,NeedSettings => True | Active _ g m, Active _ g' m' => g = g' /\ m = m' | _,_ => False end.
Lemma plain_enters who fs p : NoDup (map fst fs) -> process_settings (fun _ => False) default_value fs (Applied p) -> ~ first_bad (plain who) fs.
Proof.
  intros Nd A B. assert (F : ~ process_settings (fun _ => False) default_value fs SettingsError).
  { intros X. inversion A as [| |v N I]; subst. inversion X as [i v' J P|D|]; subst; [exact (N _ _ J P)|exact (D Nd)]. }
  destruct B as [B|(q & _ & C)]; [exact (F B)|]. apply C. exact I.
Qed.
Definition no_repeat st f := st = NeedSettings -> forall ps, f = FSettings ps -> NoDup (map fst ps).
Lemma one_way who a b f s r : no_repeat a f -> alike a b -> transition (plain who) a f (Live s) -> transition (plain who) b f (Fatal r) -> False.
Proof.
  intros Nr. unfold transition. destruct a as [|p g m], b as [|p' g' m']; cbn [alike]; try contradiction.
  - intros _. destruct f; try discriminate. intros [(p & [A _] & _)|[_ X]]; [|discriminate]. intros [(q & _ & X)|[B _]]; [discriminate|]. exact (plain_enters _ _ _ (Nr eq_refl _ eq_refl) A B).
  - intros [-> ->]. destruct (placement _ _ f); [|discriminate]. destruct f; try congruence.
    + intros [[A _]|[_ X]]; [|discriminate]. intros [[_ X]|[B _]]; [discriminate|exact (B A)].
    + intros A B. unfold goaway_update in *. destruct (HFGoaway.receive _ _ _ _); congruence.
    + intros A B. unfold increase in *. destruct (max_update _ _); congruence.
Qed.
Lemma same_way who a b f s s' : alike a b -> transition (plain who) a f (Live s) -> transition (plain who) b f (Live s') -> alike s s'.
Proof.
  unfold transition. destruct a as [|p g m], b as [|p' g' m']; cbn [alike]; try contradiction.
  - intros _. destruct f; try discriminate. intros [(p & _ & A)|[_ X]]; [|discriminate]. intros [(q & _ & B)|[_ X]]; [|discriminate]. injection A as ->. injection B as ->. cbn. auto.
  - intros [-> ->]. destruct (placement _ _ f); [|discriminate]. destruct f; try congruence.
    + intros [[_ A]|[_ X]]; [|discriminate]. intros [[_ B]|[_ X]]; [|discriminate]. injection A as ->. injection B as ->. cbn. auto.
    + unfold goaway_update. destruct (HFGoaway.receive _ _ _ _); try discriminate. intros [= ->] [= ->]. cbn. auto.
    + unfold increase. destruct (max_update _ _); try discriminate. intros [= ->] [= ->]. cbn. auto.
    + intros [= ->] [= ->]. cbn. auto.
Qed.
Lemma drunk_front who st x st' y : drunk who st x st' y -> (st' = st /\ y = x) \/ exists f z st1, read_one Open x = Next f z /\ transition (plain who) st f (Live st1) /\ drunk who st1 z st' y.
Proof.
  induction 1 as [|st1 y f z st2 D IH R T]; [now left|]. right. destruct IH as [[-> ->]|(f0 & z0 & s0 & A & B & C)].
  - exists f,z,st2. split; [exact R|]. split; [exact T|constructor].
  - exists f0,z0,s0. split; [exact A|]. split; [exact B|]. eapply DR_next; eauto.
Qed.
Lemma drunk_shorter who st x st' y : drunk who st x st' y -> length y <= length x.
Proof. induction 1 as [|st1 y f z st2 D IH R T]; [lia|]. destruct (exact_next _ _ _ _ R) as (_ & _ & _ & L). lia. Qed.
Lemma never_refused who n : forall a b x s y r s' y' p, length x < n -> (forall f z, read_one Open x = Next f z -> no_repeat a f) -> alike a b -> drunk who a x s y -> refused_frame who s y r -> drunk who b x s' y' -> read_one Open y' = More p -> False.
Proof.
  induction n as [|n IH]; intros a b x s y r s' y' p L Nr A D R D' M; [lia|].
  destruct (drunk_front _ _ _ _ _ D) as [[-> ->]|(f & z & s1 & E1 & T1 & D1)], (drunk_front _ _ _ _ _ D') as [[-> ->]|(f' & z' & s1' & E2 & T2 & D2)].
  - destruct R as [[R _]|(f & z & R & _)]; congruence.
  - destruct R as [[R _]|(f & z & R & T)]; [congruence|]. rewrite R in E2. injection E2 as <- <-. refine (one_way _ b a _ _ _ _ _ T2 T); [|destruct a, b; cbn in *; intuition]. intros Z. apply (Nr _ _ R). destruct a, b; cbn in A; tauto || discriminate.
  - congruence.
  - rewrite E1 in E2. injection E2 as <- <-. destruct (exact_next _ _ _ _ E1) as (_ & _ & _ & Lz). eapply (IH s1 s1' z); eauto; [lia| |eapply same_way; eauto].
    intros f0 z0 _ Z. subst s1. exfalso. revert T1. clear. unfold transition. destruct a as [|p g m].
    + destruct f; try discriminate. intros [(p & _ & X)|[_ X]]; discriminate.
    + destruct (placement _ _ f); [|discriminate]. destruct f; try discriminate; try (intros [[_ X]|[_ X]]; discriminate).
      * unfold goaway_update. destruct (HFGoaway.receive _ _ _ _); discriminate.
      * unfold increase. destruct (max_update _ _); discriminate.
Qed.
Lemma refused_more who st y r w : refused_frame who st y r -> refused_frame who st (y ++ w) r.
Proof.
  intros [[R E]|(f & z & R & T)]; [left; split; [|exact E]|right; exists f,(z ++ w); split; [now apply read_more|exact T]].
  unfold read_one in *. destruct (envelope y) as [[q z]|] eqn:V; [|discriminate]. rewrite (HFInterimSeries.suffix3 _ _ _ w V). destruct (decode q); [discriminate|reflexivity].
Qed.
Lemma control_kept x w rest st y r rest' : typed x Control rest -> drunk AtServer NeedSettings rest st y -> refused_frame AtServer st y r ->
  typed (x ++ w) Control rest' -> critical_fine (x ++ w) Control rest' -> False.
Proof.
  intros T D R T' (Nd & s & z & p & D' & M). destruct (typed_same _ _ _ _ _ (typed_more _ _ _ w T) T') as [_ <-].
  eapply (never_refused AtServer _ NeedSettings NeedSettings); [apply Nat.lt_succ_diag_r|intros f0 z0 E0 _ ps ->; exact (Nd _ _ E0)|exact I|apply drunk_more; exact D|apply refused_more; exact R|exact D'|exact M].
Qed.

(** *** A supported connection lives *)
Lemma brought_arrived id t : brought id (map fst t) = arrived id t.
Proof. unfold brought, arrived. induction t as [|p t IH]; [reflexivity|]. cbn [map flat_map]. now rewrite IH. Qed.
Lemma brought_app id a b : brought id (a ++ b) = brought id a ++ brought id b. Proof. apply flat_map_app. Qed.
Lemma peer_only es l e m : SupportedInput es -> es = l ++ e :: m -> l <> [] -> match e with
    | H3Begin _ | H3Ends => False
    | H3Came {| r3_sid := id |} | H3Reset id _ => identifiers AtClient Uni id \/ client_bidi id = true
    | H3Stopped id _ => id <> my_control true end.
Proof.
  intros S E N. destruct (si_first _ S) as (l' & E' & F). destruct l as [|x l]; [now destruct N|]. rewrite E in E'. injection E' as _ <-.
  rewrite Forall_forall in F. apply (F e). apply in_or_app. right. now left.
Qed.
Section Lives.
Variables (name : bytes) (jobs : list job3) (t : trace3) (c : conn3) (e : event3) (es2 : list event3).
Hypothesis R : runs3 (conn3_open true name jobs) t c.
Hypothesis D : c_dead c = false.
Let es := map fst t ++ e :: es2.
Hypothesis S : SupportedInput es.
Let x id := arrived id t ++ came_in id e.
Lemma whole_of id : brought id es = x id ++ brought id es2.
Proof. unfold es, x. rewrite brought_app, brought_arrived. cbn [brought flat_map]. now rewrite app_assoc. Qed.
Lemma whole_done id : finishes id e -> brought id es = x id.
Proof. intros (d & E & <- & F). rewrite whole_of, (si_last _ S (map fst t) d es2); [apply app_nil_r| |exact F]. unfold es. now rewrite E. Qed.
Lemma event_in : In e es. Proof. apply in_or_app. right. now left. Qed.
Lemma calm_event : c_started c = true -> match e with
    | H3Begin _ | H3Ends => False
    | H3Came {| r3_sid := id |} | H3Reset id _ => identifiers AtClient Uni id \/ client_bidi id = true
    | H3Stopped id _ => id <> my_control true end.
Proof.
  intros St. apply (peer_only es (map fst t) e es2 S eq_refl). intros Z. destruct t as [|p t']; [|discriminate].
  destruct (run3_state _ _ _ _ _ R) as ([_ _ _ _ _ M _ _ _] & _). specialize (M St). discriminate.
Qed.
Lemma first_event : c_started c = false -> e = H3Begin alpn_h3.
Proof.
  intros St. destruct (run_first _ _ _ _ _ R) as (_ & B & _). destruct (si_first _ S) as (l & E & _). unfold es in E. rewrite (B D St) in E. cbn [map app] in E. now injection E as -> _.
Qed.
Lemma never_stops w : conn3_step c e <> Stops w.
Proof.
  intros E. pose proof calm_event as Ca. pose proof first_event as Fe. pose proof (stops_grounded _ _ _ _ _ _ _ R D E) as G. destruct (run3_state _ _ _ _ _ R) as (_ & V & _ & _ & L). specialize (L D). pose proof (g_door _ _ _ L) as Dr. rewrite V in Dr.
  destruct w; cbn [ground] in G; rewrite ?V in G; try (destruct G; discriminate).
  - destruct G as [I G]. cbn [side3 opposite] in *. fold (x id) in G.
    assert (K : forall k rest, typed (x id) k rest -> critical_fine (brought id es) k (rest ++ brought id es2) /\ (critical k = true -> (forall e, In e es -> ~ cut_off id e) /\
      forall id' rest', identifiers AtClient Uni id' -> typed (brought id' es) k rest' -> id' = id)).
    { intros k rest T. apply (si_uni _ S id); [exact I|]. rewrite whole_of. now apply typed_more. }
    assert (Co : forall rest st y r, typed (x id) Control rest -> drunk AtServer NeedSettings rest st y -> refused_frame AtServer st y r -> False).
    { intros rest st y r T A B. destruct (K _ _ T) as [F _]. rewrite whole_of in F. eapply control_kept; [exact T|exact A|exact B|apply typed_more; exact T|exact F]. }
    assert (Old : forall i k, In (i,k) (d_kinds (c_door c)) -> identifiers AtClient Uni i /\ exists rest, typed (brought i es) k rest).
    { intros i k J. split; [exact (dr_numbers _ _ _ Dr _ _ J)|]. destruct (dr_typed _ _ _ Dr _ _ J) as (rest & T & _). eexists. rewrite whole_of. unfold x. rewrite <- app_assoc. apply typed_more. exact T. }
    destruct b as [r| |].
    + assert (G' : (exists rest st y, typed (x id) Control rest /\ drunk AtServer NeedSettings rest st y /\ refused_frame AtServer st y r) \/ r = ClosedCritical \/ r = StreamCreation \/ (r = BadID /\ exists rest, typed (x id) Pushed rest))
        by (destruct r; try (left; exact G); [right; right; now left|right; now left|destruct G as [G|G]; [right; right; right; auto|left; exact G]]).
      destruct G' as [(rest & st & y & T & A & B)|[->|[->|[-> (rest & T)]]]]; [eapply Co; eauto| | |destruct (K _ _ T) as [[] _]].
      * destruct G as (C & k & Ck & [J|(rest & T)]).
        -- destruct (Old _ _ J) as [_ (rest & T)]. exact (proj1 (proj2 (si_uni _ S _ _ _ I T) Ck) _ event_in C).
        -- exact (proj1 (proj2 (K _ _ T) Ck) _ event_in C).
      * destruct G as (k & rest & T & Nw & Rg). inversion Rg as [|N]; subst. destruct (K _ _ T) as [F U].
        destruct (critical k) eqn:Ck; [|destruct k; try discriminate; try (destruct F; fail); destruct N; (exact Logic.I || (intros X; discriminate X))].
        assert (J : occupied k (d_kinds (c_door c))).
        { destruct (in_dec incoming_dec k (map snd (d_kinds (c_door c)))) as [J|J]; [exact J|]. exfalso. apply N. destruct k; try discriminate; intros _; exact J. }
        apply in_map_iff in J as ((i & k') & Z & J). cbn in Z. subst k'. destruct (Old _ _ J) as [Ii (rest' & T')]. pose proof (proj2 (U eq_refl) _ _ Ii T') as ->.
        exact (Nw (in_map fst _ _ J)).
    + destruct G as (o & rest & T). destruct (K _ _ T) as [F _]. discriminate.
    + destruct G as (rest & T & Z). destruct (K _ _ T) as [F _]. cbn [critical_fine] in F. rewrite cancels_app, Z in F. now apply F.
  - destruct G as [k ->]. destruct (c_started c) eqn:St; [exact (Ca eq_refl eq_refl)|discriminate (Fe eq_refl)].
  - destruct G as (Fi & H & _). fold (x id) in H. rewrite <- (whole_done _ Fi) in H. destruct (client_bidi id) eqn:CB.
    + destruct (si_request _ S id e CB event_in Fi) as (fs & q & ps & Y & _). congruence.
    + destruct Fi as (d & -> & Ei & Fi). unfold conn3_step in E. cbv zeta in E. destruct (c_started c) eqn:St; cbn [negb] in E; [|discriminate]. rewrite Ei, CB in E.
      destruct (peer_uni _ _); [destruct (uni_step _ _ _ _ _); [destruct (disowns _); discriminate|discriminate]|destruct (_ && _); discriminate].
  - destruct G as (Fi & dd & fs & q & ps & H & -> & Dt). fold (x id) in H. rewrite <- (whole_done _ Fi) in H. destruct (client_bidi id) eqn:CB.
    + destruct (si_request _ S id e CB event_in Fi) as (fs' & q' & ps' & Y & Sc). rewrite Y in H. injection H as -> -> ->. specialize (Dt any). now inversion Dt.
    + destruct Fi as (d & -> & Ei & Fi). unfold conn3_step in E. cbv zeta in E. destruct (c_started c) eqn:St; cbn [negb] in E; [|discriminate]. rewrite Ei, CB in E.
      destruct (peer_uni _ _); [destruct (uni_step _ _ _ _ _); [destruct (disowns _); discriminate|discriminate]|destruct (_ && _); discriminate].
  - rewrite G in *. destruct (c_started c) eqn:St; [exact (Ca eq_refl)|discriminate (Fe eq_refl)].
  - unfold misreported in G. destruct (c_started c) eqn:St.
    + pose proof (Ca eq_refl) as Ce. destruct e as [p|[id d f]|id k|id k|]; try contradiction; try discriminate; rewrite V in G; cbn [side3 opposite] in G;
        destruct G as [G|[G1 [G2|[G2 _]]]]; try discriminate; destruct Ce as [Ce|Ce]; congruence || contradiction.
    + rewrite (Fe eq_refl) in *. destruct G as [G|G]; [discriminate|now apply G].
Qed.
End Lives.

Lemma kept_dead c e c' a : moves c e c' a -> c_dead c' = c_dead c.
Proof. now destruct 1. Qed.
Theorem supported_lives name jobs t c : runs3 (conn3_open true name jobs) t c -> forall es2, SupportedInput (map fst t ++ es2) ->
  c_dead c = false /\ forall id, In id (c_gone c) -> (exists e, In e (map fst t) /\ concerns id e /\ forall d, e <> H3Came d) \/
    (exists e, In e (map fst t) /\ finishes id e) /\ exists fs q ps, heard id (brought id (map fst t ++ es2)) = Some (fs,q,ps) /\ (served name q = true -> ~ identifiers AtClient Bidi id).
Proof.
  revert t c. refine (runs3_ind' _ _ _ _); [intros es2 _; split; [reflexivity|intros id []]|]. intros t c e c' a R IH Di es2 S.
  assert (Eq : map fst (t ++ [(e,a)]) ++ es2 = map fst t ++ e :: es2) by (rewrite map_app, <- app_assoc; reflexivity). rewrite Eq in *. clear Eq.
  destruct (IH _ S) as [D G]. clear IH.
  assert (Inc : forall x, In x (map fst t) -> In x (map fst (t ++ [(e,a)]))) by (intros x I; rewrite map_app; apply in_or_app; now left).
  assert (Mine : In e (map fst (t ++ [(e,a)]))) by (rewrite map_app; apply in_or_app; right; now left).
  assert (Old : forall id, In id (c_gone c) -> (exists x, In x (map fst (t ++ [(e,a)])) /\ concerns id x /\ forall d, x <> H3Came d) \/
    (exists x, In x (map fst (t ++ [(e,a)])) /\ finishes id x) /\ exists fs q ps, heard id (brought id (map fst t ++ e :: es2)) = Some (fs,q,ps) /\ (served name q = true -> ~ identifiers AtClient Bidi id)).
  { intros id I. destruct (G _ I) as [(x & X & Y)|((x & X & Y) & Z)]; [left; exists x; auto|right; split; [exists x; auto|exact Z]]. }
  destruct Di as [D'|c' a D' H St|w D' E]; [congruence| |destruct (never_stops name jobs t c e es2 R D S w E)].
  split; [rewrite (kept_dead _ _ _ _ H); exact D|].
  pose proof (fun id k => refused_grounded name jobs t c e c' a id k R D St) as Rf.
  destruct H as [| | | |id a S' V CB O Co [[-> [k Ek]]|[k ->]]|]; try exact Old.
  - intros j [<-|J]; [|exact (Old _ J)]. left. exists e. split; [exact Mine|]. split; [exact Co|]. intros d. congruence.
  - intros j [<-|J]; [|exact (Old _ J)]. destruct (Rf id k (or_introl eq_refl)) as [(_ & code & Er)|(Fi & fs & q & ps & Hh & Hs & _)].
    + left. exists e. split; [exact Mine|]. split; [exact Co|]. intros d. congruence.
    + right. split; [eauto|]. exists fs,q,ps. split; [|exact Hs]. rewrite (whole_done t e es2 S id Fi). exact Hh.
Qed.
(** On supported input the connection is never given up, and every request
    that is to be answered has been answered: by a response with status
    200, in full, on the stream it came on, with the content that the
    service gives ([H3Conforms], [h3_wire]). *)
Theorem supported_served name jobs t c : runs3 (conn3_open true name jobs) t c -> SupportedInput (map fst t) ->
  c_dead c = false /\ forall id, to_answer name (map fst t) id -> exists r, In r (c_rows c) /\ r_id r = id.
Proof.
  intros R S. assert (S' : SupportedInput (map fst t ++ [])) by now rewrite app_nil_r. destruct (supported_lives _ _ _ _ R _ S') as [D G]. rewrite app_nil_r in G. split; [exact D|].
  intros id (I & (e & J & F) & N & fs & q & ps & H & V). destruct F as (d & -> & <- & F). apply in_map_iff in J as ((e & a) & E & J). cbn in E. subst e.
  assert (CB : client_bidi (r3_sid d) = true) by (destruct I as [_ I]; unfold client_bidi; now apply Nat.eqb_eq).
  destruct (h3_prompt _ _ _ _ _ R D _ _ J CB F) as [K|K]; [apply in_map_iff in K as (r & K1 & K2); eauto|]. exfalso.
  destruct (G _ K) as [(e & X & Y & Z)|(_ & fs' & q' & ps' & H' & V')].
  - destruct (N _ X Y) as [d' ->]. now apply (Z d').
  - rewrite H in H'. injection H' as <- <- <-. exact (V' V I).
Qed.

(** An instance: a control stream and one GET. *)
Definition get_a : bytes := match ref3_request false (HFUri.B "a") [] with Some w => w | None => [] end.
Definition one_get := [H3Begin alpn_h3; H3Came (mkDelivery 2 ref3_control false); H3Came (mkDelivery 0 get_a true)].
Lemma one_get_brought id : brought id one_get = if id =? 2 then ref3_control else if id =? 0 then get_a else [].
Proof. unfold brought, one_get. cbn [flat_map came_in r3_sid r3_data app]. rewrite app_nil_r. destruct id as [|[|[|id]]]; try reflexivity; apply app_nil_r. Qed.
Lemma get_a_heard : exists fs q ps, heard 0 get_a = Some (fs,q,ps) /\ scan Request q <> None /\ served (HFUri.B "a") q = true.
Proof. destruct (heard 0 get_a) as [[[fs q] ps]|] eqn:E; vm_compute in E; [|discriminate]. exists fs,q,ps. injection E as <- <- <-. split; [reflexivity|]. split; [vm_compute; discriminate|vm_compute; reflexivity]. Qed.
Example one_get_supported : SupportedInput one_get /\ to_answer (HFUri.B "a") one_get 0.
Proof.
  destruct get_a_heard as (fs & q & ps & H & Sc & V).
  assert (Fi : forall id e, In e one_get -> finishes id e -> id = 0).
  { intros id e I (d & -> & <- & F). destruct I as [I|[I|[I|[]]]]; [discriminate|injection I as <-; discriminate|injection I as <-; reflexivity]. }
  split; [constructor|].
  - eexists. split; [reflexivity|]. constructor; [|constructor; [|constructor]]; cbn; [left; split; [vm_compute; reflexivity|reflexivity]|right; reflexivity].
  - intros l d m E F. destruct l as [|? [|? [|? [|]]]]; try discriminate E; injection E; intros; subst; try discriminate; reflexivity.
  - intros id k rest Iu T. rewrite one_get_brought in *. destruct (Nat.eqb_spec id 2) as [->|N].
    + assert (T' : typed ref3_control Control [x04;x00]) by (vm_compute; reflexivity). destruct (typed_same _ _ _ _ _ T T') as [-> ->]. split.
      * split; [intros ps0 z R; assert (Z : ps0 = []) by (vm_compute in R; congruence); subst; constructor|].
        pose proof (drink_right 2 AtServer NeedSettings [x04;x00]) as D. change (drink 2 AtServer NeedSettings [x04;x00]) with (@inl (control_state * bytes) failure (Active (view_of []) None None,[])) in D.
        eexists _,_,_. split; [exact D|reflexivity].
      * intros _. split; [intros e I [C|[k C]]; [discriminate (Fi _ _ I C)|subst e; destruct I as [I|[I|[I|[]]]]; discriminate]|].
        intros id' rest' [_ I2] T2. rewrite one_get_brought in T2. destruct (Nat.eqb_spec id' 2); [assumption|]. destruct (Nat.eqb_spec id' 0) as [->|]; [discriminate I2|discriminate T2].
    + destruct Iu as [_ Iu]. destruct (Nat.eqb_spec id 0) as [->|]; [discriminate Iu|discriminate T].
  - intros id e _ I F. rewrite (Fi _ _ I F). exists fs,q,ps. split; [exact H|exact Sc].
  - split; [split; [vm_compute; reflexivity|reflexivity]|]. split; [eexists; split; [right; right; left; reflexivity|eexists; repeat split]|]. split.
    + intros e [<-|[<-|[<-|[]]]] C; [destruct C|eauto|eauto].
    + exists fs,q,ps. split; [exact H|exact V].
Qed.

(** The reset and the stop that carry a drop, for a request that was only
    read and never worked on. A code other than H3_REQUEST_REJECTED has
    its reason in [refusal_ground]. *)
Theorem drop_signals name jobs t c e c' a id k : runs3 (conn3_open true name jobs) t c -> c_dead c = false -> conn3_step c e = Goes c' a -> In (H3Drop id k) a ->
  HFH3SignalPolicy.origin_action [HFH3Shutdown.Buffered] False (HFH3Shutdown.ResetSending k) (k <> rejected_code) False /\
  HFH3SignalPolicy.origin_action [HFH3Shutdown.Buffered] False (HFH3Shutdown.StopReading k) (k <> rejected_code) False.
Proof.
  intros R D E I. pose proof (refused_grounded _ _ _ _ _ _ _ _ _ R D E I) as G.
  assert (N : ~ HFH3Shutdown.processed [HFH3Shutdown.Buffered]) by (intros [[X|[]]|[X|[]]]; discriminate).
  assert (K : k = 267 \/ k = 269 \/ k = 270) by (destruct G as [[-> _]|(_ & fs & q & ps & _ & _ & [[-> _]|[[-> _]|[-> _]]])]; auto).
  split; [|split; [intros []|intros X; contradiction]].
  destruct K as [->|[->| ->]]; unfold HFH3SignalPolicy.origin_action, HFH3CancelWire.server_signal, server_code, advised, rejected_code; cbn; intuition (discriminate || contradiction).
Qed.
