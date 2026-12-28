(** What the HTTP/3 client and the origin server of this repository write
    to each other.

    Each side is looked at alone, with a peer of the family of
    [RefH3Support] whose messages are those of the other program
    ([ask_parts], [answer_parts]).  Then every octet that it writes is
    known beforehand ([speaks]): one message for each job and in one piece,
    SETTINGS, and the type of the decoder stream.  It inserts nothing, has
    nothing to acknowledge, breaks off no stream and refuses none.  So it
    is itself a peer of the family, and [RefH3Pair] puts the two together. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support.
From FvHttp Require RefH2App Server.
Import ListNotations String.StringSyntax.

(** ** The messages of the two programs *)
Definition ask_parts there (j : job3) := message_parts (ask3 there j) (job_body j).
Definition answer_to here there (j : job3) := decide3 here (ask3 there j) (job_body j).
Definition answer_parts here there j := message_parts (RefH2App.section_of (answer_to here there j)) (rsp_body (answer_to here there j)).
Lemma ask_method there j : field_values (HFUri.B ":method") (ask3 there j) = [job_method j] /\ method3 (ask3 there j) = job_method j.
Proof. destruct j as [[m p] b]. unfold ask3. destruct (_ || _); split; reflexivity. Qed.
Lemma ask_plain there j : job3_ok there j = true -> RefH2App.is_connect (ask3 there j) = false.
Proof.
  intros J. destruct (ask_method there j) as [M _]. unfold RefH2App.is_connect, RefH2App.the. rewrite M. cbn [hd]. apply Bool.not_true_iff_false. intros E. apply Bytes.bytes_eqb_eq in E.
  exact (proj1 (request_finished _ _ (proj1 (proj2 (job_sent _ _ J)))) E).
Qed.
Lemma ask_waits there j : Server.expects_continue (as3 [] (ask3 there j) []) = false.
Proof. destruct j as [[m p] b]. unfold ask3, as3. destruct (_ || _); destruct (RefH2App.is_connect _); reflexivity. Qed.
Lemma pieces_whole b : concat (pieces b) = b.
Proof. unfold pieces. apply chop_all. Qed.
Record asks_so there j : Prop := {
  sk_parts : forallb part_ok (ask_parts there j) = true;
  sk_written : written (ask_parts there j) = put_message (ask3 there j) (job_body j);
  sk_scan : scan Request (meant (ask_parts there j)) = Some (Content [] (ask3 there j) (pieces (job_body j)));
  sk_ok : request_ok (method3 (ask3 there j)) (meant (ask_parts there j)) = true;
  sk_willing : willing (ask3 there j) = true;
  sk_fine : ask_fine (ask_parts there j) = true }.
Lemma asked_so there j : job3_ok there j = true -> asks_so there j.
Proof.
  intros J. destruct (job_supported there j J) as [F W]. pose proof F as F'. unfold ask_fine in F'. rewrite !andb_true_iff in F'. destruct (message_written (ask3 there j) (job_body j)) as [_ M].
  unfold ask_parts. rewrite M in F'. change (opening (says (ask3 there j) (job_body j))) with (ask3 there j) in F'. destruct F' as [[F1 F2] F3]. constructor; auto; unfold ask_parts; rewrite M; [|exact F2].
  exact (says_scan Request [] (ask3 there j) (job_body j) eq_refl).
Qed.
Record answers_so here there j : Prop := {
  sn_parts : forallb part_ok (answer_parts here there j) = true;
  sn_written : written (answer_parts here there j) = put_message (RefH2App.section_of (answer_to here there j)) (rsp_body (answer_to here there j));
  sn_scan : scan (Reply (job_method j)) (meant (answer_parts here there j)) = Some (Content [] (RefH2App.section_of (answer_to here there j)) (pieces (rsp_body (answer_to here there j))));
  sn_ok : reply_ok (job_method j) (meant (answer_parts here there j)) = true;
  sn_fine : reply_fine (job_method j) (answer_parts here there j) = true }.
Lemma answered_so here there j : job3_ok there j = true -> answers_so here there j.
Proof.
  intros J. destruct (answer_supported here there j (job_body j) [] J (or_introl eq_refl)) as [F W]. cbv zeta in F, W. cbn [note_parts map app put_notes flat_map] in F, W.
  pose proof F as F'. unfold reply_fine in F'. apply andb_true_iff in F' as [F1 F2]. constructor; auto. destruct (message_written (RefH2App.section_of (answer_to here there j)) (rsp_body (answer_to here there j))) as [_ M]. unfold answer_parts. rewrite M.
  apply (says_scan (Reply (job_method j)) []). destruct (decided3 here (ask3 there j) (job_body j) _ (proj1 (ask_method there j))) as [B _]. exact (final_next _ _ _ (f3_status _ _ B)).
Qed.

(** ** What a peer of the family leaves unused *)
Lemma head_heard server msgs es acts c id l h : base es acts c -> supplied server msgs es -> (forall ps, In ps msgs -> forallb part_ok ps = true) -> lane_of (m_lanes (c_in c)) id = Some l -> head_of l = Some h ->
  exists ps, script msgs id = Some ps /\ forall s, scan (l_dir l) (meant ps) = Some s -> head_in s = Some h.
Proof.
  intros K S Ok L H. destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & Lo). destruct (co_heard _ _ _ K _ _ L) as (z & Z & _). pose proof (he_trace _ _ _ _ _ _ (co_in _ _ _ K)) as Tr.
  destruct (supplied_heard _ _ _ S id) as [E|[(ps & P & (w & W))|(y & G & _)]]; [| |destruct (uni_request _ _ (greeting_uni _ _ _ G) Nu)].
  - exfalso. rewrite E in Z. symmetry in Z. destruct (lane_meant _ _ _ _ _ _ [] z Lo Tr eq_refl Z) as (a & b & X & Ev). destruct a; [|discriminate]. pose proof (lo_scan _ _ _ Lo) as Sc. rewrite Ev in Sc. injection Sc as Sc.
    unfold head_of in H. rewrite <- Sc in H. discriminate.
  - exists ps. split; [exact P|]. intros s Sc. rewrite Z, <- app_assoc in W. symmetry in W. exact (early_head _ _ _ _ _ _ _ _ _ _ Lo Tr (Ok _ (nth_error_In _ _ (proj1 (proj2 (script_request _ _ _ P))))) W Sc H).
Qed.
Lemma whole_lane server msgs es acts c id l : sound es acts c -> supplied server msgs es -> tidy es c -> (forall ps, In ps msgs -> forallb part_ok ps = true) -> lane_of (m_lanes (c_in c)) id = Some l -> l_fin l = true -> l_quit l = false ->
  exists ps, script msgs id = Some ps /\ l_seen l = written ps /\ (forall s, scan (l_dir l) (meant ps) = Some s -> whole l = true /\ l_events l = meant ps /\ l_phase l = s).
Proof.
  intros So S [T _] Ok L F Q. destruct (T _ _ L F) as (es1 & d & es2 & Ev & E1 & F1 & Hd). rewrite Ev in S. change (H3Came d :: es2) with ([H3Came d] ++ es2) in S. rewrite app_assoc in S. apply supplied_front in S.
  pose proof (proj1 (in_lane _ _ _ _ _ (proj1 (so_core _ _ _ So)) L)) as Nu. destruct (supplied_ends _ _ _ S d (in_or_app _ _ _ (or_intror (in_eq _ _))) F1) as (ps & P & E); [now rewrite E1|]. rewrite E1 in *. rewrite Hd in E. exists ps. split; [exact P|]. split; [exact E|].
  intros s Sc. exact (read_whole _ _ _ _ _ _ _ _ (so_core _ _ _ So) (so_still _ _ _ So) L F Q E (Ok _ (nth_error_In _ _ (proj1 (proj2 (script_request _ _ _ P))))) Sc).
Qed.
(** Nothing is inserted into this side's table, nothing refers to it and
    no stream is given up: so there is nothing to tell the peer. *)
Lemma no_inserts server msgs es acts c : sound es acts c -> c_server c = server -> supplied server msgs es -> actual (m_dec (c_in c)) = 0.
Proof.
  intros So <- S. pose proof (co_door _ _ _ (proj1 (so_core _ _ _ So))) as D. unfold actual.
  assert (N : ~ occupied HFH3Control.Encoder (d_kinds (c_door c))).
  { intros O. apply in_map_iff in O as ((j & k) & E & I). cbn [snd] in E. subst k. destruct (dr_typed _ _ _ D _ _ I) as (r & T & _). destruct (supplied_heard _ _ _ S j) as [E|[(ps & P & _)|(y & G & Sy)]].
    - rewrite E in T. discriminate.
    - exact (uni_request _ _ (dr_numbers _ _ _ D _ _ I) (proj1 (script_request _ _ _ P))).
    - destruct (greeting_typed _ _ _ _ _ _ G Sy T) as [(X & _)|[(X & _)|(ty & X)]]; discriminate. }
  rewrite (proj1 (ch_none _ _ (so_channels _ _ _ So) N)). reflexivity.
Qed.
Lemma trace_table p who seen d0 xs d : trace p who seen d0 xs d -> actual d0 <= actual d /\ forall src n, In (src,Notify n) xs -> 0 < actual d.
Proof.
  induction 1 as [d|d src op next tail final [O _] _ _ [IH1 IH2]]; [split; [apply le_n|intros ? ? []]|].
  assert (M : actual d <= actual next /\ forall n, op = Notify n -> 0 < actual next).
  { unfold actual in *. inversion O as [s d' E|cmd t' E|s rest fs policy E1 E2|i f E|n E1 E2]; subst; cbn [resident_table]; (split; [|intros ? E0; try discriminate E0]); try apply le_n.
    - unfold enqueue in E. destruct (_ <=? _); [|discriminate]. injection E as <-. apply le_n.
    - exact (insertion_monotone _ _ _ E).
    - unfold actual in *; lia. }
  split; [lia|]. intros src0 n [E|I]; [injection E as _ E; specialize (proj2 M _ E); lia|exact (IH2 _ _ I)].
Qed.
Lemma tells_items id xs : forall fs es its, tells id xs fs es its -> forall x, In x its -> notice x = acknowledge (compressed x) /\ exists b, In (FHeaders b) fs /\ In (Block id None b,Begin (compressed x)) xs.
Proof.
  induction 1 as [|b fs es its T IH|ty pl fs es its T IH|b s h fs es its T IH I]; intros x X; [destruct X|..].
  1,2: destruct (IH _ X) as (A & w & B & C); split; [exact A|]; exists w; split; [apply in_or_app; now left|exact C].
  apply in_app_or in X as [X|[<-|[]]]; [destruct (IH _ X) as (A & w & B & C); split; [exact A|]; exists w; split; [apply in_or_app; now left|exact C]|].
  split; [reflexivity|]. exists b. split; [apply in_or_app; right; now left|exact I].
Qed.
Lemma no_reports xs : (forall x, In x xs -> report1 x = []) -> reports xs = [].
Proof. unfold reports. induction xs as [|x l IH]; intros X; [reflexivity|]. cbn [flat_map]. rewrite (X x (or_introl eq_refl)). apply IH. intros y Y. apply X. now right. Qed.
Theorem nothing_told server msgs es acts c : sound es acts c -> c_server c = server -> supplied server msgs es -> (forall ps, In ps msgs -> forallb part_ok ps = true) ->
  (forall id l, lane_of (m_lanes (c_in c)) id = Some l -> l_quit l = false) -> reports (m_log (c_in c)) = [].
Proof.
  intros So Sv S Ok Qu. pose proof (proj1 (so_core _ _ _ So)) as K. pose proof (co_in _ _ _ K) as H. pose proof (he_trace _ _ _ _ _ _ H) as Tr. pose proof (no_inserts _ _ _ _ _ So Sv S) as Z.
  apply no_reports.
  intros (src,op) I. unfold report1. cbn [snd]. destruct op as [s|cmd|s fs f|id f|n]; try reflexivity.
  - assert (G : In (s,fs,f) (deliveries (stream s) (m_log (c_in c)))) by (unfold deliveries; apply in_flat_map; exists (src,Deliver s fs f); split; [exact I|cbn [snd]; rewrite Nat.eqb_refl; now left]).
    destruct (lane_of (m_lanes (c_in c)) (stream s)) as [l|] eqn:L; [|apply lane_out in L; rewrite (proj1 (proj2 (he_only _ _ _ _ _ _ H _ L))) in G; destruct G].
    destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & Lo). pose proof Lo as [_ Fr (fs0 & Te & T) _ _ Gv _ _]. rewrite Il in Gv. rewrite Gv in G. apply in_map_iff in G as (x & G & X). injection G as G1 G2 G3. destruct (tells_items _ _ _ _ _ Te _ X) as (N & b & B1 & B2). rewrite <- G3, N, G1. rewrite G1 in B2.
    destruct (co_heard _ _ _ K _ _ L) as (z & Zh & _). assert (Fb : In (FHeaders b) (l_frames l)) by (destruct (l_halt l); [destruct T as (_ & b0 & -> & _); apply in_or_app; now left|now rewrite T]).
    destruct (traced_block _ _ _ _ _ Tr _ _ _ _ B2) as (t & P).
    assert (W : exists ps w, forallb part_ok ps = true /\ l_seen l ++ w = written ps).
    { destruct (supplied_heard _ _ _ S (stream s)) as [E|[(ps & P' & (w & W))|(y & Gr & _)]]; [exists [],z; now rewrite <- Zh, E| |destruct (uni_request _ _ (greeting_uni _ _ _ Gr) Nu)].
      exists ps,(z ++ w). split; [exact (Ok _ (nth_error_In _ _ (proj1 (proj2 (script_request _ _ _ P')))))|]. now rewrite W, Zh, app_assoc. }
    destruct W as (ps & w & O & W). destruct (framed_parts _ _ _ Fr _ _ O W) as (p1 & p2 & -> & F1 & _). rewrite F1 in Fb. apply in_map_iff in Fb as (p & Ep & Ip). destruct p as [h| |]; try discriminate. injection Ep as <-.
    rewrite forallb_app in O. apply andb_true_iff in O as [O _]. rewrite forallb_forall in O. specialize (O _ Ip). cbn [part_ok] in O. rewrite (section_back _ _ _ O) in P. injection P as <-. reflexivity.
  - exfalso. assert (Ls : src = Local).
    { clear -Tr I. induction Tr as [|? ? ? ? ? ? O _ T IH]; [destruct I|]. destruct I as [E|I]; [|auto]. injection E as -> ->. destruct O as [_ O]. destruct src; auto; contradiction. }
    subst src. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [|apply lane_out in L; exact (proj2 (proj2 (he_only _ _ _ _ _ _ H _ L)) _ I)].
    destruct (in_lane _ _ _ _ _ K L) as (_ & Il & Lo). rewrite <- Il in I. exact (lo_quit _ _ _ Lo (Qu _ _ L) _ I).
  - exfalso. destruct (trace_table _ _ _ _ _ _ Tr) as [_ X]. specialize (X _ _ I). lia.
Qed.

(** ** What one side writes *)
(** On each stream nothing yet, or its message, or SETTINGS, or the type
    of the decoder stream.  Only messages are ended, and no stream is
    broken off or refused.  [out] has the messages by request stream. *)
Record speaks server (out : list (list part)) (acts : list action3) : Prop := {
  sp_streams : forall id, sent acts id = [] \/ (exists ps, script out id = Some ps /\ sent acts id = written ps) \/
    (id = my_control server /\ sent acts id = my_hello) \/ (id = my_decoder server /\ sent acts id = vint 3);
  sp_ends : forall id x, In (H3Send id x true) acts -> exists ps, script out id = Some ps /\ sent acts id = written ps;
  sp_never : forall id code, ~ In (H3Drop id code) acts /\ ~ In (H3Quit id code) acts }.
Definition ended_by (acts : list action3) id := exists x, In (H3Send id x true) acts.
Lemma script_map {A} (f : A -> list part) l id ps : script (map f l) id = Some ps <-> exists k x, id = stream_of k /\ identifiers AtClient Bidi id /\ nth_error l k = Some x /\ ps = f x.
Proof.
  split.
  - intros P. destruct (script_request _ _ _ P) as (Nu & N & E). rewrite nth_error_map in N. destruct (nth_error l (id / 4)) as [x|] eqn:X; [|discriminate]. injection N as <-. exists (id / 4),x. auto.
  - intros (k & x & -> & Nu & N & ->). unfold script. rewrite (proj2 (request_right _) Nu), stream_div, nth_error_map, N. reflexivity.
Qed.
Lemma ended_shut acts id x : In (H3Send id x true) acts -> shut acts id = true.
Proof. intros I. unfold shut. apply existsb_exists. exists (H3Send id x true). split; [exact I|]. cbn. apply Nat.eqb_refl. Qed.
Section Programs.
Variables (here there : bytes) (jobs : list job3).
Hypothesis J : forallb (job3_ok there) jobs = true.
Definition up := map (ask_parts there) jobs.
Definition down := map (answer_parts here there) jobs.
Lemma job_fine k j : nth_error jobs k = Some j -> job3_ok there j = true.
Proof. intros N. rewrite forallb_forall in J. exact (J _ (nth_error_In _ _ N)). Qed.
Lemma up_parts ps : In ps up -> forallb part_ok ps = true.
Proof. intros I. apply in_map_iff in I as (j & <- & I). rewrite forallb_forall in J. exact (sk_parts _ _ (asked_so _ _ (J _ I))). Qed.
Lemma down_parts ps : In ps down -> forallb part_ok ps = true.
Proof. intros I. apply in_map_iff in I as (j & <- & I). rewrite forallb_forall in J. exact (sn_parts _ _ _ (answered_so here _ _ (J _ I))). Qed.

(** *** The server *)
Section Answering.
Variables (es : list event3) (acts : list action3) (c : conn3).
Hypothesis So : sound es acts c.
Hypothesis Sv : c_server c = true.
Hypothesis Nm : c_name c = here.
Hypothesis S : supplied true up es.
Hypothesis T : tidy es c.
Hypothesis Ct : c_cut c = None.
Let K : base es acts c := proj1 (so_core _ _ _ So).
Lemma s_serving : serving c.
Proof. pose proof (proj2 (so_core _ _ _ So)) as X. unfold side in X. now rewrite Sv in X. Qed.
Lemma s_head id l h : lane_of (m_lanes (c_in c)) id = Some l -> head_of l = Some h -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\ h = ask3 there j.
Proof.
  intros L H. destruct (head_heard _ _ _ _ _ _ _ _ K S up_parts L H) as (ps & P & X). apply script_map in P as (k & j & E & Nu & N & ->). exists k,j. split; [exact E|]. split; [exact N|].
  pose proof (X _ ltac:(rewrite (proj1 (se_lanes _ s_serving _ _ L)); exact (sk_scan _ _ (asked_so _ _ (job_fine _ _ N))))) as Y. now injection Y.
Qed.
Lemma s_whole id l : lane_of (m_lanes (c_in c)) id = Some l -> l_fin l = true -> l_quit l = false -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\ whole l = true /\
  l_events l = meant (ask_parts there j) /\ head_of l = Some (ask3 there j) /\ content_of l = job_body j /\ l_seen l = written (ask_parts there j).
Proof.
  intros L F Q. destruct (whole_lane _ _ _ _ _ _ _ So S T up_parts L F Q) as (ps & P & E & X). apply script_map in P as (k & j & Ei & Nu & N & ->).
  destruct (X _ ltac:(rewrite (proj1 (se_lanes _ s_serving _ _ L)); exact (sk_scan _ _ (asked_so _ _ (job_fine _ _ N))))) as (A & B & C). exists k,j. unfold head_of, content_of. rewrite C, pieces_whole. auto 9.
Qed.
Lemma s_gone : c_gone c = [].
Proof.
  destruct (c_gone c) as [|id g] eqn:G; [reflexivity|exfalso]. destruct (proj2 T id ltac:(rewrite G; now left)) as [(code & [X|[X|X]])|[(m & X & _)|(l & L & W & U)]].
  - destruct (supplied_events _ _ _ S _ X) as [Y|(q & Y)]; discriminate.
  - destruct (supplied_events _ _ _ S _ X) as [Y|(q & Y)]; discriminate.
  - destruct (supplied_events _ _ _ S _ X) as [Y|(q & Y)]; discriminate.
  - congruence.
  - destruct (whole_flat _ W) as (_ & _ & Q & F). destruct (s_whole _ _ L F Q) as (k & j & _ & N & _ & Ev & H & _). rewrite H, Ev in U. pose proof (asked_so _ _ (job_fine _ _ N)) as A. rewrite (sk_ok _ _ A), (sk_willing _ _ A) in U. discriminate.
Qed.
(** An answer stands for the whole request on its stream. *)
Lemma s_out id o : lane_of (m_lanes (c_out c)) id = Some o -> exists k j l, id = stream_of k /\ nth_error jobs k = Some j /\ lane_of (m_lanes (c_in c)) id = Some l /\ whole l = true /\
  l_events l = meant (ask_parts there j) /\ l_seen l = written (ask_parts there j) /\ l_fin o = true /\ l_dir o = Reply (job_method j) /\ l_events o = meant (answer_parts here there j) /\ l_seen o = written (answer_parts here there j).
Proof.
  intros O. destruct (se_said _ s_serving _ _ O) as (l & h & L & H & [(i & I & A)]). destruct (s_head _ _ _ L H) as (k & j & -> & N & ->).
  assert (i = []) as -> by (destruct I as [I|(_ & _ & I)]; [exact I|rewrite ask_waits in I; discriminate]). destruct (l_fin o) eqn:F; [|destruct A as [A _]; now destruct A].
  destruct A as (b & _ & _ & X & C). pose proof (job_fine _ _ N) as Jj. rewrite (ask_plain _ _ Jj) in X. destruct X as [[X _]|(_ & W & _ & _ & ->)]; [discriminate|]. destruct (whole_flat _ W) as (_ & _ & Q & Fl).
  destruct (s_whole _ _ L Fl Q) as (k' & j' & Ek & N' & _ & Ev & _ & Co & Sn). assert (k' = k) as -> by (rewrite <- (stream_div k), Ek; symmetry; apply stream_div). assert (j' = j) as -> by congruence.
  rewrite Co, Nm, (proj2 (ask_method there j)) in C. fold (answer_to here there j) in C. destruct (message_written (RefH2App.section_of (answer_to here there j)) (rsp_body (answer_to here there j))) as [M1 M2].
  exists k,j,l. repeat (split; [first [reflexivity|assumption]|]). split; [exact (cl_dir _ _ _ _ _ C)|]. unfold answer_parts. rewrite M1, M2. split; [exact (cl_events _ _ _ _ _ C)|exact (cl_seen _ _ _ _ _ C)].
Qed.
Lemma s_quit id l : lane_of (m_lanes (c_in c)) id = Some l -> l_quit l = false.
Proof.
  intros L. destruct (l_quit l) eqn:Q; [|reflexivity]. pose proof (proj2 (se_lanes _ s_serving _ _ L) Q) as O. apply over_in in O as [O|O]; [rewrite s_gone in O; destruct O|]. unfold replied in O.
  destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:X; [|discriminate]. destruct (s_out _ _ X) as (k & j & l' & _ & _ & L' & W & _). assert (l' = l) as -> by congruence. destruct (whole_flat _ W) as (_ & _ & Y & _). congruence.
Qed.
Lemma s_said id o : lane_of (m_lanes (c_out c)) id = Some o -> exists ps, script down id = Some ps /\ sent acts id = written ps.
Proof.
  intros O. destruct (out_lane _ _ _ _ _ K O) as (Nu & _ & _). destruct (control_apart true _ Nu) as [N1 N2]. destruct (s_out _ _ O) as (k & j & l & E & N & _ & _ & _ & _ & _ & _ & _ & Sn). exists (answer_parts here there j).
  split; [apply script_map; exists k,j; auto|]. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). now rewrite O.
Qed.
Lemma s_streams : (forall id, sent acts id = [] \/ (exists ps, script down id = Some ps /\ sent acts id = written ps) \/
    (id = my_control true /\ sent acts id = my_hello) \/ (id = my_decoder true /\ sent acts id = vint 3)) /\
  forall id x, In (H3Send id x true) acts -> exists ps, script down id = Some ps /\ sent acts id = written ps.
Proof.
  split.
  - intros id. destruct (Nat.eq_dec id (my_control true)) as [->|N1]; [right; right; left; split; [reflexivity|]; pose proof (co_control _ _ _ K) as X; rewrite Sv, Ct, app_nil_r in X; exact X|].
    destruct (Nat.eq_dec id (my_decoder true)) as [->|N2]; [right; right; right; split; [reflexivity|]; pose proof (so_told _ _ _ So) as X; rewrite Sv, (nothing_told _ _ _ _ _ So Sv S up_parts s_quit) in X; exact X|].
    destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [right; left; exact (s_said _ _ O)|]. left. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). now rewrite O.
  - intros id x I. apply ended_shut in I. rewrite (co_shut _ _ _ K) in I. apply over_in in I as [I|I]; [rewrite s_gone in I; destruct I|]. unfold replied in I. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [exact (s_said _ _ O)|discriminate].
Qed.
Lemma s_mild e a : act_ok e c a -> forall id code, a <> H3Drop id code /\ a <> H3Quit id code.
Proof.
  intros A id code. split; intros ->; cbn [act_ok] in A.
  - destruct A as (_ & A & _). rewrite s_gone in A. destruct A.
  - rewrite Sv in A. destruct A as [(_ & _ & l & h & L & _ & H & C)|(_ & A)]; [|rewrite s_gone in A; destruct A]. destruct (s_head _ _ _ L H) as (k & j & _ & N & ->). rewrite (ask_plain _ _ (job_fine _ _ N)) in C. discriminate.
Qed.
End Answering.

(** *** The client *)
Section Asking.
Variables (es : list event3) (acts : list action3) (c : conn3).
Hypothesis So : sound es acts c.
Hypothesis Sv : c_server c = false.
Hypothesis Nm : c_name c = there.
Hypothesis Jb : c_jobs c = jobs.
Hypothesis S : supplied false down es.
Hypothesis T : tidy es c.
Let K : base es acts c := proj1 (so_core _ _ _ So).
Lemma c_asking : asking es (count c) c.
Proof. pose proof (proj2 (so_core _ _ _ So)) as X. unfold side in X. now rewrite Sv in X. Qed.
Lemma c_uncut : peer_cut c = None.
Proof. exact (supplied_uncut _ _ _ _ _ K S). Qed.
Lemma c_lanes k j : nth_error jobs k = Some j -> exists l o, lane_of (m_lanes (c_in c)) (stream_of k) = Some l /\ l_dir l = Reply (job_method j) /\ lane_of (m_lanes (c_out c)) (stream_of k) = Some o /\
  l_fin o = true /\ l_events o = meant (ask_parts there j) /\ l_seen o = written (ask_parts there j).
Proof.
  intros N. destruct (as_jobs _ _ _ c_asking k j) as (l & o & L & D & O & C); [unfold count; rewrite Jb; apply nth_error_Some; congruence|now rewrite Jb|]. rewrite Nm in C. destruct (message_written (ask3 there j) (job_body j)) as [M1 M2].
  exists l,o. repeat (split; [assumption|]). split; [exact (cl_fin _ _ _ _ _ C)|]. unfold ask_parts. rewrite M1, M2. split; [exact (cl_events _ _ _ _ _ C)|exact (cl_seen _ _ _ _ _ C)].
Qed.
Lemma c_lane id l : lane_of (m_lanes (c_in c)) id = Some l \/ lane_of (m_lanes (c_out c)) id = Some l -> exists k j, id = stream_of k /\ nth_error jobs k = Some j.
Proof. intros L. destruct (as_only _ _ _ c_asking _ _ L) as (k & _ & A & ->). rewrite Jb in A. apply nth_error_Some in A. destruct (nth_error jobs k) as [j|] eqn:N; [eauto|contradiction]. Qed.
Lemma c_outcome id x : In (id,x) (c_got c) -> exists k j l, id = stream_of k /\ nth_error jobs k = Some j /\ lane_of (m_lanes (c_in c)) id = Some l /\ whole l = true /\ l_dir l = Reply (job_method j) /\ x = outcome_of (job_method j) l.
Proof.
  intros G. destruct (as_got _ _ _ c_asking _ _ G) as (l & L & R). destruct (c_lane _ _ (or_introl L)) as (k & j & -> & N). destruct (c_lanes _ _ N) as (l' & _ & L' & D & _). assert (l' = l) as -> by congruence. exists k,j,l. repeat (split; [first [reflexivity|assumption]|]).
  assert (W : whole l = true /\ exists m, l_dir l = Reply m /\ x = outcome_of m l).
  { destruct x as [st b|code| | | |]; cbn [outcome_right] in R; try exact R; [|destruct R as (_ & n & P & _); rewrite c_uncut in P; discriminate|destruct R|destruct R as [_ R]; destruct (supplied_events _ _ _ S _ R) as [Y|(q & Y)]; discriminate].
    destruct R as [_ R]. destruct (supplied_events _ _ _ S _ R) as [Y|(q & Y)]; discriminate. }
  destruct W as (W & m & D' & ->). rewrite D in D'. injection D' as <-. auto.
Qed.
Lemma c_quit id l : lane_of (m_lanes (c_in c)) id = Some l -> l_quit l = false.
Proof.
  intros L. destruct (l_quit l) eqn:Q; [|reflexivity]. pose proof (as_quit _ _ _ c_asking _ _ L Q) as G. unfold got in G. apply existsb_exists in G as ((a & x) & G & E). cbn [fst] in E. apply Nat.eqb_eq in E. subst a.
  destruct (c_outcome _ _ G) as (k & j & l' & _ & _ & L' & W & _). assert (l' = l) as -> by congruence. destruct (whole_flat _ W) as (_ & _ & Y & _). congruence.
Qed.
Lemma c_said id o : lane_of (m_lanes (c_out c)) id = Some o -> exists ps, script up id = Some ps /\ sent acts id = written ps.
Proof.
  intros O. destruct (out_lane _ _ _ _ _ K O) as (Nu & _ & _). destruct (control_apart false _ Nu) as [N1 N2]. destruct (c_lane _ _ (or_intror O)) as (k & j & -> & N). destruct (c_lanes _ _ N) as (l & o' & _ & _ & O' & _ & _ & Sn). assert (o' = o) as -> by congruence.
  exists (ask_parts there j). split; [apply script_map; exists k,j; auto|]. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). now rewrite O.
Qed.
Lemma c_streams : (forall id, sent acts id = [] \/ (exists ps, script up id = Some ps /\ sent acts id = written ps) \/
    (id = my_control false /\ sent acts id = my_hello) \/ (id = my_decoder false /\ sent acts id = vint 3)) /\
  forall id x, In (H3Send id x true) acts -> exists ps, script up id = Some ps /\ sent acts id = written ps.
Proof.
  destruct (as_plain _ _ _ c_asking) as [Gn Ct]. split.
  - intros id. destruct (Nat.eq_dec id (my_control false)) as [->|N1]; [right; right; left; split; [reflexivity|]; pose proof (co_control _ _ _ K) as X; rewrite Sv, Ct, app_nil_r in X; exact X|].
    destruct (Nat.eq_dec id (my_decoder false)) as [->|N2]; [right; right; right; split; [reflexivity|]; pose proof (so_told _ _ _ So) as X; rewrite Sv, (nothing_told _ _ _ _ _ So Sv S down_parts c_quit) in X; exact X|].
    destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [right; left; exact (c_said _ _ O)|]. left. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). now rewrite O.
  - intros id x I. apply ended_shut in I. rewrite (co_shut _ _ _ K) in I. apply over_in in I as [I|I]; [rewrite Gn in I; destruct I|]. unfold replied in I. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [exact (c_said _ _ O)|discriminate].
Qed.
Lemma c_mild e a : act_ok e c a -> forall id code, a <> H3Drop id code /\ a <> H3Quit id code.
Proof.
  intros A id code. split; intros ->; cbn [act_ok] in A; [destruct A as (A & _); congruence|]. rewrite Sv in A. destruct A as (_ & [(_ & n & A & _)|(A & _)]); [rewrite c_uncut in A; discriminate|]. destruct (c_outcome _ _ A) as (k & j & l & _ & _ & _ & _ & _ & X). unfold outcome_of in X. destruct (reply_ok _ _), (head_of l) as [h|]; try destruct (replies h); discriminate.
Qed.
(** The right answer, or none yet. *)
Definition right3 j := Answered3 (rsp_status (answer_to here there j)) (rsp_body (answer_to here there j)).
Lemma c_right id x : In (id,x) (c_got c) -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\ x = right3 j.
Proof.
  intros G. destruct (c_outcome _ _ G) as (k & j & l & -> & N & L & W & D & ->). exists k,j. split; [reflexivity|]. split; [exact N|]. destruct (whole_flat _ W) as (_ & _ & Q & F). pose proof (answered_so here _ _ (job_fine _ _ N)) as A.
  destruct (whole_lane _ _ _ _ _ _ _ So S T down_parts L F Q) as (ps & P & _ & X). apply script_map in P as (k' & j' & Ek & _ & N' & ->). assert (k' = k) as -> by (rewrite <- (stream_div k), Ek; symmetry; apply stream_div). assert (j' = j) as -> by congruence.
  rewrite D in X. destruct (X _ (sn_scan _ _ _ A)) as (_ & Ev & Ph). unfold outcome_of, head_of, content_of. rewrite Ev, (sn_ok _ _ _ A), Ph, pieces_whole.
  destruct (decided3 here (ask3 there j) (job_body j) _ (proj1 (ask_method there j))) as [B _]. fold (answer_to here there j) in B. now rewrite (f3_status _ _ B).
Qed.
End Asking.
End Programs.

(** ** One of the two programs *)
(** [x0] is the program before it begins, [ins] the messages for it and
    [outs] its own, both by request stream. *)
Definition mild (acts : list action3) := forall id code, ~ In (H3Drop id code) acts /\ ~ In (H3Quit id code) acts.
Record party x0 (ins outs : list (list part)) : Prop := {
  pa_opened : opened3 x0;
  pa_script : script_ok x0 ins = true;
  pa_says : forall es acts x, sound es acts x -> forth x0 x -> supplied (c_server x0) ins es -> tidy es x -> (c_server x0 = true -> c_cut x = None) ->
    (forall id, sent acts id = [] \/ (exists ps, script outs id = Some ps /\ sent acts id = written ps) \/
      (id = my_control (c_server x0) /\ sent acts id = my_hello) \/ (id = my_decoder (c_server x0) /\ sent acts id = vint 3)) /\
    (forall id x, In (H3Send id x true) acts -> exists ps, script outs id = Some ps /\ sent acts id = written ps) /\
    forall e a, act_ok e x a -> forall id code, a <> H3Drop id code /\ a <> H3Quit id code }.
Theorem server_party here there jobs : forallb (job3_ok there) jobs = true -> party (conn3_server here) (up there jobs) (down here there jobs).
Proof.
  intros J. constructor; [left; eauto| |].
  - unfold script_ok. cbn [conn3_server conn3_open c_server]. apply forallb_forall. intros ps I. apply in_map_iff in I as (j & <- & I). rewrite forallb_forall in J. exact (sk_fine _ _ (asked_so _ _ (J _ I))).
  - cbn [conn3_server conn3_open c_server]. intros es acts x So (Sv & Nm & _) S T Ct. specialize (Ct eq_refl). destruct (s_streams here there jobs J _ _ _ So Sv Nm S T Ct) as [A B]. split; [exact A|]. split; [exact B|].
    intros e a. exact (s_mild there jobs J _ _ _ So Sv S T Ct e a).
Qed.
Lemma client_open there jobs c0 : conn3_client there jobs = Some c0 -> c0 = conn3_open false there jobs /\ forallb (job3_ok there) jobs = true /\ (Z.of_nat (length jobs) < 2 ^ 32)%Z.
Proof. unfold conn3_client. destruct (_ && _) eqn:E; [|discriminate]. apply andb_true_iff in E as [A B]. intros [= <-]. split; [reflexivity|]. split; [exact A|now apply Z.ltb_lt]. Qed.
Theorem client_party here there jobs c0 : conn3_client there jobs = Some c0 -> party c0 (down here there jobs) (up there jobs).
Proof.
  intros O. destruct (client_open _ _ _ O) as (-> & J & _). constructor; [right; eauto| |].
  - unfold script_ok. cbn [conn3_open c_server c_jobs]. unfold down. rewrite length_map, Nat.eqb_refl. cbn [andb]. clear O. induction jobs as [|j l IH]; [reflexivity|]. cbn [forallb] in J. apply andb_true_iff in J as [J1 J2]. cbn [map combine forallb fst snd]. rewrite (sn_fine _ _ _ (answered_so here _ _ J1)). exact (IH J2).
  - cbn [conn3_open c_server]. intros es acts x So (Sv & Nm & Jb & _) S T _. destruct (c_streams here there jobs J _ _ _ So Sv Nm Jb S) as [A B]. split; [exact A|]. split; [exact B|].
    intros e a. exact (c_mild here there jobs _ _ _ So Sv Nm Jb S e a).
Qed.

(** ** When it is done *)
(** A step leaves a program running and only writes; or it ends the run,
    and its last two actions are the report and the end of the connection. *)
Definition plain3 c r := match r with Goes c' a => c_life c' = c_life c /\ Forall stream_act a | Stops _ => True end.
Definition done_with c (a : list action3) := c_life c = Finished3 /\ exists a0, a = a0 ++ [H3Give (outcomes c); H3Close finished_code] /\ Forall stream_act a0.
Definition ends_so c r := match r with Goes c' a => (c_life c' = c_life c /\ Forall stream_act a) \/ done_with c' a | Stops _ => True end.
Lemma plain_then c r k : plain3 c r -> (forall c' a, r = Goes c' a -> plain3 c' (k c')) -> plain3 c (and_then r k).
Proof.
  destruct r as [c1 a1|]; [|constructor]. intros [A B] H. specialize (H _ _ eq_refl). cbn [and_then]. destruct (k c1); [|constructor]. destruct H as [H1 H2]. split; [congruence|now apply Forall_app].
Qed.
Lemma ends_then c r k : plain3 c r -> (forall c' a, r = Goes c' a -> ends_so c' (k c')) -> ends_so c (and_then r k).
Proof.
  destruct r as [c1 a1|]; [|constructor]. intros [A B] H. specialize (H _ _ eq_refl). cbn [and_then]. destruct (k c1); [|constructor]. destruct H as [[H1 H2]|(H1 & a0 & -> & H2)]; [left; split; [congruence|now apply Forall_app]|].
  right. split; [exact H1|]. exists (a1 ++ a0). split; [apply app_assoc|now apply Forall_app].
Qed.
Lemma ends_from c c0 r : c_life c0 = c_life c -> ends_so c0 r -> ends_so c r.
Proof. unfold ends_so. intros <-. auto. Qed.
Lemma plain_from c c0 r : c_life c0 = c_life c -> plain3 c0 r -> plain3 c r.
Proof. unfold plain3. intros <-. auto. Qed.
Lemma plain_ends c r : plain3 c r -> ends_so c r. Proof. destruct r; [left|]; auto. Qed.
Lemma say_plain c id dir x fin : plain3 c (say c id dir x fin).
Proof. unfold say. destruct (swept _ _); [split; [reflexivity|repeat constructor]|constructor]. Qed.
Lemma each_plain {A} (k : conn3 -> A -> result3) : (forall c x, plain3 c (k c x)) -> forall l c, plain3 c (each k l c).
Proof. intros H. induction l as [|x l IH]; intros c; cbn [each]; [split; [reflexivity|constructor]|]. apply plain_then; auto. Qed.
Lemma serve3_plain c id : plain3 c (serve3 c id).
Proof.
  unfold serve3. destruct (lane_of _ _) as [l|]; [|split; [reflexivity|constructor]]. destruct (due c l) as [|m|h b stop|code]; try (split; [reflexivity|repeat constructor]); [apply say_plain|].
  apply plain_then; [apply say_plain|]. intros c1 a _. destruct stop; split; try reflexivity; repeat constructor.
Qed.
Lemma collect3_plain c id : plain3 c (collect3 c id).
Proof.
  unfold collect3. destruct (lane_of _ _) as [l|]; [|split; [reflexivity|constructor]]. destruct (got c id); [split; [reflexivity|constructor]|]. destruct (whole l); [split; [reflexivity|constructor]|].
  destruct (peer_cut c); [destruct (_ <=? _)|]; split; try reflexivity; repeat constructor.
Qed.
Lemma finish_ends c : ends_so c (finish c).
Proof. unfold finish. destruct (forallb _ _); [right; split; [reflexivity|exists []; split; [reflexivity|constructor]]|left; split; [reflexivity|constructor]]. Qed.
Lemma settle_ends c : ends_so c (settle c).
Proof.
  unfold settle. destruct (swept _ _) as [m|[id f]]; [|constructor]. cbv zeta. apply (ends_from c (with_in c (counted m))); [reflexivity|]. destruct (c_server _); [apply plain_ends, each_plain, serve3_plain|].
  apply ends_then; [apply each_plain, collect3_plain|]. intros c1 a _. apply finish_ends.
Qed.
Lemma refuse3_plain c id stop : plain3 c (refuse3 c id stop).
Proof. unfold refuse3. destruct (lane_of _ _); destruct stop; split; try reflexivity; repeat constructor. Qed.
Theorem step_ends c e : ends_so c (running_step c e).
Proof.
  destruct e as [p|d|id code|id code| | |id]; cbn [running_step]; try constructor.
  - cbv zeta. destruct (peer_uni _ _).
    + unfold uni_came. cbv zeta. destruct (uni_step _ _ _ _ _) as [dr|]; [|constructor]. assert (Q : forall c1, c_life c1 = c_life c -> ends_so c (settle c1)) by (intros c1 E; apply (ends_from c c1 _ E), settle_ends).
      destruct (kind_of _ _) as [[]|]; try (apply Q; reflexivity); [destruct (instruct _ _ _ _) as [[m y]|]; [now apply Q|constructor]|destruct (attend _ _); [left; split; [reflexivity|constructor]|constructor]].
    + destruct (request_id _); [|destruct (_ && _); constructor]. unfold request_step. cbv zeta. assert (Q : forall c1, c_life c1 = c_life c -> ends_so c (settle c1)) by (intros c1 E; apply (ends_from c c1 _ E), settle_ends).
      destruct (known _ _); [now apply Q|]. destruct (negb _); [constructor|]. destruct (late _ _); [apply plain_ends, refuse3_plain|now apply Q].
  - destruct (peer_uni _ _); [destruct (uni_reset _ _); [constructor|left; split; [reflexivity|constructor]]|]. destruct (request_id _); [|destruct (_ && _); constructor]. destruct (c_server c).
    + destruct (over3 _ _); [left; split; [reflexivity|constructor]|apply plain_ends, refuse3_plain].
    + destruct (known _ _); [|constructor]. destruct (got _ _); [left; split; [reflexivity|constructor]|]. eapply ends_from; [|apply finish_ends]. reflexivity.
  - destruct (my_critical _ _); [constructor|]. destruct (_ && _); [apply plain_ends, refuse3_plain|left; split; [reflexivity|constructor]].
  - unfold leave3. destruct (c_server c), (c_cut c); try (left; split; [reflexivity|constructor]). cbv zeta. destruct (_ <? _)%Z; left; split; try reflexivity; repeat constructor.
  - unfold cancel3. destruct (negb _); [left; split; [reflexivity|constructor]|]. destruct (c_server c).
    + destruct (over3 _ _); [left; split; [reflexivity|constructor]|apply plain_ends, refuse3_plain].
    + destruct (got _ _); [left; split; [reflexivity|constructor]|]. apply ends_then; [split; [reflexivity|repeat constructor]|]. intros c1 a _. apply finish_ends.
Qed.
Theorem live_ends c e : ends_so c (live_step c e).
Proof.
  pose proof (step_ends c e) as H. unfold live_step. destruct (running_step c e) as [c' a|]; [|constructor]. assert (F : Forall stream_act (tell_back c c')) by (unfold tell_back; destruct (flat_map _ _); repeat constructor).
  destruct H as [[H1 H2]|(H1 & a0 & -> & H2)]; [left; split; [exact H1|now apply Forall_app]|]. right. split; [exact H1|]. exists (tell_back c c' ++ a0). split; [apply app_assoc|now apply Forall_app].
Qed.
Lemma ask_one_plain c p : plain3 c (ask_one c p).
Proof. destruct p as [k j]. unfold ask_one. cbv zeta. eapply plain_from; [|apply say_plain]. reflexivity. Qed.
Theorem begin_ends c : ends_so (with_life c Running3) (begin3 c).
Proof.
  unfold begin3. cbv zeta. apply ends_then; [split; [reflexivity|repeat constructor]|]. intros c1 a [= <- _]. destruct (c_server _); [left; split; [reflexivity|constructor]|].
  apply ends_then; [apply each_plain, ask_one_plain|]. intros c2 b _. apply finish_ends.
Qed.
