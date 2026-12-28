(** Why the layer with the dynamic table gives a connection up.

    Every reason of the layer's own has its ground on the octets that have
    come from the peer, in the terms of HF and with the tables of both
    directions: the peer's encoder stream makes the table with which the
    sections are read, and what its decoder stream says is held against the
    history of this side's encoder ([told_off], [halts_grounded]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes HFUri HFH3ControlWire HFH3ControlSettings HFH3Control HFH3Message HFH3Frames HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Support RefH3Pair RefH3Whole RefH3Press RefH3Joint RefH3Dynamic
  RefH3Follow RefH3Link RefH3Inlet RefH3Heeds RefH3Lone RefH3Relay RefH3Sends RefH3Encodes RefH3Writes RefH3Clean.
From FvHttp Require HFQpackInput.
Import ListNotations.
Local Abbreviation req := (identifiers AtClient Bidi).
Local Abbreviation uni_ := (fun y id => identifiers (opposite (me (y_base y))) Uni id).

(** ** Streams and what they were taken for *)
Definition kind_told es id k := exists rest, RefH3Door.typed (heard es id) k rest.
Lemma told_more es es' id k : kind_told es id k -> kind_told (es ++ es') id k.
Proof. intros (r & T). exists (r ++ heard es' id). rewrite heard_app. now apply typed_more. Qed.
(** Octets after the end of a stream: QUIC excludes them (RFC 9000 §4.5). *)
Definition past_end es := exists es1 d es2, es = es1 ++ H3Came d :: es2 /\ finned es1 (r3_sid d) /\ r3_data d <> [].
Lemma past_more es es' : past_end es -> past_end (es ++ es').
Proof. intros (a & d & b & -> & F & N). exists a,d,(b ++ es'). rewrite <- app_assoc. auto. Qed.
Definition plain_kind k := k <> HFH3Control.Encoder /\ k <> HFH3Control.Decoder.
Definition sorted es id := past_end es \/ (finned es id /\ forall k r, ~ RefH3Door.typed (heard es id) k r) \/ exists k, kind_told es id k /\ plain_kind k.
Definition named es id w := match w with
  | Greeting _ => kind_told es id Control
  | Instructions _ => kind_told es id HFH3Control.Encoder
  | Feedback _ => kind_told es id HFH3Control.Decoder
  | _ => True end.
Record filed es y : Prop := {
  fl_named : forall id w, In (id,w) (y_ways y) -> named es id w;
  fl_straight : forall id, way_of (y_ways y) id = Straight -> sorted es id }.
Lemma named_more es es' id w : named es id w -> named (es ++ es') id w.
Proof. destruct w; cbn [named]; auto; apply told_more. Qed.
Lemma sorted_more es e id : sorted es id -> sorted (es ++ [e]) id.
Proof.
  intros [P|[[F N]|(k & T & P)]]; [left; now apply past_more| |right; right; exists k; split; [now apply told_more|exact P]].
  destruct (heard1 id e) as [|b x] eqn:E; [right; left; split; [apply finned_app_iff; now left|now rewrite heard_snoc, E, app_nil_r]|].
  left. destruct e as [p|d|i code|i code| | |i]; try discriminate. cbn [heard1] in E. destruct (Nat.eqb_spec (r3_sid d) id) as [<-|]; [|discriminate]. exists es,d,[]. split; [reflexivity|]. split; [exact F|congruence].
Qed.
Lemma filed_on es y e y1 added : filed es y -> y_ways y1 = added ++ y_ways y -> (forall id w, In (id,w) added -> named (es ++ [e]) id w) ->
  (forall id, way_of (y_ways y1) id = Straight -> way_of (y_ways y) id = Straight \/ sorted (es ++ [e]) id) -> filed (es ++ [e]) y1.
Proof.
  intros [A B] E N S. constructor.
  - intros id w. rewrite E. intros I. apply in_app_or in I as [I|I]; [auto|now apply named_more, A].
  - intros id W. destruct (S _ W) as [X|X]; [now apply sorted_more, B|exact X].
Qed.
Lemma filed_same es y e y1 : filed es y -> y_ways y1 = y_ways y -> filed (es ++ [e]) y1.
Proof. intros F E. apply filed_on with (y := y) (added := []); auto; [intros ? ? []|rewrite E; auto]. Qed.
Theorem uni_filed es y d y1 pre inn : heeds es y -> filed es y -> uni_ y (r3_sid d) -> came_uni y d = Brings y1 pre inn -> filed (es ++ [H3Came d]) y1.
Proof.
  intros H F U. set (id := r3_sid d) in *. set (es' := es ++ [H3Came d]). pose proof (hd_wire _ _ H id U) as Wi.
  assert (One : forall w added, y_ways y1 = added ++ y_ways y -> Forall (fun p => fst p = id) added -> (forall w, In (id,w) added -> named es' id w) -> way_of (y_ways y1) id = w -> (w = Straight -> way_of (y_ways y) id = Straight \/ sorted es' id) -> filed es' y1).
  { intros w added E Fa N W S. apply filed_on with (y := y) (added := added); auto.
    - intros j v I. rewrite Forall_forall in Fa. pose proof (Fa _ I) as X. cbn in X. subst j. auto.
    - intros j J. destruct (Nat.eq_dec j id) as [->|Nq]; [apply S; congruence|left]. rewrite <- J, E. clear -Fa Nq. induction Fa as [|[i v] added X _ IH]; [reflexivity|]. cbn in X. subst i. cbn [app]. now rewrite way_new, (proj2 (Nat.eqb_neq _ _)) by congruence. }
  assert (St : forall b fin, sorted es' id -> straight y id b fin = Brings y1 pre inn -> filed es' y1).
  { intros b fin So. unfold straight. intros [= <- _ _]. apply One with Straight [(id,Straight)]; auto; [intros w [[= <-]|[]]; exact I|cbn [set_ways y_ways]; now rewrite way_new, Nat.eqb_refl]. }
  assert (Gr : forall b fin, RefH3Door.typed (heard es' id) Control b -> greeting_came y id b fin = Brings y1 pre inn -> filed es' y1).
  { intros b fin T. assert (So : sorted es' id) by (right; right; exists Control; split; [now exists b|split; discriminate]). specialize (St (vint 0 ++ b) fin So). unfold greeting_came.
    assert (Wt : (if fin then straight y id (vint 0 ++ b) fin else Brings (set_ways y ((id,Greeting b) :: y_ways y)) [] []) = Brings y1 pre inn -> filed es' y1).
    { destruct fin; [exact St|]. intros [= <- _ _]. apply One with (Greeting b) [(id,Greeting b)]; auto; [intros w [[= <-]|[]]; now exists b|cbn [set_ways y_ways]; now rewrite way_new, Nat.eqb_refl]. }
    destruct (read_one Open b) as [| | | |f z]; try exact Wt; [exact St|]. destruct f; try exact St. destruct (enter _ _ _); [|exact St]. destruct (adopt _ _) as [e x]. set (hz := my_hello ++ z). intros [= <- _ _].
    apply One with Straight [(id,Straight);(id,Greeting [])]; auto; [intros w [[= <-]|[[= <-]|[]]]; [exact I|now exists b]|cbn [set_enc set_ways y_ways]; now rewrite way_new, Nat.eqb_refl]. }
  assert (Ins : forall b, kind_told es' id HFH3Control.Encoder -> instructions_came y id b = Brings y1 pre inn -> filed es' y1).
  { intros b T. unfold instructions_came. destruct (instruct _ _ _ _) as [[m z]|]; [|discriminate]. intros R. destruct (refresh_log _ _ _ _ _ R) as (_ & _ & _ & E). cbn [set_ways y_ways] in E.
    apply One with (Instructions z) [(id,Instructions z)]; auto; [intros w [[= <-]|[]]; exact T|rewrite E; now rewrite way_new, Nat.eqb_refl|discriminate]. }
  assert (Fb : forall b, kind_told es' id HFH3Control.Decoder -> feedback_came y id b = Brings y1 pre inn -> filed es' y1).
  { intros b T. unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] z]|]; [|discriminate]. intros [= <- _ _].
    apply One with (Feedback z) [(id,Feedback z)]; auto; [intros w [[= <-]|[]]; exact T|cbn [set_ways set_deaf set_enc y_ways]; now rewrite way_new, Nat.eqb_refl|discriminate]. }
  unfold came_uni. cbv zeta. fold id. destruct (way_of (y_ways y) id) as [b|b| |b|b] eqn:Wy.
  - destruct Wi as (W1 & _ & _). assert (He : heard es' id = b ++ r3_data d) by (unfold es', id in *; rewrite heard_here, W1; reflexivity).
    assert (Un : (forall k r, ~ RefH3Door.typed (heard es' id) k r) -> (if r3_fin d then straight y id (b ++ r3_data d) (r3_fin d) else Brings (set_ways y ((id,Untyped (b ++ r3_data d)) :: y_ways y)) [] []) = Brings y1 pre inn -> filed es' y1).
    { intros N. destruct (r3_fin d) eqn:Fi; [apply St; right; left; split; [apply finned_app_iff; right; now apply finned_came|exact N]|]. intros [= <- _ _].
      apply One with (Untyped (b ++ r3_data d)) [(id,Untyped (b ++ r3_data d))]; auto; [intros w [[= <-]|[]]; exact I|cbn [set_ways y_ways]; now rewrite way_new, Nat.eqb_refl|discriminate]. }
    destruct (read_type _ _ _) as [q| |k z] eqn:R; [apply Un; intros k r T; unfold RefH3Door.typed in T; congruence|apply Un; intros k r T; unfold RefH3Door.typed in T; congruence|]. assert (Ty : RefH3Door.typed (heard es' id) k z) by (rewrite He; exact R).
    destruct k; try (apply St; right; right; eexists; split; [exists z; exact Ty|split; discriminate]); destruct (existsb _ _); try discriminate; cbn [came_typed]; [now apply Gr| |]; (destruct (r3_fin d); [discriminate|]); [apply Ins|apply Fb]; now exists z.
  - destruct Wi as (W1 & _). apply Gr. unfold es', id in *. rewrite heard_here. now apply typed_more.
  - intros [= <- _ _]. apply filed_same with y; auto.
  - destruct Wi as (r & W1 & _). cbn [came_typed]. destruct (r3_fin d); [discriminate|]. apply Ins. apply told_more. now exists r.
  - destruct Wi as ((r & W1) & _). cbn [came_typed]. destruct (r3_fin d); [discriminate|]. apply Fb. apply told_more. now exists r.
Qed.
Theorem inlet_filed es y e y1 pre inn : reads es y -> filed es y -> inlet y e = Brings y1 pre inn -> filed (es ++ [e]) y1.
Proof.
  intros Rd F. assert (Q : forall z, Brings y [] [z] = Brings y1 pre inn -> filed (es ++ [e]) y1) by (intros z [= <- _ _]; now apply filed_same with y).
  destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try (now apply Q).
  - destruct (peer_uni _ _) eqn:U; [apply peer_uni_right in U; now apply uni_filed; [exact (re_heeds _ _ Rd)|..]|]. destruct (request_id _); [|now apply Q]. unfold came_request. cbv zeta.
    assert (Rf : forall m, refresh y m = Brings y1 pre inn -> filed (es ++ [H3Came d]) y1) by (intros m R; destruct (refresh_log _ _ _ _ _ R) as (_ & _ & _ & E); now apply filed_same with y).
    destruct (lane_of _ _) as [l|]; [destruct (l_quit l); [intros [= <- _ _]; now apply filed_same with y|apply Rf]|]. destruct (c_server _); [apply Rf|now apply Q].
  - destruct (way_of _ _); try discriminate; now apply Q.
  - destruct (_ =? _); [discriminate|now apply Q].
Qed.

(** ** The grounds *)
(** A flaw of a request stream, read with the table that the peer's encoder
    stream has made by then. *)
Definition table_told es who room t := t = HFQpackTable.start room \/ exists id rest y, identifiers (opposite who) Uni id /\ RefH3Door.typed (heard es id) HFH3Control.Encoder rest /\ drained (HFQpackTable.start room) rest t y.
Definition flawed_deep (es : list event3) who room wait (way : nat -> HFH3Frames.direction -> Prop) id f := exists l d, l_id l = id /\ req id /\ l_quit l = false /\ (l_fin l = true -> finned es id) /\ way id (l_dir l) /\
  (exists z, heard es id = l_seen l ++ z /\ (l_fin l = false -> z = [])) /\ allowance d = wait /\ table_told es who room (resident_table d) /\
  (exists xs seen a b, held who seen (init_decoder room wait) d xs (a ++ l :: b) /\ forall x, In x (a ++ l :: b) -> exists z, heard es (l_id x) = l_seen x ++ z) /\ flaw_ground who d l f.
Definition closing e id := (exists d, e = H3Came d /\ r3_sid d = id /\ r3_fin d = true) \/ exists code, e = H3Reset id code.
(** [A] is what this side has written. *)
Definition told_off room wait es (A : list action3) c e w : Prop := let es' := es ++ [e] in let who := me c in
  match w with
  | Breach id b => identifiers (opposite who) Uni id /\ exists seen, (forall j k, In (j,k) seen -> identifiers (opposite who) Uni j /\ kind_told es' j k) /\ faulted who seen id (heard es' id) (closing e id) b
  | BadInstruction => exists id rest u v, identifiers (opposite who) Uni id /\ RefH3Door.typed (heard es' id) HFH3Control.Encoder rest /\ drained (HFQpackTable.start room) rest u v /\
      (HFQpackInput.inspect (read_instruction HFHpackWire.unlimited) v HFQpackInput.Invalid \/ exists cmd z, read_instruction lim v = Some (cmd,z) /\ apply_instruction u cmd = None)
  | LongInstruction => exists id rest u v, identifiers (opposite who) Uni id /\ RefH3Door.typed (heard es' id) HFH3Control.Encoder rest /\ drained (HFQpackTable.start room) rest u v /\
      read_instruction lim v = None /\ exists cz, read_instruction HFHpackWire.unlimited v = Some cz
  | BadFeedback => exists id rest prior v f z enc l A' xs, identifiers (opposite who) Uni id /\ RefH3Door.typed (heard es' id) HFH3Control.Decoder rest /\ Forall quits prior /\ reported rest (prior ++ hears l) v /\
      read_feedback HFHpackWire.unlimited v = Some (f,z) /\ wrote (c_server c) room wait es' enc xs A A' l /\ feedback_error (match enc with Some en => en | None => fresh 0 0 end) f = Some DecoderStreamError
  | Flawed id f => flawed_deep es' who room wait (way_in c) id f
  | Choked id => (id = my_control (c_server c) \/ id = my_decoder (c_server c) \/ id = my_encoder (c_server c)) /\ exists code, e = H3Stopped id code
  | Theirs id => c_server c = false /\ id mod 4 = residue AtServer Bidi /\ ((exists d, e = H3Came d /\ r3_sid d = id) \/ exists code, e = H3Reset id code)
  | Misused => outside c e
  | Stuck => False end.

(** ** The layer's own reasons *)
Lemma hear_fails cap bound : forall fuel e deaf x l, coded cap bound e l -> hear fuel e deaf x = None ->
  exists fs v f z e1, coded cap bound e1 (l ++ map Heard_ fs) /\ reported x fs v /\ read_feedback HFHpackWire.unlimited v = Some (f,z) /\ respond e1 f = None.
Proof.
  induction fuel as [|n IH]; intros e deaf x l C; cbn [hear]; [discriminate|]. destruct (read_feedback _ _) as [[f z]|] eqn:Rf; [|discriminate].
  destruct (respond e f) as [e1|] eqn:R; [|intros _; exists [],x,f,z,e; cbn [map]; rewrite app_nil_r; repeat (split; [assumption || constructor|]); exact R].
  intros H. destruct (IH _ _ _ _ (CO_heard _ _ _ _ _ _ C R) H) as (fs & v & g & y & e2 & A & B & D & E). exists (f :: fs),v,g,y,e2. cbn [map]. rewrite <- app_assoc in A. split; [exact A|].
  split; [exact (reported_trans _ [f] _ _ _ (RP_more _ [] _ _ _ (RP_none _) Rf) B)|]. auto.
Qed.
Lemma hear_idly : forall fuel deaf x, hear fuel (fresh 0 0) deaf x = None -> exists fs v f z, Forall quits fs /\ reported x fs v /\ read_feedback HFHpackWire.unlimited v = Some (f,z) /\ respond (fresh 0 0) f = None.
Proof.
  induction fuel as [|n IH]; intros deaf x; cbn [hear]; [discriminate|]. destruct (read_feedback _ _) as [[f z]|] eqn:Rf; [|discriminate].
  assert (Q : respond (fresh 0 0) f = None \/ (respond (fresh 0 0) f = Some (fresh 0 0) /\ quits f)) by (destruct f as [i|i|k]; [now left|right; split; [reflexivity|now exists i]|left; cbn; destruct k; reflexivity]).
  destruct Q as [N|[-> Q]]; [rewrite N; intros _; exists [],x,f,z; repeat (split; [assumption || constructor|]); exact N|]. intros H. destruct (IH _ _ H) as (fs & v & g & y & A & B & C & D). exists (f :: fs),v,g,y.
  split; [now constructor|]. split; [exact (reported_trans _ [f] _ _ _ (RP_more _ [] _ _ _ (RP_none _) Rf) B)|]. auto.
Qed.
Lemma heeds_table es y : heeds es y -> table_told es (me (y_base y)) (y_room y) (resident_table (m_dec (y_in y))).
Proof.
  intros H. destruct (existsb is_instructions (y_ways y)) eqn:E.
  - apply existsb_exists in E as ([id w] & I & E). destruct w as [| | |b|]; try discriminate. right. pose proof (hd_ways _ _ H _ _ I) as U. pose proof (hd_wire _ _ H id U) as W. exists id. destruct (way_of (y_ways y) id) as [c|c| |c|c].
    + destruct W as (_ & _ & W). destruct (W _ I) as (? & [=]).
    + destruct (proj2 W _ I).
    + destruct (W _ I).
    + destruct W as (rest & W1 & W2). exists rest,c. auto.
    + destruct (proj2 W _ I).
  - left. rewrite (hd_table _ _ H); [reflexivity|]. intros id b I. apply not_true_iff_false in E. apply E. apply existsb_exists. eexists. split; [exact I|reflexivity].
Qed.
Lemma lane_alone ls l : NoDup (map l_id ls) -> In l ls -> lane_of ls (l_id l) = Some l.
Proof.
  induction ls as [|q ls IH]; [intros _ []|]. cbn [map]. intros Ap I. inversion Ap as [|? ? N1 N2]; subst. unfold lane_of. cbn [find].
  destruct I as [->|I]; [now rewrite Nat.eqb_refl|]. destruct (Nat.eqb_spec (l_id q) (l_id l)) as [E|]; [destruct N1; rewrite E; now apply in_map|now apply IH].
Qed.
Theorem refresh_flawed es y m id f way : heeds es (set_in y m) -> fins es m -> (forall j l, lane_of (m_lanes m) j = Some l -> way j (l_dir l)) -> swept (me (y_base y)) m = inr (id,f) ->
  flawed_deep es (me (y_base y)) (y_room y) (y_wait y) way id f.
Proof.
  intros H Fi Wy S. pose proof (hd_mind _ _ H) as M. cbn [set_in y_in y_base] in M. change (nothing_yet (set_in y m)) with (init_decoder (y_room y) (y_wait y)) in M.
  unfold swept in S. destruct (sweep _ _ _ _ _) as [[[? ?] ?]|[i g]] eqn:W; [discriminate|]. injection S as -> ->.
  destruct (sweep_foul _ _ _ _ _ _ [] _ _ M W) as (l & d' & xs' & l' & a & b & I & Il & (Q1 & Q2 & Q3 & Q4 & Q5) & K & T & C & Fr). exists l',d'.
  pose proof (he_apart _ _ _ _ _ _ M) as Ap. pose proof (lane_alone _ _ Ap I) as Lk. rewrite Il in Lk.
  pose proof (he_lanes _ _ _ _ _ _ K) as F. apply Forall_app in F as [_ F]. pose proof (Forall_inv F) as Ok. clear F.
  assert (Qu : l_quit l' = false) by (unfold chew1 in C; destruct (l_quit l'); [discriminate|reflexivity]).
  split; [congruence|]. split; [rewrite <- Il, <- Q1; exact (lo_id _ _ _ Ok)|]. split; [exact Qu|]. split; [rewrite Q3; exact (Fi _ _ Lk)|]. split; [rewrite Q2; exact (Wy _ _ Lk)|]. split.
  - destruct (hd_lanes _ _ H _ _ Lk) as (z & Z & Z0). exists z. rewrite Q5, Q3. split; [exact Z|]. apply Z0. congruence.
  - split; [rewrite (trace_allowance _ _ _ _ _ _ (he_trace _ _ _ _ _ _ K)); reflexivity|]. split; [rewrite T; exact (heeds_table _ _ H)|]. split; [|now apply chew1_ground with xs'].
    exists xs',(coders (set_in y m)),a,b. split; [exact K|]. intros x X. destruct (Fr _ X) as (q & Y & (Z1 & _ & _ & _ & Z5)). cbn [app] in Y. rewrite Z1, Z5.
    destruct (hd_lanes _ _ H _ _ (lane_alone _ _ Ap Y)) as (z & Z & _). eauto.
Qed.
Definition ways_in y := forall id l, lane_of (m_lanes (y_in y)) id = Some l -> way_in (y_base y) id (l_dir l).
Lemma in_told es y id w k : heeds es y -> filed es y -> In (id,w) (y_ways y) -> (match w with Greeting _ => k = Control | Instructions _ => k = HFH3Control.Encoder | Feedback _ => k = HFH3Control.Decoder | _ => False end) ->
  uni_ y id /\ kind_told es id k.
Proof. intros H F I K. split; [exact (hd_ways _ _ H _ _ I)|]. pose proof (fl_named _ _ F _ _ I) as N. destruct w; try contradiction; subst k; exact N. Qed.
Theorem uni_grounded es y d w A A' l : heeds es y -> filed es y -> keyed es y l -> wrote (c_server (y_base y)) (y_room y) (y_wait y) es (y_enc y) (m_log (y_in y)) A A' l -> fins es (y_in y) -> ways_in y -> uni_ y (r3_sid d) ->
  came_uni y d = Halts w -> told_off (y_room y) (y_wait y) es A (y_base y) (H3Came d) w.
Proof.
  intros H F K W Fi Wy U. set (id := r3_sid d) in *. set (es' := es ++ [H3Came d]). pose proof (hd_wire _ _ H id U) as Wi. pose proof K as [_ _ K3 K4 K5].
  assert (Cl : forall k, critical k = true -> kind_told es' id k -> r3_fin d = true -> Halts (Breach id (Broke ClosedCritical)) = Halts w -> told_off (y_room y) (y_wait y) es A (y_base y) (H3Came d) w).
  { intros k C T Fn [= <-]. cbn [told_off]. split; [exact U|]. exists []. split; [intros ? ? []|]. cbn [faulted]. split; [left; exists d; auto|]. exists k. split; [exact C|]. right. exact T. }
  assert (Tw : forall k is_k rest, critical k = true -> k <> Pushed -> (forall p, is_k p = true -> match snd p with Greeting _ => k = Control | Instructions _ => k = HFH3Control.Encoder | Feedback _ => k = HFH3Control.Decoder | _ => False end) ->
    (forall k r, ~ RefH3Door.typed (heard es id) k r) -> RefH3Door.typed (heard es' id) k rest -> existsb is_k (y_ways y) = true -> Halts (Breach id (Broke StreamCreation)) = Halts w -> told_off (y_room y) (y_wait y) es A (y_base y) (H3Came d) w).
  { intros k is_k rest C Np Kn No T Ex [= <-]. apply existsb_exists in Ex as ([j v] & I & Ex). destruct (in_told _ _ _ _ k H F I (Kn _ Ex)) as [Uj Tj]. cbn [told_off]. split; [exact U|]. exists [(j,k)]. split.
    - intros i q [[= <- <-]|[]]. split; [exact Uj|]. now apply told_more.
    - cbn [faulted]. exists k,rest. split; [exact T|]. split; [intros [E|[]]; cbn in E; subst j; destruct Tj as (r & Tj); exact (No _ _ Tj)|]. apply refuse_duplicate. intros Ad. assert (Oc : occupied k [(j,k)]) by now left. destruct k; try discriminate; exact (Ad eq_refl Oc). }
  assert (Ins : forall b, (exists rest, RefH3Door.typed (heard es' id) HFH3Control.Encoder rest /\ drained (resident_table (nothing_yet y)) rest (resident_table (m_dec (y_in y))) b) -> (forall j c, In (j,Instructions c) (y_ways y) -> j = id) ->
    instructions_came y id b = Halts w -> told_off (y_room y) (y_wait y) es A (y_base y) (H3Came d) w).
  { intros b Dr On. unfold instructions_came. destruct (instruct _ _ _ _) as [[m z]|v] eqn:In_.
    - pose proof (instructions_read es y d H U b m z Dr On In_) as Hm. unfold refresh. cbn [set_ways y_base y_in]. destruct (swept _ m) as [m1|[i f]] eqn:Sw; [discriminate|]. intros [= <-]. cbn [told_off]. fold es'.
      assert (Lm : m_lanes m = m_lanes (y_in y)).
      { set (yn := set_ways y ((id,Instructions z) :: y_ways y)). assert (Ct : HFH3Audit.typed (me (y_base y)) (coders yn) id HFH3Control.Encoder) by (split; [exact U|now left]).
        pose proof (instruct_right (me (y_base y)) (coders yn) (nothing_yet y) id Ct (S (length b)) (y_in y) b (minded_more _ (coders y) _ _ _ (fun r I => in_or_app [_] _ _ (or_intror I)) (hd_mind _ _ H))) as X. rewrite In_ in X. apply X. }
      apply (refresh_flawed es' (set_ways y ((id,Instructions z) :: y_ways y)) m i f (way_in (y_base y))); [exact Hm| |rewrite Lm; exact Wy|exact Sw]. intros j q. rewrite Lm. intros L Fl. apply finned_app_iff. left. exact (Fi _ _ L Fl).
    - intros [= ->]. destruct Dr as (rest & Ty & Dr). set (yn := set_ways y ((id,Instructions b) :: y_ways y)). assert (Ct : HFH3Audit.typed (me (y_base y)) (coders yn) id HFH3Control.Encoder) by (split; [exact U|now left]).
      pose proof (instruct_right (me (y_base y)) (coders yn) (nothing_yet y) id Ct (S (length b)) (y_in y) b (minded_more _ (coders y) _ _ _ (fun r I => in_or_app [_] _ _ (or_intror I)) (hd_mind _ _ H))) as X. rewrite In_ in X.
      destruct X as (u & v & X1 & X2). pose proof (drained_trans _ _ _ _ _ _ Dr X1) as D2. change (resident_table (nothing_yet y)) with (HFQpackTable.start (y_room y)) in D2.
      destruct X2 as [(-> & cmd & z & X2)|[(-> & X2 & X3)|(-> & X2 & X3)]]; cbn [told_off]; fold es'; exists id,rest,u,v; (split; [exact U|]; split; [exact Ty|]; split; [exact D2|]); [right; eauto|left; now apply hopeless|auto]. }
  assert (Fb : forall b, told_back es' id (hears l) b -> feedback_came y id b = Halts w -> told_off (y_room y) (y_wait y) es A (y_base y) (H3Came d) w).
  { intros b (rest & prior & T1 & T2 & T3). unfold feedback_came. destruct (hear _ _ _ _) as [[[e df] z]|] eqn:He; [discriminate|]. intros [= <-]. apply (wrote_more _ _ _ _ [H3Came d]) in W. fold es' in W. destruct (y_enc y) as [e0|] eqn:En.
    - destruct (wr_requests _ _ _ _ _ _ _ _ _ W) as (cap & (bound & An & Co) & _). destruct (hear_fails _ _ _ _ _ _ _ Co He) as (fs & v & f & z & e1 & C1 & R1 & Rf & Bad). exists id,rest,prior,v,f,z,(Some e1),(l ++ map Heard_ fs),A',(m_log (y_in y)).
      split; [exact U|]. split; [exact T1|]. split; [exact T2|]. split; [rewrite hears_app, hears_heard, app_assoc; exact (reported_trans _ _ _ _ _ T3 R1)|]. split; [exact Rf|]. split; [|unfold feedback_error; now rewrite Bad].
      apply wrote_quiet with (Some e0); [exact W| |apply orders_heard]. intros cap0 (b0 & _ & C0). exists cap. split; [exists bound; auto|]. left. destruct (coded_right _ _ _ _ C0) as (_ & M0 & _), (coded_right _ _ _ _ Co) as (_ & M1 & _). congruence.
    - destruct (hear_idly _ _ _ He) as (fs & v & f & z & Q & R1 & Rf & Bad). destruct (wr_requests _ _ _ _ _ _ _ _ _ W) as (cap & L0 & _). cbn in L0. subst l. exists id,rest,(prior ++ fs),v,f,z,None,[],A',(m_log (y_in y)).
      split; [exact U|]. split; [exact T1|]. split; [now apply Forall_app|]. cbn [hears flat_map] in *. rewrite app_nil_r in *. split; [exact (reported_trans _ _ _ _ _ T3 R1)|]. split; [exact Rf|]. split; [exact W|]. unfold feedback_error. now rewrite Bad. }
  unfold came_uni. cbv zeta. fold id. destruct (way_of (y_ways y) id) as [b|b| |b|b] eqn:Way.
  - destruct Wi as (W1 & W2 & _). assert (He : heard es' id = b ++ r3_data d) by (unfold es', id in *; rewrite heard_here, W1; reflexivity). rewrite <- W1 in W2.
    assert (Un : forall z, (if r3_fin d then straight y id (b ++ r3_data d) (r3_fin d) else Brings (set_ways y ((id,Untyped z) :: y_ways y)) [] []) = Halts w -> False) by (intros z; destruct (r3_fin d); discriminate).
    destruct (read_type _ _ _) as [q| |k z] eqn:R; [intros X; destruct (Un _ X)|intros X; destruct (Un _ X)|]. assert (Ty : RefH3Door.typed (heard es' id) k z) by (rewrite He; exact R).
    destruct k; try discriminate; destruct (existsb _ _) eqn:Ex.
    + refine (Tw Control is_control z eq_refl ltac:(discriminate) _ W2 Ty Ex). intros [? []]; cbn; try discriminate; reflexivity.
    + cbn [came_typed]. unfold greeting_came. intros X. exfalso. destruct (read_one _ _) as [| | | |g ?]; try (destruct (r3_fin d); discriminate); try discriminate. destruct g; try discriminate. destruct (enter _ _ _); [|discriminate]. destruct (adopt _ _). discriminate.
    + refine (Tw HFH3Control.Encoder is_instructions z eq_refl ltac:(discriminate) _ W2 Ty Ex). intros [? []]; cbn; try discriminate; reflexivity.
    + cbn [came_typed]. destruct (r3_fin d) eqn:Fn; [apply (Cl HFH3Control.Encoder); auto; now exists z|]. assert (No : forall j c, ~ In (j,Instructions c) (y_ways y)) by (intros j c J; assert (X : existsb is_instructions (y_ways y) = true) by (apply existsb_exists; eexists; split; [exact J|reflexivity]); congruence).
      apply Ins; [|intros j c J; destruct (No _ _ J)]. exists z. split; [exact Ty|]. rewrite (hd_table _ _ H No). constructor.
    + refine (Tw HFH3Control.Decoder is_feedback z eq_refl ltac:(discriminate) _ W2 Ty Ex). intros [? []]; cbn; try discriminate; reflexivity.
    + cbn [came_typed]. destruct (r3_fin d) eqn:Fn; [apply (Cl HFH3Control.Decoder); auto; now exists z|]. assert (No : forall j c, ~ In (j,Feedback c) (y_ways y)) by (intros j c J; assert (X : existsb is_feedback (y_ways y) = true) by (apply existsb_exists; eexists; split; [exact J|reflexivity]); congruence).
      apply Fb. rewrite (K4 No). exists z,[]. split; [exact Ty|]. split; constructor.
  - cbn [came_typed]. unfold greeting_came. intros X. exfalso. destruct (read_one _ _) as [| | | |g ?]; try (destruct (r3_fin d); discriminate); try discriminate. destruct g; try discriminate. destruct (enter _ _ _); [|discriminate]. destruct (adopt _ _). discriminate.
  - discriminate.
  - destruct Wi as (r & W1 & W2). assert (T' : RefH3Door.typed (heard es' id) HFH3Control.Encoder (r ++ r3_data d)) by (unfold es', id in *; rewrite heard_here; now apply typed_more). cbn [came_typed]. destruct (r3_fin d) eqn:Fn; [apply (Cl HFH3Control.Encoder); auto; exact (ex_intro _ _ T')|].
    assert (I : In (id,Instructions b) (y_ways y)). { unfold way_of in Way. destruct (find _ _) as [[i v]|] eqn:Fd; [|discriminate]. apply find_some in Fd as [Fd Fe]. apply Nat.eqb_eq in Fe. cbn in Fe, Way. subst. exact Fd. }
    apply Ins; [|intros j c J; exact (hd_one _ _ H _ _ _ _ J I)]. eexists. split; [exact T'|now apply drained_more].
  - destruct Wi as ((r & W1) & _). assert (T' : RefH3Door.typed (heard es' id) HFH3Control.Decoder (r ++ r3_data d)) by (unfold es', id in *; rewrite heard_here; now apply typed_more). cbn [came_typed]. destruct (r3_fin d) eqn:Fn; [apply (Cl HFH3Control.Decoder); auto; exact (ex_intro _ _ T')|].
    apply Fb. destruct (K5 _ _ Way) as (rest & prior & T1 & T2 & T3). exists (rest ++ r3_data d),prior. split; [unfold es', id in *; rewrite heard_here; now apply typed_more|]. split; [exact T2|now apply reported_more].
Qed.
Lemma poured_fine y id data fin e : fins e (y_in y) -> ways_in y -> (fin = true -> finned e id) -> forall m, m = pour (y_in y) id data fin \/ (lane_of (m_lanes (y_in y)) id = None /\ m = pour (enroll (y_in y) id Request) id data fin /\ c_server (y_base y) = true) ->
  fins e m /\ forall j l, lane_of (m_lanes m) j = Some l -> way_in (y_base y) j (l_dir l).
Proof.
  intros Fi Wy Fn m M. assert (P : forall m0, fins e m0 -> (forall j l, lane_of (m_lanes m0) j = Some l -> way_in (y_base y) j (l_dir l)) -> fins e (pour m0 id data fin) /\ forall j l, lane_of (m_lanes (pour m0 id data fin)) j = Some l -> way_in (y_base y) j (l_dir l)).
  { intros m0 F0 W0. assert (Lk : forall j l, lane_of (m_lanes (pour m0 id data fin)) j = Some l -> exists l0, lane_of (m_lanes m0) j = Some l0 /\ l_dir l = l_dir l0 /\ (l_fin l = true -> l_fin l0 = true \/ (j = id /\ fin = true))).
    { intros j l. cbn [pour m_lanes]. rewrite change_lookup by (intros q; unfold poured; now destruct (_ || _)). destruct (Nat.eqb_spec j id) as [->|N]; [|intros L; exists l; auto].
      destruct (lane_of (m_lanes m0) id) as [l0|]; [|discriminate]. cbn [option_map]. intros [= <-]. exists l0. split; [reflexivity|]. unfold poured. destruct (_ || _); cbn [l_dir l_fin]; auto. }
    split; [intros j l L F|intros j l L]; destruct (Lk _ _ L) as (l0 & L0 & D & X); [destruct (X F) as [Y|[-> Y]]; [exact (F0 _ _ L0 Y)|auto]|rewrite D; eauto]. }
  destruct M as [->|(No & -> & Sv)]; [now apply P|]. apply P.
  - intros j l. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes (y_in y)) j) as [q|] eqn:L; [intros [= <-]; exact (Fi _ _ L)|]. unfold lane_of. cbn [find new_lane l_id]. destruct (_ =? _); [|discriminate]. intros [= <-]. discriminate.
  - intros j l. cbn [enroll m_lanes]. rewrite lane_app. destruct (lane_of (m_lanes (y_in y)) j) as [q|] eqn:L; [intros [= <-]; exact (Wy _ _ L)|]. unfold lane_of. cbn [find new_lane l_id]. destruct (_ =? _); [|discriminate]. intros [= <-]. unfold way_in. now rewrite Sv.
Qed.
Theorem halts_grounded es y e w A A' l : reads es y -> filed es y -> keyed es y l -> wrote (c_server (y_base y)) (y_room y) (y_wait y) es (y_enc y) (m_log (y_in y)) A A' l -> fins es (y_in y) -> ways_in y ->
  inlet y e = Halts w -> told_off (y_room y) (y_wait y) es A (y_base y) e w.
Proof.
  intros Rd F K W Fi Wy. pose proof (re_heeds _ _ Rd) as H. destruct e as [p|d|id code|id code| | |id]; cbn [inlet]; try discriminate.
  - destruct (peer_uni _ _) eqn:U; [apply peer_uni_right in U; now apply uni_grounded with (A' := A') (l := l)|]. destruct (request_id _) eqn:Q; [|discriminate]. apply request_right in Q.
    destruct (lane_of (m_lanes (y_in y)) (r3_sid d)) as [q|] eqn:La; [|destruct (c_server (y_base y)) eqn:Sv; [|unfold came_request; cbv zeta; rewrite La, Sv; discriminate]].
    all: assert (Nw : lane_of (m_lanes (y_in y)) (r3_sid d) = None -> c_server (y_base y) = true /\ heard es (r3_sid d) = []) by (first [intros X; congruence|intros X; split; [exact Sv|exact (re_fresh _ _ Rd _ Q (proj1 (lane_out _ _) X))]]);
      destruct (request_poured es y d H Q Nw) as [(m & -> & Hm & _ & Em)|[-> _]]; [|discriminate]; unfold refresh; destruct (swept _ m) as [m1|[i f]] eqn:S; [discriminate|]; intros [= <-]; cbn [told_off];
      destruct (poured_fine y (r3_sid d) (r3_data d) (r3_fin d) (es ++ [H3Came d])) with (m := m) as [G1 G2];
      [intros j x L X; apply finned_app_iff; left; exact (Fi _ _ L X)|exact Wy|intros X; apply finned_app_iff; right; now apply finned_came|destruct Em as [Em|[E1 E2]]; [now left|right; destruct (Nw E1); auto]|now apply refresh_flawed with m].
  - assert (Cl : forall v k, way_of (y_ways y) id = v -> (match v with Greeting _ => k = Control | Instructions _ => k = HFH3Control.Encoder | Feedback _ => k = HFH3Control.Decoder | _ => False end) -> Halts (Breach id (Broke ClosedCritical)) = Halts w -> told_off (y_room y) (y_wait y) es A (y_base y) (H3Reset id code) w).
    { intros v k V Vk [= <-]. assert (I : In (id,v) (y_ways y)). { unfold way_of in V. destruct (find _ _) as [[i u]|] eqn:Fd; [|subst v; contradiction]. apply find_some in Fd as [Fd Fe]. apply Nat.eqb_eq in Fe. cbn in Fe, V. subst. exact Fd. }
      destruct (in_told _ _ _ _ k H F I Vk) as [U T]. cbn [told_off]. split; [exact U|]. exists []. split; [intros ? ? []|]. cbn [faulted]. split; [right; now exists code|]. exists k. split; [destruct v; try contradiction; now subst k|]. right. now apply told_more. }
    destruct (way_of (y_ways y) id) as [b|b| |b|b] eqn:Way; try discriminate; eapply Cl; reflexivity.
  - destruct (Nat.eqb_spec id (my_encoder (c_server (y_base y)))) as [E|_]; [|discriminate]. intros [= <-]. cbn [told_off]. split; [auto|now exists code].
Qed.
