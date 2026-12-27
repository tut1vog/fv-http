(** Finished HTTP/3 exchanges as rows of octets, and the final audit of
    all of them at once: each request and each response is decoded with the
    QPACK state of the side that reads it. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec Response HFUri HFQpackTable HFQpackSection HFQpackState HFQpackDecode HFQpackBridge HFH3ControlWire HFH3ControlSettings
  HFH3Control HFH3Fields HFH3Frames HFH3Lifecycle HFH3Transport HFH3Audit RefH3Message.
Import ListNotations String.StringSyntax.

Record row := Row { r_id : nat; r_method : bytes; r_asked : bytes; r_answered : bytes; r_content : bytes }.
Definition contents (es : list event) := concat (flat_map (fun e => match e with Data b => [b] | _ => [] end) es).
Definition request_stream id := (Z.of_nat id <? 2 ^ 62)%Z && (id mod 4 =? 0).
Definition row_ok (serve : bytes -> bytes -> bytes -> bool) (r : row) :=
  request_stream (r_id r) && negb (bytes_eqb (r_method r) s_CONNECT) &&
  match heard (r_id r) (r_asked r), heard (r_id r) (r_answered r) with
  | Some (_,q,_), Some (_,a,_) =>
      request_ok (r_method r) q && reply_ok (r_method r) a && serve (r_method r) (contents q) (contents a) && bytes_eqb (contents a) (r_content r)
  | _,_ => false end.
Lemma stream_right id : request_stream id = true -> in_range id /\ identifiers AtClient Bidi id /\ (id mod 4 =? 0) = true.
Proof.
  unfold request_stream. rewrite andb_true_iff, Z.ltb_lt, Nat.eqb_eq. intros [A B]. unfold identifiers, in_range.
  repeat split; auto.
Qed.

Definition asked_parts r := match heard (r_id r) (r_asked r) with Some (_,_,ps) => ps | None => [] end.
Definition answered_parts r := match heard (r_id r) (r_answered r) with Some (_,_,ps) => ps | None => [] end.
Definition asked_events r := match heard (r_id r) (r_asked r) with Some (_,es,_) => es | None => [] end.
Definition answered_events r := match heard (r_id r) (r_answered r) with Some (_,es,_) => es | None => [] end.
Definition journal_of (f : row -> list part) rows := flat_map (fun r => entry_log (r_id r) (f r)) rows.
Definition transactions rows := map (fun r => Transaction (r_id r) (r_id r) (asked_events r) (answered_events r) (r_method r)) rows.

Definition still := init_decoder 0 0.
Lemma section_step id b s h : section_of id b = Some (s,h) ->
  receive_block lim still id b s (HFQpackDecode.Decoder (start 0) 0 [s] 0) /\ ric s = 0 /\ stream s = id /\
  decoder_step (HFQpackDecode.Decoder (start 0) 0 [s] 0) (Deliver s h None) still.
Proof.
  unfold section_of. destruct (HFQpackWire.parse_section _ _ _ _) as [s'|] eqn:P; [|discriminate].
  destruct (decode_section _ _ _) as [| |fs] eqn:D; try discriminate. destruct (_ && _) eqn:Z; [|discriminate].
  apply andb_true_iff in Z as [Z I]. apply Nat.eqb_eq in Z, I. intros [= -> ->].
  split; [split; [exact P|]|split; [exact Z|split; [exact I|]]].
  - constructor. unfold enqueue, still, init_decoder, actual. cbn [pending resident_table reported allowance app].
    assert (E : blocked_count (inserted (start 0)) [s] = 0).
    { unfold blocked_count, blocked_ids. cbn [filter]. rewrite Z. reflexivity. }
    rewrite E. reflexivity.
  - assert (A : None = acknowledge s) by (unfold acknowledge; now rewrite Z). rewrite A.
    assert (S : still = HFQpackDecode.Decoder (start 0) (Nat.max 0 (ric s)) [] 0) by (now rewrite Z). rewrite S.
    apply (deliver (HFQpackDecode.Decoder (start 0) 0 [s] 0) s [] h true); [|exact D].
    cbn [pending take_first]. now rewrite Nat.eqb_refl.
Qed.
Lemma part_trace who seen id ps : identifiers AtClient Bidi id -> Forall (good_part id) ps -> forall xs final,
  trace lim who seen still xs final -> trace lim who seen still (entry_log id ps ++ xs) final.
Proof.
  intros C G. induction G as [|[[b s] h] ps G _ IH]; intros xs final T; [exact T|].
  cbn [entry_log flat_map app]. destruct (section_step _ _ _ _ G) as (R & _ & _ & D).
  eapply more; [|discriminate|].
  - split; [exact (proj2 R)|]. split; [now left|]. split; [discriminate|exact R].
  - eapply more; [split; [exact D|exact I]|discriminate|]. now apply IH.
Qed.

Definition good_row serve r := row_ok serve r = true.
Lemma row_facts serve r : good_row serve r -> in_range (r_id r) /\ identifiers AtClient Bidi (r_id r) /\ r_method r <> s_CONNECT /\
  exchange unextended nohop noweb (r_id r) (r_id r) (asked_events r) (answered_events r) (r_method r) /\
  (exists fs, tiles (r_asked r) fs) /\ (exists fs, tiles (r_answered r) fs) /\
  Forall (good_part (r_id r)) (asked_parts r) /\ assembly nopush (entry_items (asked_parts r)) (asked_events r) /\
  Forall (good_part (r_id r)) (answered_parts r) /\ assembly nopush (entry_items (answered_parts r)) (answered_events r) /\
  serve (r_method r) (contents (asked_events r)) (r_content r) = true /\ contents (answered_events r) = r_content r.
Proof.
  unfold good_row, row_ok, asked_parts, answered_parts, asked_events, answered_events. rewrite !andb_true_iff. intros [[S N] H].
  destruct (heard _ (r_asked r)) as [[[f1 q] p1]|] eqn:A; [|discriminate].
  destruct (heard _ (r_answered r)) as [[[f2 a] p2]|] eqn:B; [|discriminate].
  rewrite !andb_true_iff in H. destruct H as [[[Q R] V] E]. apply bytes_eqb_eq in E.
  destruct (stream_right _ S) as (I1 & I2 & I3). apply read_right in A as (A1 & A2 & A3). apply read_right in B as (B1 & B2 & B3).
  rewrite E in V. split; [exact I1|]. split; [exact I2|]. split; [intros X; rewrite X in N; discriminate|].
  split; [exact (both_exchange _ _ _ _ I3 Q R)|]. split; [eauto|]. split; [eauto|]. auto 10.
Qed.

Lemma whole_trace f serve who seen rows : (forall r, good_row serve r -> Forall (good_part (r_id r)) (f r)) -> Forall (good_row serve) rows ->
  trace lim who seen still (journal_of f rows) still.
Proof.
  intros H F. induction F as [|r rows G _ IH]; [constructor|]. cbn [journal_of flat_map].
  destruct (row_facts _ _ G) as (_ & C & _). apply part_trace; auto.
Qed.

(** The journal on one stream is that of its row. *)
Lemma entry_none i id ps : i <> id -> Forall (good_part i) ps -> arrivals id (entry_log i ps) = [] /\ deliveries id (entry_log i ps) = [].
Proof.
  intros N G. induction G as [|[[b s] h] ps G _ IH]; [split; reflexivity|]. destruct (section_step _ _ _ _ G) as (_ & _ & S & _).
  unfold arrivals, deliveries in *. cbn [entry_log flat_map app snd fst]. rewrite S, (proj2 (Nat.eqb_neq _ _) N). exact IH.
Qed.
Lemma entry_self i ps : Forall (good_part i) ps ->
  arrivals i (entry_log i ps) = map (fun x => (promise x,compressed x)) (entry_items ps) /\
  deliveries i (entry_log i ps) = map (fun x => (compressed x,decoded x,notice x)) (entry_items ps).
Proof.
  intros G. induction G as [|[[b s] h] ps G _ [IH1 IH2]]; [split; reflexivity|]. destruct (section_step _ _ _ _ G) as (_ & _ & S & _).
  unfold arrivals, deliveries in *. cbn [entry_log flat_map app snd fst entry_items map promise compressed decoded notice].
  rewrite S, Nat.eqb_refl. cbn [app]. fold (entry_log i ps). rewrite IH1, IH2. split; reflexivity.
Qed.
Lemma arrivals_app id a b : arrivals id (a ++ b) = arrivals id a ++ arrivals id b. Proof. apply flat_map_app. Qed.
Lemma deliveries_app id a b : deliveries id (a ++ b) = deliveries id a ++ deliveries id b. Proof. apply flat_map_app. Qed.
Lemma journal_none f serve id rows : (forall r, good_row serve r -> Forall (good_part (r_id r)) (f r)) -> Forall (good_row serve) rows ->
  ~ In id (map r_id rows) -> arrivals id (journal_of f rows) = [] /\ deliveries id (journal_of f rows) = [].
Proof.
  intros H F. induction F as [|r rows G _ IH]; intros N; [split; reflexivity|]. cbn [map In] in N. cbn [journal_of flat_map].
  destruct (IH ltac:(tauto)) as [A B]. destruct (entry_none (r_id r) id (f r) ltac:(tauto) (H _ G)) as [C D].
  rewrite arrivals_app, deliveries_app, C, D. auto.
Qed.
Lemma journal_row f serve rows r : (forall r, good_row serve r -> Forall (good_part (r_id r)) (f r)) -> Forall (good_row serve) rows ->
  NoDup (map r_id rows) -> In r rows -> sections (r_id r) (journal_of f rows) (entry_items (f r)).
Proof.
  intros H F. induction F as [|q rows G F IH]; intros N I; [destruct I|]. cbn [map] in N. inversion N as [|? ? X Y]; subst.
  unfold sections. cbn [journal_of flat_map]. rewrite arrivals_app, deliveries_app. destruct I as [->|I].
  - destruct (journal_none _ _ _ _ H F X) as [A B]. destruct (entry_self _ _ (H _ G)) as [C D].
    unfold journal_of in A, B. rewrite A, B, C, D, !app_nil_r. auto.
  - destruct (entry_none (r_id q) (r_id r) (f q)) as [C D]; [intros E; apply X; rewrite E; now apply in_map|auto|].
    rewrite C, D. exact (IH Y I).
Qed.
Lemma journal_calm f rows id g : ~ In (HFH3Audit.Local, Abandon id g) (journal_of f rows).
Proof.
  intros I. unfold journal_of in I. apply in_flat_map in I as (r & _ & I). unfold entry_log in I.
  apply in_flat_map in I as ([[b s] h] & _ & I). destruct I as [I|[I|[]]]; discriminate.
Qed.

(** ** The audit of a connection *)
Definition server_streams : registry := [(2,Control)].
Definition client_streams : registry := [(3,Control)].
Lemma one_stream who id : streams who [(id,Control)].
Proof. constructor; [constructor|intros []|]. constructor. intros _ []. Qed.
Theorem rows_audited serve rows : Forall (good_row serve) rows -> NoDup (map r_id rows) ->
  exists (server : endpoint AtServer) (client : endpoint AtClient),
    registered server = server_streams /\ registered client = client_streams /\
    journal server = journal_of asked_parts rows /\ journal client = journal_of answered_parts rows /\
    completed_set server client unextended nohop noweb nopush (transactions rows).
Proof.
  intros F N.
  assert (H1 : forall r, good_row serve r -> Forall (good_part (r_id r)) (asked_parts r)) by (intros r G; now apply row_facts in G).
  assert (H2 : forall r, good_row serve r -> Forall (good_part (r_id r)) (answered_parts r)) by (intros r G; now apply row_facts in G).
  exists (Endpoint AtServer lim server_streams default_value (journal_of asked_parts rows) still
    (conj (one_stream _ _) (whole_trace _ _ _ _ _ H1 F))).
  exists (Endpoint AtClient lim client_streams default_value (journal_of answered_parts rows) still
    (conj (one_stream _ _) (whole_trace _ _ _ _ _ H2 F))).
  do 4 (split; [reflexivity|]). split.
  - unfold transactions. rewrite map_map. exact N.
  - unfold transactions. apply Forall_forall. intros t I. apply in_map_iff in I as (r & <- & I).
    pose proof (proj1 (Forall_forall _ _) F _ I) as G.
    destruct (row_facts _ _ G) as (R & _ & _ & X & _ & _ & _ & A1 & _ & A2 & _). cbn [request_id response_id request_events response_events method].
    split; [exact R|]. split; [exact X|]. split; (split; [intros s []|]; split; [intros g; apply journal_calm|]).
    + exists (entry_items (asked_parts r)). split; [eapply journal_row; eauto|exact A1].
    + exists (entry_items (answered_parts r)). split; [eapply journal_row; eauto|exact A2].
Qed.
