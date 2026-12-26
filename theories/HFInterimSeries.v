(** RFC 9110 §15.2. Arbitrarily long finite informational prefixes.
    No branch depends on a request Expect field. Successful 101 Upgrade
    terminates the HTTP/1.1 exchange and is not an interim prefix. *)
From Stdlib Require Import List Bool ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Response HFOctets RSer HFUri
  HFH2Frames HFH2Envelope HFHpack HFH3ControlWire.
From FvHttp Require HFH2DetailExamples HFH2DetailWire HFH2Examples HFHpackWire HFQpackTable HFQpackSection HFH2Fields HFH2Message HFH2FrameCompletion HFH2StartCompletion
  HFH3Fields HFH3Message HFH3Frames HFH3Delivery HFQpackState HFQpackBridge
  HFQpackWire HFQpackDecode.
Import ListNotations.

(** HTTP/1.1. Each prefix item has a self-delimiting representation.
    The last response may use EOF. The executable exchange parser
    consumes exactly up to the final response's own endpoint. *)
Definition interim1 rp up method (item : response * bytes) :=
  exists k, RspOctets rp method (snd item) (fst item) k /\
    interim_up up (rsp_status (fst item)) = true.
Definition wire1 (items : list (response * bytes)) := concat (map snd items).

Lemma exchanges rp eof up method items x r tail k :
  Forall (interim1 rp up method) items ->
  Resp rp eof method x r tail k -> interim_up up (rsp_status r) = false ->
  Exchange rp eof up method (wire1 items ++ x) (map fst items ++ [r]) tail k.
Proof.
  intros P F L. induction P as [|[a u] rest [c [O I]] _ IH].
  - now constructor.
  - unfold wire1 in *. cbn [map concat fst snd] in *. rewrite <- app_assoc.
    eapply X_interim; [exact (proj2 (O eof) _)|exact I|exact IH].
Qed.

Theorem http1_series rp eof up method items x r tail k :
  Forall (interim1 rp up method) items ->
  Resp rp eof method x r tail k -> interim_up up (rsp_status r) = false ->
  exists prefix final c,
    spec_exchange rp eof up method (wire1 items ++ x) = Ok (prefix ++ [final],c) tail /\
    Forall2 rsp_sim (map fst items) prefix /\ rsp_sim r final /\
    map rsp_status prefix = map (fun e => rsp_status (fst e)) items /\
    Exchange rp eof up method (wire1 items ++ x) (prefix ++ [final]) tail c.
Proof.
  intros P F L. pose proof (exchanges _ _ _ _ _ _ _ _ _ P F L) as X.
  destruct (exchange_exec_complete _ _ _ _ _ _ _ _ X _ (Nat.lt_succ_diag_r _))
    as (rs&c&E&S).
  apply Forall2_app_inv_l in S as (pre&last&A&B&->).
  inversion B as [|a b xs ys U V]; subst. inversion V; subst.
  exists pre,b,c. split; [exact E|]. split; [exact A|]. split; [exact U|].
  split; [|exact (exchange_exec_sound _ _ _ _ _ _ _ _ _ E)].
  change (map rsp_status pre = map (fun e : response * bytes => rsp_status (fst e)) items).
  replace (map (fun e : response * bytes => rsp_status (fst e)) items) with (map rsp_status (map fst items)) by apply map_map.
  clear - A. induction A; cbn; [reflexivity|].
  rewrite IHA. f_equal. symmetry. exact (proj1 (proj2 H)).
Qed.

(** HTTP/2. Frame and field-block cutting commute with appending
    an arbitrary next response. Every stream uses the same decoder
    context for this direction. *)
Lemma firstn_suffix {A} n (x z : list A) :
  n <= length x -> firstn n (x ++ z) = firstn n x.
Proof.
  intro L. rewrite firstn_app, (proj2 (Nat.sub_0_le _ _) L), app_nil_r. reflexivity.
Qed.
Lemma skipn_suffix {A} n (x z : list A) :
  n <= length x -> skipn n (x ++ z) = skipn n x ++ z.
Proof. intro L. rewrite skipn_app,(proj2 (Nat.sub_0_le _ _) L). reflexivity. Qed.

Lemma suffix2 limit w h pl rest z :
  extract limit w = Packet h pl rest ->
  extract limit (w ++ z) = Packet h pl (rest ++ z).
Proof.
  destruct w as [|a [|b [|c [|ty [|fl [|i [|j [|k [|l xs]]]]]]]]]; try discriminate.
  cbn [app extract]. destruct (check _ _); [discriminate|].
  destruct (length xs <? Z.to_nat _) eqn:E; [discriminate|].
  apply Nat.ltb_ge in E. injection 1 as <- <- <-.
  rewrite length_app, (proj2 (Nat.ltb_ge _ _) (Nat.le_trans _ _ _ E (Nat.le_add_r _ _))).
  now rewrite firstn_suffix,skipn_suffix by exact E.
Qed.

Lemma packets2 verify limit a b xs ys :
  HFH2Envelope.envelope verify limit a xs ->
  HFH2Envelope.envelope verify limit b ys ->
  HFH2Envelope.envelope verify limit (a ++ b) (xs ++ ys).
Proof.
  intros P Q. induction P; [exact Q|]. cbn [app].
  econstructor; [apply suffix2; exact H|exact H0|exact IHP].
Qed.
Lemma events2 (p : HFHpack.policy) verify d wait xs es u q ys fs v r :
  run (HFHpack.decode p) verify d wait xs es u q ->
  run (HFHpack.decode p) verify u q ys fs v r ->
  run (HFHpack.decode p) verify d wait (xs ++ ys) (es ++ fs) v r.
Proof.
  intros X. induction X as [|t w f t' w' item frames events u q A R I]; intros Y.
  - exact Y.
  - destruct item as [event|]; cbn [app].
    + eapply Consume with (x:=Some event); [exact A|auto].
    + eapply Consume with (x:=None); [exact A|auto].
Qed.
Definition reads2 p limit i d x es u :=
  exists events, decoded_wire (HFHpack.decode p) true limit d x events u /\
    project i events = es.
Lemma join2 p limit i d a es u b fs v :
  reads2 p limit i d a es u -> reads2 p limit i u b fs v ->
  reads2 p limit i d (a ++ b) (es ++ fs) v.
Proof.
  intros (x&(f&A&X)&<-)(y&(g&B&Y)&<-).
  exists (x ++ y). split; [|unfold project; apply flat_map_app].
  exists (f ++ g). split; [eapply packets2; eauto|eapply events2; eauto].
Qed.

(** Each segment may contain frames of other streams. Only this
    stream's projection must be a single non-END_STREAM HEADERS. *)
Inductive prefix2 p limit i c : context -> bytes -> list HFH2Frames.event -> context -> Prop :=
| Empty2 d : prefix2 p limit i c d [] [] d
| Info2 d a u st fs b es v :
    reads2 p limit i d a [Head false fs] u ->
    HFH2Fields.valid c (HFH2Fields.Response st) fs -> 100 <= st < 200 ->
    prefix2 p limit i c u b es v ->
    prefix2 p limit i c d (a ++ b) (Head false fs :: es) v.

Theorem http2_series p limit i c d a is_ u b es v m st fs :
  prefix2 p limit i c d a is_ u ->
  reads2 p limit i u b es v ->
  HFH2Message.response c m st fs es ->
  reads2 p limit i d (a ++ b) (is_ ++ es) v /\
  HFH2Message.informational c is_ /\
  HFH2Message.response c m st fs (is_ ++ es).
Proof.
  intros P Q R. induction P as [|d a u code h b' xs v' W H B _ I].
  - split; [exact Q|]. split; [constructor|exact R].
  - destruct (I Q) as (Y&A&V&N&T&infos&fin&tail&Z&U&C&F&M).
    split; [rewrite <- app_assoc; exact (join2 _ _ _ _ _ _ _ _ _ _ W Y)|].
    split; [constructor; [exists code,h; auto|exact A]|].
    split; [exact V|]. split; [exact N|]. split; [exact T|].
    exists (Head false h::infos),fin,tail. cbn [app]. rewrite Z.
    split; [reflexivity|]. split; [constructor; [exists code,h; auto|exact U]|auto].
Qed.

(** A block can start and end on a single frame or be split across
    arbitrarily many CONTINUATION frames. *)
Theorem h2_single limit n wire block d hist fs r :
  HFH2Envelope.envelope true limit wire
    [First (S n) (HFH2Frames.Headers false) true block] ->
  encode d hist fs block r ->
  reads2 arbitrary limit (S n) d wire [Head false fs] (next d r).
Proof.
  intros E K. exists [(S n,Fields (HFH2Frames.Headers false) fs)].
  split.
  - eexists. split; [exact E|].
    eapply Consume with (x:=Some (S n,Fields (HFH2Frames.Headers false) fs))
      (t':=next d r) (w':=None); [|constructor].
    cbn [step HFH2Frames.block]. now rewrite (in_order _ _ _ _ _ K).
  - unfold project,for_stream. cbn [flat_map fst snd]. now rewrite Nat.eqb_refl.
Qed.
Theorem h2_fragments limit n wire a mid z d hist fs r :
  HFH2Envelope.envelope true limit wire
    (HFH2StartCompletion.transmit_block (S n) (HFH2Frames.Headers false) a mid z) ->
  encode d hist fs (a ++ concat mid ++ z) r ->
  reads2 arbitrary limit (S n) d wire [Head false fs] (next d r).
Proof.
  intros E K. exists [(S n,Fields (HFH2Frames.Headers false) fs)].
  split.
  - eexists. split; [exact E|]. eapply HFH2StartCompletion.sender_fragments; exact K.
  - unfold project,for_stream. cbn [flat_map fst snd]. now rewrite Nat.eqb_refl.
Qed.

(** HTTP/3. Both QUIC integers in an envelope may use nonminimal
    encodings. The section queue can advance between receipt and
    delivery of a QPACK block. *)
Lemma integer_suffix x n rest z :
  take_integer x = Some (n,rest) ->
  take_integer (x ++ z) = Some (n,rest ++ z).
Proof.
  destruct x as [|b x]; [discriminate|]. cbn [take_integer app].
  destruct (width b - 1 <=? length x) eqn:L; [|discriminate].
  apply Nat.leb_le in L. injection 1 as <- <-. rewrite length_app.
  rewrite (proj2 (Nat.leb_le _ _) (Nat.le_trans _ _ _ L (Nat.le_add_r _ _))).
  now rewrite firstn_suffix,skipn_suffix by exact L.
Qed.

Lemma suffix3 x r tail z :
  HFH3ControlWire.envelope x = Some (r,tail) ->
  HFH3ControlWire.envelope (x ++ z) = Some (r,tail ++ z).
Proof.
  intros E. destruct (envelope_exact _ _ _ E) as (mid&body&A&B&->&_).
  unfold HFH3ControlWire.envelope. rewrite (integer_suffix _ _ _ _ A),(integer_suffix _ _ _ _ B).
  rewrite <- app_assoc,length_app.
  rewrite (proj2 (Nat.leb_le _ _) (Nat.le_add_r _ _)).
  rewrite firstn_suffix,skipn_suffix by lia. rewrite firstn_all,skipn_all.
  destruct r. reflexivity.
Qed.

Inductive event3 p id d : raw -> HFH3Frames.event -> HFQpackDecode.decoder -> Prop :=
| Headers3 block s ready fs feedback t :
    HFH3Delivery.consume p d id (Raw 1 block) HFH3Delivery.HeaderBlock s ready
      fs feedback t (HFH3Frames.Headers fs) ->
    event3 p id d (Raw 1 block) (HFH3Frames.Headers fs) t
| Data3 body : event3 p id d (Raw 0 body) (HFH3Frames.Data body) d
| Other3 r : HFH3ControlWire.decode r = Some (FUnknown (tag r) (payload r)) ->
    event3 p id d r HFH3Frames.Unknown d
| Push3 r i s ready fs feedback t :
    HFH3Delivery.consume p d id r (HFH3Delivery.PromisedBlock i) s ready
      fs feedback t HFH3Frames.Promise ->
    event3 p id d r HFH3Frames.Promise t.

Inductive reads3 p id :
  HFQpackDecode.decoder -> bytes -> list HFH3Frames.event -> HFQpackDecode.decoder -> Prop :=
| Empty3 d : reads3 p id d [] [] d
| More3 d input r rest e t es u :
    HFH3ControlWire.envelope input = Some (r,rest) -> event3 p id d r e t ->
    reads3 p id t rest es u -> reads3 p id d input (e::es) u.

Lemma join3 p id d a es t b fs u :
  reads3 p id d a es t -> reads3 p id t b fs u ->
  reads3 p id d (a ++ b) (es ++ fs) u.
Proof.
  intros R. induction R; intros Q; [exact Q|]. cbn [app].
  econstructor; [apply suffix3; exact H|exact H0|auto].
Qed.

Definition with_info before s :=
  match s with
  | HFH3Frames.Await is_ => HFH3Frames.Await (before ++ is_)
  | HFH3Frames.Content is_ h bs => HFH3Frames.Content (before ++ is_) h bs
  | HFH3Frames.Ended is_ h bs tr => HFH3Frames.Ended (before ++ is_) h bs tr end.
Lemma add_step d before s e :
  HFH3Frames.step d (with_info before s) e =
  option_map (with_info before) (HFH3Frames.step d s e).
Proof.
  destruct s,e,d; cbn [HFH3Frames.step with_info HFH3Frames.switched];
    repeat match goal with |- context[if ?b then _ else _] => destruct b end;
    cbn [option_map with_info]; try reflexivity; now rewrite app_assoc.
Qed.
Lemma add_series d before events :
  Forall (fun h => HFH3Frames.next_is_interim d h = true) before ->
  HFH3Frames.scan d (map HFH3Frames.Headers before ++ events) =
  option_map (with_info before) (HFH3Frames.scan d events).
Proof.
  intros P. unfold HFH3Frames.scan.
  rewrite HFH3Frames.resume,(HFH3Frames.interim_prefix _ _ _ P).
  replace (HFH3Frames.Await ([] ++ before)) with (with_info before (HFH3Frames.Await []))
    by (cbn [app with_info]; now rewrite app_nil_r).
  generalize (HFH3Frames.Await []). induction events as [|e es I]; intro s; [reflexivity|].
  cbn [HFH3Frames.consume]. rewrite add_step. destruct (HFH3Frames.step d s e); [apply I|reflexivity].
Qed.

Theorem http3_series p id ext hop other m d a infos u b es v :
  reads3 p id d a (map HFH3Frames.Headers infos) u ->
  Forall (HFH3Message.interim_message ext hop) infos ->
  reads3 p id u b es v ->
  HFH3Frames.accepted ext hop other (HFH3Frames.Reply m) es ->
  reads3 p id d (a ++ b) (map HFH3Frames.Headers infos ++ es) v /\
    HFH3Frames.accepted ext hop other (HFH3Frames.Reply m)
      (map HFH3Frames.Headers infos ++ es).
Proof.
  intros P V F (is_&h&bs&H). split; [eapply join3; eauto|].
  assert (I : Forall (fun fs => HFH3Frames.next_is_interim (HFH3Frames.Reply m) fs = true) infos).
  { apply Forall_forall. intros fs K. apply Forall_forall with (x:=fs) in V; auto.
    destruct V as (st&[_ [code [E [_ [X _]]]]]&L&U).
    cbn [HFH3Frames.next_is_interim]. unfold HFH3Frames.informational. rewrite E,X.
    apply andb_true_iff. split; [now apply Nat.leb_le|now apply Nat.ltb_lt]. }
  exists (infos ++ is_),h,bs. destruct H as [[A [B C]]|(tr&A&[B C])].
  - left. split; [rewrite (add_series _ _ _ I),A; reflexivity|].
    split; [now apply Forall_app|exact C].
  - right. exists tr. split; [rewrite (add_series _ _ _ I),A; reflexivity|].
    split; [now apply Forall_app|exact C].
Qed.

(** Concrete series with no precomputed sequence length or request
    expectation. Static HPACK and QPACK representations avoid requiring
    an encoder instruction stream for these examples. *)
Definition get := [x47;x45;x54].
Definition hints := HFH2Examples.hints.
Definition no_content := HFH2DetailExamples.empty_reply.
Definition small st := mkResponse (1,1) st [] [] [] [].
Lemma one_hint :
  interim1 rstrict false get (small 103,rser (small 103)).
Proof.
  exists CKeep. split; [|reflexivity]. intros eof. split; [discriminate|].
  intros z. exact (rser_roundtrip get (small 103) eof z eq_refl).
Qed.
Theorem any_count1 n tail :
  let seq := repeat (small 103,rser (small 103)) n in
  exists prefix final c,
    spec_exchange rstrict false false get
      (wire1 seq ++ rser (small 204) ++ tail) = Ok (prefix ++ [final],c) tail /\
    map rsp_status prefix = repeat 103 n /\ rsp_status final = 204.
Proof.
  intros seq.
  assert (F : Forall (interim1 rstrict false get) seq).
  { apply Forall_forall. intros x I. apply repeat_spec in I. subst. exact one_hint. }
  destruct (http1_series _ _ _ _ _ _ _ _ _ F (rser_roundtrip get (small 204) false tail eq_refl)
    eq_refl) as (pre&r&c&E&_&(_&S&_)&M&_).
  exists pre,r,c. split; [exact E|]. split; [rewrite M; unfold seq; rewrite map_repeat; reflexivity|symmetry; exact S].
Qed.

Definition h2hint := [x00;x00;x05;x01;x04;x00;x00;x00;x01;x08;x03;x31;x30;x33].
Lemma hints2 : reads2 arbitrary 16384%Z 1 initial h2hint [Head false hints] initial.
Proof.
  exists [(1,Fields (HFH2Frames.Headers false) hints)]. split; [|reflexivity].
  exists [First 1 (HFH2Frames.Headers false) true [x08;x03;x31;x30;x33]]. split.
  - eapply HFH2Envelope.Next with (rest:=[]) (pl:=[x08;x03;x31;x30;x33]);
      [reflexivity|reflexivity|constructor].
  - eapply Consume with (x:=Some (1,Fields (HFH2Frames.Headers false) hints))
      (t':=initial) (w':=None); [vm_compute; reflexivity|constructor].
Qed.

Theorem any_count2 n :
  let es := repeat (Head false hints) n ++ [Head true no_content] in
  reads2 arbitrary 16384%Z 1 initial
     (concat (repeat h2hint n) ++ HFH2DetailWire.rsp_bytes) es initial /\
  HFH2Message.response HFH2Fields.base get 204 no_content es.
Proof.
  assert (P : prefix2 arbitrary 16384%Z 1 HFH2Fields.base initial
     (concat (repeat h2hint n)) (repeat (Head false hints) n) initial).
  { induction n as [|n I]; [constructor|].
    eapply Info2; [exact hints2|exact HFH2Examples.valid_hints|lia|exact I]. }
  assert (R : reads2 arbitrary 16384%Z 1 initial HFH2DetailWire.rsp_bytes
      [Head true no_content] initial).
  { exists HFH2DetailWire.rsp_events. split; [exact HFH2DetailWire.rsp_decodes|reflexivity]. }
  destruct (http2_series _ _ _ _ _ _ _ _ _ _ _ _ _ _ P R
    (proj2 (proj2 HFH2DetailExamples.simple_exchange))) as [W [_ H]].
  split; [exact W|exact H].
Qed.

Definition q0 := HFQpackDecode.init_decoder 0 0.
Definition static i := HFQpackSection.SectionData 0 0 0
  [HFQpackSection.Indexed (HFQpackSection.Static i)].
Definition h3hint := [x01;x03;x00;x00;xd8].
Definition h3final := [x01;x04;x00;x00;xff;x01].
Lemma static3 input block i fs :
  HFH3ControlWire.envelope input = Some (Raw 1 block,[]) ->
  HFQpackWire.parse_section HFHpackWire.unlimited (HFQpackDecode.resident_table q0)
    0 block = Some (static i) ->
  HFQpackSection.decode_section (HFQpackDecode.resident_table q0) true (static i) =
    HFQpackSection.Decoded fs ->
  reads3 HFHpackWire.unlimited 0 q0 input [HFH3Frames.Headers fs] q0.
Proof.
  intros E P D. eapply More3; [exact E| |constructor].
  eapply Headers3 with (s:=static i) (feedback:=None).
  exists block,(HFQpackDecode.Decoder (HFQpackDecode.resident_table q0) 0 [static i] 0).
  split; [reflexivity|]. split; [split; [exact P|constructor; reflexivity]|].
  split; [constructor|]. split; [|reflexivity].
  exact (HFQpackDecode.deliver (HFQpackDecode.Decoder (HFQpackDecode.resident_table q0) 0 [static i] 0) (static i) [] fs true eq_refl D).
Qed.

Lemma hints3 : reads3 HFHpackWire.unlimited 0 q0 h3hint [HFH3Frames.Headers hints] q0.
Proof. eapply static3 with (i:=24) (block:=[x00;x00;xd8]); reflexivity. Qed.
Lemma final3 : reads3 HFHpackWire.unlimited 0 q0 h3final [HFH3Frames.Headers no_content] q0.
Proof. eapply static3 with (i:=64) (block:=[x00;x00;xff;x01]); reflexivity. Qed.

Definition no_hop : bytes -> Prop := fun _ => False.
Definition web : HFH3Fields.nonweb := fun _ _ _ _ _ => False.
Lemma control3 code :
  HFH3Fields.layout HFH3Fields.unextended no_hop HFH3Fields.ResponseHead
    [(HFH3Fields.status_name,code)].
Proof.
  exists [(HFH3Fields.status_name,code)],[].
  split; [reflexivity|]. split; [|constructor].
  constructor; [|constructor]. unfold HFH3Fields.control_line.
  split; [reflexivity|]. split; [reflexivity|]. split; [discriminate|left; reflexivity].
Qed.
Lemma info3 : HFH3Message.interim_message HFH3Fields.unextended no_hop hints.
Proof.
  exists 103. split; [split; [apply control3|]|lia].
  exists [x31;x30;x33]. split; [reflexivity|].
  split; [apply matchb_spec; reflexivity|]. split; [reflexivity|lia].
Qed.
Lemma complete3 :
  HFH3Frames.accepted HFH3Fields.unextended no_hop web (HFH3Frames.Reply get)
    [HFH3Frames.Headers no_content].
Proof.
  exists [],no_content,[]. left. split; [reflexivity|].
  split; [constructor|]. exists 204. split.
  - split; [apply control3|]. exists [x32;x30;x34]. split; [reflexivity|].
    split; [apply matchb_spec; reflexivity|]. split; [reflexivity|lia].
  - split; [lia|]. split; [exact I|]. split; [intros _; reflexivity|].
    right. split; [intros [E _]; discriminate|].
    left. split; [unfold HFH3Message.no_content; auto|reflexivity].
Qed.
Theorem any_count3 n :
  let es := map HFH3Frames.Headers (repeat hints n) ++ [HFH3Frames.Headers no_content] in
  reads3 HFHpackWire.unlimited 0 q0 (concat (repeat h3hint n) ++ h3final) es q0 /\
  HFH3Frames.scan (HFH3Frames.Reply get) es =
    Some (HFH3Frames.Content (repeat hints n) no_content []) /\
  HFH3Frames.accepted HFH3Fields.unextended no_hop web (HFH3Frames.Reply get) es.
Proof.
  assert (R : reads3 HFHpackWire.unlimited 0 q0 (concat (repeat h3hint n))
      (map HFH3Frames.Headers (repeat hints n)) q0).
  { induction n as [|n I]; [constructor|].
    exact (join3 _ _ _ _ _ _ _ _ _ hints3 I). }
  assert (V : Forall (HFH3Message.interim_message HFH3Fields.unextended no_hop) (repeat hints n)).
  { apply Forall_forall. intros h H. apply repeat_spec in H. subst. exact info3. }
  destruct (http3_series _ _ _ _ _ _ _ _ _ _ _ _ _ R V final3 complete3) as [W A].
  split; [exact W|]. split; [|exact A].
  apply (HFH3Frames.response_series _ _ _ []).
  - apply Forall_forall. intros h H. apply repeat_spec in H. subst. reflexivity.
  - reflexivity.
Qed.

(** For the HTTP/3 path, reassemble independently cut HEADERS in
    order. Only individual frame decoding and QPACK delivery are
    inputs. No assumption about acceptance of the series is needed. *)
Inductive prefix3 p id ext hop :
  HFQpackDecode.decoder -> bytes -> list (list field) -> HFQpackDecode.decoder -> Prop :=
| Zero3 d : prefix3 p id ext hop d [] [] d
| Info3 d input block s ready fs feedback u b infos v :
    HFH3ControlWire.envelope input = Some (Raw 1 block,[]) ->
    HFH3Delivery.consume p d id (Raw 1 block) HFH3Delivery.HeaderBlock
      s ready fs feedback u (HFH3Frames.Headers fs) ->
    HFH3Message.interim_message ext hop fs ->
    prefix3 p id ext hop u b infos v ->
    prefix3 p id ext hop d (input ++ b) (fs::infos) v.

Theorem qpack_series p id ext hop other m d a infos u b es v :
  prefix3 p id ext hop d a infos u ->
  reads3 p id u b es v ->
  HFH3Frames.accepted ext hop other (HFH3Frames.Reply m) es ->
  reads3 p id d (a ++ b) (map HFH3Frames.Headers infos ++ es) v /\
  HFH3Frames.accepted ext hop other (HFH3Frames.Reply m)
    (map HFH3Frames.Headers infos ++ es).
Proof.
  intros P B A. eapply http3_series; [| |exact B|exact A].
  - clear B A. induction P as [|d w block s ready fs feedback u x h v0 E C _ _ I].
    + constructor.
    + eapply More3; [exact (suffix3 _ _ _ x E)|eapply Headers3; exact C|exact I].
  - clear B A. induction P; constructor; auto.
Qed.

Theorem all_versions n tail :
  (exists prefix final c,
    spec_exchange rstrict false false get
      (wire1 (repeat (small 103,rser (small 103)) n) ++ rser (small 204) ++ tail) =
        Ok (prefix ++ [final],c) tail /\
    map rsp_status prefix = repeat 103 n /\ rsp_status final = 204) /\
  (let events := repeat (Head false hints) n ++ [Head true no_content] in
    reads2 arbitrary 16384%Z 1 initial (concat (repeat h2hint n) ++ HFH2DetailWire.rsp_bytes)
      events initial /\ HFH2Message.response HFH2Fields.base get 204 no_content events) /\
  (let events := map HFH3Frames.Headers (repeat hints n) ++ [HFH3Frames.Headers no_content] in
    reads3 HFHpackWire.unlimited 0 q0 (concat (repeat h3hint n) ++ h3final) events q0 /\
    HFH3Frames.scan (HFH3Frames.Reply get) events =
      Some (HFH3Frames.Content (repeat hints n) no_content []) /\
    HFH3Frames.accepted HFH3Fields.unextended no_hop web (HFH3Frames.Reply get) events).
Proof. exact (conj (any_count1 n tail) (conj (any_count2 n) (any_count3 n))). Qed.
