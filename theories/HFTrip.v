(** * HF-I-D, round trips with the checks made on what was received (HF-F21, HF-F26)

    [HFReceive.Direct] and [HFRelay.Relay] take the status of the checks
    before the content, [l_pre], as given.  Here it is what
    [HFCheck.PreFrom] says of the request as the server received it, and
    the answer is made with that same status: [CheckedDirect],
    [CheckedRelay].  They are cases of the general relations, so all that
    is proven of those holds here.

    [checked_direct_nonempty], [checked_relay_nonempty]: such a trip
    exists.  That the answer can be sent is no longer a premise: it
    follows from [AppWire], which speaks of the application's own data
    only ([exchange_wire]). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Prefix Response H1Ser RSer Proxy Conditional Range Cache Origin AuditFixes Server
  ClientReq HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFCheck HFProxy HFReceive HFRelay.
Import ListNotations.

(** ** From an answer to the bare request to one that can be sent *)

Lemma wire_sendable q r : Wire r -> Sendable q r.
Proof.
  intros (W1 & W2 & W3 & _). constructor; try assumption.
  - apply W3. cbn. auto 6.
  - left. apply W3. cbn. auto 6.
  - intros _. unfold cl_fwd_ok. rewrite W3 by (cbn; auto 6). reflexivity.
Qed.
Lemma wire_options r : Wire r -> conn_options (rfields r) = [].
Proof. intros (_ & _ & W & _). unfold conn_options. rewrite W by (cbn; auto 6). reflexivity. Qed.

(** Two words with a space between are a field value. *)
Lemma two_words u c d v : Forall (fun b => visible b = true) (u ++ [c]) -> Forall (fun b => visible b = true) (d :: v) ->
  matchb field_line_rest (u ++ c :: SP :: d :: v) = true /\ trim (u ++ c :: SP :: d :: v) = u ++ c :: SP :: d :: v.
Proof.
  intros U V. apply Forall_app in U as [U C]. inversion C as [|? ? C' _]; subst. clear C. inversion V as [|? ? D V']; subst.
  assert (VC : forall b, visible b = true -> matches field_vchar [b]) by (intros b X; apply andb_true_iff in X as [X _]; apply matchb_spec; exact X).
  assert (NS : forall b, visible b = true -> is_sp_htab b = false) by (intros b X; apply andb_true_iff in X as [_ X]; apply negb_true_iff in X; exact X).
  assert (ST : forall w t, Forall (fun b => visible b = true) w -> matches (RStar field_content) t -> matches (RStar field_content) (w ++ t)).
  { intros w t W T. induction W as [|b w X _ IH]; [exact T|]. change ((b :: w) ++ t) with ([b] ++ (w ++ t)). apply MStarCons; [|exact IH].
    rewrite <- (app_nil_r [b]). apply MSeq; [exact (VC b X)|]. apply MAltR. constructor. }
  split.
  - apply matchb_spec. set (w := u ++ c :: SP :: d :: v). change w with ([] ++ w). apply MSeq; [apply MStarNil|]. rewrite <- (app_nil_r w).
    apply MSeq; [|apply MStarNil]. unfold w. apply ST; [exact U|]. change (c :: SP :: d :: v) with ([c; SP; d] ++ v). apply MStarCons.
    + change [c; SP; d] with ([c] ++ ([SP] ++ [d])). apply MSeq; [exact (VC c C')|]. apply MAltL. apply MSeq; [|exact (VC d D)].
      apply matchb_spec. reflexivity.
    + rewrite <- (app_nil_r v). apply ST; [exact V'|apply MStarNil].
  - assert (LT : forall b w, visible b = true -> ltrim (b :: w) = b :: w) by (intros b w X; cbn [ltrim]; rewrite (NS b X); reflexivity).
    unfold trim, rtrim. replace (ltrim (u ++ c :: SP :: d :: v)) with (u ++ c :: SP :: d :: v).
    2:{ symmetry. destruct U as [|b u X _]; apply LT; assumption. }
    replace (ltrim (rev (u ++ c :: SP :: d :: v))) with (rev (u ++ c :: SP :: d :: v)); [apply rev_involutive|]. symmetry.
    assert (LV : exists w e, d :: v = w ++ [e] /\ visible e = true).
    { destruct (exists_last (l := d :: v) ltac:(discriminate)) as (w & e & E). exists w, e. split; [exact E|]. rewrite E in V. apply Forall_app in V as [_ V].
      inversion V; assumption. }
    destruct LV as (w & e & E & X). rewrite E. change (u ++ c :: SP :: w ++ [e]) with (u ++ (c :: SP :: w) ++ [e]). rewrite app_assoc, rev_app_distr. apply LT. exact X.
Qed.

Lemma dec_visible n : Forall (fun b => visible b = true) (dec n).
Proof. exact (alpha_ok_sound visible content_length (dec n) ltac:(vm_compute; reflexivity) (proj1 (dec_ok n))). Qed.
Lemma bchar_visible b : bchar b = true -> visible b = true.
Proof. destruct b; vm_compute; intros H; first [reflexivity|discriminate H]. Qed.

Ltac allvis := repeat match goal with
  | |- Forall _ (dec _) => apply dec_visible
  | |- Forall _ (_ ++ _) => apply Forall_app; split
  | |- Forall _ (_ :: _) => apply Forall_cons; [reflexivity|]
  | |- Forall _ [] => apply Forall_nil
  end.
Definition s_byte : bytes := removelast s_bytes.
Lemma bytes_unit_ok d v : Forall (fun b => visible b = true) (d :: v) ->
  matchb field_line_rest (s_bytes ++ SP :: d :: v) = true /\ trim (s_bytes ++ SP :: d :: v) = s_bytes ++ SP :: d :: v.
Proof. intros V. change (s_bytes ++ SP :: d :: v) with (s_byte ++ x73 :: SP :: d :: v). apply two_words; [repeat (apply Forall_cons; [reflexivity|]); apply Forall_nil|exact V]. Qed.
Lemma field_ok_value n v : matchb field_name n = true -> matchb field_line_rest v = true /\ trim v = v -> field_ok (n, v) = true.
Proof. intros N [X Y]. unfold field_ok. cbn [fst snd]. rewrite N, X, Y. cbn [andb]. apply bytes_eqb_eq. reflexivity. Qed.

Lemma dec_cons n : exists d v, dec n = d :: v.
Proof.
  destruct (dec n) as [|d v] eqn:E; [|eauto]. exfalso. pose proof (proj1 (dec_ok n)) as M. rewrite E in M. apply matchb_spec in M. discriminate M.
Qed.
Lemma content_range_ok c : (exists a z len, c = CRSat a z len) \/ (exists len, c = CRUnsat len) -> field_ok (s_Content_Range, content_range c) = true.
Proof.
  intros H. apply field_ok_value; [vm_compute; reflexivity|]. destruct H as [(a & z & len & ->)|(len & ->)]; cbn [content_range].
  - destruct (dec_cons a) as (d & v & E). pose proof (dec_visible a) as V. rewrite E in *. cbn [List.app]. apply bytes_unit_ok.
    change (d :: v ++ x2d :: dec z ++ x2f :: dec len) with ((d :: v) ++ x2d :: dec z ++ x2f :: dec len). apply Forall_app. split; [exact V|]. allvis.
  - apply bytes_unit_ok. allvis.
Qed.

(** The type of a multipart answer, with its boundary. *)
Lemma multipart_ok bnd : forallb bchar bnd = true -> field_ok (s_Content_Type, s_multipart ++ bnd) = true.
Proof.
  intros B. apply field_ok_value; [vm_compute; reflexivity|].
  assert (E : exists u d v, s_multipart = u ++ x3b :: SP :: d :: v /\ forallb visible (u ++ [x3b]) = true /\ forallb visible (d :: v) = true).
  { exists (firstn 20 s_multipart), x62, (skipn 23 s_multipart). vm_compute. auto. }
  destruct E as (u & d & v & E & U & V). rewrite E, <- app_assoc. cbn [List.app]. apply two_words.
  - apply Forall_forall. rewrite forallb_forall in U. exact U.
  - change (d :: v ++ bnd) with ((d :: v) ++ bnd). apply Forall_app. split; apply Forall_forall; [rewrite forallb_forall in V; exact V|].
    intros b I. rewrite forallb_forall in B. apply bchar_visible. exact (B b I).
Qed.

Ltac apart_right := apply apart_right; intros n I; cbn in I; repeat (destruct I as [<-|I]; [reflexivity|]); destruct I.
Lemma wire_content_type st t b : field_ok (s_Content_Type, t) = true -> st <> 426 -> Wire (mkResp st [(s_Content_Type, t)] b).
Proof.
  intros F N. split; [cbn [rfields forallb]; rewrite F; reflexivity|]. split; [reflexivity|]. split; [|exact N].
  intros n I. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.
Lemma wire_content_range st t b : field_ok (s_Content_Range, t) = true -> st <> 426 -> Wire (mkResp st [(s_Content_Range, t)] b).
Proof.
  intros F N. split; [cbn [rfields forallb]; rewrite F; reflexivity|]. split; [reflexivity|]. split; [|exact N].
  intros n I. cbn in I. repeat (destruct I as [<-|I]; [reflexivity|]). destruct I.
Qed.
Lemma ctype_ok b t : Wire b -> ctype_of b = Some t -> field_ok (s_Content_Type, t) = true.
Proof.
  intros (W & _) E. unfold ctype_of in E. destruct (field_values s_content_type (rfields b)) as [|v [|? ?]] eqn:V; try discriminate E. injection E as ->.
  assert (I : In t (field_values s_content_type (rfields b))) by (rewrite V; left; reflexivity).
  unfold field_values in I. apply in_map_iff in I as (f & <- & I). apply filter_In in I as [I _]. rewrite forallb_forall in W. specialize (W f I).
  unfold field_ok in W. rewrite !andb_true_iff in W. destruct W as [[_ W1] W2]. apply bytes_eqb_eq in W2. apply field_ok_value; [vm_compute; reflexivity|auto].
Qed.

Lemma wire_206 x q bnd b rs : Wire b -> (length rs =? 1) || forallb bchar bnd = true -> Wire (resp206 x q bnd b rs).
Proof.
  intros W B. unfold resp206. set (ir := presentb s_if_range q).
  assert (WB : Wire (mkResp 206 (base_206 ir (rfields b)) [])).
  { unfold base_206. do 3 apply wire_filter with (b := []).
    destruct ir; [apply wire_filter with (b := [])|]; (apply wire_status with (st := status b) (b := rbody b); [destruct b; exact W|discriminate]). }
  set (ct := if ir && (length rs =? 1) then None else ctype_of b).
  assert (CT : forall t, ct = Some t -> field_ok (s_Content_Type, t) = true).
  { intros t E. subst ct. destruct (ir && _); [discriminate E|]. exact (ctype_ok b t W E). }
  assert (MP : forallb bchar bnd = true -> forall d, Wire (mkResp 206 (base_206 ir (rfields b) ++ [(s_Content_Type, s_multipart ++ bnd)]) d)).
  { intros B' d. apply wire_app with (b1 := []) (b2 := []); [apart_right|exact WB|]. apply wire_content_type; [exact (multipart_ok bnd B')|discriminate]. }
  destruct rs as [|r [|r2 rs]]; cbn [resp_206_parts]; [apply MP; exact B| |apply MP; exact B].
  apply wire_app with (b1 := []) (b2 := []); [destruct ct; apart_right|exact WB|]. apply wire_app with (b1 := []) (b2 := []); [apart_right| |].
  - destruct ct as [t|]; [apply wire_content_type; [auto|discriminate]|apply wire_none; discriminate].
  - apply wire_content_range; [apply content_range_ok; left; eauto|discriminate].
Qed.

(** The response an outcome carries. *)
Definition out_resp (o : outcome) : option resp :=
  match o with OPerform r | ONotModified r | OFailed r | OAlready r | OPartial r | OUnsat r => Some r | _ => None end.

(** Whatever the conditions and the Range make of an answer that can be
    sent can be sent. *)
Theorem exec_wire x q bnd b : evaluator x = true -> Wire b -> exists r, out_resp (exec x q bnd b) = Some r /\ Wire r.
Proof.
  intros E W. unfold exec. rewrite E. destruct (admitb x q); [|exists b; auto]. destruct (hf_eval x q) as [h| |].
  - unfold exec_range. destruct (_ || _); [exists b; auto|]. destruct (field_values s_range (req_fields q)) as [|v [|? ?]]; [exists b; auto| |exists b; auto].
    destruct (read1 x v) as [l| | |]; [|eexists; split; [reflexivity|apply wire_none; discriminate]|exists b; auto..].
    assert (U : Wire (unsat_resp x)) by (apply wire_content_range; [apply content_range_ok; right; eauto|discriminate]).
    destruct (x_bytes x); [|exists (unsat_resp x); auto]. destruct (range_decision _ _ _ _ _) as [|rs|]; [exists b; auto| |exists (unsat_resp x); auto].
    destruct (_ || boundary_ok _ _ _ _) eqn:B; [|exists b; auto]. eexists. split; [reflexivity|]. apply wire_206; [exact W|].
    apply orb_true_iff in B as [B|B]; [rewrite B; reflexivity|]. unfold boundary_ok in B. rewrite !andb_true_iff in B. destruct B as [[[B _] _] _]. rewrite B. apply orb_true_r.
  - eexists. split; [reflexivity|]. apply wire_status with (st := status b) (b := []); [|discriminate].
    apply wire_filter with (b := rbody b). destruct b; exact W.
  - eexists. split; [reflexivity|]. apply wire_none. discriminate.
Qed.

Section Trip.
Context {St : Type} (A : app St) (L : local).

(** So to every request there is an answer that can be sent, made with
    the status of the checks on that request. *)
Theorem exchange_wire s q n : AppOk A -> AppWire A s -> (forall k a, exists b, a_side A k a b) -> PreFrom A s q n -> n <> 426 ->
  exists s' r, Exchange A (with_pre n L) Should s q s' r /\ Wire r.
Proof.
  intros K W T P N. set (x := method_ctx A (with_pre n L) Should s q).
  assert (PO : PreOk A (with_pre n L) Should s q) by (apply pre_from_ok; assumption).
  assert (B : exists b, base_of A (with_pre n L) Should s q b /\ Wire b).
  { unfold base_of. change (l_pre (with_pre n L)) with n. destruct P as [C|[-> _]].
    - destruct (check_effect A s (bare q) n K C) as (r & X & Y & Z & WR). exists r. split; [|exact (WR W N)]. split; [eauto|auto].
    - destruct (effect_nonempty A s (bare q) K) as (s1 & r & CT & WR & H). exists r. split; [|exact (WR W)]. split; [eauto|]. split; [|discriminate].
      unfold one_ctype. unfold values in CT. rewrite CT. cbn. lia. }
  destruct B as (b & B & WB). pose proof (method_ctx_wf A (with_pre n L) Should s q K PO) as WF. fold x in WF.
  destruct (chosen_exists x q b) as (bnd & CH).
  pose proof (exec_recommended x q bnd b WF (fun _ => B) (proj1 (proj2 B)) CH) as PR.
  destruct (exec_wire x q bnd b eq_refl WB) as (r & E & WR).
  destruct (processing_realized A (with_pre n L) Should s q _ T PR) as (s' & r' & X & D). exists s', r'. split; [exact X|].
  replace r' with r; [exact WR|]. revert E. repeat (destruct D as [D|D]; [rewrite D; cbn; congruence|]). rewrite D. discriminate.
Qed.

(** ** The trips *)

(** [q'] is the request the server received, [n] what its checks before
    the content say of it. *)
Definition CheckedDirect (lv : level) (c : client) (p : Profile) (rp : RProfile) (s : St) (q q' : request) (n : nat) (s' : St) (r : resp)
  (seen : list response) : Prop :=
  PreFrom A s q' n /\ exists ls, DirectVia A (with_pre n L) lv c p rp s q q' ls s' r seen.

(** Through a proxy the origin checks what the proxy sent it. *)
Definition CheckedRelay (lv : level) (c : client) (px : proxy) (p1 p2 : Profile) (rp1 rp2 : RProfile) (s : St) (q q3 : request) (n : nat)
  (s' : St) (r : resp) (seen : list response) : Prop :=
  PreFrom A s q3 n /\ exists q1 q2 ls, RelayVia A (with_pre n L) lv c px p1 p2 rp1 rp2 s q q1 q2 q3 ls s' r seen.

Theorem checked_direct lv c p rp s q q' n s' r seen : CheckedDirect lv c p rp s q q' n s' r seen ->
  Direct A (with_pre n L) lv c p rp s q s' r seen.
Proof. intros (_ & ls & D). exists q', ls. exact D. Qed.
Theorem checked_relay lv c px p1 p2 rp1 rp2 s q q3 n s' r seen : CheckedRelay lv c px p1 p2 rp1 rp2 s q q3 n s' r seen ->
  Relay A (with_pre n L) lv c px p1 p2 rp1 rp2 s q s' r seen.
Proof. intros (_ & q1 & q2 & ls & R). exists q1, q2, q3, ls. exact R. Qed.

(** What the checks decided is what the client sees: a precondition or a
    Range does not replace it (§13.2.1). *)
Theorem checked_direct_decided c p rp s q q' n s' r seen : AppOk A -> CheckedDirect Should c p rp s q q' n s' r seen ->
  Decided A s (checked (bare q')) -> exists f, final_of seen = Some f /\ Check A s (checked (bare q')) (rsp_status f).
Proof.
  intros K H D. destruct (direct_sees _ _ _ _ _ _ _ _ _ _ _ (checked_direct _ _ _ _ _ _ _ _ _ _ _ H)) as (_ & f & _ & F & S & _). exists f. split; [exact F|].
  destruct H as (P & ls & [w _ _ _ X _ _ _]). rewrite S. exact (proj1 (decided_ignores_conditions A (with_pre n L) s q' s' r K P D X)).
Qed.
Theorem checked_relay_decided c px p1 p2 rp1 rp2 s q q3 n s' r seen : AppOk A -> CheckedRelay Should c px p1 p2 rp1 rp2 s q q3 n s' r seen ->
  Decided A s (checked (bare q3)) -> exists f, final_of seen = Some f /\ (Check A s (checked (bare q3)) (rsp_status f) \/
    (px_transforms px = true /\ status r = 200 /\ rsp_status f = 203)).
Proof.
  intros K H D. destruct (relay_sees _ _ _ _ _ _ _ _ _ _ _ _ _ _ (checked_relay _ _ _ _ _ _ _ _ _ _ _ _ _ _ H)) as (f & F & S & _). exists f. split; [exact F|].
  destruct H as (P & q1 & q2 & ls & [w ws2 ws3 _ _ _ _ _ _ _ _ X _ _ _ _ _ _]).
  destruct S as [S|S]; [left; rewrite S; exact (proj1 (decided_ignores_conditions A (with_pre n L) s q3 s' r K P D X))|right; exact S].
Qed.

(** *** They exist

    Left as premises: that the application can act on every request
    ([AppOk]) and that its data can be sent ([AppWire]); that logging and
    the like never fails; for the proxy, that its own name and clock are
    legal ([PxFields]) and that it does forward the request. *)
Theorem checked_direct_nonempty c p rp s q : ClientReq Should c q -> AppOk A -> AppWire A s -> (forall k a, exists b, a_side A k a b) ->
  exists q' n s' r seen, CheckedDirect Should c p rp s q q' n s' r seen.
Proof.
  intros C K W T. destruct (reads_exists p q (client_ok_ser _ (proj1 C))) as (q' & R & S). destruct (pre_exists A s q') as (n & P & N).
  destruct (exchange_wire s q' n K W T P N) as (s' & r & X & WR).
  assert (SO : server_ok q' ([] ++ [write (req_method q') r]) = true).
  { apply single_ok; [|exact (exchange_final _ _ _ _ _ _ _ X)]. apply write_one_ok; [exact (exchange_framed _ _ _ _ _ _ _ X)|exact (exchange_final _ _ _ _ _ _ _ X)|
      exact (exchange_required _ _ _ _ _ _ _ X)|exact (wire_sendable q' r WR)]. }
  destruct (server_seen rp q q' _ S SO) as (seen & V & _). exists q', n, s', r, seen. split; [exact P|]. exists [].
  eapply D_trip; eauto using write_writes.
Qed.

Theorem checked_relay_nonempty c px p1 p2 rp1 rp2 s q : ClientReq Should c q -> c_direct c = false -> PxFields px ->
  (forall q1, req_sim q q1 -> exists q2, relay_req px q1 = Some q2) ->
  AppOk A -> AppWire A s -> (forall k a, exists b, a_side A k a b) ->
  exists q3 n s' r seen, CheckedRelay Should c px p1 p2 rp1 rp2 s q q3 n s' r seen.
Proof.
  intros C D PF H K W T. destruct (relay_reaches c px p1 p2 q C PF H) as (q1 & q2 & q3 & R1 & S1 & F & R2 & S2 & _).
  destruct (pre_exists A s q3) as (n & P & N). destruct (exchange_wire s q3 n K W T P N) as (s' & r & X & WR).
  destruct (relay_complete A (with_pre n L) c px p1 p2 rp1 rp2 s q q1 q2 q3 s' r (write (req_method q3) r) C D PF R1 S1 F R2 S2 X (write_writes _ r)
    (write_one_ok q3 r (exchange_framed _ _ _ _ _ _ _ X) (exchange_final _ _ _ _ _ _ _ X) (exchange_required _ _ _ _ _ _ _ X) (wire_sendable q3 r WR)) (wire_sendable q3 r WR)) as (_ & seen & _ & _ & V).
  - apply WR.
  - intros m _. rewrite (wire_options r WR). intros [].
  - destruct WR as (_ & _ & WF & _). unfold values. rewrite WF by (cbn; auto 7). reflexivity.
  - exists q3, n, s', r, seen. split; [exact P|]. exists q1, q2, []. exact V.
Qed.
End Trip.

(** ** The premises can be met

    The application of [HFMethod.toy], where every request of a client,
    whatever it asks and whichever checks and conditions it meets, comes
    back answered; and a GET through the proxy of [HFProxy.ex_px]. *)
Lemma toy_wire : AppWire toy toy_s.
Proof.
  constructor.
  - intros u p E. cbn in E. destruct (bytes_eqb u [x2f]); [|discriminate E]. injection E as <-. reflexivity.
  - intros u m I. cbn in I. repeat (destruct I as [<-|I]; [vm_compute; reflexivity|]). destruct I.
  - intros u. apply wire_none. discriminate.
Qed.
Lemma toy_side : forall k a, exists b, a_side toy k a b.
Proof. intros k a. eexists. reflexivity. Qed.
Theorem toy_answers L c p rp q : ClientReq Should c q ->
  exists q' n s' r seen, CheckedDirect toy L Should c p rp toy_s q q' n s' r seen.
Proof. intros C. exact (checked_direct_nonempty toy L c p rp toy_s q C toy_ok toy_wire toy_side). Qed.

Definition s_h_uri : bytes := [x68; x74; x74; x70; x3a; x2f; x2f; x68; x2f].
Definition via_q : request := mkRequest s_GET s_h_uri (1, 1) [(s_Host, [x68])] [] [].
Definition via_c : client := mkClient false (fun _ _ => false) (fun _ => false).
Lemma via_sim q1 : req_sim via_q q1 -> q1 = via_q.
Proof.
  destruct q1 as [m t v fs b tr]. intros (M & T & V & F & B & R). cbn in M, T, V, F, B, R. subst m t v b. inversion R; subst. inversion F as [|? f ? l [F1 F2] F3]; subst.
  inversion F3; subst. destruct f as [n v]. cbn [fst snd] in F1, F2. subst n.
  replace v with [x68]; [reflexivity|]. symmetry. apply (sq_eq_nosp [x68] [x68] v); [|exact F2|reflexivity]. intros I. cbn in I. destruct I as [I|[]]. discriminate I.
Qed.
Theorem toy_through_proxy L p1 p2 rp1 rp2 :
  exists q3 n s' r seen, CheckedRelay toy L Should via_c (ex_px false) p1 p2 rp1 rp2 toy_s via_q q3 n s' r seen.
Proof.
  apply checked_relay_nonempty; [|reflexivity|exact ex_px_fields| |exact toy_ok|exact toy_wire|exact toy_side].
  - split; [vm_compute; reflexivity|]. split; [intros _ _ X; destruct (X eq_refl)|]. split; [discriminate|]. split; [discriminate|]. left. reflexivity.
  - intros q1 S. rewrite (via_sim q1 S). eexists. vm_compute. reflexivity.
Qed.
