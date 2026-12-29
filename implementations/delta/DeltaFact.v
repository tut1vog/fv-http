(** * IV992 to IV994, IV997, IV998 (file DeltaFact): the facts of an
      implementation history

    [FactAt h J k f]: at the moment [k] of the history [h], with the joint
    execution [J], [f] holds.  A fact names a message by its connection, its
    number and its place on the wire; no value of HF-X is in it, and nothing
    of SD 2.0 is named here ([DeltaFactTR] does that).

    - [up_view_is], [down_view_is], [going_view_is]: what [J] shows is what
      the state of the programs at [k] says.
    - [facts_free]: so it is the same for every [J] that belongs to [h].
      [start_choice]: that a request was begun of which no octet was sent
      does depend on [J]; it is no fact here.
    - [facts_kept]: a longer history does not change them.  [done_stays]:
      what was done at [k] is done later too.
    - [facts_linked], [open_fwd]: each response that HAProxy generates is
      made of one of nginx, given to the request that was forwarded for the
      one it answers.  [gave_asked], [going_asked]: where that request
      begins.  [going_source]: the content that is passed on is what came
      from nginx behind the head.
    - [took_put], [read_gave]: what was read whole was sent, and had come.
      [going_last], [going_stopped], [stop_stays]: under way, generated to
      the end and given up are kept apart.  [stays_http]: no end leaves
      HTTP.

    On the function models only.  Nothing is said about whether a history is
    safe.  No axiom. *)
From Stdlib Require Import ZArith NArith List Bool Arith Lia Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec H1Ser HFOctets RResp5 RField5.
From FvHttp Require SNTarget HFTargetUri HFNegotiate Ambiguity.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct HapState.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require Import LifeHS.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput HapOptions HapRules HapReads.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdKeeps HapRelay HapRespSrc HapRespObs HccView.
From IVLife Require Import RespText NgxRespGen NgxRespText HapRespOut CloseRules NgxClose HapClose NgxJoint HapPtr.
From IVLife Require NgxPartial.
From IVLife Require Import RespCut RespEvents HccExpand HapInterim NgxInterim HccInterim HapFeed HapFeedOut HapFeedSrc HccFeed NgxLate NgxLateRun NgxLateNext.
From IVLife Require Import NgxEarly NgxFate NgxEarlyNext HccEarly HapNums NgxPlace HapWire HccWhose HccEarlyRun HccXSeen NgxOctets HccOctets HccXLook HapSpans NgxSpans.
From FvHttp Require Import XOne XOneDec XOneH1B XOneH1Ex.
From FvHttp Require XOneH1Hist XOneView.
From FvHapBridge Require HeadStop.
From IVLife Require Import HccXSafe HccConn HccTwoLook HapTaken HapReason HccClient HccTwoSeen HccTwoFirst.
From FvHttp Require Import RHop4 Response XTwo.
From FvHttp Require Sender HFExact.
From IVLife Require Import HccTwoSafe.
From FvHttp Require Import RRole HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFContext HFXRun HFXInst HFXOctets HFXProxy HFXHops XTwoEx UHfx UHfx2.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
From FvHttp Require Import HFPersist TREnds TRBook QAFrame QAPace.
From IVDelta Require Import DeltaText DeltaLife DeltaCover DeltaTexts DeltaNgx DeltaFollow DeltaUp.
From IVDelta Require DeltaLead.
From IVDelta Require Import DeltaWhose DeltaDuo DeltaDown.
From FvHttp Require QARead.
From IVDelta Require Import DeltaHop DeltaEnds DeltaBoth.
From IVLife Require Import RplyLook NgxShut RplyPlus.
From IVLife Require Import RespEvents HccClient HccInterim.

From IVDelta Require Import DeltaPast DeltaShut DeltaSide DeltaSent.
From IVLife Require Import RplyPart RplyStream.
From FvHttp Require Import HXWrite HXReply HXPledge HXGrow HXGrowFact HXGrowFrame.
From IVDelta Require Import DeltaOpen DeltaGrow DeltaFlow DeltaFlowOn.
From IVDelta Require Import DeltaJoint DeltaFlowJoint.
(** ** What an execution shows, without the values it was given with (IV992,
       IV993)

    A message is named by its number and by its places on the wire.  The
    values of HF-X (a request, a response as the grammar has it) are left
    out: a correspondence may choose them, the places it may not. *)
Definition sp : Type := nat * nat.
Definition at_us (us : list bytes) (k : nat) : nat := length (concat (firstn k us)).
Definition took_ (us : list bytes) (n : nat) : list (nat * sp) := map (fun k => (k, (at_us us k, at_us us (S k)))) (seq 0 n).
Definition txs (l : list (nat * bool * bytes)) : list bytes := map snd l.
Definition gave_ (l : list (nat * bool * bytes)) (n : nat) : list (nat * nat * bytes * bool) := map (fun p => (fst (fst (snd p)), at_us (txs l) (fst p), snd (snd p), snd (fst (snd p)))) (num (firstn n l)).
(** The requests that some octet was sent of. *)
Definition put_ (us : list bytes) (s : nat) : list (nat * nat * nat) := filter (fun x => snd (fst x) <? s) (map (fun p => (fst p, at_us us (fst p), length (snd p))) (num us)).
Definition read_ (l : list (nat * bool * bytes)) (n : nat) : list (nat * sp * bool) :=
  map (fun p => (fst (fst (snd p)), (at_us (txs l) (fst p), at_us (txs l) (S (fst p))), snd (fst (snd p)))) (num (firstn n l)).
Record hview := HView {
  v_ask : bytes; v_asked : bytes;                (* the octets of the requests: sent, and come *)
  v_rsp : bytes; v_got : bytes;                  (* of the responses *)
  v_put : list (nat * nat * nat);                (* the requests that some octet was sent of: number, place, length *)
  v_took : list (nat * sp);                      (* the requests that the server read whole *)
  v_gave : list (nat * nat * bytes * bool);      (* the responses that were generated to the end: of which request, where, the text; is it final? *)
  v_read : list (nat * sp * bool);               (* the responses that the client read whole; is it final? *)
  v_shut : bool; v_end : bool;                   (* the server closed; the client saw it *)
  v_left : bool }.                               (* an end has left HTTP on this connection *)
Definition of_take (x : HFXInst.taking) : nat * sp := (tk_num x, (tk_from x, tk_to x)).
Definition of_gen (x : HFXRun.rinst) : nat * nat * bytes * bool := (ri_group x, ri_at x, ri_text x, 200 <=? rsp_status (ri_rsp x)).
Definition of_put (x : HFXInst.qinst) : nat * nat * nat := (qi_num x, qi_at x, length (qi_text x)).
Definition of_read (x : HFXInst.reading) : nat * sp * bool := (rd_owner x, (rd_from x, rd_to x), rd_final x).
Definition shut_b (l : list xev) : bool := match s_write (snd (replay l)) with WShut => true | _ => false end.
Definition end_b (l : list xev) : bool := match HFClientConn.c_end (fst (replay l)) with EFin => true | _ => false end.
Definition left_b (l : list xev) : bool := match c_mode (fst (replay l)), s_write (snd (replay l)) with MSwitched, _ | _, WSwitched => true | _, _ => false end.
Definition view_x (g : list HFXRun.rinst) (l : list xev) : hview :=
  HView (outs ToServer l) (ins ToServer l) (outs ToClient l) (ins ToClient l) (filter (fun x => snd (fst x) <? length (outs ToServer l)) (map of_put (HFXInst.begun l))) (map of_take (takes l)) (map of_gen g) (map of_read (reads_in l)) (shut_b l) (end_b l) (left_b l).
(** Of a joint execution, up to a moment. *)
Definition down_view (J : sjoint) (k : nat) : hview := let t := part_to (sj_client J) k in view_x (igens t) (wire t).
Definition up_view (J : sjoint) (k : nat) : hview := let l := part_to (sj_origin J) k in view_x (gens l) l.

Definition itx (it : itm) : nat * bool * bytes := (i_no it, i_fin it, i_txt it).
Lemma txs_itx es : txs (map itx es) = map i_txt es. Proof. unfold txs. rewrite map_map. reflexivity. Qed.
Lemma take_view (qs : list (request * bytes)) n : n <= length qs -> map of_take (map (tk_ qs) (num (firstn n qs))) = took_ (map snd qs) n.
Proof.
  intros L. rewrite map_map. unfold took_. apply list_eq_; [rewrite !length_map, num_len, length_firstn, length_seq; lia|]. intros k v Ek. rewrite nth_error_map in Ek.
  destruct (nth_error (num (firstn n qs)) k) as [(j, q)|] eqn:Ei; [|discriminate Ek]. pose proof (nth_error_In _ _ Ei) as I. pose proof (nth_lt _ _ _ Ei) as Lk. rewrite num_len, length_firstn in Lk.
  destruct (nth_some (firstn n qs) k ltac:(rewrite length_firstn; lia)) as (q' & Eq). rewrite (num_nth _ _ _ Eq) in Ei. injection Ei as <- <-. injection Ek as <-.
  rewrite nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt k n)) by lia. reflexivity.
Qed.
Lemma num_map {A B0 : Type} (h : A -> B0) (l : list A) : num (map h l) = map (fun p => (fst p, h (snd p))) (num l).
Proof.
  apply list_eq_; [rewrite length_map, !num_len, length_map; reflexivity|]. intros k v Ek. pose proof (nth_lt _ _ _ Ek) as Lk. rewrite num_len, length_map in Lk. destruct (nth_some l k Lk) as (a & Ea).
  rewrite (num_nth _ _ _ (map_nth_error h _ _ Ea)) in Ek. injection Ek as <-. rewrite nth_error_map, (num_nth _ _ _ Ea). reflexivity.
Qed.
Definition Finals (es : list itm) : Prop := forall it, In it es -> (200 <=? rsp_status (i_rsp it)) = i_fin it.
Lemma says_finals qs es : DeltaDuo.Says qs es -> Finals es.
Proof.
  intros H it I. destruct (In_nth_error _ _ I) as (j & E). destruct (H j it E) as (_ & _ & F & _). destruct (i_fin it); [apply Nat.leb_le; exact F|]. destruct F as (F & _). apply Nat.leb_gt. unfold interim in F. apply andb_prop in F as (F & _). apply andb_prop in F as (_ & F). apply Nat.ltb_lt. exact F.
Qed.
Lemma gave_view es n : Finals es -> map of_gen (map (ri_ es) (num (firstn n es))) = gave_ (map itx es) n.
Proof.
  intros F. unfold gave_. rewrite firstn_map, num_map, !map_map. apply map_ext_in. intros (k & a) I. apply num_in in I. assert (Ia : In a es) by (rewrite <- (firstn_skipn n es); apply in_or_app; left; exact (nth_error_In _ _ I)).
  unfold of_gen, at_us. rewrite txs_itx. cbn [ri_ ri_group ri_at ri_text ri_rsp fst snd itx]. rewrite (F a Ia). reflexivity.
Qed.
Lemma num_app {A : Type} (l l' : list A) : num (l ++ l') = num l ++ combine (seq (length l) (length l')) l'.
Proof.
  unfold num. rewrite length_app, seq_app. cbn [Nat.add].
  assert (G : forall n k, combine (seq n (length l) ++ seq k (length l')) (l ++ l') = combine (seq n (length l)) l ++ combine (seq k (length l')) l') by (induction l as [|a l IH]; intros n k; [reflexivity|]; cbn [length seq combine app]; f_equal; apply IH). apply G.
Qed.
Lemma none_left {A : Type} (f : A -> bool) l : (forall x, In x l -> f x = false) -> filter f l = [].
Proof. induction l as [|x l IH]; intros H; [reflexivity|]. cbn [filter]. rewrite (H x (or_introl eq_refl)). apply IH. intros y I. exact (H y (or_intror I)). Qed.
Lemma put_view (qs : list (request * bytes)) m s : s <= at_us (map snd qs) m -> filter (fun x => snd (fst x) <? s) (map of_put (map (qi_ qs) (num (firstn m qs)))) = put_ (map snd qs) s.
Proof.
  intros L. unfold put_. rewrite num_map, !map_map. replace (num qs) with (num (firstn m qs ++ skipn m qs)) by (rewrite firstn_skipn; reflexivity). rewrite num_app, map_app, filter_app.
  match goal with |- _ = _ ++ ?z => assert (Z : z = []) end.
  { apply none_left. intros x I. apply in_map_iff in I as ((k & q) & <- & I). cbn [fst snd]. apply in_combine_l, in_seq in I as (I & I2). apply Nat.ltb_ge. rewrite length_firstn in I. destruct (Nat.le_gt_cases (length qs) m) as [Q|Q]; [rewrite skipn_all2 in I2 by exact Q; cbn in I2; rewrite length_firstn in I2; lia|].
    rewrite Nat.min_l in I by lia. pose proof (at_mono (map snd qs) m k I) as Mo. unfold at_us in *. unfold DeltaDuo.at_ in Mo. lia. }
  rewrite Z, app_nil_r. reflexivity.
Qed.
Lemma side_begun cd sd qs hd es sh ce l n : Side cd sd qs hd es sh ce l n -> exists m, HFXInst.begun l = map (qi_ qs) (num (firstn m qs)) /\ u_sent n <= at_us (map snd qs) m /\ u_sent n <= length (concat (map snd qs)).
Proof.
  assert (X : forall m, u_sent n <= DeltaDuo.U qs m -> u_sent n <= at_us (map snd qs) m /\ u_sent n <= length (concat (map snd qs))) by (intros m L; split; [exact L|]; exact (Nat.le_trans _ _ _ L (at_le (map snd qs) m))).
  destruct sh; cbn [Side].
  - intros (m & d & V & (_ & (T1 & _))). exists m. split; [exact T1|apply X; exact (v_s _ _ _ _ _ _ _ _ _ _ _ _ _ V)].
  - intros (g & b & x & y & -> & (m & d & _ & V & (_ & [T1 _ _ _ _]) & _)). exists m. split; [exact T1|apply X; exact (v_s _ _ _ _ _ _ _ _ _ _ _ _ _ V)].
Qed.
Lemma read_view es n : map of_read (map (rd_ es) (num (firstn n es))) = read_ (map itx es) n.
Proof. unfold read_. rewrite firstn_map, num_map, !map_map. apply map_ext. intros (k & a). unfold at_us. rewrite txs_itx. reflexivity. Qed.
Lemma at_us_old us v k : k <= length us -> at_us (us ++ v) k = at_us us k.
Proof. intros L. unfold at_us. rewrite firstn_app. replace (k - length us) with 0 by lia. rewrite firstn_O, app_nil_r. reflexivity. Qed.
Lemma num_low {A : Type} (l : list A) p : In p (num l) -> fst p < length l.
Proof. destruct p as (k & a). intros I. apply num_in in I. exact (nth_lt _ _ _ I). Qed.
Lemma gave_nth l n p x : p < n -> nth_error l p = Some x -> nth_error (gave_ l n) p = Some (fst (fst x), at_us (txs l) p, snd x, snd (fst x)).
Proof. intros L E. unfold gave_. rewrite nth_error_map, (num_nth (firstn n l) p x); [reflexivity|]. rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) L). exact E. Qed.
Lemma gave_from l n p y : nth_error (gave_ l n) p = Some y -> p < n /\ exists x, nth_error l p = Some x /\ y = (fst (fst x), at_us (txs l) p, snd x, snd (fst x)).
Proof.
  intros E. assert (Lp : p < n /\ p < length l) by (apply nth_lt in E; unfold gave_ in E; rewrite length_map, num_len, length_firstn in E; lia). destruct Lp as (Lp & Ll). split; [exact Lp|]. destruct (nth_some l p Ll) as (x & Ex). exists x. split; [exact Ex|]. rewrite (gave_nth l n p x Lp Ex) in E. congruence.
Qed.
Lemma took_in us n j : j < n -> In (j, (at_us us j, at_us us (S j))) (took_ us n).
Proof. intros L. unfold took_. apply in_map_iff. exists j. split; [reflexivity|]. apply in_seq. lia. Qed.
Lemma gave_old l l2 n : n <= length l -> gave_ (l ++ l2) n = gave_ l n.
Proof.
  intros L. unfold gave_, txs. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite firstn_O, app_nil_r, map_app. apply map_ext_in. intros p I. apply num_low in I. rewrite length_firstn in I. rewrite at_us_old by (rewrite length_map; lia). reflexivity.
Qed.
Lemma read_old l l2 n : n <= length l -> read_ (l ++ l2) n = read_ l n.
Proof.
  intros L. unfold read_, txs. rewrite firstn_app. replace (n - length l) with 0 by lia. rewrite firstn_O, app_nil_r, map_app. apply map_ext_in. intros p I. apply num_low in I. rewrite length_firstn in I. rewrite !at_us_old by (rewrite length_map; lia). reflexivity.
Qed.
Lemma gave_next l n x : nth_error l n = Some x -> gave_ l (S n) = gave_ l n ++ [(fst (fst x), at_us (txs l) n, snd x, snd (fst x))].
Proof. intros E. unfold gave_. rewrite (next_firstn _ _ _ E), num_snoc, map_app, length_firstn. pose proof (nth_lt _ _ _ E). rewrite Nat.min_l by lia. reflexivity. Qed.
(** *** The two ends of a run with responses under way, as the events on the
        wire have them *)
Definition Not_closed (w : HFServerConn.wmode) : Prop := w <> WShut /\ w <> WGone /\ w <> WSwitched.
Definition Alike (w w' : HFServerConn.wmode) : Prop := w = w' \/ Not_closed w /\ Not_closed w'.
Lemma alike_shut w w' : Alike w w' -> (w = WShut <-> w' = WShut).
Proof. intros [->|((A & _ & _) & (B0 & _ & _))]; [reflexivity|]. split; intros X; contradiction. Qed.
Lemma run_replay hd g c d t x : HXGrow.IRun hd g c d t x -> fst (i_two x) = fst (replay (wire t)) /\ Alike (s_write (snd (i_two x))) (s_write (snd (replay (wire t)))).
Proof.
  induction 1 as [|t x e x' R (F & W) S]; [split; [reflexivity|left; reflexivity]|]. rewrite wire_app. unfold replay. rewrite fold_left_app. fold (replay (wire t)).
  inversion S as [b x0 e0 b' G St|k s op u Bg Cm|k s op v u Cm|k s op Cm|b op Sh]; subst; cbn [i_two fst snd] in *.
  - assert (X : exists l, wire [IEv e0] = l /\ (l = [] /\ b' = b \/ exists y, l = [y] /\ b' = xapply y b)).
    { eexists. split; [reflexivity|]. destruct e0 as [y|y cl f|i h a]; cbn in St |- *.
      - right. exists y. split; [reflexivity|]. exact (proj1 (gstep_facts _ _ _ _ _ _ (proj2 St))).
      - right. eexists. split; [reflexivity|]. destruct St as ((_ & _ & Eb) & _); exact Eb.
      - left. split; [reflexivity|]. exact (proj1 St). }
    destruct X as (l & -> & [(-> & ->)|(y & -> & ->)]); [split; assumption|]. cbn [fold_left xapply fst snd]. rewrite F. split; [reflexivity|]. destruct y; cbn [sapply s_write]; try exact W; left; reflexivity.
  - split; [exact F|]. destruct Bg as [_ Bw _ _ _ _ _ _ _]. rewrite Bw in W. right. split; [cbn; destruct (op_cl op); repeat split; discriminate|]. change (wire [IStart op]) with (@nil xev). cbn [fold_left]. destruct W as [<-|(_ & W)]; [repeat split; discriminate|exact W].
  - split; [exact F|exact W].
  - split; [exact F|]. unfold fill. destruct (op_place op); exact W.
  - split; [exact F|exact W].
Qed.
(** Neither end leaves HTTP. *)
Lemma left_no l : c_mode (fst (replay l)) <> MSwitched -> s_write (snd (replay l)) <> WSwitched -> left_b l = false.
Proof. unfold left_b. destruct (c_mode (fst (replay l))), (s_write (snd (replay l))); congruence. Qed.
Lemma side_http cd sd qs hd es sh ce l n : Side cd sd qs hd es sh ce l n -> left_b l = false.
Proof.
  destruct sh; cbn [Side].
  - intros (m & d & V & (P & _)). pose proof (xrun_state _ _ _ _ P) as Eb. apply left_no; rewrite <- Eb; destruct ce; cbn; try destruct (DeltaDuo.shut es (u_rd n)); discriminate.
  - intros (g & b & x & y & -> & (m & d & -> & V & (P & _) & _)). apply pace_erase, QARead.run_std in P. pose proof (xrun_state _ _ _ _ P) as Eb. apply left_no; rewrite <- Eb; cbn; [destruct (DeltaDuo.shut es (u_rd n))|destruct (DeltaDuo.shut es (u_gen n))]; discriminate.
Qed.
Lemma grow_http hr cd sd qs hd es x u t sh ce n m d : GrowAt hr cd sd qs hd es x u t sh ce n m d -> left_b (wire t) = false.
Proof.
  intros [T _ _ _ _]. destruct T as (b & Rn & _ & E). destruct (run_replay _ _ _ _ _ _ Rn) as (F & W). cbn [i_two] in F, W.
  assert (Eb : fst b = fst (Stt qs es sh ce m d n) /\ s_write (snd b) = s_write (snd (Stt qs es sh ce m d n))) by (rewrite <- E; destruct b as [k s], x; cbn; unfold fill; try destruct (op_place op); auto).
  destruct Eb as (E1 & E2). apply left_no.
  - rewrite <- F, E1. unfold Stt. destruct sh; [destruct ce|]; cbn; destruct (DeltaDuo.shut es (u_rd n)); discriminate.
  - destruct W as [W|(_ & _ & _ & W)]; [|exact W]. rewrite <- W, E2. unfold Stt. destruct sh; cbn; [|destruct (DeltaDuo.shut es (u_gen n))]; discriminate.
Qed.
(** *** The response that is generated at the end of an execution *)
Definition gen_ev (x : gen) (e : iev) : gen :=
  match e with
  | IStart op => Open op
  | IAppend _ v => match x with Open op => Open (grown op v) | _ => x end
  | IFinish _ => Idle
  | IAbort op => Stopped op
  | IEv _ => x end.
Definition gen_of (t : list iev) : gen := fold_left gen_ev t Idle.
Lemma run_gen hd g c d t x : HXGrow.IRun hd g c d t x -> gen_of t = i_gen x.
Proof.
  induction 1 as [|t x e x' R IH S]; [reflexivity|]. unfold gen_of in *. rewrite fold_left_app, IH. inversion S; subst; reflexivity.
Qed.
(** How many were generated to the end before it, of which request it is,
    where it begins, its text so far; is it final, and was it given up? *)
Record going := Going_ { go_nth : nat; go_no : nat; go_at : nat; go_text : bytes; go_fin : bool; go_up : bool }.
Definition way_view (p : nat) (x : gen) : option going :=
  match x with Idle => None | Open op => Some (Going_ p (op_num op) (op_at op) (op_text op) (200 <=? rsp_status (op_rsp op)) false) | Stopped op => Some (Going_ p (op_num op) (op_at op) (op_text op) (200 <=? rsp_status (op_rsp op)) true) end.
Definition going_view (J : sjoint) (k : nat) : option going := let t := part_to (sj_client J) k in way_view (length (igens t)) (gen_of t).

(** ** The facts *)
(** Which connection: of the client with HAProxy, or of HAProxy with nginx. *)
Inductive conn := Front | Back.
(** Why HAProxy stopped: the connection of nginx ended before the end of the
    response; it ended, and that is where the response ends; or that of the
    client was lost. *)
Inductive stop := By_server | At_close | By_client.
Inductive ifact :=
| FSent (c : conn) (w : dir) (z : bytes)          (* these octets were taken by the kernel so far *)
| FCame (c : conn) (w : dir) (z : bytes)          (* these octets were received so far *)
| FPut (c : conn) (i a n : nat)                   (* some octet of request [i] was sent: it begins at [a] and has [n] octets *)
| FTook (c : conn) (i a e : nat)                  (* the server read request [i] whole, from [a] to [e] *)
| FGave (c : conn) (p i a : nat) (t : bytes) (fin : bool)   (* the [p]-th response was generated to its end, to request [i], for the octets from [a] on *)
| FRead (c : conn) (p i a e : nat) (fin : bool)   (* the client read the [p]-th response whole, as one to its request [i] *)
| FHttp (c : conn)                                (* so far neither end has left HTTP on this connection *)
| FShut (c : conn) | FSaw (c : conn)              (* the server closed; the client saw the end *)
| FGoing (g : going)                              (* a response of HAProxy is not generated to its end *)
| FFrom (p m rd md : nat)                         (* the [p]-th response of HAProxy is made from the [m]-th of nginx, taken up at [rd], decided on at [md] *)
| FFwd (i j : nat)                                (* request [i] of the client was forwarded as request [j] *)
| FFramed (m j a l : nat) (b : bound) (n : nat)   (* HAProxy has decided: response [m] of nginx is to request [j], it begins at [a], its head has [l] octets, and it ends so; [n] octets of its content were passed on *)
| FStop (w : stop).                               (* HAProxy no longer waits for the rest of the response at hand, or for the client *)
Inductive ViewFact (c : conn) (v : hview) : ifact -> Prop :=
| VF_ask : ViewFact c v (FSent c ToServer (v_ask v))
| VF_asked : ViewFact c v (FCame c ToServer (v_asked v))
| VF_rsp : ViewFact c v (FSent c ToClient (v_rsp v))
| VF_got : ViewFact c v (FCame c ToClient (v_got v))
| VF_put i a n : In (i, a, n) (v_put v) -> ViewFact c v (FPut c i a n)
| VF_took i a e : In (i, (a, e)) (v_took v) -> ViewFact c v (FTook c i a e)
| VF_gave p i a t fin : nth_error (v_gave v) p = Some (i, a, t, fin) -> ViewFact c v (FGave c p i a t fin)
| VF_read p i a e fin : nth_error (v_read v) p = Some (i, (a, e), fin) -> ViewFact c v (FRead c p i a e fin)
| VF_shut : v_shut v = true -> ViewFact c v (FShut c)
| VF_saw : v_end v = true -> ViewFact c v (FSaw c)
| VF_http : v_left v = false -> ViewFact c v (FHttp c).
Section GEN.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (CR : SE.copied -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Variable Expects : cst -> Prop.
Variables (Cl : policy) (B : HapOct.octs) (K0 : list Z).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x) (CRm : forall c, CR c -> SE.copied_ok c).
Hypothesis Xf : forall s s', c_rq s' = c_rq s -> c_ls s' = c_ls s -> Expects s -> Expects s'.
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (cx : HFTargetUri.inbound).
Hypothesis HS : HeadStop.HeadStops K C Kq.                                      (* IV-O411 *)
Variable rp : RProfile.
Variables (ck cd : ccfg) (sd su : scfg).
Hypotheses (P1 : c_persist cd = true) (P2 : k_persist su = true) (Lv : k_lv su = Must).
Hypotheses (Q1 : c_persist ck = true) (Q2 : k_persist sd = true) (Lw : k_lv sd = Must).

Variable hr : hrule.
Local Abbreviation TRun := (trun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation TStep := (tstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation Env2 := (Env2 K cap B qs [] cx).
Local Abbreviation later := (later K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp).
Local Abbreviation PRun := (plrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation PStp := (pstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation usteps := (under_steps K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FRun := (frun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation FStep := (fstep K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs).
Local Abbreviation hp t := (p_of K (h_s K (t_e K t))).
Local Abbreviation wrote t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation Wa := (Wrote_as K qs).
Local Abbreviation rqs := (asks_of qs).
Local Abbreviation str := (str K).
Local Abbreviation at_t s := (pl_t K (st_p K s)).
Local Abbreviation wr0 t := (length (p_out (hp t))).

Local Abbreviation nR t := (length (l_R (h_l K (t_e K t)))).
Local Abbreviation nx t := (h_n K (t_e K t)).
Local Abbreviation lr t := (l_R (h_l K (t_e K t))).
Local Abbreviation lw t := (l_W (h_l K (t_e K t))).
Local Abbreviation plus := (plus K).
Local Abbreviation wait_on := (wait_on K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs [] cx rp).
Local Abbreviation USide := (USide K qs cd su).
Local Abbreviation UFol := (UFol K qs).
Local Abbreviation Flow := (Flow K B qs ck sd hr).
Local Abbreviation SFol := (SFol K B qs).
Local Abbreviation FShown := (FShown K ck sd hr).
Local Abbreviation marks_of := (marks_of K).
Local Abbreviation begun := (begun K).

Local Abbreviation SDom := (SDom K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs cx rp).
Local Abbreviation SJRel := (SJRel K B qs ck cd sd su hr).
Local Abbreviation Decided := (Decided K).
Local Abbreviation sources := (sources K).
Local Abbreviation taken := (taken K).
Local Abbreviation fcount := (fcount K B).
Local Abbreviation wrote' t := (evs (l_W (h_l K (t_e K t)))).
Local Abbreviation made := (made K).
Local Abbreviation text s := (text K s).
(** ** The same, read from a state of the programs *)
Definition ev_tx (out : bytes) (x : RespEvents.ev) : nat * bool * bytes := (ev_no x, ev_fin x, at_place out (ev_at x)).
Definition out_items (s : str) : list (nat * bool * bytes) := map (ev_tx (p_out (hp (at_t s)))) (wrote (at_t s)).
(** The response that was all passed on when the client was lost. *)
Definition last_item (s : str) : list (nat * bool * bytes) := match st_c K s with Some c => [(no_of K s, true, the_part K (st_p K s) c)] | None => [] end.
Definition dropped (s : str) : bool := match st_c K s with Some c => begun s && whole_now c && (match st_fate K s with RplyStream.Lost => true | _ => false end) | None => false end.
Definition down_state (s : str) : hview := let n := down_count K B (at_t s) in
  HView (h_c K (t_e K (at_t s))) (had K B (h_s K (t_e K (at_t s)))) (firstn (st_out K s) (text s)) (firstn (st_got K s) (text s))
    (put_ (map ser qs) (length (h_c K (t_e K (at_t s))))) (took_ (map ser qs) (u_done n)) (gave_ (out_items s ++ last_item s) (made s + if dropped s then 1 else 0)) (read_ (out_items s) (length (c_log (t_k K (at_t s))))) (st_shut K s) (st_ceof K s) false.
Definition up_items (t : two_st K) : list (nat * bool * bytes) := map (fun te => (t_no te, t_fin te, t_txt te)) (x_e (nx t)).
Definition up_state (s : str) : hview := let t := at_t s in let n := up_count K qs t in
  HView (sent_of K (h_s K (t_e K t))) (firstn (u_in n) (concat (otexts K qs t))) (i_wire (x_i (nx t))) (p_in (hp t))
    (put_ (otexts K qs t) (length (sent_of K (h_s K (t_e K t))))) (took_ (otexts K qs t) (u_done n)) (gave_ (up_items t) (length (up_items t))) (read_ (up_items t) (nR t)) (closed_n (nx t)) (pl_eof K (st_p K s)) false.
Lemma shut_view l b : (s_write (snd (replay l)) = WShut <-> b = true) -> shut_b l = b.
Proof. unfold shut_b. intros H. destruct (s_write (snd (replay l))), b; try reflexivity; destruct H as (H1 & H2); try (specialize (H2 eq_refl); discriminate H2); specialize (H1 eq_refl); discriminate H1. Qed.
Lemma end_view l b : (HFClientConn.c_end (fst (replay l)) = EFin <-> b = true) -> end_b l = b.
Proof. unfold end_b. intros H. destruct (HFClientConn.c_end (fst (replay l))), b; try reflexivity; destruct H as (H1 & H2); try (specialize (H2 eq_refl); discriminate H2); specialize (H1 eq_refl); discriminate H1. Qed.
Lemma nums_same {A B0 X : Type} (f : A -> X) (g : B0 -> X) (l : list A) (l' : list B0) : length l = length l' -> (forall k a b, nth_error l k = Some a -> nth_error l' k = Some b -> f a = g b) -> map f l = map g l'.
Proof.
  intros L H. apply list_eq_; [rewrite !length_map; exact L|]. intros k v Ek. rewrite nth_error_map in Ek. destruct (nth_error l k) as [a|] eqn:Ea; [|discriminate Ek]. injection Ek as <-.
  destruct (nth_some l' k ltac:(pose proof (nth_lt _ _ _ Ea); lia)) as (b & Eb). rewrite (map_nth_error _ _ _ Eb). f_equal. symmetry. exact (H k a b Ea Eb).
Qed.
Theorem up_view_is h M J k : SDom h M -> SJRel h M J -> k <= M -> up_view J k = up_state (h k).
Proof.
  intros D A L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E). assert (Rp : PRun (st_p K (h k))) by (eapply RplyStream.under; exact R).
  pose proof (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as U. pose proof U as U0. assert (Us : DeltaJoint.UShown K cd su (st_p K (h k)) (part_to (sj_origin J) k)) by (eapply u_shows; eassumption).
  destruct U0 as (ps & es & Ls & Sd). pose proof (side_shows cd su ps head_size es _ _ _ _ Sd) as (_ & (_ & S3) & _ & (S6 & S7 & S8) & S9 & S10).
  assert (Fn : Finals es) by (eapply says_finals; eapply says_t; [..|eapply forgets_run; exact Rp|exact E|exact Ls]; eassumption). destruct (side_begun _ _ _ _ _ _ _ _ _ Sd) as (m0 & Bg & Lb & _).
  assert (F : DeltaDuo.Fits ps head_size es (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|eapply forgets_run; exact Rp|exact E|exact Ls]; eassumption).
  assert (Ei : map itx es = up_items (at_t (h k))) by (unfold up_items; symmetry; apply nums_same; [exact (Forall2_length (ls_item _ _ _ _ _ Ls))|]; intros j x y Ex Ey; destruct (forall2_at _ _ _ (ls_item _ _ _ _ _ Ls) j y Ey) as (te & Em & (N & Fi & T & _)); rewrite Ex in Em; injection Em as <-; unfold itx; rewrite N, Fi, T; reflexivity).
  destruct F as [_ (Fd & _) _ _ (Fg & _) _ (_ & Fr)]. destruct Us as [_ U2 U3 U4 _ _ _ _]. unfold up_view, view_x, up_state. cbv zeta. f_equal.
  - exact U4.
  - rewrite S3. unfold TT. rewrite (ls_text _ _ _ _ _ Ls). reflexivity.
  - exact U2.
  - exact U3.
  - rewrite Bg, U4. pose proof (put_view ps m0 _ Lb) as Pv. rewrite (ls_text _ _ _ _ _ Ls) in Pv. exact Pv.
  - rewrite S6, take_view by exact Fd. rewrite (ls_text _ _ _ _ _ Ls). reflexivity.
  - rewrite S7, gave_view, Ei by exact Fn. f_equal. unfold up_items. rewrite length_map. reflexivity.
  - rewrite S8, read_view, Ei. reflexivity.
  - apply shut_view. exact S9.
  - apply end_view. rewrite S10. split; [intros (_ & Q); exact Q|]. intros Q. split; [|exact Q]. apply closed_is. eapply eof_closed; eassumption.
  - exact (side_http _ _ _ _ _ _ _ _ _ Sd).
Qed.
Lemma under_way_ s c : FRun s -> st_c K s = Some c -> Cur_ok K (st_p K s) c.
Proof. intros R Ec. assert (I : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs s) by (eapply sinv; exact R). destruct I as [_ _ Icu _ _ _ _ _ _]. exact (proj1 (Icu _ Ec)). Qed.
Lemma out_is s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> map itx es = out_items s.
Proof.
  intros R E W. unfold out_items. apply nums_same; [eapply len_s; eassumption|]. intros j x y Ex Ey. destruct (forall2_fwd _ _ _ W j y Ey) as (it & Ei & (N & Fi & T & _)). rewrite Ex in Ei. injection Ei as <-. unfold itx, ev_tx. rewrite N, Fi, T. reflexivity.
Qed.
Lemma asked_front s : FRun s -> Env2 (at_t s) -> exists z, TT rqs = had K B (h_s K (t_e K (at_t s))) ++ z.
Proof.
  intros R E. assert (Rt : TRun (at_t s)) by (eapply forgets_run; eapply RplyStream.under; exact R). assert (Wr : exists z, had K B (h_s K (t_e K (at_t s))) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr). rewrite app_nil_r, xs_concat in Wr. exists z. rewrite tt_asks. symmetry. exact Wr.
Qed.
(** The part that does not depend on which message is begun. *)
Lemma view_grow s es' x u m d tr : FRun s -> Env2 (at_t s) -> FShown s tr -> GrowAt hr ck sd rqs head_size es' x u tr (st_shut K s) (st_ceof K s) (fcount s) m d ->
  view_x (igens tr) (wire tr) = HView (h_c K (t_e K (at_t s))) (had K B (h_s K (t_e K (at_t s)))) (firstn (st_out K s) (text s)) (firstn (st_got K s) (text s))
    (put_ (map ser qs) (length (h_c K (t_e K (at_t s))))) (took_ (map ser qs) (u_done (down_count K B (at_t s)))) (map of_gen (igens tr)) (read_ (map itx es') (length (c_log (t_k K (at_t s))))) (st_shut K s) (st_ceof K s) false.
Proof.
  intros R E Sh G. destruct (asked_front s R E) as (z & Az). destruct Sh as [(b & y & (Rp & _) & W1 & W2) S1 S2 S3 _]. destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ (_ & G2) _ G3 _ G5].
  assert (Fd : u_done (down_count K B (at_t s)) <= length rqs) by (exact (v_k _ _ _ _ _ _ _ _ _ _ _ _ _ (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G))).
  destruct (tr_run _ _ _ _ _ _ _ (ga_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)) as (l0 & _ & Kl). pose proof (tells_from _ _ _ _ _ _ _ _ _ _ Kl (ga_notes _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)) as (T1 & _).
  assert (Gb : HFXInst.begun (wire tr) = map (qi_ rqs) (num (firstn m rqs))) by (rewrite <- T1; apply (like_wire ev_begun tr _ u l0 Kl); intros e Q; destruct e; try discriminate Q; reflexivity).
  unfold view_x. f_equal.
  - exact S3.
  - rewrite G2. cbn [fcount cnt down_count u_in]. exact (front_is_ _ _ _ Az).
  - exact S1.
  - exact S2.
  - rewrite Gb, S3. assert (Er : map ser qs = map snd rqs) by (unfold asks_of; rewrite map_map; reflexivity). rewrite Er. apply put_view. exact (v_s _ _ _ _ _ _ _ _ _ _ _ _ _ (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)).
  - rewrite G3. cbn [fcount cnt u_done]. rewrite take_view by exact Fd. unfold asks_of. rewrite map_map. reflexivity.
  - rewrite G5. cbn [fcount cnt down_count u_rd]. apply read_view.
  - apply shut_view. rewrite <- (alike_shut _ _ (proj2 (run_replay _ _ _ _ _ _ Rp))). exact W1.
  - apply end_view. rewrite <- (proj1 (run_replay _ _ _ _ _ _ Rp)). exact W2.
  - exact (grow_http _ _ _ _ _ _ _ _ _ _ _ _ _ _ G).
Qed.
Theorem down_view_is h M J k : SDom h M -> SJRel h M J -> k <= M -> down_view J k = down_state (h k).
Proof.
  intros D A L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E).
  assert (Rt : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R). pose proof (sr_down _ _ _ _ _ _ _ _ _ _ _ A k L) as Fw. destruct Fw as (x & Fw).
  assert (Sh : FShown (h k) (part_to (sj_client J) k)) by (eapply flow_shows; eassumption). destruct Fw as (es & W & Fl). unfold down_view. set (tr := part_to (sj_client J) k) in *. set (s := h k) in *. clearbody tr s.
  pose proof (out_is s es R E W) as Oi. assert (Le : length es = length (wrote (at_t s))) by (eapply len_s; eassumption). assert (Lr : length (c_log (t_k K (at_t s))) <= length (map itx es)) by (rewrite length_map; eapply reads_low; eassumption).
  assert (Fn : Finals es) by (eapply says_finals; eapply says_d; [..|exact W]; eassumption).
  destruct (begun s) eqn:Bg.
  - destruct Fl as (c & q & r & te & Ec & Op & Fl). assert (Ok : cu_k c <= length (ngx_body (cu_m c) r) /\ cu_ka c = p_keep (hp (at_t s)) /\ the_part K (st_p K s) c = head_text (cu_ka c) (cu_h c) ++ firstn (cu_k c) (ngx_body (cu_m c) r)) by (eapply opened_k; eassumption). destruct Ok as (Lk & _ & Tp).
    assert (Lw0 : wr0 (at_t s) <= st_out K s) by (eapply is_begun; exact Bg). assert (Cb : fcount s = cnt K B (at_t s) (S (length es)) (st_out K s) (st_got K s)) by (eapply count_b; eassumption).
    assert (Md : made s = length es) by (rewrite Le; eapply started_all; [..|exact Rt|exact E|exact Lw0]; eassumption). pose proof (whole_is _ _ _ c _ q r te Op) as Wi.
    assert (Fn2 : Finals (es ++ [item es (res c r) (bdy c r)])) by (eapply says_finals; eapply says_open; [..|exact Rt|exact E|exact (co_ready _ _ _ (under_way_ s c R Ec))|exact Op|exact W]; eassumption).
    destruct Fl as [(op & U & Ob & Ft)|(Fe & Ek & -> & (m & d & G))].
    + assert (Dr : dropped s = false) by (unfold dropped; rewrite Ec, Bg, Wi; destruct Ft as [(-> & _)|(_ & _ & Lx)]; [apply andb_false_r|rewrite (proj2 (Nat.leb_gt _ _) Lx); reflexivity]).
      destruct U as (Xo & _ & _ & _ & _ & _ & _ & u & m & _ & G). rewrite (view_grow s _ x u m _ tr R E Sh G). destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ _ _ _ Q _].
      unfold down_state. cbv zeta. rewrite Dr, Nat.add_0_r, map_app, Oi. f_equal; [|rewrite <- Oi, !read_old by exact Lr; reflexivity].
      rewrite Cb in Q. cbn [cnt u_gen] in Q. apply (f_equal (map of_gen)) in Q. rewrite gave_view, !map_app, Oi in Q by exact Fn2. rewrite Md.
      assert (Lo : length es <= length (out_items s)) by (rewrite <- Oi, length_map; lia).
      match type of Q with _ = gave_ (?a ++ ?b) _ => rewrite (gave_next (a ++ b) (length es) (itx (item es (res c r) (bdy c r)))) in Q by (rewrite <- Oi, nth_error_app2 by (rewrite length_map; lia); rewrite length_map, Nat.sub_diag; reflexivity) end.
      destruct Xo as [-> | ->]; cbn [HXGrow.under map] in Q; apply app_inj_tail in Q as (Q & _); rewrite Q, !gave_old by exact Lo; reflexivity.
    + assert (Dr : dropped s = true) by (unfold dropped; rewrite Ec, Bg, Wi, Ek, Nat.leb_refl, Fe; reflexivity).
      rewrite (view_grow s _ Idle [] m d tr R E Sh G). destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ _ _ _ Q _]. cbn [HXGrow.under map] in Q. rewrite app_nil_r in Q. rewrite Q, gave_view by exact Fn2.
      assert (La : map itx (es ++ [item es (res c r) (bdy c r)]) = out_items s ++ last_item s).
      { rewrite map_app, Oi. f_equal. unfold last_item. rewrite Ec, Tp, Ek. unfold bdy. rewrite firstn_all. cbn [map itx item i_no i_fin i_txt res resp_of rs_head]. assert (Fw0 : DeltaDuo.fins es (length es) = length (finals (wrote (at_t s)))) by (eapply fins_wrote; eassumption). unfold no_of. rewrite <- Fw0. reflexivity. }
      unfold down_state. cbv zeta. rewrite Dr, La, <- Oi. f_equal; [unfold DeltaFlow.fcount; rewrite Bg; reflexivity|]. apply read_old. exact Lr.
  - destruct Fl as (-> & (m & d & G)). rewrite (view_grow s _ Idle [] m d tr R E Sh G). destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ _ _ _ Q _]. cbn [HXGrow.under map] in Q. rewrite app_nil_r in Q. rewrite Q, gave_view by exact Fn.
    assert (Dr : dropped s = false) by (unfold dropped; rewrite Bg; destruct (st_c K s); reflexivity). unfold down_state. cbv zeta. rewrite Dr, Oi. unfold DeltaFlow.fcount. rewrite Bg. cbn [cnt u_gen]. rewrite Nat.add_0_r, gave_old; [reflexivity|].
    unfold out_items. rewrite length_map. apply started_le.
Qed.
Lemma all_out_ s es : FRun s -> Env2 (at_t s) -> Wa (at_t s) es -> RR es = p_out (hp (at_t s)).
Proof. intros R E W. eapply all_out; eassumption. Qed.
Definition going_state (s : str) : option going :=
  match st_c K s with
  | Some c => if begun s && negb (dropped s) then Some (Going_ (made s) (no_of K s) (wr0 (at_t s)) (the_part K (st_p K s) c) true (match st_fate K s with RplyStream.Runs => false | _ => true end)) else None
  | None => None end.
Theorem going_view_is h M J k : SDom h M -> SJRel h M J -> k <= M -> going_view J k = going_state (h k).
Proof.
  intros D A L. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E).
  assert (Rt : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R). pose proof (sr_down _ _ _ _ _ _ _ _ _ _ _ A k L) as Fw. destruct Fw as (x & Fw).
  destruct Fw as (es & W & Fl). unfold going_view. set (tr := part_to (sj_client J) k) in *. set (s := h k) in *. clearbody tr s.
  assert (Gn : forall es' u m d, GrowAt hr ck sd rqs head_size es' x u tr (st_shut K s) (st_ceof K s) (fcount s) m d -> length (igens tr) + length (HXGrow.under x) = u_gen (fcount s)).
  { intros es' u m d G. destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [_ _ _ _ Q _]. apply (f_equal (@length _)) in Q. rewrite length_app, !length_map, num_len, length_firstn, Nat.min_l in Q by exact (v_g _ _ _ _ _ _ _ _ _ _ _ _ _ (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G)). exact Q. }
  assert (Gx : forall es' u m d, GrowAt hr ck sd rqs head_size es' x u tr (st_shut K s) (st_ceof K s) (fcount s) m d -> gen_of tr = x).
  { intros es' u m d G. destruct (grow_shows _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as [(b & (Rn & _) & _) _ _ _ _ _]. exact (run_gen _ _ _ _ _ _ Rn). }
  destruct (begun s) eqn:Bg.
  - destruct Fl as (c & q & r & te & Ec & Op & Fl). assert (Ok : cu_k c <= length (ngx_body (cu_m c) r) /\ cu_ka c = p_keep (hp (at_t s)) /\ the_part K (st_p K s) c = head_text (cu_ka c) (cu_h c) ++ firstn (cu_k c) (ngx_body (cu_m c) r)) by (eapply opened_k; eassumption). destruct Ok as (Lk & _ & Tp).
    pose proof (whole_is _ _ _ c _ q r te Op) as Wi. pose proof (all_out_ s es R E W) as Ao. assert (Fw0 : DeltaDuo.fins es (length es) = length (finals (wrote (at_t s)))) by (eapply fins_wrote; eassumption).
    unfold going_state, dropped. rewrite Ec, Bg, Wi. destruct Fl as [(op & U & Ob & Ft)|(Fe & Ek & -> & (m & d & G))].
    + destruct U as (Xo & [O1 _ O3 O4 O5 _ _] & _ & _ & _ & _ & _ & u & m & _ & G). rewrite (Gx _ _ _ _ G). pose proof (Gn _ _ _ _ G) as Lg. unfold DeltaFlow.fcount in Lg. rewrite Bg in Lg. cbn [cnt u_gen] in Lg.
      assert (Fi : (200 <=? rsp_status (op_rsp op)) = true) by (rewrite O4; apply Nat.leb_le; exact (proj1 (no_code _ (od_ok _ _ _ _ _ _ _ _ _ Op)))).
      assert (Ve : (op_num op, op_at op, op_text op) = (no_of K s, wr0 (at_t s), the_part K (st_p K s) c)).
      { unfold op_text, no_of. rewrite O1, O3, O5, Ob, Tp, Ao, <- Fw0. reflexivity. }
      assert (Lm : length (igens tr) = made s) by (destruct Xo as [-> | ->]; cbn [HXGrow.under length] in Lg; lia).
      destruct Ft as [(-> & ->)|(Nf & -> & Lx)]; cbn [way_view]; rewrite Fi, Lm; injection Ve as -> -> ->; [rewrite andb_false_r; reflexivity|]. rewrite (proj2 (Nat.leb_gt _ _) Lx). cbn [andb negb]. destruct (st_fate K s); [congruence|reflexivity..].
    + rewrite (Gx _ _ _ _ G), Ek, Nat.leb_refl, Fe. reflexivity.
  - destruct Fl as (-> & (m & d & G)). rewrite (Gx _ _ _ _ G). unfold going_state. rewrite Bg. destruct (st_c K s); reflexivity.
Qed.

(** ** The facts (IV992 to IV995, IV997)

    [FactAt h J k f]: at the moment [k], [f] can be seen.  What is on a
    connection is taken from the execution [J] of that moment; which
    request was forwarded as which message, and what HAProxy has decided
    about a response, are in no execution and are taken from the history. *)
Local Abbreviation fwd s i j := (HccWhose.Forwarded K qs (gof K (t_e K (at_t s))) (t_n K (at_t s)) i j).
Definition stop_of (f : RplyStream.fate) : option stop := match f with RplyStream.Runs => None | RplyStream.Cut => Some By_server | RplyStream.Ended => Some At_close | RplyStream.Lost => Some By_client end.
Inductive FactAt (h : nat -> str) (J : sjoint) (k : nat) : ifact -> Prop :=
| FA_view c f : ViewFact c (match c with Front => down_view J k | Back => up_view J k end) f -> FactAt h J k f
| FA_going g : going_view J k = Some g -> FactAt h J k (FGoing g)
| FA_from p c : nth_error (sj_causes J) p = Some c -> ca_made c <= k -> FactAt h J k (FFrom p (ca_src c) (ca_read c) (ca_made c))
| FA_fwd i j : fwd (h k) i j -> FactAt h J k (FFwd i j)
| FA_framed c : st_c K (h k) = Some c -> FactAt h J k (FFramed (nR (at_t (h k))) (now_up (hp (at_t (h k)))) (p_pos (hp (at_t (h k)))) (oh_len (cu_h c)) (oh_bound (cu_h c)) (cu_k c))
| FA_stop w : stop_of (st_fate K (h k)) = Some w -> FactAt h J k (FStop w).

(** *** They do not depend on the execution that was chosen (IV998) *)
Theorem views_free h M J1 J2 k : SDom h M -> SJRel h M J1 -> SJRel h M J2 -> k <= M ->
  down_view J1 k = down_view J2 k /\ up_view J1 k = up_view J2 k /\ going_view J1 k = going_view J2 k /\ sj_causes J1 = sj_causes J2.
Proof.
  intros D A1 A2 L. repeat split.
  - rewrite (down_view_is h M J1 k D A1 L), (down_view_is h M J2 k D A2 L). reflexivity.
  - rewrite (up_view_is h M J1 k D A1 L), (up_view_is h M J2 k D A2 L). reflexivity.
  - rewrite (going_view_is h M J1 k D A1 L), (going_view_is h M J2 k D A2 L). reflexivity.
  - eapply scauses_same; eassumption.
Qed.
Lemma fact_same h J1 J2 k f : down_view J1 k = down_view J2 k -> up_view J1 k = up_view J2 k -> going_view J1 k = going_view J2 k ->
  (forall p c, ca_made c <= k -> nth_error (sj_causes J1) p = Some c -> nth_error (sj_causes J2) p = Some c) -> FactAt h J1 k f -> FactAt h J2 k f.
Proof.
  intros E1 E2 E3 E4 [c g Vf|g G|p c Ec Lc|i j F|c Ec|w Ew].
  - apply (FA_view _ _ _ c). destruct c; [rewrite <- E1|rewrite <- E2]; exact Vf.
  - apply FA_going. rewrite <- E3. exact G.
  - apply FA_from; auto.
  - apply FA_fwd. exact F.
  - apply FA_framed. exact Ec.
  - apply FA_stop. exact Ew.
Qed.
Theorem facts_free h M J1 J2 k f : SDom h M -> SJRel h M J1 -> SJRel h M J2 -> k <= M -> FactAt h J1 k f <-> FactAt h J2 k f.
Proof.
  intros D A1 A2 L. destruct (views_free h M J1 J2 k D A1 A2 L) as (E1 & E2 & E3 & E4). split; apply fact_same; auto; intros p c _; rewrite E4; auto.
Qed.

(** *** They stay as the history goes on (IV998) *)
Lemma view_kept J J' k : k < length (sj_client J) -> k < length (sj_origin J) -> SExtends J J' -> down_view J' k = down_view J k /\ up_view J' k = up_view J k /\ going_view J' k = going_view J k.
Proof. intros L1 L2 (x & y & c & E1 & E2 & _). unfold down_view, up_view, going_view. rewrite E1, E2, !part_old by assumption. auto. Qed.
Theorem facts_kept h M J h' M' J' k f : SDom h M -> SJRel h M J -> SDom h' M' -> SJRel h' M' J' -> Same_hist K h h' M -> M <= M' -> SExtends J J' -> k <= M -> FactAt h' J' k f <-> FactAt h J k f.
Proof.
  intros D A D' A' Sp Lm X L. destruct (sr_len _ _ _ _ _ _ _ _ _ _ _ A) as (L1 & L2). destruct (view_kept J J' k ltac:(lia) ltac:(lia) X) as (E1 & E2 & E3). pose proof (Sp k L) as Ek. destruct X as (x & y & z & _ & _ & E4).
  assert (Cs : forall p c, ca_made c <= k -> nth_error (sj_causes J') p = Some c <-> nth_error (sj_causes J) p = Some c).
  { intros p c Lc. rewrite E4. split; [|intros Ec; rewrite nth_error_app1 by exact (nth_lt _ _ _ Ec); exact Ec]. intros Ec.
    destruct (Nat.lt_ge_cases p (length (sj_causes J))) as [Lp|Lp]; [rewrite nth_error_app1 in Ec by exact Lp; exact Ec|exfalso]. rewrite <- E4 in Ec. destruct (sr_cause _ _ _ _ _ _ _ _ _ _ _ A' p c Ec) as (B1 & _). rewrite Sp in B1 by lia. pose proof (nth_lt _ _ _ B1) as Lq.
    rewrite (sr_all _ _ _ _ _ _ _ _ _ _ _ A) in Lp. assert (Ll : length (sources (h (ca_made c))) <= length (sources (h M))) by (eapply src_len; [exact D|lia]). lia. }
  assert (G : FactAt h' J' k f <-> FactAt h J' k f).
  { split; intros [c g Vf|g G|p c Ec Lc|i j F|c Ec|w Ew]; try (econstructor; eassumption); try (rewrite Ek in *; econstructor; eassumption); try (rewrite <- Ek in *; econstructor; eassumption). }
  rewrite G. split; apply fact_same; auto; intros p c Lc; apply (Cs p c Lc).
Qed.
Local Abbreviation E t := (x_e (nx t)).
(** Whose response is under way: its request was forwarded as the message
    that it answers. *)
Theorem open_fwd t a m h : TRun t -> Env2 t -> Ready K t a m -> opens m (waits (hp t)) = Some h -> exists te, nth_error (x_e (nx t)) (nR t) = Some te /\ t_fin te = true /\ t_no te = now_up (hp t) /\
  HccWhose.Forwarded K qs (gof K (t_e K t)) (t_n K t) (length (finals (wrote t))) (t_no te).
Proof.
  intros Rn En [U1 (st & U2 & U2') U3 (U4 & U5 & U6) (rq & U7) U8] Oh.
  assert (Rr : egrun K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 (t_e K t)) by (eapply t_run; exact Rn).
  pose proof (e2_env _ _ _ _ _ _ _ En) as Ev.
  assert (Pt : exists aa n, Parts K Kq C kf cap B qs (t_e K t) aa n) by (eapply parts; eassumption). destruct Pt as (aa & n1 & Pa). pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rn) as Nl.
  assert (Mt : l_R (h_l K (t_e K t)) = firstn (length (l_R (h_l K (t_e K t)))) (NgxInterim.put 0 (E t)) /\ forall m0 r, nth_error (l_R (h_l K (t_e K t))) m0 = Some r -> exists te, nth_error (E t) m0 = Some te /\ ev_no r = t_no te /\ ev_fin r = t_fin te /\ at_place (p_in (hp t)) (ev_at r) = t_txt te) by (eapply matches; eassumption).
  destruct Mt as (Mt & _). destruct (read_places _ _ _ _ _ _ _ _ Nl) as (Rp & Lp & CoR & CoW & _). destruct (owned _ _ _ _ _ _ _ _ Nl) as (Pp & _). fold (hp t) in Rp, Lp, Pp.
  assert (El : elog Q.conf_default V Call Disp PCall KR IR BR CR K0 Expects (x_i (h_n K (t_e K t))) (E t)) by (exact (eo_ngx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rr)))).
  destruct (early_octets _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El) as (z3 & W3).
  destruct (eo_wire _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Rr))) as (zw & W6). cbn [gof g_s g_n] in W6. fold (hp t) in W6.
  set (k := nR t) in *.
  assert (Ps : p_pos (hp t) = length (NgxInterim.texts (firstn k (E t)))) by (rewrite NgxInterim.put_firstn in Mt; rewrite Mt in Rp; exact (put_end _ _ Rp)).
  assert (Wt : waits (hp t) ++ zw ++ z3 = NgxInterim.texts (skipn k (E t))).
  { assert (X : skipn (p_pos (hp t)) (NgxInterim.texts (E t)) = waits (hp t) ++ zw ++ z3) by (rewrite W3, W6, <- app_assoc; unfold waits; apply skipn_less; exact Lp). rewrite <- X, Ps. rewrite <- (firstn_skipn k (E t)) at 2. rewrite NgxInterim.texts_app, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (opens_more _ _ _ (zw ++ z3) Oh) as (Oh0 & Lh & Ct). assert (Oh' : opens m (NgxInterim.texts (skipn k (E t))) = Some h) by (rewrite <- Wt; exact Oh0). clear Oh0.
  destruct (nth_error (E t) k) as [te|] eqn:Ek.
  2:{ exfalso. rewrite (skipn_all2 (E t)) in Oh' by (apply nth_error_None; exact Ek). destruct (opens_more _ _ _ [] Oh') as (_ & X & _). cbn in X. lia. }
  set (rest := NgxInterim.texts (skipn (S k) (E t))). assert (Tw : NgxInterim.texts (skipn k (E t)) = t_txt te ++ rest) by (rewrite (skipn_at _ _ _ Ek); reflexivity). rewrite Tw in Oh', Wt.
  destruct (t_fin te) eqn:Ft.
  2:{ exfalso. rewrite (hundreds V Call Disp PCall KR IR BR CR K0 Expects BRm BRi CRm Xf _ _ k te El Ek Ft), no_early in Oh'. discriminate Oh'. }
  (* the message *)
  unfold reading in U1. rewrite U2, U3 in U1. destruct (p_res (hp t)) eqn:Rs; [discriminate U1|]. injection U1 as Um.
  destruct (pt_back _ _ _ _ _ _ Pp a U3) as (_ & Ab & Nr). rewrite Rs in Nr. pose proof (pt_st _ _ _ _ _ _ Pp st U2) as Es. destruct (pt_front _ _ _ _ _ _ Pp a U4) as (_ & _ & _ & Nw). rewrite U5 in Nw.
  assert (Tn : t_no te = now_up (hp t)).
  { rewrite (early_counted _ _ _ _ _ _ _ _ _ _ _ BRm BRi CRm Xf _ _ El k te Ek), <- Nr. unfold finals. rewrite Mt, NgxInterim.put_firstn. generalize (firstn k (E t)) 0. induction l as [|x l IH]; intros b; [reflexivity|]. unfold NgxInterim.tfin in *. cbn [NgxInterim.put filter ev_fin]. destruct (t_fin x); cbn [length]; rewrite <- (IH (b + length (t_txt x))); reflexivity. }
  assert (Tx : exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (HapBack.s_h st)) r /\ bytes_eqb (meth_of (HapBack.s_h st)) s_CONNECT = false).
  { assert (A : if t_fin te then exists r, nresp_ok r /\ t_txt te = ngx_text (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) r /\ bytes_eqb (meth_of (snd (HapBack.s_p st, HapBack.s_h st))) s_CONNECT = false else t_txt te = s100) by (eapply ans_text; try eassumption; rewrite Tn; exact Es). rewrite Ft in A. exact A. }
  rewrite Um in Tx. destruct Tx as (r & Ok & Et & Nc). rewrite Et in Oh', Wt.
  (* the client's request *)
  pose proof (pt_msgs _ _ _ _ _ _ Pp _ _ Es) as (i & Ei & (w0 & Ew & So)). pose proof Ei as Ei0. rewrite Ab in Ei. injection Ei as Ei. cbn [snd] in So. destruct (so_some K w0 _ So) as (lin & Hl & Cs).
  destruct (en_scene _ _ _ _ _ _ _ Ev) as [S1 S2 S3 S4 S5 S6 S7 S8 S9].
  assert (Wr : exists z, had K B (h_s K (t_e K t)) ++ z = xs (map ser qs) ++ xs []) by (eapply t_wr; eassumption). destruct Wr as (z & Wr).
  assert (Sl : slog K (HapDemuxSem.quiet_stages K Kq C) kf cap (HapMany.begin K (HapDemuxSem.quiet_stages K Kq C) false B) (h_s K (t_e K t)) (h_l K (t_e K t))) by (eapply t_slog; eassumption).
  destruct (wire_texts K Kok Kq C kf OK QOK IO HR cap Hcap qs B _ _ z _ S1 S2 Sl Wr S4 S5 S6 _ Nl S7) as (aa' & _ & _ & Each).
  destruct (Each _ _ Es) as (i' & q & o & a' & Ei' & Eq & Eo & _ & [Co (c0 & Ro) Me0 _]). pose proof Me0 as Me. rewrite Ab in Ei'. injection Ei' as Ei'. rewrite (HapForward.fc_method _ _ Co) in Me. cbn [snd] in Me. rewrite Um in Me.
  assert (Ni : i = length (finals (wrote t))) by congruence. assert (Ni' : i' = i) by congruence. rewrite Ni' in Eq, Ei'.
  exists te. split; [reflexivity|]. split; [exact Ft|]. split; [exact Tn|]. rewrite Tn, <- Ni. split; [exact Ei0|]. exists q, (HapBack.s_p st, HapBack.s_h st), a'. split; [exact Eq|]. split; [exact Es|]. split; [exists w0; auto|]. split; [exact Co|]. split; [exact Me0|]. exists o, c0. split; [exact Eo|exact Ro].
Qed.

(** *** Whose response it is, at both places (IV994)

    For each response of HAProxy with a cause, whole or under way: the
    message of nginx that it is made from, the number [j] of the request that
    nginx made it for, and the number [i] of the client's request that was
    forwarded as [j]. *)
Theorem from_linked h M J k p c : SDom h M -> SJRel h M J -> k <= M -> nth_error (sj_causes J) p = Some c -> ca_made c <= k -> exists te i,
  nth_error (x_e (nx (at_t (h k)))) (ca_src c) = Some te /\ fwd (h k) i (t_no te) /\
  ((exists x, nth_error (lw (at_t (h k))) p = Some (x, Some (ca_src c)) /\ ev_no x = i /\ ev_fin x = t_fin te) \/
   (exists cu, st_c K (h k) = Some cu /\ p = length (lw (at_t (h k))) /\ ca_src c = nR (at_t (h k)) /\ i = no_of K (h k) /\ t_fin te = true /\ t_no te = now_up (hp (at_t (h k))))).
Proof.
  intros D A L Ec Lc. assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0).
  assert (Rt : TRun (at_t (h k))) by (eapply forgets_run; eapply RplyStream.under; exact R).
  destruct (sr_cause _ _ _ _ _ _ _ _ _ _ _ A p c Ec) as (B1 & _). assert (So : (exists y, sources (h k) = sources (h (ca_made c)) ++ y) /\ taken (h (ca_made c)) <= taken (h k)) by (eapply src_on; [exact D|lia]). destruct So as ((y & Ey) & _).
  assert (Es : nth_error (sources (h k)) p = Some (Some (ca_src c))) by (rewrite Ey, nth_error_app1 by exact (nth_lt _ _ _ B1); exact B1). unfold DeltaFlowJoint.sources in Es.
  destruct (Nat.lt_ge_cases p (length (lw (at_t (h k))))) as [Lp|Lp].
  - rewrite nth_error_app1 in Es by (rewrite length_map; exact Lp). destruct (nth_some _ _ Lp) as ((x, o) & Ex). rewrite (map_nth_error _ _ _ Ex) in Es. cbn [snd] in Es. injection Es as ->.
    destruct (early_order _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (DeltaTexts.t_run K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt)) as (Od & _). pose proof (t_nlog K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 qs rp _ Rt) as Nl.
    destruct (HccWhose.whose K Kok Kq C kf cap OK QOK IO HR Hcap IR BR CR on V Call Disp PCall KR Expects B K0 IRm BRm BRi CRm Xf CS qs [] (gof K (t_e K (at_t (h k)))) (t_n K (at_t (h k))) p x (ca_src c) Od Nl (en_scene _ _ _ _ _ _ _ (e2_env _ _ _ _ _ _ _ E0)) Ex) as (n & Fw & (te & Em & Nk & _) & (_ & te' & r & Em' & _ & Fi & _)).
    rewrite Em in Em'. injection Em' as <-. exists te, (ev_no x). split; [exact Em|]. split; [rewrite Nk; exact Fw|]. left. exists x. auto.
  - rewrite nth_error_app2, length_map in Es by (rewrite length_map; exact Lp). destruct (st_c K (h k)) as [cu|] eqn:Ecu; [|apply nth_lt in Es; cbn in Es; lia]. match type of Es with nth_error _ ?q = _ => destruct q as [|z] eqn:Ez end; [|apply nth_lt in Es; cbn in Es; lia]. cbn in Es. injection Es as Es.
    assert (I : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs (h k)) by (eapply sinv; exact R). destruct I as [_ _ Icu _ _ _ _ _ _]. destruct (Icu _ Ecu) as ([Rd Op _ _ _ _] & _). destruct (open_fwd _ _ _ _ Rt E0 Rd Op) as (te & Em & Ft & Nu & Fw).
    exists te, (no_of K (h k)). rewrite <- Es. split; [exact Em|]. split; [exact Fw|]. right. exists cu. split; [reflexivity|]. split; [apply Nat.le_antisymm; [apply Nat.sub_0_le; exact Ez|exact Lp]|]. auto.
Qed.

(** The same, said of the facts alone.  Of a response that is not seen in
    the execution to the client yet, there is the cause and no more. *)
Theorem facts_linked h M J k p m rd md : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FFrom p m rd md) -> exists i j a' t' fin,
  FactAt h J k (FGave Back m j a' t' fin) /\ FactAt h J k (FFwd i j) /\
  ((exists a t, FactAt h J k (FGave Front p i a t fin)) \/ (exists g, FactAt h J k (FGoing g) /\ go_nth g = p /\ go_no g = i /\ go_fin g = fin) \/
   made (h k) + (if begun (h k) then 1 else 0) <= p).
Proof.
  intros D A L F. inversion F as [c0 f V0| |p0 c Ec Lc E1| | |]; subst; [inversion V0|]. destruct (from_linked h M J k p c D A L Ec Lc) as (te & i & Em & Fw & Cs).
  assert (Dl : FRun (h k) /\ Env2 (at_t (h k))) by (split; [eapply sdom_run|eapply sdom_env]; eassumption). destruct Dl as (R & E0).
  assert (Up : exists a', FactAt h J k (FGave Back (ca_src c) (t_no te) a' (t_txt te) (t_fin te))).
  { eexists. apply (FA_view _ _ _ Back). rewrite (up_view_is h M J k D A L). apply VF_gave. cbn [up_state v_gave]. unfold up_state. cbn [v_gave]. rewrite (gave_nth (up_items (at_t (h k))) _ (ca_src c) (t_no te, t_fin te, t_txt te)).
    - reflexivity.
    - unfold up_items. rewrite length_map. exact (nth_lt _ _ _ Em).
    - unfold up_items. exact (map_nth_error _ _ _ Em). }
  destruct Up as (a' & Up). exists i, (t_no te), a', (t_txt te), (t_fin te). split; [exact Up|]. split; [apply FA_fwd; exact Fw|].
  assert (Vd : down_view J k = down_state (h k)) by exact (down_view_is h M J k D A L).
  destruct Cs as [(x & Ex & Nx & Fx)|(cu & Ecu & Ep & _ & Ei & Ft & _)].
  - destruct (Nat.lt_ge_cases p (made (h k))) as [Lp|Lp].
    + left. assert (Ex' : nth_error (wrote' (at_t (h k))) p = Some x) by exact (map_nth_error fst _ _ Ex). eexists _, _. apply (FA_view _ _ _ Front). rewrite Vd. apply VF_gave. unfold down_state. cbn [v_gave].
      rewrite (gave_nth (out_items (h k) ++ last_item (h k)) _ p (ev_tx (p_out (hp (at_t (h k)))) x)).
      * unfold ev_tx. cbn [fst snd]. rewrite Nx, Fx. reflexivity.
      * lia.
      * apply nth_old. unfold out_items. exact (map_nth_error _ _ _ Ex').
    + right. right. destruct (begun (h k)) eqn:Bg; [|lia]. exfalso. assert (Q : made (h k) = length (wrote' (at_t (h k)))) by (eapply started_all; [..|eapply forgets_run; eapply RplyStream.under; exact R|exact E0|eapply is_begun; exact Bg]; eassumption).
      pose proof (nth_lt _ _ _ (map_nth_error fst _ _ Ex)) as Lx. unfold evs in Q. lia.
  - destruct (begun (h k)) eqn:Bg.
    + assert (Md : made (h k) = p) by (rewrite Ep; transitivity (length (wrote' (at_t (h k)))); [eapply started_all; [..|eapply forgets_run; eapply RplyStream.under; exact R|exact E0|eapply is_begun; exact Bg]; eassumption|unfold evs; apply length_map]).
      destruct (dropped (h k)) eqn:Dr.
      * left. eexists _, _. apply (FA_view _ _ _ Front). rewrite Vd. apply VF_gave. unfold down_state. cbn [v_gave]. rewrite Dr. rewrite (gave_nth (out_items (h k) ++ last_item (h k)) _ p (no_of K (h k), true, the_part K (st_p K (h k)) cu)).
        -- cbn [fst snd]. rewrite Ei, Ft. reflexivity.
        -- lia.
        -- assert (Lo : length (out_items (h k)) = p) by (unfold out_items; rewrite Ep, length_map; unfold evs; apply length_map). rewrite nth_error_app2 by lia. rewrite Lo, Nat.sub_diag. unfold last_item. rewrite Ecu. reflexivity.
      * right. left. eexists. split; [apply FA_going; rewrite (going_view_is h M J k D A L); unfold going_state; rewrite Ecu, Bg, Dr; reflexivity|]. cbn [go_nth go_no go_fin]. auto.
    + right. right. rewrite Ep, Nat.add_0_r. assert (Lw1 : length (wrote' (at_t (h k))) = length (lw (at_t (h k)))) by (unfold evs; apply length_map). refine (Nat.le_trans _ _ _ (started_le (wrote' (at_t (h k))) (st_out K (h k))) _). exact (Nat.eq_le_incl _ _ Lw1).
Qed.

(** *** What does depend on the execution that was chosen

    A request may be begun, as an event of the client, before any octet of
    it is sent.  The history does not say whether it is: for the first
    moment there is an execution without it and one with it.  So the facts
    have a request only from its first octet on ([v_put]). *)
Lemma dom_parts_ h M k : SDom h M -> k <= M -> FRun (h k) /\ Env2 (at_t (h k)) /\ TRun (at_t (h k)).
Proof. intros D L. assert (R : FRun (h k)) by (eapply sdom_run; eassumption). split; [exact R|]. split; [eapply sdom_env; eassumption|]. eapply forgets_run. eapply RplyStream.under. exact R. Qed.
Lemma start_more es t ce n m d q : DeltaDuo.Says rqs es -> GrowAt hr ck sd rqs head_size es Idle [] t false ce n m d -> DeltaDuo.Asks sd rqs head_size -> u_sent n = DeltaDuo.U rqs m -> nth_error rqs m = Some q -> DeltaDuo.shut es (u_rd n) = false ->
  exists l, GrowAt hr ck sd rqs head_size es Idle [] (t ++ map IEv l) false ce n (S m) d.
Proof.
  intros He A Hq Es Eq Sh. destruct (grown_run _ _ _ _ _ _ _ _ _ _ _ _ _ A) as (g & l & R & Kl & Eg & G). pose proof (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ A) as Iv. rewrite Es in Iv. unfold Stt in *. rewrite Es in G.
  destruct (mv_start ck sd rqs head_size es Q1 Hq He _ _ _ _ _ _ _ _ _ _ _ _ _ G Iv Eq Sh) as (g1 & G1 & I1). rewrite <- Es in G1, I1.
  eapply (grow_by hr ck sd rqs head_size es Idle [] t ce n m d g l g1 _ (S m) d n); [exact A|exact R|exact Kl|exact Eg|reflexivity|exact G1|exact I1|left; reflexivity].
Qed.
Theorem start_choice h M J k q : SDom h M -> SJRel h M J -> begun (h M) = false -> st_shut K (h M) = false -> (forall es, Wa (at_t (h M)) es -> DeltaDuo.shut es (length (c_log (t_k K (at_t (h M))))) = false) ->
  length (HFXInst.begun (wire (part_to (sj_client J) M))) = k -> nth_error qs k = Some q -> length (h_c K (t_e K (at_t (h M)))) = at_us (map ser qs) k ->
  exists J', SJRel h M J' /\ sj_origin J' = sj_origin J /\ sj_causes J' = sj_causes J /\ length (HFXInst.begun (wire (part_to (sj_client J') M))) = S k.
Proof.
  intros D A Bg Sh Ns Lk Eq Es. destruct (dom_parts_ h M M D (le_n _)) as (R & E & Rt). destruct A as [(A1 & A1') A2 A3 (d0 & A4 & A4') A5 A6 A7]. destruct (A2 M (le_n _)) as (x & es & W & Fl). rewrite Bg in Fl. destruct Fl as (-> & (m & d & G)). rewrite Sh in G.
  assert (Hq : DeltaDuo.Asks sd rqs head_size) by (eapply asks_d; exact E). assert (He : DeltaDuo.Says rqs es) by (eapply says_d; [..|exact W]; eassumption).
  assert (Cm : forall t n m d ce, GrowAt hr ck sd rqs head_size es Idle [] t false ce n m d -> length (HFXInst.begun (wire t)) = m).
  { intros t n m' d' ce G0. destruct (tr_run _ _ _ _ _ _ _ (ga_state _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0)) as (l0 & _ & Kl). pose proof (tells_from _ _ _ _ _ _ _ _ _ _ Kl (ga_notes _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0)) as (T1 & _).
    assert (Gb : HFXInst.begun (wire t) = map (qi_ rqs) (num (firstn m' rqs))) by (rewrite <- T1; apply (like_wire ev_begun t _ [] l0 Kl); intros e Q; destruct e; try discriminate Q; reflexivity).
    rewrite Gb, length_map, num_len, length_firstn, Nat.min_l; [reflexivity|exact (v_m _ _ _ _ _ _ _ _ _ _ _ _ _ (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G0))]. }
  rewrite (Cm _ _ _ _ _ G) in Lk. subst m. assert (Er : map ser qs = map snd rqs) by (unfold asks_of; rewrite map_map; reflexivity).
  destruct (start_more es _ _ _ k d (q, ser q) He G Hq) as (l & G').
  { cbn [fcount cnt down_count u_sent]. unfold DeltaFlow.fcount. cbn [cnt down_count u_sent]. rewrite Es, Er. reflexivity. }
  { unfold asks_of. exact (map_nth_error (fun q => (q, ser q)) _ _ Eq). }
  { exact (Ns es W). }
  destruct (@exists_last _ (sj_client J)) as (cl & e & Ec); [intros Q; rewrite Q in A1; discriminate A1|]. assert (Lc : length cl = M) by (rewrite Ec, length_app in A1; cbn in A1; lia).
  assert (Pm : part_to (cl ++ [e ++ map IEv l]) M = part_to (sj_client J) M ++ map IEv l) by (rewrite Ec; unfold part_to; rewrite !firstn_all2 by (rewrite length_app; cbn; lia); rewrite !concat_app; cbn; rewrite !app_nil_r, app_assoc; reflexivity).
  assert (Pl : forall i, i < M -> part_to (cl ++ [e ++ map IEv l]) i = part_to (sj_client J) i) by (intros i Li; rewrite Ec, (part_old cap cl [e] i), (part_old cap cl [e ++ map IEv l] i) by (rewrite Lc; exact Li); reflexivity).
  exists (SJoint (cl ++ [e ++ map IEv l]) (sj_origin J) (sj_causes J)). split; [|split; [reflexivity|split; [reflexivity|cbn [sj_client]; rewrite Pm; exact (Cm _ _ _ _ _ G')]]].
  assert (Nt : forall i y, nth_error (sj_client J) i = Some y -> exists y', nth_error (cl ++ [e ++ map IEv l]) i = Some y' /\ marks y' = marks y).
  { intros i y Ey. rewrite Ec in Ey. destruct (nth_snoc _ _ _ _ Ey) as [X|(-> & ->)]; [exists y; split; [apply nth_old; exact X|reflexivity]|]. exists (e ++ map IEv l). split; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|]. rewrite marks_app, marks_evs, app_nil_r. reflexivity. }
  split; cbn [sj_client sj_origin sj_causes]; [split; [rewrite length_app; cbn; lia|exact A1']| |exact A3| | |exact A6|exact A7].
  - intros i Li. destruct (Nat.eq_dec i M) as [->|Ne]; [|rewrite Pl by lia; apply A2; exact Li]. rewrite Pm. exists Idle, es. split; [exact W|]. rewrite Bg, Sh. split; [reflexivity|]. exists (S k), d. exact G'.
  - destruct (Nt _ _ A4) as (y & Y1 & Y2). exists y. split; [exact Y1|]. rewrite Y2. exact A4'.
  - intros i Li. destruct (A5 i Li) as (y & Ey & My). destruct (Nt _ _ Ey) as (y' & Y1 & Y2). exists y'. split; [exact Y1|]. rewrite Y2. exact My.
Qed.

(** *** Each response has the request that it was generated for, as its
        server read it (IV994)

    The server read the request before it whole, so where this one begins is
    in the facts too.  Nothing is taken from the places of the responses. *)
Definition Asked_by (h : nat -> str) (J : sjoint) (k : nat) (c : conn) (i : nat) : Prop := i = 0 \/ exists j a e, i = S j /\ FactAt h J k (FTook c j a e).
Lemma asked_low h M J k c i : SDom h M -> SJRel h M J -> k <= M -> i <= (match c with Front => u_done (down_count K B (at_t (h k))) | Back => u_done (up_count K qs (at_t (h k))) end) -> Asked_by h J k c i.
Proof.
  intros D A L Li. destruct i as [|j]; [left; reflexivity|right]. destruct c; exists j; eexists _, _; (split; [reflexivity|]); eapply FA_view; cbn iota; [rewrite (down_view_is h M J k D A L)|rewrite (up_view_is h M J k D A L)]; apply VF_took; unfold down_state, up_state; cbn [v_took]; apply took_in; lia.
Qed.
Theorem gave_asked h M J k c p i a t fin : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FGave c p i a t fin) -> Asked_by h J k c i.
Proof.
  intros D A L F. destruct (dom_parts_ h M k D L) as (R & E0 & Rt). apply (asked_low h M J k c i D A L). inversion F as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | | |p0 i0 a0 t0 f0 N| | | |]; subst. destruct c.
  - rewrite (down_view_is h M J k D A L) in N. unfold down_state in N. cbn [v_gave] in N. apply gave_from in N as (_ & (x & Ex & Q)). injection Q as -> _ _ _.
    assert (W : exists es, Wa (at_t (h k)) es) by (eapply wrote_there; eassumption). destruct W as (es & W). assert (Fd : DeltaDuo.Fits rqs head_size es (down_count K B (at_t (h k)))) by (eapply fits_d; eassumption). destruct Fd as [_ _ _ _ (F5 & F5') _ _].
    destruct (Nat.lt_ge_cases p (length (out_items (h k)))) as [Lp|Lp].
    + rewrite nth_error_app1 in Ex by exact Lp. rewrite <- (out_is (h k) es R E0 W), nth_error_map in Ex. destruct (nth_error es p) as [it|] eqn:Ei; [|discriminate Ex]. injection Ex as <-. unfold itx. cbn [fst snd].
      assert (Lu : p < u_gen (down_count K B (at_t (h k)))) by (cbn [down_count u_gen]; pose proof (nth_lt _ _ _ Ei) as Q; assert (Le : length es = length (wrote' (at_t (h k)))) by (eapply len_s; eassumption); lia). destruct (F5' p it Lu Ei); lia.
    + rewrite nth_error_app2 in Ex by exact Lp. unfold last_item in Ex. destruct (st_c K (h k)) as [cu|] eqn:Ecu; [|destruct (p - _); discriminate Ex]. destruct (p - _) as [|z]; [|destruct z; discriminate Ex]. injection Ex as <-. cbn [fst].
      destruct (under_way_ _ _ R Ecu) as [Rd Op _ _ _ _]. assert (O : exists q r te, Opened K B qs (at_t (h k)) (cu_m cu) (cu_h cu) q r te) by (eapply opened; eassumption). destruct O as (q & r & te & [_ _ _ _ _ _ Ld]). unfold no_of. lia.
  - rewrite (up_view_is h M J k D A L) in N. unfold up_state in N. cbn [v_gave] in N. apply gave_from in N as (_ & (x & Ex & Q)). injection Q as -> _ _ _.
    destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & es & Ls & _). assert (Fu : DeltaDuo.Fits ps head_size es (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|exact Rt|exact E0|exact Ls]; eassumption). destruct Fu as [_ _ _ _ (F5 & F5') _ _].
    unfold up_items in Ex. rewrite nth_error_map in Ex. destruct (nth_error (x_e (nx (at_t (h k)))) p) as [te|] eqn:Et; [|discriminate Ex]. injection Ex as <-. cbn [fst snd].
    destruct (forall2_fwd _ _ _ (ls_item _ _ _ _ _ Ls) p te Et) as (it & Ei & (Nn & _)). assert (Lu : p < u_gen (up_count K qs (at_t (h k)))) by (cbn [up_count u_gen]; exact (nth_lt _ _ _ Et)). destruct (F5' p it Lu Ei); lia.
Qed.
Theorem going_asked h M J k g : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FGoing g) -> Asked_by h J k Front (go_no g).
Proof.
  intros D A L F. destruct (dom_parts_ h M k D L) as (R & E0 & Rt). apply (asked_low h M J k Front _ D A L). inversion F as [c0 f Vf|g0 G| | | |]; subst; [inversion Vf|]. rewrite (going_view_is h M J k D A L) in G. unfold going_state in G. destruct (st_c K (h k)) as [cu|] eqn:Ecu; [|discriminate G]. destruct (_ && _); [|discriminate G]. injection G as <-. cbn [go_no].
  destruct (under_way_ _ _ R Ecu) as [Rd Op _ _ _ _]. assert (O : exists q r te, Opened K B qs (at_t (h k)) (cu_m cu) (cu_h cu) q r te) by (eapply opened; eassumption). destruct O as (q & r & te & [_ _ _ _ _ _ Ld]). unfold no_of. lia.
Qed.

(** *** Generated, sent, come, read whole, given up (IV997)

    Five facts, and none of them is taken from another.  What is read whole
    was generated to its end, and all its octets had come; a response that is
    under way is not among those; it is given up exactly when HAProxy
    stopped, and that is for good. *)
Lemma at_us_S us p x : nth_error us p = Some x -> at_us us (S p) = at_us us p + length x.
Proof. intros E. unfold at_us. rewrite (next_firstn _ _ _ E), concat_app, length_app. cbn. rewrite app_nil_r. reflexivity. Qed.
Lemma read_from l n p y : nth_error (read_ l n) p = Some y -> p < n /\ exists x, nth_error l p = Some x /\ y = (fst (fst x), (at_us (txs l) p, at_us (txs l) p + length (snd x)), snd (fst x)).
Proof.
  intros E. assert (Lp : p < n /\ p < length l) by (apply nth_lt in E; unfold read_ in E; rewrite length_map, num_len, length_firstn in E; lia). destruct Lp as (Lp & Ll). split; [exact Lp|]. destruct (nth_some l p Ll) as (x & Ex). exists x. split; [exact Ex|].
  unfold read_ in E. rewrite nth_error_map, (num_nth (firstn n l) p x) in E by (rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _) Lp); exact Ex). cbn [option_map fst snd] in E. rewrite (at_us_S _ p (snd x)) in E by (exact (map_nth_error snd _ _ Ex)). congruence.
Qed.
Lemma down_got h M J k : SDom h M -> SJRel h M J -> k <= M -> length (c_log (t_k K (at_t (h k)))) <= made (h k) /\ at_us (txs (out_items (h k))) (length (c_log (t_k K (at_t (h k))))) <= st_got K (h k).
Proof.
  intros D A L. destruct (dom_parts_ h M k D L) as (R & E & Rt). pose proof (sr_down _ _ _ _ _ _ _ _ _ _ _ A k L) as Fw. destruct Fw as (x & es & W & Fl). set (s := h k) in *. clearbody s.
  pose proof (out_is s es R E W) as Oi. assert (Le : length es = length (wrote (at_t s))) by (eapply len_s; eassumption). assert (Lr : length (c_log (t_k K (at_t s))) <= length es) by (eapply reads_low; eassumption).
  assert (G : exists es' m d u tr, GrowAt hr ck sd rqs head_size es' x u tr (st_shut K s) (st_ceof K s) (fcount s) m d /\ (es' = es \/ exists it, es' = es ++ [it]) /\ (begun s = true -> made s = length es)).
  { destruct (begun s) eqn:Bg.
    - assert (Lw0 : wr0 (at_t s) <= st_out K s) by (eapply is_begun; exact Bg). assert (Md : made s = length es) by (rewrite Le; eapply started_all; [..|exact Rt|exact E|exact Lw0]; eassumption).
      destruct Fl as (c & q & r & te & Ec & Op & [(op & U & _)|(_ & _ & -> & (m & d & G))]).
      + destruct U as (_ & _ & _ & _ & _ & _ & _ & u & m & d & G). eexists _, _, _, _, _. split; [exact G|]. split; [right; eauto|auto].
      + eexists _, _, _, _, _. split; [exact G|]. split; [right; eauto|auto].
    - destruct Fl as (-> & (m & d & G)). eexists _, _, _, _, _. split; [exact G|]. split; [left; reflexivity|discriminate]. }
  destruct G as (es' & m & d & u & tr & G & Es & Md). pose proof (ga_inv _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Iv. pose proof (v_ar _ _ _ _ _ _ _ _ _ _ _ _ _ Iv) as (V1 & _). pose proof (v_r _ _ _ _ _ _ _ _ _ _ _ _ _ Iv) as V2. unfold DeltaFlow.fcount in V1, V2. cbn [cnt down_count u_rd u_ar u_gen] in V1, V2. split.
  - destruct (begun s) eqn:Bg; [rewrite (Md eq_refl); exact Lr|]. rewrite Nat.add_0_r in V2. exact V2.
  - rewrite <- Oi, txs_itx. assert (Q : at_us (map i_txt es') (length (c_log (t_k K (at_t s)))) = at_us (map i_txt es) (length (c_log (t_k K (at_t s))))) by (destruct Es as [->|(it & ->)]; [reflexivity|]; rewrite map_app; apply at_us_old; rewrite length_map; exact Lr). rewrite <- Q. exact V1.
Qed.
Lemma at_us_mono us i j : i <= j -> at_us us i <= at_us us j.
Proof. intros L. exact (at_mono us i j L). Qed.
Lemma got_len s : FRun s -> length (firstn (st_got K s) (text s)) = st_got K s.
Proof. intros R. assert (I : SInv K Kq C kf cap IR BR CR V Call Disp PCall KR Expects Cl B K0 rp qs s) by (eapply sinv; exact R). destruct I as [_ (_ & (_ & I1) & I2) _ _ _ _ _ _ _]. rewrite length_firstn. apply Nat.min_l. exact (Nat.le_trans _ _ _ I1 I2). Qed.
Theorem read_gave h M J k c p i a e fin : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FRead c p i a e fin) ->
  exists t z, FactAt h J k (FGave c p i a t fin) /\ e = a + length t /\ FactAt h J k (FCame c ToClient z) /\ e <= length z.
Proof.
  intros D A L F. destruct (dom_parts_ h M k D L) as (R & E0 & Rt). inversion F as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | | | |p0 i0 a0 e0 f0 N| | |]; subst. destruct c.
  - rewrite (down_view_is h M J k D A L) in N. unfold down_state in N. cbn [v_read] in N. apply read_from in N as (Lp & x & Ex & Q). injection Q as -> -> -> ->. destruct (down_got h M J k D A L) as (G1 & G2). exists (snd x), (firstn (st_got K (h k)) (text (h k))).
    assert (Ll : p < length (out_items (h k))) by exact (nth_lt _ _ _ Ex). split; [|split; [reflexivity|split]].
    + apply (FA_view _ _ _ Front). cbn iota. rewrite (down_view_is h M J k D A L). apply VF_gave. unfold down_state. cbn [v_gave].
      rewrite (gave_nth _ _ p x) by (try lia; rewrite nth_error_app1 by exact Ll; exact Ex). unfold txs. rewrite map_app, at_us_old by (rewrite length_map; lia). reflexivity.
    + apply (FA_view _ _ _ Front). cbn iota. rewrite (down_view_is h M J k D A L). apply VF_got.
    + rewrite got_len by exact R. rewrite <- (at_us_S _ p (snd x)) by exact (map_nth_error snd _ _ Ex). exact (Nat.le_trans _ _ _ (at_us_mono _ _ _ Lp) G2).
  - rewrite (up_view_is h M J k D A L) in N. unfold up_state in N. cbn [v_read] in N. apply read_from in N as (Lp & x & Ex & Q). injection Q as -> -> -> ->. exists (snd x), (p_in (hp (at_t (h k)))).
    split; [|split; [reflexivity|split]].
    + apply (FA_view _ _ _ Back). cbn iota. rewrite (up_view_is h M J k D A L). apply VF_gave. unfold up_state. cbn [v_gave]. apply gave_nth; [exact (nth_lt _ _ _ Ex)|exact Ex].
    + apply (FA_view _ _ _ Back). cbn iota. rewrite (up_view_is h M J k D A L). apply VF_got.
    + destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & es & Ls & _). assert (Fu : DeltaDuo.Fits ps head_size es (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|exact Rt|exact E0|exact Ls]; eassumption). destruct Fu as [_ _ _ _ _ _ ((F1 & _) & _)]. cbn [up_count u_rd u_ar] in F1.
      rewrite <- (at_us_S _ p (snd x)) by exact (map_nth_error snd _ _ Ex). refine (Nat.le_trans _ _ _ (at_us_mono _ _ _ Lp) _).
      assert (Et : map i_txt es = txs (up_items (at_t (h k)))) by (unfold txs, up_items; rewrite map_map; symmetry; apply nums_same; [exact (Forall2_length (ls_item _ _ _ _ _ Ls))|]; intros j x0 y Ex0 Ey; destruct (forall2_at _ _ _ (ls_item _ _ _ _ _ Ls) j y Ey) as (te & Em & (_ & _ & T & _)); rewrite Ex0 in Em; injection Em as <-; symmetry; exact T).
      rewrite <- Et. exact F1.
Qed.
Theorem going_last h M J k g p i a t fin : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FGoing g) -> FactAt h J k (FGave Front p i a t fin) -> p < go_nth g.
Proof.
  intros D A L F F2. inversion F as [c0 f Vf|g0 G| | | |]; subst; [inversion Vf|]. rewrite (going_view_is h M J k D A L) in G. unfold going_state in G. destruct (st_c K (h k)) as [cu|] eqn:Ecu; [|discriminate G]. destruct (begun (h k)); [|discriminate G]. destruct (dropped (h k)) eqn:Dr; [discriminate G|]. injection G as <-. cbn [go_nth].
  inversion F2 as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | | |p0 i0 a0 t0 f0 N| | | |]; subst. rewrite (down_view_is h M J k D A L) in N. unfold down_state in N. cbn [v_gave] in N. rewrite Dr in N. apply gave_from in N as (Q & _). lia.
Qed.
Theorem going_stopped h M J k g : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FGoing g) -> go_up g = true <-> exists w, FactAt h J k (FStop w).
Proof.
  intros D A L F. inversion F as [c0 f Vf|g0 G| | | |]; subst; [inversion Vf|]. rewrite (going_view_is h M J k D A L) in G. unfold going_state in G. destruct (st_c K (h k)) as [cu|] eqn:Ecu; [|discriminate G]. destruct (_ && _); [|discriminate G]. injection G as <-. cbn [go_up]. split.
  - intros Q. destruct (st_fate K (h k)) eqn:Ef; [discriminate Q|exists At_close|exists By_server|exists By_client]; apply FA_stop; rewrite Ef; reflexivity.
  - intros (w & Fw). inversion Fw as [c0 f Vf| | | | |w0 Ew]; subst; [inversion Vf|]. destruct (st_fate K (h k)); [discriminate Ew|reflexivity..].
Qed.
Lemma fate_step s s' : FStep s s' -> st_fate K s <> RplyStream.Runs -> st_fate K s' <> RplyStream.Runs.
Proof. intros S. destruct S; cbn [st_fate Whole]; intros Q; try congruence; try discriminate. Qed.
Theorem stop_stays h M J k k' w : SDom h M -> k <= k' <= M -> FactAt h J k (FStop w) -> exists w', FactAt h J k' (FStop w').
Proof.
  intros D (L & L') F. inversion F as [c0 f Vf| | | | |w0 Ew]; subst; [inversion Vf|]. assert (Q : st_fate K (h k') <> RplyStream.Runs).
  { clear F. induction L as [|j L IH]; [intros Q; rewrite Q in Ew; discriminate Ew|]. assert (S0 : FStep (h j) (h (S j))) by (eapply sd_steps; [exact D|lia]). exact (fate_step _ _ S0 (IH ltac:(lia))). }
  destruct (st_fate K (h k')) eqn:Ef; [congruence|exists At_close|exists By_server|exists By_client]; apply FA_stop; rewrite Ef; reflexivity.
Qed.
(** *** Where the content comes from while it is passed on (IV994)

    The content of the response under way is what came from nginx behind the
    head that HAProxy read, as far as [n] octets; they had come by then. *)
Theorem going_source h M J k g m j a l b n z : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FGoing g) -> FactAt h J k (FFramed m j a l b n) -> FactAt h J k (FCame Back ToClient z) ->
  exists hd, go_text g = hd ++ firstn n (skipn (a + l) z) /\ length (firstn n (skipn (a + l) z)) = n.
Proof.
  intros D A L F F2 F3. destruct (dom_parts_ h M k D L) as (R & _). inversion F2 as [c0 f Vf| | | |c Ec|]; subst; [inversion Vf|]. inversion F3 as [c0 f Vf| | | | |]; subst. inversion Vf; subst. rewrite (up_view_is h M J k D A L). unfold up_state. cbn [v_got].
  inversion F as [c0 f Vf'|g0 G| | | |]; subst; [inversion Vf'|]. rewrite (going_view_is h M J k D A L) in G. unfold going_state in G. rewrite Ec in G. destruct (_ && _); [|discriminate G]. injection G as <-. cbn [go_text].
  destruct (under_way_ _ _ R Ec) as [_ _ (Fi & _) _ _ _]. unfold content in Fi. eexists. split; [unfold the_part, part, content, waits; rewrite skipn_skipn; f_equal; f_equal; f_equal; apply Nat.add_comm|]. unfold waits in Fi. rewrite skipn_skipn in Fi. rewrite length_firstn. apply Nat.min_l. rewrite Nat.add_comm. exact Fi.
Qed.
(** *** Neither connection leaves HTTP

    There is no CONNECT and no upgrade in the domain; so a final response is
    the end of its exchange, and of nothing more. *)
Theorem stays_http h M J k c : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FHttp c).
Proof. intros D A L. apply (FA_view _ _ _ c). apply VF_http. destruct c; cbn iota; [rewrite (down_view_is h M J k D A L)|rewrite (up_view_is h M J k D A L)]; reflexivity. Qed.

(** *** What was done stays done

    A request that was sent, one that was read, a response that was
    generated to its end or read whole, and what a response was made of. *)
Definition Lasting (f : ifact) : Prop := match f with FPut _ _ _ _ | FTook _ _ _ _ | FGave _ _ _ _ _ _ | FRead _ _ _ _ _ _ | FFrom _ _ _ _ => True | _ => False end.
Lemma nth_more {A : Type} (l y : list A) k x : nth_error l k = Some x -> nth_error (l ++ y) k = Some x.
Proof. intros E. rewrite nth_error_app1 by exact (nth_lt _ _ _ E). exact E. Qed.
Lemma lasting_view c g g' l l' f : Lasting f -> ViewFact c (view_x g l) f -> ViewFact c (view_x (g ++ g') (l ++ l')) f.
Proof.
  intros La F. inversion F as [| | | |i a n I|i a e I|p i a t fin N|p i a e fin N| | |]; subst; try destruct La; unfold view_x in *; cbn [v_put v_took v_gave v_read] in *.
  - apply VF_put. cbn [v_put]. apply filter_In in I as (I & Lo). apply filter_In. split.
    + unfold HFXInst.begun. rewrite flat_map_app, map_app. apply in_or_app. left. exact I.
    + apply Nat.ltb_lt. apply Nat.ltb_lt in Lo. unfold HFXOctets.outs in *. rewrite flat_map_app, length_app. lia.
  - apply VF_took. cbn [v_took]. unfold takes. rewrite flat_map_app, map_app. apply in_or_app. left. exact I.
  - apply VF_gave. cbn [v_gave]. rewrite map_app. apply nth_more. exact N.
  - apply VF_read. cbn [v_read]. unfold reads_in. rewrite flat_map_app, map_app. apply nth_more. exact N.
Qed.
Theorem done_stays h J k k' f : k <= k' -> Lasting f -> FactAt h J k f -> FactAt h J k' f.
Proof.
  intros L La F. inversion F as [c g Vf| |p c Ec Lc| | |]; subst; try destruct La.
  - apply (FA_view _ _ _ c). destruct c; cbn iota in *.
    + unfold down_view in *. cbv zeta in *. destruct (part_more cap (sj_client J) k k' L) as (y & ->). unfold igens in *. rewrite flat_map_app, wire_app. apply lasting_view; assumption.
    + unfold up_view in *. cbv zeta in *. destruct (part_more cap (sj_origin J) k k' L) as (y & ->). unfold gens in *. rewrite flat_map_app. apply lasting_view; assumption.
  - apply FA_from; [exact Ec|lia].
Qed.

(** *** A request that was read whole was sent, from the same place to the
        same end, and had come (IV993)

    With [read_gave]: on both connections each message that was read whole
    is one that was sent.  No octet is read that has no sender. *)
Lemma took_from us n i a e : In (i, (a, e)) (took_ us n) -> i < n /\ a = at_us us i /\ e = at_us us (S i).
Proof. unfold took_. intros I. apply in_map_iff in I as (j & Q & I). injection Q as -> <- <-. apply in_seq in I. split; [lia|auto]. Qed.
Lemma put_in us s i : at_us us i < at_us us (S i) <= s -> In (i, at_us us i, at_us us (S i) - at_us us i) (put_ us s).
Proof.
  intros (L & Ls). destruct (nth_error us i) as [x|] eqn:Ex.
  - rewrite (at_us_S _ _ _ Ex) in *. unfold put_. apply filter_In. split; [|cbn [fst snd]; apply Nat.ltb_lt; lia]. apply in_map_iff. exists (i, x). cbn [fst snd]. split; [f_equal; lia|]. exact (nth_error_In _ _ (num_nth _ _ _ Ex)).
  - apply nth_error_None in Ex. unfold at_us in L. rewrite !firstn_all2 in L by lia. lia.
Qed.
Theorem took_put h M J k c i a e : SDom h M -> SJRel h M J -> k <= M -> FactAt h J k (FTook c i a e) -> a < e ->
  FactAt h J k (FPut c i a (e - a)) /\ exists z, FactAt h J k (FCame c ToServer z) /\ e <= length z.
Proof.
  intros D A L F La. destruct (dom_parts_ h M k D L) as (R & E0 & Rt). inversion F as [c0 f Vf| | | | |]; subst. inversion Vf as [| | | | |i0 a0 e0 I| | | | |]; subst. destruct c.
  - rewrite (down_view_is h M J k D A L) in I. unfold down_state in I. cbn [v_took] in I. apply took_from in I as (Li & -> & ->).
    assert (W : exists es, Wa (at_t (h k)) es) by (eapply wrote_there; eassumption). destruct W as (es & W). assert (Fd : DeltaDuo.Fits rqs head_size es (down_count K B (at_t (h k)))) by (eapply fits_d; eassumption). destruct Fd as [(F1 & _) (_ & F2 & F3) _ _ _ _ _].
    assert (Er : map ser qs = map snd rqs) by (unfold asks_of; rewrite map_map; reflexivity).
    assert (Lu : at_us (map ser qs) (S i) <= u_in (down_count K B (at_t (h k)))) by (refine (Nat.le_trans _ _ _ (at_us_mono _ _ _ Li) (Nat.le_trans _ _ _ _ F3)); rewrite Er; exact F2). split.
    + apply (FA_view _ _ _ Front). cbn iota. rewrite (down_view_is h M J k D A L). apply VF_put. unfold down_state. cbn [v_put]. apply put_in. split; [exact La|]. exact (Nat.le_trans _ _ _ Lu F1).
    + eexists. split; [apply (FA_view _ _ _ Front); cbn iota; rewrite (down_view_is h M J k D A L); apply VF_asked|]. exact Lu.
  - rewrite (up_view_is h M J k D A L) in I. unfold up_state in I. cbn [v_took] in I. apply took_from in I as (Li & -> & ->).
    destruct (sr_up _ _ _ _ _ _ _ _ _ _ _ A k L) as (ps & es & Ls & _). assert (Fu : DeltaDuo.Fits ps head_size es (up_count K qs (at_t (h k)))) by (eapply fits_t; [..|exact Rt|exact E0|exact Ls]; eassumption). destruct Fu as [(F1 & F1') (_ & F2 & F3) _ _ _ _ _].
    pose proof (ls_text _ _ _ _ _ Ls) as Er. assert (Lu : at_us (otexts K qs (at_t (h k))) (S i) <= u_in (up_count K qs (at_t (h k)))) by (refine (Nat.le_trans _ _ _ (at_us_mono _ _ _ Li) (Nat.le_trans _ _ _ _ F3)); rewrite <- Er; exact F2). split.
    + apply (FA_view _ _ _ Back). cbn iota. rewrite (up_view_is h M J k D A L). apply VF_put. unfold up_state. cbn [v_put]. apply put_in. split; [exact La|]. exact (Nat.le_trans _ _ _ Lu F1).
    + eexists. split; [apply (FA_view _ _ _ Back); cbn iota; rewrite (up_view_is h M J k D A L); apply VF_asked|]. unfold up_state. cbn [v_asked]. rewrite length_firstn. apply Nat.min_glb; [exact Lu|]. rewrite <- Er in Lu |- *. exact (Nat.le_trans _ _ _ Lu (Nat.le_trans _ _ _ F1 F1')).
Qed.
End GEN.
