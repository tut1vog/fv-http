(** * HF-X-IV, HFX40 (file HFXH2Front): an HTTP/2 connection downstream

    [HFXProxy] takes the downstream side of an intermediary through
    [front].  [h2_front] is HTTP/2, by frames and octets ([HFXH2Wire]):
    so [PRun], its records, [LRun] and all that is proved of them hold of
    an intermediary from HTTP/2 to HTTP/1.1 as they do with
    [HFXProxy.h1_front].

    A request is before the intermediary as what its end of the
    connection has kept of a stream: from the header section on
    ([HHeaded]) or to its end ([HWhole]).  It decides on the responses to
    a stream one after the other ([HGive]), and what it says on the stream
    is always a beginning of these, in any frames ([Follows]).  So it may
    stop in the middle of one, reset the stream, or have the connection
    end; and it may answer before the request has ended.

    - [front_wire]: the events of the connection are its execution;
    - [generated_given]: a message that was generated whole on a stream is
      the response decided on for that stream with that number;
    - [delivered_given]: so is the one that the client has read whole;
    - [h2_origin]: with it comes, on the whole execution, what it was made
      of.  On HTTP/2 the stream is on the wire: what the client has read
      on stream [i] was given for stream [i], whatever the intermediary is.
      On HTTP/1.1 this needs a condition ([HFXHops.DeliveredAs]). That it
      was made of the right response follows on neither. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Spec Response HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXH2Unit HFXH2Wire HFXH2Msg.
From FvHttp Require HFH2Frames HFH2Message HFHpack.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.

Set Default Goal Selector "!".

(** ** Responses *)
(** The header section, the content, the trailer section. *)
Definition answer2 := (list field * bytes * list field)%type.
Definition interim_fields (fs : list field) : bool :=
  match field_values (HFUri.B ":status") fs with [c] => (100 <=? decimal_value c) && (decimal_value c <? 200) | _ => false end.
Definition fields_of (e : HFH2Frames.event) : list field := match e with HFH2Frames.Head _ fs => fs | _ => [] end.
(** The parts [es] of a stream say this response, whole. *)
Definition Renders (a : answer2) (es : list HFH2Frames.event) : Prop :=
  let '(fs, b, tr) := a in
  if interim_fields fs then es = [HFH2Frames.Head false fs] /\ b = [] /\ tr = [] else
  exists fin l, es = HFH2Frames.Head fin fs :: l /\ HFH2Message.body es = b /\ flat_map fields_of l = tr /\
    forall l1 x l2, es = l1 ++ x :: l2 -> (HFH2Message.end_stream x = true <-> l2 = []).
Definition Follows (l : list answer2) (es : list HFH2Frames.event) : Prop := exists rest rs, es ++ rest = List.concat rs /\ Forall2 Renders l rs.

(** ** The front *)
Section Front2.
Variable pol : HFHpack.policy.
Variable limit : Z.

Record hst := Hst { h_t : list wev; h_w : wst; h_ans : list (nat * nat * answer2) }.
Definition hst0 := Hst [] wst0 [].
Inductive hev := HConn (e : wev) | HGive (i k : nat) (a : answer2).
Inductive hview := HHeaded (fs : list field) | HWhole (fs : list field) (b : bytes) (tr : list field).
Definition for_ (i : nat) (l : list (nat * nat * answer2)) : list answer2 := map snd (filter (fun x => fst (fst x) =? i) l).
Definition said_events i (t : list wev) := events_of (said_units Server i t).
Inductive HStep : hst -> hev -> hst -> Prop :=
| HS_conn t s l e s' : WStep pol limit s e s' -> (forall i, Follows (for_ i l) (said_events i (t ++ [e]))) -> HStep (Hst t s l) (HConn e) (Hst (t ++ [e]) s' l)
| HS_give t s l i a : HStep (Hst t s l) (HGive i (length (for_ i l)) a) (Hst t s (l ++ [((i, length (for_ i l)), a)])).
Definition Shows (d : hst) (i : nat) (v : hview) : Prop :=
  let us := kept_units Server i (h_t d) in
  match v with
  | HHeaded fs => exists fin l, events_of us = HFH2Frames.Head fin fs :: l
  | HWhole fs b tr => exists fin l, events_of us = HFH2Frames.Head fin fs :: l /\ HFH2Message.body (events_of us) = b /\ flat_map fields_of l = tr /\ Whole_ us end.
Definition h2_front : front := mkFront hst hev hview (nat * nat * answer2) HStep Shows (fun e => match e with HGive i k a => [((i, k), a)] | _ => [] end) fst.
Local Abbreviation F := h2_front.

Definition conn_of (l : list hev) : list wev := flat_map (fun e => match e with HConn e => [e] | _ => [] end) l.
Definition given_of (l : list hev) : list (nat * nat * answer2) := flat_map (f_puts F) l.
Lemma for_app i a b : for_ i (a ++ b) = for_ i a ++ for_ i b.
Proof. unfold for_. rewrite filter_app, map_app. reflexivity. Qed.

Theorem front_wire l d : FRun F hst0 l d -> h_t d = conn_of l /\ h_ans d = given_of l /\ WRun pol limit (h_t d) (h_w d).
Proof.
  induction 1 as [|l d e d' R (A & B & C) S]; [repeat split; constructor|]. unfold conn_of, given_of in *. rewrite !flat_map_app. destruct S as [t s q e s' W _|t s q i a]; cbn [h_t h_w h_ans flat_map f_puts h2_front app] in *; rewrite ?app_nil_r, <- ?A, <- ?B; repeat split; auto.
  - f_equal. exact A.
  - econstructor; eassumption.
Qed.
(** The responses are numbered for each stream. *)
Lemma given_numbers l d : FRun F hst0 l d -> forall i n a, nth_error (for_ i (given_of l)) n = Some a <-> In ((i, n), a) (given_of l).
Proof.
  induction 1 as [|l d e d' R IH S]; intros i n a; [split; [destruct n; discriminate|intros []]|]. destruct (front_wire _ _ R) as (_ & B & _). unfold given_of in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
  destruct S as [t s q e s' W _|t s q j b]; cbn [h_ans] in B; [change (f_puts F (HConn e)) with (@nil (nat * nat * answer2)); rewrite app_nil_r; apply IH|]. set (G := flat_map (f_puts F) l) in *. subst q. change (f_puts F (HGive j (length (for_ j G)) b)) with [((j, length (for_ j G)), b)]. clearbody G. rewrite for_app. unfold for_ at 2. cbn [filter fst]. destruct (j =? i) eqn:J.
  - apply Nat.eqb_eq in J as ->. cbn [map snd]. split.
    + intros N. apply in_or_app. destruct (Nat.lt_ge_cases n (length (for_ i G))) as [L|L].
      * rewrite nth_error_app1 in N by exact L. left. apply IH. exact N.
      * rewrite nth_error_app2 in N by exact L. right. destruct (n - _) as [|m] eqn:M; [|destruct m; discriminate N]. injection N as ->. left. do 2 f_equal. lia.
    + intros I. apply in_app_or in I as [I|[I|[]]]; [rewrite nth_error_app1; [apply IH; exact I|]; apply nth_error_Some; intros E; apply IH in I; congruence|]. injection I as <- ->. rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - cbn [map]. rewrite app_nil_r. rewrite IH. split; [intros I; apply in_or_app; auto|]. intros I. apply in_app_or in I as [I|[I|[]]]; [exact I|]. injection I as -> _ _. rewrite Nat.eqb_refl in J. discriminate J.
Qed.
Lemma render_ends a es : Renders a es -> interim_fields (fst (fst a)) = true \/ exists m x, es = m ++ [x] /\ HFH2Message.end_stream x = true.
Proof.
  destruct a as [[fs b] tr]. unfold Renders. cbn [fst]. destruct (interim_fields fs); [auto|]. intros (fin & l & -> & _ & _ & H). right. destruct (exists_last (l := HFH2Frames.Head fin fs :: l) ltac:(discriminate)) as (m & x & E). exists m, x. split; [exact E|]. apply (H m x []); [exact E|reflexivity].
Qed.
Lemma unit_event_one u : is_msg (u_item u) = true -> op_of (u_item u) <> None -> exists e, event_of u = [e] /\ HFH2Message.end_stream e = fin_of (u_item u) /\ (forall fs, e = HFH2Frames.Head false fs -> interim_unit u = interim_fields fs) /\ ((forall fs, e <> HFH2Frames.Head false fs) -> interim_unit u = false).
Proof.
  unfold event_of, interim_unit, fin_of. destruct (u_item u) as [[[f|id] fs|f c z|]| |]; try discriminate; intros _ H; try (destruct H; reflexivity); unfold HFH2Frames.for_stream; cbn [fst snd]; rewrite Nat.eqb_refl; eexists; (split; [reflexivity|]); cbn; (split; [reflexivity|]).
  - split; [intros q [= -> <-]; reflexivity|]. intros N. destruct f; [reflexivity|]. destruct (N fs eq_refl).
  - split; [intros q; discriminate|reflexivity].
Qed.
Definition Plain_ (us : list uinst) := Forall (fun u => is_msg (u_item u) = true /\ op_of (u_item u) <> None) us.
Lemma events_length us : Plain_ us -> length (events_of us) = length us.
Proof. induction 1 as [|u us [A B] P IH]; [reflexivity|]. unfold events_of in *. cbn [flat_map]. destruct (unit_event_one _ A B) as (e & -> & _). cbn. rewrite IH. reflexivity. Qed.
Lemma app_same {A : Type} (a b c d : list A) : a ++ b = c ++ d -> length a <= length c -> exists r, c = a ++ r /\ b = r ++ d.
Proof. revert c. induction a as [|x a IH]; intros c E L; [exists c; auto|]. destruct c as [|y c]; [cbn in L; lia|]. injection E as -> E. destruct (IH _ E ltac:(cbn in L; lia)) as (r & -> & ->). exists r. auto. Qed.
Lemma parts_answers : forall us rest l rs k m, Plain_ us -> (forall u1 u u2, us = u1 ++ u :: u2 -> fin_of (u_item u) = true -> u2 = []) ->
  events_of us ++ rest = List.concat rs -> Forall2 Renders l rs -> nth_error (parts us) k = Some m -> Whole_ m -> exists a, nth_error l k = Some a /\ Renders a (events_of m).
Proof.
  induction us as [|u us IH]; intros rest l rs k m P Fin E R N W; [destruct k; discriminate N|]. inversion P as [|? ? [Pm Po] P']; subst. destruct (unit_event_one _ Pm Po) as (e & Ev & En & Ei & En').
  unfold events_of in E. cbn [flat_map] in E. rewrite Ev in E. cbn [app] in E. fold (events_of us) in E.
  assert (R0 : exists a l' r rs', l = a :: l' /\ rs = r :: rs' /\ Renders a r /\ Forall2 Renders l' rs' /\ r <> []).
  { inversion R as [|a r l' rs' Ra Rs Ea Er]; subst; [discriminate E|]. exists a, l', r, rs'. repeat split; auto. intros ->. destruct a as [[fs b] tr]. unfold Renders in Ra. destruct (interim_fields fs); [destruct Ra; discriminate|destruct Ra as (? & ? & ? & _); discriminate]. }
  destruct R0 as (a & l' & r & rs' & -> & -> & Ra & Rs & Nr). cbn [List.concat] in E. destruct a as [[fs b] tr]. pose proof Ra as Ra0. unfold Renders in Ra. destruct (interim_fields fs) eqn:J.
  - destruct Ra as (-> & -> & ->). injection E as -> E. assert (Ju : interim_unit u = true) by (rewrite (Ei fs eq_refl); exact J). cbn [parts] in N. rewrite Ju in N. destruct k as [|k].
    + injection N as <-. exists (fs, [], []). split; [reflexivity|]. unfold events_of. cbn [flat_map]. rewrite Ev. exact Ra0.
    + refine (IH rest l' rs' k m P' _ E Rs N W). intros u1 v u2 ->. apply (Fin (u :: u1)). reflexivity.
  - destruct Ra as (fin & lr & -> & Hb & Ht & Hl). injection E as -> E. assert (Ju : interim_unit u = false).
    { destruct fin; [apply En'; intros q; discriminate|rewrite (Ei fs eq_refl); exact J]. }
    cbn [parts] in N. rewrite Ju in N. destruct k as [|k]; [|destruct k; discriminate N]. injection N as <-. exists (fs, b, tr). split; [reflexivity|].
    replace (events_of (u :: us)) with (HFH2Frames.Head fin fs :: lr); [exact Ra0|]. unfold events_of. cbn [flat_map]. rewrite Ev. cbn [app]. f_equal. fold (events_of us).
    destruct (Nat.le_gt_cases (length (events_of us)) (length lr)) as [L|L].
    + destruct (app_same _ _ _ _ E L) as (q & Eq & _). destruct W as (m0 & v & Em & [Fv|[-> Iv]]); [|injection Em as <- ->; congruence].
      destruct q as [|z q]; [rewrite app_nil_r in Eq; exact Eq|]. exfalso.
      assert (Pv : is_msg (u_item v) = true /\ op_of (u_item v) <> None) by (apply (proj1 (Forall_forall _ _) P); rewrite Em; apply in_or_app; right; left; reflexivity). destruct Pv as [Pv1 Pv2]. destruct (unit_event_one _ Pv1 Pv2) as (ev & Evv & Env & _).
      assert (Eall : HFH2Frames.Head fin fs :: lr = events_of m0 ++ ev :: z :: q).
      { rewrite Eq. change (HFH2Frames.Head fin fs :: events_of us ++ z :: q) with (([HFH2Frames.Head fin fs] ++ events_of us) ++ z :: q). rewrite <- Ev. change (event_of u ++ events_of us) with (events_of (u :: us)). rewrite Em. unfold events_of. rewrite flat_map_app. cbn [flat_map]. rewrite Evv, <- !app_assoc. reflexivity. }
      apply (Hl _ _ _) in Eall as [Eall _]. rewrite Env in Eall. discriminate (Eall Fv).
    + symmetry in E. destruct (app_same _ _ _ _ E ltac:(lia)) as (q & Eq & _). destruct q as [|z q]; [rewrite app_nil_r in Eq; symmetry; exact Eq|]. exfalso.
      destruct (exists_last (l := HFH2Frames.Head fin fs :: lr) ltac:(discriminate)) as (m1 & x & Ex). pose proof (proj2 (Hl m1 x [] Ex) eq_refl) as Fx.
      assert (Eall : events_of (u :: us) = m1 ++ x :: z :: q) by (unfold events_of; cbn [flat_map]; rewrite Ev; fold (events_of us); rewrite Eq; cbn [app]; change (HFH2Frames.Head fin fs :: lr ++ z :: q) with ((HFH2Frames.Head fin fs :: lr) ++ z :: q); rewrite Ex, <- app_assoc; reflexivity).
      clear - Eall Fx Fin P. revert Eall Fin P. generalize (u :: us). intros vs. revert m1. induction vs as [|v vs IH]; intros m1 Eall Fin P; [destruct m1; discriminate Eall|]. inversion P as [|? ? [A B] P']; subst. destruct (unit_event_one _ A B) as (e & Ev & En & _).
      unfold events_of in Eall. cbn [flat_map] in Eall. rewrite Ev in Eall. fold (events_of vs) in Eall. destruct m1 as [|y m1].
      * injection Eall as -> Eall. rewrite Fx in En. symmetry in En. rewrite (Fin [] v vs eq_refl En) in Eall. discriminate Eall.
      * injection Eall as _ Eall. refine (IH _ Eall _ P'). intros u1 w u2 ->. apply (Fin (v :: u1)). reflexivity.
Qed.

Lemma run_follows l d : FRun F hst0 l d -> forall i, exists l0 l1, for_ i (h_ans d) = l0 ++ l1 /\ Follows l0 (said_events i (h_t d)).
Proof.
  induction 1 as [|l d e d' R IH S]; intros i; [exists [], []; split; [reflexivity|]; exists [], []; split; [reflexivity|constructor]|]. destruct S as [t s q e s' W Fo|t s q j a]; cbn [h_t h_ans] in *.
  - exists (for_ i q), []. rewrite app_nil_r. auto.
  - destruct (IH i) as (l0 & l1 & E & Fo). rewrite for_app, E, <- app_assoc. eauto.
Qed.
Lemma said_plain t s who i : WRun pol limit t s -> Plain_ (said_units who i t).
Proof.
  intros R. pose proof (wire_units _ _ _ _ R) as U. unfold Plain_, said_units, stream_units. apply Forall_forall. intros u I. apply filter_In in I as [I T]. apply andb_true_iff in T as [_ M]. split; [exact M|].
  assert (J : In (u_sid u, u_item u) (says who (units_of t))) by (rewrite (proj1 (carried_units _ _ _ _ R who)), <- uinsts_carried; apply (in_map (fun u => (u_sid u, u_item u))); exact I).
  revert U J. generalize (units_of t), (w_u s). clear - M. intros t s U J. induction U as [|t s e s' R IH S]; [destruct J|]. rewrite says_app in J. apply in_app_or in J as [J|J]; [auto|]. destruct e as [w n j x| | |]; try destruct J. cbn in J. destruct (is_end w who); [|destruct J]. destruct J as [J|[]]. injection J as -> ->.
  inversion S as [w' j' x' t0 P (op & Q & _) _ E| w' g P E| | | | |]; subst; [congruence|]. match goal with H : Bye _ = u_item u |- _ => rewrite <- H in M end. discriminate M.
Qed.
Lemma said_fin t s who i u1 u u2 : WRun pol limit t s -> said_units who i t = u1 ++ u :: u2 -> fin_of (u_item u) = true -> u2 = [].
Proof.
  intros R E Fi. pose proof (wire_units _ _ _ _ R) as U.
  assert (Es : on i (says who (units_of t)) = map u_item u1 ++ u_item u :: map u_item u2) by (rewrite (proj1 (carried_units _ _ _ _ R who)), <- uinsts_carried, <- on_stream; fold (said_units who i t); rewrite E, map_app; reflexivity).
  destruct (after_fin _ _ _ _ U _ _ _ Es Fi) as [M _]. destruct u2; [reflexivity|discriminate M].
Qed.
Theorem generated_given l d i k m : FRun F hst0 l d -> Generated (conn_of l) Server i k m -> exists a, In ((i, k), a) (given_of l) /\ Renders a (events_of m).
Proof.
  intros R [N W]. destruct (front_wire _ _ R) as (A & B & C). rewrite <- A in *. destruct (run_follows _ _ R i) as (l0 & l1 & E & rest & rs & Er & Fr).
  destruct (parts_answers _ rest l0 rs k m (said_plain _ _ Server i C) (fun u1 u u2 => said_fin _ _ Server i u1 u u2 C) Er Fr N W) as (a & Na & Ra). exists a. split; [|exact Ra].
  apply (given_numbers _ _ R). rewrite <- B, E. rewrite nth_error_app1; [exact Na|]. apply nth_error_Some. congruence.
Qed.
Theorem delivered_given l d i k m : FRun F hst0 l d -> Delivered (conn_of l) Client i k m -> exists a, In ((i, k), a) (given_of l) /\ Renders a (events_of m).
Proof.
  intros R D. apply (generated_given _ _ _ _ _ R). destruct (front_wire _ _ R) as (A & _ & C). rewrite <- A in *. exact (delivered_said _ _ _ _ _ _ _ _ C D).
Qed.
(** What the client has read whole for a request is one response only. *)
Theorem delivered_once t who i k m m' : Delivered t who i k m -> Delivered t who i k m' -> m = m'.
Proof. intros [N _] [N' _]. congruence. Qed.

(** ** On the whole execution *)
Section Whole2.
Variables (G : program F) (cu : ccfg) (su : scfg).
Local Abbreviation Run := (PRun (F := F) G cu su hst0).
Definition down_conn (t : list (pev F)) := conn_of (down_ev t).
(** The client has read, whole, the [k]-th response on stream [i], and it
    is [a]. *)
Definition DeliveredAs2 (t : list (pev F)) (i k : nat) (a : answer2) : Prop := exists m, Delivered (down_conn t) Client i k m /\ Renders a (events_of m).
Lemma gives_given t s : Run t s -> map fst (gives t) = given_of (down_ev t).
Proof.
  induction 1 as [|t s e s' R IH S]; [reflexivity|]. unfold gives, given_of, down_ev in *. rewrite !flat_map_app, map_app, IH. f_equal. cbn [flat_map]. rewrite !app_nil_r.
  destruct S as [d ups e d' St N|d ups e d' srcs St N Fo| | | | |]; cbn [ev_down flat_map]; rewrite ?app_nil_r; try reflexivity; [symmetry; exact N|]. clear - Fo. induction Fo as [|x src l l' _ _ IH]; [reflexivity|]. cbn. f_equal. exact IH.
Qed.
Lemma run_down t s : Run t s -> FRun F hst0 (down_ev t) (p_dn s).
Proof. apply down_proj. Qed.
Theorem h2_origin t s i k m : Run t s -> Delivered (down_conn t) Client i k m ->
  exists a src t1 t2, Renders a (events_of m) /\ In (((i, k), a), src) (gives t) /\ t = t1 ++ t2 /\ GivenOf G t1 ((i, k), a) src.
Proof.
  intros R D. destruct (delivered_given _ _ _ _ _ (run_down _ _ R) D) as (a & I & Re). rewrite <- (gives_given _ _ R) in I. apply in_map_iff in I as ([x src] & E & I). cbn in E. subst x. exists a, src.
  enough (H : exists t1 t2, t = t1 ++ t2 /\ GivenOf G t1 ((i, k), a) src) by (destruct H as (t1 & t2 & E & H); exists t1, t2; auto). clear - R I. induction R as [|t s e s' R IH S]; [destruct I|].
  unfold gives in I. rewrite flat_map_app in I. apply in_app_or in I as [I|I]; [destruct (IH I) as (t1 & t2 & -> & H); exists t1, (t2 ++ [e]); rewrite app_assoc; auto|]. exists t, [e]. split; [reflexivity|].
  cbn [flat_map] in I. rewrite app_nil_r in I. destruct S as [d ups e d' St N|d ups e d' srcs St N Fo| | | | |]; try destruct I. clear - I Fo. induction Fo as [|x sr l l' H _ IH]; [destruct I|]. destruct I as [I|I]; [injection I as -> ->; exact H|exact (IH I)].
Qed.
(** The client's response on stream [i] was read upstream for a request
    that was made of the one on stream [i]. *)
Definition Right2 (t : list (pev F)) : Prop := forall i k a h, In (((i, k), a), OfHand h) (gives t) -> PickedFor F t h i.
Theorem right_delivered t s i k m : Run t s -> Right2 t -> Delivered (down_conn t) Client i k m ->
  exists a src, Renders a (events_of m) /\ In (((i, k), a), src) (gives t) /\
    forall h, src = OfHand h -> exists hd, nth_error (picks t) h = Some hd /\ MadeFor F t i (h_conn hd) (h_for hd).
Proof.
  intros R W D. destruct (h2_origin _ _ _ _ _ R D) as (a & src & _ & _ & Re & I & _ & _). exists a, src. split; [exact Re|]. split; [exact I|]. intros h ->. exact (W _ _ _ _ I).
Qed.
End Whole2.
End Front2.
