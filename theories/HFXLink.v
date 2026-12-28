(** * HF-X-II (file HFXLink): the intermediary of [HFInterleave] has an
      execution history

    [HFInterleave.run] is HF's relation for an intermediary with one
    connection on each side.  It has no events.  Which request a request
    was made of, and which response a response, are two functions given
    with the relation ([route], [origin]), and a state is admitted only
    while they describe correct forwarding ([aligned]).

    - [interleave_history]: each of its runs has an execution
      ([HFXProxy.PRun]) through the same states, in which every request
      begun upstream is made of the one [route] names, every response
      generated downstream of the one [origin] names, and every thing
      named was taken in hand before;
    - [history_aligned]: in the other direction, [aligned] holds in every
      execution whose own records are forwarded as HF asks and put where
      they belong ([Proper]).  So what [run] takes for granted at every
      state is a property of a history, and [HFXPairEx] has histories
      without it.

    The steps below serve any relation on the same machines; [HXRef] uses
    them for REF's proxy. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFContext HFClient HFProxy HFGiven HFSeq HFServerRead HFServerConn HFClientConn HFConn HFDuplex HFMulti HFExpectConn HFRoles HFInterleave HFXRun HFXInst HFXProxy HFXHops.
Import ListNotations.

Set Default Goal Selector "!".

Lemma nth_find {A : Type} (l : list A) x : In x l -> exists k, nth_error l k = Some x.
Proof. apply In_nth_error. Qed.

(** What an event is, from what it changed. *)
Lemma begun_sent_step c d k s e k' s' q : XStep c d (k, s) e (k', s') -> c_sent k' = c_sent k ++ [q] -> exists u a, ev_begun e = [mkQinst (length (c_sent k)) q u a].
Proof.
  intros (_ & E & Fa)%xstep_parts Es. unfold xapply in E. cbn [fst snd] in E. injection E as -> _.
  destruct e; cbn [kapply with_mode c_sent] in Es; try (exfalso; apply (f_equal (@length _)) in Es; rewrite length_app in Es; cbn in Es; lia).
  apply app_inj_tail in Es as [_ <-]. destruct Fa as (-> & _). eexists _, _. reflexivity.
Qed.
Lemma begun_none c d k s e k' s' : XStep c d (k, s) e (k', s') -> c_sent k' = c_sent k -> ev_begun e = [].
Proof.
  intros (_ & E & _)%xstep_parts Es. unfold xapply in E. cbn [fst snd] in E. injection E as -> _.
  destruct e; try reflexivity. exfalso. cbn [kapply c_sent] in Es. apply (f_equal (@length _)) in Es. rewrite length_app in Es. cbn in Es. lia.
Qed.
Lemma begun_server e : server_ev e = true -> ev_begun e = [].
Proof. destruct e; intros E; try discriminate E; reflexivity. Qed.
Lemma gens_client e : server_ev e = false -> ev_gens e = [].
Proof. destruct e; intros E; try discriminate E; reflexivity. Qed.
Lemma kstep_sent c k k' : KStep c k k' -> c_sent k' = c_sent k \/ exists q, c_sent k' = c_sent k ++ [q].
Proof. destruct 1; try (destruct (interim_up _ _)); cbn [c_sent]; eauto. Qed.

(** ** Steps, with what they are made of *)
Section Steps.
Variables (cd cu : ccfg) (sd su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Implicit Types t : list (pev F).
Local Abbreviation Run := (PRun G cu su jfresh).

(** Everything the server shows at [s] was taken in hand. *)
Definition Held t (s : sconn) : Prop := forall k i v, shown (k, s) i v -> exists n, nth_error (holds t) n = Some (i, v).
Lemma held_more t t' s : Held t s -> Held (t ++ t') s.
Proof. intros H k i v S. destruct (H k i v S) as (n & N). exists n. rewrite (proj1 (records_kept F t t')). exact (nth_kept _ _ _ _ N). Qed.

(** Nothing but the intermediary's own acts of taking in hand. *)
Definition Quiet t : Prop := down_ev t = [] /\ (forall c, up_ev c t = []) /\ sends t = [] /\ gives t = [].
Lemma quiet_app t t' : Quiet t -> Quiet t' -> Quiet (t ++ t').
Proof.
  intros (A & B & C & D) (A' & B' & C' & D'). destruct (records_kept F t t') as (_ & _ & E3 & E4 & E5 & E6).
  split; [rewrite E5, A, A'; reflexivity|]. split; [intros c; rewrite E6, B, B'; reflexivity|]. split; [rewrite E3, C, C'; reflexivity|rewrite E4, D, D'; reflexivity].
Qed.

Lemma hold_new t b ups s : Run t (mkPst (F := F) b ups) -> Held t s -> SStep sd s (snd b) \/ snd b = s ->
  exists t', Run (t ++ t') (mkPst (F := F) b ups) /\ Quiet t' /\ picks t' = [] /\ Held (t ++ t') (snd b).
Proof.
  intros R H St.
  (* the last entry, if new *)
  assert (A : exists t1, Run (t ++ t1) (mkPst (F := F) b ups) /\ Quiet t1 /\ picks t1 = [] /\ forall i q, nth_error (s_log (snd b)) i = Some (Took q) -> exists n, nth_error (holds (t ++ t1)) n = Some (i, Whole q)).
  { assert (O : (s_log (snd b) = s_log s) \/ exists a, s_log (snd b) = s_log s ++ [a]).
    { destruct St as [St| ->]; [|auto]. destruct St; cbn [s_log]; eauto. }
    assert (Old : forall i q, nth_error (s_log s) i = Some (Took q) -> exists n, nth_error (holds t) n = Some (i, Whole q)) by (intros i q N; exact (H cfresh i (Whole q) N)).
    destruct O as [O|(a & O)].
    - exists []. rewrite app_nil_r, O. split; [exact R|]. split; [repeat split; reflexivity|]. split; [reflexivity|exact Old].
    - destruct a as [q|st m|m].
      + exists [PHold (F := F) (length (s_log s)) (Whole q)]. split; [|split; [repeat split; reflexivity|split; [reflexivity|]]].
        * eapply PR_step; [exact R|]. apply PS_hold. cbn. rewrite O, nth_error_app2, Nat.sub_diag by lia. reflexivity.
        * intros i q0 N. rewrite (proj1 (records_kept F t _)). rewrite O in N. apply nth_snoc in N as [N|[-> E]].
          -- destruct (Old _ _ N) as (n & Nn). exists n. exact (nth_kept _ _ _ _ Nn).
          -- injection E as ->. exists (length (holds t)). rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
      + exists []. rewrite app_nil_r, O. split; [exact R|]. split; [repeat split; reflexivity|]. split; [reflexivity|]. intros i q N. apply nth_snoc in N as [N|[_ E]]; [exact (Old _ _ N)|discriminate E].
      + exists []. rewrite app_nil_r, O. split; [exact R|]. split; [repeat split; reflexivity|]. split; [reflexivity|]. intros i q N. apply nth_snoc in N as [N|[_ E]]; [exact (Old _ _ N)|discriminate E]. }
  destruct A as (t1 & R1 & Q1 & P1 & H1).
  assert (B : (exists q, s_mode (snd b) = Bodying q) \/ forall q, s_mode (snd b) <> Bodying q) by (destruct (s_mode (snd b)); eauto; right; discriminate).
  destruct B as [(q & M)|M].
  - exists (t1 ++ [PHold (F := F) (length (s_log (snd b))) (Headed q)]). rewrite app_assoc. split; [eapply PR_step; [exact R1|]; apply PS_hold; split; [reflexivity|exact M]|].
    split; [apply quiet_app; [exact Q1|repeat split; reflexivity]|]. split; [destruct (records_kept F t1 [PHold (F := F) (length (s_log (snd b))) (Headed q)]) as (_ & E & _); rewrite E, P1; reflexivity|].
    intros k i [q0|q0] S; rewrite (proj1 (records_kept F (t ++ t1) _)); cbn [shown snd] in S.
    + destruct S as [-> S]. rewrite M in S. injection S as <-. exists (length (holds (t ++ t1))). rewrite nth_error_app2, Nat.sub_diag by lia. reflexivity.
    + destruct (H1 _ _ S) as (n & N). exists n. exact (nth_kept _ _ _ _ N).
  - exists t1. split; [exact R1|]. split; [exact Q1|]. split; [exact P1|]. intros k i [q0|q0] S; cbn [shown snd] in S; [destruct S as [_ S]; destruct (M _ S)|exact (H1 _ _ S)].
Qed.

(** What a source names is the thing meant. *)
Definition Named t (src : source) (o : option hand) : Prop :=
  match src, o with Own, None => True | OfHand k, Some h => nth_error (picks t) k = Some h | _, _ => False end.
Definition Just t ups (x : rinst) (o : option hand) : Prop :=
  match o with None => g_own G x | Some h => PickOk t ups h /\ g_pass G h x end.
Lemma named_more t t' src o : Named t src o -> Named (t ++ t') src o.
Proof. destruct src, o; cbn; auto. destruct (records_kept F t t') as (_ & E & _). rewrite E. apply nth_kept. Qed.
Lemma pickok_quiet t t' ups h : (forall c, up_ev c t' = []) -> PickOk t ups h -> PickOk (t ++ t') ups h.
Proof.
  intros Q (k & s & A & B & C). exists k, s. split; [exact A|]. split; [exact B|]. destruct (h_view h); [|exact C].
  destruct (records_kept F t t') as (_ & _ & _ & _ & _ & E). rewrite E, Q, app_nil_r. exact C.
Qed.

Lemma pick_all t b ups (W : rinst -> option hand -> Prop) xs : Run t (mkPst (F := F) b ups) -> (forall x, In x xs -> exists o, W x o /\ Just t ups x o) ->
  exists t' srcs, Run (t ++ t') (mkPst (F := F) b ups) /\ Quiet t' /\ holds t' = [] /\ Forall2 (GivenOf G (t ++ t')) xs srcs /\ forall x src, In (x, src) (combine xs srcs) -> exists o, W x o /\ Named (t ++ t') src o.
Proof.
  intros R. induction xs as [|x xs IH]; intros H.
  - exists [], []. rewrite app_nil_r. split; [exact R|]. split; [repeat split; reflexivity|]. split; [reflexivity|]. split; [constructor|]. intros x src [].
  - destruct (IH (fun y I => H y (or_intror I))) as (t1 & srcs & R1 & Q1 & H1 & G1 & N1). destruct (H x (or_introl eq_refl)) as ([h|] & Wx & J).
    + destruct J as [P C]. set (t2 := [PPick (F := F) h]). exists (t1 ++ t2), (OfHand (length (picks (t ++ t1))) :: srcs). rewrite app_assoc.
      assert (Nh : nth_error (picks ((t ++ t1) ++ t2)) (length (picks (t ++ t1))) = Some h).
      { destruct (records_kept F (t ++ t1) t2) as (_ & E & _). rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity. }
      split; [eapply PR_step; [exact R1|]; apply PS_pick; exact (pickok_quiet _ _ _ _ (proj1 (proj2 Q1)) P)|].
      split; [apply quiet_app; [exact Q1|repeat split; reflexivity]|]. split; [rewrite (proj1 (records_kept F t1 t2)), H1; reflexivity|]. split.
      * constructor; [exists h; auto|]. clear - G1. induction G1; constructor; [apply givenof_more; assumption|assumption].
      * intros y src [E|I]; [injection E as <- <-; exists (Some h); split; [exact Wx|exact Nh]|]. destruct (N1 _ _ I) as (o & Wo & No). exists o. split; [exact Wo|apply named_more; exact No].
    + exists t1, (Own :: srcs). split; [exact R1|]. split; [exact Q1|]. split; [exact H1|]. split; [constructor; [exact J|exact G1]|].
      intros y src [E|I]; [injection E as <- <-; exists None; split; [exact Wx|exact Logic.I]|exact (N1 _ _ I)].
Qed.

(** A step of the downstream connection. *)
Lemma down_on t b b' ups e (W : rinst -> option hand -> Prop) : Run t (mkPst (F := F) b ups) -> Held t (snd b) -> XStep cd sd b e b' ->
  (forall x, In x (ev_gens e) -> exists o, W x o /\ Just t ups x o) ->
  exists t', Run (t ++ t') (mkPst (F := F) b' ups) /\ down_ev t' = [e] /\ (forall c, up_ev c t' = []) /\ sends t' = [] /\
    (forall x src, In (x, src) (gives t') -> exists o, W x o /\ Named (t ++ t') src o) /\ Held (t ++ t') (snd b').
Proof.
  intros R H X J. destruct (pick_all _ _ _ _ _ R J) as (t1 & srcs & R1 & Q1 & _ & G1 & N1).
  assert (Y : exists e1, PStep G cu su (t ++ t1) (mkPst (F := F) b ups) e1 (mkPst (F := F) b' ups) /\ ev_down F e1 = [e] /\ (forall c, ev_up F c e1 = []) /\ sends [e1] = [] /\
    forall x src, In (x, src) (gives [e1]) -> In (x, src) (combine (ev_gens e) srcs)).
  { assert (D : ev_gens e = [] \/ ev_gens e <> []) by (destruct (ev_gens e); [left; reflexivity|right; discriminate]). destruct D as [D|D].
    - exists (PDown (F := F) e). split; [apply PS_down; assumption|]. repeat (split; [reflexivity|]). intros x src [].
    - exists (PGive (F := F) e srcs). split; [apply PS_give; assumption|]. repeat (split; [reflexivity|]). intros x src I. unfold gives in I. cbn [flat_map] in I. rewrite app_nil_r in I. exact I. }
  destruct Y as (e1 & S1 & D1 & U1 & Sn1 & Gv1). pose proof (PR_step _ _ _ _ _ _ _ _ _ R1 S1) as R2.
  assert (St : SStep sd (snd b) (snd b') \/ snd b' = snd b) by (pose proof (xstep_acts _ _ _ _ _ X) as A; destruct (server_ev e); [left; exact (proj1 (proj2 A))|right; exact (proj1 A)]).
  destruct (hold_new _ _ _ (snd b) R2 (held_more _ _ _ (held_more _ _ _ H)) St) as (t3 & R3 & Q3 & P3 & H3).
  exists (t1 ++ [e1] ++ t3). rewrite !app_assoc in *. split; [exact R3|]. destruct Q1 as (A1 & B1 & C1 & E1), Q3 as (A3 & B3 & C3 & E3).
  destruct (records_kept F (t1 ++ [e1]) t3) as (_ & _ & Z3 & Z4 & Z5 & Z6). destruct (records_kept F t1 [e1]) as (_ & _ & Y3 & Y4 & Y5 & Y6).
  split; [rewrite Z5, Y5, A1, A3, app_nil_r; cbn; rewrite app_nil_r; exact D1|]. split; [intros c; rewrite Z6, Y6, B1, B3, app_nil_r; cbn; rewrite app_nil_r; apply U1|].
  split; [rewrite Z3, Y3, C1, C3, app_nil_r; exact Sn1|]. split; [|exact H3].
  intros x src I. rewrite Z4, Y4, E1, E3, app_nil_r in I. destruct (N1 _ _ (Gv1 _ _ I)) as (o & Wo & No). exists o. split; [exact Wo|]. apply named_more, named_more. exact No.
Qed.

(** A step of an upstream connection. *)
Lemma up_on t d l b b' m e (W : qinst -> nat -> Prop) : Run t (mkPst (F := F) d (l ++ b :: m)) -> XStep cu su b e b' ->
  (forall x, In x (ev_begun e) -> exists n i v, W x i /\ nth_error (holds t) n = Some (i, v) /\ g_send G v (qi_req x)) ->
  exists e1, Run (t ++ [e1]) (mkPst (F := F) d (l ++ b' :: m)) /\ ev_down F e1 = [] /\ (forall c, ev_up F c e1 = if length l =? c then [e] else []) /\ gives [e1] = [] /\ holds [e1] = [] /\
    (forall y, In y (sends [e1]) -> sd_conn y = length l /\ exists n i v, sd_src y = Some n /\ nth_error (holds t) n = Some (i, v) /\ W (sd_inst y) i).
Proof.
  intros R X J. destruct (ev_begun e) as [|x xs] eqn:E.
  - exists (PUp (length l) e). split; [eapply PR_step; [exact R|]; apply PS_up; assumption|]. repeat (split; [reflexivity|]). intros y [].
  - pose proof (begun_one _ _ _ E). subst xs. destruct (J x (or_introl eq_refl)) as (n & i & v & Wx & N & C). exists (PSend (length l) e (Some n)).
    split; [eapply PR_step; [exact R|]; eapply PS_send; [exact X|exact E|exists i, v; auto]|]. repeat (split; [reflexivity|]).
    intros y I. unfold sends in I. cbn [flat_map] in I. rewrite app_nil_r, E in I. destruct I as [<-|[]]. cbn [sd_conn sd_inst sd_src]. split; [reflexivity|]. exists n, i, v. auto.
Qed.
End Steps.

(** ** [HFInterleave.run] *)
Section Interleave.
Variable p : link.
Local Abbreviation cd := (cli (down p)).
Local Abbreviation sd := (srv (down p)).
Local Abbreviation cu := (cli (up p)).
Local Abbreviation su := (srv (up p)).
Local Abbreviation F := (h1_front cd sd).

Definition asked_as (v : qview) : request := match v with Headed q | Whole q => q end.
(** Its program: what [p] asks of one message, and nothing of which one. *)
Definition link_program : program F := mkProgram F
  (fun v q' => forall rr, forward p AtServer AtClient MReq (asked_as v, q') rr)
  (fun _ => False)
  (fun h x => exists n u q, h_view h = Read n u /\ forward p AtClient AtServer MResp (q, h_req h) (u, ri_rsp x))
  (fun _ _ => False)
  (fun x => exists s, local_ok p s (ri_group x) (ri_ord x) (ri_rsp x)).

(** The records name what [route] and [origin] name. *)
Definition AsLinked (t : list (pev F)) : Prop :=
  (forall x src, In (x, src) (gives t) -> match origin p (ri_group x) (ri_ord x) with
     | LocalReply => src = Own
     | HFInterleave.Relayed j n => exists k h u, src = OfHand k /\ nth_error (picks t) k = Some h /\ h_conn h = 0 /\ h_for h = j /\ h_view h = Read n u end) /\
  (forall y, In y (sends t) -> exists k v, sd_src y = Some k /\ nth_error (holds t) k = Some (route p (qi_num (sd_inst y)), v)).
Definition hist_held (t : list (pev F)) (a : point) : Prop := forall s, In s (history a) -> Held cd sd t s.

Lemma observed_held t a i q : hist_held t a -> observed a i q -> exists n v, nth_error (holds t) n = Some (i, v) /\ asked_as v = q.
Proof.
  intros H [N|(-> & s & I & L & M)].
  - destruct (H _ (or_introl eq_refl) cfresh i (Whole q) N) as (n & Nn). exists n, (Whole q). auto.
  - destruct (H _ I cfresh _ (Headed q) (conj eq_refl M)) as (n & Nn). cbn [snd] in Nn. exists n, (Headed q). rewrite <- L. auto.
Qed.

Theorem interleave_history a b : run p a b -> exists t, PRun link_program cu su jfresh t (mkPst (F := F) (reader a, writer a) [(reader b, writer b)]) /\ AsLinked t.
Proof.
  intros R. enough (X : exists t, PRun link_program cu su jfresh t (mkPst (F := F) (reader a, writer a) [(reader b, writer b)]) /\ AsLinked t /\ hist_held t a) by (destruct X as (t & A & B & _); eauto).
  induction R as [Ro|a a' b R (t & Rt & [L1 L2] & H) M A|a b b' R (t & Rt & [L1 L2] & H) M A].
  - exists [POpen]. split; [exact (PR_step _ _ _ _ _ [] _ _ _ (PR_here _ _ _ _ _) (PS_open _ _ _ _ _ _ _))|]. split; [split; [intros x src []|intros y []]|].
    intros s [<-|[]] k i v S. destruct v as [q|q]; cbn in S; [destruct S as [_ S]; discriminate S|destruct i; discriminate S].
  - pose proof (proj1 (connections _ _ _ R)) as J. pose proof (proj1 (connections _ _ _ (HFInterleave.downstream _ _ _ _ R M A))) as J'.
    assert (X : exists e, XStep cd sd (reader a, writer a) e (reader a', writer a')) by (destruct M as [k k' s ss S|k s s' ss S _ _ _]; exact (xstep_lift _ _ _ _ J S)). destruct X as (e & X).
    pose (W := fun x o => match origin p (ri_group x) (ri_ord x) with LocalReply => o = None | HFInterleave.Relayed j n => exists h u, o = Some h /\ h_conn h = 0 /\ h_for h = j /\ h_view h = Read n u end).
    destruct (down_on cd cu sd su link_program t _ _ _ e W Rt (H _ (or_introl eq_refl)) X) as (t' & R' & D & U & Sn & Gv & Hd).
    { intros x I. pose proof (XR_step _ _ _ _ _ _ (h1_down _ _ _ _ _ _ _ Rt) X) as Xr. cbn [p_dn] in Xr.
      destruct (proj1 (gens_place _ _ _ _ _ Xr) x) as (ws & N1 & N2); [unfold gens; rewrite flat_snoc; apply in_or_app; right; exact I|].
      pose proof (replies _ _ _ A _ _ _ _ N1 N2) as Rp. unfold reply in Rp. subst W. cbn beta. destruct (origin p (ri_group x) (ri_ord x)) as [|j n].
      - exists None. split; [reflexivity|]. cbn. eauto.
      - destruct Rp as (_ & q & q' & u & _ & Nq & Nu & Fw). pose proof (proj1 (up_proj _ _ _ _ _ _ _ Rt) 0 _ eq_refl) as Xu. destruct (reads_got _ _ _ _ _ Xu) as (Eg & _).
        rewrite <- Eg, nth_error_map in Nu. destruct (nth_error (reads_in (up_ev 0 t)) n) as [y|] eqn:Ny; [|discriminate Nu]. injection Nu as Eo Er.
        exists (Some (mkHand 0 j (rd_from y) q' (Read n u))). split; [eexists _, _; repeat split|]. split.
        + exists (reader b), (writer b). split; [reflexivity|]. split; [exact Nq|]. cbn. exists (rd_to y), (rd_final y). rewrite Ny. destruct y. cbn in *. congruence.
        + exists n, u, q. auto. }
    destruct (records_kept F t t') as (E1 & E2 & E3 & E4 & _). exists (t ++ t'). split; [exact R'|]. split; [split|].
    + intros x src I. rewrite E4 in I. apply in_app_or in I as [I|I].
      * specialize (L1 _ _ I). destruct (origin p (ri_group x) (ri_ord x)) as [|j n]; [exact L1|]. destruct L1 as (k & h & u & Es & N & Z). exists k, h, u. rewrite E2. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact Z].
      * destruct (Gv _ _ I) as (o & Wo & No). subst W. cbn beta in Wo. destruct (origin p (ri_group x) (ri_ord x)) as [|j n].
        -- subst o. destruct src; try contradiction No. reflexivity.
        -- destruct Wo as (h & u & -> & Z). destruct src as [|k|k]; try contradiction No. exists k, h, u. auto.
    + intros y I. rewrite E3, Sn, app_nil_r in I. destruct (L2 _ I) as (k & v & Es & N). exists k, v. rewrite E1. split; [exact Es|exact (nth_kept _ _ _ _ N)].
    + intros s I. assert (Q : s = writer a' \/ In s (history a)) by (destruct M; cbn in I |- *; intuition). destruct Q as [->|Q]; [exact Hd|exact (held_more _ _ _ _ _ (H _ Q))].
  - pose proof (proj2 (connections _ _ _ R)) as J.
    assert (X : exists e, XStep cu su (reader b, writer b) e (reader b', writer b')) by (destruct M as [k k' s ss S|k s s' ss S _ _ _]; exact (xstep_lift _ _ _ _ J S)). destruct X as (e & X).
    destruct (up_on cd cu sd su link_program t _ [] _ _ [] e (fun x i => i = route p (qi_num x)) Rt X) as (e1 & R' & D & U & Gv & Ho & Sn).
    { intros x I. destruct (xstep_parts _ _ _ _ _ X) as (_ & Eb & Fa). unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as Ek _.
      destruct e; try contradiction I. destruct I as [<-|[]]. cbn [qi_req]. destruct Fa as (-> & _). cbn [fst] in *.
      assert (N : nth_error (c_sent (reader b')) (length (c_sent (reader b))) = Some q) by (rewrite Ek; cbn [kapply c_sent]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity).
      destruct (requests _ _ _ A _ _ N) as (q0 & O & Fw). destruct (observed_held _ _ _ _ H O) as (n & v & Nn & <-). exists n, (route p (length (c_sent (reader b)))), v. auto. }
    destruct (records_kept F t [e1]) as (E1 & E2 & E3 & E4 & _). exists (t ++ [e1]). split; [exact R'|]. split; [split|intros s I; exact (held_more _ _ _ _ _ (H _ I))].
    + intros x src I. rewrite E4, Gv, app_nil_r in I. specialize (L1 _ _ I). destruct (origin p (ri_group x) (ri_ord x)) as [|j n]; [exact L1|]. destruct L1 as (k & h & u & Es & N & Z). exists k, h, u. rewrite E2. split; [exact Es|]. split; [exact (nth_kept _ _ _ _ N)|exact Z].
    + intros y I. rewrite E3 in I. rewrite E1. apply in_app_or in I as [I|I].
      * destruct (L2 _ I) as (k & v & Es & N). exists k, v. split; [exact Es|exact (nth_kept _ _ _ _ N)].
      * destruct (Sn _ I) as (_ & n & i & v & Es & N & ->). exists n, v. split; [exact Es|exact (nth_kept _ _ _ _ N)].
Qed.

(** The other way.  [Proper]: every record is of the request and of the
    response that [route] and [origin] name, and the messages are as [p]
    asks; a response goes to the request that its own upstream request was
    made for.  All of it is about [t]; none of it is needed for [t] to be
    an execution.

    [aligned] looks at a state, and once a request is read whole it asks
    about the whole request, also for a message that was made when only the
    header section was there.  So the duty is asked of what is in hand and
    not overtaken ([current]); what the message was made of stays in the
    record as it was. *)
Definition current (s : sconn) (i : nat) (v : qview) : Prop := match v with Headed _ => i = length (s_log s) | Whole _ => True end.
Record Proper (t : list (pev F)) (s : sconn) : Prop := {
  pr_send : forall y, In y (sends t) -> exists k m v v', sd_src y = Some k /\ nth_error (holds t) k = Some (route p (qi_num (sd_inst y)), v') /\
    nth_error (holds t) m = Some (route p (qi_num (sd_inst y)), v) /\ current s (route p (qi_num (sd_inst y))) v /\
    forall rr, forward p AtServer AtClient MReq (asked_as v, qi_req (sd_inst y)) rr;
  pr_give : forall x src, In (x, src) (gives t) -> match origin p (ri_group x) (ri_ord x) with
    | LocalReply => local_ok p s (ri_group x) (ri_ord x) (ri_rsp x)
    | HFInterleave.Relayed j n => route p j = ri_group x /\ exists k h u m v, src = OfHand k /\ nth_error (picks t) k = Some h /\ h_conn h = 0 /\ h_for h = j /\ h_view h = Read n u /\
        nth_error (holds t) m = Some (ri_group x, v) /\ current s (ri_group x) v /\ forward p AtClient AtServer MResp (asked_as v, h_req h) (u, ri_rsp x) end }.

Lemma held_observed G t k s ups past m i v : PRun (F := F) G cu su jfresh t (mkPst (F := F) (k, s) ups) ->
  (forall t1 t2, t = t1 ++ t2 -> In (snd (replay (down_ev t1))) (s :: past)) -> nth_error (holds t) m = Some (i, v) -> current s i v -> observed (Pt k s past) i (asked_as v).
Proof.
  intros R H N Cu. destruct (hold_cause _ _ _ _ _ _ _ _ _ _ R N) as (t1 & t2 & [d ups1] & -> & _ & R1 & Sh). cbn [p_dn] in Sh.
  pose proof (h1_down _ _ _ _ _ _ _ R1) as D1. pose proof (h1_down _ _ _ _ _ _ _ R) as D. cbn [p_dn] in D, D1.
  pose proof (H _ _ eq_refl) as I. rewrite <- (xrun_state _ _ _ _ D1) in I. destruct v as [q|q]; cbn [f_shows h1_front shown asked_as current] in *.
  - destruct Sh as [Ei M]. right. split; [exact Cu|]. exists (snd d). auto.
  - left. destruct (records_kept F t1 (@PHold F i (Whole q) :: t2)) as (_ & _ & _ & _ & E & _). rewrite E in D. destruct (xrun_split _ _ _ _ _ D) as (b0 & R0 & J).
    rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ D1) in J. pose proof (proj1 (jrun_srun _ _ _ _ J)) as S. cbn [snd] in S.
    assert (Gr : Grows (s_log (snd d)) (s_log s)) by (clear - S; induction S as [|s1 s2 _ IH X]; [apply grows_refl|exact (grows_trans _ _ _ IH (proj1 (sstep_grows _ _ _ X)))]).
    exact (grows_nth _ _ _ _ Gr Sh).
Qed.
Theorem history_aligned G t k s k' s' past past' : PRun (F := F) G cu su jfresh t (mkPst (F := F) (k, s) [(k', s')]) -> Proper t s ->
  (forall t1 t2, t = t1 ++ t2 -> In (snd (replay (down_ev t1))) (s :: past)) -> aligned p (Pt k s past) (Pt k' s' past').
Proof.
  intros R [Ps Pg] H. pose proof (proj1 (up_proj _ _ _ _ _ _ _ R) 0 _ eq_refl) as Xu. pose proof (h1_down _ _ _ _ _ _ _ R) as Xd. constructor; cbn [reader writer].
  - intros j q' N. destruct (begun_nth _ _ _ _ _ _ _ Xu N) as (x & Nx & En & Eq). rewrite <- (sends_begun _ _ _ _ _ _ _ 0 R), nth_error_map in Nx.
    destruct (nth_error (filter _ (sends t)) j) as [y|] eqn:Ny; [|discriminate Nx]. injection Nx as <-. apply nth_error_In, filter_In in Ny as [Iy _].
    destruct (Ps _ Iy) as (_ & m & v & _ & _ & _ & Nm & Cu & Fw). rewrite En, Eq in *. exists (asked_as v). split; [exact (held_observed _ _ _ _ _ _ _ _ _ R H Nm Cu)|exact Fw].
  - intros i g h r Ng Nh. destruct (proj2 (gens_place _ _ _ _ _ Xd) _ _ _ _ Ng Nh) as (x & _ & Ix & <- & <- & <-).
    pose proof (h1_gives _ _ _ _ _ _ _ R) as Eg. assert (Ix' : In x (map fst (gives t))) by (rewrite Eg; exact Ix). apply in_map_iff in Ix' as ([x0 src] & E0 & I0). cbn [fst] in E0. subst x0.
    specialize (Pg _ _ I0). unfold reply. cbn [reader writer]. destruct (origin p (ri_group x) (ri_ord x)) as [|j n]; [exact Pg|].
    destruct Pg as (Er & k0 & hd & u & m & v & _ & Nk & Ec & Ej & Ev & Nm & Cu & Fw). split; [exact Er|].
    exists (asked_as v), (h_req hd), u. split; [exact (held_observed _ _ _ _ _ _ _ _ _ R H Nm Cu)|]. rewrite <- Er in *.
    split; [|split; [|exact Fw]].
    + destruct (pick_sent _ _ _ _ _ _ _ _ _ R Nk) as (y & Ny & _ & Qy). rewrite Ec, Ej in Ny. rewrite <- Qy. exact (proj1 (begun_back _ _ _ _ _ _ _ Xu Ny)).
    + destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ R Nk Ev) as (e & fin & Ny). rewrite Ec, Ej in Ny. rewrite <- (proj1 (reads_got _ _ _ _ _ Xu)), nth_error_map, Ny. reflexivity.
Qed.
End Interleave.
