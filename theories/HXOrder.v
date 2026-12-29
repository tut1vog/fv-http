(** * HFX113 to HFX116 (file HXOrder): for which request a response is
      made, when it is written, and to which request it is credited

    A semantics of differences, as [HXWrite] and [HXReply] are; nothing of
    HF or HF-X is changed, and that an execution is here does not say that
    the RFC allows it.  RFC 9112 §9.3.2 has a server send its responses in
    the order in which the requests were received, and in [HXPledge.HRun],
    as in HF, the i-th answer written is by definition the one of the i-th
    request.  Here the two are apart:

    - [OMake j a ps]: the server has made the responses [ps] for the [j]-th
      entry [a] of its log.  This may be done in any order, and writes
      nothing;
    - [OGive j a i gs cl]: in the [i]-th turn it writes what was made for
      [j].  Which [j] may come next is a rule ([orule]): [in_order] is
      HF's, [each_once] any order without repetition;
    - [OSwitch a i gs]: it leaves HTTP with the answer to the [i]-th entry
      [a];
    - [OEv e]: any other event, as in [HXPledge.HRun]: with the client's
      reading of a header section, and with what the server holds of a
      response before the content.

    Three facts, each read off events of its own:
    - [Made_for t x j]: the response [x] was made for entry [j].  This is
      what the server did, and is not derived from the place of [x].
      [Made t x src] has [Some j] for it, or [None] if that entry is about
      no request ([HFSeq.asked]); where nothing is recorded it has neither;
    - [ri_group x], [ri_at x]: in which turn and where it was written;
    - [Credited t x i]: the client took just the octets of [x] for a
      response to its request [i].

    - [plain_run]: without the sources these are executions of [HRun], with
      any content allowed for an entry.  All that holds there under all
      rules ([HXReply.reply_lies], [reply_nums], [finals_in_turn], ...)
      holds here;
    - [order_std], [std_order]: with [in_order] they are the executions of
      [HRun] with the same rules, though responses are made in any order;
    - [made_once], [source_once], [source_some], [source_stays]: every
      response written has one source, which stays as it is;
    - [one_place]: an octet is of one response;
    - [made_before]: what is written was made before, for a request that
      had been taken;
    - [final_for_some], [in_order_final]: for which request the last
      response was given ([Final_for]);
    - [oexec]: an execution kept whole: the five rules, the one for header
      sections, the one for the order, both configurations, the events;
    - [once_each]: with [each_once] no two turns are of one request.

    What stays: there is a turn only for a request that was taken; a
    response begun before the content ([XsEarly]) is completed for the same
    request; and to leave HTTP ([XsSwitch]) is still for the entry whose
    turn it is.  No condition here speaks of safety. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The execution (HFX113) *)
(** The requests answered so far, turn by turn, and the one to come. *)
Definition orule := list nat -> nat -> Prop.
Definition in_order : orule := fun given j => j = len given.
Definition each_once : orule := fun given j => ~ In j given.
Definition OWithin (o o' : orule) : Prop := forall given j, o given j -> o' given j.

Inductive oev := OEv (e : hev) | OMake (j : nat) (a : entry) (ps : pieces) | OGive (j : nat) (a : entry) (i : nat) (gs : list rinst) (cl : bool) | OSwitch (a : entry) (i : nat) (gs : list rinst).
Record ost := mkOst { o_two : cconn * sconn; o_made : list (nat * entry * pieces); o_given : list nat }.
Definition ofresh : ost := mkOst jfresh [] [].
Definition is_answer (e : hev) : bool := match e with HX (XsAnswer _ _ _) | HX (XsSwitch _ _) => true | _ => false end.

Inductive OStep (hd : hrule) (g : rules) (o : orule) (c : ccfg) (d : scfg) (x : ost) : oev -> ost -> Prop :=
| OS_ev e b' : is_answer e = false -> HStep hd g c d (o_two x) e b' -> OStep hd g o c d x (OEv e) (mkOst b' (o_made x) (o_given x))
| OS_switch a i gs b' : o (o_given x) i -> nth_error (s_log (snd (o_two x))) i = Some a -> HStep hd g c d (o_two x) (HX (XsSwitch i gs)) b' ->
    OStep hd g o c d x (OSwitch a i gs) (mkOst b' (o_made x) (o_given x ++ [i]))
| OS_make j a ps : nth_error (s_log (snd (o_two x))) j = Some a -> OStep hd g o c d x (OMake j a ps) (mkOst (o_two x) (o_made x ++ [(j, a, ps)]) (o_given x))
| OS_give j a i gs cl : let s := snd (o_two x) in
    In (j, a, pairs gs) (o_made x) -> o (o_given x) j -> (j = i \/ s_pre s = []) ->
    Placed s i gs -> s_write s = WOpen -> i < len (s_log s) -> nth_error (s_log s) j = Some a -> sr_answer (R_reply g) (sview s) a (pairs gs) cl ->
    Begins (s_all s) (c_out (fst (o_two x))) ->
    OStep hd g o c d x (OGive j a i gs cl) (mkOst (xapply (XsAnswer i gs cl) (o_two x)) (o_made x) (o_given x ++ [j])).
Inductive ORun (hd : hrule) (g : rules) (o : orule) (c : ccfg) (d : scfg) : list oev -> ost -> Prop :=
| OR_here : ORun hd g o c d [] ofresh
| OR_step t x e x' : ORun hd g o c d t x -> OStep hd g o c d x e x' -> ORun hd g o c d (t ++ [e]) x'.

Theorem order_more hd g o o' c d t x : OWithin o o' -> ORun hd g o c d t x -> ORun hd g o' c d t x.
Proof.
  intros W. induction 1 as [|t x e x' _ IH S]; [constructor|]. econstructor; [exact IH|].
  destruct S; [apply OS_ev|apply OS_switch|apply OS_make|eapply OS_give]; eauto.
Qed.
Lemma order_within : forall hd g c d t x, ORun hd g in_order c d t x -> ORun hd g in_order c d t x /\ o_given x = seq 0 (len (o_given x)).
Proof.
  intros hd g c d t x R. split; [exact R|]. induction R as [|t x e x' _ IH S]; [reflexivity|].
  destruct S as [e b' _ _|a i gs b' T _ _|j a ps _|j a i gs cl s _ T _ _ _ _ _ _ _]; cbn [o_given]; try exact IH.
  - rewrite length_app, seq_app, <- IH. cbn. f_equal. f_equal. exact T.
  - rewrite length_app, seq_app, <- IH. cbn. f_equal. f_equal. exact T.
Qed.

(** ** Without the sources (HFX114) *)
Definition ev_plain (e : oev) : list hev := match e with OEv e => [e] | OMake _ _ _ => [] | OGive _ _ i gs cl => [HX (XsAnswer i gs cl)] | OSwitch _ i gs => [HX (XsSwitch i gs)] end.
Definition plain (t : list oev) : list hev := flat_map ev_plain t.
Definition loosen (g : rules) : rules := mkRules (R_write g) (R_read g) (R_recv g) (mkSrule (fun _ _ _ _ => True) (sr_switch (R_reply g)) (sr_early (R_reply g))) (R_last g).
(** The same without the entries of [HXPledge], which only record. *)
Definition wire (t : list oev) : list xev := strip (plain t).
Lemma hstep_more hd g g' c d b e b' : GWithin g g' -> HStep hd g c d b e b' -> HStep hd g' c d b e b'.
Proof.
  intros W. destruct e as [e|x cl f|i h a]; cbn [HStep]; [| |auto].
  - intros (E & S). split; [exact E|exact (gstep_more _ _ _ _ _ _ _ W S)].
  - intros (S & q & M & F). split; [exact (gstep_more _ _ _ _ _ _ _ W S)|]. exists q. split; [exact M|]. destruct W as (_ & _ & _ & _ & _ & _ & L). exact (L _ _ _ F).
Qed.
Lemma loose_within g : GWithin g (loosen g).
Proof. unfold GWithin, WWithin, Within, KWithin, SWithin, LWithin, loosen. cbn. repeat split; tauto. Qed.
Theorem plain_run hd g o c d t x : ORun hd g o c d t x -> HRun hd (loosen g) c d (plain t) (o_two x) /\ len (o_given x) = s_done (snd (o_two x)).
Proof.
  induction 1 as [|t x e x' _ (IH & L) S]; [split; [constructor|reflexivity]|]. unfold plain in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
  destruct S as [e b' A S|a i gs b' T N S|j a ps J|j a i gs cl s M T P Pl W Lt N C B]; cbn [ev_plain o_two o_given].
  - split; [econstructor; [exact IH|exact (hstep_more _ _ _ _ _ _ _ _ (loose_within g) S)]|]. pose proof (step_state _ _ _ _ _ _ _ S) as St.
    destruct e as [e| |]; [destruct e|..]; try discriminate A; destruct St as (-> & _); exact L.
  - split; [econstructor; [exact IH|exact (hstep_more _ _ _ _ _ _ _ _ (loose_within g) S)]|]. destruct (step_state _ _ _ _ _ _ _ S) as (-> & _). rewrite length_app, L. cbn. lia.
  - rewrite app_nil_r. auto.
  - split; [|rewrite length_app, L; cbn; lia]. econstructor; [exact IH|]. split; [reflexivity|]. split; [|split; [exact B|reflexivity]]. cbn [Gives]. split; [exact Pl|]. split; [exact W|].
    destruct Pl as (_ & -> & _). apply nth_error_Some in Lt. fold s. destruct (nth_error (s_log s) (s_done s)) as [a0|]; [|now destruct Lt]. exists a0. split; [reflexivity|exact I].
Qed.

(** With the order of HF: the rules themselves, and back. *)
Theorem order_std hd g c d t x : ORun hd g in_order c d t x -> HRun hd g c d (plain t) (o_two x).
Proof.
  induction 1 as [|t x e x' R IH S]; [constructor|]. pose proof (proj2 (plain_run _ _ _ _ _ _ _ R)) as L. unfold plain in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
  destruct S as [e b' A S|a i gs b' T N S|j a ps J|j a i gs cl s M T P Pl W Lt N C B]; cbn [ev_plain o_two].
  - econstructor; [exact IH|exact S].
  - econstructor; [exact IH|exact S].
  - rewrite app_nil_r. exact IH.
  - econstructor; [exact IH|]. split; [reflexivity|]. split; [|split; [exact B|reflexivity]]. cbn [Gives]. split; [exact Pl|]. split; [exact W|]. unfold in_order in T. fold s in L. rewrite L in T. subst j. exists a. auto.
Qed.
(** Each answer is made just before it is written. *)
Definition ev_sourced (l : list entry) (e : hev) : list oev := match e with HX (XsAnswer i gs cl) => let a := nth i l (Idled []) in [OMake i a (pairs gs); OGive i a i gs cl]
  | HX (XsSwitch i gs) => [OSwitch (nth i l (Idled [])) i gs] | e => [OEv e] end.
Definition ev_entry (e : hev) : list entry := match e with HX (XsTake _ a _ _ _ _) => [a] | _ => [] end.
Fixpoint sourced_from (l : list entry) (t : list hev) : list oev := match t with [] => [] | e :: t => ev_sourced l e ++ sourced_from (l ++ ev_entry e) t end.
Definition sourced : list hev -> list oev := sourced_from [].
Lemma sourced_app t t' : forall l, sourced_from l (t ++ t') = sourced_from l t ++ sourced_from (l ++ flat_map ev_entry t) t'.
Proof. induction t as [|e t IH]; intros l; cbn [app sourced_from flat_map]; [now rewrite app_nil_r|]. now rewrite IH, <- !app_assoc. Qed.
Lemma entries_log t b hd g c d : HRun hd g c d t b -> flat_map ev_entry t = s_log (snd b).
Proof.
  intros R. destruct (reply_nums _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R)) as (_ & _ & <- & _). unfold takes. clear R. induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t) at 2. rewrite strip_app, flat_map_app, map_app, <- IH. cbn [flat_map]. f_equal. destruct e as [e| |]; [destruct e|..]; reflexivity.
Qed.
Lemma plain_sourced t : plain (sourced t) = t.
Proof. unfold plain, sourced. generalize (@nil entry). induction t as [|e t IH]; intros l; [reflexivity|]. cbn [sourced_from]. rewrite flat_map_app, IH. destruct e as [e| |]; [destruct e|..]; reflexivity. Qed.
Theorem std_order hd g c d t b : HRun hd g c d t b -> exists x, ORun hd g in_order c d (sourced t) x /\ o_two x = b.
Proof.
  induction 1 as [|t b e b' G0 (x & R & <-) S]; [exists ofresh; split; [constructor|reflexivity]|]. unfold sourced. rewrite sourced_app. cbn [sourced_from app]. rewrite app_nil_r, (entries_log _ _ _ _ _ _ G0). fold (sourced t).
  pose proof (proj2 (plain_run _ _ _ _ _ _ _ R)) as L. destruct (is_answer e) eqn:A.
  - destruct e as [e| |]; try discriminate A. destruct e; try discriminate A.
    2: { pose proof S as (_ & ((_ & E1 & _) & _ & a & N & _) & _). subst i. eexists. cbn [ev_sourced]. rewrite (nth_error_nth _ _ (Idled []) N).
      split; [econstructor; [exact R|apply (OS_switch hd g in_order c d x a _ gs b'); [unfold in_order; symmetry; exact L|exact N|exact S]]|reflexivity]. }
    destruct S as (_ & (Pl & W & a & N & C) & B & ->). cbn [server_ev] in B. pose proof (proj1 (proj2 Pl)) as Ei. subst i. set (s := snd (o_two x)) in *.
    assert (Lt : s_done s < len (s_log s)) by (apply nth_error_Some; congruence).
    set (x1 := mkOst (o_two x) (o_made x ++ [(s_done s, a, pairs gs)]) (o_given x)).
    assert (R1 : ORun hd g in_order c d (sourced t ++ [OMake (s_done s) a (pairs gs)]) x1) by (econstructor; [exact R|now apply OS_make]).
    eexists. cbn [ev_sourced]. cbn zeta. rewrite (nth_error_nth _ _ (Idled []) N). change [OMake (s_done s) a (pairs gs); OGive (s_done s) a (s_done s) gs cl] with ([OMake (s_done s) a (pairs gs)] ++ [OGive (s_done s) a (s_done s) gs cl]). rewrite app_assoc.
    split; [econstructor; [exact R1|eapply (OS_give hd g in_order c d x1 (s_done s) a (s_done s) gs cl)]|reflexivity]; try assumption.
    + apply in_or_app. right. now left.
    + unfold in_order. symmetry. exact L.
    + now left.
  - assert (E : ev_sourced (s_log (snd (o_two x))) e = [OEv e]) by (destruct e as [e| |]; [destruct e|..]; try discriminate A; reflexivity). rewrite E. eexists. split; [econstructor; [exact R|apply (OS_ev hd g in_order c d x e b' A); exact S]|reflexivity].
Qed.

(** ** Three facts (HFX115) *)
Definition ev_made (e : oev) : list (rinst * (nat * bool)) := match e with
  | OGive j a _ gs _ => map (fun x => (x, (j, asked a))) gs
  | OSwitch a i gs => map (fun x => (x, (i, asked a))) gs
  | OEv (HEarly x _ _) => [(x, (ri_group x, true))]
  | _ => [] end.
Definition Made_for (t : list oev) (x : rinst) (j : nat) : Prop := exists b, In (x, (j, b)) (flat_map ev_made t).
Definition Made (t : list oev) (x : rinst) (src : option nat) : Prop := exists j b, In (x, (j, b)) (flat_map ev_made t) /\ src = if b then Some j else None.
Definition Credited (t : list oev) (x : rinst) (i : nat) : Prop := exists r f m, In (XcRead i r (ri_at x) (ri_at x + len (ri_text x)) f m) (wire t).

Lemma is_answer_gens e : (exists hd g c d b b', HStep hd g c d b e b') -> is_answer e = false -> map fst (ev_made (OEv e)) = gens (strip [e]).
Proof.
  intros (hd & g & c & d & b & b' & S) A. destruct e as [e| |]; [destruct e|..]; try discriminate A; try reflexivity. destruct S as (E & _). discriminate E.
Qed.
Lemma made_gens hd g o c d t x : ORun hd g o c d t x -> map fst (flat_map ev_made t) = gens (wire t).
Proof.
  induction 1 as [|t x e x' _ IH S]; [reflexivity|]. unfold wire, gens, plain in *. rewrite !flat_map_app, strip_app, flat_map_app, map_app, IH. f_equal. cbn [flat_map]. rewrite !app_nil_r.
  destruct S as [e b' A S|a i gs b' _ _ _|j a ps _|j a i gs cl]; cbn [ev_plain].
  - apply is_answer_gens; [eauto 8|exact A].
  - cbn. rewrite map_map, app_nil_r. apply map_id.
  - reflexivity.
  - cbn. rewrite map_map, app_nil_r. apply map_id.
Qed.
(** Every response written has a source, and only one. *)
Theorem made_some hd g o c d t y x : ORun hd g o c d t y -> In x (gens (wire t)) -> exists j, Made_for t x j.
Proof. intros R I. rewrite <- (made_gens _ _ _ _ _ _ _ R) in I. apply in_map_iff in I as ([x' [j b]] & <- & I). exists j, b. exact I. Qed.
Lemma source_one hd g o c d t y x v v' : ORun hd g o c d t y -> In (x, v) (flat_map ev_made t) -> In (x, v') (flat_map ev_made t) -> v = v'.
Proof.
  intros R. destruct (reply_keys _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R)))) as (N & _). fold (wire t) in N. rewrite <- (made_gens _ _ _ _ _ _ _ R), map_map in N.
  revert N. generalize (flat_map ev_made t) as l. induction l as [|[x0 j0] l IH]; [intros _ []|]. cbn [map fst]. intros N. inversion N as [|? ? Nx Nl]; subst.
  assert (No : forall k, In (x0, k) l -> False) by (intros k K; apply Nx; apply in_map_iff; exists (x0, k); auto).
  intros [E|I] [E'|I']; [congruence|injection E as -> ->; destruct (No _ I')|injection E' as -> ->; destruct (No _ I)|exact (IH Nl I I')].
Qed.
Theorem made_once hd g o c d t y x j j' : ORun hd g o c d t y -> Made_for t x j -> Made_for t x j' -> j = j'.
Proof. intros R (b & I) (b' & I'). pose proof (source_one _ _ _ _ _ _ _ _ _ _ R I I'). congruence. Qed.
Theorem source_once hd g o c d t y x v v' : ORun hd g o c d t y -> Made t x v -> Made t x v' -> v = v'.
Proof. intros R (j & b & I & ->) (j' & b' & I' & ->). pose proof (source_one _ _ _ _ _ _ _ _ _ _ R I I') as E. injection E as -> ->. reflexivity. Qed.
(** The mark is that of the entry of the log ([HFSeq.asked]), whichever
    way the response was given.  Only one given before the content has no
    entry yet; there the server is in a request, whose header section it
    has read. *)
Lemma log_nth hd g c d t t' b b' j a : HRun hd g c d t b -> HRun hd g c d (t ++ t') b' -> nth_error (s_log (snd b)) j = Some a -> nth_error (s_log (snd b')) j = Some a.
Proof.
  intros R R' N. rewrite <- (entries_log _ _ _ _ _ _ R) in N. rewrite <- (entries_log _ _ _ _ _ _ R'), flat_map_app, nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
Qed.
Theorem source_asked hd g o c d t y x j b : ORun hd g o c d t y -> In (x, (j, b)) (flat_map ev_made t) ->
  (exists a, nth_error (s_log (snd (o_two y))) j = Some a /\ b = asked a) \/
  (b = true /\ j = ri_group x /\ exists t1 cl f t2 y1 q, t = t1 ++ OEv (HEarly x cl f) :: t2 /\ ORun hd g o c d t1 y1 /\ s_mode (snd (o_two y1)) = Bodying q /\ j = len (s_log (snd (o_two y1)))).
Proof.
  intros R. induction R as [|t y e y' R IH S]; [intros []|]. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. intros [I|I]%in_app_or.
  - destruct (IH I) as [(a & N & E)|(E & J & t1 & cl & f & t2 & y1 & q & -> & X)]; [left|right].
    + exists a. split; [|exact E]. pose proof (proj1 (plain_run _ _ _ _ _ _ _ R)) as P. pose proof (proj1 (plain_run _ _ _ _ _ _ _ (OR_step _ _ _ _ _ _ _ _ _ R S))) as P'. unfold plain in P'. rewrite flat_map_app in P'. exact (log_nth _ _ _ _ _ _ _ _ _ _ P P' N).
    + split; [exact E|]. split; [exact J|]. exists t1, cl, f, (t2 ++ [e]), y1, q. split; [now rewrite <- app_assoc|exact X].
  - assert (K : forall a, nth_error (s_log (snd (o_two y))) j = Some a -> nth_error (s_log (snd (o_two y'))) j = Some a).
    { intros a N. pose proof (proj1 (plain_run _ _ _ _ _ _ _ R)) as P. pose proof (proj1 (plain_run _ _ _ _ _ _ _ (OR_step _ _ _ _ _ _ _ _ _ R S))) as P'. unfold plain in P'. rewrite flat_map_app in P'. exact (log_nth _ _ _ _ _ _ _ _ _ _ P P' N). }
    destruct S as [e b' A S|a i gs b' T N S|j0 a ps J|j0 a i gs cl s M T P Pl W Lt N C B]; cbn [ev_made] in I.
    + destruct e as [e|x0 cl f|]; [destruct e; destruct I| |destruct I]. destruct I as [I|[]]. injection I as -> <- <-. right. destruct S as (S & q & M & _). destruct S as ((Pl & _) & _). destruct Pl as (_ & G1 & G2 & _).
      split; [reflexivity|]. split; [reflexivity|]. exists t, cl, f, [], y, q. split; [reflexivity|]. split; [exact R|]. split; [exact M|congruence].
    + apply in_map_iff in I as (x' & Ex & _). injection Ex as _ <- <-. left. exists a. split; [exact (K _ N)|reflexivity].
    + destruct I.
    + apply in_map_iff in I as (x' & Ex & _). injection Ex as _ <- <-. left. exists a. split; [exact (K _ N)|reflexivity].
Qed.
(** An entry about no request is the source of no response. *)
Corollary idle_no_source hd g o c d t y x j m : ORun hd g o c d t y -> nth_error (s_log (snd (o_two y))) j = Some (Idled m) -> Made_for t x j ->
  (forall cl f, ~ In (OEv (HEarly x cl f)) t) -> Made t x None /\ ~ Made t x (Some j).
Proof.
  intros R N (b & I) E. destruct (source_asked _ _ _ _ _ _ _ _ _ _ R I) as [(a & N' & ->)|(_ & _ & t1 & cl & f & t2 & y1 & q & -> & _)]; [|exfalso; apply (E cl f), in_or_app; right; now left].
  assert (a = Idled m) by congruence. subst a. assert (M : Made t x None) by (exists j, false; auto). split; [exact M|]. intros M'. discriminate (source_once _ _ _ _ _ _ _ _ _ _ R M M').
Qed.
(** It is known if there is a response, and stays as it was. *)
Theorem source_some hd g o c d t y x : ORun hd g o c d t y -> (In x (gens (wire t)) <-> exists v, Made t x v).
Proof.
  intros R. split.
  - intros I. destruct (made_some _ _ _ _ _ _ _ _ R I) as (j & b & J). eexists. exists j, b. split; [exact J|reflexivity].
  - intros (v & j & b & I & _). rewrite <- (made_gens _ _ _ _ _ _ _ R). exact (in_map fst _ _ I).
Qed.
Theorem source_stays t t' x v : Made t x v -> Made (t ++ t') x v.
Proof. intros (j & b & I & E). exists j, b. split; [|exact E]. rewrite flat_map_app. apply in_or_app. now left. Qed.
(** At one place there is one response. *)
Theorem one_place hd g o c d t y x x' p : ORun hd g o c d t y -> In x (gens (wire t)) -> In x' (gens (wire t)) ->
  ri_at x <= p < ri_at x + len (ri_text x) -> ri_at x' <= p < ri_at x' + len (ri_text x') -> x = x'.
Proof.
  intros R I I' L L'. enough (E : IRsp x = IRsp x') by now injection E. assert (M : forall z, In z (gens (wire t)) -> In (IRsp z) (mades ToClient (wire t))).
  { intros z J. unfold gens in J. apply in_flat_map in J as (e & Ie & Je). unfold mades. apply in_flat_map. exists e. split; [exact Ie|]. destruct e; cbn in *; try contradiction; try (now apply in_map); destruct Je as [->|[]]; now left. }
  exact (tile_one _ _ _ _ p (proj1 (reply_lies _ _ _ ToClient _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R))))) (M _ I) (M _ I') L L').
Qed.
(** In the order of HF the source is the turn. *)
Theorem in_order_turn hd g c d t y x j : ORun hd g in_order c d t y -> Made_for t x j -> j = ri_group x.
Proof.
  intros R (v & I). revert I. induction R as [|t y e y' R IH S]; [intros []|]. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. intros [I|I]%in_app_or; [exact (IH I)|]. clear IH.
  pose proof (proj2 (plain_run _ _ _ _ _ _ _ R)) as L.
  assert (G : forall s i gs, Placed s i gs -> In x gs -> ri_group x = i).
  { intros s i gs (_ & _ & E) J. apply (in_map key) in J. rewrite E, insts_keys in J by (unfold news; now rewrite !length_map). apply in_map_iff in J as (n & J & _). unfold key in J. congruence. }
  destruct S as [e b' A S|a i gs b' T N S|j0 a ps J|j0 a i gs cl s M T P Pl W Lt N C B]; cbn [ev_made] in I.
  - destruct e as [e| |]; [destruct e|..]; try destruct I; [congruence|contradiction].
  - apply in_map_iff in I as (x' & Ex & I); injection Ex as -> -> _. destruct S as (_ & (Pl & _) & _). symmetry. exact (G _ _ _ Pl I).
  - destruct I.
  - apply in_map_iff in I as (x' & Ex & I); injection Ex as -> -> _. rewrite (G _ _ _ Pl I). unfold in_order in T. fold s in L. rewrite T, L. symmetry. exact (proj1 (proj2 Pl)).
Qed.
(** That the last response was given is said of a turn
    ([HXFinal.Server_final]); for which request it was, by its source.
    [Server_done], too, is of a turn. *)
Definition Final_for (t : list oev) (j : nat) : Prop := exists x, Server_last (plain t) (ri_group x) (ri_ord x) /\ Made_for t x j.
Theorem final_for_some hd g o c d t y i : ORun hd g o c d t y -> Server_final (plain t) i -> exists x j, ri_group x = i /\ Made_for t x j /\ Final_for t j.
Proof.
  intros R (n & L). destruct (final_given _ _ _ L) as (x & I & <- & <-). destruct (made_some _ _ _ _ _ _ _ _ R I) as (j & M). exists x, j. split; [reflexivity|]. split; [exact M|]. exists x. auto.
Qed.
Theorem in_order_final hd g c d t y j : ORun hd g in_order c d t y -> (Final_for t j <-> Server_final (plain t) j).
Proof.
  intros R. split.
  - intros (x & L & M). rewrite (in_order_turn _ _ _ _ _ _ _ _ R M). now exists (ri_ord x).
  - intros F. destruct (final_for_some _ _ _ _ _ _ _ _ R F) as (x & k & <- & M & K). now rewrite <- (in_order_turn _ _ _ _ _ _ _ _ R M).
Qed.
(** What is written in a turn was made before, for a request taken. *)
Lemma made_list hd g o c d t y : ORun hd g o c d t y -> forall j a ps, In (j, a, ps) (o_made y) -> In (OMake j a ps) t.
Proof.
  induction 1 as [|t y e y' _ IH S]; [intros j a ps []|]. intros j a ps I. apply in_or_app.
  destruct S; cbn [o_made] in I; try (left; now apply IH). apply in_app_or in I as [I|[I|[]]]; [left; now apply IH|right; left; congruence].
Qed.
Lemma order_split hd g o c d t t' y : ORun hd g o c d (t ++ t') y -> exists y0, ORun hd g o c d t y0.
Proof.
  revert y. induction t' as [|e t' IH] using rev_ind; intros y R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  inversion R as [E|t0 y0 e0 y1 R0 S E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> ->]. exact (IH _ R0).
Qed.
Theorem made_before hd g o c d t1 j a i gs cl t2 y : ORun hd g o c d (t1 ++ OGive j a i gs cl :: t2) y -> In (OMake j a (pairs gs)) t1 /\ exists tk, In tk (takes (wire t1)) /\ tk_num tk = j /\ tk_entry tk = a.
Proof.
  intros R. change (OGive j a i gs cl :: t2) with ([OGive j a i gs cl] ++ t2) in R. rewrite app_assoc in R. destruct (order_split _ _ _ _ _ _ _ _ R) as (y1 & R1). clear R.
  inversion R1 as [E|t0 y0 e0 y2 R0 S E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->]. inversion S as [| | |? ? ? ? ? s M T P Pl W Lt N C B]; subst. assert (N' : nth_error (s_log (snd (o_two y0))) j = Some a) by exact N.
  split; [exact (made_list _ _ _ _ _ _ _ R0 _ _ _ M)|]. destruct (reply_nums _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R0)))) as (_ & _ & Lg & Nm). fold (wire t1) in Lg, Nm.
  assert (Lj : j < len (takes (wire t1))) by (rewrite <- (length_map tk_entry), Lg; apply nth_error_Some; congruence).
  destruct (nth_error (takes (wire t1)) j) as [tk|] eqn:Nt; [|apply nth_error_None in Nt; lia]. exists tk. split; [exact (nth_error_In _ _ Nt)|]. pose proof (map_nth_error tk_entry _ _ Nt) as Ne. rewrite Lg in Ne.
  apply (map_nth_error tk_num) in Nt. rewrite Nm, nth_error_seq in Nt. destruct (j <? len (takes (wire t1))); [|discriminate Nt]. cbn [Nat.add] in Nt. split; congruence.
Qed.
(** The turns, each with its request. *)
Theorem once_each hd g c d t y : ORun hd g each_once c d t y -> NoDup (o_given y).
Proof.
  induction 1 as [|t y e y' _ IH S]; [constructor|]. destruct S as [e b' _ _|a i gs b' T _ _|j a ps _|j a i gs cl s _ T]; cbn [o_given]; [exact IH| |exact IH|].
  - apply NoDup_app; [exact IH|constructor; [intros []|constructor]|]. intros k K [<-|[]]. exact (T K).
  - apply NoDup_app; [exact IH|constructor; [intros []|constructor]|]. intros k K [<-|[]]. exact (T K).
Qed.

(** ** An execution with all it depends on
    As [HXPledge.exec], and the rule for the order.  [as_exec]: without
    the sources it is one of those; the sources are lost by that. *)
Record oexec := mkOexec { y_rules : rules; y_head : hrule; y_order : orule; y_client : ccfg; y_server : scfg; y_events : list oev }.
Definition ORuns (E : oexec) (x : ost) : Prop := ORun (y_head E) (y_rules E) (y_order E) (y_client E) (y_server E) (y_events E) x.
Definition as_exec (E : oexec) : exec := mkExec (loosen (y_rules E)) (y_head E) (y_client E) (y_server E) (plain (y_events E)).
Theorem as_exec_runs E x : ORuns E x -> Runs (as_exec E) (o_two x).
Proof. intros R. exact (proj1 (plain_run _ _ _ _ _ _ _ R)). Qed.
