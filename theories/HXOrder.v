(** * HFX113 to HFX116 (file HXOrder): for which request a response is
      made, when it is written, and to which request it is credited

    A semantics of differences, as [HXWrite] and [HXReply] are; nothing of
    HF or HF-X is changed, and that an execution is here does not say that
    the RFC allows it.  RFC 9112 §9.3.2 has a server send its responses in
    the order in which the requests were received, and in [HXReply.GRun],
    as in HF, the i-th answer written is by definition the one of the i-th
    request.  Here the two are apart:

    - [OMake j a ps]: the server has made the responses [ps] for the [j]-th
      entry [a] of its log.  This may be done in any order, and writes
      nothing;
    - [OGive j a i gs cl]: in the [i]-th turn it writes what was made for
      [j].  Which [j] may come next is a rule ([orule]): [in_order] is
      HF's, [each_once] any order without repetition;
    - [OEv e]: any other event, as in [GRun].

    Three facts, each read off events of its own:
    - [Made_for t x j]: the response [x] was made for entry [j].  This is
      what the server did, and is not derived from the place of [x].
      [Made t x src] has [Some j] for it, or [None] if that entry is about
      no request ([HFSeq.asked]); where nothing is recorded it has neither;
    - [ri_group x], [ri_at x]: in which turn and where it was written;
    - [Credited t x i]: the client took just the octets of [x] for a
      response to its request [i].

    - [plain_run]: without the sources these are executions of [GRun], with
      any content allowed for an entry.  All that holds there under all
      rules ([HXReply.reply_lies], [reply_nums], [finals_in_turn], ...)
      holds here;
    - [order_std], [std_order]: with [in_order] they are the executions of
      [GRun] with the same rules, though responses are made in any order;
    - [made_once], [source_once], [source_some], [source_stays]: every
      response written has one source, which stays as it is;
    - [one_place]: an octet is of one response;
    - [made_before]: what is written was made before, for a request that
      had been taken;
    - [once_each]: with [each_once] no two turns are of one request.

    What stays: there is a turn only for a request that was taken; a
    response begun before the content ([XsEarly]) is completed for the same
    request; and to leave HTTP ([XsSwitch]) is still for the entry whose
    turn it is.  No condition here speaks of safety. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFClientRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The execution (HFX113) *)
(** The requests answered so far, turn by turn, and the one to come. *)
Definition orule := list nat -> nat -> Prop.
Definition in_order : orule := fun given j => j = len given.
Definition each_once : orule := fun given j => ~ In j given.
Definition OWithin (o o' : orule) : Prop := forall given j, o given j -> o' given j.

Inductive oev := OEv (e : xev) | OMake (j : nat) (a : entry) (ps : pieces) | OGive (j : nat) (a : entry) (i : nat) (gs : list rinst) (cl : bool).
Record ost := mkOst { o_two : cconn * sconn; o_made : list (nat * entry * pieces); o_given : list nat }.
Definition ofresh : ost := mkOst jfresh [] [].
Definition is_answer (e : xev) : bool := match e with XsAnswer _ _ _ => true | _ => false end.
Definition turns (e : xev) : list nat := match e with XsSwitch i _ => [i] | _ => [] end.

Inductive OStep (g : rules) (o : orule) (c : ccfg) (d : scfg) (x : ost) : oev -> ost -> Prop :=
| OS_ev e b' : is_answer e = false -> (forall i, In i (turns e) -> o (o_given x) i) -> GStep g c d (o_two x) e b' ->
    OStep g o c d x (OEv e) (mkOst b' (o_made x) (o_given x ++ turns e))
| OS_make j a ps : nth_error (s_log (snd (o_two x))) j = Some a -> OStep g o c d x (OMake j a ps) (mkOst (o_two x) (o_made x ++ [(j, a, ps)]) (o_given x))
| OS_give j a i gs cl : let s := snd (o_two x) in
    In (j, a, pairs gs) (o_made x) -> o (o_given x) j -> (j = i \/ s_pre s = []) ->
    Placed s i gs -> s_write s = WOpen -> i < len (s_log s) -> nth_error (s_log s) j = Some a -> sr_answer (R_reply g) (sview s) a (pairs gs) cl ->
    Begins (s_all s) (c_out (fst (o_two x))) ->
    OStep g o c d x (OGive j a i gs cl) (mkOst (xapply (XsAnswer i gs cl) (o_two x)) (o_made x) (o_given x ++ [j])).
Inductive ORun (g : rules) (o : orule) (c : ccfg) (d : scfg) : list oev -> ost -> Prop :=
| OR_here : ORun g o c d [] ofresh
| OR_step t x e x' : ORun g o c d t x -> OStep g o c d x e x' -> ORun g o c d (t ++ [e]) x'.

Theorem order_more g o o' c d t x : OWithin o o' -> ORun g o c d t x -> ORun g o' c d t x.
Proof.
  intros W. induction 1 as [|t x e x' _ IH S]; [constructor|]. econstructor; [exact IH|].
  destruct S; [apply OS_ev|apply OS_make|eapply OS_give]; eauto.
Qed.
Lemma order_within : forall g c d t x, ORun g in_order c d t x -> ORun g in_order c d t x /\ o_given x = seq 0 (len (o_given x)).
Proof.
  intros g c d t x R. split; [exact R|]. induction R as [|t x e x' _ IH S]; [reflexivity|].
  destruct S as [e b' _ T _|j a ps _|j a i gs cl s _ T _ _ _ _ _ _ _]; cbn [o_given]; try exact IH.
  - destruct e; cbn [turns] in *; rewrite ?app_nil_r; try exact IH. rewrite length_app, seq_app, <- IH. cbn. f_equal. f_equal. exact (T _ (or_introl eq_refl)).
  - rewrite length_app, seq_app, <- IH. cbn. f_equal. f_equal. exact T.
Qed.

(** ** Without the sources (HFX114) *)
Definition ev_plain (e : oev) : list xev := match e with OEv e => [e] | OMake _ _ _ => [] | OGive _ _ i gs cl => [XsAnswer i gs cl] end.
Definition plain (t : list oev) : list xev := flat_map ev_plain t.
Definition loosen (g : rules) : rules := mkRules (R_write g) (R_read g) (R_recv g) (mkSrule (fun _ _ _ _ => True) (sr_switch (R_reply g)) (sr_early (R_reply g))) (R_last g).
Lemma loose_within g : GWithin g (loosen g).
Proof. unfold GWithin, WWithin, Within, KWithin, SWithin, LWithin, loosen. cbn. repeat split; tauto. Qed.
Theorem plain_run g o c d t x : ORun g o c d t x -> GRun (loosen g) c d (plain t) (o_two x) /\ len (o_given x) = s_done (snd (o_two x)).
Proof.
  induction 1 as [|t x e x' _ (IH & L) S]; [split; [constructor|reflexivity]|]. unfold plain in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
  destruct S as [e b' A T S|j a ps J|j a i gs cl s M T P Pl W Lt N C B]; cbn [ev_plain o_two o_given].
  - split; [econstructor; [exact IH|exact (gstep_more _ _ _ _ _ _ _ (loose_within g) S)]|]. destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _).
    destruct e; cbn [turns is_answer xapply sapply snd s_done] in *; rewrite ?app_nil_r; try exact L; [discriminate A|]. rewrite length_app, L. cbn. lia.
  - rewrite app_nil_r. auto.
  - split; [|rewrite length_app, L; cbn; lia]. econstructor; [exact IH|]. split; [|split; [exact B|reflexivity]]. cbn [Gives]. split; [exact Pl|]. split; [exact W|].
    destruct Pl as (_ & -> & _). apply nth_error_Some in Lt. fold s. destruct (nth_error (s_log s) (s_done s)) as [a0|]; [|now destruct Lt]. exists a0. split; [reflexivity|exact I].
Qed.

(** With the order of HF: the rules themselves, and back. *)
Theorem order_std g c d t x : ORun g in_order c d t x -> GRun g c d (plain t) (o_two x).
Proof.
  induction 1 as [|t x e x' R IH S]; [constructor|]. pose proof (proj2 (plain_run _ _ _ _ _ _ R)) as L. unfold plain in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r.
  destruct S as [e b' A T S|j a ps J|j a i gs cl s M T P Pl W Lt N C B]; cbn [ev_plain o_two].
  - econstructor; [exact IH|exact S].
  - rewrite app_nil_r. exact IH.
  - econstructor; [exact IH|]. split; [|split; [exact B|reflexivity]]. cbn [Gives]. split; [exact Pl|]. split; [exact W|]. unfold in_order in T. fold s in L. rewrite L in T. subst j. exists a. auto.
Qed.
(** Each answer is made just before it is written. *)
Definition ev_sourced (l : list entry) (e : xev) : list oev := match e with XsAnswer i gs cl => let a := nth i l (Idled []) in [OMake i a (pairs gs); OGive i a i gs cl] | e => [OEv e] end.
Definition ev_entry (e : xev) : list entry := match e with XsTake _ a _ _ _ _ => [a] | _ => [] end.
Fixpoint sourced_from (l : list entry) (t : list xev) : list oev := match t with [] => [] | e :: t => ev_sourced l e ++ sourced_from (l ++ ev_entry e) t end.
Definition sourced : list xev -> list oev := sourced_from [].
Lemma sourced_app t t' : forall l, sourced_from l (t ++ t') = sourced_from l t ++ sourced_from (l ++ flat_map ev_entry t) t'.
Proof. induction t as [|e t IH]; intros l; cbn [app sourced_from flat_map]; [now rewrite app_nil_r|]. now rewrite IH, <- !app_assoc. Qed.
Lemma entries_log t b g c d : GRun g c d t b -> flat_map ev_entry t = s_log (snd b).
Proof.
  intros R. destruct (reply_nums _ _ _ _ _ R) as (_ & _ & <- & _). unfold takes. clear R. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, <- IH. f_equal. destruct e; reflexivity.
Qed.
Lemma plain_sourced t : plain (sourced t) = t.
Proof. unfold plain, sourced. generalize (@nil entry). induction t as [|e t IH]; intros l; [reflexivity|]. cbn [sourced_from]. rewrite flat_map_app, IH. destruct e; reflexivity. Qed.
Theorem std_order g c d t b : GRun g c d t b -> exists x, ORun g in_order c d (sourced t) x /\ o_two x = b.
Proof.
  induction 1 as [|t b e b' G0 (x & R & <-) S]; [exists ofresh; split; [constructor|reflexivity]|]. unfold sourced. rewrite sourced_app. cbn [sourced_from app]. rewrite app_nil_r, (entries_log _ _ _ _ _ G0). fold (sourced t).
  pose proof (proj2 (plain_run _ _ _ _ _ _ R)) as L. destruct (is_answer e) eqn:A.
  - destruct e; try discriminate A. destruct S as ((Pl & W & a & N & C) & B & ->). cbn [server_ev] in B. pose proof (proj1 (proj2 Pl)) as Ei. subst i. set (s := snd (o_two x)) in *.
    assert (Lt : s_done s < len (s_log s)) by (apply nth_error_Some; congruence).
    set (x1 := mkOst (o_two x) (o_made x ++ [(s_done s, a, pairs gs)]) (o_given x)).
    assert (R1 : ORun g in_order c d (sourced t ++ [OMake (s_done s) a (pairs gs)]) x1) by (econstructor; [exact R|now apply OS_make]).
    eexists. cbn [ev_sourced]. cbn zeta. rewrite (nth_error_nth _ _ (Idled []) N). change [OMake (s_done s) a (pairs gs); OGive (s_done s) a (s_done s) gs cl] with ([OMake (s_done s) a (pairs gs)] ++ [OGive (s_done s) a (s_done s) gs cl]). rewrite app_assoc.
    split; [econstructor; [exact R1|eapply (OS_give g in_order c d x1 (s_done s) a (s_done s) gs cl)]|reflexivity]; try assumption.
    + apply in_or_app. right. now left.
    + unfold in_order. symmetry. exact L.
    + now left.
  - assert (E : ev_sourced (s_log (snd (o_two x))) e = [OEv e]) by (destruct e; try discriminate A; reflexivity). rewrite E. eexists. split; [econstructor; [exact R|apply (OS_ev g in_order c d x e b' A); [|exact S]]|reflexivity].
    intros i I. destruct e; cbn [turns] in I; try destruct I as [<-|[]]; try contradiction. destruct S as (((_ & E1 & _) & _) & _). unfold in_order. congruence.
Qed.

(** ** Three facts (HFX115) *)
Definition ev_made (e : oev) : list (rinst * (nat * bool)) := match e with
  | OGive j a _ gs _ => map (fun x => (x, (j, asked a))) gs
  | OEv (XsSwitch i gs) => map (fun x => (x, (i, true))) gs
  | OEv (XsEarly x _) => [(x, (ri_group x, true))]
  | _ => [] end.
Definition Made_for (t : list oev) (x : rinst) (j : nat) : Prop := exists b, In (x, (j, b)) (flat_map ev_made t).
Definition Made (t : list oev) (x : rinst) (src : option nat) : Prop := exists j b, In (x, (j, b)) (flat_map ev_made t) /\ src = if b then Some j else None.
Definition Credited (t : list oev) (x : rinst) (i : nat) : Prop := exists r f m, In (XcRead i r (ri_at x) (ri_at x + len (ri_text x)) f m) (plain t).

Lemma is_answer_gens e : is_answer e = false -> map fst (ev_made (OEv e)) = ev_gens e.
Proof. destruct e; try discriminate; intros _; try reflexivity. cbn. rewrite map_map. apply map_id. Qed.
Lemma made_gens g o c d t x : ORun g o c d t x -> map fst (flat_map ev_made t) = gens (plain t).
Proof.
  induction 1 as [|t x e x' _ IH S]; [reflexivity|]. unfold gens, plain in *. rewrite !flat_map_app, map_app, IH. f_equal. cbn [flat_map]. rewrite !app_nil_r.
  destruct S as [e b' A _ _|j a ps _|j a i gs cl]; cbn [ev_plain flat_map].
  - rewrite app_nil_r. exact (is_answer_gens _ A).
  - reflexivity.
  - cbn. rewrite map_map, app_nil_r. apply map_id.
Qed.
(** Every response written has a source, and only one. *)
Theorem made_some g o c d t y x : ORun g o c d t y -> In x (gens (plain t)) -> exists j, Made_for t x j.
Proof. intros R I. rewrite <- (made_gens _ _ _ _ _ _ R) in I. apply in_map_iff in I as ([x' [j b]] & <- & I). exists j, b. exact I. Qed.
Lemma source_one g o c d t y x v v' : ORun g o c d t y -> In (x, v) (flat_map ev_made t) -> In (x, v') (flat_map ev_made t) -> v = v'.
Proof.
  intros R. destruct (reply_keys _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ R))) as (N & _). rewrite <- (made_gens _ _ _ _ _ _ R), map_map in N.
  revert N. generalize (flat_map ev_made t) as l. induction l as [|[x0 j0] l IH]; [intros _ []|]. cbn [map fst]. intros N. inversion N as [|? ? Nx Nl]; subst.
  assert (No : forall k, In (x0, k) l -> False) by (intros k K; apply Nx; apply in_map_iff; exists (x0, k); auto).
  intros [E|I] [E'|I']; [congruence|injection E as -> ->; destruct (No _ I')|injection E' as -> ->; destruct (No _ I)|exact (IH Nl I I')].
Qed.
Theorem made_once g o c d t y x j j' : ORun g o c d t y -> Made_for t x j -> Made_for t x j' -> j = j'.
Proof. intros R (b & I) (b' & I'). pose proof (source_one _ _ _ _ _ _ _ _ _ R I I'). congruence. Qed.
Theorem source_once g o c d t y x v v' : ORun g o c d t y -> Made t x v -> Made t x v' -> v = v'.
Proof. intros R (j & b & I & ->) (j' & b' & I' & ->). pose proof (source_one _ _ _ _ _ _ _ _ _ R I I') as E. injection E as -> ->. reflexivity. Qed.
(** It is known if there is a response, and stays as it was. *)
Theorem source_some g o c d t y x : ORun g o c d t y -> (In x (gens (plain t)) <-> exists v, Made t x v).
Proof.
  intros R. split.
  - intros I. destruct (made_some _ _ _ _ _ _ _ R I) as (j & b & J). eexists. exists j, b. split; [exact J|reflexivity].
  - intros (v & j & b & I & _). rewrite <- (made_gens _ _ _ _ _ _ R). exact (in_map fst _ _ I).
Qed.
Theorem source_stays t t' x v : Made t x v -> Made (t ++ t') x v.
Proof. intros (j & b & I & E). exists j, b. split; [|exact E]. rewrite flat_map_app. apply in_or_app. now left. Qed.
(** At one place there is one response. *)
Theorem one_place g o c d t y x x' p : ORun g o c d t y -> In x (gens (plain t)) -> In x' (gens (plain t)) ->
  ri_at x <= p < ri_at x + len (ri_text x) -> ri_at x' <= p < ri_at x' + len (ri_text x') -> x = x'.
Proof.
  intros R I I' L L'. enough (E : IRsp x = IRsp x') by now injection E. assert (M : forall z, In z (gens (plain t)) -> In (IRsp z) (mades ToClient (plain t))).
  { intros z J. unfold gens in J. apply in_flat_map in J as (e & Ie & Je). unfold mades. apply in_flat_map. exists e. split; [exact Ie|]. destruct e; cbn in *; try contradiction; try (now apply in_map); destruct Je as [->|[]]; now left. }
  exact (tile_one _ _ _ _ p (proj1 (reply_lies _ _ _ ToClient _ _ (proj1 (plain_run _ _ _ _ _ _ R)))) (M _ I) (M _ I') L L').
Qed.
(** In the order of HF the source is the turn. *)
Theorem in_order_turn g c d t y x j : ORun g in_order c d t y -> Made_for t x j -> j = ri_group x.
Proof.
  intros R (v & I). revert I. induction R as [|t y e y' R IH S]; [intros []|]. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. intros [I|I]%in_app_or; [exact (IH I)|]. clear IH.
  pose proof (proj2 (plain_run _ _ _ _ _ _ R)) as L.
  assert (G : forall s i gs, Placed s i gs -> In x gs -> ri_group x = i).
  { intros s i gs (_ & _ & E) J. apply (in_map key) in J. rewrite E, insts_keys in J by (unfold news; now rewrite !length_map). apply in_map_iff in J as (n & J & _). unfold key in J. congruence. }
  destruct S as [e b' A T S|j0 a ps J|j0 a i gs cl s M T P Pl W Lt N C B]; cbn [ev_made] in I.
  - destruct e; try destruct I.
    + apply in_map_iff in I as (x' & Ex & I); injection Ex as -> -> _. destruct S as ((Pl & _) & _). symmetry. exact (G _ _ _ Pl I).
    + congruence.
    + contradiction.
  - destruct I.
  - apply in_map_iff in I as (x' & Ex & I); injection Ex as -> -> _. rewrite (G _ _ _ Pl I). unfold in_order in T. fold s in L. rewrite T, L. symmetry. exact (proj1 (proj2 Pl)).
Qed.
(** What is written in a turn was made before, for a request taken. *)
Lemma made_list g o c d t y : ORun g o c d t y -> forall j a ps, In (j, a, ps) (o_made y) -> In (OMake j a ps) t.
Proof.
  induction 1 as [|t y e y' _ IH S]; [intros j a ps []|]. intros j a ps I. apply in_or_app.
  destruct S; cbn [o_made] in I; try (left; now apply IH). apply in_app_or in I as [I|[I|[]]]; [left; now apply IH|right; left; congruence].
Qed.
Lemma order_split g o c d t t' y : ORun g o c d (t ++ t') y -> exists y0, ORun g o c d t y0.
Proof.
  revert y. induction t' as [|e t' IH] using rev_ind; intros y R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R.
  inversion R as [E|t0 y0 e0 y1 R0 S E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> ->]. exact (IH _ R0).
Qed.
Theorem made_before g o c d t1 j a i gs cl t2 y : ORun g o c d (t1 ++ OGive j a i gs cl :: t2) y -> In (OMake j a (pairs gs)) t1 /\ exists tk, In tk (takes (plain t1)) /\ tk_num tk = j /\ tk_entry tk = a.
Proof.
  intros R. change (OGive j a i gs cl :: t2) with ([OGive j a i gs cl] ++ t2) in R. rewrite app_assoc in R. destruct (order_split _ _ _ _ _ _ _ R) as (y1 & R1). clear R.
  inversion R1 as [E|t0 y0 e0 y2 R0 S E]; [destruct t1; discriminate E|]. apply app_inj_tail in E as [-> ->]. inversion S as [| |? ? ? ? ? s M T P Pl W Lt N C B]; subst. assert (N' : nth_error (s_log (snd (o_two y0))) j = Some a) by exact N.
  split; [exact (made_list _ _ _ _ _ _ R0 _ _ _ M)|]. destruct (reply_nums _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ R0))) as (_ & _ & Lg & Nm).
  assert (Lj : j < len (takes (plain t1))) by (rewrite <- (length_map tk_entry), Lg; apply nth_error_Some; congruence).
  destruct (nth_error (takes (plain t1)) j) as [tk|] eqn:Nt; [|apply nth_error_None in Nt; lia]. exists tk. split; [exact (nth_error_In _ _ Nt)|]. pose proof (map_nth_error tk_entry _ _ Nt) as Ne. rewrite Lg in Ne.
  apply (map_nth_error tk_num) in Nt. rewrite Nm, nth_error_seq in Nt. destruct (j <? len (takes (plain t1))); [|discriminate Nt]. cbn [Nat.add] in Nt. split; congruence.
Qed.
(** The turns, each with its request. *)
Theorem once_each g c d t y : ORun g each_once c d t y -> NoDup (o_given y).
Proof.
  induction 1 as [|t y e y' _ IH S]; [constructor|]. destruct S as [e b' _ T _|j a ps _|j a i gs cl s _ T]; cbn [o_given]; [|exact IH|].
  - destruct e; cbn [turns] in *; rewrite ?app_nil_r; try exact IH. apply NoDup_app; [exact IH|constructor; [intros []|constructor]|]. intros k K [<-|[]]. exact (T _ (or_introl eq_refl) K).
  - apply NoDup_app; [exact IH|constructor; [intros []|constructor]|]. intros k K [<-|[]]. exact (T K).
Qed.
