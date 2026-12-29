(** * SD-2.0-V: a whole intermediary, judged by the core (SD2-48)

    [QAPair.Pair] is one execution of an intermediary with its downstream
    connection and any number of upstream ones, each following a rule of
    its own for reading requests.  Nothing in it says that a response goes
    back to the exchange it belongs to.  Here such an execution is told as
    a story of SD-2.0 and judged there.

    - [tell]: the telling, event by event.  On the way up, a request begun
      is written for the exchange whose request it is made of.  On the way
      down, the octets that a write puts on the connection are cut where
      the responses generated are; what the client reads is filed under
      the request that it reads it for.
    - [tells]: it is an execution of [TRSafe]; [tell_wire]: with the wires
      of the intermediary; [tell_octets]: and its octets downstream.
    - [whole_safe]: when it is [SafeE].  Of each upstream connection three
      conditions, of the intermediary that what it writes back was read for
      a request sent for that exchange ([GivenBack]), of the way down the
      two of [TRMend].
    - [whole_right]: what follows for an octet that the client files.
    - [whole_stays]: what is wrong stays wrong.
    - [SafeW]: with the same conditions of the connection to the client,
      for a rule of the intermediary's own; [wholly_stays].
    - [whole_cutting]: the boundary condition implies [QABound.Cutting] of
      each connection, and so by [QATold.boundary_up] SD-2.0's [Boundary]
      of every history that says the same of the way up. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRFree TRServe TRServeStay TRReader TRStory TRMend QARead QAKeep QAPair QABound TRLine TREnds TRBook TRSafe.
From FvHttp Require QATold.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Pairs.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
(** A request of the intermediary's own is for no exchange of the client's:
    it is written for this name. *)
Variable own : nat.
Local Abbreviation PairR := (Pair rd ru cd sd cu su G).
Local Abbreviation St := (pst F).
Local Abbreviation ev := (@TRServe.ev Init.Byte.byte).

(** ** The telling *)
Definition for_whom (t : list (pev F)) (src : option nat) : nat := match src with Some k => match nth_error (holds t) k with Some (i, _) => i | None => own end | None => own end.
Definition turn_of (t : list (pev F)) (e : pev F) : turn := match e with
  | PUp c e => Turn [] [(c, e)] []
  | PSend c e src => Turn (map (fun y => Write (for_whom t src) c (len (qi_text y))) (ev_begun e)) [(c, e)] []
  | _ => Turn [] [] [] end.
(** The response in hand, read whole, that one given is made of. *)
Definition read_of (t : list (pev F)) (src : HFXProxy.source) : option (hand * nat * response) := match src with
  | OfHand k => match nth_error (picks t) k with Some h => match h_view h with Read n r => Some (h, n, r) | Arriving _ => None end | None => None end
  | _ => None end.
Definition views (t : list (pev F)) (x : HFXRun.rinst) (src : HFXProxy.source) : list conv := match read_of t src with
  | Some (h, n, r) => [Conv (ri_group x) (h_conn h, n) (bytes_eqb (req_method (h_req h)) s_HEAD) Relay_ (h1rsp r) (h1rsp (ri_rsp x))] | None => [] end.
Definition named (t : list (pev F)) (src : HFXProxy.source) : option (nat * nat) := match read_of t src with Some (h, n, _) => Some (h_conn h, n) | None => None end.
Definition last_ (r : response) : bool := (200 <=? rsp_status r) || (rsp_status r =? 101).
Definition ends (x : HFXRun.rinst) : nat := ri_at x + len (ri_text x).
(** What the octets from [p] to [q] are of this response. *)
Definition piece (t : list (pev F)) (p q : nat) (g : HFXRun.rinst * HFXProxy.source) : list ev := let (x, src) := g in
  let a := Nat.max p (ri_at x) in let z := Nat.min q (ends x) in
  if a <? z then (if a =? ri_at x then [ECommit (Open (ri_group x) (last_ (ri_rsp x)) (named t src))] else []) ++
    [EPut (ri_group x) Mine (slice (a - ri_at x) (z - a) (ri_text x)) (views t x src)] ++
    (if z =? ends x then [ECommit (Close (ri_group x))] else []) else [].
Definition wrote (t : list (pev F)) : nat := len (outs ToClient (down_ev (F := F) t)).
Definition below (t : list (pev F)) (e : pev F) : list ev := match e with
  | PDown e => match (e : xev) with XsWrite y => flat_map (piece t (wrote t) (wrote t + len y)) (gives (F := F) t)
    | XcRead i _ a z fin _ | XcSkip i _ a z fin _ => [EFile i fin (z - a)] | _ => [] end
  | _ => [] end.
Definition tell1 (p : list (pev F) * list ev) (e : pev F) := (fst p ++ [e], snd p ++ EUp (turn_of (fst p) e) :: below (fst p) e).
Definition tell (t : list (pev F)) : list ev := snd (fold_left tell1 t ([], [])).
Lemma tell_all t : fold_left tell1 t ([], []) = (t, tell t).
Proof. unfold tell. induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite fold_left_app, IH. reflexivity. Qed.
Lemma tell_one t e : tell (t ++ [e]) = tell t ++ EUp (turn_of t e) :: below t e.
Proof. unfold tell at 1. rewrite fold_left_app, tell_all. reflexivity. Qed.
Theorem tell_front t t' : exists z, tell (t ++ t') = tell t ++ z.
Proof. induction t' as [|e t' (z & IH)] using rev_ind; [exists []; now rewrite !app_nil_r|]. rewrite app_assoc, tell_one, IH, <- app_assoc. eauto. Qed.
Lemma piece_ups t p q g : ups (piece t p q g) = [].
Proof. destruct g as [x src]. unfold piece. destruct (_ <? _); [|reflexivity]. destruct (_ =? ri_at x), (_ =? ends x); reflexivity. Qed.
Lemma below_ups t e : ups (below t e) = [].
Proof. destruct e; try reflexivity. cbn [below]. destruct e; try reflexivity. induction (gives t) as [|g l IH]; [reflexivity|]. cbn [flat_map]. now rewrite ups_app, piece_ups, IH. Qed.
Lemma tell_ups t e : ups (tell (t ++ [e])) = ups (tell t) ++ [turn_of t e].
Proof. rewrite tell_one, ups_app. f_equal. change (turn_of t e :: ups (below t e) = [turn_of t e]). now rewrite below_ups. Qed.
Theorem tell_wire t c : wire c (ups (tell t)) = up_ev c t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite tell_ups, wire_app, wire_one, IH. unfold up_ev. rewrite flat_one. f_equal. destruct e; cbn; try reflexivity; destruct (c0 =? c); reflexivity.
Qed.

(** ** The system on the way up *)
Definition here : list (pev F) * St := ([], mkPst (F := F) (jfresh : f_st F) []).
Definition ustep (u : list (pev F) * St) (x : turn) (u' : list (pev F) * St) : Prop := exists e, JStep_ (F := F) (Step rd cd sd) (Step ru cu su) G cu su (fst u) (snd u) e (snd u') /\ fst u' = fst u ++ [e] /\ x = turn_of (fst u) e.
Lemma holds_more t t' src q : MadeOf G t src q -> for_whom (t ++ t') src = for_whom t src.
Proof. destruct src as [k|]; [|reflexivity]. intros (i & v & N & _). destruct (records_kept F t t') as (E & _). cbn [for_whom]. now rewrite E, (nth_kept _ _ _ _ N), N. Qed.
Theorem up_told u h : TRServe.URun here ustep u h -> PairR (fst u) (snd u) /\ h = ups (tell (fst u)) /\
  forall c, asked_on c h = map (fun y => for_whom (fst u) (sd_src y)) (filter (fun y => sd_conn y =? c) (sends (F := F) (fst u))).
Proof.
  induction 1 as [|u h x u' _ (R & E & A) (e & S & E1 & ->)]; [split; [constructor|]; split; reflexivity|]. destruct u as [t s], u' as [t' s']. cbn [fst snd] in *. subst t'. pose proof (Jt_step _ _ _ _ _ _ _ _ _ _ _ R S) as R'. split; [exact R'|].
  split; [now rewrite tell_ups, E|]. intros c. rewrite asked_app, A. assert (Sn : sends (F := F) (t ++ [e]) = sends (F := F) t ++ sends (F := F) [e]) by apply flat_map_app. rewrite Sn, filter_app, map_app. f_equal.
  - apply map_ext_in. intros y I. apply filter_In in I as [I _]. apply In_nth_error in I as (n & I). destruct (sent_before _ _ _ _ _ _ _ _ _ _ _ R I) as (t1 & e1 & t2 & Et & _ & _ & M). assert (M' : MadeOf G t (sd_src y) (qi_req (sd_inst y))) by (rewrite Et; exact (madeof_more _ _ _ _ _ _ M)). symmetry. exact (holds_more _ _ _ _ M').
  - destruct S as [| |d l b e b' m _ B|d l b e b' m x src _ B M|s e s' In S]; try reflexivity.
    + pose proof (holds_more t [PSend (len l) e src] _ _ M) as H. revert H. generalize (for_whom (t ++ [PSend (len l) e src])). intros w H. unfold asked_on. rewrite deeds_one. cbn [turn_of tn_acts sends flat_map]. rewrite B. cbn [map flat_map app wrote_for filter sd_conn sd_src]. destruct (len l =? c); cbn [map sd_src app]; now rewrite ?H.
    + destruct e; try discriminate In; reflexivity.
Qed.
Lemma up_wire u h : TRServe.URun here ustep u h -> forall c, wire c h = up_ev c (fst u).
Proof. intros U c. destruct (up_told _ _ U) as (_ & -> & _). apply tell_wire. Qed.
Lemma up_runs u h : TRServe.URun here ustep u h -> forall c, exists b, QARead.Run ru cu su (wire c h) b.
Proof. intros U c. rewrite (up_wire _ _ U). exact (qa_pair_each _ _ _ _ _ _ _ _ _ c (proj1 (up_told _ _ U))). Qed.
Lemma up_asks u h : TRServe.URun here ustep u h -> forall c, len (asked_on c h) = len (begun (wire c h)).
Proof. intros U c. destruct (up_told _ _ U) as (R & _ & A). rewrite (up_wire _ _ U), A, length_map, <- (begun_recorded _ _ _ _ _ _ _ _ _ c R). symmetry. apply length_map. Qed.

(** ** The telling is an execution *)
Definition any_ (_ : list ev) (_ : nat) (_ : bool) (_ : nat) : Prop := True.
Local Abbreviation RunS := (Run_ any_ here ustep).
Definition fine (h : hist) (e : ev) : Prop := match e with EUp _ => False | EPut i o bs vs => o = Mine /\ bs <> [] /\ forall v, In v vs -> cv_to v = i /\ SourceF h v | _ => True end.
Lemma run_more l : forall t u, RunS t u -> Forall (fine (ups t)) l -> RunS (t ++ l) u.
Proof.
  induction l as [|e l IH]; intros t u X Fi; [now rewrite app_nil_r|]. inversion Fi as [|? ? Fe Fl]; subst. rewrite (app_assoc t [e] l : t ++ e :: l = (t ++ [e]) ++ l).
  assert (E : ups (t ++ [e]) = ups t) by (rewrite ups_app; destruct e; [destruct Fe|..]; apply app_nil_r).
  apply IH; [|now rewrite E]. destruct e as [x|s|i o bs vs|j f n]; [destruct Fe|now constructor| |now constructor]. destruct Fe as (-> & N & V). constructor; [exact X|exact N|exact Logic.I|exact V].
Qed.
Lemma slice_some {A} a n (l : list A) : 0 < n -> a + n <= len l -> slice a n l <> [].
Proof. intros P L E. apply (f_equal (@List.length A)) in E. rewrite slice_len in E by exact L. cbn in E. lia. Qed.
Lemma read_there t s src h n r : PairR t s -> read_of t src = Some (h, n, r) -> exists k e fin, src = OfHand k /\ nth_error (picks t) k = Some h /\ h_view h = HFXProxy.Read n r /\ nth_error (reads_in (up_ev (h_conn h) t)) n = Some (mkReading (h_for h) r (h_at h) e fin) /\ request_at (up_ev (h_conn h) t) (h_for h) (h_req h).
Proof.
  intros R E. unfold read_of in E. destruct src as [|k|k]; try discriminate E. destruct (nth_error (picks t) k) as [h0|] eqn:N; [|discriminate E]. destruct (h_view h0) as [n0 r0|] eqn:V; [|discriminate E]. injection E as -> -> ->.
  destruct (read_stays _ _ _ _ _ _ _ _ _ _ _ _ _ R N V) as (e & fin & Nr). exists k, e, fin. do 3 (split; [auto|]). split; [exact Nr|]. destruct (picked_before _ _ _ _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & -> & _ & R1 & (k0 & s0 & Nc & Sent & _)).
  pose proof (proj1 (qa_pair_up _ _ _ _ _ _ _ _ _ R1) _ _ Nc) as Rc. destruct (begun_num _ _ _ _ _ Rc) as (B1 & _). cbn [fst] in B1. unfold request_at. destruct (records_kept F t1 (PPick h :: t2)) as (_ & _ & _ & _ & _ & Eu). rewrite Eu. unfold begun in *. rewrite flat_map_app, map_app, B1. exact (nth_kept _ _ _ _ Sent).
Qed.
Lemma piece_fine t s p q g : PairR t s -> Forall (fine (ups (tell t))) (piece t p q g).
Proof.
  intros R. destruct g as [x src]. unfold piece. destruct (Nat.ltb_spec (Nat.max p (ri_at x)) (Nat.min q (ends x))) as [L|_]; [|constructor]. apply Forall_app. split; [destruct (_ =? _); [constructor; [exact Logic.I|constructor]|constructor]|]. apply Forall_app. split; [|destruct (_ =? _); [constructor; [exact Logic.I|constructor]|constructor]].
  constructor; [|constructor]. split; [reflexivity|]. split; [apply slice_some; unfold ends in *; lia|]. intros v I. unfold views in I. destruct (read_of t src) as [[[h n] r]|] eqn:E; [|destruct I]. destruct I as [<-|[]]. split; [reflexivity|]. cbn [SourceF cv_key cv_in cv_head].
  destruct (read_there _ _ _ _ _ _ R E) as (k & e & fin & _ & _ & _ & Nr & Q). unfold SourceF. cbn [cv_key cv_in cv_head]. rewrite tell_wire. exists (mkReading (h_for h) r (h_at h) e fin), (h_req h). split; [exact Nr|]. split; [exact Q|]. split; [reflexivity|]. apply bytes_eqb_eq.
Qed.
Lemma fine_more h h' e : fine h e -> fine (h ++ h') e.
Proof.
  destruct e as [x|s|i o bs vs|j f n]; try exact (fun H => H). intros (E & N & V). split; [exact E|]. split; [exact N|]. intros v I. destruct (V _ I) as [T Sr]. split; [exact T|]. exact (source_more _ _ _ Sr).
Qed.
Theorem tells t s : PairR t s -> RunS (tell t) (t, s).
Proof.
  induction 1 as [|t s e s' R IH S]; [constructor|]. rewrite tell_one. rewrite (app_assoc (tell t) [_] _ : tell t ++ EUp (turn_of t e) :: below t e = (tell t ++ [EUp (turn_of t e)]) ++ below t e).
  apply run_more; [apply (N_up _ _ _ _ (t, s)); [exact IH|]; exists e; auto|]. rewrite ups_app. apply (@Forall_impl _ (fine (ups (tell t)))); [intros a; apply fine_more|]. destruct e; try constructor. cbn [below]. destruct e; try constructor; try exact Logic.I; try constructor.
  apply Forall_flat_map, Forall_forall. intros g _. exact (piece_fine _ _ _ _ _ R).
Qed.

(** ** What the telling keeps *)
Lemma bytes_app (t t' : list ev) : bytes_of (t ++ t') = bytes_of t ++ bytes_of t'.
Proof. apply flat_map_app. Qed.
Lemma piece_bytes t p q g : bytes_of (piece t p q g) = slice (Nat.max p (ri_at (fst g)) - ri_at (fst g)) (Nat.min q (ends (fst g)) - Nat.max p (ri_at (fst g))) (ri_text (fst g)).
Proof.
  destruct g as [x src]. unfold piece. cbn [fst]. destruct (Nat.ltb_spec (Nat.max p (ri_at x)) (Nat.min q (ends x))) as [L|L].
  - rewrite !bytes_app. replace (bytes_of (if _ =? ri_at x then _ else _)) with (@nil Init.Byte.byte) by (now destruct (_ =? ri_at x)). replace (bytes_of (if _ =? ends x then _ else _)) with (@nil Init.Byte.byte) by (now destruct (_ =? ends x)). cbn. now rewrite !app_nil_r.
  - replace (Nat.min q (ends x) - Nat.max p (ri_at x)) with 0 by lia. reflexivity.
Qed.
Lemma slice_two {A} a n (u v : list A) : slice a n (u ++ v) = slice a n u ++ slice (a - len u) (n - (len u - a)) v.
Proof. unfold slice. rewrite skipn_app, firstn_app, length_skipn. reflexivity. Qed.
Lemma tiled_bytes t l : forall a p q, Tiles a (map IRsp (map fst l)) -> a <= p -> p <= q -> bytes_of (flat_map (piece t p q) l) = slice (p - a) (q - p) (texts (map IRsp (map fst l))).
Proof.
  induction l as [|g l IH]; intros a p q T La Lq; [unfold slice, texts; cbn; now rewrite skipn_nil, firstn_nil|]. cbn [map Tiles] in T. destruct T as [T1 T2]. cbn [flat_map]. rewrite bytes_app, piece_bytes. cbn [mi_at mi_end mi_text] in *.
  unfold texts. cbn [map concat mi_text]. rewrite slice_two. fold (texts (map IRsp (map fst l))). change (mi_end (IRsp (fst g))) with (ends (fst g)) in T2. subst a. f_equal.
  - unfold ends. rewrite Nat.max_l by lia. unfold slice. destruct (Nat.le_ge_cases q (ri_at (fst g) + len (ri_text (fst g)))) as [Q|Q]; [now rewrite Nat.min_l by lia|]. rewrite Nat.min_r by lia. rewrite !firstn_all2; [reflexivity|rewrite length_skipn; lia|rewrite length_skipn; lia].
  - assert (Low : forall l0 a0 p0, Tiles a0 (map IRsp (map fst l0)) -> p0 <= a0 -> flat_map (piece t p0 q) l0 = flat_map (piece t a0 q) l0).
    { induction l0 as [|g0 l0 IH0]; intros a0 p0 T0 L0; [reflexivity|]. cbn [map Tiles] in T0. destruct T0 as [T0 T0']. cbn [flat_map]. cbn [mi_at] in T0. change (mi_end (IRsp (fst g0))) with (ends (fst g0)) in T0'. rewrite (IH0 (ends (fst g0)) p0 T0'), (IH0 (ends (fst g0)) a0 T0') by (unfold ends; lia). f_equal. destruct g0 as [x src]. unfold piece. cbn [fst] in *. now rewrite !Nat.max_r by lia. }
    destruct (Nat.le_ge_cases (ends (fst g)) p) as [Q|Q].
    + rewrite (IH _ _ _ T2 Q Lq). unfold ends in *. f_equal; lia.
    + rewrite (Low _ _ _ T2 Q). destruct (Nat.le_ge_cases (ends (fst g)) q) as [Q'|Q'].
      * rewrite (IH _ _ _ T2 (Nat.le_refl _) Q'). unfold ends in *. f_equal; lia.
      * assert (Z : flat_map (piece t (ends (fst g)) q) l = []). { clear -T2 Q'. assert (Hi : forall l0 a0, Tiles a0 (map IRsp (map fst l0)) -> q <= a0 -> flat_map (piece t (ends (fst g)) q) l0 = []).
          { induction l0 as [|g0 l0 IH0]; intros a0 T0 L0; [reflexivity|]. cbn [map Tiles] in T0. destruct T0 as [T0 T0']. cbn [flat_map]. cbn [mi_at] in T0. change (mi_end (IRsp (fst g0))) with (ends (fst g0)) in T0'. rewrite (IH0 _ T0') by (unfold ends; lia). destruct g0 as [x src]. unfold piece. cbn [fst] in *. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. reflexivity. } exact (Hi _ _ T2 Q'). }
        rewrite Z. unfold ends in *. replace (q - p - (len (ri_text (fst g)) - (p - ri_at (fst g)))) with 0 by lia. reflexivity.
Qed.
Theorem tell_octets t s : PairR t s -> bytes_of (tell t) = outs ToClient (down_ev (F := F) t).
Proof.
  induction 1 as [|t s e s' R IH S]; [reflexivity|]. rewrite tell_one, bytes_app, IH. change (outs ToClient (down_ev (F := F) t) ++ bytes_of (below t e) = outs ToClient (down_ev (F := F) (t ++ [e]))). unfold down_ev at 2. rewrite flat_one. unfold outs at 2. rewrite flat_map_app. f_equal.
  destruct S as [d ups0 e d' S P|d ups0 e d' srcs S P _| | |s e s' In S]; try reflexivity.
  - cbn [below ev_down flat_map]. rewrite app_nil_r. destruct e as [?|?|? ? ? ?|?|? ? ? ? ? ?|? ? ? ? ? ?|? ?| | |?|?|? ? ? ? ? ?|? ?|? ?|? ? ?|? ? ?|? ?|? ?|y| |]; try reflexivity. cbn [put]. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. cbn [p_dn] in Rd. destruct (mades_lie _ _ _ ToClient _ _ Rd) as [T Tx]. pose proof (given_recorded _ _ _ _ _ _ _ _ _ R) as Gi. cbn [f_puts h1_front] in Gi.
    assert (Md : mades ToClient (down_ev (F := F) t) = map IRsp (map fst (gives (F := F) t))) by (rewrite Gi; unfold mades; clear; induction (down_ev t) as [|a l IH]; [reflexivity|]; cbn [flat_map]; now rewrite IH, map_app). rewrite Md in *.
    rewrite (tiled_bytes _ _ 0 _ _ T (Nat.le_0_l _)) by lia. match goal with |- context [texts ?z] => replace (texts z) with (outs ToClient (down_ev (F := F) t) ++ to_go ToClient d) by (symmetry; exact Tx) end. destruct S as (_ & _ & Fa). cbn [xfacts fst snd] in Fa. destruct Fa as (u & Lf). cbn [to_go]. rewrite Lf. unfold wrote, slice. rewrite Nat.sub_0_r, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. replace (len (outs ToClient (down_ev t)) + len y - len (outs ToClient (down_ev t))) with (len y) by lia. now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r.
  - cbn [below ev_down flat_map]. rewrite app_nil_r. destruct e; try reflexivity. now destruct P.
  - destruct e; try discriminate In; reflexivity.
Qed.

(** ** What was given back *)
(** A write has put octets of this response, made of this, on the way
    down; or its first. *)
Definition Put_out (t : list (pev F)) (x : HFXRun.rinst) (src : HFXProxy.source) : Prop := exists t1 y t2, t = t1 ++ PDown (F := F) (XsWrite y) :: t2 /\ In (x, src) (gives (F := F) t1) /\ Nat.max (wrote t1) (ri_at x) < Nat.min (wrote t1 + len y) (ends x).
Definition Began (t : list (pev F)) (x : HFXRun.rinst) (src : HFXProxy.source) : Prop := exists t1 y t2, t = t1 ++ PDown (F := F) (XsWrite y) :: t2 /\ In (x, src) (gives (F := F) t1) /\ wrote t1 <= ri_at x /\ Nat.max (wrote t1) (ri_at x) < Nat.min (wrote t1 + len y) (ends x).
(** The request that the response in hand was read for was sent for the
    exchange that this one is given to. *)
Definition Sent_for (t : list (pev F)) (h : hand) (i : nat) : Prop := exists y, nth_error (filter (fun y => sd_conn y =? h_conn h) (sends (F := F) t)) (h_for h) = Some y /\ for_whom t (sd_src y) = i.
Definition GivenBack (t : list (pev F)) : Prop := forall x src h n r, Put_out t x src -> read_of t src = Some (h, n, r) -> Sent_for t h (ri_group x).
(** What is given as a final response was read as one. *)
Definition FinalToo (t : list (pev F)) : Prop := forall x src h n r, Began t x src -> read_of t src = Some (h, n, r) -> last_ (ri_rsp x) = true -> exists y, nth_error (reads_in (up_ev (h_conn h) t)) n = Some y /\ rd_final y = true.
Lemma read_kept t t' src h n r : read_of t src = Some (h, n, r) -> read_of (t ++ t') src = Some (h, n, r).
Proof. destruct src as [|k|k]; cbn [read_of]; auto. destruct (nth_error (picks t) k) as [h0|] eqn:N; [|discriminate]. destruct (records_kept F t t') as (_ & E & _). rewrite E, (nth_kept _ _ _ _ N). auto. Qed.
Lemma told_in t z : In z (tell t) -> exists t1 e t2, t = t1 ++ e :: t2 /\ (z = EUp (turn_of t1 e) \/ In z (below t1 e)).
Proof.
  induction t as [|e t IH] using rev_ind; [intros []|]. rewrite tell_one. intros I. apply in_app_or in I as [I|I]; [destruct (IH I) as (t1 & e1 & t2 & -> & J); exists t1, e1, (t2 ++ [e]); split; [now rewrite <- app_assoc|exact J]|]. exists t, e, []. split; [reflexivity|]. destruct I as [<-|I]; auto.
Qed.
Lemma in_told t1 e t2 z : In z (below t1 e) -> In z (tell (t1 ++ e :: t2)).
Proof. intros I. replace (t1 ++ e :: t2) with ((t1 ++ [e]) ++ t2) by (now rewrite <- app_assoc). destruct (tell_front (t1 ++ [e]) t2) as (w & ->). rewrite tell_one. apply in_or_app. left. apply in_or_app. right. now right. Qed.
Lemma put_told t i o bs vs : In (EPut i o bs vs) (tell t) -> exists t1 t2 x src, t = t1 ++ t2 /\ Put_out t x src /\ i = ri_group x /\ o = Mine /\ vs = views t1 x src.
Proof.
  intros I. apply told_in in I as (t1 & e & t2 & E & [I|I]); [discriminate I|]. destruct e; try destruct I. cbn [below] in I. destruct e; try (destruct I as [I|[]]; discriminate I); try (destruct I; fail). apply in_flat_map in I as ([x src] & Gx & I). unfold piece in I. destruct (Nat.ltb_spec (Nat.max (wrote t1) (ri_at x)) (Nat.min (wrote t1 + len v) (ends x))) as [L|_]; [|destruct I].
  apply in_app_or in I as [I|I]; [destruct (_ =? _); [destruct I as [I|[]]; discriminate I|destruct I]|]. apply in_app_or in I as [[I|[]]|I]; [|destruct (_ =? _); [destruct I as [I|[]]; discriminate I|destruct I]]. injection I as <- <- _ <-.
  exists t1, (PDown (F := F) (XsWrite v) :: t2), x, src. split; [exact E|]. split; [exists t1, v, t2; auto|auto].
Qed.
Lemma asked_there t s h : PairR t s -> forall i, nth_error (asked_on (h_conn h) (ups (tell t))) (h_for h) = Some i <-> Sent_for t h i.
Proof.
  intros R i. destruct (up_told _ _ (run_up _ _ _ _ _ (tells _ _ R))) as (_ & _ & A). cbn [fst] in A. rewrite A, nth_error_map. unfold Sent_for. destruct (nth_error (filter _ _) _) as [y|]; cbn; [|split; [discriminate|intros (y & E & _); discriminate E]]. split; [intros [= <-]; eauto|intros (y' & [= <-] & <-); reflexivity].
Qed.
Theorem made_same t s : PairR t s -> (MadeE (tell t) <-> GivenBack t).
Proof.
  intros R. split.
  - intros H x src h n r (t1 & y & t2 & E & Gx & L) Rd. assert (Rd1 : exists h1 n1 r1, read_of t1 src = Some (h1, n1, r1)).
    { apply In_nth_error in Gx as (m & Gx). assert (R1 : exists s1, PairR t1 s1) by (rewrite E in R; exact (joint_app _ _ _ _ _ _ _ _ _ _ R)). destruct R1 as (s1 & R1). destruct (given_before _ _ _ _ _ _ _ _ _ _ _ _ R1 Gx) as (ta & ea & srcs & tb & -> & _ & Gv). destruct src as [|k|k]; try discriminate Rd. destruct Gv as (h1 & N1 & _). assert (N2 : nth_error (picks (F := F) (ta ++ PGive ea srcs :: tb)) k = Some h1) by (destruct (records_kept F ta (PGive ea srcs :: tb)) as (_ & Ep & _); rewrite Ep; exact (nth_kept _ _ _ _ N1)).
      cbn [read_of] in *. rewrite N2. rewrite E in Rd. destruct (records_kept F (ta ++ PGive ea srcs :: tb) (PDown (F := F) (XsWrite y) :: t2)) as (_ & Ep & _). rewrite Ep, (nth_kept _ _ _ _ N2) in Rd. destruct (h_view h1); [eauto|discriminate Rd]. }
    destruct Rd1 as (h1 & n1 & r1 & Rd1). pose proof (read_kept _ (PDown (F := F) (XsWrite y) :: t2) _ _ _ _ Rd1) as Rd2. rewrite <- E, Rd in Rd2. injection Rd2 as <- <- <-.
    destruct (H (ri_group x) Mine (slice (Nat.max (wrote t1) (ri_at x) - ri_at x) (Nat.min (wrote t1 + len y) (ends x) - Nat.max (wrote t1) (ri_at x)) (ri_text x)) (views t1 x src) (Conv (ri_group x) (h_conn h, n) (bytes_eqb (req_method (h_req h)) s_HEAD) Relay_ (h1rsp r) (h1rsp (ri_rsp x)))) as (y0 & Ny & Ak).
    + rewrite E. apply in_told. cbn [below]. apply in_flat_map. exists (x, src). split; [exact Gx|]. unfold piece. rewrite (proj2 (Nat.ltb_lt _ _) L). apply in_or_app. right. now left.
    + unfold views. rewrite Rd1. now left.
    + cbn [cv_key fst snd] in *. rewrite tell_wire in Ny. destruct (read_there _ _ _ _ _ _ R Rd) as (_ & e & fin & _ & _ & _ & Nr & _). rewrite Nr in Ny. injection Ny as <-. apply (asked_there _ _ _ R). exact Ak.
  - intros H i o bs vs v I J. destruct (put_told _ _ _ _ _ I) as (t1 & t2 & x & src & E & Po & -> & -> & ->). unfold views in J. destruct (read_of t1 src) as [[[h n] r]|] eqn:Rd; [|destruct J]. destruct J as [<-|[]]. cbn [cv_key fst snd].
    pose proof (read_kept _ t2 _ _ _ _ Rd) as Rd'. rewrite <- E in Rd'. destruct (read_there _ _ _ _ _ _ R Rd') as (_ & e & fin & _ & _ & _ & Nr & _). rewrite tell_wire. eexists. split; [exact Nr|]. cbn [rd_owner]. apply (asked_there _ _ _ R). exact (H _ _ _ _ _ Po Rd').
Qed.
Lemma began_put t x src : Began t x src -> Put_out t x src.
Proof. intros (t1 & y & t2 & E & I & _ & L). exists t1, y, t2. auto. Qed.
Theorem named_same t s : PairR t s -> GivenBack t -> (NamedE (tell t) <-> FinalToo t).
Proof.
  intros R Gb. split.
  - intros H x src h n r B Rd Ls. pose proof B as (t1 & y & t2 & E & Gx & Lo & L). assert (N1 : named t1 src = Some (h_conn h, n)).
    { apply In_nth_error in Gx as (m & Gx). assert (R1 : exists s1, PairR t1 s1) by (rewrite E in R; exact (joint_app _ _ _ _ _ _ _ _ _ _ R)). destruct R1 as (s1 & R1). destruct (given_before _ _ _ _ _ _ _ _ _ _ _ _ R1 Gx) as (ta & ea & srcs & tb & -> & _ & Gv). destruct src as [|k|k]; try discriminate Rd. destruct Gv as (h1 & N1 & _). assert (N2 : nth_error (picks (F := F) (ta ++ PGive ea srcs :: tb)) k = Some h1) by (destruct (records_kept F ta (PGive ea srcs :: tb)) as (_ & Ep & _); rewrite Ep; exact (nth_kept _ _ _ _ N1)).
      unfold named. cbn [read_of] in *. rewrite N2. rewrite E in Rd. destruct (records_kept F (ta ++ PGive ea srcs :: tb) (PDown (F := F) (XsWrite y) :: t2)) as (_ & Ep & _). rewrite Ep, (nth_kept _ _ _ _ N2) in Rd. destruct (h_view h1); [now injection Rd as <- <- _|discriminate Rd]. }
    destruct (H (ri_group x) (last_ (ri_rsp x)) (h_conn h) n) as (y0 & Ny & _ & Fi).
    + rewrite E. apply in_told. cbn [below]. apply in_flat_map. exists (x, src). split; [exact Gx|]. unfold piece. rewrite (proj2 (Nat.ltb_lt _ _) L), N1, (proj2 (Nat.eqb_eq _ _)) by lia. now left.
    + rewrite tell_wire in Ny. eauto.
  - intros H i l c k I. apply told_in in I as (t1 & e & t2 & E & [I|I]); [discriminate I|]. destruct e; try destruct I. cbn [below] in I. destruct e; try (destruct I as [I|[]]; discriminate I); try (destruct I; fail). apply in_flat_map in I as ([x src] & Gx & I). unfold piece in I. destruct (Nat.ltb_spec (Nat.max (wrote t1) (ri_at x)) (Nat.min (wrote t1 + len v) (ends x))) as [L|_]; [|destruct I].
    apply in_app_or in I as [I|I]; [|apply in_app_or in I as [[I|[]]|I]; [discriminate I|destruct (_ =? _); [destruct I as [I|[]]; discriminate I|destruct I]]]. destruct (Nat.eqb_spec (Nat.max (wrote t1) (ri_at x)) (ri_at x)) as [Lo|_]; [|destruct I]. destruct I as [I|[]]. injection I as <- <- Nm. unfold named in Nm. destruct (read_of t1 src) as [[[h n] r]|] eqn:Rd; [|discriminate Nm]. injection Nm as <- <-.
    assert (B : Began t x src) by (exists t1, v, t2; split; [exact E|]; split; [exact Gx|]; split; [lia|exact L]). pose proof (read_kept _ (PDown (F := F) (XsWrite v) :: t2) _ _ _ _ Rd) as Rd'. rewrite <- E in Rd'. destruct (read_there _ _ _ _ _ _ R Rd') as (_ & e & fin & _ & _ & _ & Nr & _). rewrite tell_wire.
    eexists. split; [exact Nr|]. cbn [rd_owner rd_final]. split; [apply (asked_there _ _ _ R); exact (Gb _ _ _ _ _ (began_put _ _ _ B) Rd')|]. intros Ls. destruct (H _ _ _ _ _ B Rd' Ls) as (y & Ny & Fi). rewrite Nr in Ny. now injection Ny as <-.
Qed.

(** ** When the whole is right *)
Variable ref : nat -> list Init.Byte.byte -> option (bool * nat).
Theorem whole_safe t s : PairR t s -> (SafeE ref (tell t) <->
  (forall c, BoundaryB (up_ev c t) /\ HopB (up_ev c t) /\ Level (up_ev c t)) /\ GivenBack t /\ FinalToo t /\
  Living (tale_of (tell t)) /\ Consistent ref (story_of (tell t))).
Proof.
  intros R. split.
  - intros [[H1 H2 H3] _ H4 H5 H6 H7]. pose proof (proj1 (made_same _ _ R) H4) as Gb. split; [intros c; rewrite <- (tell_wire t c); auto|]. split; [exact Gb|]. split; [exact (proj1 (named_same _ _ R Gb) H5)|auto].
  - intros (H & Gb & Fi & H6 & H7). constructor; auto.
    + constructor; intros c; rewrite tell_wire; apply H.
    + intros i c x bs vs I. destruct (put_told _ _ _ _ _ I) as (_ & _ & _ & _ & _ & _ & _ & E & _). discriminate E.
    + exact (proj2 (made_same _ _ R) Gb).
    + exact (proj2 (named_same _ _ R Gb) Fi).
Qed.
Lemma owner_put (t : list ev) p i : nth_error (owners (story_of t)) p = Some i -> exists o bs vs, In (EPut i o bs vs) t.
Proof.
  intros E. apply nth_error_In in E. unfold owners, story_of in E. apply in_flat_map in E as (z & I & J). apply in_map_iff in I as (e & <- & I). destruct e as [x|s|i0 o bs vs|j f n]; try destruct J. cbn in J. apply repeat_spec in J. subst i0. eauto.
Qed.
(** An octet that the client files under its request [j] is of a response
    given to exchange [j]; and if that was made of one read upstream, the
    request that this was read for was sent for [j], and every octet of
    it rests on that request. *)
Theorem whole_right t s : PairR t s -> SafeE ref (tell t) -> forall k j f n p i, nth_error (files (tell t)) k = Some (j, f, n) -> gone (firstn k (files (tell t))) <= p < gone (firstn k (files (tell t))) + n -> nth_error (owners (story_of (tell t))) p = Some i ->
  exists x src, ri_group x = j /\ Put_out t x src /\ forall h m r, read_of t src = Some (h, m, r) ->
    Sent_for t h j /\ exists y, nth_error (reads_in (up_ev (h_conn h) t)) m = Some y /\ rd_owner y = h_for h /\ forall q, rd_from y <= q < rd_to y -> RestsFor (ups (tell t)) (h_conn h) q j.
Proof.
  intros R Sa k j f n p i E Lp O. pose proof (proj1 (whole_safe _ _ R) Sa) as (Up & Gb & _ & _ & D). pose proof (proj1 (proj1 (consistent_iff ref _) D)) as Ow. destruct (story_reads (tell t)) as (_ & Fi & _).
  assert (i = j) as -> by (apply (Ow k j f n p i); [now rewrite Fi|unfold from_; now rewrite Fi|exact O]). destruct (owner_put _ _ _ O) as (o & bs & vs & I). destruct (put_told _ _ _ _ _ I) as (_ & _ & x & src & _ & Po & Gx & _). exists x, src. split; [now symmetry|]. split; [exact Po|]. intros h m r Rd.
  pose proof (Gb _ _ _ _ _ Po Rd) as Sf. rewrite <- Gx in Sf. split; [exact Sf|]. destruct (read_there _ _ _ _ _ _ R Rd) as (_ & e & fin & _ & _ & _ & Nr & _). eexists. split; [exact Nr|]. split; [reflexivity|]. cbn [rd_from rd_to]. intros q Lq.
  assert (Tk : In (h_for h, h_at h, e) (took_in (up_ev (h_conn h) t))). { apply nth_error_In in Nr. unfold reads_in in Nr. apply in_flat_map in Nr as (z & Iz & J). unfold took_in. apply in_flat_map. exists z. split; [exact Iz|]. destruct z; try (destruct J; fail). destruct J as [J|[]]. injection J as -> -> -> -> ->. now left. }
  destruct (proj1 (proj2 (Up (h_conn h))) _ _ _ _ Tk Lq) as (a & w & Ea & Al). exists a, w. rewrite tell_wire. split; [exact Ea|]. intros q' Lq'. exists (h_for h). split; [exact (Al _ Lq')|]. now apply (asked_there _ _ _ R).
Qed.

(** What is wrong stays wrong: a message names what had been read. *)
Lemma tell_read_by t s : PairR t s -> Read_by (tell t).
Proof.
  intros R i l c k I. apply told_in in I as (t1 & e & t2 & E & [I|I]); [discriminate I|]. destruct e; try destruct I. cbn [below] in I. destruct e; try (destruct I as [I|[]]; discriminate I); try (destruct I; fail). apply in_flat_map in I as ([x src] & Gx & I). unfold piece in I. destruct (_ <? _); [|destruct I].
  apply in_app_or in I as [I|I]; [|apply in_app_or in I as [[I|[]]|I]; [discriminate I|destruct (_ =? _); [destruct I as [I|[]]; discriminate I|destruct I]]]. destruct (_ =? _); [|destruct I]. destruct I as [I|[]]. injection I as _ _ Nm. unfold named in Nm. destruct (read_of t1 src) as [[[h n] r]|] eqn:Rd; [|discriminate Nm]. injection Nm as <- <-.
  pose proof (read_kept _ (PDown (F := F) (XsWrite v) :: t2) _ _ _ _ Rd) as Rd'. rewrite <- E in Rd'. destruct (read_there _ _ _ _ _ _ R Rd') as (_ & e & fin & _ & _ & _ & Nr & Q). rewrite tell_wire. eauto.
Qed.
Hypothesis Su : Solid ru.
Theorem whole_stays t t' s : PairR (t ++ t') s -> ~ SafeE ref (tell t) -> ~ SafeE ref (tell (t ++ t')).
Proof.
  intros R N. destruct (joint_app _ _ _ _ _ _ _ _ _ _ R) as (s0 & R0). pose proof (tells _ _ R) as X. destruct (tell_front t t') as (z & E). rewrite E in *.
  exact (safe_stays _ ref _ _ _ _ _ up_runs up_asks (so_head _ Su) _ _ _ X (tell_read_by _ _ R0) N).
Qed.

(** ** The account and QA's cuts *)
Lemma took_got t e : forall j q a z m d0, e = XsTake j (Took q) a z m d0 -> bk_pos (book_of t) = a -> a < z -> In (a, z - a, true) (bk_got (book_of (t ++ [e]))).
Proof.
  intros j q a z m d0 -> P L. rewrite book_snoc. destruct (book_of t) as [i p g en w bk]. cbn [bk_pos] in P. subst p. cbn [enter]. destruct w; cbn [bk_got took]; [apply in_or_app; right; now left|]. rewrite (proj2 (Nat.ltb_lt _ _) L). cbn [bk_got]. apply in_or_app. right. now left.
Qed.
Theorem book_cutting c0 d0 t b : QARead.Run ru c0 d0 t b -> BoundaryB t -> Cutting t.
Proof.
  intros R H. assert (Hd := so_head _ Su). split.
  - intros x q I T. unfold takes in I. apply in_flat_map in I as (e & I & J). apply in_split in I as (t1 & t2 & ->). destruct (QAKeep.run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). destruct e; try (destruct J; fail). destruct J as [<-|[]]. cbn [tk_entry] in T. subst en.
    pose proof (solid_step _ _ _ Su _ _ _ _ _ _ _ _ _ R0 S) as L. pose proof S as (_ & _ & Fa). cbn [xfacts] in Fa. destruct Fa as (_ & Ea & _). rewrite <- (sd_pos _ _ (sound _ _ _ Hd _ _ R0)) in Ea.
    pose proof (took_got t1 _ i q a e m due eq_refl (eq_sym Ea) L) as Gt. replace (t1 ++ XsTake i (Took q) a e m due :: t2) with ((t1 ++ [XsTake i (Took q) a e m due]) ++ t2) in * by (now rewrite <- app_assoc). destruct (got_later _ _ _ Hd _ _ _ R _ _ _ Gt) as [G'|(_ & W & _)]; [|discriminate W].
    destruct (H _ _ _ G') as (y & Y & At & _ & Al). exists y. split; [exact Y|]. split; cbn [tk_from tk_to]; [now symmetry|]. specialize (Al eq_refl). lia.
  - intros t1 i q t2 E. rewrite E in R. destruct (QAKeep.run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). rewrite <- (reached_run _ _ _ _ _ R0), <- (sd_pos _ _ (sound _ _ _ Hd _ _ R0)).
    assert (Gt : In (bk_pos (book_of t1), 0, false) (bk_got (book_of (t1 ++ [XsHead i q])))) by (rewrite book_snoc; destruct (book_of t1); cbn; apply in_or_app; right; now left).
    replace (t1 ++ XsHead i q :: t2) with ((t1 ++ [XsHead i q]) ++ t2) in * by (now rewrite <- app_assoc). rewrite E in *. destruct (got_later _ _ _ Hd _ _ _ R _ _ _ Gt) as [G'|(_ & _ & n' & f' & G')]; destruct (H _ _ _ G') as (y & Y & At & _); eauto.
Qed.
(** So the condition on requests is, of every history that says the same
    of the way up, at least [TRJoint.Boundary]. *)
Theorem whole_cutting t s : PairR t s -> SafeE ref (tell t) -> forall c, Cutting (up_ev c t).
Proof. intros R Sa c. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R) as (b & Rb). exact (book_cutting _ _ _ _ Rb (proj1 (proj1 (proj1 (whole_safe _ _ R) Sa) c))). Qed.
Corollary whole_boundary t s h : PairR t s -> SafeE ref (tell t) -> QATold.Told_as (QATold.tag_up cd sd t) h -> Boundary h.
Proof. intros R Sa T. apply (QATold.boundary_up rd ru cd sd cu su G Su t s h R T). exact (whole_cutting _ _ R Sa). Qed.

(** ** The requests that came from the client *)
(** [tell] names an exchange by the number the intermediary gave it when
    it read it, and with a rule [rd] of its own that need not be what the
    client wrote.  That it is, is said by the same three conditions of the
    connection to the client. *)
Definition DownE (t : list (pev F)) : Prop := BoundaryB (down_ev (F := F) t) /\ HopB (down_ev (F := F) t) /\ Level (down_ev (F := F) t).
Definition SafeW (t : list (pev F)) : Prop := SafeE ref (tell t) /\ DownE t.
(** What the client files under its request [i] was answered to octets of
    that request. *)
Theorem down_right t : DownE t -> forall i a z p, In (i, a, z) (took_in (down_ev (F := F) t)) -> a <= p < z -> Rests (down_ev (F := F) t) p i.
Proof. intros (_ & H & _). exact H. Qed.
Theorem wholly_stays t t' s : Solid rd -> PairR (t ++ t') s -> ~ SafeW t -> ~ SafeW (t ++ t').
Proof.
  intros Sd R N [H (D1 & D2 & D3)]. apply N. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. unfold down_ev in *. rewrite flat_map_app in *. split.
  - destruct (joint_app _ _ _ _ _ _ _ _ _ _ R) as (s0 & R0). pose proof (tells _ _ R) as X. destruct (tell_front t t') as (z & E). rewrite E in *. exact (safe_back _ ref _ _ _ _ _ up_runs up_asks (so_head _ Su) _ _ _ X (tell_read_by _ _ R0) H).
  - split; [exact (boundary_back _ _ _ (so_head _ Sd) _ _ _ Rd D1)|]. split; [exact (hop_back _ _ _ (so_head _ Sd) _ _ _ Rd D2)|exact (level_back _ _ _ _ _ _ Rd D3)].
Qed.
End Pairs.
