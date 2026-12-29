(** * SD-2.0-VII: two streams at once, and what the stream alone misses

    - [many_run]: both requests are answered, the later one first, with
      the frames of the two responses interleaved; which response in hand
      goes to which stream is left open.
    - [many_right], [many_wrong]: with each its own, nothing is out of
      step, though the responses begin, and are sent, in another order than
      the requests; with the two exchanged the facts are at odds, on the
      same connections.
    - [unseen]: the facts of [TRStreams] by themselves do not see an end
      that files a response under another stream ([TRVia2Ex.refiled]).  So
      the readings of the frames ([TRVia2.Conn2]) are needed: it is what is
      recorded that was too little, and not the core. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx
  HFXRun HFXInst HFXProxy HFXHops HFXWhole HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Msg HFXH2Front HFXH2Ex HFXH2PairEx QARead QAPair TRSafe TRBook TRSurplusEx TRCommon TRHop TRNumber TROrigin TRActualEx TRCheck TRStreams HSH2Proj HSH2Src TRGate TRVia2 TRVia2Ex.
From FvHttp Require HFH2Frames HFH2Message.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Set Default Goal Selector "!".
Local Abbreviation F := (h2_front lim top).

(* [TRWholeEx] has put another in its place. *)
Ltac yes ::= first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact fine_b | exact ok3_text | exact t502_text | exact hello_text | intros z; exact (ok3_reads _ z) | intros z; exact (t502_reads _ z)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].

(** ** Two at once *)
Definition both_ := pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (head_ 1 4 [o 136]) ++ pass_ Server 0 (data_ 1 1 (B "abc")) ++ pass_ Server 0 (data_ 3 1 (B "abc")).
Definition replies_ : list wev := match drive (ends_in two_asks) both_ with Some (es, _) => es | None => [] end.
Definition at_end : wst := match drive (ends_in two_asks) both_ with Some (_, s) => s | None => wst0 end.
Definition many (n : nat) : list (pev F) := (downs (told two_asks) ++ mid ++ [@PGive F (HGive 3 0 ans) [OfHand (1 - n)]; @PGive F (HGive 1 0 ans) [OfHand n]]) ++ downs replies_.
Theorem many_run n : n < 2 -> ran2 turner (many n).
Proof.
  intros L. pose proof (PR_here F turner cx origin2 hst0) as R.
  assert (D : drive wst0 two_asks = Some (told two_asks, ends_in two_asks)).
  { assert (G : goes two_asks = true) by (vm_compute; reflexivity). unfold told, ends_in, goes in *. destruct (drive wst0 two_asks) as [[? ?]|]; [reflexivity|discriminate G]. }
  apply (acts_down _ _ _ _ _ _ _ _ _ _ _ R) in D; [|intros i; apply nothing_said; vm_compute; reflexivity]. clear R. cbn [app] in D. fold (downs (told two_asks)) in D.
  hold2 1 (HWhole (fields2 qa) [] []). hold2 3 (HWhole (fields2 qb) [] []). open2. open2.
  asked2 constr:(0) qa constr:(0). asked2 constr:(1) qb constr:(1). pick2 ha. pick2 hb.
  assert (P : forall t i, picks t = [ha; hb] -> forall k, k < 2 -> GivenOf turner t ((i, 0), ans) (OfHand k)).
  { intros t i E [|[|k]] Lk; [| |lia]; cbn [GivenOf]; rewrite E; [exists ha|exists hb]; (split; [reflexivity|exists 0, ok3_r, (B "200"); split; [reflexivity|split; vm_compute; reflexivity]]). }
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst (Hst ?a ?b ?l) ?u) |- _ => assert (R1 : PRun (F := F) G c d hst0 (t ++ [@PGive F (HGive 3 0 ans) [OfHand (1 - n)]]) (mkPst (F := F) (Hst a b (l ++ [((3, 0), ans)])) u)) end.
  { refine (PR_step F _ _ _ hst0 _ _ _ _ ltac:(eassumption) (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (HS_give lim top _ _ [] 3 ans)|discriminate|]. constructor; [|constructor]. apply P; [vm_compute; reflexivity|lia]. }
  match type of R1 with PRun ?G ?c ?d _ ?t (mkPst (Hst ?a ?b ?l) ?u) => assert (R2 : PRun (F := F) G c d hst0 (t ++ [@PGive F (HGive 1 0 ans) [OfHand n]]) (mkPst (F := F) (Hst a b (l ++ [((1, 0), ans)])) u)) end.
  { refine (PR_step F _ _ _ hst0 _ _ _ _ R1 (PS_give F _ _ _ _ _ _ _ _ _ _ _ _)); [exact (HS_give lim top _ _ [((3, 0), ans)] 1 ans)|discriminate|]. constructor; [|constructor]. apply P; [vm_compute; reflexivity|lia]. }
  assert (E : drive (ends_in two_asks) both_ = Some (replies_, at_end)).
  { assert (G : match drive (ends_in two_asks) both_ with Some _ => true | None => false end = true) by (vm_compute; reflexivity). unfold replies_, at_end. destruct (drive _ both_) as [[? ?]|]; [reflexivity|discriminate G]. }
  eexists. unfold many. refine (acts_down _ _ _ _ _ _ _ _ _ _ _ _ E _); [|].
  - match type of R2 with PRun _ _ _ _ ?t _ => match goal with |- PRun _ _ _ _ ?t' _ => replace t' with t; [exact R2|] end end. unfold mid, asks2. rewrite <- !app_assoc. reflexivity.
  - assert (One : forall es, es = [HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")] -> Follows [ans] es) by (intros es ->; exists [], [[HFH2Frames.Head false [(B ":status", B "200")]; HFH2Frames.Chunk true (B "abc")]]; split; [reflexivity|]; constructor; [exact ans_renders|constructor]).
    intros [|[|[|[|i]]]]; try (exists [], []; split; [vm_compute; reflexivity|constructor]); apply One; vm_compute; reflexivity.
Qed.
Lemma many_same n : (forall c, up_ev c (many n) = up_ev c (story 0)) /\ sends (many n) = sends (story 0) /\ holds (many n) = holds (story 0) /\ picks (many n) = picks (story 0).
Proof. split; [intros c; unfold many, story, up_ev|split; [|split]; unfold many, story, sends, holds, picks]; rewrite !flat_map_app; reflexivity. Qed.
Lemma many_caused n c : c < 2 -> CausedBy F (many n) (if c =? 0 then ha else hb) (ClientRequest (if c =? 0 then 1 else 3)).
Proof.
  intros L. destruct (many_same n) as (U & S & H & _). destruct (story_caused 0 c L _ eq_refl) as (j & z & A & N & O). exists j, z. rewrite U. unfold on_, origin_ in *. rewrite S, H. auto.
Qed.
Lemma many_gives n : gives (many n) = [(((3, 0), ans), OfHand (1 - n)); (((1, 0), ans), OfHand n)].
Proof. vm_compute. reflexivity. Qed.
Theorem many_right : ran2 turner (many 0) /\ InStep2 lim top (many 0).
Proof.
  pose proof (many_run 0 Nat.lt_0_2) as R. split; [exact R|]. destruct (many_same 0) as (U & _). split; [intros c; rewrite U; apply (proj1 (proj2 turned_right))|]. split.
  - intros i k a src h v I H _. rewrite many_gives in I. destruct I as [I|[I|[]]]; injection I as <- <- <- <-; vm_compute in H; injection H as <-; [exact (many_caused 0 1 Nat.lt_1_2)|exact (many_caused 0 0 Nat.lt_0_2)].
  - intros x src h m c g l s I _ H _ _ _ _ Ig _. rewrite many_gives in I. destruct I as [I|[I|[]]]; injection I as <- <-; vm_compute in H; injection H as <-; vm_compute in Ig; (destruct Ig as [Ig|[]]; now injection Ig).
Qed.
Theorem many_wrong : ran2 turner (many 1) /\ ~ Core (All2 lim top (many 1)) /\ conns (many 1) = conns (many 0).
Proof.
  destruct (many_run 1 Nat.lt_1_2) as (s & R). split; [exists s; exact R|]. split; [|unfold many, conns; rewrite !flat_map_app; reflexivity]. destruct (many_same 1) as (U & _).
  refine (via_wrong lim top _ _ _ (many 1) s 1 0 ans (OfHand 1) hb (ClientRequest 3) (0, 2, true, true) R (fun c => eq_ind_r Straight_ (story_straight 0 c) (U c)) _ _ _ (many_caused 1 1 Nat.lt_1_2) _); [rewrite many_gives; right; now left|vm_compute; reflexivity|vm_compute; reflexivity|discriminate].
Qed.

(** ** What the streams alone miss *)
Lemma spans_items ans : forall us vs a, map u_item us = map u_item vs -> spans ans a us = spans ans a vs.
Proof.
  assert (E : forall us vs, map u_item us = map u_item vs -> EndsStream us = EndsStream vs).
  { intros us vs H. assert (Q : forall l, EndsStream l = match rev (map u_item l) with x :: _ => fin_of x | [] => false end) by (intros l; unfold EndsStream; rewrite <- map_rev; destruct (rev l); reflexivity). now rewrite !Q, H. }
  induction us as [|u us IH]; intros [|v vs] a H; try discriminate H; [reflexivity|]. pose proof (f_equal (@List.length _) H) as Ln. rewrite !length_map in Ln. injection Ln as Ln. pose proof (E _ _ H) as Es. cbn [map] in H. injection H as H1 H2. cbn [spans]. unfold interim_unit. rewrite H1, (IH _ (S a) H2), Es. cbn [List.length]. rewrite Ln. reflexivity.
Qed.
Definition twice_ : list wev := told (two_asks ++ one_answer ++ pass_ Server 0 (head_ 3 4 ok_) ++ pass_ Server 0 (data_ 3 1 (B "abc"))).
Theorem unseen : Core (Streams refiled) /\ ~ Core (Conn2 refiled).
Proof.
  split; [|exact refiled_out]. assert (C : Core (Streams twice_)) by (refine (streams_core lim top _ (ends_in _) _); apply told_runs; vm_compute; reflexivity). revert C. apply core_less.
  assert (Less : forall w w' : list uinst, map u_item w = [] \/ map u_item w = map u_item w' -> forall v x, w = v ++ x -> forall ans f z l h, In (f, z, l, h) (spans ans 0 v) -> exists v' x', w' = v' ++ x' /\ In (f, z, l, h) (spans ans 0 v')).
  { intros w w' [E|E] v x Ew ans f z l h I; subst w; rewrite map_app in E.
    - apply app_eq_nil in E as [E _]. destruct v; [destruct I|discriminate E].
    - symmetry in E. apply map_eq_app in E as (v' & x' & -> & E1 & E2). exists v', x'. split; [reflexivity|]. now rewrite (spans_items ans v' v 0 E1). }
  assert (Sd : forall who i, map u_item (said_units who i refiled) = [] \/ map u_item (said_units who i refiled) = map u_item (said_units who i twice_)) by (intros [|] [|[|[|[|i]]]]; first [left; vm_compute; reflexivity|right; vm_compute; reflexivity]).
  assert (Kp : forall who i, map u_item (kept_units who i refiled) = [] \/ map u_item (kept_units who i refiled) = map u_item (kept_units who i twice_)) by (intros [|] [|[|[|[|i]]]]; first [left; vm_compute; reflexivity|right; vm_compute; reflexivity]).
  intros f T. destruct T as [up i v w f z l h E I|up i v w f z l h E I|up i f z l O I|i f z l h I].
  - destruct (Less _ _ (Sd (sender up) i) _ _ E _ _ _ _ _ I) as (v' & x' & E' & I'). exact (T_said _ up i v' x' _ _ _ _ E' I').
  - destruct (Less _ _ (Kp (other (sender up)) i) _ _ E _ _ _ _ _ I) as (v' & x' & E' & I'). exact (T_kept _ up i v' x' _ _ _ _ E' I').
  - exfalso. destruct up, i as [|[|[|[|i]]]]; vm_compute in O; discriminate O.
  - destruct (Sd Server i) as [E|E]; [destruct (said_units Server i refiled); [destruct I|discriminate E]|]. rewrite (spans_items true _ _ 0 E) in I. exact (T_for _ _ _ _ _ _ I).
Qed.
