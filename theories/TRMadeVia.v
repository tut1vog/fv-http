(** * SD-2.0-X, SD2-F51: an intermediary before a server that answers in
      any order

    [TRMade] is of one connection.  Here that connection stands behind an
    intermediary, with the source of each response by its making.

    - [back_any]: HTTP/1.1 as [HXOrder.ORun] has it, for [HFXBack]: any
      rules and any order of the responses.  What the intermediary can
      take in hand is what its reading shows, as in [HFXBackH1];
    - [up_made]: it is such a side as [TRDesyncPair] asks for, with the
      facts [TRMade.Sourced_], pledges and all;
    - [made_exact]: so for the whole execution, whichever version is
      spoken before the intermediary, the core holds exactly where there
      is no desync;
    - [carried]: where the core fails on a connection behind it, it fails
      of the whole. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFMultiEx HFXPairEx Bytes Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXHops HFXProxy HFXBack HFXBackH1 QARead QABound TRBook TRCommon TROrigin TRHop TRTalk TRCross TRBack TRBackKinds TRDesync TRPledge TRDesyncVia TRDesyncPair TRShape HXWrite HXReply HXPledge HXOrder HXOrderEx TRHistOrder TRMade.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Any.
Variables (hd : hrule) (g : rules) (o : orule) (c : ccfg) (d : scfg).
Hypothesis Te : Telling (R_read g).
Hypothesis Pl : Plain_ g.
Definition back_any : back := mkBack ost oev qinst rsp1 nat ofresh (OStep hd g o c d) (fun _ e => hd_error (begun (wire [e]))) qi_at (fun l s r => shows1 (wire l) (o_two s) r) r1_at.
Lemma conn_any l s : BConn back_any l s -> ORun hd g o c d l s.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (OR_step _ _ _ _ _ _ _ _ _ IH S)]. Qed.
Lemma asks_any_ l : asks_of back_any l = begun (wire l).
Proof.
  induction l as [|e l IH] using rev_ind; [reflexivity|]. rewrite asks_snoc, IH, wire_app. unfold begun at 2. rewrite flat_map_app. f_equal. cbn [b_asks back_any].
  destruct e as [[e|x cl f|]| | |]; try reflexivity. destruct e; reflexivity.
Qed.
Local Abbreviation K := (Sourced_ g c d).
Lemma source_only t p q : K t (Answers p q) <-> Sourced t (Answers p q).
Proof. split; [intros [H|(? & ? & _ & H)]; [exact H|discriminate H]|now left]. Qed.
Lemma none_only t p : K t (Stray p) <-> Sourced t (Stray p).
Proof. split; [intros [H|(? & ? & _ & H)]; [exact H|discriminate H]|now left]. Qed.
Theorem talk_any_ t s : ORun hd g o c d t s -> Talk (K t) req1.
Proof.
  intros R. constructor.
  - intros m r [H|(? & ? & _ & H)]; [|discriminate H]. inversion H as [f E W| | |]; subst. inversion W.
  - intros p q H%source_only. inversion H as [f E W| | |]; subst; [discriminate E|reflexivity|reflexivity].
  - intros p q Q H%source_only. inversion H as [f E W| | |]; subst; [discriminate E|discriminate Q|discriminate Q].
  - intros p q q' H%source_only H'%source_only. exact (source_one _ _ _ _ _ Te Pl _ _ _ _ _ R H H').
  - intros p q S%none_only H%source_only. exact (source_not_none _ _ _ _ _ Pl _ _ _ _ R H S).
  - intros a k Q [S|(? & ? & _ & [= ->])] Ec U; [|reflexivity]. apply sourced_says in S. exact (t_last _ _ (talk1 (wire t)) _ _ Q S Ec U).
Qed.
Theorem up_any : Up_ok_ back_any K req_at1 req1.
Proof.
  constructor.
  - intros l s C. exact (talk_any_ _ _ (conn_any _ _ C)).
  - reflexivity.
  - intros x y E. now injection E.
  - intros l s C. apply conn_any in C. rewrite asks_any_. pose proof (order_shape _ _ _ _ _ Pl _ _ C) as Sh. change (NoDup (map qi_at (begun (wire l)))). apply NoDup_nth_error. intros i j Li E. rewrite !nth_error_map in E.
    destruct (nth_error (begun (wire l)) i) as [x|] eqn:Xi; [|apply nth_error_None in Xi; rewrite length_map in Li; lia]. destruct (nth_error (begun (wire l)) j) as [y|] eqn:Yj; [|discriminate E]. cbn in E. injection E as E.
    pose proof (h_ask _ Sh _ _ Xi). pose proof (h_ask _ Sh _ _ Yj). apply (h_one _ Sh (qi_at x)); [exists x|exists y]; (split; [assumption|lia]).
Qed.
Lemma inner_any t e : deeds_o g c d t e -> inner e.
Proof. intros [H|(a & n & _ & ->)]; [|exact I]. destruct H as [e E W| | |]; try exact I. destruct W; exact I. Qed.
Definition up_made : side_up.
Proof.
  refine (Side_up back_any _ K req_at1 rsp_at1 req1 up_any (deeds_o g c d) (fun _ => True) inner_any _ _ _).
  - intros l s C _. symmetry. exact (formal_exact _ _ _ _ _ Pl _ _ (conn_any _ _ C)).
  - intros l p q. rewrite source_only. split.
    + intros H. left. inversion H as [f E W|x j k M N|x M|x cl f t1 t2 E N]; subst; [discriminate E|exact (E_made _ _ _ _ M N)|exact (E_early _ _ _ _ _ _ eq_refl N)].
    + intros [H|(? & ? & _ & H)]; [|discriminate H]. inversion H as [f E W|x j k M N|x M|x cl f t1 t2 E N]; subst; [discriminate E|exact (S_for _ _ _ _ M N)|exact (S_early _ _ _ _ _ _ eq_refl N)].
  - intros l p. rewrite none_only. split.
    + intros H. left. inversion H as [f E W|x j k M N|x M|]; subst; [discriminate E|exact (E_none _ _ M)].
    + intros [H|(? & ? & _ & H)]; [|discriminate H]. inversion H as [f E W|x j k M N|x M|]; subst; [discriminate E|exact (S_none _ _ M)].
Defined.
Theorem made_exact (a : side_down) (G : plan (dw_F a) (uw_B up_made)) t s : BRun G (dw_0 a) t s -> dw_Good a (downs_b t) -> Given_labelled a up_made t ->
  (Core (facts_all a up_made t) <-> ~ Desync (deeds_all a up_made t)).
Proof. intros R Gd La. exact (sides_exact a up_made G t s R Gd (fun _ => I) La). Qed.
Theorem carried (a : side_down) (G : plan (dw_F a) (uw_B up_made)) t s i : BRun G (dw_0 a) t s -> ~ Core (K (ups_b i t)) -> ~ Core (facts_all a up_made t).
Proof. intros R N C. apply N. exact (proj1 (proj2 (proj1 (run_exact _ _ G _ _ _ _ _ _ _ _ _ (dw_ok a) (uw_ok up_made) _ _ R) C)) i). Qed.

(** ** Every such execution stands behind some intermediary
    Here it asks for itself, and no client is there; so what is said above
    is said of something. *)
Variable F : front.
Definition alone : plan F back_any := mkPlan _ _ (fun _ _ => False) (fun _ => True) (fun _ _ => False) (fun _ _ => False) (fun _ => False).
Definition put_up (e : oev) : bev F back_any := match hd_error (begun (wire [e])) with Some x => @BSend F back_any 0 e x None | None => @BUp F back_any 0 e end.
Theorem alone_run d0 t s : ORun hd g o c d t s -> BRun alone d0 ((@BOpen F back_any) :: map put_up t) (@mkBst F back_any d0 [s]) /\ ups_b 0 ((@BOpen F back_any) :: map put_up t) = t.
Proof.
  induction 1 as [|t s e s' _ [IH U] S].
  - split; [|reflexivity]. exact (BR_step _ _ _ _ [] _ _ _ (BR_here _ _ _ _) (BS_open _ _ _ [] d0 [])).
  - rewrite map_app. cbn [map]. change ((@BOpen F back_any) :: map put_up t ++ [put_up e]) with (((@BOpen F back_any) :: map put_up t) ++ [put_up e]). split.
    + refine (BR_step _ _ _ _ _ _ _ _ IH _). unfold put_up at 2. destruct (hd_error (begun (wire [e]))) as [x|] eqn:E.
      * exact (BS_send _ _ alone _ d0 [] s e s' [] x None S E I).
      * exact (BS_up _ _ alone _ d0 [] s e s' [] S E).
    + unfold ups_b in *. rewrite flat_map_app, U. f_equal. cbn. unfold put_up. destruct (hd_error (begun (wire [e]))); reflexivity.
Qed.
End Any.

(** ** PH-42 behind an intermediary
    A server that has read two requests answers the second first
    ([HXOrderEx.crossed_half]).  Whatever intermediary has this on one of
    its connections, and whatever it makes of the response, the core fails
    of the whole, and there is a desync.  Read by the place, the same
    connection has nothing wrong ([TRHistOrder.place_blind]). *)
Definition up_free : side_up := up_made hstd g0 each_once cl2 origin2 (telling_std origin2) (plain_std cl2 origin2).
Theorem crossed_formal : ~ Core (Sourced_ g0 cl2 origin2 crossed_half) /\ Desync (deeds_o g0 cl2 origin2 crossed_half) /\ Core (Wire (wire crossed_half)).
Proof.
  destruct order_desync as (A & _). assert (D : Desync (deeds_s crossed_half)) by apply A. split; [|split].
  - intros C. destruct crossed_half_run as (x & R). exact (proj1 (sourced_std _ _ _ _ _ _ R) (formal_less _ _ _ _ C) D).
  - refine (desync_more _ _ _ D). intros e H. now left.
  - exact (proj1 place_blind).
Qed.
Theorem crossed_behind (a : side_down) (G : plan (dw_F a) (uw_B up_free)) t s i : BRun G (dw_0 a) t s -> ups_b i t = crossed_half -> ~ Core (facts_all a up_free t).
Proof. intros R E. apply (carried _ _ _ _ _ _ _ a G t s i R). intros C. apply (proj1 crossed_formal). rewrite <- E. exact C. Qed.
Theorem crossed_reached (F : front) d0 : exists t s, BRun (alone hstd g0 each_once cl2 origin2 F) d0 t s /\ ups_b 0 t = crossed_half.
Proof. destruct crossed_half_run as (x & R). eexists _, _. exact (alone_run hstd g0 each_once cl2 origin2 F d0 _ _ R). Qed.
