(** * SD-2.0-IX: with HTTP/1.1 on both sides nothing has changed

    HTTP/1.1 before the intermediary and behind it is one of the nine
    pairs.  An execution of [HFXProxy] is one of [HFXBack] ([HFXBackH1]),
    and the records that [TRBack] reads off it are those of [TRCrossH1]
    ([sent_same_], [given_same_]).  So [eleven_is]: the interface of
    HTTP/1.1, [TRActual.InStep], says of it what [TRBackKinds.in_step_b]
    says. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXBack HFXBackH1 QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual TRFound TRLinked TRActual TRGate TRCross TRTalk TRCrossH1 TRBack TRBackKinds.
Import ListNotations.
Set Default Goal Selector "!".

Lemma step_ext {E Ld Lu Rq : Type} (Dn Dn' : @fact E Ld -> Prop) (Up Up' : nat -> @fact E Lu -> Prop) (Se Se' : nat -> @spot Lu -> Origin Rq -> Prop) (Gi Gi' : @spot Ld -> Rq -> option (nat * @spot Lu) -> Prop) :
  Dn = Dn' -> (forall c, Up c = Up' c) -> (forall c q o, Se c q o <-> Se' c q o) -> (forall m i c p, Gi m i (Some (c, p)) <-> Gi' m i (Some (c, p))) -> In_step Dn Up Se Gi -> In_step Dn' Up' Se' Gi'.
Proof.
  intros <- EU ES EG (A & B & D & Fi). split; [exact A|]. split; [intros c; rewrite <- EU; exact (B c)|]. split.
  - intros m i c p q G An. apply EG in G. destruct (D _ _ _ _ _ G An) as (q' & Au & S). exists q'. rewrite <- EU. split; [exact Au|now apply ES].
  - intros m i c p x y G X Y. apply EG in G. rewrite <- EU in Y. exact (Fi _ _ _ _ _ _ G X Y).
Qed.
Section Eleven_.
Variables (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Local Abbreviation B := (h1_back cu su).
Variable G : program F.
Local Abbreviation Run := (PRun (F := F) G cu su jfresh).
Local Abbreviation b_ t := (map (ev1 cu su F) t).
Lemma sent_same_ t s c q o : Run t s -> (Sent1 F t c q o <-> SentB F B req_at1 (b_ t) c q o).
Proof.
  intros R. destruct (same_records cu su F G _ _ _ R) as (H & _ & _ & S). unfold Sent1, SentB, origin_b, origin_. rewrite H. split.
  - intros (y & I & E & -> & O). rewrite <- S in I. apply in_map_iff in I as (x & <- & I). exists x. auto.
  - intros (x & I & E & -> & O). exists (mkSending (sn_conn x) (sn_ask x) (sn_src x)). rewrite <- S. split; [exact (in_map (fun x : sent B => mkSending (sn_conn x) (sn_ask x) (sn_src x)) _ _ I)|auto].
Qed.
Lemma given_same_ t s m i c p : Run t s -> (Given11 cd sd t m i (Some (c, p)) <-> GivenB F B Stood1_ rsp_at1 (b_ t) m i (Some (c, p))).
Proof.
  intros R0. pose proof (proj2 (qa_pair_std _ _ _ _ _ _ _) R0) as R. pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. destruct (same_records cu su F G _ _ _ R0) as (_ & P & Gv & _). destruct (same_wires cu su F G _ _ _ R0) as (W & _).
  unfold Given11, GivenB, hand_b. rewrite P, Gv, W. split.
  - intros (x & s0 & h & Be & Ha & -> & -> & E). exists x, s0. split; [exact (proj2 (began_put _ _ _ _ _ Be))|]. split; [split; [reflexivity|exact (began_wrote _ _ _ _ _ Be)]|]. split; [reflexivity|]. rewrite E. destruct s0 as [|k|k]; try discriminate Ha. cbn in Ha. rewrite nth_error_map, Ha. reflexivity.
  - intros (x & s0 & I & (-> & L) & -> & E). destruct s0 as [|k|k]; [discriminate E| |discriminate E]. rewrite nth_error_map in E. destruct (nth_error (picks t) k) as [h|] eqn:Pk; [|discriminate E]. exists x, (OfHand k), h. split; [|split; [exact Pk|]; split; [reflexivity|]; split; [reflexivity|exact E]].
    destruct (given_mark _ _ _ _ _ _ _ _ _ _ _ R I) as (l & w & M). refine (reached_began _ _ cd sd cu su G t s x (OfHand k) R I L _). exact (gen_some _ _ _ _ _ _ Rd (gives_in _ _ _ _ M)).
Qed.
Lemma flip {A C : Prop} : (A <-> C) -> (C <-> A). Proof. tauto. Qed.
(** The premise on [t] is that of [TRCrossH1.step11]. *)
Theorem eleven_is t s : Run t s -> (forall c, Straight_ (up_ev (F := F) c t)) ->
  (InStep cd sd t <-> InStepB F B Wire Stood1_ Wire req_at1 rsp_at1 (b_ t)).
Proof.
  intros R St. rewrite (step11 _ _ _ _ _ _ _ R St). destruct (same_wires cu su F G _ _ _ R) as (W & U). unfold InStepB. split; apply step_ext.
  - now rewrite W.
  - intros c. now rewrite U.
  - intros c q o. exact (sent_same_ _ _ _ _ _ R).
  - intros m i c p. exact (given_same_ _ _ _ _ _ _ R).
  - now rewrite W.
  - intros c. now rewrite U.
  - intros c q o. exact (flip (sent_same_ _ _ _ _ _ R)).
  - intros m i c p. exact (flip (given_same_ _ _ _ _ _ _ R)).
Qed.
End Eleven_.
