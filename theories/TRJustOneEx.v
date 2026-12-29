(** * SD-2.0: grounds in HTTP/1.1, and the earlier executions
      (SD2-F37)

    - [regress1]: of the earlier executions with HTTP/1.1 on both sides,
      those with the right response are secure, also where the
      intermediary hands on a response that it has not read to its end;
      those with another's response are not.  Each end had grounds in all
      of them: what went wrong is whose response it was.
    - [blind_grounds]: a server refuses a request before it knows its
      method and frames the answer with content; the client had asked with
      HEAD and takes it to end with its header section.  Both keep to
      their own rule on what they have, so both have grounds, and the
      facts are at odds.  So the grounds of each end do not give the core.
    - [cut_grounds]: a response that ended with the connection, and was cut
      short of what was meant, is taken on grounds, in step.
    - [bare_early_open]: a client takes a response that would end with the
      connection for whole, when all of it has come and the server has not
      closed.  This ([bare_early]) is no execution of HF's.  The core holds, and holds as
      well when the server closes afterwards ([bare_later]); it had no
      grounds, and does not come to have them. *)
From Stdlib Require Import String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink HFXPairEx HFXOctets QACross XOneView TRJoint TRSync TRDown TRServe TRStory TRStoryEx TRMend QARead QAKeep QAPair QABound TREnds TRBook TRSafe TRPairs TRSurplusEx TRDownEx TRPairsEx TRWhole QAPairEx TRWholeEx TRCommon TRHop TRNumber TRStand TRAcross TROrigin TRActual TRFound TRCause TRCheck TRObserve HSIdle HFXOctetsEx TROnePlace TRLinked TRActualEx TRLinkedEx TREndsEx TRCommitEx TRBlindEx TRTrust TRPublic.
From FvHttp Require Import TRSettled TRStandard TRBind TROnePlace TRFound TRStand TRPublic TRBindEx TRPublicEx TRJust TRJustOne TRJustVia.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation ran G t := (exists s, Pair (std px) (std origin2) cl2 px cx origin2 G t s).
Local Abbreviation Secure_ := (Secure1 cl2 px origin2).
Local Abbreviation Grounded_ := (Grounded1 cl2 px origin2).
Ltac straight := let c := fresh in intros c; destruct c as [|[|[|c]]]; vm_compute; reflexivity.
Theorem regress1 : Secure_ (HFXPairEx.tale 0) /\ Secure_ prompt /\ ~ Read_whole cl2 px prompt /\
  (Grounded_ early /\ ~ Secure_ early) /\ (Grounded_ (HFXPairEx.tale 1) /\ ~ Secure_ (HFXPairEx.tale 1)) /\ (Grounded_ borrowed /\ ~ Secure_ borrowed).
Proof.
  destruct right_stays as ((s1 & R1) & I1). destruct prompt_stays as ((s2 & R2) & I2 & _). destruct early_stays as ((s3 & R3) & D3 & _). destruct crossed_stays as ((s4 & R4) & D4 & _). destruct borrowed_stays as ((s5 & R5) & D5 & _).
  split; [apply (secure1_is _ _ _ _ _ _ _ R1); [straight|exact I1]|]. split; [apply (secure1_is _ _ _ _ _ _ _ R2); [straight|exact I2]|]. split; [exact prompt_unread|].
  split; [split; [exact (grounded1_run _ _ _ _ _ _ _ R3)|intros [C _]; exact (D3 C)]|]. split; [split; [exact (grounded1_run _ _ _ _ _ _ _ R4)|intros [C _]; exact (D4 C)]|]. split; [exact (grounded1_run _ _ _ _ _ _ _ R5)|intros [C _]; exact (D5 C)].
Qed.
Theorem blind_grounds : Justified1 HSIdle.srv_lim TRBlindEx.blind /\ ~ Core (Wire TRBlindEx.blind).
Proof. destruct TRBlindEx.blind_ends as (b & R & _ & _ & _ & _ & _ & _ & _ & _ & N). split; [exact (just1_run _ _ _ _ R)|exact N]. Qed.
Theorem cut_grounds : Justified1 origin2 short /\ Core (Wire short).
Proof. destruct cut_fine as (b & R & _ & _ & _ & _ & C). split; [exact (just1_run _ _ _ _ R)|exact C]. Qed.

(** ** Before the end *)
Definition bare_early : list xev := bare1 ++ [XcArrive chead; XcRead 0 bare_r 0 (List.length chead) true MClosed].
Definition bare_later : list xev := bare_early ++ [XsShut; XcEnd EFin].
Lemma early_none l : ~ Justified1 origin2 (bare_early ++ l).
Proof.
  intros J. destruct (J (bare1 ++ [XcArrive chead]) (XcRead 0 bare_r 0 (List.length chead) true MClosed) l) as [G _]; [reflexivity|]. destruct (G 0 0 (List.length chead) true false) as (_ & _ & _ & q & r & x' & Q & _ & _ & T); [now left|].
  replace (c_in (fst (replay (bare1 ++ [XcArrive chead])))) with chead in T by (vm_compute; reflexivity). replace (nth_error (c_sent (fst (replay (bare1 ++ [XcArrive chead])))) 0) with (Some qa) in Q by (vm_compute; reflexivity). injection Q as <-.
  destruct T as [(u & h & Eu & U)|(E & _)]; [|vm_compute in E; discriminate E]. replace (req_method qa) with (B "GET") in U by (vm_compute; reflexivity). pose proof bare_close as C. refine (not_close _ _ _ _ _ _ _ _ x' [] U C _ (rprofile_le_lenient _) (fun x r => byclose_mono _ x r)). now rewrite app_nil_r.
Qed.
Lemma settled_early r g m : flat_map ev_gens r = [] -> Settled (bare1 ++ r) g m -> Settled bare1 g m.
Proof.
  intros Er (u1 & e & u2 & E & I & M). symmetry in E. apply app_eq_app in E as (x & [[A B]|[A B]]).
  - exfalso. rewrite B, flat_map_app in Er. apply app_eq_nil in Er as [_ Er]. cbn [flat_map] in Er. destruct (ev_gens e); [exact I|discriminate Er].
  - destruct x as [|y x]; [exfalso; cbn in B; rewrite <- B in Er; cbn [flat_map] in Er; destruct (ev_gens e); [exact I|discriminate Er]|]. injection B as <- B. exists u1, e, x. auto.
Qed.
Lemma commits_early r r' g z e : flat_map ev_gens r = [] -> outs ToClient r = [] -> outs ToClient r' = [] -> (In XsShut r -> In XsShut r') -> Commits (bare1 ++ r) g z e -> Commits (bare1 ++ r') g z e.
Proof.
  intros Er O O' Sh C. assert (Sb : ~ In XsShut bare1) by (intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I).
  assert (W : forall l, outs ToClient l = [] -> wrote_ (bare1 ++ l) = wrote_ bare1) by (intros l Q; unfold wrote_, outs in *; rewrite flat_map_app, Q, app_nil_r; reflexivity). assert (Ew : wrote_ (bare1 ++ r) = wrote_ (bare1 ++ r')) by (now rewrite !W).
  inversion C as [L|Fg L|m k M U L|m r0 M B L S]; subst; rewrite ?Ew in *.
  - now apply C_sent.
  - now apply C_more.
  - exact (C_done _ _ m k (settled_more _ _ _ _ (settled_early _ _ _ Er M)) U L).
  - refine (C_shut _ _ m r0 (settled_more _ _ _ _ (settled_early _ _ _ Er M)) _ L _); [unfold put_of in *; now rewrite <- Ew|]. apply in_or_app. right. apply Sh. apply in_app_or in S as [S|S]; [destruct (Sb S)|exact S].
Qed.
(** Of either, each fact is one of the execution that waits for the end. *)
Lemma front_of (t t1 t2 : list xev) : t = t1 ++ t2 -> t1 = firstn (List.length t1) t.
Proof. intros ->. rewrite firstn_app, firstn_all, Nat.sub_diag. cbn. now rewrite app_nil_r. Qed.
Lemma bare_parts t1 t2 : bare_later = t1 ++ t2 -> exists u1 u2, bare3 = u1 ++ u2 /\ book_of t1 = book_of u1 /\ gives_ t1 = gives_ u1 /\ forall g z e, Commits t1 g z e -> Commits u1 g z e.
Proof.
  intros E. pose proof (front_of _ _ _ E) as F1. pose proof (f_equal (@List.length _) E) as L. rewrite length_app in L. change (List.length bare_later) with 10 in L. destruct (Nat.le_gt_cases (List.length t1) 6) as [Q|Q].
  - exists t1, (skipn (List.length t1) bare3). split; [|auto]. rewrite <- (firstn_skipn (List.length t1) bare3) at 1. f_equal. rewrite F1 at 2. symmetry. revert Q. generalize (List.length t1). intros n Q. do 7 (destruct n as [|n]; [reflexivity|]). lia.
  - assert (C : exists r r', t1 = bare1 ++ r /\ (r' = [] \/ r' = [XsShut]) /\ flat_map ev_gens r = [] /\ outs ToClient r = [] /\ (In XsShut r -> In XsShut r') /\ book_of (bare1 ++ r) = book_of (bare1 ++ r') /\ gives_ (bare1 ++ r) = gives_ (bare1 ++ r')).
    { assert (N : List.length t1 = 7 \/ List.length t1 = 8 \/ List.length t1 = 9 \/ List.length t1 = 10) by lia. rewrite F1. destruct N as [-> |[-> |[-> | ->]]]; [exists [XcArrive chead], []|exists (skipn 6 bare_early), []|exists (firstn 3 (skipn 6 bare_later)), [XsShut]|exists (skipn 6 bare_later), [XsShut]]; (split; [reflexivity|]); (split; [auto|]); (split; [reflexivity|]); (split; [reflexivity|]); (split; [|split; vm_compute; reflexivity]).
      - intros [I|[]]; discriminate I.
      - intros I. cbn in I. destruct I as [I|[I|[]]]; discriminate I.
      - intros _. now left.
      - intros _. now left. }
    destruct C as (r & r' & -> & Hr & G & O & Sh & Bk & Gi). exists (bare1 ++ r'), (skipn (List.length (bare1 ++ r')) bare3). split; [destruct Hr as [-> | ->]; reflexivity|]. split; [exact Bk|]. split; [exact Gi|]. intros g z e. apply commits_early; auto. destruct Hr as [-> | ->]; reflexivity.
Qed.
Lemma bare_facts t : (exists t', bare_later = t ++ t') -> begun t = begun bare3 -> files_ t = files_ bare3 -> gives_ t = gives_ bare3 -> book_of t = book_of bare3 -> forall f, Wire t f -> Wire bare3 f.
Proof.
  intros (t' & E) Eb Ef Eg Ek f W. destruct W as [i y N|t1 t2 a n f0 E1 I|t1 t2 g l s z e E1 I C|i a z f0 s I|g l s a n I N|g l s I N|g s I|i a z s I L].
  - apply W_req. now rewrite <- Eb.
  - destruct (bare_parts t1 (t2 ++ t')) as (u1 & u2 & U & B & _); [now rewrite E, E1, <- app_assoc|]. rewrite B in I. exact (W_got _ _ _ _ _ _ U I).
  - destruct (bare_parts t1 (t2 ++ t')) as (u1 & u2 & U & _ & G & H); [now rewrite E, E1, <- app_assoc|]. rewrite G in I. exact (W_give _ _ _ _ _ _ _ _ U I (H _ _ _ C)).
  - rewrite Ef in I. exact (W_file _ _ _ _ _ _ I).
  - rewrite Eg in I. rewrite Ek in N. exact (W_for _ _ _ _ _ _ I N).
  - rewrite Eg in I. rewrite Ek in N. exact (W_none _ _ _ _ I N).
  - rewrite Eg in I. exact (W_out_s _ _ _ I).
  - rewrite Ef in I. exact (W_out_c _ _ _ _ _ I L).
Qed.
Theorem bare_early_open : ~ Justified1 origin2 bare_early /\ ~ Justified1 origin2 bare_later /\ Core (Wire bare_early) /\ Core (Wire bare_later) /\ In (0, 0, List.length chead, true, false) (files_ bare_early) /\ ~ In XsShut bare_early.
Proof.
  split; [rewrite <- (app_nil_r bare_early); apply early_none|]. split; [apply early_none|]. split; [|split; [|split; [now left|intros I; vm_compute in I; repeat (destruct I as [I|I]; [discriminate I|]); exact I]]].
  - refine (core_less _ _ (bare_facts bare_early _ _ _ _ _) bare_fine); [exists [XsShut; XcEnd EFin]; reflexivity|vm_compute; reflexivity..].
  - refine (core_less _ _ (bare_facts bare_later _ _ _ _ _) bare_fine); [exists []; symmetry; apply app_nil_r|vm_compute; reflexivity..].
Qed.
