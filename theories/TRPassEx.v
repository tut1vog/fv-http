(** * SD-2.1-B2 (file TRPassEx): witnesses, through an intermediary

    [HFXPairEx.tale]: a client asks for two things; the intermediary sends
    each request on a connection of its own, reads a response on each, and
    answers the first request.  Every execution here has these events on
    every connection, in this order, so all that can be seen is the same
    ([all_alike]).  They differ in what [TRPass] puts next to it.

    - [right_]: every octet is of the response to the first request, and
      nothing is wrong ([right_fine]);
    - [wrong_]: all are of the other one; [tail_]: the first ten are of the
      right one and what follows of the other: a desync, both;
    - [tail_lost]: HF's record of the response ([PGive]) is right in
      [tail_], and so is what is seen from where the response starts;
    - [own_]: the intermediary made it by itself for this request, and
      took nothing: nothing is wrong;
    - [no_one]: what was taken was made for no request;
    - [detour_]: taken from the response to the second request and used
      for the second: from end to end it is right, and a desync all the
      same ([detour_out]);
    - [shared_]: as [wrong_], with a right to serve the first request from
      what was made for the second: then there is none ([shared_fine]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFServerRead HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXProxy HFXHops HFXPairEx QARead QAKeep QAPair QABound QACross TRBook TRSettled TRLine TREnds TRHop TRCommon TROrigin TRDesync TRDesyncVia TRUnits TRShape TRMade1 TRSpots TRRelay TRSides TRPass TRPairs TRPairsEx TRCheck TRHistOrder.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation F := (h1_front cl2 px).
Local Abbreviation T0 := (HFXPairEx.tale 0).
Local Abbreviation JRun_ := (JRun (std px) (std origin2) cl2 px cx origin2).

(** ** Checked by computing *)
Section Check.
Variables (srcd : nat -> option nat) (srcu : nat -> nat -> option nat) (orig : nat -> nat -> Origin nat) (from : nat -> list (nat * nat)).
Definition some_begun (x : option nat) (c : list xev) : bool := match x with None => true | Some j => j <? len (begun c) end.
Definition ready_at (src : nat -> option nat) (c : list xev) (x : xev) : bool := match x with XsWrite v => forallb (fun p => some_begun (src p) c) (seq (wrote_ c) (len v)) | _ => true end.
Definition drawn_at (t : list (pev F)) (x : xev) : bool := match x with XsWrite v => forallb (fun p => forallb (fun y => snd y <? arrived (up_ev (fst y) t)) (from p)) (seq (wrote_ (down_ev t)) (len v)) | _ => true end.
Definition sent_at (t : list (pev F)) (c : nat) (x : xev) : bool := match begun [x] with [] => true | _ => match orig c (len (begun (up_ev c t))) with ProxyOwn => true | ClientRequest i => i <? len (begun (down_ev t)) end end.
Definition ok_at (t : list (pev F)) (e : pev F) : bool := match e with
  | PDown e | PGive e _ => ready_at srcd (down_ev t) e && drawn_at t e
  | PUp c e | PSend c e _ => ready_at (srcu c) (up_ev c t) e && sent_at t c e | _ => true end.
Fixpoint ok_all (t l : list (pev F)) : bool := match l with [] => true | e :: l => ok_at t e && ok_all (t ++ [e]) l end.
Lemma ok_split l : forall t t1 e t2, ok_all t l = true -> l = t1 ++ e :: t2 -> ok_at (t ++ t1) e = true.
Proof.
  induction l as [|x l IH]; intros t t1 e t2 O E; [destruct t1; discriminate E|]. cbn in O. apply andb_true_iff in O as [O1 O2]. destruct t1 as [|y t1]; injection E as -> E; [now rewrite app_nil_r|]. subst l. rewrite <- (IH _ _ _ _ O2 eq_refl), <- app_assoc. reflexivity.
Qed.
Lemma flat_split {A B : Type} (f : A -> list B) (Sh : forall a, f a = [] \/ exists b, f a = [b]) t : forall a x b, flat_map f t = a ++ x :: b -> exists t1 e t2, t = t1 ++ e :: t2 /\ flat_map f t1 = a /\ f e = [x].
Proof.
  induction t as [|e t IH]; intros a x b E; [destruct a; discriminate E|]. cbn in E. destruct (Sh e) as [Z|(y & Z)]; rewrite Z in E; cbn in E.
  - destruct (IH _ _ _ E) as (t1 & e1 & t2 & -> & <- & H). exists (e :: t1), e1, t2. cbn. rewrite Z. auto.
  - destruct a as [|z a]; injection E as -> E; [exists [], e, t; auto|]. destruct (IH _ _ _ E) as (t1 & e1 & t2 & -> & <- & H). exists (e :: t1), e1, t2. cbn. rewrite Z. auto.
Qed.
Lemma begun_some j c : some_begun (Some j) c = true -> Begun1 j c. Proof. apply Nat.ltb_lt. Qed.
Theorem ok_in_time (t : list (pev F)) : ok_all [] t = true -> In_time cl2 px srcd srcu orig from t.
Proof.
  intros O. constructor.
  - intros a v b p j E L S. unfold down_ev in E. apply flat_split in E as (t1 & e & t2 & -> & <- & X); [|intros []; cbn; eauto]. pose proof (ok_split _ _ _ _ _ O eq_refl) as K. cbn [app] in K.
    destruct e as [x|x srcs| |c x|c x src|i w|h]; try discriminate X; injection X as ->; cbn [ok_at] in K; apply andb_true_iff in K as [K _]; cbn [ready_at] in K; rewrite forallb_forall in K; specialize (K p ltac:(apply in_seq; exact L)); rewrite S in K; exact (begun_some _ _ K).
  - intros c a v b p j E L S. unfold up_ev in E. apply flat_split in E as (t1 & e & t2 & -> & <- & X); [|intros []; cbn; auto; destruct (_ =? _); eauto]. pose proof (ok_split _ _ _ _ _ O eq_refl) as K. cbn [app] in K.
    destruct e as [x|x srcs| |c' x|c' x src|i w|h]; try discriminate X; cbn in X; destruct (Nat.eqb_spec c' c) as [->|]; try discriminate X; injection X as ->; cbn [ok_at] in K; apply andb_true_iff in K as [K _]; cbn [ready_at] in K; rewrite forallb_forall in K; specialize (K p ltac:(apply in_seq; exact L)); rewrite S in K; exact (begun_some _ _ K).
  - intros t1 e t2 v p c p' -> X L I. pose proof (ok_split _ _ _ _ _ O eq_refl) as K. cbn [app] in K.
    destruct e as [x|x srcs| |c' x|c' x src|i w|h]; try discriminate X; injection X as ->; cbn [ok_at] in K; apply andb_true_iff in K as [_ K]; cbn [drawn_at] in K; rewrite forallb_forall in K; specialize (K p ltac:(apply in_seq; exact L)); rewrite forallb_forall in K; exact (proj1 (Nat.ltb_lt _ _) (K _ I)).
  - intros t1 e t2 c x i -> X B Oi. pose proof (ok_split _ _ _ _ _ O eq_refl) as K. cbn [app] in K.
    destruct e as [y|y srcs| |c' y|c' y src|j w|h]; try discriminate X; cbn in X; destruct (Nat.eqb_spec c' c) as [->|]; try discriminate X; injection X as ->; cbn [ok_at] in K; apply andb_true_iff in K as [_ K]; unfold sent_at in K; destruct (begun [x]); try congruence; rewrite Oi in K; exact (proj1 (Nat.ltb_lt _ _) K).
Qed.
End Check.

(** ** The connections are those of HF, and quiet *)
Definition Cd : list xev := down_ev T0.
Definition Cu (c : nat) : list xev := up_ev c T0.
Lemma tale_pair : exists s, Pair (std px) (std origin2) cl2 px cx origin2 copier T0 s.
Proof. destruct (tale_run 0 Nat.lt_0_2) as (s & R). exists s. now apply one_pair. Qed.
Lemma quiet_by r0 c d t b : Solid r0 -> QARead.Run r0 c d t b -> fine t = true -> ~ Desync (wire_deeds t).
Proof.
  intros So R. unfold fine. rewrite !andb_true_iff, forallb_forall. intros (((B & H) & E) & G). assert (C : Core (Wire t)).
  { apply (hop_is _ _ _ So _ _ R). split; [now apply TRSurplusEx.boundaryb_iff|]. split; [now apply TRSurplusEx.hopb_right|]. apply endsb_right; [exact E|]. intros g I. apply Nat.ltb_lt. exact (G _ I). }
  intros D. apply (proj1 (core_is_no_desync _ _ _ So _ _ R) C). pose proof (old_is (lift (fun _ => None) t)) as K. unfold lift in K. rewrite lifts_conn in K. apply K. now left.
Qed.
Lemma quiet_dn : ~ Desync (wire_deeds Cd).
Proof. destruct tale_pair as (s & R). apply (quiet_by _ _ _ _ _ (solid_std px) (qa_pair_down _ _ _ _ _ _ _ _ _ R)). vm_compute. reflexivity. Qed.
Lemma quiet_up c : ~ Desync (wire_deeds (Cu c)).
Proof. destruct tale_pair as (s & R). destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R) as (b & Rb). apply (quiet_by _ _ _ _ _ (solid_std origin2) Rb). destruct c as [|[|c]]; vm_compute; reflexivity. Qed.

(** ** The executions *)
(** The intermediary answers the client's request 0; each server the one
    request it has; request 0 went out on connection 0 and 1 on 1. *)
Definition for0 (_ : nat) : option nat := Some 0.
Definition only0 (_ _ : nat) : option nat := Some 0.
Definition none1 (c _ : nat) : option nat := match c with 0 => None | _ => Some 0 end.
Definition straight (c _ : nat) : Origin nat := ClientRequest c.
Definition from0 (p : nat) : list (nat * nat) := [(0, p)].
Definition from1 (p : nat) : list (nat * nat) := [(1, p)].
Definition from_two (p : nat) : list (nat * nat) := [(if p <? 10 then 0 else 1, p)].
Definition nothing (_ : nat) : list (nat * nat) := [].
Record Tale (srcu : nat -> nat -> option nat) (from : nat -> list (nat * nat)) (us : list (nat * nat)) (t : list jev) : Prop := {
  ta_run : JRun_ t; ta_dn : dn t = lift for0 Cd ++ uses_ us; ta_up : forall c, ups c t = lift (srcu c) (Cu c);
  ta_draws : draws t = map from (seq 0 (wrote_ Cd)); ta_origs : forall c, origs c t = map (straight c) (seq 0 (len (begun (Cu c)))) }.
Lemma read_all p : p < wrote_ Cd -> exists i, Filed_as Cd p i.
Proof. intros L. exists 0, 0, (wrote_ Cd), true, false. split; [vm_compute; now left|lia]. Qed.
Lemma tale_by srcu from us : ok_all for0 srcu straight from [] T0 = true -> forallb (fun x => (fst x <? wrote_ Cd) && (snd x <? 2)) us = true -> exists t, Tale srcu from us t.
Proof.
  intros O U. destruct tale_pair as (s & R). destruct (pair_pass _ _ _ _ _ _ _ for0 srcu straight from _ _ R (ok_in_time _ _ _ _ _ O)) as (t & Rt & Ed & Eu & Ew & Eo).
  assert (Cn : conn (dn t) = Cd) by (rewrite Ed; apply lifts_conn). destruct (use_run _ _ _ _ _ _ us t Rt) as (Rj & A & B & C & D).
  - intros p n I. rewrite forallb_forall in U. specialize (U _ I). cbn [fst snd] in U. apply andb_true_iff in U as [U1 U2]. apply Nat.ltb_lt in U1, U2. rewrite Cn. split; [exact (read_all _ U1)|exact U2].
  - eexists. constructor; [exact Rj|now rewrite A, Ed|intros c; rewrite B; apply Eu|rewrite C; exact Ew|intros c; rewrite D; apply Eo].
Qed.
Definition right_ := Tale only0 from0 [(0, 0); (12, 0)].
Definition wrong_ := Tale only0 from1 [(0, 0); (12, 0)].
Definition tail_ := Tale only0 from_two [(0, 0); (12, 0)].
Definition own_ := Tale only0 nothing [(0, 0); (12, 0)].
Definition no_one := Tale none1 from0 [(0, 0); (12, 0)].
Definition detour_ := Tale only0 from1 [(12, 1)].
Theorem all_there : (exists t, right_ t) /\ (exists t, wrong_ t) /\ (exists t, tail_ t) /\ (exists t, own_ t) /\ (exists t, no_one t) /\ exists t, detour_ t.
Proof. repeat split; apply tale_by; vm_compute; reflexivity. Qed.
(** They have the same events on every connection. *)
Theorem all_alike srcu from us t : Tale srcu from us t -> conn (dn t) = Cd /\ forall c, conn (ups c t) = Cu c.
Proof.
  intros [_ D U _ _]. split; [rewrite D, conn_app, (proj2 (proj2 (uses_none us))), app_nil_r; apply lifts_conn|]. intros c. rewrite U. apply lifts_conn.
Qed.
Lemma tale_is srcu from us t : Tale srcu from us t -> (Pass_desync t <-> TRMade1.Astray (dn t) \/ Mixed_up t).
Proof.
  intros Ta. pose proof Ta as [R D U W O]. destruct (all_alike _ _ _ _ Ta) as [Ed Eu]. rewrite (pass_is _ _ _ _ _ _ (solid_std px) (solid_std origin2) _ R).
  destruct (jrun_dn _ _ _ _ _ _ _ R) as (b & Rb). rewrite (TRMade1.desync_is _ _ _ (solid_std px) _ _ Rb), Ed. pose proof quiet_dn as Q. split; [|tauto]. intros [[X|X]|[(c & X)|X]]; auto; [destruct (Q X)|].
  destruct (jrun_up _ _ _ _ _ _ _ c R) as (b' & Rb'). apply (TRMade1.desync_is _ _ _ (solid_std origin2) _ _ Rb') in X as [X|X]; [rewrite Eu in X; destruct (quiet_up _ X)|destruct (off_up _ _ _ U _ X)].
Qed.
Lemma tale_down srcu from us t : Tale srcu from us t -> (TRMade1.Astray (dn t) <-> exists p n, In (p, n) us /\ p < wrote_ Cd /\ 0 <> n).
Proof. intros [_ D _ _ _]. rewrite (off_down _ _ _ _ D). unfold for0. split; intros (p & n & I & L & N); exists p, n; repeat split; auto; congruence. Qed.
Lemma tale_link srcu from us t : Tale srcu from us t -> (Mixed_up t <-> exists p c p', p < wrote_ Cd /\ In (c, p') (from p) /\ p' < wrote_ (Cu c) /\ forall j, srcu c p' = Some j -> j < len (begun (Cu c)) -> c <> 0).
Proof.
  intros [_ D U W O]. rewrite (off_link _ _ _ _ _ _ _ _ D U W O). unfold for0, straight. split.
  - intros (p & i & c & p' & L & [= <-] & I & L' & N). exists p, c, p'. repeat split; auto. intros j S Lj ->. exact (N j S Lj eq_refl).
  - intros (p & c & p' & L & I & L' & N). exists p, 0, c, p'. repeat split; auto. intros j S Lj [= ->]. exact (N j S Lj eq_refl).
Qed.
Lemma sizes : wrote_ Cd = 41 /\ wrote_ (Cu 0) = 41 /\ wrote_ (Cu 1) = 41 /\ len (begun (Cu 0)) = 1. Proof. vm_compute. auto. Qed.

(** ** What is wrong, and what is not *)
Theorem right_fine t : right_ t -> ~ Pass_desync t.
Proof.
  intros Ta. rewrite (tale_is _ _ _ _ Ta), (tale_down _ _ _ _ Ta), (tale_link _ _ _ _ Ta). intros [(p & n & I & _ & N)|(p & c & p' & L & I & L' & N)].
  - cbn in I. destruct I as [[= <- <-]|[[= <- <-]|[]]]; now apply N.
  - destruct I as [[= <- <-]|[]]. refine (N 0 eq_refl _ eq_refl). vm_compute. lia.
Qed.
Theorem own_fine_ t : own_ t -> ~ Pass_desync t.
Proof.
  intros Ta. rewrite (tale_is _ _ _ _ Ta), (tale_down _ _ _ _ Ta), (tale_link _ _ _ _ Ta). intros [(p & n & I & _ & N)|(p & c & p' & L & [] & _)]. cbn in I. destruct I as [[= <- <-]|[[= <- <-]|[]]]; now apply N.
Qed.
Lemma mixed_at srcu from us t p c p' : Tale srcu from us t -> p <? 41 = true -> In (c, p') (from p) -> p' <? wrote_ (Cu c) = true -> (c <> 0 \/ srcu c p' = None) -> Mixed_up t.
Proof. intros Ta L I L' N. apply (tale_link _ _ _ _ Ta). exists p, c, p'. rewrite (proj1 sizes). split; [now apply Nat.ltb_lt|]. split; [exact I|]. split; [now apply Nat.ltb_lt|]. intros j S _. destruct N as [N|N]; [exact N|congruence]. Qed.
Theorem wrong_seen_ t : wrong_ t -> Mixed_up t /\ Pass_desync t.
Proof. intros Ta. assert (M : Mixed_up t) by (apply (mixed_at _ _ _ _ 0 1 0 Ta); [reflexivity|now left|vm_compute; reflexivity|left; discriminate]). split; [exact M|]. apply (tale_is _ _ _ _ Ta). now right. Qed.
Theorem no_one_seen t : no_one t -> Mixed_up t /\ Pass_desync t.
Proof. intros Ta. assert (M : Mixed_up t) by (apply (mixed_at _ _ _ _ 0 0 0 Ta); [reflexivity|now left|vm_compute; reflexivity|now right]). split; [exact M|]. apply (tale_is _ _ _ _ Ta). now right. Qed.
Theorem tail_seen t : tail_ t -> Mixed_up t /\ Pass_desync t.
Proof. intros Ta. assert (M : Mixed_up t) by (apply (mixed_at _ _ _ _ 12 1 12 Ta); [reflexivity|now left|vm_compute; reflexivity|left; discriminate]). split; [exact M|]. apply (tale_is _ _ _ _ Ta). now right. Qed.
(** The response that starts at 0 is all there is. *)
Definition one_rsp (_ : unit) (_ a : nat) : Prop := a = 0.
Theorem tail_lost t : tail_ t -> Paired cl2 px T0 /\ ~ Misdrawn (side1 (dn t)) (fun c => side1 (ups c t)) (sent_for t) (at_start (drew_ t) one_rsp) /\ Pass_desync t.
Proof.
  intros Ta. split; [exact tale_paired|]. split; [|exact (proj2 (tail_seen _ Ta))]. pose proof Ta as [R D U W O].
  intros (x & p & q & i & c & y & p' & (k & i0 & y0 & Ok & M & N0 & ->) & A & (Z & l & Nl & I) & H). unfold one_rsp in Z. subst p. rewrite W in Nl. vm_compute in Nl. injection Nl as <-. destruct I as [[= <- <-]|[]].
  destruct (jrun_dn _ _ _ _ _ _ _ R) as (b & Rb). apply (dn_octet _ _ _ _ D) in Ok as [L ->]. apply (dn_right _ _ _ _ D _ _ L) in M. injection M as <-.
  apply asked_in in A as (y1 & N1 & E). injection E as E. pose proof (one_place _ _ _ (solid_std px) _ _ Rb _ _ _ _ N0 N1 E) as <-.
  assert (L0 : 0 < wrote_ (Cu 0)) by (vm_compute; lia). destruct H as [(k' & O' & M')|(q' & j & o & (k' & j0 & y2 & O' & M' & N2 & ->) & A' & S & Ne)]; apply (up_octet _ _ _ U) in O' as [_ ->].
  - rewrite U in M'. unfold lift in M'. rewrite (proj2 (lifts_labels _ _ _)) in M'. vm_compute in M'. discriminate M'.
  - unfold sent_for in S. rewrite O in S. rewrite nth_error_map in S. destruct (nth_error (seq 0 _) j) as [j'|]; [|discriminate S]. injection S as <-. now apply Ne.
Qed.
(** What the client uses for its second request is from the response to its
    second request.  The response was given out for the first. *)
Theorem detour_out t : detour_ t -> (forall p n l c p' k j, Takes (dn t) p n -> nth_error (draws t) p = Some l -> In (c, p') l -> Octet (ups c t) p' k -> Right (ups c t) k j -> sent_for t c j (ClientRequest n)) /\ Pass_desync t.
Proof.
  intros Ta. pose proof Ta as [R D U W O]. split.
  - intros p n l c p' k j T Nl I Ok M. apply (dn_takes _ _ _ _ D) in T as [[= <- <-]|[]]. rewrite W in Nl. vm_compute in Nl. injection Nl as <-. destruct I as [[= <- <-]|[]]. apply (up_octet _ _ _ U) in Ok as [L ->]. apply (up_right _ _ _ U _ _ _ L) in M. injection M as <-.
    unfold sent_for. rewrite O. vm_compute. reflexivity.
  - apply (tale_is _ _ _ _ Ta). left. apply (tale_down _ _ _ _ Ta). exists 12, 1. split; [now left|]. split; [vm_compute; lia|discriminate].
Qed.

(** ** With the right to do so *)
(** Request 0 may be answered with what was made for request 1: say it is
    fresh in a store.  [Desync_] is the frozen definition with that right. *)
Definition may_ (c : nat) (_ : unit) (_ i : nat) : Prop := c = 1 /\ i = 0.
Definition lent_desync (t : list jev) : Prop := Desync_ (May_at (side1 (dn t)) may_) (All_deeds (side1 (dn t)) (fun c => side1 (ups c t)) (sent_for t) (drew_ t)).
Theorem shared_fine t : wrong_ t -> ~ lent_desync t /\ Pass_desync t.
Proof.
  intros Ta. split; [|exact (proj2 (wrong_seen_ _ Ta))]. pose proof Ta as [R D U W O]. pose proof (solid_std px) as Sp. pose proof (solid_std origin2) as So.
  unfold lent_desync. rewrite (lent_is _ _ _ (fair_dn _ _ _ _ _ _ Sp _ R) (fair_up _ _ _ _ _ _ So _ R) (sent_there _ _ _ _ _ _ _ R)). destruct (all_alike _ _ _ _ Ta) as [Ed Eu].
  destruct (jrun_dn _ _ _ _ _ _ _ R) as (b & Rb). intros [X|[(c & X)|X]].
  - unfold Acts_of, side1 in X. cbn [s_deeds s_takes s_for s_none] in X. rewrite (acts_desync _ _ _ _ (wire_plain _)) in X. destruct X as [X|X]; [rewrite Ed in X; exact (quiet_dn X)|]. apply (astray_is _ _ _ Sp _ _ Rb) in X. apply (tale_down _ _ _ _ Ta) in X as (p & n & I & _ & N). cbn in I. destruct I as [[= <- <-]|[[= <- <-]|[]]]; now apply N.
  - destruct (jrun_up _ _ _ _ _ _ _ c R) as (b' & Rb'). unfold Acts_of, side1 in X. cbn [s_deeds s_takes s_for s_none] in X. rewrite (acts_desync _ _ _ _ (wire_plain _)) in X. destruct X as [X|X]; [rewrite Eu in X; exact (quiet_up _ X)|]. apply (astray_is _ _ _ So _ _ Rb') in X. exact (off_up _ _ _ U _ X).
  - destruct X as (x & p & q & i & c & y & p' & Fq & A & ((l & Nl & I) & No) & _). apply (No _ _ Fq A). destruct Fq as (k & i0 & y0 & Ok & M & N0 & ->). apply (dn_octet _ _ _ _ D) in Ok as [L ->]. apply (dn_right _ _ _ _ D _ _ L) in M. injection M as <-.
    apply asked_in in A as (y1 & N1 & E). injection E as E. pose proof (one_place _ _ _ Sp _ _ Rb _ _ _ _ N0 N1 E) as <-. rewrite W, nth_error_map, nth_error_seq, (proj2 (Nat.ltb_lt _ _) L) in Nl. injection Nl as <-. destruct I as [[= <- <-]|[]]. now split.
Qed.

(** ** No judge of the connections alone *)
Theorem no_wire_judge (J : list xev -> (nat -> list xev) -> Prop) : (forall a u u', (forall c, u c = u' c) -> J a u -> J a u') ->
  ~ (forall t, JRun_ t -> (J (conn (dn t)) (fun c => conn (ups c t)) <-> Pass_desync t)).
Proof.
  intros Jx H. destruct all_there as ((t1 & R1) & (t2 & R2) & _). destruct (all_alike _ _ _ _ R1) as [D1 U1], (all_alike _ _ _ _ R2) as [D2 U2].
  apply (right_fine _ R1), (H _ (ta_run _ _ _ _ R1)). rewrite D1, <- D2. refine (Jx _ _ _ _ (proj2 (H _ (ta_run _ _ _ _ R2)) (proj2 (wrong_seen_ _ R2)))). intros c. now rewrite U1, U2.
Qed.
