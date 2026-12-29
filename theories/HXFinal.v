(** * HFX118 (file HXFinal): the server's last response to a request, and
      that it has settled the request

    Two facts that [HXReply.Server_done] alone does not keep apart.  A
    server may give the last response before it has the content; it then
    settles the request only when the content is through.

    - [Server_final t i]: the server has given a response that it holds for
      the last one of entry [i]: one before the content that it says so of
      ([HXPledge.HEarly]), or the last of an answer.  Whether it holds one
      before the content for the last is its own to say, within
      [lr_early]; no status is looked at, and not the client;
    - [Server_done t i]: it has settled entry [i].

    - [final_given]: there is a response that was given;
    - [final_kept]; [final_or_done]: the entry is settled, or is the one
      whose turn it is and something was given for it before the content;
    - with HF's rule for it: [final_pre], it is [HFServerConn.pre_final]
      that says so before the content; and with HF's rule for the answers
      too, [final_vdone]: just the entries counted by [vdone] have their
      last response, and [done_final]: what is settled has it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition last_key (gs : list rinst) : list (nat * nat) := match rev gs with x :: _ => [key x] | [] => [] end.
Definition ev_last (e : hev) : list (nat * nat) := match e with
  | HEarly x _ true => [key x]
  | HX (XsAnswer _ gs _) | HX (XsSwitch _ gs) => last_key gs
  | _ => [] end.
(** The [o]-th response to entry [i] is one the server holds for the last. *)
Definition Server_last (t : list hev) (i o : nat) : Prop := In (i, o) (flat_map ev_last t).
Definition Server_final (t : list hev) (i : nat) : Prop := exists o, Server_last t i o.

Lemma last_in gs k : In k (last_key gs) -> In k (map key gs).
Proof. unfold last_key. destruct (rev gs) as [|x l] eqn:E; [intros []|]. intros [<-|[]]. apply in_map, in_rev. rewrite E. now left. Qed.
Theorem final_given t i o : Server_last t i o -> exists x, In x (gens (strip t)) /\ ri_group x = i /\ ri_ord x = o.
Proof.
  intros I. apply in_flat_map in I as (e & Ie & I). assert (G : exists x, In x (flat_map ev_gens (strip [e])) /\ key x = (i, o)).
  { destruct e as [e|x cl f|i0 h0 a0]; [|destruct f; [destruct I as [I|[]]; exists x; split; [now left|exact I]|destruct I]|destruct I].
    destruct e; try destruct I; apply last_in, in_map_iff in I as (x & K & I); exists x; (split; [|exact K]); cbn; now rewrite app_nil_r. }
  destruct G as (x & G & K). injection K as K1 K2. exists x. split; [|auto]. apply in_split in Ie as (t1 & t2 & ->). change (e :: t2) with ([e] ++ t2). unfold gens. rewrite !strip_app, !flat_map_app. apply in_or_app. right. apply in_or_app. now left.
Qed.
Theorem final_kept t t' i : Server_final t i -> Server_final (t ++ t') i.
Proof. intros (o & I). exists o. unfold Server_last. rewrite flat_map_app. apply in_or_app. now left. Qed.
Lemma final_snoc t e i : Server_final (t ++ [e]) i <-> Server_final t i \/ exists o, In (i, o) (ev_last e).
Proof.
  unfold Server_final, Server_last. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. split.
  - intros (o & [I|I]%in_app_or); eauto.
  - intros [(o & I)|(o & I)]; exists o; apply in_or_app; auto.
Qed.
Lemma placed_last s i gs j o : Placed s i gs -> In (j, o) (last_key gs) -> j = s_done s.
Proof.
  intros (_ & -> & E) I. apply last_in in I. rewrite E, insts_keys in I by (unfold news; now rewrite !length_map). apply in_map_iff in I as (n & I & _). congruence.
Qed.

(** HF has a final response in every answer. *)
Lemma wrote_final m up ws w dd k : Wrote m up ws w dd k -> existsb (fun r => negb (interim (rsp_status r))) ws = true.
Proof.
  induction 1 as [r u k _ F _|r u B|r u k0 ws w dd k _ _ _ _ IH]; cbn; [now rewrite F| |now rewrite IH, orb_true_r].
  now rewrite (proj1 (byclose_final _ _ _ B)).
Qed.
Lemma replied_final a ws w k : Replied a ws w k -> existsb (fun r => negb (interim (rsp_status r))) ws = true.
Proof. destruct a as [q|st m|m]; [intros (dd & W)|intros (r & dd & -> & _ & W)|intros (r & dd & -> & _ & W)]; try exact (wrote_final _ _ _ _ _ _ W). Qed.

Section Run.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation run := (HRun hd g c d).
Theorem final_or_done t b i : run t b -> Server_final t i -> i < s_done (snd b) \/ i = s_done (snd b) /\ s_pre (snd b) <> [].
Proof.
  intros R (o & I). destruct (final_given _ _ _ I) as (x & G & <- & _). destruct (proj2 (reply_keys _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R)) _ G) as [L|(E & L)]; [now left|right]. split; [exact E|]. intros N. rewrite N in L. cbn in L. lia.
Qed.
(** The state after one event, as far as it matters here. *)
Lemma step_state b e b' : HStep hd g c d b e b' -> match e with
  | HX (XsAnswer i gs _) | HX (XsSwitch i gs) => s_done (snd b') = S (s_done (snd b)) /\ s_pre (snd b') = [] /\ Placed (snd b) i gs
  | HEarly x _ _ => s_done (snd b') = s_done (snd b) /\ s_pre (snd b') = s_pre (snd b) ++ [(ri_rsp x, ri_text x)] /\ ri_group x = s_done (snd b)
  | _ => s_done (snd b') = s_done (snd b) /\ s_pre (snd b') = s_pre (snd b) /\ ev_last e = [] end.
Proof.
  destruct b as [k s]. destruct e as [e|x cl f|i0 h0 a0]; cbn [HStep].
  - intros (E & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). destruct e; try discriminate E; cbn in *; try (repeat split; reflexivity); split; try reflexivity; split; try reflexivity; apply Fa.
  - intros (S & _). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). cbn in *. repeat split; try reflexivity. apply Fa.
  - intros (-> & _). auto.
Qed.
(** With HF's rule for a response before the content. *)
Hypothesis Std : lr_early (R_last g) = lr_early lstd.
Theorem final_pre t b : run t b -> (Server_final t (s_done (snd b)) <-> pre_final (s_pre (snd b)) = true).
Proof.
  induction 1 as [|t b e b' R IH S]; [split; [intros (o & [])|discriminate]|]. pose proof (step_state _ _ _ S) as St. rewrite final_snoc.
  assert (New : forall i gs, s_done (snd b') = Datatypes.S (s_done (snd b)) /\ s_pre (snd b') = [] /\ Placed (snd b) i gs -> (Server_final t (s_done (snd b')) \/ (exists o, In (s_done (snd b'), o) (last_key gs))) <-> pre_final (s_pre (snd b')) = true).
  { intros i gs (E & P & Pl). rewrite E, P. split; [|discriminate]. intros [F|(o & I)]; [destruct (final_or_done _ _ _ R F); lia|]. pose proof (placed_last _ _ _ _ _ Pl I). lia. }
  assert (Old : s_done (snd b') = s_done (snd b) /\ s_pre (snd b') = s_pre (snd b) /\ ev_last e = [] -> (Server_final t (s_done (snd b')) \/ (exists o, In (s_done (snd b'), o) (ev_last e))) <-> pre_final (s_pre (snd b')) = true).
  { intros (-> & -> & ->). rewrite <- IH. split; [intros [F|(o & [])]; exact F|auto]. }
  destruct e as [e|x cl f|i0 h0 a0]; [|clear New Old|exact (Old St)].
  - destruct e; first [exact (Old St)|exact (New _ _ St)].
  - destruct St as (-> & -> & G). destruct S as (_ & q & _ & F). rewrite Std in F. cbn in F. unfold pre_final. rewrite existsb_app. fold (pre_final (s_pre (snd b))). rewrite orb_true_iff, <- IH. cbn [existsb fst]. rewrite orb_false_r, <- F.
    split; (intros [X|X]; [now left|right]).
    + destruct X as (o & X). destruct f; [reflexivity|destruct X].
    + rewrite X. exists (ri_ord x). left. unfold key. now rewrite G.
Qed.
(** And for the answers. *)
Hypothesis Ans : R_reply g = sstd d.
Lemma last_some gs : gs <> [] -> exists k, In k (last_key gs).
Proof. intros N. unfold last_key. destruct (rev gs) as [|x l] eqn:E; [apply (f_equal (@rev _)) in E; rewrite rev_involutive in E; now destruct N|]. exists (key x). now left. Qed.
Lemma placed_some s i gs : Placed s i gs -> gs <> [] -> exists o, In (s_done s, o) (last_key gs).
Proof. intros P N. destruct (last_some gs N) as ([j o] & J). exists o. now rewrite <- (placed_last _ _ _ _ _ P J). Qed.
Theorem done_final t b i : run t b -> i < s_done (snd b) -> Server_final t i.
Proof.
  intros R. revert i. induction R as [|t b e b' R IH S]; [cbn; lia|]. intros i L. pose proof (step_state _ _ _ S) as St.
  destruct (Nat.lt_ge_cases i (s_done (snd b))) as [Lt|Ge]; [apply final_kept; exact (IH _ Lt)|].
  destruct e as [e|x cl f|i0 h0 a0]; [|destruct St as (E & _); lia|destruct St as (E & _); lia].
  assert (K : forall j gs ws w k a, s_done (snd b') = Datatypes.S (s_done (snd b)) /\ s_pre (snd b') = [] /\ Placed (snd b) j gs -> ev_last (HX e) = last_key gs ->
    ws = map fst (s_pre (snd b)) ++ map ri_rsp gs -> Replied a ws w k -> Server_final (t ++ [HX e]) i).
  { intros j gs ws w k a (E & _ & Pl) El -> Rp. assert (i = s_done (snd b)) by lia. subst i. apply final_snoc. destruct gs as [|x gs]; [|right; rewrite El; apply (placed_some _ _ _ Pl); discriminate].
    left. apply (final_pre _ _ R). apply replied_final in Rp. rewrite app_nil_r in Rp. unfold pre_final. rewrite <- Rp. clear. induction (s_pre (snd b)) as [|y l IH]; [reflexivity|]. cbn. now rewrite IH. }
  destruct e; try (destruct St as (E & _); lia); destruct S as (_ & (G & _)); cbn [Gives] in G; destruct G as (_ & _ & a & _ & A); rewrite Ans in A; cbn in A; rewrite pairs_rsp in A.
  - destruct A as (_ & kk & Rp & _). exact (K _ _ _ _ _ _ St eq_refl eq_refl Rp).
  - destruct A as (_ & _ & Rp & _). exact (K _ _ _ _ _ _ St eq_refl eq_refl Rp).
Qed.
Theorem final_vdone t b i : run t b -> (Server_final t i <-> i < vdone (snd b)).
Proof.
  intros R. unfold vdone. split.
  - intros F. destruct (final_or_done _ _ _ R F) as [L|(-> & _)]; [lia|]. rewrite (proj1 (final_pre _ _ R) F). lia.
  - intros L. destruct (Nat.lt_ge_cases i (s_done (snd b))) as [Lt|Ge]; [exact (done_final _ _ _ R Lt)|]. destruct (pre_final (s_pre (snd b))) eqn:P; [|lia]. replace i with (s_done (snd b)) by lia. now apply (final_pre _ _ R).
Qed.
Corollary settled_final t b i : run t b -> Server_done (strip t) i -> Server_final t i.
Proof. intros R D. unfold Server_done in D. rewrite (dones_in_turn _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R)) in D. apply in_seq in D. apply (done_final _ _ _ R). lia. Qed.
End Run.
