(** * HFX124 to HFX127 (file HXGrowFact): what is known of a response that is
      generated step by step

    - nothing is taken back: [open_from], [finish_from]: the head, the frame
      and the request are those it was begun with, and the content is what
      was added since, in order; [goes_on]: a longer execution only adds;
    - it is known by its key, the entry it answers and its place there:
      [start_once];
    - [fate]: it is under way, or was given up ([Stopped]), or is finished,
      and only one of them ([end_once]).  [shut_after]: the server does not
      close with one under way; it has to give it up before.  That the
      connection closed is another thing again: a finished response, too,
      may be cut off ([Cut_off]).  [never_whole]: one with a length that was
      given up is never written whole;
    - [two_futures]: one that is under way goes on to every content that
      completes it, from the same execution, up to the octets written.
      [whole_fixed]: where responses are given at once the next octet is
      settled as soon as something is left to write;
    - [Frame_pledge]: with a length, the server has committed itself where
      the response ends as soon as it has written of it, though the rest is
      not there: [frame_finish], [frame_sender];
    - [IReader_pledge]: [HXPledge.Reader_pledge] over these executions,
      [iserver_settled], [iclient_settled];
    - [Grown_final]: the last response was given.  It is not while it is
      under way ([open_not_final]); [grown_vdone]: under HF's rules, as
      before. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal HXGrow.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Definition added (t : list iev) : bytes := flat_map (fun e => match e with IAppend _ v => v | _ => [] end) t.
Definition ends (e : iev) : list opening := match e with IFinish op | IAbort op => [op] | _ => [] end.
Definition starts (e : iev) : list opening := match e with IStart op => [op] | _ => [] end.
Definition Plain (t : list iev) : Prop := flat_map ends t = [] /\ flat_map starts t = [].
Lemma grown_nil op : op_body op = [] -> grown op [] = op.
Proof. destruct op. cbn. intros ->. reflexivity. Qed.
(** Before the entry whose turn it is, or before the place there. *)
Definition Below (s : sconn) (k : nat * nat) : Prop := fst k < s_done s \/ fst k = s_done s /\ snd k < len (s_pre s).
Definition Here (s : sconn) (k : nat * nat) : Prop := k = (s_done s, len (s_pre s)).

Section Run.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation run := (IRun hd g c d).
(** The events settle the state. *)
Lemma hstep_state b e b1 b2 : HStep hd g c d b e b1 -> HStep hd g c d b e b2 -> b1 = b2.
Proof.
  destruct e as [e|x cl f|i h a]; cbn [HStep].
  - intros (_ & S) (_ & S'). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _), (gstep_facts _ _ _ _ _ _ S') as (-> & _). reflexivity.
  - intros (S & _) (S' & _). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _), (gstep_facts _ _ _ _ _ _ S') as (-> & _). reflexivity.
  - intros (-> & _) (-> & _). reflexivity.
Qed.
Theorem run_state t x y : run t x -> run t y -> x = y.
Proof.
  intros R. revert y. induction R as [|t x e x' R IH S]; intros y R'.
  - inversion R' as [E|t0 x0 e0 x1 R0 S0 E]; [reflexivity|destruct t0; discriminate E].
  - destruct (irun_last _ _ _ _ _ _ _ R') as (z & R0 & S'). specialize (IH _ R0). subst z. destruct S; inversion S'; subst; try reflexivity. f_equal. eapply hstep_state; eassumption.
Qed.
(** ** Only added to (HFX124) *)
Theorem open_from t x op : run t x -> i_gen x = Open op \/ i_gen x = Stopped op -> exists t1 op0 t2, t = t1 ++ IStart op0 :: t2 /\ op_body op0 = [] /\ op = grown op0 (added t2) /\ flat_map starts t2 = [] /\
  flat_map ends t2 = match i_gen x with Stopped op => [op] | _ => [] end.
Proof.
  intros R. revert op. induction R as [|t x e x' R IH S]; intros op G; [destruct G; discriminate|]. destruct S as [b x e b' _ S|k s op1 u B C|k s op1 v u C|k s op1 C|b op1 Sh]; cbn [i_gen] in *.
  - destruct (IH _ G) as (t1 & op0 & t2 & -> & A & B & D & E). exists t1, op0, (t2 ++ [IEv e]). split; [rewrite <- app_assoc; reflexivity|]. unfold added in *. rewrite !flat_map_app, D, E. cbn. rewrite !app_nil_r. auto.
  - assert (op = op1) by (destruct G; congruence). subst op1. exists t, op, []. split; [reflexivity|]. split; [exact (bg_body _ _ B)|]. split; [symmetry; apply grown_nil; exact (bg_body _ _ B)|]. split; reflexivity.
  - assert (op = grown op1 v) by (destruct G; congruence). subst op. destruct (IH op1 (or_introl eq_refl)) as (t1 & op0 & t2 & -> & A & B & D & E). exists t1, op0, (t2 ++ [IAppend (op_key op1) v]). split; [rewrite <- app_assoc; reflexivity|].
    unfold added in *. rewrite !flat_map_app, D, E, B, grown_app. cbn. rewrite !app_nil_r. auto.
  - destruct G; discriminate.
  - assert (op = op1) by (destruct G; congruence). subst op1. destruct (IH op (or_introl eq_refl)) as (t1 & op0 & t2 & -> & A & B & D & E). exists t1, op0, (t2 ++ [IAbort op]). split; [rewrite <- app_assoc; reflexivity|].
    unfold added in *. rewrite !flat_map_app, D, E. cbn. rewrite !app_nil_r. auto.
Qed.
Lemma end_open t e x op : run (t ++ [e]) x -> ends e = [op] -> exists b, run t (mkIst b (Open op)).
Proof. intros R E. destruct (irun_last _ _ _ _ _ _ _ R) as (y & R0 & S). destruct S; try discriminate E; injection E as <-; eauto. Qed.
(** What is finished or given up is what was begun and what was added. *)
Theorem finish_from t1 e t2 x op : run (t1 ++ e :: t2) x -> ends e = [op] -> exists t3 op0 t4, t1 = t3 ++ IStart op0 :: t4 /\ op_body op0 = [] /\ op = grown op0 (added t4) /\ Plain t4.
Proof.
  intros R E. change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc in R. destruct (irun_split _ _ _ _ _ _ _ R) as (y & R1). destruct (end_open _ _ _ _ R1 E) as (b & R0).
  destruct (open_from _ _ op R0 (or_introl eq_refl)) as (t3 & op0 & t4 & -> & A & B & D & F). exists t3, op0, t4. repeat split; assumption.
Qed.
Theorem goes_on t t' b x op : run t (mkIst b (Open op)) -> run (t ++ t') x -> exists w, i_gen x = Open (grown op w) \/ (i_gen x = Stopped (grown op w) /\ In (IAbort (grown op w)) t') \/ In (IFinish (grown op w)) t'.
Proof.
  intros R. revert x. induction t' as [|e t' IH] using rev_ind; intros x R'.
  - rewrite app_nil_r in R'. exists []. left. rewrite (run_state _ _ _ R' R). cbn. unfold grown. rewrite app_nil_r. now destruct op.
  - rewrite app_assoc in R'. destruct (irun_last _ _ _ _ _ _ _ R') as (y & R0 & S). destruct (IH _ R0) as (w & [G|[(G & I)|I]]).
    + destruct S as [b0 x e b' _ S|k s op1 u B C|k s op1 v u C|k s op1 C|b0 op1 Sh]; cbn [i_gen] in *; try discriminate G.
      * exists w. auto.
      * injection G as ->. exists (w ++ v). left. now rewrite grown_app.
      * injection G as ->. exists w. right. right. apply in_or_app. right. now left.
      * injection G as ->. exists w. right. left. split; [reflexivity|]. apply in_or_app. right. now left.
    + exists w. right. left. split; [|apply in_or_app; now left]. destruct S; cbn [i_gen] in *; try discriminate G. exact G.
    + exists w. right. right. apply in_or_app. now left.
Qed.
(** Given up is given up: nothing is generated after it. *)
Theorem stopped_stays t t' b x op : run t (mkIst b (Stopped op)) -> run (t ++ t') x -> i_gen x = Stopped op /\ generated (t ++ t') = generated t.
Proof.
  intros R. revert x. induction t' as [|e t' IH] using rev_ind; intros x R'.
  - rewrite app_nil_r in *. rewrite (run_state _ _ _ R' R). auto.
  - rewrite app_assoc in R'. destruct (irun_last _ _ _ _ _ _ _ R') as (y & R0 & S). destruct (IH _ R0) as (G & E). destruct S as [b0 x e b' G' S|k s op1 u B C|k s op1 v u C|k s op1 C|b0 op1 Sh]; cbn [i_gen] in *; try discriminate G. subst x. split; [reflexivity|].
    unfold generated in *. rewrite app_assoc, flat_map_app, E. cbn [flat_map ev_text]. rewrite app_nil_r. cbn in G'. destruct e as [e| |]; [destruct e|..]; try discriminate G'; apply app_nil_r.
Qed.

(** ** One key, one end (HFX125) *)
Lemma below_step b e b' q : HStep hd g c d b e b' -> Below (snd b) q -> Below (snd b') q.
Proof.
  intros S B. pose proof (step_state _ _ _ _ _ _ _ S) as St. unfold Below in *. destruct e as [e|x cl f|]; [destruct e|..]; destruct St as (-> & -> & _); rewrite ?length_app; cbn [List.length]; lia.
Qed.
Lemma same_place b e b' : gives e = false -> HStep hd g c d b e b' -> s_done (snd b') = s_done (snd b) /\ s_pre (snd b') = s_pre (snd b).
Proof. intros G S. pose proof (step_state _ _ _ _ _ _ _ S) as St. destruct e as [e|x cl f|]; [destruct e|..]; try discriminate G; destruct St as (A & B & _); auto. Qed.
Record Keyed (t : list iev) (x : ist) : Prop := mkKeyed {
  kd_starts : NoDup (map op_key (flat_map starts t)); kd_ends : NoDup (map op_key (flat_map ends t));
  kd_low : forall q, In q (map op_key (flat_map starts t)) -> Below (snd (i_two x)) q \/ exists op, under (i_gen x) = [op] /\ q = op_key op;
  kd_end : forall q, In q (map op_key (flat_map ends t)) -> Below (snd (i_two x)) q \/ exists op, i_gen x = Stopped op /\ q = op_key op;
  kd_here : forall op, under (i_gen x) = [op] -> Here (snd (i_two x)) (op_key op) }.
Lemma here_not s q : Here s q -> ~ Below s q.
Proof. intros -> [L|(_ & L)]; cbn in L; lia. Qed.
Lemma nodup_snoc {A : Type} (l : list A) q : NoDup l -> ~ In q l -> NoDup (l ++ [q]).
Proof. intros N I. apply NoDup_app; [exact N|constructor; [intros []|constructor]|]. intros z J [<-|[]]. exact (I J). Qed.
Lemma fill_low op s q : Here s (op_key op) -> q = op_key op \/ Below s q -> Below (fill op [] s) q.
Proof. intros H L. unfold fill, Below, Here in *. destruct (op_place op); cbn; rewrite ?length_app; cbn; destruct L as [->|L]; rewrite ?H; cbn; lia. Qed.
Theorem keyed t x : run t x -> Keyed t x.
Proof.
  induction 1 as [|t x e x' R [A B C D E] S]; [split; [constructor|constructor|intros q []|intros q []|discriminate]|].
  destruct S as [b x e b' G S|k s op u Bg C0|k s op v u C0|k s op C0|b op Sh]; cbn [i_gen i_two under snd] in *; split; cbn [i_gen i_two under snd]; rewrite ?flat_map_app; cbn [flat_map starts ends app]; rewrite ?app_nil_r, ?map_app; cbn [map]; auto.
  - intros q I. destruct (C _ I) as [L|L]; [left; exact (below_step _ _ _ _ S L)|now right].
  - intros q I. destruct (D _ I) as [L|L]; [left; exact (below_step _ _ _ _ S L)|now right].
  - intros op U. unfold Here in *. destruct x as [|op1|op1]; [discriminate U|destruct G as (G & _)|]; destruct (same_place _ _ _ G S) as (-> & ->); exact (E _ U).
  - apply nodup_snoc; [exact A|]. intros I. destruct (C _ I) as [L|(op1 & X & _)]; [|discriminate X]. revert L. apply here_not. unfold Here, op_key. now rewrite (bg_num _ _ Bg), (bg_ord _ _ Bg).
  - intros q [I|[<-|[]]]%in_app_or; [|right; eauto]. destruct (C _ I) as [L|(op1 & X & _)]; [left; exact L|discriminate X].
  - intros q I. destruct (D _ I) as [L|(op1 & X & _)]; [left; exact L|discriminate X].
  - intros op1 U. injection U as <-. unfold Here, op_key. cbn. now rewrite (bg_num _ _ Bg), (bg_ord _ _ Bg).
  - intros q I. destruct (C _ I) as [L|(op1 & X & ->)]; [left; exact L|]. injection X as <-. right. exists (grown op v). auto.
  - intros q I. destruct (D _ I) as [L|(op1 & X & _)]; [left; exact L|discriminate X].
  - intros op1 U. injection U as <-. exact (E _ eq_refl).
  - apply nodup_snoc; [exact B|]. intros I. destruct (D _ I) as [L|(op1 & X & _)]; [|discriminate X]. exact (here_not _ _ (E _ eq_refl) L).
  - intros q I. left. apply (fill_low _ _ _ (E _ eq_refl)). destruct (C _ I) as [L|(op1 & X & ->)]; [auto|]. injection X as <-. auto.
  - intros q [I|[<-|[]]]%in_app_or; left; apply (fill_low _ _ _ (E _ eq_refl)); [|auto]. destruct (D _ I) as [L|(op1 & X & _)]; [auto|discriminate X].
  - discriminate.
  - apply nodup_snoc; [exact B|]. intros I. destruct (D _ I) as [L|(op1 & X & _)]; [|discriminate X]. exact (here_not _ _ (E _ eq_refl) L).
  - intros q [I|[<-|[]]]%in_app_or; [|right; eauto]. destruct (D _ I) as [L|(op1 & X & _)]; [auto|discriminate X].
Qed.
(** The key names one response, and it ends once: finished or given up. *)
Theorem start_once t x : run t x -> NoDup (map op_key (flat_map starts t)).
Proof. intros R. apply (keyed _ _ R). Qed.
Theorem end_once t x : run t x -> NoDup (map op_key (flat_map ends t)).
Proof. intros R. apply (keyed _ _ R). Qed.
Theorem not_both t x op op' : run t x -> In (IFinish op) t -> In (IAbort op') t -> op_key op <> op_key op'.
Proof.
  intros R I J E. pose proof (end_once _ _ R) as N. apply in_split in I as (a & b & ->). rewrite flat_map_app, map_app in N. cbn [flat_map ends app map] in N. apply NoDup_remove_2 in N. apply N. rewrite E, <- map_app, <- flat_map_app. apply in_map, in_flat_map. exists (IAbort op').
  split; [|now left]. apply in_app_or in J as [J|[J|J]]; [apply in_or_app; now left|discriminate J|apply in_or_app; now right].
Qed.
(** With one under way neither is so. *)
Theorem open_no_end t b op e op' : run t (mkIst b (Open op)) -> In e t -> ends e = [op'] -> op_key op' <> op_key op.
Proof.
  intros R I E K. destruct (keyed _ _ R) as [_ _ _ D H]. destruct (D (op_key op')) as [L|(op1 & X & _)]; [apply in_map, in_flat_map; exists e; rewrite E; split; [exact I|now left]| |discriminate X].
  rewrite K in L. exact (here_not _ _ (H _ eq_refl) L).
Qed.
Theorem fate t x op0 : run t x -> In (IStart op0) t -> exists w, i_gen x = Open (grown op0 w) \/ (i_gen x = Stopped (grown op0 w) /\ In (IAbort (grown op0 w)) t) \/ In (IFinish (grown op0 w)) t.
Proof.
  intros R I. apply in_split in I as (t1 & t2 & ->). change (IStart op0 :: t2) with ([IStart op0] ++ t2) in R. rewrite app_assoc in R. destruct (irun_split _ _ _ _ _ _ _ R) as (y & R1). destruct (irun_last _ _ _ _ _ _ _ R1) as (z & _ & S). inversion S; subst.
  destruct (goes_on _ _ _ _ _ R1 R) as (w & [G|[(G & I)|I]]); exists w; [auto|right; left; split; [exact G|]|right; right]; apply in_or_app; right; now right.
Qed.
(** No end of the writing passes over one that is under way. *)
Theorem shut_after t1 e t2 x : closes e = true -> run (t1 ++ IEv e :: t2) x -> exists y, run t1 y /\ forall op, i_gen y <> Open op.
Proof.
  intros C R. change (IEv e :: t2) with ([IEv e] ++ t2) in R. rewrite app_assoc in R. destruct (irun_split _ _ _ _ _ _ _ R) as (y & R1). destruct (irun_last _ _ _ _ _ _ _ R1) as (z & R0 & S). exists z. split; [exact R0|]. intros op G. inversion S as [b0 x0 e0 b' G' S'| | | |]; subst. cbn in G. subst x0. destruct G' as (_ & G'). congruence.
Qed.
Theorem ends_fit t1 e t2 x op : run (t1 ++ e :: t2) x -> ends e = [op] -> match e with IAbort _ => Short (op_frame op) (op_body op) | _ => Fits (op_frame op) (op_cl op) (op_body op) end.
Proof.
  intros R E. change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc in R. destruct (irun_split _ _ _ _ _ _ _ R) as (y & R1). destruct (irun_last _ _ _ _ _ _ _ R1) as (z & R0 & S). destruct S as [| | |k s op1 C|b op1 Sh]; try discriminate E; injection E as <-; [|exact Sh]. destruct C as (F & _). now rewrite app_nil_r in F.
Qed.

(** ** What is written of it *)
Theorem under_text t x op : run t x -> under (i_gen x) = [op] -> len (generated t) = op_at op + len (op_text op).
Proof.
  intros R. revert op. induction R as [|t x e x' R IH S]; [discriminate|]. intros op1 U. unfold generated in *. rewrite flat_map_app. destruct (grow_written _ _ _ _ _ _ R) as (Gw & Go). unfold generated in Gw. destruct S as [b x e b' G S|k s op u Bg C0|k s op v u C0|k s op C0|b op Sh]; cbn [i_gen i_two under snd flat_map ev_text] in *; rewrite ?app_nil_r.
  - assert (Gv : gives e = false) by (destruct x; [discriminate U|apply G|exact G]). replace (texts _) with (@nil byte) by (destruct e as [e| |]; [destruct e|..]; try discriminate Gv; reflexivity). rewrite app_nil_r. exact (IH _ U).
  - injection U as <-. rewrite length_app, Gw, (bg_left _ _ Bg), app_nil_r, <- Go, <- (bg_at _ _ Bg). unfold op_text. now rewrite (bg_body _ _ Bg), app_nil_r.
  - injection U as <-. rewrite length_app, (IH _ eq_refl). unfold op_text. cbn. rewrite app_assoc, (length_app _ v). lia.
  - discriminate U.
  - injection U as <-. exact (IH _ eq_refl).
Qed.
Lemma stopped_short t x op : run t x -> i_gen x = Stopped op -> Short (op_frame op) (op_body op).
Proof. intros R. induction R as [|t x e x' R IH S]; [discriminate|]. destruct S; cbn [i_gen] in *; intros G; try discriminate G; [exact (IH G)|]. injection G as <-. assumption. Qed.
(** One with a length that was given up is never whole on the
    connection. *)
Theorem never_whole t t' b x op n : run t (mkIst b (Stopped op)) -> run (t ++ t') x -> op_frame op = FLen n -> len (outs ToClient (wire (t ++ t'))) < op_at op + len (op_head op) + n.
Proof.
  intros R R' F. destruct (stopped_stays _ _ _ _ _ R R') as (G & E). pose proof (under_text _ _ op R' ltac:(now rewrite G)) as L. pose proof (begins_le _ _ (written_generated _ _ _ _ _ _ R')) as W.
  pose proof (stopped_short _ _ _ R eq_refl) as Sh.
  rewrite F in Sh. cbn in Sh. unfold op_text in L. rewrite length_app in L. lia.
Qed.

(** ** The content is open (HFX126) *)
Lemma open_write t x op : run t x -> i_gen x = Open op -> s_write (snd (i_two x)) = if op_cl op then WLast else WOpen.
Proof.
  intros R. revert op. induction R as [|t x e x' R IH S]; [discriminate|]. intros op1 U. destruct S as [b x e b' G S|k s op u Bg C0|k s op v u C0|k s op C0|b op Sh]; cbn [i_gen i_two snd] in *; try discriminate U.
  - subst x. rewrite <- (IH _ eq_refl). destruct G as (Gv & Cl). destruct b as [k s]. destruct e as [e|x cl f|i h a]; [|discriminate Gv|destruct S as (-> & _); reflexivity].
    destruct S as (E & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). destruct e; try discriminate Gv; try discriminate Cl; reflexivity.
  - injection U as <-. reflexivity.
  - injection U as <-. exact (IH _ eq_refl).
Qed.
(** All that is generated may be written. *)
Lemma write_rest t k s : run t (mkIst (k, s) Idle) -> s_write s = WOpen \/ s_write s = WLast -> exists s', run (t ++ [IEv (HX (XsWrite (s_left s)))]) (mkIst (k, s') Idle) /\ s_out s' = s_out s ++ s_left s.
Proof.
  intros R W. destruct (grow_back _ _ _ _ _ _ [] R eq_refl) as (t' & R' & _). cbn in R'. pose proof (reply_both _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R')) as (Bg & _). cbn [fst snd] in Bg.
  exists (sapply (XsWrite (s_left s)) s). split; [|reflexivity]. econstructor; [exact R|]. constructor; [exact I|]. split; [reflexivity|]. assert (E : exists u, s_left s = s_left s ++ u) by (exists []; now rewrite app_nil_r).
  split; [split; [split; [exact E|tauto]|split; [exact Bg|apply fin_same]]|split; [reflexivity|exact E]].
Qed.
(** From one execution with a response under way, any content that
    completes it, in any parts, is generated and written.  Nothing of what
    comes was settled before. *)
Theorem all_futures t k s op vs : run t (mkIst (k, s) (Open op)) -> Completes g op (concat vs) -> let t' := map (IAppend (op_key op)) vs ++ [IFinish (grown op (concat vs)); IEv (HX (XsWrite (s_left s ++ concat vs)))] in
  exists s', run (t ++ t') (mkIst (k, s') Idle) /\ outs ToClient (wire (t ++ t')) = outs ToClient (wire t) ++ s_left s ++ concat vs /\ s_out s' = s_out s ++ s_left s ++ concat vs.
Proof.
  intros R C t'. pose proof (open_write _ _ _ R eq_refl) as W. cbn in W. rewrite <- (app_nil_r (concat vs)) in C. pose proof (grow_on _ _ _ _ vs _ _ _ _ _ R C) as R1. apply completes_split in C. pose proof (grow_end _ _ _ _ _ _ _ _ R1 C) as R2.
  assert (L : s_left (fill (grown op (concat vs)) [] (more (concat vs) s)) = s_left s ++ concat vs) by (unfold fill; destruct (op_place (grown op (concat vs))); cbn; apply app_nil_r).
  assert (W' : s_write (fill (grown op (concat vs)) [] (more (concat vs) s)) = s_write s) by (unfold fill; destruct (op_place (grown op (concat vs))); reflexivity).
  destruct (write_rest _ _ _ R2) as (b & R3 & O3); [rewrite W', W; destruct (op_cl op); auto|]. rewrite L in R3, O3. exists b. subst t'. rewrite <- !app_assoc in R3. cbn [app] in R3. split; [exact R3|]. split; [|rewrite O3; unfold fill; destruct (op_place (grown op (concat vs))); reflexivity].
  rewrite !wire_app. unfold outs. rewrite !flat_map_app. f_equal. replace (wire (map _ vs)) with (@nil xev) by (clear; induction vs as [|v vs IH]; [reflexivity|exact IH]). cbn. apply app_nil_r.
Qed.
Corollary two_futures t k s op u1 u2 : run t (mkIst (k, s) (Open op)) -> Completes g op u1 -> Completes g op u2 -> exists t1 t2 b1 b2,
  run (t ++ t1) (mkIst b1 Idle) /\ run (t ++ t2) (mkIst b2 Idle) /\ outs ToClient (wire (t ++ t1)) = outs ToClient (wire t) ++ s_left s ++ u1 /\ outs ToClient (wire (t ++ t2)) = outs ToClient (wire t) ++ s_left s ++ u2.
Proof.
  intros R C1 C2. assert (E : forall u : bytes, concat [u] = u) by (intros u; apply app_nil_r). rewrite <- (E u1) in C1. rewrite <- (E u2) in C2. destruct (all_futures _ _ _ _ _ R C1) as (b1 & R1 & O1 & _). destruct (all_futures _ _ _ _ _ R C2) as (b2 & R2 & O2 & _). cbn zeta in R1, O1, R2, O2. rewrite E in R1, O1, R2, O2. eexists _, _, (k, b1), (k, b2). split; [exact R1|]. split; [exact R2|]. split; [exact O1|exact O2].
Qed.
(** Given at once, it is settled: when something is generated and not
    written, the next octet is the same whatever comes. *)
Theorem whole_fixed t t1 t2 b b1 b2 x y : HRun hd g c d t b -> s_left (snd b) <> [] -> HRun hd g c d (t ++ t1) b1 -> HRun hd g c d (t ++ t2) b2 ->
  nth_error (outs ToClient (strip (t ++ t1))) (len (outs ToClient (strip t))) = Some x -> nth_error (outs ToClient (strip (t ++ t2))) (len (outs ToClient (strip t))) = Some y -> x = y.
Proof.
  intros R N R1 R2 X Y. pose proof (proj2 (reply_lies _ _ _ ToClient _ _ (hrun_strip _ _ _ _ _ _ R))) as T. cbn [to_go] in T.
  assert (K : forall t' b' z, HRun hd g c d (t ++ t') b' -> nth_error (outs ToClient (strip (t ++ t'))) (len (outs ToClient (strip t))) = Some z -> nth_error (texts (mades ToClient (strip t))) (len (outs ToClient (strip t))) = Some z).
  { intros t' b' z R' H. pose proof (proj2 (reply_lies _ _ _ ToClient _ _ (hrun_strip _ _ _ _ _ _ R'))) as T'. assert (E : nth_error (texts (mades ToClient (strip (t ++ t')))) (len (outs ToClient (strip t))) = Some z) by (rewrite T', nth_error_app1; [exact H|apply nth_error_Some; congruence]).
    rewrite strip_app in E. unfold mades, texts in *. rewrite flat_map_app, map_app, concat_app, nth_error_app1 in E; [exact E|]. rewrite T, length_app. destruct (s_left (snd b)); [now destruct N|cbn; lia]. }
  pose proof (K _ _ _ R1 X). pose proof (K _ _ _ R2 Y). congruence.
Qed.

(** ** Where it ends (HFX127) *)
Definition frame_len (f : frame) : option nat := match f with FNone => Some 0 | FLen n => Some n | FClose => None end.
(** The server has begun to write a response with a length: it ends at
    [z], whatever its content will be.  Nothing is said of one that ends
    with the connection. *)
Definition Frame_pledge (t : list iev) (a z : nat) : Prop := exists op n, In (IStart op) t /\ frame_len (op_frame op) = Some n /\ op_at op = a /\ z = a + len (op_head op) + n /\ a < len (outs ToClient (wire t)).
Theorem frame_kept t t' a z : Frame_pledge t a z -> Frame_pledge (t ++ t') a z.
Proof.
  intros (op & n & I & F & A & Z & L). exists op, n. split; [apply in_or_app; now left|]. repeat split; auto. rewrite wire_app. unfold outs. rewrite flat_map_app, length_app. unfold outs in L. lia.
Qed.
(** If it is finished, it ends there. *)
Theorem frame_finish t x op0 n op : run t x -> In (IStart op0) t -> frame_len (op_frame op0) = Some n -> In (IFinish op) t -> op_key op = op_key op0 -> let m := op_inst op [] in ri_at m = op_at op0 /\ ri_at m + len (ri_text m) = op_at op0 + len (op_head op0) + n.
Proof.
  intros R I F J K. pose proof (start_once _ _ R) as N. apply in_split in J as (t1 & t2 & ->). destruct (finish_from _ _ _ _ op R eq_refl) as (t3 & op1 & t4 & -> & B & -> & _).
  assert (op1 = op0).
  { assert (J : In (IStart op1) ((t3 ++ IStart op1 :: t4) ++ IFinish (grown op1 (added t4)) :: t2)) by (apply in_or_app; left; apply in_or_app; right; now left).
    assert (G : forall op, In (IStart op) ((t3 ++ IStart op1 :: t4) ++ IFinish (grown op1 (added t4)) :: t2) -> In op (flat_map starts ((t3 ++ IStart op1 :: t4) ++ IFinish (grown op1 (added t4)) :: t2))) by (intros op X; apply in_flat_map; eexists; split; [exact X|now left]).
    apply G in I, J. apply in_split in I as (l1 & l2 & E). rewrite E in *. rewrite map_app in N. cbn [map] in N. apply NoDup_remove_2 in N. rewrite <- map_app in N.
    apply in_app_or in J as [J|[J|J]]; [|congruence|]; exfalso; apply N; change (op_key op0) with (op_key op0); rewrite <- K; apply (in_map op_key (l1 ++ l2) op1), in_or_app; auto. }
  subst op1. pose proof (ends_fit _ _ _ _ _ R eq_refl) as Ft. cbn. split; [reflexivity|]. unfold op_text. cbn in *. rewrite app_nil_r, length_app. destruct (op_frame op0) as [|n0|]; cbn in F, Ft; try discriminate F; injection F as <-; [rewrite Ft; cbn; lia|rewrite Ft; lia].
Qed.
Lemma outs_others v t : outs v (strip (others t)) = outs v (strip t) /\ ins v (strip (others t)) = ins v (strip t).
Proof.
  induction t as [|e t (A & B)]; [auto|]. change (e :: t) with ([e] ++ t). rewrite others_app, !strip_app. unfold outs, ins in *. rewrite !flat_map_app, A, B. destruct e as [e| |]; [destruct e|..]; destruct v; auto.
Qed.
(** The same, said of the executions in which responses are given at once:
    in each that this one may come to it is the sender's pledge. *)
Theorem frame_sender t x op n u : run t x -> i_gen x = Open op -> frame_len (op_frame op) = Some n -> op_at op < len (outs ToClient (wire t)) -> op_text op <> [] -> Completes g op u ->
  exists t', HRun hd g c d t' (filled x u) /\ others t' = iothers t /\ Sender_pledge ToClient t' (op_at op) (op_at op + len (op_head op) + n).
Proof.
  intros R G F L Ne C. destruct (grow_back _ _ _ _ _ _ u R ltac:(rewrite G; exact C)) as (t' & R' & [A B _]). rewrite G in B. cbn in B. exists t'. split; [exact R'|]. split; [exact A|].
  exists (IRsp (op_inst op u)). split; [|split; [reflexivity|]].
  - split; [|split].
    + unfold Generated, mades. assert (I : In (op_inst op u) (gens (strip t'))) by (rewrite B; apply in_or_app; right; now left). unfold gens in I. apply in_flat_map in I as (e & Ie & I). apply in_flat_map. exists e. split; [exact Ie|]. now apply in_map.
    + cbn. rewrite length_app. destruct (op_text op); [now destruct Ne|cbn; lia].
    + right. cbn. rewrite <- (proj1 (outs_others ToClient t')), A. unfold iothers. rewrite (proj1 (outs_others _ _)). unfold wire in L. lia.
  - destruct C as (Ft & _). unfold mi_end. cbn. unfold op_text. rewrite <- app_assoc, length_app. destruct (op_frame op) as [|n0|]; cbn in F, Ft; try discriminate F; injection F as <-; [rewrite Ft; cbn; lia|rewrite Ft; lia].
Qed.

(** *** The end that reads *)
Lemma grown_sides t x : run t x -> forall v, r_side v (i_two x) = ins v (wire t) /\ stands v (i_two x) <= len (r_side v (i_two x)) /\ (match v with ToServer => s_in (snd (i_two x)) | ToClient => c_in (fst (i_two x)) end) = skipn (stands v (i_two x)) (r_side v (i_two x)).
Proof.
  intros R v. destruct (left_some _ _ _ _ _ _ R) as (u & L). destruct (grow_back _ _ _ _ _ _ u R L) as (t' & R' & [A _ _]). apply hrun_strip in R'. pose proof (proj1 (proj2 (reply_octets _ _ _ v _ _ R'))) as O. pose proof (reply_before _ _ _ _ _ R') as (B1 & B2 & B3 & B4).
  rewrite <- (proj2 (outs_others v t')), A in O. unfold iothers in O. rewrite (proj2 (outs_others _ _)) in O. fold (wire t) in O. clear R' L A. destruct x as [[k s] [|op|op]]; unfold filled, fill in *; cbn [i_two i_gen fst snd] in *; try destruct (op_place op); destruct v; cbn in *; auto.
Qed.
Definition IInside (v : dir) (t : list iev) (b : cconn * sconn) (a : nat) : Prop := Inside v (flat_map ev_h t) b a.
Definition imsgs (v : dir) (t : list iev) : list (nat * nat) := msgs v (flat_map ev_h t).
Definition IReader_pledge (v : dir) (t : list iev) (a z : nat) : Prop :=
  (exists x, run t x /\ IInside v t (i_two x) a) /\ (forall t' x z', run (t ++ t') x -> In (a, z') (imsgs v t') -> z' = z) /\ exists t' x, run (t ++ t') x /\ In (a, z) (imsgs v t').
Definition IPledged (v : dir) (t : list iev) (a z : nat) : Prop := exists t1 t2, t = t1 ++ t2 /\ IReader_pledge v t1 a z.
Theorem ipledged_kept v t t' a z : IPledged v t a z -> IPledged v (t ++ t') a z.
Proof. intros (t1 & t2 & -> & P). exists t1, (t2 ++ t'). split; [symmetry; apply app_assoc|exact P]. Qed.
Theorem ipledged_one v t a z z' : IPledged v t a z -> IPledged v t a z' -> z = z'.
Proof.
  assert (K : forall t1 l x y, IReader_pledge v t1 a x -> IReader_pledge v (t1 ++ l) a y -> y = x).
  { intros t1 l x y (_ & P & _) (_ & _ & t' & b & R & I). rewrite <- app_assoc in R. apply (P _ _ _ R). unfold imsgs, msgs. rewrite !flat_map_app. apply in_or_app. now right. }
  intros (t1 & t2 & -> & P) (t1' & t2' & E & P'). apply app_eq_app in E as (l & [(-> & _)|(-> & _)]); [exact (K _ _ _ _ P' P)|symmetry; exact (K _ _ _ _ P P')].
Qed.
Lemma imsg_split v t t' x a z : run (t ++ t') x -> In (a, z) (imsgs v t') -> exists t1 e b0 y b1, run (t ++ t1) (mkIst b0 y) /\ GStep g c d b0 e b1 /\ In (a, z) (ev_msgs v (HX e)).
Proof.
  intros R I. unfold imsgs, msgs in I. apply in_flat_map in I as (h & Ih & I). apply in_flat_map in Ih as (e & Ie & Ih). apply in_split in Ie as (t1 & t2 & ->). change (e :: t2) with ([e] ++ t2) in R. rewrite app_assoc, app_assoc in R. destruct (irun_split _ _ _ _ _ _ _ R) as (y & R1). destruct (irun_last _ _ _ _ _ _ _ R1) as (w & R0 & S).
  destruct S as [b y0 e b' G S| | | |]; [|destruct Ih..]. destruct Ih as [<-|[]]. destruct e as [e| |]; [|destruct v; destruct I|destruct v; destruct I]. exists t1, e, b, y0, b'. split; [exact R0|]. split; [apply S|exact I].
Qed.
Theorem iserver_settled t x n : run t x ->
  (forall w q m due rest, Begins (s_in (snd (i_two x))) (v_in w) -> r_take (R_read g) w (Took q) m due rest -> len (v_in w) = n + len rest) ->
  forall t' x' z', run (t ++ t') x' -> In (spos (snd (i_two x)), z') (imsgs ToServer t') -> z' = spos (snd (i_two x)) + n.
Proof.
  intros R H t' x' z' R' I. destruct (imsg_split _ _ _ _ _ _ R' I) as (t1 & e & [k0 s0] & y0 & b1 & R0 & S & J). destruct (grown_sides _ _ R ToServer) as (O & L & E). destruct (grown_sides _ _ R0 ToServer) as (O0 & L0 & E0). cbn [i_two r_side stands fst snd] in *.
  pose proof (gstep_facts _ _ _ _ _ _ S) as (_ & Fa). destruct e as [| | | | | | | | | | |j en a z m due| | | | | | | | |]; try destruct J; try (destruct en; destruct J; fail). destruct en as [q| |]; try destruct J as [J|[]]; try contradiction J.
  injection J as Ea Ez. subst z. subst a. cbn [gfacts wfacts xfacts fst snd] in *. destruct Fa as (_ & A & Le). destruct S as ((T & _) & _). unfold SAsks in T. cbn [asks fst snd Reads] in T. destruct T as (_ & _ & T).
  assert (B : Begins (s_in (snd (i_two x))) (s_in s0)). { rewrite E, E0, <- A. apply skip_more; [exact L|]. rewrite O, O0, wire_app. unfold ins. rewrite flat_map_app. now eexists. }
  pose proof (H (view s0) q m due _ B T) as X. cbn [view v_in] in X. rewrite length_skipn in X. assert (Y : len (s_in s0) = len (s_all s0) - spos s0) by (rewrite E0 at 1; apply length_skipn). lia.
Qed.
Theorem iclient_settled t x n : run t x ->
  (forall e q y rest, Begins (c_in (fst (i_two x))) y -> (exists r ck, kr_read (R_recv g) e q y r rest ck) \/ (exists st, kr_skip (R_recv g) e q y st rest) -> len y = n + len rest) ->
  forall t' x' z', run (t ++ t') x' -> In (kpos (fst (i_two x)), z') (imsgs ToClient t') -> z' = kpos (fst (i_two x)) + n.
Proof.
  intros R H t' x' z' R' I. destruct (imsg_split _ _ _ _ _ _ R' I) as (t1 & e & [k0 s0] & y0 & b1 & R0 & S & J). destruct (grown_sides _ _ R ToClient) as (O & L & E). destruct (grown_sides _ _ R0 ToClient) as (O0 & L0 & E0). cbn [i_two r_side stands fst snd] in *.
  assert (B : kpos k0 = kpos (fst (i_two x)) -> Begins (c_in (fst (i_two x))) (c_in k0)). { intros A. rewrite E, E0, A. apply skip_more; [exact L|]. rewrite O, O0, wire_app. unfold ins. rewrite flat_map_app. now eexists. }
  assert (Y : len (c_in k0) = len (c_all k0) - kpos k0) by (rewrite E0 at 1; apply length_skipn).
  destruct e; try destruct J as [J|[]]; try contradiction J; injection J as Ea Ez; subst; destruct S as (G & _); cbn [Gives fst snd] in G.
  - destruct G as ((_ & A) & Le & _ & q & os & ck & _ & K & _). pose proof (H _ _ _ _ (B (eq_sym A)) (or_introl (ex_intro _ _ (ex_intro _ _ K)))) as X. rewrite length_skipn in X. lia.
  - destruct G as ((_ & A) & Le & _ & q & os & _ & K & _). pose proof (H (c_end k0) q _ (skipn (z' - kpos (fst (i_two x))) (c_in k0)) (B (eq_sym A)) (or_intror (ex_intro _ st K))) as X. rewrite length_skipn in X. lia.
Qed.

(** ** The last response *)
Definition Grown_final (t : list iev) (i : nat) : Prop := exists o, In (i, o) (flat_map ev_ilast t).
Theorem final_whole t b : run t (mkIst b Idle) -> exists t', HRun hd g c d t' b /\ others t' = iothers t /\ forall i, Grown_final t i <-> Server_final t' i.
Proof. intros R. destruct (grow_whole _ _ _ _ _ _ R) as (t' & R' & A & _ & C). exists t'. split; [exact R'|]. split; [exact A|]. intros i. unfold Grown_final, Server_final, Server_last. rewrite C. reflexivity. Qed.
Theorem grown_vdone t b i : lr_early (R_last g) = lr_early lstd -> R_reply g = sstd d -> run t (mkIst b Idle) -> (Grown_final t i <-> i < vdone (snd b)).
Proof. intros L A R. destruct (final_whole _ _ R) as (t' & R' & _ & F). rewrite F. exact (final_vdone _ _ _ _ L A _ _ _ R'). Qed.
(** While it is under way it is not given yet, though the client may have
    all that is written of it. *)
Theorem open_not_final t x op : run t x -> under (i_gen x) = [op] -> ~ In (op_key op) (flat_map ev_ilast t).
Proof.
  intros R U I. destruct (left_some _ _ _ _ _ _ R) as (u & L). destruct (grow_back _ _ _ _ _ _ u R L) as (t' & R' & [_ B C]). rewrite U in B, C. pose proof (proj1 (reply_keys _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R'))) as N. rewrite B, map_app in N. cbn in N.
  apply NoDup_remove_2 in N. rewrite app_nil_r in N. apply N. clear - I. unfold igens. apply in_flat_map in I as (e & Ie & I). change (key (op_inst op u)) with (op_key op). apply in_map_iff.
  assert (G : exists y, key y = op_key op /\ In y (ev_igens e)).
  { destruct e as [e| | |op1|]; try destruct I.
    - cbn in I. destruct e as [e|x0 cl f|]; [destruct e; try destruct I; apply last_in, in_map_iff in I as (y & E & I); exists y; (split; [exact E|]); cbn; rewrite app_nil_r; exact I|destruct f; [destruct I as [I|[]]; exists x0; split; [exact I|now left]|destruct I]|destruct I].
    - cbn in I. unfold op_last in I. exists (op_inst op1 []). split; [|now left]. destruct (op_place op1) as [a|q [|]]; [destruct I as [I|[]]; exact I|destruct I as [I|[]]; exact I|destruct I]. }
  destruct G as (y & K & G). exists y. split; [exact K|]. apply in_flat_map. eauto.
Qed.
(** ** The connection is closed too soon (HFX127)
    The server ended its writing with something generated and not written.
    That says nothing of whether the response was finished. *)
Definition Cut_off (t : list iev) (x : ist) : Prop := (s_write (snd (i_two x)) = WShut \/ s_write (snd (i_two x)) = WGone) /\ len (outs ToClient (wire t)) < len (generated t).
Lemma shut_step t x e x' : run t x -> IStep hd g c d x e x' -> s_write (snd (i_two x)) = WShut \/ s_write (snd (i_two x)) = WGone ->
  (s_write (snd (i_two x')) = WShut \/ s_write (snd (i_two x')) = WGone) /\ outs ToClient (wire [e]) = [] /\ ev_text e = [].
Proof.
  intros R S W. assert (N : forall op, i_gen x <> Open op) by (intros op G; pose proof (open_write _ _ _ R G) as O; rewrite O in W; destruct (op_cl op), W; discriminate).
  destruct S as [b x e b' G S|k s op u Bg _|k s op v u _|k s op _|b op _]; cbn [i_two i_gen snd] in *; try (exfalso; eapply N; reflexivity); [|rewrite (bg_write _ _ Bg) in W; destruct W; discriminate].
  destruct b as [k s]. cbn [snd] in W. destruct e as [e|x0 cl f|i h a].
  - destruct S as (E & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & _). unfold GStep in S. destruct e; try discriminate E; cbn [ruled server_ev Gives fst snd] in S; try (split; [exact W|split; reflexivity]).
    + destruct S as ((_ & O & _) & _). rewrite O in W. destruct W; discriminate.
    + destruct S as ((_ & O & _) & _). rewrite O in W. destruct W; discriminate.
    + destruct S as (((_ & O) & _) & _). exfalso. cbn in O. destruct W as [W|W]; rewrite W in O; repeat destruct O as [O|O]; try discriminate O; congruence.
    + split; [left; reflexivity|split; reflexivity].
    + split; [right; reflexivity|split; reflexivity].
  - destruct S as (S & _). destruct S as ((_ & O & _) & _). cbn in O. rewrite O in W. destruct W; discriminate.
  - destruct S as (-> & _). split; [exact W|split; reflexivity].
Qed.
(** It stays so: nothing is generated or written after. *)
Theorem cut_stays t t' x x' : run t x -> Cut_off t x -> run (t ++ t') x' -> Cut_off (t ++ t') x' /\ outs ToClient (wire (t ++ t')) = outs ToClient (wire t) /\ generated (t ++ t') = generated t.
Proof.
  intros R (W & L). revert x'. induction t' as [|e t' IH] using rev_ind; intros x' R'.
  - rewrite app_nil_r in *. rewrite (run_state _ _ _ R' R). split; [split; assumption|auto].
  - rewrite app_assoc in *. destruct (irun_last _ _ _ _ _ _ _ R') as (y & R0 & S). destruct (IH _ R0) as ((W0 & L0) & O & G). destruct (shut_step _ _ _ _ R0 S W0) as (W1 & O1 & G1).
    assert (O2 : outs ToClient (wire ((t ++ t') ++ [e])) = outs ToClient (wire t)) by (rewrite wire_app; unfold outs in *; rewrite flat_map_app, O1, O; apply app_nil_r).
    assert (G2 : generated ((t ++ t') ++ [e]) = generated t) by (unfold generated in *; rewrite flat_map_app, G; cbn; rewrite G1; now rewrite !app_nil_r).
    split; [split; [exact W1|rewrite O2, G2; exact L]|auto].
Qed.
End Run.

(** ** The whole execution
    As [HXPledge.exec], with the steps of generation in the history.  What
    is said of one has to name all five. *)
Record gexec := mkGexec { y_rules : rules; y_head : hrule; y_client : ccfg; y_server : scfg; y_events : list iev }.
Definition GRuns (E : gexec) (x : ist) : Prop := IRun (y_head E) (y_rules E) (y_client E) (y_server E) (y_events E) x.
Definition of_exec (E : exec) : gexec := mkGexec (x_rules E) (x_head E) (x_client E) (x_server E) (map IEv (x_events E)).
Theorem gexec_embed E b : Runs E b -> GRuns (of_exec E) (mkIst b Idle).
Proof. apply grow_embed. Qed.
