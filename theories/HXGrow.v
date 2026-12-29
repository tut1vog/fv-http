(** * HFX120 to HFX122 (file HXGrow): a response generated step by step

    A semantics of differences, on top of [HXPledge.HRun]; nothing of it is
    changed, and that an execution is here does not say that the RFC allows
    it.  In [HRun] a server gives a response at once, with all its text,
    and may write that in parts.  Whoever passes on what is still coming in
    cannot do so: the head is written while the content is not known.

    Here a server may also
    - [IStart op]: begin a response.  Which entry of the log it answers,
      the status, the fields and the octets of the head, how the content
      ends ([frame]), and whether the connection ends with it are settled
      now;
    - [IAppend k v]: add [v] to the content.  Nothing was said of [v]
      before;
    - [IFinish op]: the response is all there, by its [frame];
    - [IAbort op]: it is not and will not be.
    [IEv e] is any event of [HRun]; what is generated is written by
    [XsWrite] as before, and what is not generated yet is not to be
    written.

    What allows them is the rule for responses there was ([R_reply]):
    [Completes g op u] says that the response begun, with [u] for the rest,
    is one the rule allows.  To begin and to go on it is asked that some
    [u] is left ([IS_start], [IS_append]), and not which; to finish, that
    nothing is ([IS_finish]).

    - [grow_embed], [grow_hf]: the executions of [HRun] are executions
      here, and so are HF's; [answer_in_steps]: a response given at once is
      one begun, grown and finished with nothing in between;
    - [grow_back]: an execution with no response under way is one of [HRun]
      by the same rules, in the same state, with the same events but for
      the times of generation.  With one under way, or given up, there is
      one for each [u] that would complete it.  So no response under way
      needs its future, and to have an old execution is to choose one;
    - [grow_written]: what was written is a beginning of what was
      generated, and [s_left] is the rest.

    One connection of HTTP/1.1, one response at a time.  Content in chunks
    is not here: the text of a response is its head and then its content.
    No condition here speaks of safety, and none asks that the frame is the
    one that the fields say: that is [HXGrowFrame.SRun]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** A response under way (HFX120) *)
Inductive frame := FNone | FLen (n : nat) | FClose.
(** For an entry that was taken, or before the content of the request that
    the server is in; then the server also holds that it is the last one,
    or not. *)
Inductive place := At (a : entry) | Before (q : request) (last : bool).
Record opening := mkOpening { op_num : nat; op_ord : nat; op_at : nat; op_place : place; op_view : sgiven;
  op_rsp : response; op_head : bytes; op_frame : frame; op_cl : bool; op_body : bytes }.
Definition with_body (r : response) (b : bytes) : response := mkResponse (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) b [].
Definition grown (op : opening) (v : bytes) : opening :=
  mkOpening (op_num op) (op_ord op) (op_at op) (op_place op) (op_view op) (op_rsp op) (op_head op) (op_frame op) (op_cl op) (op_body op ++ v).
Definition op_key (op : opening) : nat * nat := (op_num op, op_ord op).
Definition op_text (op : opening) : bytes := op_head op ++ op_body op.
(** The response it comes to with [u] for the rest. *)
Definition op_inst (op : opening) (u : bytes) : rinst := mkRinst (op_num op) (op_ord op) (with_body (op_rsp op) (op_body op ++ u)) (op_text op ++ u) (op_at op).
Definition Fits (f : frame) (cl : bool) (b : bytes) : Prop := match f with FNone => b = [] | FLen n => len b = n | FClose => cl = true end.
(** Something may be missing. *)
Definition Short (f : frame) (b : bytes) : Prop := match f with FNone => False | FLen n => len b < n | FClose => True end.
Definition Completes (g : rules) (op : opening) (u : bytes) : Prop :=
  let p := (ri_rsp (op_inst op u), ri_text (op_inst op u)) in Fits (op_frame op) (op_cl op) (op_body op ++ u) /\
  match op_place op with
  | At a => sr_answer (R_reply g) (op_view op) a [p] (op_cl op)
  | Before q f => sr_early (R_reply g) (op_view op) q p (op_cl op) /\ lr_early (R_last g) q (fst p) f end.

Inductive gen := Idle | Open (op : opening) | Stopped (op : opening).
Inductive iev := IEv (e : hev) | IStart (op : opening) | IAppend (k : nat * nat) (v : bytes) | IFinish (op : opening) | IAbort (op : opening).
Record ist := mkIst { i_two : cconn * sconn; i_gen : gen }.
Definition ifresh : ist := mkIst jfresh Idle.

(** What is begun has only the status and the fields: [op_rsp] has no
    content and no trailers ([bg_rsp]), so the event does not tell what the
    content is going to be. *)
(** While it is under way the head and what was added are to be written; it
    is on record only when it is finished. *)
Definition begin (op : opening) (s : sconn) : sconn :=
  mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (if op_cl op then Halted else s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (op_text op) (if op_cl op then WLast else WOpen) (s_pre s).
Definition more (v : bytes) (s : sconn) : sconn :=
  mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s ++ v) (s_write s) (s_pre s).
Definition fill (op : opening) (u : bytes) (s : sconn) : sconn := let x := op_inst op u in match op_place op with
  | At _ => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ [ri_rsp x]]) (s_out s) (s_left s ++ u) (s_write s) []
  | Before _ _ => mkSconn (s_all s) (s_in s) (s_end s) (s_log s) (s_mode s) (s_due s) (s_done s) (s_said s) (s_out s) (s_left s ++ u) (s_write s) (s_pre s ++ [(ri_rsp x, ri_text x)]) end.

(** What gives a response, and what ends the writing. *)
Definition gives (e : hev) : bool := match e with HX (XsAnswer _ _ _) | HX (XsSwitch _ _) | HX (XsEarly _ _) | HEarly _ _ _ => true | _ => false end.
Definition closes (e : hev) : bool := match e with HX XsShut | HX XsGone => true | _ => false end.
Definition Goes (x : gen) (e : hev) : Prop := match x with Idle => True | Open _ => gives e = false /\ closes e = false | Stopped _ => gives e = false end.
Record Begun (op : opening) (s : sconn) : Prop := mkBegun {
  bg_left : s_left s = []; bg_write : s_write s = WOpen;
  bg_num : op_num op = s_done s; bg_ord : op_ord op = len (s_pre s); bg_at : op_at op = len (s_out s);
  bg_view : op_view op = sview s; bg_body : op_body op = [];
  bg_place : match op_place op with At a => nth_error (s_log s) (s_done s) = Some a | Before q _ => s_mode s = Bodying q /\ s_done s = len (s_log s) end;
  bg_rsp : op_rsp op = with_body (op_rsp op) [] }.

Section Run.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Inductive IStep : ist -> iev -> ist -> Prop :=
| IS_ev b x e b' : Goes x e -> HStep hd g c d b e b' -> IStep (mkIst b x) (IEv e) (mkIst b' x)
| IS_start k s op u : Begun op s -> Completes g op u -> IStep (mkIst (k, s) Idle) (IStart op) (mkIst (k, begin op s) (Open op))
| IS_append k s op v u : Completes g (grown op v) u -> IStep (mkIst (k, s) (Open op)) (IAppend (op_key op) v) (mkIst (k, more v s) (Open (grown op v)))
| IS_finish k s op : Completes g op [] -> IStep (mkIst (k, s) (Open op)) (IFinish op) (mkIst (k, fill op [] s) Idle)
| IS_abort b op : Short (op_frame op) (op_body op) -> IStep (mkIst b (Open op)) (IAbort op) (mkIst b (Stopped op)).
Inductive IRun : list iev -> ist -> Prop :=
| IR_here : IRun [] ifresh
| IR_step t x e x' : IRun t x -> IStep x e x' -> IRun (t ++ [e]) x'.
Lemma irun_split t t' x : IRun (t ++ t') x -> exists y, IRun t y.
Proof.
  revert x. induction t' as [|e t' IH] using rev_ind; intros x R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. inversion R as [E|t0 x0 e0 x1 R0 S E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> _]. exact (IH _ R0).
Qed.
Lemma irun_last t e x : IRun (t ++ [e]) x -> exists y, IRun t y /\ IStep y e x.
Proof. intros R. inversion R as [E|t0 x0 e0 x1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.

(** ** What there was is here *)
Theorem grow_embed t b : HRun hd g c d t b -> IRun (map IEv t) (mkIst b Idle).
Proof. induction 1 as [|t b e b' _ IH S]; [constructor|]. rewrite map_app. econstructor; [exact IH|]. constructor; [exact I|exact S]. Qed.

(** ** The same without the steps (HFX121)
    What is left when it is not said when a response was generated. *)
Definition others (t : list hev) : list hev := filter (fun e => negb (gives e)) t.
Definition ev_h (e : iev) : list hev := match e with IEv e => [e] | _ => [] end.
Definition iothers (t : list iev) : list hev := others (flat_map ev_h t).
Lemma others_app t t' : others (t ++ t') = others t ++ others t'.
Proof. apply filter_app. Qed.
Lemma iothers_app t t' : iothers (t ++ t') = iothers t ++ iothers t'.
Proof. unfold iothers. rewrite flat_map_app. apply others_app. Qed.
(** The responses given, and those the server held for the last. *)
Definition ev_igens (e : iev) : list rinst := match e with IEv e => gens (strip [e]) | IFinish op => [op_inst op []] | _ => [] end.
Definition igens (t : list iev) : list rinst := flat_map ev_igens t.
Definition op_last (op : opening) : list (nat * nat) := match op_place op with At _ | Before _ true => [op_key op] | Before _ false => [] end.
Definition ev_ilast (e : iev) : list (nat * nat) := match e with IEv e => ev_last e | IFinish op => op_last op | _ => [] end.
Definition under (x : gen) : list opening := match x with Idle => [] | Open op | Stopped op => [op] end.

Lemma fill_begin op u s : Begun op s -> fill op u (begin op s) = match op_place op with
  | At _ => sapply (XsAnswer (op_num op) [op_inst op u] (op_cl op)) s | Before _ _ => sapply (XsEarly (op_inst op u) (op_cl op)) s end.
Proof.
  intros B. destruct op as [i o a p v r h f cl b]. pose proof (bg_body _ _ B) as Eb. cbn in Eb. subst b. unfold fill, begin, op_inst, op_text. cbn. destruct p; cbn; unfold text_of; cbn; rewrite ?app_nil_r; reflexivity.
Qed.
Lemma fill_more op u v s : fill op (v ++ u) s = fill (grown op v) u (more v s).
Proof. unfold fill, more, grown, op_inst, op_text. cbn. rewrite <- !app_assoc. destruct (op_place op); reflexivity. Qed.
(** All other events pass by what is under way. *)
Lemma fill_step op u k s e b' : gives e = false -> HStep hd g c d (k, s) e b' -> exists k' s', b' = (k', s') /\ HStep hd g c d (k, fill op u s) e (k', fill op u s').
Proof.
  intros G S. destruct e as [e|x cl f|i h a]; [|discriminate G|].
  - destruct S as (E & S). pose proof (gstep_facts _ _ _ _ _ _ S) as (-> & _). eexists _, _. split; [reflexivity|]. split; [exact E|]. unfold GStep, ruled in *.
    unfold fill. destruct (op_place op) as [en|q0 l] eqn:P; destruct e; try discriminate G; try discriminate E; cbn [fst snd] in *.
    all: try (destruct S as (S & S1 & _); split; [exact S|split; [exact S1|reflexivity]]).
    all: try (destruct S as ((S & S1 & S2) & _ & S3); split; [split; [exact S|split; [exact S1|exact S2]]|split; [reflexivity|exact S3]]).
    all: destruct S as ((((u0 & L) & W) & B & F) & _ & _); cbn in B, F, L; assert (L' : s_left s ++ u = v ++ u0 ++ u) by (rewrite L, app_assoc; reflexivity).
    all: split; [split; [split; [exists (u0 ++ u); exact L'|exact W]|split; [exact B|exact F]]|split; [|exists (u0 ++ u); exact L']].
    all: unfold xapply; cbn; rewrite L', L, !(skipn_cut _ _ _ eq_refl); reflexivity.
  - destruct S as (-> & S). exists k, s. split; [reflexivity|]. split; [reflexivity|]. exact S.
Qed.
(** [t'] is [t] but for when the responses were generated; [l] is what is
    under way in [t]. *)
Record Like (t : list iev) (l : list opening) (u : bytes) (t' : list hev) : Prop := mkLike {
  lk_others : others t' = iothers t;
  lk_gens : gens (strip t') = igens t ++ map (fun op => op_inst op u) l;
  lk_last : flat_map ev_last t' = flat_map ev_ilast t ++ flat_map op_last l }.
Definition filled (x : ist) (u : bytes) : cconn * sconn := match i_gen x with Idle => i_two x | Open op | Stopped op => (fst (i_two x), fill op u (snd (i_two x))) end.
Definition Left (x : gen) (u : bytes) : Prop := match x with Idle => u = [] | Open op | Stopped op => Completes g op u end.
Lemma left_some t x : IRun t x -> exists u, Left (i_gen x) u.
Proof. induction 1 as [|t x e x' _ (u & IH) S]; [exists []; reflexivity|]. destruct S; cbn in *; eauto. Qed.
Lemma like_ev t l u t' e : Like t l u t' -> gives e = false \/ l = [] -> Like (t ++ [IEv e]) l u (t' ++ [e]).
Proof.
  intros [A B C] G. split.
  - rewrite others_app, iothers_app, A. reflexivity.
  - unfold igens, gens in *. rewrite strip_app, !flat_map_app, B. cbn [flat_map ev_igens]. unfold gens. rewrite app_nil_r. destruct G as [G| ->]; [|cbn; now rewrite !app_nil_r].
    replace (flat_map ev_gens (strip [e])) with (@nil rinst) by (destruct e as [e| |]; [destruct e|..]; try discriminate G; reflexivity). now rewrite !app_nil_r.
  - rewrite !flat_map_app, C. cbn [flat_map ev_ilast]. rewrite app_nil_r. destruct G as [G| ->]; [|cbn; now rewrite !app_nil_r].
    replace (ev_last e) with (@nil (nat * nat)) by (destruct e as [e| |]; [destruct e|..]; try discriminate G; reflexivity). now rewrite !app_nil_r.
Qed.
Theorem grow_back t x u : IRun t x -> Left (i_gen x) u -> exists t', HRun hd g c d t' (filled x u) /\ Like t (under (i_gen x)) u t'.
Proof.
  intros R. revert u. induction R as [|t x e x' R IH S]; intros u L; [exists []; split; [constructor|split; reflexivity]|]. destruct S as [b x e b' G S|k s op v B C|k s op v w C|k s op C|b op Sh]; cbn [i_gen i_two under filled Left] in *.
  - destruct (IH u L) as (t' & R' & K). exists (t' ++ [e]). split.
    + econstructor; [exact R'|]. destruct x as [|op|op]; [exact S|..]; destruct b as [k s]; [destruct G as (G & _)|]; destruct (fill_step op u _ _ _ _ G S) as (k' & s' & -> & S'); exact S'.
    + apply like_ev; [exact K|]. destruct x; [now right|left; apply G|left; exact G].
  - destruct (IH [] eq_refl) as (t' & R' & [K1 K2 K3]). cbn [map flat_map] in *. rewrite app_nil_r in K2, K3. unfold filled in R'. cbn [i_gen i_two fst snd] in *. pose proof (reply_both _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R')) as (Bg & _). cbn [fst snd] in Bg.
    unfold filled. cbn [i_gen i_two fst snd]. rewrite (fill_begin _ _ _ B). destruct L as (_ & L). cbn zeta in L. destruct B as [B1 B2 B3 B4 B5 B6 B7 B8 _]. unfold op_last. destruct (op_place op) as [a|q f] eqn:P.
    + exists (t' ++ [HX (XsAnswer (op_num op) [op_inst op u] (op_cl op))]). split.
      * econstructor; [exact R'|]. split; [reflexivity|]. split; [|split; [exact Bg|reflexivity]]. split; [|split; [exact B2|]]; [split; [exact B1|]; split; [exact B3|]; cbn; rewrite <- B4, <- B5; reflexivity|].
        exists a. split; [exact B8|]. cbn [fst snd]. rewrite <- B6. exact L.
      * split; [rewrite others_app, iothers_app, K1; reflexivity| |]; unfold igens, gens in *; rewrite ?strip_app, !flat_map_app, ?K2, ?K3; cbn; unfold op_last; rewrite ?P, ?app_nil_r; reflexivity.
    + destruct L as (L & F). destruct B8 as (B8 & B9). exists (t' ++ [HEarly (op_inst op u) (op_cl op) f]). split.
      * econstructor; [exact R'|]. split; [|exists q; split; [exact B8|exact F]]. split; [|split; [exact Bg|reflexivity]]. split; [|split; [exact B2|]]; [split; [exact B1|]; split; [exact B3|]; split; [exact B9|]; split; [exact B4|exact B5]|].
        exists q. split; [exact B8|]. cbn [fst snd]. rewrite <- B6. exact L.
      * split; [rewrite others_app, iothers_app, K1; reflexivity| |]; unfold igens, gens in *; rewrite ?strip_app, !flat_map_app, ?K2, ?K3; cbn; unfold op_last; rewrite ?P, ?app_nil_r; [reflexivity|destruct f; reflexivity].
  - assert (L' : Completes g op (v ++ u)) by (unfold Completes, grown, op_inst, op_text in L |- *; cbn in L |- *; rewrite !app_assoc; rewrite <- !app_assoc in L; rewrite <- !app_assoc; exact L).
    destruct (IH _ L') as (t' & R' & [K1 K2 K3]). exists t'. unfold filled in *. cbn [i_gen i_two fst snd] in *. rewrite fill_more in R'. split; [exact R'|]. split.
    + rewrite iothers_app, K1. unfold iothers. cbn. now rewrite app_nil_r.
    + rewrite K2. unfold igens. rewrite flat_map_app. cbn. rewrite app_nil_r. unfold op_inst, op_text, grown. cbn. now rewrite <- !app_assoc.
    + rewrite K3, flat_map_app. cbn. rewrite !app_nil_r. reflexivity.
  - subst u. destruct (IH _ C) as (t' & R' & [K1 K2 K3]). exists t'. split; [exact R'|]. split.
    + rewrite iothers_app, K1. unfold iothers. cbn. now rewrite app_nil_r.
    + rewrite K2. unfold igens. rewrite flat_map_app. cbn. now rewrite app_nil_r.
    + rewrite K3, flat_map_app. cbn. now rewrite !app_nil_r.
  - destruct (IH _ L) as (t' & R' & [K1 K2 K3]). exists t'. split; [exact R'|]. split.
    + rewrite iothers_app, K1. unfold iothers. cbn. now rewrite app_nil_r.
    + rewrite K2. unfold igens. rewrite flat_map_app. cbn. now rewrite app_nil_r.
    + rewrite K3, flat_map_app. cbn. now rewrite !app_nil_r.
Qed.
(** With nothing under way: the same state and the same rules. *)
Corollary grow_whole t b : IRun t (mkIst b Idle) -> exists t', HRun hd g c d t' b /\ others t' = iothers t /\ gens (strip t') = igens t /\ flat_map ev_last t' = flat_map ev_ilast t.
Proof. intros R. destruct (grow_back _ _ [] R eq_refl) as (t' & R' & [A B C]). cbn in *. rewrite app_nil_r in B, C. eauto. Qed.

(** ** What was written (HFX122)
    The events that the two ends have on the connection. *)
Definition wire (t : list iev) : list xev := strip (flat_map ev_h t).
Lemma wire_app t t' : wire (t ++ t') = wire t ++ wire t'.
Proof. unfold wire. now rewrite flat_map_app, strip_app. Qed.
(** All that was generated, in order. *)
Definition ev_text (e : iev) : bytes := match e with IEv e => texts (mades ToClient (strip [e])) | IStart op => op_head op | IAppend _ v => v | _ => [] end.
Definition generated (t : list iev) : bytes := flat_map ev_text t.
Lemma step_text b e b' : HStep hd g c d b e b' -> s_out (snd b') = s_out (snd b) ++ outs ToClient (strip [e]) /\ s_out (snd b) ++ s_left (snd b) ++ texts (mades ToClient (strip [e])) = s_out (snd b') ++ s_left (snd b').
Proof.
  destruct b as [k s]. assert (An : forall i gs, Placed s i gs -> texts (map IRsp gs) = text_of gs /\ s_left s = []).
  { intros i gs (L & _). split; [|exact L]. unfold texts, text_of. rewrite map_map. reflexivity. }
  destruct e as [e|x cl f|i h a].
  - intros (E & S). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). unfold mades, outs. cbn [strip flat_map app]. destruct e; try discriminate E; cbn in Fa |- *; rewrite ?app_nil_r; try (split; reflexivity).
    + destruct (An _ _ (proj1 Fa)) as (A & B). unfold texts in A; rewrite A, B. split; reflexivity.
    + destruct (An _ _ (proj1 Fa)) as (A & B). unfold texts in A; rewrite A, B. split; reflexivity.
    + destruct Fa as (u & L). rewrite L, (skipn_cut _ _ _ eq_refl), <- app_assoc. split; reflexivity.
  - intros (S & _). destruct (gstep_facts _ _ _ _ _ _ S) as (-> & Fa). destruct Fa as (L & _). cbn in L |- *. unfold texts. cbn. rewrite L, !app_nil_r. split; reflexivity.
  - intros (-> & _). cbn. rewrite !app_nil_r. split; reflexivity.
Qed.
Theorem grow_written t x : IRun t x -> generated t = outs ToClient (wire t) ++ s_left (snd (i_two x)) /\ s_out (snd (i_two x)) = outs ToClient (wire t).
Proof.
  induction 1 as [|t x e x' R (IH & O) S]; [split; reflexivity|]. rewrite wire_app. unfold generated, outs in *. rewrite !flat_map_app, IH, <- O. cbn [flat_map]. rewrite app_nil_r.
  destruct S as [b x e b' _ S|k s op u B _|k s op v u _|k s op _|b op _]; cbn [ev_text i_two snd] in *; try change (wire [_]) with (@nil xev); cbn [flat_map]; rewrite ?app_nil_r.
  - destruct (step_text _ _ _ S) as (E & F). change (wire [IEv e]) with (strip [e]). unfold outs in E. rewrite <- E. split; [|reflexivity]. rewrite <- app_assoc. exact F.
  - unfold begin, op_text. cbn. rewrite (bg_left _ _ B), (bg_body _ _ B), !app_nil_r. auto.
  - cbn. now rewrite app_assoc.
  - unfold fill. destruct (op_place op); cbn; now rewrite app_nil_r.
  - auto.
Qed.
Corollary written_generated t x : IRun t x -> Begins (outs ToClient (wire t)) (generated t).
Proof. intros R. destruct (grow_written _ _ R) as (-> & _). now eexists. Qed.

(** ** Begun, grown and finished *)
Lemma grown_app op v w : grown (grown op v) w = grown op (v ++ w).
Proof. unfold grown. cbn. now rewrite app_assoc. Qed.
Lemma more_app v w s : more w (more v s) = more (v ++ w) s.
Proof. unfold more. cbn. now rewrite app_assoc. Qed.
Lemma completes_split op v u : Completes g (grown op v) u <-> Completes g op (v ++ u).
Proof. unfold Completes, grown, op_inst, op_text. cbn. rewrite <- !app_assoc. reflexivity. Qed.
(** Any content that can be completed is added, in any parts. *)
Theorem grow_on vs : forall t k s op u, IRun t (mkIst (k, s) (Open op)) -> Completes g op (concat vs ++ u) ->
  IRun (t ++ map (IAppend (op_key op)) vs) (mkIst (k, more (concat vs) s) (Open (grown op (concat vs)))).
Proof.
  induction vs as [|v vs IH]; intros t k s op u R C.
  - cbn. rewrite app_nil_r. unfold more, grown. cbn. rewrite !app_nil_r. destruct s, op. exact R.
  - cbn [concat map] in *. rewrite <- app_assoc in C. apply completes_split in C. change (t ++ IAppend (op_key op) v :: map (IAppend (op_key op)) vs) with (t ++ [IAppend (op_key op) v] ++ map (IAppend (op_key (grown op v))) vs).
    rewrite app_assoc, <- more_app, <- grown_app. apply (IH _ _ _ _ u); [|exact C]. econstructor; [exact R|]. eapply IS_append. exact C.
Qed.
Theorem grow_end t k s op : IRun t (mkIst (k, s) (Open op)) -> Completes g op [] -> IRun (t ++ [IFinish op]) (mkIst (k, fill op [] s) Idle).
Proof. intros R C. econstructor; [exact R|]. now constructor. Qed.
(** A response given at once, whose text is a head and its content, is one
    given in steps, with any cuts, and it comes to the same state. *)
Theorem answer_in_steps t k s i r h f vs cl b' : IRun t (mkIst (k, s) Idle) -> let x := mkRinst i (len (s_pre s)) (with_body r (concat vs)) (h ++ concat vs) (len (s_out s)) in
  HStep hd g c d (k, s) (HX (XsAnswer i [x] cl)) b' -> Fits f cl (concat vs) -> exists a, nth_error (s_log s) i = Some a /\
  let op := mkOpening i (len (s_pre s)) (len (s_out s)) (At a) (sview s) (with_body r []) h f cl [] in
  IRun (t ++ IStart op :: map (IAppend (op_key op)) vs ++ [IFinish (grown op (concat vs))]) (mkIst b' Idle).
Proof.
  intros R x (_ & (((L & N & _) & W & a & A & An) & _ & ->)) F. exists a. split; [cbn in N, A; rewrite N; exact A|]. intros op.
  assert (B : Begun op s) by (split; try reflexivity; try assumption).
  assert (C : Completes g op (concat vs ++ [])) by (rewrite app_nil_r; split; [exact F|]; unfold op, op_inst, op_text; cbn; rewrite app_nil_r; exact An).
  assert (R1 : IRun (t ++ [IStart op]) (mkIst (k, begin op s) (Open op))) by (econstructor; [exact R|]; now apply (IS_start k s op (concat vs ++ []))).
  pose proof (grow_on vs _ _ _ _ _ R1 C) as R2. apply completes_split in C. pose proof (grow_end _ _ _ _ R2 C) as R3.
  rewrite <- fill_more, (fill_begin _ _ _ B) in R3. rewrite <- !app_assoc in R3. cbn [app] in R3. rewrite app_nil_r in R3. unfold xapply. cbn [fst snd kapply].
  replace [x] with [op_inst op (concat vs)]; [exact R3|]. unfold op_inst, op_text, op, x. cbn. now rewrite app_nil_r.
Qed.
End Run.

Corollary grow_hf hd c d t b : XRun c d t b -> exists t', IRun hd (ghf c d) c d (map IEv t') (mkIst b Idle) /\ strip t' = t.
Proof. intros R. destruct (hf_hrun hd _ _ _ _ R) as (t' & R' & E). exists t'. split; [now apply grow_embed|exact E]. Qed.
(** And back, when nothing is under way. *)
Corollary grow_hf_back hd c d t b : IRun hd (ghf c d) c d t (mkIst b Idle) -> exists t', XRun c d (strip t') b /\ others t' = iothers t /\ gens (strip t') = igens t.
Proof. intros R. destruct (grow_whole _ _ _ _ _ _ R) as (t' & R' & A & B & _). exists t'. split; [exact (hrun_hf _ _ _ _ _ R')|auto]. Qed.
