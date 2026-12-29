(** * HFX117 (file HXOrderEx): two requests, and which answer goes where

    A client writes two requests on one connection, and the server takes
    both before it answers.  Reading, writing and framing are by HF's own
    rules ([HXReply.ghf]); only the order of the answers is free
    ([HXOrder.each_once]).  So both ends agree on every boundary, and what
    differs is for which request a response was made.

    - [straight]: made and written one after the other;
    - [ahead]: the second is made first, and written second;
    - [crossed]: the one made for the second request is written first, and
      the client has it for the answer to its first request;
      [crossed_half] stops there, and [crossed] goes on until both are read;
    - [alike], [alike_half]: the same with two responses that are equal in
      every octet.

    [no_look]: [alike] and an execution in which every response goes to the
    request it was made for have the same events on both ends, so nothing
    seen on the connection tells them apart.  [only_free]: [crossed_half]
    is no execution with HF's order.

    [crossed_final]: for which request the server gave its last response,
    and with which one the client is done.

    [idle_switch]: an answer to no request that switches; its source is
    none ([HXOrder.source_asked]).

    Whether an execution is safe is not said here. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal HXOrder.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Steps under HF's rules *)
Section Steps.
Variables (o : orule) (c : ccfg) (d : scfg).
Lemma ghf_step b e b' : XStep c d b e b' -> len (s_in (snd b)) <= len (s_all (snd b)) -> GStep (ghf c d) c d b e b'.
Proof. intros X K. apply gstep_std, rstep_write, rstep_std. exact (proj2 (step_std _ _ _ _ _ K) X). Qed.
Lemma o_ev t b m v e b' : ORun hstd (ghf c d) o c d t (mkOst b m v) -> XStep c d b e b' -> is_early e = false -> is_answer (HX e) = false -> ORun hstd (ghf c d) o c d (t ++ [OEv (HX e)]) (mkOst b' m v).
Proof.
  intros R X Ne A. econstructor; [exact R|]. apply (OS_ev _ _ _ _ _ (mkOst b m v) (HX e) b' A).
  split; [exact Ne|]. apply ghf_step; [exact X|]. destruct (reply_before _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R)))) as (_ & E & _). apply (f_equal (@List.length _)) in E. rewrite length_skipn in E. cbn [o_two] in *. lia.
Qed.
Lemma o_make t b m v j a ps : ORun hstd (ghf c d) o c d t (mkOst b m v) -> nth_error (s_log (snd b)) j = Some a -> ORun hstd (ghf c d) o c d (t ++ [OMake j a ps]) (mkOst b (m ++ [(j, a, ps)]) v).
Proof. intros R N. econstructor; [exact R|]. now apply (OS_make _ _ _ _ _ (mkOst b m v)). Qed.
Lemma o_give t k s m v j q r u : ORun hstd (ghf c d) o c d t (mkOst (k, s) m v) -> In (j, Took q, [(r, u)]) m -> o v j ->
  s_write s = WOpen -> s_left s = [] -> s_pre s = [] -> s_due s = false -> k_persist d = true -> s_done s < len (s_log s) -> nth_error (s_log s) j = Some (Took q) ->
  RspOctets rstrict (req_method q) u r CKeep -> interim (rsp_status r) = false -> rsp_status r <> 101 -> Begins (s_all s) (c_out k) ->
  let gs := [mkRinst (s_done s) 0 r u (len (s_out s))] in
  ORun hstd (ghf c d) o c d (t ++ [OGive j (Took q) (s_done s) gs false]) (mkOst (xapply (XsAnswer (s_done s) gs false) (k, s)) m (v ++ [j])).
Proof.
  intros R M O W L P Du Pe Lt N U F N1 B gs. econstructor; [exact R|].
  apply (OS_give _ _ _ _ _ (mkOst (k, s) m v) j (Took q) (s_done s) gs false); cbn [o_two o_made o_given snd fst]; try assumption; [now right| |].
  - split; [exact L|]. split; [reflexivity|]. rewrite P. reflexivity.
  - cbn. rewrite P. cbn. rewrite app_nil_r. split; [exact (Cut_cons _ _ _ _ _ _ U (Cut_nil _))|]. exists CKeep.
    split; [exists false; apply W_final; [exact U|exact F|intros X; destruct (N1 X)]|]. split; [discriminate|]. split; [discriminate|]. split; [rewrite Du; discriminate|].
    split; [intros _ X; discriminate X|]. split; [unfold SaysAlways; rewrite Pe; discriminate|discriminate].
Qed.
End Steps.

(** ** The executions *)
Definition g0 : rules := ghf cl2 origin2.

Definition before2 : list oev := map (fun e => OEv (HX e))
  [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (len ga); XcWrite gb; XsArrive (ga ++ gb);
   XsTake 0 (Took qa) 0 (len ga) Reading false; XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false].
Definition ent (j : nat) : entry := Took (match j with 0 => qa | _ => qb end).
(** The [i]-th turn, after [n] octets: what was made for [j] is written,
    comes in, and is read for the client's request [i]. *)
Definition resp (i : nat) (p : response * bytes) (n : nat) : rinst := mkRinst i 0 (fst p) (snd p) n.
Definition turn (j i : nat) (p : response * bytes) (n : nat) : list oev :=
  [OGive j (ent j) i [resp i p n] false; OEv (HX (XsWrite (snd p))); OEv (HX (XcArrive (snd p))); OEv (HX (XcRead i (fst p) n (n + len (snd p)) true MSend))].
Definition pa : response * bytes := (ok3_r, ok3).
Definition pb : response * bytes := (r502, t502).
Definition straight : list oev := before2 ++ OMake 0 (ent 0) [pa] :: turn 0 0 pa 0 ++ OMake 1 (ent 1) [pb] :: turn 1 1 pb (len ok3).
Definition ahead : list oev := before2 ++ OMake 1 (ent 1) [pb] :: OMake 0 (ent 0) [pa] :: turn 0 0 pa 0 ++ turn 1 1 pb (len ok3).
Definition crossed_half : list oev := before2 ++ OMake 1 (ent 1) [pb] :: turn 1 0 pb 0.
Definition crossed : list oev := crossed_half ++ OMake 0 (ent 0) [pa] :: turn 0 1 pa (len t502).
Definition alike_half : list oev := before2 ++ OMake 1 (ent 1) [pa] :: turn 1 0 pa 0.
Definition alike : list oev := alike_half ++ OMake 0 (ent 0) [pa] :: turn 0 1 pa (len ok3).
(** As [alike], but each for its own. *)
Definition alike_own : list oev := before2 ++ OMake 0 (ent 0) [pa] :: turn 0 0 pa 0 ++ OMake 1 (ent 1) [pa] :: turn 1 1 pa (len ok3).

Ltac oe e := match goal with R : ORun _ _ ?o _ _ ?t (mkOst ?b ?m ?v) |- _ => let X := fresh "X" in ev X cl2 origin2 b e; match type of X with XStep _ _ _ _ ?b' =>
  let R' := fresh "R" in pose proof (o_ev o cl2 origin2 t b m v e b' R X eq_refl eq_refl) as R'; clear R X end end.
Ltac om j a ps := match goal with R : ORun _ _ ?o _ _ ?t (mkOst ?b ?m ?v) |- _ => let R' := fresh "R" in pose proof (o_make o cl2 origin2 t b m v j a ps R ltac:(vm_compute; reflexivity)) as R'; clear R; cbn [app] in R' end.
Ltac member := cbn; repeat first [left; reflexivity | right].
Ltac og j q p := match goal with R : ORun _ _ ?o _ _ ?t (mkOst (?k, ?s) ?m ?v) |- _ => let R' := fresh "R" in
  pose proof (o_give o cl2 origin2 t k s m v j q (fst p) (snd p) R ltac:(member) ltac:(first [reflexivity|vm_compute; intuition discriminate])
    eq_refl eq_refl eq_refl eq_refl eq_refl ltac:(vm_compute; lia) eq_refl ltac:(first [exact ok3_text|exact t502_text]) eq_refl ltac:(vm_compute; discriminate) ltac:(apply begins_firstn'; vm_compute; reflexivity)) as R'; clear R; cbn zeta in R';
  match type of R' with ORun ?h ?g ?o ?c ?d ?t' (mkOst ?b' ?m' ?v') => let b2 := eval vm_compute in b' in let v2 := eval cbn [app] in v' in change (ORun h g o c d t' (mkOst b2 m' v2)) in R' end end.
Ltac ot j i q p n := og j q p; let r := eval cbv [pa pb fst] in (fst p) in let u := eval cbv [pa pb snd] in (snd p) in oe (XsWrite u); oe (XcArrive u); oe (XcRead i r n (n + len u) true MSend).
Ltac obefore o := let j := eval cbv in jfresh in assert (R : ORun hstd g0 o cl2 origin2 [] (mkOst j [] [])) by exact (OR_here hstd g0 o cl2 origin2);
  oe (XcStart 0 qa ga 0); oe (XcWrite ga); oe (XcStart 1 qb gb (len ga)); oe (XcWrite gb); oe (XsArrive (ga ++ gb));
  oe (XsTake 0 (Took qa) 0 (len ga) Reading false); oe (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false).
Ltac done := match goal with R : ORun _ _ _ _ _ _ ?x |- _ => exists x; exact R end.
Local Abbreviation Reached o t := (exists x, ORun hstd g0 o cl2 origin2 t x).

Theorem ahead_run : Reached in_order ahead.
Proof. obefore in_order. om 1 (ent 1) [pb]. om 0 (ent 0) [pa]. ot 0 0 qa pa 0. ot 1 1 qb pb (len ok3). done. Qed.
Theorem straight_run : Reached in_order straight.
Proof. obefore in_order. om 0 (ent 0) [pa]. ot 0 0 qa pa 0. om 1 (ent 1) [pb]. ot 1 1 qb pb (len ok3). done. Qed.
Theorem crossed_half_run : Reached each_once crossed_half.
Proof. obefore each_once. om 1 (ent 1) [pb]. ot 1 0 qb pb 0. done. Qed.
Theorem crossed_run : Reached each_once crossed.
Proof. obefore each_once. om 1 (ent 1) [pb]. ot 1 0 qb pb 0. om 0 (ent 0) [pa]. ot 0 1 qa pa (len t502). done. Qed.
Theorem alike_half_run : Reached each_once alike_half.
Proof. obefore each_once. om 1 (ent 1) [pa]. ot 1 0 qb pa 0. done. Qed.
Theorem alike_run : Reached each_once alike.
Proof. obefore each_once. om 1 (ent 1) [pa]. ot 1 0 qb pa 0. om 0 (ent 0) [pa]. ot 0 1 qa pa (len ok3). done. Qed.
Theorem alike_own_run : Reached in_order alike_own.
Proof. obefore in_order. om 0 (ent 0) [pa]. ot 0 0 qa pa 0. om 1 (ent 1) [pa]. ot 1 1 qb pa (len ok3). done. Qed.

(** ** What was made for which, and what was taken for which
    All responses, each with the request it was made for and the one it
    was credited to, in the order in which they were written. *)
Definition Story (t : list oev) (l : list (rinst * nat * nat)) : Prop := gens (wire t) = map (fun x => fst (fst x)) l /\
  forall x j i, In (x, j, i) l -> Made t x (Some j) /\ Credited t x i.
Ltac tale := split; [vm_compute; reflexivity|]; intros x j i I; cbn in I; repeat (destruct I as [I|I]; [injection I as <- <- <-;
  split; [eexists _, true; split; [vm_compute; tauto|reflexivity]|eexists _, _, _; vm_compute; tauto]|]); destruct I.
Theorem straight_story : Story straight [(resp 0 pa 0, 0, 0); (resp 1 pb (len ok3), 1, 1)]. Proof. tale. Qed.
Theorem ahead_story : Story ahead [(resp 0 pa 0, 0, 0); (resp 1 pb (len ok3), 1, 1)]. Proof. tale. Qed.
Theorem crossed_half_story : Story crossed_half [(resp 0 pb 0, 1, 0)]. Proof. tale. Qed.
Theorem crossed_story : Story crossed [(resp 0 pb 0, 1, 0); (resp 1 pa (len t502), 0, 1)]. Proof. tale. Qed.
Theorem alike_half_story : Story alike_half [(resp 0 pa 0, 1, 0)]. Proof. tale. Qed.
Theorem alike_story : Story alike [(resp 0 pa 0, 1, 0); (resp 1 pa (len ok3), 0, 1)]. Proof. tale. Qed.
Theorem alike_own_story : Story alike_own [(resp 0 pa 0, 0, 0); (resp 1 pa (len ok3), 1, 1)]. Proof. tale. Qed.

(** In [crossed_half] the server has given the last response for its
    second request, and none for the first; the client is done with its
    first. *)
Theorem crossed_final : Client_final (wire crossed_half) 0 /\ Final_for crossed_half 1 /\ ~ Final_for crossed_half 0.
Proof.
  split; [vm_compute; tauto|]. split.
  - exists (resp 0 pb 0). split; [vm_compute; tauto|]. exists true. vm_compute. tauto.
  - intros (x & _ & (b & I)). vm_compute in I. destruct I as [I|[]]. discriminate I.
Qed.

(** An entry that is about no request, here because the server waited too
    long, is answered with a switch.  No rule for the text forbids it.  The
    response is written, and it was made for no request. *)
Definition loose : rules := mkRules freely any kany sany lany.
Definition idle_x : rinst := mkRinst 0 0 r502 t502 0.
Definition idle_switch : list oev := [OEv (HX (XsTake 0 (Idled []) 0 0 Reading false)); OSwitch (Idled []) 0 [idle_x]].
Theorem idle_switch_run c d : exists x, ORun hstd loose in_order c d idle_switch x /\ nth_error (s_log (snd (o_two x))) 0 = Some (Idled []).
Proof.
  eexists. split.
  1: eapply (OR_step _ _ _ _ _ [_]).
  - eapply (OR_step _ _ _ _ _ []); [constructor|]. apply OS_ev; [reflexivity|]. split; [reflexivity|]. split; [|split; [reflexivity|cbn; auto]].
    split; [split; [reflexivity|split; [intros q Q; discriminate Q|exact I]]|]. split; [exists []; reflexivity|apply fin_same].
  - apply OS_switch; [reflexivity|reflexivity|]. split; [reflexivity|]. split; [|split; [exists []; reflexivity|reflexivity]]. split; [repeat split|]. split; [reflexivity|]. exists (Idled []). split; [reflexivity|exact I].
  - reflexivity.
Qed.
Theorem idle_switch_source : gens (wire idle_switch) = [idle_x] /\ Made idle_switch idle_x None /\ forall j, ~ Made idle_switch idle_x (Some j).
Proof.
  split; [reflexivity|]. split; [exists 0, false; split; [now left|reflexivity]|]. intros j (k & b & [E|[]] & F). injection E as <- <-. discriminate F.
Qed.

(** In all of them both ends agree on where each request ends: the server
    takes just what the client wrote for it. *)
Definition Same_cuts (t : list oev) : Prop := map (fun y => (qi_num y, qi_at y, qi_at y + len (qi_text y))) (begun (wire t)) = map (fun k => (tk_num k, tk_from k, tk_to k)) (takes (wire t)).
Theorem cuts_agree : Forall Same_cuts [straight; ahead; crossed_half; crossed; alike_half; alike; alike_own].
Proof. repeat constructor; vm_compute; reflexivity. Qed.

(** The answers were made in the other order and nothing else differs. *)
Theorem ahead_plain : plain ahead = plain straight /\ ahead <> straight.
Proof. split; [vm_compute; reflexivity|]. intros E. apply (f_equal (fun l => nth_error l 7)) in E. vm_compute in E. discriminate E. Qed.
(** Nothing on the connection tells [alike] from [alike_own]. *)
Theorem no_look : exists x x', ORun hstd g0 each_once cl2 origin2 alike x /\ ORun hstd g0 in_order cl2 origin2 alike_own x' /\ plain alike = plain alike_own /\ o_two x = o_two x' /\
  Made alike (resp 0 pa 0) (Some 1) /\ Made alike_own (resp 0 pa 0) (Some 0) /\ Credited alike (resp 0 pa 0) 0 /\ Credited alike_own (resp 0 pa 0) 0.
Proof.
  destruct alike_run as (x & R), alike_own_run as (x' & R'). exists x, x'. split; [exact R|]. split; [exact R'|]. assert (P : plain alike = plain alike_own) by (vm_compute; reflexivity). split; [exact P|]. split.
  - rewrite (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R)))), (reply_state _ _ _ _ _ (hrun_strip _ _ _ _ _ _ (proj1 (plain_run _ _ _ _ _ _ _ R')))), P. reflexivity.
  - destruct (proj2 alike_story _ _ _ (or_introl eq_refl)). destruct (proj2 alike_own_story _ _ _ (or_introl eq_refl)). auto.
Qed.
(** With the order of HF no response is made for another turn. *)
Theorem only_free x : ~ ORun hstd g0 in_order cl2 origin2 crossed_half x.
Proof.
  intros R. destruct (proj2 crossed_half_story _ _ _ (or_introl eq_refl)) as ((j & b & I & E) & _). pose proof (in_order_turn _ _ _ _ _ _ _ _ R (ex_intro _ b I)) as T.
  destruct b; [|discriminate E]. injection E as <-. discriminate T.
Qed.
(** Where the order is kept, making the answers in another order is
    nothing new: these are executions of HF. *)
Theorem in_turn : exists b b', XRun cl2 origin2 (wire straight) b /\ XRun cl2 origin2 (wire ahead) b'.
Proof. destruct straight_run as (x & R), ahead_run as (x' & R'). exists (o_two x), (o_two x'). split; apply (hrun_hf hstd), order_std; assumption. Qed.
