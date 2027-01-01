(** * DELTA-D2-A (file OuterWorld): any clients, one nginx with its pool, and
      origins

    The joint execution of [ChunkWorld] with the clients of [OuterClient] in
    front.  The proxy, its pool and the origins take the steps that they take
    there, on the same state; between a client and the proxy there are octets
    and nothing else.  How a client reads is a parameter ([rd]), and its
    sending is not restricted by it.

    - [pstep_o], [phist_o] (D2-02, D2-05): the executions;
    - [shown], [phist_shown]: each is one of [ChunkWorld.phist_any], so what
      is proved there of the proxy and the origins holds here.  [outer_base]:
      each program does a run of its own, and the lines join them;
    - [phist_loose]: an execution under one rule of reading is one under each
      wider rule, and under [anyhow];
    - [words_apart] (D2-03, D2-04): say other things of what each client meant
      and of what it used the answers for, and it is an execution again with
      the same proxy and the same origins at every moment;
    - [lift], [strict_outer] (D2-07): each execution of [ChunkWorld.phist_c]
      is one of these, moment by moment, with the same proxy, the same origins
      and the clients [Alike]; it reads by [by_rfc];
    - [Heard], [heard_all] (D2-06): at every moment what a client has got is a
      front part of what the proxy wrote to it, and what it used lies in what
      it got.  The state is there at every moment: nothing waits for a message
      to be whole;
    - [beside] (D2-08): whatever the client side of nginx can do with some
      octets on a connection of its own, it can do in a joint execution, for a
      client that sends just these octets, beside all that the others did.

    No step says that a response goes to the right client or that the proxy
    reads what a client meant: no execution is left out for it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxBodies NgxChunkNormal.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From DMJoint Require ChunkRun.
From IVPair Require Import ClientRun PoolView PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation len := List.length.
Module NN := DMNginx.NgxChunkNormal.
Module CX := DMJoint.ChunkRun.
Module YW := DMNgxProxy.NgxProxyWide.

Record oworld := OWorld { o_ev : nat -> list xdo; o_px : mst; o_or : nat -> D.st }.
Definition side_o (w : oworld) (k : nat) : D.st := q_n (m_cl (o_px w) k).
(** What the proxy and the origins can see of it: the octets that were sent. *)
Definition shown (w : oworld) : world := World (fun _ => []) (fun k => mkCconn [] [] EOpen [] [] [] (sent (o_ev w k)) [] MSend) (o_px w) (o_or w).

(** ** What is written to a client stays written *)
Lemma nine_wire b u n n' : YW.answer9 b u n n' -> D.s_wire n' = D.s_wire n. Proof. intros A. destruct A. reflexivity. Qed.
Lemma wide_wire cd host s s' : YW.pwide cd host s s' -> exists x, D.s_wire (X.p_n s') = D.s_wire (X.p_n s) ++ x.
Proof.
  assert (Id : forall n n' : D.st, D.s_wire n' = D.s_wire n -> exists x, D.s_wire n' = D.s_wire n ++ x) by (intros n n' E; exists []; rewrite app_nil_r; exact E).
  intros W. destruct W as [s s' S _|n n' cs sr L N|n cs sr a b C Sh G Lt E|n n' cs sr S|n n' cs sr no x p k ca u h d m o l c fr mk N E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 f A|n n' cs sr N (m & r & A & _)|n n' cs sr no x p k ca u N E (m & r & A & _)|n n' cs sr no x p N (m & r & A & _)]; cbn [X.p_n].
  - exact (NgxFacts.on_wire _ _ (proj1 (XF.pstep_onward _ _ _ _ S))).
  - exact (NgxFacts.on_wire _ _ (DMNginx.NgxRefuse.last_onward _ _ _ L)).
  - apply Id. reflexivity.
  - apply Id. destruct S. reflexivity.
  - apply Id. exact (nine_wire _ _ _ _ A).
  - apply Id. exact (nine_wire _ _ _ _ A).
  - apply Id. exact (nine_wire _ _ _ _ A).
  - apply Id. exact (nine_wire _ _ _ _ A).
Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation con w c := (nth_error (m_cs (o_px w)) c).
Inductive pstep_o (w : oworld) : oworld -> Prop :=
| OwClient k e ev : Can (D.s_wire (side_o w k)) (D.s_shut (side_o w k) = true) (o_ev w k) e -> rd k (o_ev w k) e ->
    ev k = o_ev w k ++ [e] -> (forall j, j <> k -> ev j = o_ev w j) -> pstep_o w (OWorld ev (o_px w) (o_or w))
| OwPool k p' : Y.pbody cd1 (zs hostv) (as_one (o_px w) k) p' -> Alone (o_px w) k p' -> D.covers_down (X.p_n p') (sent (o_ev w k)) ->
    (forall c u, nth_error (X.p_cs p') c = Some u -> exists z, octz (D.s_wire (o_or w c)) = X.u_got u ++ z) -> pstep_o w (OWorld (o_ev w) (after (o_px w) k p') (o_or w))
| OwOrigin c u o' : con w c = Some u -> NB.body_step cd2 (o_or w c) o' -> (exists r, starts r (X.u_wire u) /\ D.covers_down o' r) -> pstep_o w (OWorld (o_ev w) (o_px w) (put c o' (o_or w))).
Record pstart_o (w : oworld) : Prop := mkStartO { so_ev : forall k, o_ev w k = []; so_px : o_px w = m0; so_or : forall c, o_or w c = D.s0 }.
Definition phist_o : (nat -> oworld) -> nat -> Prop := Hist.Hist pstart_o pstep_o.

(** ** What the proxy and the origins do in it *)
Lemma step_shown w w' : pstep_o w w' -> pstep_any cd1 cd2 hostv (shown w) (shown w').
Proof.
  intros [k e ev C R E O|k p' S Al Cv Cu|c u o' E S Cv].
  - apply (CaClient cd1 cd2 hostv (shown w)). intros j. cbn [shown w_cl c_out o_ev]. destruct (Nat.eq_dec j k) as [->|N]; [rewrite E, sent_snoc; eauto|rewrite (O j N); exists []; symmetry; apply app_nil_r].
  - exact (CaPool cd1 cd2 hostv (shown w) k p' S Al Cv Cu).
  - exact (CaOrigin cd1 cd2 hostv (shown w) c u o' E S Cv).
Qed.
Theorem phist_shown h M : phist_o h M -> phist_any cd1 cd2 hostv (fun n => shown (h n)) M.
Proof. intros [[_ A B] St]. split; [split; [exact A|exact B]|]. intros n L. exact (step_shown _ _ (St n L)). Qed.
Theorem outer_base h M n : phist_o h M -> n <= M -> Basic_o cd1 cd2 hostv (shown (h n)).
Proof. intros H L. exact (basic_any _ _ _ _ _ n (phist_shown _ _ H) L). Qed.
Theorem front_o h M n : phist_o h M -> n <= M -> phist_o h n.
Proof. intros [I St] L. split; [exact I|]. intros j Lj. apply St. lia. Qed.

(** ** What each client has heard *)
(** What came to it was written to it, and what it used or threw away had
    come. *)
Record Heard (w : oworld) (k : nat) : Prop := mkHeard {
  he_came : exists z, D.s_wire (side_o w k) = came (o_ev w k) ++ z;
  he_uses : forall i r a z fin, In (i, r, a, z, fin) (uses (o_ev w k)) -> a <= z <= len (came (o_ev w k));
  he_drops : forall a z, In (a, z) (drops (o_ev w k)) -> a <= z <= len (came (o_ev w k)) }.
Lemma body_wire w k p' : Y.pbody cd1 (zs hostv) (as_one (o_px w) k) p' -> exists x, D.s_wire (X.p_n p') = D.s_wire (side_o w k) ++ x.
Proof. intros [W _|n' C ->]; [exact (wide_wire _ _ _ _ W)|exact (NgxFacts.on_wire _ _ (NB.chunk_onward _ _ _ C))]. Qed.
Lemma heard_step w w' k : pstep_o w w' -> Heard w k -> Heard w' k.
Proof.
  intros S [(z & Ez) Us Dr]. destruct S as [j e ev C _ E O|j p' S _ _ _|c u o' _ _ _].
  - destruct (Nat.eq_dec k j) as [->|N]; [|split; cbn [o_ev]; rewrite ?(O k N); eauto; exists z; exact Ez].
    assert (Lc : len (came (o_ev w j)) <= len (came (o_ev w j ++ [e]))) by (rewrite came_snoc, length_app; lia).
    split; cbn [o_ev]; rewrite ?E.
    + change (side_o (OWorld ev (o_px w) (o_or w)) j) with (side_o w j). rewrite came_snoc. destruct e; cbn [got_ev Can] in *; try (rewrite app_nil_r; eauto; fail). exact (proj2 (proj2 C)).
    + intros i r a b fin I. rewrite uses_snoc in I. apply in_app_or in I as [I|I]; [specialize (Us _ _ _ _ _ I); lia|]. destruct e; cbn [use_ev Can] in *; try contradiction; destruct I as [I|[]]. injection I as <- <- <- <- <-. lia.
    + intros a b I. rewrite drops_snoc in I. apply in_app_or in I as [I|I]; [specialize (Dr _ _ I); lia|]. destruct e; cbn [drop_ev Can] in *; try contradiction; destruct I as [I|[]]. injection I as <- <-. lia.
  - split; cbn [o_ev]; auto. unfold side_o. cbn [o_px]. destruct (Nat.eq_dec k j) as [->|N]; [|rewrite after_off by exact N; eauto]. rewrite after_at. cbn [q_n]. destruct (body_wire _ _ _ S) as (x & ->). rewrite Ez, <- app_assoc. eauto.
  - split; cbn [o_ev]; auto. exists z. exact Ez.
Qed.
Theorem heard_all h M n k : phist_o h M -> n <= M -> Heard (h n) k.
Proof.
  intros H L. refine (Hist.hist_all _ _ (fun w => Heard w k) h M _ (fun s s' J S => heard_step s s' k S J) H n L).
  intros w [A B _]. split; rewrite ?A; [eexists; reflexivity|intros i r a z fin []|intros a z []].
Qed.
(** What was done stays done: a client, and the proxy beside it. *)
Theorem did_more h M n m k : phist_o h M -> n <= m -> m <= M -> exists x, o_ev (h m) k = o_ev (h n) k ++ x.
Proof.
  intros H L Lm. induction L as [|m L IH]; [exists []; symmetry; apply app_nil_r|]. destruct (IH ltac:(lia)) as (x & E). destruct (Hist.hi_step _ _ _ _ H m ltac:(lia)) as [j e ev _ _ Ev O|j p' _ _ _ _|c u o' _ _ _]; cbn [o_ev]; eauto.
  destruct (Nat.eq_dec k j) as [->|N]; [rewrite Ev, E, <- app_assoc; eauto|rewrite (O k N); eauto].
Qed.
End WORLD.

(** ** One rule of reading and another *)
Section LOOSE.
Variables (cd1 cd2 : D.code) (hostv : bytes).
Theorem phist_loose (rd rd' : nat -> reading) h M : (forall k t e, rd k t e -> rd' k t e) -> phist_o rd cd1 cd2 hostv h M -> phist_o rd' cd1 cd2 hostv h M.
Proof.
  intros Lo [I St]. split; [exact I|]. intros n L. destruct (St n L) as [k e ev C R E O|k p' S Al Cv Cu|c u o' E S Cv]; [exact (OwClient _ _ _ _ _ k e ev C (Lo _ _ _ R) E O)|exact (OwPool _ _ _ _ _ k p' S Al Cv Cu)|exact (OwOrigin _ _ _ _ _ c u o' E S Cv)].
Qed.
Corollary phist_anyhow rd h M : phist_o rd cd1 cd2 hostv h M -> phist_o (fun _ => anyhow) cd1 cd2 hostv h M.
Proof. apply phist_loose. intros; exact Logic.I. Qed.

(** ** What it means is not seen by anybody else (D2-03, D2-04) *)
(** The same deed, with other words to it: what the client says of its own
    messages, and for which of them it uses what. *)
Inductive same_deed : xdo -> xdo -> Prop :=
| SdId e : same_deed e e
| SdMeans a u q a' u' q' : same_deed (ExMeans a u q) (ExMeans a' u' q')
| SdUses i r a z fin m i' r' fin' m' : stops (ExUses i r a z fin m) = stops (ExUses i' r' a z fin' m') -> same_deed (ExUses i r a z fin m) (ExUses i' r' a z fin' m').
Lemma deed_stop e e' : same_deed e e' -> stops e' = stops e /\ leaves e' = leaves e /\ sent_ev e' = sent_ev e /\ got_ev e' = got_ev e /\ forall b, saw_ev b e' = saw_ev b e.
Proof. intros S. destruct S as [e|a u q a' u' q'|i r a z fin m i' r' fin' m' E]; [auto 6|auto 6|]. cbn [stops leaves sent_ev got_ev saw_ev] in *. auto 6. Qed.
Fixpoint reword (f : nat -> xdo -> xdo) (i : nat) (t : list xdo) : list xdo := match t with [] => [] | e :: t' => f i e :: reword f (S i) t' end.
Lemma reword_snoc f i t e : reword f i (t ++ [e]) = reword f i t ++ [f (i + len t) e].
Proof. revert i. induction t as [|x t IH]; intros i; cbn [app reword length]; [rewrite Nat.add_0_r; reflexivity|]. rewrite IH. cbn [app]. rewrite Nat.add_succ_r. reflexivity. Qed.
Lemma reword_same f t : (forall i e, same_deed e (f i e)) -> sent (reword f 0 t) = sent t /\ came (reword f 0 t) = came t /\ seen (reword f 0 t) = seen t /\ stopped (reword f 0 t) = stopped t /\ gone (reword f 0 t) = gone t.
Proof.
  intros F. induction t as [|e t (A & B & C & D0 & E)] using rev_ind; [auto|]. rewrite reword_snoc. destruct (deed_stop _ _ (F (0 + len t) e)) as (X1 & X2 & X3 & X4 & X5).
  rewrite !sent_snoc, !came_snoc, !seen_snoc, !stopped_snoc, !gone_snoc, A, B, C, D0, E, X1, X2, X3, X4, X5. auto.
Qed.
Lemma reword_can f wire over t e : (forall i e, same_deed e (f i e)) -> Can wire over t e -> Can wire over (reword f 0 t) (f (len t) e).
Proof.
  intros F C. destruct (reword_same f t F) as (A & B & C0 & D0 & E). destruct (F (len t) e) as [e0|a u q a' u' q'|i r a z fin m i' r' fin' m' _]; [|exact Logic.I|cbn [Can] in *; rewrite B; exact C].
  destruct e0; cbn [Can] in *; rewrite ?A, ?B, ?C0, ?D0, ?E; exact C.
Qed.
(** Put other words into the mouth of every client: the proxy and the origins
    do just the same, at every moment. *)
Theorem words_apart rd h M (f : nat -> nat -> xdo -> xdo) : (forall k i e, same_deed e (f k i e)) -> phist_o rd cd1 cd2 hostv h M ->
  phist_o (fun _ => anyhow) cd1 cd2 hostv (fun n => OWorld (fun k => reword (f k) 0 (o_ev (h n) k)) (o_px (h n)) (o_or (h n))) M.
Proof.
  intros F [[A B C] St]. split; [split; cbn [o_ev o_px o_or]; [intros k; rewrite A; reflexivity|exact B|exact C]|]. intros n L. destruct (St n L) as [k e ev Ca R E O|k p' S Al Cv Cu|c u o' E S Cv].
  - refine (OwClient (fun _ => anyhow) cd1 cd2 hostv (OWorld (fun k => reword (f k) 0 (o_ev (h n) k)) (o_px (h n)) (o_or (h n))) k (f k (len (o_ev (h n) k)) e) (fun j => reword (f j) 0 (ev j)) (reword_can _ _ _ _ _ (F k) Ca) Logic.I _ _); cbn [o_ev].
    + rewrite E, reword_snoc. reflexivity.
    + intros j N. rewrite (O j N). reflexivity.
  - refine (OwPool (fun _ => anyhow) cd1 cd2 hostv (OWorld (fun k => reword (f k) 0 (o_ev (h n) k)) (o_px (h n)) (o_or (h n))) k p' S Al _ Cu). cbn [o_ev]. rewrite (proj1 (reword_same _ _ (F k))). exact Cv.
  - exact (OwOrigin (fun _ => anyhow) cd1 cd2 hostv (OWorld (fun k => reword (f k) 0 (o_ev (h n) k)) (o_px (h n)) (o_or (h n))) c u o' E S Cv).
Qed.

(** ** The executions of before (D2-07) *)
Variable cc : nat -> ccfg.
Local Abbreviation rfc := (fun k => by_rfc (cc k)).
Definition lift (w : world) : oworld := OWorld (fun k => outer (w_ev w k)) (w_px w) (w_or w).
Definition Alike_all (w : world) : Prop := forall k, OuterClient.Alike (w_ev w k) (w_cl w k).
Lemma alike_all_step w w' : pstep_c cc cd1 cd2 hostv w w' -> Alike_all w -> Alike_all w'.
Proof.
  intros [k e k' K _ _|k p' _ _ _ _|c u o' _ _ _] A j; cbn [w_ev w_cl]; try apply A.
  destruct (Nat.eq_dec j k) as [->|N]; [rewrite !put_at; exact (alike_step _ _ _ _ K (A k))|rewrite !put_off by exact N; apply A].
Qed.
Lemma lift_step w w' : Alike_all w -> pstep_c cc cd1 cd2 hostv w w' -> pstep_o rfc cd1 cd2 hostv (lift w) (lift w').
Proof.
  intros A [k e k' K B F|k p' S Al Cv Cu|c u o' E S Cv].
  - apply (OwClient rfc cd1 cd2 hostv (lift w) k (as_outer e) (fun j => outer (put k (w_ev w k ++ [e]) (w_ev w) j))).
    + exact (strict_can _ _ _ _ _ _ K (A k) B F).
    + exact (strict_rfc _ _ _ _ K (A k)).
    + cbn beta. rewrite put_at. unfold outer, lift. cbn [o_ev]. unfold outer. rewrite map_app. reflexivity.
    + intros j N. cbn beta. rewrite put_off by exact N. reflexivity.
  - apply (OwPool rfc cd1 cd2 hostv (lift w) k p' S Al); [|exact Cu]. cbn [lift o_ev]. rewrite (al_sent _ _ (A k)). exact Cv.
  - exact (OwOrigin rfc cd1 cd2 hostv (lift w) c u o' E S Cv).
Qed.
Theorem strict_outer h M : phist_c cc cd1 cd2 hostv h M -> phist_o rfc cd1 cd2 hostv (fun n => lift (h n)) M /\ forall n, n <= M -> Alike_all (h n).
Proof.
  intros H. assert (Al : forall n, n <= M -> Alike_all (h n)).
  { intros n L. refine (Hist.hist_all _ _ Alike_all h M _ (fun s s' J S => alike_all_step s s' S J) H n L). intros w [A B _ _] k. rewrite A, B. exact alike_fresh. }
  split; [|exact Al]. destruct H as [[A B C D0] St]. split; [split; cbn [lift o_ev o_px o_or]; [intros k; rewrite A; reflexivity|exact C|exact D0]|]. intros n L. exact (lift_step _ _ (Al n (Nat.lt_le_incl _ _ L)) (St n L)).
Qed.
End LOOSE.

(** ** What nginx does with some octets, it does in company (D2-08) *)
Section BESIDE.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Local Abbreviation hist := (phist_o rd cd1 cd2 hostv).
(** Client [k] has done nothing, and nginx has nothing of it. *)
Definition Fresh (w : oworld) (k : nat) : Prop := o_ev w k = [] /\ m_cl (o_px w) k = Cl D.s0 None [].
(** [w'] is [w], but for client [k] and what nginx has of it. *)
Record Apart (k : nat) (w w' : oworld) : Prop := mkApart {
  ap_ev : forall j, j <> k -> o_ev w' j = o_ev w j; ap_cl : forall j, j <> k -> m_cl (o_px w') j = m_cl (o_px w) j; ap_cs : m_cs (o_px w') = m_cs (o_px w);
  ap_who : forall c, m_who (o_px w') c = m_who (o_px w) c; ap_or : forall c, o_or w' c = o_or w c }.
Lemma apart_refl k w : Apart k w w. Proof. split; reflexivity. Qed.
Lemma apart_trans k a b c : Apart k a b -> Apart k b c -> Apart k a c.
Proof. intros [A1 A2 A3 A4 A5] [B1 B2 B3 B4 B5]. split; intros; rewrite ?B1, ?B2, ?B3, ?B4, ?B5 by assumption; auto. Qed.
Lemma apart_fresh k w w' j : Apart k w w' -> j <> k -> Fresh w j -> Fresh w' j.
Proof. intros A N (E & C). split; [rewrite (ap_ev _ _ _ A j N); exact E|rewrite (ap_cl _ _ _ A j N); exact C]. Qed.
Lemma apart_side k w w' j : Apart k w w' -> j <> k -> side_o w' j = side_o w j.
Proof. intros A N. unfold side_o. rewrite (ap_cl _ _ _ A j N). reflexivity. Qed.
Lemma hist_on_o h M w : hist h M -> star Step (h M) w -> exists h' M', hist h' M' /\ M <= M' /\ (forall n, n <= M -> h' n = h n) /\ h' M' = w.
Proof. intros [I G] S. destruct (star_on _ _ _ _ G S) as (g & N & L & A & G' & E). exists g, N. split; [split; [rewrite A by lia; exact I|exact G']|auto]. Qed.

(** A client may say and send what it likes, with any rule that does not
    speak of it. *)
Definition Speaks (e : xdo) : Prop := match e with ExSends _ | ExMeans _ _ _ => True | _ => False end.
Definition Lets : Prop := forall k t e, Speaks e -> rd k t e.
Lemma speak l : Lets -> Forall Speaks l -> forall w k, stopped (o_ev w k) = false -> exists w', star Step w w' /\ o_ev w' k = o_ev w k ++ l /\ o_px w' = o_px w /\ Apart k w w'.
Proof.
  intros Le F. induction F as [|e l Sp _ IH]; intros w k St.
  - exists w. split; [apply star_refl|]. rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|apply apart_refl].
  - set (w1 := OWorld (put k (o_ev w k ++ [e]) (o_ev w)) (o_px w) (o_or w)).
    assert (S1 : Step w w1) by (apply (OwClient rd cd1 cd2 hostv w k e); [destruct e; try destruct Sp; [exact St|exact Logic.I]|exact (Le _ _ _ Sp)|apply put_at|intros j N; exact (put_off _ _ _ _ N)]).
    assert (E1 : o_ev w1 k = o_ev w k ++ [e]) by apply put_at.
    destruct (IH w1 k) as (w' & S' & E' & P' & A'); [rewrite E1, stopped_snoc, St; destruct e; try destruct Sp; reflexivity|].
    exists w'. split; [exact (star_app _ _ _ _ (star_one _ _ _ S1) S')|]. split; [rewrite E', E1, <- app_assoc; reflexivity|]. split; [exact P'|]. refine (apart_trans _ _ _ _ _ A'). split; try reflexivity. intros j N. exact (put_off _ _ _ _ N).
Qed.
(** One step of the client side of nginx, for one client without a loan. *)
Lemma px_alone w k b sr : Basic_o cd1 cd2 hostv (shown w) -> q_tx (m_cl (o_px w) k) = None -> Y.pbody cd1 (zs hostv) (as_one (o_px w) k) (X.P b (m_cs (o_px w)) None sr) -> D.covers_down b (sent (o_ev w k)) ->
  exists w', Step w w' /\ o_ev w' = o_ev w /\ m_cl (o_px w') k = Cl b None sr /\ Apart k w w'.
Proof.
  intros B T S C. exists (OWorld (o_ev w) (after (o_px w) k (X.P b (m_cs (o_px w)) None sr)) (o_or w)). split; [|split; [reflexivity|split; [cbn [o_px]; rewrite after_at; reflexivity|]]].
  - apply (OwPool rd cd1 cd2 hostv w k _ S); [|exact C|exact (bo_got _ _ _ _ B)]. intros j c N Tj. split; [reflexivity|discriminate].
  - split; cbn [o_ev o_px o_or]; try reflexivity; [intros j N; exact (after_off _ _ _ _ N)|]. intros c. cbn [after m_who X.p_cs]. rewrite Nat.sub_diag. cbn. apply app_nil_r.
Qed.
Lemma basic_star w w' : Basic_o cd1 cd2 hostv (shown w) -> star Step w w' -> Basic_o cd1 cd2 hostv (shown w').
Proof. intros B. induction 1 as [|a b S _ IH]; [exact B|]. exact (basic_step_any _ _ _ _ _ (step_shown _ _ _ _ _ _ S) IH). Qed.
Lemma sides_alone w k a b : Basic_o cd1 cd2 hostv (shown w) -> m_cl (o_px w) k = Cl a None [] -> NN.csides cd1 a b -> D.covers_down b (sent (o_ev w k)) ->
  exists w', star Step w w' /\ o_ev w' k = o_ev w k /\ m_cl (o_px w') k = Cl b None [] /\ Apart k w w'.
Proof.
  intros B E Z. induction Z as [|b d _ IH S|b d _ IH S]; intros C; [exists w; split; [apply star_refl|]; split; [reflexivity|]; split; [exact E|apply apart_refl]|..].
  - destruct (IH (CX.cless _ _ _ _ (or_introl S) C)) as (w1 & S1 & E1 & C1 & A1). destruct (px_alone w1 k d [] (basic_star _ _ B S1)) as (w2 & S2 & E2 & C2 & A2).
    + rewrite C1. reflexivity.
    + unfold as_one. rewrite C1. cbn [q_n q_tx q_src].
      exact (Y.YOld _ _ _ _ (YW.WBase _ _ _ _ (X.PSide _ _ _ _ _ _ _ S) (fun _ => CX.side_not_headed _ _ _ S)) (NN.side_resp _ _ _ S)).
    + rewrite E1. exact C.
    + exists w2. split; [exact (star_app _ _ _ _ S1 (star_one _ _ _ S2))|]. split; [rewrite E2; exact E1|]. split; [exact C2|exact (apart_trans _ _ _ _ A1 A2)].
  - destruct (IH (CX.cless _ _ _ _ (or_intror S) C)) as (w1 & S1 & E1 & C1 & A1). destruct (px_alone w1 k d [] (basic_star _ _ B S1)) as (w2 & S2 & E2 & C2 & A2).
    + rewrite C1. reflexivity.
    + unfold as_one. rewrite C1. exact (Y.YChunk _ _ (X.P b (m_cs (o_px w1)) None []) _ d S eq_refl).
    + rewrite E1. exact C.
    + exists w2. split; [exact (star_app _ _ _ _ S1 (star_one _ _ _ S2))|]. split; [rewrite E2; exact E1|]. split; [exact C2|exact (apart_trans _ _ _ _ A1 A2)].
Qed.
(** The client says and sends [l], and nginx does with the octets what it can
    do with them alone. *)
Theorem beside l w k b : Lets -> Basic_o cd1 cd2 hostv (shown w) -> Fresh w k -> Forall Speaks l -> NN.csides cd1 D.s0 b -> D.covers_down b (sent l) ->
  exists w', star Step w w' /\ o_ev w' k = l /\ m_cl (o_px w') k = Cl b None [] /\ Apart k w w'.
Proof.
  intros Le B (E & C) F Z Cv. destruct (speak l Le F w k) as (w1 & S1 & E1 & P1 & A1); [rewrite E; reflexivity|]. rewrite E in E1. cbn [app] in E1.
  destruct (sides_alone w1 k D.s0 b (basic_star _ _ B S1)) as (w2 & S2 & E2 & C2 & A2); [rewrite P1; exact C|exact Z|rewrite E1; exact Cv|].
  exists w2. split; [exact (star_app _ _ _ _ S1 S2)|]. split; [rewrite E2; exact E1|]. split; [exact C2|exact (apart_trans _ _ _ _ A1 A2)].
Qed.
End BESIDE.
Lemma lets_any : Lets (fun _ => anyhow). Proof. intros k t e _. exact Logic.I. Qed.
Lemma lets_rfc cc : Lets (fun k => by_rfc (cc k)). Proof. intros k t e S. destruct e; try destruct S; exact Logic.I. Qed.
