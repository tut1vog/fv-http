(** * FS-S10-A: four executions that tell the ends of a response apart

    [FSEnd] leaves it to a judge whether what a server wrote before it shut
    is a whole response.  Four judges, and what each of them says of three
    executions in which the server stops short of the text it made:

    - [FSHead.head8s]: a HEAD, taken for another method; the header section
      is written.  The frozen desync has it ([FSHead.head8s_desync]).
      [head8s_edge], [head8s_calm]: it is an edge, and by the method of the
      request there is no desync.  [head8s_server]: by the method the
      server had assumed there still is one;
    - [trunc]: a GET is answered with a length of five; three octets of the
      content are written, and the client has the response for whole.
      [trunc_seen]: a desync by the method of the request.  [trunc_missed]:
      none if the end is just where the writing stopped;
    - [chop]: the same with the header section alone.  [chop_seen],
      [chop_missed]: missed as well if it is enough that what is written is
      whole for *some* method;
    - [head8o]: [head8s] where the client reads before the server shuts.
      [promise_withdrawn]: to hold the server to the text it made until it
      shuts, and to the end in force from then on, finds a desync first and
      none later.  So a promise that is still open is to be said apart.

    - [older_same]: the executions by which HSD-III and SD-2.0-X-A show a
      desync at the end of a response are all written to the end, so
      nothing changes for them, whatever the judge.

    [trunc] and [chop] are executions with a client that takes the end of
    the connection for the end of any response ([ends_all]); HF's own
    client does not do that.  They are in the model, and say nothing of any
    software.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFXRun HFXInst HFXProxy HFXPairEx HFXOctets HFXOctetsEx HSIdle HSRefuse HSLimit TRSync TRSurplusEx QARead QAKeep QARecv QABound TREnds TRBook TRSafe TRCommon TRSettled TRHop TRDesync TRNumber TRStandard TRBind TRBindEx TRCommitEx HXWrite HXReply HSDOne HSDIdle HSDInterp TRNeed HSDHead HSDSent HSDH1 HSDHead2 HSDIdle2 HSDLate HSDClose HSDStrict TRHistRsp FSHead FSEnd.
From FvHttp Require HFFlowEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** One response, ended by the client where the writing stopped *)
Definition gots (t : list xev) := flat_map (fun k => bk_got (book_of (firstn k t))) (seq 0 (S (len t))).
Definition apart (y : qinst) (x : nat * nat * bool) : bool := let '(a, n, f) := x in let A := qi_at y in let Z := A + len (qi_text y) in
  negb ((A <? a) && (a <? Z)) && negb ((a <? A) && (A <? a + n) && (A <? Z)) && negb (f && (a =? A) && (a + n <? Z)) && negb ((a =? A) && (A <? Z) && (Z <? a + n)).
Definition reqs_ok (t : list xev) : bool := forallb (fun y => forallb (apart y) (gots t)) (begun t) && forallb (fun y => 0 <? qi_at y) (tl (begun t)).
Section Single.
Variables (J : judge) (t : list xev) (E : deed bool -> Prop) (g : rinst) (z n : nat).
(** The deeds of the connection, and perhaps ends on the line of the
    requests that the server is bound to, if they are right. *)
Hypothesis He : forall d, E d -> deeds1 t d \/ exists a m f, d = Got true a (a + m) f /\ forallb (fun y => apart y (a, m, f)) (begun t) = true.
Hypothesis Hg : gives_ t = [(g, true, false)].
Hypothesis Ha : ri_at g = 0.
Hypothesis Hf : files_ t = [(0, 0, z, true, false)].
Hypothesis Hz : wrote_ t = z.
Hypothesis Lz : z <= stop g.
Hypothesis Fr : Framed g.
Hypothesis Bk : nth_error (bk_back (book_of t)) 0 = Some (Some (0, n)).
Hypothesis Ok : reqs_ok t = true.
Hypothesis Nc : ~ Is_cut J t g.
Local Abbreviation F := (effective J E t).
Lemma base d : F d -> put_rsp d = false -> (forall a z' v, d <> Got true a z' v) -> deeds1 t d.
Proof. intros H N G. inversion H; subst; try discriminate N. match goal with X : E d |- _ => destruct (He _ X) as [Y|(a & m & f & -> & _)]; [exact Y|now destruct (G a (a + m) f)] end. Qed.
Lemma one_put a z' e : F (Put false a z' e) -> a = 0 /\ z' = z /\ e <> Cut.
Proof.
  intros H. inversion H as [d N _|g0 l s I|g0 l s I Fr0 L|g0 l s I N S|g0 l s I Fr0 S L V|g0 l s I Fr0 S L V]; subst; try discriminate; rewrite Hg in I; destruct I as [[= <- <- <-]|[]].
  - split; [exact Ha|]. split; [lia|discriminate].
  - split; [exact Ha|]. split; [lia|discriminate].
  - destruct (N Fr).
  - split; [exact Ha|]. split; [reflexivity|discriminate].
  - destruct (Nc V).
Qed.
Lemma one_got a z' v : F (Got false a z' v) -> a = 0 /\ z' = z.
Proof. intros H. apply base in H; [|reflexivity|discriminate]. inversion H as [| | | | | | | | |i a0 z0 f s I L| |]; subst. rewrite Hf in I. destruct I as [[= <- <- <- <- <-]|[]]. auto. Qed.
Lemma one_req a z1 e a' z' v : F (Put true a z1 e) -> F (Got true a' z' v) -> e = Over /\ ~ a < a' < z1 /\ ~ (a' < a < z' /\ a < z1) /\ ~ (v = true /\ a' = a /\ z' < z1) /\ ~ (a' = a /\ a < z1 < z').
Proof.
  intros P G. apply base in P; [|reflexivity|discriminate]. inversion P as [i y Y| | | | | | | | | | |]; subst.
  assert (exists n0, z' = a' + n0 /\ apart y (a', n0, v) = true) as (n0 & -> & O).
  { inversion G as [d N' G0| | | | |]; subst. destruct (He _ G0) as [G1|(b & m & f & [= -> -> ->] & O)].
    - inversion G1 as [| |t1 t2 a0 n0 f E1 I| | | | | | | | |]; subst a' z' v. exists n0. split; [reflexivity|].
      assert (In (a0, n0, f) (gots t)) as K. { apply in_flat_map. exists (len t1). split; [apply in_seq; rewrite E1, length_app; lia|]. rewrite E1, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. exact I. }
      unfold reqs_ok in Ok. apply andb_prop in Ok as [O _]. rewrite forallb_forall in O. specialize (O _ (nth_error_In _ _ Y)). rewrite forallb_forall in O. exact (O _ K).
    - exists m. split; [reflexivity|]. rewrite forallb_forall in O. exact (O _ (nth_error_In _ _ Y)). } cbv beta iota zeta delta [apart] in O.
  apply andb_prop in O as [O O4]. apply andb_prop in O as [O O3]. apply andb_prop in O as [O1 O2]. rewrite negb_true_iff in O1, O2, O3, O4. split; [reflexivity|].
  split; [|split; [|split]].
  - intros [A B]. apply Nat.ltb_lt in A, B. rewrite A, B in O1. discriminate O1.
  - intros [[A B] C]. apply Nat.ltb_lt in A, B, C. rewrite A, B, C in O2. discriminate O2.
  - intros (-> & A & B). subst a'. apply Nat.ltb_lt in B. rewrite Nat.eqb_refl, B in O3. discriminate O3.
  - intros (A & B & C). subst a'. apply Nat.ltb_lt in B, C. rewrite Nat.eqb_refl, B, C in O4. discriminate O4.
Qed.
Theorem single_calm : ~ Desync F.
Proof.
  assert (Us : forall l p k, F (Used (l, p) k) -> l = false /\ k = 0). { intros l p k U. (apply base in U; [|reflexivity|discriminate]). inversion U as [| | | | | | | | | |i a z0 f s p0 I L|]; subst. rewrite Hf in I. destruct I as [[= <- <- <- <- <-]|[]]. auto. }
  assert (Mk : forall m q, F (Made_at m q) -> m = (false, 0) /\ q = (true, 0)). { intros m q U. (apply base in U; [|reflexivity|discriminate]). inversion U as [| | | | | | |g0 l s a n0 I K| | | |]; subst. rewrite Hg in I. destruct I as [[= <- <- <-]|[]]. rewrite Ha, Bk in K. injection K as <- <-. now rewrite Ha. }
  assert (As : forall k, F (Asked (true, 0) k) -> k = 0). { intros k A. (apply base in A; [|reflexivity|discriminate]). inversion A as [|i y Y At| | | | | | | | | |]; subst. unfold reqs_ok in Ok. apply andb_prop in Ok as [_ O]. destruct (begun t) as [|y0 ys]; [destruct k; discriminate Y|]. destruct k as [|k]; [first [reflexivity|lia]|]. cbn in Y. cbn [tl] in O. rewrite forallb_forall in O. specialize (O _ (nth_error_In _ _ Y)). apply Nat.ltb_lt in O. lia. }
  intros [D|[D|[D|D]]].
  - destruct D as [l a z1 e a' z' v P G M|l a z1 e a' z' v P G M1 M2|l a z1 e z' P G M|l a z1 z' v P G M|l a z1 z' P G M]; destruct l;
      try (destruct (one_req _ _ _ _ _ _ P G) as (Eo & O1 & O2 & O3 & O4); first [discriminate Eo|apply O1; lia|apply O2; lia|apply O3; auto; fail|apply O4; auto]);
      destruct (one_put _ _ _ P) as (-> & -> & N); destruct (one_got _ _ _ G) as [E1 E2]; try lia. now apply N.
  - destruct D as (l & a & z1 & e & p & q & k & k' & P & L & M & A & U & N). destruct (Us _ _ _ U) as [_ ->]. destruct (Mk _ _ M) as [_ ->]. exact (N (As _ A)).
  - destruct D as [m q k k' M A U N|l a z1 e p k P L M U|m r q q' q0 P M B N|m r q q' P M B|m r q P M].
    + destruct (Mk _ _ M) as [-> ->]. destruct (Us _ _ _ U) as [_ ->]. exact (N (As _ A)).
    + (apply base in M; [|reflexivity|discriminate]). inversion M as [| | | | | | | |g0 l0 s I K| | |]; subst. rewrite Hg in I. destruct I as [[= <- <- <-]|[]]. rewrite Ha, Bk in K. discriminate K.
    + (apply base in P; [|reflexivity|discriminate]). inversion P.
    + (apply base in P; [|reflexivity|discriminate]). inversion P.
    + (apply base in P; [|reflexivity|discriminate]). inversion P.
  - destruct D as (m & x & y & A & B & N). (apply base in A; [|reflexivity|discriminate]; apply base in B; [|reflexivity|discriminate]). inversion A as [| | | | | |g0 l s I| | | | |]; subst. inversion B as [| | | | | | | | | | |i a z0 f s0 I0 L]; subst. rewrite Hg in I. destruct I as [[= <- <- <-]|[]]. rewrite Hf in I0. destruct I0 as [I0|[]]. injection I0 as _ _ _ <- <-. now apply N.
Qed.
End Single.
Lemma deeds_only t d : deeds1 t d -> deeds1 t d \/ exists a m f, d = Got true a (a + m) f /\ forallb (fun y => apart y (a, m, f)) (begun t) = true.
Proof. now left. Qed.

Lemma octets_whole m u r k : resp_exec rstrict false 200 m u = Exec.Ok (r, k) [] -> Whole_for m u.
Proof. intros E. exists r, k. exact (octets_by _ _ _ _ E). Qed.
(** A proper part of a text that ends itself is whole for no method it is an answer to. *)
Lemma part_not m w y r k : RspOctets rstrict m (w ++ y) r k -> y <> [] -> ~ Whole_for m w.
Proof. intros U N (r' & k' & W). refine (none_whole m m w y r r' k _ U N _); left; eauto. Qed.
Ltac nums := first [reflexivity | apply Nat.leb_le; vm_compute; reflexivity | apply Nat.ltb_lt; vm_compute; reflexivity].

(** ** The header section for a HEAD *)
Lemma h8_whole : Whole_for s_HEAD (put_of head8s g8).
Proof. eapply octets_whole. vm_compute. reflexivity. Qed.
Theorem head8s_edge : Edge head8s.
Proof. exists g8, true, false, 0, true, false. split; [now left|]. split; [exact g8_framed|]. split; [vm_compute; now left|]. split; nums. Qed.
Theorem head8s_whole : Is_whole by_request head8s g8.
Proof. exists (mkQinst 0 head_q head_u 0). split; [reflexivity|]. exact h8_whole. Qed.
Theorem head8s_calm : ~ Desync (effective by_request (deeds1 head8s) head8s).
Proof.
  eapply (single_calm _ _ _ g8 z8); try exact (deeds_only _); try (vm_compute; reflexivity); [nums|exact g8_framed|]. intros (y & Y & N). injection Y as <-. exact (N h8_whole).
Qed.
Lemma t408c_text : RspOctets rstrict as_get t408c r408c CKeep.
Proof. pose proof r408c_wrote as W. inversion W; subst; [assumption|]. match goal with X : Wrote _ _ [] _ _ _ |- _ => inversion X end. Qed.
Theorem head8s_server : Desync (effective by_server (deeds1 head8s) head8s).
Proof.
  apply (edge_cut by_server _ _ (same_line1 _)); [vm_compute; tauto| |exact head8s_edge]. intros g I _. vm_compute in I. destruct I as [<-|[]]. exists as_get. split.
  - exists (firstn 5 head8), (XsAnswer 0 [g8] false), [XsWrite h8; XsShut; XcArrive h8; XcRead 0 r408h 0 z8 true MSend]. split; [reflexivity|]. split; [now left|vm_compute; reflexivity].
  - change (~ Whole_for as_get (put_of head8s g8)). apply (part_not _ _ smug_t r408c CKeep); [|vm_compute; discriminate]. replace (put_of head8s g8 ++ smug_t) with t408c by (vm_compute; reflexivity). exact t408c_text.
Qed.

(** ** A length, and less than that *)
Definition ends_all : krule := mkKrule (fun e q x r z ck => kr_read (kstd cl2) e q x r z ck \/ e = EFin /\ z = [] /\ ck = CClose) (kr_skip (kstd cl2)).
Definition gl : rules := mkRules strictly (std origin2) ends_all (sstd origin2) lstd.
Lemma gl_more : GWithin (ghf cl2 origin2) gl.
Proof. unfold GWithin, WWithin, QARead.Within, KWithin, SWithin, LWithin. repeat match goal with |- _ /\ _ => split end; intros; first [assumption|match goal with H : _ |- _ => exact (or_introl H) end]. Qed.
Definition stops (v : bytes) (r : response) : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [g5] false; XsWrite v; XsShut; XcArrive v; XcEnd EFin; XcRead 0 r 0 (len v) true MClosed].
Definition trunc := stops some_t some_r.
Definition head5_t : bytes := lines HFFlowEx.five.
Definition head5_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "5")] [] [].
Definition chop := stops head5_t head5_r.
Local Ltac plain5 := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|]]|].
Ltac stops_go v y r := let R := fresh "R" in
  assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here; unfold jfresh, cfresh, sfresh in R;
  step (XcStart 0 qa ga 0); [side|]; step (XcWrite ga); [side|]; step (XsArrive ga); [side|]; step (XsTake 0 (Took qa) 0 (len ga) Reading false); [side|];
  step (XsAnswer 0 [g5] false); [match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_answer c d k s _ hello_r hello _ _ _ _ _ _ _ _ _ _) end; yes|];
  step (XsWrite v); [plain5; [|exact (fin_same _ _ _ _)|exists y; vm_compute; reflexivity]; split; [exists y; vm_compute; reflexivity|auto]|];
  step XsShut; [plain5; [discriminate|exact (fin_same _ _ _ _)|exact I]|];
  step (XcArrive v); [side|];
  step (XcEnd EFin); [plain5; [split; [reflexivity|discriminate]| |exact I]; intros _ _; split; [left; reflexivity|vm_compute; reflexivity]|];
  match goal with X : XRun _ _ ?t ?b |- _ => apply (proj2 (reply_hf _ _ _ _)) in X; apply (reply_more _ _ _ _ _ _ gl_more) in X;
    let e := constr:(XcRead 0 r 0 (len v) true MClosed) in
    change (exists b', GRun gl cl2 origin2 (t ++ [e]) b'); exists (xapply e b); refine (GR_step _ _ _ _ _ _ _ X _) end;
  split; [|split; [apply begins_firstn'; vm_compute; reflexivity|reflexivity]];
  split; [split; vm_compute; reflexivity|]; split; [split; nums|]; split; [left; reflexivity|]; exists qa, [], CClose; split; [reflexivity|];
  split; [right; split; [reflexivity|split; [vm_compute; reflexivity|reflexivity]]|]; split; [vm_compute; reflexivity|reflexivity].
Theorem trunc_run : exists b, GRun gl cl2 origin2 trunc b.
Proof. unfold trunc, stops. stops_go some_t (B "lo") some_r. Qed.
Theorem chop_run : exists b, GRun gl cl2 origin2 chop b.
Proof. unfold chop, stops. stops_go head5_t (B "hello") head5_r. Qed.
Lemma stops_edge v r : gives_ (stops v r) = [(g5, true, false)] /\ files_ (stops v r) = [(0, 0, len v, true, false)] /\ (0 < len v < stop g5 -> Edge (stops v r)).
Proof.
  split; [reflexivity|]. split; [reflexivity|]. intros L. assert (E : wrote_ (stops v r) = len v) by (unfold wrote_, outs, stops; cbn; now rewrite app_nil_r).
  exists g5, true, false, 0, true, false. rewrite E. split; [now left|]. split; [exact g5_framed|]. split; [now left|exact L].
Qed.
Lemma stops_seen v y r : hello = v ++ y -> v <> [] -> y <> [] -> Desync (effective by_request (deeds1 (stops v r)) (stops v r)).
Proof.
  intros E Nv Ny. assert (W : wrote_ (stops v r) = len v) by (unfold wrote_, outs, stops; cbn; now rewrite app_nil_r).
  assert (L : 0 < len v < stop g5). { change (stop g5) with (len hello). rewrite E, length_app. destruct v; [now destruct Nv|]. destruct y; [now destruct Ny|]. cbn. lia. }
  apply (edge_cut by_request _ _ (same_line1 _)); [cbn; tauto| |exact (proj2 (proj2 (stops_edge v r)) L)]. intros g I _. cbn in I. destruct I as [<-|[]]. exists (mkQinst 0 qa ga 0). split; [reflexivity|].
  unfold put_of. rewrite W. change (ri_at g5) with 0. rewrite Nat.sub_0_r. change (ri_text g5) with hello. rewrite E, firstn_app, Nat.sub_diag, firstn_all, app_nil_r. apply (part_not _ _ y hello_r CKeep); [|exact Ny]. rewrite <- E. exact hello_text.
Qed.
Theorem trunc_seen : Desync (effective by_request (deeds1 trunc) trunc).
Proof. apply (stops_seen some_t (B "lo")); [vm_compute; reflexivity|vm_compute; discriminate|discriminate]. Qed.
Theorem chop_seen : Desync (effective by_request (deeds1 chop) chop).
Proof. apply (stops_seen head5_t (B "hello")); [vm_compute; reflexivity|vm_compute; discriminate|discriminate]. Qed.
Theorem trunc_frozen : Desync (deeds1 trunc).
Proof. apply (edge_frozen _ _ (same_line1 _)). apply (proj2 (proj2 (stops_edge some_t some_r))). split; nums. Qed.
Theorem chop_frozen : Desync (deeds1 chop).
Proof. apply (edge_frozen _ _ (same_line1 _)). apply (proj2 (proj2 (stops_edge head5_t head5_r))). split; nums. Qed.
(** The end is where the writing stopped, whatever it is. *)
Theorem trunc_missed : ~ Desync (effective by_sent (deeds1 trunc) trunc).
Proof. eapply (single_calm _ _ _ g5 (len some_t)); try exact (deeds_only _); try (vm_compute; reflexivity); [nums|exact g5_framed|]. intros []. Qed.
Lemma head5_whole : Whole_for s_HEAD (put_of chop g5).
Proof. eapply octets_whole. vm_compute. reflexivity. Qed.
Theorem chop_missed : ~ Desync (effective by_any (deeds1 chop) chop).
Proof. eapply (single_calm _ _ _ g5 (len head5_t)); try exact (deeds_only _); try (vm_compute; reflexivity); [nums|exact g5_framed|]. intros N. apply N. exists s_HEAD. exact head5_whole. Qed.

(** ** A promise until the server shuts *)
Definition promised (t : list xev) (d : deed bool) : Prop := effective by_request (deeds1 t) t d \/ ~ In XsShut t /\ deeds1 t d.
Definition head8r : list xev := firstn 6 head8 ++ [XsWrite h8; XcArrive h8; XcRead 0 r408h 0 z8 true MSend].
Definition head8o : list xev := head8r ++ [XsShut].
Local Ltac plain8 := split; [|split; [vm_compute; reflexivity|]]; [split; [|split; [apply begins_firstn'; vm_compute; reflexivity|apply fin_same]]|]; cbn [server_ev KOccurs SOccurs xfacts fst snd].
Theorem head8o_run : exists b, XRun cl_should origin_late head8o b.
Proof.
  pose proof head8_xrun as X0. rewrite <- (firstn_skipn 6 head8) in X0. destruct (xrun_split _ _ _ _ _ X0) as (b0 & R & _). clear X0.
  pose proof (xrun_state _ _ _ _ R) as E. vm_compute in E. subst b0. unfold head8o, head8r.
  step (XsWrite h8). { plain8; [split; [|now left]|]; exists smug_t; vm_compute; reflexivity. }
  step (XcArrive h8). { plain8; [|exact I]. split; [reflexivity|discriminate]. }
  step (XcRead 0 r408h 0 z8 true MSend).
  { plain8.
    - split; [now left|]. exists head_q, [gq], CKeep. split; [reflexivity|]. split; [apply CS_read; apply (resp_exec_sound rlenient false 200); vm_compute; reflexivity|]. split; vm_compute; reflexivity.
    - split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; lia|]. exists head_q, [gq]. split; vm_compute; reflexivity. }
  step XsShut. { plain8; [vm_compute; discriminate|exact I]. }
  match goal with R : XRun _ _ ?t ?b |- XRun _ _ ?t' _ => idtac | R : XRun _ _ _ ?b |- _ => exists b; rewrite <- ?app_assoc in R; exact R end.
Qed.
Theorem head8o_calm : ~ Desync (effective by_request (deeds1 head8o) head8o).
Proof.
  eapply (single_calm _ _ _ g8 z8); try exact (deeds_only _); try (vm_compute; reflexivity); [nums|exact g8_framed|]. intros (y & Y & N). injection Y as <-. exact (N h8_whole).
Qed.
Lemma head8r_edge : Edge head8r.
Proof. exists g8, true, false, 0, true, false. split; [now left|]. split; [exact g8_framed|]. split; [vm_compute; now left|]. split; nums. Qed.
Theorem promise_withdrawn : exists c d t t' b, XRun c d (t ++ t') b /\ Desync (promised t) /\ ~ Desync (promised (t ++ t')).
Proof.
  destruct head8o_run as (b & R). exists cl_should, origin_late, head8r, [XsShut], b. split; [exact R|]. split.
  - refine (desync_more _ _ _ (edge_frozen _ _ (same_line1 _) head8r_edge)). intros d H. right. split; [|exact H]. intros I. vm_compute in I. repeat (destruct I as [I|I]; [discriminate I|]). exact I.
  - intros D. apply head8o_calm. refine (desync_more _ _ _ D). intros d [H|(N & _)]; [exact H|]. destruct N. apply in_or_app. right. now left.
Qed.

(** ** The executions of before *)
Definition written_out (t : list xev) : bool := forallb (fun g => stop g <=? wrote_ t) (gens t) && forallb (fun x => let '(_, _, z, _, _) := x in z <=? wrote_ t) (files_ t).
Lemma written_same J t : written_out t = true -> (Desync (deeds1 t) <-> Desync (effective J (deeds1 t) t)).
Proof.
  intros H. apply andb_prop in H as [A B]. rewrite forallb_forall in A, B. apply (finished_same J _ _ (same_line1 _)).
  - intros i a z f s I. apply Nat.leb_le. exact (B _ I).
  - intros g I _. apply Nat.leb_le. exact (A _ I).
Qed.
Theorem older_same J : Forall (fun t => Desync (deeds1 t) <-> Desync (effective J (deeds1 t) t)) [head8; head8c; head8w; head8k; head9; stray_; idle2_; late_; closed_; pipe_; zero_; coded_].
Proof. repeat (apply Forall_cons; [apply written_same; vm_compute; reflexivity|]). apply Forall_nil. Qed.
