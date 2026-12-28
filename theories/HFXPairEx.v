(** * HF-X-II: executions of an intermediary (file HFXPairEx)

    One client sends two requests in a row, for /a and for /b.  The
    intermediary sends each of them on a connection of its own, and reads
    a 200 on each.  It copies every message as it is ([copier]); the only
    thing left open is which response it takes for the first request.

    - [paired], [crossed]: both choices are executions, and in both the
      client reads a whole response and records it under its request 0.
      In the first that response was generated for request 0; in the
      second, for request 1.  All three relations of [HFXHops] hold in
      both; what differs is what they are about;
    - [same_wire]: the two executions are the same on every connection,
      octet for octet and step for step.  So who a response was made for
      is not to be had from the connections, and an execution that did not
      record the act of taking it could not tell the two apart;
    - [wire_blind]: the two together: with the connections the same,
      [HFXHops.Paired] holds in the first and not in the second; so
      ([no_wire_test]) no property of the connections is equivalent to it;
    - [head_first]: HF's own execution [HFInterleaveEx.expect_relay], in
      which the request goes on when only its header section is there: its
      history says that it was made of that header section;
    - [broken_off]: a response of which the header section was taken in
      hand is never read whole, as the connection is lost; the client gets
      a 502 in its place, and the record says so. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFFlowEx HFExpectConnEx HFInterleave HFInterleaveEx HFXRun HFXInst HFXProxy HFXHops HFXLink.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".

(** ** Steps, for a request without content and a response read whole *)
Definition get_t (p : String.string) : request := mkRequest (B "GET") (B p) (1, 1) [(B "Host", B "a")] [] [].
Lemma begins_firstn' (a b : bytes) : firstn (length a) b = a -> Begins a b.
Proof. intros E. exists (skipn (length a) b). rewrite <- E at 1. symmetry. apply firstn_skipn. Qed.

Lemma begins_self (a z : bytes) : Begins a (a ++ z). Proof. exists z. reflexivity. Qed.

(** A request is good if it serializes and says nothing on persistence. *)
Definition Fine (q : request) : Prop := ReqOctets strict (ser q) q false.
Lemma fine q : ser_ok q = true -> persistent 1 (req_fields q) = true -> Fine q.
Proof. intros O P. split; [destruct q as [[|? ?] ? ? ? ? ?]; [vm_compute in O; discriminate O|discriminate]|]. intros z. pose proof (ser_roundtrip q z O) as H. rewrite P in H. exact H. Qed.

Section Steps.
Variables (c : ccfg) (d : scfg).
Implicit Types (k : cconn) (s : sconn).
Lemma x_start k s q : c_mode k = MSend -> c_left k = [] -> c_end k = EOpen -> Fine q -> c_persist c = true -> (c_wait k = [] -> c_in k = []) -> Begins (c_all k) (s_out s) ->
  XStep c d (k, s) (XcStart (length (c_sent k)) q (ser q) (length (c_out k))) (xapply (XcStart (length (c_sent k)) q (ser q) (length (c_out k))) (k, s)).
Proof.
  intros M L E V P J Bg. split; [|split; [reflexivity|cbn; eauto 6]]. split; [|split; [exact Bg|exact (fin_same _ _ _ _)]].
  cbn. do 3 (split; [assumption|]). split; [eauto|]. split; [unfold SaysAlways; rewrite P; discriminate|exact J].
Qed.
Lemma x_write k s v u : reads k -> c_left k = v ++ u -> Begins (c_all k) (s_out s) -> XStep c d (k, s) (XcWrite v) (xapply (XcWrite v) (k, s)).
Proof. intros Rd L Bg. split; [|split; [reflexivity|cbn; eauto]]. split; [cbn; eauto|]. split; [exact Bg|exact (fin_same _ _ _ _)]. Qed.
Lemma x_arrive k s y : c_end k = EOpen -> c_mode k <> MClosed -> Begins (c_all k ++ y) (s_out s) -> XStep c d (k, s) (XcArrive y) (xapply (XcArrive y) (k, s)).
Proof. intros E M Bg. split; [|split; [reflexivity|exact I]]. split; [cbn; auto|]. split; [exact Bg|]. cbn. rewrite E. apply fin_same. Qed.
Lemma x_read k s q os r u z : reads k -> c_wait k = q :: os -> c_in k = u ++ z -> u <> [] -> length (c_in k) <= length (c_all k) -> is_final q r = true ->
  (forall z, ClientSays (c_role c) (c_end k) (req_method q) (u ++ z) (CRead r z CKeep)) -> Begins (c_all k) (s_out s) ->
  let e := XcRead (c_owner k) r (kpos k) (kpos k + length u) true (after_final q (c_mode k)) in XStep c d (k, s) e (xapply e (k, s)).
Proof.
  intros Rd W I Nu L F Cs Bg e. assert (E : skipn (kpos k + length u - kpos k) (c_in k) = z) by (rewrite I; replace (kpos k + length u - kpos k) with (length u) by lia; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  split; [|split; [reflexivity|]].
  - split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. split; [exact Rd|]. exists q, os, CKeep. rewrite E, I. auto.
  - cbn. split; [reflexivity|]. split; [reflexivity|]. split; [|eauto]. unfold kpos. rewrite I, length_app in *. destruct u; [congruence|cbn [length] in *; lia].
Qed.
Lemma x_sarrive k s y : s_end s = EOpen -> s_write s <> WGone -> Begins (s_all s ++ y) (c_out k) -> XStep c d (k, s) (XsArrive y) (xapply (XsArrive y) (k, s)).
Proof. intros E M Bg. split; [|split; [reflexivity|exact I]]. split; [cbn; auto|]. split; [exact Bg|]. cbn. rewrite E. apply fin_same. Qed.
Lemma x_take k s q z : s_write s = WOpen -> s_mode s = Reading -> s_in s = ser q ++ z -> Fine q -> ReqPersists (k_proxy d) q -> length (s_in s) <= length (s_all s) -> Begins (s_all s) (c_out k) ->
  let e := XsTake (length (s_log s)) (Took q) (spos s) (spos s + length (ser q)) Reading false in XStep c d (k, s) e (xapply e (k, s)).
Proof.
  intros W M I V P L Bg e. assert (E : skipn (spos s + length (ser q) - spos s) (s_in s) = z) by (rewrite I; replace (spos s + length (ser q) - spos s) with (length (ser q)) by lia; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  split; [|split; [reflexivity|]].
  - split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. split; [exact W|]. rewrite E, M, I. split.
    + apply (R1_take _ _ _ q z false Reading _ (proj2 (octets_strict lenient_req _ _ _ V) z)). right. split; [reflexivity|split; [reflexivity|exact P]].
    + apply E_took; [intros N; destruct (N P)|discriminate].
  - cbn. split; [reflexivity|]. split; [reflexivity|]. unfold spos. rewrite I, length_app in *. lia.
Qed.
Lemma x_answer k s q r u : s_write s = WOpen -> s_left s = [] -> s_pre s = [] -> s_due s = false -> k_persist d = true -> nth_error (s_log s) (s_done s) = Some (Took q) ->
  RspOctets rstrict (req_method q) u r CKeep -> interim (rsp_status r) = false -> rsp_status r <> 101 -> Begins (s_all s) (c_out k) ->
  let e := XsAnswer (s_done s) [mkRinst (s_done s) 0 r u (length (s_out s))] false in XStep c d (k, s) e (xapply e (k, s)).
Proof.
  intros W L P Du Pe N U F N1 Bg e. split; [|split; [reflexivity|]].
  - split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. rewrite P. cbn. rewrite app_nil_r. split; [exact W|]. split; [exact L|]. exists (Took q), CKeep. split; [exact N|].
    split; [exists false; apply W_final; [exact U|exact F|intros X; destruct (N1 X)]|]. split; [discriminate|]. split; [discriminate|]. split; [rewrite Du; discriminate|].
    split; [intros _ X; discriminate X|]. split; [unfold SaysAlways; rewrite Pe; discriminate|discriminate].
  - cbn. unfold Answers. rewrite P. split; [exact L|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took q). split; [exact N|]. exact (Cut_cons _ _ _ _ _ _ U (Cut_nil _)).
Qed.
Lemma x_swrite k s v u : s_left s = v ++ u -> s_write s = WOpen -> Begins (s_all s) (c_out k) -> XStep c d (k, s) (XsWrite v) (xapply (XsWrite v) (k, s)).
Proof. intros L W Bg. split; [|split; [reflexivity|cbn; eauto]]. split; [cbn; eauto|]. split; [exact Bg|exact (fin_same _ _ _ _)]. Qed.
Lemma x_end k s : c_end k = EOpen -> Begins (c_all k) (s_out s) -> XStep c d (k, s) (XcEnd ELost) (xapply (XcEnd ELost) (k, s)).
Proof. intros E Bg. split; [|split; [reflexivity|exact I]]. split; [split; [exact E|discriminate]|]. split; [exact Bg|]. intros _ X. discriminate X. Qed.
Lemma x_close k s : Begins (c_all k) (s_out s) -> XStep c d (k, s) XcClose (xapply XcClose (k, s)).
Proof. intros Bg. split; [|split; [reflexivity|exact I]]. split; [exact I|]. split; [exact Bg|exact (fin_same _ _ _ _)]. Qed.
End Steps.

(** ** Both choices *)
Definition qa := get_t "/a". Definition qb := get_t "/b".
Definition ga := ser qa. Definition gb := ser qb.
Lemma fine_a : Fine qa. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma fine_b : Fine qb. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma text_whole t r : resp_exec rstrict false 200 (B "GET") t = Ok (r, CKeep) [] -> RspOctets rstrict (B "GET") t r CKeep.
Proof.
  intros E. pose proof (resp_exec_sound rstrict false 200 (B "GET") t r [] CKeep E) as R.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (u & E' & W). rewrite app_nil_r in E'. subst u. exact W.
Qed.
Lemma ok3_text : RspOctets rstrict (B "GET") ok3 ok3_r CKeep.
Proof. apply text_whole; vm_compute; reflexivity. Qed.
Lemma ok3_reads ro z : ClientSays ro EOpen (B "GET") (ok3 ++ z) (CRead ok3_r z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (ok3_text false) z)). Qed.

Definition cx : ccfg := mkCcfg RoleProxy true Should.
Local Abbreviation F := (h1_front cl2 px).
(** Every message goes on as it is, and it has none of its own. *)
Definition copier : program F := mkProgram F (fun v q => v = Whole q) (fun _ => False) (fun h x => exists n, h_view h = Read n (ri_rsp x)) (fun _ _ => False) (fun _ => False).
Definition ha := mkHand 0 0 0 qa (Read 0 ok3_r). Definition hb := mkHand 1 0 0 qb (Read 0 ok3_r).
Definition x0 := mkRinst 0 0 ok3_r ok3 0.

(** One exchange upstream, up to the response read. *)
Definition asks (c : nat) (q : request) (src : nat) : list (pev F) :=
  [@PSend F c (XcStart 0 q (ser q) 0) (Some src); @PUp F c (XcWrite (ser q)); @PUp F c (XsArrive (ser q)); @PUp F c (XsTake 0 (Took q) 0 (length (ser q)) Reading false);
   @PUp F c (XsAnswer 0 [x0] false); @PUp F c (XsWrite ok3); @PUp F c (XcArrive ok3); @PUp F c (XcRead 0 ok3_r 0 (length ok3) true MSend)].
Definition before : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XcStart 1 qb gb (length ga)); @PDown F (XcWrite gb); @PDown F (XsArrive (ga ++ gb));
   @PDown F (XsTake 0 (Took qa) 0 (length ga) Reading false); @PDown F (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false);
   @PHold F 0 (Whole qa); @PHold F 1 (Whole qb); @POpen F; @POpen F] ++ asks 0 qa 0 ++ asks 1 qb 1 ++ [@PPick F ha; @PPick F hb].
(** The response in hand [n] goes to the client's first request. *)
Definition tale (n : nat) : list (pev F) := before ++ [@PGive F (XsAnswer 0 [x0] false) [OfHand n]; @PDown F (XsWrite ok3); @PDown F (XcArrive ok3); @PDown F (XcRead 0 ok3_r 0 (length ok3) true MSend)].

(** The other responses. *)
Definition t502 : bytes := lines [B "HTTP/1.1 502 Bad Gateway"; B "Content-Length: 0"; []].
Definition r502 : response := mkResponse (1, 1) 502 (B "Bad Gateway") [(B "Content-Length", B "0")] [] [].
Definition hello : bytes := lines five ++ B "hello".
Definition hello_r : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "5")] (B "hello") [].
Lemma t502_text : RspOctets rstrict (B "GET") t502 r502 CKeep.
Proof. apply text_whole; vm_compute; reflexivity. Qed.
Lemma t502_reads ro z : ClientSays ro EOpen (B "GET") (t502 ++ z) (CRead r502 z CKeep).
Proof. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (t502_text false) z)). Qed.
Lemma hello_text : RspOctets rstrict (B "GET") hello hello_r CKeep.
Proof. apply text_whole; vm_compute; reflexivity. Qed.
Ltac text_read r := match r with ok3_r => constr:(ok3) | r502 => constr:(t502) end.

(** What is left to check at each step is a comparison of octets. *)
Ltac yes := first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact fine_b | exact ok3_text | exact t502_text | exact hello_text | intros z; exact (ok3_reads _ z) | intros z; exact (t502_reads _ z)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac ev X c d b e := let b' := eval vm_compute in (xapply e b) in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _)
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _)
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _)
    | XcRead _ ?r _ _ _ _ => let q := eval cbn [hd c_wait] in (hd qa (c_wait k)) in let u := text_read r in refine (x_read c d k s q _ r u [] _ _ _ _ _ _ _ _)
    | XsArrive ?y => refine (x_sarrive c d k s y _ _ _)
    | XsTake _ (Took ?q) _ _ _ _ => refine (x_take c d k s q _ _ _ _ _ _ _ _)
    | XcEnd _ => refine (x_end c d k s _ _)
    | XcClose => refine (x_close c d k s _)
    | XsAnswer _ [?g] _ => refine (x_answer c d k s _ (ri_rsp g) (ri_text g) _ _ _ _ _ _ _ _ _ _)
    | XsWrite ?v => refine (x_swrite c d k s v _ _ _ _)
    end end; yes|].
Ltac down e := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let X := fresh "X" in ev X cl2 px b e; match type of X with XStep _ _ _ _ ?b' =>
  let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_down F G c d t b u e b' X eq_refl)) as R'; clear R X end end.
Ltac upst n e := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in ev X cx origin2 b0 e; match type of X with XStep _ _ _ _ ?b' =>
    let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_up F G c d t b l b0 e b' m X eq_refl)) as R'; clear R X; cbn [app length] in R' end end end.
Ltac sendst n e x src := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let l := eval cbn [firstn] in (firstn n u) in
  match eval cbn [skipn] in (skipn n u) with ?b0 :: ?m => let X := fresh "X" in ev X cx origin2 b0 e; match type of X with XStep _ _ _ _ ?b' =>
    let Y := fresh "Y" in assert (Y : MadeOf G t src (qi_req x)) by (eexists _, _; split; [vm_compute; reflexivity|reflexivity]);
    let R' := fresh "R" in pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_send F G c d t b l b0 e b' m x src X eq_refl Y)) as R'; clear R X Y; cbn [app length] in R' end end end.
Ltac hold i v := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  pose proof (PR_step F G c d jfresh _ _ _ _ R (PS_hold F G c d t b u i v ltac:(vm_compute; reflexivity))) as R'; clear R end.
Ltac openst := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  let j := eval cbv in jfresh in let u' := eval cbn [app] in (u ++ [j]) in
  assert (R' : PRun G c d jfresh (t ++ [@POpen F]) (mkPst (F := F) b u')) by exact (PR_step F G c d jfresh _ _ _ _ R (PS_open F G c d t b u)); clear R end.
Ltac asked n q src := sendst n (XcStart 0 q (ser q) 0) (mkQinst 0 q (ser q) 0) (Some src); upst n (XcWrite (ser q)); upst n (XsArrive (ser q)); upst n (XsTake 0 (Took q) 0 (length (ser q)) Reading false);
   upst n (XsAnswer 0 [x0] false); upst n (XsWrite ok3); upst n (XcArrive ok3); upst n (XcRead 0 ok3_r 0 (length ok3) true MSend).
Ltac start G := let j := eval cbv in jfresh in assert (R : PRun G cx origin2 jfresh [] (mkPst (F := F) j [])) by exact (PR_here F G cx origin2 jfresh).
Ltac pick h := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let R' := fresh "R" in
  assert (R' : PRun G c d jfresh (t ++ [@PPick F h]) (mkPst (F := F) b u)) by (refine (PR_step F G c d jfresh _ _ _ _ R (PS_pick F G c d t b u h _));
    eexists _, _; split; [reflexivity|]; split; [reflexivity|]; exists (length ok3), true; vm_compute; reflexivity); clear R end.
Ltac give e srcs := match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => let X := fresh "X" in ev X cl2 px b e; match type of X with XStep _ _ _ _ ?b' =>
  let R' := fresh "R" in assert (R' : PRun G c d jfresh (t ++ [@PGive F e srcs]) (mkPst (F := F) b' u)); [refine (PR_step F G c d jfresh _ _ _ _ R (PS_give F G c d t b u e b' srcs X _ _)); [discriminate|]|clear R X] end end.

Theorem tale_run n : n < 2 -> exists s, PRun copier cx origin2 jfresh (tale n) s.
Proof.
  intros L. start copier. down (XcStart 0 qa ga 0). down (XcWrite ga). down (XcStart 1 qb gb (length ga)). down (XcWrite gb). down (XsArrive (ga ++ gb)).
  down (XsTake 0 (Took qa) 0 (length ga) Reading false). down (XsTake 1 (Took qb) (length ga) (length ga + length gb) Reading false).
  hold 0 (Whole qa). hold 1 (Whole qb). openst. openst.
  asked constr:(0) qa constr:(0). asked constr:(1) qb constr:(1). pick ha. pick hb.
  give (XsAnswer 0 [x0] false) [OfHand n].
  { constructor; [|constructor]. destruct n as [|[|n]]; [exists ha|exists hb|lia]; (split; [vm_compute; reflexivity|exists 0; reflexivity]). }
  down (XsWrite ok3). down (XcArrive ok3). down (XcRead 0 ok3_r 0 (length ok3) true MSend). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.

(** What the relations say of it: the response in hand [n] was generated
    for the only request of connection [n], which was made of the client's
    request [n]; and it was delivered as the answer to request 0. *)
Theorem tale_facts n : n < 2 -> GeneratedFor cl2 px (tale n) n x0 0 /\ SentFor cl2 px (tale n) n n 0 /\ SelectedByProxy cl2 px (tale n) n x0 x0 /\ DeliveredAs cl2 px (tale n) x0 0.
Proof.
  intros L. assert (E : n = 0 \/ n = 1) by lia. split; [|split; [|split]].
  - destruct E as [-> | ->]; (split; [left; vm_compute; reflexivity|reflexivity]).
  - destruct E as [-> | ->]; [exists (mkSending 0 (mkQinst 0 qa ga 0) (Some 0)), 0, (Whole qa)|exists (mkSending 1 (mkQinst 0 qb gb 0) (Some 1)), 1, (Whole qb)];
      (split; [vm_compute; auto|]); repeat (split; [reflexivity|]); vm_compute; reflexivity.
  - exists n. destruct E as [-> | ->]; [exists ha|exists hb]; (split; [left; vm_compute; reflexivity|]); repeat (split; [reflexivity|]); reflexivity.
  - exists (mkReading 0 ok3_r 0 (length ok3) true). destruct E as [-> | ->]; (split; [left; vm_compute; reflexivity|split; reflexivity]).
Qed.
Corollary paired : exists t s, PRun copier cx origin2 jfresh t s /\ exists c g x i, GeneratedFor cl2 px t c g 0 /\ SentFor cl2 px t i c 0 /\ SelectedByProxy cl2 px t c g x /\ DeliveredAs cl2 px t x i.
Proof. destruct (tale_run 0 ltac:(lia)) as (s & R). destruct (tale_facts 0 ltac:(lia)) as (A & B & C & D). exists (tale 0), s. split; [exact R|]. exists 0, x0, x0, 0. auto. Qed.
Corollary crossed : exists t s, PRun copier cx origin2 jfresh t s /\ exists c g x i i', GeneratedFor cl2 px t c g 0 /\ SentFor cl2 px t i c 0 /\ SelectedByProxy cl2 px t c g x /\ DeliveredAs cl2 px t x i' /\
  ~ SentFor cl2 px t i' c 0 /\ i <> i' /\ nth_error (begun (down_ev t)) i = Some (mkQinst 1 qb gb (length ga)) /\ nth_error (begun (down_ev t)) i' = Some (mkQinst 0 qa ga 0).
Proof.
  destruct (tale_run 1 ltac:(lia)) as (s & R). destruct (tale_facts 1 ltac:(lia)) as (A & B & C & D). exists (tale 1), s. split; [exact R|]. exists 1, x0, x0, 1, 0.
  do 4 (split; [assumption|]). split; [intros B'; discriminate (sent_once _ _ _ _ _ _ _ _ _ _ _ R B B')|]. split; [discriminate|]. split; vm_compute; reflexivity.
Qed.
Theorem same_wire : conns (tale 0) = conns (tale 1) /\ tale 0 <> tale 1.
Proof. split; [reflexivity|]. intros E. apply (f_equal gives) in E. vm_compute in E. discriminate E. Qed.

Lemma tale_paired : Paired cl2 px (tale 0).
Proof.
  intros c g j x i [Ig <-] (k & h & Ix & Nk & <- & _) (y & Iy & _ & <-).
  assert (Eg : gives (tale 0) = [(x0, OfHand 0)]) by (vm_compute; reflexivity). rewrite Eg in Ix. destruct Ix as [Ix|[]]. injection Ix as <- <-.
  assert (Ek : nth_error (picks (tale 0)) 0 = Some ha) by (vm_compute; reflexivity). rewrite Ek in Nk. injection Nk as <-. cbn [h_conn ha] in *.
  assert (Eu : gens (up_ev 0 (tale 0)) = [x0]) by (vm_compute; reflexivity). rewrite Eu in Ig. destruct Ig as [<-|[]].
  assert (Er : reads_in (down_ev (tale 0)) = [mkReading 0 ok3_r 0 (length ok3) true]) by (vm_compute; reflexivity). rewrite Er in Iy. destruct Iy as [<-|[]].
  exact (proj1 (proj2 (tale_facts 0 ltac:(lia)))).
Qed.
Lemma tale_unpaired : ~ Paired cl2 px (tale 1).
Proof.
  intros P. destruct (tale_run 1 ltac:(lia)) as (s & R). destruct (tale_facts 1 ltac:(lia)) as (A & B & C & D).
  discriminate (sent_once _ _ _ _ _ _ _ _ _ _ _ R B (P _ _ _ _ _ A C D)).
Qed.
(** Two executions of one intermediary, the same on every connection: in
    one every response goes to the request it was made for, in the other
    not. *)
Theorem wire_blind : exists t t' s s', PRun copier cx origin2 jfresh t s /\ PRun copier cx origin2 jfresh t' s' /\ conns t = conns t' /\ Paired cl2 px t /\ ~ Paired cl2 px t'.
Proof.
  destruct (tale_run 0 ltac:(lia)) as (s & R), (tale_run 1 ltac:(lia)) as (s' & R'). exists (tale 0), (tale 1), s, s'.
  split; [exact R|]. split; [exact R'|]. split; [reflexivity|]. split; [exact tale_paired|exact tale_unpaired].
Qed.
(** So nothing that is said of the connections alone decides it. *)
Corollary no_wire_test : ~ exists f : list (cev F) -> Prop, forall t s, PRun copier cx origin2 jfresh t s -> (f (conns t) <-> Paired cl2 px t).
Proof. intros (f & H). destruct wire_blind as (t & t' & s & s' & R & R' & E & P & N). apply N, (H _ _ R'). rewrite <- E. apply (H _ _ R), P. Qed.


(** ** On the header section alone *)
Theorem head_first : exists t q y k, PRun (link_program pair_cfg) (cli (up pair_cfg)) (srv (up pair_cfg)) jfresh t
    (mkPst (F := h1_front (cli (down pair_cfg)) (srv (down pair_cfg))) (reader HFInterleaveEx.front, writer HFInterleaveEx.front) [(reader back, writer back)]) /\
  In y (sends t) /\ sd_src y = Some k /\ nth_error (holds t) k = Some (0, Headed q) /\ takes (down_ev t) = [].
Proof.
  destruct expect_relay as (R & L & _). destruct (interleave_history _ _ _ R) as (t & Rt & [_ L2]).
  assert (Tk : takes (down_ev t) = []).
  { destruct (takes_log _ _ _ _ _ (h1_down _ _ _ _ _ _ _ Rt)) as (E & _). rewrite L in E. destruct (takes (down_ev t)); [reflexivity|discriminate E]. }
  pose proof (begun_nth _ _ _ _ _ 0 _ (proj1 (up_proj _ _ _ _ _ _ _ Rt) 0 _ eq_refl) eq_refl) as (x & Nx & En & _). rewrite <- (sends_begun _ _ _ _ _ _ _ 0 Rt), nth_error_map in Nx.
  destruct (nth_error (filter _ (sends t)) 0) as [y|] eqn:Ny; [|discriminate Nx]. injection Nx as <-. apply nth_error_In, filter_In in Ny as [Iy _].
  destruct (L2 _ Iy) as (k & v & Es & Nk). cbn in Nk. rewrite En in Nk. destruct v as [q|q]; [exists t, q, y, k; auto|exfalso].
  destruct (hold_cause _ _ _ _ _ _ _ _ _ _ Rt Nk) as (t1 & t2 & [[k1 v1] ups1] & -> & _ & R1 & Sh). cbn in Sh.
  destruct (takes_log _ _ _ _ _ (h1_down _ _ _ _ _ _ _ R1)) as (E & _).
  assert (Z : takes (down_ev t1) = []). { unfold down_ev, takes in *. rewrite !flat_map_app in Tk. exact (proj1 (app_eq_nil _ _ Tk)). }
  rewrite Z in E. cbn in E. rewrite <- E in Sh. discriminate Sh.
Qed.

(** ** Broken off *)
Definition got : bytes := lines five ++ B "hel".
Definition y0 := mkRinst 0 0 hello_r hello 0. Definition w0 := mkRinst 0 0 r502 t502 0.
Definition hc := mkHand 0 0 0 qa (Arriving five_head).
(** It gives a 502 in the place of a response that it has only begun to
    read, and copies the requests. *)
Definition patcher : program F := mkProgram F (fun v q => v = Whole q) (fun _ => False) (fun _ _ => False) (fun h x => (exists hd, h_view h = Arriving hd) /\ ri_rsp x = r502) (fun _ => False).
Definition lost : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XsArrive ga); @PDown F (XsTake 0 (Took qa) 0 (length ga) Reading false); @PHold F 0 (Whole qa); @POpen F;
   @PSend F 0 (XcStart 0 qa ga 0) (Some 0); @PUp F 0 (XcWrite ga); @PUp F 0 (XsArrive ga); @PUp F 0 (XsTake 0 (Took qa) 0 (length ga) Reading false);
   @PUp F 0 (XsAnswer 0 [y0] false); @PUp F 0 (XsWrite got); @PUp F 0 (XcArrive got); @PPick F hc; @PUp F 0 (XcEnd ELost); @PUp F 0 XcClose].
Definition instead : list (pev F) :=
  [@PGive F (XsAnswer 0 [w0] false) [InPlace 0]; @PDown F (XsWrite t502); @PDown F (XcArrive t502); @PDown F (XcRead 0 r502 0 (length t502) true MSend)].
Lemma lost_run : exists s, PRun patcher cx origin2 jfresh lost s /\ (exists b, nth_error (p_up s) 0 = Some b /\ c_mode (fst b) = MClosed) /\ exists s', PRun patcher cx origin2 jfresh (lost ++ instead) s'.
Proof.
  start patcher. down (XcStart 0 qa ga 0). down (XcWrite ga). down (XsArrive ga). down (XsTake 0 (Took qa) 0 (length ga) Reading false). hold 0 (Whole qa). openst.
  sendst constr:(0) (XcStart 0 qa ga 0) (mkQinst 0 qa ga 0) (Some 0). upst constr:(0) (XcWrite ga). upst constr:(0) (XsArrive ga). upst constr:(0) (XsTake 0 (Took qa) 0 (length ga) Reading false).
  upst constr:(0) (XsAnswer 0 [y0] false). upst constr:(0) (XsWrite got). upst constr:(0) (XcArrive got).
  match goal with R : PRun ?G ?c ?d _ ?t (mkPst ?b ?u) |- _ => assert (R' : PRun G c d jfresh (t ++ [@PPick F hc]) (mkPst (F := F) b u)) end.
  { refine (PR_step F _ _ _ jfresh _ _ _ _ ltac:(eassumption) (PS_pick F _ _ _ _ _ _ hc _)). eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [left; reflexivity|]. split; [discriminate|]. do 2 (split; [vm_compute; reflexivity|]).
    exact (rsp_part_less _ _ _ [] _ (proj1 (HFFlowEx.broken_off RoleUA EOpen))). }
  match goal with R' : PRun _ _ _ _ (_ ++ [PPick _]) _, R : _ |- _ => clear R end.
  upst constr:(0) (XcEnd ELost). upst constr:(0) XcClose.
  match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; split; [exact R|]; split; [eexists; split; reflexivity|] end.
  give (XsAnswer 0 [w0] false) [InPlace 0].
  { constructor; [|constructor]. exists hc. split; [vm_compute; reflexivity|]. split; [exists five_head; reflexivity|reflexivity]. }
  down (XsWrite t502). down (XcArrive t502). down (XcRead 0 r502 0 (length t502) true MSend). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.
Theorem broken_off : (exists s, PRun patcher cx origin2 jfresh (lost ++ instead) s) /\ picks lost = [hc] /\ GeneratedFor cl2 px lost 0 y0 0 /\ h_at hc = ri_at y0 /\
  gives (lost ++ instead) = [(w0, InPlace 0)] /\ DeliveredAs cl2 px (lost ++ instead) w0 0 /\
  forall t s, PRun patcher cx origin2 jfresh (lost ++ t) s -> Unfinished F (lost ++ t) hc /\ Unanswered F (lost ++ t) 0 0.
Proof.
  destruct lost_run as (s & R & (b & Nb & M) & s' & R'). split; [eauto|]. split; [vm_compute; reflexivity|]. split; [split; [left; vm_compute; reflexivity|reflexivity]|].
  split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [exists (mkReading 0 r502 0 (length t502) true); split; [left; vm_compute; reflexivity|split; reflexivity]|].
  assert (O : UpOver F cx origin2 lost 0) by (exists b; split; [exact (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ Nb)|left; exact M]).
  assert (Z : reads_in (up_ev 0 lost) = []) by (vm_compute; reflexivity).
  intros t s1 R1. split; [refine (cut_off F patcher cx origin2 jfresh lost t s1 hc O _ R1); intros y I; cbn [h_conn hc] in I; rewrite Z in I; destruct I|refine (never_answered F patcher cx origin2 jfresh lost t s1 0 0 O _ R1); intros y I; rewrite Z in I; destruct I].
Qed.
