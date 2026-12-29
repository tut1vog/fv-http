(** * SD-2.0-X-A: past mechanisms with an execution, octets and all

    For each mechanism of [TRHistMech] an execution of HF-X, with the rule
    for reading that the sources describe in the place of HF's.  Every
    message sent is in order.  The rules are abstract, of no
    implementation, and nothing is said of what harm is done.

    - [unread_run] (PH-05, 18, 32), [pause_run] (PH-08, 33), [coding_run]
      (PH-02 by F-202 and F-203), [radix_run] (PH-03 by F-194 to F-196),
      [head_run] (PH-39), [interim_run] (PH-40), [over_run] (PH-41);
    - [view_run], [view_core] (PH-10, 24, 29, 30): the server takes the
      very octets of the message for any other request there is, answers
      it, and the client reads that answer: and the core holds.  So a
      difference in what is read, and in nothing else, does not break it;
    - [waits_run], [waits_core] (PH-06 by F-092 and F-093): the server has
      read a length in the header section of a message that is there
      whole, and waits; the core holds.  That the two ends no longer
      agree where the message ends is not among the facts. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx QADiffer QARead QARecv QAKeep QABound TREnds TRBook TRSurplusEx TRCommon TRHop TRCheck TRHistMech.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Steps, with any rules *)
Definition reads_ (e : xev) : bool := match e with XcRead _ _ _ _ _ _ | XcSkip _ _ _ _ _ _ => true | _ => false end.
Lemma plain h r c d b e b' : asks e = false -> reads_ e = false -> XStep c d b e b' -> RStep h r c d b e b'.
Proof.
  intros A N X. apply (other_same r _ _ _ _ _ A) in X. destruct X as (O & X). split; [|exact X]. unfold RAsks. unfold Asks in *. destruct (server_ev e) eqn:Sv; [exact O|]. destruct e; try discriminate N; exact O.
Qed.
Lemma h_start c d k s q u : c_mode k = MSend -> c_left k = [] -> c_end k = EOpen -> ReqOctets strict u q false -> c_persist c = true -> (c_wait k = [] -> c_in k = []) -> Begins (c_all k) (s_out s) ->
  XStep c d (k, s) (XcStart (length (c_sent k)) q u (length (c_out k))) (xapply (XcStart (length (c_sent k)) q u (length (c_out k))) (k, s)).
Proof.
  intros M L E V P J Bg. split; [|split; [reflexivity|cbn; eauto 6]]. split; [|split; [exact Bg|exact (fin_same _ _ _ _)]].
  cbn. do 3 (split; [assumption|]). split; [eauto|]. split; [unfold SaysAlways; rewrite P; discriminate|exact J].
Qed.
Lemma h_take h r c d k s en a z' z m due : s_write s = WOpen -> (forall q, m <> Bodying q) -> r_take r (view s) en m due z -> a = spos s -> skipn (z' - a) (s_in s) = z -> a <= z' <= len (s_all s) -> Begins (s_all s) (c_out k) ->
  RStep h r c d (k, s) (XsTake (len (s_log s)) en a z' m due) (xapply (XsTake (len (s_log s)) en a z' m due) (k, s)).
Proof.
  intros W M T A E L Bg. split; [|split; [reflexivity|]].
  - unfold RAsks, Asks. cbn [server_ev]. split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. split; [exact W|]. split; [exact M|]. rewrite E. exact T.
  - cbn. auto.
Qed.
Lemma h_head h r c d k s q : s_write s = WOpen -> s_mode s = Reading -> r_head r (view s) q -> Begins (s_all s) (c_out k) -> RStep h r c d (k, s) (XsHead (len (s_log s)) q) (xapply (XsHead (len (s_log s)) q) (k, s)).
Proof. intros W M T Bg. split; [|split; [reflexivity|cbn; auto]]. unfold RAsks, Asks. cbn [server_ev]. split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn. auto. Qed.
Lemma h_read h r c d k s q os rs z' z ck : reads k -> c_wait k = q :: os -> kr_read h (c_end k) q (c_in k) rs z ck -> skipn (z' - kpos k) (c_in k) = z -> kpos k < z' <= len (c_all k) -> Begins (c_all k) (s_out s) ->
  let m := if is_final q rs then match ck with CKeep => after_final q (c_mode k) | CClose => MClosed | CTunnel => MSwitched end else if says_close (rsp_fields rs) then MClosed else c_mode k in
  RStep h r c d (k, s) (XcRead (c_owner k) rs (kpos k) z' (is_final q rs) m) (xapply (XcRead (c_owner k) rs (kpos k) z' (is_final q rs) m) (k, s)).
Proof.
  intros Rd W T E L Bg m. split; [|split; [reflexivity|]].
  - unfold RAsks. cbn [server_ev]. split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. cbn [KAsks fst]. split; [exact Rd|]. exists q, os, ck. rewrite E. auto.
  - cbn. do 2 (split; [reflexivity|]). split; [exact L|]. eauto.
Qed.
(** Text read by the strict reader, once and for all. *)
Lemma req_text u q : exec_fuel strict 400 u = Ok (q, false) [] -> ReqOctets strict u q false.
Proof. intros E. apply exec_fuel_sound in E. destruct (proj1 (req_octets _ _ _ _ _) E) as (v & E' & W). rewrite app_nil_r in E'. now subst v. Qed.
Lemma head_text u rl fs z : head_loop strict 400 u = Ok (rl, fs) z -> Head strict u rl fs z.
Proof. apply head_loop_sound. Qed.

(** ** The rules *)
(** The header section is all there is to a request; what is none is
    refused, and nothing is read after it. *)
Definition refusal (v : given) (a : entry) (m : smode) (due : bool) (z : bytes) : Prop := a = Refused 400 [] /\ m = Halted /\ due = false /\ z = [] /\ v_in v <> [].
Definition bare (q : request) : request := mkRequest (req_method q) (req_target q) (req_version q) (req_fields q) [] [].
Definition no_content : rule := mkRule (fun v a m due z => (exists q, a = Took (bare q) /\ Head strict (v_in v) (req_method q, req_target q, req_version q) (req_fields q) z /\ m = Reading /\ due = false) \/ refusal v a m due z) (fun _ _ => False) (fun _ _ _ => False).
(** The length is read in base 8 if it begins with a nought. *)
Definition base8 : rule := mkRule (fun v a m due z => (exists q x n, a = Took q /\ Head strict (v_in v) (req_method q, req_target q, req_version q) (req_fields q) x /\ lengths q = [B "0" ++ n] /\ x = req_body q ++ z /\ len (req_body q) = octal_value (B "0" ++ n) /\ m = Reading /\ due = false) \/ refusal v a m due z) (fun _ _ => False) (fun _ _ _ => False).
Lemma no_content_solid : Solid no_content.
Proof.
  constructor; [|intros v q []]. intros v q m due z [(q' & _ & H & _)|(H & _)]; [|discriminate H]. destruct (head_cut _ _ _ _ _ H) as (u & -> & N & _). rewrite length_app. destruct u; [now destruct N|cbn; lia].
Qed.
Lemma base8_solid : Solid base8.
Proof.
  constructor; [|intros v q []]. intros v q m due z [(q' & x & n & _ & H & _ & -> & _)|(H & _)]; [|discriminate H]. destruct (head_cut _ _ _ _ _ H) as (u & -> & N & _). rewrite !length_app. destruct u; [now destruct N|cbn; lia].
Qed.
(** The answer to HEAD is read as one to GET. *)
Definition as_get : krule := mkKrule (fun e _ x r z ck => ClientSays RoleProxy e (B "GET") x (CRead r z ck)) (fun _ _ _ _ _ => False).
(** A response that says no length goes on as far as there is something. *)
Definition to_the_end : krule := mkKrule (fun e q x r z ck => z = [] /\ ck = CKeep /\ exists minor st rs fs x1, RHead rlenient x (1, minor) st rs fs x1 /\ field_values s_content_length fs = [] /\ r = mkResponse (1, minor) st rs fs x1 []) (fun _ _ _ _ _ => False).
(** Three octets more than there are of it. *)
Definition three_more : krule := mkKrule (fun e q x r z ck => exists u w, x = u ++ w ++ z /\ len w = 3 /\ RspOctets rstrict (req_method q) u r ck) (fun _ _ _ _ _ => False).

(** ** The messages *)
Definition host : field := (B "Host", B "a").
Definition p5 : request := mkRequest (B "POST") (B "/a") (1, 1) [host; (B "Content-Length", B "27")] gb [].
Definition t5 : bytes := ser p5.
Definition n5 : nat := len t5 - len gb.
Definition crlf : bytes := [CR; LF].
Definition p2 : request := mkRequest (B "POST") (B "/a") (1, 1) [host; (B "Transfer-Encoding", B ",chunked")] (B "abc") [].
Definition c2 : bytes := B "3" ++ crlf ++ B "abc" ++ crlf ++ B "0" ++ crlf ++ crlf.
Definition t2 : bytes := B "POST /a HTTP/1.1" ++ crlf ++ B "Host: a" ++ crlf ++ B "Transfer-Encoding: ,chunked" ++ crlf ++ crlf ++ c2.
Definition p3 : request := mkRequest (B "POST") (B "/a") (1, 1) [host; (B "Content-Length", B "010")] (B "0123456789") [].
Definition p3' : request := mkRequest (B "POST") (B "/a") (1, 1) [host; (B "Content-Length", B "010")] (B "01234567") [].
Definition t3 : bytes := ser p3.
Definition ph : request := mkRequest (B "HEAD") (B "/a") (1, 1) [host] [] [].
Definition rh : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] [] [].
Definition uh : bytes := firstn (len ok3 - 3) ok3.
Definition rh' : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "3")] (B "HTT") [].
Definition u100 : bytes := B "HTTP/1.1 100 Continue" ++ crlf ++ crlf.
Definition r100 : response := mkResponse (1, 1) 100 (B "Continue") [] [] [].
Definition r100' : response := mkResponse (1, 1) 100 (B "Continue") [] ok3 [].
Lemma t5_text : ReqOctets strict t5 p5 false. Proof. apply req_text. vm_compute. reflexivity. Qed.
Lemma t2_text : ReqOctets strict t2 p2 false. Proof. apply req_text. vm_compute. reflexivity. Qed.
Lemma t3_text : ReqOctets strict t3 p3 false. Proof. apply req_text. vm_compute. reflexivity. Qed.
Lemma th_text : ReqOctets strict (ser ph) ph false. Proof. apply req_text. vm_compute. reflexivity. Qed.
Lemma tb_text : ReqOctets strict gb qb false. Proof. exact fine_b. Qed.
Lemma ta_text : ReqOctets strict ga qa false. Proof. exact fine_a. Qed.
Lemma rsp_text m u r : resp_exec rstrict false 400 m u = Exec.Ok (r, CKeep) [] -> RspOctets rstrict m u r CKeep.
Proof. intros E. pose proof (resp_exec_sound rstrict false 400 m u r [] CKeep E) as R. destruct (proj1 (rsp_octets _ _ _ _ _ _) R) as (v & E' & W). rewrite app_nil_r in E'. now subst v. Qed.
Lemma says_text ro m u x r z : x = u ++ z -> RspOctets rstrict m u r CKeep -> ClientSays ro EOpen m x (CRead r z CKeep).
Proof. intros -> H. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (H false) z)). Qed.
Lemma uh_text : RspOctets rstrict (B "HEAD") uh rh CKeep. Proof. apply rsp_text. vm_compute. reflexivity. Qed.
Lemma rh_text : RspOctets rstrict (B "GET") (uh ++ B "HTT") rh' CKeep. Proof. apply rsp_text. vm_compute. reflexivity. Qed.
Lemma u100_text : RspOctets rstrict (B "GET") u100 r100 CKeep. Proof. apply rsp_text. vm_compute. reflexivity. Qed.

(** ** The executions *)
Definition px2 : scfg := px.
Definition unread : list xev := [XcStart 0 p5 t5 0; XcWrite t5; XsArrive t5; XsTake 0 (Took (bare p5)) 0 n5 Reading false; XsTake 1 (Took qb) n5 (len t5) Reading false].
Definition pause_ : list xev := [XcStart 0 p5 t5 0; XcWrite (firstn n5 t5); XsArrive (firstn n5 t5); XsTake 0 (Took (bare p5)) 0 n5 Reading false; XcWrite gb; XsArrive gb; XsTake 1 (Took qb) n5 (len t5) Reading false].
Definition n2 : nat := len t2 - len c2.
Definition coding : list xev := [XcStart 0 p2 t2 0; XcWrite t2; XsArrive t2; XsTake 0 (Took (bare p2)) 0 n2 Reading false; XsTake 1 (Refused 400 []) n2 (len t2) Halted false].
Definition n3 : nat := len t3 - 2.
Definition radix_ : list xev := [XcStart 0 p3 t3 0; XcWrite t3; XsArrive t3; XsTake 0 (Took p3') 0 n3 Reading false; XsTake 1 (Refused 400 []) n3 (len t3) Halted false].
Definition gh : bytes := ser ph.
Definition ih := mkRinst 0 0 rh uh 0. Definition ih2 := mkRinst 1 0 ok3_r ok3 (len uh).
Definition head_ : list xev := [XcStart 0 ph gh 0; XcWrite gh; XcStart 1 qb gb (len gh); XcWrite gb; XsArrive (gh ++ gb); XsTake 0 (Took ph) 0 (len gh) Reading false; XsTake 1 (Took qb) (len gh) (len gh + len gb) Reading false;
  XsAnswer 0 [ih] false; XsWrite uh; XsAnswer 1 [ih2] false; XsWrite ok3; XcArrive (uh ++ ok3); XcRead 0 rh' 0 (len uh + 3) true MSend].
Definition i100 := mkRinst 0 0 r100 u100 0. Definition i200 := mkRinst 0 1 ok3_r ok3 (len u100).
Definition interim_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsAnswer 0 [i100; i200] false; XsWrite (u100 ++ ok3); XcArrive (u100 ++ ok3); XcRead 0 r100' 0 (len u100 + len ok3) false MSend].
Definition o1 := mkRinst 0 0 ok3_r ok3 0. Definition o2 := mkRinst 1 0 ok3_r ok3 (len ok3).
Definition over_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (len ga); XcWrite gb; XsArrive (ga ++ gb); XsTake 0 (Took qa) 0 (len ga) Reading false; XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false;
  XsAnswer 0 [o1] false; XsWrite ok3; XsAnswer 1 [o2] false; XsWrite ok3; XcArrive (ok3 ++ ok3); XcRead 0 ok3_r 0 (len ok3 + 3) true MSend].

Ltac yes3 := first [yes | assumption | exact t5_text | exact t2_text | exact t3_text | exact th_text | exact ta_text | exact tb_text | exact uh_text | apply (Nat.leb_le _ _); vm_compute; reflexivity].
Ltac go e := match goal with R : RRun ?h ?r ?c ?d ?t ?b |- _ => let b' := eval vm_compute in (xapply e b) in let X := fresh "X" in assert (X : RStep h r c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q ?u _ => apply plain; [reflexivity|reflexivity|refine (h_start c d k s q u _ _ _ _ _ _ _); yes3]
    | XcWrite ?v => apply plain; [reflexivity|reflexivity|refine (x_write c d k s v _ _ _ _); yes3]
    | XcArrive ?y => apply plain; [reflexivity|reflexivity|refine (x_arrive c d k s y _ _ _); yes3]
    | XsArrive ?y => apply plain; [reflexivity|reflexivity|refine (x_sarrive c d k s y _ _ _); yes3]
    | XsWrite ?v => apply plain; [reflexivity|reflexivity|refine (x_swrite c d k s v _ _ _ _); yes3]
    | XsAnswer _ [?g] _ => apply plain; [reflexivity|reflexivity|refine (x_answer c d k s _ (ri_rsp g) (ri_text g) _ _ _ _ _ _ _ _ _ _); yes3]
    | _ => idtac
    end end|]; [..|let R' := fresh "R" in pose proof (RR_step _ _ _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Ltac begin_ h r c d := assert (R : RRun h r c d [] jfresh) by constructor; let j := eval cbv in jfresh in change jfresh with j in R.
Ltac done_ := match goal with R : RRun _ _ _ _ _ ?b |- _ => exists b; exact R end.

(** ** Requests taken to be over too soon *)
Ltac take_ ta := match goal with |- RStep ?h ?r ?c ?d (?k, ?s) (XsTake _ ?en ?a ?z ?m ?due) _ =>
  let z0 := eval vm_compute in (skipn (z - a) (s_in s)) in refine (h_take h r c d k s en a z z0 m due _ _ _ _ _ _ _);
  [reflexivity|discriminate|ta|vm_compute; reflexivity|vm_compute; reflexivity|split; apply Nat.leb_le; vm_compute; reflexivity|apply begins_firstn'; vm_compute; reflexivity] end.
Ltac heads q := left; exists q; split; [reflexivity|]; split; [apply head_text; vm_compute; reflexivity|split; reflexivity].
Ltac refuses := right; unfold refusal; repeat (split; [reflexivity|]); discriminate.
Theorem unread_run : exists b, RRun as_get no_content cl2 px unread b.
Proof.
  unfold unread. begin_ as_get no_content cl2 px. go (XcStart 0 p5 t5 0). go (XcWrite t5). go (XsArrive t5).
  go (XsTake 0 (Took (bare p5)) 0 n5 Reading false); [take_ ltac:(heads p5)|]. go (XsTake 1 (Took qb) n5 (len t5) Reading false); [take_ ltac:(heads qb)|]. done_.
Qed.
Theorem pause_run : exists b, RRun as_get no_content cl2 px pause_ b.
Proof.
  unfold pause_. begin_ as_get no_content cl2 px. go (XcStart 0 p5 t5 0). go (XcWrite (firstn n5 t5)). go (XsArrive (firstn n5 t5)).
  go (XsTake 0 (Took (bare p5)) 0 n5 Reading false); [take_ ltac:(heads p5)|]. go (XcWrite gb). go (XsArrive gb). go (XsTake 1 (Took qb) n5 (len t5) Reading false); [take_ ltac:(heads qb)|]. done_.
Qed.
Theorem coding_run : exists b, RRun as_get no_content cl2 px coding b.
Proof.
  unfold coding. begin_ as_get no_content cl2 px. go (XcStart 0 p2 t2 0). go (XcWrite t2). go (XsArrive t2).
  go (XsTake 0 (Took (bare p2)) 0 n2 Reading false); [take_ ltac:(heads p2)|]. go (XsTake 1 (Refused 400 []) n2 (len t2) Halted false); [take_ refuses|]. done_.
Qed.
Theorem radix_run : exists b, RRun as_get base8 cl2 px radix_ b.
Proof.
  unfold radix_. begin_ as_get base8 cl2 px. go (XcStart 0 p3 t3 0). go (XcWrite t3). go (XsArrive t3).
  go (XsTake 0 (Took p3') 0 n3 Reading false).
  { take_ ltac:(left; exists p3', (B "0123456789"), (B "10"); split; [reflexivity|]; split; [apply head_text; vm_compute; reflexivity|]; repeat split; vm_compute; reflexivity). }
  go (XsTake 1 (Refused 400 []) n3 (len t3) Halted false); [take_ refuses|]. done_.
Qed.
Lemma headed_text u rl fs z : head_loop strict 400 u = Ok (rl, fs) z -> Headed u z.
Proof. intros H. exists rl, fs. now apply head_text. Qed.
Ltac just_ y0 rest0 := split; [split; [now left|]; eexists 0, _, _, _; do 3 right; now left|exists rest0; split; [eapply headed_text; vm_compute; reflexivity|split; [discriminate|vm_compute; reflexivity]]|].
Theorem unread_is : M_length_unread unread.
Proof.
  exists (mkQinst 0 p5 t5 0), n5. split; [vm_compute; discriminate|]. split; [vm_compute; reflexivity|]. just_ 0 gb.
  exists 1, (Took qb), (len t5), Reading, false. split; [do 4 right; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
Theorem pause_is : M_pause pause_.
Proof.
  exists (mkQinst 0 p5 t5 0), n5, (firstn 3 pause_), (skipn 4 pause_), 0, (bare p5), Reading, false. split; [vm_compute; discriminate|]. split; [|split; [reflexivity|split; [vm_compute; reflexivity|apply Nat.leb_le; vm_compute; reflexivity]]]. just_ 0 gb.
  exists 1, (Took qb), (len t5), Reading, false. split; [do 6 right; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
Theorem unread_inside : M_inside unread.
Proof.
  exists (mkQinst 0 p5 t5 0), n5. split; [split; [now left|]; eexists 0, _, _, _; do 3 right; now left|]. split; [split; apply Nat.ltb_lt; vm_compute; reflexivity|].
  exists 1, (Took qb), (len t5), Reading, false. split; [do 4 right; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
(** A server that takes all it has for the one request. *)
Definition all_in : rule := mkRule (fun v a m due z => a = Took qa /\ z = [] /\ m = Reading /\ due = false /\ v_in v <> []) (fun _ _ => False) (fun _ _ _ => False).
Definition beyond_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (len ga); XcWrite gb; XsArrive (ga ++ gb); XsTake 0 (Took qa) 0 (len ga + len gb) Reading false].
Theorem beyond_run : exists b, RRun (kstd cl2) all_in cl2 px beyond_ b.
Proof.
  unfold beyond_. begin_ (kstd cl2) all_in cl2 px. go (XcStart 0 qa ga 0). go (XcWrite ga). go (XcStart 1 qb gb (len ga)). go (XcWrite gb). go (XsArrive (ga ++ gb)).
  go (XsTake 0 (Took qa) 0 (len ga + len gb) Reading false); [take_ ltac:(repeat (split; [reflexivity|]); discriminate)|]. done_.
Qed.
Theorem beyond_is : M_beyond beyond_.
Proof.
  exists (mkQinst 0 qa ga 0), (mkQinst 1 qb gb (len ga)), (len ga + len gb). split; [split; [now left|]; eexists 0, _, _, _; do 5 right; now left|]. split; [discriminate|]. split; [right; now left|]. split; [reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
Theorem coding_is : M_coding_unknown coding.
Proof.
  exists (mkQinst 0 p2 t2 0), n2. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. just_ 0 c2.
  exists 1, (Refused 400 []), (len t2), Halted, false. split; [do 4 right; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.
Theorem radix_is : M_radix radix_.
Proof.
  exists (mkQinst 0 p3 t3 0), n3, (B "10"), (B "0123456789"). split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [eapply headed_text; vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [split; [now left|]; eexists 0, _, _, _; do 3 right; now left|]. split; [vm_compute; reflexivity|]. split; [apply Nat.ltb_lt; vm_compute; reflexivity|].
  exists 1, (Refused 400 []), (len t3), Halted, false. split; [do 4 right; now left|apply Nat.ltb_lt; vm_compute; reflexivity].
Qed.

(** ** Responses read too far, or cut in two *)
Lemma std_solid d : Solid (std d). Proof. apply solid_std. Qed.
Lemma std_take h c d b e b' : asks e = true -> Kept b -> XStep c d b e b' -> RStep h (std d) c d b e b'.
Proof.
  intros A K X. apply (step_std c d b e b' K) in X. destruct X as (O & X). split; [|exact X]. unfold RAsks. destruct e; try discriminate A; exact O.
Qed.
Ltac serves q := match goal with |- RStep _ (std ?d) ?c _ (?k, ?s) _ _ => apply std_take; [reflexivity|apply Nat.leb_le; vm_compute; reflexivity|refine (x_take c d k s q _ _ _ _ _ _ _ _); yes3] end.
Ltac hears q ck z tac := match goal with |- RStep ?h ?r ?c ?d (?k, ?s) (XcRead _ ?rs _ ?z' _ _) _ =>
  refine (h_read h r c d k s q _ rs z' z ck _ _ _ _ _ _); [left; reflexivity|reflexivity|tac|vm_compute; reflexivity|split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|apply begins_firstn'; vm_compute; reflexivity] end.
Theorem head_run : exists b, RRun as_get (std px) cl2 px head_ b.
Proof.
  unfold head_. begin_ as_get (std px) cl2 px. go (XcStart 0 ph gh 0). go (XcWrite gh). go (XcStart 1 qb gb (len gh)). go (XcWrite gb). go (XsArrive (gh ++ gb)).
  go (XsTake 0 (Took ph) 0 (len gh) Reading false); [serves ph|]. go (XsTake 1 (Took qb) (len gh) (len gh + len gb) Reading false); [serves qb|].
  go (XsAnswer 0 [ih] false). go (XsWrite uh). go (XsAnswer 1 [ih2] false). go (XsWrite ok3). go (XcArrive (uh ++ ok3)).
  go (XcRead 0 rh' 0 (len uh + 3) true MSend); [hears ph CKeep (skipn 3 ok3) ltac:(cbn [kr_read as_get c_end c_in]; apply (says_text _ _ (uh ++ B "HTT")); [vm_compute; reflexivity|exact rh_text])|]. done_.
Qed.
Lemma interim_answer c d k s : s_write s = WOpen -> s_left s = [] -> s_pre s = [] -> s_due s = false -> k_persist d = true -> nth_error (s_log s) 0 = Some (Took qa) -> s_done s = 0 -> s_out s = [] -> Begins (s_all s) (c_out k) ->
  XStep c d (k, s) (XsAnswer 0 [i100; i200] false) (xapply (XsAnswer 0 [i100; i200] false) (k, s)).
Proof.
  intros W L P Du Pe N Dn Ou Bg. split; [|split; [reflexivity|]].
  - split; [|split; [exact Bg|exact (fin_same _ _ _ _)]]. change (SOccurs d (XsAnswer 0 [i100; i200] false) s). cbn [SOccurs]. rewrite P, Dn. split; [exact W|]. split; [exact L|]. exists (Took qa), CKeep. split; [exact N|].
    split; [exists false; cbn [map news text_of ri_rsp ri_text i100 i200 concat fst app pre_text]; rewrite ?app_nil_r; refine (W_interim _ _ _ _ _ _ _ _ _ u100_text eq_refl _ (W_final _ _ _ _ _ ok3_text eq_refl _)); [vm_compute; reflexivity|intros X; discriminate X]|]. split; [discriminate|]. split; [discriminate|]. split; [rewrite Du; discriminate|].
    split; [intros _ X; discriminate X|]. split; [unfold SaysAlways; rewrite Pe; discriminate|discriminate].
  - cbn [xfacts snd]. unfold HFXRun.Answers. rewrite P, Dn, Ou. split; [exact L|]. split; [reflexivity|]. split; [reflexivity|]. exists (Took qa). split; [exact N|]. refine (Cut_cons _ _ _ _ _ _ u100_text (Cut_cons _ _ _ _ _ _ ok3_text (Cut_nil _))).
Qed.
Theorem interim_run : exists b, RRun to_the_end (std px) cl2 px interim_ b.
Proof.
  unfold interim_. begin_ to_the_end (std px) cl2 px. go (XcStart 0 qa ga 0). go (XcWrite ga). go (XsArrive ga). go (XsTake 0 (Took qa) 0 (len ga) Reading false); [serves qa|].
  go (XsAnswer 0 [i100; i200] false); [apply plain; [reflexivity|reflexivity|]; match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (interim_answer c d k s _ _ _ _ _ _ _ _ _); yes3 end|].
  go (XsWrite (u100 ++ ok3)). go (XcArrive (u100 ++ ok3)).
  go (XcRead 0 r100' 0 (len u100 + len ok3) false MSend).
  { hears qa CKeep (@nil byte) ltac:(cbn [kr_read to_the_end c_in]; split; [reflexivity|]; split; [reflexivity|]; exists 1, 100, (B "Continue"), (@nil field), ok3; split; [|split; reflexivity]).
    pose proof (proj2 (u100_text true) ok3) as H. apply (Resp_mono _ rlenient (rprofile_le_lenient _)) in H. unfold r100 in H. inversion H; subst. match goal with K : RBody _ _ _ _ _ _ _ _ _ _ _ |- _ => inversion K; subst; try discriminate end. assumption. }
  done_.
Qed.
Theorem over_run : exists b, RRun three_more (std px) cl2 px over_ b.
Proof.
  unfold over_. begin_ three_more (std px) cl2 px. go (XcStart 0 qa ga 0). go (XcWrite ga). go (XcStart 1 qb gb (len ga)). go (XcWrite gb). go (XsArrive (ga ++ gb)).
  go (XsTake 0 (Took qa) 0 (len ga) Reading false); [serves qa|]. go (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false); [serves qb|].
  go (XsAnswer 0 [o1] false). go (XsWrite ok3). go (XsAnswer 1 [o2] false). go (XsWrite ok3). go (XcArrive (ok3 ++ ok3)).
  go (XcRead 0 ok3_r 0 (len ok3 + 3) true MSend); [hears qa CKeep (skipn 3 ok3) ltac:(cbn [kr_read three_more c_in]; exists ok3, (B "HTT"); split; [vm_compute; reflexivity|]; split; [reflexivity|exact ok3_text])|]. done_.
Qed.
Ltac overs i := eexists _, _, _; split; [i|]; split; [vm_compute; tauto|]; split; [split; apply Nat.ltb_lt; vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity].
Theorem head_is : M_head_length head_.
Proof. exists 0, rh', ih, ih2. split; [exists (mkQinst 0 ph gh 0); split; vm_compute; reflexivity|]. split; [vm_compute; tauto|]. split; [vm_compute; discriminate|]. overs ltac:(do 12 right; now left). Qed.
Theorem interim_is : M_interim_open interim_.
Proof. exists 0, r100', i100, i200. split; [vm_compute; tauto|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. overs ltac:(do 7 right; now left). Qed.
Theorem over_is : M_over_read over_.
Proof. exists 0, ok3_r, o1, o2. split; [vm_compute; tauto|]. split; [apply Nat.leb_le; vm_compute; reflexivity|]. overs ltac:(do 12 right; now left). Qed.

(** The client passes over the length of a response, and what is in its
    content is the next one. *)
Definition no_rsp_content : krule := mkKrule (fun e _ x r z ck => ClientSays RoleProxy e (B "HEAD") x (CRead r z ck)) (fun _ _ _ _ _ => False).
Definition rb : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "41")] ok3 [].
Definition ub : bytes := B "HTTP/1.1 200 OK" ++ crlf ++ B "Content-Length: 41" ++ crlf ++ crlf ++ ok3.
Definition nb : nat := len ub - len ok3.
Definition rb' : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "41")] [] [].
Definition ib := mkRinst 0 0 rb ub 0.
Definition split_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (len ga); XcWrite gb; XsArrive (ga ++ gb); XsTake 0 (Took qa) 0 (len ga) Reading false;
  XsAnswer 0 [ib] false; XsWrite ub; XcArrive ub; XcRead 0 rb' 0 nb true MSend; XcRead 1 rh nb (nb + len uh) true MSend].
Lemma ub_text : RspOctets rstrict (B "GET") ub rb CKeep. Proof. apply rsp_text. vm_compute. reflexivity. Qed.
Lemma nb_text : RspOctets rstrict (B "HEAD") (firstn nb ub) rb' CKeep. Proof. apply rsp_text. vm_compute. reflexivity. Qed.
Theorem split_run : exists b, RRun no_rsp_content (std px) cl2 px split_ b.
Proof.
  unfold split_. begin_ no_rsp_content (std px) cl2 px. go (XcStart 0 qa ga 0). go (XcWrite ga). go (XcStart 1 qb gb (len ga)). go (XcWrite gb). go (XsArrive (ga ++ gb)).
  go (XsTake 0 (Took qa) 0 (len ga) Reading false); [serves qa|]. pose proof ub_text as Ub. go (XsAnswer 0 [ib] false). go (XsWrite ub). go (XcArrive ub).
  go (XcRead 0 rb' 0 nb true MSend); [hears qa CKeep ok3 ltac:(cbn [kr_read no_rsp_content c_end c_in]; apply (says_text _ _ (firstn nb ub)); [vm_compute; reflexivity|exact nb_text])|].
  go (XcRead 1 rh nb (nb + len uh) true MSend); [hears qb CKeep (B "abc") ltac:(cbn [kr_read no_rsp_content c_end c_in]; apply (says_text _ _ uh); [vm_compute; reflexivity|exact uh_text])|]. done_.
Qed.
Theorem split_is : M_second_inside split_.
Proof.
  exists ib, nb, 1, rh, (nb + len uh), true, MSend. split; [exists 0, rb', true, MSend; split; [now left|]; split; [do 9 right; now left|split; apply Nat.ltb_lt; vm_compute; reflexivity]|].
  split; [do 10 right; now left|]. split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity.
Qed.

(** ** Another request in the same octets *)
(** Which one is left to the server: it takes what is there for the one
    request [q]. *)
Definition reads_as (q : request) : rule := mkRule (fun v a m due z => a = Took q /\ m = Reading /\ due = false /\ z = [] /\ v_in v <> []) (fun _ _ => False) (fun _ _ _ => False).
Lemma reads_as_solid q : Solid (reads_as q).
Proof. constructor; [|intros v x []]. intros v x m due z (_ & _ & _ & -> & N). destruct (v_in v); [now destruct N|cbn; lia]. Qed.
Section View.
Variable q : request.
Hypothesis Get : req_method q = B "GET".
Definition view_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took q) 0 (len ga) Reading false; XsAnswer 0 [o1] false; XsWrite ok3; XcArrive ok3; XcRead 0 ok3_r 0 (len ok3) true MSend].
Lemma ok3_q : RspOctets rstrict (req_method q) ok3 ok3_r CKeep. Proof. rewrite Get. exact ok3_text. Qed.
Theorem view_run : exists b, RRun (kstd cl2) (reads_as q) cl2 px view_ b.
Proof.
  unfold view_. begin_ (kstd cl2) (reads_as q) cl2 px. go (XcStart 0 qa ga 0). go (XcWrite ga). go (XsArrive ga). go (XsTake 0 (Took q) 0 (len ga) Reading false); [take_ ltac:(repeat (split; [reflexivity|]); discriminate)|].
  pose proof ok3_q as Ok. go (XsAnswer 0 [o1] false). go (XsWrite ok3). go (XcArrive ok3).
  go (XcRead 0 ok3_r 0 (len ok3) true MSend); [hears qa CKeep (@nil byte) ltac:(cbn [kr_read kstd c_end c_in]; exact (ok3_reads _ []))|]. done_.
Qed.
Theorem view_is : q <> qa -> Same_octets view_ qa q.
Proof. intros N. exists (mkQinst 0 qa ga 0), 0, Reading, false. split; [now left|]. split; [reflexivity|]. split; [exact N|]. do 3 right. now left. Qed.
Theorem view_core : Core (Wire view_).
Proof.
  destruct view_run as (b & R). apply recv_std in R. apply (hop_is _ _ _ (reads_as_solid q) _ _ R). split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|].
  apply endsb_right; [vm_compute; reflexivity|]. intros g I. cbn in I. destruct I as [<-|[]]. apply Nat.ltb_lt. vm_compute. reflexivity.
Qed.
End View.

(** ** A server that waits for content that will not come *)
Definition with_length : request := mkRequest (B "GET") (B "/a") (1, 1) [host; (B "Content-Length", B "7")] [] [].
Definition sees_length : rule := mkRule (fun _ _ _ _ _ => False) (fun v q => q = with_length /\ v_in v <> []) (fun _ _ _ => False).
Lemma sees_length_solid : Solid sees_length.
Proof. constructor; [intros v q m due z []|intros v q [_ N]; exact N]. Qed.
Definition waits_ : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsHead 0 with_length].
Theorem waits_run : exists b, RRun (kstd cl2) sees_length cl2 px waits_ b /\ M_waits waits_ b.
Proof.
  unfold waits_. begin_ (kstd cl2) sees_length cl2 px. go (XcStart 0 qa ga 0). go (XcWrite ga). go (XsArrive ga).
  go (XsHead 0 with_length); [match goal with |- RStep ?h ?r ?c ?d (?k, ?s) _ _ => refine (h_head h r c d k s with_length _ _ _ _); [reflexivity|reflexivity|split; [reflexivity|discriminate]|apply begins_firstn'; vm_compute; reflexivity] end|].
  match goal with R : RRun _ _ _ _ _ ?b |- _ => exists b; split; [exact R|] end.
  exists (mkQinst 0 qa ga 0), 0, with_length. split; [now left|]. do 2 (split; [vm_compute; reflexivity|]). split; [do 3 right; now left|]. split; [reflexivity|].
  split; [exists (B "7"); split; [vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity]|]. repeat split; vm_compute; reflexivity.
Qed.
Theorem waits_core : Core (Wire waits_).
Proof.
  destruct waits_run as (b & R & _). apply recv_std in R. apply (hop_is _ _ _ sees_length_solid _ _ R). split; [apply boundaryb_iff; vm_compute; reflexivity|]. split; [apply hopb_right; vm_compute; reflexivity|].
  split; [intros g l s i a z f s' _ []|intros g s i z s' _ []].
Qed.
