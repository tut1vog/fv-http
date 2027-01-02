(** * SK-Q7-E3-B (file SKCacheOneEx): a cache over HTTP/1.1 (T118)

    One connection that is kept: a GET and its 200 with an entity tag, then
    the same GET with If-None-Match and its 304 ([kept1]).  It conforms under
    every reading and at any level ([kept_conf]).

    [reuse1] says of each octet what it was made for and what it was used
    for; it is [Trusted_of] ([reuse1_trusted]).  [made1_known]: what the
    origin made there.  [confirmed1]: the 304 confirms the stored content,
    which is used again, and every condition of the guarantees of
    [SKCacheLink] holds.

    Times are not on the wire; the clock is chosen here.  This is an
    execution of the model.  No axiom. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets QARead QABound TRCommon TRTalk TRMade1 TRNumber HSDInterp HSDH1 HSLimit HSRefuse HSIdle HSDZero HSDHead FSHead FSLocal FSInterp FSOrder FSApart FSCandSide FSCandState SKH1Ends SKH1Duty FS23Nine FS23Trust.
From FvHttp Require TRLinks HFContext FSH3Entry HFCacheRangeEx TRLinkHist SKReuse SKReuseSD SKReuseEx SKCacheRun SKCacheLink SKCacheRunEx SKCacheLinkEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Import SKReuse SKCacheRun SKCacheLink SKCacheRunEx.
Local Abbreviation len := List.length.
Local Abbreviation conn := TRMade1.conn.
Local Abbreviation the_tag := SKReuseEx.the_tag.
Local Abbreviation clock_ := SKCacheLinkEx.clock_.
Local Abbreviation mkResp := HFContext.mkResp.

(** ** The connection: a 200, and a 304 on it *)
Definition tag1 : bytes := B """x""".
Definition qi : request := mkRequest (B "GET") (B "/a") (1, 1) [(B "Host", B "a"); (B "If-None-Match", tag1)] [] [].
Definition gi : bytes := ser qi.
Definition t200 : bytes := lines [B "HTTP/1.1 200 OK"; B "ETag: ""x"""; B "Content-Length: 2"; []] ++ B "hi".
Definition r200 : response := mkResponse (1, 1) 200 (B "OK") [(B "ETag", tag1); (B "Content-Length", B "2")] (B "hi") [].
Definition t304 : bytes := lines [B "HTTP/1.1 304 Not Modified"; B "ETag: ""x"""; []].
Definition r304 : response := mkResponse (1, 1) 304 (B "Not Modified") [(B "ETag", tag1)] [] [].
Lemma fine_i : Fine qi. Proof. apply fine; vm_compute; reflexivity. Qed.
Lemma text_200 : RspOctets rstrict (B "GET") t200 r200 CKeep. Proof. apply text_whole; vm_compute; reflexivity. Qed.
Lemma text_304 : RspOctets rstrict (B "GET") t304 r304 CKeep. Proof. apply text_whole; vm_compute; reflexivity. Qed.
Lemma reads_it t r ro z : RspOctets rstrict (B "GET") t r CKeep -> ClientSays ro EOpen (B "GET") (t ++ z) (CRead r z CKeep).
Proof. intros T. apply CS_read. exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (T false) z)). Qed.
Definition one_a := mkRinst 0 0 r200 t200 0.
Definition one_b := mkRinst 1 0 r304 t304 (len t200).
Definition ask_1 : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (HFSeq.Took qa) 0 (len ga) Reading false; XsAnswer 0 [one_a] false].
Definition get_1 : list xev := [XcArrive t200; XcRead 0 r200 0 (len t200) true MSend].
Definition ask_2 : list xev := [XcStart 1 qi gi (len ga); XcWrite gi; XsArrive gi; XsTake 1 (HFSeq.Took qi) (len ga) (len ga + len gi) Reading false; XsAnswer 1 [one_b] false].
Definition get_2 : list xev := [XcArrive t304; XcRead 1 r304 (len t200) (len t200 + len t304) true MSend].
Definition kept1 : list xev := ask_1 ++ [XsWrite t200] ++ get_1 ++ ask_2 ++ [XsWrite t304] ++ get_2.
Ltac yes1 := first [reflexivity | discriminate | left; reflexivity | exact fine_a | exact fine_i | exact text_200 | exact text_304 | intros z; exact (reads_it _ _ _ z text_200) | intros z; exact (reads_it _ _ _ z text_304)
  | apply persists_iff; split; [reflexivity|left; vm_compute; lia] | apply begins_firstn'; vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; lia | intros _; reflexivity | intros X; discriminate X].
Ltac text1 r := match r with r200 => constr:(t200) | r304 => constr:(t304) end.
Ltac go1 e := match goal with R : XRun ?c ?d ?t ?b |- _ => let X := fresh "X" in let b' := eval vm_compute in (xapply e b) in assert (X : XStep c d b e b');
  [match b with (?k, ?s) => match e with
    | XcStart _ ?q _ _ => refine (x_start c d k s q _ _ _ _ _ _ _)
    | XcWrite ?v => refine (x_write c d k s v _ _ _ _)
    | XcArrive ?y => refine (x_arrive c d k s y _ _ _)
    | XcRead _ ?r _ _ _ _ => let q := eval cbn [hd c_wait] in (hd qa (c_wait k)) in let u := text1 r in refine (x_read c d k s q _ r u [] _ _ _ _ _ _ _ _)
    | XsArrive ?y => refine (x_sarrive c d k s y _ _ _)
    | XsTake _ (HFSeq.Took ?q) _ _ _ _ => refine (x_take c d k s q _ _ _ _ _ _ _ _)
    | XsAnswer _ [?g] _ => let g' := eval cbv delta [one_a one_b] in g in match g' with mkRinst _ _ ?r ?u _ => refine (x_answer c d k s _ r u _ _ _ _ _ _ _ _ _ _) end
    | XsWrite ?v => refine (x_swrite c d k s v _ _ _ _)
    end end; yes1|let R' := fresh "R" in pose proof (XR_step _ _ _ _ _ _ R X) as R'; clear R X; cbn [app] in R'] end.
Lemma kept_run1 : exists b, XRun cl2 origin2 kept1 b.
Proof.
  assert (R : XRun cl2 origin2 [] jfresh) by constructor. let j := eval cbv in jfresh in change jfresh with j in R.
  unfold kept1, ask_1, get_1, ask_2, get_2. cbn [app].
  go1 (XcStart 0 qa ga 0). go1 (XcWrite ga). go1 (XsArrive ga). go1 (XsTake 0 (HFSeq.Took qa) 0 (len ga) Reading false). go1 (XsAnswer 0 [one_a] false). go1 (XsWrite t200).
  go1 (XcArrive t200). go1 (XcRead 0 r200 0 (len t200) true MSend).
  go1 (XcStart 1 qi gi (len ga)). go1 (XcWrite gi). go1 (XsArrive gi). go1 (XsTake 1 (HFSeq.Took qi) (len ga) (len ga + len gi) Reading false). go1 (XsAnswer 1 [one_b] false). go1 (XsWrite t304).
  go1 (XcArrive t304). go1 (XcRead 1 r304 (len t200) (len t200 + len t304) true MSend).
  match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end.
Qed.

(** It conforms, whatever reading is taken and at any level. *)
Lemma kept_base : Base LShould cl2 origin2 kept1.
Proof. pose proof (closed_run _ _ _ kept_run1) as X. apply base_of; try exact I; [exact X|reflexivity|]. apply (xrun_refusal _ _ _ _ X). intros i st f. vm_compute. destruct i as [|[|[|i]]]; discriminate. Qed.
Lemma kept_client : ClientStrict kept1.
Proof.
  unfold ClientStrict. vm_compute. repeat apply Forall_cons; try apply Forall_nil; intros (i & r & a & z & m & E & S & _); try discriminate E.
  all: injection E as <- <- <- <- <-; vm_compute in S; discriminate S.
Qed.
Theorem kept_conf Ls Lc si ci : Conf Ls Lc si ci cl2 origin2 kept1.
Proof.
  destruct si as [z h]. pose proof (local_of _ _ _ (closed_run _ _ _ kept_run1)) as S. apply bare_conf; [exact kept_base| | |].
  - apply (no_idle _ _ _ S). intros j f a e md b I0. cbn in I0. repeat destruct I0 as [I0|I0]; try discriminate I0; exact I0.
  - apply bare_of; [|exact (take_once _ _ S)]. intros g Ig. unfold kept1, ask_1, get_1, ask_2, get_2, gens in Ig. cbn [sevs filter server_ev flat_map ev_gens app] in Ig. destruct Ig as [<-|[<-|[]]]; right.
    + exists qa, [XsArrive ga], 0, (len ga), Reading, false. eexists. reflexivity.
    + exists qi, [XsArrive ga; XsTake 0 (HFSeq.Took qa) 0 (len ga) Reading false; XsAnswer 0 [one_a] false; XsWrite t200; XsArrive gi], (len ga), (len ga + len gi), Reading, false. eexists. reflexivity.
  - destruct ci; [intros n e _; exact I|]. exact (proj1 (crule_part Strict kept1) kept_client).
Qed.

(** ** The record of it: what each octet was made for, and used for *)
Definition made_for (n z : nat) : list rev1 := map (fun _ => RMake (Some n)) (seq 0 z).
Definition used_for (n a z : nat) : list rev1 := map (fun p => RTake p n) (seq a z).
Definition first1 : list rev1 := map ROf ask_1 ++ made_for 0 (len t200) ++ [RWrite t200 (seq 0 (len t200))] ++ map ROf get_1 ++ used_for 0 0 (len t200).
Definition next1 : list rev1 := map ROf ask_2 ++ made_for 1 (len t304) ++ [RWrite t304 (seq (len t200) (len t304))] ++ map ROf get_2 ++ used_for 1 (len t200) (len t304).
Definition reuse1 : list rev1 := first1 ++ next1.
Lemma reuse1_conn : conn reuse1 = kept1. Proof. vm_compute. reflexivity. Qed.
Lemma told_ofs t l : TRLinkHist.Told t -> forallb (fun e => negb (writes e)) l = true -> TRLinkHist.Told (t ++ map ROf l).
Proof.
  revert t. induction l as [|e l IH]; intros t T F; [now rewrite app_nil_r|]. cbn in F. apply andb_true_iff in F as [F1 F2]. change (map ROf (e :: l)) with ([ROf e] ++ map ROf l). rewrite app_assoc. apply IH; [|exact F2].
  apply TRLinkHist.T_of; [exact T|]. destruct (writes e); [discriminate F1|reflexivity].
Qed.
Lemma told_uses t n z : forall a, TRLinkHist.Told t -> (forall p, a <= p < a + z -> exists i, Filed_as (conn t) p i) -> Begun1 n (conn t) -> TRLinkHist.Told (t ++ used_for n a z).
Proof.
  revert t. induction z as [|z IH]; intros t a T F Bg; [unfold used_for; cbn; now rewrite app_nil_r|]. change (used_for n a (S z)) with ([RTake a n] ++ used_for n (S a) z). rewrite app_assoc.
  assert (C : conn (t ++ [RTake a n]) = conn t) by (rewrite conn_app; apply app_nil_r). apply IH; [apply TRLinkHist.T_take; [exact T|apply F; lia|exact Bg]|rewrite C; intros p L; apply F; lia|now rewrite C].
Qed.
Lemma told_write t v a : TRLinkHist.Told t -> a + len v <= len (makes t) -> TRLinkHist.Told (t ++ [RWrite v (seq a (len v))]).
Proof. intros T L. apply TRLinkHist.T_write; [exact T|apply length_seq|]. apply Forall_forall. intros k J. apply in_seq in J. lia. Qed.
Lemma told_made t n z : TRLinkHist.Told t -> Begun1 n (conn t) -> TRLinkHist.Told (t ++ made_for n z).
Proof. intros T Bg. apply (TRLinkHist.told_makes t (fun _ => Some n)); [exact T|]. intros p j _ [= <-]. exact Bg. Qed.
Ltac le_now := apply Nat.leb_le; vm_compute; reflexivity.
Ltac lt_now := apply Nat.ltb_lt; vm_compute; reflexivity.
Theorem reuse1_run : exists b, RRun (std origin2) cl2 origin2 reuse1 b.
Proof.
  destruct kept_run1 as (b & R). exists b. apply TRLinkHist.told_run; [|rewrite reuse1_conn; exact (proj2 (run_std _ _ _ _) R)]. unfold reuse1, first1, next1. rewrite !app_assoc.
  apply told_uses; [|intros p L; exists 1, (len t200), (len t200 + len t304), true, false; split; [vm_compute; tauto|exact L]|lt_now].
  apply told_ofs; [|reflexivity]. apply told_write; [|le_now]. apply told_made; [|lt_now]. apply told_ofs; [|reflexivity].
  apply told_uses; [|intros p L; exists 0, 0, (len t200), true, false; split; [vm_compute; tauto|exact L]|lt_now].
  apply told_ofs; [|reflexivity]. apply told_write; [|le_now]. apply told_made; [|lt_now]. apply (told_ofs []); [constructor|reflexivity].
Qed.
Lemma all_right t : forallb (fun e => match e with RTake p n => match nth_error (labels t) p with Some k => match nth_error (makes t) k with Some (Some j) => j =? n | _ => false end | None => true end | _ => true end) t = true -> ~ Astray t.
Proof.
  intros F (p & n & k & T & O & N). apply (proj1 (forallb_forall _ _) F) in T. cbv beta iota in T. unfold Octet in O. rewrite O in T. apply N. unfold Right. destruct (nth_error (makes t) k) as [[j|]|]; try discriminate T. apply Nat.eqb_eq in T as ->. reflexivity.
Qed.
Theorem reuse1_trusted : Trusted_of (std origin2) cl2 origin2 Http1 reuse1.
Proof.
  destruct reuse1_run as (b & R). destruct (conf_fine LMust LMust (mkS WSend HSent) CFiles cl2 origin2 kept1 eq_refl) as (W & _ & _); [vm_compute; reflexivity|apply kept_conf|].
  split; [|exact I]. split.
  - intros V. apply (viol_is cl2 origin2 _ _ R) in V; [|rewrite reuse1_conn; exact W]. revert V. apply all_right. vm_compute. reflexivity.
  - change (~ FSCandState.Unsettled (conn reuse1)). rewrite reuse1_conn. apply settled_full. intros g Ig. vm_compute in Ig. destruct Ig as [<-|[<-|[]]]; le_now.
Qed.

(** ** The exchanges *)
Definition http_ : bytes := B "http".
Definition ask1_a : request := mkRequest (B "GET") (B "http://a/a") (1, 1) [(B "Host", B "a")] [] [].
Definition ask1_if : request := mkRequest (B "GET") (B "http://a/a") (1, 1) [(B "Host", B "a"); (B "If-None-Match", tag1)] [] [].
Definition ex1_a := Exch ask1_a (mkResp 200 (rsp_fields r200) (B "hi")) 5 10.
Definition ex1_if := Exch ask1_if (mkResp 304 (rsp_fields r304) []) 11 12.
Local Abbreviation R1 := (reads1 (std origin2) cl2 origin2 http_).
Definition k1 : nat := len first1.
Lemma reads_there n w a z m : In (XcRead n w a z true m) (conn reuse1) -> (n = 0 /\ w = r200 /\ a = 0 /\ z = len t200) \/ (n = 1 /\ w = r304 /\ a = len t200 /\ z = len t200 + len t304).
Proof. rewrite reuse1_conn. unfold kept1, ask_1, get_1, ask_2, get_2. cbn [app In]. intros I. repeat (destruct I as [I|I]; [try discriminate I; injection I as <- <- <- <- _; tauto|]). destruct I. Qed.
Lemma read_0 : In (XcRead 0 r200 0 (len t200) true MSend) (conn reuse1). Proof. rewrite reuse1_conn. unfold kept1, ask_1, get_1, ask_2, get_2. cbn [app In]. tauto. Qed.
Lemma read_1 : In (XcRead 1 r304 (len t200) (len t200 + len t304) true MSend) (conn reuse1). Proof. rewrite reuse1_conn. unfold kept1, ask_1, get_1, ask_2, get_2. cbn [app In]. tauto. Qed.
Lemma asked_late a b : reuse1 = a ++ b -> Begun1 1 (conn a) -> k1 <= len a.
Proof.
  intros E G. destruct (le_lt_dec k1 (len a)) as [L|L]; [exact L|]. exfalso. assert (F : first1 = a ++ firstn (k1 - len a) b).
  { transitivity (firstn k1 reuse1); [unfold reuse1, k1; now rewrite firstn_app, firstn_all, Nat.sub_diag, app_nil_r|]. now rewrite E, firstn_app, (firstn_all2 a) by lia. }
  assert (N : len (begun (conn first1)) = 1) by (vm_compute; reflexivity). rewrite F, conn_app, TRLinks.begun_app, length_app in N. unfold Begun1 in G. lia.
Qed.
Lemma used_soon a b p : reuse1 = a ++ RTake p 0 :: b -> len a < k1.
Proof.
  intros E. destruct (le_lt_dec k1 (len a)) as [L|L]; [exfalso|exact L]. assert (F : forallb (fun e => match e with RTake _ n => negb (n =? 0) | _ => true end) next1 = true) by (vm_compute; reflexivity).
  assert (Q : next1 = skipn (k1 - 0) reuse1) by (rewrite Nat.sub_0_r; unfold reuse1, k1; now rewrite skipn_app, skipn_all, Nat.sub_diag). rewrite Q, Nat.sub_0_r, E, skipn_app in F. replace (k1 - len a) with 0 in F by lia. rewrite forallb_app in F. apply andb_true_iff in F as [_ F]. discriminate F.
Qed.
Lemma used_in n a z : incl (used_for n a z) reuse1 -> forall p, a <= p < a + z -> Takes reuse1 p n.
Proof. intros I p L. apply I. unfold used_for. apply in_map_iff. exists p. split; [reflexivity|apply in_seq; lia]. Qed.
Lemma log1_first : SKCacheLink.Log _ R1 reuse1 (clock_ k1) 0 ex1_a.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exists (mkQinst 0 qa ga 0). split; vm_compute; reflexivity.
  - exists r200, 0, (len t200), MSend. split; [exact read_0|reflexivity].
  - exists tt, 0, r200, 0, (len t200), MSend. split; [exact read_0|]. split; [lia|lt_now].
  - intros [] p (w & a & z & m & J & L). apply reads_there in J as [(_ & _ & -> & ->)|(X & _)]; [|discriminate X]. refine (used_in 0 0 (len t200) _ p L). intros e J. unfold reuse1, first1. rewrite !in_app_iff. tauto.
  - intros a b _ _. cbn. unfold SKCacheLinkEx.clock_. destruct (_ <? _); lia.
  - intros a e b s p E -> _. apply used_soon in E. etransitivity; [apply Nat.eq_le_incl, SKCacheLinkEx.clock_lo; exact E|cbn; lia].
Qed.
Lemma log1_next : SKCacheLink.Log _ R1 reuse1 (clock_ k1) 1 ex1_if.
Proof.
  split; [|split; [|split; [|split; [|split]]]].
  - exists (mkQinst 1 qi gi (len ga)). split; vm_compute; reflexivity.
  - exists r304, (len t200), (len t200 + len t304), MSend. split; [exact read_1|reflexivity].
  - exists tt, (len t200), r304, (len t200), (len t200 + len t304), MSend. split; [exact read_1|]. split; [apply Nat.le_refl|lt_now].
  - intros [] p (w & a & z & m & J & L). apply reads_there in J as [(X & _)|(_ & _ & -> & ->)]; [discriminate X|]. refine (used_in 1 (len t200) (len t304) _ p L). intros e J. unfold reuse1, next1. rewrite !in_app_iff. tauto.
  - intros a b E G. pose proof (asked_late a b E G) as L. etransitivity; [|apply Nat.eq_le_incl; symmetry; apply SKCacheLinkEx.clock_hi; exact L]. cbn. lia.
  - intros a e b s p _ _ _. cbn. unfold SKCacheLinkEx.clock_. destruct (_ <? _); lia.
Qed.
Definition tg_1 := match target_of ask1_a with Some t => t | None => HFCacheRangeEx.root_uri end.
Lemma pair1 : Plain_pair ex1_a ex1_if tg_1.
Proof.
  constructor; try (vm_compute; reflexivity).
  - repeat (split; [reflexivity|]). intros n N. change (field_values n [(B "Host", B "a"); (B "If-None-Match", tag1)] = field_values n [(B "Host", B "a")]). unfold field_values. cbn [filter map fst snd].
    assert (Z : bytes_eqb (lower (B "If-None-Match")) n = false); [|rewrite Z; reflexivity]. destruct (bytes_eqb _ _) eqn:E; [|reflexivity]. destruct N. apply bytes_eqb_eq in E. subst n. vm_compute. tauto.
  - repeat split; vm_compute; reflexivity.
  - cbv zeta. repeat split; vm_compute; reflexivity.
Qed.

(** ** What was made there *)
Fixpoint spots1 (n : nat) (t : list rev1) : list (option nat * nat) := match t with [] => [] | RMake src :: r => (src, n) :: spots1 (S n) r | _ :: r => spots1 (S n) r end.
Lemma spots1_at src b : forall a n, nth_error (spots1 n (a ++ RMake src :: b)) (len (makes a)) = Some (src, n + len a).
Proof. induction a as [|e a IH]; intros n; [cbn; now rewrite Nat.add_0_r|]. replace (n + len (e :: a)) with (S n + len a) by (cbn; lia). destruct e; exact (IH (S n)). Qed.
Lemma made_spot t k j t0 : Mk R1 t k j t0 -> nth_error (spots1 0 t) k = Some (Some j, len t0).
Proof. intros (b & -> & <-). exact (spots1_at (Some j) b t0 0). Qed.
Theorem made1_known q time a : Gen _ R1 reuse1 (clock_ k1) q time a -> (q = ask1_a /\ time = 6 /\ a = x_ans ex1_a) \/ (q = ask1_if /\ time = 11 /\ a = x_ans ex1_if).
Proof.
  intros (j & n & m & [] & p & k & t0 & (y & Ny & ->) & (w & x & z & m' & J & ->) & (w' & x' & z' & m'' & J' & L) & F & O & M & -> & _). apply made_spot in M.
  apply reads_there in J as [(-> & -> & _)|(-> & -> & _)]; apply reads_there in J' as [(Q & _ & -> & ->)|(Q & _ & -> & ->)]; try discriminate Q; clear Q.
  - left. assert (p = 0) as ->. { pose proof (F 0 ltac:(exists r200, 0, (len t200), MSend; split; [exact read_0|split; [lia|lt_now]])). lia. }
    assert (k = 0) as -> by (vm_compute in O; injection O as <-; reflexivity). vm_compute in M. injection M as <- Lt. vm_compute in Ny. injection Ny as <-.
    split; [vm_compute; reflexivity|]. split; [|reflexivity]. etransitivity; [exact (f_equal (clock_ k1) (eq_sym Lt))|vm_compute; reflexivity].
  - right. assert (p = len t200) as ->. { pose proof (F (len t200) ltac:(exists r304, (len t200), (len t200 + len t304), MSend; split; [exact read_1|split; [apply Nat.le_refl|lt_now]])). lia. }
    assert (k = len t200) as -> by (vm_compute in O; injection O as <-; vm_compute; reflexivity). vm_compute in M. injection M as <- Lt. vm_compute in Ny. injection Ny as <-.
    split; [vm_compute; reflexivity|]. split; [|reflexivity]. etransitivity; [exact (f_equal (clock_ k1) (eq_sym Lt))|vm_compute; reflexivity].
Qed.

Local Abbreviation all1 := (fun _ : unit => Http1).
Local Abbreviation rule_ := (std origin2).
Definition seen1 := Seen_ rule_ cl2 origin2 FSH3Entry.base3 unit all1 (fun _ => http_) (fun _ => reuse1) (fun _ => clock_ k1).
Definition made1 := Made_ rule_ cl2 origin2 FSH3Entry.base3 unit all1 (fun _ => http_) (fun _ => reuse1) (fun _ => clock_ k1).
Local Abbreviation notes_ := (two_notes (tt, 0) (tt, 1) ex1_a ex1_if tg_1).
Local Abbreviation item_ := (first_item (tt, 0) ex1_a tg_1).
Local Abbreviation item' strict := (next_item strict (tt, 0) (tt, 1) ex1_a ex1_if tg_1).
(** As [SKCacheLinkEx.confirmed_then_written]. *)
Theorem confirmed1 strict : (forall Ls Lc si ci, Conf Ls Lc si ci cl2 origin2 (conn reuse1)) /\ Runs_ rule_ cl2 origin2 unit all1 (fun _ => reuse1) /\ Trusted_all rule_ cl2 origin2 unit all1 (fun _ => reuse1) /\ Clocks unit (fun _ => clock_ k1) /\
  True_made (written 13) 2027 made1 /\ Plain_world (written 13) /\ Strong_world (written 13) /\
  run seen1 (fun _ _ => False) SKReuseEx.rl SKReuseEx.sure HFCacheRangeEx.no_extensions strict notes_ 12 [item' strict] /\
  Leave (fun _ _ => False) SKReuseEx.rl strict notes_ 14 [item' strict] ask1_a item_ (Cache.s_resp (new_st ex1_a ex1_if)) (Checked_ 12 (tt, 1)) /\ Full_get item_ /\
  it_body item_ = B "hi" /\ written 13 11 ask1_a = Some old_ /\ written 13 14 ask1_a = Some new_.
Proof.
  destruct (asked_again seen1 (fun _ _ => False) strict (tt, 0) (tt, 1) ex1_a ex1_if tg_1 14 pair1 log1_first log1_next ltac:(cbn; lia)) as (Ru & Lv & Fu).
  split; [intros; rewrite reuse1_conn; apply kept_conf|]. split; [intros c; split; [exact reuse1_run|exact I]|]. split; [intros c; exact reuse1_trusted|]. split; [intros c; apply SKCacheLinkEx.clock_ok|].
  split; [|split; [apply written_plain|split; [apply written_strong|split; [exact Ru|split; [exact Lv|split; [exact Fu|split; [reflexivity|split; reflexivity]]]]]]].
  intros q g a (c & G). apply made1_known in G as [(-> & -> & ->)|(-> & -> & ->)].
  - split; [|discriminate]. intros _ _. exists old_. split; [reflexivity|]. split; [|reflexivity]. intros e T. vm_compute in T. injection T as <-. reflexivity.
  - split; [discriminate|]. intros _. exists old_. split; [reflexivity|]. split; [|vm_compute; reflexivity]. intros e T. vm_compute in T. injection T as <-. reflexivity.
Qed.
