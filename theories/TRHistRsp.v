(** * SD-2.0-X-A: a response passed on without its own framing (PH-43)

    A gateway takes what an application gives it for the content of one
    response, and passes it on with the framing fields the application
    wrote, whatever they say (F-246, S43-1).  The client reads by those
    fields, and what is left is its next response (F-247).

    - [passes]: the rule of [HXReply.srule] for it: a final response in
      just the octets [RSer.rser] gives, besides all that HF allows;
    - [M_unframed]: the mechanism, with the octets: what was given is one
      response to its sender; the client ends it earlier, where its fields
      say, and reads the rest for the response to its next request;
    - [unframed], [unframed_d]: in every execution it breaks the core, and
      is a desync by the definition that does not know the core;
    - [zero_run]: the length says 0; [coded_run]: both fields are there and
      the chunked coding ends at once.  In the first the client reads by
      HF's own rule; in the second it goes on with the connection
      ([stays]), where HF's would close it;
    - [taken_for_next]: in both a unit of the first response is taken for
      part of the answer to the second request ([D_consumption]). *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Sound Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv TRBook TRCommon TRHop TRDesync TRHistMech TRHistEx TRHistPart TRHistDesync HXWrite HXReply HXOrder HXOrderEx.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The mechanism *)
Definition M_unframed (t : list xev) : Prop := exists g z i r z' fin fin' m m' r1, In g (gens t) /\ ri_text g = rser (ri_rsp g) /\
  (field_values s_content_length (rsp_fields (ri_rsp g)) <> [] \/ field_values s_transfer_encoding (rsp_fields (ri_rsp g)) <> []) /\
  In (XcRead i r1 (ri_at g) z fin m) t /\ rsp_fields r1 = rsp_fields (ri_rsp g) /\ ri_at g < z /\ In (XcRead (S i) r z z' fin' m') t /\ z < z' <= stop g /\ z < wrote_ t.
Lemma unframed_inside t : M_unframed t -> M_second_inside t.
Proof.
  intros (g & z & i & r & z' & fin & fin' & m & m' & r1 & Ig & _ & _ & I1 & _ & L & I2 & L2 & W). exists g, z, (S i), r, z', fin', m'.
  split; [exists i, r1, fin, m; split; [exact Ig|]; split; [exact I1|lia]|]. split; [exact I2|exact L2].
Qed.
Theorem unframed t : M_unframed t -> ~ Core (Wire t).
Proof. intros H. exact (second_inside _ (unframed_inside _ H)). Qed.
Theorem unframed_d t : M_unframed t -> Desync (deeds1 t).
Proof. intros H. exact (second_inside_d _ (unframed_inside _ H)). Qed.

(** ** The gateway *)
Definition passes (d : scfg) : srule := mkSrule (fun v a ps cl => sr_answer (sstd d) v a ps cl \/ exists r, ps = [(r, rser r)] /\ interim (rsp_status r) = false /\ cl = false) (sr_switch (sstd d)) (sr_early (sstd d)).
(** A client that goes on with the connection after a response with both
    fields; HF's own closes it then. *)
Definition stays : krule := mkKrule (fun e q x r z ck => ClientSays RoleUA e (req_method q) x (CRead r z ck) \/ ck = CKeep /\ ClientSays RoleUA e (req_method q) x (CRead r z CClose)) (kr_skip (kstd cl2)).
Definition gw (h : krule) : rules := mkRules strictly (std origin2) h (passes origin2) lstd.
Section Gateway.
Variable h : krule.
Hypothesis Hh : KWithin (kstd cl2) h.
Lemma gw_more : GWithin (ghf cl2 origin2) (gw h).
Proof.
  split; [exact (fun q u H => H)|]. split; [exact (conj (fun _ _ _ _ _ H => H) (conj (fun _ _ H => H) (fun _ _ _ H => H)))|]. split; [exact Hh|]. split; [|exact (conj (fun _ _ _ H => H) (conj (fun _ _ _ H => H) (fun _ _ _ H => H)))].
  split; [intros v en ps cl H; now left|]. split; [intros v en ps H; exact H|intros v q p cl H; exact H].
Qed.
Lemma gw_step t b e b' : GRun (gw h) cl2 origin2 t b -> XStep cl2 origin2 b e b' -> GRun (gw h) cl2 origin2 (t ++ [e]) b'.
Proof.
  intros R X. assert (K : len (s_in (snd b)) <= len (s_all (snd b))) by (destruct (reply_before _ _ _ _ _ R) as (_ & E & _); apply (f_equal (@List.length _)) in E; rewrite length_skipn in E; lia).
  econstructor; [exact R|]. exact (gstep_more _ _ _ _ _ _ _ gw_more (ghf_step _ _ _ _ _ X K)).
Qed.
Lemma gw_gives t k s r : GRun (gw h) cl2 origin2 t (k, s) -> s_write s = WOpen -> s_left s = [] -> s_pre s = [] -> s_done s < len (s_log s) -> interim (rsp_status r) = false -> Begins (s_all s) (c_out k) ->
  let e := XsAnswer (s_done s) [mkRinst (s_done s) 0 r (rser r) (len (s_out s))] false in GRun (gw h) cl2 origin2 (t ++ [e]) (xapply e (k, s)).
Proof.
  intros R W L P D F B e. econstructor; [exact R|]. split; [|split; [exact B|reflexivity]]. split; [split; [exact L|split; [reflexivity|cbn; rewrite P; reflexivity]]|]. split; [exact W|].
  destruct (nth_error (s_log s) (s_done s)) as [a|] eqn:N; [|apply nth_error_None in N; cbn in D; lia]. exists a. split; [exact N|]. right. exists r. auto.
Qed.

Lemma gw_reads t k s q os r u z : GRun (gw h) cl2 origin2 t (k, s) -> reads k -> c_wait k = q :: os -> c_in k = u ++ z -> u <> [] -> len (c_in k) <= len (c_all k) -> is_final q r = true ->
  kr_read h (c_end k) q (u ++ z) r z CKeep -> Begins (c_all k) (s_out s) ->
  let e := XcRead (c_owner k) r (kpos k) (kpos k + len u) true (after_final q (c_mode k)) in GRun (gw h) cl2 origin2 (t ++ [e]) (xapply e (k, s)).
Proof.
  intros R Rd W I Nu L F Cs Bg e. econstructor; [exact R|]. assert (E : skipn (kpos k + len u - kpos k) (c_in k) = z) by (rewrite I; replace (kpos k + len u - kpos k) with (len u) by lia; rewrite skipn_app, skipn_all, Nat.sub_diag; reflexivity).
  split; [|split; [exact Bg|reflexivity]]. split; [split; reflexivity|]. split; [cbn [fst]; unfold kpos; rewrite I, length_app in *; destruct u; [congruence|cbn [length] in *; lia]|]. split; [exact Rd|].
  exists q, os, CKeep. split; [exact W|]. split; [cbn [fst] in *; rewrite E, I; exact Cs|]. split; [symmetry; exact F|reflexivity].
Qed.
End Gateway.
Lemma hf_fits : KWithin (kstd cl2) (kstd cl2). Proof. exact (conj (fun _ _ _ _ _ _ H => H) (fun _ _ _ _ _ H => H)). Qed.
Lemma stays_fits : KWithin (kstd cl2) stays. Proof. exact (conj (fun _ _ _ _ _ _ H => or_introl H) (fun _ _ _ _ _ H => H)). Qed.

(** ** The octets *)
Definition f0 : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "0")] ok3 [].
Definition f1 : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "46"); (B "Transfer-Encoding", B "chunked")] (B "0" ++ crlf ++ crlf ++ ok3) [].
Definition f0' : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "0")] [] [].
Definition f1' : response := mkResponse (1, 1) 200 (B "OK") [(B "Content-Length", B "46"); (B "Transfer-Encoding", B "chunked")] [] [].
Definition n0 := len (rser f0) - len ok3. Definition n1 := len (rser f1) - len ok3.
Definition forged (f f' : response) (n : nat) : list xev := [XcStart 0 qa ga 0; XcWrite ga; XcStart 1 qb gb (len ga); XcWrite gb; XsArrive (ga ++ gb);
  XsTake 0 (Took qa) 0 (len ga) Reading false; XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false;
  XsAnswer 0 [mkRinst 0 0 f (rser f) 0] false; XsWrite (rser f); XcArrive (rser f); XcRead 0 f' 0 n true MSend; XcRead 1 ok3_r n (n + len ok3) true MSend].
Definition zero_ := forged f0 f0' n0.
Definition coded_ := forged f1 f1' n1.
(** By the length, as HF has it; by the coding, but HF's reader closes the
    connection then, and has no next response. *)
Lemma f0_reads : ClientSays RoleUA EOpen (B "GET") (rser f0) (CRead f0' ok3 CKeep).
Proof. apply CS_read. apply (resp_exec_sound rlenient false 400). vm_compute. reflexivity. Qed.
Lemma f1_reads : ClientSays RoleUA EOpen (B "GET") (rser f1) (CRead f1' ok3 CClose).
Proof. apply CS_read. apply (resp_exec_sound rlenient false 400). vm_compute. reflexivity. Qed.

(** ** Reached *)
Ltac ge h F e := match goal with R : GRun _ _ _ ?t ?b |- _ => let X := fresh "X" in ev X cl2 origin2 b e; let R' := fresh "R" in pose proof (gw_step h F _ _ _ _ R X) as R'; clear R X end.
Ltac settle R := match type of R with GRun ?g ?c ?d ?t ?b => let b2 := eval vm_compute in b in change (GRun g c d t b2) in R end.
Ltac gg h f := match goal with R : GRun _ _ _ ?t (?k, ?s) |- _ => let R' := fresh "R" in
  pose proof (gw_gives h t k s f R eq_refl eq_refl eq_refl ltac:(vm_compute; lia) eq_refl ltac:(apply begins_firstn'; vm_compute; reflexivity)) as R'; clear R; cbn zeta in R'; settle R' end.
Ltac gr h q os r n H := match goal with R : GRun _ _ _ ?t (?k, ?s) |- _ => let u := eval vm_compute in (firstn n (c_in k)) in let z := eval vm_compute in (skipn n (c_in k)) in let R' := fresh "R" in
  pose proof (gw_reads h t k s q os r u z R ltac:(left; reflexivity) eq_refl ltac:(vm_compute; reflexivity) ltac:(discriminate) ltac:(vm_compute; lia) ltac:(vm_compute; reflexivity) H ltac:(apply begins_firstn'; vm_compute; reflexivity)) as R';
  clear R; cbn zeta in R'; settle R' end.
Ltac runs h F f f' n H H' := assert (R : GRun (gw h) cl2 origin2 [] jfresh) by constructor; let j := eval cbv in jfresh in change jfresh with j in R;
  ge h F (XcStart 0 qa ga 0); ge h F (XcWrite ga); ge h F (XcStart 1 qb gb (len ga)); ge h F (XcWrite gb); ge h F (XsArrive (ga ++ gb)); ge h F (XsTake 0 (Took qa) 0 (len ga) Reading false); ge h F (XsTake 1 (Took qb) (len ga) (len ga + len gb) Reading false);
  gg h f; ge h F (XsWrite (rser f)); ge h F (XcArrive (rser f)); gr h qa [qb] f' n H; gr h qb (@nil request) ok3_r (len ok3) H'.
Theorem zero_run : exists b, GRun (gw (kstd cl2)) cl2 origin2 zero_ b.
Proof. runs (kstd cl2) hf_fits f0 f0' n0 f0_reads (ok3_reads RoleUA []). eexists. match goal with R : GRun _ _ _ ?t _ |- _ => replace zero_ with t by (vm_compute; reflexivity); exact R end. Qed.
Theorem coded_run : exists b, GRun (gw stays) cl2 origin2 coded_ b.
Proof.
  runs stays stays_fits f1 f1' n1 (or_intror (ClientSays RoleUA EOpen (B "GET") (rser f1) (CRead f1' ok3 CKeep)) (conj (eq_refl CKeep) f1_reads)) (or_introl (CKeep = CKeep /\ ClientSays RoleUA EOpen (B "GET") (ok3 ++ []) (CRead ok3_r [] CClose)) (ok3_reads RoleUA [])).
  eexists. match goal with R : GRun _ _ _ ?t _ |- _ => replace coded_ with t by (vm_compute; reflexivity); exact R end.
Qed.
Ltac is_ f n := eexists _, n, 0, ok3_r, (n + len ok3), true, true, MSend, MSend, _; split; [now left|]; split; [reflexivity|]; split; [first [left; vm_compute; discriminate|right; vm_compute; discriminate]|];
  split; [do 10 right; now left|]; split; [reflexivity|]; split; [apply Nat.ltb_lt; vm_compute; reflexivity|]; split; [do 11 right; now left|];
  split; [split; [apply Nat.ltb_lt|apply Nat.leb_le]; vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity].
Theorem zero_is : M_unframed zero_. Proof. is_ f0 n0. Qed.
Theorem coded_is : M_unframed coded_ /\ field_values s_content_length (rsp_fields f1) <> [] /\ field_values s_transfer_encoding (rsp_fields f1) <> [].
Proof. split; [is_ f1 n1|split; vm_compute; discriminate]. Qed.

(** ** What it is, and what sees it *)
Lemma next_ f f' n : let t := forged f f' n in nth_error (bk_back (book_of t)) 0 = Some (Some (0, len ga)) -> n < wrote_ t -> n < len (rser f) -> n < n + len ok3 -> D_consumption (deeds1 t).
Proof.
  intros t N W L L3. exists false, 0, (Nat.min (stop (mkRinst 0 0 f (rser f) 0)) (wrote_ t)), Open_, n, (true, 0), 0, 1.
  split; [apply (H_reply_out t (mkRinst 0 0 f (rser f) 0) true false); now left|]. split; [unfold stop; cbn [ri_at ri_text]; lia|].
  split; [apply (H_made t (mkRinst 0 0 f (rser f) 0) true false 0 (len ga)); [now left|exact N]|]. split; [exact (H_asked t 0 (mkQinst 0 qa ga 0) eq_refl)|].
  split; [|discriminate]. apply (H_used t 1 n (n + len ok3) true false); [right; now left|lia].
Qed.
Theorem taken_for_next : D_consumption (deeds1 zero_) /\ D_consumption (deeds1 coded_).
Proof. split; apply next_; first [vm_compute; reflexivity|apply Nat.ltb_lt; vm_compute; reflexivity]. Qed.
Theorem only_line_rsp : Only_line zero_ /\ Only_line coded_.
Proof. split; [apply (only_ _ (unframed _ zero_is))|apply (only_ _ (unframed _ (proj1 coded_is)))]; vm_compute; reflexivity. Qed.
