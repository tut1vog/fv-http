(** * IV1220, IV1221 (file ClientOwn): what the client reads, by itself, is
      what the proxy gave it, message by message

    The client of [ClientRun] takes octets from its connection by the rules of
    RFC 9112, and counts: the first response that is final is for its first
    request, and so on ([HFClientConn.c_owner]).  It knows nothing of the
    proxy.

    [Reads w]: message [i] that it took is the text [i] of the proxy, from
    its first octet to its last; the request that the client counts it for is
    the one that the proxy gave it for ([D.e_no]), and the client takes it
    for final if the proxy does; it never refused one and never threw an
    octet away.

    - [look] (IV1220): what it sees when it looks at its input: all of the
      next text of the proxy, or a proper front part of it;
    - [reads_all] (IV1221): [Reads] holds at each moment of an execution
      that ends in the domain.

    That the two counts agree is proved here, from the order in which the
    proxy writes ([GoodText.rows_proxy]) and from what the client finds in
    the octets.  It is not a premise, and the client's own account
    ([ClientRun.client_facts]) does not use it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Server.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From IVHF Require NgxHF.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require RoleRun.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts.
From IVPair Require Import ClientTexts ClientRun GoodText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module XF := DMNgxProxy.NgxProxyFacts.
Module XL := DMNgxProxy.NgxProxyLife.
Module RR := DMJoint.RoleRun.
Module X := DMNgxProxy.NgxProxy.
Module D := DMNginx.NgxSide.
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation octz := D.octz.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.

Lemma meet_front {T : Type} (a b x y : list T) : a ++ x = b ++ y -> (exists z, a = b ++ z) \/ exists z, z <> [] /\ b = a ++ z.
Proof.
  revert b. induction a as [|t a IH]; intros [|s b] E; cbn in *; [left; exists []; reflexivity|right; exists (s :: b); split; [discriminate|reflexivity]|left; eauto|]. injection E as -> E. destruct (IH _ E) as [(z & ->)|(z & N & ->)]; [left|right]; eauto.
Qed.
Lemma cut_same {T : Type} (a b x y : list T) : len a = len b -> a ++ x = b ++ y -> x = y.
Proof. revert b. induction a as [|t a IH]; intros [|s b] L E; cbn in *; try discriminate L; [exact E|]. injection E as _ E. exact (IH b ltac:(lia) E). Qed.

(** ** One look *)
Definition row (E : list D.out_ev) (i : nat) (e : D.out_ev) : nat * nat * nat * bool := (D.e_no e, upto E i, upto E (S i), D.e_final e).
Record Reads (t : list xev) (k : cconn) (n : D.st) : Prop := mkReads {
  rr_front : HFConn.Begins (c_all k) (D.s_wire n);
  rr_fine : AllFine (c_sent k) n;
  rr_rows : forall i x, nth_error (taken_of t) i = Some x -> exists e, nth_error (D.s_resp n) i = Some e /\ D.e_upto e = D.Whole /\ x = row (D.s_resp n) i e;
  rr_in : exists u, c_all k = u ++ c_in k /\ len u = upto (D.s_resp n) (len (taken_of t));
  rr_owner : c_owner k = nfin (firstn (len (taken_of t)) (D.s_resp n));
  rr_no : forall e, In e t -> match e with XcSkip _ _ _ _ _ _ => False | XcExtra a z => a = z | _ => True end;
  rr_mode : c_mode k <> MSwitched }.
Section LOOK.
Variables (t : list xev) (k : cconn) (n : D.st).
Hypotheses (Rd : Reads t k n) (Ro : Rows n) (Tx : exists w, texts (D.s_resp n) = D.s_wire n ++ w) (Wt : exists done, c_sent k = done ++ c_wait k).
Local Abbreviation E := (D.s_resp n).
Local Abbreviation i := (len (taken_of t)).
Lemma head_waits q : nth_error (c_sent k) (c_owner k) = Some q -> exists os, c_wait k = q :: os.
Proof. destruct Wt as (d & W). rewrite (owner_at _ _ W), W, nth_error_app2, Nat.sub_diag by lia. destruct (c_wait k) as [|q0 os]; [discriminate|]. intros [= ->]. eauto. Qed.
Lemma pos_is : kpos k = upto E i.
Proof. destruct (rr_in _ _ _ Rd) as (u & A & L). unfold kpos. rewrite A, length_app. lia. Qed.
Definition Sees (e : D.out_ev) (q : request) : Prop := exists full code, Text (req_method q) full code /\ D.e_final e = negb (interim_up (Server.offers_upgrade q) code) /\
  ((exists y, D.e_upto e = D.Whole /\ full = D.e_text e /\ c_in k = D.e_text e ++ y) \/ exists y y1, y <> [] /\ full = c_in k ++ y /\ D.e_text e = c_in k ++ y1).
(** IV1220 *)
Theorem look : c_in k <> [] -> exists e q os, nth_error E i = Some e /\ c_wait k = q :: os /\ D.e_no e = c_owner k /\ Sees e q.
Proof.
  intros Ne. destruct Rd as [(v & Fr) Fi _ (u & Al & Lu) Ow _ _]. destruct Tx as (w & Tw). rewrite Fr, Al in Tw.
  destruct (nth_error E i) as [e|] eqn:Ee.
  2:{ exfalso. apply nth_error_None in Ee. unfold upto in Lu. rewrite firstn_all2 in Lu by exact Ee. apply (f_equal (@length _)) in Tw. rewrite !length_app in Tw. destruct (c_in k); [exact (Ne eq_refl)|cbn in Tw; lia]. }
  pose proof (rw_no _ Ro _ _ Ee) as No. rewrite <- Ow in No. destruct (Fi _ _ Ee) as (q & Eq & Fe). rewrite No in Eq. destruct (head_waits q Eq) as (os & Wo). exists e, q, os. split; [reflexivity|]. split; [exact Wo|]. split; [exact No|].
  rewrite (texts_at _ _ _ Ee), <- !app_assoc in Tw. symmetry in Tw. apply cut_same in Tw; [|exact Lu].
  assert (W : D.e_upto e = D.Whole -> (exists y, D.e_upto e = D.Whole /\ D.e_text e = D.e_text e /\ c_in k = D.e_text e ++ y) \/ exists y y1, y <> [] /\ D.e_text e = c_in k ++ y /\ D.e_text e = c_in k ++ y1).
  { intros Wh. destruct (meet_front _ _ _ _ Tw) as [(z & Z)|(z & Nz & Z)]; [left; eauto|right; exists z, z; auto]. }
  destruct (D.e_final e) eqn:Fn.
  - destruct Fe as (r & w0 & Ok & Tn & Tr & Wh & Nw). exists (O.resp_text (req_method q) r), (O.r_code r). split; [exact (resp_reads _ _ Ok Tn)|]. split; [rewrite Fn, final_code; [reflexivity|exact (proj1 (O.ro_code _ Ok))]|].
    destruct (D.e_upto e) eqn:Up.
    2:{ rewrite (Wh eq_refl), app_nil_r in Tr. rewrite Tr. exact (W eq_refl). }
    all: right; pose proof (rw_last _ Ro _ _ Ee ltac:(congruence)) as La; rewrite La, skipn_all, app_nil_r in Tw; exists ((v ++ w) ++ w0), (v ++ w); split; [intros Q; apply app_eq_nil in Q as (_ & Q); exact (Nw ltac:(discriminate) Q)|]; split; [rewrite Tr, <- Tw, <- app_assoc; reflexivity|symmetry; exact Tw].
  - destruct Fe as (Ts & Wh). exists D.s100, 100. split; [exact (hundred_reads _)|]. split; [rewrite Fn, hundred_interim; reflexivity|]. rewrite <- Ts. exact (W Wh).
Qed.
End LOOK.

(** ** The client goes on *)
Section CLIENT.
Variables (c : ccfg) (t : list xev) (k : cconn) (n : D.st) (e : xev).
Hypotheses (Rd : Reads t k n) (Ro : Rows n) (Tx : exists w, texts (D.s_resp n) = D.s_wire n ++ w) (Wt : exists done, c_sent k = done ++ c_wait k).
Hypotheses (St : Kstep c e k) (Fr : HFConn.Begins (c_all (kapply e k)) (D.s_wire n)).
Theorem reads_client : Reads (t ++ [e]) (kapply e k) n.
Proof.
  destruct St as (Se & Oc & Fa). pose proof (look t k n Rd Ro Tx Wt) as Lk. pose proof (pos_is t k n Rd) as Ps.
  assert (No : (forall e0, In e0 t -> match e0 with XcSkip _ _ _ _ _ _ => False | XcExtra a z => a = z | _ => True end) -> match e with XcSkip _ _ _ _ _ _ => False | XcExtra a z => a = z | _ => True end ->
    forall e0, In e0 (t ++ [e]) -> match e0 with XcSkip _ _ _ _ _ _ => False | XcExtra a z => a = z | _ => True end) by (intros A B e0 I; apply in_app_or in I as [I|[<-|[]]]; [exact (A _ I)|exact B]).
  destruct Rd as [Bg Fi Rw (u & Al & Lu) Ow N0 Mo].
  assert (Q : taken_ev e = [] -> (exists x, c_sent (kapply e k) = c_sent k ++ x) -> (exists u', c_all (kapply e k) = u' ++ c_in (kapply e k) /\ len u' = len u) -> c_owner (kapply e k) = c_owner k -> match e with XcSkip _ _ _ _ _ _ => False | XcExtra a z => a = z | _ => True end -> c_mode (kapply e k) <> MSwitched -> Reads (t ++ [e]) (kapply e k) n).
  { intros Q1 (x & Q2) (u' & Q3 & Q4) Q5 Q6 Q7. split; rewrite ?taken_snoc, ?Q1, ?app_nil_r; try assumption.
    - intros i x0 E. rewrite Q2. exact (fine_grows _ _ _ (Fi i x0 E)).
    - exists u'. split; [exact Q3|congruence].
    - congruence.
    - exact (No N0 Q6). }
  assert (Sm : exists x, c_sent k = c_sent k ++ x) by (exists []; symmetry; apply app_nil_r).
  destruct e; try discriminate Se; cbn [KOccurs xfacts fst snd] in Oc, Fa.
  - apply Q; try reflexivity; [exact Sm| |exact Mo]. exists u. split; [cbn; rewrite Al, <- app_assoc; reflexivity|reflexivity].
  - apply Q; try reflexivity; [exact Sm| |exact Mo]. exists u. auto.
  - apply Q; try reflexivity; [eexists; reflexivity|exists u; auto| |].
    + unfold c_owner. cbn [kapply c_sent c_wait]. rewrite !length_app. destruct Wt as (d & W). rewrite W, length_app. lia.
    + cbn. destruct (says_close _); discriminate.
  - apply Q; try reflexivity; [exact Sm|exists u; auto|exact Mo].
  - (* XcRead *) clear Q. rename e0 into z1. destruct Oc as (Rs & q & os & ck & Ew & Cs & Ef & Em). destruct Fa as (Ei & Ea & (La & Lz) & _). assert (Lp : kpos k + len (c_in k) = len (c_all k)) by (unfold kpos; rewrite Al, length_app; lia).
    assert (Ne : c_in k <> []) by (intros Q; rewrite Q in Lp; cbn in Lp; lia). destruct (Lk Ne) as (ev & q' & os' & Ee & Ew' & Nv & full & code & Tf & Fe & V). rewrite Ew in Ew'. injection Ew' as <- <-.
    destruct V as [(y & Wh & -> & Ey)|(y & y1 & Ny & Ey & _)].
    2:{ destruct (read_part _ _ _ _ _ Tf (c_in k) y _ Ey Ne Ny Cs) as [Q|Q]; discriminate Q. }
    rewrite Ey in Cs at 1. destruct (read_whole _ _ _ _ _ Tf y _ Cs) as (r0 & c0 & Q & St0 & Nt). injection Q as -> Q2 ->. 
    assert (Ln : z1 - a = len (D.e_text ev)) by (apply (f_equal (@length _)) in Q2; rewrite length_skipn in Q2; rewrite Ey, length_app in Lp, Q2; lia).
    assert (Ff : fin = D.e_final ev) by (rewrite Ef, Fe; unfold is_final; rewrite St0; reflexivity).
    assert (Ez : z1 = upto (D.s_resp n) (S (len (taken_of t)))) by (rewrite (upto_next _ _ _ Ee), <- Ln, <- Ps; lia).
    split; rewrite ?taken_snoc; cbn [taken_ev]; rewrite ?length_app, ?Nat.add_1_r; cbn [length]; try assumption.
    + intros i0 x E0. destruct (Nat.lt_ge_cases i0 (len (taken_of t))) as [L|L]; [rewrite nth_error_app1 in E0 by exact L; exact (Rw _ _ E0)|]. rewrite nth_error_app2 in E0 by exact L. destruct (i0 - _) as [|d] eqn:Di; [|destruct d; discriminate E0]. injection E0 as <-.
      assert (i0 = len (taken_of t)) as -> by lia. exists ev. split; [exact Ee|]. split; [exact Wh|]. unfold row. rewrite Nv, <- Ps, <- Ez, Ff, <- Ei, <- Ea. reflexivity.
    + exists (u ++ D.e_text ev). cbn [kapply c_all c_in]. rewrite Q2, Al, Ey, app_assoc. split; [reflexivity|]. rewrite length_app, Lu, (upto_next _ _ _ Ee). reflexivity.
    + rewrite (NgxFacts.firstn_snoc _ _ _ Ee), nfin_app, <- Ow. unfold nfin, c_owner. cbn [kapply c_sent c_wait filter]. rewrite <- Ff, Ew. destruct Wt as (d & W). rewrite W, Ew, length_app. destruct fin; cbn; lia.
    + exact (No N0 Logic.I).
    + cbn [kapply c_mode]. rewrite Em. destruct fin; [|destruct (says_close _); [discriminate|exact Mo]]. destruct c0; [unfold after_final; destruct (says_close _); [discriminate|exact Mo]|discriminate|destruct (Nt eq_refl)].
  - (* XcSkip *) exfalso. destruct Oc as (Rs & q & os & Ew & Cs & _). destruct (c_in k) as [|b x] eqn:Ci; [exact (empty_not_refused _ _ _ Cs)|]. rewrite <- Ci in *. assert (Ne : c_in k <> []) by (rewrite Ci; discriminate).
    destruct (Lk Ne) as (ev & q' & os' & Ee & Ew' & Nv & full & code & Tf & Fe & V). rewrite Ew in Ew'. injection Ew' as <- <-. destruct V as [(y & Wh & -> & Ey)|(y & y1 & Ny & Ey & _)].
    + rewrite Ey in Cs at 1. destruct (read_whole _ _ _ _ _ Tf y _ Cs) as (r0 & c0 & Qq & _). discriminate Qq.
    + destruct (read_part _ _ _ _ _ Tf (c_in k) y _ Ey Ne Ny Cs) as [Qq|Qq]; discriminate Qq.
  - (* XcExtra *) destruct Oc as (Rs & Ew & _ & _). destruct Fa as (Ea & Ez & _). destruct (c_in k) as [|b x] eqn:Ci; [|exfalso; destruct (Lk ltac:(discriminate)) as (ev & q' & os' & _ & Ew' & _); congruence].
    apply Q; try reflexivity; [exact Sm| | |exact Mo].
    + exists u. cbn [kapply c_all c_in]. rewrite Ci, skipn_nil. auto.
    + unfold kpos in Ea. rewrite Ci in Ea. cbn in Ea. lia.
  - apply Q; try reflexivity; [exact Sm|exists u; auto|discriminate].
  - apply Q; try reflexivity; [exact Sm|exists u; auto|discriminate].
Qed.
End CLIENT.

(** ** The proxy goes on *)
Lemma same_firstn (E E' : list D.out_ev) m : (forall i e, i < m -> nth_error E i = Some e -> nth_error E' i = Some e) -> m <= len E -> firstn m E' = firstn m E.
Proof.
  revert E E'. induction m as [|m IH]; intros E E' H L; [reflexivity|]. destruct E as [|x E]; [cbn in L; lia|]. pose proof (H 0 x ltac:(lia) eq_refl) as H0. destruct E' as [|x' E']; [discriminate H0|]. injection H0 as ->. cbn. f_equal. apply IH; [|cbn in L; lia]. intros i e Li Ee. exact (H (S i) e ltac:(lia) Ee).
Qed.
Lemma reads_server t k n n' : RespOn n n' -> (exists w, D.s_wire n' = D.s_wire n ++ w) -> AllFine (c_sent k) n' -> Reads t k n -> Reads t k n'.
Proof.
  intros Ro (w & Ew) Fi [(v & Bg) _ Rw (u & Al & Lu) Ow N0 Mo].
  assert (Wh : forall i e, i < len (taken_of t) -> nth_error (D.s_resp n) i = Some e -> nth_error (D.s_resp n') i = Some e).
  { intros i e L Ee. destruct (nth_error (taken_of t) i) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia]. destruct (Rw _ _ Ex) as (e0 & E0 & W & _). assert (e0 = e) as -> by congruence. destruct (ro_each _ _ Ro _ _ Ee) as (e' & E' & _ & S). destruct (S ltac:(rewrite W; discriminate)) as (-> & _). exact E'. }
  assert (Le : len (taken_of t) <= len (D.s_resp n)).
  { destruct (len (taken_of t)) as [|m] eqn:Lm; [lia|]. destruct (nth_error (taken_of t) m) as [x|] eqn:Ex; [|apply nth_error_None in Ex; lia]. destruct (Rw _ _ Ex) as (e0 & E0 & _). apply nth_error_Some. congruence. }
  pose proof (same_firstn _ _ _ Wh Le) as Sf. assert (Up : forall i, i <= len (taken_of t) -> upto (D.s_resp n') i = upto (D.s_resp n) i).
  { intros i L. unfold upto. f_equal. f_equal. apply (f_equal (firstn i)) in Sf. rewrite !firstn_firstn, !Nat.min_l in Sf by exact L. exact Sf. }
  split; try assumption.
  - exists (v ++ w). rewrite Ew, Bg, <- app_assoc. reflexivity.
  - intros i x Ex. assert (L : i < len (taken_of t)) by (apply nth_error_Some; congruence). destruct (Rw _ _ Ex) as (e & Ee & W & ->). exists e. split; [exact (Wh _ _ L Ee)|]. split; [exact W|]. unfold row. rewrite !Up by lia. reflexivity.
  - exists u. rewrite Up by lia. auto.
  - rewrite Sf. exact Ow.
Qed.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation wstep := (wstep c cd1 cd2 hostv).
Local Abbreviation wstart := (wstart cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Local Abbreviation Nx w := (X.p_n (jo_px (w_j (w : whole)))).
Definition Reads_w (w : whole) : Prop := Reads (w_t w) (w_k w) (Nx w).
Lemma dom_proxy (w : whole) : Dom w -> X.prun cd1 (zs hostv) (jo_px (w_j w)).
Proof. intros (Do & _). exact (px_of _ _ _ _ _ _ (proj1 Do)). Qed.
(** The texts of its requests, and what the proxy has of them. *)
Lemma its_texts (w : whole) : Joined cd1 cd2 hostv w -> Forall2 (fun o a => exists cl, ReqOctets strict o a cl) (map text_at (starts_of (w_t w))) (c_sent (w_k w)).
Proof.
  intros [_ [_ S T _ _] _]. rewrite <- S. clear S. induction T as [|x l H _ IH]; cbn; constructor; [exact H|exact IH].
Qed.
Lemma its_octets (w : whole) : Joined cd1 cd2 hostv w -> Dom w -> exists z, octz (concat (map text_at (starts_of (w_t w)))) = D.s_got (Nx w) ++ z.
Proof.
  intros [Jo [L _ _ _ _] _] (Do & _). destruct (RR.nginx_nginx _ _ _ _ _ _ (sized_joined _ _ _ _ _ _ (proj1 Do))) as (((z & Ez) & _) & _). cbn [jo_client jo_px] in Ez. rewrite L, <- Jo. unfold D.octz in *. rewrite map_app, Ez, <- app_assoc. eauto.
Qed.
Lemma reads_start w : wstart w -> Reads_w w.
Proof.
  intros (A & B & (p & o & Ip & _ & _ & E)). cbn in Ip. subst p. unfold Reads_w. rewrite A, B, E. cbn [jo_px X.p_n X.p0]. split; try discriminate; try reflexivity; try contradiction.
  - exists []. reflexivity.
  - exact (fine_start _).
  - intros [|i] x Q; discriminate Q.
  - exists []. split; reflexivity.
Qed.
Lemma reads_step w w' : Joined cd1 cd2 hostv w -> wstep w w' -> Dom w -> Dom w' -> Reads_w w -> Reads_w w'.
Proof.
  intros Jo S Do Do' R. pose proof (dom_proxy _ Do) as Rp. pose proof (rows_proxy _ _ _ Rp) as Ro. pose proof (its_octets _ Jo Do) as (z & Oz). pose proof (its_texts _ Jo) as Tx. pose proof Jo as [_ [Li _ _ _ Wt] Sm]. unfold Reads_w in *.
  destruct S as [e k' K Fr _|j' S Sj]; cbn [w_t w_k w_j written jo_px] in *.
  - exact (reads_client c _ _ _ e R Ro (ex_intro _ _ (XF.px_text _ _ _ Rp)) Wt K Fr).
  - destruct (step_px _ _ _ _ _ _ (server_free _ _ _ _ _ S)) as [Q|P]; [rewrite Q; exact R|]. destruct (XF.pstep_onward _ _ _ _ P) as (On & _).
    refine (reads_server _ _ _ _ _ (NgxFacts.on_wire _ _ On) _ R).
    + destruct (XL.pstep_moves _ _ _ _ P) as [->|M]; [apply resp_refl|exact (moves_resp _ _ _ M)].
    + refine (fine_step cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex _ _ Tx _ (w_j w) j' z (proj1 Do') Rp Oz _ Sm P (rr_fine _ _ _ R)); [rewrite Li; exact (proj2 Do)|].
      assert (Jo' : Joined cd1 cd2 hostv (mkWhole (w_t w) (w_k w) j')) by exact (joined_step c _ _ _ _ _ (WServer c _ _ _ _ _ S Sj) Jo). exact (its_octets _ Jo' Do').
Qed.
(** IV1221 *)
Theorem reads_all h M : whist c cd1 cd2 hostv h M -> Dom (h M) -> forall k, k <= M -> Reads_w (h k).
Proof.
  intros H Do. pose proof (domain_all _ _ _ _ h M H Do) as Da. induction k as [|k IH]; intros L; [exact (reads_start _ (hi_start _ _ _ _ H))|].
  exact (reads_step _ _ (whole_joined _ _ _ _ h M k H ltac:(lia)) (hi_step _ _ _ _ H k ltac:(lia)) (Da k ltac:(lia)) (Da _ L) (IH ltac:(lia))).
Qed.
End WHOLE.
