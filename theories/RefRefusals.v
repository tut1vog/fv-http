(** * Whose response is whose, when a message is refused (REF-R1)

    A server that refuses a message whose method has not come knows nothing
    of a HEAD. HF's [HFMulti.Framings] asks that each refusal be framed
    for the method that the client sent all the same, and this fails for a
    HEAD cut short. It is used for one thing: that what the server wrote
    reads as such under the client's method ([HFMulti.group_client_at]).

    A refusal of the REF programs reads the same under every method,
    because its Content-Length is zero ([RefWalk.brief], [brief_wrote_for]).
    So the conclusion holds of them with no word on methods: [brief_minv] is
    [HFMulti.steady_minv], and [brief_responses] the part on responses of
    [HFMulti.conn_responses], with [plainly] in the place of [Framings]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFReceive HFOctets HFServerRead HFClientRead HFAssoc HFDuplex
  HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti.
From FvHttp Require Import RefWalk.
Import ListNotations.

(** ** One response *)
Lemma brief_body p minor fs x b tr x' f : field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [dec 0] ->
  Body p minor fs x b tr x' f -> b = [] /\ tr = [] /\ x' = x /\ f = false.
Proof.
  intros T L H. destruct H as [x b tr x' N| x n b x' _ _ _ F _ E Ln|x _ N]; [contradiction| |congruence].
  assert (Z : n = 0) by (rewrite L in F; change (cl_elems [dec 0]) with [dec 0] in F; apply Forall_inv in F; vm_compute in F; congruence).
  rewrite Z in Ln. destruct b; [auto|discriminate Ln].
Qed.
Lemma brief_some p minor fs x : field_values s_transfer_encoding fs = [] -> field_values s_content_length fs = [dec 0] -> Body p minor fs x [] [] x false.
Proof.
  intros T L. apply (B_length p minor fs x 0 [] x); try reflexivity; try assumption; rewrite L.
  - vm_compute. discriminate.
  - constructor; [|constructor]. apply matchb_spec. vm_compute. reflexivity.
  - constructor; [vm_compute; reflexivity|constructor].
  - vm_compute. lia.
Qed.
(** A brief refusal reads the same under any method. *)
Lemma brief_octets m m' u r k : brief r -> In (rsp_status r) [301;400;408;411;413;414;417;431;501;505] -> RspOctets rstrict m u r k -> RspOctets rstrict m' u r k.
Proof.
  intros [T L] I O eof. destruct (O eof) as [Ne S]. split; [exact Ne|]. intros y. specialize (S y). cbv beta in *.
  inversion S as [x maj mi st rs fs x1 b tr x' c0 c H M B C]; subst. cbn [rsp_status rsp_fields] in *.
  destruct (refused_framing m _ I) as [T1 _]. destruct (refused_framing m' _ I) as [T2 _].
  assert (Z : b = [] /\ tr = [] /\ x1 = y /\ c0 = CKeep).
  { inversion B as [z X|z _ _|z _ _ X|z _ _ _ X|z b0 tr0 z' f _ _ _ X]; subst; [congruence|auto|destruct X; congruence|congruence|].
    destruct (brief_body _ _ _ _ _ _ _ _ T L X) as (-> & -> & <- & ->). auto. }
  destruct Z as (-> & -> & -> & ->). econstructor; [exact H|reflexivity| |exact C].
  destruct (no_body m' st) eqn:N; [now apply RB_nobody|].
  apply (RB_framed _ _ _ _ _ _ y [] [] y false T2 N); [right; rewrite L; discriminate|now apply brief_some].
Qed.
Lemma brief_wrote_for m m' up r w d k : brief r -> In (rsp_status r) [301;400;408;411;413;414;417;431;501;505] -> Wrote m false [r] w d k -> Wrote m' up [r] w false k.
Proof.
  intros B I W. assert (N : rsp_status r <> 101) by (intros E; rewrite E in I; cbn in I; lia).
  inversion W as [r0 u k0 O J _|r0 u C|r0 u k0 ws w0 d0 k1 _ _ _ W1]; subst.
  - apply W_final; [exact (brief_octets _ _ _ _ _ B I O)|exact J|contradiction].
  - exfalso. destruct C as (mi & st & rs & fs & h & _ & _ & _ & E & _ & _ & D). rewrite E in B. destruct B as [T L]. cbn [rsp_fields] in T, L. destruct D as [D|[_ D]]; [destruct D; congruence|congruence].
  - inversion W1.
Qed.

(** ** The connection *)
(** Each refusal that is answered has one brief response. *)
Definition plainly s := forall i st m g, nth_error (s_log s) i = Some (Refused st m) -> nth_error (s_said s) i = Some g -> exists r, g = [r] /\ brief r.
Lemma plainly_back c s s' : SStep c s s' -> plainly s' -> plainly s.
Proof.
  intros H P i st m g N G. destruct (sstep_grows _ _ _ H) as (L & S & _). exact (P i st m g (grows_nth _ _ _ _ L N) (grows_nth _ _ _ _ S G)).
Qed.

(** What is written early belongs to a request, never to a refused message. *)
Lemma pre_belongs d s : SRun d sfresh s -> s_pre s = [] \/ (s_done s = length (s_log s) /\ (s_mode s = Halted \/ exists q, s_mode s = Bodying q)) \/
  exists q, nth_error (s_log s) (s_done s) = Some (Took q).
Proof.
  induction 1 as [|s s' R IH H]; [now left|].
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Ls Rp Sa Sw Pf|q r t k0 cl O L Mq Dn F Ro T Ir Cc Cl|v u L O|G|G];
    cbn [s_pre s_done s_log s_mode]; try exact IH; try (now left).
  - destruct IH as [P|[[D M]|(q & N)]]; [now left| |right; right; exists q; rewrite nth_error_app1; [exact N|apply nth_error_Some; congruence]].
    right. right. destruct M as [M|(q0 & M)]; rewrite M in Rd; inversion Rd; subst. exists q0. now rewrite D, nth_error_app2, Nat.sub_diag by lia.
  - destruct IH as [P|[[D M]|N]]; [now left| |now right; right]. right. left. split; [exact D|]. destruct M as [M|(q0 & M)]; rewrite M in Rd; inversion Rd; auto.
  - right. left. split; [exact Dn|]. destruct cl; [now left|right; eauto].
  - destruct IH as [P|[[D M]|N]]; auto.
Qed.

(** The step at which a refused message is answered: [HFMulti]'s argument
    for an answer, with nothing written early. *)
Lemma refused_step k s w q ws dd kk mo wr : s_done s <= length (s_log s) -> length (s_said s) = s_done s -> s_left s = [] -> s_write s = WOpen -> s_pre s = [] ->
  nth_error (c_sent k) (s_done s) = Some q -> Wrote (req_method q) (offers_upgrade q) ws w dd kk -> dd = false -> MInv k s ->
  MInv k (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) mo (s_due s) (S (s_done s)) (s_said s ++ [ws]) (s_out s) w wr []).
Proof.
  intros Dl Ls L O Pn Q Wr -> [G [Po [Ob P]]]. set (s1 := mkSconn _ _ _ _ _ _ _ _ _ _ _ _).
  assert (V : vgroups s = s_said s) by now apply vgroups_nopre. assert (Vd : vdone s = s_done s) by now apply vdone_nopre.
  assert (V1 : vgroups s1 = s_said s ++ [ws]) by (unfold vgroups, s1; cbn [s_said s_pre]; now rewrite app_nil_r).
  assert (Vd1 : vdone s1 = S (s_done s)) by (unfold vdone, s1; cbn; lia).
  assert (Vo : vopen s = []) by (unfold vopen; rewrite Pn; reflexivity). assert (Vo1 : vopen s1 = []) by reflexivity.
  assert (Wo : wleft s = WOpen) by (now apply wleft_open). rewrite Vd in Ob.
  assert (Ng : nth_error (vgroups s1) (s_done s) = Some ws) by (rewrite V1, nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
  assert (Eb : forall j, j < s_done s -> nth_error (vgroups s1) j = nth_error (vgroups s) j) by (intros j J; rewrite V1, V, nth_error_app1 by lia; reflexivity).
  split; [|split; [intros X; destruct (X eq_refl)|split; [lia|]]].
  - unfold GotInv in *. rewrite V1. pose proof (gi_group (s_said s) [] (c_got k) (c_owner k) ws) as X. cbn [map List.app] in X. apply X; [rewrite app_nil_r, <- V; exact G|lia].
  - intros Rd. destruct (P Rd) as (cons & T & E1 & E2 & A). exists cons, (T ++ w). split; [exact E1|].
    split; [unfold s1; cbn [s_out s_left]; rewrite L, app_nil_r in E2; now rewrite E2, app_assoc|].
    destruct A as [(J & Lg & ET)|(J & q0 & ws0 & rest & w0 & dd0 & kk0 & gs & Q0 & W0 & E0 & N0 & Wr0 & D0 & L0 & ET)].
    + right. rewrite Vd1. rewrite Vd in J. rewrite Vo in Lg, ET. split; [lia|]. rewrite J in *. cbn [length] in Lg.
      assert (Z : length (got_of (s_done s) (c_got k)) = 0) by lia. rewrite Z in *. cbn in ET. subst T.
      exists q, ws, ws, w, false, kk, []. split; [exact Q|]. split; [exact Ng|]. split; [reflexivity|]. split; [exact (wrote_some _ _ _ _ _ _ Wr)|]. split; [exact Wr|].
      split; [discriminate|]. split; [now apply L_nil|]. rewrite Vo1. cbn. now rewrite app_nil_r.
    + right. rewrite Vd1. rewrite Vd in J, L0. rewrite Vo in ET. split; [lia|].
      exists q0, ws0, rest, w0, dd0, kk0, (gs ++ [w]). split; [exact Q0|]. split; [rewrite Eb by exact J; exact W0|]. do 3 (split; [assumption|]).
      split; [intros X; destruct (D0 X) as [_ Y]; contradiction|].
      split; [refine (later_snoc' _ _ _ _ _ _ _ _ _ _ _ _ _ L0 Eb Wo Q Ng Wr _); discriminate|]. rewrite ET, Vo1, concat_app. cbn. now rewrite !app_nil_r, <- !app_assoc.
Qed.

Lemma brief_step c d k s s' : JRun c d jfresh (k,s) -> SStep d s s' -> Begins (s_all s') (c_out k) -> FinFrom (s_end s) (s_end s') (SendEnded k) (s_all s') (c_out k) ->
  s_done s' <= length (c_sent k) -> plainly s' -> NoIdled (s_log s') -> MInv k s -> MInv k s'.
Proof.
  intros R H B Fn Dn Pl Ni M. destruct (conn_ends _ _ _ _ R) as (_ & R2 & _). pose proof (run_inv _ _ _ (fresh_inv d) R2) as [_ Dl (kx & ux & _ & Rs & _) _ _].
  pose proof (replies_length _ _ _ _ Rs) as Ls. rewrite length_firstn, Nat.min_l in Ls by exact Dl.
  assert (Nx : s_done s < s_done s' -> exists q, nth_error (c_sent k) (s_done s) = Some q).
  { intros Lt. destruct (nth_error (c_sent k) (s_done s)) eqn:X; [eauto|apply nth_error_None in X; lia]. }
  assert (St : (s_done s < s_done s' -> FramedAt (s_done s) k s') -> MInv k s') by (intros F; exact (server_step_at c d k s s' R H B Fn Nx F M)).
  assert (Tk : forall q0, nth_error (s_log s') (s_done s) = Some (Took q0) -> MInv k s').
  { intros q0 N. apply St. intros _ a m q Na Fa _. rewrite N in Na. injection Na as <-. discriminate Fa. }
  destruct (Nat.lt_ge_cases (s_done s) (s_done s')) as [Lt|Ge]; [|apply St; intros Lt; lia]. destruct (Nx Lt) as (q & Q).
  clear Nx. pose proof (pre_belongs _ _ R2) as Pb.
  assert (Lastly : forall g : list response, nth_error (s_said s ++ [g]) (s_done s) = Some g) by (intros g; rewrite nth_error_app2, Ls, Nat.sub_diag by lia; reflexivity).
  assert (Pn : forall st m, nth_error (s_log s) (s_done s) = Some (Refused st m) -> s_pre s = []).
  { intros st m N. destruct Pb as [Z|[[Z _]|(q0 & Z)]]; [exact Z| |congruence]. assert (s_done s < length (s_log s)) by (apply nth_error_Some; congruence). lia. }
  assert (Is : forall st m, nth_error (s_log s) (s_done s) = Some (Refused st m) -> In st [301;400;408;411;413;414;417;431;501;505]).
  { intros st m N. destruct (refused_in _ _ _ _ _ _ _ _ _ (server_log _ _ R2) (nth_error_In _ _ N)) as (y & u & v & e & _ & _ & X). exact (refused_status _ _ _ _ _ X). }
  destruct H as [y E G|e E Ne|a m z b O Rd En|m z O Rd|a ws w k0 cl O L N Rp T Cc Cd To Sa Pf|a ws w O L N Lg Rp Sa Sw Pf|q0 r t k0 cl O L Mq Dq F Ro T Ir Cc Cl|v u L O|G|G];
    cbn [s_done s_log s_said] in *; try lia.
  - destruct a as [q0|st m|m]; [exact (Tk _ N)| |destruct (Ni _ _ N)]. pose proof (Pn _ _ N) as Pe. rewrite Pe in *. cbn [map List.app pre_text concat] in *.
    destruct (Pl (s_done s) st m ws N (Lastly _)) as (r & -> & Br). destruct Rp as (r0 & dd & [= <-] & Sr & W).
    apply (refused_step k s w q [r] false k0 _ _ Dl Ls L O Pe Q); [|reflexivity|exact M]. apply (brief_wrote_for m _ _ _ _ dd _ Br); [rewrite Sr; exact (Is _ _ N)|exact W].
  - destruct a as [q0|st m|m]; [exact (Tk _ N)| |destruct (Ni _ _ N)]. exfalso. destruct Rp as (r0 & dd & E0 & Sr & W). pose proof (Is _ _ N) as I. rewrite <- Sr in I.
    rewrite E0 in *. destruct (Pl (s_done s) st m [r0] N (Lastly _)) as (r & [= <-] & Br).
    pose proof (brief_wrote_for _ m true _ _ _ _ Br I W) as W1. inversion W1 as [? ? ? U _ _|? ? C|? ? ? ? ? ? ? _ _ _ W2]; subst; [|inversion W2].
    pose proof (tunnel_status _ _ _ _ _ _ (proj2 (U false) [])) as X. rewrite (proj1 (refused_framing m _ I)) in X. discriminate X.
Qed.

(** Every state of the connection. *)
Theorem brief_minv c d b : Steady c d b -> plainly (snd b) -> NoIdled (s_log (snd b)) -> MInv (fst b) (snd b).
Proof.
  induction 1 as [|b b' Sy IH H Dn]; intros P N; [exact minv_fresh|]. pose proof (steady_run _ _ _ Sy) as R. pose proof Sy as Sy'. destruct b as [k s]. apply steady_done in Sy'.
  inversion H as [k0 k' s0 S1 B Fk|k0 s0 s' S1 B Fs]; subst; cbn [fst snd] in *.
  - exact (client_step _ _ _ _ _ R S1 Sy' (IH P N)).
  - apply (brief_step _ _ _ _ _ R S1 B Fs Dn P N). apply IH; [exact (plainly_back _ _ _ S1 P)|]. intros i m X. exact (N i m (grows_nth _ _ _ _ (proj1 (sstep_grows _ _ _ S1)) X)).
Qed.
Theorem brief_responses c d k s : Steady c d (k,s) -> plainly s -> NoIdled (s_log s) ->
  forall i r', In (i,r') (c_got k) -> exists ws r, nth_error (vgroups s) i = Some ws /\ In r ws /\ SentAs r r'.
Proof.
  intros Sy P N i r' I. destruct (brief_minv _ _ _ Sy P N) as [G _]. cbn [fst snd] in G. apply in_got_of in I. assert (Ne : got_of i (c_got k) <> []) by (intros E; rewrite E in I; destruct I).
  destruct (G i (or_introl Ne)) as (ws & W & F2 & _). destruct (forall2_right _ _ _ _ F2 I) as (r & I1 & V). exists ws, r. split; [exact W|]. split; [exact (in_firstn _ _ _ I1)|exact V].
Qed.

(** ** The runs of the REF servers *)
Theorem walk_plainly c dec s ss : Walk c dec (s :: ss) -> plainly s.
Proof.
  remember (s :: ss) as l eqn:E. intros W. revert s ss E. induction W as [|s ss s' W IH H C _]; intros s1 ss1 E; injection E as <- <-; [intros i st m g N; destruct i; discriminate N|].
  specialize (IH _ _ eq_refl). pose proof (walk_run _ _ _ _ W) as R. pose proof (run_inv _ _ _ (fresh_inv c) R) as [_ Dl (kx & ux & _ & Rs & _) _ _].
  pose proof (replies_length _ _ _ _ Rs) as Ls. rewrite length_firstn, Nat.min_l in Ls by exact Dl.
  intros i st m g N G. destruct (Nat.lt_ge_cases i (s_done s)) as [Lt|Ge].
  - assert (N1 : nth_error (s_log s) i = Some (Refused st m)).
    { destruct (sstep_grows _ _ _ H) as ((t & El) & _). rewrite El, nth_error_app1 in N by lia. exact N. }
    assert (G1 : nth_error (s_said s) i = Some g) by (destruct (sstep_grows _ _ _ H) as (_ & (t & Es) & _); rewrite Es, nth_error_app1 in G by lia; exact G).
    exact (IH i st m g N1 G1).
  - assert (X : exists g1, s_said s' = s_said s ++ [g1] /\ s_log s' = s_log s).
    { assert (Li : i < length (s_said s')) by (apply nth_error_Some; congruence). destruct H; cbn [s_said s_log] in *; try lia; eauto. }
    destruct X as (g1 & Es & El). rewrite El in N. rewrite Es in G. assert (Ei : i = s_done s) by (assert (i < length (s_said s ++ [g1])) by (apply nth_error_Some; congruence); rewrite length_app in *; cbn in *; lia).
    subst i. rewrite nth_error_app2, Ls, Nat.sub_diag in G by lia. injection G as <-. exact (ca_brief _ _ _ _ C st m g1 N Es).
Qed.
