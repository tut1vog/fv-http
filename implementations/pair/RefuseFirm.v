(** * IV1374 (file RefuseFirm): both ends of a hop bound a request alike, where
      either nginx may refuse

    [PartHeld] has this for the two of nginx that refuse nothing.

    - [both_firm] (IV1374): on the client's connection and on the first
      upstream connection, each request that the server read or has an end for
      was sent, from the first octet and to the end that the server has; each
      response read was made as it was read; and what the server answers is a
      request of which it had an octet.
    A refused request is among them: also of the part that was read, the
    beginning is where the sender has it.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife NgxProxyWide NgxProxyOctets.
From DMJoint Require Import NgxCorr NgxReadsAs PxReads ReqMade ReqAgree RespAgree ReuseAgree PairFacts PairSD PartRead Refused RefusedReads BothRefuse.
From IVPair Require Import PairLined ClientRun GoodText ClientOwn RefusedFacts RefusedLined RefusedStood JoinLined FrontRun RefusedPassed RefusedWhole PageAfter WideTwin WideLined WidePassed WideWhole ConnSide PartHeld RefuseTurn.
From IVPair Require PairInst PairCover PartNgx FrontReads FrontEnd ClientTold WholeConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation asking := (Line (Up 0) ToServer).
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

Section FRONT.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation Ws := (wide_steps cd1 hostv).
Local Abbreviation Os := (refusing_steps cd2).
Local Abbreviation seen := (seen Ws Os).
Variables (h : nat -> seen) (M : nat).
Hypotheses (H : front_hist c Ws Os h M) (Do : BDom cd1 cd2 hostv (h M)).
Local Abbreviation hj := (WidePassed.hj cd1 cd2 hostv h).
Local Abbreviation Hj := (hj_hist c cd1 cd2 hostv h M H).
Local Abbreviation px k := (jo_px (hj k)).
Local Abbreviation ox k := (jo_or (hj k)).
Local Abbreviation nx k := (X.p_n (px k)).
Local Abbreviation tr k := (f_t (h k)).
Local Abbreviation cl k := (f_k (h k)).
Local Abbreviation own k K := (front_owns c Ws Os h M k H K).
Local Abbreviation A := (Both_all c cd1 cd2 hostv h M).
Local Abbreviation G := (Front_upto c Ws Os cd1 cd2 h M).
Local Abbreviation F := (WUpto cd1 cd2 hostv hj M).
Local Abbreviation Lb := (both_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation srv := (RefuseTurn.srv cd1 cd2 hostv h).

(** ** Whose fact it is *)
Lemma lift_f k f : F k f -> A k f. Proof. intros X. left. exact (b_lift c cd1 cd2 hostv h M H k f X). Qed.
Lemma goes k : k < M -> Client_goes c (tr k) (tr (S k)) (cl k) (cl (S k)).
Proof. intros K. exact (front_goes c Ws Os _ _ (hi_step _ _ _ _ H k K)). Qed.
Lemma put_g k l i a z g fin : A k (Put l i a z g fin) -> G k (Put l i a z g fin).
Proof. intros [X|[(_ & X & _)|(_ & X & _)]]; [exact X|discriminate X|discriminate X]. Qed.
Lemma put_is k l i a z g fin : A k (Put l i a z g fin) -> F k (Put l i a z g fin) /\ l <> from_client \/
  l = from_client /\ g = Complete /\ fin = true /\ k <= M /\ exists x, nth_error (starts_of (tr M)) i = Some x /\ a = snd x /\ z = a + len (text_at x).
Proof.
  intros P. destruct (put_whose c cd1 cd2 _ _ _ _ _ M goes _ _ _ _ _ _ _ (put_g _ _ _ _ _ _ _ P)) as [(X & N)|X]; [left; split; [exact (proj1 (b_same c cd1 cd2 hostv h M H k _) X)|exact N]|right; exact X].
Qed.
Lemma put_mine k i x : k <= M -> nth_error (starts_of (tr k)) i = Some x -> A k (Put from_client i (snd x) (snd x + len (text_at x)) Complete true).
Proof. intros K E. left. exact (put_client c cd1 cd2 _ _ _ _ _ M k i x K E). Qed.
Lemma ask_whole k u i a z g fin : A k (Put (Line u ToServer) i a z g fin) -> g = Complete /\ fin = true.
Proof.
  intros P. apply put_is in P as [((_ & J) & N)|(_ & -> & -> & _)]; [|auto]. destruct u as [|n]; [destruct (N eq_refl)|]. assert (J1 : on_conn (px k) n None (fun u => att_at u i) = Some (a, z, g, fin)) by (destruct n; exact J); clear J; rename J1 into J.
  - unfold on_conn, att_at in J. destruct (nth_error (X.p_cs (px k)) _) as [v|]; [|discriminate J]. destruct (nth_error (X.u_att v) i); [|discriminate J]. injection J as _ _ <- <-. auto.
Qed.
Lemma resp_is k u i a z g fin : u = Down \/ u = Up 0 -> A k (Put (Line u ToClient) i a z g fin) <-> k <= M /\ resp_at (srv k u) i = Some (a, z, g, fin).
Proof.
  intros Nu. split.
  - intros P. apply put_is in P as [((K & J) & _)|(Q & _)]; [|discriminate Q]. split; [exact K|]. destruct Nu as [-> | ->]; exact J.
  - intros (K & J). apply lift_f. split; [exact K|]. destruct Nu as [-> | ->]; exact J.
Qed.
Lemma there_made k u i a z g fin p : u = Down \/ u = Up 0 -> A k (Put (Line u ToClient) i a z g fin) -> p < z -> A k (Generated (Line u ToClient) (S p)).
Proof.
  intros Nu P L. apply (resp_is _ _ _ _ _ _ _ Nu) in P as (K & J). assert (R : S p <= len (texts (D.s_resp (srv k u)))) by (unfold resp_at in J; destruct (nth_error (D.s_resp (srv k u)) i); [|discriminate J]; injection J as _ <- _ _; unfold upto in L; pose proof (texts_le (D.s_resp (srv k u)) (S i)); lia).
  apply lift_f. split; [exact K|]. destruct Nu as [-> | ->]; exact R.
Qed.
Lemma gen_g k l n : A k (Generated l n) -> G k (Generated l n).
Proof. intros [X|[(_ & X & _)|(_ & X & _)]]; [exact X|discriminate X|discriminate X]. Qed.
Lemma cover_client k p : A k (Generated from_client (S p)) -> exists i a z g fin, A k (Put from_client i a z g fin) /\ a <= p < z.
Proof.
  intros X. apply gen_g in X as (K & Q). assert (L : p < len (c_out (cl k) ++ c_left (cl k))) by (destruct Q as [Q|Q]; [cbn [says gen] in Q; rewrite length_app; lia|exact Q]).
  pose proof (fo_own _ _ _ (own k K)) as Ow. rewrite <- (ow_line _ _ Ow) in L.
  assert (Cv : forall l, p < len (concat (map text_at l)) -> exists i x, nth_error l i = Some x /\ len (concat (firstn i (map text_at l))) <= p < len (concat (firstn i (map text_at l))) + len (text_at x)).
  { clear. intros l. revert p. induction l as [|y l IH]; intros p L; [cbn in L; lia|]. cbn in L. rewrite length_app in L. destruct (Nat.lt_ge_cases p (len (text_at y))) as [B|B]; [exists 0, y; cbn; split; [reflexivity|lia]|].
    destruct (IH (p - len (text_at y)) ltac:(lia)) as (i & x & E & R). exists (S i), x. split; [exact E|]. cbn. rewrite length_app. lia. }
  destruct (Cv _ L) as (i & x & Ei & R). rewrite firstn_map, <- (ow_place _ _ Ow _ _ Ei) in R. do 5 eexists. split; [exact (put_mine k i x K Ei)|exact R].
Qed.
Lemma gen_other k l n : l <> from_client -> A k (Generated l n) -> k <= M /\ n <= gen (jo_client (hj k)) (px k) (ox k) l.
Proof.
  intros N X. apply gen_g in X as (K & [Q|Q]); (split; [exact K|]); [exact (proj2 (proj1 (b_same c cd1 cd2 hostv h M H k (Generated l n)) (conj K Q)))|]. destruct l as [[|u] []]; try contradiction Q. destruct (N eq_refl).
Qed.
Lemma cover_back k u p : u = Down \/ u = Up 0 -> A k (Generated (Line u ToClient) (S p)) -> exists i a z g fin, A k (Put (Line u ToClient) i a z g fin) /\ a <= p < z.
Proof.
  intros Nu X. apply gen_other in X as (K & L); [|discriminate]. assert (L' : p < len (texts (D.s_resp (srv k u)))) by (destruct Nu as [-> | ->]; exact L).
  destruct (ClientTold.in_up (D.s_resp (srv k u)) (len (D.s_resp (srv k u))) p (le_n _)) as (i & Li & R); [unfold upto; rewrite firstn_all; exact L'|]. destruct (nth_error (D.s_resp (srv k u)) i) as [e|] eqn:E; [|apply nth_error_None in E; lia].
  do 5 eexists. split; [|exact R]. apply (resp_is _ _ _ _ _ _ _ Nu). split; [exact K|]. unfold resp_at. rewrite E. reflexivity.
Qed.

Section TWIN.
Variables (h1 : nat -> joint (X.nginx_proxy cd1 (zs hostv)) (refusing_origin cd2)) (M1 : nat) (at_ : nat -> nat).
Hypotheses (T : Twins cd1 cd2 hostv [] hj M h1 M1 at_) (D1 : RDom cd1 cd2 hostv Free [] (h1 M1)).
Local Abbreviation bes k K := (be cd1 cd2 hostv [] hj M h1 M1 at_ T k K).
Local Abbreviation runs k K := (run1 cd1 cd2 hostv [] hj M h1 M1 at_ T D1 k K).
Local Abbreviation dom k K := (dom1 cd1 cd2 hostv h M h1 M1 at_ T D1 k K).
Local Abbreviation asked_of := (w_asked c cd1 cd2 hostv Ct1 h M H h1 M1 at_ T D1).
Lemma cover_up k p : A k (Generated asking (S p)) -> exists i a z g fin, A k (Put asking i a z g fin) /\ a <= p < z.
Proof.
  intros X. apply gen_other in X as (K & L); [|discriminate]. pose proof (bes k K) as Be.
  assert (L1 : S p <= gen (jo_client (h1 (at_ k))) (jo_px (h1 (at_ k))) (jo_or (h1 (at_ k))) asking) by exact (proj1 (b_generated _ _ _ _ _ Be asking (S p) ltac:(discriminate)) L).
  destruct (PairAll.put_there cd1 cd2 hostv (@Joint (X.nginx_proxy cd1 (zs hostv)) (sized_origin cd2) (jo_client (h1 (at_ k))) (jo_px (h1 (at_ k))) (jo_net (h1 (at_ k))) (jo_or (h1 (at_ k)))) asking p (runs k K) ltac:(right; right; exists 0; reflexivity) L1) as (i & a & z & g & fin & P & R).
  exists i, a, z, g, fin. split; [|exact R]. apply lift_f. split; [exact K|]. exact (proj2 (b_put _ _ _ _ _ Be asking i a z g fin ltac:(discriminate)) P).
Qed.
(** A request of which a server took something was made. *)
Lemma got_ask k u i a z g fin : u = Down \/ u = Up 0 -> A k (Got (Line u ToServer) i a z g fin) -> exists a' z', A k (Put (Line u ToServer) i a' z' Complete true).
Proof.
  intros Nu [(K & [J|C])|X].
  - pose proof (proj1 (b_same c cd1 cd2 hostv h M H k (Got (Line u ToServer) i a z g fin)) (conj K J)) as Fg. destruct Nu as [-> | ->].
    + destruct (asked_of k i a z g fin K (proj2 Fg)) as (x & Ex1 & _). do 2 eexists. exact (put_mine k i x K Ex1).
    + destruct (w_got cd1 cd2 hostv [] Ct1 Ct2 Nh Ex hj M h1 M1 at_ T D1 _ _ _ _ _ _ _ Fg) as [Q|(_ & z' & P & _)]; [discriminate Q|]. apply lift_f in P. pose proof (ask_whole _ _ _ _ _ _ _ P) as (_ & ->). eauto.
  - destruct Nu as [-> | ->]; destruct C.
  - destruct X as [(K & Q & j & X)|(K & Q & j & X)]; injection Q as -> -> -> -> -> ->.
    + pose proof (bes k K) as Be. destruct X as (_ & X). pose proof (bs_or _ _ _ _ _ Be) as Eo. apply (b_answer _ _ _ _ _ Be) in X. rewrite <- Eo in X. destruct (stood_put cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (h1 (at_ k)) j (dom k K) X) as (-> & z & P & _). rewrite Eo in P.
      do 2 eexists. apply lift_f. split; [exact K|]. apply (b_put _ _ _ _ _ Be); [discriminate|exact P].
    + destruct (t_begun c cd1 cd2 hostv Ct1 h M H h1 M1 at_ T D1 k j _ X) as (x & Ei). do 2 eexists. exact (put_mine k _ x K Ei).
Qed.
Lemma read_ask k u i a z g fin : u = Down \/ u = Up 0 -> A k (Got (Line u ToServer) i a z g fin) -> exists z', A k (Put (Line u ToServer) i a z' Complete true) /\ z <= z' /\ fin = true /\ (g = Complete -> z = z').
Proof.
  intros Nu Gt. destruct (li_got _ Lb _ _ _ _ _ _ _ Gt) as [(_ & Ba)|(z' & g' & P & Le & _ & Q)]; [destruct (got_ask _ _ _ _ _ _ _ Nu Gt) as (a' & z' & P); destruct (Ba _ _ _ _ _ _ P)|].
  destruct (ask_whole _ _ _ _ _ _ _ P) as (-> & ->). exists z'. split; [exact P|]. split; [exact Le|]. split; [reflexivity|]. intros X. exact (proj2 (Q X)).
Qed.
(** Behind its last response a server holds nothing for half read. *)
Lemma lives_got cd n i a z : in_hand n = 0 -> req_end cd n i = Some (a, z) -> req_at cd n i = Some (a, z, Complete, true).
Proof.
  intros Z Q. unfold req_end, req_at in *. destruct (nth_error (D.s_lives n) i); [injection Q as <- <-; reflexivity|]. exfalso. destruct (i =? _); [|discriminate Q]. unfold in_hand in Z. destruct (D.s_cur n) as [o|] eqn:Eo; [|discriminate Q]. destruct (half n) as [(b, e)|] eqn:Hf; [|discriminate Q]. destruct (D.o_hand o); [|discriminate Q]. unfold half in Hf. rewrite Eo in Hf. destruct (D.o_left o); [discriminate Z|discriminate Hf].
Qed.
Lemma decided_g k u i a z : u = Down \/ u = Up 0 -> A k (Decided (Line u ToServer) i a z) -> k <= M /\ req_end (cdu cd1 cd2 u) (srv k u) i = Some (a, z).
Proof. intros Nu [(K & [J|C])|[(_ & X & _)|(_ & X & _)]]; [split; [exact K|destruct Nu as [-> | ->]; exact J]|destruct Nu as [-> | ->]; destruct C|discriminate X|discriminate X]. Qed.
Lemma bound_down k i a z : A k (Decided from_client i a z) -> exists k', A k' (Put from_client i a z Complete true).
Proof.
  intros X. apply (decided_g k Down) in X as (K & Q); [|auto]. cbn [RefuseTurn.srv cdu] in Q.
  assert (Wh : req_at cd1 (nx k) i = Some (a, z, Complete, true) -> exists k', A k' (Put from_client i a z Complete true)).
  { intros W. destruct (asked_of k i _ _ _ _ K W) as (x & Ei & -> & _ & _ & _ & _ & Ez). exists k. rewrite (Ez eq_refl). exact (put_mine k i x K Ei). }
  destruct (bs_px _ _ _ _ _ (bes k K)) as [(_ & R)|Af]; [|exact (Wh (lives_got _ _ _ _ _ (closing_hand _ (proj1 (af_ref _ _ _ _ Af))) Q))].
  destruct (w_octets c cd1 cd2 hostv h M H k K) as (z0 & Oz). destruct (FrontEnd.end_in cd1 (zs hostv) (px k) _ _ z0 i a z Ct1 R (w_texts c cd1 cd2 hostv h M H k K) Oz Q) as (u & Eu & Ea & Ez).
  rewrite nth_error_map in Eu. destruct (nth_error (starts_of (tr k)) i) as [x|] eqn:Exx; [|discriminate Eu]. injection Eu as <-. rewrite firstn_map, <- (ow_place _ _ (fo_own _ _ _ (own k K)) _ _ Exx) in Ea. subst a z. exists k. exact (put_mine k i x K Exx).
Qed.
Lemma bound_up k i a z : A k (Decided asking i a z) -> exists k', A k' (Put asking i a z Complete true).
Proof.
  intros X. apply (decided_g k (Up 0)) in X as (K & Q); [|auto]. cbn [RefuseTurn.srv cdu] in Q. pose proof (bes k K) as Be. pose proof (dom k K) as Dk. rewrite <- (bs_or _ _ _ _ _ Be) in Q.
  assert (P : exists fin, rsays cd1 cd2 hostv (h1 (at_ k)) (Put asking i a z Complete fin)).
  { destruct (joint_split _ _ _ _ _ _ (rd_run _ _ _ _ _ _ Dk)) as [(j0 & J0 & Ej)|(j1 & s2 & _ & _ & _ & C & _)].
    - assert (D0 : Domain cd1 cd2 hostv Free [] j0) by (split; [exact J0|pose proof (rd_reach _ _ _ _ _ _ Dk) as Rc; rewrite Ej in Rc; exact Rc]). rewrite Ej in Q |- *. destruct (decided_right _ _ _ _ _ Ct1 Ct2 Nh Ex j0 ToServer i a z D0 Q) as (fin & P). exists fin. exact P.
    - pose proof (lives_got _ _ _ _ _ (closing_hand _ C) Q) as W. destruct (r_got_put cd1 cd2 hostv Free [] Ct1 Ct2 Nh Ex (h1 (at_ k)) asking i a z Complete true Dk W) as [Y|(z' & P & _ & _ & Ez)]; [discriminate Y|]. rewrite <- (Ez eq_refl) in P. eauto. }
  destruct P as (fin & P). exists k. assert (Pa : A k (Put asking i a z Complete fin)) by (apply lift_f; split; [exact K|]; apply (b_put _ _ _ _ _ Be); [discriminate|exact P]). destruct (ask_whole _ _ _ _ _ _ _ Pa) as (_ & ->). exact Pa.
Qed.
Lemma t_firm u : u = Down \/ u = Up 0 -> Firm A u.
Proof.
  intros Nu. constructor.
  - intros k i a z g fin. apply ask_whole.
  - intros k i a z g fin. exact (read_ask _ _ _ _ _ _ _ Nu).
  - destruct Nu as [-> | ->]; [exact bound_down|exact bound_up].
  - intros k i j X. apply (t_stands c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H h1 M1 at_ T D1 k u i j Nu). destruct X as [(K & [J|[]])|[(_ & X & _)|(_ & X & _)]]; [|discriminate X|discriminate X]. exact (proj1 (b_same c cd1 cd2 hostv h M H k (Answer u i j)) (conj K J)).
  - intros k [] p X; [|exact (cover_back _ _ _ Nu X)]. destruct Nu as [-> | ->]; [exact (cover_client _ _ X)|exact (cover_up _ _ X)].
  - intros k i a z g fin p. exact (there_made _ _ _ _ _ _ _ _ Nu).
Qed.
End TWIN.
(** IV1374 *)
Theorem both_firm u : u = Down \/ u = Up 0 -> Firm A u.
Proof. destruct (beside_dom cd1 cd2 hostv [] hj M Hj (wide_no_nine c cd1 cd2 hostv Ct1 h M H) Do) as (h1 & M1 & at_ & T & D1). exact (t_firm h1 M1 at_ T D1 u). Qed.
End FRONT.
