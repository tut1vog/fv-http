(** * DELTA24, DELTA25: no request and no attempt of the nginx proxy is lost

    From the runs of the proxy alone ([NgxProxy.prun]).  What a server is or
    does is not said.

    Two things are counted, and they are not the same:
    - a *request* of the client that was read whole, by its number on the
      client connection ([s_lives]);
    - an *attempt*: a request text on a server connection ([u_att]).  One
      request may have several.

    - [request_conserved]: each request read whole is in exactly one of three
      states: [Completed] (a whole response was given for it), [Active], or
      [Abandoned] (the connection ended, or the response was cut);
    - [attempt_conserved]: each attempt is in exactly one of [Answered],
      [Running], [Dropped]; and all but the last of a connection are answered;
    - [completed_stays], [abandoned_stays], [answered_stays], [dropped_stays]:
      the end states are for ever;
    - [settled_idle]: a connection that is open and without transaction has
      all its attempts written whole and answered.  This is found, not asked:
      [NgxProxy.PReuse] only asks for an open connection with nothing unread;
    - [one_source], [source_whole]: each response to the client has one source,
      each response of a server is the source of at most one, and it was given
      whole exactly if the server's was read to its end;
    - [answered_once]: of the attempts for one request at most one has a
      final response.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The client side: one final response for each request, in order *)
Inductive moves (cd : code) (n n' : st) : Prop :=
| MSide : side cd n n' -> moves cd n n'
| MAnswer h b u : answer h b u n n' -> moves cd n n'
| MPiece x u : piece x u n n' -> moves cd n n'.
Definition finals (n : st) : list out_ev := filter e_final (s_resp n).
Definition given (n : st) : nat := match s_cur n with Some o => if o_sent o then S (now n) else now n | None => length (s_lives n) end.
(** The state of the response that is being given, by the request object. *)
Definition Fits (n : st) (e : out_ev) : Prop := e_upto e = Whole \/ exists o, s_cur n = Some o /\ o_sent o = true /\ e_no e = now n /\ match e_upto e with Open => o_more o = true | Cut => o_more o = false /\ o_keep o = false | Whole => True end.
Record Turns (n : st) : Prop := mkTurns {
  tu_no : map e_no (finals n) = seq 0 (given n);
  tu_fits : forall e, In e (finals n) -> Fits n e;
  tu_hand : forall o, s_cur n = Some o -> (o_hand o = false -> o_sent o = false) /\ (o_left o = false -> o_hand o = true) /\ (o_more o = true -> o_sent o = true);
  tu_held : Held n;
  tu_more : forall o, s_cur n = Some o -> o_more o = true -> exists e, In e (finals n) /\ e_upto e = Open }.
Lemma finals_app a b n n' : s_resp n = a -> s_resp n' = a ++ b -> finals n' = finals n ++ filter e_final b.
Proof. unfold finals. intros -> ->. apply filter_app. Qed.
Lemma fits_same n n' e : (forall o, s_cur n = Some o -> o_sent o = true -> exists o', s_cur n' = Some o' /\ o_sent o' = true /\ now n' = now n /\ (o_more o = true -> o_more o' = true) /\ (o_more o = false -> o_more o' = false) /\ (o_keep o = false -> o_keep o' = false)) -> Fits n e -> Fits n' e.
Proof.
  intros H [W|(o & E & Se & No & M)]; [left; exact W|right]. destruct (H o E Se) as (o' & E' & Se' & N' & M1 & M2 & M3). exists o'. do 2 (split; [assumption|]). split; [congruence|]. destruct (e_upto e); intuition.
Qed.
Lemma seq_snoc a n : seq a (S n) = seq a n ++ [a + n]. Proof. rewrite <- Nat.add_1_r. apply seq_app. Qed.
Lemma turns0 : Turns s0. Proof. split; try reflexivity; intros; try discriminate; try contradiction. Qed.
Lemma kept_turns s bg at0 tb nx x out g w t k ls E F F' : Turns (N (Some (Obj s true false true [] false true bg (Some at0) tb)) nx out false g w t k ls E F) -> Turns (N None (Some x) [] false g w t c0 ls E F').
Proof.
  intros [T1 T2 T3 T4 T5]. split; try discriminate.
  - unfold finals, given, now in *. cbn [s_cur s_resp s_lives o_sent o_left] in *. rewrite T1. destruct (T4 _ eq_refl) as (_ & X). destruct (X eq_refl eq_refl) as (l0 & l & E1 & _). cbn [s_lives] in E1. rewrite E1, length_app, Nat.add_comm. reflexivity.
  - intros e I. left. destruct (T2 e I) as [W|(o & E1 & _ & _ & M)]; [exact W|]. injection E1 as <-. cbn in M. destruct (e_upto e); [discriminate M|reflexivity|destruct M; discriminate].
Qed.
Local Ltac keeps := cbn [s_cur o_sent o_more o_keep now o_left s_lives]; intros ? [= <-]; cbn [o_sent o_more o_keep]; intros; eexists; split; [reflexivity|]; cbn; repeat split; auto; try congruence.
Lemma turns_side cd n n' : side cd n n' -> Turns n -> Turns n'.
Proof.
  intros S T. pose proof (held_side _ _ _ S (tu_held _ T)) as Hd. destruct T as [T1 T2 T3 T4 T5].
  destruct S.
  all: match goal with
    | |- Turns (N None _ _ _ _ _ _ _ _ _ _) => idtac
    | |- _ => split; [| | |exact Hd|]; unfold finals, given, now in *; cbn [s_cur s_resp s_lives] in *; rewrite ?filter_app; cbn [filter e_final]; rewrite ?app_nil_r; try exact T1; try exact T3; try exact T5; try (intros e0 I0; refine (fits_same _ _ _ _ (T2 e0 I0)); solve [keeps]) end.
  all: try (match goal with |- forall o, Some _ = Some o -> _ => intros o0 [= <-]; cbn [o_hand o_left o_sent o_more] in *; first [specialize (T3 _ eq_refl)|idtac]; first [specialize (T5 _ eq_refl)|idtac]; cbn [o_hand o_left o_sent o_more] in *; try tauto; try discriminate end).
  - intros e I. destruct (T2 e I) as [W|(o & E1 & _)]; [left; exact W|discriminate E1].
  - auto.
  - intros e I. destruct (T3 _ eq_refl) as (Q & _). specialize (Q eq_refl). cbn [o_sent] in Q. subst sn. destruct (T2 e I) as [W|(o & E1 & E2 & _)]; [left; exact W|injection E1 as <-; discriminate E2].
  - rewrite T1. cbn [o_sent o_left]. rewrite length_app, Nat.add_comm. reflexivity.
  - intros e I. refine (fits_same _ _ _ _ (T2 e I)). intros o [= <-] Se. eexists. split; [reflexivity|]. cbn in *. rewrite length_app, Nat.add_comm. auto.
  - eapply kept_turns. exact (mkTurns _ T1 T2 T3 T4 T5).
  - eapply kept_turns. exact (mkTurns _ T1 T2 T3 T4 T5).
  - intros e I. refine (fits_same _ _ _ _ (T2 e I)). intros o E1 Se. exists o. cbn in *. auto 8.
Qed.
Lemma turns_answer h b u n n' : answer h b u n n' -> Turns n -> Turns n'.
Proof.
  intros S T. pose proof (held_answer _ _ _ _ _ S (tu_held _ T)) as Hd. destruct T as [T1 T2 T3 T4 T5]. destruct S. subst a. split; [| | |exact Hd|]; unfold finals in *; cbn [s_cur s_resp] in *; rewrite ?filter_app; cbn [filter e_final].
  - rewrite map_app, T1. unfold given, now. cbn [s_cur o_sent o_left s_lives map e_no]. rewrite seq_snoc. reflexivity.
  - intros e I. apply in_app_or in I as [I|[<-|[]]].
    + left. destruct (T2 e I) as [W|(o & E1 & E2 & _)]; [exact W|]. injection E1 as <-. discriminate E2.
    + destruct u; [|left; reflexivity]. right. eexists. split; [reflexivity|]. repeat split.
  - intros o [= <-]. cbn. repeat split; auto; discriminate.
  - intros o [= <-] M. cbn in M. subst u. eexists. split; [apply in_or_app; right; left; reflexivity|reflexivity].
Qed.
Lemma no_unique n e e' : Turns n -> In e (finals n) -> In e' (finals n) -> e_no e = e_no e' -> e = e'.
Proof.
  intros T I I' Q. pose proof (seq_NoDup (given n) 0) as Nd. rewrite <- (tu_no _ T) in Nd. apply in_split in I as (a & b & E). rewrite E in *. rewrite map_app in Nd. cbn in Nd. apply NoDup_remove_2 in Nd. rewrite in_app_iff in I'. destruct I' as [I'|[->|I']]; [|reflexivity|];
    destruct Nd; rewrite Q; apply in_or_app; [left|right]; apply in_map; exact I'.
Qed.
Lemma turns_piece x u n n' : piece x u n n' -> Turns n -> Turns n'.
Proof.
  intros S T. pose proof (held_piece _ _ _ _ S (tu_held _ T)) as Hd. pose proof T as T0. destruct T as [T1 T2 T3 T4 T5]. destruct S as [s lf b kp bg at0 tb nx out g w t k ls E F n y Hx].
  assert (L : In (OutEv n true y Open) (filter e_final (E ++ [OutEv n true y Open]))) by (rewrite filter_app; apply in_or_app; right; left; reflexivity).
  assert (Nn : n = now (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k ls (E ++ [OutEv n true y Open]) F)) by (destruct (T2 _ L) as [W|(o & _ & _ & N & _)]; [discriminate W|exact N]).
  split; [| | |exact Hd|]; unfold finals in *; cbn [s_cur s_resp] in *.
  - rewrite filter_app, map_app in *. exact T1.
  - intros e I. rewrite filter_app in I. apply in_app_or in I as [I|[<-|[]]].
    + left. destruct (T2 e) as [W|(o & E1 & E2 & Nx & M)]; [rewrite filter_app; apply in_or_app; auto|exact W|]. exfalso. rewrite <- Nn in Nx. assert (Nd : NoDup (map e_no (filter e_final (E ++ [OutEv n true y Open])))) by (rewrite T1; apply seq_NoDup). rewrite filter_app, map_app in Nd. cbn in Nd.
      apply NoDup_remove_2 in Nd. apply Nd. rewrite app_nil_r, <- Nx. apply in_map. exact I.
    + right. eexists. split; [reflexivity|]. split; [reflexivity|]. split; [exact Nn|]. destruct u; cbn; auto.
  - intros o [= <-]. destruct (T3 _ eq_refl) as (Q1 & Q2 & Q3). cbn in *. auto.
  - intros o [= <-] M. cbn in M. destruct u; try discriminate M. eexists. split; [rewrite filter_app; apply in_or_app; right; left; reflexivity|reflexivity].
Qed.
Lemma turns_moves cd n n' : moves cd n n' -> Turns n -> Turns n'.
Proof. intros [S|h b u S|x u S]; [exact (turns_side _ _ _ S)|exact (turns_answer _ _ _ _ _ S)|exact (turns_piece _ _ _ _ S)]. Qed.

(** *** Requests *)
Definition Completed (n : st) (i : nat) : Prop := exists e, In e (finals n) /\ e_no e = i /\ e_upto e = Whole.
Definition Active (n : st) (i : nat) : Prop := s_shut n = false /\ exists o, s_cur n = Some o /\ now n = i /\ (o_sent o = false \/ o_more o = true).
Definition Abandoned (n : st) (i : nat) : Prop := (exists e, In e (finals n) /\ e_no e = i /\ e_upto e = Cut) \/
  (s_shut n = true /\ exists o, s_cur n = Some o /\ now n = i /\ (o_sent o = false \/ o_more o = true)).
(** Of three statements exactly one holds. *)
Definition one_of (A B C : Prop) : Prop := (A /\ ~ B /\ ~ C) \/ (~ A /\ B /\ ~ C) \/ (~ A /\ ~ B /\ C).
Lemma open_not_given n o e : Turns n -> s_cur n = Some o -> (o_sent o = false \/ o_more o = true) -> In e (finals n) -> e_no e = now n -> e_upto e = Open.
Proof.
  intros T Eo H I No. destruct H as [Se|Mo].
  - exfalso. assert (J : In (e_no e) (map e_no (finals n))) by (apply in_map; exact I). rewrite (tu_no _ T) in J. apply in_seq in J. unfold given in J. rewrite Eo, Se in J. lia.
  - destruct (tu_more _ T _ Eo Mo) as (e' & I' & Op). enough (e = e') by congruence. apply (no_unique n); auto. destruct (tu_fits _ T _ I') as [W|(o' & _ & _ & N & _)]; congruence.
Qed.
Theorem client_conserved n i : Turns n -> i < length (s_lives n) -> one_of (Completed n i) (Active n i) (Abandoned n i).
Proof.
  intros T L. destruct (s_cur n) as [o|] eqn:Eo.
  - destruct (Nat.eq_dec i (now n)) as [->|Ne].
    + destruct (o_sent o && negb (o_more o)) eqn:B.
      * apply andb_true_iff in B as (Se & Mo). apply negb_true_iff in Mo. assert (J : In (now n) (map e_no (finals n))) by (rewrite (tu_no _ T); apply in_seq; unfold given; rewrite Eo, Se; lia).
        apply in_map_iff in J as (e & No & I). assert (Na : ~ (o_sent o = false \/ o_more o = true)) by (intros [X|X]; congruence).
        assert (Nact : ~ Active n (now n)) by (intros (_ & o' & E' & _ & X); replace o' with o in X by congruence; auto).
        assert (Up : e_upto e = Whole \/ e_upto e = Cut) by (destruct (tu_fits _ T _ I) as [W|(o' & E' & _ & _ & M)]; [auto|]; replace o' with o in M by congruence; destruct (e_upto e); [congruence|auto|auto]).
        destruct Up as [Up|Up]; [left; split; [exists e; auto|]|right; right; split; [|split; [exact Nact|left; exists e; auto]]].
        -- split; [exact Nact|]. intros [(e' & I' & No' & Up')|(_ & o' & E' & _ & X)]; [|replace o' with o in X by congruence; auto]. assert (e = e') by (apply (no_unique n); congruence). congruence.
        -- intros (e' & I' & No' & Up'). assert (e = e') by (apply (no_unique n); congruence). congruence.
      * assert (H : o_sent o = false \/ o_more o = true) by (destruct (o_sent o), (o_more o); auto; discriminate B).
        assert (Nc : forall e, In e (finals n) -> e_no e = now n -> e_upto e = Open) by (intros e; exact (open_not_given n o e T Eo H)).
        right. destruct (s_shut n) eqn:Sh; [right|left]; (split; [intros (e & I & No & W); rewrite (Nc e I No) in W; discriminate W|]).
        -- split; [intros (X & _); congruence|]. right. split; [exact Sh|]. exists o. auto.
        -- split; [split; [exact Sh|exists o; auto]|]. intros [(e & I & No & W)|(X & _)]; [rewrite (Nc e I No) in W; discriminate W|congruence].
    + assert (J : In i (map e_no (finals n))) by (rewrite (tu_no _ T); apply in_seq; unfold given, now in *; rewrite Eo in *; destruct (o_left o), (o_sent o); lia). apply in_map_iff in J as (e & No & I).
      assert (W : e_upto e = Whole) by (destruct (tu_fits _ T _ I) as [W|(_ & _ & _ & X & _)]; [exact W|congruence]). left. split; [exists e; auto|]. split; [intros (_ & o' & _ & X & _); congruence|].
      intros [(e' & I' & No' & Up')|(_ & o' & _ & X & _)]; [|congruence]. assert (e = e') by (apply (no_unique n); congruence). congruence.
  - assert (J : In i (map e_no (finals n))) by (rewrite (tu_no _ T); apply in_seq; unfold given; rewrite Eo; lia). apply in_map_iff in J as (e & No & I).
    assert (W : e_upto e = Whole) by (destruct (tu_fits _ T _ I) as [W|(o' & X & _)]; [exact W|congruence]). left. split; [exists e; auto|]. split; [intros (_ & o' & X & _); congruence|].
    intros [(e' & I' & No' & Up')|(_ & o' & X & _)]; [|congruence]. assert (e = e') by (apply (no_unique n); congruence). congruence.
Qed.
Lemma final_stays n n' e : Onward n n' -> In e (finals n) -> e_upto e = Whole -> In e (finals n').
Proof. intros O I W. apply filter_In in I as (I & Fi). apply In_nth_error in I as (m & E). destruct (on_resp _ _ O _ _ E) as (_ & e' & E' & _ & _ & Q). rewrite (Q W) in E'. apply filter_In. split; [exact (nth_error_In _ _ E')|exact Fi]. Qed.
Theorem client_completed_stays n n' i : Onward n n' -> Completed n i -> Completed n' i.
Proof. intros O (e & I & No & W). exists e. split; [exact (final_stays _ _ _ O I W)|auto]. Qed.
Lemma shut_still cd n n' : moves cd n n' -> s_shut n = false. Proof. intros [S|h b u S|x u S]; destruct S; reflexivity. Qed.
Theorem client_abandoned_stays cd n n' i : moves cd n n' -> Turns n -> Abandoned n i -> Abandoned n' i.
Proof.
  intros M T [(e & I & No & W)|(Sh & _)]; [|rewrite (shut_still _ _ _ M) in Sh; discriminate Sh]. left. exists e. split; [|auto]. destruct M as [S|h b u S|x u S].
  - unfold finals in *. destruct S; cbn [s_resp] in *; try exact I. rewrite filter_app. apply in_or_app. auto.
  - unfold finals in *. destruct S. subst a. cbn [s_resp] in *. rewrite filter_app. apply in_or_app. auto.
  - unfold finals in *. destruct S. cbn [s_resp] in *. rewrite filter_app in *. apply in_app_or in I as [I|[<-|[]]]; [apply in_or_app; auto|discriminate W].
Qed.

(** ** The proxy *)
Section PROXY.
Variables (cd : code) (host : list Z).
Local Abbreviation Pstep := (pstep cd host).
Local Abbreviation Prun := (prun cd host).
Lemma own_moves n n' : own n n' -> moves cd n n'. Proof. intros (h & b & m & r & A & _). exact (MAnswer _ _ _ _ _ _ A). Qed.
Lemma pstep_moves s s' : Pstep s s' -> p_n s' = p_n s \/ moves cd (p_n s) (p_n s').
Proof.
  intros S. destruct S; cbn [p_n]; auto; try (right; first [apply own_moves; assumption|apply MSide; assumption|eapply MAnswer; eassumption|eapply MPiece; eassumption]).
  destruct (over f'); [right; eapply MPiece; eassumption|]. destruct H1 as [(_ & ->)|(_ & X)]; [auto|right; eapply MPiece; exact X].
Qed.
Theorem px_turns s : Prun s -> Turns (p_n s).
Proof. induction 1 as [|s s' _ IH S]; [exact turns0|]. destruct (pstep_moves _ _ S) as [->|M]; [exact IH|exact (turns_moves _ _ _ M IH)]. Qed.
Theorem request_conserved s i : Prun s -> i < length (s_lives (p_n s)) -> one_of (Completed (p_n s) i) (Active (p_n s) i) (Abandoned (p_n s) i).
Proof. intros R. exact (client_conserved _ _ (px_turns _ R)). Qed.
Theorem completed_stays s s' i : Pstep s s' -> Completed (p_n s) i -> Completed (p_n s') i.
Proof. intros S. exact (client_completed_stays _ _ _ (proj1 (pstep_onward _ _ _ _ S))). Qed.
Theorem abandoned_stays s s' i : Prun s -> Pstep s s' -> Abandoned (p_n s) i -> Abandoned (p_n s') i.
Proof. intros R S. destruct (pstep_moves _ _ S) as [->|M]; [auto|]. exact (client_abandoned_stays _ _ _ _ M (px_turns _ R)). Qed.

(** *** Attempts *)
Definition Ends (l : list rd) : Prop := forall r, In r l -> r_end r <> None.
Definition fors (u : uconn) : list nat := map r_for (filter r_fin (u_rd u)).
Definition AtHead (u : uconn) : Prop := u_att u <> [] /\ fors u = seq 0 (pred (length (u_att u))) /\ Ends (u_rd u).
Definition AtBody (u : uconn) : Prop := u_att u <> [] /\ fors u = seq 0 (length (u_att u)) /\ exists l r, u_rd u = l ++ [r] /\ Ends l /\ r_end r = None /\ r_fin r = true.
Definition AtRest (u : uconn) : Prop := fors u = seq 0 (length (u_att u)) /\ Ends (u_rd u).
Definition On (x : tx) (u : uconn) : Prop := match t_ph x with TWait => True | THead _ _ => AtHead u | TBody _ _ _ _ => AtBody u | TDone _ _ => AtRest u end.
Record ConnRun (s : pst) (k : nat) (u : uconn) : Prop := mkConnRun {
  cr_on : forall x, p_tx s = Some x -> tx_on (p_tx s) = Some k -> On x u /\ (u_open u = false -> s_shut (p_n s) = true);
  cr_off : tx_on (p_tx s) <> Some k -> (u_open u = true -> AtRest u) /\ (AtHead u \/ AtBody u \/ AtRest u) }.
Definition Runs (s : pst) : Prop := forall k u, nth_error (p_cs s) k = Some u -> ConnRun s k u.
Lemma fors_app l l' : map r_for (filter r_fin (l ++ l')) = map r_for (filter r_fin l) ++ map r_for (filter r_fin l'). Proof. rewrite filter_app, map_app. reflexivity. Qed.
Lemma ends_snoc l r : Ends l -> r_end r <> None -> Ends (l ++ [r]). Proof. intros E N x I. apply in_app_or in I as [I|[<-|[]]]; auto. Qed.
Lemma on_any x u : t_ph x <> TWait -> On x u -> AtHead u \/ AtBody u \/ AtRest u. Proof. unfold On. destruct (t_ph x); auto. congruence. Qed.
Lemma ask_head u no x : AtRest u -> AtHead (asks u no x).
Proof. intros (F & E). unfold AtHead, fors in *. cbn [asks u_att u_rd]. rewrite length_app, Nat.add_comm. cbn. split; [destruct (u_att u); discriminate|auto]. Qed.
(** Of the connections only one changes; what is said of the others stays. *)
Lemma runs_set n n' cs t t' sr sr' k u u' : Runs (P n cs t sr) -> nth_error cs k = Some u -> (s_shut n = true -> s_shut n' = true) -> (forall j, j <> k -> tx_on t <> Some j /\ tx_on t' <> Some j) ->
  (ConnRun (P n cs t sr) k u -> ConnRun (P n' (setn k u' cs) t' sr') k u') -> Runs (P n' (setn k u' cs) t' sr').
Proof.
  intros R E Sh N H j v F. cbn [p_cs] in F. destruct (setn_find _ _ _ _ _ _ E F) as [(-> & ->)|(Ne & G)]; [exact (H (R _ _ E))|]. destruct (N j Ne) as (N1 & N2). destruct (R _ _ G) as [_ B]. split; [intros x _ T; contradiction|]. intros _. exact (B N1).
Qed.
Lemma shut_moves n n' : moves cd n n' -> s_shut n = true -> s_shut n' = true. Proof. intros M E. rewrite (shut_still _ _ _ M) in E. discriminate E. Qed.
Lemma rest_fin u e : AtBody u -> AtRest (reads u 0 (fin_at (u_rd u) e)).
Proof.
  intros (A & F & l & r & E & El & Er & Fr). unfold AtRest, fors in *. cbn [reads u_att u_rd]. rewrite E in *. rewrite fin_snoc, Er. rewrite fors_app in *. cbn [filter r_fin map r_for] in *. rewrite Fr in *. split; [exact F|]. apply ends_snoc; [exact El|discriminate].
Qed.
Lemma runs_step s s' : Pstep s s' -> Runs s -> Runs s'.
Proof.
  intros S R. assert (Mv : s_shut (p_n s) = true -> s_shut (p_n s') = true) by (destruct (pstep_moves _ _ S) as [->|M]; [auto|exact (shut_moves _ _ M)]).
  pose proof S as S0. destruct S; cbn [p_n] in Mv.
  - intros j v F. destruct (R j v F) as [A B]. split; [|exact B]. intros y E T. destruct (A y E T) as (A1 & A2). split; [exact A1|]. auto.
  - intros j v F. destruct (R j v F) as [A B]. split; [intros y E; discriminate E|exact B].
  - intros j v F. destruct (R j v F) as [A B]. split; [intros y E T; discriminate T|intros _; exact (B ltac:(discriminate))].
  - (* new *) intros j v F. cbn [p_cs] in F. destruct (Nat.lt_ge_cases j (length cs)) as [L|L].
    + rewrite nth_error_app1 in F by exact L. destruct (R j v F) as [_ B]. split; [cbn; intros y _ [= Z]; lia|]. intros _. exact (B ltac:(discriminate)).
    + rewrite nth_error_app2 in F by exact L. destruct (j - length cs) as [|z] eqn:D; [|destruct z; discriminate F]. injection F as <-. assert (j = length cs) as -> by lia.
      split; [|intros X; destruct X; reflexivity]. intros y [= <-] _. split; [|discriminate]. cbn. apply ask_head. split; [reflexivity|intros r []].
  - (* cached *) refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [_ B]. destruct (B ltac:(discriminate)) as (B1 & _). split; [|intros X; destruct X; reflexivity].
    intros y [= <-] _. split; [exact (ask_head _ _ _ (B1 H0))|]. cbn [asks u_open]. congruence.
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H0 Mv _ _); [intros j N; cbn [p_tx]; cbn in H |- *; destruct ph; split; congruence|]. intros [A _]. split; [|intros X; destruct X; exact H].
    intros y0 [= <-] _. split; [exact (proj1 (A _ eq_refl H))|discriminate].
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H0 Mv _ _); [intros j N; cbn [p_tx]; split; congruence|]. intros [A _]. split; [|intros X; destruct X; exact H]. intros y0 E _. split; [exact (proj1 (A _ E H))|discriminate].
  - (* 103 *) refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [A _]. split; [|intros X; destruct X; reflexivity]. intros y [= <-] _. destruct (A _ eq_refl eq_refl) as ((A1 & A2 & A3) & A4). split; [|exact A4].
    cbn. unfold AtHead, fors in *. cbn [reads u_att u_rd]. rewrite fors_app. cbn. rewrite app_nil_r. split; [exact A1|]. split; [exact A2|]. apply ends_snoc; [exact A3|discriminate].
  - (* the head *) clearbody f. refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; destruct (over f); split; congruence|]. intros [A _]. split; [|intros X; destruct X; cbn; destruct (over f); reflexivity].
    intros y [= <-] _. destruct (A _ eq_refl eq_refl) as ((A1 & A2 & A3) & A4). split; [|exact (fun X => Mv (A4 X))].
    assert (F : fors (reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))])) = seq 0 (length (u_att u))).
    { unfold fors in *. cbn [reads u_rd]. rewrite fors_app, A2. cbn. rewrite <- seq_snoc. f_equal. destruct (u_att u); [congruence|reflexivity]. }
    unfold On. cbn [t_ph]. destruct (over f); [split; [exact F|apply ends_snoc; [exact A3|discriminate]]|]. split; [exact A1|]. split; [exact F|]. do 2 eexists. split; [reflexivity|]. auto.
  - (* the body *) refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; destruct (over f'); split; congruence|]. intros [A _]. split; [|intros X; destruct X; cbn; destruct (over f'); reflexivity].
    intros y0 [= <-] _. destruct (A _ eq_refl eq_refl) as (A1 & A4). split; [|exact (fun X => Mv (A4 X))]. unfold On in *. cbn [t_ph] in *. destruct (over f'); [exact (rest_fin _ _ A1)|exact A1].
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [A _]. split; [intros y E; discriminate E|]. intros _. destruct (A _ eq_refl eq_refl) as (A1 & _). split; [discriminate|]. right. right. exact (rest_fin _ _ A1).
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [A _]. split; [intros y E; discriminate E|]. intros _. destruct (A _ eq_refl eq_refl) as (A1 & _). split; [discriminate|]. right. left. exact A1.
  - intros j v F. destruct (R j v F) as [A B]. split; [intros y E; discriminate E|]. intros _. destruct (Nat.eq_dec j k) as [->|N]; [|apply B; cbn; congruence]. destruct (A _ eq_refl eq_refl) as (A1 & _). split; [auto|right; right; exact A1].
  - (* kept, and what was left dropped *) refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [A _]. split; [intros y E; discriminate E|]. intros _. destruct (A _ eq_refl eq_refl) as (A1 & _). split; [intros _; exact A1|]. right. right. exact A1.
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [A _]. split; [intros y E; discriminate E|]. intros _. destruct (A _ eq_refl eq_refl) as (A1 & _). split; [discriminate|]. right. right. exact A1.
  - (* idle *) intros j v F. destruct (setn_find _ _ _ _ _ _ H0 F) as [(-> & ->)|(N & G)]; [|destruct (R _ _ G) as [A0 B0]; split; [exact A0|exact B0]]. destruct (R _ _ H0) as [_ B]. split; [intros y _ T; contradiction|]. intros _. split; [discriminate|]. exact (proj2 (B H)).
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [A _]. split; [intros y _ T; discriminate T|]. intros _. destruct (A _ eq_refl eq_refl) as (A1 & _). split; [discriminate|]. left. exact A1.
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H Mv _ _); [intros j N; cbn; split; congruence|]. intros [A _]. split; [intros y E; discriminate E|]. intros _. destruct (A _ eq_refl eq_refl) as (A1 & _). split; [discriminate|]. left. exact A1.
  - intros j v F. destruct (R j v F) as [A B]. split; [intros y E; discriminate E|]. intros _. exact (B ltac:(discriminate)).
  - intros j v F. destruct (R j v F) as [A B]. split; [intros y E; discriminate E|]. intros _. assert (Dc : tx_on (Some t) = Some j \/ tx_on (Some t) <> Some j) by (destruct (tx_on (Some t)) as [z|]; [destruct (Nat.eq_dec z j); [left|right]; congruence|right; discriminate]).
    destruct Dc as [E0|E0]; [|exact (B E0)]. destruct (H0 _ E0) as (w & Ew & Cw). cbn [p_cs] in F. rewrite Ew in F. injection F as <-. split; [congruence|]. destruct (A _ eq_refl E0) as (A1 & _). apply (on_any t); [|exact A1]. intros Z. cbn in E0. rewrite Z in E0. discriminate E0.
  - refine (runs_set _ _ _ _ _ _ _ _ _ _ R H1 Mv _ _); [intros j N; split; congruence|]. intros [A _]. split; [|intros X; destruct X; exact H0]. intros y E _. split; [exact (proj1 (A _ E H0))|auto].
Qed.
Theorem px_runs s : Prun s -> Runs s.
Proof. induction 1 as [|s s' _ IH S]; [intros [|k] u E; discriminate E|exact (runs_step _ _ S IH)]. Qed.

(** The states of attempt [i] on connection [k]. *)
Definition Answered (u : uconn) (i : nat) : Prop := exists r, In r (u_rd u) /\ r_fin r = true /\ r_for r = i /\ r_end r <> None.
Definition Running (s : pst) (k : nat) (u : uconn) (i : nat) : Prop := u_open u = true /\ S i = length (u_att u) /\ exists x, p_tx s = Some x /\ match t_ph x with THead j _ | TBody j _ _ _ => j = k | _ => False end.
Definition Dropped (u : uconn) (i : nat) : Prop := u_open u = false /\ S i = length (u_att u) /\ (AtHead u \/ AtBody u).
Lemma for_in u i : In i (fors u) -> exists r, In r (u_rd u) /\ r_fin r = true /\ r_for r = i.
Proof. unfold fors. intros I. apply in_map_iff in I as (r & E & I). apply filter_In in I as (I & F). exists r. auto. Qed.
Lemma in_for u r : In r (u_rd u) -> r_fin r = true -> In (r_for r) (fors u).
Proof. intros I F. unfold fors. apply in_map, filter_In. auto. Qed.
Lemma rest_all u i : AtRest u -> i < length (u_att u) -> Answered u i.
Proof. intros (F & E) L. destruct (for_in u i) as (r & I & Fi & Fo); [rewrite F; apply in_seq; lia|]. exists r. auto. Qed.
Lemma head_some u i : AtHead u -> i < length (u_att u) -> (S i < length (u_att u) /\ Answered u i) \/ (S i = length (u_att u) /\ ~ Answered u i).
Proof.
  intros (A & F & E) L. destruct (Nat.eq_dec (S i) (length (u_att u))) as [Q|Q]; [right|left; split; [lia|]].
  - split; [exact Q|]. intros (r & I & Fi & Fo & _). apply in_for in I; [|exact Fi]. rewrite F, Fo in I. apply in_seq in I. lia.
  - destruct (for_in u i) as (r & I & Fi & Fo); [rewrite F; apply in_seq; lia|]. exists r. auto.
Qed.
Lemma body_some u i : AtBody u -> i < length (u_att u) -> (S i < length (u_att u) /\ Answered u i) \/ (S i = length (u_att u) /\ ~ Answered u i).
Proof.
  intros (A & F & l & r & E & El & Er & Fr) L. assert (Fl : map r_for (filter r_fin l) = seq 0 (pred (length (u_att u))) /\ r_for r = pred (length (u_att u))).
  { unfold fors in F. rewrite E, fors_app in F. cbn in F. rewrite Fr in F. cbn in F. destruct (length (u_att u)) as [|n]; [lia|]. rewrite seq_snoc in F. apply app_inj_tail in F. exact F. }
  destruct Fl as (Fl & Fo). destruct (Nat.eq_dec (S i) (length (u_att u))) as [Q|Q]; [right|left; split; [lia|]].
  - split; [exact Q|]. intros (r0 & I & Fi & Fo0 & N). rewrite E in I. apply in_app_or in I as [I|[<-|[]]]; [|congruence].
    assert (J : In (r_for r0) (map r_for (filter r_fin l))) by (apply in_map, filter_In; auto). rewrite Fl, Fo0 in J. apply in_seq in J. lia.
  - assert (J : In i (map r_for (filter r_fin l))) by (rewrite Fl; apply in_seq; lia). apply in_map_iff in J as (r0 & Fo0 & I). apply filter_In in I as (I & Fi). exists r0. split; [rewrite E; apply in_or_app; auto|]. auto.
Qed.
Lemma not_both u i : AtHead u \/ AtBody u -> i < length (u_att u) -> (S i < length (u_att u) /\ Answered u i) \/ (S i = length (u_att u) /\ ~ Answered u i).
Proof. intros [H|H]; [exact (head_some _ _ H)|exact (body_some _ _ H)]. Qed.
Theorem attempt_state s k u i : Runs s -> nth_error (p_cs s) k = Some u -> i < length (u_att u) -> one_of (Answered u i) (Running s k u i) (Dropped u i) /\ (S i < length (u_att u) -> Answered u i).
Proof.
  intros R E L. destruct (R _ _ E) as [A B].
  assert (Rest : AtRest u -> ~ (AtHead u \/ AtBody u)).
  { intros Re [H|H]; [destruct (head_some _ (pred (length (u_att u))) H ltac:(lia)) as [(X & _)|(_ & X)]|destruct (body_some _ (pred (length (u_att u))) H ltac:(lia)) as [(X & _)|(_ & X)]]; try lia; apply X; apply rest_all; auto; lia. }
  assert (Main : (AtRest u /\ ~ (exists x, p_tx s = Some x /\ match t_ph x with THead j _ | TBody j _ _ _ => j = k | _ => False end)) \/ ((AtHead u \/ AtBody u) /\ (u_open u = true -> exists x, p_tx s = Some x /\ match t_ph x with THead j _ | TBody j _ _ _ => j = k | _ => False end))).
  { assert (Dc : tx_on (p_tx s) = Some k \/ tx_on (p_tx s) <> Some k) by (destruct (tx_on (p_tx s)) as [z|]; [destruct (Nat.eq_dec z k); [left|right]; congruence|right; discriminate]). destruct Dc as [D|D].
    - destruct (p_tx s) as [x|] eqn:Ex; [|discriminate D]. destruct (A x eq_refl D) as (A1 & _). unfold On in A1. cbn in D. destruct (t_ph x) as [|j c|j f c cl|j cl] eqn:Ph; try discriminate D; injection D as ->.
      + right. split; [auto|]. intros _. exists x. rewrite Ph. auto.
      + right. split; [auto|]. intros _. exists x. rewrite Ph. auto.
      + left. split; [exact A1|]. intros (y & [= <-] & Y). rewrite Ph in Y. exact Y.
    - destruct (B D) as (B1 & B2). assert (Nt : ~ (exists x, p_tx s = Some x /\ match t_ph x with THead j _ | TBody j _ _ _ => j = k | _ => False end)).
      { intros (x & Ex & Y). rewrite Ex in D. cbn in D. destruct (t_ph x); try contradiction; subst; congruence. }
      destruct B2 as [B2|[B2|B2]]; [right|right|left; auto]; (split; [auto|]; intros O; destruct (Rest (B1 O)); auto). }
  destruct Main as [(Re & Nt)|(Hb & Yt)].
  - split; [|intros _; exact (rest_all _ _ Re L)]. left. split; [exact (rest_all _ _ Re L)|]. split; [intros (_ & _ & X); auto|intros (_ & _ & X); exact (Rest Re X)].
  - destruct (not_both _ _ Hb L) as [(Q & An)|(Q & An)].
    + split; [|auto]. left. split; [exact An|]. split; [intros (_ & X & _); lia|intros (_ & X & _); lia].
    + split; [|lia]. right. destruct (u_open u) eqn:O; [left|right]; (split; [exact An|]).
      * split; [split; [exact O|auto]|]. intros (X & _). congruence.
      * split; [intros (X & _); congruence|]. split; [exact O|auto].
Qed.
Theorem attempt_conserved s k u i : Prun s -> nth_error (p_cs s) k = Some u -> i < length (u_att u) -> one_of (Answered u i) (Running s k u i) (Dropped u i) /\ (S i < length (u_att u) -> Answered u i).
Proof. intros R. exact (attempt_state _ _ _ _ (px_runs _ R)). Qed.
(** An open connection on which nothing runs. *)
Theorem idle_state s k u : Inv host s -> Runs s -> nth_error (p_cs s) k = Some u -> u_open u = true -> tx_on (p_tx s) <> Some k ->
  u_wire u = whole_of (u_att u) /\ (forall i, i < length (u_att u) -> Answered u i) /\ fors u = seq 0 (length (u_att u)) /\ Ends (u_rd u).
Proof.
  intros Iv R E O T. destruct (R _ _ E) as [_ B]. destruct (B T) as (B1 & _). specialize (B1 O). split; [|split; [intros i L; exact (rest_all _ _ B1 L)|exact B1]].
  destruct (iv_conn _ _ Iv _ _ E) as ((l & a & p & (Ea & _ & Ew) & _ & P) & _). rewrite Ew, (P T O), firstn_all, Ea, whole_app. unfold whole_of at 3. cbn. rewrite app_nil_r. reflexivity.
Qed.
Theorem settled_idle s k u : Prun s -> nth_error (p_cs s) k = Some u -> u_open u = true -> tx_on (p_tx s) <> Some k ->
  u_wire u = whole_of (u_att u) /\ (forall i, i < length (u_att u) -> Answered u i) /\ fors u = seq 0 (length (u_att u)) /\ Ends (u_rd u).
Proof. intros R. exact (idle_state _ _ _ (px_inv _ _ _ R) (px_runs _ R)). Qed.
Theorem answered_stays u u' i : UOn u u' -> Answered u i -> Answered u' i.
Proof.
  intros O (r & I & F & Fo & E). apply In_nth_error in I as (m & I). destruct (uo_rd _ _ O _ _ I) as (r' & I' & _ & F' & Fo' & E'). exists r'. split; [exact (nth_error_In _ _ I')|]. split; [congruence|]. split; [congruence|].
  destruct (r_end r) as [e|]; [|congruence]. rewrite (E' e eq_refl). discriminate.
Qed.
(** No step makes something of a dropped attempt.  A proxy whose client is gone
    may still read octets on a connection that it closed, but no head of a
    final response and no end. *)
Lemma setn_nth {T : Type} j k (y u v : T) l : nth_error l j = Some y -> nth_error l k = Some u -> (k <> j /\ nth_error (setn j v l) k = Some u) \/ (k = j /\ y = u /\ nth_error (setn j v l) k = Some v).
Proof. intros E F. destruct (Nat.eq_dec k j) as [->|N]; [right|left]; (split; [auto|]). - split; [congruence|]. exact (setn_at _ _ _ _ E). - rewrite setn_off; auto. Qed.
Lemma drop_same u v i : u_att v = u_att u -> u_rd v = u_rd u -> u_open v = false -> Dropped u i -> Dropped v i.
Proof. unfold Dropped, AtHead, AtBody, fors. intros -> -> -> (_ & H). auto. Qed.
Theorem dropped_stays s s' k u i : Prun s -> Pstep s s' -> nth_error (p_cs s) k = Some u -> Dropped u i -> exists u', nth_error (p_cs s') k = Some u' /\ Dropped u' i.
Proof.
  intros R S E D. pose proof (px_runs _ R) as Ru. pose proof D as (Op & _ & Hb).
  assert (No : ~ AtRest u). { intros Re. destruct D as (_ & Q & _). destruct (not_both _ i Hb ltac:(lia)) as [(X & _)|(_ & X)]; [lia|]. apply X, rest_all; [exact Re|lia]. }
  assert (Same : forall cs, nth_error cs k = Some u -> exists u', nth_error cs k = Some u' /\ Dropped u' i) by eauto.
  assert (Set1 : forall j y v, nth_error (p_cs s) j = Some y -> (k = j -> y = u -> Dropped v i) -> exists u', nth_error (setn j v (p_cs s)) k = Some u' /\ Dropped u' i).
  { intros j y v F H. destruct (setn_nth j k y u v _ F E) as [(_ & G)|(-> & -> & G)]; [eauto|]. exists v. auto. }
  destruct S; cbn [p_cs p_n] in *; try (apply Same; exact E).
  - apply Same. exact (more_nth _ _ _ _ (more_app _ _) E).
  - refine (Set1 _ _ _ H _). intros _ ->. congruence.
  - refine (Set1 _ _ _ H0 _). intros _ ->. congruence.
  - refine (Set1 _ _ _ H0 _). intros _ ->. congruence.
  - refine (Set1 _ _ _ H _). intros -> ->. destruct (cr_on _ _ _ (Ru _ _ E) _ eq_refl eq_refl) as ((A1 & A2 & A3) & _). split; [exact Op|]. split; [exact (proj1 (proj2 D))|left].
    unfold AtHead, fors in *. cbn [reads u_att u_rd]. rewrite fors_app. cbn. rewrite app_nil_r. split; [exact A1|]. split; [exact A2|]. apply ends_snoc; [exact A3|discriminate].
  - refine (Set1 _ _ _ H _). intros -> ->. destruct (cr_on _ _ _ (Ru _ _ E) _ eq_refl eq_refl) as (_ & X). specialize (X Op). cbn in X. assert (Y : s_shut n = false) by (eapply (shut_still cd); eapply MAnswer; eassumption); congruence.
  - refine (Set1 _ _ _ H _). intros -> ->. destruct (cr_on _ _ _ (Ru _ _ E) _ eq_refl eq_refl) as (_ & X). specialize (X Op). cbn in X. destruct (over f').
    + rewrite (shut_still cd _ _ (MPiece _ _ _ _ _ H1)) in X. discriminate X.
    + exact (drop_same _ _ _ eq_refl eq_refl Op D).
  - refine (Set1 _ _ _ H _). intros -> ->. destruct (cr_on _ _ _ (Ru _ _ E) _ eq_refl eq_refl) as (_ & X). specialize (X Op). cbn in X. rewrite (shut_still cd _ _ (MPiece _ _ _ _ _ H1)) in X. discriminate X.
  - refine (Set1 _ _ _ H _). intros _ ->. exact (drop_same u (closed u) i eq_refl eq_refl eq_refl D).
  - refine (Set1 _ _ _ H _). intros _ ->. exact (drop_same u (emptied u) i eq_refl eq_refl Op D).
  - refine (Set1 _ _ _ H _). intros _ ->. exact (drop_same u (closed u) i eq_refl eq_refl eq_refl D).
  - refine (Set1 _ _ _ H0 _). intros _ ->. exact (drop_same u (closed u) i eq_refl eq_refl eq_refl D).
  - refine (Set1 _ _ _ H _). intros _ ->. exact (drop_same u (closed u) i eq_refl eq_refl eq_refl D).
  - refine (Set1 _ _ _ H _). intros _ ->. exact (drop_same u (closed u) i eq_refl eq_refl eq_refl D).
  - refine (Set1 _ _ _ H1 _). intros _ ->. exact (drop_same u (closed u) i eq_refl eq_refl eq_refl D).
Qed.

(** *** Sources *)
Definition FE (n : st) (i : nat) (e : out_ev) : Prop := nth_error (s_resp n) i = Some e /\ e_final e = true.
Definition FR (cs : list uconn) (k m : nat) (r : rd) : Prop := (exists u, nth_error cs k = Some u /\ nth_error (u_rd u) m = Some r) /\ r_fin r = true.
Record Src (n : st) (cs : list uconn) (sr : list (nat * option (nat * nat))) : Prop := mkSrc {
  so_nd : NoDup (map fst sr);
  so_all : forall i e, FE n i e -> In i (map fst sr);
  so_own : forall i, In (i, None) sr -> exists e, FE n i e /\ e_upto e = Whole;
  so_of : forall i k m, In (i, Some (k, m)) sr -> exists e r, FE n i e /\ FR cs k m r /\ (r_end r <> None <-> e_upto e = Whole);
  so_rd : forall k m r, FR cs k m r -> exists i, In (i, Some (k, m)) sr;
  so_one : forall i i' q, In (i, Some q) sr -> In (i', Some q) sr -> i = i' }.
Definition Flows (n : st) (cs : list uconn) (t : option tx) (sr : list (nat * option (nat * nat))) : Prop :=
  forall x k f c cl, t = Some x -> t_ph x = TBody k f c cl -> exists i m e r, In (i, Some (k, m)) sr /\ FE n i e /\ e_upto e = Open /\ FR cs k m r /\ r_end r = None.
Lemma place_one n k i i' e e' : map e_no (finals n) = seq 0 k -> FE n i e -> FE n i' e' -> e_no e = e_no e' -> i = i'.
Proof.
  intros T [E F] [E' F'] Q. pose proof (seq_NoDup k 0) as Nd. rewrite <- T in Nd. unfold finals in Nd. clear T. revert i i' E E'. induction (s_resp n) as [|a l IH]; intros i i' E E'; [destruct i; discriminate E|].
  assert (Hd : forall j x, nth_error l j = Some x -> e_final x = true -> e_no a = e_no x -> e_final a = true -> False).
  { intros j x Ex Fx Qx Fa. cbn [filter] in Nd. rewrite Fa in Nd. cbn in Nd. apply NoDup_cons_iff in Nd as (Nx & _). apply Nx. rewrite Qx. apply in_map, filter_In. split; [exact (nth_error_In _ _ Ex)|exact Fx]. }
  destruct i as [|i], i' as [|i']; cbn in E, E'; [reflexivity| | |].
  - injection E as ->. destruct (Hd _ _ E' F' Q F).
  - injection E' as ->. destruct (Hd _ _ E F (eq_sym Q) F').
  - f_equal. apply IH; auto. cbn [filter] in Nd. destruct (e_final a); [apply NoDup_cons_iff in Nd; tauto|exact Nd].
Qed.
Lemma place_unique n i i' e e' : Turns n -> FE n i e -> FE n i' e' -> e_no e = e_no e' -> i = i'.
Proof. intros T. exact (place_one _ _ _ _ _ _ (tu_no _ T)). Qed.
Lemma fe_app n n' e : s_resp n' = s_resp n ++ [e] -> forall i x, FE n' i x <-> FE n i x \/ (i = length (s_resp n) /\ x = e /\ e_final e = true).
Proof.
  intros Q i x. unfold FE. rewrite Q. destruct (Nat.lt_ge_cases i (length (s_resp n))) as [L|L].
  - rewrite nth_error_app1 by exact L. split; [auto|]. intros [H|(-> & _)]; [exact H|lia].
  - rewrite nth_error_app2 by exact L. split.
    + intros [H F]. destruct (i - length (s_resp n)) as [|z] eqn:D; [|destruct z; discriminate H]. injection H as <-. right. split; [lia|auto].
    + intros [[H F]|(-> & -> & F)]; [assert (i < length (s_resp n)) by (apply nth_error_Some; congruence); lia|]. rewrite Nat.sub_diag. auto.
Qed.
Lemma side_fe n n' : side cd n n' -> forall i e, FE n' i e <-> FE n i e.
Proof.
  intros S. assert (H : s_resp n' = s_resp n \/ exists e, s_resp n' = s_resp n ++ [e] /\ e_final e = false) by (destruct S; cbn [s_resp]; auto; right; eexists; split; reflexivity).
  destruct H as [H|(e & H & F)]; intros i x; [unfold FE; rewrite H; tauto|]. rewrite (fe_app _ _ _ H). split; [|auto]. intros [X|(_ & _ & X)]; [exact X|congruence].
Qed.
Lemma answer_at h b u n n' : answer h b u n n' -> exists x, s_resp n' = s_resp n ++ [OutEv (now n) true x (if u then Open else Whole)].
Proof. intros S. destruct S. subst. eexists. reflexivity. Qed.
Lemma own_at n n' : own n n' -> exists x, s_resp n' = s_resp n ++ [OutEv (now n) true x Whole].
Proof. intros (h & b & m & r & A & _). exact (answer_at _ _ _ _ _ A). Qed.
Lemma fr_set cs j u v : nth_error cs j = Some u -> forall k m r, FR (setn j v cs) k m r <-> (k <> j /\ FR cs k m r) \/ (k = j /\ nth_error (u_rd v) m = Some r /\ r_fin r = true).
Proof.
  intros E k m r. unfold FR. split.
  - intros ((w & F & G) & Fi). destruct (setn_find _ _ _ _ _ _ E F) as [(-> & ->)|(N & H)]; [right; auto|left; eauto 6].
  - intros [(N & (w & F & G) & Fi)|(-> & G & Fi)]; (split; [|exact Fi]); eexists; (split; [|exact G]); [rewrite setn_off by exact N; exact F|exact (setn_at _ _ _ _ E)].
Qed.
Lemma fr_same cs j u v : nth_error cs j = Some u -> u_rd v = u_rd u -> forall k m r, FR (setn j v cs) k m r <-> FR cs k m r.
Proof.
  intros E Q k m r. rewrite (fr_set _ _ _ _ E), Q. destruct (Nat.eq_dec k j) as [->|N]; [|tauto]. unfold FR. split; [intros [(X & _)|(_ & G & Fi)]; [tauto|eauto]|]. intros ((w & F & G) & Fi). right. rewrite E in F. injection F as <-. auto.
Qed.
Lemma fr_snoc cs j u v r0 : nth_error cs j = Some u -> u_rd v = u_rd u ++ [r0] -> forall k m r, FR (setn j v cs) k m r <-> FR cs k m r \/ (k = j /\ m = length (u_rd u) /\ r = r0 /\ r_fin r0 = true).
Proof.
  intros E Q k m r. rewrite (fr_set _ _ _ _ E), Q. destruct (Nat.eq_dec k j) as [->|N]; [|split; [intros [(_ & X)|(X & _)]; auto; contradiction|intros [X|(X & _)]; auto; contradiction]].
  destruct (Nat.lt_ge_cases m (length (u_rd u))) as [L|L].
  - rewrite nth_error_app1 by exact L. unfold FR. split; [intros [(X & _)|(_ & G & Fi)]; [tauto|left; eauto]|]. intros [((w & F & G) & Fi)|(_ & -> & _)]; [|lia]. right. rewrite E in F. injection F as <-. auto.
  - rewrite nth_error_app2 by exact L. split.
    + intros [(X & _)|(_ & G & Fi)]; [tauto|]. destruct (m - length (u_rd u)) as [|z] eqn:D; [|destruct z; discriminate G]. injection G as <-. right. repeat split; [lia|exact Fi].
    + intros [((w & F & G) & Fi)|(_ & -> & -> & Fi)]; [rewrite E in F; injection F as <-; assert (m < length (u_rd u)) by (apply nth_error_Some; congruence); lia|]. right. rewrite Nat.sub_diag. auto.
Qed.
Lemma fr_last cs j u v l r0 r1 : nth_error cs j = Some u -> u_rd u = l ++ [r0] -> u_rd v = l ++ [r1] -> r_fin r1 = true -> forall k m r, FR (setn j v cs) k m r <-> (~ (k = j /\ m = length l) /\ FR cs k m r) \/ (k = j /\ m = length l /\ r = r1).
Proof.
  intros E Q Q' F1 k m r. rewrite (fr_set _ _ _ _ E), Q'. destruct (Nat.eq_dec k j) as [->|N]; [|split; [intros [(_ & X)|(X & _)]; [left; split; [tauto|exact X]|contradiction]|intros [(_ & X)|(X & _)]; [auto|contradiction]]].
  destruct (Nat.lt_trichotomy m (length l)) as [L|[->|L]].
  - rewrite nth_error_app1 by exact L. unfold FR. split; [intros [(X & _)|(_ & G & Fi)]; [tauto|left; split; [lia|]; split; [exists u; split; [exact E|rewrite Q, nth_error_app1 by exact L; exact G]|exact Fi]]|].
    intros [(_ & (w & F & G) & Fi)|(_ & -> & _)]; [|lia]. right. rewrite E in F. injection F as <-. rewrite Q, nth_error_app1 in G by exact L. auto.
  - rewrite nth_error_app2, Nat.sub_diag by lia. cbn. split; [intros [(X & _)|(_ & [= <-] & _)]; [tauto|auto]|]. intros [(X & _)|(_ & _ & ->)]; [tauto|auto].
  - split; [intros [(X & _)|(_ & G & _)]; [tauto|]|intros [(_ & (w & F & G) & _)|(_ & -> & _)]; [|lia]].
    + assert (m < length (l ++ [r1])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia.
    + rewrite E in F. injection F as <-. assert (m < length (u_rd u)) by (apply nth_error_Some; congruence). rewrite Q, length_app in H. cbn in H. lia.
Qed.
Lemma fr_new cs v : u_rd v = [] -> forall k m r, FR (cs ++ [v]) k m r <-> FR cs k m r.
Proof.
  intros Q k m r. unfold FR. split; intros ((w & F & G) & Fi); (split; [|exact Fi]).
  - destruct (Nat.lt_ge_cases k (length cs)) as [L|L]; [rewrite nth_error_app1 in F by exact L; eauto|]. rewrite nth_error_app2 in F by exact L. destruct (k - length cs) as [|z]; [|destruct z; discriminate F]. injection F as <-. rewrite Q in G. destruct m; discriminate G.
  - exists w. split; [exact (more_nth _ _ _ _ (more_app _ _) F)|exact G].
Qed.

Lemma src_quiet n n' cs cs' sr : (forall i e, FE n' i e <-> FE n i e) -> (forall k m r, FR cs' k m r <-> FR cs k m r) -> Src n cs sr -> Src n' cs' sr.
Proof.
  intros A B [S1 S2 S3 S4 S5 S6]. split; auto.
  - intros i e F. apply A in F. eauto.
  - intros i I. destruct (S3 i I) as (e & F & W). exists e. rewrite A. auto.
  - intros i k m I. destruct (S4 i k m I) as (e & r & F & G & W). exists e, r. rewrite A, B. auto.
  - intros k m r F. apply B in F. eauto.
Qed.
Lemma flows_quiet n n' cs cs' t t' sr : (forall i e, FE n' i e <-> FE n i e) -> (forall k m r, FR cs' k m r <-> FR cs k m r) -> (forall x k f c cl, t' = Some x -> t_ph x = TBody k f c cl -> exists y f0, t = Some y /\ t_ph y = TBody k f0 c cl) -> Flows n cs t sr -> Flows n' cs' t' sr.
Proof. intros A B C H x k f c cl E P. destruct (C _ _ _ _ _ E P) as (y & f0 & E' & P'). destruct (H _ _ _ _ _ E' P') as (i & m & e & r & I & F & U & G & N). exists i, m, e, r. rewrite A, B. auto. Qed.
Lemma src_bound n cs sr i : Src n cs sr -> In i (map fst sr) -> i < length (s_resp n).
Proof.
  intros S I. apply in_map_iff in I as ([j [[k m]|]] & <- & I); cbn [fst].
  - destruct (so_of _ _ _ S _ _ _ I) as (e & _ & (E & _) & _). apply nth_error_Some. congruence.
  - destruct (so_own _ _ _ S _ I) as (e & (E & _) & _). apply nth_error_Some. congruence.
Qed.
Lemma nodup_snoc {T : Type} (l : list T) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof. intros N I. apply NoDup_app; [exact N|repeat constructor; intros []|]. intros y H [<-|[]]. contradiction. Qed.
Lemma src_own n n' cs cs' sr e : s_resp n' = s_resp n ++ [e] -> e_final e = true -> e_upto e = Whole -> (forall k m r, FR cs' k m r <-> FR cs k m r) -> Src n cs sr -> Src n' cs' (sr ++ [(length (s_resp n), None)]).
Proof.
  intros Q Fi W B S. pose proof (fe_app _ _ _ Q) as A. pose proof S as [S1 S2 S3 S4 S5 S6]. split.
  - rewrite map_app. apply nodup_snoc; [exact S1|]. intros I. apply (src_bound _ _ _ _ S) in I. cbn in I. lia.
  - intros i x F. rewrite map_app. apply in_or_app. apply A in F as [F|(-> & _)]; [left; eauto|right; left; reflexivity].
  - intros i I. apply in_app_or in I as [I|[[= <-]|[]]]; [destruct (S3 i I) as (x & F & X); exists x; rewrite A; auto|]. exists e. rewrite A. auto.
  - intros i k m I. apply in_app_or in I as [I|[[=]|[]]]. destruct (S4 i k m I) as (x & r & F & G & X). exists x, r. rewrite A, B. auto.
  - intros k m r F. apply B in F. destruct (S5 _ _ _ F) as (i & I). exists i. apply in_or_app. auto.
  - intros i i' q I I'. apply in_app_or in I as [I|[[=]|[]]]. apply in_app_or in I' as [I'|[[=]|[]]]. eauto.
Qed.
Lemma src_head n n' cs cs' sr e k m r : s_resp n' = s_resp n ++ [e] -> e_final e = true -> (r_end r <> None <-> e_upto e = Whole) -> (forall x, ~ FR cs k m x) -> (forall k' m' r', FR cs' k' m' r' <-> FR cs k' m' r' \/ (k' = k /\ m' = m /\ r' = r)) ->
  Src n cs sr -> Src n' cs' (sr ++ [(length (s_resp n), Some (k, m))]).
Proof.
  intros Q Fi W No B S. pose proof (fe_app _ _ _ Q) as A. pose proof S as [S1 S2 S3 S4 S5 S6].
  assert (Nq : forall i, ~ In (i, Some (k, m)) sr) by (intros i I; destruct (S4 _ _ _ I) as (_ & x & _ & G & _); exact (No _ G)). split.
  - rewrite map_app. apply nodup_snoc; [exact S1|]. intros I. apply (src_bound _ _ _ _ S) in I. cbn in I. lia.
  - intros i x F. rewrite map_app. apply in_or_app. apply A in F as [F|(-> & _)]; [left; eauto|right; left; reflexivity].
  - intros i I. apply in_app_or in I as [I|[[=]|[]]]. destruct (S3 i I) as (x & F & X). exists x. rewrite A. auto.
  - intros i k0 m0 I. apply in_app_or in I as [I|[[= <- <- <-]|[]]].
    + destruct (S4 _ _ _ I) as (x & y & F & G & X). exists x, y. rewrite A, B. auto.
    + exists e, r. rewrite A, B. auto 8.
  - intros k0 m0 x F. apply B in F as [F|(-> & -> & _)]; [destruct (S5 _ _ _ F) as (i & I); exists i; apply in_or_app; auto|]. eexists. apply in_or_app. right. left. reflexivity.
  - intros i i' q I I'. apply in_app_or in I as [I|[Z|[]]]; apply in_app_or in I' as [I'|[Z'|[]]]; [eauto|injection Z' as; subst|injection Z as; subst|congruence]; exfalso; eapply Nq; eassumption.
Qed.
Lemma fst_unique {T : Type} (l : list (nat * T)) i o o' : NoDup (map fst l) -> In (i, o) l -> In (i, o') l -> o = o'.
Proof.
  induction l as [|a l IH]; [contradiction|]. intros N I I'. cbn in N. apply NoDup_cons_iff in N as (Nx & N). destruct I as [E|I], I' as [E'|I']; [congruence| | |auto]; exfalso; apply Nx; [apply (in_map fst) in I'; rewrite E; exact I'|apply (in_map fst) in I; rewrite E'; exact I].
Qed.
Lemma src_change n n' cs cs' sr i0 e0 e1 k m r0 r1 : In (i0, Some (k, m)) sr -> FE n i0 e0 -> (forall i e, FE n' i e <-> (i <> i0 /\ FE n i e) \/ (i = i0 /\ e = e1)) -> FR cs k m r0 -> (forall k' m' r', FR cs' k' m' r' <-> (~ (k' = k /\ m' = m) /\ FR cs k' m' r') \/ (k' = k /\ m' = m /\ r' = r1)) ->
  (r_end r1 <> None <-> e_upto e1 = Whole) -> Src n cs sr -> Src n' cs' sr.
Proof.
  intros I0 F0 A G0 B W [S1 S2 S3 S4 S5 S6].
  assert (U : forall o, In (i0, o) sr -> o = Some (k, m)) by (intros o I; exact (fst_unique _ _ _ _ S1 I I0)).
  split; auto.
  - intros i e F. apply A in F as [(_ & F)|(-> & _)]; eauto.
  - intros i I. destruct (S3 i I) as (e & F & X). exists e. split; [|exact X]. apply A. left. split; [|exact F]. intros ->. discriminate (U _ I).
  - intros i k' m' I. destruct (Nat.eq_dec i i0) as [->|N].
    + injection (U _ I) as -> ->. exists e1, r1. rewrite A, B. auto 8.
    + destruct (S4 _ _ _ I) as (e & r & F & G & X). exists e, r. rewrite A, B. split; [auto|]. split; [|exact X]. left. split; [|exact G]. intros (-> & ->). apply N. eauto.
  - intros k' m' r' F. apply B in F as [(_ & F)|(-> & -> & _)]; eauto.
Qed.

(** The event that a piece changes is the one of the running transaction. *)
Lemma open_now n i e : Turns n -> FE n i e -> e_upto e = Open -> e_no e = now n.
Proof. intros T [E F] U. destruct (tu_fits _ T e) as [W|(o & _ & _ & N & _)]; [apply filter_In; split; [exact (nth_error_In _ _ E)|exact F]|congruence|exact N]. Qed.
Lemma piece_fe x u n n' i e : piece x u n n' -> Turns n -> FE n i e -> e_upto e = Open -> exists e1, e_upto e1 = u /\ e_no e1 = e_no e /\ e_text e1 = e_text e ++ x /\ forall i' e', FE n' i' e' <-> (i' <> i /\ FE n i' e') \/ (i' = i /\ e' = e1).
Proof.
  intros P T F U. pose proof (open_now _ _ _ T F U) as Nw. destruct P as [s lf b kp bg at0 tb nx out g w t k ls E Fc n y Hx].
  assert (Fl : FE (N (Some (Obj s true lf true b true kp bg at0 tb)) nx out false g w t k ls (E ++ [OutEv n true y Open]) Fc) (length E) (OutEv n true y Open)).
  { split; [cbn [s_resp]; rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|reflexivity]. }
  pose proof (open_now _ _ _ T Fl eq_refl) as Nl. assert (i = length E) as -> by (apply (place_unique _ _ _ _ _ T F Fl); congruence).
  destruct F as [F _]. destruct Fl as [Fl _]. rewrite Fl in F. injection F as <-. exists (OutEv n true (y ++ x) u). do 3 (split; [reflexivity|]). intros i' e'. unfold FE. cbn [s_resp].
  destruct (Nat.lt_trichotomy i' (length E)) as [L|[->|L]].
  - rewrite !nth_error_app1 by exact L. split; [intros H; left; split; [lia|exact H]|intros [(_ & H)|(-> & _)]; [exact H|lia]].
  - rewrite !nth_error_app2, !Nat.sub_diag by lia. cbn. split; [intros ([= <-] & _); auto|intros [(X & _)|(_ & ->)]; [tauto|auto]].
  - rewrite !nth_error_app2 by lia. destruct (i' - length E) as [|z] eqn:D; [lia|]. split; [intros (H & _); destruct z; discriminate H|intros [(_ & H & _)|(-> & _)]; [destruct z; discriminate H|lia]].
Qed.
Lemma src_step s s' : Turns (p_n s) -> Runs s -> Pstep s s' -> Src (p_n s) (p_cs s) (p_src s) -> Flows (p_n s) (p_cs s) (p_tx s) (p_src s) -> Src (p_n s') (p_cs s') (p_src s') /\ Flows (p_n s') (p_cs s') (p_tx s') (p_src s').
Proof.
  intros T Ru S A B.
  assert (Quiet : forall n' cs' t', p_src s' = p_src s -> p_n s' = n' -> p_cs s' = cs' -> p_tx s' = t' -> (forall i e, FE n' i e <-> FE (p_n s) i e) -> (forall k m r, FR cs' k m r <-> FR (p_cs s) k m r) ->
     (forall x k f c cl, t' = Some x -> t_ph x = TBody k f c cl -> exists y f0, p_tx s = Some y /\ t_ph y = TBody k f0 c cl) -> Src (p_n s') (p_cs s') (p_src s') /\ Flows (p_n s') (p_cs s') (p_tx s') (p_src s')).
  { intros n' cs' t' -> -> -> -> X Y Z. split; [exact (src_quiet _ _ _ _ _ X Y A)|exact (flows_quiet _ _ _ _ _ _ _ X Y Z B)]. }
  assert (Own : forall n' cs', own (p_n s) n' -> p_src s' = p_src s ++ [(length (s_resp (p_n s)), None)] -> p_n s' = n' -> p_cs s' = cs' -> p_tx s' = None -> (forall k m r, FR cs' k m r <-> FR (p_cs s) k m r) -> Src (p_n s') (p_cs s') (p_src s') /\ Flows (p_n s') (p_cs s') (p_tx s') (p_src s')).
  { intros n' cs' O -> -> -> -> Y. destruct (own_at _ _ O) as (x & Q). split; [exact (src_own _ _ _ _ _ _ Q eq_refl eq_refl Y A)|]. intros y k f c cl E. discriminate E. }
  (* a piece on the running response *)
  assert (Piece : forall k f c cl x u n' v r1, p_tx s = Some x -> t_ph x = TBody k f c cl -> nth_error (p_cs s) k = Some v -> piece r1 u (p_n s) n' ->
     exists i m e e1 l r, In (i, Some (k, m)) (p_src s) /\ FE (p_n s) i e /\ e_upto e = Open /\ e_upto e1 = u /\ (forall i' e', FE n' i' e' <-> (i' <> i /\ FE (p_n s) i' e') \/ (i' = i /\ e' = e1)) /\ u_rd v = l ++ [r] /\ m = length l /\ FR (p_cs s) k m r /\ r_end r = None /\ r_fin r = true).
  { intros k f c cl x u n' v r1 Ex Ph Ev Pc. destruct (B _ _ _ _ _ Ex Ph) as (i & m & e & r & I & F & U & ((w & G1 & G2) & G3) & N). rewrite Ev in G1. injection G1 as <-.
    destruct (cr_on _ _ _ (Ru _ _ Ev) _ Ex) as (On1 & _); [rewrite Ex; cbn; rewrite Ph; reflexivity|]. unfold On in On1. rewrite Ph in On1. destruct On1 as (_ & _ & l & r0 & Q & El & En & Fr).
    assert (m = length l). { destruct (Nat.lt_trichotomy m (length l)) as [L|[L|L]]; [|exact L|]; exfalso; rewrite Q in G2. - rewrite nth_error_app1 in G2 by exact L. exact (El _ (nth_error_In _ _ G2) N). - assert (m < length (l ++ [r0])) by (apply nth_error_Some; congruence). rewrite length_app in H. cbn in H. lia. }
    subst m. rewrite Q, nth_error_app2, Nat.sub_diag in G2 by lia. injection G2 as ->. destruct (piece_fe _ _ _ _ _ _ Pc T F U) as (e1 & U1 & _ & _ & X). exists i, (length l), e, e1, l, r. rewrite <- Q. split; [exact I|]. split; [exact F|]. split; [exact U|]. split; [exact U1|]. split; [exact X|]. split; [reflexivity|]. split; [reflexivity|].
    split; [split; [exists v; split; [exact Ev|rewrite Q, nth_error_app2, Nat.sub_diag by lia; reflexivity]|exact Fr]|auto]. }
  destruct S; cbn [p_cs p_n p_tx p_src] in *.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl (side_fe _ _ H) _ _); [tauto|eauto].
  - refine (Own _ _ H eq_refl eq_refl eq_refl eq_refl _). tauto.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ _ _); [tauto|tauto|]. intros y k f c cl [= <-] E. discriminate E.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_new _ _ _) _); [tauto|reflexivity|]. intros y k f c cl [= <-] E. discriminate E.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H _) _); [tauto|reflexivity|]. intros y k0 f c cl [= <-] E. discriminate E.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H0 _) _); [tauto|reflexivity|]. intros y0 k0 f c cl [= <-] E. eauto.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H0 _) _); [tauto|reflexivity|]. eauto.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ _ _); [tauto| |intros y k0 f c cl [= <-] E; discriminate E]. intros k0 m r. refine (iff_trans (fr_snoc cs k u (reads u _ _) (Rd _ _ false _) H eq_refl _ _ _) _). cbn. intuition discriminate.
  - clearbody f. destruct (answer_at _ _ _ _ _ H10) as (z & Q). assert (Y : forall k' m' r', FR (setn k (reads u (uh_len h) (u_rd u ++ [Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u)))])) cs) k' m' r' <-> FR cs k' m' r' \/ (k' = k /\ m' = length (u_rd u) /\ r' = Rd (u_used u) (if over f then Some (u_used u + uh_len h) else None) true (pred (length (u_att u))))).
    { intros k' m' r'. refine (iff_trans (fr_snoc cs k u (reads u _ _) (Rd _ _ true _) H eq_refl _ _ _) _). cbn [r_fin]. tauto. }
    split.
    + refine (src_head _ _ _ _ _ _ _ _ _ Q eq_refl _ _ Y A); [cbn; destruct (over f); cbn; split; congruence|]. intros x0 ((w & F & G) & _). rewrite H in F. injection F as <-. assert (length (u_rd u) < length (u_rd u)) by (apply nth_error_Some; congruence). lia.
    + intros y k0 f0 c0 cl0 [= <-] E. cbn in E. destruct (over f) eqn:O; [discriminate E|]. injection E as <- <- <- <-. do 4 eexists. split; [apply in_or_app; right; left; reflexivity|]. split; [apply (fe_app _ _ _ Q); right; split; [reflexivity|split; reflexivity]|]. split; [reflexivity|]. split; [apply Y; right; repeat split|reflexivity].
  - cbn zeta in H1. destruct (over f') eqn:O.
    + destruct (Piece _ _ _ _ _ _ _ _ _ eq_refl eq_refl H H1) as (i & mm & e & e1 & l & r & I & F & U & U1 & X & Q & -> & G & N & Fr). split; [|intros y0 k0 f0 c0 cl0 [= <-] E; discriminate E].
      refine (src_change _ _ _ _ _ _ _ _ _ _ _ _ I F X G (fr_last _ _ _ _ _ _ _ H Q _ _) _ A); [cbn [reads u_rd]; rewrite Q; apply fin_snoc|exact Fr|]. cbn. rewrite N, U1. split; congruence.
    + destruct H1 as [(_ & ->)|(_ & Pc)].
      * refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H _) _); [tauto|reflexivity|]. intros y0 k0 f0 c0 cl0 [= <-] [= <- <- <- <-]. do 2 eexists. split; reflexivity.
      * destruct (Piece _ _ _ _ _ _ _ _ _ eq_refl eq_refl H Pc) as (i & mm & e & e1 & l & r & I & F & U & U1 & X & Q & -> & G & N & Fr).
        assert (Y : forall k' m' r', FR (setn k (reads u m (u_rd u)) cs) k' m' r' <-> (~ (k' = k /\ m' = length l) /\ FR cs k' m' r') \/ (k' = k /\ m' = length l /\ r' = r)) by (apply (fr_last _ _ u _ _ r); auto).
        split; [refine (src_change _ _ _ _ _ _ _ _ _ _ _ _ I F X G Y _ A); rewrite N, U1; split; congruence|].
        intros y0 k0 f0 c0 cl0 [= <-] [= <- <- <- <-]. exists i, (length l), e1, r. split; [exact I|]. split; [apply X; auto|]. split; [exact U1|]. split; [apply Y; auto|exact N].
  - destruct (Piece _ _ _ _ _ _ _ _ _ eq_refl eq_refl H H1) as (i & mm & e & e1 & l & r & I & F & U & U1 & X & Q & -> & G & N & Fr). split; [|intros y0 k0 f0 c0 cl0 E; discriminate E].
    refine (src_change _ _ _ _ _ _ _ _ _ _ _ _ I F X G (fr_last _ _ _ _ _ _ _ H Q _ _) _ A); [cbn [closed reads u_rd]; rewrite Q; apply fin_snoc|exact Fr|]. cbn. rewrite N, U1. split; congruence.
  - destruct (Piece _ _ _ _ _ _ _ _ _ eq_refl eq_refl H H0) as (i & mm & e & e1 & l & r & I & F & U & U1 & X & Q & -> & G & N & Fr). split; [|intros y0 k0 f0 c0 cl0 E; discriminate E].
    refine (src_change _ _ _ _ _ _ _ _ _ _ _ _ I F X G (fr_last _ _ u (closed u) _ r _ H Q Q Fr) _ A). rewrite N, U1. split; congruence.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ _ _); [tauto|tauto|discriminate].
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H _) _); [tauto|reflexivity|discriminate].
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H _) _); [tauto|reflexivity|discriminate].
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H0 _) _); [tauto|reflexivity|eauto].
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H _) _); [tauto|reflexivity|]. intros y0 k0 f0 c0 cl0 [= <-] E. discriminate E.
  - refine (Own _ _ H0 eq_refl eq_refl eq_refl eq_refl (fr_same _ _ _ _ H _)). reflexivity.
  - refine (Own _ _ H eq_refl eq_refl eq_refl eq_refl _). tauto.
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ _ _); [tauto|tauto|discriminate].
  - refine (Quiet _ _ _ eq_refl eq_refl eq_refl eq_refl _ (fr_same _ _ _ _ H1 _) _); [tauto|reflexivity|eauto].
Qed.
Lemma src_whole n cs sr i k m : Src n cs sr -> In (i, Some (k, m)) sr -> exists e u r, nth_error (s_resp n) i = Some e /\ e_final e = true /\ nth_error cs k = Some u /\ nth_error (u_rd u) m = Some r /\ r_fin r = true /\ (r_end r <> None <-> e_upto e = Whole).
Proof. intros S I. destruct (so_of _ _ _ S _ _ _ I) as (e & r & (A & B) & ((u & U1 & U2) & U3) & W). exists e, u, r. auto 10. Qed.
Theorem px_src s : Prun s -> Src (p_n s) (p_cs s) (p_src s) /\ Flows (p_n s) (p_cs s) (p_tx s) (p_src s).
Proof.
  induction 1 as [|s s' R [A B] S]; [|exact (src_step _ _ (px_turns _ R) (px_runs _ R) S A B)]. split; [|intros x k f c cl E; discriminate E]. split; cbn; try contradiction.
  - constructor.
  - intros [|i] e [E _]; discriminate E.
  - intros [|k] m r ((u & E & _) & _); discriminate E.
Qed.
(** Each final response to the client has one source and only one. *)
Theorem one_source s i e : Prun s -> nth_error (s_resp (p_n s)) i = Some e -> e_final e = true -> exists o, In (i, o) (p_src s) /\ forall o', In (i, o') (p_src s) -> o' = o.
Proof.
  intros R E F. destruct (px_src _ R) as [[S1 S2 _ _ _ _] _]. pose proof (S2 i e (conj E F)) as I. apply in_map_iff in I as ([j o] & <- & I). exists o. split; [exact I|]. intros o' I'. exact (fst_unique _ _ _ _ S1 I' I).
Qed.
(** A response passed on is whole exactly if the server's was read to its end;
    and nginx's own responses are always whole. *)
Theorem source_whole s i k m : Prun s -> In (i, Some (k, m)) (p_src s) -> exists e u r, nth_error (s_resp (p_n s)) i = Some e /\ e_final e = true /\ nth_error (p_cs s) k = Some u /\ nth_error (u_rd u) m = Some r /\ r_fin r = true /\ (r_end r <> None <-> e_upto e = Whole).
Proof. intros R I. destruct (so_of _ _ _ (proj1 (px_src _ R)) _ _ _ I) as (e & r & (E & F) & ((u & Eu & Er) & Fr) & W). exists e, u, r. auto 8. Qed.
Theorem own_whole s i : Prun s -> In (i, None) (p_src s) -> exists e, nth_error (s_resp (p_n s)) i = Some e /\ e_final e = true /\ e_upto e = Whole.
Proof. intros R I. destruct (so_own _ _ _ (proj1 (px_src _ R)) _ I) as (e & (E & F) & W). eauto. Qed.
(** Each final response that was read is passed on, and once. *)
Theorem passed_once s k u m r : Prun s -> nth_error (p_cs s) k = Some u -> nth_error (u_rd u) m = Some r -> r_fin r = true -> exists i, In (i, Some (k, m)) (p_src s) /\ forall i', In (i', Some (k, m)) (p_src s) -> i' = i.
Proof. intros R Eu Er F. pose proof (proj1 (px_src _ R)) as S. destruct (so_rd _ _ _ S k m r (conj (ex_intro _ u (conj Eu Er)) F)) as (i & I). exists i. split; [exact I|]. intros i' I'. exact (so_one _ _ _ S _ _ _ I' I). Qed.
(** Of all attempts for one request, on all connections, at most one has a
    final response. *)
Theorem answered_once s k u m r a k' u' m' r' a' : Prun s ->
  nth_error (p_cs s) k = Some u -> nth_error (u_rd u) m = Some r -> r_fin r = true -> nth_error (u_att u) (r_for r) = Some a ->
  nth_error (p_cs s) k' = Some u' -> nth_error (u_rd u') m' = Some r' -> r_fin r' = true -> nth_error (u_att u') (r_for r') = Some a' ->
  a_no a = a_no a' -> k = k' /\ m = m'.
Proof.
  intros R Eu Er F Ea Eu' Er' F' Ea' Q. destruct (passed_once _ _ _ _ _ R Eu Er F) as (i & I & _). destruct (passed_once _ _ _ _ _ R Eu' Er' F') as (i' & I' & _).
  destruct (iv_src _ _ (px_inv _ _ _ R) _ _ _ I) as (e & v & x & b & E1 & E2 & E3 & E4 & E5). destruct (iv_src _ _ (px_inv _ _ _ R) _ _ _ I') as (e' & v' & x' & b' & E1' & E2' & E3' & E4' & E5').
  destruct (source_whole _ _ _ _ R I) as (e0 & _ & _ & G & Fe & _). destruct (source_whole _ _ _ _ R I') as (e0' & _ & _ & G' & Fe' & _).
  assert (i = i'). { apply (place_unique (p_n s) _ _ e e' (px_turns _ R)); [split; congruence|split; congruence|]. congruence. }
  subst i'. destruct (one_source _ _ _ R E1) as (o & _ & One); [congruence|]. pose proof (One _ I) as O1. pose proof (One _ I') as O2. rewrite <- O2 in O1. injection O1 as -> ->. auto.
Qed.
End PROXY.
