(** * HF-X-IX, HFX84 (file HFXBackH1): HTTP/1.1 upstream is one case

    [h1_back] is a connection of [HFXRun] as a [HFXBack.back]: a request is
    placed by its first octet, and what may be taken in hand is what
    [HFXProxy.PickOk] allows, a response read whole or the one that is being
    read.  The executions of [HFXProxy] are those of [HFXBack] over it:

    - [into_b], [out_of_b]: an execution of either is one of the other,
      event for event and through the same states, for the same
      intermediary; [there_and_back], [back_and_there]: the two translations
      undo each other, so neither has an execution that the other lacks;
    - [same_records], [same_wires]: requests in hand, responses in hand,
      requests sent, responses given, and what happened on each connection
      are the same;
    - [h1_once]: no two requests of a connection begin at one octet.

    So what is proved of [PRun] stands as it is, and holds of [BRun] with
    HTTP/1.1 upstream. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFGiven HFSeq HFServerRead HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXBack.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The instance
    The number of the request that the response was read for, where its first
    octet stands, that request, and what was read. *)
Record rsp1 := Rsp1 { r1_for : nat; r1_at : nat; r1_req : request; r1_view : rview }.
Definition shows1 (past : list xev) (b : cconn * sconn) (r : rsp1) : Prop :=
  nth_error (c_sent (fst b)) (r1_for r) = Some (r1_req r) /\
  match r1_view r with
  | Read n x => exists e fin, nth_error (reads_in past) n = Some (mkReading (r1_for r) x (r1_at r) e fin)
  | Arriving hd => reads (fst b) /\ c_wait (fst b) <> [] /\ r1_for r = c_owner (fst b) /\ r1_at r = kpos (fst b) /\ RspPart (req_method (r1_req r)) (c_in (fst b)) hd []
  end.
Definition h1_back (cu : ccfg) (su : scfg) : back :=
  mkBack (cconn * sconn) xev qinst rsp1 nat jfresh (XStep cu su) (fun _ e => hd_error (ev_begun e)) qi_at shows1 r1_at.

(** ** No two requests begin at one octet *)
Lemma qinsts_after : forall qs us i a x, length qs = length us -> In x (qinsts i a qs us) -> a <= qi_at x.
Proof.
  induction qs as [|q qs IH]; intros [|u us] i a x L I; try discriminate L; cbn [qinsts] in I; [destruct I|]. destruct I as [<-|I]; [reflexivity|].
  pose proof (IH _ _ _ _ (eq_add_S _ _ L) I). lia.
Qed.
Lemma qinsts_once : forall qs us i a, length qs = length us -> Forall (fun u => u <> []) us -> NoDup (map qi_at (qinsts i a qs us)).
Proof.
  induction qs as [|q qs IH]; intros [|u us] i a L N; try constructor; try discriminate L; inversion N; subst; cbn in L.
  - intros I. apply in_map_iff in I as (x & E & I). pose proof (qinsts_after _ _ _ _ _ (eq_add_S _ _ L) I) as Le. cbn [qi_at] in E. destruct u; [congruence|cbn [length] in Le; lia].
  - apply IH; [exact (eq_add_S _ _ L)|assumption].
Qed.
Section H1.
Variables (cu : ccfg) (su : scfg).
Local Abbreviation B := (h1_back cu su).
Lemma conn_h1 l b : BConn B l b -> XRun cu su l b.
Proof. induction 1 as [|l s e s' _ IH S]; [constructor|exact (XR_step _ _ _ _ _ _ IH S)]. Qed.
Lemma asks_h1 l : asks_of B l = begun l.
Proof.
  induction l as [|e l IH] using rev_ind; [reflexivity|]. rewrite asks_snoc, IH. unfold begun. rewrite flat_map_app. f_equal. cbn [flat_map]. rewrite app_nil_r. destruct e; reflexivity.
Qed.
Theorem h1_once : Once B.
Proof.
  intros l [k s] C. rewrite asks_h1. destruct (begun_sent _ _ _ _ _ (conn_h1 _ _ C)) as (us & L & -> & _ & W). apply qinsts_once; [exact L|].
  clear - W. induction W as [|q u qs us (cl & N & _) _ IH]; constructor; auto.
Qed.

(** ** The same executions *)
Variable F : front.
Definition taken1 (h : hand) : taken B := @Taken B (h_conn h) (Rsp1 (h_for h) (h_at h) (h_req h) (h_view h)).
Definition hand1 (h : taken B) : hand := mkHand (tk_conn h) (r1_for (tk_rs h)) (r1_at (tk_rs h)) (r1_req (tk_rs h)) (r1_view (tk_rs h)).
Lemma hand_taken h : hand1 (taken1 h) = h.
Proof. destruct h. reflexivity. Qed.
Lemma taken_hand h : taken1 (hand1 h) = h.
Proof. destruct h as [c [i a q v]]. reflexivity. Qed.
Definition ev1 (e : pev F) : bev F B :=
  match e with
  | PDown e => BDown e | PGive e srcs => BGive e srcs | POpen => BOpen | PUp c e => @BUp F B c e
  | PSend c e src => match ev_begun e with x :: _ => @BSend F B c e x src | [] => @BUp F B c e end
  | PHold i v => BHold i v | PPick h => BPick (taken1 h) end.
Definition ev0 (e : bev F B) : pev F :=
  match e with
  | BDown e => PDown e | BGive e srcs => PGive e srcs | BOpen => POpen | BUp c e => PUp c e | BSend c e _ src => PSend c e src
  | BHold i v => PHold i v | BPick h => PPick (hand1 h) end.
Definition st1 (s : pst F) : bst F B := @mkBst F B (p_dn s) (p_up s).
Definition st0 (s : bst F B) : pst F := mkPst (r_dn s) (r_up s).
Variable G : program F.
Definition plan1 : plan F B := mkPlan F B (fun v x => g_send G v (qi_req x)) (fun x => g_ask G (qi_req x)) (fun h => g_pass G (hand1 h)) (fun h => g_instead G (hand1 h)) (g_own G).

Lemma ups_ev0 c t : up_ev c (map ev0 t) = ups_b c t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold up_ev, ups_b in *. cbn [map flat_map]. rewrite IH. destruct e; reflexivity. Qed.
Lemma holds_ev0 t : holds (map ev0 t) = holds_b t.
Proof. induction t as [|e t IH]; [reflexivity|]. unfold holds, holds_b in *. cbn [map flat_map]. rewrite IH. destruct e; reflexivity. Qed.
Lemma picks_ev0 t : picks (map ev0 t) = map hand1 (picks_b t).
Proof. induction t as [|e t IH]; [reflexivity|]. unfold picks, picks_b in *. cbn [map flat_map]. rewrite map_app, IH. destruct e; reflexivity. Qed.
Lemma take_same t ups h : PickOk (map ev0 t) ups (hand1 h) <-> TakeOk t ups h.
Proof.
  destruct h as [c [i a q v]]. unfold PickOk, TakeOk. cbn [hand1 h_conn h_for h_at h_req h_view tk_conn tk_rs r1_for r1_at r1_req r1_view b_shows h1_back shows1]. rewrite ups_ev0. unfold shows1. cbn [r1_for r1_at r1_req r1_view]. split.
  - intros (k & s & N & Q). exists (k, s). exact (conj N Q).
  - intros ([k s] & N & Q). exists k, s. exact (conj N Q).
Qed.
Lemma sent_same t src x : MadeOf G (map ev0 t) src (qi_req x) <-> SentFor plan1 t src x.
Proof. destruct src as [k|]; [|reflexivity]. unfold MadeOf, SentFor. rewrite holds_ev0. reflexivity. Qed.
Lemma given_same t x src : GivenOf G (map ev0 t) x src <-> GivenFrom plan1 t x src.
Proof.
  destruct src as [|k|k]; [reflexivity|..]; unfold GivenOf, GivenFrom; rewrite picks_ev0, nth_error_map; (split; [intros (h & N & Q); destruct (nth_error (picks_b t) k) as [h'|]; [|discriminate N]; injection N as <-; eauto|intros (h & -> & Q); exists (hand1 h); auto]).
Qed.
Lemma given_all t l srcs : Forall2 (GivenOf G (map ev0 t)) l srcs <-> Forall2 (GivenFrom plan1 t) l srcs.
Proof. split; induction 1; constructor; auto; apply given_same; assumption. Qed.

Lemma step_out t s e s' : BStep plan1 t s e s' -> PStep G cu su (map ev0 t) (st0 s) (ev0 e) (st0 s') /\ ev1 (ev0 e) = e.
Proof.
  intros S. destruct S as [d ups e d' S P|d ups e d' srcs S P A|d ups|d l b e b' m S A|d l b e b' m a src S A M|d ups i v S|d ups h S]; cbn [ev0 ev1 st0 r_dn r_up].
  - split; [constructor; assumption|reflexivity].
  - split; [constructor; [assumption..|apply given_all; exact A]|reflexivity].
  - split; [constructor|reflexivity].
  - cbn in A. split; [constructor; [exact S|destruct (ev_begun e); [reflexivity|discriminate A]]|reflexivity].
  - cbn in A. destruct (ev_begun e) as [|x l0] eqn:E; [discriminate A|]. injection A as ->. pose proof (begun_one _ _ _ E). subst l0. split; [econstructor; [exact S|exact E|apply sent_same; exact M]|reflexivity].
  - split; [constructor; exact S|reflexivity].
  - split; [constructor; apply take_same; exact S|rewrite taken_hand; reflexivity].
Qed.
Lemma step_in t s e s' : PStep G cu su (map ev0 t) s e s' -> BStep plan1 t (st1 s) (ev1 e) (st1 s') /\ ev0 (ev1 e) = e.
Proof.
  intros S. destruct S as [d ups e d' S P|d ups e d' srcs S P A|d ups|d l b e b' m S A|d l b e b' m a src S A M|d ups i v S|d ups h S]; cbn [ev0 ev1 st1 p_dn p_up].
  - split; [constructor; assumption|reflexivity].
  - split; [constructor; [assumption..|apply given_all; exact A]|reflexivity].
  - split; [apply (BS_open F B)|reflexivity].
  - split; [apply (BS_up F B); [exact S|cbn; rewrite A; reflexivity]|reflexivity].
  - rewrite A. split; [apply (BS_send F B); [exact S|cbn; rewrite A; reflexivity|apply sent_same; exact M]|reflexivity].
  - split; [constructor; exact S|reflexivity].
  - split; [constructor; apply take_same; rewrite hand_taken; exact S|rewrite hand_taken; reflexivity].
Qed.
Theorem out_of_b d0 t s : BRun plan1 d0 t s -> PRun G cu su d0 (map ev0 t) (st0 s).
Proof. induction 1 as [|t s e s' _ IH S]; [constructor|]. rewrite map_app. exact (PR_step _ _ _ _ _ _ _ _ _ IH (proj1 (step_out _ _ _ _ S))). Qed.
Theorem back_and_there d0 t s : BRun plan1 d0 t s -> map ev1 (map ev0 t) = t.
Proof. induction 1 as [|t s e s' _ IH S]; [reflexivity|]. rewrite !map_app, IH. cbn [map]. rewrite (proj2 (step_out _ _ _ _ S)). reflexivity. Qed.
Theorem there_and_back d0 t s : PRun G cu su d0 t s -> map ev0 (map ev1 t) = t.
Proof. induction 1 as [|t s e s' _ IH S]; [reflexivity|]. rewrite !map_app, IH. cbn [map]. rewrite <- IH in S. rewrite (proj2 (step_in _ _ _ _ S)). reflexivity. Qed.
Theorem into_b d0 t s : PRun G cu su d0 t s -> BRun plan1 d0 (map ev1 t) (st1 s).
Proof.
  induction 1 as [|t s e s' R IH S]; [constructor|]. rewrite map_app. refine (BR_step _ _ _ _ _ _ _ _ IH _). rewrite <- (there_and_back _ _ _ R) in S. exact (proj1 (step_in _ _ _ _ S)).
Qed.

(** The records are the same. *)
Theorem same_wires d0 t s : PRun G cu su d0 t s -> downs_b (map ev1 t) = down_ev t /\ forall c, ups_b c (map ev1 t) = up_ev c t.
Proof.
  intros R. split; [|intros c; rewrite <- (ups_ev0 c (map ev1 t)), (there_and_back _ _ _ R); reflexivity].
  clear R. induction t as [|e t IH]; [reflexivity|]. unfold downs_b, down_ev in *. cbn [map flat_map]. rewrite IH. destruct e as [| | | |c e src| |]; try reflexivity. cbn [ev1]. destruct (ev_begun e); reflexivity.
Qed.
Theorem same_records d0 t s : PRun G cu su d0 t s ->
  holds_b (map ev1 t) = holds t /\ picks_b (map ev1 t) = map taken1 (picks t) /\ gives_b (map ev1 t) = gives t /\ map (fun x : sent B => mkSending (sn_conn x) (sn_ask x) (sn_src x)) (sends_b (map ev1 t)) = sends t.
Proof.
  intros R. split; [rewrite <- holds_ev0, (there_and_back _ _ _ R); reflexivity|]. split.
  { rewrite <- (there_and_back _ _ _ R) at 2. rewrite picks_ev0, map_map. rewrite <- map_id at 1. apply map_ext. intros h. symmetry. apply taken_hand. }
  split.
  - clear R. induction t as [|e t IH]; [reflexivity|]. unfold gives_b, gives in *. cbn [map flat_map]. rewrite IH. destruct e as [| | | |c e src| |]; try reflexivity. cbn [ev1]. destruct (ev_begun e); reflexivity.
  - induction R as [|t s e s' R IH S]; [reflexivity|]. unfold sends_b, sends in *. rewrite map_app, !flat_map_app, map_app, IH. f_equal. destruct S as [| | | |d l b e b' m x src _ E _| |]; try reflexivity. cbn [map ev1 flat_map]. rewrite E. reflexivity.
Qed.
End H1.
