(** * FS-IV, FS65 and FS68: what an HTTP/2 server has been given, and the
      servers that conform

    - [sight2]: [Came b]: these octets have come, whether or not a frame of
      them has been read; [Closed2 clean]: the client's direction is over;
      [Did2 e]: an act of the server, with the octets and the meaning it
      gives them.  What the client has made or written and has not come is
      in none of them, and neither is what came to the client;
    - [view2], [view2_lawful]; [acts_local2]: an act possible after the one
      execution is possible after the other, for reading, too, takes only
      octets that have come;
    - [came_all2]: the octets seen are the first of those the client made;
      [own_seen], [heard_seen]: the events that [FSH2Conf.EndConf] is a
      rule on, and what the server has read on each stream, go by what was
      seen;
    - [end_local], [end_exact]: so conformance of the server is a duty it
      can check by itself, and every conforming connection is one of a
      server that is independent and always conforms.  Independence adds
      nothing to a claim on single connections;
    - [answers_front], [message_exact]: and so with the rules on messages,
      [FSH2Msg.Answers].

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import FSEarly Bytes Spec HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Into FSWindow FSH2Local FSH2Conf FSH2Msg.
From FvHttp Require HFH2Frames HFH2Fields HFH2Message HFHpack.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The state of a run, from its events *)
Definition iapply (e : iev) (s : ist) : ist := match e with
  | ISay who txt _ => Ist (at_end (i_txt s) who (i_txt s who ++ txt)) (i_put s) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s)
  | IWrite who m => Ist (i_txt s) (at_end (i_put s) who (i_put s who + m)) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s)
  | IArrive who m => Ist (i_txt s) (i_put s) (at_end (i_come s) who (i_come s who + m)) (i_took s) (i_says s) (i_hears s) (i_net s)
  | IRead who txt _ _ => Ist (i_txt s) (i_put s) (i_come s) (at_end (i_took s) who (i_took s who + len txt)) (i_says s) (i_hears s) (i_net s)
  | IRefuse who _ => Ist (i_txt s) (i_put s) (i_come s) (i_took s) (i_says s) (at_end (i_hears s) who false) (i_net s)
  | IStop who => Ist (i_txt s) (i_put s) (i_come s) (i_took s) (at_end (i_says s) who false) (i_hears s) (i_net s)
  | IEnd who _ => Ist (i_txt s) (i_put s) (i_come s) (i_took s) (i_says s) (i_hears s) (at_end (i_net s) who false)
  | ILeave who => Ist (i_txt s) (i_put s) (i_come s) (i_took s) (at_end (i_says s) who false) (at_end (i_hears s) who false) (i_net s) end.
Definition state2 (t : list iev) : ist := fold_left (fun s e => iapply e s) t ist0.
Lemma state2_snoc t e : state2 (t ++ [e]) = iapply e (state2 t). Proof. unfold state2. now rewrite fold_left_app. Qed.
Lemma istep_is s e s' : IStep s e s' -> s' = iapply e s. Proof. intros []; reflexivity. Qed.
Theorem irun_is t s : IRun t s -> s = state2 t.
Proof. induction 1 as [|t s e s' R IH S]; [reflexivity|]. rewrite state2_snoc, <- IH. exact (istep_is _ _ _ S). Qed.
Definition runs2 (t : list iev) : Prop := exists s, IRun t s.
Lemma runs2_last t e : runs2 (t ++ [e]) <-> runs2 t /\ IStep (state2 t) e (iapply e (state2 t)).
Proof.
  split.
  - intros (s' & R). apply irun_last in R as (s & R & S). pose proof (irun_is _ _ R). subst s. pose proof (istep_is _ _ _ S). subst s'. split; [eexists; exact R|exact S].
  - intros ((s & R) & S). pose proof (irun_is _ _ R). subst s. eexists. econstructor; eassumption.
Qed.

(** ** What the server sees *)
Inductive sight2 := Came (b : bytes) | Closed2 (clean : bool) | Did2 (e : iev).
Definition act2 (e : iev) : bool := match e with ISay w _ _ | IWrite w _ | IRead w _ _ _ | IRefuse w _ | IStop w | ILeave w => is_end w Server | _ => false end.
Definition sees (s : ist) (e : iev) : list sight2 :=
  if act2 e then [Did2 e] else match e with
  | IArrive Client m => [Came (firstn m (skipn (i_come s Client) (i_txt s Client)))]
  | IEnd Server clean => [Closed2 clean]
  | _ => [] end.
Fixpoint seen_from (s : ist) (t : list iev) : list sight2 := match t with [] => [] | e :: t => sees s e ++ seen_from (iapply e s) t end.
Definition seen2 (t : list iev) : list sight2 := seen_from ist0 t.
Lemma seen2_snoc t e : seen2 (t ++ [e]) = seen2 t ++ sees (state2 t) e.
Proof.
  unfold seen2, state2. generalize ist0. induction t as [|x t IH]; intros s; [cbn; now rewrite app_nil_r|]. cbn [app seen_from fold_left]. rewrite IH, app_assoc. reflexivity.
Qed.
Definition mine2 (a : sight2) : bool := match a with Did2 _ => true | _ => false end.
Definition view2 : FSEarly.view := View iev sight2 runs2 act2 seen2 Did2 mine2.
Theorem view2_lawful : Lawful view2.
Proof.
  constructor; cbn [view2 v_run v_act v_seen v_did v_mine].
  - exists ist0. constructor.
  - intros a b (s & R). exact (irun_prefix _ _ _ R).
  - reflexivity.
  - intros h e _ A. rewrite seen2_snoc. unfold sees. now rewrite A.
  - intros h e _ A. rewrite seen2_snoc. unfold sees. rewrite A. destruct e as [w tx x|w m|[] m|w tx x k|w y|w|[] c|w]; try (left; apply app_nil_r); right; eexists; split; reflexivity.
  - reflexivity.
Qed.

(** ** What that settles *)
Definition came2 (v : list sight2) : bytes := flat_map (fun a => match a with Came b => b | _ => [] end) v.
Definition did2 (v : list sight2) : list iev := flat_map (fun a => match a with Did2 e => [e] | _ => [] end) v.
Definition shut2 (v : list sight2) : bool := existsb (fun a => match a with Closed2 _ => true | _ => false end) v.
Lemma came2_app a b : came2 (a ++ b) = came2 a ++ came2 b. Proof. apply flat_map_app. Qed.
Lemma did2_app a b : did2 (a ++ b) = did2 a ++ did2 b. Proof. apply flat_map_app. Qed.
Theorem acts_seen t : did2 (seen2 t) = filter act2 t.
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite seen2_snoc, did2_app, IH, filter_app. f_equal. cbn [filter]. unfold sees. destruct (act2 e) eqn:A; [reflexivity|]. destruct e as [w tx x|w m|[] m|w tx x k|w y|w|[] c|w]; reflexivity.
Qed.
Record Mine (t t' : list iev) : Prop := {
  mi_txt : i_txt (state2 t) Server = i_txt (state2 t') Server; mi_put : i_put (state2 t) Server = i_put (state2 t') Server; mi_took : i_took (state2 t) Server = i_took (state2 t') Server;
  mi_says : i_says (state2 t) Server = i_says (state2 t') Server; mi_hears : i_hears (state2 t) Server = i_hears (state2 t') Server }.
Definition mine_of (s : ist) := (i_txt s Server, i_put s Server, i_took s Server, i_says s Server, i_hears s Server).
Definition iacts (l : list iev) : ist := fold_left (fun s e => iapply e s) l ist0.
Lemma mine_step e s s' : mine_of s = mine_of s' -> mine_of (iapply e s) = mine_of (iapply e s').
Proof. unfold mine_of. intros E. injection E as E1 E2 E3 E4 E5. destruct e as [[] ? ?|[] ?|[] ?|[] ? ? ?|[] ?|[]|[] ?|[]]; cbn; now rewrite ?E1, ?E2, ?E3, ?E4, ?E5. Qed.
Lemma mine_other e s : act2 e = false -> mine_of (iapply e s) = mine_of s.
Proof. destruct e as [[] ? ?|[] ?|[] ?|[] ? ? ?|[] ?|[]|[] ?|[]]; cbn; intros A; try discriminate A; reflexivity. Qed.
Lemma mine_acts t : mine_of (state2 t) = mine_of (iacts (filter act2 t)).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite state2_snoc, filter_app. cbn [filter]. destruct (act2 e) eqn:A; [|rewrite app_nil_r, (mine_other _ _ A); exact IH]. unfold iacts. rewrite fold_left_app. cbn [fold_left]. apply mine_step. exact IH.
Qed.
Lemma runs2_ca t who : runs2 t -> Carried t (state2 t) who.
Proof. intros (s & R). pose proof (irun_is _ _ R) as E. subst s. exact (carried_there _ _ R who). Qed.
Theorem came_all2 t : runs2 t -> came2 (seen2 t) = firstn (i_come (state2 t) Client) (i_txt (state2 t) Client) /\ len (came2 (seen2 t)) = i_come (state2 t) Client.
Proof.
  intros R. assert (Le : i_come (state2 t) Client <= len (i_txt (state2 t) Client)) by (pose proof (ca_le _ _ _ (runs2_ca t Client R)); lia).
  enough (E : came2 (seen2 t) = firstn (i_come (state2 t) Client) (i_txt (state2 t) Client)) by (split; [exact E|rewrite E, length_firstn; lia]). clear Le.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. apply runs2_last in R as (R & S). specialize (IH R). assert (Le : i_come (state2 t) Client <= len (i_txt (state2 t) Client)) by (pose proof (ca_le _ _ _ (runs2_ca t Client R)); lia).
  rewrite seen2_snoc, came2_app, IH, state2_snoc. destruct e as [[] ? ?|[] ?|[] m|[] ? ? ?|[] ?|[]|[] ?|[]]; cbn; rewrite ?app_nil_r; try reflexivity.
  - rewrite firstn_app. replace (i_come (state2 t) Client - len (i_txt (state2 t) Client)) with 0 by lia. cbn. now rewrite app_nil_r.
  - set (x := i_txt (state2 t) Client) in *. set (n := i_come (state2 t) Client) in *. clearbody x n. rewrite <- (firstn_skipn n x) at 3. rewrite firstn_app, firstn_firstn, length_firstn. replace (Nat.min (n + m) n) with n by lia. f_equal. f_equal. lia.
Qed.
Lemma net_seen t : i_net (state2 t) Server = negb (shut2 (seen2 t)).
Proof.
  induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite state2_snoc, seen2_snoc. unfold shut2 in *. rewrite existsb_app, negb_orb, <- IH. destruct e as [[] ? ?|[] ?|[] ?|[] ? ? ?|[] ?|[]|[] ?|[]]; cbn; rewrite ?andb_true_r, ?andb_false_r; reflexivity.
Qed.
Theorem acts_local2 h1 h2 e : runs2 (h1 ++ [e]) -> runs2 h2 -> seen2 h1 = seen2 h2 -> act2 e = true -> runs2 (h2 ++ [e]).
Proof.
  intros R1 R2 E A. apply runs2_last. split; [exact R2|]. apply runs2_last in R1 as (R1 & S).
  assert (M : mine_of (state2 h1) = mine_of (state2 h2)) by (rewrite (mine_acts h1), (mine_acts h2), <- (acts_seen h1), <- (acts_seen h2), E; reflexivity). unfold mine_of in M. injection M as M1 M2 M3 M4 M5.
  destruct (came_all2 _ R1) as [C1 L1], (came_all2 _ R2) as [C2 L2]. rewrite E in C1, L1.
  destruct e as [w tx x|w m|w m|w tx x k|w y|w|w c|w]; cbn in A; try discriminate A; apply is_end_eq in A; subst w; inversion S; subst; constructor; try congruence.
  - change (other Server) with Client in *. rewrite <- M3, <- L2, L1. assumption.
  - change (other Server) with Client in *. rewrite <- M3. match goal with Q : firstn _ _ = tx, K : _ <= _ |- _ => rename Q into Qt; rename K into Kt end. rewrite <- Qt at 2.
    assert (Cut : forall (x : bytes) a n m, a + n <= m -> firstn n (skipn a x) = firstn n (skipn a (firstn m x))).
    { clear. intros x a n m K. rewrite skipn_firstn_comm, firstn_firstn. f_equal. lia. }
    rewrite (Cut (i_txt (state2 h2) Client) _ _ (i_come (state2 h2) Client)) by (rewrite <- L2, L1; exact Kt). rewrite (Cut (i_txt (state2 h1) Client) _ _ (i_come (state2 h1) Client)) by exact Kt. now rewrite <- C1, <- C2.
Qed.
Corollary act_open2 B : Serving view2 B -> Independent view2 B -> forall h1 h2 e, B h1 -> B h2 -> seen2 h1 = seen2 h2 -> act2 e = true -> (B (h1 ++ [e]) <-> B (h2 ++ [e])).
Proof.
  intros Sv I h1 h2 e H1 H2 E A. split; intros H; [apply (I h1 h2 e e)|apply (I h2 h1 e e)]; auto.
  - exact (acts_local2 _ _ _ (sv_runs _ _ Sv _ H) (sv_runs _ _ Sv _ H2) E A).
  - exact (acts_local2 _ _ _ (sv_runs _ _ Sv _ H) (sv_runs _ _ Sv _ H1) (eq_sym E) A).
Qed.

(** ** Conformance goes by what is seen *)
Lemma by_act e : by_ Server e = true -> act2 e = true. Proof. destruct e; cbn; auto; discriminate. Qed.
Theorem own_seen t : own Server t = filter (by_ Server) (did2 (seen2 t)).
Proof.
  rewrite acts_seen. unfold own. induction t as [|e t IH]; [reflexivity|]. cbn [filter]. destruct (by_ Server e) eqn:B.
  - rewrite (by_act _ B). cbn [filter]. now rewrite B, IH.
  - destruct (act2 e); cbn [filter]; rewrite ?B; exact IH.
Qed.
Corollary heard_seen t t' i : seen2 t = seen2 t' -> heard_on Server i t = heard_on Server i t'.
Proof. intros E. now rewrite <- (heard_own Server i t), <- (heard_own Server i t'), !own_seen, E. Qed.
Lemma own_still t e : act2 e = false -> own Server (t ++ [e]) = own Server t.
Proof. intros A. apply own_silent. destruct (by_ Server e) eqn:B; [|reflexivity]. rewrite (by_act _ B) in A. discriminate A. Qed.

(** *** A duty on the server's own events *)
Section Own_duty.
Variable P : list iev -> Prop.
Hypothesis front : forall a b, P (own Server (a ++ b)) -> P (own Server a).
Definition of_own (t : list iev) : Prop := P (own Server t).
Lemma own_local : Local_duty view2 of_own. Proof. intros h h' _ _ E H. cbn in E. unfold of_own in *. rewrite own_seen, E, <- own_seen. exact H. Qed.
Lemma own_stable : Stable view2 of_own.
Proof. apply (local_stable view2 view2_lawful); [exact own_local|]. intros h e _ A H. unfold of_own in *. now rewrite own_still. Qed.
Theorem own_always t : runs2 t -> (Always view2 (Shadow view2 of_own) t <-> of_own t).
Proof.
  intros R. split.
  - intros A. exact (A t [] (eq_sym (app_nil_r t)) t R eq_refl).
  - intros H a b E. rewrite E in H, R. apply (shadow_local view2 of_own a own_local (lw_front _ view2_lawful _ _ R)). exact (front _ _ H).
Qed.
Theorem own_exact (Q : list iev -> Prop) : ((forall B, Good view2 of_own B -> forall t, B t -> Q t) <-> forall t, runs2 t -> of_own t -> Q t) /\
  ((forall B, Good view2 of_own B -> One_way view2 B -> forall t, B t -> Q t) <-> forall t, runs2 t -> of_own t -> Q t).
Proof.
  destruct (over_exact view2 view2_lawful of_own Q own_stable) as [O1 O2]. assert (S : (forall h, v_run view2 h -> Always view2 (Shadow view2 of_own) h -> Q h) <-> forall t, runs2 t -> of_own t -> Q t).
  { split; intros H t R D; apply (H t R), (own_always t R), D. }
  split; rewrite <- S; assumption.
Qed.
End Own_duty.

(** *** The server's part of conformance *)
Lemma end_own_front v r pol limit a b : EndConf v r pol limit Server (own Server (a ++ b)) -> EndConf v r pol limit Server (own Server a).
Proof. rewrite own_app. apply end_front. Qed.
Definition Kept2 v r pol limit (B : list iev -> Prop) : Prop := Good view2 (fun t => EndConf v r pol limit Server (own Server t)) B.
Theorem end_exact v r pol limit (P : list iev -> Prop) :
  let K := Kept2 (v Server) (r Server) (pol Server) (limit Server) in let C t := EndConf (v Client) (r Client) (pol Client) (limit Client) Client (own Client t) in
  ((forall B, K B -> forall t, B t -> C t -> P t) <-> forall t, Conf v r pol limit t -> P t) /\ ((forall B, K B -> One_way view2 B -> forall t, B t -> C t -> P t) <-> forall t, Conf v r pol limit t -> P t).
Proof.
  intros K C. destruct (own_exact _ (end_own_front (v Server) (r Server) (pol Server) (limit Server)) (fun t => C t -> P t)) as [O1 O2].
  assert (S : (forall t, runs2 t -> of_own (EndConf (v Server) (r Server) (pol Server) (limit Server) Server) t -> C t -> P t) <-> forall t, Conf v r pol limit t -> P t).
  { split; [intros H t (R & E); exact (H t R (E Server) (E Client))|intros H t R E1 E2; apply H; split; [exact R|intros []; assumption]]. }
  split; rewrite <- S; assumption.
Qed.
Corollary conf_served2 v r pol limit t : Conf v r pol limit t -> exists B, Kept2 (v Server) (r Server) (pol Server) (limit Server) B /\ One_way view2 B /\ B t.
Proof.
  intros (R & E). refine (served view2 view2_lawful _ t _ R _); [exact (own_stable (EndConf (v Server) (r Server) (pol Server) (limit Server) Server))|].
  apply (own_always (EndConf (v Server) (r Server) (pol Server) (limit Server) Server) (end_own_front _ _ _ _) t R). exact (E Server).
Qed.

(** ** With the rules on messages *)
Definition Ended (st : state) : Prop := st = HalfLocal \/ st = Closed.
Lemma ended_stays who p i x q j : Speaks who p i x q -> who = Server -> Ended (view (p_book p) j) -> Ended (view (p_book q) j) /\ on_ j (Some (i, x)) = [].
Proof.
  intros S -> E. destruct S as [t (op & Op & A & _) _|g _ ->]; [|split; [exact E|reflexivity]]. cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N].
  - rewrite write_here. destruct E as [E|E]; rewrite E in A; destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; try discriminate A. injection A as <-. split; [now right|reflexivity].
  - split; [|exact (on_other _ _ _ N)]. destruct (written_other (p_book p) i t j N) as [-> | ->]; [exact E|now right].
Qed.
Lemma ended_learns p i x kept q j : Learns Server p i x kept q -> Ended (view (p_book p) j) -> Ended (view (p_book q) j).
Proof.
  intros L E. destruct L as [t (op & Op & A & _)| |]; [|exact E|exact E]. cbn [moved p_book]. destruct (Nat.eq_dec j i) as [->|N].
  - rewrite write_here. destruct E as [E|E]; rewrite E in A; destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in Op; try discriminate Op; injection Op as <-; cbn in A; try discriminate A; injection A as <-; try destruct f; cbn; unfold Ended; auto.
  - destruct (written_other (p_book p) i t j N) as [-> | ->]; [exact E|now right].
Qed.
Lemma finished_app a b : finished (a ++ b) = finished a || finished b. Proof. apply existsb_app. Qed.
Lemma says_end p i x q j : Speaks Server p i x q -> finished (on_ j (Some (i, x))) = true -> Ended (view (p_book q) j).
Proof.
  intros S F. destruct (Nat.eq_dec j i) as [->|N]; [|rewrite (on_other _ _ _ N) in F; discriminate F]. destruct S as [t (op & Op & A & _) _|g _ ->]; [|discriminate F]. cbn [moved p_book]. rewrite write_here.
  destruct x as [[[f|pr] fs|f d z|]| |g]; cbn in F; try discriminate F; rewrite Nat.eqb_refl in F; cbn in F; rewrite orb_false_r in F; subst f; cbn in Op; injection Op as <-; destruct (view (p_book p) i); cbn in A; try discriminate A; injection A as <-; unfold Ended; cbn; auto.
Qed.
(** A response that is finished stays as it is. *)
Theorem ended_there pol limit t l : Behaves pol limit Server t l -> forall j, finished (said_on Server j t) = true -> Ended (view (p_book (l_peer l)) j).
Proof.
  induction 1 as [|t l pc k c x q B IH F Sz U Sp|t l pc k c x kept q B IH F Sz U Le|t l B IH|t l B IH|t l e B IH N]; intros j Fi.
  - discriminate Fi.
  - rewrite said_on_app, finished_app in Fi. cbn [l_peer]. destruct Sp as [_ Sp]. assert (Q : said_on Server j [ISay Server (pc_text pc) x] = on_ j x) by (cbn; apply app_nil_r). rewrite Q in Fi. destruct x as [[i y]|]; [|subst q; cbn in Fi; rewrite orb_false_r in Fi; exact (IH j Fi)].
    apply orb_true_iff in Fi as [Fi|Fi]; [exact (proj1 (ended_stays _ _ _ _ _ _ Sp eq_refl (IH j Fi)))|exact (says_end _ _ _ _ _ Sp Fi)].
  - rewrite said_on_app in Fi. change (said_on Server j [IRead Server (pc_text pc) x kept]) with (@nil HFH2Frames.event) in Fi. rewrite app_nil_r in Fi. cbn [l_peer]. destruct Le as [_ Le]. destruct x as [[i y]|]; [exact (ended_learns _ _ _ _ _ _ Le (IH j Fi))|destruct Le as [-> _]; exact (IH j Fi)].
  - rewrite said_on_app in Fi. cbn in Fi. rewrite app_nil_r in Fi. exact (IH j Fi).
  - rewrite said_on_app in Fi. cbn in Fi. rewrite app_nil_r in Fi. exact (IH j Fi).
  - rewrite said_on_app in Fi. replace (said_on Server j [e]) with (@nil HFH2Frames.event) in Fi; [rewrite app_nil_r in Fi; exact (IH j Fi)|]. destruct e as [w tx x| | | | | | |]; try reflexivity. cbn in N |- *. now rewrite N.
Qed.
Theorem finished_same pol limit a b l j : Behaves pol limit Server (a ++ b) l -> finished (said_on Server j a) = true -> said_on Server j (a ++ b) = said_on Server j a.
Proof.
  revert l. induction b as [|e b IH] using rev_ind; intros l B F; [now rewrite app_nil_r|]. rewrite app_assoc in *. apply behaves_last in B as (l0 & B & D). pose proof (IH _ B F) as E. rewrite said_on_app, E.
  replace (said_on Server j [e]) with (@nil HFH2Frames.event); [apply app_nil_r|]. symmetry. destruct e as [w tx x| | | | | | |]; try reflexivity. cbn. cbn [Did] in D. destruct (is_end w Server) eqn:W; [|reflexivity]. cbn. rewrite app_nil_r.
  destruct D as (pc & k & c & q & _ & _ & _ & _ & [_ Sp] & _). destruct x as [[i y]|]; [|reflexivity]. exact (proj2 (ended_stays _ _ _ _ _ j Sp eq_refl (ended_there _ _ _ _ B j ltac:(now rewrite E)))).
Qed.
(** The method is that of the header section, which is read by then. *)
Theorem answers_front c pol limit a b l : Behaves pol limit Server (a ++ b) l -> Answers c (a ++ b) -> Answers c a.
Proof.
  intros B A j m F M N. destruct (A j m) as (st & fs & R); [now rewrite (finished_same _ _ _ _ _ j B F)|rewrite heard_on_app; now apply method_more|exact N|]. exists st, fs. rewrite (finished_same _ _ _ _ _ j B F) in R. exact R.
Qed.
Definition MessageEnd c v r pol limit (l : list iev) : Prop := EndConf v r pol limit Server l /\ Answers c l.
Lemma message_front c v r pol limit a b : MessageEnd c v r pol limit (own Server (a ++ b)) -> MessageEnd c v r pol limit (own Server a).
Proof. intros (E & A). split; [exact (end_own_front _ _ _ _ _ _ E)|]. destruct E as ((l & B) & _). rewrite own_app in *. exact (answers_front _ _ _ _ _ _ B A). Qed.
Definition KeptM c v r pol limit (B : list iev -> Prop) : Prop := Good view2 (fun t => MessageEnd c v r pol limit (own Server t)) B.
Theorem message_exact c v r pol limit (P : list iev -> Prop) :
  let K := KeptM c (v Server) (r Server) (pol Server) (limit Server) in let C t := EndConf (v Client) (r Client) (pol Client) (limit Client) Client (own Client t) /\ Asks c t in
  ((forall B, K B -> forall t, B t -> C t -> P t) <-> forall t, Conf v r pol limit t -> Asks c t -> Answers c t -> P t) /\
  ((forall B, K B -> One_way view2 B -> forall t, B t -> C t -> P t) <-> forall t, Conf v r pol limit t -> Asks c t -> Answers c t -> P t).
Proof.
  intros K C. destruct (own_exact _ (message_front c (v Server) (r Server) (pol Server) (limit Server)) (fun t => C t -> P t)) as [O1 O2].
  assert (S : (forall t, runs2 t -> of_own (MessageEnd c (v Server) (r Server) (pol Server) (limit Server)) t -> C t -> P t) <-> forall t, Conf v r pol limit t -> Asks c t -> Answers c t -> P t).
  { split; [intros H t (R & E) As An; exact (H t R (conj (E Server) (proj2 (answers_own c t) An)) (conj (E Client) As))|intros H t R (E1 & An) (E2 & As); apply H; [split; [exact R|intros []; assumption]|exact As|exact (proj1 (answers_own c t) An)]]. }
  split; rewrite <- S; assumption.
Qed.
