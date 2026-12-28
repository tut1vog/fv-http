(** * HF-X-III, HFX23 and HFX24 (file HXRtAbort): the round trip that is cut
      short, as an execution of an intermediary

    [RTAbort.Run] is the round trip with streams reset and the upstream
    connection closed.  Its record is in two lists, of events and of
    notes, and some of its moves are in neither.  Here each of them has a
    history of [HFXFate.LRun]: the connections' own events, what the
    gateway does between them, and what it gives up.

    The HTTP/2 connection is a [front] made of [RTAbort]'s frames.  On the
    HTTP/1.1 connection the two moves that have no event there are events:

        AClose        the origin's XsShut, XsGone
        ASeeEnd       the gateway's XcEnd EFin
        AFail i st    an answer of stream [i] made of nothing received
                      ([DFail]); note NFail i
        ADrop i n     the response read as the [n]-th is taken in hand and
                      given up, with stream [i]; note NDrop i n
        AStep m       as in [HXRt]

    - [cut_history]: every run has its history; its events are the
      history's and its notes are the history's, each in the order that
      they have there ([tell]);
    - [cut_relay], [cut_replace], [cut_fwd], [cut_fail], [cut_drop]: what
      each names;
    - [cut_closed], [cut_ended]: with the origin closed nothing is
      generated, sent or taken there any more, and with its end read
      nothing arrives, whatever happens after;
    - [cut_generated]: a response in hand was generated for the request of
      its number, also in a run that was cut short;
    - [not_kept]: an answer made of a response that was given up before,
      which [RTAbort] allows, has a history that does not keep to it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Spec Response RRole HFGiven HFOctets HFClientRead HFServerRead HFAssoc HFIncr HFSeq HFClientConn HFServerConn HFConn RefH2Run RefClient RefServer RefLife RTSys RTObs RTGen RTAbort HFXRun HFXInst HFXProxy HFXHops HFXOctets HFXLink HXRt HFXEnds HFXFate.
From FvHttp Require RefRelay RefH2App.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Section Lift.
Variable jobs : list job.
Local Abbreviation cu := RefRelay.upc.
Local Abbreviation su := RefLife.origin.

(** ** The HTTP/2 side *)
Record dside := Dside { d_c : mux; d_l : link; d_a : list (nat * answer); d_up : wire; d_dn : wire; d_f : list (nat * answer) }.
Definition side_of (x : cut) : dside := Dside (y_c (x_core x)) (g_dn (y_g (x_core x))) (g_ans (y_g (x_core x))) (x_up x) (x_down x) (x_fail x).
(** The same with any other state of the HTTP/1.1 connection. *)
Definition with_h1 (d : dside) (k : cconn) (o : sconn) (b e : bool) : cut := RTAbort.Cut (Core (d_c d) (Gate (d_l d) k (d_a d)) o) (d_up d) (d_dn d) b e (d_f d).
Definition h2_act (a : act) : bool := match a with AAsk _ _ | ACancel _ | AHearC | AAnswer _ _ | AReset _ | AHearG => true | _ => false end.
Inductive dact := DAct (a : act) | DGive (i : nat) (a : answer) | DFail (i : nat) (a : answer).
(** No answer is settled for the stream. *)
Definition free (d : dside) i := slot (Gate (d_l d) cfresh (d_a d)) i = None /\ option_map snd (find (fun p => fst p =? i) (d_f d)) = None.
Definition dstep_ (d : dside) (e : dact) (d' : dside) : Prop :=
  match e with
  | DAct a => h2_act a = true /\ forall k o b e, acts jobs a (with_h1 d k o b e) = Some (with_h1 d' k o b e, [], [])
  | DGive i a => free d i /\ d' = Dside (d_c d) (d_l d) (d_a d ++ [(i, a)]) (d_up d) (d_dn d) (d_f d)
  | DFail i a => free d i /\ d' = Dside (d_c d) (d_l d) (d_a d) (d_up d) (d_dn d) (d_f d ++ [(i, a)]) end.
(** An answer, and whether it is given because the connection is closed. *)
Definition cut_front : front := mkFront dside dact answer (bool * (nat * answer)) dstep_ (fun d i v => whole (Gate (d_l d) cfresh (d_a d)) i = Some v)
  (fun e => match e with DAct _ => [] | DGive i a => [(false, (i, a))] | DFail i a => [(true, (i, a))] end) (fun x => (fst (snd x), 0)).
Local Abbreviation F := cut_front.
Definition cut_program : program F := mkProgram F
  (fun v q => exists u, up_of (fst v) (snd v) = Some (u, q))
  (fun _ => False)
  (fun h x => fst x = false /\ exists n r, h_view h = Read n r /\ down_of (req_method (h_req h)) r = Some (snd (snd x)))
  (fun h x => fst x = false /\ exists n r st, h_view h = Read n r /\ down_of (req_method (h_req h)) r = None /\ snd (snd x) = own_of (req_method (h_req h)) st)
  (fun x => exists fs b st, (fst x = false -> up_of fs b = None) /\ snd (snd x) = own_of (RefH2App.the (HFUri.B ":method") fs) st).

(** ** The events and the notes, off the history *)
Definition ev_of (h : list (pev F)) (e : pev F) : list RTSys.event :=
  match e with
  | PSend _ (XcStart j _ u a) (Some k) => match nth_error (holds h) k with Some (i, _) => [EFwd i j a (a + length u)] | None => [] end
  | PUp _ (XsTake j _ a b _ _) => [ETake j a b]
  | PUp _ (XsAnswer j gs _) => map (fun g => ESaid j (ri_at g) (ri_at g + length (ri_text g))) gs
  | PUp _ (XcRead _ _ a b _ _) => [EGot (length (reads_in (up_ev 0 h))) a b]
  | PGive (DGive i _) [Own] => [EOwn i]
  | PGive (DGive i _) [OfHand k] => match nth_error (picks h) k with Some (mkHand _ _ _ _ (Read n _)) => [ERelay i n] | _ => [] end
  | PGive (DGive i _) [InPlace k] => match nth_error (picks h) k with Some (mkHand _ _ _ _ (Read n _)) => [EReplace i n] | _ => [] end
  | _ => []
  end.
Definition note_of (h : list (pev F)) (e : lev F) : list note :=
  match e with
  | LDo _ (PGive (DFail i _) _) => [NFail i]
  | LDrop _ k i => match nth_error (picks h) k with Some (mkHand _ _ _ _ (Read n _)) => [NDrop i n] | _ => [] end
  | _ => [] end.
Definition tell_one (h : list (pev F)) (e : lev F) : list (RTSys.event + note) :=
  map inl (match e with LDo _ e => ev_of h e | _ => [] end) ++ map inr (note_of h e).
Fixpoint tell (h0 h : list (lev F)) : list (RTSys.event + note) := match h with [] => [] | e :: h' => tell_one (does_ F h0) e ++ tell (h0 ++ [e]) h' end.
Definition evs (l : list (RTSys.event + note)) := flat_map (fun x => match x with inl e => [e] | inr _ => [] end) l.
Definition nts (l : list (RTSys.event + note)) := flat_map (fun x => match x with inr n => [n] | inl _ => [] end) l.
Lemma tell_app h0 h h' : tell h0 (h ++ h') = tell h0 h ++ tell (h0 ++ h) h'.
Proof. revert h0. induction h as [|e h IH]; intros h0; cbn [app tell]; [rewrite app_nil_r; reflexivity|]. rewrite IH, <- !app_assoc. reflexivity. Qed.
Lemma tell_from z h : forall h0, In z (tell h0 h) -> exists h1 e h2, h = h1 ++ e :: h2 /\ In z (tell_one (does_ F (h0 ++ h1)) e).
Proof.
  induction h as [|e h IH]; intros h0 I; [destruct I|]. cbn [tell] in I. apply in_app_or in I as [I|I]; [exists [], e, h; rewrite app_nil_r; auto|].
  destruct (IH _ I) as (h1 & e1 & h2 & -> & I1). exists (e :: h1), e1, h2. rewrite <- app_assoc in I1. auto.
Qed.
Lemma tell_in h z : In z (tell [] h) <-> exists h1 e h2, h = h1 ++ e :: h2 /\ In z (tell_one (does_ F h1) e).
Proof.
  split.
  - intros I. destruct (tell_from _ _ _ I) as (h1 & e & h2 & E & I1). eauto.
  - intros (h1 & e & h2 & -> & I). rewrite tell_app. apply in_or_app. right. cbn [tell app]. apply in_or_app. left. exact I.
Qed.

(** Every response given up has its note. *)
Fixpoint Noted (h0 h : list (lev F)) : Prop := match h with [] => True | e :: h' => (match e with LDrop _ _ _ => note_of (does_ F h0) e <> [] | _ => True end) /\ Noted (h0 ++ [e]) h' end.
Lemma noted_app h0 h h' : Noted h0 (h ++ h') <-> Noted h0 h /\ Noted (h0 ++ h) h'.
Proof. revert h0. induction h as [|e h IH]; intros h0; cbn [app Noted]; [rewrite app_nil_r; tauto|]. rewrite IH, <- !app_assoc. cbn [app]. tauto. Qed.

(** ** The HTTP/1.1 connection *)
Definition gone (s : sconn) := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) Halted (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) WGone (s_pre s).
Definition ended_ (k : cconn) := mkCconn (c_all k) (c_in k) EFin (c_sent k) (c_wait k) (c_got k) (c_out k) (c_left k) (c_mode k).
Definition k_of (x : cut) := if x_end x then ended_ (g_up (y_g (x_core x))) else g_up (y_g (x_core x)).
Definition s_of (x : cut) := if x_shut x then gone (y_o (x_core x)) else y_o (x_core x).
Definition hist_st (x : cut) : pst F := mkPst (F := F) (side_of x) [(k_of x, s_of x)].
Lemma k_same x : c_all (k_of x) = c_all (g_up (y_g (x_core x))) /\ c_sent (k_of x) = c_sent (g_up (y_g (x_core x))) /\ c_got (k_of x) = c_got (g_up (y_g (x_core x))) /\ c_out (k_of x) = c_out (g_up (y_g (x_core x))).
Proof. unfold k_of. destruct (x_end x); auto. Qed.
Lemma s_same x : s_all (s_of x) = s_all (y_o (x_core x)) /\ s_out (s_of x) = s_out (y_o (x_core x)) /\ s_end (s_of x) = s_end (y_o (x_core x)).
Proof. unfold s_of. destruct (x_shut x); auto. Qed.
(** [RTSys] never marks an end in the state. *)
Definition Unmarked (y : core) : Prop := c_end (g_up (y_g y)) = EOpen /\ s_write (y_o y) = WOpen.
Lemma step_unmarked m y y' es : step m y = Some (y', es) -> Unmarked y -> Unmarked y'.
Proof.
  intros H [A B]. destruct m; stepped H; try (split; assumption); unfold Unmarked, set_up, set_o; cbn [y_g y_o g_up]; try (split; [first [reflexivity|exact A]|first [reflexivity|exact B]]).
  - match goal with E : up_poll _ = Some _ |- _ => rewrite (up_poll_end _ _ E) end. split; assumption.
  - split; [exact A|]. match goal with E : serve _ = Some _ |- _ => destruct (serve_two _ _ _ _ E) as (? & ? & X); tauto end.
Qed.
Lemma act_unmarked a x x' es ns : acts jobs a x = Some (x', es, ns) -> Unmarked (x_core x) -> Unmarked (x_core x').
Proof.
  intros H U. destruct a; cbn [acts] in H; unfold c_does, g_does in H;
    repeat match type of H with match ?z with _ => _ end = Some _ => let E := fresh "E" in destruct z eqn:E; try discriminate H | (if ?z then _ else _) = Some _ => let E := fresh "E" in destruct z eqn:E; try discriminate H end;
    injection H as <- <- <-; try exact U. cbn [on_core x_core]. eapply step_unmarked; eauto.
Qed.
Lemma poll_ended k k' : up_poll k = Some k' -> c_end k = EOpen -> KStep cu (ended_ k) (ended_ k').
Proof.
  intros H O. unfold up_poll in H. rewrite O in H. assert (R : reads (ended_ k)) by (unfold reads, ended_; cbn; destruct (c_mode k); auto; discriminate).
  assert (H' : match c_wait k with q :: os => match client_says RoleProxy EOpen (req_method q) (c_in k) with CRead r z c => Some (RefClient.answer k q os r z c) | _ => None end | [] => None end = Some k') by (destruct (c_mode k); (exact H || discriminate H)).
  clear H. destruct (c_wait k) as [|q os] eqn:W; [discriminate|]. pose proof (client_says_ok RoleProxy EOpen (req_method q) (c_in k)) as S.
  destruct (client_says _ _ _ _) as [r z c| | | |]; try discriminate. injection H' as <-.
  apply (client_before _ EFin _ _ []) in S; [|discriminate|discriminate]. cbn [clater] in S. rewrite !app_nil_r in S.
  unfold RefClient.answer, ended_ in *. destruct (is_final q r) eqn:Fi; cbn.
  - exact (K_final cu (ended_ k) q os r z c R W S Fi).
  - rewrite W. rewrite <- W. exact (K_interim cu (ended_ k) q os r z c R W S Fi).
Qed.

(** ** One act *)
Section Go.
Variable d0 : dside.
Local Abbreviation Hrun := (LRun F cut_program cu su d0).
Local Abbreviation done := (does_ F).
Definition Goes_ (h : list (lev F)) (x' : cut) (l : list (RTSys.event + note)) : Prop := exists h', Hrun (h ++ h') (hist_st x') /\ tell h h' = l /\ Noted h h'.
Lemma go_one h x e x' l : Hrun h (hist_st x) -> PStep (F := F) cut_program cu su (done h) (hist_st x) e (hist_st x') -> tell_one (done h) (LDo F e) = l -> Goes_ h x' l.
Proof. intros R S E. exists [LDo F e]. split; [exact (LR_do _ _ _ _ _ _ _ _ _ R S)|]. cbn [tell]. rewrite app_nil_r. split; [exact E|split; exact I]. Qed.
Lemma go_two h x1 x2 l1 l2 : Goes_ h x1 l1 -> (forall h', Hrun (h ++ h') (hist_st x1) -> Goes_ (h ++ h') x2 l2) -> Goes_ h x2 (l1 ++ l2).
Proof. intros (h1 & R1 & E1 & N1) H. destruct (H h1 R1) as (h2 & R2 & E2 & N2). exists (h1 ++ h2). rewrite app_assoc. split; [exact R2|]. rewrite tell_app, E1, E2, noted_app. auto. Qed.
Lemma lrun_up h x : Hrun h (hist_st x) -> XRun cu su (up_ev 0 (done h)) (k_of x, s_of x).
Proof. intros R. exact (proj1 (up_proj _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R)) 0 _ eq_refl). Qed.
Lemma go_up h x e x' : Hrun h (hist_st x) -> XStep cu su (k_of x, s_of x) e (k_of x', s_of x') -> side_of x' = side_of x -> ev_begun e = [] -> Goes_ h x' (map inl (ev_of (done h) (PUp (F := F) 0 e))).
Proof.
  intros R X D B. apply (go_one h x (PUp 0 e) x'); [exact R| |unfold tell_one; cbn [note_of map]; apply app_nil_r]. unfold hist_st. rewrite D. exact (PS_up F cut_program cu su (done h) (side_of x) [] _ e _ [] X B).
Qed.
Lemma plain_ev c d b e b' h : XStep c d b e b' -> Plain b b' -> ev_begun e = [] /\ ev_of h (PUp (F := F) 0 e) = [].
Proof. intros (_ & -> & _) (A & B & C & D). destruct b as [k s]. destruct e; cbn in *; rewrite ?length_app in *; cbn in *; try lia; auto. Qed.
Lemma go_plain h x x' : Hrun h (hist_st x) -> JStep cu su (k_of x, s_of x) (k_of x', s_of x') -> side_of x' = side_of x -> Plain (k_of x, s_of x) (k_of x', s_of x') -> Goes_ h x' [].
Proof.
  intros R J D P. destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ (lrun_up _ _ R)) J) as (e & X). destruct (plain_ev _ _ _ _ _ (done h) X P) as [B E]. pose proof (go_up _ _ _ _ R X D B) as G. rewrite E in G. exact G.
Qed.
(** An answer made of nothing received. *)
Lemma go_own h x x' i a (b : bool) : Hrun h (hist_st x) -> k_of x' = k_of x -> s_of x' = s_of x -> dstep_ (side_of x) (if b then DFail i a else DGive i a) (side_of x') -> g_own cut_program (b, (i, a)) ->
  Goes_ h x' (if b then [inr (NFail i)] else [inl (EOwn i)]).
Proof.
  intros R Ek Es S O. apply (go_one h x (PGive (F := F) (if b then DFail i a else DGive i a) [Own]) x'); [exact R| |destruct b; reflexivity]. unfold hist_st. rewrite Ek, Es.
  apply (PS_give F); [exact S|destruct b; discriminate|destruct b; (constructor; [exact O|constructor])].
Qed.
(** The [n]-th response read can be taken in hand; and an answer made of it. *)
Lemma fetched_hand_ h x n q r : Hrun h (hist_st x) -> fetched (g_up (y_g (x_core x))) n = Some (q, r) -> exists h1, h_req h1 = q /\ h_view h1 = Read n r /\ PickOk (F := F) (done h) [(k_of x, s_of x)] h1.
Proof.
  intros R E. unfold fetched in E. destruct (nth_error (c_got _) n) as [[j r0]|] eqn:Ng; [|discriminate]. destruct (nth_error (c_sent _) j) as [q0|] eqn:Nq; [|discriminate]. destruct (200 <=? _); [|discriminate]. injection E as -> ->.
  destruct (k_same x) as (_ & Se & Go & _). destruct (reads_got _ _ _ _ _ (lrun_up _ _ R)) as (Eg & _). rewrite Go in Eg. rewrite <- Eg, nth_error_map in Ng. destruct (nth_error (reads_in (up_ev 0 (done h))) n) as [z|] eqn:Nx; [|discriminate Ng]. injection Ng as Ej Er.
  exists (mkHand 0 j (rd_from z) q (Read n r)). split; [reflexivity|]. split; [reflexivity|]. exists (k_of x), (s_of x). split; [reflexivity|]. rewrite Se. split; [exact Nq|]. cbn. exists (rd_to z), (rd_final z). rewrite Nx. destruct z. cbn in *. congruence.
Qed.
Lemma go_pick h x h1 x' l : Hrun h (hist_st x) -> PickOk (F := F) (done h) [(k_of x, s_of x)] h1 ->
  (Hrun (h ++ [LDo F (PPick (F := F) h1)]) (hist_st x) -> nth_error (picks (done (h ++ [LDo F (PPick (F := F) h1)]))) (length (picks (done h))) = Some h1 -> Goes_ (h ++ [LDo F (PPick (F := F) h1)]) x' l) -> Goes_ h x' l.
Proof.
  intros R Pk K. assert (R1 : Hrun (h ++ [LDo F (PPick (F := F) h1)]) (hist_st x)) by (eapply LR_do; [exact R|apply PS_pick; exact Pk]).
  destruct (K R1) as (h' & R' & E' & N').
  - rewrite does_app. cbn [does_ flat_map done_of app]. destruct (records_kept F (done h) [PPick (F := F) h1]) as (_ & E & _). rewrite E, nth_error_app2, Nat.sub_diag by lia. reflexivity.
  - exists (LDo F (PPick (F := F) h1) :: h'). split; [change (?a :: h') with ([a] ++ h'); rewrite app_assoc; exact R'|]. cbn [tell]. rewrite E'. split; [reflexivity|split; [exact I|exact N']].
Qed.
Lemma go_made h x x' i n r a (instead : bool) q : Hrun h (hist_st x) -> k_of x' = k_of x -> s_of x' = s_of x -> dstep_ (side_of x) (DGive i a) (side_of x') -> fetched (g_up (y_g (x_core x))) n = Some (q, r) ->
  (if instead then down_of (req_method q) r = None /\ exists st, a = own_of (req_method q) st else down_of (req_method q) r = Some a) -> Goes_ h x' [inl (if instead then EReplace i n else ERelay i n)].
Proof.
  intros R Ek Es S Fe M. destruct (fetched_hand_ _ _ _ _ _ R Fe) as (h1 & Eq & V & Pk). apply (go_pick h x h1); [exact R|exact Pk|]. intros R1 N.
  set (k := length (picks (done h))) in *. apply (go_one _ x (PGive (F := F) (DGive i a) [if instead then InPlace k else OfHand k]) x'); [exact R1| |].
  - unfold hist_st. rewrite Ek, Es. apply (PS_give F); [exact S|discriminate|]. constructor; [|constructor]. destruct instead; exists h1; (split; [exact N|]).
    + destruct M as (M & st & ->). split; [reflexivity|]. exists n, r, st. rewrite Eq. auto.
    + split; [reflexivity|]. exists n, r. rewrite Eq. auto.
  - unfold tell_one. destruct h1 as [c1 f1 a1 q1 v1]. cbn in V. subst v1. destruct instead; cbn [ev_of]; rewrite N; reflexivity.
Qed.

(** *** The two connections are apart *)
Lemma frame_apart a x x' es ns : h2_act a = true -> acts jobs a x = Some (x', es, ns) -> es = [] /\ ns = [] /\ k_of x' = k_of x /\ s_of x' = s_of x /\ dstep_ (side_of x) (DAct a) (side_of x').
Proof.
  intros A H. destruct x as [[c [l u an] o] wu wd b e f].
  assert (E : forall k o' b' e', acts jobs a (RTAbort.Cut (Core c (Gate l k an) o') wu wd b' e' f) =
    match acts jobs a (RTAbort.Cut (Core c (Gate l u an) o) wu wd b e f) with Some (x1, es, ns) => Some (with_h1 (side_of x1) k o' b' e', es, ns) | None => None end).
  { intros k o' b' e'. destruct a; try discriminate A; cbn [acts]; unfold c_does, g_does, c_said, g_said, answer_of, failed, whole, slot, asked, watch_of; cbn [x_core x_up x_down x_shut x_end x_fail y_c y_g y_o g_dn g_up g_ans]; unfold c_watch, g_watch, watch_of; cbn [y_c y_g y_o g_dn g_up g_ans];
      repeat match goal with |- context [match ?z with _ => _ end] => match z with context [match _ with _ => _ end] => fail 1 | _ => destruct z end end; reflexivity. }
  assert (Q : es = [] /\ ns = [] /\ g_up (y_g (x_core x')) = u /\ y_o (x_core x') = o /\ x_shut x' = b /\ x_end x' = e).
  { clear E. destruct a; try discriminate A; cbn [acts] in H; unfold c_does, g_does in H; repeat match type of H with match ?z with _ => _ end = Some _ => let E := fresh "E" in destruct z eqn:E; try discriminate H | (if ?z then _ else _) = Some _ => destruct z; try discriminate H end; injection H as <- <- <-; cbn; auto 12. }
  destruct Q as (-> & -> & Eu & Eo & Eb & Ee). split; [reflexivity|]. split; [reflexivity|]. unfold k_of, s_of. rewrite Eu, Eo, Eb, Ee. split; [reflexivity|]. split; [reflexivity|]. split; [exact A|].
  intros k o' b' e'. etransitivity; [exact (E k o' b' e')|]. rewrite H. reflexivity.
Qed.

Lemma go_step h x m y' es : Hrun h (hist_st x) -> Unmarked (x_core x) -> allowed x m = true -> step m (x_core x) = Some (y', es) -> Goes_ h (on_core x y') (map inl es).
Proof.
  intros R [Uk Us] Al H. pose proof (lrun_up _ _ R) as Xu. pose proof (xrun_jrun _ _ _ _ Xu) as J. pose proof (conn_ends _ _ _ _ J) as (_ & _ & Bu & Bd). destruct (k_same x) as (Ka & Ks & Kg & Ko). destruct (s_same x) as (Sa & So & Se).
  destruct (upward_h2 _ _ _ _ (allowed_up _ _ Al) H) as [Ec El]. set (y := x_core x) in *.
  destruct m as [n|n| |n|n| | |i|n|n| |i n|i st|i n st| |n|n]; try discriminate Al; cbn [allowed] in Al.
  - (* a request sent *)
    assert (S : exists fs b u q, whole (y_g y) i = Some (fs, b) /\ up_of fs b = Some (u, q) /\ ready (g_up (y_g y)) = true /\ y' = set_up y (enqueue (g_up (y_g y)) u q) /\
      es = [EFwd i (length (c_sent (g_up (y_g y)))) (length (c_out (g_up (y_g y)) ++ c_left (g_up (y_g y)))) (length (c_out (g_up (y_g y)) ++ c_left (g_up (y_g y))) + length u)]) by (clear -H; stepped H; eauto 12).
    destruct S as (fs & b & u & q & Wh & Up & Rd & -> & ->). assert (Ek : k_of x = g_up (y_g y)) by (unfold k_of; destruct (x_end x); [discriminate Al|reflexivity]). rewrite Ek in *. set (v := (fs, b)).
    set (h1 := h ++ [LDo F (PHold (F := F) i v)]). assert (R1 : Hrun h1 (hist_st x)) by (eapply LR_do; [exact R|apply PS_hold; exact Wh]).
    assert (N : nth_error (holds (done h1)) (length (holds (done h))) = Some (i, v)) by (unfold h1; rewrite does_app; cbn [does_ flat_map done_of app]; rewrite (proj1 (records_kept F (done h) _)), nth_error_app2, Nat.sub_diag by lia; reflexivity).
    pose proof (ready_left _ Rd) as Lf. assert (Js : JStep cu su (g_up (y_g y), s_of x) (enqueue (g_up (y_g y)) u q, s_of x)).
    { apply J_client; [|exact Bd|apply fin_same]. destruct (up_of_ok _ _ _ _ Up) as (cl & Rq). revert Rd. unfold ready, enqueue.
      destruct (c_mode _) eqn:M; try discriminate. destruct (c_left _) eqn:L; [|discriminate]. destruct (c_end _) eqn:Q; try discriminate. intros V.
      rewrite <- Q. eapply HFClientConn.K_start; [exact M|exact L|exact Q|exact Rq|intros X; discriminate X|]. intros W. rewrite W in V. destruct (c_in _); [reflexivity|discriminate]. }
    destruct (xstep_lift _ _ _ _ J Js) as (e & X). pose proof (start_event _ _ _ _ _ _ q u X eq_refl eq_refl) as ->.
    exists [LDo F (PHold (F := F) i v); LDo F (PSend (F := F) 0 (XcStart (length (c_sent (g_up (y_g y)))) q u (length (c_out (g_up (y_g y))))) (Some (length (holds (done h)))))]. split.
    + change [LDo F (PHold (F := F) i v); ?z] with ([LDo F (PHold (F := F) i v)] ++ [z]). rewrite app_assoc. fold h1. eapply LR_do; [exact R1|]. unfold hist_st. rewrite Ek.
      replace (k_of (on_core x (set_up y (enqueue (g_up (y_g y)) u q)))) with (enqueue (g_up (y_g y)) u q) by (unfold k_of; cbn; destruct (x_end x); [discriminate Al|reflexivity]).
      refine (PS_send F _ _ _ (done h1) (side_of x) [] _ _ _ [] _ _ X eq_refl _). exists i, v. split; [exact N|exists u; exact Up].
    + split; [|cbn; auto]. cbn [tell app]. fold h1. unfold tell_one. cbn [ev_of note_of map app]. rewrite N, Lf, !app_nil_r. reflexivity.
  - (* octets written *)
    assert (S : reads (g_up (y_g y)) /\ y' = set_up y (up_wrote n (g_up (y_g y))) /\ es = []) by (clear -H; stepped H; unfold reads; auto). destruct S as (Rd & -> & ->).
    assert (Ek : x_end x = false) by (destruct (x_end x); [discriminate Al|reflexivity]).
    apply (go_plain h x); [exact R| |reflexivity|unfold k_of, s_of; cbn; rewrite Ek; repeat split]. unfold k_of in *. cbn [on_core x_end x_core]. rewrite Ek in *. apply J_client; [|exact Bd|apply fin_same]. unfold up_wrote. apply K_write; [exact Rd|symmetry; apply firstn_skipn].
  - (* octets come *)
    assert (S : exists z, reads (g_up (y_g y)) /\ part n (c_all (g_up (y_g y))) (s_out (y_o y)) = Some z /\ y' = set_up y (up_came z (g_up (y_g y))) /\ es = [])
      by (clear -H; stepped H; unfold reads; eauto 9).
    destruct S as (z & Rd & S & -> & ->). assert (Ek : x_end x = false) by (destruct (x_end x); [discriminate Al|reflexivity]). rewrite Ka, So in Bd. apply part_ok in S as [S _]; [|exact Bd].
    apply (go_plain h x); [exact R| |reflexivity|unfold k_of, s_of; cbn; rewrite Ek; repeat split]. unfold k_of in *. cbn [on_core x_end x_core]. rewrite Ek in *.
    apply J_client; [|change (Begins (c_all (g_up (y_g y)) ++ z) (s_out (s_of x))); rewrite So; exact S|intros _ Z; discriminate Z]. unfold up_came. apply K_arrive; [exact Uk|]. destruct Rd as [Rd|Rd]; rewrite Rd; discriminate.
  - (* a response read *)
    assert (S : exists k1, up_poll (g_up (y_g y)) = Some k1 /\ y' = set_up y k1 /\ es = [EGot (length (c_got (g_up (y_g y)))) (length (c_all (g_up (y_g y))) - length (c_in (g_up (y_g y)))) (length (c_all k1) - length (c_in k1))]) by (clear -H; stepped H; eauto).
    destruct S as (k1 & E & -> & ->). pose proof (up_poll_step _ _ E) as (S & r & Eg & _ & A & _). pose proof (up_poll_end _ _ E) as Ce.
    set (x' := on_core x (set_up y k1)). assert (Eg' : c_got (k_of x') = c_got (k_of x) ++ [(c_owner (g_up (y_g y)), r)]) by (rewrite Kg, (proj1 (proj2 (proj2 (k_same x')))); exact Eg).
    assert (Ei : c_in (k_of x) = c_in (g_up (y_g y)) /\ c_in (k_of x') = c_in k1) by (unfold k_of; cbn; destruct (x_end x); auto).
    assert (Js : JStep cu su (k_of x, s_of x) (k_of x', s_of x)).
    { apply J_client.
      - unfold x', k_of. cbn [on_core x_end x_core set_up y_g g_up]. fold y. destruct (x_end x); [exact (poll_ended _ _ E Uk)|exact S].
      - rewrite (proj1 (k_same x')). cbn. rewrite A, <- Ka. exact Bd.
      - unfold x', k_of. cbn [on_core x_end x_core set_up y_g g_up]. fold y. destruct (x_end x); [apply fin_same|rewrite Ce; apply fin_same]. }
    destruct (xstep_lift _ _ _ _ J Js) as (e & X). destruct (read_event _ _ _ _ _ _ _ _ Xu _ X Eg') as (fin & m & ->).
    pose proof (go_up h x _ x' R X eq_refl eq_refl) as Gg. cbn [ev_of map] in Gg. destruct (reads_got _ _ _ _ _ Xu) as (Er & _). apply (f_equal (@length _)) in Er. rewrite length_map in Er. rewrite Er, Kg, Ka, (proj1 (k_same x')), (proj1 Ei), (proj2 Ei) in Gg. exact Gg.
  - (* a relay *)
    destruct (failed x i) eqn:Nf; [discriminate Al|].
    assert (S : exists q r a, slot (y_g y) i = None /\ fetched (g_up (y_g y)) n = Some (q, r) /\ down_of (req_method q) r = Some a /\ y' = settle_with y i a /\ es = [ERelay i n]) by (clear -H; stepped H; eauto 9).
    destruct S as (q & r & a & E1 & E2 & E3 & -> & ->). apply (go_made h x _ i n r a false q R); [reflexivity|reflexivity|split; [exact (conj E1 Nf)|reflexivity]|exact E2|exact E3].
  - (* its own *)
    destruct (failed x i) eqn:Nf; [discriminate Al|].
    assert (S : exists fs b, slot (y_g y) i = None /\ up_of fs b = None /\ y' = settle_with y i (own_of (RefH2App.the (HFUri.B ":method") fs) st) /\ es = [EOwn i]) by (clear -H; stepped H; eauto 9).
    destruct S as (fs & b & E1 & E3 & -> & ->). apply (go_own h x _ i (own_of (RefH2App.the (HFUri.B ":method") fs) st) false R); [reflexivity|reflexivity|split; [exact (conj E1 Nf)|reflexivity]|exists fs, b, st; split; [intros _; exact E3|reflexivity]].
  - (* one in the place of another *)
    destruct (failed x i) eqn:Nf; [discriminate Al|].
    assert (S : exists q r, slot (y_g y) i = None /\ fetched (g_up (y_g y)) n = Some (q, r) /\ down_of (req_method q) r = None /\ y' = settle_with y i (own_of (req_method q) st) /\ es = [EReplace i n]) by (clear -H; stepped H; eauto 9).
    destruct S as (q & r & E1 & E2 & E3 & -> & ->). apply (go_made h x _ i n r (own_of (req_method q) st) true q R); [reflexivity|reflexivity|split; [exact (conj E1 Nf)|reflexivity]|exact E2|exact (conj E3 (ex_intro _ st eq_refl))].
  - (* the origin takes a request, and answers *)
    assert (S : exists s3 q w, serve (y_o y) = Some (s3, q, w) /\ y' = set_o y s3 /\ es = [ETake (length (s_log (y_o y))) (length (s_all (y_o y)) - length (s_in (y_o y))) (length (s_all s3) - length (s_in s3)); ESaid (length (s_log (y_o y))) (length (s_out (y_o y))) (length (s_out (y_o y)) + length w)])
      by (clear -H; stepped H; eauto 8).
    destruct S as (s3 & q & w & E & -> & ->). destruct (serve_two _ _ _ _ E) as (s1 & r & S1 & S2 & L1 & I1 & A1 & A2 & F1 & F2 & D1 & D2 & Sd & Pr & O1 & Lf & Wo & L2).
    assert (Q : forall z, s_of (on_core x (set_o y z)) = z) by (intros z; unfold s_of; cbn; destruct (x_shut x); [discriminate Al|reflexivity]).
    assert (Qx : s_of x = y_o y) by (unfold s_of; destruct (x_shut x); [discriminate Al|reflexivity]). rewrite Qx in *.
    assert (J1 : JStep cu su (k_of x, y_o y) (k_of x, s1)) by (apply J_server; [exact S1|rewrite A1; exact Bu|rewrite F1; apply fin_same]).
    destruct (xstep_lift _ _ _ _ J J1) as (e1 & X1). destruct (take_event _ _ _ _ _ _ _ Xu _ X1 L1) as (m & due & ->). rewrite A1 in X1. rewrite A2, <- I1.
    apply (go_two h (on_core x (set_o y s1)) _ [_] [_]).
    + assert (X1' : XStep cu su (k_of x, s_of x) (XsTake (length (s_log (y_o y))) (HFSeq.Took q) (length (s_all (y_o y)) - length (s_in (y_o y))) (length (s_all (y_o y)) - length (s_in s1)) m due) (k_of (on_core x (set_o y s1)), s_of (on_core x (set_o y s1)))) by (rewrite Q, Qx; exact X1).
      exact (go_up h x _ (on_core x (set_o y s1)) R X1' eq_refl eq_refl).
    + intros h' R1. pose proof (lrun_up _ _ R1) as Xu1. rewrite Q in Xu1. change (k_of (on_core x (set_o y s1))) with (k_of x) in Xu1.
      assert (J2 : JStep cu su (k_of x, s1) (k_of x, s3)) by (apply J_server; [exact S2|rewrite A2; exact Bu|rewrite F1, F2; apply fin_same]).
      destruct (xstep_lift _ _ _ _ (xrun_jrun _ _ _ _ Xu1) J2) as (e2 & X2). assert (X2' : XStep cu su (k_of (on_core x (set_o y s1)), s_of (on_core x (set_o y s1))) e2 (k_of (on_core x (set_o y s3)), s_of (on_core x (set_o y s3)))) by (rewrite !Q; exact X2).
      pose proof (go_up (h ++ h') (on_core x (set_o y s1)) e2 (on_core x (set_o y s3)) R1 X2' eq_refl) as Gg.
      destruct (xstep_parts _ _ _ _ _ X2) as (_ & Eb & Fa). injection Eb as Ek Es. cbn [fst snd] in Es.
      assert (Ea : exists gs cl, e2 = XsAnswer (s_done s1) gs cl /\ gs = [mkRinst (s_done s1) 0 r w (length (s_out s1))]).
      { destruct e2; cbn in Es; try (rewrite Es in D2; cbn in D2; lia).
        - destruct Fa as (_ & -> & Eg & _). cbn [snd] in *. rewrite Es in Sd, Lf. cbn in Sd, Lf. rewrite Pr in *. cbn in Sd, Eg. apply app_inj_tail in Sd as [_ Sd]. exists gs, cl. split; [reflexivity|].
          destruct gs as [|g [|? ?]]; try discriminate Sd. injection Sd as Sd. cbn in Eg, Lf. rewrite app_nil_r in Lf. rewrite Eg, Sd, Lf. reflexivity.
        - rewrite Es in Wo. discriminate Wo. }
      destruct Ea as (gs & cl & -> & ->). specialize (Gg eq_refl). cbn [ev_of map ri_at ri_text] in Gg. rewrite D1, O1 in Gg. exact Gg.
  - (* octets written *)
    assert (S : s_write (y_o y) = WOpen /\ y' = set_o y (o_wrote n (y_o y)) /\ es = []) by (clear -H; stepped H; auto). destruct S as (_ & -> & ->).
    assert (Q : x_shut x = false) by (destruct (x_shut x); [discriminate Al|reflexivity]).
    apply (go_plain h x); [exact R| |reflexivity|unfold k_of, s_of; cbn; rewrite Q; repeat split]. change (k_of (on_core x ?z)) with (k_of x). unfold s_of in *. cbn [on_core x_shut x_core]. rewrite Q in *. apply J_server; [|exact Bu|apply fin_same]. unfold o_wrote. apply W_write; [symmetry; apply firstn_skipn|auto].
  - (* octets come *)
    assert (S : exists z, s_end (y_o y) = EOpen /\ part n (s_all (y_o y)) (c_out (g_up (y_g y))) = Some z /\ y' = set_o y (o_came z (y_o y)) /\ es = []) by (clear -H; stepped H; eauto 9). destruct S as (z & Oe & E & -> & ->).
    assert (Q : x_shut x = false) by (destruct (x_shut x); [discriminate Al|reflexivity]). rewrite Sa, Ko in Bu. apply part_ok in E as [B _]; [|exact Bu].
    apply (go_plain h x); [exact R| |reflexivity|unfold k_of, s_of; cbn; rewrite Q; repeat split]. change (k_of (on_core x ?z)) with (k_of x). unfold s_of in *. cbn [on_core x_shut x_core]. rewrite Q in *.
    apply J_server; [|rewrite Ko; exact B|intros _ Z; discriminate Z]. unfold o_came. apply W_arrive; [assumption|congruence].
Qed.

Lemma go_act h x a x' es ns : Hrun h (hist_st x) -> Unmarked (x_core x) -> acts jobs a x = Some (x', es, ns) -> exists l, Goes_ h x' l /\ evs l = es /\ nts l = ns.
Proof.
  intros R U H. assert (Le : forall es, evs (map inl es) = es /\ nts (map inl es) = []) by (intros l; induction l as [|e l [A B]]; [split; reflexivity|]; cbn; split; [f_equal; exact A|exact B]).
  destruct (h2_act a) eqn:A.
  { destruct (frame_apart _ _ _ _ _ A H) as (-> & -> & Ek & Es & S). exists []. split; [|split; reflexivity]. apply (go_one h x (PDown (F := F) (DAct a)) x'); [exact R| |reflexivity]. unfold hist_st. rewrite Ek, Es. apply (PS_down F); [exact S|reflexivity]. }
  destruct a as [m|i n|i| |i n|i| | | |i st|i n]; try discriminate A; cbn [acts] in H.
  - destruct (allowed x m) eqn:Al; [|discriminate]. destruct (step m (x_core x)) as [[y' es']|] eqn:S; [|discriminate]. injection H as <- <- <-. exists (map inl es'). split; [exact (go_step h x m y' es' R U Al S)|apply Le].
  - (* the origin closes *)
    destruct (x_shut x) eqn:Q; [discriminate|]. injection H as <- <- <-. exists []. split; [|split; reflexivity]. pose proof (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ (lrun_up _ _ R))) as (_ & _ & Bu & _). destruct U as [_ Us].
    unfold s_of in *. rewrite Q in *. set (o := y_o (x_core x)) in *. set (o1 := sapply XsShut o).
    assert (X1 : XStep cu su (k_of x, o) XsShut (k_of x, o1)) by (split; [split; [cbn; rewrite Us; discriminate|split; [exact Bu|apply fin_same]]|split; [reflexivity|exact I]]).
    assert (X2 : XStep cu su (k_of x, o1) XsGone (k_of x, gone o)) by (split; [split; [reflexivity|split; [exact Bu|apply fin_same]]|split; [reflexivity|exact I]]).
    exists [LDo F (PUp (F := F) 0 XsShut); LDo F (PUp (F := F) 0 XsGone)]. split; [|split; [reflexivity|cbn; auto]]. change [?a; ?b] with ([a] ++ [b]). rewrite app_assoc.
    unfold hist_st in *. unfold s_of in *. cbn [x_shut x_core]. rewrite Q in R. eapply LR_do; [eapply LR_do; [exact R|]|].
    + exact (PS_up F cut_program cu su _ (side_of x) [] _ _ _ [] X1 eq_refl).
    + exact (PS_up F cut_program cu su _ (side_of x) [] _ _ _ [] X2 eq_refl).
  - (* the gateway reads that *)
    destruct (x_shut x) eqn:Q; [|discriminate]. destruct (x_end x) eqn:Q'; [discriminate|]. destruct (length _ =? length _) eqn:L; [|discriminate]. apply Nat.eqb_eq in L. injection H as <- <- <-. exists []. split; [|split; reflexivity].
    pose proof (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ (lrun_up _ _ R))) as (_ & _ & _ & (z & Bd)). destruct U as [Uk _].
    assert (Z : c_all (g_up (y_g (x_core x))) = s_out (y_o (x_core x))).
    { rewrite (proj1 (k_same x)), (proj1 (proj2 (s_same x))) in Bd. rewrite Bd in L |- *. rewrite length_app in L. destruct z; [rewrite app_nil_r; reflexivity|cbn in L; lia]. }
    apply (go_one h x (PUp (F := F) 0 (XcEnd EFin)) _); [exact R| |reflexivity]. unfold hist_st. change (side_of (RTAbort.Cut _ _ _ _ _ _)) with (side_of x). refine (PS_up F cut_program cu su _ (side_of x) [] _ (XcEnd EFin) _ [] _ eq_refl).
    unfold k_of, s_of. cbn [x_end x_shut x_core]. rewrite Q, Q'. split; [split; [split; [exact Uk|discriminate]|split; [exists []; cbn; rewrite app_nil_r; symmetry; exact Z|intros _ _; split; [right; reflexivity|exact Z]]]|split; [reflexivity|exact I]].
  - (* an answer since it is closed *)
    destruct (whole (y_g (x_core x)) i) as [[fs b]|] eqn:W; [|discriminate]. destruct (answer_of x i) eqn:An; [discriminate|]. destruct (_ && _); [|discriminate]. injection H as <- <- <-.
    exists [inr (NFail i)]. split; [|split; reflexivity]. refine (go_own h x (RTAbort.Cut _ _ _ _ _ _) i (own_of (RefH2App.the (HFUri.B ":method") fs) st) true R eq_refl eq_refl _ _).
    + split; [|reflexivity]. unfold answer_of in An. change (slot (Gate (d_l (side_of x)) cfresh (d_a (side_of x))) i) with (slot (y_g (x_core x)) i). unfold free. change (slot (Gate (d_l (side_of x)) cfresh (d_a (side_of x))) i) with (slot (y_g (x_core x)) i).
      destruct (slot _ i) as [[? ?]|]; [discriminate An|]. split; [reflexivity|exact An].
    + exists fs, b, st. split; [discriminate|reflexivity].
  - (* a response given up *)
    destruct (answer_of x i) eqn:An; [discriminate|]. destruct (fetched (g_up (y_g (x_core x))) n) as [[q r]|] eqn:Fe; [|discriminate]. injection H as <- <- <-. exists [inr (NDrop i n)]. split; [|split; reflexivity].
    destruct (fetched_hand_ _ _ _ _ _ R Fe) as (h1 & Eq & V & Pk). apply (go_pick h x h1); [exact R|exact Pk|]. intros R1 N. exists [LDrop F (length (picks (done h))) i]. split.
    + eapply LR_drop; [exact R1|]. apply nth_error_Some. rewrite N. discriminate.
    + cbn [tell Noted]. unfold tell_one. cbn [note_of]. rewrite N. destruct h1 as [c1 f1 a1 q1 v1]. cbn in V. subst v1. split; [reflexivity|split; [discriminate|exact I]].
Qed.
End Go.

Lemma evs_app a b : evs (a ++ b) = evs a ++ evs b. Proof. apply flat_map_app. Qed.
Lemma nts_app a b : nts (a ++ b) = nts a ++ nts b. Proof. apply flat_map_app. Qed.
(** ** Every run, cut short anywhere *)
Theorem cut_noted t u x : RTAbort.Run jobs t u x -> exists d0 h, LRun F cut_program cu su d0 h (hist_st x) /\ evs (tell [] h) = t /\ nts (tell [] h) = u /\ Noted [] h.
Proof.
  intros R. assert (G : Unmarked (x_core x) /\ exists d0 h, LRun F cut_program cu su d0 h (hist_st x) /\ evs (tell [] h) = t /\ nts (tell [] h) = u /\ Noted [] h).
  { induction R as [x B|t u x a x' es ns _ (U & d0 & h & R & E1 & E2 & N) S].
    - unfold begin in B. destruct (start jobs) as [y|] eqn:S; [|discriminate B]. injection B as <-. unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link as [l|]; [|discriminate]. injection S as <-.
      split; [split; reflexivity|]. eexists _, [LDo F (POpen (F := F))]. split; [|split; [reflexivity|split; [reflexivity|cbn; auto]]]. exact (LR_do F cut_program cu su _ [] _ _ _ (LR_here _ _ _ _ _) (PS_open F cut_program cu su [] _ [])).
    - split; [exact (act_unmarked _ _ _ _ _ S U)|]. destruct (go_act d0 h x a x' es ns R U S) as (l & (h' & R' & E & N') & L1 & L2). exists d0, (h ++ h'). split; [exact R'|]. rewrite tell_app, evs_app, nts_app. cbn [app]. rewrite E, E1, E2, L1, L2. split; [reflexivity|]. split; [reflexivity|]. apply noted_app. auto. }
  exact (proj2 G).
Qed.
Corollary cut_history t u x : RTAbort.Run jobs t u x -> exists d0 h, LRun F cut_program cu su d0 h (hist_st x) /\ evs (tell [] h) = t /\ nts (tell [] h) = u.
Proof. intros R. destruct (cut_noted _ _ _ R) as (d0 & h & A & B & C & _). eauto. Qed.

(** ** What the events and the notes name *)
Section Names.
Variables (d0 : dside) (h : list (lev F)) (x : cut).
Hypothesis R : LRun F cut_program cu su d0 h (hist_st x).
Local Abbreviation T := (does_ F h).
Local Abbreviation told := (evs (tell [] h)).
Local Abbreviation noted_ := (nts (tell [] h)).
Let P : PRun (F := F) cut_program cu su d0 T (hist_st x) := l_erase _ _ _ _ _ _ _ R.
Lemma does_split (l : list (lev F)) a e b : does_ F l = a ++ e :: b -> exists l1 l2, l = l1 ++ LDo F e :: l2 /\ does_ F l1 = a.
Proof.
  revert a. induction l as [|z l IH]; intros a E; [destruct a; discriminate E|]. assert (K : forall a, does_ F l = a ++ e :: b -> forall z, exists l1 l2, z :: l = l1 ++ LDo F e :: l2 /\ does_ F l1 = done_of F z ++ a).
  { intros a1 E1 z1. destruct (IH _ E1) as (l1 & l2 & -> & <-). exists (z1 :: l1), l2. split; reflexivity. }
  destruct z as [z|k|k i]; [|exact (K _ E (LLeave F k))|exact (K _ E (LDrop F k i))]. cbn in E. destruct a as [|a0 a]; injection E as -> E; [exists [], l; split; reflexivity|exact (K _ E (LDo F a0))].
Qed.
Lemma ev_in ev : In ev told <-> exists a e b, T = a ++ e :: b /\ In ev (ev_of a e).
Proof.
  assert (Q : In ev told <-> In (inl ev) (tell [] h)).
  { unfold evs. rewrite in_flat_map. split; [intros ([z|z] & I & J); [destruct J as [->|[]]; exact I|destruct J]|intros I; exists (inl ev); split; [exact I|left; reflexivity]]. }
  rewrite Q, tell_in. clear Q. split.
  - intros (h1 & e & h2 & E & I). unfold tell_one in I. apply in_app_or in I as [I|I]; [|apply in_map_iff in I as (? & I & _); discriminate I]. apply in_map_iff in I as (ev' & Ev & I). injection Ev as ->.
    destruct e as [e|k|k i]; try destruct I. exists (does_ F h1), e, (does_ F h2). split; [rewrite E, does_app; reflexivity|exact I].
  - intros (a & e & b & E & I). destruct (does_split _ _ _ _ E) as (h1 & h2 & E' & <-). exists h1, (LDo F e), h2. split; [exact E'|]. unfold tell_one. apply in_or_app. left. apply in_map. exact I.
Qed.
Lemma note_in n : In n noted_ <-> exists h1 e h2, h = h1 ++ e :: h2 /\ In n (note_of (does_ F h1) e).
Proof.
  assert (Q : In n noted_ <-> In (inr n) (tell [] h)).
  { unfold nts. rewrite in_flat_map. split; [intros ([z|z] & I & J); [destruct J|destruct J as [->|[]]; exact I]|intros I; exists (inr n); split; [exact I|left; reflexivity]]. }
  rewrite Q, tell_in. clear Q. split; intros (h1 & e & h2 & E & I); exists h1, e, h2; (split; [exact E|]); unfold tell_one in *.
  - apply in_app_or in I as [I|I]; [apply in_map_iff in I as (? & I & _); discriminate I|]. apply in_map_iff in I as (n' & En & I). injection En as ->. exact I.
  - apply in_or_app. right. apply in_map. exact I.
Qed.
(** A step that gives an answer: one, for its stream, from its source. *)
Lemma gives_one a e srcs b : T = a ++ PGive e srcs :: b -> exists z src, f_puts F e = [z] /\ srcs = [src] /\ GivenOf cut_program a z src /\ In (z, src) (gives T).
Proof.
  intros E. pose proof P as P'. rewrite E in P'. destruct (prun_at _ _ _ _ _ _ _ _ _ P') as (s1 & s2 & _ & S). inversion S; subst.
  match goal with X : Forall2 _ _ _ |- _ => rename X into Fa end. destruct e as [c|i a0|i a0]; [match goal with X : _ <> [] |- _ => destruct X; reflexivity end|..]; cbn [f_puts cut_front] in Fa; inversion Fa as [|? src ? l2 G Rest]; subst; inversion Rest; subst;
    eexists _, src; (split; [reflexivity|]); (split; [reflexivity|]); (split; [exact G|]); rewrite E.
  - unfold gives. rewrite flat_map_app. apply in_or_app. right. left. reflexivity.
  - unfold gives. rewrite flat_map_app. apply in_or_app. right. left. reflexivity.
Qed.
Lemma pick_kept a e b k hd : T = a ++ e :: b -> nth_error (picks a) k = Some hd -> nth_error (picks T) k = Some hd.
Proof. intros E N. rewrite E, (proj1 (proj2 (records_kept F a (e :: b)))). apply nth_kept. exact N. Qed.
(** The answer of stream [i] is made of the response read as the [n]-th;
    or was put in its place; or is made of nothing received. *)
Theorem cut_relay i n : In (ERelay i n) told <-> exists a k hd r, In ((false, (i, a)), OfHand k) (gives T) /\ nth_error (picks T) k = Some hd /\ h_view hd = Read n r.
Proof.
  split.
  - intros (a & e & b & E & I)%ev_in. destruct e as [| e srcs| |c e|c e src| |]; cbn [ev_of] in I; try contradiction I.
    + destruct (gives_one _ _ _ _ E) as (z & src & Ez & -> & _ & Ig). destruct e as [m|i0 a0|i0 a0]; try contradiction I. injection Ez as <-. destruct src as [|k|k]; [destruct I as [I|[]]; discriminate I|..]; destruct (nth_error (picks a) k) as [[c1 f1 a1 q1 [n1 r1|]]|] eqn:N; try contradiction I; destruct I as [I|[]]; try discriminate I.
      injection I as -> ->. exists a0, k, (mkHand c1 f1 a1 q1 (Read n r1)), r1. split; [exact Ig|]. split; [exact (pick_kept _ _ _ _ _ E N)|reflexivity].
    + destruct e; try contradiction I; cbn in I; [destruct I as [I|[]]; discriminate I|destruct I as [I|[]]; discriminate I|apply in_map_iff in I as (? & I & _); discriminate I].
    + destruct e; try contradiction I. destruct src as [k|]; [|contradiction I]. destruct (nth_error (holds a) k) as [[? ?]|]; [destruct I as [I|[]]; discriminate I|contradiction I].
  - intros (a0 & k & hd & r & I & N & V). apply In_nth_error in I as (j & Nj). destruct (give_cause _ _ _ _ _ _ _ _ _ _ P Nj) as (a & e & srcs & b & E & Ic & (hd1 & N1 & _)).
    destruct (gives_one _ _ _ _ E) as (z & src & Ez & -> & _ & _). rewrite Ez in Ic. destruct Ic as [Ic|[]]. injection Ic as -> ->. destruct e as [m|i0 a1|i0 a1]; try discriminate Ez. injection Ez as -> ->.
    apply ev_in. exists a, (PGive (F := F) (DGive i a0) [OfHand k]), b. split; [exact E|]. cbn [ev_of]. rewrite (pick_kept _ _ _ _ _ E N1) in N. injection N as <-. rewrite N1. destruct hd1. cbn in V. rewrite V. left. reflexivity.
Qed.
Theorem cut_replace i n : In (EReplace i n) told -> exists a k hd r, In ((false, (i, a)), InPlace k) (gives T) /\ nth_error (picks T) k = Some hd /\ h_view hd = Read n r.
Proof.
  intros (a & e & b & E & I)%ev_in. destruct e as [| e srcs| |c e|c e src| |]; cbn [ev_of] in I; try contradiction I.
  - destruct (gives_one _ _ _ _ E) as (z & src & Ez & -> & _ & Ig). destruct e as [m|i0 a0|i0 a0]; try contradiction I. injection Ez as <-. destruct src as [|k|k]; [destruct I as [I|[]]; discriminate I|..]; destruct (nth_error (picks a) k) as [[c1 f1 a1 q1 [n1 r1|]]|] eqn:N; try contradiction I; destruct I as [I|[]]; try discriminate I.
    injection I as -> ->. exists a0, k, (mkHand c1 f1 a1 q1 (Read n r1)), r1. split; [exact Ig|]. split; [exact (pick_kept _ _ _ _ _ E N)|reflexivity].
  - destruct e; try contradiction I; cbn in I; [destruct I as [I|[]]; discriminate I|destruct I as [I|[]]; discriminate I|apply in_map_iff in I as (? & I & _); discriminate I].
  - destruct e; try contradiction I. destruct src as [k|]; [|contradiction I]. destruct (nth_error (holds a) k) as [[? ?]|]; [destruct I as [I|[]]; discriminate I|contradiction I].
Qed.
Theorem cut_fwd i j : (exists a b, In (EFwd i j a b) told) <-> exists (z : sending) k v, In z (sends T) /\ qi_num (sd_inst z) = j /\ sd_src z = Some k /\ nth_error (holds T) k = Some (i, v).
Proof.
  split.
  - intros (a & b & (h1 & e & h2 & E & I)%ev_in). destruct e as [|e srcs| |c e|c e src| |]; cbn [ev_of] in I; try contradiction I.
    + destruct e as [m|i0 a0|i0 a0]; [contradiction I| |contradiction I]. destruct srcs as [|[|k|k] [|? ?]]; try contradiction I; [destruct I as [I|[]]; discriminate I|..]; destruct (nth_error (picks h1) k) as [[c1 f1 a1 q1 [n1 r1|]]|]; try contradiction I; destruct I as [I|[]]; discriminate I.
    + destruct e; try contradiction I; cbn in I; [destruct I as [I|[]]; discriminate I|destruct I as [I|[]]; discriminate I|apply in_map_iff in I as (? & I & _); discriminate I].
    + destruct e as [| |j0 q u a0| | | | | | | | | | | | | | | | | |]; try contradiction I. destruct src as [k|]; [|contradiction I]. destruct (nth_error (holds h1) k) as [[i0 v]|] eqn:N; [|contradiction I]. destruct I as [I|[]]. injection I as -> -> _ _.
      exists (mkSending c (mkQinst j q u a0) (Some k)), k, v. rewrite E. destruct (records_kept F h1 (PSend (F := F) c (XcStart j q u a0) (Some k) :: h2)) as (E1 & _ & E3 & _). rewrite E1, E3.
      split; [apply in_or_app; right; left; reflexivity|]. split; [reflexivity|]. split; [reflexivity|exact (nth_kept _ _ _ _ N)].
  - intros (z & k & v & I & Ej & Es & N). apply In_nth_error in I as (m & Nm). destruct (send_cause _ _ _ _ _ _ _ _ _ P Nm) as (h1 & e & h2 & E & _ & B & Mo). rewrite Es in Mo, E. destruct Mo as (i1 & v1 & N1 & _).
    destruct e as [| |j0 q u a0| | | | | | | | | | | | | | | | | |]; try discriminate B. injection B as B. rewrite <- B in Ej. cbn in Ej. subst j0. exists a0, (a0 + length u). apply ev_in. exists h1, (PSend (F := F) (sd_conn z) (XcStart j q u a0) (Some k)), h2. split; [exact E|]. cbn [ev_of]. rewrite N1.
    rewrite E in N. destruct (records_kept F h1 (PSend (F := F) (sd_conn z) (XcStart j q u a0) (Some k) :: h2)) as (E1 & _). rewrite E1, (nth_kept _ _ _ _ N1) in N. injection N as -> _. left. reflexivity.
Qed.
(** An answer given because the connection is closed is made of nothing
    received. *)
Theorem cut_fail i : In (NFail i) noted_ <-> exists a, In ((true, (i, a)), Own) (gives T).
Proof.
  split.
  - intros (h1 & e & h2 & E & I)%note_in. destruct e as [e|k|k i0]; cbn [note_of] in I; [|contradiction I|destruct (nth_error _ k) as [[? ? ? ? [? ?|?]]|]; try contradiction I; destruct I as [I|[]]; discriminate I].
    destruct e as [|e srcs| | | | |]; try contradiction I. destruct e as [|i0 a0|i0 a0]; try contradiction I. destruct I as [I|[]]. injection I as ->. assert (E' : T = does_ F h1 ++ PGive (F := F) (DFail i a0) srcs :: does_ F h2) by (rewrite E, does_app; reflexivity).
    destruct (gives_one _ _ _ _ E') as (z & src & Ez & -> & G & Ig). injection Ez as <-. exists a0. destruct src as [|k|k]; [exact Ig|..]; destruct G as (hd & _ & (Z & _)); discriminate Z.
  - intros (a0 & I). apply In_nth_error in I as (j & Nj). destruct (give_cause _ _ _ _ _ _ _ _ _ _ P Nj) as (a & e & srcs & b & E & Ic & _).
    destruct (gives_one _ _ _ _ E) as (z & src & Ez & -> & _ & _). rewrite Ez in Ic. destruct Ic as [Ic|[]]. injection Ic as -> ->. destruct e as [m|i0 a1|i0 a1]; try discriminate Ez. injection Ez as -> ->.
    destruct (does_split _ _ _ _ E) as (h1 & h2 & E' & <-). apply note_in. exists h1, (LDo F (PGive (F := F) (DFail i a0) [Own])), h2. split; [exact E'|left; reflexivity].
Qed.
Theorem cut_drop i n : In (NDrop i n) noted_ -> exists k hd r, In (k, i) (drops F h) /\ nth_error (picks T) k = Some hd /\ h_view hd = Read n r.
Proof.
  intros (h1 & e & h2 & E & I)%note_in. destruct e as [e|k|k i0]; cbn [note_of] in I; [|contradiction I|].
  - destruct e as [|e srcs| | | | |]; try contradiction I. destruct e as [|i0 a0|i0 a0]; try contradiction I. destruct I as [I|[]]. discriminate I.
  - destruct (nth_error _ k) as [[c1 f1 a1 q1 [n1 r1|]]|] eqn:N; try contradiction I. destruct I as [I|[]]. injection I as -> ->. exists k, (mkHand c1 f1 a1 q1 (Read n r1)), r1. split; [|split; [|reflexivity]].
    + rewrite E. unfold drops. rewrite flat_map_app. apply in_or_app. right. left. reflexivity.
    + rewrite E, does_app, (proj1 (proj2 (records_kept F _ _))). apply nth_kept. exact N.
Qed.

(** *** The one connection *)
Lemma only_up a c e b : T = a ++ PUp (F := F) c e :: b -> c = 0.
Proof.
  intros E. destruct c as [|c]; [reflexivity|]. pose proof (proj2 (up_proj _ _ _ _ _ _ _ P) (S c) ltac:(cbn; lia)) as Z. rewrite E in Z. unfold up_ev in Z. rewrite flat_map_app in Z. apply app_eq_nil in Z as [_ Z]. cbn [flat_map ev_up] in Z. rewrite Nat.eqb_refl in Z. discriminate Z.
Qed.
Lemma one_up_ k hd : nth_error (picks T) k = Some hd -> h_conn hd = 0.
Proof.
  intros N. destruct (h_conn hd) as [|c] eqn:C; [reflexivity|]. exfalso. destruct (pick_cause _ _ _ _ _ _ _ _ _ P N) as (h1 & h2 & s1 & E & _ & R1 & (k1 & o1 & Nc & Nq & _)). rewrite C in Nc.
  pose proof (proj1 (up_proj _ _ _ _ _ _ _ R1) _ _ Nc) as X. pose proof (proj2 (up_proj _ _ _ _ _ _ _ P) (S c) ltac:(cbn; lia)) as Z. rewrite E in Z. unfold up_ev in Z, X. rewrite flat_map_app in Z. apply app_eq_nil in Z as [Z _]. rewrite Z in X.
  apply xrun_state in X. injection X as -> _. destruct (h_for hd); discriminate Nq.
Qed.
Lemma cut_got n z : nth_error (reads_in (up_ev 0 T)) n = Some z -> In (EGot n (rd_from z) (rd_to z)) told.
Proof.
  assert (Q : forall l : list (pev F), reads_in (up_ev 0 l) = flat_map (fun e => flat_map ev_reads (ev_up F 0 e)) l) by (induction l as [|e l IH]; [reflexivity|]; unfold reads_in, up_ev in *; cbn [flat_map]; rewrite flat_map_app, IH; reflexivity).
  intros N. rewrite Q in N. apply nth_flat in N as (a & e & b & j & E & N & Ej). apply ev_in. exists a, e, b. split; [exact E|]. rewrite <- Q in Ej.
  destruct e as [| | |c e|c e src| |]; cbn [ev_up] in N; try (destruct j; discriminate N); (destruct (c =? 0); [|destruct j; discriminate N]); cbn [flat_map] in N; rewrite app_nil_r in N.
  - destruct e; cbn [ev_reads] in N; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as <-. cbn [ev_of rd_from rd_to]. left. f_equal. lia.
  - pose proof P as P'. rewrite E in P'. destruct (prun_at _ _ _ _ _ _ _ _ _ P') as (s1 & s2 & _ & S). inversion S; subst. destruct e; try discriminate; destruct j; discriminate N.
Qed.
Lemma cut_said j a0 b0 : In (ESaid j a0 b0) told -> exists g, In g (gens (up_ev 0 T)) /\ ri_group g = j /\ ri_at g = a0.
Proof.
  intros (a & e & b & E & I)%ev_in. destruct e as [| e srcs| |c e|c e src| |]; cbn [ev_of] in I; try contradiction I.
  - destruct e as [m|i0 a1|i0 a1]; try contradiction I. destruct srcs as [|[|k|k] [|? ?]]; try contradiction I; [destruct I as [I|[]]; discriminate I|..]; destruct (nth_error (picks a) k) as [[c1 f1 a2 q1 [n1 r1|]]|]; try contradiction I; destruct I as [I|[]]; discriminate I.
  - pose proof (only_up _ _ _ _ E) as ->. destruct e as [| | | | | | | | | | | | | | |i0 gs cl| | | | |]; try contradiction I; try (destruct I as [I|[]]; discriminate I). apply in_map_iff in I as (g & Eg & Ig). injection Eg as <- <- _.
    assert (Gg : ri_group g = i0).
    { pose proof P as P'. rewrite E in P'. destruct (prun_at _ _ _ _ _ _ _ _ _ P') as (s1 & s2 & _ & S). clear E P'. inversion S; subst. match goal with X : XStep _ _ _ _ _ |- _ => destruct (xstep_parts _ _ _ _ _ X) as (_ & _ & Fa) end. destruct Fa as (_ & _ & Eg & _).
      rewrite Eg in Ig. exact (insts_group _ _ _ _ _ _ Ig). }
    exists g. split; [|split; [exact Gg|reflexivity]]. rewrite E. unfold gens, up_ev. rewrite !flat_map_app. apply in_or_app. right. cbn [flat_map ev_up Nat.eqb ev_gens app]. apply in_or_app. left. exact Ig.
  - destruct e; try contradiction I. destruct src as [k|]; [|contradiction I]. destruct (nth_error (holds a) k) as [[? ?]|]; [destruct I as [I|[]]; discriminate I|contradiction I].
Qed.
(** The response in hand has its generated instance, at the octets where
    it was read, and in answer to the request of the same number: also
    when the connection was closed, and whatever stream was reset. *)
Theorem cut_generated k n r hd : Reach jobs told (x_core x) -> nth_error (picks T) k = Some hd -> h_view hd = Read n r ->
  h_for hd = n /\ exists g, In g (gens (up_ev 0 T)) /\ ri_group g = n /\ ri_at g = h_at hd.
Proof.
  intros X N V. pose proof (one_up_ _ _ N) as C. destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ P N V) as (e & fin & Nr). rewrite C in Nr. pose proof (cut_got _ _ Nr) as G. cbn [rd_from rd_to] in G. split.
  - destruct (reads_got _ _ _ _ _ (lrun_up _ _ _ R)) as (Eg & _). apply (f_equal (fun l => nth_error l n)) in Eg. rewrite nth_error_map, Nr, (proj1 (proj2 (proj2 (k_same x)))) in Eg. exact (proj1 (proj2 (source_found _ _ _ _ _ _ X (eq_sym Eg)))).
  - assert (G' : In (n, (h_at hd, e)) (gots told)) by (unfold gots; apply in_flat_map; eexists; split; [exact G|left; reflexivity]).
    pose proof (said_event _ _ _ (got_said _ _ _ _ (same_places _ _ _ X) G')) as Sd. cbn [fst snd] in Sd. exact (cut_said _ _ _ Sd).
Qed.
End Names.

(** ** What is over once the origin has closed *)
Section Closed.
Variables (d0 : dside) (h : list (lev F)) (x : cut).
Hypothesis R : LRun F cut_program cu su d0 h (hist_st x).
Local Abbreviation T0 := (up_ev 0 (does_ F h)).
Lemma qinsts_count (l : list request) : forall n m (us : list bytes), length l = length us -> length (qinsts n m l us) = length l.
Proof. induction l as [|q l IH]; intros n m [|v us] L; try discriminate L; [reflexivity|]. cbn. f_equal. apply IH. injection L as L. exact L. Qed.
(** The state's numbers are the history's. *)
Theorem cut_stand : length (begun T0) = length (c_sent (g_up (y_g (x_core x)))) /\ (forall j, Taken T0 j <-> j < length (s_log (y_o (x_core x)))) /\
  outs ToServer T0 = c_out (g_up (y_g (x_core x))) /\ ins ToServer T0 = s_all (y_o (x_core x)) /\ outs ToClient T0 = s_out (y_o (x_core x)) /\ ins ToClient T0 = c_all (g_up (y_g (x_core x))).
Proof.
  pose proof (lrun_up _ _ _ R) as X. destruct (k_same x) as (Ka & Ks & _ & Ko). destruct (s_same x) as (Sa & So & _).
  split; [destruct (begun_sent _ _ _ _ _ X) as (us & L & -> & _); rewrite <- Ks; exact (qinsts_count _ _ _ _ L)|].
  split; [|rewrite <- (outs_state ToServer _ _ _ _ X), <- (ins_state ToServer _ _ _ _ X), <- (outs_state ToClient _ _ _ _ X), <- (ins_state ToClient _ _ _ _ X); cbn; rewrite Ka, Ko, Sa, So; auto].
  intros j. destruct (takes_log _ _ _ _ _ X) as (E & N). assert (El : length (s_log (y_o (x_core x))) = length (takes T0)) by (apply (f_equal (@length _)) in E; rewrite length_map in E; rewrite E; unfold s_of; destruct (x_shut x); reflexivity). rewrite El. unfold Taken. split.
  - intros (z & <- & I)%in_map_iff. apply In_nth_error in I as (n & Nn). rewrite (proj1 (N _ _ Nn)). apply nth_error_Some. congruence.
  - intros L. apply nth_error_Some in L. destruct (nth_error (takes T0) j) as [z|] eqn:Nn; [|destruct (L eq_refl)]. apply in_map_iff. exists z. split; [exact (proj1 (N _ _ Nn))|exact (nth_error_In _ _ Nn)].
Qed.
Theorem cut_closed : x_shut x = true -> forall a, In a [Generates; Writes ToClient; Arrives ToServer; Reads ToServer] -> Over a (k_of x, s_of x).
Proof. intros Q a I. unfold s_of. rewrite Q. destruct I as [<-|[<-|[<-|[<-|[]]]]]; cbn; auto; discriminate. Qed.
Theorem cut_ended : x_end x = true -> Over Begins_ (k_of x, s_of x) /\ Over (Arrives ToClient) (k_of x, s_of x).
Proof. intros Q. unfold k_of. rewrite Q. split; [right|left]; discriminate. Qed.
(** A request that was sent whole and that the origin had not taken when
    it closed; one that it had taken and not answered.  Both stay so
    ([HFXEnds.unread_stays], [answerless_stays]), and with [up_never]
    whatever the gateway does. *)
Theorem cut_unread q : x_shut x = true -> WrittenWhole ToServer T0 (IReq q) -> length (s_log (y_o (x_core x))) <= qi_num q -> Unread cu su T0 q.
Proof.
  intros Q W L. constructor; [exact W|rewrite (proj1 (proj2 cut_stand)); lia|]. exists (k_of x, s_of x). split; [exact (lrun_up _ _ _ R)|]. apply (cut_closed Q). cbn. auto.
Qed.
Theorem cut_answerless j : x_shut x = true -> Committed T0 j -> ~ Answered T0 j -> Answerless cu su T0 j.
Proof. intros Q C N. constructor; [exact C|exact N|]. exists (k_of x, s_of x). split; [exact (lrun_up _ _ _ R)|]. apply (cut_closed Q). cbn. auto. Qed.
(** Messages cut: octets of a message generated that were not written, or
    not come, when the one end was closed never will be. *)
Lemma some_open w (l : bytes) : outs w T0 = l -> to_go w (k_of x, s_of x) <> [] -> exists m, Generated w T0 m /\ ~ WrittenWhole w T0 m.
Proof.
  intros El N. destruct (mades_tile w _ _ _ _ (lrun_up _ _ _ R)) as (Ti & Tx). destruct (tile_at _ _ (length (outs w T0)) Ti) as (m & I & (_ & O) & _).
  - rewrite Tx, length_app. destruct (to_go w _); [destruct N; reflexivity|cbn; lia].
  - exists m. split; [exact I|]. intros [_ W]. lia.
Qed.
Lemma none_open w : to_go w (k_of x, s_of x) = [] -> forall m, Generated w T0 m -> WrittenWhole w T0 m.
Proof.
  intros N m G. split; [exact G|]. destruct (mades_tile w _ _ _ _ (lrun_up _ _ _ R)) as (Ti & Tx). rewrite N, app_nil_r in Tx. rewrite <- Tx. exact (proj2 (tiles_low _ _ _ Ti G)).
Qed.
Theorem cut_response : x_shut x = true -> s_left (y_o (x_core x)) <> [] -> exists g, In g (gens T0) /\ ~ WrittenWhole ToClient T0 (IRsp g) /\
  Never cu su T0 (fun u => WrittenWhole ToClient u (IRsp g)) /\ Never cu su T0 (fun u => ArrivedWhole ToClient u (IRsp g)) /\ Never cu su T0 (fun u => ReadThrough ToClient u (IRsp g)).
Proof.
  intros Q N. destruct (some_open ToClient _ eq_refl) as (m & G & W); [cbn; unfold s_of; rewrite Q; exact N|]. pose proof G as G'. unfold Generated, mades in G'. apply in_flat_map in G' as (e & Ie & Im). cbn [made] in Im. apply in_map_iff in Im as (g & <- & Ig).
  exists g. split; [unfold gens; apply in_flat_map; eauto|]. split; [exact W|]. exact (never_written _ _ _ _ (lrun_up _ _ _ R) ToClient _ G (cut_closed Q (Writes ToClient) ltac:(cbn; auto)) W).
Qed.
Theorem cut_request : x_shut x = true -> c_left (g_up (y_g (x_core x))) <> [] -> exists q, In q (begun T0) /\ ~ WrittenWhole ToServer T0 (IReq q) /\
  Never cu su T0 (fun u => ArrivedWhole ToServer u (IReq q)) /\ Never cu su T0 (fun u => ReadThrough ToServer u (IReq q)).
Proof.
  intros Q N. destruct (some_open ToServer _ eq_refl) as (m & G & W); [cbn; unfold k_of; destruct (x_end x); exact N|]. pose proof G as G'. unfold Generated, mades in G'. apply in_flat_map in G' as (e & Ie & Im). cbn [made] in Im. apply in_map_iff in Im as (q & <- & Iq).
  exists q. split; [unfold begun; apply in_flat_map; eauto|]. split; [exact W|]. refine (never_arrived _ _ _ _ (lrun_up _ _ _ R) ToServer _ G (cut_closed Q (Arrives ToServer) ltac:(cbn; auto)) _).
  intros A. apply W. exact (proj1 (arrived_written ToServer _ _ _ _ _ (lrun_up _ _ _ R)) A).
Qed.
Theorem cut_untaken : x_shut x = true -> c_left (g_up (y_g (x_core x))) = [] -> forall q, In q (begun T0) -> length (s_log (y_o (x_core x))) <= qi_num q -> Unread cu su T0 q.
Proof.
  intros Q N q I L. apply cut_unread; [exact Q| |exact L]. apply (none_open ToServer); [cbn; unfold k_of; destruct (x_end x); exact N|]. unfold Generated, mades. unfold begun in I. apply in_flat_map in I as (e & Ie & I). apply in_flat_map. exists e. split; [exact Ie|]. cbn [made]. apply in_map. exact I.
Qed.
End Closed.

(** ** Given up, and used after that *)
Theorem not_kept t u x a x' i i' n es ns : RTAbort.Run jobs t u x -> In (NDrop i' n) u -> acts jobs a x = Some (x', es, ns) -> es = [ERelay i n] \/ es = [EReplace i n] ->
  exists d0 h, LRun F cut_program cu su d0 h (hist_st x') /\ evs (tell [] h) = t ++ es /\ nts (tell [] h) = u ++ ns /\ ~ Kept F h.
Proof.
  intros Rn Iu S Es. destruct (cut_history _ _ _ Rn) as (d0 & h & R & E1 & E2). assert (U : Unmarked (x_core x)).
  { clear -Rn. induction Rn as [x B|t u x a x' es ns _ U S]; [|exact (act_unmarked _ _ _ _ _ S U)]. unfold begin in B. destruct (start jobs) as [y|] eqn:S; [|discriminate B]. injection B as <-. unfold start in S. destruct (mux_client jobs); [|discriminate]. destruct gate_link; [|discriminate]. injection S as <-. split; reflexivity. }
  destruct (go_act d0 h x a x' es ns R U S) as (l & (h' & R' & E & _) & L1 & L2). exists d0, (h ++ h'). split; [exact R'|]. rewrite tell_app, evs_app, nts_app. cbn [app]. rewrite E, E1, E2, L1, L2. split; [reflexivity|]. split; [reflexivity|]. intros K.
  (* the hand that was given up *)
  rewrite <- E2 in Iu. apply (note_in h) in Iu as (a1 & e & b1 & Eh & Ie). destruct e as [e|k|k i0]; cbn [note_of] in Ie; [destruct e as [|[| |] ?| | | | |]; try contradiction Ie; destruct Ie as [Ie|[]]; discriminate Ie|contradiction Ie|].
  destruct (nth_error _ k) as [[c1 f1 p1 q1 [n1 r1|]]|] eqn:N1; try contradiction Ie. destruct Ie as [Ie|[]]. injection Ie as -> ->. set (hd1 := mkHand c1 f1 p1 q1 (Read n r1)) in *.
  (* the hand that is used *)
  assert (G : exists b2 e2 c2, h' = b2 ++ LDo F e2 :: c2 /\ In (match es with z :: _ => z | [] => EOwn 0 end) (ev_of (does_ F (h ++ b2)) e2)).
  { assert (I : In (inl (match es with z :: _ => z | [] => EOwn 0 end)) (tell h h')).
    { rewrite E. rewrite <- L1 in *. clear -Es. destruct l as [|[z|z] l]; cbn in *; destruct Es as [Es|Es]; try discriminate Es; try (injection Es as -> _; left; reflexivity).
      - right. induction l as [|[y|y] l IH]; cbn in *; try discriminate Es; [injection Es as -> _; left; reflexivity|right; exact (IH Es)].
      - right. induction l as [|[y|y] l IH]; cbn in *; try discriminate Es; [injection Es as -> _; left; reflexivity|right; exact (IH Es)]. }
    destruct (tell_from _ _ _ I) as (b2 & e2 & c2 & E3 & I3). unfold tell_one in I3. apply in_app_or in I3 as [I3|I3]; [|apply in_map_iff in I3 as (? & I3 & _); discriminate I3]. apply in_map_iff in I3 as (z & Ez & I3). injection Ez as ->.
    destruct e2 as [e2|?|? ?]; try destruct I3. exists b2, e2, c2. split; [exact E3|exact I3]. }
  destruct G as (b2 & e2 & c2 & E3 & I3). assert (D : does_ F (h ++ h') = does_ F (h ++ b2) ++ e2 :: does_ F c2) by (rewrite E3, app_assoc, does_app; reflexivity).
  assert (V : exists i1 a0 src k2 hd2 r2, e2 = PGive (F := F) (DGive i1 a0) [src] /\ named src = Some k2 /\ nth_error (picks (does_ F (h ++ b2))) k2 = Some hd2 /\ h_view hd2 = Read n r2).
  { destruct Es as [->| ->]; (destruct e2 as [| e srcs| |c e|c e src| |]; cbn [ev_of] in I3; try contradiction I3;
      [destruct e as [m|i1 a0|i1 a0]; try contradiction I3; destruct srcs as [|[|k2|k2] [|? ?]]; try contradiction I3; [destruct I3 as [I3|[]]; discriminate I3|..]; destruct (nth_error (picks _) k2) as [[c3 f3 p3 q3 [n3 r3|]]|] eqn:N2; try contradiction I3; destruct I3 as [I3|[]]; try discriminate I3; injection I3 as -> ->;
        eexists _, _, _, k2, _, r3; (split; [reflexivity|]); (split; [reflexivity|]); (split; [exact N2|reflexivity])
      |destruct e; try contradiction I3; cbn in I3; [destruct I3 as [I3|[]]; discriminate I3|destruct I3 as [I3|[]]; discriminate I3|apply in_map_iff in I3 as (? & I3 & _); discriminate I3]
      |destruct e; try contradiction I3; destruct src as [k2|]; [|contradiction I3]; destruct (nth_error (holds _) k2) as [[? ?]|]; [destruct I3 as [I3|[]]; discriminate I3|contradiction I3]]). }
  destruct V as (i1 & a0 & src & k2 & hd2 & r2 & -> & Nm & N2 & V2).
  assert (M1 : nth_error (picks (does_ F (h ++ h'))) k = Some hd1) by (rewrite Eh, <- app_assoc, does_app, (proj1 (proj2 (records_kept F _ _))); apply nth_kept; exact N1).
  assert (M2 : nth_error (picks (does_ F (h ++ h'))) k2 = Some hd2) by (rewrite D, (proj1 (proj2 (records_kept F _ _))); apply nth_kept; exact N2).
  pose proof (l_erase _ _ _ _ _ _ _ R') as P'. pose proof (one_up_ d0 _ _ R' _ _ M1) as C1. pose proof (one_up_ d0 _ _ R' _ _ M2) as C2.
  destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ P' M1 eq_refl) as (z1 & g1 & Q1). destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ P' M2 V2) as (z2 & g2 & Q2). rewrite C1 in Q1. rewrite C2, Q1 in Q2. injection Q2 as _ _ Ea _ _.
  assert (Eq : h ++ h' = a1 ++ LDrop F k i' :: (b1 ++ h')) by (rewrite Eh, <- app_assoc; reflexivity). apply (K _ _ _ Eq). exists (false, (i1, a0)), src, k2. split; [|split; [exact Nm|exists hd1, hd2; split; [exact M1|split; [exact M2|split; [congruence|exact Ea]]]]].
  rewrite E3, !does_app. unfold gives. rewrite !flat_map_app. apply in_or_app. right. apply in_or_app. right. left. reflexivity.
Qed.
End Lift.
