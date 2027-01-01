(** * FS-IV, FS62 to FS64: what an HTTP/1.1 server has been given, and
      what its answers may go by

    The events of the server ([FSLocal.sevs]) are nearly what it has been
    given and has done.  Nearly: where it has read the header section of a
    request, [HFXRun.XsHead] names the whole request, the content with it,
    and the content may not have come ([HFSeq.HeadOf] asks nothing of it).
    So a rule on [sevs] can look ahead ([FSH1Early.label_leak]).

    - [shown]: an event with no more than the header section in it;
      [view1 d]: the view of a server configured as [d], whatever the
      client is configured to.  The octets that have come are all in it
      ([XsArrive]), read or not;
    - [same_state]: what is seen gives the server's state, up to the
      content named in advance; [came]: and the octets that have come;
    - [acts_local]: the acts of answering, writing and closing are
      possible after the one execution if after the other, and so is every
      act where the two name the same content;
    - [view1_lawful]: so all of [FSEarly] is there for HTTP/1.1.

    FS64, what there is when each kind of answer is decided:

    - [answer_kind]: [WholeRequest]: the whole request had come.
      [Refusing]: a request had begun and the status was permitted on what
      had come.  [Waiting]: nothing of a request had come and the wait had
      run out.  [early_kind]: before the content, the header section had
      come;
    - a 408 is given by the configuration and the octets that have come
      ([HFServerConn.k_late]); no clock is modelled, and a clock is a part
      of what relates [v_seen] to the acts ([FSEarly.independent_iff]).

    The duties:

    - [duty1 L si d]: what a server owes at level [L] under the reading
      [si], the duty on an actual HEAD with it ([FSInterp.HeadJoint]);
    - [conf_blind]: the server's own part goes by what is seen;
      [duty1_stable]: what comes breaks neither.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response RRole H1Ser RSer HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HSRefuse TRStandard HSDInterp HSDZero HSDLate HSDH1 HSDWireSem FSHead FSLocal FSInterp FSOrder FSEarly.
Import ListNotations. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The view *)
Definition head_only (q : request) : request := mkRequest (req_method q) (req_target q) (req_version q) (req_fields q) [] [].
Definition shown (e : xev) : xev := match e with XsHead i q => XsHead i (head_only q) | XsDrop i q => XsDrop i (head_only q) | _ => e end.
Definition arrives (e : xev) : bool := match e with XsArrive _ | XsEnd _ => true | _ => false end.
Definition act1 (e : xev) : bool := server_ev e && negb (arrives e).
Definition runs1 (d : scfg) (t : list xev) : Prop := exists c b, XRun c d t b.
Definition seen1 (t : list xev) : list xev := map shown (sevs t).
Definition view1 (d : scfg) : view := View xev xev (runs1 d) act1 seen1 shown act1.
Lemma runs1_front d a b : runs1 d (a ++ b) -> runs1 d a.
Proof. intros (c & s & R). destruct (xrun_split _ _ _ _ _ R) as (s0 & R0 & _). now exists c, s0. Qed.
Lemma runs1_replay d t : runs1 d t <-> exists c, XRun c d t (replay t).
Proof. split; [intros (c & b & R); pose proof (xrun_state _ _ _ _ R) as ->; eauto|intros (c & R); eexists; eauto]. Qed.
Lemma seen1_app a b : seen1 (a ++ b) = seen1 a ++ seen1 b. Proof. unfold seen1. now rewrite sevs_app, map_app. Qed.
Lemma seen1_one e : seen1 [e] = if server_ev e then [shown e] else []. Proof. unfold seen1. rewrite sevs_one. destruct (server_ev e); reflexivity. Qed.
Theorem view1_lawful d : Lawful (view1 d).
Proof.
  constructor; cbn [view1 v_run v_act v_seen v_did v_mine].
  - exists (mkCcfg RoleUA true Must), jfresh. constructor.
  - apply runs1_front.
  - reflexivity.
  - intros h e _ A. rewrite seen1_app, seen1_one. apply andb_true_iff in A as [-> _]. reflexivity.
  - intros h e _ A. rewrite seen1_app, seen1_one. destruct (server_ev e) eqn:S; [right|left; apply app_nil_r]. exists (shown e). split; [reflexivity|]. unfold act1 in *. rewrite S in A. destruct e; cbn in *; try discriminate S; try discriminate A; reflexivity.
  - intros e A. destruct e; try discriminate A; reflexivity.
Qed.

(** ** The state *)
Definition mode_shown (m : smode) : smode := match m with Bodying q => Bodying (head_only q) | _ => m end.
Definition set_mode (s : sconn) (m : smode) : sconn := mkSconn (s_all s) (s_in s) (s_end s) (s_log s) m (s_due s) (s_done s) (s_said s) (s_out s) (s_left s) (s_write s) (s_pre s).
Definition known1 (s : sconn) : sconn := set_mode s (mode_shown (s_mode s)).
Lemma known_step e s s' : known1 s = known1 s' -> known1 (sapply e s) = known1 (sapply (shown e) s').
Proof.
  destruct s as [a1 a2 a3 a4 m a5 a6 a7 a8 a9 b1 b2], s' as [a1' a2' a3' a4' m' a5' a6' a7' a8' a9' b1' b2']. unfold known1, set_mode. cbn. intros E. injection E as -> -> -> -> Em -> -> -> -> -> -> ->.
  destruct e; cbn; try (now rewrite Em); try reflexivity; destruct cl; cbn; now rewrite ?Em.
Qed.
Lemma known_replay l : known1 (sreplay l) = known1 (sreplay (map shown l)).
Proof. induction l as [|e l IH] using rev_ind; [reflexivity|]. rewrite map_app. cbn [map]. rewrite !sreplay_snoc. now apply known_step. Qed.
Theorem same_state l l' : map shown l = map shown l' -> known1 (sreplay l) = known1 (sreplay l').
Proof. intros E. now rewrite known_replay, E, <- known_replay. Qed.
Record Alike (s s' : sconn) : Prop := {
  al_all : s_all s = s_all s'; al_in : s_in s = s_in s'; al_end : s_end s = s_end s'; al_log : s_log s = s_log s'; al_mode : mode_shown (s_mode s) = mode_shown (s_mode s');
  al_due : s_due s = s_due s'; al_done : s_done s = s_done s'; al_said : s_said s = s_said s'; al_out : s_out s = s_out s'; al_left : s_left s = s_left s'; al_write : s_write s = s_write s'; al_pre : s_pre s = s_pre s' }.
Lemma alike_is s s' : known1 s = known1 s' <-> Alike s s'.
Proof.
  destruct s, s'. unfold known1, set_mode. cbn. split; [intros E; injection E as; constructor; assumption|intros []; cbn in *; now subst; f_equal].
Qed.
Corollary same_alike l l' : map shown l = map shown l' -> Alike (sreplay l) (sreplay l').
Proof. intros E. apply alike_is. now apply same_state. Qed.
(** The octets that have come, in order, read or not. *)
Definition came (v : list xev) : bytes := concat (map (fun e => match e with XsArrive y => y | _ => [] end) v).
Theorem came_all t : s_all (snd (replay t)) = came (seen1 t).
Proof.
  rewrite replay_server. unfold seen1. induction (sevs t) as [|e l IH] using rev_ind; [reflexivity|]. rewrite sreplay_snoc, map_app. unfold came in *. rewrite map_app, concat_app, <- IH. cbn [map concat]. rewrite app_nil_r.
  destruct e; cbn; rewrite ?app_nil_r; reflexivity.
Qed.

(** ** The same acts *)
Lemma bodying_shown m q : mode_shown m = Bodying (head_only q) -> exists q', m = Bodying q' /\ head_only q' = head_only q.
Proof. destruct m; cbn; try discriminate. intros E. injection E as E1 E2 E3 E4. eexists. split; [reflexivity|]. unfold head_only. congruence. Qed.
Lemma not_bodying s s' : Alike s s' -> (forall q, s_mode s <> Bodying q) -> s = s'.
Proof. intros [] N. destruct s as [? ? ? ? m], s' as [? ? ? ? m']. cbn in *. subst. f_equal. destruct m, m'; cbn in *; try congruence; now destruct (N q). Qed.
(** Of its request it says no more than has come. *)
Definition settles (e : xev) : bool := match e with XsTake _ _ _ _ _ _ | XsDrop _ _ => true | _ => false end.
Lemma act_same d e s s' k k' : Alike s s' -> act1 e = true -> settles e = false \/ s = s' -> SOccurs d e s -> xfacts e (k, s) -> SOccurs d e s' /\ xfacts e (k', s').
Proof.
  intros A Ac [S|<-] O F.
  2: { split; [exact O|]. destruct e; try discriminate Ac; exact F. }
  destruct e; try discriminate Ac; try discriminate S; cbn [SOccurs xfacts snd] in *.
  - destruct O as (W & M & H). assert (s = s') as <- by (apply not_bodying; [exact A|congruence]). auto.
  - destruct O as (W & O). assert (s = s') as <-.
    { apply not_bodying; [exact A|]. destruct O as [(M & _)|(M & _)]; [congruence|exact M]. }
    auto.
  - destruct A, s, s'. cbn in *. subst. exact (conj O F).
  - destruct A, s, s'. cbn in *. subst. exact (conj O F).
  - destruct A, s, s'. cbn in *. subst. destruct O as (O1 & O2 & O3 & O4 & q & kd & M & O5 & O6 & O7 & O8 & O9). rewrite M in al_mode0. cbn in al_mode0. symmetry in al_mode0. apply bodying_shown in al_mode0 as (q' & M' & Eq).
    unfold head_only in Eq. injection Eq as E1 _ E3 _. destruct F as (F1 & F2 & F3 & F4 & F5 & q0 & M0 & F6). rewrite M in M0. injection M0 as <-. split.
    + do 4 (split; [assumption|]). exists q', kd. rewrite E1, E3. auto 10.
    + do 5 (split; [assumption|]). exists q'. rewrite E1. auto.
  - destruct A, s, s'. cbn in *. subst. exact (conj O F).
  - destruct A, s, s'. cbn in *. subst. split; [first [exact O|reflexivity]|exact F].
  - destruct A, s, s'. cbn in *. subst. split; [first [exact O|reflexivity]|exact F].
Qed.
Theorem acts_local d c h1 b1 h2 e : XRun c d (h1 ++ [e]) b1 -> runs1 d h2 -> seen1 h1 = seen1 h2 -> act1 e = true ->
  settles e = false \/ s_mode (snd (replay h1)) = s_mode (snd (replay h2)) -> runs1 d (h2 ++ [e]).
Proof.
  intros R1 R2 E A S. apply runs1_replay in R2 as (c2 & R2). exists c2, (xapply e (replay h2)). apply (XR_step _ _ _ _ _ _ R2).
  apply xrun_last in R1 as (b0 & R0 & St). pose proof (xrun_state _ _ _ _ R0) as ->. destruct St as (O & _ & F). pose proof (same_alike _ _ E) as Al. rewrite <- !replay_server in Al.
  assert (Se : server_ev e = true) by (unfold act1 in A; now apply andb_true_iff in A). unfold Occurs in O. rewrite Se in O. destruct O as (O & _).
  destruct (replay h1) as [k1 s1] eqn:E1. destruct (replay h2) as [k2 s2] eqn:E2. cbn [fst snd] in *.
  assert (S' : settles e = false \/ s1 = s2) by (destruct S as [S|S]; [now left|right; destruct Al, s1, s2; cbn in *; now subst]).
  destruct (act_same d e s1 s2 k1 k2 Al A S' O F) as [O2 F2]. split; [|split; [reflexivity|exact F2]]. unfold Occurs. rewrite Se. cbn [fst snd]. split; [exact O2|].
  assert (Q : s_all (sapply e s2) = s_all s2 /\ s_end (sapply e s2) = s_end s2) by (destruct e; try discriminate A; split; reflexivity). destruct Q as [-> ->]. split; [|apply fin_same].
  destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R2)) as (_ & _ & Bg & _). exact Bg.
Qed.

(** ** FS64: what there is when an answer is decided *)
Inductive answer_kind (d : scfg) (x : bytes) : entry -> Prop :=
| WholeRequest q r cl : Req lenient_req x q r cl -> answer_kind d x (Took q)
| Refusing e st m : MayRefuse d e x st m -> answer_kind d x (Refused st m)
| Waiting m : blank x = true -> k_late d x -> answer_kind d x (Idled m).
Theorem taken_kind d l h1 i en a z md b h2 : SLocal d l -> l = h1 ++ XsTake i en a z md b :: h2 -> answer_kind d (s_in (sreplay h1)) en.
Proof.
  intros S ->. destruct (slocal_at _ _ _ _ S) as (_ & (_ & R & E) & _). destruct en as [q|st m|m].
  - inversion R; subst; econstructor; eassumption.
  - inversion E; subst; econstructor; eassumption.
  - inversion E; subst. now constructor.
Qed.
(** An answer is to an entry that was taken by then, and there was what
    its kind says. *)
Theorem answered_kind d c h i gs cl b : XRun c d (h ++ [XsAnswer i gs cl]) b -> exists h1 en a z md du h2, sevs h = h1 ++ XsTake i en a z md du :: h2 /\ answer_kind d (s_in (sreplay h1)) en.
Proof.
  intros R. pose proof (run_ends_of _ _ _ _ R) as (_ & S & _). rewrite sevs_app in S. cbn in S. apply every_snoc in S as (S & _ & _ & F). destruct F as (_ & _ & _ & en & N & _). cbn [snd] in N.
  destruct (taken_local _ _ _ _ S N) as (h1 & a & z & md & du & h2 & E). exists h1, en, a, z, md, du, h2. split; [exact E|exact (taken_kind _ _ _ _ _ _ _ _ _ _ S E)].
Qed.
(** Before the content: the header section has come. *)
Theorem early_kind d c h g cl b : XRun c d (h ++ [XsEarly g cl]) b -> exists h1 i q h2, sevs h = h1 ++ XsHead i q :: h2 /\ HeadOf (s_in (sreplay h1)) q /\ s_mode (sreplay (sevs h)) = Bodying q.
Proof.
  intros R. pose proof (run_ends_of _ _ _ _ R) as (_ & S & _). rewrite sevs_app in S. cbn in S. apply every_snoc in S as (S & _ & (_ & _ & _ & _ & q & k & M & _) & _). revert M S. generalize (sevs h) as l. clear.
  induction l as [|e l IH] using rev_ind; intros M S; [discriminate M|]. apply every_snoc in S as (S & Se & O & _). rewrite sreplay_snoc in M |- *.
  assert (Before : s_mode (sreplay l) = Bodying q -> exists h1 i q0 h2, l ++ [e] = h1 ++ XsHead i q0 :: h2 /\ HeadOf (s_in (sreplay h1)) q0 /\ Bodying q = Bodying q0).
  { intros M0. destruct (IH M0 S) as (h1 & i & q0 & h2 & -> & H & E). exists h1, i, q0, (h2 ++ [e]). split; [now rewrite <- app_assoc|]. split; [exact H|]. now rewrite <- M0. }
  rewrite M. enough (X : exists h1 i q0 h2, l ++ [e] = h1 ++ XsHead i q0 :: h2 /\ HeadOf (s_in (sreplay h1)) q0 /\ Bodying q = Bodying q0) by exact X.
  destruct e; try discriminate Se; cbn [sapply s_mode SOccurs] in *; try (exact (Before M)); try discriminate M.
  - destruct O as (_ & Rd & _). subst m. inversion Rd; subst; intuition discriminate.
  - injection M as ->. exists l, i, q, []. destruct O as (_ & _ & H). auto.
  - destruct O as (_ & [(_ & _ & ->)|(_ & _ & ->)]); discriminate M.
  - match type of M with (if ?b then _ else _) = _ => destruct b end; [discriminate M|exact (Before M)].
  - match type of M with (if ?b then _ else _) = _ => destruct b end; [discriminate M|exact (Before M)].
Qed.

(** ** The duties *)
Lemma shown_at l l' n e : map shown l = map shown l' -> nth_error l n = Some e -> exists e', nth_error l' n = Some e' /\ shown e = shown e' /\ map shown (firstn n l) = map shown (firstn n l').
Proof.
  intros E N. assert (X : nth_error (map shown l) n = Some (shown e)) by (rewrite nth_error_map, N; reflexivity). rewrite E, nth_error_map in X. destruct (nth_error l' n) as [e'|]; [|discriminate X]. injection X as X. exists e'. split; [reflexivity|]. split; [now symmetry|]. now rewrite <- !firstn_map, E.
Qed.
Lemma every_shown (P : list xev -> xev -> Prop) l l' : (forall h h' e e', map shown h = map shown h' -> shown e = shown e' -> P h e -> P h' e') -> map shown l = map shown l' -> Every P l -> Every P l'.
Proof. intros T E H n e N. destruct (shown_at _ _ _ _ (eq_sym E) N) as (e' & N' & Q & F). exact (T _ _ _ _ (eq_sym F) (eq_sym Q) (H n e' N')). Qed.
Lemma shown_fix e e' : settles e = false \/ (exists i en a z m b, e = XsTake i en a z m b) -> (forall i q, e <> XsHead i q) -> shown e' = e -> e' = e.
Proof. intros S H E. destruct e'; cbn in E; try exact E; subst e; [now destruct (H i (head_only q))|]. destruct S as [S|(i' & en & a & z & m & b & S)]; discriminate S. Qed.
Lemma gens_shown l : gens (map shown l) = gens l.
Proof. unfold gens. induction l as [|e l IH]; [reflexivity|]. cbn [map flat_map]. rewrite IH. destruct e; reflexivity. Qed.
Lemma split_shown l l' h1 i en a z md b h2 : map shown l = map shown l' -> l = h1 ++ XsTake i en a z md b :: h2 -> exists h1' h2', l' = h1' ++ XsTake i en a z md b :: h2' /\ map shown h1 = map shown h1'.
Proof.
  intros E ->. rewrite map_app in E. cbn [map shown] in E. symmetry in E. apply map_eq_app in E as (h1' & r & -> & E1 & E2). apply map_eq_cons in E2 as (e' & h2' & -> & E2 & _). assert (e' = XsTake i en a z md b) as -> by (destruct e'; cbn in E2; congruence). eauto.
Qed.
Lemma zero_shown h h' j : map shown h = map shown h' -> Zero h j -> Zero h' j.
Proof. intros E (h1 & m & a & z & md & b & h2 & Eh & Z). destruct (split_shown _ _ _ _ _ _ _ _ _ _ E Eh) as (h1' & h2' & E' & Q). exists h1', m, a, z, md, b, h2'. split; [exact E'|]. now rewrite <- (al_in _ _ (same_alike _ _ Q)). Qed.
Lemma unheard_shown h h' j : map shown h = map shown h' -> Unheard h j -> Unheard h' j.
Proof. intros E U. unfold Unheard in *. pose proof (same_alike _ _ E) as Al. now rewrite <- (al_log _ _ Al), <- (al_in _ _ Al). Qed.
Lemma idle_shown z h h' e e' : map shown h = map shown h' -> shown e = shown e' -> IdleStep z h e -> IdleStep z h' e'.
Proof.
  intros E Q. assert (An : forall j gs w, e' = XsAnswer j gs w -> e = XsAnswer j gs w) by (intros j gs w ->; destruct e; cbn in Q; congruence). destruct z; cbn [IdleStep]; auto.
  - intros H j gs w Ee Z. exact (H j gs w (An _ _ _ Ee) (zero_shown _ _ _ (eq_sym E) Z)).
  - intros H j gs w Ee Z. exact (H j gs w (An _ _ _ Ee) (zero_shown _ _ _ (eq_sym E) Z)).
  - intros H j gs w Ee Z. exact (H j gs w (An _ _ _ Ee) (unheard_shown _ _ _ (eq_sym E) Z)).
  - intros H v g -> [S1 S2] U. assert (e = XsWrite v) as -> by (destruct e; cbn in Q; congruence). apply (H v g eq_refl); [|exact (unheard_shown _ _ _ (eq_sym E) U)].
    split; [now rewrite <- gens_shown, E, gens_shown|]. now rewrite (al_out _ _ (same_alike _ _ E)).
Qed.
Lemma refusal_shown d h h' e e' : map shown h = map shown h' -> shown e = shown e' -> RefusalStep d (sreplay h) (sreplay (h ++ [e])) -> RefusalStep d (sreplay h') (sreplay (h' ++ [e'])).
Proof.
  intros E Q H a La. pose proof (same_alike _ _ E) as A1. assert (A2 : Alike (sreplay (h ++ [e])) (sreplay (h' ++ [e']))) by (apply same_alike; rewrite !map_app, E; cbn; now rewrite Q).
  rewrite <- (al_in _ _ A1). apply H. now rewrite (al_log _ _ A1), (al_log _ _ A2).
Qed.
Lemma bare_shown l l' : map shown l = map shown l' -> Bare l -> Bare l'.
Proof.
  intros E Ba g h1 en a z md b h2 Ig El. destruct (split_shown _ _ _ _ _ _ _ _ _ _ (eq_sym E) El) as (h1' & h2' & E' & Q). rewrite <- gens_shown, <- E, gens_shown in Ig. rewrite (al_in _ _ (same_alike _ _ Q)). exact (Ba g h1' en a z md b h2' Ig E').
Qed.
Theorem conf_blind L si d h h' : runs1 d h' -> seen1 h' = seen1 h -> ServerConf L si d (sevs h) -> ServerConf L si d (sevs h').
Proof.
  intros R E (S1 & S2 & _ & S4 & S5 & S6). apply runs1_replay in R as (c & R). symmetry in E. split; [exact S1|]. split; [exact S2|]. split; [exact (proj1 (proj2 (proj1 (run_ends _ _ _) R)))|].
  split; [refine (every_shown _ _ _ _ E S4); intros; eapply refusal_shown; eassumption|]. split; [refine (every_shown _ _ _ _ E S5); intros; eapply idle_shown; eassumption|]. destruct (head_of si); try exact I. exact (bare_shown _ _ E S6).
Qed.
Definition duty1 (L : lvl) (si : sreading) (d : scfg) (t : list xev) : Prop := ServerConf L si d (sevs t) /\ HeadJoint (head_of si) t.

(** *** What comes breaks neither *)
Lemma arrival_state e s : arrives e = true -> s_log (sapply e s) = s_log s /\ s_out (sapply e s) = s_out s /\ s_write (sapply e s) = s_write s /\ s_mode (sapply e s) = s_mode s.
Proof. destruct e; try discriminate; auto. Qed.
Lemma conf_arrival L si d t e : runs1 d (t ++ [e]) -> arrives e = true -> ServerConf L si d (sevs t) -> ServerConf L si d (sevs (t ++ [e])).
Proof.
  intros R A (S1 & S2 & _ & S4 & S5 & S6). assert (Se : server_ev e = true) by (destruct e; try discriminate A; reflexivity). apply runs1_replay in R as (c & R). pose proof (proj1 (proj2 (proj1 (run_ends _ _ _) R))) as S3.
  rewrite sevs_app, sevs_one, Se in *. split; [exact S1|]. split; [exact S2|]. split; [exact S3|]. split; [|split].
  - apply every_snoc. split; [exact S4|]. intros a La. rewrite sreplay_snoc, (proj1 (arrival_state _ _ A)) in La. exfalso. apply (f_equal (@List.length _)) in La. rewrite length_app in La. cbn in La. lia.
  - apply every_snoc. split; [exact S5|]. destruct (idle_of si); cbn; try exact I; intros; subst; discriminate A.
  - destruct (head_of si); try exact I. cbn [HeadLocal] in *. intros g h1 en a z md b h2 Ig El. apply split_end in El as [(_ & -> & _)|(h2' & _ & El)]; [discriminate A|]. apply (S6 g h1 en a z md b h2'); [|exact El].
    unfold gens in *. rewrite flat_map_app in Ig. apply in_app_or in Ig as [Ig|Ig]; [exact Ig|]. destruct e; try discriminate A; destruct Ig.
Qed.
(** An arrival may be left out where only the client acts after it. *)
Lemma client_only b : sevs b = [] -> kevs b = b /\ forall e, In e b -> server_ev e = false.
Proof.
  intros E. assert (F : forall e, In e b -> server_ev e = false).
  { intros e I0. destruct (server_ev e) eqn:S; [|reflexivity]. assert (X : In e (sevs b)) by (apply filter_In; auto). rewrite E in X. destruct X. }
  split; [|exact F]. clear E. induction b as [|e b IH]; [reflexivity|]. unfold kevs in *. cbn [filter]. rewrite (F e (or_introl eq_refl)). cbn [negb]. rewrite IH; [reflexivity|]. intros x I0. apply F. now right.
Qed.
Lemma without_arrival c d a e b : arrives e = true -> sevs b = [] -> XRun c d (a ++ e :: b) (replay (a ++ e :: b)) -> XRun c d (a ++ b) (replay (a ++ b)).
Proof.
  intros A Eb R. assert (Se : server_ev e = true) by (destruct e; try discriminate A; reflexivity). apply run_ends in R as (K & S & N). apply run_ends. change (e :: b) with ([e] ++ b) in *. rewrite !kevs_app, !sevs_app, sevs_one, kevs_one, Se, Eb, ?app_nil_r in *. cbn [app] in K. split; [exact K|]. split; [exact (every_front _ _ _ S)|].
  pose proof (proj2 (client_only _ Eb)) as Cl. clear K S Eb. revert N Cl. induction b as [|x b IH] using rev_ind; intros N Cl; [rewrite app_nil_r; exact (every_front _ _ _ N)|]. assert (Cx : server_ev x = false) by (apply Cl, in_or_app; right; now left).
  assert (Cb : forall y, In y b -> server_ev y = false) by (intros y I0; apply Cl, in_or_app; now left). assert (Eb : sevs b = []) by (clear - Cb; induction b as [|y b IH]; [reflexivity|]; unfold sevs in *; cbn; rewrite (Cb y (or_introl eq_refl)); apply IH; intros z I0; apply Cb; now right).
  unfold Net in *. rewrite !app_assoc in N. rewrite app_assoc. apply every_snoc in N as (N & Nx). rewrite <- app_assoc in N. apply every_snoc. split; [exact (IH N Cb)|].
  unfold Carried in *. rewrite Cx in *. rewrite !replay_ends in *. cbn [fst snd] in *. rewrite !kevs_app, !sevs_app, kevs_one, sevs_one, Se, Eb, ?app_nil_r in *. cbn [app] in Nx. rewrite sreplay_snoc in Nx. destruct (arrival_state e (sreplay (sevs a)) A) as (_ & E2 & E3 & _). unfold WriteEnded in *. rewrite E2, E3 in Nx. exact Nx.
Qed.
Lemma joint_arrival h a e b : arrives e = true -> HeadJoint h (a ++ b) -> HeadJoint h (a ++ e :: b).
Proof.
  intros A J. assert (G : gens (a ++ e :: b) = gens (a ++ b)) by (rewrite !gens_app; unfold gens; cbn; destruct e; try discriminate A; reflexivity).
  assert (C : c_sent (fst (replay (a ++ e :: b))) = c_sent (fst (replay (a ++ b)))) by (rewrite !replay_client; change (e :: b) with ([e] ++ b); rewrite !kevs_app, kevs_one; destruct e; try discriminate A; reflexivity).
  assert (O : outs ToClient (a ++ e :: b) = outs ToClient (a ++ b)) by (unfold outs; rewrite !flat_map_app; cbn; destruct e; try discriminate A; reflexivity).
  destruct h; try exact J; intros g q I0 N M; rewrite G in I0; rewrite C in N; specialize (J g q I0 N M); [|exact J]. unfold SentHead in *. now rewrite O.
Qed.
Lemma last_arrival l e h : arrives e = true -> seen1 h = l ++ [e] -> exists a b, h = a ++ e :: b /\ seen1 a = l /\ sevs b = [].
Proof.
  intros A E. unfold seen1 in E. apply map_eq_app in E as (l1 & l2 & E & E1 & E2). apply map_eq_cons in E2 as (x & l3 & -> & E2 & E3). apply map_eq_nil in E3 as ->. assert (x = e) as -> by (destruct x; cbn in E2; subst e; try discriminate A; reflexivity).
  destruct (part_split _ _ _ _ _ E) as (a & b & -> & Ea & Eb). exists a, b. split; [reflexivity|]. split; [unfold seen1, sevs; now rewrite Ea|exact Eb].
Qed.
Theorem duty1_stable L si d : Stable (view1 d) (duty1 L si d).
Proof.
  intros h e R A S h' R' E. cbn [view1 v_run v_seen v_act] in *. rewrite seen1_app, seen1_one in E. destruct (server_ev e) eqn:Se; [|rewrite app_nil_r in E; exact (S h' R' E)].
  assert (Ae : arrives e = true) by (unfold act1 in A; rewrite Se in A; cbn in A; now apply negb_false_iff in A). assert (shown e = e) as Sh by (destruct e; try discriminate Ae; reflexivity). rewrite Sh in E.
  destruct (last_arrival _ _ _ Ae E) as (a & b & -> & Ea & Eb). pose proof R' as R2. apply runs1_replay in R2 as (c & R2).
  assert (R3 : runs1 d (a ++ b)) by (apply runs1_replay; exists c; exact (without_arrival _ _ _ _ _ Ae Eb R2)). assert (E3 : seen1 (a ++ b) = seen1 h) by (rewrite seen1_app; unfold seen1 at 2; rewrite Eb; cbn; now rewrite app_nil_r).
  destruct (S (a ++ b) R3 E3) as (C & J). split; [|exact (joint_arrival _ _ _ _ Ae J)].
  assert (Ra : runs1 d (a ++ [e])) by (apply (runs1_front _ _ b); rewrite <- app_assoc; exact R'). rewrite sevs_app, Eb, app_nil_r in C. pose proof (conf_arrival _ _ _ _ _ Ra Ae C) as X. change (e :: b) with ([e] ++ b). rewrite app_assoc, sevs_app, Eb, app_nil_r. exact X.
Qed.
