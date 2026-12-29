(** * SD-2.0-III: executions that keep what the gateway commits to (SD2-23, SD2-24)

    An execution is a list of steps: steps on the way up, of any system;
    commitments of the gateway; octets that it puts to an exchange; and
    the client's reading.  No step is ruled out for being wrong: the
    gateway commits to anything at any time and puts any octets that it
    has read ([commit_any]).

    - [tale_of]: the history of an execution, read off step by step.
      [commits_kept]: its commitments are those of the steps, none more
      and none less, in order.  [exec_happened]: it is a history.
    - [serve_core]: the core holds exactly if five things are so of the
      execution: the way up was right, the octets put are the exchange's
      own, what was made was made of its response, what is said of the
      sources is so, and every exchange lives. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFXRun HFXInst XOneView TREnd TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRSync TRApart TRWhen TRCore TRDown TRPlace TRFree.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma in_slice {A} x n (l : list A) a : In a (slice x n l) <-> exists p, x <= p < x + n /\ nth_error l p = Some a.
Proof.
  unfold slice. split.
  - intros I. apply In_nth_error in I as (y & E). rewrite nth_error_firstn in E. destruct (y <? n) eqn:L; [|discriminate E]. apply Nat.ltb_lt in L. rewrite nth_error_skipn in E. exists (x + y). split; [lia|exact E].
  - intros (p & L & E). apply (nth_error_In _ (p - x)). rewrite nth_error_firstn, (proj2 (Nat.ltb_lt _ _)) by lia. rewrite nth_error_skipn. now replace (x + (p - x)) with p by lia.
Qed.

Section Serve.
(** The octets of the connection to the client, and how the client takes
    the first response to its [j]-th request off what it has: its kind and
    its length. *)
Context {B : Type}.
Variable parse : nat -> list B -> option (bool * nat).
(** Whatever happens on the way up. *)
Context {U : Type}.
Variables (u0 : U) (ustep : U -> turn -> U -> Prop).
Inductive URun : U -> hist -> Prop :=
| Ur_start : URun u0 []
| Ur_more u h x u' : URun u h -> ustep u x u' -> URun u' (h ++ [x]).
Definition quiet (a : act) : Prop := match a with Copy _ _ _ _ | Fresh _ _ => False | _ => True end.
Hypothesis Ulaid : forall u h, URun u h -> Happened h.
Hypothesis Uquiet : forall u h, URun u h -> Forall quiet (deeds h) /\ convs h = [].

(** ** Steps and executions *)
Inductive origin := From (c x : nat) | Mine.
Inductive ev :=
| EUp (x : turn)                                                  (* on the way up *)
| ECommit (s : sub)                                               (* the gateway begins, ends or gives up *)
| EPut (i : nat) (o : origin) (bs : list B) (vs : list conv)      (* it writes octets to exchange i *)
| EFile (j : nat) (f : bool) (n : nat).                           (* the client files n octets under its request j *)
Definition ups (t : list ev) : hist := flat_map (fun e => match e with EUp x => [x] | _ => [] end) t.
Definition commits (t : list ev) : list sub := flat_map (fun e => match e with ECommit s => [s] | _ => [] end) t.
Definition bytes_of (t : list ev) : list B := flat_map (fun e => match e with EPut _ _ bs _ => bs | _ => [] end) t.
Definition files (t : list ev) : list (nat * bool * nat) := flat_map (fun e => match e with EFile j f n => [(j, f, n)] | _ => [] end) t.
(** How far the client has read, and how many final responses. *)
Definition gone (l : list (nat * bool * nat)) : nat := list_sum (map snd l).
Definition finals (l : list bool) : nat := len (filter (fun b => b) l).
Definition asked (l : list (nat * bool * nat)) : nat := finals (map (fun x => snd (fst x)) l).
Definition Held (h : hist) (o : origin) (n : nat) : Prop := match o with Mine => True | From c x => exists s, laid h = Some s /\ x + n <= p_hpos (st_pipe s c) end.
(** The gateway commits to anything at any time, puts any octets that it
    has read or made to any exchange, and may have made them of any
    response.  The client reads as its [parse] says. *)
Inductive Exec : list ev -> U -> Prop :=
| X_start : Exec [] u0
| X_up t u x u' : Exec t u -> ustep u x u' -> Exec (t ++ [EUp x]) u'
| X_commit t u s : Exec t u -> Exec (t ++ [ECommit s]) u
| X_put t u i o bs vs : Exec t u -> bs <> [] -> Held (ups t) o (len bs) -> (forall v, In v vs -> cv_to v = i /\ SourceF (ups t) v) -> Exec (t ++ [EPut i o bs vs]) u
| X_file t u f n : Exec t u -> parse (asked (files t)) (skipn (gone (files t)) (bytes_of t)) = Some (f, n) -> Exec (t ++ [EFile (asked (files t)) f n]) u.

(** ** The history of an execution *)
Definition act_of (i : nat) (o : origin) (n : nat) : act := match o with From c x => Copy i c x n | Mine => Fresh i n end.
Definition item_of (e : ev) : tale := match e with
  | EUp x => [Do x] | ECommit s => [Sub s] | EPut i o bs vs => [Do (Turn [act_of i o (len bs)] [] vs)] | EFile _ _ _ => [] end.
Definition tale_of (t : list ev) : tale := flat_map item_of t.
Definition subs (d : tale) : list sub := flat_map (fun x => match x with Sub s => [s] | Do _ => [] end) d.
Lemma tale_app t t' : tale_of (t ++ t') = tale_of t ++ tale_of t'.
Proof. apply flat_map_app. Qed.
Lemma ups_app t t' : ups (t ++ t') = ups t ++ ups t'.
Proof. apply flat_map_app. Qed.
Theorem commits_kept t : subs (tale_of t) = commits t.
Proof. unfold subs, tale_of, commits. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite flat_map_app, IH. now destruct e. Qed.
Theorem commit_any t u s : Exec t u -> Exec (t ++ [ECommit s]) u /\ tale_of (t ++ [ECommit s]) = tale_of t ++ [Sub s].
Proof. intros X. split; [now constructor|now rewrite tale_app]. Qed.
Lemma tale_opens t s : In (Sub s) (tale_of t) <-> In (ECommit s) t.
Proof.
  unfold tale_of. rewrite in_flat_map. split; [intros (e & I & J); destruct e; cbn in J; repeat destruct J as [J|J]; try discriminate J; try contradiction; now injection J as <-|intros I; exists (ECommit s); split; [exact I|now left]].
Qed.
Lemma tale_wire c t : wire c (base (tale_of t)) = wire c (ups t).
Proof. induction t as [|e t IH]; [reflexivity|]. cbn [tale_of ups flat_map]. fold (tale_of t). fold (ups t). rewrite base_app, !wire_app, IH. now destruct e. Qed.
Lemma exec_up t u : Exec t u -> URun u (ups t).
Proof. induction 1; rewrite ?ups_app; cbn [ups flat_map app]; rewrite ?app_nil_r; [constructor|econstructor; eassumption|assumption..]. Qed.
Lemma tale_convs t u : Exec t u -> forall v, In v (convs (base (tale_of t))) <-> exists i o bs vs, In (EPut i o bs vs) t /\ In v vs.
Proof.
  intros X. pose proof (proj2 (Uquiet _ _ (exec_up _ _ X))) as Q. intros v. clear X. induction t as [|e t IH]; [split; [intros []|intros (? & ? & ? & ? & [] & _)]|].
  cbn [tale_of ups flat_map] in *. fold (tale_of t). fold (ups t) in Q. rewrite convs_app in Q. apply app_eq_nil in Q as [Q1 Q2]. rewrite base_app, convs_app, in_app_iff, (IH Q2). split.
  - intros [I|(i & o & bs & vs & I & J)]; [|exists i, o, bs, vs; split; [now right|exact J]]. destruct e as [x|s|i o bs vs|j f n]; cbn in I, Q1; rewrite ?app_nil_r in *; [rewrite Q1 in I; destruct I|destruct I| |destruct I]. exists i, o, bs, vs. split; [now left|exact I].
  - intros (i & o & bs & vs & [->|I] & J); [left; cbn; now rewrite app_nil_r|right; eauto 6].
Qed.

(** ** The state of the way up is not touched *)
Definition not_place (x : fact) : bool := match x with Place _ => false | _ => true end.
Record Alike (s0 s : state) : Prop := { al_pipe : st_pipe s0 = st_pipe s; al_log : filter not_place (st_log s) = filter not_place (st_log s0); al_read : st_read s0 = st_read s; al_out : st_out s0 = [] }.
Lemma quiet_step s0 s x s0' : quiet x -> Alike s0 s -> does s0 x = Some s0' -> exists s', does s x = Some s' /\ Alike s0' s' /\ st_out s' = st_out s.
Proof.
  destruct s0 as [f o0 l0 r0], s as [f1 o l r]. intros Q [E1 E2 E3 E4]. cbn [st_pipe st_log st_read st_out] in *. subst f1 r o0.
  destruct x; cbn [quiet] in Q; try contradiction; cbn [does]; intros D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-;
    (eexists; split; [reflexivity|]; split; [constructor; cbn [st_pipe st_log st_read st_out]; rewrite ?filter_app, ?E2; reflexivity|reflexivity]).
Qed.
Lemma quiet_play e : forall s0 s s0', Forall quiet e -> Alike s0 s -> play false s0 e = Some s0' -> exists s', play false s e = Some s' /\ Alike s0' s' /\ st_out s' = st_out s.
Proof.
  induction e as [|x e IH]; intros s0 s s0' Q Al P; cbn [play negb orb] in *; [injection P as <-; exists s; auto|]. inversion Q as [|? ? Q1 Q2]; subst. destruct (does s0 x) as [s1|] eqn:D; [|discriminate P]. destruct (quiet_step _ _ _ _ Q1 Al D) as (s1' & D' & Al' & O).
  rewrite D'. destruct (IH _ _ _ Q2 Al' P) as (s' & P' & Al2 & O2). exists s'. rewrite O2. auto.
Qed.
Lemma alike_in s0 s x : Alike s0 s -> not_place x = true -> (In x (st_log s) <-> In x (st_log s0)).
Proof. intros A N. pose proof (al_log _ _ A) as E. split; intros I; [assert (J : In x (filter not_place (st_log s))) by (apply filter_In; auto); rewrite E in J|assert (J : In x (filter not_place (st_log s0))) by (apply filter_In; auto); rewrite <- E in J]; now apply filter_In in J as [J _]. Qed.
Lemma flat_place {X} (g : fact -> list X) l : (forall i, g (Place i) = []) -> flat_map g (filter not_place l) = flat_map g l.
Proof. intros G. induction l as [|x l IH]; [reflexivity|]. cbn [filter flat_map]. destruct x; cbn [not_place flat_map]; rewrite ?IH, ?G; reflexivity. Qed.
Lemma alike_flat {X} s0 s (g : fact -> list X) : Alike s0 s -> (forall i, g (Place i) = []) -> flat_map g (st_log s) = flat_map g (st_log s0).
Proof. intros A G. rewrite <- (flat_place g (st_log s) G), <- (flat_place g (st_log s0) G). now rewrite (al_log _ _ A). Qed.
Lemma alike_ids s0 s c : Alike s0 s -> sent_ids c (st_log s) = sent_ids c (st_log s0).
Proof. intros A. now apply alike_flat. Qed.
Lemma laid_tied h s : Laid h s -> Tied (st_log s) h.
Proof. intros A. inversion A; subst; [intros c'; split; reflexivity|assumption]. Qed.
Lemma hpos_le e : forall s s', (forall c, p_hpos (st_pipe s c) <= len (p_back (st_pipe s c))) -> play false s e = Some s' -> forall c, p_hpos (st_pipe s' c) <= len (p_back (st_pipe s' c)).
Proof.
  induction e as [|x e IH]; intros s s' H P; cbn [play negb orb] in P; [now injection P as <-|]. destruct (does s x) as [s1|] eqn:D; [|discriminate P]. apply (IH _ _) with (2 := P). clear P IH. destruct s as [f o l r]. cbn [st_pipe] in H.
  destruct x as [i0 c n|c n|c n|c n|c|c j n|c n|c n|i0 c k|i0 c k|i0|i0 c y n|i0 n|]; cbn [does] in D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q eqn:?; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; try exact H;
    intros d; (destruct (Nat.eq_dec d c) as [->|N]; [rewrite set_same|rewrite (set_other _ _ _ _ N); apply H]); cbn [p_hpos p_back]; rewrite ?length_app; pose proof (H c); try lia.
  match goal with Q : _ && _ = true |- _ => apply andb_true_iff in Q as [_ Q]; apply Nat.leb_le in Q end. lia.
Qed.
Theorem exec_laid t u : Exec t u -> exists s0 s, Laid (ups t) s0 /\ Laid (base (tale_of t)) s /\ Alike s0 s.
Proof.
  induction 1 as [|t u x u' X (s0 & s & L0 & L & Al) St|t u c X IH|t u i o bs vs X (s0 & s & L0 & L & Al) N H V|t u f n X IH P].
  - exists start, start. repeat constructor.
  - pose proof (Ur_more _ _ _ _ (exec_up _ _ X) St) as R. destruct (Ulaid _ _ R) as (s1 & L1). destruct (Uquiet _ _ R) as [Q C]. rewrite ups_app, tale_app, base_app. cbn [ups tale_of flat_map item_of base app].
    inversion L1 as [E|h y sa sb La P T Cv E1 E2]; [now destruct (ups t)|]. apply app_inj_tail in E1 as [-> ->]. subst sb. pose proof (laid_state _ _ La) as Ea. rewrite (laid_state _ _ L0) in Ea. injection Ea as <-.
    rewrite deeds_app, deeds_one in Q. apply Forall_app in Q as [_ Q]. destruct (quiet_play _ _ _ _ Q Al P) as (s' & P' & Al' & _). exists s1, s'. split; [exact L1|]. split; [|exact Al'].
    apply (Ld_more _ _ _ _ L P').
    + intros c. destruct (T c) as [T1 T2]. unfold sent_at, read_at in *. rewrite (alike_flat _ _ _ Al'), (alike_flat _ _ _ Al') by reflexivity. rewrite T1, T2, !wire_app, tale_wire. auto.
    + intros v I. rewrite convs_app in C. apply app_eq_nil in C as [_ C]. unfold convs in C. cbn in C. rewrite app_nil_r in C. rewrite C in I. destruct I.
  - destruct IH as (s0 & s & L0 & L & Al). exists s0, s. rewrite ups_app, tale_app, base_app. cbn. rewrite !app_nil_r. auto.
  - assert (Lb : 0 < len bs) by (destruct bs; [now destruct N|cbn; lia]). rewrite ups_app, tale_app, base_app. cbn [ups tale_of flat_map item_of base app]. rewrite app_nil_r.
    assert (P : exists s', play false s [act_of i o (len bs)] = Some s' /\ Alike s0 s').
    { destruct Al as [E1 E2 E3 E4]. destruct s as [f ou l r]. cbn [st_pipe st_log st_read st_out] in *. destruct o as [c x|]; cbn [act_of play negb orb does].
      - destruct H as (sa & Ea & Le). rewrite (laid_state _ _ L0) in Ea. injection Ea as <-. rewrite E1 in Le. pose proof (hpos_le _ start _ ltac:(intros; cbn; lia) (laid_state _ _ L) c) as Hp. cbn [st_pipe] in Hp. rewrite (proj2 (Nat.ltb_lt _ _) Lb), (proj2 (Nat.leb_le _ _)) by lia. cbn [andb].
        eexists. split; [reflexivity|]. constructor; cbn [st_pipe st_log st_read st_out]; try assumption. rewrite filter_app, E2. unfold place_. destruct (started _ _); cbn; now rewrite app_nil_r.
      - rewrite (proj2 (Nat.ltb_lt _ _) Lb). eexists. split; [reflexivity|]. constructor; cbn [st_pipe st_log st_read st_out]; try assumption. rewrite filter_app, E2. unfold place_. destruct (started _ _); cbn; now rewrite app_nil_r. }
    destruct P as (s' & P & Al'). exists s0, s'. split; [exact L0|]. split; [|exact Al']. apply (Ld_more _ _ (Turn [act_of i o (len bs)] [] vs) _ L P).
    + intros c. destruct (laid_tied _ _ L0 c) as [T1 T2]. unfold sent_at, read_at in *. rewrite (alike_flat _ _ _ Al'), (alike_flat _ _ _ Al') by reflexivity. rewrite T1, T2, wire_app, tale_wire, wire_one. cbn. now rewrite app_nil_r.
    + cbn [tn_convs]. intros v I. destruct (V _ I) as [_ S]. unfold SourceF in *. destruct (cv_key v) as [c k]. rewrite wire_app, tale_wire, wire_one. cbn [tn_wire on_wire flat_map]. now rewrite app_nil_r.
  - destruct IH as (s0 & s & L0 & L & Al). exists s0, s. rewrite ups_app, tale_app, base_app. cbn. rewrite !app_nil_r. auto.
Qed.
Corollary exec_happened t u : Exec t u -> Happened (base (tale_of t)).
Proof. intros X. destruct (exec_laid _ _ X) as (_ & s & _ & L & _). now exists s. Qed.

(** ** What the execution did *)
Definition Own_ (A : list nat) (i : nat) : Prop := A <> [] /\ forall q, In q A -> q = i.
(** On the way up: requests taken as written, each response made of the
    request that it is read for, ends and switches with grounds. *)
Record UpRight (s : state) (h : hist) : Prop := { ur_bound : BoundaryOK s; ur_hop : Answers s h; ur_switch : forall c, ~ BadSwitch (wire c h); ur_ends : EndGrounded h }.
(** The octets that were put to an exchange are of its own request. *)
Definition PutsRight (s : state) (t : list ev) : Prop := forall i c x bs vs, In (EPut i (From c x) bs vs) t -> forall p A, x <= p < x + len bs -> nth_error (p_back (st_pipe s c)) p = Some A -> Own_ A i.
(** What was made for it was made of the response to it. *)
Definition MadeRight (s : state) (t : list ev) : Prop := forall i o bs vs v, In (EPut i o bs vs) t -> In v vs -> exists y, nth_error (reads_in (wire (fst (cv_key v)) (ups t))) (snd (cv_key v)) = Some y /\ nth_error (sent_ids (fst (cv_key v)) (st_log s)) (rd_owner y) = Some i.
Definition NamedRight (s : state) (t : list ev) : Prop := forall i l c k, In (ECommit (Open i l (Some (c, k)))) t -> Made s (ups t) i l c k.

Lemma back_grows e : forall s s', play false s e = Some s' -> forall c, exists z, p_back (st_pipe s' c) = p_back (st_pipe s c) ++ z.
Proof.
  induction e as [|x e IH]; intros s s' P c; cbn [play negb orb] in P; [injection P as <-; apply grown|]. destruct (does s x) as [s1|] eqn:D; [|discriminate P]. destruct (IH _ _ P c) as (z & ->). enough (E : exists z', p_back (st_pipe s1 c) = p_back (st_pipe s c) ++ z') by (destruct E as (z' & ->); exists (z' ++ z); now rewrite app_assoc).
  clear P IH. destruct s as [f o l r]. destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 j n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 y n|i0 n|]; cbn [does] in D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_pipe]; try apply grown;
    (destruct (Nat.eq_dec c c0) as [->|N]; [rewrite set_same|rewrite (set_other _ _ _ _ N); apply grown]); cbn [p_back]; first [apply grown|eexists; reflexivity].
Qed.
Lemma quiet_out e : forall s s', Forall quiet e -> play false s e = Some s' -> st_out s' = st_out s.
Proof.
  induction e as [|a e IH]; intros s s' Q P; cbn [play negb orb] in P; [now injection P as <-|]. inversion Q as [|? ? Qa Qe]; subst. destruct (does s a) as [s1|] eqn:D; [|discriminate P]. rewrite (IH _ _ Qe P).
  destruct s as [f ou l r]. destruct a; cbn [quiet] in Qa; try contradiction; cbn [does] in D; repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; now injection D as <-.
Qed.
(** Whatever lies with an exchange was put there, and was somewhere on a
    way back; and is still there. *)
Theorem out_puts t u : Exec t u -> forall s, Laid (base (tale_of t)) s -> forall i A, In (i, Some A) (st_out s) <-> exists c x bs vs p, In (EPut i (From c x) bs vs) t /\ x <= p < x + len bs /\ nth_error (p_back (st_pipe s c)) p = Some A.
Proof.
  intros X. induction X as [|t u x u' X IH St|t u c X IH|t u i o bs vs X IH N H V|t u f n X IH P]; intros s L i1 A.
  - apply laid_state in L. injection L as <-. split; [intros []|intros (? & ? & ? & ? & ? & [] & _)].
  - assert (Xn : Exec (t ++ [EUp x]) u') by (econstructor; eassumption). pose proof L as L'. rewrite tale_app, base_app in L'. inversion L' as [E|h y sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb.
    destruct (exec_laid _ _ X) as (s0 & s1 & L0 & L1 & Al). pose proof (laid_state _ _ L1) as Q1. rewrite (laid_state _ _ La) in Q1. injection Q1 as ->.
    destruct (Uquiet _ _ (exec_up _ _ Xn)) as [Q _]. rewrite ups_app, deeds_app in Q. cbn [ups flat_map app] in Q. rewrite deeds_one in Q. apply Forall_app in Q as [_ Q]. assert (Out : st_out s = st_out s1) by exact (quiet_out _ _ _ Q Pl).
    rewrite Out, (IH _ L1). split; intros (c & y & bs & vs & p & I & Lp & E); destruct (back_grows _ _ _ Pl c) as (z & Z); exists c, y, bs, vs, p.
    + split; [apply in_or_app; now left|]. split; [exact Lp|]. rewrite Z. now apply nth_old.
    + apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. split; [exact I|]. split; [exact Lp|]. destruct (exec_laid _ _ Xn) as (s0' & _). enough (Hl : p < len (p_back (st_pipe s1 c))) by (rewrite Z, nth_error_app1 in E by exact Hl; exact E).
      clear -X I Lp L1 Ulaid Uquiet. revert s1 L1. induction X as [|t u z u' X IHX St|t u z X IHX|t u i o bs' vs' X IHX N H V|t u f n X IHX P]; intros s1 L1; [destruct I| | | |].
      * apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. rewrite tale_app, base_app in L1. inversion L1 as [E|h y0 sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb. destruct (back_grows _ _ _ Pl c) as (w & ->). rewrite length_app. pose proof (IHX I _ La). lia.
      * apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. rewrite tale_app, base_app in L1. cbn in L1. rewrite app_nil_r in L1. exact (IHX I _ L1).
      * rewrite tale_app, base_app in L1. inversion L1 as [E|h y0 sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb. destruct (back_grows _ _ _ Pl c) as (w & ->). rewrite length_app. apply in_app_or in I as [I|[I|[]]]; [pose proof (IHX I _ La); lia|]. injection I as -> -> -> ->.
        cbn [tn_acts act_of play negb orb] in Pl. match type of Pl with context [does ?z _] => destruct z as [f ou l r] end. cbn [does] in Pl. cbn [st_pipe] in *. destruct (_ && _) eqn:Z; [|discriminate Pl]. apply andb_true_iff in Z as [_ Z]. apply Nat.leb_le in Z. lia.
      * apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. rewrite tale_app, base_app in L1. cbn in L1. rewrite app_nil_r in L1. exact (IHX I _ L1).
  - rewrite tale_app, base_app in L. cbn in L. rewrite app_nil_r in L. rewrite (IH _ L). split; intros (c1 & x & bs & vs & p & I & Z); exists c1, x, bs, vs, p; (split; [|exact Z]); [apply in_or_app; now left|]. apply in_app_or in I as [I|[I|[]]]; [exact I|discriminate I].
  - rewrite tale_app, base_app in L. inversion L as [E|h y0 sa sb La Pl T Cv E1 E2]; [now destruct (base (tale_of t))|]. cbn in E1. apply app_inj_tail in E1 as [-> ->]. subst sb. cbn [tn_acts play negb orb] in Pl. match type of Pl with context [does ?z _] => destruct z as [f ou l r] end.
    destruct o as [c x|]; cbn [act_of does] in Pl.
    + destruct (_ && _) eqn:Z; [|discriminate Pl]. apply andb_true_iff in Z as [_ Z]. apply Nat.leb_le in Z. injection Pl as <-. cbn [st_out st_pipe]. rewrite in_app_iff, (IH _ La). cbn [st_pipe]. split.
      * intros [(c1 & x1 & b1 & v1 & p & I & Lp & E)|I]; [exists c1, x1, b1, v1, p; split; [apply in_or_app; now left|auto]|]. apply in_map_iff in I as (A1 & [= -> ->] & I). apply in_slice in I as (p & Lp & E). exists c, x, bs, vs, p. split; [apply in_or_app; right; now left|auto].
      * intros (c1 & x1 & b1 & v1 & p & I & Lp & E). apply in_app_or in I as [I|[I|[]]]; [left; eauto 9|]. injection I as -> -> -> -> ->. right. apply (in_map (fun z : list nat => (i1, Some z))). apply in_slice. eauto.
    + destruct (0 <? _); [|discriminate Pl]. injection Pl as <-. cbn [st_out st_pipe]. rewrite in_app_iff, (IH _ La). cbn [st_pipe]. split.
      * intros [(c1 & x1 & b1 & v1 & p & I & Z)|I]; [exists c1, x1, b1, v1, p; split; [apply in_or_app; now left|exact Z]|]. apply repeat_spec in I. discriminate I.
      * intros (c1 & x1 & b1 & v1 & p & I & Z). apply in_app_or in I as [I|[I|[]]]; [left; eauto 9|discriminate I].
  - rewrite tale_app, base_app in L. cbn in L. rewrite app_nil_r in L. rewrite (IH _ L). split; intros (c1 & x & bs & vs & p & I & Z); exists c1, x, bs, vs, p; (split; [|exact Z]); [apply in_or_app; now left|]. apply in_app_or in I as [I|[I|[]]]; [exact I|discriminate I].
Qed.
Lemma emit_in b s : Run b s -> forall i z, In (i, z) (st_out s) -> In (Place i) (st_log s).
Proof.
  induction 1 as [|[f o l r] x s' _ IH D _]; intros i z I; [destruct I|]. cbn [st_out st_log] in IH.
  assert (Pl : forall j new, (forall y, In y new -> fst y = j) -> In (i, z) (o ++ new) -> In (Place i) (l ++ place_ j (St f o l r))).
  { intros j new Nw J. apply in_or_app. apply in_app_or in J as [J|J]; [left; exact (IH _ _ J)|]. specialize (Nw _ J). cbn in Nw. subst j. unfold place_, started. cbn [st_out]. destruct (existsb _ o) eqn:Ex; [|right; now left]. apply existsb_exists in Ex as ((j & w) & Jo & Ej). cbn in Ej. apply Nat.eqb_eq in Ej as ->. left. exact (IH _ _ Jo). }
  destruct x as [i0 c0 n|c0 n|c0 n|c0 n|c0|c0 j n|c0 n|c0 n|i0 c0 k|i0 c0 k|i0|i0 c0 y n|i0 n|]; cbn [does] in D;
    repeat match type of D with (if ?q then _ else None) = _ => destruct q; [|discriminate D] | match ?q with _ => _ end = _ => destruct q; try discriminate D end; injection D as <-; cbn [st_out st_log] in *;
    try (apply in_or_app; left; exact (IH _ _ I)); try exact (IH _ _ I); (eapply Pl; [|exact I]); intros y0 J; [apply in_map_iff in J as (? & <- & _); reflexivity|apply repeat_spec in J; now subst].
Qed.
Lemma placed t u : Exec t u -> forall s, Laid (base (tale_of t)) s -> forall i o bs vs, In (EPut i o bs vs) t -> In (Place i) (st_log s).
Proof.
  intros X s L i o bs vs I. assert (R : Run false s) by (apply (play_run _ _ _ _ (R_start false) (laid_state _ _ L))). enough (Em : Emitted s i) by (destruct Em as (z & J); exact (emit_in _ _ R _ _ J)).
  apply in_split in I as (t1 & t2 & E). subst t. rewrite tale_app, base_app in L. cbn [tale_of flat_map item_of] in L. fold (tale_of t2) in L. pose proof (laid_state _ _ L) as Q. unfold laid in Q. rewrite deeds_app, play_app in Q. destruct (play false start (deeds (base (tale_of t1)))) as [sa|]; [|discriminate Q].
  cbn [base app flat_map] in Q. fold (base (tale_of t2)) in Q. cbn [deeds flat_map tn_acts app play negb orb] in Q. destruct (does sa _) as [sb|] eqn:D; [|discriminate Q]. destruct (out_grows _ _ _ _ Q) as (w & W). unfold Emitted. rewrite W.
  destruct sa as [f ou l r]. destruct o as [c x|]; cbn [act_of does] in D.
  - destruct (_ && _) eqn:Z; [|discriminate D]. apply andb_true_iff in Z as [Z1 Z2]. apply Nat.ltb_lt in Z1. apply Nat.leb_le in Z2. injection D as <-. cbn [st_out]. destruct (slice x (len bs) (p_back (f c))) as [|a m] eqn:S; [apply (f_equal (@List.length _)) in S; rewrite slice_len in S by exact Z2; cbn in S; lia|]. exists (Some a). apply in_or_app. left. apply in_or_app. right. now left.
  - destruct (0 <? len bs) eqn:Z; [|discriminate D]. apply Nat.ltb_lt in Z. injection D as <-. cbn [st_out]. destruct (len bs); [lia|]. exists None. apply in_or_app. left. apply in_or_app. right. now left.
Qed.

Lemma put_to t u : Exec t u -> forall i o bs vs, In (EPut i o bs vs) t -> forall v, In v vs -> cv_to v = i /\ bs <> [].
Proof.
  induction 1 as [|t u x u' X IH St|t u c X IH|t u i o bs vs X IH N H V|t u f n X IH P]; intros i1 o1 b1 v1 I v J; [destruct I|..]; (apply in_app_or in I as [I|[I|[]]]; [exact (IH _ _ _ _ I _ J)|]); try discriminate I. injection I as -> -> -> ->. split; [exact (proj1 (V _ J))|exact N].
Qed.

(** ** The core, read off the execution *)
Theorem serve_core t u s0 : Exec t u -> Laid (ups t) s0 -> (Core2F (tale_of t) <-> UpRight s0 (ups t) /\ PutsRight s0 t /\ MadeRight s0 t /\ NamedRight s0 t /\ Living (tale_of t)).
Proof.
  intros X L0. destruct (exec_laid _ _ X) as (s1 & s & L1 & L & Al). pose proof (laid_state _ _ L1) as Q0. rewrite (laid_state _ _ L0) in Q0. injection Q0 as <-. pose proof (laid_state _ _ L) as Q.
  assert (Ids : forall c, sent_ids c (st_log s) = sent_ids c (st_log s0)) by (intros c; now apply alike_ids). pose proof (al_pipe _ _ Al) as Pi.
  assert (Bd : BoundaryOK s <-> BoundaryOK s0).
  { unfold BoundaryOK, Starts, Within, EndCorrect. rewrite Pi. assert (S : forall i c a b, In (Sent i c a b) (st_log s) <-> In (Sent i c a b) (st_log s0)) by (intros; now apply (alike_in _ _ _ Al)). assert (C : forall c j x, In (Consumed c j x) (st_log s) <-> In (Consumed c j x) (st_log s0)) by (intros; now apply (alike_in _ _ _ Al)).
    split; intros (H1 & H2 & H3); (split; [|split]); intros *.
    - intros N. destruct (H1 _ _ _ _ N) as (i & b & I). exists i, b. now apply S.
    - intros N I. apply S in I. exact (H2 _ _ _ _ _ _ _ N I).
    - intros C1 N I. apply S in I. apply C in C1. exact (H3 _ _ _ _ _ _ _ _ C1 N I).
    - intros N. destruct (H1 _ _ _ _ N) as (i & b & I). exists i, b. now apply S.
    - intros N I. apply S in I. exact (H2 _ _ _ _ _ _ _ N I).
    - intros C1 N I. apply S in I. apply C in C1. exact (H3 _ _ _ _ _ _ _ _ C1 N I). }
  assert (An : Answers s (base (tale_of t)) <-> Answers s0 (ups t)).
  { unfold Answers. rewrite Pi. split; intros H c k y p A N Lp E; [rewrite <- tale_wire in N|rewrite tale_wire in N]; specialize (H _ _ _ _ _ N Lp E); [rewrite Ids in H|rewrite Ids]; exact H. }
  assert (Pr : Right s <-> PutsRight s0 t).
  { unfold Right, PutsRight, Own_. rewrite Pi. split; [intros H i c x bs vs I p A Lp E; apply (H i A), (out_puts _ _ X _ L); eauto 9|intros H i A I; apply (out_puts _ _ X _ L) in I as (c & x & bs & vs & p & I & Lp & E); exact (H _ _ _ _ _ I _ _ Lp E)]. }
  assert (Lk : (forall v, In v (convs (base (tale_of t))) -> Linked (st_log s) (base (tale_of t)) v) <-> MadeRight s0 t).
  { unfold Linked, MadeRight. split.
    - intros H i o bs vs v I J. pose proof (H v (proj2 (tale_convs _ _ X v) (ex_intro _ i (ex_intro _ o (ex_intro _ bs (ex_intro _ vs (conj I J))))))) as K. destruct (put_to _ _ X _ _ _ _ I _ J) as [E _]. destruct (cv_key v) as [c k]. cbn [fst snd]. rewrite tale_wire, Ids, E in K. exact (K (placed _ _ X _ L _ _ _ _ I)).
    - intros H v I. apply (tale_convs _ _ X) in I as (i & o & bs & vs & I & J). pose proof (H _ _ _ _ _ I J) as K. destruct (put_to _ _ X _ _ _ _ I _ J) as [E _]. destruct (cv_key v) as [c k]. cbn [fst snd] in K. rewrite tale_wire, Ids, E. auto. }
  assert (Sr : (forall i l c k, In (Sub (Open i l (Some (c, k)))) (tale_of t) -> Made s (base (tale_of t)) i l c k) <-> NamedRight s0 t).
  { unfold NamedRight, Made. split; intros H i l c k I; [apply tale_opens in I|apply tale_opens in I]; specialize (H i l c k I); [rewrite tale_wire, Ids in H|rewrite tale_wire, Ids]; exact H. }
  assert (Eg : EndGrounded (base (tale_of t)) <-> EndGrounded (ups t)) by (unfold EndGrounded; split; intros H c; [rewrite <- tale_wire|rewrite tale_wire]; apply H).
  assert (Sw : (forall c, ~ BadSwitch (wire c (base (tale_of t)))) <-> forall c, ~ BadSwitch (wire c (ups t))) by (split; intros H c; [rewrite <- tale_wire|rewrite tale_wire]; apply H).
  split.
  - intros (s2 & Q2 & [C1 C2 C3 C4 C5 C6 C7 C8]). rewrite Q in Q2. injection Q2 as <-. split; [constructor; tauto|tauto].
  - intros ([U1 U2 U3 U4] & H2 & H3 & H4 & H5). exists s. split; [exact Q|]. constructor; tauto.
Qed.
End Serve.
