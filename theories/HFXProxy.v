(** * HF-X-II, HFX12 to HFX16 and HFX18 (file HFXProxy): one execution of an
      intermediary with its connections

    An intermediary has a connection on which it is the server, and
    connections on which it is a client.  [HFXRun] gives each of them its
    own execution.  Here they are parts of one: a single list of events
    ([pev]) says what happened on every connection, in what order, and
    what the intermediary did between them.

    What it does between them are three acts of its own.  It takes a
    request that it has received in hand ([PHold]); it takes a response
    that it has read upstream, or is reading, in hand ([PPick]); and
    whenever it begins a request upstream ([PSend]) or generates responses
    downstream ([PGive]) the event names the thing in hand that the new
    message is made of, or says that it is made of none.  The choice of
    what to take and what to use is open.  Nothing here asks that it is
    the right one: no condition mentions the request a response was
    generated for, or the one it will be given to.

    What is named has to be there.  A request in hand is one that the
    connection shows at that moment; a response in hand is an entry of
    what was read on that connection, with the octets it was read from;
    and the new message is what the intermediary's own program makes of
    the thing named ([program]: its conversions, whatever they are).

    The downstream side is taken through [front]: its steps, what requests
    they show, and what responses they generate.  [h1_front] is HTTP/1.1
    ([HFXRun.XStep]).  Upstream is HTTP/1.1 throughout.

    - [erase]: the events of the connections alone are an execution of the
      connections, in the same order and through the same states;
      [lift]: every execution of the connections, in any interleaving, has
      its history, for an intermediary that answers on its own;
    - [down_proj], [up_proj]: each connection's part is an execution of
      that connection;
    - [sends_begun], [gives_puts]: no request is begun upstream, and no
      response generated downstream, without its record;
    - [hold_cause], [pick_cause], [send_cause], [give_cause]: what a
      record names had happened before;
    - [records_kept]: later events only add to the records. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFGiven HFSeq HFServerRead HFServerConn HFClientConn HFConn HFXRun HFXInst.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The downstream side

    [f_shows s i v]: at [s] the intermediary has request [i] of this
    connection before it, as [v].  [f_puts e]: the responses that the step
    [e] generates; [f_at]: the request each is generated for, and its place
    among the responses to it. *)
Record front := mkFront {
  f_st : Type; f_ev : Type; f_rq : Type; f_rs : Type;
  f_step : f_st -> f_ev -> f_st -> Prop;
  f_shows : f_st -> nat -> f_rq -> Prop;
  f_puts : f_ev -> list f_rs;
  f_at : f_rs -> nat * nat }.

(** ** What it has in hand *)

(** A response read whole, the [n]-th read on its connection; or one of
    which the header section is in, and the rest may not be. *)
Inductive rview := Read (n : nat) (r : response) | Arriving (h : shead).
(** The connection, the number of the request it was read for there, where
    its first octet stands in what came in, and that request. *)
Record hand := mkHand { h_conn : nat; h_for : nat; h_at : nat; h_req : request; h_view : rview }.
(** What a response is made of: nothing received, the [k]-th response taken
    in hand, or something of the intermediary's own put in its place. *)
Inductive source := Own | OfHand (k : nat) | InPlace (k : nat).

(** What this intermediary makes of what: its program, as far as it shows.
    None of the five says when it does so. *)
Record program (F : front) := mkProgram {
  g_send : f_rq F -> request -> Prop;       (* the request it sends for one received *)
  g_ask : request -> Prop;                  (* a request of its own *)
  g_pass : hand -> f_rs F -> Prop;          (* the response it gives for one in hand *)
  g_instead : hand -> f_rs F -> Prop;       (* what it puts in the place of one in hand *)
  g_own : f_rs F -> Prop }.                 (* a response of its own *)
Arguments g_send {F}. Arguments g_ask {F}. Arguments g_pass {F}. Arguments g_instead {F}. Arguments g_own {F}.

Section Proxy.
Variable F : front.

(** ** Events *)
Inductive pev :=
| PDown (e : f_ev F)                            (* downstream, no response generated *)
| PGive (e : f_ev F) (srcs : list source)       (* downstream, responses generated: what each is made of *)
| POpen                                         (* one more connection upstream *)
| PUp (c : nat) (e : xev)                       (* on connection [c], no request begun *)
| PSend (c : nat) (e : xev) (src : option nat)  (* on connection [c], a request begun: made of the one in hand named *)
| PHold (i : nat) (v : f_rq F)                  (* request [i] taken in hand *)
| PPick (h : hand).                             (* a response taken in hand *)

Definition ev_down (e : pev) : list (f_ev F) := match e with PDown e | PGive e _ => [e] | _ => [] end.
Definition ev_up (c : nat) (e : pev) : list xev := match e with PUp c' e | PSend c' e _ => if c' =? c then [e] else [] | _ => [] end.
Definition down_ev := flat_map ev_down.
Definition up_ev c := flat_map (ev_up c).

(** *** The records *)
Record sending := mkSending { sd_conn : nat; sd_inst : qinst; sd_src : option nat }.
Definition holds := flat_map (fun e => match e with PHold i v => [(i, v)] | _ => [] end).
Definition picks := flat_map (fun e => match e with PPick h => [h] | _ => [] end).
Definition sends := flat_map (fun e => match e with PSend c e src => map (fun x => mkSending c x src) (ev_begun e) | _ => [] end).
Definition gives := flat_map (fun e => match e with PGive e srcs => combine (f_puts F e) srcs | _ => [] end).

(** ** The execution *)
Variables (G : program F) (cu : ccfg) (su : scfg).
Record pst := mkPst { p_dn : f_st F; p_up : list (cconn * sconn) }.

(** The response was read there, or is what the client reads next. *)
Definition PickOk (t : list pev) (ups : list (cconn * sconn)) (h : hand) : Prop :=
  exists k s, nth_error ups (h_conn h) = Some (k, s) /\ nth_error (c_sent k) (h_for h) = Some (h_req h) /\
  match h_view h with
  | Read n r => exists e fin, nth_error (reads_in (up_ev (h_conn h) t)) n = Some (mkReading (h_for h) r (h_at h) e fin)
  | Arriving hd => reads k /\ c_wait k <> [] /\ h_for h = c_owner k /\ h_at h = kpos k /\ RspPart (req_method (h_req h)) (c_in k) hd []
  end.
Definition MadeOf (t : list pev) (src : option nat) (q : request) : Prop :=
  match src with None => g_ask G q | Some k => exists i v, nth_error (holds t) k = Some (i, v) /\ g_send G v q end.
Definition GivenOf (t : list pev) (x : f_rs F) (src : source) : Prop :=
  match src with
  | Own => g_own G x
  | OfHand k => exists h, nth_error (picks t) k = Some h /\ g_pass G h x
  | InPlace k => exists h, nth_error (picks t) k = Some h /\ g_instead G h x
  end.

Inductive PStep (t : list pev) : pst -> pev -> pst -> Prop :=
| PS_down d ups e d' : f_step F d e d' -> f_puts F e = [] -> PStep t (mkPst d ups) (PDown e) (mkPst d' ups)
| PS_give d ups e d' srcs : f_step F d e d' -> f_puts F e <> [] -> Forall2 (GivenOf t) (f_puts F e) srcs -> PStep t (mkPst d ups) (PGive e srcs) (mkPst d' ups)
| PS_open d ups : PStep t (mkPst d ups) POpen (mkPst d (ups ++ [jfresh]))
| PS_up d l b e b' m : XStep cu su b e b' -> ev_begun e = [] -> PStep t (mkPst d (l ++ b :: m)) (PUp (length l) e) (mkPst d (l ++ b' :: m))
| PS_send d l b e b' m x src : XStep cu su b e b' -> ev_begun e = [x] -> MadeOf t src (qi_req x) -> PStep t (mkPst d (l ++ b :: m)) (PSend (length l) e src) (mkPst d (l ++ b' :: m))
| PS_hold d ups i v : f_shows F d i v -> PStep t (mkPst d ups) (PHold i v) (mkPst d ups)
| PS_pick d ups h : PickOk t ups h -> PStep t (mkPst d ups) (PPick h) (mkPst d ups).

Inductive PRun (d0 : f_st F) : list pev -> pst -> Prop :=
| PR_here : PRun d0 [] (mkPst d0 [])
| PR_step t s e s' : PRun d0 t s -> PStep t s e s' -> PRun d0 (t ++ [e]) s'.

(** ** The connections alone *)
Inductive cev := CDown (e : f_ev F) | COpen | CUp (c : nat) (e : xev).
Definition ev_conn (e : pev) : list cev :=
  match e with PDown e | PGive e _ => [CDown e] | POpen => [COpen] | PUp c e | PSend c e _ => [CUp c e] | _ => [] end.
Definition conns := flat_map ev_conn.
Inductive CStep : pst -> cev -> pst -> Prop :=
| CS_down d ups e d' : f_step F d e d' -> CStep (mkPst d ups) (CDown e) (mkPst d' ups)
| CS_open d ups : CStep (mkPst d ups) COpen (mkPst d (ups ++ [jfresh]))
| CS_up d l b e b' m : XStep cu su b e b' -> CStep (mkPst d (l ++ b :: m)) (CUp (length l) e) (mkPst d (l ++ b' :: m)).
Inductive CRun (d0 : f_st F) : list cev -> pst -> Prop :=
| CR_here : CRun d0 [] (mkPst d0 [])
| CR_step l s e s' : CRun d0 l s -> CStep s e s' -> CRun d0 (l ++ [e]) s'.

Lemma flat_one {A B : Type} (f : A -> list B) t e : flat_map f (t ++ [e]) = flat_map f t ++ f e.
Proof. rewrite flat_map_app. cbn. rewrite app_nil_r. reflexivity. Qed.

Theorem erase d0 t s : PRun d0 t s -> CRun d0 (conns t) s.
Proof.
  induction 1 as [|t s e s' _ IH S]; [constructor|]. unfold conns in *. rewrite flat_one.
  destruct S; cbn [ev_conn]; rewrite ?app_nil_r; try exact IH; (eapply CR_step; [exact IH|]; constructor; assumption).
Qed.

(** An execution of the downstream connection. *)
Inductive FRun (d0 : f_st F) : list (f_ev F) -> f_st F -> Prop :=
| FR_here : FRun d0 [] d0
| FR_step l d e d' : FRun d0 l d -> f_step F d e d' -> FRun d0 (l ++ [e]) d'.
Theorem down_proj d0 t s : PRun d0 t s -> FRun d0 (down_ev t) (p_dn s).
Proof.
  induction 1 as [|t s e s' _ IH S]; [constructor|]. unfold down_ev in *. rewrite flat_one.
  destruct S; cbn [ev_down p_dn] in *; rewrite ?app_nil_r; try exact IH; (eapply FR_step; eassumption).
Qed.

Lemma nth_mid {A : Type} (l m : list A) x c : nth_error (l ++ x :: m) c = if c =? length l then Some x else nth_error (l ++ m) (if c <? length l then c else c - 1).
Proof.
  destruct (Nat.eqb_spec c (length l)) as [->|N]; [rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity|].
  destruct (Nat.ltb_spec c (length l)) as [L|L]; [rewrite !nth_error_app1 by exact L; reflexivity|].
  rewrite !nth_error_app2 by lia. replace (c - length l) with (S (c - 1 - length l)) by lia. reflexivity.
Qed.
Lemma nth_other {A : Type} (l m : list A) x y c : c <> length l -> nth_error (l ++ x :: m) c = nth_error (l ++ y :: m) c.
Proof. intros N. rewrite !nth_mid. rewrite (proj2 (Nat.eqb_neq _ _) N). reflexivity. Qed.
Lemma nth_self {A : Type} (l m : list A) x : nth_error (l ++ x :: m) (length l) = Some x.
Proof. rewrite nth_mid, Nat.eqb_refl. reflexivity. Qed.

Theorem up_proj d0 t s : PRun d0 t s ->
  (forall c b, nth_error (p_up s) c = Some b -> XRun cu su (up_ev c t) b) /\ (forall c, length (p_up s) <= c -> up_ev c t = []).
Proof.
  induction 1 as [|t s e s' R [IH IN] S]; [split; [intros [|c] b N; discriminate N|reflexivity]|]. unfold up_ev in *.
  assert (Mid : forall d l b0 e0 b1 m, s = mkPst d (l ++ b0 :: m) -> s' = mkPst d (l ++ b1 :: m) -> (forall c, ev_up c e = if length l =? c then [e0] else []) -> XStep cu su b0 e0 b1 ->
    (forall c b, nth_error (p_up s') c = Some b -> XRun cu su (flat_map (ev_up c) (t ++ [e])) b) /\ (forall c, length (p_up s') <= c -> flat_map (ev_up c) (t ++ [e]) = [])).
  { intros d l b0 e0 b1 m -> -> E X. cbn [p_up] in *. split; intros c.
    - intros b N. rewrite flat_one, E. destruct (Nat.eqb_spec (length l) c) as [<-|D].
      + rewrite nth_self in N. injection N as <-. exact (XR_step _ _ _ _ _ _ (IH _ _ (nth_self _ _ _)) X).
      + rewrite app_nil_r. apply IH. rewrite (nth_other l m b0 b1) by congruence. exact N.
    - intros L. rewrite length_app in *. cbn [length] in *. rewrite flat_one, E, IN by lia. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. reflexivity. }
  destruct S; try (eapply Mid; try reflexivity; eassumption); cbn [p_up] in *; split; intros c; rewrite ?flat_one; cbn [ev_up]; rewrite ?app_nil_r; auto.
  - intros b N. destruct (Nat.lt_ge_cases c (length ups)) as [L|L]; [rewrite nth_error_app1 in N by exact L; auto|].
    rewrite nth_error_app2 in N by exact L. rewrite IN by exact L. destruct (c - length ups) as [|[|?]]; try discriminate N. injection N as <-. constructor.
  - rewrite length_app. intros L. apply IN. lia.
Qed.
Corollary up_jrun d0 t s c b : PRun d0 t s -> nth_error (p_up s) c = Some b -> JRun cu su jfresh b.
Proof. intros R N. exact (xrun_jrun _ _ _ _ (proj1 (up_proj _ _ _ R) _ _ N)). Qed.

(** ** No message without its record *)
Lemma begun_one e x l : ev_begun e = x :: l -> l = [].
Proof. destruct e; cbn; congruence. Qed.
Theorem sends_begun d0 t s c : PRun d0 t s -> map sd_inst (filter (fun x => sd_conn x =? c) (sends t)) = begun (up_ev c t).
Proof.
  induction 1 as [|t s e s' _ IH S]; [reflexivity|]. unfold sends, up_ev, begun in *. rewrite !flat_one, filter_app, map_app, flat_map_app, IH. f_equal.
  destruct S as [| | |d l b e b' m _ B|d l b e b' m x src _ B _| |]; cbn [ev_up flat_map map filter]; try reflexivity.
  - destruct (length l =? c); cbn [flat_map]; rewrite ?B; reflexivity.
  - rewrite B. cbn [map filter sd_conn]. destruct (length l =? c); cbn [flat_map map sd_inst]; rewrite ?B; reflexivity.
Qed.
Theorem gives_puts d0 t s : PRun d0 t s -> map fst (gives t) = flat_map (f_puts F) (down_ev t).
Proof.
  induction 1 as [|t s e s' _ IH S]; [reflexivity|]. unfold gives, down_ev in *. rewrite !flat_one, map_app, flat_map_app, IH. f_equal.
  destruct S as [d ups e d' _ B|d ups e d' srcs _ _ B| | | | |]; cbn [ev_down flat_map map]; rewrite ?app_nil_r; try reflexivity; [symmetry; exact B|].
  induction B; cbn [combine map fst]; congruence.
Qed.

(** ** What a record names had happened before *)
Definition named (src : source) : option nat := match src with Own => None | OfHand k | InPlace k => Some k end.

Lemma prun_app d0 t t' s : PRun d0 (t ++ t') s -> exists s0, PRun d0 t s0.
Proof.
  revert s. induction t' as [|e t' IH] using rev_ind; intros s R; [rewrite app_nil_r in R; eauto|].
  rewrite app_assoc in R. inversion R as [E|t0 s0 e0 s1 R0 _ E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> _]. exact (IH _ R0).
Qed.
Lemma prun_last d0 t e s : PRun d0 (t ++ [e]) s -> exists s0, PRun d0 t s0 /\ PStep t s0 e s.
Proof. intros R. inversion R as [E|t0 s0 e0 s1 R0 S E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Lemma prun_at d0 t e t' s : PRun d0 (t ++ e :: t') s -> exists s0 s1, PRun d0 t s0 /\ PStep t s0 e s1.
Proof.
  intros R. change (e :: t') with ([e] ++ t') in R. rewrite app_assoc in R. destruct (prun_app _ _ _ _ R) as (s1 & R1).
  destruct (prun_last _ _ _ _ R1) as (s0 & R0 & S). eauto.
Qed.
(** The [n]-th thing read off the events comes from one event. *)
Lemma nth_flat {A B : Type} (f : A -> list B) t n x : nth_error (flat_map f t) n = Some x ->
  exists t1 e t2 j, t = t1 ++ e :: t2 /\ nth_error (f e) j = Some x /\ n = length (flat_map f t1) + j.
Proof.
  revert n. induction t as [|e t IH]; intros n N; [destruct n; discriminate N|]. cbn [flat_map] in N.
  destruct (Nat.lt_ge_cases n (length (f e))) as [L|L].
  - rewrite nth_error_app1 in N by exact L. exists [], e, t, n. auto.
  - rewrite nth_error_app2 in N by exact L. destruct (IH _ N) as (t1 & e1 & t2 & j & -> & Nj & E). exists (e :: t1), e1, t2, j.
    split; [reflexivity|]. split; [exact Nj|]. cbn [flat_map]. rewrite length_app. lia.
Qed.

Theorem hold_cause d0 t s k i v : PRun d0 t s -> nth_error (holds t) k = Some (i, v) ->
  exists t1 t2 s1, t = t1 ++ PHold i v :: t2 /\ k = length (holds t1) /\ PRun d0 t1 s1 /\ f_shows F (p_dn s1) i v.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (prun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct e; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as -> ->.
  exists t1, t2, s1. split; [reflexivity|]. split; [unfold holds; lia|]. split; [exact R1|]. inversion S; subst. assumption.
Qed.
Theorem pick_cause d0 t s k h : PRun d0 t s -> nth_error (picks t) k = Some h ->
  exists t1 t2 s1, t = t1 ++ PPick h :: t2 /\ k = length (picks t1) /\ PRun d0 t1 s1 /\ PickOk t1 (p_up s1) h.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (prun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct e; try (destruct j; discriminate N). destruct j as [|[|j]]; try discriminate N. injection N as ->.
  exists t1, t2, s1. split; [reflexivity|]. split; [unfold picks; lia|]. split; [exact R1|]. inversion S; subst. assumption.
Qed.
Theorem send_cause d0 t s n x : PRun d0 t s -> nth_error (sends t) n = Some x ->
  exists t1 e t2, t = t1 ++ PSend (sd_conn x) e (sd_src x) :: t2 /\ n = length (sends t1) /\ ev_begun e = [sd_inst x] /\ MadeOf t1 (sd_src x) (qi_req (sd_inst x)).
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (prun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct S as [| | | |d l b e b' m y src _ B M| |]; try (destruct j; discriminate N). cbn beta iota in N. rewrite B in N. destruct j as [|[|j]]; try discriminate N. injection N as <-.
  exists t1, e, t2. cbn [sd_conn sd_src sd_inst]. split; [reflexivity|]. split; [unfold sends; lia|]. auto.
Qed.
Theorem give_cause d0 t s n x src : PRun d0 t s -> nth_error (gives t) n = Some (x, src) ->
  exists t1 e srcs t2, t = t1 ++ PGive e srcs :: t2 /\ In (x, src) (combine (f_puts F e) srcs) /\ GivenOf t1 x src.
Proof.
  intros R N. apply nth_flat in N as (t1 & e & t2 & j & -> & N & E). destruct (prun_at _ _ _ _ _ R) as (s1 & s2 & R1 & S).
  destruct S as [|d ups e d' srcs _ _ B| | | | |]; try (destruct j; discriminate N). cbn beta iota in N. apply nth_error_In in N.
  exists t1, e, srcs, t2. split; [reflexivity|]. split; [exact N|]. clear -B N. induction B as [|y z l l' H _ IH]; [destruct N|]. destruct N as [N|N]; [injection N as -> ->; exact H|auto].
Qed.
(** The response a new one is made of stood read, or was being read, before
    the new one was generated. *)
Corollary give_after_pick d0 t s n x src k : PRun d0 t s -> nth_error (gives t) n = Some (x, src) -> named src = Some k ->
  exists t1 h t2 e srcs t3 s1, t = t1 ++ PPick h :: t2 ++ PGive e srcs :: t3 /\ In (x, src) (combine (f_puts F e) srcs) /\ k = length (picks t1) /\ PRun d0 t1 s1 /\ PickOk t1 (p_up s1) h /\
    match src with Own => False | OfHand _ => g_pass G h x | InPlace _ => g_instead G h x end.
Proof.
  intros R N K. destruct (give_cause _ _ _ _ _ _ R N) as (ta & e & srcs & t3 & -> & I & Gv). destruct (prun_app _ _ _ _ R) as (sa & Ra).
  destruct src as [|k0|k0]; [discriminate K|..]; injection K as ->; destruct Gv as (h & Nh & C); destruct (pick_cause _ _ _ _ _ Ra Nh) as (t1 & t2 & s1 & -> & Ek & R1 & Ok);
    exists t1, h, t2, e, srcs, t3, s1; (split; [rewrite <- app_assoc; reflexivity|auto]).
Qed.

(** ** Later events only add *)
Theorem records_kept t t' : holds (t ++ t') = holds t ++ holds t' /\ picks (t ++ t') = picks t ++ picks t' /\ sends (t ++ t') = sends t ++ sends t' /\ gives (t ++ t') = gives t ++ gives t' /\
  down_ev (t ++ t') = down_ev t ++ down_ev t' /\ forall c, up_ev c (t ++ t') = up_ev c t ++ up_ev c t'.
Proof. repeat split; intros; apply flat_map_app. Qed.
Lemma nth_kept {A : Type} (l m : list A) n x : nth_error l n = Some x -> nth_error (l ++ m) n = Some x.
Proof. intros N. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Lemma givenof_more t t' x src : GivenOf t x src -> GivenOf (t ++ t') x src.
Proof.
  destruct (records_kept t t') as (_ & E & _). destruct src as [|k|k]; cbn [GivenOf]; [auto|..]; intros (h & N & C); exists h; rewrite E; auto using nth_kept.
Qed.
Lemma madeof_more t t' src q : MadeOf t src q -> MadeOf (t ++ t') src q.
Proof. destruct (records_kept t t') as (E & _). destruct src as [k|]; cbn [MadeOf]; [|auto]. intros (i & v & N & C). exists i, v. rewrite E. auto using nth_kept. Qed.
(** A response taken in hand whole stays where it was read. *)
Theorem pick_read d0 t s k h n r : PRun d0 t s -> nth_error (picks t) k = Some h -> h_view h = Read n r ->
  exists e fin, nth_error (reads_in (up_ev (h_conn h) t)) n = Some (mkReading (h_for h) r (h_at h) e fin).
Proof.
  intros R N V. destruct (pick_cause _ _ _ _ _ R N) as (t1 & t2 & s1 & -> & _ & _ & (k0 & s0 & _ & _ & Ok)). rewrite V in Ok. destruct Ok as (e & fin & Nr).
  exists e, fin. destruct (records_kept t1 (PPick h :: t2)) as (_ & _ & _ & _ & _ & E). rewrite E. unfold reads_in in *. rewrite flat_map_app. exact (nth_kept _ _ _ _ Nr).
Qed.
End Proxy.

Arguments PDown {F}. Arguments PGive {F}. Arguments POpen {F}. Arguments PUp {F}. Arguments PSend {F}. Arguments PHold {F}. Arguments PPick {F}.
Arguments CDown {F}. Arguments COpen {F}. Arguments CUp {F}.
Arguments mkPst {F}. Arguments p_dn {F}. Arguments p_up {F}.
Arguments down_ev {F}. Arguments up_ev {F}. Arguments holds {F}. Arguments picks {F}. Arguments sends {F}. Arguments gives {F}. Arguments conns {F}.
Arguments PickOk {F}. Arguments PRun {F}. Arguments PStep {F}. Arguments CRun {F}. Arguments CStep {F}. Arguments MadeOf {F}. Arguments GivenOf {F}.

(** ** Every execution of the connections has its history
    For an intermediary that may ask and answer on its own; so the acts
    between the connections add no condition to what the connections do. *)
Definition alone (F : front) : program F := mkProgram F (fun _ _ => False) (fun _ => True) (fun _ _ => False) (fun _ _ => False) (fun _ => True).
Theorem lift F cu su d0 l s : CRun cu su d0 l s -> exists t, PRun (alone F) cu su d0 t s /\ conns t = l.
Proof.
  induction 1 as [|l s e s' _ (t & R & <-) S]; [exists []; split; [constructor|reflexivity]|].
  assert (X : exists e', PStep (alone F) cu su t s e' s' /\ ev_conn F e' = [e]).
  { destruct S as [d ups e d' H|d ups|d l b e b' m H].
    - assert (A : forall l, Forall2 (GivenOf (alone F) t) l (map (fun _ => Own) l)) by (induction l as [|x l IHl]; constructor; [exact I|exact IHl]).
      assert (D : f_puts F e = [] \/ f_puts F e <> []) by (destruct (f_puts F e); [left; reflexivity|right; discriminate]). destruct D as [E|E].
      + exists (PDown e). split; [constructor; assumption|reflexivity].
      + exists (PGive e (map (fun _ => Own) (f_puts F e))). split; [constructor; [exact H|exact E|apply A]|reflexivity].
    - exists POpen. split; [constructor|reflexivity].
    - destruct (ev_begun e) as [|x xs] eqn:E; [exists (PUp (length l) e); split; [constructor; assumption|reflexivity]|].
      pose proof (begun_one _ _ _ E). subst xs. exists (PSend (length l) e None). split; [econstructor; [exact H|exact E|exact I]|reflexivity]. }
  destruct X as (e' & S' & E). exists (t ++ [e']). split; [exact (PR_step _ _ _ _ _ _ _ _ _ R S')|]. unfold conns in *. rewrite flat_one, E. reflexivity.
Qed.

(** ** HTTP/1.1 downstream

    A request is before the intermediary with its header section alone,
    while the server reads the content, or whole. *)
Inductive qview := Headed (q : request) | Whole (q : request).
Definition shown (b : cconn * sconn) (i : nat) (v : qview) : Prop :=
  match v with
  | Headed q => i = length (s_log (snd b)) /\ s_mode (snd b) = Bodying q
  | Whole q => nth_error (s_log (snd b)) i = Some (Took q)
  end.
Definition h1_front (cd : ccfg) (sd : scfg) : front := mkFront (cconn * sconn) xev qview rinst (XStep cd sd) shown ev_gens (fun g => (ri_group g, ri_ord g)).
Theorem h1_down cd sd G cu su t s : PRun (F := h1_front cd sd) G cu su jfresh t s -> XRun cd sd (down_ev t) (p_dn s).
Proof. intros R. apply down_proj in R. induction R as [|l d e d' _ IH S]; [constructor|exact (XR_step _ _ _ _ _ _ IH S)]. Qed.
Corollary h1_gives cd sd G cu su t s : PRun (F := h1_front cd sd) G cu su jfresh t s -> map fst (gives t) = gens (down_ev t).
Proof. intros R. exact (gives_puts _ _ _ _ _ _ _ R). Qed.
