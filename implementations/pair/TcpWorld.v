(** * DELTA-D2-C2-A (file TcpWorld): what happens at one end, and what the
      other end has of it

    [OuterWorld.phist_o] joins the programs by octets that were written and
    octets that were read.  What is between, and who knows what of the end of a
    connection, is not in its state.  Here that is put beside it; the steps of
    the programs are those of [pstep_o], and none is added ([lay_under]).

    For each connection and each end [s] of it, [l_dir i s] is what the system
    at the OTHER end has of the sending of [s]:
    - [d_in]: how many octets have arrived there, read or not;
    - [d_rst]: [s] was aborted (RST): closed with octets that it never read;
    - [d_told]: the end of the connection, as it has arrived there: [Fin],
      [Rst], or [Cut] (the path failed, which neither end did, [l_cut]).
    For each client [k], at nginx:
    - [l_sent]: [u->request_sent] of its attempt: the first call to write the
      request was made, whatever it gave;
    - [l_saw]: nginx has found that the client is gone
      (ngx_http_upstream_check_broken_connection sets [c->error]).
    [l_log]: why each attempt ended, and why nginx closed a connection.

    So there are four kinds of step that are not of a program's reading or
    writing: octets or an end arrive ([LsLine]), a path fails ([LsCut]), a call
    writes nothing ([LsCall]), nginx finds its client gone ([LsSee]).

    [Lawful]: what a step of a program needs of this.  It reads only what has
    arrived; it writes nothing behind its own end or to an end that is known to
    be dead; it finds an end only when one has arrived; and once nginx has
    found its client gone, it only winds up ([Leaving]).
    [Why]: an attempt ends for a cause that nginx has before it ([Found]), and
    whether another follows is what the source decides with the flag, the
    method and that cause ([decide], over [TryRule.again]).

    Timers ([armed_tx], [armed_side]): there is no clock.  A timer is set where
    the source sets it, may fire at any time while it is set, and need not.

    Read by hand from nginx 1.31.10 (docs/delta-d2-c2-a.md has the lines).

    - [lay_under]: each execution is one of [phist_o], with the same states;
    - [fit_all]: read <= arrived <= written, and each end that arrived is one
      that happened.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes HFServerRead.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolLoans PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld TryRule TryBook TcpLine.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

(** ** The state *)
Inductive stop := Fin | Rst | Cut.
Record dir := Dir { d_in : nat; d_rst : bool; d_told : option stop }.
Inductive timer := TmConnect | TmSend | TmRead | TmHead | TmBody | TmDrain | TmOut | TmKeep | TmLinger.
(** Why an attempt ended: an end of the connection was found, a timer fired,
    the head was not one, or nginx had a trouble of its own. *)
Inductive cause := Stopped (x : stop) | Timed (t : timer) | BadHead | Itself.
Inductive reason := RePeer | ReTimer (t : timer) | ReDone | ReOther.
Inductive note := NtEnd (c j k n : nat) (f : fate) (q : option cause) | NtShut (i : conn) (r : reason).
Record lworld := LW { l_w : oworld; l_dir : conn -> endp -> dir; l_cut : conn -> bool; l_sent : nat -> bool; l_saw : nat -> bool; l_log : list note }.
Definition told (l : lworld) (i : conn) (s : endp) : option stop := d_told (l_dir l i s).
Definition arrived (l : lworld) (i : conn) (s : endp) : nat := d_in (l_dir l i s).

Definition conn_eqb (i j : conn) : bool := match i, j with Dn a, Dn b | Up a, Up b => a =? b | _, _ => false end.
Definition endp_eqb (s t : endp) : bool := match s, t with Front, Front | Back, Back => true | _, _ => false end.
Lemma conn_is i j : conn_eqb i j = true <-> i = j.
Proof. destruct i, j; cbn; rewrite ?Nat.eqb_eq; split; congruence. Qed.
Lemma endp_is s t : endp_eqb s t = true <-> s = t. Proof. destruct s, t; cbn; split; congruence. Qed.
Definition set_dir (i : conn) (s : endp) (d : dir) (f : conn -> endp -> dir) : conn -> endp -> dir := fun j t => if conn_eqb j i && endp_eqb t s then d else f j t.
Definition set_cut (i : conn) (f : conn -> bool) : conn -> bool := fun j => if conn_eqb j i then true else f j.
Lemma set_at i s d f : set_dir i s d f i s = d.
Proof. unfold set_dir. now rewrite (proj2 (conn_is i i) eq_refl), (proj2 (endp_is s s) eq_refl). Qed.
Lemma set_off i s d f j t : (j, t) <> (i, s) -> set_dir i s d f j t = f j t.
Proof. unfold set_dir. intros N. destruct (conn_eqb j i) eqn:A; [|reflexivity]. destruct (endp_eqb t s) eqn:B; [|reflexivity]. apply conn_is in A. apply endp_is in B. congruence. Qed.
Lemma set_dec i s (j : conn) (t : endp) : (j, t) = (i, s) \/ (j, t) <> (i, s).
Proof. destruct (conn_eqb j i && endp_eqb t s) eqn:E; [left|right]; [apply andb_true_iff in E as (A & B); apply conn_is in A; apply endp_is in B; congruence|intros [= -> ->]; rewrite (proj2 (conn_is i i) eq_refl), (proj2 (endp_is s s) eq_refl) in E; discriminate]. Qed.
Lemma cut_more i f j : f j = true -> set_cut i f j = true. Proof. unfold set_cut. destruct (conn_eqb j i); auto. Qed.
Lemma cut_at i f : set_cut i f i = true. Proof. unfold set_cut. now rewrite (proj2 (conn_is i i) eq_refl). Qed.

(** ** Between the ends *)
Inductive Travels (l : lworld) (i : conn) (s : endp) : dir -> Prop :=
| TvOctets n : told l i s = None -> arrived l i s < n -> n <= wrote (l_w l) i s -> Travels l i s (Dir n (d_rst (l_dir l i s)) None)
| TvFin : quit (l_w l) i s = true -> told l i s = None -> arrived l i s = wrote (l_w l) i s -> Travels l i s (Dir (arrived l i s) (d_rst (l_dir l i s)) (Some Fin))
(* a socket that is closed with octets for it that were not read *)
| TvAbort : away (l_w l) i s = true -> took (l_w l) i s < wrote (l_w l) i (other s) -> d_rst (l_dir l i s) = false -> Travels l i s (Dir (arrived l i s) true (told l i s))
| TvRst : d_rst (l_dir l i s) = true -> told l i s <> Some Rst -> Travels l i s (Dir (arrived l i s) true (Some Rst))
| TvCut : l_cut l i = true -> told l i s = None \/ told l i s = Some Fin -> Travels l i s (Dir (arrived l i s) (d_rst (l_dir l i s)) (Some Cut)).

(** ** The timers *)
(** Toward the origin.  The read timer is set when the whole request was given
    to the system (2274), or a body is read; while the request is not all
    written, the timer is that of the sending (2205); before its first call, on
    a new connection, that of the connect (1737). *)
Definition armed_tx (sent : bool) (x : X.tx) (t : timer) : Prop := match X.t_ph x, t with
  | X.THead _ ca, TmConnect => ca = false /\ sent = false
  | X.THead _ _, TmSend | X.TBody _ _ _ _, TmSend => sent = true /\ X.t_put x < len (X.t_text x)
  | X.THead _ _, TmRead => X.t_put x = len (X.t_text x) | X.TBody _ _ _ _, TmRead => True
  | _, _ => False end.
(** Toward a client, in either role of nginx. *)
Definition armed_side (n : D.st) (t : timer) : Prop := match t with
  | TmHead => match D.s_cur n with Some o => D.o_hand o = false | None => D.s_next n = None end
  | TmKeep => D.s_cur n = None /\ D.s_next n <> None
  | TmBody => D.k_read (D.s_ctl n) = true | TmDrain => D.k_disc (D.s_ctl n) = true /\ D.k_resp (D.s_ctl n) = false
  | TmOut => D.s_out n <> [] | TmLinger => D.k_ling (D.s_ctl n) = true | _ => False end.

(** ** Why an attempt ends *)
Definition tx_of (w : oworld) (k : nat) : option X.tx := q_tx (m_cl (o_px w) k).
Definition back (w : oworld) (i : conn) : D.st := match i with Dn k => side_o w k | Up c => o_or w c end.
(** What nginx has before it when it gives up connection [c].  The end of the
    other side is found behind all octets that had arrived.  How much each
    says: for [Stopped] that this end had arrived; for [Timed] only that the
    timer was set, not that it was due; for [BadHead] only that octets are there
    that were not used, not that they are no head; for [Itself] nothing.  The
    last three are causes that the model may choose, not causes that it has
    found. *)
Definition Found (l : lworld) (k c : nat) (x : X.tx) (q : cause) : Prop := match q with
  | Stopped Fin => told l (Up c) Back = Some Fin /\ took (l_w l) (Up c) Front = arrived l (Up c) Back
  | Stopped z => told l (Up c) Back = Some z
  | Timed t => armed_tx (l_sent l k) x t
  | BadHead => exists u, con_o (l_w l) c = Some u /\ X.there u <> []
  | Itself => True end.
(** The kind of failure that ngx_http_upstream_next is called with; a trouble
    of nginx itself goes to ngx_http_upstream_finalize_request. *)
Definition kind (q : cause) : option why := match q with Stopped _ => Some WError | Timed _ => Some WTimeout | BadHead => Some WHeader | Itself => None end.
Definition decide (ca sent o : bool) (q : cause) : bool := match kind q with Some w => again dflt ca sent o w | None => false end.
Inductive Why (l : lworld) (k c : nat) (x : X.tx) : fate -> option cause -> Prop :=
| WhDone cl : X.t_ph x = X.TDone c cl -> Why l k c x FDone None
| WhEof co cl : X.t_ph x = X.TBody c X.FEnd co cl -> Found l k c x (Stopped Fin) -> Why l k c x FDone (Some (Stopped Fin))
| WhCut f co cl q : X.t_ph x = X.TBody c f co cl -> Found l k c x q -> (f = X.FEnd -> q <> Stopped Fin) -> Why l k c x FCut (Some q)
| WhOwn ca q : X.t_ph x = X.THead c ca -> Found l k c x q -> l_saw l k = false -> (forall m, X.method_of (side_o (l_w l) k) m -> decide ca (l_sent l k) (once_b m) q = false) -> Why l k c x FOwn (Some q)
| WhAgain ca q m : X.t_ph x = X.THead c ca -> Found l k c x q -> l_saw l k = false -> X.method_of (side_o (l_w l) k) m -> decide ca (l_sent l k) (once_b m) q = true -> Why l k c x FAgain (Some q)
| WhLeft : Why l k c x FLeft None.

(** ** What a step of a program needs *)
Definition said (x : stop) : ending := match x with Fin => EFin | _ => ELost end.
Definition Leaving (w w' : oworld) (k : nat) : Prop := (tx_of w' k = tx_of w k \/ tx_of w' k = None) /\ D.s_resp (side_o w' k) = D.s_resp (side_o w k) /\ forall c, X.tx_on (tx_of w k) = Some c -> wrote w' (Up c) Front = wrote w (Up c) Front.
Record Lawful (l : lworld) (w' : oworld) : Prop := mkLawful {
  la_read : forall i s, took w' i s <= arrived l i (other s);
  la_write : forall i s, wrote w' i s = wrote (l_w l) i s \/ (quit (l_w l) i s = false /\ (told l i (other s) = None \/ told l i (other s) = Some Fin));
  la_sees : forall k, seen (o_ev w' k) = seen (o_ev (l_w l) k) \/ exists x, told l (Dn k) Back = Some x /\ seen (o_ev w' k) = said x;
  la_gone : forall i, D.k_gone (D.s_ctl (back (l_w l) i)) = false -> D.k_gone (D.s_ctl (back w' i)) = true -> D.s_cur (back w' i) = D.s_cur (back (l_w l) i) -> told l i Front <> None;
  la_saw : forall k, l_saw l k = true -> Leaving (l_w l) w' k }.
Definition Ends (w w' : oworld) (k c : nat) : Prop := X.tx_on (tx_of w k) = Some c /\ X.tx_on (tx_of w' k) = None.
Definition Shuts (w w' : oworld) (i : conn) : Prop := D.s_shut (back w i) = false /\ D.s_shut (back w' i) = true.
Definition Shut_why (l : lworld) (i : conn) (r : reason) : Prop := match r with
  | RePeer => told l i Front <> None | ReTimer t => armed_side (back (l_w l) i) t | ReDone => D.k_end (D.s_ctl (back (l_w l) i)) = true | ReOther => True end.
Inductive notes (l : lworld) (w' : oworld) : list note -> Prop :=
| NsNone : (forall k c, ~ Ends (l_w l) w' k c) -> (forall i, ~ Shuts (l_w l) w' i) -> notes l w' []
| NsEnd k c x f q : tx_of (l_w l) k = Some x -> Ends (l_w l) w' k c -> f = fate_of (as_one (o_px (l_w l)) k) (as_one (o_px w') k) c -> Why l k c x f q ->
    notes l w' [NtEnd c (pred (asked_on (m_cs (o_px (l_w l))) c)) k (X.t_no x) f q]
| NsShut i r : (forall k c, ~ Ends (l_w l) w' k c) -> Shuts (l_w l) w' i -> Shut_why l i r -> notes l w' [NtShut i r].
(** The flag: unset when a connection is taken, set by the first call. *)
Definition sent_next (l : lworld) (w' : oworld) (k : nat) : bool := match X.tx_on (tx_of (l_w l) k), X.tx_on (tx_of w' k) with
  | Some c, Some _ => l_sent l k || (wrote (l_w l) (Up c) Front <? wrote w' (Up c) Front) | _, _ => false end.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).
Inductive lstep (l : lworld) : lworld -> Prop :=
| LsLine i s d : Travels l i s d -> lstep l (LW (l_w l) (set_dir i s d (l_dir l)) (l_cut l) (l_sent l) (l_saw l) (l_log l))
| LsCut i : l_cut l i = false -> lstep l (LW (l_w l) (l_dir l) (set_cut i (l_cut l)) (l_sent l) (l_saw l) (l_log l))
| LsCall k c : X.tx_on (tx_of (l_w l) k) = Some c -> quit (l_w l) (Up c) Front = false -> l_sent l k = false -> l_saw l k = false ->
    lstep l (LW (l_w l) (l_dir l) (l_cut l) (put k true (l_sent l)) (l_saw l) (l_log l))
| LsSee k : tx_of (l_w l) k <> None -> told l (Dn k) Front <> None -> l_saw l k = false ->
    lstep l (LW (l_w l) (l_dir l) (l_cut l) (l_sent l) (put k true (l_saw l)) (l_log l))
| LsDo w' N : Step (l_w l) w' -> Lawful l w' -> notes l w' N -> lstep l (LW w' (l_dir l) (l_cut l) (sent_next l w') (l_saw l) (l_log l ++ N)).
Record lstart (l : lworld) : Prop := mkLstart {
  ls_w : pstart_o (l_w l); ls_dir : forall i s, l_dir l i s = Dir 0 false None; ls_cut : forall i, l_cut l i = false; ls_sent : forall k, l_sent l k = false; ls_saw : forall k, l_saw l k = false; ls_log : l_log l = [] }.
Definition lhist : (nat -> lworld) -> nat -> Prop := Hist.Hist lstart lstep.

(** ** The same executions *)
Theorem lay_under h M : lhist h M -> exists g N f, phist_o rd cd1 cd2 hostv g N /\ f M = N /\ (forall i j, i <= j -> j <= M -> f i <= f j) /\ forall n, n <= M -> g (f n) = l_w (h n).
Proof.
  intros [I St]. destruct (follow Step (fun l w => w = l_w l) h M (l_w (h 0)) eq_refl) as (g & N & f & G0 & G & Fm & Mo & A).
  - intros n t L ->. destruct (St n L) as [i s d _|i _|k c _ _ _ _|k _ _ _|w' N' S _ _]; cbn [l_w]; eexists; (split; [|reflexivity]); first [apply star_refl|exact (star_one _ _ _ S)].
  - exists g, N, f. split; [split; [rewrite G0; exact (ls_w _ I)|exact G]|]. auto.
Qed.

(** ** Read, arrived, written; and an end that arrived is one that happened *)
Record Fit (l : lworld) : Prop := mkFit {
  fi_read : forall i s, took (l_w l) i s <= arrived l i (other s);
  fi_in : forall i s, arrived l i s <= wrote (l_w l) i s;
  fi_fin : forall i s, told l i s = Some Fin -> quit (l_w l) i s = true /\ arrived l i s = wrote (l_w l) i s;
  fi_rst : forall i s, told l i s = Some Rst -> d_rst (l_dir l i s) = true;
  fi_abort : forall i s, d_rst (l_dir l i s) = true -> away (l_w l) i s = true;
  fi_cut : forall i s, told l i s = Some Cut -> l_cut l i = true;
  fi_saw : forall k, l_saw l k = true -> told l (Dn k) Front <> None }.
Lemma fit_start l : lstart l -> Fit l.
Proof.
  intros [A B C D E F]. split; unfold told, arrived; try (intros k; rewrite E; discriminate); intros i s; rewrite ?B; cbn; try discriminate; try lia.
  pose proof (lined_start _ A i s) as L. assert (Z : wrote (l_w l) i (other s) = 0); [|rewrite Z in L; exact L].
  destruct A as [A1 A2 A3]. destruct i as [k|c], s; cbn; unfold con_o, side_o; rewrite ?A1, ?A2, ?A3; cbn; try reflexivity. destruct c; reflexivity.
Qed.
Lemma fit_step l l' : lstep l l' -> Fit l -> Fit l'.
Proof.
  intros S [F1 F2 F3 F4 F5 F6 F7]. destruct S as [i s d T|i _|k c _ _ _ _|k _ Te _|w' N S La _].
  - (* something arrives *)
    assert (Q : arrived l i s <= d_in d /\ d_in d <= wrote (l_w l) i s /\ (d_told d = Some Fin -> quit (l_w l) i s = true /\ d_in d = wrote (l_w l) i s) /\ (d_told d = Some Rst -> d_rst d = true) /\ (d_rst d = true -> away (l_w l) i s = true) /\ (d_told d = Some Cut -> l_cut l i = true) /\ (told l i s <> None -> d_told d <> None)).
    { pose proof (F2 i s). destruct T as [n T L L'|Q T E|A L R|R T|C T]; cbn [d_in d_told d_rst]; (split; [lia|]); (split; [lia|]); repeat split; intros; try discriminate; try congruence; auto; try (apply F3; assumption); try exact (F6 _ _ H0). }
    destruct Q as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7).
    split; unfold told, arrived; cbn [l_w l_dir l_cut l_saw]; try (intros j t; destruct (set_dec i s j t) as [[= -> ->]|N]; [rewrite set_at; auto|rewrite set_off by exact N; auto; try apply F2; try exact (F3 _ _); try exact (F4 _ _); try exact (F5 _ _); try exact (F6 _ _)]).
    + intros j t. destruct (set_dec i s j (other t)) as [[= -> E]|N]; [|rewrite set_off by exact N; apply F1]. rewrite E, set_at. specialize (F1 i t). rewrite E in F1. lia.
    + intros k Sk. specialize (F7 k Sk). destruct (set_dec i s (Dn k) Front) as [[= <- <-]|N]; [rewrite set_at; exact (Q7 F7)|rewrite set_off by exact N; exact F7].
  - split; auto. intros j t E. exact (cut_more _ _ _ (F6 _ _ E)).
  - split; auto.
  - split; auto. intros j. cbn [l_saw]. destruct (Nat.eq_dec j k) as [->|N]; [intros _; exact Te|rewrite put_off by exact N; apply F7].
  - split; cbn [l_w l_dir l_cut l_saw]; auto.
    + exact (la_read _ _ La).
    + intros i s. exact (Nat.le_trans _ _ _ (F2 i s) (wrote_grows _ _ _ _ _ _ i s S)).
    + intros i s E. destruct (F3 i s E) as (Q & A). split; [exact (quit_stays _ _ _ _ _ _ _ _ S Q)|]. destruct (la_write _ _ La i s) as [W|(W & _)]; [|congruence]. change (arrived l i s = wrote w' i s). congruence.
    + intros i s E. exact (away_stays _ _ _ _ _ _ _ _ S (F5 _ _ E)).
Qed.
Theorem fit_all h M n : lhist h M -> n <= M -> Fit (h n).
Proof. intros H L. exact (Hist.hist_all _ _ Fit h M fit_start (fun a b J S => fit_step a b S J) H n L). Qed.

(** What has arrived, been told, been found or been noted stays. *)
Record Later (l l' : lworld) : Prop := mkLater {
  lt_in : forall i s, arrived l i s <= arrived l' i s; lt_told : forall i s, told l i s <> None -> told l' i s <> None; lt_cut : forall i, l_cut l i = true -> l_cut l' i = true;
  lt_rst : forall i s, d_rst (l_dir l i s) = true -> d_rst (l_dir l' i s) = true; lt_saw : forall k, l_saw l k = true -> l_saw l' k = true; lt_log : More (l_log l) (l_log l') }.
Lemma later_step l l' : lstep l l' -> Later l l'.
Proof.
  intros S. assert (Z : forall N, More (l_log l) (l_log l ++ N)) by (intros N; exists N; reflexivity). destruct S as [i s d T|i _|k c _ _ _ _|k _ _ _|w' N _ _ _]; split; unfold told, arrived; cbn [l_dir l_cut l_saw l_log]; auto using more_refl.
  - intros j t. destruct (set_dec i s j t) as [[= -> ->]|N]; [|rewrite set_off by exact N; lia]. rewrite set_at. destruct T; cbn [d_in]; unfold arrived in *; lia.
  - intros j t. destruct (set_dec i s j t) as [[= -> ->]|N]; [|rewrite set_off by exact N; auto]. rewrite set_at. destruct T; cbn [d_told]; unfold told in *; congruence.
  - intros j t. destruct (set_dec i s j t) as [[= -> ->]|N]; [|rewrite set_off by exact N; auto]. rewrite set_at. destruct T; cbn [d_rst]; auto.
  - intros j. apply cut_more.
  - intros j E. destruct (Nat.eq_dec j k) as [->|N]; [apply put_at|rewrite put_off by exact N; exact E].
Qed.
Lemma later_refl l : Later l l. Proof. split; auto using more_refl. Qed.
Lemma later_trans a b c : Later a b -> Later b c -> Later a c.
Proof. intros [A1 A2 A3 A4 A5 A6] [B1 B2 B3 B4 B5 B6]. split; eauto using more_trans. intros i s. exact (Nat.le_trans _ _ _ (A1 i s) (B1 i s)). Qed.
Theorem later_all h M n m : lhist h M -> n <= m -> m <= M -> Later (h n) (h m).
Proof. intros H L. induction L as [|m L IH]; intros Lm; [apply later_refl|]. exact (later_trans _ _ _ (IH ltac:(lia)) (later_step _ _ (Hist.hi_step _ _ _ _ H m ltac:(lia)))). Qed.
End WORLD.
