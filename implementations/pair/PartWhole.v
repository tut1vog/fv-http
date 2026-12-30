(** * IV1326-IV1328 (file PartWhole): nginx in front of nginx at any moment,
      judged by the interface of SD 2.1

    [WholeLinks.whole_sd21] judged a history by [ConnSide.conn_side], a side
    of its own.  Here the same history, with the same records, is an
    execution of [TRLink.JRun] over the interface of SD 2.1 itself, at every
    moment of [ClientRun.Domain_w]: no connection has to be over, no response
    has to be complete.

    - [taken_p], [sent_p]: what is on record.  They say what [taken_w] and
      [sent_w] of [WholeLinks] say, at the moment at which the octet was made
      or the request begun ([same_taken], [same_sent]);
    - [ngx_rightly]: they are as [PartLink.Rightly] asks;
    - [ngx_link] (IV1326): over [TRLinks.engine1], so with [pledge1] as the
      side of each connection, there is such an execution, all of it is on
      record, and there is no desync;
    - [ngx_link_part] (IV1327): so there is over [TRPart1.engine_part], on
      which is also what was read of a response before its end, and what the
      client used of it;
    - [ngx_link_source] (IV1328): what the client uses for a request, of such
      a response too, was taken from octets that the origin made for a
      request that was sent for that very one.

    The premises besides those of the domain: the configurations go on on one
    connection, and the texts keep it open where it is used again
    ([PartText.Keeps_part]).  The connections upstream after the first have
    no server in the models; what the proxy sent there is not on the
    execution, and nothing came from there ([PairInst.later_empty]).
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TROrigin TRRelay TRLink TRLinks TRMade1 TRPart1 TRHop QARead QABound HFXInst HFXOctets.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFAssoc HFPersist HFSeq HFServerConn HFClientConn HFConn HFXRun.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose Hist CommFacts.
From DMNginx Require NgxSide NgxFacts NgxOrigin.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyLife.
From DMJoint Require Import NgxCorr NgxReadsAs ReqAgree RespAgree ReuseAgree PairFacts PairSD.
From IVPair Require Import PairLined ClientTexts ClientRun GoodText ClientOwn WholeLined ConnSide ConnRun ConnDrawn WholeConn LinkRun WholeLinks OverNgx PartRun PartSeen PartFull PartText PartConn PartHeld PartNgx PartLink.
From IVPair Require PairInst PairCover.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation len := List.length.
Local Abbreviation from_client := (Line Down ToServer).
Local Abbreviation to_client := (Line Down ToClient).

(** ** The first moment *)
Fixpoint first_at (Q : nat -> bool) (n : nat) : option nat := match n with 0 => None | S n => match first_at Q n with Some k => Some k | None => if Q n then Some n else None end end.
Lemma first_none Q n : first_at Q n = None <-> forall k, k < n -> Q k = false.
Proof.
  induction n as [|n IH]; cbn; [split; [lia|reflexivity]|]. destruct (first_at Q n) as [k|].
  - split; [discriminate|]. intros A. assert (X0 : Some k = None) by (apply IH; intros j J; apply A; lia). discriminate X0.
  - destruct (Q n) eqn:E; [split; [discriminate|intros A; rewrite (A n) in E by lia; discriminate E]|]. split; [|reflexivity]. intros _ k K. destruct (Nat.eq_dec k n) as [->|Ne]; [exact E|]. apply (proj1 IH eq_refl). lia.
Qed.
Lemma first_some Q n k : first_at Q n = Some k <-> k < n /\ Q k = true /\ forall j, j < k -> Q j = false.
Proof.
  assert (One : forall n k, first_at Q n = Some k -> k < n /\ Q k = true /\ forall j, j < k -> Q j = false).
  { clear n k. induction n as [|n IH]; cbn; intros k E; [discriminate E|]. destruct (first_at Q n) as [k0|] eqn:E0; [injection E as <-; destruct (IH _ eq_refl) as (A & B); split; [lia|exact B]|]. destruct (Q n) eqn:En; [|discriminate E]. injection E as <-. split; [lia|]. split; [exact En|]. exact (proj1 (first_none Q n) E0). }
  split; [apply One|]. intros (K & Y & Nf). destruct (first_at Q n) as [k'|] eqn:E; [|rewrite (proj1 (first_none Q n) E k K) in Y; discriminate Y]. apply One in E as (_ & Y' & Nf'). f_equal. destruct (Nat.lt_trichotomy k k') as [Lt|[E|Lt]]; [rewrite (Nf' _ Lt) in Y; discriminate Y|now symmetry|rewrite (Nf _ Lt) in Y'; discriminate Y'].
Qed.

(** ** Where the execution of a connection is cut *)
Lemma shown_cut ql n ll v m sh t1 t2 : Shown_part ql n ll v m sh t1 t2 -> M.labels t1 = [] /\ X.begun (M.conn t2) = [] /\ Hp.wrote_ (M.conn (t1 ++ t2)) = len (HFXOctets.ins HFXOctets.ToClient (M.conn (t1 ++ t2))).
Proof. intros S. destruct (sp_first _ _ _ _ _ _ _ _ S) as (A & _). destruct (tp_first _ _ _ _ _ _ _ _ (sp_told _ _ _ _ _ _ _ _ S)) as (B & _). split; [exact A|]. split; [exact B|]. unfold Hp.wrote_. rewrite M.conn_app, (tp_outs _ _ _ _ _ _ _ _ (sp_told _ _ _ _ _ _ _ _ S)), (tp_in _ _ _ _ _ _ _ _ (sp_told _ _ _ _ _ _ _ _ S)). reflexivity. Qed.
Lemma uses_bare src l : V.bare (part_uses src l) = [].
Proof. unfold part_uses. now rewrite V.bare_old, idle_uses. Qed.
Lemma full_cut ql n ll v m sh pa t1 t2 t : Shown_full ql n ll v m sh pa t1 t2 t -> exists w1 w2, t = w1 ++ w2 /\ M.labels (V.bare w1) = [] /\ X.begun (V.pconn w2) = [].
Proof.
  intros S. exists (map V.PEv t1). eexists. split; [exact (sf_at _ _ _ _ _ _ _ _ _ _ S)|]. destruct (shown_cut _ _ _ _ _ _ _ _ (sf_old _ _ _ _ _ _ _ _ _ _ S)) as (A & B & _). split; [rewrite V.bare_old, (proj1 (proj2 (V.idle_same t1))); exact A|].
  unfold V.pconn. rewrite !V.bare_app, uses_bare, V.bare_old. assert (P : V.bare (part_ev (read_far ll m) pa) = []) by (destruct pa as [[z f]|]; reflexivity). rewrite P, !app_nil_r, (proj1 (V.idle_same t2)). exact B.
Qed.

Section WHOLE.
Variables (c : ccfg) (cd1 cd2 : D.code) (hostv : bytes).
Hypotheses (Ct1 : Contracts cd1) (Ct2 : Contracts cd2) (Nh : hostv <> []) (Ex : Expecting cd2).
Local Abbreviation whole := (whole cd1 cd2 hostv).
Local Abbreviation Dom := (Domain_w cd1 cd2 hostv).
Local Abbreviation says := (Whole_says c cd1 cd2 hostv).
Local Abbreviation px w := (jo_px (w_j (w : whole))).

(** What is on record of the octet [p], and of the request [j] upstream. *)
Definition has_made (h : nat -> whole) (p k : nat) : bool := p <? len (texts (D.s_resp (X.p_n (px (h k))))).
Definition taken_p (h : nat -> whole) (M p : nat) : option (list (nat * (unit * nat))) := option_map (taken_w cd1 cd2 hostv h) (first_at (has_made h p) (S M)).
Definition sent_p (h : nat -> whole) (M j : nat) : option (TROrigin.Origin nat) := sent_w cd1 cd2 hostv h M 0 j.

Section HISTORY.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Local Abbreviation dom := (do_k c cd1 cd2 hostv h M H Do).
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation Lw := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Po := (whole_possible c cd1 cd2 hostv Ct1 h M H Do 1 (le_n 1)).
Local Abbreviation Ch := (whole_chained c cd1 cd2 hostv h M H Do 1 (le_n 1)).
Local Abbreviation made p := (Made_at_ whole says p).
Lemma made_b p k : has_made h p k = true <-> made p (h k).
Proof. unfold has_made. rewrite Nat.ltb_lt. symmetry. apply made_px. Qed.
Lemma first_made p k : first_at (has_made h p) (S M) = Some k <-> k <= M /\ Newly whole h (made p) k.
Proof.
  rewrite first_some. unfold Newly. rewrite made_b. split; intros (K & Y & Nf); (split; [lia|split; [exact Y|]]); intros j J.
  - intros Z. apply made_b in Z. rewrite (Nf j J) in Z. discriminate Z.
  - destruct (has_made h p j) eqn:E; [|reflexivity]. destruct (Nf j J). apply made_b. exact E.
Qed.
Lemma same_taken p k : k <= M -> Newly whole h (made p) k -> taken_p h M p = Some (taken_w cd1 cd2 hostv h k).
Proof. intros K N. unfold taken_p. rewrite (proj2 (first_made p k) (conj K N)). reflexivity. Qed.
Lemma sent_stays k u j i : k <= M -> sent_for (px (h k)) u j = Some i -> sent_for (px (h M)) u j = Some i.
Proof. intros K E. exact (lasting_along _ _ _ _ _ Ct1 Ct2 Nh Ex (fun k => w_j (h k)) M (Behalf u j i) k M (wrun_joint c cd1 cd2 hostv h M H) Do eq_refl K (le_n M) E). Qed.
Lemma same_sent k j : k <= M -> Begun_at whole says 0 j (h k) -> sent_p h M j = sent_w cd1 cd2 hostv h k 0 j.
Proof. intros K B. destruct (sent_begun _ _ _ _ _ _ _ B) as (i & E). unfold sent_p, sent_w. rewrite E, (sent_stays _ _ _ _ K E). reflexivity. Qed.
Theorem ngx_rightly nd : (forall m, (exists k, G k (Written to_client m)) <-> m <= nd) -> Rightly G nd (taken_p h M) (sent_p h M).
Proof.
  intros Wr. constructor.
  - intros p Lp. assert (Md : p < len (texts (D.s_resp (X.p_n (px (h M)))))).
    { destruct (proj2 (Wr nd) (le_n _)) as (k & W). assert (W' : exists k, G k (Written to_client nd)) by eauto. apply (wrote_now c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do) in W'. pose proof (srv_wire c cd1 cd2 hostv h M H Do Down (or_introl eq_refl)) as Sw. unfold PairFacts.jsays in W'. cbn [PairFacts.says wrote srv] in W', Sw. lia. }
    destruct (first_at (has_made h p) (S M)) as [k|] eqn:E; [|pose proof (proj1 (first_none _ _) E M (le_n _)) as X0; unfold has_made in X0; apply Nat.ltb_ge in X0; lia].
    apply first_made in E as (K & N). destruct (ch_took _ _ _ _ _ _ _ Ch k p ltac:(lia) N) as (l & El & Hl). exists l. split; [rewrite (same_taken p k K N); exact El|].
    intros u y q I. destruct (po_took _ _ _ _ _ _ _ Po k p l u y q ltac:(lia) El I N) as (U & _). assert (u = 0) as -> by lia. split; [reflexivity|].
    destruct (Hl _ _ _ I) as (i & m & x & z & g & fin & x' & z' & g' & fin' & P & R & So & Gt & R'). exists k, i, m, x', z', g', fin'. split; [exists x, z, g, fin; split; [split; [exact K|exact P]|exact R]|]. split; [split; [exact K|exact So]|]. split; [split; [exact K|exact Gt]|exact R'].
  - intros k j a z (K & P). assert (B : Begun_at whole says 0 j (h k)) by (exists a, z; exact P). destruct (sent_begun _ _ _ _ _ _ _ B) as (i & E). pose proof (sent_stays _ _ _ _ K E) as EM. exists i, M.
    split; [unfold sent_p, sent_w; now rewrite EM|]. split; [split; [apply le_n|left; exact EM]|].
    destruct (PairCover.behalf_place cd1 cd2 hostv Free [] (fun k => w_j (h k)) M (wrun_joint c cd1 cd2 hostv h M H) Do M 0 j i) as (a' & z1 & q & _ & (k2 & z2 & g & fin & (K2 & Gt))); [split; [apply le_n|exact EM]|].
    destruct (WholeLined.asked_is cd1 cd2 hostv Ct1 (h k2) (jo_k c cd1 cd2 hostv h M H k2 ltac:(lia)) (dom k2 ltac:(lia)) _ _ _ _ _ Gt) as (x & Ei & _). exists k2. do 2 eexists. exact (put_client c cd1 cd2 hostv h M k2 i x ltac:(lia) Ei).
Qed.

(** ** One connection, cut *)
Section CONN.
Variables (cc : ccfg) (sc : scfg) (u : conn) (qu : list (request * bytes)).
Hypotheses (Pc : c_persist cc = true) (Pd : k_persist sc = true) (Lv : k_lv sc = Must) (Nu : Near u) (As : asked_on cd1 cd2 hostv u (h M) qu).
Hypothesis Ke : Keeps_part (k_proxy sc) qu (taken_n (srv cd1 cd2 hostv h M u)) (gave_on cd1 cd2 hostv u (h M)).
Local Abbreviation std := (FvHttp.QARead.std sc).
Lemma near_cut : exists t1 t2 w1 w2 b, PartLink.M.RRun std cc sc (t1 ++ t2) b /\ V.PRun std cc sc (w1 ++ w2) b /\ Full_seen std cc sc G u (w1 ++ w2) (t1 ++ t2) /\
  (PartLink.M.labels t1 = [] /\ X.begun (PartLink.M.conn t2) = []) /\ (PartLink.M.labels (V.bare w1) = [] /\ X.begun (V.pconn w2) = []) /\ Hp.wrote_ (PartLink.M.conn (t1 ++ t2)) = len (HFXOctets.ins HFXOctets.ToClient (PartLink.M.conn (t1 ++ t2))).
Proof.
  destruct (near_so c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u qu Nu As) as (m & pa & So).
  destruct (conn_part cc sc _ u M qu _ _ _ m _ pa Pc Pd Lv Lw (srv_firm c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do u Nu) Ke So) as (t1 & t2 & t & b & R0 & R & (ll & v & _ & Sh) & Fs & _).
  destruct (full_cut _ _ _ _ _ _ _ _ _ _ Sh) as (w1 & w2 & -> & C1 & C2). destruct (shown_cut _ _ _ _ _ _ _ _ (sf_old _ _ _ _ _ _ _ _ _ _ Sh)) as (A1 & A2 & A3). exists t1, t2, w1, w2, b. auto 9.
Qed.
End CONN.
End HISTORY.

(** ** The two connections *)
Section CUT.
Variables (r : FvHttp.QARead.rule) (cc : ccfg) (sc : scfg).
Lemma old_unmade t1 t2 b : FvHttp.TRMade1.RRun r cc sc (t1 ++ t2) b -> FvHttp.TRMade1.labels t1 = [] -> forall x p, ~ TRLink.Is_made (TRLinks.pledge1 r cc sc t1) x p.
Proof.
  intros R E x p. assert (R1 : exists b1, FvHttp.TRMade1.RRun r cc sc t1 b1).
  { clear E. revert b R. induction t2 as [|e t2 IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (TRLinks.rrun_front1 _ _ _ _ _ _ R) as (b1 & R1). exact (IH _ R1). }
  destruct R1 as (b1 & R1). rewrite (TRLinks.made1 _ _ _ _ _ _ _ R1), E. cbn. lia.
Qed.
Lemma old_unasked t1 t2 : HFXInst.begun (FvHttp.TRMade1.conn t2) = [] -> forall i, TRLink.Is_asked (TRLinks.pledge1 r cc sc (t1 ++ t2)) i -> TRLink.Is_asked (TRLinks.pledge1 r cc sc t1) i.
Proof. intros E i (q & Q). exists q. apply TRLinks.asked1 in Q. apply TRLinks.asked1. rewrite FvHttp.TRMade1.conn_app, TRLinks.begun_app, E, app_nil_r in Q. exact Q. Qed.
Lemma part_unmade w1 w2 b : V.PRun r cc sc (w1 ++ w2) b -> FvHttp.TRMade1.labels (V.bare w1) = [] -> forall x p, ~ TRLink.Is_made (V.part_side r cc sc w1) x p.
Proof.
  intros R E x p. destruct (V.prun_fronts _ _ _ _ _ _ R) as (b1 & R1). change (~ TRLink.Is_made (TRLinks.pledge1 r cc sc (V.bare w1)) x p). rewrite (TRLinks.made1 _ _ _ _ _ _ _ (V.prun_bare _ _ _ _ _ R1)), E. cbn. lia.
Qed.
Lemma part_unasked w1 w2 : HFXInst.begun (V.pconn w2) = [] -> forall i, TRLink.Is_asked (V.part_side r cc sc (w1 ++ w2)) i -> TRLink.Is_asked (V.part_side r cc sc w1) i.
Proof. intros E i (q & Q). exists q. apply V.old_asked, TRLinks.asked1 in Q. apply V.old_asked, TRLinks.asked1. rewrite V.pconn_app, TRLinks.begun_app, E, app_nil_r in Q. exact Q. Qed.
End CUT.

(** What is asked of the four configurations, and of the texts of the two
    connections, at the moment [M]. *)
Record Kept (h : nat -> whole) (M : nat) (cc cu : ccfg) (sc su : scfg) (qu : list (request * bytes)) : Prop := mkKept {
  ke_cd : c_persist cc = true /\ k_persist sc = true /\ k_lv sc = Must;
  ke_cu : c_persist cu = true /\ k_persist su = true /\ k_lv su = Must;
  ke_asked : asked_on cd1 cd2 hostv (Up 0) (h M) qu;
  ke_down : Keeps_part (k_proxy sc) (map (fun x => (asked_at x, text_at x)) (starts_of (w_t (h M)))) (taken_n (srv cd1 cd2 hostv h M Down)) (gave_on cd1 cd2 hostv Down (h M));
  ke_up : Keeps_part (k_proxy su) qu (taken_n (srv cd1 cd2 hostv h M (Up 0))) (gave_on cd1 cd2 hostv (Up 0) (h M)) }.

Section LINKS.
Variables (h : nat -> whole) (M : nat).
Hypotheses (H : whist c cd1 cd2 hostv h M) (Do : Dom (h M)).
Variables (cc cu : ccfg) (sc su : scfg) (qu : list (request * bytes)).
Hypothesis Ke : Kept h M cc cu sc su qu.
Local Abbreviation G := (Upto_w c cd1 cd2 hostv h M).
Local Abbreviation Lw := (whole_lined c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation Fi := (srv_firm c cd1 cd2 hostv Ct1 Ct2 Nh Ex h M H Do).
Local Abbreviation rd := (FvHttp.QARead.std sc).
Local Abbreviation ru := (FvHttp.QARead.std su).
Local Abbreviation Sd := (FvHttp.QABound.solid_std sc).
Local Abbreviation Su := (FvHttp.QABound.solid_std su).
Lemma cut_down : exists t1 t2 w1 w2 b, FvHttp.TRMade1.RRun rd cc sc (t1 ++ t2) b /\ V.PRun rd cc sc (w1 ++ w2) b /\ Full_seen rd cc sc G Down (w1 ++ w2) (t1 ++ t2) /\
  (FvHttp.TRMade1.labels t1 = [] /\ HFXInst.begun (FvHttp.TRMade1.conn t2) = []) /\ (FvHttp.TRMade1.labels (V.bare w1) = [] /\ HFXInst.begun (V.pconn w2) = []) /\ Hp.wrote_ (FvHttp.TRMade1.conn (t1 ++ t2)) = len (HFXOctets.ins HFXOctets.ToClient (FvHttp.TRMade1.conn (t1 ++ t2))).
Proof. destruct (ke_cd _ _ _ _ _ _ _ Ke) as (A1 & A2 & A3). exact (near_cut h M H Do cc sc Down _ A1 A2 A3 (or_introl eq_refl) eq_refl (ke_down _ _ _ _ _ _ _ Ke)). Qed.
Lemma cut_up : exists t1 t2 w1 w2 b, FvHttp.TRMade1.RRun ru cu su (t1 ++ t2) b /\ V.PRun ru cu su (w1 ++ w2) b /\ Full_seen ru cu su G (Up 0) (w1 ++ w2) (t1 ++ t2) /\
  (FvHttp.TRMade1.labels t1 = [] /\ HFXInst.begun (FvHttp.TRMade1.conn t2) = []) /\ (FvHttp.TRMade1.labels (V.bare w1) = [] /\ HFXInst.begun (V.pconn w2) = []) /\ Hp.wrote_ (FvHttp.TRMade1.conn (t1 ++ t2)) = len (HFXOctets.ins HFXOctets.ToClient (FvHttp.TRMade1.conn (t1 ++ t2))).
Proof. destruct (ke_cu _ _ _ _ _ _ _ Ke) as (A1 & A2 & A3). exact (near_cut h M H Do cu su (Up 0) qu A1 A2 A3 (or_intror eq_refl) (ke_asked _ _ _ _ _ _ _ Ke) (ke_up _ _ _ _ _ _ _ Ke)). Qed.

(** What there is on record is what [WholeLinks] has. *)
Definition As_seen (a b : TRLink.engine) (e : unit -> TRLink.g_X a) (t : list (TRLink.jev a b)) (nd : nat) (f : TRLink.g_X b -> unit) : Prop :=
  (forall p k, p < nd -> k <= M -> Newly whole h (Made_at_ whole says p) k -> exists l, TRLink.Rec_of a b t (e tt) p (Some l) /\ map (fun x => (fst x, (f (fst (snd x)), snd (snd x)))) l = taken_w cd1 cd2 hostv h k) /\
  (forall j k, k <= M -> Newly whole h (Begun_at whole says 0 j) k -> TRLink.Sent_as a b t 0 j (sent_w cd1 cd2 hostv h k 0 j)).
Lemma same_list (l : list (nat * (unit * nat))) : map (fun x => (fst x, (fst (snd x), snd (snd x)))) l = l.
Proof. induction l as [|(u & y & q) l IH]; [reflexivity|]. cbn. now rewrite IH. Qed.

(** IV1326 *)
Theorem ngx_link : let A := TRLinks.engine1 rd cc sc in let B := TRLinks.engine1 ru cu su in exists t : list (TRLink.jev A B),
  TRLink.JRun A B t /\ TRLink.On_record A B t /\ ~ TRLink.Link_desync A B t /\
  Part_seen rd cc sc G Down (TRLink.dn A B t) /\ Part_seen ru cu su G (Up 0) (TRLink.ups A B 0 t) /\ (forall u, TRLink.ups A B (S u) t = []) /\
  As_seen A B (fun x => x) t (Hp.wrote_ (FvHttp.TRMade1.conn (TRLink.dn A B t))) (fun x => x).
Proof.
  intros A B. destruct cut_down as (t1 & t2 & w1 & w2 & b & R0 & _ & Fs & (C1 & C2) & _), cut_up as (t3 & t4 & w3 & w4 & b' & R0' & _ & Fs' & _ & _ & Al).
  pose proof (fits_old _ _ _ Sd G Down Lw (Fi Down (or_introl eq_refl)) _ _ R0 (fu_seen _ _ _ _ _ _ _ Fs)) as Qd. pose proof (fits_old _ _ _ Su G (Up 0) Lw (Fi (Up 0) (or_intror eq_refl)) _ _ R0' (fu_seen _ _ _ _ _ _ _ Fs')) as Qu.
  set (nd := Hp.wrote_ (FvHttp.TRMade1.conn (t1 ++ t2))) in *. set (nu := Hp.wrote_ (FvHttp.TRMade1.conn (t3 ++ t4))) in *.
  pose proof (ngx_rightly h M H Do nd (ft_wrote _ _ _ _ _ Qd)) as Rt. assert (Am : forall x p, p < nu -> TRLink.g_came B (t3 ++ t4) x p) by (intros x p Lp; cbn [TRLink.g_came TRLinks.engine1 B]; rewrite Al in Lp; exact Lp).
  pose proof (old_unmade _ _ _ _ _ _ R0 C1) as Um. pose proof (old_unasked rd cc sc t1 _ C2) as Ua. pose proof (TRLinks.lawful1 rd cc sc Sd) as LA. pose proof (TRLinks.lawful1 ru cu su Su) as LB.
  exists (one_link A B t1 t2 (t3 ++ t4) (taken_p h M) (sent_p h M)). rewrite one_dn, one_up.
  split; [exact (one_run A B LA LB G Lw t1 t2 (t3 ++ t4) nd nu Qd Qu Um Ua Am _ _ Rt)|]. split; [exact (one_record A B LA LB G Lw t1 t2 (t3 ++ t4) nd nu Qd Qu Um Ua Am _ _ Rt)|]. split; [exact (one_quiet A B LA LB G Lw t1 t2 (t3 ++ t4) nd nu Qd Qu Um Ua Am _ _ Rt Logic.I)|].
  split; [exact (fu_seen _ _ _ _ _ _ _ Fs)|]. split; [exact (fu_seen _ _ _ _ _ _ _ Fs')|]. split; [intros u; apply one_later|]. split.
  - intros p k Lp K N. exists (taken_w cd1 cd2 hostv h k). split; [|apply same_list]. apply (one_rec A B LA LB G Lw t1 t2 (t3 ++ t4) nd nu Qd Qu Um Ua Am _ _ Rt). split; [exact Lp|]. symmetry. exact (same_taken h M p k K N).
  - intros j k K (Bg & _). apply (one_sent A B LA LB G Lw t1 t2 (t3 ++ t4) nd nu Qd Qu Um Ua Am _ _ Rt). split; [reflexivity|]. split; [destruct Bg as (x & z & P); exists k, x, z; split; [exact K|exact P]|]. symmetry. exact (same_sent h M H Do k j K Bg).
Qed.
(** IV1327, IV1328 *)
Theorem ngx_link_part : let A := V.engine_part rd cc sc in let B := V.engine_part ru cu su in exists (t : list (TRLink.jev A B)) d0 u0,
  TRLink.JRun A B t /\ TRLink.On_record A B t /\ ~ TRLink.Link_desync A B t /\
  Full_seen rd cc sc G Down (TRLink.dn A B t) d0 /\ Full_seen ru cu su G (Up 0) (TRLink.ups A B 0 t) u0 /\ (forall u, TRLink.ups A B (S u) t = []) /\
  As_seen A B (fun x => x) t (Hp.wrote_ (V.pconn (TRLink.dn A B t))) (fun x => x) /\
  forall p i, Used_c G Down tt p i -> exists l, TRLink.Rec_of A B t tt p (Some l) /\ forall u y q, In (u, (y, q)) l -> u = 0 /\ exists q' j,
    TRRelay.s_for (V.part_side ru cu su (TRLink.ups A B 0 t)) y q q' /\ TRRelay.s_deeds (V.part_side ru cu su (TRLink.ups A B 0 t)) (TRDesync.Asked q' j) /\ TRLink.Sent_as A B t 0 j (Some (TROrigin.ClientRequest i)).
Proof.
  intros A B. destruct cut_down as (t1 & t2 & w1 & w2 & b & R0 & R & Fs & _ & (C1 & C2) & _), cut_up as (t3 & t4 & w3 & w4 & b' & R0' & R' & Fs' & _ & _ & Al).
  pose proof (fits_part _ _ _ Sd G Down Lw (Fi Down (or_introl eq_refl)) _ _ R0 (fu_seen _ _ _ _ _ _ _ Fs) _ _ R Fs) as Qd. pose proof (fits_part _ _ _ Su G (Up 0) Lw (Fi (Up 0) (or_intror eq_refl)) _ _ R0' (fu_seen _ _ _ _ _ _ _ Fs') _ _ R' Fs') as Qu.
  set (nd := Hp.wrote_ (V.pconn (w1 ++ w2))) in *. set (nu := Hp.wrote_ (V.pconn (w3 ++ w4))) in *.
  pose proof (ngx_rightly h M H Do nd (ft_wrote _ _ _ _ _ Qd)) as Rt. assert (Am : forall x p, p < nu -> TRLink.g_came B (w3 ++ w4) x p) by (intros x p Lp; cbn [TRLink.g_came V.engine_part B]; unfold nu in Lp; rewrite <- (proj1 (fu_same _ _ _ _ _ _ _ Fs')) in *; rewrite Al in Lp; exact Lp).
  pose proof (part_unmade _ _ _ _ _ _ R C1) as Um. pose proof (part_unasked rd cc sc w1 _ C2) as Ua. pose proof (V.part_lawful rd cc sc Sd) as LA. pose proof (V.part_lawful ru cu su Su) as LB.
  assert (Rn := one_run A B LA LB G Lw w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt). assert (Or := one_record A B LA LB G Lw w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt). assert (Nd := one_quiet A B LA LB G Lw w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt Logic.I).
  assert (Rc := one_rec A B LA LB G Lw w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt). assert (Sn := one_sent A B LA LB G Lw w1 w2 (w3 ++ w4) nd nu Qd Qu Um Ua Am _ _ Rt).
  exists (one_link A B w1 w2 (w3 ++ w4) (taken_p h M) (sent_p h M)), (t1 ++ t2), (t3 ++ t4). split; [exact Rn|]. split; [exact Or|]. split; [exact Nd|]. rewrite one_dn, one_up.
  split; [exact Fs|]. split; [exact Fs'|]. split; [intros u; apply one_later|]. split; [split|].
  - intros p k Lp K N. exists (taken_w cd1 cd2 hostv h k). split; [|apply same_list]. apply Rc. split; [exact Lp|]. symmetry. exact (same_taken h M p k K N).
  - intros j k K (Bg & _). apply Sn. split; [reflexivity|]. split; [destruct Bg as (x & z & P); exists k, x, z; split; [exact K|exact P]|]. symmetry. exact (same_sent h M H Do k j K Bg).
  - intros p i U. assert (T : TRRelay.s_takes (TRLink.g_side A (TRLink.dn A B (one_link A B w1 w2 (w3 ++ w4) (taken_p h M) (sent_p h M)))) tt p i) by (rewrite one_dn; exact (proj2 (fu_used _ _ _ _ _ _ _ Fs p i) U)).
    destruct (TRLink.link_source A B LA LB _ Rn (one_goods A B G w1 w2 (w3 ++ w4) nd nu Qd Qu _ _ Logic.I) tt p i Or Nd T) as (l & Rl & Hl). exists l. split; [exact Rl|]. intros u y q I. destruct (Hl _ _ _ I) as (q' & j & S1 & S2 & S3). pose proof (proj1 (Sn _ _ _) S3) as (-> & _). rewrite one_up in S1, S2. split; [reflexivity|]. exists q', j. auto.
Qed.
End LINKS.
End WHOLE.
