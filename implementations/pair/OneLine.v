(** * IV1396, IV1397 (file OneLine): one connection with an nginx at its server
      end, from what is so at its two ends only

    [PartNgx] shows that a connection of nginx + nginx is an execution of the
    interface of SD 2.1.  It goes through the whole pair for it: one client,
    one proxy, one origin.  A connection of a pool has more than one client
    behind it, so there is no such pair.  Here only the connection is looked
    at.

    - [n k]: the server end at the moment [k], a state of nginx;
    - [qu]: the requests that were written on the connection, each with its
      text, whoever they are of; at the moment [k] the first [cnt k] of them,
      and [wr k] octets;
    - [Rd k i a z g fin]: at the moment [k] the reading end has [a] to [z] of
      response [i].

    [Ends] is what is asked of them: the server end goes on as nginx does, it
    finds the requests where they were written, each of its responses is fit
    for the request of its number, and what the reading end takes for response
    [i] is of response [i].  That it is taken for the right request is not
    asked, and how many clients there are is not said.

    - [one_lined], [one_firm] (IV1396): the account of the connection is as
      [PairLined] and [ConnSide] ask;
    - [one_part] (IV1397): so it is an execution of [TRPart1.PRun] on which is
      the same, and SD 2.1 finds no desync in it.

    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require TRRelay TRLinks TRMade1 TRPart1 QARead.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFOctets HFServerRead HFClientRead HFPersist HFServerConn HFClientConn HFConn.
From DMCommon Require Import MsgText Facts CommFacts.
From DMNginx Require NgxSide NgxFacts.
From DMJoint Require Import NgxReadsAs RespAgree ReuseAgree PartRead PairFacts PairSD.
From IVDelta Require Import DeltaPath DeltaSerial.
From IVPair Require Import PairLined ClientTexts GoodText ConnSide PageAfter OverText OverNgx PartRun PartSeen PartFull PartText PartHeld PartConn WideLined.
From IVPair Require PairInst.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Abbreviation texts := NgxFacts.texts.
Local Abbreviation grade := CommFacts.grade.

Lemma find_item (l : list D.out_ev) p : p < len (texts l) -> exists i e, nth_error l i = Some e /\ upto l i <= p < upto l (S i).
Proof.
  induction l as [|e l IH] using rev_ind; [cbn; lia|]. intros Lp. destruct (Nat.lt_ge_cases p (len (texts l))) as [L|L].
  - destruct (IH L) as (i & x & N & R). assert (i < len l) by (apply nth_error_Some; congruence). exists i, x. rewrite nth_error_app1, !upto_more by lia. auto.
  - exists (len l), e. rewrite (upto_next _ _ e) by (rewrite nth_error_app2, Nat.sub_diag by lia; reflexivity). rewrite nth_error_app2, Nat.sub_diag, upto_more by lia. split; [reflexivity|].
    unfold upto. rewrite firstn_all. unfold NgxFacts.texts in *. rewrite map_app, concat_app, length_app in Lp. cbn in Lp. rewrite app_nil_r in Lp. lia.
Qed.
Lemma qtext_next qu i q w : nth_error qu i = Some (q, w) -> len (qtext (firstn (S i) qu)) = len (qtext (firstn i qu)) + len w.
Proof. intros N. unfold qtext. rewrite (NgxFacts.firstn_snoc _ _ _ N), map_app, concat_app, length_app. cbn. now rewrite app_nil_r. Qed.
Lemma qtext_le qu i j : i <= j -> len (qtext (firstn i qu)) <= len (qtext (firstn j qu)).
Proof. intros L. unfold qtext. replace (firstn i qu) with (firstn i (firstn j qu)) by (rewrite firstn_firstn; f_equal; lia). rewrite <- (firstn_skipn i (firstn j qu)) at 2. rewrite map_app, concat_app, length_app. lia. Qed.
Lemma find_req qu n p : n <= len qu -> p < len (qtext (firstn n qu)) -> exists i q w, i < n /\ nth_error qu i = Some (q, w) /\ len (qtext (firstn i qu)) <= p < len (qtext (firstn i qu)) + len w.
Proof.
  induction n as [|n IH]; intros Ln Lp; [cbn in Lp; lia|]. destruct (nth_error qu n) as [(q, w)|] eqn:N; [|apply nth_error_None in N; lia]. rewrite (qtext_next _ _ _ _ N) in Lp. destruct (Nat.lt_ge_cases p (len (qtext (firstn n qu)))) as [L|L].
  - destruct (IH ltac:(lia) L) as (i & q' & w' & Li & A & B). exists i, q', w'. split; [lia|auto].
  - exists n, q, w. split; [lia|]. split; [exact N|lia].
Qed.
(** Of a request whose end it holds, the state tells the start too. *)
Lemma end_at cd s i a z : req_end cd s i = Some (a, z) -> exists z' g, req_at cd s i = Some (a, z', g, true).
Proof.
  unfold req_end, req_at. destruct (nth_error (D.s_lives s) i); [intros [= <- _]; eauto|]. destruct (i =? _); [|discriminate]. destruct (D.s_cur s) as [o|]; [|discriminate]. destruct (half s) as [(b, e)|]; [|discriminate]. destruct (_ && _); [|discriminate]. intros [= <- _]. eauto.
Qed.

Section ONE.
Variables (cd : D.code) (n : nat -> D.st) (M : nat) (qu : list (request * bytes)) (cnt wr : nat -> nat) (Rd : nat -> nat -> nat -> nat -> grade -> bool -> Prop) (u : conn).
Local Abbreviation up := (Line u ToServer).
Local Abbreviation back := (Line u ToClient).
Local Abbreviation at_ i := (len (qtext (firstn i qu))).
Record Server_end : Prop := mkServerEnd {
  sv_shows : forall k, k < M -> Shows (n k) (n (S k));
  sv_full : forall k, k <= M -> PairInst.Full (n k);
  sv_held : forall k, k <= M -> Held_up (n k);
  sv_takes : forall k, k < M -> taken_n (n k) <= taken_n (n (S k));
  sv_phases : forall k, k <= M -> Phases (n k);
  sv_half : forall k o, k <= M -> D.s_cur (n k) = Some o -> D.o_left o = true -> D.o_hand o = true -> half (n k) <> None;
  sv_rows : Rows (n M);
  sv_wire : forall k, k <= M -> len (D.s_wire (n k)) <= len (texts (D.s_resp (n k)));
  sv_fine : forall e, In e (D.s_resp (n M)) -> Fine (map (@fst request bytes) qu) e }.
Record Asking_end : Prop := mkAskingEnd {
  ak_text : forall j q w, nth_error qu j = Some (q, w) -> exists cl, ReqOctets strict w q cl;
  ak_all : cnt M = len qu;
  ak_some : forall k, k <= M -> cnt k <= len qu;
  ak_sent : forall k, k <= M -> wr k <= at_ (cnt k);
  ak_read : forall k i a z g fin, k <= M -> req_at cd (n k) i = Some (a, z, g, fin) -> fin = true /\ exists q w, nth_error qu i = Some (q, w) /\ i < cnt k /\ a = at_ i /\ z <= a + len w /\ z <= wr k /\ (g = Complete -> z = a + len w);
  ak_end : forall k i a z, k <= M -> req_end cd (n k) i = Some (a, z) -> exists q w, nth_error qu i = Some (q, w) /\ a = at_ i /\ z = a + len w }.
Record Reading_end (m : nat) (pa : option (nat * bool)) : Prop := mkReadingEnd {
  rd_of : forall k i a z g fin, k <= M -> Rd k i a z g fin -> exists e, nth_error (D.s_resp (n k)) i = Some e /\ fin = D.e_final e /\ a = upto (D.s_resp (n k)) i /\ z <= upto (D.s_resp (n k)) (S i) /\ z <= len (D.s_wire (n k)) /\ (g = Complete -> D.e_upto e = D.Whole /\ z = upto (D.s_resp (n k)) (S i));
  rd_whole : forall k i a z fin, k <= M -> Rd k i a z Complete fin -> i < m;
  rd_each : forall i, i < m -> exists k a z fin, k <= M /\ Rd k i a z Complete fin;
  rd_part : forall k i a z g f, k <= M -> Rd k i a z g f -> a < z -> i < m \/ i = m /\ exists z', z <= z' /\ pa = Some (z', f);
  rd_far : forall z f, pa = Some (z, f) -> exists k a g, k <= M /\ Rd k m a z g f /\ a < z }.

(** ** The account of the connection *)
Definition One (k : nat) (f : cfact) : Prop := k <= M /\ match f with
  | Put l i a z g fin => (l = up /\ g = Complete /\ fin = true /\ i < cnt k /\ exists q w, nth_error qu i = Some (q, w) /\ a = at_ i /\ z = a + len w) \/ (l = back /\ resp_at (n k) i = Some (a, z, g, fin))
  | Got l i a z g fin => (l = up /\ req_at cd (n k) i = Some (a, z, g, fin)) \/ (l = back /\ Rd k i a z g fin)
  | Decided l i a z => l = up /\ req_end cd (n k) i = Some (a, z)
  | Answer c i j => c = u /\ option_map D.e_no (nth_error (D.s_resp (n k)) i) = Some j
  | Paired c i j => c = u /\ (exists a z g fin, Rd k i a z g fin) /\ option_map D.e_no (nth_error (D.s_resp (n k)) i) = Some j
  | Written l x => (l = up /\ x <= wr k) \/ (l = back /\ x <= len (D.s_wire (n k)))
  | Generated l x => (l = up /\ x <= at_ (cnt k)) \/ (l = back /\ x <= len (texts (D.s_resp (n k))))
  | Shuts l => l = back /\ D.s_shut (n k) = true
  | _ => False end.
Variables (m : nat) (pa : option (nat * bool)).
Hypotheses (Sv : Server_end) (Ak : Asking_end) (Rg : Reading_end m pa).
Local Abbreviation Sh := (sv_shows Sv).

Lemma up_put k i a z g fin : One k (Put up i a z g fin) -> k <= M /\ g = Complete /\ fin = true /\ i < cnt k /\ exists q w, nth_error qu i = Some (q, w) /\ a = at_ i /\ z = a + len w.
Proof. intros (K & [(_ & Q)|(Q & _)]); [auto|discriminate Q]. Qed.
Lemma back_put k i a z g fin : One k (Put back i a z g fin) -> k <= M /\ resp_at (n k) i = Some (a, z, g, fin).
Proof. intros (K & [(Q & _)|(_ & Q)]); [discriminate Q|auto]. Qed.
Lemma a_line k f l i a z g fin : f = Put l i a z g fin -> One k f -> l = up \/ l = back.
Proof. intros -> (_ & [(Q & _)|(Q & _)]); auto. Qed.
Lemma up_got k i a z g fin : One k (Got up i a z g fin) -> k <= M /\ req_at cd (n k) i = Some (a, z, g, fin).
Proof. intros (K & [(_ & Q)|(Q & _)]); [auto|discriminate Q]. Qed.
Lemma back_got k i a z g fin : One k (Got back i a z g fin) -> k <= M /\ Rd k i a z g fin.
Proof. intros (K & [(Q & _)|(_ & Q)]); [discriminate Q|auto]. Qed.
Lemma got_put k l i a z g fin : One k (Got l i a z g fin) -> exists z' g', One k (Put l i a z' g' fin) /\ z <= z' /\ One k (Written l z) /\ (g = Complete -> g' = Complete /\ z = z').
Proof.
  intros (K & [(-> & Q)|(-> & Q)]).
  - destruct (ak_read Ak _ _ _ _ _ _ K Q) as (-> & q & w & N & Lc & Ea & Lz & Lw & Ec). exists (a + len w), Complete. split; [split; [exact K|left; eauto 9]|]. split; [exact Lz|]. split; [split; [exact K|left; auto]|auto].
  - destruct (rd_of _ _ Rg _ _ _ _ _ _ K Q) as (e & N & -> & -> & Lz & Lw & Ec). exists (upto (D.s_resp (n k)) (S i)), (grade_of (D.e_upto e)). split; [split; [exact K|right; split; [reflexivity|unfold resp_at; now rewrite N]]|]. split; [exact Lz|]. split; [split; [exact K|right; auto]|]. intros Eg. destruct (Ec Eg) as (-> & ->). auto.
Qed.
Lemma resp_no k i a z g fin : resp_at (n k) i = Some (a, z, g, fin) -> exists j, option_map D.e_no (nth_error (D.s_resp (n k)) i) = Some j.
Proof. unfold resp_at. destruct (nth_error _ i); [cbn; eauto|discriminate]. Qed.
(** IV1396 *)
Theorem one_lined : Lined One.
Proof.
  constructor.
  - intros k k' l i a z g fin a' z' g' fin' P P'. destruct (a_line _ _ _ _ _ _ _ _ eq_refl P) as [-> | ->].
    + apply up_put in P as (_ & _ & -> & _ & q & w & N & -> & _). apply up_put in P' as (_ & _ & -> & _ & q' & w' & _ & -> & _). auto.
    + apply back_put in P as (K & P). apply back_put in P' as (K' & P'). exact (given_start n M Sh k k' _ _ _ _ _ _ _ _ _ K K' P P').
  - intros k k' l i j a z g fin a' z' g' fin' Lt P P'. destruct (a_line _ _ _ _ _ _ _ _ eq_refl P) as [-> | ->].
    + apply up_put in P as (_ & _ & _ & _ & q & w & N & -> & ->). apply up_put in P' as (_ & _ & _ & _ & q' & w' & _ & -> & _). rewrite <- (qtext_next _ _ _ _ N). exact (qtext_le qu (S i) j Lt).
    + apply back_put in P as (K & P). apply back_put in P' as (K' & P'). exact (given_apart n M Sh k k' _ _ _ _ _ _ _ _ _ _ K K' Lt P P').
  - intros k l i a z g fin P. destruct (a_line _ _ _ _ _ _ _ _ eq_refl P) as [-> | ->].
    + apply up_put in P as (_ & _ & _ & _ & q & w & N & -> & ->). destruct (ak_text Ak _ _ _ N) as (cl & (Nw & _)). destruct w; [congruence|cbn; lia].
    + apply back_put in P as (K & P). exact (PairInst.full_span _ _ _ _ _ _ (sv_full Sv k K) P).
  - intros k k' l i a z fin a' z' g' fin' P P'. destruct (a_line _ _ _ _ _ _ _ _ eq_refl P) as [-> | ->].
    + apply up_put in P as (_ & _ & _ & _ & q & w & N & -> & ->). apply up_put in P' as (_ & -> & _ & _ & q' & w' & N' & -> & ->). rewrite N in N'. injection N' as <- <-. split; [apply le_n|discriminate].
    + apply back_put in P as (K & P). apply back_put in P' as (K' & P'). exact (given_full n M Sh k k' _ _ _ _ _ _ _ _ K K' P P').
  - intros k k' l i a z g fin a' z' fin' (P & Br) P' W. destruct (a_line _ _ _ _ _ _ _ _ eq_refl P) as [-> | ->].
    + apply up_put in P as (_ & -> & _). destruct Br as [Br|((_ & Q & _) & _)]; discriminate.
    + apply back_put in P as (K & P). apply back_put in P' as (K' & P'). destruct W as (_ & [(Q & _)|(_ & W)]); [discriminate Q|]. refine (given_broke n M Sh k k' _ _ _ _ _ _ _ _ K K' P _ P' W).
      destruct Br as [Br|((_ & _ & S0) & Br)]; [auto|right]. split; [exact S0|]. destruct Br as [Br|Br]; [auto|right]. intros Lz. apply Br. split; [exact K|right; auto].
  - intros k l i a z g fin G. right. destruct (got_put _ _ _ _ _ _ _ G) as (z' & g' & P & A & B & C). exists z', g'. auto.
  - intros k k' l i a z g fin i' a' z' g' fin' Ba G _ _. destruct (got_put _ _ _ _ _ _ _ G) as (z1 & g1 & P & _). destruct (Ba _ _ _ _ _ _ P).
  - intros k k' l i a z g fin a' z' g' fin' G G'. destruct (got_put _ _ _ _ _ _ _ G) as (z1 & g1 & P & _), (got_put _ _ _ _ _ _ _ G') as (z2 & g2 & P' & _). destruct (a_line _ _ _ _ _ _ _ _ eq_refl P) as [-> | ->].
    + apply up_put in P as (_ & _ & _ & _ & q & w & N & -> & _). apply up_put in P' as (_ & _ & _ & _ & q' & w' & _ & -> & _). reflexivity.
    + apply back_put in P as (K & P). apply back_put in P' as (K' & P'). exact (proj1 (given_start n M Sh k k' _ _ _ _ _ _ _ _ _ K K' P P')).
  - intros k k' c i j j' (K & -> & A) (K' & _ & A'). exact (given_no n M Sh k k' _ _ _ K K' A A').
  - intros k c i a z g fin (K & [(Q & _)|(Q & P)]); [discriminate Q|]. injection Q as ->. destruct (resp_no _ _ _ _ _ _ P) as (j & E). exists j. split; [exact K|auto].
  - intros k c i a z g fin (K & [(Q & _)|(Q & P)]); [discriminate Q|]. injection Q as ->. destruct (rd_of _ _ Rg _ _ _ _ _ _ K P) as (e & N & _). exists (D.e_no e). split; [exact K|]. split; [reflexivity|]. split; [eauto|]. now rewrite N.
  - intros k c i j (K & -> & _ & A). split; [exact K|auto].
  - intros k k1 k2 k3 i u0 j0 j x x' (_ & []).
  - intros k l x y (K & [(-> & W)|(-> & W)]) Le; (split; [exact K|]); [left|right]; (split; [reflexivity|lia]).
  - intros k l x (_ & []).
Qed.
Theorem one_firm : Firm One u.
Proof.
  constructor.
  - intros k i a z g fin P. apply up_put in P as (_ & A & B & _). auto.
  - intros k i a z g fin G. pose proof G as G0. apply up_got in G0 as (K & Q). destruct (ak_read Ak _ _ _ _ _ _ K Q) as (-> & q & w & N & Lc & -> & Lz & _ & Ec). eexists. split; [split; [exact K|left; eauto 9]|]. auto.
  - intros k i a z (K & _ & Q). destruct (ak_end Ak _ _ _ _ K Q) as (q & w & N & -> & ->). exists M. split; [apply le_n|left]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [rewrite (ak_all Ak); apply nth_error_Some; congruence|eauto].
  - intros k i j (K & _ & A). destruct (nth_error (D.s_resp (n k)) i) as [e|] eqn:N; [|discriminate A]. injection A as <-. pose proof (hu_for _ (sv_held Sv k K) e (nth_error_In _ _ N)) as Lt.
    assert (Q : exists a z' g, req_at cd (n k) (D.e_no e) = Some (a, z', g, true)). { destruct (taken_req cd (n k) _ (sv_phases Sv k K) (fun o => sv_half Sv k o K) Lt) as (a & z & [Q|Q]); [eauto|]. destruct (end_at _ _ _ _ _ Q) as (z' & g & Q'). eauto. }
    destruct Q as (a & z & g & Q). exists a, k, z, g, true. split; [exact K|left; auto].
  - intros k l p (K & [(E & W)|(E & W)]); injection E as ->.
    + destruct (find_req qu (cnt k) p (ak_some Ak k K) W) as (i & q & w & Li & N & R). exists i. do 4 eexists. split; [split; [exact K|left; eauto 9]|exact R].
    + destruct (find_item _ _ W) as (i & e & N & R). exists i. do 4 eexists. split; [split; [exact K|right; split; [reflexivity|unfold resp_at; rewrite N; reflexivity]]|exact R].
  - intros k i a z g fin p P Lp. apply back_put in P as (K & P). split; [exact K|right]. split; [reflexivity|]. unfold resp_at in P. destruct (nth_error _ i) as [e|]; [|discriminate P]. injection P as _ <- _ _. unfold upto in Lp. pose proof (texts_le (D.s_resp (n k)) (S i)). lia.
Qed.
Lemma takes_all k : k <= M -> taken_n (n k) <= taken_n (n M).
Proof. pose proof (sv_takes Sv) as St. generalize M St. clear. intros N St L. induction L as [|N L IH]; [apply le_n|]. etransitivity; [apply IH; auto|apply St; lia]. Qed.
Theorem one_so : Seen_so One u M qu (D.s_resp (n M)) (taken_n (n M)) (len (D.s_wire (n M))) m (D.s_shut (n M)) pa.
Proof.
  assert (Tk : forall i, i < taken_n (n M) -> exists k a z, (exists fin, One k (Got up i a z Complete fin)) \/ One k (Decided up i a z)).
  { intros i Li. destruct (taken_req cd (n M) i (sv_phases Sv M (le_n M)) (fun o => sv_half Sv M o (le_n M)) Li) as (a & z & [Q|Q]); exists M, a, z; [left; exists true; split; [apply le_n|left; auto]|right; split; [apply le_n|auto]]. }
  assert (Wl : forall k x, k <= M -> x <= len (D.s_wire (n k)) -> x <= len (D.s_wire (n M))) by (intros k x K Lx; destruct (sh_wire _ _ (shows_all n M Sh k M K (le_n M))) as (w & ->); rewrite length_app; lia).
  constructor.
  - intros i a z. split.
    + intros (k & P). apply up_put in P as (_ & _ & _ & _ & Q). exact Q.
    + intros (q & w & N & -> & ->). exists M. split; [apply le_n|left]. rewrite (ak_all Ak). repeat (split; [reflexivity|]). split; [apply nth_error_Some; congruence|eauto].
  - exact (ak_text Ak).
  - destruct (taken_n (n M)) as [|t] eqn:Et; [lia|]. destruct (Tk t (le_n _)) as (k & a & z & [(fin & G)|(K & _ & G)]).
    + apply up_got in G as (K & G). destruct (ak_read Ak _ _ _ _ _ _ K G) as (_ & q & w & N & _). apply nth_error_Some. congruence.
    + destruct (ak_end Ak _ _ _ _ K G) as (q & w & N & _). apply nth_error_Some. congruence.
  - intros k i a z T. assert (Q : k <= M /\ i < taken_n (n k)).
    { destruct T as [(fin & G)|(K & _ & G)]; [apply up_got in G as (K & G); destruct (ak_read Ak _ _ _ _ _ _ K G) as (-> & _)|]; (split; [exact K|eapply req_taken; eauto]). }
    destruct Q as (K & Q). pose proof (takes_all k K). lia.
  - exact Tk.
  - intros k i a z g fin P. apply back_put in P as (K & P). destruct (at_last n M Sh _ _ _ _ _ _ K P) as (z' & g' & Q & Le & _). unfold resp_at in Q. destruct (nth_error (D.s_resp (n M)) i) eqn:N; [|discriminate Q]. injection Q as _ <- _ _. split; [apply nth_error_Some; congruence|exact Le].
  - intros i e N. split; [|split].
    + split; [apply le_n|right]. split; [reflexivity|]. unfold resp_at. now rewrite N.
    + split; [apply le_n|]. split; [reflexivity|]. now rewrite N.
    + intros a z g fin P. apply back_put in P as (_ & P). unfold resp_at in P. rewrite N in P. injection P; intros; subst; reflexivity.
  - intros k i a z fin P. apply back_put in P as (K & P). split; [apply le_n|right]. split; [reflexivity|]. refine (given_stays _ _ _ _ _ _ _ (shows_all n M Sh k M K (le_n M)) _ P). discriminate.
  - exact (rw_no _ (sv_rows Sv)).
  - exact (rw_last _ (sv_rows Sv)).
  - exact (sv_fine Sv).
  - exact (hu_for _ (sv_held Sv M (le_n M))).
  - intros q. split.
    + intros (k & K & [(Q & _)|(_ & W)]); [discriminate Q|exact (Wl k q K W)].
    + intros Lq. exists M. split; [apply le_n|right; auto].
  - exact (sv_wire Sv M (le_n M)).
  - split.
    + intros (k & K & _ & S0). rewrite (sh_shut _ _ (shows_all n M Sh k M K (le_n M)) S0). exact S0.
    + intros S0. exists M. split; [apply le_n|auto].
  - intros k i a z fin G. apply back_got in G as (K & G). exact (rd_whole _ _ Rg _ _ _ _ _ K G).
  - intros i Li. destruct (rd_each _ _ Rg i Li) as (k & a & z & fin & K & G). exists k, a, z, fin. split; [exact K|right; auto].
  - intros k i a z g f G Lz. apply back_got in G as (K & G). exact (rd_part _ _ Rg _ _ _ _ _ _ K G Lz).
  - intros z f E. destruct (rd_far _ _ Rg _ _ E) as (k & a & g & K & G & Lz). exists k, a, g. split; [split; [exact K|right; auto]|exact Lz].
Qed.
(** IV1397 *)
Theorem one_part cc sc : c_persist cc = true -> k_persist sc = true -> k_lv sc = Must -> Keeps_part (k_proxy sc) qu (taken_n (n M)) (D.s_resp (n M)) ->
  exists t1 t2 t b, let std := FvHttp.QARead.std sc in FvHttp.TRMade1.RRun std cc sc (t1 ++ t2) b /\ V.PRun std cc sc t b /\ (exists ll v, Partly (k_proxy sc) qu (taken_n (n M)) ll v m /\ Shown_full qu (taken_n (n M)) ll v m (D.s_shut (n M)) pa t1 t2 t) /\ Full_seen std cc sc One u t (t1 ++ t2) /\
    ~ FvHttp.TRRelay.Desync_on (FvHttp.TRLinks.pledge1 std cc sc (t1 ++ t2)) /\ ~ FvHttp.TRRelay.Desync_on (V.part_side std cc sc t).
Proof. intros A B C D0. exact (conn_part cc sc One u M qu _ _ _ m _ pa A B C one_lined one_firm D0 one_so). Qed.
End ONE.
