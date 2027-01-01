(** * DELTA-O72-A (file OuterWit): the connections of [OuterConn] are there,
      and what can be wrong with one

    Small connections, with a few octets each.  They are of the interface and
    no record of a program; [IVWhole.OuterSeenWit] has one that is.

    - [quiet_client]: it never spoke the grammar, and has its answer:
      nothing is wrong and nothing is open;
    - [spoken_off], [silent_same]: the client's own mark says that its message
      ends where the proxy does not end it: a desync of the request line.
      With the same octets and no mark there is none, and all the rest is as
      it was;
    - [vague_client]: it holds the answer for that to a message of its own
      that begins where the proxy has found none.  For which request it was
      used is not known: open, and no desync;
    - [misled_client]: it takes the answers in their order, as it should, but
      had counted its messages in another way than the proxy did.  So an
      answer is used for a request that it was not made for, though the proxy
      did nothing wrong: what this client has of the answers is not owed to
      the proxy alone;
    - [torn_client]: two responses are taken for one;
    - [three_states]: each of the three verdicts of SD 2.2, with a client of
      the strict grammar beside.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import HFServerConn HFClientConn HFExpectConnEx HFMultiEx QARead QABound TRCommon TROrigin TRGate TRDesync TRBreach TRUnits TRSpots TRRelay TRTalk TRLink TRLinks TRLinkEx TRLinkNine TRLinkReal TRMany FSCandSide FSCandState FSJoin FSJoinState FSJoinEx FSFinal FSFinalNine FSTake FSMany.
From FvHttp Require TRMade1.
From DMAttr Require Import LineCuts OuterConn OuterMany.
Import ListNotations.
Set Default Goal Selector "!".

(** ** A run can be checked *)
Definition opensb (l : list bool) (a : nat) : bool := match a with 0 => true | S m => match nth_error l m with Some b => b | None => false end end.
Definition none {A} (l : list A) : bool := match l with [] => true | _ => false end.
Definition mayb (t : list oev) (e : oev) : bool := match e with
  | CSend _ => none (stops true t) | PTake _ => length (taken t) <? length (marks t)
  | PMake q _ _ => none (stops false t) && match q with Some a => opensb (taken t) a && (a <? length (taken t)) | None => true end
  | CCome => comes t <? length (made t) | CUse _ _ _ => length (used t) <? comes t | Stop l _ => none (stops l t) end.
Fixpoint runb (t l : list oev) : bool := match l with [] => true | e :: l => mayb t e && runb (t ++ [e]) l end.
Lemma none_is {A} (l : list A) : none l = true -> l = []. Proof. destruct l; [reflexivity|discriminate]. Qed.
Lemma opensb_is l a : opensb l a = true -> opens l a. Proof. destruct a as [|m]; cbn; [auto|]. destruct (nth_error l m) as [[|]|]; congruence. Qed.
Lemma mayb_is t e : mayb t e = true -> may t e.
Proof.
  destruct e as [m|b|q b x| |k b x|l ok]; cbn [mayb may]; try apply Nat.ltb_lt; try apply none_is. rewrite andb_true_iff. intros [A B]. split; [now apply none_is|]. destruct q as [a|]; [|exact I]. apply andb_true_iff in B as [B C]. split; [now apply opensb_is|now apply Nat.ltb_lt].
Qed.
Lemma runb_is l : forall t, orun t -> runb t l = true -> orun (t ++ l).
Proof. induction l as [|e l IH]; intros t R H; [now rewrite app_nil_r|]. cbn in H. apply andb_true_iff in H as [A B]. change (e :: l) with ([e] ++ l). rewrite app_assoc. apply IH; [|exact B]. apply OR_next; [exact R|now apply mayb_is]. Qed.
Lemma run_checked l : runb [] l = true -> orun l. Proof. exact (runb_is l [] OR_here). Qed.

(** ** Single connections *)
Local Abbreviation quiet3 := [CSend None; CSend None; CSend None].
(** One request of three octets, a response of two, and it was used. *)
Definition quiet_client : list oev := quiet3 ++ [PTake false; PTake false; PTake true; PMake (Some 0) false Ends_; PMake (Some 0) true Ends_; CCome; CCome; CUse (ForAsk 0) false Ends_; CUse (ForAsk 0) true Ends_].
Lemma quiet_run : orun quiet_client. Proof. apply run_checked. reflexivity. Qed.
Theorem quiet_fine : mine quiet_client = [] /\ takes_for quiet_client tt 1 0 /\ made_for quiet_client tt 1 (true, 0) /\ ~ Desync_on (oside quiet_client) /\ ~ Unsure quiet_client.
Proof.
  assert (S : In_step quiet_client) by (intros [|[|[|p]]] k b x N; try discriminate N; injection N as <- <- <-; do 2 eexists; (split; [reflexivity|]); right; exists 0; auto).
  destruct (in_step _ quiet_run S) as (A & B & C). split; [reflexivity|]. split; [exists 0, true, Ends_; repeat split; cbn; lia|]. split; [split; [reflexivity|]; exists true, Ends_; reflexivity|]. split; [|exact C].
  rewrite (oside_desync _ quiet_run). intros [D|[D|D]]; [|exact (A D)|exact (B D)]. exact (proj2 (request_silent quiet_client eq_refl) D).
Qed.
(** The client speaks: its message has three octets.  The proxy ends one
    behind the first. *)
Definition spoken_client : list oev := [CSend (Some false); CSend (Some false); CSend (Some true); PTake true; PTake false; PTake true].
Lemma spoken_run : orun spoken_client. Proof. apply run_checked. reflexivity. Qed.
Theorem spoken_off : Request_off spoken_client.
Proof.
  refine (DM_short _ true 0 3 Over 1 _ _ _); [split; [reflexivity|]; apply OD_put; apply P_over; [|reflexivity]|split; [reflexivity|]; apply OD_got; apply G_all; [|reflexivity|exact I]|lia].
  - constructor; cbn; [exact I|lia|lia|]. intros [|[|m]] _ L; [reflexivity|reflexivity|lia].
  - constructor; cbn; [exact I|lia|lia|]. intros m _ L. lia.
Qed.
Theorem silent_same : orun (map unmark spoken_client) /\ ~ Request_off (map unmark spoken_client) /\ ~ Desync_on (oside (map unmark spoken_client)) /\ (forall q n, s_deeds (oside spoken_client) (Asked q n) <-> s_deeds (oside (map unmark spoken_client)) (Asked q n)).
Proof.
  pose proof (unmark_run _ spoken_run) as R. pose proof (proj2 (request_silent _ (unmark_mine spoken_client))) as N. split; [exact R|]. split; [exact N|]. split; [|intros q n; apply (unmark_side spoken_client); discriminate].
  rewrite (oside_desync _ R). assert (S : In_step (map unmark spoken_client)) by (intros [|p] k b x E; discriminate E). destruct (in_step _ R S) as (A & B & _). tauto.
Qed.
(** It holds the answer for that to a message of its own which begins at the
    second octet. *)
Definition vague_client : list oev := quiet3 ++ [PTake false; PTake false; PTake true; PMake (Some 0) true Ends_; CCome; CUse (ForAsk 1) true Ends_].
Lemma vague_run : orun vague_client. Proof. apply run_checked. reflexivity. Qed.
Theorem vague_open : Unsure vague_client /\ ~ Desync_on (oside vague_client) /\ forall p n, ~ takes_for vague_client tt p n.
Proof.
  assert (N1 : ~ asks vague_client 1) by (intros [O _]; discriminate O). assert (T : forall p n, ~ takes_for vague_client tt p n) by (intros [|[|p]] n (a & b & x & N & A & _); try discriminate N; injection N as <- _ _; exact (N1 A)).
  split; [exists 0, (ForAsk 1), true, Ends_; split; [reflexivity|]; right; exists 1; auto|]. split; [|exact T]. rewrite (oside_desync _ vague_run). intros [D|[D|(p & n & X & _)]]; [exact (proj2 (request_silent vague_client eq_refl) D)| |exact (T _ _ X)].
  assert (K : forall a z v, gots vague_client false a z v -> a = 0 /\ z = 1) by (intros a z v G; apply gots_block in G as [[_ L I0 _] _]; cbn in I0; lia). assert (K' : forall a z e, puts vague_client false a z e -> a = 0 /\ z = 1) by (intros a z v P; apply puts_block in P as [_ L I0 _]; cbn in I0; lia).
  destruct D as [D|(m & x & y & P & G & Ne)].
  - assert (Q : forall l a z e, On vague_client false (Put l a z e) -> a = 0 /\ z = 1) by (intros l a z e [-> P]; inversion P as [? ? ? ? P'| | | |]; subst; exact (K' _ _ _ P')). assert (Q' : forall l a z e, On vague_client false (Got l a z e) -> a = 0 /\ z = 1) by (intros l a z e [-> P]; inversion P as [|? ? ? ? P'| | |]; subst; exact (K _ _ _ P')).
    destruct D as [l a z e a' z' v P G M|l a z e a' z' v P G M1 M2|l a z e z' P G M|l a z z' v P G M|l a z z' P G M]; pose proof (Q _ _ _ _ P); pose proof (Q' _ _ _ _ G); try lia.
    destruct P as [-> P]. inversion P as [? ? ? ? P'| | | |]; subst. inversion P' as [| | |a0 z0 B N]; subst. assert (z0 = 0) as -> by lia. vm_compute in N. discriminate N.
  - inversion P as [| | |a z e x0 P' X|]; subst. inversion G as [| | | |a0 z' v y0 G' Y]; subst. destruct (K' _ _ _ P') as [-> _]. cbn in X, Y. congruence.
Qed.
(** It counts two messages, from octet 0 and from octet 2; the proxy has found
    three requests of one octet each, and has answered them in their order. *)
Definition misled_client : list oev := quiet3 ++ [PTake true; PTake true; PTake true; PMake (Some 0) true Ends_; PMake (Some 1) true Ends_; CCome; CCome; CUse (ForAsk 0) true Ends_; CUse (ForAsk 2) true Ends_].
Lemma misled_run : orun misled_client. Proof. apply run_checked. reflexivity. Qed.
Theorem misled_wrong : Misused misled_client /\ ~ Request_off misled_client /\ Desync_on (oside misled_client).
Proof.
  assert (M : Misused misled_client).
  { exists 1, 2. split; [exists 2, true, Ends_; split; [reflexivity|]; split; [split; cbn; [reflexivity|lia]|reflexivity]|]. right. exists 1. split; [split; [reflexivity|]; exists true, Ends_; reflexivity|]. split; [split; cbn; [reflexivity|lia]|discriminate]. }
  split; [exact M|]. split; [exact (proj2 (request_silent misled_client eq_refl))|]. apply (oside_desync _ misled_run). auto.
Qed.
(** Two responses, taken for one. *)
Definition torn_client : list oev := quiet3 ++ [PTake true; PTake true; PTake true; PMake (Some 0) true Ends_; PMake (Some 1) true Ends_; CCome; CCome; CUse (ForAsk 0) false Ends_; CUse (ForAsk 0) true Ends_].
Lemma torn_run : orun torn_client. Proof. apply run_checked. reflexivity. Qed.
Theorem torn_wrong : Response_off torn_client /\ ~ Request_off torn_client.
Proof.
  split; [|exact (proj2 (request_silent torn_client eq_refl))]. left. refine (DM_long _ false 0 1 2 true _ _ _); [split; [reflexivity|]; apply OD_put; apply P_over; [|reflexivity]|split; [reflexivity|]; apply OD_got; apply G_all; [|reflexivity|]|lia].
  - constructor; cbn; [exact I|lia|lia|]. intros m _ L. lia.
  - constructor; cbn; [exact I|lia|lia|]. intros [|m] _ L; [reflexivity|lia].
  - exists (ForAsk 0), false, Ends_. split; [reflexivity|discriminate].
Qed.

(** ** Side by side *)
(** Clients that an intermediary answers by itself. *)
Section Own.
Variables (a b : engine).
Hypothesis La : Lawful a.
Hypothesis St : Steady a.
Local Abbreviation m := (many a).
Definition own_part (k : nat) (w : list (g_ev a)) : list (jev m b) := map (fun e => JDn m b (k, e) (fun _ _ => Some [])) w.
Definition Self (t : list (jev m b)) : Prop := forall e, In e t -> exists x, e = JDn m b x (fun _ _ => Some []).
Lemma part_dn k w : dn m b (own_part k w) = map (pair k) w. Proof. induction w as [|e w IH]; [reflexivity|]. exact (f_equal (cons (k, e)) IH). Qed.
Lemma part_self t k w : Self t -> Self (t ++ own_part k w).
Proof. intros S e I. apply in_app_or in I as [I|I]; [exact (S _ I)|]. apply in_map_iff in I as (x & <- & _). eauto. Qed.
Lemma self_ups t c : Self t -> ups m b c t = [].
Proof. induction t as [|e t IH]; intros S; [reflexivity|]. destruct (S e (or_introl eq_refl)) as (x & ->). exact (IH (fun e I => S e (or_intror I))). Qed.
Lemma self_rec t x p r : Self t -> Rec_of m b t x p r -> r = Some [].
Proof. intros S (t1 & e & ds & t2 & -> & _ & ->). destruct (S (JDn m b e ds)) as (y & E); [apply in_or_app; right; now left|]. injection E as _ ->. reflexivity. Qed.
Lemma own_at t k w j : at_c k (dn m b t) = [] -> at_c j (dn m b (t ++ own_part k w)) = if k =? j then w else at_c j (dn m b t).
Proof. intros E. rewrite dn_app, part_dn, (at_appm a j), (at_map (A := g_ev a) j k). destruct (Nat.eqb_spec k j) as [<-|N]; [now rewrite E|apply app_nil_r]. Qed.
Lemma own_run t k w : JRun m b t -> at_c k (dn m b t) = [] -> g_run a w -> JRun m b (t ++ own_part k w).
Proof.
  intros R E. induction w as [|e w IH] using rev_ind; intros Rw; [cbn; now rewrite app_nil_r|]. unfold own_part. rewrite map_app, app_assoc. cbn [map]. fold (own_part k w). apply JR_dn; [exact (IH (g_front _ La _ _ Rw))| |intros x p l c y p' _ [= <-] []].
  intros j. rewrite (at_appm a j), (own_at _ _ _ _ E). destruct (Nat.eqb_spec k j) as [<-|N]; [rewrite at_onem; exact Rw|rewrite (at_otherm _ _ _ _ N), app_nil_r]. exact (jrun_dn _ _ (many_lawful a La St) t R j).
Qed.
End Own.
Local Abbreviation P1 := (QARead.std px).
Local Abbreviation So := (QABound.solid_std px).
Local Abbreviation C := (clients P1 cl2 px).
Local Abbreviation B := (engine1 P1 cl2 px).
Local Abbreviation sB := (side22 P1 cl2 px).
Local Abbreviation Open_ := (fun l => Unsettled (TRMade1.conn l)).
Local Abbreviation K1 := (kind_of B (g_side B)).
Local Abbreviation K2 := (kind_of outer_engine oside).
Local Abbreviation Smp := (sample_of Http1).
(** A client of the strict grammar: two requests, and an octet used. *)
Definition strict_client : list (g_ev B) := z_ask Smp ++ z_say Smp ++ [z_use0 Smp].
Lemma strict_fine : g_run B strict_client /\ ~ Desync_on (sB strict_client) /\ ~ Open_ strict_client /\ Is_asked (sB strict_client) (z_0 Smp) /\ strict_client <> [].
Proof.
  destruct (z_run _ Smp _ (or_introl eq_refl)) as (R & _). fold strict_client in R. split; [exact R|].
  destruct (samples_plain Http1 strict_client (or_intror (or_introl eq_refl))) as [_ U]. split; [intros D; apply (z_quiet _ Smp); exact (proj2 (split_of P1 cl2 px So Http1 strict_client R) (or_introl D))|]. split; [exact U|]. split.
  - apply (wide_is_asked (wider_of P1 cl2 px Http1)). refine (asked_grows _ _ _ (g_grows _ (lawful1 P1 cl2 px So) (z_ask Smp) (z_say Smp ++ [z_use0 Smp]) R) (proj1 (z_asked _ Smp))).
  - unfold strict_client. destruct (z_ask Smp), (z_say Smp); discriminate.
Qed.
Lemma sb_nil : ~ Desync_on (sB []).
Proof. intros D. apply (proj2 (nil_good _ (lawful1 P1 cl2 px So) Smp)). apply (split_of P1 cl2 px So Http1 []); [exact (g_here _ (lawful1 P1 cl2 px So))|now left]. Qed.
Definition beside_ (w : list oev) : list (jev (many C) B) := own_part C B 0 (map inr w) ++ own_part C B 1 (map inl strict_client).
Section Pair.
Variable w : list oev.
Hypothesis R : orun w.
Hypothesis Nw : w <> [].
Local Abbreviation t := (beside_ w).
Lemma pair_at k : at_c k (dn _ _ t) = match k with 0 => map inr w | 1 => map inl strict_client | _ => [] end.
Proof. unfold beside_. rewrite own_at; [|rewrite part_dn, (at_map (A := g_ev C) 1 0); reflexivity]. rewrite part_dn, (at_map (A := g_ev C) k 0). destruct k as [|[|k]]; reflexivity. Qed.
Lemma pair_self : Self C B t. Proof. apply part_self. intros e I. apply in_map_iff in I as (x & <- & _). eauto. Qed.
Lemma pair_run : JRun (many C) B t.
Proof.
  apply own_run; [exact (clients_lawful P1 cl2 px So)|exact (clients_steady P1 cl2 px)| |rewrite part_dn, (at_map (A := g_ev C) 1 0); reflexivity|].
  - apply (own_run C B (clients_lawful P1 cl2 px So) (clients_steady P1 cl2 px) [] 0); [constructor|reflexivity|]. destruct w as [|e l]; [congruence|]. exact (B_two K1 K2 e l R).
  - destruct strict_fine as (Rs & _ & _ & _ & N). destruct strict_client as [|e l]; [congruence|]. exact (B_one K1 K2 e l Rs).
Qed.
Lemma pair_good : Goods (many C) B t.
Proof. split; [|intros c; exact I]. intros k. rewrite pair_at. destruct k as [|[|k]]; [destruct w; exact I|destruct strict_client; exact I|exact I]. Qed.
Lemma pair_recorded : On_record (many C) B t.
Proof.
  split.
  - intros x p Q. pose proof (self_rec _ _ _ _ _ _ pair_self Q) as E. discriminate E.
  - intros c j (t1 & e & o & t2 & E & _ & _). destruct (pair_self (JUp (many C) B c e o)) as (x & X); [rewrite E; apply in_or_app; right; now left|discriminate X].
Qed.
Lemma pair_viol : Mixed_viol P1 cl2 px B sB t <-> Desync_on (oside w).
Proof.
  unfold Mixed_viol. rewrite (many22_is C B (sclients P1 cl2 px) sB (clients_lawful P1 cl2 px So) (lawful1 P1 cl2 px So) (clients22_lawful P1 cl2 px So) (lawful22 P1 cl2 px So) (clients_wider P1 cl2 px) (clients_steady P1 cl2 px) t pair_run pair_good).
  assert (Nd : forall x p c y p', ~ drew_ (many C) B t x p c y p') by (intros x p c y p' (l & Rl & I); apply (self_rec _ _ _ _ _ _ pair_self) in Rl; injection Rl as ->; destruct I).
  assert (E0 : sclients P1 cl2 px (map inr w) = oside w) by (destruct w as [|e l]; [congruence|]; apply outer_same). split.
  - intros [(k & D)|[(c & D)|[(k & x & p & q & i & c & y & p' & _ & _ & Dr & _)|(c & j & E)]]].
    + rewrite pair_at in D. destruct k as [|[|k]]; [now rewrite E0 in D| |exact (False_ind _ (no_wrong D))]. exfalso. destruct strict_fine as (_ & N & _ & _ & Ne). revert D N. destruct strict_client as [|e l]; [congruence|]. rewrite strict_same. auto.
    + rewrite (self_ups _ _ _ _ pair_self) in D. exfalso. exact (sb_nil D).
    + destruct (Nd _ _ _ _ _ Dr).
    + destruct E as (t1 & e & ds & t2 & E & x & p & l0 & y & p' & q' & _ & _ & Q & I & _). destruct (pair_self (JDn _ _ e ds)) as (z & X); [rewrite E; apply in_or_app; right; now left|]. injection X as _ ->. injection Q as <-. destruct I.
  - intros D. left. exists 0. rewrite pair_at, E0. exact D.
Qed.
Lemma pair_open : Mixed_open P1 cl2 px B Open_ t <-> Unsure w.
Proof.
  unfold Mixed_open, Client_open. split.
  - intros [(k & D)|(c & D)].
    + rewrite pair_at in D. destruct k as [|[|k]]; [destruct w as [|e l]; [congruence|]; rewrite of_right in D; exact D| |destruct D]. exfalso. destruct strict_fine as (_ & _ & N & _ & Ne). destruct strict_client as [|e l]; [congruence|]. rewrite of_left in D. exact (N D).
    + rewrite (self_ups _ _ _ _ pair_self) in D. exfalso. exact (proj2 (plain_nil Http1 P1 cl2 px) D).
  - intros U. left. exists 0. rewrite pair_at. destruct w as [|e l]; [congruence|]. rewrite of_right. exact U.
Qed.
End Pair.
(** The same strict client beside three that are not: safe, open, and a
    desync. *)
Theorem three_states : let V := Mixed_viol P1 cl2 px B sB in let O := Mixed_open P1 cl2 px B Open_ in
  (forall w, In w [quiet_client; vague_client; misled_client] -> JRun (many C) B (beside_ w) /\ Goods (many C) B (beside_ w) /\ On_record (many C) B (beside_ w) /\ mine w = [] /\ at_c 1 (dn _ _ (beside_ w)) = map inl strict_client) /\
  (~ V (beside_ quiet_client) /\ ~ O (beside_ quiet_client)) /\ (~ V (beside_ vague_client) /\ O (beside_ vague_client)) /\ V (beside_ misled_client).
Proof.
  cbv zeta. split; [|split; [|split]].
  - intros w I. assert (Q : orun w /\ w <> [] /\ mine w = []) by (destruct I as [<-|[<-|[<-|[]]]]; (split; [first [exact quiet_run|exact vague_run|exact misled_run]|split; [discriminate|reflexivity]])). destruct Q as (R & N & E).
    split; [now apply pair_run|]. split; [now apply pair_good|]. split; [apply pair_recorded|]. split; [exact E|exact (pair_at w 1)].
  - assert (Nw : quiet_client <> []) by discriminate. rewrite (pair_viol _ quiet_run Nw), (pair_open _ quiet_run Nw). destruct quiet_fine as (_ & _ & _ & A & D). auto.
  - assert (Nw : vague_client <> []) by discriminate. rewrite (pair_viol _ vague_run Nw), (pair_open _ vague_run Nw). destruct vague_open as (A & D & _). auto.
  - apply (pair_viol _ misled_run ltac:(discriminate)). exact (proj2 (proj2 misled_wrong)).
Qed.
