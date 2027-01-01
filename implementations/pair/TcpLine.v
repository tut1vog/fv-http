(** * DELTA-D2-C2-A (file TcpLine): the two ends of each connection

    A connection of the joint execution [OuterWorld.phist_o] has two ends, and
    a program at each: a client and nginx ([Dn k]), or nginx and an origin
    ([Up c]).  [Front] is the end that sends requests, [Back] the one that
    answers.  What is said of an end here is read from the state of the program
    at that end, and from nothing else:

    - [wrote]: the octets that its calls to write have given to the system;
    - [took]: the octets of the other end that it has read;
    - [quit]: it has ended its sending.  For nginx toward its client that is
      the close, or the lingering close, which shuts down the sending and reads
      on (ngx_http_set_lingering_close, ngx_http_request.c 3780);
    - [away]: it has closed the connection, and reads no more.  An end with
      [quit] and not [away] is half closed.

    - [same_end], [one_end_moves] (D2-34): no step changes the programs at both
      ends of one connection;
    - [wrote_grows], [quit_stays], [away_stays], [away_quit];
    - [took_wrote] (D2-31): an end has read no more than the other has written.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvNgxBridge Require ReqLineStep.
From DMCommon Require Import MsgText Facts Compose.
From DMCommon Require Hist.
From DMNginx Require NgxSide NgxFacts NgxOrigin NgxRefuse NgxChunk NgxServe.
From DMNgxProxy Require NgxProxy NgxProxyFacts NgxProxyWide NgxProxyChunk.
From IVPair Require Import PoolView PoolWorld PoolRefuse RefuseWorld PoolChunk ChunkWorld OuterClient OuterWorld.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation zs := ReqLineStep.zs.
Local Abbreviation len := List.length.

Inductive conn := Dn (k : nat) | Up (c : nat).
Inductive endp := Front | Back.
Definition other (s : endp) : endp := match s with Front => Back | Back => Front end.
Lemma other_other s : other (other s) = s. Proof. destruct s; reflexivity. Qed.

(** ** What is read from a program *)
Definition con_o (w : oworld) (c : nat) : option X.uconn := nth_error (m_cs (o_px w)) c.
Definition no_more (n : D.st) : bool := D.s_shut n || D.k_ling (D.s_ctl n).
Definition wrote (w : oworld) (i : conn) (s : endp) : nat := match i, s with
  | Dn k, Front => len (sent (o_ev w k)) | Dn k, Back => len (D.s_wire (side_o w k))
  | Up c, Front => match con_o w c with Some u => len (X.u_wire u) | None => 0 end | Up c, Back => len (D.s_wire (o_or w c)) end.
Definition took (w : oworld) (i : conn) (s : endp) : nat := match i, s with
  | Dn k, Front => len (came (o_ev w k)) | Dn k, Back => Z.to_nat (D.read_to (side_o w k))
  | Up c, Front => match con_o w c with Some u => len (X.u_got u) | None => 0 end | Up c, Back => Z.to_nat (D.read_to (o_or w c)) end.
Definition quit (w : oworld) (i : conn) (s : endp) : bool := match i, s with
  | Dn k, Front => stopped (o_ev w k) | Dn k, Back => no_more (side_o w k)
  | Up c, Front => match con_o w c with Some u => negb (X.u_open u) | None => false end | Up c, Back => no_more (o_or w c) end.
Definition away (w : oworld) (i : conn) (s : endp) : bool := match i, s with
  | Dn k, Front => gone (o_ev w k) | Dn k, Back => D.s_shut (side_o w k)
  | Up c, Front => match con_o w c with Some u => negb (X.u_open u) | None => false end | Up c, Back => D.s_shut (o_or w c) end.

(** The program at an end did nothing. *)
Definition same_end (w w' : oworld) (i : conn) (s : endp) : Prop := match i, s with
  | Dn k, Front => o_ev w' k = o_ev w k | Dn k, Back => m_cl (o_px w') k = m_cl (o_px w) k
  | Up c, Front => con_o w' c = con_o w c | Up c, Back => o_or w' c = o_or w c end.
Lemma same_all w w' i s : same_end w w' i s -> wrote w' i s = wrote w i s /\ took w' i s = took w i s /\ quit w' i s = quit w i s /\ away w' i s = away w i s.
Proof. unfold same_end, wrote, took, quit, away, side_o. destruct i, s; intros ->; auto. Qed.

(** ** The side of nginx toward its client *)
Lemma quiet_side cd n n' : D.side cd n n' -> no_more n = true -> no_more n' = true.
Proof.
  unfold no_more. intros S. destruct S; cbn [D.s_shut D.s_ctl orb]; auto; subst; cbn; try discriminate; try congruence.
  all: try (unfold D.again; destruct h; exact (fun H => H)).
  all: try (unfold D.final; destruct (D.k_cnt k =? 1); exact (fun H => H)).
Qed.
Lemma quiet_client cd n n' : NB.client cd n n' -> no_more n = true -> no_more n' = true.
Proof.
  intros [S|S|[_ _ A _ B _ _]|S|a b _ Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->].
  - exact (quiet_side _ _ _ S).
  - unfold no_more. destruct S; cbn [D.s_shut D.s_ctl orb]; auto; subst; cbn; try discriminate; try congruence.
    + unfold D.again; destruct h; exact (fun H => H).
    + unfold NB.spoiled. destruct (D.k_disc k); exact (fun H => H).
  - unfold no_more. rewrite A, B. auto.
  - unfold no_more. destruct S; cbn; discriminate.
  - unfold no_more. cbn. rewrite Sh. auto.
  - unfold no_more. cbn. auto.
Qed.
Lemma shut_client cd n n' : NB.client cd n n' -> D.s_shut n = true -> D.s_shut n' = true.
Proof.
  intros [S|S|[_ _ A _ _ _ _]|S|a b _ Sh _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->]; try congruence; try (destruct S; cbn [D.s_shut]; congruence).
  cbn. discriminate.
Qed.

Section WORLD.
Variables (rd : nat -> reading) (cd1 cd2 : D.code) (hostv : bytes).
Local Abbreviation Step := (pstep_o rd cd1 cd2 hostv).

Theorem one_end_moves w w' i : Step w w' -> same_end w w' i Front \/ same_end w w' i Back.
Proof.
  intros [k e ev _ _ _ O|k p' _ _ _ _|c u o' _ _ _]; destruct i as [j|d]; cbn [same_end con_o o_ev o_px o_or]; auto.
Qed.
Lemma con_step w k p' c : Y.pbody cd1 (zs hostv) (as_one (o_px w) k) p' -> match con_o w c with Some u => exists u', nth_error (X.p_cs p') c = Some u' /\ XF.UOn u u' | None => True end.
Proof. intros S. destruct (con_o w c) as [u|] eqn:E; [exact (pbody_con _ _ _ _ S _ _ E)|exact I]. Qed.
Lemma side_client w k p' : Y.pbody cd1 (zs hostv) (as_one (o_px w) k) p' -> X.p_n p' = side_o w k \/ NB.client cd1 (side_o w k) (X.p_n p').
Proof. exact (Y.pbody_client cd1 (zs hostv) _ _). Qed.
Lemma more_len {A : Type} (l l' : list A) : More l l' -> len l <= len l'. Proof. intros (x & ->). rewrite length_app. lia. Qed.
(** What a step does to one end: by the program that is there. *)
Theorem wrote_grows w w' i s : Step w w' -> wrote w i s <= wrote w' i s.
Proof.
  intros [k e ev _ _ E O|k p' S _ _ _|c u o' _ S _]; destruct i as [j|d], s; cbn [wrote]; unfold con_o, side_o; cbn [o_ev o_px o_or]; auto.
  - destruct (Nat.eq_dec j k) as [->|N]; [rewrite E, sent_snoc, length_app; lia|rewrite (O _ N); lia].
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; lia]. rewrite after_at. cbn [q_n]. destruct (body_wire cd1 hostv w k p' S) as (x & ->). unfold side_o. rewrite length_app. lia.
  - pose proof (con_step w k p' d S) as Q. unfold con_o in Q. cbn [after m_cs]. destruct (nth_error (m_cs (o_px w)) d) as [u|]; [|lia]. destruct Q as (u' & -> & On). exact (more_len _ _ (XF.uo_wire _ _ On)).
  - destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at|rewrite put_off by exact N; lia]. exact (more_len _ _ (NgxFacts.on_wire _ _ (NB.body_onward _ _ _ S))).
Qed.
Theorem quit_stays w w' i s : Step w w' -> quit w i s = true -> quit w' i s = true.
Proof.
  intros [k e ev _ _ E O|k p' S _ _ _|c u o' _ S _]; destruct i as [j|d], s; cbn [quit]; unfold con_o, side_o; cbn [o_ev o_px o_or]; auto.
  - destruct (Nat.eq_dec j k) as [->|N]; [rewrite E, stopped_snoc; intros ->; reflexivity|rewrite (O _ N); auto].
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; auto]. rewrite after_at. cbn [q_n]. destruct (side_client w k p' S) as [->|C]; [auto|exact (quiet_client _ _ _ C)].
  - pose proof (con_step w k p' d S) as Q. unfold con_o in Q. cbn [after m_cs]. destruct (nth_error (m_cs (o_px w)) d) as [u|]; [|discriminate]. destruct Q as (u' & -> & On). intros H. apply negb_true_iff in H. now rewrite (XF.uo_open _ _ On H).
  - destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; exact (quiet_client _ _ _ (NB.body_client _ _ _ S))|rewrite put_off by exact N; auto].
Qed.
Theorem away_stays w w' i s : Step w w' -> away w i s = true -> away w' i s = true.
Proof.
  intros [k e ev _ _ E O|k p' S _ _ _|c u o' _ S _]; destruct i as [j|d], s; cbn [away]; unfold con_o, side_o; cbn [o_ev o_px o_or]; auto.
  - destruct (Nat.eq_dec j k) as [->|N]; [rewrite E, gone_snoc; intros ->; reflexivity|rewrite (O _ N); auto].
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; auto]. rewrite after_at. cbn [q_n]. destruct (side_client w k p' S) as [->|C]; [auto|exact (shut_client _ _ _ C)].
  - pose proof (con_step w k p' d S) as Q. unfold con_o in Q. cbn [after m_cs]. destruct (nth_error (m_cs (o_px w)) d) as [u|]; [|discriminate]. destruct Q as (u' & -> & On). intros H. apply negb_true_iff in H. now rewrite (XF.uo_open _ _ On H).
  - destruct (Nat.eq_dec d c) as [->|N]; [rewrite put_at; exact (shut_client _ _ _ (NB.body_client _ _ _ S))|rewrite put_off by exact N; auto].
Qed.
End WORLD.
Lemma away_quit w i s : away w i s = true -> quit w i s = true.
Proof.
  destruct i as [k|c], s; cbn [away quit]; auto; try (unfold no_more; intros ->; reflexivity).
  unfold gone, stopped. intros H. apply existsb_exists in H as (e & I & L). apply existsb_exists. exists e. split; [exact I|]. destruct e; cbn in *; auto.
Qed.

(** ** What was read was written *)
Definition Lined (w : oworld) : Prop := forall i s, took w i s <= wrote w i (other s).
Lemma covered n (x : bytes) : D.covers_down n x -> Z.to_nat (D.read_to n) <= len x. Proof. intros (_ & L). lia. Qed.
Lemma lined_step rd cd1 cd2 hostv w w' : pstep_o rd cd1 cd2 hostv w w' -> Lined w -> Lined w'.
Proof.
  intros S L i s. pose proof (wrote_grows _ _ _ _ _ _ i (other s) S) as G. specialize (L i s). destruct S as [k e ev C _ E O|k p' S _ Cv Cu|c u o' U S (r & (z & Ez) & Cv)]; destruct i as [j|d], s; cbn [took other] in *; unfold con_o, side_o in *; cbn [o_ev o_px o_or] in *; try (exact (Nat.le_trans _ _ _ L G)).
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite (O _ N); exact (Nat.le_trans _ _ _ L G)]. rewrite E, came_snoc. destruct e; cbn [got_ev] in *; rewrite ?app_nil_r; try (exact (Nat.le_trans _ _ _ L G)). destruct C as (_ & _ & (b & Q)). cbn [wrote]. unfold side_o in *. cbn [o_px]. rewrite Q, !length_app. lia.
  - destruct (Nat.eq_dec j k) as [->|N]; [|rewrite after_off by exact N; exact (Nat.le_trans _ _ _ L G)]. rewrite after_at. cbn [q_n wrote o_ev]. exact (covered _ _ Cv).
  - cbn [after m_cs]. destruct (nth_error (X.p_cs p') d) as [u'|] eqn:U'; [|lia]. destruct (Cu _ _ U') as (z & Z). cbn [wrote o_or]. apply (f_equal (@List.length _)) in Z. rewrite length_app in Z. unfold D.octz in Z. rewrite length_map in Z. lia.
  - destruct (Nat.eq_dec d c) as [->|N]; [|rewrite put_off by exact N; exact (Nat.le_trans _ _ _ L G)]. rewrite put_at. cbn [wrote]. unfold con_o. cbn [o_px]. rewrite U, Ez, length_app. pose proof (covered _ _ Cv). lia.
Qed.
Lemma lined_start w : pstart_o w -> Lined w.
Proof. intros [A B C] [k|c] []; cbn; unfold con_o, side_o; rewrite ?A, ?B, ?C; cbn; try lia. destruct c; cbn; lia. Qed.
Theorem took_wrote rd cd1 cd2 hostv h M n : phist_o rd cd1 cd2 hostv h M -> n <= M -> Lined (h n).
Proof. intros H L. exact (Hist.hist_all _ _ Lined h M lined_start (fun a b J S => lined_step _ _ _ _ a b S J) H n L). Qed.
