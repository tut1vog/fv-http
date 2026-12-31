(** * DELTA-IV (D): the HTTP/1.1 connector of Tomcat as a source

    How Tomcat 11.0.30 deals with one connection, with a servlet that is not
    asynchronous.  The line numbers are in
    java/org/apache/coyote/http11/Http11Processor.java.  The correspondence
    is read, not proved.

    - One request at a time: the loop of [service] (275-495) parses a head,
      calls the program, ends the request, and only then parses the next.
    - The program answers when it likes, also before the body is read.  The
      response is finished in the adapter (CoyoteAdapter.java, 383-384).
    - Then [endRequest] (1307-1348) reads the rest of the body and drops it.
      If that fails, or there is more than maxSwallowSize, the state is
      CLOSE_CONNECTION_NOW or CLOSE_NOW.  Both forbid output, so nothing is
      written; the connection closes.
    - If a head is refused, the response to it is written and the connection
      closes (CLOSE_CLEAN).  If it takes too long, it closes without one: the
      exception of the read is an IOException (327-330).
    - The connection may close at any time.

    The two steps that differ from NodeSource: an error while the rest of a
    body is read gives no response, and neither does a slow first request.
    That each request has one response is not said here; it is proved.

    Not here: asynchronous servlets, upgrade, HTTP/0.9, sendfile.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool NodeSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** [Idle]: between requests.  [Heads n]: reads the head of n.  [Serves n c]:
    the program has request n; [c], its response is begun.  [Swallows n]: the
    response is finished, the body is not at its end.  [Refuses n]: writes
    the response to a head that it does not take.  [Over]: closed. *)
Inductive tmode := Idle | Heads (n : nat) | Serves (n : nat) (c : bool) | Swallows (n : nat) | Refuses (n : nat) | Over.
Record tst := Tst { t_rd : option piece; t_md : tmode }.
Definition t0 : tst := Tst None Idle.
(** Where a piece leads.  None: this part of the program does not read it. *)
Definition reads (m : tmode) (p : piece) : option tmode :=
  match m with
  | Idle | Heads _ => Some (if headed (p_at p) then Serves (p_no p) false else Heads (p_no p))
  | Serves n c => Some (Serves n c)
  | Swallows n => Some (match p_at p with Last => Idle | _ => Swallows n end)
  | Refuses _ | Over => None end.
Definition in_body (s : tst) : Prop := match t_md s with Serves _ _ => exists n, t_rd s = Some (Piece n Headed) | _ => True end.
Definition finished (o : option piece) (n : nat) : tmode := match o with Some (Piece _ Last) => Idle | _ => Swallows n end.
Inductive tstep : tst -> list sev -> tst -> Prop :=
| TRead s p m : reads (t_md s) p = Some m -> in_body s -> follows (t_rd s) p -> tstep s [Take p] (Tst (Some p) m)
| TInter s n : t_md s = Serves n false -> tstep s [Emit (Item (Some n) Inter)] s
| TPart s n c : t_md s = Serves n c -> tstep s [Emit (Item (Some n) Part)] (Tst (t_rd s) (Serves n true))
| TFin s n c : t_md s = Serves n c -> tstep s [Emit (Item (Some n) Fin)] (Tst (t_rd s) (finished (t_rd s) n))
| TRefuse s n : t_md s = Heads n -> tstep s [] (Tst (t_rd s) (Refuses n))
| TRefPart s n : t_md s = Refuses n -> tstep s [Emit (Item (Some n) Part)] s
| TRefFin s n : t_md s = Refuses n -> tstep s [Emit (Item (Some n) Fin)] (Tst (t_rd s) Over)
| TShut s : tstep s [Shut] (Tst (t_rd s) Over).
Inductive trun : list sev -> tst -> Prop :=
| TR0 : trun [] t0
| TRS h s l s' : trun h s -> tstep s l s' -> trun (h ++ l) s'.
Definition tomcat : source := fun h => exists s, trun h s.

(** ** What it gives *)
(** Each answered request is before the one that is read, or is that one. *)
Definition upto_now (m : tmode) (o : option piece) (n : nat) : Prop :=
  match o with None => False | Some p => n < p_no p \/ (n = p_no p /\ (m = Idle /\ p_at p = Last \/ m = Swallows n)) end.
Record TInv (h : list sev) (s : tst) : Prop := mkTInv {
  ti_rd : match t_rd s with None => takes h = [] | Some p => In p (takes h) end;
  ti_end : t_md s <> Over -> forall n, ended h n -> upto_now (t_md s) (t_rd s) n;
  ti_md : match t_md s with
    | Idle => t_rd s = None \/ exists n, t_rd s = Some (Piece n Last)
    | Heads n | Refuses n => t_rd s = Some (Piece n Early)
    | Serves n _ => t_rd s = Some (Piece n Headed) \/ t_rd s = Some (Piece n Last)
    | Swallows n => t_rd s = Some (Piece n Headed)
    | Over => True end }.
Lemma tom_inv h s : trun h s -> TInv h s.
Proof.
  induction 1 as [|h s l s' R [A B C] St]; [split; cbn; [reflexivity|intros _ n []|auto]|].
  assert (Tk : forall i, takes (h ++ [Emit i]) = takes h) by (intros; rewrite takes_app; apply app_nil_r).
  assert (Same : forall n k m, k <> Fin -> ended (h ++ [Emit (Item (Some n) k)]) m -> ended h m) by (intros n k m Nk E; apply ended_snoc in E as [E|E]; [exact E|injection E as _ E; contradiction]).
  inversion St as [s0 p m Rd Ib F|s0 n M|s0 n c M|s0 n c M|s0 n M|s0 n M|s0 n M|s0]; subst s0 l s'.
  - assert (NO : t_md s <> Over) by (intros Q; rewrite Q in Rd; discriminate Rd). specialize (B NO).
    split; cbn [t_rd t_md]; [rewrite takes_app, in_app_iff; cbn; auto| |].
    + intros _ n E. apply ended_same in E; [|reflexivity]. specialize (B _ E). destruct s as [o md]. cbn [t_rd t_md] in *. unfold upto_now, follows, in_body in *. cbn [t_rd t_md] in Ib. destruct p as [k g]. destruct o as [[q g0]|]; [|contradiction]. cbn [p_no p_at] in *.
      destruct md as [|n1|n1 c|n1|n1|]; cbn in Rd; try discriminate Rd; injection Rd as <-.
      * destruct C as [C|(n1 & C)]; [discriminate C|]. injection C as -> ->. cbn in F. left. lia.
      * injection C as -> ->. cbn in F. destruct B as [B|(_ & [(B & _)|B])]; [left; lia|discriminate B|discriminate B].
      * destruct Ib as (q1 & Ib). injection Ib as -> ->. cbn in F. destruct F as (F & _). destruct B as [B|(_ & [(B & _)|B])]; [left; lia|discriminate B|discriminate B].
      * injection C as -> ->. cbn in F. destruct F as (F & Ng). cbn in F, Ng. subst k. destruct B as [B|(-> & _)]; [left; lia|]. right. split; [reflexivity|]. destruct g; [contradiction|right; reflexivity|left; auto].
    + destruct s as [o md]. cbn [t_rd t_md] in *. destruct p as [k g]. destruct md; cbn in Rd; try discriminate Rd; injection Rd as <-; cbn [p_at p_no].
      * destruct g; cbn; auto.
      * destruct g; cbn; auto.
      * destruct Ib as (q & Ib). cbn in Ib. subst o. destruct C as [C|C]; [|discriminate C]. injection C as ->. cbn in F. destruct F as (F & Ng). cbn in F, Ng. subst k. destruct g; auto; contradiction.
      * subst o. cbn in F. destruct F as (F & Ng). cbn in F, Ng. subst k. destruct g; [contradiction|reflexivity|eauto].
  - split; [rewrite Tk; exact A|intros NO m E; apply (Same _ Inter) in E; [auto|discriminate]|exact C].
  - rewrite M in *. split; cbn [t_rd t_md]; [rewrite Tk; exact A| |exact C]. intros _ m E. apply (Same _ Part) in E; [|discriminate]. specialize (B ltac:(discriminate) _ E). unfold upto_now in *. destruct (t_rd s); [|exact B]. destruct B as [B|(_ & [(B & _)|B])]; [auto|discriminate B|discriminate B].
  - rewrite M in *. split; cbn [t_rd t_md]; [rewrite Tk; exact A| |].
    + intros _ m E. apply ended_snoc in E as [E|E].
      * specialize (B ltac:(discriminate) _ E). unfold upto_now in *. destruct (t_rd s); [|exact B]. destruct B as [B|(_ & [(B & _)|B])]; [auto|discriminate B|discriminate B].
      * injection E as <-. destruct C as [C|C]; rewrite C; cbn; auto.
    + destruct C as [C|C]; rewrite C; cbn; eauto.
  - rewrite app_nil_r. rewrite M in *. split; cbn [t_rd t_md]; [exact A| |exact C]. intros _ m E. specialize (B ltac:(discriminate) _ E). unfold upto_now in *. destruct (t_rd s); [|exact B]. destruct B as [B|(_ & [(B & _)|B])]; [auto|discriminate B|discriminate B].
  - split; [rewrite Tk; exact A|intros NO m E; apply (Same _ Part) in E; [auto|discriminate]|exact C].
  - split; cbn [t_rd t_md]; [rewrite Tk; exact A|congruence|exact Logic.I].
  - split; cbn [t_rd t_md]; [rewrite takes_app; cbn; rewrite app_nil_r; exact A|congruence|exact Logic.I].
Qed.
Lemma trun_emit h i s : trun (h ++ [Emit i]) s -> exists s0 s1, trun h s0 /\ tstep s0 [Emit i] s1.
Proof.
  intros R. remember (h ++ [Emit i]) as h' eqn:Q. revert Q. induction R as [|h0 s l s' R IH St]; intros Q; [destruct h; discriminate Q|].
  assert (L : l = [] \/ exists e, l = [e]) by (inversion St; eauto). destruct L as [->|(e & ->)]; [rewrite app_nil_r in Q; auto|]. apply app_inj_tail in Q as (-> & ->). eauto.
Qed.
(** Each item is for the request that is read now, which has no final response yet. *)
Lemma tom_item h i : tomcat (h ++ [Emit i]) -> begun h i /\ once h i.
Proof.
  intros (s & R). destruct (trun_emit _ _ _ R) as (s0 & s1 & R0 & St). pose proof (tom_inv _ _ R0) as [A B C].
  assert (K : forall n p, t_md s0 <> Over -> t_md s0 <> Idle -> t_md s0 <> Swallows n -> t_rd s0 = Some p -> p_no p = n -> forall k, begun h (Item (Some n) k) /\ once h (Item (Some n) k)).
  { intros n p N1 N2 N3 Rd E k. rewrite Rd in A. split; [exists p; cbn; rewrite E; auto|]. intros m Q En. injection Q as <-. specialize (B N1 _ En). rewrite Rd in B. cbn in B. destruct B as [B|(_ & [(B & _)|B])]; [lia|contradiction|contradiction]. }
  inversion St as [|s2 n M|s2 n c M|s2 n c M| |s2 n M|s2 n M|]; try subst s2; try subst s1; rewrite ?M in *;
    try (destruct C as [C|C]); (refine (K n _ _ _ _ C _ _); [discriminate|discriminate|discriminate|reflexivity]).
Qed.
(** The strong form, and for any peer: also when requests come early. *)
Theorem tomcat_strong : (forall h i, tomcat (h ++ [Emit i]) -> begun h i /\ once h i) /\ gives begun tomcat /\ gives once tomcat.
Proof. split; [exact tom_item|]. split; intros h i T _; apply (tom_item _ _ T). Qed.
(** The same theorem as for Node.js with the listener. *)
Theorem tomcat_right P ph sh : orderly P -> joint P tomcat ph sh -> right ph sh.
Proof. intros O. destruct tomcat_strong as (_ & A & B). apply right_once; auto. Qed.
Theorem tomcat_one P ph sh a b n k : orderly P -> joint P tomcat ph sh -> emits sh = a ++ Item (Some n) Fin :: b -> ~ In (Item (Some n) k) b.
Proof. intros O. destruct tomcat_strong as (_ & A & B). apply one_final; auto. Qed.
Lemma tom_front a b s : trun (a ++ b) s -> tomcat a.
Proof.
  intros R. remember (a ++ b) as h eqn:Q. revert b Q. induction R as [|h s l s' R IH St]; intros b Q; [destruct a; [exists t0; constructor|discriminate Q]|].
  assert (L : l = [] \/ exists e, l = [e]) by (inversion St; eauto). destruct L as [->|(e & ->)]; [rewrite app_nil_r in Q; eauto|].
  destruct b as [|x b _] using rev_ind; [rewrite app_nil_r in Q; subst a; exists s'; eapply TRS; eauto|rewrite app_assoc in Q; apply app_inj_tail in Q as (-> & _); eauto].
Qed.
