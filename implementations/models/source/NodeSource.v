(** * DELTA-IV (B1): the HTTP/1.1 server of Node.js as a source

    How the server module of Node.js 26.15.1 deals with one connection, in
    its default configuration ([answers] = true).  The steps are its
    mechanisms; what they give is proved.  The line numbers are in
    lib/internal/http/server.js.  The correspondence is read, not proved.

    - The parser takes the request; when the head is complete, the request
      gets a response object, now or after those before it (parserOnIncoming,
      1330-1400).
    - The program answers when it likes, also before the body is read.
      When the response is finished it is detached, and the next one is
      attached (resOnFinish, 1205-1260).  The rest of the body is still read
      and dropped.
    - If the octets are not a request, or the request takes too long
      (checkConnections, 744; onRequestTimeout, 963), and no listener is there
      for clientError, then socketOnError (1004-1045) writes a response of its
      own, unless the response that is attached has sent its head; then it
      closes.  It happens while a request is not wholly read.  An idle
      connection between requests is not in the list that the timer looks
      at (on_message_complete in src/node_http_parser.cc, 583-587).  But a new
      one is, from the moment it opens (Initialize, 766-775): if no request
      comes in time, the response is written though there is none ([NOpen]).
    - The connection may close at any time.

    [answers] = false: a listener for clientError that only closes.
    [slow] = true: the first request may take longer than headersTimeout.
    This speaks of time and of the other side, so it is a premise by name.

    Not here: upgrade, CONNECT, responses that end with the connection, a
    limit on requests for one connection.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact EarlyPool.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** [Live]; [Err (Some n)]: writes the response of socketOnError, while
    reading request n, [Err None]: before any request; [Dead]. *)
Inductive mode := Live | Err (o : option nat) | Dead.
(** The last piece read; the request whose response is attached; those that
    wait; if the head of the response is sent. *)
Record nst := Nst { rd : option piece; at_ : option nat; wait : list nat; sent : bool; md : mode }.
Definition n0 : nst := Nst None None [] false Live.
Definition headed (g : stage) : bool := match g with Early => false | _ => true end.
Definition follows (o : option piece) (p : piece) : Prop :=
  match o with
  | None => p_no p = 0
  | Some (Piece n Last) => p_no p = S n
  | Some (Piece n Headed) => p_no p = n /\ p_at p <> Early
  | Some (Piece n Early) => p_no p = n end.
(** The head is complete with this piece. *)
Definition arrives (o : option piece) (p : piece) : bool :=
  headed (p_at p) && match o with Some (Piece _ Headed) => false | _ => true end.
Definition attach (s : nst) (p : piece) : nst :=
  if arrives (rd s) p then match at_ s with
    | None => Nst (Some p) (Some (p_no p)) (wait s) false Live
    | Some m => Nst (Some p) (Some m) (wait s ++ [p_no p]) (sent s) Live end
  else Nst (Some p) (at_ s) (wait s) (sent s) Live.
Definition detach (s : nst) : nst :=
  match wait s with [] => Nst (rd s) None [] false Live | m :: r => Nst (rd s) (Some m) r false Live end.
Section NODE.
Variables answers slow : bool.
Inductive nstep : nst -> list sev -> nst -> Prop :=
| NRead s p : md s = Live -> follows (rd s) p -> nstep s [Take p] (attach s p)
| NInter s n : md s = Live -> at_ s = Some n -> sent s = false -> nstep s [Emit (Item (Some n) Inter)] s
| NPart s n : md s = Live -> at_ s = Some n -> nstep s [Emit (Item (Some n) Part)] (Nst (rd s) (Some n) (wait s) true Live)
| NFin s n : md s = Live -> at_ s = Some n -> nstep s [Emit (Item (Some n) Fin)] (detach s)
| NErr s n g : md s = Live -> answers = true -> rd s = Some (Piece n g) -> g <> Last -> (at_ s <> None -> sent s = false) -> nstep s [] (Nst (rd s) None [] false (Err (Some n)))
| NOpen s : md s = Live -> answers = true -> slow = true -> rd s = None -> nstep s [] (Nst None None [] false (Err None))
| NErrPart s o : md s = Err o -> nstep s [Emit (Item o Part)] s
| NErrFin s o : md s = Err o -> nstep s [Emit (Item o Fin)] (Nst (rd s) None [] false Dead)
| NShut s : nstep s [Shut] (Nst (rd s) None [] false Dead).
Inductive nrun : list sev -> nst -> Prop :=
| NR0 : nrun [] n0
| NRS h s l s' : nrun h s -> nstep s l s' -> nrun (h ++ l) s'.
Definition node : source := fun h => exists s, nrun h s.
End NODE.

(** ** What it gives, when the requests come in turn *)
Definition past (o : option piece) (n : nat) : Prop :=
  match o with None => False | Some (Piece m g) => n < m \/ (n = m /\ g <> Early) end.
Record Inv (slow : bool) (h : list sev) (s : nst) : Prop := mkInv {
  iv_rd : match rd s with None => takes h = [] | Some p => exists l, takes h = l ++ [p] end;
  iv_past : md s <> Dead -> forall n, ended h n -> past (rd s) n;
  iv_live : md s = Live -> wait s = [] /\ fresh (emits h) /\
    match at_ s with Some n => ~ ended h n /\ exists g, rd s = Some (Piece n g) /\ g <> Early
                | None => forall n g, rd s = Some (Piece n g) -> g <> Early -> ended h n end;
  iv_err : forall o, md s = Err o -> match o with Some n => exists g, rd s = Some (Piece n g) /\ g <> Last | None => slow = true /\ takes h = [] end }.

Lemma spaced_cut h l : spaced (h ++ l) -> spaced h.
Proof. intros (R & A). split; [rewrite takes_app in R; exact (row_front _ _ R)|]. intros a b p -> n Lt. apply (A a (b ++ l) p); [rewrite <- app_assoc; reflexivity|exact Lt]. Qed.
Lemma fresh_snoc l i : fresh l -> (forall n, i_cause i = Some n -> ~ In (Item (Some n) Fin) l) -> fresh (l ++ [i]).
Proof. intros F N a j b n E C. destruct (snoc_split _ _ _ _ _ E) as [(_ & -> & ->)|(b' & _ & ->)]; [exact (N _ C)|exact (F _ _ _ _ eq_refl C)]. Qed.
Lemma ended_snoc h i n : ended (h ++ [Emit i]) n <-> ended h n \/ i = Item (Some n) Fin.
Proof. unfold ended. rewrite emits_app, in_app_iff. cbn. intuition. Qed.
Lemma ended_same h e n : emits [e] = [] -> ended (h ++ [e]) n <-> ended h n.
Proof. intros E. unfold ended. rewrite emits_app, E, app_nil_r. reflexivity. Qed.

Lemma node_inv v w h s : nrun v w h s -> spaced h -> Inv w h s.
Proof.
  induction 1 as [|h s l s' R IH St]; intros Sp.
  - split; [reflexivity|intros _ n []|intros _; split; [reflexivity|split; [intros [|x l] j b n Q; discriminate Q|intros n g Q; discriminate Q]]|intros n Q; discriminate Q].
  - destruct (IH (spaced_cut _ _ Sp)) as [A B C D]. inversion St as [s0 p M F|s0 n M At Se|s0 n M At|s0 n M At|s0 n g M An Rd Ng Se|s0 M An Sl Rd|s0 o M|s0 o M|s0]; subst s0 l s'.
    + (* a piece is read *)
      specialize (B ltac:(rewrite M; discriminate)).
      destruct (C M) as (W & Fr & At). assert (Same : forall n, ended (h ++ [Take p]) n <-> ended h n) by (intros; apply ended_same; reflexivity).
      assert (Em : emits (h ++ [Take p]) = emits h) by (rewrite emits_app; apply app_nil_r).
      assert (Pa : forall n, ended h n -> past (Some p) n).
      { intros n E. specialize (B _ E). destruct p as [m g]. unfold past, follows in *. cbn [p_no p_at] in *. destruct (rd s) as [[k []]|]; [subst m; destruct B as [B|(_ & B)]; [auto|contradiction]|destruct F as (-> & F); destruct B as [B|(-> & _)]; auto|subst m; left; lia|contradiction]. }
      assert (Tk : exists l, takes (h ++ [Take p]) = l ++ [p]) by (exists (takes h); rewrite takes_app; reflexivity).
      assert (Next : forall k, k < p_no p -> ended h k) by (intros k Lt; destruct Sp as (_ & Sp); exact (Sp _ [] _ eq_refl _ Lt)).
      unfold attach. destruct (arrives (rd s) p) eqn:Ar.
      * unfold arrives in Ar. apply andb_true_iff in Ar as (Hd & Ar).
        assert (No : ~ ended h (p_no p)) by (intros E; specialize (B _ E); unfold past, follows in *; destruct (rd s) as [[k []]|]; try discriminate Ar; try contradiction; [subst k; destruct B as [B|(_ & B)]; [lia|contradiction]|lia]).
        assert (At0 : at_ s = None).
        { destruct (at_ s) as [m|]; [exfalso|reflexivity]. destruct At as (Ne & g & Rd & Hg). rewrite Rd in *. destruct g; try contradiction; [discriminate Ar|]. cbn in F. apply Ne, Next. lia. }
        rewrite At0. split; cbn [rd at_ wait sent md]; [exact Tk|intros _ n; rewrite Same; apply Pa| |discriminate]. intros _. rewrite Em. repeat split; auto; [rewrite Same; exact No|]. exists (p_at p). destruct p as [m g]. cbn in *. split; [reflexivity|destruct g; discriminate].
      * split; cbn [rd at_ wait sent md]; [exact Tk|intros _ n; rewrite Same; apply Pa| |discriminate]. intros _. rewrite Em. repeat split; auto. unfold arrives in Ar. destruct (at_ s) as [m|].
        -- rewrite Same. destruct At as (Ne & g & Rd & Hg). split; [exact Ne|]. rewrite Rd in *. destruct p as [k g']. cbn in *. destruct g; [contradiction|destruct F as (-> & F); eauto|]. exfalso. apply Ne, Next. lia.
        -- intros n g Q Hg. injection Q as ->. rewrite Same. cbn in *. destruct (rd s) as [[k []]|]; [destruct g; [contradiction|discriminate Ar|discriminate Ar]|destruct F as (F & _); cbn in F; subst k; exact (At _ _ eq_refl ltac:(discriminate))|destruct g; [contradiction|discriminate Ar|discriminate Ar]|destruct g; [contradiction|discriminate Ar|discriminate Ar]].
    + (* an interim response *)
      specialize (B ltac:(rewrite M; discriminate)).
      destruct (C M) as (W & Fr & At'). rewrite At in At'. destruct At' as (Ne & Rd).
      assert (Same : forall m, ended (h ++ [Emit (Item (Some n) Inter)]) m <-> ended h m) by (intros; rewrite ended_snoc; split; [intros [X|X]; [exact X|discriminate X]|auto]).
      split; [rewrite takes_app; cbn; rewrite app_nil_r; exact A|intros _ m; rewrite Same; auto| |rewrite M; discriminate]. intros _. rewrite At, Same, emits_app. repeat split; auto. apply fresh_snoc; [exact Fr|]. intros m Q. injection Q as <-. exact Ne.
    + (* a part *)
      specialize (B ltac:(rewrite M; discriminate)).
      destruct (C M) as (W & Fr & At'). rewrite At in At'. destruct At' as (Ne & Rd).
      assert (Same : forall m, ended (h ++ [Emit (Item (Some n) Part)]) m <-> ended h m) by (intros; rewrite ended_snoc; split; [intros [X|X]; [exact X|discriminate X]|auto]).
      split; cbn [rd at_ wait sent md]; [rewrite takes_app; cbn; rewrite app_nil_r; exact A|intros _ m; rewrite Same; auto| |discriminate]. intros _. rewrite Same, emits_app. repeat split; auto. apply fresh_snoc; [exact Fr|]. intros m Q. injection Q as <-. exact Ne.
    + (* the end *)
      specialize (B ltac:(rewrite M; discriminate)).
      destruct (C M) as (W & Fr & At'). rewrite At in At'. destruct At' as (Ne & g & Rd & Hg). unfold detach. rewrite W.
      split; cbn [rd at_ wait sent md]; [rewrite takes_app; cbn; rewrite app_nil_r; exact A| | |discriminate].
      * intros _ m. rewrite ended_snoc. intros [E|E]; [auto|]. injection E as <-. rewrite Rd. right. auto.
      * intros _. rewrite emits_app. repeat split; [apply fresh_snoc; [exact Fr|]; intros m Q; injection Q as <-; exact Ne|]. intros m g' Q _. rewrite Rd in Q. injection Q as <- _. rewrite ended_snoc. auto.
    + (* the error is met *)
      specialize (B ltac:(rewrite M; discriminate)).
      rewrite app_nil_r. split; cbn [rd at_ wait sent md]; auto; [discriminate|]. intros o Q. injection Q as <-. eauto.
    + (* no request comes *)
      rewrite app_nil_r. rewrite Rd in *. split; cbn [rd at_ wait sent md]; [exact A|intros _; exact (B ltac:(rewrite M; discriminate))|discriminate|]. intros o Q. injection Q as <-. auto.
    + (* its response *)
      specialize (B ltac:(rewrite M; discriminate)).
      assert (Same : forall m, ended (h ++ [Emit (Item o Part)]) m <-> ended h m) by (intros; rewrite ended_snoc; split; [intros [X|X]; [exact X|discriminate X]|auto]).
      assert (Tk : takes (h ++ [Emit (Item o Part)]) = takes h) by (rewrite takes_app; apply app_nil_r).
      split; rewrite ?Tk; [exact A|intros _ m; rewrite Same; auto|rewrite M; discriminate|exact D].
    + split; cbn [rd at_ wait sent md]; [rewrite takes_app; cbn; rewrite app_nil_r; exact A|congruence|discriminate|discriminate].
    + split; cbn [rd at_ wait sent md]; [rewrite takes_app; cbn; rewrite app_nil_r; exact A|congruence|discriminate|discriminate].
Qed.

(** The step that gave the last item. *)
Lemma nrun_emit v w h i s : nrun v w (h ++ [Emit i]) s -> exists s0 s1, nrun v w h s0 /\ nstep v w s0 [Emit i] s1.
Proof.
  intros R. remember (h ++ [Emit i]) as h' eqn:Q. revert Q. induction R as [|h0 s l s' R IH St]; intros Q; [destruct h; discriminate Q|].
  assert (L : l = [] \/ exists e, l = [e]) by (inversion St; eauto). destruct L as [->|(e & ->)]; [rewrite app_nil_r in Q; auto|]. apply app_inj_tail in Q as (-> & ->). eauto.
Qed.
(** What each item is, from the mechanisms: of a connection where no request
    was begun, and only if that took too long; or as in the weak form. *)
Theorem node_item v w h i : node v w (h ++ [Emit i]) -> spaced h ->
  (v = true /\ w = true /\ takes h = [] /\ i_cause i = None) \/
  (begun h i /\ forall n, i_cause i = Some n -> ended h n -> v = true /\ In (Piece n Headed) (takes h) /\ ~ In (Piece n Last) (takes h)).
Proof.
  intros (s & R) Sp. destruct (nrun_emit _ _ _ _ _ R) as (s0 & s1 & R0 & St). pose proof (node_inv _ _ _ _ R0 Sp) as [A B C D].
  assert (Ans : forall o, md s0 = Err o -> v = true).
  { clear -R0. induction R0 as [|h s l s' _ IH St]; intros o M; [discriminate M|]. inversion St; subst; eauto; cbn in M; try discriminate M; unfold attach, detach in M; repeat (match type of M with context [match ?x with _ => _ end] => destruct x end); discriminate M. }
  assert (Er : forall n, md s0 = Err (Some n) -> exists g, In (Piece n g) (takes h) /\ (ended h n -> In (Piece n Headed) (takes h) /\ ~ In (Piece n Last) (takes h))).
  { intros n M. destruct (D _ M) as (g & Rd & Hg). rewrite Rd in A. destruct A as (l & A). exists g. rewrite A. split; [apply in_or_app; right; left; reflexivity|]. intros E. specialize (B ltac:(rewrite M; discriminate) _ E). rewrite Rd in B. cbn in B. destruct B as [B|(_ & B)]; [lia|]. destruct g; try contradiction.
    split; [apply in_or_app; right; left; reflexivity|]. intros I. apply in_app_or in I as [I|[I|[]]]; [|discriminate I]. destruct Sp as (Rw & _). rewrite A in Rw. destruct (row_last _ _ Rw) as (_ & _ & V). exact (V _ I eq_refl eq_refl). }
  assert (Li : forall n, md s0 = Live -> at_ s0 = Some n -> exists g, In (Piece n g) (takes h) /\ ~ ended h n).
  { intros n M At. destruct (C M) as (_ & _ & X). rewrite At in X. destruct X as (Ne & g & Rd & _). rewrite Rd in A. destruct A as (l & A). exists g. rewrite A. split; [apply in_or_app; right; left; reflexivity|exact Ne]. }
  assert (Re : forall o k, md s0 = Err o -> i = Item o k -> (v = true /\ w = true /\ takes h = [] /\ i_cause i = None) \/ (begun h i /\ forall n, i_cause i = Some n -> ended h n -> v = true /\ In (Piece n Headed) (takes h) /\ ~ In (Piece n Last) (takes h))).
  { intros [n|] k M ->; cbn [i_cause]; [|left; destruct (D _ M); eauto]. destruct (Er _ M) as (g & I & L). right. split; [exists (Piece n g); auto|]. intros m Q E. injection Q as <-. eauto. }
  assert (Lr : forall n k, md s0 = Live -> at_ s0 = Some n -> i = Item (Some n) k -> begun h i /\ forall m, i_cause i = Some m -> ended h m -> v = true /\ In (Piece m Headed) (takes h) /\ ~ In (Piece m Last) (takes h)).
  { intros n k M At ->. destruct (Li _ M At) as (g & I & Ne). split; [exists (Piece n g); auto|]. intros m Q E. injection Q as <-. contradiction. }
  inversion St; subst; eauto.
Qed.
(** If the first request comes in time, or no such response is written, it is
    of the weak form. *)
Theorem node_weak v w : v = false \/ w = false -> weak (node v w).
Proof.
  intros X. split; intros h i N Sp; destruct (node_item _ _ _ _ N Sp) as [(-> & -> & _)|(Bg & L)]; try (destruct X; discriminate); [exact Bg|]. intros n C E. exact (proj2 (L _ C E)).
Qed.
(** With a listener that only closes, it is of the strong form. *)
Theorem node_quiet_once w : gives once (node false w).
Proof. intros h i N Sp n C E. destruct (node_item _ _ _ _ N Sp) as [(Q & _)|(_ & L)]; [discriminate Q|]. destruct (L _ C E) as (Q & _). discriminate Q. Qed.
(** The life of the messages: after an item more for an answered request, it reads nothing more. *)
Theorem node_closes v w h s : nrun v w h s -> spaced h -> forall a i b n, h = a ++ Emit i :: b -> i_cause i = Some n -> ended a n -> takes b = [].
Proof.
  induction 1 as [|h s l s' R IH St]; intros Sp a i b n Q C E; [destruct a; discriminate Q|]. pose proof (spaced_cut _ _ Sp) as Sp'.
  assert (L : l = [] \/ exists e, l = [e]) by (inversion St; eauto). destruct L as [->|(e & ->)]; [rewrite app_nil_r in Q; eauto|].
  destruct (snoc_split _ _ _ _ _ Q) as [(-> & _)|(b' & -> & Q')]; [reflexivity|]. rewrite takes_app, (IH Sp' _ _ _ _ Q' C E). destruct e as [p| |]; try reflexivity. exfalso.
  assert (M : md s = Live) by (inversion St; assumption). destruct (iv_live _ _ _ (node_inv _ _ _ _ R Sp') M) as (_ & F & _). rewrite Q', emits_app in F. exact (F _ _ _ _ eq_refl C E).
Qed.

(** ** Together with a proxy *)
(** By default, if the first request comes in time: right with each orderly
    proxy that sends nothing on the connection after a request with a body. *)
Theorem node_right P ph sh : orderly P -> bare P -> joint P (node true false) ph sh -> right ph sh.
Proof. intros O B. destruct (node_weak true false (or_intror eq_refl)) as (X & Y). apply right_late; auto. apply bare_runs; auto. Qed.
(** With the listener: right with each orderly proxy. *)
Theorem node_quiet_right w P ph sh : orderly P -> joint P (node false w) ph sh -> right ph sh.
Proof. intros O. apply right_once; auto; [exact (proj1 (node_weak false w (or_introl eq_refl)))|exact (node_quiet_once w)]. Qed.

Ltac now_row := repeat first [apply (RowFirst _)|apply (RowMore []); [|discriminate|discriminate]|apply (RowNext [])|apply (RowMore [_]); [|discriminate|discriminate]|apply (RowNext [_])|apply (RowNext [_; _])].
(** Request 0 has a body and is answered early.  The proxy uses the answer,
    writes the rest of request 0, and then request 1.  The source has not
    read the end of request 0, meets an error there, and responds; then it
    closes.  The proxy uses this as the response to request 1. *)
Definition ph1 : list pev := [Put (Piece 0 Headed); Come Fin; Got 0 Fin; Put (Piece 0 Last); Put (Piece 1 Last); Come Fin; Got 1 Fin; Leave].
Definition sh1 : list sev := [Take (Piece 0 Headed); Emit (Item (Some 0) Fin); Emit (Item (Some 0) Fin); Shut].
Lemma sh1_node : nrun true false sh1 (Nst (Some (Piece 0 Headed)) None [] false Dead).
Proof.
  apply (NRS _ _ [Take (Piece 0 Headed); Emit (Item (Some 0) Fin); Emit (Item (Some 0) Fin)] (Nst (Some (Piece 0 Headed)) None [] false Dead) [Shut]); [|apply NShut].
  apply (NRS _ _ [Take (Piece 0 Headed); Emit (Item (Some 0) Fin)] (Nst (Some (Piece 0 Headed)) None [] false (Err (Some 0))) [Emit (Item (Some 0) Fin)]); [|apply NErrFin; reflexivity].
  apply (NRS _ _ [Take (Piece 0 Headed); Emit (Item (Some 0) Fin)] (Nst (Some (Piece 0 Headed)) None [] false Live) []); [|apply (NErr _ _ (Nst (Some (Piece 0 Headed)) None [] false Live) 0 Headed); cbn; congruence].
  apply (NRS _ _ [Take (Piece 0 Headed)] (Nst (Some (Piece 0 Headed)) (Some 0) [] false Live) [Emit (Item (Some 0) Fin)]); [|apply (NFin _ _ (Nst (Some (Piece 0 Headed)) (Some 0) [] false Live)); reflexivity].
  apply (NRS _ _ [] n0 [Take (Piece 0 Headed)]); [constructor|apply (NRead _ _ n0); reflexivity].
Qed.
Lemma node_front v w a b s : nrun v w (a ++ b) s -> node v w a.
Proof.
  intros R. remember (a ++ b) as h eqn:Q. revert b Q. induction R as [|h s l s' R IH St]; intros b Q; [destruct a; [exists n0; constructor|discriminate Q]|].
  assert (L : l = [] \/ exists e, l = [e]) by (inversion St; eauto). destruct L as [->|(e & ->)]; [rewrite app_nil_r in Q; eauto|].
  destruct b as [|x b _] using rev_ind; [rewrite app_nil_r in Q; subst a; exists s'; eapply NRS; eauto|rewrite app_assoc in Q; apply app_inj_tail in Q as (-> & _); eauto].
Qed.
Lemma ph1_pool : forall a b, ph1 = a ++ b -> pool false a.
Proof.
  assert (F : forall a b, pool false (a ++ b) -> pool false a) by (intros a b; induction b as [|x b IH] using rev_ind; [rewrite app_nil_r; auto|rewrite app_assoc; intros H; destruct (or_cut _ (pool_orderly false) _ _ H) as [Q|Q]; [apply app_eq_nil in Q as (-> & ->); constructor|auto]]).
  intros a b Q. apply (F a b). rewrite <- Q. unfold ph1.
  apply (PLeave _ [_; _; _; _; _; _; _]). apply (PGot _ [_; _; _; _; _; _] (Piece 1 Last)); [|cbn; auto|reflexivity|reflexivity]. apply (PCome _ [_; _; _; _; _]).
  apply (PPut _ [_; _; _; _]); [|cbn; now_row|cbn; lia|intros n _; right; right; split; [reflexivity|discriminate]].
  apply (PPut _ [_; _; _]); [|cbn; now_row|cbn; lia|intros n E; discriminate E]. apply (PGot _ [_; _] (Piece 0 Headed)); [|cbn; auto|reflexivity|reflexivity]. apply (PCome _ [_]).
  apply (PPut _ []); [constructor|constructor|cbn; lia|intros n E; discriminate E].
Qed.
Theorem node_wrong : exists ph sh, joint (pool false) (node true false) ph sh /\ ~ right ph sh.
Proof.
  assert (Nd : forall a b, sh1 = a ++ b -> node true false a) by (intros a b Q; refine (node_front true false a b _ _); rewrite <- Q; exact sh1_node).
  exists ph1, sh1. split.
  - apply (JLeave _ _ [_; _; _; _; _; _; _]); [|eapply ph1_pool; cbn; reflexivity]. apply (JShut _ _ _ [_; _; _]); [|eapply Nd; cbn; reflexivity].
    apply (JGot _ _ [_; _; _; _; _; _]); [|eapply ph1_pool; cbn; reflexivity|reflexivity]. apply (JCome _ _ [_; _; _; _; _] _ (Item (Some 0) Fin)); [|eapply ph1_pool; cbn; reflexivity|reflexivity].
    apply (JEmit _ _ _ [_; _]); [|eapply Nd; cbn; reflexivity]. apply (JPut _ _ [_; _; _; _]); [|eapply ph1_pool; cbn; reflexivity]. apply (JPut _ _ [_; _; _]); [|eapply ph1_pool; cbn; reflexivity].
    apply (JGot _ _ [_; _]); [|eapply ph1_pool; cbn; reflexivity|reflexivity]. apply (JCome _ _ [_] _ (Item (Some 0) Fin)); [|eapply ph1_pool; cbn; reflexivity|reflexivity].
    apply (JEmit _ _ _ [_]); [|eapply Nd; cbn; reflexivity]. apply (JTake _ _ _ []); [|eapply Nd; cbn; reflexivity|reflexivity].
    apply (JPut _ _ []); [constructor|eapply ph1_pool; cbn; reflexivity].
  - intros R. destruct (R 1 1 eq_refl) as (i & N & C). injection N as <-. discriminate C.
Qed.
