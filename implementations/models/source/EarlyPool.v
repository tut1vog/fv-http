(** * DELTA-IV (B1): a proxy that uses a connection again

    [pool careful]: it sends the requests one after the other.  It begins
    the next one when the last is wholly put, its final response is used, and
    no octet is there.  With [careful], it does so only after a request
    without a body.

    The rule without [careful] is that of nginx 1.31.10 for a connection that
    goes back to the pool (ngx_http_upstream_free_keepalive_peer), as far as
    this level shows it: [keepalive], [request_body_sent], nothing to read.
    It is not the model of nginx: that is part A.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From DMSource Require Import EarlyConn EarlyFacts EarlySafe EarlyExact.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition free (careful : bool) (h : list pev) (p : piece) : Prop :=
  forall n, p_no p = S n -> In (Piece (S n) Early) (puts h) \/ In (Piece (S n) Headed) (puts h) \/
    (length (comes h) = length (gots h) /\ (careful = true -> ~ In (Piece n Headed) (puts h))).
Inductive pool (careful : bool) : proxy :=
| P0 : pool careful []
| PPut h p : pool careful h -> row (puts h ++ [p]) -> p_no p <= fins (gots h) -> free careful h p -> pool careful (h ++ [Put p])
| PCome h k : pool careful h -> pool careful (h ++ [Come k])
| PGot h p k : pool careful h -> In p (puts h) -> p_no p = fins (gots h) -> nth_error (comes h) (length (gots h)) = Some k -> pool careful (h ++ [Got (p_no p) k])
| PLeave h : pool careful h -> pool careful (h ++ [Leave]).

Ltac last_of H := inversion H as [Q|h' p' H1 H2 H3 H4 Q|h' k' H1 Q|h' p' k' H1 H2 H3 H4 Q|h' H1 Q]; [match type of Q with [] = ?l ++ _ => destruct l; discriminate Q end| | | |]; apply app_inj_tail in Q as (<- & Q); try discriminate Q.
Lemma pool_orderly c : orderly (pool c).
Proof.
  split.
  - intros h e H. last_of H; auto.
  - induction 1; [constructor| | | |]; rewrite puts_app; cbn; rewrite ?app_nil_r; auto.
  - intros h p H. last_of H. injection Q as ->. exact H3.
  - intros h j k H. last_of H. injection Q as <- _. exact H3.
  - intros h j k H. last_of H. injection Q as <- _. eauto.
Qed.
Lemma pool_eager c : eager (pool c).
Proof.
  split.
  - intros h p k H. apply PCome, H.
  - intros h p r k H R F N. assert (G : gots ((h ++ [Put p]) ++ r) = gots h) by (rewrite !gots_app; destruct R as [->|(k' & ->)]; cbn; rewrite !app_nil_r; reflexivity). apply PGot; rewrite ?G; auto. rewrite !puts_app, !in_app_iff. cbn. auto.
Qed.
Lemma pool_bare : bare (pool true).
Proof.
  intros h0 p0 n H E I. last_of H. injection Q as ->.
  assert (Lw : forall g, In (Piece (S n) g) (puts h') -> False).
  { clear -H1 I. remember true as c eqn:Tc. induction H1 as [|h p H IH R T F|h k H IH|h p k H IH _ _ _|h H IH]; [intros g []| | | |]; rewrite puts_app in *; cbn [puts flat_map] in *; rewrite ?app_nil_r in *; try exact (IH I).
    destruct (row_last _ _ R) as (U & _). intros g J. apply in_app_or in I as [I|[I|[]]].
    - apply in_app_or in J as [J|[J|[]]]; [exact (IH I _ J)|]. subst p. destruct (F n eq_refl) as [J|[J|(_ & J)]]; [exact (IH I _ J)|exact (IH I _ J)|exact (J Tc I)].
    - subst p. apply in_app_or in J as [J|[J|[]]]; [specialize (U _ J); cbn in U; lia|injection J; lia]. }
  destruct (H4 n E) as [J|[J|(_ & J)]]; [exact (Lw _ J)|exact (Lw _ J)|exact (J eq_refl I)].
Qed.

(** With a source of the strong form, both are right.  With one of the weak
    form, the careful one is right; the other is not with [wrun true]. *)
Theorem pool_once c S ph sh : gives begun S -> gives once S -> joint (pool c) S ph sh -> right ph sh.
Proof. intros A B. apply right_once; auto. apply pool_orderly. Qed.
Theorem pool_late S ph sh : weak S -> joint (pool true) S ph sh -> right ph sh.
Proof. intros (A & B). apply right_late; auto; [apply pool_orderly|apply bare_runs; [apply pool_orderly|exact pool_bare]]. Qed.
