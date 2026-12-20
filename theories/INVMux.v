(** * INV71–INV79, ES186, ES188: the multi-stream invariant

    INV-VIII on the abstract multiplexed model [ESMux].

    INV71 [MInv]: stream keys are unique; each submission has at most
    one stream, and every stream's submission exists; every stream's key
    names an existing slot, a generation no later than the slot's, and,
    on the current generation, an identifier already allocated; streams
    on an older generation or on a closed connection are terminal; a
    live connection has at most [lim] active streams.
    INV72 [minv_init]; INV73 [start_fresh], [minv_step]: a start uses a
    fresh key and a submission with no stream; INV74 [step_local]: an
    event changes a stream's state only through a legal [lstep]
    transition or by creating it; [mstat_adv]: every submission's state
    moves in [INVJoint.jadv] order.  INV75 [local_isolated]: a
    stream-level event changes no other submission's state.  INV76
    [final_iff], [start_commute]: a final response is delivered exactly
    when its owner becomes completed, whatever the order of the other
    streams' events.  INV77 [no_revival]: a terminal stream has no more
    effects.  INV78 [fx_current], [old_terminal]: every effect is on the
    current generation of a live connection; streams of older
    generations are terminal.  INV79 [minv]: [MInv] is an invariant;
    [minv_run], [run_local], [mstat_run]: along any finite interleaved
    execution.

    ES186 [owner_unique], [key_unique]: a stream key has one submission,
    a submission one stream key.  ES188 [run_local]: the projection on
    one stream is a legal lifecycle run that ends in the stream's
    state. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import INVCore INVOblig INVJoint ESMux.
Import ListNotations.

Definition kslot (x : key) : nat := fst (fst x).
Definition kgen (x : key) : nat := snd (fst x).
Definition ksid (x : key) : nat := snd x.

Lemma on_conn_eq k gn t : on_conn k gn t = Nat.eqb (kslot (skey t)) k && Nat.eqb (kgen (skey t)) gn.
Proof. unfold on_conn, kslot, kgen. destruct (skey t) as ((?, ?), ?). reflexivity. Qed.

Lemma NoDup_map_inj {A B} (f : A -> B) l a b :
  NoDup (map f l) -> In a l -> In b l -> f a = f b -> a = b.
Proof.
  induction l as [|c l IH]; cbn; intros N Ha Hb E; [contradiction|].
  inversion N as [|? ? Nin N']; subst.
  destruct Ha as [<-|Ha], Hb as [<-|Hb]; auto.
  - exfalso. apply Nin. rewrite E. apply in_map. exact Hb.
  - exfalso. apply Nin. rewrite <- E. apply in_map. exact Ha.
Qed.

Lemma NoDup_snoc {A} (l : list A) x : NoDup l -> ~ In x l -> NoDup (l ++ [x]).
Proof.
  intros N Nin. apply NoDup_app; [exact N|constructor; [intros []|constructor]|].
  intros y Hy [<-|[]]. exact (Nin Hy).
Qed.

Lemma map_pres {B} (g : strm -> B) f ss : (forall t, g (f t) = g t) -> map g (map f ss) = map g ss.
Proof. intros H. rewrite map_map. apply map_ext. exact H. Qed.

Lemma nactive_map_le f ss k gn :
  (forall t, live_on k gn (f t) = true -> live_on k gn t = true) -> nactive (map f ss) k gn <= nactive ss k gn.
Proof.
  intros H. unfold nactive. induction ss as [|t ss IH]; cbn; [lia|].
  destruct (live_on k gn (f t)) eqn:E1, (live_on k gn t) eqn:E2; cbn; try lia.
  rewrite (H t E1) in E2. discriminate.
Qed.

Lemma nactive_snoc ss t k gn :
  nactive (ss ++ [t]) k gn = nactive ss k gn + (if live_on k gn t then 1 else 0).
Proof. unfold nactive. rewrite filter_app, length_app. cbn. destruct (live_on k gn t); reflexivity. Qed.

Lemma nactive_none ss k gn : (forall t, In t ss -> on_conn k gn t = false) -> nactive ss k gn = 0.
Proof.
  intros H. unfold nactive. induction ss as [|t ss IH]; cbn; [reflexivity|].
  unfold live_on at 1. rewrite (H t (or_introl eq_refl)). cbn. apply IH. intros u Hu. apply H. right. exact Hu.
Qed.

Lemma act_on_term x a t : terminal (sstate t) = true -> act_on x a t = t.
Proof. intros H. unfold act_on. rewrite terminal_no_step by exact H. destruct (keyeq (skey t) x); reflexivity. Qed.

Lemma act_on_live k gn x a t : live_on k gn (act_on x a t) = true -> live_on k gn t = true.
Proof.
  unfold act_on. destruct (keyeq (skey t) x); [|auto].
  destruct (lstep a (sstate t)) as [y|] eqn:E; [|auto].
  apply lstep_live in E. unfold live_on. intros H. change (on_conn k gn t && negb (terminal y) = true) in H.
  rewrite E. apply andb_true_iff in H as (H & _). rewrite H. reflexivity.
Qed.

Lemma rst_on_term k gn t : terminal (sstate t) = true -> rst_on k gn t = t.
Proof. intros H. unfold rst_on, live_on. rewrite H, andb_false_r. reflexivity. Qed.

Lemma rst_on_key k gn t : skey (rst_on k gn t) = skey t.
Proof. unfold rst_on. destruct (live_on k gn t); reflexivity. Qed.

Lemma rst_on_sub k gn t : ssub (rst_on k gn t) = ssub t.
Proof. unfold rst_on. destruct (live_on k gn t); reflexivity. Qed.

Lemma rst_on_live k gn k' gn' t : live_on k' gn' (rst_on k gn t) = true -> live_on k' gn' t = true.
Proof.
  unfold rst_on. destruct (live_on k gn t); [|auto]. unfold live_on. intros H.
  change (on_conn k' gn' t && negb true = true) in H. rewrite andb_false_r in H. discriminate.
Qed.

Lemma rst_on_dead k gn t : on_conn k gn t = true -> terminal (sstate (rst_on k gn t)) = true.
Proof.
  intros H. unfold rst_on, live_on. rewrite H. cbn.
  destruct (terminal (sstate t)) eqn:E; cbn; [exact E|reflexivity].
Qed.

Lemma started_false ss g : started ss g = false -> find (fun t => Nat.eqb (ssub t) g) ss = None.
Proof.
  unfold started. induction ss as [|t ss IH]; cbn; [reflexivity|].
  intros H. apply orb_false_iff in H as (H1 & H2). rewrite H1. exact (IH H2).
Qed.

Lemma started_iff ss g : started ss g = true <-> exists t, In t ss /\ ssub t = g.
Proof.
  unfold started. rewrite existsb_exists. split; intros (t & H1 & H2); exists t; split; auto;
    [apply Nat.eqb_eq; exact H2|apply Nat.eqb_eq; exact H2].
Qed.

Lemma client_of_app {Q} (subs : list (nat * Q)) x g : g < length subs -> client_of (subs ++ [x]) g = client_of subs g.
Proof. intros H. unfold client_of. rewrite nth_error_app1 by exact H. reflexivity. Qed.

Lemma client_of_app_more {Q} (subs more : list (nat * Q)) g : g < length subs -> client_of (subs ++ more) g = client_of subs g.
Proof. intros H. unfold client_of. rewrite nth_error_app1 by exact H. reflexivity. Qed.

Section Inv.
Context {Q R : Type}.
Variable lim : nat.

Abbreviation mstep := (@mstep Q R lim).
Abbreviation run := (@run Q R lim).

(** ** INV71: the joint multi-stream invariant *)

Record MInv (s : mst Q) : Prop := {
  mi_keys : NoDup (map skey (mstr s));
  mi_subs : NoDup (map ssub (mstr s));
  mi_sub_lt : forall t, In t (mstr s) -> ssub t < length (msubs s);
  mi_slot : forall t, In t (mstr s) -> exists sl, nth_error (mslots s) (kslot (skey t)) = Some sl /\
      (kgen (skey t) < sgen sl \/ (kgen (skey t) = sgen sl /\ exists n, ksid (skey t) = 2 * n + 1 /\ n < snext sl));
  mi_dead : forall t sl, In t (mstr s) -> nth_error (mslots s) (kslot (skey t)) = Some sl ->
      (kgen (skey t) <> sgen sl \/ slive sl = false) -> terminal (sstate t) = true;
  mi_lim : forall k sl, nth_error (mslots s) k = Some sl -> slive sl = true -> nactive (mstr s) k (sgen sl) <= lim }.

(** ** INV72 *)

Theorem minv_init s : MInit s -> MInv s.
Proof.
  intros (Hs & Ht & Hl). split; rewrite ?Ht; cbn; try constructor.
  - intros t [].
  - intros t [].
  - intros t sl [].
  - intros k sl E V. apply nth_error_In in E. rewrite (Hl sl E) in V. discriminate.
Qed.

(** Streams preserved up to state, with terminal ones untouched. *)
Lemma minv_map s f :
  MInv s -> (forall t, skey (f t) = skey t) -> (forall t, ssub (f t) = ssub t) ->
  (forall t, terminal (sstate t) = true -> f t = t) ->
  NoDup (map skey (map f (mstr s))) /\ NoDup (map ssub (map f (mstr s))) /\
  (forall t', In t' (map f (mstr s)) -> exists t, In t (mstr s) /\ t' = f t).
Proof.
  intros I Hk Hs Ht. rewrite (map_pres skey f) by exact Hk. rewrite (map_pres ssub f) by exact Hs.
  split; [exact (mi_keys _ I)|split; [exact (mi_subs _ I)|]].
  intros t' H. apply in_map_iff in H as (t & <- & H). exists t. auto.
Qed.

Ltac slot_case k k' :=
  destruct (Nat.eq_dec k k') as [<-|?].

(** ** INV73–INV74, INV79: every step preserves [MInv] *)

Lemma minv_local s (e : mev Q R) k sid a del s1 l :
  MInv s -> local s e k sid a del = Some (s1, l) -> MInv s1.
Proof.
  intros I H. apply local_shape in H as (sl & t & y & Sl & V & F & Y & -> & ->).
  set (x := (k, sgen sl, sid)). unfold upd_act.
  destruct (minv_map s (act_on x a) I (act_on_key x a) (act_on_sub x a) (act_on_term x a)) as (K & S & M).
  split; cbn [mstr msubs mslots]; [exact K|exact S| | | |].
  - intros t' Ht'. apply M in Ht' as (u & Hu & ->). rewrite act_on_sub. exact (mi_sub_lt _ I u Hu).
  - intros t' Ht'. apply M in Ht' as (u & Hu & ->). rewrite act_on_key. exact (mi_slot _ I u Hu).
  - intros t' sl' Ht' E D. apply M in Ht' as (u & Hu & ->). rewrite act_on_key in E, D.
    rewrite act_on_term; exact (mi_dead _ I u sl' Hu E D).
  - intros k' sl' E V'. eapply Nat.le_trans; [apply nactive_map_le; intros u; apply act_on_live|].
    exact (mi_lim _ I k' sl' E V').
Qed.

Theorem minv_step s e s' l : MInv s -> mstep s e = Some (s', l) -> MInv s'.
Proof.
  intros I H. destruct e as [c q|k|g k|k sid|k sid r fin|k sid|k]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - (* submit *)
    injection H as <- <-. split; cbn [msubs mslots mstr].
    + exact (mi_keys _ I).
    + exact (mi_subs _ I).
    + intros t Ht. rewrite length_app. pose proof (mi_sub_lt _ I t Ht). cbn. lia.
    + exact (mi_slot _ I).
    + exact (mi_dead _ I).
    + exact (mi_lim _ I).
  - (* open *)
    destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl) eqn:V; [discriminate|]. injection H as <- <-.
    split; cbn [mstr msubs mslots].
    + exact (mi_keys _ I).
    + exact (mi_subs _ I).
    + exact (mi_sub_lt _ I).
    + intros t Ht. destruct (mi_slot _ I t Ht) as (sl0 & E & G).
      destruct (Nat.eq_dec (kslot (skey t)) k) as [Ek|Ek].
      * rewrite Ek in *. rewrite Sl in E. injection E as <-. exists (mkSlot (S (sgen sl)) true 0).
        split; [exact (set_nth_eq _ _ _ _ Sl)|]. cbn. left. destruct G as [G|(G & _)]; lia.
      * exists sl0. rewrite set_nth_neq by congruence. auto.
    + intros t sl' Ht E D. destruct (mi_slot _ I t Ht) as (sl0 & E0 & G).
      destruct (Nat.eq_dec (kslot (skey t)) k) as [Ek|Ek].
      * rewrite Ek in *. rewrite Sl in E0. injection E0 as <-.
        apply (mi_dead _ I t sl Ht); [rewrite Ek; exact Sl|].
        destruct G as [G|(G & _)]; [left; lia|right; exact V].
      * rewrite set_nth_neq in E by congruence. exact (mi_dead _ I t sl' Ht E D).
    + intros k' sl' E V'. destruct (Nat.eq_dec k k') as [<-|Ek].
      * rewrite (set_nth_eq _ _ _ _ Sl) in E. injection E as <-. cbn.
        rewrite nactive_none; [lia|]. intros t Ht. rewrite on_conn_eq.
        destruct (mi_slot _ I t Ht) as (sl0 & E0 & G).
        destruct (Nat.eqb (kslot (skey t)) k) eqn:Ek; [|reflexivity]. apply Nat.eqb_eq in Ek.
        rewrite Ek, Sl in E0. injection E0 as <-. cbn.
        apply Nat.eqb_neq. destruct G as [G|(G & _)]; lia.
      * rewrite set_nth_neq in E by exact Ek. exact (mi_lim _ I k' sl' E V').
  - (* start *)
    destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl && Nat.ltb g (length (msubs s)) && negb (started (mstr s) g)
              && Nat.ltb (nactive (mstr s) k (sgen sl)) lim) eqn:G; [|discriminate].
    rewrite !andb_true_iff, negb_true_iff, !Nat.ltb_lt in G. destruct G as (((V & Lt) & Ns) & Na).
    injection H as <- <-.
    set (x := (k, sgen sl, 2 * snext sl + 1)). set (nt := mkStrm x g SOpen).
    assert (Fresh : forall t, In t (mstr s) -> skey t <> x).
    { intros t Ht Ek. destruct (mi_slot _ I t Ht) as (sl0 & E0 & Gn).
      rewrite Ek in E0, Gn. cbn in E0. rewrite Sl in E0. injection E0 as <-. cbn in Gn.
      unfold kgen, ksid in Gn. cbn in Gn. destruct Gn as [Gn|(_ & n & En & Ln)]; lia. }
    split; cbn [mstr msubs mslots].
    + rewrite map_app. apply NoDup_snoc; [exact (mi_keys _ I)|].
      intros Hin. apply in_map_iff in Hin as (t & Ek & Ht). exact (Fresh t Ht Ek).
    + rewrite map_app. apply NoDup_snoc; [exact (mi_subs _ I)|].
      intros Hin. apply in_map_iff in Hin as (t & Ek & Ht).
      assert (started (mstr s) g = true) by (apply started_iff; exists t; auto). congruence.
    + intros t Ht. apply in_app_or in Ht as [Ht|[<-|[]]]; [exact (mi_sub_lt _ I t Ht)|exact Lt].
    + intros t Ht. apply in_app_or in Ht as [Ht|[<-|[]]].
      * destruct (mi_slot _ I t Ht) as (sl0 & E0 & Gn).
        destruct (Nat.eq_dec (kslot (skey t)) k) as [Ek|Ek].
        -- rewrite Ek in E0 |- *. rewrite Sl in E0. injection E0 as <-.
           exists (mkSlot (sgen sl) true (S (snext sl))). split; [exact (set_nth_eq _ _ _ _ Sl)|].
           cbn. destruct Gn as [Gn|(Gn & n & En & Ln)]; [left; exact Gn|right; split; [exact Gn|exists n; split; [exact En|lia]]].
        -- exists sl0. rewrite set_nth_neq by congruence. auto.
      * exists (mkSlot (sgen sl) true (S (snext sl))). split; [exact (set_nth_eq _ _ _ _ Sl)|].
        cbn. right. split; [reflexivity|exists (snext sl); split; [reflexivity|lia]].
    + intros t sl' Ht E D. apply in_app_or in Ht as [Ht|[<-|[]]].
      * destruct (Nat.eq_dec (kslot (skey t)) k) as [Ek|Ek].
        -- rewrite Ek in E. rewrite (set_nth_eq _ _ _ _ Sl) in E. injection E as <-. cbn in D.
           apply (mi_dead _ I t sl Ht); [rewrite Ek; exact Sl|]. destruct D as [D|D]; [left; exact D|discriminate].
        -- rewrite set_nth_neq in E by congruence. exact (mi_dead _ I t sl' Ht E D).
      * cbn in E. unfold kslot in E. cbn in E. rewrite (set_nth_eq _ _ _ _ Sl) in E. injection E as <-.
        cbn in D. unfold kgen in D. cbn in D. destruct D; [contradiction|discriminate].
    + intros k' sl' E V'. destruct (Nat.eq_dec k k') as [<-|Ek].
      * rewrite (set_nth_eq _ _ _ _ Sl) in E. injection E as <-. cbn [sgen]. rewrite nactive_snoc.
        destruct (live_on _ _ _); lia.
      * rewrite set_nth_neq in E by exact Ek. rewrite nactive_snoc.
        assert (Hl : forall z, live_on k' (sgen sl') (mkStrm (k, sgen sl, z) g SOpen) = false).
        { intros z. unfold live_on. rewrite on_conn_eq. cbn. unfold kslot. cbn.
          rewrite (proj2 (Nat.eqb_neq k k') Ek). reflexivity. }
        rewrite Hl, Nat.add_0_r. exact (mi_lim _ I k' sl' E V').
  - exact (minv_local _ _ _ _ _ _ _ _ I H).
  - exact (minv_local _ _ _ _ _ _ _ _ I H).
  - exact (minv_local _ _ _ _ _ _ _ _ I H).
  - (* close *)
    destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl) eqn:V; [|discriminate]. injection H as <- <-.
    destruct (minv_map s (rst_on k (sgen sl)) I (rst_on_key _ _) (rst_on_sub _ _) (rst_on_term _ _)) as (K & S & M).
    split; cbn [mstr msubs mslots]; [exact K|exact S| | | |].
    + intros t' Ht'. apply M in Ht' as (u & Hu & ->). rewrite rst_on_sub. exact (mi_sub_lt _ I u Hu).
    + intros t' Ht'. apply M in Ht' as (u & Hu & ->). rewrite rst_on_key.
      destruct (mi_slot _ I u Hu) as (sl0 & E0 & G).
      destruct (Nat.eq_dec (kslot (skey u)) k) as [Ek|Ek].
      * rewrite Ek in E0 |- *. rewrite Sl in E0. injection E0 as <-.
        exists (mkSlot (sgen sl) false (snext sl)). split; [exact (set_nth_eq _ _ _ _ Sl)|exact G].
      * exists sl0. rewrite set_nth_neq by congruence. auto.
    + intros t' sl' Ht' E D. apply M in Ht' as (u & Hu & ->). rewrite rst_on_key in E, D.
      destruct (Nat.eq_dec (kslot (skey u)) k) as [Ek|Ek].
      * rewrite Ek in E. rewrite (set_nth_eq _ _ _ _ Sl) in E. injection E as <-. cbn in D.
        destruct (Nat.eq_dec (kgen (skey u)) (sgen sl)) as [Eg|Eg].
        -- apply rst_on_dead. rewrite on_conn_eq, Ek, Eg, !Nat.eqb_refl. reflexivity.
        -- rewrite rst_on_term; [|apply (mi_dead _ I u sl Hu); [rewrite Ek; exact Sl|left; exact Eg]].
           apply (mi_dead _ I u sl Hu); [rewrite Ek; exact Sl|left; exact Eg].
      * rewrite set_nth_neq in E by congruence.
        rewrite rst_on_term; exact (mi_dead _ I u sl' Hu E D).
    + intros k' sl' E V'. destruct (Nat.eq_dec k k') as [<-|Ek].
      * rewrite (set_nth_eq _ _ _ _ Sl) in E. injection E as <-. discriminate.
      * rewrite set_nth_neq in E by exact Ek. eapply Nat.le_trans; [apply nactive_map_le; intros u; apply rst_on_live|].
        exact (mi_lim _ I k' sl' E V').
Qed.

Theorem minv : Invariant (mst Q) (mev Q R) MInit (MStep lim) MInv.
Proof.
  apply ind_invariant. split; [exact minv_init|]. intros s e s' I (l & H). exact (minv_step s e s' l I H).
Qed.

Theorem minv_run s es s' ls : MInv s -> run s es = Some (s', ls) -> MInv s'.
Proof.
  revert s ls. induction es as [|e es IH]; cbn; intros s ls I H.
  - injection H as <- _. exact I.
  - destruct (mstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (run s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' (minv_step s e s1 l I E) F).
Qed.

(** ** ES186: stream identity *)

Theorem key_unique s t1 t2 : MInv s -> In t1 (mstr s) -> In t2 (mstr s) -> skey t1 = skey t2 -> t1 = t2.
Proof. intros I. exact (NoDup_map_inj skey _ _ _ (mi_keys _ I)). Qed.

Theorem owner_unique s t1 t2 : MInv s -> In t1 (mstr s) -> In t2 (mstr s) -> ssub t1 = ssub t2 -> t1 = t2.
Proof. intros I. exact (NoDup_map_inj ssub _ _ _ (mi_subs _ I)). Qed.

(** INV73: a start uses a fresh key and an unstarted submission. *)
Theorem start_fresh s g k s' l : MInv s -> mstep s (MStart g k) = Some (s', l) ->
  exists sl, nth_error (mslots s) k = Some sl /\ slive sl = true /\ g < length (msubs s) /\
    started (mstr s) g = false /\ nactive (mstr s) k (sgen sl) < lim /\
    find_str (mstr s) (k, sgen sl, 2 * snext sl + 1) = None /\
    mstr s' = mstr s ++ [mkStrm (k, sgen sl, 2 * snext sl + 1) g SOpen] /\
    lfx l = [((k, sgen sl, 2 * snext sl + 1), ECreate)].
Proof.
  intros I H. cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
  destruct (slive sl && Nat.ltb g (length (msubs s)) && negb (started (mstr s) g)
            && Nat.ltb (nactive (mstr s) k (sgen sl)) lim) eqn:G; [|discriminate].
  rewrite !andb_true_iff, negb_true_iff, !Nat.ltb_lt in G. destruct G as (((V & Lt) & Ns) & Na).
  injection H as <- <-. exists sl. do 5 (split; [first [assumption|reflexivity]|]). split; [|split; reflexivity].
  destruct (find_str (mstr s) (k, sgen sl, 2 * snext sl + 1)) as [t|] eqn:F; [|reflexivity].
  unfold find_str in F. apply find_some in F as (Ht & Ek). apply keyeq_iff in Ek.
  destruct (mi_slot _ I t Ht) as (sl0 & E0 & Gn). rewrite Ek in E0, Gn. cbn in E0. rewrite Sl in E0.
  injection E0 as <-. unfold kgen, ksid in Gn. cbn in Gn. destruct Gn as [Gn|(_ & n & En & Ln)]; lia.
Qed.

(** ** ES188, INV74, INV77: the effect of one step on one stream *)

Definition sstat (s : mst Q) (x : key) : option sst := option_map sstate (find_str (mstr s) x).

Definition eff_apply (o : option sst) (f : option eff) : option sst :=
  match f with
  | None => o
  | Some ECreate => Some SOpen
  | Some (EAct a) => match o with Some st => match lstep a st with Some y => Some y | None => o end | None => None end
  end.

Definition eff_ok (o : option sst) (f : option eff) : Prop :=
  match f with
  | None => True
  | Some ECreate => o = None
  | Some (EAct a) => exists st y, o = Some st /\ lstep a st = Some y
  end.

Lemma fx_at_rst x xs :
  fx_at x (map (fun y => (y, EAct ARst)) xs) = if existsb (fun y => keyeq y x) xs then Some (EAct ARst) else None.
Proof. induction xs as [|y xs IH]; cbn; [reflexivity|]. destruct (keyeq y x); [reflexivity|exact IH]. Qed.

Lemma exists_filter_key ss x t P :
  NoDup (map skey ss) -> find_str ss x = Some t ->
  existsb (fun y => keyeq y x) (map skey (filter P ss)) = P t.
Proof.
  unfold find_str. induction ss as [|u ss IH]; cbn; intros N F; [discriminate|].
  inversion N as [|? ? Nin N']; subst.
  destruct (keyeq (skey u) x) eqn:E.
  - injection F as ->. apply keyeq_iff in E. subst x.
    assert (Hn : existsb (fun y => keyeq y (skey t)) (map skey (filter P ss)) = false).
    { apply not_true_iff_false. intros Hx. apply existsb_exists in Hx as (y & Hy & Ey).
      apply keyeq_iff in Ey. apply in_map_iff in Hy as (v & Ev & Hv). apply filter_In in Hv as (Hv & _).
      apply Nin. rewrite <- Ey, <- Ev. apply in_map. exact Hv. }
    cbn [filter]. destruct (P t); cbn [map existsb]; [rewrite keyeq_refl; reflexivity|exact Hn].
  - destruct (P u); cbn; [rewrite E|]; exact (IH N' F).
Qed.

Lemma exists_filter_none ss x P :
  find_str ss x = None -> existsb (fun y => keyeq y x) (map skey (filter P ss)) = false.
Proof.
  intros F. unfold find_str in F. apply not_true_iff_false. intros Hx.
  apply existsb_exists in Hx as (y & Hy & Ey). apply in_map_iff in Hy as (v & <- & Hv).
  apply filter_In in Hv as (Hv & _). rewrite (find_none _ _ F v Hv) in Ey. discriminate.
Qed.

Lemma find_str_rst ss k gn x : find_str (map (rst_on k gn) ss) x = option_map (rst_on k gn) (find_str ss x).
Proof. unfold find_str. apply find_map_on. intros t. rewrite rst_on_key. reflexivity. Qed.

Theorem step_local s e s' l x : MInv s -> mstep s e = Some (s', l) ->
  eff_ok (sstat s x) (fx_at x (lfx l)) /\ sstat s' x = eff_apply (sstat s x) (fx_at x (lfx l)).
Proof.
  intros I H.
  assert (Loc : forall k sid a del, local s e k sid a del = Some (s', l) ->
            eff_ok (sstat s x) (fx_at x (lfx l)) /\ sstat s' x = eff_apply (sstat s x) (fx_at x (lfx l))).
  { intros k sid a del Hl. apply local_shape in Hl as (sl & t & y & Sl & V & F & Y & -> & ->).
    unfold sstat. cbn [lfx fx_at mstr].
    destruct (keyeq (k, sgen sl, sid) x) eqn:Ex.
    - apply keyeq_iff in Ex. subst x. rewrite F, find_upd_same, F.
      pose proof F as F'. unfold find_str in F'. apply find_some in F' as (_ & Ek). cbn [option_map].
      split; [exists (sstate t), y; auto|]. unfold act_on, eff_apply. rewrite Ek, Y. reflexivity.
    - rewrite find_upd_other by (intros E; rewrite E, keyeq_refl in Ex; discriminate). split; [exact Logic.I|reflexivity]. }
  destruct e as [c q|k|g k|k sid|k sid r fin|k sid|k]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - injection H as <- <-. split; [exact Logic.I|reflexivity].
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (slive s0); [discriminate|].
    injection H as <- <-. split; [exact Logic.I|reflexivity].
  - destruct (start_fresh s g k s' l I) as (sl & Sl & V & Lt & Ns & Na & Fr & Es & El); [exact H|].
    unfold sstat. rewrite Es, El. cbn [fx_at].
    destruct (keyeq (k, sgen sl, 2 * snext sl + 1) x) eqn:Ex.
    + apply keyeq_iff in Ex. subst x. rewrite Fr. unfold find_str. rewrite find_app_none by exact Fr.
      cbn [skey]. rewrite keyeq_refl. split; reflexivity.
    + split; [exact Logic.I|]. cbn. unfold find_str in *. destruct (find (fun t => keyeq (skey t) x) (mstr s)) eqn:F.
      * rewrite (find_app_some _ _ _ _ F). reflexivity.
      * rewrite (find_app_none _ _ _ F). cbn [skey]. destruct (keyeq _ x) eqn:Z; [|reflexivity]. discriminate.
  - exact (Loc _ _ _ _ H).
  - exact (Loc _ _ _ _ H).
  - exact (Loc _ _ _ _ H).
  - destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl) eqn:V; [|discriminate]. injection H as <- <-. cbn [lfx mstr].
    rewrite fx_at_rst. unfold sstat.
    cbn [mstr]. rewrite find_str_rst.
    destruct (find_str (mstr s) x) as [t|] eqn:F.
    + rewrite (exists_filter_key _ _ _ _ (mi_keys _ I) F). cbn. unfold rst_on.
      destruct (live_on k (sgen sl) t) eqn:Lv; cbn; [|split; [exact Logic.I|reflexivity]].
      unfold live_on in Lv. apply andb_true_iff in Lv as (_ & Lv). apply negb_true_iff in Lv.
      destruct (sstate t); cbn in Lv |- *; try discriminate; (split; [eexists _, _; split; [reflexivity|reflexivity]|reflexivity]).
    + rewrite (exists_filter_none _ _ _ F). split; [exact Logic.I|reflexivity].
Qed.

Inductive LRun : option sst -> list eff -> option sst -> Prop :=
| LNil o : LRun o [] o
| LCreate es o : LRun (Some SOpen) es o -> LRun None (ECreate :: es) o
| LAct st a y es o : lstep a st = Some y -> LRun (Some y) es o -> LRun (Some st) (EAct a :: es) o.

(** ES188: the projection on one stream is a legal lifecycle run from
    the stream's state before the execution to its state after. *)
Theorem run_local s es s' ls x : MInv s -> run s es = Some (s', ls) -> LRun (sstat s x) (proj x ls) (sstat s' x).
Proof.
  revert s ls. induction es as [|e es IH]; cbn; intros s ls I H.
  - injection H as <- <-. constructor.
  - destruct (mstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (run s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    pose proof (IH s1 ls' (minv_step s e s1 l I E) F) as R1.
    destruct (step_local s e s1 l x I E) as (Ok & Eq).
    change (proj x (l :: ls')) with ((match fx_at x (lfx l) with Some f => [f] | None => [] end) ++ proj x ls').
    destruct (fx_at x (lfx l)) as [[|a]|]; cbn in Ok, Eq |- *.
    + rewrite Ok. constructor. rewrite <- Eq. exact R1.
    + destruct Ok as (st & y & Hs & Y). rewrite Hs, Y in Eq. rewrite Hs. apply (LAct st a y); [exact Y|].
      rewrite <- Eq. exact R1.
    + rewrite <- Eq. exact R1.
Qed.

(** INV77: a terminal stream has no more effects. *)
Theorem no_revival s es s' ls x st : MInv s -> run s es = Some (s', ls) ->
  sstat s x = Some st -> terminal st = true -> proj x ls = [] /\ sstat s' x = Some st.
Proof.
  intros I H Hs T. pose proof (run_local s es s' ls x I H) as L. rewrite Hs in L.
  inversion L as [o E1 E2 E3|es0 o L0 E1 E2 E3|st0 a y es0 o Y L0 E1 E2 E3]; subst.
  - split; congruence.
  - rewrite terminal_no_step in Y by exact T. discriminate.
Qed.

(** ** INV78: generations *)

Theorem fx_current s e s' l x f : MInv s -> mstep s e = Some (s', l) -> In (x, f) (lfx l) ->
  exists sl, nth_error (mslots s) (kslot x) = Some sl /\ kgen x = sgen sl /\ slive sl = true.
Proof.
  intros I H Hin. destruct e as [c q|k|g k|k sid|k sid r fin|k sid|k]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - injection H as <- <-. destruct Hin.
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (slive s0); [discriminate|].
    injection H as <- <-. destruct Hin.
  - destruct (start_fresh s g k s' l I) as (sl & Sl & V & _ & _ & _ & _ & _ & El); [exact H|].
    rewrite El in Hin. destruct Hin as [Hin|[]]. injection Hin as <- _. exists sl. auto.
  - unfold local in H. destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl) eqn:V; [|discriminate]. destruct (find_str _ _); [|discriminate].
    destruct (lstep _ _); [|discriminate]. injection H as <- <-. destruct Hin as [Hin|[]].
    injection Hin as <- _. exists sl. auto.
  - unfold local in H. destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl) eqn:V; [|discriminate]. destruct (find_str _ _); [|discriminate].
    destruct (lstep _ _); [|discriminate]. injection H as <- <-. destruct Hin as [Hin|[]].
    injection Hin as <- _. exists sl. auto.
  - unfold local in H. destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl) eqn:V; [|discriminate]. destruct (find_str _ _); [|discriminate].
    destruct (lstep _ _); [|discriminate]. injection H as <- <-. destruct Hin as [Hin|[]].
    injection Hin as <- _. exists sl. auto.
  - destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
    destruct (slive sl) eqn:V; [|discriminate]. injection H as <- <-. cbn in Hin.
    apply in_map_iff in Hin as (y & Ey & Hy). injection Ey as -> _.
    apply in_map_iff in Hy as (t & <- & Ht). apply filter_In in Ht as (_ & Lv).
    unfold live_on in Lv. apply andb_true_iff in Lv as (Lv & _). rewrite on_conn_eq in Lv.
    apply andb_true_iff in Lv as (E1 & E2). apply Nat.eqb_eq in E1, E2. exists sl. rewrite E1, E2. auto.
Qed.

Theorem old_terminal s t sl : MInv s -> In t (mstr s) -> nth_error (mslots s) (kslot (skey t)) = Some sl ->
  kgen (skey t) < sgen sl -> terminal (sstate t) = true.
Proof. intros I Ht E L. apply (mi_dead _ I t sl Ht E). left. lia. Qed.

(** ** INV74: submission states *)

Definition slift (x : sst) : jst :=
  match x with SOpen | SHalf => JWait | SPart => JPart | SDone => JDone | SRst => JTerm end.

Definition sfind (ss : list strm) (g : nat) : option strm := find (fun t => Nat.eqb (ssub t) g) ss.

Definition mstat (s : mst Q) (g : nat) : jst :=
  if Nat.ltb g (length (msubs s)) then
    match sfind (mstr s) g with None => JQueued | Some t => slift (sstate t) end
  else JNone.

Lemma lstep_adv a x y : lstep a x = Some y -> jadv (slift x) (slift y).
Proof. destruct a as [|[|]|], x; cbn; intros H; try discriminate; injection H as <-; cbn; first [left; reflexivity|right; exact Logic.I]. Qed.

Lemma act_on_adv x a t : jadv (slift (sstate t)) (slift (sstate (act_on x a t))).
Proof.
  unfold act_on. destruct (keyeq (skey t) x); [|apply jadv_refl].
  destruct (lstep a (sstate t)) as [y|] eqn:E; [exact (lstep_adv a _ _ E)|apply jadv_refl].
Qed.

Lemma rst_on_adv k gn t : jadv (slift (sstate t)) (slift (sstate (rst_on k gn t))).
Proof.
  unfold rst_on. destruct (live_on k gn t) eqn:L; [|apply jadv_refl]. cbn.
  unfold live_on in L. apply andb_true_iff in L as (_ & L). destruct (sstate t); cbn in *; try discriminate; cbn; first [left; reflexivity|right; exact Logic.I].
Qed.

Lemma mstat_map s s' f g :
  msubs s' = msubs s -> mstr s' = map f (mstr s) -> (forall t, ssub (f t) = ssub t) ->
  (forall t, jadv (slift (sstate t)) (slift (sstate (f t)))) -> jadv (mstat s g) (mstat s' g).
Proof.
  intros Es Et Hs Ha. unfold mstat, sfind. rewrite Es, Et.
  rewrite (find_map_on _ f) by (intros t; rewrite Hs; reflexivity).
  destruct (Nat.ltb g (length (msubs s))); [|apply jadv_refl].
  destruct (find _ (mstr s)); cbn; [apply Ha|apply jadv_refl].
Qed.

Theorem mstat_adv s e s' l g : MInv s -> mstep s e = Some (s', l) -> jadv (mstat s g) (mstat s' g).
Proof.
  intros I H.
  assert (Loc : forall k sid a del, local s e k sid a del = Some (s', l) -> jadv (mstat s g) (mstat s' g)).
  { intros k sid a del Hl. apply local_shape in Hl as (sl & t & y & _ & _ & _ & _ & -> & _).
    apply (mstat_map s _ (act_on (k, sgen sl, sid) a)); try reflexivity; [apply act_on_sub|apply act_on_adv]. }
  destruct e as [c q|k|g0 k|k sid|k sid r fin|k sid|k]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - injection H as <- <-. unfold mstat. cbn [msubs mstr]. rewrite length_app. cbn [length].
    destruct (Nat.ltb g (length (msubs s))) eqn:L.
    + apply Nat.ltb_lt in L. replace (Nat.ltb g (length (msubs s) + 1)) with true by (symmetry; apply Nat.ltb_lt; lia).
      apply jadv_refl.
    + right. exact Logic.I.
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (slive s0); [discriminate|].
    injection H as <- <-. apply jadv_refl.
  - destruct (start_fresh s g0 k s' l I) as (sl & _ & _ & Lt & Ns & _ & _ & Es & _); [exact H|].
    assert (Esub : msubs s' = msubs s).
    { cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. destruct (nth_error (mslots s) k); [|discriminate].
      destruct (_ && _); [|discriminate]. injection H as <- _. reflexivity. }
    unfold mstat, sfind. rewrite Esub, Es.
    destruct (Nat.ltb g (length (msubs s))); [|apply jadv_refl].
    destruct (find (fun t => Nat.eqb (ssub t) g) (mstr s)) eqn:F.
    + rewrite (find_app_some _ _ _ _ F). apply jadv_refl.
    + rewrite (find_app_none _ _ _ F). cbn. destruct (Nat.eqb g0 g); cbn; [right; exact Logic.I|apply jadv_refl].
  - exact (Loc _ _ _ _ H).
  - exact (Loc _ _ _ _ H).
  - exact (Loc _ _ _ _ H).
  - destruct (nth_error (mslots s) k) as [sl|]; [|discriminate]. destruct (slive sl); [|discriminate].
    injection H as <- <-. apply (mstat_map s _ (rst_on k (sgen sl))); try reflexivity; [apply rst_on_sub|apply rst_on_adv].
Qed.

Theorem mstat_run s es s' ls g : MInv s -> run s es = Some (s', ls) -> jadv (mstat s g) (mstat s' g).
Proof.
  revert s ls. induction es as [|e es IH]; cbn; intros s ls I H.
  - injection H as <- _. apply jadv_refl.
  - destruct (mstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (run s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (jadv_trans _ _ _ (mstat_adv s e s1 l g I E) (IH s1 ls' (minv_step s e s1 l I E) F)).
Qed.

(** ** INV75–INV76: ownership of stream-level events *)

Lemma sfind_some ss g t : sfind ss g = Some t -> In t ss /\ ssub t = g.
Proof. unfold sfind. intros H. apply find_some in H as (H & E). apply Nat.eqb_eq in E. auto. Qed.

Lemma sfind_in s t : MInv s -> In t (mstr s) -> sfind (mstr s) (ssub t) = Some t.
Proof.
  intros I Ht. unfold sfind. destruct (find (fun u => Nat.eqb (ssub u) (ssub t)) (mstr s)) as [u|] eqn:F.
  - apply find_some in F as (Hu & E). apply Nat.eqb_eq in E. f_equal. exact (owner_unique s u t I Hu Ht E).
  - exfalso. pose proof (find_none _ _ F t Ht) as N. cbn beta in N. rewrite Nat.eqb_refl in N. discriminate.
Qed.

(** A stream-level event on the stream of submission [g0] changes the
    state of [g0] only. *)
Theorem local_isolated s (e : mev Q R) s' l k sid a del t g :
  MInv s -> local s e k sid a del = Some (s', l) ->
  (exists sl, nth_error (mslots s) k = Some sl /\ find_str (mstr s) (k, sgen sl, sid) = Some t) ->
  g <> ssub t -> mstat s' g = mstat s g.
Proof.
  intros I Hl (sl0 & Sl0 & F0) Hg. apply local_shape in Hl as (sl & t' & y & Sl & _ & F & _ & -> & _).
  rewrite Sl in Sl0. injection Sl0 as <-. rewrite F in F0. injection F0 as <-.
  unfold mstat, sfind. cbn [msubs mstr]. unfold upd_act.
  rewrite (find_map_on _ (act_on _ a)) by (intros u; rewrite act_on_sub; reflexivity).
  destruct (Nat.ltb g (length (msubs s))); [|reflexivity].
  destruct (find (fun u => Nat.eqb (ssub u) g) (mstr s)) as [u|] eqn:Fu; cbn; [|reflexivity].
  apply find_some in Fu as (Hu & Eu). apply Nat.eqb_eq in Eu.
  rewrite act_on_skip; [reflexivity|].
  destruct (keyeq (skey u) (k, sgen sl, sid)) eqn:Ek; [|reflexivity].
  apply keyeq_iff in Ek. unfold find_str in F. apply find_some in F as (Ht & Et). apply keyeq_iff in Et.
  assert (u = t') by (apply (key_unique s u t' I Hu Ht); congruence). subst. contradiction.
Qed.

Definition fin_for (g : nat) (l : lbl Q R) : bool :=
  match ldel l with Some (_, g', _, true) => Nat.eqb g' g | _ => false end.

Definition del_for (g : nat) (l : lbl Q R) : bool :=
  match ldel l with Some (_, g', _, _) => Nat.eqb g' g | _ => false end.

Definition is_done (j : jst) : bool := match j with JDone => true | _ => false end.

(** A delivery goes to the client that submitted its owner, the owner's
    stream was live, and the owner is the only submission whose state
    the delivery changes. *)
Theorem delivery_owner s e s' l c g r fin : MInv s -> mstep s e = Some (s', l) -> ldel l = Some (c, g, r, fin) ->
  exists k sid sl t, e = MResp k sid r fin /\ nth_error (mslots s) k = Some sl /\ slive sl = true /\
    find_str (mstr s) (k, sgen sl, sid) = Some t /\ ssub t = g /\ g < length (msubs s) /\
    c = client_of (msubs s) g /\ terminal (sstate t) = false /\
    lfx l = [((k, sgen sl, sid), EAct (AResp fin))] /\
    sstat s' (k, sgen sl, sid) = Some (if fin then SDone else SPart).
Proof.
  intros I H D. destruct e as [c0 q|k|g0 k|k sid|k sid r0 fin0|k sid|k]; cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H.
  - injection H as <- <-. discriminate.
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (slive s0); [discriminate|].
    injection H as <- <-. discriminate.
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (_ && _); [|discriminate].
    injection H as <- <-. discriminate.
  - apply local_shape in H as (sl & t & y & _ & _ & _ & _ & _ & ->). discriminate.
  - pose proof H as H0. apply local_shape in H as (sl & t & y & Sl & V & F & Y & -> & ->). cbn in D.
    injection D as <- <- <- <-. exists k, sid, sl, t.
    unfold find_str in F. pose proof F as F'. apply find_some in F' as (Ht & Ek0).
    do 4 (split; [first [reflexivity|assumption]|]). split; [reflexivity|].
    split; [exact (mi_sub_lt _ I t Ht)|]. split; [reflexivity|]. split; [exact (lstep_live _ _ _ Y)|].
    split; [reflexivity|]. unfold sstat. cbn [mstr]. rewrite find_upd_same. unfold find_str. rewrite F. cbn [option_map].
    unfold act_on. rewrite Ek0, Y. cbn [sstate].
    destruct fin0, (sstate t); cbn in Y; try discriminate; injection Y as <-; reflexivity.
  - apply local_shape in H as (sl & t & y & _ & _ & _ & _ & _ & ->). discriminate.
  - destruct (nth_error (mslots s) k); [|discriminate]. destruct (slive s0); [|discriminate].
    injection H as <- <-. discriminate.
Qed.

(** INV66 for streams: a final response is delivered exactly when its
    owner becomes completed. *)
Theorem final_iff s e s' l g : MInv s -> mstep s e = Some (s', l) ->
  fin_for g l = true <-> (is_done (mstat s g) = false /\ is_done (mstat s' g) = true).
Proof.
  intros I H.
  assert (Gen : forall f, (forall t, ssub (f t) = ssub t) -> msubs s' = msubs s -> mstr s' = map f (mstr s) ->
            (forall t, In t (mstr s) -> ssub t = g -> sstate (f t) = SDone -> sstate t = SDone) ->
            ~ (is_done (mstat s g) = false /\ is_done (mstat s' g) = true)).
  { intros f Hs Es Et Hd (N1 & N2). unfold mstat, sfind in *. rewrite Es, Et in N2.
    rewrite (find_map_on _ f) in N2 by (intros t; rewrite Hs; reflexivity).
    destruct (Nat.ltb g (length (msubs s))); [|discriminate].
    destruct (find _ (mstr s)) as [t|] eqn:F; cbn in N1, N2; [|discriminate].
    apply find_some in F as (Ht & Eg). apply Nat.eqb_eq in Eg.
    destruct (sstate (f t)) eqn:Ef; try discriminate. rewrite (Hd t Ht Eg Ef) in N1. discriminate. }
  assert (NoFin : forall k sid a del, local s e k sid a del = Some (s', l) -> a <> AResp true ->
            (forall t, ldel l = del t -> False) \/ True -> fin_for g l = false ->
            ~ (is_done (mstat s g) = false /\ is_done (mstat s' g) = true)).
  { intros k sid a del Hl Ha _ _. apply local_shape in Hl as (sl & t & y & _ & _ & _ & _ & -> & _).
    apply (Gen (act_on (k, sgen sl, sid) a)); try reflexivity; [apply act_on_sub|].
    intros u _ _ Hd. unfold act_on in Hd. destruct (keyeq (skey u) _); [|exact Hd].
    destruct (lstep a (sstate u)) as [z|] eqn:Ez; [|exact Hd]. cbn in Hd. subst z.
    destruct a as [|[|]|], (sstate u); cbn in Ez; congruence. }
  destruct e as [c q|k|g0 k|k sid|k sid r fin|k sid|k].
  - cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. injection H as <- <-. unfold fin_for. cbn. split; [discriminate|].
    intros (N1 & N2). unfold mstat in *. cbn [msubs mstr] in N2. rewrite length_app in N2.
    destruct (Nat.ltb g (length (msubs s))) eqn:L.
    + replace (Nat.ltb g (length (msubs s) + length [(c, q)])) with true in N2
        by (symmetry; apply Nat.ltb_lt; apply Nat.ltb_lt in L; cbn; lia). congruence.
    + destruct (Nat.ltb g (length (msubs s) + length [(c, q)])); [|discriminate].
      destruct (sfind (mstr s) g) as [t|] eqn:F; [|discriminate].
      apply sfind_some in F as (Ht & <-). apply (mi_sub_lt _ I) in Ht. apply Nat.ltb_ge in L. lia.
  - cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. destruct (nth_error (mslots s) k); [|discriminate]. destruct (slive s0); [discriminate|].
    injection H as <- <-. unfold fin_for. cbn. split; [discriminate|]. intros (N1 & N2). unfold mstat in *. cbn [msubs mstr] in *. congruence.
  - destruct (start_fresh s g0 k s' l I) as (sl & _ & _ & Lt & Ns & _ & _ & Es & _); [exact H|].
    assert (El : ldel l = None /\ msubs s' = msubs s).
    { cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. destruct (nth_error (mslots s) k); [|discriminate].
      destruct (_ && _); [|discriminate]. injection H as <- <-. auto. }
    unfold fin_for. rewrite (proj1 El). split; [discriminate|]. intros (N1 & N2).
    unfold mstat, sfind in *. rewrite (proj2 El), Es in N2.
    destruct (Nat.ltb g (length (msubs s))); [|discriminate].
    destruct (find (fun t => Nat.eqb (ssub t) g) (mstr s)) eqn:F.
    + rewrite (find_app_some _ _ _ _ F) in N2. congruence.
    + rewrite (find_app_none _ _ _ F) in N2. cbn in N2. destruct (Nat.eqb g0 g); discriminate.
  - cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. assert (fin_for g l = false) as Hf.
    { apply local_shape in H as (sl & t & y & _ & _ & _ & _ & _ & ->). reflexivity. }
    rewrite Hf. split; [discriminate|]. intros N. exfalso. exact (NoFin _ _ _ _ H ltac:(discriminate) (or_intror Logic.I) Hf N).
  - cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. destruct fin.
    + pose proof H as H0. apply local_shape in H as (sl & t & y & Sl & V & F & Y & -> & ->).
      unfold fin_for. cbn [ldel].
      unfold find_str in F. pose proof F as F'. apply find_some in F' as (Ht & _).
      assert (St : mstat s (ssub t) = slift (sstate t)).
      { unfold mstat. rewrite (proj2 (Nat.ltb_lt _ _) (mi_sub_lt _ I t Ht)), (sfind_in s t I Ht). reflexivity. }
      assert (St' : mstat (mkM (msubs s) (mslots s) (upd_act (mstr s) (k, sgen sl, sid) (AResp true))) (ssub t) = JDone).
      { unfold mstat. cbn [msubs mstr]. rewrite (proj2 (Nat.ltb_lt _ _) (mi_sub_lt _ I t Ht)).
        unfold sfind, upd_act. rewrite (find_map_on _ (act_on _ _)) by (intros u; rewrite act_on_sub; reflexivity).
        fold (sfind (mstr s) (ssub t)). rewrite (sfind_in s t I Ht). cbn. unfold act_on.
        apply find_some in F as (_ & Ek). rewrite Ek, Y. destruct (sstate t); cbn in Y; try discriminate; injection Y as <-; reflexivity. }
      destruct (Nat.eqb (ssub t) g) eqn:Eg.
      * apply Nat.eqb_eq in Eg. subst g. rewrite St, St'. split; [|reflexivity]. intros _. split; [|reflexivity].
        destruct (sstate t); cbn in Y |- *; congruence.
      * apply Nat.eqb_neq in Eg. split; [discriminate|]. intros (N1 & N2).
        rewrite (local_isolated s _ _ _ k sid (AResp true) _ t g I H0) in N2; [congruence| |congruence].
        exists sl. split; [exact Sl|exact F].
    + assert (fin_for g l = false) as Hf.
      { apply local_shape in H as (sl & t & y & _ & _ & _ & _ & _ & ->). reflexivity. }
      rewrite Hf. split; [discriminate|]. intros N. exfalso. exact (NoFin _ _ _ _ H ltac:(discriminate) (or_intror Logic.I) Hf N).
  - cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. assert (fin_for g l = false) as Hf.
    { apply local_shape in H as (sl & t & y & _ & _ & _ & _ & _ & ->). reflexivity. }
    rewrite Hf. split; [discriminate|]. intros N. exfalso. exact (NoFin _ _ _ _ H ltac:(discriminate) (or_intror Logic.I) Hf N).
  - cbn -[andb negb Nat.ltb started nactive local set_nth nth_error] in H. destruct (nth_error (mslots s) k) as [sl|]; [|discriminate]. destruct (slive sl); [|discriminate].
    injection H as <- <-. unfold fin_for. cbn. split; [discriminate|]. intros N.
    exfalso. apply (Gen (rst_on k (sgen sl))); try reflexivity; [apply rst_on_sub| |exact N].
    intros u _ _ Hd. unfold rst_on in Hd. destruct (live_on k (sgen sl) u); [discriminate|exact Hd].
Qed.

(** At most one final response per submission along any execution, and
    from the initial state exactly one once it is completed. *)
Theorem final_count s es s' ls g : MInv s -> run s es = Some (s', ls) ->
  length (filter (fin_for g) ls) + (if is_done (mstat s g) then 1 else 0) = (if is_done (mstat s' g) then 1 else 0).
Proof.
  revert s ls. induction es as [|e es IH]; cbn; intros s ls I H.
  - injection H as <- <-. reflexivity.
  - destruct (mstep s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (run s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- <-.
    rewrite <- (IH s1 ls' (minv_step s e s1 l I E) F). cbn [filter].
    pose proof (final_iff s e s1 l g I E) as Fi. pose proof (mstat_adv s e s1 l g I E) as Ad.
    destruct (fin_for g l) eqn:Fl.
    + destruct (proj1 Fi eq_refl) as (D0 & D1). rewrite D0, D1. cbn [length]. lia.
    + destruct (is_done (mstat s g)) eqn:D0.
      * assert (D1 : is_done (mstat s1 g) = true).
        { destruct (mstat s g) eqn:M; try discriminate. destruct Ad as [<-|[]]. reflexivity. }
        rewrite D1. reflexivity.
      * destruct (is_done (mstat s1 g)) eqn:D1; [|reflexivity].
        exfalso. assert (Hc : false = true) by (apply Fi; auto). discriminate.
Qed.

(** INV76: [MStart] commutes with a stream-level event that does not end
    a stream. *)
Definition nonending (a : act) : bool := match a with AEnd | AResp false => true | _ => false end.

Lemma act_on_live_eq k gn x a t : nonending a = true -> live_on k gn (act_on x a t) = live_on k gn t.
Proof.
  intros Na. unfold act_on. destruct (keyeq (skey t) x); [|reflexivity].
  destruct (lstep a (sstate t)) as [y|] eqn:E; [|reflexivity].
  unfold live_on. change (on_conn k gn t && negb (terminal y) = on_conn k gn t && negb (terminal (sstate t))).
  destruct a as [|[|]|], (sstate t); cbn in Na, E |- *; try discriminate; injection E as <-; reflexivity.
Qed.

Lemma nactive_nonending ss k gn x a : nonending a = true -> nactive (upd_act ss x a) k gn = nactive ss k gn.
Proof.
  intros Na. unfold nactive, upd_act. induction ss as [|t ss IH]; cbn; [reflexivity|].
  rewrite (act_on_live_eq k gn x a t Na). destruct (live_on k gn t); cbn; rewrite IH; reflexivity.
Qed.

Lemma started_upd ss x a g : started (upd_act ss x a) g = started ss g.
Proof. unfold started, upd_act. induction ss as [|t ss IH]; cbn; [reflexivity|]. rewrite act_on_sub, IH. reflexivity. Qed.

Theorem start_commute s e k2 sid2 a g k s1 l1 s2 l2 :
  MInv s -> local_of e = Some (k2, sid2) -> act_of e = Some a -> nonending a = true ->
  mstep s e = Some (s1, l1) -> mstep s1 (MStart g k) = Some (s2, l2) ->
  exists s1', mstep s (MStart g k) = Some (s1', l2) /\ mstep s1' e = Some (s2, l1).
Proof.
  intros I L A Na M1 M2.
  rewrite (mstep_local_eq lim s e k2 sid2 a L A) in M1.
  pose proof M1 as M1'. apply local_shape in M1 as (sl2 & t & y & S2 & V2 & F2 & Y2 & -> & ->).
  set (x := (k2, sgen sl2, sid2)) in *.
  cbn -[andb negb Nat.ltb started nactive local set_nth nth_error upd_act] in M2. destruct (nth_error (mslots s) k) as [sl|] eqn:Sl; [|discriminate].
  rewrite started_upd, nactive_nonending in M2 by exact Na.
  destruct (slive sl && Nat.ltb g (length (msubs s)) && negb (started (mstr s) g)
            && Nat.ltb (nactive (mstr s) k (sgen sl)) lim) eqn:G; [|discriminate].
  injection M2 as <- <-.
  set (xn := (k, sgen sl, 2 * snext sl + 1)).
  exists (mkM (msubs s) (set_nth k (mkSlot (sgen sl) true (S (snext sl))) (mslots s)) (mstr s ++ [mkStrm xn g SOpen])).
  split; [cbn -[andb negb Nat.ltb started nactive set_nth nth_error]; rewrite Sl, G; reflexivity|].
  assert (Fresh : xn <> x).
  { intros E. assert (Hs : mstep s (MStart g k) =
      Some (mkM (msubs s) (set_nth k (mkSlot (sgen sl) true (S (snext sl))) (mslots s)) (mstr s ++ [mkStrm xn g SOpen]),
            mkL (MStart g k) [(xn, ECreate)] None)) by (cbn -[andb negb Nat.ltb started nactive set_nth nth_error]; rewrite Sl, G; reflexivity).
    destruct (start_fresh s g k _ _ I Hs) as (sl' & Sl' & _ & _ & _ & _ & Fr & _).
    rewrite Sl in Sl'. injection Sl' as <-. fold xn in Fr. rewrite E in Fr. rewrite F2 in Fr. discriminate. }
  rewrite (mstep_local_eq lim _ e k2 sid2 a L A). unfold local. cbn [mslots mstr msubs].
  assert (Hsl : exists sl2', nth_error (set_nth k (mkSlot (sgen sl) true (S (snext sl))) (mslots s)) k2 = Some sl2' /\
                 sgen sl2' = sgen sl2 /\ slive sl2' = true).
  { destruct (Nat.eq_dec k k2) as [<-|Ek].
    - rewrite (set_nth_eq _ _ _ _ Sl). rewrite Sl in S2. injection S2 as <-. eexists; split; [reflexivity|]. cbn. auto.
    - rewrite set_nth_neq by exact Ek. exists sl2. auto. }
  destruct Hsl as (sl2' & E2 & G2 & V2'). rewrite E2, V2', G2. fold x.
  unfold find_str in F2 |- *. rewrite (find_app_some _ _ _ _ F2), Y2.
  f_equal. f_equal. f_equal. unfold upd_act. rewrite map_app. cbn [map].
  rewrite (act_on_skip x a (mkStrm xn g SOpen)); [reflexivity|].
  cbn [skey]. apply keyeq_false. exact Fresh.
Qed.

End Inv.
