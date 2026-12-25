(** * IV331-IV338, IV347: HF's client behind given octets, and the hop that a server's places make

    What IV-VI-F needed of the client and of the run of both ends says
    nothing of nginx.  Here it is for any server, and any number of requests.

    - [Client] (IV331): a run of HF's client that has received nothing, has
      not seen the server's FIN (HS-O44), and has written at least [x];
    - [joint] (IV332): with a run of HF's server that received [x] it is one
      run of the connection.  The server may have seen the client's FIN, if
      the client had ended by then with all that it wrote received;
    - [close_no_more] (IV333): a client that said "close" wrote nothing
      behind that request, whatever number of requests came before it;
    - [client_at], [client_run] (IV334-IV336): the client that wrote [qs]
      and of one more request the first octets.  Only the requests before
      the last one must not say "close";
    - [client_covers] (IV337, IV338): so any octets that begin a sequence of
      such requests are what some client has written, exactly;
    - [writers], [cuts] (IV342-IV344): the writers and readers that lie at
      given texts, and that [HSJoint.conn_obs] has these;
    - [places_safe] (IV347): a hop whose readers are the first texts is not
      smuggling.  No HF.

    No implementation is mentioned.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser HSExec HSRel HSKeep HSObs.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From FvHttp Require HFDuplex.
From FvHttp Require Import HFContext HFOctets HFServerRead HFClientRead HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HSJoint.
Import ListNotations.

(** ** The client (IV331) *)
Definition Client (c : ccfg) (k : cconn) (x : bytes) : Prop := KRun c cfresh k /\ c_all k = [] /\ Begins x (c_out k) /\ c_end k <> EFin.
(** What the client's side must be if the server has seen its FIN. *)
Definition Ended (k : cconn) (x : bytes) : Prop := SendEnded k /\ x = c_out k.

(** ** One run of the connection (IV332) *)
Theorem joint c d k h : Client c k (s_all h) -> SRun d sfresh h -> (s_end h = EFin -> Ended k (s_all h)) -> JRun c d jfresh (k, h).
Proof.
  intros (R & A & B & Fk) S Fh. refine (jrun_trans _ _ _ _ _ (lift_client c d cfresh k sfresh R _ _) (lift_server c d k sfresh h S B _)).
  - rewrite A. exists []. reflexivity.
  - intros _ X. destruct (Fk X).
  - intros _ X. exact (Fh X).
Qed.

(** ** Behind "close" (IV333) *)
Lemma ser_octets q : ser_ok q = true -> ReqOctets strict (ser q) q (negb (persistent 1 (req_fields q))).
Proof.
  intros O. split; [|intros z; exact (ser_roundtrip q z O)]. intros E. pose proof (ser_roundtrip q [] O) as X. rewrite E in X. apply req_octets in X as (u & Eu & Nu & _).
  symmetry in Eu. apply app_eq_nil in Eu as [-> _]. exact (Nu eq_refl).
Qed.
Lemma text_first q l y v : ser_ok q = true -> Texts l (ser q ++ y :: v) -> exists q0 l0, l = q0 :: l0 /\ req_sim q q0 /\ Texts l0 (y :: v).
Proof.
  intros O T. destruct l as [|q0 l0].
  { exfalso. remember (ser q ++ y :: v) as w eqn:E. remember (@nil request) as l eqn:El. destruct T; [|discriminate El]. symmetry in E. apply app_eq_nil in E as [_ E]. discriminate E. }
  destruct (texts_uncons _ _ _ T) as (ui & rest & cl & E & U & T1). pose proof (proj2 U rest) as X. cbv beta in X. rewrite <- E in X.
  destruct (req_one_cut _ _ _ _ _ _ _ _ _ (ser_roundtrip q (y :: v) O) X) as [<- Sm]. exists q0, l0. auto.
Qed.
Lemma ser_not_nil q : ser_ok q = true -> ser q <> [].
Proof. intros O. exact (proj1 (ser_octets q O)). Qed.
Lemma texts_first qs l y v : Forall (fun q => ser_ok q = true) qs -> Texts l (xs (map ser qs) ++ y :: v) -> exists l1 l2, l = l1 ++ l2 /\ Forall2 req_sim qs l1 /\ Texts l2 (y :: v).
Proof.
  intros O. revert l. induction O as [|q qs O _ IH]; intros l T; [exists [], l; auto|]. cbn [map] in T. rewrite xs_cons, <- app_assoc in T.
  assert (N : exists y1 v1, xs (map ser qs) ++ y :: v = y1 :: v1) by (destruct (xs (map ser qs)); cbn; eauto). destruct N as (y1 & v1 & N). rewrite N in T.
  destruct (text_first _ _ _ _ O T) as (q0 & l0 & -> & Sm & T1). rewrite <- N in T1. destruct (IH _ T1) as (l1 & l2 & -> & F & T2). exists (q0 :: l1), l2. auto.
Qed.
Theorem close_no_more c k qs q a x : Forall (fun q => ser_ok q = true) (qs ++ [q]) -> says_close (req_fields q) = true -> Client c k (xs (map ser (qs ++ [q])) ++ a :: x) -> False.
Proof.
  intros O Cl (R & _ & (b & B) & _). pose proof (krun_inv _ _ _ (cfresh_inv c) R) as Iv. pose proof (client_texts _ _ R) as T.
  rewrite B in T. rewrite <- !app_assoc in T. cbn [app] in T. destruct (texts_first _ _ _ _ O T) as (l1 & l2 & Eq & F & T2).
  apply Forall2_app_inv_l in F as (la & lb & Fa & Fb & ->). inversion Fb as [|? p ? ? Sm F0]; subst. inversion F0; subst. rewrite <- app_assoc in Eq. cbn [app] in Eq.
  assert (Cl2 : says_close (req_fields p) = true) by (rewrite <- (HFDuplex.says_close_sim _ _ (proj1 (proj2 (proj2 (proj2 Sm))))); exact Cl).
  destruct (ki_close _ _ Iv (length la) p ltac:(rewrite Eq, nth_error_app2, Nat.sub_diag by lia; reflexivity) Cl2) as [L _]. rewrite Eq, length_app in L. cbn [length] in L.
  destruct l2; [|cbn [length] in L; lia]. remember (@nil request) as l eqn:El. remember (a :: x ++ b ++ c_left k) as w eqn:Ew. destruct T2; [discriminate Ew|discriminate El].
Qed.

(** ** Clients that exist (IV334 to IV338) *)
Definition Goes (q : request) : Prop := says_close (req_fields q) = false.
Lemma persists_goes px q : ReqPersists px q -> Goes q.
Proof. exact (persists_close _ _ _ _). Qed.

(** It wrote [qs], and of [q] all but [u]; [e]: it has ended. *)
Definition client_at (qs : list request) (q : request) (v u : bytes) (e : bool) : cconn :=
  mkCconn [] [] EOpen (qs ++ [q]) (qs ++ [q]) [] (xs (map ser qs) ++ v) u (if e then MClosed else if says_close (req_fields q) then MQuiet else MSend).
(** Between two requests. *)
Definition client_between (qs : list request) : cconn := mkCconn [] [] EOpen qs qs [] (xs (map ser qs)) [] MSend.

Lemma snoc_xs qs q : xs (map ser (qs ++ [q])) = xs (map ser qs) ++ ser q.
Proof. unfold xs. rewrite map_app, flat_map_app. cbn [map flat_map]. rewrite app_nil_r. reflexivity. Qed.
Lemma client_next c qs q v u : c_persist c = true -> ser_ok q = true -> ser q = v ++ u -> KRun c cfresh (client_between qs) -> KRun c cfresh (client_at qs q v u false).
Proof.
  intros Cp O E R. refine (KR_step _ _ _ _ (KR_step _ _ _ _ R (K_start c (client_between qs) q (ser q) _ eq_refl eq_refl eq_refl (ser_octets q O) _ (fun _ => eq_refl))) _); [intros X; congruence|].
  refine (K_write c (mkCconn [] [] EOpen (qs ++ [q]) (qs ++ [q]) [] (xs (map ser qs)) (ser q) (if says_close (req_fields q) then MQuiet else MSend)) v u _ E).
  unfold reads. cbn [c_mode]. destruct (says_close (req_fields q)); auto.
Qed.
Lemma client_goes c qs : c_persist c = true -> Forall (fun q => ser_ok q = true) qs -> Forall Goes qs -> KRun c cfresh (client_between qs).
Proof.
  intros Cp O G. induction qs as [|q qs IH] using rev_ind; [apply KR_here|]. apply Forall_app in O as [O Oq]. apply Forall_app in G as [G Gq]. inversion_clear Oq as [|? ? Oq' _]. inversion_clear Gq as [|? ? Gq' _].
  pose proof (client_next c qs q (ser q) [] Cp Oq' (eq_sym (app_nil_r _)) (IH O G)) as R. unfold client_at in R. rewrite Gq' in R. unfold client_between. rewrite snoc_xs. exact R.
Qed.
Theorem client_run c qs q v u e : c_persist c = true -> Forall (fun q => ser_ok q = true) (qs ++ [q]) -> Forall Goes qs -> ser q = v ++ u -> KRun c cfresh (client_at qs q v u e).
Proof.
  intros Cp O G E. apply Forall_app in O as [O Oq]. inversion_clear Oq as [|? ? Oq' _]. pose proof (client_next c qs q v u Cp Oq' E (client_goes c qs Cp O G)) as R.
  destruct e; [|exact R]. exact (KR_step _ _ _ _ R (K_close c _)).
Qed.

(** Octets that begin a sequence of texts end inside or behind one of them. *)
Lemma cut_in qs x z : x <> [] -> xs (map ser qs) = x ++ z -> exists qs1 q qs2 v u, qs = qs1 ++ q :: qs2 /\ x = xs (map ser qs1) ++ v /\ ser q = v ++ u /\ v <> [].
Proof.
  revert x. induction qs as [|q qs IH]; intros x N E; [destruct x; [contradiction|discriminate E]|]. cbn [map] in E. rewrite xs_cons in E.
  destruct (Nat.le_gt_cases (length x) (length (ser q))) as [L|L].
  - exists [], q, qs, x, (skipn (length x) (ser q)). split; [reflexivity|]. split; [reflexivity|]. split; [|exact N]. apply (f_equal (firstn (length x))) in E.
    rewrite !firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in E. replace (length x - length (ser q)) with 0 in E by lia. rewrite firstn_O, app_nil_r in E. rewrite <- E at 1. symmetry. apply firstn_skipn.
  - assert (Ex : x = ser q ++ skipn (length (ser q)) x).
    { apply (f_equal (firstn (length (ser q)))) in E. rewrite !firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r in E. replace (length (ser q) - length x) with 0 in E by lia. rewrite firstn_O, app_nil_r in E.
      rewrite E at 1. symmetry. apply firstn_skipn. }
    set (x' := skipn (length (ser q)) x) in *. assert (N' : x' <> []) by (intros X; rewrite X, app_nil_r in Ex; rewrite Ex in L; lia).
    rewrite Ex, <- app_assoc in E. apply app_inv_head in E. destruct (IH x' N' E) as (qs1 & q1 & qs2 & v & u & -> & E1 & E2 & N2). exists (q :: qs1), q1, qs2, v, u.
    split; [reflexivity|]. split; [cbn [map]; rewrite xs_cons, <- app_assoc, <- E1; exact Ex|auto].
Qed.

(** A client that has written exactly [x], for any [x] that begins texts of
    requests of which none but the last says "close".  The requests that it
    has begun are the first ones of [qs]. *)
Theorem client_covers c qs x z e : c_persist c = true -> Forall (fun q => ser_ok q = true) qs -> Forall Goes (removelast qs) -> x <> [] -> xs (map ser qs) = x ++ z ->
  exists k n, Client c k x /\ c_out k = x /\ (e = true -> Ended k x) /\ c_sent k = firstn n qs /\ xs (map ser (firstn n qs)) = c_out k ++ c_left k.
Proof.
  intros Cp O G N E. destruct (cut_in qs x z N E) as (qs1 & q & qs2 & v & u & -> & Ex & Eq & _).
  assert (G1 : Forall Goes qs1) by (rewrite removelast_app in G by discriminate; apply Forall_app in G; tauto).
  assert (O1 : Forall (fun q => ser_ok q = true) (qs1 ++ [q])) by (change (q :: qs2) with ([q] ++ qs2) in O; rewrite app_assoc in O; apply Forall_app in O; tauto).
  assert (F : firstn (S (length qs1)) (qs1 ++ q :: qs2) = qs1 ++ [q]) by (rewrite firstn_app, firstn_all2 by lia; replace (S (length qs1) - length qs1) with 1 by lia; reflexivity).
  exists (client_at qs1 q v u e), (S (length qs1)). rewrite F. unfold Client, Ended. cbn [client_at c_all c_out c_end c_sent c_left].
  split; [split; [exact (client_run c qs1 q v u e Cp O1 G1 Eq)|]; split; [reflexivity|]; split; [exists []; rewrite app_nil_r, Ex; reflexivity|discriminate]|].
  split; [auto|]. split; [intros ->; split; [left; reflexivity|exact Ex]|]. split; [reflexivity|]. rewrite snoc_xs, Eq, app_assoc. reflexivity.
Qed.

(** ** Writers and readers at given texts (IV342 to IV344) *)
Fixpoint writers (i a : nat) (us : list bytes) : list (wmsg nat) :=
  match us with [] => [] | u :: us => WM i a (iv a (a + length u)) :: writers (S i) (a + length u) us end.
Fixpoint cuts (a : nat) (us : list bytes) : list (rmsg nat) :=
  match us with [] => [] | u :: us => RM a (iv a (a + length u)) :: cuts (a + length u) us end.

Definition TextsOf (us : list bytes) (qs : list request) : Prop := Forall2 (fun u q => exists c, ReqOctets strict u q c) us qs.
Lemma texts_of qs v : Texts qs v -> exists us, xs us = v /\ TextsOf us qs.
Proof.
  induction 1 as [|q u c qs v U _ (us & E & F)]; [exists []; split; [reflexivity|constructor]|].
  exists (u :: us). split; [cbn; rewrite <- E; reflexivity|]. constructor; [exists c; exact U|exact F].
Qed.
Lemma sers_texts qs : Forall (fun q => ser_ok q = true) qs -> TextsOf (map ser qs) qs.
Proof. induction 1 as [|q qs O _ IH]; constructor; [eexists; exact (ser_octets q O)|exact IH]. Qed.

Lemma writers_cut us qs : TextsOf us qs -> forall i a,
  map (fun j => WM (i + j) (a + ncut (xs us) j) (iv (a + ncut (xs us) j) (a + ncut (xs us) (S j)))) (List.seq 0 (length qs)) = writers i a us.
Proof.
  induction 1 as [|u q us qs (c & U) F IH]; intros i a; [reflexivity|]. cbn [length]. rewrite <- cons_seq, <- seq_shift. cbn [map writers].
  change (xs (u :: us)) with (u ++ xs us). rewrite (ncut_cons _ _ _ _ 0 U).
  change (ncut (u ++ xs us) 0) with 0. change (ncut (xs us) 0) with 0. rewrite !Nat.add_0_r. f_equal.
  rewrite map_map, <- IH. apply map_ext. intros j. change (xs (u :: us)) with (u ++ xs us).
  rewrite (ncut_cons _ _ _ _ j U), (ncut_cons _ _ _ _ (S j) U), !Nat.add_assoc. replace (i + S j) with (S i + j) by lia. reflexivity.
Qed.
Theorem writers_same k us : TextsOf us (c_sent k) -> xs us = c_out k ++ c_left k -> conn_w (c_out k ++ c_left k) (length (c_sent k)) = writers 0 0 us.
Proof. intros F E. rewrite <- E, <- (writers_cut us _ F 0 0). reflexivity. Qed.

Lemma cuts_cut z us qs : TextsOf us qs -> forall a,
  map (fun j => RM (a + ncut (xs us ++ z) j) (iv (a + ncut (xs us ++ z) j) (a + ncut (xs us ++ z) (S j)))) (List.seq 0 (length qs)) = cuts a us.
Proof.
  induction 1 as [|u q us qs (c & U) F IH]; intros a; [reflexivity|]. cbn [length]. rewrite <- cons_seq, <- seq_shift. cbn [map cuts].
  change (xs (u :: us)) with (u ++ xs us). rewrite <- app_assoc, (ncut_cons _ _ _ _ 0 U).
  change (ncut (u ++ xs us ++ z) 0) with 0. change (ncut (xs us ++ z) 0) with 0. rewrite !Nat.add_0_r. f_equal.
  rewrite map_map, <- IH. apply map_ext. intros j. rewrite (ncut_cons _ _ _ _ j U), (ncut_cons _ _ _ _ (S j) U), !Nat.add_assoc. reflexivity.
Qed.
Lemma took_all qs : took_ix (map Took qs) = List.seq 0 (length qs).
Proof.
  unfold took_ix. rewrite length_map. apply forallb_filter_id, forallb_forall. intros i H. apply List.in_seq in H. rewrite nth_error_map.
  destruct (nth_error qs i) eqn:E; [reflexivity|]. apply nth_error_None in E. lia.
Qed.
Theorem readers_same us qs z : TextsOf us qs -> conn_r (xs us ++ z) (took_ix (map Took qs)) = cuts 0 us.
Proof. intros F. rewrite took_all, <- (cuts_cut z us qs F 0). reflexivity. Qed.

(** The hop of a run in which the server took [qs], whose texts are [us1]. *)
Theorem obs_same k h us us1 qs z : TextsOf us (c_sent k) -> xs us = c_out k ++ c_left k -> s_log h = map Took qs -> TextsOf us1 qs -> c_out k ++ c_left k = xs us1 ++ z ->
  conn_obs k h = fun _ => Hop (writers 0 0 us) (cuts 0 us1).
Proof. intros F E L F1 E1. unfold conn_obs. rewrite (writers_same k us F E), L, E1, (readers_same us1 qs z F1). reflexivity. Qed.

(** ** Without HF (IV347) *)
Lemma cuts_from a us j m : nth_error (cuts a us) j = Some m -> Forall (fun u => u <> []) us -> a <= r_anchor _ m /\ (0 < j -> a < r_anchor _ m).
Proof.
  revert a j. induction us as [|u us IH]; intros a [|j] E N; cbn [cuts nth_error] in E; try discriminate E.
  - injection E as <-. cbn. lia.
  - inversion_clear N as [|? ? Nu N']. destruct (IH _ _ E N') as [L _]. assert (0 < length u) by (destruct u; [contradiction|cbn; lia]). lia.
Qed.
Lemma cuts_exclusive a us : Forall (fun u => u <> []) us -> Exclusive (cuts a us).
Proof.
  revert a. induction us as [|u us IH]; intros a N j k m1 m2 E1 E2 E; [destruct j; discriminate E1|]. pose proof (cuts_from _ _ _ _ E1 N) as [L1 S1]. pose proof (cuts_from _ _ _ _ E2 N) as [L2 S2].
  destruct j as [|j], k as [|k]; cbn [cuts nth_error] in E1, E2; [reflexivity|injection E1 as <-; cbn in E; specialize (S2 ltac:(lia)); lia|injection E2 as <-; cbn in E; specialize (S1 ltac:(lia)); lia|].
  inversion_clear N as [|? ? _ N']. f_equal. exact (IH _ N' j k m1 m2 E1 E2 E).
Qed.
Lemma cuts_owned i a us more : StructIntegrity (writers i a (us ++ more)) (cuts a us).
Proof.
  revert i a. induction us as [|u us IH]; intros i a m I; [destruct I|]. cbn [cuts app writers] in *. destruct I as [<-|I].
  - eexists. split; [left; reflexivity|]. split; [reflexivity|intros x H; exact H].
  - destruct (IH (S i) _ m I) as (w & Iw & O). exists w. split; [right; exact Iw|exact O].
Qed.
Theorem places_safe us more : Forall (fun u => u <> []) us -> ~ ChainSmuggling (fun _ => Hop (writers 0 0 (us ++ more)) (cuts 0 us)) 0.
Proof. intros N. apply (boundary_no_smuggling _ (fun _ => Hop (writers 0 0 (us ++ more)) (cuts 0 us)) 0). intros n _. split; [exact (cuts_owned 0 0 us more)|exact (cuts_exclusive 0 us N)]. Qed.

(** No server of HF takes anything behind a request that does not persist,
    wherever it stands on the connection. *)
Theorem persist_needed d h qs q l : SRun d sfresh h -> s_log h = map Took qs ++ Took q :: l -> l <> [] -> ReqPersists (k_proxy d) q.
Proof.
  intros R E N. assert (D : ReqPersists (k_proxy d) q \/ ~ ReqPersists (k_proxy d) q).
  { unfold ReqPersists. rewrite persists_iff. destruct (persistent _ _); [|right; intros [X _]; discriminate X].
    destruct (k_proxy d); [|left; auto]. destruct (snd (req_version q)) as [|n]; [right; intros [_ [X|[X|X]]]; [lia|discriminate X..]|left; split; [reflexivity|left; lia]]. }
  destruct D as [D|D]; [exact D|]. exfalso. pose proof (server_log _ _ R) as Q. rewrite E in Q. destruct (sequence_last _ _ _ _ (map Took qs) _ _ _ _ Q D) as [X _]. exact (N X).
Qed.
