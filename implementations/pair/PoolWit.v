(** * IV1360 (file PoolWit): two clients, one connection to the server

    The exchange of [NgxProxyNormal] twice, by two clients, one after the
    other.  The second gets the connection that the first has given back.  Both
    send the same octets and the server answers both with the same octets: what
    tells the two apart is only who asked.

    - [psteps_pool]: what one client does while no other has a transaction is an
      execution of the whole;
    - [pool_two] (IV1360): the connection carries two requests, the first for
      client 0 and the second for client 1; each client has one answer, made
      from the response with the number of its own request.

    So [PoolView.pool_source] and [PoolDraw.pool_drawn] are not about nothing.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From FvNgxBridge Require Import IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxNormal.
From DMNgxProxy Require Import NgxProxy NgxProxyFacts NgxProxyNormal.
From IVPair Require Import PoolView.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section STEPS.
Variables (cd : code) (host : list Z).
Inductive psteps : pst -> pst -> Prop := PsO p : psteps p p | PsS p p1 p2 : psteps p p1 -> pstep cd host p1 p2 -> psteps p p2.
Lemma psteps_sides p a b cs t sr : psteps p (P a cs t sr) -> sides cd a b -> psteps p (P b cs t sr).
Proof. intros A. induction 1 as [|b c _ IH S]; [exact A|]. exact (PsS _ _ _ IH (PSide _ _ _ _ _ _ _ S)). Qed.
Lemma psteps_pool s k p' : mrun cd host s -> (forall k', k' <> k -> q_tx (m_cl s k') = None) -> psteps (as_one s k) p' ->
  exists s', mrun cd host s' /\ as_one s' k = p' /\ (forall k', k' <> k -> m_cl s' k' = m_cl s k') /\ forall c, exists l, m_who s' c = m_who s c ++ repeat k l.
Proof.
  intros R N X. remember (as_one s k) as p eqn:E. induction X as [p|p p1 p2 X IH S].
  - subst p. exists s. split; [exact R|]. split; [reflexivity|]. split; [reflexivity|]. intros c. exists 0. symmetry. apply app_nil_r.
  - destruct (IH E) as (s1 & R1 & E1 & O1 & W1). exists (after s1 k p2). split; [|split; [|split]].
    + apply MRS; [exact R1|rewrite E1; exact S|]. intros k' c Ne T. rewrite (O1 _ Ne), (N _ Ne) in T. discriminate T.
    + unfold as_one, after. cbn. rewrite Nat.eqb_refl. now destruct p2.
    + intros k' Ne. cbn. destruct (Nat.eqb_spec k' k); [congruence|exact (O1 _ Ne)].
    + intros c. destruct (W1 c) as (l & Q). exists (l + (asked_on (p_cs p2) c - asked_on (m_cs s1) c)). cbn. rewrite Q, <- app_assoc, repeat_app. reflexivity.
Qed.
End STEPS.

Local Abbreviation Go := (psteps cdw whost).
Definition behind (b : uconn) : uconn := Uc (u_got b ++ wback) (List.length (u_got b ++ wback)) (u_wire b ++ wup) true (u_att b ++ [Att 0 (List.length (u_wire b)) wup]) (u_rd b ++ [Rd (List.length (u_got b)) (Some (List.length (u_got b ++ wback))) true (List.length (u_att b))]).
Definition two : uconn := behind wconn.
(** One exchange of a client that has done nothing yet, on [b]. *)
Lemma serve cs b ca : b = uc0 \/ b = wconn -> (forall n x, pstep cdw whost (P n cs (Some (Tx 0 x 0 TWait)) []) (P n [asks b 0 x] (Some (Tx 0 x 0 (THead 0 ca))) [])) ->
  exists n, Go (P s0 cs None []) (P n [behind b] None [(0, Some (0, List.length (u_rd b)))]) /\ s_wire n = wdown ++ whello.
Proof.
  intros B First. destruct to_body as (s1 & m0 & F & ou & R & E1 & Mt & Lf & Gg & Sm & Cl & Gw & Ln & Ls). cbv zeta in R. set (l := Life _ _ _ _ _) in R. set (o := Obj s1 true false false [] false true _ (Some m0) wreq) in R.
  assert (Ut : up_text whost o wup).
  { exists wline. split; [exact Ln|]. unfold up_head, up_len, body_octs, body_chunked. cbn [o o_c o_at]. rewrite (proj2 Cl), (proj1 Cl), Ls, Gw, Sm. unfold stands. rewrite E1. vm_compute. reflexivity. }
  destruct head_ok as (H1 & H2 & H3 & H4).
  assert (R1 : Go (P s0 cs None []) (P _ cs None [])) by exact (psteps_sides _ _ _ _ _ _ _ _ (PsO _ _ _) R).
  eassert (R2 : Go (P s0 cs None []) _) by (eapply PsS; [exact R1|]; eapply PStart; [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact Ut]).
  eassert (R3 : Go (P s0 cs None []) _) by (eapply PsS; [exact R2|]; exact (First _ _)).
  eassert (R4 : Go (P s0 cs None []) _) by (eapply PsS; [exact R3|]; eapply (PWrite _ _ _ _ _ _ _ _ _ _ _ wup); [reflexivity|reflexivity|destruct B as [-> | ->]; reflexivity|discriminate|apply starts_refl]).
  eassert (R5 : Go (P s0 cs None []) _) by (eapply PsS; [exact R4|]; eapply (PRecv _ _ _ _ _ _ _ _ wback); [reflexivity|reflexivity|reflexivity|discriminate]).
  assert (Rh : read_head (there (Uc (u_got (asks b 0 wup) ++ wback) (u_used (asks b 0 wup)) (u_wire (asks b 0 wup) ++ wup) true (u_att (asks b 0 wup)) (u_rd (asks b 0 wup)))) = Some whead_read) by (destruct B as [-> | ->]; exact H1).
  eassert (R6 : Go (P s0 cs None []) _).
  { eapply PsS; [exact R5|]. eapply (PHead _ _ _ _ _ _ _ _ _ _ _ _ whead_read _ wpost o wline Plain [(n_length, [x35])] false [([x53; x65; x72; x76; x65; x72], [x73])] [] []);
      [reflexivity|exact Rh|rewrite H2; discriminate|rewrite H2; discriminate|exact H3|reflexivity|exact Mt|exact Ln|reflexivity|discriminate| |].
    - cbn [app]. apply Forall_cons; [|apply Forall_nil]. left. eexists. split; [left; reflexivity|]. split; [reflexivity|]. vm_compute. intuition discriminate.
    - apply NAnswer. discriminate. }
  eassert (R7 : Go (P s0 cs None []) _).
  { eapply PsS; [exact R6|]. eapply (PData _ _ _ _ _ _ _ _ _ _ _ _ _ _ 5 [x68; x65; x6c; x6c; x6f] (FLen 0)); [reflexivity| |].
    - match goal with |- eat _ (there ?w) _ _ _ => replace (there w) with (SW.codes "hello" ++ []) by (destruct B as [-> | ->]; vm_compute; reflexivity) end. exact (EatLen 5 (SW.codes "hello") [] ltac:(discriminate) ltac:(vm_compute; discriminate)).
    - cbv zeta. apply (NPiece _ _ s1 false [] true _ _ _ _ _ _ _ _ _ _ [] _ 0 _). left. discriminate. }
  assert (R8 : Go (P s0 cs None []) (P (N (Some (Obj s1 true false true whello false true (start_in [] wreq fresh0) (Some m0) wreq)) None wdown false wreq [] false kback [l] [OutEv 0 true (wdown ++ whello) Whole] F) [behind b] None [(0, Some (0, List.length (u_rd b)))])).
  { eapply PsS; [exact R7|]. destruct B as [-> | ->]; [exact (PKeep cdw whost _ [behind uc0] _ 0 wup 0 (behind uc0) eq_refl eq_refl)|exact (PKeep cdw whost _ [behind wconn] _ 0 wup 0 (behind wconn) eq_refl eq_refl)]. }
  clear R2 R3 R4 R5 R6 R7. eexists. split.
  { refine (psteps_sides _ _ _ _ _ _ _ _ R8 _). eapply SdS; [eapply SdS; [apply Sd0|]|].
    - exact (NPass cdw s1 true false true whello [] false true _ (Some m0) wreq None wdown wreq [] false kback [l] _ F ltac:(discriminate)).
    - exact (NSend cdw (Obj s1 true false true [] false true _ (Some m0) wreq) None (wdown ++ whello) [] wreq [] false kback [l] _ F ltac:(discriminate)). }
  reflexivity.
Qed.
(** IV1360 *)
Theorem pool_two : exists s, mrun cdw whost s /\ m_cs s = [two] /\ m_who s 0 = [0; 1] /\ q_src (m_cl s 0) = [(0, Some (0, 0))] /\ q_src (m_cl s 1) = [(0, Some (0, 1))] /\
  map r_for (u_rd two) = [0; 1] /\ s_wire (q_n (m_cl s 0)) = wdown ++ whello /\ s_wire (q_n (m_cl s 1)) = wdown ++ whello.
Proof.
  destruct (serve [] uc0 false (or_introl eq_refl) (fun n x => PConnect cdw whost n [] [] 0 x)) as (n1 & G1 & W1).
  destruct (psteps_pool cdw whost m0 0 _ (MR0 _ _) (fun _ _ => eq_refl) G1) as (a & Ra & Ea & Oa & Wa).
  assert (Ca : m_cs a = [wconn]) by exact (f_equal p_cs Ea). assert (Ta : q_tx (m_cl a 0) = None) by exact (f_equal p_tx Ea).
  destruct (serve [wconn] wconn true (or_intror eq_refl) (fun n x => PReuse cdw whost n [wconn] [] 0 x 0 wconn eq_refl eq_refl eq_refl)) as (n2 & G2 & W2).
  assert (E1 : as_one a 1 = P s0 [wconn] None []) by (unfold as_one; rewrite (Oa 1 ltac:(discriminate)), Ca; reflexivity). rewrite <- E1 in G2.
  assert (Na : forall k', k' <> 1 -> q_tx (m_cl a k') = None) by (intros [|k'] N; [exact Ta|rewrite Oa by discriminate; reflexivity]).
  destruct (psteps_pool cdw whost a 1 _ Ra Na G2) as (z & Rz & Ez & Oz & Wz). exists z.
  assert (Cz : m_cs z = [two]) by exact (f_equal p_cs Ez). split; [exact Rz|]. split; [exact Cz|]. split.
  { destruct (Wa 0) as (l1 & Q1). destruct (Wz 0) as (l2 & Q2). pose proof (po_who _ _ _ (pool_all _ _ _ Ra) 0) as L1. pose proof (po_who _ _ _ (pool_all _ _ _ Rz) 0) as L2.
    rewrite Q1 in L1. rewrite Q2, Q1 in L2. rewrite Ca in L1. rewrite Cz in L2. unfold asked_on in L1, L2. cbn [nth_error] in L1, L2. rewrite !length_app, !repeat_length in *. change (List.length (u_att wconn)) with 1 in L1. change (List.length (u_att two)) with 2 in L2. cbn in L1, L2.
    assert (l1 = 1) as -> by lia. assert (l2 = 1) as -> by lia. rewrite Q2, Q1. reflexivity. }
  rewrite (Oz 0 ltac:(discriminate)). split; [exact (f_equal p_src Ea)|]. split; [exact (f_equal p_src Ez)|]. split; [reflexivity|]. split; [rewrite <- W1; exact (f_equal (fun p => s_wire (p_n p)) Ea)|rewrite <- W2; exact (f_equal (fun p => s_wire (p_n p)) Ez)].
Qed.
