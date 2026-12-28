(** A computed run of the two programs with the dynamic table, in which a
    response overtakes the insertions that it refers to. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes HFUri HFH3Session HFQpackAudit RefH3 RefH3Mind RefH3App RefH3Run RefH3Safe RefH3Fault RefH3Origin RefH3Pair RefH3Closed RefH3Side RefH3Wide RefH3Through RefH3Dynamic RefH3Twin RefH3Finish RefH3Ex.
From FvHttp Require RefH3Lone RefH3Tried.
Import ListNotations String.StringSyntax.

Fixpoint deep_walk (ms : list (bool * move3)) (x : history * dyn3 * dyn3) : option (history * dyn3 * dyn3) :=
  match ms with
  | [] => Some x
  | (who,m) :: ms => let '(t,c,s) := x in
      match event_of (of3 (negb who) t) (of3 who t) m with
      | None => None
      | Some e => deep_walk ms (if who then (t ++ [(true,(e,snd (dyn3_did s e)))],c,fst (dyn3_did s e)) else (t ++ [(false,(e,snd (dyn3_did c e)))],fst (dyn3_did c e),s)) end end.
Lemma carried_order cuts p q e a : in_order p q -> idle3 e \/ carries cuts p q e -> in_order p (q ++ [(e,a)]).
Proof.
  intros F B id. rewrite events3_snoc, heard_snoc. destruct (F id) as (z & Z). assert (Calm : heard1 id e = [] -> exists z0, (heard (events3 q) id ++ heard1 id e) ++ z0 = sent (acts3 p) id) by (intros ->; rewrite app_nil_r; eauto).
  destruct B as [[->|(j & ->)]|B]; [now apply Calm..|]. destruct B as [|d z' _ _ _ E _ _| | |]; try now apply Calm. cbn [heard1]. destruct (Nat.eqb_spec (r3_sid d) id) as [<-|_]; [exists z'; now rewrite <- app_assoc|rewrite app_nil_r; eauto].
Qed.
Lemma written_order p q e a : in_order p q -> in_order (p ++ [(e,a)]) q.
Proof. intros F id. rewrite acts3_snoc, sent_app. destruct (F id) as (z & Z). exists (z ++ sent a id). now rewrite app_assoc, Z. Qed.
Lemma deep_order cuts c0 s0 t c s : deep3 cuts c0 s0 t c s -> (forall who, in_order (of3 (negb who) t) (of3 who t)) /\ forall who x, In (H3Begin x) (events3 (of3 who t)) -> x = alpn_h3.
Proof.
  assert (Bg : forall p q e x, idle3 e \/ carries cuts p q e -> e = H3Begin x -> x = alpn_h3) by (intros p q e x B ->; destruct B as [[X|(j & X)]|X]; try discriminate; now inversion X).
  assert (Old : forall t who, (forall w x, In (H3Begin x) (events3 (of3 w t)) -> x = alpn_h3) -> forall e a x, (e = H3Begin x -> x = alpn_h3) -> In (H3Begin x) (events3 (of3 who t ++ [(e,a)])) -> x = alpn_h3).
  { intros t0 who G e a x N I. rewrite events3_snoc in I. apply in_app_or in I as [I|[I|[]]]; [exact (G _ _ I)|exact (N I)]. }
  induction 1 as [|t c s e _ [F G] B|t c s e _ [F G] B].
  - split; [intros [|] id; now exists []|intros [|] x []].
  - pose proof (F true) as F1. pose proof (F false) as F2. cbn [negb] in F1, F2. split.
    + intros [|]; rewrite !of3_snoc; cbn [negb Bool.eqb]; rewrite app_nil_r; [now apply written_order|now eapply carried_order; eauto].
    + intros [|] x; rewrite of3_snoc; cbn [Bool.eqb]; rewrite ?app_nil_r; [apply G|apply Old; [exact G|exact (Bg _ _ _ _ B)]].
  - pose proof (F true) as F1. pose proof (F false) as F2. cbn [negb] in F1, F2. split.
    + intros [|]; rewrite !of3_snoc; cbn [negb Bool.eqb]; rewrite app_nil_r; [now eapply carried_order; eauto|now apply written_order].
    + intros [|] x; rewrite of3_snoc; cbn [Bool.eqb]; rewrite ?app_nil_r; [apply Old; [exact G|exact (Bg _ _ _ _ B)]|apply G].
Qed.
Theorem walk_deep c0 s0 ms : forall t c s t' c' s', deep3 false c0 s0 t c s -> deep_walk ms (t,c,s) = Some (t',c',s') -> deep3 false c0 s0 t' c' s'.
Proof.
  induction ms as [|[who m] ms IH]; intros t c s t' c' s' D E; cbn [deep_walk] in E; [injection E as <- <- <-; exact D|]. destruct (event_of _ _ m) as [e|] eqn:V; [|discriminate].
  destruct (deep_order _ _ _ _ _ _ D) as [F Bg]. pose proof (event_right _ _ _ _ (F who) (Bg who) V) as X. destruct who; (eapply IH; [|exact E]); now constructor.
Qed.
(** Two requests. The server has the SETTINGS of the client before it
    answers, so its answers refer to a line that it puts into the table;
    both answers come before the encoder stream. Two sections wait, and
    the client has given no outcome. Then the insertion comes, and both
    are read at once, reported, and the client is through. *)
Definition two : list job3 := repeat (B "GET",B "/",[]) 2.
Definition ahead : list (bool * move3) := [(false,Begins);(true,Begins);(true,Take 2 100);(true,Take 0 200);(true,Take 4 200);(false,Take 3 100);(false,Take 4 200);(false,Take 0 200)].
Definition late := [(false,Take 11 200);(true,Take 6 200);(true,Over);(false,Over)].
Theorem overtaken : exists c0 t c s t' c' s', conn3_client name two = Some c0 /\ let cd := dyn3_open c0 4096 4 in let sd := dyn3_open (conn3_server name) 4096 4 in
  deep3 false cd sd t c s /\ length (HFQpackDecode.pending (m_dec (y_in c))) = 2 /\ c_got (y_base c) = [] /\ finned (events3 (of3 false t)) 0 /\ finned (events3 (of3 false t)) 4 /\
  deep3 false cd sd t' c' s' /\ (exists u, t' = t ++ u) /\ c_life (y_base c') = Finished3 /\ c_life (y_base s') = Finished3 /\
  In (H3Give [(0,Answered3 200 (B "REF"));(4,Answered3 200 (B "REF"))]) (acts3 (of3 false t')).
Proof.
  destruct (conn3_client name two) as [c0|] eqn:O; [|lazy in O; discriminate].
  destruct (deep_walk ahead ([],dyn3_open c0 4096 4,dyn3_open (conn3_server name) 4096 4)) as [[[t c] s]|] eqn:E; [|lazy in O; injection O as <-; lazy in E; discriminate].
  destruct (deep_walk late (t,c,s)) as [[[t' c'] s']|] eqn:E'; [|lazy in O; injection O as <-; lazy in E; injection E as <- <- <-; lazy in E'; discriminate].
  exists c0,t,c,s,t',c',s'. cbv zeta. split; [reflexivity|].
  assert (D : deep3 false (dyn3_open c0 4096 4) (dyn3_open (conn3_server name) 4096 4) t c s) by exact (walk_deep _ _ _ _ _ _ _ _ _ (D_open false _ _) E).
  pose proof (walk_deep _ _ _ _ _ _ _ _ _ D E') as D'. split; [exact D|]. lazy in O. injection O as <-. lazy in E. injection E as <- <- <-. split; [lazy; reflexivity|]. split; [lazy; reflexivity|].
  split; [apply finnedb_ok; lazy; reflexivity|]. split; [apply finnedb_ok; lazy; reflexivity|]. split; [exact D'|]. lazy in E'. injection E' as <- <- <-.
  split; [eexists; cbn [app]; reflexivity|]. split; [lazy; reflexivity|]. split; [lazy; reflexivity|]. lazy. tauto.
Qed.

(** ** A peer that is none of these programs *)
Fixpoint alone (y : dyn3) (T : trace3) (es : list event3) : dyn3 * trace3 :=
  match es with [] => (y,T) | e :: es => alone (fst (dyn3_did y e)) (T ++ [(e,snd (dyn3_did y e))]) es end.
Lemma alone_lone y0 es : forall T y, RefH3Lone.lone y0 T y -> let '(y',T') := alone y T es in RefH3Lone.lone y0 T' y'.
Proof. induction es as [|e es IH]; intros T y L; cbn [alone]; [exact L|]. apply IH. now constructor. Qed.
(** Its encoder stream asks for a line that is not in the table: the
    server gives up at that event, for that reason. *)
Definition no_such_line : list event3 := [H3Begin alpn_h3;H3Came (mkDelivery 2 [x00;x04;x00] false);H3Came (mkDelivery 6 [x02;x00] false);H3Leave].
Theorem refused_line : exists T y, RefH3Lone.lone (dyn3_open (conn3_server name) 4096 4) T y /\ events3 T = no_such_line /\ c_life (y_base y) = Failed3 BadInstruction /\ RefH3Tried.modest (y_in y) /\
  In (H3Close 513) (acts3 T).
Proof.
  pose proof (alone_lone (dyn3_open (conn3_server name) 4096 4) no_such_line [] _ (RefH3Lone.LN_open _)) as L. destruct (alone _ _ _) as [y T] eqn:E. lazy in E. injection E as <- <-. do 2 eexists.
  split; [exact L|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros id l; discriminate|]. lazy. tauto.
Qed.
