(** How the client and the origin server of this repository come to rest.

    [toll] is what is still to be said and heard: it goes down with every
    frame that either program says or hears. And when neither has anything
    to say and nothing is on the way, the client is through with all its
    jobs ([at_rest]). So the windows never leave the two waiting for each
    other: a window that is used up is refilled by frames that are due or
    on the way ([window_law]). *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Notes RefH2Way RefH2Duo.
From FvHttp Require HFH2ControlSync HFH2DebtHistory HFHpack HFH2Compression RefH2.
Import ListNotations.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).

(** ** What is still to be said and heard *)
Definition unsaid (a : bytes) (es : list HFH2Frames.event) := match es with [] => S (length a) | _ => length a - length (body es) end.
Definition total {A} (f : A -> nat) (l : list A) := fold_right (fun x n => f x + n) 0 l.
Definition asks_left jobs w := total (fun ij => unsaid (content_of (snd ij)) (request_of Client (fst ij) (w_seen w))) (asks jobs).
Definition replies_left jobs w := total (fun ij => unsaid (rsp_body (reply_to (snd ij))) (reply_of Server (fst ij) (w_seen w))) (asks jobs).
Definition weight x := match x with Hello => 3 | Got | Give _ _ | Bye _ _ => 1 | Top _ _ _ | Bulk _ _ _ => 5 end.
Definition toll jobs wc ws P Q := 6 * (asks_left jobs wc + replies_left jobs ws) + total weight P + total weight Q + 2 * (length (w_due wc) + length (w_due ws)).
Lemma total_app {A} (f : A -> nat) a b : total f (a ++ b) = total f a + total f b.
Proof. induction a as [|x a IH]; cbn [Datatypes.app total fold_right]; [reflexivity|]. fold (total f (a ++ b)). fold (total f a). rewrite IH. lia. Qed.
Lemma total_same {A} (f g : A -> nat) l : (forall x, In x l -> f x = g x) -> total f l = total g l.
Proof. induction l as [|x l IH]; intros H; cbn; [reflexivity|]. rewrite (H x (or_introl eq_refl)). f_equal. apply IH. intros y Y. apply H. now right. Qed.
Lemma total_less {A} (f g : A -> nat) l x : In x l -> g x < f x -> (forall y, In y l -> g y <= f y) -> total g l < total f l.
Proof.
  intros I L. revert I. induction l as [|y l IH]; intros I H; [destruct I|]. cbn. pose proof (H y (or_introl eq_refl)) as Hy.
  assert (M : forall k, (forall z, In z k -> g z <= f z) -> total g k <= total f k) by (induction k as [|z k IHk]; intros K; cbn; [lia|]; pose proof (K z (or_introl eq_refl)); assert (total g k <= total f k) by (apply IHk; intros u U; apply K; now right); unfold total in *; lia).
  destruct I as [->|I].
  - pose proof (M l (fun z Z0 => H z (or_intror Z0))). unfold total in *. lia.
  - assert (total g l < total f l) by (apply IH; [exact I|]; intros z Z0; apply H; now right). unfold total in *. lia.
Qed.
Lemma unit_less h a es e : Script h a (es ++ [e]) -> (forall f d, e = Chunk f d -> d <> []) -> unsaid a (es ++ [e]) < unsaid a es.
Proof.
  intros S N. apply script_next in S as [(-> & f & -> & _)|((cs & X) & (cs' & m & Y & A & _) & f & d & -> & F1 & F2)].
  - cbn. lia.
  - assert (Nd := N _ _ eq_refl). assert (L : length (body (es ++ [Chunk f d])) <= length a).
    { destruct f; [destruct (F1 eq_refl) as [_ F]; rewrite (proj2 (full_says _ _ _ F)); lia|]. destruct (F2 eq_refl) as (c2 & m2 & Y2 & A2 & _). rewrite Y2, A2. change (body (Head false h :: map (Chunk false) c2)) with (body (map (Chunk false) c2)). rewrite body_chunks, length_app. lia. }
    assert (E : body (es ++ [Chunk f d]) = body es ++ d) by (rewrite body_app; cbn; now rewrite app_nil_r). rewrite E, length_app in L.
    assert (W : forall x, x <> [] -> unsaid a x = length a - length (body x)) by (intros [|u x] W; [now destruct W|reflexivity]).
    assert (Nd' : 0 < length d) by (destruct d; [now destruct Nd|cbn; lia]). rewrite !W, E, length_app by (try (rewrite X; discriminate); destruct es; discriminate). lia.
Qed.
Lemma part_less (f : list observation -> nat -> list HFH2Frames.event) (h : job -> list field) (a : job -> bytes) jobs os os' i e :
  (exists j, In (i,j) (asks jobs)) -> (forall k, f os' k = f os k ++ if k =? i then [e] else []) -> (forall i j, In (i,j) (asks jobs) -> Script (h j) (a j) (f os' i)) -> (forall g d, e = Chunk g d -> d <> []) ->
  total (fun ij => unsaid (a (snd ij)) (f os' (fst ij))) (asks jobs) < total (fun ij => unsaid (a (snd ij)) (f os (fst ij))) (asks jobs).
Proof.
  intros (j & I) G S N. assert (K : forall k l, In (k,l) (asks jobs) -> k = i -> unsaid (a l) (f os' k) < unsaid (a l) (f os k)).
  { intros k l Ik ->. specialize (S _ _ Ik). rewrite G, Nat.eqb_refl in S |- *. eapply unit_less; eauto. }
  apply (total_less _ _ _ (i,j) I); [now apply K|]. intros [k l] Ik. cbn [fst snd]. destruct (Nat.eq_dec k i) as [E|E]; [specialize (K _ _ Ik E); lia|].
  rewrite G, (proj2 (Nat.eqb_neq _ _) E), app_nil_r. lia.
Qed.
Lemma heard_less who x w w' : effect who Remote x w w' -> w_due w = [] -> 2 * length (w_due w') < weight x.
Proof. intros [_ _ _ _ Du _ _ _] E. rewrite E in Du. destruct x as [| |i n|i f pl|i f d|l n]; rewrite Du; cbn; try lia. destruct f; cbn; lia. Qed.
Lemma reply_scripts jobs wc ws P Q i j : Duo jobs wc ws P Q -> In (i,j) (asks jobs) -> Script (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Server i (w_seen ws)).
Proof.
  intros D I. destruct (reply_of Server i (w_seen ws)) eqn:R; [now left|]. rewrite <- R. destruct (du_reply _ _ _ _ _ D i) as (k & Ik & _ & S); [now rewrite R|]. now rewrite (numbered_one _ _ _ _ _ I Ik).
Qed.

Theorem toll_client_hears jobs wc wc' ws y P Q : effect Client Remote y wc wc' -> w_due wc = [] -> toll jobs wc' ws P Q < toll jobs wc ws P (y :: Q).
Proof.
  intros E Du. pose proof (heard_less _ _ _ _ E Du) as H. unfold toll. assert (A : asks_left jobs wc' = asks_left jobs wc) by (unfold asks_left, request_of; cbn [asking]; destruct E as [_ (_ & O) _ _ _ _ _ _]; cbn [flip] in O; now rewrite O).
  rewrite A, Du. cbn [total fold_right length]. unfold total in *. lia.
Qed.
Theorem toll_server_hears jobs wc ws ws' x P Q : effect Server Remote x ws ws' -> w_due ws = [] -> toll jobs wc ws' P Q < toll jobs wc ws (x :: P) Q.
Proof.
  intros E Du. pose proof (heard_less _ _ _ _ E Du) as H. unfold toll. assert (A : replies_left jobs ws' = replies_left jobs ws) by (unfold replies_left, reply_of; cbn [replying]; destruct E as [_ (_ & O) _ _ _ _ _ _]; cbn [flip] in O; now rewrite O).
  rewrite A, Du. cbn [total fold_right length]. unfold total in *. lia.
Qed.
Theorem toll_client_says jobs wc wc' ws x P Q : effect Client Local x wc wc' -> spoken x -> fine x -> Duo jobs wc' ws (P ++ [x]) Q -> toll jobs wc' ws (P ++ [x]) Q < toll jobs wc ws P Q.
Proof.
  intros E [NH NB] Fx D. unfold toll. rewrite total_app. cbn [total fold_right]. pose proof (units _ _ _ _ _ E) as U. pose proof (ef_due _ _ _ _ _ E) as Du.
  assert (K : forall i e u, half Local (w_seen wc') = half Local (w_seen wc) ++ [(i,u)] -> event_of u = [e] -> (forall g d, e = Chunk g d -> d <> []) -> asks_left jobs wc' < asks_left jobs wc).
  { intros i e u H Ee N. apply (part_less (fun os i => request_of Client i os) ask_fields content_of jobs (w_seen wc) (w_seen wc') i e); [|intros k; unfold request_of; cbn [asking]; now rewrite H, project_app, project_one, Ee|exact (du_ask _ _ _ _ _ D)|exact N].
    apply (cs_mine _ _ (we_shape _ _ _ (du_client _ _ _ _ _ D)) i u). rewrite H. apply in_or_app. right. now left. }
  destruct x as [| |i n|i f pl|i f d|l n]; [now destruct NH| | | | |now destruct (NB l n)]; cbn [weight half] in *.
  - destruct Du as [k ->]. assert (asks_left jobs wc' = asks_left jobs wc) as -> by (unfold asks_left, request_of; cbn [asking]; now rewrite U). cbn [length]. lia.
  - rewrite Du. assert (asks_left jobs wc' = asks_left jobs wc) as -> by (unfold asks_left, request_of; cbn [asking]; now rewrite U). cbn [length]. lia.
  - destruct U as (fs & c & _ & U). specialize (K i _ _ U eq_refl ltac:(discriminate)). rewrite Du. lia.
  - specialize (K i _ _ U eq_refl ltac:(intros g d' [= _ <-]; apply Fx)). rewrite Du. lia.
Qed.
Theorem toll_server_says jobs wc ws ws' x P Q : effect Server Local x ws ws' -> spoken x -> fine x -> Duo jobs wc ws' P (Q ++ [x]) -> toll jobs wc ws' P (Q ++ [x]) < toll jobs wc ws P Q.
Proof.
  intros E [NH NB] Fx D. unfold toll. rewrite total_app. cbn [total fold_right]. pose proof (units _ _ _ _ _ E) as U. pose proof (ef_due _ _ _ _ _ E) as Du.
  assert (K : forall i e u, half Local (w_seen ws') = half Local (w_seen ws) ++ [(i,u)] -> event_of u = [e] -> (forall g d, e = Chunk g d -> d <> []) -> replies_left jobs ws' < replies_left jobs ws).
  { intros i e u H Ee N. assert (G : forall k, reply_of Server k (w_seen ws') = reply_of Server k (w_seen ws) ++ if k =? i then [e] else []) by (intros k; unfold reply_of; cbn [replying]; now rewrite H, project_app, project_one, Ee).
    apply (part_less (fun os i => reply_of Server i os) (fun j => section_of (reply_to j)) (fun j => rsp_body (reply_to j)) jobs (w_seen ws) (w_seen ws') i e); [|exact G|intros k l; exact (reply_scripts _ _ _ _ _ _ _ D)|exact N].
    destruct (du_reply _ _ _ _ _ D i) as (j & I & _); [rewrite G, Nat.eqb_refl; destruct (reply_of _ _ _); discriminate|eauto]. }
  destruct x as [| |i n|i f pl|i f d|l n]; [now destruct NH| | | | |now destruct (NB l n)]; cbn [weight half] in *.
  - destruct Du as [k ->]. assert (replies_left jobs ws' = replies_left jobs ws) as -> by (unfold replies_left, reply_of; cbn [replying]; now rewrite U). cbn [length]. lia.
  - rewrite Du. assert (replies_left jobs ws' = replies_left jobs ws) as -> by (unfold replies_left, reply_of; cbn [replying]; now rewrite U). cbn [length]. lia.
  - destruct U as (fs & c & _ & U). specialize (K i _ _ U eq_refl ltac:(discriminate)). rewrite Du. lia.
  - specialize (K i _ _ U eq_refl ltac:(intros g d' [= _ <-]; apply Fx)). rewrite Du. lia.
Qed.
Lemma toll_bye jobs wc ws P Q : toll jobs wc ws (P ++ [Bye 0 0]) Q = S (toll jobs wc ws P Q).
Proof. unfold toll. rewrite total_app. cbn. lia. Qed.

(** ** Windows *)
(** What a side may still send, what is on the way, what the other has to
    give back and what it has given back make up the first window: on the
    connection ([j = 0]) and on every stream that is not yet done. *)
Theorem window_law jobs wc ws P Q j : Duo jobs wc ws P Q ->
  (j = 0 \/ In j (D.sending (w_flow wc)) -> (win (w_flow wc) j + sum (loaded j) P + sum (owing j) (w_due ws) + sum (granted j) Q = 65535)%Z) /\
  (j = 0 \/ In j (D.sending (w_flow ws)) -> (win (w_flow ws) j + sum (loaded j) Q + sum (owing j) (w_due wc) + sum (granted j) P = 65535)%Z).
Proof. intros D. split; intros J; [exact (wy_windows _ _ _ _ _ (du_up _ _ _ _ _ D) j J)|exact (wy_windows _ _ _ _ _ (du_down _ _ _ _ _ D) j J)]. Qed.
Lemma open_room who a b i : Way who a b [] [] -> w_due b = [] -> i <> 0 -> In i (D.sending (w_flow a)) -> D.mark (w_flow a) i = false /\ room a i <> 0.
Proof.
  intros W Du N I. pose proof (wy_windows _ _ _ _ _ W 0 (or_introl eq_refl)) as W0. pose proof (wy_windows _ _ _ _ _ W i (or_intror I)) as Wi. rewrite Du, !sum_nil in *. destruct (wy_even _ _ _ _ _ W) as (_ & _ & E). split; [apply E|].
  unfold win in *. cbn [Nat.eqb] in W0. rewrite (proj2 (Nat.eqb_neq _ _) N) in Wi. unfold room. rewrite !Z.add_0_r in *. unfold F.total, F.credit in *. rewrite W0, Wi. discriminate.
Qed.
Lemma chunk_some w i rest : D.mark (w_flow w) i = false -> room w i <> 0 -> chunk w i rest <> None.
Proof. intros M R. unfold chunk. rewrite M, (proj2 (Nat.eqb_neq _ _) R). discriminate. Qed.
Lemma first_none {A} (f : A -> option out) l : first_of f l = None -> forall x, In x l -> f x = None.
Proof. induction l as [|y l IH]; intros H x I; [destruct I|]. cbn in H. destruct (f y) eqn:E; [discriminate|]. destruct I as [<-|I]; auto. Qed.
Lemma none_due who jobs w : next_out who jobs w = None -> w_due w = [] /\ match who with Server => first_of (server_piece w) (rev (seen (streams_of w))) | Client => first_of (client_piece w) (asks jobs) end = None.
Proof. unfold next_out. destruct (w_due w); [|discriminate]. auto. Qed.
Lemma live_views w i : Plain w -> view (streams_of w) i <> Idle -> ended (project i (half Local (w_seen w))) = false -> live_out (view (streams_of w) i).
Proof. intros Pl N E. rewrite (pl_view _ Pl) in *. unfold live_out, st_of in *. rewrite E in *. destruct (project _ _), (project _ _); [now destruct N|..]; destruct (ended _); auto. Qed.

(** ** At rest *)
Theorem at_rest jobs wc ws : Duo jobs wc ws [] [] -> next_out Client jobs wc = None -> next_out Server [] ws = None ->
  forall i j, In (i,j) (asks jobs) -> view (streams_of wc) i = HFH2Push.Closed /\ full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) /\ full (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Client i (w_seen wc)).
Proof.
  intros D Nc Ns i j I. apply none_due in Nc as [Dc Nc]. apply none_due in Ns as [Ds Ns]. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V.
  pose proof (first_none _ _ Nc _ I) as Pc. destruct (ask_job _ _ _ _ _ _ _ D I) as (J & St & _). pose proof (du_plain_c _ _ _ _ _ D) as Lc. pose proof (du_plain_s _ _ _ _ _ D) as Ls.
  assert (Ro : received (w_snap wc) = None) by exact (du_open _ _ _ _ _ D).
  assert (Ow : disowned wc i = false) by (unfold disowned; rewrite Ro; cbn [limit_of]; destruct St; apply negb_false_iff, Z.leb_le; lia).
  assert (Mo : may_open wc = true).
  { unfold may_open. rewrite Ro. pose proof (wy_hello _ _ _ _ _ V) as H. destruct (C.received (w_ctl wc)); [|destruct H as (_ & ? & X & _); discriminate X]. destruct H as [_ ->]. destruct (terms_ok Server) as (_ & _ & -> & _). reflexivity. }
  assert (Same : request_of Server i (w_seen ws) = request_of Client i (w_seen wc) /\ reply_of Client i (w_seen wc) = reply_of Server i (w_seen ws)).
  { unfold request_of, reply_of. cbn [asking replying]. destruct (wy_read _ _ _ _ _ U) as (e1 & R1 & S1). destruct (wy_read _ _ _ _ _ V) as (e2 & R2 & S2). injection R1 as _ <-. injection R2 as _ <-. now rewrite S1, S2, !app_nil_r. }
  destruct Same as [Sq Sp].
  assert (Vc : view (streams_of wc) i <> Idle).
  { intros X. unfold client_piece in Pc. destruct j as [[[m a] p] b]. rewrite X, Mo in Pc. discriminate. }
  assert (Eq : ended (request_of Client i (w_seen wc)) = true).
  { destruct (ended (request_of Client i (w_seen wc))) eqn:E; [reflexivity|]. exfalso. pose proof (live_views _ _ Lc Vc E) as L. pose proof (we_sends _ _ _ (du_client _ _ _ _ _ D) _ L) as Sn.
    destruct (open_room _ _ _ i U Ds ltac:(destruct St; lia) Sn) as [Mk Rm]. unfold client_piece in Pc. destruct j as [[[m a] p] b]. rewrite Ow in Pc. destruct L as [L|L]; rewrite L in Pc; now apply chunk_some in Pc. }
  assert (Fq : full (ask_fields j) (content_of j) (request_of Client i (w_seen wc))).
  { destruct (du_ask _ _ _ _ _ D _ _ I) as [X|[X|X]]; [rewrite X in Eq; discriminate|rewrite (begun_open _ _ _ X) in Eq; discriminate|exact X]. }
  assert (Nq : request_of Server i (w_seen ws) <> []) by (rewrite Sq; intros X; rewrite X in Eq; discriminate).
  assert (Vs : view (streams_of ws) i <> Idle) by (rewrite (pl_view _ Ls), st_idle; intros [_ X]; contradiction).
  assert (Ep : ended (reply_of Server i (w_seen ws)) = true).
  { destruct (ended (reply_of Server i (w_seen ws))) eqn:E; [reflexivity|]. exfalso. pose proof (live_views _ _ Ls Vs E) as L. pose proof (we_sends _ _ _ (du_server _ _ _ _ _ D) _ L) as Sn.
    destruct (open_room _ _ _ i V Dc ltac:(destruct St; lia) Sn) as [Mk Rm].
    assert (Hv : view (streams_of ws) i = HalfRemote).
    { destruct L as [L|L]; [|exact L]. rewrite (pl_view _ Ls) in L. change (project i (half Remote (w_seen ws))) with (request_of Server i (w_seen ws)) in L. rewrite Sq in L. destruct (request_of Client i (w_seen wc)); [discriminate|]. unfold st_of in L. rewrite Eq in L. destruct (project _ _); [discriminate|]. match type of L with (if ?b then _ else _) = _ => destruct b end; discriminate L. }
    assert (Is : In i (rev (seen (streams_of ws)))) by (apply in_rev; rewrite rev_involutive; apply (we_seen _ _ _ (du_server _ _ _ _ _ D)); rewrite Hv; discriminate).
    pose proof (first_none _ _ Ns _ Is) as Ps. unfold server_piece in Ps. rewrite Hv in Ps. unfold answer_piece in Ps. destruct (skim _); [discriminate|]. now apply chunk_some in Ps. }
  assert (Fp : full (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Server i (w_seen ws))).
  { destruct (reply_scripts _ _ _ _ _ _ _ D I) as [X|[X|X]]; [rewrite X in Ep; discriminate|rewrite (begun_open _ _ _ X) in Ep; discriminate|exact X]. }
  rewrite Sp. split; [|auto]. rewrite (pl_view _ Lc). change (project i (half Local (w_seen wc))) with (request_of Client i (w_seen wc)). change (project i (half Remote (w_seen wc))) with (reply_of Client i (w_seen wc)). rewrite Sp.
  unfold st_of. rewrite Eq, Ep. destruct (request_of Client i (w_seen wc)); [destruct (Nq Sq)|reflexivity].
Qed.
Corollary rest_through jobs wc ws : Duo jobs wc ws [] [] -> next_out Client jobs wc = None -> next_out Server [] ws = None -> through Client jobs wc = true.
Proof. intros D A B. apply forallb_forall. intros [i j] I. unfold over_with, shut. cbn [fst]. now rewrite (proj1 (at_rest _ _ _ D A B _ _ I)). Qed.
