(** The HTTP/2 client and the origin server of this repository together,
    frame by frame.

    [Duo jobs wc ws P Q]: the client's watch, the server's, the frames of
    the client that the server has not heard, and those of the server that
    the client has not heard. It is kept by every frame that either says
    ([client_says], [server_says]) and by every frame that either hears;
    and what the other has said is always taken ([server_hears],
    [client_hears]): neither audit ever refuses the other program. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2ControlSettings HFH2State HFH2EnvelopeSignals HFH2AuditSession
  RefH2Message RefH2Watch RefH2Wire RefH2App RefH2Run RefH2Safe RefH2Notes RefH2Way.
From FvHttp Require HFH2ControlSync HFH2DebtHistory HFHpack HFH2Compression RefH2 SenderRules RefEntries.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Messages, by their units *)
Definition ended (es : list HFH2Frames.event) := existsb (fun e => match e with Head f _ | Chunk f _ => f end) es.
(** The whole message, in which no DATA frame is empty. *)
Definition full (head : list field) (all : bytes) es := all = [] /\ es = [Head true head] \/ exists cs d, es = Head false head :: map (Chunk false) cs ++ [Chunk true d] /\ all = List.concat cs ++ d /\ d <> [].
Definition Script head all es := es = [] \/ begun head all es \/ full head all es.
Lemma full_whole h a es : full h a es -> whole h a es.
Proof. intros [X|(cs & d & A & B & _)]; [now left|right; eauto]. Qed.
Lemma ended_app a b : ended (a ++ b) = ended a || ended b.
Proof. apply existsb_app. Qed.
Lemma ended_chunks cs : ended (map (Chunk false) cs) = false.
Proof. induction cs as [|c cs IH]; [reflexivity|exact IH]. Qed.
Lemma full_ended h a es : full h a es -> ended es = true.
Proof. intros [[_ ->]|(cs & d & -> & _ & _)]; [reflexivity|]. cbn [ended existsb orb]. fold (ended (map (Chunk false) cs ++ [Chunk true d])). rewrite ended_app. apply orb_true_r. Qed.
Lemma begun_open h a es : begun h a es -> ended es = false.
Proof. intros (cs & m & -> & _). apply ended_chunks. Qed.
Lemma script_ended h a es : Script h a es -> ended es = true -> full h a es.
Proof. intros [->|[B|W]] E; [discriminate|rewrite (begun_open _ _ _ B) in E; discriminate|exact W]. Qed.
Lemma chunks_split cs : forall x e y, map (Chunk false) cs = x ++ e :: y -> exists c1 d c2, x = map (Chunk false) c1 /\ e = Chunk false d /\ cs = c1 ++ d :: c2.
Proof.
  induction cs as [|c cs IH]; intros x e y E; [destruct x; discriminate|]. destruct x as [|a x]; cbn [map Datatypes.app] in E.
  - injection E as <- _. exists [],c,cs. auto.
  - injection E as <- E. destruct (IH _ _ _ E) as (c1 & d & c2 & -> & -> & ->). exists (c :: c1),d,c2. auto.
Qed.
(** One unit in the middle of a message. *)
Lemma script_next h a x e y : Script h a (x ++ e :: y) ->
  x = [] /\ (exists f, e = Head f h /\ (f = true -> y = [] /\ full h a [e]) /\ (f = false -> begun h a [e])) \/
  (exists cs, x = Head false h :: map (Chunk false) cs) /\ begun h a x /\ exists f d, e = Chunk f d /\ (f = true -> y = [] /\ full h a (x ++ [e])) /\ (f = false -> begun h a (x ++ [e])).
Proof.
  intros [E|[(cs & m & E & A & M)|[[A E]|(cs & d & E & A & M)]]].
  - destruct x; discriminate.
  - destruct x as [|b x]; cbn [Datatypes.app] in E.
    + injection E as -> ->. left. split; [reflexivity|]. exists false. split; [reflexivity|]. split; [discriminate|]. intros _. exists [],a. split; [reflexivity|]. split; [reflexivity|]. rewrite A. destruct (List.concat cs); [exact M|discriminate].
    + injection E as -> E. destruct (chunks_split _ _ _ _ (eq_sym E)) as (c1 & d & c2 & -> & -> & ->). right. split; [eauto|]. rewrite concat_app in A. cbn [List.concat] in A. split.
      * exists c1,(d ++ List.concat c2 ++ m). split; [reflexivity|]. split; [rewrite A, <- !app_assoc; reflexivity|]. destruct d; [destruct (List.concat c2); [exact M|discriminate]|discriminate].
      * exists false,d. split; [reflexivity|]. split; [discriminate|]. intros _. exists (c1 ++ [d]),(List.concat c2 ++ m). split; [now rewrite map_app|]. split; [rewrite concat_app; cbn [List.concat]; rewrite app_nil_r, A, <- !app_assoc; reflexivity|].
        destruct (List.concat c2); [exact M|discriminate].
  - destruct x as [|b x]; [|destruct x; discriminate]. injection E as -> ->. left. split; [reflexivity|]. exists true. split; [reflexivity|]. split; [|discriminate]. intros _. split; [reflexivity|]. left. auto.
  - destruct x as [|b x]; cbn [Datatypes.app] in E.
    + injection E as -> ->. left. split; [reflexivity|]. exists false. split; [reflexivity|]. split; [discriminate|]. intros _. exists [],a. split; [reflexivity|]. split; [reflexivity|]. rewrite A. destruct (List.concat cs); [exact M|discriminate].
    + injection E as -> E. destruct y as [|y0 y] using rev_ind; [|clear IHy].
      * apply app_inj_tail in E as [-> ->]. right. split; [eauto|]. split; [exists cs,d; auto|]. exists true,d. split; [reflexivity|]. split; [|discriminate]. intros _. split; [reflexivity|]. right. exists cs,d. auto.
      * rewrite app_comm_cons, app_assoc in E. apply app_inj_tail in E as [E _]. destruct (chunks_split _ _ _ _ (eq_sym E)) as (c1 & d1 & c2 & -> & -> & ->). rewrite concat_app in A. cbn [List.concat] in A. right. split; [eauto|]. split.
        -- exists c1,(d1 ++ List.concat c2 ++ d). split; [reflexivity|]. split; [rewrite A, <- !app_assoc; reflexivity|]. destruct d1; [destruct (List.concat c2); [exact M|discriminate]|discriminate].
        -- exists false,d1. split; [reflexivity|]. split; [discriminate|]. intros _. exists (c1 ++ [d1]),(List.concat c2 ++ d). split; [now rewrite map_app|]. split; [rewrite concat_app; cbn [List.concat]; rewrite app_nil_r, A, <- !app_assoc; reflexivity|].
           destruct (List.concat c2); [exact M|discriminate].
Qed.
Lemma script_prefix h a x y : Script h a (x ++ y) -> Script h a x.
Proof.
  intros S. destruct x as [|e x] using rev_ind; [now left|clear IHx]. rewrite <- app_assoc in S. apply script_next in S as [(-> & f & -> & A & B)|(_ & _ & f & d & -> & A & B)]; (destruct f; [right; right; apply A; reflexivity|right; left; apply B; reflexivity]).
Qed.
Lemma full_stops h a x y : full h a x -> Script h a (x ++ y) -> y = [].
Proof.
  intros F S. destruct x as [|e x _] using rev_ind; [destruct F as [[_ F]|(cs & d & F & _)]; discriminate|]. rewrite <- app_assoc in S. pose proof (full_ended _ _ _ F) as E. rewrite ended_app in E.
  apply script_next in S as [(-> & f & -> & A & B)|(_ & X & f & d & -> & A & B)]; cbn in E.
  - rewrite orb_false_r in E. subst f. now apply A.
  - rewrite (begun_open _ _ _ X) in E. cbn in E. rewrite orb_false_r in E. subst f. now apply A.
Qed.
(** The next piece of a message that has [a] left to say. *)
Lemma script_top h a : let e := Head (is_nil a) h in Script h a [e] /\ (is_nil a = true -> full h a [e]).
Proof. destruct a as [|c a]; cbn [is_nil]; split; [right; right; left; auto|left; auto|right; left; exists [],(c :: a); repeat split; discriminate|discriminate]. Qed.
Lemma script_chunk h a es n : begun h a es -> n <> 0 -> let rest := skipn (length (body es)) a in let e := Chunk (length rest <=? n) (firstn n rest) in
  Script h a (es ++ [e]) /\ firstn n rest <> [] /\ length (firstn n rest) <= n /\ rest <> [].
Proof.
  intros (cs & m & -> & -> & M) N rest. assert (R : rest = m).
  { unfold rest. change (body (Head false h :: map (Chunk false) cs)) with (body (map (Chunk false) cs)). rewrite body_chunks, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  rewrite R. cbv zeta. assert (Nf : firstn n m <> []) by (destruct n; [contradiction|destruct m; [contradiction|discriminate]]). split; [|split; [exact Nf|split; [rewrite length_firstn; lia|exact M]]].
  destruct (length m <=? n) eqn:L.
  - apply Nat.leb_le in L. rewrite firstn_all2 by exact L. right. right. right. exists cs,m. auto.
  - apply Nat.leb_gt in L. right. left. exists (cs ++ [firstn n m]),(skipn n m). split; [now rewrite map_app|]. split; [rewrite concat_app; cbn [List.concat]; rewrite app_nil_r, <- app_assoc, firstn_skipn; reflexivity|].
    intros X. apply (f_equal (@length _)) in X. rewrite length_skipn in X. cbn in X. lia.
Qed.
Lemma full_says h a es : full h a es -> head_fields es = h /\ body es = a.
Proof.
  intros [[-> ->]|(cs & d & -> & -> & _)]; [auto|]. split; [reflexivity|]. change (body (map (Chunk false) cs ++ [Chunk true d]) = List.concat cs ++ d). rewrite body_app, body_chunks. cbn. now rewrite app_nil_r.
Qed.
Lemma script_head h a es : Script h a es -> es <> [] -> head_fields es = h.
Proof. intros [->|[(cs & m & -> & _)|F]] N; [now destruct N|reflexivity|]. now apply full_says in F. Qed.

(** ** The state of a stream, by what was exchanged on it *)
Definition st_of (l r : list HFH2Frames.event) : state :=
  match l, r with [],[] => Idle | _,_ => match ended l, ended r with false,false => Open | true,false => HalfLocal | false,true => HalfRemote | true,true => HFH2Push.Closed end end.
Record Plain w : Prop := {
  pl_view : forall i, view (streams_of w) i = st_of (project i (half Local (w_seen w))) (project i (half Remote (w_seen w)));
  pl_seen : forall i, In i (seen (streams_of w)) -> view (streams_of w) i <> Idle;
  pl_used : forall i, In i (D.used (w_flow w)) -> view (streams_of w) i <> Idle }.
Lemma st_idle l r : st_of l r = Idle <-> l = [] /\ r = [].
Proof. destruct l, r; cbn [st_of]; split; try (intros [A B]; discriminate); auto; destruct (ended _), (ended _); discriminate. Qed.
Lemma units who d x w w' : effect who d x w w' -> match x with
  | Top i fin pl => exists fs c, HFHpack.decode lim (ctx d w) pl = Some (c,fs) /\ half d (w_seen w') = half d (w_seen w) ++ [(i,Fields (HFH2Frames.Headers fin) fs)]
  | Bulk i fin dt => half d (w_seen w') = half d (w_seen w) ++ [(i,Payload fin dt (length dt))]
  | _ => half d (w_seen w') = half d (w_seen w) end.
Proof.
  intros [(ev & R & S) _ _ _ _ _ _ _]. destruct x as [| |i n|i f pl|i f d'|l n]; cbn [replay] in R; try (injection R as _ <-; now rewrite app_nil_r in S).
  - destruct (HFHpack.decode _ _ _) as [[c fs]|]; [|discriminate]. injection R as _ <-. eauto.
  - injection R as _ <-. exact S.
Qed.
Lemma project_one i j e : project i [(j,e)] = if i =? j then event_of e else [].
Proof. unfold project. cbn [flat_map]. rewrite app_nil_r. unfold for_stream. cbn [fst snd]. destruct (i =? j); reflexivity. Qed.
Lemma project_app i a b : project i (a ++ b) = project i a ++ project i b.
Proof. apply flat_map_app. Qed.
Definition one d (l r : list HFH2Frames.event) := match d with Local => l | Remote => r end.
Lemma st_moves who d l r e op t : (op = Headers e \/ op = Data e) -> advance who (st_of l r) d op = Some t ->
  forall y, (y = match op with Headers _ => [Head e []] | _ => [Chunk e []] end) -> forall z, ended z = ended y -> z <> [] ->
  t = match d with Local => st_of (l ++ z) r | Remote => st_of l (r ++ z) end.
Proof.
  intros O A y Y z Z0 N. assert (E : ended z = e) by (rewrite Z0, Y; destruct O as [-> | ->]; cbn; apply orb_false_r). clear Y Z0.
  assert (Nl : forall l, l ++ z <> []) by (intros k X; apply app_eq_nil in X as [_ X]; contradiction).
  assert (S1 : forall l r, (l <> [] \/ r <> []) -> st_of l r = match ended l, ended r with false,false => Open | true,false => HalfLocal | false,true => HalfRemote | true,true => HFH2Push.Closed end).
  { intros [|] [|] [X|X]; try reflexivity; now destruct X. }
  assert (T : match d with Local => st_of (l ++ z) r | Remote => st_of l (r ++ z) end = match d with Local => match ended l || e, ended r with false,false => Open | true,false => HalfLocal | false,true => HalfRemote | true,true => HFH2Push.Closed end
      | Remote => match ended l, ended r || e with false,false => Open | true,false => HalfLocal | false,true => HalfRemote | true,true => HFH2Push.Closed end end).
  { destruct d; rewrite S1 by auto; now rewrite ended_app, E. }
  rewrite T. clear T. destruct l as [|a l], r as [|b r].
  - cbn [st_of] in A. destruct O as [-> | ->]; cbn [advance] in A; [|discriminate A]. destruct (initiator who d); [|discriminate A]. injection A as <-. destruct d, e; reflexivity.
  - rewrite S1 in A by (right; discriminate). revert A. generalize (ended (b :: r)). cbn [ended existsb]. intros q. destruct O as [-> | ->], d, q, e; cbn; intros A; try discriminate A; now injection A as <-.
  - rewrite S1 in A by (left; discriminate). revert A. generalize (ended (a :: l)). cbn [ended existsb]. intros q. destruct O as [-> | ->], d, q, e; cbn; intros A; try discriminate A; now injection A as <-.
  - rewrite S1 in A by (left; discriminate). revert A. generalize (ended (a :: l)) (ended (b :: r)). intros q q'. destruct O as [-> | ->], d, q, q', e; cbn; intros A; try discriminate A; now injection A as <-.
Qed.
Theorem plain_step who d x w w' : effect who d x w w' -> Plain w ->
  (forall i fin pl, x = Top i fin pl -> view (streams_of w) i = Idle -> forall j, j < i -> owner j = owner i -> view (streams_of w) j <> Idle) -> Plain w'.
Proof.
  intros E [V S U] G. pose proof (units _ _ _ _ _ E) as Un. pose proof E as [_ (_ & Ot) _ _ _ Fl B _].
  (* a message frame *)
  assert (M : forall i e op fin, op = Headers fin \/ op = Data fin -> message_op e = Some op -> event_of e <> [] -> ended (event_of e) = fin -> half d (w_seen w') = half d (w_seen w) ++ [(i,e)] ->
     moved who d i op w w' -> (view (streams_of w) i = Idle -> exists fin pl, x = Top i fin pl) -> Plain w').
  { intros i e op fin O Oe Ne Ee H (t & A & W & [R0 R1]) Tp. pose proof (never_idle _ _ _ _ _ _ Oe A) as Nt.
    assert (Vi : view (streams_of w') i = t) by (rewrite W; apply write_here).
    assert (Vj : forall j, j <> i -> view (streams_of w') j = view (streams_of w) j).
    { intros j N. rewrite W. destruct (write_view (streams_of w) i t j N) as [X|(X1 & _ & X2 & X3 & X4)]; [exact X|]. exfalso.
      assert (I : view (streams_of w) i = Idle) by (destruct (view (streams_of w) i); (reflexivity || discriminate X2)). destruct (Tp I) as (f & pl & ->). exact (G _ _ _ eq_refl I j X3 X4 X1). }
    assert (Pj : forall d' j, project j (half d' (w_seen w')) = project j (half d' (w_seen w)) ++ if same_way d' d && (j =? i) then event_of e else []).
    { intros d' j. destruct d, d'; cbn [same_way andb flip] in *; rewrite ?Ot, ?app_nil_r; try reflexivity; rewrite H, project_app, project_one; reflexivity. }
    assert (Kp : forall j, view (streams_of w) j <> Idle -> view (streams_of w') j <> Idle) by (intros j; destruct (Nat.eq_dec j i) as [->|N]; [now rewrite Vi|now rewrite Vj]).
    constructor.
    - intros j. rewrite !Pj. destruct (Nat.eqb_spec j i) as [->|N]; [|rewrite !andb_false_r, !app_nil_r, Vj by exact N; apply V]. rewrite Vi. rewrite V in A.
      rewrite (st_moves _ _ _ _ _ _ _ O A _ eq_refl (event_of e)); [|rewrite Ee; destruct O as [-> | ->]; cbn; now rewrite orb_false_r|exact Ne]. destruct d; cbn [same_way andb]; now rewrite ?app_nil_r.
    - intros j J. rewrite W, wrote_seen in J by exact Nt. destruct J as [J|[-> _]]; [auto|now rewrite Vi].
    - intros j J. rewrite (fw_used _ _ _ _ _ Fl) in J. destruct x as [| |k n|k f pl|k f d'|l n]; auto. destruct (fresh_top _ _); [|auto]. destruct J as [<-|J]; [|auto].
      destruct (Nat.eq_dec k i) as [->|N]; [now rewrite Vi|]. destruct Un as (fs & c & _ & Un). rewrite Un in H. apply app_inv_head in H. injection H as X _. contradiction. }
  (* the others *)
  assert (K : match x with Top _ _ _ | Bulk _ _ _ => False | _ => True end -> Plain w').
  { intros N. assert (Hd : forall d', half d' (w_seen w') = half d' (w_seen w)) by (intros d'; destruct x; try destruct N; destruct d, d'; cbn [flip] in Ot; assumption).
    assert (B' : (forall j, view (streams_of w') j = view (streams_of w) j) /\ seen (streams_of w') = seen (streams_of w)) by (destruct x; try destruct N; exact B). destruct B' as [B1 B2].
    constructor; intros i; rewrite B1, ?Hd, ?B2; auto. rewrite (fw_used _ _ _ _ _ Fl). destruct x; try destruct N; auto. }
  destruct x as [| |i n|i f pl|i f dt|l n]; try (apply K; exact I).
  - destruct Un as (fs & c & _ & Un). eapply (M i (Fields (HFH2Frames.Headers f) fs) (Headers f) f); eauto; [discriminate|cbn; apply orb_false_r].
  - eapply (M i (Payload f dt (length dt)) (Data f) f); eauto; [discriminate|cbn; apply orb_false_r|].
    intros I. exfalso. destruct B as (t & A & _). rewrite I in A. destruct d; discriminate A.
Qed.
