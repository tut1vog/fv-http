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

(** ** The jobs and their answers *)
Definition reply_to (j : job) := decide (ask_fields j) (content_of j).
Definition jobs_fine (jobs : list job) := forallb job_ok jobs = true /\ (Z.of_nat (length jobs) < 1073741824)%Z.
Local Abbreviation asks jobs := (RefH2.numbered 1 jobs).
Lemma job_facts j : job_ok j = true -> exists m, field_values (HFUri.B ":method") (ask_fields j) = [m] /\ section_ok (Request m) (ask_fields j) = true /\ bytes_eqb m s_CONNECT = false /\
  fits_block (ask_fields j) /\ is_connect (ask_fields j) = false /\ awaits (ask_fields j) = false.
Proof.
  intros J. destruct (asked_method j) as [Am Al]. destruct j as [[[m a] p] b]. unfold job_ok in J. cbv zeta in J. rewrite !andb_true_iff in J. destruct J as [[[[_ Js] Jc] Jb] _]. apply negb_true_iff in Jc.
  exists m. split; [exact Am|]. split; [exact Js|]. split; [exact Jc|]. split; [split; [exact Jb|lia]|]. split; [unfold is_connect, the; now rewrite Am|].
  unfold awaits, as_request, is_connect, the. rewrite Am. cbn [hd]. rewrite Jc. unfold ask_fields. destruct (negb (is_nil b) || SenderRules.anticipates_content m); reflexivity.
Qed.
Lemma full_requested j m es : job_ok j = true -> field_values (HFUri.B ":method") (ask_fields j) = [m] -> full (ask_fields j) (content_of j) es -> requested m es = true.
Proof.
  intros J M F. destruct (job_facts _ J) as (m' & M' & S & C & _). assert (m' = m) as -> by congruence.
  assert (L : forall l, body l = content_of j -> length_fits (ask_fields j) l = true).
  { intros l B. unfold length_fits. rewrite <- HFH2Message.data_sum, B. clear. destruct j as [[[m a] p] b]. unfold ask_fields. cbn [content_of snd]. destruct (negb (is_nil b) || _); [|reflexivity]. change (field_values s_content_length _) with [H1Ser.dec (length b)].
    rewrite H1Ser.cl_elems_single by apply H1Ser.dec_ok. cbn [forallb]. rewrite (proj2 (proj2 (dec_plain _))), Nat.eqb_refl. reflexivity. }
  destruct F as [[A ->]|(cs & d & -> & A & _)]; cbn [requested]; rewrite S, C; cbn [negb andb closes is_nil_list].
  - apply L. now rewrite A.
  - rewrite finishes_chunks. apply L. rewrite body_app, body_chunks. cbn. now rewrite app_nil_r.
Qed.
Lemma reply_facts j m : field_values (HFUri.B ":method") (ask_fields j) = [m] -> let r := reply_to j in fitting m r /\ tunnel m (rsp_status r) = false.
Proof. intros M. destruct (decided _ (content_of j) _ M) as (A & B & _). auto. Qed.
Lemma reply_skim j m f l : field_values (HFUri.B ":method") (ask_fields j) = [m] -> skim (Head f (section_of (reply_to j)) :: l) = Head f (section_of (reply_to j)) :: l.
Proof. intros M. destruct (reply_facts _ _ M) as [F _]. destruct (ft_status _ _ F) as [V1 V2]. destruct (ft_code _ _ F) as [V3 _]. apply (skim_final _ _ _ _ V1). now rewrite V2. Qed.
Lemma full_replied j m es : field_values (HFUri.B ":method") (ask_fields j) = [m] -> full (section_of (reply_to j)) (rsp_body (reply_to j)) es -> skim es = es /\ replied m es = true.
Proof.
  intros M F. destruct (reply_facts _ _ M) as [Ft Tn]. split; [destruct F as [[_ ->]|(cs & d & -> & _)]; eapply reply_skim; exact M|].
  assert (N : no_body m (rsp_status (reply_to j)) = false \/ rsp_body (reply_to j) = []).
  { destruct (no_body m (rsp_status (reply_to j))) eqn:NB; [|now left]. right. exact (ft_none _ _ Ft NB). }
  destruct F as [[A ->]|(cs & d & -> & A & _)].
  - apply (answered m _ [] [] Ft Tn A); auto.
  - apply (answered m _ cs d Ft Tn A); auto.
Qed.

(** ** The order of the requests *)
Lemma asks_all jobs : forall s i j k, In (i,j) (RefH2.numbered s jobs) -> s <= k -> k < i -> Nat.even k = Nat.even s -> exists l, In (k,l) (RefH2.numbered s jobs).
Proof.
  induction jobs as [|x jobs IH]; intros s i j k I A C E; [destruct I|]. destruct (Nat.eq_dec k s) as [->|N]; [exists x; now left|]. cbn [RefH2.numbered] in I |- *. destruct I as [I|I]; [injection I as <- _; lia|].
  assert (s + 2 <= k). { destruct (Nat.eq_dec k (S s)) as [->|]; [|lia]. rewrite Nat.even_succ, <- Nat.negb_even in E. destruct (Nat.even s); discriminate. }
  destruct (IH _ _ _ k I) as [l L]; auto; [|exists l; now right]. rewrite E, Nat.even_add. now destruct (Nat.even s).
Qed.
(** A request begins when all those before it have begun. *)
Definition orderly jobs (E : list (nat * unit_event)) := forall a i e b, E = a ++ (i,e) :: b -> (exists j, In (i,j) (asks jobs)) /\
  (project i a = [] -> forall k l, In (k,l) (asks jobs) -> (k < i <-> project k a <> [])).
Lemma orderly_app jobs E i e : orderly jobs E -> (exists j, In (i,j) (asks jobs)) -> (project i E = [] -> forall k l, In (k,l) (asks jobs) -> (k < i <-> project k E <> [])) -> orderly jobs (E ++ [(i,e)]).
Proof.
  intros O A B a i' e' b X. destruct b as [|u b _] using rev_ind; [apply app_inj_tail in X as [<- [= <- <-]]; auto|].
  rewrite app_comm_cons, app_assoc in X. apply app_inj_tail in X as [X _]. exact (O _ _ _ _ X).
Qed.

(** ** What holds between the two programs *)
Record Duo jobs wc ws P Q : Prop := {
  du_jobs : jobs_fine jobs;
  du_client : well Client jobs wc; du_server : well Server [] ws;
  du_plain_c : Plain wc; du_plain_s : Plain ws;
  du_up : Way Client wc ws P Q; du_down : Way Server ws wc Q P;
  du_order : orderly jobs (half Local (w_seen wc));
  du_ask : forall i j, In (i,j) (asks jobs) -> Script (ask_fields j) (content_of j) (request_of Client i (w_seen wc));
  du_reply : forall i, reply_of Server i (w_seen ws) <> [] -> exists j, In (i,j) (asks jobs) /\ full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\
    Script (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Server i (w_seen ws));
  du_bye_c : forall l n, In (Bye l n) P -> l = 0%Z; du_bye_s : forall l n, ~ In (Bye l n) Q;
  du_open : received (w_snap wc) = None; du_limit : (0 <= limit_of (received (w_snap ws)))%Z }.

(** ** Frames said and heard *)
Lemma due_says who w y l : w_due w = y :: l -> Forall debt_known (w_due w) -> exists x, due_frame y = put who x /\ fine x /\ (x = Got \/ exists i n, x = Give i n).
Proof.
  intros E F. rewrite E in F. inversion F as [|? ? K _]; subst. destruct y as [k|p|i n]; [exists Got|destruct K|exists (Give i n)]; (split; [reflexivity|]); cbn; eauto.
Qed.
Lemma say_effect who app a b P Q x a' : Way who a b P Q -> Way (other who) b a Q P -> fine x -> x <> Hello -> say_frames (length (octets_of (put who x))) who app (octets_of (put who x)) a = Some a' -> effect who Local x a a'.
Proof.
  intros W V F N S. destruct (put_reads who x [] F) as (_ & _ & _ & R). rewrite R in S. destruct (wy_free _ _ _ _ _ W) as [P1 P2].
  destruct x as [| |i n|i f pl|i f d|l n]; [now destruct N|..]; try (eapply top_effect; eassumption); try (eapply bulk_effect; eassumption).
  all: apply (control_effect who app Local); auto; try exact I; try discriminate; try (destruct who; exact S); try exact (wy_limit _ _ _ _ _ V).
  all: intros _; eapply Forall_impl; [|exact (wy_due _ _ _ _ _ W)]; intros [|p|? ?]; cbn; tauto.
Qed.
Lemma other_twice who : other (other who) = who. Proof. now destruct who. Qed.
Lemma started_heard who a b x P Q : Way who a b (x :: P) Q -> x <> Hello -> C.received (w_ctl b) = true.
Proof. intros W N. pose proof (wy_hello _ _ _ _ _ W) as H. destruct (C.received _); [reflexivity|]. destruct H as (_ & P' & X & _). injection X as -> _. now destruct N. Qed.
Lemma hear_effect who app a b x P Q b' : Way who a b (x :: P) Q -> Way (other who) b a Q (x :: P) ->
  observe (other who) app Remote (top_of (put who x)) (load_of (put who x)) b = Some b' -> effect (other who) Remote x b b'.
Proof.
  intros W V S. pose proof (wy_fine _ _ _ _ _ W) as F. inversion F as [|? ? Fx _]; subst. destruct (wy_free _ _ _ _ _ V) as [P1 P2].
  assert (E : initiator (other who) Remote = who) by (now destruct who).
  destruct x as [| |i n|i f pl|i f d|l n]; try (eapply top_effect; eassumption); try (eapply bulk_effect; eassumption).
  all: apply (control_effect (other who) app Remote); auto; try exact I; try discriminate; try (rewrite E; exact S); try exact (wy_limit _ _ _ _ _ W).
  - intros _ _. pose proof (wy_hello _ _ _ _ _ W) as H. destruct (C.received _); [destruct H as [H _]; destruct H; now left|exact (proj1 H)].
  - exact (proj1 (next_credit _ _ _ _ _ _ _ V ltac:(rewrite other_twice; exact W) (or_introl eq_refl))).
Qed.
Lemma plain_views w i : Plain w -> view (streams_of w) i <> Idle -> plain_state (view (streams_of w) i).
Proof. intros [V _ _] N. rewrite V in *. unfold plain_state, st_of in *. destruct (project _ _), (project _ _); [now destruct N|..]; destruct (ended _), (ended _); auto. Qed.
Lemma control_heard who app a b x P Q : Way who a b (x :: P) Q -> Way (other who) b a Q (x :: P) -> Plain b ->
  match x with Top _ _ _ | Bulk _ _ _ => False | Bye l n => (l <= limit_of (received (w_snap b)))%Z /\ spared (other who) (streams_of b) (Notice l n []) = true | _ => True end ->
  exists b', observe (other who) app Remote (top_of (put who x)) (load_of (put who x)) b = Some b'.
Proof.
  intros W V Pb K. pose proof (wy_fine _ _ _ _ _ W) as F. inversion F as [|? ? Fx _]; subst. destruct (wy_free _ _ _ _ _ V) as [P1 P2].
  replace (put who x) with (put (other (other who)) x) by (now rewrite other_twice). destruct x as [| |i n|i f pl|i f d|l n]; try (now destruct K); apply control_taken; try assumption; try exact I; try exact (wy_start _ _ _ _ _ V).
  - pose proof (wy_hello _ _ _ _ _ W) as H. destruct (C.received _); [destruct H as [H _]; destruct H; now left|exact (proj1 H)].
  - split; [eapply started_heard; [exact W|discriminate]|]. pose proof (wy_acks _ _ _ _ _ W) as A. rewrite sum_cons in A. cbn [gots] in A.
    assert (0 <= sum hellos Q /\ 0 <= sum acks (w_due a) /\ 0 <= sum gots P)%Z by (repeat split; apply sum_least; intros [] _; cbn; lia). intros X. rewrite X in A. cbn [length] in A. lia.
  - exact (proj1 (next_credit _ _ _ _ _ _ _ V ltac:(rewrite other_twice; exact W) (or_introl eq_refl))).
  - split; [eapply started_heard; [exact W|discriminate]|]. intros N. apply (plain_views _ _ Pb). exact (proj2 (next_credit _ _ _ _ _ _ _ V ltac:(rewrite other_twice; exact W) (or_introl eq_refl)) N).
  - split; [eapply started_heard; [exact W|discriminate]|]. exact K.
Qed.

(** What the next message frame is, and where it stands in its message. *)
Lemma next_unit who a b x P Q : Way who a b (x :: P) Q -> match x with
  | Top i f pl => exists c fs e, HFHpack.decode lim (w_in b) pl = Some (c,fs) /\ half Local (w_seen a) = half Remote (w_seen b) ++ (i,Fields (HFH2Frames.Headers f) fs) :: e
  | Bulk i f d => exists e, half Local (w_seen a) = half Remote (w_seen b) ++ (i,Payload f d (length d)) :: e
  | _ => True end.
Proof.
  intros W. destruct (wy_read _ _ _ _ _ W) as (ev & R & S). destruct (replay_first _ _ _ _ _ R) as (c1 & e1 & e2 & R1 & _ & ->).
  destruct x as [| |i n|i f pl|i f d|l n]; trivial; cbn [replay] in R1.
  - destruct (HFHpack.decode _ _ _) as [[c fs]|]; [|discriminate]. injection R1 as _ <-. exists c,fs,e2. split; [reflexivity|exact S].
  - injection R1 as _ <-. exists e2. exact S.
Qed.
Lemma behind who a b P Q i : Way who a b P Q -> exists y, project i (half Local (w_seen a)) = project i (half Remote (w_seen b)) ++ y.
Proof. intros W. destruct (wy_read _ _ _ _ _ W) as (ev & _ & S). exists (project i ev). now rewrite S, project_app. Qed.
Lemma project_next i E e l : project i (E ++ (i,e) :: l) = project i E ++ event_of e ++ project i l.
Proof. rewrite project_app. f_equal. change ((i,e) :: l) with ([(i,e)] ++ l). now rewrite project_app, project_one, Nat.eqb_refl. Qed.

(** What the client has on a stream on which the server has begun to
    answer: the whole request, and nothing else. *)
Lemma reply_state jobs wc ws P Q i : Duo jobs wc ws P Q -> reply_of Server i (w_seen ws) <> [] -> exists j, In (i,j) (asks jobs) /\ job_ok j = true /\
  full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) /\ request_of Server i (w_seen ws) = request_of Client i (w_seen wc) /\ full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\
  Script (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Server i (w_seen ws)).
Proof.
  intros D N. destruct (du_reply _ _ _ _ _ D _ N) as (j & I & F & S). exists j. split; [exact I|]. split.
  { pose proof (proj1 (du_jobs _ _ _ _ _ D)) as J. rewrite forallb_forall in J. apply J. exact (proj1 (numbered_in _ _ _ _ I)). }
  destruct (behind _ _ _ _ _ i (du_up _ _ _ _ _ D)) as (y & Y). pose proof (du_ask _ _ _ _ _ D _ _ I) as K. unfold request_of in *. cbn [asking] in *. rewrite Y in K.
  pose proof (full_stops _ _ _ _ F K) as ->. rewrite app_nil_r in Y. rewrite Y. auto.
Qed.
Lemma ask_job jobs wc ws P Q i j : Duo jobs wc ws P Q -> In (i,j) (asks jobs) -> job_ok j = true /\ stream i /\ owner i = Client.
Proof.
  intros D I. destruct (numbered_in _ _ _ _ I) as (Ij & I1 & I2 & I3). destruct (du_jobs _ _ _ _ _ D) as [J L]. rewrite forallb_forall in J. split; [auto|]. split; [unfold stream; unfold job in *; lia|]. unfold owner, Nat.odd. now rewrite I3.
Qed.

(** ** The server hears *)
Theorem server_takes jobs wc ws x P Q : Duo jobs wc ws (x :: P) Q -> exists ws', observe Server origin Remote (top_of (put Client x)) (load_of (put Client x)) ws = Some ws'.
Proof.
  intros D. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V. pose proof (next_unit _ _ _ _ _ _ U) as X. pose proof (wy_fine _ _ _ _ _ U) as F. inversion F as [|? ? Fx _]; subst.
  destruct (wy_free _ _ _ _ _ V) as [P1 P2]. pose proof (du_plain_s _ _ _ _ _ D) as Pl.
  assert (Rep : forall i j z, In (i,j) (asks jobs) -> z <> [] -> Script (ask_fields j) (content_of j) (request_of Server i (w_seen ws) ++ z) -> reply_of Server i (w_seen ws) = []).
  { intros i j z I Nz S. destruct (reply_of Server i (w_seen ws)) eqn:R; [reflexivity|]. exfalso. destruct (du_reply _ _ _ _ _ D i) as (j' & I' & F' & _); [now rewrite R|].
    rewrite (numbered_one _ _ _ _ _ I I') in S. exact (Nz (full_stops _ _ _ _ F' S)). }
  destruct x as [| |i n|i f pl|i f d|l n].
  1,2,3: exact (control_heard Client origin _ _ _ _ _ U V Pl I).
  - destruct X as (c & fs & e & Dc & X). destruct (du_order _ _ _ _ _ D _ _ _ _ X) as [(j & I) Ord]. destruct (ask_job _ _ _ _ _ _ _ D I) as (J & St & Ow).
    pose proof (du_ask _ _ _ _ _ D _ _ I) as K. unfold request_of in K. cbn [asking] in K. rewrite X, project_next in K. cbn [event_of Datatypes.app] in K.
    assert (Rp := Rep _ _ (_ :: _) I ltac:(discriminate) K). apply script_next in K as [(R0 & f' & [= <- ->] & A & B)|(_ & _ & f' & d & [=] & _)].
    destruct (job_facts _ J) as (m & M & Js & Jc & _).
    assert (V0 : view (streams_of ws) i = Idle) by (rewrite (pl_view _ Pl); apply st_idle; split; [exact Rp|exact R0]).
    eapply (top_taken Server origin ws i f pl c (ask_fields j) (Headers f) (if f then HalfRemote else Open)); try assumption.
    + eapply started_heard; [exact U|discriminate].
    + intros _ Us. exact (pl_used _ Pl _ Us V0).
    + constructor; try reflexivity.
      * rewrite V0. destruct f; reflexivity.
      * intros _. split; [exact Ow|]. intros k Sk Ok. pose proof (pl_seen _ Pl _ Sk) as Vk. rewrite (pl_view _ Pl) in Vk.
        assert (Nk : project k (half Remote (w_seen ws)) <> []).
        { intros Z0. apply Vk. apply st_idle. split; [|exact Z0]. destruct (project k (half Local (w_seen ws))) eqn:Q0; [reflexivity|]. exfalso. destruct (du_reply _ _ _ _ _ D k) as (j' & _ & F' & _); [unfold reply_of; cbn; now rewrite Q0|].
          unfold request_of in F'. cbn [asking] in F'. rewrite Z0 in F'. destruct F' as [[_ F']|(? & ? & F' & _)]; discriminate. }
        destruct (project k (half Remote (w_seen ws))) as [|u y] eqn:Pk; [now destruct Nk|]. destruct (project_in _ _ _ _ Pk) as (u' & Iu). pose proof (cs_mine _ _ (we_shape _ _ _ (du_client _ _ _ _ _ D)) k u') as Mi.
        destruct Mi as (l & Il); [rewrite X; apply in_or_app; now left|]. apply (Ord R0 k l Il). now rewrite Pk.
      * intros T. assert (f = true) as -> by (destruct f; [reflexivity|destruct T; discriminate]). split; [|reflexivity].
        unfold RefH2Watch.sound, request_of. cbn [asking]. rewrite project_snoc, R0, Nat.eqb_refl. cbn [same_way andb event_of Datatypes.app head_fields]. rewrite M. cbn [only taken]. unfold taken.
        now rewrite (full_requested _ _ _ J M (proj2 (A eq_refl))).
      * destruct f; discriminate.
      * unfold speaks. rewrite M. cbn [only]. now rewrite Jc.
  - destruct X as (e & X). destruct (du_order _ _ _ _ _ D _ _ _ _ X) as [(j & I) Ord]. destruct (ask_job _ _ _ _ _ _ _ D I) as (J & St & Ow).
    pose proof (du_ask _ _ _ _ _ D _ _ I) as K. unfold request_of in K. cbn [asking] in K. rewrite X, project_next in K. cbn [event_of Datatypes.app] in K.
    assert (Rp := Rep _ _ (_ :: _) I ltac:(discriminate) K). apply script_next in K as [(_ & f' & [=] & _)|(R0 & Bg & f' & d' & [= <- <-] & A & B)].
    destruct (job_facts _ J) as (m & M & Js & Jc & _).
    assert (V0 : view (streams_of ws) i = Open).
    { rewrite (pl_view _ Pl). change (project i (half Local (w_seen ws))) with (reply_of Server i (w_seen ws)). rewrite Rp. cbn [st_of]. rewrite (begun_open _ _ _ Bg). destruct (project _ _); [now destruct R0|reflexivity]. }
    eapply (bulk_taken Server origin ws i f d (Data f) (if f then HalfRemote else Open)); try assumption.
    + eapply started_heard; [exact U|discriminate].
    + constructor; try reflexivity.
      * rewrite V0. destruct f; reflexivity.
      * now rewrite V0.
      * intros T. assert (f = true) as -> by (destruct f; [reflexivity|destruct T; discriminate]). split; [|reflexivity].
        unfold RefH2Watch.sound, request_of. cbn [asking]. rewrite project_snoc, Nat.eqb_refl. cbn [same_way andb event_of]. destruct (A eq_refl) as [_ F'].
        assert (H : head_fields (project i (half Remote (w_seen ws)) ++ [Chunk true d]) = ask_fields j) by exact (proj1 (full_says _ _ _ F')). rewrite H, M. cbn [only]. unfold taken. now rewrite (full_requested _ _ _ J M F').
      * destruct f; discriminate.
  - apply (control_heard Client origin _ _ _ _ _ U V Pl). rewrite (du_bye_c _ _ _ _ _ D _ _ (or_introl eq_refl)). split; [exact (du_limit _ _ _ _ _ D)|].
    apply forallb_forall. intros k Sk. pose proof (pl_seen _ Pl _ Sk) as Vk. replace (owner k) with Client; [reflexivity|].
    rewrite (pl_view _ Pl) in Vk. assert (E : exists l, In (k,l) (asks jobs)).
    { destruct (reply_of Server k (w_seen ws)) eqn:R0; [|destruct (du_reply _ _ _ _ _ D k) as (l1 & I & _); [now rewrite R0|eauto]].
      destruct (project k (half Remote (w_seen ws))) as [|u y] eqn:Pk; [destruct Vk; apply st_idle; auto|]. destruct (project_in _ _ _ _ Pk) as (u' & Iu).
      apply (cs_mine _ _ (we_shape _ _ _ (du_client _ _ _ _ _ D)) k u'). destruct (wy_read _ _ _ _ _ U) as (ev & _ & S). rewrite S. apply in_or_app. now left. }
    destruct E as (l0 & I). symmetry. exact (proj2 (proj2 (ask_job _ _ _ _ _ _ _ D I))).
Qed.
Lemma grown who d x w w' : effect who d x w w' -> exists ev, half d (w_seen w') = half d (w_seen w) ++ ev /\ half (flip d) (w_seen w') = half (flip d) (w_seen w).
Proof. intros [(ev & _ & S) (_ & O) _ _ _ _ _ _]. eauto. Qed.
Lemma bye_heard who app l n w w' : fine (Bye l n) -> w_part_in w = None -> observe (other who) app Remote (top_of (put who (Bye l n))) (load_of (put who (Bye l n))) w = Some w' -> limit_of (received (w_snap w')) = l.
Proof.
  intros [Fl Fn] P O. apply observed in O as [_ (f & c & it & os & T & St & _ & S & _ & G & _) _ _ _].
  cbn [put top_of head_of E.to_block E.kind Z.eqb Pos.eqb E.sid Z.to_nat] in T. injection T as <-. rewrite P in St. cbn [HFH2Frames.step] in St. injection St as _ _ <-.
  cbn [seen_as put top_of head_of E.kind Z.eqb Pos.eqb remote load_of snd put32 Datatypes.app] in S. unfold parse_notice in S. cbn [option_map] in S. injection S as <-.
  cbn [goes go] in G. destruct (_ && _); [|discriminate]. injection G as <-. cbn [received limit_of last]. unfold stream_id. rewrite u32_put by exact Fl. lia.
Qed.
Theorem server_hears jobs wc ws ws' x P Q : Duo jobs wc ws (x :: P) Q -> w_due ws = [] -> observe Server origin Remote (top_of (put Client x)) (load_of (put Client x)) ws = Some ws' ->
  effect Server Remote x ws ws' /\ Duo jobs wc ws' P Q.
Proof.
  intros D Du O. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V. pose proof (hear_effect Client origin _ _ _ _ _ _ U V O) as E. split; [exact E|].
  pose proof (wy_fine _ _ _ _ _ U) as F. pose proof (b_hears _ _ _ _ _ _ _ U E) as U'. destruct (grown _ _ _ _ _ E) as (ev & Gr & Gl). cbn [flip] in Gl.
  constructor; try exact U'; try (now apply (a_hears Server _ _ _ _ _ _ V E)); try exact (du_jobs _ _ _ _ _ D); try exact (du_client _ _ _ _ _ D); try exact (du_plain_c _ _ _ _ _ D);
    try exact (du_order _ _ _ _ _ D); try exact (du_ask _ _ _ _ _ D); try exact (du_bye_s _ _ _ _ _ D); try exact (du_open _ _ _ _ _ D).
  - exact (heard_well _ _ _ _ _ _ _ (du_server _ _ _ _ _ D) Du O).
  - apply (plain_step _ _ _ _ _ E (du_plain_s _ _ _ _ _ D)). intros i f pl -> Vi k L Ow. destruct (next_unit _ _ _ _ _ _ U) as (c & fs & e & _ & X).
    destruct (du_order _ _ _ _ _ D _ _ _ _ X) as [(j & I) Ord]. rewrite (pl_view _ (du_plain_s _ _ _ _ _ D)) in Vi |- *. apply st_idle in Vi as [_ Vi]. rewrite st_idle. intros [_ Z0].
    destruct (ask_job _ _ _ _ _ _ _ D I) as (_ & _ & Oi). destruct (numbered_in _ _ _ _ I) as (_ & I1 & _ & I3). rewrite Oi in Ow. unfold owner in Ow. destruct (Nat.odd k) eqn:Ok; [|discriminate]. unfold Nat.odd in Ok. apply negb_true_iff in Ok.
    destruct (asks_all jobs 1 i j k I) as (l & Il); [destruct k; [discriminate|lia]|exact L|exact Ok|]. now apply (proj1 (Ord Vi k l Il)) in L.
  - intros i N. unfold reply_of, request_of in *. cbn [replying asking] in *. rewrite Gl in *. destruct (du_reply _ _ _ _ _ D i N) as (j & I & Fu & Sc). exists j. split; [exact I|]. split; [|exact Sc].
    unfold request_of in Fu. cbn [asking] in Fu. destruct (behind _ _ _ _ _ i U') as (y & Y). pose proof (du_ask _ _ _ _ _ D _ _ I) as K. unfold request_of in K. cbn [asking] in K. rewrite Y, Gr, project_app, <- app_assoc in K.
    pose proof (full_stops _ _ _ _ Fu K) as Z0. apply app_eq_nil in Z0 as [Z0 _]. now rewrite Gr, project_app, Z0, app_nil_r.
  - intros l n I. apply (du_bye_c _ _ _ _ _ D l n). now right.
  - assert (B : (exists l n, x = Bye l n) \/ forall l n, x <> Bye l n) by (destruct x; try (right; discriminate); left; eauto). destruct B as [(l & n & ->)|B].
    + inversion F as [|? ? Fx _]; subst. destruct (wy_free _ _ _ _ _ V) as [P1 _]. rewrite (bye_heard _ _ _ _ _ _ Fx P1 O). cbn in Fx. lia.
    + rewrite (ef_received _ _ _ _ _ E B). exact (du_limit _ _ _ _ _ D).
Qed.

(** ** The client hears *)
Lemma answer_unit jobs wc ws P Q i e l : Duo jobs wc ws P Q -> half Local (w_seen ws) = half Remote (w_seen wc) ++ (i,e) :: l -> event_of e <> [] ->
  exists j, In (i,j) (asks jobs) /\ job_ok j = true /\ full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) /\
    Script (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Client i (w_seen wc) ++ event_of e ++ project i l) /\ (ended (reply_of Client i (w_seen wc)) = false -> view (streams_of wc) i = HalfLocal).
Proof.
  intros D X N. assert (R : reply_of Server i (w_seen ws) = reply_of Client i (w_seen wc) ++ event_of e ++ project i l) by (unfold reply_of; cbn [replying]; now rewrite X, project_next).
  destruct (reply_state _ _ _ _ _ i D) as (j & I & J & F & _ & _ & S); [rewrite R; intros Y; apply app_eq_nil in Y as [_ Y]; apply app_eq_nil in Y as [Y _]; contradiction|].
  exists j. split; [exact I|]. split; [exact J|]. split; [exact F|]. rewrite <- R. split; [exact S|]. intros En. rewrite (pl_view _ (du_plain_c _ _ _ _ _ D)).
  change (project i (half Local (w_seen wc))) with (request_of Client i (w_seen wc)). change (project i (half Remote (w_seen wc))) with (reply_of Client i (w_seen wc)).
  pose proof (full_ended _ _ _ F) as Er. unfold st_of. rewrite Er, En. destruct (request_of Client i (w_seen wc)); [discriminate|reflexivity].
Qed.
Theorem client_takes jobs wc ws y P Q : Duo jobs wc ws P (y :: Q) -> exists wc', observe Client (judge Client) Remote (top_of (put Server y)) (load_of (put Server y)) wc = Some wc'.
Proof.
  intros D. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V. pose proof (next_unit _ _ _ _ _ _ V) as X. pose proof (wy_fine _ _ _ _ _ V) as F. inversion F as [|? ? Fx _]; subst.
  destruct (wy_free _ _ _ _ _ U) as [P1 P2]. pose proof (du_plain_c _ _ _ _ _ D) as Pl.
  assert (Own : forall i, owned Client (w_snap wc) i = (Z.of_nat i <=? 2147483647)%Z) by (intros i; unfold owned; now rewrite (du_open _ _ _ _ _ D)).
  assert (End : forall i j u, job_ok j = true -> full (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) ->
      full (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Client i (w_seen wc) ++ event_of u) ->
      RefH2Watch.sound Client i (w_seen wc ++ [Frame Remote i u]) = true /\ judged Client (judge Client) i (w_seen wc ++ [Frame Remote i u]) = true).
  { intros i j u J Rq Rp. destruct (job_facts _ J) as (m & M & _). destruct (full_replied _ _ _ M Rp) as [Sk Re].
    unfold RefH2Watch.sound, judged, answer_of, request_of, reply_of in *. cbn [asking replying] in *. rewrite !project_snoc, Nat.eqb_refl. cbn [same_way andb]. rewrite app_nil_r, Sk.
    rewrite (proj1 (full_says _ _ _ Rq)), M. cbn [only]. rewrite Re. unfold taken. rewrite (full_requested _ _ _ J M Rq). auto. }
  destruct y as [| |i n|i f pl|i f d|l n].
  1,2,3: exact (control_heard Server (judge Client) _ _ _ _ _ V U Pl I).
  - destruct X as (c & fs & e & Dc & X). destruct (answer_unit _ _ _ _ _ _ _ _ D X ltac:(discriminate)) as (j & I & J & Rq & S & Vi). destruct (ask_job _ _ _ _ _ _ _ D I) as (_ & St & _).
    cbn [event_of Datatypes.app] in S. apply script_next in S as [(R0 & f' & [= <- ->] & A & B)|(_ & _ & f' & d & [=] & _)]. rewrite R0 in Vi. specialize (Vi eq_refl).
    destruct (job_facts _ J) as (m & M & _). destruct (reply_facts _ _ M) as [Ft _]. destruct (ft_status _ _ Ft) as [V1 V2].
    eapply (top_taken Client (judge Client) wc i f pl c (section_of (reply_to j)) (Headers f) (if f then HFH2Push.Closed else HalfLocal)); try assumption.
    + eapply started_heard; [exact V|discriminate].
    + rewrite Vi. discriminate.
    + assert (K : f = true -> RefH2Watch.sound Client i (w_seen wc ++ [Frame Remote i (Fields (HFH2Frames.Headers f) (section_of (reply_to j)))]) = true /\ judged Client (judge Client) i (w_seen wc ++ [Frame Remote i (Fields (HFH2Frames.Headers f) (section_of (reply_to j)))]) = true).
      { intros ->. apply (End i j); auto. rewrite R0. exact (proj2 (A eq_refl)). }
      constructor; try reflexivity.
      * rewrite Vi. destruct f; reflexivity.
      * rewrite Vi. discriminate.
      * intros T. assert (f = true) as Hf by (destruct f; [reflexivity|destruct T; discriminate]). split; [exact (proj1 (K Hf))|]. rewrite Own. destruct St. apply Z.leb_le. lia.
      * intros T. apply K. destruct f; [reflexivity|discriminate].
  - destruct X as (e & X). destruct (answer_unit _ _ _ _ _ _ _ _ D X ltac:(discriminate)) as (j & I & J & Rq & S & Vi). destruct (ask_job _ _ _ _ _ _ _ D I) as (_ & St & _).
    cbn [event_of Datatypes.app] in S. apply script_next in S as [(_ & f' & [=] & _)|(R0 & Bg & f' & d' & [= <- <-] & A & B)]. specialize (Vi (begun_open _ _ _ Bg)).
    eapply (bulk_taken Client (judge Client) wc i f d (Data f) (if f then HFH2Push.Closed else HalfLocal)); try assumption.
    + eapply started_heard; [exact V|discriminate].
    + assert (K : f = true -> RefH2Watch.sound Client i (w_seen wc ++ [Frame Remote i (Payload f d (length d))]) = true /\ judged Client (judge Client) i (w_seen wc ++ [Frame Remote i (Payload f d (length d))]) = true).
      { intros ->. apply (End i j); eauto. exact (proj2 (A eq_refl)). }
      constructor; try reflexivity.
      * rewrite Vi. destruct f; reflexivity.
      * rewrite Vi. discriminate.
      * intros T. assert (f = true) as Hf by (destruct f; [reflexivity|destruct T; discriminate]). split; [exact (proj1 (K Hf))|]. rewrite Own. destruct St. apply Z.leb_le. lia.
      * intros T. apply K. destruct f; [reflexivity|discriminate].
  - destruct (du_bye_s _ _ _ _ _ D _ _ (or_introl eq_refl)).
Qed.
Theorem client_hears jobs wc wc' ws y P Q : Duo jobs wc ws P (y :: Q) -> w_due wc = [] -> observe Client (judge Client) Remote (top_of (put Server y)) (load_of (put Server y)) wc = Some wc' ->
  effect Client Remote y wc wc' /\ Duo jobs wc' ws P Q.
Proof.
  intros D Du O. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V. pose proof (hear_effect Server _ _ _ _ _ _ _ V U O) as E. split; [exact E|].
  pose proof (wy_fine _ _ _ _ _ V) as F. destruct (grown _ _ _ _ _ E) as (ev & Gr & Gl). cbn [flip] in Gl.
  constructor; try exact (du_jobs _ _ _ _ _ D); try exact (du_server _ _ _ _ _ D); try exact (du_plain_s _ _ _ _ _ D); try exact (du_reply _ _ _ _ _ D); try exact (du_bye_c _ _ _ _ _ D); try exact (du_limit _ _ _ _ _ D).
  - exact (heard_well _ _ _ _ _ _ _ (du_client _ _ _ _ _ D) Du O).
  - apply (plain_step _ _ _ _ _ E (du_plain_c _ _ _ _ _ D)). intros i f pl -> Vi. exfalso. destruct (next_unit _ _ _ _ _ _ V) as (c & fs & e & _ & X).
    destruct (answer_unit _ _ _ _ _ _ _ _ D X ltac:(discriminate)) as (j & _ & _ & Rq & _). rewrite (pl_view _ (du_plain_c _ _ _ _ _ D)) in Vi. apply st_idle in Vi as [Vi _].
    change (request_of Client i (w_seen wc) = []) in Vi. rewrite Vi in Rq. destruct Rq as [[_ Rq]|(? & ? & Rq & _)]; discriminate.
  - now apply (a_hears Client _ _ _ _ _ _ U E).
  - exact (b_hears _ _ _ _ _ _ _ V E).
  - rewrite Gl. exact (du_order _ _ _ _ _ D).
  - unfold request_of. cbn [asking]. rewrite Gl. exact (du_ask _ _ _ _ _ D).
  - intros l n I. apply (du_bye_s _ _ _ _ _ D l n). now right.
  - rewrite (ef_received _ _ _ _ _ E); [exact (du_open _ _ _ _ _ D)|]. intros l n ->. exact (du_bye_s _ _ _ _ _ D _ _ (or_introl eq_refl)).
Qed.

(** ** The client says *)
Definition spoken x := x <> Hello /\ forall l n, x <> Bye l n.
Lemma client_after jobs wc wc' ws x P Q : Duo jobs wc ws P Q -> spoken x -> fine x -> effect Client Local x wc wc' -> well Client jobs wc' ->
  orderly jobs (half Local (w_seen wc')) -> (forall i j, In (i,j) (asks jobs) -> Script (ask_fields j) (content_of j) (request_of Client i (w_seen wc'))) ->
  match x with Bulk i _ _ => view (streams_of wc) i <> Idle | _ => True end -> Duo jobs wc' ws (P ++ [x]) Q.
Proof.
  intros D [NH NB] Fx E W Or As Nb. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V.
  constructor; try exact (du_jobs _ _ _ _ _ D); try exact (du_server _ _ _ _ _ D); try exact (du_plain_s _ _ _ _ _ D); try exact (du_reply _ _ _ _ _ D); try exact (du_bye_s _ _ _ _ _ D); try exact (du_limit _ _ _ _ _ D); auto.
  - apply (plain_step _ _ _ _ _ E (du_plain_c _ _ _ _ _ D)). intros i f pl -> Vi k L Ow. pose proof (units _ _ _ _ _ E) as (fs & c & _ & X). cbn [half] in X.
    destruct (Or _ _ _ _ X) as [(j & I) Ord]. rewrite (pl_view _ (du_plain_c _ _ _ _ _ D)) in Vi |- *. apply st_idle in Vi as [Vi _]. rewrite st_idle. intros [Z0 _].
    destruct (ask_job _ _ _ _ _ _ _ D I) as (_ & _ & Oi). destruct (numbered_in _ _ _ _ I) as (_ & I1 & _ & I3). rewrite Oi in Ow. unfold owner in Ow. destruct (Nat.odd k) eqn:Ok; [|discriminate]. unfold Nat.odd in Ok. apply negb_true_iff in Ok.
    destruct (asks_all jobs 1 i j k I) as (l & Il); [destruct k; [discriminate|lia]|exact L|exact Ok|]. now apply (proj1 (Ord Vi k l Il)) in L.
  - now apply (a_says Client _ _ _ _ _ _ U E Fx NH).
  - exact (b_says Server _ _ _ _ _ _ V (wy_due _ _ _ _ _ U) E NH).
  - intros l n I. apply other_in in I as [I|I]; [exact (du_bye_c _ _ _ _ _ D _ _ I)|now destruct (NB l n)].
  - now rewrite (ef_received _ _ _ _ _ E NB), (du_open _ _ _ _ _ D).
Qed.
Lemma due_same who d x w w' : effect who d x w w' -> x = Got \/ (exists i n, x = Give i n) -> forall d', half d' (w_seen w') = half d' (w_seen w).
Proof. intros E H d'. pose proof (units _ _ _ _ _ E) as U. destruct E as [_ (_ & O) _ _ _ _ _ _]. destruct H as [->|(i & n & ->)]; destruct d, d'; assumption. Qed.
Lemma block_fine who c i (fin : bool) fs : stream i -> fits_block fs -> exists x c', heading c fin i fs = put who x /\ x = Top i fin (put_fields c fs) /\ fine x /\ HFHpack.decode lim c (put_fields c fs) = Some (c',fs).
Proof.
  intros S [B L]. destruct (block_read c fs B) as (c' & R & _). exists (Top i fin (put_fields c fs)),c'. split; [reflexivity|]. split; [reflexivity|]. split; [|exact R]. split; [exact S|].
  pose proof (put_fields_size c fs 63 B L). lia.
Qed.
Lemma chunk_is w i rest f : chunk w i rest = Some f -> D.mark (w_flow w) i = false /\ room w i <> 0 /\ (Z.of_nat (room w i) <= 16384)%Z /\ f = put Client (Bulk i (length rest <=? room w i) (firstn (room w i) rest)).
Proof.
  unfold chunk. destruct (_ || _) eqn:Q; [discriminate|]. apply orb_false_iff in Q as [Mk Rm]. apply Nat.eqb_neq in Rm. intros [= <-]. split; [exact Mk|]. split; [exact Rm|]. split; [unfold room; lia|reflexivity].
Qed.
Lemma begun_skip h a es : begun h a es -> es <> [].
Proof. intros (cs & m & -> & _). discriminate. Qed.

(** What the client has to say about its jobs. *)
Lemma client_piece_is jobs wc ws P Q f : Duo jobs wc ws P Q -> first_of (client_piece wc) (asks jobs) = Some f -> exists i j, In (i,j) (asks jobs) /\ job_ok j = true /\ stream i /\
  ((view (streams_of wc) i = Idle /\ request_of Client i (w_seen wc) = [] /\ (forall k l, In (k,l) (asks jobs) -> k < i -> view (streams_of wc) k <> Idle) /\ f = heading (w_out wc) (is_nil (content_of j)) i (ask_fields j)) \/
   (view (streams_of wc) i <> Idle /\ begun (ask_fields j) (content_of j) (request_of Client i (w_seen wc)) /\ chunk wc i (skipn (length (body (request_of Client i (w_seen wc)))) (content_of j)) = Some f)).
Proof.
  intros D E. apply first_some in E as (a0 & [i j] & b0 & Sp & E & Before). assert (I : In (i,j) (asks jobs)) by (rewrite Sp; apply in_or_app; right; now left).
  pose proof (numbered_split _ _ _ _ _ _ Sp) as Ord. destruct (ask_job _ _ _ _ _ _ _ D I) as (J & St & _). exists i,j. split; [exact I|]. split; [exact J|]. split; [exact St|].
  pose proof (we_shape _ _ _ (du_client _ _ _ _ _ D)) as Sh. cbn iota in Sh. pose proof (cs_part _ _ Sh i j I) as Pt. destruct j as [[[m a] p] b]. unfold client_piece in E. cbn [content_of snd] in *.
  assert (More : live_out (view (streams_of wc) i) -> (if disowned wc i then None else chunk wc i (skipn (length (body (request_of Client i (w_seen wc)))) b)) = Some f ->
    view (streams_of wc) i <> Idle /\ begun (ask_fields (m,a,p,b)) b (request_of Client i (w_seen wc)) /\ chunk wc i (skipn (length (body (request_of Client i (w_seen wc)))) b) = Some f).
  { intros L C. destruct (disowned wc i); [discriminate|]. split; [destruct L as [-> | ->]; discriminate|]. auto. }
  destruct (view (streams_of wc) i) eqn:Vi; try discriminate; try (right; apply More; [unfold live_out; tauto|exact E]).
  left. destruct (may_open wc) eqn:Mo; [|discriminate]. injection E as <-. split; [reflexivity|]. split; [exact (we_silent _ _ _ (du_client _ _ _ _ _ D) i Local Vi)|]. split; [|reflexivity].
  intros k l Ik L X. specialize (Before _ (Ord _ _ Ik L)). unfold client_piece in Before. destruct l as [[[? ?] ?] ?]. rewrite X, Mo in Before. discriminate.
Qed.
Theorem client_says jobs wc ws P Q f : Duo jobs wc ws P Q -> next_out Client jobs wc = Some f -> exists x wc', f = put Client x /\ spoken x /\ fine x /\
  say_frames (length (octets_of f)) Client (judge Client) (octets_of f) wc = Some wc' /\ effect Client Local x wc wc' /\ Duo jobs wc' ws (P ++ [x]) Q.
Proof.
  intros D N. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V. pose proof (du_client _ _ _ _ _ D) as W.
  destruct (said_well Client jobs wc f (fun _ => du_jobs _ _ _ _ _ D) W N) as (wc' & S & W').
  assert (Go : forall x, f = put Client x -> spoken x -> fine x -> (effect Client Local x wc wc' -> orderly jobs (half Local (w_seen wc')) /\
     (forall i j, In (i,j) (asks jobs) -> Script (ask_fields j) (content_of j) (request_of Client i (w_seen wc'))) /\ match x with Bulk i _ _ => view (streams_of wc) i <> Idle | _ => True end) ->
     exists x wc', f = put Client x /\ spoken x /\ fine x /\ say_frames (length (octets_of f)) Client (judge Client) (octets_of f) wc = Some wc' /\ effect Client Local x wc wc' /\ Duo jobs wc' ws (P ++ [x]) Q).
  { intros x -> Sp Fx K. pose proof (say_effect _ _ _ _ _ _ _ _ U V Fx (proj1 Sp) S) as E. destruct (K E) as (K1 & K2 & K3). exists x,wc'. repeat (split; [solve [auto]|]). now apply (client_after jobs wc). }
  unfold next_out in N. destruct (w_due wc) as [|y l] eqn:Du.
  - destruct (client_piece_is _ _ _ _ _ _ D N) as (i & j & I & J & St & [(Vi & R0 & Bf & ->)|(Vi & Bg & C)]).
    + destruct (job_facts _ J) as (m & _ & _ & _ & Fb & _). destruct (block_fine Client (w_out wc) i (is_nil (content_of j)) _ St Fb) as (x & c & E1 & Ex & Fx & Dc).
      apply (Go x E1); [subst x; split; discriminate|exact Fx|]. subst x. intros E. pose proof (units _ _ _ _ _ E) as (fs & c' & Dc' & Un). cbn [ctx] in Dc'. rewrite Dc in Dc'. injection Dc' as <- <-.
      assert (Rq : forall k, request_of Client k (w_seen wc') = request_of Client k (w_seen wc) ++ if k =? i then [Head (is_nil (content_of j)) (ask_fields j)] else []) by (intros k; unfold request_of; cbn [asking]; now rewrite Un, project_app, project_one).
      split; [|split; [|exact Logic.I]].
      * rewrite Un. apply orderly_app; [exact (du_order _ _ _ _ _ D)|eauto|]. intros _ k l Ik. pose proof (we_shape _ _ _ W) as Sh. cbn iota in Sh. split.
        -- intros L. exact (cs_said _ _ Sh _ _ Ik (Bf _ _ Ik L)).
        -- intros Nk. assert (Vk : view (streams_of wc) k <> Idle) by (rewrite (pl_view _ (du_plain_c _ _ _ _ _ D)), st_idle; intros [X _]; contradiction).
           destruct (Nat.lt_trichotomy k i) as [L|[->|L]]; [exact L|contradiction|]. destruct (cs_order _ _ Sh _ _ _ _ I Ik L Vk Vi).
      * intros k l Ik. rewrite Rq. destruct (Nat.eqb_spec k i) as [->|Nk]; [|rewrite app_nil_r; exact (du_ask _ _ _ _ _ D _ _ Ik)]. rewrite (numbered_one _ _ _ _ _ Ik I), R0. apply script_top.
    + destruct (chunk_is _ _ _ _ C) as (_ & Rm & Rl & Ef). destruct (script_chunk _ _ _ _ Bg Rm) as (Sc & Nd & Ln & _).
      apply (Go (Bulk _ _ _) Ef); [split; discriminate|split; [exact St|split; [lia|exact Nd]]|]. intros E. pose proof (units _ _ _ _ _ E) as Un. cbn [half] in Un.
      split; [|split; [|exact Vi]].
      * rewrite Un. apply orderly_app; [exact (du_order _ _ _ _ _ D)|eauto|]. intros X. now apply begun_skip in Bg.
      * intros k l Ik. unfold request_of. cbn [asking]. rewrite Un, project_app, project_one. destruct (Nat.eqb_spec k i) as [->|Nk]; [|rewrite app_nil_r; exact (du_ask _ _ _ _ _ D _ _ Ik)]. rewrite (numbered_one _ _ _ _ _ Ik I). exact Sc.
  - injection N as <-. destruct (due_says Client wc y l Du (wy_due _ _ _ _ _ U)) as (x & E1 & Fx & Kx). apply (Go x E1); [destruct Kx as [->|(i & n & ->)]; split; discriminate|exact Fx|].
    intros E. pose proof (due_same _ _ _ _ _ E Kx) as Sm. split; [rewrite Sm; exact (du_order _ _ _ _ _ D)|]. split; [|destruct Kx as [->|(i & n & ->)]; exact Logic.I].
    unfold request_of. cbn [asking]. rewrite Sm. exact (du_ask _ _ _ _ _ D).
Qed.

(** ** The server says *)
Lemma server_piece_is jobs wc ws P Q f : Duo jobs wc ws P Q -> first_of (server_piece ws) (rev (seen (streams_of ws))) = Some f -> exists i j, In (i,j) (asks jobs) /\ job_ok j = true /\ stream i /\ view (streams_of ws) i = HalfRemote /\
  full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\
  ((reply_of Server i (w_seen ws) = [] /\ f = heading (w_out ws) (is_nil (rsp_body (reply_to j))) i (section_of (reply_to j))) \/
   (begun (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Server i (w_seen ws)) /\ chunk ws i (skipn (length (body (reply_of Server i (w_seen ws)))) (rsp_body (reply_to j))) = Some f)).
Proof.
  intros D E. apply first_some in E as (a0 & i & b0 & Sp & E & _). assert (Is : In i (seen (streams_of ws))) by (apply in_rev; rewrite Sp; apply in_or_app; right; now left).
  pose proof (du_plain_s _ _ _ _ _ D) as Pl. pose proof (pl_seen _ Pl _ Is) as Vi. pose proof (pl_view _ Pl i) as Ve.
  change (project i (half Local (w_seen ws))) with (reply_of Server i (w_seen ws)) in Ve. change (project i (half Remote (w_seen ws))) with (request_of Server i (w_seen ws)) in Ve.
  destruct (behind _ _ _ _ _ i (du_up _ _ _ _ _ D)) as (y & Y). change (request_of Client i (w_seen wc) = request_of Server i (w_seen ws) ++ y) in Y.
  assert (H : exists j, In (i,j) (asks jobs) /\ Script (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\ request_of Server i (w_seen ws) <> [] /\
     (reply_of Server i (w_seen ws) = [] \/ full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\ Script (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Server i (w_seen ws)))).
  { destruct (reply_of Server i (w_seen ws)) as [|u z] eqn:Rp.
    - assert (N : request_of Server i (w_seen ws) <> []) by (intros X; rewrite X in Ve; now apply Vi). destruct (request_of Server i (w_seen ws)) as [|v z] eqn:Rq; [now destruct N|]. destruct (project_in _ _ _ _ Rq) as (u' & Iu).
      destruct (cs_mine _ _ (we_shape _ _ _ (du_client _ _ _ _ _ D)) i u') as (j & I). { destruct (wy_read _ _ _ _ _ (du_up _ _ _ _ _ D)) as (ev & _ & S). rewrite S. apply in_or_app. now left. }
      exists j. split; [exact I|]. pose proof (du_ask _ _ _ _ _ D _ _ I) as K. rewrite Y in K. apply script_prefix in K. auto.
    - destruct (du_reply _ _ _ _ _ D i) as (j & I & F & S); [now rewrite Rp|]. exists j. split; [exact I|]. rewrite Rp in S. split; [right; right; exact F|]. split; [|auto]. destruct F as [[_ F]|(? & ? & F & _)]; rewrite F; discriminate. }
  destruct H as (j & I & Sq & Nq & Rp). destruct (ask_job _ _ _ _ _ _ _ D I) as (J & St & _). exists i,j. split; [exact I|]. split; [exact J|]. split; [exact St|].
  pose proof (script_head _ _ _ Sq Nq) as Hq. destruct (job_facts _ J) as (m & M & _ & _ & _ & Nc & Na). unfold server_piece in E. rewrite Hq, Nc, Na in E. cbn [andb] in E.
  destruct (view (streams_of ws) i) eqn:Vv; try discriminate. split; [reflexivity|].
  assert (En : ended (request_of Server i (w_seen ws)) = true).
  { unfold st_of in Ve. destruct (reply_of _ _ _), (request_of _ _ _); try discriminate; destruct (ended _), (ended _); try discriminate; reflexivity. }
  assert (Fq : full (ask_fields j) (content_of j) (request_of Server i (w_seen ws))) by (destruct Sq as [X|[X|X]]; [contradiction|rewrite (begun_open _ _ _ X) in En; discriminate|exact X]). split; [exact Fq|].
  unfold answer_piece in E. rewrite Hq, (proj2 (full_says _ _ _ Fq)) in E. change (decide (ask_fields j) (content_of j)) with (reply_to j) in E.
  assert (Ep : ended (reply_of Server i (w_seen ws)) = false).
  { unfold st_of in Ve. destruct (reply_of _ _ _) eqn:X; [reflexivity|]. rewrite En in Ve. destruct (ended (_ :: _)); [discriminate|reflexivity]. }
  destruct Rp as [Rp|[_ Sp']].
  - left. rewrite Rp in E |- *. cbn [skim] in E. injection E as <-. auto.
  - destruct Sp' as [X|[X|X]]; [left; rewrite X in E |- *; cbn [skim] in E; injection E as <-; auto| |rewrite (full_ended _ _ _ X) in Ep; discriminate].
    right. split; [exact X|]. destruct X as (cs & mo & X & _). rewrite X in E. rewrite (reply_skim _ _ _ _ M) in E. rewrite <- X in E. exact E.
Qed.
Theorem server_says jobs wc ws P Q f : Duo jobs wc ws P Q -> next_out Server [] ws = Some f -> exists x ws', f = put Server x /\ spoken x /\ fine x /\
  say_frames (length (octets_of f)) Server (judge Server) (octets_of f) ws = Some ws' /\ effect Server Local x ws ws' /\ Duo jobs wc ws' P (Q ++ [x]).
Proof.
  intros D N. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V. pose proof (du_server _ _ _ _ _ D) as W.
  destruct (said_well Server [] ws f ltac:(intros X; discriminate X) W N) as (ws' & S & W').
  assert (Go : forall x, f = put Server x -> spoken x -> fine x -> (effect Server Local x ws ws' -> (forall i f pl, x = Top i f pl -> view (streams_of ws) i <> Idle) /\ 
     (forall i, reply_of Server i (w_seen ws') = reply_of Server i (w_seen ws) \/ exists j, In (i,j) (asks jobs) /\ full (ask_fields j) (content_of j) (request_of Server i (w_seen ws)) /\ Script (section_of (reply_to j)) (rsp_body (reply_to j)) (reply_of Server i (w_seen ws'))) /\
     match x with Bulk i _ _ => view (streams_of ws) i <> Idle | _ => True end) ->
     exists x ws', f = put Server x /\ spoken x /\ fine x /\ say_frames (length (octets_of f)) Server (judge Server) (octets_of f) ws = Some ws' /\ effect Server Local x ws ws' /\ Duo jobs wc ws' P (Q ++ [x])).
  { intros x -> Sp Fx K. pose proof (say_effect _ _ _ _ _ _ _ _ V U Fx (proj1 Sp) S) as E. destruct (K E) as (K1 & K2 & K3). exists x,ws'. repeat (split; [solve [auto]|]).
    destruct Sp as [NH NB]. destruct (grown _ _ _ _ _ E) as (ev & _ & Gl). cbn [flip] in Gl.
    constructor; try exact (du_jobs _ _ _ _ _ D); try exact (du_client _ _ _ _ _ D); try exact (du_plain_c _ _ _ _ _ D); try exact (du_order _ _ _ _ _ D); try exact (du_ask _ _ _ _ _ D); try exact (du_bye_c _ _ _ _ _ D); try exact (du_open _ _ _ _ _ D); auto.
    - apply (plain_step _ _ _ _ _ E (du_plain_s _ _ _ _ _ D)). intros i f pl X Vi. destruct (K1 _ _ _ X Vi).
    - exact (b_says Client _ _ _ _ _ _ U (wy_due _ _ _ _ _ V) E NH).
    - now apply (a_says Server _ _ _ _ _ _ V E Fx NH).
    - intros i Ni. assert (Rq : request_of Server i (w_seen ws') = request_of Server i (w_seen ws)) by (unfold request_of; cbn [asking]; now rewrite Gl). rewrite Rq.
      destruct (K2 i) as [X|X]; [|exact X]. rewrite X in Ni |- *. exact (du_reply _ _ _ _ _ D i Ni).
    - intros l n I. apply other_in in I as [I|I]; [exact (du_bye_s _ _ _ _ _ D _ _ I)|now destruct (NB l n)].
    - rewrite (ef_received _ _ _ _ _ E NB). exact (du_limit _ _ _ _ _ D). }
  unfold next_out in N. destruct (w_due ws) as [|y l] eqn:Du.
  - destruct (server_piece_is _ _ _ _ _ _ D N) as (i & j & I & J & St & Vi & Fq & [(R0 & ->)|(Bg & C)]).
    + destruct (job_facts _ J) as (m & M & _). destruct (reply_facts _ _ M) as [Ft _]. destruct (ft_brief _ _ Ft) as [F1 F2]. destruct (block_fine Server (w_out ws) i (is_nil (rsp_body (reply_to j))) (section_of (reply_to j)) St ltac:(split; [exact F1|lia])) as (x & c & E1 & Ex & Fx & Dc).
      apply (Go x E1); [subst x; split; discriminate|exact Fx|]. subst x. intros E. pose proof (units _ _ _ _ _ E) as (fs & c' & Dc' & Un). cbn [ctx] in Dc'. rewrite Dc in Dc'. injection Dc' as <- <-.
      assert (Rs : forall k, reply_of Server k (w_seen ws') = reply_of Server k (w_seen ws) ++ if k =? i then [Head (is_nil (rsp_body (reply_to j))) (section_of (reply_to j))] else []) by (intros k; unfold reply_of; cbn [replying]; now rewrite Un, project_app, project_one).
      split; [intros k f pl [= <- _ _]; rewrite Vi; discriminate|]. split; [|exact Logic.I]. intros k. rewrite (Rs k). destruct (Nat.eqb_spec k i) as [->|Nk]; [|left; apply app_nil_r].
      right. exists j. split; [exact I|]. split; [exact Fq|]. rewrite R0. apply script_top.
    + destruct (chunk_is _ _ _ _ C) as (_ & Rm & Rl & Ef). destruct (script_chunk _ _ _ _ Bg Rm) as (Sc & Nd & Ln & _).
      apply (Go (Bulk _ _ _) Ef); [split; discriminate|split; [exact St|split; [lia|exact Nd]]|]. intros E. pose proof (units _ _ _ _ _ E) as Un. cbn [half] in Un.
      assert (Rs : forall k, reply_of Server k (w_seen ws') = reply_of Server k (w_seen ws) ++ if k =? i then event_of (Payload (length (skipn (length (body (reply_of Server i (w_seen ws)))) (rsp_body (reply_to j))) <=? room ws i) (firstn (room ws i) (skipn (length (body (reply_of Server i (w_seen ws)))) (rsp_body (reply_to j)))) 0) else []) by (intros k; unfold reply_of; cbn [replying]; now rewrite Un, project_app, project_one).
      split; [discriminate|]. split; [|rewrite Vi; discriminate]. intros k. rewrite (Rs k). destruct (Nat.eqb_spec k i) as [->|Nk]; [|left; apply app_nil_r].
      right. exists j. split; [exact I|]. split; [exact Fq|]. exact Sc.
  - injection N as <-. destruct (due_says Server ws y l Du (wy_due _ _ _ _ _ V)) as (x & E1 & Fx & Kx). apply (Go x E1); [destruct Kx as [->|(i & n & ->)]; split; discriminate|exact Fx|].
    intros E. pose proof (due_same _ _ _ _ _ E Kx) as Sm. split; [destruct Kx as [->|(i & n & ->)]; discriminate|]. split; [|destruct Kx as [->|(i & n & ->)]; exact Logic.I].
    intros i. left. unfold reply_of. cbn [replying]. now rewrite Sm.
Qed.

(** ** The last word of the client *)
Lemma bye_same who app l n w w' : observe who app Local (top_of (put who (Bye l n))) (load_of (put who (Bye l n))) w = Some w' -> w_part_out w = None -> w' = w.
Proof.
  intros O P. apply observed in O as [_ (f & c & it & os & T & St & Se & S & Sn & G & _) Pt Fl _].
  cbn [put top_of head_of E.to_block E.kind Z.eqb Pos.eqb E.sid Z.to_nat] in T. injection T as <-. rewrite P in St. cbn [HFH2Frames.step] in St. injection St as <- Po <-.
  cbn [seen_as put top_of head_of E.kind Z.eqb Pos.eqb remote] in S. destruct (candid _ _ _); [|discriminate]. injection S as <-. cbn [goes] in G. injection G as G. rewrite app_nil_r in Sn.
  unfold settle in Se. cbn [put top_of head_of E.kind Z.eqb Pos.eqb] in Se. destruct (C.started _); [|discriminate]. injection Se as Q1 Q2 Q3 Q4.
  change (D.run (w_flow w) [D.Frame D.Out (top_of (put who (Bye l n))) (load_of (put who (Bye l n)))] = D.Fine (w_flow w')) in Fl. rewrite still_flow in Fl by reflexivity. injection Fl as Fl.
  destruct w, w'. cbn in *. congruence.
Qed.
Theorem client_leaves jobs wc ws P Q : Duo jobs wc ws P Q -> farewell Client 0 wc = put Client (Bye 0 0) /\
  say_frames (length (octets_of (farewell Client 0 wc))) Client (judge Client) (octets_of (farewell Client 0 wc)) wc = Some wc /\ Duo jobs wc ws (P ++ [Bye 0 0]) Q.
Proof.
  intros D. pose proof (du_up _ _ _ _ _ D) as U. pose proof (du_down _ _ _ _ _ D) as V. pose proof (du_client _ _ _ _ _ D) as W.
  assert (L : last_seen Client (streams_of wc) = 0%Z).
  { unfold last_seen. replace (filter _ _) with (@nil nat); [reflexivity|]. symmetry. pose proof (cs_seen _ _ (we_shape _ _ _ W)) as Cs. induction (seen (streams_of wc)) as [|i l IH]; [reflexivity|]. cbn [filter].
    destruct (Cs i (or_introl eq_refl)) as (j & I). rewrite (proj2 (proj2 (ask_job _ _ _ _ _ _ _ D I))). cbn [same_end negb]. apply IH. intros k K. apply Cs. now right. }
  assert (E : farewell Client 0 wc = put Client (Bye 0 0)) by (unfold farewell; now rewrite L). split; [exact E|].
  destruct (farewell_said Client jobs wc 0 W ltac:(lia)) as (w' & S & _). assert (Fb : fine (Bye 0 0)) by (cbn; lia).
  assert (S' := S). rewrite E in S'. destruct (put_reads Client _ [] Fb) as (_ & _ & _ & R). rewrite R in S'. pose proof (bye_same _ _ _ _ _ _ S' (proj2 (wy_free _ _ _ _ _ U))) as ->.
  split; [exact S|]. rewrite E in S. pose proof (say_effect _ _ _ _ _ _ _ _ U V Fb ltac:(discriminate) S) as Ef.
  destruct D. constructor; auto.
  - exact (a_says Client _ _ _ _ _ _ U Ef Fb ltac:(discriminate) Logic.I).
  - exact (b_says Server _ _ _ _ _ _ V (wy_due _ _ _ _ _ U) Ef ltac:(discriminate)).
  - intros l n I. apply other_in in I as [I|[= -> _]]; [eauto|reflexivity].
Qed.

(** ** The start *)
Lemma fresh_plain w : w_seen w = [] -> w_snap w = HFH2AuditSession.start -> w_flow w = D.fresh -> Plain w.
Proof. intros A B C. constructor; unfold streams_of; rewrite ?A, ?B, ?C; cbn; try reflexivity; tauto. Qed.
Lemma fresh_way who a b : w_seen a = [] -> w_seen b = [] -> w_out a = w_in b -> w_part_in a = None -> w_part_out a = None -> C.started (w_ctl a) = true ->
  C.received (w_ctl b) = false -> C.effective (w_ctl b) = HFH2ControlSettings.initial -> (exists v, C.awaiting (w_ctl b) = [v] /\ HFH2Compression.limit v = 4096%N) ->
  w_due a = [] -> w_due b = [] -> w_flow a = D.fresh -> Way who a b [Hello] [Hello].
Proof.
  intros A B Cx P1 P2 S R Ef (v & Aw & Lv) Da Db Fl. constructor; rewrite ?A, ?B, ?Da, ?Db, ?Aw, ?Fl, ?R; auto.
  - repeat constructor.
  - exists []. rewrite Cx. auto.
  - split; [exact Ef|]. exists []. auto.
  - repeat split; try (cbn; lia).
  - intros j [->|[]]. reflexivity.
Qed.
Lemma started_as who : option_map k_watch (say who (judge who) (octets_of (settings_frame who)) (blank_link who (match who with Server => true | Client => false end))) =
  Some (Watch HFH2AuditSession.start [] D.fresh (C.publish C.fresh (peer (terms who))) HFHpack.initial HFHpack.initial None None []).
Proof. destruct who; vm_compute; reflexivity. Qed.
Theorem start_duo jobs : jobs_fine jobs -> exists kc ks, say Client (judge Client) (octets_of (settings_frame Client)) (blank_link Client false) = Some kc /\
  say Server (judge Server) (octets_of (settings_frame Server)) (blank_link Server true) = Some ks /\ Duo jobs (k_watch kc) (k_watch ks) [Hello] [Hello] /\
  k_rest kc = [] /\ k_rest ks = [] /\ k_magic kc = false /\ k_magic ks = true /\ k_heard kc = [] /\ k_heard ks = [].
Proof.
  intros J. destruct (opening Client) as (kc & Sc & A1 & A2 & A3 & A4 & A5 & A6 & A7 & _). destruct (opening Server) as (ks & Ss & B1 & B2 & B3 & B4 & B5 & B6 & B7 & _). exists kc,ks. split; [exact Sc|]. split; [exact Ss|].
  destruct (say_fields _ _ _ _ _ Sc) as (H1 & _ & _ & H2 & H3). destruct (say_fields _ _ _ _ _ Ss) as (G1 & _ & _ & G2 & G3). split; [|repeat split; assumption].
  assert (Cc : C.received (w_ctl (k_watch kc)) = false /\ C.effective (w_ctl (k_watch kc)) = HFH2ControlSettings.initial /\ (exists v, C.awaiting (w_ctl (k_watch kc)) = [v] /\ HFH2Compression.limit v = 4096%N) /\ w_in (k_watch kc) = HFHpack.initial /\ w_out (k_watch kc) = HFHpack.initial).
  { pose proof (started_as Client) as E. cbn iota in E. rewrite Sc in E. injection E as ->. repeat split. eexists. split; reflexivity. }
  assert (Cs : C.received (w_ctl (k_watch ks)) = false /\ C.effective (w_ctl (k_watch ks)) = HFH2ControlSettings.initial /\ (exists v, C.awaiting (w_ctl (k_watch ks)) = [v] /\ HFH2Compression.limit v = 4096%N) /\ w_in (k_watch ks) = HFHpack.initial /\ w_out (k_watch ks) = HFHpack.initial).
  { pose proof (started_as Server) as E. cbn iota in E. rewrite Ss in E. injection E as ->. repeat split. eexists. split; reflexivity. }
  destruct Cc as (C1 & C2 & C3 & C4 & C5), Cs as (D1 & D2 & D3 & D4 & D5).
  constructor; try exact J.
  - now apply blank_well.
  - now apply blank_well.
  - now apply fresh_plain.
  - now apply fresh_plain.
  - apply fresh_way; auto. congruence.
  - apply fresh_way; auto. congruence.
  - rewrite A1. intros [|] ? ? ? X; discriminate X.
  - intros i j _. left. unfold request_of. now rewrite A1.
  - intros i N. destruct N. unfold reply_of. now rewrite B1.
  - intros l n [X|[]]. discriminate X.
  - intros l n [X|[]]. discriminate X.
  - now rewrite A2.
  - rewrite B2. cbn. lia.
Qed.
