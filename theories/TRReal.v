(** * SD-TR: the candidates on RT's executions (TR33)

    [TRGround]'s record is true by a condition on its runs.  Here that is
    proved of an HTTP system: a client that speaks HTTP/2, a gateway that
    may choose any answer, an HTTP/1.1 origin, cut octet by octet, with
    resets, closed connections and answers of the gateway's own
    ([RTSys], [RTAbort]).

    - [real_run]: every execution is a run of [TRGround] in which nothing
      is put on a stream but what the record says, and its record is the
      facts of that execution ([TREarly.all_facts]), in their order.  Not
      assumed: which octets are whose comes from [RTSys]'s own account.
    - [real_bound]: every request that this origin reads is read as it was
      written, whatever the gateway chose: [BoundaryOK].
    - [real_judge]: [Judge] accepts exactly the executions in which no
      response was misdelivered, by [TRRun.Misdelivered], which knows no
      judge.  [real_right]: with each exchange sent on at most once, these
      are exactly the ones that are [Right].
    - [real_examples]: executions that end, that are given up half-way and
      whose origin closes the connection, right and wrong.  The wrong ones
      are [BoundaryOK] and not [Right].

    This origin answers a request when it has read it all.  Answers before
    that, and origins that misread, are not among these executions. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RefH2Watch RefH2Run RTSys RTObs RTAbort RTSettled RTGen RTHops RTProxy TRMach TRRun TREarly TRGround TRConsume TRBound TRPlace.
From FvHttp Require RTEx.
Import ListNotations.
Import (notations) RTSys.
Local Abbreviation len := List.length.
Local Abbreviation pi r := (st_pipe r 0).
Local Abbreviation ans r := (f_ans (gather (st_log r))).

Lemma chain_end l : forall a b c, chain a l b -> chain a l c -> b = c.
Proof. induction l as [|[j [x y]] l IH]; cbn; intros a b c; [congruence|]. intros (_ & _ & H) (_ & _ & H'). exact (IH _ _ _ H H'). Qed.
Lemma chain_app l l' : forall a b, chain a (l ++ l') b <-> exists c, chain a l c /\ chain c l' b.
Proof.
  induction l as [|[j [x y]] l IH]; intros a b; cbn [app chain]; [split; [eauto|now intros (c & -> & H)]|]. split.
  - intros (E & L & H). apply IH in H as (c & H & H'). eauto 6.
  - intros (c & (E & L & H) & H'). split; [exact E|]. split; [exact L|]. apply IH. eauto.
Qed.
Lemma chain_more l j a b c N : chain 0 l c -> chain 0 (l ++ [(j, (a, b))]) N -> a = c /\ a <= b /\ N = b.
Proof. intros H H'. apply chain_app in H' as (c' & H1 & -> & L & ->). rewrite (chain_end _ _ _ _ H H1). auto. Qed.
Lemma chain_new l j a b : chain 0 l a -> a <= b -> chain 0 (l ++ [(j, (a, b))]) b.
Proof. intros H L. apply chain_app. exists a. cbn. auto. Qed.
Lemma chain_up l : forall a b, chain a l b -> a <= b.
Proof. induction l as [|[j [x y]] l IH]; cbn; intros a b; [lia|]. intros (-> & L & H). apply IH in H. lia. Qed.
Lemma chain_ahead l z a b c : chain a l b -> chain a (l ++ z) c -> b <= c.
Proof. intros H H'. apply chain_app in H' as (b' & H1 & H2). rewrite (chain_end _ _ _ _ H H1). exact (chain_up _ _ _ H2). Qed.
Lemma chain_within l : forall a b, chain a l b -> forall n j x y, nth_error l n = Some (j, (x, y)) -> a <= x /\ y <= b.
Proof.
  induction l as [|[j [x y]] l IH]; intros a b H n j' x' y' E; [destruct n; discriminate E|]. destruct H as (-> & L & H). pose proof (chain_up _ _ _ H). destruct n; cbn in E; [injection E as <- <- <-; lia|]. destruct (IH _ _ H _ _ _ _ E). lia.
Qed.

Definition sizes (l : list (nat * span)) : list (nat * nat) := map (fun q => (fst (snd q), snd (snd q) - fst (snd q))) l.
(** What the run has come to, for the events [t] and the answers settled. *)
Record Sim (t : list event) (S : nat -> Prop) (r : state) : Prop := {
  w_up : chain 0 (fwds t) (len (p_up (pi r)));
  w_pos : chain 0 (takes t) (p_pos (pi r));
  w_back : chain 0 (saids t) (len (p_back (pi r)));
  w_hpos : chain 0 (gots t) (p_hpos (pi r));
  w_ahead : p_hpos (pi r) <= len (p_back (pi r));
  w_eps : p_eps (pi r) = sizes (takes t);
  w_heard : p_heard (pi r) = map snd (gots t);
  w_else : forall c, c <> 0 -> p_eps (st_pipe r c) = [];
  w_sent : forall i j a b, In (EFwd i j a b) t -> In (Sent i 0 a b) (st_log r);
  w_ans : forall i, S i -> is_in (by_nat i (ans r)) = true;
  w_of : forall i c k, by_nat i (ans r) = Some (Of c k) -> c = 0 /\ k < len (gots t) }.
Definition To (r r' : state) (l : list fact) : Prop := exists e, play true r e = Some r' /\ st_log r' = st_log r ++ l.
Lemma to_none r : To r r [].
Proof. exists []. split; [reflexivity|now rewrite app_nil_r]. Qed.
Lemma play_two h e e' : forall r, play h r (e ++ e') = match play h r e with Some r' => play h r' e' | None => None end.
Proof. induction e as [|x e IH]; intros r; [reflexivity|]. cbn [app play]. destruct (negb h || true_put r x); [|reflexivity]. destruct (does r x); [apply IH|reflexivity]. Qed.
Lemma to_on r r1 r2 l l' : To r r1 l -> To r1 r2 l' -> To r r2 (l ++ l').
Proof. intros (e & P & E) (e' & P' & E'). exists (e ++ e'). split; [now rewrite play_two, P|]. now rewrite E', E, app_assoc. Qed.
Lemma to_one r x r' l : true_put r x = true -> does r x = Some r' -> st_log r' = st_log r ++ l -> To r r' l.
Proof. intros T D E. exists [x]. cbn [play negb orb]. rewrite T, D. auto. Qed.
Lemma to_run r r' l : Run true r -> To r r' l -> Run true r'.
Proof. intros R (e & P & _). exact (play_run _ _ _ _ R P). Qed.

Lemma ans_kept r l (S : nat -> Prop) t : (forall i, S i -> is_in (by_nat i (ans r)) = true) -> (forall i c k, by_nat i (ans r) = Some (Of c k) -> c = 0 /\ k < len (gots t)) ->
  f_ans (gather (st_log r ++ l)) = ans r -> (forall i, S i -> is_in (by_nat i (f_ans (gather (st_log r ++ l)))) = true) /\ forall i c k, by_nat i (f_ans (gather (st_log r ++ l))) = Some (Of c k) -> c = 0 /\ k < len (gots t).
Proof. intros A B ->. auto. Qed.
(** Something that settles nothing. *)
Definition mute (x : fact) : bool := match x with Use _ _ _ | Swap _ _ _ | Own _ => false | _ => true end.
Lemma ans_mute p l : forallb mute l = true -> f_ans (gather (p ++ l)) = f_ans (gather p).
Proof.
  induction l as [|x l IH] using rev_ind; [now rewrite app_nil_r|]. rewrite forallb_app. intros H. apply andb_true_iff in H as [H X]. rewrite app_assoc, gather_snoc, <- (IH H). destruct (gather (p ++ l)). now destruct x.
Qed.
Lemma ans_settle p i x v : (x = Own i /\ v = Mine_) \/ (exists c n, x = Use i c n /\ v = Of c n) \/ (exists c n, x = Swap i c n /\ v = Mine_) -> f_ans (gather (p ++ [x])) = f_ans (gather p) ++ [(i, v)].
Proof. intros [(-> & ->)|[(c & n & -> & ->)|(c & n & -> & ->)]]; rewrite gather_snoc; now destruct (gather p). Qed.

(** ** One event *)
Section Step.
Variables (jobs : list job) (t es : list event) (y' : core) (S : nat -> Prop) (r : state).
Hypothesis X' : Reach jobs (t ++ es) y'.
Hypothesis M : Sim t S r.
Let F' : Facts (t ++ es) y' := proj1 (exec_facts _ _ _ X').
Let L' : level (t ++ es) y' := same_places _ _ _ X'.
Definition shape (es : list event) : Prop := es = [] \/ (exists e, es = [e] /\ match e with ETake _ _ _ | ESaid _ _ _ => False | _ => True end) \/ exists j a b c d, es = [ETake j a b; ESaid j c d].

Lemma settle_sim i x a v : es = [x] -> settles [x] = [i] -> fwds [x] = [] -> takes [x] = [] -> saids [x] = [] -> gots [x] = [] -> true_put r a = true ->
  (forall f o l q, does (St f o l q) a = Some (St f o (l ++ as_facts (Ev x)) q)) -> (forall p, f_ans (gather (p ++ as_facts (Ev x))) = f_ans (gather p) ++ [(i, v)]) -> (forall c k, v = Of c k -> c = 0 /\ k < len (gots t)) ->
  exists r', To r r' (as_facts (Ev x)) /\ st_out r' = st_out r /\ Sim (t ++ es) (fun k => S k \/ In k (settles es)) r'.
Proof.
  intros -> Se Z1 Z2 Z3 Z4 T D A V. destruct r as [f o l q] eqn:Er. exists (St f o (l ++ as_facts (Ev x)) q). split; [exact (to_one _ _ _ _ T (D _ _ _ _) eq_refl)|]. split; [reflexivity|].
  destruct M as [M1 M2 M3 M4 Ma M5 M6 M7 M8 M9 M10]. cbn [st_pipe st_log] in *. unfold fwds, takes, saids, gots in *. constructor; cbn [st_pipe st_log]; unfold fwds, takes, saids, gots; rewrite ?flat_map_app, ?Z1, ?Z2, ?Z3, ?Z4, ?app_nil_r; auto.
  - intros i' j a' b I. apply in_or_app. apply in_app_or in I as [I|[I|[]]]; [left; eauto|]. subst x. discriminate Z1.
  - rewrite Se. intros k H. rewrite A, by_nat_more. destruct (by_nat k (f_ans (gather l))) eqn:E; [reflexivity|]. destruct H as [H|[<-|[]]]; [apply M9 in H; rewrite E in H; discriminate H|now rewrite Nat.eqb_refl].
  - intros k c n. rewrite A, by_nat_more. destruct (by_nat k (f_ans (gather l))) eqn:E; [intros [= ->]; exact (M10 _ _ _ E)|]. destruct (i =? k); [|discriminate]. intros [= H]. exact (V _ _ H).
Qed.
Lemma num_got i n : es = [ERelay i n] -> n < len (gots t).
Proof.
  intros E. assert (I : In (ERelay i n) (t ++ es)) by (rewrite E; apply in_elt). apply (fa_true _ _ F') in I. cbn [true_of] in I. destruct I as (q & a & v & I & _). apply (got_num _ _ _ X') in I. rewrite E in I. unfold gots in I. rewrite flat_map_app, app_nil_r in I. fold (gots t) in I.
  pose proof (proj1 (fa_gots _ _ F')) as K. rewrite E in K. unfold gots in K. rewrite flat_map_app, app_nil_r in K. fold (gots t) in K. pose proof (f_equal (@len _) K) as Kl. rewrite length_map, length_seq in Kl. rewrite K, <- Kl in I. apply in_seq in I. lia.
Qed.
Theorem step_sim : shape es -> exists r', To r r' (all_facts (map Ev es)) /\ st_out r' = st_out r /\ Sim (t ++ es) (fun i => S i \/ In i (settles es)) r'.
Proof.
  intros [E|[(x & E & Ne)|(j & a & b & c & d & E)]].
  - rewrite E, app_nil_r. exists r. split; [apply to_none|]. split; [reflexivity|]. destruct M. constructor; auto. intros i [H|[]]. auto.
  - destruct x as [i j a b|j a b|j a b|n a b|i n|i|i n]; try contradiction; clear Ne.
    + pose proof (proj2 (fa_fwds _ _ F')) as C. pose proof (fwds_full _ _ F' j a b) as Fu. rewrite E in C, Fu. unfold fwds in C, Fu. rewrite flat_map_app in C, Fu. destruct (chain_more _ _ _ _ _ _ (w_up _ _ _ M) C) as (Ea & Lab & _). specialize (Fu ltac:(apply in_elt)). cbn [fst snd] in Fu.
      rewrite E. destruct r as [f o l q] eqn:Er. eexists. split; [apply (to_one _ (Write i 0 (b - a))); [reflexivity|cbn [does]; rewrite (proj2 (Nat.ltb_lt 0 (b - a))) by lia; reflexivity|cbn [st_log map all_facts flat_map as_facts app]; do 4 f_equal; cbn in Ea; [lia|cbn in *; lia]]|]. split; [reflexivity|].
      destruct M as [M1 M2 M3 M4 Ma M5 M6 M7 M8 M9 M10]. cbn [st_pipe st_log] in *. unfold fwds, takes, saids, gots in *. constructor; cbn [st_pipe st_log]; unfold fwds, takes, saids, gots; rewrite ?flat_map_app; cbn [flat_map]; rewrite ?app_nil_r, ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard]; auto.
      * rewrite length_app, repeat_length. replace (_ + _) with b by lia. rewrite Ea. apply chain_new; [exact M1|lia].
      * intros k Nk. rewrite (set_other _ _ _ _ Nk). auto.
      * intros i' j' a' b' I. apply in_or_app. apply in_app_or in I as [I|[I|[]]]; [left; eauto|]. injection I as <- <- <- <-. right. left. f_equal; lia.
      * intros k [H|[]]. rewrite ans_mute by reflexivity. auto.
      * intros k c n. rewrite ans_mute by reflexivity. apply M10.
    + pose proof (proj2 (fa_gots _ _ F')) as C. pose proof (gots_full _ _ F' n a b) as Fu. pose proof (proj1 (fa_gots _ _ F')) as Nu. pose proof (proj2 (fa_saids _ _ F')) as C2. destruct (lv_r _ _ L') as (z & Z). rewrite Z in C2. pose proof (chain_ahead _ _ _ _ _ C C2) as Ah.
      assert (Sa : chain 0 (gots (t ++ es) ++ z) (len (p_back (pi r)))).
      { rewrite <- Z, E. unfold saids. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. exact (w_back _ _ _ M). }
      rewrite (chain_end _ _ _ _ C2 Sa) in Ah. clear C2 Sa Z.
      rewrite E in C, Fu, Nu. unfold gots in C, Fu, Nu. rewrite flat_map_app in C, Fu, Nu. destruct (chain_more _ _ _ _ _ _ (w_hpos _ _ _ M) C) as (Ea & Lab & Eb). specialize (Fu ltac:(apply in_elt)). cbn [fst snd] in Fu. rewrite Eb in Ah.
      assert (En : n = len (p_heard (pi r))).
      { rewrite (w_heard _ _ _ M), length_map. cbn [flat_map] in Nu. rewrite map_app in Nu. pose proof (f_equal (@len _) Nu) as K. rewrite length_app, length_map, length_seq in K. cbn in K. rewrite <- K, seq_app in Nu. cbn in Nu. apply app_inj_tail in Nu as [_ Nu]. unfold gots. exact Nu. }
      rewrite E. destruct r as [f o l q] eqn:Er. eexists. split; [apply (to_one _ (Hear 0 (b - a))); [reflexivity|cbn [does]; cbn [st_pipe] in *; rewrite (proj2 (Nat.ltb_lt 0 (b - a))) by lia; rewrite (proj2 (Nat.leb_le _ _)) by lia; reflexivity|cbn [st_log map all_facts flat_map as_facts app]; cbn in *; do 2 f_equal; f_equal; lia]|]. split; [reflexivity|].
      destruct M as [M1 M2 M3 M4 Ma M5 M6 M7 M8 M9 M10]. cbn [st_pipe st_log] in *. unfold fwds, takes, saids, gots in *. constructor; cbn [st_pipe st_log]; unfold fwds, takes, saids, gots; rewrite ?flat_map_app; cbn [flat_map]; rewrite ?app_nil_r, ?set_same; cbn [p_up p_pos p_eps p_back p_hpos p_heard]; auto.
      * replace (_ + _) with b by lia. rewrite Ea. apply chain_new; [exact M4|lia].
      * lia.
      * rewrite map_app, M6. cbn. do 3 f_equal; lia.
      * intros k Nk. rewrite (set_other _ _ _ _ Nk). auto.
      * intros i' j' a' b' I. apply in_or_app. apply in_app_or in I as [I|[I|[]]]; [left; eauto|discriminate I].
      * intros k [H|[]]. rewrite ans_mute by reflexivity. auto.
      * intros k c m. rewrite ans_mute by reflexivity. intros H. apply M10 in H. rewrite length_app. lia.
    + rewrite E. cbn [map all_facts flat_map]. rewrite app_nil_r, <- E. apply (settle_sim i (ERelay i n) (Pick i 0 n) (Of 0 n) E); try reflexivity.
      * intros p. apply ans_settle. eauto 6.
      * intros c k [= <- <-]. split; [reflexivity|exact (num_got i n E)].
    + rewrite E. cbn [map all_facts flat_map]. rewrite app_nil_r, <- E. apply (settle_sim i (EOwn i) (Make i) Mine_ E); try reflexivity; [intros p; apply ans_settle; auto|discriminate].
    + rewrite E. cbn [map all_facts flat_map]. rewrite app_nil_r, <- E. apply (settle_sim i (EReplace i n) (Change i 0 n) Mine_ E); try reflexivity; [intros p; apply ans_settle; eauto 6|discriminate].
  - pose proof (proj2 (fa_takes _ _ F')) as C. pose proof (takes_full _ _ F' j a b) as Fu. pose proof (proj1 (fa_takes _ _ F')) as Nu. pose proof (proj2 (fa_fwds _ _ F')) as C2. destruct (lv_q _ _ L') as (z & Z). rewrite Z in C2. pose proof (chain_ahead _ _ _ _ _ C C2) as Ah.
    assert (Sa : chain 0 (takes (t ++ es) ++ z) (len (p_up (pi r)))).
    { rewrite <- Z, E. unfold fwds. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. exact (w_up _ _ _ M). }
    rewrite (chain_end _ _ _ _ C2 Sa) in Ah. clear C2 Sa Z.
    pose proof (proj2 (fa_saids _ _ F')) as D. pose proof (saids_full _ _ F' j c d) as Gu.
    rewrite E in C, Fu, Nu, D, Gu. unfold takes, saids in C, Fu, Nu, D, Gu. rewrite flat_map_app in C, Fu, Nu, D, Gu. destruct (chain_more _ _ _ _ _ _ (w_pos _ _ _ M) C) as (Ea & Lab & Eb). destruct (chain_more _ _ _ _ _ _ (w_back _ _ _ M) D) as (Ec & Lcd & Ed).
    specialize (Fu ltac:(apply in_elt)). specialize (Gu ltac:(apply in_elt)). cbn [fst snd] in Fu, Gu. rewrite Eb in Ah.
    assert (En : j = len (p_eps (pi r))).
    { rewrite (w_eps _ _ _ M). unfold sizes. rewrite length_map. cbn [flat_map] in Nu. rewrite map_app in Nu. pose proof (f_equal (@len _) Nu) as K. rewrite length_app, length_map, length_seq in K. cbn in K. rewrite <- K, seq_app in Nu. cbn in Nu. apply app_inj_tail in Nu as [_ Nu]. unfold takes. exact Nu. }
    clear C D Nu Lab Lcd Eb Ed.
    rewrite E. destruct r as [f o l q] eqn:Er. cbn [st_pipe] in *.
    set (p := Pipe (p_up (f 0)) b (p_eps (f 0) ++ [(a, b - a)]) (p_back (f 0)) (p_hpos (f 0)) (p_heard (f 0))).
    set (p' := Pipe (p_up p) b (p_eps p) (p_back p ++ repeat (slice a (b - a) (p_up p)) (d - c)) (p_hpos p) (p_heard p)).
    exists (St (set (set f 0 p) 0 p') o (l ++ [Began 0 j a; Consumed 0 j b; Answered 0 j c d]) (q ++ [((0, (c, d)), b - a)])).
    split; [|split; [reflexivity|]].
    + cbn [map all_facts flat_map as_facts app]. change [Began 0 j a; Consumed 0 j b; Answered 0 j c d] with ([Began 0 j a] ++ [Consumed 0 j b] ++ [Answered 0 j c d]).
      apply (to_on _ (St (set f 0 p) o (l ++ [Began 0 j a]) q)); [apply (to_one _ (Begin 0 (b - a))); [reflexivity| |reflexivity]|].
      { cbn [does]. rewrite (proj2 (Nat.ltb_lt 0 (b - a))) by lia. rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. unfold p. rewrite <- Ea, <- En. replace (a + (b - a)) with b by lia. reflexivity. }
      apply (to_on _ (St (set f 0 p) o ((l ++ [Began 0 j a]) ++ [Consumed 0 j b]) q)); [apply (to_one _ (End 0)); [reflexivity| |reflexivity]|].
      { cbn [does]. rewrite set_same. unfold p. cbn [p_eps p_pos]. rewrite length_app. cbn [len]. rewrite Nat.add_1_r, <- En. reflexivity. }
      apply (to_one _ (Say 0 j (d - c))); [reflexivity| |cbn [st_log]; now rewrite <- !app_assoc].
      cbn [does]. rewrite set_same. assert (N : nth_error (p_eps p) j = Some (a, b - a)) by (unfold p; cbn [p_eps]; rewrite nth_error_app2, En, Nat.sub_diag by lia; reflexivity). rewrite N. rewrite (proj2 (Nat.ltb_lt 0 (d - c))) by lia. unfold p', p. cbn [p_up p_pos p_eps p_back p_hpos p_heard]. rewrite <- !app_assoc. cbn [app]. cbn in Ec. rewrite <- Ec. replace (c + (d - c)) with d by lia. reflexivity.
    + destruct M as [M1 M2 M3 M4 Ma M5 M6 M7 M8 M9 M10]. cbn [st_pipe st_log] in *. unfold fwds, takes, saids, gots in *. constructor; cbn [st_pipe st_log]; unfold fwds, takes, saids, gots; rewrite ?flat_map_app; cbn [flat_map]; rewrite ?app_nil_r, ?set_same; cbn [p' p p_up p_pos p_eps p_back p_hpos p_heard]; auto.
      * apply chain_new; [now rewrite Ea|lia].
      * rewrite length_app, repeat_length. replace (_ + _) with d by lia. apply chain_new; [now rewrite Ec|lia].
      * rewrite length_app. lia.
      * rewrite M5. unfold sizes. now rewrite map_app.
      * intros k Nk. rewrite !(set_other _ _ _ _ Nk). auto.
      * intros i' j' a' b' I. apply in_or_app. apply in_app_or in I as [I|[I|[I|[]]]]; [left; eauto|discriminate I|discriminate I].
      * intros k [H|[]]. rewrite ans_mute by reflexivity. auto.
      * intros k n m. rewrite ans_mute by reflexivity. apply M10.
Qed.
End Step.

(** ** Stops, answers of its own, and what is put on the streams *)
Lemma sim_log t S (S' : nat -> Prop) f o l q o' l' : Sim t S (St f o l q) -> (forall i, S' i -> is_in (by_nat i (f_ans (gather (l ++ l')))) = true) -> (forall i c k, by_nat i (f_ans (gather (l ++ l'))) = Some (Of c k) -> c = 0 /\ k < len (gots t)) -> Sim t S' (St f o' (l ++ l') q).
Proof. intros [M1 M2 M3 M4 Ma M5 M6 M7 M8 M9 M10] A B. constructor; auto. intros i j a b I. apply in_or_app. left. exact (M8 _ _ _ _ I). Qed.
Lemma stops_sim t S mid : forallb stops mid = true -> forall r, Sim t S r -> exists r', To r r' (all_facts mid) /\ st_out r' = st_out r /\ Sim t S r'.
Proof.
  induction mid as [|x mid IH]; intros H r M; [exists r; split; [apply to_none|auto]|]. cbn [forallb] in H. apply andb_true_iff in H as [X H]. destruct r as [f o l q].
  assert (M1 : Sim t S (St f o (l ++ [Halt]) q)) by (apply (sim_log _ _ _ _ _ _ _ _ _ M); intros i; rewrite ans_mute by reflexivity; [exact (w_ans _ _ _ M i)|exact (w_of _ _ _ M i)]).
  destruct (IH H _ M1) as (r' & T & O & M'). exists r'. split; [|split; [exact O|exact M']]. change (x :: mid) with ([x] ++ mid). unfold all_facts. rewrite flat_map_app. apply (to_on _ (St f o (l ++ [Halt]) q)); [|exact T].
  replace (flat_map as_facts [x]) with [Halt] by (destruct x as [e|[i|i n]|i|w i| |i]; try discriminate X; reflexivity). now apply (to_one _ Stop).
Qed.
Lemma own_sim t S r i : Sim t S r -> exists r', To r r' [Own i] /\ st_out r' = st_out r /\ Sim t (fun k => S k \/ k = i) r'.
Proof.
  destruct r as [f o l q]. intros M. exists (St f o (l ++ [Own i]) q). split; [now apply (to_one _ (Make i))|]. split; [reflexivity|]. pose proof (w_ans _ _ _ M) as A. pose proof (w_of _ _ _ M) as B. cbn [st_log] in *.
  apply (sim_log _ _ _ _ _ _ _ _ _ M); intros k; rewrite (ans_settle l i (Own i) Mine_) by auto; rewrite by_nat_more.
  - intros H. destruct (by_nat k (f_ans (gather l))) eqn:E; [reflexivity|]. destruct H as [H|Ek]; [apply A in H; rewrite E in H; discriminate H|subst k; now rewrite Nat.eqb_refl].
  - intros c n. destruct (by_nat k (f_ans (gather l))) eqn:E; [intros [= ->]; exact (B _ _ _ E)|]. destruct (i =? k); discriminate.
Qed.
Lemma sim_weak t (S S' : nat -> Prop) r : (forall i, S' i -> S i) -> Sim t S r -> Sim t S' r.
Proof. intros H [M1 M2 M3 M4 Ma M5 M6 M7 M8 M9 M10]. constructor; auto. Qed.
(** Something of a response is shown wherever a response was chosen. *)
Definition Real (r : state) : Prop := forall i c k, by_nat i (ans r) = Some (Of c k) -> Emitted r i -> exists A, In (i, Some A) (st_out r).
Lemma put_sim t (S : nat -> Prop) r i : full_spans (gots t) -> Sim t S r -> S i -> ~ Emitted r i -> Real r ->
  exists r', To r r' [Place i] /\ Sim t S r' /\ Real r' /\ forall k, Emitted r' k <-> Emitted r k \/ k = i.
Proof.
  intros Fu M Si N Rl. assert (Ns : started i r = false) by (apply not_true_iff_false; intros H; apply started_ok in H; exact (N H)).
  pose proof (w_ans _ _ _ M _ Si) as A. destruct r as [f o l q]. destruct (by_nat i (ans (St f o l q))) as [v|] eqn:E; [|discriminate A]. clear A.
  assert (Q : exists x v', does (St f o l q) x = Some (St f (o ++ map (fun z => (i, z)) v') (l ++ [Place i]) q) /\ true_put (St f o l q) x = true /\ v' <> [] /\ (forall c k, v = Of c k -> exists A, In (Some A) v')).
  { destruct v as [c k|].
    - destruct (w_of _ _ _ M _ _ _ E) as [-> L]. destruct (nth_error (gots t) k) as [[n [a b]]|] eqn:G; [|apply nth_error_None in G; lia]. pose proof (Fu _ _ _ (nth_error_In _ _ G)) as Lab.
      pose proof (chain_within _ _ _ (w_hpos _ _ _ M) _ _ _ _ G) as [_ L1].
      assert (H : nth_error (p_heard (f 0)) k = Some (a, b)) by (pose proof (w_heard _ _ _ M) as H; cbn [st_pipe] in H; rewrite H, nth_error_map, G; reflexivity).
      assert (L2 : b <= len (p_back (f 0))) by (pose proof (w_ahead _ _ _ M) as L2; cbn [st_pipe] in L1, L2; lia).
      exists (Copy i 0 a (b - a)), (map Some (slice a (b - a) (p_back (f 0)))). assert (Ls : len (slice a (b - a) (p_back (f 0))) = b - a) by (apply slice_len; lia). split; [|split; [|split]].
        * cbn [does]. rewrite (proj2 (Nat.ltb_lt 0 (b - a))) by lia. rewrite (proj2 (Nat.leb_le _ _)) by lia. cbn [andb]. unfold place_. rewrite Ns, map_map. reflexivity.
        * cbn [true_put st_log st_pipe]. cbn [st_log] in E. rewrite E, Nat.eqb_refl, H. cbn [andb]. rewrite Nat.leb_refl. apply Nat.leb_le. lia.
        * intros Z. apply (f_equal (@len _)) in Z. rewrite length_map in Z. cbn in Z. lia.
        * intros _ _ _. destruct (slice a (b - a) (p_back (f 0))) as [|x z]; [cbn in Ls; lia|]. exists x. now left.
    - exists (Fresh i 1), [None]. split; [cbn [does]; change (0 <? 1) with true; cbn iota; unfold place_; now rewrite Ns|]. split; [cbn [true_put]; now rewrite E|]. split; discriminate. }
  destruct Q as (x & v' & D & T & Ne & V). eexists. split; [exact (to_one _ _ _ _ T D eq_refl)|].
  assert (Em : forall k, Emitted (St f (o ++ map (fun z => (i, z)) v') (l ++ [Place i]) q) k <-> Emitted (St f o l q) k \/ k = i).
  { intros k. unfold Emitted. cbn [st_out]. split.
    - intros (z & I). apply in_app_or in I as [I|I]; [left; eauto|]. apply in_map_iff in I as (z' & I & _). injection I as -> _. now right.
    - intros [(z & I)|Ek]; [|subst k]; [exists z; apply in_or_app; now left|]. destruct v' as [|z v']; [now destruct Ne|]. exists z. apply in_or_app. right. now left. }
  split; [apply (sim_log _ _ _ _ _ _ _ _ _ M); intros k; rewrite ans_mute by reflexivity; [exact (w_ans _ _ _ M k)|exact (w_of _ _ _ M k)]|]. split; [|exact Em].
  intros k c n. cbn [st_log st_out]. rewrite ans_mute by reflexivity. intros B H. apply Em in H as [H|Ek]; [|subst k].
  - destruct (Rl _ _ _ B H) as (A & I). exists A. apply in_or_app. now left.
  - cbn [st_log] in E. rewrite E in B. injection B as ->. destruct (V _ _ eq_refl) as (A & I). exists A. apply in_or_app. right. now apply (in_map (fun z => (i, z))) in I.
Qed.
Lemma puts_sim t (S : nat -> Prop) l : full_spans (gots t) -> NoDup l -> forall r, Sim t S r -> Real r -> (forall i, In i l -> S i /\ ~ Emitted r i) ->
  exists r', To r r' (all_facts (map Put l)) /\ Sim t S r' /\ Real r' /\ forall k, Emitted r' k <-> Emitted r k \/ In k l.
Proof.
  intros Fu. induction l as [|i l IH]; intros N r M Rl H; [exists r; split; [apply to_none|]; split; [exact M|]; split; [exact Rl|]; intros k; split; [auto|intros [K|[]]; exact K]|]. inversion N as [|? ? N1 N2]; subst. destruct (H i (or_introl eq_refl)) as [Si Ni].
  destruct (put_sim _ _ _ _ Fu M Si Ni Rl) as (r1 & T1 & M1 & R1 & E1). destruct (IH N2 r1 M1 R1) as (r2 & T2 & M2 & R2 & E2).
  { intros k I. split; [exact (proj1 (H k (or_intror I)))|]. intros K. apply E1 in K as [K|K]; [exact (proj2 (H k (or_intror I)) K)|subst k; exact (N1 I)]. }
  exists r2. split; [exact (to_on _ _ _ [Place i] _ T1 T2)|]. split; [exact M2|]. split; [exact R2|]. intros k. rewrite E2, E1. cbn. intuition congruence.
Qed.
(** Settling once and for all: what is there stays the answer. *)
Lemma real_on t S r r' l : Sim t S r -> (forall i, Emitted r i -> S i) -> Real r -> To r r' l -> st_out r' = st_out r -> Real r'.
Proof.
  intros M Se Rl (e & _ & E) O i c k B H. unfold Emitted in *. rewrite O in *. destruct (more_gather (st_log r) l) as [_ _ _ _ (z & Z)]. rewrite E, Z in B.
  pose proof (w_ans _ _ _ M i (Se i H)) as A. destruct (by_nat i (ans r)) as [v|] eqn:B0; [|discriminate A]. rewrite (look_more_nat _ _ _ _ B0) in B. injection B as ->. exact (Rl _ _ _ B0 H).
Qed.

(** ** Whole executions *)
Definition Follows (jobs : list job) (p : list commit) (s : desk) (r : state) : Prop :=
  To start r (all_facts p) /\ Sim (k_t s) (settled_somehow (k_t s) (k_u s)) r /\ Real r /\ forall i, Emitted r i <-> g_said (x_core (k_x s)) i <> [].
Lemma news_are s s' : exists mid, forallb stops mid = true /\ news s s' = map Ev (since (k_t s) (k_t s')) ++ map Nt (since (k_u s) (k_u s')) ++ mid ++ puts (x_core (k_x s)) (x_core (k_x s')).
Proof.
  eexists (map Left (since (k_left s) (k_left s')) ++ (if x_end (k_x s') && negb (x_end (k_x s)) then [Shut] else []) ++ quits AtClient _ _ ++ quits AtGate _ _).
  split; [|unfold news, visible; now rewrite <- !app_assoc]. rewrite !forallb_app, !quits_stop, lefts_stop. match goal with |- context [if ?b then [Shut] else _] => now destruct b end.
Qed.
Lemma facts_app p q : all_facts (p ++ q) = all_facts p ++ all_facts q.
Proof. apply flat_map_app. Qed.
Lemma follow_one jobs t u y es ns y' mid r : Reach jobs (t ++ es) y' ->
  Sim t (settled_somehow t u) r -> Real r -> (forall i, Emitted r i <-> g_said y i <> []) -> (forall i, Emitted r i -> settled_somehow t u i) ->
  (shape es /\ ns = [] \/ es = [] /\ ((exists i, ns = [NFail i]) \/ exists i n, ns = [NDrop i n])) -> forallb stops mid = true ->
  (forall i, g_said y i <> [] -> g_said y' i <> []) -> (forall i, g_said y' i <> [] -> settled_somehow (t ++ es) (u ++ ns) i) ->
  exists r', To r r' (all_facts (map Ev es ++ map Nt ns ++ mid ++ puts y y')) /\ Sim (t ++ es) (settled_somehow (t ++ es) (u ++ ns)) r' /\ Real r' /\ forall i, Emitted r' i <-> g_said y' i <> [].
Proof.
  intros X' M Rl Em Se Sh St Gr So.
  assert (A : exists r1, To r r1 (all_facts (map Ev es ++ map Nt ns)) /\ st_out r1 = st_out r /\ Sim (t ++ es) (settled_somehow (t ++ es) (u ++ ns)) r1).
  { destruct Sh as [[Sh ->]|[-> [(i & ->)|(i & n & ->)]]].
    - destruct (step_sim jobs t es y' _ r X' M Sh) as (r1 & T1 & O1 & M1). exists r1. cbn [map]. rewrite !app_nil_r. split; [exact T1|]. split; [exact O1|]. apply (sim_weak _ _ _ _ (fun i H => H)) in M1. revert M1. apply sim_weak. intros i [H|H]; [|left; now right].
      unfold settles in H. rewrite flat_map_app in H. apply in_app_or in H as [H|H]; [left; now left|now right].
    - destruct (own_sim _ _ _ i M) as (r1 & T1 & O1 & M1). exists r1. rewrite app_nil_r. split; [exact T1|]. split; [exact O1|]. revert M1. apply sim_weak. intros k [H|H]; [left; now left|]. apply in_app_or in H as [H|[H|[]]]; [left; now right|]. injection H as ->. now right.
    - destruct (stops_sim _ _ [Nt (NDrop i n)] eq_refl _ M) as (r1 & T1 & O1 & M1). exists r1. rewrite app_nil_r. split; [exact T1|]. split; [exact O1|]. revert M1. apply sim_weak. intros k [H|H]; [now left|]. apply in_app_or in H as [H|[H|[]]]; [now right|discriminate H]. }
  destruct A as (r1 & T1 & O1 & M1). destruct (stops_sim _ _ mid St _ M1) as (r2 & T2 & O2 & M2). pose proof (to_on _ _ _ _ _ T1 T2) as T12. rewrite O1 in O2.
  pose proof (real_on _ _ _ _ _ M Se Rl T12 O2) as R2. assert (E2 : forall i, Emitted r2 i <-> g_said y i <> []) by (intros i; unfold Emitted; rewrite O2; exact (Em i)).
  set (l := filter (fun i => nilb (g_said y i) && negb (nilb (g_said y' i))) (said_streams y')).
  assert (L : forall i, In i l <-> g_said y i = [] /\ g_said y' i <> []).
  { intros i. unfold l. rewrite filter_In, andb_true_iff, nilb_no. split; [intros (_ & N & G); split; [now destruct (g_said y i)|exact G]|]. intros [N G]. rewrite N. split; [exact (said_in _ _ G)|auto]. }
  destruct (puts_sim _ _ l (gots_full _ _ (proj1 (exec_facts _ _ _ X'))) ltac:(apply NoDup_filter, NoDup_nodup) r2 M2 R2) as (r3 & T3 & M3 & R3 & E3).
  { intros i I. apply L in I as [N G]. split; [exact (So i G)|]. intros K. apply E2 in K. exact (K N). }
  exists r3. split; [|split; [exact M3|split; [exact R3|]]].
  - rewrite (app_assoc (map Ev es)), !facts_app. rewrite <- facts_app, app_assoc. exact (to_on _ _ _ _ _ T12 T3).
  - intros i. rewrite E3, E2, L. split; [intros [K|[_ K]]; auto|]. intros G. destruct (g_said y i) as [|e z] eqn:Q; [right; auto|left; discriminate].
Qed.
Theorem walk_step jobs p s d s' r : Walk jobs p s -> Follows jobs p s r -> deed jobs d s = Some s' ->
  exists r', To r r' (all_facts (news s s')) /\ Follows jobs (p ++ news s s') s' r'.
Proof.
  intros W (T & M & Rl & Em) D.
  assert (G : exists r', To r r' (all_facts (news s s')) /\ Sim (k_t s') (settled_somehow (k_t s') (k_u s')) r' /\ Real r' /\ forall i, Emitted r' i <-> g_said (x_core (k_x s')) i <> []).
  2: { destruct G as (r' & T' & G). exists r'. split; [exact T'|]. split; [|exact G]. rewrite facts_app. exact (to_on _ _ _ _ _ T T'). }
  pose proof (desk_run _ _ (walk_at _ _ _ W)) as R. pose proof (desk_run _ _ (walk_at _ _ _ (Wa_step _ _ _ _ _ W D))) as R'. pose proof (run_reach _ _ _ _ R') as X'.
  assert (Sr' : forall i, g_said (x_core (k_x s')) i <> [] -> settled_somehow (k_t s') (k_u s') i) by (intros i; exact (walk_sourced _ _ _ _ i R')).
  assert (Se : forall i, Emitted r i -> settled_somehow (k_t s) (k_u s) i) by (intros i K; apply Em in K; exact (walk_sourced _ _ _ _ i R K)).
  destruct (news_are s s') as (mid & Sm & Ne). rewrite Ne. clear Ne. destruct d as [a|j]; cbn [deed] in D.
  - destruct (minds s a); [|discriminate]. destruct (acts jobs a (k_x s)) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_t k_u k_x] in *. rewrite !since_app.
    apply (follow_one jobs _ _ _ _ _ _ mid r X' M Rl Em Se); auto; [|exact (said_log _ _ (acts_seen _ _ _ _ _ _ A))].
    destruct (acts_events _ _ _ _ _ _ A) as [(-> & Sh & _)|[(-> & i & -> & _)|(-> & i & n & ->)]]; [left; auto|right; eauto|right; eauto 6].
  - destruct (may_leave s j); [|discriminate]. injection D as <-. cbn [k_t k_u k_x] in *. rewrite !since_same. pose proof (follow_one jobs (k_t s) (k_u s) (x_core (k_x s)) [] [] (x_core (k_x s)) mid r) as G. rewrite !app_nil_r in G. apply G; auto. left. split; [now left|reflexivity].
Qed.
Lemma walk_starts jobs s : open_desk jobs = Some s -> Follows jobs [] s start.
Proof.
  intros S. unfold open_desk in S. destruct (begin jobs) as [x|] eqn:B; [|discriminate]. injection S as <-. split; [apply to_none|]. cbn [k_t k_u k_x]. split; [|split].
  - constructor; cbn; auto; [intros i [[]|[]]|discriminate].
  - intros i c k H. discriminate H.
  - intros i. split; [intros (z & [])|]. intros G. exfalso. pose proof (walk_sourced _ _ _ _ i (RTAbort.R_start _ _ B) G) as [[]|[]].
Qed.
Theorem walk_plays jobs p s : Walk jobs p s -> exists r, Follows jobs p s r.
Proof.
  induction 1 as [s S|p s d s' W (r & F) D]; [exists start; now apply walk_starts|]. destruct (walk_step _ _ _ _ _ _ W F D) as (r' & _ & F'). now exists r'.
Qed.

(** ** Without [Place], nothing is wrong with the record *)
Definition puts_ (c : commit) : bool := match c with Put _ => true | _ => false end.
Definition no_puts (p : list commit) := filter (fun c => negb (puts_ c)) p.
Lemma no_puts_facts p : all_facts (no_puts p) = unplaced (all_facts p).
Proof.
  induction p as [|c p IH]; [reflexivity|]. change (all_facts (c :: p)) with (as_facts c ++ all_facts p). unfold unplaced in *. rewrite filter_app, <- IH. cbn [no_puts filter]. destruct c as [[]|[]| | | |]; reflexivity.
Qed.
Lemma no_puts_app p q : no_puts (p ++ q) = no_puts p ++ no_puts q.
Proof. apply filter_app. Qed.
Lemma no_puts_kept l : forallb (fun c => negb (puts_ c)) l = true -> no_puts l = l.
Proof. induction l as [|c l IH]; [reflexivity|]. cbn [forallb no_puts filter]. intros H. apply andb_true_iff in H as [E H]. rewrite E. f_equal. exact (IH H). Qed.
Lemma no_puts_puts l : no_puts (map Put l) = [].
Proof. now induction l. Qed.
Theorem walk_store jobs p s : Walk jobs p s -> exists m, TRMach.play (no_puts p) = Some m /\ Holds m (k_t s) (k_u s).
Proof.
  induction 1 as [s S|p s d s' W (m & P & H) D].
  - unfold open_desk in S. destruct (begin jobs); [|discriminate]. injection S as <-. exists empty_store. split; [reflexivity|exact empty_holds].
  - pose proof (desk_run _ _ (walk_at _ _ _ W)) as R. pose proof (desk_run _ _ (walk_at _ _ _ (Wa_step _ _ _ _ _ W D))) as R'. pose proof (run_reach _ _ _ _ R) as X. pose proof (run_reach _ _ _ _ R') as X'.
    destruct (news_are s s') as (mid & Sm & ->). rewrite !no_puts_app. unfold puts at 1. rewrite no_puts_puts, app_nil_r.
    rewrite (no_puts_kept (map Ev _)) by (apply forallb_forall; intros c I; apply in_map_iff in I as (e & <- & _); reflexivity). rewrite (no_puts_kept (map Nt _)) by (apply forallb_forall; intros c I; apply in_map_iff in I as (e & <- & _); reflexivity).
    rewrite (no_puts_kept mid) by (apply forallb_forall; intros c I; pose proof (proj1 (forallb_forall _ _) Sm c I) as Q; now destruct c). unfold TRMach.play in *. rewrite runs_app, P.
    assert (G : exists m', runs_on m (map Ev (since (k_t s) (k_t s')) ++ map Nt (since (k_u s) (k_u s'))) = Some m' /\ Holds m' (k_t s') (k_u s')).
    { destruct d as [a|j]; cbn [deed] in D.
      - destruct (minds s a); [|discriminate]. destruct (acts jobs a (k_x s)) as [[[x' es] ns]|] eqn:A; [|discriminate]. injection D as <-. cbn [k_t k_u k_x] in *. rewrite !since_app. destruct (acts_events _ _ _ _ _ _ A) as [(-> & Sh & Fr)|[(-> & i & -> & An)|(-> & i & n & ->)]].
        -- cbn [map]. rewrite !app_nil_r. apply (follows jobs _ es _ _ m X' H); [|exact Sh]. intros i I J. apply (fails_noted _ _ _ _ R) in J. exact (J (Fr i I)).
        -- cbn [map app runs_on TRMach.does]. rewrite !app_nil_r. unfold answer_of in An. destruct (slot _ i) as [[? ?]|] eqn:Sl; [discriminate An|].
           assert (N1 : ~ In i (map fst (bases (k_t s)))) by (rewrite bases_fst; intros I; apply (slot_settled _ _ _ _ X) in I; exact (I Sl)).
           assert (N2 : ~ In i (map fst (own_ends (k_u s)))) by (rewrite own_ends_in; intros I; apply (fails_noted _ _ _ _ R) in I; exact (I An)).
           unfold settle_on. rewrite (ho_ans _ _ _ H), (by_nat_out _ _ N1), (by_nat_out _ _ N2). cbn [is_in]. eexists. split; [reflexivity|]. destruct H as [H1 H2 H3 H4 H5]. constructor; cbn [m_sent m_took m_said m_got m_ans]; auto.
           intros k. unfold own_ends in *. rewrite flat_map_app. cbn [flat_map app]. rewrite !by_nat_more, H5. now destruct (by_nat k (bases _)).
        -- cbn [map app runs_on TRMach.does]. rewrite !app_nil_r. exists m. split; [reflexivity|]. destruct H as [H1 H2 H3 H4 H5]. constructor; auto. intros k. unfold own_ends in *. rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r. exact (H5 k).
      - destruct (may_leave s j); [|discriminate]. injection D as <-. cbn [k_t k_u k_x] in *. rewrite !since_same. exists m. auto. }
    destruct G as (m' & G & H'). exists m'. split; [|exact H']. rewrite (app_assoc (map Ev _)), runs_app, G. now rewrite (stops_run _ _ Sm).
Qed.
Theorem walk_unplaced jobs p s : Walk jobs p s -> EOK (unplaced (all_facts p)).
Proof.
  intros W. destruct (walk_store _ _ _ W) as (m & P & H). rewrite <- no_puts_facts. assert (Fe : Fine empty_store) by (constructor; [intros [|? u] ? ? ? ? E; discriminate E|intros ? ? []]).
  unfold EOK. change no_facts with (lift empty_store). unfold TRMach.play in P. rewrite (run_same _ _ Fe), P; [discriminate|]. intros m' P'. rewrite P in P'. injection P' as <-. rewrite (ho_sent _ _ _ H). exact (fwds_order _ _ _ (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W)))).
Qed.

(** ** The candidates, on every execution of RTSys *)
Section Whole.
Variables (jobs : list job) (p : list commit) (s : desk) (r : state).
Hypothesis W : Walk jobs p s.
Hypothesis Fl : Follows jobs p s r.
Let t := k_t s.
Let y := x_core (k_x s).
Lemma follows_run : Run true r.
Proof. destruct Fl as (T & _). exact (to_run _ _ _ (R_start true) T). Qed.
Lemma follows_log : st_log r = all_facts p.
Proof. destruct Fl as ((e & _ & E) & _). exact E. Qed.
(** Every request that the origin began is, to the octet, one that was
    written. *)
Theorem real_exact : forall c j a m, nth_error (p_eps (st_pipe r c)) j = Some (a, m) -> exists i, In (Sent i c a (a + m)) (st_log r).
Proof.
  destruct Fl as (_ & M & _). intros c j a m E. destruct (Nat.eq_dec c 0) as [->|Nc]; [|rewrite (w_else _ _ _ M _ Nc) in E; destruct j; discriminate E].
  pose proof (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W))) as X. pose proof (proj1 (exec_facts _ _ _ X)) as F. destruct (lv_q _ _ (same_places _ _ _ X)) as (z & Z).
  rewrite (w_eps _ _ _ M) in E. unfold sizes in E. rewrite nth_error_map in E. destruct (nth_error (takes _) j) as [[n [a' b]]|] eqn:N; [|discriminate E]. injection E as -> <-. apply nth_error_In in N. pose proof (takes_full _ _ F _ _ _ N) as L. cbn [fst snd].
  assert (I : In (n, (a, b)) (fwds (k_t s))) by (rewrite Z; apply in_or_app; now left). apply fwd_event in I as (i & I). exists i. replace (a + (b - a)) with b by lia. exact (w_sent _ _ _ M _ _ _ _ I).
Qed.
Theorem real_intact : Intact r.
Proof. intros c j a m E. destruct (real_exact _ _ _ _ E) as (i & I). eauto. Qed.
End Whole.

(** ** Main theorems *)
(** Every execution is one of TRGround's, with a true record. *)
Theorem real_run jobs p s : Walk jobs p s -> exists e r, play true start e = Some r /\ Run true r /\ st_log r = all_facts p /\ Follows jobs p s r.
Proof. intros W. destruct (walk_plays _ _ _ W) as (r & F). pose proof F as ((e & P & E) & _). exists e, r. split; [exact P|]. split; [exact (follows_run _ _ _ _ F)|]. split; [exact (follows_log _ _ _ _ F)|exact F]. Qed.
Lemma in_unplaced x p : In x (unplaced p) -> In x p.
Proof. intros I. unfold unplaced in I. now apply filter_In in I. Qed.
Theorem real_bound jobs p s r : Walk jobs p s -> Follows jobs p s r -> BoundaryOK r.
Proof.
  intros W F. pose proof (follows_run _ _ _ _ F) as R. destruct (proj1 (intact_two _ _ R) (real_intact _ _ _ _ W F)) as [H1 H2]. split; [exact H1|]. split; [exact H2|].
  assert (K : EOK (unplaced (st_log r))) by (rewrite (follows_log _ _ _ _ F); exact (walk_unplaced _ _ _ W)).
  intros c j x a m i a' b I E J L. assert (I0 : In (Consumed c j x) (unplaced (st_log r))) by (apply filter_In; auto). apply in_split in I0 as (u & v & Eq). rewrite Eq in K. pose proof (proj1 (eok_iff _) K u _ v eq_refl) as G. cbn [allowed_ fits] in G. apply andb_true_iff in G as [_ G].
  destruct (by_span (c, j) _) as [a1|] eqn:E1; [|discriminate G]. destruct (by_span (c, a1) _) as [[b1 i1]|] eqn:E2; [|discriminate G]. apply Nat.eqb_eq in G. subst b1. apply look_span, in_began in E1. apply look_span, in_sent in E2.
  assert (Q : forall z, In z u -> In z (st_log r)) by (intros z Iz; apply in_unplaced; rewrite Eq; apply in_or_app; now left). apply Q in E1, E2.
  pose proof (told_run _ _ R) as T. destruct (t_eps _ _ _ T _ _ _ _ E) as (B & _). pose proof (began_same _ _ _ _ _ _ R E1 B) as Ea. subst a1.
  pose proof (sent_in _ _ R _ _ _ _ E2). destruct (sent_apart _ _ R _ _ _ _ _ _ _ E2 J) as [(_ & _ & ->)|[Z|Z]]; lia.
Qed.
Theorem real_judge jobs p s r : Walk jobs p s -> Follows jobs p s r -> (Judge r <-> ~ Misdelivered (k_t s) (x_core (k_x s))).
Proof.
  intros W F. pose proof (follows_run _ _ _ _ F) as R. pose proof (follows_log _ _ _ _ F) as E. rewrite <- (walk_exactly _ _ _ W), <- (same_as_before _ _ _ W). split.
  - intros [K _] N. rewrite E in K. exact (N K).
  - intros N. assert (K : EOK (st_log r)) by (rewrite E; destruct (eok_dec (all_facts p)); [assumption|contradiction]). exact (intact_judge _ R K (real_intact _ _ _ _ W F)).
Qed.
Lemma real_shown jobs p s r : Walk jobs p s -> Follows jobs p s r -> Shown r.
Proof.
  intros W F i c n P I. pose proof (follows_run _ _ _ _ F) as R. destruct F as ((e & _ & E) & _ & Rl & _). apply (place_emitted _ R) in P. apply (Rl i c n); [|exact P].
  apply in_used in I. assert (K : EOK (unplaced (st_log r))) by (rewrite E; exact (walk_unplaced _ _ _ W)).
  destruct (by_nat i (ans r)) as [v|] eqn:B.
  - f_equal. rewrite <- gather_unplaced in B, I. exact (settle_one _ K _ _ _ (look_nat _ _ _ B) I).
  - exfalso. assert (Q : is_in (by_nat i (ans r)) = true) by (apply by_nat_in; exact (in_map fst _ _ I)). rewrite B in Q. discriminate Q.
Qed.
Lemma sent_facts p i c a b : In (Sent i c a b) (all_facts p) -> c = 0 /\ exists j, In (Ev (EFwd i j a b)) p.
Proof. intros I. apply in_flat_map in I as (x & Ix & J). destruct x as [[]|[]| | | |]; cbn in J; repeat destruct J as [J|J]; try discriminate J; try contradiction. injection J as -> <- -> ->. eauto. Qed.
Lemma since_grown {A} (l l' : list A) : (exists z, l' = l ++ z) -> l' = l ++ since l l'.
Proof. intros (z & ->). now rewrite since_app. Qed.
Lemma walk_events jobs p s : Walk jobs p s -> forall e, In (Ev e) p -> In e (k_t s).
Proof.
  induction 1 as [s S|p s d s' W IH D]; intros e I; [destruct I|]. assert (G : exists z, k_t s' = k_t s ++ z).
  { destruct d as [a|j]; cbn [deed] in D; [destruct (minds s a); [|discriminate]; destruct (acts jobs a (k_x s)) as [[[x' es] ns]|]; [|discriminate]; injection D as <-; cbn; eauto|]. destruct (may_leave s j); [|discriminate]. injection D as <-. exists []. now rewrite app_nil_r. }
  rewrite (since_grown _ _ G). apply in_app_or in I as [I|I]; [apply in_or_app; left; exact (IH _ I)|]. destruct (news_are s s') as (mid & Sm & E). rewrite E in I.
  apply in_app_or in I as [I|I]; [apply in_map_iff in I as (e' & [= ->] & I); apply in_or_app; now right|]. exfalso. apply in_app_or in I as [I|I]; [apply in_map_iff in I as (n & [=] & _)|]. apply in_app_or in I as [I|I]; [discriminate (proj1 (forallb_forall _ _) Sm _ I)|]. apply in_map_iff in I as (n & [=] & _).
Qed.
Lemma single_once jobs p s r : Walk jobs p s -> Follows jobs p s r -> Single (k_t s) -> Once r.
Proof.
  intros W F U. pose proof (follows_run _ _ _ _ F) as R. intros i c a b a' b' I J. rewrite (follows_log _ _ _ _ F) in I, J. apply sent_facts in I as (-> & j & I). apply sent_facts in J as (_ & j' & J).
  pose proof (run_reach _ _ _ _ (desk_run _ _ (walk_at _ _ _ W))) as X. pose proof (proj1 (exec_facts _ _ _ X)) as Fa. apply (walk_events _ _ _ W) in I, J.
  assert (P : j = j') by (apply (nodup_fst (fwd_pairs (k_t s)) i _ _ U); apply in_flat_map; [exists (EFwd i j a b)|exists (EFwd i j' a' b')]; (split; [assumption|now left])). subst j'.
  assert (Q : (a, b) = (a', b')); [|now injection Q].
  apply (nodup_fst (fwds (k_t s)) j); [rewrite (proj1 (fa_fwds _ _ Fa)); apply seq_NoDup| |]; apply in_flat_map; [exists (EFwd i j a b)|exists (EFwd i j a' b')]; (split; [assumption|now left]).
Qed.
Theorem real_right jobs p s r : Walk jobs p s -> Single (k_t s) -> Follows jobs p s r -> (Right r <-> ~ Misdelivered (k_t s) (x_core (k_x s))).
Proof.
  intros W U F. pose proof (follows_run _ _ _ _ F) as R. pose proof (single_once _ _ _ _ W F U) as O. rewrite <- (real_judge _ _ _ _ W F). symmetry. apply (right_exactly _ R O (real_shown _ _ _ _ W F)). rewrite (follows_log _ _ _ _ F). exact (walk_unplaced _ _ _ W).
Qed.
From FvHttp Require Import RTAbortEx RTOverEx TRSettle TREx.
From FvHttp Require RTRightEx.
Definition Seen_as (jobs : list job) ps (good : bool) : Prop := exists p s r, end_of jobs ps [] = Some s /\ Walk jobs p s /\ Follows jobs p s r /\ BoundaryOK r /\ (Judge r <-> good = true) /\ (Right r <-> good = true).
Lemma seen_label jobs ps a b : labels jobs ps [] = Some (a, b) -> Seen_as jobs ps a.
Proof.
  intros H. destruct (run_of _ _ _ _ H) as (p & s & E & [W U] & K & _). cbn [fst snd] in W, U. change (ok (p, s)) with (OK p) in K. destruct (walk_plays _ _ _ W) as (r & F). exists p, s, r. split; [exact E|]. split; [exact W|]. split; [exact F|]. split; [exact (real_bound _ _ _ _ W F)|].
  assert (Q : ~ Misdelivered (k_t s) (x_core (k_x s)) <-> a = true) by (rewrite <- K, <- (walk_exactly _ _ _ W); split; [destruct (ok_dec p); tauto|tauto]).
  split; [rewrite (real_judge _ _ _ _ W F); exact Q|rewrite (real_right _ _ _ _ W U F); exact Q].
Qed.
Theorem real_examples :
  Seen_as RTEx.twice right_two true /\ Seen_as RTEx.twice crossed_two false /\            (* finished *)
  Seen_as RTEx.twice half_right true /\ Seen_as RTEx.twice half_wrong false /\            (* begun, then reset *)
  Seen_as RTRightEx.post cancel_half true /\ Seen_as RTRightEx.one closed_untaken true.                       (* the client gives up; the origin closes *)
Proof.
  destruct two_labels as (A & B & _). destruct half_wrong_label as (C & D & _). destruct old_gaps as (E & _ & _ & F). repeat split; eapply seen_label; eassumption.
Qed.
