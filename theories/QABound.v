(** * QA-II-B: where requests end, of an execution with any rule (QA27, QA28)

    Said of the events alone: where each request was written
    ([HFXInst.begun]) and where the server took one ([HFXInst.takes]) or
    began one.  Nothing of the SD models is used here; [QATold] has the
    correspondence.

    - [Cutting]: every request that the server took is, octet for octet,
      where one was written ([Whole_]), and every header section that it
      read stands where a request was begun ([Placed]);
    - [seen]: the requests that the server began, each with its first
      octet and, once it is over, its end; [cutting_seen]: on every
      execution with any rule [Cutting] speaks of [seen] and of where the
      requests were written, and of nothing else;
    - [cutting_std]: with HF's rule it always holds;
    - [cutting_kept]: what was cut wrongly stays so: if it holds at the
      end it held at every point before (for a rule that takes something
      when it takes: [Solid]);
    - [Cuts], [look], [look_enough] (B3): the same of an intermediary with
      all its connections: if two executions look the same, the one is
      right if and only if the other is, whole executions and prefixes. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXProxy QAFrame QARead QAKeep QAPair.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The fact *)
Definition reached (t : list xev) : nat := last (map snd (overs ToServer t)) 0.
Definition Whole_ (t : list xev) : Prop := forall x q, In x (takes t) -> tk_entry x = Took q -> exists y, In y (begun t) /\ SameSpan y x.
Definition Placed (t : list xev) : Prop := forall t1 i q t2, t = t1 ++ XsHead i q :: t2 -> exists y, In y (begun t) /\ qi_at y = reached t1.
Definition Cutting (t : list xev) : Prop := Whole_ t /\ Placed t.
Theorem cutting_framed t : Cutting t -> ~ Misframed t.
Proof. intros (W & _) (x & q & I & T & N). destruct (W _ _ I T) as (y & Iy & S). exact (N _ Iy S). Qed.

(** ** What the server began, and where that ended *)
Definition ahead1 (b : bool) (e : xev) : bool := match e with
  | XsHead _ _ => true | XsTake _ (Took _) _ _ _ _ => false
  | XsTake _ _ a z _ _ | XsPass a z _ => if z =? a then b else false | _ => b end.
(** A header section was read, and the request is not over yet. *)
Definition ahead (t : list xev) : bool := fold_left ahead1 t false.
Definition seen1 (p : nat * bool * list (nat * option nat)) (e : xev) : nat * bool * list (nat * option nat) :=
  let '(r, h, l) := p in (last (map snd (over ToServer e)) r, ahead1 h e, match e with
    | XsHead _ _ => if h then l else l ++ [(r, None)]
    | XsTake _ (Took _) a z _ _ => (if h then removelast l else l) ++ [(a, Some z)]
    | _ => l end).
Definition seen (t : list xev) : list (nat * option nat) := snd (fold_left seen1 t (0, false, [])).

Lemma ahead_one t e : ahead (t ++ [e]) = ahead1 (ahead t) e.
Proof. unfold ahead. rewrite fold_left_app. reflexivity. Qed.
Lemma last_snoc {A} (l : list A) x d : last (l ++ [x]) d = x.
Proof. apply last_last. Qed.
Lemma reached_one t e : reached (t ++ [e]) = last (map snd (over ToServer e)) (reached t).
Proof.
  unfold reached, overs. rewrite snoc_flat, map_app. assert (H : over ToServer e = [] \/ exists x, over ToServer e = [x]) by (destruct e; cbn; eauto).
  destruct H as [->|(x & ->)]; cbn [map last]; [now rewrite app_nil_r|apply last_last].
Qed.
Lemma seen_all t : fold_left seen1 t (0, false, []) = (reached t, ahead t, seen t).
Proof.
  unfold seen. induction t as [|e t IH] using rev_ind; [reflexivity|]. rewrite fold_left_app, IH. cbn [fold_left seen1 snd]. rewrite reached_one, ahead_one. reflexivity.
Qed.
Lemma seen_one t e : seen (t ++ [e]) = match e with
    | XsHead _ _ => if ahead t then seen t else seen t ++ [(reached t, None)]
    | XsTake _ (Took _) a z _ _ => (if ahead t then removelast (seen t) else seen t) ++ [(a, Some z)]
    | _ => seen t end.
Proof. unfold seen at 1. rewrite fold_left_app, seen_all. cbn [fold_left seen1 snd]. reflexivity. Qed.

Section One.
Variables (r : rule) (c : ccfg) (d : scfg).
Lemma reached_run t b : Run r c d t b -> spos (snd b) = reached t.
Proof.
  induction 1 as [|t [k s] e b' R IH (_ & -> & Fa)]; [reflexivity|]. pose proof (proj1 (in_kept _ _ _ _ _ R)) as L. rewrite reached_one, <- IH. unfold xapply. cbn [fst snd] in *.
  destruct e; cbn [over map last sapply xfacts] in *; unfold spos in *; cbn [s_all s_in fst snd] in *; rewrite ?length_app, ?length_skipn; lia.
Qed.
(** While a header section waits for its request to end, it is the last
    thing begun, and it stands where the server is. *)
Lemma ahead_last t b : Run r c d t b -> ahead t = true -> exists l, seen t = l ++ [(reached t, None)].
Proof.
  induction 1 as [|t [k s] e b' R IH (_ & _ & Fa)]; [discriminate|]. rewrite ahead_one, seen_one, reached_one. pose proof (reached_run _ _ R) as P. cbn [fst snd] in *. intros H.
  destruct e; cbn [ahead1 over map last xfacts fst snd] in *; try exact (IH H).
  - destruct en; [discriminate H|..]; (destruct (Nat.eqb_spec e a) as [->|_]; [|discriminate H]); destruct Fa as (_ & -> & _); rewrite P; exact (IH H).
  - destruct (ahead t); [exact (IH eq_refl)|eauto].
  - destruct (Nat.eqb_spec e a) as [->|_]; [|discriminate H]. destruct Fa as (-> & _). rewrite P. exact (IH H).
Qed.

(** What is in [seen]: the requests taken and the header sections read. *)
Lemma seen_from t b : Run r c d t b -> (forall a z, In (a, Some z) (seen t) <-> exists x q, In x (takes t) /\ tk_entry x = Took q /\ tk_from x = a /\ tk_to x = z) /\
  (forall t1 i q t2, t = t1 ++ XsHead i q :: t2 -> exists o, In (reached t1, o) (seen t)) /\
  (forall a, In (a, None) (seen t) -> exists t1 i q t2, t = t1 ++ XsHead i q :: t2 /\ a = reached t1).
Proof.
  induction 1 as [|t [k s] e b' R (A & B & C) (_ & _ & Fa)].
  { split; [intros a z; split; [intros []|intros (x & q & [] & _)]|]. split; [intros [|? ?] i q t2 E; discriminate E|intros a []]. }
  pose proof (ahead_last _ _ R) as La. pose proof (reached_run _ _ R) as P. rewrite seen_one. unfold takes in *. rewrite snoc_flat.
  assert (Old : forall t1 i q t2, t ++ [e] = t1 ++ XsHead i q :: t2 -> (t = t1 /\ e = XsHead i q /\ t2 = []) \/ exists t3, t = t1 ++ XsHead i q :: t3).
  { intros t1 i q t2 E. destruct t2 as [|x t2] using rev_ind; [apply app_inj_tail in E as [-> ->]; auto|]. change (t ++ [e] = t1 ++ (XsHead i q :: t2) ++ [x]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [-> _]. eauto. }
  assert (New : forall a, (exists t1 i q t2, t = t1 ++ XsHead i q :: t2 /\ a = reached t1) -> exists t1 i q t2, t ++ [e] = t1 ++ XsHead i q :: t2 /\ a = reached t1).
  { intros a (t1 & i & q & t2 & -> & Ea). exists t1, i, q, (t2 ++ [e]). rewrite <- app_assoc. auto. }
  assert (Plain : (forall i q, e <> XsHead i q) -> (forall x, In x (ev_takes e) -> forall q, tk_entry x <> Took q) ->
    (forall a z, In (a, Some z) (seen t) <-> exists x q, In x (flat_map ev_takes t ++ ev_takes e) /\ tk_entry x = Took q /\ tk_from x = a /\ tk_to x = z) /\
    (forall t1 i q t2, t ++ [e] = t1 ++ XsHead i q :: t2 -> exists o, In (reached t1, o) (seen t)) /\
    (forall a, In (a, None) (seen t) -> exists t1 i q t2, t ++ [e] = t1 ++ XsHead i q :: t2 /\ a = reached t1)).
  { intros Nh Nt. split; [|split; [|intros a I0; exact (New _ (C _ I0))]].
    - intros a z. rewrite A. split; intros (x & q & I0 & T); exists x, q; (split; [|exact T]); [apply in_or_app; now left|]. apply in_app_or in I0 as [I0|I0]; [exact I0|]. destruct (Nt _ I0 _ (proj1 T)).
    - intros t1 i q t2 E. apply Old in E as [(_ & E & _)|(t3 & E)]; [destruct (Nh _ _ E)|exact (B _ _ _ _ E)]. }
  destruct e; try (apply Plain; [discriminate|intros x []]).
  - destruct en as [q|st m0|m0]; [|apply Plain; [discriminate|intros x [<-|[]] q; discriminate]..]. clear Plain. cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Ea & _). rewrite <- P in La.
    assert (K : forall a0 o, In (a0, o) (seen t) -> In (a0, o) (if ahead t then removelast (seen t) else seen t) \/ ahead t = true /\ (a0, o) = (a, None)).
    { intros a0 o I0. destruct (ahead t) eqn:Ah; [|auto]. destruct (La eq_refl) as (l & El). rewrite El, removelast_last. rewrite El in I0. apply in_app_or in I0 as [I0|[I0|[]]]; [auto|]. right. rewrite <- I0, Ea. auto. }
    assert (K' : forall v, In v (if ahead t then removelast (seen t) else seen t) -> In v (seen t)).
    { intros v I0. destruct (ahead t) eqn:Ah; [|auto]. destruct (La eq_refl) as (l & El). rewrite El, removelast_last in I0. rewrite El. apply in_or_app. auto. }
    split; [|split].
    + intros a0 z. rewrite in_app_iff. split.
      * intros [I0|[I0|[]]]; [apply K', A in I0 as (x & q0 & I0 & T); exists x, q0; split; [apply in_or_app; now left|exact T]|]. injection I0 as <- <-. eexists _, q. split; [apply in_or_app; right; left; reflexivity|]. auto.
      * intros (x & q0 & I0 & T & Fr & To). apply in_app_or in I0 as [I0|[<-|[]]]; [|cbn in Fr, To; subst; right; now left]. assert (I1 : In (a0, Some z) (seen t)) by (apply A; eauto 6). apply K in I1 as [I1|(_ & X)]; [now left|discriminate X].
    + intros t1 i0 q0 t2 E. apply Old in E as [(_ & E & _)|(t3 & E)]; [discriminate E|]. destruct (B _ _ _ _ E) as (o & I0). apply K in I0 as [I0|(_ & X)]; [exists o; apply in_or_app; auto|]. injection X as -> _. exists (Some e). apply in_or_app. right. now left.
    + intros a0 I0. apply in_app_or in I0 as [I0|[I0|[]]]; [apply New, C, K', I0|discriminate I0].
  - clear Plain. cbn [ev_takes]. rewrite app_nil_r. destruct (ahead t) eqn:Ah.
    + split; [exact A|]. split; [|intros a I0; exact (New _ (C _ I0))]. intros t1 i0 q0 t2 E. apply Old in E as [(<- & _ & _)|(t3 & E)]; [|exact (B _ _ _ _ E)]. destruct (La eq_refl) as (l & El). exists None. rewrite El. apply in_or_app. right. now left.
    + split; [intros a z; rewrite in_app_iff, A; split; [intros [H|[H|[]]]; [exact H|discriminate H]|auto]|]. split.
      * intros t1 i0 q0 t2 E. apply Old in E as [(<- & _ & _)|(t3 & E)]; [exists None; apply in_or_app; right; now left|]. destruct (B _ _ _ _ E) as (o & I0). exists o. apply in_or_app. auto.
      * intros a I0. apply in_app_or in I0 as [I0|[I0|[]]]; [exact (New _ (C _ I0))|]. injection I0 as <-. exists t, i, q, []. auto.
Qed.
Definition Fits (l : list (nat * nat)) (v : nat * option nat) : Prop := exists z, In (fst v, z) l /\ match snd v with Some z' => z' = z | None => True end.
Definition written (t : list xev) : list (nat * nat) := map (fun y => (qi_at y, qi_at y + len (qi_text y))) (begun t).
Theorem cutting_seen t b : Run r c d t b -> (Cutting t <-> Forall (Fits (written t)) (seen t)).
Proof.
  intros R. destruct (seen_from _ _ R) as (A & B & C). rewrite Forall_forall. unfold Cutting, Whole_, Placed, Fits, written. split.
  - intros (W & H) (a & [z|]) I0; cbn [fst snd].
    + apply A in I0 as (x & q & I0 & T & <- & <-). destruct (W _ _ I0 T) as (y & Iy & S1 & S2). exists (tk_to x). split; [|reflexivity]. rewrite S1, S2. exact (in_map (fun y => (qi_at y, qi_at y + len (qi_text y))) _ _ Iy).
    + destruct (C _ I0) as (t1 & i & q & t2 & E & ->). destruct (H _ _ _ _ E) as (y & Iy & <-). eexists. split; [exact (in_map (fun y => (qi_at y, qi_at y + len (qi_text y))) _ _ Iy)|exact I].
  - intros H. split.
    + intros x q I0 T. destruct (H (tk_from x, Some (tk_to x))) as (z & Iz & E); [apply A; eauto 6|]. cbn [fst snd] in *. subst z. apply in_map_iff in Iz as (y & [= E1 E2] & Iy). exists y. split; [exact Iy|]. split; congruence.
    + intros t1 i q t2 E. destruct (B _ _ _ _ E) as (o & I0). destruct (H _ I0) as (z & Iz & _). cbn [fst] in Iz. apply in_map_iff in Iz as (y & [= E1 _] & Iy). eauto.
Qed.

(** ** Where the requests were written *)
Lemma tiles_in l : forall a, Tiles a l -> forall m, In m l -> a <= mi_at m /\ mi_end m <= a + len (texts l).
Proof.
  induction l as [|x l IH]; intros a T m I0; [destruct I0|]. destruct T as (E & T). unfold texts, mi_end in *. cbn [map concat]. rewrite length_app. destruct I0 as [<-|I0]; [lia|]. destruct (IH _ T _ I0). lia.
Qed.
Lemma written_low t b a z : Run r c d t b -> In (a, z) (written t) -> a <= z <= len (outs ToServer t ++ to_go ToServer b).
Proof.
  intros R I0. unfold written in I0. apply in_map_iff in I0 as (y & [= <- <-] & Iy). destruct (mades_lie _ _ _ ToServer _ _ R) as (T & X). rewrite <- X.
  assert (I1 : In (IReq y) (mades ToServer t)) by (unfold begun in Iy; apply in_flat_map in Iy as (e & Ie & Iy); apply in_flat_map; exists e; split; [exact Ie|]; now apply in_map).
  pose proof (tiles_in _ _ T _ I1) as (_ & H). unfold mi_end in H. cbn in H. lia.
Qed.
Lemma written_more t e b b' : Run r c d t b -> Step r c d b e b' -> forall v, In v (written (t ++ [e])) -> In v (written t) \/ fst v = len (outs ToServer t ++ to_go ToServer b).
Proof.
  intros R (_ & _ & Fa) v. unfold written, begun. rewrite snoc_flat, map_app, in_app_iff. intros [I0|I0]; [now left|right]. destruct e; try destruct I0 as [<-|[]]; try destruct I0. destruct Fa as (_ & -> & Z & _).
  cbn [to_go fst qi_at]. rewrite <- (state_outs _ _ _ ToServer _ _ R), Z, app_nil_r. reflexivity.
Qed.
Lemma reached_low t b : Run r c d t b -> reached t <= len (ins ToServer t) /\ len (ins ToServer t) <= len (outs ToServer t).
Proof.
  intros R. rewrite <- (reached_run _ _ R), <- (state_ins _ _ _ ToServer _ _ R). split; [cbn; unfold spos; lia|]. destruct (ins_begin _ _ _ ToServer _ _ R) as (z & ->). rewrite (state_ins _ _ _ ToServer _ _ R), length_app. lia.
Qed.
End One.

(** ** A rule that takes something when it takes a request *)
Record Solid (r : rule) : Prop := {
  so_take : forall v q m due z, r_take r v (Took q) m due z -> len z < len (v_in v);
  so_head : forall v q, r_head r v q -> v_in v <> [] }.
Lemma head_some x q : HeadOf x q -> x <> [].
Proof. intros (x1 & H & _) ->. destruct (head_cut _ _ _ _ _ H) as (u & E & N & _). symmetry in E. apply app_eq_nil in E as [-> _]. contradiction. Qed.
Lemma solid_std d : Solid (std d).
Proof.
  constructor; [|intros v q H; exact (head_some _ _ H)]. intros v q m due z (H & _). assert (Rq : exists cl, Req lenient_req (v_in v) q z cl) by (inversion H; subst; eauto).
  destruct Rq as (cl & Rq). apply req_octets in Rq as (u & -> & Nu & _). rewrite length_app. destruct u; [contradiction|cbn; lia].
Qed.
Lemma solid_within r r' : Within r r' -> Solid r' -> Solid r.
Proof. intros (T & H & _) [A B]. constructor; intros *; [intros X; exact (A _ _ _ _ _ (T _ _ _ _ _ X))|intros X; exact (B _ _ (H _ _ X))]. Qed.

Section Kept.
Variables (r : rule) (c : ccfg) (d : scfg).
Hypothesis So : Solid r.
(** What it takes is not empty, and what it begins has come in. *)
Lemma solid_step t b i q a z m due b' : Run r c d t b -> Step r c d b (XsTake i (Took q) a z m due) b' -> a < z.
Proof.
  destruct b as [k s]. intros R (O & _ & Fa). cbn [xfacts fst snd] in Fa. destruct Fa as (_ & -> & Le & _). unfold Asks, SAsks in O. cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & _ & Tk) & _).
  apply (so_take _ So) in Tk. cbn [view v_in] in Tk. rewrite length_skipn in Tk. lia.
Qed.
Lemma solid_head t b i q b' : Run r c d t b -> Step r c d b (XsHead i q) b' -> reached t < len (ins ToServer t).
Proof.
  destruct b as [k s]. intros R (O & _ & _). unfold Asks, SAsks in O. cbn [server_ev asks Reads fst snd] in O. destruct O as ((_ & Tk) & _). apply (so_head _ So) in Tk. cbn [view v_in] in Tk.
  rewrite <- (reached_run _ _ _ _ _ R), <- (state_ins _ _ _ ToServer _ _ R). pose proof (proj1 (in_kept _ _ _ _ _ R)) as L. cbn [snd r_side] in *. unfold spos. destruct (s_in s); [contradiction|cbn [length] in *; lia].
Qed.
Lemma ins_one w t e : ins w (t ++ [e]) = ins w t ++ got w e.
Proof. apply snoc_flat. Qed.
Lemma seen_low t b : Run r c d t b -> forall v, In v (seen t) -> fst v < len (ins ToServer t).
Proof.
  induction 1 as [|t b e b' R IH S]; intros v I0; [destruct I0|]. rewrite ins_one, length_app. pose proof (Run_step _ _ _ _ _ _ _ R S) as R'. destruct (reached_low _ _ _ _ _ R') as (Lr & _). rewrite reached_one, ins_one, length_app in Lr.
  assert (Rm : forall l : list (nat * option nat), In v (removelast l) -> In v l) by (intros l; destruct l as [|x l _] using rev_ind; [auto|]; rewrite removelast_last, in_app_iff; auto).
  rewrite seen_one in I0. destruct e; try (specialize (IH _ I0); lia).
  - destruct en as [q|?|?]; try (specialize (IH _ I0); lia). apply in_app_or in I0 as [I0|[<-|[]]]; [|pose proof (solid_step _ _ _ _ _ _ _ _ _ R S); cbn in *; lia].
    assert (I1 : In v (seen t)) by (destruct (ahead t); auto). specialize (IH _ I1). lia.
  - pose proof (solid_head _ _ _ _ _ R S). destruct (ahead t); [specialize (IH _ I0); lia|]. apply in_app_or in I0 as [I0|[<-|[]]]; [specialize (IH _ I0)|cbn]; lia.
Qed.
Lemma cutting_back t e b : Run r c d (t ++ [e]) b -> Cutting (t ++ [e]) -> Cutting t.
Proof.
  intros R. destruct (run_last _ _ _ _ _ _ R) as (b0 & R0 & S). rewrite (cutting_seen _ _ _ _ _ R), (cutting_seen _ _ _ _ _ R0), !Forall_forall. intros H v I0. pose proof (seen_low _ _ R0 _ I0) as Lv. destruct (reached_low _ _ _ _ _ R0) as (_ & Lo).
  assert (W : forall z, In (fst v, z) (written (t ++ [e])) -> In (fst v, z) (written t)).
  { intros z Iz. destruct (written_more _ _ _ _ _ _ _ R0 S _ Iz) as [J|J]; [exact J|]. cbn [fst] in J. rewrite length_app in J. lia. }
  assert (K : In v (seen (t ++ [e])) \/ snd v = None /\ exists o, In (fst v, o) (seen (t ++ [e]))).
  { rewrite seen_one. destruct e; auto. 2: destruct (ahead t); [auto|left; apply in_or_app; auto]. destruct en as [q|?|?]; auto. destruct (ahead t) eqn:Ah; [|left; apply in_or_app; auto].
    destruct (ahead_last _ _ _ _ _ R0 Ah) as (l & El). rewrite El, removelast_last. rewrite El in I0. apply in_app_or in I0 as [I0|[<-|[]]]; [left; apply in_or_app; auto|]. right. split; [reflexivity|].
    destruct S as (_ & _ & Fa). cbn [xfacts] in Fa. destruct Fa as (_ & Ea & _). rewrite (reached_run _ _ _ _ _ R0) in Ea. exists (Some e). rewrite Ea. apply in_or_app. right. now left. }
  destruct K as [K|(E & o & K)]; destruct (H _ K) as (z & Iz & Ez); exists z; (split; [exact (W _ Iz)|]); [exact Ez|now rewrite E].
Qed.
Theorem cutting_kept t t' b : Run r c d (t ++ t') b -> Cutting (t ++ t') -> Cutting t.
Proof.
  revert b. induction t' as [|e t' IH] using rev_ind; intros b R; [now rewrite app_nil_r|]. rewrite app_assoc in *. intros H. destruct (run_last _ _ _ _ _ _ R) as (b0 & R0 & _). exact (IH _ R0 (cutting_back _ _ _ R H)).
Qed.
End Kept.

(** ** HF's rule cuts where the requests end *)
Lemma head_whole c d t b i q b' : XRun c d t b -> XStep c d b (XsHead i q) b' -> exists y, In y (begun t) /\ qi_at y = reached t.
Proof.
  destruct b as [k s]. intros R (O & _ & Fa). cbn [xfacts fst snd] in Fa. destruct Fa as (_ & Md).
  destruct (begun_sent _ _ _ _ _ R) as (us & Lu & Eb & Ec & Fu). destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & R2 & (w & Bw) & _).
  pose proof (server_log _ _ R2) as Q. cbn [Occurs SOccurs fst snd] in O. destruct O as (Hd & _). assert (Ne : s_in s <> []) by (exact (head_some _ _ (proj2 (proj2 Hd)))). rewrite Md in Q.
  assert (E : s_all s ++ (w ++ c_left k) = concat us) by (rewrite Ec, Bw, app_assoc; reflexivity).
  destruct (cut_alike _ _ _ _ _ _ _ _ _ Q Fu E) as (_ & Al).
  assert (Es : s_in s ++ (w ++ c_left k) = concat (skipn (len (s_log s)) us)).
  { rewrite Al, <- app_assoc in E. rewrite <- (firstn_skipn (len (s_log s)) us) in E at 2. rewrite concat_app in E. exact (app_inv_head _ _ _ E). }
  destruct (nth_error us (len (s_log s))) as [u|] eqn:N.
  - destruct (qinsts_at _ _ 0 0 _ _ Lu N) as (q1 & Ny). rewrite Eb. eexists. split; [exact (nth_error_In _ _ Ny)|]. cbn [qi_at Nat.add]. rewrite <- (reached_run _ _ _ _ _ (run_embeds _ _ _ _ R)). cbn [snd].
    unfold spos. rewrite Al at 1. rewrite length_app. lia.
  - apply nth_error_None in N. rewrite skipn_all2 in Es by exact N. cbn in Es. apply app_eq_nil in Es as [Z _]. contradiction.
Qed.
Theorem cutting_std c d t b : XRun c d t b -> Cutting t.
Proof.
  intros R. split.
  - intros x q I0 T. destruct (takes_whole _ _ _ _ _ _ R I0 T) as (y & N & S). exists y. split; [exact (nth_error_In _ _ N)|exact S].
  - intros t1 i q t2 E. subst t. apply run_embeds in R. destruct (run_at _ _ _ _ _ _ _ R) as (b0 & b1 & R0 & S). apply (step_std _ _ _ _ _ (run_kept _ _ _ _ _ R0)) in S.
    destruct (head_whole _ _ _ _ _ _ _ (run_returns _ _ _ _ R0) S) as (y & Iy & Ey). exists y. split; [|exact Ey]. unfold begun in *. rewrite flat_map_app. apply in_or_app. now left.
Qed.

(** ** The intermediary and all its connections *)
Section Cuts.
Variables (rd ru : rule) (cd : ccfg) (sd : scfg) (cu : ccfg) (su : scfg).
Local Abbreviation F := (h1_front cd sd).
Variable G : program F.
Definition Cuts (t : list (pev F)) : Prop := Cutting (down_ev (F := F) t) /\ forall c, Cutting (up_ev c t).
(** What is looked at: for each connection, where the requests were
    written, and what the server began and where that ended. *)
Definition sight : Type := (list (nat * nat) * list (nat * option nat))%type.
Definition look1 (t : list xev) : sight := (written t, seen t).
Definition look (t : list (pev F)) : sight * (nat -> sight) := (look1 (down_ev (F := F) t), fun c => look1 (up_ev c t)).
Definition Alike (a b : sight * (nat -> sight)) : Prop := fst a = fst b /\ forall c, snd a c = snd b c.
Definition Fine_ (v : sight) : Prop := Forall (Fits (fst v)) (snd v).
Theorem cuts_look t s : Pair rd ru cd sd cu su G t s -> (Cuts t <-> Fine_ (fst (look t)) /\ forall c, Fine_ (snd (look t) c)).
Proof.
  intros R. unfold Cuts, Fine_, look, look1. cbn [fst snd]. rewrite (cutting_seen _ _ _ _ _ (qa_pair_down _ _ _ _ _ _ _ _ _ R)). split; intros (A & B); (split; [exact A|]); intros c; destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R) as (b & Rb); apply (cutting_seen _ _ _ _ _ Rb), B.
Qed.
End Cuts.
Arguments Cuts {cd sd}. Arguments look {cd sd}.

(** B3.  The two executions may have different rules, configurations and
    programs; and each of them may be a prefix of a longer one. *)
Theorem look_enough rd ru cd sd cu su G t s rd' ru' cu' su' (G' : program (h1_front cd sd)) t' s' :
  Pair rd ru cd sd cu su G t s -> Pair rd' ru' cd sd cu' su' G' t' s' -> Alike (look t) (look t') -> (Cuts t <-> Cuts t').
Proof.
  intros R R' (A & B). rewrite (cuts_look _ _ _ _ _ _ _ _ _ R), (cuts_look _ _ _ _ _ _ _ _ _ R'), A. split; intros (X & Y); (split; [exact X|]); intros c; [rewrite <- B|rewrite B]; apply Y.
Qed.
Theorem cuts_std cd sd cu su G t s : PRun (F := h1_front cd sd) G cu su jfresh t s -> Cuts t.
Proof.
  intros R. split; [exact (cutting_std _ _ _ _ (h1_down _ _ _ _ _ _ _ R))|]. intros c. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c (proj2 (qa_pair_std _ _ _ _ _ _ _) R)) as (b & Rb). exact (cutting_std _ _ _ _ (run_returns _ _ _ _ Rb)).
Qed.
Theorem cuts_kept rd ru cd sd cu su G t t' s : Solid rd -> Solid ru -> Pair rd ru cd sd cu su G (t ++ t') s -> Cuts (t ++ t') -> Cuts t.
Proof.
  intros Sd Su R (A & B). destruct (records_kept (h1_front cd sd) t t') as (_ & _ & _ & _ & Ed & Eu). split.
  - pose proof (qa_pair_down _ _ _ _ _ _ _ _ _ R) as Rd. rewrite Ed in *. exact (cutting_kept _ _ _ Sd _ _ _ Rd A).
  - intros c. destruct (qa_pair_each _ _ _ _ _ _ _ _ _ c R) as (b & Rb). specialize (B c). rewrite Eu in *. exact (cutting_kept _ _ _ Su _ _ _ Rb B).
Qed.
