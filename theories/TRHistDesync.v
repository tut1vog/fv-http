(** * SD-2.0-X-A: past mechanisms and the independent definition of a desync

    [TRDesync.Desync] is said of deeds and does not know the core.  Of the
    mechanisms of [TRHistMech]:

    - [other_end_d], [over_read_d], [read_short_d], and with them all the
      others: each is a [D_message] in every execution, with any rules;
    - [two_ends_d], [two_in_one_d], and with them the mechanisms of
      [TRHistAny], whose messages break the rules: in every execution of
      [HXWrite.WRun], with any rules for both sides;
    - [view_fine]: that the server reads another request in the very octets
      of a message is no desync;
    - [waits_fine]: that it waits for content of a message which is over is
      none either, as the definition stands: no deed says that a party
      takes a message to go on beyond what it has. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response RRole HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFDuplexEx HFXRun HFXInst HFXOctets HFXPairEx QARead QARecv QABound TREnds TRBook TRCommon TRHop TRDesync TRHistMech TRHistOut TRHistEx TRHistView HXWrite HXWriteEx TRHistAny.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Theorem other_end_d t b y z : Links t b -> Taken_to t y z -> qi_at y < z -> z <> past y -> Desync (deeds1 t).
Proof.
  intros R (Iy & i & q & m & due & Ie) L Nz. destruct (begun_strict _ _ _ R Iy) as (cl & Nt & _). apply In_nth_error in Iy as (n & Ny). apply in_split in Ie as (t1 & t2 & E).
  assert (E' : t = (t1 ++ [XsTake i (Took q) (qi_at y) z m due]) ++ t2) by (rewrite <- app_assoc; exact E).
  pose proof R as R'. rewrite E' in R'. destruct (links_split _ _ _ R') as (b1 & R1). pose proof (H_take t _ _ _ _ _ E' (take_got _ _ _ _ _ _ _ _ R1 L)) as G. replace (qi_at y + (z - qi_at y)) with z in G by lia.
  assert (T0 : 0 < len (qi_text y)) by (destruct (qi_text y); [now destruct Nt|cbn; lia]). pose proof (H_ask t _ _ Ny) as P. fold (past y) in P. left.
  destruct (Nat.lt_ge_cases z (past y)) as [K|K]; [exact (DM_short _ _ _ _ _ _ P G K)|]. refine (DM_long _ _ _ _ _ _ P G _). unfold past in *. lia.
Qed.
Lemma headed_end t y z : In y (begun t) -> (exists rest, Headed (qi_text y) rest /\ rest <> [] /\ z + len rest = past y) -> qi_at y < z /\ z <> past y.
Proof.
  intros _ (rest & H & N & E). destruct (headed_cut _ _ H) as (h & Et & Nh). unfold past in *. rewrite Et, length_app in *. destruct h; [now destruct Nh|]. destruct rest; [now destruct N|]. cbn [length] in *. lia.
Qed.
Theorem head_only_d t b y z : Links t b -> Head_only t y z -> Desync (deeds1 t).
Proof. intros R [T Re _]. destruct (headed_end _ _ _ (proj1 T) Re) as [L N]. exact (other_end_d _ _ _ _ R T L N). Qed.
Theorem length_unread_d t b : Links t b -> M_length_unread t -> Desync (deeds1 t).
Proof. intros R (y & z & _ & _ & H). exact (head_only_d _ _ _ _ R H). Qed.
Theorem pause_d t b : Links t b -> M_pause t -> Desync (deeds1 t).
Proof. intros R (y & z & t1 & t2 & i & q & m & due & _ & H & _). exact (head_only_d _ _ _ _ R H). Qed.
Theorem coding_unknown_d t b : Links t b -> M_coding_unknown t -> Desync (deeds1 t).
Proof. intros R (y & z & _ & _ & H). exact (head_only_d _ _ _ _ R H). Qed.
Theorem radix_d t b : Links t b -> M_radix t -> Desync (deeds1 t).
Proof.
  intros R (y & z & v & rest & _ & _ & H & _ & T & E & L & _). destruct (headed_cut _ _ H) as (h & Et & Nh). unfold past in E. rewrite Et, length_app in E. assert (0 < len h) by (destruct h; [now destruct Nh|cbn; lia]).
  refine (other_end_d _ _ _ _ R T _ _); [lia|unfold past; rewrite Et, length_app; lia].
Qed.
(** The abstract mechanisms, and their two ends met. *)
Theorem inside_d t b : Links t b -> M_inside t -> Desync (deeds1 t).
Proof. intros R (y & z & T & L & _). exact (other_end_d _ _ _ _ R T ltac:(lia) ltac:(lia)). Qed.
Theorem beyond_d t b : Links t b -> M_beyond t -> Desync (deeds1 t).
Proof. intros R (y & y' & z & T & N & _ & _ & L). refine (other_end_d _ _ _ _ R T _ _); [|lia]. unfold past in L. lia. Qed.
Lemma file_there t i r a z fin m : In (XcRead i r a z fin m) t -> a < z -> deeds1 t (Got false a z true).
Proof. intros I L. refine (H_read t i a z fin (switched m) _ L). unfold files_. apply in_flat_map. exists (XcRead i r a z fin m). split; [exact I|now left]. Qed.
Lemma given_there t g : In g (gens t) -> deeds1 t (Put false (ri_at g) (Nat.min (stop g) (wrote_ t)) Open_).
Proof. rewrite <- gives_gens, in_map_iff. intros ([[g' l] s] & E & I). cbn in E. subst g'. exact (H_reply_out t _ _ _ I). Qed.
Theorem over_read_d t i r a g : Over_read t i r a g -> Desync (deeds1 t).
Proof. intros (z & fin & m & Ie & Ig & A & W). left. exact (DM_across _ _ _ _ _ _ _ _ (given_there _ _ Ig) (file_there _ _ _ _ _ _ _ Ie ltac:(lia)) A W). Qed.
Theorem head_length_d t : M_head_length t -> Desync (deeds1 t).
Proof. intros (i & r & g & g' & _ & _ & _ & H). exact (over_read_d _ _ _ _ _ H). Qed.
Theorem interim_open_d t : M_interim_open t -> Desync (deeds1 t).
Proof. intros (i & r & g & g' & _ & _ & _ & H). exact (over_read_d _ _ _ _ _ H). Qed.
Theorem read_past_d t : M_over_read t -> Desync (deeds1 t).
Proof. intros (i & r & g & g' & _ & _ & H). exact (over_read_d _ _ _ _ _ H). Qed.
Theorem read_short_d t g z : Read_short t g z -> Desync (deeds1 t).
Proof. intros (i & r & fin & m & Ig & Ie & L). left. exact (DM_short _ _ _ _ _ _ (given_there _ _ Ig) (file_there _ _ _ _ _ _ _ Ie ltac:(lia)) (proj2 L)). Qed.
Theorem second_inside_d t : M_second_inside t -> Desync (deeds1 t).
Proof. intros (g & z & i & r & z' & fin & m & H & _). exact (read_short_d _ _ _ H). Qed.

(** ** Messages that break the rules *)
Section Any.
Variables (w : wrule) (h : krule) (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation run := (WRun w h r c d).
Lemma apart_d t b y i q z m due : run t b -> In y (begun t) -> In (XsTake i (Took q) (qi_at y) z m due) t -> qi_at y < z -> qi_text y <> [] -> z <> past y -> Desync (deeds1 t).
Proof.
  intros R Iy Ie L Nt Nz. apply In_nth_error in Iy as (n & Ny). apply in_split in Ie as (t1 & t2 & E). assert (E' : t = (t1 ++ [XsTake i (Took q) (qi_at y) z m due]) ++ t2) by (rewrite <- app_assoc; exact E).
  pose proof R as R'. rewrite E' in R'. destruct (write_split _ _ _ _ _ _ _ _ R') as (b1 & R1). pose proof (H_take t _ _ _ _ _ E' (write_got _ _ _ _ _ _ _ _ _ _ _ _ _ R1 L)) as G. replace (qi_at y + (z - qi_at y)) with z in G by lia.
  assert (T0 : 0 < len (qi_text y)) by (destruct (qi_text y); [now destruct Nt|cbn; lia]). pose proof (H_ask t _ _ Ny) as P. unfold past in Nz. left.
  destruct (Nat.lt_ge_cases z (qi_at y + len (qi_text y))) as [K|K]; [exact (DM_short _ _ _ _ _ _ P G K)|]. refine (DM_long _ _ _ _ _ _ P G _). lia.
Qed.
Theorem two_ends_d t b y A B : run t b -> Two_ends t y A B -> Desync (deeds1 t).
Proof. intros R (_ & z & x & (Iy & i & q & m & due & Ie) & _ & Nt & L & Nz). exact (apart_d _ _ _ _ _ _ _ _ R Iy Ie L Nt Nz). Qed.
Theorem cl_te_d t b : run t b -> M_cl_te t -> Desync (deeds1 t).
Proof. intros R (y & ln & tr & _ & _ & H). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem te_cl_d t b : run t b -> M_te_cl t -> Desync (deeds1 t).
Proof. intros R (y & ln & tr & B & _ & _ & H). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem te_te_d t b : run t b -> M_te_te t -> Desync (deeds1 t).
Proof. intros R (y & ln & tr & ln' & tr' & _ & H). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem header_d t b : run t b -> M_header t -> Desync (deeds1 t).
Proof. intros R (y & H). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem length_short_d t b : run t b -> M_length_short t -> Desync (deeds1 t).
Proof. intros R (y & _ & H & _). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem pieces_unmeant_d t b : run t b -> M_pieces_unmeant t -> Desync (deeds1 t).
Proof. intros R (y & ln & tr & _ & H). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem length_long_d t b : run t b -> M_length_long t -> Desync (deeds1 t).
Proof. intros R (y & y' & z & _ & H & _). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem early_d t b : run t b -> M_early t -> Desync (deeds1 t).
Proof. intros R (y & y' & z & t1 & t2 & g & cl & _ & _ & H & _). exact (two_ends_d _ _ _ _ _ R H). Qed.
Theorem two_in_one_d t b : run t b -> M_two_in_one t -> Desync (deeds1 t).
Proof.
  intros R (y & u1 & u2 & q1 & q2 & i & j & m & m' & due & due' & c1 & c2 & Iy & E & U1 & U2 & T & _). pose proof (octets_some _ _ _ _ U1) as L1. pose proof (octets_some _ _ _ _ U2) as L2.
  refine (apart_d _ _ _ _ _ _ _ _ R Iy T _ _ _); [lia|rewrite E; destruct u1; [cbn in L1; lia|discriminate]|unfold past; rewrite E, length_app; lia].
Qed.
End Any.

(** ** What is none *)
Lemma in_front {A} (x : A) l t1 t2 : x :: l = t1 ++ t2 -> t1 = [] \/ exists t0, t1 = x :: t0 /\ l = t0 ++ t2.
Proof. destruct t1 as [|y t0]; [now left|]. cbn. intros [= <- E]. right. eauto. Qed.
Ltac fronts H := let t0 := fresh "t0" in let E := fresh "E" in first [apply in_front in H as [->|(t0 & -> & E)]; [|fronts E]|destruct (app_eq_nil _ _ (eq_sym H)) as [-> _]].
Lemma waits_got t1 t2 a n f : waits_ = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> a = 0 /\ n = 0 /\ f = false.
Proof. unfold waits_. intros H I. fronts H; vm_compute in I; repeat match goal with I : _ \/ _ |- _ => destruct I as [I|I] end; try contradiction; injection I as <- <- <-; auto. Qed.
Lemma waits_deeds d : deeds1 waits_ d -> d = Put true 0 (len ga) Over \/ d = Asked (true, 0) 0 \/ d = Got true 0 0 false.
Proof.
  intros H. destruct H as [i y N|i y N|t1 t2 a n f E I|g l s I _|g l s I|g l s I _ _|g l s I|g l s a n I _|g l s I _|i a z f s I|i a z f s p I _|i a z f s I _]; try (vm_compute in I; contradiction).
  - destruct i as [|[|i]]; cbn in N; try discriminate N. injection N as <-. now left.
  - destruct i as [|[|i]]; cbn in N; try discriminate N. injection N as <-. right. now left.
  - destruct (waits_got _ _ _ _ _ E I) as (-> & -> & ->). right. now right.
Qed.
Theorem waits_fine : ~ Desync (deeds1 waits_).
Proof.
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G L|l a z e a' z' v P G L M|l a z e z' P G L|l a z z' v P G L|l a z z' P G L]; apply waits_deeds in P as [P|[P|P]]; try discriminate P; apply waits_deeds in G as [G|[G|G]]; try discriminate G; injection P; injection G; intros; subst; lia || discriminate.
  - destruct D as (l & a & z & e & p & q & n & n' & _ & _ & M & _). apply waits_deeds in M as [M|[M|M]]; discriminate M.
  - destruct D as [m q n n' M|l a z e p n _ _ M|m r q q' q0 M|m r q q' M|m r q M]; apply waits_deeds in M as [M|[M|M]]; discriminate M.
  - destruct D as (m & x & y & M & _). apply waits_deeds in M as [M|[M|M]]; discriminate M.
Qed.
(** Whatever else happened: with another request read in the same octets,
    the deeds are the same. *)
Theorem same_deeds f t d : (forall i q, req_method (f i q) = req_method q) -> deeds1 (renamed f t) d <-> deeds1 t d.
Proof.
  intros S. pose proof (begun_same f t) as B. pose proof (gives_same f t) as G. pose proof (files_same f t) as F. pose proof (book_same f t) as K. pose proof (wrote_same f t) as W. split; intros H.
  - destruct H as [i y N|i y N|t1 t2 a n g E I|g l s I Fr|g l s I|g l s I Fr Sh|g l s I|g l s a n I N|g l s I N|i a z g s I L|i a z g s p I L|i a z g s I L]; rewrite ?B, ?G, ?F, ?K, ?W in *.
    + exact (H_ask t _ _ N).
    + exact (H_asked t _ _ N).
    + apply cut_back in E as (u1 & u2 & -> & -> & _). rewrite book_same in I. exact (H_take _ u1 u2 _ _ _ eq_refl I).
    + exact (H_reply t _ _ _ I Fr).
    + exact (H_reply_out t _ _ _ I).
    + exact (H_reply_shut t _ _ _ I Fr (proj1 (shut_same _ _) Sh)).
    + exact (H_then_s t _ _ _ I).
    + exact (H_made t _ _ _ _ _ I N).
    + exact (H_unasked t _ _ _ I N).
    + exact (H_read t _ _ _ _ _ I L).
    + exact (H_used t _ _ _ _ _ _ I L).
    + exact (H_then_c t _ _ _ _ _ I L).
  - destruct H as [i y N|i y N|t1 t2 a n g E I|g l s I Fr|g l s I|g l s I Fr Sh|g l s I|g l s a n I N|g l s I N|i a z g s I L|i a z g s p I L|i a z g s I L]; [rewrite <- B in N|rewrite <- B in N| |rewrite <- G in I|rewrite <- G in I|rewrite <- G in I|rewrite <- G in I|rewrite <- G in I; rewrite <- K in N|rewrite <- G in I; rewrite <- K in N|rewrite <- F in I|rewrite <- F in I|rewrite <- F in I].
    + exact (H_ask _ _ _ N).
    + exact (H_asked _ _ _ N).
    + subst t. rewrite <- (book_same f t1) in I. exact (H_take _ (renamed f t1) (renamed f t2) _ _ _ (map_app _ _ _) I).
    + exact (H_reply _ _ _ _ I Fr).
    + pose proof (H_reply_out _ _ _ _ I) as X. rewrite W in X. exact X.
    + pose proof (H_reply_shut _ _ _ _ I Fr (proj2 (shut_same f t) Sh)) as X. rewrite W in X. exact X.
    + exact (H_then_s _ _ _ _ I).
    + exact (H_made _ _ _ _ _ _ I N).
    + exact (H_unasked _ _ _ _ I N).
    + exact (H_read _ _ _ _ _ _ I L).
    + exact (H_used _ _ _ _ _ _ _ I L).
    + exact (H_then_c _ _ _ _ _ _ I L).
Qed.
Theorem view_d t0 t : M_view t0 t -> (Desync (deeds1 t) <-> Desync (deeds1 t0)).
Proof. intros (f & S & ->). split; apply desync_more; intros d; apply (same_deeds f t0 d S). Qed.
Section View.
Variable q : request.
Lemma view_got t1 t2 a n f : view_ q = t1 ++ t2 -> In (a, n, f) (bk_got (book_of t1)) -> a = 0 /\ n = len ga /\ f = true.
Proof. unfold view_. intros H I. fronts H; vm_compute in I; repeat match goal with I : _ \/ _ |- _ => destruct I as [I|I] end; try contradiction; injection I as <- <- <-; auto. Qed.
Lemma view_deeds d : deeds1 (view_ q) d -> d = Put true 0 (len ga) Over \/ d = Asked (true, 0) 0 \/ d = Got true 0 (len ga) true \/ (exists e, d = Put false 0 (len ok3) e /\ e <> Cut) \/ (exists b, d = Then_ b (false, 0) Ends_) \/ d = Made_at (false, 0) (true, 0) \/ d = Got false 0 (len ok3) true \/ exists p, d = Used (false, p) 0.
Proof.
  intros H. destruct H as [i y N|i y N|t1 t2 a n f E I|g l s I _|g l s I|g l s I _ _|g l s I|g l s a n I B|g l s I B|i a z f s I|i a z f s p I _|i a z f s I _].
  - destruct i as [|[|i]]; cbn in N; try discriminate N. injection N as <-. now left.
  - destruct i as [|[|i]]; cbn in N; try discriminate N. injection N as <-. right. now left.
  - destruct (view_got _ _ _ _ _ E I) as (-> & -> & ->). do 2 right. now left.
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <-. do 3 right. left. exists Over. split; [reflexivity|discriminate].
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <-. do 3 right. left. exists Open_. split; [vm_compute; reflexivity|discriminate].
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <-. do 3 right. left. exists Over. split; [vm_compute; reflexivity|discriminate].
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <-. do 4 right. left. now exists false.
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <-. vm_compute in B. injection B as <- _. do 5 right. now left.
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <-. vm_compute in B. discriminate B.
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <- <- <-. do 6 right. now left.
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <- <- <-. do 7 right. now exists p.
  - cbn in I. destruct I as [I|[]]. injection I as <- <- <- <- <-. do 4 right. left. now exists true.
Qed.
Ltac sees H := apply view_deeds in H as [H|[H|[H|[(? & H & ?)|[(? & H)|[H|[H|(? & H)]]]]]]]; try discriminate H.
Theorem view_fine : ~ Desync (deeds1 (view_ q)).
Proof.
  intros [D|[D|[D|D]]].
  - destruct D as [l a z e a' z' v P G L|l a z e a' z' v P G L M|l a z e z' P G L|l a z z' v P G L|l a z z' P G L]; sees P; sees G; injection P; injection G; intros; subst; try discriminate; try congruence; lia.
  - destruct D as (l & a & z & e & p & q0 & n & n' & _ & _ & M & A & U & N). sees M. sees A. sees U. injection A as _ ->. injection U as _ ->. now apply N.
  - destruct D as [m q0 n n' _ A U N|l a z e p n _ _ M|m r q0 q' q1 M|m r q0 q' M|m r q0 M]; try (sees M; fail). sees A. sees U. injection A as _ ->. injection U as _ ->. now apply N.
  - destruct D as (m & x & y & A & B & N). sees A. sees B. injection A as _ _ ->. injection B as _ _ ->. now apply N.
Qed.
End View.
