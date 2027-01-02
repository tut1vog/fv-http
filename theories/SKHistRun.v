(** * SK-Q7-E3-C3 (file SKHistRun): the history of a cache, with dates in the
      place of strong tags and with several parts that broke off (T147, T148)

    [SKPartRun] with two things more.  The groups, the acts, the notes and the
    leave to answer are the same.

    What may be stored:
    - [Cut_bit]: a 206 of several parts that is not there to its end, with
      the pieces that [SKPartMany.Read_many] reads.  The other conditions are
      those of HF's [store].  HF has no such case: [HFCacheRange.extracted]
      would need one constructor more.  [New_part] is either.

    What may be put together, and what a 304 may update:
    - [Tag_link]: one strong tag, as in [SKPartRun];
    - [Date_link]: one Last-Modified, and on both sides one message that
      itself has a Date of a later second, and two requests that select one
      representation.  On the side of the group it is asked of one response
      as it was received, and not of the fields that are stored: a 304 gives
      these its Date, and the old Last-Modified stays ([SKHistEx.date_lent]
      is where this goes wrong).

    What follows, with an origin that says the truth:
    - [hist_inv]: one content for all that a group rests on;
    - [hist_answers]: [SKPartRun.grant_answers] for such a history;
    - [hist_fill], [hist_after_write]: the same for an answer that waited for
      a part or a 304, and after a write;
    - [old_hist], [old_grant]: a history of [SKPartRun] is one here.

    [sure] is for which messages the client trusts the dates.  [Dates_]: then
    they are true.  No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Grammar Spec H1Ser Conditional Range Cache CacheMore Origin Client206 HFContext HFOrigin HFStatus HFMultipart HFReceive HFCacheRange HFCacheRangeUnion HFCacheRangeHeaders HFCacheRangeInvalidation HFCacheValidate HFCacheValidateRequest HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse SKReuse SKCacheRun SKCacheGrant SKPart SKPartRun SKPartMany SKPartDate.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma overlay_from p old new e : resp_etag (overlay p old new) = Some e -> resp_etag old = Some e \/ resp_etag new = Some e.
Proof.
  unfold overlay. set (sel := select_fields _ new). intros H. assert (S : field_values s_etag sel = [] \/ field_values s_etag sel = field_values s_etag new) by (unfold sel; rewrite selected; destruct (_ || _); auto).
  destruct (field_values s_etag sel) as [|v l] eqn:F.
  - left. rewrite <- H. symmetry. apply tag_of_same. exact (update_raw_keeps _ _ _ F).
  - right. destruct S as [S|S]; [discriminate S|]. rewrite <- H. apply tag_of_same. rewrite update_raw_replaces by (rewrite F; discriminate). congruence.
Qed.
Lemma refreshed_from p fs s a b e : resp_etag (s_resp (HFCacheValidateUpdate.refreshed p fs s a b)) = Some e -> resp_etag (s_resp s) = Some e \/ resp_etag fs = Some e.
Proof.
  cbn [HFCacheValidateUpdate.refreshed s_resp]. intros T. destruct (skipped p s_etag) eqn:Sk; [left; rewrite <- T; apply tag_of_same; symmetry; apply retained; now left|].
  destruct (field_values s_etag fs) as [|v l] eqn:F; [left; rewrite <- T; apply tag_of_same; symmetry; apply retained; now right|].
  right. rewrite <- T. apply tag_of_same. symmetry. apply replaced; [exact Sk|congruence].
Qed.

Section Run.
Context {X : Type}.
Variable Saw : X -> exch -> bool -> Prop.
Variable Window : X -> nat -> Prop.
Variable rl : rules.
Variable sure : list field -> bool.
Variable reg : registry.
Variable strict : bool.
Variable cap : capability.
(** The two requests select one representation. *)
Variable Sel : request -> request -> Prop.
Local Abbreviation group := (@SKPartRun.group X).
Local Abbreviation bit := (@SKPartRun.bit X).
Local Abbreviation pnote := (@SKPartRun.pnote X).
Local Abbreviation pact := (@SKPartRun.pact X).
Local Abbreviation ans_ := (fun ex : exch => rfields (x_ans ex)).

(** ** What is stored *)
Definition Cut_bit (x : X) (ex : exch) (ended : bool) (z : bit) : Prop := ended = false /\ exists impl policy ignore reason bs ps, storage_ok policy (ans_ ex) /\
  permitted (admission impl standard rl (record_of ex) (store_headers policy (ans_ ex)) ignore reason) cap (encountered (x_ask ex) (x_ans ex)) (req_method (x_ask ex)) (status (x_ans ex)) true /\
  Read_many (x_ans ex) bs ps /\ ps <> [] /\ z = Bit x ex false ps.
Definition New_part (x : X) (ex : exch) (ended : bool) (z : bit) : Prop := New_bit rl cap x ex ended z \/ Cut_bit x ex ended z.

(** ** What goes with what *)
Definition Tag_link (e : etag) (ex : exch) (G : group) : Prop := resp_etag (ans_ ex) = Some e /\ weak e = false /\ resp_etag (s_resp (g_st G)) = Some e.
Definition Says_date (l : nat) (ex : exch) : Prop := Told_after (config rl) (ans_ ex) l /\ sure (ans_ ex) = true.
Definition Date_link (ex : exch) (G : group) : Prop := exists l y ey, Says_date l ex /\ In (y, ey) (exchanges G) /\ Says_date l ey /\ Sel (x_ask ex) (x_ask ey) /\ Sel (x_ask ey) (x_ask ex).
Definition Link (ex : exch) (G : group) : Prop := (exists e, Tag_link e ex G) \/ Date_link ex G.
Record Joins_by (p : field_policy) (z : bit) (G : group) (Gs : list group) : Prop := Joins_by_ {
  jb_link : (exists e, forall H, In H (G :: Gs) -> Tag_link e (b_ex z) H) \/ forall H, In H (G :: Gs) -> Date_link (b_ex z) H;
  jb_new : Gets z /\ target_of (x_ask (b_ex z)) = Some (g_id G);
  jb_old : forall H, In H (G :: Gs) -> g_id H = g_id G /\ Forall Gets (bits H);
  jb_last : forall H, In H Gs -> s_resp_time (g_st H) <= s_resp_time (g_st G);
  jb_fields : refresh_ok p (rfields (b_ans z)) }.

(** ** The steps *)
Inductive hstores (x : X) (ex : exch) (ended : bool) (c : list group) : list group -> Prop :=
| Hs_no : hstores x ex ended c c
| Hs_new z tg : New_part x ex ended z -> target_of (x_ask ex) = Some tg -> hstores x ex ended c (Group (Slot tg (record_of ex) false) z [] [] 0 :: c)
| Hs_join z p st' G Gs rest : New_part x ex ended z -> Joins_by p z G Gs -> Head_of p ex G Gs st' -> incl (G :: Gs) c -> incl rest c -> hstores x ex ended c (joined strict st' z G Gs :: rest).
(** A 304 updates only what it has a [Link] with; what is not updated though
    HF's rule has it as a hit is dropped. *)
Inductive hrenew (y : X) (ey : exch) (hits : list stored) (changes : pairs) : list group -> list group -> Prop :=
| Hn_nil : hrenew y ey hits changes [] []
| Hn_same G l l' : ~ In (g_st G) hits -> hrenew y ey hits changes l l' -> hrenew y ey hits changes (G :: l) (G :: l')
| Hn_new G st' l l' : In (g_st G, st') changes -> Persists rl ey st' -> Link ey G -> hrenew y ey hits changes l l' -> hrenew y ey hits changes (G :: l) (renewed_g strict y ey G st' :: l')
| Hn_drop G l l' : hrenew y ey hits changes l l' -> hrenew y ey hits changes (G :: l) l'.
Inductive hstep (t : nat) (c : list group) : pact -> list group -> Prop :=
| H_took x ex ended c0 c' : Saw x ex ended -> x_got ex = t -> Swept_g reg t ex c c0 -> hstores x ex ended c0 c' -> hstep t c (PTook x ex ended) c'
| H_checked b y ey pol pool hits changes c' : Saw y ey true -> x_got ey = t -> conditions_only b (x_ask ey) ->
    validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) (map g_st c) (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
    hrenew y ey hits changes c c' -> hstep t c (PChecked b y ey changes) c'
| H_dropped c' : incl c' c -> hstep t c PDropped c'.
Inductive hrun : list pnote -> nat -> list group -> Prop :=
| HR_new : hrun [] 0 []
| HR_step past t0 c t a c' : hrun past t0 c -> t0 <= t -> hstep t c a c' -> hrun (PNote t a c :: past) t c'.
(** The leave to answer.  If it rests on a 304, this has a [Link] with what
    it is taken to confirm. *)
Definition Fit_now (past : list pnote) (t : nat) (b : request) (G' : group) : Prop := exists y ey changes c0 rest G st', past = PNote t (PChecked b y ey changes) c0 :: rest /\ In G c0 /\ In (g_st G, st') changes /\ G' = renewed_g strict y ey G st' /\ Link ey G.
Definition HGrant (past : list pnote) (t : nat) (c : list group) (w : want) (obs : observation) (G : group) (out : list field) (g : basis) : Prop :=
  PGrant Window rl strict past t c w obs G out g /\ (g = On_check -> Fit_now past t (w_ask w) G).

Lemma hrenew_in y ey hits changes c c' G' : hrenew y ey hits changes c c' -> In G' c' -> In G' c \/ exists G st', In G c /\ G' = renewed_g strict y ey G st' /\ In (g_st G, st') changes /\ Link ey G.
Proof.
  induction 1 as [|i l l' N S IH|i st' l l' P Q K S IH|i l l' S IH]; intros I; [destruct I|destruct I as [<-|I]|destruct I as [<-|I]|]; try (destruct (IH I) as [J|(j & s & J & H)]; [left; now right|right; exists j, s; split; [now right|exact H]]); [left; now left|right; exists i, st'; split; [now left|auto]].
Qed.
Lemma new_part_ok x ex ended z : New_part x ex ended z -> b_from z = x /\ b_ex z = ex /\ b_end z = ended.
Proof. intros [N|(-> & im & po & ig & re & bs & ps & _ & _ & _ & _ & ->)]; [destruct (new_bit_ok _ _ _ _ _ _ N) as (A & B & C & _); auto|auto]. Qed.

(** ** What a group rests on *)
Definition Plain_read (z : bit) : Prop := Read (b_ans z) (b_end z) (b_ps z) /\ (b_end z = false -> status (b_ans z) = 206 -> values s_content_range (b_ans z) <> []).
Definition Reads_ (z : bit) : Prop := Plain_read z \/ exists bs, Read_many (b_ans z) bs (b_ps z).
Lemma new_part_reads x ex ended z : New_part x ex ended z -> Gets z -> Reads_ z.
Proof. intros [N|(-> & im & po & ig & re & bs & ps & _ & _ & R & _ & ->)] G; [left; exact (proj2 (proj2 (proj2 (new_bit_ok _ _ _ _ _ _ N))) G)|right; exists bs; exact R]. Qed.
Record Base (t : nat) (G : group) : Prop := Base_ {
  ba_bits : forall z, In z (bits G) -> Saw (b_from z) (b_ex z) (b_end z) /\ x_got (b_ex z) <= t /\ target_of (x_ask (b_ex z)) = Some (g_id G) /\ (Gets z -> Reads_ z);
  ba_uri : s_uri (g_st G) = req_target (x_ask (b_ex (g_root G)));
  ba_tag : forall e, resp_etag (s_resp (g_st G)) = Some e -> exists y ey, In (y, ey) (exchanges G) /\ resp_etag (ans_ ey) = Some e;
  ba_checks : forall y ey, In (y, ey) (g_checks G) -> Saw y ey true /\ x_got ey <= t /\ status (x_ans ey) = 304 /\ target_of (x_ask ey) = Some (g_id G) }.
(** The length, as the client was told it: also by the header of a part that
    came before the response broke off. *)
Definition Told_by (z : bit) (n : nat) : Prop := (Plain_read z /\ Told_of z n) \/ exists bs b x y, Read_many (b_ans z) bs (b_ps z) /\ In b bs /\ client_part (b_fields b) = Some (CRSat x y n).
Definition Whole_by (G : group) (d : bytes) : Prop := (forall i v, has_byte (pool_of G) i v <-> has_byte [mkPiece 0 d] i v) /\ exists z, In z (bits G) /\ Told_by z (len d).

(** ** The origin *)
Variable W : world.
Variable year : nat.
Variable sec : nat -> nat.
Variable Made : request -> nat -> resp -> Prop.
Variable Asked_by : X -> Prop.
Hypothesis True_ : forall q t a, Made q t a -> True_all W year t q a.
Hypothesis Own : forall x ex ended, Saw x ex ended -> Owned_part Made Asked_by x ex ended.
Hypothesis Strong_ : Strong_res W.
Hypothesis Dated_ : Dated_world W sec Sel.
Hypothesis Dates_ : forall q t a, Made q t a -> sure (rfields a) = true -> Tells_dates W (config rl) sec t q a.
Hypothesis Same_uri : forall u v, same_target rl u v -> u = v.

(** The resource had [b] when this one was made; and the dates in it, if
    they are trusted, are true. *)
Definition Has_ (b : bytes) (z : X) (ez : exch) : Prop := exists g r, g <= x_got ez /\ (Asked_by z -> x_sent ez <= g) /\ W g (x_ask ez) = Some r /\ sh_body r = b /\ Tells r (x_ans ez) /\ (sure (ans_ ez) = true -> Tells_dates W (config rl) sec g (x_ask ez) (x_ans ez)).
Lemma has_had b z ez : Has_ b z ez -> exists g, Had W Asked_by b z ez g.
Proof. intros (g & r & L & As & E & B & _). exists g. split; [exact L|]. split; [exact As|eauto]. Qed.
Lemma dates_kept g q a a' e : Received a a' e -> Tells_dates W (config rl) sec g q a -> Tells_dates W (config rl) sec g q a'.
Proof. intros (_ & F & _) D. unfold Tells_dates in *. now rewrite F. Qed.
Theorem linked_tag b b' z ez y ey tg e : Has_ b z ez -> Has_ b' y ey -> target_of (x_ask ez) = Some tg -> target_of (x_ask ey) = Some tg -> resp_etag (ans_ ez) = Some e -> resp_etag (ans_ ey) = Some e -> weak e = false -> b' = b.
Proof. intros (g & r & _ & _ & E & <- & T & _) (g' & r' & _ & _ & E' & <- & T' & _) Tg Tg' Te Te' K. exact (Strong_ _ _ _ _ _ _ _ _ Tg' Tg E' E (T' _ Te') (T _ Te) K). Qed.
Theorem linked_date b b' z ez y ey l : Has_ b z ez -> Has_ b' y ey -> Says_date l ez -> Says_date l ey -> Sel (x_ask ez) (x_ask ey) -> Sel (x_ask ey) (x_ask ez) -> b' = b.
Proof.
  intros (g & r & _ & _ & E & <- & _ & D) (g' & r' & _ & _ & E' & <- & _ & D') (T & S) (T' & S') L L'. specialize (D S). specialize (D' S'). destruct (Nat.le_ge_cases g' g) as [O|O].
  - exact (dates_agree W (config rl) sec Sel Dated_ _ _ _ _ _ _ _ _ _ O L' E E' D D' (proj1 T) T').
  - symmetry. exact (dates_agree W (config rl) sec Sel Dated_ _ _ _ _ _ _ _ _ _ O L E' E D' D (proj1 T') T).
Qed.
Lemma bit_has z tg : Saw (b_from z) (b_ex z) (b_end z) -> target_of (x_ask (b_ex z)) = Some tg -> Gets z -> Reads_ z -> exists b, Has_ b (b_from z) (b_ex z) /\ Forall (true_piece b) (b_ps z) /\ forall n, Told_by z n -> n = len b.
Proof.
  intros S _ (Gm & Ct) R. destruct (Own _ _ _ S) as (g & a & Md & Rc & L & Lo). pose proof (True_ _ _ _ Md) as T.
  assert (K : exists r, W g (x_ask (b_ex z)) = Some r /\ Tells r (b_ans z) /\ Forall (true_piece (sh_body r)) (b_ps z)).
  { destruct R as [(Rd & _)|(bs & Rd)]; [destruct (read_true _ _ _ _ _ _ _ _ T Rc Rd Gm Ct) as (r & E & Te & F & _)|destruct (many_true _ _ _ _ _ _ _ _ _ T Rc Rd Gm) as (r & E & Te & F & _)]; eauto. }
  destruct K as (r & E & Te & F). exists (sh_body r). split; [|split; [exact F|]].
  - exists g, r. split; [exact L|]. split; [exact Lo|]. split; [exact E|]. split; [reflexivity|]. split; [exact Te|]. intros Sr. apply (dates_kept _ _ _ _ _ Rc). apply (Dates_ _ _ _ Md). destruct Rc as (_ & Fl & _). unfold b_ans in Fl. now rewrite <- Fl.
  - intros n [((Rd & Nr) & Tn)|(bs & b & x & y & Rd & Ib & C)].
    + destruct (told_made W year (Source (x_ask (b_ex z)) g a (b_ans z) (b_end z) (b_ps z)) n) as (r' & E' & Q); [|exact Tn|exact Nr|cbn in E'; rewrite E in E'; injection E' as <-; exact Q]. split; [exact T|]. split; [exact Rc|]. split; [exact Rd|split; [exact Gm|exact Ct]].
    + destruct (many_true _ _ _ _ _ _ _ _ _ T Rc Rd Gm) as (r' & E' & _ & _ & Nn). rewrite E in E'. injection E' as <-. exact (Nn _ _ _ _ Ib C).
Qed.
Lemma check_has y ey : Saw y ey true -> status (x_ans ey) = 304 -> exists b, Has_ b y ey.
Proof.
  intros S Nm. destruct (Own _ _ _ S) as (g & a & Md & Rc & L & Lo). pose proof Rc as (Rs & Rf & _). destruct (proj2 (proj1 (True_ _ _ _ Md)) ltac:(congruence)) as (r & E & T & _). exists (sh_body r), g, r.
  split; [exact L|]. split; [exact Lo|]. split; [exact E|]. split; [reflexivity|]. split; [intros e; rewrite Rf; apply T|]. intros Sr. apply (dates_kept _ _ _ _ _ Rc). apply (Dates_ _ _ _ Md). now rewrite <- Rf.
Qed.
Definition One_ (G : group) : Prop := exists b, (forall z ez, In (z, ez) (exchanges G) -> Has_ b z ez) /\ forall z, In z (bits G) -> Forall (true_piece b) (b_ps z) /\ forall n, Told_by z n -> n = len b.
Definition Good (t : nat) (G : group) : Prop := Base t G /\ (Body_get G -> One_ G).

Lemma base_later t t' G : t <= t' -> Base t G -> Base t' G.
Proof.
  intros L [A B C E]. constructor; auto.
  - intros z I. destruct (A z I) as (S & G0 & R). split; [exact S|]. split; [lia|exact R].
  - intros y ey I. destruct (E y ey I) as (S & G0 & R). split; [exact S|]. split; [lia|exact R].
Qed.
Lemma base_at t G y ey : Base t G -> In (y, ey) (exchanges G) -> x_got ey <= t /\ target_of (x_ask ey) = Some (g_id G).
Proof.
  intros [A _ _ C] I. apply in_app_or in I as [I|I]; [|destruct (C _ _ I) as (_ & L & _ & T); auto]. apply in_map_iff in I as (z & E & I). injection E as <- <-. destruct (A _ I) as (_ & L & T & _). auto.
Qed.
Lemma link_one t G b b' ex x : Base t G -> (forall z ez, In (z, ez) (exchanges G) -> Has_ b z ez) -> Has_ b' x ex -> target_of (x_ask ex) = Some (g_id G) -> Link ex G -> b' = b.
Proof.
  intros Ba Al H Tg [(e & T & K & S)|(l & y & ey & D & I & D' & S & S')].
  - destruct (ba_tag _ _ Ba _ S) as (y & ey & I & Te). exact (linked_tag _ _ _ _ _ _ _ _ (Al _ _ I) H (proj2 (base_at _ _ _ _ Ba I)) Tg Te T K).
  - exact (linked_date _ _ _ _ _ _ _ (Al _ _ I) H D' D S' S).
Qed.
Lemma new_good t x ex ended z tg : Saw x ex ended -> x_got ex <= t -> New_part x ex ended z -> target_of (x_ask ex) = Some tg -> Good t (Group (Slot tg (record_of ex) false) z [] [] 0).
Proof.
  intros S Gt N Tg. pose proof (new_part_reads _ _ _ _ N) as Rd. destruct (new_part_ok _ _ _ _ N) as (E1 & E2 & E3). split.
  - constructor.
    + cbn. intros z' [<-|[]]. rewrite E1, E2, E3 in *. auto.
    + cbn. now rewrite E2.
    + intros e H. exists (b_from z), (b_ex z). split; [now left|]. rewrite E2. exact H.
    + intros y ey [].
  - intros B. inversion B as [|? ? Gz _]; subst. destruct (bit_has z tg) as (b & H & F & T); [exact S|exact Tg|exact Gz|exact (Rd Gz)|]. exists b. split; [intros y ey [I|[]]; injection I as <- <-; exact H|]. intros z' [<-|[]]. auto.
Qed.
Lemma joined_ex st' (z : bit) (G : group) (Gs : list group) (y : X) (ey : exch) : In (y, ey) (exchanges (joined strict st' z G Gs)) <-> (y, ey) = (b_from z, b_ex z) \/ exists H, In H (G :: Gs) /\ In (y, ey) (exchanges H).
Proof.
  unfold exchanges. rewrite in_app_iff, in_map_iff. split.
  - intros [(b & E & I)|I].
    + destruct (joined_bits strict _ _ _ _ _ I) as [->|(H & J & I')]; [left; now symmetry|]. right. exists H. split; [exact J|]. apply in_or_app. left. apply in_map_iff. eauto.
    + right. cbn [joined g_checks] in I. apply in_app_or in I as [I|I]; [exists G; split; [now left|apply in_or_app; now right]|]. apply in_flat_map in I as (H & J & K). exists H. split; [now right|apply in_or_app; now right].
  - intros [E|(H & J & I)]; [left; exists z; split; [now symmetry|right; now left]|]. apply in_app_or in I as [I|I].
    + left. apply in_map_iff in I as (b & E & I). exists b. split; [exact E|]. unfold bits. cbn [joined g_root g_more]. destruct J as [<-|J]; [destruct I as [<-|I]; [now left|right; right; apply in_or_app; now left]|]. right. right. apply in_or_app. right. apply in_flat_map. eauto.
    + right. cbn [joined g_checks]. apply in_or_app. destruct J as [<-|J]; [now left|right; apply in_flat_map; eauto].
Qed.
Lemma joined_all st' (z : bit) (G : group) (Gs : list group) H b : In H (G :: Gs) -> In b (bits H) -> In b (bits (joined strict st' z G Gs)).
Proof. intros [<-|J] I; unfold bits; cbn [joined g_root g_more]; [destruct I as [<-|I]; [now left|right; right; apply in_or_app; now left]|right; right; apply in_or_app; right; apply in_flat_map; eauto]. Qed.
Lemma head_from p ex (z : bit) (G : group) (Gs : list group) st' e : Head_of p ex G Gs st' -> b_ex z = ex -> resp_etag (s_resp st') = Some e -> resp_etag (ans_ (b_ex z)) = Some e \/ exists H, In H (G :: Gs) /\ resp_etag (s_resp (g_st H)) = Some e.
Proof.
  intros [_|_|H _ I _ _] -> T; cbn [s_resp] in T; [now left| |right; eauto]. destruct (overlay_from _ _ _ _ T) as [T'|T']; [right; exists G; split; [now left|exact T']|now left].
Qed.
Lemma join_good t x ex ended z p st' G Gs : Saw x ex ended -> x_got ex <= t -> New_part x ex ended z -> Joins_by p z G Gs -> Head_of p ex G Gs st' -> (forall H, In H (G :: Gs) -> Good t H) -> Good t (joined strict st' z G Gs).
Proof.
  intros S Gt N Jo Hd Iv. pose proof (new_part_reads _ _ _ _ N) as Rd. destruct (new_part_ok _ _ _ _ N) as (E1 & E2 & E3). destruct Jo as [Lk (Gz & Tg) O _ _]. split.
  - constructor.
    + intros b I. destruct (joined_bits strict _ _ _ _ _ I) as [->|(H & J & I')]; [rewrite E1, E2, E3 in *; auto|]. destruct (ba_bits _ _ (proj1 (Iv _ J)) _ I') as (A1 & A2 & A3 & A4). rewrite (proj1 (O _ J)) in A3. auto.
    + exact (eq_trans (head_uri _ _ _ _ _ Hd) (ba_uri _ _ (proj1 (Iv _ (or_introl eq_refl))))).
    + intros e T. destruct (head_from _ _ _ _ _ _ _ Hd E2 T) as [T'|(H & J & T')]; [exists (b_from z), (b_ex z); split; [apply joined_ex; now left|exact T']|].
      destruct (ba_tag _ _ (proj1 (Iv _ J)) _ T') as (y & ey & I & Te). exists y, ey. split; [apply joined_ex; right; eauto|exact Te].
    + intros y ey I. cbn [joined g_checks] in I. assert (K : exists H, In H (G :: Gs) /\ In (y, ey) (g_checks H)) by (apply in_app_or in I as [I|I]; [exists G; split; [now left|exact I]|apply in_flat_map in I as (H & J & K0); exists H; split; [now right|exact K0]]).
      destruct K as (H & J & I'). destruct (ba_checks _ _ (proj1 (Iv _ J)) _ _ I') as (A1 & A2 & A3 & A4). rewrite (proj1 (O _ J)) in A4. auto.
  - intros _. destruct (bit_has z (g_id G)) as (b & Hz & F & T); [rewrite E1, E2, E3; exact S|exact Tg|exact Gz|exact (Rd Gz)|].
    assert (Al : forall H, In H (G :: Gs) -> (forall y ey, In (y, ey) (exchanges H) -> Has_ b y ey) /\ forall z', In z' (bits H) -> Forall (true_piece b) (b_ps z') /\ forall n, Told_by z' n -> n = len b).
    { intros H J. destruct (Iv _ J) as (Ba & On). destruct (On (proj2 (O _ J))) as (b0 & Ex & Bi). assert (Q : b = b0); [|rewrite Q; auto]. apply (link_one t H b0 b (b_ex z) (b_from z) Ba Ex Hz); [rewrite (proj1 (O _ J)); exact Tg|].
      destruct Lk as [(e & Lk)|Lk]; [left; exists e; exact (Lk _ J)|right; exact (Lk _ J)]. }
    exists b. split.
    + intros y ey I. apply joined_ex in I as [I|(H & J & I)]; [injection I as -> ->; exact Hz|exact (proj1 (Al _ J) _ _ I)].
    + intros z' I. destruct (joined_bits strict _ _ _ _ _ I) as [->|(H & J & I')]; [auto|exact (proj2 (Al _ J) _ I')].
Qed.
Lemma renewed_ex (y : X) ey (G : group) st' (z : X) ez : In (z, ez) (exchanges (renewed_g strict y ey G st')) <-> (z, ez) = (y, ey) \/ In (z, ez) (exchanges G).
Proof. unfold exchanges. cbn [renewed_g g_checks]. change (bits (renewed_g strict y ey G st')) with (bits G). rewrite !in_app_iff. cbn [In]. split; [intros [I|[I|I]]; auto|intros [I|[I|I]]; auto]. Qed.
Lemma renew_good t y ey db pol pool hits changes G st' : Saw y ey true -> x_got ey <= t -> validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) db (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
  In (g_st G, st') changes -> Link ey G -> Good t G -> Good t (renewed_g strict y ey G st').
Proof.
  intros S Gt V J Lk (Ba & On). pose proof Ba as [A B C E]. destruct (changed _ _ _ _ _ _ _ _ _ _ V J) as (Q & Ih). destruct (changed_applicable _ _ _ _ _ _ _ _ _ _ _ _ _ _ V Ih) as (_ & (Ut & _)). apply Same_uri in Ut.
  assert (Ty : target_of (x_ask ey) = Some (g_id G)) by (unfold target_of; rewrite Ut, B; exact (proj1 (proj2 (proj2 (A _ (or_introl eq_refl)))))). pose proof (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V) as Nm. split.
  - constructor.
    + exact A.
    + cbn. replace (s_uri st') with (s_uri (g_st G)) by (rewrite Q; reflexivity). exact B.
    + intros e T. cbn [renewed_g g_st g_slot value] in T. rewrite Q in T. destruct (refreshed_from _ _ _ _ _ _ T) as [T'|T'].
      * destruct (C _ T') as (z & ez & I & Te). exists z, ez. split; [apply renewed_ex; now right|exact Te].
      * exists y, ey. split; [apply renewed_ex; now left|exact T'].
    + intros z ez [I|I]; [injection I as <- <-; auto|exact (E _ _ I)].
  - intros Bg. destruct (On Bg) as (b & Ex & Bi). destruct (check_has _ _ S Nm) as (b' & H). pose proof (link_one _ _ _ _ _ _ Ba Ex H Ty Lk) as ->. exists b. split; [|exact Bi]. intros z ez I. apply renewed_ex in I as [I|I]; [injection I as -> ->; exact H|exact (Ex _ _ I)].
Qed.
Lemma mark_good t t' G : Good t G -> Good t (marked_g t' G).
Proof. intros ([A B C E] & On). split; [constructor; assumption|exact On]. Qed.
Lemma step_good t c a c' : hstep t c a c' -> (forall G, In G c -> Good t G) -> forall G, In G c' -> Good t G.
Proof.
  intros S Iv G I. destruct S as [x ex ended c0 c' S Gt Sw St|b y ey pol pool hits changes c' S Gt Co V Rn|c' Ic]; [| |exact (Iv _ (Ic _ I))].
  - assert (Iv0 : forall H, In H c0 -> Good t H).
    { intros H J. unfold Swept_g in Sw. destruct (target_of _); [destruct Sw as (os & Sw)|subst c0; exact (Iv _ J)]. destruct (gsweep_in _ _ _ _ _ Sw J) as (H' & J' & [[-> _]|[-> _]]); [exact (Iv _ J')|exact (mark_good _ _ _ (Iv _ J'))]. }
    destruct St as [|z tg N T|z p st' G0 Gs rest N Jo Hd Ig Ir]; [exact (Iv0 _ I)| |].
    + destruct I as [<-|I]; [|exact (Iv0 _ I)]. apply (new_good _ x ex ended); auto. lia.
    + destruct I as [<-|I]; [|exact (Iv0 _ (Ir _ I))]. apply (join_good _ x ex ended z p); auto. lia.
  - destruct (hrenew_in _ _ _ _ _ _ _ Rn I) as [J|(H & st' & J & -> & K & Lk)]; [exact (Iv _ J)|]. exact (renew_good _ _ _ _ _ _ _ _ _ _ S (Nat.eq_le_incl _ _ Gt) V K Lk (Iv _ J)).
Qed.
Theorem hist_inv past t c : hrun past t c -> forall G, In G c -> Good t G.
Proof. induction 1 as [|past t0 c t a c' R IH L S]; [intros G []|]. apply (step_good _ _ _ _ S). intros G I. destruct (IH _ I) as (B & O). split; [exact (base_later _ _ _ L B)|exact O]. Qed.
Lemma hrun_time past t c : hrun past t c -> forall n, In n past -> pn_at n <= t.
Proof. induction 1 as [|past t0 c t a c' R IH L S]; intros n I; [destruct I|]. destruct I as [<-|I]; [cbn; lia|]. specialize (IH _ I). lia. Qed.
Lemma hgrant_good past t0 t c w obs G out g : hrun past t0 c -> t0 <= t -> HGrant past t c w obs G out g -> Good t G.
Proof.
  intros R L ((_ & (_ & _ & H) & _) & Ft). assert (K : In G c -> Good t G) by (intros I; destruct (hist_inv _ _ _ R _ I) as (B & O); split; [exact (base_later _ _ _ L B)|exact O]). destruct g; try exact (K (proj1 H)). clear H K.
  destruct (Ft eq_refl) as (y & ey & ch & c0 & rest & G0 & st' & E & I & J & -> & Lk). rewrite E in R. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. inversion S as [|? ? ? pol pool hits ? ? Sy Gt Co V _|]; subst.
  apply (renew_good _ _ _ _ _ _ _ _ _ _ Sy (Nat.le_refl _) V J Lk). destruct (hist_inv _ _ _ R1 _ I) as (B & O). split; [exact (base_later _ _ _ L1 B)|exact O].
Qed.

(** ** The answer *)
Theorem hist_answers past t0 t c w obs G out g : hrun past t0 c -> t0 <= t -> HGrant past t c w obs G out g -> Body_get G -> exists b, (forall z ez, In (z, ez) (exchanges G) -> x_got ez <= t /\ target_of (x_ask ez) = Some (g_id G) /\ exists m, Had W Asked_by b z ez m) /\
  (forall d, Whole_by G d -> d = b) /\ forall i v, has_byte (pool_of G) i v -> nth_error b i = Some v.
Proof.
  intros R L Gr Bg. destruct (hgrant_good _ _ _ _ _ _ _ _ _ R L Gr) as (Ba & On). destruct (On Bg) as (b & Ex & Bi). assert (Pl : forall i v, has_byte (pool_of G) i v -> nth_error b i = Some v).
  { apply true_octet. apply Forall_forall. intros p Ip. apply in_flat_map in Ip as (z & Iz & Ip). exact (proj1 (Forall_forall _ _) (proj1 (Bi _ Iz)) _ Ip). }
  exists b. split; [|split; [|exact Pl]].
  - intros z ez I. destruct (base_at _ _ _ _ Ba I) as (Lt & Tg). split; [exact Lt|]. split; [exact Tg|]. exact (has_had _ _ _ (Ex _ _ I)).
  - intros d (C & z & Iz & Tn). exact (all_there _ _ _ Pl C (proj2 (Bi _ Iz) _ Tn)).
Qed.
Corollary hist_part past t0 t c w obs G out g asked r : hrun past t0 c -> t0 <= t -> HGrant past t c w obs G out g -> Body_get G -> partial_use (pool_of G) asked r ->
  exists b ps, HFReceive.Holds206 r (placements ps) /\ ps <> [] /\ (forall i v, has_byte ps i v -> nth_error b i = Some v) /\ forall z ez, In (z, ez) (exchanges G) -> exists m, Had W Asked_by b z ez m.
Proof.
  intros R L Gr B (_ & ps & N & H & Sb). destruct (hist_answers _ _ _ _ _ _ _ _ _ R L Gr B) as (b & A & _ & P). exists b, ps. split; [exact H|]. split; [exact N|]. split; [intros i v I; exact (P _ _ (Sb _ _ I))|]. intros z ez I. exact (proj2 (proj2 (A _ _ I))).
Qed.
(** What waited for its answer got it from one exchange: a part, or a 304. *)
Lemma hist_waited past t0 t c w obs G out g : hrun past t0 c -> HGrant past t c w obs G out g -> g = On_fill \/ g = On_check -> exists z ez, In (z, ez) (exchanges G) /\ x_got ez = t /\ For_part (w_ask w) (x_ask ez).
Proof.
  intros R Gr Hg.
  destruct Gr as ((_ & (_ & _ & H) & _) & _). destruct Hg as [-> | ->].
  - destruct H as (_ & (x & ex & ended & ps & more & c0 & rest & E & M & Fp) & _). exists x, ex. rewrite E in R. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. inversion S; subst. split; [apply in_or_app; left; unfold bits; rewrite M; right; now left|auto].
  - destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & _ & _ & _ & ->) & _). exists y, ey. rewrite E in R. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. inversion S as [|? ? ? pol pool hits ? ? Sy Gt Co V _|]; subst. split; [apply in_or_app; right; now left|]. split; [reflexivity|].
    destruct Co as (C1 & C2 & _ & _ & _ & C3). split; [exact C1|]. split; [exact C2|]. intros n _ N. exact (C3 n N).
Qed.
Theorem hist_fill past t0 t c w obs G out g : Ranged_world W -> hrun past t0 c -> t0 <= t -> HGrant past t c w obs G out g -> Body_get G -> g = On_fill \/ g = On_check ->
  exists z ez, In (z, ez) (exchanges G) /\ x_got ez = t /\ exists tm r, tm <= t /\ (w_at w <= x_sent ez -> Asked_by z -> w_at w <= tm) /\ W tm (w_ask w) = Some r /\ (forall d, Whole_by G d -> d = sh_body r) /\ forall i v, has_byte (pool_of G) i v -> nth_error (sh_body r) i = Some v.
Proof.
  intros Rw R L Gr B Hg. destruct (hist_answers _ _ _ _ _ _ _ _ _ R L Gr B) as (b & A & Wh & P).
  destruct (hist_waited _ _ _ _ _ _ _ _ _ R Gr Hg) as (z & ez & I & Gt & Fp). destruct (A _ _ I) as (_ & _ & tm & Lg & Lo & r & E & Q). exists z, ez. split; [exact I|]. split; [exact Gt|]. exists tm, r. split; [lia|]. split; [intros Lw As; specialize (Lo As); lia|]. split; [now rewrite <- (Rw _ _ _ Fp)|]. rewrite Q. auto.
Qed.

(** ** After a write *)
Theorem hist_clean l : forall past t c t0 x ex ended c0 p tg, strict = true -> hrun past t c -> past = l ++ PNote t0 (PTook x ex ended) c0 :: p -> Unsafe_done reg ex tg -> forall G, In G c -> g_id G = tg -> Clean_g t0 G.
Proof.
  induction l as [|n l IH]; intros past t c t0 x ex ended c0 p tg Sr R E (Tg & Us & Ok) G I Ti; (destruct R as [|past t1 c t a c' R L S]; [discriminate E|]); [injection E as -> -> -> ->|injection E as <- Ep].
  - inversion S as [? ? ? c1 ? _ Gt Sw St| |]; subst. unfold Swept_g in Sw. rewrite Tg in Sw. destruct Sw as (os & Sw).
    assert (K : forall H, In H c1 -> g_id H = g_id G -> Clean_g (x_got ex) H).
    { intros H J Q. destruct (gsweep_in _ _ _ _ _ Sw J) as (H' & _ & [[-> N]|[-> _]]); [|left; split; [reflexivity|cbn; lia]]. destruct N. rewrite Q. apply always_target, non_error. auto. }
    destruct St as [|z tg N T|z q st' G0 Gs rest N Jo Hd Ig Ir]; [exact (K _ I eq_refl)|destruct I as [<-|I]; [|exact (K _ I eq_refl)]|destruct I as [<-|I]; [|exact (K _ (Ir _ I) eq_refl)]].
    + right. left. cbn. destruct (new_part_ok _ _ _ _ N) as (_ & -> & _). lia.
    + apply join_clean; [exact Sr|]. apply K; [apply Ig; now left|reflexivity].
  - specialize (IH _ _ _ _ _ _ _ _ _ _ Sr R Ep (conj Tg (conj Us Ok))). assert (Lt : t0 <= t1) by (apply (hrun_time _ _ _ R (PNote t0 (PTook x ex ended) c0)); rewrite Ep; apply in_elt).
    inversion S as [x1 ex1 en1 c1 ? _ Gt Sw St|b y ey pol pool hits changes ? _ _ _ _ Rn|? Ic]; subst; [| |exact (IH _ (Ic _ I) eq_refl)].
    + assert (K : forall H, In H c1 -> g_id H = g_id G -> Clean_g t0 H).
      { intros H J Q. unfold Swept_g in Sw. destruct (target_of (x_ask ex1)); [destruct Sw as (os & Sw)|subst c1; exact (IH _ J Q)]. destruct (gsweep_in _ _ _ _ _ Sw J) as (H' & J' & [[-> _]|[-> _]]); [exact (IH _ J' Q)|left; split; [reflexivity|cbn; lia]]. }
      destruct St as [|z tg N T|z q st' G0 Gs rest N Jo Hd Ig Ir]; [exact (K _ I eq_refl)|destruct I as [<-|I]; [|exact (K _ I eq_refl)]|destruct I as [<-|I]; [|exact (K _ (Ir _ I) eq_refl)]].
      * right. left. cbn. destruct (new_part_ok _ _ _ _ N) as (_ & -> & _). lia.
      * apply join_clean; [exact Sr|]. apply K; [apply Ig; now left|reflexivity].
    + destruct (hrenew_in _ _ _ _ _ _ _ Rn I) as [J|(H & st' & J & -> & _)]; [exact (IH _ J eq_refl)|]. apply renew_clean; [exact Sr|]. exact (IH _ J eq_refl).
Qed.
Lemma hgrant_clean past t0 t c w obs G out g tw x ex ended c1 tg : strict = true -> hrun past t0 c -> HGrant past t c w obs G out g -> In (PNote tw (PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  tw <= x_got (b_ex (g_root G)) \/ exists z ez, In (z, ez) (exchanges G) /\ tw <= x_sent ez.
Proof.
  intros Sr R ((_ & (_ & O & H) & _) & _) I U Ti. assert (C : Clean_g tw G); [|destruct C as [[O' _]|C]; [congruence|exact C]]. assert (K : In G c -> Clean_g tw G) by (intros J; destruct (in_split _ _ I) as (l & p & E); exact (hist_clean l _ _ _ _ _ _ _ _ _ _ Sr R E U _ J Ti)). destruct g; try exact (K (proj1 H)).
  destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & J & _ & _ & ->) & _). rewrite E in R, I. destruct I as [I|I]; [discriminate I|]. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. apply renew_clean; [exact Sr|]. destruct (in_split _ _ I) as (l & p & E). exact (hist_clean l _ _ _ _ _ _ _ _ _ _ Sr R1 E U _ J eq_refl).
Qed.
Lemma hist_later past t0 t c w obs G out g tw x ex ended c1 tg : strict = true -> hrun past t0 c -> HGrant past t c w obs G out g -> In (PNote tw (PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  (tw <= x_got (b_ex (g_root G)) -> tw <= x_sent (b_ex (g_root G))) -> exists z ez, In (z, ez) (exchanges G) /\ tw <= x_sent ez.
Proof. intros Sr R Gr I U Ti Nf. destruct (hgrant_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sr R Gr I U Ti) as [H|H]; [exists (b_from (g_root G)), (b_ex (g_root G)); split; [now left|auto]|exact H]. Qed.
Theorem hist_after_write past t0 t c w obs G out g tw x ex ended c1 tg : strict = true -> hrun past t0 c -> t0 <= t -> HGrant past t c w obs G out g -> Body_get G -> In (PNote tw (PTook x ex ended) c1) past -> Unsafe_done reg ex tg -> g_id G = tg ->
  (tw <= x_got (b_ex (g_root G)) -> tw <= x_sent (b_ex (g_root G))) -> (forall z ez, In (z, ez) (exchanges G) -> Asked_by z) ->
  exists z ez m r, In (z, ez) (exchanges G) /\ tw <= m <= t /\ W m (x_ask ez) = Some r /\ (forall d, Whole_by G d -> d = sh_body r) /\ forall i v, has_byte (pool_of G) i v -> nth_error (sh_body r) i = Some v.
Proof.
  intros Sr R L Gr B I U Ti Nf As. destruct (hist_answers _ _ _ _ _ _ _ _ _ R L Gr B) as (b & A & Wh & P).
  destruct (hist_later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sr R Gr I U Ti Nf) as (z & ez & Iz & Lz). destruct (A _ _ Iz) as (Gt & _ & tm & Lg & Lo & r & E & Q). specialize (Lo (As _ _ Iz)). exists z, ez, tm, r. split; [exact Iz|]. split; [lia|]. split; [exact E|]. rewrite Q. auto.
Qed.
End Run.

(** ** The histories of [SKPartRun] *)
Section Old.
Context {X : Type}.
Variable Saw : X -> exch -> bool -> Prop.
Variable Window : X -> nat -> Prop.
Variable rl : rules.
Variable sure : list field -> bool.
Variable reg : registry.
Variable strict : bool.
Variable cap : capability.
Variable Sel : request -> request -> Prop.
Hypothesis No_dates : forall fs, sure fs = false.
Lemma old_link ey db pol pool hits changes (G : @group X) st' : validation rl (req_target (x_ask ey)) (req_method (x_ask ey)) (req_fields (x_ask ey)) db (x_ans ey) sure pol (x_sent ey) (x_got ey) pool hits changes ->
  (exists e, resp_etag (rfields (x_ans ey)) = Some e /\ weak e = false) -> In (g_st G, st') changes -> Link rl sure Sel ey G.
Proof. intros V (e & T & K) J. left. exists e. split; [exact T|]. split; [exact K|]. exact (hit_tag _ _ No_dates _ _ _ _ _ _ _ _ _ V J T K). Qed.
Lemma old_joins p (z : @bit X) e G Gs : Joins p z e G Gs -> Joins_by rl sure Sel p z G Gs.
Proof.
  intros [(T & K) N O La F]. constructor; [left; exists e; intros H I; split; [exact T|]; split; [exact K|exact (proj1 (O _ I))]|exact N|intros H I; exact (proj2 (O _ I))|exact La|exact F].
Qed.
Theorem old_hist past t c : prun Saw rl sure reg strict cap past t c -> Strong_checks past -> hrun Saw rl sure reg strict cap Sel past t c.
Proof.
  induction 1 as [|past t0 c t a c' R IH L S]; intros St; [constructor|]. eapply HR_step; [apply IH; intros ? ? ? ? ? ? I; exact (St _ _ _ _ _ _ (or_intror I))|exact L|].
  destruct S as [x ex ended c0 c' S Gt Sw So|b y ey pol pool hits changes c' S Gt Co V Rn|c' Ic]; [|eapply H_checked; eauto|now apply H_dropped].
  - eapply H_took; eauto. destruct So as [|z tg N T|z p e st' G Gs rest N Jo Hd Ig Ir]; [apply Hs_no|apply Hs_new; [now left|exact T]|]. eapply Hs_join; eauto; [now left|exact (old_joins _ _ _ _ _ Jo)].
  - pose proof (St _ _ _ _ _ _ (or_introl eq_refl)) as Sc. assert (K : forall G st', In (g_st G, st') changes -> Link rl sure Sel ey G) by (intros G st' J; refine (old_link _ _ _ _ _ _ _ _ V (Sc _) J); intros Z; rewrite Z in J; destruct J). clear - Rn K.
    induction Rn as [|G l l' N Rn IH|G st' l l' P Q Rn IH|G l l' Rn IH]; [constructor|now constructor|constructor; eauto|now constructor].
Qed.
Theorem old_grant past t0 t c w obs G out g : prun Saw rl sure reg strict cap past t0 c -> Strong_checks past -> PGrant Window rl strict past t c w obs G out g -> HGrant Window rl sure strict Sel past t c w obs G out g.
Proof.
  intros R St Gr. split; [exact Gr|]. intros ->. destruct Gr as (_ & (_ & _ & H) & _). destruct H as ((y & ey & ch & c0 & rest & G0 & st' & E & I & J & _ & ->) & _). exists y, ey, ch, c0, rest, G0, st'. repeat (split; [assumption|]). split; [reflexivity|].
  rewrite E in R. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. inversion S as [|? ? ? pol pool hits ? ? Sy Gt Co V _|]; subst. refine (old_link _ _ _ _ _ _ _ _ V _ J). apply (St _ _ _ _ _ _ (or_introl eq_refl)). intros Z. rewrite Z in J. destruct J.
Qed.
End Old.
