(** * SK-Q7-E4-A (file SKStop3): a stream of HTTP/3 that is reset, and when
      the client is told (T153, T156)

    [HFXH3Free.XReset AtServer i] is the act of the server.  HF has no event
    for the client, and [SKCut.broke3] goes by the act of the server.  RFC
    9000 §3.2 has more: the RESET_STREAM comes at some later time; octets
    that were under way may come after it or not at all; the client may be
    told of the reset, and then reads no more of the stream ("Reset Read"),
    or it may not be told, if it has all the data.

    Here two events are put beside those of [FSH3Push.QRun], with no change to
    it ([tev], [LRun]): octets come after the server's reset ([TLate]); the
    client is told of it ([TTold]).

    - [old_no_late]: in HF itself no octet comes after the reset;
    - [told_after]: the client is told only of a reset that was made;
    - [told_reads_no_more], [told_keeps]: once it is told, nothing more is read
      of the stream and its end is not seen; what the client had as the
      beginning of a response it still has;
    - [early_run], [early_same]: an execution in which octets come late has an
      execution of [QRun] in which every octet comes as soon as it is written
      ([early]).  The other events are the same and in the same order
      ([early_all]), and the client reads the same ([early_cut],
      [early_whole]).  What came, in how many parts and when is not kept: all
      that was written has come there.  That it conforms, or is
      [Trusted_of], when the first is, is not shown here;
    - [broke3_told], [verdict_told]: the verdict of [SKCut.Says], with "the
      client was told" for "the server has reset".  It goes by what the client
      does and is told alone.  [told_broke]: where it has [Given_up], so has
      the old one, for a stream that the client did not stop itself.
      [SKStayThreeEx] has that the old one is not to be seen by the client.

    No axiom, and no definition of HF is changed. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec HFQpackSection HFQpackState HFQpackDecode HFH3ControlWire HFH3Control HFH3Transport HFXH3Free HFXH3End HFXBackH3 HXMade3 TRUnits3 FSH3Push SKCacheLink SKPartLink SKCut.
From FvHttp Require HFContext HFH3Frames HFH3Fields FSH3Msg TRMade3.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The steps of [QRun], one at a time *)
Inductive QStep (t : list qev) (s : ist) : qev -> ist -> Prop :=
| QS_make src : x_live s AtServer = true -> NamedQ src -> QStep t s (QMake src) s
| QS_put k e s' : CStep s e s' -> carriesq e = true -> k < len (makes t) -> QStep t s (QPut k e) s'
| QS_conn e s' : CStep s e s' -> carriesq e = false -> QStep t s (QConn e) s'
| QS_decode j op : x_live s AtClient = true -> QStep t s (QDecode j op) s
| QS_take i p n : x_live s AtClient = true -> reply_lane i = true -> In_message (heard AtClient i (xs (conn t))) p -> Nameable (conn t) n -> QStep t s (QTake i p n) s.
Lemma qrun_more t s e s' : QRun t s -> QStep t s e s' -> QRun (t ++ [e]) s'.
Proof. intros R S. destruct S; [now apply QR_make|eapply QR_put; eassumption|eapply QR_conn; eassumption|now apply QR_decode|now apply QR_take]. Qed.
Lemma qrun_back t e s' : QRun (t ++ [e]) s' -> exists s, QRun t s /\ QStep t s e s'.
Proof.
  intros R. inversion R as [E|u s src R0 L N E|u s k c s1 R0 S C L E|u s c s1 R0 S C E|u s j op R0 L E|u s i p n R0 L Q I N E]; [destruct t; discriminate E|..]; apply app_inj_tail in E as [-> <-];
    (eexists; split; [exact R0|]); [now constructor|now constructor|now constructor|now constructor|now constructor].
Qed.

(** ** The two events *)
Inductive tev := TQ (e : qev) | TLate (i m : nat) | TTold (i : nat).
Definition bare (t : list tev) : list qev := flat_map (fun e => match e with TQ e => [e] | _ => [] end) t.
Lemma bare_app a b : bare (a ++ b) = bare a ++ bare b. Proof. apply flat_map_app. Qed.
(** The client reads of stream [i], or sees its end. *)
Definition reads_of_ (i : nat) (e : qev) : Prop := (exists txt u, In (CX (XRead AtClient i txt u)) (conn [e])) \/ In (CEnd AtClient i) (conn [e]).
Inductive LRun : list tev -> ist -> Prop :=
| L_here : LRun [] ist0
| L_q t s e s' : LRun t s -> QStep (bare t) s e s' -> (forall i, reads_of_ i e -> ~ In (TTold i) t) -> LRun (t ++ [TQ e]) s'
| L_late t s i m : LRun t s -> x_reset s AtServer i = true -> 0 < m -> x_come s AtServer i + m <= len (x_txt s AtServer i) ->
    LRun (t ++ [TLate i m]) (Ist (x_txt s) (at_lane (x_come s) AtServer i (x_come s AtServer i + m)) (x_took s) (x_fin s) (x_reset s) (x_stop s) (x_live s))
| L_told t s i : LRun t s -> x_live s AtClient = true -> x_reset s AtServer i = true -> ~ In (CEnd AtClient i) (conn (bare t)) -> LRun (t ++ [TTold i]) s.
Lemma lrun_back t e s' : LRun (t ++ [e]) s' -> exists s, LRun t s.
Proof. intros R. inversion R as [E|u s x s1 R0 S N E|u s i m R0 F L C E|u s i R0 L F N E]; [destruct t; discriminate E|..]; apply app_inj_tail in E as [-> _]; eauto. Qed.
Theorem lrun_front b : forall a s, LRun (a ++ b) s -> exists s0, LRun a s0.
Proof. induction b as [|e b IH] using rev_ind; intros a s R; [rewrite app_nil_r in R; eauto|]. rewrite app_assoc in R. destruct (lrun_back _ _ _ R) as (s0 & R0). exact (IH _ _ R0). Qed.
(** Every execution of [QRun] is one of these. *)
Theorem lrun_old t s : QRun t s -> LRun (map TQ t) s /\ bare (map TQ t) = t.
Proof.
  revert s. induction t as [|e t IH] using rev_ind; intros s R; [inversion R as [E|? ? ? ? ? ? E|? ? ? ? ? ? ? ? ? E|? ? ? ? ? ? ? E|? ? ? ? ? ? E|? ? ? ? ? ? ? ? ? ? E]; try (destruct t; discriminate E); split; [constructor|reflexivity]|].
  apply qrun_back in R as (s0 & R & S). destruct (IH _ R) as [L B]. rewrite map_app, bare_app, B. split; [|reflexivity]. apply (L_q _ s0); [exact L|now rewrite B|]. intros i _ I. apply in_map_iff in I as (x & Q & _). discriminate Q.
Qed.

(** ** The flags, and the octets *)
Lemma cstep_reset s e s' : CStep s e s' -> forall w i, x_reset s' w i = true -> x_reset s w i = true \/ e = CX (XReset w i).
Proof. intros S w i F. destruct S as [e s' S| |]; [|now left|now left]. inversion S; subst; cbn [x_reset] in F; auto. destruct (lane_cases who w sid i) as [(_ & -> & ->)|(_ & N)]; [now right|]. rewrite at_lane_there in F by exact N. now left. Qed.
Lemma in_conn e c : conn [e] = [c] -> forall t, In c (conn (t ++ [e])). Proof. intros E t. rewrite conn_app, E. apply in_or_app. right. now left. Qed.
Theorem reset_made t s : LRun t s -> forall w i, x_reset s w i = true -> In (CX (XReset w i)) (conn (bare t)).
Proof.
  induction 1 as [|t s e s' R IH S N|t s i0 m R IH F L C|t s i0 R IH L F N]; intros w i X; [discriminate X|..]; rewrite bare_app; cbn [bare flat_map app]; rewrite ?app_nil_r; [|exact (IH _ _ X)|exact (IH _ _ X)].
  assert (K : x_reset s w i = true \/ conn [e] = [CX (XReset w i)]).
  { inversion S; subst; auto; match goal with C : CStep _ _ _ |- _ => destruct (cstep_reset _ _ _ C _ _ X) as [Y|Y] end; auto; subst; right; reflexivity. }
  destruct K as [K|K]; [rewrite conn_app; apply in_or_app; left; exact (IH _ _ K)|exact (in_conn _ _ K _)].
Qed.
(** In HF nothing comes after a reset ([XS_arrive]). *)
Theorem old_no_late a b w i m s : QRun (a ++ QConn (CX (XReset w i)) :: b) s -> ~ In (QConn (CX (XArrive w i m))) b.
Proof.
  intros R I. apply in_split in I as (x & y & ->). apply qrun_c in R. rewrite conn_app in R. change (QConn (CX (XReset w i)) :: x ++ QConn (CX (XArrive w i m)) :: y) with ([QConn (CX (XReset w i))] ++ x ++ QConn (CX (XArrive w i m)) :: y) in R. rewrite !conn_app in R. cbn [conn flat_map app] in R.
  change (CX (XReset w i) :: ?u ++ ?v) with ((CX (XReset w i) :: u) ++ v) in R. rewrite app_assoc in R. apply crun_at in R as (s1 & s2 & R1 & S). inversion S as [e s0 X| |]; subst. inversion X; subst.
  pose proof (proj2 (flags_run _ _ (crun_x _ _ R1) w i)) as Fr. rewrite Fr in *; [discriminate|]. rewrite xs_app. apply in_or_app. right. now left.
Qed.
(** The client is told only of a reset that was made, and before. *)
Theorem told_after a b i s : LRun (a ++ TTold i :: b) s -> In (CX (XReset AtServer i)) (conn (bare a)) /\ ~ In (CEnd AtClient i) (conn (bare a)).
Proof.
  intros R. change (TTold i :: b) with ([TTold i] ++ b) in R. rewrite app_assoc in R. destruct (lrun_front _ _ _ R) as (s0 & R0). inversion R0 as [E|u s1 x s2 R1 S N E|u s1 j m R1 F L C E|u s1 j R1 L F N E]; [destruct a; discriminate E|..]; apply app_inj_tail in E as [-> E]; try discriminate E.
  injection E as ->. split; [exact (reset_made _ _ R1 _ _ F)|exact N].
Qed.
Lemma heard_none i e : ~ reads_of_ i e -> heard AtClient i (xs (conn [e])) = [].
Proof.
  intros N. assert (K : forall c, conn [e] = [c] -> heard AtClient i (xs [c]) = []).
  { intros c E. destruct c as [x|w j|w j]; try reflexivity. destruct x; try reflexivity. cbn. rewrite app_nil_r. destruct (same_side who AtClient && (sid =? i)) eqn:B; [|reflexivity]. apply andb_true_iff in B as [B1 B2]. apply same_side_iff in B1 as ->. apply Nat.eqb_eq in B2 as ->. destruct N. left. rewrite E. do 2 eexists. now left. }
  destruct e; try reflexivity; (erewrite (K _ eq_refl); reflexivity) || exact (K _ eq_refl).
Qed.
(** After it is told, nothing is read of the stream. *)
Theorem told_reads_no_more a b i s : LRun (a ++ TTold i :: b) s -> heard AtClient i (xs (conn (bare (a ++ TTold i :: b)))) = heard AtClient i (xs (conn (bare a))) /\ ~ In (CEnd AtClient i) (conn (bare (a ++ TTold i :: b))).
Proof.
  intros R. pose proof (proj2 (told_after _ _ _ _ R)) as Na. revert s R. induction b as [|e b IH] using rev_ind; intros s R.
  - rewrite bare_app. cbn [bare flat_map app]. rewrite app_nil_r. auto.
  - change (a ++ TTold i :: b ++ [e]) with (a ++ (TTold i :: b) ++ [e]) in *. rewrite app_assoc in *. destruct (lrun_back _ _ _ R) as (s0 & R0). destruct (IH _ R0) as [Hh Nn].
    rewrite (bare_app _ [e]). destruct e as [e|j m|j]; cbn [bare flat_map app]; rewrite ?app_nil_r; auto.
    assert (Nr : ~ reads_of_ i e).
    { intros Q. inversion R as [E|u s1 x s2 R1 S N E|u s1 j m R1 F L C E|u s1 j R1 L F N E]; [destruct (a ++ TTold i :: b); discriminate E|..]; apply app_inj_tail in E as [-> E]; try discriminate E. injection E as ->. apply (N _ Q). apply in_or_app. right. now left. }
    rewrite conn_app, xs_app, heard_app, (heard_none _ _ Nr), app_nil_r. split; [exact Hh|]. intros I. apply in_app_or in I as [I|I]; [exact (Nn I)|]. apply Nr. now right.
Qed.

(** ** What a beginning rests on *)
(** What the client reads, decodes, and sees the end of. *)
Definition rd (c : cev) : bool := match c with CX (XRead AtClient _ _ _) | CX (XDec AtClient _ _) | CEnd AtClient _ => true | _ => false end.
Lemma heard_rd i c : heard AtClient i (xs (filter rd c)) = heard AtClient i (xs c).
Proof.
  induction c as [|e c IH]; [reflexivity|]. change (e :: c) with ([e] ++ c). rewrite filter_app, !xs_app, !heard_app, IH. f_equal. destruct e as [x|w j|w j]; [|destruct w; reflexivity|reflexivity]. destruct x; try reflexivity; destruct who; reflexivity.
Qed.
Section Same.
Variables (c c' : list cev).
Hypothesis Sm : filter rd c = filter rd c'.
Lemma same_heard i : heard AtClient i (xs c) = heard AtClient i (xs c'). Proof. now rewrite <- heard_rd, Sm, heard_rd. Qed.
Lemma same_in e : rd e = true -> In e c -> In e c'. Proof. intros F I. apply (filter_In rd e c'). rewrite <- Sm. now apply filter_In. Qed.
Lemma in_xs x l : In x (xs l) <-> In (CX x) l.
Proof. unfold xs. rewrite in_flat_map. split; [intros ([y|w i|w i] & I & J); try destruct J; now subst|intros I; exists (CX x); split; [exact I|now left]]. Qed.
Lemma same_dec op j : In (XDec AtClient op j) (xs c) -> In (XDec AtClient op j) (xs c'). Proof. rewrite !in_xs. now apply same_in. Qed.
Lemma same_lane i x : on_lane c i x -> on_lane c' i x.
Proof. intros [H|(q & (U & H) & E)]; [now left|right]. exists q. split; [split; [exact U|]|exact E]. now rewrite <- same_heard. Qed.
Lemma same_got i n l es : got3 c i n l es -> got3 c' i n l es.
Proof. induction 1; [constructor|econstructor; [apply same_dec; eassumption|assumption|assumption]|now constructor|now constructor|now constructor]. Qed.
End Same.
Theorem cut_same t t' n m a : filter rd (conn t) = filter rd (conn t') -> cut3 t n m a -> cut3 t' n m a.
Proof.
  intros S (x & i & es & st & gs & bs & E & L & G & Sc & Rc & Sw & N & Ea). exists x, i, es, st, gs, bs. split; [exact E|]. split; [exact (same_lane _ _ S _ _ L)|]. split; [rewrite <- (same_heard _ _ S); exact (same_got _ _ S _ _ _ _ G)|].
  split; [exact Sc|]. split; [exact Rc|]. split; [exact Sw|]. split; [|exact Ea]. intros I. apply N. exact (same_in _ _ (eq_sym S) (CEnd AtClient i) eq_refl I).
Qed.
Theorem whole_same pl t t' n m a : filter rd (conn t) = filter rd (conn t') -> ans3_end pl t n m a -> ans3_end pl t' n m a.
Proof.
  intros S (x & i & es & st & gs & d & (E & L & G & H) & I). exists x, i, es, st, gs, d. split; [|exact (same_in _ _ S (CEnd AtClient i) eq_refl I)]. split; [exact E|]. split; [exact (same_lane _ _ S _ _ L)|]. split; [rewrite <- (same_heard _ _ S); exact (same_got _ _ S _ _ _ _ G)|exact H].
Qed.
Theorem octs_same t t' n i p : filter rd (conn t) = filter rd (conn t') -> octs3 t n i p -> octs3 t' n i p.
Proof. intros S (x & E & L & H). exists x. split; [exact E|]. split; [exact (same_lane _ _ S _ _ L)|]. now rewrite <- (same_heard _ _ S). Qed.

(** More may come after, as long as nothing is read on the stream. *)
Lemma got_more c c' i n l es : got3 c i n l es -> got3 (c ++ c') i n l es.
Proof. induction 1; [constructor|econstructor; [rewrite xs_app; apply in_or_app; left; eassumption|assumption|assumption]|now constructor|now constructor|now constructor]. Qed.
Lemma lane_more c c' i x : on_lane c i x -> on_lane (c ++ c') i x.
Proof. intros [H|(q & (U & H) & E)]; [now left|right]. exists q. split; [split; [exact U|]|exact E]. rewrite xs_app, heard_app. now apply heads_more. Qed.
Theorem cut3_stays t u n m a : (forall x i, n = code x -> on_lane (conn t) i x -> heard AtClient i (xs (conn u)) = [] /\ ~ In (CEnd AtClient i) (conn u)) -> cut3 t n m a -> cut3 (t ++ u) n m a.
Proof.
  intros Q (x & i & es & st & gs & bs & E & L & G & Sc & Rc & Sw & N & Ea). destruct (Q _ _ E L) as [H1 H2]. exists x, i, es, st, gs, bs. rewrite conn_app. split; [exact E|]. split; [now apply lane_more|]. split; [rewrite xs_app, heard_app, H1, app_nil_r; now apply got_more|].
  split; [exact Sc|]. split; [exact Rc|]. split; [exact Sw|]. split; [|exact Ea]. intros I. apply in_app_or in I as [I|I]; auto.
Qed.
Theorem told_keeps a b i s n m z : LRun (a ++ TTold i :: b) s -> (forall x j, n = code x -> on_lane (conn (bare a)) j x -> j = i) -> cut3 (bare a) n m z -> cut3 (bare (a ++ TTold i :: b)) n m z.
Proof.
  intros R One C. destruct (told_reads_no_more _ _ _ _ R) as [H N]. rewrite bare_app in *. cbn [bare flat_map app] in *. fold (bare b) in *. apply cut3_stays; [|exact C]. intros x j E L. rewrite (One _ _ E L). rewrite conn_app in *. split.
  - rewrite xs_app, heard_app in H. apply (app_inv_head (heard AtClient i (xs (conn (bare a))))). now rewrite app_nil_r.
  - intros I. apply N. apply in_or_app. now right.
Qed.

(** ** Octets that come late *)
Definition arr (c : cev) : bool := match c with CX (XArrive _ _ _) => true | _ => false end.
Definition follow (c : cev) : list qev := match c with CX (XSay w i (b :: txt) _ _) => [QConn (CX (XArrive w i (len (b :: txt))))] | _ => [] end.
Definition early1 (e : tev) : list qev := match e with
  | TQ e => if existsb arr (conn [e]) then [] else e :: flat_map follow (conn [e])
  | _ => [] end.
(** Every octet comes as soon as it is written. *)
Definition early (t : list tev) : list qev := flat_map early1 t.
Lemma early_app a b : early (a ++ b) = early a ++ early b. Proof. apply flat_map_app. Qed.
Definition solid (l : list cev) : list cev := filter (fun c => negb (arr c)) l.
Lemma solid_app a b : solid (a ++ b) = solid a ++ solid b. Proof. apply filter_app. Qed.
Theorem early_same t : solid (conn (early t)) = solid (conn (bare t)) /\ makes (early t) = makes (bare t).
Proof.
  induction t as [|e t [IH1 IH2]]; [now split|]. change (e :: t) with ([e] ++ t). rewrite early_app, bare_app, !conn_app, !solid_app, !makes_app, IH1, IH2. enough (H : solid (conn (early [e])) = solid (conn (bare [e])) /\ makes (early [e]) = makes (bare [e])) by (destruct H as [-> ->]; now split).
  destruct e as [e|i m|i]; [|now split..]. assert (K : forall c, arr c = false -> solid (conn (flat_map follow [c])) = [] /\ makes (flat_map follow [c]) = []) by (intros [x|w j|w j] A; [destruct x as [w j txt u fs| | | | | | | |]; [destruct txt| | | | | | | |]| |]; split; reflexivity).
  unfold early, bare. cbn [flat_map early1 app]. rewrite !app_nil_r. destruct e as [src|k c|c|j op|i p n]; cbn [conn flat_map app existsb]; rewrite ?orb_false_r; try now split.
  - destruct (arr c) eqn:A; [destruct c as [x| |]; try discriminate A; destruct x; try discriminate A; now split|]. destruct (K c A) as [K1 K2]. cbn [flat_map app] in K1, K2. change (QPut k c :: follow c ++ []) with ([QPut k c] ++ follow c ++ []). rewrite conn_app, solid_app, makes_app, K1, K2, app_nil_r. now split.
  - destruct (arr c) eqn:A; [destruct c as [x| |]; try discriminate A; destruct x; try discriminate A; now split|]. destruct (K c A) as [K1 K2]. cbn [flat_map app] in K1, K2. change (QConn c :: follow c ++ []) with ([QConn c] ++ follow c ++ []). rewrite conn_app, solid_app, makes_app, K1, K2, app_nil_r. now split.
Qed.
Lemma heard_solid w i c : heard w i (xs (solid c)) = heard w i (xs c).
Proof. induction c as [|e c IH]; [reflexivity|]. change (e :: c) with ([e] ++ c). rewrite solid_app, !xs_app, !heard_app, IH. f_equal. destruct e as [x| |]; try reflexivity. destruct x; reflexivity. Qed.
Lemma said_solid w i c : said w i (xs (solid c)) = said w i (xs c).
Proof. induction c as [|e c IH]; [reflexivity|]. change (e :: c) with ([e] ++ c). rewrite solid_app, !xs_app, !said_app, IH. f_equal. destruct e as [x| |]; try reflexivity. destruct x; reflexivity. Qed.
Lemma rd_solid c : filter rd (solid c) = filter rd c.
Proof. induction c as [|e c IH]; [reflexivity|]. cbn [solid filter]. fold (solid c). destruct e as [x|w j|w j]; [destruct x|..]; cbn [arr negb]; cbn [filter]; rewrite IH; reflexivity. Qed.
Lemma early_rd t : filter rd (conn (early t)) = filter rd (conn (bare t)).
Proof. now rewrite <- rd_solid, (proj1 (early_same t)), rd_solid. Qed.

Record Like (s s' : ist) : Prop := { lk_txt : forall w i, x_txt s' w i = x_txt s w i; lk_took : forall w i, x_took s' w i = x_took s w i; lk_fin : forall w i, x_fin s' w i = x_fin s w i;
  lk_reset : forall w i, x_reset s' w i = x_reset s w i; lk_stop : forall w i, x_stop s' w i = x_stop s w i; lk_live : forall w, x_live s' w = x_live s w; lk_come : forall w i, x_come s' w i = len (x_txt s' w i) }.
Lemma at_lane_ext {A} (f g : side -> nat -> A) w i x y : (forall w' j, f w' j = g w' j) -> x = y -> forall w' j, at_lane f w i x w' j = at_lane g w i y w' j.
Proof. intros H -> w' j. unfold at_lane. destruct (_ && _); auto. Qed.
Lemma at_side_ext {A} (f g : side -> A) w x : (forall w', f w' = g w') -> forall w', at_side f w x w' = at_side g w x w'.
Proof. intros H w'. unfold at_side. destruct (same_side _ _); auto. Qed.
Lemma lrun_low t s : LRun t s -> forall w i, x_took s w i <= x_come s w i <= len (x_txt s w i).
Proof.
  assert (X : forall s e s', CStep s e s' -> (forall w i, x_took s w i <= x_come s w i <= len (x_txt s w i)) -> forall w i, x_took s' w i <= x_come s' w i <= len (x_txt s' w i)).
  { intros s0 e s0' S H w i. specialize (H w i) as Hw. destruct S as [e s0' S| |]; auto. inversion S; subst; cbn [x_took x_come x_txt]; auto.
    - destruct (lane_cases who w sid i) as [(_ & -> & ->)|(_ & N)]; [rewrite at_lane_here, length_app; lia|rewrite at_lane_there by exact N; exact Hw].
    - destruct (lane_cases w0 w sid i) as [(_ & -> & ->)|(_ & N)]; [rewrite at_lane_here; lia|rewrite at_lane_there by exact N; exact Hw].
    - destruct (lane_cases (opposite who) w sid i) as [(_ & <- & ->)|(_ & N)]; [rewrite at_lane_here; lia|rewrite at_lane_there by exact N; exact Hw]. }
  induction 1 as [|t s e s' R IH S N|t s i0 m R IH F L C|t s i0 R IH L F N]; [cbn; auto| | |exact IH].
  - inversion S; subst; auto; eapply X; eassumption.
  - intros w i. specialize (IH w i). cbn [x_took x_come x_txt]. destruct (lane_cases AtServer w i0 i) as [(_ & <- & ->)|(_ & E)]; [rewrite at_lane_here; lia|rewrite at_lane_there by exact E; exact IH].
Qed.
Lemma cstep_early s s1 e s' : Like s s1 -> (forall w i, x_come s w i <= len (x_txt s w i)) -> CStep s e s' -> arr e = false -> exists s2, CStep s1 e s2 /\
  ((forall w i b txt u fs, e <> CX (XSay w i (b :: txt) u fs)) -> Like s' s2) /\
  (forall w i b txt u fs, e = CX (XSay w i (b :: txt) u fs) -> exists s3, CStep s2 (CX (XArrive w i (len (b :: txt)))) s3 /\ Like s' s3).
Proof.
  intros K Lo S A. destruct K as [K1 K2 K3 K4 K5 K6 K7]. destruct S as [e s' S|who i L St Fi To|who i L].
  - inversion S; subst; try discriminate A.
    + eexists. split; [constructor; apply XS_say; rewrite ?K3, ?K4, ?K6; assumption|]. split.
      * intros N. destruct txt as [|b txt]; [|destruct (N _ _ _ _ _ _ eq_refl)]. constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto; [apply at_lane_ext; [exact K1|now rewrite K1]|].
        intros w i. rewrite K7. destruct (lane_cases who w sid i) as [(_ & -> & ->)|(_ & N1)]; [now rewrite at_lane_here, app_nil_r|now rewrite at_lane_there by exact N1].
      * intros w i b txt' u' fs' [= -> -> -> -> ->]. eexists. split.
        -- constructor. apply XS_arrive; cbn [x_txt x_come x_reset]; [now rewrite K4|cbn; lia|rewrite K7, at_lane_here, length_app; lia].
        -- constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto; [apply at_lane_ext; [exact K1|now rewrite K1]|].
           intros w' j. rewrite K7. destruct (lane_cases w w' i j) as [(_ & -> & ->)|(_ & N1)]; [now rewrite !at_lane_here, length_app|rewrite !at_lane_there by exact N1; apply K7].
    + eexists. split; [constructor; apply XS_read; rewrite ?K1, ?K2, ?K5, ?K6, ?K7, ?K1; try assumption; specialize (Lo (opposite who) sid); lia|]. split; [|discriminate]. intros _.
      constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto. apply at_lane_ext; [exact K2|now rewrite K2].
    + eexists. split; [constructor; constructor; now rewrite K6|]. split; [|discriminate]. intros _. now constructor.
    + eexists. split; [constructor; constructor; rewrite ?K3, ?K4, ?K6; assumption|]. split; [|discriminate]. intros _. constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto. now apply at_lane_ext.
    + eexists. split; [constructor; constructor; rewrite ?K3, ?K4, ?K6; assumption|]. split; [|discriminate]. intros _. constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto. now apply at_lane_ext.
    + eexists. split; [constructor; constructor; rewrite ?K6; assumption|]. split; [|discriminate]. intros _. constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto. now apply at_lane_ext.
    + eexists. split; [constructor; constructor; rewrite ?K6; assumption|]. split; [|discriminate]. intros _. constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto. now apply at_side_ext.
    + eexists. split; [constructor; constructor; rewrite ?K6; assumption|]. split; [|discriminate]. intros _. constructor; cbn [x_txt x_come x_took x_fin x_reset x_stop x_live]; auto. now apply at_side_ext.
  - exists s1. split; [constructor; rewrite ?K1, ?K2, ?K3, ?K5, ?K6; assumption|]. split; [|discriminate]. intros _. now constructor.
  - exists s1. split; [constructor; now rewrite K6|]. split; [|discriminate]. intros _. now constructor.
Qed.
Lemma arr_like s s1 e s' : Like s s1 -> CStep s e s' -> arr e = true -> Like s' s1.
Proof. intros [K1 K2 K3 K4 K5 K6 K7] S A. destruct S as [e s' S| |]; try discriminate A. inversion S; subst; try discriminate A. now constructor. Qed.
Theorem early_run t s : LRun t s -> exists s', QRun (early t) s' /\ Like s s'.
Proof.
  induction 1 as [|t s e s' R IH S N|t s i0 m R IH F L C|t s i0 R IH L F N]; [exists ist0; split; constructor; reflexivity|..].
  - destruct IH as (s1 & R1 & K). pose proof (lrun_low _ _ R) as Lo. assert (Lo' : forall w i, x_come s w i <= len (x_txt s w i)) by (intros w i; exact (proj2 (Lo w i))). destruct (early_same t) as [E1 E2]. rewrite early_app. unfold early at 2. cbn [flat_map]. rewrite app_nil_r. cbn [early1].
    assert (Go : forall c (q : qev), conn [q] = [c] -> CStep s c s' -> (forall s2, CStep s1 c s2 -> QRun (early t ++ [q]) s2) -> exists s2, QRun (early t ++ (if existsb arr (conn [q]) then [] else q :: flat_map follow (conn [q]))) s2 /\ Like s' s2).
    { intros c q E Sc Pu. rewrite E. cbn [existsb flat_map]. rewrite orb_false_r. destruct (arr c) eqn:A; [exists s1; rewrite app_nil_r; split; [exact R1|exact (arr_like _ _ _ _ K Sc A)]|].
      destruct (cstep_early _ _ _ _ K Lo' Sc A) as (s2 & S2 & H1 & H2). specialize (Pu _ S2). assert (D : (exists w i b txt u fs, c = CX (XSay w i (b :: txt) u fs)) \/ (follow c = [] /\ forall w i b txt u fs, c <> CX (XSay w i (b :: txt) u fs))).
      { destruct c as [x|w j|w j]; try (right; split; [reflexivity|discriminate]). destruct x as [w j [|b txt] u fs| | | | | | | |]; try (right; split; [reflexivity|discriminate]). left. eauto 10. }
      destruct D as [(w & i & b & txt & u & fs & ->)|(-> & D)]; [|exists s2; cbn [app]; split; [exact Pu|exact (H1 D)]]. destruct (H2 _ _ _ _ _ _ eq_refl) as (s3 & S3 & K3). exists s3. split; [|exact K3].
      cbn [follow app]. change [q; QConn (CX (XArrive w i (len (b :: txt))))] with ([q] ++ [QConn (CX (XArrive w i (len (b :: txt))))]). rewrite app_assoc. exact (QR_conn _ _ _ _ Pu S3 eq_refl). }
    inversion S as [src L Nm|k c s2 Sc Ca Lk|c s2 Sc Ca|j op L|i p n L Rl Im Nn]; subst.
    + exists s1. split; [|exact K]. cbn. apply QR_make; [exact R1|now rewrite (lk_live _ _ K)|exact Nm].
    + apply (Go c (QPut k c) eq_refl Sc). intros s2 S2. eapply QR_put; [exact R1|exact S2|exact Ca|rewrite E2; assumption].
    + apply (Go c (QConn c) eq_refl Sc). intros s2 S2. exact (QR_conn _ _ _ _ R1 S2 Ca).
    + exists s1. split; [|exact K]. cbn. apply QR_decode; [exact R1|now rewrite (lk_live _ _ K)].
    + exists s1. split; [|exact K]. cbn. apply QR_take; [exact R1|now rewrite (lk_live _ _ K)|exact Rl|rewrite <- heard_solid, E1, heard_solid; exact Im|]. destruct n as [j|q]; [|exact I]. destruct Nn as [Q (x & I & M)]. split; [exact Q|]. exists x. split; [|exact M]. now rewrite <- said_solid, E1, said_solid.
  - destruct IH as (s1 & R1 & [K1 K2 K3 K4 K5 K6 K7]). exists s1. rewrite early_app. cbn. rewrite app_nil_r. split; [exact R1|now constructor].
  - destruct IH as (s1 & R1 & K). exists s1. rewrite early_app. cbn. rewrite app_nil_r. now split.
Qed.
(** What the client can put down is the same. *)
Theorem early_cut t n m a : cut3 (early t) n m a <-> cut3 (bare t) n m a.
Proof. split; apply cut_same; [exact (early_rd t)|exact (eq_sym (early_rd t))]. Qed.
Theorem early_whole pl t n m a : ans3_end pl (early t) n m a <-> ans3_end pl (bare t) n m a.
Proof. split; apply whole_same; [exact (early_rd t)|exact (eq_sym (early_rd t))]. Qed.
Theorem early_octs t n i p : octs3 (early t) n i p <-> octs3 (bare t) n i p.
Proof. split; apply octs_same; [exact (early_rd t)|exact (eq_sym (early_rd t))]. Qed.

(** ** What the client can know *)
Definition stops_ (c : list cev) : Prop := In (XLeave AtClient) (xs c) \/ exists why, In (XRefuse AtClient why) (xs c).
Definition broke3_told (t : list tev) (n : nat) : Prop := (exists x i, n = code x /\ on_lane (conn (bare t)) i x /\ (In (TTold i) t \/ In (XStop AtClient i) (xs (conn (bare t))))) \/ stops_ (conn (bare t)).
(** What the client does, and what it is told. *)
Definition own3 (c : cev) : bool := rd c || match c with CX (XStop AtClient _) | CX (XLeave AtClient) | CX (XRefuse AtClient _) => true | _ => false end.
Definition mine (e : tev) : list tev := match e with TQ e => map (fun c => TQ (QConn c)) (filter own3 (conn [e])) | TTold i => [TTold i] | TLate _ _ => [] end.
Definition view (t : list tev) : list tev := flat_map mine t.
Lemma view_app a b : view (a ++ b) = view a ++ view b. Proof. apply flat_map_app. Qed.
Lemma view_told t i : In (TTold i) t <-> In (TTold i) (view t).
Proof.
  unfold view. rewrite in_flat_map. split; [intros I; exists (TTold i); split; [exact I|now left]|]. intros ([e|j m|j] & I & J); [|destruct J|destruct J as [[= ->]|[]]; exact I]. apply in_map_iff in J as (c & Q & _). discriminate Q.
Qed.
Lemma bare_conn l : conn (bare (map (fun c => TQ (QConn c)) l)) = l.
Proof. induction l as [|c l H]; [reflexivity|]. change (c :: l) with ([c] ++ l). rewrite map_app, bare_app, conn_app, H. reflexivity. Qed.
Lemma view_own t : conn (bare (view t)) = filter own3 (conn (bare t)).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite view_app, !bare_app, !conn_app, filter_app, IH. f_equal. unfold view. cbn [flat_map]. rewrite app_nil_r. destruct e as [e|j m|j]; [|reflexivity|reflexivity]. cbn [mine bare flat_map app].
  etransitivity; [|exact (bare_conn (filter own3 (conn [e])))]. reflexivity.
Qed.
Lemma rd_own c : filter rd (filter own3 c) = filter rd c.
Proof. induction c as [|e c IH]; [reflexivity|]. cbn [filter]. destruct (own3 e) eqn:O; cbn [filter]; [now rewrite IH|]. apply orb_false_iff in O as [-> _]. exact IH. Qed.
Section View.
Variables (t t' : list tev).
Hypothesis V : view t = view t'.
Lemma view_own_same : filter own3 (conn (bare t)) = filter own3 (conn (bare t')). Proof. now rewrite <- !view_own, V. Qed.
Lemma view_rd : filter rd (conn (bare t)) = filter rd (conn (bare t')). Proof. now rewrite <- rd_own, view_own_same, rd_own. Qed.
Lemma view_in x : own3 (CX x) = true -> In x (xs (conn (bare t))) -> In x (xs (conn (bare t'))).
Proof. intros O I. apply in_xs in I. apply in_xs, (filter_In own3). rewrite <- view_own_same. now apply filter_In. Qed.
Lemma view_broke n : broke3_told t n -> broke3_told t' n.
Proof.
  intros [(x & i & E & L & H)|[H|(why & H)]].
  - left. exists x, i. split; [exact E|]. split; [exact (same_lane _ _ view_rd _ _ L)|]. destruct H as [H|H]; [left; apply (proj2 (view_told _ _)); rewrite <- V; exact (proj1 (view_told _ _) H)|right; now apply view_in].
  - right. left. now apply view_in.
  - right. right. exists why. now apply view_in.
Qed.
End View.
Section Verdict.
Variable pl : FSH3Msg.policy.
Definition told_says (t : list tev) (n : nat) (m : bytes) : verdict -> Prop := Says (ans3_end pl (bare t) n m) (cut3 (bare t) n m) (broke3_told t n).
Theorem verdict_told t t' n m v : view t = view t' -> told_says t n m v <-> told_says t' n m v.
Proof.
  assert (K : forall t t', view t = view t' -> told_says t n m v -> told_says t' n m v); [|intros E; split; [exact (K _ _ E)|exact (K _ _ (eq_sym E))]].
  clear t t'. intros t t' E H. pose proof (view_rd _ _ E) as Rd. destruct H as [a W|a P N|a P B|N1 N2].
  - apply Sy_all. exact (whole_same _ _ _ _ _ _ Rd W).
  - apply Sy_some; [exact (cut_same _ _ _ _ _ Rd P)|]. intros B. exact (N (view_broke _ _ (eq_sym E) _ B)).
  - apply Sy_cut; [exact (cut_same _ _ _ _ _ Rd P)|exact (view_broke _ _ E _ B)].
  - apply Sy_none; intros a H; [exact (N1 a (whole_same _ _ _ _ _ _ (eq_sym Rd) H))|exact (N2 a (cut_same _ _ _ _ _ (eq_sym Rd) H))].
Qed.
End Verdict.
Theorem told_broke t s n : LRun t s -> broke3_told t n -> broke3 (bare t) n.
Proof.
  intros R [(x & i & E & L & [H|H])|[H|H]]; [left|left|right; now left|right; now right]; exists x, i; (split; [exact E|]; split; [exact L|]); [left|now right].
  apply in_split in H as (a & b & ->). destruct (told_after _ _ _ _ R) as [H _]. apply in_xs. rewrite bare_app, conn_app. apply in_or_app. now left.
Qed.

(** What was had of the octets stays as it was, as long as nothing is read on
    the stream. *)
Theorem octs3_stays t u n i p : heard AtClient i (xs (conn u)) = [] -> octs3 (t ++ u) n i p -> octs3 t n i p.
Proof.
  intros H (x & E & L & I). rewrite conn_app in *. rewrite xs_app, heard_app, H, app_nil_r in I. exists x. split; [exact E|]. split; [|exact I].
  destruct L as [L|(q & (U & Hd) & Q)]; [now left|right]. exists q. split; [split; [exact U|]|exact Q]. rewrite xs_app, heard_app, H, app_nil_r in Hd. exact Hd.
Qed.

(** ** The same events, and a clock for them *)
Definition moves_ (e : qev) : bool := negb (existsb arr (conn [e])).
Theorem early_all t : filter moves_ (early t) = filter moves_ (bare t).
Proof.
  induction t as [|e t IH]; [reflexivity|]. change (e :: t) with ([e] ++ t). rewrite early_app, bare_app, !filter_app, IH. f_equal. destruct e as [e|i m|i]; [|reflexivity|reflexivity]. unfold early, bare. cbn [flat_map early1 app]. rewrite !app_nil_r. cbn [filter]. unfold moves_ at 2. destruct (existsb arr (conn [e])) eqn:A; [reflexivity|]. cbn [negb].
  cbn [filter]. unfold moves_ at 1. rewrite A. cbn [negb]. f_equal. assert (K : forall l, filter moves_ (flat_map follow l) = []); [|apply K]. induction l as [|c l H]; [reflexivity|]. cbn [flat_map]. rewrite filter_app, H, app_nil_r. destruct c as [x|w j|w j]; try reflexivity. destruct x as [w j txt u fs| | | | | | | |]; try reflexivity. destruct txt; reflexivity.
Qed.
(** The time of the [j]th of [early t]: that of the event that it comes with. *)
Fixpoint upto (t : list tev) (j : nat) : nat := match j, t with 0, _ | _, [] => 0 | _, e :: r => S (upto r (j - len (early1 e))) end.
Lemma upto_mono t : forall i j, i <= j -> upto t i <= upto t j.
Proof. induction t as [|e t IH]; intros [|i] [|j] L; cbn [upto]; try lia. apply le_n_S, IH. lia. Qed.
Lemma upto_front a : forall b, upto (a ++ b) (len (early a)) <= len a.
Proof.
  induction a as [|e a IH]; intros b; [destruct b; cbn; lia|]. cbn [app upto length]. destruct (len (early (e :: a))) eqn:L; [cbn; lia|]. rewrite <- L. cbn [early flat_map]. rewrite length_app, Nat.add_comm, Nat.add_sub. apply le_n_S, IH.
Qed.
Lemma upto_back t : forall x y, early t = x ++ y -> exists z, early (firstn (upto t (len x)) t) = x ++ z.
Proof.
  induction t as [|e t IH]; intros x y E; [destruct x; [exists []; reflexivity|discriminate E]|]. destruct x as [|c x]; [cbn; eauto|]. cbn [upto]. set (w := c :: x) in *. assert (Nw : exists k, len w = S k) by (now exists (len x)). destruct Nw as (k & Nw). rewrite Nw. cbn [firstn]. rewrite <- Nw.
  cbn [early flat_map] in E |- *. fold (early t) in E. fold (early (firstn (upto t (len w - len (early1 e))) t)). apply app_eq_app in E as (l & [[E1 E2]|[E1 E2]]).
  - rewrite E1. exists (l ++ early (firstn (upto t (len w - len (w ++ l))) t)). now rewrite <- app_assoc.
  - rewrite E1, length_app, Nat.add_comm, Nat.add_sub. destruct (IH _ _ E2) as (z & Z). exists z. rewrite Z. now rewrite app_assoc.
Qed.
