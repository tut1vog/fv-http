(** * SK-Q7-E3-C (file SKCacheGrant): the leave to answer one request

    [SKCacheRun.Leave] has three ways to answer, and they do not ask for the
    same: a pushed response is not compared with what else is stored; a 304 is
    compared only with what it updates; and a 304 that came at any earlier
    time will do, for any later request with the same text.  Here a request
    has a time at which it came to the cache ([want]), the leave is given at
    one moment ([Grant]), and sending the answer may end later ([Delivery]).

    - T122, [grant_permit]: what [SKReuse.AuthorizedReuse] asks for, part by
      part.  The whole cache is [SKReuse.Kept], the entry is in it, and it is
      [SKReuse.Permit]ted.  [grant_authorized]: so what is left is the last
      part, the order by Date.  It is not the same order, and
      [SKCacheGrantEx] has where they differ;
    - T123, [Suits]: one relation for the three ways, and one comparison over
      all of them.  [grant_leave]: with what [Leave] has;
    - T124, [delivered_check]: an answer that rests on a 304 alone is for a
      request that was there when this 304 came.  A later request needs a
      ground of its own.  [own_check]: if the 304 was asked for after the
      request came, the content is what the resource had at some time between
      the request and the 304;
    - T125, [grant_clean]: what an unsafe request made invalid answers no
      later request, in any of the three ways, without an exchange that came,
      or was asked for, since;
    - T126, [read_after_write]: then the content is not older than the
      write, if what was stored since was also asked for since, and the
      client asked for all of it: this has nothing of a pushed response.
      [no_evidence]: and a cache that has no exchange which was asked for
      since cannot tell by these alone: there is an origin which said the truth each
      time and has other content by then.

    No axiom. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec Conditional Cache CacheMore HFContext HFCacheRangeInvalidation HFCacheValidate HFCacheValidateUpdate HFCachePolicyStore HFCachePolicyUse SKReuse SKCacheRun.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Section Grant.
Context {X : Type}.
Variable Saw : X -> exch -> Prop.
Variable Window : X -> nat -> Prop.
Variable rl : rules.
Variable sure : list field -> bool.
Variable reg : registry.
Variable strict : bool.
Local Abbreviation item := (@item X).
Local Abbreviation note := (@note X).
Local Abbreviation Run := (run Saw Window rl sure reg strict).
Local Abbreviation chain i := ((it_from i, it_first i) :: it_checks i).

(** A request, and when it came to the cache. *)
Record want := Want { w_ask : request; w_at : nat }.

(** ** T123: what may answer, in one relation *)
(** A 304 has just come, and [i'] is what it made of a stored response that
    fits the request.  The cache may have dropped it in the same step: it is
    still the answer that was validated. *)
Definition Checked_now (past : list note) (t : nat) (b : request) (i' : item) : Prop := exists y ey changes c0 rest i st', past = Note t (Checked b y ey changes) c0 :: rest /\
  In i c0 /\ In (it_st i, st') changes /\ Key rl b i /\ i' = renewed strict y ey i st'.
Inductive ground := By_check | By_window | By_self.
Definition Suits (past : list note) (t : nat) (c : list item) (b : request) (obs : observation) (i : item) (out : list field) (g : ground) : Prop := Key rl b i /\ it_off i = false /\ match g with
  | By_check => Checked_now past t b i /\ out = s_resp (it_st i)
  | By_window => In i c /\ Window (it_from i) t /\ it_checks i = [] /\ out = s_resp (it_st i)
  | By_self => In i c /\ at_time obs = N.of_nat t /\ Direct rl b i obs out end.
Definition Grant (past : list note) (t : nat) (c : list item) (w : want) (obs : observation) (i : item) (out : list field) (g : ground) : Prop :=
  w_at w <= t /\ Suits past t c (w_ask w) obs i out g /\ forall i' out' g', Suits past t c (w_ask w) obs i' out' g' -> date_of rl (it_st i') <= date_of rl (it_st i).
(** The leave is of one moment; the answer may be under way for longer. *)
Definition Delivery (past : list note) (t : nat) (w : want) (obs : observation) (i : item) (out : list field) (g : ground) : Prop := exists l p t0 tg c, past = l ++ p /\ (forall n, In n l -> tg <= n_at n) /\
  Run p t0 c /\ t0 <= tg <= t /\ Grant p tg c w obs i out g.

(** What two grants at one moment choose has the same date. *)
Theorem grant_date past t c w w' obs i out g i' out' g' : w_ask w = w_ask w' -> Grant past t c w obs i out g -> Grant past t c w' obs i' out' g' -> date_of rl (it_st i) = date_of rl (it_st i').
Proof. intros E (_ & S & M) (_ & S' & M'). rewrite <- E in S', M'. apply Nat.le_antisymm; [exact (M' _ _ _ S)|exact (M _ _ _ S')]. Qed.

(** With [Leave]: two of the ways have all that it asks for.  The third has
    it where all that the 304 updated may answer. *)
Theorem grant_leave past t c w obs i out g : Grant past t c w obs i out g -> match g with
  | By_self => Leave Window rl strict past t c (w_ask w) i out (Direct_ obs)
  | By_window => Leave Window rl strict past t c (w_ask w) i out Pushed_
  | By_check => exists y ey changes c0 rest i0, past = Note t (Checked (w_ask w) y ey changes) c0 :: rest /\ i = renewed strict y ey i0 (it_st i) /\
      ((forall j st', In j c0 -> In (it_st j, st') changes -> Key rl (w_ask w) j /\ Key rl (w_ask w) (renewed strict y ey j st') /\ it_off (renewed strict y ey j st') = false) ->
       Leave Window rl strict past t c (w_ask w) i0 out (Checked_ t y)) end.
Proof.
  intros (_ & (K & O & G) & M). destruct g.
  - destruct G as ((y & ey & ch & c0 & rest & i0 & st' & E & I & J & K0 & ->) & ->). exists y, ey, ch, c0, rest, i0. split; [exact E|]. split; [reflexivity|]. intros All. exists ey, ch, c0, st'. split; [rewrite E; now left|]. split; [exact I|]. split; [exact K0|]. split; [exact J|]. split; [reflexivity|].
    intros j st'' Ij Jj. destruct (All _ _ Ij Jj) as (K1 & K2 & K3). apply (M (renewed strict y ey j st'') (s_resp st'') By_check). split; [exact K2|]. split; [exact K3|]. split; [|reflexivity]. exists y, ey, ch, c0, rest, j, st''. auto.
  - destruct G as (I & W & N & ->). repeat (split; [solve [auto]|]). reflexivity.
  - destruct G as (I & T & D). split; [exact T|]. split; [exact I|]. split; [exact D|]. intros j o Ij Dj. apply (M j o By_self). split; [exact (proj1 Dj)|]. split; [exact (proj1 (proj2 Dj))|]. split; [exact Ij|]. split; [exact T|exact Dj].
Qed.

(** ** T122: [SKReuse.AuthorizedReuse], part by part *)
(** For a 304 the entry is the one that it confirms, in the cache as it was
    when the 304 came. *)
Theorem grant_permit past t0 t c w obs i out g : Run past t0 c -> t0 <= t -> Waited past -> Grant past t c w obs i out g -> exists db e, match g with
    | By_check => exists y ey changes i0 rest, past = Note t (Checked (w_ask w) y ey changes) db :: rest /\ e = entry_of i0 /\ In i0 db /\ i = renewed strict y ey i0 (it_st i)
    | _ => db = c /\ e = entry_of i /\ In i c end /\
  Forall (Kept Saw rl sure) (map entry_of db) /\ In e (map entry_of db) /\ Permit Saw (fun x => Window x t) rl sure (w_ask w) e obs out.
Proof.
  intros R L Wa G. destruct (G) as (_ & (K & O & S) & _). destruct g.
  - destruct S as ((y & ey & ch & c0 & rest & i0 & st' & E & I & J & K0 & ->) & ->). exists c0, (entry_of i0). split; [exists y, ey, ch, i0, rest; auto|]. assert (N : In (Note t (Checked (w_ask w) y ey ch) c0) past) by (rewrite E; now left).
    split; [|split; [apply in_map; exact I|]].
    + destruct (run_back _ _ _ _ _ _ _ _ _ _ R N) as (p & t1 & c1 & l & R1 & _ & _ & Ep). cbn in R1. apply Forall_forall. intros e Ie. apply in_map_iff in Ie as (j & <- & Ij). apply (real_kept _ _ _ _ _ _ _ _ _ R1); [|exact Ij].
      intros u b z ez ch' c' j' s' H. apply (Wa u b z ez ch' c' j' s'). rewrite Ep. apply in_or_app. right. now right.
    + exists (identity (it_slot i0)). split; [exact K0|]. left. exact (By_304 _ _ _ _ _ (entry_of i0) _ _ _ (proj1 (real_confirms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R Wa N I J))).
  - destruct S as (I & W & N & ->). exists c, (entry_of i). split; [auto|]. split; [|split; [apply in_map; exact I|]].
    + apply Forall_forall. intros e Ie. apply in_map_iff in Ie as (j & <- & Ij). exact (real_kept _ _ _ _ _ _ _ _ _ R Wa _ Ij).
    + exists (identity (it_slot i)). split; [exact K|]. left. apply (By_push _ _ _ _ _ (entry_of i) W). cbn. now rewrite N.
  - destruct S as (I & _ & (_ & _ & N & D)). exists c, (entry_of i). split; [auto|]. split; [|split; [apply in_map; exact I|]].
    + apply Forall_forall. intros e Ie. apply in_map_iff in Ie as (j & <- & Ij). exact (real_kept _ _ _ _ _ _ _ _ _ R Wa _ Ij).
    + exists (identity (it_slot i)). split; [exact K|]. right. auto.
Qed.
(** So only the order is left.  [SKReuse] compares the dates from before the
    304, and counts as permitted whatever some cache could have confirmed. *)
Corollary grant_authorized past t0 t c w obs i out g : Run past t0 c -> t0 <= t -> Waited past -> Grant past t c w obs i out g -> exists db e, Permit Saw (fun x => Window x t) rl sure (w_ask w) e obs out /\
  (AuthorizedReuse Saw (fun x => Window x t) rl sure db (w_ask w) e obs out <->
   forall e' out', In e' db -> Permit Saw (fun x => Window x t) rl sure (w_ask w) e' obs out' -> date_value (config rl) (e_st e') <= date_value (config rl) (e_st e)).
Proof.
  intros R L Wa G. destruct (grant_permit _ _ _ _ _ _ _ _ _ R L Wa G) as (db & e & _ & K & I & P). exists (map entry_of db), e. split; [exact P|]. unfold AuthorizedReuse. tauto.
Qed.

(** ** T124: a 304 is for those who wait for it *)
Theorem grant_check past t c w obs i out : Grant past t c w obs i out By_check -> exists y ey rest, it_checks i = (y, ey) :: rest /\ w_at w <= t /\ out = s_resp (it_st i) /\ exists changes c0 p, past = Note t (Checked (w_ask w) y ey changes) c0 :: p.
Proof. intros (L & (_ & _ & (y & ey & ch & c0 & rest & i0 & st' & E & _ & _ & _ & ->) & ->) & _). exists y, ey, (it_checks i0). split; [reflexivity|]. eauto 8. Qed.
Theorem delivered_check past t w obs i out : Delivery past t w obs i out By_check -> exists y ey rest, it_checks i = (y, ey) :: rest /\ Saw y ey /\ status (x_ans ey) = 304 /\ w_at w <= x_got ey <= t.
Proof.
  intros (l & p & t0 & tg & c & _ & _ & R & L & G). destruct (grant_check _ _ _ _ _ _ _ G) as (y & ey & rest & E & Lw & _ & ch & c0 & p' & Ep). exists y, ey, rest. split; [exact E|].
  destruct (checked_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R ltac:(rewrite Ep; now left)) as (S & Gt & _ & _ & pol & pool & hits & V). split; [exact S|]. split; [exact (not_modified _ _ _ _ _ _ _ _ _ _ _ _ _ V)|lia].
Qed.

(** ** T125: what was made invalid *)
Theorem grant_clean past t0 t c w obs i out g tw x ex c1 tg : strict = true -> Run past t0 c -> Grant past t c w obs i out g -> In (Note tw (Took x ex) c1) past -> Unsafe_done reg ex tg -> identity (it_slot i) = tg ->
  tw <= x_got (it_first i) \/ exists y ey, In (y, ey) (it_checks i) /\ tw <= x_sent ey.
Proof.
  intros Sr R (_ & (_ & O & G) & _) I U Ti. assert (K : In i c -> tw <= x_got (it_first i) \/ exists y ey, In (y, ey) (it_checks i) /\ tw <= x_sent ey).
  { intros J. destruct (note_split _ _ _ _ _ _ _ _ _ _ R I) as (l & p & E). destruct (clean_after _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ Sr R E U _ J Ti) as [[O' _]|H]; [congruence|exact H]. }
  destruct g; [|exact (K (proj1 G))|exact (K (proj1 G))]. destruct G as ((y & ey & ch & c0 & rest & i0 & st' & E & J & _ & _ & ->) & _). rewrite E in R, I. destruct I as [I|I]; [discriminate I|]. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst.
  destruct (note_split _ _ _ _ _ _ _ _ _ _ R1 I) as (l & p & E). destruct (clean_after _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ eq_refl R1 E U _ J eq_refl) as [[O' M]|[H|(z & ez & Iz & H)]]; [|left; exact H|right; exists z, ez; split; [now right|exact H]].
  right. exists y, ey. split; [now left|]. unfold renewed, it_off in O, O'. cbn in O. unfold it_off in O. rewrite O' in O. cbn in O. apply negb_false_iff in O. unfold lifts in O. cbn in O. apply Nat.leb_le in O. lia.
Qed.

(** ** Content *)
Hypothesis No_dates : forall fs, sure fs = false.
Variable W : world.
Variable year : nat.
Variable Made : request -> nat -> resp -> Prop.
Variable Asked_by : X -> Prop.
Hypothesis True_ : True_made W year Made.
Hypothesis Own : forall x ex, Saw x ex -> Owned Made Asked_by x ex.
Hypothesis Same_uri : forall u v, same_target rl u v -> u = v.
Hypothesis Strong_ : Strong_world W.
Local Abbreviation Was := (Was Saw W Made Asked_by).
Lemma strong_less (l p : list note) : Strong_304 (l ++ p) -> Strong_304 p.
Proof. intros H ? ? ? ? ? ? K. exact (H _ _ _ _ _ _ (in_or_app _ _ _ (or_intror K))). Qed.
(** The content is what the resource had at each time that it was made or
    confirmed, and the 304 of this very moment is one. *)
Theorem grant_content past t0 t c w obs i out g : Run past t0 c -> t0 <= t -> Strong_304 past -> Grant past t c w obs i out g -> Full_get i -> forall z ez, In (z, ez) (chain i) ->
  x_got ez <= t /\ req_target (x_ask ez) = s_uri (it_st i) /\ exists g r, Was z ez g r /\ it_body i = sh_body r.
Proof.
  intros R L St (_ & (_ & _ & G) & _) F z ez Z. assert (K : In i c -> x_got ez <= t /\ req_target (x_ask ez) = s_uri (it_st i) /\ exists g r, Was z ez g r /\ it_body i = sh_body r).
  { intros J. destruct (every_content _ _ _ _ _ _ No_dates _ _ _ _ True_ Own Same_uri Strong_ _ _ _ R St _ J F _ _ Z) as (A & B). split; [lia|exact B]. }
  destruct g; [|exact (K (proj1 G))|exact (K (proj1 G))]. destruct G as ((y & ey & ch & c0 & rest & i0 & st' & E & J & H & _ & ->) & _). assert (N : In (Note t (Checked (w_ask w) y ey ch) c0) past) by (rewrite E; now left).
  destruct (checked_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R N) as (_ & Gt & _ & _ & pol & pool & hits & V). pose proof (proj1 (changed _ _ _ _ _ _ _ _ _ _ V H)) as Q. assert (F0 : Full_get i0) by (destruct F as [F1 F2]; cbn in F1, F2; rewrite Q in F1, F2; now split).
  cbn [renewed it_st it_slot value it_body it_checks it_from it_first] in *. replace (s_uri st') with (s_uri (it_st i0)) by (rewrite Q; reflexivity).
  assert (Zs : (z, ez) = (y, ey) \/ In (z, ez) (chain i0)) by (destruct Z as [Z|[Z|Z]]; [right; now left|left; now symmetry|right; now right]). destruct Zs as [Zs|Zs].
  - injection Zs as -> ->. split; [lia|]. destruct (changed_applicable _ _ _ _ _ _ _ _ _ _ _ _ _ _ V (proj2 (changed _ _ _ _ _ _ _ _ _ _ V H))) as (_ & (Ut & _)). split; [exact (Same_uri _ _ Ut)|].
    destruct (St _ _ _ _ _ _ N) as (e & T & Nw); [intros X0; rewrite X0 in H; destruct H|]. destruct (strong_304 _ _ _ _ _ _ No_dates _ _ _ _ True_ Own Same_uri Strong_ _ _ _ _ _ _ _ _ _ _ _ _ R N J H F0 T Nw) as (g & r & Wa & _ & Bo). eauto.
  - rewrite E in R, St. inversion R as [|? t1 ? ? ? ? R1 L1 S]; subst. destruct (every_content _ _ _ _ _ _ No_dates _ _ _ _ True_ Own Same_uri Strong_ _ _ _ R1 (strong_less [_] _ St) _ J F0 _ _ Zs) as (A & B). split; [lia|exact B].
Qed.
(** T124: the 304 was asked for after the request came.  Then the answer is
    what the resource had at some time while the request was waiting. *)
Theorem own_check past t w obs i out : Plain_world W -> Strong_304 past -> Delivery past t w obs i out By_check -> Full_get i -> exists y ey rest, it_checks i = (y, ey) :: rest /\ w_at w <= x_got ey <= t /\
  exists g r, g <= x_got ey /\ (w_at w <= x_sent ey -> Asked_by y -> w_at w <= g) /\ W g (w_ask w) = Some r /\ it_body i = sh_body r.
Proof.
  intros Pl St D F. destruct (delivered_check _ _ _ _ _ _ D) as (y & ey & rest & E & _ & _ & L). exists y, ey, rest. split; [exact E|]. split; [exact L|].
  destruct D as (l & p & t0 & tg & c & -> & _ & R & Lt & G). destruct (grant_check _ _ _ _ _ _ _ G) as (y' & ey' & rest' & E' & _ & _ & ch & c0 & p' & Ep). rewrite E in E'. injection E' as <- <- <-.
  destruct (grant_content _ _ _ _ _ _ _ _ _ R (proj1 Lt) (strong_less _ _ St) G F y ey ltac:(rewrite E; right; now left)) as (_ & _ & g & r & (_ & _ & Lg & Lo & Eg) & Bo).
  destruct (checked_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R ltac:(rewrite Ep; now left)) as (_ & _ & Co & _). exists g, r. split; [exact Lg|]. split; [intros Lw As; specialize (Lo As); lia|]. split; [|exact Bo]. now rewrite <- (Pl g _ _ Co).
Qed.

(** ** T126: after a write *)
(** The write was answered before the request came.  Each of the three ways. *)
Theorem read_after_write past t w obs i out g tw x ex c1 tg : strict = true -> Strong_304 past -> Delivery past t w obs i out g -> In (Note tw (Took x ex) c1) past -> tw < w_at w -> Unsafe_done reg ex tg -> identity (it_slot i) = tg -> Full_get i ->
  (tw <= x_got (it_first i) -> tw <= x_sent (it_first i)) -> (forall z ez, In (z, ez) (chain i) -> Asked_by z) ->
  exists z ez g r, In (z, ez) (chain i) /\ Saw z ez /\ tw <= g <= t /\ req_target (x_ask ez) = s_uri (it_st i) /\ W g (x_ask ez) = Some r /\ it_body i = sh_body r.
Proof.
  intros Sr St (l & p & t0 & tm & c & -> & Lt & R & L & G) I Lw U Ti F Nf As. assert (Ip : In (Note tw (Took x ex) c1) p) by (apply in_app_or in I as [I|I]; [exfalso; specialize (Lt _ I); cbn in Lt; destruct G as (Lg & _); lia|exact I]).
  assert (Z : exists z ez, In (z, ez) (chain i) /\ tw <= x_sent ez) by (destruct (grant_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ Sr R G Ip U Ti) as [H|(y & ey & Iy & H)]; [exists (it_from i), (it_first i); split; [now left|auto]|exists y, ey; split; [now right|exact H]]).
  destruct Z as (z & ez & Iz & Lz). destruct (grant_content _ _ _ _ _ _ _ _ _ R (proj1 L) (strong_less _ _ St) G F _ _ Iz) as (Gt & Ur & g' & r & (Sz & _ & Lg & Lo & E) & Bo). specialize (Lo (As _ _ Iz)). exists z, ez, g', r. split; [exact Iz|]. split; [exact Sz|]. split; [lia|]. auto.
Qed.
End Grant.

(** The bound.  [l]: all that the cache has of a resource, and nothing of it
    was asked for since the write was answered.  If these can be true of a
    resource that never changes, they are also true of one that changed with
    the write, and the content is not what it has since.  So these exchanges
    alone do not rule out that the content changed.  What else a cache may
    trust, and exchanges that do not go with one fixed content, are not in
    this. *)
Definition changed_at (tw : nat) (r : shown) : world := fun t _ => Some (if t <? tw then r else Show (mkRep true None None false) (Byte.x00 :: sh_body r)).
Theorem no_evidence {X} year (l : list (X * exch)) w ew tw r : x_got ew = tw -> x_sent ew <= tw -> status (x_ans ew) <> 304 -> req_method (x_ask ew) <> s_GET ->
  (forall z ez, In (z, ez) l -> x_sent ez < tw /\ x_sent ez <= x_got ez /\ True_at (fun _ _ => Some r) year (x_sent ez) (x_ask ez) (x_ans ez)) ->
  exists Wo Made, True_made Wo year Made /\ Plain_world Wo /\ Strong_world Wo /\ (forall z ez, In (z, ez) ((w, ew) :: l) -> Owned Made (fun _ => True) z ez) /\
    forall g q, tw <= g -> exists r', Wo g q = Some r' /\ sh_body r' <> sh_body r.
Proof.
  intros Gw Sw Nw Mw H. exists (changed_at tw r), (fun q g a => (q = x_ask ew /\ g = tw /\ a = x_ans ew) \/ exists z ez, In (z, ez) l /\ q = x_ask ez /\ g = x_sent ez /\ a = x_ans ez). split; [|split; [|split; [|split]]].
  - intros q g a [(-> & -> & ->)|(z & ez & I & -> & -> & ->)]; [split; [intros _ M; destruct (Mw M)|intros S; destruct (Nw S)]|]. destruct (H _ _ I) as (L & _ & T1 & T2). apply Nat.ltb_lt in L. unfold True_at, changed_at. rewrite L. auto.
  - intros t q q' _. reflexivity.
  - intros t t' q q' r1 r2 e _ [= <-] [= <-]. unfold tag_is. destruct (t <? tw), (t' <? tw); cbn; intros A B _; try reflexivity; try discriminate A; discriminate B.
  - intros z ez [I|I]; [injection I as <- <-; exists tw; split; [auto|]; split; [lia|auto]|]. destruct (H _ _ I) as (L & L' & _). exists (x_sent ez). split; [right; exists z, ez; auto|]. split; [exact L'|auto].
  - intros g q L. eexists. split; [reflexivity|]. apply Nat.ltb_ge in L. rewrite L. cbn. intros E. apply (f_equal (@List.length _)) in E. cbn in E. lia.
Qed.
