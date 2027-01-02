(** * SK-Q7-E4-A (file SKLife): what was put down stays good for use, whatever
      becomes of the connection after (T158, T159)

    [SKHistLink.all_at_once] asks that every connection is [SKTurn.Backed] to
    the end of its execution.  A connection that is lost, closed or reset may
    go on, and an end may break its part after.  Here each execution is cut in
    two: [f c], up to the last exchange that the cache put down of it, and
    [u c], all that comes after.

    - [put_later]: what is put down in [f c] is put down in [f c ++ u c].  It
      needs nothing of [u c];
    - [life_at_once]: [all_at_once] for the whole execution, with [Backed]
      asked of [f c] alone, and what is asked of the origin too; of [u c] it
      is asked only that the execution is one.  The answer may be given at any
      later time.  So the end of a connection takes nothing from what was had
      of it; and what is had of it after [f c] is not covered;
    - [used_twice]: how a record stops being [Backed] after: an octet that was
      used for one request is used for another;
    - [late_front]: HTTP/3, octets that come after the server's reset
      ([SKStop3.LRun]): what the client puts down at a moment there is put
      down at a moment of [SKStop3.early], with a clock that gives it the same
      times; [late_taken]: and it uses the same octets.  So [life_at_once]
      has these executions too, by [early].

    Still to be had, as in [SKHistLink]: what the origin says is true
    ([True_begun], [Strong_res], and the dates).  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec FSInterp FSUse HFServerConn HFClientConn HFXInst HFXOctets QARead QABound TRHop TRRelay TRTalk TRLink FSJoin FS23Nine SKReuse SKReuseSD SKCacheRun SKCacheLink SKCacheGrant SKPart SKPartRun SKPartLink SKPartDate SKCut SKCutLink SKTurn SKHistRun SKHistLink.
From FvHttp Require HFCacheValidate HFContext HFCacheRange HFCachePolicyUse HFCacheRangeInvalidation FSH3Msg FSH3Push HFXH3End HFXH3Free HFH3Control FSJoinGap TRUnits3 FSH3PushConf HFXBackH3 HFXH3Free SKStop3 HFQpackDecode.
Import ListNotations.
Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Section Life.
Variables (cc : ccfg) (sc : scfg).
Variable pl : FSH3Msg.policy.
Local Abbreviation r := (std sc).
Local Abbreviation E := (sided r cc sc).
Variable Co : Type.
Variable ver : Co -> version.
Variable scheme : Co -> bytes.
(** Up to the last that was put down, and after. *)
Variables (f u : forall c, list (g_ev (E (ver c)))).
Definition whole_ (c : Co) : list (g_ev (E (ver c))) := f c ++ u c.
Variable clk : Co -> nat -> nat.
Variable par : Co -> nat -> nat -> Prop.
Local Abbreviation R_ := (fun (x : Co * nat) (e : bool) => reads_at r cc sc pl (scheme (fst x)) (ver (fst x)) e).
Lemma in_whole c a b : f c = a ++ b -> whole_ c = a ++ b ++ u c.
Proof. intros Q. unfold whole_. rewrite Q. symmetry. apply app_assoc. Qed.
Theorem put_later x ex e : Put_ cc sc pl Co ver scheme f clk par x ex e -> Put_ cc sc pl Co ver scheme whole_ clk par x ex e.
Proof. intros (a & b & Q & H). exists a, (b ++ u (fst x)). split; [exact (in_whole _ _ _ Q)|exact H]. Qed.
Theorem seen_later x ex e : Seen_at r cc sc pl Co ver scheme f clk par x ex e -> Seen_at r cc sc pl Co ver scheme whole_ clk par x ex e.
Proof. intros (a & b & Q & H). exists a, (b ++ u (fst x)). split; [exact (in_whole _ _ _ Q)|exact H]. Qed.
Hypothesis Runs : Runs_ r cc sc Co ver whole_.
Lemma runs_front : Runs_ r cc sc Co ver f.
Proof. intros c. destruct (Runs c) as [Ru Go]. pose proof (lawful23s_of r cc sc (solid_std sc) (ver c)) as La. split; [exact (g_front _ La _ _ Ru)|exact (g_good_front _ La _ _ Go)]. Qed.
Hypothesis Backs : forall c, Backed cc sc (ver c) (f c).
(** What is seen up to then was made for its request, and stays so. *)
Theorem life_put x ex e : Seen_at r cc sc pl Co ver scheme f clk par x ex e -> Put_ cc sc pl Co ver scheme whole_ clk par x ex e.
Proof. intros S. apply put_later. exact (proj1 (seen_put cc sc pl Co ver scheme f clk par runs_front Backs x ex e) S). Qed.
Variable W : world.
Variable year : nat.
Variable sec : nat -> nat.
Lemma begun_later q g a e : Begun_at r cc sc pl Co ver scheme f clk q g a e -> Begun_at r cc sc pl Co ver scheme whole_ clk q g a e.
Proof. intros (c & a1 & b & Q & G). exists c, a1, (b ++ u c). split; [exact (in_whole _ _ _ Q)|exact G]. Qed.
(** What holds of the whole execution holds up to then. *)
Lemma honest_front : True_begun r cc sc pl Co ver scheme whole_ clk W year -> True_begun r cc sc pl Co ver scheme f clk W year.
Proof. intros H q t a e B. exact (H _ _ _ _ (begun_later _ _ _ _ B)). Qed.
Hypothesis Ticks : Clocks Co clk.
Hypothesis Honest : True_begun r cc sc pl Co ver scheme f clk W year.
Lemma prompted_front : Prompted_ r cc sc pl Co ver scheme whole_ par -> Prompted_ r cc sc pl Co ver scheme f par.
Proof. intros P c e a b k n t0 Q. exact (P c e a (b ++ u c) k n t0 (in_whole _ _ _ Q)). Qed.
Variable Window : Co * nat -> nat -> Prop.
Variable rl : HFCacheValidate.rules.
Variable sure : list field -> bool.
Variable reg : HFCacheRangeInvalidation.registry.
Variable strict : bool.
Variable cap : HFCacheRange.capability.
Variable Sel : request -> request -> Prop.
Hypothesis Strong_ : Strong_res W.
Hypothesis Dated_ : Dated_world W sec Sel.
Lemma dates_front : Told_dates cc sc pl Co ver scheme whole_ clk W year sec rl sure -> Told_dates cc sc pl Co ver scheme f clk W year sec rl sure.
Proof. intros H q t a (T & a' & e & B & Rc). apply (H q t a). split; [exact T|]. exists a', e. split; [exact (begun_later _ _ _ _ B)|exact Rc]. Qed.
Hypothesis Dates_ : Told_dates cc sc pl Co ver scheme f clk W year sec rl sure.
Hypothesis Same_uri : forall a b, HFCacheValidate.same_target rl a b -> a = b.
(** The cache puts down what it sees in [f]; it answers when it will. *)
Local Abbreviation Run := (hrun (Seen_at r cc sc pl Co ver scheme f clk par) rl sure reg strict cap Sel).
Local Abbreviation Grant := (HGrant Window rl sure strict Sel).
Theorem life_at_once By past t0 t c w obs G out g : Counts cc sc pl Co ver scheme f par By -> Ranged_world W -> Run past t0 c -> t0 <= t -> Grant past t c w obs G out g -> Body_get G ->
  PGrant Window rl strict past t c w obs G out g /\
  exists b, (forall z ez, In (z, ez) (exchanges G) -> target_of (x_ask ez) = Some (g_id G) /\ (exists m, Had W By b z ez m) /\
      exists e a a', whole_ (fst z) = a ++ a' /\ (exists a1, f (fst z) = a ++ a1) /\ Ans (R_ z e) a (snd z) (req_method (x_ask ez)) (x_ans ez) /\ clk (fst z) (len a) <= x_got ez <= t /\
        forall s p, Octs (R_ z e) a (snd z) s p -> exists k v, Oct (R_ z e) a s p k /\ Mk (R_ z e) a k (snd z) v) /\
    (forall d, Whole_by G d -> d = b) /\ (forall i v, HFCacheRange.has_byte (pool_of G) i v -> nth_error b i = Some v) /\
    (forall z, In z (bits G) -> b_end z = true -> exists a a', whole_ (fst (b_from z)) = a ++ a' /\ Ended_ r cc sc (ver (fst (b_from z))) a (snd (b_from z)) /\ clk (fst (b_from z)) (len a) <= x_got (b_ex z) <= t) /\
    (g = On_fill \/ g = On_check -> exists z ez m, In (z, ez) (exchanges G) /\ m <= t /\ (w_at w <= x_sent ez -> By z -> w_at w <= m) /\ exists s, W m (w_ask w) = Some s /\ sh_body s = b) /\
    forall tw, Written Co reg strict past G tw -> (forall z ez, In (z, ez) (exchanges G) -> By z) -> exists z ez m s, In (z, ez) (exchanges G) /\ tw <= m <= t /\ W m (x_ask ez) = Some s /\ sh_body s = b.
Proof.
  intros Cb Rw Past Later Gr Bg. destruct (all_at_once cc sc pl Co ver scheme f clk par W year sec runs_front Backs Ticks Honest Window rl sure reg strict cap Sel Strong_ Dated_ Dates_ Same_uri By past t0 t c w obs G out g Cb Rw Past Later Gr Bg) as (A & b & H1 & H2 & H3 & H4 & H5 & H6).
  split; [exact A|]. exists b. split; [|split; [exact H2|split; [exact H3|split; [|split; [exact H5|exact H6]]]]].
  - intros z ez I. destruct (H1 _ _ I) as (T & H & e & a & a' & Q & K). split; [exact T|]. split; [exact H|]. exists e, a, (a' ++ u (fst z)). split; [exact (in_whole _ _ _ Q)|]. split; [eauto|exact K].
  - intros z I Ez. destruct (H4 _ I Ez) as (a & a' & Q & K). exists a, (a' ++ u (fst (b_from z))). split; [exact (in_whole _ _ _ Q)|exact K].
Qed.
End Life.

(** An octet that is used for two requests: then the record is not one that may
    be relied on.  What was put down before is as it was. *)
Theorem used_twice (g : engine) (R : reads g) t e e' n n' s p : Right_reads g R -> Lawful g -> g_run g t -> g_good g t -> In e t -> Use R e s p n -> In e' t -> Use R e' s p n' -> n <> n' -> ~ ~ Desync_on (g_side g t).
Proof.
  intros RR La Ru Go I U I' U' N Sa. assert (M : forall x j, In x t -> Use R x s p j -> exists k t0, Oct R t s p k /\ Mk R t k j t0).
  { intros x j J V. assert (T : s_takes (g_side g t) s p j) by (apply (rr_use _ _ RR); eauto). pose proof (rightly _ _ _ _ (g_fair _ La _ Ru Go) Sa T) as Mf. apply (rr_made _ _ RR _ _ _ _ Ru) in Mf as (k & t0 & O & K & _). eauto. }
  destruct (M _ _ I U) as (k & t0 & O & K), (M _ _ I' U') as (k' & t1 & O' & K'). rewrite (rr_one _ _ RR _ _ _ _ _ O' O) in K'. apply N. exact (proj1 (rr_same _ _ RR _ _ _ _ _ _ K K')).
Qed.

(** ** HTTP/3, octets that come late *)
Section Late.
Import HFXH3End HFXH3Free HFH3Control FSH3Push SKStop3 HFQpackDecode.
Variables (rr : rule) (cc : ccfg) (sc : scfg).
Variable pl : FSH3Msg.policy.
Variable scheme : bytes.
Lemma sayings_solid w i c : HFXH3Free.sayings w i (xs (solid c)) = HFXH3Free.sayings w i (xs c).
Proof. induction c as [|e c IH]; [reflexivity|]. change (e :: c) with ([e] ++ c). rewrite solid_app, !xs_app, !FSH3Msg.sayings_app, IH. f_equal. destruct e as [x| |]; try reflexivity. destruct x; reflexivity. Qed.
Section Alike_.
Variables c c' : list cev.
Hypothesis S : solid c = solid c'.
Lemma like_heard w i : heard w i (xs c) = heard w i (xs c'). Proof. now rewrite <- heard_solid, S, heard_solid. Qed.
Lemma like_opened j : FSJoinGap.Opened j c -> FSJoinGap.Opened j c'. Proof. unfold FSJoinGap.Opened. now rewrite <- (said_solid _ _ c), S, said_solid. Qed.
Lemma like_asked x q : asked3 pl c x q -> asked3 pl c' x q.
Proof.
  intros (m & fs & d & M & Q & H). exists m, fs, d. split; [exact M|]. split; [exact Q|]. destruct x as [i|p].
  - unfold FSH3Msg.events in *. rewrite <- sayings_solid, S, sayings_solid in H. exact H.
  - destruct H as [D (a & b & s & fs0 & j & txt & blk & E & N)]. split; [exact D|]. assert (I : In (XDec AtClient (Deliver s fs fs0) j) (xs c')).
    { apply in_xs. assert (I : In (CX (XDec AtClient (Deliver s fs fs0) j)) c) by (apply in_xs; rewrite E; apply in_elt). assert (J : In (CX (XDec AtClient (Deliver s fs fs0) j)) (solid c)) by (apply filter_In; now split). rewrite S in J. apply filter_In in J. tauto. }
    apply in_split in I as (a' & b' & E'). exists a', b', s, fs0, j, txt, blk. split; [exact E'|]. now rewrite <- like_heard.
Qed.
End Alike_.
Lemma early_solid t : solid (conn (early t)) = solid (conn (bare t)). Proof. exact (proj1 (early_same t)). Qed.
(** The client has sent the request of [ex], has read [x_ans ex], all of it or
    the beginning, by the end of [a], and puts it down then. *)
Definition Put_late (clk : nat -> nat) (a : list tev) (n : nat) (ex : exch) (e : bool) : Prop := req3 pl (bare a) n (x_ask ex) /\ (if e then ans3_end pl else cut3) (bare a) n (req_method (x_ask ex)) (x_ans ex) /\ (exists i p, octs3 (bare a) n i p) /\
  (forall a1 a2 j, a = a1 ++ a2 -> n = code (TReq j) -> FSJoinGap.Opened j (conn (bare a1)) -> x_sent ex <= clk (len a1)) /\ clk (len a) <= x_got ex.
Theorem late_front clk t a b n ex e : t = a ++ b -> Clock clk -> Put_late clk a n ex e ->
  let clk' := fun j => clk (upto t j) in Clock clk' /\ (exists b', early t = early a ++ b') /\ Log_front _ (reads_at rr cc sc pl scheme Http3 e) clk' (early a) n ex.
Proof.
  intros -> Ck (Rq & An & (i & p & O) & T1 & T2) clk'. split; [intros x y L; apply Ck, upto_mono, L|]. split; [exists (early b); apply early_app|]. split; [|split; [|split; [|split]]].
  - assert (X : req3 pl (early a) n (x_ask ex)); [|destruct e; exact X]. destruct Rq as (x & E & A). exists x. split; [exact E|]. exact (like_asked _ _ (eq_sym (early_solid a)) _ _ A).
  - destruct e; [exact (proj2 (early_whole _ _ _ _ _) An)|exact (proj2 (early_cut _ _ _ _) An)].
  - assert (X : octs3 (early a) n i p); [|exists i, p; destruct e; exact X]. exact (proj2 (early_octs _ _ _ _) O).
  - intros e1 e2 Ea Bg. assert (Bg' : exists j, n = code (TReq j) /\ FSJoinGap.Opened j (conn e1)) by (destruct e; exact Bg). destruct Bg' as (j & En & Op). unfold clk'. assert (Le : upto (a ++ b) (len e1) <= len a).
    { etransitivity; [|exact (upto_front a b)]. apply upto_mono. rewrite Ea, length_app. lia. }
    destruct (upto_back (a ++ b) e1 (e2 ++ early b)) as (z & Z); [now rewrite early_app, Ea, <- app_assoc|]. set (m := upto (a ++ b) (len e1)) in *.
    assert (Ef : firstn m (a ++ b) = firstn m a) by (rewrite firstn_app; replace (m - len a) with 0 by lia; rewrite firstn_O; apply app_nil_r). change (early (firstn m (a ++ b)) = e1 ++ z) in Z. rewrite Ef in Z. assert (Lm : len (firstn m a) = m) by (rewrite length_firstn; lia). rewrite <- Lm at 1.
    apply (T1 (firstn m a) (skipn m a) j (eq_sym (firstn_skipn m a)) En). apply (like_opened _ _ (early_solid (firstn m a))). rewrite Z, conn_app. now apply FSJoinGap.opened_stays.
  - etransitivity; [|exact T2]. apply Ck. exact (upto_front a b).
Qed.
Theorem late_taken t i p n : In (QTake i p n) (early t) <-> In (QTake i p n) (bare t).
Proof.
  assert (K : forall l, In (QTake i p n) (filter moves_ l) <-> In (QTake i p n) l) by (intros l; rewrite filter_In; cbn; tauto). now rewrite <- K, early_all, K.
Qed.
End Late.
