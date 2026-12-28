(** * HF-X-I, HFX03 to HFX06 (file HFXInst): the messages of an execution,
      each one itself

    What an execution ([HFXRun.XRun]) did to each request and to each
    response, read off its events:

    - [begun]: the requests the client began, with their texts and places;
      [takes]: what the server made of its input, with the octets it took;
    - [gens]: the responses the server generated, each once, with its
      group, its place in the group, its text and where the text is;
      [reads_in]: the responses the client read, with the request it
      recorded each under and the octets it took.

    What was generated and what was read are two lists, and nothing here
    says that they agree: that is a theorem where it holds, and there are
    executions where it does not ([HXRead.cross_apart]).

    - [begun_sent], [takes_log], [reads_got], [gens_layout]: the four lists
      are the states' own fields;
    - [prefix_events]: what has happened stays.  [gens_kept]: a response
      keeps its number and its place whatever comes after, also when it
      was generated before the content was in and its group is answered
      later ([early_kept], [answer_new]: HFX05);
    - a request may stop anywhere: [halted_takes], [dropped_not_taken],
      [closed_unsent]; [early_no_entry]: a response may be there
      before the server has taken the request;
    - what belongs to the connection and to no request: [idled_alone],
      [idled_group]; what is left over at the end: [halted_rest],
      [over_rest] (HFX06). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Response RRole H1Ser RSer Server HFContext HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun.
Import ListNotations.

Set Default Goal Selector "!".

(** ** The records *)
Record qinst := mkQinst { qi_num : nat; qi_req : request; qi_text : bytes; qi_at : nat }.
Record taking := mkTaking { tk_num : nat; tk_entry : entry; tk_from : nat; tk_to : nat }.
Record reading := mkReading { rd_owner : nat; rd_rsp : response; rd_from : nat; rd_to : nat; rd_final : bool }.

Definition ev_begun (e : xev) : list qinst := match e with XcStart i q u a => [mkQinst i q u a] | _ => [] end.
Definition ev_takes (e : xev) : list taking := match e with XsTake i en a z _ _ => [mkTaking i en a z] | _ => [] end.
Definition ev_gens (e : xev) : list rinst := match e with XsAnswer _ gs _ => gs | XsSwitch _ gs => gs | XsEarly g _ => [g] | _ => [] end.
Definition ev_reads (e : xev) : list reading := match e with XcRead i r a z fin _ => [mkReading i r a z fin] | _ => [] end.
Definition begun := flat_map ev_begun.
Definition takes := flat_map ev_takes.
Definition gens := flat_map ev_gens.
Definition reads_in := flat_map ev_reads.

(** ** What has happened stays (HFX07)

    Whatever is read off the events one by one: a longer execution only
    adds to it. *)
Theorem prefix_events {A : Type} (f : xev -> list A) t t' : flat_map f (t ++ t') = flat_map f t ++ flat_map f t'.
Proof. apply flat_map_app. Qed.
Corollary prefix_kept {A : Type} (f : xev -> list A) t t' n x : nth_error (flat_map f t) n = Some x -> nth_error (flat_map f (t ++ t')) n = Some x.
Proof. intros N. rewrite prefix_events, nth_error_app1; [exact N|]. apply nth_error_Some. congruence. Qed.
Lemma flat_snoc {A : Type} (f : xev -> list A) t e : flat_map f (t ++ [e]) = flat_map f t ++ f e.
Proof. rewrite prefix_events. cbn. rewrite app_nil_r. reflexivity. Qed.

Lemma nth_snoc {A : Type} (l : list A) x n y : nth_error (l ++ [x]) n = Some y -> nth_error l n = Some y \/ (n = length l /\ y = x).
Proof.
  intros N. destruct (Nat.lt_ge_cases n (length l)) as [L|L]; [rewrite nth_error_app1 in N by exact L; auto|].
  rewrite nth_error_app2 in N by exact L. destruct (n - length l) as [|j] eqn:E; [injection N as <-; right; split; [lia|reflexivity]|].
  destruct j; discriminate N.
Qed.

(** ** Requests at the client *)
Fixpoint qinsts (i a : nat) (qs : list request) (us : list bytes) : list qinst :=
  match qs, us with q :: qs', u :: us' => mkQinst i q u a :: qinsts (S i) (a + length u) qs' us' | _, _ => [] end.
Lemma qinsts_snoc i a qs us q u : length qs = length us ->
  qinsts i a (qs ++ [q]) (us ++ [u]) = qinsts i a qs us ++ [mkQinst (i + length qs) q u (a + length (concat us))].
Proof.
  revert i a us. induction qs as [|q0 qs IH]; intros i a [|u0 us] L; try discriminate L; cbn [app qinsts length concat].
  - rewrite !Nat.add_0_r. reflexivity.
  - rewrite IH by (cbn in L; lia). rewrite length_app. cbn [app]. do 4 f_equal; lia.
Qed.

Theorem begun_sent c d t k s : XRun c d t (k, s) -> exists us, length (c_sent k) = length us /\
  begun t = qinsts 0 0 (c_sent k) us /\ concat us = c_out k ++ c_left k /\ Forall2 (fun q u => exists cl, ReqOctets strict u q cl) (c_sent k) us.
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH (_ & Eb' & Fa)]; intros k s Eb.
  - injection Eb as <- <-. exists []. repeat split; constructor.
  - subst b. unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as <- <-. destruct (IH _ _ eq_refl) as (us & L & E & Ec & F).
    unfold begun in *. rewrite flat_snoc, E.
    destruct e; cbn [ev_begun kapply with_mode c_sent c_out c_left xfacts fst snd] in *; rewrite ?app_nil_r; try (exists us; auto; fail).
    + destruct Fa as (-> & -> & Lf & cl & U). rewrite Lf, app_nil_r in Ec. exists (us ++ [u]).
      split; [rewrite !length_app, L; reflexivity|]. split; [rewrite (qinsts_snoc _ _ _ _ _ _ L), Ec; reflexivity|].
      split; [rewrite concat_app, Ec; cbn; rewrite app_nil_r; reflexivity|]. apply Forall2_app; [exact F|]. constructor; [eauto|constructor].
    + destruct Fa as (u & Lf). exists us. rewrite Lf, skipn_cut by reflexivity. rewrite <- app_assoc, <- Lf. auto.
Qed.

(** ** What the server made of its input *)
Theorem takes_log c d t k s : XRun c d t (k, s) -> map tk_entry (takes t) = s_log s /\
  (forall n x, nth_error (takes t) n = Some x -> tk_num x = n /\ tk_from x <= tk_to x <= length (s_all s)).
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH (_ & Eb' & Fa)]; intros k s Eb.
  - injection Eb as <- <-. split; [reflexivity|]. intros n x N. destruct n; discriminate N.
  - subst b. unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as <- <-. destruct (IH _ _ eq_refl) as (E & P).
    assert (Al : length (s_all s0) <= length (s_all (sapply e s0))) by (destruct e; cbn [sapply s_all]; rewrite ?length_app; lia).
    assert (P' : forall n x, nth_error (takes t) n = Some x -> tk_num x = n /\ tk_from x <= tk_to x <= length (s_all (sapply e s0))).
    { intros n x N. destruct (P n x N). split; [assumption|lia]. }
    unfold takes in *. rewrite flat_snoc, map_app, E.
    destruct e; cbn [ev_takes sapply s_log map xfacts fst snd] in *; rewrite ?app_nil_r; try (split; [reflexivity|exact P']).
    destruct Fa as (-> & Ea & Le). split; [reflexivity|]. intros n x N. apply nth_snoc in N as [N|[-> ->]]; [exact (P' n x N)|].
    cbn [tk_num tk_from tk_to s_all]. split; [rewrite <- E, length_map; reflexivity|cbn [fst snd] in Le; lia].
Qed.
Corollary takes_nth c d t k s i a : XRun c d t (k, s) -> nth_error (s_log s) i = Some a ->
  exists x, nth_error (takes t) i = Some x /\ tk_num x = i /\ tk_entry x = a.
Proof.
  intros R N. destruct (takes_log _ _ _ _ _ R) as (E & P). rewrite <- E, nth_error_map in N. destruct (nth_error (takes t) i) as [x|] eqn:X; [|discriminate N].
  injection N as <-. exists x. destruct (P _ _ X). auto.
Qed.

(** ** What the client read *)
Theorem reads_got c d t k s : XRun c d t (k, s) -> map (fun x => (rd_owner x, rd_rsp x)) (reads_in t) = c_got k /\
  (forall x, In x (reads_in t) -> rd_from x < rd_to x <= length (c_all k)).
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH (_ & Eb' & Fa)]; intros k s Eb.
  - injection Eb as <- <-. split; [reflexivity|]. intros x [].
  - subst b. unfold xapply in Eb. cbn [fst snd] in Eb. injection Eb as <- <-. destruct (IH _ _ eq_refl) as (E & P).
    assert (Al : length (c_all k0) <= length (c_all (kapply e k0))) by (destruct e; cbn [kapply with_mode c_all]; rewrite ?length_app; lia).
    assert (P' : forall x, In x (reads_in t) -> rd_from x < rd_to x <= length (c_all (kapply e k0))).
    { intros x N. pose proof (P x N). lia. }
    unfold reads_in in *. rewrite flat_snoc, map_app, E.
    destruct e; cbn [ev_reads kapply with_mode c_got map xfacts fst snd] in *; rewrite ?app_nil_r; try (split; [reflexivity|exact P']).
    destruct Fa as (_ & _ & Le & _). split; [reflexivity|]. intros x N. apply in_app_or in N as [N|[<-|[]]]; [exact (P' x N)|]. cbn [rd_from rd_to c_all fst] in *. exact Le.
Qed.

(** ** Responses at the server (HFX04)

    The groups [gs] laid out one after another, their texts [Ts]. *)
Fixpoint glay (i a : nat) (gs : list (list response)) (Ts : list (list bytes)) : list rinst :=
  match gs, Ts with ws :: gs', us :: Ts' => insts i 0 a ws us ++ glay (S i) (a + length (concat us)) gs' Ts' | _, _ => [] end.
Lemma glay_app i a gs Ts gs' Ts' : length gs = length Ts ->
  glay i a (gs ++ gs') (Ts ++ Ts') = glay i a gs Ts ++ glay (i + length gs) (a + length (concat (concat Ts))) gs' Ts'.
Proof.
  revert i a Ts. induction gs as [|ws gs IH]; intros i a [|us Ts] L; try discriminate L; cbn [app glay length concat].
  - rewrite !Nat.add_0_r. reflexivity.
  - rewrite IH by (cbn in L; lia). rewrite <- app_assoc, concat_app, length_app. do 2 f_equal. f_equal; lia.
Qed.
Lemma glay_snoc i a gs Ts ws us : length gs = length Ts ->
  glay i a (gs ++ [ws]) (Ts ++ [us]) = glay i a gs Ts ++ insts (i + length gs) 0 (a + length (concat (concat Ts))) ws us.
Proof. intros L. rewrite glay_app by exact L. cbn [glay]. rewrite app_nil_r. reflexivity. Qed.

Lemma cut_app m l l' us us' : Forall2 (fun r u => exists k, RspOctets rstrict m u r k) l us -> Cut m l' us' -> Cut m (l ++ l') (us ++ us').
Proof. induction 1 as [|r u l us (k & U) _ IH]; intros C; [exact C|exact (Cut_cons _ _ _ _ _ _ U (IH C))]. Qed.
Lemma prewell_texts m l : PreWell m l -> Forall2 (fun r u => exists k, RspOctets rstrict m u r k) (map fst l) (map snd l).
Proof. induction 1 as [|l r u k0 _ IH _ U _ _|l r u k0 _ IH _ U _ _]; [constructor|..]; rewrite !map_app; apply Forall2_app; try exact IH; constructor; eauto. Qed.
Lemma cut_all m l us : Forall2 (fun r u => exists k, RspOctets rstrict m u r k) l us -> Cut m l us.
Proof. intros F. rewrite <- (app_nil_r l), <- (app_nil_r us). exact (cut_app _ _ _ _ _ F (Cut_nil _)). Qed.

(** An entry answered in part before it was made is a request, with the
    method those responses were written for. *)
Lemma pre_method c d k s a : JRun c d jfresh (k, s) -> s_pre s <> [] -> nth_error (s_log s) (s_done s) = Some a -> PreWell (amethod a) (s_pre s).
Proof.
  intros R Np N. pose proof (jrun_prefrom _ _ _ R Np) as ((q & Nq & W) & T & _). cbn [fst snd] in *. destruct (T _ N) as (q' & ->).
  destruct (conn_requests _ _ _ _ _ _ R N) as (q0 & Nq0 & X & _). rewrite Nq in Nq0. injection Nq0 as <-. cbn [amethod]. rewrite <- (proj1 X). exact W.
Qed.

Definition GenInv (s : sconn) (l : list rinst) (Ts : list (list bytes)) : Prop :=
  length (s_said s) = s_done s /\ length (s_said s) = length Ts /\
  l = glay 0 0 (s_said s) Ts ++ insts (s_done s) 0 (length (concat (concat Ts))) (map fst (s_pre s)) (map snd (s_pre s)) /\
  concat (concat Ts) ++ pre_text (s_pre s) = s_out s ++ s_left s /\
  (forall j ws us, nth_error (s_said s) j = Some ws -> nth_error Ts j = Some us -> exists a, nth_error (s_log s) j = Some a /\ Cut (amethod a) ws us).

Lemma geninv_same s s' l Ts : GenInv s l Ts -> s_said s' = s_said s -> s_done s' = s_done s -> s_pre s' = s_pre s -> s_out s' ++ s_left s' = s_out s ++ s_left s ->
  Grows (s_log s) (s_log s') -> GenInv s' l Ts.
Proof.
  intros (A & B & C & D & E) Es Ed Ep Eo G. unfold GenInv. rewrite Es, Ed, Ep, Eo. split; [exact A|]. split; [exact B|]. split; [exact C|]. split; [exact D|].
  intros j ws us N1 N2. destruct (E _ _ _ N1 N2) as (a & Na & Ca). exists a. split; [exact (grows_nth _ _ _ _ G Na)|exact Ca].
Qed.
Lemma geninv_answer c d k s i gs l Ts : JRun c d jfresh (k, s) -> GenInv s l Ts -> Answers s i gs ->
  forall m wm, GenInv (mkSconn (s_all s) (s_in s) (s_end s) (s_log s) m (s_due s) (S (s_done s)) (s_said s ++ [map fst (s_pre s) ++ news gs]) (s_out s) (text_of gs) wm []) (l ++ gs) (Ts ++ [map snd (s_pre s) ++ map ri_text gs]).
Proof.
  intros R (A & B & C & D & E) (Lf & -> & Eg & a & Na & Ca) m wm. rewrite Lf, app_nil_r in D.
  unfold GenInv. cbn [s_said s_done s_pre s_out s_left s_log map].
  assert (Lm : length (map fst (s_pre s)) = length (map snd (s_pre s))) by (rewrite !length_map; reflexivity).
  split; [rewrite length_app, A; cbn; lia|]. split; [rewrite !length_app, B; reflexivity|].
  split.
  { cbn [insts]. rewrite app_nil_r, (glay_snoc _ _ _ _ _ _ B), (insts_app _ _ _ _ _ _ _ Lm), C, <- app_assoc, A. do 2 f_equal.
    rewrite Eg at 1. cbn [Nat.add]. f_equal; [rewrite length_map; reflexivity|]. rewrite <- D, length_app. reflexivity. }
  split.
  { unfold text_of. rewrite <- D, !concat_app. cbn [concat pre_text map]. rewrite !app_nil_r, concat_app. unfold pre_text. rewrite <- !app_assoc. reflexivity. }
  intros j ws us N1 N2. apply nth_snoc in N1 as [N1|[Ej ->]].
  - assert (Lj : j < length Ts) by (rewrite <- B; apply nth_error_Some; congruence). rewrite nth_error_app1 in N2 by exact Lj. exact (E _ _ _ N1 N2).
  - subst j. rewrite nth_error_app2, B, Nat.sub_diag in N2 by lia. injection N2 as <-. rewrite A. exists a. split; [exact Na|].
    destruct (s_pre s) as [|x p] eqn:Ep; [exact Ca|]. apply cut_app; [|exact Ca]. apply prewell_texts. rewrite <- Ep. apply (pre_method _ _ _ _ _ R); [rewrite Ep; discriminate|exact Na].
Qed.

Lemma gens_inv c d t b : XRun c d t b -> exists Ts, GenInv (snd b) (gens t) Ts.
Proof.
  induction 1 as [|t [k s] e b R (Ts & IH) (_ & -> & Fa)].
  - exists []. repeat split. intros j ws us N. destruct j; discriminate N.
  - pose proof (xrun_jrun _ _ _ _ R) as J. unfold xapply. cbn [fst snd] in *. unfold gens in *. rewrite flat_snoc.
    destruct e; cbn [ev_gens sapply]; rewrite ?app_nil_r;
      try (exists Ts; apply (geninv_same s); cbn; auto using grows_refl, grows_snoc; fail).
    + eexists. exact (geninv_answer _ _ _ _ _ _ _ _ J IH Fa _ _).
    + eexists. exact (geninv_answer _ _ _ _ _ _ _ _ J IH Fa _ _).
    + destruct IH as (A & B & C & D & E). cbn [xfacts fst snd] in Fa. destruct Fa as (Lf & G1 & _ & G2 & G3 & _). rewrite Lf, app_nil_r in D.
      exists Ts. unfold GenInv. cbn [s_said s_done s_pre s_out s_left s_log]. split; [exact A|]. split; [exact B|].
      rewrite !map_app. cbn [map fst snd]. split.
      * rewrite insts_app by (rewrite !length_map; reflexivity). rewrite app_assoc, <- C. f_equal. cbn [insts]. rewrite length_map. fold (pre_text (s_pre s)).
        rewrite <- length_app, D, <- G1, <- G3, Nat.add_0_l, <- G2. destruct g; reflexivity.
      * split; [rewrite pre_text_snoc, app_assoc, D; reflexivity|exact E].
    + exists Ts. apply (geninv_same s); cbn; auto using grows_refl. destruct Fa as (u & Lf). cbn [snd] in Lf. rewrite Lf, skipn_cut, <- app_assoc by reflexivity. reflexivity.
Qed.

(** The responses generated so far are the groups the server's state has
    ([HFServerConn.vgroups]), in order, and their texts one after another
    are what it has written and still has to write.  On every execution. *)
Theorem gens_layout c d t k s : XRun c d t (k, s) -> exists Ts, length (vgroups s) = length Ts /\ gens t = glay 0 0 (vgroups s) Ts /\
  concat (concat Ts) = s_out s ++ s_left s /\
  (forall j ws us, nth_error (vgroups s) j = Some ws -> nth_error Ts j = Some us ->
     exists m, Cut m ws us /\ (forall a, nth_error (s_log s) j = Some a -> m = amethod a) /\
       (nth_error (s_log s) j = None -> exists q, nth_error (c_sent k) j = Some q /\ m = req_method q)).
Proof.
  intros R. pose proof (xrun_jrun _ _ _ _ R) as J. destruct (gens_inv _ _ _ _ R) as (Ts & A & B & C & D & E). cbn [snd] in *.
  assert (E' : forall j ws us, nth_error (s_said s) j = Some ws -> nth_error Ts j = Some us -> exists m, Cut m ws us /\ (forall a, nth_error (s_log s) j = Some a -> m = amethod a) /\
       (nth_error (s_log s) j = None -> exists q, nth_error (c_sent k) j = Some q /\ m = req_method q)).
  { intros j ws us N1 N2. destruct (E _ _ _ N1 N2) as (a & Na & Ca). exists (amethod a). split; [exact Ca|]. split; [intros a' Na'; congruence|intros X; congruence]. }
  unfold vgroups. destruct (s_pre s) as [|x p] eqn:Ep.
  - cbn [map insts pre_text concat] in C, D. rewrite app_nil_r in C, D. exists Ts. rewrite app_nil_r. auto.
  - rewrite <- Ep in *. exists (Ts ++ [map snd (s_pre s)]). split; [rewrite !length_app, B; reflexivity|].
    split; [rewrite (glay_snoc _ _ _ _ _ _ B), A; exact C|]. split; [rewrite !concat_app; cbn [concat]; rewrite !app_nil_r; exact D|].
    intros j ws us N1 N2. apply nth_snoc in N1 as [N1|[Ej ->]].
    + assert (Lj : j < length Ts) by (rewrite <- B; apply nth_error_Some; congruence). rewrite nth_error_app1 in N2 by exact Lj. exact (E' _ _ _ N1 N2).
    + subst j. rewrite nth_error_app2, B, Nat.sub_diag in N2 by lia. injection N2 as <-.
      assert (Np : s_pre s <> []) by (rewrite Ep; discriminate). rewrite A.
      destruct (jrun_prefrom _ _ _ J Np) as ((q & Nq & W) & _). cbn [fst snd] in Nq, W.
      destruct (nth_error (s_log s) (s_done s)) as [a|] eqn:Na.
      * exists (amethod a). split; [exact (cut_all _ _ _ (prewell_texts _ _ (pre_method _ _ _ _ _ J Np Na)))|]. split; [intros a' Na'; congruence|intros X; congruence].
      * exists (req_method q). split; [exact (cut_all _ _ _ (prewell_texts _ _ W))|]. split; [intros a' Na'; discriminate Na'|eauto].
Qed.

(** *** One response, one place *)
Lemma insts_group i o a ws us g : In g (insts i o a ws us) -> ri_group g = i.
Proof. revert o a us. induction ws as [|r ws IH]; intros o a [|u us] I0; try contradiction I0. destruct I0 as [<-|I0]; [reflexivity|exact (IH _ _ _ I0)]. Qed.
Lemma glay_group i a gs Ts g : In g (glay i a gs Ts) -> i <= ri_group g.
Proof.
  revert i a Ts. induction gs as [|ws gs IH]; intros i a [|us Ts] I0; try contradiction I0. cbn [glay] in I0. apply in_app_or in I0 as [I0|I0].
  - rewrite (insts_group _ _ _ _ _ _ I0). lia.
  - pose proof (IH _ _ _ I0). lia.
Qed.
Definition of_group (i : nat) (l : list rinst) : list rinst := filter (fun g => ri_group g =? i) l.
Lemma of_group_all i l : (forall g, In g l -> ri_group g = i) -> of_group i l = l.
Proof. induction l as [|g l IH]; intros H; [reflexivity|]. cbn. rewrite (H g (or_introl eq_refl)), Nat.eqb_refl. f_equal. apply IH. intros g' I0. exact (H g' (or_intror I0)). Qed.
Lemma of_group_none i l : (forall g, In g l -> ri_group g <> i) -> of_group i l = [].
Proof. induction l as [|g l IH]; intros H; [reflexivity|]. cbn. rewrite (proj2 (Nat.eqb_neq _ _) (H g (or_introl eq_refl))). apply IH. intros g' I0. exact (H g' (or_intror I0)). Qed.
Lemma of_group_app i l l' : of_group i (l ++ l') = of_group i l ++ of_group i l'.
Proof. apply filter_app. Qed.
Lemma glay_nth i a gs Ts j ws us : length gs = length Ts -> nth_error gs j = Some ws -> nth_error Ts j = Some us ->
  of_group (i + j) (glay i a gs Ts) = insts (i + j) 0 (a + length (concat (concat (firstn j Ts)))) ws us.
Proof.
  revert i a Ts j. induction gs as [|w0 gs IH]; intros i a [|u0 Ts] j L N1 N2; try discriminate L; [destruct j; discriminate N1|].
  cbn [glay]. rewrite of_group_app. destruct j as [|j]; cbn [nth_error firstn] in *.
  - injection N1 as ->. injection N2 as ->. cbn [concat length]. rewrite !Nat.add_0_r.
    rewrite of_group_all by (intros g I0; exact (insts_group _ _ _ _ _ _ I0)). rewrite of_group_none; [apply app_nil_r|].
    intros g I0. pose proof (glay_group _ _ _ _ _ I0). lia.
  - rewrite of_group_none by (intros g I0; rewrite (insts_group _ _ _ _ _ _ I0); lia). cbn [app].
    replace (i + S j) with (S i + j) by lia. assert (L' : length gs = length Ts) by (cbn in L; lia). rewrite (IH _ _ _ _ L' N1 N2). cbn [concat]. rewrite concat_app, length_app. f_equal. lia.
Qed.
Lemma insts_nth i o a ws us n g : nth_error (insts i o a ws us) n = Some g ->
  ri_group g = i /\ ri_ord g = o + n /\ nth_error ws n = Some (ri_rsp g) /\ nth_error us n = Some (ri_text g) /\ ri_at g = a + length (concat (firstn n us)).
Proof.
  revert o a us n. induction ws as [|r ws IH]; intros o a [|u us] n N; try (destruct n; discriminate N). destruct n as [|n]; cbn [insts nth_error firstn] in *.
  - injection N as <-. cbn. auto using Nat.add_0_r.
  - destruct (IH _ _ _ _ N) as (A & B & C & D & E). cbn [concat]. rewrite length_app. repeat split; auto; lia.
Qed.
Lemma insts_some i o a ws us n r : length ws = length us -> nth_error ws n = Some r -> exists g, nth_error (insts i o a ws us) n = Some g.
Proof.
  revert o a us n. induction ws as [|r0 ws IH]; intros o a [|u us] n L N; try discriminate L; [destruct n; discriminate N|].
  destruct n as [|n]; [cbn; eauto|]. assert (L' : length ws = length us) by (cbn in L; lia). exact (IH _ _ _ _ L' N).
Qed.
Lemma in_group l g : In g l -> In g (of_group (ri_group g) l).
Proof. intros I0. apply filter_In. split; [exact I0|apply Nat.eqb_refl]. Qed.

(** The [n]-th response of group [i] in the server's state is one
    generated instance, and an instance is found there. *)
Theorem gens_place c d t k s : XRun c d t (k, s) ->
  (forall g, In g (gens t) -> exists ws, nth_error (vgroups s) (ri_group g) = Some ws /\ nth_error ws (ri_ord g) = Some (ri_rsp g)) /\
  (forall i ws n r, nth_error (vgroups s) i = Some ws -> nth_error ws n = Some r ->
     exists g, nth_error (of_group i (gens t)) n = Some g /\ In g (gens t) /\ ri_group g = i /\ ri_ord g = n /\ ri_rsp g = r).
Proof.
  intros R. destruct (gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & Cs).
  assert (X : forall i ws, nth_error (vgroups s) i = Some ws -> exists us a, length ws = length us /\ of_group i (gens t) = insts i 0 a ws us).
  { intros i ws N. destruct (nth_error Ts i) as [us|] eqn:N2.
    - destruct (Cs _ _ _ N N2) as (m & C & _). exists us, (0 + length (concat (concat (firstn i Ts)))). split; [exact (cut_len _ _ _ C)|]. rewrite E. exact (glay_nth 0 0 _ _ _ _ _ L N N2).
    - apply nth_error_None in N2. assert (i < length (vgroups s)) by (apply nth_error_Some; congruence). lia. }
  split.
  - intros g I0. pose proof (in_group _ _ I0) as Ig.
    destruct (nth_error (vgroups s) (ri_group g)) as [ws|] eqn:N.
    + exists ws. split; [reflexivity|]. destruct (X _ _ N) as (us & a & _ & Eg). rewrite Eg in Ig. apply In_nth_error in Ig as (n & Ng).
      destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & O & Nr & _). rewrite O. exact Nr.
    + exfalso. apply nth_error_None in N. revert N I0. rewrite E. clear. intros N I0.
      assert (G : forall gs Ts i a, In g (glay i a gs Ts) -> ri_group g < i + length gs).
      { induction gs as [|ws gs IH]; intros [|us Ts'] i a I1; try contradiction I1. cbn [glay length] in *. apply in_app_or in I1 as [I1|I1].
        - rewrite (insts_group _ _ _ _ _ _ I1). lia.
        - pose proof (IH _ _ _ I1). lia. }
      pose proof (G _ _ _ _ I0). lia.
  - intros i ws n r N Nr. destruct (X _ _ N) as (us & a & Lw & Eg). destruct (insts_some i 0 a _ _ _ _ Lw Nr) as (g & Ng).
    destruct (insts_nth _ _ _ _ _ _ _ Ng) as (G & O & Nr' & _). exists g. rewrite Eg. split; [exact Ng|].
    split; [apply nth_error_In in Ng; rewrite <- Eg in Ng; apply filter_In in Ng; exact (proj1 Ng)|]. split; [exact G|]. split; [exact O|congruence].
Qed.
(** No two instances have the same place. *)
Theorem gens_one c d t k s g g' : XRun c d t (k, s) -> In g (gens t) -> In g' (gens t) -> ri_group g = ri_group g' -> ri_ord g = ri_ord g' -> g = g'.
Proof.
  intros R I1 I2 Eg Eo. destruct (proj1 (gens_place _ _ _ _ _ R) _ I1) as (ws & N & _). destruct (gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & _).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:N2; [|apply nth_error_None in N2; assert (ri_group g < length (vgroups s)) by (apply nth_error_Some; congruence); lia].
  pose proof (glay_nth 0 0 _ _ _ _ _ L N N2) as G. rewrite <- E in G. cbn [Nat.add] in G.
  pose proof (in_group _ _ I1) as J1. pose proof (in_group _ _ I2) as J2. rewrite <- Eg, G in J2. rewrite G in J1.
  apply In_nth_error in J1 as (n1 & J1). apply In_nth_error in J2 as (n2 & J2).
  destruct (insts_nth _ _ _ _ _ _ _ J1) as (_ & O1 & _). destruct (insts_nth _ _ _ _ _ _ _ J2) as (_ & O2 & _).
  assert (n1 = n2) by lia. subst n2. congruence.
Qed.

(** ** HFX05: a response keeps being the one it is *)
Theorem gens_kept c d t t' b n g : XRun c d (t ++ t') b -> nth_error (gens t) n = Some g ->
  nth_error (gens (t ++ t')) n = Some g /\ exists ws, nth_error (vgroups (snd b)) (ri_group g) = Some ws /\ nth_error ws (ri_ord g) = Some (ri_rsp g).
Proof.
  intros R N. pose proof (prefix_kept ev_gens t t' n g N) as N'. split; [exact N'|]. destruct b as [k s]. exact (proj1 (gens_place _ _ _ _ _ R) g (nth_error_In _ _ N')).
Qed.

(** A response generated before the content was in: at every later time it
    is the same instance, in its group, and no other instance has its
    place; so when the group is answered, or the connection ends, it has
    not been generated again. *)
Theorem early_kept c d t g cl t' k s : XRun c d (t ++ XsEarly g cl :: t') (k, s) ->
  nth_error (gens (t ++ XsEarly g cl :: t')) (length (gens t)) = Some g /\
  (exists ws, nth_error (vgroups s) (ri_group g) = Some ws /\ nth_error ws (ri_ord g) = Some (ri_rsp g)) /\
  (forall n g', nth_error (gens (t ++ XsEarly g cl :: t')) n = Some g' -> ri_group g' = ri_group g -> ri_ord g' = ri_ord g -> g' = g).
Proof.
  intros R. change (XsEarly g cl :: t') with ([XsEarly g cl] ++ t') in *. rewrite app_assoc in *.
  assert (N : nth_error (gens (t ++ [XsEarly g cl])) (length (gens t)) = Some g) by (unfold gens; rewrite flat_snoc, nth_error_app2, Nat.sub_diag by lia; reflexivity).
  destruct (gens_kept _ _ _ _ _ _ _ R N) as [N' P]. split; [exact N'|]. split; [exact P|]. intros n g' Ng E1 E2.
  exact (gens_one _ _ _ _ _ _ _ R (nth_error_In _ _ Ng) (nth_error_In _ _ N') E1 E2).
Qed.
(** The answer generates only what is new: the responses after those. *)
Theorem answer_new c d t i gs cl b : XRun c d (t ++ [XsAnswer i gs cl]) b -> exists k s, XRun c d t (k, s) /\ i = s_done s /\
  forall g, In g gs -> ri_group g = i /\ length (s_pre s) <= ri_ord g.
Proof.
  intros R. destruct (xrun_last _ _ _ _ _ R) as ((k & s) & R0 & (_ & _ & (_ & Ei & Eg & _))). exists k, s. split; [exact R0|]. split; [exact Ei|].
  cbn [snd] in *. intros g I0. rewrite Eg in I0. apply In_nth_error in I0 as (n & N). destruct (insts_nth _ _ _ _ _ _ _ N) as (G & O & _). split; [exact G|lia].
Qed.
(** At that moment the server has not taken the request. *)
Theorem early_no_entry c d t g cl b : XRun c d (t ++ [XsEarly g cl]) b -> forall x, In x (takes t) -> tk_num x < ri_group g.
Proof.
  intros R x I0. destruct (xrun_last _ _ _ _ _ R) as ((k & s) & R0 & (_ & _ & (_ & G & D & _))). destruct (takes_log _ _ _ _ _ R0) as (E & P).
  apply In_nth_error in I0 as (n & N). rewrite (proj1 (P _ _ N)), G. cbn [snd] in *. rewrite D, <- E, length_map. apply nth_error_Some. congruence.
Qed.

(** ** HFX03: a request need not get to its end *)

(** The request [i] is taken: its octets are consumed and the server is
    committed to it (one step in HF, [HFServerConn.W_take]).  A refusal
    also stands in the log at [i], but commits to nothing. *)
Definition Committed (t : list xev) (i : nat) : Prop := exists q a e, In (mkTaking i (Took q) a e) (takes t).
Definition octets_out (e : xev) : list byte := match e with XcWrite v => v | _ => [] end.
Definition SentWhole (t : list xev) (i : nat) : Prop := exists x, In x (begun t) /\ qi_num x = i /\ qi_at x + length (qi_text x) <= length (flat_map octets_out t).

Lemma out_events c d t k s : XRun c d t (k, s) -> c_out k = flat_map octets_out t.
Proof.
  intros R. remember (k, s) as b eqn:Eb. revert k s Eb. induction R as [|t [k0 s0] e b R IH (_ & Eb' & _)]; intros k s Eb.
  - injection Eb as <- <-. reflexivity.
  - subst b. injection Eb as <- <-. rewrite flat_snoc, <- (IH _ _ eq_refl). destruct e; cbn; rewrite ?app_nil_r; reflexivity.
Qed.

Theorem committed_begun c d t k s i : XRun c d t (k, s) -> Committed t i -> i < length (begun t).
Proof.
  intros R (q & a & e & I0). destruct (takes_log _ _ _ _ _ R) as (E & P). apply In_nth_error in I0 as (n & N). destruct (P _ _ N) as [En _]. cbn in En. subst n.
  assert (Nl : nth_error (s_log s) i = Some (Took q)) by (rewrite <- E, nth_error_map, N; reflexivity).
  destruct (begun_sent _ _ _ _ _ R) as (us & L & Eb & _). rewrite Eb.
  assert (X : forall qs us i a, length qs = length us -> length (qinsts i a qs us) = length qs).
  { induction qs as [|q0 qs IH]; intros [|u0 us0] i0 a0 L0; try discriminate L0; [reflexivity|]. cbn. f_equal. apply IH. cbn in L0. lia. }
  rewrite (X _ _ _ _ L). exact (conn_asked _ _ _ _ _ _ (xrun_jrun _ _ _ _ R) Nl eq_refl).
Qed.

Lemma jrun_srun c d b b' : JRun c d b b' -> SRun d (snd b) (snd b') /\ KRun c (fst b) (fst b').
Proof.
  induction 1 as [|b1 b2 _ [IH1 IH2] H]; [split; constructor|]. destruct H as [k k' s S1 _ _|k s s' S1 _ _]; cbn [fst snd] in *.
  - split; [exact IH1|exact (KR_step _ _ _ _ IH2 S1)].
  - split; [exact (SR_step _ _ _ _ IH1 S1)|exact IH2].
Qed.

(** Once the server has stopped reading, nothing more is taken. *)
Theorem halted_takes c d t t' b b' : XRun c d t b -> s_mode (snd b) = Halted -> XRun c d (t ++ t') b' -> takes (t ++ t') = takes t.
Proof.
  intros R M R'. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  destruct (server_shut _ _ _ M (proj1 (jrun_srun _ _ _ _ J))) as [El _]. destruct b as [k s], b' as [k' s']. cbn [snd] in *.
  destruct (takes_log _ _ _ _ _ R) as (E & _). destruct (takes_log _ _ _ _ _ R') as (E' & _).
  unfold takes in *. rewrite prefix_events in *. apply (f_equal (@length _)) in E, E'. rewrite length_map in E, E'. rewrite El, <- E, length_app in E'.
  destruct (flat_map ev_takes t') as [|x l]; [apply app_nil_r|cbn in E'; lia].
Qed.
(** A request given up with its content not in is never taken after, nor
    is any other. *)
Corollary dropped_not_taken c d t i q t' b : XRun c d (t ++ XsDrop i q :: t') b -> forall j, i <= j -> ~ Committed (t ++ XsDrop i q :: t') j.
Proof.
  intros R j Lj (q' & a & e & I0). change (XsDrop i q :: t') with ([XsDrop i q] ++ t') in *. rewrite app_assoc in *.
  destruct (xrun_split _ _ _ _ _ R) as (b1 & R1 & _). destruct (xrun_last _ _ _ _ _ R1) as ((k & s) & R0 & (_ & -> & Fa)).
  rewrite (halted_takes _ _ _ _ _ _ R1 eq_refl R) in I0. unfold takes in I0. rewrite flat_snoc in I0. cbn [ev_takes] in I0. rewrite app_nil_r in I0.
  destruct (takes_log _ _ _ _ _ R0) as (E & P). apply In_nth_error in I0 as (n & N). destruct (P _ _ N) as [En _]. cbn in En, Fa. subst n.
  assert (j < length (takes t)) by (apply nth_error_Some; unfold takes; congruence). rewrite <- (length_map tk_entry), E in H. lia.
Qed.
(** A client that has closed with octets unsent never sends them. *)
Theorem closed_unsent c d t t' k s b i : XRun c d t (k, s) -> c_mode k = MClosed -> XRun c d (t ++ t') b -> In i (map qi_num (begun t)) -> ~ SentWhole t i -> ~ SentWhole (t ++ t') i.
Proof.
  intros R M R' Ib Ns (x & Ix & Ex & Lx). apply Ns. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  destruct (jrun_srun _ _ _ _ J) as [_ Kr]. destruct b as [k' s']. cbn [fst] in Kr.
  assert (St : (c_mode k' = MClosed /\ c_out k' = c_out k) /\ c_sent k' = c_sent k).
  { clear - Kr M. induction Kr as [|k1 k2 _ IH H]; [auto|]. destruct IH as [[M1 O1] S1].
    destruct H as [y E G|e E Ne|q u cl M2|v u Rd|q os r x' k0 Rd|q os r x' k0 Rd|q os st x' Rd|n Rd|M2|]; cbn; auto; try congruence; destruct Rd as [Rd|Rd]; congruence. }
  destruct St as [[_ Eo] Es]. rewrite (out_events _ _ _ _ _ R) in Eo. rewrite (out_events _ _ _ _ _ R') in Eo. rewrite Eo in Lx. exists x. split; [|auto].
  destruct (begun_sent _ _ _ _ _ R) as (us & L & Eb & _). destruct (begun_sent _ _ _ _ _ R') as (us' & L' & Eb' & _).
  assert (X : forall qs us i a, length qs = length us -> length (qinsts i a qs us) = length qs).
  { induction qs as [|q0 qs IH]; intros [|u0 us0] i0 a0 L0; try discriminate L0; [reflexivity|]. cbn. f_equal. apply IH. cbn in L0. lia. }
  pose proof (f_equal (@length _) Eb') as Z. rewrite (X _ _ _ _ L'), Es in Z. unfold begun in *. rewrite prefix_events, length_app in Z. rewrite Eb, (X _ _ _ _ L) in Z.
  rewrite prefix_events in Ix. destruct (flat_map ev_begun t') as [|y l]; [rewrite app_nil_r in Ix; exact Ix|cbn in Z; lia].
Qed.

(** ** HFX06: what belongs to the connection *)

(** The connection's own 408 is no answer to a request.  It stands in the
    log last, at a number a request may have at the client, but that
    request is never taken. *)
Theorem idled_alone c d t t' b b' i m a e : XRun c d t b -> In (mkTaking i (Idled m) a e) (takes t) -> XRun c d (t ++ t') b' ->
  takes (t ++ t') = takes t /\ S i = length (takes t) /\ ~ Committed (t ++ t') i.
Proof.
  intros R I0 R'. destruct b as [k s]. destruct (takes_log _ _ _ _ _ R) as (E & P). apply In_nth_error in I0 as (n & N). destruct (P _ _ N) as [En _]. cbn in En. subst n.
  assert (Nl : nth_error (s_log s) i = Some (Idled m)) by (rewrite <- E, nth_error_map, N; reflexivity).
  destruct (conn_ends _ _ _ _ (xrun_jrun _ _ _ _ R)) as (_ & Rs & _). destruct (sequence_idled_last _ _ _ _ _ _ _ _ _ (server_log _ _ Rs) Nl) as [L M].
  pose proof (halted_takes _ _ _ _ _ _ R M R') as T. split; [exact T|]. split; [rewrite <- (length_map tk_entry), E; exact L|].
  intros (q & a' & e' & I1). rewrite T in I1. apply In_nth_error in I1 as (n & N1). destruct (P _ _ N1) as [En _]. cbn in En. subst n. congruence.
Qed.
(** Its group is that one 408. *)
Theorem idled_group c d t k s i m : XRun c d t (k, s) -> nth_error (s_log s) i = Some (Idled m) ->
  forall g, In g (gens t) -> ri_group g = i -> ri_ord g = 0 /\ rsp_status (ri_rsp g) = 408.
Proof.
  intros R N g I0 G. pose proof (xrun_jrun _ _ _ _ R) as J. destruct (conn_ends _ _ _ _ J) as (_ & Rs & _). pose proof (said_done _ _ Rs) as Ls.
  destruct (proj1 (gens_place _ _ _ _ _ R) g I0) as (ws & Nw & Nr). rewrite G in Nw. unfold vgroups in Nw.
  destruct (Nat.lt_ge_cases i (length (s_said s))) as [L|L].
  - rewrite nth_error_app1 in Nw by exact L. destruct (server_reply _ _ _ _ Rs Nw) as (a & w & h & Na & Rp & _). rewrite N in Na. injection Na as <-.
    destruct Rp as (r & dd & -> & St & _). destruct (ri_ord g) as [|[|o]]; try discriminate Nr. injection Nr as <-. auto.
  - exfalso. rewrite nth_error_app2 in Nw by exact L. destruct (s_pre s) as [|x p] eqn:Ep; [destruct (i - length (s_said s)); discriminate Nw|].
    assert (Ei : i = s_done s) by (destruct (i - length (s_said s)) as [|[|j]] eqn:X; try discriminate Nw; lia). rewrite Ei in N.
    destruct (jrun_prefrom _ _ _ J ltac:(cbn [snd]; rewrite Ep; discriminate)) as (_ & T & _). destruct (T _ N) as (q & X). discriminate X.
Qed.

(** What comes after the server has stopped reading, for whatever reason
    (a request that ends the connection, a switch, the idle time out, a
    request given up), stays unused, and is only added to.  After a
    switch these are the octets that belong to the other protocol. *)
Theorem halted_rest c d t t' b b' : XRun c d t b -> s_mode (snd b) = Halted -> XRun c d (t ++ t') b' ->
  exists y, s_in (snd b') = s_in (snd b) ++ y /\ s_all (snd b') = s_all (snd b) ++ y.
Proof.
  intros R M R'. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  pose proof (proj1 (jrun_srun _ _ _ _ J)) as S. clear - S M.
  assert (X : s_mode (snd b') = Halted /\ exists y, s_in (snd b') = s_in (snd b) ++ y /\ s_all (snd b') = s_all (snd b) ++ y); [|exact (proj2 X)].
  induction S as [|s1 s2 _ (M1 & y & E1 & E2) H]; [split; [exact M|]; exists []; rewrite !app_nil_r; auto|].
  split; [exact (proj2 (halted_step _ _ _ M1 H))|].
  destruct H as [y' E G|e E Ne|a m z b0 O Rd En|m z O Rd| | | | | |]; cbn [s_in s_all]; try (exists y; auto; fail).
  - exists (y ++ y'). rewrite E1, E2, !app_assoc. auto.
  - rewrite M1 in Rd. destruct (halted_stays _ _ _ _ _ _ _ Rd) as (X & _). discriminate X.
  - rewrite M1 in Rd. destruct (halted_stays _ _ _ _ _ _ _ Rd) as (_ & _ & ->). exists y. auto.
Qed.
(** The same at the client, when it has closed or switched: no response is
    read, no request begun, and what had come stays unused. *)
Theorem over_rest c d t t' b b' : XRun c d t b -> c_mode (fst b) = MClosed \/ c_mode (fst b) = MSwitched -> XRun c d (t ++ t') b' ->
  reads_in (t ++ t') = reads_in t /\ c_sent (fst b') = c_sent (fst b) /\ exists y, c_in (fst b') = c_in (fst b) ++ y.
Proof.
  intros R M R'. destruct (xrun_split _ _ _ _ _ R') as (b0 & R0 & J). rewrite (xrun_state _ _ _ _ R0), <- (xrun_state _ _ _ _ R) in J.
  pose proof (proj2 (jrun_srun _ _ _ _ J)) as S.
  assert (X : (c_mode (fst b') = MClosed \/ c_mode (fst b') = MSwitched) /\ c_got (fst b') = c_got (fst b) /\ c_sent (fst b') = c_sent (fst b) /\ exists y, c_in (fst b') = c_in (fst b) ++ y).
  { clear - S M. induction S as [|k1 k2 _ (M1 & G1 & S1 & y & E1) H]; [split; [exact M|]; split; [reflexivity|]; split; [reflexivity|]; exists []; rewrite app_nil_r; auto|].
    destruct H as [y' E G|e E Ne|q u cl M2|v u Rd|q os r x' k0 Rd|q os r x' k0 Rd|q os st x' Rd|n Rd|M2|]; cbn [c_mode c_got c_sent c_in];
      try (exfalso; destruct M1; congruence); try (exfalso; destruct Rd, M1; congruence).
    - split; [exact M1|]. split; [exact G1|]. split; [exact S1|]. exists (y ++ y'). rewrite E1, app_assoc. reflexivity.
    - eauto 6.
    - eauto 6. }
  destruct X as (_ & G & Es & Y). split; [|auto]. destruct b as [k s], b' as [k' s']. cbn [fst] in *.
  destruct (reads_got _ _ _ _ _ R) as (E & _). destruct (reads_got _ _ _ _ _ R') as (E' & _). unfold reads_in in *. rewrite prefix_events in *.
  apply (f_equal (@length _)) in E, E'. rewrite length_map in E, E'. rewrite G, <- E, length_app in E'.
  destruct (flat_map ev_reads t') as [|x l]; [apply app_nil_r|cbn in E'; lia].
Qed.
