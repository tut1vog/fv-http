(** * IV-XI, IV934 and IV937 (file DeltaTwo): an intermediary of HF-X with
      two settled connections, judged by HCC-X

    [HFXProxy.PRun] leaves open what the intermediary takes in hand and
    what it makes of it.  [Straight] says what a straight one does, and it
    is not a rule of HTTP: each request upstream is made of one received
    whole, each response downstream of one read whole upstream, no
    response is used twice, and a response goes to the exchange whose
    request its own request was made of.  That last clause is the one a
    protocol can not give ([HFXPairEx.crossed]).

    - [twoV]: the projection [UHfx2.hx2] with the two views left open, as
      [DeltaHopSafe.hopV] is [UHfx.hx]; [twoV_hx2] says so.
    - [two_safe]: with both connections ordinary and settled, a straight
      intermediary whose conversions keep what HCC-X asks to be kept is
      [XTwo.TSafe] for [XTwoEx.J11].

    No implementation is mentioned. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFOctets HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXFate HFXOctets HFXHops.
From FvHttp Require Import HSXObs HSXNormal XOneView XOne XOneH1B XTwo XTwoEx UHfx UHfx2.
From IVDelta Require Import DeltaExact DeltaHop DeltaHopSafe.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

Section Two.
Variables (cd cu : ccfg) (sd su : scfg).
Local Notation F := (h1_front cd sd).
Implicit Types t : list (pev F).
Variables (vq : nat -> request -> hv) (vr : option bytes -> response -> hv) (org : origin).
Local Notation hopV := (DeltaHopSafe.hopV vq vr org).

(** ** The projection *)
Definition pairsV t : list (nat * nat) :=
  flat_map (fun x => match sd_src x with
    | Some k => match nth_error (holds t) k with Some (i, _) => if sd_conn x =? 0 then [(i, qi_num (sd_inst x))] else [] | None => [] end
    | None => [] end) (sends t).
Definition hand_srcV t (hd : hand) : option iid :=
  match h_view hd with
  | Read n _ => if h_conn hd =? 0 then
      match nth_error (reads_in (up_ev 0 t)) n with Some y => srcof (bw (hr (hopV (up_ev 0 t)))) (rd_from y, rd_to y) | None => None end
      else None
  | Arriving _ => None
  end.
Definition pick_srcV t (k : nat) : option iid := match nth_error (picks t) k with Some hd => hand_srcV t hd | None => None end.
Definition rel_ofV t (s : source) : option src :=
  match s with Own => Some Local | InPlace _ => Some Local | OfHand k => option_map Relayed (pick_srcV t k) end.
Definition relV t : list (iid * src) :=
  flat_map (fun p => match rel_ofV t (snd (snd p)) with Some r => [((0, fst p), r)] | None => [] end) (indexed (gives t)).
Definition dispV t : list (iid * disp) :=
  flat_map (fun g => match snd g with InPlace k => match pick_srcV t k with Some j => [(j, Replaced)] | None => [] end | _ => [] end) (gives t).
Definition twoV t : two hobs hobs :=
  Two (hopV (down_ev t)) (hopV (up_ev 0 t)) (pairsV t) (forallb (fun x => sd_conn x =? 0) (sends t)) []
      (relV t) (forallb (fun g => match rel_ofV t (snd g) with Some _ => true | None => false end) (gives t)) [] (dispV t).

(** ** The intermediary's own part *)
Variable G : program F.
Local Notation Run := (PRun G cu su jfresh).
Record Straight t : Prop := {
  sr_send : forall x, In x (sends t) -> sd_conn x = 0 /\ sd_src x <> None;
  sr_hold : forall i v, In (i, v) (holds t) -> exists q, v = Whole q;
  sr_give : forall x s, In (x, s) (gives t) -> exists k h n r, s = OfHand k /\ nth_error (picks t) k = Some h /\ h_conn h = 0 /\ h_view h = Read n r /\
    SentFor cd sd t (ri_group x) 0 (h_for h);
  sr_once : forall m m' x x' k k' h h' n r r', nth_error (gives t) m = Some (x, OfHand k) -> nth_error (gives t) m' = Some (x', OfHand k') ->
    nth_error (picks t) k = Some h -> nth_error (picks t) k' = Some h' -> h_view h = Read n r -> h_view h' = Read n r' -> m = m' }.

(** Settled: both connections are, every request taken was sent on, and
    every final response read was given. *)
Record SettledTwo t (s : pst F) (bu : cconn * sconn) : Prop := {
  se_down : Settled (down_ev t) (fst (p_dn s));
  se_one : nth_error (p_up s) 0 = Some bu;
  se_up : Settled (up_ev 0 t) (fst bu);
  se_sent : forall i, i < length (takes (down_ev t)) -> exists j, SentFor cd sd t i 0 j;
  se_given : forall n y, nth_error (reads_in (up_ev 0 t)) n = Some y -> rd_final y = true ->
    exists x k h r, In (x, OfHand k) (gives t) /\ nth_error (picks t) k = Some h /\ h_view h = Read n r }.

(** What the views and the conversions have to keep. *)
Record Faithful : Prop := {
  fa_send : forall q q' n n', g_send G (Whole q) q' -> lift v1of v1of fwd1 (vq n q) (vq n' q');
  fa_pass : forall h x n r me me', h_view h = Read n r -> g_pass G h x -> lift v1of v1of fwd1 (vr me r) (vr me' (ri_rsp x)) }.
Record FullViews (X : list xev) : Prop := {
  fv_req : forall x, In x (begun X) -> hfull (vq (length (qi_text x) - length (req_body (qi_req x))) (qi_req x));
  fv_rsp : forall g m, In g (gens X) -> hfull (vr (Some m) (ri_rsp g));
  fv_meth : forall g m, In g (gens X) -> hmeth (vr (Some m) (ri_rsp g));
  fv_final : forall g m, In g (gens X) -> hfinal (vr m (ri_rsp g)) = fin_g g }.

Variables (t : list (pev F)) (s : pst F) (bu : cconn * sconn).
Hypothesis R : Run t s.
Hypothesis OdD : Ordinary (down_ev t).
Hypothesis OdU : Ordinary (up_ev 0 t).
Hypothesis Sr : Straight t.
Hypothesis Se : SettledTwo t s bu.
Hypothesis Fa : Faithful.
Hypothesis VD : FullViews (down_ev t).
Hypothesis VU : FullViews (up_ev 0 t).
Hypothesis Own : org <> Mirrored.
Local Notation D := (down_ev t).
Local Notation U := (up_ev 0 t).

Lemma run_d : XRun cd sd D (fst (p_dn s), snd (p_dn s)).
Proof. rewrite <- surjective_pairing. exact (h1_down _ _ _ _ _ _ _ R). Qed.
Lemma run_u : XRun cu su U (fst bu, snd bu).
Proof. rewrite <- surjective_pairing. exact (proj1 (up_proj _ _ _ _ _ _ _ R) _ _ (se_one _ _ _ Se)). Qed.
Lemma safe_d : HSafe (hopV D).
Proof. exact (hop_safe _ _ _ _ _ _ _ _ run_d OdD (se_down _ _ _ Se) (fv_req _ VD) (fv_rsp _ VD) (fv_meth _ VD) (fv_final _ VD) Own). Qed.
Lemma safe_u : HSafe (hopV U).
Proof. exact (hop_safe _ _ _ _ _ _ _ _ run_u OdU (se_up _ _ _ Se) (fv_req _ VU) (fv_rsp _ VU) (fv_meth _ VU) (fv_final _ VU) Own). Qed.
Local Notation nq_d := (normal_q vq vr org _ _ _ _ _ run_d OdD (se_down _ _ _ Se)).
Local Notation nr_d := (normal_r vq vr org _ _ _ _ _ run_d OdD (se_down _ _ _ Se)).
Local Notation nq_u := (normal_q vq vr org _ _ _ _ _ run_u OdU (se_up _ _ _ Se)).
Local Notation nr_u := (normal_r vq vr org _ _ _ _ _ run_u OdU (se_up _ _ _ Se)).

(** ** The forwarding pairs are the requests sent for *)
Lemma pairs_sent i j : In (i, j) (pairsV t) <-> SentFor cd sd t i 0 j.
Proof.
  unfold pairsV, SentFor. rewrite in_flat_map. split.
  - intros (x & I & P). destruct (sd_src x) as [k|] eqn:Es; [|destruct P]. destruct (nth_error (holds t) k) as [[i' v]|] eqn:N; [|destruct P].
    destruct (Nat.eqb_spec (sd_conn x) 0) as [C|_]; [|destruct P]. destruct P as [P|[]]. injection P as -> <-. exists x, k, v. auto.
  - intros (x & k & v & I & C & E & Es & N). exists x. split; [exact I|]. rewrite Es, N, C. cbn. left. congruence.
Qed.
Lemma sent_begun x : In x (sends t) -> In (sd_inst x) (begun U).
Proof.
  intros I. rewrite <- (sends_begun _ _ _ _ _ _ _ 0 R). apply in_map, filter_In. split; [exact I|]. apply Nat.eqb_eq. exact (proj1 (sr_send _ Sr _ I)).
Qed.
Lemma begun_sent' y : In y (begun U) -> exists x, In x (sends t) /\ sd_inst x = y.
Proof. rewrite <- (sends_begun _ _ _ _ _ _ _ 0 R). intros I. apply in_map_iff in I as (x & E & I). apply filter_In in I. exists x. split; [exact (proj1 I)|exact E]. Qed.
(** The request in hand is the one taken, and what was sent is made of it. *)
Lemma hold_req k i v : nth_error (holds t) k = Some (i, v) -> exists x, v = Whole (qi_req x) /\ nth_error (begun D) i = Some x.
Proof.
  intros N. destruct (sr_hold _ Sr _ _ (nth_error_In _ _ N)) as (q & ->). destruct (hold_cause _ _ _ _ _ _ _ _ _ _ R N) as (t1 & t2 & s1 & Et & _ & R1 & Sh).
  pose proof (h1_down _ _ _ _ _ _ _ R1) as X1. destruct (p_dn s1) as [k1 s1'] eqn:E1. cbn [f_shows h1_front shown snd] in Sh.
  destruct (takes_nth _ _ _ _ _ _ _ X1 Sh) as (y & Ny & _ & Ey).
  assert (Ny' : nth_error (takes D) i = Some y).
  { rewrite Et. destruct (records_kept F t1 (PHold (F := F) i (Whole q) :: t2)) as (_ & _ & _ & _ & Ed & _). rewrite Ed. apply (prefix_kept ev_takes). exact Ny. }
  rewrite (st_takes _ _ _ _ _ run_d OdD (se_down _ _ _ Se)), nth_error_map in Ny'. destruct (nth_error (begun D) i) as [x|]; [|discriminate Ny']. injection Ny' as <-.
  cbn in Ey. injection Ey as <-. eauto.
Qed.
Lemma sent_made i j : SentFor cd sd t i 0 j -> exists x y, nth_error (begun D) i = Some x /\ In y (begun U) /\ qi_num y = j /\ g_send G (Whole (qi_req x)) (qi_req y).
Proof.
  intros (x & k & v & I & C & E & Es & N). destruct (hold_req _ _ _ N) as (y & -> & Ny). exists y, (sd_inst x). split; [exact Ny|]. split; [exact (sent_begun _ I)|]. split; [exact E|].
  apply In_nth_error in I as (n & Nx). destruct (send_cause _ _ _ _ _ _ _ _ _ R Nx) as (t1 & e & t2 & Et & _ & _ & M). rewrite Es in M. destruct M as (i' & v' & N' & Gs).
  destruct (records_kept F t1 (PSend (F := F) (sd_conn x) e (sd_src x) :: t2)) as (Eh & _). rewrite <- Et in Eh. rewrite Eh in N. pose proof (nth_kept (holds t1) (holds (PSend (F := F) (sd_conn x) e (sd_src x) :: t2)) _ _ N') as N2.
  rewrite N in N2. injection N2 as _ <-. exact Gs.
Qed.
Lemma sent_range i j : SentFor cd sd t i 0 j -> i < length (begun D) /\ j < length (begun U).
Proof.
  intros Sf. destruct (sent_made _ _ Sf) as (x & y & Nx & Iy & Ey & _). split; [apply nth_error_Some; congruence|].
  rewrite <- Ey. exact (num_low _ _ _ _ _ run_u _ Iy).
Qed.
Lemma all_sent j : j < length (begun U) -> exists i, SentFor cd sd t i 0 j.
Proof.
  intros L. destruct (st_has _ _ _ _ _ run_u _ L) as (y & Iy & Ey). destruct (begun_sent' _ Iy) as (x & Ix & E). pose proof (sr_send _ Sr _ Ix) as (C & Ns).
  destruct (sd_src x) as [k|] eqn:Es; [|contradiction]. apply In_nth_error in Ix as (n & Nx). destruct (send_cause _ _ _ _ _ _ _ _ _ R Nx) as (t1 & e & t2 & Et & _ & _ & M).
  rewrite Es in M. destruct M as (i & v & N & _). exists i, x, k, v. split; [exact (nth_error_In _ _ Nx)|]. split; [exact C|]. split; [congruence|]. split; [exact Es|].
  rewrite Et. destruct (records_kept F t1 (PSend (F := F) (sd_conn x) e (Some k) :: t2)) as (Eh & _). rewrite Es, Eh. exact (nth_kept _ _ _ _ N).
Qed.

(** ** The responses given are the responses read *)
Lemma read_row n y : nth_error (reads_in U) n = Some y -> srcof (bw (hr (hopV U))) (rd_from y, rd_to y) = Some (0, n).
Proof.
  intros N. pose proof nr_u as (_ & _ & _ & E & Nd). apply (src_of_nodup _ n (rrowV vr U y) Nd). rewrite <- E. cbn [DeltaHopSafe.hopV hr br]. rewrite nth_error_map, N. reflexivity.
Qed.
Lemma give_at m x s0 : nth_error (gives t) m = Some (x, s0) -> exists k h n r g, s0 = OfHand k /\ nth_error (picks t) k = Some h /\ h_view h = Read n r /\
  nth_error (gens U) n = Some g /\ ri_rsp g = r /\ ri_group g = h_for h /\ SentFor cd sd t (ri_group x) 0 (h_for h) /\ rel_ofV t s0 = Some (Relayed (0, n)) /\
  g_pass G h x /\ nth_error (gens D) m = Some x.
Proof.
  intros N. destruct (sr_give _ Sr _ _ (nth_error_In _ _ N)) as (k & h & n & r & -> & Np & C & V & Sf). destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ R Np V) as (e & fin & Nr). rewrite C in Nr.
  assert (Ng : exists g, nth_error (gens U) n = Some g /\ readof g = mkReading (h_for h) r (h_at h) e fin).
  { pose proof Nr as Nr'. rewrite (st_reads _ _ _ _ _ run_u OdU (se_up _ _ _ Se)), nth_error_map in Nr'. destruct (nth_error (gens U) n) as [g|]; [|discriminate Nr']. exists g. split; [reflexivity|]. cbn [option_map] in Nr'. congruence. }
  destruct Ng as (g & Ng & Eg). exists k, h, n, r, g. do 4 (split; [solve [reflexivity|assumption]|]).
  split; [exact (f_equal rd_rsp Eg)|]. split; [exact (f_equal rd_owner Eg)|]. split; [exact Sf|].
  split; [unfold rel_ofV, pick_srcV, hand_srcV; rewrite Np, V, C, Nr; cbn [Nat.eqb]; rewrite (read_row _ _ Nr); reflexivity|]. split.
  - destruct (give_cause _ _ _ _ _ _ _ _ _ _ R N) as (t1 & e0 & srcs & t2 & Et & _ & (h' & Nh & Gp)).
    destruct (records_kept F t1 (PGive (F := F) e0 srcs :: t2)) as (_ & Ep & _). rewrite <- Et in Ep. rewrite Ep in Np. pose proof (nth_kept (picks t1) (picks (PGive (F := F) e0 srcs :: t2)) _ _ Nh) as N2. rewrite Np in N2. injection N2 as <-. exact Gp.
  - rewrite <- (h1_gives _ _ _ _ _ _ _ R), nth_error_map, N. reflexivity.
Qed.
Lemma given m x : nth_error (gens D) m = Some x -> exists s0, nth_error (gives t) m = Some (x, s0).
Proof. rewrite <- (h1_gives _ _ _ _ _ _ _ R), nth_error_map. destruct (nth_error (gives t) m) as [[x' s0]|]; [|discriminate]. intros E. injection E as <-. eauto. Qed.
Lemma rel_in i r : In (i, r) (relV t) <-> exists m x s0, nth_error (gives t) m = Some (x, s0) /\ i = (0, m) /\ rel_ofV t s0 = Some r.
Proof.
  unfold relV. rewrite in_flat_map. split.
  - intros ([m [x s0]] & I & P). cbn [fst snd] in P. destruct (rel_ofV t s0) as [r'|] eqn:E; [|destruct P]. destruct P as [P|[]]. injection P as <- <-. exists m, x, s0. split; [exact (indexed_nth _ _ _ I)|auto].
  - intros (m & x & s0 & N & -> & E). exists (m, (x, s0)). split; [exact (in_indexed _ _ _ N)|]. cbn [fst snd]. rewrite E. left. reflexivity.
Qed.

(** The rows of the two tables, by their place. *)
Lemma row_w (X : list xev) y : In y (w (xdir (hr (hopV X)))) -> exists m x, nth_error (gens X) m = Some x /\ y = Wr (0, m) (Some (ri_group x)) (vr (smeth X (ri_group x)) (ri_rsp x)).
Proof.
  rewrite normal_dir_writes. intros I. apply in_map_iff in I as ([m r] & <- & I). apply indexed_nth in I. cbn [fst snd DeltaHopSafe.hopV hr bw] in *.
  rewrite nth_error_map in I. destruct (nth_error (gens X) m) as [x|] eqn:N; [|discriminate I]. injection I as <-. eauto.
Qed.
Lemma row_r x : In x (r (xdir (hr (hopV U)))) -> exists n g, nth_error (gens U) n = Some g /\ rk x = Some (ri_group g) /\ rs x = Some (0, n) /\ rv x = vr (smeth U (ri_group g)) (ri_rsp g).
Proof.
  rewrite (normal_dir_rows _ nr_u). intros I. apply in_map_iff in I as ([m r0] & <- & I). apply indexed_nth in I. cbn [fst snd DeltaHopSafe.hopV hr bw] in *.
  rewrite nth_error_map in I. destruct (nth_error (gens U) m) as [g|] eqn:N; [|discriminate I]. injection I as <-. exists m, g. auto.
Qed.
Lemma row_qw (X : list xev) y : In y (w (xdir (hq (hopV X)))) -> exists x, In x (begun X) /\ wk y = Some (qi_num x) /\ wv y = vq (length (qi_text x) - length (req_body (qi_req x))) (qi_req x).
Proof.
  rewrite normal_dir_writes. intros I. apply in_map_iff in I as ([m r0] & <- & I). apply indexed_in in I. cbn [fst snd DeltaHopSafe.hopV hq bw] in *.
  apply in_map_iff in I as (x & <- & I). exists x. auto.
Qed.
Lemma row_qr y : In y (r (xdir (hq (hopV D)))) -> exists x, In x (begun D) /\ rk y = Some (qi_num x) /\ rv y = vq (length (qi_text x) - length (req_body (qi_req x))) (qi_req x).
Proof.
  rewrite (normal_dir_rows _ nq_d). intros I. apply in_map_iff in I as ([m r0] & <- & I). apply indexed_in in I. cbn [fst snd DeltaHopSafe.hopV hq bw] in *.
  apply in_map_iff in I as (x & <- & I). exists x. auto.
Qed.
Lemma final_v v : XTwo.is_final (v1of v) = hfinal v.
Proof. unfold v1of, XTwo.is_final, hfinal, final1. destruct (h1k v) as [[]|]; reflexivity. Qed.

Lemma pairs_nodup : NoDup (pairsV t).
Proof.
  apply (NoDup_map_inv snd). assert (X : forall l, (forall x, In x l -> sd_conn x = 0) -> NoDup (map (fun x => qi_num (sd_inst x)) l) ->
    NoDup (map snd (flat_map (fun x => match sd_src x with Some k => match nth_error (holds t) k with Some (i, _) => if sd_conn x =? 0 then [(i, qi_num (sd_inst x))] else [] | None => [] end | None => [] end) l)) /\
    incl (map snd (flat_map (fun x => match sd_src x with Some k => match nth_error (holds t) k with Some (i, _) => if sd_conn x =? 0 then [(i, qi_num (sd_inst x))] else [] | None => [] end | None => [] end) l)) (map (fun x => qi_num (sd_inst x)) l)).
  { induction l as [|x l IH]; intros C N; [split; [constructor|intros ? []]|]. cbn [map] in N. inversion N as [|? ? Nx Nl]; subst. destruct (IH (fun y I => C y (or_intror I)) Nl) as [A B].
    cbn [flat_map]. rewrite map_app. destruct (sd_src x) as [k|]; [destruct (nth_error (holds t) k) as [[i v]|]; [destruct (sd_conn x =? 0)|]|]; cbn [map app snd]; try (split; [exact A|intros a I; right; exact (B a I)]).
    split; [constructor; [intros I; exact (Nx (B _ I))|exact A]|]. intros a [<-|I]; [left; reflexivity|right; exact (B a I)]. }
  apply X; [intros x I; exact (proj1 (sr_send _ Sr _ I))|]. rewrite <- (map_map sd_inst qi_num).
  replace (map sd_inst (sends t)) with (begun U).
  - rewrite (st_nums _ _ _ _ _ run_u). apply seq_NoDup.
  - rewrite <- (sends_begun _ _ _ _ _ _ _ 0 R). f_equal. assert (C : forall x, In x (sends t) -> (sd_conn x =? 0) = true) by (intros x I; apply Nat.eqb_eq; exact (proj1 (sr_send _ Sr _ I))).
    induction (sends t) as [|x l IH]; [reflexivity|]. cbn [filter]. rewrite (C x (or_introl eq_refl)). f_equal. apply IH. intros y I. exact (C y (or_intror I)).
Qed.
Lemma rel_nodup : NoDup (map fst (relV t)).
Proof.
  unfold relV. assert (X : forall l : list (nat * (HFXRun.rinst * HFXProxy.source)), NoDup (map fst l) ->
    NoDup (map fst (flat_map (fun p => match rel_ofV t (snd (snd p)) with Some r => [((0, fst p), r)] | None => [] end) l)) /\
    (forall a, In a (map fst (flat_map (fun p => match rel_ofV t (snd (snd p)) with Some r => [((0, fst p), r)] | None => [] end) l)) -> In (snd a) (map fst l))).
  { induction l as [|x l IH]; intros N; [split; [constructor|intros ? []]|]. cbn [map] in N. inversion N as [|? ? Nx Nl]; subst. destruct (IH Nl) as [A B]. cbn [flat_map]. rewrite map_app.
    destruct (rel_ofV t (snd (snd x))) as [r|]; cbn [map app fst]; [|split; [exact A|intros a I; right; exact (B a I)]].
    split; [constructor; [intros I; exact (Nx (B _ I))|exact A]|]. intros a [<-|I]; [left; reflexivity|right; exact (B a I)]. }
  apply X. unfold indexed. rewrite map_fst_combine_seq. apply seq_NoDup.
Qed.

Local Notation J := XTwoEx.J11.
Lemma sent_fwd i j x y : SentFor cd sd t i 0 j -> In x (r (xdir (hq (hopV D)))) -> rk x = Some i -> In y (w (xdir (hq (hopV U)))) -> wk y = Some j -> lift v1of v1of fwd1 (rv x) (wv y).
Proof.
  intros Sf Ix Kx Iy Ky. destruct (row_qr _ Ix) as (a & Ia & Ka & ->). destruct (row_qw _ _ Iy) as (b & Ib & Kb & ->). rewrite Ka in Kx. injection Kx as Kx. rewrite Kb in Ky. injection Ky as Ky.
  destruct (sent_made _ _ Sf) as (a' & b' & Na & Ib' & Eb & Gs).
  apply In_nth_error in Ia as (na & Na'). pose proof (st_num _ _ _ _ _ run_d _ _ Na') as Ea. replace na with i in Na' by congruence. rewrite Na in Na'. injection Na' as <-.
  apply In_nth_error in Ib as (nb & Nb). apply In_nth_error in Ib' as (nb' & Nb'). pose proof (st_num _ _ _ _ _ run_u _ _ Nb) as E1. pose proof (st_num _ _ _ _ _ run_u _ _ Nb') as E2.
  replace nb' with nb in Nb' by congruence. rewrite Nb in Nb'. injection Nb' as <-. exact (fa_send Fa _ _ _ _ Gs).
Qed.

(** A response given and the one that it is made of, for any relation that the
    conversions keep. *)
Lemma passed (Rr : hv -> hv -> Prop) : (forall h x n r me me', h_view h = Read n r -> g_pass G h x -> Rr (vr me r) (vr me' (ri_rsp x))) ->
  forall y i x, In y (w (xdir (hr (hopV D)))) -> In (wi y, Relayed i) (relV t) -> In x (r (xdir (hr (hopV U)))) -> rs x = Some i -> Rr (rv x) (wv y).
Proof.
  intros H y i x Iy Rl Ix Sx. destruct (row_w _ _ Iy) as (m & a & Na & ->). cbn [wi wv] in *. apply rel_in in Rl as (m' & x' & s0 & Ng & Em & Er). injection Em as <-.
  destruct (give_at _ _ _ Ng) as (k & h & n & r0 & g & -> & Np & V & Gn & Eg & _ & _ & Er' & Gp & Na'). rewrite Er in Er'. injection Er' as ->. rewrite Na in Na'. injection Na' as <-.
  destruct (row_r _ Ix) as (n' & g' & Gn' & _ & Sx' & ->). rewrite Sx in Sx'. injection Sx' as <-. rewrite Gn in Gn'. injection Gn' as <-. rewrite Eg. exact (H _ _ _ _ _ _ V Gp).
Qed.

Theorem two_safe : TSafe J (twoV t).
Proof.
  apply tsafe_of.
  - split; [exact (proj1 safe_d)|]. split; [exact (proj1 safe_u)|]. split; [exact rel_nodup|exact pairs_nodup].
  - intros [C|C]; [exact (proj1 (proj2 safe_d) C)|exact (proj1 (proj2 safe_u) C)].
  - intros (i & j & x & y & P & Ix & Kx & Iy & Ky & N & _). apply N. exact (sent_fwd _ _ _ _ (proj1 (pairs_sent _ _) P) Ix Kx Iy Ky).
  - intros (y & i & x & Iy & Rl & Ix & Sx & N). apply N. exact (passed _ (fa_pass Fa) y i x Iy Rl Ix Sx).
  - intros (_ & y & i & x & kA & kB & Iy & Ky & Rl & Ix & Sx & Kx & N). apply N, pairs_sent. destruct (row_w _ _ Iy) as (m & a & Na & ->). cbn [wi wk] in *. injection Ky as <-.
    apply rel_in in Rl as (m' & x' & s0 & Ng & Em & Er). injection Em as <-.
    destruct (give_at _ _ _ Ng) as (k & h & n & r0 & g & -> & Np & V & Gn & _ & Eo & Sf & Er' & _ & Na'). rewrite Er in Er'. injection Er' as ->. rewrite Na in Na'. injection Na' as <-.
    destruct (row_r _ Ix) as (n' & g' & Gn' & Kx' & Sx' & _). rewrite Sx in Sx'. injection Sx' as <-. rewrite Gn in Gn'. injection Gn' as <-. rewrite Kx in Kx'. injection Kx' as ->. rewrite Eo. exact Sf.
  - intros (_ & y & i & Iy & Rl & N). apply N. destruct (row_w _ _ Iy) as (m & a & Na & ->). cbn [wi] in *. apply rel_in in Rl as (m' & x' & s0 & Ng & Em & Er). injection Em as <-.
    destruct (give_at _ _ _ Ng) as (k & h & n & r0 & g & -> & _ & _ & Gn & _ & _ & _ & Er' & _). rewrite Er in Er'. injection Er' as ->.
    destruct (normal_dir_taken _ (Wr (0, n) (Some (ri_group g)) (vr (smeth U (ri_group g)) (ri_rsp g))) nr_u) as (z & Iz & Ez); [|exists z; auto].
    rewrite normal_dir_writes. apply in_map_iff. exists (n, growV vr U g). split; [reflexivity|]. apply in_indexed. cbn [DeltaHopSafe.hopV hr bw]. rewrite nth_error_map, Gn. reflexivity.
  - intros (i & j & P & H). destruct (sent_range _ _ (proj1 (pairs_sent _ _) P)) as [Li Lj]. destruct H as [(_ & H)|(_ & H)]; apply H.
    + change (In j (wkeys (rqs (xone (hopV U))))). rewrite (wk_q _ _ _ _ _ _ _ _ run_u). apply in_seq. lia.
    + change (In i (rkeys (xdir (hq (hopV D))))). rewrite (normal_dir_keys _ nq_d). change (In i (wkeys (rqs (xone (hopV D))))). rewrite (wk_q _ _ _ _ _ _ _ _ run_d). apply in_seq. lia.
  - intros (_ & _ & j & Ij & N & _). apply N. change (In j (wkeys (rqs (xone (hopV U))))) in Ij. rewrite (wk_q _ _ _ _ _ _ _ _ run_u) in Ij. apply in_seq in Ij.
    destruct (all_sent j ltac:(lia)) as (i & Sf). apply in_map_iff. exists (i, j). split; [reflexivity|]. apply pairs_sent. exact Sf.
  - intros (y & y' & i & Iy & Iy' & N & Rl & Rl'). apply N. apply rel_in in Rl as (m & x & s0 & Ng & Em & Er). apply rel_in in Rl' as (m' & x' & s0' & Ng' & Em' & Er').
    destruct (give_at _ _ _ Ng) as (k & h & n & r0 & g & -> & Np & V & _ & _ & _ & _ & E1 & _). destruct (give_at _ _ _ Ng') as (k' & h' & n' & r0' & g' & -> & Np' & V' & _ & _ & _ & _ & E2 & _).
    rewrite Er in E1. injection E1 as ->. rewrite Er' in E2. injection E2 as <-. rewrite Em, Em'. f_equal. exact (sr_once _ Sr _ _ _ _ _ _ _ _ _ _ _ Ng Ng' Np Np' V V').
  - split; [exact (proj2 (proj2 safe_d))|]. split; [exact (proj2 (proj2 safe_u))|].
    split; [apply forallb_forall; intros x I; apply Nat.eqb_eq; exact (proj1 (sr_send _ Sr _ I))|].
    split; [apply forallb_forall; intros [x s0] I; apply In_nth_error in I as (m & N); destruct (give_at _ _ _ N) as (? & ? & ? & ? & ? & _ & _ & _ & _ & _ & _ & _ & E & _); cbn [snd]; rewrite E; reflexivity|].
    split; [|split; [|split]].
    + intros y Iy. destruct (row_w _ _ Iy) as (m & a & Na & ->). cbn [wi]. destruct (given _ _ Na) as (s0 & Ng). destruct (give_at _ _ _ Ng) as (? & ? & n & ? & ? & _ & _ & _ & _ & _ & _ & _ & E & _).
      exists (Relayed (0, n)). apply rel_in. eauto 10.
    + intros i Ii. left. change (In i (rkeys (xdir (hq (hopV D))))) in Ii. rewrite (normal_dir_keys _ nq_d) in Ii. change (In i (wkeys (rqs (xone (hopV D))))) in Ii. rewrite (wk_q _ _ _ _ _ _ _ _ run_d) in Ii. apply in_seq in Ii.
      destruct (se_sent _ _ _ Se i) as (j & Sf); [rewrite (proj1 (proj2 (se_down _ _ _ Se))); lia|]. exists j. apply pairs_sent. exact Sf.
    + intros (i & j & x & y & P & Ix & Kx & Iy & Ky & N & _). apply N. exact (sent_fwd _ _ _ _ (proj1 (pairs_sent _ _) P) Ix Kx Iy Ky).
    + intros x Ix Fx i Ei. left. destruct (row_r _ Ix) as (n & g & Gn & _ & Sx & Vx). rewrite Sx in Ei. injection Ei as <-. cbn [XTwoEx.J11 jd finalB] in Fx. rewrite final_v, Vx, (fv_final _ VU) in Fx by exact (nth_error_In _ _ Gn).
      destruct (se_given _ _ _ Se n (readof g)) as (a & k & h & r0 & Ia & Np & V); [rewrite (st_reads _ _ _ _ _ run_u OdU (se_up _ _ _ Se)), nth_error_map, Gn; reflexivity|exact Fx|].
      apply In_nth_error in Ia as (m & Ng). destruct (give_at _ _ _ Ng) as (k' & h' & n' & r0' & g' & Ek & Np' & V' & _ & _ & _ & _ & Er & _ & Na). injection Ek as <-. rewrite Np in Np'. injection Np' as <-. rewrite V in V'. injection V' as <- <-.
      exists (Wr (0, m) (Some (ri_group a)) (vr (smeth D (ri_group a)) (ri_rsp a))). split; [|apply rel_in; eauto 10].
      change (In (Wr (0, m) (Some (ri_group a)) (vr (smeth D (ri_group a)) (ri_rsp a))) (w (xdir (hr (hopV D))))). rewrite normal_dir_writes. apply in_map_iff. exists (m, growV vr D a). split; [reflexivity|]. apply in_indexed.
      cbn [DeltaHopSafe.hopV hr bw]. rewrite nth_error_map, Na. reflexivity.
Qed.
End Two.

(** ** It is [UHfx2.hx2] *)
Lemma leaves_do F (t : list (pev F)) : leaves F (map (LDo F) t) = [] /\ drops F (map (LDo F) t) = [] /\ does_ F (map (LDo F) t) = t.
Proof. induction t as [|e t (A & B & C)]; [auto|]. cbn [map]. unfold leaves, drops, does_ in *. cbn [flat_map done_of app]. rewrite A, B, C. auto. Qed.
Theorem twoV_hx2 cd sd (t : list (pev (h1_front cd sd))) : twoV cd sd reqv_at rspv FromHF t = hx2 cd sd (map (LDo (h1_front cd sd)) t).
Proof.
  destruct (leaves_do (h1_front cd sd) t) as (A & B & C). unfold hx2, hopA, hopB, fwd_pairs, fwd_whole, rel_list, rel_whole, rel_of, pick_src, hand_src, disp_list, hopB, left_nums. rewrite A, B, C. cbn [flat_map]. rewrite app_nil_r.
  assert (Id : forall l, map (give_up []) l = l) by (intros l; rewrite <- (map_id l) at 2; apply map_ext; intros []; reflexivity). rewrite !Id. unfold twoV. f_equal. unfold dispV, pick_srcV, hand_srcV, pick_src, hand_src, hopB. rewrite C. reflexivity.
Qed.
