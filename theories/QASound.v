(** * QA-I, QA08 and QA-F03 (file QASound): what a verdict of Safe says of
      the octets of an execution of an intermediary

    The property is stated on the execution alone, with no notion of
    HCC-X: [Misdelivered t] is that an octet which the origin generated
    while it answered the request sent for one exchange was written to
    the client in the response to another exchange.

    - [safe_sound]: for every execution of HF-X's HTTP/1.1 intermediary
      ([HFXProxy.PRun]), any program, any interleaving, any moment, if the
      observation [UHfx2.hx2] is [XTwo.TSafe] then nothing was
      misdelivered.  It is one direction of QA-P3, for this one property.
    - [mis_stays], [safe_prefixes]: what was misdelivered stays so; hence
      Safe at the end covers every earlier moment too, though the
      observation of the end does not say in what order things were done.

    The other direction is false: [QABlind]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXFate HFXOctets HFXHops.
From FvHttp Require Import XOne XOneH1B XTwo XTwoEx UHfx UHfx2.
Import ListNotations.
Set Default Goal Selector "!".

Section Sound.
Variables (cd : ccfg) (sd : scfg).
Local Abbreviation F := (h1_front cd sd).
Implicit Types t : list (pev F).

(** The response [x] given downstream is made of octets that the origin
    generated for the request sent on behalf of another exchange. *)
Definition Astray t (x : HFXRun.rinst) : Prop := exists k hd n r g i,
  In (x, OfHand k) (gives t) /\ nth_error (picks t) k = Some hd /\ h_view hd = Read n r /\
  In g (gens (up_ev (h_conn hd) t)) /\ ri_at g = h_at hd /\ SentFor cd sd t i (h_conn hd) (ri_group g) /\ i <> ri_group x.
(** And at least its first octet was written out. *)
Definition Misdelivered t : Prop := exists x, Astray t x /\ ri_at x < length (outs ToClient (down_ev t)).

(** ** It is not undone *)
Lemma sentfor_more t t' i c j : SentFor cd sd t i c j -> SentFor cd sd (t ++ t') i c j.
Proof.
  intros (r & k & v & I & C & J & S & N). destruct (records_kept F t t') as (Eh & _ & Es & _). exists r, k, v. rewrite Eh, Es.
  split; [apply in_or_app; auto|]. split; [exact C|]. split; [exact J|]. split; [exact S|exact (nth_kept _ _ _ _ N)].
Qed.
Theorem mis_stays t t' : Misdelivered t -> Misdelivered (t ++ t').
Proof.
  intros (x & (k & hd & n & r & g & i & I & N & V & Ig & A & S & D) & L). destruct (records_kept F t t') as (_ & Ep & _ & Eg & Ed & Eu).
  exists x. split.
  - exists k, hd, n, r, g, i. rewrite Eg, Ep, Eu. split; [apply in_or_app; auto|]. split; [exact (nth_kept _ _ _ _ N)|]. split; [exact V|].
    split; [unfold gens in *; rewrite flat_map_app; apply in_or_app; auto|]. split; [exact A|]. split; [exact (sentfor_more _ _ _ _ _ S)|exact D].
  - rewrite Ed. unfold outs in *. rewrite flat_map_app, length_app. exact (Nat.lt_le_trans _ _ _ L (Nat.le_add_r _ _)).
Qed.

(** ** Rows of the observation *)
Lemma no_res408 (u : list xev) k : ~ Res408 (hx u) k.
Proof.
  intros (pre & z & prew & y & _ & _ & _ & Ew & Ky & _). cbn [hx hr bw] in Ew. assert (I : In y (map (grow u) (gens u))) by (rewrite Ew; apply in_or_app; right; left; reflexivity).
  apply in_map_iff in I as (g & <- & _). discriminate Ky.
Qed.
Lemma indexed_at {A} (l : list A) n a : nth_error l n = Some a -> In (n, a) (indexed l).
Proof. exact (indexed_of_nth l n a). Qed.
Lemma read_row (u : list xev) n y : nth_error (reads_in u) n = Some y ->
  In (Rd n (Some (rd_owner y)) (srcof (map (grow u) (gens u)) (rd_from y, rd_to y)) (rspv (cmeth u (rd_owner y)) (rd_rsp y))) (r (rsp (xone (hx u)))).
Proof.
  intros N. cbn [xone rsp xdir hx hr br bw bp r]. rewrite app_nil_r. apply in_map_iff. exists (n, rrow u y). split; [reflexivity|]. apply indexed_at. rewrite nth_error_map, N. reflexivity.
Qed.
Lemma write_row (u : list xev) n g : nth_error (gens u) n = Some g ->
  In (Wr (0, n) (Some (ri_group g)) (rspv (smeth u (ri_group g)) (ri_rsp g))) (w (rsp (xone (hx u)))).
Proof. intros N. cbn [xone rsp xdir hx hr bw w]. apply in_map_iff. exists (n, grow u g). split; [reflexivity|]. apply indexed_at. rewrite nth_error_map, N. reflexivity. Qed.
Lemma srcof_at (u : list xev) sp i : srcof (map (grow u) (gens u)) sp = Some i -> exists n g, i = (0, n) /\ nth_error (gens u) n = Some g /\ ri_span g = sp.
Proof.
  unfold srcof. destruct (find _ _) as [[n y]|] eqn:E; [|discriminate]. intros Q. injection Q as <-. apply find_some in E as [I S]. apply indexed_nth in I. cbn [fst snd] in *.
  rewrite nth_error_map in I. destruct (nth_error (gens u) n) as [g|] eqn:N; [|discriminate I]. injection I as <-. apply span_eqb_ok in S. exists n, g. auto.
Qed.
(** The two forwarding records say the same. *)
Lemma pairs_are (h : list (lev F)) i j : In (i, j) (fwd_pairs cd sd h) <-> SentFor cd sd (does_ F h) i 0 j.
Proof.
  unfold fwd_pairs, SentFor. rewrite in_flat_map. split.
  - intros (x & I & P). destruct (sd_src x) as [k|] eqn:Es; [|destruct P]. destruct (nth_error (holds (does_ F h)) k) as [[i' v]|] eqn:N; [|destruct P].
    destruct (Nat.eqb_spec (sd_conn x) 0) as [C|_]; [|destruct P]. destruct P as [P|[]]. injection P as -> <-. exists x, k, v. auto.
  - intros (x & k & v & I & C & E & Es & N). exists x. split; [exact I|]. rewrite Es, N, C. cbn. left. congruence.
Qed.

Variables (G : program F) (cu : ccfg) (su : scfg).

Theorem safe_sound (h : list (lev F)) s : LRun F G cu su jfresh h s -> TSafe J11 (hx2 cd sd h) -> ~ Misdelivered (does_ F h).
Proof.
  intros L (_ & Nc & Cm) (x & (k & hd & n & r & g & i & I & Np & V & Ig & Ag & Sf & D) & _). pose proof (l_erase _ _ _ _ _ _ _ L) as R. set (t := does_ F h) in *.
  destruct Cm as (_ & _ & Fw & Rw & _). cbn [hx2 frc] in Rw. unfold rel_whole in Rw. rewrite forallb_forall in Rw. specialize (Rw _ I). cbn [snd] in Rw.
  destruct (rel_of cd sd h (OfHand k)) as [s0|] eqn:Er; [|discriminate Rw]. pose proof Er as Er0. cbn [rel_of] in Er. unfold pick_src in Er. fold t in Er. rewrite Np in Er. unfold hand_src in Er. rewrite V in Er. fold t in Er.
  destruct (Nat.eqb_spec (h_conn hd) 0) as [C|_]; [|discriminate Er]. rewrite C in *.
  destruct (pick_read _ _ _ _ _ _ _ _ _ _ _ R Np V) as (e & fin & Nr). rewrite C in Nr. rewrite Nr in Er. cbn [rd_from rd_to] in Er. change (bw (hr (hopB cd sd h))) with (map (grow (up_ev 0 t)) (gens (up_ev 0 t))) in Er.
  destruct (srcof _ _) as [id|] eqn:Es; [|discriminate Er]. cbn in Er. injection Er as <-. destruct (srcof_at _ _ _ Es) as (n' & g' & -> & Ng & Sp).
  assert (g' = g) as ->. { apply (one_origin cd cu sd su G t s 0 g' g x k hd R (nth_error_In _ _ Ng) Ig Np I); [|congruence]. apply (f_equal fst) in Sp. cbn in Sp. congruence. }
  pose proof (read_row _ _ _ Nr) as Rr. cbn [rd_owner rd_from rd_to] in Rr. rewrite Es in Rr. pose proof (write_row _ _ _ Ng) as Wr_.
  assert (Eo : h_for hd = ri_group g).
  { destruct (Nat.eq_dec (h_for hd) (ri_group g)) as [E|E]; [exact E|exfalso]. apply Nc. left. right. split; [|intros k0 Q; destruct (no_res408 _ _ Q)]. left. right. left. left. eexists _, _. split; [exact Rr|]. split; [exact Wr_|]. split; [reflexivity|]. cbn. congruence. }
  apply In_nth_error in I as (m & Nm). assert (Na : nth_error (gens (down_ev t)) m = Some x) by exact (eq_trans (f_equal (fun l => nth_error l m) (eq_sym (h1_gives _ _ _ _ _ _ _ R))) (map_nth_error fst _ _ Nm)).
  assert (Rl : In ((0, m), Relayed (0, n')) (rel_list cd sd h)) by (unfold rel_list; apply in_flat_map; exists (m, (x, OfHand k)); split; [exact (indexed_at _ _ _ Nm)|]; cbn [fst snd]; rewrite Er0; left; reflexivity).
  apply Nc. do 3 right. left. split; [exact Fw|]. eexists _, (0, n'), _, (ri_group x), (h_for hd).
  split; [exact (write_row _ _ _ Na)|]. split; [reflexivity|]. split; [exact Rl|]. split; [exact Rr|]. split; [reflexivity|]. split; [reflexivity|].
  intros P. apply pairs_are in P. rewrite Eo in P. exact (D (sent_once cd cu sd su G _ _ _ _ _ _ R Sf P)).
Qed.
(** Safe at the end: at no moment before was anything misdelivered. *)
Corollary safe_prefixes (h h' : list (lev F)) s : LRun F G cu su jfresh (h ++ h') s -> TSafe J11 (hx2 cd sd (h ++ h')) -> ~ Misdelivered (does_ F h).
Proof. intros L S M. apply (safe_sound _ _ L S). rewrite does_app. exact (mis_stays _ _ M). Qed.
End Sound.
