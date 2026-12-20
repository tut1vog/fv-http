(** * INV101–INV109: the frame-level joint invariant

    INV101 [XInv]: the flow-control invariant [FInv] of the underlying
    [ESFlow] state, plus, per connection slot ([SlotX]):
    - the DATA frames on the wire are exactly the [ESFlow] frames in
      flight, with their payload length ([sx_sync]);
    - on a live connection, the receiver's field-block state followed by
      the frames on the wire is a contiguous sequence of field blocks
      that ends in the sender's state ([sx_wire]);
    - every frame on the wire, and every open field block, belongs to a
      stream of the current connection ([sx_own], [sx_so], [sx_ro]);
    - per stream ([StrOK]): what the receiver got followed by the
      stream's frames on the wire is what the sender sent ([so_fifo]);
      the sender's lifecycle is the automaton over what it sent
      ([so_ssp]); the sender is inside a field block exactly when the
      connection's open block is this stream's ([so_blk]); an open block
      on the receiver is a HEADERS frame and CONTINUATION frames at the
      end of what it got, and the fragments so far are theirs in order
      ([so_ropen]); unless the stream is marked bad, the message body is
      the content of the DATA frames received, in order ([so_body]).
    INV109: [xinv_init], [xinv_step], [xinv_run]. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require H2Frame.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESFlow INVFlow ESFrame.
Import ListNotations.

(** ** Lists of stream records *)

Lemma xfind_in l x y : xfind l x = Some y -> In y l /\ xkey y = x.
Proof.
  unfold xfind. intros H. apply find_some in H. split; [exact (proj1 H)|]. apply keyeq_iff. exact (proj2 H).
Qed.

Lemma xfind_some_iff l x : (exists y, xfind l x = Some y) <-> In x (map xkey l).
Proof.
  induction l as [|y l IH]; cbn; [split; [intros (? & ?); discriminate|intros []]|].
  destruct (keyeq (xkey y) x) eqn:E.
  - apply keyeq_iff in E. split; [intros _; left; exact E|intros _; eexists; reflexivity].
  - rewrite <- IH. split; [intros (z & Z); right; exists z; exact Z|].
    intros [Ex|(z & Z)]; [subst; rewrite keyeq_refl in E; discriminate|exists z; exact Z].
Qed.

Lemma xset_keys l x y' : xkey y' = x -> map xkey (xset l x y') = map xkey l.
Proof.
  intros K. unfold xset. rewrite map_map. apply map_ext. intros y. destruct (keyeq (xkey y) x) eqn:E; [|reflexivity].
  apply keyeq_iff in E. congruence.
Qed.

Lemma in_xset l x y' y0 : In y0 (xset l x y') -> y0 = y' \/ (In y0 l /\ xkey y0 <> x).
Proof.
  unfold xset. rewrite in_map_iff. intros (y & E & Hy). destruct (keyeq (xkey y) x) eqn:K; [left; congruence|].
  right. subst. split; [exact Hy|]. intros C. rewrite C, keyeq_refl in K. discriminate.
Qed.

Lemma xfind_keep l l' z y : map xkey l' = map xkey l -> xfind l z = Some y -> exists y', xfind l' z = Some y'.
Proof. intros K H. apply xfind_some_iff. rewrite K. apply xfind_some_iff. exists y. exact H. Qed.

Lemma xfind_app l m z y : xfind l z = Some y -> xfind (l ++ m) z = Some y.
Proof.
  unfold xfind. induction l as [|y0 l IH]; cbn; [discriminate|].
  destruct (keyeq (xkey y0) z); [exact (fun H => H)|exact IH].
Qed.

Lemma xfind_nodup l y z : NoDup (map xkey l) -> In y l -> xkey y = z -> xfind l z = Some y.
Proof.
  induction l as [|y0 l IH]; cbn; [intros _ []|]. intros N Hy K. inversion N as [|? ? Ni Nd]; subst.
  destruct Hy as [<-|Hy]; [rewrite keyeq_refl; reflexivity|].
  destruct (keyeq (xkey y0) (xkey y)) eqn:E; [|exact (IH Nd Hy eq_refl)].
  apply keyeq_iff in E. exfalso. apply Ni. rewrite E. apply in_map. exact Hy.
Qed.

Lemma key_eq3 (k g s k' g' s' : nat) : (k, g, s) = (k', g', s') <-> k = k' /\ g = g' /\ s = s'.
Proof. split; [intros H; injection H; auto|intros (-> & -> & ->); reflexivity]. Qed.

Lemma key_split (x : key) : x = (kslot x, kgen x, ksid x).
Proof. destruct x as ((?, ?), ?). reflexivity. Qed.

(** ** Field blocks on the receiver's side *)

Definition OpenBlk (sid : nat) (es : bool) (blk : list xframe) : Prop :=
  exists h cs fr p, blk = h :: cs /\ xk h = XHead fr false es p /\ xsid h = sid /\
    forall c, In c cs -> xsid c = sid /\ exists fr', xk c = XCont fr' false.

Lemma openblk_sfold sid es blk : OpenBlk sid es blk -> sfold SP0 blk = Some (SPBlk es).
Proof.
  intros (h & cs & fr & p & -> & Hh & _ & Hc). cbn. rewrite Hh. cbn.
  clear Hh. induction cs as [|c cs IH]; [reflexivity|]. cbn.
  destruct (Hc c (or_introl eq_refl)) as (_ & fr' & Kc). rewrite Kc. apply IH. intros c' I. apply Hc. right. exact I.
Qed.


(** ** What [ESFlow] steps do to the parts the frame layer looks at *)

Section Eff.
Context {Q R : Type}.
Variable lim : nat.

Definition gl (sl : slot) : nat * bool := (sgen sl, slive sl).

Record Same (k : nat) (g : list (ESFlow.frame R) -> list (ESFlow.frame R)) (a b : fstate Q R) : Prop := {
  sm_len : length (fcs b) = length (fcs a);
  sm_slot : forall j, option_map gl (slot_at b j) = option_map gl (slot_at a j);
  sm_keys : map wkey (wins b) = map wkey (wins a);
  sm_dq : forall j, option_map dq (fc_at b j) = option_map (fun c => if Nat.eqb j k then g (dq c) else dq c) (fc_at a j) }.

Lemma same_refl k a : Same k (fun l => l) a a.
Proof.
  split; auto. intros j. destruct (fc_at a j); [|reflexivity]. cbn. destruct (Nat.eqb j k); reflexivity.
Qed.

Lemma same_trans k g h a b c : Same k g a b -> Same k h b c -> Same k (fun l => h (g l)) a c.
Proof.
  intros [L1 S1 K1 D1] [L2 S2 K2 D2]. split.
  - congruence.
  - intros j. rewrite S2. apply S1.
  - congruence.
  - intros j. specialize (D1 j). specialize (D2 j). rewrite D2.
    destruct (fc_at b j) as [cb|], (fc_at a j) as [ca|]; cbn in *; try discriminate; [|reflexivity].
    injection D1 as D1. rewrite D1. destruct (Nat.eqb j k); reflexivity.
Qed.

Lemma same_ext k g h a b : (forall l, g l = h l) -> Same k g a b -> Same k h a b.
Proof.
  intros E [L S K Dq]. split; auto. intros j. rewrite Dq. destruct (fc_at a j); [|reflexivity]. cbn.
  destruct (Nat.eqb j k); [rewrite E|]; reflexivity.
Qed.

Lemma slots_same (a b : fstate Q R) :
  length (mslots (core (base b))) = length (mslots (core (base a))) ->
  (forall j sl, slot_at a j = Some sl -> exists sl', slot_at b j = Some sl' /\ sgen sl' = sgen sl /\ slive sl' = slive sl) ->
  forall j, option_map gl (slot_at b j) = option_map gl (slot_at a j).
Proof.
  intros L H j. destruct (slot_at a j) as [sl|] eqn:S.
  - destruct (H j sl S) as (sl' & -> & G & V). cbn. unfold gl. rewrite G, V. reflexivity.
  - unfold slot_at in *. apply nth_error_None in S. rewrite <- L in S. apply nth_error_None in S. rewrite S. reflexivity.
Qed.

Definition plain (e0 : tev Q R) : bool :=
  match e0 with TCore (MOpen _) | TCore (MStart _ _) | TDrop _ => false | _ => true end.

Lemma ft_same k a e0 b l : plain e0 = true -> fstep lim a (FT e0) = Some (b, l) -> Same k (fun x => x) a b.
Proof.
  intros P H. cbn -[tstep] in H. destruct (ft_ok a e0); [|discriminate].
  destruct (tstep lim (base a) e0) as [(b', l0)|] eqn:E; [|discriminate]. injection H as <- _.
  assert (Fc : ft_fcs a e0 = fcs a) by (destruct e0 as [[]| | | | |]; try discriminate; reflexivity).
  assert (Wn : ft_wins a e0 = wins a) by (destruct e0 as [[]| | | | |]; try discriminate; reflexivity).
  destruct (tstep_slot_live lim _ _ _ _ E) as (Ln & Sl). split; cbn [fcs wins].
  - rewrite Fc. reflexivity.
  - apply slots_same; [exact Ln|]. intros j sl S. destruct (Sl j sl S) as (sl' & S' & C).
    exists sl'. split; [exact S'|].
    destruct C as [(-> & _)|[(-> & _)|(_ & _ & G & V)]]; [discriminate|discriminate|auto].
  - rewrite Wn. reflexivity.
  - intros j. unfold fc_at. cbn [fcs]. rewrite Fc. destruct (nth_error (fcs a) j); [|reflexivity]. cbn.
    destruct (Nat.eqb j k); reflexivity.
Qed.

Lemma set_nth_dq k (c c' : fconn R) (cs : list (fconn R)) g j : nth_error cs k = Some c -> dq c' = g (dq c) ->
  option_map dq (nth_error (set_nth k c' cs) j) = option_map (fun c0 => if Nat.eqb j k then g (dq c0) else dq c0) (nth_error cs j).
Proof.
  intros C E. destruct (Nat.eq_dec j k) as [->|N].
  - rewrite (set_nth_eq _ _ _ _ C), C, Nat.eqb_refl. cbn. rewrite E. reflexivity.
  - rewrite set_nth_neq by congruence. apply Nat.eqb_neq in N. rewrite N. destruct (nth_error cs j); reflexivity.
Qed.

Lemma send_same a k sid n r fin b l : fstep lim a (FSend k sid n r fin) = Some (b, l) ->
  Same k (fun x => x ++ [mkF sid n r fin]) a b.
Proof.
  intros H. cbn in H. destruct (slot_at a k) as [sl|] eqn:S; [|discriminate]. destruct (fc_at a k) as [c|] eqn:C; [|discriminate].
  destruct (wfind _ _) as [w|]; [|discriminate]. destruct (_ && _); [|discriminate]. injection H as <- _.
  split; cbn [fcs wins base].
  - apply set_nth_length.
  - intros j. reflexivity.
  - apply wkey_wupd.
  - intros j. unfold fc_at. cbn [fcs]. apply (set_nth_dq k c _ _ (fun x => x ++ [mkF sid n r fin])); [exact C|reflexivity].
Qed.

Lemma recv_same a k b l : fstep lim a (FRecv k) = Some (b, l) -> Same k (@tl _) a b.
Proof.
  intros H. pose proof H as H0. cbn -[tstep] in H. destruct (slot_at a k) as [sl|] eqn:S; [|discriminate].
  destruct (fc_at a k) as [c|] eqn:C; [|discriminate]. destruct (dq c) as [|f rest] eqn:Dq; [discriminate|].
  destruct (tstep lim (base a) _) as [(b', l0)|] eqn:E; [|discriminate]. injection H as <- _.
  destruct (recv_base lim _ _ _ _ _ _ E) as (Ss & _). split; cbn [fcs wins base].
  - apply set_nth_length.
  - intros j. unfold slot_at. cbn [base]. rewrite Ss. reflexivity.
  - apply wkey_wupd.
  - intros j. unfold fc_at. cbn [fcs]. apply (set_nth_dq k c _ _ (@tl _)); [exact C|]. rewrite Dq. reflexivity.
Qed.

Lemma mopen_slot (a b : fstate Q R) j l sl c : fstep lim a (FT (TCore (MOpen j))) = Some (b, l) -> slot_at a j = Some sl ->
  fc_at a j = Some c ->
  slot_at b j = Some (mkSlot (S (sgen sl)) true 0) /\ fc_at b j = Some fresh /\ fcs b = set_nth j fresh (fcs a).
Proof.
  intros H S C. cbn -[mstep] in H. unfold slot_at in S.
  destruct (mstep lim (core (base a)) (MOpen j)) as [(c', l1)|] eqn:M; [|discriminate]. injection H as <- _.
  cbn in M. rewrite S in M. destruct (slive sl); [discriminate|]. injection M as <- _.
  unfold slot_at, fc_at. cbn. split; [exact (set_nth_eq _ _ _ _ S)|]. split; [exact (set_nth_eq _ _ _ _ C)|reflexivity].
Qed.

Lemma set_nth_dq_id k (c c' : fconn R) cs j : nth_error cs k = Some c -> dq c' = dq c ->
  option_map dq (nth_error (set_nth k c' cs) j) = option_map dq (nth_error cs j).
Proof.
  intros C E. destruct (Nat.eq_dec j k) as [->|N].
  - rewrite (set_nth_eq _ _ _ _ C), C. cbn. rewrite E. reflexivity.
  - rewrite set_nth_neq by congruence. reflexivity.
Qed.

Lemma fc_of_slot (a : fstate Q R) j sl : FInv lim a -> slot_at a j = Some sl -> exists c, fc_at a j = Some c.
Proof.
  intros I S. unfold fc_at. destruct (nth_error (fcs a) j) as [c|] eqn:C; [exists c; reflexivity|].
  apply nth_error_None in C. rewrite (fi_len _ _ I) in C. unfold slot_at in S. apply nth_error_None in C. congruence.
Qed.

Lemma ft_eff (a b : fstate Q R) e0 l : FInv lim a -> fstep lim a (FT e0) = Some (b, l) ->
  length (fcs b) = length (fcs a) /\
  forall j sl, slot_at a j = Some sl -> exists sl', slot_at b j = Some sl' /\
    ((e0 = TCore (MOpen j) /\ sgen sl' = S (sgen sl) /\ slive sl' = true /\ fc_at b j = Some fresh) \/
     (e0 = TDrop j /\ slive sl' = false /\ fc_at b j = Some fresh) \/
     (e0 <> TCore (MOpen j) /\ e0 <> TDrop j /\ sgen sl' = sgen sl /\ slive sl' = slive sl /\
      option_map dq (fc_at b j) = option_map dq (fc_at a j))).
Proof.
  intros I H. pose proof H as H0. cbn -[tstep] in H. destruct (ft_ok a e0); [|discriminate].
  destruct (tstep lim (base a) e0) as [(b', l0)|] eqn:E; [|discriminate]. injection H as <- _.
  destruct (tstep_slot_live lim _ _ _ _ E) as (Ln & Sl). split.
  { cbn. destruct e0 as [[]| | | | |]; try reflexivity; apply set_nth_length. }
  intros j sl S. destruct (fc_of_slot a j sl I S) as (c & C).
  destruct (Sl j sl S) as (sl' & S' & Cs). exists sl'. split; [exact S'|].
  destruct Cs as [(-> & Lv & _)|[(-> & Lv)|(N1 & N2 & G & V)]].
  - left. destruct (mopen_slot a _ j l sl c H0 S C) as (S2 & F2 & _). unfold slot_at in S2. cbn in S2.
    fold (slot_at (mkFS b' (ft_fcs a (TCore (MOpen j))) (ft_wins a (TCore (MOpen j)))) j) in S2.
    unfold slot_at in S', S2. cbn in S', S2. rewrite S' in S2. injection S2 as ->. cbn.
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact F2.
  - right. left. split; [reflexivity|]. split; [exact Lv|]. unfold fc_at. cbn. exact (set_nth_eq _ _ _ _ C).
  - right. right. do 4 (split; [assumption|]). unfold fc_at. cbn [fcs].
    destruct e0 as [[c0 q|j'|g k'|k' sid|k' sid r fin|k' sid|k']|k' sid|k' sid rf|k' L|k'|k' sid]; cbn; try reflexivity.
    + rewrite set_nth_neq; [reflexivity|]. intros ->. exact (N1 eq_refl).
    + rewrite set_nth_neq; [reflexivity|]. intros ->. exact (N2 eq_refl).
Qed.

Lemma upd_eff (a b : fstate Q R) e l : fstep lim a e = Some (b, l) ->
  (forall e0, e <> FT e0) -> (forall k sid n r fin, e <> FSend k sid n r fin) -> (forall k, e <> FRecv k) ->
  base b = base a /\ length (fcs b) = length (fcs a) /\ map wkey (wins b) = map wkey (wins a) /\
  forall j, option_map dq (fc_at b j) = option_map dq (fc_at a j).
Proof.
  intros H N1 N2 N3. destruct e as [e0|k sid n r fin|k|k u|k sid u|k v|k];
    [exfalso; exact (N1 e0 eq_refl)|exfalso; exact (N2 k sid n r fin eq_refl)|exfalso; exact (N3 k eq_refl)| | | |];
    cbn in H; destruct (slot_at a k) as [sl|]; try discriminate; destruct (fc_at a k) as [c|] eqn:C; try discriminate.
  - destruct (_ && _); [|discriminate]. injection H as <- _. cbn. split; [reflexivity|]. split; [apply set_nth_length|].
    split; [reflexivity|]. intros j. unfold fc_at. cbn. apply (set_nth_dq_id k c); [exact C|reflexivity].
  - destruct (wfind _ _); [|discriminate]. destruct (_ && _); [|discriminate]. injection H as <- _. cbn.
    split; [reflexivity|]. split; [apply set_nth_length|]. split; [apply wkey_wupd|].
    intros j. unfold fc_at. cbn. apply (set_nth_dq_id k c); [exact C|reflexivity].
  - destruct (_ && _); [|discriminate]. injection H as <- _. cbn. split; [reflexivity|]. split; [apply set_nth_length|].
    split; [apply wkey_wall|]. intros j. unfold fc_at. cbn. apply (set_nth_dq_id k c); [exact C|reflexivity].
  - destruct (slive sl); [|discriminate]. destruct (uq c) as [|[u|sid u|d] rest]; try discriminate.
    + destruct (Z.leb _ _); [|discriminate]. injection H as <- _. cbn. split; [reflexivity|]. split; [apply set_nth_length|].
      split; [reflexivity|]. intros j. unfold fc_at. cbn. apply (set_nth_dq_id k c); [exact C|reflexivity].
    + destruct (wfind _ _); [|discriminate]. destruct (Z.leb _ _); [|discriminate]. injection H as <- _. cbn.
      split; [reflexivity|]. split; [apply set_nth_length|]. split; [apply wkey_wupd|].
      intros j. unfold fc_at. cbn. apply (set_nth_dq_id k c); [exact C|reflexivity].
    + destruct (_ && _); [|discriminate]. injection H as <- _. cbn. split; [reflexivity|]. split; [apply set_nth_length|].
      split; [apply wkey_wall|]. intros j. unfold fc_at. cbn. apply (set_nth_dq_id k c); [exact C|reflexivity].
Qed.

Lemma ft_drop_eff (a b : fstate Q R) k l : FInv lim a -> fstep lim a (FT (TDrop k)) = Some (b, l) ->
  length (fcs b) = length (fcs a) /\ map wkey (wins b) = map wkey (wins a) /\
  (forall j sl, slot_at a j = Some sl -> j <> k -> exists sl', slot_at b j = Some sl' /\ sgen sl' = sgen sl /\
     slive sl' = slive sl /\ option_map dq (fc_at b j) = option_map dq (fc_at a j)) /\
  (forall sl', slot_at b k = Some sl' -> slive sl' = false /\ fc_at b k = Some fresh).
Proof.
  intros I H. destruct (ft_eff a b _ l I H) as (Ln & Sl). split; [exact Ln|].
  split. { cbn -[tstep] in H. destruct (tstep lim (base a) _) as [(b', l0)|]; [|discriminate]. injection H as <- _. reflexivity. }
  split.
  - intros j sl S N. destruct (Sl j sl S) as (sl' & S' & [(E & _)|[(E & _)|(_ & _ & G & V & Dq)]]);
      [discriminate|injection E as ->; contradiction|]. exists sl'. auto.
  - intros sl' S'. assert (Hs : exists sl, slot_at a k = Some sl).
    { destruct (slot_at a k) as [sl|] eqn:S; [exists sl; reflexivity|]. exfalso.
      cbn -[tstep] in H. destruct (tstep lim (base a) _) as [(b', l0)|] eqn:E; [|discriminate]. injection H as <- _.
      destruct (tstep_slot_live lim _ _ _ _ E) as (Ln2 & _). unfold slot_at in S, S'. cbn in S'.
      apply nth_error_None in S. rewrite <- Ln2 in S. apply nth_error_None in S. congruence. }
    destruct Hs as (sl & S). destruct (Sl k sl S) as (sl0 & S0 & [(E & _)|[(_ & Lv & F)|(_ & N & _)]]);
      [discriminate| |exfalso; exact (N eq_refl)]. rewrite S' in S0. injection S0 as <-. auto.
Qed.

End Eff.

(** ** The invariant *)

Section Inv.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.

Definition fifo (xc : xconn D) (y : xstr) : Prop :=
  got y ++ filter (fun f => Nat.eqb (xsid f) (ksid (xkey y))) (wq xc) = sent y.

Record StrOK (xc : xconn D) (y : xstr) : Prop := {
  so_fifo : fifo xc y;
  so_sid : forall f, In f (sent y) -> xsid f = ksid (xkey y);
  so_ssp : sfold SP0 (sent y) = Some (ssp y);
  so_blk : (exists es, ssp y = SPBlk es) <-> sopen xc = H2Frame.CExpect (ksid (xkey y));
  so_ropen : forall es acc, ropen xc = Some (ksid (xkey y), es, acc) ->
      exists pre blk, got y = pre ++ blk /\ sfold SP0 pre = Some SP0 /\ OpenBlk (ksid (xkey y)) es blk /\
        acc = concat (map frag blk);
  so_body : rp y <> RBad -> mbody (racc y) = concat (map dcon (got y)) }.

Record SlotX (ys : list xstr) (fc : option (fconn piece)) (k : nat) (sl : slot) (xc : xconn D) : Prop := {
  sx_sync : forall c, fc = Some c -> dq c = map toflow (filter isdata (wq xc));
  sx_wire : slive sl = true -> cscan (rst xc) (wq xc) = Some (sopen xc);
  sx_own : slive sl = true -> forall f, In f (wq xc) -> exists y, xfind ys (k, sgen sl, xsid f) = Some y;
  sx_so : slive sl = true -> forall s0, sopen xc = H2Frame.CExpect s0 -> exists y, xfind ys (k, sgen sl, s0) = Some y;
  sx_ro : slive sl = true -> forall s0 es acc, ropen xc = Some (s0, es, acc) -> exists y, xfind ys (k, sgen sl, s0) = Some y;
  sx_str : slive sl = true -> forall y, In y ys -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl -> StrOK xc y }.

Record XInv (s : xstate Q D) : Prop := {
  xi_f : FInv lim (fl s);
  xi_len : length (xcs s) = length (fcs (fl s));
  xi_keys : map xkey (xss s) = map wkey (wins (fl s));
  xi_slot : forall k sl xc, slot_at (fl s) k = Some sl -> nth_error (xcs s) k = Some xc ->
      SlotX (xss s) (fc_at (fl s) k) k sl xc }.


Lemma slotx_keep (ys ys' : list xstr) (fc fc' : option (fconn piece)) k sl sl' (xc : xconn D) :
  SlotX ys fc k sl xc -> sgen sl' = sgen sl -> slive sl' = slive sl ->
  option_map dq fc' = option_map dq fc ->
  (forall z y, xfind ys z = Some y -> exists y', xfind ys' z = Some y') ->
  (slive sl = true -> forall y, In y ys' -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl -> In y ys \/ StrOK xc y) ->
  SlotX ys' fc' k sl' xc.
Proof.
  intros [Sy Wi Ow So Ro St] G V Dq Fk Ys. split.
  - intros c' C'. rewrite C' in Dq. destruct fc as [c|]; [|discriminate]. cbn in Dq. injection Dq as Dq. rewrite Dq. exact (Sy c eq_refl).
  - rewrite V. exact Wi.
  - rewrite V, G. intros L f Hf. destruct (Ow L f Hf) as (y & Y). exact (Fk _ _ Y).
  - rewrite V, G. intros L s0 E. destruct (So L s0 E) as (y & Y). exact (Fk _ _ Y).
  - rewrite V, G. intros L s0 es acc E. destruct (Ro L s0 es acc E) as (y & Y). exact (Fk _ _ Y).
  - rewrite V, G. intros L y Hy K1 K2. destruct (Ys L y Hy K1 K2) as [Hy0|Ok]; [exact (St L y Hy0 K1 K2)|exact Ok].
Qed.

Lemma slotx_dead (ys : list xstr) (fc : option (fconn piece)) k sl (xc : xconn D) :
  slive sl = false -> (forall c, fc = Some c -> dq c = map toflow (filter isdata (wq xc))) -> SlotX ys fc k sl xc.
Proof. intros L Sy. split; auto; rewrite L; discriminate. Qed.

Lemma slotx_fresh (ys : list xstr) k sl : (forall y, In y ys -> kslot (xkey y) = k -> kgen (xkey y) <> sgen sl) ->
  SlotX ys (Some fresh) k sl (xc0 d0).
Proof.
  intros N. split.
  - intros c E. injection E as <-. reflexivity.
  - reflexivity.
  - intros _ f [].
  - discriminate.
  - discriminate.
  - intros _ y Hy K1 K2. exfalso. exact (N y Hy K1 K2).
Qed.

Lemma nodup_app_disj {A} (l m : list A) a : NoDup (l ++ m) -> In a l -> In a m -> False.
Proof.
  induction l as [|b l IH]; cbn; intros N H1 H2; [exact H1|]. inversion N as [|? ? Nb Nl]; subst.
  destruct H1 as [<-|H1]; [apply Nb; apply in_or_app; right; exact H2|exact (IH Nl H1 H2)].
Qed.

Lemma filter_none {A} (p : A -> bool) l : (forall a, In a l -> p a = false) -> filter p l = [].
Proof. induction l as [|a l IH]; cbn; intros H; [reflexivity|]. rewrite (H a (or_introl eq_refl)). apply IH. auto. Qed.

(** A new stream: nothing of it is on the wire or open. *)
Lemma strok_new (ys : list xstr) fc k sl (xc : xconn D) x : SlotX ys fc k sl xc -> slive sl = true ->
  x = (k, sgen sl, ksid x) -> ~ In x (map xkey ys) -> StrOK xc (xs0 x).
Proof.
  intros [_ _ Ow So Ro _] L Ex Nx. assert (Nf : forall s0 y, xfind ys (k, sgen sl, s0) = Some y -> s0 <> ksid x).
  { intros s0 y Y E. apply Nx. apply xfind_some_iff. exists y. rewrite Ex, <- E. exact Y. }
  split; cbn [xkey sent got ssp rp racc xs0].
  - unfold fifo. cbn. apply filter_none. intros f Hf. destruct (Ow L f Hf) as (y & Y). apply Nat.eqb_neq. exact (Nf _ _ Y).
  - intros f [].
  - reflexivity.
  - split; [intros (es & E); discriminate|]. intros E. destruct (So L _ E) as (y & Y). exfalso. exact (Nf _ _ Y eq_refl).
  - intros es acc E. destruct (Ro L _ _ _ E) as (y & Y). exfalso. exact (Nf _ _ Y eq_refl).
  - intros _. reflexivity.
Qed.

Lemma xinv_nodup s : XInv s -> NoDup (map xkey (xss s)).
Proof. intros I. rewrite (xi_keys _ I). exact (finv_nodup lim _ (xi_f _ I)). Qed.

(** Every stream record belongs to a generation not newer than its slot's. *)
Lemma xinv_gen s y : XInv s -> In y (xss s) -> exists sl, slot_at (fl s) (kslot (xkey y)) = Some sl /\ kgen (xkey y) <= sgen sl.
Proof.
  intros I Hy. assert (Hk : In (xkey y) (map skey (mstr (core (base (fl s)))))).
  { rewrite <- (fi_keys _ _ (xi_f _ I)), <- (xi_keys _ I). apply in_map. exact Hy. }
  apply in_map_iff in Hk. destruct Hk as (t & Et & Ht).
  destruct (mi_slot _ _ (ti_core _ _ (fi_t _ _ (xi_f _ I))) t Ht) as (sl & Sl & G).
  exists sl. rewrite <- Et. split; [exact Sl|lia].
Qed.

(** ** INV109: initial states *)

Theorem xinv_init s : XInit d0 s -> XInv s.
Proof.
  intros (Fi & Xc & Xs). pose proof (finv_init lim _ Fi) as I. destruct Fi as (_ & Fc & W). split.
  - exact I.
  - rewrite Xc, length_map. reflexivity.
  - rewrite Xs, W. reflexivity.
  - intros k sl xc S X. rewrite Xc, nth_error_map in X. destruct (nth_error (fcs (fl s)) k) as [c|] eqn:C; [|discriminate].
    injection X as <-.
    assert (Fk : fc_at (fl s) k = Some fresh).
    { unfold fc_at. rewrite C. rewrite Fc, nth_error_map in C. destruct (nth_error _ k); [|discriminate]. injection C as <-. reflexivity. }
    rewrite Fk. apply slotx_fresh. rewrite Xs. intros y [].
Qed.

(** ** INV109: lifted events *)

Definition resets (e0 : fev Q piece) (j : nat) : bool :=
  match e0 with FT (TCore (MOpen k)) | FT (TDrop k) => Nat.eqb k j | _ => false end.

Lemma lift_xcs_nth s e0 j : nth_error (lift_xcs d0 s e0) j =
  if resets e0 j then match nth_error (xcs s) j with Some _ => Some (xc0 d0) | None => None end else nth_error (xcs s) j.
Proof.
  unfold lift_xcs, resets.
  destruct e0 as [[[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]| | | | | |]; try reflexivity.
  - destruct (Nat.eqb k j) eqn:E.
    + apply Nat.eqb_eq in E. subst. destruct (nth_error (xcs s) j) as [xc|] eqn:X.
      * exact (set_nth_eq _ _ _ _ X).
      * apply nth_error_None. rewrite set_nth_length. apply nth_error_None. exact X.
    + apply Nat.eqb_neq in E. apply set_nth_neq. exact E.
  - destruct (Nat.eqb k j) eqn:E.
    + apply Nat.eqb_eq in E. subst. destruct (nth_error (xcs s) j) as [xc|] eqn:X.
      * exact (set_nth_eq _ _ _ _ X).
      * apply nth_error_None. rewrite set_nth_length. apply nth_error_None. exact X.
    + apply Nat.eqb_neq in E. apply set_nth_neq. exact E.
Qed.

Lemma lift_slot (a b : fstate Q piece) e0 l : FInv lim a -> fstep lim a e0 = Some (b, l) ->
  (forall k sid n r fin, e0 <> FSend k sid n r fin) -> (forall k, e0 <> FRecv k) ->
  length (fcs b) = length (fcs a) /\
  (forall j sl', slot_at b j = Some sl' -> exists sl, slot_at a j = Some sl) /\
  forall j sl, slot_at a j = Some sl -> exists sl', slot_at b j = Some sl' /\
    ((resets e0 j = true /\ fc_at b j = Some fresh /\ (slive sl' = false \/ (slive sl' = true /\ sgen sl' = S (sgen sl)))) \/
     (resets e0 j = false /\ sgen sl' = sgen sl /\ slive sl' = slive sl /\ option_map dq (fc_at b j) = option_map dq (fc_at a j))).
Proof.
  intros I H N1 N2. destruct e0 as [e1| | | | | |]; [| exfalso; eapply N1; reflexivity | exfalso; eapply N2; reflexivity | | | |].
  - destruct (ft_eff lim a b e1 l I H) as (Ln & Sl).
    assert (Ls : length (mslots (core (base b))) = length (mslots (core (base a)))).
    { cbn -[tstep] in H. destruct (ft_ok a e1); [|discriminate]. destruct (tstep lim (base a) e1) as [(b', l0)|] eqn:E; [|discriminate].
      injection H as <- _. exact (proj1 (tstep_slot_live lim _ _ _ _ E)). }
    split; [exact Ln|]. split.
    { intros j sl' S'. unfold slot_at in *. destruct (nth_error (mslots (core (base a))) j) as [sl|] eqn:S; [exists sl; reflexivity|].
      apply nth_error_None in S. rewrite <- Ls in S. apply nth_error_None in S. congruence. }
    intros j sl S. destruct (Sl j sl S) as (sl' & S' & C). exists sl'. split; [exact S'|].
    destruct C as [(-> & G & V & F)|[(-> & V & F)|(M & Dr & G & V & Dq)]].
    + left. cbn. rewrite Nat.eqb_refl. auto.
    + left. cbn. rewrite Nat.eqb_refl. auto.
    + right. split; [|auto]. cbn. destruct e1 as [[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]; try reflexivity.
      * apply Nat.eqb_neq. intros ->. exact (M eq_refl).
      * apply Nat.eqb_neq. intros ->. exact (Dr eq_refl).
  - destruct (upd_eff lim a b _ l H) as (Bs & Ln & _ & Dq); try (intros; discriminate). split; [exact Ln|]. split.
    { intros j sl' S'. unfold slot_at in *. rewrite Bs in S'. exists sl'. exact S'. }
    intros j sl S. exists sl. unfold slot_at in *. rewrite Bs. split; [exact S|]. right. auto.
  - destruct (upd_eff lim a b _ l H) as (Bs & Ln & _ & Dq); try (intros; discriminate). split; [exact Ln|]. split.
    { intros j sl' S'. unfold slot_at in *. rewrite Bs in S'. exists sl'. exact S'. }
    intros j sl S. exists sl. unfold slot_at in *. rewrite Bs. split; [exact S|]. right. auto.
  - destruct (upd_eff lim a b _ l H) as (Bs & Ln & _ & Dq); try (intros; discriminate). split; [exact Ln|]. split.
    { intros j sl' S'. unfold slot_at in *. rewrite Bs in S'. exists sl'. exact S'. }
    intros j sl S. exists sl. unfold slot_at in *. rewrite Bs. split; [exact S|]. right. auto.
  - destruct (upd_eff lim a b _ l H) as (Bs & Ln & _ & Dq); try (intros; discriminate). split; [exact Ln|]. split.
    { intros j sl' S'. unfold slot_at in *. rewrite Bs in S'. exists sl'. exact S'. }
    intros j sl S. exists sl. unfold slot_at in *. rewrite Bs. split; [exact S|]. right. auto.
Qed.

Lemma lift_keys (s : xstate Q D) e0 b l : fstep lim (fl s) e0 = Some (b, l) ->
  (forall k sid n r fin, e0 <> FSend k sid n r fin) -> (forall k, e0 <> FRecv k) ->
  map wkey (wins b) = map wkey (wins (fl s)) ++ map xkey (xnew s e0).
Proof.
  intros H N1 N2. destruct e0 as [e1| | | | | |]; [| exfalso; eapply N1; reflexivity | exfalso; eapply N2; reflexivity | | | |];
    try (destruct (upd_eff lim (fl s) b _ l H) as (_ & _ & K & _); try (intros; discriminate); rewrite K; cbn; rewrite app_nil_r; reflexivity).
  cbn -[tstep] in H. destruct (ft_ok (fl s) e1); [|discriminate]. destruct (tstep lim (base (fl s)) e1) as [(b', l0)|]; [|discriminate].
  injection H as <- _. cbn [wins].
  destruct e1 as [[c0 q|k|g k|k sid|k sid r fin|k sid|k]|k sid|k sid rf|k L|k|k sid]; cbn; try (rewrite app_nil_r; reflexivity).
  destruct (slot_at (fl s) k) as [sl|]; [|rewrite app_nil_r; reflexivity].
  destruct (fc_at (fl s) k) as [c|]; [|rewrite app_nil_r; reflexivity]. rewrite map_app. reflexivity.
Qed.

Theorem xinv_lift (s : xstate Q D) e0 b l : XInv s -> lift_ok s e0 = true -> fstep lim (fl s) e0 = Some (b, l) ->
  XInv (mkXst b (lift_xcs d0 s e0) (xss s ++ xnew s e0)).
Proof.
  intros I Ok H.
  assert (N1 : forall k sid n r fin, e0 <> FSend k sid n r fin) by (intros; intros ->; discriminate).
  assert (N2 : forall k, e0 <> FRecv k) by (intros; intros ->; discriminate).
  pose proof (finv_step lim _ _ _ _ (xi_f _ I) H) as I'.
  destruct (lift_slot _ _ _ _ (xi_f _ I) H N1 N2) as (Ln & Back & Sl).
  pose proof (lift_keys s e0 b l H N1 N2) as Kw.
  assert (Nd : NoDup (map xkey (xss s) ++ map xkey (xnew s e0))).
  { rewrite (xi_keys _ I), <- Kw. exact (finv_nodup lim _ I'). }
  split; cbn [fl xcs xss].
  - exact I'.
  - unfold lift_xcs. destruct e0 as [[[]| | | | |]| | | | | |]; try (rewrite (xi_len _ I), Ln; reflexivity); rewrite set_nth_length, (xi_len _ I), Ln; reflexivity.
  - rewrite map_app, (xi_keys _ I), Kw. reflexivity.
  - intros j sl' xc' S' X'. destruct (Back j sl' S') as (sl & S).
    destruct (Sl j sl S) as (sl2 & S2 & C). rewrite S' in S2. injection S2 as <-.
    rewrite lift_xcs_nth in X'.
    destruct (nth_error (xcs s) j) as [xc|] eqn:X; [|destruct (resets e0 j); discriminate].
    pose proof (xi_slot _ I j sl xc S X) as Ox.
    destruct C as [(R & F & [V|(V & G)])|(R & G & V & Dq)]; rewrite R in X'.
    + injection X' as <-. apply slotx_dead; [exact V|]. intros c E. rewrite F in E. injection E as <-. reflexivity.
    + injection X' as <-. rewrite F. apply slotx_fresh. intros y Hy K1 K2.
      assert (Ny : xnew s e0 = []).
      { unfold resets in R. destruct e0 as [[[]| | | | |]| | | | | |]; try discriminate; reflexivity. }
      rewrite Ny, app_nil_r in Hy. destruct (xinv_gen s y I Hy) as (sl0 & S0 & Le). rewrite K1, S in S0.
      injection S0 as <-. lia.
    + injection X' as <-. apply (slotx_keep (xss s) _ (fc_at (fl s) j) _ j sl); auto.
      * intros z y Y. exists y. apply xfind_app. exact Y.
      * intros L y Hy K1 K2. apply in_app_or in Hy. destruct Hy as [Hy|Hy]; [left; exact Hy|right].
        assert (Hx : In (xkey y) (map xkey (xnew s e0))) by (apply in_map; exact Hy).
        destruct e0 as [[[c0 q|k|g k|k sid|k sid r fin|k sid|k]| | | | |]| | | | | |]; cbn in Hy; try contradiction.
        destruct (slot_at (fl s) k) as [slk|] eqn:Sk; [|contradiction]. destruct (fc_at (fl s) k) as [ck|]; [|contradiction].
        destruct Hy as [<-|[]]. cbn in K1, K2. subst k. rewrite S in Sk. injection Sk as <-.
        apply (strok_new (xss s) (fc_at (fl s) j) j sl xc); [exact Ox|exact L|reflexivity|].
        intros Hin. exact (nodup_app_disj _ _ _ Nd Hin Hx).
Qed.

(** ** INV109: sending *)

Lemma cstep_expect st f s0 : cstep st f = Some (H2Frame.CExpect s0) -> s0 = xsid f.
Proof.
  destruct st as [|s]; destruct f as [sid [fr eh es p|fr eh|d es p]]; cbn; try discriminate.
  - destruct eh; intros H; inversion H; congruence.
  - destruct (Nat.eqb sid s) eqn:E; [|discriminate]. apply Nat.eqb_eq in E. destruct eh; intros H; inversion H; congruence.
Qed.

Lemma blk_step p st f p' st' sid : xsid f = sid -> ((exists es, p = SPBlk es) <-> st = H2Frame.CExpect sid) ->
  cstep st f = Some st' -> sauto p f = Some p' -> ((exists es, p' = SPBlk es) <-> st' = H2Frame.CExpect sid).
Proof.
  intros Sid Iff C A. destruct f as [fs [fr eh es pd|fr eh|d es pd]]; cbn in Sid; subst fs;
    destruct p as [|b|]; destruct st as [|s]; cbn in C, A; try discriminate.
  - destruct eh; injection C as <-; injection A as <-.
    + destruct es; split; [intros (? & ?); discriminate|discriminate|intros (? & ?); discriminate|discriminate].
    + split; [reflexivity|intros _; eexists; reflexivity].
  - assert (Es : s = sid) by (assert (H : H2Frame.CExpect s = H2Frame.CExpect sid) by (apply Iff; eexists; reflexivity); injection H; auto).
    subst s. rewrite Nat.eqb_refl in C. destruct eh; injection C as <-; injection A as <-.
    + destruct b; split; [intros (? & ?); discriminate|discriminate|intros (? & ?); discriminate|discriminate].
    + split; [reflexivity|intros _; eexists; reflexivity].
  - injection C as <-. injection A as <-. destruct es; split; [intros (? & ?); discriminate|discriminate|intros (? & ?); discriminate|discriminate].
Qed.

Lemma filter_sid_app (l : list xframe) f sid : xsid f = sid ->
  filter (fun g => Nat.eqb (xsid g) sid) (l ++ [f]) = filter (fun g => Nat.eqb (xsid g) sid) l ++ [f].
Proof. intros E. rewrite filter_app. cbn. rewrite E, Nat.eqb_refl. reflexivity. Qed.

Lemma filter_sid_app_other (l : list xframe) f sid : xsid f <> sid ->
  filter (fun g => Nat.eqb (xsid g) sid) (l ++ [f]) = filter (fun g => Nat.eqb (xsid g) sid) l.
Proof. intros E. rewrite filter_app. cbn. apply Nat.eqb_neq in E. rewrite E, app_nil_r. reflexivity. Qed.

Lemma strok_send (xc : xconn D) y f st' p' : StrOK xc y -> xsid f = ksid (xkey y) ->
  cstep (sopen xc) f = Some st' -> sauto (ssp y) f = Some p' ->
  StrOK (mkXC (wq xc ++ [f]) st' (ropen xc) (rdec xc)) (mkXS (xkey y) p' (sent y ++ [f]) (got y) (rp y) (racc y)).
Proof.
  intros [Fi Sd Sp Bl Ro Bo] Sid C A. split; cbn [xkey sent got ssp rp racc wq sopen ropen].
  - unfold fifo in *. cbn. rewrite filter_sid_app by exact Sid. rewrite app_assoc, Fi. reflexivity.
  - intros g Hg. apply in_app_or in Hg. destruct Hg as [Hg|[<-|[]]]; [exact (Sd g Hg)|exact Sid].
  - rewrite sfold_app, Sp. cbn. rewrite A. reflexivity.
  - exact (blk_step _ _ _ _ _ _ Sid Bl C A).
  - exact Ro.
  - exact Bo.
Qed.

Lemma strok_send_other (xc : xconn D) y f st' : StrOK xc y -> xsid f <> ksid (xkey y) ->
  cstep (sopen xc) f = Some st' -> StrOK (mkXC (wq xc ++ [f]) st' (ropen xc) (rdec xc)) y.
Proof.
  intros [Fi Sd Sp Bl Ro Bo] Sid C. split; cbn [wq sopen ropen]; auto.
  - unfold fifo in *. cbn. rewrite filter_sid_app_other by exact Sid. exact Fi.
  - split.
    + intros Hb. exfalso. apply Bl in Hb. rewrite Hb in C. destruct f as [fs [fr eh es pd|fr eh|d es pd]]; cbn in C, Sid; try discriminate.
      apply Nat.eqb_neq in Sid. rewrite Sid in C. discriminate.
    + intros E. rewrite E in C. apply cstep_expect in C. exfalso. exact (Sid (eq_sym C)).
Qed.

Lemma send_fes_same (a b : fstate Q piece) k f ls : frun lim a (send_fes k f) = Some (b, ls) ->
  Same k (fun l => l ++ (if isdata f then [toflow f] else [])) a b.
Proof.
  unfold send_fes. destruct (isdata f).
  - cbn -[fstep]. destruct (fstep lim a _) as [(b1, l1)|] eqn:E; [|discriminate]. intros H. injection H as <- _.
    exact (send_same lim a k _ _ _ _ _ _ E).
  - cbn. intros H. injection H as <- _. apply (same_ext k (fun l => l)); [intros; rewrite app_nil_r; reflexivity|apply same_refl].
Qed.

Lemma slot_same (a b : fstate Q piece) k g j sl' : Same k g a b -> slot_at b j = Some sl' ->
  exists sl, slot_at a j = Some sl /\ sgen sl' = sgen sl /\ slive sl' = slive sl.
Proof.
  intros Sm S'. pose proof (sm_slot k g a b Sm j) as E. rewrite S' in E.
  destruct (slot_at a j) as [sl|]; [|discriminate]. cbn in E. injection E as G V. exists sl. auto.
Qed.

Theorem xinv_send (s : xstate Q D) k f s' l : XInv s -> xsend lim s k f = Some (s', l) -> XInv s'.
Proof.
  intros I H. unfold xsend in H. destruct (slot_at (fl s) k) as [sl|] eqn:S; [|discriminate].
  destruct (nth_error (xcs s) k) as [xc|] eqn:X; [|discriminate].
  destruct (xfind (xss s) (k, sgen sl, xsid f)) as [y|] eqn:Y; [|discriminate].
  destruct (H2Frame.cont_step (sopen xc) (xwire f)) as [st'|] eqn:C; [|discriminate]. rewrite cont_xwire in C.
  destruct (sauto (ssp y) f) as [p'|] eqn:A; [|discriminate].
  destruct (slive sl && sendable (base (fl s)) (k, sgen sl, xsid f)) eqn:G; [|discriminate]. apply andb_true_iff in G. destruct G as [L _].
  destruct (frun lim (fl s) (send_fes k f)) as [(f', ls)|] eqn:F; [|discriminate]. injection H as <- _.
  pose proof (send_fes_same _ _ _ _ _ F) as Sm. destruct (xfind_in _ _ _ Y) as (Hy & Ky).
  set (x := (k, sgen sl, xsid f)) in *.
  set (y' := mkXS (xkey y) p' (sent y ++ [f]) (got y) (rp y) (racc y)).
  assert (Ky' : xkey y' = x) by exact Ky.
  pose proof (xi_slot _ I k sl xc S X) as Ox.
  split; cbn [fl xcs xss].
  - exact (finv_run lim _ _ _ _ (xi_f _ I) F).
  - rewrite set_nth_length, (xi_len _ I). symmetry. exact (sm_len _ _ _ _ Sm).
  - rewrite (xset_keys _ _ _ Ky'), (xi_keys _ I). symmetry. exact (sm_keys _ _ _ _ Sm).
  - intros j sl2 xc2 S2 X2. destruct (slot_same _ _ _ _ _ _ Sm S2) as (slj & Sj & Gj & Vj).
    pose proof (sm_dq _ _ _ _ Sm j) as Dq.
    destruct (Nat.eq_dec j k) as [->|N].
    + rewrite S in Sj. injection Sj as <-. rewrite (set_nth_eq _ _ _ _ X) in X2. injection X2 as <-.
      destruct Ox as [Sy Wi Ow So Ro St]. split; rewrite ?Vj, ?Gj.
      * intros c' C'. rewrite C', Nat.eqb_refl in Dq. destruct (fc_at (fl s) k) as [c|]; [|discriminate]. cbn in Dq.
        injection Dq as Dq. rewrite Dq, (Sy c eq_refl). cbn. rewrite filter_app, map_app. unfold isdata at 2.
        destruct f as [fs [fr eh es pd|fr eh|d es pd]]; reflexivity.
      * intros _. cbn. unfold rst in *. cbn. rewrite cscan_app, (Wi L). cbn. rewrite C. reflexivity.
      * intros _ g Hg. cbn in Hg. apply in_app_or in Hg. destruct Hg as [Hg|[<-|[]]].
        -- destruct (Ow L g Hg) as (y0 & Y0). eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y0].
        -- eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y].
      * intros _ s0 E. cbn in E. rewrite E in C. apply cstep_expect in C. subst s0.
        eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y].
      * intros _ s0 es acc E. destruct (Ro L s0 es acc E) as (y0 & Y0).
        eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y0].
      * intros _ y0 Hy0 K1 K2. apply in_xset in Hy0. destruct Hy0 as [->|(Hy0 & Nk)].
        -- apply strok_send; [|unfold y'; rewrite Ky; reflexivity|exact C|exact A].
           apply (St L y Hy); rewrite Ky; reflexivity.
        -- apply strok_send_other; [exact (St L y0 Hy0 K1 K2)| |exact C].
           intros E. apply Nk. rewrite (key_split (xkey y0)), K1, K2, <- E. reflexivity.
    + rewrite set_nth_neq in X2 by congruence. pose proof (xi_slot _ I j slj xc2 Sj X2) as Oj.
      apply (slotx_keep (xss s) _ (fc_at (fl s) j) _ j slj); auto.
      * rewrite Dq. destruct (fc_at (fl s) j); [|reflexivity]. cbn. apply Nat.eqb_neq in N. rewrite N. reflexivity.
      * intros z y0 Y0. eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y0].
      * intros _ y0 Hy0 K1 K2. apply in_xset in Hy0. destruct Hy0 as [->|(Hy0 & _)]; [|left; exact Hy0].
        exfalso. apply N. rewrite <- K1. unfold y'. cbn. rewrite Ky. reflexivity.
Qed.

(** ** INV109: receiving *)

Lemma on_block_ok k sid y es fs fes r' m' dl ml : @on_block Q info k sid y es fs = (fes, r', m', dl, ml) ->
  (fes = [FT (TRstLocal k sid)] \/ exists p fin, fes = [FT (TCore (MResp k sid p fin))]) /\
  (r' <> RBad -> rp y <> RBad /\ mbody m' = mbody (racc y)).
Proof.
  unfold on_block. destruct (rp y) eqn:Rp.
  - destruct (info fs); [destruct es|]; intros H; injection H as <- <- <- <- <-.
    + split; [left; reflexivity|]. intros N. exfalso. apply N. reflexivity.
    + split; [right; eexists; eexists; reflexivity|]. intros _. split; [discriminate|reflexivity].
    + split; [right; eexists; eexists; reflexivity|]. intros _. split; [discriminate|reflexivity].
  - destruct (es && _); intros H; injection H as <- <- <- <- <-.
    + split; [right; eexists; eexists; reflexivity|]. intros _. split; [discriminate|reflexivity].
    + split; [left; reflexivity|]. intros N. exfalso. apply N. reflexivity.
  - intros H; injection H as <- <- <- <- <-. split; [left; reflexivity|]. intros N. exfalso. apply N. reflexivity.
  - intros H; injection H as <- <- <- <- <-. split; [left; reflexivity|]. intros N. exfalso. apply N. reflexivity.
Qed.

Lemma on_data_ok k sid y d es fes r' m' dl ml : @on_data Q k sid y d es = (fes, r', m', dl, ml) ->
  (fes = [FRecv k] \/ fes = [FT (TRstLocal k sid); FRecv k]) /\
  (r' <> RBad -> rp y <> RBad /\ mbody m' = mbody (racc y) ++ d).
Proof.
  unfold on_data. destruct (rp y) eqn:Rp; intros H; injection H as <- <- <- <- <-.
  1, 3, 4: split; [right; reflexivity|]; intros N; exfalso; apply N; reflexivity.
  split; [left; reflexivity|]. intros _. split; [discriminate|reflexivity].
Qed.

Lemma rout_ok late k (xc : xconn D) y f fes ro' d' r' m' dl ml blk :
  @rout Q D dec info late k xc y f = ROk fes ro' d' r' m' dl ml blk ->
  ro' = fst (rnext xc f) /\
  ((isdata f = true /\ (fes = [FRecv k] \/ fes = [FT (TRstLocal k (xsid f)); FRecv k])) \/
   (isdata f = false /\ (fes = [] \/ fes = [FT (TRstLocal k (xsid f))] \/
                         exists p fin, fes = [FT (TCore (MResp k (xsid f) p fin))]))) /\
  (r' <> RBad -> rp y <> RBad /\ mbody m' = mbody (racc y) ++ dcon f).
Proof.
  unfold rout. destruct (xk f) as [fr eh es p|fr eh|d es p] eqn:K.
  1, 2: assert (Df : isdata f = false) by (unfold isdata; rewrite K; reflexivity);
    assert (Dc : dcon f = []) by (unfold dcon; rewrite K; reflexivity); rewrite Dc, app_nil_r;
    destruct (rnext xc f) as [ro0 [(es0, raw)|]] eqn:Rn;
    [destruct (dec (rdec xc) raw) as [(d1, fs)|]; [|discriminate]; destruct late;
     [intros H; injection H as <- <- <- <- <- <- <- <-; split; [reflexivity|]; split; [right; auto|];
      intros N; exfalso; apply N; reflexivity
     |destruct (@on_block Q info k (xsid f) y es0 fs) as [[[[fes0 r0] m0] dl0] ml0] eqn:Ob;
      intros H; injection H as <- <- <- <- <- <- <- <-; destruct (on_block_ok _ _ _ _ _ _ _ _ _ _ Ob) as (Sh & Bo);
      split; [reflexivity|]; split; [right; split; [exact Df|]; destruct Sh as [Sh|Sh]; auto|exact Bo]]
    |intros H; injection H as <- <- <- <- <- <- <- <-; split; [reflexivity|]; split; [right; auto|];
     intros N; split; [exact N|reflexivity]].
  assert (Df : isdata f = true) by (unfold isdata; rewrite K; reflexivity).
  assert (Dc : dcon f = d) by (unfold dcon; rewrite K; reflexivity). rewrite Dc.
  assert (Rn : fst (rnext xc f) = None) by (unfold rnext; rewrite K; reflexivity). rewrite Rn.
  destruct late.
  - intros H; injection H as <- <- <- <- <- <- <- <-. split; [reflexivity|]. split; [left; auto|].
    intros N; exfalso; apply N; reflexivity.
  - destruct (@on_data Q k (xsid f) y d es) as [[[[fes0 r0] m0] dl0] ml0] eqn:Od.
    intros H; injection H as <- <- <- <- <- <- <- <-. destruct (on_data_ok _ _ _ _ _ _ _ _ _ _ Od) as (Sh & Bo).
    split; [reflexivity|]. split; [left; auto|exact Bo].
Qed.

Lemma frun_one (a b : fstate Q piece) e ls : frun lim a [e] = Some (b, ls) -> exists l, fstep lim a e = Some (b, l).
Proof.
  cbn -[fstep]. destruct (fstep lim a e) as [(c, l)|] eqn:E; [|discriminate]. intros H. injection H as <- _. exists l. reflexivity.
Qed.

Lemma frun_two (a b : fstate Q piece) e1 e2 ls : frun lim a [e1; e2] = Some (b, ls) ->
  exists c l1 l2, fstep lim a e1 = Some (c, l1) /\ fstep lim c e2 = Some (b, l2).
Proof.
  cbn -[fstep]. destruct (fstep lim a e1) as [(c, l1)|] eqn:E1; [|discriminate].
  destruct (fstep lim c e2) as [(d, l2)|] eqn:E2; [|discriminate]. intros H. injection H as <- _. exists c, l1, l2. auto.
Qed.

Lemma rout_same late k (xc : xconn D) y f fes ro' d' r' m' dl ml blk (a b : fstate Q piece) ls :
  @rout Q D dec info late k xc y f = ROk fes ro' d' r' m' dl ml blk -> frun lim a fes = Some (b, ls) ->
  Same k (fun l => if isdata f then tl l else l) a b.
Proof.
  intros Ro F. destruct (rout_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Ro) as (_ & Sh & _).
  destruct Sh as [(Df & [->| ->])|(Df & [->|[->|(p & fin & ->)]])]; rewrite Df.
  - destruct (frun_one _ _ _ _ F) as (l & E). exact (recv_same lim _ _ _ _ E).
  - destruct (frun_two _ _ _ _ _ F) as (c & l1 & l2 & E1 & E2).
    apply (same_ext k (fun l => tl l)); [reflexivity|].
    exact (same_trans k _ _ _ _ _ (ft_same lim k a (TRstLocal k (xsid f)) c l1 eq_refl E1) (recv_same lim _ _ _ _ E2)).
  - cbn in F. injection F as <- _. apply same_refl.
  - destruct (frun_one _ _ _ _ F) as (l & E). exact (ft_same lim k a (TRstLocal k (xsid f)) _ _ eq_refl E).
  - destruct (frun_one _ _ _ _ F) as (l & E). exact (ft_same lim k a (TCore (MResp k (xsid f) p fin)) _ _ eq_refl E).
Qed.

(** The receiver's field-block state after a frame is what
    [H2Frame.cont_step] says. *)
Lemma rnext_rst (xc : xconn D) f st1 : cstep (rst xc) f = Some st1 ->
  rst (mkXC (wq xc) (sopen xc) (fst (rnext xc f)) (rdec xc)) = st1.
Proof.
  unfold rst, rnext. cbn [ropen]. destruct (ropen xc) as [((s0, es0), acc)|] eqn:Ro;
    destruct f as [sid [fr eh es p|fr eh|d es p]]; cbn; try discriminate.
  - destruct (Nat.eqb sid s0) eqn:E; [|discriminate]. apply Nat.eqb_eq in E. subst. destruct eh; intros H; injection H as <-; reflexivity.
  - destruct eh; intros H; injection H as <-; reflexivity.
  - intros H; injection H as <-; reflexivity.
Qed.

Lemma rnext_open (xc : xconn D) f st1 s0 es acc : cstep (rst xc) f = Some st1 ->
  fst (rnext xc f) = Some (s0, es, acc) ->
  s0 = xsid f /\
  ((exists fr p, xk f = XHead fr false es p /\ acc = fr) \/
   (exists fr acc0, xk f = XCont fr false /\ ropen xc = Some (s0, es, acc0) /\ acc = acc0 ++ fr)).
Proof.
  unfold rnext. intros C. destruct (xk f) as [fr eh es1 p|fr eh|d es1 p] eqn:K; cbn.
  - destruct eh; [discriminate|]. intros H. injection H as <- <- <-. split; [reflexivity|]. left. exists fr, p. auto.
  - destruct (ropen xc) as [((s1, es1), acc1)|] eqn:Ro; [|discriminate]. destruct eh; [discriminate|].
    intros H. injection H as <- <- <-. split.
    + unfold rst, cstep in C. rewrite Ro, K in C. destruct (Nat.eqb (xsid f) s1) eqn:E; [|discriminate].
      apply Nat.eqb_eq in E. symmetry. exact E.
    + right. exists fr, acc1. auto.
  - discriminate.
Qed.

Lemma sfold_split p g f r q : sfold p (g ++ f :: r) = Some q -> exists p0 p1, sfold p g = Some p0 /\ sauto p0 f = Some p1.
Proof.
  rewrite sfold_app. destruct (sfold p g) as [p0|] eqn:E0; [|discriminate]. cbn. destruct (sauto p0 f) as [p1|] eqn:E1; [|discriminate].
  intros _. exists p0, p1. auto.
Qed.

Lemma sauto_head p f fr es pd : xk f = XHead fr false es pd -> sauto p f <> None -> p = SP0.
Proof. destruct f as [sid k0]. cbn. intros ->. destruct p; cbn; [reflexivity|intros N; exfalso; apply N; reflexivity..]. Qed.

Lemma strok_recv (xc : xconn D) y f rest st1 ro' d' r' m' :
  StrOK xc y -> wq xc = f :: rest -> xsid f = ksid (xkey y) -> cstep (rst xc) f = Some st1 ->
  ro' = fst (rnext xc f) -> (r' <> RBad -> rp y <> RBad /\ mbody m' = mbody (racc y) ++ dcon f) ->
  StrOK (mkXC rest (sopen xc) ro' d') (mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) r' m').
Proof.
  intros [Fi Sd Sp Bl Ro Bo] W Sid C Er Br.
  assert (Fi' : sent y = got y ++ f :: filter (fun g => Nat.eqb (xsid g) (ksid (xkey y))) rest).
  { unfold fifo in Fi. rewrite W in Fi. cbn in Fi. rewrite Sid, Nat.eqb_refl in Fi. symmetry. exact Fi. }
  split; cbn [xkey sent got ssp rp racc wq sopen ropen].
  - unfold fifo. cbn. rewrite <- app_assoc. cbn. symmetry. exact Fi'.
  - exact Sd.
  - exact Sp.
  - exact Bl.
  - intros es acc E. subst ro'. destruct (rnext_open xc f st1 _ _ _ C E) as (_ & [(fr & p & K & ->)|(fr & acc0 & K & R0 & ->)]).
    + exists (got y), [f]. split; [reflexivity|]. split.
      * rewrite Fi' in Sp. destruct (sfold_split _ _ _ _ _ Sp) as (p0 & p1 & S0 & A). rewrite S0.
        rewrite (sauto_head p0 f _ _ _ K ltac:(rewrite A; discriminate)). reflexivity.
      * split; [exists f, [], fr, p; split; [reflexivity|]; split; [exact K|]; split; [exact Sid|intros c []]|].
        cbn. unfold frag. rewrite K. rewrite app_nil_r. reflexivity.
    + destruct (Ro es acc0 R0) as (pre & blk & G & S0 & (h & cs & fr0 & p & Eb & Kh & Sh & Hc) & Ea).
      exists pre, (blk ++ [f]). split; [rewrite G, app_assoc; reflexivity|]. split; [exact S0|]. split.
      * exists h, (cs ++ [f]), fr0, p. rewrite Eb. split; [reflexivity|]. split; [exact Kh|]. split; [exact Sh|].
        intros c Hc'. apply in_app_or in Hc'. destruct Hc' as [Hc'|[<-|[]]]; [exact (Hc c Hc')|].
        split; [exact Sid|exists fr; exact K].
      * assert (Ff : frag f = fr) by (unfold frag; rewrite K; reflexivity).
        rewrite Ea, map_app, concat_app. cbn [map concat]. rewrite Ff, app_nil_r. reflexivity.
  - intros N. destruct (Br N) as (N0 & E). rewrite E, (Bo N0), map_app, concat_app. cbn. rewrite app_nil_r. reflexivity.
Qed.

Lemma strok_recv_other (xc : xconn D) y f rest st1 ro' d' :
  StrOK xc y -> wq xc = f :: rest -> xsid f <> ksid (xkey y) -> cstep (rst xc) f = Some st1 ->
  ro' = fst (rnext xc f) -> StrOK (mkXC rest (sopen xc) ro' d') y.
Proof.
  intros [Fi Sd Sp Bl Ro Bo] W Sid C Er. split; cbn [wq sopen ropen]; auto.
  - unfold fifo in *. rewrite W in Fi. cbn in Fi. apply Nat.eqb_neq in Sid. rewrite Sid in Fi. exact Fi.
  - intros es acc E. subst ro'. destruct (rnext_open xc f st1 _ _ _ C E) as (E' & _). exfalso. exact (Sid (eq_sym E')).
Qed.

Theorem xinv_recv (s : xstate Q D) k s' l : XInv s -> xrecv lim d0 dec info s k = Some (s', l) -> XInv s'.
Proof.
  intros I H. unfold xrecv in H. destruct (slot_at (fl s) k) as [sl|] eqn:S; [|discriminate].
  destruct (nth_error (xcs s) k) as [xc|] eqn:X; [|discriminate].
  destruct (wq xc) as [|f rest] eqn:W; [discriminate|].
  destruct (xfind (xss s) (k, sgen sl, xsid f)) as [y|] eqn:Y; [|discriminate].
  destruct (H2Frame.cont_step (rst xc) (xwire f)) as [st1|] eqn:C; [|discriminate]. rewrite cont_xwire in C.
  destruct (slive sl) eqn:L; [|discriminate].
  pose proof (xi_slot _ I k sl xc S X) as Ox. destruct (xfind_in _ _ _ Y) as (Hy & Ky).
  assert (Sidf : xsid f = ksid (xkey y)) by (rewrite Ky; reflexivity).
  assert (K1y : kslot (xkey y) = k) by (rewrite Ky; reflexivity).
  assert (K2y : kgen (xkey y) = sgen sl) by (rewrite Ky; reflexivity).
  set (x := (k, sgen sl, xsid f)) in *.
  destruct (rout dec info (is_late (base (fl s)) x) k xc y f) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
  - destruct (frun lim (fl s) fes) as [(f', ls)|] eqn:F; [|discriminate]. injection H as <- _.
    pose proof (rout_same _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ro F) as Sm.
    destruct (rout_ok _ _ _ _ _ _ _ _ _ _ _ _ _ Ro) as (Er & _ & Br).
    set (y' := mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) r' m').
    assert (Ky' : xkey y' = x) by exact Ky.
    split; cbn [fl xcs xss].
    + exact (finv_run lim _ _ _ _ (xi_f _ I) F).
    + rewrite set_nth_length, (xi_len _ I). symmetry. exact (sm_len _ _ _ _ Sm).
    + rewrite (xset_keys _ _ _ Ky'), (xi_keys _ I). symmetry. exact (sm_keys _ _ _ _ Sm).
    + intros j sl2 xc2 S2 X2. destruct (slot_same _ _ _ _ _ _ Sm S2) as (slj & Sj & Gj & Vj).
      pose proof (sm_dq _ _ _ _ Sm j) as Dq.
      destruct (Nat.eq_dec j k) as [->|N].
      * rewrite S in Sj. injection Sj as <-. rewrite (set_nth_eq _ _ _ _ X) in X2. injection X2 as <-.
        destruct Ox as [Sy Wi Ow So Ro0 St]. split; rewrite ?Vj, ?Gj.
        -- intros c' C'. rewrite C', Nat.eqb_refl in Dq. destruct (fc_at (fl s) k) as [c|]; [|discriminate]. cbn in Dq.
           injection Dq as Dq. rewrite Dq, (Sy c eq_refl), W. cbn. destruct (isdata f); reflexivity.
        -- intros _. cbn. pose proof (Wi L) as Wc. rewrite W in Wc. cbn in Wc. rewrite C in Wc.
           subst ro'. rewrite <- (rnext_rst xc f st1 C) in Wc. exact Wc.
        -- intros _ g Hg. cbn in Hg. assert (Hg' : In g (wq xc)) by (rewrite W; right; exact Hg).
           destruct (Ow L g Hg') as (y0 & Y0). eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y0].
        -- intros _ s0 E. destruct (So L s0 E) as (y0 & Y0). eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y0].
        -- intros _ s0 es acc E. cbn in E. subst ro'. destruct (rnext_open xc f st1 _ _ _ C E) as (-> & _).
           eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y].
        -- intros _ y0 Hy0 K1 K2. apply in_xset in Hy0. destruct Hy0 as [->|(Hy0 & Nk)].
           ++ apply (strok_recv xc y f rest st1); auto.
           ++ apply (strok_recv_other xc y0 f rest st1); auto.
              intros E. apply Nk. rewrite (key_split (xkey y0)), K1, K2, <- E. reflexivity.
      * rewrite set_nth_neq in X2 by congruence. pose proof (xi_slot _ I j slj xc2 Sj X2) as Oj.
        apply (slotx_keep (xss s) _ (fc_at (fl s) j) _ j slj); auto.
        -- rewrite Dq. destruct (fc_at (fl s) j); [|reflexivity]. cbn. apply Nat.eqb_neq in N. rewrite N. reflexivity.
        -- intros z y0 Y0. eapply (xfind_keep (xss s)); [exact (xset_keys _ _ _ Ky')|exact Y0].
        -- intros _ y0 Hy0 K1 K2. apply in_xset in Hy0. destruct Hy0 as [->|(Hy0 & _)]; [|left; exact Hy0].
           exfalso. apply N. rewrite <- K1. unfold y'. cbn. rewrite Ky. reflexivity.
  - destruct (frun lim (fl s) [FT (TDrop k)]) as [(f', ls)|] eqn:F; [|discriminate]. injection H as <- _.
    destruct (frun_one _ _ _ _ F) as (l1 & E).
    destruct (ft_drop_eff lim _ _ _ _ (xi_f _ I) E) as (Ln & Kw & Oth & Dk).
    split; cbn [fl xcs xss].
    + exact (finv_run lim _ _ _ _ (xi_f _ I) F).
    + rewrite set_nth_length, (xi_len _ I), Ln. reflexivity.
    + rewrite (xi_keys _ I), Kw. reflexivity.
    + intros j sl2 xc2 S2 X2. destruct (Nat.eq_dec j k) as [->|N].
      * rewrite (set_nth_eq _ _ _ _ X) in X2. injection X2 as <-. destruct (Dk sl2 S2) as (V & Fk).
        apply slotx_dead; [exact V|]. intros c Ec. rewrite Fk in Ec. injection Ec as <-. reflexivity.
      * rewrite set_nth_neq in X2 by congruence.
        assert (Hj : exists slj, slot_at (fl s) j = Some slj).
        { destruct (slot_at (fl s) j) as [slj|] eqn:Sj; [exists slj; reflexivity|]. exfalso.
          cbn -[tstep] in E. destruct (tstep lim (base (fl s)) _) as [(b', l0)|] eqn:Et; [|discriminate]. injection E as <- _.
          destruct (tstep_slot_live lim _ _ _ _ Et) as (Ls & _). unfold slot_at in Sj, S2. cbn in S2.
          apply nth_error_None in Sj. rewrite <- Ls in Sj. apply nth_error_None in Sj. congruence. }
        destruct Hj as (slj & Sj). destruct (Oth j slj Sj N) as (sl3 & S3 & G & V & Dq). rewrite S2 in S3. injection S3 as <-.
        apply (slotx_keep (xss s) _ (fc_at (fl s) j) _ j slj); auto;
          first [exact (xi_slot _ I j slj xc2 Sj X2) | intros z y0 Y0; exists y0; exact Y0 | intros _ y0 Hy0 _ _; left; exact Hy0].
Qed.

(** ** INV109 *)

Theorem xinv_step (s : xstate Q D) e s' l : XInv s -> xstep lim d0 dec info s e = Some (s', l) -> XInv s'.
Proof.
  intros I H. destruct e as [e0|k f|k]; cbn -[fstep xsend xrecv] in H.
  - destruct (lift_ok s e0) eqn:Ok; [|discriminate]. destruct (fstep lim (fl s) e0) as [(b, l0)|] eqn:E; [|discriminate].
    injection H as <- _. exact (xinv_lift s e0 b l0 I Ok E).
  - exact (xinv_send s k f s' l I H).
  - exact (xinv_recv s k s' l I H).
Qed.

Theorem xinv_run (s : xstate Q D) es s' ls : XInv s -> xrun lim d0 dec info s es = Some (s', ls) -> XInv s'.
Proof.
  revert s ls. induction es as [|e es IH]; cbn -[xstep]; intros s ls I H.
  - injection H as <- _. exact I.
  - destruct (xstep lim d0 dec info s e) as [(s1, l)|] eqn:E; [|discriminate].
    destruct (xrun lim d0 dec info s1 es) as [(s2, ls')|] eqn:F; [|discriminate]. injection H as <- _.
    exact (IH s1 ls' (xinv_step s e s1 l I E) F).
Qed.

Theorem xinv_reach (s0 : xstate Q D) es s ls : XInit d0 s0 -> xrun lim d0 dec info s0 es = Some (s, ls) -> XInv s.
Proof. intros Hi H. exact (xinv_run s0 es s ls (xinv_init s0 Hi) H). Qed.

End Inv.
