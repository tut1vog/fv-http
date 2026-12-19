(** * The header-line caller as a pure state machine, and what the parser
    state that nginx keeps between lines can change (CPJ06)

    Pure (only [SpecHeader]); shared with fv-http, which pins this file
    and proves there that [HStep] runs give its whole-stream header parser
    ([CallerHeader.header_caller]).  [PrhProj] projects the
    [ngx_http_process_request_headers] contract's iterations onto it.

    - [HStep]: read ([HRead]), a call that returns NGX_AGAIN ([HAgain]),
      the emptied buffer ([HClear]), the moved one ([HMove]), a line done
      ([HLine]: its name and value cut from the buffer, the next line
      from [C.fresh]).

    - CPJ06.  After a line, nginx does not start the next one from
      [C.fresh]: [r->state = sw_start] and every other field keeps the
      value the last line left (hash, lowcase_index, lowcase_header, the
      four pointers, invalid_header).  [obs] keeps of a state what a call
      can still observe in it: by state, the fields that were written in
      the current line; [lc] never (no step reads it).  [run_obs]: states
      with the same [obs] give calls with the same result, up to [obsD]
      (a done line: everything but [lc]), [obsH] (the end of the header
      section: [inv], [hns], [hve]), [obsI] (an invalid line: [hns],
      [hve]).  [obs_start]: all states with [st = SStart] have the
      [obs] of [C.fresh], so the fields kept from the last line change
      nothing that is observed.  What is not observed: after a done line
      [lc], and after the end of the header section [hsh], [idx], [hne],
      [hvs] (nginx keeps the old values there and nothing reads them). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From NginxFV Require SpecHeader.
Import ListNotations.

Module C := NginxFV.SpecHeader.

Local Open Scope Z_scope.

Definition blen (bs : list Z) : Z := Z.of_nat (length bs).

(** ** Offsets moved by [a] (a buffer move) *)

Definition oshift (a : Z) (o : option Z) : option Z := option_map (fun k => k - a) o.

Definition shiftm (a : Z) (m : C.pm) : C.pm :=
  C.PM (C.st m) (C.hsh m) (C.idx m) (C.lc m) (C.inv m)
       (oshift a (C.hns m)) (oshift a (C.hne m)) (oshift a (C.hvs m)) (oshift a (C.hve m)).

(** ** The caller *)

(** The stream; where the buffer starts in it; the line's start and
    [b->pos] in the buffer; the parser state (buffer offsets); the lines
    done and the names and values kept. *)
Record hcfg := HC { h_w : list Z; h_d : Z; h_p0 : Z; h_pos : Z; h_m : C.pm; h_n : nat;
                    h_fs : list (list Z * list Z) }.

Definition hbuf (c : hcfg) : list Z := skipn (Z.to_nat (h_d c)) (h_w c).

Definition field (b : list Z) (m : C.pm) : list (list Z * list Z) :=
  match C.hns m, C.hne m, C.hvs m, C.hve m, C.inv m with
  | Some a, Some e, Some v, Some t, Some z =>
      if z =? 0 then [(C.slice b a (e - a), C.slice b v (t - v))] else []
  | _, _, _, _, _ => []
  end.

Definition Fields (m : C.pm) : Prop :=
  exists a e v t z, C.hns m = Some a /\ C.hne m = Some e /\ C.hvs m = Some v /\ C.hve m = Some t /\ C.inv m = Some z.

Inductive HStep : hcfg -> hcfg -> Prop :=
  | HRead c more : HStep c (HC (h_w c ++ more) (h_d c) (h_p0 c) (h_pos c) (h_m c) (h_n c) (h_fs c))
  | HAgain c m1 : C.parse false false (hbuf c) (h_pos c) (h_m c) = C.OAgain m1 ->
      HStep c (HC (h_w c) (h_d c) (h_p0 c) (blen (hbuf c)) m1 (h_n c) (h_fs c))
  | HClear c : h_pos c = blen (hbuf c) -> C.st (h_m c) = C.SStart ->
      HStep c (HC (h_w c) (h_d c + h_pos c) 0 0 (h_m c) (h_n c) (h_fs c))
  | HMove c a : h_pos c = blen (hbuf c) -> C.st (h_m c) <> C.SStart -> C.hns (h_m c) = Some a ->
      HStep c (HC (h_w c) (h_d c + a) 0 (h_pos c - a) (shiftm a (h_m c)) (h_n c) (h_fs c))
  | HLine c k m1 : C.parse false false (hbuf c) (h_pos c) (h_m c) = C.ODone k m1 -> Fields m1 ->
      HStep c (HC (h_w c) (h_d c) (k + 1) (k + 1) C.fresh (S (h_n c)) (h_fs c ++ field (hbuf c) m1)).

Inductive HStar : hcfg -> hcfg -> Prop :=
  | HS0 c : HStar c c
  | HS1 c c' c'' : HStep c c' -> HStar c' c'' -> HStar c c''.

Lemma hstar_trans c1 c2 c3 : HStar c1 c2 -> HStar c2 c3 -> HStar c1 c3.
Proof. intros H; revert c3; induction H as [c|c c' c'' S _ IH]; intros c3 H3; [exact H3|]. exact (HS1 _ _ _ S (IH _ H3)). Qed.

Lemma hstar_one c1 c2 : HStep c1 c2 -> HStar c1 c2.
Proof. intros S. exact (HS1 _ _ _ S (HS0 _)). Qed.

(** ** Where a line's state is *)

(** Inside a line: past its first byte, not in the state for an ignored
    line (only with [r->upstream]). *)
Definition NS (m : C.pm) : Prop := C.st m <> C.SStart /\ C.st m <> C.SIgnore.

Lemma step_ns s k c m m' : NS m -> C.step false false s k c m = C.RCont m' -> NS m' /\ C.hns m' = C.hns m.
Proof.
  unfold NS, C.step. rewrite !andb_false_r. cbn [andb]. intros (N1 & N2) S.
  destruct m as [q h i l iv x1 x2 x3 x4]. cbn [C.st] in *.
  destruct q; try congruence;
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-; cbn; repeat split; discriminate.
Qed.

Lemma step_fresh s k c m' : C.step false false s k c C.fresh = C.RCont m' -> NS m' /\ C.hns m' = Some k.
Proof.
  unfold NS, C.step. rewrite !andb_false_r. cbn [andb C.st C.fresh].
  intros S. repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-; cbn; repeat split; discriminate.
Qed.

Lemma run_ns s : forall l k m m1, NS m -> C.run false false s k l m = C.OAgain m1 -> NS m1 /\ C.hns m1 = C.hns m.
Proof.
  induction l as [|c l IH]; intros k m m1 N E; cbn [C.run] in E.
  - injection E as <-. split; [exact N|reflexivity].
  - destruct (C.step false false s k c m) as [m'|m'|m'|m'] eqn:S; try discriminate E.
    destruct (step_ns _ _ _ _ _ N S) as (N' & H'). destruct (IH _ _ _ N' E) as (N1 & H1).
    split; [exact N1|congruence].
Qed.

Lemma run_fresh s l k m1 : l <> [] -> C.run false false s k l C.fresh = C.OAgain m1 -> NS m1 /\ C.hns m1 = Some k.
Proof.
  destruct l as [|c l]; [intros N; exfalso; exact (N eq_refl)|]. intros _ E. cbn [C.run] in E.
  destruct (C.step false false s k c C.fresh) as [m'|m'|m'|m'] eqn:S; try discriminate E.
  destruct (step_fresh _ _ _ _ S) as (N' & H'). destruct (run_ns _ _ _ _ _ N' E) as (N1 & H1).
  split; [exact N1|congruence].
Qed.

(** From any state at a line's start (not only [C.fresh]). *)
Lemma step_start s k c m m' : C.st m = C.SStart -> C.step false false s k c m = C.RCont m' -> NS m' /\ C.hns m' = Some k.
Proof.
  unfold NS, C.step. rewrite !andb_false_r. cbn [andb]. intros Q S. rewrite Q in S.
  repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-; cbn; repeat split; discriminate.
Qed.

Lemma run_start s l k m m1 : C.st m = C.SStart -> C.run false false s k l m = C.OAgain m1 ->
  (l = [] /\ m1 = m) \/ (NS m1 /\ C.hns m1 = Some k).
Proof.
  destruct l as [|c l]; intros Q E; cbn [C.run] in E; [left; split; [reflexivity|congruence]|right].
  destruct (C.step false false s k c m) as [m'|m'|m'|m'] eqn:S; try discriminate E.
  destruct (step_start _ _ _ _ _ Q S) as (N' & H'). destruct (run_ns _ _ _ _ _ N' E) as (N1 & H1).
  split; [exact N1|congruence].
Qed.

(** ** CPJ06: what a call observes of the state it starts from *)

Definition obs (m : C.pm) : C.pm :=
  match C.st m with
  | C.SStart => C.PM C.SStart 0 0 [] None None None None None
  | C.SIgnore => C.PM C.SIgnore 0 0 [] None None None None None
  | C.SName => C.PM C.SName (C.hsh m) (C.idx m) [] (C.inv m) (C.hns m) None None None
  | C.SSpBefore => C.PM C.SSpBefore (C.hsh m) (C.idx m) [] (C.inv m) (C.hns m) (C.hne m) None None
  | C.SValue => C.PM C.SValue (C.hsh m) (C.idx m) [] (C.inv m) (C.hns m) (C.hne m) (C.hvs m) None
  | C.SSpAfter => C.PM C.SSpAfter (C.hsh m) (C.idx m) [] (C.inv m) (C.hns m) (C.hne m) (C.hvs m) (C.hve m)
  | C.SAlmost => C.PM C.SAlmost (C.hsh m) (C.idx m) [] (C.inv m) (C.hns m) (C.hne m) (C.hvs m) (C.hve m)
  | C.SHAlmost => C.PM C.SHAlmost 0 0 [] (C.inv m) (C.hns m) None None (C.hve m)
  end.

(** A done line: all but [lc]. *)
Definition obsD (m : C.pm) : C.pm :=
  C.PM (C.st m) (C.hsh m) (C.idx m) [] (C.inv m) (C.hns m) (C.hne m) (C.hvs m) (C.hve m).
(** The end of the header section. *)
Definition obsH (m : C.pm) : C.pm := C.PM C.SStart 0 0 [] (C.inv m) (C.hns m) None None (C.hve m).
(** An invalid line. *)
Definition obsI (m : C.pm) : C.pm := C.PM C.SStart 0 0 [] None (C.hns m) None None (C.hve m).

Definition robs (r : C.res) : C.res :=
  match r with
  | C.RCont m => C.RCont (obs m) | C.RDone m => C.RDone (obsD m)
  | C.RHDone m => C.RHDone (obsH m) | C.RInval m => C.RInval (obsI m)
  end.

Definition oobs (o : C.out) : C.out :=
  match o with
  | C.OAgain m => C.OAgain (obs m) | C.ODone k m => C.ODone k (obsD m)
  | C.OHDone k m => C.OHDone k (obsH m) | C.OInval m => C.OInval (obsI m)
  end.

Lemma step_obs s s' k c m m' : obs m = obs m' ->
  robs (C.step false false s k c m) = robs (C.step false false s' k c m').
Proof.
  intros H. unfold C.step. rewrite !andb_false_r. cbn [andb].
  destruct m as [q h i l iv a b v t], m' as [q' h' i' l' iv' a' b' v' t'].
  destruct q, q'; cbn in H; try discriminate H; inversion H; subst; clear H; cbn [C.st];
    repeat match goal with |- context [if ?e then _ else _] => destruct e end; reflexivity.
Qed.

Theorem run_obs s s' : forall l k m m', obs m = obs m' ->
  oobs (C.run false false s k l m) = oobs (C.run false false s' k l m').
Proof.
  induction l as [|c l IH]; intros k m m' H; cbn [C.run].
  - cbn [oobs]. rewrite H. reflexivity.
  - pose proof (step_obs s s' k c m m' H) as E.
    destruct (C.step false false s k c m) as [m1|m1|m1|m1], (C.step false false s' k c m') as [m2|m2|m2|m2];
      cbn [robs] in E; try discriminate E;
      apply (f_equal (fun r => match r with C.RCont m | C.RDone m | C.RHDone m | C.RInval m => m end)) in E;
      cbv beta iota in E.
    + apply IH. exact E.
    + cbn [oobs]. rewrite E. reflexivity.
    + cbn [oobs]. rewrite E. reflexivity.
    + cbn [oobs]. rewrite E. reflexivity.
Qed.

(** The call reads only the bytes from [b->pos] on (with [r->upstream]
    off, [http_line] is not evaluated). *)
Theorem parse_obs s s' pos m m' : skipn (Z.to_nat pos) s = skipn (Z.to_nat pos) s' -> obs m = obs m' ->
  oobs (C.parse false false s pos m) = oobs (C.parse false false s' pos m').
Proof. intros Es H. unfold C.parse. rewrite Es. apply run_obs. exact H. Qed.

(** Between lines every state is observed as [C.fresh]. *)
Theorem obs_start m : C.st m = C.SStart -> obs m = obs C.fresh.
Proof. destruct m as [q h i l iv a b v t]. cbn. intros ->. reflexivity. Qed.

Corollary parse_start s s' pos m : skipn (Z.to_nat pos) s = skipn (Z.to_nat pos) s' -> C.st m = C.SStart ->
  oobs (C.parse false false s pos m) = oobs (C.parse false false s' pos C.fresh).
Proof. intros Es Q. apply parse_obs; [exact Es|]. apply obs_start. exact Q. Qed.

Lemma obs_shift a m : obs (shiftm a m) = shiftm a (obs m).
Proof. destruct m as [q h i l iv x1 x2 x3 x4]. destruct q; reflexivity. Qed.

Lemma obs_st m : C.st (obs m) = C.st m.
Proof. destruct m as [q h i l iv x1 x2 x3 x4]. destruct q; reflexivity. Qed.

Lemma obs_hns m : NS m -> C.hns (obs m) = C.hns m.
Proof. destruct m as [q h i l iv x1 x2 x3 x4]. unfold NS. cbn. destruct q; cbn; intros [N1 N2]; congruence. Qed.

Lemma oobs_again o m : oobs o = C.OAgain m -> exists m1, o = C.OAgain m1 /\ obs m1 = m.
Proof. destruct o; cbn; intros E; try discriminate E; injection E as <-; eexists; split; reflexivity. Qed.
Lemma oobs_done o k m : oobs o = C.ODone k m -> exists m1, o = C.ODone k m1 /\ obsD m1 = m.
Proof. destruct o; cbn; intros E; try discriminate E; injection E as <- <-; eexists; split; reflexivity. Qed.
Lemma oobs_hdone o k m : oobs o = C.OHDone k m -> exists m1, o = C.OHDone k m1 /\ obsH m1 = m.
Proof. destruct o; cbn; intros E; try discriminate E; injection E as <- <-; eexists; split; reflexivity. Qed.
Lemma oobs_inval o m : oobs o = C.OInval m -> exists m1, o = C.OInval m1 /\ obsI m1 = m.
Proof. destruct o; cbn; intros E; try discriminate E; injection E as <-; eexists; split; reflexivity. Qed.

(** ** The fields written in the current line, and their range *)

Definition inb (lo k : Z) (o : option Z) : Prop :=
  match o with Some z => lo <= z < k | None => False end.

Definition trk (lo k : Z) (m : C.pm) : Prop :=
  match C.st m with
  | C.SStart | C.SIgnore => True
  | C.SName => C.inv m <> None /\ inb lo k (C.hns m)
  | C.SSpBefore => C.inv m <> None /\ inb lo k (C.hns m) /\ inb lo k (C.hne m)
  | C.SValue => C.inv m <> None /\ inb lo k (C.hns m) /\ inb lo k (C.hne m) /\ inb lo k (C.hvs m)
  | C.SSpAfter | C.SAlmost =>
      C.inv m <> None /\ inb lo k (C.hns m) /\ inb lo k (C.hne m) /\ inb lo k (C.hvs m) /\ inb lo k (C.hve m)
  | C.SHAlmost => C.inv m <> None /\ inb lo k (C.hns m) /\ inb lo k (C.hve m)
  end.

(** A done line: its five fields, inside [lo .. k]. *)
Definition FieldsIn (lo k : Z) (m : C.pm) : Prop :=
  exists a e v t z, C.hns m = Some a /\ C.hne m = Some e /\ C.hvs m = Some v /\ C.hve m = Some t /\
    C.inv m = Some z /\ lo <= a <= k /\ lo <= e <= k /\ lo <= v <= k /\ lo <= t <= k.

Lemma FieldsIn_Fields lo k m : FieldsIn lo k m -> Fields m.
Proof. intros (a & e & v & t & z & H1 & H2 & H3 & H4 & H5 & _). exists a, e, v, t, z. auto. Qed.

Lemma trk_obs lo k m : trk lo k (obs m) <-> trk lo k m.
Proof. destruct m as [q h i l iv x1 x2 x3 x4]. destruct q; cbn; tauto. Qed.

Lemma FieldsIn_obsD lo k m : FieldsIn lo k (obsD m) <-> FieldsIn lo k m.
Proof. reflexivity. Qed.

Ltac opts := repeat match goal with o : option Z |- _ => destruct o end.

Lemma step_trk s lo k c m m' : lo <= k -> trk lo k m -> C.step false false s k c m = C.RCont m' -> trk lo (k + 1) m'.
Proof.
  intros Lk T S. unfold C.step in S. rewrite !andb_false_r in S. cbn [andb] in S.
  destruct m as [q h i l iv x1 x2 x3 x4]. unfold trk in T. cbn [C.st C.inv C.hns C.hne C.hvs C.hve] in T, S.
  destruct q; opts; cbn [inb] in T; try tauto;
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-; cbn; repeat split; try discriminate; lia.
Qed.

Lemma step_trk_done s lo k c m m' : lo <= k -> trk lo k m -> C.step false false s k c m = C.RDone m' -> FieldsIn lo k m'.
Proof.
  intros Lk T S. unfold C.step in S. rewrite !andb_false_r in S. cbn [andb] in S.
  destruct m as [q h i l iv x1 x2 x3 x4]. unfold trk in T. cbn [C.st C.inv C.hns C.hne C.hvs C.hve] in T, S.
  destruct q; opts; cbn [inb] in T; try tauto;
    repeat match type of S with context [if ?e then _ else _] => destruct e end;
    try discriminate S; injection S as <-; unfold FieldsIn; cbn;
    repeat eexists; try lia; tauto.
Qed.

Lemma trk_mono lo k k' m : k <= k' -> trk lo k m -> trk lo k' m.
Proof.
  intros L. destruct m as [q h i l iv x1 x2 x3 x4]. unfold trk. cbn.
  destruct q; opts; cbn; try tauto; intuition lia.
Qed.

(** What a call from a state whose current-line fields are in [lo .. k)
    gives: the same of the state it stops in; a done line's five fields
    in [lo .. k1]; the LF inside the bytes it read. *)
Theorem run_trk s : forall l lo k m, lo <= k -> trk lo k m ->
  match C.run false false s k l m with
  | C.OAgain m1 => trk lo (k + Z.of_nat (length l)) m1
  | C.ODone k1 m1 => k <= k1 < k + Z.of_nat (length l) /\ FieldsIn lo k1 m1
  | C.OHDone k1 _ => k <= k1 < k + Z.of_nat (length l)
  | C.OInval _ => True
  end.
Proof.
  induction l as [|c l IH]; intros lo k m Lk T; cbn [C.run].
  - cbn [length]. replace (k + Z.of_nat 0) with k by lia. exact T.
  - destruct (C.step false false s k c m) as [m'|m'|m'|m'] eqn:S; cbn [length]; try rewrite Nat2Z.inj_succ.
    + pose proof (step_trk _ _ _ _ _ _ Lk T S) as T'. specialize (IH lo (k + 1) m' ltac:(lia) T').
      destruct (C.run false false s (k + 1) l m'); try exact I.
      * replace (k + Z.succ (Z.of_nat (length l))) with (k + 1 + Z.of_nat (length l)) by lia. exact IH.
      * destruct IH as [? ?]. split; [lia|assumption].
      * lia.
    + split; [lia|]. exact (step_trk_done _ _ _ _ _ _ Lk T S).
    + lia.
    + exact I.
Qed.

Lemma trk_shift a lo k m : trk lo k m -> trk (lo - a) (k - a) (shiftm a m).
Proof.
  destruct m as [q h i l iv x1 x2 x3 x4]. unfold trk, shiftm, oshift. cbn.
  destruct q; opts; cbn; try tauto; intuition lia.
Qed.

Lemma trk_start lo k m : C.st m = C.SStart -> trk lo k m.
Proof. destruct m as [q h i l iv x1 x2 x3 x4]. unfold trk. cbn. intros ->. exact I. Qed.

Lemma ns_shift a m : NS m -> NS (shiftm a m).
Proof. unfold NS, shiftm. cbn. tauto. Qed.

(** [field] reads only the five fields [obsD] keeps. *)
Lemma field_obsD b m m' : obsD m = obsD m' -> field b m = field b m'.
Proof.
  destruct m as [q h i l iv x1 x2 x3 x4], m' as [q' h' i' l' iv' y1 y2 y3 y4]. cbn.
  intros E. injection E. intros. subst. reflexivity.
Qed.
