(** * SD66-SD71: HTTP/2 as an instance of [SDGeneric.StructIntegrity]

    SD66 carrier.  Units [hu]: a logical stream anchor [HStream s] and a
    frame position [HFrame k] on the connection (the k-th frame of the
    run).  Identities and their scopes:
    - connection: one connection per run (the [H2Chain] model);
    - stream: [f_sid], unique within the connection for one request;
    - frame: its position [k] in the run;
    - position within a stream: the order of its frames in the run;
    - request event: [w_id] = the stream id, unique within the
      connection ([h2_w_ids]); content is not part of the carrier.
    The anchor is logical (no payload unit), so [AnchorInFootW] is not
    an obligation of this instance.

    SD67 projections, from two different sources:
    - writer ([h2_w]): the frames the client labelled with stream [s]
      (frame header field [f_sid]) that carry message parts (HEADERS,
      CONTINUATION, DATA);
    - reader ([h2_r]): the frames that *changed* the reader's input for
      stream [s] ([Enter]), read off the reader's own state ([view]),
      up to the commit.  No stream id enters this definition.
    A reader is [Routed] when a frame leaves every other stream's input
    as it was; [ngx_routed] proves it of nginx's input function
    [H2Chain.in_frame].  [enter_frame]: under [Routed], a frame that
    entered stream [s] carries message parts and is labelled [s].

    SD70 [h2_si]: every [Routed] reader whose commits have a nonempty
    input satisfies structural integrity; [h2_chain_si]: every
    reachable state of nginx's HTTP/2 chain ([H2Chain.HReach]) does,
    with the commits it logged ([h_cm], [h_log]).

    SD71 [naive_violates]: a reader that sends CONTINUATION to the
    stream of the last HEADERS (not [Routed]) violates integrity on two
    frames, so [h2_si] is not true of every reader; [h2_benign]: two
    interleaved streams with the same content, committed in the reverse
    order, non-contiguous footprints, satisfy it with distinct owners. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SDGeneric SDGenericWF H2Chain.
From FvHttp Require H2Wire Hpack.
Import ListNotations.

Inductive hu := HStream (s : nat) | HFrame (k : nat).

Definition carries (f : H2Wire.frame) : bool :=
  Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS || Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION ||
  Nat.eqb (H2Wire.f_type f) H2Wire.FT_DATA.

Definition frs := list (H2Wire.frame * bool).

(** ** Writer *)
Definition WFoot (fr : frs) (s : nat) (u : hu) : Prop :=
  match u with
  | HFrame k => exists f ok, nth_error fr k = Some (f, ok) /\ carries f = true /\ H2Wire.f_sid f = s
  | HStream _ => False
  end.

Definition sids (fr : frs) : list nat :=
  nodup Nat.eq_dec (map (fun e => H2Wire.f_sid (fst e)) (filter (fun e => carries (fst e)) fr)).

Definition h2_w (fr : frs) : list (wmsg hu) := map (fun s => WM s (HStream s) (WFoot fr s)) (sids fr).

Lemma in_h2_w fr w : In w (h2_w fr) -> exists s, In s (sids fr) /\ w = WM s (HStream s) (WFoot fr s).
Proof. unfold h2_w. intros H. apply in_map_iff in H as (s & <- & I). eauto. Qed.

Lemma sids_frame fr k f ok : nth_error fr k = Some (f, ok) -> carries f = true -> In (H2Wire.f_sid f) (sids fr).
Proof.
  intros E C. unfold sids. apply nodup_In, in_map_iff. exists (f, ok). split; [reflexivity|].
  apply filter_In. split; [exact (nth_error_In _ _ E)|exact C].
Qed.

Theorem h2_w_ids fr :
  NonEmptyW (h2_w fr) /\ DisjointW (h2_w fr) /\
  UniqueEventId (h2_w fr) /\ UniqueAnchor (h2_w fr) /\ UniqueOccurrence (h2_w fr).
Proof.
  split; [|split; [|split; [|split]]].
  - intros w Hw. apply in_h2_w in Hw as (s & I & ->). unfold sids in I. apply nodup_In, in_map_iff in I as ([f ok] & Es & If).
    apply filter_In in If as [If C]. apply In_nth_error in If as (k & Ek). exists (HFrame k). cbn. exists f, ok. auto.
  - intros w w' u Hw Hw' F F'. apply in_h2_w in Hw as (s & _ & ->). apply in_h2_w in Hw' as (s' & _ & ->).
    destruct u as [|k]; [destruct F|]. destruct F as (f & ok & E & _ & Es). destruct F' as (f' & ok' & E' & _ & Es').
    rewrite E in E'. injection E' as -> ->. congruence.
  - intros w w' Hw Hw' E. apply in_h2_w in Hw as (s & _ & ->). apply in_h2_w in Hw' as (s' & _ & ->). cbn in E. subst. reflexivity.
  - intros w w' Hw Hw' E. apply in_h2_w in Hw as (s & _ & ->). apply in_h2_w in Hw' as (s' & _ & ->).
    cbn in E. injection E as ->. reflexivity.
  - apply (NoDup_map_inv (w_id hu)). unfold h2_w. rewrite map_map. cbn. rewrite map_id. apply NoDup_nodup.
Qed.

(** ** Reader *)
Lemma bytes_eq_dec (a b : bytes) : {a = b} + {a <> b}.
Proof. apply list_eq_dec, Byte.byte_eq_dec. Defined.

Lemma field_eq_dec (a b : field) : {a = b} + {a <> b}.
Proof. decide equality; apply bytes_eq_dec. Defined.

Lemma ofields_eq_dec (a b : option (list field)) : {a = b} + {a <> b}.
Proof. decide equality. apply list_eq_dec, field_eq_dec. Defined.

Lemma sin_eq_dec (a b : sin) : {a = b} + {a <> b}.
Proof.
  decide equality; first [apply ofields_eq_dec|apply bytes_eq_dec|apply list_eq_dec, bytes_eq_dec].
Defined.

Lemma firstn_snoc {A} (l : list A) k a : nth_error l k = Some a -> firstn (S k) l = firstn k l ++ [a].
Proof.
  revert k. induction l as [|b l IH]; intros [|k] E; cbn in *; try discriminate.
  - injection E as ->. reflexivity.
  - rewrite (IH k E). reflexivity.
Qed.

Lemma firstn_past {A} (l : list A) k : nth_error l k = None -> firstn (S k) l = firstn k l.
Proof.
  intros E. apply nth_error_None in E. rewrite !firstn_all2 by lia. reflexivity.
Qed.

Section Reader.
  Variables (St : Type) (init : St) (step : St -> H2Wire.frame * bool -> option St) (view : St -> nat -> sin).

  Fixpoint run (st : St) (fs : frs) : option St :=
    match fs with
    | [] => Some st
    | e :: fs' => match step st e with Some st' => run st' fs' | None => None end
    end.

  Lemma run_snoc st l e : run st (l ++ [e]) = match run st l with Some st' => step st' e | None => None end.
  Proof.
    revert st. induction l as [|a l IH]; intros st; cbn.
    - destruct (step st e); reflexivity.
    - destruct (step st a); [apply IH|reflexivity].
  Qed.

  Definition inp (fr : frs) (k : nat) : option (nat -> sin) := option_map view (run init (firstn k fr)).

  Definition Enter (fr : frs) (s k : nat) : Prop :=
    exists I I', inp fr k = Some I /\ inp fr (S k) = Some I' /\ I' s <> I s.

  Definition RFoot (fr : frs) (n s : nat) (u : hu) : Prop :=
    match u with HFrame k => k < n /\ Enter fr s k | HStream _ => False end.

  (** A commit: its stream and how many frames had been read. *)
  Definition h2_r (fr : frs) (cms : list (nat * nat)) : list (rmsg hu) :=
    map (fun c => RM (HStream (fst c)) (RFoot fr (snd c) (fst c))) cms.

  Definition Routed : Prop :=
    forall st e st', step st e = Some st' ->
      forall s, s <> H2Wire.f_sid (fst e) \/ carries (fst e) = false -> view st' s = view st s.

  Definition Committed (fr : frs) (cms : list (nat * nat)) : Prop :=
    forall c, In c cms -> exists I, inp fr (snd c) = Some I /\ I (fst c) <> sin0.

  Lemma inp_step fr k I' : inp fr (S k) = Some I' ->
    (nth_error fr k = None /\ inp fr k = Some I') \/
    (exists f ok st st', nth_error fr k = Some (f, ok) /\ run init (firstn k fr) = Some st /\
       step st (f, ok) = Some st' /\ view st' = I').
  Proof.
    unfold inp. intros E. destruct (nth_error fr k) as [[f ok]|] eqn:Ek.
    - right. rewrite (firstn_snoc _ _ _ Ek), run_snoc in E.
      destruct (run init (firstn k fr)) as [st|]; [|discriminate E].
      destruct (step st (f, ok)) as [st'|] eqn:Es; [|discriminate E]. injection E as <-. exists f, ok, st, st'. auto.
    - left. rewrite (firstn_past _ _ Ek) in E. auto.
  Qed.

  Hypothesis R : Routed.
  Hypothesis V0 : forall s, view init s = sin0.

  Theorem enter_frame fr s k : Enter fr s k ->
    exists f ok, nth_error fr k = Some (f, ok) /\ carries f = true /\ H2Wire.f_sid f = s.
  Proof.
    intros (I & I' & Ek & Ek' & N). destruct (inp_step fr k I' Ek') as [[_ E]|(f & ok & st & st' & Ef & Er & Es & <-)].
    - congruence.
    - unfold inp in Ek. rewrite Er in Ek. injection Ek as <-. exists f, ok. split; [exact Ef|].
      destruct (carries f) eqn:C; [|exfalso; apply N, (R _ _ _ Es); right; exact C].
      split; [reflexivity|]. destruct (Nat.eq_dec (H2Wire.f_sid f) s) as [->|D]; [reflexivity|].
      exfalso. apply N, (R _ _ _ Es). left. auto.
  Qed.

  Theorem enter_exists fr s k I : inp fr k = Some I -> I s <> sin0 -> exists j, j < k /\ Enter fr s j.
  Proof.
    revert I. induction k as [|k IH]; intros I E N.
    - unfold inp in E. cbn in E. injection E as <-. exfalso. apply N, V0.
    - destruct (inp_step fr k I E) as [[_ E']|(f & ok & st & st' & Ef & Er & Es & <-)].
      + destruct (IH I E' N) as (j & Lj & Ej). exists j. split; [lia|exact Ej].
      + assert (Ek : inp fr k = Some (view st)) by (unfold inp; rewrite Er; reflexivity).
        destruct (sin_eq_dec (view st' s) (view st s)) as [Eq|Ne].
        * destruct (IH (view st) Ek ltac:(rewrite <- Eq; exact N)) as (j & Lj & Ej). exists j. split; [lia|exact Ej].
        * exists k. split; [lia|]. exists (view st), (view st'). auto.
  Qed.

  (** SD70 *)
  Theorem h2_si fr cms : Committed fr cms -> StructIntegrity (h2_w fr) (h2_r fr cms).
  Proof.
    intros C m Hm. unfold h2_r in Hm. apply in_map_iff in Hm as ([s n] & <- & Ic). cbn.
    destruct (C _ Ic) as (I & Ei & Ni). cbn in Ei, Ni.
    destruct (enter_exists fr s n I Ei Ni) as (j & _ & Ej).
    destruct (enter_frame fr s j Ej) as (f & ok & Ef & Cf & Sf).
    exists (WM s (HStream s) (WFoot fr s)). split.
    - unfold h2_w. apply in_map_iff. exists s. split; [reflexivity|]. rewrite <- Sf. exact (sids_frame fr j f ok Ef Cf).
    - split; [reflexivity|]. intros [|k] F; [destruct F|]. destruct F as [_ Ek]. cbn. exact (enter_frame fr s k Ek).
  Qed.

  Theorem h2_r_nonempty fr cms : Committed fr cms -> NonEmptyR (h2_r fr cms).
  Proof.
    intros C m Hm. unfold h2_r in Hm. apply in_map_iff in Hm as ([s n] & <- & Ic).
    destruct (C _ Ic) as (I & Ei & Ni). destruct (enter_exists fr s n I Ei Ni) as (j & Lj & Ej).
    exists (HFrame j). cbn. auto.
  Qed.
End Reader.

Arguments run {St}. Arguments inp {St}. Arguments Enter {St}. Arguments RFoot {St}. Arguments h2_r {St}.
Arguments Routed {St}. Arguments Committed {St}.

(** ** nginx's reader *)
Definition ngx_step (hp : Hpack.hprofile) (st : Hpack.hstate * (nat -> sin)) (e : H2Wire.frame * bool)
  : option (Hpack.hstate * (nat -> sin)) := in_frame hp (fst st) (snd st) (fst e) (snd e).

Lemma upd_in_other I s x s' : s' <> s -> upd_in I s x s' = I s'.
Proof. intros N. unfold upd_in. destruct (Nat.eqb_spec s' s); [contradiction|reflexivity]. Qed.

Lemma ngx_routed hp : Routed (ngx_step hp) snd.
Proof.
  intros [hst I] [f ok] [hst' I'] E s O. cbn in E, O |- *. unfold ngx_step, in_frame in E. cbn in E.
  unfold carries in O.
  destruct (Nat.eqb_spec s (H2Wire.f_sid f)) as [->|Ne].
  - destruct O as [O|O]; [contradiction|].
    apply orb_false_iff in O as [O O3]. apply orb_false_iff in O as [O1 O2].
    unfold in_frame0 in E. rewrite O1, O2, O3 in E.
    destruct ok; injection E as _ <-; [reflexivity|].
    unfold keep_blk, upd_in. rewrite Nat.eqb_refl. destruct (I (H2Wire.f_sid f)); reflexivity.
  - assert (Gen : forall hst0 I0, in_frame0 hp hst I f = Some (hst0, I0) -> I0 s = I s).
    { intros hst0 I0 E0. unfold in_frame0, close_blk in E0.
      repeat match type of E0 with
      | context [if ?b then _ else _] => destruct b
      | context [match ?m with Some _ => _ | None => _ end] => destruct m as [[]|] || destruct m
      end; try discriminate E0; injection E0 as _ <-; try reflexivity; apply upd_in_other; exact Ne. }
    destruct (in_frame0 hp hst I f) as [[hst0 I0]|] eqn:E0; [|discriminate E].
    injection E as _ <-. destruct ok.
    + exact (Gen _ _ eq_refl).
    + unfold keep_blk. apply upd_in_other. exact Ne.
Qed.

Lemma ngx_run hp st fs : run (ngx_step hp) st fs = in_run hp st fs.
Proof.
  revert st. induction fs as [|[f ok] fs IH]; intros st; [reflexivity|]. cbn. unfold ngx_step. cbn.
  destruct (in_frame hp (fst st) (snd st) f ok); [apply IH|reflexivity].
Qed.

Lemma forall2_in_r {A B} (P : A -> B -> Prop) l1 l2 b : Forall2 P l1 l2 -> In b l2 -> exists a, In a l1 /\ P a b.
Proof.
  induction 1 as [|a b0 l1 l2 H _ IH]; [intros []|]. intros [<-|I].
  - exists a. split; [left; reflexivity|exact H].
  - destruct (IH I) as (a0 & Ia & Pa). exists a0. split; [right; exact Ia|exact Pa].
Qed.

Lemma forall2_in_l {A B} (P : A -> B -> Prop) l1 l2 a : Forall2 P l1 l2 -> In a l1 -> exists b, In b l2 /\ P a b.
Proof.
  induction 1 as [|a0 b l1 l2 H _ IH]; [intros []|]. intros [<-|I].
  - exists b. split; [left; reflexivity|exact H].
  - destruct (IH I) as (b0 & Ib & Pb). exists b0. split; [right; exact Ib|exact Pb].
Qed.

Lemma choose {A B} (P : A -> B -> Prop) l : (forall a, In a l -> exists b, P a b) -> exists l', Forall2 P l l'.
Proof.
  induction l as [|a l IH]; intros H; [exists []; constructor|].
  destruct (H a (or_introl eq_refl)) as (b & Pb). destruct IH as (l' & F); [intros x I; apply H; right; exact I|].
  exists (b :: l'). constructor; assumption.
Qed.

(** SD70, on nginx's chain. *)
Theorem h2_chain_si p r limit early hostv buffering part hp ch wb mr2 S :
  HReach p r limit early hostv buffering part hp ch wb mr2 S ->
  exists cms, map fst cms = h_cm S /\
    Forall2 (fun e c => fst c = fst e /\ snd c <= length (h_fr S) /\
               exists I, inp (in0 hp) (ngx_step hp) snd (h_fr S) (snd c) = Some I /\ snd e = I (fst e))
            (h_log S) cms /\
    StructIntegrity (h2_w (h_fr S)) (h2_r (in0 hp) (ngx_step hp) snd (h_fr S) cms).
Proof.
  intros H. destruct (hreach_inputs _ _ _ _ _ _ _ _ _ _ _ S H) as (_ & Em & Fl & Lg).
  set (P := fun (e : nat * sin) (c : nat * nat) => fst c = fst e /\ snd c <= length (h_fr S) /\
            exists I, inp (in0 hp) (ngx_step hp) snd (h_fr S) (snd c) = Some I /\ snd e = I (fst e)).
  destruct (choose P (h_log S)) as (cms & F).
  { intros [s x] Ie. apply In_nth_error in Ie as (i & Ei). destruct (Lg i s x Ei) as (k & hst & I & Lk & Er & ->).
    exists (s, k). unfold P. cbn. split; [reflexivity|]. split; [exact Lk|]. exists I. split; [|reflexivity].
    unfold inp. rewrite ngx_run, Er. reflexivity. }
  exists cms. split; [|split; [exact F|]].
  - rewrite <- Em. clear -F. induction F as [|e c l l' (Ef & _) _ IH]; [reflexivity|]. cbn. rewrite Ef, IH. reflexivity.
  - apply h2_si; [apply ngx_routed|intros s; reflexivity|].
    intros c Ic. destruct (forall2_in_r P _ _ c F Ic) as ([s x] & Ie & (Ec & _ & I & Ei & Ex)). cbn in Ec, Ex.
    exists I. split; [exact Ei|]. rewrite Ec, <- Ex.
    destruct (forall2_in_l _ _ _ (s, x) Fl Ie) as (w & _ & Ht). cbn in Ht. unfold h2tr in Ht.
    intros E. rewrite E in Ht. exact Ht.
Qed.

(** ** SD71: a reader that is not [Routed] *)
Definition naive_step (st : nat * (nat -> sin)) (e : H2Wire.frame * bool) : option (nat * (nat -> sin)) :=
  let '(l, J) := st in
  let f := fst e in
  if Nat.eqb (H2Wire.f_type f) H2Wire.FT_HEADERS then
    let s := H2Wire.f_sid f in
    Some (s, upd_in J s (SIn (H2Wire.f_payload f) (i_fs (J s)) (i_data (J s)) (i_tr (J s))))
  else if Nat.eqb (H2Wire.f_type f) H2Wire.FT_CONTINUATION then
    Some (l, upd_in J l (SIn (i_blk (J l) ++ H2Wire.f_payload f) (i_fs (J l)) (i_data (J l)) (i_tr (J l))))
  else Some (l, J).

Definition naive0 : nat * (nat -> sin) := (0, fun _ => sin0).

(** HEADERS on stream 1 without END_HEADERS, then CONTINUATION labelled
    stream 3. *)
Definition nf : frs :=
  [(H2Wire.mkFrame H2Wire.FT_HEADERS 0 1 [x41], true); (H2Wire.mkFrame H2Wire.FT_CONTINUATION 4 3 [x42], true)].

Theorem naive_violates : Committed naive0 naive_step snd nf [(1, 2)] /\
  ~ StructIntegrity (h2_w nf) (h2_r naive0 naive_step snd nf [(1, 2)]).
Proof.
  split.
  - intros c [<-|[]]. eexists. split; [reflexivity|]. vm_compute. congruence.
  - intros H. destruct (H _ (or_introl eq_refl)) as (w & Iw & E & F).
    apply in_h2_w in Iw as (s & _ & ->). cbn in E. injection E as <-.
    assert (Fr : RFoot naive0 naive_step snd nf 2 1 (HFrame 1)).
    { cbn. split; [lia|]. eexists _, _. split; [reflexivity|]. split; [reflexivity|]. vm_compute. congruence. }
    destruct (F _ Fr) as (f & ok & Ef & _ & Sf). cbn in Ef. injection Ef as <- _. discriminate Sf.
Qed.

(** ** SD71: benign behaviour on nginx's reader *)
Definition bf : frs :=
  [(H2Wire.mkFrame H2Wire.FT_HEADERS 0 1 [x61], true); (H2Wire.mkFrame H2Wire.FT_HEADERS 0 3 [x61], true);
   (H2Wire.mkFrame H2Wire.FT_DATA 0 1 [x62], true); (H2Wire.mkFrame H2Wire.FT_DATA 0 3 [x62], true)].

Theorem h2_benign hp :
  let cms := [(3, 4); (1, 4)] in
  Committed (in0 hp) (ngx_step hp) snd bf cms /\
  StructIntegrity (h2_w bf) (h2_r (in0 hp) (ngx_step hp) snd bf cms) /\
  (exists I, inp (in0 hp) (ngx_step hp) snd bf 4 = Some I /\ I 1 = I 3) /\
  RFoot (in0 hp) (ngx_step hp) snd bf 4 1 (HFrame 2) /\ ~ RFoot (in0 hp) (ngx_step hp) snd bf 4 1 (HFrame 1).
Proof.
  intros cms.
  assert (C : Committed (in0 hp) (ngx_step hp) snd bf cms).
  { intros c [<-|[<-|[]]]; (eexists; split; [reflexivity|vm_compute; congruence]). }
  split; [exact C|]. split; [apply h2_si; [apply ngx_routed|intros s; reflexivity|exact C]|].
  split; [eexists; split; [reflexivity|reflexivity]|]. split.
  - cbn. split; [lia|]. eexists _, _. split; [reflexivity|]. split; [reflexivity|]. vm_compute. congruence.
  - intros [_ Ek]. destruct (enter_frame _ _ _ _ (ngx_routed hp) _ _ _ Ek) as (f & ok & Ef & _ & Sf).
    cbn in Ef. injection Ef as <- _. discriminate Sf.
Qed.
