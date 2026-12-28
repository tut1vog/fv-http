(** * SD-II-VI-2 (file UHfx): what an HF-X execution of one HTTP/1.1
      connection gives HCC-X v0.2's candidate to judge

    HF-X states the facts of an execution ([HFXRun.XRun], with the events
    [HFXRun.xev]); it does not speak of the safety definition.  This file
    puts those facts in the form of an HCC-X one-hop observation
    ([XOneH1B.hobs]), and nothing in it is a judgement:

    - the client's written requests are the requests it began
      ([HFXInst.begun]), each at the interval of octets it was given on
      the connection ([qi_at], [qi_text]);
    - the server's reads are its takes ([HFXInst.takes]), at the interval
      the take consumed ([tk_from], [tk_to]); a refused request is a read
      request of which only the role is known; an [Idled] entry is no
      request (the server read nothing);
    - the server's written responses are those it generated
      ([HFXInst.gens]), at [ri_span], under the request whose group they
      belong to; the client's reads are its readings ([HFXInst.reads_in]),
      under the request the client gave them to;
    - the content start of a request (h1st) is measured on the octets of
      this execution, not on a re-serialized text (V-15);
    - each end's record holds everything that end wrote or read, so both
      are complete.

    Not here: the partial take.  A request whose header section the server
    read ([HFXRun.XsHead]) does not consume octets in HF-X; its interval is
    not a fact of the execution's events, and [bp] is left empty rather
    than invented.  So V-C1's legal abandonment ([UClose.Abandoned]) can be
    projected only once HF-X states that interval ([given_up_parts] proves
    every other part of it).

    - [unconsumed_proj]: HF-X's [HFXStatus.Unconsumed] is V-C7's
      condition ([UClose.Unconsumed]) on the projection.
    - [given_up_parts]: HF-X's [HFXStatus.GivenUp], with the response
      final and read, gives every part of [UClose.Abandoned] but the
      partial take.
    - [never_consumed_proj], [never_consumed_verdict], [read_then_left_proj]:
      on HF-X's own runs.  HF-X's [never_consumed] run (a request sent
      whole, never read, the connection closed) is a Gap for v0.1 and, with
      the declaration that HF-X's [Unconsumed] supplies, Safe for V-C7 and
      for the integrated candidate. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXEnds HFXStatus.
From FvHttp Require Import XOne XOneDec XOneH1B.
From FvHttp Require XOneView XOneH13 XOneH1Ex UClose UV02 HFMultiEx HFExpectConnEx HFXStatusEx.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

(** ** Views, measured on the execution's octets *)
Definition reqv_at (n : nat) (q : request) : hv :=
  let v := XOneView.h1req XOneH13.cx1 q in
  HV (Some (XOneView.vrole v)) (XOneView.vm v) (XOneView.vt v) (XOneView.vf v) (XOneView.vc v) (XOneView.vtr v) (Some n) None None None.
(** A refused request: read, and nothing of it known but that it is one. *)
Definition blankq : hv := HV (Some XOneView.QReq) None None None None None None None None None.
Definition rspv := XOneH1Ex.rspv.

(** ** The records *)
Definition wrow (x : qinst) : span * option nat * hv :=
  ((qi_at x, qi_at x + length (qi_text x)), Some (qi_num x), reqv_at (length (qi_text x) - length (req_body (qi_req x))) (qi_req x)).
Definition trow (k : taking) : list (span * option nat * hv) :=
  match tk_entry k with
  | Took q => [((tk_from k, tk_to k), Some (tk_num k), reqv_at (tk_to k - tk_from k - length (req_body q)) q)]
  | Refused _ _ => [((tk_from k, tk_to k), Some (tk_num k), blankq)]
  | Idled _ => []
  end.
(** The method the server answered: that of its own entry. *)
Definition smeth (t : list xev) (i : nat) : option bytes :=
  match find (fun k => tk_num k =? i) (takes t) with Some k => Some (amethod (tk_entry k)) | None => None end.
(** The method the client asked with. *)
Definition cmeth (t : list xev) (i : nat) : option bytes :=
  match find (fun x => qi_num x =? i) (begun t) with Some x => Some (req_method (qi_req x)) | None => None end.
Definition grow (t : list xev) (g : rinst) : span * option nat * hv := (ri_span g, Some (ri_group g), rspv (smeth t (ri_group g)) (ri_rsp g)).
Definition rrow (t : list xev) (y : reading) : span * option nat * hv := ((rd_from y, rd_to y), Some (rd_owner y), rspv (cmeth t (rd_owner y)) (rd_rsp y)).

(** ** Stages *)
Definition dropped (t : list xev) : list nat := flat_map (fun e => match e with XsDrop i _ => [i] | _ => [] end) t.
Definition final_out (t : list xev) (i : nat) : bool :=
  existsb (fun g => (ri_group g =? i) && (200 <=? rsp_status (ri_rsp g)) && (ri_at g + length (ri_text g) <=? length (outs ToClient t))) (gens t).
Definition final_in (t : list xev) (i : nat) : bool := existsb (fun y => (rd_owner y =? i) && rd_final y) (reads_in t).
Definition sent_out (t : list xev) (x : qinst) : bool := qi_at x + length (qi_text x) <=? length (outs ToServer t).
(** The client has seen the connection end, or closed it; the server has
    shut its write side. *)
Definition c_over (t : list xev) : bool := existsb (fun e => match e with XcEnd _ | XcClose => true | _ => false end) t.
Definition s_over (t : list xev) : bool := existsb (fun e => match e with XsShut | XsGone => true | _ => false end) t.
Definition stage_of (fin over : bool) : st := if fin then Ended else if over then Aborted else Going.
Definition hx (t : list xev) : hobs :=
  HObs (BDir (map wrow (begun t)) (flat_map trow (takes t)) None true true)
       (BDir (map (grow t) (gens t)) (map (rrow t) (reads_in t)) None true true)
       []
       (map (fun x => (qi_num x, stage_of (sent_out t x) (c_over t))) (begun t))
       (map (fun x => (qi_num x, stage_of (final_in t (qi_num x)) (c_over t))) (begun t))
       (map (fun k => (tk_num k, Ended)) (takes t) ++ map (fun i => (i, Aborted)) (dropped t))
       (map (fun k => (tk_num k, stage_of (final_out t (tk_num k)) (s_over t))) (takes t) ++
        map (fun i => (i, stage_of (final_out t i) (s_over t))) (dropped t))
       FromHF FromHF (existsb (fun e => match e with XcClose => true | _ => false end) t).

(** ** What is read is what was taken *)
Lemma trow_key k y : In y (trow k) -> bkey y = Some (tk_num k).
Proof. unfold trow. destruct (tk_entry k); intros [<-|[]] || intros []; reflexivity. Qed.

Lemma rkeys_taken t i : In i (rkeys (rqs (xone (hx t)))) -> HFXEnds.Taken t i.
Proof.
  unfold rkeys, xone, xdir, hx. cbn [rqs r hq bw br bp]. rewrite app_nil_r.
  intros I. apply (proj1 (somes_in _ _)) in I. apply in_map_iff in I as (z & E & I). apply in_map_iff in I as ([n y] & <- & I).
  cbn [rk fst snd] in E. apply in_combine_r in I. apply in_flat_map in I as (k & K & Y). rewrite (trow_key _ _ Y) in E. injection E as <-.
  unfold HFXEnds.Taken. apply in_map. exact K.
Qed.

(** ** V-C7 *)
Theorem unconsumed_proj c d t x : HFXStatus.Unconsumed c d t x -> UClose.Unconsumed (hx t) [qi_num x].
Proof.
  intros U k [<-|[]]. split; [reflexivity|]. intros I. exact (uc_take _ _ _ _ U (rkeys_taken _ _ I)).
Qed.

(** ** V-C1, but the partial take *)
Lemma hfinal_rspv me r : hfinal (rspv me r) = (200 <=? rsp_status r).
Proof.
  unfold hfinal, rspv, XOneH1Ex.rspv, XOneView.h1rsp. cbn [h1k XOneView.vrole].
  destruct (Nat.ltb_spec (rsp_status r) 200) as [L|L]; symmetry; [exact (proj2 (Nat.leb_gt _ _) L)|exact (proj2 (Nat.leb_le _ _) L)].
Qed.

Lemma lookup_app l l' k : lookup (l ++ l') k = match lookup l k with Some s => Some s | None => lookup l' k end.
Proof. unfold lookup in *. induction l as [|[a s] l IH]; [reflexivity|]. cbn. destruct (a =? k); [reflexivity|exact IH]. Qed.

Lemma lookup_taken_none t i : ~ HFXEnds.Taken t i -> lookup (map (fun k => (tk_num k, Ended)) (takes t)) i = None.
Proof.
  unfold HFXEnds.Taken, lookup. induction (takes t) as [|k l IH]; intros N; [reflexivity|]. cbn.
  destruct (Nat.eqb_spec (tk_num k) i) as [<-|_]; [exfalso; apply N; left; reflexivity|]. apply IH. intros I. apply N. right. exact I.
Qed.

Lemma lookup_dropped l i : In i l -> lookup (map (fun i => (i, Aborted)) l) i = Some Aborted.
Proof. unfold lookup in *. induction l as [|a l IH]; intros I; [destruct I|]. cbn. destruct (Nat.eqb_spec a i) as [_|N]; [reflexivity|]. apply IH. destruct I as [->|I]; [contradiction|exact I]. Qed.

Lemma dropped_in t i : Dropped t i -> In i (dropped t).
Proof. intros (q & I). apply in_flat_map. exists (XsDrop i q). split; [exact I|left; reflexivity]. Qed.

(** Given up by the server, answered with a final response it wrote out,
    which the client read as final: all of [UClose.Abandoned] but the
    partial take, and the client's having written nothing after it. *)
Theorem given_up_parts c d t i :
  GivenUp c d t i ->
  (exists g, In g (gens t) /\ ri_group g = i /\ 200 <= rsp_status (ri_rsp g)) ->
  (exists y, In y (reads_in t) /\ rd_owner y = i /\ 200 <= rsp_status (rd_rsp y)) ->
  (forall x, In x (br (hq (hx t))) -> bkey x <> Some i) /\
  lookup (hsq (hx t)) i = Some Aborted /\
  (exists z, In z (bw (hr (hx t))) /\ bkey z = Some i /\ hfinal (bval z) = true) /\
  (exists x, In x (br (hr (hx t))) /\ bkey x = Some i /\ hfinal (bval x) = true).
Proof.
  intros G (g & Ig & Gi & Fg) (y & Iy & Yi & Fy). split; [|split; [|split]].
  - intros x X E. cbn [hx hq br] in X. apply in_flat_map in X as (k & K & Y). rewrite (trow_key _ _ Y) in E. injection E as E.
    apply (gu_not _ _ _ _ G). unfold HFXEnds.Taken. rewrite <- E. apply in_map. exact K.
  - cbn [hx hsq]. rewrite lookup_app, (lookup_taken_none _ _ (gu_not _ _ _ _ G)). exact (lookup_dropped _ _ (dropped_in _ _ (gu_drop _ _ _ _ G))).
  - exists (grow t g). split; [apply in_map; exact Ig|]. split; [cbn; rewrite Gi; reflexivity|]. cbn [grow bval snd]. rewrite hfinal_rspv. apply Nat.leb_le. exact Fg.
  - exists (rrow t y). split; [apply in_map; exact Iy|]. split; [cbn; rewrite Yi; reflexivity|]. cbn [rrow bval snd]. rewrite hfinal_rspv. apply Nat.leb_le. exact Fy.
Qed.

(** ** On HF-X's runs *)
Theorem never_consumed_proj : exists t, (exists b, XRun HFMultiEx.cl2 HFMultiEx.origin2 t b) /\ UClose.Unconsumed (hx t) [0] /\ length (begun t) = 1.
Proof.
  destruct HFXStatusEx.never_consumed as (b & R & U). eexists. split; [exists b; exact R|]. split.
  - exact (unconsumed_proj _ _ _ _ U).
  - reflexivity.
Qed.

(** HF-X's [read_then_left]: the server read the header section, gave the
    request up and answered it early.  On the projection the server's
    stage is [Aborted] and the final response is written, but there is no
    read of the request at all: the take of the header section is the
    missing fact. *)
Theorem read_then_left_proj :
  GivenUp HFMultiEx.cl2 HFExpectConnEx.oe HFXStatusEx.left_run 0 /\
  lookup (hsq (hx HFXStatusEx.left_run)) 0 = Some Aborted /\
  br (hq (hx HFXStatusEx.left_run)) = [] /\ bp (hq (hx HFXStatusEx.left_run)) = None.
Proof.
  destruct HFXStatusEx.read_then_left as (b & _ & G & _). split; [exact G|]. split; [|split; reflexivity].
  vm_compute. reflexivity.
Qed.

Definition nc_run : list xev := HFXEndsEx.sent_a ++ HFXEndsEx.closes.

Theorem never_consumed_verdict :
  HFXStatus.Unconsumed HFMultiEx.cl2 HFMultiEx.origin2 nc_run HFXEndsEx.xa /\
  HGap (hx nc_run) /\ ~ UClose.HSafeU [] (hx nc_run) /\ UClose.HSafeU [0] (hx nc_run) /\ UV02.QSafe [0] (hx nc_run).
Proof.
  assert (S : HGap (hx nc_run) /\ ~ UClose.HSafeU [] (hx nc_run) /\ UClose.HSafeU [0] (hx nc_run)).
  { assert (W : HWF (hx nc_run)) by XOneH1Ex.hwf.
    assert (N : ~ HConflict (hx nc_run)) by (intros (C & _); revert C; XOneH1Ex.noconf0).
    assert (G : ~ HComplete (hx nc_run)).
    { intros (_ & _ & (_ & _ & C & _)). destruct (C 0 (or_introl eq_refl)) as [(X & _)|(_ & [Y|Y])]; [exact X|discriminate Y|].
      destruct Y as (pre & z & _ & _ & E & _). destruct pre as [|? []]; discriminate E. }
    split; [exact (conj W (conj N G))|split; [rewrite UClose.safeU_nil; intros (_ & _ & C); exact (G C)|]].
    split; [exact W|split; [exact N|split; [intros k [<-|[]]; split; [reflexivity|intros []]|]]].
    assert (E : Evidence hfull (xone (hx nc_run))) by (apply (evb_ok hfull hfullb hfullb_ok); vm_compute; reflexivity).
    split; [exact E|split; [XOneH1Ex.meth|]].
    split; [intros k [<-|[]]; eexists; split; reflexivity|split; [intros k [<-|[]]; eexists; split; reflexivity|]].
    split; [intros k [<-|[]]; right; split; [intros []|right; right; left; reflexivity]|].
    split; [intros y [<-|[]]; right; exists 0; split; [reflexivity|right; right; right; left; reflexivity]|].
    split; [intros y Y; vm_compute in Y; destruct Y|split; [intros [|k] L; vm_compute in L; discriminate L|split; reflexivity]]. }
  destruct HFXStatusEx.never_consumed as (b & _ & U). split; [exact U|].
  destruct S as (G & N & S). exact (conj G (conj N (conj S (UV02.safeU_Q _ _ S)))).
Qed.

(** ** RS-P6: what the client's stage says

    A request on the client's written record is one it began (decided on
    and put in line, [HFXOctets.Generated]); its stage is [Ended] exactly
    when every octet of it was written out ([HFXOctets.WrittenWhole]).
    So the projection does not record an intention as a sending: a request
    begun and written in part, or not at all, is [Going] (or [Aborted]
    once the client has seen the end), never [Ended]. *)
Lemma qinsts_nums i a qs us : map qi_num (qinsts i a qs us) = seq i (length (qinsts i a qs us)).
Proof. revert i a us. induction qs as [|q qs IH]; intros i a [|u us]; try reflexivity. cbn. f_equal. apply IH. Qed.

Lemma begun_nodup c d t b : XRun c d t b -> NoDup (map qi_num (begun t)).
Proof.
  intros R. destruct b as [k s]. destruct (begun_sent _ _ _ _ _ R) as (us & _ & E & _). rewrite E, qinsts_nums. apply seq_NoDup.
Qed.

Lemma lookup_keyed {A} (f : A -> nat) (g : A -> st) l x : NoDup (map f l) -> In x l -> lookup (map (fun y => (f y, g y)) l) (f x) = Some (g x).
Proof.
  unfold lookup. induction l as [|y l IH]; intros N I; [destruct I|]. cbn. inversion N as [|? ? Ny Nl]; subst.
  destruct (Nat.eqb_spec (f y) (f x)) as [E|D].
  - destruct I as [->|I]; [reflexivity|]. exfalso. apply Ny. rewrite E. apply in_map. exact I.
  - destruct I as [->|I]; [contradiction|]. exact (IH Nl I).
Qed.

Lemma stage_ended f o : stage_of f o = Ended <-> f = true.
Proof. unfold stage_of. destruct f, o; split; intros H; try reflexivity; discriminate H. Qed.

Theorem written_stage c d t b x : XRun c d t b -> In x (begun t) ->
  (lookup (hcq (hx t)) (qi_num x) = Some Ended <-> WrittenWhole ToServer t (IReq x)).
Proof.
  intros R I. cbn [hx hcq]. rewrite (lookup_keyed qi_num (fun x => stage_of (sent_out t x) (c_over t)) _ _ (begun_nodup _ _ _ _ R) I).
  unfold sent_out. split.
  - intros E. injection E as E. apply stage_ended in E. apply Nat.leb_le in E. split; [|exact E].
    unfold Generated, mades. apply in_flat_map. revert I. unfold begun. intros I. apply in_flat_map in I as (e & Ie & X).
    exists e. split; [exact Ie|]. cbn. apply in_map. exact X.
  - intros (_ & W). f_equal. apply stage_ended. apply Nat.leb_le. exact W.
Qed.
