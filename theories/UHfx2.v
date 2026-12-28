(** * SD-II-VI-2 (file UHfx2): what an HF-X execution of an intermediary
      gives HCC-X v0.2's two-hop candidate to judge

    An HF-X intermediary ([HFXFate.LRun] over [HFXProxy.h1_front]: HTTP/1.1
    downstream, HTTP/1.1 upstream) put in the form of an HCC-X two-hop
    observation ([XTwo.two hobs hobs], judged by [XTwoEx.J11]).  Nothing in
    it is a judgement:

    - hop A is the downstream connection ([HFXProxy.down_ev]), hop B the
      first upstream connection ([HFXProxy.up_ev 0]), each as [UHfx.hx]
      puts it;
    - the intermediary's own stage for a request on hop A is [Aborted]
      once it has given that request up ([HFXFate.leaves]): it is the end
      that abandoned the exchange;
    - a forwarding pair is a request begun upstream made of a request in
      hand ([HFXProxy.sends], [sd_src]); the list is complete when every
      request begun upstream is begun on connection 0;
    - the source of a response given downstream is the intermediary itself
      ([Own], [InPlace]), or the upstream instance whose octets the
      intermediary read as the response it passed on ([OfHand] of a
      response read whole); a response passed on while it was still
      arriving is not listed, and the list is then not complete;
    - a response read upstream that the intermediary put something in the
      place of is [Replaced]; one it gave up ([HFXFate.drops]) is
      [Abandoned].

    [forsaken_abandoned]: HF-X's [HFXWhole.Forsaken] (taken whole, given
    up, neither sent on nor answered) is V-C6's abandoned request
    ([UCand.AbandonedReq]) on the projection.  [whole_forsaken_proj]: on
    HF-X's own run [HFXWholeEx.whole_forsaken]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXProxy HFXFate HFXOctets HFXEnds.
From FvHttp Require Import XOne XOneH1B XTwo UHfx.
From FvHttp Require HFXStatus HFXWhole HFXWholeEx XTwoEx UCand HFMultiEx HFExpectConnEx.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

Section Proj.
Variables (cd : ccfg) (sd : scfg).
Local Notation F := (h1_front cd sd).
Implicit Types h : list (lev F).
Local Notation done := (does_ F).

(** The requests the intermediary gave up, by their number downstream. *)
Definition left_nums h : list nat :=
  flat_map (fun k => match nth_error (holds (done h)) k with Some (i, _) => [i] | None => [] end) (leaves F h).
Definition give_up (l : list nat) (x : nat * st) : nat * st := (fst x, if existsb (Nat.eqb (fst x)) l then Aborted else snd x).

Definition hopA h : hobs :=
  let o := hx (down_ev (done h)) in
  HObs (hq o) (hr o) (hcomp o) (hcq o) (hcr o) (map (give_up (left_nums h)) (hsq o)) (map (give_up (left_nums h)) (hsr o)) (hpc o) (hps o) (hclose o).
Definition hopB h : hobs := hx (up_ev 0 (done h)).

Definition fwd_pairs h : list (nat * nat) :=
  flat_map (fun x => match sd_src x with
    | Some k => match nth_error (holds (done h)) k with Some (i, _) => if sd_conn x =? 0 then [(i, qi_num (sd_inst x))] else [] | None => [] end
    | None => [] end) (sends (done h)).
Definition fwd_whole h : bool := forallb (fun x => sd_conn x =? 0) (sends (done h)).

(** The upstream instance a response in hand was read from. *)
Definition hand_src h (hd : hand) : option iid :=
  match h_view hd with
  | Read n _ => if h_conn hd =? 0 then
      match nth_error (reads_in (up_ev 0 (done h))) n with Some y => srcof (bw (hr (hopB h))) (rd_from y, rd_to y) | None => None end
      else None
  | Arriving _ => None
  end.
Definition pick_src h (k : nat) : option iid := match nth_error (picks (done h)) k with Some hd => hand_src h hd | None => None end.

(** Each response given downstream, at its place among the responses
    written there, with what it is made of. *)
Definition rel_of h (s : source) : option src :=
  match s with Own => Some Local | InPlace _ => Some Local | OfHand k => option_map Relayed (pick_src h k) end.
Definition rel_list h : list (iid * src) :=
  flat_map (fun p => match rel_of h (snd (snd p)) with Some r => [((0, fst p), r)] | None => [] end) (indexed (gives (done h))).
Definition rel_whole h : bool := forallb (fun g => match rel_of h (snd g) with Some _ => true | None => false end) (gives (done h)).
Definition disp_list h : list (iid * disp) :=
  flat_map (fun g => match snd g with InPlace k => match pick_src h k with Some j => [(j, Replaced)] | None => [] end | _ => [] end) (gives (done h)) ++
  flat_map (fun p => match pick_src h (fst p) with Some j => [(j, Abandoned)] | None => [] end) (drops F h).

Definition hx2 h : two hobs hobs :=
  Two (hopA h) (hopB h) (fwd_pairs h) (fwd_whole h) [] (rel_list h) (rel_whole h) [] (disp_list h).

(** ** V-C6 *)
Lemma lookup_give_up l k s : lookup l k = Some s -> In k (map fst l) -> forall m, In k m -> lookup (map (give_up m) l) k = Some Aborted.
Proof.
  unfold lookup. induction l as [|[a s0] l IH]; intros E I m M; [destruct I|]. cbn in *.
  destruct (Nat.eqb_spec a k) as [<-|N].
  - cbn. replace (existsb (Nat.eqb a) m) with true; [reflexivity|]. symmetry. apply existsb_exists. exists a. split; [exact M|apply Nat.eqb_refl].
  - apply (IH E); [destruct I as [->|I]; [contradiction|exact I]|exact M].
Qed.

Lemma lookup_some l k : In k (map fst l) -> exists s, lookup l k = Some s.
Proof.
  unfold lookup. induction l as [|[a s] l IH]; intros I; [destruct I|]. cbn in *.
  destruct (Nat.eqb_spec a k) as [_|N]; [eexists; reflexivity|]. apply IH. destruct I as [->|I]; [contradiction|exact I].
Qed.

Variables (G : program F) (cu : ccfg) (su : scfg).
Local Notation Runs := (LRun F G cu su jfresh).

Theorem forsaken_abandoned h s i :
  Runs h s -> fwd_whole h = true -> HFXWhole.Forsaken cd sd h i -> UCand.AbandonedReq XTwoEx.J11 (hx2 h) i.
Proof.
  intros R Wh Fs.
  destruct Fs as [(h1 & k & v & h2 & -> & K & C) U Rp _]. split; [|split; [exact Wh|split]].
  - left. cbn [hx2 XTwoEx.J11 oa ta jd PA po h1p xone hopA sq].
    destruct C as (q & a & e & T). set (h := h1 ++ LLeave F k :: h2) in *.
    assert (Tk : In i (map fst (map (fun k0 => (tk_num k0, Ended)) (takes (down_ev (done h)))))).
    { rewrite map_map. cbn. apply in_map_iff. exists (mkTaking i (Took q) a e). split; [reflexivity|].
      subst h. rewrite does_app. unfold down_ev. rewrite flat_map_app. unfold takes. rewrite flat_map_app. apply in_or_app. left. exact T. }
    assert (Tk' : In i (map fst (hsq (hx (down_ev (done h)))))) by (cbn [hx hsq]; rewrite map_app; apply in_or_app; left; exact Tk).
    destruct (lookup_some _ _ Tk') as (s0 & E).
    apply (lookup_give_up _ _ _ E Tk'). unfold left_nums. apply in_flat_map. exists k. split.
    + subst h. unfold leaves. rewrite flat_map_app. apply in_or_app. right. left. reflexivity.
    + subst h. rewrite does_app. unfold holds at 1. rewrite flat_map_app. rewrite nth_error_app1.
      * fold (holds (done h1)). rewrite K. left. reflexivity.
      * apply nth_error_Some. fold (holds (done h1)). rewrite K. discriminate.
  - intros kB P. apply U. unfold fwd_pairs in P. apply in_flat_map in P as (x & X & P).
    destruct (sd_src x) as [k'|] eqn:Sx; [|destruct P]. destruct (nth_error (holds (done _)) k') as [[i' v']|] eqn:Hk; [|destruct P].
    destruct (sd_conn x =? 0); [|destruct P]. destruct P as [P|[]]. injection P as <- _. exists x, k', v'. auto.
  - intros y Y Ky. apply Rp. cbn [hx2 XTwoEx.J11 oa ta jd PA po h1p xone hopA rsp xdir hx hr bw w] in Y.
    apply in_map_iff in Y as ([n z] & <- & Y). cbn [wk fst snd] in Ky. apply in_combine_r in Y. apply in_map_iff in Y as (g & <- & Gi).
    cbn in Ky. injection Ky as Ky. pose proof (h1_gives _ _ _ _ _ _ _ (l_erase _ _ _ _ _ _ _ R)) as E.
    rewrite <- E in Gi. apply in_map_iff in Gi as ([g' sr] & Eg & Gi). cbn in Eg. subst g'. exists g, sr. split; [exact Gi|]. cbn. exact Ky.
Qed.
End Proj.

(** ** On HF-X's run *)
Theorem whole_forsaken_proj :
  let h := HFXWholeEx.whole_h ++ [LLeave _ 0] in
  HFXWhole.Forsaken HFMultiEx.cl2 HFExpectConnEx.px h 0 /\ UCand.AbandonedReq XTwoEx.J11 (hx2 HFMultiEx.cl2 HFExpectConnEx.px h) 0.
Proof.
  intros h. destruct HFXWholeEx.whole_forsaken as (s & R & Fs & _). split; [exact Fs|].
  exact (forsaken_abandoned _ _ _ _ _ _ _ _ R ltac:(vm_compute; reflexivity) Fs).
Qed.
