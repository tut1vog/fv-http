(** * SD-2.0-II: messages on the way down: witnesses (SD2-13, SD2-15, SD2-17)

    - [eight_lone]: for each part of [TRDown.Core2] a history in which it
      alone fails.
    - [same_octets_two_ways]: the same octets, twice within one response
      and in two responses.
    - [hint_kept], [left_out_kept]: the two hops need not carry the same
      interim messages.  [interim_as_final], [not_mended],
      [misplaced_refused]: what stays wrong.
    All are constructed: no system is shown to reach them. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXPairEx HFXOctets HFXOctetsEx
  XOneView TREnd TREndEx TRRep TRConv TRMach TREarly TRGround TRConsume TRBound TRJoint TRJoint TRJointEx TRSync TRSyncMake TRSyncEx TRApart TRWhen TRWhenEx TRFacts TRCore TRSeven TRDown.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.
Local Definition B (s : String.string) : bytes := String.list_byte_of_string s.
Local Abbreviation n5 := (len ta).

(** ** To compute *)
Definition near (n : nat) (x : item) : bool := match x with Sub s => sub_to s <? n | Do t => forallb (fun a => match a with Copy j _ _ _ | Fresh j _ => j <? n | _ => true end) (tn_acts t) end.
Lemma far_ready n d i : forallb (near n) d = true -> n <= i -> phase_of i d = Some Ready.
Proof.
  intros N L. unfold phase_of. generalize Ready. induction d as [|x d IH]; intros p; [reflexivity|]. cbn [forallb] in N. apply andb_true_iff in N as [Nx N]. cbn [fold_left]. replace (next i (Some p) x) with (Some p); [now apply IH|]. symmetry. destruct x as [t|s]; cbn [next near] in *.
  - replace (puts i t) with false; [reflexivity|]. symmetry. unfold puts. apply not_true_is_false. intros E. apply existsb_exists in E as (a & I & E). rewrite forallb_forall in Nx. specialize (Nx _ I). destruct a; try discriminate E; apply Nat.eqb_eq in E; apply Nat.ltb_lt in Nx; lia.
  - apply Nat.ltb_lt in Nx. now rewrite (proj2 (Nat.eqb_neq _ _)) by lia.
Qed.
Lemma living_by n d : forallb (near n) d = true -> forallb (fun i => match phase_of i d with Some _ => true | None => false end) (seq 0 n) = true -> Living d.
Proof.
  intros N F i E. destruct (Nat.lt_ge_cases i n) as [L|L]; [|rewrite (far_ready _ _ _ N L) in E; discriminate E]. rewrite forallb_forall in F. specialize (F i ltac:(apply in_seq; lia)). now rewrite E in F.
Qed.
Lemma not_living i d : phase_of i d = None -> ~ Living d.
Proof. intros E L. exact (L i E). Qed.
Ltac lives := apply (living_by 2); vm_compute; reflexivity.
(** Whether every message that names a response is made of its own. *)
Definition opens (d : tale) : list (nat * bool * (nat * nat)) := flat_map (fun x => match x with Sub (Open i l (Some k)) => [(i, l, k)] | _ => [] end) d.
Lemma opens_in d i l c k : In (Sub (Open i l (Some (c, k)))) d -> In (i, l, (c, k)) (opens d).
Proof. intros I. unfold opens. apply in_flat_map. exists (Sub (Open i l (Some (c, k)))). split; [exact I|now left]. Qed.
Definition madeb (l0 : list fact) (h : hist) (x : nat * bool * (nat * nat)) : bool := let '(i, l, (c, k)) := x in match nth_error (reads_in (wire c h)) k with
  | Some y => match nth_error (sent_ids c l0) (rd_owner y) with Some j => (j =? i) && (negb l || rd_final y) | None => false end | None => false end.
Lemma sourced_by d : option_map (fun s => forallb (madeb (st_log s) (base d)) (opens d)) (account (base d)) = Some true -> Sourced d.
Proof.
  destruct (account (base d)) as [s|] eqn:Q; [|discriminate]. intros [= F]. exists s. split; [exact Q|]. intros i l c k I. rewrite forallb_forall in F. specialize (F _ (opens_in _ _ _ _ _ I)). unfold madeb in F. destruct (nth_error (reads_in (wire c (base d))) k) as [y|] eqn:N; [|discriminate F].
  destruct (nth_error (sent_ids c (st_log s)) (rd_owner y)) as [j|] eqn:O; [|discriminate F]. apply andb_true_iff in F as [F1 F2]. apply Nat.eqb_eq in F1 as ->. exists y. split; [exact N|]. split; [exact O|]. intros ->. exact F2.
Qed.
Lemma truthful_by d : option_map (fun s => forallb (fun x => let '(i, _, (c, k)) := x in existsb (fun z => match z with Use i' c' k' => (i' =? i) && (c' =? c) && (k' =? k) | _ => false end) (st_log s)) (opens d)) (account (base d)) = Some true -> Truthful d.
Proof.
  destruct (account (base d)) as [s|] eqn:Q; [|discriminate]. intros [= F]. exists s. split; [exact Q|]. intros i l c k I. rewrite forallb_forall in F. specialize (F _ (opens_in _ _ _ _ _ I)). cbn in F. apply existsb_exists in F as (z & J & E). destruct z; try discriminate E.
  apply andb_true_iff in E as [E E3]. apply andb_true_iff in E as [E1 E2]. apply Nat.eqb_eq in E1, E2, E3. now subst.
Qed.
Ltac sourced := apply sourced_by; vm_compute; reflexivity.
Ltac truthful := apply truthful_by; vm_compute; reflexivity.

(** ** The eight parts of the new core, each wrong alone (SD2-17) *)
Inductive part2 := QBound | QSent | QLink | QLife | QFrom | QSwitch | QHop | QEnds.
Definition keeps (p : part2) (d : tale) : Prop := match p with
  | QBound => Boundary (base d) | QSent => Delivered (base d) | QLink => TransactionLink (base d) | QLife => Living d | QFrom => Sourced d | QSwitch => forall c, ~ BadSwitch (wire c (base d)) | QHop => HopRight (base d) | QEnds => EndGrounded (base d) end.
Definition Lone (p : part2) (d : tale) : Prop := RealTale d /\ ~ keeps p d /\ forall q, q <> p -> keeps q d.
Theorem core2_parts d : Core2 d <-> forall p, keeps p d.
Proof. split; [intros [B J L Lv S W H E] []; assumption|]. intros H. constructor; [exact (H QBound)|exact (H QSent)|exact (H QLink)|exact (H QLife)|exact (H QFrom)|exact (H QSwitch)|exact (H QHop)|exact (H QEnds)]. Qed.
Theorem not_implied2 p : (exists d, Lone p d) -> ~ (forall d, RealTale d -> (forall q, q <> p -> keeps q d) -> keeps p d).
Proof. intros (d & R & N & O) H. exact (N (H d R O)). Qed.

Definition whole (i : nat) (l : bool) (src : option (nat * nat)) (t : turn) : tale := [Sub (Open i l src); Do t; Sub (Close i)].
Definition asked2 := told (two_asked 0 1).

Definition d_bound : tale := told one_read ++ whole 0 true (Some (0, 0)) (onto 0 0 ra ra) ++ [Do (Turn [More 0 3] [] [])].
Definition d_sent : tale := asked2 ++ whole 1 true None (Turn [Pick 1 0 0; Copy 1 0 0 n5] [] []).
Definition d_link : tale := asked2 ++ whole 1 true None (Turn [Pick 1 0 0; Fresh 1 n5] [] [Conv 1 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)]).
Definition d_life : tale := asked2 ++ whole 0 true (Some (0, 0)) (onto 0 0 ra ra) ++ whole 0 true (Some (0, 0)) (Turn [Copy 0 0 0 n5] [] []).
Definition d_from : tale := asked2 ++ whole 1 true (Some (0, 0)) (Turn [Pick 1 0 0; Fresh 1 n5] [] []).
Definition d_switch : tale := told (removelast (two_asked 0 1) ++ [Turn [Hear 0 n5] [(0, gone_b)] []]) ++ whole 0 true (Some (0, 0)) (onto 0 0 ra ra).
Definition d_hop : tale := told undelivered.
Definition d_ends : tale := told began ++ whole 0 true (Some (0, 0)) taken ++ told [TRJointEx.over].
Lemma bases : base d_bound = read_on /\ base d_sent = unsaid /\ base d_link = remade /\ base d_life = twice /\ base d_from = own_words /\ base d_switch = tunnel_one /\ base d_hop = undelivered /\ base d_ends = too_soon.
Proof. repeat split; vm_compute; reflexivity. Qed.
Ltac plain := cbn [keeps]; repeat match goal with E : base ?d = _ |- context [base ?d] => rewrite E end.
Theorem bound_lone : Lone QBound d_bound.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct boundary_alone as (R & B & J & [K C S] & L & E). split; [split; [now rewrite E_b|truthful]|]. split; [unfold keeps; now rewrite E_b|]. intros [] N; try congruence; plain; try assumption; [now apply judged_delivered|lives|sourced|hop_r].
Qed.
Theorem sent_lone : Lone QSent d_sent.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct unsaid_apart as (R & _ & D & L & B & _ & _ & S & _ & E). split; [split; [now rewrite E_s|truthful]|]. split; [unfold keeps; now rewrite E_s|]. intros [] N; try congruence; plain; try assumption; [lives|sourced|hop_r].
Qed.
Theorem link_lone : Lone QLink d_link.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct remade_apart as (R & _ & L & B & D & _ & _ & S & _ & E). split; [split; [now rewrite E_l|truthful]|]. split; [unfold keeps; now rewrite E_l|]. intros [] N; try congruence; plain; try assumption; [lives|sourced|hop_r].
Qed.
Theorem life_lone : Lone QLife d_life.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct parts_and_twice as (_ & _ & _ & R & [B J [K C S] L E] & _ & _). split; [split; [now rewrite E_i|truthful]|]. split; [apply (not_living 0); vm_compute; reflexivity|]. intros [] N; try congruence; plain; try assumption; [now apply judged_delivered|sourced|hop_r].
Qed.
Theorem from_lone : Lone QFrom d_from.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct own_core as (R & [B D L _ _ S H E] & _). split; [split; [now rewrite E_f|truthful]|]. split; [|intros [] N; try congruence; plain; try assumption; lives].
  intros (s & Q & Sr). specialize (Sr 1 true 0 0 ltac:(unfold d_from, asked2; apply in_or_app; right; now left)) as (y & N & O & _). vm_compute in Q. injection Q as <-. vm_compute in N. injection N as <-. vm_compute in O. discriminate O.
Qed.
Theorem switch_lone : Lone QSwitch d_switch.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct switch_alone as ((R & B & J & _ & L & E) & K). split; [split; [now rewrite E_w|truthful]|]. split; [unfold keeps; rewrite E_w; exact tunnel_level|]. intros [] N; try congruence; plain; try assumption; [now apply judged_delivered|lives|sourced|hop_r].
Qed.
Theorem hop_lone : Lone QHop d_hop.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct unseen_yet as (R & [B J [K C S] L E] & _). split; [split; [now rewrite E_h|truthful]|]. split; [unfold keeps; rewrite E_h; intros H; exact (proj1 (not_hop undelivered 0 ltac:(vm_compute; reflexivity)) (hop_right_linked _ R H))|]. intros [] N; try congruence; plain; try assumption; [now apply judged_delivered|lives|sourced].
Qed.
Theorem ends_lone : Lone QEnds d_ends.
Proof.
  destruct bases as (E_b & E_s & E_l & E_i & E_f & E_w & E_h & E_e). destruct end_alone as (R & B & J & [K C S] & L & E). split; [split; [now rewrite E_e|truthful]|]. split; [unfold keeps; now rewrite E_e|]. intros [] N; try congruence; plain; try assumption; [now apply judged_delivered|lives|sourced|hop_r].
Qed.
Theorem eight_lone p : exists d, Lone p d.
Proof. destruct p; eexists; [exact bound_lone|exact sent_lone|exact link_lone|exact life_lone|exact from_lone|exact switch_lone|exact hop_lone|exact ends_lone]. Qed.

(** ** Given again: within a message, or in another (SD2-13) *)
(** The same octets once more: three of them, or all, within the one
    response.  The content may be damaged; the exchange is not. *)
Definition again_in : tale := asked2 ++ [Sub (Open 0 true (Some (0, 0))); Do (onto 0 0 ra ra); Do (Turn [Copy 0 0 0 3] [] []); Sub (Close 0)].
Definition all_in : tale := asked2 ++ [Sub (Open 0 true (Some (0, 0))); Do (onto 0 0 ra ra); Do (Turn [Copy 0 0 0 n5] [] []); Sub (Close 0)].
(** The octets are those of [d_life], where they are a second response. *)
Theorem same_octets_two_ways : base all_in = base d_life /\ Core2 all_in /\ ~ Core2 d_life /\ Resubmitted (base all_in).
Proof.
  assert (E : base all_in = twice) by (vm_compute; reflexivity). destruct parts_and_twice as (_ & _ & _ & R & [B J [K C S] L En] & _ & _). split; [now rewrite E, (proj1 (proj2 (proj2 (proj2 bases))))|].
  split; [|split; [intros C2; exact (proj1 (proj2 life_lone) (c2_living _ C2))|rewrite E; exact twice_resubmitted]]. constructor; rewrite ?E; try assumption; [now apply judged_delivered|lives|sourced|hop_r].
Qed.
Theorem again_kept : base again_in = stutter /\ RealTale again_in /\ Core2 again_in /\ ~ Core (base again_in).
Proof.
  assert (E : base again_in = stutter) by (vm_compute; reflexivity). destruct stutter_apart as (R & O & _ & H & _). split; [exact E|]. split; [split; [now rewrite E|truthful]|]. split; [|intros C; rewrite E in C; exact (O (co_once _ C))].
  constructor; rewrite ?E; [exact (H PBound ltac:(discriminate))|exact (judged_delivered _ R (H PAttr ltac:(discriminate)))| |lives|sourced|exact (H PSwitch ltac:(discriminate))|hop_r|exact (H PEnds ltac:(discriminate))].
  apply link_from_hop; [exact R|exact (H PAttr ltac:(discriminate))|exact (H PHop ltac:(discriminate))].
Qed.

(** ** An interim message first (SD2-14, SD2-15) *)
Definition hint_first : tale := asked2 ++ whole 0 false (Some (0, 0)) (Turn [Pick 0 0 0; Fresh 0 3] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp go_on_r)]) ++ whole 0 true (Some (0, 0)) (Turn [Copy 0 0 0 n5] [] [Conv 0 (0, 0) false Relay_ (h1rsp ra) (h1rsp ra)]).
Theorem hint_kept : base hint_first = told_first /\ RealTale hint_first /\ Core2 hint_first /\ ~ Core (base hint_first).
Proof.
  assert (E : base hint_first = told_first) by (vm_compute; reflexivity). destruct told_first_alone as ((R & K & H) & _). split; [exact E|]. split; [split; [now rewrite E|truthful]|]. split; [|intros C; rewrite E in C; exact (K (co_kind _ C))].
  constructor; rewrite ?E; [exact (H PBound ltac:(discriminate))|exact (judged_delivered _ R (H PAttr ltac:(discriminate)))| |lives|sourced|exact (H PSwitch ltac:(discriminate))|hop_r|exact (H PEnds ltac:(discriminate))].
  apply link_from_hop; [exact R|exact (H PAttr ltac:(discriminate))|exact (H PHop ltac:(discriminate))].
Qed.

(** An interim response given as the final one: wrong at once, and a true
    final message after it is refused as well. *)
Definition hint : response := mkResponse (1, 1) 100 (B "Continue") [] [] [].
Definition th : bytes := lines [B "HTTP/1.1 100 Continue"; []].
Local Abbreviation nh := (len th).
Definition got_h : xev := XcRead 0 hint 0 nh false MSend.
Definition one_asked : hist := [Turn [Write 0 0 (len ga)] [(0, XcStart 0 qa ga 0); (0, XcWrite ga); (0, XsArrive ga)] []; Turn [Begin 0 (len ga); End 0] [(0, XsTake 0 (Took qa) 0 (len ga) Reading false)] [];
  Turn [Say 0 0 nh] [(0, XsWrite th); (0, XcArrive th)] []; Turn [Hear 0 nh] [(0, got_h)] []].
Definition gives_hint : turn := Turn [Pick 0 0 0; Copy 0 0 0 nh] [] [Conv 0 (0, 0) false Relay_ (h1rsp hint) (h1rsp hint)].
Definition as_final : tale := told one_asked ++ whole 0 true (Some (0, 0)) gives_hint.
Definition as_hint : tale := told one_asked ++ whole 0 false (Some (0, 0)) gives_hint.
Lemma hint_real : Real (one_asked ++ [gives_hint]).
Proof.
  apply real_all. unfold one_asked, gives_hint. cbn [app]. fit. split; [vm_compute; reflexivity|]. exists (mkReading 0 hint 0 nh false), qa. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros H; vm_compute in H; congruence|intros H; vm_compute in H; congruence].
Qed.
Lemma hint_ends : EndGrounded (one_asked ++ [gives_hint]).
Proof.
  apply grounded_by; [reflexivity|]. change (wire 0 (one_asked ++ [gives_hint])) with ([XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsWrite th; XcArrive th] ++ [got_h]). apply no_bad_snoc; [on_facts|]. intros i a z fin D. inversion D; subst.
  apply end_by; [exact (start_stays [] _ 0 0 St_first)|]. exists qa, hint, CKeep. split; [is_fit hint CKeep|vm_compute; reflexivity].
Qed.
Theorem interim_as_final : Lone QFrom as_final /\ RealTale as_hint /\ Core2 as_hint.
Proof.
  assert (E : base as_final = one_asked ++ [gives_hint]) by reflexivity. assert (E' : base as_hint = one_asked ++ [gives_hint]) by reflexivity. pose proof hint_real as R. pose proof hint_ends as G.
  assert (Bd : Boundary (one_asked ++ [gives_hint])) by parts. assert (J : Attribution (one_asked ++ [gives_hint])) by parts.
  assert (S : forall c, ~ BadSwitch (wire c (one_asked ++ [gives_hint]))). { intros c. destruct (Nat.eq_dec c 0) as [->|N]; [|rewrite (off_wire (one_asked ++ [gives_hint]) c eq_refl N); apply stay_no; constructor]. no_switch. }
  assert (H : HopRight (one_asked ++ [gives_hint])) by hop_r. assert (L : TransactionLink (one_asked ++ [gives_hint])) by link. pose proof (judged_delivered _ R J) as D.
  split; [split; [split; [now rewrite E|truthful]|split; [|intros [] N; try congruence; unfold keeps; rewrite ?E; try assumption; lives]]|split; [split; [now rewrite E'|truthful]|constructor; rewrite ?E'; try assumption; [lives|sourced]]].
  intros (s & Q & Sr). specialize (Sr 0 true 0 0 ltac:(unfold as_final; apply in_or_app; right; now left)) as (y & N & _ & F). vm_compute in N. injection N as <-. discriminate (F eq_refl).
Qed.
(** What comes after does not mend it. *)
Theorem not_mended d : Real (base (as_final ++ d)) -> ~ Core2 (as_final ++ d).
Proof.
  intros R. apply core2_stays; [exact R| |intros C; exact (proj1 (proj2 (proj1 interim_as_final)) (c2_sourced _ C))].
  intros a b i l c k E. assert (O : a = told one_asked /\ c = 0 /\ k = 0).
  { unfold as_final, told, one_asked, whole in E. cbn [map app] in E. do 4 (destruct a as [|? a]; [discriminate E|cbn [app] in E; injection E as <- E]). destruct a as [|? a]; [injection E; intros; subst; repeat split|]. cbn [app] in E. injection E as <- E. do 2 (destruct a as [|? a]; [discriminate E|cbn [app] in E; injection E as <- E]). destruct a; discriminate E. }
  destruct O as (-> & -> & ->). exists (mkReading 0 hint 0 nh false), qa. split; reflexivity.
Qed.

(** An interim response read and left out, and the final one handed on:
    the two hops need not carry the same messages. *)
Definition got_after : xev := XcRead 0 ra nh (nh + n5) true MSend.
Definition two_said : hist := firstn 2 one_asked ++ [Turn [Say 0 0 nh] [(0, XsWrite th); (0, XcArrive th)] []; Turn [Say 0 0 n5] [(0, XsWrite ta); (0, XcArrive ta)] []; Turn [Hear 0 nh] [(0, got_h)] []; Turn [Hear 0 n5] [(0, got_after)] []].
Definition gives_after : turn := Turn [Pick 0 0 1; Copy 0 0 nh n5] [] [Conv 0 (0, 1) false Relay_ (h1rsp ra) (h1rsp ra)].
Definition left_out : tale := told two_said ++ whole 0 true (Some (0, 1)) gives_after.
(** A's interim response, told to B. *)
Definition misplaced : tale := told (one_asked ++ [Turn [Write 1 0 (len gb)] [(0, XcStart 1 qb gb (len ga)); (0, XcWrite gb); (0, XsArrive gb)] []]) ++ whole 1 false (Some (0, 0)) (Turn [Pick 1 0 0; Copy 1 0 0 nh] [] []).
Theorem left_out_kept : RealTale left_out /\ Core2 left_out.
Proof.
  assert (E : base left_out = two_said ++ [gives_after]) by reflexivity. assert (R : Real (two_said ++ [gives_after])).
  { apply real_all. unfold two_said, one_asked, gives_after. cbn [app firstn]. fit. split; [vm_compute; reflexivity|]. exists (mkReading 0 ra nh (nh + n5) true), qa. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [intros H; vm_compute in H; congruence|intros H; vm_compute in H; congruence]. }
  split; [split; [now rewrite E|truthful]|]. constructor; rewrite ?E; [parts|apply sent_right; vm_compute; reflexivity|link|lives|sourced| |hop_r|].
  - intros c. destruct (Nat.eq_dec c 0) as [->|N]; [|rewrite (off_wire (two_said ++ [gives_after]) c eq_refl N); apply stay_no; constructor]. no_switch.
  - apply grounded_by; [reflexivity|]. change (wire 0 (two_said ++ [gives_after])) with (([XcStart 0 qa ga 0; XcWrite ga; XsArrive ga; XsTake 0 (Took qa) 0 (len ga) Reading false; XsWrite th; XcArrive th; XsWrite ta; XcArrive ta] ++ [got_h]) ++ [got_after]).
    apply no_bad_snoc; [apply no_bad_snoc; [on_facts|]|]; intros i a z fin D; inversion D; subst; (apply end_by; [|]).
    + exact (start_stays [] _ 0 0 St_first).
    + exists qa, hint, CKeep. split; [is_fit hint CKeep|vm_compute; reflexivity].
    + apply (interim_stays _ 0 0 nh); [exact (start_stays [] _ 0 0 St_first)|]. exists qa, hint, CKeep. split; [is_fit hint CKeep|]. split; vm_compute; reflexivity.
    + exists qa, ra, CKeep. split; [is_fit ra CKeep|vm_compute; reflexivity].
Qed.
Theorem misplaced_refused : RealTale misplaced /\ ~ Sourced misplaced /\ ~ Core2 misplaced.
Proof.
  assert (N : ~ Sourced misplaced).
  { intros (s & Q & Sr). specialize (Sr 1 false 0 0 ltac:(unfold misplaced; apply in_or_app; right; now left)) as (y & N & O & _). vm_compute in Q. injection Q as <-. vm_compute in N. injection N as <-. vm_compute in O. discriminate O. }
  split; [split; [|truthful]|split; [exact N|intros C; exact (N (c2_sourced _ C))]]. replace (base misplaced) with (one_asked ++ [Turn [Write 1 0 (len gb)] [(0, XcStart 1 qb gb (len ga)); (0, XcWrite gb); (0, XsArrive gb)] []; Turn [Pick 1 0 0; Copy 1 0 0 nh] [] []]) by reflexivity.
  apply real_all. unfold one_asked. cbn [app]. fit.
Qed.
