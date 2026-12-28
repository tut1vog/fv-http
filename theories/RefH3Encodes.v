(** The encoder of the layer with the dynamic table, before any peer.

    [RefH3Joint] follows encoder and decoder of two of these programs. Here
    is the encoder alone, with everything that it has done: instructions,
    field sections, and the acknowledgments that it was told, of which
    nothing is assumed. It is an HF history all along, so that the capacity
    and the number of streams at risk stay within what the peer has
    announced, and no entry goes that is not acknowledged or that a section
    under way still needs ([coded_right]).

    What does a peer get? Say it keeps to RFC 9204: it has applied some of
    the instructions, in order, and has acknowledged no more than that.
    Then it reads back any section it has not acknowledged exactly as it
    was meant, if need be after the insertions it calls for
    ([coded_reads]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Spec HFHpackWire HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackInput HFQpackAudit HFQpackBridge HFQpackDecode HFQpackTransit
  HFH3ControlWire RefH3Message RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Press RefH3Joint.
Import ListNotations.

Inductive deed := Told (c : instruction) | Said (s : section) (fs : list field) | Heard_ (f : feedback).
Definition orders (l : list deed) := flat_map (fun o => match o with Told c => [c] | _ => [] end) l.
(** What the peer has said back, and what its octets [x] say up to [y]. *)
Definition hears (l : list deed) := flat_map (fun o => match o with Heard_ f => [f] | _ => [] end) l.
Lemma hears_app a b : hears (a ++ b) = hears a ++ hears b. Proof. apply flat_map_app. Qed.
Lemma hears_told cmds : hears (map Told cmds) = []. Proof. induction cmds as [|c cs IH]; [reflexivity|exact IH]. Qed.
Lemma hears_heard fs : hears (map Heard_ fs) = fs. Proof. induction fs as [|f fs IH]; [reflexivity|]. unfold hears in *. cbn [map flat_map app]. now rewrite IH. Qed.
Inductive reported x : list feedback -> bytes -> Prop :=
| RP_none : reported x [] x
| RP_more fs y f z : reported x fs y -> read_feedback HFHpackWire.unlimited y = Some (f,z) -> reported x (fs ++ [f]) z.
Lemma reported_trans x a y b z : reported x a y -> reported y b z -> reported x (a ++ b) z.
Proof. intros H. induction 1 as [|fs u f v _ IH R]; [now rewrite app_nil_r|]. rewrite app_assoc. now apply RP_more with u. Qed.
Lemma reported_more x a y w : reported x a y -> reported (x ++ w) a (y ++ w).
Proof. induction 1 as [|fs u f v _ IH R]; [constructor|]. apply RP_more with (u ++ w); [exact IH|]. exact (FvHttp.HFQpackInput.feedback_stable _ _ _ _ R w). Qed.
Definition put_orders l := flat_map put_instruction (orders l).
Definition legible c := read_instruction lim (put_instruction c) = Some (c,[]).
Inductive coded cap bound : encoder -> list deed -> Prop :=
| CO_start : coded cap bound (fresh cap bound) []
| CO_told e l c e' : coded cap bound e l -> update e c e' -> legible c -> coded cap bound e' (l ++ [Told c])
| CO_said e l s fs e' : coded cap bound e l -> emit e s fs e' -> written_section cap (stream s) s -> coded cap bound e' (l ++ [Said s fs])
| CO_heard e l f e' : coded cap bound e l -> respond e f = Some e' -> coded cap bound e' (l ++ [Heard_ f]).
Lemma orders_app a b : orders (a ++ b) = orders a ++ orders b. Proof. apply flat_map_app. Qed.
Lemma put_orders_app a b : put_orders (a ++ b) = put_orders a ++ put_orders b. Proof. unfold put_orders. now rewrite orders_app, flat_map_app. Qed.

Theorem coded_history cap bound e l : coded cap bound e l -> HFQpackState.history cap bound e.
Proof. induction 1 as [|e l c e' _ IH U _|e l s fs e' _ IH E _|e l f e' _ IH R]; [constructor|eapply HFQpackState.next; [exact IH|]..]; [now apply HFQpackState.change with c|now apply fields with s fs|now apply signal with f]. Qed.
(** Where a section that is still under way finds its fields. *)
Definition said_in l s fs := In (Said s fs) l.
Theorem coded_right cap bound e l : coded cap bound e l ->
  encoder_ok e /\ maximum (dynamic e) = cap /\ capacity (dynamic e) <= cap /\ budget e = bound /\ blocked_count (known e) (outstanding e) <= bound /\ dropped (dynamic e) <= known e /\
  replay lim (HFQpackTable.start cap) (put_orders l) (dynamic e) /\
  forall s, In s (outstanding e) -> 0 < ric s /\ exists fs, said_in l s fs /\ expand (dynamic e) (base s) (lines s) = Some fs /\ written_section cap (stream s) s.
Proof.
  intros H. assert (O : encoder_ok e) by exact (encoder_invariant _ _ _ (coded_history _ _ _ _ H)). split; [exact O|].
  enough (X : maximum (dynamic e) = cap /\ budget e = bound /\ dropped (dynamic e) <= known e /\ replay lim (HFQpackTable.start cap) (put_orders l) (dynamic e) /\
    forall s, In s (outstanding e) -> 0 < ric s /\ exists fs, said_in l s fs /\ expand (dynamic e) (base s) (lines s) = Some fs /\ written_section cap (stream s) s).
  { destruct X as (A & B & C & D & E). split; [exact A|]. pose proof O as ((F & _) & _ & _ & Bd). split; [now rewrite A in F|]. split; [exact B|]. split; [unfold bounded, within_limit in Bd; now rewrite B in Bd|auto]. }
  clear O. induction H as [|e l c e' H IH U T|e l s fs e' H IH Em W|e l f e' H IH R].
  - split; [reflexivity|]. split; [reflexivity|]. split; [apply le_n|]. split; [constructor|]. intros s [].
  - pose proof (encoder_invariant _ _ _ (coded_history _ _ _ _ H)) as (_ & _ & Pi & _). destruct IH as (A & B & C & D & E). pose proof U as (_ & t & Ap & Ev & ->). cbn [dynamic budget known outstanding] in *. destruct (apply_dropped _ _ _ Ap) as (D1 & M1 & Lk).
    split; [congruence|]. split; [exact B|]. split; [|split].
    + destruct (Nat.le_gt_cases (dropped t) (dropped (dynamic e))) as [X|X]; [lia|]. destruct (Ev (dropped t - 1) ltac:(lia) ltac:(lia)) as [Y _]. lia.
    + rewrite put_orders_app. eapply extend; [exact D|]. unfold put_orders, encoder_input. change (flat_map put_instruction (orders [Told c])) with (put_instruction c ++ []). rewrite app_nil_r, T. now rewrite Ap.
    + intros s I. destruct (E _ I) as (P & fs & Sa & X & W). split; [exact P|]. exists fs. split; [apply in_or_app; now left|]. split; [|exact W]. rewrite (expand_agree (dynamic e)); [exact X|]. intros i Ri. apply Lk. destruct (Pi _ I) as [_ Pi']. destruct (Pi' i Ri) as [L1 L2].
      split; [|exact L2]. exact (referenced_stays _ _ _ _ _ U L1 I Ri).
  - destruct IH as (A & B & C & D & E). pose proof Em as (_ & X & _ & ->). cbn [dynamic budget known outstanding]. do 3 (split; [assumption|]). split; [rewrite put_orders_app; unfold put_orders at 2; cbn [orders flat_map]; now rewrite app_nil_r|].
    intros q I. unfold remember in I. assert (Old : In q (outstanding e) -> 0 < ric q /\ exists gs, said_in (l ++ [Said s fs]) q gs /\ expand (dynamic e) (base q) (lines q) = Some gs /\ written_section cap (stream q) q).
    { intros J. destruct (E _ J) as (P & gs & Sa & Y & Wq). split; [exact P|]. exists gs. split; [apply in_or_app; now left|auto]. }
    destruct (ric s =? 0) eqn:Z; [now apply Old|]. apply in_app_or in I as [I|[<-|[]]]; [now apply Old|]. apply Nat.eqb_neq in Z. split; [lia|]. exists fs. split; [apply in_or_app; right; now left|auto].
  - destruct IH as (A & B & C & D & E). destruct (feedback_progress _ _ _ R) as (K & I & Dy & Bu). rewrite Dy, Bu. do 2 (split; [assumption|]). split; [lia|]. split; [rewrite put_orders_app; unfold put_orders at 2; cbn [orders flat_map]; now rewrite app_nil_r|].
    intros s J. destruct (E _ (I _ J)) as (P & fs & Sa & X). split; [exact P|]. exists fs. split; [apply in_or_app; now left|exact X].
Qed.

Lemma updates_coded cap bound e l cmds e' : coded cap bound e l -> updates e cmds e' -> Forall legible cmds -> coded cap bound e' (l ++ map Told cmds).
Proof.
  intros H U. revert l H. induction U as [e|e c e1 cs e2 U _ IH]; intros l H F; cbn [map]; [now rewrite app_nil_r|]. inversion F as [|? ? F1 F2]; subst. change (Told c :: map Told cs) with ([Told c] ++ map Told cs). rewrite app_assoc. apply IH; [|exact F2]. now apply CO_told with e.
Qed.
Lemma orders_told cmds : orders (map Told cmds) = cmds. Proof. induction cmds as [|c cs IH]; [reflexivity|]. unfold orders in *. cbn [map flat_map app]. now rewrite IH. Qed.

(** ** The peer *)
(** What a section says is settled when it is written, for it cannot be
    told from the section how it was meant: here for one that needs
    nothing of the table. *)
Lemma coded_plain cap bound e l s fs : coded cap bound e l -> said_in l s fs -> written_section cap (stream s) s /\ (ric s = 0 -> forall t, expand t (base s) (lines s) = Some fs).
Proof.
  induction 1 as [|e l c e' _ IH _ _|e l s' fs' e' _ IH Em W|e l f e' _ IH _]; [intros []|..]; unfold said_in in *; intros I; apply in_app_or in I as [I|[I|[]]]; try discriminate; auto.
  injection I as -> ->. split; [exact W|]. intros Z t. destruct Em as (R & X & _). rewrite (expand_agree (dynamic e)); [exact X|]. intros i Ri. exfalso.
  change (references (base s) (lines s)) with (refs s) in Ri. pose proof (minimum_above _ _ Ri) as M. unfold needed in R. lia.
Qed.
Theorem coded_reads cap bound e l s fs u x : coded cap bound e l -> small (N.of_nat cap) -> said_in l s fs ->
  replay lim u x (dynamic e) -> (ric s = 0 \/ (In s (outstanding e) /\ expand (dynamic e) (base s) (lines s) = Some fs /\ known e <= inserted u)) ->
  parse_section lim u (stream s) (block_in cap s) = Some s /\
  decode_section u false s = if inserted u <? ric s then Wait else Decoded fs.
Proof.
  intros H Sm Sa Rp Q. destruct (coded_right _ _ _ _ H) as (O & M & _ & _ & _ & K & _ & Os). destruct (coded_plain _ _ _ _ _ _ H Sa) as [W Pl]. destruct (replay_keeps _ _ _ _ Rp) as (R1 & R2 & R3 & R4).
  assert (Mu : maximum u = cap) by congruence. pose proof (ws_ric _ _ _ W) as Rs.
  assert (De : (inserted u <? ric s) = false -> expand u (base s) (lines s) = Some fs -> decode_section u false s = Decoded fs).
  { intros L X. unfold decode_section. rewrite L, Rs, Nat.ltb_irrefl. cbn [andb orb]. now rewrite X. }
  destruct Q as [Z|(I & X & Kn)].
  - split.
    + rewrite <- Mu. apply section_back_wide; [now rewrite Mu|now rewrite Mu|lia].
    + rewrite (proj2 (Nat.ltb_ge _ _)) by lia. apply De; [apply Nat.ltb_ge; lia|now apply Pl].
  - destruct (Os _ I) as (P & _). pose proof O as (F & Ki & Pi & _). destruct (Pi _ I) as [Le Ref]. assert (P' : 0 < minimum (refs s)) by (rewrite Rs in P; exact P). destruct (minimum_met _ P') as (i & Ri & Mi). unfold needed in Rs. destruct (Ref _ Ri) as [I1 I2].
    split.
    + rewrite <- Mu. apply section_back_wide; [now rewrite Mu|now rewrite Mu|]. intros _. rewrite Mu. pose proof (entries_few _ F) as En. rewrite M in En. unfold inserted in *. lia.
    + destruct (inserted u <? ric s) eqn:L; [unfold decode_section; now rewrite L|]. apply De; [reflexivity|]. apply Nat.ltb_ge in L. rewrite (expand_agree (dynamic e)); [exact X|]. intros j Rj. destruct (Ref _ Rj) as [J1 J2]. symmetry. apply R4. pose proof (minimum_above (refs s) j Rj). lia.
Qed.
