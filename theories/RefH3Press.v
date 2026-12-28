(** Writing field sections with the dynamic table, RFC 9204 §§2.1, 4.3–4.5.

    [press] turns the fields of one message head into instructions for the
    peer's table and a field section that refers to it.  Every step is one
    of HF's encoder ([HFQpackState.update], [emit]): nothing is evicted that
    has not been acknowledged or that a section on its way still needs, and
    no more streams may block than the peer has announced.  Where that
    cannot be, the section makes do with what the peer is known to have,
    and in the last resort with the static table and literals.

    [section_back]: the peer reads the very section that was meant, although
    the count in its prefix is only sent modulo twice the size of the table. *)
From Stdlib Require Import List Bool Arith NArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec HFUri QpackStatic HFHpackWire HFQpackCompletion HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackInput HFQpackAudit HFQpackDecode
  HFH3ControlWire RefH3Message RefH3Wire RefH3Mind RefH3App RefH3Say.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.

(** ** The program *)
(** Fields whose value a stranger who shares the connection must not be
    able to guess octet by octet are not put into the table (§7.1). *)
Definition private_names := [HFUri.B "authorization"; HFUri.B "cookie"; HFUri.B "proxy-authorization"; HFUri.B "set-cookie"].
Definition worth (f : field) := negb (existsb (bytes_eqb (fst f)) private_names).
Definition evictableb e i := (i <? known e) && forallb (fun s => negb (existsb (Nat.eqb i) (refs s))) (outstanding e).
Definition learn1 e (f : field) : encoder * list instruction :=
  let t := dynamic e in
  let t' := append t f in
  if match static_row f, find_dynamic t (by_value f) with None,None => true | _,_ => false end && worth f && (0 <? maximum t) && (cost f <=? capacity t)
     && forallb (evictableb e) (seq (dropped t) (dropped t' - dropped t))
  then (Encoder t' (known e) (outstanding e) (budget e),[Insert f]) else (e,[]).
Fixpoint learn e (fs : list field) : encoder * list instruction :=
  match fs with [] => (e,[]) | f :: r => let '(e1,c) := learn1 e f in let '(e2,d) := learn e1 r in (e2,c ++ d) end.
(** The entry for a field, among those before [top]. *)
Definition pick t top (f : field) : option nat :=
  match static_row f with
  | Some _ => None
  | None => match find_dynamic t (by_value f) with Some i => if (i <? top) && (inserted t - i <? vlimit) then Some i else None | None => None end end.
Definition some (o : option nat) := match o with Some i => [i] | None => [] end.
Definition section_with t top id (fs : list field) : section :=
  let n := minimum (flat_map (fun f => some (pick t top f)) fs) in
  SectionData id n n (map (fun f => match pick t top f with Some i => Indexed (Before (n - S i)) | None => plain_line f end) fs).
Definition block_in max s := put_section max (ric s) (lines s).
Definition may_send e s := (blocked_count (known e) (remember (outstanding e) s) <=? budget e) && (length (block_in (maximum (dynamic e)) s) <? vlimit).
Definition press e id fs : encoder * list instruction * section :=
  let '(e1,cmds) := learn e fs in
  let s1 := section_with (dynamic e1) (inserted (dynamic e1)) id fs in
  let s2 := section_with (dynamic e1) (known e1) id fs in
  let s := if may_send e1 s1 then s1 else if may_send e1 s2 then s2 else plain_section id fs in
  (Encoder (dynamic e1) (known e1) (remember (outstanding e1) s) (budget e1),cmds,s).

(** ** The instructions *)
Lemma append_dropped t f : dropped t <= dropped (append t f).
Proof. unfold append, shrink. cbn [dropped]. lia. Qed.
Lemma learn1_right e f e1 c : learn1 e f = (e1,c) -> (e1 = e /\ c = []) \/ (c = [Insert f] /\ update e (Insert f) e1).
Proof.
  unfold learn1. destruct (_ && _ && _ && _ && _) eqn:G; intros [= <- <-]; [right|now left]. split; [reflexivity|].
  rewrite !andb_true_iff in G. destruct G as [[[[_ _] M] C] Ev]. apply Nat.ltb_lt in M. split; [exact M|]. eexists. split; [cbn [apply_instruction resolve]; now rewrite C|]. split; [|reflexivity].
  intros i L1 L2. rewrite forallb_forall in Ev. specialize (Ev i ltac:(apply in_seq; pose proof (append_dropped (dynamic e) f); lia)). unfold evictableb in Ev. apply andb_true_iff in Ev as [K O]. apply Nat.ltb_lt in K. split; [exact K|].
  intros s S I. rewrite forallb_forall in O. specialize (O _ S). apply negb_true_iff in O. assert (existsb (Nat.eqb i) (refs s) = true) by (apply existsb_exists; exists i; split; [exact I|apply Nat.eqb_refl]). congruence.
Qed.
Inductive updates : encoder -> list instruction -> encoder -> Prop :=
| U_none e : updates e [] e
| U_more e c e1 cs e2 : update e c e1 -> updates e1 cs e2 -> updates e (c :: cs) e2.
Lemma learn_right fs : forall e e1 c, learn e fs = (e1,c) -> updates e c e1 /\ Forall (fun x => exists f, x = Insert f /\ In f fs) c.
Proof.
  induction fs as [|f fs IH]; intros e e1 c; cbn [learn]; [intros [= <- <-]; split; constructor|].
  destruct (learn1 e f) as [e2 a] eqn:E. destruct (learn e2 fs) as [e3 b] eqn:F. intros [= <- <-]. destruct (IH _ _ _ F) as [U I].
  assert (I' : Forall (fun x => exists f0, x = Insert f0 /\ In f0 (f :: fs)) b) by (eapply Forall_impl; [|exact I]; intros x (g & -> & G); exists g; split; [reflexivity|now right]).
  destruct (learn1_right _ _ _ _ E) as [[-> ->]|[-> X]]; cbn [app]; [auto|]. split; [econstructor; eauto|]. constructor; [exists f; split; [reflexivity|now left]|exact I'].
Qed.
Lemma updates_same e cs e' : updates e cs e' -> known e' = known e /\ outstanding e' = outstanding e /\ budget e' = budget e /\ maximum (dynamic e') = maximum (dynamic e).
Proof.
  induction 1 as [|e c e1 cs e2 (_ & t & A & _ & ->) _ IH]; [auto|]. cbn [known outstanding budget dynamic] in IH. destruct IH as (-> & -> & -> & ->). repeat split.
  destruct c; cbn [apply_instruction] in A; [destruct (_ <=? _); [|discriminate]|destruct (resolve _ _); [|discriminate]; destruct (_ <=? _); [|discriminate]..]; injection A as <-; reflexivity.
Qed.
Lemma updates_ok e cs e' : encoder_ok e -> updates e cs e' -> encoder_ok e'.
Proof. intros O. induction 1 as [|e c e1 cs e2 U _ IH]; [exact O|]. apply IH. eapply encoder_preserved; [exact O|]. now apply HFQpackState.change with c. Qed.

(** ** The section *)
Lemma by_value_same f g : by_value f g = true -> g = f.
Proof. unfold by_value, by_name. rewrite andb_true_iff, !bytes_eqb_eq. destruct f, g. cbn. now intros [-> ->]. Qed.
Lemma pick_right t top f i : pick t top f = Some i -> lookup t i = Some f /\ i < top /\ inserted t - i < vlimit.
Proof.
  unfold pick. destruct (static_row f); [discriminate|]. destruct (find_dynamic _ _) as [j|] eqn:E; [|discriminate]. destruct (_ && _) eqn:G; [|discriminate]. intros [= ->].
  apply andb_true_iff in G as [A B]. apply Nat.ltb_lt in A, B. split; [|auto]. unfold find_dynamic in E. destruct (first_match _ _) as [k|] eqn:M; [|discriminate]. injection E as <-.
  apply match_found in M as (g & N & V). apply by_value_same in V as ->. unfold lookup. rewrite (proj2 (Nat.ltb_ge _ _)) by lia. now replace (dropped t + k - dropped t) with k by lia.
Qed.
Lemma minimum_above l i : In i l -> i < minimum l.
Proof. apply (proj1 (minimum_spec l (minimum l)) (le_n _)). Qed.
Lemma plain_referral n f : referral n (plain_line f) = None.
Proof. unfold plain_line. now destruct (static_row f). Qed.
Lemma plain_material t b f : materialize t b (plain_line f) = Some f.
Proof. unfold plain_line. destruct (static_row f) eqn:E; [|reflexivity]. now apply static_right in E. Qed.
Definition back n (o : option nat) f := match o with Some i => Indexed (Before (n - S i)) | None => plain_line f end.
Lemma back_refers n o f : (forall i, o = Some i -> i < n) -> referral n (back n o f) = o.
Proof. intros H. destruct o as [i|]; [|apply plain_referral]. specialize (H i eq_refl). cbn. unfold relative. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. f_equal. lia. Qed.
Lemma section_refs t top id fs : refs (section_with t top id fs) = flat_map (fun f => some (pick t top f)) fs.
Proof.
  unfold refs, section_with. cbn [base lines]. set (n := minimum _).
  assert (H : forall f, In f fs -> forall i, pick t top f = Some i -> i < n) by (intros f I i E; apply minimum_above, in_flat_map; exists f; split; [exact I|rewrite E; now left]).
  clearbody n. induction fs as [|f fs IH]; [reflexivity|]. cbn [map references flat_map]. change (match pick t top f with Some i => _ | None => _ end) with (back n (pick t top f) f).
  rewrite back_refers by (apply H; now left). rewrite IH by (intros g G; apply H; now right). now destruct (pick t top f).
Qed.
Lemma section_expands t top id fs : expand t (base (section_with t top id fs)) (lines (section_with t top id fs)) = Some fs.
Proof.
  unfold section_with. cbn [base lines]. set (n := minimum _).
  assert (H : forall f, In f fs -> forall i, pick t top f = Some i -> i < n) by (intros f I i E; apply minimum_above, in_flat_map; exists f; split; [exact I|rewrite E; now left]).
  clearbody n. apply preserves_order. induction fs as [|f fs IH]; [constructor|]. cbn [map]. constructor; [|apply IH; intros g G; apply H; now right].
  destruct (pick t top f) as [i|] eqn:E; [|apply plain_material]. specialize (H f (or_introl eq_refl) i E). apply pick_right in E as [L _]. cbn. unfold relative. rewrite (proj2 (Nat.ltb_lt _ _)) by lia. now replace (n - S (n - S i)) with i by lia.
Qed.
Lemma section_top t top id fs : ric (section_with t top id fs) <= top.
Proof.
  change (ric (section_with t top id fs)) with (minimum (flat_map (fun f => some (pick t top f)) fs)). apply minimum_spec. intros i I. apply in_flat_map in I as (f & _ & I).
  destruct (pick t top f) as [j|] eqn:E; [|destruct I]. destruct I as [<-|[]]. now apply pick_right in E.
Qed.
Lemma section_tame t top id fs : top <= inserted t -> forallb sized fs = true -> Forall tame (lines (section_with t top id fs)).
Proof.
  intros T Z. pose proof (section_top t top id fs) as N. change (ric _) with (minimum (flat_map (fun f => some (pick t top f)) fs)) in N. unfold section_with. cbn [lines]. set (n := minimum _) in *. clearbody n.
  apply Forall_map, Forall_forall. intros f I. rewrite forallb_forall in Z. destruct (pick t top f) as [i|] eqn:E; [|now apply plain_tame, Z]. apply pick_right in E as (_ & _ & V). cbn [tame]. unfold small, vlimit in *. lia.
Qed.
(** What is said of a section when it is written. *)
Record written_section max id s : Prop := {
  ws_stream : stream s = id;
  ws_ric : ric s = needed s;
  ws_base : base s = ric s;
  ws_tame : Forall tame (lines s);
  ws_short : length (block_in max s) < vlimit }.
Theorem press_right e id fs e' cmds s : encoder_ok e -> fits fs = true -> press e id fs = (e',cmds,s) ->
  exists e1, updates e cmds e1 /\ emit e1 s fs e' /\ written_section (maximum (dynamic e)) id s /\ Forall (fun x => exists f, x = Insert f /\ In f fs) cmds.
Proof.
  intros O F. unfold press. destruct (learn e fs) as [e1 c] eqn:L. destruct (learn_right _ _ _ _ L) as [U I]. pose proof (updates_ok _ _ _ O U) as O1. destruct (updates_same _ _ _ U) as (_ & _ & _ & M).
  set (s1 := section_with _ (inserted _) id fs). set (s2 := section_with _ (known e1) id fs). intros [= <- <- <-]. exists e1. split; [exact U|]. rewrite <- M.
  unfold fits in F. apply andb_true_iff in F as [Z Ln]. apply Nat.ltb_lt in Ln.
  assert (Good : forall top, top <= inserted (dynamic e1) -> let s := section_with (dynamic e1) top id fs in may_send e1 s = true -> emit e1 s fs (Encoder (dynamic e1) (known e1) (remember (outstanding e1) s) (budget e1)) /\ written_section (maximum (dynamic e1)) id s).
  { intros top T s G. unfold may_send in G. apply andb_true_iff in G as [B Sh]. apply Nat.leb_le in B. apply Nat.ltb_lt in Sh. assert (R : ric s = needed s) by (unfold needed, s; now rewrite section_refs).
    split; [split; [exact R|]; split; [apply section_expands|]; split; [exact B|reflexivity]|]. constructor; auto. now apply section_tame. }
  destruct O1 as (_ & K & _ & Bd). destruct (may_send e1 s1) eqn:G1; [destruct (Good _ (le_n _) G1); auto|]. destruct (may_send e1 s2) eqn:G2; [destruct (Good _ K G2); auto|].
  assert (R : refs (plain_section id fs) = []) by apply plain_none. split; [|split; [constructor|exact I]].
  - split; [unfold needed; now rewrite R|]. split; [apply plain_says|]. split; [exact Bd|reflexivity].
  - reflexivity.
  - unfold needed. now rewrite R.
  - reflexivity.
  - apply Forall_map, Forall_forall. intros f J. rewrite forallb_forall in Z. now apply plain_tame, Z.
  - exact Ln.
Qed.

(** ** The peer reads it back *)
Lemma reconstruct_right max total n : 0 < max / 32 -> 0 < n -> n <= total + max / 32 -> total < n + max / 32 -> reconstruct max total (encode_required max n) = Some n.
Proof.
  intros S0 N L1 L2. unfold encode_required. rewrite (proj2 (Nat.eqb_neq _ _)) by lia. unfold reconstruct. set (s := max / 32) in *. set (p := 2 * s). assert (P : p <> 0) by lia.
  pose proof (Nat.mod_upper_bound n p P) as R. rewrite (proj2 (Nat.ltb_lt _ _) R). pose proof (Nat.div_mod_eq n p) as E1. pose proof (Nat.div_mod_eq (total + s) p) as E2. pose proof (Nat.mod_upper_bound (total + s) p P) as R2.
  set (a := n / p) in *. set (r := n mod p) in *. set (q := (total + s) / p) in *. set (b := (total + s) mod p) in *.
  assert (Q : (r <= b /\ a = q) \/ (b < r /\ q = S a)).
  { destruct (Nat.le_gt_cases r b) as [C|C]; [left|right]; split; auto; unfold p in *; nia. }
  destruct Q as [[C ->]|[C ->]].
  - rewrite (proj2 (Nat.ltb_ge _ _)) by lia. replace (q * p + r) with n by lia. now rewrite (proj2 (Nat.eqb_neq _ _)) by lia.
  - rewrite (proj2 (Nat.ltb_lt _ _)) by lia. replace (S a * p + r - p) with n by lia. now rewrite (proj2 (Nat.eqb_neq _ _)) by lia.
Qed.
Lemma encode_small max n : 0 < max / 32 -> small (N.of_nat max) -> small (N.of_nat (encode_required max n)).
Proof.
  intros P L. unfold encode_required. destruct (n =? 0); [unfold small; cbn; lia|]. pose proof (Nat.Div0.mul_div_le max 32).
  pose proof (Nat.mod_upper_bound n (2 * (max / 32)) ltac:(lia)). unfold small in *. lia.
Qed.
(** The peer may have announced a table of any size that SETTINGS can say. *)
Theorem section_back_wide t id s : written_section (maximum t) id s -> small (N.of_nat (maximum t)) -> (0 < ric s -> 0 < maximum t / 32 /\ ric s <= inserted t + maximum t / 32 /\ inserted t < ric s + maximum t / 32) ->
  parse_section lim t id (block_in (maximum t) s) = Some s.
Proof.
  intros [W1 _ W3 W4 _] M H. destruct s as [i n b ls]. cbn [stream ric base lines] in *. subst i b. unfold block_in. cbn [ric lines]. destruct n as [|n]; [now apply plain_back|].
  destruct (H ltac:(lia)) as (A & B & C). unfold parse_section, put_section. rewrite (number_back 8 0 _ _ ltac:(lia) eq_refl ltac:(cbn; lia) (encode_small _ _ A M)).
  pose proof (number_back 7 0 0 (flat_map put_line ls) ltac:(lia) eq_refl ltac:(cbn; lia) ltac:(unfold small; cbn; lia)) as N.
  change (N.of_nat 0) with 0%N in *. change (prefixed 0 7 0) with [x00] in *. cbn [app] in *. rewrite N, (reconstruct_right _ _ _ A (Nat.lt_0_succ n) B C). change (flag x00 7) with false.
  cbn [section_base]. rewrite Nat.add_0_r. now rewrite (enough_fuel _ _ _ (lines_back _ W4) _ (le_n _)).
Qed.
Corollary section_back t id s : written_section (maximum t) id s -> maximum t < vlimit -> (0 < ric s -> 0 < maximum t / 32 /\ ric s <= inserted t + maximum t / 32 /\ inserted t < ric s + maximum t / 32) ->
  parse_section lim t id (block_in (maximum t) s) = Some s.
Proof. intros W L. apply section_back_wide; [exact W|]. unfold small, vlimit in *. lia. Qed.

(** ** The instructions on the wire *)
Theorem instruction_back c r : match c with SetCapacity n => small (N.of_nat n) | Insert (n,v) => small (N.of_nat (length n)) /\ small (N.of_nat (length v)) | _ => False end ->
  read_instruction lim (put_instruction c ++ r) = Some (c,r).
Proof.
  destruct c as [n|[n v]|? ? ?|?]; cbn [put_instruction]; try contradiction; intros T.
  - pose proof (number_back 5 32 n r ltac:(lia) eq_refl ltac:(cbn; lia) T) as X. unfold prefixed in *. cbn [app] in *. set (j := N.min _ _) in *.
    assert (J : (j < 2 ^ N.of_nat 5)%N) by (unfold j; cbn; lia). pose proof (high_bits 32 5 32 j ltac:(vm_compute; reflexivity) J) as H. cbn [read_instruction].
    rewrite (H 7%N), (H 6%N), (H 5%N) by (cbn; first [tauto|lia]). cbn [N.testbit Pos.testbit]. cbv iota. now rewrite X.
  - destruct T as [T1 T2]. unfold put_text at 1. rewrite <- !app_assoc.
    pose proof (text_back 5 64 n (put_text 0 7 v ++ r) ltac:(lia) eq_refl ltac:(cbn; lia) T1 (fun i Li => high_bits 64 5 32 i ltac:(vm_compute; reflexivity) Li 5%N ltac:(cbn; tauto) ltac:(cbn; lia))) as X.
    assert (Y : literal lim 7 (put_text 0 7 v ++ r) = Some (v,r)).
    { unfold put_text. rewrite <- app_assoc. apply text_back; [lia|reflexivity|cbn; lia|exact T2|]. intros i Li. exact (high_bits 0 7 128 i ltac:(vm_compute; reflexivity) Li 7%N ltac:(cbn; tauto) ltac:(cbn; lia)). }
    unfold prefixed in *. cbn [app] in *. set (j := N.min _ _) in *. assert (J : (j < 2 ^ N.of_nat 5)%N) by (unfold j; cbn; lia). pose proof (high_bits 64 5 32 j ltac:(vm_compute; reflexivity) J) as H. cbn [read_instruction].
    rewrite (H 7%N), (H 6%N) by (cbn; first [tauto|lia]). cbn [N.testbit Pos.testbit]. cbv iota. now rewrite X, Y.
Qed.
