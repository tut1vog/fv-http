(** Which message is which, and where in the octets it stands.

    Two streams may carry the same octets, so equal content shows nothing
    about the origin of a message ([content_is_no_origin]). A message head
    is named here by its stream, by its ordinal among the heads there
    (interim responses, the final one, trailers), and by the octets of
    that stream it takes up. All of this is read off the octets
    ([instances]) and only grows with them ([instances_grow]).

    [placed] ties each field section that a program has taken to its
    instance and, by way of the log, to the QPACK section it was decoded
    from, with the dynamic table or without.  [crossed] is about two
    programs, one at each end, when the transport delivers each stream in
    order and without change: what one has read of a stream is the start of
    what the other has written there, event for event, and each instance
    read is the one written with that stream, ordinal and range.

    This is what a closed system of the two programs over HTTP/3 has to
    start from.  The system itself, how the two sides take turns, and that
    everything arrives are in [RefH3Pair] and [RefH3Closed]. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support.
From FvHttp Require RefH2App XOne.
Import ListNotations.

(** ** Instances *)
Record inst := Inst {
  i_stream : nat;
  i_ordinal : nat;      (* among the heads of its stream and direction *)
  i_from : nat;         (* its first octet there *)
  i_to : nat;           (* the first after it *)
  i_block : bytes }.    (* the encoded field section *)
Fixpoint spans fuel off (x : bytes) : list (nat * nat * frame) :=
  match fuel with
  | 0 => []
  | S n => match read_one Open x with
      | Next f y => let k := length x - length y in (off,off + k,f) :: spans n (off + k) y
      | _ => [] end end.
Fixpoint heads id ord (l : list (nat * nat * frame)) : list inst :=
  match l with
  | [] => []
  | (a,b,FHeaders w) :: l => Inst id ord a b w :: heads id (S ord) l
  | _ :: l => heads id ord l end.
Definition instances id x := heads id 0 (spans (length x) 0 x).

(** One frame takes up its own octets and no others. *)
Lemma frame_octets x f y : read_one Open x = Next f y -> exists w, x = w ++ y /\ w <> [] /\ read_one Open w = Next f [].
Proof.
  intros R. pose proof (exact_next _ _ _ _ R) as (r & E & D & _). destruct (envelope_exact _ _ _ E) as (mid & body & T1 & T2 & B & _).
  destruct (integer_head _ _ _ T1) as (h1 & -> & H1), (integer_head _ _ _ T2) as (h2 & -> & H2). exists (h1 ++ h2 ++ HFH3ControlWire.payload r). rewrite B, <- !app_assoc. split; [reflexivity|]. split; [destruct h1; discriminate|].
  unfold read_one, envelope. pose proof (HFInterimSeries.integer_suffix _ _ _ (h2 ++ HFH3ControlWire.payload r) H1) as X1. pose proof (HFInterimSeries.integer_suffix _ _ _ (HFH3ControlWire.payload r) H2) as X2. cbn [app] in X1, X2. rewrite X1, X2, Nat.leb_refl, firstn_all, skipn_all.
  replace (Raw (tag r) (HFH3ControlWire.payload r)) with r by (now destruct r). now rewrite D.
Qed.
Lemma spans_enough : forall n m off x, length x <= n -> length x <= m -> spans n off x = spans m off x.
Proof.
  induction n as [|n IH]; intros [|m] off x A B; try reflexivity.
  - destruct x; [|cbn in A; lia]. reflexivity.
  - destruct x; [|cbn in B; lia]. reflexivity.
  - cbn [spans]. destruct (read_one Open x) as [| | | |f y] eqn:R; try reflexivity. destruct (frame_octets _ _ _ R) as (w & -> & N & _). f_equal. apply IH; rewrite length_app in *; destruct w; try contradiction; cbn [length] in *; lia.
Qed.
Lemma spans_grow : forall n off x z, length x <= n -> exists more, spans (length (x ++ z)) off (x ++ z) = spans n off x ++ more.
Proof.
  induction n as [|n IH]; intros off x z L; [cbn [spans app]; eauto|]. cbn [spans]. destruct (read_one Open x) as [| | | |f y] eqn:R; try (cbn [app]; eauto; fail).
  destruct (frame_octets _ _ _ R) as (w & -> & N & _). pose proof (read_more _ _ _ z R) as R'. destruct w as [|b w]; [contradiction|]. cbn [app length] in L. rewrite length_app in L.
  assert (Le : length y <= n) by lia. destruct (IH (off + (length ((b :: w) ++ y) - length y)) y z Le) as (more & E). exists more.
  assert (X : spans (length (((b :: w) ++ y) ++ z)) off (((b :: w) ++ y) ++ z) = spans (S (length ((w ++ y) ++ z))) off (((b :: w) ++ y) ++ z)) by reflexivity. rewrite X. cbn [spans]. rewrite R'.
  assert (K : length (((b :: w) ++ y) ++ z) - length (y ++ z) = length ((b :: w) ++ y) - length y) by (rewrite !length_app; lia). rewrite K. etransitivity; [|exact (f_equal (cons (off,off + (length ((b :: w) ++ y) - length y),f)) E)]. f_equal. apply spans_enough; rewrite !length_app; lia.
Qed.
Lemma heads_app id : forall a ord b, heads id ord (a ++ b) = heads id ord a ++ heads id (ord + length (heads id ord a)) b.
Proof.
  induction a as [|[[p q] f] a IH]; intros ord b; cbn [app heads]; [cbn; now rewrite Nat.add_0_r|]. destruct f; try apply IH. cbn [app length]. rewrite IH. do 3 f_equal. lia.
Qed.
Theorem instances_grow id x z : exists more, instances id (x ++ z) = instances id x ++ more.
Proof. unfold instances. destruct (spans_grow (length x) 0 x z (le_n _)) as (more & ->). rewrite heads_app. eauto. Qed.
(** An instance is where its octets are. *)
Lemma spans_at : forall n off x a b f, In (a,b,f) (spans n off x) -> off <= a /\ a < b /\ b <= off + length x /\ read_one Open (firstn (b - a) (skipn (a - off) x)) = Next f [].
Proof.
  induction n as [|n IH]; intros off x a b f; cbn [spans]; [intros []|]. destruct (read_one Open x) as [| | | |g y] eqn:R; try (now intros []). destruct (frame_octets _ _ _ R) as (w & -> & N & Rw).
  assert (K : length (w ++ y) - length y = length w) by (rewrite length_app; lia). rewrite K. assert (P : 0 < length w) by (destruct w; [contradiction|cbn; lia]). intros [E|I].
  - injection E as <- <- <-. rewrite Nat.sub_diag. replace (off + length w - off) with (length w) by lia. cbn [skipn]. rewrite firstn_app, Nat.sub_diag, firstn_all. cbn [firstn]. rewrite app_nil_r, length_app. repeat split; try lia. exact Rw.
  - destruct (IH _ _ _ _ _ I) as (A & B & C & D). rewrite length_app. repeat split; try lia. rewrite skipn_app, skipn_all2 by lia. cbn [app]. replace (a - off - length w) with (a - (off + length w)) by lia. exact D.
Qed.
Lemma heads_in id : forall l ord i, In i (heads id ord l) -> i_stream i = id /\ In (i_from i,i_to i,FHeaders (i_block i)) l.
Proof.
  induction l as [|[[p q] f] l IH]; intros ord i; cbn [heads]; [intros []|]. destruct f; try (intros I; destruct (IH _ _ I); split; [assumption|now right]). intros [<-|I]; [split; [reflexivity|now left]|]. destruct (IH _ _ I). split; [assumption|now right].
Qed.
Theorem instance_octets id x i : In i (instances id x) -> i_stream i = id /\ i_from i < i_to i <= length x /\ read_one Open (firstn (i_to i - i_from i) (skipn (i_from i) x)) = Next (FHeaders (i_block i)) [].
Proof. intros I. destruct (heads_in _ _ _ _ I) as [A B]. destruct (spans_at _ _ _ _ _ _ B) as (_ & C & D & E). rewrite Nat.sub_0_r in E. repeat split; auto. Qed.
(** The ordinal is the place in the list: no two instances share stream
    and ordinal. *)
Theorem instance_ordinal id x n i : nth_error (instances id x) n = Some i -> i_ordinal i = n.
Proof.
  assert (G : forall l ord n, nth_error (heads id ord l) n = Some i -> i_ordinal i = ord + n); [|exact (G _ 0 n)].
  clear. induction l as [|[[p q] f] l IH]; intros ord n; cbn [heads]; [now destruct n|]. destruct f; try exact (IH ord n). destruct n as [|n]; cbn [nth_error].
  - intros [= <-]. cbn. lia.
  - intros H. rewrite (IH _ _ H). lia.
Qed.

(** ** What a program has taken *)
Definition head_count (es : list event) := length (filter (fun e => match e with Headers _ => true | _ => false end) es).
(** The frames of a lane are the spans of its octets. *)
Lemma framed_spans x fs y : framed x fs y -> forall n off, length x <= n -> exists more, map snd (spans n off x) = fs ++ more.
Proof.
  induction 1 as [x|x f y fs z R F IH]; intros n off L; [cbn [app]; eauto|]. destruct (frame_octets _ _ _ R) as (w & -> & N & _). destruct w as [|b w]; [contradiction|]. destruct n as [|n]; [cbn in L; lia|]. cbn [spans]. rewrite R. cbn [map snd].
  cbn [app length] in L. rewrite length_app in L. destruct (IH n (off + (length ((b :: w) ++ y) - length y)) ltac:(lia)) as (more & ->). exists more. reflexivity.
Qed.
Lemma heads_nth id : forall l ord n b, nth_error (flat_map (fun f => match f with FHeaders b => [b] | _ => [] end) (map snd l)) n = Some b -> exists i, nth_error (heads id ord l) n = Some i /\ i_block i = b.
Proof.
  induction l as [|[[p q] f] l IH]; intros ord n b; cbn [map flat_map heads snd]; [now destruct n|]. destruct f; try exact (IH ord n b).
  destruct n as [|n]; cbn [app nth_error]; [|apply IH]. intros [= <-]. eexists. split; reflexivity.
Qed.
(** A field section that a program has taken on a stream, with [k] others
    before it: the instance on that stream with that ordinal, the section
    that its block encodes, and the fields that were decoded from it. *)
Record placed xs id x k (h : list field) i s : Prop := {
  pl_instance : nth_error (instances id x) k = Some i;
  pl_name : i_stream i = id /\ i_ordinal i = k;
  pl_section : In (Block id None (i_block i), Begin s) xs;
  pl_fields : exists src f, In (src, Deliver s h f) xs }.
Lemma tells_nth id xs : forall fs es its, tells id xs fs es its -> (forall x, In x its -> exists src, In (src, Deliver (compressed x) (decoded x) (notice x)) xs) -> forall a h b, es = a ++ Headers h :: b ->
  exists blk s, nth_error (flat_map (fun f => match f with FHeaders b => [b] | _ => [] end) fs) (head_count a) = Some blk /\ In (Block id None blk, Begin s) xs /\ exists src f, In (src, Deliver s h f) xs.
Proof.
  assert (Count : forall fs es its, tells id xs fs es its -> length (flat_map (fun f => match f with FHeaders b => [b] | _ => [] end) fs) = head_count es).
  { induction 1; unfold head_count in *; rewrite ?flat_map_app, ?filter_app, ?length_app; [reflexivity|..]; rewrite IHtells; cbn; lia. }
  induction 1 as [|x fs es its T IH|ty pl fs es its T IH|blk s h0 fs es its T IH I]; intros G a h b E; [destruct a; discriminate| | |]; rewrite flat_map_app; destruct b as [|e b _] using rev_ind.
  1,3: apply app_inj_tail in E as [_ E]; discriminate.
  1,2: change (a ++ Headers h :: b ++ [e]) with (a ++ (Headers h :: b) ++ [e]) in E; rewrite app_assoc in E; apply app_inj_tail in E as [E _]; destruct (IH G _ _ _ E) as (blk & s & N & R); exists blk,s; split; [|exact R]; rewrite nth_error_app1; [exact N|]; apply nth_error_Some; congruence.
  - apply app_inj_tail in E as [-> E]. injection E as ->. exists blk,s. split; [|split; [exact I|]].
    + rewrite nth_error_app2, (Count _ _ _ T), Nat.sub_diag by (rewrite (Count _ _ _ T); apply le_n). reflexivity.
    + destruct (G (Item None s h (acknowledge s))) as (src & D); [apply in_or_app; right; now left|]. eauto.
  - change (a ++ Headers h :: b ++ [e]) with (a ++ (Headers h :: b) ++ [e]) in E. rewrite app_assoc in E. apply app_inj_tail in E as [E _]. destruct (IH (fun x X => G x (in_or_app _ _ _ (or_introl X))) _ _ _ E) as (blk' & s' & N & R). exists blk',s'. split; [|exact R]. rewrite nth_error_app1; [exact N|]. apply nth_error_Some. congruence.
Qed.
Theorem lane_placed d xs l z a h b : lane_ok d xs l -> l_events l = a ++ Headers h :: b -> exists i s, placed xs (l_id l) (l_seen l ++ z) (head_count a) h i s.
Proof.
  intros [_ Fr (fs & Te & T) _ _ Gv _ _] E. destruct (tells_nth _ _ _ _ _ Te ltac:(intros x I; now apply item_given with (id := l_id l) (its := l_items l)) _ _ _ E) as (blk & s & N & I & D).
  assert (Fs : exists more, l_frames l = fs ++ more) by (destruct (l_halt l) as [s0|]; [destruct T as (_ & b0 & -> & _); eauto|subst fs; exists []; now rewrite app_nil_r]). destruct Fs as (m1 & F1).
  destruct (framed_spans _ _ _ (framed_more _ _ _ z Fr) (length (l_seen l ++ z)) 0 (le_n _)) as (m2 & F2). rewrite F1, <- app_assoc in F2.
  destruct (heads_nth (l_id l) (spans (length (l_seen l ++ z)) 0 (l_seen l ++ z)) 0 (head_count a) blk) as (i & Ni & B).
  { rewrite F2, flat_map_app, nth_error_app1; [exact N|]. apply nth_error_Some. congruence. }
  exists i,s. constructor; [exact Ni| |now rewrite B|exact D]. split; [exact (proj1 (instance_octets _ _ _ (nth_error_In _ _ Ni)))|exact (instance_ordinal _ _ _ _ Ni)].
Qed.
(** Both directions of a connection, at any time. *)
Theorem taken_placed es acts n c id l a h b : core es acts n c -> lane_of (m_lanes (c_in c)) id = Some l -> l_events l = a ++ Headers h :: b ->
  exists i s, placed (m_log (c_in c)) id (heard es id) (head_count a) h i s.
Proof.
  intros [K _] L E. destruct (in_lane _ _ _ _ _ K L) as (_ & <- & Lo). destruct (co_heard _ _ _ K _ _ L) as (z & -> & _). exact (lane_placed _ _ _ z _ _ _ Lo E).
Qed.
Theorem given_placed es acts n c id o a h b : core es acts n c -> lane_of (m_lanes (c_out c)) id = Some o -> l_events o = a ++ Headers h :: b ->
  exists i s, placed (m_log (c_out c)) id (sent acts id) (head_count a) h i s.
Proof.
  intros [K _] L E. destruct (out_lane _ _ _ _ _ K L) as (Nu & Io & Lo). destruct (control_apart (c_server c) id Nu) as [N1 N2]. rewrite (co_said _ _ _ K _ N1 N2), L. rewrite <- Io, <- (app_nil_r (l_seen o)). exact (lane_placed _ _ _ [] _ _ _ Lo E).
Qed.

(** ** Names, and the events of the transport *)
(** The form that HCC-X1 gives to the identity of an instance. *)
Definition named i : XOne.iid := (i_stream i,i_ordinal i).
Theorem named_once id x i j : In i (instances id x) -> In j (instances id x) -> named i = named j -> i = j.
Proof.
  intros I J E. apply In_nth_error in I as (n & N), J as (m & M). pose proof (instance_ordinal _ _ _ _ N) as A. pose proof (instance_ordinal _ _ _ _ M) as B. unfold named in E. injection E as _ E. congruence.
Qed.
(** The same octets on two streams: the same content, and no instance in
    common. So the origin of a message cannot be read off its content. *)
Theorem content_is_no_origin id id' x : id <> id' -> map i_block (instances id x) = map i_block (instances id' x) /\ forall i, In i (instances id x) -> ~ In i (instances id' x).
Proof.
  intros N. split.
  - unfold instances. generalize 0 at 1 3. generalize (spans (length x) 0 x). induction l as [|[[p q] f] l IH]; intros ord; cbn [heads]; [reflexivity|]. destruct f; try exact (IH ord). cbn [map i_block]. f_equal. apply IH.
  - intros i A B. apply N. rewrite <- (proj1 (instance_octets _ _ _ A)). exact (proj1 (instance_octets _ _ _ B)).
Qed.
(** Every octet that has come was brought by one delivery, and every one
    that has gone was written by one action. *)
Theorem octet_brought id : forall es n, n < length (heard es id) -> exists es1 d es2, es = es1 ++ H3Came d :: es2 /\ r3_sid d = id /\ length (heard es1 id) <= n < length (heard (es1 ++ [H3Came d]) id).
Proof.
  induction es as [|e es IH] using rev_ind; intros n L; [cbn in L; lia|]. destruct (Nat.lt_ge_cases n (length (heard es id))) as [A|A].
  - destruct (IH _ A) as (es1 & d & es2 & -> & B). exists es1,d,(es2 ++ [e]). split; [now rewrite <- app_assoc|exact B].
  - pose proof L as L'. rewrite heard_snoc, length_app in L'. destruct e as [p|d|? ?|? ?| | |?]; cbn [heard1 length] in L'; try lia. destruct (Nat.eqb_spec (r3_sid d) id) as [E|E]; [|cbn in L'; lia]. exists es,d,[]. auto.
Qed.
Theorem octet_written id : forall acts n, n < length (sent acts id) -> exists a1 x fin a2, acts = a1 ++ H3Send id x fin :: a2 /\ length (sent a1 id) <= n < length (sent (a1 ++ [H3Send id x fin]) id).
Proof.
  induction acts as [|a acts IH] using rev_ind; intros n L; [cbn in L; lia|]. destruct (Nat.lt_ge_cases n (length (sent acts id))) as [A|A].
  - destruct (IH _ A) as (a1 & x & fin & a2 & -> & B). exists a1,x,fin,(a2 ++ [a]). split; [now rewrite <- app_assoc|exact B].
  - pose proof L as L'. rewrite sent_app, length_app in L'. unfold sent at 2 in L'. cbn [flat_map] in L'. rewrite app_nil_r in L'. destruct a as [j x fin|? ?|? ?|?|?]; cbn [sent1 length] in L'; try lia. destruct (Nat.eqb_spec j id) as [->|E]; [|cbn in L'; lia]. exists acts,x,fin,[]. auto.
Qed.

(** ** Two programs *)
(** What a program has written on a request stream, as parts. *)
Lemma out_parts es acts n c id o : core es acts n c -> n = count c -> lane_of (m_lanes (c_out c)) id = Some o -> exists ps, forallb part_ok ps = true /\ l_seen o = written ps /\ l_events o = meant ps.
Proof.
  intros [K S] -> O.
  assert (Cl : forall dir i fs b, closed_with o dir i fs b -> forallb part_ok (note_parts i) = true -> exists ps, forallb part_ok ps = true /\ l_seen o = written ps /\ l_events o = meant ps).
  { intros dir i fs b [_ E Sn _ _ _ F] Ni. exists (note_parts i ++ message_parts fs b). destruct (message_written fs b) as [W M]. destruct (notes_written i) as [W' M'].
    split; [now rewrite forallb_app, Ni, (message_fine _ _ F)|]. unfold written, meant. rewrite flat_map_app, map_app. fold (written (note_parts i)) (written (message_parts fs b)) (meant (note_parts i)) (meant (message_parts fs b)). rewrite W, W', M, M'. auto. }
  assert (No : forall i, i = [] \/ i = [RefH2App.go_ahead] -> forallb part_ok (note_parts i) = true) by (intros i [-> | ->]; vm_compute; reflexivity).
  unfold side in S. destruct (c_server c).
  - destruct (se_said _ S _ _ O) as (l & h & _ & _ & [(i & I & A)]). assert (I' : i = [] \/ i = [RefH2App.go_ahead]) by tauto. destruct (l_fin o).
    + destruct A as (b & _ & _ & _ & C). exact (Cl _ _ _ _ C (No _ I')).
    + destruct A as [_ [_ E Sn _ _ _ _]]. exists (note_parts i). destruct (notes_written i) as [W M]. rewrite W, M. auto.
  - destruct (as_only _ _ _ S _ _ (or_intror O)) as (k & A & B & ->). destruct (nth_error (c_jobs c) k) as [j|] eqn:Nj; [|apply nth_error_None in Nj; lia]. destruct (as_jobs _ _ _ S _ _ A Nj) as (l & o' & _ & _ & O' & C). assert (o' = o) as -> by congruence.
    exact (Cl _ _ _ _ C eq_refl).
Qed.
Theorem crossed es acts c es' acts' p id l z : core es acts (count c) c -> core es' acts' (count p) p -> identifiers AtClient Bidi id -> heard es id ++ z = sent acts' id ->
  lane_of (m_lanes (c_in c)) id = Some l -> l_events l <> [] ->
  exists o more, lane_of (m_lanes (c_out p)) id = Some o /\ l_events o = l_events l ++ more /\
    forall a h b, l_events l = a ++ Headers h :: b -> exists i s s', placed (m_log (c_in c)) id (heard es id) (head_count a) h i s /\ placed (m_log (c_out p)) id (sent acts' id) (head_count a) h i s'.
Proof.
  intros K K' Nu Z L Ne. pose proof (eq_sym Z) as Zs. destruct (in_lane _ _ _ _ _ (proj1 K) L) as (_ & Il & Lo). destruct (co_heard _ _ _ (proj1 K) _ _ L) as (z0 & Z0 & _). destruct (control_apart (c_server p) id Nu) as [N1 N2].
  pose proof (co_said _ _ _ (proj1 K') _ N1 N2) as Sa. destruct (lane_of (m_lanes (c_out p)) id) as [o|] eqn:O.
  - destruct (out_parts _ _ _ _ _ _ K' eq_refl O) as (ps & Ok & Sn & Ev). rewrite Sa, Sn, Z0, <- app_assoc in Z.
    destruct (lane_meant _ _ _ _ _ _ _ _ Lo (he_trace _ _ _ _ _ _ (co_in _ _ _ (proj1 K))) Ok Z) as (a & b & -> & Ea). exists o,(meant b). split; [reflexivity|]. split; [rewrite Ev, Ea; unfold meant; apply map_app|].
    intros x h y E. destruct (taken_placed _ _ _ _ _ _ _ _ _ K L E) as (i & s & P).
    assert (E' : l_events o = x ++ Headers h :: (y ++ meant b)) by (rewrite Ev; unfold meant in *; rewrite map_app, <- Ea, E, <- app_assoc; reflexivity). destruct (given_placed _ _ _ _ _ _ _ _ _ K' O E') as (i' & s' & P').
    exists i,s,s'. split; [exact P|]. assert (i' = i) as <-; [|exact P']. pose proof (pl_instance _ _ _ _ _ _ _ P) as X. pose proof (pl_instance _ _ _ _ _ _ _ P') as X'.
    destruct (instances_grow id (heard es id) z) as (more & G). rewrite Zs, G, nth_error_app1 in X' by (apply nth_error_Some; congruence). congruence.
  - rewrite Sa in Z. apply app_eq_nil in Z as [Z _]. rewrite Z in Z0. symmetry in Z0. apply app_eq_nil in Z0 as [Z0 _]. destruct Ne. destruct Lo as [_ Fr (fs & Te & T) _ _ _ _ _]. rewrite Z0 in Fr.
    assert (l_frames l = []) as Fe by (inversion Fr as [|? ? ? ? ? R]; [reflexivity|subst; discriminate]). rewrite Fe in T. assert (fs = []) as -> by (destruct (l_halt l); [destruct T as (_ & b0 & T & _); destruct fs; discriminate|now symmetry]). inversion Te; subst; [reflexivity|destruct fs; discriminate..].
Qed.
