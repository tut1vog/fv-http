(** What the HTTP/3 client and the origin server of this repository write
    when requests may be refused, taken back, or ruled out by a GOAWAY.

    [RefH3Speak] has this for runs without such things.  Here each side is
    looked at with a peer of the wider family of [RefH3Offer].  On every
    request stream there is still the whole message or nothing, for a
    message is handed over in one piece; what changes is that some streams
    get none, that the control stream of the server may end in a GOAWAY,
    and that a decoder stream tells of the streams given up. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFUri HFH3ControlWire HFH3Control HFH3Message HFH3Frames
  HFH3Transport HFH3Audit HFH3Session RefH3 RefH3Message RefH3Door
  HFQpackTable HFQpackSection HFQpackState HFQpackWire HFQpackAudit HFQpackBridge HFQpackDecode RefH3Wire RefH3Mind RefH3App RefH3Say RefH3Run RefH3Safe RefH3Fault RefH3Conform RefH3Acts RefH3Support RefH3Speak RefH3Offer.
From FvHttp Require RefH2App Server.
Import ListNotations String.StringSyntax.

(** ** What a step adds *)
(** Outcomes are never taken back, a refused request stays refused, and
    one is refused exactly when its stream is reset. *)
Record grows c (a : list action3) c' : Prop := {
  gr_got : exists g, c_got c' = c_got c ++ g;
  gr_gone : incl (c_gone c) (c_gone c');
  gr_new : forall id, In id (c_gone c') -> In id (c_gone c) \/ exists code, In (H3Drop id code) a;
  gr_drop : forall id code, In (H3Drop id code) a -> In id (c_gone c') }.
Lemma grows_same c a c' : c_got c' = c_got c -> c_gone c' = c_gone c -> (forall id code, ~ In (H3Drop id code) a) -> grows c a c'.
Proof. intros A B N. constructor; [exists []; now rewrite app_nil_r|rewrite B; apply incl_refl|rewrite B; auto|intros id code I; destruct (N _ _ I)]. Qed.
Lemma grows_got c c' x a : c_got c' = c_got c ++ [x] -> c_gone c' = c_gone c -> (forall id code, ~ In (H3Drop id code) a) -> grows c a c'.
Proof. intros A B N. constructor; [eauto|rewrite B; apply incl_refl|rewrite B; auto|intros id code I; destruct (N _ _ I)]. Qed.
Lemma grows_trans c a c1 b c2 : grows c a c1 -> grows c1 b c2 -> grows c (a ++ b) c2.
Proof.
  intros [(g & A1) A2 A3 A4] [(h & B1) B2 B3 B4]. constructor.
  - exists (g ++ h). now rewrite B1, A1, app_assoc.
  - eapply incl_tran; eassumption.
  - intros id I. destruct (B3 _ I) as [I1|(k & I1)]; [destruct (A3 _ I1) as [I2|(k & I2)]; [now left|]|]; right; exists k; apply in_or_app; auto.
  - intros id k I. apply in_app_or in I as [I|I]; eauto.
Qed.
Lemma then_grows c r k c' a : and_then r k = Goes c' a -> (forall c1 b, r = Goes c1 b -> grows c b c1) -> (forall c1 c2 b, k c1 = Goes c2 b -> grows c1 b c2) -> grows c a c'.
Proof. destruct r as [c1 b1|]; cbn [and_then]; [|discriminate]. destruct (k c1) as [c2 b2|] eqn:E; [|discriminate]. intros [= <- <-] A B. eapply grows_trans; eauto. Qed.
Lemma each_grows {A} (k : conn3 -> A -> result3) : (forall c x c' a, k c x = Goes c' a -> grows c a c') -> forall l c c' a, each k l c = Goes c' a -> grows c a c'.
Proof. intros H. induction l as [|x l IH]; intros c c' a; cbn [each]; [intros [= <- <-]; apply grows_same; auto|]. intros E. eapply then_grows; eauto. Qed.
Ltac no_drop := now repeat (intros ? ? [|]; [discriminate|]); intros ? ? [].
Lemma say_grows c id dir data fin c' a : say c id dir data fin = Goes c' a -> grows c a c'.
Proof. unfold say. destruct (swept _ _); [|discriminate]. intros [= <- <-]. apply grows_same; auto. intros i k [I|[]]. discriminate. Qed.
Lemma gone_grows c id k a : (forall i code, In (H3Drop i code) a -> i = id) -> In (H3Drop id k) a -> forall c1, c_got c1 = c_got c -> c_gone c1 = c_gone c -> grows c a (with_gone c1 id).
Proof.
  intros N I c1 A B. constructor.
  - exists []. rewrite app_nil_r. exact A.
  - intros j Ij. right. now rewrite B.
  - intros j [<-|Ij]; [right; eauto|left; now rewrite <- B].
  - intros j code Ij. left. symmetry. exact (N _ _ Ij).
Qed.
Lemma serve3_grows c id c' a : serve3 c id = Goes c' a -> grows c a c'.
Proof.
  unfold serve3. destruct (lane_of _ _); [|intros [= <- <-]; now apply grows_same; auto]. destruct (due c l) as [|m|h b stop|code]; [intros [= <- <-]; now apply grows_same; auto|apply say_grows| |].
  - cbv zeta. intros E. eapply then_grows; [exact E|intros c1 b1; apply say_grows|]. intros c1 c2 b1. destruct stop; cbn [leave]; intros [= <- <-]; apply grows_same; auto. intros i k [I|[]]. discriminate.
  - intros [= <- <-]. apply gone_grows with code; auto; [|now left]. intros i k [I|[]]. now injection I.
Qed.
Lemma collect3_grows c id c' a : collect3 c id = Goes c' a -> grows c a c'.
Proof.
  unfold collect3. destruct (lane_of _ _); [|intros [= <- <-]; now apply grows_same; auto]. destruct (got c id); [intros [= <- <-]; now apply grows_same; auto|]. destruct (whole l); [intros [= <- <-]; eapply grows_got; [reflexivity|reflexivity|auto]|].
  destruct (peer_cut c) as [n|]; [|intros [= <- <-]; now apply grows_same; auto]. destruct (n <=? id); cbn [leave]; intros [= <- <-]; [|now apply grows_same; auto]. eapply grows_got; [reflexivity|reflexivity|]. intros i k [I|[]]. discriminate.
Qed.
Lemma finish_grows c c' a : finish c = Goes c' a -> grows c a c'.
Proof. unfold finish. destruct (forallb _ _); intros [= <- <-]; apply grows_same; auto. intros i k [I|[I|[]]]; discriminate. Qed.
Lemma settle_grows c c' a : settle c = Goes c' a -> grows c a c'.
Proof.
  unfold settle. destruct (swept _ _) as [m|[id f]]; [|discriminate]. cbv zeta. intros E. change a with ([] ++ a). apply grows_trans with (with_in c (counted m)); [now apply grows_same; auto|]. revert E.
  destruct (c_server _); [apply each_grows, serve3_grows|]. intros E. eapply then_grows; [exact E|apply each_grows, collect3_grows|apply finish_grows].
Qed.
Lemma settled_grows c c1 c' a : c_got c1 = c_got c -> c_gone c1 = c_gone c -> settle c1 = Goes c' a -> grows c a c'.
Proof. intros A B E. change a with ([] ++ a). apply grows_trans with c1; [now apply grows_same; auto|now apply settle_grows]. Qed.
Lemma refuse3_grows c id stop c' a : refuse3 c id stop = Goes c' a -> grows c a c'.
Proof.
  unfold refuse3. intros [= <- <-]. apply gone_grows with rejected_code; [|now left|now destruct (lane_of _ _)|now destruct (lane_of _ _)]. intros i k [I|I]; [now injection I|]. destruct stop; [destruct I as [I|[]]; discriminate|destruct I].
Qed.
Lemma step_grows c e c' a : running_step c e = Goes c' a -> grows c a c'.
Proof.
  assert (Idle : Goes c [] = Goes c' a -> grows c a c') by (intros [= <- <-]; now apply grows_same; auto).
  destruct e as [p|d|id code|id code| | |id]; cbn [running_step]; try discriminate; cbv zeta.
  - destruct (peer_uni _ _).
    + unfold uni_came. cbv zeta. destruct (uni_step _ _ _ _ _) as [dr|]; [|discriminate]. destruct (kind_of _ _) as [k|]; [|now apply settled_grows]. destruct k; try now apply settled_grows.
      * destruct (instruct _ _ _ _) as [[m z]|]; [|discriminate]. now apply settled_grows.
      * destruct (attend _ _); [|discriminate]. intros [= <- <-]. now apply grows_same; auto.
    + destruct (request_id _); [|destruct (_ && _); discriminate]. unfold request_step. cbv zeta. destruct (known _ _); [now apply settled_grows|]. destruct (negb _); [discriminate|]. destruct (late _ _); [apply refuse3_grows|now apply settled_grows].
  - destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|exact Idle]|]. destruct (request_id _); [|destruct (_ && _); discriminate]. destruct (c_server c); [destruct (over3 _ _); [exact Idle|apply refuse3_grows]|].
    destruct (known _ _); [|discriminate]. destruct (got _ _); [exact Idle|]. intros E. change a with ([] ++ a). eapply grows_trans; [|exact (finish_grows _ _ _ E)]. eapply grows_got; [reflexivity|reflexivity|auto].
  - destruct (my_critical _ _); [discriminate|]. destruct (_ && _); [apply refuse3_grows|exact Idle].
  - unfold leave3. destruct (c_server c), (c_cut c); try exact Idle. cbv zeta. destruct (_ <? _)%Z; [|exact Idle]. intros [= <- <-]. apply grows_same; auto. intros i k [I|[]]. discriminate.
  - unfold cancel3. destruct (negb _); [exact Idle|]. destruct (c_server c); [destruct (over3 _ _); [exact Idle|apply refuse3_grows]|]. destruct (got _ _); [exact Idle|]. intros E. eapply then_grows; [exact E| |apply finish_grows].
    cbn [leave]. intros c1 b [= <- <-]. eapply grows_got; [reflexivity|reflexivity|]. intros i k [I|[]]. discriminate.
Qed.
Lemma told_no_drop c c' id code : ~ In (H3Drop id code) (tell_back c c').
Proof. unfold tell_back. destruct (flat_map _ _); intros I; [destruct I|destruct I as [I|[]]; discriminate]. Qed.
Theorem live_grows c e c' a : live_step c e = Goes c' a -> grows c a c'.
Proof.
  unfold live_step. destruct (running_step c e) as [c1 a1|] eqn:E; [|discriminate]. intros [= <- <-]. apply step_grows in E. apply grows_trans with c; [|exact E]. apply grows_same; auto. apply told_no_drop.
Qed.
(** The number in the GOAWAY of this side does not change. *)
Lemma step_cut c e c' a n : running_step c e = Goes c' a -> c_cut c = Some n -> c_cut c' = Some n.
Proof.
  intros H Ct. destruct e as [p|d|id code|id code| | |id]; try (unfold leave3 in H; cbn [running_step] in H; unfold leave3 in H; rewrite Ct in H; destruct (c_server c); injection H as <- _; exact Ct).
  all: cbn [running_step] in H; try discriminate H.
  - cbn [running_step] in H. cbv zeta in H. destruct (peer_uni _ _).
    + unfold uni_came in H. cbv zeta in H. destruct (uni_step _ _ _ _ _) as [dr|]; [|discriminate]. destruct (kind_of _ _) as [k|]; [|rewrite (proj1 (settle_keeps _ _ _ H)); exact Ct]. destruct k; try (rewrite (proj1 (settle_keeps _ _ _ H)); exact Ct).
      * destruct (instruct _ _ _ _) as [[m z]|]; [|discriminate]. rewrite (proj1 (settle_keeps _ _ _ H)); exact Ct.
      * destruct (attend _ _); [|discriminate]. now injection H as <- _.
    + destruct (request_id _); [|destruct (_ && _); discriminate]. unfold request_step in H. cbv zeta in H. destruct (known _ _); [rewrite (proj1 (settle_keeps _ _ _ H)); exact Ct|]. destruct (negb _); [discriminate|].
      destruct (late _ _); [rewrite (proj1 (proj1 (refuse3_keeps _ _ _ _ _ H))); exact Ct|rewrite (proj1 (settle_keeps _ _ _ H)); exact Ct].
  - cbn [running_step] in H. destruct (peer_uni _ _); [destruct (uni_reset _ _); [discriminate|now injection H as <- _]|]. destruct (request_id _); [|destruct (_ && _); discriminate].
    destruct (c_server c); [destruct (over3 _ _); [now injection H as <- _|rewrite (proj1 (proj1 (refuse3_keeps _ _ _ _ _ H))); exact Ct]|]. destruct (known _ _); [|discriminate]. destruct (got _ _); [now injection H as <- _|]. rewrite (proj1 (finish_keeps _ _ _ H)); exact Ct.
  - cbn [running_step] in H. destruct (my_critical _ _); [discriminate|]. destruct (_ && _); [rewrite (proj1 (proj1 (refuse3_keeps _ _ _ _ _ H))); exact Ct|now injection H as <- _].
  - cbn [running_step] in H. unfold cancel3 in H. destruct (negb _); [now injection H as <- _|]. destruct (c_server c); [destruct (over3 _ _); [now injection H as <- _|rewrite (proj1 (proj1 (refuse3_keeps _ _ _ _ _ H))); exact Ct]|].
    destruct (got _ _); [now injection H as <- _|]. cbn [leave and_then] in H. destruct (finish _) as [c2 a2|] eqn:F; [|discriminate]. injection H as <- _. rewrite (proj1 (finish_keeps _ _ _ F)). exact Ct.
Qed.
Lemma live_cut c e c' a n : live_step c e = Goes c' a -> c_cut c = Some n -> c_cut c' = Some n.
Proof. unfold live_step. destruct (running_step c e) as [c1 a1|] eqn:E; [|discriminate]. intros [= <- _]. exact (step_cut _ _ _ _ _ E). Qed.

(** ** The streams given up *)
Definition dropped (xs : log) := flat_map (fun x => match snd x with Abandon i (Some _) => [i] | _ => [] end) xs.
Lemma dropped_once p who seen d0 xs d : trace p who seen d0 xs d -> NoDup (dropped xs).
Proof.
  induction 1 as [|d src op next tail final O F _ IH]; [constructor|]. unfold dropped in *. cbn [flat_map snd]. destruct op as [s|cmd|s fs f|i [f|]|n]; try exact IH. cbn [app]. constructor; [|exact IH].
  specialize (F _ _ eq_refl). rewrite Forall_forall in F. intros I. apply in_flat_map in I as (x & I & D). specialize (F _ I). destruct (snd x) as [s|cmd|s fs f0|j [f0|]|n]; try contradiction. destruct D as [->|[]]. now apply F.
Qed.
Lemma dropped_local p who seen d0 xs d : trace p who seen d0 xs d -> forall src i f, In (src,Abandon i f) xs -> src = Local.
Proof.
  induction 1 as [|? ? ? ? ? ? O _ T IH]; intros s i f; [intros []|]. intros [E|I]; [|eauto]. injection E as -> ->. destruct O as [_ O]. destruct s; auto; contradiction.
Qed.
Lemma dropped_cancel p who seen d0 xs d : trace p who seen d0 xs d -> forall src i f, In (src,Abandon i (Some f)) xs -> f = Cancel i.
Proof.
  induction 1 as [|d src op next tail final O _ T IH]; intros s i f; [intros []|]. intros [E|I]; [|eauto]. injection E as -> ->. destruct O as [O _]. inversion O as [| | |i0 f0 E|]; subst. destruct E as [E|[_ E]]; congruence.
Qed.
(** Where nothing is acknowledged and nothing counted, nothing else is told. *)
Lemma reports_dropped p who seen d0 xs d : trace p who seen d0 xs d -> (forall src s fs f, In (src,Deliver s fs f) xs -> f = None) -> (forall src n, ~ In (src,Notify n) xs) -> reports xs = map Cancel (dropped xs).
Proof.
  intros T A B. pose proof (dropped_cancel _ _ _ _ _ _ T) as C. clear T. unfold reports, dropped. induction xs as [|(src & op) xs IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH.
  - f_equal. unfold report1. cbn [snd]. destruct op as [s|cmd|s fs f|i [f|]|n]; try reflexivity; [now rewrite (A src s fs f (or_introl eq_refl))|now rewrite (C src i f (or_introl eq_refl))|destruct (B src n (or_introl eq_refl))].
  - intros ? ? ? ? I. exact (A _ _ _ _ (or_intror I)).
  - intros ? ? I. exact (B _ _ (or_intror I)).
  - intros ? ? ? I. exact (C _ _ _ (or_intror I)).
Qed.

(** ** What a peer of the family leaves unused *)
Lemma offered_head server msgs es acts c id l h : base es acts c -> offered server msgs es -> (forall ps, In ps msgs -> forallb part_ok ps = true) -> lane_of (m_lanes (c_in c)) id = Some l -> head_of l = Some h ->
  exists ps, script msgs id = Some ps /\ forall s, scan (l_dir l) (meant ps) = Some s -> head_in s = Some h.
Proof.
  intros K S Ok L H. destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & Lo). destruct (co_heard _ _ _ K _ _ L) as (z & Z & _). pose proof (he_trace _ _ _ _ _ _ (co_in _ _ _ K)) as Tr.
  destruct (offered_heard _ _ _ S id) as [E|[(ps & P & (w & W))|(y & G & _)]]; [| |destruct (uni_request _ _ (opening_uni _ _ _ G) Nu)].
  - exfalso. rewrite E in Z. symmetry in Z. destruct (lane_meant _ _ _ _ _ _ [] z Lo Tr eq_refl Z) as (a & b & X & Ev). destruct a; [|discriminate]. pose proof (lo_scan _ _ _ Lo) as Sc. rewrite Ev in Sc. injection Sc as Sc.
    unfold head_of in H. rewrite <- Sc in H. discriminate.
  - exists ps. split; [exact P|]. intros s Sc. rewrite Z, <- app_assoc in W. symmetry in W. exact (early_head _ _ _ _ _ _ _ _ _ _ Lo Tr (Ok _ (nth_error_In _ _ (proj1 (proj2 (script_request _ _ _ P))))) W Sc H).
Qed.
Lemma offered_whole server msgs es acts c id l : sound es acts c -> offered server msgs es -> tidy es c -> (forall ps, In ps msgs -> forallb part_ok ps = true) -> lane_of (m_lanes (c_in c)) id = Some l -> l_fin l = true -> l_quit l = false ->
  exists ps, script msgs id = Some ps /\ l_seen l = written ps /\ (forall s, scan (l_dir l) (meant ps) = Some s -> whole l = true /\ l_events l = meant ps /\ l_phase l = s).
Proof.
  intros So S [T _] Ok L F Q. destruct (T _ _ L F) as (es1 & d & es2 & Ev & E1 & F1 & Hd). rewrite Ev in S. change (H3Came d :: es2) with ([H3Came d] ++ es2) in S. rewrite app_assoc in S. apply offered_front in S.
  pose proof (proj1 (in_lane _ _ _ _ _ (proj1 (so_core _ _ _ So)) L)) as Nu. destruct (offered_ends _ _ _ S d (in_or_app _ _ _ (or_intror (in_eq _ _))) F1) as (ps & P & E); [now rewrite E1|]. rewrite E1 in *. rewrite Hd in E. exists ps. split; [exact P|]. split; [exact E|].
  intros s Sc. exact (read_whole _ _ _ _ _ _ _ _ (so_core _ _ _ So) (so_still _ _ _ So) L F Q E (Ok _ (nth_error_In _ _ (proj1 (proj2 (script_request _ _ _ P))))) Sc).
Qed.
(** Nothing is inserted into this side's table and nothing refers to it: so
    there is nothing to tell the peer but the streams given up. *)
Lemma offered_table server msgs es acts c : sound es acts c -> c_server c = server -> offered server msgs es -> actual (m_dec (c_in c)) = 0.
Proof.
  intros So <- S. pose proof (co_door _ _ _ (proj1 (so_core _ _ _ So))) as D. unfold actual.
  assert (N : ~ occupied HFH3Control.Encoder (d_kinds (c_door c))).
  { intros O. apply in_map_iff in O as ((j & k) & E & I). cbn [snd] in E. subst k. destruct (dr_typed _ _ _ D _ _ I) as (r & T & _). destruct (offered_heard _ _ _ S j) as [E|[(ps & P & _)|(y & G & Sy)]].
    - rewrite E in T. discriminate.
    - exact (uni_request _ _ (dr_numbers _ _ _ D _ _ I) (proj1 (script_request _ _ _ P))).
    - destruct (opening_typed _ _ _ _ _ _ G Sy T) as [(X & _)|(X & _)]; discriminate. }
  rewrite (proj1 (ch_none _ _ (so_channels _ _ _ So) N)). reflexivity.
Qed.
Theorem cancels_told server msgs es acts c : sound es acts c -> c_server c = server -> offered server msgs es -> (forall ps, In ps msgs -> forallb part_ok ps = true) ->
  reports (m_log (c_in c)) = map Cancel (dropped (m_log (c_in c))) /\ NoDup (dropped (m_log (c_in c))) /\ forall id, In id (dropped (m_log (c_in c))) -> exists l, lane_of (m_lanes (c_in c)) id = Some l.
Proof.
  intros So Sv S Ok. pose proof (proj1 (so_core _ _ _ So)) as K. pose proof (co_in _ _ _ K) as H. pose proof (he_trace _ _ _ _ _ _ H) as Tr. pose proof (offered_table _ _ _ _ _ So Sv S) as Z.
  split; [apply (reports_dropped _ _ _ _ _ _ Tr)|split; [exact (dropped_once _ _ _ _ _ _ Tr)|]].
  - intros src s fs f I.
    assert (G : In (s,fs,f) (deliveries (stream s) (m_log (c_in c)))) by (unfold deliveries; apply in_flat_map; exists (src,Deliver s fs f); split; [exact I|cbn [snd]; rewrite Nat.eqb_refl; now left]).
    destruct (lane_of (m_lanes (c_in c)) (stream s)) as [l|] eqn:L; [|apply lane_out in L; rewrite (proj1 (proj2 (he_only _ _ _ _ _ _ H _ L))) in G; destruct G].
    destruct (in_lane _ _ _ _ _ K L) as (Nu & Il & Lo). pose proof Lo as [_ Fr (fs0 & Te & T) _ _ Gv _ _]. rewrite Il in Gv. rewrite Gv in G. apply in_map_iff in G as (x & G & X). injection G as G1 G2 G3. destruct (tells_items _ _ _ _ _ Te _ X) as (N & b & B1 & B2). rewrite <- G3, N, G1. rewrite G1 in B2.
    destruct (co_heard _ _ _ K _ _ L) as (z & Zh & _). assert (Fb : In (FHeaders b) (l_frames l)) by (destruct (l_halt l); [destruct T as (_ & b0 & -> & _); apply in_or_app; now left|now rewrite T]).
    destruct (traced_block _ _ _ _ _ Tr _ _ _ _ B2) as (t & P).
    assert (W : exists ps w, forallb part_ok ps = true /\ l_seen l ++ w = written ps).
    { destruct (offered_heard _ _ _ S (stream s)) as [E|[(ps & P' & (w & W))|(y & Gr & _)]]; [exists [],z; now rewrite <- Zh, E| |destruct (uni_request _ _ (opening_uni _ _ _ Gr) Nu)].
      exists ps,(z ++ w). split; [exact (Ok _ (nth_error_In _ _ (proj1 (proj2 (script_request _ _ _ P')))))|]. now rewrite W, Zh, app_assoc. }
    destruct W as (ps & w & O & W). destruct (framed_parts _ _ _ Fr _ _ O W) as (p1 & p2 & -> & F1 & _). rewrite F1 in Fb. apply in_map_iff in Fb as (p & Ep & Ip). destruct p as [h| |]; try discriminate. injection Ep as <-.
    rewrite forallb_app in O. apply andb_true_iff in O as [O _]. rewrite forallb_forall in O. specialize (O _ Ip). cbn [part_ok] in O. rewrite (section_back _ _ _ O) in P. injection P as <-. reflexivity.
  - intros src n I. destruct (trace_table _ _ _ _ _ _ Tr) as [_ X]. specialize (X _ _ I). lia.
  - intros id I. destruct (lane_of (m_lanes (c_in c)) id) as [l|] eqn:L; [eauto|]. exfalso. apply lane_out in L. unfold dropped in I. apply in_flat_map in I as ((src & op) & I & D). destruct op as [s|cmd|s fs f|i [f|]|n]; try contradiction. destruct D as [->|[]].
    rewrite (dropped_local _ _ _ _ _ _ Tr _ _ _ I) in I. exact (proj2 (proj2 (he_only _ _ _ _ _ _ H _ L)) _ I).
Qed.

(** ** The two programs *)
Lemma cancels_said ids : flat_map write_feedback (map Cancel ids) = cancels ids.
Proof. unfold cancels. induction ids as [|i ids IH]; [reflexivity|]. cbn [map flat_map]. now rewrite IH. Qed.
Lemma ends_once acts id x code : orderly acts -> In (H3Send id x true) acts -> ~ In (H3Drop id code) acts.
Proof.
  intros O A B. apply in_split in A as (u & v & ->). apply in_app_or in B as [B|[B|B]]; [|discriminate|].
  - assert (U : shut u id = false) by (apply (O u (H3Send id x true) v); [reflexivity|cbn; apply Nat.eqb_refl]). assert (V : shut u id = true) by (apply existsb_exists; exists (H3Drop id code); split; [exact B|cbn; apply Nat.eqb_refl]). congruence.
  - apply in_split in B as (v1 & v2 & ->). assert (U : shut (u ++ H3Send id x true :: v1) id = false) by (apply (O _ (H3Drop id code) v2); [now rewrite <- app_assoc|cbn; apply Nat.eqb_refl]).
    rewrite shut_app in U. cbn [shut existsb shut1] in U. rewrite Nat.eqb_refl, orb_true_l, orb_true_r in U. discriminate.
Qed.
Lemma jobs_apart k k' : stream_of k = stream_of k' -> k = k'.
Proof. intros E. rewrite <- (stream_div k), E. apply stream_div. Qed.
Section Programs.
Variables (here there : bytes) (jobs : list job3).
Hypothesis J : forallb (job3_ok there) jobs = true.
Local Abbreviation up_ := (up there jobs).
Local Abbreviation down_ := (down here there jobs).

(** *** The server *)
Section Answering.
Variables (es : list event3) (acts : list action3) (c : conn3).
Hypothesis So : sound es acts c.
Hypothesis Sv : c_server c = true.
Hypothesis Nm : c_name c = here.
Hypothesis S : offered true up_ es.
Hypothesis T : tidy es c.
Hypothesis Gn : forall id, In id (c_gone c) -> exists code, In (H3Drop id code) acts.
Let K : base es acts c := proj1 (so_core _ _ _ So).
Lemma t_serving : serving c.
Proof. pose proof (proj2 (so_core _ _ _ So)) as X. unfold side in X. now rewrite Sv in X. Qed.
Lemma t_head id l h : lane_of (m_lanes (c_in c)) id = Some l -> head_of l = Some h -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\ h = ask3 there j.
Proof.
  intros L H. destruct (offered_head _ _ _ _ _ _ _ _ K S (up_parts there jobs J) L H) as (ps & P & X). apply script_map in P as (k & j & E & Nu & N & ->). exists k,j. split; [exact E|]. split; [exact N|].
  pose proof (X _ ltac:(rewrite (proj1 (se_lanes _ t_serving _ _ L)); exact (sk_scan _ _ (asked_so _ _ (job_fine _ _ J _ _ N))))) as Y. now injection Y.
Qed.
Lemma t_whole id l : lane_of (m_lanes (c_in c)) id = Some l -> l_fin l = true -> l_quit l = false -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\ whole l = true /\
  l_events l = meant (ask_parts there j) /\ head_of l = Some (ask3 there j) /\ content_of l = job_body j /\ l_seen l = written (ask_parts there j).
Proof.
  intros L F Q. destruct (offered_whole _ _ _ _ _ _ _ So S T (up_parts there jobs J) L F Q) as (ps & P & E & X). apply script_map in P as (k & j & Ei & Nu & N & ->).
  destruct (X _ ltac:(rewrite (proj1 (se_lanes _ t_serving _ _ L)); exact (sk_scan _ _ (asked_so _ _ (job_fine _ _ J _ _ N))))) as (A & B & C). exists k,j. unfold head_of, content_of. rewrite C, pieces_whole. auto 9.
Qed.
(** An answer stands for the whole request on its stream. *)
Lemma t_out id o : lane_of (m_lanes (c_out c)) id = Some o -> exists k j l, id = stream_of k /\ nth_error jobs k = Some j /\ lane_of (m_lanes (c_in c)) id = Some l /\ whole l = true /\
  l_events l = meant (ask_parts there j) /\ l_seen l = written (ask_parts there j) /\ l_fin o = true /\ l_dir o = Reply (job_method j) /\ l_events o = meant (answer_parts here there j) /\ l_seen o = written (answer_parts here there j).
Proof.
  intros O. destruct (se_said _ t_serving _ _ O) as (l & h & L & H & [(i & I & A)]). destruct (t_head _ _ _ L H) as (k & j & -> & N & ->).
  assert (i = []) as -> by (destruct I as [I|(_ & _ & I)]; [exact I|rewrite ask_waits in I; discriminate]). destruct (l_fin o) eqn:F; [|destruct A as [A _]; now destruct A].
  destruct A as (b & _ & _ & X & C). pose proof (job_fine _ _ J _ _ N) as Jj. rewrite (ask_plain _ _ Jj) in X. destruct X as [[X _]|(_ & W & _ & _ & ->)]; [discriminate|]. destruct (whole_flat _ W) as (_ & _ & Q & Fl).
  destruct (t_whole _ _ L Fl Q) as (k' & j' & Ek & N' & _ & Ev & _ & Co & Sn). assert (k' = k) as -> by (rewrite <- (stream_div k), Ek; symmetry; apply stream_div). assert (j' = j) as -> by congruence.
  rewrite Co, Nm, (proj2 (ask_method there j)) in C. fold (answer_to here there j) in C. destruct (message_written (RefH2App.section_of (answer_to here there j)) (rsp_body (answer_to here there j))) as [M1 M2].
  exists k,j,l. repeat (split; [first [reflexivity|assumption]|]). split; [exact (cl_dir _ _ _ _ _ C)|]. unfold answer_parts. rewrite M1, M2. split; [exact (cl_events _ _ _ _ _ C)|exact (cl_seen _ _ _ _ _ C)].
Qed.
Lemma t_said id o : lane_of (m_lanes (c_out c)) id = Some o -> exists ps, script down_ id = Some ps /\ sent acts id = written ps.
Proof.
  intros O. destruct (out_lane _ _ _ _ _ K O) as (Nu & _ & _). destruct (control_apart true _ Nu) as [N1 N2]. destruct (t_out _ _ O) as (k & j & l & E & N & _ & _ & _ & _ & _ & _ & _ & Sn). exists (answer_parts here there j).
  split; [apply script_map; exists k,j; auto|]. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). now rewrite O.
Qed.
Lemma t_cut : cut_ok true (c_cut c).
Proof. intros n E. destruct (se_cut _ t_serving _ E) as (A & B & _). auto. Qed.
Lemma t_streams : (forall id, sent acts id = [] \/ (exists ps, script down_ id = Some ps /\ sent acts id = written ps) \/
    (id = my_control true /\ sent acts id = my_hello ++ notice3 (c_cut c)) \/ (id = my_decoder true /\ sent acts id = vint 3 ++ cancels (dropped (m_log (c_in c))))) /\
  forall id x, In (H3Send id x true) acts -> exists ps, script down_ id = Some ps /\ sent acts id = written ps.
Proof.
  split.
  - intros id. destruct (Nat.eq_dec id (my_control true)) as [->|N1]; [right; right; left; split; [reflexivity|]; pose proof (co_control _ _ _ K) as X; rewrite Sv in X; exact X|].
    destruct (Nat.eq_dec id (my_decoder true)) as [->|N2]; [right; right; right; split; [reflexivity|]; pose proof (so_told _ _ _ So) as X; rewrite Sv, (proj1 (cancels_told _ _ _ _ _ So Sv S (up_parts there jobs J))), cancels_said in X; exact X|].
    destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [right; left; exact (t_said _ _ O)|]. left. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). now rewrite O.
  - intros id x I. pose proof I as I'. apply ended_shut in I. rewrite (co_shut _ _ _ K) in I. apply over_in in I as [I|I]; [destruct (Gn _ I) as (code & D); destruct (ends_once _ _ _ _ (co_orderly _ _ _ K) I' D)|].
    unfold replied in I. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [exact (t_said _ _ O)|discriminate].
Qed.
(** Nothing is written for a request that was refused. *)
Lemma t_unserved id : In id (c_gone c) -> sent acts id = [].
Proof.
  intros G. destruct (se_gone _ t_serving _ G) as (R & l & L & _). destruct (in_lane _ _ _ _ _ K L) as (Nu & _). destruct (control_apart true _ Nu) as [N1 N2]. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption).
  destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [|reflexivity]. destruct (t_out _ _ O) as (? & ? & ? & _ & _ & _ & _ & _ & _ & F & _). unfold replied in R. rewrite O in R. congruence.
Qed.
(** Every request stream is one of a job. *)
Lemma t_lane id l : lane_of (m_lanes (c_in c)) id = Some l -> heard es id <> [] -> exists k j, id = stream_of k /\ nth_error jobs k = Some j.
Proof.
  intros L Ne. destruct (in_lane _ _ _ _ _ K L) as (Nu & _). destruct (offered_heard _ _ _ S id) as [E|[(ps & P & _)|(y & G & _)]]; [contradiction| |destruct (uni_request _ _ (opening_uni _ _ _ G) Nu)]. apply script_map in P as (k & j & E & _ & N & _). eauto.
Qed.
(** It ends a stream of its own accord only for a request that it refuses. *)
Lemma t_quit e id code : act_ok e c (H3Quit id code) -> code = rejected_code /\ In id (c_gone c).
Proof.
  cbn [act_ok]. rewrite Sv. intros [(_ & _ & l & h & L & _ & H & C)|A]; [|exact A]. destruct (t_head _ _ _ L H) as (k & j & _ & N & ->). rewrite (ask_plain _ _ (job_fine _ _ J _ _ N)) in C. discriminate.
Qed.
(** Why it refuses one: not because of the request. *)
Lemma t_drop e id code : act_ok e c (H3Drop id code) -> code = rejected_code /\ In id (c_gone c) /\ ((exists k, e = H3Reset id k \/ e = H3Stopped id k) \/ e = H3Cancel id \/ exists n, c_cut c = Some n /\ n <= id).
Proof.
  cbn [act_ok]. intros (_ & G & l & L & F & R). assert (Sound : whole l = true -> l_events l = meant (ask_parts there (nth (id / 4) jobs (nth 0 jobs (([],[]),[])))) /\ exists j, head_of l = Some (ask3 there j) /\ job3_ok there j = true /\ l_events l = meant (ask_parts there j)).
  { intros W. destruct (whole_flat _ W) as (_ & _ & Q & Fl). destruct (t_whole _ _ L Fl Q) as (k & j & -> & N & _ & Ev & H & _). split; [rewrite stream_div, (nth_error_nth _ _ _ N); exact Ev|]. exists j. split; [exact H|]. split; [exact (job_fine _ _ J _ _ N)|exact Ev]. }
  destruct R as [W _ N|W N|h W H _ X|k Q E|Q E|n Q Ct Le]; [exfalso..| | |].
  - destruct (Sound W) as (_ & j & _ & Jj & Ev). apply N. rewrite Ev. pose proof (sk_scan _ _ (asked_so _ _ Jj)) as Sc. eexists. split; [exact Sc|exact I].
  - destruct (Sound W) as (_ & j & _ & Jj & Ev). apply (N noweb). rewrite Ev. exact (proj2 (request_finished _ _ (sk_ok _ _ (asked_so _ _ Jj)))).
  - destruct (Sound W) as (_ & j & H' & Jj & _). rewrite H in H'. injection H' as ->. pose proof (sk_willing _ _ (asked_so _ _ Jj)) as Y. unfold willing in Y. rewrite (ask_plain _ _ Jj) in Y. cbn [orb] in Y. congruence.
  - split; [reflexivity|]. split; [exact G|]. left. eauto.
  - split; [reflexivity|]. split; [exact G|]. auto.
  - split; [reflexivity|]. split; [exact G|]. right. right. eauto.
Qed.
End Answering.

(** *** The client *)
Section Asking.
Variables (es : list event3) (acts : list action3) (c : conn3).
Hypothesis So : sound es acts c.
Hypothesis Sv : c_server c = false.
Hypothesis Nm : c_name c = there.
Hypothesis Jb : c_jobs c = jobs.
Hypothesis S : offered false down_ es.
Hypothesis T : tidy es c.
Let K : base es acts c := proj1 (so_core _ _ _ So).
Lemma a_asking : asking es (count c) c.
Proof. pose proof (proj2 (so_core _ _ _ So)) as X. unfold side in X. now rewrite Sv in X. Qed.
(** An outcome is the right answer, or has the ground that it states. *)
Definition ground3 (es : list event3) c id x := match x with
  | WasReset3 code => In (H3Reset id code) es
  | Unprocessed3 => exists n, peer_cut c = Some n /\ n <= id
  | Cancelled3 => In (H3Cancel id) es
  | _ => False end.
Lemma a_outcome id x : In (id,x) (c_got c) -> exists k j, id = stream_of k /\ nth_error jobs k = Some j /\ (x = right3 here there j \/ ground3 es c id x).
Proof.
  intros G. destruct (as_got _ _ _ a_asking _ _ G) as (l & L & R). destruct (as_only _ _ _ a_asking _ _ (or_introl L)) as (k & _ & A & ->). rewrite Jb in A. apply nth_error_Some in A. destruct (nth_error jobs k) as [j|] eqn:N; [clear A|contradiction].
  exists k,j. split; [reflexivity|]. split; [exact N|]. destruct (in_lane _ _ _ _ _ K L) as (_ & Il & _).
  destruct (c_lanes there jobs _ _ _ So Sv Nm Jb _ _ N) as (l' & _ & L' & D & _). assert (l' = l) as -> by congruence.
  assert (W : whole l = true /\ (exists m, l_dir l = Reply m /\ x = outcome_of m l) \/ ground3 es c (stream_of k) x).
  { destruct x as [st b|code| | | |]; cbn [outcome_right ground3] in *; rewrite ?Il in R; tauto. }
  destruct W as [(W & m & D' & ->)|W]; [left|now right]. rewrite D in D'. injection D' as <-. destruct (whole_flat _ W) as (_ & _ & Q & F). pose proof (answered_so here _ _ (job_fine _ _ J _ _ N)) as A.
  destruct (offered_whole _ _ _ _ _ _ _ So S T (down_parts here there jobs J) L F Q) as (ps & P & _ & X). apply script_map in P as (k' & j' & Ek & _ & N' & ->). apply jobs_apart in Ek as <-. assert (j' = j) as -> by congruence.
  rewrite D in X. destruct (X _ (sn_scan _ _ _ A)) as (_ & Ev & Ph). unfold outcome_of, head_of, content_of. rewrite Ev, (sn_ok _ _ _ A), Ph, pieces_whole.
  destruct (decided3 here (ask3 there j) (job_body j) _ (proj1 (ask_method there j))) as [B _]. fold (answer_to here there j) in B. now rewrite (f3_status _ _ B).
Qed.
Lemma a_streams : (forall id, sent acts id = [] \/ (exists ps, script up_ id = Some ps /\ sent acts id = written ps) \/
    (id = my_control false /\ sent acts id = my_hello ++ notice3 None) \/ (id = my_decoder false /\ sent acts id = vint 3 ++ cancels (dropped (m_log (c_in c))))) /\
  forall id x, In (H3Send id x true) acts -> exists ps, script up_ id = Some ps /\ sent acts id = written ps.
Proof.
  destruct (as_plain _ _ _ a_asking) as [Gn Ct]. split.
  - intros id. destruct (Nat.eq_dec id (my_control false)) as [->|N1]; [right; right; left; split; [reflexivity|]; pose proof (co_control _ _ _ K) as X; rewrite Sv, Ct in X; exact X|].
    destruct (Nat.eq_dec id (my_decoder false)) as [->|N2]; [right; right; right; split; [reflexivity|]; pose proof (so_told _ _ _ So) as X; rewrite Sv, (proj1 (cancels_told _ _ _ _ _ So Sv S (down_parts here there jobs J))), cancels_said in X; exact X|].
    destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [right; left; exact (c_said there jobs _ _ _ So Sv Nm Jb _ _ O)|]. left. rewrite (co_said _ _ _ K) by (rewrite Sv; assumption). now rewrite O.
  - intros id x I. apply ended_shut in I. rewrite (co_shut _ _ _ K) in I. apply over_in in I as [I|I]; [rewrite Gn in I; destruct I|]. unfold replied in I. destruct (lane_of (m_lanes (c_out c)) id) as [o|] eqn:O; [exact (c_said there jobs _ _ _ So Sv Nm Jb _ _ O)|discriminate].
Qed.
Lemma a_quit e id code : act_ok e c (H3Quit id code) -> code = cancelled_code /\ (exists x, In (id,x) (c_got c) /\ (x = Unprocessed3 \/ x = Cancelled3)) /\ (e = H3Cancel id \/ exists n, peer_cut c = Some n /\ n <= id).
Proof. cbn [act_ok]. rewrite Sv. intros (A & [(B & C)|(B & C)]); eauto 8. Qed.
End Asking.
End Programs.
