(** * IV1029 (file DeltaTable): facts from tables of the two connections

    [DeltaLaid.laid] shows that the facts of a history lie in order by way of
    a joint execution of HF-X, and so it needs the client's requests.  Here
    is the same conclusion from less.  A table [tab] holds, for one moment,
    what the programs did on the two connections, as lists: the texts of the
    requests, the responses, how much was sent, how much was read.  Of a
    message only its length and its number count.

    [table_laid]: when the table of each moment is in itself in order
    ([Sound_t]) and a later one only goes on from an earlier one ([On]), the
    facts of the tables lie so ([DeltaLaid.Laid]).  No program, no premise
    about a client, no word of a security definition.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes RRole HFSeq HFXOctets.
From IVLife Require Import RplyLook RplyPart RespEvents.
From IVDelta Require Import DeltaCover DeltaWhose DeltaDuo DeltaJoint DeltaFact DeltaLaid.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Lemma us_sum us k : at_us us k = list_sum (firstn k (map (@length _) us)).
Proof. unfold at_us. revert k. induction us as [|u us IH]; intros [|k]; try reflexivity. cbn [firstn map concat]. rewrite length_app, IH. reflexivity. Qed.
Lemma us_all us : length (concat us) = at_us us (length us). Proof. unfold at_us. rewrite firstn_all. reflexivity. Qed.
(** Two lists of texts of which the lengths go on. *)
Definition Same_front (us us' : list bytes) : Prop := exists y, map (@length _) us' = map (@length _) us ++ y.
Lemma front_at us us' k : Same_front us us' -> k <= length us -> at_us us' k = at_us us k.
Proof. unfold Same_front, bytes in *. intros (y & E) L. rewrite !us_sum, E, firstn_app, length_map, (proj2 (Nat.sub_0_le k _) L). cbn [firstn]. rewrite app_nil_r. reflexivity. Qed.
Lemma front_nth us us' k u : Same_front us us' -> nth_error us k = Some u -> exists u', nth_error us' k = Some u' /\ length u' = length u.
Proof.
  unfold Same_front, bytes in *. intros (y & E) N. pose proof (map_nth_error (@length _) _ _ N) as Q. assert (Q' : nth_error (map (@length _) us') k = Some (length u)) by (rewrite E; exact (nth_more _ _ _ _ Q)).
  rewrite nth_error_map in Q'. destruct (nth_error us' k) as [u'|]; [|discriminate Q']. injection Q' as Q'. eauto.
Qed.
Lemma front_len us us' : Same_front us us' -> length us <= length us'.
Proof. unfold Same_front, bytes in *. intros (y & E). apply (f_equal (@length _)) in E. rewrite length_app, !length_map in E. lia. Qed.
Lemma us_upto us j k : j <= k -> at_us us j <= at_us us k. Proof. intros L. exact (at_mono us j k L). Qed.

Definition item : Type := nat * bool * bytes.
Record framing := Framing { f_m : nat; f_j : nat; f_a : nat; f_l : nat; f_b : bound; f_n : nat }.
Record tab := Tab {
  a_us : conn -> list bytes;       (* the texts of the requests *)
  a_z : conn -> bytes; a_c : conn -> bytes;       (* their octets that were sent, and that have come *)
  a_n : conn -> nat;               (* how many the server has read whole *)
  r_l : conn -> list item;         (* the responses that were generated to their ends *)
  r_z : conn -> bytes; r_c : conn -> bytes;
  r_n : nat;                       (* how many of nginx's HAProxy has read whole *)
  r_shut : conn -> bool;
  r_go : option going; r_fr : option framing;
  t_fw : list nat;                 (* the client's number of each request to nginx *)
  t_src : list (option nat) }.     (* the response of nginx that each response of HAProxy is made of *)
Definition view_t (c : conn) (t : tab) : hview := HView (a_z t c) (a_c t c) (r_z t c) (r_c t c) (put_ (a_us t c) (length (a_z t c))) (took_ (a_us t c) (a_n t c))
  (gave_ (r_l t c) (length (r_l t c))) (match c with Front => [] | Back => read_ (r_l t Back) (r_n t) end) (r_shut t c) false false.

(** ** A table that is in order *)
Record Sound_t (t : tab) : Prop := mkSoundT {
  so_us : forall c u, In u (a_us t c) -> 0 < length u;
  so_az : forall c, length (a_c t c) <= length (a_z t c) <= length (concat (a_us t c));
  so_an : forall c, a_n t c <= length (a_us t c) /\ at_us (a_us t c) (a_n t c) <= length (a_c t c);
  so_rl : forall c x, In x (r_l t c) -> 0 < length (snd x);
  so_rc : forall c, length (r_c t c) <= length (r_z t c);
  so_rz : length (r_z t Back) <= length (concat (txs (r_l t Back))) /\ length (r_z t Front) <= length (concat (txs (r_l t Front))) + match r_go t with Some g => length (go_text g) | None => 0 end;
  so_go : forall g, r_go t = Some g -> go_nth g = length (r_l t Front) /\ go_at g = length (concat (txs (r_l t Front))) /\ 0 < length (go_text g);
  so_rn : r_n t <= length (r_l t Back) /\ at_us (txs (r_l t Back)) (r_n t) <= length (r_c t Back);
  so_fr : forall f, r_fr t = Some f -> 0 < f_l f /\ exists x, nth_error (r_l t Back) (f_m f) = Some (f_j f, true, x) /\ f_a f = at_us (txs (r_l t Back)) (f_m f) /\ f_l f + f_n f <= length x /\ f_a f + f_l f + f_n f <= length (r_c t Back);
  so_from : forall p m i j b x, nth_error (t_src t) p = Some (Some m) -> nth_error (r_l t Back) m = Some (j, b, x) ->
    ((exists b' x', nth_error (r_l t Front) p = Some (i, b', x')) \/ exists g, r_go t = Some g /\ go_nth g = p /\ go_no g = i) -> nth_error (t_fw t) j = Some i }.
(** ** A later one *)
Record On (t t' : tab) : Prop := mkOn {
  on_us : forall c, Same_front (a_us t c) (a_us t' c);
  on_az : forall c, length (a_z t c) <= length (a_z t' c);
  on_an : forall c, a_n t c <= a_n t' c;
  on_rl : forall c, exists y, r_l t' c = r_l t c ++ y;
  on_rz : forall c, length (r_z t c) <= length (r_z t' c) /\ (r_shut t c = true -> length (r_z t' c) = length (r_z t c) /\ r_shut t' c = true);
  on_go : forall g, r_go t = Some g -> (exists g', r_go t' = Some g' /\ go_nth g' = go_nth g /\ go_no g' = go_no g /\ go_at g' = go_at g /\ go_fin g' = go_fin g /\ length (go_text g) <= length (go_text g') /\ (go_up g = true -> go_up g' = true)) \/
    go_up g = false /\ exists x, nth_error (r_l t' Front) (go_nth g) = Some (go_no g, go_fin g, x) /\ length (go_text g) <= length x;
  on_fw : exists y, t_fw t' = t_fw t ++ y; on_src : exists y, t_src t' = t_src t ++ y }.
(** So it is enough to look at one step. *)
Lemma front_refl us : Same_front us us. Proof. exists []. rewrite app_nil_r. reflexivity. Qed.
Lemma front_trans us us' us'' : Same_front us us' -> Same_front us' us'' -> Same_front us us''.
Proof. unfold Same_front, bytes in *. intros (y & E) (z & E'). exists (y ++ z). rewrite E', E, app_assoc. reflexivity. Qed.
Theorem on_refl t : On t t.
Proof.
  constructor; try (intros; first [apply front_refl|apply le_n|split; auto|exists []; rewrite app_nil_r; reflexivity]); try (exists []; rewrite app_nil_r; reflexivity).
  intros g G. left. exists g. repeat split; auto.
Qed.
Theorem on_trans t t' t'' : On t t' -> On t' t'' -> On t t''.
Proof.
  intros A A'. constructor.
  - intros c. exact (front_trans _ _ _ (on_us _ _ A c) (on_us _ _ A' c)).
  - intros c. exact (Nat.le_trans _ _ _ (on_az _ _ A c) (on_az _ _ A' c)).
  - intros c. exact (Nat.le_trans _ _ _ (on_an _ _ A c) (on_an _ _ A' c)).
  - intros c. destruct (on_rl _ _ A c) as (y & E), (on_rl _ _ A' c) as (z & E'). exists (y ++ z). rewrite E', E, app_assoc. reflexivity.
  - intros c. destruct (on_rz _ _ A c) as (L & S), (on_rz _ _ A' c) as (L' & S'). split; [lia|]. intros Q. destruct (S Q) as (E & Q'). destruct (S' Q') as (E' & Q''). split; [congruence|exact Q''].
  - intros g G. destruct (on_go _ _ A g G) as [(g1 & G1 & E1 & E2 & E3 & E4 & L & U)|(U & x & Ex & Lx)].
    + destruct (on_go _ _ A' g1 G1) as [(g2 & G2 & F1 & F2 & F3 & F4 & L2 & U2)|(U2 & x & Ex & Lx)].
      * left. exists g2. repeat split; try congruence; [lia|auto].
      * right. split; [destruct (go_up g); [rewrite (U eq_refl) in U2; discriminate U2|reflexivity]|]. exists x. rewrite <- E1, <- E2, <- E4. split; [exact Ex|lia].
    + right. split; [exact U|]. destruct (on_rl _ _ A' Front) as (y & E). exists x. split; [|exact Lx]. rewrite E. exact (nth_more _ _ _ _ Ex).
  - destruct (on_fw _ _ A) as (y & E), (on_fw _ _ A') as (z & E'). exists (y ++ z). rewrite E', E, app_assoc. reflexivity.
  - destruct (on_src _ _ A) as (y & E), (on_src _ _ A') as (z & E'). exists (y ++ z). rewrite E', E, app_assoc. reflexivity.
Qed.

Section LAID.
Variables (T : nat -> tab) (M : nat) (Dec : nat -> cause -> Prop).
Hypotheses (So : forall k, k <= M -> Sound_t (T k)) (Gr : forall k k', k <= k' -> k' <= M -> On (T k) (T k')).
Hypothesis De : forall p c, Dec p c -> ca_made c <= M /\ nth_error (t_src (T (ca_made c))) p = Some (Some (ca_src c)).
Inductive TabFact (k : nat) : ifact -> Prop :=
| TF_view c f : ViewFact c (view_t c (T k)) f -> TabFact k f
| TF_going g : r_go (T k) = Some g -> TabFact k (FGoing g)
| TF_from p c : Dec p c -> ca_made c <= k -> TabFact k (FFrom p (ca_src c) (ca_read c) (ca_made c))
| TF_fwd i j : nth_error (t_fw (T k)) j = Some i -> TabFact k (FFwd i j)
| TF_framed f : r_fr (T k) = Some f -> TabFact k (FFramed (f_m f) (f_j f) (f_a f) (f_l f) (f_b f) (f_n f)).
Local Abbreviation F := TabFact.
Lemma tput k c i a n : F k (FPut c i a n) <-> exists u, nth_error (a_us (T k) c) i = Some u /\ a = at_us (a_us (T k) c) i /\ n = length u /\ a < length (a_z (T k) c).
Proof.
  split.
  - intros H. inversion H as [c0 f Vf| | | |]; subst. inversion Vf as [| | | |i0 a0 n0 I| | | | | |]; subst. exact (put_from _ _ _ _ _ I).
  - intros (u & Eu & -> & -> & Lo). apply (TF_view _ c). apply VF_put. exact (put_there _ _ _ _ Eu Lo).
Qed.
Lemma tgave k c p i a t fin : F k (FGave c p i a t fin) <-> nth_error (r_l (T k) c) p = Some (i, fin, t) /\ a = at_us (txs (r_l (T k) c)) p.
Proof.
  split.
  - intros H. inversion H as [c0 f Vf| | | |]; subst. inversion Vf as [| | | | | |p0 i0 a0 t0 f0 N| | | |]; subst. cbn [view_t v_gave] in N. apply gave_from in N as (_ & (((x1 & x2) & x3) & Ex & Q)). cbn [fst snd] in Q. injection Q as -> -> -> ->. auto.
  - intros (Eu & ->). apply (TF_view _ c). apply VF_gave. exact (gave_nth _ _ _ _ (nth_lt _ _ _ Eu) Eu).
Qed.
Lemma ttook k c i a e : k <= M -> F k (FTook c i a e) -> i < a_n (T k) c /\ exists u, nth_error (a_us (T k) c) i = Some u /\ a = at_us (a_us (T k) c) i /\ e = a + length u /\ e = at_us (a_us (T k) c) (S i).
Proof.
  intros L H. inversion H as [c0 f Vf| | | |]; subst. inversion Vf as [| | | | |i0 a0 e0 I| | | | |]; subst. cbn [view_t v_took] in I. unfold took_ in I. apply in_map_iff in I as (j & Q & I). injection Q as <- <- <-. apply in_seq in I as (_ & I).
  destruct (so_an _ (So k L) c) as (Ln & _). destruct (nth_some (a_us (T k) c) j ltac:(lia)) as (u & Eu). split; [lia|]. exists u. split; [exact Eu|]. split; [reflexivity|]. split; [exact (at_us_S _ _ _ Eu)|reflexivity].
Qed.
Lemma tsent k c w z : F k (FSent c w z) <-> z = match w with ToServer => a_z (T k) c | ToClient => r_z (T k) c end.
Proof.
  split.
  - intros H. inversion H as [c0 f Vf| | | |]; subst. inversion Vf; reflexivity.
  - intros ->. apply (TF_view _ c). destruct w; [exact (VF_rsp c (view_t c (T k)))|exact (VF_ask c (view_t c (T k)))].
Qed.
Lemma tgoing k g : F k (FGoing g) <-> r_go (T k) = Some g.
Proof. split; [|apply TF_going]. intros H. inversion H as [c0 f Vf|g0 G| | |]; subst; [inversion Vf|exact G]. Qed.
Lemma tread k c p i a e fin : F k (FRead c p i a e fin) -> c = Back /\ p < r_n (T k) /\ exists t, nth_error (r_l (T k) Back) p = Some (i, fin, t) /\ a = at_us (txs (r_l (T k) Back)) p /\ e = a + length t.
Proof.
  intros H. inversion H as [c0 f Vf| | | |]; subst. inversion Vf as [| | | | | | |p0 i0 a0 e0 f0 N| | |]; subst. destruct c; cbn [view_t v_read] in N; [destruct p; discriminate N|].
  apply (read_from 0) in N as (Lp & (((x1 & x2) & x3) & Ex & Q)). cbn [fst snd] in Q. injection Q as -> -> -> ->. eauto 8.
Qed.
Lemma tfwd k i j : F k (FFwd i j) <-> nth_error (t_fw (T k)) j = Some i.
Proof. split; [|apply TF_fwd]. intros H. inversion H as [c0 f Vf| | |i0 j0 W|]; subst; [inversion Vf|exact W]. Qed.
Lemma tfrom k p m rd md : k <= M -> F k (FFrom p m rd md) -> nth_error (t_src (T M)) p = Some (Some m).
Proof.
  intros L H. inversion H as [c0 f Vf| |p0 c D Lc| |]; subst; [inversion Vf|]. destruct (De _ _ D) as (Lm & E). destruct (on_src _ _ (Gr _ _ Lm (le_n _))) as (y & ->). exact (nth_more _ _ _ _ E).
Qed.
Lemma tput_up k c i a n : k <= M -> F k (FPut c i a n) -> F M (FPut c i a n).
Proof.
  intros L P. apply tput in P as (u & Eu & -> & -> & Lo). pose proof (Gr k M L (le_n _)) as G. destruct (front_nth _ _ _ _ (on_us _ _ G c) Eu) as (u' & Eu' & Lu). apply tput. exists u'. split; [exact Eu'|].
  rewrite (front_at _ _ i (on_us _ _ G c)) by (apply Nat.lt_le_incl; exact (nth_lt _ _ _ Eu)). split; [reflexivity|]. split; [congruence|]. exact (Nat.lt_le_trans _ _ _ Lo (on_az _ _ G c)).
Qed.
Lemma tgave_up k c p i a t fin : k <= M -> F k (FGave c p i a t fin) -> F M (FGave c p i a t fin).
Proof.
  intros L P. apply tgave in P as (Eu & ->). destruct (on_rl _ _ (Gr k M L (le_n _)) c) as (y & E). apply tgave. rewrite E. split; [exact (nth_more _ _ _ _ Eu)|].
  unfold txs. rewrite map_app, at_us_old; [reflexivity|]. rewrite length_map. apply Nat.lt_le_incl. exact (nth_lt _ _ _ Eu).
Qed.
Lemma tput_two c i a n i' a' n' : F M (FPut c i a n) -> F M (FPut c i' a' n') -> 0 < n /\ (i = i' /\ a = a' /\ n = n' \/ Order i a n i' a' n').
Proof.
  intros P P'. apply tput in P as (u & Eu & -> & -> & _). apply tput in P' as (u' & Eu' & -> & -> & _). split; [exact (so_us _ (So M (le_n _)) c u (nth_error_In _ _ Eu))|].
  destruct (order_nth _ _ _ _ _ Eu Eu') as [<-|O]; [left|right; exact O]. rewrite Eu in Eu'. injection Eu' as <-. auto.
Qed.
Lemma tgave_two c p i a t fin p' i' a' t' fin' : F M (FGave c p i a t fin) -> F M (FGave c p' i' a' t' fin') -> 0 < length t /\ (p = p' /\ i = i' /\ a = a' /\ t = t' /\ fin = fin' \/ Order p a (length t) p' a' (length t')).
Proof.
  intros G G'. apply tgave in G as (N & ->). apply tgave in G' as (N' & ->). split; [exact (so_rl _ (So M (le_n _)) c _ (nth_error_In _ _ N))|].
  destruct (order_nth _ _ _ _ _ (map_nth_error snd _ _ N) (map_nth_error snd _ _ N')) as [<-|O]; [left|right; exact O]. rewrite N in N'. injection N' as <- <- <-. auto.
Qed.
Lemma tway_last g p i a t fin : r_go (T M) = Some g -> F M (FGave Front p i a t fin) -> p < go_nth g /\ a + length t <= go_at g.
Proof.
  intros G H. apply tgave in H as (N & ->). destruct (so_go _ (So M (le_n _)) g G) as (-> & -> & _). split; [exact (nth_lt _ _ _ N)|]. pose proof (at_us_S (txs (r_l (T M) Front)) p t (map_nth_error snd _ _ N)) as Q. rewrite <- Q. apply at_le.
Qed.
Lemma tway_on k g : k <= M -> F k (FGoing g) -> (exists g', r_go (T M) = Some g' /\ go_nth g' = go_nth g /\ go_no g' = go_no g /\ go_at g' = go_at g /\ go_fin g' = go_fin g /\ length (go_text g) <= length (go_text g')) \/
  go_up g = false /\ exists t, F M (FGave Front (go_nth g) (go_no g) (go_at g) t (go_fin g)) /\ length (go_text g) <= length t.
Proof.
  intros L G. apply tgoing in G. pose proof (Gr k M L (le_n _)) as O. destruct (on_go _ _ O g G) as [(g' & X1 & X2 & X3 & X4 & X5 & X6 & _)|(Up & x & Ex & Lx)]; [left; eauto 8|right]. split; [exact Up|]. exists x. split; [|exact Lx]. apply tgave. split; [exact Ex|].
  destruct (so_go _ (So k L) g G) as (-> & -> & _). destruct (on_rl _ _ O Front) as (y & ->). unfold txs. rewrite map_app, at_us_old by (rewrite length_map; apply le_n). rewrite us_all, length_map. reflexivity.
Qed.
Lemma tway_full k g : k <= M -> F k (FGoing g) -> 0 < length (go_text g).
Proof. intros L G. apply tgoing in G. exact (proj2 (proj2 (so_go _ (So k L) g G))). Qed.
Lemma tway_gave k k' g p i a t fin : k <= M -> k' <= M -> F k (FGoing g) -> F k' (FGave Front p i a t fin) ->
  0 < length (go_text g) /\ (p = go_nth g /\ i = go_no g /\ a = go_at g /\ fin = go_fin g /\ length (go_text g) <= length t /\ go_up g = false \/ Order p a (length t) (go_nth g) (go_at g) (length (go_text g))).
Proof.
  intros L L' G H. split; [exact (tway_full k g L G)|]. apply (tgave_up _ _ _ _ _ _ _ L') in H. destruct (tway_on k g L G) as [(g' & G' & <- & <- & <- & <- & Ln)|(Up & t' & G' & Ln)].
  - right. left. exact (tway_last g' p i a t fin G' H).
  - destruct (tgave_two _ _ _ _ _ _ _ _ _ _ _ H G') as (_ & [(-> & -> & -> & -> & ->)|O]); [left; auto 8|right]. unfold Order in *. lia.
Qed.
Lemma tfrom_gave k k' k'' p m rd md i a t fin j a' t' fin' : k <= M -> k' <= M -> k'' <= M -> F k (FFrom p m rd md) -> F k' (FGave Front p i a t fin) -> F k'' (FGave Back m j a' t' fin') -> F M (FFwd i j).
Proof.
  intros L L' L'' H G U. apply (tfrom _ _ _ _ _ L) in H. apply (tgave_up _ _ _ _ _ _ _ L') in G. apply (tgave_up _ _ _ _ _ _ _ L'') in U. apply tgave in G as (G & _). apply tgave in U as (U & _). apply tfwd. refine (so_from _ (So M (le_n _)) p m i j _ _ H U _). left. eauto.
Qed.
Theorem table_laid : Laid (fun k f => k <= M /\ TabFact k f) M.
Proof.
  constructor.
  - intros k k' c i a n i' a' n' (L & P) (L' & P'). exact (tput_two _ _ _ _ _ _ _ (tput_up _ _ _ _ _ L P) (tput_up _ _ _ _ _ L' P')).
  - intros k c a n (L & P). apply tput in P as (u & _ & -> & _). reflexivity.
  - intros k c i j a n (L & P) Lj. apply tput in P as (u & Eu & -> & _ & Lo). destruct (nth_some _ _ (Nat.lt_trans _ _ _ Lj (nth_lt _ _ _ Eu))) as (v & Ev). exists (at_us (a_us (T k) c) j), (length v). split; [exact L|]. apply tput. exists v. do 3 (split; [auto|]).
    refine (Nat.le_lt_trans _ _ _ _ Lo). apply us_upto. lia.
  - intros k k' c i a e a' n (L & H) (L' & P). destruct (ttook k c i a e L H) as (_ & u & Eu & -> & _ & ->). apply (tput_up _ _ _ _ _ L') in P. apply tput in P as (v & _ & -> & _). symmetry. symmetry. apply front_at; [exact (on_us _ _ (Gr k M L (le_n _)) c)|exact (nth_lt _ _ _ Eu)].
  - intros k c i a e (L & H). destruct (ttook k c i a e L H) as (Li & u & Eu & Ea & Ee & Es). pose proof (So k L) as S. pose proof (so_us _ S c u (nth_error_In _ _ Eu)) as Lu. destruct (so_an _ S c) as (_ & Lc). destruct (so_az _ S c) as (Lz & _).
    pose proof (us_upto (a_us (T k) c) (Datatypes.S i) _ Li) as Lm. split; [lia|]. assert (Le : e <= length (a_z (T k) c)) by lia. split; [split; [exact L|]; apply tput; exists u; repeat split; auto; lia|]. exists (a_z (T k) c). split; [split; [exact L|]; apply (tsent k c ToServer); reflexivity|exact Le].
  - intros k c i a n (L & P). apply tput in P as (u & _ & -> & _ & Lo). exists (a_z (T k) c). split; [split; [exact L|]; apply (tsent k c ToServer); reflexivity|exact Lo].
  - intros k k' c p i a t fin p' i' a' t' fin' (L & G) (L' & G'). exact (tgave_two _ _ _ _ _ _ _ _ _ _ _ (tgave_up _ _ _ _ _ _ _ L G) (tgave_up _ _ _ _ _ _ _ L' G')).
  - intros k k' g p i a t fin (L & G) (L' & H). exact (tway_gave k k' g p i a t fin L L' G H).
  - intros k k' g g' (L & G) (L' & G'). split; [exact (tway_full k g L G)|]. destruct (tway_on k g L G) as [(g1 & F1 & <- & <- & <- & <- & Ln)|(Up & t' & H' & Ln)].
    + destruct (tway_on k' g' L' G') as [(g2 & F2 & <- & <- & <- & <- & Ln')|(Up & t' & H' & Ln')].
      * left. rewrite F1 in F2. injection F2 as <-. auto.
      * right. right. destruct (tway_last g1 _ _ _ _ _ F1 H') as (X1 & X2). split; [exact X1|]. unfold bytes in *. lia.
    + destruct (tway_gave k' M g' _ _ _ _ _ L' (le_n _) G' H') as (_ & [(E1 & E2 & E3 & E4 & _)|O]); [left; auto|right]. unfold Order in *. lia.
  - intros k c p i a e fin (L & H). destruct (tread _ _ _ _ _ _ _ H) as (-> & _ & t & Et & Ea & Ee). exists t. split; [split; [exact L|]; apply tgave; auto|exact Ee].
  - intros k m j a l b n (L & H). inversion H as [c0 f Vf| | | |f Ef]; subst; [inversion Vf|]. destruct (so_fr _ (So k L) f Ef) as (Ll & x & Ex & Ea & Lx & _). split; [exact Ll|]. exists x. split; [split; [exact L|]; apply tgave; auto|exact Lx].
  - intros k k' i i' j (L & H) (L' & H'). apply tfwd in H, H'. destruct (on_fw _ _ (Gr k M L (le_n _))) as (y & E). destruct (on_fw _ _ (Gr k' M L' (le_n _))) as (y' & E'). apply (nth_more _ y) in H. apply (nth_more _ y') in H'. rewrite <- E in H. rewrite <- E' in H'. congruence.
  - intros k k' k'' p m rd md i a t fin j a' t' fin' (L & H) (L' & G) (L'' & U). exists M. split; [apply le_n|]. exact (tfrom_gave k k' k'' p m rd md i a t fin j a' t' fin' L L' L'' H G U).
  - intros k k' k'' g m rd md j a' t' fin' (L & H) (L' & G) (L'' & U). exists M. split; [apply le_n|]. destruct (tway_on k' g L' G) as [(g1 & G1 & E1 & E2 & _)|(_ & t1 & G1 & _)].
    + apply (tfrom _ _ _ _ _ L) in H. apply (tgave_up _ _ _ _ _ _ _ L'') in U. apply tgave in U as (U & _). apply tfwd. refine (so_from _ (So M (le_n _)) _ m _ j _ _ H U _). right. eauto.
    + exact (tfrom_gave k M k'' _ m rd md _ _ _ _ j a' t' fin' L (le_n _) L'' H G1 U).
  - intros k c p i a t fin (L & G). split; [apply le_n|]. exact (tgave_up _ _ _ _ _ _ _ L G).
  - exists (r_z (T M) Front), (r_z (T M) Back). split; [split; [apply le_n|]; apply (tsent M Front ToClient); reflexivity|]. split; [split; [apply le_n|]; apply (tsent M Back ToClient); reflexivity|].
    split; [intros k p i a e fin (_ & H); destruct (tread _ _ _ _ _ _ _ H) as (X & _); discriminate X|]. split.
    + intros k p i a e fin (L & H). destruct (tread _ _ _ _ _ _ _ H) as (_ & Lp & t & Et & -> & ->). pose proof (So k L) as S. destruct (so_rn _ S) as (_ & Lc). pose proof (so_rc _ S Back) as Lz. destruct (on_rz _ _ (Gr k M L (le_n _)) Back) as (Lo & _).
      pose proof (at_us_S (txs (r_l (T k) Back)) p t (map_nth_error snd _ _ Et)) as Q. rewrite <- Q. pose proof (us_upto (txs (r_l (T k) Back)) (Datatypes.S p) _ Lp). fold (txs (r_l (T k) Back)). lia.
    + intros k m j a l b n (L & H). inversion H as [c0 f Vf| | | |f Ef]; subst; [inversion Vf|]. pose proof (So k L) as S. destruct (so_fr _ S f Ef) as (_ & x & _ & _ & _ & Lc). pose proof (so_rc _ S Back) as Lz. destruct (on_rz _ _ (Gr k M L (le_n _)) Back) as (Lo & _). lia.
  - intros k k' c z z' (L & H) (_ & Z) (L' & Z'). apply (tsent k c ToClient) in Z. apply (tsent k' c ToClient) in Z'. subst z z'. inversion H as [c0 f Vf| | | |]; subst. inversion Vf as [| | | | | | | |Vs| |]; subst. cbn [view_t v_shut] in Vs. destruct (Nat.le_gt_cases k k') as [Q|Q].
    + rewrite (proj1 (proj2 (on_rz _ _ (Gr k k' Q L') c) Vs)). apply le_n.
    + exact (proj1 (on_rz _ _ (Gr k' k (Nat.lt_le_incl _ _ Q) L) c)).
  - intros k c w z (L & H). pose proof (So k L) as S. exists (match w with ToServer => a_z (T k) c | ToClient => r_z (T k) c end). split; [split; [exact L|]; apply tsent; reflexivity|].
    split; [inversion H as [c0 f Vf| | | |]; subst; inversion Vf; subst; [exact (proj1 (so_az _ S c))|exact (so_rc _ S c)]|]. intros x Lx. destruct w.
    + assert (D : x < length (concat (txs (r_l (T k) c))) \/ length (concat (txs (r_l (T k) c))) <= x) by lia. destruct D as [D|D].
      * left. destruct (at_find _ _ D) as (p & t & Et & Rg). unfold txs in Et. rewrite nth_error_map in Et. match type of Et with option_map _ ?y = _ => destruct y as [((i & fin) & t0)|] eqn:Ex; [|discriminate Et] end. injection Et as <-.
        exists p, i, (at_us (txs (r_l (T k) c)) p), t0, fin. split; [split; [exact L|]; apply tgave; auto|exact Rg].
      * right. destruct (so_rz _ S) as (Rb & Rf). destruct c; [|lia]. destruct (r_go (T k)) as [g|] eqn:Eg; [|lia]. destruct (so_go _ S g Eg) as (_ & Ea & _). exists g. split; [reflexivity|]. split; [split; [exact L|]; apply tgoing; exact Eg|]. unfold bytes in *. lia.
    + destruct (so_az _ S c) as (_ & Lu). destruct (at_find _ _ (Nat.lt_le_trans _ _ _ Lx Lu)) as (i & u & Eu & Rg). exists i, (at_us (a_us (T k) c) i), (length u). split; [split; [exact L|]; apply tput; exists u; repeat split; auto; lia|exact Rg].
Qed.
End LAID.
