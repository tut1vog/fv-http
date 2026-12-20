(** * Deciding the weak language on writes: the exact boundary (IL151–IL160)

    [ILPending] showed that waiting ([ONeedMore]) over-approximates the
    prefix closure of the accepted language, so [LiveP] fails and the
    weak layer cannot be decided by one parse in general.  This file
    restricts attention to the inputs that matter for [ILw fam_spec]: the
    bytes [qw_bytes w] of writes.

    - IL151 (constructive audit): on a pending input, [SemWait] and
      [Doomed] are disjoint and their union is not refuted
      ([pending_nn]); the union itself follows from excluded middle for
      [Extendable] at that input ([pending_split_lem]), not otherwise.
      The three strengths [~ Ext], [~ ~ Ext], [Ext] are kept apart
      ([ext_nn], [nnn_ext]).
    - IL152 (restricted domain): every write's bytes contain a complete
      header section in the most generous reading ([qw_head_ended]), so
      [lenient] never waits on the head of a write: on [qw_bytes w] it
      waits only inside the content ([pend_body]).
    - IL154 (classification): when the head has ended, a waiting parser
      waits in Content-Length content or in chunked content
      ([wait_classes]); the first is always extendable
      ([len_wait_ext]), with no premise on the bytes.
    - IL153 (restricted reduction): on writes, [ILw fam_spec] is
      decided by one parse except for writes whose bytes wait in chunked
      content ([ilw_len_decided], [ilw_chunk_only]).
    - IL155 (decidable fragments): the fragment [DomLen] (not pending, or
      pending in Content-Length content) is decidable and [ilw_b] with
      the constant [false] test is exact on it ([ilw_decide_len]).
    - IL156 (composition): two sound semi-tests, one for a property and
      one for its negation, never fire together and decide the property
      wherever one fires ([compose_exact]).
    - IL157 (positive certificates): a suffix [y] with [pos_check x y]
      certifies [Extendable lenient x]; such a suffix exists exactly when
      [x] is extendable ([pos_cert_iff]).
    - IL158 (negative certificates): a prefix length [k] with [conn_b]
      true on the first [k] bytes certifies [Doomed] and non-extendability
      ([neg_cert_sound]); completeness is not claimed.
    - IL159 (decision theorem): [ilw_dec_cert] combines the fragment and
      both certificates; it is sound everywhere, and exact on every write
      that is not pending, or pending in Content-Length content, or has
      a positive or negative certificate among those supplied
      ([ilw_dec_cert_sound], [ilw_dec_cert_exact]).
    - IL160: [decide_closure].  The open part is exactly chunked content:
      whether every write that [lenient] leaves waiting inside chunked
      content is extendable.  Witnesses: [w_lenp] waits in
      Content-Length content and is not weak; [w_chkp] waits in chunked
      content and has a positive certificate.

    No axioms; SD untouched; profiles and observation unchanged. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec SpecStructure H1Ser ReqFwd Main ILCore ILProfile ILWeak ILPending.
From FvHttp Require Prefix Sound Wait Dead.
Import ListNotations.

(** ** IL151: constructive audit of [pending_char] *)

Theorem semwait_doomed_disjoint p x : ~ (SemWait p x /\ Doomed (f_spec p) x).
Proof.
  intros [[He _] D]. apply extendable_rel, extendable_ext in He. exact (doomed_dead _ _ D He).
Qed.

(** The union is not refuted ... *)
Theorem pending_nn p x : spec p x = ONeedMore -> ~ ~ (SemWait p x \/ Doomed (f_spec p) x).
Proof.
  intros P N. destruct (pending_char p x P) as [Hs Hd].
  assert (NE : ~ Extendable p x) by (intros E; apply N; left; apply Hs, E).
  apply N. right. apply Hd, NE.
Qed.

(** ... and holds given excluded middle for [Extendable] at [x]. *)
Theorem pending_split_lem p x : (Extendable p x \/ ~ Extendable p x) ->
  spec p x = ONeedMore -> SemWait p x \/ Doomed (f_spec p) x.
Proof.
  intros [E|E] P; destruct (pending_char p x P) as [Hs Hd]; [left; apply Hs, E|right; apply Hd, E].
Qed.

Theorem ext_nn p x : Extendable p x -> ~ ~ Extendable p x.
Proof. intros E N. exact (N E). Qed.

Theorem nnn_ext p x : ~ ~ ~ Extendable p x <-> ~ Extendable p x.
Proof. split; [intros H E; exact (H (ext_nn p x E))|intros H N; exact (N H)]. Qed.

(** ** IL152: the header section of a write always ends *)

Lemma next_line_cut r z : ~ In LF r ->
  next_line true (r ++ LF :: z) = LOk (match strip_cr r with Some c => c | None => r end) z.
Proof. intros H. unfold next_line. rewrite split_lf_cut by exact H. destruct (strip_cr r); reflexivity. Qed.

Lemma split_lf_none_nolf u : split_lf u = None -> ~ In LF u.
Proof.
  induction u as [|a u IH]; intros H; [intros []|]. cbn in H.
  destruct (byte_eqb a LF) eqn:E; [discriminate|].
  destruct (split_lf u) as [[]|]; [discriminate|]. intros [Ha|Ha].
  - subst a. rewrite (proj2 (byte_eqb_eq LF LF) eq_refl) in E. discriminate E.
  - exact (IH eq_refl Ha).
Qed.

Lemma line_crlf u Q : ~ In LF u -> next_line true (u ++ CR :: LF :: Q) = LOk u Q.
Proof.
  intros H. replace (u ++ CR :: LF :: Q) with ((u ++ [CR]) ++ LF :: Q) by (rewrite <- app_assoc; reflexivity).
  rewrite next_line_cut.
  - rewrite Dead.strip_cr_snoc. reflexivity.
  - intros Hi. apply in_app_iff in Hi as [Hi|[Hi|[]]]; [exact (H Hi)|discriminate Hi].
Qed.

Lemma fe_any n : forall B Q, length B <= n -> FieldsEnded (B ++ CR :: LF :: CR :: LF :: Q).
Proof.
  induction n as [|n IH]; intros B Q Hl; destruct (split_lf B) as [[r z]|] eqn:S.
  - apply split_lf_spec in S as [-> _]. rewrite length_app in Hl. cbn in Hl. lia.
  - pose proof (split_lf_none_nolf _ S) as H.
    destruct B as [|b B]; [apply (FE_end _ (CR :: LF :: Q)); reflexivity|].
    apply (FE_line _ b B (CR :: LF :: Q)); [exact (line_crlf (b :: B) (CR :: LF :: Q) H)|].
    apply (FE_end _ Q). reflexivity.
  - apply split_lf_spec in S as [-> Hr]. rewrite <- app_assoc. cbn [app].
    pose proof (next_line_cut r (z ++ CR :: LF :: CR :: LF :: Q) Hr) as E.
    assert (Hz : length z <= n) by (rewrite length_app in Hl; cbn in Hl; lia).
    destruct (strip_cr r) as [c|] eqn:Sc; try rewrite Sc in E.
    + destruct c as [|b c]; [exact (FE_end _ _ E)|exact (FE_line _ b c _ E (IH _ _ Hz))].
    + destruct r as [|b c]; [exact (FE_end _ _ E)|exact (FE_line _ b c _ E (IH _ _ Hz))].
  - pose proof (split_lf_none_nolf _ S) as H.
    destruct B as [|b B]; [apply (FE_end _ (CR :: LF :: Q)); reflexivity|].
    apply (FE_line _ b B (CR :: LF :: Q)); [exact (line_crlf (b :: B) (CR :: LF :: Q) H)|].
    apply (FE_end _ Q). reflexivity.
Qed.

Lemma strip_cr_nil r : strip_cr r = Some [] -> r = [CR].
Proof. intros H. apply Dead.strip_cr_some in H. exact H. Qed.

Lemma he_gen n : forall A Q, length A <= n -> (exists b, In b A /\ b <> CR /\ b <> LF) ->
  HeadEnded (A ++ CR :: LF :: CR :: LF :: Q).
Proof.
  induction n as [|n IH]; intros A Q Hl (b & Hb & Hc & Hf).
  - destruct A; [destruct Hb|cbn in Hl; lia].
  - destruct (split_lf A) as [[r z]|] eqn:S.
    + apply split_lf_spec in S as [-> Hr]. rewrite <- app_assoc. cbn [app].
      rewrite length_app in Hl. cbn in Hl.
      destruct (strip_cr r) as [c|] eqn:Sc.
      * destruct c as [|b0 c].
        -- apply strip_cr_nil in Sc. subst r. apply (HE_skip _ (z ++ CR :: LF :: CR :: LF :: Q)).
           ++ rewrite (next_line_cut _ _ Hr). cbn. reflexivity.
           ++ apply IH; [lia|]. exists b. split; [|auto].
              apply in_app_iff in Hb as [[Hb|[]]|[Hb|Hb]]; [congruence|congruence|exact Hb].
        -- apply (HE_start _ b0 c (z ++ CR :: LF :: CR :: LF :: Q)); [rewrite (next_line_cut _ _ Hr), Sc; reflexivity|].
           apply (fe_any (length z)). lia.
      * destruct r as [|b0 c].
        -- apply (HE_skip _ (z ++ CR :: LF :: CR :: LF :: Q)).
           ++ rewrite (next_line_cut _ _ Hr), Sc. reflexivity.
           ++ apply IH; [lia|]. exists b. split; [|auto].
              apply in_app_iff in Hb as [[]|[Hb|Hb]]; [congruence|exact Hb].
        -- apply (HE_start _ b0 c (z ++ CR :: LF :: CR :: LF :: Q)); [rewrite (next_line_cut _ _ Hr), Sc; reflexivity|].
           apply (fe_any (length z)). lia.
    + pose proof (split_lf_none_nolf _ S) as H.
      destruct A as [|a A]; [destruct Hb|].
      apply (HE_start _ a A (CR :: LF :: Q)); [exact (line_crlf _ _ H)|].
      apply (FE_end _ Q). reflexivity.
Qed.

Lemma qw_split w : exists A Q, qw_bytes w = A ++ CR :: LF :: CR :: LF :: Q /\ In SP A.
Proof.
  destruct w as [hx m t fs fr body]. unfold qw_bytes, qser. cbn [qw_hx qw_m qw_t qw_fs qw_fr qw_body].
  destruct fs as [|f fs0] using rev_ind.
  - exists (m ++ SP :: t ++ SP :: s_HTTP11), (qpayload hx fr body). split.
    + cbn [flat_map]. unfold CRLF_b. cbn [app].
      repeat (rewrite <- app_assoc || rewrite <- app_comm_cons). reflexivity.
    + apply in_or_app. right. left. reflexivity.
  - exists (m ++ SP :: t ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field fs0 ++ fst f ++ COLON :: snd f),
      (qpayload hx fr body). split.
    + rewrite flat_map_app. cbn [flat_map]. unfold ser_field, CRLF_b. rewrite app_nil_r.
      repeat (rewrite <- app_assoc || rewrite <- app_comm_cons). cbn [app]. reflexivity.
    + apply in_or_app. right. left. reflexivity.
Qed.

Theorem qw_head_ended w : HeadEnded (qw_bytes w).
Proof.
  destruct (qw_split w) as (A & Q & -> & H). apply (he_gen (length A)); [lia|].
  exists SP. split; [exact H|split; discriminate].
Qed.

(** The dead waiting family of [ILPending] waits on the head, so no
    write produces it. *)
Theorem conn_not_ended r : ~ In LF r -> ~ HeadEnded (conn_pre r).
Proof.
  intros HL H.
  assert (HR : ~ In LF (s_Conn ++ COLON :: r)).
  { intros Hi. apply in_app_iff in Hi as [Hi|[Hi|Hi]].
    - exact (not_in_lit s_Conn LF eq_refl Hi).
    - discriminate Hi.
    - exact (HL Hi). }
  assert (NM : next_line true (s_Conn ++ COLON :: r) = LMore)
    by (unfold next_line; rewrite (split_lf_none _ HR); reflexivity).
  assert (E0 : next_line true (conn_pre r) = LOk rl11 (s_Conn ++ COLON :: r))
    by (unfold conn_pre; apply line_crlf, not_in_lit; reflexivity).
  destruct H as [x x1 E _|x b c x1 E F].
  - rewrite E0 in E. discriminate E.
  - rewrite E0 in E. assert (Ex : x1 = s_Conn ++ COLON :: r) by congruence. subst x1.
    destruct F as [y y1 E2|y b2 c2 y1 E2 _]; rewrite NM in E2; discriminate E2.
Qed.

Corollary conn_not_write w r : ~ In LF r -> qw_bytes w <> conn_pre r.
Proof. intros HL E. apply (conn_not_ended r HL). rewrite <- E. apply qw_head_ended. Qed.

(** When the head has ended, a waiting parser has read an acceptable
    head and waits inside the content. *)
Lemma exec_more_head p x : exec_fuel p (S (length x)) x = More -> HeadEnded x ->
  exists m t minor fs x1, head_loop p (S (length x)) x = Ok ((m, t, (1, minor)), fs) x1 /\
    target_ok p m t = true /\ host_ok minor fs = true /\ conn_noctl fs = true /\
    bytes_eqb m s_CONNECT = false /\ body_exec p (S (length x)) minor fs x1 = More.
Proof.
  intros Hx HE. unfold exec_fuel in Hx. destruct (early p (S (length x)) x); [discriminate|].
  unfold exec_core in Hx.
  destruct (head_loop p (S (length x)) x) as [[[[m t] [maj minor]] fs] x1| | |] eqn:Hh.
  - destruct (negb (maj =? 1)) eqn:Mj; [discriminate|].
    destruct (negb (target_ok p m t)) eqn:Tg; [discriminate|].
    destruct (negb (host_ok minor fs)) eqn:Ho; [discriminate|].
    destruct (negb (conn_noctl fs)) eqn:Co; [discriminate|].
    apply negb_false_iff in Mj, Tg, Ho, Co. apply Nat.eqb_eq in Mj. subst maj.
    apply Wait.res_map_more in Hx. unfold req_body_exec in Hx.
    destruct (bytes_eqb m s_CONNECT) eqn:Cn.
    + exfalso. unfold framing_exec in Hx. cbv zeta in Hx.
      destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)|];
        repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c end; discriminate.
    + exists m, t, minor, fs, x1. auto 7.
  - discriminate.
  - exfalso. exact (Wait.head_loop_more p _ _ Hh HE).
  - discriminate.
Qed.

Theorem pend_body w : PendW w ->
  exists m t minor fs x1, head_loop lenient (S (length (qw_bytes w))) (qw_bytes w) = Ok ((m, t, (1, minor)), fs) x1 /\
    body_exec lenient (S (length (qw_bytes w))) minor fs x1 = More.
Proof.
  intros P. apply spec_pending_more in P.
  destruct (exec_more_head _ _ P (qw_head_ended w)) as (m & t & minor & fs & x1 & H & _ & _ & _ & _ & B).
  exists m, t, minor, fs, x1. auto.
Qed.

(** ** IL154: where a parser with an ended head waits *)

Lemma head_ext p n x y rl fs x1 : head_loop p n x = Ok (rl, fs) x1 -> Head p (x ++ y) rl fs (x1 ++ y).
Proof.
  intros H. apply (Sound.head_loop_sound p n).
  rewrite (Prefix.head_loop_prefix p n n x y (le_n n)) by (rewrite H; exact I). rewrite H. reflexivity.
Qed.

Lemma req_of p x m t minor fs x1 body tr x' f :
  Head p x (m, t, (1, minor)) fs x1 -> target_ok p m t = true -> host_ok minor fs = true ->
  conn_noctl fs = true -> bytes_eqb m s_CONNECT = false -> Body p minor fs x1 body tr x' f ->
  Req p x (mkRequest m t (1, minor) fs body tr) x' true.
Proof.
  intros Hh Ht Hho Hc Hn Hb.
  refine (R_intro p x m t 1 minor fs x1 body tr x' f true Hh eq_refl Ht Hho Hc _ _).
  - unfold ReqBody. rewrite Hn. exact Hb.
  - intros E. discriminate E.
Qed.

Definition len_wait (p : Profile) (x : bytes) : bool :=
  match head_loop p (S (length x)) x with
  | Ok (_, fs) _ => is_nil_list (field_values s_transfer_encoding fs)
  | _ => false
  end.

(** Waiting in Content-Length content can always be completed. *)
Theorem len_wait_ext p x : spec p x = ONeedMore -> HeadEnded x -> len_wait p x = true -> Extendable p x.
Proof.
  intros P HE L. pose proof P as P0. apply spec_pending_more in P.
  destruct (exec_more_head _ _ P HE) as (m & t & minor & fs & x1 & Hh & Ht & Hho & Hc & Hn & B).
  unfold len_wait in L. rewrite Hh in L.
  destruct (Wait.body_exec_wait_framing p _ minor fs x1 (or_introl B)) as ([[b tr] f] & x' & E).
  destruct (Sound.framing_exec_sound p _ _ _ _ _ _ _ E) as (_ & _ & _ & Hf).
  pose proof (Sound.head_loop_sound p _ _ _ _ _ Hh) as Hd.
  assert (Acc : forall body tr' x2 f', Body p minor fs x1 body tr' x2 f' -> False).
  { intros body tr' x2 f' Hb. destruct (spec_complete _ _ _ _ _ (req_of _ _ _ _ _ _ _ _ _ _ _ Hd Ht Hho Hc Hn Hb))
      as (r' & c' & E' & _). congruence. }
  destruct Hf as [Hte _ _ _ _ _ _ _ _|k Hte Hne Hm Hk Hdup|Hte Hcl].
  - destruct (field_values s_transfer_encoding fs); [contradiction|discriminate L].
  - destruct (le_lt_dec k (length x1)) as [Hle|Hlt].
    + exfalso. apply (Acc (firstn k x1) [] (skipn k x1) false).
      apply (B_length p minor fs x1 k); auto; [symmetry; apply firstn_skipn|apply firstn_length_le, Hle].
    + apply extendable_rel. exists (repeat x00 (k - length x1)).
      exists (mkRequest m t (1, minor) fs (x1 ++ repeat x00 (k - length x1)) []), true.
      apply (req_of _ _ _ _ _ _ (x1 ++ repeat x00 (k - length x1)) _ _ _ false (head_ext _ _ _ _ _ _ _ Hh) Ht Hho Hc Hn).
      apply (B_length p minor fs _ k); auto.
      * rewrite app_nil_r. reflexivity.
      * rewrite length_app, repeat_length. lia.
  - exfalso. apply (Acc [] [] x1 false). apply B_none; assumption.
Qed.

(** ** IL153: the reduction on writes *)

Theorem ilw_len_decided w : PendW w -> len_wait lenient (qw_bytes w) = true -> ~ ILw fam_spec w.
Proof.
  intros P L W. apply ilw_cases in W. unfold PendW in P. rewrite P in W.
  exact (W (len_wait_ext _ _ P (qw_head_ended w) L)).
Qed.

(** A pending write that is not in Content-Length content waits in
    chunked content. *)
Theorem ilw_chunk_only w : PendW w -> len_wait lenient (qw_bytes w) = false ->
  exists m t minor fs x1, head_loop lenient (S (length (qw_bytes w))) (qw_bytes w) = Ok ((m, t, (1, minor)), fs) x1 /\
    field_values s_transfer_encoding fs <> [] /\ body_exec lenient (S (length (qw_bytes w))) minor fs x1 = More.
Proof.
  intros P L. destruct (pend_body w P) as (m & t & minor & fs & x1 & H & B).
  exists m, t, minor, fs, x1. split; [exact H|split; [|exact B]].
  unfold len_wait in L. rewrite H in L. destruct (field_values s_transfer_encoding fs); [discriminate L|discriminate].
Qed.

Theorem wait_classes p x : spec p x = ONeedMore -> HeadEnded x ->
  (len_wait p x = true /\ Extendable p x) \/
  (len_wait p x = false /\ exists m t minor fs x1, head_loop p (S (length x)) x = Ok ((m, t, (1, minor)), fs) x1 /\
     field_values s_transfer_encoding fs <> [] /\ body_exec p (S (length x)) minor fs x1 = More).
Proof.
  intros P HE. destruct (len_wait p x) eqn:L.
  - left. split; [reflexivity|exact (len_wait_ext _ _ P HE L)].
  - right. split; [reflexivity|]. pose proof P as P1. apply spec_pending_more in P1.
    destruct (exec_more_head _ _ P1 HE) as (m & t & minor & fs & x1 & H & _ & _ & _ & _ & B).
    exists m, t, minor, fs, x1. split; [exact H|split; [|exact B]].
    unfold len_wait in L. rewrite H in L. destruct (field_values s_transfer_encoding fs); [discriminate L|discriminate].
Qed.

(** ** IL155: a decidable fragment on which one parse decides *)

Definition dom_len (w : qwrite) : bool :=
  match spec lenient (qw_bytes w) with ONeedMore => len_wait lenient (qw_bytes w) | _ => true end.

Lemma dom_len_iff w : dom_len w = true <-> ~ PendW w \/ (PendW w /\ len_wait lenient (qw_bytes w) = true).
Proof.
  unfold dom_len, PendW. destruct (spec lenient (qw_bytes w)) eqn:E.
  - split; [intros _; left; discriminate|reflexivity].
  - split; [intros _; left; discriminate|reflexivity].
  - split; [intros H; right; auto|intros [H|[_ H]]; [contradiction|exact H]].
Qed.

Theorem ilw_decide_len w : dom_len w = true -> (ilw_b (fun _ => false) w = true <-> ILw fam_spec w).
Proof.
  intros D. apply dom_len_iff in D as [N|[P L]].
  - destruct (ilw_sandwich w) as (S1 & S2 & S3). split; [exact S1|]. intros W. rewrite (S3 N). exact (S2 W).
  - split; [apply ilw_b_sound; discriminate|]. intros W. exfalso. exact (ilw_len_decided w P L W).
Qed.

(** ** IL156: composing sound semi-tests *)

Section Compose.
  Context {X : Type}.
  Variables (P : X -> Prop) (pos neg : X -> bool).
  Hypothesis Hpos : forall x, pos x = true -> P x.
  Hypothesis Hneg : forall x, neg x = true -> ~ P x.

  Theorem compose_consistent x : ~ (pos x = true /\ neg x = true).
  Proof. intros [H1 H2]. exact (Hneg x H2 (Hpos x H1)). Qed.

  Theorem compose_exact x : pos x = true \/ neg x = true -> (pos x = true <-> P x).
  Proof.
    intros [H|H]; split; [exact (Hpos x)|intros _; exact H|exact (Hpos x)|].
    intros Hp. exfalso. exact (Hneg x H Hp).
  Qed.
End Compose.

(** ** IL157: positive certificates *)

Definition pos_check (x y : bytes) : bool :=
  match spec lenient (x ++ y) with OAccept _ [] _ => true | _ => false end.

Theorem pos_cert_iff x : Extendable lenient x <-> exists y, pos_check x y = true.
Proof.
  unfold pos_check. split.
  - intros (y & rq & c & E). exists y. rewrite E. reflexivity.
  - intros (y & H). exists y. destruct (spec lenient (x ++ y)) as [rq [|b r] c| |]; try discriminate. eauto.
Qed.

(** ** IL158: negative certificates *)

Definition neg_check (x : bytes) (k : nat) : bool := conn_b (firstn k x).

Theorem neg_cert_sound p x k : neg_check x k = true -> Doomed (f_spec p) x /\ ~ Extendable p x.
Proof.
  unfold neg_check. intros H. destruct (conn_b_doomed p _ H) as [D _].
  rewrite <- (firstn_skipn k x). pose proof (doomed_closed _ _ (skipn k x) D) as D'.
  split; [exact D'|]. rewrite extendable_ext. exact (doomed_dead _ _ D').
Qed.

(** ** IL159: a decision with certificates *)

Definition ext_b (ys : list bytes) (x : bytes) : bool :=
  len_wait lenient x || existsb (pos_check x) ys.
Definition dead_b (ks : list nat) (x : bytes) : bool := existsb (neg_check x) ks.

(** [true]: member; the answer is sound, and exact where [Covered]. *)
Definition ilw_dec_cert (ys : list bytes) (ks : list nat) (w : qwrite) : bool :=
  ilw_b (dead_b ks) w.

Definition Covered (ys : list bytes) (ks : list nat) (w : qwrite) : Prop :=
  ~ PendW w \/ ext_b ys (qw_bytes w) = true \/ dead_b ks (qw_bytes w) = true.

Lemma dead_b_sound ks x : dead_b ks x = true -> ~ Extendable lenient x.
Proof. unfold dead_b. intros H. apply existsb_exists in H as (k & _ & H). exact (proj2 (neg_cert_sound lenient x k H)). Qed.

Lemma ext_b_sound ys w : PendW w -> ext_b ys (qw_bytes w) = true -> Extendable lenient (qw_bytes w).
Proof.
  unfold ext_b. intros P H. apply orb_true_iff in H as [H|H].
  - exact (len_wait_ext _ _ P (qw_head_ended w) H).
  - apply existsb_exists in H as (y & _ & H). apply pos_cert_iff. eauto.
Qed.

Theorem ilw_dec_cert_sound ys ks w : ilw_dec_cert ys ks w = true -> ILw fam_spec w.
Proof. apply ilw_b_sound. intros x _ H. exact (dead_b_sound ks x H). Qed.

Theorem ilw_dec_cert_exact ys ks w : Covered ys ks w -> (ilw_dec_cert ys ks w = true <-> ILw fam_spec w).
Proof.
  intros C. split; [apply ilw_dec_cert_sound|]. intros W. pose proof (proj1 (ilw_cases w) W) as W'.
  unfold Covered, PendW in C. unfold ilw_dec_cert, ilw_b.
  destruct (spec lenient (qw_bytes w)) as [rq r c| |] eqn:E.
  - destruct W' as (-> & -> & -> & ->). rewrite !andb_true_iff, !bytes_eqb_eq. auto.
  - reflexivity.
  - destruct C as [N|[X|D]]; [contradiction|exfalso|exact D].
    exact (W' (ext_b_sound ys w E X)).
Qed.

(** ** Witnesses on writes *)

(** "Host: a", "Content-Length: 5", body "ab": waits in Content-Length
    content, so it is not weak. *)
Definition f_host : field := ([x48; x6f; x73; x74], [x61]).
Definition w_lenp : qwrite :=
  mkQw (fun _ => []) [x47; x45; x54] [x2f]
    [f_host; ([x43; x6f; x6e; x74; x65; x6e; x74; x2d; x4c; x65; x6e; x67; x74; x68], [x35])] QLen [x61; x62].

Theorem w_lenp_decided : PendW w_lenp /\ dom_len w_lenp = true /\ ~ ILw fam_spec w_lenp.
Proof.
  assert (P : PendW w_lenp) by (vm_compute; reflexivity).
  assert (L : len_wait lenient (qw_bytes w_lenp) = true) by (vm_compute; reflexivity).
  split; [exact P|split; [apply dom_len_iff; right; auto|exact (ilw_len_decided _ P L)]].
Qed.

(** "Host: a", "Transfer-Encoding: chunked", body "5" CRLF "ab": waits in
    chunked content, outside [dom_len]; a positive certificate shows it
    is extendable, so it is not weak. *)
Definition w_chkp : qwrite :=
  mkQw (fun _ => []) [x47; x45; x54] [x2f]
    [f_host; ([x54; x72; x61; x6e; x73; x66; x65; x72; x2d; x45; x6e; x63; x6f; x64; x69; x6e; x67],
              [x63; x68; x75; x6e; x6b; x65; x64])] QLen [x35; CR; LF; x61; x62].

Definition y_chk : bytes := [x61; x62; x63; CR; LF; x30; CR; LF; CR; LF].

Theorem w_chkp_cert : PendW w_chkp /\ dom_len w_chkp = false /\ pos_check (qw_bytes w_chkp) y_chk = true /\
  Covered [y_chk] [] w_chkp /\ ~ ILw fam_spec w_chkp.
Proof.
  assert (P : PendW w_chkp) by (vm_compute; reflexivity).
  assert (C : pos_check (qw_bytes w_chkp) y_chk = true) by (vm_compute; reflexivity).
  split; [exact P|split; [vm_compute; reflexivity|split; [exact C|split]]].
  - right. left. unfold ext_b. rewrite orb_true_iff. right. cbn [existsb]. rewrite C. reflexivity.
  - intros W. apply ilw_cases in W. unfold PendW in P. rewrite P in W. apply W, pos_cert_iff. eauto.
Qed.

(** ** IL160: summary *)

Theorem decide_closure :
  (* constructive audit *)
  (forall p x, spec p x = ONeedMore -> ~ ~ (SemWait p x \/ Doomed (f_spec p) x)) /\
  (forall p x, ~ (SemWait p x /\ Doomed (f_spec p) x)) /\
  (forall p x, (Extendable p x \/ ~ Extendable p x) -> spec p x = ONeedMore -> SemWait p x \/ Doomed (f_spec p) x) /\
  (* restricted domain: writes never wait on their head *)
  (forall w, HeadEnded (qw_bytes w)) /\
  (forall w r, ~ In LF r -> qw_bytes w <> conn_pre r) /\
  (* classification and the Content-Length fragment *)
  (forall p x, spec p x = ONeedMore -> HeadEnded x -> len_wait p x = true -> Extendable p x) /\
  (forall w, dom_len w = true -> (ilw_b (fun _ => false) w = true <-> ILw fam_spec w)) /\
  (* certificates *)
  (forall x, Extendable lenient x <-> exists y, pos_check x y = true) /\
  (forall p x k, neg_check x k = true -> Doomed (f_spec p) x /\ ~ Extendable p x) /\
  (* the decision *)
  (forall ys ks w, ilw_dec_cert ys ks w = true -> ILw fam_spec w) /\
  (forall ys ks w, Covered ys ks w -> (ilw_dec_cert ys ks w = true <-> ILw fam_spec w)) /\
  (* what is left: chunked content *)
  (forall w, PendW w -> len_wait lenient (qw_bytes w) = false ->
     exists m t minor fs x1, head_loop lenient (S (length (qw_bytes w))) (qw_bytes w) = Ok ((m, t, (1, minor)), fs) x1 /\
       field_values s_transfer_encoding fs <> [] /\ body_exec lenient (S (length (qw_bytes w))) minor fs x1 = More) /\
  (PendW w_chkp /\ dom_len w_chkp = false).
Proof.
  split; [exact pending_nn|]. split; [exact semwait_doomed_disjoint|]. split; [exact pending_split_lem|].
  split; [exact qw_head_ended|]. split; [exact conn_not_write|]. split; [exact len_wait_ext|]. split; [exact ilw_decide_len|].
  split; [exact pos_cert_iff|]. split; [exact neg_cert_sound|].
  split; [exact ilw_dec_cert_sound|]. split; [exact ilw_dec_cert_exact|].
  split; [exact ilw_chunk_only|]. destruct w_chkp_cert as (A & B & _). auto.
Qed.
