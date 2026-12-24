(** * HF-III-B, a content written piece by piece (HF107, HF108; RFC 9112 §6, §7.1, §8)

    [Puts k fs u d]: of a content delimited as [k] says, under the header
    section [fs], a sender has written the octets [u], which carry the
    data [d]; it need not know how much will follow.  [Ends k fs d v tr]:
    with the octets [v] the content is complete, and [tr] are its
    trailers.

    [puts_gives]: all that was written may be used by the recipient at
    once.  [puts_ends]: closed in this way it is the content [d].
    [puts_can_end]: from everywhere a content can still be completed.
    [puts_open]: if the sender stops before, no recipient takes what
    there is for a complete content, unless it ends with the connection. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Dead Response H1Ser RSer FwdSer
  HFContext HFOctets HFDecode HFServerRead HFClientRead HFGiven.
Import ListNotations.

(** ** Content *)
Inductive Puts : kind -> list field -> bytes -> bytes -> Prop :=
| PU_none k fs : Puts k fs [] []
| PU_chunks fs u d : Chunks u d -> Puts KChunks fs u d
| PU_count fs d n : Announces fs n -> length d <= n -> Puts KCount fs d d
| PU_closing fs d : Puts KClosing fs d d.

Inductive Ends : kind -> list field -> bytes -> bytes -> list field -> Prop :=
| EN_none k fs : k = KEmpty \/ k = KSwitch -> Ends k fs [] [] []
| EN_chunks fs d v tr : (forall y, Chunked strict (v ++ y) [] tr y) -> Ends KChunks fs d v tr
| EN_count fs d : Announces fs (length d) -> Ends KCount fs d [] []
| EN_closing fs d : Ends KClosing fs d [] [].

Theorem puts_more k fs u d v e : Puts k fs u d -> Puts k fs v e -> (k = KCount -> forall n, Announces fs n -> length (d ++ e) <= n) -> Puts k fs (u ++ v) (d ++ e).
Proof.
  intros H K L. destruct H as [k fs|fs u d H|fs d n A Ld|fs d]; [exact K| | |].
  - inversion K; subst; [rewrite !app_nil_r; constructor; exact H|]. constructor. apply chunks_app; assumption.
  - inversion K; subst; [rewrite app_nil_r; exact (PU_count _ _ n A Ld)|]. exact (PU_count _ _ n A (L eq_refl n A)).
  - inversion K; subst; [rewrite app_nil_r|]; constructor.
Qed.
Theorem puts_gives k fs u d y : Puts k fs u d -> (k = KCount -> exists n, Announces fs n) -> Gives k fs (u ++ y) d.
Proof.
  intros H N. apply gives_more. destruct H as [k fs|fs u d H|fs d n A Ld|fs d].
  - destruct k; cbn; try reflexivity; [constructor| |exists []; reflexivity]. split; [exists []; reflexivity|]. destruct (N eq_refl) as (n & A). exists n. split; [exact A|cbn; lia].
  - exact (chunks_decode _ _ H).
  - split; [exists []; symmetry; apply app_nil_r|eauto].
  - exists []. symmetry. apply app_nil_r.
Qed.

Lemma announces_one fs n n' : Announces fs n -> Announces fs n' -> n = n'.
Proof. intros (N & _ & A) (_ & _ & B). destruct (cl_elems (field_values s_content_length fs)); [contradiction|]. inversion A; inversion B; subst. reflexivity. Qed.

(** From everywhere the content can be completed, with more data where
    Content-Length asks for more. *)
Theorem puts_can_end k fs u d : Puts k fs u d -> k <> KFault -> (k = KCount -> exists n, Announces fs n) -> exists u' e v tr, Puts k fs (u ++ u') (d ++ e) /\ Ends k fs (d ++ e) v tr.
Proof.
  intros H F N. assert (C : k = KChunks -> Ends k fs (d ++ []) (chunk_enc hex [] []) []).
  { intros ->. constructor. intros y. exact (no_chunks_close [] y eq_refl). }
  assert (Q : k = KCount -> exists u' e v tr, Puts k fs (u ++ u') (d ++ e) /\ Ends k fs (d ++ e) v tr).
  { intros ->. destruct (N eq_refl) as (n & A). assert (E : u = d /\ length d <= n) by (inversion H; subst; [split; [reflexivity|cbn; lia]|split; [reflexivity|rewrite (announces_one _ _ _ A ltac:(eassumption)); assumption]]).
    destruct E as [-> L]. exists (repeat x00 (n - length d)), (repeat x00 (n - length d)), [], [].
    assert (W : length (d ++ repeat x00 (n - length d)) = n) by (rewrite length_app, repeat_length; lia).
    split; [exact (PU_count _ _ n A (Nat.eq_le_incl _ _ W))|constructor; rewrite W; exact A]. }
  destruct k; try contradiction; try (exact (Q eq_refl)).
  - exists [], [], [], []. inversion H; subst. split; constructor. auto.
  - exists [], [], (chunk_enc hex [] []), []. rewrite !app_nil_r in *. split; [exact H|exact (C eq_refl)].
  - exists [], [], [], []. rewrite !app_nil_r. split; [exact H|]. constructor.
  - exists [], [], [], []. inversion H; subst. split; constructor. auto.
Qed.

(** ** Closed in this way, it is that content *)
Lemma puts_reads k fs u d v tr y : Puts k fs u d -> Ends k fs d v tr -> k <> KClosing -> ReadsAs strict k fs ((u ++ v) ++ y) d tr y.
Proof.
  intros H E N. destruct E as [k fs K|fs d v tr C|fs d A|fs d]; try contradiction.
  - destruct K as [-> | ->]; (assert (u = []) as -> by (inversion H; reflexivity)); cbn; auto.
  - cbn. rewrite <- app_assoc. inversion H; subst; [exact (C y)|]. rewrite <- (app_nil_r d). apply chunks_then; [assumption|apply C].
  - assert (u = d) as -> by (inversion H; reflexivity). rewrite app_nil_r. destruct A as (A1 & _ & A2). cbn. auto.
Qed.
Lemma framing_body p minor fs f x b tr x' : Framing p minor fs f -> ReadsAs p (coded_kind fs KFault KEmpty) fs x b tr x' -> Body p minor fs x b tr x' f.
Proof.
  intros F R. destruct F as [T L M E a1 a2 a3 a4 a5|n T N M D c|T C].
  - assert (K : coded_kind fs KFault KEmpty = KChunks) by (unfold coded_kind, last_coding; destruct (field_values s_transfer_encoding fs); [contradiction|]; rewrite E; reflexivity).
    rewrite K in R. apply B_chunked; assumption.
  - assert (K : coded_kind fs KFault KEmpty = KCount) by (unfold coded_kind; rewrite T; destruct (field_values s_content_length fs); [destruct (N eq_refl)|reflexivity]).
    rewrite K in R. destruct R as (R1 & -> & _ & R2). apply (B_length p minor fs x n b x'); auto.
    destruct (cl_elems (field_values s_content_length fs)); [contradiction|]. inversion D; inversion R2; subst. congruence.
  - unfold coded_kind in R. rewrite T, C in R. destruct R as (-> & -> & ->). apply B_none; assumption.
Qed.

(** ** Stopped before the end *)
Definition StillOpen (k : kind) (fs : list field) (d : bytes) : Prop := k = KChunks \/ (k = KCount /\ exists n, Announces fs n /\ length d < n).
Theorem puts_open p k fs fs' u d v w b tr x' : Puts k fs u d -> StillOpen k fs d -> fs_sim fs fs' -> u = v ++ w -> ~ ReadsAs p k fs' v b tr x'.
Proof.
  intros H K V E R. destruct K as [->|(-> & n & A & L)]; cbn in R.
  - assert (C : Chunks u d) by (inversion H; subst; [constructor|assumption]). exact (chunks_open _ _ _ _ _ _ _ _ C E R).
  - assert (u = d) as -> by (inversion H; reflexivity). destruct R as (-> & _ & N & D). apply (f_equal (@length byte)) in E. rewrite !length_app in E.
    rewrite (announces_sim _ _ _ V A) in D, N. destruct A as (_ & _ & A). destruct (cl_elems (field_values s_content_length fs)); [contradiction|].
    inversion A; inversion D; subst. lia.
Qed.

(** ** Messages *)
Definition ReqSent (h : qhead) (w d : bytes) : Prop :=
  let '(m, t, minor, fs) := h in
  exists hd u f, w = hd ++ u /\ hd <> [] /\ (forall z, Head strict (hd ++ z) (m, t, (1, minor)) fs z) /\ target_ok strict m t = true /\ host_ok minor fs = true /\ conn_noctl fs = true /\
    Framing strict minor fs f /\ Puts (req_kind m fs) fs u d.
Definition RspSent (m : bytes) (h : shead) (w d : bytes) : Prop :=
  let '(minor, st, rs, fs) := h in
  exists hd u, w = hd ++ u /\ hd <> [] /\ (forall z, RHead rstrict (hd ++ z) (1, minor) st rs fs z) /\
    RspFramed (rp_base rstrict) m st minor fs /\
    Puts (rsp_kind m st fs) fs u d.


Lemma framing_count minor fs f p a b : Framing p minor fs f -> coded_kind fs a b = KCount -> a <> KCount -> b <> KCount -> exists n, Announces fs n.
Proof.
  intros F K A B. unfold coded_kind in K. destruct F as [T _ _ E _ _ _ _ _|n T N M D _|T C]; [|exists n; split; [exact N|split; assumption]|rewrite T, C in K; contradiction].
  destruct (field_values s_transfer_encoding fs); [contradiction|]. destruct (bytes_eqb _ _); [discriminate|contradiction].
Qed.
Lemma framed_count p m st minor fs : RspFramed p m st minor fs -> rsp_kind m st fs = KCount -> exists n, Announces fs n.
Proof.
  intros F K. unfold rsp_kind in K. destruct (tunnel m st) eqn:T; [discriminate|]. destruct (no_body m st) eqn:N; [discriminate|].
  destruct F as [F|[F|[(F & _)|[[F1 F2]|(f & F)]]]]; try congruence.
  - unfold coded_kind in K. destruct (field_values s_transfer_encoding fs); [contradiction|]. destruct (bytes_eqb _ _); discriminate.
  - unfold coded_kind in K. rewrite F1, F2 in K. discriminate.
  - apply (framing_count _ _ _ _ _ _ F K); discriminate.
Qed.

(** *** All that was written may be used at once *)
Theorem req_sent_gives h w d : ReqSent h w d -> ReqPart w h d.
Proof.
  destruct h as [[[m t] minor] fs]. intros (hd & u & f & -> & _ & H & T & Ho & C & F & P). exists u, f. split; [exact (head_strict_lenient _ _ _ _ (H u))|].
  split; [exact (target_ok_mono strict lenient_req (profile_le_strict _) _ _ T)|]. do 2 (split; [assumption|]). split; [exact (Framing_mono strict lenient_req (profile_le_strict _) _ _ _ F)|].
  rewrite <- (app_nil_r u). apply puts_gives; [exact P|]. unfold req_kind. destruct (bytes_eqb m s_CONNECT); [discriminate|]. intros K. apply (framing_count _ _ _ _ _ _ F K); discriminate.
Qed.
Lemma framed_mono m st minor fs : RspFramed (rp_base rstrict) m st minor fs -> RspFramed (rp_base rlenient) m st minor fs.
Proof.
  intros [F|[F|[F|[F|(f & F)]]]]; unfold RspFramed; auto.
  - right; right; left. exact (TeClose_mono rstrict rlenient (rprofile_le_lenient _) _ _ F).
  - right; right; right; right. exists f. exact (Framing_mono _ _ (proj1 (rprofile_le_lenient rstrict)) _ _ _ F).
Qed.
Theorem rsp_sent_gives m h w d : RspSent m h w d -> RspPart m w h d.
Proof.
  destruct h as [[[minor st] rs] fs]. intros (hd & u & -> & _ & H & F & P). exists u. split; [exact (RHead_mono rstrict rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (H u))|].
  split; [exact (framed_mono _ _ _ _ F)|]. rewrite <- (app_nil_r u). apply puts_gives; [exact P|exact (framed_count _ _ _ _ _ F)].
Qed.

(** *** More of it, and the end *)
Theorem req_sent_more m t minor fs w d v e : ReqSent (m, t, minor, fs) w d -> Puts (req_kind m fs) fs v e ->
  (req_kind m fs = KCount -> forall n, Announces fs n -> length (d ++ e) <= n) -> ReqSent (m, t, minor, fs) (w ++ v) (d ++ e).
Proof.
  intros (hd & u & f & -> & N & H & T & Ho & C & F & P) Q L. exists hd, (u ++ v), f. split; [symmetry; apply app_assoc|]. do 6 (split; [assumption|]). exact (puts_more _ _ _ _ _ _ P Q L).
Qed.
Theorem rsp_sent_more m minor st rs fs w d v e : RspSent m (minor, st, rs, fs) w d -> Puts (rsp_kind m st fs) fs v e ->
  (rsp_kind m st fs = KCount -> forall n, Announces fs n -> length (d ++ e) <= n) -> RspSent m (minor, st, rs, fs) (w ++ v) (d ++ e).
Proof.
  intros (hd & u & -> & N & H & F & P) Q L. exists hd, (u ++ v). split; [symmetry; apply app_assoc|]. do 3 (split; [assumption|]). exact (puts_more _ _ _ _ _ _ P Q L).
Qed.

Theorem req_sent_ends m t minor fs w d v tr : ReqSent (m, t, minor, fs) w d -> Ends (req_kind m fs) fs d v tr ->
  exists c, ReqOctets strict (w ++ v) (mkRequest m t (1, minor) fs d tr) c.
Proof.
  intros (hd & u & f & -> & N & H & T & Ho & C & F & P) E. exists (f || negb (persistent minor fs)). split; [destruct hd; [congruence|discriminate]|]. intros z.
  replace (((hd ++ u) ++ v) ++ z) with (hd ++ (u ++ v) ++ z) by (rewrite !app_assoc; reflexivity).
  apply (R_intro strict _ m t 1 minor fs ((u ++ v) ++ z) d tr z f); auto; [|intros X; apply orb_false_iff in X as [-> X]; split; [reflexivity|destruct (persistent minor fs); [reflexivity|discriminate X]]].
  assert (NK : req_kind m fs <> KClosing).
  { unfold req_kind, coded_kind. destruct (bytes_eqb m s_CONNECT); [discriminate|]. destruct (field_values s_transfer_encoding fs), (field_values s_content_length fs); try discriminate; destruct (bytes_eqb _ _); discriminate. }
  pose proof (puts_reads _ _ _ _ _ _ z P E NK) as R. unfold ReqBody, req_kind in *. destruct (bytes_eqb m s_CONNECT); [destruct R as (-> & -> & R); auto|exact (framing_body _ _ _ _ _ _ _ _ F R)].
Qed.

Lemma framed_body p m st minor fs : RspFramed p m st minor fs -> rsp_kind m st fs <> KClosing ->
  exists c, forall eof x b tr x', ReadsAs p (rsp_kind m st fs) fs x b tr x' -> RBody p eof m st minor fs x b tr x' c.
Proof.
  intros F N. unfold rsp_kind in *. destruct (tunnel m st) eqn:T; [exists CTunnel; intros eof x b tr x' (-> & -> & ->); apply RB_tunnel; exact T|].
  destruct (no_body m st) eqn:B; [exists CKeep; intros eof x b tr x' (-> & -> & ->); apply RB_nobody; assumption|].
  destruct F as [F|[F|[(F & _ & _ & L & _)|[[F1 F2]|(f & F)]]]]; try congruence.
  - exfalso. apply N. unfold coded_kind. destruct (field_values s_transfer_encoding fs) eqn:Z; [contradiction|]. unfold last_coding. rewrite Z.
    destruct (bytes_eqb _ s_chunked) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity].
  - exfalso. apply N. unfold coded_kind. rewrite F1, F2. reflexivity.
  - exists (if f then CClose else CKeep). intros eof x b tr x' R. apply RB_framed; [exact T|exact B| |].
    + destruct F as [Q _ _ _ _ _ _ _ _|n _ Q _ _ _|Q1 Q2]; [left; exact Q|right; intros Z; rewrite Z in Q; exact (Q eq_refl)|exfalso; apply N; unfold coded_kind; rewrite Q1, Q2; reflexivity].
    + apply (framing_body _ _ _ _ _ _ _ _ F). assert (K : coded_kind fs KFault KEmpty = coded_kind fs KClosing KClosing); [|rewrite K; exact R].
      revert N. unfold coded_kind. destruct (field_values s_transfer_encoding fs), (field_values s_content_length fs); try reflexivity; try (intros N; destruct (N eq_refl)); destruct (bytes_eqb _ _); try reflexivity; intros N; destruct (N eq_refl).
Qed.
Theorem rsp_sent_ends m minor st rs fs w d v tr : RspSent m (minor, st, rs, fs) w d -> Ends (rsp_kind m st fs) fs d v tr ->
  (rsp_kind m st fs <> KClosing /\ exists c, RspOctets rstrict m (w ++ v) (mkResponse (1, minor) st rs fs d tr) c) \/
  (rsp_kind m st fs = KClosing /\ v = [] /\ ByClose rstrict m w (mkResponse (1, minor) st rs fs d [])).
Proof.
  intros (hd & u & -> & N & H & F & P) E. assert (K : {rsp_kind m st fs = KClosing} + {rsp_kind m st fs <> KClosing}) by (destruct (rsp_kind m st fs); (left; reflexivity) || (right; discriminate)).
  destruct K as [K|K].
  - right. split; [exact K|]. rewrite K in P, E. assert (u = d) as -> by (inversion P; reflexivity). split; [inversion E; subst; [match goal with X : _ \/ _ |- _ => destruct X; discriminate end|reflexivity]|].
    exists minor, st, rs, fs, hd. cbn [rsp_body]. split; [apply H|]. split; [reflexivity|]. split; [exact N|]. split; [reflexivity|].
    unfold rsp_kind in K. destruct (tunnel m st) eqn:T; [discriminate|]. destruct (no_body m st) eqn:B; [discriminate|]. split; [reflexivity|]. split; [reflexivity|].
    destruct F as [F|[F|[F|[F|(f & F)]]]]; try congruence; auto. right. unfold coded_kind in K. destruct F as [Q _ _ L _ _ _ _ _|n Q1 Q2 _ _ _|Q1 Q2]; [| |auto].
    + destruct (field_values s_transfer_encoding fs) eqn:Z; [contradiction|]. unfold last_coding in K. rewrite Z, L in K. discriminate K.
    + rewrite Q1 in K. destruct (field_values s_content_length fs); [destruct (Q2 eq_refl)|discriminate K].
  - left. split; [exact K|]. destruct (framed_body _ _ _ _ _ F K) as (c0 & B). exists (conn_exec c0 minor fs). intros eof. split; [destruct hd; [congruence|discriminate]|]. intros z.
    replace (((hd ++ u) ++ v) ++ z) with (hd ++ (u ++ v) ++ z) by (rewrite !app_assoc; reflexivity).
    apply (Rs_intro rstrict eof m _ 1 minor st rs fs ((u ++ v) ++ z) d tr z c0); [apply H|reflexivity|apply B; exact (puts_reads _ _ _ _ _ _ z P E K)|apply conn_exec_ok].
Qed.

(** *** Stopped before the end: nobody takes it for a message *)
Theorem req_sent_stopped m t minor fs w d v v' q r c : ReqSent (m, t, minor, fs) w d -> StillOpen (req_kind m fs) fs d -> w = v ++ v' -> ~ Req lenient_req v q r c.
Proof.
  intros (hd & u & f & -> & N & H & _ & _ & _ & _ & P) O E R. inversion R as [? m' t' maj minor' fs' x1 b tr ? f' ? H' _ _ _ _ B _]; subst.
  destruct (head_cut _ _ _ _ _ H') as (h' & Eh & _ & G). specialize (G (x1 ++ v')). rewrite app_assoc, <- Eh, <- E in G.
  destruct (head_one _ _ _ _ _ _ _ _ (head_strict_lenient _ _ _ _ (H u)) G) as (E1 & S & Eu). injection E1 as <- <- <- <-.
  assert (K : req_kind m fs = req_kind m fs') by (unfold req_kind; rewrite (coded_kind_sim _ _ _ _ S); reflexivity).
  pose proof (req_kind_reads _ _ _ _ _ _ _ _ _ B) as X. rewrite <- K in X. exact (puts_open _ _ _ _ _ _ _ _ _ _ _ P O S Eu X).
Qed.
Theorem rsp_sent_stopped m minor st rs fs w d v v' eof r x' c : RspSent m (minor, st, rs, fs) w d -> StillOpen (rsp_kind m st fs) fs d -> w = v ++ v' -> ~ Resp rlenient eof m v r x' c.
Proof.
  intros (hd & u & -> & N & H & _ & P) O E R. inversion R as [? maj minor' st' rs' fs' x1 b tr ? c0 ? H' V B _]; subst.
  destruct (rhead_cut _ _ _ _ _ _ _ H') as (h' & Eh & _ & G). specialize (G (x1 ++ v')). rewrite app_assoc, <- Eh, <- E in G.
  destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ (RHead_mono rstrict rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (H u)) G) as (E1 & <- & <- & S & Eu). injection E1 as <-.
  assert (K : rsp_kind m st fs = rsp_kind m st fs') by (unfold rsp_kind; rewrite (coded_kind_sim _ _ _ _ S); reflexivity).
  pose proof (proj1 (rsp_kind_reads _ _ _ _ _ _ _ _ _ _ _ B)) as X. rewrite <- K in X. exact (puts_open _ _ _ _ _ _ _ _ _ _ _ P O S Eu X).
Qed.
Corollary rsp_sent_incomplete ro e m minor st rs fs w d v v' x : RspSent m (minor, st, rs, fs) w d -> StillOpen (rsp_kind m st fs) fs d -> w = v ++ v' ->
  ClientSays ro e m v x -> forall r x' c, x <> CRead r x' c.
Proof. intros H O E X r x' c ->. inversion X as [? ? ? R| | | | |]; subst. exact (rsp_sent_stopped _ _ _ _ _ _ _ _ _ _ _ _ _ H O eq_refl R). Qed.

(** *** Every state of a sender is on the way to a complete message *)
Theorem req_sent_can_end h w d : ReqSent h w d -> exists w' q c, ReqOctets strict (w ++ w') q c /\ Starts d (req_body q).
Proof.
  destruct h as [[[m t] minor] fs]. intros (hd & u & f & -> & N & H & T & Ho & C & F & P).
  destruct (puts_can_end _ _ _ _ P) as (u' & e & v & tr & Q & E).
  - unfold req_kind, coded_kind. destruct (bytes_eqb m s_CONNECT); [discriminate|]. destruct F as [Q _ _ L _ _ _ _ _|n Q1 Q2 _ _ _|Q1 Q2].
    + destruct (field_values s_transfer_encoding fs) eqn:Z; [contradiction|]. unfold last_coding. rewrite Z, L. discriminate.
    + rewrite Q1. destruct (field_values s_content_length fs); discriminate.
    + rewrite Q1, Q2. discriminate.
  - unfold req_kind. destruct (bytes_eqb m s_CONNECT); [discriminate|]. intros K. apply (framing_count _ _ _ _ _ _ F K); discriminate.
  - assert (X : ReqSent (m, t, minor, fs) (hd ++ u ++ u') (d ++ e)) by (exists hd, (u ++ u'), f; auto 10).
    destruct (req_sent_ends _ _ _ _ _ _ _ _ X E) as (c & R). exists (u' ++ v), (mkRequest m t (1, minor) fs (d ++ e) tr), c.
    split; [|exists e; reflexivity]. replace ((hd ++ u) ++ u' ++ v) with ((hd ++ u ++ u') ++ v) by (rewrite <- !app_assoc; reflexivity). exact R.
Qed.
Theorem rsp_sent_can_end m h w d : RspSent m h w d -> exists w' r, ((exists c, RspOctets rstrict m (w ++ w') r c) \/ ByClose rstrict m (w ++ w') r) /\ Starts d (rsp_body r).
Proof.
  destruct h as [[[minor st] rs] fs]. intros (hd & u & -> & N & H & F & P). destruct (puts_can_end _ _ _ _ P) as (u' & e & v & tr & Q & E).
  - unfold rsp_kind, coded_kind. destruct (tunnel m st), (no_body m st); try discriminate. destruct (field_values s_transfer_encoding fs), (field_values s_content_length fs); try discriminate; destruct (bytes_eqb _ _); discriminate.
  - exact (framed_count _ _ _ _ _ F).
  - assert (X : RspSent m (minor, st, rs, fs) (hd ++ u ++ u') (d ++ e)) by (exists hd, (u ++ u'); auto 10).
    exists (u' ++ v). replace ((hd ++ u) ++ u' ++ v) with ((hd ++ u ++ u') ++ v) by (rewrite <- !app_assoc; reflexivity).
    destruct (rsp_sent_ends _ _ _ _ _ _ _ _ _ X E) as [(_ & c & R)|(_ & -> & R)].
    + eexists. split; [left; exists c; exact R|exists e; reflexivity].
    + rewrite app_nil_r. eexists. split; [right; exact R|exists e; reflexivity].
Qed.

(** *** What the client makes of a response that was cut off (§8)

    A sender's octets are never an error: some octets complete them.
    When the connection ends on a response whose content is not over, the
    client records it as incomplete ([Part]) if any of it had come, and
    has no response ([CNone]) if none had.  An error that asks for a
    refusal is a different case ([end_keeps_error]). *)
Lemma sent_not_refused ro m minor st rs fs w d v v' : RspSent m (minor, st, rs, fs) w d -> w = v ++ v' -> ~ RAllowed ro false m v RReject.
Proof.
  intros H E A. destruct (rsp_sent_can_end _ _ _ _ H) as (w' & r & [(c & U)|C] & _); apply A.
  - exists (v' ++ w'), false, r, [], c. split; [|discriminate]. rewrite app_assoc, <- E. pose proof (proj2 (U false) []) as R. cbv beta in R. rewrite app_nil_r in R.
    exact (Resp_mono _ _ (rprofile_le_strict_floor ro) _ _ _ _ _ _ R).
  - exists (v' ++ w'), true, r, [], CClose. split; [|discriminate]. rewrite app_assoc, <- E. apply (Resp_mono _ _ (rprofile_le_strict_floor ro)). apply rsp_octets_or_close. right. auto.
Qed.

Theorem rsp_cut_told ro e m minor st rs fs w d v v' x t : RspSent m (minor, st, rs, fs) w d -> StillOpen (rsp_kind m st fs) fs d -> w = v ++ v' -> e <> EOpen ->
  ClientSays ro e m v x -> ClientTells ro x t -> (v <> [] -> x = CIncomplete /\ t = Part) /\ (v = [] -> x = CNone).
Proof.
  intros H O E Ne X T. pose proof (rsp_sent_incomplete _ _ _ _ _ _ _ _ _ _ _ _ H O E X) as NR. pose proof (sent_not_refused ro _ _ _ _ _ _ _ _ _ H E) as NA.
  destruct X as [r x' c _|A _|A _ _|_ Nv _ _|Eo _ _|_ Ev]; [destruct (NR r x' c eq_refl)|destruct (NA A)|destruct (NA A)| |contradiction|].
  - split; [intros _; split; [reflexivity|inversion T; reflexivity]|intros Ev; contradiction].
  - split; [intros Nv; contradiction|reflexivity].
Qed.
Corollary rsp_cut_recorded ro e m minor st rs fs w d v v' : RspSent m (minor, st, rs, fs) w d -> StillOpen (rsp_kind m st fs) fs d -> w = v ++ v' -> e <> EOpen -> v <> [] ->
  exists n, ClientSays ro e m v CIncomplete /\ ClientThen m v CIncomplete n /\ ClientTells ro CIncomplete Part.
Proof.
  intros H O E Ne Nv. destruct (client_exists ro e m v) as (x & n & t & X & N & T). destruct (proj1 (rsp_cut_told _ _ _ _ _ _ _ _ _ _ _ _ _ H O E Ne X T) Nv) as [-> ->].
  exists n. auto.
Qed.

(** ** Which delimitation a sender may choose (§6.1, §6.2, §6.3) *)
Definition codings (fs : list field) : list bytes := map coding_name (list_elems (field_values s_transfer_encoding fs)).
Definition once (fs : list field) : Prop := length (filter (bytes_eqb s_chunked) (codings fs)) <= 1.

(** [ahead]: the server can delimit the content by its length, because it
    knows the length when it writes the header section.  That is an
    external fact: the server is not asked to hold the whole content back
    to learn it. *)
Record RspFraming (lv : level) (ahead : bool) (q : request) (st : nat) (fs : list field) : Prop := {
  sf_none : no_cl (req_method q) st = true -> field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs = [];   (* 1xx, 204, 2xx to CONNECT *)
  sf_one : field_values s_transfer_encoding fs <> [] -> field_values s_content_length fs = [];
  sf_peer : field_values s_transfer_encoding fs <> [] -> 1 <= snd (req_version q);
  sf_once : once fs;
  (* §6.3 "whenever possible": to an HTTP/1.1 client chunked always is;
     to an HTTP/1.0 client Content-Length is when the length is known *)
  sf_end : obeys lv Should -> 1 <= snd (req_version q) \/ ahead = true -> rsp_kind (req_method q) st fs <> KClosing
}.
(** [knows]: the client knows that the server handles HTTP/1.1;
    [ahead]: it knows the length of the content in advance. *)
Record ReqFraming (lv : level) (knows ahead : bool) (fs : list field) : Prop := {
  qf_one : field_values s_transfer_encoding fs <> [] -> field_values s_content_length fs = [];
  qf_peer : field_values s_transfer_encoding fs <> [] -> knows = true;
  qf_last : field_values s_transfer_encoding fs <> [] -> last_coding fs = s_chunked;
  qf_once : once fs;
  qf_length : obeys lv Should -> ahead = true -> codings fs <> [s_chunked]
}.
Theorem rsp_framing_obeys a b h q st fs : obeys a b -> RspFraming a h q st fs -> RspFraming b h q st fs.
Proof. intros O [A B C D E]. constructor; auto. intros S. apply E. destruct a, b; cbn in *; tauto. Qed.
(** The table of HF-F62: at the SHOULD level the content is delimited
    by the close only when the client is HTTP/1.0 and the length is not
    known; there nothing else is asked. *)
Theorem framing_close_avoided lv h q st fs : RspFraming lv h q st fs -> obeys lv Should -> 1 <= snd (req_version q) \/ h = true -> rsp_kind (req_method q) st fs <> KClosing.
Proof. intros F S C. exact (sf_end _ _ _ _ _ F S C). Qed.
Theorem framing_close_free q st fs : snd (req_version q) = 0 -> RspFraming Should false q st fs <-> RspFraming Lax false q st fs.
Proof.
  intros V. split; intros [A B C D E]; constructor; auto; intros _ [X|X]; solve [lia|discriminate X].
Qed.
Theorem req_framing_obeys a b k h fs : obeys a b -> ReqFraming a k h fs -> ReqFraming b k h fs.
Proof. intros O [A B C D E]. constructor; auto. intros S. apply E. destruct a, b; cbn in *; tauto. Qed.

(** ** A sender that keeps the rules while it writes

    [ReqSent] and [RspSent] say what may be on the wire so far; the
    framing rules above say which framing the sender may choose.  A
    compliant sender is one that does both.  Writing more keeps it so,
    and it can always end with a complete message whose header section is
    the one it began with, so that the rules hold of that message too. *)
Definition ReqStream (lv : level) (knows ahead : bool) (h : qhead) (w d : bytes) : Prop :=
  let '(m, t, minor, fs) := h in ReqSent h w d /\ ReqFraming lv knows ahead fs.
Definition RspStream (lv : level) (ahead : bool) (q : request) (h : shead) (w d : bytes) : Prop :=
  let '(minor, st, rs, fs) := h in RspSent (req_method q) h w d /\ RspFraming lv ahead q st fs.

Theorem req_stream_more lv k a m t minor fs w d v e : ReqStream lv k a (m, t, minor, fs) w d -> Puts (req_kind m fs) fs v e ->
  (req_kind m fs = KCount -> forall n, Announces fs n -> length (d ++ e) <= n) -> ReqStream lv k a (m, t, minor, fs) (w ++ v) (d ++ e).
Proof. intros [S F] P L. split; [exact (req_sent_more _ _ _ _ _ _ _ _ S P L)|exact F]. Qed.
Theorem rsp_stream_more lv a q minor st rs fs w d v e : RspStream lv a q (minor, st, rs, fs) w d -> Puts (rsp_kind (req_method q) st fs) fs v e ->
  (rsp_kind (req_method q) st fs = KCount -> forall n, Announces fs n -> length (d ++ e) <= n) -> RspStream lv a q (minor, st, rs, fs) (w ++ v) (d ++ e).
Proof. intros [S F] P L. split; [exact (rsp_sent_more _ _ _ _ _ _ _ _ _ S P L)|exact F]. Qed.

Theorem req_stream_can_end lv k a m t minor fs w d : ReqStream lv k a (m, t, minor, fs) w d ->
  exists w' e tr c, ReqOctets strict (w ++ w') (mkRequest m t (1, minor) fs (d ++ e) tr) c /\ ReqFraming lv k a (req_fields (mkRequest m t (1, minor) fs (d ++ e) tr)).
Proof.
  intros [(hd & u & f & -> & N & H & T & Ho & C & F & P) Fr].
  destruct (puts_can_end _ _ _ _ P) as (u' & e & v & tr & Q & E).
  - unfold req_kind, coded_kind. destruct (bytes_eqb m s_CONNECT); [discriminate|]. destruct F as [Q _ _ L _ _ _ _ _|n Q1 Q2 _ _ _|Q1 Q2].
    + destruct (field_values s_transfer_encoding fs) eqn:Z; [contradiction|]. unfold last_coding. rewrite Z, L. discriminate.
    + rewrite Q1. destruct (field_values s_content_length fs); discriminate.
    + rewrite Q1, Q2. discriminate.
  - unfold req_kind. destruct (bytes_eqb m s_CONNECT); [discriminate|]. intros K. apply (framing_count _ _ _ _ _ _ F K); discriminate.
  - assert (X : ReqSent (m, t, minor, fs) (hd ++ u ++ u') (d ++ e)) by (exists hd, (u ++ u'), f; auto 10).
    destruct (req_sent_ends _ _ _ _ _ _ _ _ X E) as (c & R). exists (u' ++ v), e, tr, c. split; [|exact Fr].
    replace ((hd ++ u) ++ u' ++ v) with ((hd ++ u ++ u') ++ v) by (rewrite <- !app_assoc; reflexivity). exact R.
Qed.
Theorem rsp_stream_can_end lv a q minor st rs fs w d : RspStream lv a q (minor, st, rs, fs) w d ->
  exists w' e tr, let r := mkResponse (1, minor) st rs fs (d ++ e) tr in
    ((exists c, RspOctets rstrict (req_method q) (w ++ w') r c) \/ ByClose rstrict (req_method q) (w ++ w') r) /\ RspFraming lv a q (rsp_status r) (rsp_fields r).
Proof.
  intros [(hd & u & -> & N & H & F & P) Fr]. destruct (puts_can_end _ _ _ _ P) as (u' & e & v & tr & Q & E).
  - unfold rsp_kind, coded_kind. destruct (tunnel (req_method q) st), (no_body (req_method q) st); try discriminate.
    destruct (field_values s_transfer_encoding fs), (field_values s_content_length fs); try discriminate; destruct (bytes_eqb _ _); discriminate.
  - exact (framed_count _ _ _ _ _ F).
  - assert (X : RspSent (req_method q) (minor, st, rs, fs) (hd ++ u ++ u') (d ++ e)) by (exists hd, (u ++ u'); auto 10).
    exists (u' ++ v). replace ((hd ++ u) ++ u' ++ v) with ((hd ++ u ++ u') ++ v) by (rewrite <- !app_assoc; reflexivity).
    destruct (rsp_sent_ends _ _ _ _ _ _ _ _ _ X E) as [(_ & c & R)|(_ & -> & R)].
    + exists e, tr. split; [left; exists c; exact R|exact Fr].
    + rewrite app_nil_r. exists e, []. split; [right; exact R|exact Fr].
Qed.
