(** * HF-III-A, the octets of a message (HF91, HF95, HF97, HF98; RFC 9112 §2, §6, §7, §8)

    [Spec.Req] and [Response.Resp] say which request or response a
    recipient reads and what input is left.  This file says which octets
    that message is, so that a definition over a connection can be written
    on octets and not on what is left:

    - [Spells R x a]: the octets [x], alone, are the message [a] for the
      reading relation [R], and what follows them on the connection is
      left as it is;
    - [ReqOctets], [RspOctets]: a request, and a response that ends by
      itself, as octets;
    - [req_octets], [rsp_octets]: every reading is such a prefix; nothing
      after it has an influence, not even on which profile accepts;
    - [ByClose]: the one message that has no such prefix, the response
      that ends with the connection (§6.3 items 3 and 8), and
      [rsp_octets_or_close], that there is no other case;
    - [req_one_cut], [rsp_one_cut]: two recipients that both read a
      message cut it at the same place;
    - [kind], [req_kind], [rsp_kind]: how the header section and the
      method decide the length of the content, in the order of §6.3, and
      [req_kind_reads], [rsp_kind_reads], that content is read so;
    - [req_not_early], [rsp_not_early]: no proper prefix of a message is
      a message: a recipient that has less has to wait. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Prefix Response.
Import ListNotations.

(** ** A message as a prefix *)
Definition Spells {A : Type} (R : bytes -> A -> bytes -> Prop) (u : bytes) (a : A) : Prop :=
  u <> [] /\ forall z, R (u ++ z) a z.

(** [Cut R x a x']: the message is the octets before [x']. *)
Definition Cut {A : Type} (R : bytes -> A -> bytes -> Prop) (x : bytes) (a : A) (x' : bytes) : Prop :=
  exists u, x = u ++ x' /\ Spells R u a.

Lemma split_lf_cut x raw x' : split_lf x = Some (raw, x') -> x = raw ++ LF :: x' /\ forall z, split_lf (raw ++ LF :: z) = Some (raw, z).
Proof.
  revert raw. induction x as [|b x IH]; intros raw E; cbn [split_lf] in E; [discriminate|].
  destruct (byte_eqb b LF) eqn:B.
  - injection E as <- <-. apply byte_eqb_eq in B. subst b. split; reflexivity.
  - destruct (split_lf x) as [[r0 x0]|] eqn:E0; [|discriminate]. injection E as <- <-.
    destruct (IH r0 eq_refl) as [-> H]. split; [reflexivity|]. intros z. cbn [List.app split_lf]. rewrite B, H. reflexivity.
Qed.

Lemma line_cut blf bcr x c x' : line blf bcr x = LOk c x' -> Cut (fun x c x' => line blf bcr x = LOk c x') x c x'.
Proof.
  unfold line, next_line. destruct (split_lf x) as [[raw x0]|] eqn:E; [|discriminate]. destruct (split_lf_cut _ _ _ E) as [-> H].
  intros K. exists (raw ++ [LF]). assert (x0 = x') as ->.
  { destruct (strip_cr raw); [|destruct blf; [|discriminate]]; injection K as _ ->; reflexivity. }
  split; [rewrite <- app_assoc; reflexivity|]. split; [destruct raw; discriminate|]. intros z. cbv beta. rewrite <- app_assoc. cbn [List.app]. rewrite H.
  destruct (strip_cr raw); [|destruct blf; [|discriminate]]; injection K as <-; reflexivity.
Qed.

Lemma pline_cut p pos x c x' : pline p pos x = LOk c x' -> exists u, x = u ++ x' /\ u <> [] /\ forall z, pline p pos (u ++ z) = LOk c z.
Proof. exact (line_cut _ _ _ _ _). Qed.

(** ** Field section, start line, chunked coding *)
Lemma fields_cut p pos cur first x fs x' : Fields p pos cur first x fs x' ->
  exists u, x = u ++ x' /\ u <> [] /\ forall z, Fields p pos cur first (u ++ z) fs z.
Proof.
  induction 1 as [cur first x x' o E F|cur first x x1 n r o fs x' E N F _ (v & -> & _ & IH)|cur first x x1 n w r o fs x' W E N Nw Fw F _ (v & -> & _ & IH)
    |x x1 b c fs x' W E B _ (v & -> & _ & IH)|first x x1 n r b c k fs x' W E B _ (v & -> & _ & IH)];
    destruct (pline_cut _ _ _ _ _ E) as (u & -> & Nu & H).
  - exists u. split; [reflexivity|]. split; [exact Nu|]. intros z. exact (F_end p pos cur first _ z o (H z) F).
  - exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
    exact (F_field p pos cur first _ _ n r o fs z (H _) N F (IH z)).
  - exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
    exact (F_field_ws p pos cur first _ _ n w r o fs z W (H _) N Nw Fw F (IH z)).
  - exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
    exact (F_ws_line p pos _ _ b c fs z W (H _) B (IH z)).
  - exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
    exact (F_obs_fold p pos first _ _ n r b c k fs z W (H _) B (IH z)).
Qed.

(** The header section of a request, with the empty lines before it that
    the profile skips (§2.2). *)
Lemma head_cut p x rl fs x' : Head p x rl fs x' -> exists u, x = u ++ x' /\ u <> [] /\ forall z, Head p (u ++ z) rl fs z.
Proof.
  induction 1 as [x x1 rl fs x' K E _ (v & -> & _ & IH)|x c x1 rl fs x' E L F]; destruct (pline_cut _ _ _ _ _ E) as (u & -> & Nu & H).
  - exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
    exact (H_skip_empty p _ _ rl fs z K (H _) (IH z)).
  - destruct (fields_cut _ _ _ _ _ _ _ F) as (v & -> & _ & G). exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|].
    intros z. rewrite <- app_assoc. exact (H_start p _ c _ rl fs z (H _) L (G z)).
Qed.

(** HF95: chunks, extensions, last chunk and trailer section (§7.1) are
    octets too: the coding says itself where it ends. *)
Lemma chunked_cut p x d tr x' : Chunked p x d tr x' -> exists u, x = u ++ x' /\ u <> [] /\ forall z, Chunked p (u ++ z) d tr z.
Proof.
  induction 1 as [x x1 zs ext tr x' E Z X F|x x1 hs ext d x2 data tr x' E Hs X P L Ex _ (v & -> & _ & IH)];
    destruct (line_cut _ _ _ _ _ E) as (u & -> & Nu & H).
  - destruct (fields_cut _ _ _ _ _ _ _ F) as (v & -> & _ & G). exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|].
    intros z. rewrite <- app_assoc. exact (C_last p _ _ zs ext tr z (H _) Z X (G z)).
  - exists (u ++ d ++ CR :: LF :: v). split; [rewrite Ex, <- !app_assoc; reflexivity|]. split; [destruct u; [congruence|discriminate]|].
    intros z. rewrite <- !app_assoc. cbn [List.app]. exact (C_chunk p _ _ hs ext d _ data tr z (H _) Hs X P L eq_refl (IH z)).
Qed.

Lemma body_cut p minor fs x b tr x' f : Body p minor fs x b tr x' f -> exists u, x = u ++ x' /\ forall z, Body p minor fs (u ++ z) b tr z f.
Proof.
  destruct 1 as [x b tr x' H1 H2 H3 H4 H5 H6 H7 H8 H9 C|x n b x' H1 H2 H3 H4 H5 E L|x H1 H2].
  - destruct (chunked_cut _ _ _ _ _ C) as (u & -> & _ & G). exists u. split; [reflexivity|]. intros z. apply B_chunked; auto.
  - exists b. split; [exact E|]. intros z. exact (B_length p minor fs _ n b z H1 H2 H3 H4 H5 eq_refl L).
  - exists []. split; [reflexivity|]. intros z. exact (B_none p minor fs z H1 H2).
Qed.

(** ** Requests *)
Definition ReqOctets (p : Profile) (u : bytes) (q : request) (close : bool) : Prop := Spells (fun x q x' => Req p x q x' close) u q.

(** Deliverable 1 and 3: what a server read is the octets [u], they are
    consumed, and [x'] is untouched. *)
Theorem req_octets p x q x' close : Req p x q x' close <-> exists u, x = u ++ x' /\ ReqOctets p u q close.
Proof.
  split; [|intros (u & -> & _ & H); exact (H x')].
  destruct 1 as [x m t maj minor fs x1 b tr x' forced close H V T Ho C B K]. destruct (head_cut _ _ _ _ _ H) as (u & -> & Nu & G).
  assert (X : exists v, x1 = v ++ x' /\ forall z, ReqBody p m minor fs (v ++ z) b tr z forced).
  { unfold ReqBody in *. destruct (bytes_eqb m s_CONNECT); [destruct B as (-> & -> & -> & F); exists []; auto|exact (body_cut _ _ _ _ _ _ _ _ B)]. }
  destruct X as (v & -> & Y). exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
  exact (R_intro p _ m t maj minor fs _ b tr z forced close (G _) V T Ho C (Y z) K).
Qed.

Corollary req_more p x q x' close y : Req p x q x' close -> Req p (x ++ y) q (x' ++ y) close.
Proof. intros H. apply req_octets in H as (u & -> & U). apply req_octets. exists u. split; [symmetry; apply app_assoc|exact U]. Qed.

(** Two servers, whatever they accept, cut the input at one place, and
    read one message up to runs of spaces. *)
Theorem req_one_cut p1 p2 x q1 q2 r1 r2 c1 c2 : Req p1 x q1 r1 c1 -> Req p2 x q2 r2 c2 -> r1 = r2 /\ req_sim q1 q2.
Proof.
  intros H1 H2. apply (Req_mono p1 lenient (profile_le_lenient p1)) in H1. apply (Req_mono p2 lenient (profile_le_lenient p2)) in H2.
  destruct (spec_complete _ _ _ _ _ H1) as (q1' & c1' & E1 & S1). destruct (spec_complete _ _ _ _ _ H2) as (q2' & c2' & E2 & S2).
  rewrite E1 in E2. injection E2 as <- <- _. split; [reflexivity|]. exact (req_sim_trans _ _ _ S1 (req_sim_sym _ _ S2)).
Qed.

(** Octets that are one request to some server are not the beginning of
    another one to any. *)
Theorem req_not_early p1 p2 u v q1 q2 c1 c2 : ReqOctets p1 u q1 c1 -> ReqOctets p2 (u ++ v) q2 c2 -> v = [].
Proof.
  intros [_ H1] [_ H2]. destruct (req_one_cut _ _ _ _ _ _ _ _ _ (H1 v) ltac:(rewrite <- (app_nil_r (u ++ v)); exact (H2 []))) as [E _]. exact E.
Qed.

(** ** Responses *)

(** A response that says itself where it ends; whether the connection has
    ended does not matter to it. *)
Definition RspOctets (rp : RProfile) (m u : bytes) (r : response) (c : conn) : Prop :=
  forall eof, Spells (fun x r x' => Resp rp eof m x r x' c) u r.

Lemma rhead_cut rp x ver st rs fs x' : RHead rp x ver st rs fs x' -> exists u, x = u ++ x' /\ u <> [] /\ forall z, RHead rp (u ++ z) ver st rs fs z.
Proof.
  destruct 1 as [x c x1 ver st rs fs x' E L F]. destruct (pline_cut _ _ _ _ _ E) as (u & -> & Nu & H). destruct (fields_cut _ _ _ _ _ _ _ F) as (v & -> & _ & G).
  exists (u ++ v). split; [apply app_assoc|]. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
  exact (RH_intro rp _ c _ ver st rs fs z (H _) L (G z)).
Qed.

Theorem rsp_octets rp m x r x' c : Resp rp false m x r x' c <-> exists u, x = u ++ x' /\ RspOctets rp m u r c.
Proof.
  split; [|intros (u & -> & H); exact (proj2 (H false) x')].
  intros H. inversion H as [x0 maj minor st rs fs x1 b tr x2 c0 c1 Hh V B K]; subst. destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & -> & Nu & G).
  assert (X : exists v, x1 = v ++ x' /\ forall eof z, RBody (rp_base rp) eof m st minor fs (v ++ z) b tr z c0).
  { inversion B; subst; try discriminate.
    - exists []. split; [reflexivity|]. intros eof z. apply RB_tunnel; assumption.
    - exists []. split; [reflexivity|]. intros eof z. apply RB_nobody; assumption.
    - match goal with X : Body _ _ _ _ _ _ _ _ |- _ => destruct (body_cut _ _ _ _ _ _ _ _ X) as (v & -> & Y) end. exists v. split; [reflexivity|]. intros eof z.
      apply RB_framed; auto. }
  destruct X as (v & -> & Y). exists (u ++ v). split; [apply app_assoc|]. intros eof. split; [destruct u; [congruence|discriminate]|]. intros z. rewrite <- app_assoc.
  exact (Rs_intro rp eof m _ 1 minor st rs fs _ b tr z c0 c (G _) eq_refl (Y eof z) K).
Qed.

(** §6.3: neither chunked nor a length says where the content ends, so
    the end of the connection does: all there is belongs to the message
    and nothing is left. *)
Definition ByClose (rp : RProfile) (m x : bytes) (r : response) : Prop :=
  exists minor st rs fs h, RHead rp x (1, minor) st rs fs (rsp_body r) /\ x = h ++ rsp_body r /\ h <> [] /\
    r = mkResponse (1, minor) st rs fs (rsp_body r) [] /\ tunnel m st = false /\ no_body m st = false /\
    (TeClose (rp_base rp) minor fs \/ (field_values s_transfer_encoding fs = [] /\ field_values s_content_length fs = [])).

Theorem rsp_octets_or_close rp m x r x' c : Resp rp true m x r x' c <->
  (exists u, x = u ++ x' /\ RspOctets rp m u r c) \/ (ByClose rp m x r /\ x' = [] /\ c = CClose).
Proof.
  split.
  - intros H. inversion H as [x0 maj minor st rs fs x1 b tr x2 c0 c1 Hh V B K]; subst.
    assert (F : forall X : RBody (rp_base rp) false m st minor fs x1 b tr x' c0, exists u, x = u ++ x' /\ RspOctets rp m u (mkResponse (1, minor) st rs fs b tr) c).
    { intros X. apply rsp_octets. exact (Rs_intro rp false m x 1 minor st rs fs x1 b tr x' c0 c Hh eq_refl X K). }
    destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (h & E & Nh & _).
    inversion B; subst.
    + left. apply F. apply RB_tunnel; assumption.
    + left. apply F. apply RB_nobody; assumption.
    + right. cbn in K. subst c. split; [|split; reflexivity]. exists minor, st, rs, fs, h. cbn [rsp_body]. auto 10.
    + right. cbn in K. subst c. split; [|split; reflexivity]. exists minor, st, rs, fs, h. cbn [rsp_body]. auto 10.
    + left. apply F. apply RB_framed; assumption.
  - intros [(u & -> & H)|[(minor & st & rs & fs & h & Hh & _ & _ & -> & T & N & D) [-> ->]]]; [exact (proj2 (H true) x')|]. cbn [rsp_body] in *.
    refine (Rs_intro rp true m x 1 minor st rs fs _ _ [] [] CClose CClose Hh eq_refl _ eq_refl).
    destruct D as [D|[D1 D2]]; [apply RB_te_close|apply RB_eof]; auto.
Qed.

Theorem rsp_one_cut p1 p2 eof m x r1 r2 x1 x2 c1 c2 : Resp p1 eof m x r1 x1 c1 -> Resp p2 eof m x r2 x2 c2 -> x1 = x2 /\ rsp_sim r1 r2.
Proof. intros H1 H2. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ H1 H2). auto. Qed.

Theorem rsp_not_early p1 p2 m u v r1 r2 c1 c2 : RspOctets p1 m u r1 c1 -> RspOctets p2 m (u ++ v) r2 c2 -> v = [].
Proof.
  intros H1 H2. destruct (H1 false) as [_ K1]. destruct (H2 false) as [_ K2]. specialize (K2 []). rewrite app_nil_r in K2.
  exact (proj1 (rsp_one_cut _ _ _ _ _ _ _ _ _ _ _ (K1 v) K2)).
Qed.

(** More input does not take away a response that ended by itself, nor
    does the end of the connection. *)
Corollary rsp_more rp eof m x r x' c y : Resp rp false m x r x' c -> Resp rp eof m (x ++ y) r (x' ++ y) c.
Proof. intros H. apply rsp_octets in H as (u & -> & H). rewrite <- app_assoc. exact (proj2 (H eof) (x' ++ y)). Qed.

(** ** HF93: how the length of the content is decided (§6.3) *)

(** [KEmpty]: none; [KChunks]: the coding says where it ends; [KCount]: as
    many octets as Content-Length says; [KClosing]: up to the end of the
    connection; [KSwitch]: none, and what follows is not HTTP/1.1;
    [KFault]: it cannot be told. *)
Inductive kind := KEmpty | KChunks | KCount | KClosing | KSwitch | KFault.
Definition last_coding (fs : list field) : bytes := last (map coding_name (list_elems (field_values s_transfer_encoding fs))) [].
Definition coded_kind (fs : list field) (other none : kind) : kind :=
  match field_values s_transfer_encoding fs, field_values s_content_length fs with
  | _ :: _, _ => if bytes_eqb (last_coding fs) s_chunked then KChunks else other
  | [], _ :: _ => KCount
  | [], [] => none
  end.
(** Items 1 to 8 of §6.3 in their order: Transfer-Encoding before
    Content-Length; a request with neither has no content, a response
    with neither ends with the connection. [req_kind] follows the old
    [ReqBody] convention for CONNECT. [HFH1Detail.request_kind] is the
    method-independent HTTP/1.1 framing judgment. *)
Definition req_kind (m : bytes) (fs : list field) : kind := if bytes_eqb m s_CONNECT then KEmpty else coded_kind fs KFault KEmpty.
Definition rsp_kind (m : bytes) (st : nat) (fs : list field) : kind :=
  if tunnel m st then KSwitch else if no_body m st then KEmpty else coded_kind fs KClosing KClosing.

(** What each of them reads from [x]. *)
Definition ReadsAs (p : Profile) (k : kind) (fs : list field) (x b : bytes) (tr : list field) (x' : bytes) : Prop :=
  match k with
  | KEmpty | KSwitch => b = [] /\ tr = [] /\ x' = x
  | KChunks => Chunked p x b tr x'
  | KCount => x = b ++ x' /\ tr = [] /\ cl_elems (field_values s_content_length fs) <> [] /\ Forall (fun e => decimal_value e = length b) (cl_elems (field_values s_content_length fs))
  | KClosing => b = x /\ tr = [] /\ x' = []
  | KFault => False
  end.

Lemma body_kind p minor fs x b tr x' f other none : Body p minor fs x b tr x' f -> none = KEmpty \/ field_values s_transfer_encoding fs <> [] \/ field_values s_content_length fs <> [] ->
  ReadsAs p (coded_kind fs other none) fs x b tr x'.
Proof.
  intros H N. unfold coded_kind, last_coding. destruct H as [x b tr x' H1 _ _ H4 _ _ _ _ _ C|x n b x' H1 H2 _ H4 _ E L|x H1 H2].
  - destruct (field_values s_transfer_encoding fs) eqn:T; [contradiction|]. rewrite H4. change (bytes_eqb s_chunked s_chunked) with true. exact C.
  - rewrite H1. assert (CL : field_values s_content_length fs <> []) by (intros Z; apply H2; rewrite Z; reflexivity).
    destruct (field_values s_content_length fs) eqn:Z; [contradiction|]. cbn [ReadsAs]. rewrite Z, L. auto.
  - rewrite H1, H2 in *. destruct N as [->|[N|N]]; [cbn; auto|contradiction..].
Qed.

Theorem req_kind_reads p m minor fs x b tr x' f : ReqBody p m minor fs x b tr x' f -> ReadsAs p (req_kind m fs) fs x b tr x'.
Proof.
  unfold ReqBody, req_kind. destruct (bytes_eqb m s_CONNECT); [intros (-> & -> & -> & _); cbn; auto|]. intros H. apply (body_kind _ _ _ _ _ _ _ _ _ _ H). auto.
Qed.

Theorem rsp_kind_reads p eof m st minor fs x b tr x' c : RBody p eof m st minor fs x b tr x' c ->
  ReadsAs p (rsp_kind m st fs) fs x b tr x' /\ (rsp_kind m st fs = KClosing -> eof = true) /\ (c = CTunnel <-> rsp_kind m st fs = KSwitch).
Proof.
  unfold rsp_kind. intros H. destruct H as [x T|x T N|x T N C E|x T N H1 H2 E|x b tr x' f T N D B]; rewrite T; try rewrite N.
  - cbn. repeat split; congruence.
  - cbn. repeat split; congruence.
  - destruct C as (C1 & _ & _ & C2 & _). unfold coded_kind, last_coding. destruct (field_values s_transfer_encoding fs) eqn:Z; [contradiction|].
    destruct (bytes_eqb _ s_chunked) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|]. cbn. repeat split; auto; discriminate.
  - unfold coded_kind. rewrite H1, H2. cbn. repeat split; auto; discriminate.
  - split; [apply (body_kind _ _ _ _ _ _ _ _ _ _ B); auto|].
    assert (K : coded_kind fs KClosing KClosing = KChunks \/ coded_kind fs KClosing KClosing = KCount).
    { unfold coded_kind, last_coding. destruct B as [? ? ? ? H1 _ _ H4 _ _ _ _ _ _|? n ? ? H1 H2 _ _ _ _ _|? H1 H2].
      - destruct (field_values s_transfer_encoding fs); [contradiction|]. rewrite H4. auto.
      - rewrite H1. destruct (field_values s_content_length fs); [exfalso; apply H2; reflexivity|auto].
      - tauto. }
    destruct f; destruct K as [-> | ->]; repeat split; discriminate.
Qed.
