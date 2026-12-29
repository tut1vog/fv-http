(** * SD-2.0-X-A: what the sources say happened, apart from the core

    Each past mechanism is stated here as its sources tell it: which
    octets one end sent as one message, and where the other end took that
    message to stop.  None of the statements names [TRCommon.Core], a
    fact of [TRCommon], or that something is wrong.  That the core is
    broken is then a theorem about each.

    - [Links]: the weakest account of a connection of HTTP/1.1: what every
      event says of itself is true.  Whatever the rules are by which the
      two ends read, an execution is one ([run_links], [rrun_links]);
    - [Head_only]: the server takes the header section of a message for all
      of it, and what is behind it for the next request.  [M_length_unread]
      (CL.0 and its kin), [M_pause], [M_coding_unknown] (a list of codings
      with an empty element);
    - [M_inside], [M_beyond]: the server stops inside a message, or goes on
      into the next, for whatever reason;
    - [M_radix]: a length written with a leading zero, read in base 8;
    - [Over_read]: the client takes a response to go on past the beginning
      of the next.  [M_head_length], [M_interim_open], [M_over_read];
    - [M_second_inside]: a response in the content of another is read as
      the next one;
    - [other_end], [head_only], [radix], [over_read],
      [second_inside]: in every execution,
      with any rules, each of these breaks the core;
    - [Same_octets]: the server takes the very octets of a message, and
      reads another request in them; [M_waits]: a server has the header
      section of a message that is there whole, and waits for content it
      does not have.  Neither breaks the core: see [TRHistEx]. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response RRole HFUri HFOctets HFAssoc HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QARecv QAKeep TREnds TRBook TRCommon TRHop.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What every execution has in common *)
Inductive Links : list xev -> cconn * sconn -> Prop :=
| Ln_here : Links [] jfresh
| Ln_step t b e : Links t b -> xfacts e b -> Links (t ++ [e]) (xapply e b).
Theorem rrun_links h r c d t b : RRun h r c d t b -> Links t b.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & F)]; [constructor|now constructor]. Qed.
Theorem run_links r c d t b : QARead.Run r c d t b -> Links t b.
Proof. induction 1 as [|t b e b' _ IH (_ & -> & F)]; [constructor|now constructor]. Qed.
Lemma links_split t t' b : Links (t ++ t') b -> exists b0, Links t b0.
Proof.
  revert b. induction t' as [|e t' IH] using rev_ind; intros b R; [rewrite app_nil_r in R; eauto|].
  rewrite app_assoc in R. inversion R as [E|t0 b0 e0 R0 _ E]; [destruct (t ++ t'); discriminate E|]. apply app_inj_tail in E as [-> _]. exact (IH _ R0).
Qed.
Lemma links_last t e b : Links (t ++ [e]) b -> exists b0, Links t b0 /\ xfacts e b0.
Proof. intros R. inversion R as [E|t0 b0 e0 R0 F E]; [destruct t; discriminate E|]. apply app_inj_tail in E as [-> ->]. eauto. Qed.
Lemma links_at t e t' b : Links (t ++ e :: t') b -> exists b0, Links t b0 /\ xfacts e b0.
Proof. intros R. change (e :: t') with ([e] ++ t') in R. rewrite app_assoc in R. destruct (links_split _ _ _ R) as (b1 & R1). exact (links_last _ _ _ R1). Qed.
Lemma links_pos t b : Links t b -> bk_pos (book_of t) = spos (snd b) /\ len (s_in (snd b)) <= len (s_all (snd b)).
Proof.
  induction 1 as [|t [k s] e _ [P L] F]; [split; reflexivity|]. rewrite book_snoc. unfold spos in *. cbn [snd xapply] in *. destruct (book_of t) as [i p g en w bk]. cbn [bk_pos] in P. subst p.
  destruct e; cbn [enter sapply s_in s_all bk_pos] in *; rewrite ?length_app, ?length_skipn; try (split; lia); cbn [xfacts snd] in F; unfold spos in F.
  - split; [|lia]. destruct w; [cbn [bk_pos]; lia|]. destruct (_ <? _); [cbn [bk_pos]; lia|]. destruct (_ && _); cbn [bk_pos]; lia.
  - split; lia.
Qed.
(** What a server takes is in the account, from its place to its end. *)
Lemma take_got t i q a z m due b : Links (t ++ [XsTake i (Took q) a z m due]) b -> a < z -> In (a, z - a, true) (bk_got (book_of (t ++ [XsTake i (Took q) a z m due]))).
Proof.
  intros R L. destruct (links_last _ _ _ R) as ([k s] & R0 & F). destruct (links_pos _ _ R0) as [P _]. cbn [xfacts snd] in *. destruct F as (_ & A & _). rewrite <- A in P.
  rewrite book_snoc. destruct (book_of t) as [i0 p g en w bk]. cbn [bk_pos] in P. subst p. cbn [enter]. destruct w; [cbn [bk_got]; apply in_or_app; right; now left|].
  rewrite (proj2 (Nat.ltb_lt a z) L). cbn [bk_got]. apply in_or_app. right. now left.
Qed.

(** ** One message, two ends *)
(** [y] was sent as one request, and the server took one that begins where
    [y] does and stops at [z]. *)
Definition Taken_to (t : list xev) (y : qinst) (z : nat) : Prop := In y (begun t) /\ exists i q m due, In (XsTake i (Took q) (qi_at y) z m due) t.
Definition past (y : qinst) : nat := qi_at y + len (qi_text y).
Lemma meets_whole (a z z' : nat) (l l' : bool) (w w' : option nat) : a < z -> a < z' -> Agree (@Claim nat bool w l a z Whole true) (@Claim nat bool w' l' a z' Whole true) -> z = z'.
Proof. intros _ _ (_ & _ & _ & W1 & W2). destruct (W1 eq_refl) as [X _]. destruct (W2 eq_refl) as [Y _]. cbn in X, Y. lia. Qed.
Theorem other_end t b y z : Links t b -> Taken_to t y z -> qi_at y < z -> qi_text y <> [] -> z <> past y -> ~ Core (Wire t).
Proof.
  intros R (Iy & i & q & m & due & Ie) L Nt Nz C. apply In_nth_error in Iy as (n & Ny). apply in_split in Ie as (t1 & t2 & E). assert (E' : t = (t1 ++ [XsTake i (Took q) (qi_at y) z m due]) ++ t2) by (rewrite <- app_assoc; exact E).
  pose proof R as R'. rewrite E' in R'. destruct (links_split _ _ _ R') as (b1 & R1). pose proof (take_got _ _ _ _ _ _ _ _ R1 L) as G. assert (T0 : 0 < len (qi_text y)) by (destruct (qi_text y); [now destruct Nt|cbn; lia]).
  pose proof (W_req t n y Ny) as S1. pose proof (W_got t _ _ _ _ _ E' G) as S2. cbn iota in S2. replace (qi_at y + over_ (z - qi_at y)) with z in S2 by (unfold over_; lia).
  apply Nz. unfold past. symmetry. refine (meets_whole _ _ _ _ _ _ _ _ L (k_line _ C _ _ S1 S2 _)); [lia|]. split; [reflexivity|]. cbn. lia.
Qed.

(** ** The header section taken for the whole message *)
(** Of the text [u], [rest] is behind the header section. *)
Definition Headed (u rest : bytes) : Prop := exists rl fs, Head strict u rl fs rest.
Lemma headed_cut u rest : Headed u rest -> exists h, u = h ++ rest /\ h <> [].
Proof. intros (rl & fs & H). destruct (head_cut _ _ _ _ _ H) as (h & E & N & _). eauto. Qed.
(** Something is taken, by the server, to begin at [z]. *)
Definition Next_at (t : list xev) (z : nat) : Prop := exists i en z' m due, In (XsTake i en z z' m due) t /\ z < z'.
Record Head_only (t : list xev) (y : qinst) (z : nat) : Prop := {
  ho_takes : Taken_to t y z;
  ho_rest : exists rest, Headed (qi_text y) rest /\ rest <> [] /\ z + len rest = past y;
  ho_next : Next_at t z }.
Theorem head_only t b y z : Links t b -> Head_only t y z -> ~ Core (Wire t).
Proof.
  intros R [T (rest & H & N & E) _]. destruct (headed_cut _ _ H) as (h & Et & Nh). assert (0 < len h) by (destruct h; [now destruct Nh|cbn; lia]). assert (0 < len rest) by (destruct rest; [now destruct N|cbn; lia]).
  unfold past in E. rewrite Et, length_app in E. refine (other_end _ _ _ _ R T _ _ _); [lia|rewrite Et; destruct h; [now destruct Nh|discriminate]|unfold past; rewrite Et, length_app; lia].
Qed.
(** What is left of the mechanisms whose messages can not be written here
    (PH-01, 02, 04, 07, 09, 19, 20, 23; and PH-06, 22): the message was
    one, the server stopped inside it, and began the next there; or it
    went on into the next.  Why it did is not said. *)
Definition M_inside (t : list xev) : Prop := exists y z, Taken_to t y z /\ qi_at y < z < past y /\ Next_at t z.
Definition M_beyond (t : list xev) : Prop := exists y y' z, Taken_to t y z /\ qi_text y <> [] /\ In y' (begun t) /\ qi_at y' = past y /\ past y < z.
Theorem inside t b : Links t b -> M_inside t -> ~ Core (Wire t).
Proof. intros R (y & z & T & L & _). refine (other_end _ _ _ _ R T _ _ _); [lia| |lia]. intros E. unfold past in L. rewrite E in L. cbn in L. lia. Qed.
Theorem beyond t b : Links t b -> M_beyond t -> ~ Core (Wire t).
Proof. intros R (y & y' & z & T & N & _ & _ & L). refine (other_end _ _ _ _ R T _ N _); [unfold past in L; lia|lia]. Qed.
Definition coded (q : request) : list bytes := field_values s_transfer_encoding (req_fields q).
Definition lengths (q : request) : list bytes := field_values s_content_length (req_fields q).
(** PH-05, 18, 21, 32: the client sends a message that says its length;
    the server passes over that, and has the content for the next request. *)
Definition M_length_unread (t : list xev) : Prop := exists y z, lengths (qi_req y) <> [] /\ coded (qi_req y) = [] /\ Head_only t y z.
(** PH-08, 33: the same, and none of the content was sent by then: the
    server had given the message up, and it comes later. *)
Definition M_pause (t : list xev) : Prop := exists y z t1 t2 i q m due, lengths (qi_req y) <> [] /\ Head_only t y z /\ t = t1 ++ XsTake i (Took q) (qi_at y) z m due :: t2 /\ len (outs ToServer t1) = z /\ past y <= len (outs ToServer t).
(** PH-02, F-202 and F-203: the client says ",chunked" and means chunked;
    the server knows no coding of that name, and there is no length. *)
Definition M_coding_unknown (t : list xev) : Prop := exists y z, coded (qi_req y) = [B ",chunked"] /\ lengths (qi_req y) = [] /\ Head_only t y z.
(** PH-03, F-194 to F-196: a leading zero says base 8 to the server. *)
Definition octal_value (u : bytes) : nat := fold_left (fun acc b => acc * 8 + (bnat b - 48)) u 0.
Definition M_radix (t : list xev) : Prop := exists y z v rest, lengths (qi_req y) = [B "0" ++ v] /\ coded (qi_req y) = [] /\ Headed (qi_text y) rest /\ len rest = decimal_value (B "0" ++ v) /\
  Taken_to t y z /\ z + len rest = past y + octal_value (B "0" ++ v) /\ octal_value (B "0" ++ v) < len rest /\ Next_at t z.
Theorem length_unread t b : Links t b -> M_length_unread t -> ~ Core (Wire t).
Proof. intros R (y & z & _ & _ & H). exact (head_only _ _ _ _ R H). Qed.
Theorem pause t b : Links t b -> M_pause t -> ~ Core (Wire t).
Proof. intros R (y & z & t1 & t2 & i & q & m & due & _ & H & _). exact (head_only _ _ _ _ R H). Qed.
Theorem coding_unknown t b : Links t b -> M_coding_unknown t -> ~ Core (Wire t).
Proof. intros R (y & z & _ & _ & H). exact (head_only _ _ _ _ R H). Qed.
Theorem radix t b : Links t b -> M_radix t -> ~ Core (Wire t).
Proof.
  intros R (y & z & v & rest & _ & _ & H & _ & T & E & L & _). destruct (headed_cut _ _ H) as (h & Et & Nh). assert (0 < len h) by (destruct h; [now destruct Nh|cbn; lia]).
  unfold past in E. rewrite Et, length_app in E. refine (other_end _ _ _ _ R T _ _ _); [lia|rewrite Et; destruct h; [now destruct Nh|discriminate]|unfold past; rewrite Et, length_app; lia].
Qed.

(** ** A response read past its end *)
(** The client reads what it has for one response from [a] to [z]; the
    server's next one, [g], begins in between, and some of it is written. *)
Definition Over_read (t : list xev) (i : nat) (r : response) (a : nat) (g : HFXRun.rinst) : Prop := exists z fin m, In (XcRead i r a z fin m) t /\ In g (gens t) /\ a < ri_at g < z /\ ri_at g < Nat.min (stop g) (wrote_ t).
Theorem over_read t i r a g : Over_read t i r a g -> ~ Core (Wire t).
Proof.
  intros (z & fin & m & Ie & Ig & A & W) C. rewrite <- gives_gens in Ig. apply in_map_iff in Ig as ([[g' l] s] & E & Ig). cbn in E. subst g'.
  assert (Fi : In (i, a, z, fin, switched m) (files_ t)) by (unfold files_; apply in_flat_map; exists (XcRead i r a z fin m); split; [exact Ie|now left]).
  pose proof (W_file t _ _ _ _ _ Fi) as S1. pose proof (W_give t t [] g l s _ _ (eq_sym (app_nil_r t)) Ig (C_sent t g ltac:(lia))) as S2.
  destruct (k_line _ C _ _ S1 S2) as (_ & F & _); [split; [reflexivity|cbn; lia]|]. cbn in F. lia.
Qed.
(** The request that response is read for. *)
Definition Asked_with (t : list xev) (i : nat) (m : bytes) : Prop := exists y, nth_error (begun t) i = Some y /\ req_method (qi_req y) = m.
Definition rlengths (r : response) : list bytes := field_values s_content_length (rsp_fields r).
(** PH-39: the answer to HEAD says a length and has no content; the client
    goes on for as long as is said. *)
Definition M_head_length (t : list xev) : Prop := exists i r g g', Asked_with t i s_HEAD /\ In g (gens t) /\ rlengths (ri_rsp g) <> [] /\ Over_read t i r (ri_at g) g'.
(** PH-40: an interim response was not looked for; it is read on into what
    follows, as it says no length. *)
Definition M_interim_open (t : list xev) : Prop := exists i r g g', In g (gens t) /\ rsp_status (ri_rsp g) = 100 /\ rlengths (ri_rsp g) = [] /\ Over_read t i r (ri_at g) g'.
(** PH-41: a response is read a little further than it goes. *)
Definition M_over_read (t : list xev) : Prop := exists i r g g', In g (gens t) /\ stop g <= ri_at g' /\ Over_read t i r (ri_at g) g'.
Theorem head_length t : M_head_length t -> ~ Core (Wire t).
Proof. intros (i & r & g & g' & _ & _ & _ & H). exact (over_read _ _ _ _ _ H). Qed.
Theorem interim_open t : M_interim_open t -> ~ Core (Wire t).
Proof. intros (i & r & g & g' & _ & _ & _ & H). exact (over_read _ _ _ _ _ H). Qed.
Theorem read_past t : M_over_read t -> ~ Core (Wire t).
Proof. intros (i & r & g & g' & _ & _ & H). exact (over_read _ _ _ _ _ H). Qed.

(** ** A response read as two *)
(** The client has one response, [g], for over at [z], before all of it that
    is written, and what follows for the next one. *)
Definition Read_short (t : list xev) (g : HFXRun.rinst) (z : nat) : Prop := exists i r fin m, In g (gens t) /\ In (XcRead i r (ri_at g) z fin m) t /\ ri_at g < z < Nat.min (stop g) (wrote_ t).
Theorem read_short t g z : Read_short t g z -> ~ Core (Wire t).
Proof.
  intros (i & r & fin & m & Ig & Ie & L) C. rewrite <- gives_gens in Ig. apply in_map_iff in Ig as ([[g' l] s] & E & Ig). cbn in E. subst g'.
  assert (Fi : In (i, ri_at g, z, fin, switched m) (files_ t)) by (unfold files_; apply in_flat_map; exists (XcRead i r (ri_at g) z fin m); split; [exact Ie|now left]).
  pose proof (W_file t _ _ _ _ _ Fi) as S1. pose proof (W_give t t [] g l s _ _ (eq_sym (app_nil_r t)) Ig (C_sent t g ltac:(lia))) as S2.
  destruct (k_line _ C _ _ S1 S2) as (_ & _ & _ & W & _); [split; [reflexivity|cbn; lia]|]. destruct (W eq_refl) as [X _]. cbn in X. lia.
Qed.
(** PH-43, by F-247: the response held in the content of another is read as
    the second one. *)
Definition M_second_inside (t : list xev) : Prop := exists g z i r z' fin m, Read_short t g z /\ In (XcRead i r z z' fin m) t /\ z < z' <= stop g.
Theorem second_inside t : M_second_inside t -> ~ Core (Wire t).
Proof. intros (g & z & i & r & z' & fin & m & H & _). exact (read_short _ _ _ H). Qed.

(** ** What is not about where a message ends *)
(** PH-10, 24, 29, 30: the server takes exactly the octets that were sent
    as one message, and has another request in them. *)
Definition Same_octets (t : list xev) (q q' : request) : Prop := exists y i m due, In y (begun t) /\ qi_req y = q /\ q' <> q /\ In (XsTake i (Took q') (qi_at y) (past y) m due) t.
(** PH-06, F-092 and F-093: a message without content is there, whole;
    the server has its header section, reads a length in it that is not
    nought, and has not taken the message, given it up or answered. *)
Definition M_waits (t : list xev) (b : cconn * sconn) : Prop := exists y i q, In y (begun t) /\ lengths (qi_req y) = [] /\ coded (qi_req y) = [] /\ In (XsHead i q) t /\ s_mode (snd b) = Bodying q /\
  (exists v, lengths q = [v] /\ 0 < decimal_value v) /\ spos (snd b) = qi_at y /\ past y = len (s_all (snd b)) /\ gens t = [].
