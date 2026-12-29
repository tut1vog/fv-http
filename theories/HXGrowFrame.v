(** * HFX132 and HFX133 (file HXGrowFrame): the frame a response is begun
      with, and the one its fields say

    [HXGrow.IStart] settles a frame, and [HXGrow.Fits] asks only that the
    content fits it.  Nothing there says that it is the frame which the
    method, the status and the fields give the response by RFC 9112 §6.3:
    one with a Content-Length after which the connection closes could be
    begun as [FClose].

    - [FrameAgrees m r f]: [f] is what [HFOctets.rsp_kind], the order of
      §6.3, says of [r].  It says so of one frame at most ([agree_one]) and
      does not look at the content;
    - [length_not_close]: with a Content-Length that counts, it is not
      [FClose], whether the connection closes after it or not;
    - [right_label]: under HF's rule for responses each one that is not in
      chunks has a frame that agrees, and it fits its content;
    - [right_octets]: and then the frame is how the octets really end:
      [FClose] where only the end of the connection ends them, the others
      where they end by themselves;
    - [SRun]: the executions in which every response is begun with the
      frame that agrees.  It is a condition on the events and not on the
      rules, so that [IRun] still has the others.  Under HF's rules what is
      given at once is there in steps ([right_steps]).

    And three things that are not the same (HFX133):
    - [HXGrowFact.Grown_final], [IFinish]: the server has generated it all;
    - [Written_out]: all its octets are written;
    - [Seen_end]: what the client has settles where it ends: the octets, or
      with [FClose] the end of the connection.
    [seen_length]: with a length, seen is written, and it was not given up;
    [seen_close]: with [FClose] the server has ended its writing and all it
    wrote is there, and it is finished or given up; the client cannot tell
    which ([HXGrowEx.close_alike]).  [finish_unseen]: as the server
    finishes it, the client has not seen the end. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response HFOctets HFDuplex HFServerRead HFClientRead HFAssoc HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QAKeep QARecv HXWrite HXReply HXPledge HXFinal HXGrow HXGrowStd HXGrowFact.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** What the fields say (HFX132) *)
Definition kind_of (m : bytes) (r : response) : kind := rsp_kind m (rsp_status r) (rsp_fields r).
Definition Counts (r : response) (n : nat) : Prop := let e := cl_elems (field_values s_content_length (rsp_fields r)) in e <> [] /\ Forall (fun x => decimal_value x = n) e.
Definition FrameAgrees (m : bytes) (r : response) (f : frame) : Prop := match f with
  | FNone => kind_of m r = KEmpty \/ kind_of m r = KSwitch
  | FLen n => kind_of m r = KCount /\ Counts r n
  | FClose => kind_of m r = KClosing end.
Theorem agree_one m r f f' : FrameAgrees m r f -> FrameAgrees m r f' -> f = f'.
Proof.
  destruct f as [|n|], f' as [|n'|]; cbn; intros A B; try reflexivity.
  4: { destruct A as (_ & Ne & A), B as (_ & _ & B). destruct (cl_elems _) as [|e l]; [now destruct Ne|]. inversion A; inversion B; congruence. }
  all: exfalso; repeat match goal with X : _ \/ _ |- _ => destruct X as [X|X] | X : _ /\ _ |- _ => destruct X as (X & _) end; congruence.
Qed.
(** The content has no say. *)
Lemma agree_body m r b f : FrameAgrees m (with_body r b) f <-> FrameAgrees m r f.
Proof. reflexivity. Qed.
Lemma kind_count m r : tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = false -> field_values s_transfer_encoding (rsp_fields r) = [] -> field_values s_content_length (rsp_fields r) <> [] -> kind_of m r = KCount.
Proof. intros T N E C. unfold kind_of, rsp_kind, coded_kind. rewrite T, N, E. destruct (field_values s_content_length _); [now destruct C|reflexivity]. Qed.
(** With a Content-Length and no Transfer-Encoding it does not end with
    the connection. *)
Theorem length_not_close m r : field_values s_transfer_encoding (rsp_fields r) = [] -> field_values s_content_length (rsp_fields r) <> [] -> ~ FrameAgrees m r FClose.
Proof.
  intros E C. cbn. unfold kind_of, rsp_kind, coded_kind. rewrite E. destruct (field_values s_content_length _); [now destruct C|]. destruct (tunnel _ _); [discriminate|]. destruct (no_body _ _); discriminate.
Qed.
Theorem length_agrees m r n : tunnel m (rsp_status r) = false -> no_body m (rsp_status r) = false -> field_values s_transfer_encoding (rsp_fields r) = [] -> Counts r n -> forall f, FrameAgrees m r f <-> f = FLen n.
Proof.
  intros T N E C f. assert (A : FrameAgrees m r (FLen n)) by (split; [apply kind_count; auto; destruct C as (Ne & _); intros Z; rewrite Z in Ne; now apply Ne|exact C]).
  split; [intros B; exact (agree_one _ _ _ _ B A)|intros ->; exact A].
Qed.

(** *** Under HF's rule for responses *)
Definition Allowed (g : rules) (op : opening) (u : bytes) : Prop := let p := (ri_rsp (op_inst op u), ri_text (op_inst op u)) in match op_place op with
  | At a => sr_answer (R_reply g) (op_view op) a [p] (op_cl op)
  | Before q f => sr_early (R_reply g) (op_view op) q p (op_cl op) /\ lr_early (R_last g) q (fst p) f end.
Lemma completes_allowed g op u : Completes g op u <-> Fits (op_frame op) (op_cl op) (op_body op ++ u) /\ Allowed g op u.
Proof. reflexivity. Qed.
Lemma octets_fit rp m t r b k : RspOctets rp m t (with_body r b) k -> kind_of m r <> KClosing /\ (kind_of m r <> KChunks -> exists f, FrameAgrees m r f /\ forall cl, Fits f cl b).
Proof.
  intros O. pose proof (proj2 (O false) []) as R. unfold with_body in R. inversion R as [x maj minor st rs fs x1 bd tr x2 c0 c1 Hh Mj Bd K E1 E2]; subst. apply rsp_kind_reads in Bd as (A & C & _). fold (kind_of m r) in A, C.
  split; [intros E; discriminate (C E)|]. intros N. destruct (kind_of m r) eqn:Q; cbn [ReadsAs] in A.
  - exists FNone. split; [now left|]. intros cl. apply A.
  - exfalso. exact (N eq_refl).
  - destruct A as (_ & _ & Ne & Fo). exists (FLen (len b)). split; [|reflexivity]. split; [exact Q|split; assumption].
  - discriminate (C eq_refl).
  - exists FNone. split; [now right|]. intros cl. apply A.
  - destruct A.
Qed.
Lemma close_kind rp m t r : ByClose rp m t r -> kind_of m r = KClosing.
Proof.
  intros (minor & st & rs & fs & h & Hh & _ & _ & -> & T & N & D). unfold kind_of, rsp_kind, coded_kind, last_coding. cbn [rsp_status rsp_fields]. rewrite T, N. destruct D as [(C1 & _ & _ & C2 & _)|(-> & ->)]; [|reflexivity].
  destruct (field_values s_transfer_encoding fs) eqn:Z; [now destruct C1|]. destruct (bytes_eqb _ s_chunked) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity].
Qed.
Lemma wrote_close m up ws w dd k : Wrote m up ws w dd k -> kind_of m (last ws none_yet) = KClosing -> k = CClose.
Proof.
  induction 1 as [r u k O _ _|r u B|r u k0 ws w dd k O _ _ W IH]; [|reflexivity|].
  - cbn [last]. intros E. pose proof (proj2 (O false) []) as R. inversion R as [x maj minor st rs fs x1 bd tr x2 c0 c1 Hh Mj Bd K E1 E2]; subst. apply rsp_kind_reads in Bd as (_ & C & _). discriminate (C E).
  - destruct ws as [|r1 ws]; [destruct (wrote_some _ _ _ _ _ _ W eq_refl)|exact IH].
Qed.
Lemma replied_close a ws w k : Replied a ws w k -> kind_of (amethod a) (last ws none_yet) = KClosing -> k = CClose.
Proof. destruct a as [q|st m|m]; cbn; [intros (dd & W)|intros (r & dd & -> & _ & W)|intros (r & dd & -> & _ & W)]; exact (wrote_close _ _ _ _ _ _ W). Qed.

Section Std.
Variables (g : rules) (d : scfg).
Hypothesis Ans : R_reply g = sstd d.
Lemma allowed_cut op u : Allowed g op u -> HFXRun.Cut (op_method op) [ri_rsp (op_inst op u)] [ri_text (op_inst op u)].
Proof. unfold Allowed, op_method. rewrite Ans. destruct (op_place op) as [a|q f]; [intros (C & _); exact C|intros ((C & _) & _); exact C]. Qed.
Lemma allowed_close op u : Allowed g op u -> kind_of (op_method op) (op_rsp op) = KClosing -> op_cl op = true.
Proof.
  unfold Allowed, op_method. rewrite Ans. destruct (op_place op) as [a|q f].
  - intros (_ & k & Rp & _ & Cl & _) K. apply Cl. apply (replied_close _ _ _ _ Rp). cbn [map fst]. rewrite last_last. exact K.
  - intros ((_ & _ & k & O & _) & _) K. destruct (octets_fit _ _ _ _ _ _ O) as (N & _). now destruct N.
Qed.
(** The one that agrees is there, and what the rule allows fits it. *)
Theorem label_fits op u : Allowed g op u -> kind_of (op_method op) (op_rsp op) <> KChunks -> exists f, FrameAgrees (op_method op) (op_rsp op) f /\ Fits f (op_cl op) (op_body op ++ u).
Proof.
  intros A N. pose proof (allowed_cut _ _ A) as C. cbn [op_inst ri_rsp ri_text] in C. inversion C as [|r t B|r t k ws us O C']; subst.
  - exists FClose. pose proof (close_kind _ _ _ _ B) as K. split; [exact K|]. exact (allowed_close _ _ A K).
  - destruct (octets_fit _ _ _ _ _ _ O) as (_ & F). destruct (F N) as (f & Ag & Fi). exists f. split; [exact Ag|apply Fi].
Qed.
Definition relabel (f : frame) (op : opening) : opening := mkOpening (op_num op) (op_ord op) (op_at op) (op_place op) (op_view op) (op_rsp op) (op_head op) f (op_cl op) (op_body op).
Theorem right_label op u : Completes g op u -> kind_of (op_method op) (op_rsp op) <> KChunks -> exists f, FrameAgrees (op_method op) (op_rsp op) f /\ Completes g (relabel f op) u.
Proof. intros (_ & A) N. destruct (label_fits op u A N) as (f & Ag & F). exists f. split; [exact Ag|]. split; [exact F|exact A]. Qed.
(** The frame that agrees is how the octets end. *)
Theorem right_octets op u : Completes g op u -> FrameAgrees (op_method op) (op_rsp op) (op_frame op) -> let r := ri_rsp (op_inst op u) in let t := ri_text (op_inst op u) in
  match op_frame op with FClose => ByClose rstrict (op_method op) t r /\ op_cl op = true | _ => exists k, RspOctets rstrict (op_method op) t r k end.
Proof.
  intros (_ & A) Ag. cbn zeta. pose proof (allowed_cut _ _ A) as C. inversion C as [|r t B|r t k ws us O C']; subst.
  - pose proof (close_kind _ _ _ _ B) as K. change (kind_of (op_method op) (op_rsp op) = KClosing) in K. destruct (op_frame op); cbn in Ag; [destruct Ag; congruence|destruct Ag; congruence|]. split; [exact B|exact (allowed_close _ _ A K)].
  - destruct (octets_fit _ _ _ _ _ _ O) as (N & _). destruct (op_frame op); cbn in Ag; [now exists k|now exists k|contradiction].
Qed.
End Std.

(** ** The executions with the right frames *)
Definition Right (op : opening) : Prop := FrameAgrees (op_method op) (op_rsp op) (op_frame op).
Lemma right_grown op w : Right (grown op w) <-> Right op.
Proof. reflexivity. Qed.
Section Run.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation run := (IRun hd g c d).
Definition SRun (t : list iev) (x : ist) : Prop := run t x /\ Forall Right (flat_map starts t).
Theorem srun_split t t' x : SRun (t ++ t') x -> exists y, SRun t y.
Proof. intros (R & F). destruct (irun_split _ _ _ _ _ _ _ R) as (y & R'). exists y. split; [exact R'|]. rewrite flat_map_app in F. now apply Forall_app in F. Qed.
Theorem srun_step t x e x' : SRun t x -> IStep hd g c d x e x' -> (forall op, e = IStart op -> Right op) -> SRun (t ++ [e]) x'.
Proof.
  intros (R & F) S E. split; [econstructor; eassumption|]. rewrite flat_map_app. apply Forall_app. split; [exact F|]. destruct e; try constructor; [now apply E|constructor].
Qed.
Lemma right_start t x op : SRun t x -> In (IStart op) t -> Right op.
Proof. intros (_ & F) I. rewrite Forall_forall in F. apply F, in_flat_map. eexists. split; [exact I|now left]. Qed.
(** What is under way, finished or given up has it as well. *)
Theorem right_under t x op : SRun t x -> under (i_gen x) = [op] -> Right op.
Proof.
  intros R U. assert (G : i_gen x = Open op \/ i_gen x = Stopped op) by (destruct (i_gen x); try discriminate U; injection U as ->; auto).
  destruct (open_from _ _ _ _ _ _ _ (proj1 R) G) as (t1 & op0 & t2 & -> & _ & -> & _). apply right_grown. apply (right_start _ _ _ R). apply in_or_app. right. now left.
Qed.
Theorem right_end t x e op : SRun t x -> In e t -> ends e = [op] -> Right op.
Proof.
  intros R I E. apply in_split in I as (t1 & t2 & ->). destruct (finish_from _ _ _ _ _ _ _ _ _ (proj1 R) E) as (t3 & op0 & t4 & -> & _ & -> & _). apply right_grown, (right_start _ _ _ R). apply in_or_app. left. apply in_or_app. right. now left.
Qed.
(** No response with a Content-Length is there as one that ends with the
    connection. *)
Theorem no_false_close t x op : SRun t x -> In (IStart op) t -> field_values s_transfer_encoding (rsp_fields (op_rsp op)) = [] -> field_values s_content_length (rsp_fields (op_rsp op)) <> [] -> op_frame op <> FClose.
Proof. intros R I T C E. pose proof (right_start _ _ _ R I) as A. unfold Right in A. rewrite E in A. exact (length_not_close _ _ T C A). Qed.
Theorem srun_embed t b : HRun hd g c d t b -> SRun (map IEv t) (mkIst b Idle).
Proof. intros R. split; [now apply grow_embed|]. replace (flat_map starts (map IEv t)) with (@nil opening) by (clear; induction t; [reflexivity|assumption]). constructor. Qed.
(** A response finished with a frame that agrees ends as it says. *)
Theorem finish_octets t x op : R_reply g = sstd d -> SRun t x -> In (IFinish op) t -> let r := with_body (op_rsp op) (op_body op) in
  match op_frame op with FClose => ByClose rstrict (op_method op) (op_text op) r /\ op_cl op = true | _ => exists k, RspOctets rstrict (op_method op) (op_text op) r k end.
Proof.
  intros A R I. pose proof (right_end _ _ _ op R I eq_refl) as Ri. apply in_split in I as (t1 & t2 & ->). destruct R as (R & _). change (IFinish op :: t2) with ([IFinish op] ++ t2) in R. rewrite app_assoc in R. destruct (irun_split _ _ _ _ _ _ _ R) as (y & R1).
  destruct (irun_last _ _ _ _ _ _ _ R1) as (z & _ & S). inversion S as [| | |k s op1 C|]; subst. pose proof (right_octets g d A op [] C Ri) as X. cbn [op_inst ri_rsp ri_text] in X. rewrite !app_nil_r in X. exact X.
Qed.
End Run.
(** Under HF's rule a response given at once, not in chunks, is there in
    steps, with the frame its fields say. *)
Theorem right_steps hd g c d t k s i r h vs cl b' : R_reply g = sstd d -> SRun hd g c d t (mkIst (k, s) Idle) -> let x := mkRinst i (len (s_pre s)) (with_body r (concat vs)) (h ++ concat vs) (len (s_out s)) in
  HStep hd g c d (k, s) (HX (XsAnswer i [x] cl)) b' -> (forall a, nth_error (s_log s) i = Some a -> kind_of (amethod a) r <> KChunks) -> exists a f, nth_error (s_log s) i = Some a /\ FrameAgrees (amethod a) r f /\
  let op := mkOpening i (len (s_pre s)) (len (s_out s)) (At a) (sview s) (with_body r []) h f cl [] in
  SRun hd g c d (t ++ IStart op :: map (IAppend (op_key op)) vs ++ [IFinish (grown op (concat vs))]) (mkIst b' Idle).
Proof.
  intros A (R & F) x S N. pose proof S as S0. destruct S0 as (_ & (((_ & Nu & _) & _ & a & Na & An) & _)). cbn [fst snd] in Nu, Na, An.
  assert (Na' : nth_error (s_log s) i = Some a) by (rewrite Nu; exact Na).
  destruct (label_fits g d A (mkOpening i (len (s_pre s)) (len (s_out s)) (At a) (sview s) (with_body r []) h FNone cl []) (concat vs)) as (f & Ag & Fi).
  - unfold Allowed, op_inst, op_text. cbn. rewrite app_nil_r. exact An.
  - exact (N a Na').
  - cbn in Fi. destruct (answer_in_steps hd g c d t k s i r h f vs cl b' R S Fi) as (a' & Na2 & R'). assert (a' = a) by congruence. subst a'. exists a, f. split; [exact Na'|]. split; [exact Ag|]. cbn zeta in *. split; [exact R'|].
    rewrite flat_map_app. apply Forall_app. split; [exact F|]. cbn [flat_map starts app]. constructor; [exact Ag|]. rewrite flat_map_app. replace (flat_map starts (map _ vs)) with (@nil opening) by (clear; induction vs; [reflexivity|assumption]). constructor.
Qed.

(** ** Generated, written, seen (HFX133) *)
Definition Written_out (t : list iev) (op : opening) : Prop := In (IFinish op) t /\ op_at op + len (op_text op) <= len (outs ToClient (wire t)).
(** [op] as it was begun: the client can tell from what it has where the
    response ends. *)
Definition Seen_end (t : list iev) (op : opening) : Prop := match frame_len (op_frame op) with
  | Some n => op_at op + len (op_head op) + n <= len (ins ToClient (wire t))
  | None => In (XcEnd EFin) (wire t) end.
Section Seen.
Variables (hd : hrule) (g : rules) (c : ccfg) (d : scfg).
Local Abbreviation run := (IRun hd g c d).
Lemma ins_outs t x : run t x -> Begins (ins ToClient (wire t)) (outs ToClient (wire t)).
Proof.
  intros R. pose proof (proj1 (grown_sides _ _ _ _ _ _ R ToClient)) as I. cbn in I. rewrite <- I, <- (proj2 (grow_written _ _ _ _ _ _ R)). destruct (left_some _ _ _ _ _ _ R) as (u & L). destruct (grow_back _ _ _ _ _ _ u R L) as (t' & R' & _).
  pose proof (proj2 (reply_both _ _ _ _ _ (hrun_strip _ _ _ _ _ _ R'))) as B. destruct x as [[k s] [|op|op]]; unfold filled, fill in B; cbn [i_two i_gen fst snd] in *; try destruct (op_place op); exact B.
Qed.
(** With a length: all its octets are written, and it was not given up.
    It is finished, or only the event for that is missing. *)
Theorem seen_length t x op n : run t x -> In (IStart op) t -> frame_len (op_frame op) = Some n -> Seen_end t op -> op_at op + len (op_head op) + n <= len (outs ToClient (wire t)) /\
  exists w, len w = n /\ (i_gen x = Open (grown op w) \/ In (IFinish (grown op w)) t /\ Written_out t (grown op w)).
Proof.
  intros R I F S. unfold Seen_end in S. rewrite F in S. pose proof (begins_le _ _ (ins_outs _ _ R)) as L. assert (O : op_at op + len (op_head op) + n <= len (outs ToClient (wire t))) by lia. split; [exact O|].
  pose proof (begins_le _ _ (written_generated _ _ _ _ _ _ R)) as W. pose proof R as R0. apply in_split in I as (t1 & t2 & E). assert (B0 : op_body op = []).
  { rewrite E in R0. change (IStart op :: t2) with ([IStart op] ++ t2) in R0. rewrite app_assoc in R0. destruct (irun_split _ _ _ _ _ _ _ R0) as (y & R1). destruct (irun_last _ _ _ _ _ _ _ R1) as (z & _ & St). inversion St; subst. now apply bg_body with s. }
  assert (I : In (IStart op) t) by (rewrite E; apply in_or_app; right; now left).
  destruct (fate _ _ _ _ _ _ _ R I) as (w & [G|[(G & _)|J]]); exists w.
  - pose proof (under_text _ _ _ _ _ _ (grown op w) R ltac:(now rewrite G)) as U. unfold op_text in U. cbn in U. rewrite B0 in U. rewrite length_app in U. cbn in U. destruct (left_some _ _ _ _ _ _ R) as (u & C). rewrite G in C. destruct C as (Ft & _). cbn in Ft. rewrite B0 in Ft. cbn in Ft.
    split; [|now left]. destruct (op_frame op); cbn in F, Ft; try discriminate F; injection F as <-; [apply app_eq_nil in Ft as (-> & _); reflexivity|rewrite length_app in Ft; lia].
  - exfalso. pose proof (under_text _ _ _ _ _ _ (grown op w) R ltac:(now rewrite G)) as U. unfold op_text in U. cbn in U. rewrite length_app in U. pose proof (stopped_short _ _ _ _ _ _ _ R G) as Sh. cbn in Sh. destruct (op_frame op); cbn in F, Sh; try discriminate F; [exact Sh|]. injection F as <-. lia.
  - apply in_split in J as (l1 & l2 & J). assert (Ft : Fits (op_frame op) (op_cl op) w). { rewrite J in R. pose proof (ends_fit _ _ _ _ _ _ _ _ _ R eq_refl) as X. cbn in X. now rewrite B0 in X. }
    assert (Lw : len w = n) by (destruct (op_frame op); cbn in F, Ft; try discriminate F; injection F as <-; [now rewrite Ft|exact Ft]). split; [exact Lw|]. right. assert (J' : In (IFinish (grown op w)) t) by (rewrite J; apply in_or_app; right; now left).
    split; [exact J'|]. split; [exact J'|]. unfold op_text. cbn. rewrite B0, length_app. cbn. lia.
Qed.
(** The end that the client sees is one the server made, and by then all
    that was written is there. *)
Lemma end_seen t x : run t x -> (In (XcEnd EFin) (wire t) -> c_end (fst (i_two x)) = EFin) /\ (c_end (fst (i_two x)) = EFin -> WriteEnded (snd (i_two x)) /\ c_all (fst (i_two x)) = s_out (snd (i_two x))).
Proof.
  induction 1 as [|t x e x' R (A & B) S]; [split; [intros []|discriminate]|]. rewrite wire_app.
  assert (Same : wire [e] = [] -> c_end (fst (i_two x')) = c_end (fst (i_two x)) -> (WriteEnded (snd (i_two x)) -> WriteEnded (snd (i_two x'))) -> c_all (fst (i_two x')) = c_all (fst (i_two x)) -> s_out (snd (i_two x')) = s_out (snd (i_two x)) ->
    (In (XcEnd EFin) (wire t ++ wire [e]) -> c_end (fst (i_two x')) = EFin) /\ (c_end (fst (i_two x')) = EFin -> WriteEnded (snd (i_two x')) /\ c_all (fst (i_two x')) = s_out (snd (i_two x')))).
  { intros -> -> W -> ->. rewrite app_nil_r. split; [exact A|]. intros E. destruct (B E). auto. }
  destruct S as [b x e b' G S|k s op u Bg _|k s op v u _|k s op _|b op _]; [|apply Same; try reflexivity|apply Same; try reflexivity; auto|apply Same; try reflexivity; unfold fill; destruct (op_place op); try reflexivity; auto|apply Same; try reflexivity; auto].
  2:{ unfold WriteEnded. cbn. rewrite (bg_write _ _ Bg). intros [W|W]; discriminate W. }
  destruct b as [k s]. cbn [i_two fst snd] in *. pose proof (shut_step _ _ _ _ _ _ _ _ R (IS_ev _ _ _ _ _ _ _ _ G S)) as Sh. cbn [i_two fst snd] in Sh.
  assert (Sw : WriteEnded s -> WriteEnded (snd b') /\ s_out (snd b') = s_out s).
  { intros W. destruct (Sh W) as (W' & O & _). split; [exact W'|]. destruct (step_text _ _ _ _ _ _ _ S) as (E & _). cbn [snd] in E. rewrite E. change (strip [e]) with (wire [IEv e]). rewrite O. apply app_nil_r. }
  destruct e as [e|x0 cl f|i h a]; [| |destruct S as (-> & _); cbn; rewrite app_nil_r; auto].
  - destruct S as (_ & S). pose proof (gstep_facts _ _ _ _ _ _ S) as (Eb & _). subst b'. change (wire [IEv (HX e)]) with [e].
    destruct (match e with XcEnd _ | XcArrive _ => true | _ => false end) eqn:Q.
    + destruct e as [y|e| | | | | | | | | | | | | | | | | | |]; try discriminate Q; unfold GStep in S; cbn [ruled] in S; destruct S as ((C & _ & Fi) & _); cbn in C, Fi, Sw |- *.
      * destruct C as (C & _). split; [intros [I|[I|[]]]%in_app_or; [rewrite (A I) in C; discriminate C|discriminate I]|]. intros E. congruence.
      * destruct C as (C & _). split; [intros [I|[I|[]]]%in_app_or; [rewrite (A I) in C; discriminate C|injection I as ->; reflexivity]|]. intros ->. apply (Fi C eq_refl).
    + assert (K : c_end (fst (xapply e (k, s))) = c_end k /\ c_all (fst (xapply e (k, s))) = c_all k) by (destruct e; try discriminate Q; split; reflexivity). destruct K as (-> & ->). split; [intros [I|[I|[]]]%in_app_or; [auto|subst e; discriminate Q]|].
      intros E. destruct (B E) as (W & O). destruct (Sw W) as (W' & O'). split; [exact W'|congruence].
  - destruct S as (S & _). pose proof (gstep_facts _ _ _ _ _ _ S) as (-> & _). cbn. split; [intros [I|[I|[]]]%in_app_or; [auto|discriminate I]|]. intros E. destruct (B E) as (W & O). destruct (Sw W) as (W' & O'). cbn in W', O'. split; [exact W'|congruence].
Qed.
Theorem seen_close t x op : run t x -> In (IStart op) t -> op_frame op = FClose -> Seen_end t op -> WriteEnded (snd (i_two x)) /\ ins ToClient (wire t) = outs ToClient (wire t) /\
  exists w, (i_gen x = Stopped (grown op w) /\ In (IAbort (grown op w)) t) \/ In (IFinish (grown op w)) t.
Proof.
  intros R I F S. unfold Seen_end in S. rewrite F in S. destruct (end_seen _ _ R) as (A & B). destruct (B (A S)) as (W & O). split; [exact W|]. split.
  - rewrite <- (proj1 (grown_sides _ _ _ _ _ _ R ToClient)), <- (proj2 (grow_written _ _ _ _ _ _ R)). exact O.
  - destruct (fate _ _ _ _ _ _ _ R I) as (w & [G|H]); exists w; [|exact H]. exfalso. pose proof (open_write _ _ _ _ _ _ _ R G) as X. unfold WriteEnded in W. rewrite X in W. destruct (op_cl _), W; discriminate.
Qed.
(** So when the server has just finished one that ends with the
    connection, the client cannot have seen that yet. *)
Theorem finish_unseen t x op : run (t ++ [IFinish op]) x -> op_frame op = FClose -> ~ Seen_end (t ++ [IFinish op]) op.
Proof.
  intros R F S. unfold Seen_end in S. rewrite F in S. destruct (end_seen _ _ R) as (A & B). destruct (B (A S)) as (W & _). destruct (irun_last _ _ _ _ _ _ _ R) as (y & R0 & St). inversion St as [| | |k s op1 C|]; subst.
  pose proof (open_write _ _ _ _ _ _ _ R0 eq_refl) as O. unfold WriteEnded in W. assert (E : s_write (snd (i_two (mkIst (k, fill op [] s) Idle))) = s_write s) by (unfold fill; cbn; destruct (op_place op); reflexivity). rewrite E in W. cbn in O. rewrite O in W. destruct (op_cl op), W; discriminate.
Qed.
(** None of them is taken back. *)
Theorem three_kept t t' x op i : run (t ++ t') x -> (Grown_final t i -> Grown_final (t ++ t') i) /\ (Written_out t op -> Written_out (t ++ t') op) /\ (Seen_end t op -> Seen_end (t ++ t') op).
Proof.
  intros _. split; [|split].
  - intros (o & I). exists o. rewrite flat_map_app. apply in_or_app. now left.
  - intros (I & L). split; [apply in_or_app; now left|]. rewrite wire_app. unfold outs in *. rewrite flat_map_app, length_app. lia.
  - unfold Seen_end. rewrite wire_app. destruct (frame_len _); [unfold ins; rewrite flat_map_app, length_app; unfold ins; lia|intros I; apply in_or_app; now left].
Qed.
End Seen.
