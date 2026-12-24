(** * HF-III-B, both ends while the octets are on their way (HF109, HF110)

    [flow_request], [flow_response]: in an exchange ([HFDuplex.Trip]),
    whatever part has arrived and in whatever pieces it was given on, what
    the application of either side was given is the beginning of the
    content that the other side sent, of that very message.  It holds as
    well when the connection breaks afterwards.

    [flow_bound], [flow_all]: a recipient is never given data that the
    sender has not written, and may be given all that was written.
    [sent_in_trip]: what a sender has written so far is the beginning of a
    complete response, so that an exchange cut there is a [Trip] too. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response H1Ser RSer Server Proxy
  HFExchange HFClient HFTurn HFReceive HFOctets HFDecode HFServerRead HFClientRead HFAssoc HFDuplex HFGiven HFSend.
Import ListNotations.

(** ** What was written, and what was given *)
Lemma chunks_most u d e : Chunks u d -> Decodes u e -> Starts e d.
Proof.
  intros H K. revert e K. induction H as [|hs ext d u f H X L P _ IH]; intros e K.
  - inversion K as [|? ? ? ? ? ? E|? ? ? ? ? ? ? E]; subst; [exists []; reflexivity|discriminate E|discriminate E].
  - assert (E : line false true ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u) = LOk (hs ++ ext) (d ++ CR :: LF :: u)).
    { pose proof (strict_line hs ext (d ++ CR :: LF :: u) H X) as E. unfold line in *.
      destruct (next_line false ((hs ++ ext) ++ CR :: LF :: d ++ CR :: LF :: u)) as [c y| |]; [|discriminate|discriminate]. injection E as -> ->. f_equal.
      apply map_sub_id, Forall_app. split; [exact (alpha_ok_sound _ _ _ crf_chunk_size H)|exact (alpha_ok_sound _ _ _ crf_chunk_ext X)]. }
    inversion K as [|? x1 hs' ext' ? z E' H' X' P' Ex L'|? x1 hs' ext' d' x2 e' E' H' X' P' L' Ex K']; subst; [exists (d ++ f); reflexivity| |];
      rewrite E in E'; injection E' as E1 E2; destruct (size_one _ _ _ _ (or_introl H) X (or_introl H') X' E1) as [<- _].
    + destruct (app_le_prefix e d _ _ (eq_sym E2) ltac:(lia)) as (t & ->). exists (t ++ f). symmetry. apply app_assoc.
    + destruct (app_same_len d d' _ _ E2 ltac:(lia)) as [<- E3]. injection E3 as <-. destruct (IH _ K') as (t & ->). exists t. apply app_assoc.
Qed.
Lemma starts_whole (x v w : bytes) d : Starts d v -> x = v ++ w -> Starts d x.
Proof. intros (z & ->) ->. exists (z ++ w). symmetry. apply app_assoc. Qed.
Lemma puts_most k fs fs' u d v w e : Puts k fs u d -> u = v ++ w -> Gives k fs' v e -> Starts e d.
Proof.
  intros H E G. apply (gives_more _ _ _ _ w) in G. rewrite <- E in G. destruct H as [k fs|fs u d H|fs d n A L|fs d].
  - destruct k; cbn in G; try (subst e; exists []; reflexivity); [exact (chunks_most _ _ _ CK_none G)|exact (proj1 G)|exact G].
  - exact (chunks_most _ _ _ H G).
  - exact (proj1 G).
  - exact G.
Qed.

(** Of what the sender wrote, [v] has arrived: what may be given is data
    that was written. *)
Theorem flow_bound m h w d v v' h' e : RspSent m h w d -> w = v ++ v' -> RspPart m v h' e -> Starts e d.
Proof.
  destruct h as [[[minor st] rs] fs], h' as [[[minor' st'] rs'] fs']. intros (hd & u & -> & N & H & _ & P) E G. apply (rsp_part_more _ _ _ _ v') in G. rewrite <- E in G.
  destruct G as (x1 & H' & _ & G). destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ (RHead_mono rstrict rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (H u)) H') as (E1 & <- & _ & S & <-).
  injection E1 as <-. assert (K : rsp_kind m st fs' = rsp_kind m st fs) by (unfold rsp_kind; rewrite (coded_kind_sim _ _ _ _ S); reflexivity). rewrite K in G.
  exact (puts_most _ _ _ _ _ _ _ _ P (eq_sym (app_nil_r u)) G).
Qed.
Theorem flow_all m h w d g : RspSent m h w d -> concat g = d -> Forall (fun e => e <> []) g -> RspCourse m h w g.
Proof.
  intros H E N. apply course_free; [intros x d0 e; apply rsp_part_less| |exact N]. rewrite E. exact (rsp_sent_gives _ _ _ _ H).
Qed.
Theorem flow_request_bound h w d v v' h' e : ReqSent h w d -> w = v ++ v' -> ReqPart v h' e -> Starts e d.
Proof.
  destruct h as [[[m t] minor] fs], h' as [[[m' t'] minor'] fs']. intros (hd & u & f & -> & N & H & _ & _ & _ & _ & P) E G. apply (req_part_more _ _ _ v') in G. rewrite <- E in G.
  destruct G as (x1 & f' & H' & _ & _ & _ & _ & G). destruct (head_one _ _ _ _ _ _ _ _ (head_strict_lenient _ _ _ _ (H u)) H') as (E1 & S & <-).
  injection E1 as <- <- <-. assert (K : req_kind m fs' = req_kind m fs) by (unfold req_kind; rewrite (coded_kind_sim _ _ _ _ S); reflexivity). rewrite K in G.
  exact (puts_most _ _ _ _ _ _ _ _ P (eq_sym (app_nil_r u)) G).
Qed.
Theorem flow_request_all h w d g : ReqSent h w d -> concat g = d -> Forall (fun e => e <> []) g -> ReqCourse h w g.
Proof.
  intros H E N. apply course_free; [intros x d0 e; apply req_part_less| |exact N]. rewrite E. exact (req_sent_gives _ _ _ H).
Qed.

(** ** In an exchange *)
Theorem flow_request lim lv ro q u y es xq got ws w d sn z ec xs seen left m t minor fs g :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> ReqPart xq (m, t, minor, fs) g ->
  req_method q = m /\ req_target q = t /\ req_version q = (1, minor) /\ fs_sim fs (req_fields q) /\ Starts g (req_body q).
Proof.
  intros T G. destruct (t_sent _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (c & U). destruct (t_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (b & E).
  pose proof (proj2 (octets_strict lenient_req _ _ _ U) y) as R. cbv beta in R. rewrite E in R. exact (req_part_final _ _ _ _ _ _ _ _ _ _ G R).
Qed.
Corollary flow_request_course lim lv ro q u y es xq got ws w d sn z ec xs seen left h x x' g :
  Trip lim lv ro q u y es xq got ws w d sn z ec xs seen left -> xq = x ++ x' -> ReqCourse h x g -> Starts (concat g) (req_body q).
Proof.
  intros T E C. destruct (course_given _ (fun x d y => req_part_more x h d y) x g C) as [->|G]; [exists (req_body q); reflexivity|]. destruct h as [[[m t] minor] fs].
  apply (req_part_more _ _ _ x') in G. rewrite <- E in G. apply (flow_request _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T G).
Qed.

(** What is still to be read stands at the first response not yet read. *)
Lemma answers_rest ro e k q ws w d c z xs b seen os x : Wrote (req_method q) (offers_upgrade q) ws w d c -> w ++ z = xs ++ b -> (d = true -> z = []) ->
  Answers ro e k [q] xs seen (q :: os, CNext x) ->
  exists ws' w', Wrote (req_method q) (offers_upgrade q) ws' w' d c /\ ws' = skipn (length seen) ws /\ w' ++ z = x ++ b.
Proof.
  intros W. revert z xs b seen. induction W as [r u c U I0 J|r u C|r u k0 ws w d c U I0 NC W IH]; intros z xs b seen E D A.
  - inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F _|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C T]; subst.
    + exists [r], u. split; [exact (W_final _ _ _ _ _ U I0 J)|]. auto.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & _). rewrite <- (is_final_sim q _ _ V), (final_interim q r I0 J) in F. discriminate F.
    + destruct (no_owner _ _ _ _ _ _ A') as [_ X]. discriminate X.
  - inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F _|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst.
    + exists [r], u. split; [exact (W_close _ _ _ _ C)|]. auto.
    + exfalso. inversion R as [? ? ? R'| | | | |]; subst. apply rsp_part_whole in R'. apply (rsp_part_more _ _ _ _ b) in R'. rewrite <- E, (D eq_refl), app_nil_r in R'.
      destruct R' as (y1 & H1 & _). pose proof (byclose_final _ _ _ C) as [I1 N1]. destruct (byclose_mono _ _ _ C) as (minor & st & rs & fs & h & H2 & _ & _ & Er & _).
      destruct (rhead_one _ _ _ _ _ _ _ _ _ _ _ H1 H2) as (_ & Es & _). rewrite Er in I1, N1. cbn [rsp_status] in I1, N1. rewrite <- Es in I1, N1.
      rewrite (final_interim q r' I1 (fun X => match N1 X with end)) in F. discriminate F.
    + destruct (no_owner _ _ _ _ _ _ A') as [_ X]. discriminate X.
  - rewrite <- app_assoc in E.
    inversion A as [? ? ?|? ? ? ? r' x1 c' l n' R F _ A'|? ? ? ? r' x1 c' R F _|? ? ? ? r' x1 l n' R F A'|? ? ? ? r' x1 c' n' R F C' T]; subst.
    + exists (r :: ws), (u ++ w). split; [exact (W_interim _ _ _ _ _ _ _ _ _ U I0 NC W)|]. split; [reflexivity|]. rewrite <- app_assoc. exact E.
    + destruct (front_read _ _ _ _ _ _ _ _ _ _ _ _ U E R) as (V & Z & v & Ev). destruct (IH _ _ _ _ Z D A') as (ws' & w' & G1 & G2 & G3). exists ws', w'. auto.
    + destruct (no_owner _ _ _ _ _ _ A') as [_ X]. discriminate X.
Qed.

(** What the client gives on of a response that it has not read to its
    end belongs to the next response that the server wrote. *)
Theorem flow_response lim lv ro q u y es xq q' ws w d sn z ec xs seen os x minor st rs fs g :
  Trip lim lv ro q u y es xq (Some q') ws w d sn z ec xs seen (q :: os, CNext x) ->
  RspPart (req_method q) x (minor, st, rs, fs) g ->
  exists r, nth_error ws (length seen) = Some r /\ rsp_version r = (1, minor) /\ rsp_status r = st /\ rsp_reason r = rs /\ fs_sim fs (rsp_fields r) /\ Starts g (rsp_body r).
Proof.
  intros T G. destruct (trip_served _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (S & r0 & c0 & k & _ & _ & W & Hn).
  assert (O : d = true -> z = []) by (intros ->; apply (t_over _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T); right; rewrite (wrote_close _ _ _ _ _ W) in Hn; exact Hn).
  destruct (t_down _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T) as (b & E). rewrite <- (offers_sim _ _ S), <- (proj1 S) in W.
  destruct (answers_rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ W E O (t_reads _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T)) as (ws' & w' & W' & Ew & Ex).
  assert (K : exists r, nth_error ws' 0 = Some r /\ exists eof x' c', Resp rlenient eof (req_method q) (x ++ b) r x' c').
  { rewrite <- Ex. destruct W' as [r1 v c1 U _ _|r1 v C|r1 v c1 ws1 w1 d1 c2 U _ _ _]; exists r1; (split; [reflexivity|]).
    - exists false, z, c1. exact (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U false) z).
    - rewrite (O eq_refl), app_nil_r. exists true, [], CClose. apply rsp_octets_or_close. right. split; [exact (byclose_mono _ _ _ C)|auto].
    - rewrite <- app_assoc. exists false, (w1 ++ z), c1. exact (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U false) (w1 ++ z)). }
  destruct K as (r1 & N & eof & x' & c' & R). exists r1. split; [rewrite Ew, nth_error_skipn, Nat.add_0_r in N; exact N|]. exact (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ G R).
Qed.

(** ** A sender on its way, as part of an exchange *)
Theorem sent_in_trip m up minor st rs fs w d : RspSent m (minor, st, rs, fs) w d -> interim st = false -> (st = 101 -> up = true) ->
  exists w' r e c, Wrote m up [r] (w ++ w') e c /\ rsp_status r = st /\ Starts d (rsp_body r).
Proof.
  intros H I J. destruct (rsp_sent_can_end _ _ _ _ H) as (w' & r & K & S). pose proof (rsp_part_more _ _ _ _ w' (rsp_sent_gives _ _ _ _ H)) as G. exists w', r.
  assert (Es : rsp_status r = st).
  { destruct K as [(c & U)|C].
    - pose proof (proj2 (rsp_octets_mono _ rlenient _ _ _ _ (rprofile_le_lenient _) U false) []) as R. cbv beta in R. apply (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ G R).
    - apply byclose_mono in C. assert (R : Resp rlenient true m ((w ++ w') ++ []) r [] CClose) by (rewrite app_nil_r; apply rsp_octets_or_close; auto).
      apply (rsp_part_final _ _ _ _ _ _ _ _ _ _ _ _ G R). }
  destruct K as [(c & U)|C].
  - exists false, c. split; [apply W_final; [exact U|rewrite Es; exact I|rewrite Es; exact J]|auto].
  - exists true, CClose. split; [apply W_close; exact C|auto].
Qed.
