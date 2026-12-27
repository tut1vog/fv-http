(** * IV605 to IV607, IV621 to IV626: from nginx's response to the client's reading

    One run for all four: the client's requests, HAProxy, nginx, and the
    responses back ([HapToNgx.Hops], [HapRespOut.zrun], [NgxRespGen.nrun]).

    - [relayed_octets] (IV621 to IV623): at the place of the response that
      HAProxy wrote for request [j] stand the octets [hap_text] of the
      response that nginx made while its object held message [m], and [m] is
      the message that was forwarded for [j].  The method is the same at
      all three: the client's, HAProxy's, nginx's;
    - [relayed_read] (IV605 to IV607, IV624): so a client that follows RFC
      9112 and reads there for the method of its request [j] gets nginx's
      code, its content, and its fields without Connection, in order, with
      names in lower case, and stops where the next response begins;
    - [cl_places] (IV625, IV626): the smallest model of a client: it reads
      one response for each of its requests, in order, from the octets it
      received, each time with [Response.spec_resp].  [client_places]: if
      the first [c] responses are relayed ones and have arrived, it finds
      the places at which HAProxy wrote them.  So [HapRespObs.sr_took] need
      not be assumed for such a client ([took_ok]); what stays of IV-O398 is
      that the real client reads as RFC 9112 says.

    Which response is made for a request, and with what content, is nginx's
    choice; that it is the right content for the target is not stated.  Two
    different statements: that the messages agree is [NgxServed.history_ngx]
    (it never looks at content), that the content is kept is here, and rests
    on [hap_text] writing the content that was read (IV-O399b).

    Not a whole client (IV-F155): [cl_places] parses one response for each
    method, one behind the other.  [spec_resp] also says whether the
    connection goes on after a response; [cl_places] does not look at it.
    So it says where the responses are, not that a client which obeys
    "close" would read them all.
    No axiom. *)
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer SpRun HSExec.
From FvHttp Require Import RHccI RHop2.
From FvHttp Require HapResp.
From HapFV Require HapInc HapDemux HapDemuxSem HapOct.
From FvHapBridge Require Import HapHtx.
From FvHapBridge Require HeadSpec HapNext HapEmit HapBack.
From IVHF Require NgxHF.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVLife Require ConnSafe HapForward HapMany HapSafe HapOutput.
From IVLife Require Import NgxLife NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoSafe HapToNgx.
From IVLife Require Import HapOrigin HapFwdRec HapFwdObs HapFwdC HapReads NgxReads ReqProj HapReqC HapRelay HapRespSrc HapRespObs HapRespHop4.
From IVLife Require Import HapLength RespText NgxRespGen NgxRespText NgxServed HapRespOut.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** nginx's responses are in the domain of the writer *)
Lemma value_out m r : nresp_ok r -> Out_ok (value_of m r).
Proof.
  intros [Co (N4 & N3) Wh Pr Mi Po Le]. split; cbn [value_of rp_vsn rp_code rp_trail rp_fields rp_body]; [reflexivity|auto|reflexivity|].
  exists (nr_pre r), n_length, (length (nr_body r)), (nr_mid r ++ nr_post r). split; [reflexivity|]. split; [reflexivity|]. split; [vm_compute; reflexivity|]. split; [exact Pr|]. split; [rewrite forallb_app, Mi, Po; reflexivity|].
  unfold ngx_body. destruct (bytes_eqb m s_HEAD); auto.
Qed.
Lemma value_fits m r : nresp_ok r -> Fits_m m (value_of m r).
Proof.
  intros [Co (N4 & N3) Wh Pr Mi Po Le]. unfold Fits_m. cbn [value_of rp_code rp_body rp_fields]. rewrite (no_body_head m _ (proj1 Co) N4 N3). unfold ngx_body. destruct (bytes_eqb m s_HEAD); [reflexivity|].
  exists (dec (length (nr_body r))). split.
  - unfold kept_fields. rewrite !field_values_app, (plain_values _ _ ltac:(left; reflexivity) Pr), (plain_values _ _ ltac:(left; reflexivity) Mi), (plain_values _ _ ltac:(left; reflexivity) Po). reflexivity.
  - unfold cl_ok. change (field_values s_content_length [(s_content_length, dec (length (nr_body r)))]) with [dec (length (nr_body r))]. destruct (dec_ok (length (nr_body r))) as (M & Va). rewrite Va, Nat.eqb_refl. apply matchb_spec in M. rewrite M. reflexivity.
Qed.

(** ** A client that reads in order (IV626) *)
Section CLIENT.
Variables (rp : RProfile) (eof : bool) (w : bytes).
(** One response for each method, from [pos] on: the places. *)
Fixpoint cl_places (ms : list bytes) (pos : nat) : list (nat * nat) :=
  match ms with
  | [] => []
  | m :: ms' => match spec_resp rp eof m (skipn pos w) with RAccept _ rest _ => let q := length w - length rest in (pos, q) :: cl_places ms' q | _ => [] end
  end.
Lemma cl_places_run ps : forall ms a, length ms = length ps -> HapRelay.Run a ps (snd (last ps (a, a))) ->
  (forall i m p, nth_error ms i = Some m -> nth_error ps i = Some p -> snd p <= length w /\ exists v c, spec_resp rp eof m (skipn (fst p) w) = RAccept v (skipn (snd p) w) c) -> cl_places ms a = ps.
Proof.
  induction ps as [|(b, d) ps IH]; intros [|m ms] a L R S; try discriminate L; [reflexivity|]. destruct R as (-> & Lt & R). destruct (S 0 m (a, d) eq_refl eq_refl) as (Ld & v & c & E). cbn [fst snd] in *. cbn [cl_places]. rewrite E, length_skipn.
  replace (length w - (length w - d)) with d by lia. f_equal. apply IH; [injection L as L; exact L| |intros i m' p Em Ep; exact (S (Datatypes.S i) m' p Em Ep)].
  destruct ps as [|p ps]; [reflexivity|]. replace (last (p :: ps) (d, d)) with (last ((a, d) :: p :: ps) (a, a)); [exact R|]. clear. cbn [last]. revert p. induction ps as [|p' ps IH]; intros p; [reflexivity|exact (IH p')].
Qed.
End CLIENT.
Lemma run_firstn l : forall a z c, HapRelay.Run a l z -> HapRelay.Run a (firstn c l) (snd (last (firstn c l) (a, a))).
Proof.
  induction l as [|(x, y) l IH]; intros a z [|c] R; try reflexivity. destruct R as (-> & Lt & R). cbn [firstn]. pose proof (IH _ _ c R) as Q. cbn [HapRelay.Run]. split; [reflexivity|]. split; [exact Lt|].
  destruct (firstn c l) as [|p ps]; [reflexivity|]. replace (last ((a, y) :: p :: ps) (a, a)) with (last (p :: ps) (y, y)); [exact Q|]. clear. cbn [last]. revert p. induction ps as [|p' ps IH]; intros p; [reflexivity|exact (IH p')].
Qed.
Lemma cut_place z p : fst p <= snd p -> snd p <= length z -> skipn (fst p) z = HapRespOut.at_place z p ++ skipn (snd p) z.
Proof.
  intros L _. unfold HapRespOut.at_place. rewrite <- (firstn_skipn (snd p - fst p) (skipn (fst p) z)) at 1. f_equal. rewrite skipn_skipn. f_equal. lia.
Qed.

Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops K).
Hypothesis H : Hops K Kq C kf cap IR BR V Call Disp PCall KR qs us B t.
Variables (y : yst) (z : bytes) (n : nst) (ds : list request).
Hypotheses (Rz : zrun code K (t_front K t) y z) (Ey : y_x y = t_mid K t).
Hypotheses (Hd : NgxReads.Holds K t ds) (Rn : nrun ngx (length ds) (answers_of ds) n) (Wi : Wire n y).
Lemma ry : yrun code K (t_front K t) y. Proof. exact (z_run _ _ _ _ _ Rz). Qed.
Lemma sv : Served y (made n). Proof. exact (served_made K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds Ey Hd Rn Wi). Qed.

(** The reason that HAProxy read is the one nginx wrote. *)
Lemma said_made m sid d r why : nth_error (n_gen n) m = Some (sid, ngx_text (req_method d) r) -> nresp_ok r -> Said y m why -> why = nr_why r.
Proof.
  intros E Ok (x & v & c & rest & Ex & Pr). destruct (so_each _ _ (read_places code K _ eq_refl y _ ry (sd_arrives _ _ sv)) m x Ex) as (u & p & Eu & _ & A & _).
  rewrite made_texts, (map_nth_error snd _ _ E) in Eu. injection Eu as <-. rewrite A in Pr. unfold place in Pr. cbn [fst] in Pr. destruct (ar_in _ _ (sd_arrives _ _ sv)) as (k & Ek). rewrite made_texts in Ek.
  pose proof (prun_app _ _ _ _ _ _ k Pr) as Q. set (a := xlen m (map snd (made n))) in *.
  assert (La : a <= length (y_in y)). { destruct (Nat.le_gt_cases a (length (y_in y))) as [L|L]; [exact L|]. rewrite skipn_all2 in Pr by lia. discriminate Pr. }
  replace (skipn a (y_in y) ++ k) with (skipn a (y_in y ++ k)) in Q by (rewrite skipn_app; replace (a - length (y_in y)) with 0 by lia; reflexivity). rewrite <- Ek in Q. unfold a in Q. rewrite made_texts in Q.
  assert (Sk : exists l, skipn (xlen m (map snd (n_gen n))) (concat (map snd (n_gen n))) = ngx_text (req_method d) r ++ l).
  { apply (map_nth_error snd) in E. cbn [snd] in E. destruct (nth_error_split _ _ E) as (l1 & l2 & -> & <-). unfold xlen. rewrite HapToNgx.xs_concat, firstn_app, Nat.sub_diag, firstn_all, app_nil_r, concat_app, skipn_app, skipn_all, Nat.sub_diag. eexists. reflexivity. }
  destruct Sk as (l & Sk). rewrite Sk in Q. unfold ngx_text, resp_text in Q. repeat (cbn [app CRLF_b] in Q; repeat rewrite <- app_assoc in Q). rewrite prun_line in Q; [congruence|pose proof (no_code _ Ok); lia|exact (no_why _ Ok)].
Qed.

(** *** IV621 to IV623 *)
Theorem relayed_octets j m : Relayed y j m -> exists xw q d sid r ka, nth_error (y_wr y) j = Some xw /\ nth_error qs j = Some q /\ nth_error ds m = Some d /\ In ((0, j), m) (fwds 0 (y_x y)) /\
  req_method d = req_method q /\ bytes_eqb (req_method q) s_CONNECT = false /\ nresp_ok r /\ nth_error (n_gen n) m = Some (sid, ngx_text (req_method q) r) /\ nth_error (n_acc n) m = Some sid /\
  snd (wr_at xw) <= length z /\ HapRespOut.at_place z (wr_at xw) = hap_text ka (nr_why r) (value_of (req_method q) r).
Proof.
  intros Rl. destruct (relayed_made K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H y n ds ry Ey Hd Rn Wi j m Rl) as (_ & F & xw & sid & d & r & Ew & Ef & Eg & Ea & Ed & Ok).
  destruct (z_at _ _ _ _ _ _ _ _ _ Rz Ew Ef) as (Lz & _ & ka & why & Sd & At). pose proof (said_made m sid d r why Eg Ok Sd) as ->.
  destruct (holds_values K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds Hd m d Ed) as (j' & x & q & a & En & Co & _). destruct En as [Ex Wh Eq _ So].
  pose proof F as F'. unfold fwds in F'. rewrite Ey in F'. apply entries_in in F' as (_ & Wh'). rewrite Wh in Wh'. injection Wh' as ->.
  assert (M : req_method d = req_method q) by (rewrite (NgxHF.co_method _ _ Co), (HapForward.fc_method _ _ (HapFwdC.source_corr K Kok Kq C OK QOK HR cap Hcap _ _ _ So)); reflexivity).
  destruct (log_method K Kok Kq C kf cap OK QOK IO HR Hcap IR BR on V Call Disp PCall KR IRm BRm BRi CS qs us B t H ds m d x Hd Ed Ex) as (_ & Nc). rewrite M in *. exists xw, q, d, sid, r, ka. repeat (split; [assumption|]). exact At.
Qed.

Lemma wr_span i xw : nth_error (y_wr y) i = Some xw -> fst (wr_at xw) <= snd (wr_at xw).
Proof.
  intros E. pose proof (pl_out _ (places_ok code K _ y ry)) as Pl. apply (map_nth_error wr_at) in E. revert E Pl. generalize (wr_at xw) as p. generalize (map wr_at (y_wr y)) as l. generalize 0 as a. clear. intros a l. revert a i.
  induction l as [|(b, c) l IHl]; intros a [|i] p E Pl; try discriminate E; destruct Pl as (Ea & Lt & Pl); [injection E as <-; cbn; lia|exact (IHl _ _ _ E Pl)].
Qed.

(** *** IV605 to IV607, IV624: the client's reading, from what it received *)
Theorem relayed_read j m w more : Relayed y j m -> z = w ++ more -> forall xw, nth_error (y_wr y) j = Some xw -> snd (wr_at xw) <= length w ->
  exists q sid r (ka : bool), nth_error qs j = Some q /\ nresp_ok r /\ nth_error (n_gen n) m = Some (sid, ngx_text (req_method q) r) /\ In ((0, j), m) (fwds 0 (y_x y)) /\
    (forall eof, exists c, Response.Resp rstrict eof (req_method q) (skipn (fst (wr_at xw)) w)
       (mkResponse (1, 1) (nr_code r) (put_reason (nr_code r) (nr_why r)) (map lower_hdr (kept_fields r) ++ (if ka then @nil field else [(s_connection, s_close)])) (ngx_body (req_method q) r) []) (skipn (snd (wr_at xw)) w) c) /\
    (forall rp eof, exists v c, spec_resp rp eof (req_method q) (skipn (fst (wr_at xw)) w) = RAccept v (skipn (snd (wr_at xw)) w) c /\
       rsp_status v = nr_code r /\ rsp_reason v = put_reason (nr_code r) (nr_why r) /\ rsp_body v = ngx_body (req_method q) r).
Proof.
  intros Rl Ez xw Ew Lw. destruct (relayed_octets j m Rl) as (xw' & q & d & sid & r & ka & Ew' & Eq & _ & F & _ & Nc & Ok & Eg & _ & _ & At). rewrite Ew in Ew'. injection Ew' as <-.
  pose proof (wr_span _ _ Ew) as Sp. assert (Cut : skipn (fst (wr_at xw)) w = hap_text ka (nr_why r) (value_of (req_method q) r) ++ skipn (snd (wr_at xw)) w).
  { rewrite (cut_place w _ Sp Lw), <- At. f_equal. unfold HapRespOut.at_place. rewrite Ez, skipn_app, firstn_app, length_skipn. replace (snd (wr_at xw) - fst (wr_at xw) - (length w - fst (wr_at xw))) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity. }
  exists q, sid, r, ka. rewrite Cut. repeat (split; [assumption|]). pose proof (value_out (req_method q) r Ok) as O. pose proof (value_fits (req_method q) r Ok) as Fi. pose proof (no_why _ Ok) as Wy. split.
  - intros eof. destruct (put_client ka (req_method q) (nr_why r) _ O Wy Fi Nc eof (skipn (snd (wr_at xw)) w)) as (c & Rd). rewrite (put_fields_ok ka _ O) in Rd. exists c. exact Rd.
  - intros rp eof. exact (put_status ka (req_method q) (nr_why r) _ O Wy Fi Nc rp eof _).
Qed.

(** The executable reader, with its fields (IV-F157).  [relayed_read] gives
    the fields for the relation [Resp rstrict]; the function [spec_resp]
    finds the same up to runs of SP inside a value ([SpRun.fs_sim]). *)
Corollary relayed_fields j m w more : Relayed y j m -> z = w ++ more -> forall xw, nth_error (y_wr y) j = Some xw -> snd (wr_at xw) <= length w ->
  exists q sid r (ka : bool), nth_error qs j = Some q /\ nresp_ok r /\ nth_error (n_gen n) m = Some (sid, ngx_text (req_method q) r) /\
    forall eof, exists v c, spec_resp rstrict eof (req_method q) (skipn (fst (wr_at xw)) w) = RAccept v (skipn (snd (wr_at xw)) w) c /\
      rsp_status v = nr_code r /\ rsp_reason v = put_reason (nr_code r) (nr_why r) /\ rsp_body v = ngx_body (req_method q) r /\ rsp_trailers v = [] /\
      fs_sim (map lower_hdr (kept_fields r) ++ (if ka then @nil field else [(s_connection, s_close)])) (rsp_fields v).
Proof.
  intros Rl Ez xw Ew Lw. destruct (relayed_read j m w more Rl Ez xw Ew Lw) as (q & sid & r & ka & Eq & Ok & Eg & _ & Rd & _). exists q, sid, r, ka. repeat (split; [assumption|]).
  intros eof. destruct (Rd eof) as (c & R). apply spec_resp_complete in R as (v & c' & E & (_ & S & W & F & B0 & T)). cbn [rsp_status rsp_reason rsp_fields rsp_body rsp_trailers] in *. exists v, c'. repeat (split; [congruence|]). split; [inversion T; reflexivity|exact F].
Qed.

(** *** IV625, IV626: where a client that reads in order finds them *)
Theorem client_places rp eof c w more : z = w ++ more -> c <= length (y_wr y) -> (forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None /\ snd (wr_at x) <= length w) ->
  cl_places rp eof w (map req_method (firstn c qs)) 0 = firstn c (map wr_at (y_wr y)).
Proof.
  intros Ez Lc Al. assert (Rel : forall i, i < c -> exists x m, nth_error (y_wr y) i = Some x /\ Relayed y i m /\ snd (wr_at x) <= length w).
  { intros i Li. destruct (nth_error (y_wr y) i) as [x|] eqn:E; [|apply nth_error_None in E; lia]. destruct (Al i x Li E) as (N & L). destruct (wr_from x) as [(m, r)|] eqn:F; [|destruct (N eq_refl)]. exists x, m. split; [reflexivity|]. split; [exists x, r; auto|exact L]. }
  assert (Lq : c <= length qs). { destruct c as [|c]; [lia|]. destruct (Rel c ltac:(lia)) as (x & m & _ & Rl & _). destruct (relayed_octets c m Rl) as (_ & q & _ & _ & _ & _ & _ & Eq & _). assert (c < length qs) by (apply nth_error_Some; congruence). lia. }
  apply cl_places_run.
  - rewrite length_map, !length_firstn, length_map. lia.
  - exact (run_firstn _ _ _ c (pl_out _ (places_ok code K _ y ry))).
  - intros i m0 p Em Ep. rewrite nth_error_firstn in Ep. destruct (Nat.ltb_spec i c) as [Li|]; [|discriminate Ep]. destruct (Rel i Li) as (x & m & Ex & Rl & Lx). rewrite (map_nth_error wr_at _ _ Ex) in Ep. injection Ep as <-. split; [exact Lx|].
    destruct (relayed_read i m w more Rl Ez x Ex Lx) as (q & _ & r & _ & Eq & _ & _ & _ & _ & Rd). rewrite nth_error_map, nth_error_firstn in Em. apply Nat.ltb_lt in Li. rewrite Li, Eq in Em. injection Em as <-. destruct (Rd rp eof) as (v & k & E & _). eauto.
Qed.
(** So its record, one response for each request in order, is the one that
    [HapRespObs.SeesResp] asked for. *)
Theorem took_ok rp eof c w more : z = w ++ more -> c <= length (y_wr y) -> (forall i x, i < c -> nth_error (y_wr y) i = Some x -> wr_from x <> None /\ snd (wr_at x) <= length w) ->
  taken_as (cl_places rp eof w (map req_method (firstn c qs)) 0) = cl_ic c y.
Proof. intros Ez Lc Al. unfold cl_ic. rewrite (client_places rp eof c w more Ez Lc Al). reflexivity. Qed.
End Hops.
