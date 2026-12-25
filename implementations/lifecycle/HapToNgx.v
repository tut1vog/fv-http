(** * IV423 to IV442: two client requests, through HAProxy, as nginx accepts them

    One client connection of HAProxy, one connection from it to nginx, and
    an execution of nginx's caller that accepts two requests from what
    arrived there.  [Hops] is the whole domain (IV413): each field is one
    premise, and none of them speaks of the octets [o1 ++ o2], of the places
    where nginx stops, or of which request is which.

    What arrived is a front part of what the kernel accepted (IV-O389), and
    nothing more is assumed of it.  In particular that both requests arrived
    whole is no premise:
    - [covered_two] is the version with the premise ([Covers]) (IV426);
    - [covers] proves the premise (IV425).  A run of the caller on some
      octets is a run on these and any more ([exec_more]).  So nginx's two
      acceptances are looked at on input that goes on as HAProxy's texts do;
      there the two ends are known, and they lie within what arrived.  The
      same argument gives that two messages were attached at all.

    The theorems, for the first ([i = 0]) and the second ([i = 1]) request
    that nginx accepts:
    - [content] (IV430, IV431, IV433): method, target, version and body are
      those of the client's request; the fields are the client's, in order
      and with lower-case names, for the names that both keep;
    - [boundaries] (IV429): nginx's two requests are the octets
      [0, |o1|) and [|o1|, |o1| + |o2|) of the connection, with the texts
      [o1], [o2] as HAProxy wrote them;
    - [origins] (IV434 to IV436): each accepted request goes back to one
      client request, by number ([Traced]); the number is unique, no two
      accepted requests have the same, and the order is kept.
      [origins_first]: they are 0 and 1 if HAProxy sent neither of the first
      two elsewhere;
    - [second_hop_safe], [both_hops_safe] (IV437, IV438): SD 1.0's boundary
      safety for each hop.  Two statements side by side: they do not give
      [content] or [origins], nor follow from them.

    Octets that arrived behind the second request stay ([later]) (IV427).
    Not here: responses, retries, several client connections, HF for the
    proxy, SD-II.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith ZArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HSExec HSRel HSKeep HSObs HFOctets.
From FvHttp Require Import SDGeneric SDTrans SDAudit SDCore.
From IVLife Require ConnSafe.
From HapFV Require HapObs HapInc HapFinal HapDemux HapDemuxSem.
From FvHapBridge Require HeadSpec HapNext HapHtx HapEmit HapBack.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From IVHF Require NgxHF HapHF.
From IVLife Require HapForward HapMany HapSafe HapBackConn HapOrigin HapNgx.
From IVLife Require Import NgxLife LifeHS NgxReuse NgxEntry NgxInit NgxHand NgxBody NgxExit NgxTwo NgxTwoHS NgxTwoSafe.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module HB := HapBack.
Module HC := HapBackConn.
Module HO := HapOrigin.
Module HS1 := HapSafe.

(** ** Octets *)
Lemma enc_app a c : enc (a ++ c) = enc a ++ enc c.
Proof. exact (map_app _ a c). Qed.
Lemma enc_len a : length (enc a) = length a.
Proof. exact (length_map _ a). Qed.
Lemma xs_concat l : xs l = concat l.
Proof. unfold xs. rewrite flat_map_concat_map, map_id. reflexivity. Qed.
Lemma cut_front {T : Type} (l p r p' r' : list T) : l = p ++ r -> l = p' ++ r' -> length p <= length p' -> exists d, p' = p ++ d.
Proof.
  intros E1 E2 L. exists (firstn (length p' - length p) r). rewrite E1 in E2. apply (f_equal (firstn (length p'))) in E2.
  rewrite firstn_app, firstn_all2, firstn_app, firstn_all, PeanoNat.Nat.sub_diag, firstn_O, app_nil_r in E2 by exact L. symmetry. exact E2.
Qed.

Lemma two_left {T T' : Type} (P : T -> T' -> Prop) x y l rs : Forall2 P (x :: y :: l) rs -> exists r1 r2 rs', rs = r1 :: r2 :: rs' /\ P x r1 /\ P y r2.
Proof. destruct rs as [|r1 [|r2 rs]]; intros F; inversion_clear F as [|? ? ? ? P1 F']; inversion_clear F'. exists r1, r2, rs. auto. Qed.
Lemma two_right {T T' : Type} (P : T -> T' -> Prop) l r1 r2 rs : Forall2 P l (r1 :: r2 :: rs) -> exists x y l', l = x :: y :: l' /\ P x r1 /\ P y r2.
Proof. destruct l as [|x [|y l]]; intros F; inversion_clear F as [|? ? ? ? P1 F']; inversion_clear F'. exists x, y, l. auto. Qed.

(** ** nginx's side: what two acceptances need *)
Section Accept.
  Variable IR : SI.req_init -> Prop.
  Hypothesis IRm : forall i, IR i -> i = SI.new_request.
  Variable BR : SE.kept -> Prop.
  Hypothesis BRm : forall x, BR x -> SE.kept_ok x.
  Hypothesis BRi : forall x, BR x -> SE.kept_in x.
  Variable on : S.guard -> bool.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : IVNgxCaller.K.ka_in -> Z -> Prop.
  Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.
  Local Abbreviation Two := (TwoExec Q.conf_default V Call Disp PCall KR).

  (** More octets behind the input: the same execution. *)
  Lemma exec_more w y e : Two w e -> Two (w ++ y) e.
  Proof.
    intros [H1 H2 H3 H4 H5 H6 H7 (z & E1) E2]. split; try assumption.
    - exists (z ++ y). rewrite !app_assoc, E1, <- app_assoc. reflexivity.
    - intros d Ed. destruct (E2 d Ed) as (z' & E). exists (z' ++ y). rewrite !app_assoc, E, <- !app_assoc. reflexivity.
  Qed.

  (** nginx has accepted two requests from [rcv].  If [rcv] is the beginning
      of [u1 ++ u2 ++ ...] and the strict grammar reads [u1] and [u2], then
      both are in [rcv] whole. *)
  Theorem two_accepted_whole rcv more u1 u2 a1 a2 c1 c2 later e x : ReqOctets strict u1 a1 c1 -> ReqOctets strict u2 a2 c2 ->
    rcv ++ more = xs (u1 :: u2 :: later) -> NgxHF.Short (rcv ++ more) -> Two (enc rcv) e -> TwoRepr IR BR x e -> Continuous e ->
    length u1 + length u2 <= length rcv.
  Proof.
    intros O1 O2 E Sh T R G. pose proof (exec_more _ (enc more) _ T) as T'. rewrite <- enc_app, E in T'. rewrite E in Sh.
    destruct (text_ends IR IRm BR BRm BRi _ _ _ _ _ _ CS u1 u2 a1 a2 c1 c2 later O1 O2 Sh e x T' R G) as (W1 & p1 & b1 & W2 & p2 & b2 & E1 & E2 & _ & P2 & _ & L2 & A).
    pose proof (text_joined IR IRm BR BRm BRi _ _ _ _ _ _ CS u1 u2 a1 a2 c1 c2 later O1 O2 Sh e x T' R G) as [_ _ (Y & d & z & G1 & G2 & _) _].
    destruct (te_in2 _ _ _ _ _ _ _ _ T d ltac:(rewrite G2; reflexivity)) as (z' & Ez). rewrite <- G, G1, <- !app_assoc in Ez. apply app_inv_head in Ez.
    unfold second_at in A. rewrite G1 in A. rewrite E2 in G2. cbn [got] in G2.
    apply (f_equal (@length Z)) in Ez. apply (f_equal (@length Z)) in G2. rewrite enc_len in Ez. rewrite !length_app in *.
    assert (N1 : 0 < length u1) by (destruct O1 as [N _]; destruct u1; [contradiction|cbn; lia]). lia.
  Qed.
End Accept.

(** ** The domain (IV413) *)
Section Hops.
Variables (K : Type) (Kok Kq : K -> Prop) (C : HapInc.istages K) (kf : K -> N) (cap : nat).
Hypotheses (OK : HapInc.IncOk K Kok C) (QOK : HapInc.QuietOk K Kok C Kq) (IO : HapNext.InitOk K C kf) (HR : HeadSpec.HeadReads (HapInc.whole0 K C)).
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Qs := (HapDemuxSem.quiet_stages K Kq C).
Variables (IR : SI.req_init -> Prop) (BR : SE.kept -> Prop) (on : S.guard -> bool) (V : list Z -> bool -> Prop) (Call : S.CallR) (Disp : S.DispR)
  (PCall : P.prh_in -> P.prh_out -> Prop) (KR : IVNgxCaller.K.ka_in -> Z -> Prop).
Hypotheses (IRm : forall i, IR i -> i = SI.new_request) (BRm : forall x, BR x -> SE.kept_ok x) (BRi : forall x, BR x -> SE.kept_in x).
Hypothesis CS : Calls on V Call Disp PCall ST.TargetP KR.

(** The client connection, the streams with the server connection, what
    arrived, nginx's execution with the record of its two C calls. *)
Record hops := mkHops { t_front : HS1.exec K; t_mid : HO.xst; t_rcv : bytes; t_ngx : NgxTwo.exec; t_kept : SE.kept }.
Definition sent_texts (t : hops) : list bytes := map HC.text (HB.b_log (HO.x_back (t_mid t))).

(** Two requests that are written nowhere: in proofs they stand behind
    HAProxy's texts, so that there are always two. *)
Definition probe_req : request :=
  mkRequest (String.list_byte_of_string "GET") (String.list_byte_of_string "/") (1, 1) [(String.list_byte_of_string "Host", String.list_byte_of_string "a")] [] [].
Definition probe : bytes := Eval vm_compute in H1Ser.ser probe_req.

(** [qs]: the client's requests that HAProxy read whole on this connection;
    [us]: what the client wrote behind them; [B]: what was in the buffer at
    the start. *)
Record Hops (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops) : Prop := mkHopsOk {
  (* the client connection *)
  ho_plain : Forall HapMany.Plain qs;
  ho_count : length qs = Datatypes.S (length (HS1.x_kept (t_front t)));
  ho_fit : length B <= cap;
  ho_start : HS1.x_start (t_front t) = HapMany.begin K Qs false B;
  ho_exe : HS1.Exe K Qs (HapDemuxSem.no_undo K) kf cap cap (t_front t);
  ho_last : HapDemux.d_stat K (snd (HS1.x_end (t_front t))) = HapDemux.DBlk;
  ho_wrote : HS1.Wrote K qs (t_front t) us;
  ho_flags : HO.FlagsRead K qs (t_front t);                                   (* IV-O380 *)
  (* its streams and the connection to nginx *)
  ho_run : HO.xrun K (t_front t) (t_mid t);                                   (* IV-O387, IV-O390 *)
  (* the network *)
  ho_net : exists y, HB.b_sent (HO.x_back (t_mid t)) = t_rcv t ++ y;           (* IV-O389 *)
  ho_short : NgxHF.Short (concat (sent_texts t) ++ probe ++ probe);
  (* nginx *)
  ho_two : TwoExec Q.conf_default V Call Disp PCall KR (enc (t_rcv t)) (t_ngx t);
  ho_repr : TwoRepr IR BR (t_kept t) (t_ngx t);
  ho_cont : Continuous (t_ngx t) }.

Local Abbreviation Src := (HC.Source K Kq C cap).
Local Abbreviation Thru := (HapNgx.Through K Kq C cap).

(** ** From R to nginx's input (IV423, IV424) *)
Theorem source_through x q a : Src x q a -> Thru (fst x) q (HC.text x) a.
Proof.
  intros H. destruct (HC.source_text K Kok Kq C cap OK QOK HR Hcap _ _ _ H) as (Ht & _). destruct H as [Ok Nc (y & r & rest & len & A & F & HD & Ea)].
  split; [exact Ok|exact Nc|]. exists y, r, rest, len, (snd x). split; [exact A|]. split; [exact F|]. split; [exact HD|]. split; [exact (HC.has_text _ Ht)|exact Ea].
Qed.
Lemma source_octets x q a : Src x q a -> ReqOctets strict (HC.text x) a (negb (persistent 1 (req_fields a))) /\ HapForward.FwdCorr q a.
Proof. intros H. destruct (HC.source_text K Kok Kq C cap OK QOK HR Hcap _ _ _ H) as (_ & U & _ & Co). auto. Qed.
Lemma probe_octets : exists c, ReqOctets strict probe probe_req c.
Proof. eexists. exact (ConnSafe.ser_octets probe_req ltac:(vm_compute; reflexivity)). Qed.

Section Of.
Variables (qs : list request) (us : list bytes) (B : HapOct.octs) (t : hops).
Hypothesis H : Hops qs us B t.
Local Abbreviation e := (t_front t).
Local Abbreviation s := (t_mid t).
Local Abbreviation b := (HO.x_back (t_mid t)).
Local Abbreviation n := (t_ngx t).

Lemma mid_sourced : exists rs, HC.Sourced K Kq C cap (HB.b_log b) rs /\ Forall2 (fun m r => nth_error qs m = Some (fst r)) (HO.x_who s) rs.
Proof. destruct H. eapply HO.sourced; eassumption. Qed.

Lemma net_front : exists r, concat (sent_texts t) = t_rcv t ++ r.
Proof.
  destruct mid_sourced as (rs & S & _). destruct (HO.run_back K _ _ (ho_run _ _ _ _ H)) as (es & R). destruct (ho_net _ _ _ _ H) as (y & E).
  destruct (HC.received_arranged _ _ _ _ R (HC.sourced_text K Kok Kq C cap OK QOK HR Hcap _ _ S) E) as (m & p & A). exact (HC.arranged_prefix _ _ _ _ A).
Qed.

(** ** What arrived (IV425 to IV427) *)

(** Both of the first two texts arrived whole. *)
Definition Covers (x1 x2 : HapEmit.phi * HapHtx.htx) : Prop := length (HC.text x1) + length (HC.text x2) <= length (t_rcv t).

(** With that as a premise: what arrived begins with the two texts, and the
    rest is kept. *)
Theorem covered_two x1 x2 l : HB.b_log b = x1 :: x2 :: l -> Covers x1 x2 -> exists later, t_rcv t = HC.text x1 ++ HC.text x2 ++ later.
Proof.
  intros El L. destruct net_front as (r & E). unfold sent_texts in E. rewrite El in E. cbn [map concat] in E. rewrite app_assoc in E.
  destruct (cut_front _ _ _ _ _ (eq_sym E) eq_refl ltac:(rewrite length_app; exact L)) as (d & Ed). exists d. rewrite app_assoc. exact Ed.
Qed.

(** And the premise follows from nginx's two acceptances; so does that two
    messages were attached. *)
Theorem covers : exists x1 x2 l, HB.b_log b = x1 :: x2 :: l /\ Covers x1 x2.
Proof.
  destruct mid_sourced as (rs & S & _). destruct net_front as (r & E). destruct probe_octets as (c & Op). pose proof (ho_short _ _ _ _ H) as Sh.
  pose proof (ho_two _ _ _ _ H) as T. pose proof (ho_repr _ _ _ _ H) as R. pose proof (ho_cont _ _ _ _ H) as G.
  assert (Np : 0 < length probe) by (vm_compute; lia). unfold Covers, sent_texts in *.
  destruct S as [|x1 r1 l1 rs1 S1 S]; [|destruct S as [|x2 r2 l2 rs2 S2 S]].
  - exfalso. cbn [map concat app] in *. symmetry in E. apply app_eq_nil in E as [E _].
    pose proof (two_accepted_whole IR IRm BR BRm BRi _ _ _ _ _ _ CS (t_rcv t) (probe ++ probe) probe probe _ _ _ _ [] _ _ Op Op ltac:(rewrite E, xs_concat; cbn [concat]; rewrite app_nil_r; reflexivity) ltac:(rewrite E; exact Sh) T R G) as L.
    rewrite E in L. cbn [length] in L. lia.
  - exfalso. destruct (source_octets _ _ _ S1) as (U1 & _). cbn [map concat] in *. rewrite app_nil_r in *.
    assert (Ex : t_rcv t ++ (r ++ probe ++ probe) = xs [HC.text x1; probe; probe]) by (rewrite app_assoc, <- E, xs_concat; cbn [concat]; rewrite app_nil_r; reflexivity).
    pose proof (two_accepted_whole IR IRm BR BRm BRi _ _ _ _ _ _ CS _ _ _ _ _ _ _ _ [probe] _ _ U1 Op Ex ltac:(rewrite app_assoc, <- E; exact Sh) T R G) as L.
    apply (f_equal (@length _)) in E. rewrite length_app in E. lia.
  - exists x1, x2, l2. split; [reflexivity|]. destruct (source_octets _ _ _ S1) as (U1 & _). destruct (source_octets _ _ _ S2) as (U2 & _).
    assert (Ex : t_rcv t ++ (r ++ probe ++ probe) = xs (HC.text x1 :: HC.text x2 :: [concat (map HC.text l2) ++ probe ++ probe])).
    { rewrite xs_concat, (app_assoc (t_rcv t)), <- E. cbn [map concat]. rewrite app_nil_r, <- !app_assoc. reflexivity. }
    exact (two_accepted_whole IR IRm BR BRm BRi _ _ _ _ _ _ CS _ _ _ _ _ _ _ _ _ _ _ U1 U2 Ex ltac:(rewrite app_assoc, <- E; exact Sh) T R G).
Qed.

(** ** Both together (IV428)

    [x1], [x2]: the first two attached messages; [m1], [m2]: the numbers of
    their requests on the client connection; [a1], [a2]: what the strict
    grammar reads from their texts. *)
Record Pair (m1 m2 : nat) (q1 q2 a1 a2 : request) (x1 x2 : HapEmit.phi * HapHtx.htx) (later : bytes) : Prop := mkPair {
  pa_log : exists l, HB.b_log b = x1 :: x2 :: l;
  pa_who : exists l, HO.x_who s = m1 :: m2 :: l;
  pa_req1 : nth_error qs m1 = Some q1;
  pa_req2 : nth_error qs m2 = Some q2;
  pa_src1 : Src x1 q1 a1;
  pa_src2 : Src x2 q2 a2;
  pa_rcv : t_rcv t = HC.text x1 ++ HC.text x2 ++ later;
  pa_joined : TextJoined false (HC.text x1) (HC.text x2) a1 a2 [later] n;
  pa_fwd1 : HapForward.FwdCorr q1 a1;
  pa_fwd2 : HapForward.FwdCorr q2 a2;
  pa_read : readers n = [RM 0 (iv 0 (length (HC.text x1))); RM (length (HC.text x1)) (iv (length (HC.text x1)) (length (HC.text x1) + length (HC.text x2)))];
  pa_safe : forall vs, ~ ChainSmuggling (ngx_obs (HC.text x1 :: HC.text x2 :: vs) n) 0 }.

Theorem two_requests : exists m1 m2 q1 q2 a1 a2 x1 x2 later, Pair m1 m2 q1 q2 a1 a2 x1 x2 later.
Proof.
  destruct covers as (x1 & x2 & l & El & Cv). destruct (covered_two _ _ _ El Cv) as (later & Er). destruct mid_sourced as (rs & S & N). rewrite El in S.
  destruct (two_left _ _ _ _ _ S) as (r1 & r2 & rs' & -> & S1 & S2). destruct (two_right _ _ _ _ _ N) as (m1 & m2 & who & Ew & N1 & N2).
  destruct r1 as [q1 a1], r2 as [q2 a2]. cbn [fst snd] in *.
  pose proof (ho_two _ _ _ _ H) as T. pose proof (ho_repr _ _ _ _ H) as R. pose proof (ho_cont _ _ _ _ H) as G. pose proof (ho_short _ _ _ _ H) as Sh.
  assert (Ex : t_rcv t = xs (HC.text x1 :: HC.text x2 :: [later])) by (rewrite xs_concat, Er; cbn [concat]; rewrite app_nil_r; reflexivity).
  assert (Sh' : NgxHF.Short (xs (HC.text x1 :: HC.text x2 :: [later]))).
  { rewrite <- Ex. destruct net_front as (r & E). unfold NgxHF.Short in *. rewrite E, !length_app in Sh. lia. }
  rewrite Ex in T. destruct (source_octets _ _ _ S1) as (U1 & _). destruct (source_octets _ _ _ S2) as (U2 & _).
  destruct (HapNgx.hap_ngx_two K Kok Kq C cap OK QOK HR Hcap IR IRm BR BRm BRi _ _ _ _ _ _ CS _ _ q1 q2 _ _ a1 a2 [later] n (t_kept t) (source_through _ _ _ S1) (source_through _ _ _ S2) Sh' T R G) as (J & C1 & C2 & Sf).
  exists m1, m2, q1, q2, a1, a2, x1, x2, later. split; try assumption; [exists l; exact El|exists who; exact Ew|].
  exact (text_readers_at IR IRm BR BRm BRi _ _ _ _ _ _ CS _ _ _ _ _ _ _ U1 U2 Sh' n (t_kept t) T R G).
Qed.
(** ** The three results (IV433 to IV436)

    [i]: 0 or 1, the first or second request that nginx accepts; [m]: a
    number on the client connection. *)

(** [c] is the [i]-th request that nginx accepts: read off its state at the
    end of that request, on what arrived; the second from what the first
    left. *)
Definition Takes (i : nat) (c : request) : Prop :=
  match i with
  | 0 => exists r o z, Agrees (e_k0 n ++ enc (t_rcv t)) (e_s1 n) (RsAcc r o (enc z)) /\ c = NgxHF.ngx_reads r o
  | 1 => exists r o r1 o1 z z', Agrees (e_k0 n ++ enc (t_rcv t)) (e_s1 n) (RsAcc r1 o1 (enc z)) /\ Agrees (e_k n ++ enc z) (e_s2 n) (RsAcc r o (enc z')) /\ c = NgxHF.ngx_reads r o
  | _ => False
  end.

(** The way back from nginx's [i]-th request to the client's request number
    [m], each step a record of the run: the octets that nginx took are, as
    they stand in what arrived, the text of the [i]-th attached message;
    that attachment has the number [m]; its message is what [D] decided on
    HAProxy's record of the request number [m]; and HAProxy read that one
    at the places of the client's request number [m]. *)
Record Traced (i m : nat) : Prop := mkTraced {
  tr_text : exists x a, nth_error (HB.b_log b) i = Some x /\ nth_error (readers n) i = Some (RM a (iv a (a + length (HC.text x)))) /\
    firstn (length (HC.text x)) (skipn a (t_rcv t)) = HC.text x /\ HO.Decided K e m (snd x);
  tr_who : nth_error (HO.x_who s) i = Some m;
  tr_read : nth_error (HS1.readers K e) m = Some (RM (fst (HO.span qs m)) (iv (fst (HO.span qs m)) (snd (HO.span qs m)))) }.

(** Content: what is compared of the fields are those whose name both keep:
    no "_", letters, digits and "-" only, and not Connection, Upgrade, TE,
    Transfer-Encoding. *)
Definition both_keep (f : field) : bool := HapForward.kept f && NgxHF.kept_name (fst f).
Record Same (q c : request) : Prop := mkSame {
  sm_method : req_method c = req_method q;
  sm_target : req_target c = req_target q;
  sm_version : req_version c = req_version q;
  sm_body : req_body c = req_body q;
  sm_fields : filter HapForward.kept (req_fields c) = map HapHtx.lower_hdr (filter both_keep (req_fields q)) }.

Lemma filter_and {T : Type} (f g : T -> bool) l : filter g (filter f l) = filter (fun x => f x && g x) l.
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [filter]. destruct (f x); cbn [filter andb]; [destruct (g x)|]; rewrite IH; reflexivity. Qed.
Lemma filter_swap {T : Type} (f g : T -> bool) l : filter g (filter f l) = filter f (filter g l).
Proof. rewrite !filter_and. apply filter_ext. intros x. apply andb_comm. Qed.
Lemma filter_map {T T' : Type} (f : T' -> bool) (g : T -> T') l : filter f (map g l) = map g (filter (fun x => f (g x)) l).
Proof. induction l as [|x l IH]; [reflexivity|]. cbn [map filter]. destruct (f (g x)); cbn [map]; rewrite IH; reflexivity. Qed.
Lemma name_lower a : NgxHF.kept_name (lower a) = NgxHF.kept_name a.
Proof. unfold NgxHF.kept_name, lower. induction a as [|x a IH]; [reflexivity|]. cbn [map forallb]. rewrite IH. f_equal. destruct x; vm_compute; reflexivity. Qed.

Lemma same_of q a c : HapForward.FwdCorr q a -> NgxHF.Corresponds a c -> Same q c.
Proof.
  intros [M1 T1 V1 Bo F _ _] [M2 T2 V2 F2 Bo2 _]. split; try congruence. rewrite F2. unfold NgxHF.kept.
  rewrite filter_swap, F, filter_map, filter_and. f_equal. apply filter_ext. intros f. unfold both_keep. cbn [HapHtx.lower_hdr fst]. rewrite name_lower. reflexivity.
Qed.

Lemma traced_pair m1 m2 q1 q2 a1 a2 x1 x2 later : Pair m1 m2 q1 q2 a1 a2 x1 x2 later -> Traced 0 m1 /\ Traced 1 m2.
Proof.
  intros [(l & El) (w & Ew) E1 E2 _ _ Er _ _ _ Rd _].
  pose proof (proj1 (HO.run_who K _ _ (ho_run _ _ _ _ H))) as F. rewrite El, Ew in F. inversion_clear F as [|? ? ? ? D1 F']. inversion_clear F' as [|? ? ? ? D2 _].
  destruct H as [Pq Lq LB St X G W _ _ _ _ _ _ _].
  split; split; try (rewrite Ew; reflexivity).
  - exists x1, 0. rewrite El, Rd, Er. split; [reflexivity|]. split; [reflexivity|]. split; [|exact D1]. cbn [skipn]. rewrite firstn_app, firstn_all, PeanoNat.Nat.sub_diag, firstn_O. apply app_nil_r.
  - exact (proj1 (HO.read_span_at K Kok Kq C kf OK QOK IO HR cap Hcap qs B e us Pq Lq LB St G X W _ _ E1)).
  - exists x2, (length (HC.text x1)). rewrite El, Rd, Er. split; [reflexivity|]. split; [reflexivity|]. split; [|exact D2].
    rewrite skipn_app, skipn_all, PeanoNat.Nat.sub_diag. cbn [app skipn]. rewrite firstn_app, firstn_all, PeanoNat.Nat.sub_diag, firstn_O. apply app_nil_r.
  - exact (proj1 (HO.read_span_at K Kok Kq C kf OK QOK IO HR cap Hcap qs B e us Pq Lq LB St G X W _ _ E2)).
Qed.

(** *** Theorem C: where each comes from (IV434 to IV436) *)
Theorem origins : exists m1 m2, Traced 0 m1 /\ Traced 1 m2 /\ m1 < m2 /\ m2 < length qs.
Proof.
  destruct two_requests as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & P). destruct (traced_pair _ _ _ _ _ _ _ _ _ P) as (T1 & T2). exists m1, m2. split; [exact T1|]. split; [exact T2|]. split.
  - exact (HO.who_before K _ _ 0 1 _ _ (ho_run _ _ _ _ H) PeanoNat.Nat.lt_0_1 (tr_who _ _ T1) (tr_who _ _ T2)).
  - apply nth_error_Some. rewrite (pa_req2 _ _ _ _ _ _ _ _ _ P). discriminate.
Qed.
(** One origin for each; and no origin for two. *)
Theorem origin_unique i m m' : Traced i m -> Traced i m' -> m = m'.
Proof. intros [_ E _] [_ E' _]. congruence. Qed.
Theorem origin_once i j m : Traced i m -> Traced j m -> i = j.
Proof. intros [_ E _] [_ E' _]. exact (HO.who_once K _ _ _ _ _ (ho_run _ _ _ _ H) E E'). Qed.
Theorem origin_order i j m m' : i < j -> Traced i m -> Traced j m' -> m < m' /\ snd (HO.span qs m) <= fst (HO.span qs m').
Proof. intros L [_ E _] [_ E' _]. pose proof (HO.who_before K _ _ _ _ _ _ (ho_run _ _ _ _ H) L E E') as Lm. split; [exact Lm|exact (HO.spans_apart qs _ _ Lm)]. Qed.
(** The first two requests of the client connection, if HAProxy handed both
    to this connection. *)
Theorem origins_first : ~ In 0 (HO.x_gone s) -> ~ In 1 (HO.x_gone s) -> Traced 0 0 /\ Traced 1 1.
Proof.
  intros N0 N1. destruct origins as (m1 & m2 & T1 & T2 & _). destruct (HO.first_two K _ _ _ _ (ho_run _ _ _ _ H) (tr_who _ _ T1) (tr_who _ _ T2) N0 N1) as (-> & ->). auto.
Qed.

(** *** Theorem A: the content (IV430, IV431, IV433) *)
Lemma traced_here i m m1 m2 q1 q2 a1 a2 x1 x2 later : Pair m1 m2 q1 q2 a1 a2 x1 x2 later -> Traced i m -> i = 0 /\ m = m1 \/ i = 1 /\ m = m2.
Proof.
  intros P T. destruct (traced_pair _ _ _ _ _ _ _ _ _ P) as (T1 & T2). destruct i as [|[|i]]; [left|right|exfalso].
  - split; [reflexivity|exact (origin_unique _ _ _ T T1)].
  - split; [reflexivity|exact (origin_unique _ _ _ T T2)].
  - destruct T as [(x & a & _ & Er & _) _ _]. rewrite (pa_read _ _ _ _ _ _ _ _ _ P) in Er. destruct i; discriminate Er.
Qed.
Theorem content i m : Traced i m -> exists q c, nth_error qs m = Some q /\ Takes i c /\ Same q c.
Proof.
  intros T. destruct two_requests as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & P). pose proof (traced_here _ _ _ _ _ _ _ _ _ _ _ P T) as Z.
  destruct P as [_ _ E1 E2 _ _ Er J C1 C2 _ _]. destruct J as [[_ _ (r1 & o1 & A1 & K1) (r2 & o2 & A2 & K2) _] _ _ _].
  assert (Ex : t_rcv t = xs (HC.text x1 :: HC.text x2 :: [later])) by (rewrite xs_concat, Er; cbn [concat]; rewrite app_nil_r; reflexivity). rewrite <- Ex in A1.
  destruct Z as [(-> & ->)|(-> & ->)].
  - exists q1, (NgxHF.ngx_reads r1 o1). split; [exact E1|]. split; [exists r1, o1; eexists; split; [exact A1|reflexivity]|exact (same_of _ _ _ C1 K1)].
  - exists q2, (NgxHF.ngx_reads r2 o2). split; [exact E2|]. split; [exists r2, o2, r1, o1; do 2 eexists; split; [exact A1|split; [exact A2|reflexivity]]|exact (same_of _ _ _ C2 K2)].
Qed.

(** *** Theorem B: the places (IV429) *)
Theorem boundaries : exists x1 x2 l later, HB.b_log b = x1 :: x2 :: l /\ t_rcv t = HC.text x1 ++ HC.text x2 ++ later /\
  readers n = [RM 0 (iv 0 (length (HC.text x1))); RM (length (HC.text x1)) (iv (length (HC.text x1)) (length (HC.text x1) + length (HC.text x2)))] /\
  (forall W p o, c_ph (e_s1 n) = PEnd (EAcc W p o) -> Z.to_nat p = length (e_k0 n) + length (HC.text x1) /\ e_r n = skipn (Z.to_nat p) W) /\
  (forall W p o, c_ph (e_s2 n) = PEnd (EAcc W p o) -> Z.to_nat p = length (e_k n) + length (HC.text x2)).
Proof.
  destruct two_requests as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & [(l & El) _ _ _ _ _ Er [Cf Rs _ _] _ _ Rd _]). exists x1, x2, l, later. split; [exact El|]. split; [exact Er|]. split; [exact Rd|].
  split; [intros W p o E; split; [exact (xc_end1 _ _ _ _ _ _ _ Cf _ _ _ E)|exact (Rs _ _ _ E)]|exact (xc_end2 _ _ _ _ _ _ _ Cf)].
Qed.

(** ** SD 1.0 on each hop (IV437, IV438)

    The writers of the second hop: the texts of all messages that HAProxy
    attached. *)
Theorem second_hop_safe : ~ ChainSmuggling (ngx_obs (sent_texts t) n) 0.
Proof. destruct two_requests as (m1 & m2 & q1 & q2 & a1 & a2 & x1 & x2 & later & [(l & El) _ _ _ _ _ _ _ _ _ _ Sf]). unfold sent_texts. rewrite El. exact (Sf _). Qed.
Theorem both_hops_safe : ~ ChainSmuggling (HS1.hap_obs K (map H1Ser.ser qs ++ us) e) 0 /\ ~ ChainSmuggling (ngx_obs (sent_texts t) n) 0.
Proof. split; [|exact second_hop_safe]. destruct H. eapply HS1.hap_safe_direct; eassumption. Qed.
End Of.
End Hops.
