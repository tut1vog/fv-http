(** * DELTA48: nginx 1.31.10 as an origin that also refuses

    In [NgxOrigin] a request that the caller refuses ends the reading, and
    then only the close is left.  The C code answers most of these with an
    error page first.  Here is that answer, and what comes behind it.

    - [refuses]: the calls that end in ngx_http_finalize_request with a
      status, each with that status: the request line, its URI, its host, a
      line that is too long, a header line, a handler, the header as a whole.
      The step of the caller is the same ([refuses_step]); a request that ends
      for want of memory, by a read error or by a timeout is not here, because
      nginx is silent then ([silent_ends]);
    - [refusal]: the text.  The header filter sees [r->method] as the parser
      left it: a request refused before its method is known gets a body, and
      one refused behind "HEAD " does not.  With a version below 1.0 there is
      no head at all.  [r->keepalive] is still 0, so it is "close";
    - [last]: the response enters, for the request that is being read, and
      the connection will take no other;
    - [WDrain]: ngx_http_discard_request_body, and whatever else is read then;
    - [LNine]: a request in the form of HTTP/0.9 that is served: the answer
      has no head.

    [wide base]: a role with these steps besides those of [base].
    [nginx_wide] is [nginx_origin] with them.  What the theorems on
    [nginx_origin] say stays as it is: each of its executions is one of
    [nginx_wide] ([wide_old]), and [wide_split] says what the others are: an
    execution of the old role up to a state in which one request is being
    read, one last response, and a tail in which nothing more is read as a
    request and nothing more is answered ([tail]).

    Outside: a chunked body that is refused in the middle ([EBody]), with the
    chunked bodies as such; "error_page"; the timeouts, which are silent.
    That an answer is really given, and not only allowed, is not said: a
    connection may close at any time.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From NginxFV Require SpecRequestLine SpecPrhHeader.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin.
From DMNginx Require Import NgxUri.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** The text of a refusal *)
Definition heads (p : RL.st) : bool := (RL.s_method p =? RL.M_HEAD)%Z.
(** [hd]: [r->method] is HEAD; [nine]: [r->http_version] is below 1.0, and
    ngx_http_header_filter returns before it looks at the method. *)
Definition refusal (hd nine : bool) (r : resp) : bytes := if nine then r_body r else resp_text (if hd then s_HEAD else []) r.
Lemma refusal_head r : refusal true false r = msg_text (r_code r) (r_why r) (resp_fields r) [].
Proof. reflexivity. Qed.
Lemma refusal_page r : 400 <= r_code r -> refusal false false r = msg_text (r_code r) (r_why r) (resp_fields r) (r_body r) /\ len_field r = [(n_length, dec (length (r_body r)))].
Proof. intros H. assert (N : no_body (r_code r) = false) by (unfold no_body; apply orb_false_iff; split; apply Nat.eqb_neq; lia). unfold refusal, resp_text, resp_body, len_field. rewrite N. split; reflexivity. Qed.

(** ** The calls that refuse *)
(** large_client_header_buffers 4 8k; max_headers 1000: the defaults. *)
Definition big : Z := 8192.
Definition many_headers : nat := 1000.
Section REFUSE.
Variable cd : code.
Local Abbreviation Step := (CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd)).
Definition line_status (rc : Z) : nat := if (rc =? RL.INVALID_VERSION)%Z then 505 else 400.
(** From, to, the status, [r->method] is HEAD, no head. *)
Inductive refuses : cst -> cst -> nat -> bool -> bool -> Prop :=
(* ngx_http_process_request_line *)
| RfLine c q ls tr : let rc := RL.r_rc (line_call c) in rc <> RL.NGX_AGAIN -> rc <> RL.NGX_OK ->
    refuses (St (PLine c) q ls tr) (St (PEnd (ELine (CL.c_w c) rc)) q ls tr) (line_status rc) (heads (RL.r_st (line_call c))) (rc =? RL.INVALID_09_METHOD)%Z
(* behind empty lines only the buffer is used again: [r->state] is 0 there *)
| RfLong c q ls tr a : RL.r_rc (line_call c) = RL.NGX_AGAIN -> RL.s_q (RL.r_st (line_call c)) <> RL.QStart -> RL.s_rs (RL.r_st (line_call c)) = RL.PAt a -> (big <= Z.of_nat (length (CL.cbuf c)) - a)%Z ->
    refuses (St (PLine c) q ls tr) (St (PEnd (EEarly (CL.c_w c) CutCap)) q ls tr) 414 (heads (RL.r_st (line_call c))) false
(* ngx_http_parse_complex_uri *)
| RfUri c k q ls tr : uri_bad (Q.rq_line q) (Q.rq_p q) = true -> refuses (St (PHost c k) q ls tr) (St (PEnd (EEarly (CL.c_w c) CutUri)) q ls tr) 400 (heads (Q.rq_p q)) (Q.rq_ver q <? 1000)%Z
| RfHost c k q ls tr : HK.HostP (cd_host cd) (Q.rq_line q) (Q.rq_p q) false ->
    refuses (St (PHost c k) q ls tr) (St (PEnd (EHost (CL.c_w c))) q ls (tr ++ [CaHost false])) 400 (heads (Q.rq_p q)) (Q.rq_ver q <? 1000)%Z
(* ngx_http_process_request_headers.  494 is sent as 400 *)
| RfBig h m q ls tr a : head_call h = HD.OAgain m -> HD.hns m = Some a -> (big <= Z.of_nat (length (HSC.hbuf h)) - a)%Z ->
    refuses (St (PHead h) q ls tr) (St (PEnd (EEarly (HSC.h_w h) CutCap)) q ls tr) 400 (heads (Q.rq_p q)) false
(* the four large buffers are in use; from the octets only a lower bound is said *)
| RfFull h m q ls tr : head_call h = HD.OAgain m -> (big <= Z.of_nat (length (HSC.h_w h)))%Z ->
    refuses (St (PHead h) q ls tr) (St (PEnd (EEarly (HSC.h_w h) CutCap)) q ls tr) 400 (heads (Q.rq_p q)) false
| RfMany h k m l q ls tr : head_call h = HD.ODone k m -> HSC.field (HSC.hbuf h) m = [l] -> many_headers <= length ls ->
    refuses (St (PHead h) q ls tr) (St (PEnd (EEarly (HSC.h_w h) CutCap)) q ls tr) 400 (heads (Q.rq_p q)) false
| RfInval h m q ls tr : head_call h = HD.OInval m -> refuses (St (PHead h) q ls tr) (St (PEnd (EHeader (HSC.h_w h))) q ls tr) 400 (heads (Q.rq_p q)) false
| RfHand h k m l q ls tr : head_call h = HD.ODone k m -> HSC.Fields m -> HSC.field (HSC.hbuf h) m = [l] -> S.Handle1 (cd_hand cd) (cd_disp cd) l (Q.rq_hin q) None ->
    refuses (St (PHead h) q ls tr) (St (PEnd (EHand (HSC.h_w h))) q (ls ++ [l]) (tr ++ [CaHand l])) 400 (heads (Q.rq_p q)) false
(* ngx_http_process_request_header: the status is in its contract *)
| RfPrh h k q x o ls tr z : Q.Rec q x -> Q.Env (cd_conf cd) x -> cd_prh cd x o -> P.out_ret o <> P.NGX_OK -> P.finalized_status (P.out_events o) = Some z ->
    refuses (St (PPrh h k) q ls tr) (St (PEnd (EPrh (HSC.h_w h) o)) (Q.with_prh q o) ls (tr ++ [CaPrh])) (Z.to_nat z) (heads (Q.rq_p q)) false.

(** Each is a step that the caller has, and it reads nothing. *)
Theorem refuses_step s s' z hd nine : refuses s s' z hd nine -> Step s s' /\ got (c_ph s') = got (c_ph s) /\ (forall h i, c_ph s <> PClose h i) /\ is_end (c_ph s) = false /\
  exists e, c_ph s' = PEnd e /\ (outcome_of e = ORefused \/ outcome_of e = OLimit \/ exists w, e = EEarly w CutUri).
Proof.
  intros R. destruct R; try (subst rc); (split; [|split; [reflexivity|split; [discriminate|split; [reflexivity|eexists; split; [reflexivity|cbn; eauto]]]]]).
  - apply SLineErr; assumption.
  - apply (SEarly _ _ _ _ _ _ (PLine c)). split; auto.
  - apply (SEarly _ _ _ _ _ _ (PHost c k)). left. reflexivity.
  - apply SHostNo. assumption.
  - apply (SEarly _ _ _ _ _ _ (PHead h)). left. split; [eauto|auto].
  - apply (SEarly _ _ _ _ _ _ (PHead h)). left. split; [eauto|auto].
  - apply (SEarly _ _ _ _ _ _ (PHead h)). right. split; [eauto|auto].
  - eapply SInval. eassumption.
  - eapply SRefuse; eassumption.
  - eapply SPrhNo; eassumption.
Qed.
(** The endings that no refusal gives.  Reading the source: the connection is
    closed without a word (ngx_http_close_request, or ngx_http_finalize_request
    on a connection with an error). *)
Theorem silent_ends s s' z hd nine w y : refuses s s' z hd nine -> c_ph s' = PEnd (EEarly w y) -> y = CutCap \/ y = CutUri.
Proof. intros R E. destruct R; cbn in E; try discriminate E; injection E as _ <-; auto. Qed.

(** ** The last response of a connection *)
Definition kr : ctl := Ctl 1 (Back Discarded) false false false true false false false.
Inductive last : st -> st -> Prop :=
(* the special response *)
| LRefuse s s2 z hd nine kp bg at0 tb nx out g w t ls E F h b r : refuses s s2 z hd nine -> resp_ok r -> r_code r = z -> 400 <= z -> r_keep r = false -> h ++ b = refusal hd nine r -> h <> [] -> counted r ->
    last (N (Some (Obj s false true false [] false kp bg at0 tb)) nx out false g w t c0 ls E F)
      (N (Some (Obj s2 false true true b false false bg at0 tb)) nx (out ++ h) false g w t kr ls (E ++ [OutEv (length ls) true (h ++ b) Whole]) F)
(* HTTP/0.9: the handler's response, without a head; it may be empty *)
| LNine s v kp bg at0 tb nx out g w t ls E F h b : c_ph s = PEnd (E09 v) ->
    last (N (Some (Obj s false true false [] false kp bg at0 tb)) nx out false g w t c0 ls E F)
      (N (Some (Obj s false true true b false false bg at0 tb)) nx (out ++ h) false g w t kr ls (E ++ [OutEv (length ls) true (h ++ b) Whole]) F).
(** Behind it: the request has its response and no handler, and its octets are
    not looked at any more. *)
Definition Closing (s : st) : Prop := exists o, s_cur s = Some o /\ o_hand o = false /\ o_left o = true /\ o_sent o = true /\ o_more o = false /\ o_keep o = false /\ (exists e, c_ph (o_c o) = PEnd e) /\ k_call (s_ctl s) = Back Discarded.
Variable base : st -> st -> Prop.
Inductive wide (s s' : st) : Prop :=
| WBase : base s s' -> wide s s'
| WLast : last s s' -> wide s s'
| WDrain a b : Closing s -> s_shut s = false -> k_gone (s_ctl s) = false -> (a < b)%Z -> a = read_to s ->
    s' = N (s_cur s) (s_next s) (s_out s) false (s_got s) (s_wire s) (s_test s) (s_ctl s) (s_lives s) (s_resp s) (s_octs s ++ [Lost a b]) -> wide s s'.
Inductive wide_run : st -> Prop := WR0 : wide_run s0 | WRS s s' : wide_run s -> wide s s' -> wide_run s'.
Inductive base_run : st -> Prop := BR0 : base_run s0 | BRS s s' : base_run s -> base s s' -> base_run s'.
Theorem base_wide s : base_run s -> wide_run s.
Proof. induction 1 as [|s s' _ IH S]; [constructor|]. exact (WRS _ _ IH (WBase _ _ S)). Qed.

(** What a tail leaves as it is. *)
Record Frame (s s' : st) : Prop := mkFrame {
  fr_got : s_got s' = s_got s; fr_next : s_next s' = s_next s; fr_lives : s_lives s' = s_lives s; fr_resp : s_resp s' = s_resp s;
  fr_cur : forall o, s_cur s = Some o -> exists o', s_cur s' = Some o' /\ o_c o' = o_c o /\ o_beg o' = o_beg o /\ o_tb o' = o_tb o;
  fr_test : s_test s' = s_test s; fr_octs : More (s_octs s) (s_octs s') }.
Lemma frame_refl s : Frame s s. Proof. split; auto using more_refl. intros o E. exists o. auto. Qed.
Lemma more_trans {T : Type} (a b c : list T) : More a b -> More b c -> More a c. Proof. intros (x & ->) (y & ->). exists (x ++ y). symmetry. apply app_assoc. Qed.
Lemma frame_trans a b c : Frame a b -> Frame b c -> Frame a c.
Proof.
  intros [A1 A2 A3 A4 A5 A6 A7] [B1 B2 B3 B4 B5 B6 B7]. split; try congruence; [|exact (more_trans _ _ _ A7 B7)].
  intros o E. destruct (A5 o E) as (o1 & E1 & Q1 & Q2 & Q3). destruct (B5 o1 E1) as (o2 & E2 & R1 & R2 & R3). exists o2. repeat split; congruence.
Qed.
Hypothesis Base : forall s s', base s s' -> side cd s s' \/ exists h b u, answer h b u s s'.
Lemma last_closing s s' : last s s' -> Closing s'.
Proof. intros L. destruct L; eexists; (split; [reflexivity|]); cbn; repeat split; auto; [destruct (refuses_step _ _ _ _ _ H) as (_ & _ & _ & _ & e & Q & _); eauto|eauto]. Qed.
Lemma side_closing s s' : side cd s s' -> Closing s -> Closing s' /\ Frame s s'.
Proof.
  intros S (o & E & Ho & Lo & So & Mo & Ko & (e & Pe) & Kc). destruct S; cbn [s_cur s_ctl] in *; try discriminate E; first [injection E as <-|subst cur]; cbn [o_hand o_left o_sent o_more o_keep o_c] in *; subst; try discriminate; try congruence.
  all: split; [eexists; (split; [reflexivity|]); cbn [o_hand o_left o_sent o_more o_keep o_c s_ctl k_call lingers]; repeat split; eauto|
    split; cbn; auto using more_refl, more_app; intros o1 [= <-]; eexists; split; [reflexivity|]; auto].
  all: try (unfold final; destruct (k_cnt k =? 1); exact Kc).
  all: unfold to_come in *; rewrite ?Pe in *; try lia; congruence.
Qed.
(** Behind a refusal nothing begins, nothing is read as a request, nothing is
    answered: only the output goes out, octets are lost, and it is closed. *)
Theorem closing_stays s s' : wide s s' -> Closing s -> Closing s' /\ Frame s s'.
Proof.
  intros [B|L|a b _ Sh Go Lt Ea ->] C.
  - destruct (Base _ _ B) as [S|(h & b & u & A)]; [exact (side_closing _ _ S C)|]. exfalso. destruct C as (o & E & Ho & _). destruct A. subst a. cbn in E. injection E as <-. discriminate Ho.
  - exfalso. destruct C as (o & E & _ & _ & So & _). destruct L; cbn in E; injection E as <-; discriminate So.
  - split; [exact C|]. split; cbn; auto using more_app. intros o E. exists o. auto.
Qed.
Inductive tail (s : st) : st -> Prop := T0 : tail s s | TS s1 s2 : tail s s1 -> wide s1 s2 -> tail s s2.
Theorem closing_tail s s' : tail s s' -> Closing s -> Closing s' /\ Frame s s'.
Proof.
  intros T C. induction T as [|s1 s2 _ (C1 & F1) W]; [split; [exact C|apply frame_refl]|]. destruct (closing_stays _ _ W C1) as (C2 & F2). split; [exact C2|exact (frame_trans _ _ _ F1 F2)].
Qed.
(** An old run is never closing: it answers through a handler. *)
Lemma base_open s : base_run s -> ~ Closing s.
Proof.
  intros B (o & E & Ho & _ & So & _). enough (I : forall x, base_run x -> forall o, s_cur x = Some o -> o_sent o = true -> o_hand o = true) by (rewrite (I _ B _ E So) in Ho; discriminate Ho).
  clear - Base. induction 1 as [|x y _ IH S]; [discriminate|]. intros o Eo So. destruct (Base _ _ S) as [Sd|(h & b & u & A)].
  - destruct Sd; cbn [s_cur] in *; try exact (IH _ Eo So); try discriminate Eo; injection Eo as <-; cbn [o_sent o_hand] in *; try reflexivity; try discriminate So; exact (IH _ eq_refl So).
  - destruct A. subst a. cbn [s_cur] in Eo. injection Eo as <-. reflexivity.
Qed.
(** An execution with these steps is one without them, or one without them
    up to [s1], where request number [length (s_lives s1)] is being read, then
    the last response, then a tail. *)
Theorem wide_split s : wide_run s -> base_run s \/ exists s1 s2, base_run s1 /\ last s1 s2 /\ tail s2 s /\ Closing s /\ Frame s2 s.
Proof.
  induction 1 as [|s s' _ IH S]; [left; constructor|]. destruct IH as [B|(s1 & s2 & B & L & T & C & F)].
  - destruct S as [S|L|a b C _ _ _ _ _]; [left; exact (BRS _ _ B S)| |].
    + right. exists s, s'. split; [exact B|]. split; [exact L|]. split; [constructor|]. split; [exact (last_closing _ _ L)|apply frame_refl].
    + exfalso. exact (base_open _ B C).
  - right. exists s1, s2. destruct (closing_stays _ _ S C) as (C' & F'). split; [exact B|]. split; [exact L|]. split; [exact (TS _ _ _ T S)|]. split; [exact C'|exact (frame_trans _ _ _ F F')].
Qed.
(** The last response in numbers: it answers the request that comes behind
    those that were read whole; it is given whole; and it is the last. *)
Theorem last_at s1 s2 : last s1 s2 -> exists e o, s_cur s1 = Some o /\ o_left o = true /\ o_hand o = false /\ o_sent o = false /\ s_ctl s1 = c0 /\ s_shut s1 = false /\ s_shut s2 = false /\
  s_resp s2 = s_resp s1 ++ [e] /\ e_no e = length (s_lives s1) /\ now s1 = length (s_lives s1) /\ e_final e = true /\ e_upto e = Whole /\ s_lives s2 = s_lives s1 /\ s_got s2 = s_got s1 /\ s_octs s2 = s_octs s1 /\ s_wire s2 = s_wire s1.
Proof. intros L. destruct L; do 2 eexists; (split; [reflexivity|]); cbn; repeat split. Qed.

(** ** Facts and octets *)
Lemma last_onward s s' : last s s' -> Onward s s'.
Proof. intros L. destruct L; (split; [unfold begun|..|apply resp_more]); cbn [s_cur s_lives s_got s_wire s_octs s_resp o_left o_beg o_tb]; auto using more_refl, more_app. Qed.
Theorem wide_onward s s' : wide s s' -> Onward s s'.
Proof.
  intros [B|L|a b C _ _ _ _ ->]; [destruct (Base _ _ B) as [S|(h & b & u & A)]; [exact (side_onward _ _ _ S)|exact (answer_onward _ _ _ _ _ A)]|exact (last_onward _ _ L)|].
  destruct s. split; [unfold begun|..|apply resp_more]; cbn; auto using more_refl, more_app.
Qed.
Theorem wide_grows : Grows wide (ngx_says (cd_mem cd)).
Proof. intros s s' f S. exact (onward_grows _ _ _ _ (wide_onward _ _ S)). Qed.
Lemma last_text s s' : last s s' -> Text s -> Text s'.
Proof.
  intros L (T & W). unfold Text, waits in *. destruct L; cbn [s_cur s_out s_wire s_resp o_rest o_sent] in *; specialize (W eq_refl); rewrite app_nil_r in W; subst out; rewrite texts_app, T, !app_nil_r; (split; [|discriminate]); unfold texts; cbn; rewrite app_nil_r; reflexivity.
Qed.
Theorem wide_text s : wide_run s -> texts (s_resp s) = s_wire s ++ waits s.
Proof.
  intros R. enough (Text s) by apply H. induction R as [|s s' _ IH [B|L|a b _ _ _ _ _ ->]]; [exact text0| |exact (last_text _ _ L IH)|exact IH].
  destruct (Base _ _ B) as [S|(h & b & u & A)]; [exact (side_text _ _ _ S IH)|exact (answer_text _ _ _ _ _ A IH)].
Qed.
End REFUSE.

(** ** The role *)
Lemma origin_base cd s s' : origin_step cd s s' -> side cd s s' \/ exists h b u, answer h b u s s'.
Proof. intros [S|h b m r A _ _ _]; eauto. Qed.
Definition nginx_wide (cd : code) : origin := Origin st (fun s => s = s0) (wide cd (origin_step cd)) down_port.
Theorem wide_old cd s s' : origin_step cd s s' -> wide cd (origin_step cd) s s'.
Proof. exact (WBase _ _ _ _). Qed.
Lemma base_origin cd s : base_run (origin_step cd) s <-> origin_run cd s.
Proof. split; induction 1; econstructor; eassumption. Qed.
(** The connection after a refusal: how many requests were read whole, that
    the last response is for the next one, and that no octet more counts. *)
Theorem refused_split cd s : wide_run cd (origin_step cd) s -> origin_run cd s \/
  exists s1 s2 e o, origin_run cd s1 /\ last cd s1 s2 /\ s_cur s1 = Some o /\ o_left o = true /\ o_hand o = false /\ tail cd (origin_step cd) s2 s /\ Closing s /\
    s_resp s = s_resp s1 ++ [e] /\ e_no e = length (s_lives s1) /\ e_final e = true /\ e_upto e = Whole /\ s_lives s = s_lives s1 /\ s_got s = s_got s1 /\ s_next s = s_next s2.
Proof.
  intros R. destruct (wide_split _ _ (origin_base cd) _ R) as [B|(s1 & s2 & B & L & T & C & F)]; [left; apply base_origin; exact B|right].
  destruct (last_at _ _ _ L) as (e & o & E1 & E2 & E3 & _ & _ & _ & _ & E4 & E5 & _ & E6 & E7 & E8 & E9 & _). exists s1, s2, e, o. rewrite (fr_resp _ _ F), (fr_lives _ _ F), (fr_got _ _ F), (fr_next _ _ F).
  apply base_origin in B. repeat (split; [assumption|]). reflexivity.
Qed.
