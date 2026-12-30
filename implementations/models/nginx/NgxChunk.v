(** * DELTA63, DELTA64: a chunked body in the life of a request

    [NgxSide] leaves out one thing on purpose: a request whose body has
    chunked coding.  Here are its steps, beside those of [NgxSide] and on the
    same state, so that nothing of the old model changes.

    [chunk]: the handler gets a request with a chunked body; the reader, or
    the discarder, goes on in it, call by call ([SpecBodyCaller.KStep]); it
    waits for more; it refuses the body; and the connection is kept with what
    was read behind the body.  All other steps (the call of the reader, the
    end of the body, a failed read, the response, the finalization, the
    lingering close, the close) are those of [NgxSide]: they do not look at
    the form of the body.

    Where it comes from (ngx_http_request_body.c, 1.31.10, by reading):
    - ngx_http_request_body_chunked_filter: the content is at most
      client_max_body_size, 1 MiB by default, else 413 ([CutLarge]); the
      framing may not be more than eight times the content and 8 MiB, else 400
      ([CutFrames]); a malformed body gives 400 ([EBody]);
    - ngx_http_discard_request_body_filter: the same parser, no limits; the
      error counts as one of the connection if the discarder was called again
      later ([spoiled]);
    - ngx_http_copy_pipelined_header: what is in the buffer behind the body
      goes to the next request ([Behind]).

    [client]: every step that the client side of either role can take, up to
    the text of the responses.  What is proved of [client_run] holds of the
    origin and of the proxy.

    [nginx_body]: the origin with these steps.  [body_old]: each execution of
    the old model is one of it, with the same states ([DELTA69]).

    Outside: client_max_body_size and error_page other than by default;
    request_buffering off.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response H1Ser RSer.
From NginxFV Require SpecBodyEnd SpecChunked SpecBodyCaller.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxContent.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** One request *)
Definition in_chunks (s : cst) : Prop := exists c, c_ph s = PChunk c.
(** Where the reader stands, in either form of a body. *)
Definition place (s : cst) : Z := match c_ph s with PChunk c => stands_k c | _ => stands s end.
Lemma place_whole s : whole s -> place s = stands s. Proof. intros (w & p & o & E). unfold place. rewrite E. reflexivity. Qed.
Lemma place_length s : by_length s -> place s = stands s. Proof. unfold by_length, place. destruct (c_ph s); [tauto..| |tauto|reflexivity]; reflexivity. Qed.
(** client_max_body_size and the least of the overhead: 1 MiB. *)
Definition max_body : Z := 1048576.
Definition held_in (c : BSC.kcfg) : Z := Z.of_nat (length (BSC.k_out c)).
(** The reader takes content only of a chunk that fits, and ends only within
    the overhead.  [o] is where the body starts.  The discarder has no limit. *)
Definition within (h : how) (o : Z) (s s' : cst) : Prop := h = Processed -> match c_ph s, c_ph s' with
  | PChunk c, PChunk c' => BSC.k_out c' = BSC.k_out c \/ (held_in c + BSC.k_sz c <= max_body)%Z
  | PChunk c, PEnd (EAcc _ p x) => ((p - o) / 8 <= held_in c + max_body)%Z | _, _ => True end.
(** Why the reader ends in the middle. *)
Inductive refuses_body (h : how) (o : Z) (c : BSC.kcfg) : ending -> nat -> Prop :=
| CutBad sz : BSC.kcall c = CK.OInval sz -> refuses_body h o c (EBody (BSC.k_w c)) 400
| CutLarge k q sz : h = Processed -> BSC.kcall c = CK.OEnd CK.NGX_OK k q sz -> (max_body - held_in c < sz)%Z -> refuses_body h o c (EEarly (BSC.k_w c) CutAfter) 413
| CutFrames e : h = Processed -> (e = stands_k c \/ exists kb sz, BSC.kcall c = CK.ODone kb sz /\ e = (BSC.k_d c + kb + 1)%Z) -> (held_in c + max_body < (e - o) / 8)%Z -> refuses_body h o c (EEarly (BSC.k_w c) CutAfter) 400.
(** The discarder that finds the error later ends the connection with it. *)
Definition spoiled (k : ctl) : ctl := if k_disc k then gone k else ended k.
(** What the next request starts with: the octets behind the body. *)
Definition Behind (CR : SE.copied -> Prop) (s : cst) (x : SE.kept) : Prop :=
  exists cr, CR cr /\ SE.cp_hand cr = SE.kp_hand x /\ SE.cp_unread cr ++ SE.cp_extra cr = skipn (Z.to_nat (place s)) (got (c_ph s)).

(** ** The steps *)
Section CHUNK.
Variable cd : code.
Local Abbreviation Step := (CStep (cd_conf cd) (cd_host cd) (cd_hand cd) (cd_disp cd) (cd_prh cd) (cd_keep cd)).
Local Abbreviation K0 := (cd_mem cd).
Inductive chunk : st -> st -> Prop :=
(* ngx_http_handler *)
| CHandler h i q lh tr lf sn rs mo kp bg at0 tb nx out g w t k ls E F r : let s := St (PClose h i) q lh tr in let s' := St (body_of q h i) (with_keep q r) lh (tr ++ [CaClose]) in
    cd_keep cd (Q.ka_of q) r -> Q.rq_ch q = 1%Z -> k = c0 ->
    chunk (N (Some (Obj s false lf sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj s' true lf sn rs mo (negb (r =? 0)%Z) bg (Some s) tb)) nx out false g w t c1 ls E F)
(* the reader or the discarder goes on, up to the end of the body *)
| CBody s s' sn rs mo kp bg at0 tb nx out g w t k ls E F d : Step s s' -> got (c_ph s') = got (c_ph s) ++ d -> in_chunks s -> in_chunks s' \/ whole s' -> within (way k) (stands at0) s s' -> at_work k ->
    chunk (N (Some (Obj s true true sn rs mo kp bg (Some at0) tb)) nx out false g w t k ls E F)
      (N (Some (Obj s' true true sn rs mo kp bg (Some at0) tb)) nx out false (g ++ d) w t k ls E (F ++ came (Z.of_nat (length (got (c_ph s)))) (Z.of_nat (length (got (c_ph s')))) ++ took (length ls) (way k) (place s) (place s')))
| CWait c q lh tr hd lf sn rs mo kp bg at0 tb nx out g w t k ls E F h kb q1 sz : BSC.kcall c = CK.OEnd CK.NGX_AGAIN kb q1 sz -> k_call k = Inside h ->
    chunk (N (Some (Obj (St (PChunk c) q lh tr) hd lf sn rs mo kp bg at0 tb)) nx out false g w t k ls E F) (N (Some (Obj (St (PChunk c) q lh tr) hd lf sn rs mo kp bg at0 tb)) nx out false g w t (again k h) ls E F)
(* it refuses the body: nothing of it is read any more *)
| CRefuse c e z q lh tr sn rs mo kp bg at0 tb nx out g w t k ls E F : refuses_body (way k) (stands at0) c e z -> at_work k ->
    chunk (N (Some (Obj (St (PChunk c) q lh tr) true true sn rs mo kp bg (Some at0) tb)) nx out false g w t k ls E F)
      (N (Some (Obj (St (PEnd e) q lh tr) true true sn rs mo false bg (Some at0) tb)) nx out false g w t (spoiled k) ls E F)
(* ngx_http_set_keepalive behind a chunked body *)
| CKeep s bg at0 tb nx g w t k ls E F x : Q.rq_ch (c_rq at0) = 1%Z -> Behind (cd_late cd) s x -> k_end k = true -> k_gone k = false -> k_read k = false -> k_ling k = false ->
    chunk (N (Some (Obj s true false true [] false true bg (Some at0) tb)) nx [] false g w t k ls E F) (N None (Some x) [] false g w t c0 ls E (F ++ [Kept (pred (length ls))])).
(** Each is a step that the caller has. *)
Theorem refuses_body_step h o c e z q lh tr : refuses_body h o c e z -> Step (St (PChunk c) q lh tr) (St (PEnd e) q lh tr) /\ got (PEnd e) = BSC.k_w c /\ (forall w p x, e <> EAcc w p x) /\ 400 <= z.
Proof.
  intros R. destruct R as [sz E|k q1 sz _ E _|e _ _ _]; (split; [|split; [reflexivity|split; [discriminate|lia]]]).
  - exact (SChunkBad _ _ _ _ _ _ c sz q lh tr E).
  - exact (SEarly _ _ _ _ _ _ (PChunk c) CutAfter q lh tr eq_refl).
  - exact (SEarly _ _ _ _ _ _ (PChunk c) CutAfter q lh tr eq_refl).
Qed.
(** The handler's first state, in place. *)
Lemma chunk_first q h i : Q.rq_ch q = 1%Z -> body_of q h i = PChunk (BSC.KC (HSC.h_w h) (HSC.h_d h) (i + 1) CK.CStart 0 []).
Proof. intros E. unfold body_of. rewrite E. reflexivity. Qed.
(** The steps of the reader in chunks, one by one. *)
Lemma chunk_inv s s' : Step s s' -> in_chunks s -> in_chunks s' \/ whole s' -> exists c, c_ph s = PChunk c /\ c_rq s' = c_rq s /\ c_ls s' = c_ls s /\
  ((exists c', c_ph s' = PChunk c' /\ BSC.KStep c c') \/ (exists kb sz, BSC.kcall c = CK.ODone kb sz /\ c_ph s' = PEnd (EAcc (BSC.k_w c) (BSC.k_d c + kb + 1) (BSC.k_out c)))).
Proof.
  intros S (c & E) W. destruct S; cbn [c_ph c_rq c_ls] in *; try discriminate E.
  - injection E as ->. eauto 10.
  - injection E as ->. eauto 10.
  - exfalso. destruct W as [(? & W)|(? & ? & ? & W)]; discriminate W.
  - subst p. exfalso. destruct W as [(? & W)|(? & ? & ? & W)]; discriminate W.
Qed.

(** ** What the steps leave as it was *)
Lemma chunk_onward s s' : chunk s s' -> Onward s s'.
Proof. intros S. destruct S; (split; [unfold begun|..|apply resp_more]); cbn [s_cur s_lives s_got s_wire s_octs s_resp o_left o_beg o_tb]; rewrite ?app_nil_r; auto using more_refl, more_app. Qed.
Lemma chunk_text s s' : chunk s s' -> Text s -> Text s'.
Proof. intros S (T & W). unfold Text, waits in *. destruct S; cbn [s_cur s_out s_wire s_resp o_rest o_sent] in *; auto. Qed.
Lemma chunk_still s s' : chunk s s' -> s_shut s = false /\ s_shut s' = false /\ s_resp s' = s_resp s /\ s_wire s' = s_wire s /\ s_lives s' = s_lives s /\ s_out s' = s_out s.
Proof. intros S. destruct S; auto 10. Qed.

(** ** The client side, whatever is answered *)
(** Nothing but the responses and the output changes; and keepalive can be
    given up. *)
Definition same_core (a b : obj) : Prop := o_c b = o_c a /\ o_hand b = o_hand a /\ o_left b = o_left a /\ o_beg b = o_beg a /\ o_at b = o_at a /\ o_tb b = o_tb a /\ (o_keep a = false -> o_keep b = false).
Record Same (n n' : st) : Prop := mkSame {
  sa_cur : exists o o', s_cur n = Some o /\ s_cur n' = Some o' /\ same_core o o'; sa_next : s_next n' = s_next n; sa_shut : s_shut n' = s_shut n; sa_got : s_got n' = s_got n; sa_ctl : s_ctl n' = s_ctl n;
  sa_lives : s_lives n' = s_lives n; sa_octs : s_octs n' = s_octs n }.
Inductive client (n n' : st) : Prop :=
| KSide : side cd n n' -> client n n'
| KChunk : chunk n n' -> client n n'
| KSame : Same n n' -> client n n'
| KLast : last cd n n' -> client n n'
| KDrain a b : Closing n -> s_shut n = false -> k_gone (s_ctl n) = false -> (a < b)%Z -> a = read_to n ->
    n' = N (s_cur n) (s_next n) (s_out n) false (s_got n) (s_wire n) (s_test n) (s_ctl n) (s_lives n) (s_resp n) (s_octs n ++ [Lost a b]) -> client n n'
(* the handler of a request without a version (the proxy has it) *)
| KNine s v kp bg at0 tb nx out g w t ls E F : c_ph s = PEnd (E09 v) -> n = N (Some (Obj s false true false [] false kp bg at0 tb)) nx out false g w t c0 ls E F ->
    n' = N (Some (Obj s true false false [] false false bg (Some s) tb)) nx out false g w t (ended (with_call c1 (Inside Processed))) (ls ++ [Life bg s s tb (K0 ++ g)]) E F -> client n n'.
Inductive client_run : st -> Prop := KR0 : client_run s0 | KRS s s' : client_run s -> client s s' -> client_run s'.
Lemma answer_same h b u n n' : answer h b u n n' -> Same n n'.
Proof. intros A. destruct A. split; try reflexivity. do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. repeat split; auto. Qed.
Lemma same_onward n n' : Same n n' -> More (begun n) (begun n') /\ More (s_lives n) (s_lives n') /\ More (s_got n) (s_got n') /\ More (s_octs n) (s_octs n').
Proof. intros [(o & o' & E & E' & (_ & _ & L & B & _ & T & _)) _ _ G _ Li Oc]. rewrite Li, G, Oc. unfold begun. rewrite E, E', L, B, T, Li. auto using more_refl. Qed.
Theorem client_onward n n' : client n n' -> More (begun n) (begun n') /\ More (s_lives n) (s_lives n') /\ More (s_got n) (s_got n') /\ More (s_octs n) (s_octs n').
Proof.
  intros [S|S|S|S|a b _ _ _ _ _ ->|s v kp bg at0 tb nx out g w t ls E F _ -> ->].
  - destruct (side_onward _ _ _ S). auto.
  - destruct (chunk_onward _ _ S). auto.
  - exact (same_onward _ _ S).
  - destruct (last_onward _ _ _ S). auto.
  - cbn. destruct n. unfold begun. cbn. auto using more_refl, more_app.
  - unfold begun. cbn. rewrite map_app, app_nil_r. auto using more_refl, more_app.
Qed.

(** ** The origin *)
(** The response to a body that was refused is the error, and no other. *)
Definition body_error (e : ending) (z : nat) : Prop := match e with EBody _ => z = 400 | EEarly _ CutAfter => z = 400 \/ z = 413 | _ => True end.
Definition Answers_error (s s' : st) : Prop := forall o e x, s_cur s = Some o -> o_hand o = true -> c_ph (o_c o) = PEnd e -> s_resp s' = s_resp s ++ [x] -> e_final x = true ->
  match e with EBody _ | EEarly _ _ => exists m r, e_text x = resp_text m r /\ body_error e (r_code r) /\ r_keep r = false | _ => True end.
Inductive body_step (s s' : st) : Prop :=
| BOld : wide cd (origin_step cd) s s' -> Answers_error s s' -> body_step s s'
| BChunk : chunk s s' -> body_step s s'.
Inductive body_run : st -> Prop := BdR0 : body_run s0 | BdRS s s' : body_run s -> body_step s s' -> body_run s'.
Definition nginx_body : origin := Origin st (fun s => s = s0) body_step down_port.
Theorem body_client s s' : body_step s s' -> client s s'.
Proof.
  intros [[S|L|a b C Sh G Lt Ea ->] _|S]; [|exact (KLast _ _ L)|exact (KDrain _ _ a b C Sh G Lt Ea eq_refl)|exact (KChunk _ _ S)].
  destruct (origin_base _ _ _ S) as [Sd|(h & b & u & A)]; [exact (KSide _ _ Sd)|exact (KSame _ _ (answer_same _ _ _ _ _ A))].
Qed.
Theorem body_client_run s : body_run s -> client_run s.
Proof. induction 1 as [|s s' _ IH S]; [constructor|exact (KRS _ _ IH (body_client _ _ S))]. Qed.
Theorem body_onward s s' : body_step s s' -> Onward s s'.
Proof. intros [S _|S]; [exact (wide_onward _ _ (origin_base cd) _ _ S)|exact (chunk_onward _ _ S)]. Qed.
Theorem body_grows : Grows body_step (ngx_says (cd_mem cd)).
Proof. intros s s' f S. exact (onward_grows _ _ _ _ (body_onward _ _ S)). Qed.
(** The octets on the connection are still a front part of the texts of the
    responses, in their order. *)
Theorem body_text s : body_run s -> texts (s_resp s) = s_wire s ++ waits s.
Proof.
  intros R. enough (Text s) by apply H. induction R as [|s s' _ IH [[S|L|a b _ _ _ _ _ ->] _|S]]; [exact text0| |exact (last_text _ _ _ L IH)|exact IH|exact (chunk_text _ _ S IH)].
  destruct (origin_base _ _ _ S) as [Sd|(h & b & u & A)]; [exact (side_text _ _ _ Sd IH)|exact (answer_text _ _ _ _ _ A IH)].
Qed.

(** ** The old executions *)
(** In them a request with a handler never ended short. *)
Definition Calm (s : st) : Prop := forall o, s_cur s = Some o -> o_hand o = true -> by_length (o_c o).
Lemma calm_side s s' : side cd s s' -> Calm s -> Calm s'.
Proof. intros S C o E H. destruct S; cbn [s_cur] in *; try discriminate E; try exact (C _ E H); try (injection E as <-); cbn [o_hand o_c] in *; try discriminate H; try exact (C _ eq_refl H); try exact (C _ eq_refl eq_refl); assumption. Qed.
Lemma calm_wide s s' : wide cd (origin_step cd) s s' -> Calm s -> Calm s'.
Proof.
  intros [S|L|a b _ _ _ _ _ ->] C; [|intros o E H; destruct L; cbn [s_cur] in E; injection E as <-; discriminate H|exact C].
  destruct (origin_base _ _ _ S) as [Sd|(h & b & u & A)]; [exact (calm_side _ _ Sd C)|]. intros o E H. destruct A. subst a. cbn [s_cur] in E. injection E as <-. exact (C _ eq_refl eq_refl).
Qed.
Lemma calm_run s : wide_run cd (origin_step cd) s -> Calm s.
Proof. induction 1 as [|s s' _ IH S]; [intros o E; discriminate E|exact (calm_wide _ _ S IH)]. Qed.
Lemma calm_fits s s' : Calm s -> Answers_error s s'.
Proof. intros C o e x E H P _ _. specialize (C _ E H). unfold by_length in C. rewrite P in C. destruct e; tauto. Qed.
Theorem body_old s : wide_run cd (origin_step cd) s -> body_run s.
Proof. induction 1 as [|s s' R IH S]; [constructor|]. exact (BdRS _ _ IH (BOld _ _ S (calm_fits _ _ (calm_run _ R)))). Qed.
(** Back: a run in which no step is new is an old one. *)
Theorem body_back s s' : body_step s s' -> wide cd (origin_step cd) s s' \/ chunk s s'.
Proof. intros [S _|S]; auto. Qed.
End CHUNK.
