(** * ngx_http_process_request_headers: the properties of the ideal

    nginx/ngx_http_process_request_headers-ideal, read off the iterations
    [its] that the contract's postcondition ([prh_post], tmo = 0) gives:
    [chain G S0 true its fin].  Each theorem below is one property; the
    contract itself carries pre-event (its precondition) and post-timeout
    (the tmo <> 0 branch of [prh_post]). *)

Require Import VST.floyd.proofauto.
Require Import VST.concurrency.ghosts.
From NginxFV Require Import SpecHost SpecHash SpecHeader VerifLib Props_header.
From NginxFV Require Import ngx_http_process_request_headers PrhCross PrhModel PrhDefs PrhLemmas
  PrhProps_lem.

(** The number of iterations that stored an element. *)
Definition nstored (its : list itr) : Z :=
  Zlength (filter (fun it => match i_el it with Some _ => true | None => false end) its).

(** What a log event prints, for the iteration that logged it. *)
Definition log_ok (G : gl) (it : itr) (e : ev) : Prop :=
  match e with
  | EvLog _ fmt (LAS s) =>
      (* the line skipped with ignore_invalid_headers: [a, d) of the line
         that ends with LF at k, inside the buffer *)
      (exists S2 k m1 a b c d, i_mid it = Some S2 /\ parse_of S2 = ODone k m1 /\
         fmt = g_gv G _ngx_fmt_invalid /\
         hns m1 = Some a /\ hne m1 = Some b /\ hvs m1 = Some c /\ hve m1 = Some d /\
         0 <= a < b /\ b < c <= d /\ d <= k /\ k < b_last (s_buf S2) /\
         s = sublist a d (b_bs (s_buf S2))) \/
      (* the too long line, from header_name_start, bounded by the end of
         the full buffer and NGX_MAX_ERROR_STR - 300 *)
      (exists a, fmt = g_gv G _ngx_fmt_too_long /\
         full (i_S it) /\ 0 <= a <= b_pos (s_buf (i_S it)) /\
         p_hns (s_pf (i_S it)) = offset_val a (b_base (s_buf (i_S it))) /\
         (st (s_m (i_S it)) <> SStart -> a = line_start (s_m (i_S it))) /\
         s = sublist a (a + Z.min (b_cap (s_buf (i_S it)) - a) MAX_ERR_LEN) (b_bs (s_buf (i_S it))))
  | EvLog _ fmt (LASX s x) =>
      (* NGX_HTTP_PARSE_INVALID_HEADER: [header_name_start, header_end) and
         the byte at header_end, all inside the buffer *)
      exists S2 m1 a d, i_mid it = Some S2 /\ parse_of S2 = OInval m1 /\
        fmt = g_gv G _ngx_fmt_invalid_x /\ hns m1 = Some a /\ hve m1 = Some d /\
        0 <= a <= d /\ d < b_last (s_buf S2) /\
        s = sublist a d (b_bs (s_buf S2)) /\ x = Byte.unsigned (Znth d (b_bs (s_buf S2)))
  | _ => True
  end.

Lemma chain_cnt G : forall pre its S a fin it post, chain G S a its fin ->
  its = pre ++ it :: post -> forall S2, i_mid it = Some S2 -> s_cnt S2 = s_cnt S + nstored pre.
Proof.
  induction pre as [|p0 pre IH]; intros its S a fin it post H -> S2 Hm; simpl in H.
  - destruct H as (E1 & E2 & Hok & _).
    destruct it as [Si ai e1 [S2'|] e2 el r]; unfold iter_ok in Hok; simpl in *; [|discriminate].
    injection Hm as ->. subst. destruct Hok as [Ha _].
    destruct (mid_eq _ _ _ _ _ Ha) as [E _]. unfold nstored. simpl. rewrite Zlength_nil. lia.
  - destruct H as (E1 & E2 & Hok & Hr).
    destruct (i_r p0) as [a' S' | S' | ] eqn:Er;
      try (destruct Hr as [Hx _]; destruct pre; discriminate).
    rewrite (IH _ S' a' fin it post Hr eq_refl S2 Hm).
    rewrite (iter_cnt G p0 a' S' Hok Er). subst S.
    unfold nstored. simpl filter. destruct (i_el p0); simpl; [rewrite Zlength_cons|]; lia.
Qed.

Section Props.
Variables (G : gl) (S0 : rs) (its : list itr) (fin : result).
Hypothesis Hch : chain G S0 true its fin.
Hypothesis Hs0 : sinv S0.

Lemma J0 : J S0 true.
Proof. split; [apply sinv_cnt0; exact Hs0 | discriminate]. Qed.

(** post-header: an accepted line ([skip] false, below max_headers, both
    allocations done) is stored once as [elt_of]: key at [a], length
    [b - a]; value at [c], length [d - c]; lowcase_key the name through
    tolower; hash the parser's hash (modulo 2^64).  The name and value
    bounds are the parser's ([final]).  Both are NUL-terminated in place:
    the buffer after is [nul_bufs]. *)
Theorem P_header : forall it E, In it its -> i_el it = Some E ->
  exists S2 k m1 p q a b c d,
    i_mid it = Some S2 /\ parse_of S2 = ODone k m1 /\ skip S2 m1 = false /\
    p <> nullval /\ q <> nullval /\ E = elt_of S2 m1 p q Vundef /\
    firstn 2 (i_e2 it) = [EvPush p; EvPnalloc q] /\
    hns m1 = Some a /\ hne m1 = Some b /\ hvs m1 = Some c /\ hve m1 = Some d /\
    0 <= a < b /\ b < c <= d /\ d <= k /\ k < b_last (s_buf S2) /\
    final (negb (c_au (s_cf S2) =? 0)) (bytes (b_bs (s_buf S2))) 0 k m1 /\
    e_lkb E = lowb (sublist a b (b_bs (s_buf S2))) /\ e_hash E = hsh m1 mod 2 ^ 64 /\
    (i_r it = RGone \/
     exists S' els0 nx, i_r it = RNext false S' /\
       b_bs (s_buf S') = nul_bufs S2 m1 /\ s_els S' = els0 ++ [elt_of S2 m1 p q nx] /\
       map (set_next nullval) els0 = map (set_next nullval) (s_els S2)).
Proof.
  intros it E Hin Hel.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  pose proof (chain_mid G its S0 true fin Hch J0 it) as Hmid.
  destruct it as [Si ai e1 [S2|] e2 el r]; unfold iter_ok in Hok; simpl in *.
  2: { destruct Hok as (_ & _ & _ & ->); discriminate. }
  destruct Hok as [Ha Hb]. subst el.
  destruct (Hmid S2 Hin eq_refl) as [Hs Hl].
  destruct (pb_some _ _ _ _ _ Hb) as (k & m1 & p & q & lv & Eo & Hsk & Hlt & Hp & Hq & HE & Hm & Ee).
  destruct (done_facts (set_cnt 0 S2) k m1 Hs Eo)
    as (a & b & c & d & Ea & Eb & Ec & Ed & Hab & Hbc & Hdk & Hk & Hf & _).
  cbn [set_cnt s_buf s_cf] in Hk, Hf.
  exists S2, k, m1, p, q, a, b, c, d. subst E.
  split; [reflexivity|]. split; [exact Eo|]. split; [exact Hsk|]. split; [exact Hp|].
  split; [exact Hq|]. split; [reflexivity|]. split; [subst e2; reflexivity|].
  do 4 (split; [assumption|]).
  split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hk|]. split; [exact Hf|].
  split; [unfold elt_of, name_of; simpl; rewrite Ea, Eb; reflexivity|].
  split; [reflexivity|].
  match type of Hm with context [find_val ?x ?y ?z] => destruct (find_val x y z) end;
    try (rewrite Hm; right;
         exists (stored_state (done_state S2 k m1) m1 lv (elt_of S2 m1 p q Vundef)), (s_els S2), Vundef;
         split; [reflexivity | split; [reflexivity | split; reflexivity]]).
  destruct Hm as (off & f & _ & [-> | (S1 & (els0' & nx & H' & C & -> & Em & _) & ->)]); [left; reflexivity|].
  right. eexists. exists els0', nx.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. exact Em.
Qed.

(** post-known: after it is stored, a line whose lowercased name is in the
    table is passed to its handler: nothing else is called after the two
    allocations, and the iteration ends as the handler's contract allows
    for that table entry ([hh_info]: its offset and handler), on the
    element just stored ([h_step], nginx/ngx_http_header_handler_pt-ideal
    post-ok), or with the request finalized or closed by the handler
    (post-error).  A line whose name is not in the table is only stored. *)
Theorem P_known : forall it E, In it its -> i_el it = Some E ->
  exists S2 k m1 p q lv, i_mid it = Some S2 /\ parse_of S2 = ODone k m1 /\
  i_e2 it = [EvPush p; EvPnalloc q] /\
  match find_val G (e_hash E) (e_lkb E) with
  | Vptr _ _ as hh => exists off f, hh_info (g_hh G) hh = Some (off, f) /\
      (i_r it = RGone \/
       exists S', h_step off (stored_state (done_state S2 k m1) m1 lv E) (s_els (done_state S2 k m1)) E S' /\
                  i_r it = RNext false S')
  | _ => i_r it = RNext false (stored_state (done_state S2 k m1) m1 lv E)
  end.
Proof.
  intros it E Hin Hel.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  destruct it as [Si ai e1 [S2|] e2 el r]; unfold iter_ok in Hok; simpl in *.
  2: { destruct Hok as (_ & _ & _ & ->); discriminate. }
  destruct Hok as [Ha Hb]. subst el.
  destruct (pb_some _ _ _ _ _ Hb) as (k & m1 & p & q & lv & Eo & Hsk & Hlt & Hp & Hq & HE & Hm & Ee).
  exists S2, k, m1, p, q, lv. split; [reflexivity|]. split; [exact Eo|]. split; [exact Ee|]. exact Hm.
Qed.

(** post-invalid-ignored: with ignore_invalid_headers on, a line the parser
    flagged invalid is logged and not stored. *)
Theorem P_invalid_ignored : forall it S2 k m1, In it its -> i_mid it = Some S2 ->
  parse_of S2 = ODone k m1 -> (exists z, inv m1 = Some z /\ z <> 0) -> c_ig (s_cf S2) <> 0 ->
  i_el it = None /\ ~ (exists p, In (EvPush p) (i_e2 it)) /\
  i_r it = RNext false (done_state S2 k m1).
Proof.
  intros it S2 k m1 Hin Hm Eo [z [Hz Hz0]] Hig.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  destruct it as [Si ai e1 [S2'|] e2 el r]; unfold iter_ok in Hok; simpl in *; [|discriminate].
  injection Hm as ->. destruct Hok as [Ha Hb].
  assert (Hsk : skip S2 m1 = true).
  { unfold skip. rewrite Hz. apply andb_true_intro. split; apply negb_true_iff, Z.eqb_neq; auto. }
  inversion Hb; subst; try po; try congruence.
  split; [reflexivity|]. split; [| reflexivity].
  intros [p0 Hp0]. simpl in Hp0. destruct Hp0 as [Hp0 | []]. discriminate.
Qed.

(** post-max-headers, weakened (nginx/ngx_http_process_request_headers-
    cex-max-headers-ignored): the count is of the lines accepted after the
    ignore_invalid_headers check.  When the lines stored before reach
    max_headers, the next accepted line is answered 494 and nothing is
    stored; below it, it is not. *)
Theorem P_max_headers : forall pre it post S2 k m1,
  its = pre ++ it :: post -> i_mid it = Some S2 -> parse_of S2 = ODone k m1 ->
  skip S2 m1 = false ->
  s_cnt S2 = s_cnt S0 + nstored pre /\
  (c_mx (s_cf S2) <= s_cnt S0 + nstored pre ->
     i_e2 it = [EvLog LOG_INFO (g_gv G _ngx_fmt_too_many) LA0; EvFinalize 494] /\
     i_el it = None /\ i_r it = RGone) /\
  (s_cnt S0 + nstored pre < c_mx (s_cf S2) -> ~ In (EvFinalize 494) (i_e2 it)).
Proof.
  intros pre it post S2 k m1 Eits Hm Eo Hsk.
  assert (Hin : In it its) by (subst its; apply in_or_app; right; left; reflexivity).
  assert (Hc : s_cnt S2 = s_cnt S0 + nstored pre)
    by exact (chain_cnt G pre its S0 true fin it post Hch Eits S2 Hm).
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  destruct it as [Si ai e1 [S2'|] e2 el r]; unfold iter_ok in Hok; simpl in *; [|discriminate].
  injection Hm as ->. destruct Hok as [Ha Hb].
  split; [exact Hc|]. rewrite <- Hc.
  split.
  - intro Hle. inversion Hb; subst; try po; try congruence; try lia.
    split; [reflexivity | split; reflexivity].
  - intro Hlt. inversion Hb; subst; try po; try congruence; try lia;
      intro Hx; simpl in Hx.
    + repeat (destruct Hx as [Hx|Hx]; [discriminate|]); contradiction.
    + repeat (destruct Hx as [Hx|Hx]; [discriminate|]); contradiction.
    + subst; simpl in Hx; repeat (destruct Hx as [Hx|Hx]; [discriminate|]); contradiction.
Qed.

(** post-too-large: when ngx_http_alloc_large_header_buffer declines
    (the line does not fit one large buffer, or none is free), the
    request is finalized with 494 and the iteration ends. *)
Theorem P_too_large : forall it b, In it its -> In (EvAlloc NGX_DECLINED b) (i_e1 it) ->
  exists e, i_e1 it = EvAlloc NGX_DECLINED (b_ptr (s_buf (i_S it))) :: e ++ [EvFinalize 494] /\
            i_mid it = None /\ i_r it = RGone.
Proof.
  intros it b Hin HD.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  destruct it as [Si ai e1 [S2|] e2 el r]; unfold iter_ok in Hok; simpl in *.
  - exfalso. destruct Hok as [Ha _]. destruct ai; [| destruct Ha as [-> _]; contradiction].
    destruct (pa_inr _ _ _ _ Ha) as (S1 & n & nb & e0 & Hpre & _ & _ & _ & ->).
    destruct Hpre as [(_ & -> & _) | (_ & _ & ->)]; simpl in HD;
      repeat (destruct HD as [HD|HD]; [discriminate HD || (injection HD; unfold NGX_OK, NGX_DECLINED; intros; lia) |]);
      contradiction.
  - destruct Hok as (-> & Hp & -> & ->). inversion Hp; subst.
    + exfalso. simpl in HD.
      repeat (destruct HD as [HD|HD]; [discriminate HD || (injection HD; unfold NGX_ERROR, NGX_DECLINED; intros; lia) |]);
      contradiction.
    + eexists. split; [reflexivity | split; reflexivity].
    + exfalso.
      match goal with Hpre : _ \/ _ |- _ =>
        destruct Hpre as [(_ & -> & _) | (_ & _ & ->)] end; simpl in HD;
      repeat (destruct HD as [HD|HD]; [discriminate HD || (injection HD; unfold NGX_OK, NGX_DECLINED; intros; lia) |]);
      contradiction.
Qed.

(** post-invalid-line: NGX_HTTP_PARSE_INVALID_HEADER -> finalized with 400. *)
Theorem P_invalid_line : forall it S2 m1, In it its -> i_mid it = Some S2 ->
  parse_of S2 = OInval m1 ->
  exists lg, i_e2 it = [lg; EvFinalize 400] /\ i_r it = RGone.
Proof.
  intros it S2 m1 Hin Hm Eo.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  destruct it as [Si ai e1 [S2'|] e2 el r]; unfold iter_ok in Hok; simpl in *; [|discriminate].
  injection Hm as ->. destruct Hok as [Ha Hb].
  inversion Hb; subst; try po; try congruence.
  eexists. split; reflexivity.
Qed.

(** post-log-bounds: every log event that prints bytes of the header
    buffer prints the bytes [log_ok] says. *)
Theorem P_log_bounds : forall it e, In it its -> In e (it_evs it) -> log_ok G it e.
Proof.
  intros it e Hin He.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  pose proof (chain_mid G its S0 true fin Hch J0 it) as Hmid.
  destruct it as [Si ai e1 [S2|] e2 el r]; unfold iter_ok, it_evs in *; simpl in *.
  - destruct Hok as [Ha Hb]. destruct (Hmid S2 Hin eq_refl) as [Hs Hl].
    apply in_app_or in He. destruct He as [He | He].
    + destruct ai; [| destruct Ha as [-> _]; contradiction].
      destruct (pa_inr _ _ _ _ Ha) as (S1 & n & nb & e0 & Hpre & _ & _ & _ & ->).
      destruct Hpre as [(_ & -> & _) | (_ & _ & ->)]; noLog He.
    + inversion Hb; subst.
      * (* skip *)
        simpl in He. destruct He as [<- | []]. left.
        match goal with Eo : parse_of _ = ODone ?k ?m1 |- _ =>
          destruct (done_facts (set_cnt 0 _) k m1 Hs Eo)
            as (a & b & c & d & Ea & Eb & Ec & Ed & Hab & Hbc & Hdk & Hk & _);
          exists S2, k, m1, a, b, c, d end.
        cbn [set_cnt s_buf] in Hk. rewrite Ea, Ed. simpl.
        repeat (split; [first [reflexivity | assumption | lia] |]). reflexivity.
      * noLog He.
      * noLog He.
      * noLog He.
      * apply in_app_or in He. destruct He as [He | He]; [noLog He|]. subst; noLog He.
      * apply in_app_or in He. destruct He as [He | He]; [noLog He|].
        match goal with |- context [if ?c then _ else _] => destruct c end; noLog He.
      * noLog He.
      * (* invalid *)
        simpl in He. destruct He as [<- | He]; [| noLog He].
        match goal with Eo : parse_of _ = OInval ?m1, Ea : hns ?m1 = Some ?a, Ed : hve ?m1 = Some ?d |- _ =>
          destruct (inval_facts (set_cnt 0 _) m1 Hs Eo) as (a' & d' & Ea' & Ed' & Had & Hdl);
          rewrite Ea in Ea'; rewrite Ed in Ed'; injection Ea' as <-; injection Ed' as <-;
          exists S2, m1, a, d end.
        cbn [set_cnt s_buf] in Hdl.
        repeat (split; [first [reflexivity | assumption | lia] |]). reflexivity.
  - destruct Hok as (-> & Hp & -> & ->). rewrite app_nil_r in He.
    inversion Hp; subst.
    + noLog He.
    + simpl in He. destruct He as [<- | He]; [exact I|].
      apply in_app_or in He. destruct He as [He | He]; [| noLog He].
      unfold decl_logs in He. destruct (eq_dec (p_hns (s_pf Si)) nullval) as [En | En].
      * noLog He.
      * simpl in He. destruct He as [<- | []]. right.
        match goal with Hd : _ = nullval \/ _ |- _ =>
          destruct Hd as [Hd | (Ha1 & Ha2)]; [contradiction|] end.
        match goal with |- exists a, _ /\ _ /\ _ /\ p_hns _ = offset_val a _ /\ _ =>
          match type of Ha2 with _ = offset_val ?a _ => exists a end end.
        repeat (split; [first [reflexivity | assumption | lia] |]). reflexivity.
    + apply in_app_or in He.
      match goal with Hpre : _ \/ _ |- _ =>
        destruct Hpre as [(_ & -> & _) | (_ & _ & ->)] end;
      (destruct He as [He | He]; noLog He).
Qed.

(** post-request-length: request_length grows by [k + 1 - line_start m1]
    for the line that ends with LF at [k], the empty line included, and
    by nothing else. *)
Theorem P_request_length : forall it S2, In it its -> i_mid it = Some S2 ->
  s_rl S2 = s_rl (i_S it) /\
  (forall k m1, parse_of S2 = ODone k m1 ->
     forall a' S', i_r it = RNext a' S' -> s_rl S' = s_rl S2 + (k + 1 - line_start m1)) /\
  (forall k m1, parse_of S2 = OHDone k m1 ->
     exists rc, hd (EvRunPosted) (i_e2 it) = EvProcHeader (s_rl S2 + (k + 1 - line_start m1)) rc) /\
  (forall m1, parse_of S2 = OAgain m1 ->
     forall a' S', i_r it = RNext a' S' -> s_rl S' = s_rl S2).
Proof.
  intros it S2 Hin Hm.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  destruct it as [Si ai e1 [S2'|] e2 el r]; unfold iter_ok in Hok; simpl in *; [|discriminate].
  injection Hm as ->. destruct Hok as [Ha Hb].
  split; [exact (proj2 (mid_eq _ _ _ _ _ Ha))|].
  split; [|split].
  - intros k m1 Eo a' S' Er. revert Er. inversion Hb; subst; intro Er; try po; try congruence; try discriminate.
    + injection Er as _ <-. reflexivity.
    + match goal with Hm : context [find_val G ?x ?y] |- _ => revert Hm end.
      match goal with |- context [find_val G ?x ?y] => destruct (find_val G x y) end; intro Hm;
      lazymatch type of Hm with
      | ex _ => destruct Hm as (off & f & _ & [Hr | (S1 & (els0' & nx & H' & C & -> & _) & Hr)]);
                [discriminate Hr|]; injection Hr as _ ->; reflexivity
      | _ => injection Hm as _ ->; reflexivity end.
  - intros k m1 Eo. inversion Hb; subst; try po; try congruence.
    eexists. reflexivity.
  - intros m1 Eo a' S' Er. revert Er. inversion Hb; subst; intro Er; try po; try congruence; try discriminate.
    injection Er as _ <-. reflexivity.
Qed.

(** post-done: after the empty line, ngx_http_process_request_header runs,
    then ngx_http_process_request iff it returned NGX_OK; the handler ends. *)
Theorem P_done : forall it S2 k m1, In it its -> i_mid it = Some S2 ->
  parse_of S2 = OHDone k m1 ->
  exists rc, i_e2 it = [EvProcHeader (s_rl S2 + (k + 1 - line_start m1)) rc] ++
                       (if rc =? 0 then [EvProcRequest] else []) /\ i_r it = RGone.
Proof.
  intros it S2 k m1 Hin Hm Eo.
  pose proof (chain_iter G its S0 true fin it Hch Hin) as Hok.
  destruct it as [Si ai e1 [S2'|] e2 el r]; unfold iter_ok in Hok; simpl in *; [|discriminate].
  injection Hm as ->. destruct Hok as [Ha Hb].
  inversion Hb; subst; try po; try congruence.
  eexists. split; reflexivity.
Qed.

End Props.

(** post-timeout: [prh_post] with [tmo <> 0]: the events are the log and
    ngx_http_close_request(r, 408), nothing is read. *)
Theorem P_timeout P G S0 l g tmo : tmo <> 0 ->
  prh_post P G S0 l g tmo =
    EX cv : reptype tconn,
    data_at (g_sh G) tev (g_c G, vi tmo) (g_rev G) * frame_rep P G *
    ghost_var gsh1 (l ++ [EvLog LOG_INFO (g_gv G _ngx_fmt_timed_out) LA0; EvClose 408]) g * RW P g *
    data_at Tsh tconn cv (g_c G) * (EX C : cf, srv_rep G C).
Proof. intro H. unfold prh_post. rewrite (proj2 (Z.eqb_neq tmo 0) H). reflexivity. Qed.
