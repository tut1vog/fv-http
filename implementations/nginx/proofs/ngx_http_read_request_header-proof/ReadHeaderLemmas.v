(** * ngx_http_read_request_header: the postcondition on each path

    Pure lemmas, one per way the function returns: given what the callees
    recorded on that path, the five postconditions of the contract hold. *)
Require Import VST.floyd.proofauto.
From NginxFV Require Import ngx_http_read_request_header SpecReadHeader.

(** The state after the first step (rev not ready, or recv called), as the
    proof carries it to [if (n == NGX_AGAIN)]. *)
Definition step1 (F : fx) (q : rq) (n : Z) (pre : list ev) (q1 : rq) : Prop :=
  (q_rdy q = 0 /\ n = NGX_AGAIN /\ pre = [] /\ q1 = q) \/
  (q_rdy q = 1 /\ exists out rdy ts,
     pre = [EvRecv (f_c F) (rbuf F q) (rsize F q) n out rdy ts] /\
     q1 = after_recv q out rdy ts /\
     (n = NGX_AGAIN \/ n = NGX_ERROR \/ n = 0 \/ 1 <= n <= rsize F q) /\
     Zlength out = rsize F q /\
     (0 < n -> exists bs : list byte, sublist 0 n out = map Vubyte bs) /\
     flag rdy /\ flag ts).

Definition all_posts F t gv q res tr' q' :=
  post_pending F q res tr' q' /\ post_read F q res tr' q' /\
  post_again F t q res tr' q' /\ post_closed F gv q res tr' /\
  post_result res q'.

Ltac inj := repeat match goal with
  | H : _ :: _ = _ :: _ |- _ => injection H; clear H; intros; subst
  | H : [] = _ :: _ |- _ => discriminate H
  | H : _ :: _ = [] |- _ => discriminate H
  end.

Lemma path_pending F t gv q :
  q_pos q < q_last q -> all_posts F t gv q (q_last q - q_pos q) [] q.
Proof.
  intro H. unfold all_posts, post_pending, post_read, post_again, post_closed, post_result.
  repeat split; intros; try lia.
Qed.

(** NGX_AGAIN reached: the timer, the read event, then NGX_AGAIN or close. *)
Lemma path_again F t gv q pre q1 rc res q' :
  q_pos q = q_last q -> step1 F q NGX_AGAIN pre q1 -> flag (q_ts q1) ->
  res = (if rc =? NGX_OK then NGX_AGAIN else NGX_ERROR) ->
  (rc = NGX_OK -> q' = set_ts 1 q1) ->
  all_posts F t gv q res
    (pre ++ (if q_ts q1 =? 0 then [EvAddTimer (f_rev F) t] else []) ++
     [EvHandleRead (f_rev F) 0 rc] ++
     (if rc =? NGX_OK then [] else [EvClose F 500 (set_ts 1 q1)])) q'.
Proof.
  intros Hpl Hs Hts Hres Hq'.
  unfold all_posts, post_pending, post_read, post_again, post_closed, post_result.
  split; [|split; [|split; [|split]]].
  - intro; lia.
  - intros _ Hr. destruct Hs as [(Hr0 & _) | (_ & out & rdy & ts & -> & _)]; [lia|].
    do 5 eexists. split; [reflexivity|]. intro; unfold NGX_AGAIN in *; lia.
  - intros _ pre' q1' rest' Hs' Htr.
    exists rc.
    destruct Hs as [(Hr0 & _ & -> & ->) | (Hr1 & out & rdy & ts & -> & -> & _)];
    destruct Hs' as [(Hr0' & -> & ->) | (Hr1' & out' & rdy' & ts' & -> & -> )];
    try lia.
    + simpl in Htr. subst rest'. auto.
    + simpl in Htr. inj. auto.
  - intros _ Hr n out rdy ts rest Htr Hn.
    destruct Hs as [(Hr0 & _) | (_ & out' & rdy' & ts' & -> & _)]; [lia|].
    simpl in Htr. inj. unfold NGX_AGAIN, NGX_ERROR in *. lia.
  - subst res. destruct (rc =? NGX_OK); [left|right;left]; reflexivity.
Qed.

(** recv returned 0 or NGX_ERROR. *)
Lemma path_closed F t gv q pre q1 n lg :
  q_pos q = q_last q -> step1 F q n pre q1 -> (n = 0 \/ n = NGX_ERROR) ->
  forall out rdy ts, pre = [EvRecv (f_c F) (rbuf F q) (rsize F q) n out rdy ts] ->
  q1 = after_recv q out rdy ts ->
  lg = (if andb (n =? 0) (NGX_LOG_INFO <=? f_lvl F)
        then [EvLog NGX_LOG_INFO (f_lg F) 0 (gv _ngx_rrh_fmt_closed)] else []) ->
  all_posts F t gv q NGX_ERROR
    (pre ++ lg ++ [EvFinalize F 400
                     (RQ 1 rdy ts (gv _ngx_rrh_action) (q_pos q) (q_last q)
                         (sublist 0 (q_last q) (q_cts q) ++ out))]) q.
Proof.
  intros Hpl Hs Hn out rdy ts Hpre Hq1 Hlg.
  assert (Hr1 : q_rdy q = 1).
  { destruct Hs as [(_ & Hn' & _) | (Hr & _)]; auto. unfold NGX_AGAIN, NGX_ERROR in *; lia. }
  subst pre.
  unfold all_posts, post_pending, post_read, post_again, post_closed, post_result.
  split; [|split; [|split; [|split]]].
  - intro; lia.
  - intros _ _. do 5 eexists. split; [reflexivity|]. intro; unfold NGX_ERROR in *; lia.
  - intros _ pre' q1' rest' Hs' Htr.
    destruct Hs' as [(Hr0' & _) | (_ & out' & rdy' & ts' & -> & _)]; [lia|].
    simpl in Htr. inj. unfold NGX_AGAIN, NGX_ERROR in *; lia.
  - intros _ _ n' out' rdy' ts' rest Htr _. simpl in Htr. inj. auto.
  - right; left; reflexivity.
Qed.

(** recv returned n > 0. *)
Lemma path_read F t gv q pre q1 n :
  q_pos q = q_last q -> step1 F q n pre q1 -> 0 < n ->
  forall out rdy ts, pre = [EvRecv (f_c F) (rbuf F q) (rsize F q) n out rdy ts] ->
  q1 = after_recv q out rdy ts ->
  Zlength (q_cts q) = f_cap F -> q_last q <= f_cap F -> 0 <= q_pos q ->
  all_posts F t gv q n pre
    (RQ (q_err q) rdy ts (q_act q) (q_pos q) (q_last q + n)
        (sublist 0 (q_last q) (q_cts q) ++ out)).
Proof.
  intros Hpl Hs Hn out rdy ts Hpre Hq1 Hlen Hl Hp.
  assert (Hr1 : q_rdy q = 1 /\ Zlength out = rsize F q /\ n <= rsize F q /\
                exists bs : list byte, sublist 0 n out = map Vubyte bs).
  { destruct Hs as [(_ & Hn' & _) | (Hr & out' & rdy' & ts' & Hpre' & _ & Hrange & Hz & Hbs & _)].
    - unfold NGX_AGAIN in *; lia.
    - subst pre. inj.
      refine (conj Hr (conj Hz (conj _ (Hbs Hn)))).
      unfold NGX_AGAIN, NGX_ERROR in *; lia. }
  destruct Hr1 as (Hr1 & Hz & Hns & bs & Hbs).
  unfold rsize in *.
  subst pre.
  unfold all_posts, post_pending, post_read, post_again, post_closed, post_result.
  split; [|split; [|split; [|split]]].
  - intro; lia.
  - intros _ _. do 5 eexists. split; [reflexivity|]. intros _.
    simpl. repeat split; auto; try lia.
    + rewrite sublist_app1; autorewrite with sublist; auto; lia.
    + exists bs. rewrite sublist_app2; autorewrite with sublist; try lia.
      replace (q_last q - q_last q) with 0 by lia.
      replace (q_last q + n - q_last q) with n by lia. auto.
  - intros _ pre' q1' rest' Hs' Htr.
    destruct Hs' as [(Hr0' & _) | (_ & out' & rdy' & ts' & -> & _)]; [lia|].
    simpl in Htr. inj. unfold NGX_AGAIN in *; lia.
  - intros _ _ n' out' rdy' ts' rest Htr Hn'. simpl in Htr. inj.
    unfold NGX_ERROR in *; lia.
  - right; right. simpl. lia.
Qed.

Lemma step1_range F q n pre q1 :
  step1 F q n pre q1 -> rsize F q <= Int64.max_signed ->
  Int64.min_signed <= n <= Int64.max_signed.
Proof.
  intros [(_ & -> & _) | (_ & out & rdy & ts & _ & _ & Hn & _)] Hs;
  unfold NGX_AGAIN, NGX_ERROR in *; rep_lia.
Qed.
