(** The executable HTTP/2 domain uses the HF frame, stream, compression,
    message and flow checks. The send and receive proofs are separate:
    an incoming block can refer to any earlier block on any stream. *)
From Stdlib Require Import List Bool Arith Lia ZArith Strings.String.
From FvHttp Require Import Bytes Spec H2Wire H2Frame H2State H2Flow H2Settings
  H2Send H2Msg H2Enc H2Resp Hpack RefH2.
Import ListNotations.
Local Abbreviation length := List.length.
Local Abbreviation B := list_byte_of_string.
Local Open Scope nat_scope.

Lemma frames_same fs gs : frames_eqb fs gs = true <-> fs = gs.
Proof.
  revert gs. induction fs as [|[a b c d] fs IH]; intros [|[i j k l] gs]; try (split; discriminate).
  - split; reflexivity.
  - cbn [frames_eqb]. unfold frame_eqb. cbn [f_type f_flags f_sid f_payload].
    rewrite !andb_true_iff,!Nat.eqb_eq,bytes_eqb_eq,IH. split; [intros [[[[-> ->] ->] ->] ->]|intros H; inversion H]; auto 8.
Qed.

Definition sent_frames r fs w :=
  frames h2_limit w = WOk fs /\ scan (ss_max_frame (ss0 r)) CNone fs = (fs,[],None) /\
  w = flat_map h2_wire fs.
Theorem write_checked r fs w : h2_write r fs = Some w -> sent_frames r fs w.
Proof.
  unfold h2_write. destruct (send_run_ok _ _ _ _) eqn:S; [|discriminate].
  destruct (frames _ _) as [gs| |] eqn:F; try discriminate.
  destruct (frames_eqb _ _) eqn:E; [|discriminate]. apply frames_same in E. subst gs.
  intros [= <-]. exact (conj F (conj (send_check_run_clean _ _ _ _ S) eq_refl)).
Qed.
Theorem emit_checked i fs b w : h2_emit i fs b = Some w ->
  sent_frames RServer (h2_block i fs b) w /\ hdecode p_std (hencode [] fs) = Some fs.
Proof.
  unfold h2_emit. destruct (forallb short fs) eqn:H; [|discriminate].
  intros E. split; [apply write_checked; assumption|apply hencode_roundtrip; assumption].
Qed.
Definition job_ok (j : h2_job) :=
  let '(m,a,p,b) := j in
  hdecode p_std (hencode [] (h2_fields j)) = Some (h2_fields j) /\
  H2Msg.accept mp_strictest (h2_fields j) (h2_data b) [] =
    Some (mkH2Req m http_s (Some a) p [] b []).
Lemma job_checked j : h2_allowed j = true -> job_ok j.
Proof.
  destruct j as [[[m a] p] b]. unfold h2_allowed,job_ok. rewrite !andb_true_iff.
  intros [[A F] _]. split; [now apply hencode_roundtrip|].
  unfold h2_fields. rewrite (emitted_request_accepted _ _ _ _ _ _ A).
  destruct b; cbn [h2_data List.concat]; rewrite ?app_nil_r; reflexivity.
Qed.
Theorem open_checked jobs x : h2_open jobs = Some x ->
  Forall job_ok jobs /\ 1 <= length jobs <= 32 /\
  exists w, x = emit_preface RClient [] ++ w /\ sent_frames RClient (h2_jobs jobs) w.
Proof.
  unfold h2_open. destruct (_ && _) eqn:D; [|discriminate].
  rewrite !andb_true_iff,!Nat.leb_le in D. destruct D as [[[L U] _] A].
  destruct (h2_write _ _) eqn:W; [|discriminate]. intros [= <-].
  split; [apply Forall_forall; intros j J; apply job_checked; apply (proj1 (forallb_forall _ _) A); exact J|].
  split; [auto|]. eexists; split; [reflexivity|exact (write_checked _ _ _ W)].
Qed.

Lemma collected {A B'} (f : A -> option B') xs ys : h2_map f xs = Some ys <->
  Forall2 (fun x y => f x = Some y) xs ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys; split.
  - intros [= <-]. constructor.
  - intros H. inversion H. reflexivity.
  - cbn [h2_map]. destruct (f x) eqn:U; destruct (h2_map f xs) eqn:E; try discriminate.
    intros [= <-]. constructor; [assumption|apply IH; reflexivity].
  - intros H. inversion H; subst. cbn [h2_map]. rewrite H2, (proj2 (IH _) H4). reflexivity.
Qed.

Definition clean_scan r jobs x gs :=
  exists y fs c out,
  h2_prefix r x = Some y /\ frames h2_limit y = WOk fs /\
  h2_first fs = true /\ forallb h2_supported fs = true /\
  scan H2Frame.no_max CNone fs = (gs,[],None) /\
  conn_run H2State.p_strict r 32 (h2_start r jobs) gs = (c,[],None) /\
  flow_run fp_tight (flow0 fp_tight) gs = (out,[],None).
Lemma scan_checked r jobs x gs : h2_scan r jobs x = Some gs <-> clean_scan r jobs x gs.
Proof.
  unfold h2_scan,clean_scan. split.
  - destruct (h2_prefix _ _) as [y|] eqn:Y; [|discriminate].
    destruct (frames _ _) as [fs| |] eqn:F; try discriminate.
    destruct (_ && _) eqn:B0; [|discriminate]. apply andb_true_iff in B0 as [A B1].
    destruct (scan _ _ _) as [[u [|]] [|]] eqn:S; try discriminate.
    destruct (conn_run _ _ _ _ _) as [[c [|]] [|]] eqn:C; try discriminate.
    destruct (flow_run _ _ _) as [[out [|]] [|]] eqn:D; try discriminate.
    intros [= <-]. exists y,fs,c,out. auto 10.
  - intros (y & fs & c & out & Y & F & A & B0 & S & C & D). rewrite Y,F,A,B0,S,C,D. reflexivity.
Qed.

Definition message_at {A} (a : nat -> list field * list bytes * list field -> option A) us hs i (p : nat*A) :=
  exists m hd tr,
    fst p = i /\ assemble i us = AOk m /\
    map snd (filter (fun h => fst h =? i) hs) =
      hd :: (match m_trailer m with None => [] | Some _ => [tr] end) /\
    (m_trailer m = None -> tr = []) /\ a i (hd,m_data m,tr) = Some (snd p).

Lemma parse_checked {A} (a : nat -> list field * list bytes * list field -> option A) us hs i p :
  h2_parse a us hs i = Some p <-> message_at a us hs i p.
Proof.
  unfold h2_parse,h2_message,message_at. split.
  - destruct (assemble _ _) as [m| | |] eqn:M; try discriminate.
    destruct (map snd _) as [|hd [|tr [|u us']]] eqn:F; try discriminate.
    + destruct (m_trailer m) eqn:T; [discriminate|].
      destruct (a _ _) eqn:E; [|discriminate]. intros [= <-]. exists m,hd,[].
      rewrite T. repeat split; auto.
    + destruct (m_trailer m) eqn:T; [|discriminate].
      destruct (a _ _) eqn:E; [|discriminate]. intros [= <-]. exists m,hd,tr.
      rewrite T. repeat split; try discriminate; auto.
  - intros (m & hd & tr & I & M & F & T & E). rewrite M,F.
    destruct (m_trailer m); [|specialize (T eq_refl); subst tr]; rewrite E, <- I; destruct p; reflexivity.
Qed.

Definition received {A} r jobs (a : nat -> list field * list bytes * list field -> option A) x ack ps :=
  exists fs us hs st, clean_scan r jobs x fs /\ h2_acks s_default fs = Some ack /\
    glue true fs = GOk us /\
    run_st p_std (hstate0 p_std) (map b_raw (h2_blocks us)) = Some (hs,st) /\
    Forall2 (message_at a us (combine (map b_sid (h2_blocks us)) hs)) (h2_ends us) ps.

Theorem receive_exact {A} r jobs (a : nat -> list field * list bytes * list field -> option A) x ack ps :
  h2_receive r jobs a x = Some (ack,ps) <-> received r jobs a x ack ps.
Proof.
  unfold h2_receive,received,h2_decoded. split.
  - destruct (h2_scan _ _ _) as [fs|] eqn:S; [|discriminate].
    destruct (h2_acks _ _) eqn:C; [|discriminate].
    destruct (glue _ _) as [us| |] eqn:G; try discriminate.
    destruct (run_st _ _ _) as [[hs st]|] eqn:H; [|discriminate].
    destruct (h2_map _ _) eqn:L; [|discriminate]. intros [= <- <-].
    exists fs,us,hs,st. split; [apply scan_checked; assumption|].
    split; [assumption|]. split; [assumption|]. split; [assumption|].
    apply collected in L. clear -L. induction L; constructor; [apply parse_checked; assumption|assumption].
  - intros (fs & us & hs & st & S & C & G & H & L). apply scan_checked in S.
    rewrite S,C,G,H. enough (h2_map (h2_parse a us (combine (map b_sid (h2_blocks us)) hs)) (h2_ends us) = Some ps) as E by (rewrite E; reflexivity).
    apply collected. clear -L. induction L; constructor; [apply parse_checked; assumption|assumption].
Qed.

Definition answered (p : nat * h2req) w :=
  let '(i,q) := p in let '(st,b) := h2_result q in let fs := [st_ st] in
  h2_origin q = true /\
  (exists r, accept_resp mp_strictest (q_method q) fs (h2_data b) [] = Some r) /\
  sent_frames RServer (h2_block i fs b) w /\ hdecode p_std (hencode [] fs) = Some fs.
Lemma reply_checked p w : h2_reply p = Some w -> answered p w.
Proof.
  unfold answered,h2_reply. destruct p as [i q], (h2_result q) as [c b].
  destruct (h2_origin q) eqn:S; [|discriminate].
  destruct (accept_resp _ _ _ _ _) eqn:R; [|discriminate].
  intros E. split; [reflexivity|]. split; [eauto|apply emit_checked; exact E].
Qed.
Theorem serve_checked x ack y : h2_serve x = Some (ack,y) ->
  exists qs ws, received RServer [] h2_req x ack qs /\
    Forall2 answered qs ws /\ y = List.concat ws.
Proof.
  unfold h2_serve. destruct (h2_receive _ _ _ _) as [[a qs]|] eqn:E; [|discriminate].
  destruct (Nat.leb _ _); [|discriminate].
  destruct (h2_map _ _) as [ws|] eqn:F; [|discriminate]. intros [= <- <-].
  exists qs,ws. split; [now apply receive_exact|]. split; [|reflexivity].
  apply collected in F. clear -F. induction F; constructor; auto using reply_checked.
Qed.
Definition reported (p : nat * h2resp) (out : nat * nat * bytes) :=
  exists n, status_code (p_status (snd p)) = Some n /\ out = (fst p,n,p_body (snd p)).
Theorem read_checked jobs x ack out : h2_read jobs x = Some (ack,out) ->
  exists rs, received RClient jobs (h2_rsp jobs) x ack rs /\ Forall2 reported rs out.
Proof.
  unfold h2_read. destruct (h2_receive _ _ _ _) as [[a rs]|] eqn:E; [|discriminate].
  destruct (h2_map _ _) as [ys|] eqn:F; [|discriminate]. intros [= <- <-].
  exists rs. split; [now apply receive_exact|].
  apply collected in F. clear -F. induction F; constructor; auto.
  unfold reported,h2_report in *. destruct (status_code _) eqn:T; [|discriminate].
  injection H as <-. eauto.
Qed.

Theorem request_checked i fs d tr q : h2_req i (fs,d,tr) = Some q ->
  H2Msg.accept mp_strictest fs d tr = Some q /\
  path_ok_for (q_method q) (q_path q) = true /\ is_connect fs = false.
Proof.
  unfold h2_req. destruct (H2Msg.accept _ _ _ _) as [a|] eqn:A; [|discriminate].
  destruct (_ && _) eqn:P; [|discriminate]. intros [= <-].
  apply andb_true_iff in P as [T C]. apply negb_true_iff in C. auto.
Qed.

(** No complete frame sequence with complete continuation groups is
    lost at the incremental boundary. Incomplete suffixes may stay in
    the caller's buffer, but cannot make the decoder consume extra data. *)
Fixpoint blocks_complete cs fs :=
  match fs with
  | [] => match cs with CNone => true | _ => false end
  | f::gs => match cont_step cs f with
             | Some t => blocks_complete t gs | None => false end
  end.
Lemma cut_complete fuel x fs cs used safe :
  frames_fuel h2_limit fuel x = WOk fs -> blocks_complete cs fs = true ->
  (cs = CNone -> safe = used) ->
  h2_cut fuel cs used safe x = Some (used + length x).
Proof.
  revert x fs cs used safe. induction fuel as [|fuel IH]; intros x fs cs used safe H; [discriminate|].
  destruct x as [|a x].
  - injection H as <-. destruct cs; [|discriminate].
    intros _ E. rewrite (E eq_refl). cbn [h2_cut length]. rewrite Nat.add_0_r. reflexivity.
  - destruct x as [|b [|c [|t [|f [|i [|j [|k [|l x]]]]]]]]; try discriminate.
    cbn [h2_cut frames_fuel] in H |- *.
    destruct (h2_limit _) eqn:L; [|discriminate].
    destruct (H2Wire.take _ _) as [[pl y]|] eqn:T; [|discriminate].
    destruct (frames_fuel _ _ _) as [gs| |] eqn:F; try discriminate.
    injection H as <-. cbn [blocks_complete].
    destruct (cont_step _ _) as [next|] eqn:C; [|discriminate]. intros B0 _.
    rewrite (IH y gs next (used + (9 + be24 a b c)) (match next with CNone => used + (9 + be24 a b c) | _ => safe end) F B0 ltac:(intros ->; reflexivity)).
    destruct (take_length _ _ _ _ T) as [P ->]. cbn [length]. rewrite length_app,P. f_equal. lia.
Qed.
Theorem prefix_complete r x y fs :
  h2_incoming r x = Some y -> frames h2_limit y = WOk fs ->
  blocks_complete CNone fs = true -> h2_prefix r x = Some y.
Proof.
  intros E F C. unfold h2_prefix. rewrite E,(cut_complete _ _ _ _ 0 0 F C ltac:(auto)).
  cbn [option_map Nat.add]. rewrite firstn_all. reflexivity.
Qed.
Theorem buffered_prefix r x y :
  h2_prefix r x = Some y ->
  exists input tail, h2_incoming r x = Some input /\ input = y ++ tail.
Proof.
  unfold h2_prefix. destruct (h2_incoming _ _) as [u|]; [|discriminate].
  destruct (h2_cut _ _ _ _ _) as [n|]; [|discriminate]. intros [= <-].
  exists u,(skipn n u). split; [reflexivity|symmetry; apply firstn_skipn].
Qed.

Definition well_hosted a := HFResource.AuthOk (HFResource.parse_auth a) /\
  HFResource.a_host (HFResource.parse_auth a) <> [] /\
  HFResource.a_user (HFResource.parse_auth a) = None.
Lemma site_checked a : h2_site a = true -> well_hosted a.
Proof.
  unfold h2_site,well_hosted. rewrite !andb_true_iff. intros [[A N] U].
  apply Abnf.matchb_spec,HFResource.authority_iff in A. split; [assumption|]. split.
  - intros E. rewrite E in N. discriminate.
  - destruct (HFResource.a_user _); [discriminate|reflexivity].
Qed.
Theorem service_checked i q w : h2_reply (i,q) = Some w ->
  q_scheme q = http_s /\ exists a, q_authority q = Some a /\ well_hosted a.
Proof.
  intros E. pose proof (reply_checked _ _ E) as A. unfold answered in A.
  destruct (h2_result q). destruct A as [D _]. unfold h2_origin in D.
  apply andb_true_iff in D as [M H]. split; [now apply bytes_eqb_eq|].
  destruct (q_authority q) as [a|]; [exists a; split; [reflexivity|now apply site_checked]|discriminate].
Qed.
Theorem target_checked m a p b : h2_allowed (m,a,p,b) = true ->
  well_hosted a /\ path_ok_for m p = true.
Proof.
  unfold h2_allowed. rewrite !andb_true_iff. intros [_ [[P S] _]]. split; [now apply site_checked|assumption].
Qed.
