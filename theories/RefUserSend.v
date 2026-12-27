(** What the client writes, as a request of [HFClientStream] and a plan of
    [HFExpect]: the header section and the octets after it, for the fixed
    content and for the chunked one. *)
From Stdlib Require Import Strings.String List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Server H1Ser ClientReq FwdSer HFContext HFMethod HFClient HFOctets HFDecode HFSend
  HFServerRead HFClientStream HFProxy HFRequestFields SenderRules ILSender RefClient RefOutbound RefSend RefUser RefUserWait HFGiven HFExpect.
Import ListNotations.
Local Abbreviation B := list_byte_of_string.

Lemma lawful q : RequestChecks q -> duties Should cli_user q.
Proof.
  intros C. unfold duties. split; [|split; [apply C|split; [apply C|split; apply C]]].
  unfold checks. cbv zeta. rewrite (co_te _ C), (co_lists _ C), (co_range _ C). cbn [is_nil_list orb].
  rewrite !andb_true_iff. repeat split.
  - destruct (uri_authority _) as [a|] eqn:U; [|reflexivity]. rewrite (co_absolute _ C _ U). now apply bytes_eqb_eq.
  - destruct (field_values s_upgrade _) eqn:U; [reflexivity|]. apply HFStatus.mem_In, (co_upgrade _ C). congruence.
  - destruct (bytes_eqb _ _) eqn:T; [|reflexivity]. apply bytes_eqb_eq in T. now rewrite (co_trace _ C T).
  - destruct (mem s_100_continue _) eqn:E; [|reflexivity]. pose proof (co_expect _ C E) as N. now destruct (req_body q).
  - pose proof (co_options _ C) as O. unfold OptionsOk in O.
    destruct (bytes_eqb _ _) eqn:T; [|reflexivity]. apply bytes_eqb_eq in T.
    destruct (req_body q) as [|b l] eqn:B; [reflexivity|]. destruct (O T) as (v & V); [discriminate|].
    match goal with |- context [field_values ?n _] => change n with Origin.s_content_type end. rewrite (proj1 V). reflexivity.
Qed.

Definition head_text q := req_method q ++ SP :: req_target q ++ SP :: s_HTTP11 ++ CRLF_b ++ flat_map ser_field (req_fields q) ++ CRLF_b.
Lemma ser_split m t fs d : ser (mkRequest m t (1,1) fs d []) = head_text (mkRequest m t (1,1) fs d []) ++ d.
Proof. unfold ser, head_text. cbn. rewrite <- !app_assoc. cbn. rewrite <- !app_assoc. cbn. rewrite <- !app_assoc. reflexivity. Qed.

(** The content in one piece or as one chunk. *)
Definition opening (chunk : bool) (b : bytes) := if chunk then chunk1 hex b else b.
Definition ending_of (chunk : bool) (tr : list field) : bytes :=
  if chunk then x30 :: CRLF_b ++ flat_map ser_field tr ++ CRLF_b else [].
Lemma payload_split chunk b tr : payload chunk b tr = opening chunk b ++ ending_of chunk tr.
Proof.
  destruct chunk; [|symmetry; apply app_nil_r].
  unfold payload, encode_chunks, chunk_enc. cbn [flat_map]. now rewrite app_nil_r.
Qed.
Lemma one_chunk b : Chunks (chunk1 hex b) b.
Proof.
  destruct b as [|x b]; [constructor|]. destruct (hex_ok (length (x :: b))) as [H V].
  pose proof (CK_chunk (hex (length (x :: b))) [] (x :: b) [] [] H ltac:(apply matchb_spec; reflexivity) (eq_sym V) ltac:(cbn; lia) CK_none) as C.
  rewrite !app_nil_r in C. exact C.
Qed.

Lemma kind_known m fs : req_kind m fs <> KClosing /\ req_kind m fs <> KSwitch.
Proof.
  unfold req_kind, coded_kind. destruct (bytes_eqb m s_CONNECT); [split; discriminate|].
  destruct (field_values s_transfer_encoding fs); [destruct (field_values s_content_length fs)|destruct (bytes_eqb _ _)]; split; discriminate.
Qed.

Theorem client_sends m t h b chunk expect up w n :
  build_safe m t h b chunk expect up = Some (w,n) ->
  let q := cli_req m t h b chunk expect up in
  exists p, x_q p = q /\ x_all p = w /\ length (x_hd p) = n /\ check_q w = Some q /\ PlanOk p /\
  exists w' v, x_all p = w' ++ v /\ outgoing Should cli_user chunk (negb chunk) q w' v.
Proof.
  intros Bs q. destruct (build_safe_send _ _ _ _ _ _ _ _ _ Bs) as (Q & (cl & R) & Cq & _ & Fr & Ah & _).
  fold q in Q, R, Cq, Fr, Ah.
  assert (S : cli_permitted m b chunk expect up = true /\ client_ok (cli_req m t h b false expect up) = true /\
    let data := payload chunk b (req_trailers q) in
    w = ser (mkRequest m t (1,1) (req_fields q) data []) /\ n = length w - length data).
  { unfold build_safe in Bs. destruct (_ && _) eqn:V; [|discriminate]. rewrite !andb_true_iff in V.
    destruct V as [[P O] _]. destruct (check_q _); [|discriminate]. destruct (same_request _ _); [|discriminate].
    injection Bs as <- <-. auto. }
  cbv zeta in S. set (data := payload chunk b (req_trailers q)) in S. destruct S as (P & O & Ew & En).
  rewrite ser_split in Ew. set (hd := head_text _) in Ew.
  assert (H : forall z, Head strict (hd ++ z) (m,t,(1,1)) (req_fields q) z).
  { intros z. pose proof (client_ok_ser _ O) as A. unfold ser_ok in A. rewrite !andb_true_iff in A. destruct A as [[[[[[[[[[Hm Ht] _] _] _] _] _] _] _] _] _].
    pose proof (head_canon m t (req_fields q) z Hm Ht (co_fields _ Cq)) as K.
    unfold hd, head_text. cbn [req_method req_target req_fields]. repeat (rewrite <- app_assoc || rewrite <- app_comm_cons). exact K. }
  assert (Nh : hd <> []) by (unfold hd, head_text; cbn [req_method]; destruct m; discriminate).
  exists (mkPlan q hd data cl). cbn [x_q x_hd x_bd x_cl]. unfold x_all. cbn [x_hd x_bd].
  split; [reflexivity|]. split; [symmetry; exact Ew|]. split; [rewrite En, Ew, length_app; lia|]. split; [exact Q|].
  split. { split; [change (ReqOctets strict (hd ++ data) q cl); rewrite <- Ew; exact R|]. split; [exact Nh|]. exists (req_fields q). exact H. }
  exists (hd ++ opening chunk b), (ending_of chunk (req_trailers q)).
  split. { rewrite <- app_assoc. f_equal. apply payload_split. }
  destruct R as [_ R]. specialize (R []). rewrite app_nil_r, Ew in R.
  assert (Z : exists f, target_ok strict m t = true /\ host_ok 1 (req_fields q) = true /\ conn_noctl (req_fields q) = true /\
    ReqBody strict m 1 (req_fields q) data b (req_trailers q) [] f).
  { remember q as q1 eqn:Eq0 in R. remember (hd ++ data) as wd eqn:Ewd in R. remember (@nil byte) as nl eqn:Enl in R.
    destruct R as [x m0 t0 maj minor fs x1 body tr x' f c Hh _ T Ho Cn Bd _]. subst x x'.
    unfold q, cli_req in Eq0. injection Eq0 as -> -> -> -> Ef -> Et.
    replace fs with (req_fields q) in * by (rewrite Ef; reflexivity).
    replace tr with (req_trailers q) in * by (rewrite Et; reflexivity).
    destruct (head_one _ _ _ _ _ _ _ _ Hh (H data)) as (_ & _ & ->). exists f. auto. }
  destruct Z as (f & T & Ho & Cn & Bd).
  pose proof (reqbody_framing _ _ _ _ _ _ _ _ _ Bd) as Fm. pose proof (req_kind_reads _ _ _ _ _ _ _ _ _ Bd) as K.
  assert (Kc : chunk = true -> req_kind m (req_fields q) = KChunks).
  { intros ->. unfold cli_permitted in P. rewrite !andb_true_iff in P. destruct P as [[_ P] _].
    unfold req_kind. destruct (bytes_eqb m s_CONNECT); [discriminate P|].
    unfold q, cli_req, extras, cli_frame. destruct expect, up, (option_type m b); reflexivity. }
  assert (Kn : chunk = false -> req_kind m (req_fields q) <> KChunks).
  { intros ->. unfold req_kind. destruct (bytes_eqb m s_CONNECT); [discriminate|].
    unfold q, cli_req, extras, cli_frame. destruct expect, up, (option_type m b), (is_nil_list (ua_cl m b)); discriminate. }
  assert (A : req_kind m (req_fields q) = KCount -> Announces (req_fields q) (length b)).
  { intros E. rewrite E in K. destruct K as (_ & _ & N & D). split; [exact N|]. split; [|exact D].
    destruct Fm as [T0 _ _ E0 _ _ _ _ _|k _ _ M _ _|_ C0]; [|exact M|rewrite C0 in N; contradiction].
    exfalso. unfold req_kind in E. destruct (bytes_eqb m s_CONNECT); [discriminate|]. unfold coded_kind, last_coding in E.
    destruct (field_values s_transfer_encoding _); [contradiction|]. rewrite E0 in E. discriminate E. }
  assert (Bo : (chunk = true /\ req_kind m (req_fields q) = KChunks) \/ (chunk = false /\ 
    ((req_kind m (req_fields q) = KEmpty /\ b = []) \/ req_kind m (req_fields q) = KCount))).
  { destruct chunk; [left; auto|right]. split; [reflexivity|]. specialize (Kn eq_refl). 
    destruct (req_kind m (req_fields q)) eqn:E; try contradiction; try (right; reflexivity); try (left; split; [reflexivity|apply K]).
    all: exfalso; revert E; apply kind_known. }
  assert (Et : req_trailers q = if chunk then [(B "x-ref",B "done")] else []) by reflexivity.
  split; [reflexivity|]. split; [exact (lawful _ Cq)|]. split; [split|].
  - exists hd, (opening chunk b), f. split; [reflexivity|]. split; [exact Nh|]. split; [exact H|]. do 3 (split; [assumption|]). split; [exact Fm|].
    change (req_method q) with m. change (req_body q) with b.
    destruct Bo as [[-> E]|[-> [[E Eb]|E]]]; rewrite E; cbn [opening]; [apply PU_chunks, one_chunk|subst b; apply PU_none|exact (PU_count _ _ _ (A E) (le_n _))].
  - destruct chunk; [apply (proj2 (Ah eq_refl false)); reflexivity|]. exact Fr.
  - change (req_method q) with m. change (req_body q) with b.
    destruct Bo as [[Ec E]|[Ec [[E Eb]|E]]]; rewrite E, Et, Ec; cbn [ending_of].
    + apply EN_chunks. intros y. exact (chunk_roundtrip hex [] [(B "x-ref",B "done")] y hex_hx_ok eq_refl).
    + rewrite Eb. apply EN_none. auto.
    + apply EN_count. exact (A E).
Qed.

(** ** The client and any server, one exchange *)
Definition client_cfg expect by_ relay := mkXcfg Should RoleUA (mkWaiting expect false) by_ relay.
Theorem client_exchange m t h b chunk expect up w n serial by_ relay :
  build_safe m t h b chunk expect up = Some (w,n) ->
  let q := cli_req m t h b chunk expect up in let c := client_cfg expect by_ relay in
  exists p u, x_q p = q /\ x_all p = w /\ length (x_hd p) = n /\
  user_open [w] serial (if expect then Some n else None) = Some u /\
  fst (user_next u) = Write (if expect then x_hd p else w) /\
  forall v s, Joint c p (snd (user_next u)) v s -> c_end (u_conn v) = EOpen ->
    exchange cli_user c p s chunk (negb chunk) /\ s = view v (c_timed s) s.
Proof.
  intros Bs q c. destruct (client_sends _ _ _ _ _ _ _ _ _ Bs) as (p & Eq & Ew & En & Q & Pk & Out). fold q in Eq, Q, Out.
  destruct (build_safe_send _ _ _ _ _ _ _ _ _ Bs) as (_ & _ & _ & _ & _ & _ & a & _ & _ & _ & W & _).
  exists p, (mkUser cfresh [w] serial (if expect then Some n else None) false).
  assert (O : user_open [w] serial (if expect then Some n else None) = Some (mkUser cfresh [w] serial (if expect then Some n else None) false))
    by (destruct expect; reflexivity).
  assert (O' := O). rewrite <- Ew, <- En in O'. rewrite <- Ew, <- Eq in Q.
  change (if expect then _ else _) with (hold_of p expect) in O' at 1.
  assert (N : x_hd p <> []) by apply Pk.
  split; [exact Eq|]. split; [exact Ew|]. split; [exact En|]. split; [exact O|].
  destruct (first_move p expect serial _ Q N O') as (F & _). rewrite Ew, En in F.
  split; [exact F|]. intros v s J E.
  destruct (user_waits c p serial _ eq_refl eq_refl Q N O' v s) as [R V]; [rewrite Ew, En; exact J|exact E|].
  split; [|exact V]. split; [exact Pk|]. split; [rewrite Eq; exact Out|]. split; [|exact R]. rewrite Eq. exact W.
Qed.
Theorem single_session m t h b chunk expect up w n serial :
  build_safe m t h b chunk expect up = Some (w,n) ->
  user_session m t h b chunk expect up 1 serial =
    user_open [w] (serial || negb (can_pipeline m)) (if expect then Some n else None).
Proof. unfold user_session. intros ->. reflexivity. Qed.
