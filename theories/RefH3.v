(** HTTP/3 endpoints over ordered per-stream delivery and clean FIN.
    A fresh connection has no dynamic table. The supported QPACK wire
    vocabulary is precisely the single-octet subset of H3Live, with
    QpackStatic as its static table. Keep the grammar local so that
    extraction does not depend on the H3Live deployment witnesses. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec H2Msg H2Resp H2Enc H3Wire H3Frame
  H3Stream2 H3Msg H3Settings H3Send Qpack QpackH3 InstQpack QpackStatic.
From FvHttp Require HFResource.
Import ListNotations.

Fixpoint qlines_parse_f (fuel : nat) (y : bytes) : option (list qfline) :=
  match fuel, y with
  | _, [] => Some []
  | 0, _ :: _ => None
  | S fuel', b :: y' =>
      let n := Byte.to_nat b in
      let rest l y'' := option_map (cons l) (qlines_parse_f fuel' y'') in
      if (192 <=? n) && (n - 192 <? 63) then rest (FStatic (n - 192) None) y'
      else if (128 <=? n) && (n - 128 <? 63) then rest (FDynamic false (n - 128) None) y'
      else if (64 <=? n) && (n - 64 <? 32) && (Nat.modulo (n - 64) 16 <? 15) then
        let t := 16 <=? (n - 64) in let i := Nat.modulo (n - 64) 16 in
        match y' with
        | lb :: y'' =>
            let len := Byte.to_nat lb in
            if (len <? 127) && (len <=? length y'') then
              let v := firstn len y'' in
              rest (if t then FStatic i (Some v) else FDynamic false i (Some v)) (skipn len y'')
            else None
        | [] => None
        end
      else None
  end.

Definition qlines_parse (y : bytes) : option (list qfline) := qlines_parse_f (length y) y.

(** The prefix (RFC 9204 §4.5.1), single-byte integers. *)
Definition qprefix_parse (y : bytes) : option qraw :=
  match y with
  | e :: d :: rest =>
      let en := Byte.to_nat e in let dn := Byte.to_nat d in
      if (en <? 255) && (dn mod 128 <? 127) then
        option_map (mkQRaw en (128 <=? dn) (dn mod 128)) (qlines_parse rest)
      else None
  | _ => None
  end.

Definition rawof (y : bytes) (r : qraw) : Prop := qprefix_parse y = Some r.

Definition ref3_decode (y : bytes) : option (list field) :=
  match qprefix_parse y with
  | Some r =>
      match qsec_of_raw (dq0 0) r with
      | Some s =>
          match qdec_sec q_impatient rfc_sget (dq0 0) s with
          | QdOk fs => Some fs
          | _ => None
          end
      | None => None
      end
  | None => None
  end.

(** Prefer an exact static reference. A name-only match can carry a
    literal value. The short static name reference has fewer index bits. *)
Definition ref3_line (f : field) : option bytes :=
  let '(n,v) := f in
  match find (fun i =>
    match rfc_sget i with
    | Some (a,b) => bytes_eqb a n && bytes_eqb b v
    | None => false end) (seq 0 63) with
  | Some i => Some [blen (192+i)]
  | None =>
      match find (fun i =>
        match rfc_sget i with
        | Some (a,_) => bytes_eqb a n
        | None => false end) (seq 0 15) with
      | Some j => if length v <? 127 then Some (blen (80+j) :: blen (length v) :: v) else None
      | None => None
      end
  end.
Fixpoint ref3_lines (fs : list field) : option bytes :=
  match fs with
  | [] => Some []
  | f::rest =>
      match ref3_line f, ref3_lines rest with
      | Some v, Some w => Some (v ++ w)
      | _,_ => None
      end
  end.
Fixpoint fields_match (a b : list field) : bool :=
  match a,b with
  | [], [] => true
  | (n,v)::fs,(a,w)::gs => bytes_eqb n a && bytes_eqb v w && fields_match fs gs
  | _,_ => false
  end.
Definition ref3_block (fs : list field) :=
  match ref3_lines fs with
  | None => None
  | Some body =>
      let h := x00 :: x00 :: body in
      match ref3_decode h with
      | Some gs => if fields_match fs gs then Some h else None
      | None => None
      end
  end.

Definition ref3_frames h b := [mkH3Frame FT_HEADERS h; mkH3Frame FT_DATA b].
Definition ref3_emit fs b :=
  match ref3_block fs with
  | Some h => let frames := ref3_frames h b in
      if forallb frame_small frames then Some (emit_frames frames) else None
  | None => None
  end.
Definition ref3_control := emit_control 0 s_default.
Definition ref3_control_ok x := bytes_eqb x ref3_control.

Definition has_host a :=
  match HFResource.a_host (HFResource.parse_auth a) with [] => false | _ => true end.
Definition secure_target q :=
  bytes_eqb (q_scheme q) https_scheme &&
    match q_authority q with Some a => has_host a | None => false end.
Definition ref3_method (post : bool) := if post then [x50;x4f;x53;x54] else [x47;x45;x54].
Definition ref3_request (post : bool) (authority body : bytes) :=
  let m := ref3_method post in
  if has_host authority && (post || Nat.eqb (length body) 0) && h3_emit_ok m https_scheme authority [x2f] [] [body]
  then ref3_emit (emit_request m https_scheme authority [x2f] []) body
  else None.
Definition ref3_response := ref3_emit [(status_name, n200)].

(** Run the frame layer before assembly. With the control stream
    advertising zero push allowance we do not process PUSH_PROMISE. *)
Definition ref3_stream (role : h3role) (x : bytes) :=
  match h3_run role SkRequest true x with
  | SOk fs => negb (existsb (fun f => h3_type f =? FT_PUSH_PROMISE) fs)
  | _ => false end.
Definition ref3_read x :=
  if ref3_stream H3Server x then h3_read (fun _ => false) ref3_decode p_h3 true x else None.
Definition ref3_read_response m x :=
  if ref3_stream H3Client x then
    match h3_front (fun _ => false) true x with
    | NOk msg =>
        match ref3_decode (n_header msg),
              match n_trailer msg with None => Some [] | Some y => ref3_decode y end with
        | Some fs,Some tr => accept_resp p_h3 m fs (n_data msg) tr
        | _,_ => None
        end
    | _ => None end
  else None.

(** Both supported methods have the same response body semantics.
    Other statuses remain available via ref3_read_response. *)
Definition ref3_result x :=
  match ref3_read_response (ref3_method false) x with
  | Some r => if bytes_eqb (p_status r) n200 then Some (p_body r) else None
  | None => None end.
Definition ref3_answer q :=
  if negb (secure_target q) then None else if bytes_eqb (q_method q) (ref3_method true) then ref3_response (q_body q)
  else if bytes_eqb (q_method q) (ref3_method false) then ref3_response [x52;x45;x46]
  else None.

(** The QUIC adapter owns stream allocation, ordering, resets and flow
    control. HTTP buffers each open stream independently. Closed streams
    leave a tombstone, so a late FIN cannot cause a second answer. *)
Inductive ref3_action := H3Wait | H3Write (response : bytes) | H3Done (body : bytes) | H3Reject.
Definition ref3_finish (server : bool) (x : bytes) :=
  if server then
    match ref3_read x with
    | Some q => match ref3_answer q with Some w => H3Write w | None => H3Reject end
    | None => H3Reject end
  else match ref3_result x with Some b => H3Done b | None => H3Reject end.
Definition ref3_mux := list (nat * option bytes).
Definition ref3_empty : ref3_mux := [].
Fixpoint ref3_buffer (st : ref3_mux) (sid : nat) : option bytes :=
  match st with
  | [] => Some []
  | (id,v)::l => if id =? sid then v else ref3_buffer l sid
  end.
Definition ref3_set (st : ref3_mux) (sid : nat) (v : option bytes) : ref3_mux :=
  (sid,v)::filter (fun p => negb (fst p =? sid)) st.
Definition ref3_step (server : bool) (st : ref3_mux) (sid : nat) (data : bytes) (fin : bool) :=
  if client_bidi sid then
    match ref3_buffer st sid with
    | None => (st,H3Reject)
    | Some x => if fin then (ref3_set st sid None,ref3_finish server (x ++ data))
                else (ref3_set st sid (Some (x ++ data)), H3Wait)
    end
  else (st,H3Reject).

Theorem ref3_decode_ok y fs : ref3_decode y = Some fs ->
  exists sec, secof_at rawof (dq0 0) y sec /\
    qdec_sec q_impatient rfc_sget (dq0 0) sec = QdOk fs.
Proof.
  unfold ref3_decode. destruct (qprefix_parse y) as [r|] eqn:R; [|discriminate].
  destruct (qsec_of_raw _ _) as [sec|] eqn:S; [|discriminate].
  destruct (qdec_sec _ _ _ _) eqn:D; try discriminate. intros [= ->].
  exists sec. split; [exists r; auto|assumption].
Qed.

Lemma fields_match_eq a b : fields_match a b = true -> a = b.
Proof.
  revert b. induction a as [|[n v] l IH]; intros [|[m w] r]; try discriminate; [reflexivity|].
  cbn [fields_match]. rewrite !andb_true_iff, !bytes_eqb_eq. intros [[-> ->] E]. now rewrite (IH _ E).
Qed.
Lemma block_round fs h : ref3_block fs = Some h -> ref3_decode h = Some fs.
Proof.
  unfold ref3_block. destruct (ref3_lines fs); [|discriminate].
  destruct (ref3_decode _) eqn:D; [|discriminate].
  destruct (fields_match _ _) eqn:M; [|discriminate]. apply fields_match_eq in M.
  intros [= <-]. now rewrite M.
Qed.
Theorem ref3_emit_ok fs b w : ref3_emit fs b = Some w ->
  exists h, ref3_decode h = Some fs /\
   h3_front (fun _ => false) true w = NOk (mkH3Msg h [b] None) /\
   forall role, ref3_stream role w = true.
Proof.
  unfold ref3_emit. destruct (ref3_block fs) as [h|] eqn:B; [|discriminate].
  destruct (forallb _ _) eqn:S; [|discriminate]. intros [= <-].
  exists h. split; [exact (block_round _ _ B)|]. split.
  - unfold h3_front. rewrite (scan_agrees_with_h3wire _ (ref3_frames h b)); [reflexivity|].
    apply (scan_fuel_emit _ (ref3_frames h b)); [exact S|]. exact (le_n_S _ _ (emit_frames_len (ref3_frames h b))).
  - intros role. unfold ref3_stream. rewrite (emitted_frames_accepted _ _ _ _ S); reflexivity.
Qed.

Theorem ref3_request_ok post a b w : ref3_request post a b = Some w ->
  ref3_read w = Some (mkH2Req (ref3_method post) https_scheme (Some a) [x2f] [] b []).
Proof.
  unfold ref3_request. destruct (_ && _) eqn:V; [|discriminate]. apply andb_true_iff in V as [_ V].
  intros S. destruct (ref3_emit_ok _ _ _ S) as (h & D & F & R).
  unfold ref3_read. rewrite R. unfold h3_read. rewrite F. cbn [n_header n_data n_trailer].
  rewrite D. pose proof (h3_emitted_request_accepted _ _ _ _ _ _ V) as A.
  cbn [concat] in A. rewrite app_nil_r in A. exact A.
Qed.
Theorem ref3_response_ok b w : ref3_response b = Some w ->
  ref3_result w = Some b.
Proof.
  intros S. destruct (ref3_emit_ok _ _ _ S) as (h & D & F & R).
  unfold ref3_result, ref3_read_response. rewrite R,F.
  cbn [n_header n_trailer n_data]. rewrite D.
  unfold accept_resp, project_resp. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.
Theorem ref3_control_sound x : ref3_control_ok x = true ->
  exists pl, x = vi ST_CONTROL ++ emit_frames [mkH3Frame FT_SETTINGS pl] /\
    forall r, h3_run r SkControl false (emit_frames [mkH3Frame FT_SETTINGS pl]) =
    SOk [mkH3Frame FT_SETTINGS pl].
Proof.
  intros H. apply bytes_eqb_eq in H. subst x.
  exists (emit_settings (settings_of s_default)). split; [reflexivity|]. intros r. destruct r; reflexivity.
Qed.

Lemma ref3_emit_total fs h b :
  ref3_block fs = Some h -> vi_ok (length h) = true -> vi_ok (length b) = true ->
  exists w, ref3_emit fs b = Some w.
Proof.
  intros B H L. unfold ref3_emit. rewrite B.
  unfold ref3_frames. cbn [forallb frame_small h3_type h3_payload].
  unfold frame_small. cbn [h3_type h3_payload]. rewrite H,L. eexists; reflexivity.
Qed.

Theorem ref3_post_total b : vi_ok (length b) = true ->
  exists w, ref3_request true [x61] b = Some w.
Proof.
  intros L. unfold ref3_request.
  change (h3_emit_ok _ _ _ _ _ _) with true.
  cbn [orb andb]. eapply ref3_emit_total; [vm_compute; reflexivity|reflexivity|exact L].
Qed.
Theorem ref3_response_total b : vi_ok (length b) = true ->
  exists w, ref3_response b = Some w.
Proof.
  intros L. unfold ref3_response. eapply ref3_emit_total; [vm_compute; reflexivity|reflexivity|exact L].
Qed.

Theorem ref3_server_sound x w : ref3_finish true x = H3Write w ->
  exists q fs b h,
    h3_run H3Server SkRequest true x = SOk fs /\
    h3_outcome (fun _ => false) ref3_decode p_h3 true x = H3Msg.OAccept q /\
    ((q_method q = ref3_method true /\ b = q_body q) \/
     (q_method q = ref3_method false /\ b = [x52;x45;x46])) /\
    h3_run H3Client SkRequest true w = SOk (ref3_frames h b) /\
    ref3_decode h = Some [(status_name,n200)] /\ ref3_result w = Some b.
Proof.
  unfold ref3_finish,ref3_read,ref3_stream.
  destruct (h3_run _ _ _ _) as [fs| |] eqn:F; try discriminate.
  destruct (negb _) eqn:N; [|discriminate].
  rewrite h3_read_is_projection. unfold out_accepted.
  destruct (h3_outcome _ _ _ _ _) as [| | | | |q|] eqn:Q; try discriminate.
  destruct (ref3_answer q) as [u|] eqn:R; [|discriminate]. intros [= <-].
  assert (A : exists b, ((q_method q = ref3_method true /\ b = q_body q) \/
                         (q_method q = ref3_method false /\ b = [x52;x45;x46])) /\
                         ref3_response b = Some u).
  { unfold ref3_answer in R. destruct (negb (secure_target q)) eqn:K in R; [discriminate|]. destruct (bytes_eqb (q_method q) (ref3_method true)) eqn:M.
    - apply bytes_eqb_eq in M. exists (q_body q); auto.
    - destruct (bytes_eqb (q_method q) (ref3_method false)) eqn:G; [|discriminate]. apply bytes_eqb_eq in G.
      exists [x52;x45;x46]; auto. }
  destruct A as (b & M & B). pose proof (ref3_response_ok _ _ B) as D.
  unfold ref3_response,ref3_emit in B. destruct (ref3_block [(status_name,n200)]) as [h|] eqn:E; [|discriminate].
  destruct (forallb frame_small (ref3_frames h b)) eqn:S; [|discriminate]. injection B as <-.
  exists q,fs,b,h. repeat (split; [assumption || reflexivity|]).
  split; [exact (emitted_frames_accepted H3Client SkRequest true _ S eq_refl)|].
  split; [exact (block_round _ _ E)|exact D].
Qed.

Theorem ref3_client_sound x b : ref3_finish false x = H3Done b ->
  exists fs msg hs tr r,
    h3_run H3Client SkRequest true x = SOk fs /\
    h3_front (fun _ => false) true x = NOk msg /\
    ref3_decode (n_header msg) = Some hs /\
    (match n_trailer msg with None => Some [] | Some y => ref3_decode y end) = Some tr /\
    accept_resp p_h3 (ref3_method false) hs (n_data msg) tr = Some r /\
    p_status r = n200 /\ p_body r = b.
Proof.
  unfold ref3_finish,ref3_result,ref3_read_response,ref3_stream.
  destruct (h3_run _ _ _ _) as [fs| |] eqn:F; try discriminate.
  destruct (negb _); [|discriminate].
  destruct (h3_front _ _ _) as [msg| | | |] eqn:S; try discriminate.
  destruct (ref3_decode _) as [hs|] eqn:D; [|discriminate].
  destruct (match n_trailer msg with None => Some [] | Some y => ref3_decode y end)
      as [tr|] eqn:T; [|discriminate].
  destruct (accept_resp _ _ _ _ _) as [r|] eqn:A; [|discriminate].
  destruct (bytes_eqb _ _) eqn:M; [|discriminate]. apply bytes_eqb_eq in M.
  intros [= <-]. exists fs,msg,hs,tr,r. repeat split; auto.
Qed.

Lemma ref3_updated st i v : ref3_buffer (ref3_set st i v) i = v.
Proof. cbn [ref3_set ref3_buffer]. now rewrite Nat.eqb_refl. Qed.
Lemma ref3_distinct st i j v : i <> j ->
  ref3_buffer (ref3_set st i v) j = ref3_buffer st j.
Proof.
  intros N. unfold ref3_set. cbn [ref3_buffer]. rewrite (proj2 (Nat.eqb_neq _ _) N).
  induction st as [|[k w] st IH]; [reflexivity|].
  cbn [filter fst ref3_buffer]. destruct (k =? i) eqn:K.
  - apply Nat.eqb_eq in K. subst k. rewrite (proj2 (Nat.eqb_neq _ _) N). exact IH.
  - cbn [negb ref3_buffer]. now rewrite IH.
Qed.
Theorem ref3_isolation role st i j b fin : i <> j ->
  ref3_buffer (fst (ref3_step role st i b fin)) j = ref3_buffer st j.
Proof.
  intros N. unfold ref3_step. destruct (client_bidi i), (ref3_buffer st i), fin;
    try reflexivity; apply ref3_distinct; assumption.
Qed.
Theorem ref3_once role st i b : client_bidi i = true ->
  let st' := fst (ref3_step role st i b true) in
  forall y fin, ref3_step role st' i y fin = (st', H3Reject).
Proof.
  intros I st' y fin. assert (E : ref3_buffer st' i = None).
  { unfold st',ref3_step. rewrite I. destruct (ref3_buffer st i) eqn:B; [apply ref3_updated|exact B]. }
  unfold ref3_step. now rewrite I,E.
Qed.

(** Replay a sequence of QUIC deliveries. Arbitrary interleaving is
    permitted, including peer streams whose content is rejected. *)
Record ref3_delivery := mkDelivery { r3_sid : nat; r3_data : bytes; r3_fin : bool }.
Definition ref3_apply role st e := ref3_step role st (r3_sid e) (r3_data e) (r3_fin e).
Definition ref3_fold role := fold_left (fun st e => fst (ref3_apply role st e)).
Fixpoint ref3_local (sid : nat) (v : option bytes) (es : list ref3_delivery) : option bytes :=
  match es with
  | [] => v
  | e::l => ref3_local sid
      (if r3_sid e =? sid then
         if r3_fin e then None else option_map (fun x => x ++ r3_data e) v
       else v) l
  end.
Theorem ref3_mux_projection role st es sid : client_bidi sid = true ->
  ref3_buffer (ref3_fold role es st) sid = ref3_local sid (ref3_buffer st sid) es.
Proof.
  intros I. revert st. induction es as [|[i b f] es IH]; intros st; [reflexivity|].
  unfold ref3_fold. cbn [fold_left ref3_apply ref3_local r3_sid r3_fin r3_data].
  unfold ref3_fold in IH. rewrite IH. unfold ref3_apply. cbn [r3_sid r3_data r3_fin]. destruct (i =? sid) eqn:K.
  - apply Nat.eqb_eq in K. subst i. unfold ref3_step. rewrite I.
    destruct (ref3_buffer st sid) eqn:B; destruct f; cbn [fst option_map];
      rewrite ?ref3_updated,?B; reflexivity.
  - now rewrite ref3_isolation by (apply Nat.eqb_neq; exact K).
Qed.
Definition ref3_parts sid es := filter (fun e => r3_sid e =? sid) es.
Definition ref3_prefix sid es := concat (map r3_data (ref3_parts sid es)).
Lemma ref3_local_bytes sid es x :
  forallb (fun e => negb (r3_fin e)) (ref3_parts sid es) = true ->
  ref3_local sid (Some x) es = Some (x ++ ref3_prefix sid es).
Proof.
  unfold ref3_prefix,ref3_parts. revert x. induction es as [|[i b f] es IH]; intros x H.
  - now rewrite app_nil_r.
  - cbn [filter r3_sid forallb] in H. cbn [filter ref3_local r3_sid r3_data r3_fin].
    destruct (i =? sid); [|apply IH; assumption].
    cbn [forallb r3_fin] in H. destruct f; [discriminate|].
    cbn [map r3_data concat option_map]. rewrite IH by exact H. now rewrite app_assoc.
Qed.
Theorem ref3_delivery_sound role es sid b : client_bidi sid = true ->
  forallb (fun e => negb (r3_fin e)) (ref3_parts sid es) = true ->
  snd (ref3_step role (ref3_fold role es ref3_empty) sid b true) =
    ref3_finish role (ref3_prefix sid es ++ b).
Proof.
  intros I F. unfold ref3_step. rewrite I,(ref3_mux_projection _ _ _ _ I).
  change (ref3_buffer ref3_empty sid) with (Some ([] : bytes)).
  rewrite ref3_local_bytes by exact F. reflexivity.
Qed.
Theorem ref3_fin_decides role st sid b : snd (ref3_step role st sid b true) <> H3Wait.
Proof.
  unfold ref3_step. destruct (client_bidi sid), (ref3_buffer st sid); try discriminate.
  cbn [snd]. unfold ref3_finish. destruct role.
  - destruct (ref3_read _) as [q|]; [destruct (ref3_answer q)|]; discriminate.
  - destruct (ref3_result _); discriminate.
Qed.

Definition ref3_arrives sid es final x :=
  forallb (fun e => negb (r3_fin e)) (ref3_parts sid es) = true /\
  ref3_prefix sid es ++ final = x.
Definition ref3_ending role sid es final :=
  snd (ref3_step role (ref3_fold role es ref3_empty) sid final true).

Theorem ref3_progress post b sid :
  client_bidi sid = true -> vi_ok (length b) = true -> (post = false -> b = []) ->
  let content := if post then b else [x52;x45;x46] in
  exists u w, ref3_request post [x61] b = Some u /\ ref3_response content = Some w /\
    (forall es y, ref3_arrives sid es y u -> ref3_ending true sid es y = H3Write w) /\
    (forall es y, ref3_arrives sid es y w -> ref3_ending false sid es y = H3Done content).
Proof.
  intros I L G content.
  assert (U : exists u, ref3_request post [x61] b = Some u).
  { destruct post; [apply ref3_post_total; assumption|].
    rewrite (G eq_refl). eexists. vm_compute. reflexivity. }
  destruct U as [u U]. assert (V : vi_ok (length content) = true).
  { unfold content. destruct post; [exact L|reflexivity]. }
  destruct (ref3_response_total _ V) as [w W]. exists u,w.
  split; [exact U|]. split; [exact W|]. split; intros es y [F E];
    unfold ref3_ending; rewrite (ref3_delivery_sound _ _ _ _ I F),E.
  - unfold ref3_finish. rewrite (ref3_request_ok _ _ _ _ U).
    unfold ref3_answer. cbn [q_method q_body q_scheme]; change (negb (secure_target _)) with false. unfold content in W.
    destruct post; rewrite W; reflexivity.
  - unfold ref3_finish. rewrite (ref3_response_ok _ _ W). reflexivity.
Qed.

Theorem ref3_scheme q w : ref3_answer q = Some w ->
  q_scheme q = https_scheme /\
  exists a, q_authority q = Some a /\ HFResource.a_host (HFResource.parse_auth a) <> [].
Proof.
  unfold ref3_answer. destruct (secure_target q) eqn:S; [|discriminate].
  intros _. unfold secure_target in S. apply andb_true_iff in S as [M A].
  split; [now apply bytes_eqb_eq|]. destruct (q_authority q) as [a|]; [|discriminate].
  exists a. split; [reflexivity|]. unfold has_host in A. intros H. rewrite H in A. discriminate.
Qed.
