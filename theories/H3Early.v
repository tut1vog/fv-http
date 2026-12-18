(** * F5: HTTP/3 -> nginx (early forwarding) -> HTTP/1.1

    The HTTP/3 counterpart of [H2Early].  A request stream carries bytes
    ([q_rb]); nginx reads the complete frames received so far
    ([H3Wire.h3_done]): once the HEADERS frame is there and QPACK decodes
    it, nginx starts the upstream request, and it sends the content of
    each complete DATA frame as a chunk.  The request is finished when the
    stream ends (FIN) and the stream assembles into a message
    ([H3Wire.h3_front ... true]); if the stream is reset first, nginx
    closes the upstream connection.  One upstream connection, as in
    [H2Early].

    - [h3_done_app]: the complete frames of a stream only grow as bytes
      arrive; [view_app]: so the header block stays and the DATA payloads
      only grow ([view]); [front_view]: on an ended stream that assembles
      into a message [m], [view] gives [m]'s header block and DATA.
    - [QStep]/[QReach]: the joint system.
    - [qreach_treach]: hop 2 is a [StreamTrace] run.
    - [early3_corresp]: the back end's i-th request is the i-th finished
      stream's: nginx started it, it ended, and [H3Chain.H3Req] (with the
      QPACK state at commit) gives a request [R_h2]-related to the back
      end's; distinct requests have distinct streams. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair ReqFwdSp FwdSer CompSpec CompStream CompRefine CompTrace
  InstIdent InstH1 NgxPolicy NgxH2Pair DownOrder H2Chain H3Chain StreamTrace H2Early.
From FvHttp Require H2Wire H3Wire H2Msg NgxH3 QpackH3 Qpack H3Msg H1Ser Abnf.
Import ListNotations.

(** ** Complete frames only grow *)
Lemma take_app n x z u r : H2Wire.take n x = Some (u, r) -> H2Wire.take n (x ++ z) = Some (u, r ++ z).
Proof.
  revert x u. induction n as [|n IH]; intros [|b x] u H; cbn in *.
  - injection H as <- <-. reflexivity.
  - injection H as <- <-. reflexivity.
  - discriminate.
  - destruct (H2Wire.take n x) as [[u0 r0]|] eqn:E; [|discriminate]. injection H as <- <-.
    rewrite (IH _ _ E). reflexivity.
Qed.

Lemma varint_app x z v r : H3Wire.varint x = Some (v, r) -> H3Wire.varint (x ++ z) = Some (v, r ++ z).
Proof.
  unfold H3Wire.varint. destruct x as [|b x']; [discriminate|].
  destruct (H2Wire.take (H3Wire.vi_len b) (b :: x')) as [[u rest]|] eqn:E; [|discriminate].
  pose proof (take_app _ _ z _ _ E) as E'. cbn [app] in E' |- *. rewrite E'.
  destruct u; [discriminate|]. intros H. injection H as <- <-. reflexivity.
Qed.

Lemma varint_len x v r : H3Wire.varint x = Some (v, r) -> length r < length x.
Proof.
  unfold H3Wire.varint. destruct x as [|b x']; [discriminate|].
  destruct (H2Wire.take (H3Wire.vi_len b) (b :: x')) as [[u rest]|] eqn:E; [|discriminate].
  destruct u as [|b0 u']; [discriminate|]. intros H. injection H as _ <-.
  destruct (H2Wire.take_length _ _ _ _ E) as [_ Ex]. rewrite Ex, length_app. cbn. lia.
Qed.

Lemma scan_app rj fuel : forall x z, length (x ++ z) < fuel ->
  exists fs', fst (H3Wire.h3_scan3 rj fuel (x ++ z)) = fst (H3Wire.h3_scan3 rj fuel x) ++ fs'.
Proof.
  induction fuel as [|fuel IH]; intros x z L; [cbn in L; lia|].
  destruct x as [|b x']; [exists (fst (H3Wire.h3_scan3 rj (S fuel) z)); reflexivity|].
  cbn [H3Wire.h3_scan3].
  replace ((b :: x') ++ z) with (b :: (x' ++ z)) by reflexivity.
  destruct (H3Wire.varint (b :: x')) as [[ty x1]|] eqn:V1; [|eexists; reflexivity].
  pose proof (varint_app _ z _ _ V1) as V1'. cbn [app] in V1'. rewrite V1'.
  destruct (rj ty); [exists []; reflexivity|].
  destruct (H3Wire.varint x1) as [[len x2]|] eqn:V2; [|eexists; reflexivity].
  rewrite (varint_app _ z _ _ V2).
  destruct (H2Wire.take len x2) as [[pl rest]|] eqn:T; [|eexists; reflexivity].
  rewrite (take_app _ _ z _ _ T).
  assert (Lr : length (rest ++ z) < fuel).
  { pose proof (varint_len _ _ _ V1) as A. pose proof (varint_len _ _ _ V2) as B.
    destruct (H2Wire.take_length _ _ _ _ T) as [_ Ex].
    rewrite length_app in *. rewrite Ex, length_app in B. cbn [length app] in L, A. lia. }
  destruct (IH rest z Lr) as (fs' & E).
  destruct (H3Wire.h3_scan3 rj fuel (rest ++ z)) as [a1 e1], (H3Wire.h3_scan3 rj fuel rest) as [a2 e2].
  cbn in E |- *. exists fs'. rewrite E. reflexivity.
Qed.

Theorem h3_done_app rj x z : exists fs', H3Wire.h3_done rj (x ++ z) = H3Wire.h3_done rj x ++ fs'.
Proof.
  unfold H3Wire.h3_done.
  rewrite (H3Wire.h3_scan3_fuel rj (S (length x)) (S (length (x ++ z))) x)
    by (rewrite ?length_app; lia).
  apply scan_app. lia.
Qed.

(** ** What nginx has of a request: the header block and the DATA so far *)
Fixpoint data_of (fs : list H3Wire.h3frame) : list bytes :=
  match fs with
  | [] => []
  | f :: fs' =>
      if Nat.eqb (H3Wire.h3_type f) H3Wire.H3_DATA then H3Wire.h3_payload f :: data_of fs'
      else if Nat.eqb (H3Wire.h3_type f) H3Wire.H3_HEADERS then []   (** the trailer section *)
      else data_of fs'
  end.

Fixpoint view (fs : list H3Wire.h3frame) : option (bytes * list bytes) :=
  match fs with
  | [] => None
  | f :: fs' =>
      if Nat.eqb (H3Wire.h3_type f) H3Wire.H3_HEADERS then Some (H3Wire.h3_payload f, data_of fs')
      else if Nat.eqb (H3Wire.h3_type f) H3Wire.H3_DATA then None
      else view fs'
  end.

Lemma data_of_app fs fs' : exists l, data_of (fs ++ fs') = data_of fs ++ l.
Proof.
  induction fs as [|f fs IH]; cbn; [eexists; reflexivity|].
  destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_DATA).
  - destruct IH as (l & E). exists l. rewrite E. reflexivity.
  - destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_HEADERS); [exists []; reflexivity|exact IH].
Qed.

Theorem view_app fs fs' h d : view fs = Some (h, d) -> exists l, view (fs ++ fs') = Some (h, d ++ l).
Proof.
  induction fs as [|f fs IH]; cbn; [discriminate|].
  destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_HEADERS).
  - intros E. injection E as <- <-. destruct (data_of_app fs fs') as (l & E). exists l. rewrite E. reflexivity.
  - destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_DATA); [discriminate|exact IH].
Qed.

Lemma tail_data hdr acc fs m b :
  H3Wire.h3_tail hdr acc fs = (Some m, b) -> H3Wire.n_header m = hdr /\ H3Wire.n_data m = acc ++ data_of fs.
Proof.
  revert acc. induction fs as [|f fs IH]; intros acc H; cbn in H |- *.
  - injection H as <- _. cbn. rewrite app_nil_r. auto.
  - destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_DATA).
    + destruct (IH _ H) as [A B]. rewrite B, <- app_assoc. auto.
    + destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_HEADERS).
      * destruct (existsb H3Wire.is_msg_frame fs); [discriminate|]. injection H as <- _. cbn. rewrite app_nil_r. auto.
      * exact (IH _ H).
Qed.

Lemma assemble_view fs m : H3Wire.h3_assemble true fs = H3Wire.NOk m -> view fs = Some (H3Wire.n_header m, H3Wire.n_data m).
Proof.
  induction fs as [|f fs IH]; cbn; [discriminate|].
  destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_HEADERS).
  - destruct (H3Wire.h3_tail (H3Wire.h3_payload f) [] fs) as [[m'|] b] eqn:Tl; [|discriminate].
    intros E. injection E as <-. destruct (tail_data _ _ _ _ _ Tl) as [A B]. rewrite A, B. reflexivity.
  - destruct (Nat.eqb (H3Wire.h3_type f) H3Wire.H3_DATA); [discriminate|exact IH].
Qed.

Theorem front_view rj x m :
  H3Wire.h3_front rj true x = H3Wire.NOk m -> view (H3Wire.h3_done rj x) = Some (H3Wire.n_header m, H3Wire.n_data m).
Proof.
  unfold H3Wire.h3_front. rewrite H3Wire.h3_frames_scan3. unfold H3Wire.h3_done.
  destruct (H3Wire.h3_scan3 rj (S (length x)) x) as [fs [| |]]; cbn.
  - apply assemble_view.
  - discriminate.
  - destruct (H3Wire.h3_assemble false fs); discriminate.
Qed.

(** ** nginx's write for a section and the DATA so far *)
Definition ew3 (hostv : bytes) (hs : list field) (d : list bytes) : option qwrite :=
  ngx_v2_fwd NgxH3.ngx3_section hostv false (fun _ => d) hs true (concat d).

Lemma ew3_shape hostv hs d w : ew3 hostv hs d = Some w ->
  exists Hd, qw_bytes_sp w = Hd ++ flat_map (chunk1 hex) d ++ lastc /\
    forall d' w', ew3 hostv hs d' = Some w' ->
      qw_m w' = qw_m w /\ qw_t w' = qw_t w /\ qw_bytes_sp w' = Hd ++ flat_map (chunk1 hex) d' ++ lastc.
Proof.
  unfold ew3, ngx_v2_fwd.
  destruct (NgxH3.ngx3_section hs) as [[ps kept]|] eqn:Es; [|discriminate].
  destruct (H2Msg.ps_method ps) as [m|] eqn:Em; [|discriminate].
  destruct (H2Msg.ps_path ps) as [t|] eqn:Et; [|discriminate].
  intros E. injection E as <-.
  exists (m ++ SP :: t ++ SP :: H1Ser.s_HTTP11 ++ H1Ser.CRLF_b ++
          flat_map ser_field_sp (host_hdr hostv :: te_hdr :: drop_names ngx_req_hidden kept) ++ H1Ser.CRLF_b).
  split.
  - unfold ngx_fwd, qw_bytes_sp, qser_sp, qpayload, chunk_enc, lastc. cbn [andb negb qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    repeat progress (cbn [app]; rewrite <- ?app_assoc). reflexivity.
  - intros d' w' E'. injection E' as <-.
    unfold ngx_fwd, qw_bytes_sp, qser_sp, qpayload, chunk_enc, lastc. cbn [andb negb qw_hx qw_m qw_t qw_fs qw_fr qw_body].
    split; [reflexivity|]. split; [reflexivity|].
    repeat progress (cbn [app]; rewrite <- ?app_assoc). reflexivity.
Qed.

Lemma ew3_ws hostv hs d w :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> ew3 hostv hs d = Some w -> qw_ok_ws w.
Proof.
  intros Hh E. apply ngx_h3_front_ws.
  exists hostv, false, (fun _ => d), hs, true, (concat d).
  split; [exact E|]. split; [exact Hh|]. intros _. reflexivity.
Qed.

Lemma ew3_next hostv hs d d' w w' :
  ew3 hostv hs d = Some w -> ew3 hostv hs (d ++ d') = Some w' ->
  qw_m w' = qw_m w /\ qw_t w' = qw_t w /\ is_prefix byte (pend w) (pend w') /\ is_prefix byte (pend w) (qw_bytes_sp w').
Proof.
  intros Ew Ew'. destruct (ew3_shape _ _ _ _ Ew) as (Hd & B & K). destruct (K _ _ Ew') as (Em & Et & B').
  rewrite (pend_shape _ _ _ B), (pend_shape _ _ _ B'), B', flat_map_app.
  split; [exact Em|]. split; [exact Et|]. split.
  - exists (flat_map (chunk1 hex) d'). rewrite !app_assoc. reflexivity.
  - exists (flat_map (chunk1 hex) d' ++ lastc). rewrite !app_assoc. reflexivity.
Qed.

Definition upd3 (rb : nat -> bytes) (s : nat) (x : bytes) : nat -> bytes := fun s' => if Nat.eqb s' s then x else rb s'.

Section Early3.
  Variables (reject : nat -> bool) (qpf : Qpack.qprofile) (sget : nat -> option field) (promised : nat).
  Variables (hostv : bytes) (mr2 : mreader request byte).

  Abbreviation st2 := (CompTrace.st byte qwrite request).
  Abbreviation Step2 := (CompTrace.Step byte qwrite request qw_bytes_sp qw_ok_ws_rt mr2).

  Record ej3 := EJ3 {
    q_c : QpackH3.qconn; q_rb : nat -> bytes; q_sk : list nat; q_rs : list nat;
    q_cm : list nat;                                   (** streams nginx started forwarding *)
    q_cur : option (nat * QpackH3.qconn * list field); (** the stream being forwarded, the QPACK
                                                           state and the section decoded at commit *)
    q_done : list (nat * QpackH3.qconn * bytes);       (** finished streams, as [H3Chain]'s log *)
    q_heads : list qwrite;
    q_s2 : st2 }.

  Definition sid3 (e : nat * QpackH3.qconn * bytes) : nat := fst (fst e).
  Definition cur_sid (S : ej3) : option nat := option_map (fun c => fst (fst c)) (q_cur S).
  Definition cview (rb : nat -> bytes) (s : nat) : option (bytes * list bytes) := view (H3Wire.h3_done reject (rb s)).

  Definition fupd (S : ej3) (sid : nat) (d : bytes) (fin : bool) cur done (s2 : st2) : ej3 :=
    EJ3 (q_c S) (upd3 (q_rb S) sid (q_rb S sid ++ d)) (q_sk S ++ (if fin then [sid] else [])) (q_rs S) (q_cm S)
        cur done (q_heads S) s2.

  Inductive QStep : ej3 -> ej3 -> Prop :=
  | QFrameOther S sid d fin : sid mod 4 = 0 -> ~ In sid (q_sk S) -> cur_sid S <> Some sid ->
      QStep S (fupd S sid d fin (q_cur S) (q_done S) (q_s2 S))
  | QFrameMore S sid d c0 hs hdr dd w : q_cur S = Some (sid, c0, hs) -> ~ In sid (q_sk S) ->
      cview (upd3 (q_rb S) sid (q_rb S sid ++ d)) sid = Some (hdr, dd) -> ew3 hostv hs dd = Some w ->
      s_fclosed _ _ _ (q_s2 S) = false ->
      QStep S (fupd S sid d false (q_cur S) (q_done S) (part2 (q_s2 S) (pend w)))
  | QFrameEnd S sid d c0 hs m w : q_cur S = Some (sid, c0, hs) -> ~ In sid (q_sk S) ->
      H3Wire.h3_front reject true (q_rb S sid ++ d) = H3Wire.NOk m -> ew3 hostv hs (H3Wire.n_data m) = Some w ->
      s_fclosed _ _ _ (q_s2 S) = false ->
      QStep S (fupd S sid d true None (q_done S ++ [(sid, c0, q_rb S sid ++ d)]) (done2 (q_s2 S) w))
  | QResetCur S sid c0 hs : q_cur S = Some (sid, c0, hs) ->
      QStep S (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S ++ [sid]) (q_cm S) None (q_done S) (q_heads S) (abort2 (q_s2 S)))
  | QResetOther S sid : cur_sid S <> Some sid ->
      QStep S (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S ++ [sid]) (q_cm S) (q_cur S) (q_done S) (q_heads S) (q_s2 S))
  | QQpack S ev c' : QpackH3.qc_step qpf sget promised (q_c S) ev = Some c' ->
      QStep S (EJ3 c' (q_rb S) (q_sk S) (q_rs S) (q_cm S) (q_cur S) (q_done S) (q_heads S) (q_s2 S))
  | QCommit S s hdr dd hs w : q_cur S = None -> ~ In s (q_cm S) -> ~ In s (q_rs S) -> ~ In s (q_sk S) ->
      cview (q_rb S) s = Some (hdr, dd) -> QpackH3.dq_conn s (q_c S) 0 hdr = H3Msg.QdOk hs ->
      ew3 hostv hs dd = Some w -> s_fclosed _ _ _ (q_s2 S) = false ->
      QStep S (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S) (q_cm S ++ [s]) (Some (s, q_c S, hs)) (q_done S)
                   (q_heads S ++ [w]) (part2 (q_s2 S) (pend w)))
  | QCommitWhole S s m hs w : q_cur S = None -> ~ In s (q_cm S) -> ~ In s (q_rs S) -> In s (q_sk S) ->
      H3Wire.h3_front reject true (q_rb S s) = H3Wire.NOk m ->
      QpackH3.dq_conn s (q_c S) 0 (H3Wire.n_header m) = H3Msg.QdOk hs ->
      ew3 hostv hs (H3Wire.n_data m) = Some w -> s_fclosed _ _ _ (q_s2 S) = false ->
      QStep S (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S) (q_cm S ++ [s]) None (q_done S ++ [(s, q_c S, q_rb S s)])
                   (q_heads S ++ [w]) (done2 (q_s2 S) w))
  | QBack S e s2' : StreamTrace.back_e qwrite e -> Step2 (q_s2 S) e s2' ->
      QStep S (EJ3 (q_c S) (q_rb S) (q_sk S) (q_rs S) (q_cm S) (q_cur S) (q_done S) (q_heads S) s2').

  Variable t0 : Qpack.dqtable.
  Definition qinit : ej3 := EJ3 (QpackH3.qc0 t0) (fun _ => []) [] [] [] None [] [] (init _ _ _).

  Inductive QReach : ej3 -> Prop :=
  | QR0 : QReach qinit
  | QRS S S' : QReach S -> QStep S S' -> QReach S'.

  (** ** The invariant *)
  Definition done_ok (e : nat * QpackH3.qconn * bytes) (w : qwrite) : Prop :=
    exists m hs, H3Wire.h3_front reject true (snd e) = H3Wire.NOk m /\
      QpackH3.dq_conn (sid3 e) (snd (fst e)) 0 (H3Wire.n_header m) = H3Msg.QdOk hs /\
      ew3 hostv hs (H3Wire.n_data m) = Some w.

  Definition QI (S : ej3) : Prop :=
    Forall2 done_ok (q_done S) (s_fwd _ _ _ (q_s2 S)) /\
    NoDup (map sid3 (q_done S)) /\
    Forall (fun e => In (sid3 e) (q_cm S) /\ In (sid3 e) (q_sk S)) (q_done S) /\
    match q_cur S with
    | Some (s, c0, hs) =>
        In s (q_cm S) /\ ~ In s (map sid3 (q_done S)) /\ ~ In s (q_sk S) /\ s_fclosed _ _ _ (q_s2 S) = false /\
        exists hdr dd w h, cview (q_rb S) s = Some (hdr, dd) /\ QpackH3.dq_conn s c0 0 hdr = H3Msg.QdOk hs /\
          ew3 hostv hs dd = Some w /\ In h (q_heads S) /\ qw_m h = qw_m w /\ qw_t h = qw_t w /\
          s_tail _ _ _ (q_s2 S) = pend w
    | None => s_tail _ _ _ (q_s2 S) = [] \/ s_fclosed _ _ _ (q_s2 S) = true
    end.

  Lemma upd3_same rb s x : upd3 rb s x s = x.
  Proof. unfold upd3. rewrite Nat.eqb_refl. reflexivity. Qed.

  Lemma upd3_ne rb s s' x : s' <> s -> upd3 rb s x s' = rb s'.
  Proof. intros Ne. unfold upd3. apply Nat.eqb_neq in Ne. rewrite Ne. reflexivity. Qed.

  Lemma cview_grow rb s d hdr dd :
    cview rb s = Some (hdr, dd) -> exists l, cview (upd3 rb s (rb s ++ d)) s = Some (hdr, dd ++ l).
  Proof.
    unfold cview. rewrite upd3_same. intros V. destruct (h3_done_app reject (rb s) d) as (fs' & E).
    rewrite E. exact (view_app _ _ _ _ V).
  Qed.

  Lemma not_in_done_cm (l : list (nat * QpackH3.qconn * bytes)) cm sk s :
    Forall (fun e => In (sid3 e) cm /\ In (sid3 e) sk) l -> ~ In s cm -> ~ In s (map sid3 l).
  Proof.
    intros F N X. apply in_map_iff in X as (e & <- & X). apply N. exact (proj1 (proj1 (Forall_forall _ _) F e X)).
  Qed.

  Lemma mono3 (l : list (nat * QpackH3.qconn * bytes)) cm sk cm' sk' :
    (forall s, In s cm -> In s cm') -> (forall s, In s sk -> In s sk') ->
    Forall (fun e => In (sid3 e) cm /\ In (sid3 e) sk) l -> Forall (fun e => In (sid3 e) cm' /\ In (sid3 e) sk') l.
  Proof. intros A B F. eapply Forall_impl; [|exact F]. intros e [X Y]. auto. Qed.

  Lemma back_keeps3 s e s' : StreamTrace.back_e qwrite e -> Step2 s e s' ->
    s_fwd _ _ _ s' = s_fwd _ _ _ s /\ s_tail _ _ _ s' = s_tail _ _ _ s /\ s_fclosed _ _ _ s' = s_fclosed _ _ _ s.
  Proof. intros B St. destruct St; cbn in B; try contradiction; cbn; auto. Qed.

  Lemma qinv_init : QI qinit.
  Proof. unfold QI, qinit. cbn. split; [constructor|]. split; [constructor|]. split; [constructor|]. left; reflexivity. Qed.

  Theorem qinv_step S S' : QI S -> QStep S S' -> QI S'.
  Proof.
    intros (I1 & I2 & I3 & I4) St.
    destruct St as [S sid d fin Hm Nk Nc
                   |S sid d c0 hs hdr dd w Ec Nk V Ew Fc
                   |S sid d c0 hs m w Ec Nk Ef Ew Fc
                   |S sid c0 hs Ec
                   |S sid Nc
                   |S ev c' Eq
                   |S s hdr dd hs w Ec Nm Nr Nk V Dq Ew Fc
                   |S s m hs w Ec Nm Nr Ik Ef Dq Ew Fc
                   |S e s2' B St2];
      unfold QI, fupd, part2, done2, abort2 in *;
      cbn [q_c q_rb q_sk q_rs q_cm q_cur q_done q_heads q_s2 s_fwd s_tail s_fclosed s_dlv s_got s_pos s_bclosed] in *.
    - (* a frame of another stream *)
      split; [exact I1|]. split; [exact I2|].
      split; [eapply mono3; [| |exact I3]; auto using in_or_app|].
      destruct (q_cur S) as [[[s c0] hs]|] eqn:Ec; [|exact I4].
      destruct I4 as (Hc & Hd & Hk & Hf & hdr & dd & w & h & V & Dq & Ew & Hh & Hm' & Ht & Htl).
      assert (Ne : s <> sid) by (intros E; apply Nc; unfold cur_sid; rewrite Ec; cbn; rewrite E; reflexivity).
      split; [exact Hc|]. split; [exact Hd|].
      split; [intros X; apply in_app_or in X as [X|X]; [exact (Hk X)|destruct fin; cbn in X; [destruct X as [<-|[]]; exact (Ne eq_refl)|exact X]]|].
      split; [exact Hf|]. exists hdr, dd, w, h. unfold cview in *. rewrite (upd3_ne _ _ _ _ Ne). repeat split; assumption.
    - (* more of the current stream *)
      rewrite Ec in I4. destruct I4 as (Hc & Hd & _ & _ & hdr0 & dd0 & w0 & h & V0 & Dq & Ew0 & Hh & Hm & Ht & Htl).
      destruct (cview_grow _ _ d _ _ V0) as (l & V1). rewrite V in V1. injection V1 as E1 E2. subst hdr dd.
      destruct (ew3_next _ _ _ _ _ _ Ew0 Ew) as (Em & Et & _ & _).
      split; [exact I1|]. split; [exact I2|].
      split; [eapply mono3; [| |exact I3]; auto using in_or_app|].
      rewrite Ec. split; [exact Hc|]. split; [exact Hd|]. split; [rewrite app_nil_r; exact Nk|]. split; [reflexivity|].
      exists hdr0, (dd0 ++ l), w, h. split; [exact V|]. split; [exact Dq|]. split; [exact Ew|].
      split; [exact Hh|]. split; [congruence|]. split; [congruence|reflexivity].
    - (* the current stream ends *)
      rewrite Ec in I4. destruct I4 as (Hc & Hd & _ & _ & hdr0 & dd0 & w0 & h & V0 & Dq & Ew0 & Hh & Hm & Ht & Htl).
      destruct (cview_grow _ _ d _ _ V0) as (l & V1). unfold cview in V1. rewrite upd3_same in V1.
      rewrite (front_view _ _ _ Ef) in V1. injection V1 as Eh Ed.
      split; [apply Forall2_app; [exact I1|constructor; [|constructor]]|].
      { exists m, hs. cbn. split; [exact Ef|]. split; [rewrite Eh; exact Dq|exact Ew]. }
      split; [rewrite map_app; apply NoDup_app; [exact I2|constructor; [intros []|constructor]|];
              intros x X1 X2; cbn in X2; destruct X2 as [<-|[]]; contradiction|].
      split; [apply Forall_app; split;
              [eapply mono3; [| |exact I3]; auto using in_or_app
              |constructor; [cbn; split; [exact Hc|apply in_or_app; right; left; reflexivity]|constructor]]|].
      left; reflexivity.
    - (* the current stream is reset *)
      rewrite Ec in I4.
      split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. right; reflexivity.
    - (* another stream is reset *)
      split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. exact I4.
    - (* QPACK *)
      split; [exact I1|]. split; [exact I2|]. split; [exact I3|]. exact I4.
    - (* nginx starts forwarding a stream *)
      rewrite Ec in I4. destruct I4 as [Tl|Fc']; [|rewrite Fc' in Fc; discriminate].
      split; [exact I1|]. split; [exact I2|].
      split; [eapply mono3; [| |exact I3]; auto using in_or_app|].
      split; [apply in_or_app; right; left; reflexivity|].
      split; [exact (not_in_done_cm _ _ _ _ I3 Nm)|]. split; [exact Nk|]. split; [reflexivity|].
      exists hdr, dd, w, w. split; [exact V|]. split; [exact Dq|]. split; [exact Ew|].
      split; [apply in_or_app; right; left; reflexivity|]. auto.
    - (* nginx forwards an ended stream whole *)
      rewrite Ec in I4. destruct I4 as [Tl|Fc']; [|rewrite Fc' in Fc; discriminate].
      split; [apply Forall2_app; [exact I1|constructor; [exists m, hs; cbn; auto|constructor]]|].
      split; [rewrite map_app; apply NoDup_app; [exact I2|constructor; [intros []|constructor]|];
              intros x X1 X2; cbn in X2; destruct X2 as [<-|[]]; exact (not_in_done_cm _ _ _ _ I3 Nm X1)|].
      split; [apply Forall_app; split;
              [eapply mono3; [| |exact I3]; auto using in_or_app
              |constructor; [cbn; split; [apply in_or_app; right; left; reflexivity|exact Ik]|constructor]]|].
      left; reflexivity.
    - destruct (back_keeps3 _ _ _ B St2) as (F1 & F2 & F3). rewrite F1, F2, F3. auto.
  Qed.

  Theorem qreach_inv S : QReach S -> QI S.
  Proof. induction 1 as [|S S' _ IH St]; [exact qinv_init|exact (qinv_step _ _ IH St)]. Qed.

  Lemma qheads_grow S S' : QStep S S' -> exists l, q_heads S' = q_heads S ++ l.
  Proof. intros St. destruct St; cbn; first [exists []; rewrite app_nil_r; reflexivity | eexists; reflexivity]. Qed.

  Hypothesis Hh : H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true.

  Lemma ew3_P hs d w h heads :
    ew3 hostv hs d = Some w -> In h heads -> rt_ok heads -> qw_m h = qw_m w -> qw_t h = qw_t w -> qw_ok_ws_rt w.
  Proof.
    intros Ew Ih Rt Em Et. split; [exact (ew3_ws _ _ _ _ Hh Ew)|].
    pose proof (proj1 (Forall_forall _ _) Rt h Ih) as R. cbn in R. unfold rt_target in R.
    rewrite <- Em, <- Et. exact R.
  Qed.

  Lemma pend3_lt hs d w : ew3 hostv hs d = Some w -> length (qw_bytes_sp w) - length lastc < length (qw_bytes_sp w).
  Proof. intros Ew. destruct (ew3_shape _ _ _ _ Ew) as (Hd & B & _). rewrite B, !length_app. cbn. lia. Qed.

  Abbreviation TR := (TReach byte qwrite request qw_bytes_sp qw_ok_ws_rt mr2).

  (** F5 (F3 for HTTP/3): hop 2 is an early-forwarding run. *)
  Theorem qreach_treach S : QReach S -> rt_ok (q_heads S) -> TR (q_s2 S).
  Proof.
    induction 1 as [|S S' H IH St]; intros Rt; [apply TR0|].
    destruct (qheads_grow _ _ St) as (l & El).
    assert (Rt0 : rt_ok (q_heads S)) by (unfold rt_ok in *; rewrite El in Rt; apply Forall_app in Rt; exact (proj1 Rt)).
    specialize (IH Rt0). pose proof (qreach_inv S H) as (I1 & I2 & I3 & I4).
    destruct St as [S sid d fin Hm Nk Nc
                   |S sid d c0 hs hdr dd w Ec Nk V Ew Fc
                   |S sid d c0 hs m w Ec Nk Ef Ew Fc
                   |S sid c0 hs Ec
                   |S sid Nc
                   |S ev c' Eq
                   |S s hdr dd hs w Ec Nm Nr Nk V Dq Ew Fc
                   |S s m hs w Ec Nm Nr Ik Ef Dq Ew Fc
                   |S e s2' B St2];
      cbn [fupd q_s2 q_heads] in *.
    - exact IH.
    - rewrite Ec in I4. destruct I4 as (_ & _ & _ & _ & hdr0 & dd0 & w0 & h & V0 & _ & Ew0 & Hi & Hm & Ht & Htl).
      destruct (cview_grow _ _ d _ _ V0) as (l' & V1). rewrite V in V1. injection V1 as E1 E2. subst hdr dd.
      destruct (ew3_next _ _ _ _ _ _ Ew0 Ew) as (Em & Et & Pre & _).
      eapply TRS; [exact IH|].
      exact (TPart _ _ _ _ _ _ (q_s2 S) w (length (qw_bytes_sp w) - length lastc)
               (ew3_P _ _ _ _ _ Ew Hi Rt0 ltac:(congruence) ltac:(congruence)) Fc (pend3_lt _ _ _ Ew)
               ltac:(rewrite Htl; exact Pre)).
    - rewrite Ec in I4. destruct I4 as (_ & _ & _ & _ & hdr0 & dd0 & w0 & h & V0 & _ & Ew0 & Hi & Hm & Ht & Htl).
      destruct (cview_grow _ _ d _ _ V0) as (l' & V1). unfold cview in V1. rewrite upd3_same in V1.
      rewrite (front_view _ _ _ Ef) in V1. injection V1 as _ Ed. rewrite Ed in Ew.
      destruct (ew3_next _ _ _ _ _ _ Ew0 Ew) as (Em & Et & _ & Pre).
      eapply TRS; [exact IH|].
      exact (TDone _ _ _ _ _ _ (q_s2 S) w (ew3_P _ _ _ _ _ Ew Hi Rt0 ltac:(congruence) ltac:(congruence)) Fc
               ltac:(rewrite Htl; exact Pre)).
    - rewrite Ec in I4. destruct I4 as (_ & _ & _ & Fc & _).
      eapply TRS; [exact IH|]. exact (TAbort _ _ _ _ _ _ (q_s2 S) Fc).
    - exact IH.
    - exact IH.
    - rewrite Ec in I4. destruct I4 as [Tl|Fc']; [|rewrite Fc' in Fc; discriminate].
      assert (Hi : In w (q_heads S ++ [w])) by (apply in_or_app; right; left; reflexivity).
      eapply TRS; [exact IH|].
      exact (TPart _ _ _ _ _ _ (q_s2 S) w (length (qw_bytes_sp w) - length lastc)
               (ew3_P _ _ _ _ _ Ew Hi Rt eq_refl eq_refl) Fc (pend3_lt _ _ _ Ew)
               ltac:(rewrite Tl; exists (firstn (length (qw_bytes_sp w) - length lastc) (qw_bytes_sp w)); reflexivity)).
    - rewrite Ec in I4. destruct I4 as [Tl|Fc']; [|rewrite Fc' in Fc; discriminate].
      assert (Hi : In w (q_heads S ++ [w])) by (apply in_or_app; right; left; reflexivity).
      eapply TRS; [exact IH|].
      exact (TDone _ _ _ _ _ _ (q_s2 S) w (ew3_P _ _ _ _ _ Ew Hi Rt eq_refl eq_refl) Fc
               ltac:(rewrite Tl; exists (qw_bytes_sp w); reflexivity)).
    - eapply TRS; [exact IH|]. exact (TBack _ _ _ _ _ _ (q_s2 S) e s2' B St2).
  Qed.

  Lemma done_policy e w : done_ok e w ->
    exists rin, H3Req reject (snd (fst e)) (sid3 e) (snd e) rin /\ NgxPolicy hostv rin (qw_full w).
  Proof.
    intros (m & hs & Ef & Dq & Ew).
    apply (f_policy reject hostv false (fun _ => H3Wire.n_data m)).
    exists m, hs, true. split; [exact Ef|]. split; [exact Dq|exact Ew].
  Qed.

  Hypothesis Hf2 : faithful_tr qw_bytes_sp qw_full_ws req_sim qw_ok_ws_rt mr2.
  Hypothesis Hs2 : accept_stable mr2.

  (** F5 (F4 for HTTP/3): the back end's i-th request is the i-th
      finished stream's, with the QPACK state at commit. *)
  Theorem early3_corresp S : QReach S -> rt_ok (q_heads S) ->
    (forall i a, nth_error (s_got _ _ _ (q_s2 S)) i = Some a ->
       exists s c0 x rin, nth_error (q_done S) i = Some (s, c0, x) /\ In s (q_cm S) /\ In s (q_sk S) /\
         H3Req reject c0 s x rin /\ R_h2 hostv rin a) /\
    NoDup (map sid3 (q_done S)) /\
    length (s_got _ _ _ (q_s2 S)) <= length (q_done S).
  Proof.
    intros H Rt. pose proof (qreach_treach S H Rt) as T.
    destruct (stream_safe _ _ _ _ _ _ _ _ _ Hf2 Hs2 _ T) as (_ & P & _).
    destruct (qreach_inv S H) as (I1 & I2 & I3 & _).
    pose proof (prefix_by_length _ _ _ P) as Lg. rewrite length_map in Lg.
    split; [|split; [exact I2|rewrite (Forall2_length I1); exact Lg]].
    intros i a Ea. destruct (Forall2_nth_l _ _ _ (prefix_by_k _ _ _ P) i a Ea) as (v & Ev & Hs).
    apply nth_error_firstn_some in Ev. rewrite nth_error_map in Ev.
    destruct (nth_error (s_fwd _ _ _ (q_s2 S)) i) as [w|] eqn:Ew; [|discriminate Ev]. injection Ev as <-.
    destruct (f2_nth _ _ _ _ _ I1 Ew) as ([[s c0] x] & Ed & Hw).
    destruct (done_policy _ _ Hw) as (rin & Er & Pol). cbn in Er.
    pose proof (proj1 (Forall_forall _ _) I3 _ (nth_error_In _ _ Ed)) as [Ic Ik]. cbn in Ic, Ik.
    exists s, c0, x, rin. split; [exact Ed|]. split; [exact Ic|]. split; [exact Ik|]. split; [exact Er|].
    exists (qw_full w). split; [exact Pol|exact Hs].
  Qed.
End Early3.
