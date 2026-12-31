(** * IV1097 (file DeltaRespPart): a response in chunks that has not all come:
      what HAProxy has read of it

    [IVLife.RplyPart.opens] has the head of a response with a length, or that
    ends with the connection.  [copens] has the head of one in chunks.

    [rstep]: HAProxy's reader of chunks (3.5.0, src/h1_htx.c,
    [h1_parse_msg_data], [h1_parse_chunk]; src/h1.c, [h1_parse_chunk_size],
    [h1_skip_chunk_crlf]), one piece at a time: the octets that it takes,
    the content that they give.  It may stop behind any piece, and inside
    the octets of a chunk, for want of octets or of room.  A size may have an
    extension; it is below 2^52.  A trailer section has no step.  Read from
    the code; that the C code runs so is not proved.

    - [front_read]: of a content in chunks that is behind these octets, by
      the strict grammar, the content that was read is a front part, and
      what is behind it goes on where the reader is;
    - [done_read]: at [RDone] the reader of whole responses ([HapChunked])
      takes the same octets, with the same content;
    - [read_in]: before that the octets taken are fewer than all.
    No axiom. *)
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response H1Ser RSer HapReqLine HapHeaders HapChunked.
From FvHttp Require Import Deviation ReqFwdSp.
From FvHttp Require HapReq HapResp Complete.
From DMCommon Require Import MsgText Facts Compose.
From DMHaproxy Require Import HapProxy.
From DMJoint Require HapCorr.
From IVLife Require RespText HapInterim HapRespSrc HapRespOut RplyLook.
From IVLife Require Import RespText HapRelay HapRespOut HapClose RespCut RplyPart.
From IVDelta Require Import DeltaSeqRead DeltaChunkOut DeltaClientChunk DeltaRespText.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The reader of chunks *)
Inductive rst := RSize | ROct (k : nat) | RCr | RTlr | RDone.
Inductive rstep : rst -> bytes -> bytes -> rst -> Prop :=
| R_size hs ext : matches chunk_size hs -> matches chunk_ext ext -> (N.of_nat (hex_value hs) < chunk_max)%N -> 0 < hex_value hs -> rstep RSize ((hs ++ ext) ++ crlf) [] (ROct (hex_value hs))
| R_oct x k : x <> [] -> length x <= k -> rstep (ROct k) x x (if length x =? k then RCr else ROct (k - length x))
| R_cr : rstep RCr crlf [] RSize
| R_zero zs ext : matches zeros zs -> matches chunk_ext ext -> rstep RSize ((zs ++ ext) ++ crlf) [] RTlr
| R_end : rstep RTlr crlf [] RDone.
(** The octets taken, the content. *)
Inductive rrun (s : rst) : bytes -> bytes -> rst -> Prop :=
| RR0 : rrun s [] [] s
| RRS w d s1 w1 d1 s2 : rstep s w d s1 -> rrun s1 w1 d1 s2 -> rrun s (w ++ w1) (d ++ d1) s2.
Lemma rrun_app s w d s1 : rrun s w d s1 -> forall w1 d1 s2, rrun s1 w1 d1 s2 -> rrun s (w ++ w1) (d ++ d1) s2.
Proof. induction 1 as [s|s w d s1 w1 d1 s2 S R IH]; intros * R'; [exact R'|]. rewrite <- !app_assoc. eapply RRS; [exact S|exact (IH _ _ _ R')]. Qed.
Lemma rrun_one s w d s1 : rstep s w d s1 -> rrun s w d s1.
Proof. intros S. rewrite <- (app_nil_r w), <- (app_nil_r d). eapply RRS; [exact S|constructor]. Qed.
Lemma rstep_some s w d s1 : rstep s w d s1 -> w <> [].
Proof. intros S E. destruct S; try discriminate E; try contradiction; apply app_eq_nil in E as (_ & E); discriminate E. Qed.

Lemma line_at hs ext z : matches chunk_size hs -> matches chunk_ext ext -> (N.of_nat (hex_value hs) < chunk_max)%N -> CLine (((hs ++ ext) ++ crlf) ++ z) hs ext z.
Proof.
  intros A B C. split; [|auto]. rewrite <- app_assoc. change (crlf ++ z) with (CR :: LF :: z). rewrite Spec.line_nocr. apply NgxChunked.next_line_crlf. intros I. apply in_app_or in I as [I|I]; [exact (hex_no_lf hs (proj2 (hex_of_size hs A)) I)|exact (ext_no_lf ext B I)].
Qed.
Lemma zero_max zs : matches zeros zs -> (N.of_nat (hex_value zs) < chunk_max)%N.
Proof. intros Z. rewrite (zeros_value _ Z). reflexivity. Qed.

(** ** Where it stands in a content that is all there *)
(** [y]: the octets still to come of it, with what is behind it. *)
Definition Rest_of (s : rst) (y b : bytes) (tr : list field) (z : bytes) : Prop := match s with
  | RSize => Chunked strict y b tr z
  | ROct k => exists x y' b', y = x ++ crlf ++ y' /\ b = x ++ b' /\ length x = k /\ Chunked strict y' b' tr z
  | RCr => exists y', y = crlf ++ y' /\ Chunked strict y' b tr z
  | RTlr => b = [] /\ Fields strict PTrailer None false y tr z
  | RDone => b = [] /\ y = z end.
Lemma fields_end z tr z' : Fields strict PTrailer None false (crlf ++ z) tr z' -> tr = [] /\ z' = z.
Proof.
  assert (P : pline strict PTrailer (crlf ++ z) = LOk [] z) by reflexivity. intros H.
  inversion H as [cur first x x' o E F|cur first x x1 n r o fs x' E M F G|cur first x x1 n w r o fs x' W E M N I F G|x x1 b c fs x' C E I G|]; subst; try (rewrite P in E; try (injection E as E _; destruct n; discriminate E)); try discriminate.
  - injection E as <-. cbn in F. injection F as <-. auto.
Qed.
Lemma front_step s w d s1 : rstep s w d s1 -> s <> ROct 0 -> forall y b tr z, Rest_of s (w ++ y) b tr z -> exists b', b = d ++ b' /\ Rest_of s1 y b' tr z.
Proof.
  intros S Lv y b tr z H. destruct S as [hs ext A B C P|x k N L| |zs ext A B|]; cbn [Rest_of] in *.
  - exists b. split; [reflexivity|]. pose proof (line_at hs ext y A B C) as Li. inversion H as [x0 x1 zs ex tr0 x' E Hz Hx HF|x0 x1 hs0 ex d0 x2 data tr0 x' E Hs Hx Hpos Hd Ex HC]; subst.
    + destruct (cline_one _ _ _ _ strict _ _ _ Li eq_refl E (zeros_size _ Hz) Hx) as (-> & _). pose proof (zeros_value _ Hz). lia.
    + destruct (cline_one _ _ _ _ strict _ _ _ Li eq_refl E Hs Hx) as (-> & Ez). exists d0, x2, data. auto.
  - destruct H as (x0 & y' & b' & E & -> & Lx & C). assert (Q : exists x2, x0 = x ++ x2 /\ y = x2 ++ crlf ++ y').
    { assert (L' : length x <= length x0) by lia. exists (skipn (length x) x0). pose proof (f_equal (firstn (length x)) E) as F. pose proof (f_equal (skipn (length x)) E) as G. rewrite firstn_app_len, firstn_app, (proj2 (Nat.sub_0_le _ _) L') in F. rewrite skipn_app_len, skipn_app, (proj2 (Nat.sub_0_le _ _) L') in G. cbn [firstn skipn] in F, G. rewrite app_nil_r in F.
      split; [|exact G]. rewrite F at 1. symmetry. apply firstn_skipn. }
    destruct Q as (x2 & -> & ->). rewrite length_app in Lx. exists (x2 ++ b'). split; [symmetry; apply app_assoc|]. destruct (Nat.eqb_spec (length x) k) as [Q|Q]; cbn [Rest_of].
    + assert (x2 = []) as -> by (destruct x2; [reflexivity|cbn in Lx; lia]). exists y'. auto.
    + exists x2, y', b'. repeat split; [lia|exact C].
  - destruct H as (y' & E & C). apply app_inv_head in E as ->. exists b. auto.
  - exists b. split; [reflexivity|]. pose proof (line_at zs ext y (zeros_size _ A) B (zero_max _ A)) as Li. inversion H as [x0 x1 zs0 ex tr0 x' E Hz Hx HF|x0 x1 hs0 ex d0 x2 data tr0 x' E Hs Hx Hpos Hd Ex HC]; subst.
    + destruct (cline_one _ _ _ _ strict _ _ _ Li eq_refl E (zeros_size _ Hz) Hx) as (_ & ->). auto.
    + destruct (cline_one _ _ _ _ strict _ _ _ Li eq_refl E Hs Hx) as (-> & _). pose proof (zeros_value _ A). lia.
  - destruct H as (-> & F). destruct (fields_end _ _ _ F) as (_ & ->). exists []. auto.
Qed.
Lemma rstep_live s w d s1 : rstep s w d s1 -> s1 <> ROct 0.
Proof. intros S. destruct S as [hs ext A B C P|x k N L| |zs ext A B|]; try discriminate; [intros [= Q]; lia|]. destruct (Nat.eqb_spec (length x) k); [discriminate|]. intros [= Q]. lia. Qed.
Lemma rrun_live s w d s1 : rrun s w d s1 -> s <> ROct 0 -> s1 <> ROct 0.
Proof. induction 1 as [s|s w d s1 w1 d1 s2 S R IH]; intros L; [exact L|]. exact (IH (rstep_live _ _ _ _ S)). Qed.
Lemma front_run s w d s1 : rrun s w d s1 -> s <> ROct 0 -> forall y b tr z, Rest_of s (w ++ y) b tr z -> exists b', b = d ++ b' /\ Rest_of s1 y b' tr z.
Proof.
  induction 1 as [s|s w d s1 w1 d1 s2 S R IH]; intros L y b tr z H; [exists b; auto|]. rewrite <- app_assoc in H. destruct (front_step _ _ _ _ S L _ _ _ _ H) as (b1 & -> & H1). destruct (IH (rstep_live _ _ _ _ S) _ _ _ _ H1) as (b2 & -> & H2). exists b2. rewrite app_assoc. auto.
Qed.
Theorem front_read w d s y b tr z : rrun RSize w d s -> Chunked strict (w ++ y) b tr z -> exists b', b = d ++ b' /\ Rest_of s y b' tr z.
Proof. intros R C. exact (front_run _ _ _ _ R ltac:(discriminate) y b tr z C). Qed.
(** At the end it is all of it, and no more. *)
Corollary whole_read w d y b tr z : rrun RSize w d RDone -> Chunked strict (w ++ y) b tr z -> d = b /\ y = z.
Proof. intros R C. destruct (front_read _ _ _ _ _ _ _ R C) as (b' & -> & (-> & ->)). rewrite app_nil_r. auto. Qed.
Lemma rest_len s y b tr z : Rest_of s y b tr z -> s <> RDone -> length z < length y.
Proof.
  destruct s as [|k| | |]; cbn [Rest_of]; intros H N; [exact (Chunked_length _ _ _ _ _ H)| | | |congruence].
  - destruct H as (x & y' & b' & -> & _ & _ & C). apply Chunked_length in C. rewrite !length_app. cbn. lia.
  - destruct H as (y' & -> & C). apply Chunked_length in C. rewrite length_app. cbn. lia.
  - destruct H as (_ & F). apply Complete.Fields_length in F. exact F.
Qed.
Lemma rest_le s y b tr z : Rest_of s y b tr z -> length z <= length y.
Proof. intros H. destruct s; try (apply Nat.lt_le_incl, (rest_len _ _ _ _ _ H); discriminate). destruct H as (_ & ->). apply le_n. Qed.

(** ** All of it, for the reader of whole responses *)
Definition Hap_rest (s : rst) (w d : bytes) (z : bytes) : Prop := match s with
  | RSize => HapChunked (w ++ z) d [] z
  | ROct k => exists x w' d', w = x ++ crlf ++ w' /\ d = x ++ d' /\ length x = k /\ HapChunked (w' ++ z) d' [] z
  | RCr => exists w', w = crlf ++ w' /\ HapChunked (w' ++ z) d [] z
  | RTlr => w = crlf /\ d = []
  | RDone => w = [] /\ d = [] end.
Lemma done_run s w d s1 : rrun s w d s1 -> s1 = RDone -> forall z, Hap_rest s w d z.
Proof.
  induction 1 as [s|s w d s1 w1 d1 s2 S R IH]; intros E z; [subst s; split; reflexivity|]. specialize (IH E z). clear E R. destruct S as [hs ext A B C P|x k N L| |zs ext A B|]; cbn [Hap_rest app] in *.
  - destruct IH as (x & w' & d' & -> & -> & Lx & H). rewrite <- app_assoc. apply (HC_chunk _ hs ext ((x ++ crlf ++ w') ++ z) x (w' ++ z)); [apply line_at; assumption|exact P|exact Lx|rewrite <- !app_assoc; reflexivity|exact H].
  - destruct (Nat.eqb_spec (length x) k) as [E|E]; cbn [Hap_rest] in IH.
    + destruct IH as (w' & -> & H). exists x, w', d1. auto.
    + destruct IH as (x1 & w' & d' & -> & -> & Lx & H). exists (x ++ x1), w', d'. rewrite length_app, <- !app_assoc. repeat split; [lia|exact H].
  - exists w1. auto.
  - destruct IH as (-> & ->). rewrite <- app_assoc. eapply (HC_last _ zs ext (crlf ++ z) []); [apply line_at; [exact (zeros_size _ A)|exact B|exact (zero_max _ A)]|exact A| |reflexivity|reflexivity].
    eapply F_end; reflexivity.
  - destruct IH as (-> & ->). auto.
Qed.
Theorem done_read w d z : rrun RSize w d RDone -> hap_chunked (w ++ z) = CDone d [] z.
Proof. intros R. apply hap_chunked_refines. exact (done_run _ _ _ _ R eq_refl z). Qed.

(** ** The head *)
Definition copens (m x : bytes) : option ohead :=
  match HapResp.prun HapResp.PBefore x with
  | HapResp.PDone v code why x1 =>
      match hap_headers false ix0r x1 with
      | HapHeaders.HDone s fs x2 =>
          let mt := HapReq.find_meth m in let v11 := HapReq.ver11 v in
          if negb (HapResp.head_ok code v s fs) then None
          else if code <? 200 then None
          else if HapReq.is_connect mt && (code <? 300) then None
          else if (code =? 204) || (code =? 304) || match mt with HapReq.MHead => true | _ => false end then None
          else if ix_te s then Some (Oh v code why fs (length x - length x2) BEnd (ix_clo s || negb (v11 || ix_kal s) || (ix_te s && negb v11)))
          else None
      | _ => None end
  | _ => None end.
Lemma copens_cut m x h : copens m x = Some h -> exists a r, x = a ++ r /\ oh_len h = length a /\ a <> [] /\ (forall z, copens m (a ++ z) = Some h) /\ exists v w, HapResp.prun HapResp.PBefore x = HapResp.PDone v (oh_code h) (oh_why h) w.
Proof.
  unfold copens. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |] eqn:P; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate.
  destruct (prun_cut _ _ _ _ _ _ P) as (a & -> & A). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & Bc). intros E. exists (a ++ b), x2. rewrite app_assoc. split; [reflexivity|].
  assert (Nz : a ++ b <> []) by (intros Q; apply app_eq_nil in Q as (-> & _); specialize (A []); discriminate A).
  assert (L : forall z : bytes, length ((a ++ b) ++ z) - length z = length (a ++ b)) by (intros z; rewrite length_app; lia).
  assert (G : oh_len h = length (a ++ b) /\ oh_code h = code /\ oh_why h = w).
  { rewrite <- (L x2), <- app_assoc. repeat match type of E with context [if ?c then _ else _] => destruct c; try discriminate E end; injection E as <-; auto. }
  destruct G as (G1 & G2 & G3). split; [exact G1|]. split; [exact Nz|]. split; [|exists v, (b ++ x2); rewrite G2, G3; reflexivity].
  intros z. rewrite <- app_assoc, A, Bc, app_assoc, L. rewrite app_assoc, L in E. exact E.
Qed.
Theorem copens_more m x h y : copens m x = Some h -> copens m (x ++ y) = Some h /\ 0 < oh_len h <= length x /\ content h (x ++ y) = content h x ++ y.
Proof.
  intros E. destruct (copens_cut _ _ _ E) as (a & r & -> & L & Nz & A & _). split; [rewrite <- app_assoc; apply A|]. split; [rewrite L, length_app; destruct a; [congruence|cbn; lia]|]. unfold content. apply RplyLook.skipn_less. rewrite L, length_app. lia.
Qed.
Lemma copens_end m x h : copens m x = Some h -> oh_bound h = BEnd /\ m <> s_HEAD /\ 200 <= oh_code h.
Proof.
  unfold copens. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |]; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |]; try discriminate.
  rewrite HapResp.is_head_find. destruct (negb _); [discriminate|]. destruct (Nat.ltb_spec code 200); [discriminate|]. destruct (_ && _); [discriminate|]. destruct (bytes_eqb m s_HEAD) eqn:Hd; [rewrite orb_true_r; discriminate|]. destruct (_ || _); [discriminate|]. destruct (ix_te s); [|discriminate].
  intros [= <-]. split; [reflexivity|]. split; [|assumption]. intros ->. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Hd. discriminate Hd.
Qed.
(** The head and all chunks: a whole response. *)
Theorem copens_whole m x h w d y : copens m x = Some h -> content h x = w ++ y -> rrun RSize w d RDone ->
  let t := firstn (oh_len h + length w) x in Reads1 true m t y (whole h d) /\ length t = oh_len h + length w /\ x = t ++ y.
Proof.
  intros E Ec R t. destruct (copens_more _ _ _ [] E) as (_ & Lh & _). assert (Ex : x = t ++ y).
  { unfold t. rewrite <- (firstn_skipn (oh_len h + length w) x) at 1. f_equal. rewrite Nat.add_comm, <- List.skipn_skipn. fold (content h x). rewrite Ec. apply skipn_app_len. }
  assert (Lx : length x = oh_len h + length w + length y) by (pose proof (f_equal (@length _) Ec) as Q; unfold content in Q; rewrite length_skipn, length_app in Q; lia).
  split; [|split; [unfold t; rewrite length_firstn; lia|exact Ex]]. unfold Reads1. rewrite <- Ex. destruct (copens_cut _ _ _ E) as (_ & _ & _ & _ & _ & _ & P). split; [|split; [destruct P as (v & w0 & P); exists v, (oh_why h), w0; exact P|exact (proj2 (proj2 (copens_end _ _ _ E)))]].
  unfold copens in E. unfold HapResp.hap_resp. cbn [HapResp.hap_resp_go]. destruct (HapResp.prun HapResp.PBefore x) as [v code w0 x1| |] eqn:P0; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate.
  assert (Ex2 : x2 = skipn (length x - length x2) x).
  { destruct (prun_cut _ _ _ _ _ _ P0) as (a & -> & _). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & _). rewrite app_assoc, length_app, Nat.add_sub, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (negb _); [discriminate|]. destruct (Nat.ltb_spec code 200) as [|C2]; [discriminate|]. cbn [andb]. rewrite (proj2 (Nat.leb_le 200 code) C2), andb_true_r.
  destruct (HapReq.is_connect _ && _) eqn:Cn; [discriminate|]. rewrite orb_false_r. destruct (Nat.eqb_spec code 101) as [->|_]; [lia|].
  destruct ((code =? 204) || (code =? 304) || _); [discriminate|]. destruct (ix_te s) eqn:Te; [|discriminate]. injection E as <-. unfold content in Ec. cbn [oh_len] in Ec. rewrite <- Ex2 in Ec. rewrite Ec, (done_read _ _ _ R). reflexivity.
Qed.
(** What nginx wrote in chunks has no head with a length ([opens]). *)
Theorem opens_chk m r o y h : O.resp_ok r -> Chk_resp m r o -> opens m (ngx_chk r o ++ y) = Some h -> False.
Proof.
  intros Ok [Nh Nb _] H. unfold ngx_chk in H. rewrite <- app_assoc in H. unfold opens in H. destruct (HapResp.prun HapResp.PBefore _) as [v0 code why x| |] eqn:P; try discriminate H. destruct (hap_headers false ix0r x) as [s fs x2| |] eqn:Hh; try discriminate H.
  destruct (chk_head r _ _ _ _ _ _ _ _ Ok P Hh) as (-> & -> & -> & -> & (T & _) & _). destruct (negb _); [discriminate H|]. destruct (_ <? 200); [discriminate H|]. destruct (_ && _); [discriminate H|].
  rewrite HapResp.is_head_find in H. fold (O.no_body (O.r_code r)) in H. rewrite Nb, T in H. replace (bytes_eqb m s_HEAD) with false in H by (symmetry; destruct (bytes_eqb m s_HEAD) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|reflexivity]). discriminate H.
Qed.
(** The other way round: what nginx wrote with a length has no head in chunks. *)
Theorem copens_len m r y h : O.resp_ok r -> (N.of_nat (length (O.r_body r)) <= ullong_max)%N -> copens m (O.resp_text m r ++ y) = Some h -> False.
Proof.
  intros Ok Le H.
  assert (Tx : O.resp_text m r ++ y = s_HTTP11 ++ SP :: st_bytes (O.r_code r) ++ SP :: O.r_why r ++ CR :: LF :: (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y))
    by (unfold O.resp_text, msg_text; change field_line with ser_field_sp; repeat (cbn [app CRLF_b]; repeat rewrite <- app_assoc); reflexivity).
  pose proof (O.ro_code _ Ok) as Hc. pose proof (RespText.prun_line (O.r_code r) (O.r_why r) (flat_map ser_field_sp (O.resp_fields r) ++ CRLF_b ++ O.resp_body m r ++ y) ltac:(lia) (O.ro_why _ Ok)) as P.
  unfold copens in H. rewrite Tx, P in H. destruct (hap_headers false ix0r _) as [s fs x2| |] eqn:Hh; try discriminate H.
  destruct (head_end _ _ _ _ _ (fields_ok r Ok) Hh) as (-> & Ix). destruct (fields_index r s fs Ok Le Ix) as (T & _). rewrite T in H.
  repeat match type of H with context [if ?c then _ else _] => destruct c; try discriminate H end.
Qed.
Lemma copens_100 m z : copens m (DMNginx.NgxSide.s100 ++ z) = None.
Proof.
  unfold copens. change (HapResp.prun HapResp.PBefore (DMNginx.NgxSide.s100 ++ z)) with (HapResp.PDone [x48; x54; x54; x50; x2f; x31; x2e; x31] 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] (CRLF_b ++ z)). cbv beta iota.
  match goal with |- context [HapHeaders.hap_headers ?a ?b ?c] => destruct (HapHeaders.hap_headers a b c) end; [|reflexivity|reflexivity]. destruct (negb _); reflexivity.
Qed.
(** What the head says, of a response that nginx wrote in chunks. *)
Theorem copens_chk m r o y h : O.resp_ok r -> copens m (ngx_chk r o ++ y) = Some h -> oh_why h = O.r_why r /\ oh_code h = O.r_code r /\ oh_len h = length (ngx_head r) /\ content h (ngx_chk r o ++ y) = o ++ y.
Proof.
  intros Ok H. unfold ngx_chk in *. rewrite <- app_assoc in *. unfold copens in H. destruct (HapResp.prun HapResp.PBefore _) as [v0 code why x| |] eqn:P; try discriminate H. destruct (hap_headers false ix0r x) as [s fs x2| |] eqn:Hh; try discriminate H.
  destruct (chk_head r _ _ _ _ _ _ _ _ Ok P Hh) as (-> & -> & -> & -> & _).
  assert (Q : length (ngx_head r ++ o ++ y) - length (o ++ y) = length (ngx_head r)) by (rewrite (length_app (ngx_head r)); lia).
  assert (G : oh_why h = O.r_why r /\ oh_code h = O.r_code r /\ oh_len h = length (ngx_head r)) by (rewrite Q in H; repeat match type of H with context [if ?c then _ else _] => destruct c; try discriminate H end; injection H as <-; auto).
  destruct G as (G1 & G2 & G3). repeat split; auto. unfold content. rewrite G3. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.
(** What HAProxy has read of it is a front part of the content that nginx
    gave, and does not reach beyond that response. *)
Theorem read_in m r o x z u h w y d s : O.resp_ok r -> Chk_resp m r o -> x ++ z = ngx_chk r o ++ u -> copens m x = Some h -> content h x = w ++ y -> rrun RSize w d s ->
  (exists b, O.r_body r = d ++ b /\ (s = RDone -> b = [])) /\ oh_len h + length w <= length (ngx_chk r o).
Proof.
  intros Ok [_ _ Bd] Ex H Ec R. destruct (copens_more _ _ _ z H) as (H' & _ & Ec'). rewrite Ex in H', Ec'. destruct (copens_chk _ _ _ _ _ Ok H') as (_ & _ & L & C). rewrite C, Ec, <- app_assoc in Ec'.
  pose proof (out_whole _ _ _ u Bd) as Ch. rewrite Ec' in Ch. destruct (front_read _ _ _ _ _ _ _ R Ch) as (b & Eb & Rs). split; [exists b; split; [exact Eb|intros ->; exact (proj1 Rs)]|].
  pose proof (rest_le _ _ _ _ _ Rs) as Le. apply (f_equal (@length _)) in Ec'. rewrite !length_app in *. unfold ngx_chk. rewrite length_app. lia.
Qed.
