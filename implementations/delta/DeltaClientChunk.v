(** * IV1074 (file DeltaClientChunk): what a client wrote in chunked form and
      what HAProxy read of it

    [HapHF.hap_ahead] compares a request that HAProxy completed with the one
    that the strict grammar reads at the same place, for a request without
    Transfer-Encoding.  Here is the other form.

    - [chunks_same]: the chunks that HAProxy took and the chunked body of the
      strict grammar: the same content, and the trailer section begins at the
      same octet.  Nothing is assumed about HAProxy's reading of trailers;
    - [reads_chunked]: so for a completed request, the content that HAProxy
      holds is the client's; and [used_part], in the middle of a request, for
      the content that it has taken so far;
    - [TlrReads]: a finished trailer call reads the section as the reference's
      function does.  A premise about the program, as [HeadReads] is for the
      header section; the two are not proved here;
    - [any_ahead]: with it, for a request in either form: the same control
      data, content and fields, the end at the same octet, and the trailer
      fields are the client's as HAProxy filters them.
    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec HFOctets HapReqLine HapHeaders HapChunked HapReq HapFull PCHapStage.
From FvHttp Require Import Facts.
From FvHttp Require LlhttpReq Mono.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapDemux HapFinal.
From FvHapBridge Require Import HapCandFns IVHapCand HeadSpec.
From IVHF Require Import HapHF.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** ** The chunks *)

(** One size line is read in one way. *)
Lemma cline_one x hs ext z q hs' ext' z' : CLine x hs ext z -> bare_cr_chunk q = false -> line false (bare_cr_chunk q) x = LOk (hs' ++ ext') z' ->
  matches chunk_size hs' -> matches chunk_ext ext' -> hs' = hs /\ z' = z.
Proof.
  intros (E & S & X & _) B E' S' X'. rewrite B, E in E'. injection E' as Eh <-. split; [|reflexivity].
  assert (D : forall e, matches chunk_ext e -> LlhttpReq.hdnh e).
  { intros [|c e] M; [exact I|]. pose proof (first_ok_sound _ _ _ _ chunk_ext_first M) as F. unfold not_hexdig in F. apply negb_true_iff in F. exact F. }
  destruct (LlhttpReq.hex_split hs ext hs' ext' (proj2 (hex_of_size hs S)) (proj2 (hex_of_size hs' S')) (D _ X) (D _ X') Eh) as (-> & _). reflexivity.
Qed.

Lemma chunk_step q l n p x b tr y : bare_cr_chunk q = false -> size_line l = SzLine n [] -> (0 < n)%N -> Chunked q (l ++ x) b tr y -> 
  exists d x2 b2, x = d ++ CR :: LF :: x2 /\ N.of_nat (length d) = n /\ b = d ++ b2 /\ Chunked q x2 b2 tr y /\ (forall z, x = p ++ z -> (N.of_nat (length p) <= n)%N -> exists d2, d = p ++ d2 /\ z = d2 ++ CR :: LF :: x2).
Proof.
  intros B Hl Hn Hc. destruct (chunk_line_back _ _ _ (size_line_at _ _ x Hl)) as (hs & ext & L & Ev).
  inversion Hc as [x0 x1 zs ex tr0 x' E Hz Hx HF|x0 x1 hs0 ex d0 x2 data tr0 x' E Hs Hx Hpos Hd Ex HC]; subst.
  { destruct (cline_one _ _ _ _ _ _ _ _ L B E (zeros_size _ Hz) Hx) as (-> & _). pose proof (zeros_value _ Hz). lia. }
  destruct (cline_one _ _ _ _ _ _ _ _ L B E Hs Hx) as (-> & Ez). exists d0, x2, data. split; [congruence|]. split; [lia|]. split; [reflexivity|]. split; [exact HC|].
  intros z Exz Lp. rewrite Exz in Ez. assert (Lp' : length p <= length d0) by lia.
  exists (skipn (length p) d0). pose proof (f_equal (firstn (length p)) Ez) as F. pose proof (f_equal (skipn (length p)) Ez) as G.
  rewrite firstn_app_len, firstn_app, (proj2 (Nat.sub_0_le _ _) Lp'), app_nil_r in F. rewrite skipn_app_len, skipn_app, (proj2 (Nat.sub_0_le _ _) Lp') in G. split; [|symmetry; exact G].
  rewrite <- F at 1. symmetry. apply firstn_skipn.
Qed.

(** The chunks taken so far, at any moment. *)
Lemma chunks_front q w d x b tr y : bare_cr_chunk q = false -> HChunks' w d -> Chunked q (w ++ x) b tr y -> exists b2, b = d ++ b2 /\ Chunked q x b2 tr y.
Proof.
  intros B H. revert b. induction H as [|l n p w d Hl Hn Hp H IH]; intros b Hc; [exists b; auto|].
  rewrite <- !app_assoc in Hc. destruct (chunk_step _ _ _ p _ _ _ _ B Hl Hn Hc) as (d0 & x2 & b1 & Ex & Ld & -> & HC & F). destruct (F _ eq_refl ltac:(lia)) as (d2 & -> & Ez).
  assert (d2 = []) as -> by (rewrite length_app in Ld; destruct d2; [reflexivity|cbn in Ld; lia]). injection Ez as <-. rewrite app_nil_r. destruct (IH _ HC) as (b2 & -> & HC'). exists b2. rewrite app_assoc. auto.
Qed.

Theorem chunks_same q w d g t b tr y : bare_cr_chunk q = false -> HChunks' w d -> size_line g = SzLine 0 [] -> Chunked q (w ++ g ++ t) b tr y ->
  b = d /\ Fields q PTrailer None false t tr y.
Proof.
  intros B H Hg Hc. destruct (chunks_front _ _ _ _ _ _ _ B H Hc) as (b2 & -> & Hc'). clear Hc. destruct (chunk_line_back _ _ _ (size_line_at _ _ t Hg)) as (hs & ext & L & Ev).
  inversion Hc' as [x x1 zs ex tr0 x' E Hz Hx HF|x x1 hs0 ex d0 x2 data tr0 x' E Hs Hx Hpos Hd Ex HC]; subst.
  - destruct (cline_one _ _ _ _ _ _ _ _ L B E (zeros_size _ Hz) Hx) as (_ & ->). rewrite app_nil_r. auto.
  - destruct (cline_one _ _ _ _ _ _ _ _ L B E Hs Hx) as (-> & _). lia.
Qed.

(** ** From the header section on *)

(** Where the section of a request with a Transfer-Encoding ends, a chunked
    body begins, for the strict grammar too. *)
Lemma at_body p x t k z q y c : head_dec x = HdDone t k z -> Req p x q y c -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) <> [] ->
  k = BChunk /\ Chunked p z (req_body q) (req_trailers q) y.
Proof.
  unfold head_dec. destruct (hap_reqline x) as [[[m u] v] x1| |] eqn:E1; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs0 x2| |] eqn:E2; try discriminate.
  destruct (uri_check _ _ _); [|discriminate]. destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|].
  destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|]. intros H HR Nc NT.
  apply hap_reqline_refines in E1. destruct (hap_fields_back false _ x1 ix0 [] s fs0 x2 E2) as (fsH & out & HX & Hi & _).
  inversion HR as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead _ _ _ _ Hb _]; subst.
  destruct (hap_rl_agree p x m u v x1 _ fsq x1q E1 Hhead) as (Em & _ & _ & HF). injection Em as -> _ _.
  destruct (hap_det p false x1 fsH x2 HX None true fsq x1q HF) as (o & Ho & -> & ->). injection Ho as <-.
  pose proof (index_all_te false _ ix0 s out Hi) as Ete. cbn [app req_fields req_method req_body req_trailers ix_te ix0 orb] in *.
  destruct (is_connect (find_meth m)) eqn:Ec.
  { exfalso. apply Nc. unfold ReqBody in Hb. rewrite is_connect_find in Ec. apply bytes_eqb_eq in Ec. exact Ec. }
  unfold ReqBody in Hb. rewrite <- is_connect_find, Ec in Hb.
  assert (T : ix_te s = true) by (rewrite Ete; destruct (field_values s_transfer_encoding fsH); [contradiction NT; reflexivity|reflexivity]). rewrite T in H. injection H as <- <- <-.
  split; [reflexivity|]. inversion Hb as [? ? ? ? Hte1 _ _ _ _ _ _ _ _ Hch|? ? ? ? Hte1|? Hte1 _]; subst; [exact Hch|contradiction..].
Qed.

Definition TlrReads (T : hstages) : Prop := forall t x ts, st_tlr T (t ++ x) (TrDone (length t) ts) -> forall y, trailers (t ++ y) = CDone [] ts y.

(** What HAProxy read as the body, where the client wrote a chunked one. *)
Theorem reads_chunked T p c wb r z q y cl : HeadReads T -> (Z.of_nat (length c) <= 2147483647)%Z -> Reads T c wb r -> bare_cr_chunk p = false ->
  Req p (c ++ wb ++ z) q y cl -> req_method q <> m_connect -> field_values s_transfer_encoding (req_fields q) <> [] ->
  r_data r = req_body q /\ exists u t x, wb = u ++ t /\ st_tlr T (t ++ x) (TrDone (length t) (r_tlrs r)) /\ hap_chunked (wb ++ z) = pre (r_data r) (trailers (t ++ z)) /\
    Fields p PTrailer None false (t ++ z) (req_trailers q) y.
Proof.
  intros HR Bc (st & len & (x & Hh) & B) P RQ Nc NT. pose proof Nc as Nc'. rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh Bc RQ) in Nc'.
  destruct (proj2 (head_at _ _ _ _ _ _ _ _ HR Hh Bc) Nc') as (t & k & Kk & Hk & _ & _).
  destruct (at_body _ _ _ _ _ _ _ _ (Kk _) RQ Nc NT) as (-> & Ch). cbn in Hk.
  inversion B as [Es E1 E2 E3|d Es Ed E1 E2 E3|w d g t' x' ts Es Hc Hg Ht E1 E2 E3]; subst; try discriminate Es.
  rewrite <- !app_assoc in Ch. apply hchunks_front in Hc. destruct (chunks_same _ _ _ _ _ _ _ _ P Hc Hg Ch) as (Eb & HF).
  split; [congruence|]. exists (w ++ g), t', x'. split; [apply app_assoc|]. split; [exact Ht|]. split; [|exact HF].
  rewrite <- !app_assoc, (chunks_cand _ _ Hc), hap_chunked_unfold, (size_line_at _ _ _ Hg). reflexivity.
Qed.

(** ** One request, in either form *)
Definition One_host (q : request) : Prop := exists h, field_values s_host (req_fields q) = [h].
(** The trailer fields of the client as HAProxy keeps them. *)
Definition Kept_tlr (q : request) (ts : list field) : Prop := exists s, index_all true ix0 (req_trailers q) = Some (s, ts).

Theorem reads_any T p c wb r z q y cl : HeadReads T -> TlrReads T -> (Z.of_nat (length c) <= 2147483647)%Z -> Reads T c wb r -> bare_cr_chunk p = false ->
  Req p (c ++ wb ++ z) q y cl -> req_method q <> m_connect ->
  Kept_tlr q (r_tlrs r) /\ exists cl', hap_req (c ++ wb ++ z) = RAccept (hl_m (r_line r)) (hl_u (r_line r)) (hl_v (r_line r)) (r_hdrs r) (r_data r) (r_tlrs r) z cl'.
Proof.
  intros HR HT Bc Rd P RQ Nc. destruct (field_values s_transfer_encoding (req_fields q)) as [|v vs] eqn:NT.
  { destruct (reads_model _ _ _ _ _ _ _ _ _ HR Bc Rd RQ Nc NT) as (Et & cl' & M). rewrite Et. split; [|eauto].
    exists ix0. inversion RQ as [x0 mq tq maj minor fsq x1q body trq x' forced close Hhead _ _ _ _ Hb _]; subst. cbn [req_trailers req_fields] in *.
    unfold ReqBody in Hb. destruct (bytes_eqb mq s_CONNECT); [destruct Hb as (_ & -> & _); reflexivity|]. inversion Hb; subst; try reflexivity. contradiction. }
  assert (NT' : field_values s_transfer_encoding (req_fields q) <> []) by congruence. clear NT.
  destruct (reads_chunked _ _ _ _ _ _ _ _ _ HR Bc Rd P RQ Nc NT') as (_ & u & t & x & Ew & Ht & Eh & HF).
  pose proof (HT _ _ _ Ht z) as Et. pose proof Et as Et'. apply trailers_iff in Et' as (_ & tr0 & s & HF0 & Hi & _).
  split.
  - assert (E2 : hap_headers true ix0 (t ++ z) = HDone s (r_tlrs r) z) by (apply (hap_headers_refines true ix0 (t ++ z) s (r_tlrs r) z false); exists tr0; auto).
    destruct (hap_fields_back true _ (t ++ z) ix0 [] s (r_tlrs r) z E2) as (fsH & out & HX & Hi' & Eo). destruct (hap_det p true _ fsH z HX None false _ _ HF) as (o & Ho & E & _).
    injection Ho as <-. cbn [app rev] in E, Eo. exists s. rewrite E, Hi', Eo. reflexivity.
  - destruct Rd as (st & len & (x0 & Hh) & B). pose proof Nc as Nc'. rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh Bc RQ) in Nc'.
    destruct (proj2 (head_at _ _ _ _ _ _ _ _ HR Hh Bc) Nc') as (t0 & k & Kk & _ & El & Ef). destruct (at_body _ _ _ _ _ _ _ _ (Kk _) RQ Nc NT') as (-> & _).
    rewrite hap_req_head, Kk, El, Ef. cbn [hl_m hl_u hl_v body_whole]. rewrite Eh, Et. cbn [pre fin]. rewrite app_nil_r. eexists. reflexivity.
Qed.

(** The request that HAProxy holds, against the client's.  [HapCorresponds]
    says it for a request without trailers; the last clause is the rest. *)
Record Says (q a : request) : Prop := mkSays {
  sa_method : req_method a = req_method q;
  sa_target : req_target a = req_target q;
  sa_version : req_version a = req_version q;
  sa_body : req_body a = req_body q;
  sa_host : field_values s_host (req_fields a) = field_values s_host (req_fields q);
  sa_fields : forall n, keep_hap n = true -> field_values n (req_fields a) = field_values n (req_fields q);
  sa_trailers : Kept_tlr q (req_trailers a) }.

Theorem any_ahead T p c wb r z q y cl : HeadReads T -> TlrReads T -> (Z.of_nat (length c) <= 2147483647)%Z -> Reads T c wb r -> bare_cr_chunk p = false ->
  Req p (c ++ wb ++ z) q y cl -> req_method q <> m_connect -> One_host q -> Says q (hap_request r) /\ y = z.
Proof.
  intros HR HT Bc Rd P RQ Nc (h & Hh). destruct (reads_any _ _ _ _ _ _ _ _ _ HR HT Bc Rd P RQ Nc) as (Kt & cl' & M).
  destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ M RQ) as (H1 & H2 & H3 & H4).
  destruct (hap_req_agree_full _ _ _ _ _ _ _ _ _ _ _ _ _ M RQ) as (H5 & s & out & addh & Hi & Hu & Hf).
  destruct (index_all_host1 _ h Hh ix0 s out eq_refl eq_refl Hi) as [Hs Ho]. rewrite Hs in Hu. rewrite (uri_check_host _ _ _ _ Hu), app_nil_r in Hf.
  split; [|exact H4]. unfold hap_request. constructor; cbn [req_method req_target req_version req_fields req_body req_trailers]; [congruence..| | |exact Kt].
  - rewrite Hf, Ho. congruence.
  - intros n Kn. rewrite Hf. exact (fv_index_all false n Kn _ ix0 s out Hi).
Qed.

(** ** In the middle of a request *)

(** [u]: the client's message; [x]: the octets of it that were used, in any
    state of the body.  The content taken is a front part of the client's,
    and [x] does not reach into the next message. *)
Theorem used_part T u q cl v x rest s : HeadReads T -> RqInv T s x -> (forall k, q_state s <> MHdr k) -> q_state s <> MDone -> x ++ rest = u ++ v ->
  (forall c d st fl len l hs, x = c ++ d -> HHead T c st fl len l hs -> (Z.of_nat (length c) <= 2147483647)%Z) ->
  ReqOctets strict u q cl -> req_method q <> m_connect -> (exists b, req_body q = q_data s ++ b) /\ length x <= length u.
Proof.
  intros HR I Nh Nd E Bx (_ & O) Nc. unfold RqInv in I.
  assert (I' : exists c st len l, HHead T c st (q_flags s) len l (q_hdrs s) /\ q_line s = Some l /\
    ((st = MData /\ q_state s = MData /\ x = c ++ q_data s /\ (N.of_nat (length (q_data s)) + q_curr s = len)%N) \/
     (st = MSize /\ exists w d y, HChunks w d /\ x = c ++ w ++ y /\
       ((y = [] /\ q_data s = d) \/ (exists g n p, size_line g = SzLine n [] /\ (0 < n)%N /\ y = g ++ p /\ q_data s = d ++ p /\ (N.of_nat (length p) <= n)%N) \/
        (size_line y = SzLine 0 [] /\ q_data s = d))))).
  { destruct (q_state s) as [k| | | | |] eqn:Es; [destruct (Nh k eq_refl)|..|destruct (Nd eq_refl)]; destruct I as (c & st & len & l & Hh & El & I); exists c, st, len, l; (split; [exact Hh|]); (split; [exact El|]); destruct st;
      try (destruct I as (I & _); discriminate I); try (destruct I as ([I|I] & _); discriminate I); try (left; destruct I as (_ & Ex & Hc & _); auto; fail);
      right; (split; [reflexivity|]); destruct I as (_ & w & d & Hw & I).
    - destruct I as (Ex & Ed & _). exists w, d, []. rewrite app_nil_r. auto.
    - destruct I as (g & n & p & Hg & Ex & Ed & Hc & Hz & _). exists w, d, (g ++ p). split; [exact Hw|]. split; [exact Ex|]. right. left. exists g, n, p. repeat split; auto; lia.
    - destruct I as (g & n & p & Hg & Ex & Ed & Hc & Hz & _). exists w, d, (g ++ p). split; [exact Hw|]. split; [exact Ex|]. right. left. exists g, n, p. repeat split; auto; lia.
    - destruct I as (g & Hg & Ex & Ed & _). exists w, d, g. split; [exact Hw|]. split; [exact Ex|]. auto. }
  clear I. destruct I' as (c & st & len & l & (a & Hh) & _ & I).
  assert (Bc : (Z.of_nat (length c) <= 2147483647)%Z) by (destruct I as [(_ & _ & Ex & _)|(_ & w & d & y & _ & Ex & _)]; exact (Bx _ _ _ _ _ _ _ Ex (ex_intro _ a Hh))).
  destruct I as [(-> & _ & -> & Hc)|(-> & w & d & y & Hw & -> & I)].
  - (* by length *)
    set (pad := repeat LF (N.to_nat len)). specialize (O (v ++ pad)). rewrite app_assoc, <- E, <- !app_assoc in O.
    pose proof Nc as Nc'. rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh Bc O) in Nc'.
    destruct (proj2 (head_at _ _ _ _ _ _ _ _ HR Hh Bc) Nc') as (t & k & Kk & Hk & _ & _). destruct k as [|m|]; cbn in Hk; try discriminate Hk. destruct Hk as (_ & ->).
    assert (M : hap_req (c ++ q_data s ++ rest ++ pad) = RAccept (mm t) (mu t) (mv t) (mfs t) (firstn m (q_data s ++ rest ++ pad)) [] (skipn m (q_data s ++ rest ++ pad)) (mc t)).
    { rewrite hap_req_head, Kk. cbn [body_whole]. unfold lres. replace (_ <? _) with false; [reflexivity|]. symmetry. apply Nat.ltb_ge. rewrite !length_app. unfold pad. rewrite repeat_length. lia. }
    destruct (hap_req_agree _ _ _ _ _ _ _ _ _ _ _ _ _ M O) as (_ & _ & Eb & Er). assert (Lm : length (q_data s) <= m) by lia. rewrite firstn_app, firstn_all2 in Eb by exact Lm.
    split; [eexists; exact Eb|]. apply (f_equal (@length _)) in Er, E. rewrite length_skipn, !length_app in Er. rewrite !length_app in E |- *. unfold pad in Er. rewrite repeat_length, Nat2N.id in Er. rewrite !length_app in E. unfold octs, bytes in *. lia.
  - (* chunked *)
    specialize (O v). rewrite <- E, <- !app_assoc in O. pose proof Nc as Nc'. rewrite <- (head_method _ _ _ _ _ _ _ _ _ _ _ _ _ HR Hh Bc O) in Nc'.
    destruct (proj2 (head_at _ _ _ _ _ _ _ _ HR Hh Bc) Nc') as (t & k & Kk & Hk & _ & _).
    assert (k = BChunk) as -> by (destruct k; cbn in Hk; [discriminate Hk|destruct Hk as (Hk & _); discriminate Hk|reflexivity]).
    destruct (at_body _ _ _ _ _ _ _ _ (Kk _) O Nc (head_kind _ _ _ _ _ _ _ (Kk _) O)) as (_ & Ch).
    apply hchunks_front in Hw. pose proof Ch as Ch0. destruct (chunks_front _ _ _ _ _ _ _ (eq_refl : bare_cr_chunk strict = false) Hw Ch) as (b2 & Eb & Ch'). clear Ch.
    assert (Fin : forall r2 : bytes, length v <= length r2 -> length rest = length r2 \/ length r2 < length rest -> length ((c ++ w ++ y)) <= length u) by (intros r2 L1 L2; apply (f_equal (@length _)) in E; rewrite !length_app in E |- *; rewrite ?length_app in E; rewrite ?length_app; lia).
    destruct I as [(-> & Ed)|[(g & n & p & Hg & Hn & -> & Ed & Lp)|(Hg & Ed)]].
    + rewrite Eb, Ed. split; [eauto|]. cbn [app] in Ch'. destruct (chunked_cut _ _ _ _ _ Ch') as (e & Ee & _). apply (Fin rest); [rewrite Ee, length_app; lia|auto].
    + rewrite <- app_assoc in Ch'. destruct (chunk_step _ _ _ p _ _ _ _ (eq_refl : bare_cr_chunk strict = false) Hg Hn Ch') as (d0 & x2 & b1 & Ex & Ld & -> & HC & F). destruct (F _ eq_refl Lp) as (d2 & -> & Ez).
      rewrite Eb, Ed. split; [exists (d2 ++ b1); rewrite <- !app_assoc; reflexivity|]. destruct (chunked_cut _ _ _ _ _ HC) as (e & Ee & _). apply (Fin x2); [rewrite Ee, length_app; lia|]. right. rewrite Ez, length_app. cbn. lia.
    + destruct (chunks_same _ _ _ _ _ _ _ _ (eq_refl : bare_cr_chunk strict = false) Hw Hg Ch0) as (Eb' & HF). rewrite Eb', Ed. split; [exists []; rewrite app_nil_r; reflexivity|].
      destruct (fields_cut _ _ _ _ _ _ _ HF) as (e & Ee & _). apply (Fin rest); [rewrite Ee, length_app; lia|auto].
Qed.
