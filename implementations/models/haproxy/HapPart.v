(** * DELTA-O97 (file HapPart): the part of a response that is there

    [HapProxy.reads_final] reads a response when all of it is there, and
    [HapProxy.final_text] is what HAProxy writes for it.  The program does not
    wait for the whole: h1_process_demux hands on the head as soon as it is
    there and the content as it comes, and h1_process_mux writes both.  Here is
    what is there of a response at a moment:

    - [opens m x]: the head at the front of the octets [x], if it is whole and
      one that the parser lets through as a final response to the method [m],
      with what delimits the content: a length ([BLen]) or the end of the
      connection ([BEnd]).  Content in chunks gives no result (DELTA-O102);
    - [head_out ka h]: the octets that HAProxy writes for the head.  No octet of
      the content is needed for them;
    - [full_out ka h x]: these and all the content that is there.  What was
      written at a moment is a front of this.

    Results:
    - [opens_more], [full_more]: more octets change neither the head nor what
      can have been written;
    - [full_at]: each octet of it belongs to the text of the head, or is the
      octet of the content at the same distance, at a known place of what came
      from the server;
    - [opens_whole]: when all the content of a known length is there,
      [reads_final] reads the response, and what [final_text] writes for it is
      the head and that content: a program that waits for the whole and one
      that does not write the same octets;
    - [reads_opens]: a whole response that HAProxy may write ([out_ok]) has such
      a head.

    The idea is that of IV972 to IV974 (implementations/lifecycle/RplyPart.v),
    for the definitions of this library, which does not load IV.  General in
    the octets.  No axiom. *)
From Stdlib Require Import NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HapHeaders.
From FvHttp Require HapResp HapReq HapFwd HapReqLine HapChunked.
From DMCommon Require Import MsgText.
From DMHaproxy Require Import HapProxy.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Inductive bound := BLen (n : nat) | BEnd.
Record ohead := Oh { oh_vsn : bytes; oh_code : nat; oh_why : bytes; oh_fs : list field; oh_len : nat; oh_bound : bound; oh_close : bool }.
Definition opens (m x : bytes) : option ohead :=
  match HapResp.prun HapResp.PBefore x with
  | HapResp.PDone v code why x1 =>
      match hap_headers false ix0r x1 with
      | HapHeaders.HDone s fs x2 =>
          let mt := HapReq.find_meth m in let v11 := HapReq.ver11 v in
          let o b := Some (Oh v code why fs (length x - length x2) b (ix_clo s || negb (v11 || ix_kal s) || (ix_te s && negb v11))) in
          if negb (HapResp.head_ok code v s fs) then None
          else if code <? 200 then None
          else if HapReq.is_connect mt && (code <? 300) then None
          else if (code =? 204) || (code =? 304) || match mt with HapReq.MHead => true | _ => false end then o (BLen 0)
          else if ix_te s then None
          else match ix_clen s with Some n => o (BLen (N.to_nat n)) | None => o BEnd end
      | _ => None end
  | _ => None end.
(** The response with this head and the content [b]. *)
Definition whole (h : ohead) (b : bytes) : resp := Resp (oh_vsn h) (oh_code h) (oh_fs h) b [] (oh_close h).
Definition head_out (ka : bool) (h : ohead) : bytes := final_text ka (oh_why h) (whole h []).
Definition content (h : ohead) (x : bytes) : bytes := skipn (oh_len h) x.
Definition full_out (ka : bool) (h : ohead) (x : bytes) : bytes := head_out ka h ++ content h x.
(** No more content than the length says. *)
Definition in_bound (h : ohead) (k : nat) : Prop := match oh_bound h with BLen n => k <= n | BEnd => True end.

(** ** Octets that are taken away, or added, behind *)
Lemma skipn_less {T : Type} (x y : list T) n : n <= length x -> skipn n (x ++ y) = skipn n x ++ y.
Proof. intros L. rewrite skipn_app. replace (n - length x) with 0 by lia. reflexivity. Qed.
Lemma prun_cut x : forall st v c w r, HapResp.prun st x = HapResp.PDone v c w r -> exists a, x = a ++ r /\ forall z, HapResp.prun st (a ++ z) = HapResp.PDone v c w z.
Proof.
  induction x as [|b x IH]; intros st v c w r E; cbn [HapResp.prun] in E; [discriminate E|]. destruct (HapResp.pstep st b) eqn:S.
  - destruct (IH _ _ _ _ _ E) as (a & -> & A). exists (b :: a). split; [reflexivity|]. intros z. cbn [app HapResp.prun]. rewrite S. apply A.
  - injection E as <- <- <- <-. exists [b]. split; [reflexivity|]. intros z. cbn [app HapResp.prun]. rewrite S. reflexivity.
  - discriminate E.
Qed.
Lemma hrun_cut tlr f : forall st s acc x s' fs r, HapHeaders.hrun tlr f st s acc x = HapHeaders.HDone s' fs r -> exists a, x = a ++ r /\ forall f' z, length a <= f' -> HapHeaders.hrun tlr f' st s acc (a ++ z) = HapHeaders.HDone s' fs z.
Proof.
  induction f as [|f IH]; intros st s acc x s' fs r E; [discriminate E|]. destruct x as [|c x]; [discriminate E|]. rewrite hrun_cons in E.
  assert (G : forall k s0 acc0, hgo tlr f x k s0 acc0 = HapHeaders.HDone s' fs r -> exists a, x = a ++ r /\ forall f' z, length a <= f' -> hgo tlr f' (a ++ z) k s0 acc0 = HapHeaders.HDone s' fs z).
  { clear E. induction k as [st'| | |fl k IK]; intros s0 acc0 E; cbn [hgo] in E.
    - destruct (IH _ _ _ _ _ _ _ E) as (a & -> & A). exists a. split; [reflexivity|]. intros f' z L. cbn [hgo]. exact (A f' z L).
    - injection E as <- <- <-. exists []. split; [reflexivity|]. reflexivity.
    - discriminate E.
    - destruct (index tlr s0 fl) as [(s1, o)|] eqn:I; [|discriminate E]. destruct (IK _ _ E) as (a & -> & A). exists a. split; [reflexivity|]. intros f' z L. cbn [hgo]. rewrite I. exact (A f' z L). }
  destruct (G _ _ _ E) as (a & -> & A). exists (c :: a). split; [reflexivity|]. intros [|f'] z L; [cbn in L; lia|]. cbn [app]. rewrite hrun_cons. apply A. cbn in L. lia.
Qed.
Lemma headers_cut tlr s x s' fs r : hap_headers tlr s x = HapHeaders.HDone s' fs r -> exists a, x = a ++ r /\ forall z, hap_headers tlr s (a ++ z) = HapHeaders.HDone s' fs z.
Proof. intros E. destruct (hrun_cut _ _ _ _ _ _ _ _ _ E) as (a & -> & A). exists a. split; [reflexivity|]. intros z. apply A. rewrite length_app. lia. Qed.

(** ** The head *)
Lemma text_split ka h b : final_text ka (oh_why h) (whole h b) = head_out ka h ++ b.
Proof. unfold head_out, final_text, whole, put_fields. cbn [rp_code rp_fields rp_body]. rewrite !(text_head _ _ _ b), (text_head _ _ _ []), app_nil_r. reflexivity. Qed.
Lemma opens_cut m x h : opens m x = Some h -> exists a r, x = a ++ r /\ oh_len h = length a /\ a <> [] /\ (forall z, opens m (a ++ z) = Some h) /\ exists v w, HapResp.prun HapResp.PBefore x = HapResp.PDone v (oh_code h) (oh_why h) w.
Proof.
  unfold opens. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |] eqn:P; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate.
  destruct (prun_cut _ _ _ _ _ _ P) as (a & -> & A). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & Bc). intros E. exists (a ++ b), x2. rewrite app_assoc. split; [reflexivity|].
  assert (Nz : a ++ b <> []) by (intros Q; apply app_eq_nil in Q as (-> & _); specialize (A []); discriminate A).
  assert (L : forall z : bytes, length ((a ++ b) ++ z) - length z = length (a ++ b)) by (intros z; rewrite length_app; lia).
  assert (G : oh_len h = length (a ++ b) /\ oh_code h = code /\ oh_why h = w).
  { rewrite <- (L x2), <- app_assoc. repeat match type of E with context [if ?c then _ else _] => destruct c; try discriminate E | context [match ix_clen s with _ => _ end] => destruct (ix_clen s); try discriminate E end; injection E as <-; auto. }
  destruct G as (G1 & G2 & G3). split; [exact G1|]. split; [exact Nz|]. split; [|exists v, (b ++ x2); rewrite G2, G3; reflexivity].
  intros z. rewrite <- app_assoc, A, Bc, app_assoc, L. rewrite app_assoc, L in E. exact E.
Qed.
Theorem opens_more m x h y : opens m x = Some h -> opens m (x ++ y) = Some h /\ 0 < oh_len h <= length x /\ content h (x ++ y) = content h x ++ y.
Proof.
  intros E. destruct (opens_cut _ _ _ E) as (a & r & -> & L & Nz & A & _). split; [rewrite <- app_assoc; apply A|]. split; [rewrite L, length_app; destruct a; [congruence|cbn; lia]|]. unfold content. apply skipn_less. rewrite L, length_app. lia.
Qed.
Lemma opens_final m x h : opens m x = Some h -> 200 <= oh_code h.
Proof.
  unfold opens. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |]; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |]; try discriminate.
  destruct (negb _); [discriminate|]. destruct (Nat.ltb_spec code 200) as [|C2]; [discriminate|]. intros E.
  repeat match type of E with context [if ?c then _ else _] => destruct c; try discriminate E | context [match ix_clen s with _ => _ end] => destruct (ix_clen s); try discriminate E end; injection E as <-; exact C2.
Qed.

(** ** What can have been written *)
Lemma full_more ka h x y : oh_len h <= length x -> full_out ka h (x ++ y) = full_out ka h x ++ y.
Proof. intros L. unfold full_out, content. rewrite skipn_less by exact L. apply app_assoc. Qed.
Lemma full_len ka h x : length (full_out ka h x) = length (head_out ka h) + length (content h x).
Proof. apply length_app. Qed.
Lemma front_less {T : Type} (x y : list T) n : n <= length x -> firstn n (x ++ y) = firstn n x.
Proof. intros L. rewrite firstn_app. replace (n - length x) with 0 by lia. apply app_nil_r. Qed.
Lemma front_front {T : Type} (x : list T) n n' : n <= n' -> firstn n' x = firstn n x ++ firstn (n' - n) (skipn n x).
Proof. intros L. rewrite <- (firstn_skipn n x) at 1. rewrite firstn_app, firstn_firstn, Nat.min_r, length_firstn by exact L. f_equal. destruct (Nat.le_gt_cases n (length x)) as [Q|Q]; [now rewrite Nat.min_l by exact Q|]. rewrite (skipn_all2 x) by lia. now rewrite !firstn_nil. Qed.
(** Whose octet it is. *)
Theorem full_at ka h x n z c : nth_error (firstn n (full_out ka h x)) z = Some c -> z < n /\
  ((z < length (head_out ka h) /\ nth_error (head_out ka h) z = Some c) \/
   (exists i, z = length (head_out ka h) + i /\ i < length (content h x) /\ nth_error x (oh_len h + i) = Some c)).
Proof.
  rewrite nth_error_firstn. destruct (Nat.ltb_spec z n) as [Lz|]; [|discriminate]. intros E. split; [exact Lz|]. unfold full_out in E.
  destruct (Nat.lt_ge_cases z (length (head_out ka h))) as [L|L]; [left; rewrite nth_error_app1 in E by exact L; auto|right].
  rewrite nth_error_app2 in E by exact L. exists (z - length (head_out ka h)). split; [lia|]. split; [apply nth_error_Some; congruence|]. unfold content in E. now rewrite nth_error_skipn in E.
Qed.

(** ** All of it *)
Theorem opens_whole m x h n : opens m x = Some h -> oh_bound h = BLen n -> n <= length (content h x) -> let t := firstn (oh_len h + n) x in let r := whole h (firstn n (content h x)) in
  reads_final true m t (skipn (oh_len h + n) x) r /\ length t = oh_len h + n /\ forall ka, final_text ka (oh_why h) r = firstn (length (head_out ka h) + n) (full_out ka h x).
Proof.
  intros E Eb L t r. destruct (opens_more _ _ _ [] E) as (_ & Lh & _). unfold content in L. rewrite length_skipn in L. split; [|split; [unfold t; rewrite length_firstn; lia|]].
  2: { intros ka. unfold r, full_out. rewrite text_split. rewrite firstn_app. rewrite (firstn_all2 (head_out ka h)) by lia. do 2 f_equal. lia. }
  unfold reads_final, t. rewrite firstn_skipn. destruct (opens_cut _ _ _ E) as (_ & _ & _ & _ & _ & _ & P). split; [|split; [destruct P as (v & w & P); exists v, (oh_why h), w; exact P|exact (opens_final _ _ _ E)]].
  unfold opens in E. unfold HapResp.hap_resp. cbn [HapResp.hap_resp_go]. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |] eqn:P0; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate.
  assert (Ex : x2 = skipn (length x - length x2) x).
  { destruct (prun_cut _ _ _ _ _ _ P0) as (a & -> & _). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & _). rewrite app_assoc, length_app, Nat.add_sub, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
  destruct (negb _); [discriminate|]. destruct (Nat.ltb_spec code 200) as [|C2]; [discriminate|]. cbn [andb]. rewrite (proj2 (Nat.leb_le 200 code) C2), andb_true_r.
  destruct (HapReq.is_connect _ && _) eqn:Cn; [discriminate|]. rewrite orb_false_r. destruct (Nat.eqb_spec code 101) as [->|_]; [lia|].
  destruct ((code =? 204) || (code =? 304) || _).
  - injection E as <-. cbn [oh_bound oh_len] in *. injection Eb as <-. cbn [whole rp_vsn rp_code rp_fields rp_body rp_trail rp_close oh_vsn oh_code oh_fs oh_close firstn]. rewrite Nat.add_0_r, <- Ex. reflexivity.
  - destruct (ix_te s) eqn:Te; [discriminate|]. destruct (ix_clen s) as [n'|]; [|injection E as <-; discriminate Eb]. injection E as <-. cbn [oh_bound oh_len] in *. injection Eb as Eb. rewrite Eb.
    assert (Lx : n <= length x2) by (rewrite Ex, length_skipn; lia). rewrite (proj2 (Nat.ltb_ge _ _) Lx).
    unfold r, whole, content. cbn [rp_vsn rp_code rp_fields rp_body rp_trail rp_close oh_vsn oh_code oh_fs oh_close oh_len]. rewrite (Nat.add_comm _ n), <- List.skipn_skipn, <- Ex. reflexivity.
Qed.

(** ** And back *)
Lemma te_named fs : forall s s' out, index_all false s fs = Some (s', out) -> ix_te s = false -> ix_te s' = true -> exists f, In f out /\ lower (fst f) = s_transfer_encoding.
Proof.
  induction fs as [|(n, v) fs IH]; intros s s' out E T T'; cbn [index_all] in E; [injection E as <- <-; congruence|]. destruct (index false s (n, v)) as [(s1, o)|] eqn:I; [|discriminate E]. destruct (index_all false s1 fs) as [(s2, out')|] eqn:J; [|discriminate E]. injection E as <- <-.
  destruct (HapReq.index_flags _ _ _ _ _ _ I) as (F & _). rewrite T in F. cbn in F. destruct (ieq n s_transfer_encoding) eqn:N.
  - exists (n, v). split; [|apply bytes_eqb_eq; exact N]. apply in_or_app. left. unfold index in I. destruct (has_us n) eqn:U; [exfalso; injection I as <- <-; congruence|]. rewrite N in I. destruct (te_parse s v); [injection I as _ <-; left; reflexivity|discriminate I].
  - destruct (IH _ _ _ J F T') as (f & I1 & I2). exists f. split; [apply in_or_app; auto|exact I2].
Qed.
Lemma kept_no_te fs : forallb kept_field fs = true -> forall f, In f fs -> lower (fst f) <> s_transfer_encoding.
Proof. intros F f I E. apply (proj1 (forallb_forall _ _) F) in I. unfold kept_field in I. rewrite E in I. rewrite !andb_true_iff in I. destruct I as ((_ & I) & _). discriminate I. Qed.
Theorem reads_opens q11 m t rest r : reads_final q11 m t rest r -> out_ok r -> exists h n, opens m (t ++ rest) = Some h /\ oh_bound h = BLen n /\ r = whole h (firstn n (content h (t ++ rest))) /\ length t = oh_len h + n.
Proof.
  intros (E & (v & why & x1 & P) & C2) Ok. unfold HapResp.hap_resp in E. cbn [HapResp.hap_resp_go] in E. rewrite P in E. destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate E.
  assert (Ex : exists a, t ++ rest = a ++ x2) by (destruct (prun_cut _ _ _ _ _ _ P) as (a & -> & _); destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & _); exists (a ++ b); apply app_assoc). destruct Ex as (a & Ea).
  assert (La : length (t ++ rest) - length x2 = length a) by (rewrite Ea, length_app; lia).
  unfold opens. rewrite P, H, La. destruct (negb _); [discriminate E|]. destruct (_ && negb _); [discriminate E|]. rewrite (proj2 (Nat.ltb_ge _ _) C2) in *. rewrite (proj2 (Nat.leb_le _ _) C2), andb_true_r in E. destruct (_ || (HapReq.is_connect _ && _)) eqn:Q; [discriminate E|]. apply orb_false_elim in Q as (_ & ->).
  destruct ((_ =? 204) || _ || _) eqn:Nb.
  - destruct r as [r1 r2 r3 r4 r5 r6]. cbn [rp_vsn rp_code rp_fields rp_body rp_trail rp_close] in *. injection E. intros. subst. eexists _, 0. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. cbn [oh_len]. rewrite Nat.add_0_r. apply (f_equal (@length _)) in Ea. rewrite !length_app in Ea. lia.
  - destruct (ix_te s) eqn:Te.
    + exfalso. destruct (proj1 (hap_headers_refines _ _ _ _ _ _ true) H) as (fs0 & _ & I). destruct (te_named _ _ _ _ I eq_refl Te) as (f & If & Nf).
      assert (Ef : rp_fields r = fs) by (destruct (HapChunked.hap_chunked x2); [|discriminate E|discriminate E]; injection E as _ E _ _ _ _; auto). destruct (oo_fields _ Ok) as (l1 & nm & n & l2 & Fs & Nm & _ & K1 & K2 & _). rewrite <- Ef, Fs in If.
      apply in_app_or in If as [If|[<-|If]]; [exact (kept_no_te _ K1 _ If Nf)| |exact (kept_no_te _ K2 _ If Nf)]. cbn [fst] in Nf. rewrite Nf in Nm. discriminate Nm.
    + destruct (ix_clen s) as [n|]; [|discriminate E]. destruct (Nat.ltb_spec (length x2) (N.to_nat n)) as [|Ln]; [discriminate E|]. destruct r as [r1 r2 r3 r4 r5 r6]. cbn [rp_vsn rp_code rp_fields rp_body rp_trail rp_close] in *. injection E. intros Q1 E6 Q3 Q4 Q5 Q6. eexists _, (N.to_nat n). split; [reflexivity|]. split; [reflexivity|].
      unfold whole, content. cbn [oh_vsn oh_code oh_fs oh_close oh_len]. rewrite Ea, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. split; [subst; reflexivity|].
      apply (f_equal (@length _)) in Ea, E6. rewrite length_skipn in E6. rewrite !length_app in Ea. lia.
Qed.
