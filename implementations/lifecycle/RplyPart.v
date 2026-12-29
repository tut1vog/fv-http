(** * IV972 to IV974, one response (file RplyPart): what HAProxy can pass on
      of a response that is not whole

    [HapRelay.Reads1] reads a whole response, and [HapRespOut.hap_text] is
    what HAProxy writes for one.  The program does not wait for the whole: in
    HAProxy 3.5.0 [h1_process_demux] hands on the head as soon as it is
    there and the content as it comes, and [h1_process_mux] writes both.
    Here is the part of a response that is there:

    - [opens m x]: the head at the front of [x], if it is whole and one that
      the parser lets through as a final response to method [m]; with what
      delimits the content: a length ([BLen]) or the end of the connection
      ([BEnd]).  Content in chunks is outside (no result);
    - [head_text ka h]: the octets that HAProxy writes for the head; no
      octet of the content is needed for them;
    - [part ka h x k]: these, and the first [k] octets of the content.

    Results:
    - [opens_more]: more octets do not change the head, nor what was passed
      on ([part_more]); taking more content only adds to it ([part_on]);
    - [part_at]: each octet of a part belongs to the text of the head, or is
      the octet of the content at the same distance, at a known place of
      what came from the server;
    - [opens_whole]: when all the content of a known length is there,
      [Reads1] reads the response, and what [hap_text] writes for it is the
      part with all the content: the program that waits and the one that
      does not write the same octets;
    - [reads_opens]: a whole response, not in chunks, has such a head;
    - [opens_done]: before that [RplyLook.done] sees no end.

    No axiom. *)
From Stdlib Require Import NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HSExec HapHeaders HapChunked.
From FvHttp Require HapResp HapReq.
From IVLife Require Import RespText HapRelay HapRespOut HapClose RespCut HapInterim RplyLook.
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
      | HDone s fs x2 =>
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
Definition head_text (ka : bool) (h : ohead) : bytes := hap_text ka (oh_why h) (whole h []).
Definition content (h : ohead) (x : bytes) : bytes := skipn (oh_len h) x.
Definition part (ka : bool) (h : ohead) (x : bytes) (k : nat) : bytes := head_text ka h ++ firstn k (content h x).
Definition fits (h : ohead) (x : bytes) (k : nat) : Prop := k <= length (content h x) /\ match oh_bound h with BLen n => k <= n | BEnd => True end.

Lemma text_split ka h b : hap_text ka (oh_why h) (whole h b) = head_text ka h ++ b.
Proof.
  unfold head_text, hap_text, resp_text, whole, put_fields. cbn [rp_code rp_fields rp_body]. rewrite app_nil_r. repeat (rewrite <- ?app_assoc; cbn [app]). repeat f_equal.
Qed.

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
Lemma fits_more h x y k : oh_len h <= length x -> fits h x k -> fits h (x ++ y) k.
Proof. unfold fits, content. intros L (F & G). split; [|exact G]. rewrite skipn_less by exact L. rewrite length_app. lia. Qed.
Theorem part_more ka h x y k : oh_len h <= length x -> k <= length (content h x) -> part ka h (x ++ y) k = part ka h x k.
Proof. unfold part, content. intros L F. rewrite skipn_less by exact L. f_equal. rewrite firstn_app. replace (k - _) with 0 by lia. apply app_nil_r. Qed.
Theorem part_on ka h x k k' : k <= k' -> part ka h x k' = part ka h x k ++ firstn (k' - k) (skipn k (content h x)).
Proof. intros L. unfold part. rewrite <- app_assoc. f_equal. replace k' with (k + (k' - k)) at 1 by lia. rewrite <- (firstn_skipn k (content h x)) at 1. rewrite firstn_app, firstn_firstn, Nat.min_r, length_firstn by lia.
  destruct (Nat.le_gt_cases k (length (content h x))) as [Q|Q]; [rewrite Nat.min_l by exact Q; do 2 f_equal; lia|]. rewrite skipn_all2 by lia. now rewrite !firstn_nil. Qed.
Lemma part_len ka h x k : k <= length (content h x) -> length (part ka h x k) = length (head_text ka h) + k.
Proof. intros L. unfold part. rewrite length_app, length_firstn. lia. Qed.
(** Whose octet it is. *)
Theorem part_at ka h x k z c : nth_error (part ka h x k) z = Some c ->
  (z < length (head_text ka h) /\ nth_error (head_text ka h) z = Some c) \/
  (exists i, z = length (head_text ka h) + i /\ i < k /\ nth_error x (oh_len h + i) = Some c).
Proof.
  unfold part, content. intros E. destruct (Nat.lt_ge_cases z (length (head_text ka h))) as [L|L]; [left; rewrite nth_error_app1 in E by exact L; auto|right].
  rewrite nth_error_app2 in E by exact L. exists (z - length (head_text ka h)). rewrite nth_error_firstn in E. destruct (Nat.ltb_spec (z - length (head_text ka h)) k); [|discriminate E]. rewrite nth_error_skipn in E. split; [lia|]. auto.
Qed.

(** ** All of it *)
Theorem opens_whole m x h n : opens m x = Some h -> oh_bound h = BLen n -> n <= length (content h x) -> let t := firstn (oh_len h + n) x in let r := whole h (firstn n (content h x)) in
  Reads1 true m t (skipn (oh_len h + n) x) r /\ length t = oh_len h + n /\ (forall ka, hap_text ka (oh_why h) r = part ka h x n).
Proof.
  intros E Eb L t r. destruct (opens_more _ _ _ [] E) as (_ & Lh & _). unfold content in L. rewrite length_skipn in L. split; [|split; [unfold t; rewrite length_firstn; lia|intros ka; apply text_split]].
  unfold Reads1, t. rewrite firstn_skipn. destruct (opens_cut _ _ _ E) as (_ & _ & _ & _ & _ & _ & P). split; [|split; [destruct P as (v & w & P); exists v, (oh_why h), w; exact P|]].
  - unfold opens in E. unfold HapResp.hap_resp. cbn [HapResp.hap_resp_go]. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |] eqn:P0; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate.
    assert (Ex : x2 = skipn (length x - length x2) x).
    { destruct (prun_cut _ _ _ _ _ _ P0) as (a & -> & _). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & _). rewrite app_assoc, length_app, Nat.add_sub, skipn_app, skipn_all, Nat.sub_diag. reflexivity. }
    destruct (negb _); [discriminate|]. destruct (Nat.ltb_spec code 200) as [|C2]; [discriminate|]. cbn [andb]. rewrite (proj2 (Nat.leb_le 200 code) C2), andb_true_r.
    destruct (HapReq.is_connect _ && _) eqn:Cn; [discriminate|]. rewrite orb_false_r. destruct (Nat.eqb_spec code 101) as [->|_]; [lia|].
    destruct ((code =? 204) || (code =? 304) || _).
    + injection E as <-. cbn [oh_bound oh_len] in *. injection Eb as <-. cbn [whole rp_vsn rp_code rp_fields rp_body rp_trail rp_close oh_vsn oh_code oh_fs oh_close firstn]. rewrite Nat.add_0_r, <- Ex. reflexivity.
    + destruct (ix_te s) eqn:Te; [discriminate|]. destruct (ix_clen s) as [n'|]; [|injection E as <-; discriminate Eb]. injection E as <-. cbn [oh_bound oh_len] in *. injection Eb as Eb. rewrite Eb.
      assert (Lx : n <= length x2) by (rewrite Ex, length_skipn; lia). rewrite (proj2 (Nat.ltb_ge _ _) Lx).
      unfold r, whole, content. cbn [rp_vsn rp_code rp_fields rp_body rp_trail rp_close oh_vsn oh_code oh_fs oh_close oh_len]. rewrite (Nat.add_comm _ n), <- List.skipn_skipn, <- Ex. reflexivity.
  - unfold r, whole. cbn [rp_code]. unfold opens in E. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |]; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |]; try discriminate.
    destruct (negb _); [discriminate|]. destruct (Nat.ltb_spec code 200) as [|C2]; [discriminate|]. repeat match type of E with context [if ?c then _ else _] => destruct c; try discriminate E | context [match ix_clen s with _ => _ end] => destruct (ix_clen s); try discriminate E end; injection E as <-; exact C2.
Qed.
(** A whole response that is not in chunks opens with such a head. *)
Theorem reads_opens q11 m t rest r : Reads1 q11 m t rest r -> (exists h n, opens m (t ++ rest) = Some h /\ oh_bound h = BLen n /\ r = whole h (firstn n (content h (t ++ rest))) /\ length t = oh_len h + n) \/ exists h, head_at m t = Some h /\ hd_frame h = FChunk.
Proof.
  intros R. destruct (done_reads1 _ _ _ _ _ R) as (_ & hh & Hh & _). pose proof R as (E & (v & why & x1 & P) & C2). unfold HapResp.hap_resp in E. cbn [HapResp.hap_resp_go] in E. rewrite P in E.
  destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate E.
  assert (Ex : exists a, t ++ rest = a ++ x2) by (destruct (prun_cut _ _ _ _ _ _ P) as (a & -> & _); destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & _); exists (a ++ b); apply app_assoc). destruct Ex as (a & Ea).
  assert (La : length (t ++ rest) - length x2 = length a) by (rewrite Ea, length_app; lia).
  assert (Go : opens m (t ++ rest) = Some (Oh v (rp_code r) why fs (length a) (match (if (rp_code r =? 204) || (rp_code r =? 304) || match HapReq.find_meth m with HapReq.MHead => true | _ => false end then Some 0 else match ix_clen s with Some n => Some (N.to_nat n) | None => None end) with Some n => BLen n | None => BEnd end) (ix_clo s || negb (HapReq.ver11 v || ix_kal s) || (ix_te s && negb (HapReq.ver11 v)))) \/ ix_te s = true /\ (rp_code r =? 204) || (rp_code r =? 304) || match HapReq.find_meth m with HapReq.MHead => true | _ => false end = false).
  { unfold opens. rewrite P, H, La. destruct (negb _); [discriminate E|]. rewrite (proj2 (Nat.ltb_ge _ _) C2), (proj2 (Nat.leb_le _ _) C2), andb_true_r, andb_false_l in *. cbn [andb] in E. destruct (_ || (HapReq.is_connect _ && _)) eqn:Q; [discriminate E|]. apply orb_false_elim in Q as (_ & ->).
    destruct ((_ =? 204) || _ || _); [left; reflexivity|]. destruct (ix_te s); [right; auto|]. left. destruct (ix_clen s); reflexivity. }
  destruct (negb _); [discriminate E|]. destruct (_ && negb _); [discriminate E|]. destruct (_ || (_ && _ && _)); [discriminate E|]. rewrite (proj2 (Nat.ltb_ge _ _) C2) in E.
  destruct Go as [Go|(Te & Nb)].
  - left. destruct ((_ =? 204) || _ || _) eqn:Nb.
    + destruct r as [r1 r2 r3 r4 r5 r6]. cbn [rp_vsn rp_code rp_fields rp_body rp_trail rp_close] in *. injection E. intros. subst. eexists _, 0. split; [exact Go|]. split; [reflexivity|]. split; [reflexivity|]. cbn [oh_len]. rewrite Nat.add_0_r. apply (f_equal (@length _)) in Ea. rewrite !length_app in Ea. lia.
    + destruct (ix_te s) eqn:Te; [exfalso; unfold opens in Go; rewrite P, H, Nb, Te in Go; repeat match type of Go with context [if ?c then _ else _] => destruct c; try discriminate Go end|].
      destruct (ix_clen s) as [n|]; [|discriminate E]. destruct (Nat.ltb_spec (length x2) (N.to_nat n)) as [|Ln]; [discriminate E|]. destruct r as [r1 r2 r3 r4 r5 r6]. cbn [rp_vsn rp_code rp_fields rp_body rp_trail rp_close] in *. injection E. intros Q1 E6 Q3 Q4 Q5 Q6. eexists _, (N.to_nat n). split; [exact Go|]. split; [reflexivity|].
      unfold whole, content. cbn [oh_vsn oh_code oh_fs oh_close oh_len]. rewrite Ea, skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. split; [subst; reflexivity|].
      apply (f_equal (@length _)) in Ea, E6. rewrite length_skipn in E6. rewrite !length_app in Ea. lia.
  - right. destruct (head_more m t hh [] Hh) as (Hm & _). exists hh. split; [exact Hh|]. destruct (head_more m t hh rest Hh) as (Hr & _). unfold head_at in Hr. rewrite P, H in Hr. injection Hr as <-. cbn [hd_frame]. unfold framing, no_content. rewrite (proj2 (Nat.ltb_ge _ _) C2). cbn [orb]. rewrite Nb, Te. reflexivity.
Qed.
(** The head, and where [done] sees the end. *)
Theorem opens_done m x h : opens m x = Some h -> done m x = match oh_bound h with BLen n => if n <=? length (content h x) then Some (oh_len h + n) else None | BEnd => None end /\ (oh_bound h = BEnd -> done_eof m x = Some (length x)).
Proof.
  intros E. destruct (opens_more _ _ _ [] E) as (_ & Lh & _). unfold content. rewrite length_skipn.
  assert (Q : exists b, head_at m x = Some (Hd (oh_len h) (oh_code h) b) /\ match oh_bound h with BLen n => b = FLen n | BEnd => b = FClose end).
  { unfold opens in E. unfold head_at. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |]; try discriminate E. destruct (hap_headers false ix0r x1) as [s fs x2| |]; try discriminate E.
    destruct (negb _); [discriminate E|]. unfold framing, no_content. destruct (code <? 200); [discriminate E|]. cbn [orb]. destruct (_ && _); [discriminate E|].
    destruct ((code =? 204) || (code =? 304) || _); [injection E as <-; eexists; split; reflexivity|]. destruct (ix_te s); [discriminate E|]. destruct (ix_clen s); injection E as <-; eexists; split; reflexivity. }
  destruct Q as (b & Hh & Q). unfold done, done_eof. rewrite Hh. cbn [hd_len hd_frame]. destruct (oh_bound h) as [n|]; subst b; [|split; [reflexivity|intros _; reflexivity]]. split; [|discriminate].
  destruct (Nat.leb_spec (oh_len h + n) (length x)), (Nat.leb_spec n (length x - oh_len h)); auto; lia.
Qed.
