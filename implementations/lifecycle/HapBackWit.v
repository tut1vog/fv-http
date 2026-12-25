(** * IV410: runs of a server connection of HAProxy

    [two_and_part]: the POST and the GET of [HapForwardWit] and then the
    POST again, on one connection.  The first response ends while octets of
    the first request are still in the output buffer; the second stream is
    attached all the same and writes behind them.  Then the connection
    fails: two requests were sent whole, of the third a part, and a part
    that had entered the buffer is dropped.  All premises of
    [HapBackConn.hap_sent] hold.

    [normal_end]: the last stream is given up in the middle; the
    connection ends without an error, all that entered the buffer was sent,
    and of the last request only a part entered it.

    [unfinished_then_next]: a second message behind a part of the first
    is not an arrangement of the two.  A fact about these octets, which are
    written down; no run reaches them, and nothing is said about a machine
    without one of the conditions of [HapBack.keeps] (IV-F116).

    The runs are computed by [play], a function whose steps are steps of
    [HapBack.bstep] ([play_run]); they are runs of the function model and
    not of HAProxy.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool NArith Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser.
From HapFV Require Import HapOct HapState HapObs HapInc HapDemux HapFinal.
From FvHapBridge Require Import HeadSpec HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapHFWitness HapHFConn.
From IVLife Require Import HapOutput HapForward HapForwardWit HapBackConn.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Computing steps *)

(** One piece; of a DATA block at most [k] octets. *)
Definition piece (k : nat) (p : phi) (e : bool) (c : wcfg) : option (bytes * wcfg) :=
  let (s, bs) := c in
  match w_ph s, bs with
  | PReq, BSl m u v f :: bs' => match make_reqline s v f with Some s' => Some (fmt_reqline m u v f, (s', bs')) | None => None end
  | PHdr, BHdr n v :: bs' => match make_hdr s n v with HWrite v' s' => Some (fmt_hdr n v', (s', bs')) | HSkip s' => Some ([], (s', bs')) | HFail => None end
  | PHdr, BEoh :: bs' =>
      if w_hclen s then if w_hconn s then if needs_ws s then None else Some (crlf2, (set_ph s (after (no_more bs' && e)), bs'))
        else Some (fst (eoh_conn p (no_more bs' && e) s), (snd (eoh_conn p (no_more bs' && e) s), bs))
      else Some (fst (eoh_len s), (snd (eoh_len s), bs))
  | PData, BData x :: bs' =>
      if (0 <? k) && (k <? length x) && negb (w_less s) && (N.of_nat k <=? w_curr s)%N then Some (firstn k x, (take_len s k PData, BData (skipn k x) :: bs'))
      else match make_data (no_more bs' && e) s x with Some (o, s') => Some (o, (s', bs')) | None => None end
  | _, _ => None
  end.
Lemma piece_step k p e c o c' : piece k p e c = Some (o, c') -> wstep p e c o c'.
Proof.
  destruct c as [s bs]. unfold piece. destruct (w_ph s) eqn:P; destruct bs as [|[m u v f|n v| |x] bs]; try discriminate.
  - destruct (make_reqline s v f) eqn:E; [|discriminate]. intros H. injection H as <- <-. exact (SReq _ _ _ _ _ _ _ _ _ P E).
  - destruct (make_hdr s n v) eqn:E; [| |discriminate]; intros H; injection H as <- <-; [exact (SHdr _ _ _ _ _ _ _ _ P E)|exact (SSkip _ _ _ _ _ _ _ P E)].
  - destruct (w_hclen s) eqn:L; [destruct (w_hconn s) eqn:Cn; [destruct (needs_ws s) eqn:Nw; [discriminate|]|]|]; intros H; injection H as <- <-;
      [exact (SEnd _ _ _ _ P L Cn Nw)|exact (SConn _ _ _ _ P L Cn)|exact (SLen _ _ _ _ P L)].
  - destruct (_ && _) eqn:G.
    + rewrite !andb_true_iff in G. destruct G as [[[G1 G2] G3] G4]. apply Nat.ltb_lt in G1, G2. apply negb_true_iff in G3. apply N.leb_le in G4. intros H. injection H as <- <-.
      assert (Lk : length (firstn k x) = k) by (rewrite length_firstn; lia).
      pose proof (SData p e s (firstn k x) (skipn k x) bs P G3) as S. rewrite firstn_skipn, Lk in S. apply S; [| |exact G4]; intros E; apply (f_equal (@length _)) in E; [rewrite Lk in E|rewrite length_skipn in E]; cbn in E; lia.
    + destruct (make_data _ s x) as [[o' s']|] eqn:E; [|discriminate]. intros H. injection H as <- <-. exact (SDataAll _ _ _ _ _ _ _ P E).
Qed.

(** Commands: [KPut n k]: [n] pieces; [KSent n]: [n] octets. *)
Inductive cmd := KAttach (h : htx) | KPut (k : nat) | KSent (n : nat) | KErr | KDrop | KShut | KDetach | KClose | KFin.
Definition ok_rsp : rsp := Rsp true true.
Definition act (b : bst) (c : cmd) : option (bev * bst) :=
  match c with
  | KAttach h => match b_ph b, b_cur b, b_err b with
      | CIdle, None, false => Some (EAttach phi0 h, Bst CRun (Some (Strm phi0 h (w0, hx_blks h) [])) (b_buf b) false (b_put b) (b_sent b) (b_lost b) (b_log b ++ [(phi0, h)])) | _, _, _ => None end
  | KPut k => match b_cur b, b_err b, b_ph b with
      | _, _, CClosed => None
      | Some s, false, _ => match piece k (s_p s) (hx_eom (s_h s)) (s_c s) with
          | Some (o, c) => Some (EPut o, Bst (b_ph b) (Some (Strm (s_p s) (s_h s) c (s_put s ++ o))) (b_buf b ++ o) false (b_put b ++ o) (b_sent b) (b_lost b) (b_log b))
          | None => None end
      | _, _, _ => None end
  | KSent n => match firstn n (b_buf b), b_err b, b_ph b with
      | _, _, CClosed => None
      | z :: x, false, _ => Some (ESent (z :: x), Bst (b_ph b) (b_cur b) (skipn n (b_buf b)) false (b_put b) (b_sent b ++ z :: x) (b_lost b) (b_log b))
      | _, _, _ => None end
  | KErr => Some (EErr, Bst (b_ph b) (b_cur b) (b_buf b) true (b_put b) (b_sent b) (b_lost b) (b_log b))
  | KDrop => if b_err b then Some (EDrop (b_buf b), Bst (b_ph b) (b_cur b) [] true (b_put b) (b_sent b) (b_lost b ++ b_buf b) (b_log b)) else None
  | KShut => match b_cur b with Some s => Some (EShut, Bst (closing (b_ph b)) (b_cur b) (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (b_log b)) | None => None end
  | KDetach => match b_cur b with
      | Some s => Some (EDetach ok_rsp, Bst (if keeps b s ok_rsp then CIdle else closing (b_ph b)) None (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (b_log b)) | None => None end
  | KClose => match b_ph b with CIdle => Some (EClose, Bst CClosing (b_cur b) (b_buf b) (b_err b) (b_put b) (b_sent b) (b_lost b) (b_log b)) | _ => None end
  | KFin => match b_ph b, b_buf b, b_err b with CClosing, [], false => Some (EFin, Bst CClosed (b_cur b) [] false (b_put b) (b_sent b) (b_lost b) (b_log b)) | _, _, _ => None end
  end.
Lemma act_step b c e b' : act b c = Some (e, b') -> bstep b e b'.
Proof.
  destruct c as [h|k|n| | | | | |]; unfold act.
  - destruct (b_ph b) eqn:P, (b_cur b) eqn:Cu, (b_err b) eqn:Er; try discriminate. intros H. injection H as <- <-. exact (BAttach b phi0 h P Cu Er).
  - destruct (b_ph b) eqn:P, (b_cur b) as [s|] eqn:Cu, (b_err b) eqn:Er; try discriminate; destruct (piece k (s_p s) _ (s_c s)) as [[o c]|] eqn:E; try discriminate; intros H; injection H as <- <-;
      rewrite <- P; exact (BPut b s o c Cu Er ltac:(rewrite P; discriminate) (piece_step _ _ _ _ _ _ E)).
  - destruct (firstn n (b_buf b)) as [|z x] eqn:F; [destruct (b_err b), (b_ph b); discriminate|]. destruct (b_ph b) eqn:P, (b_err b) eqn:Er; try discriminate; intros H; injection H as <- <-;
      rewrite <- P; (apply (BSent b (z :: x)); [rewrite <- F, firstn_skipn; reflexivity|discriminate|exact Er|rewrite P; discriminate]).
  - intros H. injection H as <- <-. constructor.
  - destruct (b_err b) eqn:Er; [|discriminate]. intros H. injection H as <- <-. exact (BDrop b Er).
  - destruct (b_cur b) as [s|] eqn:Cu; [|discriminate]. intros H. injection H as <- <-. rewrite <- Cu. exact (BShut b s Cu).
  - destruct (b_cur b) as [s|] eqn:Cu; [|discriminate]. intros H. injection H as <- <-. exact (BDetach b s ok_rsp Cu).
  - destruct (b_ph b) eqn:P; try discriminate. intros H. injection H as <- <-. exact (BClose b P).
  - destruct (b_ph b) eqn:P, (b_buf b) eqn:Bu, (b_err b) eqn:Er; try discriminate. intros H. injection H as <- <-. exact (BFin b P Bu Er).
Qed.
Fixpoint play (b : bst) (cs : list cmd) : option bst := match cs with [] => Some b | c :: cs' => match act b c with Some (_, b') => play b' cs' | None => None end end.
Lemma play_from cs : forall es b b', brun b0 es b -> play b cs = Some b' -> exists es', brun b0 es' b'.
Proof.
  induction cs as [|c cs IH]; intros es b b' R H; cbn [play] in H; [injection H as <-; exists es; exact R|]. destruct (act b c) as [[e b1]|] eqn:E; [|discriminate].
  exact (IH _ _ _ (BRS _ _ _ _ _ R (act_step _ _ _ _ E)) H).
Qed.
Lemma play_run cs b : play b0 cs = Some b -> exists es, brun b0 es b.
Proof. exact (play_from cs [] b0 b (BR0 b0)). Qed.

(** ** The messages *)
Definition h_of (r : hrec) : htx := match D r with DFwd h => h | _ => Htx [] false end.
Definition r_post : hreq := held q_post (req_fields q_post) 17.
Definition r_get : hreq := held q_get (req_fields q_get) 16.
Definition h_post : htx := Eval vm_compute in h_of (rec_from r_post 5).
Definition h_get : htx := Eval vm_compute in h_of (rec_from r_get 0).
Definition a_post : request := fwd_request phi0 (rec_from r_post 5).
Definition a_get : request := fwd_request phi0 (rec_from r_get 0).
Definition t_post : bytes := Eval vm_compute in text (phi0, h_post).
Definition t_get : bytes := Eval vm_compute in text (phi0, h_get).

Local Abbreviation Src := (Source unit top CF 1024).
Lemma source_of q r len o h : Goes q r len o -> D (rec_from r len) = DFwd h -> Src (phi0, h) q (fwd_request phi0 (rec_from r len)).
Proof. intros (Ok & Nc & Dn & F & _) E. split; [exact Ok|exact Nc|]. exists more, r, more, len. split; [exact Dn|]. split; [exact F|]. split; [exact E|reflexivity]. Qed.
Lemma src_post : Src (phi0, h_post) q_post a_post.
Proof. exact (source_of _ _ _ _ _ post_forward ltac:(vm_compute; reflexivity)). Qed.
Lemma src_get : Src (phi0, h_get) q_get a_get.
Proof. exact (source_of _ _ _ _ _ get_forward ltac:(vm_compute; reflexivity)). Qed.

(** ** Two whole requests and a part of the third *)
Definition puts (n : nat) : list cmd := repeat (KPut 2) n.
Definition script1 : list cmd :=
  [KAttach h_post] ++ puts 4 ++ [KSent 30] ++ puts 5 ++ [KSent 40; KDetach] ++
  [KAttach h_get] ++ puts 5 ++ [KSent 82; KDetach] ++
  [KAttach h_post] ++ puts 3 ++ [KSent 40] ++ puts 1 ++ [KErr; KDrop; KDetach].

Lemma each l rs m p out : Sourced unit top CF 1024 l rs -> Arranged (map text l) m p out -> Lies l rs m p out.
Proof. exact (lies unit top top CF 1024 cf_ok cf_quiet cf_reads ltac:(vm_compute; discriminate) l rs m p out). Qed.
Lemma cut k (t : bytes) : t = firstn k t ++ skipn k t.
Proof. symmetry. apply firstn_skipn. Qed.

Theorem two_and_part : exists es b p, brun b0 es b /\ Sourced unit top CF 1024 (b_log b) [(q_post, a_post); (q_get, a_get); (q_post, a_post)] /\
  Lies (b_log b) [(q_post, a_post); (q_get, a_get); (q_post, a_post)] 2 p (b_sent b) /\
  b_sent b = t_post ++ t_get ++ p /\ p <> [] /\ b_lost b <> [] /\ b_err b = true.
Proof.
  destruct (play b0 script1) as [b|] eqn:E; [|vm_compute in E; discriminate E]. destruct (play_run _ _ E) as (es & R). vm_compute in E. injection E as <-.
  assert (S : Sourced unit top CF 1024 [(phi0, h_post); (phi0, h_get); (phi0, h_post)] [(q_post, a_post); (q_get, a_get); (q_post, a_post)]).
  { constructor; [exact src_post|]. constructor; [exact src_get|]. constructor; [exact src_post|constructor]. }
  eexists es, _, (firstn 40 t_post). split; [exact R|]. split; [exact S|]. split.
  - apply each; [exact S|]. split; [cbn; lia|]. split; [vm_compute; reflexivity|]. right. exists t_post, (skipn 40 t_post). split; [vm_compute; reflexivity|]. split; [apply cut|vm_compute; discriminate].
  - split; [vm_compute; reflexivity|]. split; [vm_compute; discriminate|]. split; [vm_compute; discriminate|reflexivity].
Qed.

(** Between the first two streams: the connection is idle and can be used
    again, all of the first request entered the buffer, and not all of it
    is sent. *)
Theorem idle_unsent : exists es b, brun b0 es b /\ b_ph b = CIdle /\ b_put b = t_post /\ b_buf b <> [] /\ b_sent b ++ b_buf b = t_post.
Proof.
  destruct (play b0 (firstn 13 script1)) as [b|] eqn:E; [|vm_compute in E; discriminate E]. destruct (play_run _ _ E) as (es & R). vm_compute in E. injection E as <-.
  eexists es, _. split; [exact R|]. repeat split; vm_compute; congruence.
Qed.

(** ** A normal end with an unfinished request *)
Definition script2 : list cmd :=
  [KAttach h_post] ++ puts 9 ++ [KSent 90; KDetach; KAttach h_get] ++ puts 2 ++ [KShut; KDetach; KSent 100; KFin].
Theorem normal_end : exists es b p, brun b0 es b /\ Lies (b_log b) [(q_post, a_post); (q_get, a_get)] 1 p (b_sent b) /\
  p <> [] /\ b_ph b = CClosed /\ b_err b = false /\ b_sent b = b_put b.
Proof.
  destruct (play b0 script2) as [b|] eqn:E; [|vm_compute in E; discriminate E]. destruct (play_run _ _ E) as (es & R). vm_compute in E. injection E as <-.
  eexists es, _, (firstn 47 t_get). split; [exact R|]. split.
  - apply each; [constructor; [exact src_post|constructor; [exact src_get|constructor]]|]. split; [cbn; lia|]. split; [vm_compute; reflexivity|]. right.
    exists t_get, (skipn 47 t_get). split; [vm_compute; reflexivity|]. split; [apply cut|vm_compute; discriminate].
  - split; [vm_compute; discriminate|]. repeat split.
Qed.

(** ** Octets that are no arrangement *)
Theorem unfinished_then_next : ~ exists m p, Arranged [t_post; t_get] m p (firstn 64 t_post ++ t_get).
Proof. intros (m & p & A). destruct (arranged_prefix _ _ _ _ A) as (r & E). apply (f_equal (firstn 80)) in E. vm_compute in E. discriminate E. Qed.
