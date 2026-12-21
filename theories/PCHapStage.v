(** * PC101–PC106: HAProxy's staged request parsing composes to [hap_req]

    HAProxy 3.5.0 does not read a request with one call.  [h1_process_demux]
    (src/mux_h1.c) calls a stage function by the state of the message, and
    after each call deletes from its input buffer what the call consumed
    ([b_del]):

    - the header section ([h1_handle_headers] → [h1_parse_msg_hdrs] →
      [h1_headers_to_hdr_list]) is parsed from the start of the buffer on
      every call and consumes nothing until it is complete;
    - a Content-Length body ([h1_parse_msg_data]) consumes what is there,
      up to what remains of the length;
    - a chunked body is a loop over a size line ([h1_parse_chunk_size],
      parsed from its start on every call), data (any part of what
      remains of the chunk), the CRLF after the data
      ([h1_skip_chunk_crlf]) and the trailers ([h1_parse_msg_tlrs],
      parsed from their start).

    PC101 [scall] (with [head_dec], [kcall]): one call of a stage, on the buffer it sees, defined
    without [HBStep] and without [hap_req]: its input is the buffer, its
    output the bytes it consumes, the next stage and the body bytes it
    hands on, or a wait, an error, or the end of the message.  The stage
    functions are those of the C code read at the level of the existing
    function models ([hap_reqline], [hap_headers], [chunk_line],
    [trailers]); that each C stage function behaves so is the local
    contract of each stage (H8a–H8f, H8g in docs/pc-evidence.tsv).

    PC102 [hap_req_head], [head_dec_app], [head_suffix]: the header stage
    consumes atomically, so the
    existing stability of a completed parse under appending
    ([HapTrace.hap_reqline_app], [hap_headers_app]) is what it needs.
    PC103 [lres]: the Content-Length body by pieces.  PC104 [kres],
    [kcall_go]: the chunked body by pieces: what the whole-input parser
    [hap_chunked] gives on (consumed ++ anything) is what is left to do
    from the stage reached.  This is incremental parsing correctness
    (PC-F19); it is not prefix stability, which only says a finished
    parse survives appending.
    PC105 [SInv]: the consumed history and the buffer together are the
    logical input of the request; for every continuation, [hap_req] on
    (history ++ continuation) is the residual of the stage.
    PC106 [stage_graph]: every outcome of a staged call (end of message,
    error, wait) is [hap_req]'s outcome on history ++ buffer.  So the
    staged decisions are contained in [graph hap_req] on the logical
    input, which is what [HBStep]'s [h_buf] holds.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes Grammar Spec HapReqLine HapHeaders HapChunked HapReq HapTrace.
From FvHttp Require NgxChunked.
Import ListNotations.

(** ** [hap_chunked] without fuel *)

Lemma chunk_line_len x n z : chunk_line x = LnOk n z -> length z + 3 <= length x.
Proof.
  intros H. destruct (chunk_line_back _ _ _ H) as (hs & ext & Hc & _).
  rewrite (cline_split _ _ _ _ Hc). destruct Hc as (_ & Hs & _).
  destruct (hex_of_size hs Hs) as [Hne _]. destruct hs; [congruence|].
  rewrite !length_app. cbn. lia.
Qed.

Lemma crun_fuel f : forall x, length x < f -> crun f x = crun (S (length x)) x.
Proof.
  induction f as [f IH] using (well_founded_induction lt_wf). intros x Hf.
  destruct f as [|f]; [lia|]. cbn [crun].
  destruct (chunk_line x) as [n y| |] eqn:E; try reflexivity.
  destruct ((n =? 0)%N); [reflexivity|].
  destruct (skipn (N.to_nat n) y) as [|a z] eqn:Sk; [reflexivity|].
  destruct (byte_eqb a CR); [|reflexivity]. destruct z as [|b z']; [reflexivity|].
  destruct (byte_eqb b LF); [|reflexivity].
  pose proof (chunk_line_len _ _ _ E) as L.
  assert (Lz : length z' + 2 <= length y).
  { assert (Ls : length (skipn (N.to_nat n) y) = length (a :: b :: z')) by (rewrite Sk; reflexivity).
    rewrite length_skipn in Ls. cbn in Ls. lia. }
  rewrite (IH f ltac:(lia) z' ltac:(lia)), (IH (length x) ltac:(lia) z' ltac:(lia)). reflexivity.
Qed.

Definition pre (d : bytes) (c : cres) : cres :=
  match c with CDone b tr r => CDone (d ++ b) tr r | e => e end.

Lemma pre_nil c : pre [] c = c.
Proof. destruct c; reflexivity. Qed.

Lemma pre_pre d e c : pre d (pre e c) = pre (d ++ e) c.
Proof. destruct c; cbn; [rewrite app_assoc|..]; reflexivity. Qed.

(** One round of [hap_chunked]: the size line, then the data and CRLF, then
    the rest from the start. *)
Lemma hap_chunked_unfold x : hap_chunked x =
  match chunk_line x with
  | LnMore => CMore
  | LnErr => CErr
  | LnOk n y =>
      if (n =? 0)%N then trailers y
      else let k := N.to_nat n in
        match skipn k y with
        | [] => CMore
        | a :: z =>
            if byte_eqb a CR then
              match z with
              | [] => CMore
              | b :: z' => if byte_eqb b LF then pre (firstn k y) (hap_chunked z') else CErr
              end
            else CErr
        end
  end.
Proof.
  unfold hap_chunked at 1. cbn [crun].
  destruct (chunk_line x) as [n y| |] eqn:E; try reflexivity.
  destruct ((n =? 0)%N); [reflexivity|].
  destruct (skipn (N.to_nat n) y) as [|a z] eqn:Sk; [reflexivity|].
  destruct (byte_eqb a CR); [|reflexivity]. destruct z as [|b z']; [reflexivity|].
  destruct (byte_eqb b LF); [|reflexivity].
  pose proof (chunk_line_len _ _ _ E) as L.
  assert (Lz : length z' + 2 <= length y).
  { assert (Ls : length (skipn (N.to_nat n) y) = length (a :: b :: z')) by (rewrite Sk; reflexivity).
    rewrite length_skipn in Ls. cbn in Ls. lia. }
  rewrite (crun_fuel (length x) z' ltac:(lia)). unfold hap_chunked. destruct (crun _ z'); reflexivity.
Qed.

(** A finished size line depends only on its own bytes. *)
Lemma chunk_line_pre c z x n : chunk_line (c ++ z) = LnOk n z -> chunk_line (c ++ x) = LnOk n x.
Proof.
  intros H. destruct (chunk_line_back _ _ _ H) as (hs & ext & Hc & ->).
  pose proof (cline_split _ _ _ _ Hc) as Ec.
  assert (Ecc : c = (hs ++ ext) ++ [CR; LF]).
  { apply (app_inv_tail z). rewrite Ec, <- !app_assoc. reflexivity. }
  apply (chunk_line_fwd _ hs ext). destruct Hc as (_ & Hs & He & Hlt). split; [|split; [exact Hs|split; assumption]].
  rewrite Ecc, <- app_assoc. cbn [app]. rewrite Spec.line_nocr. apply NgxChunked.next_line_crlf.
  intros Hi. apply in_app_or in Hi as [Hi|Hi];
    [exact (hex_no_lf hs (proj2 (hex_of_size hs Hs)) Hi)|exact (ext_no_lf ext He Hi)].
Qed.

(** ** What a parse leaves is a suffix of its input *)

Lemma hrun_suffix tlr f : forall st s acc x s' fs r,
  hrun tlr f st s acc x = HDone s' fs r -> exists p, x = p ++ r.
Proof.
  induction f as [|f IH]; intros st s acc x s' fs r H; [discriminate|].
  destruct x as [|c x']; [discriminate|]. cbn [hrun] in H.
  assert (G : forall k s acc, (fix go (k : hstep_res) (s : ix) (acc : list field) : hres :=
            match k with
            | HNx st' => hrun tlr f st' s acc x'
            | HFin => HDone s (rev acc) x'
            | HBad => HErr
            | HEmit fl k' => match index tlr s fl with None => HErr | Some (s', o) => go k' s' (rev o ++ acc) end
            end) k s acc = HDone s' fs r -> exists p, c :: x' = p ++ r).
  { induction k as [st'| | |fl k IHk]; intros s0 acc0 E.
    - destruct (IH _ _ _ _ _ _ _ E) as (p & ->). exists (c :: p). reflexivity.
    - injection E as _ _ <-. exists [c]. reflexivity.
    - discriminate.
    - destruct (index tlr s0 fl) as [[s1 o]|]; [|discriminate]. exact (IHk _ _ E). }
  exact (G _ _ _ H).
Qed.

Lemma headers_suffix tlr s x s' fs r : hap_headers tlr s x = HDone s' fs r -> exists p, x = p ++ r.
Proof. apply hrun_suffix. Qed.

Lemma trailers_suffix x b tr r : trailers x = CDone b tr r -> b = [] /\ exists p, x = p ++ r.
Proof.
  unfold trailers. destruct (hap_headers true ix0 x) as [s fs r0| |] eqn:E; try discriminate.
  destruct (existsb (fun f => forbidden_tlr (fst f)) fs); [discriminate|]. intros H. injection H as <- <- <-.
  split; [reflexivity|exact (headers_suffix _ _ _ _ _ _ E)].
Qed.

Lemma reqline_suffix x rl x1 : hap_reqline x = QDone rl x1 -> exists p, x = p ++ x1.
Proof.
  intros H. apply hap_reqline_refines in H. destruct H as (lead & m & w1 & u & w2 & v & eol & -> & _).
  exists (lead ++ m ++ w1 ++ u ++ w2 ++ v ++ eol). rewrite <- !app_assoc. reflexivity.
Qed.

Lemma skipn_suffix (p r : bytes) : skipn (length (p ++ r) - length r) (p ++ r) = r.
Proof.
  rewrite length_app. replace (length p + length r - length r) with (length p) by lia.
  rewrite skipn_app, skipn_all, Nat.sub_diag, skipn_O. reflexivity.
Qed.

Lemma firstn_suffix (p r : bytes) : firstn (length (p ++ r) - length r) (p ++ r) = p.
Proof.
  rewrite length_app. replace (length p + length r - length r) with (length p) by lia.
  rewrite firstn_app, firstn_all, Nat.sub_diag, firstn_O, app_nil_r. reflexivity.
Qed.

(** ** PC101: the stages *)

(** What the header section decides, as [hap_req] decides it. *)
Record meta := MT { mm : bytes; mu : bytes; mv : bytes; mfs : list field; mc : bool }.
Inductive bk := BNone | BLen (k : nat) | BChunk.
Inductive hdres := HdDone (t : meta) (k : bk) (rest : bytes) | HdErr | HdMore.

Definition head_dec (x : bytes) : hdres :=
  match hap_reqline x with
  | QErr => HdErr
  | QMore => HdMore
  | QDone (m, u, v) x1 =>
      match hap_headers false ix0 x1 with
      | HErr => HdErr
      | HMore => HdMore
      | HDone s fs x2 =>
          let mt := find_meth m in
          match uri_check mt u (ix_host s) with
          | None => HdErr
          | Some addh =>
              let fs1 := fs ++ addh in
              if ix_te s && match ix_clen s with Some _ => true | None => false end then HdErr
              else if ix_te s && negb (ix_chnk s) then HdErr
              else if negb (vsn_ok v) then HdErr
              else if negb (mux_ok mt v s fs1) then HdErr
              else
                let t := MT m u v fs1 (ix_clo s || (ix_te s && negb (ver11 v)) || (negb (ver11 v) && negb (ix_kal s))) in
                if is_connect mt then HdDone t BNone x2
                else if ix_te s then HdDone t BChunk x2
                else match ix_clen s with
                     | Some n => HdDone t (BLen (N.to_nat n)) x2
                     | None => HdDone t BNone x2
                     end
          end
      end
  end.

Definition fin (t : meta) (c : cres) : rres :=
  match c with
  | CDone b tr r => RAccept (mm t) (mu t) (mv t) (mfs t) b tr r (mc t)
  | CErr => RErr
  | CMore => RMore
  end.

(** PC103: a Content-Length body with [out] already handed on and [k]
    bytes still to come. *)
Definition lres (t : meta) (k : nat) (out x : bytes) : rres :=
  if length x <? k then RMore else RAccept (mm t) (mu t) (mv t) (mfs t) (out ++ firstn k x) [] (skipn k x) (mc t).

Definition body_whole (t : meta) (k : bk) (x : bytes) : rres :=
  match k with
  | BNone => RAccept (mm t) (mu t) (mv t) (mfs t) [] [] x (mc t)
  | BLen n => lres t n [] x
  | BChunk => fin t (hap_chunked x)
  end.

Lemma hap_req_head x : hap_req x =
  match head_dec x with HdErr => RErr | HdMore => RMore | HdDone t k x2 => body_whole t k x2 end.
Proof.
  unfold hap_req, head_dec.
  destruct (hap_reqline x) as [[[m u] v] x1| |]; try reflexivity.
  destruct (hap_headers false ix0 x1) as [s fs x2| |]; try reflexivity.
  destruct (uri_check _ _ _); [|reflexivity].
  destruct (_ && _); [reflexivity|]. destruct (_ && _); [reflexivity|].
  destruct (negb _); [reflexivity|]. destruct (negb _); [reflexivity|].
  destruct (is_connect _); [reflexivity|]. destruct (ix_te s); [cbn; destruct (hap_chunked x2); reflexivity|].
  destruct (ix_clen s); reflexivity.
Qed.

(** PC102: the header stage consumes nothing until it is done, so a done
    header section survives what arrives after it
    ([hap_reqline_app], [hap_headers_app]). *)
Lemma head_dec_app x t k z y : head_dec x = HdDone t k z -> head_dec (x ++ y) = HdDone t k (z ++ y).
Proof.
  unfold head_dec.
  destruct (hap_reqline x) as [[[m u] v] x1| |] eqn:L; try discriminate.
  rewrite (hap_reqline_app _ _ _ y L).
  destruct (hap_headers false ix0 x1) as [s fs x2| |] eqn:Hh; try discriminate.
  rewrite (hap_headers_app _ _ _ _ _ _ y Hh).
  destruct (uri_check _ _ _); [|discriminate].
  destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|].
  destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
  destruct (is_connect _); [intros H; injection H as <- <- <-; reflexivity|].
  destruct (ix_te s); [intros H; injection H as <- <- <-; reflexivity|].
  destruct (ix_clen s); intros H; injection H as <- <- <-; reflexivity.
Qed.

Lemma head_suffix x t k z : head_dec x = HdDone t k z -> exists p, x = p ++ z.
Proof.
  unfold head_dec.
  destruct (hap_reqline x) as [[[m u] v] x1| |] eqn:L; try discriminate.
  destruct (hap_headers false ix0 x1) as [s fs x2| |] eqn:Hh; try discriminate.
  destruct (reqline_suffix _ _ _ L) as (p & ->). destruct (headers_suffix _ _ _ _ _ _ Hh) as (q & ->).
  assert (K : forall t' k', HdDone t' k' x2 = HdDone t k z -> exists p0, p ++ q ++ x2 = p0 ++ z)
    by (intros t' k' E; injection E as _ _ <-; exists (p ++ q); rewrite app_assoc; reflexivity).
  destruct (uri_check _ _ _); [|discriminate].
  destruct (_ && _); [discriminate|]. destruct (_ && _); [discriminate|].
  destruct (negb _); [discriminate|]. destruct (negb _); [discriminate|].
  destruct (is_connect _); [apply K|]. destruct (ix_te s); [apply K|]. destruct (ix_clen s); apply K.
Qed.

(** PC104: the chunked body.  [KSize]: at a size line; [KData k]: [k]
    bytes of the current chunk still to come; [KCrlf]: at the CRLF after
    the data; [KTlr]: at the trailers. *)
Inductive kst := KSize | KData (k : nat) | KCrlf | KTlr.

Inductive kout := KGo (c d : bytes) (s' : kst) | KWait | KErr | KFin (tr : list field) (rest : bytes).

(** One call of the chunked stage on the buffer it sees: what it consumes
    ([c]), the body bytes it hands on ([d]) and the next stage. *)
Definition kcall (s : kst) (B : bytes) : kout :=
  match s with
  | KSize =>
      match chunk_line B with
      | LnMore => KWait
      | LnErr => KErr
      | LnOk n z =>
          let c := firstn (length B - length z) B in
          if (n =? 0)%N then KGo c [] KTlr else KGo c [] (KData (N.to_nat n))
      end
  | KData k =>
      match B with
      | [] => KWait
      | _ => if length B <? k then KGo B B (KData (k - length B)) else KGo (firstn k B) (firstn k B) KCrlf
      end
  | KCrlf =>
      match B with
      | [] => KWait
      | [a] => if byte_eqb a CR then KWait else KErr
      | a :: b :: _ => if byte_eqb a CR && byte_eqb b LF then KGo [a; b] [] KSize else KErr
      end
  | KTlr =>
      match trailers B with
      | CMore => KWait
      | CErr => KErr
      | CDone _ tr r => KFin tr r
      end
  end.

(** What the whole-input parser still does from a stage. *)
Definition kres (s : kst) (x : bytes) : cres :=
  match s with
  | KSize => hap_chunked x
  | KData k =>
      match skipn k x with
      | [] => CMore
      | a :: z =>
          if byte_eqb a CR then
            match z with
            | [] => CMore
            | b :: z' => if byte_eqb b LF then pre (firstn k x) (hap_chunked z') else CErr
            end
          else CErr
      end
  | KCrlf =>
      match x with
      | [] => CMore
      | a :: z =>
          if byte_eqb a CR then
            match z with
            | [] => CMore
            | b :: z' => if byte_eqb b LF then hap_chunked z' else CErr
            end
          else CErr
      end
  | KTlr => trailers x
  end.

Lemma kcall_go s B c d s' y : kcall s B = KGo c d s' ->
  exists z, B = c ++ z /\ kres s (B ++ y) = pre d (kres s' (z ++ y)).
Proof.
  destruct s as [|k| |]; cbn [kcall].
  - destruct (chunk_line B) as [n z| |] eqn:E; try discriminate.
    pose proof (chunk_line_back _ _ _ E) as (hs & ext & Hc & _).
    pose proof (cline_split _ _ _ _ Hc) as Eb.
    assert (Ec : firstn (length B - length z) B = (hs ++ ext) ++ [CR; LF])
      by (rewrite Eb; replace ((hs ++ ext) ++ CR :: LF :: z) with (((hs ++ ext) ++ [CR; LF]) ++ z)
            by (rewrite <- !app_assoc; reflexivity); apply firstn_suffix).
    assert (EB : B = ((hs ++ ext) ++ [CR; LF]) ++ z) by (rewrite Eb, <- !app_assoc; reflexivity).
    assert (Ln : chunk_line (((hs ++ ext) ++ [CR; LF]) ++ z ++ y) = LnOk n (z ++ y)).
    { apply (chunk_line_pre _ z). rewrite <- EB. exact E. }
    intros H.
    assert (Hc' : c = firstn (length B - length z) B /\ d = [] /\
                  s' = (if (n =? 0)%N then KTlr else KData (N.to_nat n)))
      by (destruct ((n =? 0)%N); injection H as <- <- <-; auto).
    destruct Hc' as (-> & -> & ->). exists z. split; [rewrite Ec; exact EB|].
    cbn [kres]. rewrite pre_nil. rewrite EB at 1. rewrite <- app_assoc, hap_chunked_unfold, Ln.
    destruct ((n =? 0)%N); reflexivity.
  - destruct B as [|b0 B0]; [discriminate|].
    destruct (length (b0 :: B0) <? k) eqn:Lt; intros H; injection H as <- <- <-.
    + apply Nat.ltb_lt in Lt. exists []. split; [rewrite app_nil_r; reflexivity|].
      cbn [kres]. rewrite app_nil_l.
      rewrite skipn_app, firstn_app. replace (k - length (b0 :: B0)) with (k - length (b0 :: B0)) by reflexivity.
      rewrite (skipn_all2 (b0 :: B0)) by lia. rewrite (firstn_all2 (b0 :: B0)) by lia. cbn [app].
      cbn [kres length] in *. generalize (k - S (length B0)) as j. intros j.
      destruct (skipn j y) as [|a z]; [reflexivity|].
      destruct (byte_eqb a CR); [|reflexivity]. destruct z as [|b z']; [reflexivity|].
      destruct (byte_eqb b LF); [|reflexivity]. rewrite pre_pre. reflexivity.
    + apply Nat.ltb_ge in Lt. exists (skipn k (b0 :: B0)). split; [rewrite firstn_skipn; reflexivity|].
      revert Lt. generalize (b0 :: B0) as B. intros B Lt.
      cbn [kres]. rewrite skipn_app, firstn_app. replace (k - length B) with 0 by lia.
      rewrite skipn_O, firstn_O, app_nil_r.
      destruct (skipn k B ++ y) as [|a z]; [reflexivity|].
      destruct (byte_eqb a CR); [|reflexivity]. destruct z as [|b z']; [reflexivity|].
      destruct (byte_eqb b LF); reflexivity.
  - destruct B as [|a [|b B0]]; try discriminate.
    + destruct (byte_eqb a CR); discriminate.
    + destruct (byte_eqb a CR) eqn:Ea; [|discriminate]. destruct (byte_eqb b LF) eqn:Eb; [|discriminate].
      intros H; injection H as <- <- <-. exists B0. split; [reflexivity|].
      cbn [kres app]. rewrite Ea, Eb, pre_nil. reflexivity.
  - destruct (trailers B) as [? ? ?| |]; discriminate.
Qed.

Lemma kcall_wait s B : kcall s B = KWait -> kres s B = CMore.
Proof.
  destruct s as [|k| |]; cbn [kcall kres].
  - rewrite hap_chunked_unfold. destruct (chunk_line B) as [n z| |]; [|discriminate|reflexivity].
    destruct ((n =? 0)%N); discriminate.
  - destruct B as [|b0 B0]; [intros _; rewrite skipn_nil; reflexivity|].
    destruct (_ <? k); discriminate.
  - destruct B as [|a [|b B0]]; [reflexivity| |].
    + destruct (byte_eqb a CR); [reflexivity|discriminate].
    + destruct (byte_eqb a CR && byte_eqb b LF); discriminate.
  - destruct (trailers B) as [? ? ?| |]; [discriminate|discriminate|reflexivity].
Qed.

Lemma kcall_err s B : kcall s B = KErr -> kres s B = CErr.
Proof.
  destruct s as [|k| |]; cbn [kcall kres].
  - rewrite hap_chunked_unfold. destruct (chunk_line B) as [n z| |]; [|reflexivity|discriminate].
    destruct ((n =? 0)%N); discriminate.
  - destruct B as [|b0 B0]; [discriminate|]. destruct (_ <? k); discriminate.
  - destruct B as [|a [|b B0]]; [discriminate| |].
    + destruct (byte_eqb a CR); [discriminate|reflexivity].
    + destruct (byte_eqb a CR) eqn:Ea; [|reflexivity]. destruct (byte_eqb b LF); [discriminate|reflexivity].
  - destruct (trailers B) as [? ? ?| |]; [discriminate|reflexivity|discriminate].
Qed.

Lemma kcall_fin s B tr r : kcall s B = KFin tr r -> kres s B = CDone [] tr r /\ exists p, B = p ++ r.
Proof.
  destruct s as [|k| |]; cbn [kcall kres].
  - destruct (chunk_line B) as [n z| |]; try discriminate. destruct ((n =? 0)%N); discriminate.
  - destruct B as [|b0 B0]; [discriminate|]. destruct (_ <? k); discriminate.
  - destruct B as [|a [|b B0]]; [discriminate| |].
    + destruct (byte_eqb a CR); discriminate.
    + destruct (byte_eqb a CR && byte_eqb b LF); discriminate.
  - destruct (trailers B) as [b tr0 r0| |] eqn:E; try discriminate. intros H; injection H as <- <-.
    destruct (trailers_suffix _ _ _ _ E) as [-> Hs]. split; [reflexivity|exact Hs].
Qed.

(** ** PC101: one call of [h1_process_demux]'s current stage *)

Inductive phase := PHead | PLen (t : meta) (k : nat) | PChunk (t : meta) (s : kst).

(** [SGo c d p']: consume [c], hand on body bytes [d], go to [p'];
    [SFin t b tr r]: the message ends, its last body bytes are [b], [r]
    stays in the buffer. *)
Inductive sout := SGo (c d : bytes) (p' : phase) | SWait | SErr | SFin (t : meta) (b : bytes) (tr : list field) (r : bytes).

Definition scall (p : phase) (B : bytes) : sout :=
  match p with
  | PHead =>
      match head_dec B with
      | HdMore => SWait
      | HdErr => SErr
      | HdDone t BNone z => SFin t [] [] z
      | HdDone t (BLen n) z => SGo (firstn (length B - length z) B) [] (PLen t n)
      | HdDone t BChunk z => SGo (firstn (length B - length z) B) [] (PChunk t KSize)
      end
  | PLen t k =>
      match k with
      | 0 => SFin t [] [] B
      | _ =>
          match B with
          | [] => SWait
          | _ => if length B <? k then SGo B B (PLen t (k - length B)) else SGo (firstn k B) (firstn k B) (PLen t 0)
          end
      end
  | PChunk t s =>
      match kcall s B with
      | KGo c d s' => SGo c d (PChunk t s')
      | KWait => SWait
      | KErr => SErr
      | KFin tr r => SFin t [] tr r
      end
  end.

(** What [hap_req] still does from a stage, the body handed on so far
    being [out]. *)
Definition sres (p : phase) (out x : bytes) : rres :=
  match p with
  | PHead => hap_req x
  | PLen t k => lres t k out x
  | PChunk t s => fin t (pre out (kres s x))
  end.

(** ** PC105: the consumed history [H] and the buffer [B] are the request's
    logical input *)
Definition SInv (H B : bytes) (p : phase) (out : bytes) : Prop :=
  (p = PHead -> H = [] /\ out = []) /\ forall y, hap_req (H ++ B ++ y) = sres p out (B ++ y).

Lemma sinv_init B : SInv [] B PHead [].
Proof. split; [auto|]. intros y. reflexivity. Qed.

(** New bytes arrive at the end of the buffer ([raw_sock_to_buf]). *)
Lemma sinv_recv H B p out e : SInv H B p out -> SInv H (B ++ e) p out.
Proof. intros [P I]. split; [exact P|]. intros y. rewrite <- !app_assoc. apply I. Qed.

Lemma lres_step t k out B y : B <> [] -> k <> 0 ->
  lres t k out (B ++ y) =
  if length B <? k then lres t (k - length B) (out ++ B) y else lres t 0 (out ++ firstn k B) (skipn k B ++ y).
Proof.
  intros Hb Hk. unfold lres. rewrite length_app.
  destruct (length B <? k) eqn:Lt.
  - apply Nat.ltb_lt in Lt.
    replace (length B + length y <? k) with (length y <? k - length B)
      by (destruct (length y <? k - length B) eqn:E1; symmetry;
          [apply Nat.ltb_lt in E1; apply Nat.ltb_lt|apply Nat.ltb_ge in E1; apply Nat.ltb_ge]; lia).
    destruct (length y <? k - length B); [reflexivity|].
    rewrite firstn_app, skipn_app, firstn_all2, skipn_all2 by lia. rewrite <- app_assoc. reflexivity.
  - apply Nat.ltb_ge in Lt. replace (length B + length y <? k) with false by (symmetry; apply Nat.ltb_ge; lia).
    replace (length (skipn k B ++ y) <? 0) with false by reflexivity.
    rewrite firstn_app, skipn_app. replace (k - length B) with 0 by lia.
    cbn [firstn skipn]. rewrite ?app_nil_r. reflexivity.
Qed.

Lemma split_hist (H B y : bytes) k : (H ++ firstn k B) ++ skipn k B ++ y = H ++ B ++ y.
Proof. rewrite <- app_assoc, (app_assoc (firstn k B)), firstn_skipn. reflexivity. Qed.

(** A call that consumes keeps the invariant, the consumed bytes moving
    from the buffer to the history. *)
Theorem sinv_go H B p out c d p' : SInv H B p out -> scall p B = SGo c d p' ->
  exists z, B = c ++ z /\ SInv (H ++ c) z p' (out ++ d).
Proof.
  intros [P I] E. destruct p as [|t k|t s]; cbn [scall] in E.
  - destruct (P eq_refl) as [-> ->].
    destruct (head_dec B) as [t k z| |] eqn:Hd; try discriminate.
    destruct (head_suffix _ _ _ _ Hd) as (q & Eq).
    assert (Ec : firstn (length B - length z) B = q) by (rewrite Eq; apply firstn_suffix).
    assert (K : forall p0, SGo q [] p0 = SGo c d p' ->
                  (forall y, sres p0 [] (z ++ y) = body_whole t k (z ++ y)) ->
                  exists z0, B = c ++ z0 /\ SInv ([] ++ c) z0 p' ([] ++ d)).
    { intros p0 E0 Hs. injection E0 as <- <- <-. exists z. split; [exact Eq|].
      split; [intros ->; destruct k; discriminate|]. intros y. cbn [app]. rewrite app_assoc, <- Eq.
      rewrite hap_req_head, (head_dec_app _ _ _ _ y Hd). symmetry. apply Hs. }
    destruct k as [|n|]; [discriminate| |]; rewrite Ec in E; apply (K _ E);
      [intros y; reflexivity|intros y; cbn [sres]; rewrite pre_nil; reflexivity].
  - destruct k as [|k']; [discriminate|]. destruct B as [|b0 B0]; [discriminate|].
    destruct (length (b0 :: B0) <? S k') eqn:Lt; injection E as <- <- <-.
    + exists []. split; [rewrite app_nil_r; reflexivity|]. split; [discriminate|].
      intros y. rewrite app_nil_l, <- app_assoc, I. cbn [sres]. rewrite (lres_step t (S k') out (b0 :: B0) y) by discriminate.
      rewrite Lt. reflexivity.
    + exists (skipn (S k') (b0 :: B0)). split; [symmetry; apply (firstn_skipn (S k') (b0 :: B0))|]. split; [discriminate|].
      intros y. pose proof (split_hist H (b0 :: B0) y (S k')) as Eh. cbn [firstn skipn] in Eh |- *. rewrite Eh, I. cbn [sres].
      rewrite (lres_step t (S k') out (b0 :: B0) y) by discriminate. rewrite Lt. reflexivity.
  - destruct (kcall s B) as [c0 d0 s'| | |tr r] eqn:K; try discriminate. injection E as <- <- <-.
    destruct (kcall_go s B c0 d0 s' [] K) as (z & Eb & _). exists z. split; [exact Eb|].
    split; [discriminate|]. intros y.
    destruct (kcall_go s B c0 d0 s' y K) as (z' & Eb' & Hk).
    assert (Ez : z' = z) by (rewrite Eb in Eb'; apply app_inv_head in Eb'; symmetry; exact Eb'). subst z'.
    rewrite <- app_assoc, (app_assoc c0 z y), <- Eb, I. cbn [sres]. rewrite Hk, pre_pre. reflexivity.
Qed.

(** ** PC106: every outcome of a staged call is [hap_req]'s outcome on the
    logical input *)
Theorem stage_wait H B p out : SInv H B p out -> scall p B = SWait -> hap_req (H ++ B) = RMore.
Proof.
  intros [P I] E. pose proof (I []) as I0. rewrite !app_nil_r in I0. rewrite I0.
  destruct p as [|t k|t s]; cbn [scall sres] in *.
  - destruct (head_dec B) as [t k z| |] eqn:Hd; try discriminate.
    + destruct k; discriminate.
    + rewrite hap_req_head, Hd. reflexivity.
  - destruct k as [|k']; [discriminate|]. destruct B as [|b0 B0]; [reflexivity|].
    destruct (_ <? _); discriminate.
  - destruct (kcall s B) as [c0 d0 s'| | |tr r] eqn:K; try discriminate.
    rewrite (kcall_wait _ _ K). destruct out; reflexivity.
Qed.

Theorem stage_err H B p out : SInv H B p out -> scall p B = SErr -> hap_req (H ++ B) = RErr.
Proof.
  intros [P I] E. pose proof (I []) as I0. rewrite !app_nil_r in I0. rewrite I0.
  destruct p as [|t k|t s]; cbn [scall sres] in *.
  - destruct (head_dec B) as [t k z| |] eqn:Hd; try discriminate.
    + destruct k; discriminate.
    + rewrite hap_req_head, Hd. reflexivity.
  - destruct k as [|k']; [discriminate|]. destruct B as [|b0 B0]; [discriminate|].
    destruct (_ <? _); discriminate.
  - destruct (kcall s B) as [c0 d0 s'| | |tr r] eqn:K; try discriminate.
    rewrite (kcall_err _ _ K). reflexivity.
Qed.

Theorem stage_fin H B p out t b tr r : SInv H B p out -> scall p B = SFin t b tr r ->
  hap_req (H ++ B) = RAccept (mm t) (mu t) (mv t) (mfs t) (out ++ b) tr r (mc t) /\ exists q, B = q ++ r.
Proof.
  intros [P I] E. pose proof (I []) as I0. rewrite !app_nil_r in I0. rewrite I0.
  destruct p as [|t0 k|t0 s]; cbn [scall sres] in *.
  - destruct (P eq_refl) as [_ ->].
    destruct (head_dec B) as [t1 k z| |] eqn:Hd; try discriminate.
    destruct k; try discriminate. injection E as <- <- <- <-.
    split; [rewrite hap_req_head, Hd; reflexivity|exact (head_suffix _ _ _ _ Hd)].
  - destruct k as [|k'].
    + injection E as <- <- <- <-. split; [|exists []; reflexivity].
      unfold lres. cbn. rewrite !app_nil_r. reflexivity.
    + destruct B as [|b0 B0]; [discriminate|]. destruct (_ <? _); discriminate.
  - destruct (kcall s B) as [c0 d0 s'| | |tr0 r0] eqn:K; try discriminate. injection E as <- <- <- <-.
    destruct (kcall_fin _ _ _ _ K) as [Hk Hs]. rewrite Hk. split; [reflexivity|exact Hs].
Qed.

(** [graph hap_req]: the staged decisions, read on history ++ buffer. *)
Corollary stage_graph H B p out : SInv H B p out ->
  match scall p B with
  | SWait => hap_req (H ++ B) = RMore
  | SErr => hap_req (H ++ B) = RErr
  | SFin t b tr r => hap_req (H ++ B) = RAccept (mm t) (mu t) (mv t) (mfs t) (out ++ b) tr r (mc t)
  | SGo c d p' => exists z, B = c ++ z /\ SInv (H ++ c) z p' (out ++ d)
  end.
Proof.
  intros S. destruct (scall p B) as [c d p'| | |t b tr r] eqn:E.
  - exact (sinv_go _ _ _ _ _ _ _ S E).
  - exact (stage_wait _ _ _ _ S E).
  - exact (stage_err _ _ _ _ S E).
  - exact (proj1 (stage_fin _ _ _ _ _ _ _ _ S E)).
Qed.
