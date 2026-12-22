(** * IV97: the chunked body functions, as the C code reads

    Three functions of include/haproxy/h1.h, on contiguous memory:

    - [h1_parse_chunk_ext]: [xscan], an automaton over the extensions up to
      the CR, whose states are the program points of the C loops;
    - the size line of [h1_parse_chunk_size]: [size_line], one or more hex
      digits (the size below 2^52), extensions, CRLF;
    - [h1_skip_chunk_crlf]: [crlf_scan], the CRLF after the data.

    [SizeRet] and [CrlfRet] are the interfaces: what a call returns, with
    the position the C code returns ([size_ret], [crlf_ret]: octets
    consumed, 0 to wait, negative on an error).  [Verif_line.body_line]
    and [Verif_ext.body_ext] prove the first two functions of the C code on
    contiguous memory; [h1_skip_chunk_crlf] and the loop of
    [h1_parse_chunk_size] on a wrapped buffer are not proved (H8g).

    [size_line_app_ok], [size_line_app_err], [size_line_more]: a decision
    does not change when more octets arrive, and a line that waits has
    consumed nothing.  These are what a caller needs that parses again
    from the start of the line, as HAProxy does. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From HapFV Require Import HapOct.
Import ListNotations.

(** ** Extensions: [h1_parse_chunk_ext] *)

(** The quoted-string loop condition [!HTTP_IS_CTL(c) || HTTP_IS_SPHT(c)]. *)
Definition xq_ok (b : byte) : bool := negb (hc_ctl b) || hc_spht b.

(** [XTop bws]: the head of the outer loop; [bws]: blanks were just skipped. *)
Inductive xsst := XTop (bws : bool) | XSemi | XName | XNameB | XEq | XVal | XQuo (bs : bool).

Definition xtop_step (b : byte) : option xsst :=
  if oct_eqb b x3b then Some XSemi else if hc_spht b then Some (XTop true) else None.

Definition xsstep (st : xsst) (b : byte) : option xsst :=
  match st with
  | XTop _ => xtop_step b
  | XSemi => if hc_spht b then Some XSemi else if hc_tok b then Some XName else None
  | XName => if hc_tok b then Some XName else if hc_spht b then Some XNameB
             else if oct_eqb b x3d then Some XEq else xtop_step b
  | XNameB => if hc_spht b then Some XNameB else if oct_eqb b x3d then Some XEq else xtop_step b
  | XEq => if hc_spht b then Some XEq else if hc_tok b then Some XVal
           else if oct_eqb b x22 then Some (XQuo false) else None
  | XVal => if hc_tok b then Some XVal else xtop_step b
  | XQuo false =>
      if xq_ok b then
        if oct_eqb b x22 then Some (XTop false) else if oct_eqb b x5c then Some (XQuo true) else Some (XQuo false)
      else None
  | XQuo true => if xq_ok b then Some (XQuo false) else None
  end.

(** At CR: [!(bws || equal || quote)]. *)
Definition xacc (st : xsst) : bool := match st with XTop false | XName | XVal => true | _ => false end.

(** [XCR r]: the CR was met, [r] follows it. *)
Inductive xsres := XCR (rest : octs) | XErr | XMore.

Fixpoint xscan (st : xsst) (x : octs) : xsres :=
  match x with
  | [] => XMore
  | b :: x' =>
      if oct_eqb b oCR then (if xacc st then XCR x' else XErr)
      else match xsstep st b with Some st' => xscan st' x' | None => XErr end
  end.

(** ** The size line: [h1_parse_chunk_size] *)

(** [chunk & 0xF0000000000000] after each digit. *)
Definition size_max : N := (2 ^ 52)%N.

Inductive digres := DgOk (n : N) (rest : octs) | DgErr | DgMore.

Fixpoint digs (acc : N) (x : octs) : digres :=
  match x with
  | [] => DgMore
  | c :: x' =>
      match hc_hexv c with
      | Some d => let a := (acc * 16 + d)%N in if (size_max <=? a)%N then DgErr else digs a x'
      | None => DgOk acc x
      end
  end.

Inductive sizeres := SzLine (n : N) (rest : octs) | SzBad | SzWait.

Definition size_line (x : octs) : sizeres :=
  match x with
  | [] => SzWait
  | c :: _ =>
      match hc_hexv c with
      | None => SzBad                          (* empty size not allowed *)
      | Some _ =>
          match digs 0 x with
          | DgMore => SzWait
          | DgErr => SzBad
          | DgOk n y =>
              match xscan (XTop false) y with
              | XMore => SzWait
              | XErr => SzBad
              | XCR [] => SzWait
              | XCR (d :: z) => if oct_eqb d oLF then SzLine n z else SzBad
              end
          end
      end
  end.

(** ** The CRLF after the data: [h1_skip_chunk_crlf] *)
Inductive crlfres := CrOk (rest : octs) | CrBad | CrWait.

Definition crlf_scan (x : octs) : crlfres :=
  match x with
  | [] => CrWait
  | a :: x' => if oct_eqb a oCR
               then match x' with [] => CrWait | b :: r => if oct_eqb b oLF then CrOk r else CrBad end
               else CrBad
  end.

(** ** The interfaces *)
Definition SizeRet (x : octs) (r : Z) (n : N) : Prop :=
  match size_line x with
  | SzLine m z => r = Z.of_nat (length x - length z) /\ n = m
  | SzWait => r = 0%Z
  | SzBad => (r < 0)%Z
  end.

Definition CrlfRet (x : octs) (r : Z) : Prop :=
  match crlf_scan x with CrOk _ => r = 2%Z | CrWait => r = 0%Z | CrBad => (r < 0)%Z end.

(** ** Facts *)

Lemma digs_split x : forall acc n y, digs acc x = DgOk n y ->
  exists u, x = u ++ y /\ forallb (fun c => match hc_hexv c with Some _ => true | None => false end) u = true.
Proof.
  induction x as [|c x IH]; intros acc n y H; cbn [digs] in H; [discriminate|].
  destruct (hc_hexv c) eqn:E.
  - destruct (size_max <=? _)%N; [discriminate|]. destruct (IH _ _ _ H) as (u & -> & Hu).
    exists (c :: u). cbn [app forallb]. rewrite E. auto.
  - injection H as <- <-. exists []. auto.
Qed.

Lemma digs_bound x : forall acc n y, (acc < size_max)%N -> digs acc x = DgOk n y -> (n < size_max)%N.
Proof.
  induction x as [|c x IH]; intros acc n y Ha H; cbn [digs] in H; [discriminate|].
  destruct (hc_hexv c) as [d|]; [|injection H as <- _; exact Ha].
  destruct (size_max <=? _)%N eqn:E; [discriminate|]. apply N.leb_gt in E. exact (IH _ _ _ E H).
Qed.

Lemma xscan_split x : forall st r, xscan st x = XCR r -> exists u, x = u ++ oCR :: r /\ ~ In oCR u.
Proof.
  induction x as [|b x IH]; intros st r H; cbn in H; [discriminate|].
  destruct (oct_eqb b oCR) eqn:E.
  - apply oct_eqb_eq in E. subst b. destruct (xacc st); [injection H as <-|discriminate]. exists []. auto.
  - destruct (xsstep st b) as [st'|]; [|discriminate]. destruct (IH _ _ H) as (u & -> & Hu). exists (b :: u).
    split; [reflexivity|]. intros [K|K]; [subst b; rewrite oct_eqb_refl in E; discriminate|exact (Hu K)].
Qed.

(** A complete line: digits, extensions without a CR, CRLF; its size is
    below 2^52, and it is at least three octets long. *)
Theorem size_line_shape x n z : size_line x = SzLine n z ->
  exists h e, x = h ++ e ++ [oCR; oLF] ++ z /\ h <> [] /\
    forallb (fun c => match hc_hexv c with Some _ => true | None => false end) h = true /\ ~ In oCR e /\ (n < size_max)%N.
Proof.
  intros H. destruct x as [|c x]; [discriminate|]. unfold size_line in H.
  destruct (hc_hexv c) as [d|] eqn:Ec; [|discriminate].
  destruct (digs 0 (c :: x)) as [m y| |] eqn:Ed; try discriminate.
  destruct (xscan (XTop false) y) as [[|b r]| |] eqn:Ex; try discriminate.
  destruct (oct_eqb b oLF) eqn:Eb; [|discriminate]. injection H as <- <-. apply oct_eqb_eq in Eb. subst b.
  destruct (digs_split _ _ _ _ Ed) as (h & Eh & Hh). destruct (xscan_split _ _ _ Ex) as (e & -> & He).
  exists h, e. rewrite Eh. repeat split; auto.
  - intros ->. cbn [app] in Eh. rewrite <- Eh in Ed. cbn [digs] in Ed. rewrite Ec in Ed.
    destruct (size_max <=? _)%N; [discriminate|]. destruct (digs_split _ _ _ _ Ed) as (u & Eu & _).
    apply (f_equal (@length byte)) in Eu. rewrite length_app in Eu. cbn in Eu. lia.
  - exact (digs_bound _ 0%N _ _ eq_refl Ed).
Qed.

Corollary size_line_len x n z : size_line x = SzLine n z -> length z + 3 <= length x.
Proof.
  intros H. destruct (size_line_shape _ _ _ H) as (h & e & -> & Hh & _). rewrite !length_app. cbn.
  destruct h; [congruence|]. cbn. lia.
Qed.

(** *** A complete line depends on its own octets only *)
Definition digstop (y : octs) : Prop := match y with [] => False | c :: _ => hc_hexv c = None end.

Lemma digs_own x : forall acc n y, digs acc x = DgOk n y ->
  digstop y /\ exists u, x = u ++ y /\ forall y', digstop y' -> digs acc (u ++ y') = DgOk n y'.
Proof.
  induction x as [|c x IH]; intros acc n y H; cbn [digs] in H; [discriminate|].
  destruct (hc_hexv c) as [d|] eqn:E.
  - destruct (size_max <=? _)%N eqn:Em; [discriminate|]. destruct (IH _ _ _ H) as (Hy & u & -> & Hu). split; [exact Hy|].
    exists (c :: u). split; [reflexivity|]. intros y' Hy'. cbn [app digs]. rewrite E, Em. exact (Hu y' Hy').
  - injection H as <- <-. split; [exact E|]. exists []. split; [reflexivity|]. intros y' Hy'. destruct y' as [|b y']; [destruct Hy'|].
    cbn [app digs]. rewrite Hy'. reflexivity.
Qed.

Lemma xscan_own x : forall st r, xscan st x = XCR r ->
  exists u, x = u ++ oCR :: r /\ forall r', xscan st (u ++ oCR :: r') = XCR r'.
Proof.
  induction x as [|b x IH]; intros st r H; cbn [xscan] in H; [discriminate|].
  destruct (oct_eqb b oCR) eqn:E.
  - destruct (xacc st) eqn:Ea; [injection H as <-|discriminate]. apply oct_eqb_eq in E. subst b. exists [].
    split; [reflexivity|]. intros r'. cbn. rewrite Ea. reflexivity.
  - destruct (xsstep st b) as [st'|] eqn:Es; [|discriminate]. destruct (IH _ _ H) as (u & -> & Hu). exists (b :: u).
    split; [reflexivity|]. intros r'. cbn [app xscan]. rewrite E, Es. exact (Hu r').
Qed.

Theorem size_line_own x n z : size_line x = SzLine n z ->
  exists c, x = c ++ z /\ forall z', size_line (c ++ z') = SzLine n z'.
Proof.
  intros H. destruct x as [|b x]; [discriminate|]. unfold size_line in H.
  destruct (hc_hexv b) as [d|] eqn:Eb; [|discriminate].
  destruct (digs 0 (b :: x)) as [m y| |] eqn:Ed; try discriminate.
  destruct (xscan (XTop false) y) as [[|l r]| |] eqn:Ex; try discriminate.
  destruct (oct_eqb l oLF) eqn:El; [|discriminate]. injection H as <- <-. apply oct_eqb_eq in El. subst l.
  destruct (digs_own _ _ _ _ Ed) as (Hy & u & Eu & Hu). destruct (xscan_own _ _ _ Ex) as (e & -> & He).
  exists (u ++ e ++ [oCR; oLF]). rewrite Eu, <- !app_assoc. split; [reflexivity|]. intros z'. rewrite <- !app_assoc. cbn [app].
  destruct u as [|b' u].
  - cbn [app] in Eu. rewrite <- Eu in Hy. cbn [digstop] in Hy. congruence.
  - injection Eu as <- _. cbn [app size_line]. rewrite Eb. change (b :: u ++ e ++ oCR :: oLF :: z') with ((b :: u) ++ e ++ oCR :: oLF :: z').
    rewrite Hu by (destruct e; [reflexivity|exact Hy]). rewrite He, oct_eqb_refl. reflexivity.
Qed.

(** *** More octets do not change a decision *)
Lemma digs_app_ok x : forall acc n y w, digs acc x = DgOk n y -> digs acc (x ++ w) = DgOk n (y ++ w).
Proof.
  induction x as [|c x IH]; intros acc n y w H; [discriminate|]. cbn [app digs] in *. destruct (hc_hexv c) as [d|].
  - destruct (size_max <=? _)%N; [discriminate|]. exact (IH _ _ _ w H).
  - injection H as <- <-. reflexivity.
Qed.

Lemma digs_app_err x : forall acc w, digs acc x = DgErr -> digs acc (x ++ w) = DgErr.
Proof.
  induction x as [|c x IH]; intros acc w H; [discriminate|]. cbn [app digs] in *. destruct (hc_hexv c) as [d|]; [|discriminate].
  destruct (size_max <=? _)%N; [reflexivity|exact (IH _ w H)].
Qed.

Lemma xscan_app_cr x : forall st z w, xscan st x = XCR z -> xscan st (x ++ w) = XCR (z ++ w).
Proof.
  induction x as [|b x IH]; intros st z w H; [discriminate|]. cbn in *. destruct (oct_eqb b oCR).
  - destruct (xacc st); [injection H as <-; reflexivity|discriminate].
  - destruct (xsstep st b); [exact (IH _ _ w H)|discriminate].
Qed.

Lemma xscan_app_err x : forall st w, xscan st x = XErr -> xscan st (x ++ w) = XErr.
Proof.
  induction x as [|b x IH]; intros st w H; [discriminate|]. cbn in *. destruct (oct_eqb b oCR).
  - destruct (xacc st); [discriminate|reflexivity].
  - destruct (xsstep st b); [exact (IH _ w H)|reflexivity].
Qed.

Theorem size_line_app_ok x n z w : size_line x = SzLine n z -> size_line (x ++ w) = SzLine n (z ++ w).
Proof.
  intros H. destruct x as [|c x]; [discriminate|]. unfold size_line in *. cbn [app]. destruct (hc_hexv c); [|discriminate].
  change (c :: x ++ w) with ((c :: x) ++ w). destruct (digs 0 (c :: x)) as [m y| |] eqn:Ed; try discriminate.
  rewrite (digs_app_ok _ _ _ _ w Ed). destruct (xscan (XTop false) y) as [r| |] eqn:Ex; try discriminate.
  rewrite (xscan_app_cr _ _ _ w Ex). destruct r as [|b r]; [discriminate|]. cbn [app].
  destruct (oct_eqb b oLF); [injection H as <- <-; reflexivity|discriminate].
Qed.

Theorem size_line_app_err x w : size_line x = SzBad -> size_line (x ++ w) = SzBad.
Proof.
  intros H. destruct x as [|c x]; [discriminate|]. unfold size_line in *. cbn [app]. destruct (hc_hexv c); [|reflexivity].
  change (c :: x ++ w) with ((c :: x) ++ w). destruct (digs 0 (c :: x)) as [m y| |] eqn:Ed; try discriminate.
  - rewrite (digs_app_ok _ _ _ _ w Ed). destruct (xscan (XTop false) y) as [r| |] eqn:Ex; try discriminate.
    + rewrite (xscan_app_cr _ _ _ w Ex). destruct r as [|b r]; [discriminate|]. cbn [app].
      destruct (oct_eqb b oLF); [discriminate|reflexivity].
    + rewrite (xscan_app_err _ _ w Ex). reflexivity.
  - rewrite (digs_app_err _ _ w Ed). reflexivity.
Qed.

(** So a line that is complete in a longer buffer waits on every shorter
    part of it that is not yet the whole line. *)
Corollary size_line_wait x w n z : size_line (x ++ w) = SzLine n z -> length x + length z < length (x ++ w) -> size_line x = SzWait.
Proof.
  intros H L. destruct (size_line x) as [m y| |] eqn:E; [|rewrite (size_line_app_err _ w E) in H; discriminate|reflexivity].
  rewrite (size_line_app_ok _ _ _ w E) in H. injection H as <- <-. pose proof (size_line_len _ _ _ E).
  rewrite !length_app in L. lia.
Qed.

Theorem crlf_scan_ok x r : crlf_scan x = CrOk r <-> x = oCR :: oLF :: r.
Proof.
  split; [|intros ->; reflexivity]. destruct x as [|a [|b x]]; cbn; try discriminate; destruct (oct_eqb a oCR) eqn:Ea; try discriminate.
  destruct (oct_eqb b oLF) eqn:Eb; [|discriminate]. apply oct_eqb_eq in Ea, Eb. subst. intros H. injection H as <-. reflexivity.
Qed.

Lemma crlf_scan_app_err x w : crlf_scan x = CrBad -> crlf_scan (x ++ w) = CrBad.
Proof.
  destruct x as [|a [|b x]]; cbn; try discriminate; destruct (oct_eqb a oCR); try discriminate; auto.
  destruct (oct_eqb b oLF); [discriminate|auto].
Qed.

(** *** What the interfaces give *)
Theorem size_ret_ok x r n : SizeRet x r n -> (0 < r)%Z ->
  (3 <= r <= Z.of_nat (length x))%Z /\ (n < size_max)%N /\ size_line x = SzLine n (skipn (Z.to_nat r) x).
Proof.
  unfold SizeRet. destruct (size_line x) as [m z| |] eqn:E; [|lia|lia]. intros (-> & ->) _.
  pose proof (size_line_len _ _ _ E). destruct (size_line_shape _ _ _ E) as (h & e & Ex & _ & _ & _ & Hn).
  split; [lia|]. split; [exact Hn|]. rewrite Nat2Z.id. f_equal. rewrite Ex. rewrite !app_assoc.
  rewrite length_app, Nat.add_sub, skipn_app, skipn_all, Nat.sub_diag. reflexivity.
Qed.

Theorem size_ret_app x r n w r' n' : SizeRet x r n -> r <> 0%Z -> SizeRet (x ++ w) r' n' ->
  ((0 < r)%Z -> r' = r /\ n' = n) /\ ((r < 0)%Z -> (r' < 0)%Z).
Proof.
  unfold SizeRet. destruct (size_line x) as [m z| |] eqn:E; [| |lia].
  - pose proof (size_line_len _ _ _ E). rewrite (size_line_app_ok _ _ _ w E). intros (-> & ->) _ (-> & ->).
    split; [|lia]. intros _. rewrite !length_app. split; [f_equal; lia|reflexivity].
  - rewrite (size_line_app_err _ w E). intros. split; [lia|auto].
Qed.

Lemma size_ret_ex x : exists r n, SizeRet x r n.
Proof. unfold SizeRet. destruct (size_line x) as [m z| |]; [exists (Z.of_nat (length x - length z)), m; auto|exists (-1)%Z, 0%N; lia|exists 0%Z, 0%N; auto]. Qed.
Lemma crlf_ret_ex x : exists r, CrlfRet x r.
Proof. unfold CrlfRet. destruct (crlf_scan x); [exists 2%Z|exists (-1)%Z|exists 0%Z]; lia. Qed.

Example size_ex1 : size_line [x31; x41; x3b; x61; x3d; x22; x3b; x22; x0d; x0a; x58] = SzLine 26 [x58]. Proof. reflexivity. Qed.
Example size_ex2 : size_line [x31; x20; x0d; x0a] = SzBad. Proof. reflexivity. Qed.
Example size_ex3 : size_line [x31; x0a] = SzBad. Proof. reflexivity. Qed.
Example size_ex4 : size_line [x31; x0d] = SzWait. Proof. reflexivity. Qed.
