(** * CO-08 (file JCNgx): nginx as a reader of T1

    T1's component language gets one more form of reader, [desc_of mr]:
    any message reader [mr] of the project ([CompStream.mreader]: one
    request off the front of the input, the rest, and whether it closes),
    read as a T1 description.  Message end and consumption are both where
    the rest begins.  This covers readers that find the end through a
    length field, which [JCComp.rspec] cannot express.

    - [desc_valid]: always a valid description.
    - [desc_cuts]: when the reader's rest is a strict suffix of its input
      ([Shrinks]), the T1 run of [desc_of mr] calls [mr] on exactly the
      inputs [CompStream.mstream] calls it on, and records where each
      request starts and where the rest begins.
    - [ngx_shrinks]: nginx's request parser [NgxReq.ngx_req] leaves a strict
      suffix; hence [ngx_cuts] for [NgxNgx.ngx_mr], the reader that
      [NgxNgx.ngx_rd_rloop] shows nginx's read loop is made of.
    - [ngx_t1]: T1's verdicts on [desc_of (ngx_mr lim early)] are the
      verdicts on that model of nginx, for every writer and both targets.

    What this does not give: that the C program cuts where [ngx_req]
    does.  That link belongs to IV and is not proved here (see
    docs/jd-c-iii-v1.md and the CO-08 report).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From FvHttp Require Import Bytes JDDomain JDProfile JCLocal JCComp JCReady.
From Stdlib Require String.
From FvHttp Require CompStream NgxReqLine NgxHeaders NgxChunked NgxReq NgxNgx NgxPolicy.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition Shrinks {Q} (mr : CompStream.mreader Q byte) : Prop :=
  forall x q r k, mr x = CompStream.MAcc q r k -> exists p, p <> [] /\ x = p ++ r.

Definition desc_of {Q} (mr : CompStream.mreader Q byte) : rdesc := fun s =>
  match mr s with
  | CompStream.MAcc _ rest k => if length rest <? length s then Some (length s - length rest, length s - length rest, k) else None
  | _ => None
  end.

Theorem desc_valid {Q} (mr : CompStream.mreader Q byte) : Valid (desc_of mr).
Proof.
  intros s m c k E. unfold desc_of in E. destruct (mr s) as [q r k'| |]; try discriminate.
  destruct (Nat.ltb_spec (length r) (length s)); [|discriminate]. injection E as <- <- _. lia.
Qed.

(** The requests a stream reader takes, with where each starts and where
    its rest begins. *)
Fixpoint mcuts {Q} (mr : CompStream.mreader Q byte) (f p : nat) (x : bytes) : list (nat * nat * nat) :=
  match f with
  | 0 => []
  | S f => match mr x with
           | CompStream.MAcc _ rest k => let e := p + (length x - length rest) in
               (p, e, e) :: (if k then [] else mcuts mr f e rest)
           | _ => []
           end
  end.

Lemma mcuts_len {Q} (mr : CompStream.mreader Q byte) : forall f p x, length (mcuts mr f p x) = length (CompStream.mstream mr f x).
Proof.
  induction f as [|f IH]; intros p x; [reflexivity|]. cbn [mcuts CompStream.mstream].
  destruct (mr x) as [q r k| |]; [|reflexivity|reflexivity]. destruct k; [reflexivity|]. cbn [length]. rewrite IH. reflexivity.
Qed.

Lemma sfx_skipn (p r : bytes) : skipn (length (p ++ r) - length r) (p ++ r) = r.
Proof. rewrite length_app. replace (length p + length r - length r) with (length p) by lia. rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity. Qed.

Theorem desc_cuts {Q} (mr : CompStream.mreader Q byte) : Shrinks mr ->
  forall f p x, go f (desc_of mr) p x = mcuts mr f p x.
Proof.
  intros S. induction f as [|f IH]; intros p x; [reflexivity|]. cbn [go mcuts]. unfold desc_of at 1.
  destruct (mr x) as [q r k| |] eqn:E; [|reflexivity|reflexivity].
  destruct (S _ _ _ _ E) as (pre & N & ->).
  assert (L : length r < length (pre ++ r)) by (rewrite length_app; destruct pre; [congruence|cbn; lia]).
  apply Nat.ltb_lt in L. rewrite L. f_equal. destruct k; [reflexivity|].
  rewrite sfx_skipn. apply IH.
Qed.

Corollary run_cuts {Q} (mr : CompStream.mreader Q byte) s : Shrinks mr ->
  run (desc_of mr) s = mcuts mr (length s) 0 s /\ length (run (desc_of mr) s) = length (CompStream.mstream mr (length s) s).
Proof. intros S. unfold run. rewrite (desc_cuts mr S). split; [reflexivity|apply mcuts_len]. Qed.

(** ** nginx's parser leaves a strict suffix *)
Lemma rrun_sfx f : forall st x rl r, NgxReqLine.rrun f st x = NgxReqLine.LDone rl r -> exists p, p <> [] /\ x = p ++ r.
Proof.
  induction f as [|f IH]; intros st x rl r H; [discriminate|].
  destruct x as [|ch x']; [discriminate|]. cbn [NgxReqLine.rrun] in H.
  destruct (NgxReqLine.rstep st ch) as [st'|m t maj mi|].
  - destruct (IH _ _ _ _ H) as (p & _ & ->). exists (ch :: p). split; [discriminate|reflexivity].
  - unfold NgxReqLine.rfin in H. destruct (_ && _); [discriminate|]. injection H as _ <-. exists [ch]. split; [discriminate|reflexivity].
  - discriminate.
Qed.

Lemma hrun_sfx f : forall st x fs r, NgxHeaders.hrun f st x = NgxHeaders.HDone fs r -> exists p, x = p ++ r.
Proof.
  induction f as [|f IH]; intros st x fs r H; [discriminate|].
  destruct x as [|ch x']; [discriminate|]. cbn [NgxHeaders.hrun] in H.
  destruct (NgxHeaders.hstep st ch) as [st'|n inv v| |].
  - destruct (IH _ _ _ _ H) as (p & ->). exists (ch :: p). reflexivity.
  - unfold NgxHeaders.emit in H. destruct (NgxHeaders.hrun f NgxHeaders.HStart x') as [fs0 r0| |] eqn:E.
    + destruct (IH _ _ _ _ E) as (p & ->). destruct inv; injection H as _ <-; exists (ch :: p); reflexivity.
    + destruct inv; discriminate.
    + destruct inv; discriminate.
  - injection H as _ <-. exists [ch]. reflexivity.
  - discriminate.
Qed.

Lemma ngx_run_sfx lim f : forall st size x b r, NgxChunked.ngx_run lim f st size x = NgxChunked.NDone b r -> exists p, x = p ++ r.
Proof.
  induction f as [|f IH]; intros st size x b r H; [discriminate|].
  destruct st; cbn [NgxChunked.ngx_run] in H;
    try (destruct x as [|ch x']; [destruct (NgxChunked.size_cap lim <? size); discriminate|];
         destruct (NgxChunked.ngx_step lim _ size ch) as [st' s'| |];
         [destruct (IH _ _ _ _ _ H) as (p & ->); exists (ch :: p); reflexivity
         |injection H as _ <-; exists [ch]; reflexivity|discriminate]).
  destruct (length x <? size); [discriminate|].
  destruct (NgxChunked.ngx_run lim f NgxChunked.StAfterData 0 (skipn size x)) as [b0 r0| |] eqn:E; try discriminate.
  injection H as _ <-. destruct (IH _ _ _ _ _ E) as (p & Ep). exists (firstn size x ++ p).
  rewrite <- app_assoc, <- Ep. symmetry. apply firstn_skipn.
Qed.

Theorem ngx_req_sfx lim x m t v fs b r c :
  NgxReq.ngx_req lim x = NgxReq.NAccept m t v fs b r c -> exists p, p <> [] /\ x = p ++ r.
Proof.
  unfold NgxReq.ngx_req. destruct (NgxReqLine.ngx_reqline x) as [[[m0 t0] v0] x1| |] eqn:E1; try discriminate.
  unfold NgxReqLine.ngx_reqline in E1. destruct (rrun_sfx _ _ _ _ _ E1) as (p1 & N1 & ->).
  assert (Up : forall p2, (p1 ++ p2) <> []) by (intros p2 X; apply N1; destruct p1; [reflexivity|discriminate X]).
  destruct (match NgxReq.rl_host m0 t0 with Some h => negb (NgxReq.validate_host h) | None => false end); [discriminate|].
  destruct (fst v0 =? 0).
  { intros H. injection H as _ _ _ _ _ <- _. exists p1. split; [exact N1|reflexivity]. }
  destruct (NgxHeaders.ngx_headers x1) as [fs0 x2| |] eqn:E2; try discriminate.
  unfold NgxHeaders.ngx_headers in E2. destruct (hrun_sfx _ _ _ _ _ E2) as (p2 & ->).
  destruct (NgxReq.handle_all NgxReq.nix0 fs0) as [s|]; [|discriminate].
  repeat match goal with
         | |- (if ?c then _ else _) = _ -> _ => destruct c; [discriminate|]
         end.
  destruct (NgxReq.n_te s) as [u|].
  - destruct (NgxChunked.ngx_chunked lim x2) as [b0 r0| |] eqn:E3; try discriminate.
    unfold NgxChunked.ngx_chunked in E3. destruct (ngx_run_sfx _ _ _ _ _ _ _ E3) as (p3 & ->).
    intros H. injection H as _ _ _ _ _ <- _. exists (p1 ++ p2 ++ p3). split; [apply Up|rewrite !app_assoc; reflexivity].
  - destruct (match NgxReq.n_cl s with Some u => Some (NgxReq.atoof u) | None => None end) as [[kn|]|].
    + destruct (length x2 <? N.to_nat kn); [discriminate|].
      intros H. injection H as _ _ _ _ _ <- _. exists (p1 ++ p2 ++ firstn (N.to_nat kn) x2).
      split; [apply Up|]. rewrite <- !app_assoc, firstn_skipn. reflexivity.
    + intros H. injection H as _ _ _ _ _ <- _. exists (p1 ++ p2). split; [apply Up|rewrite app_assoc; reflexivity].
    + intros H. injection H as _ _ _ _ _ <- _. exists (p1 ++ p2). split; [apply Up|rewrite app_assoc; reflexivity].
Qed.

Theorem ngx_shrinks lim early : Shrinks (NgxNgx.ngx_mr lim early).
Proof.
  intros x q r k H. unfold NgxNgx.ngx_mr in H.
  destruct (NgxReq.ngx_req lim x) as [m t v fs b r0 c| |] eqn:E; try discriminate.
  injection H as _ <- _. exact (ngx_req_sfx _ _ _ _ _ _ _ _ _ E).
Qed.

Corollary ngx_cuts lim early s :
  run (desc_of (NgxNgx.ngx_mr lim early)) s = mcuts (NgxNgx.ngx_mr lim early) (length s) 0 s /\
  length (run (desc_of (NgxNgx.ngx_mr lim early)) s) = length (CompStream.mstream (NgxNgx.ngx_mr lim early) (length s) s).
Proof. exact (run_cuts _ s (ngx_shrinks lim early)). Qed.

(** [NgxPolicy.ngx_full_mr_close], the reader IV's decision model refines
    to ([ImplDecide.c_req_refines] in implementations/nginx/bridge), gives
    the same description: it differs from [ngx_mr] only in the request it
    returns. *)
Lemma ngx_close_same lim early x : desc_of (NgxPolicy.ngx_full_mr_close lim early) x = desc_of (NgxNgx.ngx_mr lim early) x.
Proof. unfold desc_of, NgxPolicy.ngx_full_mr_close, NgxNgx.ngx_mr. destruct (NgxReq.ngx_req lim x); reflexivity. Qed.

(** The real reader here is the model: nginx's requests taken off the
    stream, with where each starts and where its rest begins. *)
Definition ngx_real (lim : nat) (early : bytes -> bytes -> bool) : Real := fun s => mcuts (NgxNgx.ngx_mr lim early) (length s) 0 s.

Theorem ngx_t1 lim early : forall w,
  (QCross (sys w (desc_of (NgxNgx.ngx_mr lim early))) <-> QCross (realsys w (ngx_real lim early))) /\
  (QEnd (sys w (desc_of (NgxNgx.ngx_mr lim early))) <-> QEnd (realsys w (ngx_real lim early))).
Proof.
  apply faithful_enough. intros s. unfold rmarks, ngx_real. rewrite (proj1 (ngx_cuts lim early s)). reflexivity.
Qed.

(** ** A length field needs its bytes in the composition key

    Two inputs that differ only in one digit of Content-Length have the
    same key for any byte set without those digits, and nginx cuts them
    differently.  So no key made of delimiter positions makes nginx keyed
    ([JCComp.KeyedBy]); the key has to carry the field's bytes. *)
Definition crlf : bytes := [Byte.x0d; Byte.x0a].
Definition cl_pre : bytes := NgxReq.s2b "POST / HTTP/1.1" ++ crlf ++ NgxReq.s2b "Host: a" ++ crlf ++ NgxReq.s2b "Content-Length: ".
Definition cl_post : bytes := crlf ++ crlf ++ NgxReq.s2b "xx".
Definition cl_req (d : byte) : bytes := cl_pre ++ [d] ++ cl_post.

Lemma key_digit D (a b : byte) : ~ In a D -> ~ In b D -> forall pre post : bytes, key D (pre ++ [a] ++ post) = key D (pre ++ [b] ++ post).
Proof.
  intros Na Nb pre post. unfold key. rewrite !map_app. f_equal. f_equal. cbn. f_equal. unfold mask.
  assert (F : forall x, ~ In x D -> existsb (Byte.eqb x) D = false).
  { intros x Nx. apply Bool.not_true_iff_false. intros X. apply existsb_exists in X as (y & I & E). apply eqb_iff in E. subst y. exact (Nx I). }
  rewrite (F a Na), (F b Nb). reflexivity.
Qed.

Theorem ngx_needs_field D : ~ In Byte.x31 D -> ~ In Byte.x32 D ->
  key D (cl_req Byte.x31) = key D (cl_req Byte.x32) /\
  run (desc_of (NgxNgx.ngx_mr 100 (fun _ _ => false))) (cl_req Byte.x31) <>
  run (desc_of (NgxNgx.ngx_mr 100 (fun _ _ => false))) (cl_req Byte.x32) /\
  ~ KeyedBy (fun r => r = desc_of (NgxNgx.ngx_mr 100 (fun _ _ => false))) (key D).
Proof.
  intros N1 N2. assert (K : key D (cl_req Byte.x31) = key D (cl_req Byte.x32)) by (apply key_digit; assumption).
  assert (R : run (desc_of (NgxNgx.ngx_mr 100 (fun _ _ => false))) (cl_req Byte.x31) <>
              run (desc_of (NgxNgx.ngx_mr 100 (fun _ _ => false))) (cl_req Byte.x32)) by (vm_compute; discriminate).
  split; [exact K|split; [exact R|]]. intros H. exact (R (H _ _ _ eq_refl K)).
Qed.
