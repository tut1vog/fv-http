(** * JD-C-IV (file JCIndep): how much a T1 component description must know

    JDC32, what [rdesc] can express.  A description decides from the bytes
    still unread, so it cannot remember what came before.
    - [rdesc_not_universal]: a legal reader record that no description
      produces: on "ab" it takes two one-byte messages, on "b" it takes
      none.

    JDC35, kinds of agreement.  [Simulates r real]: the same records;
    [JCReady.MarksFaithful]: the same starts and message ends.
    - [sim_faithful]: simulation implies faithfulness.
    - [faithful_not_sim]: not conversely; consumption may differ.

    JDC31, JDC34, a lower bound on modelling nginx.
    - [faithful_reads_field]: any description faithful to the nginx model
      separates two inputs that differ only in one digit of
      Content-Length.  Whatever describes nginx for T1 reads the length
      field; no description simpler than a length-field reader will do.

    JDC36, JDC38, the writer side and a system.
    - [ngx_writer ws]: nginx's forwarded requests [ws] as T1's writer:
      one chunk per request ([ReqFwd.qw_bytes]).
    - [fwd_safe]: from two component facts, the writer's requests satisfy
      [ReqFwdDev.qw_ok_dev] and nginx reads each such request exactly
      ([ReqFwdDev.faithful_dev_ngx]), T1 derives that the nginx to nginx
      system violates neither target.  The same conclusion as the existing
      pair theorem [NgxNgx.pair_ngx_ngx_x], reached through T1's two-sided
      observation.

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes JDDomain JDProfile JCLocal JCComp JCReady JCNgx.
From FvHttp Require CompStream NgxReq NgxNgx ReqFwd ReqFwdDev.
Import ListNotations.

(** ** JDC32 *)
Definition ax1 : byte := Byte.x61.
Definition bx1 : byte := Byte.x62.
Definition odd_real : Real := fun s =>
  if list_eq_dec Byte.byte_eq_dec s [ax1; bx1] then [(0, 1, 1); (1, 2, 2)] else [].

Theorem rdesc_not_universal :
  RealOk odd_real /\ ~ exists r, forall s, run r s = odd_real s.
Proof.
  split.
  - intros s. unfold odd_real. destruct (list_eq_dec _ s [ax1; bx1]) as [->|_].
    + split; [cbn; lia|]. intros a b c [E|[E|[]]]; injection E as <- <- <-; cbn; lia.
    + split; [exact I|intros ? ? ? []].
  - intros (r & H). pose proof (H [ax1; bx1]) as H1. pose proof (H [bx1]) as H2.
    unfold odd_real in H1, H2. destruct (list_eq_dec _ [ax1; bx1] [ax1; bx1]) as [_|N]; [|congruence].
    destruct (list_eq_dec _ [bx1] [ax1; bx1]) as [E|_]; [discriminate|].
    unfold run in H1, H2. cbn [length go] in H1, H2. destruct (r [ax1; bx1]) as [((m, c), k)|]; [|discriminate].
    injection H1 as Hm Hc H1. replace c with 1 in H1 by lia. destruct k; [discriminate|]. cbn [skipn] in H1.
    destruct (r [bx1]) as [((m', c'), k')|]; [discriminate|discriminate].
Qed.

(** ** JDC35 *)
Definition Simulates (r : rdesc) (real : Real) : Prop := forall s, run r s = real s.

Theorem sim_faithful r real : Simulates r real -> MarksFaithful r real.
Proof. intros H s. unfold rmarks. rewrite H. reflexivity. Qed.

Definition cut1 : rdesc := fun s => match s with [] => None | _ => Some (1, 1, true) end.

Theorem faithful_not_sim :
  MarksFaithful cut1 (run (interp (Cut 1))) /\ ~ Simulates cut1 (run (interp (Cut 1))).
Proof.
  split.
  - intros [|x s]; [reflexivity|]. unfold rmarks, run. destruct s as [|y s]; [reflexivity|].
    cbn [length go]. unfold cut1, interp. cbn [length]. replace (0 <? 1) with true by reflexivity.
    replace (1 <=? S (S (length s))) with true by (symmetry; apply Nat.leb_le; lia). reflexivity.
  - intros H. specialize (H [ax1; ax1]). vm_compute in H. discriminate H.
Qed.

(** ** JDC31, JDC34 *)
Theorem faithful_reads_field r : MarksFaithful r (ngx_real 100 (fun _ _ => false)) ->
  rmarks r (cl_req Byte.x31) <> rmarks r (cl_req Byte.x32).
Proof. intros F. rewrite !F. unfold ngx_real. vm_compute. discriminate. Qed.

(** ** JDC36, JDC38 *)
Definition ngx_writer (ws : list ReqFwd.qwrite) : list bytes := map ReqFwd.qw_bytes ws.

Lemma wchain_unique p l a b b' : WChain p l -> In (a, b) l -> In (a, b') l -> b = b'.
Proof.
  revert p. induction l as [|(a0, b0) l IH]; intros p W I I'; [destruct I|]. destruct W as (-> & L & W).
  destruct I as [E|I], I' as [E'|I'].
  - injection E as _ <-. injection E' as _ <-. reflexivity.
  - injection E as <- <-. destruct (wchain_low _ _ _ _ W I'). lia.
  - injection E' as <- <-. destruct (wchain_low _ _ _ _ W I). lia.
  - exact (IH _ W I I').
Qed.

Lemma fwd_cuts lim early : forall ws f p x,
  Forall ReqFwdDev.qw_ok_dev ws -> Forall (fun w => ReqFwd.qw_bytes w <> []) ws ->
  In x (go f (desc_of (NgxNgx.ngx_mr lim early)) p (concat (ngx_writer ws))) ->
  exists a b, x = (a, b, b) /\ In (a, b) (wmsgs p (ngx_writer ws)).
Proof.
  destruct (ReqFwdDev.faithful_dev_ngx lim) as (_ & Hf).
  induction ws as [|w ws IH]; intros f p x Ok Ne I.
  - destruct f as [|f]; [destruct I|]. cbn [go] in I. unfold desc_of in I.
    destruct (NgxNgx.ngx_mr lim early []) as [q r k| |]; [|destruct I|destruct I].
    cbn [length] in I. destruct (Nat.ltb_spec (length r) 0); [lia|destruct I].
  - inversion Ok as [|? ? Okw Ok']; subst. inversion Ne as [|? ? Nw Ne']; subst.
    destruct f as [|f]; [destruct I|]. cbn [go ngx_writer map concat] in I |- *. fold (ngx_writer ws) in *.
    specialize (Hf w (concat (ngx_writer ws)) Okw). unfold desc_of in I.
    unfold NgxNgx.ngx_mr in I. unfold ReqFwd.be_ngx in Hf.
    destruct (NgxReq.ngx_req lim (ReqFwd.qw_bytes w ++ concat (ngx_writer ws))) as [m t v fs b r c| |]; [|destruct I|destruct I].
    destruct Hf as (_ & _ & _ & ->). rewrite length_app in I.
    assert (Lw : 0 < length (ReqFwd.qw_bytes w)) by (destruct (ReqFwd.qw_bytes w); [congruence|cbn; lia]).
    destruct (Nat.ltb_spec (length (concat (ngx_writer ws))) (length (ReqFwd.qw_bytes w) + length (concat (ngx_writer ws)))); [|lia].
    replace (length (ReqFwd.qw_bytes w) + length (concat (ngx_writer ws)) - length (concat (ngx_writer ws))) with (length (ReqFwd.qw_bytes w)) in I by lia.
    cbn [wmsgs]. destruct I as [<-|I].
    + exists p, (p + length (ReqFwd.qw_bytes w)). split; [reflexivity|left; reflexivity].
    + destruct (c || _); [destruct I|].
      rewrite skipn_app, skipn_all, Nat.sub_diag in I. cbn [app skipn] in I.
      destruct (IH f _ x Ok' Ne' I) as (a & b' & E & J). exists a, b'. split; [exact E|right; exact J].
Qed.

Theorem fwd_safe lim early ws : Forall ReqFwdDev.qw_ok_dev ws -> Forall (fun w => ReqFwd.qw_bytes w <> []) ws ->
  ~ QCross (sys (ngx_writer ws) (desc_of (NgxNgx.ngx_mr lim early))) /\
  ~ QEnd (sys (ngx_writer ws) (desc_of (NgxNgx.ngx_mr lim early))).
Proof.
  intros Ok Ne. assert (W : WChain 0 (wmsgs 0 (ngx_writer ws))).
  { apply wmsgs_chain. unfold ngx_writer. apply Forall_map. exact Ne. }
  split.
  - intros (s & m & c & I & H). unfold sys, run in I. cbn [rd] in I.
    destruct (fwd_cuts lim early ws _ 0 _ Ok Ne I) as (a & b & E & J). injection E as -> -> ->.
    exact (H a b J (conj eq_refl (le_n _))).
  - intros (s & m & c & b' & I & J' & N). unfold sys, run in I. cbn [rd wr] in I, J'.
    destruct (fwd_cuts lim early ws _ 0 _ Ok Ne I) as (a & b & E & J). injection E as -> -> ->.
    exact (N (wchain_unique _ _ _ _ _ W J J')).
Qed.

(** ** JDC37: component facts that name no candidate

    A reader fact is a message reader of [CompStream] that leaves a strict
    suffix; a writer fact is a list of nonempty chunks.  Neither mentions
    T0 or T1.  [t1_adapt] is T1's adapter; the existing pair theorems
    (for example [NgxNgx.pair_ngx_ngx_x]) consume the same nginx facts
    through [ReqFwd.be_ngx]. *)
Record ReaderFact := { rf_Q : Type; rf_mr : CompStream.mreader rf_Q byte; rf_shrinks : Shrinks rf_mr }.
Record WriterFact := { wf_chunks : list bytes; wf_ok : WOk wf_chunks }.

Definition t1_adapt (w : WriterFact) (r : ReaderFact) : exec := sys (wf_chunks w) (desc_of (rf_mr r)).

Theorem t1_adapt_legal w r : Legal (t1_adapt w r).
Proof. apply sys_legal; [exact (wf_ok w)|apply desc_valid]. Qed.

Definition ngx_reader_fact (lim : nat) (early : bytes -> bytes -> bool) : ReaderFact :=
  {| rf_Q := _; rf_mr := NgxNgx.ngx_mr lim early; rf_shrinks := ngx_shrinks lim early |}.
