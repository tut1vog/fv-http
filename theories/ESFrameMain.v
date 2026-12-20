(** * INV102–INV108, ES220, INV110: consequences of the frame-level invariant

    INV102 [own_unique]: every frame on the wire of a live connection
    belongs to exactly one stream record.
    INV103 [block_exclusive]: at most one stream of a connection is inside
    a field block; [recv_contig]: the receiver's contiguity check
    ([H2Frame.cont_step]) never fails on a reachable state.
    INV104 [block_order]: a field block handed to the decoder is the
    concatenation, in order, of the fragments of one HEADERS frame and
    the CONTINUATION frames that follow it, at the end of what the
    receiver got, which is a prefix of what the sender sent.
    INV105 [body_order]: unless the stream is marked bad, the body is the
    content of the received DATA frames, in sending order.
    INV106 [len_stream], [len_inflight]: the flow-controlled length of the
    DATA frames received is the body length plus the padding overhead;
    the octets in flight that [ESFlow] accounts are the payload lengths
    of the DATA frames on the wire.
    INV107 [end_only_cont], [no_send_after_end]: after a frame with
    END_STREAM the sender sends at most CONTINUATION frames of the same
    field block; HEADERS and DATA are refused.
    INV108 [deliver_complete]: a message is delivered only when the
    receiver got every frame the sender sent on the stream, the stream
    is ended on both sides, no field block of it is open, and the body is
    the content of all its DATA frames.
    ES220 [es220], INV110 [es220_es200]: the joint theorem; every frame
    run projects to a flow-control run (ES210) and to a termination run
    (ES200). *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require H2Frame.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxTerm INVMuxTerm ESMuxTermMain ESFlow INVFlow ESFlowMain
  ESFrame INVFrame.
Import ListNotations.

Fixpoint nsum (l : list nat) : nat := match l with [] => 0 | a :: l' => a + nsum l' end.

Lemma nsum_app l1 l2 : nsum (l1 ++ l2) = nsum l1 + nsum l2.
Proof. induction l1 as [|a l1 IH]; cbn; [reflexivity|]. rewrite IH. lia. Qed.

Lemma sfold_es_state p l q : sfold p l = Some q -> (p = SPEnd \/ p = SPBlk true) -> q = SPEnd \/ q = SPBlk true.
Proof.
  revert p. induction l as [|f l IH]; cbn; intros p H Hp; [injection H as <-; exact Hp|].
  destruct (sauto p f) as [p1|] eqn:A; [|discriminate]. apply (IH p1 H).
  destruct Hp as [->| ->]; destruct f as [sid [fr eh es pd|fr eh|d es pd]]; cbn in A; try discriminate.
  injection A as <-. destruct eh; auto.
Qed.

(** After END_STREAM, only CONTINUATION frames (of the open block). *)
Lemma sfold_after_end p l q : sfold p l = Some q -> (p = SPEnd \/ p = SPBlk true) ->
  forall g, In g l -> exists fr eh, xk g = XCont fr eh.
Proof.
  revert p. induction l as [|f l IH]; cbn; intros p H Hp g Hg; [contradiction|].
  destruct (sauto p f) as [p1|] eqn:A; [|discriminate].
  assert (Hp1 : p1 = SPEnd \/ p1 = SPBlk true).
  { destruct Hp as [->| ->]; destruct f as [sid [fr eh es pd|fr eh|d es pd]]; cbn in A; try discriminate.
    injection A as <-. destruct eh; auto. }
  destruct Hg as [<-|Hg]; [|exact (IH p1 H Hp1 g Hg)].
  destruct Hp as [->| ->]; destruct f as [sid [fr eh es pd|fr eh|d es pd]]; cbn in A; try discriminate.
  exists fr, eh. reflexivity.
Qed.

Lemma sfold_es_seen p l q : sfold p l = Some q -> (exists f, In f l /\ xes f = true) -> q = SPEnd \/ q = SPBlk true.
Proof.
  revert p. induction l as [|f l IH]; cbn; intros p H (g & Hg & Eg); [contradiction|].
  destruct (sauto p f) as [p1|] eqn:A; [|discriminate]. destruct Hg as [<-|Hg]; [|exact (IH p1 H (ex_intro _ g (conj Hg Eg)))].
  apply (sfold_es_state p1 l q H).
  destruct p; destruct f as [sid [fr eh e1 pd|fr eh|d e1 pd]]; cbn in A, Eg; try discriminate; subst e1;
    injection A as <-; try destruct eh; auto.
Qed.

Lemma sauto_K p f k0 : xk f = k0 -> sauto p f = sauto p (mkXF (xsid f) k0).
Proof. destruct f. cbn. intros ->. reflexivity. Qed.

Section Main.
Context {Q D : Type}.
Variable lim : nat.
Variable d0 : D.
Variable dec : D -> bytes -> option (D * list field).
Variable info : list field -> bool.


(** ** INV102 *)

Theorem own_unique (s : xstate Q D) k sl xc f : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In f (wq xc) ->
  exists y, In y (xss s) /\ xkey y = (k, sgen sl, xsid f) /\
    forall y', In y' (xss s) -> xkey y' = (k, sgen sl, xsid f) -> y' = y.
Proof.
  intros I S L X Hf. destruct (sx_own _ _ _ _ _ (xi_slot _ _ I k sl xc S X) L f Hf) as (y & Y).
  destruct (xfind_in _ _ _ Y) as (Hy & Ky). exists y. split; [exact Hy|]. split; [exact Ky|].
  intros y' Hy' Ky'. pose proof (xfind_nodup _ _ _ (xinv_nodup lim s I) Hy' Ky') as Y'. congruence.
Qed.

(** ** INV103 *)

Theorem block_exclusive (s : xstate Q D) k sl xc y1 y2 es1 es2 : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In y1 (xss s) -> In y2 (xss s) ->
  kslot (xkey y1) = k -> kgen (xkey y1) = sgen sl -> kslot (xkey y2) = k -> kgen (xkey y2) = sgen sl ->
  ssp y1 = SPBlk es1 -> ssp y2 = SPBlk es2 -> y1 = y2.
Proof.
  intros I S L X H1 H2 A1 B1 A2 B2 P1 P2. pose proof (xi_slot _ _ I k sl xc S X) as O.
  pose proof (so_blk _ _ (sx_str _ _ _ _ _ O L y1 H1 A1 B1)) as E1.
  pose proof (so_blk _ _ (sx_str _ _ _ _ _ O L y2 H2 A2 B2)) as E2.
  assert (Es : ksid (xkey y1) = ksid (xkey y2)).
  { assert (C1 : sopen xc = H2Frame.CExpect (ksid (xkey y1))) by (apply E1; exists es1; exact P1).
    assert (C2 : sopen xc = H2Frame.CExpect (ksid (xkey y2))) by (apply E2; exists es2; exact P2).
    rewrite C1 in C2. injection C2. auto. }
  assert (Kq : xkey y1 = xkey y2) by (rewrite (key_split (xkey y1)), (key_split (xkey y2)); congruence).
  pose proof (xfind_nodup _ _ _ (xinv_nodup lim s I) H1 Kq) as Y1.
  pose proof (xfind_nodup _ _ _ (xinv_nodup lim s I) H2 eq_refl) as Y2. congruence.
Qed.

Theorem wire_contig (s : xstate Q D) k sl xc : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> cscan (rst xc) (wq xc) = Some (sopen xc).
Proof. intros I S L X. exact (sx_wire _ _ _ _ _ (xi_slot _ _ I k sl xc S X) L). Qed.

(** The receiver never sees a frame that breaks a field block. *)
Theorem recv_contig (s : xstate Q D) k sl xc f rest : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> wq xc = f :: rest -> exists st, H2Frame.cont_step (rst xc) (xwire f) = Some st.
Proof.
  intros I S L X W. pose proof (wire_contig s k sl xc I S L X) as C. rewrite W in C. cbn in C.
  rewrite cont_xwire. destruct (cstep (rst xc) f) as [st|]; [exists st; reflexivity|discriminate].
Qed.

(** ** The shape of a receive step *)

Lemma recv_shape (s : xstate Q D) k s' l : xrecv lim d0 dec info s k = Some (s', l) ->
  exists sl xc f rest y st1, slot_at (fl s) k = Some sl /\ slive sl = true /\ nth_error (xcs s) k = Some xc /\
    wq xc = f :: rest /\ xfind (xss s) (k, sgen sl, xsid f) = Some y /\ cstep (rst xc) f = Some st1 /\
    ((exists fes ro' d' r' m' dl ml blk, @rout Q D dec info (is_late (base (fl s)) (k, sgen sl, xsid f)) k xc y f = ROk fes ro' d' r' m' dl ml blk /\
        frun lim (fl s) fes = Some (fl s', xflow l) /\ xcs s' = set_nth k (mkXC rest (sopen xc) ro' d') (xcs s) /\
        xss s' = xset (xss s) (k, sgen sl, xsid f) (mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) r' m') /\
        xblk l = blk /\ xdel l = (if dl then Some ((k, sgen sl, xsid f), m') else None)) \/
     (exists raw, @rout Q D dec info (is_late (base (fl s)) (k, sgen sl, xsid f)) k xc y f = RErr raw /\ xblk l = Some raw /\ xdel l = None)).
Proof.
  unfold ESFrame.xrecv. destruct (slot_at (fl s) k) as [sl|] eqn:S; [|discriminate].
  destruct (nth_error (xcs s) k) as [xc|] eqn:X; [|discriminate]. destruct (wq xc) as [|f rest] eqn:W; [discriminate|].
  destruct (xfind _ _) as [y|] eqn:Y; [|discriminate].
  destruct (H2Frame.cont_step _ _) as [st1|] eqn:C; [|discriminate]. rewrite cont_xwire in C.
  destruct (slive sl) eqn:L; [|discriminate].
  destruct (rout _ _ _ _ _ _ _) as [fes ro' d' r' m' dl ml blk|raw] eqn:Ro.
  - destruct (frun lim (fl s) fes) as [(f', ls)|] eqn:F; [|discriminate]. intros H. injection H as <- <-.
    exists sl, xc, f, rest, y, st1. do 6 (split; [reflexivity || assumption|]). left.
    exists fes, ro', d', r', m', dl, ml, blk. repeat split; first [exact Ro | exact F | reflexivity].
  - destruct (frun _ _ _) as [(f', ls)|]; [|discriminate]. intros H. injection H as <- <-.
    exists sl, xc, f, rest, y, st1. do 6 (split; [reflexivity || assumption|]). right. exists raw. repeat split; first [exact Ro | reflexivity].
Qed.

Lemma rout_blk late k (xc : xconn D) y f r raw :
  (r = RErr raw \/ exists fes ro' d' r' m' dl ml, r = ROk fes ro' d' r' m' dl ml (Some raw)) ->
  @rout Q D dec info late k xc y f = r -> exists es, snd (rnext xc f) = Some (es, raw).
Proof.
  intros Hr. unfold rout. destruct (xk f) as [fr eh es p|fr eh|d es p] eqn:K.
  3: { destruct late; [|destruct (on_data _ _ _ _ _) as [[[[? ?] ?] ?] ?]]; intros <-;
       destruct Hr as [Hr|(? & ? & ? & ? & ? & ? & ? & Hr)]; discriminate. }
  all: destruct (rnext xc f) as [ro0 [(es0, raw0)|]] eqn:Rn;
    [ |intros <-; destruct Hr as [Hr|(? & ? & ? & ? & ? & ? & ? & Hr)]; discriminate].
  all: destruct (dec (rdec xc) raw0) as [(d1, fs)|];
    [destruct late; [|destruct (on_block _ _ _ _ _ _) as [[[[? ?] ?] ?] ?]]|];
    intros <-; destruct Hr as [Hr|(? & ? & ? & ? & ? & ? & ? & Hr)]; try discriminate;
    injection Hr; intros; subst; exists es0; reflexivity.
Qed.

Lemma rnext_complete (xc : xconn D) f st1 es raw : cstep (rst xc) f = Some st1 -> snd (rnext xc f) = Some (es, raw) ->
  (exists fr p, xk f = XHead fr true es p /\ raw = fr) \/
  (exists fr acc, xk f = XCont fr true /\ ropen xc = Some (xsid f, es, acc) /\ raw = acc ++ fr).
Proof.
  unfold rnext. intros C. destruct (xk f) as [fr eh es1 p|fr eh|d es1 p] eqn:K; cbn.
  - destruct eh; [|discriminate]. intros H. injection H as <- <-. left. exists fr, p. auto.
  - destruct (ropen xc) as [((s1, es1), acc1)|] eqn:Ro; [|discriminate]. destruct eh; [|discriminate].
    intros H. injection H as <- <-. right. exists fr, acc1. split; [reflexivity|]. split; [|reflexivity].
    unfold rst, cstep in C. rewrite Ro, K in C. destruct (Nat.eqb (xsid f) s1) eqn:E; [|discriminate].
    apply Nat.eqb_eq in E. rewrite E. reflexivity.
  - discriminate.
Qed.

(** ** INV104 *)

Definition CompBlk (sid : nat) (es : bool) (blk : list xframe) : Prop :=
  (exists h fr p, blk = [h] /\ xk h = XHead fr true es p /\ xsid h = sid) \/
  (exists ob c fr, blk = ob ++ [c] /\ OpenBlk sid es ob /\ xk c = XCont fr true /\ xsid c = sid).

Lemma strok_of (s : xstate Q D) k sl xc y : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In y (xss s) -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl -> StrOK xc y.
Proof. intros I S L X Hy A B. exact (sx_str _ _ _ _ _ (xi_slot _ _ I k sl xc S X) L y Hy A B). Qed.

Lemma strok_at (s : xstate Q D) k sl xc y sid : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> xfind (xss s) (k, sgen sl, sid) = Some y -> StrOK xc y /\ ksid (xkey y) = sid.
Proof.
  intros I S L X Y. destruct (xfind_in _ _ _ Y) as (Hy & Ky).
  split; [apply (strok_of s k sl xc y I S L X Hy); rewrite Ky; reflexivity|rewrite Ky; reflexivity].
Qed.

Theorem block_order (s : xstate Q D) k s' l raw : XInv lim s -> xrecv lim d0 dec info s k = Some (s', l) -> xblk l = Some raw ->
  exists sl xc f rest y pre blk es, slot_at (fl s) k = Some sl /\ nth_error (xcs s) k = Some xc /\ wq xc = f :: rest /\
    xfind (xss s) (k, sgen sl, xsid f) = Some y /\ got y ++ [f] = pre ++ blk /\ CompBlk (xsid f) es blk /\
    raw = concat (map frag blk) /\ exists post, sent y = got y ++ f :: post.
Proof.
  intros I H B. destruct (recv_shape s k s' l H) as (sl & xc & f & rest & y & st1 & S & L & X & W & Y & C & Hc).
  destruct (strok_at s k sl xc y (xsid f) I S L X Y) as ([Fi _ _ _ Ro _] & Sid).
  assert (Hes : exists es, snd (rnext xc f) = Some (es, raw)).
  { destruct Hc as [(fes & ro' & d' & r' & m' & dl & ml & blk & Ro' & _ & _ & _ & Bl & _)|(raw' & Ro' & Bl & _)].
    - rewrite B in Bl. subst blk. eapply rout_blk; [right; do 7 eexists; reflexivity|exact Ro'].
    - rewrite B in Bl. injection Bl as <-. eapply rout_blk; [left; reflexivity|exact Ro']. }
  destruct Hes as (es & Rn).
  assert (Post : sent y = got y ++ f :: filter (fun g => Nat.eqb (xsid g) (ksid (xkey y))) rest).
  { unfold fifo in Fi. rewrite W in Fi. cbn in Fi. rewrite <- Sid, Nat.eqb_refl in Fi. symmetry. exact Fi. }
  destruct (rnext_complete xc f st1 es raw C Rn) as [(fr & p & K & ->)|(fr & acc & K & R0 & ->)].
  - exists sl, xc, f, rest, y, (got y), [f], es. do 4 (split; [assumption|]). split; [reflexivity|].
    assert (Ff : frag f = fr) by (unfold frag; rewrite K; reflexivity).
    split; [left; exists f, fr, p; auto|]. split; [cbn [map concat]; rewrite Ff, app_nil_r; reflexivity|].
    eexists. exact Post.
  - rewrite <- Sid in R0. destruct (Ro es acc R0) as (pre & ob & G & _ & Ob & Ea).
    exists sl, xc, f, rest, y, pre, (ob ++ [f]), es. do 4 (split; [assumption|]).
    split; [rewrite G, app_assoc; reflexivity|].
    split; [right; exists ob, f, fr; rewrite <- Sid; auto|].
    assert (Ff : frag f = fr) by (unfold frag; rewrite K; reflexivity).
    split; [rewrite Ea, map_app, concat_app; cbn [map concat]; rewrite Ff, app_nil_r; reflexivity|].
    eexists. exact Post.
Qed.

(** ** INV105, INV106 *)

Theorem body_order (s : xstate Q D) k sl xc y : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In y (xss s) -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl ->
  rp y <> RBad -> mbody (racc y) = concat (map dcon (got y)) /\ exists post, sent y = got y ++ post.
Proof.
  intros I S L X Hy A B N. destruct (strok_of s k sl xc y I S L X Hy A B) as [Fi _ _ _ _ Bo].
  split; [exact (Bo N)|]. eexists. symmetry. exact Fi.
Qed.

Lemma concat_len l : length (concat (map dcon l)) = nsum (map clen l).
Proof. induction l as [|f l IH]; cbn; [reflexivity|]. rewrite length_app, IH. reflexivity. Qed.

Lemma nsum_len3 l : nsum (map fclen l) = nsum (map clen l) + nsum (map fpad l).
Proof. induction l as [|f l IH]; cbn; [reflexivity|]. rewrite IH, (len3 f). lia. Qed.

Theorem len_stream (s : xstate Q D) k sl xc y : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In y (xss s) -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl ->
  rp y <> RBad -> nsum (map fclen (got y)) = length (mbody (racc y)) + nsum (map fpad (got y)).
Proof.
  intros I S L X Hy A B N. destruct (body_order s k sl xc y I S L X Hy A B N) as (E & _).
  rewrite E, concat_len. apply nsum_len3.
Qed.

Lemma sumD_wire l : sumDall (map toflow (filter isdata l)) = Z.of_nat (nsum (map fclen l)).
Proof.
  induction l as [|f l IH]; [reflexivity|]. cbn [filter map nsum]. unfold fclen at 1. destruct (isdata f) eqn:Df.
  - cbn [map]. transitivity (flen (toflow f) + sumDall (map toflow (filter isdata l)))%Z; [reflexivity|].
    rewrite IH. unfold toflow. cbn [flen]. lia.
  - rewrite IH. reflexivity.
Qed.

Theorem len_inflight (s : xstate Q D) k sl c xc : XInv lim s -> slot_at (fl s) k = Some sl -> fc_at (fl s) k = Some c ->
  nth_error (xcs s) k = Some xc ->
  sumDall (dq c) = Z.of_nat (nsum (map fclen (wq xc))) /\
  (scw c + Z.of_nat (nsum (map fclen (wq xc))) + sumUC (uq c))%Z = rcw c.
Proof.
  intros I S C X. assert (E : sumDall (dq c) = Z.of_nat (nsum (map fclen (wq xc)))).
  { rewrite (sx_sync _ _ _ _ _ (xi_slot _ _ I k sl xc S X) c C). apply sumD_wire. }
  split; [exact E|]. rewrite <- E. exact (conn_accounting lim (fl s) k c (xi_f _ _ I) C).
Qed.

(** ** INV107 *)

Theorem end_only_cont (s : xstate Q D) k sl xc y pre f post : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In y (xss s) -> kslot (xkey y) = k -> kgen (xkey y) = sgen sl ->
  sent y = pre ++ f :: post -> xes f = true -> forall g, In g post -> exists fr eh, xk g = XCont fr eh.
Proof.
  intros I S L X Hy A B E Ef. destruct (strok_of s k sl xc y I S L X Hy A B) as [_ _ Sp _ _ _].
  rewrite E, sfold_app in Sp. destruct (sfold SP0 pre) as [p0|]; [|discriminate]. cbn in Sp.
  destruct (sauto p0 f) as [p1|] eqn:Af; [|discriminate]. apply (sfold_after_end p1 post (ssp y) Sp).
  destruct p0; destruct f as [sid [fr eh e1 pd|fr eh|d e1 pd]]; cbn in Af, Ef; try discriminate; subst e1;
    injection Af as <-; try destruct eh; auto.
Qed.

Theorem no_send_after_end (s : xstate Q D) k sl xc y g : XInv lim s -> slot_at (fl s) k = Some sl -> slive sl = true ->
  nth_error (xcs s) k = Some xc -> In y (xss s) -> xkey y = (k, sgen sl, xsid g) ->
  (exists f, In f (sent y) /\ xes f = true) -> isdata g = true \/ (exists fr eh es p, xk g = XHead fr eh es p) ->
  xsend lim s k g = None.
Proof.
  intros I S L X Hy Ky Es Kg. destruct (strok_of s k sl xc y I S L X Hy) as [_ _ Sp _ _ _]; [rewrite Ky; reflexivity..|].
  apply (send_after_end lim s k g sl y S); [exact (xfind_nodup _ _ _ (xinv_nodup lim s I) Hy Ky)| |exact Kg].
  destruct (sfold_es_seen SP0 (sent y) (ssp y) Sp Es); auto.
Qed.

(** ** INV108 *)

Theorem deliver_complete (s : xstate Q D) k s' l x m : XInv lim s -> xrecv lim d0 dec info s k = Some (s', l) -> xdel l = Some (x, m) ->
  exists sl xc y, slot_at (fl s') k = Some sl /\ slive sl = true /\ nth_error (xcs s') k = Some xc /\
    xfind (xss s') x = Some y /\ x = (k, sgen sl, ksid x) /\ rp y = RDone /\ racc y = m /\
    got y = sent y /\ ssp y = SPEnd /\
    filter (fun f => Nat.eqb (xsid f) (ksid x)) (wq xc) = [] /\
    (forall es acc, ropen xc <> Some (ksid x, es, acc)) /\
    mbody m = concat (map dcon (sent y)).
Proof.
  intros I H Dl. pose proof (xinv_recv lim d0 dec info s k s' l I H) as I'.
  destruct (recv_deliver lim d0 dec info s k s' l x m H Dl)
    as (sl & xc & f & rest & y & S & L & X & W & -> & Y & Lt & Rp & Xs & Cs).
  destruct (strok_at s k sl xc y (xsid f) I S L X Y) as ([Fi _ Sp _ Ro _] & Sid).
  assert (Post : sent y = got y ++ f :: filter (fun g => Nat.eqb (xsid g) (ksid (xkey y))) rest).
  { unfold fifo in Fi. rewrite W in Fi. cbn in Fi. rewrite <- Sid, Nat.eqb_refl in Fi. symmetry. exact Fi. }
  assert (End : sfold SP0 (got y ++ [f]) = Some SPEnd).
  { rewrite Post in Sp. destruct (sfold_split _ _ _ _ _ Sp) as (p0 & p1 & S0 & A0).
    rewrite sfold_app, S0. cbn [sfold].
    destruct Cs as [(d & p & K & _ & _)|(raw & fs & d' & Rn & _ & _)].
    - rewrite (sauto_K p0 f _ K) in A0 |- *. destruct p0; cbn in A0 |- *; try discriminate. reflexivity.
    - destruct (recv_contig s k sl xc f rest I S L X W) as (st1 & C). rewrite cont_xwire in C.
      destruct (rnext_complete xc f st1 true raw C Rn) as [(fr & p & K & _)|(fr & acc & K & R0 & _)].
      + rewrite (sauto_K p0 f _ K) in A0 |- *. destruct p0; cbn in A0 |- *; try discriminate. reflexivity.
      + rewrite <- Sid in R0. destruct (Ro true acc R0) as (pre & ob & G & P0 & Ob & _).
        rewrite G, sfold_app, P0, (openblk_sfold _ _ _ Ob) in S0. injection S0 as <-.
        rewrite (sauto_K _ f _ K). reflexivity. }
  (* the step's effect on slot k *)
  destruct (recv_shape s k s' l H) as (sl1 & xc1 & f1 & rest1 & y1 & st2 & S1 & _ & X1 & W1 & Y1 & _ & Hc).
  rewrite S in S1. injection S1 as <-. rewrite X in X1. injection X1 as <-. rewrite W in W1. injection W1 as <- <-.
  rewrite Y in Y1. injection Y1 as <-.
  destruct Hc as [(fes & ro' & d' & r' & m' & dl & ml & blk & Ro' & F & Xc' & Xs' & _ & Dl')|(raw & _ & _ & Dl')];
    [|rewrite Dl in Dl'; discriminate].
  pose proof (rout_same lim dec info _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ro' F) as Sm.
  destruct (slot_at (fl s') k) as [sl'|] eqn:S'.
  2: { exfalso. pose proof (sm_slot _ _ _ _ Sm k) as E. rewrite S', S in E. discriminate. }
  destruct (slot_same _ _ _ _ _ _ Sm S') as (sl0 & S0 & G & V). rewrite S in S0. injection S0 as <-.
  set (y'' := mkXS (xkey y) (ssp y) (sent y) (got y ++ [f]) RDone m).
  assert (Ky : xkey y = (k, sgen sl, xsid f)) by (exact (proj2 (xfind_in _ _ _ Y))).
  assert (Hy'' : In y'' (xss s')).
  { rewrite Xs. unfold xset. apply in_map_iff. exists y.
    assert (E : keyeq (xkey y) (k, sgen sl, xsid f) = true) by (rewrite Ky; apply keyeq_refl).
    rewrite E. split; [reflexivity|exact (proj1 (xfind_in _ _ _ Y))]. }
  assert (Y'' : xfind (xss s') (k, sgen sl, xsid f) = Some y'') by (exact (xfind_nodup _ _ _ (xinv_nodup lim s' I') Hy'' Ky)).
  set (xc'' := mkXC rest (sopen xc) ro' d').
  assert (X'' : nth_error (xcs s') k = Some xc'') by (rewrite Xc'; exact (set_nth_eq _ _ _ _ X)).
  assert (L' : slive sl' = true) by (rewrite V; exact L).
  destruct (strok_at s' k sl' xc'' y'' (xsid f) I' S' L' X'') as ([Fi' _ Sp' _ Ro'' Bo'] & _); [rewrite G; exact Y''|].
  unfold fifo in Fi'. unfold y'', xc'' in Fi', Sp', Ro'', Bo'. cbn [xkey sent got ssp rp racc wq ropen] in Fi', Sp', Ro'', Bo'.
  rewrite Ky in Fi', Ro''. cbn [ksid] in Fi', Ro''.
  rewrite <- Fi', sfold_app, End in Sp'. destruct (sfold_end _ _ Sp') as (Fn & Ps).
  rewrite Fn, app_nil_r in Fi'.
  exists sl', xc'', y''. split; [first [exact S' | reflexivity]|]. split; [exact L'|]. split; [exact X''|].
  split; [first [exact Y'' | rewrite G; exact Y'']|]. split; [first [reflexivity | rewrite G; reflexivity]|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact Fi'|]. split; [exact Ps|]. split; [exact Fn|]. split.
  - intros es acc E. destruct (Ro'' es acc E) as (pre & ob & Gt & P0 & Ob & _).
    rewrite Gt, sfold_app, P0, (openblk_sfold _ _ _ Ob) in End. discriminate.
  - cbn. rewrite <- Fi'. exact (Bo' ltac:(discriminate)).
Qed.

(** ** ES220, INV110 *)

Theorem es220 (s0 : xstate Q D) (es : list (xev Q)) s ls : XInit d0 s0 -> xrun lim d0 dec info s0 es = Some (s, ls) ->
  XInv lim s /\
  frun lim (fl s0) (flat_map (fun l => map flev (xflow l)) ls) = Some (fl s, flat_map xflow ls) /\
  (exists tes, trun lim (base (fl s0)) tes = Some (base (fl s), flat_map fbase (flat_map xflow ls))) /\
  (forall k c, fc_at (fl s) k = Some c -> (0 <= rcw c)%Z /\ (scw c + sumDall (dq c) + sumUC (uq c))%Z = rcw c /\
     (rinit c - sinit c)%Z = sumSet (uq c)) /\
  (forall w, In w (wins (fl s)) -> (wsw w <= MAXW)%Z /\ (wrw w <= MAXW)%Z).
Proof.
  intros Hi H. pose proof (xinv_reach lim d0 dec info s0 es s ls Hi H) as I.
  pose proof (xrun_flow lim d0 dec info s0 es s ls H) as F.
  destruct (es210 lim (fl s0) _ (fl s) _ (proj1 Hi) F) as (_ & T & A & W).
  split; [exact I|]. split; [exact F|]. auto.
Qed.

Theorem es220_es200 (s0 : xstate Q D) (es : list (xev Q)) s ls : XInit d0 s0 -> xrun lim d0 dec info s0 es = Some (s, ls) ->
  exists tes, trun lim (base (fl s0)) tes = Some (base (fl s), flat_map fbase (flat_map xflow ls)) /\
  TInv lim (base (fl s)) /\
  (forall l, In l (flat_map fbase (flat_map xflow ls)) -> tlate l = true -> tcore l = []) /\
  GMono (gaways (base (fl s))).
Proof.
  intros Hi H. pose proof (xrun_flow lim d0 dec info s0 es s ls H) as F.
  destruct (es210_es200 lim (fl s0) _ (fl s) _ (proj1 Hi) F) as (tes & T & Ti & Lt & _ & _ & Gm).
  exists tes. auto.
Qed.

End Main.
