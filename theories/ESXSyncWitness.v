(** * ES329 (file ESXSyncWitness): a stateful field-block codec, in sync

    Model witnesses only.

    - The codec: each end keeps the last field block (a one-entry
      dynamic table); [x02] means "the same block as the last one", [x03]
      a literal block.  [hsy_init], [hsy_step]: ES321's contract;
      [hdec_stateful]: the same bytes decode to different blocks in
      different states, and to nothing in the initial state.
    - [hw_frames] (ES240's frames): on one connection, stream 3's 200 is
      sent as a literal block and stream 1's identical header block as a
      reference, interleaved with the DATA frames; while both are in
      flight the encoder holds the block and the decoder holds nothing,
      and the replay of the queue ends in the encoder's state; both are
      delivered.  The connection is dropped and reopened; framed from
      the new generation's initial encoder state, the answer on (0, 2, 1)
      is delivered; framed from the old generation's state (what the
      encoder keyed by slot only would do), it is a reference the fresh
      decoder rejects, and the connection is reset.
    - [hyr_sync]: the joint run of [ESXRespWitness] with this codec:
      INV220 holds by [es330_main], and the delivery of the GET's 200 on
      stream 3 satisfies ES330. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RSer Ambiguity ReqFwd FwdSer CompSpec CompStream CompRefine CompTrace CompInst SDMsg
  ESRetry ESPool ESRes INVCore INVOblig ESUnify ESResp ESGen ESBytes ESBytesRFC ESTerm ESLife ESTermRFC ESJoint.
From FvHttp Require H2Frame H2Msg.
From FvHttp Require Import INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm ESMuxTermWitness ESFlow INVFlow ESFrame INVFrame ESFrameMain ESFrameWitness
  ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness ESReq ESBi INVBi ESBiMain ESBiWitness.
From FvHttp Require Import Downgrade H2Trans DowngradeAgree ESXJoint INVX ESXMain ESXHttp Pair ChainTrace ESXWitness ESXRoute
  ESRespConv ESXResp ESXRouteWitness ESXRespWitness ESXSync.
Import ListNotations.

(** ** The codec: a one-entry dynamic table *)

(** Strings and field lists, escaped: total and uniquely decodable. *)
Definition esc (s : bytes) : bytes := flat_map (fun b => [Byte.x01; b]) s ++ [Byte.x00].

Fixpoint pstr (l : bytes) : option (bytes * bytes) :=
  match l with
  | Byte.x00 :: r => Some ([], r)
  | Byte.x01 :: b :: r => match pstr r with Some (s, r') => Some (b :: s, r') | None => None end
  | _ => None
  end.

Lemma pstr_esc s r : pstr (esc s ++ r) = Some (s, r).
Proof.
  induction s as [|b s IH]; [reflexivity|]. change (esc (b :: s) ++ r) with (Byte.x01 :: b :: (esc s ++ r)).
  cbn [pstr]. rewrite IH. reflexivity.
Qed.

Definition sfs (fs : list field) : bytes := flat_map (fun f => Byte.x01 :: esc (fst f) ++ esc (snd f)) fs ++ [Byte.x00].

Fixpoint pfs (fu : nat) (l : bytes) : option (list field * bytes) :=
  match fu with
  | 0 => None
  | S fu' =>
      match l with
      | Byte.x00 :: r => Some ([], r)
      | Byte.x01 :: r =>
          match pstr r with
          | Some (n, r1) => match pstr r1 with
                            | Some (v, r2) => match pfs fu' r2 with Some (fs, r3) => Some ((n, v) :: fs, r3) | None => None end
                            | None => None end
          | None => None
          end
      | _ => None
      end
  end.

Lemma sfs_cons n v (fs : list field) r : sfs (((n, v) : field) :: fs) ++ r = Byte.x01 :: (esc n ++ (esc v ++ (sfs fs ++ r))).
Proof. unfold sfs. cbn [flat_map fst snd]. rewrite <- !app_assoc. cbn [app]. rewrite <- !app_assoc. reflexivity. Qed.

Lemma pfs_sfs fs r fu : length fs < fu -> pfs fu (sfs fs ++ r) = Some (fs, r).
Proof.
  revert fu. induction fs as [|(n, v) fs IH]; intros [|fu] Hl; cbn [length] in Hl; try lia; [reflexivity|].
  rewrite sfs_cons. cbn [pfs]. rewrite pstr_esc, pstr_esc, IH by lia. reflexivity.
Qed.

Lemma sfs_len fs : length fs < S (length (sfs fs)).
Proof.
  induction fs as [|(n, v) fs IH]; [cbn; lia|]. pose proof (sfs_cons n v fs []) as E. rewrite !app_nil_r in E.
  assert (L : length (sfs (((n, v) : field) :: fs)) = length (Byte.x01 :: (esc n ++ (esc v ++ sfs fs)))) by (f_equal; exact E).
  rewrite L. cbn [length]. rewrite !length_app. lia.
Qed.

Fixpoint beqb (a b : bytes) : bool :=
  match a, b with
  | [], [] => true
  | x :: a', y :: b' => Byte.eqb x y && beqb a' b'
  | _, _ => false
  end.

Fixpoint fseqb (a b : list field) : bool :=
  match a, b with
  | [], [] => true
  | (n, v) :: a', (n', v') :: b' => beqb n n' && beqb v v' && fseqb a' b'
  | _, _ => false
  end.

Lemma beqb_eq a b : beqb a b = true -> a = b.
Proof.
  revert b. induction a as [|x a IH]; intros [|y b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as (H1 & H2). rewrite (Byte.byte_dec_bl x y H1), (IH b H2). reflexivity.
Qed.

Lemma fseqb_eq a b : fseqb a b = true -> a = b.
Proof.
  revert b. induction a as [|(n, v) a IH]; intros [|(n', v') b] H; cbn in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as (H & H3). apply andb_true_iff in H as (H1 & H2).
  rewrite (beqb_eq _ _ H1), (beqb_eq _ _ H2), (IH b H3). reflexivity.
Qed.

(** The state of either end: the last field block, if any.  [x02]: "the
    same block as the last one"; [x03]: a literal block. *)
Definition hst : Type := option (list field).

Definition henc (e : hst) (fs : list field) : hst * bytes :=
  match e with
  | Some fs' => if fseqb fs' fs then (e, [Byte.x02]) else (Some fs, Byte.x03 :: sfs fs)
  | None => (Some fs, Byte.x03 :: sfs fs)
  end.

Definition hdec (d : hst) (raw : bytes) : option (hst * list field) :=
  match raw with
  | [Byte.x02] => match d with Some fs => Some (d, fs) | None => None end
  | Byte.x03 :: lit => match pfs (S (length lit)) lit with Some (fs, []) => Some (Some fs, fs) | _ => None end
  | _ => None
  end.

(** The correspondence: the decoder holds the encoder's last block. *)
Definition hsy (e : hst) (d : hst) : Prop := e = d.

Theorem hsy_init : hsy None None.
Proof. reflexivity. Qed.

Lemma hdec_lit d fs : hdec d (Byte.x03 :: sfs fs) = Some (Some fs, fs).
Proof.
  unfold hdec. pose proof (pfs_sfs fs [] _ (sfs_len fs)) as P. rewrite app_nil_r in P. rewrite P. reflexivity.
Qed.

(** ES321 on this codec: the contract of [ESXSync]. *)
Theorem hsy_step e d fs : hsy e d -> exists d', hdec d (snd (henc e fs)) = Some (d', fs) /\ hsy (fst (henc e fs)) d'.
Proof.
  unfold hsy. intros <-. destruct e as [fs'|].
  - cbn [henc]. destruct (fseqb fs' fs) eqn:B; cbn [fst snd]; [apply fseqb_eq in B; subst fs'|].
    + exists (Some fs). split; reflexivity.
    + exists (Some fs). split; [apply hdec_lit|reflexivity].
  - exists (Some fs). split; [apply hdec_lit|reflexivity].
Qed.

(** The same bytes mean different blocks in different states, and the
    reference means nothing to a fresh decoder. *)
Theorem hdec_stateful fs1 fs2 : fs1 <> fs2 ->
  hdec (Some fs1) [Byte.x02] = Some (Some fs1, fs1) /\ hdec (Some fs2) [Byte.x02] = Some (Some fs2, fs2) /\
  hdec None [Byte.x02] = None.
Proof. intros _. repeat split. Qed.

(** ** ES329 on ES240's frames: two streams, one decoder, a reopen *)

Definition hx0 : xstate nat hst := mkXst (mkFS t0 [fresh] []) [xc0 None] [].
Definition hb0 : bstate nat hst nat := mkB hx0 [qc0 0 bW] [].
Definition hbrn (es : list (bev nat)) := brun 3 None hdec minfo_st 0 mdec mprof bW hb0 es.

Lemma hb0_init : BInit None 0 bW hb0.
Proof. split; [split; [split; [exact t0_init|split; reflexivity]|split; reflexivity]|split; reflexivity]. Qed.

Definition dfl : xframe := mkXF 0 (XData [] false None).
Definition C3 := canon henc 3 None m200.
Definition C1 := canon henc 1 (fst C3) m200.
Definition snd0 (f : xframe) : bev nat := BX (XSend 0 f).
Definition ev_ends : list (bev nat) := [xl (FT (TCore (MEnd 0 3))); xl (FT (TCore (MEnd 0 1)))].
(** stream 3's HEADERS, stream 1's HEADERS (a reference), stream 1's DATA, stream 3's DATA *)
Definition ev_sent : list (bev nat) :=
  evx ++ ev_ends ++ [snd0 (nth 0 (snd C3) dfl); snd0 (nth 0 (snd C1) dfl); snd0 (nth 1 (snd C1) dfl); snd0 (nth 1 (snd C3) dfl)].
Definition ev_two : list (bev nat) := ev_sent ++ repeat (BX (XRecv 0)) 4.

Definition rdec0 (s : bstate nat hst nat) : option (hst * option hst) :=
  option_map (fun c => (rdec c, option_map fst (rpc hdec (rdec c) (wq c)))) (nth_error (xcs (bx s)) 0).

Definition h200 : list field := [(status_name, b200)].
Definition k2 : key := (0, 2, 1).

(** Reopen: the connection is dropped and opened again; stream 1 of
    generation 2 answers a GET.  [C2]: framed from the initial encoder
    state of the new generation; [C2s]: from the stale state of the old
    generation, a reference the new decoder cannot resolve. *)
Definition ev_reopen : list (bev nat) :=
  [xl (FT (TDrop 0)); xl (FT (TCore (MSubmit 9 90))); xl (FT (TCore (MOpen 0))); xl (FT (TCore (MStart 2 0)));
   BQSend 0 rq_g; BQRecv 0; xl (FT (TCore (MEnd 0 1)))].
Definition C2 := canon henc 1 None m200.
Definition C2s := canon henc 1 (fst C1) m200.
Definition ev_new (C : hst * list xframe) : list (bev nat) := ev_two ++ ev_reopen ++ map snd0 (snd C) ++ repeat (BX (XRecv 0)) 2.

Definition ev_stale : list (bev nat) := ev_two ++ ev_reopen ++ map snd0 (snd C2s) ++ [BX (XRecv 0)].
Local Abbreviation kof := (fun d : key * bytes * xmsg => let '(x, _, _) := d in x).

(** ES329 (frames): stream 1's header block is sent as a reference to
    stream 3's, resolved through the decoder state the two streams
    share; while both blocks are in flight the encoder holds [h200] and
    the decoder holds nothing, and replaying the queue ends in [h200];
    both answers are delivered.  After the reopen, the block framed from
    the new generation's initial encoder state is delivered on
    [(0, 2, 1)]; the one framed from the stale state is a reference the
    fresh decoder rejects: nothing is delivered and the connection is
    reset. *)
Theorem hw_frames :
  (map xk (snd C3) = [XHead (Byte.x03 :: sfs h200) true false None; XData (bytes_of_nats [104; 105]) true None] /\
  map xk (snd C1) = [XHead [Byte.x02] true false None; XData (bytes_of_nats [104; 105]) true None] /\
  fst C1 = Some h200 /\
  option_map (fun x => rdec0 (fst x)) (hbrn ev_sent) = Some (Some (None, Some (Some h200))) /\
  option_map (fun x => bresps (snd x)) (hbrn ev_two) = Some [(k1, post, m200); (k3, mget, m200)] /\
  option_map (fun x => bresps (snd x)) (hbrn (ev_new C2)) = Some [(k1, post, m200); (k3, mget, m200); (k2, mget, m200)] /\
  map xk (snd C2s) = [XHead [Byte.x02] true false None; XData (bytes_of_nats [104; 105]) true None] /\
  option_map (fun x => (map kof (bresps (snd x)), rdec0 (fst x))) (hbrn ev_stale) = Some ([k1; k3], Some (None, Some None))).
Proof.
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. vm_compute; reflexivity.
Qed.

(** ** ES329 in the whole model: the codec of the joint run is stateful *)
Local Abbreviation Q3 := (bytes * bytes * bytes)%type.
Local Abbreviation HB := (ESBytes.bstate byte qwrite Q3 request response byte bytes).
Local Abbreviation HE := (ESBytes.bev qwrite request response).
Local Abbreviation BSt := (BStep byte qwrite Q3 request qw_bytes qw_ok (spec_view_mr strict) fw response rfin byte bytes
                             ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt)).
Local Abbreviation YRw := (YR 3 None hdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                            response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None).
Local Abbreviation DOK := (DelivOK mprof byte qwrite Q3 response byte bytes (fun r => r) hst henc).
Local Abbreviation YSw := (@YRS nat hst nat byte qwrite Q3 response byte bytes hst).
Local Abbreviation brw := (brun 3 None hdec minfo_st 0 mdec mprof bW).
Local Abbreviation stw := (bstep 3 None hdec minfo_st 0 mdec mprof bW).
Local Abbreviation vdlx := (fun J : @ESXJoint.xst nat hst nat byte qwrite Q3 response byte bytes =>
  v_dl _ _ _ _ _ (f_v _ _ _ _ _ (b_f _ _ _ _ _ _ _ (ESXJoint.xh1 _ _ _ _ _ _ J)))).

Lemma hbrun_app (s : bstate nat hst nat) e1 e2 : brw s (e1 ++ e2) =
  match brw s e1 with
  | Some (s1, l1) => match brw s1 e2 with Some (s2, l2) => Some (s2, l1 ++ l2) | None => None end
  | None => None end.
Proof.
  revert s. induction e1 as [|e e1 IH]; intros s; cbn -[bstep].
  - destruct (brw s e2) as [(?, ?)|]; reflexivity.
  - destruct (stw s e) as [(s1, l)|]; [|reflexivity]. rewrite IH.
    destruct (brw s1 e1) as [(s2, l2)|]; [|reflexivity]. destruct (brw s2 e2) as [(?, ?)|]; reflexivity.
Qed.

(** The 200 of [ESXRouteWitness], converted for the GET: [:status] and the body. *)
Definition G200 : list xframe := snd C3.
Definition hsF : list (bev nat) := map (fun f => BX (XSend 0 f)) G200.

Lemma hcvx_200 : cv_final mprof mget r200 = Some m200 /\
  pframes mprof hst henc 3 None (H2Msg.q_method qg) true r200 = Some (fst C3, G200).
Proof. split; vm_compute; reflexivity. Qed.

Lemma hevx3_info : option_map (fun x => (ESXJoint.dels (snd x), elig (fst x) k3, gen_ok (fst x) k3)) (hbrn evx3) =
  Some ([(k3, qg); (k1, qp)], true, true) /\ forallb (fun e => negb (is_send2 e)) evx3 = true.
Proof. split; vm_compute; reflexivity. Qed.

Lemma hsend_info : option_map (fun x => elig (fst x) k1) (hbrn (evx3 ++ hsF)) = Some false /\
  option_map (fun x => option_map (fun y => bresp (snd y)) (stw (fst x) (BX (XRecv 0)))) (hbrn ((evx3 ++ hsF) ++ rcv2))
    = Some (Some (Some (k3, mget, m200))) /\ forallb (fun e => negb (is_send2 e)) rcv2 = true.
Proof. repeat split; vm_compute; reflexivity. Qed.

Local Abbreviation M2 := [(k3, qg); (k1, qp)].
Local Abbreviation XSw := (ESXJoint.XS byte qwrite Q3 response byte bytes).

(** The HTTP/1.1 side of [ESXRouteWitness]: both back ends answer 200,
    read back slot 1 first. *)
Lemma hyr_h1 (s3 : bstate nat hst nat) : YRw (YSw (XSw s3 bstart M2) [] (fun _ _ => None) []) ->
  exists b, YRw (YSw (XSw s3 b M2) [] (fun _ _ => None) []) /\
    map (fun d => (d_cl _ d, d_fin _ d, d_rsp _ d)) (vdlx (XSw s3 b M2)) = [(0, true, r200); (1, true, r200)].
Proof.
  intros H1.
  assert (H : Reach HB HE (fun b1 => b1 = bstart) (fun b1 e b2 => BSt b1 e b2 /\ NoSub qwrite response e) bstart)
    by (apply RInit; reflexivity).
  unfold bstart in H, H1. cbn in H.
  fnx H ltac:(openk 0).
  fnx H ltac:(openk 1).
  fnx H ltac:(dispk 0 1).
  fnx H ltac:(dispk 1 0).
  fnx H ltac:(ureq ltac:(eapply UBack with (k := 0) (e := EDeliver _ (length (qw_bytes (fw (tq qp))))); solve [qsolve])).
  fnx H ltac:(commitk 0 (qw_view (fw (tq qp)))).
  fnx H ltac:(ureq ltac:(eapply UBack with (k := 1) (e := EDeliver _ (length (qw_bytes (fw (tq qg))))); solve [qsolve])).
  fnx H ltac:(commitk 1 (qw_view (fw (tq qg)))).
  fnx H ltac:(genk 1 1 r200 ok_g).
  fnx H ltac:(genk 0 0 r200 ok_p).
  fnx H ltac:(eapply BSFlush with (k := 1) (n := 1000)).
  fnx H ltac:(eapply BSFlush with (k := 0) (n := 1000)).
  fnx H ltac:(readk 1).
  fnx H ltac:(readk 0).
  eexists. split; [exact (y_lift1 3 None hdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None
                _ _ _ _ _ _ _ H1 H)|].
  vm_compute; reflexivity.
  all: intros g' r' Hg Hn; destruct g'; [cbn in Hn; discriminate Hn|lia].
Qed.

(** ES318 steps: the GET's 200 converted and sent on stream 3; the POST's
    dropped (stream 1 reset). *)
Lemma hyr_fwd (s3 s4 : bstate nat hst nat) l4 b : YRw (YSw (XSw s3 b M2) [] (fun _ _ => None) []) ->
  map (fun d => (d_cl _ d, d_fin _ d, d_rsp _ d)) (vdlx (XSw s3 b M2)) = [(0, true, r200); (1, true, r200)] ->
  elig s3 k3 = true -> gen_ok s3 k3 = true -> brw s3 hsF = Some (s4, l4) -> elig s4 k1 = false ->
  YRw (YSw (XSw s4 b M2) [(k3, Some G200); (k1, None)] (updf hst (fun _ _ => None) 0 1 (fst C3)) (map (fun f => (k3, f)) G200)).
Proof.
  intros H2 Vd E3 G3 R4 E1.
  destruct (vdlx (XSw s3 b M2)) as [|d1 [|d2 [|? ?]]] eqn:Vl; try discriminate Vd.
  cbn in Vd. injection Vd as V1 V1f V1r V2 V2f V2r.
  assert (H3 : YRw (YSw (XSw s4 b M2) ([] ++ [(k3, Some G200)])
                     (updf hst (fun _ _ => None) 0 1 (fst C3)) ([] ++ map (fun f => (k3, f)) G200))).
  { eapply RNext; [exact H2|]. eapply YSSend with (d := d1) (q := qg) (s' := s4) (ls := l4).
    - cbn [length]. transitivity (nth_error [d1; d2] 0); [f_equal; exact Vl|reflexivity].
    - rewrite V1. reflexivity.
    - exact E3.
    - exact G3.
    - rewrite V1f, V1r. exact (proj2 hcvx_200).
    - cbn [ESXJoint.xh2]. unfold sends. change (kslot k3) with 0. fold hsF. exact R4. }
  cbn [app] in H3.
  change [(k3, Some G200); (k1, None)] with ([(k3, Some G200)] ++ [(k1, @None (list xframe))]).
  eapply RNext; [exact H3|]. eapply YSDrop with (d := d2).
  - cbn [length]. transitivity (nth_error [d1; d2] 1); [f_equal; exact Vl|reflexivity].
  - unfold route. cbn [ESXJoint.xmap]. rewrite V2. reflexivity.
  - exact E1.
Qed.

Lemma hbrn_eq es : hbrn es = brw hb0 es. Proof. reflexivity. Qed.

Lemma hyr_states : exists s3 l3 s4 l4 s5 l5 s6 l6, brw hb0 evx3 = Some (s3, l3) /\ ESXJoint.dels l3 = M2 /\
  elig s3 k3 = true /\ gen_ok s3 k3 = true /\ brw s3 hsF = Some (s4, l4) /\ elig s4 k1 = false /\
  brw s4 rcv2 = Some (s5, l5) /\ stw s5 (BX (XRecv 0)) = Some (s6, l6) /\ bresp l6 = Some (k3, mget, m200).
Proof.
  destruct hevx3_info as (Ei & _). destruct hsend_info as (Si & Di & _).
  rewrite hbrn_eq in Ei, Si, Di. rewrite (hbrun_app _ evx3 hsF) in Si. rewrite (hbrun_app _ (evx3 ++ hsF) rcv2), (hbrun_app _ evx3 hsF) in Di.
  destruct (brw hb0 evx3) as [(s3, l3)|] eqn:R3; [|discriminate Ei]. cbn [option_map fst snd] in Ei. injection Ei as Ed E3 G3.
  destruct (brw s3 hsF) as [(s4, l4)|] eqn:R4; [|discriminate Si]. cbn [option_map fst] in Si. injection Si as E1.
  destruct (brw s4 rcv2) as [(s5, l5)|] eqn:R5; [|discriminate Di]. cbn [option_map fst] in Di.
  destruct (stw s5 (BX (XRecv 0))) as [(s6, l6)|] eqn:R6; [|discriminate Di]. cbn [option_map snd] in Di. injection Di as Br.
  exists s3, l3, s4, l4, s5, l5, s6, l6. exact (conj eq_refl (conj Ed (conj E3 (conj G3 (conj R4 (conj E1 (conj R5 (conj R6 Br)))))))).
Qed.

Theorem hyr_run : exists Y, YRw Y /\ map fst (yrt _ _ _ _ _ _ _ Y) = [k3; k1] /\
  map snd (yrt _ _ _ _ _ _ _ Y) = [Some G200; None] /\
  exists e2 s' (l : blbl nat), stw (ESXJoint.xh2 _ _ _ _ _ _ (yj _ _ _ _ _ _ _ Y)) e2 = Some (s', l) /\ bresp l = Some (k3, mget, m200).
Proof.
  destruct hyr_states as (s3 & l3 & s4 & l4 & s5 & l5 & s6 & l6 & R3 & Ed & E3 & G3 & R4 & E1 & R5 & R6 & Br).
  assert (H0 : YRw (YSw (XSw hb0 (binit byte qwrite Q3 request 2 response byte bytes) []) [] (fun _ _ => None) [])).
  { apply RInit. split; [split; [exact hb0_init|split; reflexivity]|split; [reflexivity|split; reflexivity]]. }
  pose proof (y_lift2 3 None hdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None
                _ _ _ _ _ _ evx3 s3 l3 H0 R3 (proj2 hevx3_info)) as H1.
  rewrite Ed in H1. cbn [app length] in H1. fold bstart in H1.
  destruct (hyr_h1 s3 H1) as (b & H2 & Vd).
  pose proof (hyr_fwd s3 s4 l4 b H2 Vd E3 G3 R4 E1) as H4.
  pose proof (y_lift2 3 None hdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
                response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None
                _ _ _ _ _ _ rcv2 s5 l5 H4 R5 (proj2 (proj2 hsend_info))) as H5.
  eexists. split; [exact H5|]. split; [reflexivity|]. split; [reflexivity|].
  exists (BX (XRecv 0)), s6, l6. split; [exact R6|exact Br].
Qed.

(** ES329, ES330 on the joint run: the codec contract holds for the
    stateful codec ([hsy_init], [hsy_step]), so INV220 holds at every
    reachable state; the client's delivery of the GET's 200 on stream 3
    is the conversion of the forwarded answer, owned by the GET. *)
Theorem hyr_sync : exists Y, YRw Y /\ map fst (yrt _ _ _ _ _ _ _ Y) = [k3; k1] /\ map snd (yrt _ _ _ _ _ _ _ Y) = [Some G200; None] /\
  @Concl330 nat hst nat 3 None hdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
    response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None hsy Y /\
  @Deliv330 nat hst nat mprof byte qwrite Q3 response byte bytes (fun r => r) hst Y k3 mget m200.
Proof.
  destruct hyr_run as (Y & Hy & Ef & Es & e2 & s' & l & S2 & Br).
  pose proof (es330_main 3 None hdec minfo_st 0 mdec mprof bW t_base byte qwrite Q3 qw_bytes qw_ok (spec_view_mr strict) fw 2
    response rfin byte bytes ser_rfc rwok rcls rd_rfc ht_qctx (lctxx hv true prt) (fun r => r) hst henc None hsy
    hsy_init hsy_step (fun _ => eq_refl) Y Hy) as C.
  exists Y. split; [exact Hy|]. split; [exact Ef|]. split; [exact Es|]. split; [exact C|].
  exact (proj2 (proj2 C) e2 s' l k3 mget m200 S2 Br).
Qed.
