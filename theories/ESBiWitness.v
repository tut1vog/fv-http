(** * ES-VI-D3: instances (ES231–ES240, INV121–INV130)

    Runs of [ESBi] on the setup of [ESMsgWitness]: one connection, the
    toy field-block codec [mdec] in both directions (each direction with
    its own decoder state), profile [mprof], windows of 100 bytes.  Stream
    [(0, 1, 1)] carries submission 0.

    - [bw_early] (INV128, requirement 1): the client sends the request
      header section and part of the body; the server verifies the head,
      responds, and the client accepts the response, validated for the
      verified method POST, while the request body is still in transit
      ([qph] = [RBody]).  Then the rest of the body and the trailers
      arrive and the request is delivered, with the same method.  The
      request decoder has decoded two blocks, the response decoder one
      (requirement 2: separate decoder state).
    - [bw_gate] (ES239): before the request header section has been
      received and verified, the server can neither move the core stream
      to the response stage nor send a response frame; nor after a header
      section without [:path].
    - [bw_reopen] (INV129): the connection is dropped and reopened; the
      new stream reuses stream identifier 1 in a new generation.  Its
      request (GET) gets its own method context; the old stream keeps
      POST; the request decoder starts again from its initial state. *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require Downgrade H2Msg H2Resp.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm ESMuxTermWitness
  ESFlow INVFlow ESFrame INVFrame ESFrameMain ESFrameWitness ESMsg ESMsgFrame INVMsg ESMsgMain ESMsgWitness
  ESReq ESBi INVBi ESBiMain.
Import ListNotations.

Definition bW : nat := 100.
Definition b0 : bstate nat nat nat := mkB x0 [qc0 0 bW] [].
Definition brn (es : list (bev nat)) := brun 3 0 mdec minfo_st 0 mdec mprof bW b0 es.

Definition bresps (ls : list (blbl nat)) : list (key * bytes * xmsg) :=
  flat_map (fun l => match bresp l with Some d => [d] | None => [] end) ls.
Definition bqdels (ls : list (blbl nat)) : list (key * bytes) :=
  flat_map (fun l => match bqdel l with Some (x, _, q) => [(x, H2Msg.q_method q)] | None => [] end) ls.
Definition qph_at (s : bstate nat nat nat) (x : key) : option rph := option_map qph (qfind (bqs s) x).
Definition qm_at (s : bstate nat nat nat) (x : key) : option bytes := qmeth_at mprof (bqs s) x.
Definition rph_at (s : bstate nat nat nat) (x : key) : option rph := option_map rp (xfind (xss (bx s)) x).
Definition qdec_st (s : bstate nat nat nat) : option nat := option_map qdst (nth_error (bqc s) 0).
Definition rdec_st (s : bstate nat nat nat) : option nat := option_map rdec (nth_error (xcs (bx s)) 0).

Lemma b0_init : BInit 0 0 bW b0.
Proof. split; [exact x0_init|split; reflexivity]. Qed.

(** ** Requests *)

Definition post : bytes := [Byte.x50; Byte.x4f; Byte.x53; Byte.x54].
Definition https : bytes := [Byte.x68; Byte.x74; Byte.x74; Byte.x70; Byte.x73].
Definition slash : bytes := [Byte.x2f].
Definition reqh (m : bytes) : list field :=
  [(H2Msg.pname H2Msg.PkMethod, m); (H2Msg.pname H2Msg.PkScheme, https); (H2Msg.pname H2Msg.PkPath, slash)].
Definition nopath : list field := [(H2Msg.pname H2Msg.PkMethod, post); (H2Msg.pname H2Msg.PkScheme, https)].

Definition rq_h := mkXF 1 (XHead (ser (reqh post)) true false None).
Definition rq_d1 := mkXF 1 (XData [Byte.x68] false None).
Definition rq_d2 := mkXF 1 (XData [Byte.x69] false (Some Byte.x01)).
Definition rq_t := mkXF 1 (XHead (ser [xa]) true true None).
Definition rq_g := mkXF 1 (XHead (ser (reqh mget)) true true None).
Definition rq_np := mkXF 1 (XHead (ser nopath) true false None).

Definition reqmsg : xmsg := mkXM [] (reqh post) [Byte.x68; Byte.x69] [xa].

Definition xl (e : fev nat piece) : bev nat := BX (XLift e).
Definition bpre : list (bev nat) := [xl (FT (TCore (MSubmit 7 70))); xl (FT (TCore (MOpen 0))); xl (FT (TCore (MStart 0 0)))].
Definition k1 : key := (0, 1, 1).

Definition ev_early : list (bev nat) :=
  bpre ++ [BQSend 0 rq_h; BQRecv 0; BQSend 0 rq_d1; BQRecv 0; xl (FT (TCore (MEnd 0 1)));
           BX (XSend 0 hA); BX (XSend 0 dA); BX (XRecv 0); BX (XRecv 0)].
Definition ev_rest : list (bev nat) := [BQSend 0 rq_d2; BQRecv 0; BQSend 0 rq_t; BQRecv 0].

(** ** INV128: an early response *)
Theorem bw_early : exists s ls s' ls', brn ev_early = Some (s, ls) /\ brn (ev_early ++ ev_rest) = Some (s', ls') /\
  bresps ls = [(k1, post, msg1)] /\ bqdels ls = [] /\ qph_at s k1 = Some RBody /\ qm_at s k1 = Some post /\
  rph_at s k1 = Some RDone /\
  bresps ls' = [(k1, post, msg1)] /\ bqdels ls' = [(k1, post)] /\ qph_at s' k1 = Some RDone /\ option_map qacc (qfind (bqs s') k1) = Some reqmsg /\
  qdec_st s' = Some 2 /\ rdec_st s' = Some 1.
Proof. do 4 eexists. repeat (split; [vm_compute; reflexivity|]). vm_compute. reflexivity. Qed.

(** The same run, through the theorems: the joint invariant holds, the
    response is valid for POST and POST is the unique [RequestMethod]
    of the stream; the request is valid and has the same method. *)
Corollary bw_early_es240 : exists s ls, brn (ev_early ++ ev_rest) = Some (s, ls) /\ BInv 3 mprof bW s /\
  RespValid mprof post msg1 /\ (exists g, RequestMethod mprof s k1 g post) /\
  (forall g m, RequestMethod mprof s k1 g m -> m = post).
Proof.
  destruct bw_early as (s & ls & s' & ls' & R & R' & _ & _ & _ & _ & _ & Br & _).
  exists s', ls'. split; [exact R'|].
  unfold brn in R'. remember (ev_early ++ ev_rest) as es eqn:Ees. clear Ees.
  destruct (es240 3 0 mdec minfo_st 0 mdec mprof bW b0 es s' ls' b0_init R') as (I & _ & Rs & _ & _).
  split; [exact I|].
  assert (Hl : exists l, In l ls' /\ bresp l = Some (k1, post, msg1)).
  { assert (Hin : In (k1, post, msg1) (flat_map (fun l => match bresp l with Some d => [d] | None => [] end) ls'))
      by (unfold bresps in Br; rewrite Br; left; reflexivity).
    apply in_flat_map in Hin. destruct Hin as (l & Hl & Hd). exists l. split; [exact Hl|].
    destruct (bresp l) as [d|]; [destruct Hd as [Hd|Hd]; [rewrite Hd; reflexivity|destruct Hd]|destruct Hd]. }
  destruct Hl as (l & Hl & B). destruct (Rs l k1 post msg1 Hl B) as (V & (g & Rm) & U & _).
  split; [exact V|]. split; [exists g; exact Rm|]. intros g' m Rm'. exact (proj2 (U _ _ _ _ Rm' Rm)).
Qed.

(** ** ES239: no response before the method is verified *)
Theorem bw_gate :
  brn (bpre ++ [xl (FT (TCore (MEnd 0 1)))]) = None /\
  brn (bpre ++ [BQSend 0 rq_h; xl (FT (TCore (MEnd 0 1)))]) = None /\
  brn (bpre ++ [BQSend 0 rq_np; BQRecv 0; xl (FT (TCore (MEnd 0 1)))]) = None /\
  (exists s ls, brn (bpre ++ [BQSend 0 rq_np; BQRecv 0]) = Some (s, ls) /\ qph_at s k1 = Some RBody /\ qm_at s k1 = None) /\
  (exists s ls, brn (bpre ++ [BQSend 0 rq_h; BQRecv 0; xl (FT (TCore (MEnd 0 1)))]) = Some (s, ls)).
Proof. repeat split; [vm_compute; reflexivity..|do 2 eexists; repeat split; vm_compute; reflexivity|do 2 eexists; vm_compute; reflexivity]. Qed.

(** ** INV129: drop, reopen, same stream identifier, new context *)
Definition ev_reopen : list (bev nat) :=
  ev_early ++ ev_rest ++ [xl (FT (TDrop 0)); xl (FT (TCore (MSubmit 8 80))); xl (FT (TCore (MOpen 0)));
                          xl (FT (TCore (MStart 1 0))); BQSend 0 rq_g; BQRecv 0].
Definition k2 : key := (0, 2, 1).

Theorem bw_reopen : exists s ls, brn ev_reopen = Some (s, ls) /\
  qm_at s k1 = Some post /\ qm_at s k2 = Some mget /\ bqdels ls = [(k1, post); (k2, mget)] /\ qdec_st s = Some 1 /\
  option_map qsub (qfind (bqs s) k1) = Some 0 /\ option_map qsub (qfind (bqs s) k2) = Some 1.
Proof. do 2 eexists. repeat (split; [vm_compute; reflexivity|]). vm_compute. reflexivity. Qed.
