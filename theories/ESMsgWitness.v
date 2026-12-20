(** * ES-VI-D2: instances (ES221, ES222–ES230, INV116, INV118, INV119)

    Runs of [ESFrame] with the same setup as [ESFrameWitness] ([pre]
    opens one connection and two streams), but a decoder that produces
    real field lists: [mdec] reads a block as a sequence of
    (length, name, length, value) records, so the blocks below carry
    [:status], [content-length] and ordinary fields.  [minfo_st] is the
    status-based interim classifier [ESMsgFrame.info_st].  Requests are
    GET ([mget]).

    - [mw_refr] (INV118): one response, framed twice.  Framing A is one
      HEADERS frame and one DATA frame.  Framing B splits the field block
      into a padded HEADERS frame and a CONTINUATION, and the body into a
      padded DATA frame and a second DATA frame.  Both runs deliver the
      same message, both pass the semantic check, and the decoder ends
      in the same state; the connection windows differ by the padding.
    - [mw_complete_invalid] (ES228, INV119): two structurally complete
      messages that the frame layer delivers ([xdel]) and the semantic
      check refuses ([vdel]): one without [:status], one whose
      Content-Length disagrees with its body.
    - [mw_messages] (ES223–ES226): the method context (HEAD may announce
      a length it does not send; GET may not), interim responses (103
      before 200 is valid, 101 is not, a 1xx final is not), and the
      [:status] rules (repeated, after a regular field, missing). *)

From Stdlib Require Import List Bool Arith Lia ZArith.
From FvHttp Require Import Bytes.
From FvHttp Require Downgrade H2Msg H2Resp.
From FvHttp Require Import INVCore INVJoint ESMux INVMux ESMuxWitness ESMuxTerm INVMuxTerm ESMuxTermWitness
  ESFlow INVFlow ESFrame INVFrame ESFrameMain ESFrameWitness ESMsg ESMsgFrame INVMsg ESMsgMain.
Import ListNotations.

(** ** A toy field-block codec *)

Definition bl (n : nat) : byte := match Byte.of_nat n with Some b => b | None => Byte.x00 end.

Fixpoint ser (fs : list field) : bytes :=
  match fs with
  | [] => []
  | (n, v) :: fs' => bl (length n) :: n ++ bl (length v) :: v ++ ser fs'
  end.

Fixpoint takeN (n : nat) (l : bytes) : option (bytes * bytes) :=
  match n, l with
  | 0, _ => Some ([], l)
  | S n', b :: l' => match takeN n' l' with Some (a, r) => Some (b :: a, r) | None => None end
  | S _, [] => None
  end.

Fixpoint parse (fuel : nat) (l : bytes) : option (list field) :=
  match l with
  | [] => Some []
  | b :: l' =>
      match fuel with
      | 0 => None
      | S fu =>
          match takeN (Byte.to_nat b) l' with
          | Some (n, c :: r2) =>
              match takeN (Byte.to_nat c) r2 with
              | Some (v, r3) => option_map (cons (n, v)) (parse fu r3)
              | None => None
              end
          | _ => None
          end
      end
  end.

Definition mdec (d : nat) (raw : bytes) : option (nat * list field) :=
  match parse (length raw) raw with Some fs => Some (S d, fs) | None => None end.

Definition minfo_st := info_st.

Definition mrun (es : list (xev nat)) := xrun 3 0 mdec minfo_st x0 es.

Definition mprof : H2Msg.mprofile := H2Msg.mkMProfile Downgrade.VFull Downgrade.VFull Downgrade.PlSyntax false.
Definition mget : bytes := [Byte.x47; Byte.x45; Byte.x54].
Definition mgetk (_ : key) : bytes := mget.

Definition vdels (ls : list (xlbl nat)) : list (key * xmsg) :=
  flat_map (fun l => match vdel mprof mgetk l with Some d => [d] | None => [] end) ls.
Definition xdels (ls : list (xlbl nat)) : list (key * xmsg) :=
  flat_map (fun l => match xdel l with Some d => [d] | None => [] end) ls.
Definition decst (s : xstate nat nat) : option nat := option_map rdec (nth_error (xcs s) 0).

(** ** Fields *)

Definition st (c : bytes) : field := (H2Resp.status_name, c).
Definition s200 : bytes := [Byte.x32; Byte.x30; Byte.x30].
Definition s103 : bytes := [Byte.x31; Byte.x30; Byte.x33].
Definition s101 : bytes := [Byte.x31; Byte.x30; Byte.x31].
Definition s100 : bytes := [Byte.x31; Byte.x30; Byte.x30].
Definition cl (v : bytes) : field := (H2Msg.cl_name, v).
Definition xa : field := ([Byte.x78; Byte.x2d; Byte.x61], [Byte.x31]).          (** x-a: 1 *)
Definition hi : bytes := [Byte.x68; Byte.x69].

Definition head1 : list field := [st s200; cl [Byte.x32]; xa].
Definition raw1 : bytes := ser head1.
Definition msg1 : xmsg := mkXM [] head1 hi [].

(** ** INV118: two framings, one message *)

Definition hA := mkXF 1 (XHead raw1 true false None).
Definition dA := mkXF 1 (XData hi true None).
Definition hB := mkXF 1 (XHead (firstn 5 raw1) false false (Some Byte.x02)).
Definition cB := mkXF 1 (XCont (skipn 5 raw1) true).
Definition dB1 := mkXF 1 (XData [Byte.x68] false (Some Byte.x03)).
Definition dB2 := mkXF 1 (XData [Byte.x69] true None).

Definition ev_A : list (xev nat) := pre ++ map (XSend 0) [hA; dA] ++ repeat (XRecv 0) 2.
Definition ev_B : list (xev nat) := pre ++ map (XSend 0) [hB; cB; dB1; dB2] ++ repeat (XRecv 0) 4.

Theorem mw_refr : exists sA lsA sB lsB, mrun ev_A = Some (sA, lsA) /\ mrun ev_B = Some (sB, lsB) /\
  xdels lsA = [((0, 1, 1), msg1)] /\ xdels lsB = [((0, 1, 1), msg1)] /\
  vdels lsA = [((0, 1, 1), msg1)] /\ vdels lsB = [((0, 1, 1), msg1)] /\
  decst sA = Some 1 /\ decst sB = Some 1 /\
  cv sA 0 = Some (65533%Z, 65533%Z) /\ cv sB 0 = Some (65529%Z, 65529%Z) /\
  Refr [hA; dA] [hB; cB; dB1; dB2].
Proof.
  do 4 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  (* split the field block, then the body, then repad the HEADERS frame *)
  apply RTrans with [hB; cB; dA].
  - apply RTrans with [mkXF 1 (XHead (firstn 5 raw1) false false None); cB; dA].
    + assert (E : raw1 = firstn 5 raw1 ++ skipn 5 raw1) by (symmetry; apply firstn_skipn).
      pose proof (RCtx [] [mkXF 1 (XHead (firstn 5 raw1 ++ skipn 5 raw1) true false None)]
                    [mkXF 1 (XHead (firstn 5 raw1) false false None); mkXF 1 (XCont (skipn 5 raw1) true)] [dA]
                    (RfHead 1 (firstn 5 raw1) (skipn 5 raw1) true false None None)) as R.
      cbn [app] in R. rewrite <- E in R. exact R.
    + exact (RCtx [] [mkXF 1 (XHead (firstn 5 raw1) false false None)] [hB] [cB; dA]
               (RfPadH 1 (firstn 5 raw1) false false None (Some Byte.x02))).
  - exact (RCtx [hB; cB] [dA] [dB1; dB2] [] (RfData 1 [Byte.x68] [Byte.x69] true None (Some Byte.x03) None)).
Qed.

(** ** ES228, INV119: complete but invalid *)

Definition hN := mkXF 1 (XHead (ser [xa]) true false None).
Definition hL := mkXF 3 (XHead (ser [st s200; cl [Byte.x35]]) true false None).
Definition dN := mkXF 1 (XData hi true None).
Definition dL := mkXF 3 (XData hi true None).
Definition ev_bad : list (xev nat) := pre ++ map (XSend 0) [hN; dN; hL; dL] ++ repeat (XRecv 0) 4.

Theorem mw_complete_invalid : exists s ls, mrun ev_bad = Some (s, ls) /\
  xdels ls = [((0, 1, 1), mkXM [] [xa] hi []); ((0, 1, 3), mkXM [] [st s200; cl [Byte.x35]] hi [])] /\
  vdels ls = [] /\
  ~ RespValid mprof mget (mkXM [] [xa] hi []) /\ ~ RespValid mprof mget (mkXM [] [st s200; cl [Byte.x35]] hi []).
Proof.
  do 2 eexists. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  split; intros V; apply resp_check_iff in V; vm_compute in V; discriminate.
Qed.

(** ** ES223–ES226: message-level instances *)

Definition mhead_m : bytes := H2Resp.head_method.

Theorem mw_messages :
  (* HEAD may announce a length it does not send; GET may not (ES226) *)
  resp_check mprof mhead_m (mkXM [] [st s200; cl [Byte.x35]] [] []) = true /\
  resp_check mprof mget (mkXM [] [st s200; cl [Byte.x35]] [] []) = false /\
  (* a response to HEAD carries no content (INV116) *)
  resp_check mprof mhead_m (mkXM [] [st s200] hi []) = false /\
  (* interim responses *)
  resp_check mprof mget (mkXM [[st s103]] [st s200] [] []) = true /\
  resp_check mprof mget (mkXM [[st s101]] [st s200] [] []) = false /\
  resp_check mprof mget (mkXM [] [st s100] [] []) = false /\
  (* :status: repeated, after a regular field, missing (ES223) *)
  resp_check mprof mget (mkXM [] [st s200; st s200] [] []) = false /\
  resp_check mprof mget (mkXM [] [xa; st s200] [] []) = false /\
  resp_check mprof mget (mkXM [] [xa] [] []) = false /\
  (* trailers: regular fields only (ES224) *)
  resp_check mprof mget (mkXM [] [st s200] hi [xa]) = true /\
  resp_check mprof mget (mkXM [] [st s200] hi [st s200]) = false.
Proof. vm_compute. repeat split. Qed.
