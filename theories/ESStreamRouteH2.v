(** * ES-VI-E3-A: early-response routing on the HTTP instance (ES309, part 2)

    The streaming instance of ES300 ([ESStreamRespH2]) with the front end's
    stream record: request 1 comes from stream 101, request 3 from stream
    103.  Model witnesses only. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun H1Ser FwdSer ReqFwd CompStream InstH1 Downgrade H2Msg H2Trans ESStream ESStreamH2 ESStreamLife ESStreamLifeH2 ESStreamResp ESStreamRespH2 ESStreamRoute.
Import ListNotations.

Local Abbreviation W2 := (srs h2req h2req request P2 nat).
Local Abbreviation sstep := (sstep (list field) h2req h2req (list field) request P2 nat (hv pS) (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 rf2 ef2 Nat.eqb).
Local Abbreviation srun := (srun (list field) h2req h2req (list field) request P2 nat (hv pS) (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 rf2 ef2 Nat.eqb).
Local Abbreviation S0 := (sr0 h2req h2req request P2 nat).
Local Abbreviation sev := (sev (list field) (list field) nat).
Local Abbreviation SStart := (SStart (list field) (list field) nat).
Local Abbreviation SR := (SR (list field) (list field) nat).
Local Abbreviation SFwd := (SFwd (list field) (list field) nat).
Local Abbreviation SFwdE := (SFwdE (list field) (list field) nat).

(** Request-side events with the stream record: request [i] comes from
    stream [100 + i]. *)
Definition sv (e : rev (list field) (list field)) : sev :=
  match e with RL _ _ (ESStreamLife.LStart _ _ i) => SStart i (100 + i) | e => SR e end.

Definition sfwv (W : W2) := sfw h2req h2req request P2 nat W.

Lemma sinv_ok es W : srun S0 es = Some W ->
  SRInv h2req h2req (list field) request P2 nat (fin2 pS) Tf2 Tp2 lim2 Obs2 rf2 W.
Proof.
  destruct contract2 as (Mo & Pc & _).
  exact (srinv_reach _ _ _ _ _ _ _ (hv pS) hd q_body (fin2 pS) Tf2 Tp2 (iv2 pS) lim2 bp2 Obs2 rf2 ef2 Nat.eqb Nat.eqb_eq
           Mo Pc (fin2_ok pS) (iv2_sound pS) (lim2_ok pS) (faith2 pS) stab2 efc2 es W).
Qed.

(** Early response forwarded before the abort: delivered to stream 101;
    after the abort and the close, request 3 on generation 1 gets its
    final response on stream 103.  Request 1's early response has no
    back-end commit and request 1 was never validated. *)
Definition evR1 : list sev := map sv evE ++ [SFwdE 0 0] ++ map sv (rl ([LAbort _ _ 1; LClose _ _ 0] ++ getB 0 ++ [LRead _ _ 0 1])) ++
  [SR (RGen (list field) (list field) 0 1); SR (RDel (list field) (list field) 0 1); SFwd 0 1].

(** The same, but the early response is forwarded after the client's
    abort: it is routed to stream 101 and dropped. *)
Definition evR2 : list sev := map sv evE ++ map sv (rl [LAbort _ _ 1]) ++ [SFwdE 0 0].

Lemma swit (o : option W2) (Q : W2 -> Prop) : match o with Some s => Q s | None => False end -> exists s, o = Some s /\ Q s.
Proof. destruct o as [s|]; [intros K; exists s; split; [reflexivity|exact K]|intros []]. Qed.

Theorem es309_stream :
  (exists W, srun S0 evR1 = Some W /\
     sfwv W = [(101, (s413, []), true, true); (103, (s200, []), false, true)] /\
     qv (sr _ _ _ _ _ W) 1 = Some (false, 47, false, true, Some (0, 0)) /\ bcv (r_l _ _ _ _ (sr _ _ _ _ _ W)) 0 0 = [] /\
     bcv (r_l _ _ _ _ (sr _ _ _ _ _ W)) 0 1 = [(GET, [], 0, 27)]) /\
  (exists W, srun S0 evR2 = Some W /\ sfwv W = [(101, (s413, []), true, false)]).
Proof. split; apply swit; vm_compute; repeat split; reflexivity. Qed.
