(** * SD-II-VI-2 (file UHfxHead): V-C1 from HF-X's execution facts

    [UHfx.hx] left the partial take empty: HF-X's events did not state
    where the header section of a request given up lies.  HF-X now proves
    it ([HFXHeadAt.given_up_span]): a request that the server gave up has
    a header section at the octets [a] to [z] of the server's input, with
    [a] the place the server had reached, the octets being the very
    header section of the request ([HFXHeadAt.HeadText]) and the ones the
    client wrote there ([hs_out]); no octets were read past [a].

    [hxp t p] is [hx t] with that read as the reader's partial take.

    [given_up_abandoned]: HF-X's [GivenUp], with the request the last that
    the client began, and a final response (status 200 or above) that the
    server wrote and the client read for it, is V-C1's legal abandonment
    ([UClose.Abandoned]) on the projection, with the partial take at the
    interval HF-X states.  Nothing here is assumed of the record: every
    part comes from the execution. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets HFXEnds HFXStatus HFXHeadAt.
From FvHttp Require Import XOne XOneH1B UHfx.
From FvHttp Require UClose.
Import ListNotations.

Set Default Goal Selector "!".
Local Notation span := (nat * nat)%type.

(** The partial take of a header section read from [a] to [z]: what is
    known of the request is its header section, its content starting at
    [z - a]. *)
Definition prow (i : nat) (q : request) (a z : nat) : span * option nat * hv := ((a, z), Some i, reqv_at (z - a) q).

Definition hxp (t : list xev) (p : option (span * option nat * hv)) : hobs :=
  let o := hx t in
  HObs (BDir (bw (hq o)) (br (hq o)) p (bwc (hq o)) (brc (hq o))) (hr o) (hcomp o) (hcq o) (hcr o) (hsq o) (hsr o) (hpc o) (hps o) (hclose o).

Theorem given_up_abandoned c d t b i pre x :
  XRun c d t b -> GivenUp c d t i ->
  begun t = pre ++ [x] -> qi_num x = i ->
  (exists g, In g (gens t) /\ ri_group g = i /\ 200 <= rsp_status (ri_rsp g)) ->
  (exists y, In y (reads_in t) /\ rd_owner y = i /\ 200 <= rsp_status (rd_rsp y)) ->
  exists q z, HeadSpan t i q (spos (snd b)) z /\ UClose.Abandoned (hxp t (Some (prow i q (spos (snd b)) z))) i.
Proof.
  intros R G E Xi Fg Fy. destruct (given_up_span _ _ _ _ _ R G) as (q & z & H & _). exists q, z. split; [exact H|].
  destruct (given_up_parts _ _ _ _ G Fg Fy) as (NR & A & W & Rd).
  exists (map wrow pre), (wrow x), (prow i q (spos (snd b)) z). cbn [hxp hx hq bw bp br hsq hr].
  split; [rewrite E, map_app; reflexivity|]. split; [cbn; rewrite Xi; reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact NR|]. split.
  - intros y Y K. apply in_map_iff in Y as (x' & <- & Y). cbn in K. injection K as K.
    pose proof (begun_nodup _ _ _ _ R) as N. rewrite E, map_app in N. cbn [map] in N.
    apply (NoDup_remove_2 (map qi_num pre) [] (qi_num x)) in N. apply N. rewrite app_nil_r, Xi, <- K. apply in_map. exact Y.
  - split; [exact A|split; [exact W|exact Rd]].
Qed.
