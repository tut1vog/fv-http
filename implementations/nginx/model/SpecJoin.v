(** * What the C functions around one request agree on (IV251-IV257)

    A request that begins inside [r->header_in], and the places at which one
    C function hands it to another.  e2e/SemEntry.v (on the VST units'
    contracts) and implementations/lifecycle compile this file; each says its
    side of a place in these terms.  The start is in [SpecNextBuf].

    - The line.  [start_cfg w p0]: the line loop on the buffer [w], for a
      request that begins at [p0].  [line_from]: the call that ends the line,
      after any reads and moves, is one call on the buffer from the request's
      first byte there; [line_from_host]: the host that it found is inside
      the buffer (from byte 0 this is [SpecHostCheck.host_seg]).
    - The empty line.  [ExitRep h k bs n]: the bytes [bs] of the buffer in
      memory and the number [n] of them before [pos], where the header loop
      stands in [h] at the empty line that ends at [k].  The bytes before the
      last line are not compared: nginx stores NULs into them.  [exit_rest]:
      behind [pos] they are the same.

    No axiom. *)
From Stdlib Require Import ZArith List Lia.
From NginxFV Require SpecHostCheck SpecHeaderCaller.
From NginxFV Require Import SpecRequestLine SpecProcessLine SpecProcessLineMove SpecProcessLineOk SpecLineCaller.
Import ListNotations.
Local Open Scope Z_scope.
Module HSC := NginxFV.SpecHeaderCaller.

(** ** The line *)
Definition start_cfg (w : list Z) (p0 : Z) : cfg := Cfg w 0 p0 PNull p0 fresh.
Definition lcall (c : cfg) : result := parse (cbuf c) (c_pos c) (c_m c).
Definition LineFrom (w : list Z) (p0 : Z) (c : cfg) : Prop := 0 <= p0 <= blen w /\ LStar (start_cfg w p0) c.

Section Line.
  Variables (w : list Z) (p0 : Z) (c : cfg).
  Hypothesis L : LineFrom w p0 c.
  Hypothesis Na : r_rc (lcall c) <> NGX_AGAIN.

  Theorem line_from : 0 <= c_p0 c < blen (cbuf c) /\ lcall c = parse (cbuf c) (c_p0 c) fresh.
  Proof.
    destruct L as [H0 St]. pose proof (inv_star p0 _ _ (inv_init p0 w H0) St) as I. pose proof (line_buffer p0 c I) as LB.
    change (lcall c = parse (cbuf c) (c_p0 c) (fresh_rs (c_x c))) in LB.
    destruct I as (_ & R & _). pose proof (reach_bound _ _ _ _ _ R) as (B1 & B2).
    assert (B : 0 <= c_p0 c < blen (cbuf c)).
    { split; [lia|]. destruct (Z.eq_dec (c_p0 c) (blen (cbuf c))) as [E|N]; [|change (c_pos c <= blen (cbuf c)) in B2; lia].
      exfalso. apply Na. rewrite LB. unfold parse. rewrite skipn_all2 by (unfold blen in E; lia). reflexivity. }
    split; [exact B|]. rewrite LB. apply parse_fresh_rs. exact B.
  Qed.

  (** The parse of the buffer without the octets before the request. *)
  Lemma line_from_shift : r_rc (parse (skipn (Z.to_nat (c_p0 c)) (cbuf c)) 0 fresh) = r_rc (lcall c) /\
    r_st (parse (skipn (Z.to_nat (c_p0 c)) (cbuf c)) 0 fresh) = shift (c_p0 c) (r_st (lcall c)).
  Proof.
    destruct line_from as [B E]. rewrite E. unfold parse. cbn [Z.to_nat skipn].
    pose proof (run_shift (cbuf c) (c_p0 c) (skipn (Z.to_nat (c_p0 c)) (cbuf c)) (c_p0 c) fresh ltac:(lia) ltac:(intros X; discriminate X)) as S.
    rewrite Z.sub_diag in S. change (shift (c_p0 c) fresh) with fresh in S. rewrite S. split; [apply finish_shift_rc|apply finish_shift_st].
  Qed.

  Theorem line_from_host : r_rc (lcall c) = NGX_OK -> let m := r_st (lcall c) in
    s_he m = PNull \/ exists hs he, s_hs m = PAt hs /\ s_he m = PAt he /\ 0 <= hs <= he /\ he <= blen (cbuf c).
  Proof.
    intros Rc m. destruct line_from as [B _]. destruct line_from_shift as [E1 E2]. pose proof (SpecHostCheck.host_seg _ (eq_trans E1 Rc)) as G. cbv zeta in G. change SpecRequestLine.parse with parse in G.
    change SpecRequestLine.fresh with fresh in G. rewrite E2 in G. fold m in G. rewrite (blen_skipn (c_p0 c)) in G by (unfold blen in *; lia).
    cbn [shift s_he s_hs] in G. change SpecRequestLine.s_he with s_he in G. change SpecRequestLine.s_hs with s_hs in G.
    destruct G as [G|(hs & he & G1 & G2 & G3 & G4)].
    - left. destruct (s_he m); [discriminate G|reflexivity|discriminate G].
    - right. destruct (s_hs m) as [| |a]; try discriminate G1. destruct (s_he m) as [| |e]; try discriminate G2. injection G1 as G1. injection G2 as G2.
      exists a, e. split; [reflexivity|]. split; [reflexivity|]. lia.
  Qed.

  (** The line ends inside the buffer. *)
  Lemma line_from_end k : r_pos (lcall c) = Some k -> 0 <= k <= blen (cbuf c).
  Proof.
    destruct line_from as [B ->]. unfold parse. pose proof (run_pos (cbuf c) (c_p0 c) (skipn (Z.to_nat (c_p0 c)) (cbuf c)) fresh) as P.
    rewrite length_skipn in P. unfold blen in *. destruct (run _ _ _ _) as [k' s|k' s|rc s]; cbn [finish r_pos]; intros E; [injection E as <-|injection E as <-|discriminate E]; lia.
  Qed.
End Line.

(** ** The empty line *)
Record ExitRep (h : HSC.hcfg) (k : Z) (bs : list Z) (n : nat) : Prop := mkExit {
  xr_d : 0 <= HSC.h_d h <= blen (HSC.h_w h);
  xr_len : length bs = length (HSC.hbuf h);
  xr_pos : Z.of_nat n = k + 1;
  xr_line : 0 <= HSC.h_p0 h <= k + 1;
  xr_bytes : skipn (Z.to_nat (HSC.h_p0 h)) bs = skipn (Z.to_nat (HSC.h_p0 h)) (HSC.hbuf h) }.

Theorem exit_rest h k bs n : ExitRep h k bs n -> skipn n bs = skipn (Z.to_nat (k + 1)) (HSC.hbuf h).
Proof.
  intros [_ _ N P B]. replace n with (Z.to_nat (k + 1) - Z.to_nat (HSC.h_p0 h) + Z.to_nat (HSC.h_p0 h))%nat by lia. rewrite <- skipn_skipn, B, skipn_skipn. f_equal. lia.
Qed.
