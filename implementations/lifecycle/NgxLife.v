(** * IV191-IV193, IV195-IV198: the life of one request in nginx's caller

    What [FvNgxBridge.IVNgxCaller] already records of a request's life,
    and nothing added to it.  Its steps are the events; this file says
    which quantities they move.

    - [got]: the octets read from the connection, in order;
    - [scan]: the octet of the stream at which [b->pos] stands.  Octets
      before it have been looked at.  That is less than consumed: until
      the request is accepted no octet is settled to belong to it;
    - [EAcc _ pos _]: the octet at which an accepted request ends and the
      next one starts.  It is the only position that the semantics gives
      for the end of a request; no other ending has one ([scan] is [None]).

    Results:
    - [step_reads]: every step appends to what was read, and
      a step that does changes nothing else;
    - [scan_in], [scan_mono]: the position is inside what was read and
      never goes back: emptying or moving a buffer drops no octet;
    - [accept_parts] (IV197): what was read when a request is accepted is
      its header section, its body and the octets after it, in order; those
      are the start of the next request, together with what was not read
      yet;
    - [handed_at], [accepted_handed], [handed_body] (IV195): the request is handed to
      [ngx_http_handler] before its body is read; the two are different
      steps, and between them the request may still end without having
      been read to its end ([LifeWit.handed_not_read]);
    - [refused_no_end] (IV196): a request that ended otherwise has the
      octets read and no position.  Which of them nginx ignores, reads and
      drops, or leaves in the socket is not in the semantics.

    There is no step for a response, for the close of the connection, or
    for reading a body in order to throw it away; [rq_keep] is a decision
    and not a close.  No axiom. *)
From Stdlib Require Import ZArith List Bool Lia.
From NginxFV Require SpecProcessLine.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
Import ListNotations.
Local Open Scope Z_scope.

Local Abbreviation blen := PL.blen.

(** Where [b->pos] stands in the stream. *)
Definition scan (s : cst) : option Z :=
  match c_ph s with
  | PLine c => Some (CL.c_d c + CL.c_pos c)
  | PHost c k => Some (CL.c_d c + k)
  | PHead h => Some (HSC.h_d h + HSC.h_pos h)
  | PPrh h k | PClose h k => Some (HSC.h_d h + (k + 1))
  | PLen c => Some (BSC.l_d c + BSC.l_p c)
  | PChunk c => Some (BSC.k_d c + BSC.k_p c)
  | PEnd (EAcc _ pos _) => Some pos
  | PEnd _ => None
  end.

(** [ngx_http_handler] was called on the request. *)
Definition handed (s : cst) : Prop := In CaClose (c_tr s).

Section Life.
  Variable C : Q.conf.
  Variable V : list Z -> bool -> Prop.
  Variable Call : S.CallR.
  Variable Disp : S.DispR.
  Variable PCall : P.prh_in -> P.prh_out -> Prop.
  Variable KR : K.ka_in -> Z -> Prop.
  Local Abbreviation Step := (CStep C V Call Disp PCall KR).
  Local Abbreviation Star := (CStar C V Call Disp PCall KR).
  Local Abbreviation Run := (CallerRun C V Call Disp PCall KR).
  Local Abbreviation At := (IVNgxCallerRun.At C V Call Disp PCall KR).

  (** ** Reading (IV192) *)

  Lemma body_got q h k : got (body_of q h k) = HSC.h_w h.
  Proof. unfold body_of. destruct (_ =? 1); [reflexivity|]. destruct (_ <? 0); reflexivity. Qed.

  Local Ltac none := exists (@nil Z); split; [rewrite ?app_nil_r; reflexivity|let G := fresh in intros G; contradiction G; reflexivity].
  Theorem step_reads s s' : Step s s' -> exists d, got (c_ph s') = got (c_ph s) ++ d /\
    (d <> [] -> c_rq s' = c_rq s /\ c_ls s' = c_ls s /\ c_tr s' = c_tr s /\ scan s' = scan s /\ is_end (c_ph s') = false).
  Proof.
    intros X. destruct X as
      [c c' q ls tr X|c q ls tr N1 N2|c k ver q ls tr Rc Ps Vr|c k q ls tr H|c k q n ls tr H W|c k q n ls tr H W
      |h h' q ls tr X N|h k m q ls tr Dn F E|h k m l x n q ls tr Dn F E Hd|h k m l q ls tr Dn F E Hd|h m q ls tr Iv|h k m q ls tr Dn
      |h k q x o ls tr R En Pc Rt|h k q x o ls tr R En Pc Rt|h k q r ls tr Kr|c c' q ls tr X|c q ls tr Z0|c c' q ls tr X|c kb sz q ls tr Dn|c sz q ls tr Iv|p y q ls tr N];
      cbn [c_ph c_rq c_ls c_tr got]; try none.
    - destruct X; cbn [CL.c_w]; try none. exists more. split; [reflexivity|]. intros _. repeat split.
    - destruct X; cbn [HSC.h_w]; try none. exists more. split; [reflexivity|]. intros _. repeat split.
    - rewrite body_got. none.
    - destruct X; cbn [BSC.l_w]; try none. exists more. split; [reflexivity|]. intros _. repeat split.
    - destruct X; cbn [BSC.k_w]; try none. exists more. split; [reflexivity|]. intros _. repeat split.
  Qed.

  (** ** The position (IV192, IV196) *)

  Lemma line_inv c : (exists w1, CL.LStar (CL.Cfg w1 0 0 RL.PNull 0 RL.fresh) c) -> CL.Inv 0 c.
  Proof. intros [w1 St]. apply (CL.inv_star 0 _ _ (CL.inv_init 0 w1 ltac:(unfold blen; lia)) St). Qed.

  Lemma headed_in h kh q ls : Headed C V Call Disp PCall h kh q ls -> HI h /\ 0 <= kh + 1 <= blen (HSC.hbuf h).
  Proof. intros (c & k & ver & m & q3 & o & Hg & Dl & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. split; [exact Hi|exact (empty_in _ _ _ Hi Dl)]. Qed.

  Lemma len_in h kh q c n : HI h -> 0 <= kh + 1 <= blen (HSC.hbuf h) -> BSC.LStarB (BSC.LC (HSC.h_w h) (HSC.h_d h) (kh + 1) n q) c -> LI c.
  Proof. intros (D & _) Ek St. destruct (bodyL_star 0 _ _ St) as (_ & _ & I & _); [cbn; lia|split; [exact D|exact Ek]|exact I]. Qed.
  Lemma chunk_in h kh q c : HI h -> 0 <= kh + 1 <= blen (HSC.hbuf h) -> BSC.KStar (BSC.KC (HSC.h_w h) (HSC.h_d h) (kh + 1) BC.CStart 0 q) c -> KI c.
  Proof. intros (D & _) Ek St. destruct (bodyK_star 0 _ _ St) as (_ & _ & I & _); [cbn; lia|split; [exact D|exact Ek]|exact I]. Qed.

  (** Inside what was read. *)
  Theorem scan_in s a : At s -> is_end (c_ph s) = false -> scan s = Some a -> 0 <= a <= blen (got (c_ph s)).
  Proof.
    intros I E. destruct s as [p q ls tr]. unfold scan, IVNgxCallerRun.At in *. cbn [c_ph c_rq c_ls c_tr] in *.
    destruct p as [c|c k|h|h k|h k|c|c|e]; try discriminate E; injection 1 as <-; cbn [got].
    - destruct I as (St & _). destruct (line_inv c St) as (D & R & _). pose proof (CL.reach_bound _ _ _ _ _ R) as (P1 & P2). unfold CL.cbuf in P2. rewrite blen_skip in P2 by exact D. lia.
    - destruct I as (ver & q0 & L & _). destruct (line_continuity c k ver [] L) as (_ & _ & _ & _ & _ & D & K0). unfold CL.cbuf in K0. rewrite blen_skip in K0 by exact D. lia.
    - destruct I as (c & k & ver & Hg & _). destruct (heading_hi _ _ _ _ _ _ _ _ _ Hg) as (D & P0 & P1 & _). unfold HSC.hbuf in P1. rewrite blen_skip in P1 by exact D. lia.
    - destruct I as (c & k1 & ver & m & Hg & Dl & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (empty_in _ _ _ Hi Dl) as Ek. destruct Hi as (D & _).
      unfold HSC.hbuf in Ek. rewrite blen_skip in Ek by exact D. lia.
    - destruct I as (Hd & _). destruct (headed_in _ _ _ _ Hd) as ((D & _) & Ek). unfold HSC.hbuf in Ek. rewrite blen_skip in Ek by exact D. lia.
    - destruct I as (h & kh & (q4 & r & Hd & _) & _ & _ & Sb & _). destruct (headed_in _ _ _ _ Hd) as (Hi & Ek). destruct (len_in _ _ _ _ _ Hi Ek Sb) as (D & P0).
      unfold BSC.lbuf in P0. rewrite blen_skip in P0 by exact D. lia.
    - destruct I as (h & kh & (q4 & r & Hd & _) & _ & Sb & _). destruct (headed_in _ _ _ _ Hd) as (Hi & Ek). destruct (chunk_in _ _ _ _ Hi Ek Sb) as (D & P0).
      unfold BSC.kbuf in P0. rewrite blen_skip in P0 by exact D. lia.
  Qed.

  (** It never goes back: no step gives an octet up, a buffer that is
      emptied or moved included. *)
  Theorem scan_mono s s' a b : At s -> Step s s' -> scan s = Some a -> scan s' = Some b -> a <= b.
  Proof.
    intros I X. unfold scan, IVNgxCallerRun.At in *. destruct X as
      [c c' q ls tr X|c q ls tr N1 N2|c k ver q ls tr Rc Ps Vr|c k q ls tr H|c k q n ls tr H W|c k q n ls tr H W
      |h h' q ls tr X N|h k m q ls tr Dn F E|h k m l x n q ls tr Dn F E Hd|h k m l q ls tr Dn F E Hd|h m q ls tr Iv|h k m q ls tr Dn
      |h k q x o ls tr R En Pc Rt|h k q x o ls tr R En Pc Rt|h k q r ls tr Kr|c c' q ls tr X|c q ls tr Z0|c c' q ls tr X|c kb sz q ls tr Dn|c sz q ls tr Iv|p y q ls tr N];
      cbn [c_ph c_rq c_ls c_tr] in *; intros Ea Eb; try discriminate; injection Ea as <-.
    - injection Eb as <-. destruct I as (St & _). destruct (line_inv c St) as (D & R & _). pose proof (CL.reach_bound _ _ _ _ _ R) as (P1 & P2).
      destruct X; cbn [CL.c_d CL.c_pos]; lia.
    - injection Eb as <-. unfold line_call, RL.parse in Ps. pose proof (RL.run_pos (CL.cbuf c) (CL.c_pos c) (skipn (Z.to_nat (CL.c_pos c)) (CL.cbuf c)) (CL.c_m c)) as P.
      destruct (RL.run _ _ _ _) as [k' s|k' s|rc s]; cbn [RL.finish RL.r_pos] in Ps; [injection Ps as <-|injection Ps as <-|discriminate Ps]; lia.
    - injection Eb as <-. cbn [head_of HSC.h_d HSC.h_pos]. lia.
    - injection Eb as <-. destruct I as (c & k & ver & Hg & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi. pose proof (head_call_run h Hi) as R. destruct Hi as (D & P0 & P1 & _).
      destruct X as [c1 more|c1 m1 A|c1 Pf Q0|c1 e Pf Q0 Ha|c1 k1 m1 A F]; cbn [HSC.h_d HSC.h_pos HSC.h_n] in *; unfold HSC.blen, PL.blen in *; try lia.
    - injection Eb as <-. destruct I as (c & k1 & ver & Hg & _). pose proof (head_call_run h (heading_hi _ _ _ _ _ _ _ _ _ Hg)) as R. rewrite Dn in R. cbn [next_line HSC.h_d HSC.h_pos]. lia.
    - injection Eb as <-. destruct I as (c & k1 & ver & Hg & _). pose proof (head_call_run h (heading_hi _ _ _ _ _ _ _ _ _ Hg)) as R. rewrite Dn in R. cbn [next_line HSC.h_d HSC.h_pos]. lia.
    - injection Eb as <-. destruct I as (c & k1 & ver & Hg & _). pose proof (head_call_run h (heading_hi _ _ _ _ _ _ _ _ _ Hg)) as R. rewrite Dn in R. lia.
    - injection Eb as <-. lia.
    - unfold body_of in Eb. destruct (_ =? 1); [injection Eb as <-; cbn; lia|]. destruct (_ <? 0); injection Eb as <-; cbn; lia.
    - injection Eb as <-. destruct X; cbn [BSC.l_d BSC.l_p]; lia.
    - injection Eb as <-. lia.
    - injection Eb as <-. destruct X as [c more Bm|c k q1 sz1 A|c k q1 sz1 A|c t Q0 R T|c Pf]; cbn [BSC.k_d BSC.k_p]; try lia; pose proof (chunk_pos _ _ _ _ _ _ _ _ _ A); lia.
    - injection Eb as <-. unfold BSC.kcall in Dn. pose proof (chunk_done_pos _ _ _ _ _ _ _ Dn). lia.
  Qed.

  (** ** An accepted request (IV193, IV197, IV198) *)

  (** Once the header section is read, the position is past an octet. *)
  Lemma head_pos s s' : Star s s' -> At s -> (In CaPrh (c_tr s) -> forall a, scan s = Some a -> 0 < a) ->
    In CaPrh (c_tr s') -> forall a, scan s' = Some a -> 0 < a.
  Proof.
    induction 1 as [s|s s1 s2 X _ IH]; intros I J; [exact J|]. apply IH; [exact (at_step _ _ _ _ _ _ _ _ I X)|]. intros T b Eb.
    assert (Old : In CaPrh (c_tr s) -> 0 < b).
    { intros T0. destruct (scan s) as [a|] eqn:Ea; [pose proof (J T0 a eq_refl); pose proof (scan_mono _ _ _ _ I X Ea Eb); lia|].
      destruct s as [p q ls tr]. unfold scan in Ea. cbn [c_ph] in Ea. destruct p as [| | | | | | |e]; try discriminate Ea. exfalso. exact (end_stuck _ _ _ _ _ _ _ _ _ _ _ X). }
    clear IH. destruct X; cbn [c_tr c_ph] in *; try (exact (Old T)); try (apply in_app_or in T as [T|[T|[]]]; [exact (Old T)|]; try discriminate T).
    - discriminate Eb.
    - unfold scan in Eb. cbn [c_ph] in Eb. injection Eb as <-. destruct I as (c & k1 & ver & m & Hg & Dl & _). pose proof (heading_hi _ _ _ _ _ _ _ _ _ Hg) as Hi.
      pose proof (head_call_run h Hi) as R. rewrite Dl in R. destruct Hi as (D & P0 & _). lia.
  Qed.

  (** The octets read are the header section [hd], the body [bd] and
      [later], in order; the next request starts with [later] and goes on
      with what has not been read, [z].  So the end of the message and the
      octet up to which the connection is used are one position. *)
  Theorem accept_parts w s W pos out : Run w s -> c_ph s = PEnd (EAcc W pos out) ->
    exists hd bd later z, W = hd ++ bd ++ later /\ w = W ++ z /\ skipn (Z.to_nat pos) w = later ++ z /\
      0 < pos /\ blen (hd ++ bd) = pos /\
      match bdec_of (Q.rq_cl (c_rq s)) (Q.rq_ch (c_rq s)) with
      | BdNone => bd = [] /\ out = []
      | BdLength n => blen bd = n /\ out = bd
      | BdChunked => bd <> []
      end.
  Proof.
    intros R E. destruct (body_source C V Call Disp PCall KR w s W pos out R E) as (p0 & P0 & P1 & _ & B).
    pose proof (proj2 (caller_order _ _ _ _ _ _ w s R)) as T. rewrite E in T.
    pose proof R as (w1 & q0 & F & St & z & Ew). rewrite E in Ew. cbn [got] in Ew.
    assert (Pp : 0 < pos).
    { apply (head_pos _ _ St (at_start _ _ _ _ _ _ w1 q0 F)); [intros []| |unfold scan; rewrite E; reflexivity]. rewrite T. apply in_or_app. right. left. reflexivity. }
    assert (Sg : W = PL.seg W 0 p0 ++ PL.seg W p0 pos ++ skipn (Z.to_nat pos) W).
    { rewrite <- (PL.skipn_seg W p0 pos) by (change PL.blen with blen; lia). symmetry. pose proof (PL.skipn_seg W 0 p0 ltac:(change PL.blen with blen; lia)) as X. cbn [Z.to_nat skipn] in X. symmetry. exact (X ltac:(lia)). }
    assert (Lb : forall i j, 0 <= i <= j -> j <= blen W -> blen (PL.seg W i j) = j - i).
    { intros i j I J. unfold PL.seg, blen in *. rewrite length_firstn, length_skipn. lia. }
    exists (PL.seg W 0 p0), (PL.seg W p0 pos), (skipn (Z.to_nat pos) W), z. split; [exact Sg|]. split; [exact Ew|].
    split; [rewrite Ew; apply skipn_app_z; lia|]. split; [exact Pp|]. split; [rewrite blen_app, !Lb by lia; lia|].
    destruct (bdec_of _ _) as [|n|].
    - destruct B as (-> & ->). split; [|reflexivity]. unfold PL.seg. rewrite Z.sub_diag. reflexivity.
    - destruct B as (-> & ->). split; [rewrite Lb by lia; lia|]. rewrite Ew. symmetry. apply PL.seg_prefix; [lia|change PL.blen with blen; lia|rewrite blen_app; pose proof (blen_pos z); lia|].
      symmetry. apply PL.firstn_app_le. unfold blen in *. lia.
    - intros N. pose proof (Lb p0 pos ltac:(lia) P1) as X. rewrite N in X. cbn in X. lia.
  Qed.

  (** ** Handing over, reading to the end, and other endings (IV195, IV196) *)

  (** [ngx_http_handler] is called at one point: the header section was
      read and accepted, and of the body at most what came with it. *)
  Theorem handed_at s s' : At s -> Step s s' -> ~ handed s -> handed s' ->
    exists h k r, c_ph s = PClose h k /\ KR (Q.ka_of (c_rq s)) r /\ c_ph s' = body_of (c_rq s) h k /\ c_rq s' = with_keep (c_rq s) r /\ scan s' = scan s.
  Proof.
    intros I X N H. unfold handed in *. destruct X; cbn [c_tr c_ph c_rq] in *; try contradiction;
      try (apply in_app_or in H as [H|[H|[]]]; [contradiction|try discriminate H]).
    exists h, k, r. split; [reflexivity|]. split; [assumption|]. split; [reflexivity|]. split; [reflexivity|]. unfold scan. cbn [c_ph]. unfold body_of. destruct (_ =? 1); [reflexivity|]. destruct (_ <? 0); reflexivity.
  Qed.

  (** So every accepted request was handed over before. *)
  Theorem accepted_handed w s W pos out : Run w s -> c_ph s = PEnd (EAcc W pos out) -> handed s.
  Proof.
    intros R E. pose proof (proj2 (caller_order _ _ _ _ _ _ w s R)) as T. rewrite E in T. unfold handed. rewrite T. apply in_or_app. right. right. left. reflexivity.
  Qed.

  (** While the body is read, it has been handed over and is not
      accepted. *)
  Theorem handed_body w s : Run w s -> (exists c, c_ph s = PLen c) \/ (exists c, c_ph s = PChunk c) -> handed s /\ is_end (c_ph s) = false.
  Proof.
    intros (w1 & q0 & F & St & _) H. pose proof (at_star _ _ _ _ _ _ _ _ St (at_start _ _ _ _ _ _ w1 q0 F)) as I. destruct s as [p q ls tr].
    unfold handed, IVNgxCallerRun.At in *. cbn [c_ph c_rq c_ls c_tr] in *.
    destruct H as [[c ->]|[c ->]]; (split; [|reflexivity]); [destruct I as (h & kh & _ & _ & _ & _ & ->)|destruct I as (h & kh & _ & _ & _ & ->)]; apply in_or_app; right; right; left; reflexivity.
  Qed.

  (** An ending other than acceptance gives no position, and is final: the
      octets read stay what they were. *)
  Theorem refused_no_end w s e : Run w s -> c_ph s = PEnd e -> (forall W pos out, e <> EAcc W pos out) ->
    scan s = None /\ (exists z, w = got (PEnd e) ++ z) /\ forall s', ~ Step s s'.
  Proof.
    intros (w1 & q0 & _ & _ & z & Ew) E N. rewrite E in Ew. split; [unfold scan; rewrite E; destruct e; try reflexivity; exfalso; eapply N; reflexivity|]. split; [exists z; exact Ew|].
    intros s' X. destruct s as [p q ls tr]. cbn [c_ph] in E. subst p. exact (end_stuck _ _ _ _ _ _ _ _ _ _ _ X).
  Qed.
End Life.
