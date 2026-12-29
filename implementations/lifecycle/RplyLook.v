(** * IV952, IV953: how far a reader is in a response, from what it looked at

    HAProxy's parser of a response is [HapResp.hap_resp]: a function of the
    octets that wait.  Before the response is whole it says no more than
    that something is missing ([HRMore]).  Here is what it knows then, by
    the same functions for the status line, the fields and the chunks:

    - [head_at m x]: the head, if [x] has all of it: its length, its code,
      and what delimits the content for an answer to method [m];
    - [took m x]: how many octets it has taken out of the buffer.  An
      incomplete head stays there as it is; the content goes on as it comes;
      in chunks that are not complete the number is not known here ([None]);
    - [done m x]: where the response ends, once that is seen.  Content that
      goes to the end of the connection has none before the end is seen
      ([done_eof]).

    Results:
    - [done_more], [took_more]: more octets do not change what was seen;
    - [done_first]: with less than all of it no end is seen;
    - [done_reads1], [done_reads100]: where [HapRelay.Reads1] or
      [HapInterim.Reads100] takes a response, this is where it ends.

    No axiom. *)
From Stdlib Require Import NArith List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec HSExec HapHeaders HapChunked.
From FvHttp Require HapResp HapReq.
From IVLife Require Import HapRelay HapClose RespCut HapInterim.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Inductive frame := FLen (n : nat) | FChunk | FClose.
Record hd := Hd { hd_len : nat; hd_code : nat; hd_frame : frame }.
Definition no_content (m : bytes) (code : nat) : bool := (code <? 200) || (code =? 204) || (code =? 304) || match HapReq.find_meth m with HapReq.MHead => true | _ => false end.
Definition framing (m : bytes) (code : nat) (s : ix) : frame :=
  if no_content m code then FLen 0 else if ix_te s then FChunk else match ix_clen s with Some n => FLen (N.to_nat n) | None => FClose end.
Definition head_at (m x : bytes) : option hd :=
  match HapResp.prun HapResp.PBefore x with
  | HapResp.PDone _ code _ x1 => match hap_headers false ix0r x1 with HDone s _ x2 => Some (Hd (length x - length x2) code (framing m code s)) | _ => None end
  | _ => None end.
Definition done (m x : bytes) : option nat :=
  match head_at m x with
  | Some h => match hd_frame h with
    | FLen n => if hd_len h + n <=? length x then Some (hd_len h + n) else None
    | FChunk => match hap_chunked (skipn (hd_len h) x) with CDone _ _ r => Some (length x - length r) | _ => None end
    | FClose => None end
  | None => None end.
Definition done_eof (m x : bytes) : option nat := match head_at m x with Some (Hd _ _ FClose) => Some (length x) | _ => done m x end.
Definition took (m x : bytes) : option nat :=
  match head_at m x with
  | None => Some 0
  | Some h => match hd_frame h with FLen n => Some (Nat.min (hd_len h + n) (length x)) | FChunk => done m x | FClose => Some (length x) end end.

Lemma head_cut m x h : head_at m x = Some h -> exists a r, x = a ++ r /\ hd_len h = length a /\ a <> [] /\ forall z, head_at m (a ++ z) = Some h.
Proof.
  unfold head_at. destruct (HapResp.prun HapResp.PBefore x) as [v code w x1| |] eqn:P; try discriminate. destruct (hap_headers false ix0r x1) as [s fs x2| |] eqn:H; try discriminate. intros [= <-].
  destruct (prun_cut _ _ _ _ _ _ P) as (a & -> & A). destruct (headers_cut _ _ _ _ _ _ H) as (b & -> & Bc). exists (a ++ b), x2. rewrite app_assoc. split; [reflexivity|]. cbn [hd_len]. rewrite !length_app. split; [lia|]. split.
  - intros E. apply app_eq_nil in E as (-> & _). specialize (A []). discriminate A.
  - intros z. rewrite <- app_assoc, A, Bc, !length_app. do 2 f_equal. lia.
Qed.
Lemma head_more m x h y : head_at m x = Some h -> head_at m (x ++ y) = Some h /\ 0 < hd_len h <= length x.
Proof. intros E. destruct (head_cut _ _ _ E) as (a & r & -> & -> & Nz & A). rewrite <- app_assoc, length_app. split; [apply A|]. destruct a; [congruence|cbn; lia]. Qed.
Lemma skipn_less {T : Type} (x y : list T) n : n <= length x -> skipn n (x ++ y) = skipn n x ++ y.
Proof. intros L. rewrite skipn_app. replace (n - length x) with 0 by lia. reflexivity. Qed.
Theorem done_more m x k y : done m x = Some k -> done m (x ++ y) = Some k /\ 0 < k <= length x.
Proof.
  unfold done. destruct (head_at m x) as [h|] eqn:E; [|discriminate]. destruct (head_more _ _ _ y E) as (-> & L). destruct (hd_frame h) as [n| |]; [| |discriminate].
  - destruct (Nat.leb_spec (hd_len h + n) (length x)); [|discriminate]. intros [= <-]. rewrite (proj2 (Nat.leb_le _ _)) by (rewrite length_app; lia). split; [reflexivity|lia].
  - destruct (hap_chunked (skipn (hd_len h) x)) as [b tr r| |] eqn:Ck; try discriminate. intros [= <-]. destruct (chunked_cut _ _ _ _ Ck) as (a & Ea & A). rewrite skipn_less, Ea, <- app_assoc, A by lia. apply (f_equal (@length _)) in Ea. rewrite length_skipn, length_app in Ea. rewrite !length_app. split; [f_equal; lia|lia].
Qed.
Theorem done_first m x k n : done m x = Some k -> n < k -> done m (firstn n x) = None.
Proof.
  intros D L. destruct (done m (firstn n x)) as [k'|] eqn:E; [|reflexivity]. destruct (done_more _ _ _ (skipn n x) E) as (E' & L'). rewrite firstn_skipn, D in E'. injection E' as <-. rewrite length_firstn in L'. lia.
Qed.
Theorem took_more m x y k k' : took m x = Some k -> took m (x ++ y) = Some k' -> k <= k' /\ k <= length x.
Proof.
  unfold took. destruct (head_at m x) as [h|] eqn:E; [|intros [= <-] _; lia]. destruct (head_more _ _ _ y E) as (-> & L). destruct (hd_frame h).
  - intros [= <-] [= <-]. rewrite length_app. lia.
  - intros D D'. destruct (done_more _ _ _ y D) as (D2 & L2). rewrite D' in D2. injection D2 as ->. lia.
  - intros [= <-] [= <-]. rewrite length_app. lia.
Qed.
Theorem took_done m x k : done m x = Some k -> took m x = Some k.
Proof.
  unfold took. intros D. pose proof D as D0. unfold done in D. destruct (head_at m x) as [h|]; [|discriminate D]. destruct (hd_frame h); [|exact D0|discriminate D]. destruct (Nat.leb_spec (hd_len h + n) (length x)); [|discriminate D]. injection D as <-. f_equal. lia.
Qed.
(** Content of a known length that is not all there is not at its end. *)
Theorem took_open m x h n : head_at m x = Some h -> hd_frame h = FLen n -> length x < hd_len h + n -> done m x = None /\ took m x = Some (length x).
Proof. intros E F L. unfold done, took. rewrite E, F. rewrite (proj2 (Nat.leb_gt _ _) L). split; [reflexivity|]. f_equal. lia. Qed.
Theorem close_open m x h : head_at m x = Some h -> hd_frame h = FClose -> done m x = None /\ done_eof m x = Some (length x).
Proof. intros E F. unfold done, done_eof. rewrite E. destruct h as [a b f]. cbn in *. subst f. auto. Qed.

Theorem done_reads1 q11 m t rest r : Reads1 q11 m t rest r -> done m t = Some (length t) /\ exists h, head_at m t = Some h /\ hd_code h = rp_code r.
Proof.
  intros R. pose proof (reads1_cut _ _ _ _ _ [] R) as (E & (v & w & x & P) & L). rewrite app_nil_r in *. unfold HapResp.hap_resp in E. cbn [HapResp.hap_resp_go] in E. rewrite P in E.
  destruct (hap_headers false ix0r x) as [s fs x2| |] eqn:H; try discriminate E.
  destruct (prun_cut _ _ _ _ _ _ P) as (a & Ea & _). destruct (headers_cut _ _ _ _ _ _ H) as (b & Eb & _). assert (Lt : t = (a ++ b) ++ x2) by (rewrite Ea, Eb, app_assoc; reflexivity).
  assert (Hh : head_at m t = Some (Hd (length (a ++ b)) (rp_code r) (framing m (rp_code r) s))) by (unfold head_at; rewrite P, H; do 2 f_equal; rewrite Lt at 1; rewrite (length_app (a ++ b)); lia).
  split; [|eexists; split; [exact Hh|reflexivity]]. unfold done. rewrite Hh. cbn [hd_frame hd_len]. unfold framing, no_content.
  destruct (negb _); [discriminate E|]. destruct (_ && negb _); [discriminate E|]. destruct (_ || (_ && _ && _)); [discriminate E|]. rewrite (proj2 (Nat.ltb_ge _ _) L) in *. cbn [orb] in *.
  destruct ((rp_code r =? 204) || (rp_code r =? 304) || _) eqn:Nb.
  - injection E as _ _ _ _ E _. subst x2. rewrite Lt, app_nil_r, Nat.add_0_r, Nat.leb_refl. reflexivity.
  - destruct (ix_te s).
    + rewrite Lt at 1. rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [app skipn]. destruct (hap_chunked x2) as [b0 tr0 r0| |]; try discriminate E. injection E as _ _ _ _ E _. subst r0. cbn. f_equal. lia.
    + destruct (ix_clen s) as [n|]; [|discriminate E]. destruct (Nat.ltb_spec (length x2) (N.to_nat n)); [discriminate E|]. injection E as _ _ _ _ E _. apply (f_equal (@length _)) in E. rewrite length_skipn in E. cbn in E. assert (Le : length t = length (a ++ b) + N.to_nat n) by (rewrite Lt, length_app; lia). rewrite <- Le, Nat.leb_refl. reflexivity.
Qed.
Theorem done_reads100 m t rest why : Reads100 t rest why -> done m t = Some (length t) /\ exists h, head_at m t = Some h /\ hd_code h = 100.
Proof.
  intros R. apply (reads100_any _ _ _ []) in R as (v & x & s & P & H & _). rewrite app_nil_r in *. assert (Hh : head_at m t = Some (Hd (length t) 100 (FLen 0))) by (unfold head_at; rewrite P, H; cbn [length]; rewrite Nat.sub_0_r; reflexivity).
  split; [|eexists; split; [exact Hh|reflexivity]]. unfold done. rewrite Hh. cbn [hd_frame hd_len]. rewrite Nat.add_0_r, Nat.leb_refl. reflexivity.
Qed.
