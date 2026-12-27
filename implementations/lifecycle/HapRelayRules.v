(** * IV568, IV579, IV589: equal responses, and what each premise is needed for

    Runs of the model of [HapRelay], computed ([ydo]).  The client writes
    the same POST twice, HAProxy reads both on one connection, and both go
    to one server connection.

    - [equal_answers] (IV579): the two responses are equal octet by octet,
      and so are the two requests.  Each is relayed to its own request, by
      numbers and places; no comparison of contents could tell them apart;
    - [undone] ([r_done] off): the server keeps to [HapRespSrc.Served], and
      still the response made for the first message is relayed to the second
      request.  The relay follows the forwarding record all the same
      ([HapRelay.relay_forwarded]): it says which stream read the response,
      not for which message it was made;
    - [skipped] ([r_next] off): the first response on the client connection
      is written for the second request;
    - [left_over] ([r_rest] off) and [late_excess] (all rules on): the
      server writes two responses for the first message.  Without the rule
      the second is relayed to the second request.  With it that still
      happens if the octets come only after the next stream was attached.
      So [sd_one], the server's one response for each message, is needed,
      and HAProxy has no state that would show it.

    These are runs of a function model, and no octet of them was sent to a
    real program.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec HSExec H1Ser.
From FvHttp Require HapResp.
From FvHapBridge Require Import HapHtx HapEmit HapBack.
From IVHF Require Import HapHFWitness.
From IVLife Require Import HapForwardWit HapBackConn HapBackWit HapSafe HapOrigin HapFwdRec HapFwdObs HapToNgxWit HapRelay HapRespSrc.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Computing steps *)
Inductive ycmd :=
| CNew (sid : nat) (h : htx)      (* the next request is read *)
| CTake                          (* its stream is attached *)
| CBack (c : cmd)                 (* a step of the server connection *)
| CRecv (z : bytes)               (* octets from the server *)
| CResp                          (* a response is read *)
| CPut (o : nat) | COwn (o : nat) | CNext.

(** One response at the front of [x]: what it takes, the rest, the value. *)
Definition take1 (m x : bytes) : option (bytes * bytes * resp) :=
  match HapResp.hap_resp false true m x, HapResp.prun HapResp.PBefore x with
  | HapResp.HRAccept v c fs b tr rest cl, HapResp.PDone _ c' _ _ =>
      let t := firstn (length x - length rest) x in
      if bytes_eqb (t ++ rest) x && (c =? c') && (200 <=? c) && (0 <? length t) then Some (t, rest, Resp v c fs b tr cl) else None
  | _, _ => None
  end.
Lemma take1_reads m x t rest r : take1 m x = Some (t, rest, r) -> x = t ++ rest /\ t <> [] /\ Reads1 true m t rest r.
Proof.
  unfold take1. destruct (HapResp.hap_resp false true m x) as [v c fs b tr rest' cl| | |] eqn:E; try discriminate. destruct (HapResp.prun HapResp.PBefore x) as [v' c' w x1| |] eqn:P; try discriminate.
  destruct (_ && _) eqn:G; [|discriminate]. rewrite !andb_true_iff in G. destruct G as [[[G1 G2] G3] G4]. apply bytes_eqb_eq in G1. apply Nat.eqb_eq in G2. apply Nat.leb_le in G3. apply Nat.ltb_lt in G4.
  intros H. injection H as <- <- <-. split; [symmetry; exact G1|]. split; [intros Z; rewrite Z in G4; cbn in G4; lia|]. unfold Reads1. rewrite G1. cbn. subst c'. split; [exact E|]. split; [eauto|exact G3].
Qed.

Definition link_b (u : rules) (s : yst) (v : bev) : bool :=
  match v with EDetach r => (negb (r_done u) || y_res s) && (negb (r_rest u) || (length (y_in s) =? y_pos s)) | _ => true end.
Lemma link_ok u s v : link_b u s v = true -> Link u s v.
Proof.
  destruct v; try exact (fun _ => I). cbn. rewrite andb_true_iff, !orb_true_iff, !negb_true_iff, Nat.eqb_eq. intros (A & B). split; intros U _; [destruct A as [A|A]|destruct B as [B|B]]; congruence.
Qed.
Definition ydo (u : rules) (s : yst) (c : ycmd) : option yst :=
  let x := y_x s in
  match c with
  | CNew sid h => match x_str x, y_fcur s with
      | None, None => if negb (y_fend s) && negb (existsb (Nat.eqb sid) (y_own s)) then
          Some (Yst (Xst (S (x_got x)) (Some (x_got x, h)) (x_who x) (x_gone x) (x_back x)) (Some sid) (Some sid) false false (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s ++ [sid]) (y_att s) (y_rd s) (y_wr s)) else None
      | _, _ => None end
  | CTake => match x_str x, y_strm s with
      | Some (n, h), Some sid => if negb (r_rest u) || (length (y_in s) =? y_pos s) then match act (x_back x) (KAttach h) with
          | Some (_, b') => Some (Yst (Xst (x_got x) None (x_who x ++ [n]) (x_gone x) b') None (y_fcur s) (y_fsent s) (y_fend s) (Some sid) false (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s ++ [sid]) (y_rd s) (y_wr s))
          | None => None end else None
      | _, _ => None end
  | CBack c => if no_attach c then match act (x_back x) c with
      | Some (v, b') => if link_b u s v then Some (Yst (Xst (x_got x) (x_str x) (x_who x) (x_gone x) b') (y_strm s) (y_fcur s) (y_fsent s) (y_fend s) (bcur_after s v) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s)) else None
      | None => None end else None
  | CRecv z => Some (Yst x (y_strm s) (y_fcur s) (y_fsent s) (y_fend s) (y_bcur s) (y_res s) (y_in s ++ z) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s))
  | CResp => match y_bcur s, b_cur (x_back x), y_res s with
      | Some sid, Some st, false => match s_put st, take1 (meth_of (s_h st)) (skipn (y_pos s) (y_in s)) with
          | _ :: _, Some (t, rest, r) => Some (Yst x (y_strm s) (y_fcur s) (y_fsent s) (y_fend s) (y_bcur s) true (y_in s) (y_pos s + length t)
              (upd (y_ch s) sid (Some (length (y_rd s), r))) (y_out s) (y_own s) (y_att s) (y_rd s ++ [Rd sid (y_pos s, y_pos s + length t) r]) (y_wr s))
          | _, _ => None end
      | _, _, _ => None end
  | CPut o => match y_fcur s, y_fsent s, o with
      | Some sid, false, S _ => match y_ch s sid with
          | Some (m, r) => Some (Yst x (y_strm s) (y_fcur s) true (y_fend s) (y_bcur s) (y_res s) (y_in s) (y_pos s) (upd (y_ch s) sid None) (y_out s + o) (y_own s) (y_att s) (y_rd s) (y_wr s ++ [Wr sid (y_out s, y_out s + o) (Some (m, r))]))
          | None => None end
      | _, _, _ => None end
  | COwn o => match y_fcur s, y_fsent s, o with
      | Some sid, false, S _ => match y_ch s sid with
          | None => Some (Yst x (y_strm s) (y_fcur s) true (y_fend s) (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s + o) (y_own s) (y_att s) (y_rd s) (y_wr s ++ [Wr sid (y_out s, y_out s + o) None]))
          | Some _ => None end
      | _, _, _ => None end
  | CNext => match y_fcur s with
      | Some _ => if negb (r_next u) || y_fsent s then Some (Yst x (y_strm s) None (y_fsent s) (y_fend s) (y_bcur s) (y_res s) (y_in s) (y_pos s) (y_ch s) (y_out s) (y_own s) (y_att s) (y_rd s) (y_wr s)) else None
      | None => None end
  end.
Section DO.
Variables (u : rules) (K : Type) (e : exec K).
(** What a command asks of the client connection. *)
Definition Can (s : yst) (c : ycmd) : Prop := match c with CNew _ h => Decided K e (x_got (y_x s)) h | _ => True end.
Lemma ydo_step s c s' : ydo u s c = Some s' -> Can s c -> ystep u K e s s'.
Proof.
  unfold ydo, Can. destruct c as [sid h| |c|z| |o|o|].
  - destruct (x_str (y_x s)) eqn:Es; [discriminate|]. destruct (y_fcur s) eqn:Ef; [discriminate|]. destruct (_ && _) eqn:G; [|discriminate]. apply andb_true_iff in G as [G1 G2]. apply negb_true_iff in G1, G2.
    intros H Dc. injection H as <-. apply YRead; [exact (XRead K e _ h Es Dc)|reflexivity|exact Ef|exact G1|]. intros I. assert (X : existsb (Nat.eqb sid) (y_own s) = true) by (apply existsb_exists; exists sid; split; [exact I|apply Nat.eqb_refl]). congruence.
  - destruct (x_str (y_x s)) as [[n h]|] eqn:Es; [|discriminate]. destruct (y_strm s) as [sid|] eqn:Em; [|discriminate]. destruct (_ || _) eqn:G; [|discriminate]. destruct (act _ _) as [[v b']|] eqn:A; [|discriminate].
    intros H _. injection H as <-. pose proof (act_step _ _ _ _ A) as B. assert (v = EAttach phi0 h) as ->. { unfold act in A. destruct (b_ph (x_back (y_x s))), (b_cur (x_back (y_x s))), (b_err (x_back (y_x s))); try discriminate A. injection A as <- _. reflexivity. }
    apply (YTake u K e s n h phi0 b' sid Es B Em). intros U. rewrite U in G. apply Nat.eqb_eq. exact G.
  - destruct (no_attach c) eqn:N; [|discriminate]. destruct (act _ _) as [[v b']|] eqn:A; [|discriminate]. destruct (link_b u s v) eqn:L; [|discriminate]. intros H _. injection H as <-.
    exact (YBack u K e s v b' (act_step _ _ _ _ A) (act_quiet _ _ _ _ A N) (link_ok _ _ _ L)).
  - intros H _. injection H as <-. constructor.
  - destruct (y_bcur s) as [sid|] eqn:Eb; [|discriminate]. destruct (b_cur _) as [st|] eqn:Ec; [|discriminate]. destruct (y_res s) eqn:Er; [discriminate|]. destruct (s_put st) as [|z p] eqn:Ep; [discriminate|].
    destruct (take1 _ _) as [[[t rest] r]|] eqn:T; [|discriminate]. intros H _. injection H as <-. destruct (take1_reads _ _ _ _ _ T) as (Ex & Ne & Rs). rewrite <- Eb.
    exact (YResp u K e s sid st true t rest r Eb Ec ltac:(rewrite Ep; discriminate) Er Ex Ne Rs).
  - destruct (y_fcur s) as [sid|] eqn:Ef; [|discriminate]. destruct (y_fsent s) eqn:Es; [discriminate|]. destruct o as [|o]; [discriminate|]. destruct (y_ch s sid) as [[m r]|] eqn:Ec; [|discriminate].
    intros H _. injection H as <-. rewrite <- Ef. exact (YPut u K e s sid m r (S o) Ef Es Ec ltac:(lia)).
  - destruct (y_fcur s) as [sid|] eqn:Ef; [|discriminate]. destruct (y_fsent s) eqn:Es; [discriminate|]. destruct o as [|o]; [discriminate|]. destruct (y_ch s sid) as [[m r]|] eqn:Ec; [discriminate|].
    intros H _. injection H as <-. rewrite <- Ef. exact (YOwn u K e s sid (S o) Ef Es Ec ltac:(lia)).
  - destruct (y_fcur s) as [sid|] eqn:Ef; [|discriminate]. destruct (_ || _) eqn:G; [|discriminate]. intros H _. injection H as <-. apply (YNext u K e s sid Ef). intros U. rewrite U in G. exact G.
Qed.
Fixpoint ygo (s : yst) (cs : list ycmd) : option yst := match cs with [] => Some s | c :: cs' => match ydo u s c with Some s' => ygo s' cs' | None => None end end.
Fixpoint news (n : nat) (cs : list ycmd) : Prop := match cs with [] => True | CNew _ h :: cs' => Decided K e n h /\ news (S n) cs' | _ :: cs' => news n cs' end.
Lemma ygo_run cs : forall s s', yrun u K e s -> ygo s cs = Some s' -> news (x_got (y_x s)) cs -> yrun u K e s'.
Proof.
  induction cs as [|c cs IH]; intros s s' R H N; cbn [ygo] in H; [injection H as <-; exact R|]. destruct (ydo u s c) as [s1|] eqn:E; [|discriminate].
  assert (Cn : Can s c /\ news (x_got (y_x s1)) cs).
  { destruct c; cbn [news Can] in *; (split; [try exact I; exact (proj1 N)|]); try (unfold ydo in E;
      repeat match type of E with match ?x with _ => _ end = _ => destruct x; try discriminate E | (if ?x then _ else _) = _ => destruct x; try discriminate E end; injection E as <-; cbn; first [exact N|exact (proj2 N)]). }
  exact (IH s1 s' (YRS _ _ _ _ _ R (ydo_step _ _ _ E (proj1 Cn))) H (proj2 Cn)).
Qed.
End DO.

(** ** The runs *)
Definition ok_text (body : bytes) : bytes := HapResp.resp_of ["HTTP/1.1 200 OK"; "Content-Length: 2"] body.
Definition T1 : bytes := Eval vm_compute in ok_text (String.list_byte_of_string "hi").
Definition T2 : bytes := Eval vm_compute in ok_text (String.list_byte_of_string "ho").
Definition write_all : list ycmd := map CBack (puts 9 ++ [KSent 200]).
Definition ask (sid : nat) : list ycmd := [CNew sid h_post; CTake] ++ write_all.
Definition answer : list ycmd := [CResp; CPut 40; CBack KDetach; CNext].

Lemma two_posts : exists f, forall u cs s, ygo u ys0 cs = Some s -> news unit f 0 cs = (Decided unit f 0 h_post /\ Decided unit f 1 h_post /\ True) -> yrun u unit f s.
Proof.
  destruct front_post as (f & F). exists f. intros u cs s G N. apply (ygo_run u unit f cs ys0 s (YR0 _ _ _) G). change (x_got (y_x ys0)) with 0. rewrite N. split; [exact (fr_one _ _ _ F)|split; [exact (fr_two _ _ _ F)|exact I]].
Qed.
Lemma t1_ok : exists r, Reads1 true (meth_of h_post) T1 [] r. Proof. destruct (take1 (meth_of h_post) T1) as [[[t z] r]|] eqn:E; [|vm_compute in E; discriminate E]. exists r. pose proof (take1_reads _ _ _ _ _ E) as (_ & _ & R). vm_compute in E. injection E as <- <- _. exact R. Qed.
Lemma t2_ok : exists r, Reads1 true (meth_of h_post) T2 [] r. Proof. destruct (take1 (meth_of h_post) T2) as [[[t z] r]|] eqn:E; [|vm_compute in E; discriminate E]. exists r. pose proof (take1_reads _ _ _ _ _ E) as (_ & _ & R). vm_compute in E. injection E as <- <- _. exact R. Qed.
Lemma served2 s a c : b_log (x_back (y_x s)) = [(phi0, h_post); (phi0, h_post)] -> (exists z, a ++ c = y_in s ++ z) -> (exists r, Reads1 true (meth_of h_post) a [] r) -> (exists r, Reads1 true (meth_of h_post) c [] r) -> Served s [(0, a); (1, c)].
Proof.
  intros El (z & Ez) Ra Rc. split; [reflexivity|]. split; [exists z; cbn; rewrite app_nil_r; exact Ez|]. intros k t x Et Ex. rewrite El in Ex. destruct k as [|[|k]]; cbn in *; try (injection Et as <-; injection Ex as <-; assumption). destruct k; discriminate Et.
Qed.

Definition run_equal : list ycmd := ask 7 ++ [CRecv T1] ++ answer ++ ask 5 ++ [CRecv T1] ++ answer.
Theorem equal_answers : exists f s x0 x1 r, yrun code unit f s /\ Served s [(0, T1); (1, T1)] /\ y_rd s = [x0; x1] /\ rd_val x0 = rd_val x1 /\ rd_at x0 = (0, length T1) /\ rd_at x1 = (length T1, 2 * length T1) /\
  map wr_from (y_wr s) = [Some (0, r); Some (1, r)] /\ fwds 0 (y_x s) = [((0, 0), 0); ((0, 1), 1)] /\ Relayed s 0 0 /\ Relayed s 1 1 /\ ~ Relayed s 0 1 /\ ~ Relayed s 1 0.
Proof.
  destruct two_posts as (f & P). destruct (ygo code ys0 run_equal) as [s|] eqn:E; [|vm_compute in E; discriminate E]. pose proof (P code run_equal s E eq_refl) as R. clear P. exists f, s.
  vm_compute in E. injection E as <-. do 3 eexists. split; [exact R|]. split; [apply served2; [reflexivity|exists []; vm_compute; reflexivity|exact t1_ok|exact t1_ok]|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; [do 2 eexists; split; reflexivity|]. split; [do 2 eexists; split; reflexivity|]. split; intros (x & r' & Ex & Er); injection Ex as <-; discriminate Er.
Qed.

(** The first stream goes before its response was read. *)
Definition run_undone : list ycmd := ask 7 ++ [COwn 40; CBack KDetach; CNext] ++ ask 5 ++ [CRecv T1] ++ [CResp; CPut 40].
Theorem undone : exists f s x r, yrun (Rules false true true) unit f s /\ Served s [(0, T1); (1, T2)] /\ nth_error (y_wr s) 1 = Some x /\ wr_from x = Some (0, r) /\ WrittenFor s 1 1 /\ ReadBy s 0 1 /\
  Reads1 true (meth_of h_post) T1 [] r /\ ~ Reads1 true (meth_of h_post) T2 [] r /\ In ((0, 1), 1) (fwds 0 (y_x s)).
Proof.
  destruct two_posts as (f & P). destruct (ygo (Rules false true true) ys0 run_undone) as [s|] eqn:E; [|vm_compute in E; discriminate E]. pose proof (P _ run_undone s E eq_refl) as R. clear P. exists f, s.
  vm_compute in E. injection E as <-. do 2 eexists. split; [exact R|]. split; [apply served2; [reflexivity|exists T2; vm_compute; reflexivity|exact t1_ok|exact t2_ok]|]. split; [reflexivity|]. split; [reflexivity|].
  split; [eexists; split; reflexivity|]. split; [eexists; split; reflexivity|]. split.
  { split; [vm_compute; reflexivity|]. split; [do 3 eexists; vm_compute; reflexivity|cbn; lia]. }
  split; [intros (X & _); vm_compute in X; discriminate X|right; left; reflexivity].
Qed.

(** The client connection goes on without a response. *)
Definition run_skipped : list ycmd := ask 7 ++ [CNext; CNew 5 h_post; COwn 40].
Theorem skipped : exists f s, yrun (Rules true true false) unit f s /\ length (y_wr s) = 1 /\ WrittenFor s 0 1 /\ ~ WrittenFor s 0 0.
Proof.
  destruct two_posts as (f & P). destruct (ygo (Rules true true false) ys0 run_skipped) as [s|] eqn:E; [|vm_compute in E; discriminate E]. pose proof (P _ run_skipped s E eq_refl) as R. clear P. exists f, s.
  vm_compute in E. injection E as <-. split; [exact R|]. split; [reflexivity|]. split; [eexists; split; reflexivity|]. intros (x & Ex & Es). injection Ex as <-. discriminate Es.
Qed.

(** The server makes [T1] and [T2] for the first message. *)
Definition Twice (s : yst) : Prop := exists x r, nth_error (y_wr s) 1 = Some x /\ wr_from x = Some (1, r) /\ WrittenFor s 1 1 /\ y_in s = concat (map snd [(0, T1); (0, T2)]) /\ Reads1 true (meth_of h_post) T2 [] r.
Ltac twice := do 2 eexists; split; [reflexivity|]; split; [reflexivity|]; split; [eexists; split; reflexivity|]; split; [vm_compute; reflexivity|];
  split; [vm_compute; reflexivity|]; split; [do 3 eexists; vm_compute; reflexivity|cbn; lia].
Definition run_left : list ycmd := ask 7 ++ [CRecv (T1 ++ T2)] ++ answer ++ ask 5 ++ [CResp; CPut 40].
Theorem left_over : (exists f s, yrun (Rules true false true) unit f s /\ Twice s) /\ ygo code ys0 run_left = None.
Proof.
  split; [|vm_compute; reflexivity]. destruct two_posts as (f & P). destruct (ygo (Rules true false true) ys0 run_left) as [s|] eqn:E; [|vm_compute in E; discriminate E]. pose proof (P _ run_left s E eq_refl) as R. clear P. exists f, s.
  vm_compute in E. injection E as <-. split; [exact R|]. twice.
Qed.
Definition run_late : list ycmd := ask 7 ++ [CRecv T1] ++ answer ++ ask 5 ++ [CRecv T2; CResp; CPut 40].
Theorem late_excess : exists f s, yrun code unit f s /\ Twice s.
Proof.
  destruct two_posts as (f & P). destruct (ygo code ys0 run_late) as [s|] eqn:E; [|vm_compute in E; discriminate E]. pose proof (P _ run_late s E eq_refl) as R. clear P. exists f, s.
  vm_compute in E. injection E as <-. split; [exact R|]. twice.
Qed.
