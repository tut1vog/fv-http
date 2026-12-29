(** * DELTA07: what nginx tells of its client connection

    [ngx_says] reads facts off a state of [NgxSide].  A request is number
    [n] of the connection when [n] requests were read whole before it.
    Places are octets of the connection from its first one: the buffer's own
    places are shifted ([shift]).

    - [side_grows], [answer_grows]: along a step the facts only grow;
    - [side_text], [answer_text]: what was written, what is in the output and
      what waits in the filters are, in this order, the texts of the
      responses, those that were cut included.
    No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar.
From FvNgxBridge Require Import IVNgxSemCall IVNgxSemRun IVNgxSemObs IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose.
From DMNginx Require Import NgxSide.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(** ** Places *)
Section PLACES.
Variable K0 : list Z.
(** The place, on the connection, of the first octet of the buffer of a
    request that began in [bg] when [tb] had been read. *)
Definition shift (bg : cst) (tb : list Z) : Z := (Z.of_nat (length tb) - Z.of_nat (length (got (c_ph bg))) - Z.of_nat (length K0))%Z.
Definition starts_at (s : cst) : Z := match c_ph s with PLine c => CL.c_pos c | _ => 0%Z end.
(** The requests of a state, whole or not, as (where it began, what was read then). *)
Definition begun (s : st) : list (cst * list Z) :=
  map (fun l => (l_beg l, l_tb l)) (s_lives s) ++ match s_cur s with Some o => if o_left o then [(o_beg o, o_tb o)] else [] | None => [] end.
Definition texts (E : list out_ev) : bytes := concat (map e_text E).

Definition rq (n : nat) : msg := Msg Down Into n.
Definition rs (n : nat) : msg := Msg Down Outof n.
Definition use_of (h : how) : use := match h with Processed => Taken | Discarded => Dropped end.

Inductive ngx_says (s : st) : fact -> Prop :=
| SayBegin n bg tb : nth_error (begun s) n = Some (bg, tb) -> ngx_says s (Begins (rq n) (Z.to_nat (shift bg tb + starts_at bg)))
| SayEnd n l : nth_error (s_lives s) n = Some l -> ngx_says s (Ends (rq n) (Z.to_nat (shift (l_beg l) (l_tb l) + stands (l_end l))))
| SayRead n : n <= length (s_got s) -> ngx_says s (Passed Down Into n)
| SayWrote n : n <= length (s_wire s) -> ngx_says s (Passed Down Outof n)
| SayResp m e : nth_error (s_resp s) m = Some e -> ngx_says s (Begins (rs m) (length (texts (firstn m (s_resp s)))))
| SayRespEnd m e : nth_error (s_resp s) m = Some e -> e_upto e = Whole -> ngx_says s (Ends (rs m) (length (texts (firstn (S m) (s_resp s)))))
| SayKind m e : nth_error (s_resp s) m = Some e -> ngx_says s (IsKind (rs m) (if e_final e then Final else Interim))
| SayAnswers m e : nth_error (s_resp s) m = Some e -> ngx_says s (Answers (rs m) (rq (e_no e)))
| SayUsed n h a b bg tb : In (Took n h a b) (s_octs s) -> nth_error (begun s) n = Some (bg, tb) -> ngx_says s (Used (rq n) (use_of h) (Z.to_nat (shift bg tb + a)) (Z.to_nat (shift bg tb + b)))
| SayKept n : In (Kept n) (s_octs s) -> ngx_says s (GoesOn Down n)
| SayShut : In Closed (s_octs s) -> ngx_says s (Shut Down).

(** The state only adds to these. *)
Record Onward (s s' : st) : Prop := mkOnward {
  on_begun : More (begun s) (begun s'); on_lives : More (s_lives s) (s_lives s'); on_got : More (s_got s) (s_got s'); on_wire : More (s_wire s) (s_wire s');
  on_octs : More (s_octs s) (s_octs s');
  (* the last response may still get more text, if it is open *)
  on_resp : forall m e, nth_error (s_resp s) m = Some e -> texts (firstn m (s_resp s')) = texts (firstn m (s_resp s)) /\
    exists e', nth_error (s_resp s') m = Some e' /\ e_no e' = e_no e /\ e_final e' = e_final e /\ (e_upto e = Whole -> e' = e) }.
Lemma resp_more s s' : More (s_resp s) (s_resp s') -> forall m e, nth_error (s_resp s) m = Some e -> texts (firstn m (s_resp s')) = texts (firstn m (s_resp s)) /\
    exists e', nth_error (s_resp s') m = Some e' /\ e_no e' = e_no e /\ e_final e' = e_final e /\ (e_upto e = Whole -> e' = e).
Proof.
  intros M m e E. split; [|exists e; split; [exact (more_nth _ _ _ _ M E)|auto]]. destruct M as (x & ->). rewrite firstn_app. assert (L : m < length (s_resp s)) by (apply nth_error_Some; congruence).
  replace (m - length (s_resp s)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.
Lemma firstn_snoc {T : Type} (l : list T) m e : nth_error l m = Some e -> firstn (S m) l = firstn m l ++ [e].
Proof. revert l. induction m as [|m IH]; intros [|x l] E; try discriminate E; cbn in *; [injection E as ->; reflexivity|]. rewrite <- (IH l E). reflexivity. Qed.
Theorem onward_grows s s' f : Onward s s' -> ngx_says s f -> ngx_says s' f.
Proof.
  intros [B L G W O R] X. destruct X as [n bg tb E|n l E|n E|n E|m e E|m e E Q|m e E|m e E|n h a b bg tb I E|n I|I].
  - exact (SayBegin s' _ _ _ (more_nth _ _ _ _ B E)).
  - exact (SayEnd s' _ _ (more_nth _ _ _ _ L E)).
  - apply SayRead. pose proof (more_len _ _ G). lia.
  - apply SayWrote. pose proof (more_len _ _ W). lia.
  - destruct (R _ _ E) as (T & e' & E' & _). rewrite <- T. exact (SayResp s' _ _ E').
  - destruct (R _ _ E) as (T & e' & E' & _ & _ & Q'). rewrite (Q' Q) in E'.
    replace (texts (firstn (S m) (s_resp s))) with (texts (firstn (S m) (s_resp s'))); [exact (SayRespEnd s' _ _ E' Q)|].
    rewrite (firstn_snoc _ _ _ E), (firstn_snoc _ _ _ E'). unfold texts in *. rewrite !map_app, !concat_app, T. reflexivity.
  - destruct (R _ _ E) as (_ & e' & E' & _ & F & _). rewrite <- F. exact (SayKind s' _ _ E').
  - destruct (R _ _ E) as (_ & e' & E' & F & _). rewrite <- F. exact (SayAnswers s' _ _ E').
  - exact (SayUsed s' _ _ _ _ _ _ (more_in _ _ _ O I) (more_nth _ _ _ _ B E)).
  - exact (SayKept s' _ (more_in _ _ _ O I)).
  - exact (SayShut s' (more_in _ _ _ O I)).
Qed.
End PLACES.

(** ** The steps *)
Lemma more_nil {T : Type} (l : list T) : More l (l ++ []). Proof. exists []. reflexivity. Qed.
Local Hint Resolve more_refl more_app more_nil : core.
Lemma side_onward cd s s' : side cd s s' -> Onward s s'.
Proof.
  intros S. destruct S; (split; [unfold begun|..|apply resp_more]); cbn [s_cur s_lives s_got s_wire s_octs s_resp o_left o_beg o_tb]; rewrite ?app_nil_r; auto.
  rewrite map_app. auto.
Qed.
Lemma answer_onward h b u s s' : answer h b u s s' -> Onward s s'.
Proof. intros S. destruct S; (split; [unfold begun|..|apply resp_more]); cbn [s_cur s_lives s_got s_wire s_octs s_resp o_left o_beg o_tb]; auto. Qed.
Theorem side_grows cd s s' f : side cd s s' -> ngx_says (cd_mem cd) s f -> ngx_says (cd_mem cd) s' f.
Proof. intros S. exact (onward_grows _ _ _ _ (side_onward _ _ _ S)). Qed.
Theorem answer_grows K0 h b u s s' f : answer h b u s s' -> ngx_says K0 s f -> ngx_says K0 s' f.
Proof. intros S. exact (onward_grows _ _ _ _ (answer_onward _ _ _ _ _ S)). Qed.

(** ** The octets written are the texts, in order *)
Definition waits (s : st) : bytes := s_out s ++ match s_cur s with Some o => o_rest o | None => [] end.
Definition Text (s : st) : Prop := texts (s_resp s) = s_wire s ++ waits s /\ match s_cur s with Some o => o_sent o = false -> waits s = [] | None => waits s = [] end.
Lemma texts_app a b : texts (a ++ b) = texts a ++ texts b. Proof. unfold texts. rewrite map_app. apply concat_app. Qed.
Lemma text0 : Text s0. Proof. split; reflexivity. Qed.
Theorem side_text cd s s' : side cd s s' -> Text s -> Text s'.
Proof.
  intros S (T & W). unfold Text, waits in *. destruct S; cbn [s_cur s_out s_wire s_resp o_rest o_sent o_c] in *; auto.
  - specialize (W H0). split; [|auto]. rewrite texts_app, T, W, !app_nil_r. reflexivity.
  - split; [rewrite T, <- !app_assoc; reflexivity|]. intros Q. specialize (W Q). rewrite <- app_assoc. exact W.
  - split; [rewrite T, <- !app_assoc; reflexivity|]. intros Q. specialize (W Q). rewrite <- app_assoc in W. apply app_eq_nil in W. tauto.
Qed.
Theorem answer_text h b u s s' : answer h b u s s' -> Text s -> Text s'.
Proof.
  intros S (T & W). unfold Text, waits in *. destruct S. subst a. cbn [s_cur s_out s_wire s_resp o_rest o_sent] in *. specialize (W eq_refl). rewrite app_nil_r in W. subst out. rewrite texts_app, T, !app_nil_r. split; [|discriminate].
  unfold texts. cbn. rewrite app_nil_r. reflexivity.
Qed.
