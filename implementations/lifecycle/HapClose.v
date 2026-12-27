(** * IV641 to IV650: why HAProxy writes no response behind one that says "close"

    [HapRespOut.zrun] writes [hap_text ka why r] and leaves [ka] free.  In
    HAProxy 3.5.0 it is the mode of the stream's front end, [h1s->flags]:
    [H1S_F_WANT_KAL] or [H1S_F_WANT_CLO] (IV-O407, read in mux_h1.c):

    - [h1s_new] starts it with [WANT_KAL]; when the request is parsed,
      [h1_set_cli_conn_mode] clears that for "Connection: close" or
      HTTP/1.0;
    - from there on the mode only goes from [WANT_KAL] to [WANT_CLO]:
      [h1_set_cli_conn_mode] again at the response ([option httpclose], no
      length, a front end that stops), [h1_make_eoh] (framing that does not
      fit), [_h1_report_glitch].  Nothing sets [WANT_KAL] again;
    - [h1_make_eoh] first settles the mode and then
      [h1_update_res_conn_value] writes "connection: close" exactly in the
      mode [WANT_CLO] (client and message in HTTP/1.1);
    - [h1s_destroy] leaves the connection idle, for the next request, only
      if the mode is [WANT_KAL]; otherwise it closes it ([h1_close]).  It
      may close it with [WANT_KAL] too.

    The front end and the back end of a stream are two [h1s], each with its
    own mode: [h1_set_cli_conn_mode] never reads the server's.  Here is only
    the front end's; what the server announced is in [rp_close], and no step
    relates the two.

    [hrun s z k a]: a run of [HapRespOut.zrun], with the mode [k] of the
    front end at work ([true]: [WANT_KAL]); [a] is a record of the past, for
    each response written the mode when its header was made.  No step looks
    at [a], nor at a response written before.  [CloseRules.crules] as in [NgxClose].

    Results:
    - [hrun_z]: such a run is one of [zrun];
    - [mode_says] (IV643): a relayed response was written with [ka] the mode
      then;
    - [hap_last] (IV647): a response written in the mode [WANT_CLO] is the
      last one of the client connection.
    Not claimed: that a connection in the mode [WANT_KAL] goes on, or when
    the socket is closed.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
From IVLife Require Import HapSafe HapRelay HapRespOut CloseRules.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Section RUN.
Variables (v : crules) (K : Type) (e : exec K).
Inductive hrun : yst -> bytes -> bool -> list bool -> Prop :=
| HR0 : hrun ys0 [] false []
| HRS s z k a s' t k' : hrun s z k a -> ystep code K e s s' -> length t = y_out s' - y_out s ->
    (forall w m r, y_wr s' = y_wr s ++ [w] -> wr_from w = Some (m, r) -> Out_ok r /\ exists ka why, Said s m why /\ t = hap_text ka why r /\ (c_head v = true -> ka = k)) ->
    (* h1s_destroy: the connection is left for the next request *)
    (c_use v = true -> y_fcur s <> None -> y_fcur s' = None -> y_fend s' = false -> k = true) ->
    (* a new h1s, with the mode its request asks for; otherwise the mode stays or becomes WANT_CLO *)
    (c_down v = true -> k' = true -> k = true \/ (y_fcur s = None /\ y_fcur s' <> None)) ->
    hrun s' (z ++ t) k' (if length (y_wr s') =? length (y_wr s) then a else a ++ [k]).

Theorem hrun_z s z k a : hrun s z k a -> zrun code K e s z.
Proof.
  induction 1 as [|s z k a s' t k' _ IH S L T _ _]; [constructor|]. apply (ZS _ _ _ s z s' t IH S L). intros w m r E F. destruct (T w m r E F) as (O & ka & why & Sd & Et & _). split; [exact O|]. exists ka, why. auto.
Qed.
Lemma wr_same (l : list wr) x : (length (l ++ [x]) =? length l) = false.
Proof. apply Nat.eqb_neq. rewrite length_app. cbn. lia. Qed.
Theorem mode_len s z k a : hrun s z k a -> length a = length (y_wr s).
Proof.
  induction 1 as [|s z k a s' t k' _ IH S _ _ _ _]; [reflexivity|]. destruct (step_out _ _ _ _ _ S) as (_ & [(E & _)|(w & E & _)]); rewrite E.
  - rewrite Nat.eqb_refl. exact IH.
  - rewrite wr_same, !length_app, IH. reflexivity.
Qed.

(** *** IV643: the text at a place, with the mode *)
Lemma place_app z t p : snd p <= length z -> at_place (z ++ t) p = at_place z p.
Proof.
  intros L. unfold at_place. rewrite skipn_app, firstn_app, length_skipn. replace (snd p - fst p - (length z - fst p)) with 0 by lia. cbn [firstn]. apply app_nil_r.
Qed.
Theorem mode_says s z k a i w m r : hrun s z k a -> nth_error (y_wr s) i = Some w -> wr_from w = Some (m, r) ->
  exists k0 ka why, nth_error a i = Some k0 /\ Said s m why /\ at_place z (wr_at w) = hap_text ka why r /\ (c_head v = true -> ka = k0).
Proof.
  intros R. induction R as [|s z k a s' t k' R IH S L T U D]; intros E F; [destruct i; discriminate E|]. pose proof (hrun_z _ _ _ _ R) as Rz. pose proof (z_len _ _ _ _ _ Rz) as Lz. pose proof (mode_len _ _ _ _ R) as La.
  destruct (step_out _ _ _ _ _ S) as (_ & [(Ew & _)|(w' & Ew & At & Lt)]); rewrite Ew in *.
  - rewrite Nat.eqb_refl. rewrite place_app by exact (proj1 (z_at _ _ _ _ _ _ _ _ _ Rz E F)). destruct (IH E F) as (k0 & ka & why & Ek & Sd & Rest). exists k0, ka, why. split; [exact Ek|split; [eapply said_grows; [exact S|exact Sd]|exact Rest]].
  - rewrite wr_same. destruct (snoc_inv _ _ _ _ E) as [E'|(-> & ->)].
    + rewrite place_app by exact (proj1 (z_at _ _ _ _ _ _ _ _ _ Rz E' F)). destruct (IH E' F) as (k0 & ka & why & Ek & Sd & Rest). exists k0, ka, why. split; [|split; [eapply said_grows; [exact S|exact Sd]|exact Rest]]. rewrite nth_error_app1 by (apply nth_error_Some; congruence). exact Ek.
    + destruct (T w' m r eq_refl F) as (_ & ka & why & Sd & Et & Hk). exists k, ka, why. split; [rewrite <- La, nth_error_app2, Nat.sub_diag by lia; reflexivity|]. split; [eapply said_grows; [exact S|exact Sd]|]. split; [|exact Hk].
      rewrite At, <- Et. unfold at_place. cbn [fst snd]. rewrite skipn_app, <- Lz, skipn_all, Nat.sub_diag. cbn [app skipn]. apply firstn_all2. lia.
Qed.

(** *** IV646, IV647 *)
Lemma last_mode s z k a i : c_down v = true -> c_use v = true -> hrun s z k a -> nth_error a i = Some false ->
  S i = length a /\ ((y_fcur s <> None /\ y_fsent s = true /\ k = false) \/ (y_fcur s = None /\ y_fend s = true)).
Proof.
  intros V1 V2 R. revert i. induction R as [|s z k a s' t k' R IH St L T U D]; intros i E; [destruct i; discriminate E|]. specialize (U V2). specialize (D V1). clear T L V1 V2.
  assert (Low : k = false -> y_fcur s <> None -> k' = false) by (intros -> Fc; destruct k'; [destruct (D eq_refl) as [X|(X & _)]; congruence|reflexivity]).
  destruct St; cbn [y_wr y_fcur y_fsent y_fend] in *; rewrite ?Nat.eqb_refl, ?wr_same in E |- *.
  all: try (destruct (IH i E) as (La & [(Fc & Fs & Kf)|(Fc & Fe)]); (split; [exact La|]); try congruence; first [left; repeat split; auto; fail|right; split; auto; fail|right; split; [reflexivity|]; destruct (y_fend s); [reflexivity|]; rewrite (U Fc eq_refl eq_refl) in Kf; discriminate Kf]).
  all: destruct (snoc_inv _ _ _ _ E) as [E'|(-> & Kf)]; [destruct (IH i E') as (_ & [(_ & Fs & _)|(Fc & _)]); congruence|]; split; [rewrite length_app; cbn; lia|]; left; split; [congruence|]; split; [reflexivity|]; apply Low; congruence.
Qed.
Theorem hap_last s z k a i : c_down v = true -> c_use v = true -> hrun s z k a -> nth_error a i = Some false -> S i = length (y_wr s).
Proof. intros V1 V2 R E. rewrite <- (mode_len _ _ _ _ R). exact (proj1 (last_mode _ _ _ _ _ V1 V2 R E)). Qed.
End RUN.
