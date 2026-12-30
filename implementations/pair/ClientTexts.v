(** * IV1214, IV1215 (file ClientTexts): a client of HF reads the text of a
      response

    [NgxOrigin.resp_text m r] is the text that nginx writes for a request of
    the method [m].  Here a client with the rules of RFC 9112
    ([HFClientRead.ClientSays]) reads it, in either role and however the
    connection stands:

    - [read_whole] (IV1214): if the whole text is there, whatever comes
      behind it, the client reads a response, with that code, and what is
      left is exactly what is behind the text;
    - [read_part] (IV1215): of a proper front part it reads no response, and
      it does not refuse it.  It waits, or, when the connection is at its
      end, calls it incomplete.  And if it has read the head, the code in it
      is the one that was written ([part_code]).

    [Text m w code]: what is needed of a text for this; [resp_reads] and
    [hundred_reads] show it of the texts of nginx.  No premise is on the
    client but its rules, and no connection is here.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Response RRole H1Ser RSer HFContext HFOctets HFWaits HFServerRead HFClientRead HFAssoc.
From FvHttp Require DowngradeAgree Cache ReqFwdSp.
From DMCommon Require Import MsgText.
From DMNginx Require NgxSide NgxOrigin.
From DMJoint Require RespHead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation len := List.length.
Module O := DMNginx.NgxOrigin.
Module RH := DMJoint.RespHead.

(** ** What a text is *)
(** Strict rules read it, with anything behind it, and it says its own end. *)
Definition Text (m w : bytes) (code : nat) : Prop := w <> [] /\ tunnel m code = false /\ exists r c hd fs why b, w = hd ++ b /\ (forall z, RHead rstrict (hd ++ z) (1, 1) code why fs z) /\ rsp_status r = code /\ forall eof y, Resp rstrict eof m (w ++ y) r y c.

Section MESSAGE.
Variables (m : bytes) (code : nat) (why : bytes) (fs : list field) (b : bytes).
Hypotheses (Hc : 100 <= code < 600) (Hw : reason_good why = true) (Hf : forallb field_ok fs = true) (Hte : field_values s_transfer_encoding fs = [])
  (Tn : tunnel m code = false) (Hb : if no_body m code then b = [] else field_values s_content_length fs <> [] /\ cl_ok fs b = true).
Lemma head_strict z : RHead rstrict (head_text code why fs ++ z) (1, 1) code why fs z.
Proof.
  unfold reason_good in Hw. apply andb_true_iff in Hw as [Hr Htr]. apply matchb_spec in Hr. apply bytes_eqb_eq in Htr. destruct (st_bytes_ok code ltac:(lia)) as [Hs Hsv].
  assert (Hv : matches HTTP_version s_HTTP11) by (apply matchb_spec; reflexivity).
  pose proof (SL_strict rstrict s_HTTP11 (st_bytes code) why Hv Hs Hr) as HSL. rewrite Hsv, Htr in HSL. change (version_of s_HTTP11) with (1, 1) in HSL.
  assert (E : head_text code why fs ++ z = (s_HTTP11 ++ SP :: st_bytes code ++ SP :: why) ++ CR :: LF :: (flat_map DowngradeAgree.lf fs ++ CRLF_b ++ z)).
  { unfold head_text. change field_line with ReqFwdSp.ser_field_sp; rewrite (flat_map_ext _ _ ReqFwdSp.ser_field_sp_lf fs). repeat (cbn [app]; repeat rewrite <- app_assoc). reflexivity. }
  rewrite E. eapply RH_intro; [|exact HSL|exact (DowngradeAgree.ser_fields_sp_ok fs None [] true z eq_refl Hf)].
  apply pline_strict. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_version Hv)|]. constructor; [reflexivity|]. apply Forall_app. split; [exact (alpha_ok_sound _ _ _ lff_status Hs)|].
  constructor; [reflexivity|exact (alpha_ok_sound _ _ _ lff_reason Hr)].
Qed.
Theorem message_text : Text m (msg_text code why fs b) code.
Proof.
  split; [discriminate|]. split; [exact Tn|]. exists (mkResponse (1, 1) code why fs b []), (if persistent 1 fs then CKeep else CClose), (head_text code why fs), fs, why, b. split; [apply text_head|]. split; [exact head_strict|]. split; [reflexivity|].
  intros eof y. rewrite text_head, <- app_assoc. pose proof (head_strict (b ++ y)) as HH. destruct (no_body m code) eqn:Nb.
  - rewrite Hb in *. eapply Rs_intro; [exact HH|reflexivity|apply RB_nobody; assumption|]. cbn. destruct (persistent 1 fs); [right; auto|left; reflexivity].
  - destruct Hb as (Ne & Cl). eapply Rs_intro; [exact HH|reflexivity| |].
    + apply RB_framed; auto. exact (cl_body fs b y Hte Cl).
    + cbn. destruct (persistent 1 fs); [right; auto|left; reflexivity].
Qed.
End MESSAGE.

(** ** The texts of nginx *)
Lemma others_none nm l : (nm = s_content_length \/ nm = s_transfer_encoding) -> forallb O.other_field l = true -> field_values nm l = [].
Proof.
  intros N H. unfold field_values. induction l as [|f l IH]; [reflexivity|]. cbn [forallb] in H. apply andb_true_iff in H as (A & H). unfold O.other_field in A. rewrite !andb_true_iff, !negb_true_iff in A. destruct A as (((_ & A1) & A2) & _).
  cbn [filter]. destruct N as [-> | ->]; [rewrite A1|rewrite A2]; exact (IH H).
Qed.
Lemma none_of_te r : O.resp_ok r -> field_values s_transfer_encoding (O.resp_fields r) = [].
Proof.
  intros [_ _ _ A B C]. unfold O.resp_fields. rewrite !Cache.field_values_app, (others_none s_transfer_encoding _ ltac:(auto) A), (others_none s_transfer_encoding _ ltac:(auto) B), (others_none s_transfer_encoding _ ltac:(auto) C). unfold O.len_field. destruct (O.no_body (O.r_code r)); reflexivity.
Qed.
Lemma length_said r : O.resp_ok r -> field_values s_content_length (O.resp_fields r) = map snd (O.len_field r).
Proof.
  intros [_ _ _ A B C]. unfold O.resp_fields. rewrite !Cache.field_values_app, (others_none s_content_length _ ltac:(auto) A), (others_none s_content_length _ ltac:(auto) B), (others_none s_content_length _ ltac:(auto) C). unfold O.len_field. destruct (O.no_body (O.r_code r)); reflexivity.
Qed.
Lemma bodyless m r : O.resp_ok r -> no_body m (O.r_code r) = bytes_eqb m s_HEAD || O.no_body (O.r_code r).
Proof.
  intros [[L _] _ _ _ _ _]. unfold no_body, O.no_body. replace (O.r_code r <? 200) with false by (symmetry; apply Nat.ltb_ge; exact L). rewrite andb_false_r, orb_false_r, <- orb_assoc. reflexivity.
Qed.
Theorem resp_reads m r : O.resp_ok r -> tunnel m (O.r_code r) = false -> Text m (O.resp_text m r) (O.r_code r).
Proof.
  intros Ok Tn. pose proof (O.ro_code _ Ok) as Bc. unfold O.resp_text. apply message_text; [lia|exact (O.ro_why _ Ok)| |exact (none_of_te r Ok)|exact Tn|].
  - pose proof (RH.fields_good r Ok) as G. rewrite Forall_forall in G. apply forallb_forall. exact G.
  - rewrite (bodyless m r Ok). unfold O.resp_body. destruct (bytes_eqb m s_HEAD || O.no_body (O.r_code r)) eqn:Q; [reflexivity|]. apply orb_false_iff in Q as (_ & Q).
    unfold cl_ok. rewrite (length_said r Ok). unfold O.len_field. rewrite Q. cbn [map snd]. split; [discriminate|]. destruct (dec_ok (len (O.r_body r))) as (D1 & D2). rewrite D2, Nat.eqb_refl, andb_true_r. apply matchb_spec. exact D1.
Qed.
Theorem hundred_reads m : Text m NgxSide.s100 100.
Proof.
  assert (E : NgxSide.s100 = msg_text 100 [x43; x6f; x6e; x74; x69; x6e; x75; x65] [] []) by (vm_compute; reflexivity). rewrite E.
  assert (Nb : no_body m 100 = true) by (unfold no_body; rewrite orb_comm; destruct (bytes_eqb m s_HEAD); reflexivity).
  apply message_text; [lia|reflexivity|reflexivity|reflexivity|unfold tunnel; cbn; rewrite !andb_false_r; reflexivity|rewrite Nb; reflexivity].
Qed.

(** ** The client *)
Lemma tunnel_only p eof m x r y : Resp p eof m x r y CTunnel -> tunnel m (rsp_status r) = true.
Proof. intros H. inversion H; subst. cbn [rsp_status]. match goal with HB : RBody _ _ _ _ _ _ _ _ _ _ ?c0, HC : conn_ok ?c0 _ _ _ |- _ => assert (Q : c0 = CTunnel) by (destruct c0; cbn in HC; [destruct HC as [HC|(HC & _)]; discriminate HC|discriminate HC|reflexivity]); subst c0; inversion HB; subst; try assumption end.
  all: match goal with Q : (if ?f then _ else _) = CTunnel |- _ => destruct f; discriminate Q end. Qed.
Section CLIENT.
Variables (ro : rrole) (e : ending) (m w : bytes) (code : nat).
Hypothesis T : Text m w code.
Lemma head_one x minor st rs fs x1 hd why fs0 b : RHead rlenient x (1, minor) st rs fs x1 -> (forall z, RHead rstrict (hd ++ z) (1, 1) code why fs0 z) -> x = hd ++ b -> st = code /\ minor = 1 /\ x1 = b /\ fs_sim fs fs0.
Proof.
  intros H H0 ->. specialize (H0 b). apply (RHead_mono _ _ (rprofile_le_lenient _)) in H0.
  destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H (S (len (hd ++ b)))) as (f1 & E1 & V1); [lia|]. destruct (rhead_exec_complete rlenient _ _ _ _ _ _ H0 (S (len (hd ++ b)))) as (f2 & E2 & V2); [lia|]. rewrite E1 in E2. injection E2 as <- <- <- <- <-.
  repeat split; auto. exact (fs_sim_trans _ _ _ V1 (fs_sim_sym _ _ V2)).
Qed.
(** IV1214 *)
Theorem read_whole y v : ClientSays ro e m (w ++ y) v -> exists r c, v = CRead r y c /\ rsp_status r = code /\ c <> CTunnel.
Proof.
  destruct T as (_ & Tn & r0 & c0 & _ & _ & _ & _ & _ & _ & St & Rd). intros H. pose proof (Rd (finished e) y) as R0.
  destruct (complete_read ro e m (w ++ y) v) as (r & x' & c & ->); [|exact H|].
  - exists r0, y, c0. exact (Resp_mono _ _ (rprofile_le_strict_floor ro) _ _ _ _ _ _ R0).
  - inversion H; subst. match goal with X0 : Resp rlenient _ _ _ _ _ _ |- _ => pose proof X0 as X; destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ X0 R0) as (Q & ->) end. assert (St' : rsp_status r = rsp_status r0) by exact (proj1 (proj2 Q)). exists r, c. split; [reflexivity|]. split; [congruence|]. intros ->. apply tunnel_only in X. congruence.
Qed.
(** IV1215 *)
Theorem read_part x y v : w = x ++ y -> x <> [] -> y <> [] -> ClientSays ro e m x v -> v = CWait \/ v = CIncomplete.
Proof.
  destruct T as (_ & _ & r0 & c0 & _ & _ & _ & _ & _ & _ & _ & Rd). intros Ew Nx Ny H. pose proof (Rd false []) as R0. rewrite app_nil_r, Ew in R0. pose proof (Resp_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ R0) as RL.
  assert (NR : RAllowed ro false m x RReject -> False).
  { intros A. apply A. exists y, false, r0, [], c0. split; [exact (Resp_mono _ _ (rprofile_le_strict_floor ro) _ _ _ _ _ _ R0)|discriminate]. }
  inversion H as [r x' c R|A _|A _ _|_ _ _ _|_ _ _|_ E]; subst; auto; try (destruct (NR A)); [|contradiction]. exfalso.
  assert (Cut : (exists u, x = u ++ x' /\ RspOctets rlenient m u r c) \/ ByClose rlenient m x r).
  { destruct (finished e); [apply rsp_octets_or_close in R as [Q|(Q & _)]; auto|left; apply rsp_octets; exact R]. }
  destruct Cut as [(u & -> & U)|(minor & st & rs & fs & h & Hh & Ex & Nh & _ & Tn & Nb & Fr)].
  - pose proof (proj2 (U false) (x' ++ y)) as R1. rewrite app_assoc in R1. destruct (resp_unique _ _ _ _ _ _ _ _ _ _ _ R1 RL) as (_ & Q). apply app_eq_nil in Q as (_ & Q). contradiction.
  - destruct (rhead_cut _ _ _ _ _ _ _ Hh) as (u & Eu & _ & Hu). refine (byclose_only m (x ++ y) (mkResponse (1, minor) st rs fs (rsp_body r ++ y) []) r0 [] c0 _ RL).
    exists minor, st, rs, fs, h. cbn [rsp_body]. split; [rewrite Eu, <- app_assoc; apply Hu|]. split; [rewrite Ex at 1; rewrite <- app_assoc; reflexivity|]. auto 6.
Qed.
(** So it has one to give up only when the line has ended. *)
Theorem part_ended x y : w = x ++ y -> ClientSays ro e m x CIncomplete -> e <> EOpen.
Proof.
  destruct T as (_ & _ & r0 & c0 & _ & _ & _ & _ & _ & _ & _ & Rd). intros Ew H. pose proof (Rd false []) as R0. rewrite app_nil_r, Ew in R0. inversion H as [|A _|A _ _|N _ _ _| |]; subst; [|exact N].
  exfalso. apply A. exists y, false, r0, [], c0. split; [exact (Resp_mono _ _ (rprofile_le_strict_floor ro) _ _ _ _ _ _ R0)|discriminate].
Qed.
Theorem part_code x y minor st rs fs x1 : w ++ y = x -> RHead rlenient x (1, minor) st rs fs x1 -> st = code.
Proof.
  destruct T as (_ & _ & _ & _ & hd & fs0 & why & b & Ew & Hd & _). intros <- H. exact (proj1 (head_one _ _ _ _ _ _ hd why fs0 (b ++ y) H Hd ltac:(rewrite Ew, <- app_assoc; reflexivity))).
Qed.
Theorem front_code x y minor st rs fs x1 : w = x ++ y -> RHead rlenient x (1, minor) st rs fs x1 -> st = code.
Proof.
  intros Ew H. destruct (rhead_cut _ _ _ _ _ _ _ H) as (u & Eu & _ & Hu). apply (part_code (x ++ y) [] minor st rs fs (x1 ++ y)); [rewrite app_nil_r; exact Ew|]. rewrite Eu, <- app_assoc. apply Hu.
Qed.
End CLIENT.
(** It has nothing to refuse while nothing came. *)
Lemma empty_not_refused ro e m : ~ ClientSays ro e m [] CRefuse.
Proof.
  destruct (hundred_reads m) as (_ & _ & r0 & c0 & _ & _ & _ & _ & _ & _ & _ & Rd). intros H. inversion H as [|A _| | | |]; subst. apply A. exists NgxSide.s100, false, r0, [], c0. split; [|discriminate].
  pose proof (Rd false []) as R0. rewrite app_nil_r in R0. exact (Resp_mono _ _ (rprofile_le_strict_floor ro) _ _ _ _ _ _ R0).
Qed.
(** Which codes are final. *)
Lemma final_code up code : 200 <= code -> interim_up up code = false.
Proof. intros L. unfold interim_up, interim. replace (code <? 200) with false by (symmetry; apply Nat.ltb_ge; exact L). rewrite andb_false_r. cbn. replace (code =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). apply andb_false_r. Qed.
Lemma hundred_interim up : interim_up up 100 = true. Proof. reflexivity. Qed.
