(** * HS467: what the corrected statements rest on (F208–F213)

    The HS-V-A review asked for five corrections to what HS-V-A's reports
    claim.  Four of them are claims about the projection itself, and this
    file proves them rather than leaving them as prose:

    - F209: the request spans are cut from the octets the client has
      decided on ([c_out] ++ [c_left]), so the last span may reach past
      what has actually been written ([qspan_past_out]).  SD-II's answer
      allows a writer's record to hold a decided but not fully written
      message; the obligation it adds, that the reader's intervals lie
      within [c_out], is HS's, and until it is discharged the positive
      results stay on runs with [c_left k = []].
    - F210: [took_prefix] stops at the first entry that is not a [Took],
      so a complete read after an [Idled] or a [Refused] does not enter
      [ir_of] ([late_took_dropped]).  HS465's table said the request side
      was faithful without qualification; it is faithful for what enters
      the projection, and complete only under [NoLateTook].
    - F212: HF itself separates a response about a request from one about
      the connection ([refused_is_asked]), and a response recorded for
      request [i] keeps that request's instance list non-empty
      ([inst_at_some]), which is exactly the premise HS462's
      [idle_record_breaks_lrespi] needs to fail.  So a [Refused] does not
      by itself turn the verdict: the report's claim was too strong.
    - F213: an early response not yet in [s_said] is a group of its own
      ([pre_group_beyond]), which the [ig] of HS459 does not record.  So
      [s_pre s = []] is a real condition of the completeness reading, not
      a premise of [conn_projection], which is why the report's condition
      table was wrong in listing it there.

    F208, the one correction that needs new projection work rather than a
    corrected statement, is HS468–HS470's. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun HFSeq HFServerConn HFClientConn HSJoint HSProjReq.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

Import RHccI.

(** ** F212: a response recorded for a request is that request's *)

Theorem inst_at_some (g : list (span * option nat)) sp i : In (sp, Some i) g -> inst_at g i <> [].
Proof.
  intros I E.
  assert (M : In sp (inst_at g i)).
  { unfold inst_at. apply in_map_iff. exists (sp, Some i). split; [reflexivity|].
    apply filter_In. split; [exact I|cbn; apply Nat.eqb_refl]. }
  rewrite E in M. exact M.
Qed.

(** HF's own separation of the two sources: a refusal answers a request,
    an idle timeout answers no request. *)
Theorem refused_is_asked st m x : asked (Refused st m) = true /\ asked (Idled x) = false.
Proof. split; reflexivity. Qed.

(** ** F210: a complete read after another entry does not enter [ir_of] *)

Theorem late_took_dropped m st q :
  took_prefix [Idled m; Took q] = [] /\ took_prefix [Refused st m; Took q] = [] /\
  nth_error [Idled m; Took q] 1 = Some (Took q).
Proof. split; [reflexivity|split; reflexivity]. Qed.

(** ** F213: an early response is a group the projection does not record *)

Theorem pre_group_beyond s : s_pre s <> [] -> length (s_said s) = s_done s ->
  nth_error (vgroups s) (s_done s) = Some (map fst (s_pre s)).
Proof.
  intros N L. unfold vgroups. destruct (s_pre s) as [|p t] eqn:E; [congruence|].
  rewrite <- L, nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** ** F209: the spans reach the end of what the client has decided *)

Theorem spans_reach_unsent qs v : Texts qs v -> ncut v (length qs) = length v.
Proof.
  intros T. destruct (texts_ncut qs v T (length qs) (Nat.le_refl _)) as (u & w & E & _ & Tw & N).
  rewrite skipn_all in Tw. destruct w as [|b w']; [|inversion Tw].
  rewrite N, E, length_app. cbn [length]. lia.
Qed.

Corollary qspan_past_out k : Texts (c_sent k) (c_out k ++ c_left k) -> c_left k <> [] ->
  length (c_out k) < ncut (c_out k ++ c_left k) (length (c_sent k)).
Proof.
  intros T N. rewrite (spans_reach_unsent _ _ T), length_app.
  destruct (c_left k) as [|b l]; [congruence|cbn [length]; lia].
Qed.
