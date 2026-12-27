(** * HS481–HS482: every interval lies in the octets actually on the wire

    F209: [HSProjReq.qspan] cuts [c_out k ++ c_left k], the octets the
    client has written **and** those it has decided on but not yet sent,
    so a request's interval can reach past what the server could possibly
    have read ([HSProjFix.qspan_past_out]).  SD-II's answer was that the
    writer's record may hold a message it has decided on, and that the
    projection then owes a separate proof: every interval of the reader's
    side, and of the writer's side on the runs HS-V-B uses, lies inside
    [c_out].  That is what this file proves.

    - the reader's side needs no condition: a read interval is cut from
      [s_all s], the octets the server has received, and those are a
      prefix of [c_out k] on any joint run ([ir_in_out]);
    - the writer's side holds where everything decided has been sent
      ([iw_in_out], premise [c_left k = []]), and in general only with
      the unsent octets counted in ([iw_in_written]).

    The gap between the two writer's bounds is exactly the one F209
    reported; it is not closed here, it is delimited. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSFixed HSHccFix HSProjReq.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** ** HS481: the reader's intervals *)

Theorem ir_in_out c d k s j sp q' : JRun c d jfresh (k, s) ->
  nth_error (ir_of k s) j = Some (sp, q') -> snd sp <= length (c_out k).
Proof.
  intros R N.
  destruct (ir_of_faithful c d k s j sp q' R N)
    as (_ & (u & y & q0 & r & c0 & Ea & _ & _ & _ & _ & Esnd)).
  destruct (conn_ends _ _ _ _ R) as (_ & _ & (b & Eb) & _).
  rewrite Esnd, Eb, length_app. lia.
Qed.

Corollary ir_table_in_out c d k s : JRun c d jfresh (k, s) ->
  forall x, In x (ir_of k s) -> snd (fst x) <= length (c_out k).
Proof.
  intros R (sp, q') I. apply In_nth_error in I as (j & N). cbn [fst snd].
  exact (ir_in_out c d k s j sp q' R N).
Qed.

(** ** HS482: the writer's intervals *)

Theorem iw_in_written c d k s i sp q : JRun c d jfresh (k, s) ->
  nth_error (iw_of k) i = Some (sp, q) -> snd sp <= length (c_out k) + length (c_left k).
Proof.
  intros R N.
  destruct (iw_of_faithful c d k s i sp q R N)
    as (_ & (u & ui & q0 & cl & rest & _ & Eo & _ & _ & _ & Esnd)).
  assert (Le : length (c_out k ++ c_left k) = length (u ++ ui ++ rest)) by (rewrite Eo; reflexivity).
  rewrite !length_app in Le. rewrite Esnd. lia.
Qed.

Theorem iw_in_out c d k s i sp q : JRun c d jfresh (k, s) -> c_left k = [] ->
  nth_error (iw_of k) i = Some (sp, q) -> snd sp <= length (c_out k).
Proof.
  intros R El N. pose proof (iw_in_written c d k s i sp q R N) as L.
  rewrite El in L. cbn [length] in L. lia.
Qed.

Corollary iw_table_in_out c d k s : JRun c d jfresh (k, s) -> c_left k = [] ->
  forall x, In x (iw_of k) -> snd (fst x) <= length (c_out k).
Proof.
  intros R El (sp, q) I. apply In_nth_error in I as (i & N). cbn [fst snd].
  exact (iw_in_out c d k s i sp q R El N).
Qed.

(** Both sides at once, on the runs HS-V-B uses: the whole observation's
    request intervals lie inside the octets the client put on the wire. *)
Corollary req_intervals_in_out c d k s : JRun c d jfresh (k, s) -> c_left k = [] ->
  (forall x, In x (iw_of k) -> snd (fst x) <= length (c_out k)) /\
  (forall x, In x (ir_of k s) -> snd (fst x) <= length (c_out k)).
Proof.
  intros R El. split; [exact (iw_table_in_out c d k s R El)|exact (ir_table_in_out c d k s R)].
Qed.
