(** Positive and negative executions of the HTTP/3 control layer. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes HFH3ControlWire HFH3ControlSettings HFH3Control.
Import ListNotations.

Definition server := Ctx AtServer (fun _ => False) default_value None []
  (fun _ _ => True).
Definition plain := Active default_value None None.

Example split_header :
  read_type (fun _ => false) Open [x40] = NeedType [x40] /\
  read_type (fun _ => false) Fin [x40] = EarlyEnd /\
  read_type (fun _ => false) Open [x40;x00;x04] = Typed Control [x04].
Proof. repeat split; reflexivity. Qed.

Example finite_integer :
  take_integer [x40;x21;x00] = Some (33,[x00]) /\
  take_integer [x80;x00;x00;x21] = Some (33,[]) /\
  take_integer [xc0;x00;x00;x00;x00;x00;x00;x21] = Some (33,[]).
Proof. repeat split; reflexivity. Qed.

Example bad_integer :
  read_one Fin [x07;x02;x01;x00] = FrameError /\
  read_one Fin [x03;x01;x40] = FrameError /\
  read_one Fin [x04;x01;x01] = FrameError.
Proof. repeat split; reflexivity. Qed.

Example incomplete_control :
  ingest server NeedSettings [] [x04] Open (Buffering [x04] NeedSettings) /\
  ingest server NeedSettings [x04] [x02;x06] Fin (Close BadFrame) /\
  ingest server NeedSettings [x04] [x02;x06] Reset (Close ClosedCritical).
Proof. repeat split; reflexivity. Qed.

Lemma empty_default :
  control_enter server [] default_value.
Proof.
  split; [|exact I]. apply install.
  - intros i v E. inversion E.
  - intros i. split; intros _; reflexivity.
Qed.

Example fragment_settings :
  ingest server NeedSettings [x04] [x00;x0d;x01;x03] Open
    (Advance [x0d;x01;x03] plain).
Proof.
  left. exists plain. split; [|reflexivity].
  left. exists default_value. split; [exact empty_default|reflexivity].
Qed.

Example next_max :
  ingest server plain [] [x0d;x01;x03] Open
    (Advance [] (Active default_value None (Some 3))).
Proof. left. eexists. split; reflexivity. Qed.

Example settings_then_max :
  session server [(2,Control)] 2
    [(server,FSettings []);(server,FMaxPush 3);(server,FUnknown 33 [])]
    (Active default_value None (Some 3)).
Proof.
  split.
  - constructor; [constructor|intro I0; inversion I0|].
    constructor. intros _ F. inversion F.
  - split; [left; reflexivity|]. split.
    + repeat constructor.
    + eapply ctrl_more with (st':=plain).
      * left. exists default_value. split; [exact empty_default|reflexivity].
      * eapply ctrl_more with (st':=Active default_value None (Some 3)); [reflexivity|].
        eapply ctrl_more; [apply late_unknown; reflexivity|constructor].
Qed.

Example wrong_first :
  ingest server NeedSettings [] [x21;x00] Open (Close MissingSettings).
Proof. right. exists MissingSettings. split; reflexivity. Qed.
Example settings_twice :
  ingest server plain [] [x04;x00] Open (Close Unexpected).
Proof. right. exists Unexpected. split; reflexivity. Qed.
Example h2_frame :
  ingest server plain [] [x06;x00] Open (Close Unexpected).
Proof. right. exists Unexpected. split; reflexivity. Qed.
Example h2_parameter :
  ingest server NeedSettings [] [x04;x02;x02;x00] Open (Close BadSettings).
Proof.
  right. exists BadSettings. split; [|reflexivity]. right. split; [|reflexivity].
  left. apply (forbidden_parameter _ _ _ 2 0); [left|left]; reflexivity.
Qed.

Definition repeated : settings_list := [(6,1);(6,2)].
Definition fields_max (limit i : nat) :=
  if i =? 6 then Some limit else default_value i.

Example duplicate_bad :
  transition server NeedSettings (FSettings repeated) (Fatal BadSettings).
Proof.
  right. split; [|reflexivity]. left. constructor 2.
  intros D. inversion D as [|? ? N _]. apply N. left. reflexivity.
Qed.

Lemma applied_repeat v : v = 1 \/ v = 2 ->
  control_enter server repeated (fields_max v).
Proof.
  intros V. split; [|exact I]. apply install.
  - intros i x [H|[H|H]]; [injection H as <- <-|injection H as <- <-|contradiction];
      unfold prohibited_setting; cbn [In]; intuition discriminate.
  - intros i. destruct (Nat.eq_dec i 6) as [->|N].
    + split.
      * intros _. destruct V as [-> | ->]; [left|right; left]; reflexivity.
      * intros F. exfalso. apply F. left. right; left. reflexivity.
    + apply Nat.eqb_neq in N. unfold fields_max. rewrite N.
      unfold values, repeated. cbn [filter fst]. rewrite (Nat.eqb_sym 6 i),N.
      split; intros; reflexivity.
Qed.

Example receiver_freedom :
  transition server NeedSettings (FSettings repeated)
    (Live (Active (fields_max 1) None None)) /\
  transition server NeedSettings (FSettings repeated)
    (Live (Active (fields_max 2) None None)).
Proof.
  split; left.
  - exists (fields_max 1). split; [apply applied_repeat; auto|reflexivity].
  - exists (fields_max 2). split; [apply applied_repeat; auto|reflexivity].
Qed.

Definition fits (view : parameters) n :=
  match view 1 with Some k => n <= k | None => True end.
Definition cap n i := if i =? 1 then Some n else default_value i.

Example compatible_growth :
  resume_allowed fits (cap 1) (cap 2) True True /\
  send_permitted fits (ZeroRTT (Some (cap 1))) default_value None 1 /\
  send_permitted fits (ZeroRTT (Some (cap 1))) default_value (Some (cap 2)) 2.
Proof.
  split.
  - intros _. split; [exact I|]. intros n. change (n <= 1 -> n <= 2). lia.
  - split; apply Nat.le_refl.
Qed.

Example incompatible_reduction :
  resumption_error fits (fun _ => False) default_value (cap 2) (cap 1) [(1,1)] True.
Proof. apply (reduced_limit _ _ _ _ _ _ 2); [apply Nat.le_refl|change (~ 2 <= 1); lia]. Qed.

Example repeated_push_example :
  push_registration AtClient (Some 5) [4] 4 = Some BadID /\
  push_registration AtClient None [] 0 = Some BadID /\
  push_registration AtClient (Some 0) [] 0 = None.
Proof. repeat split; reflexivity. Qed.

Example registry_zero_wire :
  ingest server NeedSettings [] [x04;x02;x00;x01] Open (Advance [] plain).
Proof.
  left. exists plain. split; [|reflexivity].
  left. exists default_value. split; [split|reflexivity].
  - exact (zero_ignored _ _ 1).
  - cbn [early_compatible server]. exact I.
Qed.
