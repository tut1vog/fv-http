(** Append HFGenerate.stamp's field just before the empty line. Keep the
    original status line, field bytes, and entire encoded payload. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import RefCore Conditional Cache Origin HFGenerate.
Import ListNotations.

Definition date_clock (d : option civil) :=
  match d with Some t => if civil_ok t then Clock t t else NoClock | None => NoClock end.
Definition dated (d : option civil) (r : response) :=
  match d with
  | None => r
  | Some _ => mkResponse (rsp_version r) (rsp_status r) (rsp_reason r)
      (stamp (date_clock d) (rsp_status r) (rsp_fields r)) (rsp_body r) (rsp_trailers r)
  end.
Definition insert_lines (fs : list field) (w : bytes) :=
  match fs with
  | [] => w
  | _ => match rhead_exec rstrict (S (length w)) w with
         | Ok _ rest => firstn (length w - length rest - 2) w ++
                         flat_map ser_field fs ++ CRLF_b ++ rest
         | _ => w end
  end.
Definition dated_wire (d : option civil) (r : response) (w : bytes) :=
  match d with
  | None => w
  | Some _ => insert_lines (stamp (date_clock d) (rsp_status r) []) w
  end.

Lemma dated_status d r : rsp_status (dated d r) = rsp_status r.
Proof. destruct d; reflexivity. Qed.
Lemma dated_fields d r : rsp_fields (dated d r) = stamp (date_clock d) (rsp_status r) (rsp_fields r).
Proof. destruct d; reflexivity. Qed.
Lemma dated_other d r n : n <> s_date ->
  field_values n (rsp_fields (dated d r)) = field_values n (rsp_fields r).
Proof. rewrite dated_fields. apply stamp_other. Qed.
Lemma dated_close d r : says_close (rsp_fields (dated d r)) = says_close (rsp_fields r).
Proof. unfold says_close,conn_options. rewrite dated_other by discriminate. reflexivity. Qed.
Lemma dated_noop d r w : rsp_status r < 200 -> dated d r = r /\ dated_wire d r w = w.
Proof.
  intros L. destruct d as [t|]; [|auto]. destruct r as [v s rs fs b tr].
  cbn [rsp_status] in L. unfold dated,dated_wire. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body rsp_trailers].
  unfold stamp. destruct (date_clock _); [auto|]. rewrite (proj2 (Nat.leb_gt _ _) L). auto.
Qed.
Lemma date_clock_ok d : ClockOk (date_clock d).
Proof. destruct d as [t|]; [unfold date_clock; destruct (civil_ok t) eqn:C|]; cbn [ClockOk date_clock]; auto. Qed.
Theorem dated_origin d r : field_values s_date (rsp_fields r) = [] ->
  OriginDate Should (date_clock d) (rsp_status r) (rsp_fields (dated d r)).
Proof. rewrite dated_fields. apply stamp_ok. apply date_clock_ok. Qed.

Lemma strict_blank x z : pline strict PFields x = LOk [] z -> x = CRLF_b ++ z.
Proof.
  change (pline strict PFields x) with (line false false x). rewrite line_nocr.
  unfold next_line,strip_cr. destruct (split_lf x) as [[raw rest]|] eqn:E; [|discriminate].
  destruct (rev raw) as [|c tail] eqn:R; [discriminate|].
  destruct (byte_eqb c CR) eqn:C; [|discriminate]. apply byte_eqb_eq in C. subst c.
  intros H. injection H as N ->. apply (f_equal (@rev byte)) in N.
  rewrite rev_involutive in N. subst tail. apply (f_equal (@rev byte)) in R.
  rewrite rev_involutive in R. subst raw. exact (proj1 (split_lf_spec _ _ _ E)).
Qed.

Lemma append_fields cur first x fs z more :
  Fields strict PFields cur first x fs z -> forallb field_ok more = true ->
  exists p, x = p ++ CRLF_b ++ z /\
    Fields strict PFields cur first (p ++ flat_map ser_field more ++ CRLF_b ++ z) (fs ++ more) z.
Proof.
  intros F O. induction F; try discriminate.
  - exists []. split; [apply strict_blank; assumption|]. apply ser_fields_ok; assumption.
  - destruct IHF as (p & -> & G). destruct (pline_cut _ _ _ _ _ H) as (v & -> & _ & L).
    exists (v ++ p). rewrite <- !app_assoc. split; [reflexivity|]. eapply F_field; eauto.
Qed.

Lemma insert_head w v s rs fs z more :
  RHead rstrict w v s rs fs z -> forallb field_ok more = true ->
  RHead rstrict (insert_lines more w) v s rs (fs ++ more) z.
Proof.
  intros H O. destruct more as [|a more]; [rewrite app_nil_r; exact H|].
  destruct (rhead_exec_complete _ _ _ _ _ _ _ H (S (length w)) ltac:(lia)) as (gs & G & _).
  unfold insert_lines. rewrite G. inversion H as [x c x1 ver st reason fields rest E L F]; subst.
  destruct (append_fields _ _ _ _ _ _ F O) as (p & -> & A).
  destruct (pline_cut _ _ _ _ _ E) as (u & -> & _ & U).
  replace (length (u ++ p ++ CRLF_b ++ z) - length z - 2) with (length (u ++ p))
    by (rewrite !length_app; change (length CRLF_b) with 2; lia).
  rewrite (app_assoc u p (CRLF_b ++ z)), firstn_app, Nat.sub_diag, firstn_all.
  cbn [firstn]. rewrite app_nil_r, <- app_assoc. eapply RH_intro; eauto.
Qed.

Lemma stamp_body k s p v fs x b tr z f :
  Body p v fs x b tr z f -> Body p v (stamp k s fs) x b tr z f.
Proof.
  destruct 1.
  - rewrite <- (stamp_other k s fs s_content_length ltac:(discriminate)).
    apply B_chunked; rewrite ?stamp_other by discriminate; assumption.
  - eapply B_length with (n := n); rewrite ?stamp_other by discriminate; assumption.
  - apply B_none; rewrite stamp_other by discriminate; assumption.
Qed.

Lemma stamp_rbody k p m s v fs x b tr z c :
  RBody p false m s v fs x b tr z c -> RBody p false m s v (stamp k s fs) x b tr z c.
Proof.
  intros H. inversion H; subst; try discriminate.
  - apply RB_tunnel; assumption.
  - apply RB_nobody; assumption.
  - apply RB_framed; try assumption.
    + rewrite !stamp_other by discriminate. assumption.
    + apply stamp_body. assumption.
Qed.

Lemma stamp_conn k s c0 v fs c : conn_ok c0 v fs c -> conn_ok c0 v (stamp k s fs) c.
Proof.
  destruct c0; unfold conn_ok,persistent,conn_options; try rewrite stamp_other by discriminate; auto.
Qed.

Lemma stamp_head k w v s rs fs z :
  ClockOk k -> RHead rstrict w v s rs fs z ->
  RHead rstrict (insert_lines (stamp k s []) w) v s rs (stamp k s fs) z.
Proof.
  intros C H. unfold stamp. destruct k as [|a b]; [exact H|]. destruct (_ && _); [|exact H].
  apply insert_head; [exact H|]. cbn [forallb]. rewrite (date_field_ok b (proj1 C)). reflexivity.
Qed.

Theorem dated_octets d m w r k :
  RspOctets rstrict m w r k ->
  RspOctets rstrict m (dated_wire d r w) (dated d r) k.
Proof.
  intros O. destruct d as [t|]; [|exact O].
  destruct (O false) as [_ R]. specialize (R []). rewrite app_nil_r in R.
  inversion R as [x maj v s rs fs z b tr tail c0 c H V B C]; subst.
  assert (D : Resp rstrict false m
    (insert_lines (stamp (date_clock (Some t)) s []) w)
    (mkResponse (1,v) s rs (stamp (date_clock (Some t)) s fs) b tr) [] k).
  { eapply Rs_intro; [apply stamp_head; [apply date_clock_ok|exact H]|reflexivity|
        apply stamp_rbody; exact B|apply stamp_conn; exact C]. }
  apply rsp_octets in D as (u & E & A). rewrite app_nil_r in E. subst u. exact A.
Qed.
