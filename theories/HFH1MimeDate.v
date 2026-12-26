(** RFC 9112 Appendix B. The gateway interprets an incoming foreign
    Date by the source protocol. Unchanged dates need to round-trip under
    the receiving HTTP calendar. New senders generate IMF-fixdate. *)
From Stdlib Require Import List Bool.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec Conditional Cache Origin HFUri
  HFFieldPolicyDate HFH1DetailMime.
Import ListNotations String.StringSyntax.

Definition rendering now original stamp value :=
  (original = [value] /\ ReadDate now value = Some stamp) \/
  DateWritten stamp value.

Lemma read_back now original stamp value :
  rendering now original stamp value -> ReadDate now value = Some stamp.
Proof.
  intros [[_ E]|[C [Y ->]]]; [exact E|].
  unfold ReadDate. now rewrite (imf_render_roundtrip _ C Y).
Qed.

Definition translated now (source_time : list bytes -> option civil)
    (source target : list field) :=
  let original := field_values s_date source in
  original <> [] ->
  exists stamp value, source_time original = Some stamp /\
    field_values s_date target = [value] /\ rendering now original stamp value.

Definition incoming_at now (mime_decode : list bytes -> bytes -> bytes -> Prop)
    source_time source input target data (exception : Prop) :=
  civil_ok now = true /\
  field_values transfer target = [] /\
  mime_decode (field_values transfer source) input data /\
  (translated now source_time source target \/ exception).

Theorem preserved now codec clock fs b gs data :
  incoming_at now codec clock fs b gs data False ->
  field_values s_date fs <> [] ->
  exists v, field_values s_date gs = [v] /\
    ReadDate now v = clock (field_values s_date fs) /\ ReadDate now v <> None.
Proof.
  intros (_&_&_&[T|[]]) A. destruct (T A) as (c & v & E & G & R).
  exists v. rewrite E, (read_back _ _ _ _ R). split; [exact G|]. split; congruence.
Qed.

Theorem changed now clock fs gs v :
  translated now clock fs gs ->
  field_values s_date fs <> [] -> field_values s_date fs <> [v] ->
  field_values s_date gs = [v] ->
  exists c, clock (field_values s_date fs) = Some c /\ DateWritten c v.
Proof.
  intros T A B G. destruct (T A) as (c & w & C & W & R).
  rewrite W in G. injection G as ->. exists c. unfold rendering in R. tauto.
Qed.

Definition exporting g conforms feasible fs wire target out reason :=
  outgoing g fs wire target out reason /\
  claimed conforms target out /\
  (feasible -> exists version, conforms version target out).

Theorem strict_export g conforms fs wire target out reason :
  exporting g conforms True fs wire target out reason ->
  safe_transport g target out /\ exists v, conforms v target out.
Proof.
  intros [G [_ F]]. split; [exact (proj2 (transport_removed _ _ _ _ _ _ G))|auto].
Qed.

Definition instant := mkCivil 2023 11 14 22 13 20.
Definition old_date := B "Wednesday, 14-Nov-73 22:13:21 GMT".
Example same_bytes :
  rendering instant [old_date] (mkCivil 1973 11 14 22 13 21) old_date /\
  ~ rendering instant [old_date] (mkCivil 2073 11 14 22 13 21) old_date.
Proof.
  split; [left; split; reflexivity|]. intro R.
  pose proof (read_back _ _ _ _ R) as H. vm_compute in H. discriminate.
Qed.
