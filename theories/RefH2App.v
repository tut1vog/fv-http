(** The HTTP/2 origin server gives the answers of the HTTP/1.1 one.

    A request section is read as the request it stands for (RFC 9113
    §8.3.1, RFC 9110 §7.2): the authority names the host, a scheme other
    than http is kept in the target, and the version has no minor number,
    so neither chunked coding nor Upgrade is offered.  [RefServer.reply]
    decides; its status, fields and content become the response section. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RefServer RefApp RefDuty RefEntries RefCalendar HFMethod HFStatus.
From FvHttp Require HFContext HFGenerate RefConform HFUri Range H1Ser HFH2Message HFH2Fields HFH2Frames RefH2Message RefH2Watch RefH2Wire.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.
Local Abbreviation U := HFUri.B.

Definition named (fs : list field) :=
  match field_values (U ":authority") fs ++ field_values s_host fs with
  | [] => [] | a :: l => if forallb (bytes_eqb a) l then [a] else a :: l end.
Definition the n (fs : list field) := match field_values n fs with [v] => v | _ => [] end.
Definition target_text (fs : list field) :=
  if bytes_eqb (lower (the (U ":scheme") fs)) s_http then the (U ":path") fs
  else the (U ":scheme") fs ++ U "://" ++ hd [] (named fs) ++ the (U ":path") fs.
Definition ordinary (f : field) := negb (HFH2Fields.pseudo (fst f)) && negb (bytes_eqb (lower (fst f)) s_host).
Definition as_request (fs : list field) b :=
  mkRequest (the (U ":method") fs) (target_text fs) (2,0) (map (fun a => (s_host,a)) (named fs) ++ filter ordinary fs) b [].

Definition decide fs b := fst (fst (reply (as_request fs b) false)).
Definition section_of (r : response) : list field :=
  (U ":status", st_bytes (rsp_status r)) :: filter RefH2Wire.brief (map (fun f => (lower (fst f),snd f)) (rsp_fields r)).
Definition field_eqb (a b : field) := bytes_eqb (fst a) (fst b) && bytes_eqb (snd a) (snd b).
Fixpoint fields_eqb (a b : list field) :=
  match a, b with [],[] => true | x :: a, y :: b => field_eqb x y && fields_eqb a b | _,_ => false end.
Lemma fields_eqb_eq a : forall b, fields_eqb a b = true <-> a = b.
Proof.
  induction a as [|[n v] a IH]; intros [|[m w] b]; cbn; split; try discriminate; try reflexivity.
  - rewrite !andb_true_iff, IH. unfold field_eqb. cbn. rewrite andb_true_iff, !bytes_eqb_eq. intros [[-> ->] ->]. reflexivity.
  - intros [= -> -> ->]. rewrite !andb_true_iff, IH. unfold field_eqb. cbn. rewrite andb_true_iff, !bytes_eqb_eq. auto.
Qed.
Definition origin : RefH2Watch.service := fun fs b rs c =>
  let r := decide fs b in fields_eqb rs (section_of r) && bytes_eqb c (rsp_body r).

(** A request to wait for 100 is answered at once (RFC 9110 §10.1.1). *)
Definition awaits (fs : list field) := expects_continue (as_request fs []).
Definition go_ahead : list field := [(U ":status",U "100")].

(** ** What the answers look like *)
Lemma shape q r w k : bytes_eqb (req_method q) s_CONNECT = false -> snd (req_version q) = 0 -> reply q false = (r,w,k) ->
  k = CKeep /\ ((exists p, r = problem_reply (req_method q) false p) \/ (bytes_eqb (req_method q) s_HEAD = true /\ r = empty_ok false) \/
    (bytes_eqb (req_method q) s_HEAD = false /\ exists b, b <> [] /\ r = echo false b)).
Proof.
  intros C V. unfold reply. destruct (policy q) as [p|]; [intros [= <- _ <-]; split; [reflexivity|left; eauto]|].
  rewrite C. unfold can_upgrade. rewrite V. cbn [Nat.leb]. rewrite andb_false_r. cbn [andb].
  destruct (bytes_eqb (req_method q) s_HEAD) eqn:H; [intros [= <- _ <-]; auto|]. rewrite andb_false_r. unfold plain. intros [= <- _ <-].
  split; [reflexivity|]. right. right. split; [reflexivity|]. eexists. split; [|reflexivity]. unfold echo_body.
  destruct (bytes_eqb (req_method q) Conditional.s_GET); [intros X; vm_compute in X; discriminate X|]. destruct (req_body q); intros X; [vm_compute in X|]; discriminate X.
Qed.
Record fitting m (r : response) : Prop := {
  ft_section : RefH2Message.section_ok (HFH2Fields.Response (rsp_status r)) (section_of r) = true;
  ft_status : field_values (U ":status") (section_of r) = [st_bytes (rsp_status r)] /\ decimal_value (st_bytes (rsp_status r)) = rsp_status r;
  ft_brief : forallb RefH2Wire.brief (section_of r) = true /\ length (section_of r) <= 5;
  ft_code : 200 <= rsp_status r /\ rsp_status r <> 204;
  ft_none : no_body m (rsp_status r) = true -> rsp_body r = [];
  ft_length : no_body m (rsp_status r) = false -> forall es, length (HFH2Message.body es) = length (rsp_body r) ->
    RefH2Message.length_fits (section_of r) es = true }.
Definition digit (c : byte) := (48 <=? bnat c) && (bnat c <=? 57).
Lemma dec_plain n : forallb digit (dec n) = true /\ dec n <> [] /\ decimal_value (dec n) = n.
Proof.
  destruct (Range.dec_digits n) as (A & B & C). split; [|auto]. apply forallb_forall. intros c I.
  rewrite Forall_forall in A. specialize (A _ I). apply matchb_spec in A. clear I. revert A. destruct c; vm_compute; auto.
Qed.
Lemma digits_line n v : HFH2Fields.pseudo n = false -> matchb field_name n = true -> forallb HFH2Fields.name_octet n = true ->
  forallb digit v = true -> RefH2Message.line_ok (n,v) = true.
Proof.
  intros P N O D. rewrite forallb_forall in D. unfold RefH2Message.line_ok, HFH2Fields.minimal, HFH2Fields.bare. cbn [fst snd]. rewrite P, N, O.
  assert (V : forallb HFH2Fields.value_octet v = true).
  { apply forallb_forall. intros c I. specialize (D _ I). revert D. destruct c; vm_compute; auto. }
  assert (E : forall w, (forall c, In c w -> digit c = true) -> HFH2Fields.good_edge w = true).
  { intros [|c w] H; [reflexivity|]. specialize (H c (or_introl eq_refl)). revert H. destruct c; vm_compute; auto. }
  assert (F : matchb field_value v = true).
  { apply matchb_spec. replace v with (List.concat (map (fun c => [c]) v)) by (clear; induction v as [|c v IH]; [reflexivity|]; cbn; now rewrite IH).
    unfold field_value. induction v as [|c v IH]; [constructor|]. cbn [map List.concat]. apply MStarCons; [|apply IH; intros; [apply D; now right|cbn in V; now apply andb_true_iff in V]].
    specialize (D c (or_introl eq_refl)). apply matchb_spec. revert D. destruct c; vm_compute; auto. }
  rewrite V, (E v D), (E (rev v)), F; [reflexivity|]. intros c I. apply D. now apply in_rev.
Qed.
Lemma status_code_line p : let st := code p in 200 <= st /\ st <> 204 /\ decimal_value (st_bytes st) = st.
Proof. destruct p; vm_compute; repeat split; (lia || discriminate). Qed.
Lemma fitting_all m r : (exists p, r = problem_reply m false p) \/ (bytes_eqb m s_HEAD = true /\ r = empty_ok false) \/
    (bytes_eqb m s_HEAD = false /\ exists b, b <> [] /\ r = echo false b) -> fitting m r.
Proof.
  intros [(p & ->)|[[H ->]|(H & b & N & ->)]].
  - assert (S : section_of (problem_reply m false p) = section_of (problem_reply [] false p)) by reflexivity.
    destruct (status_code_line p) as (A & B & C). constructor; rewrite ?S; cbn [problem_reply rsp_status rsp_body].
    + destruct p; vm_compute; reflexivity.
    + split; [destruct p; vm_compute; reflexivity|exact C].
    + split; destruct p; vm_compute; (reflexivity || lia).
    + auto.
    + intros ->. reflexivity.
    + intros ->. intros es E. unfold RefH2Message.length_fits. rewrite <- HFH2Message.data_sum, E. destruct p; vm_compute; reflexivity.
  - constructor; cbn [empty_ok rsp_status rsp_body]; try (vm_compute; (reflexivity || lia || auto || (split; (reflexivity || lia || discriminate)))).
  - destruct (dec_plain (length b)) as (D & E & F).
    assert (S : section_of (echo false b) = (U ":status",U "200") :: if RefH2Wire.brief (s_content_length,dec (length b)) then [(s_content_length,dec (length b))] else []) by reflexivity.
    assert (L : RefH2Message.line_ok (s_content_length,dec (length b)) = true) by (apply digits_line; [reflexivity..|exact D]).
    constructor; cbn [echo rsp_status rsp_body]; rewrite ?S.
    + destruct (RefH2Wire.brief _); [|reflexivity]. unfold RefH2Message.section_ok. cbn [forallb]. rewrite L. reflexivity.
    + split; [destruct (RefH2Wire.brief _)|]; reflexivity.
    + destruct (RefH2Wire.brief _) eqn:Q; split; cbn [forallb length]; rewrite ?Q; (reflexivity || lia).
    + split; [lia|discriminate].
    + unfold no_body. rewrite H. discriminate.
    + intros _ es X. unfold RefH2Message.length_fits. rewrite <- HFH2Message.data_sum, X. destruct (RefH2Wire.brief _); [|reflexivity].
      change (field_values s_content_length [(U ":status", U "200"); (s_content_length, dec (length b))]) with [dec (length b)].
      rewrite H1Ser.cl_elems_single by apply H1Ser.dec_ok. cbn [forallb]. now rewrite F, Nat.eqb_refl.
Qed.
(** The answer to a request section for the method [m], not CONNECT. *)
Theorem decided fs b m : field_values (U ":method") fs = [m] -> bytes_eqb m s_CONNECT = false ->
  let r := decide fs b in fitting m r /\ reply (as_request fs b) false = (r,snd (fst (reply (as_request fs b) false)),CKeep).
Proof.
  intros M C r. unfold r, decide. destruct (reply (as_request fs b) false) as [[r' w] k] eqn:R. cbn [fst snd].
  assert (M' : req_method (as_request fs b) = m) by (change (the (U ":method") fs = m); unfold the; now rewrite M).
  apply shape in R as [-> R]; [|now rewrite M'|reflexivity]. rewrite M' in R. split; [now apply fitting_all|reflexivity].
Qed.
(** Target, admission, conditions and the exchange, as for HTTP/1.1. *)
Theorem origin_duties fs b m : field_values (U ":method") fs = [m] -> bytes_eqb m s_CONNECT = false ->
  entry_duties (as_request fs b) (decide fs b).
Proof.
  intros M C. destruct (decided fs b m M C) as [_ R]. exact (entries_met None _ _ _ _ _ R ltac:(discriminate)).
Qed.
Theorem origin_said fs b rs c : origin fs b rs c = true -> rs = section_of (decide fs b) /\ c = rsp_body (decide fs b).
Proof. unfold origin. cbv zeta. rewrite andb_true_iff, fields_eqb_eq, bytes_eqb_eq. auto. Qed.
(** It is given no clock, so its answers carry no Date (RFC 9110 §6.6.1). *)
Theorem origin_undated fs b : HFGenerate.OriginDate HFContext.Should HFGenerate.NoClock (rsp_status (decide fs b)) (rsp_fields (decide fs b)).
Proof.
  unfold decide. destruct (reply _ _) as [[r w] k] eqn:R. cbn [fst].
  exact (HFGenerate.stamp_ok HFGenerate.NoClock (rsp_status r) (rsp_fields r) I (proj1 (RefConform.undated _ _ _ _ _ R))).
Qed.
