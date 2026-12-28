(** The messages of the HTTP/3 programs.

    The origin server gives the answers of the HTTP/1.1 one.  A request
    section is read as the request it stands for (RFC 9114 §4.3.1, RFC 9110
    §7.2).  The connection is secured, and the server answers for one https
    origin, the [name] that its certificate is for.  A request for it is
    given to [RefServer.reply] in origin form, as over HTTP/1.1; the version
    has no minor number, so neither chunked coding nor Upgrade is offered.
    A request for another https origin keeps its whole target, and gets the
    421 that the HTTP/1.1 server gives for an https target that it does not
    cover.  A request with another scheme is not for this server
    ([willing]). *)
From Stdlib Require Import List Bool Arith NArith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec Response Cache HFClientRead RefPolicy RefServer RefApp RefDuty RefEntries RefCalendar HFMethod HFStatus HFTargetUri HFOrigin HFFieldPolicyRoute.
From FvHttp Require HFContext HFGenerate RefConform HFUri Range H1Ser SenderRules HFResource.
From FvHttp Require Import HFH3Message HFH3Fields HFH3Frames RefAim RefH2App RefH3Message RefH3Wire.
From Stdlib Require String.
Import ListNotations String.StringSyntax.
Local Abbreviation length := List.length.
Local Abbreviation U := HFUri.B.

(** ** The request that a section stands for *)
Definition https := U "https".
Definition secure (fs : list field) := bytes_eqb (lower (the (U ":scheme") fs)) https.
Definition ours name (fs : list field) := secure fs && match named fs with [a] => bytes_eqb a name | _ => false end.
Definition willing (fs : list field) := is_connect fs || secure fs.
Definition as3 name (fs : list field) b :=
  if is_connect fs then
    mkRequest (the (U ":method") fs) (hd [] (named fs)) (3,0) (map (fun a => (s_host,a)) (named fs) ++ (s_connection,s_close) :: filter ordinary fs) [] []
  else mkRequest (the (U ":method") fs) (if ours name fs then the (U ":path") fs else https ++ U "://" ++ hd [] (named fs) ++ the (U ":path") fs) (3,0) (map (fun a => (s_host,a)) (named fs) ++ filter ordinary fs) b [].
Definition decide3 name fs b := fst (fst (reply (as3 name fs b) false)).

(** ** What is written for a message *)
Definition says (fs : list field) b := Headers fs :: map Data (pieces b).
Definition put_message (fs : list field) b := put_frame 1 (put_section 0 0 (map plain_line fs)) ++ put_content b.
Lemma says_scan d l fs b : next_is_interim d fs = false -> consume d (Await l) (says fs b) = Some (Content l fs (pieces b)).
Proof.
  intros N. unfold says. cbn [consume step]. rewrite N. assert (G : forall ps qs, consume d (Content l fs qs) (map Data ps) = Some (Content l fs (qs ++ ps))).
  { induction ps as [|p ps IH]; intros qs; cbn [map consume step]; [now rewrite app_nil_r|]. now rewrite IH, <- app_assoc. }
  apply G.
Qed.
Lemma pieces_size b : data_octets (pieces b) = length b.
Proof. rewrite octets_concat. unfold pieces. now rewrite chop_all. Qed.

Record fitting3 m (r : response) : Prop := {
  f3_section : layout_ok ResponseHead (section_of r) = true;
  f3_status : replies (section_of r) = Some (rsp_status r);
  f3_brief : forallb sized (section_of r) = true /\ length (section_of r) <= 5;
  f3_code : 200 <= rsp_status r /\ rsp_status r <> 204;
  f3_none : no_body m (rsp_status r) = true -> rsp_body r = [];
  f3_length : no_body m (rsp_status r) = false -> forall ps, data_octets ps = length (rsp_body r) -> size_ok (section_of r) ps = true }.
Lemma digits_value v : forallb digit v = true -> matchb field_value v = true.
Proof.
  intros D. rewrite forallb_forall in D. apply matchb_spec. replace v with (List.concat (map (fun c => [c]) v)) by (clear; induction v as [|c v IH]; [reflexivity|]; cbn; now rewrite IH).
  unfold field_value. induction v as [|c v IH]; [constructor|]. cbn [map List.concat]. apply MStarCons; [|apply IH; intros; apply D; now right].
  specialize (D c (or_introl eq_refl)). apply matchb_spec. revert D. destruct c; vm_compute; auto.
Qed.
Lemma brief_sized f : RefH2Wire.brief f = true -> sized f = true.
Proof. unfold RefH2Wire.brief, sized, vlimit. rewrite !andb_true_iff, !Nat.leb_le, !Nat.ltb_lt. lia. Qed.
Lemma fitting3_all m r : (exists p, r = problem_reply m false p) \/ (bytes_eqb m s_HEAD = true /\ r = empty_ok false) \/
    (bytes_eqb m s_HEAD = false /\ exists b, b <> [] /\ r = echo false b) -> fitting3 m r.
Proof.
  intros H. destruct (fitting_all m r H) as [_ _ [B L] C N _].
  assert (B' : forallb sized (section_of r) = true) by (apply forallb_forall; intros f I; rewrite forallb_forall in B; now apply brief_sized, B).
  destruct H as [(p & ->)|[[H ->]|(H & b & Ne & ->)]].
  - assert (S : section_of (problem_reply m false p) = section_of (problem_reply [] false p)) by reflexivity.
    constructor; auto; rewrite ?S.
    + destruct p; vm_compute; reflexivity.
    + destruct p; vm_compute; reflexivity.
    + cbn [problem_reply rsp_status rsp_body]. intros ->. intros ps E. unfold size_ok. rewrite E. destruct p; vm_compute; reflexivity.
  - constructor; auto; try (vm_compute; reflexivity).
  - destruct (dec_plain (length b)) as (D & E & F). destruct (H1Ser.dec_ok (length b)) as [G _]. apply matchb_spec in G.
    assert (S : section_of (echo false b) = (U ":status",U "200") :: if RefH2Wire.brief (s_content_length,dec (length b)) then [(s_content_length,dec (length b))] else []) by reflexivity.
    constructor; auto; cbn [echo rsp_status rsp_body]; rewrite ?S.
    + destruct (RefH2Wire.brief _); [|vm_compute; reflexivity]. unfold layout_ok. change (control_ok ResponseHead (U ":status", U "200")) with true. cbv iota.
      change (control_ok ResponseHead (s_content_length, dec (length b))) with false. cbv iota. cbn [forallb]. rewrite andb_true_r. unfold ordinary_ok.
      rewrite (digits_value _ D). reflexivity.
    + destruct (RefH2Wire.brief _); vm_compute; reflexivity.
    + intros _ ps X. unfold size_ok. destruct (RefH2Wire.brief _); [|reflexivity].
      change (field_values s_content_length [(U ":status", U "200"); (s_content_length, dec (length b))]) with [dec (length b)].
      cbv iota. rewrite H1Ser.cl_elems_single by apply H1Ser.dec_ok. cbn [forallb]. change (H1Ser.dec (length b)) with (dec (length b)) in G. now rewrite F, X, G, Nat.eqb_refl.
Qed.
(** The final response, after any interim responses. *)
Theorem fitting_reply m r l : fitting3 m r -> m <> s_CONNECT -> forallb info_ok l = true -> reply_ok m (map Headers l ++ says (section_of r) (rsp_body r)) = true.
Proof.
  intros [A B C D E F] N I. unfold reply_ok, scan.
  assert (G : forall k, consume (Reply m) (Await k) (map Headers l ++ says (section_of r) (rsp_body r)) = Some (Content (k ++ l) (section_of r) (pieces (rsp_body r)))).
  { induction l as [|x l IH]; intros k.
    - cbn [map Datatypes.app]. rewrite app_nil_r. apply says_scan. cbn [next_is_interim]. unfold informational. unfold replies in B.
      destruct (field_values status_name _) as [|v [|]]; try discriminate. destruct (_ && _) eqn:Q in B; [|discriminate]. rewrite !andb_true_iff, Nat.leb_le in Q.
      apply andb_false_iff. right. apply Nat.ltb_ge. lia.
    - cbn [map Datatypes.app consume step]. cbn [forallb] in I. apply andb_true_iff in I as [I1 I2]. unfold info_ok in I1. apply andb_true_iff in I1 as [_ I1].
      assert (X : next_is_interim (Reply m) x = true) by (cbn [next_is_interim]; unfold informational; destruct (field_values status_name x) as [|v [|]]; try discriminate; rewrite !andb_true_iff in I1; now destruct I1 as [[[_ ->] ->] _]).
      rewrite X. rewrite (IH I2), <- app_assoc. reflexivity. }
  rewrite (G []). cbn [Datatypes.app settled]. rewrite I, A, B. destruct (bytes_eqb m s_CONNECT) eqn:Q; [apply bytes_eqb_eq in Q; contradiction|]. cbn [negb andb tail_ok].
  rewrite orb_true_r. cbn [andb]. unfold no_body in *. destruct D as [D1 D2]. rewrite (proj2 (Nat.eqb_neq _ _) D2) in *. rewrite !orb_false_r in *.
  assert (Z : (rsp_status r <? 200) = false) by (apply Nat.ltb_ge; lia). rewrite Z, andb_false_r, orb_false_r in *.
  destruct (_ || _); [rewrite pieces_size, E; reflexivity|]. apply F; [reflexivity|apply pieces_size].
Qed.

(** ** The answers *)
Lemma three_turns_down name fs b : is_connect fs = true -> exists p, In p [Bad;Misdirected;Forbidden] /\ reply (as3 name fs b) false = (problem_reply s_CONNECT false p,rser (problem_reply s_CONNECT false p),CKeep).
Proof.
  intros C. assert (M : req_method (as3 name fs b) = s_CONNECT) by (unfold as3; rewrite C; cbn [req_method]; now apply bytes_eqb_eq).
  assert (S : says_close (req_fields (as3 name fs b)) = true) by (unfold as3; rewrite C; apply says_so).
  assert (P : exists p, In p [Bad;Misdirected;Forbidden] /\ policy (as3 name fs b) = Some p).
  { unfold policy. rewrite M, S. destruct (RefPolicy.destination _) as [u i|st|].
    - exists Forbidden. split; [cbn; auto|]. change (supported s_CONNECT) with true. change (bytes_eqb s_CONNECT s_CONNECT) with true. cbn [negb andb]. now rewrite orb_true_r.
    - destruct (st =? 421); eexists; (split; [|reflexivity]); cbn; auto.
    - eexists. split; [|reflexivity]. cbn. auto. }
  destruct P as (p & I & P). exists p. split; [exact I|]. unfold reply. now rewrite P, M.
Qed.
Theorem connect_refused3 name fs b : is_connect fs = true -> 400 <= rsp_status (decide3 name fs b) < 500.
Proof. intros C. destruct (three_turns_down name fs b C) as (p & I & R). unfold decide3. rewrite R. cbn [fst]. destruct I as [<-|[<-|[<-|[]]]]; cbn; lia. Qed.
Theorem decided3 name fs b m : field_values (U ":method") fs = [m] ->
  let r := decide3 name fs b in fitting3 m r /\ reply (as3 name fs b) false = (r,snd (fst (reply (as3 name fs b) false)),CKeep).
Proof.
  intros M r. assert (C : is_connect fs = bytes_eqb m s_CONNECT) by (unfold is_connect, the; now rewrite M).
  destruct (bytes_eqb m s_CONNECT) eqn:E.
  { destruct (three_turns_down name fs b C) as (p & I & R). unfold r, decide3. rewrite R. cbn [fst snd]. apply bytes_eqb_eq in E. subst m.
    split; [apply fitting3_all; left; eauto|reflexivity]. }
  unfold r, decide3. destruct (reply (as3 name fs b) false) as [[r' w] k] eqn:R. cbn [fst snd].
  assert (M' : req_method (as3 name fs b) = m) by (unfold as3; rewrite C; change (the (U ":method") fs = m); unfold the; now rewrite M).
  apply shape in R as [-> R]; [|now rewrite M'|unfold as3; now rewrite C]. rewrite M' in R. split; [now apply fitting3_all|reflexivity].
Qed.
(** Conditions and the exchange, as for HTTP/1.1. *)
Theorem duties3 name fs b m : field_values (U ":method") fs = [m] -> entry_duties (as3 name fs b) (decide3 name fs b).
Proof. intros M. destruct (decided3 name fs b m M) as (_ & R). exact (entries_met None _ _ _ _ _ R ltac:(discriminate)). Qed.
(** It is given no clock, so its answers carry no Date (RFC 9110 §6.6.1). *)
Theorem undated3 name fs b : HFGenerate.OriginDate HFContext.Should HFGenerate.NoClock (rsp_status (decide3 name fs b)) (rsp_fields (decide3 name fs b)).
Proof.
  unfold decide3. destruct (reply _ _) as [[r w] k] eqn:R. cbn [fst].
  exact (HFGenerate.stamp_ok HFGenerate.NoClock (rsp_status r) (rsp_fields r) I (proj1 (RefConform.undated _ _ _ _ _ R))).
Qed.

(** ** Which target, and may it be served *)
(** The connection as the server knows it: it is secured. *)
Definition secured_in := mkIn None true None.
Lemma scheme_read x : HFUri.u_sch (HFUri.parse_ref (https ++ U "://" ++ x)) = Some https.
Proof.
  assert (S : forall b c y, existsb (byte_eqb c) b = false -> exists r, HFUri.cut c (b ++ y) = (b ++ fst (HFUri.cut c y), r)).
  { intros b c y. unfold HFUri.cut. induction b as [|d b IH]; cbn [existsb Datatypes.app split_first].
    - intros _. destruct (split_first c y) as [[l r]|]; eexists; reflexivity.
    - intros E. apply orb_false_iff in E as [E1 E2]. assert (E3 : byte_eqb d c = false) by (destruct (byte_eqb d c) eqn:Q; [apply byte_eqb_eq in Q; subst d; now rewrite (proj2 (byte_eqb_eq c c) eq_refl) in E1|reflexivity]). rewrite E3. destruct (IH E2) as (r & Q). destruct (split_first c (b ++ y)) as [[l z]|]; injection Q as Q1 Q2; eexists; cbn; rewrite Q1; reflexivity. }
  unfold HFUri.parse_ref. change (https ++ U "://" ++ x) with ((https ++ U "://") ++ x). destruct (S (https ++ U "://") x23 x eq_refl) as (r1 & ->). destruct (S (https ++ U "://") x3f (fst (HFUri.cut x23 x)) eq_refl) as (r2 & ->). generalize (fst (HFUri.cut x3f (fst (HFUri.cut x23 x)))). intros y.
  cbn. destruct (HFUri.to_slash y). reflexivity.
Qed.
(** Nothing is given of a resource unless the request names this server's
    own origin; and then the target, read as RFC 9110 §7.1 says for a
    request in origin form on a secured connection, is an https one there. *)
Record served3 name fs b : Prop := {
  sv_ours : ours name fs = true;
  sv_target : exists u, target_of secured_in (as3 name fs b) = Some u /\ origin_of u = site https name }.
Theorem granted_served name fs b m : field_values (U ":method") fs = [m] -> ((exists r, the (U ":path") fs = x2f :: r) \/ the (U ":path") fs = [x2a]) -> granted (decide3 name fs b) = true -> served3 name fs b.
Proof.
  intros M P G. destruct (ed_admission _ _ (duties3 name fs b m M)) as [A K]. destruct (K G) as (T & u & i & Tu & Iu & _ & R). clear K. specialize (A G).
  assert (C : is_connect fs = false).
  { destruct (is_connect fs) eqn:C; [|reflexivity]. destruct (three_turns_down name fs b C) as (p & I & Q). unfold decide3 in G. rewrite Q in G. cbn [fst] in G. destruct I as [<-|[<-|[<-|[]]]]; discriminate. }
  assert (O : ours name fs = true).
  { destruct (ours name fs) eqn:O; [reflexivity|exfalso]. destruct A as [A|[_ A]]; [discriminate|]. enough (X : https_target (as3 name fs b) = true) by (specialize (A X); discriminate).
    unfold https_target. rewrite Tu, Iu. clear -Tu Iu C O M. unfold target_of, as3 in Tu. rewrite C, O in Tu. cbn [req_method req_target] in Tu.
    assert (F : form_of (the (U ":method") fs) (https ++ U "://" ++ hd [] (named fs) ++ the (U ":path") fs) = FAbsolute) by (unfold form_of; change (bytes_eqb (the (U ":method") fs) s_CONNECT) with (is_connect fs); rewrite C; reflexivity).
    rewrite F in Tu. assert (Eu : u = HFUri.parse_ref (https ++ U "://" ++ hd [] (named fs) ++ the (U ":path") fs)) by congruence. unfold ident_of, origin_of in Iu. rewrite Eu, scheme_read in Iu.
    destruct (HFUri.u_auth _); [|discriminate]. cbn in Iu. injection Iu as <-. reflexivity. }
  split; [exact O|]. clear A T R Iu i. unfold ours in O. apply andb_true_iff in O as [Sc O]. destruct (named fs) as [|a [|]] eqn:Na; try discriminate. apply bytes_eqb_eq in O. subst a.
  assert (H : host_field (as3 name fs b) = name).
  { unfold host_field, as3. rewrite C, Na. cbn [req_fields map Datatypes.app]. unfold field_values. cbn [filter fst]. change (bytes_eqb (lower s_host) s_host) with true. cbv iota. cbn [map snd].
    replace (map snd (filter _ (filter ordinary fs))) with (@nil bytes); [reflexivity|]. clear. induction fs as [|f fs IH]; [reflexivity|]. cbn [filter]. destruct (ordinary f) eqn:O; [|exact IH]. cbn [filter].
    unfold ordinary in O. apply andb_true_iff in O as [_ O]. apply negb_true_iff in O. rewrite O. exact IH. }
  assert (T : req_target (as3 name fs b) = the (U ":path") fs) by (unfold as3, ours; rewrite C, Sc, Na, (proj2 (bytes_eqb_eq _ _) eq_refl); reflexivity).
  assert (X : forall x, named_auth clear_in name = Some x -> x = name /\ named_auth secured_in name = Some name) by (intros x; unfold named_auth; destruct (Spec.host_of name); [discriminate|intros [= <-]; auto]).
  unfold target_of in *. rewrite H, T in *. unfold form_of in *. replace (bytes_eqb (req_method (as3 name fs b)) s_CONNECT) with false in * by (unfold as3; rewrite C; exact (eq_sym C)).
  destruct P as [(r & P)|P]; rewrite P in *.
  - change (bytes_eqb (x2f :: r) [x2a]) with false in *. change (byte_eqb x2f x2f) with true in *. cbv iota in *. destruct (named_auth clear_in name) as [x|] eqn:Nm; [|discriminate]. destruct (X _ eq_refl) as [_ ->].
    destruct (HFUri.cut _ _) as [p q]. eexists. split; [reflexivity|reflexivity].
  - change (bytes_eqb [x2a] [x2a]) with true in *. cbv iota in *. destruct (named_auth clear_in name) as [x|] eqn:Nm; [|discriminate]. destruct (X _ eq_refl) as [_ ->]. eexists. split; [reflexivity|reflexivity].
Qed.

(** ** The requests of the client *)
(** Method, path and content; the connection names the authority. *)
Definition job3 := (bytes * bytes * bytes)%type.
Definition job_method (j : job3) := fst (fst j).
Definition job_path (j : job3) := snd (fst j).
Definition job_body (j : job3) := snd j.
Definition ask3 name (j : job3) : list field :=
  let '(m,p,b) := j in
  [(U ":method",m);(U ":scheme",https);(U ":authority",name);(U ":path",p)] ++
  if negb (is_nil b) || SenderRules.anticipates_content m then [(s_content_length,H1Ser.dec (length b))] else [].
Definition fits (fs : list field) := forallb sized fs && (length (put_section 0 0 (map plain_line fs)) <? vlimit).
(** The jobs that can be sent: an https URI for its method, a head section
    of one frame, and content only where the method has a use for it. *)
Definition job3_ok name (j : job3) :=
  let '(m,p,b) := j in let fs := ask3 name j in
  aimed m https name p fs && request_ok m (says fs b) && fits fs && (is_nil b || SenderRules.anticipates_content m).
Theorem job_sent name j : job3_ok name j = true ->
  fits (ask3 name j) = true /\ request_ok (job_method j) (says (ask3 name j) (job_body j)) = true /\
  HFTranslateTarget.projected HFTranslateTarget.H3 (job_method j) (web_ref https name (job_path j)) (ask3 name j) /\
  request_origin (ask3 name j) = site https name.
Proof.
  destruct j as [[m p] b]. unfold job3_ok. rewrite !andb_true_iff. intros [[[A R] F] _]. destruct (aimed_ok HFTranslateTarget.H3 _ _ _ _ _ A) as (A1 & A2 & _). auto.
Qed.
(** No exception from RFC 9110 §8.6 is claimed. *)
Theorem job_length name (j : job3) : let '(m,p,b) := j in
  HFLengthPolicy.ua_length (SenderRules.anticipates_content m = true \/ b <> []) (SenderRules.anticipates_content m = true) b (ask3 name j) False False.
Proof.
  destruct j as [[m p] b]. unfold HFLengthPolicy.ua_length, HFLengthPolicy.exclusive, HFLengthPolicy.optional_count, HFLengthPolicy.has_length,
    HFLengthPolicy.no_transfer, HFLengthPolicy.recommended, HFLengthPolicy.indicates, HFLengthPolicy.length_values.
  assert (V : field_values s_content_length (ask3 name (m,p,b)) = (if negb (is_nil b) || SenderRules.anticipates_content m then [H1Ser.dec (length b)] else []) /\
    field_values s_transfer_encoding (ask3 name (m,p,b)) = []) by (unfold ask3; destruct (_ || _); split; reflexivity).
  destruct V as [-> ->]. split; [reflexivity|]. split; [|split].
  - destruct (_ || _); [right|now left]. exists (H1Ser.dec (length b)). split; [reflexivity|]. exact (H1Ser.dec_ok _).
  - intros X _. left. replace (negb (is_nil b) || SenderRules.anticipates_content m) with true; [discriminate|]. destruct X as [X|X]; [now rewrite X, orb_true_r|now destruct b].
  - intros -> N. left. cbn [is_nil negb orb]. destruct (SenderRules.anticipates_content m); [now destruct N|reflexivity].
Qed.

(** ** The sections of the server fit in a frame *)
Lemma put_short tag k n : 1 <= k <= 8 -> n <= 126 -> length (HFQpackAudit.prefixed tag k (N.of_nat n)) <= 2.
Proof.
  intros K L. unfold HFQpackAudit.prefixed. cbn [length]. unfold HFQpackAudit.suffix. destruct (N.ltb _ _); [cbn; lia|].
  set (x := (N.of_nat n - _)%N). assert (X : (x < 128)%N) by lia. cbn [HFQpackAudit.digits]. rewrite (proj2 (N.ltb_lt _ _) X). cbn. lia.
Qed.
Lemma brief_fits fs : forallb RefH2Wire.brief fs = true -> length fs <= 5 -> fits fs = true.
Proof.
  intros B L. unfold fits. apply andb_true_iff. split; [apply forallb_forall; intros f I; rewrite forallb_forall in B; now apply brief_sized, B|].
  assert (E : length (flat_map put_line (map plain_line fs)) <= 256 * length fs).
  { clear L. induction fs as [|f fs IH]; [cbn; lia|]. cbn [forallb] in B. apply andb_true_iff in B as [B1 B2]. cbn [map flat_map]. rewrite length_app. specialize (IH B2).
    enough (length (put_line (plain_line f)) <= 256) by (cbn [length]; lia). unfold plain_line. destruct (static_row f) as [i|] eqn:Sr.
    - apply static_right in Sr as [_ Sr]. cbn [put_line]. pose proof (put_short 192 6 i ltac:(lia) ltac:(lia)). lia.
    - destruct f as [n v]. unfold RefH2Wire.brief in B1. cbn [fst snd] in B1. rewrite andb_true_iff, !Nat.leb_le in B1. destruct B1 as [B3 B4]. cbn [put_line]. unfold put_text. rewrite !length_app.
      pose proof (put_short 32 3 (length n) ltac:(lia) B3). pose proof (put_short 0 7 (length v) ltac:(lia) B4). lia. }
  apply Nat.ltb_lt. unfold put_section. rewrite !length_app. change (length (HFQpackAudit.prefixed 0 8 (N.of_nat (HFQpackSection.encode_required 0 0)))) with 1. change (length (HFQpackAudit.prefixed 0 7 0)) with 1. unfold vlimit. lia.
Qed.
Theorem answer_fits name fs b m : field_values (U ":method") fs = [m] -> fits (section_of (decide3 name fs b)) = true.
Proof.
  intros M. destruct (decided3 name fs b m M) as [F _]. destruct (f3_brief _ _ F) as [_ L]. apply brief_fits; [|exact L]. unfold section_of. cbn [forallb]. apply andb_true_iff. split.
  - reflexivity.
  - apply forallb_forall. intros f I. now apply filter_In in I.
Qed.
