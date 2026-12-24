(** * HF-I-D, the client receives (HF35)

    HF-I-C ended with the answer [r] the server chose ([HFTurn.Turn]).
    Here the server writes it ([Writes], on the wire of [RSer.rser]),
    after its interim responses, and a client of any profile reads the
    octets with [Response.Exchange].  [Direct] is the complete round trip
    between a client and an origin server; [direct_sees] says that the
    client ends up with the answer that was chosen.

    The last part is about a 206: which ranges it holds is read from the
    Content-Range of each part (§15.3.7), and from nothing else. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Exec Prefix Response H1Ser RSer Conditional Range Cache CacheMore Origin Server Proxy
  Client206 ClientReq HFContext HFConditional HFProcessing HFStatus HFMethod HFExchange HFTarget HFClient HFTurn HFMedia.
Import ListNotations.

(** ** The server writes *)

(** [w] is the answer [r] as HTTP/1.1 sends it: its status, content and
    fields, with a Content-Length where [r] left it open.  Where [r] has
    no Date the server may add one, in the format to be sent; when it has
    to is [HFGenerate.OriginDate] (§6.6.1). *)
Definition Writes (r : resp) (w : response) : Prop :=
  rsp_version w = (1, 1) /\ rsp_status w = status r /\ rsp_body w = rbody r /\
  (forall n, n <> s_content_length -> n <> s_date -> field_values n (rsp_fields w) = field_values n (rfields r)) /\
  (field_values s_date (rsp_fields w) = values s_date r \/
   (values s_date r = [] /\ exists t, field_values s_date (rsp_fields w) = [imf_render t])) /\
  (values s_content_length r <> [] -> field_values s_content_length (rsp_fields w) = values s_content_length r).

Definition write (m : bytes) (r : resp) : response :=
  mkResponse (1, 1) (status r) []
    (rfields r ++ if bodiless m (status r) || negb (is_nil_list (values s_content_length r)) then []
                  else [(s_Content_Length, dec (length (rbody r)))]) (rbody r) [].

Lemma write_values m r n : field_values n (rsp_fields (write m r)) = field_values n (rfields r) ++
  if bodiless m (status r) || negb (is_nil_list (values s_content_length r)) then []
  else if bytes_eqb s_content_length n then [dec (length (rbody r))] else [].
Proof.
  cbn [write rsp_fields]. rewrite H1Ser.field_values_app. f_equal.
  destruct (_ || _); [reflexivity|]. unfold field_values. cbn [filter fst map snd]. change (lower s_Content_Length) with s_content_length.
  destruct (bytes_eqb s_content_length n); reflexivity.
Qed.

Lemma write_others m r n : n <> s_content_length -> field_values n (rsp_fields (write m r)) = field_values n (rfields r).
Proof.
  intros N. rewrite write_values. replace (bytes_eqb s_content_length n) with false; [destruct (_ || _); apply app_nil_r|].
  symmetry. apply not_true_iff_false. intros E. apply bytes_eqb_eq in E. congruence.
Qed.
Theorem write_writes m r : Writes r (write m r).
Proof.
  unfold Writes. do 3 (split; [reflexivity|]). split; [|split].
  - intros n N _. exact (write_others m r n N).
  - left. apply write_others. discriminate.
  - intros N. rewrite write_values. destruct (values s_content_length r) eqn:E; [congruence|]. cbn [is_nil_list negb]. rewrite orb_true_r, app_nil_r. exact E.
Qed.

(** What HTTP/1.1 asks of an answer beyond [Framed]: strict field lines,
    and the rules about Upgrade; each is a property of the fields the
    application chose. *)
Record Sendable (q : request) (r : resp) : Prop := {
  sn_fields : forallb field_ok (rfields r) = true;
  sn_te : values s_transfer_encoding r = [];
  sn_lists : sender_lists_ok (rfields r) = true;
  sn_upgrade : values s_upgrade r = [] \/ (mem s_upgrade (conn_options (rfields r)) = true /\ elems_lower s_upgrade (rfields r) <> []);
  sn_length : bodiless (req_method q) (status r) = true -> cl_fwd_ok (rfields r) = true
}.

(** ** The client reads *)

(** The octets of one exchange, read by the client that sent [q]; [seen]
    are the interim responses and the final one. *)
Definition Sees (rp : RProfile) (q : request) (ws seen : list response) : Prop :=
  forall eof y, exists k, Response.Exchange rp eof (offers_upgrade q) (req_method q) (concat (map rser ws) ++ y) seen y k.

(** It needs to know no code but its class (§15). *)
Definition understood (u : nat -> bool) (w : response) : nat := interpret u (rsp_status w).
Definition final_of (seen : list response) : option response := last (map Some seen) None.

Lemma offers_sim q q' : req_sim q q' -> offers_upgrade q = offers_upgrade q'.
Proof.
  intros (_ & _ & _ & F & _). apply (field_values_sim s_upgrade) in F. unfold offers_upgrade, elems_lower.
  assert (E : map sq (list_elems (field_values s_upgrade (req_fields q))) = map sq (list_elems (field_values s_upgrade (req_fields q')))).
  { rewrite <- !list_elems_sq, F. reflexivity. }
  destruct (list_elems (field_values s_upgrade (req_fields q))), (list_elems (field_values s_upgrade (req_fields q')));
    try discriminate E; reflexivity.
Qed.

(** What a conforming server writes for the request it read is read by the
    client that sent it, whatever the profiles. *)
Theorem server_seen rp q q' ws : req_sim q q' -> server_ok q' ws = true ->
  exists seen, Sees rp q ws seen /\ Forall2 rsp_sim ws seen.
Proof.
  intros S K. exists ws. split.
  - intros eof y. pose proof (offers_sim _ _ S) as O. destruct S as (M & _). rewrite M, O.
    unfold server_ok in K. rewrite !andb_true_iff in K. destruct K as [[Hs Hall] _].
    apply exchange_ser; [exact Hs| |].
    + apply forallb_forall. intros r Hr. apply one_ok_rser. eapply forallb_forall in Hall; eauto.
    + apply forallb_forall. intros r Hr. eapply forallb_forall in Hall; [|exact Hr].
      unfold one_ok, offers_upgrade in *. rewrite !andb_true_iff in Hall. destruct Hall as [[[[[_ _] H101] _] _] _].
      destruct (rsp_status r =? 101); [|apply orb_true_r]. cbn [negb orb] in H101.
      rewrite !andb_true_iff in H101. destruct H101 as [[H1 _] _]. rewrite H1. reflexivity.
  - clear. induction ws as [|w ws IH]; constructor; [|exact IH]. repeat split; try reflexivity; apply fs_sim_refl.
Qed.

(** There is one reading. *)
Theorem sees_unique rp rp' q ws s1 s2 : Sees rp q ws s1 -> Sees rp' q ws s2 -> Forall2 rsp_sim s1 s2.
Proof. intros H K. destruct (H true []) as (k & E). destruct (K true []) as (k' & E'). exact (proj1 (exchange_unique _ _ _ _ _ _ _ _ _ _ _ _ E E')). Qed.

(** ** The direct round trip *)
Section Direct.
Context {St : Type} (A : app St) (L : local).

(** Client, request on the wire, server, method and conditions, answer on
    the wire after [ls] interim ones, client.  [q'] is the request as the
    server received it: what it checks and answers. *)
Inductive DirectVia (lv : level) (c : client) (p : Profile) (rp : RProfile) (s : St) (q q' : request) (ls : list response) (s' : St) (r : resp)
  (seen : list response) : Prop :=
| D_trip w : ClientReq lv c q -> Reads p q q' -> req_sim q q' -> Exchange A L lv s q' s' r ->
    Writes r w -> server_ok q' (ls ++ [w]) = true -> Sees rp q (ls ++ [w]) seen ->
    DirectVia lv c p rp s q q' ls s' r seen.
Definition Direct (lv : level) (c : client) (p : Profile) (rp : RProfile) (s : St) (q : request) (s' : St) (r : resp)
  (seen : list response) : Prop := exists q' ls, DirectVia lv c p rp s q q' ls s' r seen.

Theorem direct_turn lv c p rp s q s' r seen : Direct lv c p rp s q s' r seen -> Turn A L lv c p s q s' r.
Proof. intros (q' & ls & [w C R S X _ _ _]). exact (T_turn A L lv c p s q s' r q' C R S X). Qed.

Lemma last_app {T} (l : list T) x : last (map Some (l ++ [x])) None = Some x.
Proof. rewrite map_app. apply last_last. Qed.

(** The client sees the answer the server chose: status, content, and
    every field up to runs of spaces; and a Date the server added, if the
    answer had none.  Interim responses change nothing
    about it, whether the client knows their codes or not (§15.2). *)
Theorem direct_sees lv c p rp s q s' r seen : Direct lv c p rp s q s' r seen ->
  exists ls f, seen = ls ++ [f] /\ final_of seen = Some f /\ rsp_status f = status r /\ rsp_body f = rbody r /\
    Forall (fun i => interim (rsp_status i) = true) ls /\
    (forall n, n <> s_content_length -> n <> s_date -> map sq (field_values n (rsp_fields f)) = map sq (values n r)) /\
    (map sq (field_values s_date (rsp_fields f)) = map sq (values s_date r) \/
     (values s_date r = [] /\ exists t, map sq (field_values s_date (rsp_fields f)) = [sq (imf_render t)])).
Proof.
  intros (q' & ls & [w _ _ S _ (_ & W1 & W2 & W3 & W4 & _) K V]).
  destruct (server_seen rp q q' _ S K) as (seen' & V' & F). pose proof (sees_unique _ _ _ _ _ _ V' V) as U.
  assert (F' : Forall2 rsp_sim (ls ++ [w]) seen).
  { clear - F U. revert seen U. induction F as [|a b l l' H _ IH]; intros seen U; inversion U; subst; constructor; eauto using rsp_sim_trans. }
  apply Forall2_app_inv_l in F' as (ls' & fl & F1 & F2 & ->). inversion F2 as [|? f ? ? H H0]; subst. inversion H0; subst.
  destruct H as (_ & H1 & _ & H2 & H3 & _). exists ls', f. split; [reflexivity|]. split; [apply last_app|]. split; [congruence|].
  split; [congruence|]. split.
  - unfold server_ok in K. rewrite !andb_true_iff in K. destruct K as [[Sh _] _]. clear - Sh F1.
    revert ls' F1. induction ls as [|a ls IH]; intros ls' F1; inversion F1 as [|? b ? l' H1 H2]; subst; constructor.
    + destruct H1 as (_ & E & _). rewrite <- E. destruct ls; cbn in Sh; apply andb_true_iff in Sh; apply Sh.
    + apply IH; [|exact H2]. destruct ls; cbn in Sh; apply andb_true_iff in Sh; apply Sh.
  - split; [intros n N N'; rewrite <- (field_values_sim n _ _ H2), (W3 n N N'); reflexivity|]. rewrite <- (field_values_sim s_date _ _ H2).
    destruct W4 as [E|(E & t & E')]; [left; rewrite E; reflexivity|right]. split; [exact E|]. exists t. rewrite E'. reflexivity.
Qed.

(** What a client that does not know the code makes of it: the class. *)
Theorem direct_class lv c p rp s q s' r seen u f : Direct lv c p rp s q s' r seen -> final_of seen = Some f ->
  recv_class (understood u f) = recv_class (status r).
Proof.
  intros D E. destruct (direct_sees _ _ _ _ _ _ _ _ _ D) as (ls & f' & _ & E' & S & _). rewrite E in E'. injection E' as <-.
  unfold understood. rewrite interpret_class, S. reflexivity.
Qed.

Lemma dec_flr n : matchb field_line_rest (dec n) = true.
Proof.
  destruct (dec_ok n) as [D _]. apply matchb_spec. set (d := dec n) in *. clearbody d.
  assert (H : Forall (fun b => matchb field_vchar [b] = true) d) by (apply (alpha_ok_sound _ content_length); [vm_compute; reflexivity|exact D]).
  change d with ([] ++ d). apply MSeq; [apply MStarNil|]. rewrite <- (app_nil_r d). apply MSeq; [|apply MStarNil].
  clear D. induction H as [|b l H _ IH]; [apply MStarNil|]. change (b :: l) with ([b] ++ l). apply MStarCons; [|exact IH].
  rewrite <- (app_nil_r [b]). apply MSeq; [apply matchb_spec; exact H|]. apply MAltR. constructor.
Qed.
Lemma dec_trim n : trim (dec n) = dec n.
Proof.
  destruct (dec_ok n) as [D _]. set (d := dec n) in *. clearbody d.
  assert (H : Forall (fun b => is_sp_htab b = false) d).
  { apply (alpha_ok_sound (fun b => negb (is_sp_htab b)) content_length) in D; [|vm_compute; reflexivity].
    eapply Forall_impl; [|exact D]. cbv beta. intros b H. apply negb_true_iff in H. exact H. }
  assert (LT : forall u, Forall (fun b => is_sp_htab b = false) u -> ltrim u = u) by (intros u X; destruct X as [|b u X _]; [reflexivity|cbn [ltrim]; rewrite X; reflexivity]).
  unfold trim, rtrim. rewrite (LT d H), (LT (rev d)) by (apply Forall_rev; exact H). apply rev_involutive.
Qed.
Lemma cl_field_ok n : field_ok (s_Content_Length, dec n) = true.
Proof.
  unfold field_ok. cbn [fst snd]. rewrite dec_flr, dec_trim. change (matchb field_name s_Content_Length) with true. cbn [andb].
  apply bytes_eqb_eq. reflexivity.
Qed.

Lemma required_required r : Required r -> required_fields (status r) (rfields r) = true.
Proof.
  intros R. assert (P : forall st n, In (st, n) required_table -> negb (status r =? st) || negb (is_nil_list (field_values n (rfields r))) = true).
  { intros st n I. destruct (Nat.eqb_spec (status r) st) as [E|_]; [|reflexivity]. cbn [negb orb].
    pose proof (R n ltac:(rewrite E; exact I)) as X. unfold values in X. destruct (field_values n (rfields r)); [congruence|reflexivity]. }
  unfold required_fields. rewrite (P 405 s_allow), (P 401 s_www_auth), (P 407 s_proxy_auth) by (cbn; tauto). reflexivity.
Qed.

Lemma exchange_final lv s q s' r : Exchange A L lv s q s' r -> 200 <= status r < 600.
Proof.
  intros H. inversion H; subst.
  - match goal with X : MethodSem _ _ _ _ _ _ |- _ => destruct X as (s1 & E & _) end. exact (proj1 (effect_final A _ _ _ _ _ E)).
  - match goal with X : _ \/ _ |- _ => destruct X as [->|[->| ->]] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end.
    + match goal with X : Gen304 _ _ _ _ _ |- _ => destruct X as (E & _) end. lia.
    + lia.
    + match goal with X : is_2xx _ = true |- _ => apply not_2xx in X end. lia.
  - match goal with X : _ \/ _ |- _ => destruct X as [->| ->] end;
      match goal with X : Processing _ _ _ _ |- _ => inversion X; subst end.
    + match goal with X : Gen206 _ _ _ _ _ _ _ _ |- _ => destruct X as (E & _) end. lia.
    + match goal with X : Gen416 _ _ _ _ |- _ => destruct X as (E & _) end. lia.
  - match goal with X : RejectOk _ _ _ _ _ |- _ => destruct X as (_ & X' & _) end.
    unfold is_4xx in X'. apply andb_true_iff in X' as [X1 X2]. apply Nat.leb_le in X1. apply Nat.ltb_lt in X2. lia.
Qed.

(** An answer that obeys the method, the status code and §8.6 needs only
    legal fields to be sent. *)
Lemma write_one_ok q r : Framed (req_method q) r -> 200 <= status r < 600 -> Required r ->
  Sendable q r -> one_ok q (write (req_method q) r) = true.
Proof.
  intros [F1 F2 F3] S R [N1 N2 N3 N4 N5]. pose proof (required_required r R) as RF. set (w := write (req_method q) r).
  assert (WV : forall n, n <> s_content_length -> field_values n (rsp_fields w) = values n r) by (intros n N; exact (write_others (req_method q) r n N)).
  assert (SF : rsp_status w = status r) by reflexivity. assert (SB : rsp_body w = rbody r) by reflexivity.
  assert (CLN : bodiless (req_method q) (status r) || negb (is_nil_list (values s_content_length r)) = true ->
                field_values s_content_length (rsp_fields w) = values s_content_length r).
  { intros X. unfold w. rewrite write_values, X. apply app_nil_r. }
  destruct (dec_ok (length (rbody r))) as [D1 D2].
  assert (CLD : bodiless (req_method q) (status r) || negb (is_nil_list (values s_content_length r)) = false ->
                field_values s_content_length (rsp_fields w) = [dec (length (rbody r))]).
  { intros X. unfold w. rewrite write_values, X. apply orb_false_iff in X as [_ X]. unfold values in X.
    destruct (field_values s_content_length (rfields r)); [reflexivity|discriminate X]. }
  assert (OK : rser_ok (req_method q) w = true).
  { unfold rser_ok. rewrite SF. rewrite (WV s_transfer_encoding) by discriminate. rewrite N2.
    replace (forallb field_ok (rsp_fields w)) with true.
    2: { symmetry. cbn [w write rsp_fields]. rewrite forallb_app, N1. destruct (_ || _); [reflexivity|]. cbn [forallb andb]. rewrite andb_true_r.
         apply cl_field_ok. }
    replace (100 <=? status r) with true by (symmetry; apply Nat.leb_le; lia).
    replace (status r <? 600) with true by (symmetry; apply Nat.ltb_lt; lia).
    unfold rframe_ok. rewrite SF, SB. change (matchb reason_phrase (rsp_reason w)) with true.
    change (bytes_eqb (trim_lws (SP :: rsp_reason w)) (rsp_reason w)) with true. cbn [w write rsp_version fst snd rsp_trailers is_nil_list Nat.eqb andb].
    fold w. destruct (bodiless (req_method q) (status r)) eqn:B.
    - rewrite (F1 (or_introl eq_refl)). cbn [is_nil andb]. rewrite CLN by reflexivity. unfold cl_fwd_ok. rewrite CLN by reflexivity.
      specialize (N5 eq_refl). unfold cl_fwd_ok in N5. unfold values. rewrite N5, andb_true_r.
      destruct (no_cl (req_method q) (status r)) eqn:N; [|reflexivity]. destruct (F2 eq_refl) as [X _]. unfold values in X. rewrite X. reflexivity.
    - destruct (is_nil_list (values s_content_length r)) eqn:C.
      + unfold cl_ok. rewrite CLD by reflexivity. cbn [is_nil_list negb andb]. apply matchb_spec in D1. rewrite D1, D2, Nat.eqb_refl. reflexivity.
      + unfold cl_ok. rewrite CLN by reflexivity. destruct (F3 eq_refl) as [X|X]; [rewrite X in C; discriminate C|]. rewrite C. exact X. }
  assert (EU : elems_lower s_upgrade (rsp_fields w) = elems_lower s_upgrade (rfields r)) by (unfold elems_lower; rewrite (WV s_upgrade) by discriminate; reflexivity).
  unfold one_ok. cbv zeta. rewrite OK, SF, SB, EU.
  replace (is_1xx (status r)) with false by (symmetry; unfold is_1xx; apply andb_false_iff; right; apply Nat.ltb_ge; lia).
  replace (status r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [negb orb andb].
  assert (CO : conn_options (rsp_fields w) = conn_options (rfields r)) by (unfold conn_options; rewrite (WV s_connection) by discriminate; reflexivity).
  assert (U1 : negb (status r =? 426) || negb (is_nil_list (elems_lower s_upgrade (rfields r))) = true).
  { destruct (Nat.eqb_spec (status r) 426) as [E|_]; [|reflexivity]. cbn [negb orb].
    destruct N4 as [X|[_ X]]; [exfalso; apply (R s_upgrade); [rewrite E; cbn; tauto|exact X]|].
    destruct (elems_lower s_upgrade (rfields r)); [congruence|reflexivity]. }
  assert (U2 : is_nil_list (elems_lower s_upgrade (rfields r)) || mem s_upgrade (conn_options (rsp_fields w)) = true).
  { rewrite CO. destruct N4 as [X|[X _]]; [unfold elems_lower; unfold values in X; rewrite X; reflexivity|rewrite X; apply orb_true_r]. }
  assert (U3 : negb (status r =? 205) || is_nil (rbody r) = true).
  { destruct (Nat.eqb_spec (status r) 205) as [E|_]; [|reflexivity]. rewrite (F1 (or_intror E)). reflexivity. }
  assert (U4 : required_fields (status r) (rsp_fields w) = true).
  { unfold required_fields in *. rewrite (WV s_allow), (WV s_www_auth), (WV s_proxy_auth) by discriminate. exact RF. }
  assert (U5 : sender_lists_ok (rsp_fields w) = true).
  { unfold sender_lists_ok in *. apply andb_true_iff in N3 as [X Y]. apply andb_true_iff. split.
    - unfold no_empty_elems in *. rewrite forallb_forall in X |- *. intros n I. rewrite (WV n); [exact (X n I)|].
      cbn in I. repeat (destruct I as [<-|I]; [discriminate|]). destruct I.
    - unfold cc_delta_ok in *. rewrite (WV sl_cache_control) by discriminate. exact Y. }
  rewrite U1, U2, U3, U4, U5. reflexivity.
Qed.

(** Whatever a client may send comes back answered, if to each request
    the application has an answer with legal fields. *)
Theorem direct_nonempty c p rp s q : ClientReq Should c q ->
  (forall q', exists s' r, Exchange A L Should s q' s' r /\ Sendable q' r) ->
  exists s' r seen, Direct Should c p rp s q s' r seen.
Proof.
  intros C H. pose proof (client_ok_ser _ (proj1 C)) as O. destruct (ser_all_profiles p q [] O) as (q' & c' & E & S).
  destruct (H q') as (s' & r & X & N).
  assert (K : one_ok q' (write (req_method q') r) = true).
  { apply write_one_ok; [exact (exchange_framed _ _ _ _ _ _ _ X)|exact (exchange_final _ _ _ _ _ X)|exact (exchange_required _ _ _ _ _ _ _ X)|exact N]. }
  pose proof (exchange_final _ _ _ _ _ X) as F.
  assert (SO : server_ok q' ([] ++ [write (req_method q') r]) = true).
  { unfold server_ok. cbn [List.app shape_ok forallb existsb]. rewrite K. change (rsp_status (write (req_method q') r)) with (status r).
    replace (interim (status r)) with false.
    2: { symmetry. unfold interim. apply andb_false_iff. left. apply andb_false_iff. right. apply Nat.ltb_ge. lia. }
    replace (status r =? 101) with false by (symmetry; apply Nat.eqb_neq; lia). cbn [negb andb orb]. rewrite !andb_false_r. reflexivity. }
  destruct (server_seen rp q q' _ S SO) as (seen & V & _). exists s', r, seen, q', []. eapply D_trip; eauto.
  - intros y. exists c'. rewrite app_nil_r in E. exact (spec_prefix_accept p (ser q) y q' [] c' E).
  - apply write_writes.
Qed.

End Direct.

(** ** What a 206 holds (§15.3.7) *)

(** One body part as the client reads it. *)
Record bpart := mkPart { b_fields : list field; b_data : bytes }.
(** The range of a part is what its own Content-Range says; without a
    valid one, or with the wrong amount of data, it has none. *)
Definition placed (fs : list field) (d : bytes) : option (nat * bytes) :=
  match client_part fs with
  | Some (CRSat a z _) | Some (CRSatU a z) => if (a <=? z) && (length d =? S z - a) then Some (a, d) else None
  | _ => None
  end.

(** [Holds206 r l]: read by Content-Type and Content-Range, the response
    [r] holds the pieces [l], each with its first position.  The client's
    request is not an argument: what it asked for tells it nothing.  The
    body may be laid out in any way [MultiBody] has. *)
Definition PartOf (b : bpart) (t : bytes) : Prop := PartText (b_fields b) (b_data b) t /\ Forall (fun f => field_ok f = true) (b_fields b).
Definition Holds206 (r : resp) (l : list (nat * bytes)) : Prop :=
  status r = 206 /\
  ((exists p, placed (rfields r) (rbody r) = Some p /\ l = [p]) \/
   (values s_content_range r = [] /\ exists v m bnd ts ps, values s_content_type r = [v] /\ MediaText m v /\ ByteRanges m bnd /\
      MultiBody false bnd ts (rbody r) /\ Apart bnd ts /\ Forall2 PartOf ps ts /\ map Some l = map (fun b => placed (b_fields b) (b_data b)) ps)).
(** There is one way to read it. *)
Lemma parts_one ps ps' ts : Forall2 PartOf ps ts -> Forall2 PartOf ps' ts -> ps = ps'.
Proof.
  intros F. revert ps'. induction F as [|b t ps ts [P K] _ IH]; intros ps' F'; inversion F' as [|b' ? ps1 ? [P' K'] F1]; subst; [reflexivity|]. rewrite (IH _ F1). f_equal.
  assert (OK : forall fs, Forall (fun f => field_ok f = true) fs -> Forall LineOk fs) by (intros fs; apply Forall_impl; exact field_line_ok).
  destruct (part_one _ _ _ _ _ (OK _ K) (OK _ K') P P') as [E1 E2]. destruct b, b'. cbn [b_fields b_data] in *. congruence.
Qed.
Theorem holds_one r l l' : Holds206 r l -> Holds206 r l' -> l = l'.
Proof.
  assert (NP : forall p, placed (rfields r) (rbody r) = Some p -> values s_content_range r = [] -> False).
  { intros p H N. unfold placed, client_part in H. unfold values in N. rewrite N in H. discriminate H. }
  intros [_ [(p & P & ->)|(N & v & m & bnd & ts & ps & V & M & R & MB & A & F & E)]] [_ [(p' & P' & ->)|(N' & v' & m' & bnd' & ts' & ps' & V' & M' & R' & MB' & A' & F' & E')]].
  - congruence.
  - destruct (NP _ P N').
  - destruct (NP _ P' N).
  - rewrite V in V'. injection V' as <-. pose proof (media_one _ _ _ M M') as <-. destruct R as (_ & _ & R), R' as (_ & _ & R'). rewrite R in R'. injection R' as <-.
    rewrite (multi_one _ _ _ _ _ _ MB MB' A A') in F. rewrite (parts_one _ _ _ F F') in E. rewrite <- E' in E. clear -E. revert l' E. induction l as [|x l IH]; intros [|y l'] E; try discriminate E; [reflexivity|]. injection E as -> E. rewrite (IH _ E). reflexivity.
Qed.

(** And every legal one has a reading: a part whose Content-Range, in any
    text, says a range of the length of its data. *)
Definition LegalPart (t : bytes) : Prop := exists fs d v c a z, PartText fs d t /\ Forall (fun f => field_ok f = true) fs /\
  field_values s_content_range fs = [v] /\ RangeText c v /\ crange_valid c /\ ((exists len, c = CRSat a z len) \/ c = CRSatU a z) /\ length d = S z - a.
Theorem legal_read r v m bnd ts : status r = 206 -> values s_content_range r = [] -> values s_content_type r = [v] -> MediaText m v -> ByteRanges m bnd ->
  MultiBody false bnd ts (rbody r) -> Apart bnd ts -> Forall LegalPart ts -> exists l, Holds206 r l /\ length l = length ts.
Proof.
  intros S N V M R MB A F. assert (G : exists ps l, Forall2 PartOf ps ts /\ map Some l = map (fun b => placed (b_fields b) (b_data b)) ps /\ length l = length ts).
  { clear -F. induction F as [|t ts (fs & d & v & c & a & z & P & K & E & T & CV & C & L) _ (ps & l & F & G & H)]; [exists [], []; split; [constructor|split; reflexivity]|].
    exists (mkPart fs d :: ps), ((a, d) :: l). split; [constructor; [split; assumption|exact F]|]. split; [|cbn [length]; rewrite H; reflexivity]. cbn [map b_fields b_data]. rewrite G. f_equal. unfold placed, client_part. rewrite E, (proj2 (range_text_iff c v) (conj T CV)).
    assert (W : a <= z) by (destruct C as [[len ->]| ->]; cbn in CV; lia). apply Nat.leb_le in W. destruct C as [[len ->]| ->]; rewrite W, L, Nat.eqb_refl; reflexivity. }
  destruct G as (ps & l & G1 & G2 & G3). exists l. split; [|exact G3]. split; [exact S|]. right. split; [exact N|]. exists v, m, bnd, ts, ps. repeat (split; [assumption|]). exact G2.
Qed.

(** Positions [a..z] the client still has to ask for. *)
Definition Missing (l : list (nat * bytes)) (a z i : nat) : Prop :=
  a <= i <= z /\ forall p, In p l -> ~ (fst p <= i < fst p + length (snd p)).

Definition at_pos (d : bytes) (i : nat) : option byte := nth_error d i.

Lemma placed_part ct d a z : a <= z < length d -> placed (part_fields ct (length d) (a, z)) (partial_body d (a, z)) = Some (a, partial_body d (a, z)).
Proof.
  intros H. unfold placed. rewrite client_part_roundtrip by exact H.
  destruct (partial_body_exact d a z H) as [E _]. rewrite E, Nat.eqb_refl. replace (a <=? z) with true by (symmetry; apply Nat.leb_le; lia).
  reflexivity.
Qed.

Lemma field_placed lv fs d a z : a <= z < length d -> RangeField lv (length d) (a, z) (field_values s_content_range fs) -> placed fs (partial_body d (a, z)) = Some (a, partial_body d (a, z)).
Proof.
  intros H R. destruct (range_field_read lv (length d) (a, z) fs H R) as (c & E & C). cbn [fst snd] in C. unfold placed. rewrite E. destruct (partial_body_exact d a z H) as [L _].
  destruct C as [-> | ->]; rewrite L, Nat.eqb_refl; (replace (a <=? z) with true by (symmetry; apply Nat.leb_le; lia)); reflexivity.
Qed.

(** What a server sends as 206 is read back as the parts it chose, single
    or multipart, whatever texts it uses. *)
Theorem gen206_read lv x q l base parts multi r : Gen206 lv x q l base parts multi r ->
  Holds206 r (map (fun p => (fst p, partial_body (x_data x) p)) parts).
Proof.
  intros (S & NE & P & _ & _ & _ & _ & _ & _ & _ & M). split; [exact S|].
  assert (B : Forall (fun p => fst p <= snd p < length (x_data x)) parts) by (eapply Forall_impl; [|exact P]; intros p H; apply H).
  destruct multi.
  - right. destruct M as (CR & v & m & bnd & ts & CT & MT & BR & MB & AP & F). split; [exact CR|].
    assert (G : exists ps, Forall2 PartOf ps ts /\ map Some (map (fun p => (fst p, partial_body (x_data x) p)) parts) = map (fun b => placed (b_fields b) (b_data b)) ps).
    { clear -B F. induction F as [|[a z] t parts ts (fs & P & K & R & _) _ IH]; [exists []; split; [constructor|reflexivity]|]. inversion B as [|? ? H B']; subst. destruct (IH B') as (ps & F & E).
      exists (mkPart fs (partial_body (x_data x) (a, z)) :: ps). split; [constructor; [split; assumption|exact F]|]. cbn [map b_fields b_data fst]. rewrite E, (field_placed lv fs _ a z H R). reflexivity. }
    destruct G as (ps & G1 & G2). exists v, m, bnd, ts, ps. split; [exact CT|]. split; [exact MT|]. split; [exact BR|]. split; [exact (sent_received _ _ _ MB)|]. auto.
  - left. destruct M as (a & z & -> & BD & CR & _). inversion B as [|? ? H _]; subst.
    exists (a, partial_body (x_data x) (a, z)). split; [|reflexivity]. rewrite BD. exact (field_placed lv _ _ a z H CR).
Qed.

Corollary gen206_only lv x q l base parts multi r got : Gen206 lv x q l base parts multi r -> Holds206 r got -> got = map (fun p => (fst p, partial_body (x_data x) p)) parts.
Proof. intros G H. exact (holds_one _ _ _ H (gen206_read _ _ _ _ _ _ _ _ G)). Qed.

(** Each octet stands where the representation has it. *)
Theorem pieces_true d (parts : list (nat * nat)) p i : Forall (fun p => fst p <= snd p < length d) parts ->
  In p (map (fun p => (fst p, partial_body d p)) parts) -> i < length (snd p) -> at_pos (snd p) i = at_pos d (fst p + i).
Proof.
  intros B I L. apply in_map_iff in I as ([a z] & <- & I). rewrite Forall_forall in B. pose proof (B _ I) as H. cbn [fst snd] in *.
  destruct (partial_body_exact d a z H) as [E _]. rewrite E in L. unfold partial_body, at_pos. cbn [fst snd].
  rewrite nth_error_firstn. replace (i <? S z - a) with true by (symmetry; apply Nat.ltb_lt; exact L). apply nth_error_skipn.
Qed.
