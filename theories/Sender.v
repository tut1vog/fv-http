(** * Remaining sender and intermediary rules (RFC 9110 §4.2.3, §5.3,
      §7.6.1, §9.3.6, §10.1.1, §14.2)

    - [merge_fields]: one field line per name, Set-Cookie excepted (§5.3).
    - [conn_gen]: the Connection options a sender lists: every
      connection-specific field it sends, and nothing else (§7.6.1).
    - [tunnel_on_close]: closing a tunnel (§9.3.6).
    - [on_expect]: an origin server's answer to 100-continue (§10.1.1).
    - [normalize]: URI normalization (§4.2.3); idempotent.
    - [client_ranges]: the ranges a client asks for: ascending and
      coalesced, or one covering range when it cannot read multipart
      (§14.2, §15.3.7.2). *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec H1Ser Conditional Cache.
Import ListNotations.

(** ** Lowercasing is idempotent *)

Lemma lower_byte_idem b : lower_byte (lower_byte b) = lower_byte b.
Proof. destruct b; reflexivity. Qed.

Lemma lower_idem u : lower (lower u) = lower u.
Proof. unfold lower. rewrite map_map. apply map_ext. apply lower_byte_idem. Qed.

(** ** One line per field name (§5.3) *)

Definition s_set_cookie : bytes := bytes_of [115;101;116;45;99;111;111;107;105;101].

Lemma bytes_eq_dec (u v : bytes) : {u = v} + {u <> v}.
Proof. decide equality. apply Byte.byte_eq_dec. Defined.

Fixpoint join (vs : list bytes) : bytes :=
  match vs with [] => [] | [v] => v | v :: r => v ++ [COMMA; SP] ++ join r end.

Definition merged_names (fs : list field) : list bytes :=
  filter (fun n => negb (bytes_eqb n s_set_cookie)) (nodup bytes_eq_dec (map (fun f => lower (fst f)) fs)).

Definition merge_fields (fs : list field) : list field :=
  map (fun n => (n, join (field_values n fs))) (merged_names fs) ++
  filter (fun f => bytes_eqb (lower (fst f)) s_set_cookie) fs.

Lemma filter_nodup_le1 n l : NoDup l -> length (filter (fun x => bytes_eqb x n) l) <= 1.
Proof.
  induction l as [|x l IH]; intros H; [simpl; lia|]. inversion H as [|? ? Hx Hl]; subst. simpl.
  destruct (bytes_eqb x n) eqn:E; [|exact (IH Hl)]. apply bytes_eqb_eq in E. subst.
  enough (filter (fun x => bytes_eqb x n) l = []) by (rewrite H0; simpl; lia).
  apply not_true_iff_false in Hx || idtac. clear IH H Hl.
  induction l as [|y l IHl]; [reflexivity|]. simpl.
  destruct (bytes_eqb y n) eqn:E.
  - apply bytes_eqb_eq in E. subst. exfalso. apply Hx. left. reflexivity.
  - apply IHl. intros Hin. apply Hx. right. exact Hin.
Qed.

Lemma merged_names_lower fs n : In n (merged_names fs) -> lower n = n.
Proof.
  unfold merged_names. intros H. apply filter_In in H as [H _]. apply nodup_In, in_map_iff in H.
  destruct H as [f [<- _]]. apply lower_idem.
Qed.

(** Every name but Set-Cookie occurs on at most one line. *)
Theorem merge_one_line fs n :
  bytes_eqb n s_set_cookie = false -> length (field_values n (merge_fields fs)) <= 1.
Proof.
  intros Hn. unfold merge_fields. rewrite Cache.field_values_app.
  assert (Hs : field_values n (filter (fun f => bytes_eqb (lower (fst f)) s_set_cookie) fs) = []).
  { unfold field_values. induction fs as [|f fs IH]; [reflexivity|]. simpl.
    destruct (bytes_eqb (lower (fst f)) s_set_cookie) eqn:E; [|exact IH]. simpl.
    destruct (bytes_eqb (lower (fst f)) n) eqn:E2; [|exact IH].
    apply bytes_eqb_eq in E, E2. rewrite E in E2. subst. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in Hn. discriminate. }
  rewrite Hs, app_nil_r.
  assert (Hnd : NoDup (merged_names fs)) by (apply NoDup_filter, NoDup_nodup).
  pose proof (merged_names_lower fs) as Hl.
  generalize dependent (merged_names fs). intros l Hnd Hl.
  assert (E : field_values n (map (fun m => (m, join (field_values m fs))) l) =
              map (fun m => join (field_values m fs)) (filter (fun x => bytes_eqb x n) l)).
  { clear Hnd. induction l as [|x l IH]; [reflexivity|]. unfold field_values in *. simpl.
    rewrite (Hl x (or_introl eq_refl)). destruct (bytes_eqb x n); simpl; [f_equal|];
      apply IH; intros m Hm; apply Hl; right; exact Hm. }
  rewrite E, length_map. apply filter_nodup_le1, Hnd.
Qed.

(** The merged line carries every value, in order. *)
Theorem merge_keeps_values fs n :
  bytes_eqb n s_set_cookie = false -> field_values n fs <> [] ->
  field_values n (merge_fields fs) = [join (field_values n fs)].
Proof.
  intros Hn Hne.
  pose proof (merge_one_line fs n Hn) as H1.
  assert (Hin : In n (merged_names fs)).
  { unfold merged_names. apply filter_In. split; [|rewrite Hn; reflexivity].
    apply nodup_In. unfold field_values in Hne.
    destruct (filter (fun f => bytes_eqb (lower (fst f)) n) fs) as [|f l] eqn:E; [simpl in Hne; congruence|].
    assert (In f (filter (fun f => bytes_eqb (lower (fst f)) n) fs)) by (rewrite E; left; reflexivity).
    apply filter_In in H as [Hf Hfn]. apply bytes_eqb_eq in Hfn. apply in_map_iff. exists f. auto. }
  assert (Hv : In (join (field_values n fs)) (field_values n (merge_fields fs))).
  { unfold merge_fields. rewrite Cache.field_values_app. apply in_or_app. left.
    unfold field_values at 1. apply in_map_iff. exists (n, join (field_values n fs)). split; [reflexivity|].
    apply filter_In. split; [apply in_map_iff; exists n; auto|].
    cbn [fst]. rewrite (merged_names_lower fs n Hin). apply bytes_eqb_eq. reflexivity. }
  destruct (field_values n (merge_fields fs)) as [|a [|b l]]; [destruct Hv| |simpl in H1; lia].
  destruct Hv as [<-|[]]. reflexivity.
Qed.

(** ** Connection options (§7.6.1) *)

Definition conn_specific : list bytes := [s_keep_alive_n; s_te_n; s_upgrade; s_proxy_connection].

Definition conn_gen (fs : list field) : list bytes :=
  filter (fun n => existsb (fun f => bytes_eqb (lower (fst f)) n) fs) conn_specific.

Theorem conn_gen_lists_all fs f :
  In f fs -> In (lower (fst f)) conn_specific -> In (lower (fst f)) (conn_gen fs).
Proof.
  intros Hf Hc. unfold conn_gen. apply filter_In. split; [exact Hc|].
  apply existsb_exists. exists f. split; [exact Hf|]. apply bytes_eqb_eq. reflexivity.
Qed.

Theorem conn_gen_only_specific fs n : In n (conn_gen fs) -> In n conn_specific.
Proof. unfold conn_gen. intros H. apply filter_In in H. tauto. Qed.

(** ** Tunnels (§9.3.6) *)

Inductive tact := TSend (to_client : bool) (data : bytes) | TCloseBoth | TDiscard.

(** When one side closes: send what came from that side to the other,
    close both connections, discard the rest. *)
Definition tunnel_on_close (client_closed : bool) (from_client from_server : bytes) : list tact :=
  [TSend (negb client_closed) (if client_closed then from_client else from_server); TCloseBoth; TDiscard].

Theorem tunnel_flushes_closed_side cc fc fs :
  tunnel_on_close cc fc fs = [TSend (negb cc) (if cc then fc else fs); TCloseBoth; TDiscard].
Proof. reflexivity. Qed.

(** ** 100-continue at an origin server (§10.1.1) *)

Inductive cont := Send100 | FinalNow (status : nat).

(** With 100-continue and content to follow, an origin server answers at
    once: 100, or a final status if it already knows one. *)
Definition on_expect (final : option nat) : cont :=
  match final with Some st => FinalNow st | None => Send100 end.

Theorem on_expect_immediate final :
  on_expect final = Send100 \/ exists st, final = Some st /\ on_expect final = FinalNow st.
Proof. destruct final as [st|]; [right; exists st; auto|left; reflexivity]. Qed.

(** ** URI normalization (§4.2.3) *)

Record uri := mkUri { u_scheme : bytes; u_host : bytes; u_port : option nat; u_path : bytes }.

Definition s_http : bytes := bytes_of [104;116;116;112].
Definition s_https : bytes := bytes_of [104;116;116;112;115].

Definition default_port (scheme : bytes) : option nat :=
  if bytes_eqb scheme s_http then Some 80 else if bytes_eqb scheme s_https then Some 443 else None.

Definition opt_eqb (a b : option nat) : bool :=
  match a, b with Some x, Some y => x =? y | None, None => true | _, _ => false end.

Definition normalize (u : uri) : uri :=
  let s := lower (u_scheme u) in
  mkUri s (lower (u_host u))
        (if opt_eqb (u_port u) (default_port s) then None else u_port u)
        (if is_nil (u_path u) then [x2f] else u_path u).

Theorem normalize_idem u : normalize (normalize u) = normalize u.
Proof.
  destruct u as [s h p q]. unfold normalize. cbn [u_scheme u_host u_port u_path].
  rewrite !lower_idem. f_equal.
  - destruct (opt_eqb p (default_port (lower s))) eqn:E; [|rewrite E; reflexivity].
    unfold default_port. destruct (bytes_eqb (lower s) s_http); [reflexivity|].
    destruct (bytes_eqb (lower s) s_https); reflexivity.
  - destruct q; reflexivity.
Qed.

(** ** Client range requests (§14.2, §15.3.7.2) *)

Fixpoint ins_merge (x : nat * nat) (l : list (nat * nat)) : list (nat * nat) :=
  match l with
  | [] => [x]
  | y :: l' =>
      if snd x + 1 <? fst y then x :: l
      else if snd y + 1 <? fst x then y :: ins_merge x l'
      else ins_merge ((if fst x <=? fst y then fst x else fst y), (if snd x <=? snd y then snd y else snd x)) l'
  end.

(** Ascending, with a gap between consecutive ranges: no overlap, nothing
    adjacent left unmerged. *)
Fixpoint gapped (l : list (nat * nat)) : bool :=
  match l with
  | a :: ((b :: _) as r) => (snd a + 1 <? fst b) && gapped r
  | _ => true
  end.

Definition head_above (b : nat) (l : list (nat * nat)) : Prop :=
  match l with [] => True | y :: _ => b < fst y end.

Definition validb (r : nat * nat) : bool := fst r <=? snd r.

Lemma ins_merge_valid x l : validb x = true -> forallb validb l = true -> forallb validb (ins_merge x l) = true.
Proof.
  revert x. induction l as [|y l IH]; intros x Hx Hl; [simpl; rewrite Hx; reflexivity|].
  simpl in Hl. apply andb_true_iff in Hl as [Hy Hl]. cbn [ins_merge].
  destruct (snd x + 1 <? fst y); [simpl; rewrite Hx, Hy, Hl; reflexivity|].
  destruct (snd y + 1 <? fst x); [simpl; rewrite Hy; apply IH; assumption|].
  apply IH; [|exact Hl]. unfold validb in *. apply Nat.leb_le in Hx, Hy. apply Nat.leb_le. cbn [fst snd].
  destruct (Nat.leb_spec (fst x) (fst y)), (Nat.leb_spec (snd x) (snd y)); lia.
Qed.

Lemma ins_merge_head x l b :
  b < fst x -> head_above b l -> gapped l = true -> forallb validb l = true -> head_above b (ins_merge x l).
Proof.
  revert x. induction l as [|y l IH]; intros x Hx Hl Hg Hv; [simpl; exact Hx|].
  simpl in Hl. simpl in Hv. apply andb_true_iff in Hv as [Hy Hv]. unfold validb in Hy. apply Nat.leb_le in Hy.
  cbn [ins_merge].
  destruct (snd x + 1 <? fst y); [simpl; exact Hx|].
  destruct (snd y + 1 <? fst x); [simpl; exact Hl|].
  apply IH.
  - cbn [fst]. destruct (Nat.leb_spec (fst x) (fst y)); lia.
  - destruct l as [|z l]; [exact I|]. simpl in Hg. apply andb_true_iff in Hg as [Hg _]. apply Nat.ltb_lt in Hg.
    simpl. lia.
  - destruct l as [|z l]; [reflexivity|]. simpl in Hg. apply andb_true_iff in Hg. tauto.
  - exact Hv.
Qed.

Lemma ins_merge_gapped x l : gapped l = true -> forallb validb l = true -> gapped (ins_merge x l) = true.
Proof.
  revert x. induction l as [|y l IH]; intros x Hg Hva; [reflexivity|].
  pose proof Hva as Hv'. simpl in Hv'. apply andb_true_iff in Hv' as [_ Hvl]. cbn [ins_merge].
  destruct (snd x + 1 <? fst y) eqn:E1.
  - change (gapped (x :: y :: l)) with ((snd x + 1 <? fst y) && gapped (y :: l)). rewrite E1. exact Hg.
  - assert (Hgl : gapped l = true) by (destruct l as [|z l]; [reflexivity|simpl in Hg; apply andb_true_iff in Hg; tauto]).
    destruct (snd y + 1 <? fst x) eqn:E2.
    + pose proof (ins_merge_head x l (snd y + 1) ltac:(apply Nat.ltb_lt in E2; exact E2)) as Hh.
      assert (Hl : head_above (snd y + 1) l).
      { destruct l as [|z l]; [exact I|]. simpl in Hg. apply andb_true_iff in Hg as [Hg _]. apply Nat.ltb_lt in Hg. exact Hg. }
      specialize (Hh Hl Hgl Hvl). specialize (IH x Hgl Hvl).
      destruct (ins_merge x l) as [|w r]; [reflexivity|].
      change (gapped (y :: w :: r)) with ((snd y + 1 <? fst w) && gapped (w :: r)).
      simpl in Hh. apply andb_true_iff. split; [apply Nat.ltb_lt; exact Hh|exact IH].
    + apply IH; assumption.
Qed.

Definition client_ranges (multipart_ok : bool) (rs : list (nat * nat)) : list (nat * nat) :=
  if multipart_ok then fold_right ins_merge [] (filter validb rs)
  else match rs with
       | [] => []
       | r :: rs' => [fold_right (fun x acc => ((if fst x <=? fst acc then fst x else fst acc),
                                               (if snd x <=? snd acc then snd acc else snd x))) r rs']
       end.

Theorem client_ranges_gapped b rs : gapped (client_ranges b rs) = true.
Proof.
  unfold client_ranges. destruct b.
  - assert (forallb validb (fold_right ins_merge [] (filter validb rs)) = true /\
            gapped (fold_right ins_merge [] (filter validb rs)) = true); [|tauto].
    induction rs as [|r rs IH]; [split; reflexivity|]. simpl. destruct (validb r) eqn:E; [|exact IH].
    simpl. destruct IH as [IH1 IH2]. split; [apply ins_merge_valid|apply ins_merge_gapped]; assumption.
  - destruct rs; reflexivity.
Qed.

Theorem client_single_range rs : length (client_ranges false rs) <= 1.
Proof. unfold client_ranges. destruct rs; simpl; lia. Qed.
