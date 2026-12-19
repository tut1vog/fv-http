(** * Lemmas and tactics for the proof of ngx_http_process_request_header *)

Require Import VST.floyd.proofauto.
Require Import VST.msl.iter_sepcon.
From NginxFV Require Import SpecHost SpecHash VerifLib VsDefs VsSetDefs PrhVsConf.
From NginxFV Require VsHash.
From NginxFV Require Import SpecPrhHeader.
From NginxFV Require Import ngx_http_process_request_header PrhVsLayout PrhDefs.

Lemma opt_header_rep_local_facts : forall sh p oh,
  readable_share sh ->
  opt_header_rep sh p oh |--
    !!(is_pointer_or_null p /\ (oh = None <-> p = nullval)).
Proof.
  intros sh p [bs | ] Hsh; unfold opt_header_rep.
  - Intros h k vdata lck nxt.
    entailer!.
    split; [intro Hx; discriminate | intro Hx; subst; contradiction].
  - entailer!.
    split; intro; reflexivity.
Qed.

Lemma opt_header_rep_valid_pointer : forall sh p oh,
  readable_share sh ->
  opt_header_rep sh p oh |-- valid_pointer p.
Proof.
  intros sh p [bs |] Hsh; unfold opt_header_rep.
  - Intros h k vdata lck nxt. auto with valid_pointer.
  - entailer!.
Qed.

Lemma opt_header_rep_Some : forall sh p h k vdata lck nxt bs,
  isptr p -> Zlength bs <= Int64.max_unsigned ->
  data_at sh ttable (h, (k, ((vl (Zlength bs), vdata), (lck, nxt)))) p *
  data_at sh (tarray tuchar (Zlength bs)) (map Vubyte bs) vdata
  |-- opt_header_rep sh p (Some bs).
Proof.
  intros; unfold opt_header_rep; Exists h k vdata lck nxt; entailer!.
Qed.

Lemma data_at_str_to_field_at : forall sh (v : val * val) p,
  data_at sh tstr v (field_address ttable [StructField _value] p)
  |-- field_at sh ttable [StructField _value] v p.
Proof.
  intros. rewrite field_at_data_at. apply derives_refl.
Qed.

Lemma fold_ttable : forall sh h (k v : val * val) lck nxt p,
  field_at sh ttable [StructField _hash] h p *
  field_at sh ttable [StructField _key] k p *
  field_at sh ttable [StructField _value] v p *
  field_at sh ttable [StructField _lowcase_key] lck p *
  field_at sh ttable [StructField _next] nxt p
  |-- data_at sh ttable (h, (k, (v, (lck, nxt)))) p.
Proof.
  intros. unfold_data_at (data_at sh ttable _ p). cancel.
Qed.

Lemma opt_host_rep_local_facts : forall p has_host,
  opt_host_rep p has_host |--
    !!(is_pointer_or_null p /\ (has_host = false <-> p = nullval)).
Proof.
  intros p [|]; unfold opt_host_rep.
  - entailer!. split; [intro Hx; discriminate | intro Hx; subst; contradiction].
  - entailer!. split; intro; reflexivity.
Qed.

Lemma opt_host_rep_valid_pointer : forall p has_host,
  opt_host_rep p has_host |-- valid_pointer p.
Proof.
  intros p [|]; unfold opt_host_rep; entailer!.
Qed.

#[export] Hint Resolve opt_header_rep_valid_pointer opt_host_rep_valid_pointer : valid_pointer.

(** headers_in, field by field. *)
Lemma hin_split sh r (a b c d e f g i j k : val) :
  field_at sh treq (DOT _headers_in) (a,(b,(c,(d,((e,f),(g,(i,(j,k)))))))) r =
  (field_at sh treq (DOT _headers_in DOT _host) a r *
   field_at sh treq (DOT _headers_in DOT _content_length) b r *
   field_at sh treq (DOT _headers_in DOT _transfer_encoding) c r *
   field_at sh treq (DOT _headers_in DOT _keep_alive) d r *
   field_at sh treq (DOT _headers_in DOT _server) (e,f) r *
   field_at sh treq (DOT _headers_in DOT _content_length_n) g r *
   field_at sh treq (DOT _headers_in DOT _keep_alive_n) i r *
   field_at sh treq (DOT _headers_in DOT _connection_type) j r *
   field_at sh treq (DOT _headers_in DOT _chunked) k r)%logic.
Proof.
  unfold_field_at (field_at sh treq (DOT _headers_in) _ r).
  apply pred_ext; cancel.
Qed.

Lemma tconn_preserve : cs_preserve_type VsHash.CompSpecs CompSpecs (@coeq _ _ CCE) tconn = true.
Proof. reflexivity. Qed.
Lemma tmod_preserve : cs_preserve_type VsHash.CompSpecs CompSpecs (@coeq _ _ CCE) tmod = true.
Proof. reflexivity. Qed.
Lemma tstr_preserve : cs_preserve_type VsHash.CompSpecs CompSpecs (@coeq _ _ CCE) tstr = true.
Proof. reflexivity. Qed.
Lemma ptrarr_preserve n : cs_preserve_type VsHash.CompSpecs CompSpecs (@coeq _ _ CCE) (tarray (tptr tvoid) n) = true.
Proof. reflexivity. Qed.
Lemma tuchar_arr_preserve n : cs_preserve_type VsHash.CompSpecs CompSpecs (@coeq _ _ CCE) (tarray tuchar n) = true.
Proof. reflexivity. Qed.

Lemma tconn_change sh (a b : val) p :
  @data_at VsHash.CompSpecs sh tconn (a, b) p = @data_at CompSpecs sh tconn (a, b) p.
Proof. exact (equal_f (@data_at_change_composite _ _ CCE sh tconn (a, b) (a, b) (JMeq_refl _) tconn_preserve) p). Qed.
Lemma tmod_change sh (a : val) p :
  @data_at VsHash.CompSpecs sh tmod a p = @data_at CompSpecs sh tmod a p.
Proof. exact (equal_f (@data_at_change_composite _ _ CCE sh tmod a a (JMeq_refl _) tmod_preserve) p). Qed.
Lemma tstr_change sh (a b : val) p :
  @data_at VsHash.CompSpecs sh tstr (a, b) p = @data_at CompSpecs sh tstr (a, b) p.
Proof. exact (equal_f (@data_at_change_composite _ _ CCE sh tstr (a, b) (a, b) (JMeq_refl _) tstr_preserve) p). Qed.
Lemma ptrarr_change sh n (v : list val) p :
  @data_at VsHash.CompSpecs sh (tarray (tptr tvoid) n) v p = @data_at CompSpecs sh (tarray (tptr tvoid) n) v p.
Proof. exact (equal_f (@data_at_change_composite _ _ CCE sh (tarray (tptr tvoid) n) v v (JMeq_refl _) (ptrarr_preserve n)) p). Qed.

(** The part of [reqb] past the request and its connection. *)
Definition reqb_rest (shw shq : share) (V : rview) : mpred :=
  (@data_at VsHash.CompSpecs shw VsDefs.tlog (logv (rv_L V)) (rv_clog V) *
   @data_at VsHash.CompSpecs shq VsDefs.thc (rv_ac V, (rv_snp V, rv_orx V)) (rv_hc V) *
   sni_rep shq (rv_snp V) (rv_sni V))%logic.

(** [reqb] in this layout. *)
Lemma reqb_unfold shw shq r V :
  @field_compatible VsHash.CompSpecs treq [] r ->
  field_compatible treq [] r ->
  reqb shw shq r V =
  (field_at shw treq (DOT _connection) (rv_c V) r *
   field_at shw treq (DOT _srv_conf) (rv_sc V) r *
   field_at shw treq (DOT _loc_conf) (rv_lc V) r *
   field_at shw treq (DOT _http_connection) (rv_hc V) r *
   data_at shw tconn (rv_cd V, rv_clog V) (rv_c V) * reqb_rest shw shq V)%logic.
Proof.
  intros F1 F2. unfold reqb, reqb_rest.
  rewrite <- tconn_change.
  rewrite <- (req4_split shw r _ _ _ _ F1 F2). unfold req4.
  rewrite !sepcon_assoc. reflexivity.
Qed.

Lemma reqb_fc shw shq r V :
  reqb shw shq r V |-- !! @field_compatible VsHash.CompSpecs treq [] r.
Proof. unfold reqb. entailer!. Qed.

(** The outcome on NGX_OK. *)
Lemma site_ok_installed VNo V ds srvs lgs evs xs :
  svs_ok VNo [] V ds srvs lgs evs xs -> scode xs = VsDefs.NGX_OK ->
  xs = RSame \/ xs = RNone \/ exists Sv E, xs = RSet Sv E /\ In Sv srvs /\ In (sv_log Sv, E) lgs.
Proof.
  intros OK SC.
  destruct xs; auto; try (compute in SC; discriminate).
  right; right. exists Sv, E. split; auto.
  unfold svs_ok, after_find in OK.
  destruct (rv_sni V) as [[b d]|].
  - destruct (list_eq_dec Byte.eq_dec b []).
    + destruct (Val.eq (rv_orx V) nullval) as [_|_].
      * destruct OK as [_ X]; discriminate.
      * destruct OK as [rc [_ [[_ [_ X]]|[_ [_ X]]]]]; discriminate.
    + destruct OK as [evs1 [f [_ [[_ [_ X]]|[_ Y]]]]]; [discriminate|].
      destruct Y as [Sv' [IN [_ Z]]].
      destruct (sv_verify Sv' =? 0).
      * destruct Z as [E' [IL [_ X]]]. inversion X; subst. auto.
      * destruct Z as [_ X]; discriminate.
  - destruct OK as [evs1 [f [_ [[_ [_ X]]|[_ Y]]]]]; [discriminate|].
    destruct Y as [[_ [_ X]]|[Sv' [E' [_ [IN [_ [IL [_ X]]]]]]]]; [discriminate|].
    inversion X; subst. auto.
Qed.

Ltac simpl_res :=
  cbn [out_ret out_content_length_n out_chunked out_keep_alive_n out_events negb andb orb fst snd Z.eqb] in *.

Ltac solve_z_eq :=
  match goal with
  | H : Int64.eq (Int64.repr _) _ = true |- _ =>
      apply Int64.same_if_eq in H;
      first [ apply (f_equal Int64.unsigned) in H; rewrite Int64.unsigned_repr in H by rep_lia; rewrite H; reflexivity
            | apply (f_equal Int64.signed) in H; rewrite Int64.signed_repr in H by rep_lia; rewrite H; reflexivity ]
  | H : Int.eq (Int.repr _) _ = true |- _ =>
      apply Int.same_if_eq in H;
      apply (f_equal Int.unsigned) in H; rewrite Int.unsigned_repr in H by rep_lia; rewrite H; reflexivity
  | H : Int64.repr _ = _ |- _ =>
      first [ apply (f_equal Int64.unsigned) in H; rewrite Int64.unsigned_repr in H by rep_lia; rewrite H; reflexivity
            | apply (f_equal Int64.signed) in H; rewrite Int64.signed_repr in H by rep_lia; rewrite H; reflexivity ]
  | H : Int.repr _ = _ |- _ =>
      apply (f_equal Int.unsigned) in H; rewrite Int.unsigned_repr in H by rep_lia; rewrite H; reflexivity
  | _ => rep_lia
  end.

Ltac solve_z_neq :=
  let Heq := fresh "Heq" in
  intro Heq; rewrite Heq in *;
  first [ match goal with
          | H : _ <> _ |- _ => apply H; reflexivity
          | H : Int64.eq _ _ = false |- _ => discriminate H
          | H : Int.eq _ _ = false |- _ => discriminate H
          end
        | rep_lia ].

Lemma Zlength_of_nat : forall (A : Type) (l : list A),
  Zlength l = Z.of_nat (List.length l).
Proof.
  intros; rewrite Zlength_correct; reflexivity.
Qed.
