(** * IV39, IV40: the request target from the VST contract, with [HandR] and [CloseR]

    [IVNgxTarget.target_contract] (bridge/) is about the model
    [SpecRequestLine.parse].  This file is compiled where the VST proof of
    [ngx_http_parse_request_line] exists (unit [RL]) and reads the target
    off that proof's postcondition:

    - [line_ret], [line_post]: the returned value and the SEP list of the
      contract that [line_body] is about;
    - [target_fields]: the fields of [*r] that the target is read from
      hold the pointers of the model's result after the call;
    - [CTarget]: the target as the values in those fields mark it in the
      buffer, one case per form, without [parse] and without the reference
      reader; [c_target]: it is [TargetP], so [t_target]
      ([c_target_of]); [c_target_total]: it exists after every call
      that returns NGX_OK;
    - [local_contracts_ct], [conn_evidence_ct], [conn_profile_ct]: with
      [HandLink] and [KeepLink], what is left to assume of nginx's local
      code: the Host check and the header processing result as relations,
      the three header handlers without a proof, and the hash table.

    As in HandLink.v, a contract read as a relation on calls is a reading
    of partial correctness (row N8h), not a run of the Clight code. *)

Require Import VST.floyd.proofauto.
From Stdlib Require Import List.
From NginxFV Require SpecRequestLine SpecProcessLine SpecTarget.
From NginxFV.RL Require VerifLib Verif_request_line_defs Verif_request_line ngx_http_parse_request_line.
From FvHttp Require Bytes Spec NgxReq.
From FvNgxBridge Require ImplDecide PCNgxDecide IVNgxHand IVNgxTarget.
From FvNgxE2E Require KeepLink HandLink.
Import ListNotations.

Module RL := NginxFV.SpecRequestLine.
Module ST := NginxFV.SpecTarget.
Module RD := NginxFV.RL.Verif_request_line_defs.
Module TG := FvNgxBridge.IVNgxTarget.
Module D := FvNgxBridge.ImplDecide.
Module HL := FvNgxE2E.HandLink.
Module H := FvNgxBridge.IVNgxHand.

(** The proof the relation below is read from. *)
Definition line_body := @NginxFV.RL.Verif_request_line.body_ngx_http_parse_request_line.

Section Line.
  Import NginxFV.RL.Verif_request_line_defs.
  Import NginxFV.RL.ngx_http_parse_request_line.

  (** ** One call on a new request, and the fields after it *)

  (** The WITH variables of the contract, for [b->pos] at the start of
      [s] and the parser state [fresh]. *)
  Record call := Call {
    k_shr : share; k_shb : share; k_shs : share; k_shu : share; k_r : val; k_b : val; k_buf : val; k_s : list byte;
    k_cap : Z; k_fx : fixed; k_gv : globals }.

  Definition line_ret (k : call) : val :=
    ltac:(HL.post_ret ngx_http_parse_request_line_spec
            (k_shr k, k_shb k, k_shs k, k_shu k, k_r k, k_b k, k_buf k, k_s k, k_cap k, 0, RL.fresh, k_fx k, k_gv k)).
  Definition line_post (k : call) : list mpred :=
    ltac:(HL.post_sep ngx_http_parse_request_line_spec
            (k_shr k, k_shb k, k_shs k, k_shu k, k_r k, k_b k, k_buf k, k_s k, k_cap k, 0, RL.fresh, k_fx k, k_gv k)).
  (** The list of the fields of [*r]: the first conjunct. *)
  Definition line_req (k : call) : list mpred :=
    ltac:(let l := eval cbv beta delta [line_post] in (line_post k) in
          lazymatch l with fold_right_sepcon ?q :: _ => exact q end).

  (** The value of a field after the call, found by the field's name. *)
  Ltac fld k f :=
    let q := eval cbv beta iota delta [line_req req_at] in (line_req k) in
    lazymatch q with context [field_at _ _ (DOT f) ?v _] => exact v end.
  Definition v_method (k : call) : val := ltac:(fld k _method).
  Definition v_schema_start (k : call) : val := ltac:(fld k _schema_start).
  Definition v_host_start (k : call) : val := ltac:(fld k _host_start).
  Definition v_host_end (k : call) : val := ltac:(fld k _host_end).
  Definition v_uri_start (k : call) : val := ltac:(fld k _uri_start).
  Definition v_uri_end (k : call) : val := ltac:(fld k _uri_end).

  Theorem target_fields k :
    In (fold_right_sepcon (line_req k)) (line_post k) /\
    In (field_at (k_shr k) treq (DOT _method) (v_method k) (k_r k)) (line_req k) /\
    In (field_at (k_shr k) treq (DOT _schema_start) (v_schema_start k) (k_r k)) (line_req k) /\
    In (field_at (k_shr k) treq (DOT _host_start) (v_host_start k) (k_r k)) (line_req k) /\
    In (field_at (k_shr k) treq (DOT _host_end) (v_host_end k) (k_r k)) (line_req k) /\
    In (field_at (k_shr k) treq (DOT _uri_start) (v_uri_start k) (k_r k)) (line_req k) /\
    In (field_at (k_shr k) treq (DOT _uri_end) (v_uri_end k) (k_r k)) (line_req k).
  Proof. split; [left; reflexivity|]. unfold line_req, req_at. cbn [In]. repeat split; tauto. Qed.

  (** The buffer's bytes as numbers. *)
  Local Abbreviation ub := NginxFV.RL.VerifLib.bytes.

  (** Offsets into the buffer do not wrap. *)
  Definition buf_ok (buf : val) (n : Z) : Prop :=
    match buf with Vptr _ o => Ptrofs.unsigned o + n < Ptrofs.modulus | _ => False end.

  (** The target [t] of a call on [s] that returned NGX_OK, by the values
      in the fields of [*r]: the four cases of [SpecTarget.Span], on
      memory. *)
  Definition CTarget (sz t : list Z) : Prop :=
    exists k a e, sz = ub (k_s k) /\ buf_ok (k_buf k) (Zlength (k_s k)) /\ line_ret k = vl 0 /\
      0 <= a <= e /\ e <= Zlength (k_s k) /\ t = SpecProcessLine.seg sz a e /\
      let at_ := fun z => offset_val z (k_buf k) in
      ((v_method k <> vl RL.M_CONNECT /\ v_schema_start k = nullval /\ v_uri_start k = at_ a /\ v_uri_end k = at_ e) \/
       (v_method k <> vl RL.M_CONNECT /\ v_schema_start k = at_ a /\ v_host_end k = v_uri_start k /\ v_uri_end k = at_ e) \/
       (v_method k <> vl RL.M_CONNECT /\ v_schema_start k = at_ a /\ v_host_end k = at_ e /\
          exists u, 0 <= u < e /\ v_uri_start k = at_ u) \/
       (v_method k = vl RL.M_CONNECT /\ v_host_start k = at_ a /\ v_host_end k = at_ e)).

  Lemma off_inj buf n a a' : buf_ok buf n -> 0 <= a <= n -> 0 <= a' <= n -> offset_val a buf = offset_val a' buf -> a = a'.
  Proof.
    unfold buf_ok. destruct buf as [| | | | |bl o]; try contradiction. intros B A A' E. cbn [offset_val] in E.
    assert (E' : Ptrofs.add o (Ptrofs.repr a) = Ptrofs.add o (Ptrofs.repr a')) by congruence. clear E. rename E' into E.
    apply (f_equal Ptrofs.unsigned) in E. pose proof (Ptrofs.unsigned_range o).
    rewrite !Ptrofs.add_unsigned in E.
    rewrite !(Ptrofs.unsigned_repr a), !(Ptrofs.unsigned_repr a') in E by (unfold Ptrofs.max_unsigned; lia).
    rewrite !Ptrofs.unsigned_repr in E by (unfold Ptrofs.max_unsigned; lia). lia.
  Qed.

  Lemma off_null buf n a : buf_ok buf n -> offset_val a buf <> nullval.
  Proof. unfold buf_ok. destruct buf; try contradiction. intros _. discriminate. Qed.

  Lemma isb_ub s : Forall ST.isb (ub s).
  Proof.
    apply Forall_forall. intros z Hz. apply in_map_iff in Hz as (b & <- & _). pose proof (Byte.unsigned_range b).
    change Byte.modulus with 256 in *. unfold ST.isb. lia.
  Qed.

  Lemma vl_inj x y : 0 <= x < RL.M64 -> 0 <= y < RL.M64 -> vl x = vl y -> x = y.
  Proof.
    unfold vl, RL.M64. intros X Y E.
    assert (E' : Int64.repr x = Int64.repr y) by congruence. clear E. rename E' into E. apply (f_equal Int64.unsigned) in E.
    rewrite !Int64.unsigned_repr in E by (change Int64.max_unsigned with 18446744073709551615; lia). exact E.
  Qed.

  Lemma method_range sz : Forall ST.isb sz -> RL.r_rc (RL.parse sz 0 RL.fresh) = RL.NGX_OK ->
    0 <= RL.s_method (RL.r_st (RL.parse sz 0 RL.fresh)) < RL.M64.
  Proof.
    intros Hb Hr. rewrite <- (TG.zs_bs sz Hb) in Hr |- *.
    destruct (TG.ok_done _ Hr) as (m & t & v & x' & _ & ->). unfold TG.RS.mval.
    destruct (RL.method_of _) as [k|] eqn:E; [exact (RL.method_of_range _ _ E)|unfold RL.M_UNKNOWN, RL.M64; lia].
  Qed.

  Lemma line_ok k : line_ret k = vl 0 -> RL.r_rc (RL.parse (ub (k_s k)) 0 RL.fresh) = RL.NGX_OK.
  Proof.
    unfold line_ret, res_of. set (p := RL.parse (ub (k_s k)) 0 RL.fresh). intros E.
    assert (R : -2 <= RL.r_rc p <= 13).
    { unfold p, RL.parse. destruct (RL.run _ _ _ _) as [i m|i m|rc m] eqn:Q; cbn [RL.finish RL.r_rc].
      - unfold RL.NGX_AGAIN. lia.
      - unfold RL.INVALID_09_METHOD, RL.NGX_OK. destruct (andb _ _); lia.
      - apply RL.run_err_rc in Q. lia. }
    unfold vl in E. assert (E' : Int64.repr (RL.r_rc p) = Int64.repr 0) by congruence. apply (f_equal Int64.signed) in E'.
    clear E. rename E' into E.
    rewrite !Int64.signed_repr in E by (change Int64.min_signed with (-9223372036854775808);
      change Int64.max_signed with 9223372036854775807; lia). exact E.
  Qed.

  (** ** IV38 on memory: [CTarget] is [TargetP] *)
  Theorem c_target sz t : CTarget sz t -> ST.TargetP sz t.
  Proof.
    intros (k & a & e & -> & Bf & Rt & Ra & Re & -> & C). cbv zeta in C.
    apply line_ok in Rt. set (s := k_s k) in *. set (buf := k_buf k) in *. pose proof (isb_ub s) as Hb. pose proof (method_range _ Hb Rt) as Mr.
    destruct (ST.target_end _ Hb Rt) as (f & a' & e' & Sp & ((A0 & _) & _) & L & _ & Fo).
    assert (Ln : SpecProcessLine.blen (ub s) = Zlength s) by (unfold SpecProcessLine.blen, NginxFV.RL.VerifLib.bytes; rewrite length_map, Zlength_correct; reflexivity).
    rewrite Ln in L.
    unfold v_method, v_schema_start, v_host_start, v_host_end, v_uri_start, v_uri_end, res_of in C. fold s in C. fold buf in C.
    pose proof Sp as Sp1.
    change NginxFV.SpecRequestLine.r_st with RL.r_st in *. change NginxFV.SpecRequestLine.parse with RL.parse in *.
    change NginxFV.SpecRequestLine.fresh with RL.fresh in *.
    enough (G : a = a' /\ e = e').
    { destruct G as [-> ->]. exists f. split; [exact Hb|]. split; [exact Rt|]. exists a', e'. split; [exact Sp1|reflexivity]. }
    clear Sp1. generalize dependent (RL.r_st (RL.parse (ub s) 0 RL.fresh)). intros m C Mr Sp Fo.
    assert (Mc : vl (RL.s_method m) = vl RL.M_CONNECT <-> RL.s_method m = RL.M_CONNECT).
    { split; [|congruence]. apply vl_inj; [exact Mr|unfold RL.M_CONNECT, RL.M64; lia]. }
    assert (Inj : forall x y, 0 <= x <= Zlength s -> 0 <= y <= Zlength s -> offset_val x buf = offset_val y buf -> x = y)
      by (intros x y X Y; apply (off_inj buf (Zlength s)); assumption).
    pose proof (fun x => off_null buf (Zlength s) x Bf) as Nul.
    revert A0 L Fo. destruct Sp as [a' e' M S1 U1 U2|a' z e' M S1 H1 U1 U2|a' u z M S1 H1 U1 Lu|a' z M H1 H2];
      intros A0 L Fo; cbn [ST.FormI] in Fo.
    - rewrite S1, U1, U2 in C. cbn [pval] in C.
      destruct C as [(C0 & C1 & C2 & C3)|[(C0 & C1 & _)|[(C0 & C1 & _)|(C0 & _)]]].
      + split; apply Inj; try lia; congruence.
      + exfalso. apply (Nul a). congruence.
      + exfalso. apply (Nul a). congruence.
      + exfalso. tauto.
    - rewrite S1, H1, U1, U2 in C. cbn [pval] in C.
      destruct Fo as (z' & Z1 & _ & Rz & _). assert (z' = z) by congruence. subst z'.
      destruct C as [(C0 & C1 & _)|[(C0 & C1 & C2 & C3)|[(C0 & C1 & C2 & u0 & Ru & C3)|(C0 & _)]]].
      + exfalso. apply (Nul a'). congruence.
      + split; apply Inj; try lia; congruence.
      + exfalso. assert (z = e) by (apply Inj; try lia; congruence). assert (z = u0) by (apply Inj; try lia; congruence). lia.
      + exfalso. tauto.
    - rewrite S1, H1, U1 in C. cbn [pval] in C.
      destruct Fo as (u' & U1' & _ & Ru' & _). assert (u' = u) by congruence. subst u'.
      destruct C as [(C0 & C1 & _)|[(C0 & C1 & C2 & C3)|[(C0 & C1 & C2 & u0 & Ru & C3)|(C0 & _)]]].
      + exfalso. apply (Nul a'). congruence.
      + exfalso. assert (z = u) by (apply Inj; try lia; congruence). lia.
      + split; apply Inj; try lia; congruence.
      + exfalso. tauto.
    - rewrite H1, H2 in C. cbn [pval] in C.
      destruct C as [(C0 & _)|[(C0 & _)|[(C0 & _)|(C0 & C1 & C2)]]]; try (exfalso; tauto).
      split; apply Inj; try lia; congruence.
  Qed.

  (** ProgramTarget(s, t) gives t = t_target(s). *)
  Theorem c_target_of : TG.TargetOf CTarget.
  Proof. intros sz t H. exact (TG.target_contract sz t (c_target sz t H)). Qed.

  (** Every call on a new request that returns NGX_OK leaves a target. *)
  Theorem c_target_total k : buf_ok (k_buf k) (Zlength (k_s k)) -> line_ret k = vl 0 ->
    exists t, CTarget (ub (k_s k)) t.
  Proof.
    intros Bf Rt. pose proof (line_ok k Rt) as Hr. pose proof (isb_ub (k_s k)) as Hb.
    pose proof (method_range _ Hb Hr) as Mr.
    destruct (ST.target_end _ Hb Hr) as (f & a & e & Sp & ((A0 & _) & _) & L & _ & Fo).
    assert (Ln : SpecProcessLine.blen (ub (k_s k)) = Zlength (k_s k)) by (unfold SpecProcessLine.blen, NginxFV.RL.VerifLib.bytes; rewrite length_map, Zlength_correct; reflexivity).
    rewrite Ln in L.
    exists (SpecProcessLine.seg (ub (k_s k)) a e), k, a, e. split; [reflexivity|]. split; [exact Bf|]. split; [exact Rt|].
    split; [lia|]. split; [lia|]. split; [reflexivity|]. cbv zeta.
    unfold v_method, v_schema_start, v_host_start, v_host_end, v_uri_start, v_uri_end, res_of.
    change NginxFV.SpecRequestLine.r_st with RL.r_st in *. change NginxFV.SpecRequestLine.parse with RL.parse in *.
    change NginxFV.SpecRequestLine.fresh with RL.fresh in *.
    generalize dependent (RL.r_st (RL.parse (ub (k_s k)) 0 RL.fresh)). intros m Mr Sp Fo.
    assert (Mc : RL.s_method m <> RL.M_CONNECT -> vl (RL.s_method m) <> vl RL.M_CONNECT).
    { intros N E. apply N. apply vl_inj; [exact Mr|unfold RL.M_CONNECT, RL.M64; lia|exact E]. }
    revert A0 L Fo. destruct Sp as [a e M S1 U1 U2|a z e M S1 H1 U1 U2|a u z M S1 H1 U1 Lu|a z M H1 H2];
      intros A0 L Fo; cbn [ST.FormI] in Fo.
    - left. rewrite S1, U1, U2. auto.
    - right; left. rewrite S1, H1, U1, U2. auto.
    - right; right; left. rewrite S1, H1, U1. destruct Fo as (u' & U1' & _ & Ru & _).
      split; [auto|]. split; [reflexivity|]. split; [reflexivity|]. exists u. split; [|reflexivity]. assert (u' = u) by congruence. lia.
    - right; right; right. rewrite M, H1, H2. auto.
  Qed.

  (** Not empty: the call on an absolute-form line. *)
  Definition ex_line : list byte := map Byte.repr (ST.line "GET http://a/p HTTP/1.1"%string).
  Theorem c_target_ex : CTarget (ub ex_line) (RL.str "http://a/p"%string).
  Proof.
    set (k := Call Tsh Tsh Tsh Tsh nullval nullval (Vptr 1%positive Ptrofs.zero) ex_line 100
      (Fx nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval nullval)
      (fun _ => nullval)).
    destruct (c_target_total k) as [t H]; [vm_compute; reflexivity|vm_compute; reflexivity|].
    change (k_s k) with ex_line in H. pose proof (ST.target_hist _ _ (c_target _ _ H)) as E.
    assert (V : ST.target_history (ub ex_line) = RL.str "http://a/p"%string) by (vm_compute; reflexivity).
    rewrite <- V, <- E. exact H.
  Qed.
End Line.

(** ** IV39: with the header handlers and the close decision *)

Section Whole.
  Variable ge : genv.
  Variable on : HL.S.guard -> bool.
  Variable Rest : HL.S.CallR.
  Variable T : NginxFV.SpecHash.table HL.S.target.
  Hypothesis HRest : HL.RestC Rest.
  Hypothesis HT : HL.S.RunTable on T.
  Variable HostR : list Z -> RL.st -> bool -> Prop.
  Variable PrhR : FvNgxBridge.IVNgxClose.P.prh_in -> FvNgxBridge.IVNgxClose.P.prh_out -> Prop.
  Hypothesis Lhost : forall s st b, HostR s st b -> b = D.c_host_ok s st.
  Hypothesis Lprh : forall i o, PrhR i o -> o = FvNgxBridge.IVNgxClose.P.spec_process_request_header i.

  (** Three of the five relations are read off VST contracts or Clight
      executions; the premises left are the two above and those of
      [HandLink] ([RestC], [RunTable]). *)
  Theorem local_contracts_ct :
    FvNgxBridge.PCNgxDecide.LocalContracts HostR (HL.HandC Rest T) PrhR CTarget
      (FvNgxBridge.IVNgxClose.CloseK (NginxFV.Hnd.KaDefs.KaRun ge)).
  Proof. exact (HL.local_contracts_c ge on Rest T HRest HT HostR PrhR CTarget Lhost Lprh c_target_of). Qed.

  Definition conn_evidence_ct early full hostv :=
    HL.conn_evidence_c ge on Rest T HRest HT early HostR PrhR CTarget full hostv Lhost Lprh c_target_of.
  Definition conn_profile_ct early full hostv :=
    HL.conn_profile_c ge on Rest T HRest HT early HostR PrhR CTarget full hostv Lhost Lprh c_target_of.
End Whole.
