(** * The connection type of [HdrModel] is the pure [SpecConnType.conn_type]

    [conn_type_pure]: [HdrModel.conn_type vb ct], which
    [Verif_conn.body_ngx_http_process_connection] shows the C function
    leaves in [r->headers_in.connection_type], is
    [SpecConnType.conn_type] on the unsigned values of [vb]: the constant
    it returns, or [ct] when it returns [None].  [SpecConnType.v] uses
    only the Rocq standard library, so other projects can compare their
    own models with it (fv-http: [bridge/theories/BridgeConn.v]). *)

Require Import VST.floyd.proofauto.
From NginxFV Require Import LibcGeneral SpecStrn HdrModel.
From NginxFV Require SpecConnType.

Lemma pre_eq_pure t : forall s, pre_eq true t s = SpecConnType.pre_ci (map ub t) (map ub s).
Proof.
  induction t as [|a t IH]; intros s; [reflexivity|].
  destruct s as [|b s]; [reflexivity|]. simpl. rewrite IH. reflexivity.
Qed.

Lemma has_pure t s : has true t s = SpecConnType.has_ci (map ub t) (map ub s).
Proof.
  unfold has. induction s as [|b s IH]; [reflexivity|].
  change (SpecConnType.has_ci (map ub t) (map ub (b :: s)))
    with (orb (SpecConnType.pre_ci (map ub t) (map ub (b :: s))) (SpecConnType.has_ci (map ub t) (map ub s))).
  rewrite <- pre_eq_pure, <- IH. cbn [findsub].
  destruct (pre_eq true t (b :: s)); [reflexivity|].
  cbn [orb option_map]. destruct (findsub true t s); reflexivity.
Qed.

Lemma ub_zero b : ub b = 0 <-> b = Byte.zero.
Proof.
  unfold ub. split; intros H.
  - rewrite <- (Byte.repr_unsigned b), H. reflexivity.
  - subst. reflexivity.
Qed.

Lemma cstr_pure l : map ub (cstr l) = SpecConnType.cstr (map ub l).
Proof.
  induction l as [|b l IH]; [reflexivity|]. simpl.
  destruct (Byte.eq_dec b Byte.zero) as [E|E].
  - subst. reflexivity.
  - replace (ub b =? 0) with false by (symmetry; apply Z.eqb_neq; rewrite ub_zero; exact E).
    simpl. rewrite IH. reflexivity.
Qed.

Lemma close_pure : map ub s_close = SpecConnType.s_close.
Proof. reflexivity. Qed.

Lemma keep_alive_pure : map ub s_keep_alive = SpecConnType.s_keep_alive.
Proof. reflexivity. Qed.

Theorem conn_type_pure vb ct :
  conn_type vb ct =
  match SpecConnType.conn_type (map ub vb) with Some k => Vint (Int.repr k) | None => ct end.
Proof.
  unfold conn_type, SpecConnType.conn_type.
  rewrite !has_pure, cstr_pure, close_pure, keep_alive_pure.
  destruct (SpecConnType.has_ci SpecConnType.s_close (SpecConnType.cstr (map ub vb))); [reflexivity|].
  destruct (SpecConnType.has_ci SpecConnType.s_keep_alive (SpecConnType.cstr (map ub vb))); reflexivity.
Qed.
