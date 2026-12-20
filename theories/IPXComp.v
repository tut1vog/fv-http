(** * IP111-IP115 (file IPXComp): exact composition of hop specs and the framing invariant

    Intent Preservation (IP), phase VI-A.  A bridge: it imports the
    frozen [SDAudit.HopSpec], [Conforms], [seq], [ngx_spec], [sim_spec],
    [SDChainInt.mid_spec], [chain_spec], [EConf], [chain_conforms] and
    the IP-V-B witnesses of IPFieldAudit; nothing in them is changed.

    IP111, the dependency audit.  [xc_chain_spec_eq]: [chain_spec hostv
    P2 P3] is the left fold [xc_seqs (ngx_spec hostv) [mid_spec; P2; P3]]
    of [seq].  [xc_model_conforms]: the hypotheses of
    SDChainInt.chain_conforms already give the per-hop form [XEConf]
    (four [Conforms] facts through intermediate requests of the model's
    hop relations); [xc_chain_conforms_factor]: [chain_conforms] is
    [xc_model_conforms] followed by the abstraction [xeconf_econf].  The
    per-hop facts are proved and then forgotten by [seq].

    IP113, exact composition.  [xc_list P Ps]: the relational composite
    of [Conforms] along the hops (IPSeqRIComp.mcomp, level (2) of
    IP-IV-C, iterated); [xc_chain hostv P2 P3 := xc_list (ngx_spec hostv)
    [mid_spec; P2; P3]]; [XEConf Dec hostv P2 P3]: the source decodes to
    a request related to the final request by [xc_chain].
    [xc_via], [xc_pinf]: level (3) ([IPSeqRIComp.PairsInVia] on the actual
    middle content map) gives [xc_list] on the composite attribution, and
    two per-segment content conditions sharing the middle content map give
    level (3).

    IP114, conservativity.  [xc_list_sound], [xc_chain_sound],
    [xeconf_econf]: exact composition gives [Conforms] of the left fold
    of [seq] (soundness of the abstraction); [xc_strict]: the converse
    fails on the gap pair of IPFieldAudit.ngxa_framing_gap ([rE], [cE] is
    in [Conforms (chain_spec ...)] and not in [xc_chain]).

    IP115, framing.  [FrameOK c]: either [chunked] and no
    [content-length], or no [transfer-encoding] and [content-length] the
    final content's length (both up to [fnorm]).
    - [frm_ngx]: one [Conforms (ngx_spec h)] hop establishes it;
      [frm_preserve]: [Preserve k] keeps it when [k] keeps both framing
      names; [frm_mid], [frm_sim]: so do [mid_spec] and [sim_spec].
    - [frm_xc]: on [xc_chain h P2 P3] it holds at the end when [P2]
      establishes it or keeps both names, and [P3] keeps both names;
      [frm_xc_ngx]: the concrete composite ([P2 = ngx_spec h'],
      [P3 = sim_spec]), no further hypothesis.
    - [frm_chain_gap]: [Conforms (chain_spec ...)] (and [NgxFinal]) does
      not give it.
    - [frm_needs_p2], [frm_needs_p3]: with [drop_spec] (keep [ngx_kept],
      authorise everything) as [P2] or [P3] the exact composite reaches
      [cE]; neither hypothesis of [frm_xc] can be dropped.
    - [xc_witness]: a concrete exact composite pair, through the
      accepted write [w0] (non-vacuity).
    IP112, the three levels on one statement: [ipu_levels]. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair FwdSer InstH1 NgxPolicy NgxH2Pair H2Chain
  SDTransJoint SDTransJointH SDTransMulti SDSemPolicy SDAudit SDChainInt.
From FvHttp Require Import IPIntent IPAttrComp IPSeq IPSeqCSI IPSeqRIComp IPMultiBridge IPFieldObs IPFieldAudit.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

(** ** IP113: exact composition *)
Fixpoint xc_list (P : HopSpec) (Ps : list HopSpec) : request -> request -> Prop :=
  match Ps with [] => Conforms P | Q :: Qs => mcomp (Conforms P) (xc_list Q Qs) end.

Fixpoint xc_seqs (P : HopSpec) (Ps : list HopSpec) : HopSpec :=
  match Ps with [] => P | Q :: Qs => xc_seqs (seq P Q) Qs end.

Definition xc_chain (hostv : bytes) (P2 P3 : HopSpec) : request -> request -> Prop :=
  xc_list (ngx_spec hostv) [mid_spec; P2; P3].

Definition XEConf {E} (Dec : E -> request -> Prop) (hostv : bytes) (P2 P3 : HopSpec) (e : E) (c : request) : Prop :=
  exists rin, Dec e rin /\ xc_chain hostv P2 P3 rin c.

(** ** IP111 *)
Theorem xc_chain_spec_eq hostv P2 P3 : chain_spec hostv P2 P3 = xc_seqs (ngx_spec hostv) [mid_spec; P2; P3].
Proof. reflexivity. Qed.

Theorem xc_chain_iff hostv P2 P3 r c :
  xc_chain hostv P2 P3 r c <->
  exists b1 b1' b2, Conforms (ngx_spec hostv) r b1 /\ Conforms mid_spec b1 b1' /\ Conforms P2 b1' b2 /\ Conforms P3 b2 c.
Proof.
  split.
  - intros (b1 & C1 & b1' & C2 & b2 & C3 & C4). exists b1, b1', b2. auto.
  - intros (b1 & b1' & b2 & C1 & C2 & C3 & C4). exists b1. split; [exact C1|]. exists b1'. split; [exact C2|].
    exists b2. auto.
Qed.

(** ** IP114: conservativity *)
Lemma xc_list_sound_gen Ps : forall P Q a b c, Conforms Q a b -> xc_list P Ps b c -> Conforms (xc_seqs (seq Q P) Ps) a c.
Proof.
  induction Ps as [|P' Ps IH]; intros P Q a b c C X.
  - exact (conforms_seq _ _ _ _ _ C X).
  - destruct X as (b' & C' & X). exact (IH P' (seq Q P) a b' c (conforms_seq _ _ _ _ _ C C') X).
Qed.

Theorem xc_list_sound P Ps a c : xc_list P Ps a c -> Conforms (xc_seqs P Ps) a c.
Proof.
  destruct Ps as [|Q Qs]; [exact (fun X => X)|]. intros (b & C & X). exact (xc_list_sound_gen Qs Q P a b c C X).
Qed.

Theorem xc_chain_sound hostv P2 P3 r c : xc_chain hostv P2 P3 r c -> Conforms (chain_spec hostv P2 P3) r c.
Proof. exact (xc_list_sound _ _ r c). Qed.

Theorem xeconf_econf {E} (Dec : E -> request -> Prop) hostv P2 P3 e c :
  XEConf Dec hostv P2 P3 e c -> EConf Dec (chain_spec hostv P2 P3) e c.
Proof. intros (r & D & X). exists r. split; [exact D|exact (xc_chain_sound _ _ _ _ _ X)]. Qed.

(** ** IP113: the model's hop relations give the exact form (refines SDChainInt.chain_conforms) *)
Theorem xc_model_conforms {E} (Dec : E -> request -> Prop) (hostv : bytes) (fwd : request -> qwrite)
  (cv3 view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop) (P2 P3s : HopSpec) :
  (forall q, Conforms P2 q (cv3 (fwd q))) -> (forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c) ->
  forall a b c, RelN (rel3 (fun e out => exists rin, Dec e rin /\ NgxPolicy hostv rin out) (RelF fwd cv3))
                    (@mid3 E (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full)) 1 a b ->
    (exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w)) ->
    XEConf Dec hostv P2 P3s a c.
Proof.
  intros HF HR3 a b c (b1 & b1' & (rin & D & Np) & M & Ef) (w & -> & Pw & Rc).
  pose proof M as (w1 & Pw1 & -> & Sm). unfold RelF in Ef. exists rin. split; [exact D|].
  apply xc_chain_iff. exists (qw_full w1), b1', (cv3 w). split; [exact (ngx_conforms _ _ _ Np)|]. split.
  - split; [|exact M]. apply (preserve_trans _ (qw_full w1) (qw_full_ws w1)); [apply trim_preserve|apply preserve_sym, sim_preserve, Sm].
  - split; [rewrite Ef; apply HF|exact (HR3 c w Pw Rc)].
Qed.

Theorem xc_chain_conforms_factor {E} (Dec : E -> request -> Prop) (hostv : bytes) (fwd : request -> qwrite)
  (cv3 view3 : qwrite -> request) (R3 : request -> request -> Prop) (P3 : qwrite -> Prop) (P2 P3s : HopSpec)
  (HF : forall q, Conforms P2 q (cv3 (fwd q))) (HR3 : forall c w, P3 w -> R3 c (view3 w) -> Conforms P3s (cv3 w) c) a b c
  (Rl : RelN (rel3 (fun e out => exists rin, Dec e rin /\ NgxPolicy hostv rin out) (RelF fwd cv3))
             (@mid3 E (MidR qw_full_ws req_sim qw_ok_ws_rt qw_full)) 1 a b)
  (Rd : exists w, b = cv3 w /\ P3 w /\ R3 c (view3 w)) :
  XEConf Dec hostv P2 P3s a c /\ EConf Dec (chain_spec hostv P2 P3s) a c.
Proof.
  pose proof (xc_model_conforms Dec hostv fwd cv3 view3 R3 P3 P2 P3s HF HR3 a b c Rl Rd) as X.
  split; [exact X|exact (xeconf_econf _ _ _ _ _ _ X)].
Qed.

(** ** IP113: level (3) along the actual middle content *)
Theorem xc_via (P Q : HopSpec) Qs cx cy cz R1 R2 :
  PairsInVia (Conforms P) (xc_list Q Qs) cx cy cz R1 R2 -> PairsInF (xc_list P (Q :: Qs)) cx cz (acomp R1 R2).
Proof. exact (via_mcomp _ _ cx cy cz R1 R2). Qed.

Theorem xc_pinf (P Q : HopSpec) Qs cx cy cz R1 R2 :
  PairsInF (Conforms P) cx cy R1 -> PairsInF (xc_list Q Qs) cy cz R2 -> (forall i j, R1 i j -> exists b, cy j = Some b) ->
  PairsInVia (Conforms P) (xc_list Q Qs) cx cy cz R1 R2 /\ PairsInF (xc_list P (Q :: Qs)) cx cz (acomp R1 R2).
Proof.
  intros P1 P2 C. pose proof (pinf_via _ _ cx cy cz R1 R2 P1 P2 C) as V. split; [exact V|exact (xc_via P Q Qs cx cy cz R1 R2 V)].
Qed.

Theorem xc_via_seq (P Q : HopSpec) Qs cx cy cz R1 R2 :
  PairsInVia (Conforms P) (xc_list Q Qs) cx cy cz R1 R2 -> PairsInF (Conforms (xc_seqs P (Q :: Qs))) cx cz (acomp R1 R2).
Proof.
  intros V i k a c A Ea Ec. apply xc_list_sound. exact (xc_via P Q Qs cx cy cz R1 R2 V i k a c A Ea Ec).
Qed.

(** ** IP115: framing *)
Definition FrameOK (c : request) : Prop :=
  (fnorm (field_values s_transfer_encoding (req_fields c)) = fnorm [s_chunked] /\
   field_values s_content_length (req_fields c) = []) \/
  (field_values s_transfer_encoding (req_fields c) = [] /\
   fnorm (field_values s_content_length (req_fields c)) = fnorm [H1Ser.dec (length (req_body c))]).

Lemma fnorm_nil l l' : fnorm l = fnorm l' -> l = [] -> l' = [].
Proof. intros E ->. destruct l' as [|x l']; [reflexivity|discriminate E]. Qed.

Theorem frm_preserve (k : bytes -> bool) b c :
  Preserve k b c -> k s_transfer_encoding = true -> k s_content_length = true -> FrameOK b -> FrameOK c.
Proof.
  intros (_ & _ & Bd & F) Kt Kc Fr. pose proof (F _ Kt) as Et. pose proof (F _ Kc) as Ec.
  destruct Fr as [(T & L)|(T & L)].
  - left. split; [rewrite Et; exact T|exact (fnorm_nil _ _ (eq_sym Ec) L)].
  - right. split; [exact (fnorm_nil _ _ (eq_sym Et) T)|rewrite Ec, Bd; exact L].
Qed.

Theorem frm_ngx h a c : Conforms (ngx_spec h) a c -> FrameOK c.
Proof.
  intros C. destruct (ngxa_cl_consistent _ _ _ C) as [(T & L)|(T & L)].
  - left. rewrite T. split; [reflexivity|exact L].
  - right. rewrite L. split; [exact T|reflexivity].
Qed.

Theorem frm_mid b c : Conforms mid_spec b c -> FrameOK b -> FrameOK c.
Proof. intros (Pr & _). exact (frm_preserve _ _ _ Pr eq_refl eq_refl). Qed.

Theorem frm_sim b c : Conforms sim_spec b c -> FrameOK b -> FrameOK c.
Proof. intros (Pr & _). exact (frm_preserve _ _ _ Pr eq_refl eq_refl). Qed.

Theorem frm_xc h P2 P3 r c :
  xc_chain h P2 P3 r c ->
  ((forall a b, Conforms P2 a b -> FrameOK b) \/ (keep P2 s_transfer_encoding = true /\ keep P2 s_content_length = true)) ->
  keep P3 s_transfer_encoding = true -> keep P3 s_content_length = true -> FrameOK c.
Proof.
  intros X H2 K3t K3c. apply xc_chain_iff in X as (b1 & b1' & b2 & C1 & C2 & C3 & (Pr4 & _)).
  apply (frm_preserve _ _ _ Pr4 K3t K3c). destruct H2 as [E|(K2t & K2c)]; [exact (E _ _ C3)|].
  apply (frm_preserve _ _ _ (proj1 C3) K2t K2c), (frm_mid _ _ C2), (frm_ngx _ _ _ C1).
Qed.

Theorem frm_xc_ngx h h' r c : xc_chain h (ngx_spec h') sim_spec r c -> FrameOK c.
Proof. intros X. exact (frm_xc _ _ _ _ _ X (or_introl (frm_ngx h')) eq_refl eq_refl). Qed.

(** ** IP114, IP115: the gap pair *)
Lemma cE_not_frame : ~ FrameOK cE.
Proof. intros [(T & _)|(_ & L)]; [vm_compute in T|vm_compute in L]; discriminate. Qed.

Theorem frm_chain_gap :
  Conforms (chain_spec hv (ngx_spec hv') sim_spec) rE cE /\ NgxFinal hv' cE /\ ~ FrameOK cE /\
  ~ (forall h h' r c, Conforms (chain_spec h (ngx_spec h') sim_spec) r c -> FrameOK c).
Proof.
  destruct ngxa_framing_gap as (C & N & _). split; [exact C|]. split; [exact N|]. split; [exact cE_not_frame|].
  intros F. exact (cE_not_frame (F _ _ _ _ C)).
Qed.

Theorem xc_strict :
  Conforms (chain_spec hv (ngx_spec hv') sim_spec) rE cE /\ ~ xc_chain hv (ngx_spec hv') sim_spec rE cE /\
  ~ (forall h h' r c, Conforms (chain_spec h (ngx_spec h') sim_spec) r c -> xc_chain h (ngx_spec h') sim_spec r c).
Proof.
  destruct ngxa_framing_gap as (C & _). split; [exact C|].
  assert (N : ~ xc_chain hv (ngx_spec hv') sim_spec rE cE) by (intros X; exact (cE_not_frame (frm_xc_ngx _ _ _ _ X))).
  split; [exact N|]. intros F. exact (N (F _ _ _ _ C)).
Qed.

(** ** IP115: non-vacuity and the hypotheses of [frm_xc] *)
Lemma w0_full : qw_full w0 = mkRequest s_GET s_root (1, 1) (h_n ++ [xf]) [] [].
Proof. vm_compute. reflexivity. Qed.

Lemma w0_full_ws : qw_full_ws w0 = mkRequest s_GET s_root (1, 1) (h_n ++ [xf]) [] [].
Proof. vm_compute. reflexivity. Qed.

Lemma hop1_w0 : Conforms (ngx_spec hv) rin (qw_full w0).
Proof. exact (proj1 ngxa_hop_witness). Qed.

Lemma hop2_w0 : Conforms mid_spec (qw_full w0) (qw_full_ws w0).
Proof. apply mida_conforms. exact mid_w0. Qed.

Lemma hop3_w0 : Conforms (ngx_spec hv') (qw_full_ws w0) cfin.
Proof.
  split; [|exact ngx_auth_f]. rewrite w0_full_ws.
  exact (pres_hidden ngx_kept _ _ _ _ _ _ _ _ _ _ (fun _ K => K) hid_n hid_f).
Qed.

Definition drop_spec : HopSpec := {| keep := ngx_kept; auth := fun _ _ => True |}.

Lemma hid_E : AllHidden [(s2b "host", hv'); (s2b "content-length", s2b "2")].
Proof. repeat constructor. Qed.

Theorem xc_witness :
  xc_chain hv (ngx_spec hv') sim_spec rin cfin /\ FrameOK cfin /\ NgxFinal hv' cfin /\
  Conforms (chain_spec hv (ngx_spec hv') sim_spec) rin cfin.
Proof.
  assert (X : xc_chain hv (ngx_spec hv') sim_spec rin cfin).
  { apply xc_chain_iff. exists (qw_full w0), (qw_full_ws w0), cfin.
    split; [exact hop1_w0|]. split; [exact hop2_w0|]. split; [exact hop3_w0|]. apply sim_conforms, req_sim_refl. }
  split; [exact X|]. split; [exact (frm_xc_ngx _ _ _ _ X)|].
  pose proof (xc_chain_sound _ _ _ _ _ X) as C. split; [exact (proj2 (ngxa_conf_final _ _ _ _ C))|exact C].
Qed.

Theorem frm_needs_p2 :
  xc_chain hv drop_spec sim_spec rin cE /\ ~ FrameOK cE /\ keep drop_spec s_content_length = false /\
  ~ (forall a b, Conforms drop_spec a b -> FrameOK b).
Proof.
  assert (C3 : Conforms drop_spec (qw_full_ws w0) cE).
  { split; [|exact I]. rewrite w0_full_ws. exact (pres_hidden ngx_kept _ _ _ _ _ _ _ _ _ _ (fun _ K => K) hid_n hid_E). }
  split; [|split; [exact cE_not_frame|split; [reflexivity|intros F; exact (cE_not_frame (F _ _ C3))]]].
  apply xc_chain_iff. exists (qw_full w0), (qw_full_ws w0), cE.
  split; [exact hop1_w0|]. split; [exact hop2_w0|]. split; [exact C3|]. apply sim_conforms, req_sim_refl.
Qed.

Theorem frm_needs_p3 :
  xc_chain hv (ngx_spec hv') drop_spec rin cE /\ ~ FrameOK cE /\ keep drop_spec s_content_length = false.
Proof.
  split; [|split; [exact cE_not_frame|reflexivity]].
  apply xc_chain_iff. exists (qw_full w0), (qw_full_ws w0), cfin.
  split; [exact hop1_w0|]. split; [exact hop2_w0|]. split; [exact hop3_w0|].
  split; [exact (pres_hidden ngx_kept _ _ _ _ _ _ _ _ _ _ (fun _ K => K) hid_f hid_E)|exact I].
Qed.

(** ** IP112: three levels *)
Theorem ipu_levels :
  (forall h a c, Conforms (ngx_spec h) a c -> FrameOK c) /\
  (forall h h' r c, xc_chain h (ngx_spec h') sim_spec r c -> FrameOK c /\ Conforms (chain_spec h (ngx_spec h') sim_spec) r c) /\
  (Conforms (chain_spec hv (ngx_spec hv') sim_spec) rE cE /\ ~ FrameOK cE /\ ~ xc_chain hv (ngx_spec hv') sim_spec rE cE) /\
  (xc_chain hv (ngx_spec hv') sim_spec rin cfin /\ FrameOK cfin).
Proof.
  split; [exact frm_ngx|]. split; [intros h h' r c X; exact (conj (frm_xc_ngx _ _ _ _ X) (xc_chain_sound _ _ _ _ _ X))|].
  destruct xc_strict as (C & N & _). split; [exact (conj C (conj cE_not_frame N))|].
  destruct xc_witness as (X & F & _). exact (conj X F).
Qed.
