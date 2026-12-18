(** * Z01: HTTP/2 message-layer acceptance, tied to the commit

    Two acceptance predicates over a stream's input [x] (the decoded
    header section, the DATA payloads and the trailer section the run
    gave the stream):

    - [H2ImplementationAccepted x rin]: nginx's message layer
      ([NgxH2.ngx_h2_section]) accepts the section and [rin] is the
      request nginx builds from it ([H2Chain.h2_req]);
    - [H2RFCMessageAccepted mp x q]: the RFC 9113 §8 message layer with
      profile [mp] ([H2Msg.accept]) accepts the section, the content and
      the trailers, and [q] is the request it denotes.

    The two are not required to coincide.  [h2_impl_rfc] says how they
    are related: nginx's pseudo-header loop and the RFC projection
    collect the same pseudo-headers ([ngx_split]), so when nginx accepts
    and the explicit compatibility condition [H2Compat mp x] holds, the
    RFC layer accepts too, with the same method, path and content, and
    the fields nginx keeps among the RFC's regular fields.  [H2Compat]
    names exactly the points where the two layers may differ: pseudo
    headers in the trailers (§8.1), an empty http(s) [:path] (§8.3.1),
    and the profile's guards ([H2Msg.guards]: field name and value
    syntax, pseudo-header values, Content-Length, Host).

    [h2_commit_accepted] ties this to the commit: in store and forward,
    each back-end commit is a logged stream input that nginx accepted;
    for every profile [mp] for which that input is compatible, the RFC
    layer accepted it too, with the back end's body equal to the RFC
    request's content.  [h2_dev_commit] is a reachable run in which nginx
    commits a stream whose section no RFC profile accepts (a field value
    with a leading space, [NgxH2.ngx_dev_edge_ws]): the condition is not
    vacuous, and the two acceptance sets differ on a real run. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Grammar Spec SpRun ReqFwd Pair CompSpec CompStream CompTrace InstIdent InstH1
  NgxPolicy NgxH2Pair RelayClose ChainTrace ChainRun H2Chain H2Run SFChain.
From FvHttp Require H2State H2Wire H2Msg NgxH2 H1Ser Abnf Hpack ReqFwdSp.
Import ListNotations.
Import String.StringSyntax.
Local Open Scope string_scope.

Definition tr_of (x : sin) : list field := match i_tr x with Some l => l | None => [] end.

Definition H2ImplementationAccepted (x : sin) (rin : request) : Prop := h2_req x = Some rin.

Definition H2RFCMessageAccepted (mp : H2Msg.mprofile) (x : sin) (q : H2Msg.h2req) : Prop :=
  exists hs, i_fs x = Some hs /\ H2Msg.accept mp hs (i_data x) (tr_of x) = Some q.

(** The compatibility condition: the points where nginx's acceptance and
    the RFC's may differ, stated on the pseudo-headers nginx collected. *)
Definition H2Compat (mp : H2Msg.mprofile) (x : sin) : Prop :=
  forall hs ps kept, i_fs x = Some hs -> NgxH2.ngx_h2_section hs = Some (ps, kept) ->
    existsb (fun f => H2Msg.is_pseudo (fst f)) (tr_of x) = false /\
    (forall s pa, H2Msg.ps_scheme ps = Some s -> H2Msg.ps_path ps = Some pa -> H2Msg.path_present s pa = true) /\
    (forall q, H2Msg.project hs (i_data x) (tr_of x) = Some q -> H2Msg.guards mp q (i_data x) = true).

Lemma set_ps_add k v ps : NgxH2.set_ps k v ps = H2Msg.ps_add k v ps.
Proof. destruct k, ps as [m s a q]; cbn; [destruct m|destruct s|destruct a|destruct q]; reflexivity. Qed.

(** nginx's loop and the RFC projection collect the same pseudo-headers;
    nginx keeps a sublist of the regular fields. *)
Lemma ngx_split fs : forall seen ps ps1 kept,
  NgxH2.ngx_fields seen ps fs = Some (ps1, kept) ->
  exists reg, H2Msg.split_pseudo seen ps fs = Some (ps1, reg) /\ incl kept reg.
Proof.
  induction fs as [|[n v] fs IH]; intros seen ps ps1 kept E; cbn in E |- *.
  - injection E as <- <-. exists []. split; [reflexivity|intros a []].
  - destruct (NgxH2.ngx_name n) as [inv|]; [|discriminate].
    destruct (negb (NgxH2.ngx_value_ok v)); [discriminate|].
    destruct (H2Msg.is_pseudo n).
    + destruct seen; [discriminate|]. destruct (H2Msg.pkind_of n) as [k|]; [|discriminate].
      destruct (NgxH2.ngx_pseudo_ok k v); [|discriminate]. rewrite set_ps_add in E.
      destruct (H2Msg.ps_add k v ps) as [ps'|]; [|discriminate]. exact (IH _ _ _ _ E).
    + destruct (NgxH2.ngx_fields true ps fs) as [[ps' kept']|] eqn:Er; [|discriminate].
      injection E as <- <-. destruct (IH _ _ _ _ Er) as (reg & Es & Ik). rewrite Es.
      exists ((n, v) :: reg). split; [reflexivity|].
      destruct inv; intros a Ia; [right; exact (Ik a Ia)|destruct Ia as [<-|Ia]; [left; reflexivity|right; exact (Ik a Ia)]].
Qed.

(** nginx accepts + compatibility => the RFC layer accepts the same
    method, path and content. *)
Theorem h2_impl_rfc mp x rin :
  H2ImplementationAccepted x rin -> H2Compat mp x ->
  exists q, H2RFCMessageAccepted mp x q /\
    H2Msg.q_method q = req_method rin /\ H2Msg.q_path q = req_target rin /\
    H2Msg.q_body q = req_body rin /\ incl (req_fields rin) (H2Msg.q_fields q) /\ H2Msg.q_trailers q = tr_of x.
Proof.
  unfold H2ImplementationAccepted, h2_req. intros E C.
  destruct (i_fs x) as [hs|] eqn:Ef; [|discriminate].
  destruct (NgxH2.ngx_h2_section hs) as [[ps kept]|] eqn:En; [|discriminate].
  destruct (H2Msg.ps_method ps) as [m|] eqn:Em; [|discriminate].
  destruct (H2Msg.ps_path ps) as [t|] eqn:Et; [|discriminate].
  injection E as <-. destruct (C hs ps kept Ef En) as (Tr & Pp & G).
  unfold NgxH2.ngx_h2_section in En.
  destruct (NgxH2.ngx_fields false H2Msg.ps_empty hs) as [[ps1 kept1]|] eqn:Ef2; [|discriminate].
  destruct (NgxH2.ngx_section_ok ps1 kept1 && NgxH2.ngx_handlers_ok kept1 && NgxH2.ngx_method_allowed ps1) eqn:Ok;
    [|discriminate].
  injection En as <- <-.
  assert (Es : exists sc, H2Msg.ps_scheme ps1 = Some sc).
  { apply andb_true_iff in Ok as [Ok _]. apply andb_true_iff in Ok as [Ok _].
    unfold NgxH2.ngx_section_ok in Ok. rewrite Em, Et in Ok. destruct (H2Msg.ps_scheme ps1); [eauto|discriminate]. }
  destruct Es as (sc & Esc).
  destruct (ngx_split _ _ _ _ _ Ef2) as (reg & Sp & Ik).
  set (q := H2Msg.mkH2Req m sc (H2Msg.ps_authority ps1) t reg (concat (i_data x)) (tr_of x)).
  assert (Pj : H2Msg.project hs (i_data x) (tr_of x) = Some q).
  { unfold H2Msg.project. rewrite Tr, Sp, Em, Esc, Et, (Pp sc t Esc Et). reflexivity. }
  exists q. split.
  - exists hs. split; [exact Ef|]. unfold H2Msg.accept. rewrite Pj, (G q Pj). reflexivity.
  - cbn. auto.
Qed.

(** ** Tied to the commit (store and forward) *)
Theorem h2_commit_accepted p r limit hostv buffering part hp ch q S :
  H1Ser.field_ok (host_hdr hostv) && Abnf.matchb host_value hostv = true -> (forall b, concat (part b) = b) ->
  HReach p r limit false hostv buffering part hp ch ReqFwdSp.qw_bytes_sp (spec_full_mr q) S -> rt_ok (h_ws S) ->
  forall i a, nth_error (s_got _ _ _ (h_s2 S)) i = Some a ->
    exists s x rin, nth_error (h_cm S) i = Some s /\ nth_error (h_log S) i = Some (s, x) /\
      H2ImplementationAccepted x rin /\ R_h2 hostv rin a /\
      req_body a = concat (i_data x) /\
      forall mp, H2Compat mp x ->
        exists qr, H2RFCMessageAccepted mp x qr /\ H2Msg.q_body qr = req_body a /\
          H2Msg.q_method qr = req_method rin /\ H2Msg.q_path qr = req_target rin /\
          incl (req_fields rin) (H2Msg.q_fields qr).
Proof.
  intros Hh Hp H Rt i a Ea.
  destruct (h2_chain_store_forward p r limit hostv buffering part hp ch q S Hh Hp H Rt) as [C _].
  destruct (C i a Ea) as (s & x & k & c & al & en & hb & rs & cm & hst & I & rin & Es & El & _ & _ & _ & _ & _ & _ & _ & _ & _ & Er & Hr & Eb).
  exists s, x, rin. split; [exact Es|]. split; [exact El|]. split; [exact Er|]. split; [exact Hr|]. split; [exact Eb|].
  intros mp Cm. destruct (h2_impl_rfc mp x rin Er Cm) as (qr & Acc & Em & Et & Eb2 & Ii & _).
  exists qr. split; [exact Acc|]. split; [|auto].
  rewrite Eb2, Eb. unfold H2ImplementationAccepted, h2_req in Er.
  destruct (i_fs x); [|discriminate]. destruct (NgxH2.ngx_h2_section _) as [[ps kept]|]; [|discriminate].
  destruct (H2Msg.ps_method ps), (H2Msg.ps_path ps); try discriminate. injection Er as <-. reflexivity.
Qed.

(** ** The two acceptance sets differ on a reachable run *)

(** Stream 1: GET / with "a: \x20b" (a leading space in the value). *)
Definition blk_dev : bytes :=
  lit ":method" "GET" ++ lit ":scheme" "https" ++ lit ":authority" "a" ++ lit ":path" "/" ++ lit "a" " b".
Definition f_dev := H2Wire.mkFrame H2Wire.FT_HEADERS (H2Wire.FL_END_HEADERS + H2Wire.FL_END_STREAM) 1 blk_dev.

Definition dev_a : option hj := hrun_h2 (hinit Hpack.p_std) [HEFrame f_dev].
Definition dev_b : option hj := match dev_a with Some X => hrun_h2 X (ev_read X) | None => None end.

Lemma dev_b_some : exists S, dev_b = Some S.
Proof. vm_compute. eexists. reflexivity. Qed.

Lemma dev_b_reach S : dev_b = Some S -> HRex S.
Proof.
  unfold dev_b. destruct dev_a as [Sa|] eqn:Ea; [|discriminate]. intros Eb.
  pose proof (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ (HR0' _ _ _ _ _ _ _ _ _ _ _) Ea) as Ra.
  exact (hrun_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ra Eb).
Qed.

Theorem h2_dev_commit :
  exists S x rin, HRex S /\ rt_ok (h_ws S) /\ length (s_got _ _ _ (h_s2 S)) = 1 /\
    nth_error (h_log S) 0 = Some (1, x) /\
    H2ImplementationAccepted x rin /\
    forall mp qr, ~ H2RFCMessageAccepted mp x qr.
Proof.
  destruct dev_b_some as [S HS]. pose proof (dev_b_reach S HS) as H.
  vm_compute in HS. injection HS as <-.
  eexists. eexists. eexists. split; [exact H|]. split; [repeat constructor|]. split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
  intros mp qr (hs & Ef & Acc). vm_compute in Ef. injection Ef as <-.
  change (H2Msg.accept mp NgxH2.w_edge_ws [] [] = Some qr) in Acc.
  rewrite (NgxH2.rfc_rejects_all _ (proj2 NgxH2.ngx_dev_edge_ws) mp) in Acc. discriminate.
Qed.

(** And the compatibility condition is met on the witness run of
    [H2Run], for the strictest RFC profile: there both layers accept
    every committed stream. *)
Ltac compat_tac :=
  let hs := fresh in let ps := fresh in let kept := fresh in let Ef := fresh in let En := fresh in
  intros hs ps kept Ef En; vm_compute in Ef; injection Ef as <-; vm_compute in En; injection En as <- <-;
  split; [reflexivity|]; split;
  [let s0 := fresh in let pa := fresh in let E1 := fresh in let E2 := fresh in
   intros s0 pa E1 E2; injection E1 as <-; injection E2 as <-; reflexivity
  |let q := fresh in let Pj := fresh in intros q Pj; vm_compute in Pj; injection Pj as <-; vm_compute; reflexivity].

Ltac accepted_tac := do 2 eexists; split; [vm_compute; reflexivity|]; eexists; split; [reflexivity|vm_compute; reflexivity].

Theorem h2_witness_compat :
  exists S, HRex S /\ length (h_log S) = 2 /\
    forall s x, In (s, x) (h_log S) ->
      H2Compat H2Msg.p_strict x /\
      exists rin qr, H2ImplementationAccepted x rin /\ H2RFCMessageAccepted H2Msg.p_strict x qr.
Proof.
  destruct run_d_some as [S HS]. pose proof (run_d_reach S HS) as H.
  vm_compute in HS. injection HS as <-.
  eexists. split; [exact H|]. split; [reflexivity|].
  intros s x I. cbn [h_log] in I.
  destruct I as [E|[E|[]]]; injection E as <- <-; (split; [compat_tac|accepted_tac]).
Qed.
