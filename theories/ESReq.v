(** * ES-VI-D3, part 1: request message semantics on frames
      (ES232, ES233, ES235–ES237)

    The request direction reuses the stream-level reassembly of
    [ESMsgFrame] ([lscan], [ldec], [mfold]) with the classifier [nf] that
    calls no field block interim: a request has no 1xx part.  The first
    field block is the request header section, a second one (with
    END_STREAM and no pseudo-header) the trailer section, DATA content
    between them the body.

    Two checks are kept apart, because the server may act on the first
    before the second is possible:

    - [req_head]: the checks of [H2Msg.accept] that depend on the header
      section alone ([H2Msg.project] of the fields with no body and no
      trailers, then [head_guards]: the field checks, the pseudo-header
      checks and the Host/[:authority] check).  The method of a request
      is known, verified, once [req_head] succeeds: [hmeth].
    - [req_of]: the whole [H2Msg.accept] on the reassembled message,
      Content-Length against the body and the trailer checks included.

    [accept_head]: whatever [H2Msg.accept] accepts passed [req_head]
    with the same method, scheme, authority, path and fields, so the
    method verified early is the method of the accepted request.

    ES236 [req_framing_invariance]: [req_sem] (reassembly, then
    [H2Msg.accept]) is invariant under every reframing [Refr].
    ES237 [realize_req]: every request message accepted by
    [H2Msg.accept] is the [req_sem] of its canonical framing, which the
    sender automaton accepts and ends; so is every reframing of it. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes.
From FvHttp Require H2Msg.
From FvHttp Require Import ESFrame ESMsg ESMsgFrame.
Import ListNotations.

(** No request field block is interim. *)
Definition nf (fs : list field) : bool := false.

(** ** ES235: the header-section checks *)

Definition head_guards (p : H2Msg.mprofile) (q : H2Msg.h2req) : bool :=
  H2Msg.field_checks p (H2Msg.q_fields q) && H2Msg.pseudo_checks (H2Msg.mp_pseudo p) q &&
  (negb (H2Msg.mp_host_check p) || H2Msg.host_agrees_n (H2Msg.q_scheme q) (H2Msg.q_authority q) (H2Msg.q_fields q)).

Definition req_head (p : H2Msg.mprofile) (fs : list field) : option H2Msg.h2req :=
  match H2Msg.project fs [] [] with
  | Some q => if head_guards p q then Some q else None
  | None => None
  end.

(** The verified method of a header section. *)
Definition hmeth (p : H2Msg.mprofile) (fs : list field) : option bytes := option_map H2Msg.q_method (req_head p fs).

Definition HeadOK (p : H2Msg.mprofile) (fs : list field) (m : bytes) : Prop :=
  exists q, req_head p fs = Some q /\ H2Msg.q_method q = m.

Lemma hmeth_iff p fs m : hmeth p fs = Some m <-> HeadOK p fs m.
Proof.
  unfold hmeth, HeadOK. destruct (req_head p fs) as [q|]; cbn.
  - split; [intros H; injection H as <-; exists q; auto|intros (q' & H & <-); injection H as ->; reflexivity].
  - split; [discriminate|intros (q' & H & _); discriminate].
Qed.

(** The method verified on the header section is the method of the
    request [H2Msg.accept] accepts. *)
Theorem accept_head p fs data tr r : H2Msg.accept p fs data tr = Some r ->
  exists q, req_head p fs = Some q /\ H2Msg.q_method q = H2Msg.q_method r /\ H2Msg.q_scheme q = H2Msg.q_scheme r /\
    H2Msg.q_authority q = H2Msg.q_authority r /\ H2Msg.q_path q = H2Msg.q_path r /\ H2Msg.q_fields q = H2Msg.q_fields r.
Proof.
  unfold H2Msg.accept, req_head, H2Msg.project. cbn [existsb].
  destruct (existsb (fun f => H2Msg.is_pseudo (fst f)) tr); [discriminate|].
  destruct (H2Msg.split_pseudo false H2Msg.ps_empty fs) as [[ps rg]|]; [|discriminate].
  destruct (H2Msg.ps_method ps) as [m|]; [|discriminate].
  destruct (H2Msg.ps_scheme ps) as [sc|]; [|discriminate].
  destruct (H2Msg.ps_path ps) as [pa|]; [|discriminate].
  destruct (H2Msg.path_present sc pa); [|discriminate].
  destruct (H2Msg.guards p _ data) eqn:G; [|discriminate]. intros H. injection H as <-.
  unfold H2Msg.guards, head_guards in *. cbn [H2Msg.q_fields H2Msg.q_trailers H2Msg.q_scheme H2Msg.q_authority] in *.
  apply andb_true_iff in G as (G & Hh). apply andb_true_iff in G as (G & _).
  apply andb_true_iff in G as (G & P). apply andb_true_iff in G as (F1 & _).
  unfold H2Msg.pseudo_checks in *. cbn [H2Msg.q_method H2Msg.q_scheme H2Msg.q_path H2Msg.q_authority] in *.
  rewrite P, F1, Hh. cbn. eexists. split; [reflexivity|]. cbn. auto.
Qed.

Corollary accept_hmeth p fs data tr r : H2Msg.accept p fs data tr = Some r -> hmeth p fs = Some (H2Msg.q_method r).
Proof. intros H. destruct (accept_head p fs data tr r H) as (q & Hq & Hm & _). unfold hmeth. rewrite Hq. cbn. congruence. Qed.

(** ** The request a reassembled message denotes *)

Definition req_of (p : H2Msg.mprofile) (x : xmsg) : option H2Msg.h2req := H2Msg.accept p (mhead x) [mbody x] (mtrail x).

(** A valid request message: no interim part, accepted by [H2Msg.accept]. *)
Definition ReqValid (p : H2Msg.mprofile) (x : xmsg) (r : H2Msg.h2req) : Prop := minfo x = [] /\ req_of p x = Some r.

Lemma req_of_body p x r : req_of p x = Some r -> H2Msg.q_body r = mbody x /\ H2Msg.q_trailers r = mtrail x.
Proof.
  unfold req_of, H2Msg.accept, H2Msg.project.
  destruct (existsb (fun f => H2Msg.is_pseudo (fst f)) (mtrail x)); [discriminate|].
  destruct (H2Msg.split_pseudo false H2Msg.ps_empty (mhead x)) as [[ps rg]|]; [|discriminate].
  destruct (H2Msg.ps_method ps) as [m|]; [|discriminate].
  destruct (H2Msg.ps_scheme ps) as [sc|]; [|discriminate].
  destruct (H2Msg.ps_path ps) as [pa|]; [|discriminate].
  destruct (H2Msg.path_present sc pa); [|discriminate].
  destruct (H2Msg.guards p _ _); [|discriminate]. intros H. injection H as <-. cbn. rewrite app_nil_r. auto.
Qed.

Lemma req_of_trailers p x r : req_of p x = Some r -> existsb (fun f => H2Msg.is_pseudo (fst f)) (mtrail x) = false.
Proof. unfold req_of, H2Msg.accept, H2Msg.project. destruct (existsb (fun f => H2Msg.is_pseudo (fst f)) (mtrail x)); [discriminate|reflexivity]. Qed.

(** ** ES232, ES233: reassembly without interim parts *)

Lemma mev_info st e : minfo (snd st) = [] -> minfo (snd (mev nf st e)) = [].
Proof.
  destruct st as [[| | |] m]; destruct e as [es fs|es d]; cbn; intros H;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; exact H.
Qed.

Lemma mfold_info st E : minfo (snd st) = [] -> minfo (snd (mfold nf st E)) = [].
Proof. revert st. induction E as [|e E IH]; intros st H; [exact H|]. apply IH. apply mev_info. exact H. Qed.

(** After the header section, the phase never returns to [RHead] and
    the header section never changes. *)
Lemma mev_head st e : fst st <> RHead -> fst (mev nf st e) <> RHead /\ mhead (snd (mev nf st e)) = mhead (snd st).
Proof.
  destruct st as [[| | |] m]; cbn; intros N; [exfalso; exact (N eq_refl)| | |];
    destruct e as [es fs|es d]; cbn;
    repeat match goal with |- context [if ?c then _ else _] => destruct c end; cbn; split; try discriminate; reflexivity.
Qed.

Lemma mev_bad m e : mev nf (RBad, m) e = (RBad, m).
Proof. destruct e; reflexivity. Qed.

(** ES236 semantics: reassembly, then [H2Msg.accept]. *)
Section Sem.
Context {D : Type}.
Variable dec : D -> bytes -> option (D * list field).
Variable p : H2Msg.mprofile.

Definition req_sem (d : D) (F : list xframe) : option (D * H2Msg.h2req) :=
  match reasm dec nf d F with
  | Some (d', (RDone, x)) => match req_of p x with Some r => Some (d', r) | None => None end
  | _ => None
  end.

Lemma req_sem_info d F d' r : req_sem d F = Some (d', r) ->
  exists x, reasm dec nf d F = Some (d', (RDone, x)) /\ ReqValid p x r.
Proof.
  unfold req_sem. destruct (reasm dec nf d F) as [[d1 [[| | |] x]]|] eqn:R; try discriminate.
  destruct (req_of p x) as [r'|] eqn:Q; [|discriminate]. intros H. injection H as <- <-.
  exists x. split; [reflexivity|]. split; [|exact Q].
  unfold reasm in R. destruct (lscan None F) as [[L [ob|]]|]; try discriminate.
  destruct (ldec dec d L) as [[d2 E]|]; [|discriminate]. injection R as _ R.
  pose proof (mfold_info s0 E eq_refl) as I. rewrite R in I. exact I.
Qed.

(** ES236 (INV118 for requests): reframing changes neither the request
    nor the decoder state nor the sender's verdict nor the content
    length; only padding and the frame count may differ. *)
Theorem req_framing_invariance d F G : Refr F G ->
  req_sem d F = req_sem d G /\ sfold SP0 F = sfold SP0 G /\ nsumL (map clen F) = nsumL (map clen G) /\
  nsumL (map fclen F) = nsumL (map clen F) + nsumL (map fpad F) /\
  nsumL (map fclen G) = nsumL (map clen G) + nsumL (map fpad G).
Proof.
  intros R. destruct (framing_invariance dec nf d F G R) as (A & B & C & E1 & E2).
  split; [unfold req_sem; rewrite A; reflexivity|]. auto.
Qed.

End Sem.

(** ** ES237: realizability *)

Section Real.
Context {D : Type}.
Variable dec : D -> bytes -> option (D * list field).
Variable enc : D -> list field -> D * bytes.
Hypothesis E : EncOK dec enc.

(** A valid request is the reassembly of its canonical framing ([canon]
    with no interim part: one HEADERS frame for the header section, one
    DATA frame for the body if any, one HEADERS frame for the trailers
    if any). *)
Theorem realize_req p x r sid d : ReqValid p x r ->
  let '(d', F) := canon enc sid d x in
  reasm dec nf d F = Some (d', (RDone, x)) /\ req_sem dec p d F = Some (d', r) /\
  sfold SP0 F = Some SPEnd /\ Forall (fun f => xsid f = sid) F.
Proof.
  intros [Hi Hr]. pose proof (req_of_trailers p x r Hr) as Np.
  assert (Main : let '(d', F) := canon enc sid d x in
     reasm dec nf d F = Some (d', (RDone, x)) /\ sfold SP0 F = Some SPEnd /\ Forall (fun f => xsid f = sid) F).
  { destruct x as [ivs hd bd tr]. cbn [minfo mhead mbody mtrail] in *. subst ivs.
    unfold canon. cbn [minfo mhead mbody mtrail canon_info app].
    destruct (enc d hd) as [d2 rh] eqn:Eh. pose proof (E d hd) as Dh. rewrite Eh in Dh. cbn in Dh.
    destruct tr as [|t tr'].
    - destruct bd as [|b bd'].
      + split; [|split; [reflexivity|repeat constructor]].
        unfold reasm. cbn. rewrite Dh. reflexivity.
      + split; [|split; [reflexivity|repeat constructor]].
        unfold reasm. cbn. rewrite Dh. reflexivity.
    - destruct (enc d2 (t :: tr')) as [d3 rt] eqn:Et. pose proof (E d2 (t :: tr')) as Dt. rewrite Et in Dt. cbn in Dt.
      destruct bd as [|b bd']; cbn [app].
      + split; [|split; [reflexivity|repeat constructor]].
        unfold reasm. cbn -[existsb]. rewrite Dh, Dt. unfold mfold. cbn -[existsb]. rewrite Np. reflexivity.
      + split; [|split; [reflexivity|repeat constructor]].
        unfold reasm. cbn -[existsb]. rewrite Dh, Dt. unfold mfold. cbn -[existsb]. rewrite Np. reflexivity. }
  destruct (canon enc sid d x) as [d' F]. destruct Main as (R & S & Fs).
  split; [exact R|]. split; [unfold req_sem; rewrite R, Hr; reflexivity|]. auto.
Qed.

Corollary realize_req_refr p x r sid d G : ReqValid p x r -> Refr (snd (canon enc sid d x)) G ->
  req_sem dec p d G = Some (fst (canon enc sid d x), r) /\ sfold SP0 G = Some SPEnd.
Proof.
  intros V R. pose proof (realize_req p x r sid d V) as H. destruct (canon enc sid d x) as [d' F] eqn:C. cbn in *.
  destruct H as (_ & H1 & H2 & _). destruct (req_framing_invariance dec p d F G R) as (A & B & _).
  split; congruence.
Qed.

End Real.
