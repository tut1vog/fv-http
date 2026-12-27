(** * HCC v1: the frozen-candidate entry of SD-II (SD-II-R-FINAL, F176–F181)

    One concrete candidate, every strategy fixed, for HS and IV to cite:

    - [Observation]: [RResp5.rhop] with requests seen as [RField5.qview]
      (method, the target identity of [RCore5], fields compared by
      [SNField.FKeep], content, trailers, content start) and responses as
      [RResp5.rview] (status, method, role, boundary, end of connection);
      method and end are extracted by [qm], [rmeth], [rclose].
    - [WF]: [RResp5.WFV] and F176's status binding [StatWF]: one
      component never records two statuses for one response instance.
    - [Complete]: [RResp5.CompleteV] with [qfull] (a determined target,
      F179) and [rfullc], and F176's completeness of connection-level
      responses ([ConnLevelFull]: everything but the method).
    - [Consistent]: [RResp5.ConsV] with [qok] on each connection, the
      relay relation [fwd1] (HF's end-to-end fields; adding
      [Expect: 100-continue] allowed exactly where the proxy decided to
      expect a 100 itself, F178: [ExpectTie]), [rokc] and [rfwdc].
    - [Safe], [Viol], [Gap], [Ill]: disjoint ([verdicts_disjoint]).

    The domain: HTTP/1.1, one proxy with one upstream connection, the
    targets HF can identify; CONNECT, authority and asterisk forms are
    outside it ([SNTarget.TUnsupported]: never complete, [unsupported]). *)
From Stdlib Require Import List Arith Lia Bool.
From FvHttp Require Import Bytes Spec HFUri RHccI RHop4 RResolve RHop5 RResp5 RCore5 RField5.
From FvHttp Require RHop4Ex RResp5Ex RInteg5 RHist5 RHccIEx RHop3 SNField SNTarget SLHist H1Joint HFField.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.

(** ** F178: the proxy's own Expect *)
Definition s_expect : bytes := B "expect".
Definition expects (fs : list field) : bool := existsb (fun f => bytes_eqb (lower (fst f)) s_expect) fs.
Definition drop_expect (fs : list field) : list field := filter (fun f => negb (bytes_eqb (lower (fst f)) s_expect)) fs.
Definition dropx (v : qview) : qview := QV (qm v) (qt v) (option_map drop_expect (qf v)) (qc v) (qtr v) (qs v).

(** The proxy added [Expect: 100-continue] to a request that had none. *)
Definition AddsExpect (v v' : qview) : Prop :=
  exists fs fs', qf v = Some fs /\ qf v' = Some fs' /\ expects fs = false /\ field_values s_expect fs' = [B "100-continue"].

Definition fwd1 (v v' : qview) : Prop := qfwd v v' \/ (AddsExpect v v' /\ qfwd v (dropx v')).

Definition Observation : Type := @rhop qview rview.

(** The added Expect is the proxy's decision ([pexp]) and only that. *)
Definition ExpectTie (e : Observation) : Prop :=
  forall c i k v v', In ((c, i), k) (fq (hx e)) -> cval (hx e) c i = Some v -> pval (hx e) k = Some v' ->
    (~ qfwd v v' -> In k (pexp (hx e))) /\ (In k (pexp (hx e)) -> AddsExpect v v').

(** ** F176: one status per response instance and component *)
Definition sagree (x : option nat) (st : nat) : Prop := forall st', x = Some st' -> st' = st.

Definition StatWF (e : Observation) : Prop :=
  (forall c s st r, In (s, st) (snd (crs_at (h5 e) c)) -> In (s, r) (snd (cvw_at e c)) -> sagree (rs r) st) /\
  (forall s st r, In (s, st) (snd (urs (h5 e))) -> In (s, r) (snd (uvw e)) -> sagree (rs r) st) /\
  (forall k n st s r, In ((k, n), st) (ust (hx e)) -> nth_error (uinst (hx e) k) n = Some s -> In (s, r) (snd (uvw e)) -> sagree (rs r) st).

Definition lfull (r : rview) : Prop := rs r <> None /\ rrole r <> None /\ rbnd r <> None /\ rclose r <> None.

Definition ConnLevelFull (e : Observation) : Prop :=
  (forall c o xs s, nth_error (cs (hx e)) c = Some (o, xs) -> In (s, None) (ig o) -> exists r, In (s, r) (fst (cvw_at e c)) /\ lfull r) /\
  (forall s, In (s, None) (ig (up (hx e))) -> exists r, In (s, r) (fst (uvw e)) /\ lfull r).

(** ** The candidate *)
Definition WF (e : Observation) : Prop := WFV qm rmeth rclose e /\ StatWF e.
Definition Complete (e : Observation) : Prop := CompleteV qfull rfullc e /\ ConnLevelFull e.
Definition Consistent (e : Observation) : Prop := ConsV qok qok fwd1 rokc rfwdc e /\ ExpectTie e.

Definition Safe e : Prop := WF e /\ Complete e /\ Consistent e.
Definition Viol e : Prop := WF e /\ ~ Consistent e.
Definition Gap e : Prop := WF e /\ ~ Complete e /\ Consistent e.
Definition Ill e : Prop := ~ WF e.

Theorem verdicts_disjoint (e : Observation) :
  ~ (Safe e /\ Viol e) /\ ~ (Safe e /\ Gap e) /\ ~ (Viol e /\ Gap e) /\ ~ (Ill e /\ (Safe e \/ Viol e \/ Gap e)).
Proof.
  split; [intros ((_ & _ & C) & (_ & N)); exact (N C)|].
  split; [intros ((_ & K & _) & (_ & N & _)); exact (N K)|].
  split; [intros ((_ & N) & (_ & _ & C)); exact (N C)|].
  intros (I & [(W & _)|[(W & _)|(W & _)]]); exact (I W).
Qed.

(** Out of the domain: a target HF cannot identify never makes a view
    complete (F179). *)
Theorem unsupported v t : qt v = Some t -> tcls t <> SNTarget.TIdent -> ~ qfull v.
Proof. intros E N (_ & (t' & i & E' & C & _) & _). rewrite E in E'. injection E' as <-. exact (N C). Qed.

Theorem undetermined v t : qt v = Some t -> tid t = None -> ~ qfull v.
Proof. intros E N (_ & (t' & i & E' & _ & I) & _). rewrite E in E'. injection E' as <-. rewrite N in I. discriminate I. Qed.

(** The violations of the integrated layers remain violations. *)
Theorem viol_of_cons5 (e : Observation) : WF e -> ~ Cons5 qok qok fwd1 (h5 e) -> Viol e.
Proof. intros W N. split; [exact W|intros ((C & _) & _); exact (N C)]. Qed.

(** ** History: PH-01, PH-09, PH-23 on HCC v1 *)
Theorem ph23 (e : Observation) x : WF e -> RHist5.Rep x (up (hx e)) -> SLHist.TwoInOne (H1Joint.x_cw x) (H1Joint.x_sr x) -> Viol e.
Proof. intros W Rp F. apply (viol_of_cons5 e W). intros (_ & U & _). exact (RHist5.ph23_hccixr qok x _ _ _ _ Rp F U). Qed.

Theorem ph01 (e : Observation) x : WF e -> RHist5.Rep x (up (hx e)) -> SLHist.StartInside (H1Joint.x_cw x) (H1Joint.x_sr x) -> Viol e.
Proof. intros W Rp F. apply (viol_of_cons5 e W). intros (_ & U & _). exact (RHist5.ph01_hccixr qok x _ _ _ _ Rp F U). Qed.

(** A client hop inconsistent without a connection-level response. *)
Theorem client_viol (e : Observation) c o xs : WF e -> nth_error (cs (hx e)) c = Some (o, xs) -> (forall s, ~ In (s, None) (ig o)) -> ~ HCCIx qok o xs -> Viol e.
Proof.
  intros W N Nc X. apply (viol_of_cons5 e W). intros (Cc & _).
  apply X. apply (proj1 (hccixr_no_conn qok o xs (fst (crs_at (h5 e) c)) (snd (crs_at (h5 e) c)) Nc)). exact (Cc c o xs N).
Qed.

(** ** From the fifth-round judgement *)
Lemma cons5_mono (e : Observation) : Cons5 qok qok qfwd (h5 e) -> Cons5 qok qok fwd1 (h5 e).
Proof.
  intros (A & B & F & R). split; [exact A|split; [exact B|split; [|exact R]]].
  intros c i k v v' I Ec Ep. left. exact (F c i k v v' I Ec Ep).
Qed.

Lemma tie_nil (e : Observation) : pexp (hx e) = [] -> Cons5 qok qok qfwd (h5 e) -> ExpectTie e.
Proof.
  intros P (_ & _ & F & _) c i k v v' I Ec Ep. rewrite P. split; [intros N; exact (N (F c i k v v' I Ec Ep))|intros []].
Qed.

(** An observation judged safe by [RResp5] with the plain relay relation,
    and no Expect of the proxy's own, is safe here once its statuses are
    bound and its connection-level responses complete. *)
Theorem safe_of_safev (e : Observation) : SafeV qok qok qfwd qfull rokc rfwdc rfullc qm rmeth rclose e -> StatWF e -> ConnLevelFull e ->
  pexp (hx e) = [] -> Safe e.
Proof.
  intros (W & K & (C5 & A & B & R)) S L P. split; [split; [exact W|exact S]|split; [split; [exact K|exact L]|split]].
  - split; [exact (cons5_mono e C5)|split; [exact A|split; [exact B|exact R]]].
  - exact (tie_nil e P C5).
Qed.

(** F178: an unaccounted change of the request, the added Expect
    included, is a violation where the proxy made no such decision. *)
Theorem viol_unowned (e : Observation) c i k v v' : WF e -> In ((c, i), k) (fq (hx e)) -> cval (hx e) c i = Some v -> pval (hx e) k = Some v' ->
  ~ qfwd v v' -> ~ In k (pexp (hx e)) -> Viol e.
Proof. intros W I Ec Ep N P. split; [exact W|intros (_ & T)]. exact (P (proj1 (T c i k v v' I Ec Ep) N)). Qed.

(** Statuses: one component with two statuses for one response is ill
    formed; two components that disagree are a violation. *)
Theorem stat_ill_client (e : Observation) c s st r st' : In (s, st) (snd (crs_at (h5 e) c)) -> In (s, r) (snd (cvw_at e c)) -> rs r = Some st' -> st' <> st -> Ill e.
Proof. intros I J E N (_ & S & _). exact (N (S c s st r I J st' E)). Qed.

Theorem stat_ill_up (e : Observation) k n st s r st' : In ((k, n), st) (ust (hx e)) -> nth_error (uinst (hx e) k) n = Some s -> In (s, r) (snd (uvw e)) ->
  rs r = Some st' -> st' <> st -> Ill e.
Proof. intros I N J E Ne (_ & _ & _ & S). exact (Ne (S k n st s r I N J st' E)). Qed.
