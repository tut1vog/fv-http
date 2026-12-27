(** * HS-V-C, HS571-HS575 (file HSLayout): the interval layout, extracted from the two sides' states

    HS-F231 and HS-F233 are the gap both the positive witness
    ([HSDomRun.dom_both_after]) and the negative one ([HSLow.dom_both_viol])
    have been standing on: the observation's spans were read off the run
    by hand, and nothing said that the bytes the server wrote actually lie
    at those spans.

    This file closes that for the runs of this line.  [LayoutOk] says what
    it means for a span table to be the layout of a run:

    - the texts, concatenated in order, are exactly what the server wrote
      ([HFServerConn.s_out]);
    - the client received that same stream ([HFClientConn.c_all]);
    - the responses the client archived are the server's own
      ([HFServerConn.s_said]);
    - each text is a serialisation of the response at the same place
      ([RSer.RspOctets]);
    - the table is [table_of], the spans obtained by laying the texts out
      one after another, paired with those responses' statuses.

    [layout_sound] is what that buys: for every row of the table, the span
    cuts exactly that response's bytes out of each side's stream, and the
    status at the span is that response's status.  [after_layout] and
    [low_layout] give it for the 200 run and for the parameterised run of
    [HSLow] - one construction, both witnesses. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore SNTarget
  HFContext HFUri HFTargetUri HFReceive HFOctets HFGiven HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  HFDuplexEx HFMultiEx H1Joint
  RCore5 RField5 RResolve RHcc RHop3 RHop4 RHop5 RResp5 HCCv1 HSQview HSRview HSQrun HSHcc1 HSOne HSRok
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSIdle HSClose HSFixed HSHccFix
  HSProjReq HSProjResp HSProjIg HSProjIc HSProjRead HSProjMeet HSProjJoin HSProjWf HSProjNone HSProjConn HSProjSeq HSProjEx HSVtab HSAsm HSSafe1 HSSafe2 HSSafe3 HSSafe4 HSSafe5 HSSafe6
  SORead SOResp SONs SOFour
  HSEnd HSGap HSDomains HSEvent HSLayers HSShould HSBoth HSAfter HSPrefix HSDomRun HSNeeded HSStatus HSFinal HSLow HSRegress.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Cutting a span out of a byte stream *)

Definition seg (a e : nat) (u : bytes) : bytes := firstn (e - a) (skipn a u).

Lemma skipn_prefix (p x : bytes) : skipn (length p) (p ++ x) = x.
Proof. induction p as [|y p IH]; cbn; [reflexivity|exact IH]. Qed.

Lemma firstn_prefix (t r : bytes) : firstn (length t) (t ++ r) = t.
Proof.
  replace (length t) with (length t + 0) by lia.
  rewrite firstn_app_2. cbn. apply app_nil_r.
Qed.

Lemma seg_mid (p t r : bytes) : seg (length p) (length p + length t) (p ++ t ++ r) = t.
Proof.
  unfold seg.
  replace (length p + length t - length p) with (length t) by lia.
  rewrite skipn_prefix. apply firstn_prefix.
Qed.

(** ** Laying a list of texts out, one after another *)

Fixpoint spans_from (off : nat) (ts : list bytes) : list (nat * nat) :=
  match ts with
  | [] => []
  | t :: ts' => (off, off + length t) :: spans_from (off + length t) ts'
  end.

Definition spans_of (ts : list bytes) : list (nat * nat) := spans_from 0 ts.

Definition table_of (ts : list bytes) (rs : list response) : list ((nat * nat) * nat) :=
  combine (spans_of ts) (map rsp_status rs).

Lemma nth_error_combine {A B} (l : list A) (l' : list B) n a b :
  nth_error (combine l l') n = Some (a, b) ->
  nth_error l n = Some a /\ nth_error l' n = Some b.
Proof.
  revert l' n. induction l as [|x l IH]; intros [|y l'] [|n] E; cbn in E; try discriminate.
  - injection E as <- <-. split; reflexivity.
  - exact (IH l' n E).
Qed.

Lemma forall2_nth {A B} (P : A -> B -> Prop) (l : list A) (l' : list B) :
  Forall2 P l l' -> forall n a b, nth_error l n = Some a -> nth_error l' n = Some b -> P a b.
Proof.
  induction 1 as [|x y l l' Hxy Hl IH]; intros [|n] a b Ea Eb; cbn in Ea, Eb; try discriminate.
  - injection Ea as <-. injection Eb as <-. exact Hxy.
  - exact (IH n a b Ea Eb).
Qed.

Lemma nth_error_map_some {A B} (f : A -> B) (l : list A) n b :
  nth_error (map f l) n = Some b -> exists a, nth_error l n = Some a /\ b = f a.
Proof.
  rewrite nth_error_map. destruct (nth_error l n) as [a|] eqn:E; cbn; intros H; [|discriminate].
  injection H as <-. exists a. split; [reflexivity|reflexivity].
Qed.

Lemma spans_from_nth (ts : list bytes) : forall off n a e,
  nth_error (spans_from off ts) n = Some (a, e) ->
  exists t, nth_error ts n = Some t
         /\ a = off + length (concat (firstn n ts))
         /\ e = a + length t.
Proof.
  induction ts as [|t ts IH]; intros off [|n] a e E; cbn in E; try discriminate.
  - injection E as <- <-. exists t. cbn. split; [reflexivity|]. split; [lia|reflexivity].
  - destruct (IH (off + length t) n a e E) as (t' & Nt & Ea & Ee).
    exists t'. cbn. split; [exact Nt|]. split; [|exact Ee].
    rewrite length_app. lia.
Qed.

Lemma concat_split (ts : list bytes) : forall n t,
  nth_error ts n = Some t ->
  concat ts = concat (firstn n ts) ++ t ++ concat (skipn (S n) ts).
Proof.
  induction ts as [|u ts IH]; intros [|n] t E; cbn in E; try discriminate.
  - injection E as <-. cbn. reflexivity.
  - cbn. rewrite (IH n t E). now rewrite app_assoc.
Qed.

Theorem spans_cover (ts : list bytes) n a e :
  nth_error (spans_of ts) n = Some (a, e) ->
  exists t, nth_error ts n = Some t /\ seg a e (concat ts) = t.
Proof.
  intros E. destruct (spans_from_nth ts 0 n a e E) as (t & Nt & Ea & Ee).
  exists t. split; [exact Nt|].
  rewrite (concat_split ts n t Nt). subst a e.
  replace (0 + length (concat (firstn n ts))) with (length (concat (firstn n ts))) by lia.
  apply seg_mid.
Qed.

(** ** What it means for a table to be a run's layout *)

Definition LayoutOk (meth : bytes) (k : cconn) (s : sconn)
                    (ts : list bytes) (sts : list ((nat * nat) * nat)) : Prop :=
  concat ts = s_out s
  /\ c_all k = s_out s
  /\ map snd (c_got k) = concat (s_said s)
  /\ Forall2 (fun t r => exists en, RspOctets rstrict meth t r en) ts (concat (s_said s))
  /\ sts = table_of ts (concat (s_said s)).

(** HS-F231/F233: every row of the table is one response's bytes, in both
    sides' streams, and the status at the span is that response's status. *)
Theorem layout_sound meth k s ts sts (L : LayoutOk meth k s ts sts) :
  forall n a e st, nth_error sts n = Some ((a, e), st) ->
  exists t r, nth_error ts n = Some t
           /\ nth_error (concat (s_said s)) n = Some r
           /\ seg a e (s_out s) = t
           /\ seg a e (c_all k) = t
           /\ (exists en, RspOctets rstrict meth t r en)
           /\ st = rsp_status r.
Proof.
  destruct L as (Ec & Ek & _ & Fa & Es).
  intros n a e st E. rewrite Es in E.
  destruct (nth_error_combine _ _ n (a, e) st E) as (Esp & Est).
  destruct (spans_cover ts n a e Esp) as (t & Nt & Eseg).
  destruct (nth_error_map_some _ _ n st Est) as (r & Nr & Er).
  exists t, r. split; [exact Nt|]. split; [exact Nr|].
  split; [rewrite <- Ec; exact Eseg|].
  split; [rewrite Ek, <- Ec; exact Eseg|].
  split; [exact (forall2_nth _ ts _ Fa n t r Nt Nr)|exact Er].
Qed.

(** ** The 200 run: one construction, first witness *)

Lemma r408_octets : RspOctets rstrict (B "GET") HFMultiEx.t408 HFMultiEx.r408 CClose.
Proof.
  pose proof (resp_exec_sound rstrict false 200 (B "GET") HFMultiEx.t408 HFMultiEx.r408 [] CClose
                ltac:(vm_compute; reflexivity)) as X.
  destruct (proj1 (rsp_octets _ _ _ _ _ _) X) as (u & E & W).
  rewrite app_nil_r in E. subst u. exact W.
Qed.

Theorem after_layout (m : bytes) :
  LayoutOk (B "GET") ak8 (as7 m) [ok3; HFMultiEx.t408] sts_after.
Proof.
  split; [cbn [concat]; rewrite app_nil_r; reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  - constructor.
    + exists CKeep.
      pose proof (resp_exec_sound rstrict false 200 (B "GET") ok3 ok3_r [] CKeep
                    ltac:(vm_compute; reflexivity)) as X.
      destruct (proj1 (rsp_octets _ _ _ _ _ _) X) as (u & E & W).
      rewrite app_nil_r in E. subst u. exact W.
    + constructor; [exists CClose; exact r408_octets|constructor].
  - vm_compute. reflexivity.
Qed.

(** ** The parameterised run of [HSLow]: the same construction, second witness *)

Section LowLayout.
Variables (T : bytes) (R : response).
Hypothesis RE : resp_exec rstrict false 200 (B "GET") T = Ok (R, CKeep) [].

Theorem low_layout (m : bytes) :
  LayoutOk (B "GET") (bk8 T R) (bs7 T R m) [T; HFMultiEx.t408] (sts_low T R).
Proof.
  split; [cbn [concat]; rewrite app_nil_r; reflexivity|].
  split; [reflexivity|].
  split; [reflexivity|].
  split.
  - constructor.
    + exists CKeep.
      pose proof (resp_exec_sound rstrict false 200 (B "GET") T R [] CKeep RE) as X.
      destruct (proj1 (rsp_octets _ _ _ _ _ _) X) as (u & E & W).
      rewrite app_nil_r in E. subst u. exact W.
    + constructor; [exists CClose; exact r408_octets|constructor].
  - unfold sts_low, table_of, spans_of, spA, spB.
    cbn [concat s_said bs7 map combine spans_from app].
    replace (rsp_status HFMultiEx.r408) with 408 by (vm_compute; reflexivity).
    reflexivity.
Qed.

End LowLayout.

(** The 042 instance, and with it the layout of the negative witness. *)
Theorem low42_layout (m : bytes) :
  LayoutOk (B "GET") (bk8 T42 R42) (bs7 T42 R42 m) [T42; HFMultiEx.t408] (sts_low T42 R42).
Proof. apply (low_layout T42 R42); vm_compute; reflexivity. Qed.

(** ** The observation's interval list is that layout

    [RHccI.ig] carries the spans HCC v1 judges on; these say that those
    spans are exactly the rows of the layout table, so [layout_sound]
    applies to them. *)

Theorem after_ig_layout (v : qview) : map fst (RHccI.ig (oafter v)) = map fst sts_after.
Proof. reflexivity. Qed.

Theorem low_ig_layout (T : bytes) (R : response) (v : qview) :
  map fst (RHccI.ig (olow T v)) = map fst (sts_low T R).
Proof. reflexivity. Qed.

(** ** One construction, both witnesses

    HS571-HS575's acceptance test: the same [LayoutOk] holds of the run
    that HCC v1 judges [HCCv1.Safe] and of the run it judges
    [HCCv1.Viol]. *)

Theorem safe_witness_layout (g : request -> nat) : exists m,
  DomRange cl2 origin_idle (ak8, as7 m) (ss_after m)
  /\ LayoutOk (B "GET") ak8 (as7 m) [ok3; HFMultiEx.t408] sts_after
  /\ map fst (RHccI.ig (oafter (qvf cxh g gq))) = map fst sts_after
  /\ HCCv1.Safe (one (oafter (qvf cxh g gq)) [] true sts_after wv_after rv_after).
Proof.
  destruct (dom_range_safe g) as (m & Dr & Sf & _). exists m.
  split; [exact Dr|]. split; [exact (after_layout m)|].
  split; [exact (after_ig_layout _)|exact Sf].
Qed.

Theorem viol_witness_layout : exists m,
  DomBoth cl2 origin_idle (bk8 T42 R42, bs7 T42 R42 m) (ss_low T42 R42 m)
  /\ LayoutOk (B "GET") (bk8 T42 R42) (bs7 T42 R42 m) [T42; HFMultiEx.t408] (sts_low T42 R42)
  /\ (forall g : request -> nat,
        map fst (RHccI.ig (olow T42 (qvf cxh g gq))) = map fst (sts_low T42 R42))
  /\ (forall g : request -> nat,
        HCCv1.Viol (one (olow T42 (qvf cxh g gq)) [] true
                        (sts_low T42 R42) (wv_low T42 R42) (rv_low T42 R42))).
Proof.
  destruct dom_both_viol as (m & Db & _ & _ & Vi). exists m.
  split; [exact Db|]. split; [exact (low42_layout m)|].
  split; [intros g; exact (low_ig_layout T42 R42 _)|exact Vi].
Qed.
