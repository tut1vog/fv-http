(** * HS470: the two sides meet (F208)

    HS468–HS469 took the reader's intervals from the reader's own events.
    This file proves that on a completed group they are the writer's
    instance spans: the client's [n]-th record under request [i] consumes
    exactly the octets of the server's [n]-th response in group [i].  So
    [HSProjConn.ic_of]'s construction is justified where it is used, and
    the two sides of the observation, now produced independently, agree. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Mono Sound Complete Main Catalogue Ambiguity Prefix Response RRole H1Ser RSer Server Early
  SDCorrespondence SDSyntax SDGeneric SDTrans SDGenericH1 SDAudit SDConsolidate SDCore
  HFContext HFUri HFReceive HFOctets HFWaits HFServerRead HFClientRead HFAssoc HFDuplex HFExpect HFPersist HFSeq HFServerConn HFClientConn HFConn HFMulti HFSwitch HFLimits
  H1Joint SORead SOResp
  HSDomain HSMain HSOct HSTrip HSJoint HSAnswer HSRefuse HSSpan HSParse HSProjResp HSProjRead.
From FvHttp Require RHccI.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

Set Default Goal Selector "!".

(** An interim response has no content, so its text is never one framed
    by the connection close. *)
Lemma byclose_not_interim m u r : ByClose rstrict m u r -> interim (rsp_status r) = false.
Proof.
  intros (minor & st & rs & fs & h & _ & _ & _ & Er & _ & Nb & _).
  assert (Es : rsp_status r = st) by (rewrite Er at 1; reflexivity).
  rewrite Es. unfold no_body in Nb. unfold interim.
  destruct (bytes_eqb m s_HEAD); [discriminate Nb|].
  destruct ((100 <=? st) && (st <? 200)); [discriminate Nb|reflexivity].
Qed.

(** The piece a record read is the chunk of the group's text at the same
    place, and the pieces before it are the chunks before it. *)
Lemma piece_chunks m up ws w n r p t : Piece m up ws w n r p t ->
  forall us, w = concat us -> length us = length ws ->
  (forall j r0 u0, nth_error ws j = Some r0 -> nth_error us j = Some u0 -> RspText m r0 u0) ->
  nth_error us n = Some t /\ length p = list_sum (ilens (firstn n us)).
Proof.
  induction 1 as [r w d k W|r u k0 ws w U Ni Nn|r u k0 ws w j r' p t U Ni P IH];
    intros us Ec Lu Ht.
  - destruct us as [|u0 [|u1 us]]; [discriminate Lu| |discriminate Lu].
    cbn [concat] in Ec. rewrite app_nil_r in Ec. subst w. split; [reflexivity|reflexivity].
  - destruct us as [|u0 us]; [discriminate Lu|].
    cbn [concat] in Ec.
    assert (E0 : u0 = u).
    { destruct (Ht 0 r u0 eq_refl eq_refl) as [(k1 & U1)|Bc].
      - exact (eq_sym (proj1 (rsp_text_unique _ _ _ _ _ _ _ _ _ U U1 Ec))).
      - rewrite (byclose_not_interim _ _ _ Bc) in Ni. discriminate Ni. }
    subst u0. split; [reflexivity|reflexivity].
  - destruct us as [|u0 us]; [discriminate Lu|].
    cbn [concat] in Ec.
    assert (E0 : u0 = u).
    { destruct (Ht 0 r u0 eq_refl eq_refl) as [(k1 & U1)|Bc].
      - exact (eq_sym (proj1 (rsp_text_unique _ _ _ _ _ _ _ _ _ U U1 Ec))).
      - rewrite (byclose_not_interim _ _ _ Bc) in Ni. discriminate Ni. }
    subst u0. apply app_inv_head in Ec.
    destruct (IH us Ec ltac:(cbn in Lu; lia) ltac:(intros j0 r0 u1 N1 N2; exact (Ht (S j0) r0 u1 N1 N2))) as (Nt & Lp).
    split; [exact Nt|].
    cbn [firstn ilens map]. rewrite length_app, Lp.
    replace (list_sum (length u :: ilens (firstn j us))) with (length u + list_sum (ilens (firstn j us))) by reflexivity.
    reflexivity.
Qed.

(** A chunking of a group's text: one text for each response, in order. *)
Definition GroupChunks (m : bytes) (ws : list response) (w : bytes) (us : list bytes) : Prop :=
  w = concat us /\ length us = length ws /\
  (forall j r0 u0, nth_error ws j = Some r0 -> nth_error us j = Some u0 -> RspText m r0 u0).

Lemma ilens_firstn n us : ilens (firstn n us) = firstn n (ilens us).
Proof. unfold ilens. symmetry. apply firstn_map. Qed.

Lemma firstn_vgroups s i : i <= length (s_said s) -> firstn i (vgroups s) = firstn i (s_said s).
Proof.
  intros L. unfold vgroups. rewrite firstn_app.
  replace (i - length (s_said s)) with 0 by lia. cbn [firstn]. rewrite app_nil_r. reflexivity.
Qed.

(** ** HS470: the client's intervals are the group's response intervals

    On a completed group the records the client made, with the octets it
    actually consumed for each ([ic_ev]), are exactly the spans of the
    group's text cut response by response, starting where the group
    starts and ending where it ends. *)
Theorem ic_meets_group c d l k s i a b : STRun c d l (k, s) -> Framings k s -> reads k ->
  i < c_owner k -> i < s_done s -> RespSpan k s i a b ->
  exists q ws w h us, nth_error (c_sent k) i = Some q /\ nth_error (s_said s) i = Some ws /\
    Wrote (req_method q) (offers_upgrade q) ws w false h /\ GroupChunks (req_method q) ws w us /\
    RHccI.recs_at (ic_ev l) i = H1Joint.spans_of a (ilens us) /\ a + list_sum (ilens us) = b.
Proof.
  intros T F Rk Lo Ld RS.
  pose proof (strun_steady _ _ _ _ T) as Sy. pose proof (steady_run _ _ _ Sy) as R.
  destruct (conn_ends _ _ _ _ R) as (_ & R2 & _ & _).
  pose proof (said_done _ _ R2) as Lsaid.
  pose proof (inst_attrib_rv _ _ _ _ _ T F Rk) as RV.
  destruct (RV i Lo) as (q & v0 & w & ws & h & Nq & G & Nw & Wr & B1 & B2 & Lc & Pc & Src).
  destruct Src as [(_ & ent & h' & Nx & Ns & Rp)|(Ei & _)]; [|lia].
  destruct (wrote_chunks _ _ _ _ _ _ Wr) as (us & Ecc & Lu & Ht).
  destruct RS as (v2 & w2 & tt & tt' & q3 & ent3 & ws3 & h2 & h3 & Ec2 & Eo2 & G2 & Rp2 & Nq3 & Ne3 & Nw3 & Wr2 & Rd3 & Ea2 & Eb2).
  rewrite Nq in Nq3. injection Nq3 as Eq3. subst q3.
  rewrite Ns in Nw3. injection Nw3 as Ews3. subst ws3.
  rewrite (firstn_vgroups s i ltac:(lia)) in G.
  destruct B2 as (bo & Eob).
  assert (Ev : v0 = v2).
  { apply (gtexts_unique _ _ _ _ (w ++ bo) (w2 ++ tt') G G2).
    rewrite app_assoc, <- Eob. exact Eo2. }
  subst v2.
  destruct B1 as (b1 & Eb1).
  assert (Ew : w = w2).
  { apply (wrote_unique _ _ _ _ _ _ _ _ b1 (tt ++ c_in k) Wr Wr2).
    rewrite <- app_assoc in Eb1. rewrite Ec2 in Eb1. apply app_inv_head in Eb1. exact (eq_sym Eb1). }
  subst w2.
  exists q, ws, w, h, us.
  split; [exact Nq|]. split; [exact Ns|]. split; [exact Wr|].
  split; [split; [exact Ecc|split; [exact Lu|exact Ht]]|].
  assert (La : a = length v0) by exact Ea2.
  assert (Lb : b = length v0 + length w) by exact Eb2.
  assert (Lcn : length (RHccI.recs_at (ic_ev l) i) = length us) by (rewrite ic_ev_recs, Lc, Lu; reflexivity).
  assert (Esum : list_sum (ilens us) = length w).
  { rewrite Ecc. unfold ilens. clear. induction us as [|u us IH]; [reflexivity|].
    cbn [concat map]. rewrite length_app, <- IH.
    replace (list_sum (length u :: map (@length byte) us)) with (length u + list_sum (map (@length byte) us)) by reflexivity.
    reflexivity. }
  split; [|lia].
  apply nth_error_ext. intros n.
  destruct (lt_dec n (length us)) as [Ln|Ln].
  - assert (Nu : exists u, nth_error us n = Some u) by (destruct (nth_error us n) as [u|] eqn:E; [eauto|apply nth_error_None in E; lia]).
    destruct Nu as (u & Nu).
    assert (Nc : exists sp, nth_error (RHccI.recs_at (ic_ev l) i) n = Some sp)
      by (destruct (nth_error (RHccI.recs_at (ic_ev l) i) n) as [sp|] eqn:E; [eauto|apply nth_error_None in E; lia]).
    destruct Nc as (sp & Nc). rewrite Nc.
    rewrite ic_ev_recs in Nc. destruct sp as (an, en).
    destruct (Pc _ _ _ Nc) as (r & p & t & P & Ea & Ee).
    destruct (piece_chunks _ _ _ _ _ _ _ _ P us Ecc ltac:(rewrite Lu; reflexivity) Ht) as (Nt & Lp).
    rewrite Nu in Nt. injection Nt as Et. subst u.
    assert (Nl : nth_error (ilens us) n = Some (length t)) by (unfold ilens; rewrite (map_nth_error _ _ _ Nu); reflexivity).
    rewrite (spans_of_nth _ _ _ _ Nl).
    rewrite Ea, Ee, La, Lp, ilens_firstn. reflexivity.
  - assert (E1 : nth_error (RHccI.recs_at (ic_ev l) i) n = None) by (apply nth_error_None; lia).
    assert (E2 : nth_error (H1Joint.spans_of a (ilens us)) n = None)
      by (apply nth_error_None; rewrite length_spans_of; unfold ilens; rewrite length_map; lia).
    rewrite E1, E2. reflexivity.
Qed.
