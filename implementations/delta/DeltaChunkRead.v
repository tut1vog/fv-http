(** * IV1059, first part (file DeltaChunkRead): a chunked request, as HAProxy
      has read its header section

    [DeltaAnyRead.read_any] and [good_any] are about requests without chunked
    coding.  Here is the same for one with it: [chunk_dom] says which.  The
    client may have written any octets.

    - [chunk_good]: each line that is left has a token for a name and a value
      of the grammar, and the method is a token: the reader refuses the rest;
    - [chunk_sound]: with [Fit] (the target and the Host value are of the
      RFC's grammar, which HAProxy does not check; as in IV-XIV-B), this is
      all that [DeltaChunkHead] asks of the record.

    So what HAProxy writes to nginx for it is one request as soon as its last
    octet is written, and none before.  No axiom. *)
From Stdlib Require Import List Bool Arith Lia NArith ZArith Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Deviation H1Ser HSExec HFOctets FwdSer HapReqLine HapHeaders HapReq HapFull HapFwd ReqFwd ReqFwdSp HSSend.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapIncObs HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import HeadSpec HapNext HapHtx HapEmit HapBack.
From IVHF Require Import HapHF HapCap.
From IVLife Require Import ConnSafe HapLife HapReuse LifeHS HapMany HapForward HapSafe HapOrigin HapBackConn HapOutput HapClose HapPtr RespEvents HapInterim HapPartial HapFeed HapFeedOut HapFeedSrc HapNums.
From FvHttp Require HapReq HFNegotiate.
From IVDelta Require Import DeltaAnyRead.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** HTTP/1.1, chunked, no change of protocol, not CONNECT. *)
Definition chunk_dom (r : hrec) : bool :=
  hflag F_VER_11 (hr_flags r) && hflag F_CHNK (hr_flags r) && negb (hflag F_CONN_UPG (hr_flags r) && hflag F_UPG_HDR (hr_flags r)) &&
  negb (is_connect (find_meth (hl_m (hr_line r)))) && plain_target (hl_u (hr_line r)).
(** It is none of those of before. *)
Lemma chunk_not_before r : chunk_dom r = true -> head_dom r = false.
Proof. unfold chunk_dom, head_dom. rewrite !andb_true_iff. intros ((((A & B) & _) & _) & _). rewrite A, B. reflexivity. Qed.

Section ANY.
Variables (K : Type) (C : istages K).
Hypotheses (HR : HeadReads (whole0 K C)) (HM : HeadMarks (whole0 K C)).
Variable cap : nat.
Hypothesis Hcap : (Z.of_nat cap <= 2147483647)%Z.
Local Abbreviation Behind := (Behind K C cap).
Section ONE.
Variables (w : dst K) (l : hline).
Hypotheses (Bh : Behind w) (N : forall k, d_st K w <> MHdr k) (El : d_line K w = Some l) (Dm : chunk_dom (rec_now K w l) = true).
Theorem chunk_good : forallb xfield_ok (d_hdrs K w) = true /\ matchb method_r (hl_m l) = true /\ hl_m l <> s_CONNECT.
Proof.
  destruct Bh as [(k & Q)|(_ & [H1 _])]; [destruct (N _ Q)|]. destruct H1 as (c & y & st & len & l' & Lc & H & El' & _). rewrite El in El'. injection El' as <-.
  unfold chunk_dom in Dm. cbn [rec_now hr_flags hr_line] in Dm. rewrite !andb_true_iff, !negb_true_iff in Dm. destruct Dm as (((_ & _) & D5) & D6).
  assert (Bc : (Z.of_nat (length c) <= 2147483647)%Z) by lia. assert (Nc : hl_m l <> m_connect) by (intros E; rewrite E in D5; discriminate D5).
  destruct (proj2 (HR _ _ _ _ _ _ _ H Bc) Nc) as (x1 & s & fs & addh & E1 & E2 & E3 & E4 & _). 
  assert (Z : addh = []). { destruct (hl_u l) as [|b u]; [discriminate E3|]. unfold uri_check in E3. unfold plain_target in D6. apply orb_true_iff in D6 as [D6|D6]; [assert (byte_eqb b Byte.x2a = false) as X by (apply byte_eqb_eq in D6; rewrite D6; reflexivity); rewrite X, D6 in E3; destruct (is_connect _); congruence|]. rewrite D6 in E3. destruct (find_meth _); try discriminate E3; destruct (is_nil u); congruence. }
  subst addh. rewrite app_nil_r in E4. destruct (hap_fields_back false _ _ _ _ _ _ _ E2) as (fs0 & out & HX & Hi & Eo). cbn [rev app] in Eo. subst out. rewrite E4.
  split; [exact (index_all_flr _ _ _ _ Hi (xfields_lines _ _ _ _ HX))|]. split; [exact (method_any _ _ _ E1)|exact Nc].
Qed.
Theorem chunk_sound d : Fit K w -> Sound (HRec l (d_hdrs K w) (d_flags K w) (d_body K w) d).
Proof. intros F. destruct chunk_good as (_ & M & _). destruct (F l El) as (F1 & F2 & F3). split; assumption. Qed.
End ONE.
End ANY.
