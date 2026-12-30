(** * HSD-III-B P1: on HF runs, H₁-wire gives H₁-sem

    [HSDH1.sem_not_wire] showed that [H1sem] does not give [H1wire]
    ([head8k]).  The other way holds on every HF run: each response
    instance the server makes is the text of its response for the method
    the server read ([gen_text], from [HFXInst.gens_layout]), and a text
    that ends with its own header section ([HSDH1.WireHead]) has nothing
    left for a body, whatever the method and the framing fields
    ([rbody_nil], [octets_head_empty], [close_head_empty]).  So:

    - [wire_sem]: on every HF run, [H1wire] gives [H1sem].
    - [h1_is_wire]: [H1 t] is [H1wire t] on HF runs.
    - [wire_only]: so the two duties are not each needed: [H1wire] alone
      is necessary-and-sufficient wherever [H1] is.  [head8k] still shows
      that [H1sem] alone is not enough.

    This is a statement about the response the server generates
    ([ri_text], [ri_rsp]); it says nothing more about the octets sent
    than [H1wire] does (HSD-F17).

    No axiom. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec SpRun Response RRole RSer HFOctets HFReceive HFServerRead HFClientRead HFAssoc HFDuplex HFSeq HFServerConn HFClientConn HFConn HFMulti HFXRun HFXInst HFXOctets HSAlign TRLevel QARead QAKeep QABound TREnds TRBook TRSafe TRCommon TRHop TRNumber HXRead Server TRStand TREnd TRPairs TROrigin TRAcross TRFound TRStandard HSDEnds HSDWire HSDH1.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

Lemma rbody_nil p eof m st minor fs b tr x' k : RBody p eof m st minor fs [] b tr x' k -> b = [].
Proof.
  intros R. inversion R as [| | | |x0 b0 tr0 x0' f0 Tu Nb Fr Bd]; subst; try reflexivity.
  inversion Bd; subst; [destruct (chunked_nil _ _ _ _ ltac:(eassumption))|match goal with E : [] = _ ++ _ |- _ => symmetry in E; apply app_eq_nil in E as [-> _]; reflexivity end|reflexivity].
Qed.
Lemma octets_head_empty m u r k : RspOctets rstrict m u r k -> RHead rstrict u (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) [] -> rsp_body r = [].
Proof.
  intros U Wh. pose proof (proj2 (U false) []) as R. rewrite app_nil_r in R. destruct r as [ver st rs fs body tr]. cbn [rsp_version rsp_status rsp_reason rsp_fields rsp_body] in *.
  inversion R as [x maj minor st' rs' fs' x1 body' tr' x' c0 c H M Bd C]; subst.
  destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) H Wh) as [_ ->]. exact (rbody_nil _ _ _ _ _ _ _ _ _ _ Bd).
Qed.
Lemma close_head_empty m u r : ByClose rstrict m u r -> RHead rstrict u (rsp_version r) (rsp_status r) (rsp_reason r) (rsp_fields r) [] -> rsp_body r = [].
Proof.
  intros (minor & st & rs & fs & h & H & _ & _ & E & _) Wh.
  destruct (head_twice _ _ _ _ _ _ _ _ _ _ _ _ _ (rprofile_le_lenient _) (rprofile_le_lenient _) H Wh) as [_ X]. exact X.
Qed.

(** Every instance the server makes is the text of its response. *)
Lemma gen_text c d t k s g : XRun c d t (k, s) -> In g (gens t) ->
  exists m, (exists h, RspOctets rstrict m (ri_text g) (ri_rsp g) h) \/ ByClose rstrict m (ri_text g) (ri_rsp g).
Proof.
  intros R I. destruct (proj1 (HFXInst.gens_place _ _ _ _ _ R) _ I) as (ws & Nw & _). destruct (HFXInst.gens_layout _ _ _ _ _ R) as (Ts & L & E & _ & Cs).
  destruct (nth_error Ts (ri_group g)) as [us|] eqn:Nu; [|apply nth_error_None in Nu; assert (ri_group g < len (vgroups s)) by (apply nth_error_Some; congruence); lia].
  destruct (Cs _ _ _ Nw Nu) as (m & C & A & B). apply in_group in I. rewrite E in I. pose proof (glay_nth 0 0 _ _ _ _ _ L Nw Nu) as G. cbn [Nat.add] in G. rewrite G in I. apply In_nth_error in I as (n & Ng). destruct (insts_nth _ _ _ _ _ _ _ Ng) as (_ & _ & N1 & N2 & _).
  exists m. exact (cut_in _ _ _ _ _ _ C N1 N2).
Qed.

Theorem wire_sem c d t b : XRun c d t b -> H1wire t -> H1sem t.
Proof.
  intros R W g q I N M. destruct b as [k s]. pose proof (W g q I N M) as Wh. unfold WireHead in Wh.
  destruct (gen_text _ _ _ _ _ _ R I) as (m & [(h & U)|U]); [exact (octets_head_empty _ _ _ _ U Wh)|exact (close_head_empty _ _ _ U Wh)].
Qed.
Corollary h1_is_wire c d t b : XRun c d t b -> (H1 t <-> H1wire t).
Proof. intros R. split; [intros (_ & W); exact W|intros W; exact (conj (wire_sem _ _ _ _ R W) W)]. Qed.
Corollary wire_only : (forall c d t b, XRun c d t b -> H1wire t -> H1sem t) /\ (H1sem head8k /\ ~ H1wire head8k).
Proof. split; [exact wire_sem|exact sem_not_wire]. Qed.
