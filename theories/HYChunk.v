(** HTTP/1.1, one POST, one 100 then a streamed final 200.
    The ordinal is in the response group, the source is independent. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole H1Ser HFContext HFUri
 HFOctets HFDecode HFGiven HFSend HFDuplexEx HFFlowEx HFExpectEx HFXRun HFXInst
 HSSend HFYUpload.
Import ListNotations String.StringSyntax.
Definition meth := B "POST".
Definition header := lines ok_chunked.
Definition fs := snd ok_head.
Definition reply d tr := mkResponse (1,1) 200 (B "OK") fs d tr.
Definition info := mkRinst 0 0 r100 t100 0.
Definition final w d tr := mkRinst 0 1 (reply d tr) w (length t100).
Inductive action := Interim | Generate (source : nat) | Write (key : nat * nat) (w : bytes)
 | Finish | Abort | Receive (b : bytes) | Accept (owner : nat).
Inductive stage := Sending | Ending (tr : list field) | Ended (tr : list field) | Cut.
Definition chunk w d := RspSent meth ok_head w d.
Definition valid w d st := match st with
 | Sending | Cut => chunk w d
 | Ending tr | Ended tr => exists c, RspOctets rstrict meth w (reply d tr) c end.
Definition label := (0,1).
Definition before j := [Interim;Write (0,0) t100;Generate j;Write label header].
Inductive path j : list action -> bytes -> bytes -> stage -> bytes -> option nat -> Prop :=
| Start : path j (before j) header [] Sending [] None
| Add t w d b x y : path j t w d Sending b None -> Chunks x y ->
    path j (t ++ [Write label x]) (w ++ x) (d ++ y) Sending b None
| Last t w d b x tr : path j t w d Sending b None -> Ends KChunks fs d x tr ->
    path j (t ++ [Write label x]) (w ++ x) d (Ending tr) b None
| Done t w d b tr a : path j t w d (Ending tr) b a ->
    path j (t ++ [Finish]) w d (Ended tr) b a
| Stop t w d b : path j t w d Sending b None -> path j (t ++ [Abort]) w d Cut b None
| Arrive t w d s b x : path j t w d s b None -> Starts (b ++ x) w ->
    path j (t ++ [Receive x]) w d s (b ++ x) None
| Use t w d s b i r c : path j t w d s b None -> Resp rstrict false meth b r [] c ->
    path j (t ++ [Accept i]) w d s b (Some i).

Lemma start : chunk header [].
Proof. exact (proj2 (stream_response q_e [] [] ltac:(cbn;lia) eq_refl eq_refl CK_none)). Qed.
Definition writes t := flat_map (fun e => match e with Write _ x => x | _ => [] end) t.
Theorem facts j t w d s b a : path j t w d s b a ->
  valid w d s /\ Starts b w /\ writes t = t100 ++ w /\
  nth_error t 2 = Some (Generate j).
Proof.
  induction 1.
  { split; [exact start|]. split; [exists header;reflexivity|]. split;reflexivity. }
  all: destruct IHpath as (V & P & W & N).
  all: assert (K : 2 < length t) by (apply nth_error_Some;congruence).
  all: split; [|split; [|split; [unfold writes in *;rewrite flat_map_app,W;cbn [flat_map];rewrite ?app_nil_r,?app_assoc;reflexivity|now rewrite nth_error_app1 by lia]]].
  all: try exact V; try assumption.
  - exact (rsp_sent_more meth 1 200 (B "OK") fs w d x y V (PU_chunks _ _ _ H0) ltac:(discriminate)).
  - destruct P as [z ->]. exists (z ++ x). now rewrite app_assoc.
  - destruct (rsp_sent_ends meth 1 200 (B "OK") fs w d x tr V H0) as [[_ E]|[E _]]; [exact E|discriminate].
  - destruct P as [z ->]. exists (z ++ x). now rewrite app_assoc.
Qed.

Definition known b := exists r c, Resp rstrict false meth b r [] c.
Theorem sealed j t w d s b a : path j t w d s b a -> known b ->
  b = w /\ exists tr, s = Ending tr \/ s = Ended tr.
Proof.
  intros P (r & c & R). destruct (facts _ _ _ _ _ _ _ P) as (V & [z E] & _).
  destruct s as [|tr|tr|].
  all: try (exfalso; apply (rsp_sent_stopped meth 1 200 (B "OK") fs w d b z false r [] c V
    (or_introl eq_refl) E); exact (Resp_mono _ _ (rprofile_le_lenient _) _ _ _ _ _ _ R)).
  all: destruct V as (k & W); apply rsp_octets in R as (u & A & B); rewrite app_nil_r in A; subst;
    pose proof (rsp_not_early _ _ _ _ _ _ _ _ _ B W) as ->; rewrite app_nil_r; split; eauto.
Qed.
Theorem actual_read j t w d s b i : path j t w d s b (Some i) -> known b.
Proof.
  intros P. remember (Some i) as a. induction P; try discriminate; eauto.
  unfold known. eauto.
Qed.
Theorem irrevocable b : known b ->
  (exists r c, RspOctets rstrict meth b r c) /\
  forall p r c u, RspOctets p meth (b ++ u) r c -> u = [].
Proof.
  intros (r & c & R). apply rsp_octets in R as (u & E & W). rewrite app_nil_r in E. subst.
  split; [eauto|]. intros p r0 c0 z Z. exact (rsp_not_early _ _ _ _ _ _ _ _ _ W Z).
Qed.

Definition first := before 0 ++ [Write label (raw piece)].
Definition middle := header ++ raw piece.
Definition trailers := [(B "x-check",B "1")].
Definition seal tr := xchunks [] [x30] [] tr.
Definition text tr := middle ++ seal tr.
Definition whole tr := first ++ [Write label (seal tr)].
Definition got tr := whole tr ++ [Receive (text tr)].
Lemma first_path : path 0 first middle (data piece) Sending [] None.
Proof. exact (Add _ _ _ _ _ _ _ (Start 0) (proj1 two_ways)). Qed.
Lemma final_path tr : forallb xfield_ok tr = true ->
  path 0 (whole tr) (text tr) (data piece) (Ending (map trimf tr)) [] None.
Proof.
  intros H. apply (Last _ first _ _ _ _ _ first_path).
  constructor. intros y. exact (xchunks_roundtrip [] [x30] [] tr y eq_refl eq_refl eq_refl H).
Qed.
Lemma boundary tr : forallb xfield_ok tr = true ->
  known (text tr) /\ path 0 (got tr) (text tr) (data piece) (Ending (map trimf tr)) (text tr) None.
Proof.
  intros H. pose proof (final_path _ H) as P.
  destruct (facts _ _ _ _ _ _ _ P) as ([c V] & _). split.
  - destruct (V false) as [_ W]. specialize (W []). rewrite app_nil_r in W. unfold known;eauto.
  - apply (Arrive _ _ _ _ _ _ (text tr) P). exists []. cbn [app]. now rewrite app_nil_r.
Qed.
Theorem alternatives :
  RspOctets rstrict meth t100 r100 CKeep /\
  path 0 (first ++ [Abort]) middle (data piece) Cut [] None /\ ~known middle /\
  (exists t, path 0 t (text trailers) (data piece) (Ended trailers) [] None) /\
  known (text trailers) /\
  (forall i, path 0 ((got trailers ++ [Accept i]) ++ [Finish]) (text trailers)
    (data piece) (Ended trailers) (text trailers) (Some i)) /\
  known (text []) /\ length (text []) <> length (text trailers).
Proof.
  destruct (boundary trailers eq_refl) as (K & P).
  split; [exact u100|]. split; [exact (Stop _ _ _ _ _ first_path)|]. split.
  - intros H. assert (A : path 0 (first ++ [Receive middle]) middle (data piece) Sending middle None).
    { apply (Arrive _ _ _ _ _ _ middle first_path). exists []. now rewrite app_nil_r. }
    destruct (sealed _ _ _ _ _ _ _ A H) as (_ & tr & [E|E]);discriminate.
  - split; [eexists;exact (Done _ _ _ _ _ _ _ (final_path trailers eq_refl))|].
    split; [exact K|]. split.
    + intros i. destruct K as (r & c & R). exact (Done _ _ _ _ _ _ _ (Use _ _ _ _ _ _ i _ _ P R)).
    + split; [exact (proj1 (boundary [] eq_refl))|discriminate].
Qed.
