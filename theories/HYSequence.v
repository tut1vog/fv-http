From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Spec Response RRole H1Ser HFOctets HFGiven HFServerRead
 HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFServerConn HFClientConn HFConn
 HFMultiEx HFExpectEx HFXRun HFXInst HFXOctets HFXPairEx QARead QAKeep QARecv HXWrite HXReply
 HXPledge HXFinal HXOrder HXOrderEx HXGrow HFYUpload HYChunk.
Import ListNotations.
From FvHttp Require Import Mono HFXOctetsEx HFExpectConnEx HFYConsume HYArchive HYOrder.
From FvHttp Require Import HYComplete.
(** One group per submitted request. The precondition for the old
    projection is checked on the serialization, never on its credits. *)
Record turn := Turn { input : saved; history : list HYChunk.action; reader : nat;
  content : bytes; suffix : list field; generated : bytes; accepted : bytes }.
Definition body_log (z : saved) := removelast (snd z).
Definition request_of z := materialize (fst z) (body_log z)
  (match last (snd z) Cancel with HFYUpload.Finish _ tr => tr | _ => [] end).
Definition number t := ordinal (fst (input t)).
Definition output t := HYChunk.writes (history t).
Definition well t :=
  HYChunk.path (number t) (history t) (generated t) (content t)
     (Ended (suffix t)) (accepted t) (Some (reader t)).
Definition instance b t := mkRinst (number t) 1 (reply (content t) (suffix t))
  (accepted t) (b + length t100).
Definition encode a b t :=
  let i := number t in let q := request_of (input t) in let u := packet (input t) in
  let f := instance b t in let k := ri_at f in
  [XcStart i q u a; XcWrite u; XsArrive u; XsTake i (Took q) a (a + length u) Reading false;
   XsAnswer i [mkRinst i 0 r100 t100 b;f] false;
   XsWrite t100; XsWrite (accepted t); XcArrive (output t);
   XcRead i r100 b k false MSend;
   XcRead (reader t) (ri_rsp f) k (k + length (ri_text f)) true MSend].
Fixpoint serialize a b ts := match ts with
 | [] => [] | t :: rest => encode a b t ++
   serialize (a + length (packet (input t))) (b + length (output t)) rest end.
Definition up ts := flat_map packet (map input ts).
Definition down ts := flat_map output ts.
Lemma reconstruct z : closed_packet z ->
  exists k, ReqOctets Spec.strict (packet z) (request_of z) k.
Proof.
  destruct z as [s l]. intros (r & w & tr & E & U). cbn in *. subst l.
  unfold request_of,body_log;cbn [fst snd]. now rewrite removelast_last,last_last.
Qed.
Lemma emitted t : well t -> output t = t100 ++ accepted t.
Proof. intros P. rewrite (proj1 (sealed _ _ _ _ _ _ _ P (actual_read _ _ _ _ _ _ _ P))). exact (proj1 (proj2 (proj2 (facts _ _ _ _ _ _ _ P)))). Qed.
Lemma octets ts a b : Forall well ts ->
  outs ToServer (serialize a b ts) = up ts /\ outs ToClient (serialize a b ts) = down ts.
Proof.
  intros P. revert a b. induction P;intros a b;[split;reflexivity|].
  cbn [serialize]. unfold outs. rewrite !flat_map_app.
  specialize (IHP (a + length (packet (input x))) (b + length (output x))).
  unfold outs in IHP. rewrite (proj1 IHP),(proj2 IHP).
  split;cbn [encode flat_map put app map up down];unfold up,down;cbn [flat_map map];
    rewrite ?app_nil_r,?app_assoc,?(emitted x H);reflexivity.
Qed.
Lemma locate p t q a b :
  exists r, serialize a b (p ++ t :: q) = serialize a b p ++
    encode (a + length (up p)) (b + length (down p)) t ++ r.
Proof.
  revert a b. induction p as [|x p IH];intros a b.
  - cbn. rewrite !Nat.add_0_r. eexists;reflexivity.
  - cbn [app serialize]. destruct (IH (a + length (packet (input x))) (b + length (output x))) as [r R].
    exists r. rewrite R,<-app_assoc. unfold up,down;cbn [flat_map map].
    now rewrite !length_app,!Nat.add_assoc.
Qed.

Theorem rebuild_all c xs n ts state :
  HFYConsume.path c xs n Free [] [] [] [] -> layout c xs n Free (map input ts) ->
  Forall well ts -> XRun cl2 origin2 (serialize 0 0 ts) state ->
  exists h x, ORun hstd (ghf cl2 origin2) in_order cl2 origin2 (sourced h) x /\
    HXOrder.wire (sourced h) = serialize 0 0 ts /\
    outs ToServer (serialize 0 0 ts) = flat_map incoming xs /\
    outs ToClient (serialize 0 0 ts) = down ts /\
    IRun hstd (ghf cl2 origin2) cl2 origin2 (map IEv h) (mkIst (o_two x) Idle) /\
    forall p t q, ts = p ++ t :: q ->
      let f := instance (length (down p)) t in
      number t = length p /\ Made_for (sourced h) f (number t) /\
      Credited (sourced h) f (reader t) /\
      In (XsTake (number t) (Took (request_of (input t))) (length (up p))
          (length (up p) + length (packet (input t))) Reading false) (HXOrder.wire (sourced h)) /\
      exists k, ReqOctets Spec.strict (packet (input t)) (request_of (input t)) k.
Proof.
  intros P (_ & _ & N & V & _ & U & _) F R.
  destruct (balance _ _ _ _ _ _ _ _ P) as (A & B & _).
  destruct (hf_hrun hstd _ _ _ _ R) as (h & H & E).
  destruct (std_order _ _ _ _ _ _ H) as (x & X & Y).
  assert (W : HXOrder.wire (sourced h) = serialize 0 0 ts) by (unfold HXOrder.wire;now rewrite plain_sourced).
  exists h,x. split; [exact X|]. split; [exact W|].
  destruct (octets _ 0 0 F) as [L D]. split; [rewrite L,A,B,U;cbn [charged];now rewrite !app_nil_r|].
  split;[exact D|]. split;[rewrite Y;now apply grow_embed|].
  intros p t q J f. destruct (locate p t q 0 0) as [r K]. cbn [Nat.add] in K.
  assert (Z : nth_error (map input ts) (length p) = Some (input t)).
  { rewrite J,map_app,nth_error_app2,length_map by now rewrite length_map. now rewrite Nat.sub_diag. }
  split;[exact (proj2 (N _ _ Z))|].
  split.
  - assert (I : In f (gens (HXOrder.wire (sourced h)))).
    { rewrite W,J,K. unfold gens. rewrite !flat_map_app. apply in_or_app. right.
      apply in_or_app. left. right. now left. }
    destruct (made_some _ _ _ _ _ _ _ _ X I) as [j M].
    rewrite (in_order_turn _ _ _ _ _ _ _ _ X M) in M. exact M.
  - split.
    + exists (ri_rsp f),true,MSend. rewrite W,J,K. apply in_or_app. right.
      apply in_or_app. left. do 9 right. now left.
    + split.
      * rewrite W,J,K. apply in_or_app. right. apply in_or_app. left. do 3 right. now left.
      * apply reconstruct. apply (proj1 (Forall_forall _ _) V). eapply nth_error_In;eassumption.
Qed.

Definition sample := Turn slot0 ((got trailers ++ [Accept 0]) ++ [HYChunk.Finish])
  0 (data piece) trailers out out.
Theorem reachable : HFYConsume.path 0 receive 1 Free [] [] [] [] /\
  layout 0 receive 1 Free (map input [sample]) /\ Forall well [sample] /\
  XRun cl2 origin2 (serialize 0 0 [sample]) (replay (serialize 0 0 [sample])).
Proof.
  split;[exact consumed|]. split;[exact logged|]. split;[constructor;[|constructor]|exact compact].
  destruct HYChunk.alternatives as (_ & _ & _ & _ & _ & A & _). exact (A 0).
Qed.

(** Wide generating histories, before selecting the G4 in-order image. *)
Definition generating t j := HYChunk.path j (history t) (generated t) (content t)
     (Ended (suffix t)) (accepted t) (Some (reader t)).
Definition generated_by t :=
  match nth_error (history t) 2 with Some (Generate j) => Some j | _ => None end.
Theorem observed t j : generating t j ->
  generated_by t = Some j /\ accepted t = generated t /\
  output t = t100 ++ accepted t /\
  (forall tail, nth_error (history t ++ tail) 2 = Some (Generate j)).
Proof.
  intros P. destruct (facts _ _ _ _ _ _ _ P) as (_ & _ & W & N).
  pose proof (proj1 (sealed _ _ _ _ _ _ _ P (actual_read _ _ _ _ _ _ _ P))) as E.
  unfold generated_by,output. rewrite N,E. repeat split;auto.
  intros tail. rewrite nth_error_app1;[exact N|apply nth_error_Some;congruence].
Qed.
Theorem old_scope t j : generating t j -> (well t <-> generated_by t = Some (number t)).
Proof.
  intros H. split;[intros P;exact (proj1 (observed _ _ P))|].
  rewrite (proj1 (observed _ _ H)). intros E;injection E as ->;exact H.
Qed.
Definition wrong : turn := Turn slot0
  (((HYChunk.before 1 ++ [Write label (raw piece);Write label (seal trailers)]) ++
     [Receive out;Accept 0]) ++ [HYChunk.Finish]) 0 (data piece) trailers out out.
Theorem outside : generating wrong 1 /\ ~well wrong /\ output wrong = output sample.
Proof.
  assert (P : generating wrong 1).
  { apply (Done _ (removelast (history wrong)) _ _ _ trailers).
    apply (HYChunk.Use _ (firstn 7 (history wrong)) _ _ _ _ _ ans CKeep).
    - apply (HYChunk.Arrive _ (firstn 6 (history wrong)) _ _ _ [] out).
      + apply (HYChunk.Last _ (firstn 5 (history wrong)) middle _ _ (seal trailers)).
        * apply (Add _ (HYChunk.before 1) header [] [] (raw piece) (data piece));[constructor|].
          exact (proj1 HFFlowEx.two_ways).
        * constructor. intros y. exact (HSSend.xchunks_roundtrip [] [x30] [] trailers y eq_refl eq_refl eq_refl eq_refl).
      + exists [];reflexivity.
    - pose proof (proj2 (valid_text false) []) as A. rewrite app_nil_r in A. exact A. }
  split;[exact P|]. split; [rewrite (old_scope _ _ P);discriminate|reflexivity].
Qed.
