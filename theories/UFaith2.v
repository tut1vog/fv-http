(** * SD-II-V: the faithfulness recheck of PH-02, PH-21, PH-25, PH-26, PH-28

    Each item answers three questions: is the observation behind its Viol
    faithful; does it stay a violation without record errors; does it give
    an error stated without HCC-X's conflict clauses.

    - PH-02, PH-21.  [UMech.m02] and [UMech.m21] place each record by the
      length of its re-serialized request ([XTwoHF.placedq]), not by the
      octets: for PH-02 the write is [0, 100) and the reads [0, 49),
      [49, 76), while the front end forwarded 114 octets and the back end,
      which drops the transfer-encoding line before it parses, took
      [0, 79) and [79, 107) of them ([x02_cut]: each remainder is the
      original suffix).  PH-21 likewise: 78 octets, reads [0, 50) and
      [50, 78) ([x21_cut]).  PH-02's back end then refuses the last 7
      octets ([SReject 400]); the read list is marked incomplete, since
      v0.1 has no entry for a refused message (V-14).  On the real
      intervals ([f02], [f21]) the second read still starts inside the one
      written message: HViol, and [UErr3.EFrame] against the writer's real
      division.  [f21_two]: the two hops are a violation with no Dangling.
    - PH-28.  The write record's view is the strict reparse of the proxy's
      octets, not the request the proxy meant; with it the hop has no
      conflict and the violation is the conversion clause
      ([f28_reparse], on the real 65 octets).  With the convention of F264
      (the generated instance has the view of the request meant, field
      name [x-host: evil]), the hop itself is a Changed violation with
      [UErr.EAlter] ([f28]).  Both conventions give Viol.
    - PH-25, PH-26.  The server record is External: its target comes from
      the selection rule (supplied), the other components from HF's client
      record.  Against the truth that stream 1 carries the client's one
      request ([sgt]) the record is faithful; the violation is Changed
      alone and gives [UErr.EAlter], with two determined, different target
      identities ([f25], [f26]).

    Supplied premises, stated: PH-02, the front end forwards the octets
    unchanged (F250) and the back end's reading drops the
    transfer-encoding line ([UMech.b_cl]); PH-21, the back end's reading
    drops the content-length line ([UMech.b_nocl]); PH-28, the view of the
    generated instance (either convention); PH-25, PH-26, the server's
    target rule. *)
From Stdlib Require Import List Arith Bool Lia.
From FvHttp Require HFUri RCore5.
From FvHttp Require Import Bytes Spec Exec Stream Downgrade H2Msg H2Trans XOneView XOneH1B XOneH1Ex XOne XOneDec XTwo XTwoHF SLHist UErr UErr3 UMech.
From FvHttp Require XOneH2 H1Joint SMCore UFaith UHist1F.
From Stdlib Require String.
Import String.StringSyntax.
Import ListNotations.
Local Notation s2b := HFUri.B.

(** ** PH-02 *)
Lemma x02_cut : drop_te x02 = drop_te (firstn 79 x02) ++ skipn 79 x02 /\
  spec strict (drop_te x02) = OAccept (nth 0 rd02 dreq) (skipn 79 x02) false /\
  spec strict (skipn 79 x02) = OAccept (nth 1 rd02 dreq) (skipn 107 x02) false /\
  stream strict (skipn 107 x02) = ([], SReject 400) /\
  spec b_te x02 = OAccept (nth 0 wr02 dreq) [] true /\ length x02 = 114.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition f02 : hobs :=
  HObs (BDir [((0, 114), Some 0, reqv (nth 0 wr02 dreq))]
             [((0, 79), Some 0, reqv (nth 0 rd02 dreq)); ((79, 107), Some 1, reqv (nth 1 rd02 dreq))] None true false)
       (BDir [] [] None true true) [] [(0, Ended)] [] [(0, Ended); (1, Ended)] [] External External false.

Theorem f02_viol : HWF f02 /\ HViol f02 /\ FaithfulFrame (hq f02) [(0, 114)] /\ EFrame (hq f02) [(0, 114)].
Proof.
  assert (W : HWF f02) by (split; [apply wfb_ok; vm_compute; reflexivity|split; excl]).
  assert (S : StartInside [(0, 114)] (map bsp (br (hq f02)))).
  { exists 1, 0. vm_compute. repeat split; lia. }
  split; [exact W|split; [|split]].
  - apply (UHist1F.starts_inside_x _ W). split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|].
    left. eexists. split; [vm_compute; right; left; reflexivity|vm_compute; lia].
  - intros _ g [<-|[]]. left. reflexivity.
  - apply startinside_err; [intros i j I L; cbn in L; lia|intros i L; cbn in L; destruct i as [|[]]; cbn; lia|exact S].
Qed.

(** ** PH-21 *)
Definition x21 : bytes := Eval vm_compute in serialize t_base q21.
Lemma x21_cut : drop_cl x21 = drop_cl (firstn 50 x21) ++ skipn 50 x21 /\
  spec strict (drop_cl x21) = OAccept (nth 0 rd21 dreq) (skipn 50 x21) false /\
  spec strict (skipn 50 x21) = OAccept (nth 1 rd21 dreq) [] false /\
  spec strict x21 = OAccept (nth 0 wr21 dreq) [] false /\ length x21 = 78.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition f21 : hobs :=
  HObs (BDir [((0, 78), Some 0, reqv (nth 0 wr21 dreq))]
             [((0, 50), Some 0, reqv (nth 0 rd21 dreq)); ((50, 78), Some 1, reqv (nth 1 rd21 dreq))] None true true)
       (BDir [] [] None true true) [] [(0, Ended)] [] [(0, Ended); (1, Ended)] [] External External false.

Theorem f21_viol : HWF f21 /\ HViol f21 /\ FaithfulFrame (hq f21) [(0, 78)] /\ EFrame (hq f21) [(0, 78)].
Proof.
  assert (W : HWF f21) by (split; [apply wfb_ok; vm_compute; reflexivity|split; excl]).
  assert (S : StartInside [(0, 78)] (map bsp (br (hq f21)))).
  { exists 1, 0. vm_compute. repeat split; lia. }
  split; [exact W|split; [|split]].
  - apply (UHist1F.starts_inside_x _ W). split; [reflexivity|]. eexists. split; [vm_compute; left; reflexivity|].
    left. eexists. split; [vm_compute; right; left; reflexivity|vm_compute; lia].
  - intros _ g [<-|[]]. left. reflexivity.
  - apply startinside_err; [intros i j I L; cbn in L; lia|intros i L; cbn in L; destruct i as [|[]]; cbn; lia|exact S].
Qed.

Definition f21two : two (@obs view1) hobs := Two (ahop 1 va21) f21 [(1, 0)] true [] [] true [] [].
Theorem f21_two : TViol J21 f21two /\ ~ Dangling J21 f21two.
Proof.
  destruct f21_viol as (_ & (_ & C) & _). split.
  - split; [twf|left; right; exact C].
  - intros (kA & kB & [E|[]] & [(_ & N)|(_ & N)]); injection E as <- <-; apply N; cbn; auto.
Qed.

(** ** PH-28 *)
Definition x28 : bytes := Eval vm_compute in serialize t_base (mk (s2b "GET") (s2b "/") fs28).
Lemma x28_exact : spec strict x28 = OAccept (nth 0 wr28 dreq) [] false /\ length x28 = 65.
Proof. split; vm_compute; reflexivity. Qed.

Definition req28 : request :=
  mkRequest (s2b "GET") (s2b "/") (1, 1) [(s2b "host", s2b "a"); (s2b "x-host: evil", s2b "443"); (s2b "content-length", s2b "0")] [] [].
Lemma m28_intent : ~ hok (reqv req28) (reqv (nth 0 wr28 dreq)).
Proof. intros (_ & _ & _ & F & _). specialize (F _ _ eq_refl eq_refl (s2b "x-host")). vm_compute in F. discriminate F. Qed.

Theorem f28 : HWF (UFaith.fhop 65 req28 (nth 0 wr28 dreq)) /\ Faithful (rqs (xone (UFaith.fhop 65 req28 (nth 0 wr28 dreq)))) (UFaith.fgt req28) /\
  HViol (UFaith.fhop 65 req28 (nth 0 wr28 dreq)) /\ EAlter (rqs (xone (UFaith.fhop 65 req28 (nth 0 wr28 dreq)))) (UFaith.fgt req28).
Proof.
  assert (W : HWF (UFaith.fhop 65 req28 (nth 0 wr28 dreq))) by hwf.
  pose proof (UFaith.fhop_changed 65 _ _ m28_intent) as C. split; [exact W|split; [apply UFaith.fhop_faithful|split]].
  - apply req_viol; [exact W|right; left; exact C].
  - exact (changed_err hok hok_refl _ _ (UFaith.fhop_faithful _ _ _) C).
Qed.

Theorem f28_reparse : TViol J21 (UFaith.ftwo va28 65 (nth 0 wr28 dreq) (nth 0 wr28 dreq)) /\
  ~ HViol (UFaith.fhop 65 (nth 0 wr28 dreq) (nth 0 wr28 dreq)) /\ ConvQ J21 (UFaith.ftwo va28 65 (nth 0 wr28 dreq) (nth 0 wr28 dreq)).
Proof.
  assert (W : TWF J21 (UFaith.ftwo va28 65 (nth 0 wr28 dreq) (nth 0 wr28 dreq))) by twf.
  assert (Q : ConvQ J21 (UFaith.ftwo va28 65 (nth 0 wr28 dreq) (nth 0 wr28 dreq))).
  { exists 1, 0. eexists. eexists.
    split; [left; reflexivity|split; [left; reflexivity|split; [reflexivity|split; [vm_compute; left; reflexivity|split; [reflexivity|]]]]].
    split; intros (a & b & A & B & F); injection A as <-; vm_compute in B; injection B as <-;
      destruct F as (_ & _ & _ & F & _); specialize (F _ _ eq_refl eq_refl (s2b "x-host: evil") eq_refl); vm_compute in F; discriminate F. }
  assert (N : ~ HConflict (UFaith.fhop 65 (nth 0 wr28 dreq) (nth 0 wr28 dreq))) by hnoconf.
  split; [split; [exact W|right; left; exact Q]|split; [intros (_ & C); exact (N C)|exact Q]].
Qed.

(** ** PH-25, PH-26 *)
Definition y0 (os : list HFH2AuditSession.observation) : @wrec view1 :=
  nth 0 (XOneH2.creq os [1]) (Wr (0, 0) None (V1 QReq None None None None None)).
Definition sgt (os : list HFH2AuditSession.observation) : @gt view1 :=
  GT (XOneH2.creq os [1]) (fun p => if Nat.eqb p 0 then Some (wi (y0 os)) else None).

Lemma faithful25 : Faithful (rqs (o_rule last_wins UHist2.get_pp UHist2.pp)) (sgt UHist2.pp).
Proof.
  split; [intros y Y; exact Y|split; [intros _ y Y; exact Y|split]].
  - intros x i X S. vm_compute in X. destruct X as [<-|[]]. vm_compute in S. injection S as <-. vm_compute. reflexivity.
  - vm_compute. repeat constructor; intros [].
Qed.
Lemma faithful26 : Faithful (rqs (o_rule host_wins get26 os26)) (sgt os26).
Proof.
  split; [intros y Y; exact Y|split; [intros _ y Y; exact Y|split]].
  - intros x i X S. vm_compute in X. destruct X as [<-|[]]. vm_compute in S. injection S as <-. vm_compute. reflexivity.
  - vm_compute. repeat constructor; intros [].
Qed.

Lemma changed25 : Changed vok1 (rqs (o_rule last_wins UHist2.get_pp UHist2.pp)).
Proof.
  set (y := y0 UHist2.pp).
  exists (retarget (last_wins UHist2.get_pp) (Rd 0 (wk y) (Some (wi y)) (wv y))), y.
  split; [vm_compute; auto|split; [vm_compute; auto|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]].
  intros (_ & _ & T & _). vm_compute in T. specialize (T _ _ eq_refl eq_refl _ _ eq_refl eq_refl). discriminate T.
Qed.
Lemma changed26 : Changed vok1 (rqs (o_rule host_wins get26 os26)).
Proof.
  set (y := y0 os26).
  exists (retarget (host_wins get26) (Rd 0 (wk y) (Some (wi y)) (wv y))), y.
  split; [vm_compute; auto|split; [vm_compute; auto|split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|]]]].
  intros (_ & _ & T & _). vm_compute in T. specialize (T _ _ eq_refl eq_refl _ _ eq_refl eq_refl). discriminate T.
Qed.

Theorem f25 : Faithful (rqs (o_rule last_wins UHist2.get_pp UHist2.pp)) (sgt UHist2.pp) /\
  EAlter (rqs (o_rule last_wins UHist2.get_pp UHist2.pp)) (sgt UHist2.pp) /\
  exists a b, option_map RCore5.tid (vt (wv (y0 UHist2.pp))) = Some (Some a) /\
    option_map RCore5.tid (last_wins UHist2.get_pp) = Some (Some b) /\ a <> b.
Proof.
  split; [exact faithful25|split; [exact (changed_err vok1 vok1_refl _ _ faithful25 changed25)|]].
  do 2 eexists. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|discriminate]].
Qed.

Theorem f26 : Faithful (rqs (o_rule host_wins get26 os26)) (sgt os26) /\
  EAlter (rqs (o_rule host_wins get26 os26)) (sgt os26) /\
  exists a b, option_map RCore5.tid (vt (wv (y0 os26))) = Some (Some a) /\
    option_map RCore5.tid (host_wins get26) = Some (Some b) /\ a <> b.
Proof.
  split; [exact faithful26|split; [exact (changed_err vok1 vok1_refl _ _ faithful26 changed26)|]].
  do 2 eexists. split; [vm_compute; reflexivity|split; [vm_compute; reflexivity|discriminate]].
Qed.
