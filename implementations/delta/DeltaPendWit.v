(** * IV1051 (file DeltaPendWit): a request under way of which no one knows
      the length

    HAProxy's demultiplexer (HapDemux, a function model of mux_h1.c), with the
    parser instance of [HapHFWitness], reads

      POST /form HTTP/1.1, Host, Transfer-Encoding: chunked

    and one chunk of five octets.  It waits for the next size line: the
    stream is there, nothing is refused, and no end is decided.

    - [chunked_runs]: from this one state three runs go on.  The last chunk
      comes at once; or two octets more come before it; or the client closes.
    - [no_length]: so no [FPut] with a length can be said of the request at
      that moment: whatever length is taken, one of the two runs that end
      contradicts it (this is IV-O445).
    - [over_there], [open_there], [cut_there]: with [DeltaPend.Under] the three histories
      satisfy [Laid_g]; there is no desync; and the deeds are there: open at
      the first moment, over at the last, or cut.

    - [unknown_reached]: the runs and the facts together.

    The client's side is what HAProxy read, as in IV-XIV-B.  That HAProxy
    read what is there is so by construction and is no result.  What it
    writes to nginx of such a request is not in the model yet (D2), so the
    witness is of one connection.  No axiom. *)
From Stdlib Require String.
From Stdlib Require Import List Bool Arith Lia NArith ZArith.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun HFXOctets.
From HapFV Require Import HapOct HapChunk HapState HapObs HapInc HapBody HapDemux HapDemuxSem HapFinal.
From FvHapBridge Require Import IVHapCand HeadSpec.
From IVHF Require Import HapHF HapHFWitness.
From FvHttp Require TRDesync TRUnits.
From IVDelta Require Import DeltaFact DeltaLaid DeltaFactTR DeltaCore DeltaHalf DeltaGiveUp DeltaTable DeltaPend DeltaPendTab.
Import ListNotations String.StringSyntax.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

Definition crlf : bytes := [Byte.x0d; Byte.x0a].
Local Abbreviation b := String.list_byte_of_string.
Definition p_head : bytes := Eval vm_compute in b "POST /form HTTP/1.1" ++ crlf ++ b "Host: a.example" ++ crlf ++ b "Transfer-Encoding: chunked" ++ crlf ++ crlf.
Definition q_chunked : request := mkRequest (b "POST") (b "/form") (1, 1) [(b "Host", b "a.example"); (b "Transfer-Encoding", b "chunked")] [] [].
Definition p_one : bytes := Eval vm_compute in p_head ++ b "5" ++ crlf ++ b "hello" ++ crlf.
Definition e_now : bytes := Eval vm_compute in b "0" ++ crlf ++ crlf.
Definition e_later : bytes := Eval vm_compute in b "2" ++ crlf ++ b "hi" ++ crlf ++ e_now.
Local Abbreviation Run := (DRun unit Q0 (no_undo unit) 1024).


Ltac size_ r0 n0 := eapply br_size with (r := r0) (n := n0); [reflexivity|reflexivity|vm_compute; auto|reflexivity].
Ltac data_ k0 := eapply br_data with (k := k0); [reflexivity|reflexivity|le_c|le_c|vm_compute; discriminate].
Ltac crlf_ := eapply br_crlf with (r := 2%Z); [reflexivity|reflexivity|reflexivity|vm_compute; auto|reflexivity].
Ltac body R tac := let S := fresh in let Q := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    eassert (Q : BodyRun (whole unit Q0 tt) (d_view unit w t) _ _) by tac;
    pose proof (body_call w t _ _ Q eq_refl ltac:(first [left; apply wait_empty; [reflexivity|reflexivity|left; reflexivity]|right; right; left; reflexivity]) ltac:(left; vm_compute; discriminate)) as S;
    apply (XBody unit Q0 (no_undo unit) cap w t) in S; [|left; reflexivity]; step_with R S; clear S Q end.
Ltac trailer R := let S := fresh in
  match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) =>
    pose proof (XTlr unit Q0 (no_undo unit) cap w t 2 [] eq_refl ltac:(discriminate) ltac:(vm_compute; split; reflexivity)) as S; step_with R S; clear S end.

(** ** The runs *)
(** The octets that were used for the request, and where it stands. *)
Definition used (p : bytes) (tr : list (dev unit)) (w : dst unit) : bytes := firstn (length (p ++ d_recvd unit tr) - length (d_buf unit w)) (p ++ d_recvd unit tr).
Inductive where_ := Whole_ | Open_at | Gone_at | Head_at.
Definition stands_at (w : dst unit) : where_ :=
  match d_st unit w with MHdr _ => Head_at | MDone => Whole_ | _ => match d_stat unit w with DCut => Gone_at | _ => Open_at end end.
Definition Snap (z : bytes) (x : where_) (tr : list (dev unit)) (w : dst unit) : Prop := Run p_one tr (LOut, w) /\ used p_one tr w = z /\ stands_at w = x.
Theorem chunked_runs : exists tr w, Snap p_one Open_at tr w /\ d_stat unit w = DGo /\ d_sc unit w = true /\ d_data unit w = b "hello" /\ d_st unit w = MSize /\
  (exists tr' w', Snap (p_one ++ e_now) Whole_ (tr ++ tr') w' /\ d_data unit w' = b "hello") /\
  (exists tr' w', Snap (p_one ++ e_later) Whole_ (tr ++ tr') w' /\ d_data unit w' = b "hellohi") /\
  (exists tr' w', Snap p_one Gone_at (tr ++ tr') w').
Proof.
  pose proof (DRun0 unit Q0 (no_undo unit) 1024 p_one ltac:(le_c)) as R. enter R. head R (length p_head) MSize F_CHNK 0%N q_chunked.
  body R ltac:(eapply br_app; [size_ 3%Z 5%N|eapply br_app; [data_ 5|crlf_]]). leave R.
  match type of R with DRun _ _ _ _ _ ?t (_, ?w) => exists t, w; remember t as tr eqn:Et end.
  split; [subst tr; split; [exact R|split; vm_compute; reflexivity]|]. do 4 (split; [reflexivity|]).
  split; [|split].
  - recv R e_now. enter R. body R ltac:(size_ 3%Z 0%N). trailer R. fin R. rewrite <- !app_assoc in R. do 2 eexists. split; [split; [exact R|]; subst tr; split; vm_compute; reflexivity|reflexivity].
  - recv R e_later. enter R. body R ltac:(eapply br_app; [size_ 3%Z 2%N|eapply br_app; [data_ 2|eapply br_app; [crlf_|size_ 3%Z 0%N]]]). trailer R. fin R. rewrite <- !app_assoc in R. do 2 eexists. split; [split; [exact R|]; subst tr; split; vm_compute; reflexivity|reflexivity].
  - match type of R with DRun _ _ _ ?cap _ _ (_, ?w) => pose proof (XEos unit Q0 (no_undo unit) cap w eq_refl) as S; step_with R S; clear S end.
    enter R.
    match type of R with DRun _ _ _ ?cap _ _ (LLoop ?t, ?w) => assert (S : BodyCall unit Q0 1024 w t (RdOk 0) [] w) end.
    { eexists. split; [apply br_nil; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [eexists; split; [reflexivity|reflexivity]|]. split; [reflexivity|]. split; [reflexivity|]. split; [left; left; apply wait_empty; [reflexivity|reflexivity|left; reflexivity]|].
      intros (_ & _ & F & _). unfold isfull in F. apply Nat.leb_le in F. vm_compute in F. discriminate F. }
    apply (XBody unit Q0 (no_undo unit) 1024) in S; [|left; reflexivity]. step_with R S. clear S.
    match type of R with DRun _ _ _ ?cap _ _ (LLeave ?t _, ?w) => pose proof (XLeaveCut unit Q0 (no_undo unit) cap w t eq_refl ltac:(discriminate)) as S; step_with R S; clear S end.
    rewrite <- !app_assoc in R. do 2 eexists. split; [exact R|]; subst tr; split; vm_compute; reflexivity.
Qed.

(** ** Their tables *)
Definition table (z : bytes) (x : where_) : tab :=
  let z1 := match x with Head_at => [] | _ => z end in
  Tab (fun c => match c, x with Front, Whole_ => [z] | _, _ => [] end) (fun c => match c with Front => z1 | Back => [] end) (fun c => match c with Front => z1 | Back => [] end)
    (fun c => match c, x with Front, Whole_ => 1 | _, _ => 0 end) (fun _ => []) (fun _ => []) (fun _ => []) 0 (fun _ => false) None None [] [].
Definition under (z : bytes) (x : where_) : way := fun c => match c, x with Front, Open_at => Some (length z, false) | Front, Gone_at => Some (length z, true) | _, _ => None end.
Lemma self_first (z : bytes) : firstn (length (concat [z])) z = z.
Proof. cbn [concat]. rewrite app_nil_r. apply firstn_all. Qed.
Lemma one_len (z : bytes) : length (concat [z]) = length z.
Proof. cbn [concat]. rewrite app_nil_r. reflexivity. Qed.
Lemma table_sound z x : z <> [] -> Sound_w (table z x) (under z x).
Proof.
  intros N. assert (P : 0 < length z) by (destruct z; [destruct (N eq_refl)|cbn; lia]).
  constructor.
  - constructor.
    + intros c u I. destruct c, x; cbn in I; try contradiction. destruct I as [<-|[]]. exact P.
    + intros c. destruct c, x; cbn [trim table a_us a_z a_c]; unfold base; cbn [table a_us]; try (split; apply le_0_n || apply le_n); rewrite self_first, one_len; split; apply le_n.
    + intros c. destruct c, x; cbn [trim table a_us a_z a_c a_n]; unfold base; cbn [table a_us]; try (split; apply le_n). split; [apply le_n|]. rewrite self_first. unfold at_us. cbn [firstn]. rewrite one_len. apply le_n.
    + intros c y [].
    + intros c. apply le_n.
    + split; apply le_n.
    + intros g E. discriminate E.
    + split; apply le_n.
    + intros f E. discriminate E.
    + intros q m i j t0 y E. destruct q; discriminate E.
  - intros c. destruct c, x; apply le_n.
  - intros c. destruct c, x; unfold base; cbn [table under a_us a_z]; try apply le_n; try (rewrite one_len; apply le_n); cbn [concat length]; lia.
Qed.
Lemma table_on z x z' x' : x = Head_at \/ x = x' /\ z = z' \/ x = Open_at /\ x' <> Head_at /\ length z <= length z' -> On_w (table z x) (under z x) (table z' x') (under z' x').
Proof.
  intros H. assert (Le : match x with Head_at => 0 | _ => length z end <= match x' with Head_at => 0 | _ => length z' end) by (destruct H as [->|[(-> & ->)|(-> & N & L)]]; [lia|lia|destruct x'; [exact L|exact L|exact L|destruct (N eq_refl)]]).
  assert (Fr : forall c, Same_front (a_us (table z x) c) (a_us (table z' x') c)) by (intros c; destruct H as [->|[(-> & ->)|(-> & N & L)]]; [destruct c; eexists; reflexivity|apply front_refl|destruct c; eexists; reflexivity]).
  constructor.
  - constructor; try (intros c; first [exact (Fr c)|exists []; reflexivity|split; [apply le_n|intros Q; discriminate Q]]); try (exists []; reflexivity).
    + intros c. destruct c; [|apply le_0_n]. cbn [trim a_z]. unfold base. rewrite !length_firstn. destruct H as [->|[(-> & ->)|(-> & N & L)]]; [cbn; lia|lia|cbn; lia].
    + intros c. destruct H as [->|[(-> & ->)|(-> & N & L)]]; [destruct c; apply le_0_n|apply le_n|destruct c; apply le_0_n].
    + intros g E. discriminate E.
  - intros c. destruct c; [|apply le_n]. destruct x, x'; exact Le.
  - intros c m u E. destruct c; [|destruct x; discriminate E]. destruct x; try discriminate E; injection E as <- <-.
    + destruct H as [Q|[(<- & <-)|(_ & N & L)]]; [discriminate Q|left; split; [reflexivity|]; exists (length z), false; auto|]. destruct x'; [| | |destruct (N eq_refl)].
      * right. split; [reflexivity|]. exists z'. split; [reflexivity|exact L].
      * left. split; [reflexivity|]. exists (length z'), false. split; [reflexivity|]. split; [exact L|discriminate].
      * left. split; [reflexivity|]. exists (length z'), true. split; [reflexivity|]. split; [exact L|discriminate].
    + destruct H as [Q|[(<- & <-)|(Q & _)]]; try discriminate Q. left. split; [reflexivity|]. exists (length z), true. auto.
Qed.
(** Three moments: before the request, with the part, and later. *)
Definition T_of (z : bytes) (x : where_) (k : nat) : tab := match k with 0 => table z Head_at | 1 => table p_one Open_at | _ => table z x end.
Definition W_of (z : bytes) (x : where_) (k : nat) : way := match k with 0 => under z Head_at | 1 => under p_one Open_at | _ => under z x end.
Definition none_from (_ : nat) (_ : DeltaJoint.cause) : Prop := False.
Definition G_of (z : bytes) (x : where_) : nat -> gfact -> Prop := TabFact_g (T_of z x) (W_of z x) 2 none_from.
(** What HAProxy has of it at the second moment. *)
Definition part_ (k : nat) (c : conn) (w : dir) (i a y : nat) : Prop := k = 1 /\ c = Front /\ w = ToServer /\ i = 0 /\ a = 0 /\ y = length p_one.
Definition no_close (_ : nat) (_ : conn) : Prop := False.
Section LATER.
Variables (z : bytes) (x : where_).
Hypotheses (Nz : z <> []) (Nx : x <> Head_at) (Lz : length p_one <= length z).
Theorem later_laid : Laid_g (G_of z x) 2.
Proof.
  apply table_laid_g.
  - intros k _. destruct k as [|[|k]]; apply table_sound; first [exact Nz|discriminate].
  - intros k k' L L'. destruct k as [|[|k]], k' as [|[|k']]; try (exfalso; lia); apply table_on; first [left; reflexivity|right; left; split; reflexivity|right; right; split; [reflexivity|split; [exact Nx|exact Lz]]].
  - intros p c [].
Qed.
Lemma mid : G_of z x 1 (Under (Pend Front 0 0 (length p_one) false)).
Proof. split; [lia|]. repeat split. Qed.
Lemma sent_mid : old (G_of z x) 1 (FSent Front ToServer p_one).
Proof. split; [lia|]. apply tsent. reflexivity. Qed.
Lemma part_asked k c i a y : part_ k c ToServer i a y -> exists m f s, Ask_ (G_of z x) k c i a m f /\ old (G_of z x) k (FSent c ToServer s) /\ a < y <= a + m /\ y <= length s.
Proof. intros (-> & -> & _ & -> & -> & ->). exists (length p_one), false, p_one. split; [eapply K_part; exact mid|]. split; [exact sent_mid|]. assert (0 < length p_one) by (apply Nat.ltb_lt; vm_compute; reflexivity). lia. Qed.
Theorem later_safe : ~ TRUnits.Desync_u (Did_g (G_of z x) part_ no_close) (Took_g (G_of z x) part_) (Unsent_g (G_of z x) part_ no_close).
Proof. apply (no_desync_g _ 2 _ _ later_laid part_asked); [intros k c i a y (_ & _ & Q & _); discriminate Q|intros k k' c u u' []]. Qed.
(** It is open there, and HAProxy has as much of it. *)
Theorem open_there : Did_g (G_of z x) part_ no_close (TRDesync.Put (Front, ToServer) 0 (length p_one) TRDesync.Open_) /\ Did_g (G_of z x) part_ no_close (TRDesync.Got (Front, ToServer) 0 (length p_one) false).
Proof.
  split.
  - pose proof (DG_put _ part_ no_close _ _ _ _ _ _ _ mid sent_mid) as D. rewrite Nat.min_id in D. exact D.
  - apply DG_old, DA_did. apply (DH_got _ part_ 1 Front ToServer 0). repeat split.
Qed.
End LATER.
(** ** The three histories *)
Lemma longer e : p_one ++ e <> [] /\ length p_one <= length (p_one ++ e). Proof. split; [discriminate|rewrite length_app; lia]. Qed.
Theorem over_there e : let z := p_one ++ e in Laid_g (G_of z Whole_) 2 /\ ~ TRUnits.Desync_u (Did_g (G_of z Whole_) part_ no_close) (Took_g (G_of z Whole_) part_) (Unsent_g (G_of z Whole_) part_ no_close) /\
  old (G_of z Whole_) 2 (FPut Front 0 0 (length z)) /\ Did_g (G_of z Whole_) part_ no_close (TRDesync.Put (Front, ToServer) 0 (length z) TRDesync.Over) /\ Did_g (G_of z Whole_) part_ no_close (TRDesync.Got (Front, ToServer) 0 (length z) true).
Proof.
  intros z. destruct (longer e) as (N & L). fold z in N, L. assert (P : old (G_of z Whole_) 2 (FPut Front 0 0 (length z))).
  { split; [lia|]. apply tput. exists z. repeat split. change (0 < length z). destruct z; [destruct (N eq_refl)|cbn; lia]. }
  split; [apply later_laid; [exact N|discriminate|exact L]|]. split; [apply later_safe; [exact N|discriminate|exact L]|]. split; [exact P|]. split.
  - assert (S : old (G_of z Whole_) 2 (FSent Front ToServer z)) by (split; [lia|]; apply tsent; reflexivity).
    pose proof (D_put _ _ _ _ _ _ _ P S) as D. unfold done_of in D. cbn [Nat.add] in D. rewrite Nat.min_id, Nat.leb_refl in D. apply DG_old, DA_did, DH_did. exact D.
  - apply DG_old, DA_did, DH_did. apply (D_took _ 2 _ 0). split; [lia|]. apply (TF_view _ _ _ Front). apply VF_took. cbn [view_t v_took T_of table a_us a_n]. unfold took_, at_us. cbn [seq map firstn concat length]. left. rewrite app_nil_r. reflexivity.
Qed.
Theorem cut_there : let G := G_of p_one Gone_at in Laid_g G 2 /\ ~ TRUnits.Desync_u (Did_g G part_ no_close) (Took_g G part_) (Unsent_g G part_ no_close) /\
  Did_g G part_ no_close (TRDesync.Put (Front, ToServer) 0 (length p_one) TRDesync.Cut) /\ forall k n, ~ old G k (FPut Front 0 0 n).
Proof.
  intros G. assert (L : Laid_g G 2) by (apply later_laid; [discriminate|discriminate|apply le_n]). assert (U : G 2 (Under (Pend Front 0 0 (length p_one) true))) by (split; [lia|]; repeat split).
  split; [exact L|]. split; [apply later_safe; [discriminate|discriminate|apply le_n]|]. split.
  - assert (S : old G 2 (FSent Front ToServer p_one)) by (split; [lia|]; apply tsent; reflexivity). pose proof (DG_put _ part_ no_close _ _ _ _ _ _ _ U S) as D. rewrite Nat.min_id in D. exact D.
  - intros k n P. exact (lg_fix _ _ L _ _ _ _ _ _ _ _ P U).
Qed.
(** ** A fact with a length cannot be said there (IV-O445)

    [F], [F']: any facts of before for the two histories that end, with the
    length each has at its end.  If both say the same of the moment at which
    they are the same, one of them is not in order. *)
Theorem no_length (F F' : nat -> ifact -> Prop) n : Laid F 2 -> Laid F' 2 ->
  F 2 (FPut Front 0 0 (length (p_one ++ e_now))) -> F' 2 (FPut Front 0 0 (length (p_one ++ e_later))) -> F 1 (FPut Front 0 0 n) -> F' 1 (FPut Front 0 0 n) -> False.
Proof.
  intros L L' P P' Q Q'. destruct (ld_ask _ _ L _ _ _ _ _ _ _ _ _ Q P) as (_ & [(_ & _ & ->)|[(X & _)|(X & _)]]); [|lia..]. destruct (ld_ask _ _ L' _ _ _ _ _ _ _ _ _ Q' P') as (_ & [(_ & _ & E)|[(X & _)|(X & _)]]); [|lia..]. vm_compute in E. discriminate E.
Qed.
(** ** Together

    The run up to the part, and for each way it goes on a run of HAProxy and
    the facts of its three moments. *)
Theorem unknown_reached : exists tr w, Snap p_one Open_at tr w /\ d_stat unit w = DGo /\
  (forall e, e = e_now \/ e = e_later -> (exists tr' w', Snap (p_one ++ e) Whole_ (tr ++ tr') w') /\ Laid_g (G_of (p_one ++ e) Whole_) 2 /\
     G_of (p_one ++ e) Whole_ 1 (Under (Pend Front 0 0 (length p_one) false)) /\ old (G_of (p_one ++ e) Whole_) 2 (FPut Front 0 0 (length (p_one ++ e)))) /\
  (exists tr' w', Snap p_one Gone_at (tr ++ tr') w') /\ Laid_g (G_of p_one Gone_at) 2 /\ length (p_one ++ e_now) <> length (p_one ++ e_later).
Proof.
  destruct chunked_runs as (tr & w & S & G & _ & _ & _ & (t1 & w1 & S1 & _) & (t2 & w2 & S2 & _) & S3). exists tr, w. split; [exact S|]. split; [exact G|]. split; [|split; [exact S3|split; [exact (proj1 cut_there)|vm_compute; discriminate]]].
  intros e [-> | ->]; (split; [do 2 eexists; first [exact S1|exact S2]|]); (split; [exact (proj1 (over_there _))|]); (split; [apply mid; exact (proj2 (longer _))|exact (proj1 (proj2 (proj2 (over_there _))))]).
Qed.
