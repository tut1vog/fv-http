(** A receive refinement of IV949's two-octet frontier. *)
From Stdlib Require Import List Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Exec Sound Response RRole HFContext HFUri
  HFOctets HFDecode HFGiven HFSend HFRelayFlowEx HFSeq HFServerRead HFClientRead
  HFServerConn HFClientConn HFConn HFMultiEx HFXRun HFXInst HFXOctets H1Ser QAFrame QAPace
  HFYUpload HFYConsume.
From IVLife Require Import HccInterimWit.
Import ListNotations String.StringSyntax.

Definition hd5 := firstn (length (ser q_exp) - 5) (ser q_exp).
Definition front := firstn 2 (req_body q_exp).
Definition who := Slot 0 0 (qh q_exp) hd5.
Lemma send_five hd q d :
  head_loop strict 100 hd = Ok ((req_method q, req_target q, (1,1)), req_fields q) [] ->
  target_ok strict (req_method q) (req_target q) = true ->
  host_ok 1 (req_fields q) = true -> conn_noctl (req_fields q) = true ->
  req_kind (req_method q) (req_fields q) = KCount ->
  field_values s_transfer_encoding (req_fields q) = [] ->
  field_values s_content_length (req_fields q) = [B "5"] ->
  length d <= 5 -> ReqSent (qh q) (hd ++ d) d.
Proof.
  intros H T V O K F L D. apply head_loop_sound in H.
  destruct (head_cut _ _ _ _ _ H) as (u & E & N & R). rewrite app_nil_r in E. subst u.
  exists hd,d,false. split; [reflexivity|]. split; [exact N|]. split; [exact R|].
  split; [exact T|]. split; [exact V|]. split; [exact O|].
  assert (A : Announces (req_fields q) 5).
  { unfold Announces. rewrite L. split; [vm_compute; congruence|]. split.
    - constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
    - repeat constructor. }
  split.
  - destruct A as (N' & M & G). apply (FR_length _ _ _ 5); try assumption; rewrite L; vm_compute; lia.
  - rewrite K. exact (PU_count _ _ _ A D).
Qed.
Lemma empty5 : live who [].
Proof.
  apply Begin. change (ReqSent (qh q_exp) (hd5 ++ []) []).
  apply send_five; vm_compute; first [reflexivity|lia].
Qed.
Lemma prefix5 : live who ([] ++ [Emit front front]).
Proof.
  assert (A : Announces (snd (header who)) 5).
  { split; [vm_compute;discriminate|]. split.
    - constructor; [apply matchb_spec; vm_compute; reflexivity|constructor].
    - repeat constructor. }
  apply More; [exact empty5|exact (PU_count _ front 5 A ltac:(vm_compute;lia))|].
  intros _ n N. rewrite (announces_one _ _ _ N A). vm_compute. lia.
Qed.
Definition before_body := [Arrive (hd5 ++ front); Fetch (hd5 ++ front); Assign who].
Definition cut := before_body ++ [Decode who front front; Consume who front].
Lemma receive : path 0 cut 0 (Active who [Emit front front]) [] [] [] front.
Proof.
  apply (Use _ (before_body ++ [Decode who front front]) _ _ _ _ _ []); [|reflexivity].
  apply (Block _ before_body _ _ _ [] _ _ []); [|exact prefix5].
  apply (Start _ (firstn 2 before_body)); [|reflexivity|reflexivity|exact empty5].
  apply (Prefetch _ (firstn 1 before_body) _ _ _ []).
  exact (Network _ _ _ _ _ _ _ _ (hd5 ++ front) (Fresh 0)).
Qed.

From IVDelta Require Import DeltaDuo DeltaUp DeltaForkEx.
Definition srv := mkScfg false true no_limits Must (fun _ => False).
Definition aligned t :=
  path 0 cut 0 (Active who [Emit front front]) [] [] [] front /\
  flat_map charge cut = ins ToServer t /\
  interval charge before_body (Decode who front front) = (hl,hl+2) /\
  forall u, firstn 2 (skipn hl (ins ToServer (t ++ u))) = front /\
    nth_error (begun (t ++ u)) 0 = Some (mkQinst (ordinal who) q_exp (ser q_exp) 0).

Theorem refine g b x y :
  At cl2 srv [p1] head_size es0 g b x y part ->
  XRun cl2 srv (erase g) b /\ x = hl+2 /\ y = hl+2 /\ aligned (erase g).
Proof.
  intros (m & d & -> & V & (P & [B _ _ _ _]) & L).
  pose proof (pace_run _ _ _ _ _ _ P) as R.
  destruct (pace_order _ _ _ _ _ _ _ _ P) as (_ & Y & X).
  destruct (L eq_refl) as (E & _). change (y = hl+2) in E.
  change (x <= hl+2) in X.
  destruct V as [M S0 _ _ _ _ _ _ _ _ _ _ _].
  change (m <= 1) in M. assert (m = 1) as ->.
  { destruct m; [change (hl+2 <= 0) in S0|]; lia. }
  split; [exact R|]. split; [lia|]. split; [exact E|].
  assert (A : flat_map charge cut = ins ToServer (erase g)).
  { rewrite <- (ins_state _ _ _ _ _ R). reflexivity. }
  split; [exact receive|]. split; [exact A|]. split; [reflexivity|].
  intros u. split.
  - unfold ins. rewrite flat_map_app. unfold ins in A. rewrite <- A.
    change (firstn 2 (skipn hl ((hd5 ++ front) ++ flat_map (got ToServer) u)) = front).
    rewrite <- app_assoc. change hl with (length hd5). rewrite skipn_app, skipn_all, Nat.sub_diag. reflexivity.
  - unfold begun in *. rewrite flat_map_app,B. reflexivity.
Qed.

Theorem fork : exists g b x y,
  aligned (erase g) /\ At cl2 srv [p1] head_size es0 g b x y part /\
  (exists d r i j, At cl2 srv [p1; p1] head_size es2 (g ++ d) r i j reused) /\
  (exists d r i j, At cl2 srv [p1] head_size esc (g ++ d) r i j closed /\
     forall u z, XRun cl2 srv (erase (g ++ d) ++ u) z ->
       takes u = [] /\ gens u = [] /\ begun u = []).
Proof.
  destruct (four_futures cl2 srv eq_refl eq_refl eq_refl)
    as (g & b & x & y & A & _ & (a & _ & _ & _ & _ & h & _ & _ & _ & _ & f & r & i & j & T) & C).
  exists g,b,x,y. split; [exact (proj2 (proj2 (proj2 (refine _ _ _ _ A))))|].
  split; [exact A|]. split; [|exact C]. exists (a ++ h ++ f),r,i,j. now rewrite !app_assoc.
Qed.
