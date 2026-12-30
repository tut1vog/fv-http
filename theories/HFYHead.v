(** Head decisions for H1 and H2. The old H1 Bodying witness is used
    only in the projection, never as input to the sender or policy. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Response RRole HFContext HFUri
 HFOctets HFServerRead HFClientRead HFDuplexEx HFGiven HFExpect HFExpectEx
 HFSeq HFServerConn HFExpectConn HFExpectConnEx HFSend HFYLocal HFYUpload.
From FvHttp Require HFH2Frames HFH2Message.
Import ListNotations String.StringSyntax.

Definition head1 := (bytes * bytes * (nat * nat) * list field)%type.
Definition policy1 := environment -> nat -> head1 -> origin * response * action.
Definition selects (p : policy1) env id : dec_t :=
  fun h r => snd (fst (p env id h)) = r.
Definition decided1 (p : policy1) env s s' q r txt :=
  SStep oe s s' /\ s_mode s = Bodying q /\
  s_pre s' = s_pre s ++ [(r,txt)] /\ interim (rsp_status r) = false /\
  EarlyDec (selects p env (length (s_log s))) s s'.

Theorem head_decision p env s s' q r txt :
  decided1 p env s s' q r txt ->
  snd (fst (p env (length (s_log s)) (req_head q))) = r.
Proof. intros (_ & M & P & F & E). exact (E _ _ _ M P F). Qed.

Theorem head_independent p env s a t b q q' r r' x y :
  decided1 p env s a q r x -> decided1 p env t b q' r' y ->
  length (s_log s) = length (s_log t) -> req_head q = req_head q' ->
  r = r' /\ p env (length (s_log s)) (req_head q) = p env (length (s_log t)) (req_head q').
Proof.
  intros A B I H. rewrite <- (head_decision _ _ _ _ _ _ _ A),
    <- (head_decision _ _ _ _ _ _ _ B), I,H. auto.
Qed.

Definition reply1 : policy1 := fun _ id h =>
  if bytes_eqb (fst (fst (fst h))) (B "POST")
  then (ForRequest id,ok3_r,ApplyTo id) else (Connection Shutdown,r417,Reject).
Definition env1 := Env 0 false 0.
Definition request_for x := materialize counted (one ++ [Emit [x] [x]]) [].
Definition waiting x := mkSconn hd_e hd_e EOpen [] (Bodying (request_for x))
  false 0 [] [] [] WOpen [].
Definition made x := mkSconn hd_e hd_e EOpen [] (Bodying (request_for x))
  false 0 [] [] ok3 WOpen [(ok3_r,ok3)].
Definition sent x := mkSconn hd_e hd_e EOpen [] (Bodying (request_for x))
  false 0 [] ok3 [] WOpen [(ok3_r,ok3)].

Theorem project1 x :
  (exists c, ReqOctets strict (written counted (one ++ next x)) (request_for x) c) /\
  SPath oe [sent x;made x;waiting x;e1;sfresh] /\
  decided1 reply1 env1 (waiting x) (made x) (request_for x) ok3_r ok3 /\
  s_out (sent x) = ok3 /\ s_all (waiting x) = written counted [].
Proof.
  assert (A : SStep oe (waiting x) (made x)).
  { apply (W_early oe (waiting x) (request_for x) ok3_r ok3 CKeep false
      eq_refl eq_refl eq_refl eq_refl eq_refl u200 ltac:(discriminate));
      intros E; discriminate E. }
  split.
  - apply (complete_wire counted (one ++ [Emit [x] [x]]) [] []).
    + apply More; [exact first_byte|exact (PU_count _ [x] 2 two ltac:(cbn;lia))|].
      intros _ n N. rewrite (announces_one _ _ _ N two). cbn. lia.
    + change (HFSend.Ends KCount (snd (header counted)) [x61;x] [] []). constructor. exact two.
  - split.
    + apply SP_step; [|exact (W_write oe (made x) ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl))].
      apply SP_step; [|exact A]. apply SP_step.
      * apply SP_step; [apply SP_one|exact (W_arrive oe sfresh hd_e eq_refl ltac:(discriminate))].
      * apply (W_pass oe e1 (Bodying (request_for x)) hd_e eq_refl).
        apply R1_head. exists []. split; [exact bare_e|]. repeat split; reflexivity.
    + split; [|split; reflexivity]. split; [exact A|]. do 3 (split; [reflexivity|]).
      intros q r t M P _. injection M as <-. injection P as <- _. reflexivity.
Qed.

Theorem old1 :
  decided1 reply1 env1 e2 f3 q_e ok3_r ok3 /\
  ~ (forall r r', dec_e (req_head q_e) r -> dec_e (req_head q_e) r' -> r = r').
Proof.
  split.
  - split; [apply early_f3|]. do 3 (split; [reflexivity|]).
    intros q r t M P _. injection M as <-. injection P as <- _. reflexivity.
  - intros H. specialize (H ok3_r r417 (conj eq_refl (or_introl eq_refl))
      (conj eq_refl (or_intror eq_refl))). discriminate.
Qed.

Definition policy2 := environment -> nat -> list HFH2Frames.event -> choice.
Definition code2 (p : policy2) env i seen (_ : list HFH2Frames.event) := status (p env i seen).
Theorem independent2 p env i seen :
  HFH2Message.independent (code2 p env i) seen (status (p env i seen)).
Proof. intros rest. reflexivity. Qed.
