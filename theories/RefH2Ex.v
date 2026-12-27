(** Runs of the two HTTP/2 programs against each other and against a peer
    that breaks the protocol, computed: the theorems of [RefH2Conform]
    speak of runs that exist and come to an end. *)
From Stdlib Require Import List Bool Arith ZArith.
From Stdlib Require String.
From FvHttp Require HFH2Control.
From FvHttp Require Import Bytes HFUri HFH2State HFH2StateErrors RefH2Wire RefH2Run.
Import ListNotations String.StringSyntax.
Local Open Scope list_scope.

(** One program does what it can: write all of what it has, or report. *)
Fixpoint speak fuel m : list act * mux :=
  match fuel, mux_next m with
  | S n, H2Write w => let (t,m') := speak n (mux_did m (H2Wrote (length w))) in (Out w :: t,m')
  | S n, H2Report rs => let (t,m') := speak n (mux_shown m) in (Show rs :: t,m')
  | _, _ => ([],m) end.
Lemma speak_runs m0 fuel : forall t m, runs m0 t m -> let (u,m') := speak fuel m in runs m0 (t ++ u) m'.
Proof.
  induction fuel as [|n IH]; intros t m R; cbn [speak]; [now rewrite app_nil_r|].
  destruct (mux_next m) as [w| |rs| |r] eqn:N; try now rewrite app_nil_r.
  - specialize (IH _ _ (R_write _ _ _ _ _ R N (le_n _))). rewrite firstn_all in IH. destruct (speak n _) as [u m']. now rewrite <- app_assoc in IH.
  - specialize (IH _ _ (R_show _ _ _ _ R N)). destruct (speak n _) as [u m']. now rewrite <- app_assoc in IH.
Qed.
(** It says what it has, hears [y], and goes on. *)
Definition turn fuel y m : list act * mux :=
  let (t,m1) := speak fuel m in
  match y, mux_next m1 with
  | _ :: _, H2Read => let (u,m2) := speak fuel (mux_did m1 (H2Came y)) in (t ++ Inn y :: u,m2)
  | _, _ => (t,m1) end.
Lemma turn_runs m0 fuel y t m : runs m0 t m -> let (u,m') := turn fuel y m in runs m0 (t ++ u) m'.
Proof.
  intros R. unfold turn. pose proof (speak_runs m0 fuel _ _ R) as A. destruct (speak fuel m) as [v m1].
  destruct y as [|c y]; [exact A|]. destruct (mux_next m1) eqn:N; try exact A.
  pose proof (speak_runs m0 fuel _ _ (R_read _ _ _ (c :: y) A N)) as H. destruct (speak fuel _) as [u m2]. now rewrite <- !app_assoc in H.
Qed.

(** The client and the server by turns, each hearing all that the other
    has just said. *)
Fixpoint play rounds fuel y (tc ts : list act) c s : list act * mux * (list act * mux) :=
  match rounds with
  | 0 => (tc,c,(ts,s))
  | S n => let (u,c') := turn fuel y c in let (v,s') := turn fuel (wrote u) s in
           play n fuel (wrote v) (tc ++ u) (ts ++ v) c' s' end.
Lemma play_runs c0 s0 rounds fuel : forall y tc ts c s, runs c0 tc c -> runs s0 ts s ->
  let '(tc',c',(ts',s')) := play rounds fuel y tc ts c s in runs c0 tc' c' /\ runs s0 ts' s'.
Proof.
  induction rounds as [|n IH]; intros y tc ts c s A B; cbn [play]; [auto|].
  pose proof (turn_runs c0 fuel y _ _ A) as A'. destruct (turn fuel y c) as [u c'].
  pose proof (turn_runs s0 fuel (wrote u) _ _ B) as B'. destruct (turn fuel (wrote u) s) as [v s']. now apply IH.
Qed.

(** A GET and a POST on two streams of one connection: both are answered,
    each side has read all that the other wrote, the client stops, and the
    server waits for more. *)
Definition two_jobs : list job := [(B "GET",B "a",B "/",[]);(B "POST",B "a",B "/",B "hello")].
Theorem two_streams_served : exists c0 s0 tc c ts s, mux_client two_jobs = Some c0 /\ mux_server = Some s0 /\
  runs c0 tc c /\ runs s0 ts s /\ came ts = wrote tc /\ came tc = wrote ts /\
  In (Show [(1,Answered 200 (B "REF"));(3,Answered 200 (B "hello"))]) tc /\ mux_next c = H2Finished /\ mux_next s = H2Read.
Proof.
  destruct (mux_client two_jobs) as [c0|] eqn:C; [|vm_compute in C; discriminate]. destruct mux_server as [s0|] eqn:S; [|vm_compute in S; discriminate].
  pose proof (play_runs c0 s0 4 40 [] [] [] c0 s0 (R_open _) (R_open _)) as H.
  destruct (play 4 40 [] [] [] c0 s0) as [[tc c] [ts s]] eqn:P. destruct H as [Hc Hs]. exists c0,s0,tc,c,ts,s.
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Hc|]. split; [exact Hs|].
  assert (Q : let '(tc,c,(ts,s)) := match mux_client two_jobs, mux_server with Some c0, Some s0 => play 4 40 [] [] [] c0 s0 | _,_ => ([],c0,([],s0)) end in
    (came ts,came tc,filter (fun a => match a with Show _ => true | _ => false end) tc,mux_next c,mux_next s) =
    (wrote tc,wrote ts,[Show [(1,Answered 200 (B "REF"));(3,Answered 200 (B "hello"))]],H2Finished,H2Read)) by (vm_compute; reflexivity).
  rewrite C, S, P in Q. injection Q as Q1 Q2 Q3 Q4 Q5. repeat split; try assumption.
  assert (I : In (Show [(1,Answered 200 (B "REF"));(3,Answered 200 (B "hello"))]) (filter (fun a => match a with Show _ => true | _ => false end) tc)) by (rewrite Q3; now left).
  exact (proj1 (proj1 (filter_In _ _ _) I)).
Qed.

(** DATA on a stream that was never opened: the server stops, and its last
    word is a GOAWAY with PROTOCOL_ERROR. *)
Definition unopened := HFH2Control.magic ++ octets_of (4,0,0,[])%Z ++ octets_of (0,0,1,[])%Z.
Theorem refused_with_goaway : exists s0 ts s c, mux_server = Some s0 /\ runs s0 ts s /\ came ts = unopened /\
  mux_next s = H2Broken (Refused State c) /\ exists w, wrote ts = w ++ octets_of (7,0,0,put32 0 ++ put32 1)%Z.
Proof.
  destruct mux_server as [s0|] eqn:S; [|vm_compute in S; discriminate].
  pose proof (turn_runs s0 9 unopened _ _ (R_open _)) as B. destruct (turn 9 unopened s0) as [v s] eqn:T.
  assert (Q : match mux_server with Some s0 => let (v,s) := turn 9 unopened s0 in (came v,mux_next s,skipn 18 (wrote v)) | None => ([],H2Read,[]) end =
    (unopened,H2Broken (Refused State ProtocolError),octets_of (7,0,0,put32 0 ++ put32 1)%Z)) by (vm_compute; reflexivity).
  rewrite S, T in Q. injection Q as Q1 Q2 Q3. exists s0,v,s. eexists.
  split; [reflexivity|]. split; [exact B|]. split; [exact Q1|]. split; [exact Q2|]. exists (firstn 18 (wrote v)).
  rewrite <- (firstn_skipn 18 (wrote v)) at 1. f_equal. exact Q3.
Qed.
