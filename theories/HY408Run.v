(** A joint timeout history with an optional in-flight request prefix. *)
From Stdlib Require Import List Bool Arith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Abnf Grammar Spec Mono Response RRole H1Ser
 HFContext HFUri HFOctets HFServerRead HFClientRead HFAssoc HFDuplex HFPersist
 HFSeq HFServerConn HFClientConn HFConn HFMulti HFMultiEx HFXRun HFXPairEx
 HYIdle HYTimeout.
Import ListNotations String.StringSyntax.

Definition start := [XcStart 0 query (ser query) 0; XcWrite (ser query)].
Definition idle := start ++ [XsTake 0 (Idled (B "GET")) 0 0 Halted true].
Definition intervening (x : bytes) := match x with [] => [] | _ => [XsArrive x] end.
Definition before x := idle ++ intervening x.
Definition generated x := before x ++ [XsAnswer 0 [packet] true].
Definition received x := (generated x ++ [XsWrite text]) ++ [XcArrive text].
Definition used x := received x ++ [XcRead 0 timeout 0 (length text) true MClosed].
Definition exec t := XRun cl2 origin_idle t (replay t).
Lemma extend t e : exec t -> XStep cl2 origin_idle (replay t) e (xapply e (replay t)) ->
  exec (t ++ [e]).
Proof. unfold exec. rewrite replay_snoc. intros R S. exact (XR_step _ _ _ _ _ _ R S). Qed.

Lemma initial : exec start.
Proof.
  change (exec (([] ++ [XcStart 0 query (ser query) 0]) ++ [XcWrite (ser query)])).
  apply extend; [apply extend; [constructor|]|].
  - apply (x_start _ _ cfresh sfresh query); try reflexivity.
    + apply fine; vm_compute; reflexivity.
    + exists []. reflexivity.
  - apply (x_write _ _ (fst (replay (firstn 1 start))) sfresh _ []);
      [left;reflexivity|reflexivity|exists []; reflexivity].
Qed.
Lemma marked : exec idle.
Proof.
  apply extend; [exact initial|].
  split; [|split; [reflexivity|repeat split; vm_compute; lia]].
  split; [|split; [exists (ser query);reflexivity|apply fin_same]].
  split; [reflexivity|]. split; [apply R1_idle; reflexivity|].
  apply E_idle; [reflexivity|exact I|].
  split; [intros m t v x S; destruct (blank_no_start _ [] _ _ eq_refl S)|left;split;discriminate].
Qed.

Lemma during x : Begins x (ser query) -> exec (before x).
Proof.
  intros P. destruct x as [|a x]; [exact marked|].
  apply extend; [exact marked|].
  apply (x_sarrive _ _ (fst (replay idle)) (snd (replay idle)));
    [reflexivity|discriminate|exact P].
Qed.

Lemma answered x : Begins x (ser query) -> exec (generated x).
Proof.
  intros P. apply extend; [now apply during|].
  assert (Wr : Wrote (B "GET") false [timeout] text false CClose)
    by exact (W_final _ _ _ _ _ timeout_text eq_refl ltac:(discriminate)).
  destruct x as [|a x]; split; [|split; [reflexivity|]| |split; [reflexivity|]].
  all: try solve [split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
    exists (Idled (B "GET")); split; [reflexivity|];
    exact (Cut_cons _ _ _ _ _ _ timeout_text (Cut_nil _))].
  all: split; [|split; [exact P|apply fin_same]];
    split; [reflexivity|]; split; [reflexivity|]; exists (Idled (B "GET")), CClose;
    split; [reflexivity|]; split; [exists timeout,false; split; [reflexivity|];
      split; [reflexivity|exact Wr]|]; split; [discriminate|]; split; [auto|];
    split; [auto|]; split; [intros _ _; vm_compute; reflexivity|]; split; discriminate.
Qed.

Lemma arrived x : Begins x (ser query) -> exec (received x).
Proof.
  intros P. apply extend; [apply extend; [now apply answered|]|].
  - destruct x; (split; [|split; [reflexivity|exists []; reflexivity]];
    split; [split; [exists []; reflexivity|auto]|split; [exact P|apply fin_same]]).
  - destruct x; (split; [|split; [reflexivity|exact I]]; split; [split; [reflexivity|discriminate]|
      split; [exists []; reflexivity|apply fin_same]]).
Qed.
Lemma filed x : Begins x (ser query) -> exec (used x).
Proof.
  intros P. apply extend; [now apply arrived|].
  assert (Cs : ClientSays RoleUA EOpen (B "GET") text (CRead timeout [] CClose)).
  { apply CS_read. rewrite <- (app_nil_r text).
    exact (Resp_mono _ rlenient (rprofile_le_lenient _) _ _ _ _ _ _ (proj2 (timeout_text false) [])). }
  destruct x; split; [|split; [reflexivity|]| |split; [reflexivity|]].
  all: try solve [split; [reflexivity|]; split; [reflexivity|]; split; [vm_compute;lia|];
    exists query,[]; split; reflexivity].
  all: split; [|split; [exists []; reflexivity|apply fin_same]];
    split; [left;reflexivity|]; exists query,[],CClose;
    split; [reflexivity|]; split; [exact Cs|]; split; reflexivity.
Qed.

Theorem two_times :
  exec (used []) /\ exec (used [x47]) /\
  at_cut (used []) 2 = [] /\ at_cut (used [x47]) 2 = [] /\
  unread (before []) = [] /\ unread (before [x47]) = [x47] /\
  ReqBegun Should (unread (before [x47])) /\
  c_wait (fst (replay (before [x47]))) = [query] /\
  ~ exec (start ++ [XsArrive [x47]; XsTake 0 (Idled (B "GET")) 0 0 Halted true]).
Proof.
  split; [apply filed; exists (ser query); reflexivity|].
  split; [apply filed; exists (tl (ser query)); reflexivity|].
  do 4 (split; [reflexivity|]). split; [split; discriminate|]. split; [reflexivity|].
  intros H. pose proof (proj1 (recover_idle _ _ (start ++ [XsArrive [x47]]) []
    _ 0 (B "GET") 0 0 Halted true H)) as B. discriminate.
Qed.

Theorem revised :
  exec (used []) /\ exec (received []) /\
  c_wait (fst (replay (received []))) = [query] /\
  c_in (fst (replay (received []))) = text /\
  c_got (fst (replay (received []))) = [] /\
  c_got (fst (replay (used []))) = [(0,timeout)] /\
  s_log (snd (replay (used []))) = [Idled (B "GET")] /\
  fields_ok Should now (Some format) false query (ri_rsp packet).
Proof.
  assert (P : Begins [] (ser query)) by (exists (ser query); reflexivity).
  split; [now apply filed|]. split; [now apply arrived|].
  do 5 (split; [reflexivity|]). exact revised_fields.
Qed.

(** Independent local filters. The server sees its log, the client its
    queue. Neither side consults the other side's interpretation. *)
Definition permitted (server client : bool) (a : list xev) (e : xev) :=
  match e with
  | XsAnswer i (_ :: _) _ =>
      match nth_error (s_log (snd (replay a))) i with
      | Some (Idled _) => negb server | _ => true end
  | XcRead _ r _ _ true _ =>
      negb (client && (length (c_wait (fst (replay a))) =? 1) && (rsp_status r =? 408))
  | _ => true end.
Fixpoint checks server client a t :=
  match t with
  | [] => true
  | e :: r => permitted server client a e && checks server client (a ++ [e]) r
  end.
Definition admitted server client t := exec t /\ checks server client [] t = true.
Theorem matrix server client :
  (admitted server client (used []) <-> server = false /\ client = false) /\
  (admitted server client (received []) <-> server = false).
Proof.
  destruct revised as (U & R & _). unfold admitted.
  change ((exec (used []) /\ (negb server && (negb (client && true && true) && true)) = true
    <-> server = false /\ client = false) /\
    (exec (received []) /\ (negb server && true) = true <-> server = false)).
  destruct server,client; intuition discriminate.
Qed.

(** The timer starts at 0. Samples are indexed by event, in this connection.
    The civil clock is used for Date, the monotonic clock for expiry. *)
Definition tick (n : nat) := match n with 0 => 0 | 1 => 1 | _ => 30 end.
Definition timeout_policy (elapsed : nat) (s : sconn) :=
  if (30 <=? elapsed) && blank (s_in s) then
    match nth_error (s_log s) (s_done s) with
    | Some (Idled _) => Some packet
    | _ => None end
  else None.
Definition decision_at t k := timeout_policy (tick k) (snd (replay (firstn k t))).
Theorem timer :
  tick 2 >= 30 /\ at_cut (used []) 2 = [] /\
  decision_at (used []) 3 = Some packet /\
  nth_error (used []) 3 = Some (XsAnswer 0 [packet] true) /\
  decision_at (used [x47]) 4 = None /\
  nth_error (used [x47]) 4 = Some (XsAnswer 0 [packet] true) /\
  timeout_policy 29 (snd (replay idle)) = None.
Proof. split; [apply Nat.le_refl|]. repeat split. Qed.
Theorem local_blank x : blank x = true ->
  exists m, Reads1 false no_limits Should Reading x (Some (Idled m)) Halted x /\
    HFServerConn.Ends origin_idle EOpen x (Idled m) Halted true.
Proof.
  intros B. destruct (answers_for x) as [m A]. exists m.
  split; [now apply R1_idle|exact (E_idle origin_idle EOpen x m B I A)].
Qed.
