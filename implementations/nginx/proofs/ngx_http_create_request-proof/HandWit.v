(** * The two hand-over paths run (IV235, IV238)

    In the program of [InitWit] there are two requests that end, on one
    connection: [w_req] with its input in the connection's own buffer, and
    [w_req2] with its input in a large buffer, the first of two in
    [hc->busy].  Both buffers hold CR LF, consumed, and [GET /].

    [ngx_http_free_request], [ngx_handle_read_event] and
    [ngx_event_del_timer] are functions that return and write nothing;
    [ngx_http_close_connection] leaves a mark.  So the contracts [Callees]
    can be met, [KeepEntry] holds of an initial memory in both cases, and
    the call returns, not through [ngx_http_close_connection]: [HandRun] is
    not empty
    ([hand_paths], [hand_run]).

    A model program, not nginx. *)

From Stdlib Require Import String List ZArith Lia.
From compcert Require Import Coqlib Maps Integers Values AST Memdata Memory Events Globalenvs.
From compcert Require Import Ctypes Cop Clight Clightdefs.
From NginxFV Require Import ngx_http_create_request_extract ClightDet RunTo ReqMem ClightExec InitRun CreateRun Cells KeepRun Handoff InitWit.
Import ListNotations.
Local Open Scope Z_scope.

Definition fd_free := Internal f_free.
Definition fd_rdev := Internal f_rdev.
Definition fd_timer := Internal f_timer.
Definition fd_close := Internal f_close.

Lemma frame_refl own lost fp m : Frame own lost fp m m.
Proof. intros x O _. split; [exact O|apply Mem.unchanged_on_refl]. Qed.

Ltac enter_ := let e := fresh "e" in let le := fresh "le" in let m1 := fresh "m1" in let En := fresh "En" in
  apply p_entry; intros e le m1 En; inv En; match goal with H : alloc_variables _ _ _ _ _ _ |- _ => inv H end.
Lemma free_same args m v m' : returns wge fd_free args m v m' -> m' = m.
Proof.
  intros (K & CK & R). revert v m' R. apply (posted wge K (fun v m' => m' = m) (Callstate fd_free args K m)); intros TR. enter_.
  apply p_return0. rewrite is_call_same by exact CK. apply p_ret. reflexivity.
Qed.
Lemma timer_same args m v m' : returns wge fd_timer args m v m' -> m' = m.
Proof.
  intros (K & CK & R). revert v m' R. apply (posted wge K (fun v m' => m' = m) (Callstate fd_timer args K m)); intros TR. enter_.
  apply p_return0. rewrite is_call_same by exact CK. apply p_ret. reflexivity.
Qed.
Lemma rdev_same args m v m' : returns wge fd_rdev args m v m' -> m' = m.
Proof.
  intros (K & CK & R). revert v m' R. apply (posted wge K (fun v m' => m' = m) (Callstate fd_rdev args K m)); intros TR. enter_.
  apply p_return. intros v2 v _ _. rewrite is_call_same by exact CK. apply p_ret. reflexivity.
Qed.

Definition bclosed := Eval vm_compute in blk _w_closed.
Lemma empty_rep m : Rep m (mkA [] [] []).
Proof. split; constructor. Qed.
Lemma close_marks args m v m' : returns wge fd_close args m v m' -> Mem.load Mint64 m' bclosed 0 = Some (Vlong Int64.one).
Proof.
  intros (K & CK & R). revert v m' R. apply (posted wge K (fun v m' => Mem.load Mint64 m' bclosed 0 = Some (Vlong Int64.one)) (Callstate fd_close args K m)); intros TR. enter_.
  cbn [fn_body f_close]. apply p_seq, p_assign. intros b o bf v2 v m2 El Ev C As.
  assert (L := lvalue_det _ _ _ _ _ _ _ _ _ _ _ El (proj2 (ev_sound wge _ _ _ (empty_rep _) (Evar _w_closed tulong)) bclosed Ptrofs.zero Full ltac:(vm_compute; reflexivity))).
  destruct L as (-> & -> & ->). inv Ev; [|match goal with H : eval_lvalue _ _ _ _ _ _ _ _ |- _ => inv H end]. vm_compute in C. injection C as <-. inv As.
  match goal with H : access_mode _ = By_value _ |- _ => injection H as <- end. match goal with H : Mem.storev _ _ _ _ = Some _ |- _ => rename H into S end. unfold Mem.storev in S.
  destruct (zle _ _); [|discriminate S]. change (Ptrofs.unsigned Ptrofs.zero) with 0 in S.
  apply p_skip, p_return0. cbn [call_cont]. rewrite is_call_same by exact CK. apply p_ret. exact (Mem.load_store_same _ _ _ _ _ _ S).
Qed.

Lemma wit_callees : Callees wge w_ready w_own fd_free fd_rdev fd_timer fd_close.
Proof.
  split.
  1-5, 7: match goal with |- fn_at _ ?i _ => exists (blk i) end; split; vm_compute; reflexivity.
  - exists (blk _ngx_http_process_request_line). vm_compute. reflexivity.
  - intros m r c lg cx v m' Rd _ _ _ _ _ _ _ R. apply free_same in R. subst m'. split; [exact Rd|apply frame_refl].
  - intros m rev v m' Rd _ R. apply rdev_same in R. subst m'. split; [exact Rd|apply frame_refl].
  - intros m c rev wev v m' _ _ _ R. apply timer_same in R. subst m'. apply frame_refl.
Qed.

(** ** The two states *)

Definition at_blk (i : ident) : val := Vptr (blk i) Ptrofs.zero.
Definition bbytes := Eval vm_compute in blk _w_bytes.
Definition blbytes := Eval vm_compute in blk _w_lbytes.
Definition n_own : Names := Eval vm_compute in
  mkNames (at_blk _w_req) conn the_log the_lctx (at_blk _w_buf) (at_blk _w_buf) (at_blk _w_hc) (at_blk _w_rev) (at_blk _w_wev) (at_blk _ngx_posted_events) (at_blk _w_pool) (blk _ngx_posted_events) [].
Definition n_large : Names := Eval vm_compute in
  mkNames (at_blk _w_req2) conn the_log the_lctx (at_blk _w_lbuf) (at_blk _w_buf) (at_blk _w_hc2) (at_blk _w_rev) (at_blk _w_wev) (at_blk _ngx_posted_events) (at_blk _w_pool) (blk _ngx_posted_events) [].
Definition chain : list (val * val) := Eval vm_compute in [(at_blk _w_link1, at_blk _w_lbuf); (at_blk _w_link2, at_blk _w_buf1)].
Definition others : list cell := Eval cbv [chain nth snd] in [(rg (snd (nth 1 chain (Vundef, Vundef))) 80, [])].

Ltac apart_ := let b := fresh in let z := fresh in let X := fresh in let Y := fresh in intros b z [X _] [Y _]; pose proof (eq_trans (eq_sym X) Y) as D; discriminate D.
Ltac dj_ := unfold Dj; cbn [ws0 c_head c_old c_buf c_rest c_facts app map fst snd exl todo vis others nx chain]; repeat (apply FOP_cons; [repeat (apply Forall_cons; [apart_|]); apply Forall_nil|]); apply FOP_nil.
Ltac fits_ := unfold fits_in; vm_compute; discriminate.
Ltac cell_ M := split; [split; discriminate|]; cbn [snd fst];
  repeat (apply Forall_cons; [split; [lia|]; split; [cbn; lia|]; eexists; split; [apply (reads _ _ _ _ _ M); vm_compute; reflexivity|reflexivity]|]); apply Forall_nil.
Lemma start_ready m : Genv.init_mem wprog = Some m -> w_ready m.
Proof. intros M. exact (en_ready _ _ _ _ _ _ (wit_entry _ M)). Qed.

Lemma keep_own m : Genv.init_mem wprog = Some m -> KeepEntry wge w_ready w_own m (n_r n_own) conn (n_rev n_own) in_w 2.
Proof.
  intros M. split; [|cbn; lia|repeat constructor; lia].
  exists n_own, bbytes, Ptrofs.zero, (Ptrofs.repr 2), (Ptrofs.repr 7), Vnullptr, [], []. do 3 (split; [reflexivity|]).
  split; [split; fits_|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [apply P_own; reflexivity|]. split; [left; reflexivity|].
  split; [dj_|]. split; [exact (start_ready _ M)|].
  cbn [ws0 c_head c_old c_buf c_rest c_facts app map in_w bytes_from]. repeat (apply Forall_cons; [cell_ M|]). apply Forall_nil.
Qed.

Lemma keep_large m : Genv.init_mem wprog = Some m -> KeepEntry wge w_ready w_own m (n_r n_large) conn (n_rev n_large) in_w 2.
Proof.
  intros M. split; [|cbn; lia|repeat constructor; lia].
  exists n_large, blbytes, Ptrofs.zero, (Ptrofs.repr 2), (Ptrofs.repr 7), (nx chain), (exl n_large others [] [] chain), others. do 3 (split; [reflexivity|]).
  split; [split; fits_|]. split; [vm_compute; reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  split.
  { apply P_large; [| |discriminate|fits_].
    - intros p [<-|[<-|[]]]; (split; [fits_|]); [left; reflexivity|right]. split; [discriminate|]. split; [fits_|]. left. reflexivity.
    - apply (S_no n_large chain chain [] (at_blk _w_link1) [nth 1 chain (Vundef, Vundef)]); [vm_compute; reflexivity|]. intros p [<-|[]]. discriminate. }
  split; [left; reflexivity|]. split; [dj_|]. split; [exact (start_ready _ M)|].
  cbn [ws0 c_head c_old c_buf c_rest c_facts app map in_w bytes_from exl vis todo others nx chain]. repeat (apply Forall_cons; [cell_ M|]). apply Forall_nil.
Qed.

(** ** The runs *)

Definition open_ (r : option (val * amem)) : option val := match r with Some (_, a) => aload a Mint64 bclosed 0 | None => None end.
Lemma run_own : open_ (run wge 400 f_ngx_http_set_keepalive [n_r n_own] amem0) = Some (Vlong Int64.zero).
Proof. vm_compute. reflexivity. Qed.
Lemma run_large : open_ (run wge 400 f_ngx_http_set_keepalive [n_r n_large] amem0) = Some (Vlong Int64.zero).
Proof. vm_compute. reflexivity. Qed.

(** The run from the request of [n]: the state at the call, the call, what
    the next request reads. *)
Definition Ran (n : Names) : Prop :=
  exists m l v m', Genv.init_mem wprog = Some m /\ KeepEntry wge w_ready w_own m (n_r n) conn (n_rev n) in_w 2 /\
    execution wge (Internal f_ngx_http_set_keepalive) [n_r n] m l v m' /\ ~ Closes wge fd_close conn l m' /\
    NextEntry wge m' (n_rev n) [71; 69; 84; 32; 47] SI.new_request.

Lemma ran n : open_ (run wge 400 f_ngx_http_set_keepalive [n_r n] amem0) = Some (Vlong Int64.zero) ->
  (forall m, Genv.init_mem wprog = Some m -> KeepEntry wge w_ready w_own m (n_r n) conn (n_rev n) in_w 2) -> Ran n.
Proof.
  intros G KE. destruct init_exists as [m M]. destruct (run _ _ _ _ _) as [[v a']|] eqn:R; [|discriminate G]. cbn [open_] in G.
  destruct (run_returns _ _ _ _ _ _ _ _ (init_rep _ M) R) as (m' & R' & Rt). apply returns_execution in Rt. destruct Rt as [l Rt]. specialize (KE _ M).
  assert (N : ~ Closes wge fd_close conn l m').
  { intros (K1 & m1 & v1 & CK & C). apply ran_ret in C. pose proof (close_marks _ _ _ _ (ex_intro _ K1 (conj CK C))) as C'. clear C. rename C' into C. pose proof (aload_sound _ _ _ _ _ _ R' G) as Z0. rewrite C in Z0. discriminate Z0. }
  exists m, l, v, m'. split; [exact M|]. split; [exact KE|]. split; [exact Rt|]. split; [exact N|].
  destruct (keep_handoff _ _ _ _ _ _ _ _ _ slot_alloc _ _ _ _ _ _ _ _ _ wit_unit wit_callees KE Rt) as [C|X]; [destruct (N C)|exact X].
Qed.

(** Both paths: the connection's own buffer, and a large one. *)
Theorem hand_paths : n_b n_own = n_cb n_own /\ Ran n_own /\ n_b n_large <> n_cb n_large /\ Ran n_large.
Proof.
  split; [reflexivity|]. split; [exact (ran n_own run_own keep_own)|]. split; [discriminate|exact (ran n_large run_large keep_large)].
Qed.

(** So [HandRun] is not empty. *)
Theorem hand_run : HandRun wge (SH.mkHand in_w 2 [71; 69; 84; 32; 47] SI.new_request).
Proof.
  destruct (ran n_own run_own keep_own) as (m & l & v & m' & _ & KE & Rt & N & X).
  exists fd_create, fd_palloc, fd_pcalloc, fd_destroy, fd_free, fd_rdev, fd_timer, fd_close, slot_alloc, m, (n_r n_own), conn, (n_rev n_own), l, v, m'.
  split; [exact wit_unit|]. split; [exact wit_callees|]. split; [exact KE|]. split; [exact Rt|]. split; [exact N|]. exact X.
Qed.
