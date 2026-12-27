(** Persistent exchanges. The transport may cut or coalesce the two TCP
    streams independently, including across message boundaries. Each request
    can itself take an arbitrary finite sequence of writes. *)
From Stdlib Require Import Strings.String List Bool Arith Lia.
From FvHttp Require Import RefLife RefClient RefAdequacy HFExact HFConn RefJoint.
Import ListNotations.

(** [domain] includes the application's early-rejection path. For a batch
    that must receive an echo for *every* request, exclude that path. *)
Definition ordinary (q : request) :=
  exists m t h b, q = fixed m t h b /\ domain m t h b /\
    bytes_eqb t (String.list_byte_of_string "/early") = false.
Definition result q := echo false (echo_body q).
Definition queries qs := concat (map ser qs).
Definition replies qs := concat (map (fun q => rser (result q)) qs).

Lemma ordinary_exists b :
  ordinary (fixed (String.list_byte_of_string "POST") (String.list_byte_of_string "/")
    (String.list_byte_of_string "a") b).
Proof. do 4 eexists. split; [reflexivity|]. split; [apply arbitrary_body|reflexivity]. Qed.

Lemma ordinary_read q z : ordinary q ->
    server_says reader EOpen (ser q ++ z) = SRead q z false.
Proof.
  intros (m & t & h & b & -> & (O & C & _) & _).
  unfold server_says. now rewrite (persistent_read _ _ O C eq_refl).
Qed.

Lemma ordinary_response q z : ordinary q ->
    client_says RoleUA EOpen (req_method q) (rser (result q) ++ z) =
    CRead (result q) z CKeep.
Proof.
  intros (m & t & h & b & -> & D & _). exact (response_progress _ _ _ _ _ D).
Qed.

Lemma ordinary_drive q z : ordinary q ->
    drive EOpen (ser q ++ z) None = Push (rser (result q)) (Again z None).
Proof.
  intros (m & t & h & b & -> & D & _). now apply pipeline_progress.
Qed.

(** A complete header in a proper prefix is the header of this request.
    Thus neither an early final nor a 100 is chosen in this domain. *)
Lemma quiet_prefix q x y z : ordinary q -> x ++ y = ser q ++ z ->
    on_wait x None = Pull.
Proof.
  intros (m & t & h & b & -> & (O & NC & _ ) & T) E.
  unfold on_wait,early_reply. destruct (preview x) as [a|] eqn:P; [|reflexivity].
  destruct (preview_sound _ _ P) as [H _].
  destruct (head_of_more _ _ y H) as (w & A & _). rewrite E in A.
  pose proof (ser_roundtrip _ z O) as Q.
  assert (F : req_fields a = req_fields (fixed m t h b)).
  { inversion Q; subst; cbn [req_fields]. eapply head_exact; eassumption. }
  assert (L : req_target a = t /\ req_method a = m).
  { inversion Q as [? ? ? ? ? ? ? ? ? ? ? ? K _ _ _ _ _ _]; subst.
    destruct (head_one _ _ _ _ _ _ _ _ A (head_strict_lenient _ _ _ _ K)) as (J & _).
    split; congruence. }
  destruct L as [L N]. unfold connect_payload. rewrite N,NC. cbn [andb]. rewrite L,T. unfold expects_continue. rewrite F. reflexivity.
Qed.

Lemma request_front q x y z : ordinary q -> x ++ y = ser q ++ z ->
    (drive EOpen x None = Pull /\ y <> []) \/
    exists rest, drive EOpen x None = Push (rser (result q)) (Again rest None) /\
      rest ++ y = z.
Proof.
  intros D E. pose proof (ordinary_read q z D) as A. rewrite <- E in A.
  destruct (server_says reader EOpen x) eqn:F.
  all: try (rewrite (server_early _ _ _ _ ltac:(rewrite F; discriminate)), F in A).
  - right. cbn [later] in A. injection A as -> <- ->. exists rest.
    split; [|reflexivity]. rewrite app_assoc in E. apply app_inv_tail in E.
    rewrite E. now apply ordinary_drive.
  - discriminate.
  - left. split.
    + unfold drive,server. rewrite F. exact (quiet_prefix q x y z D E).
    + intros ->. rewrite app_nil_r, F in A. discriminate.
  - discriminate.
Qed.

Lemma response_front q x y z : ordinary q -> x ++ y = rser (result q) ++ z ->
    (client_says RoleUA EOpen (req_method q) x = CWait /\ y <> []) \/
    exists rest, client_says RoleUA EOpen (req_method q) x = CRead (result q) rest CKeep /\
      rest ++ y = z.
Proof.
  intros D E. pose proof (ordinary_response q z D) as A. rewrite <- E in A.
  destruct (client_says RoleUA EOpen (req_method q) x) eqn:F.
  all: try (rewrite (client_early _ _ _ _ _ ltac:(rewrite F; discriminate)), F in A).
  all: try discriminate.
  - right. cbn [clater] in A. injection A as -> <- ->. eauto.
  - left. split; [reflexivity|]. intros ->. rewrite app_nil_r,F in A. discriminate.
Qed.

(** [budget] counts actual reads and complete server writes. Terminal
    success requires both an empty residual and no outstanding pieces.
    No message count is passed to the server, nor are message boundaries
    used to cut transport reads. *)
Fixpoint serve_batch (budget : nat) (x : bytes) (pieces : list bytes) : option bytes :=
  match budget with
  | 0 => match x,pieces with [],[] => Some [] | _,_ => None end
  | S n =>
    match drive EOpen x None with
    | Pull => match pieces with [] => None | p :: ps => serve_batch n (x ++ p) ps end
    | Push w (Again z None) => option_map (app w) (serve_batch n z pieces)
    | _ => None
    end
  end.

Theorem batch_server qs pieces x : Forall ordinary qs ->
  x ++ concat pieces = queries qs ->
  serve_batch (length qs + length pieces) x pieces = Some (replies qs).
Proof.
  remember (length qs + length pieces) as n. revert qs pieces x Heqn.
  induction n as [|n IH]; intros qs pieces x N H E.
  - destruct qs,pieces; cbn [length] in N; try lia. cbn [concat] in E.
    rewrite app_nil_r in E. subst x. reflexivity.
  - destruct qs as [|q qs].
    + destruct pieces as [|p ps]; [discriminate|].
      apply app_eq_nil in E as [-> Y]. cbn [concat] in Y. apply app_eq_nil in Y as [-> Y].
      cbn [serve_batch]. change (drive EOpen [] None) with Pull.
      apply (IH [] ps []); [cbn [length] in *; lia|constructor|exact Y].
    + inversion H as [|? ? D Ds]; subst.
      change (x ++ concat pieces = ser q ++ queries qs) in E.
      destruct (request_front _ _ _ _ D E) as [[P Y]|(z & P & Z)].
      * destruct pieces as [|p ps]; [contradiction|].
        cbn [serve_batch]. rewrite P.
        apply (IH (q :: qs) ps (x ++ p)); [cbn [length] in *; lia|exact H|].
        rewrite <- app_assoc. exact E.
      * cbn [serve_batch]. rewrite P, (IH qs pieces z ltac:(cbn [length] in *; lia) Ds Z).
        reflexivity.
Qed.

Lemma serve_run n x pieces w a o : Running a EOpen x o None ->
  serve_batch n x pieces = Some w ->
  Running (a ++ concat pieces) EOpen [] (o ++ w) None.
Proof.
  revert x pieces w a o. induction n as [|n IH]; intros x pieces w a o R E.
  - destruct x,pieces; try discriminate. injection E as <-. cbn [concat]. now rewrite !app_nil_r.
  - cbn [serve_batch] in E.
    destruct (drive EOpen x None) as [|v [z p| |]|] eqn:D; try discriminate.
    + destruct pieces as [|p ps]; try discriminate.
      cbn [concat]. rewrite app_assoc. eapply IH; [exact (Arrive _ _ _ _ p R D)|exact E].
    + destruct p; try discriminate.
      destruct (serve_batch n z pieces) as [w'|] eqn:W; try discriminate.
      injection E as <-. rewrite app_assoc. eapply IH; [exact (Flush _ _ _ _ _ _ _ _ R D)|exact W].
Qed.

Definition open_conn a x sent wait got out left :=
  mkCconn a x EOpen sent wait got out left MSend.
Definition writes (ps : list bytes) := map (fun p => Sent (length p)) ps.
Definition starts qs plans :=
  flat_map (fun pair => Start (ser (fst pair)) :: writes (snd pair)) (combine qs plans).

Lemma write_all ps sent wait out :
  fold_left client (writes ps) (open_conn [] [] sent wait [] out (concat ps)) =
  open_conn [] [] sent wait [] (out ++ concat ps) [].
Proof.
  revert out. induction ps as [|p ps IH]; intros out.
  - cbn [concat]. rewrite app_nil_r. reflexivity.
  - cbn [writes map fold_left concat]. unfold client at 2. cbn [open_conn c_mode c_all c_in c_end c_sent c_wait c_got c_out c_left].
    rewrite firstn_app,skipn_app,firstn_all,skipn_all,Nat.sub_diag.
    cbn [skipn firstn app]. rewrite app_nil_r, app_assoc. apply IH.
Qed.

Lemma ordinary_checked q : ordinary q -> check_q (ser q) = Some q /\ says_close (req_fields q) = false.
Proof.
  intros (m & t & h & b & -> & (O & _) & _). split; [now apply checked_fixed|reflexivity].
Qed.

Theorem batch_send qs plans sent wait out :
  Forall ordinary qs ->
  Forall2 (fun q ps => ser q = concat ps) qs plans ->
  fold_left client (starts qs plans) (open_conn [] [] sent wait [] out []) =
  open_conn [] [] (sent ++ qs) (wait ++ qs) [] (out ++ queries qs) [].
Proof.
  intros D P. revert D sent wait out.
  induction P as [|q ps qs plans F _ IH]; intros D sent wait out.
  - change (queries []) with (@nil byte). rewrite !app_nil_r. reflexivity.
  - inversion D as [|? ? O Os]; subst.
    destruct (ordinary_checked q O) as [Q C].
    assert (A : client (open_conn [] [] sent wait [] out []) (Start (ser q)) =
      open_conn [] [] (sent ++ [q]) (wait ++ [q]) [] out (ser q)).
    { unfold client. destruct wait; cbn [ready open_conn c_mode c_left c_end c_in c_wait];
      rewrite Q; unfold enqueue; rewrite C; reflexivity. }
    change (starts (q :: qs) (ps :: plans)) with (Start (ser q) :: (writes ps ++ starts qs plans)).
    cbn [fold_left]. rewrite A,fold_left_app,F,write_all,IH by exact Os.
    change (queries (q :: qs)) with (ser q ++ queries qs).
    rewrite F, !app_assoc. now rewrite <- (app_assoc sent [q]), <- (app_assoc wait [q]).
Qed.

(** The TCP adapter polls after each arrival and after each read. It asks
    for the next piece only when no response has been delivered. This
    finite scheduler records those very actions for [fold_left client]. *)
Fixpoint polls (budget : nat) (k : cconn) (pieces : list bytes) : list client_event :=
  match budget, c_wait k with
  | 0, _ | _, [] => []
  | S n, _ :: _ =>
    let k' := client k Poll in
    Poll :: (if Nat.eqb (length (c_got k')) (length (c_got k)) then
      match pieces with [] => [] | p :: ps => Input p :: polls n (client k' (Input p)) ps end
      else polls n k' pieces)
  end.

Fixpoint received i qs :=
  match qs with [] => [] | q :: tl => (i,result q) :: received (S i) tl end.

Lemma ordinary_poll a x sent q qs got out z : ordinary q ->
  client_says RoleUA EOpen (req_method q) x = CRead (result q) z CKeep ->
  client (open_conn a x sent (q :: qs) got out []) Poll =
    open_conn a z sent qs (got ++ [(length sent - length (q :: qs),result q)]) out [].
Proof.
  intros D R. destruct (ordinary_checked _ D) as [_ C].
  unfold client,poll. cbn [open_conn c_mode c_wait c_end c_in].
  rewrite R. unfold answer,after_final,is_final. rewrite C. destruct (offers_upgrade q); reflexivity.
Qed.

Theorem batch_receive sent out qs pieces a x got :
  Forall ordinary qs -> length qs <= length sent -> x ++ concat pieces = replies qs ->
  let k := open_conn a x sent qs got out [] in
  fold_left client (polls (length qs + length pieces) k pieces) k =
    open_conn (a ++ concat pieces) [] sent []
      (got ++ received (length sent - length qs) qs) out [].
Proof.
  remember (length qs + length pieces) as n.
  revert qs pieces a x got Heqn.
  induction n as [|n IH]; intros qs pieces a x got N D L E.
  all: destruct qs as [|q qs].
  1,3: apply app_eq_nil in E as [-> Y]; rewrite Y,!app_nil_r;
    cbn [received]; reflexivity.
  - cbn [length] in N; lia.
  - inversion D as [|? ? O Os]; subst.
    change (x ++ concat pieces = rser (result q) ++ replies qs) in E.
    cbv zeta. cbn [polls c_wait open_conn].
    destruct (response_front _ _ _ _ O E) as [[R Y]|(z & R & Z)].
    + destruct pieces as [|p ps]; [contradiction|].
      assert (K : client (open_conn a x sent (q :: qs) got out []) Poll =
                  open_conn a x sent (q :: qs) got out []).
      { unfold client,poll. cbn [open_conn c_mode c_wait c_end c_in]. now rewrite R. }
      rewrite K,Nat.eqb_refl. cbn [fold_left]. rewrite K.
      cbn [concat]. rewrite app_assoc.
      apply (IH (q :: qs) ps (a ++ p) (x ++ p) got); try assumption.
      * cbn [length] in *; lia.
      * rewrite <- app_assoc. exact E.
    + pose proof (ordinary_poll a x sent q qs got out z O R) as K.
      rewrite K. cbn [open_conn c_got]. rewrite length_app.
      assert (B : Nat.eqb (length got + length [(length sent - length (q :: qs),result q)]) (length got) = false) by (apply Nat.eqb_neq; cbn [length]; lia).
      rewrite B. cbn [fold_left]. rewrite K.
      pose proof (IH qs pieces a z (got ++ [(length sent - length (q :: qs),result q)])
        ltac:(cbn [length] in *; lia) Os ltac:(cbn [length] in *; lia) Z) as I.
      cbv zeta in I. rewrite I. rewrite <- app_assoc.
      replace (length sent - length qs) with (S (length sent - length (q :: qs))) by
        (cbn [length] in *; lia).
      reflexivity.
Qed.

Definition batch_events qs plans inbound :=
  let first := starts qs plans in
  let sent := fold_left client first cfresh in
  first ++ polls (length qs + length inbound) sent inbound.

(** Both streams and the local request writes have arbitrary independent
    partitions. No assumption is made about any parser, server decision,
    client state, response ownership or retry count. *)
Theorem persistent_pipeline qs plans upstream downstream :
  Forall ordinary qs ->
  Forall2 (fun q ps => ser q = concat ps) qs plans ->
  concat upstream = queries qs -> concat downstream = replies qs ->
  let k := fold_left client (batch_events qs plans downstream) cfresh in
  serve_batch (length qs + length upstream) [] upstream = Some (replies qs) /\
  Running (queries qs) EOpen [] (replies qs) None /\
  KRun ua cfresh k /\ c_sent k = qs /\ c_out k = queries qs /\
  c_all k = replies qs /\ c_in k = [] /\ c_wait k = [] /\
  c_got k = received 0 qs /\ ready k = true.
Proof.
  intros H P U D k.
  pose proof (batch_server qs upstream [] H U) as S.
  split; [exact S|]. split.
  - pose proof (serve_run _ _ _ _ _ _ Fresh S) as R. rewrite U in R. exact R.
  - split; [apply client_sound|].
    unfold k,batch_events. rewrite fold_left_app.
    pose proof (batch_send qs plans [] [] [] H P) as A.
    change (open_conn [] [] [] [] [] [] []) with cfresh in A.
    rewrite A. cbn [app].
    pose proof (batch_receive qs (queries qs) qs downstream [] [] [] H (le_n _) D) as R.
    match goal with |- c_sent ?final = _ /\ _ =>
      assert (F : final = open_conn (concat downstream) [] qs [] (received 0 qs) (queries qs) [])
        by (cbv zeta in R; rewrite Nat.sub_diag in R; exact R) end.
    rewrite F,D. repeat split; reflexivity.
Qed.

Corollary batch_server_sound qs upstream :
  Forall ordinary qs -> concat upstream = queries qs ->
  exists s, SRun origin sfresh s /\ s_all s = queries qs /\
    s_in s = [] /\ s_end s = EOpen /\ s_out s = replies qs.
Proof.
  intros H U. pose proof (batch_server qs upstream [] H U) as S.
  pose proof (serve_run _ _ _ _ _ _ Fresh S) as R. rewrite U in R.
  exact (server_execution _ _ _ _ _ R).
Qed.

(** Each query in the domain can also be generated by the production
    builder. This property is independent of the transport partition. *)
Theorem batch_construct qs : Forall ordinary qs ->
  Forall (fun q => exists m t h b n, q = fixed m t h b /\
    build m t h b false false false = Some (ser q,n)) qs.
Proof.
  induction 1 as [|q qs O _ IH]; constructor; [|exact IH].
  destruct O as (m & t & h & b & -> & D & _).
  destruct (construct_progress _ _ _ _ D) as (n & B & _).
  exists m,t,h,b,n. auto.
Qed.

(** A concrete coupled schedule. All client writes complete first, then
    the server consumes the upstream pieces and emits each reply as it
    becomes available, then the client drains the downstream pieces. *)
Lemma start_joint qs plans k a e o b : Duplex k a e o b ->
  Duplex (fold_left client (starts qs plans) k) a e o b.
Proof.
  revert plans k. induction qs as [|q qs IH]; intros [|ps plans] k J; try exact J.
  change (starts (q :: qs) (ps :: plans)) with (Start (ser q) :: (writes ps ++ starts qs plans)).
  cbn [fold_left]. rewrite fold_left_app. apply IH.
  assert (K : Duplex (client k (Start (ser q))) a e o b) by (apply Peer; [exact J|exact I]).
  generalize (client k (Start (ser q))) K. clear K.
  induction ps as [|p ps H]; intros t T; [exact T|]. apply H. apply Peer; [exact T|exact I].
Qed.

Lemma serve_joint n x pieces w k a o : Duplex k a EOpen o (Await x None) ->
  c_out k = a ++ concat pieces ->
  serve_batch n x pieces = Some w ->
  Duplex k (a ++ concat pieces) EOpen (o ++ w) (Await [] None).
Proof.
  revert x pieces w a o. induction n as [|n IH]; intros x pieces w a o R U E.
  - destruct x,pieces; try discriminate. injection E as <-. cbn [concat]. now rewrite !app_nil_r.
  - cbn [serve_batch] in E.
    destruct (drive EOpen x None) as [|v [z p| |]|] eqn:D; try discriminate.
    + destruct pieces as [|p ps]; try discriminate.
      cbn [concat] in U |- *. rewrite app_assoc in U |- *.
      eapply IH; [eapply BytesIn; [exact R|exact D|eexists; exact U]|exact U|exact E].
    + destruct p; try discriminate.
      destruct (serve_batch n z pieces) as [w'|] eqn:W; try discriminate.
      injection E as <-. rewrite app_assoc. eapply IH; [|exact U|exact W].
      apply Resume, BytesOut. rewrite app_nil_r. eapply Emit; eassumption.
Qed.

Lemma poll_transport k : c_all (client k Poll) = c_all k /\ c_end (client k Poll) = c_end k.
Proof.
  unfold client,poll. destruct (c_mode k); try (split; reflexivity).
  all: destruct (c_wait k); [split; reflexivity|destruct (client_says _ _ _ _); split; reflexivity].
Qed.

Lemma polls_quiet n : forall k ys, Forall (fun ev => ev <> Abort) (polls n k ys).
Proof.
  induction n as [|n IH]; intros k ys; [constructor|]. cbn [polls].
  destruct (c_wait k); [constructor|]. constructor; [discriminate|].
  destruct (Nat.eqb _ _); [|apply IH]. destruct ys; [constructor|].
  constructor; [discriminate|apply IH].
Qed.

Lemma poll_joint n k ys a e o b : Duplex k a e o b ->
  c_end k = EOpen -> o = c_all k ++ concat ys ->
  Duplex (fold_left client (polls n k ys) k) a e o b.
Proof.
  revert k ys. induction n as [|n IH]; intros k ys J K O; [exact J|].
  cbn [polls]. destruct (c_wait k); [exact J|].
  pose proof (Peer _ _ _ _ _ Poll J I) as P.
  destruct (poll_transport k) as [A E]. rewrite <- A in O. rewrite K in E.
  destruct (Nat.eqb _ _); [|exact (IH _ _ P E O)].
  destruct ys as [|y ys]; [exact P|].
  cbn [concat] in O. rewrite app_assoc in O.
  assert (IY : Duplex (client (client k Poll) (Input y)) a e o b).
  { apply Peer; [exact P|exists (concat ys); exact O]. }
  cbn [fold_left]. remember (client k Poll) as k' eqn:M. clear M.
  destruct (c_mode k') eqn:C.
  1,2: apply IH; [exact IY|unfold client; rewrite C,E; reflexivity|unfold client; rewrite C,E; exact O].
  all: assert (L : forall events, Forall (fun ev => ev <> Abort) events -> fold_left client events k' = k')
      by (induction events as [|ev evs H]; [reflexivity|]; intros Q; inversion Q; subst; cbn [fold_left];
          replace (client k' ev) with k' by (unfold client; rewrite C; destruct ev; congruence); auto).
  all: assert (Y : client k' (Input y) = k') by (unfold client; rewrite C; reflexivity).
  all: rewrite Y,L by apply polls_quiet; exact P.
Qed.

Theorem run_pipeline qs plans upstream downstream :
  Forall ordinary qs ->
  Forall2 (fun q ps => ser q = concat ps) qs plans ->
  concat upstream = queries qs -> concat downstream = replies qs ->
  let k := fold_left client (batch_events qs plans downstream) cfresh in
  Duplex k (queries qs) EOpen (replies qs) (Await [] None).
Proof.
  intros H P U D. unfold batch_events. cbv zeta. rewrite fold_left_app.
  pose proof (batch_send qs plans [] [] [] H P) as A.
  change (open_conn [] [] [] [] [] [] []) with cfresh in A.
  pose proof (start_joint qs plans _ _ _ _ _ Begin) as S.
  pose proof (batch_server qs upstream [] H U) as B.
  assert (T : c_out (fold_left client (starts qs plans) cfresh) = [] ++ concat upstream).
  { rewrite A,U. reflexivity. }
  pose proof (serve_joint _ _ _ _ _ _ _ S T B) as R. rewrite U in R.
  apply poll_joint; [exact R|rewrite A; reflexivity|rewrite A,D; reflexivity].
Qed.

(** The two endpoint executions inhabit one HF joint run. The states at
    its end have consumed all traffic and remain ready for more. *)
Theorem coupled_pipeline qs plans upstream downstream :
  Forall ordinary qs ->
  Forall2 (fun q ps => ser q = concat ps) qs plans ->
  concat upstream = queries qs -> concat downstream = replies qs ->
  let k := fold_left client (batch_events qs plans downstream) cfresh in
  serve_batch (length qs + length upstream) [] upstream = Some (replies qs) /\
  c_sent k = qs /\ c_out k = queries qs /\ c_got k = received 0 qs /\
  c_wait k = [] /\ c_in k = [] /\ ready k = true /\
  exists s, JRun ua origin jfresh (k,s) /\
    s_all s = c_out k /\ s_out s = c_all k /\ s_in s = [] /\ s_left s = [] /\
    s_end s = EOpen /\ s_write s = WOpen /\ s_mode s = Reading.
Proof.
  intros H P U D k.
  destruct (persistent_pipeline _ _ _ _ H P U D)
    as (S & _ & _ & Sent & Out & All & Empty & Wait & Got & Ready).
  split; [exact S|]. split; [exact Sent|]. split; [exact Out|].
  split; [exact Got|]. split; [exact Wait|]. split; [exact Empty|]. split; [exact Ready|].
  destruct (coupled _ _ _ _ _ (run_pipeline _ _ _ _ H P U D)) as (l & g & J).
  eexists. split; [exact J|]. repeat split; symmetry; assumption.
Qed.

(** The executable client paces starts: every request preceding another
    outstanding request must be idempotent. A singleton (including POST)
    and the last member of a batch need no idempotence assumption. *)
From FvHttp Require Import RefOutbound.

Definition idempotent q := can_pipeline (req_method q).
Definition batch_allowed qs := forallb idempotent (removelast qs) = true.

Lemma paced_writes ps k :
  fold_left paced_client (writes ps) k = fold_left client (writes ps) k.
Proof. revert k. induction ps; intros k; [reflexivity|apply IHps]. Qed.

Lemma paced_starts qs plans sent wait out :
  Forall ordinary qs -> Forall2 (fun q ps => ser q = concat ps) qs plans ->
  batch_allowed qs -> forallb idempotent wait = true ->
  let k := open_conn [] [] sent wait [] out [] in
  fold_left paced_client (starts qs plans) k = fold_left client (starts qs plans) k.
Proof.
  intros D P. revert D sent wait out.
  induction P as [|q ps qs plans F _ IH]; intros D sent wait out B M; [reflexivity|].
  cbv zeta. inversion D as [|? ? O Os]; subst.
  change (starts (q :: qs) (ps :: plans)) with (Start (ser q) :: (writes ps ++ starts qs plans)).
  cbn [fold_left]. rewrite !fold_left_app, paced_writes.
  assert (K : paced_client (open_conn [] [] sent wait [] out []) (Start (ser q)) =
              client (open_conn [] [] sent wait [] out []) (Start (ser q))).
  { unfold paced_client. change (may_start _) with (forallb idempotent wait). now rewrite M. }
  rewrite K.
  pose proof (batch_send [q] [ps] sent wait out (Forall_cons _ O (Forall_nil _))
    (Forall2_cons _ _ F (Forall2_nil _))) as A.
  change (starts [q] [ps]) with (Start (ser q) :: (writes ps ++ [])) in A.
  rewrite app_nil_r in A. cbn [fold_left] in A. rewrite A.
  destruct qs as [|r rs].
  - destruct plans; reflexivity.
  - unfold batch_allowed in B. cbn [removelast forallb] in B. apply andb_true_iff in B as [I T].
    apply IH; [exact Os|exact T|]. rewrite forallb_app,M. cbn [forallb]. now rewrite I.
Qed.

Lemma paced_polls n k ys :
  fold_left paced_client (polls n k ys) k = fold_left client (polls n k ys) k.
Proof.
  revert k ys. induction n as [|n IH]; intros k ys; [reflexivity|].
  cbn [polls]. destruct (c_wait k); [reflexivity|].
  destruct (Nat.eqb _ _); [destruct ys; [reflexivity|apply IH]|apply IH].
Qed.

Theorem paced_pipeline qs plans upstream downstream :
  Forall ordinary qs -> batch_allowed qs ->
  Forall2 (fun q ps => ser q = concat ps) qs plans ->
  concat upstream = queries qs -> concat downstream = replies qs ->
  let k := fold_left paced_client (batch_events qs plans downstream) cfresh in
  HFPipe.PRun ua (fun _ => None) false false cfresh k /\
  c_got k = received 0 qs /\ ready k = true /\
  exists s, JRun ua origin jfresh (k,s) /\ s_all s = c_out k /\
    s_out s = c_all k /\ s_in s = [] /\ s_left s = [] /\
    s_end s = EOpen /\ s_write s = WOpen /\ s_mode s = Reading.
Proof.
  intros D B P U V k. split; [apply paced_run|].
  assert (A : k = fold_left client (batch_events qs plans downstream) cfresh).
  { unfold k,batch_events. rewrite !fold_left_app.
    pose proof (paced_starts _ _ [] [] [] D P B eq_refl) as E.
    change (fold_left paced_client (starts qs plans) cfresh =
      fold_left client (starts qs plans) cfresh) in E. rewrite E. apply paced_polls. }
  rewrite A. destruct (coupled_pipeline _ _ _ _ D P U V) as (_ & _ & _ & G & _ & _ & R & J).
  auto.
Qed.
