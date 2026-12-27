(** Why an HTTP/2 connection is given up.

    [why_step] goes through [mux_step] branch by branch and names the one
    that ends it; it names none exactly when the step succeeds
    ([why_exact]). [ground2] adds what the name stands for, stated on the
    octets received. The names are of three kinds.
    - The peer's octets stop at HF: the preface, the envelope, a frame that
      the audit [observe] does not take. The audit is sound and not
      complete, so the last does not prove a fault of the peer.
    - HF takes them, and they ask for more than this program offers:
      [Feature] to [Elsewhere], each with its limit.
    - [Inner]: neither. Two of the program's own checks disagree, or what
      it was about to send or report did not pass. That is a failure of the
      program, and no permission of the protocol is claimed for it. Nor is
      it proved that it never happens.
    Nothing is sent that blames the peer: the connection is closed without
    a GOAWAY and without an error code. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From FvHttp Require Import Bytes Spec H2Wire H2Frame H2State H2Flow H2Settings H2Msg HFH2Control HFH2State HFH2AuditSession RefH2 RefH2Message RefH2Watch RefH2Run RefH2Conform.
From Stdlib Require String.
From FvHttp Require Import H2Enc.
From FvHttp Require HFUri HFH2StateErrors HFH2Envelope HFH2Frames HFH2DebtHistory HFHpack HFH2ControlSync HFH2ControlSettings.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.

(** Where HF's audit stops on a frame of the peer. *)
Inductive cause :=
| Block     (* not a frame of its kind, or out of place in a field block, or not decodable *)
| Control   (* SETTINGS, or the acknowledgement of them, and what comes before the
               first; a header table below 4096 octets too, a limit of this program *)
| Unhandled (* a promise, a reset, or a GOAWAY that cannot be read *)
| Credit    (* flow control *)
| State     (* the stream does not allow it *)
| Meaning.  (* the response that it completes *)
Inductive inner :=
| Disagree   (* the program's own reader stops where HF's does not, and no limit says why *)
| Unwritten  (* the answer could not be built *)
| OffScript  (* the output no longer starts with what was released *)
| Unsafe     (* HF's audit does not take the output *)
| Restless   (* an acknowledgement is still due, or a request too many went out *)
| Unmatched. (* the report is not that of the audited exchanges *)
Inductive why2 :=
| NotHttp2 | BadFrame (f : HFH2StateErrors.fault) | Refused (c : cause)
| Feature (f : frame) | SmallPeer | Crowded | Unserved (i : nat) | Heavy | Elsewhere (i : nat)
| Inner (i : inner).
Definition internal w := match w with Inner _ => true | _ => false end.

(** ** The audit *)
Definition refusal who app (h : HFH2Envelope.header) (pl : bytes) (w : watch) : option why2 :=
  if match HFH2Envelope.check 16384 h with None => true | _ => false end && (HFH2Envelope.size h =? Z.of_nat (length pl))%Z then
  match HFH2Envelope.to_block true h pl with
  | inl _ => Some (Refused Block)
  | inr f =>
      match HFH2Frames.step (HFHpack.decode lim) true (w_in w) (w_part_in w) f with
      | HFH2Frames.Advanced ctx' _ item =>
          match settle who Remote h pl (w_ctl w) ctx' (w_out w) (w_due w) with
          | None => if HFH2ControlSync.started (w_ctl w) then Some (Refused Control) else Some (Inner Disagree)
          | Some _ =>
          match seen_as Remote h pl item (streams_of w) with
          | None => Some (Refused Unhandled)
          | Some os =>
          match HFH2DebtHistory.run (w_flow w) (opens h (streams_of w) ++ [HFH2DebtHistory.Frame (way Remote) h pl]) with
          | HFH2DebtHistory.Fine _ =>
              match goes who (w_snap w) os with
              | Some s => if judges who app s (w_seen w ++ os) os && forallb (speaks who) os then None
                          (* on the server only its own answer can fail here *)
                          else match who with Client => Some (Refused Meaning) | Server => Some (Inner Disagree) end
              | None => Some (Refused State) end
          | _ => Some (Refused Credit) end end end
      | _ => Some (Refused Block) end
  end
  else Some (Refused Block).
Ltac decide_none := cbn; split; intros; first [discriminate|reflexivity|congruence|match goal with H : Some _ = None |- _ => discriminate H | H : None <> None |- _ => destruct (H eq_refl) end].
Lemma refusal_exact who app h pl w : refusal who app h pl w = None <-> observe who app Remote h pl w <> None.
Proof.
  unfold refusal, observe. destruct (_ && _); [|decide_none].
  destruct (HFH2Envelope.to_block _ _ _); [decide_none|].
  destruct (HFH2Frames.step _ _ _ _ _); try (decide_none).
  destruct (settle _ _ _ _ _ _ _ _) as [[[[c ci] co] due]|]; [|destruct (HFH2ControlSync.started _); split; [discriminate|congruence|discriminate|congruence]].
  destruct (seen_as _ _ _ _ _); [|decide_none].
  destruct (HFH2DebtHistory.run _ _); try (decide_none).
  destruct (goes _ _ _); [|decide_none].
  destruct (_ && _); [split; [discriminate|reflexivity]|destruct who; decide_none].
Qed.
Fixpoint why_frames fuel who app (x : bytes) w : option why2 :=
  match fuel with
  | 0 => Some (Inner Disagree)
  | S n =>
      match HFH2Envelope.extract 16384 x with
      | HFH2Envelope.Incomplete => None
      | HFH2Envelope.Error f => Some (BadFrame f)
      | HFH2Envelope.Packet h pl rest => match observe who app Remote h pl w with Some v => why_frames n who app rest v | None => refusal who app h pl w end
      end
  end.
Definition why_hear who app (y : bytes) k : option why2 :=
  let x := k_rest k ++ y in
  let go z := why_frames (S (length z)) who app z (k_watch k) in
  if k_magic k then match expect false magic x with Wait => None | HFH2Control.Failed _ => Some NotHttp2 | Read _ z => go z end
  else go x.
(** The frames that the audit took, one after the other, from the watch
    [w] to the watch [v], and the octets that are left. *)
Inductive passes who app : watch -> bytes -> watch -> bytes -> Prop :=
| P_none w x : passes who app w x w x
| P_next w x h pl rest u v z : HFH2Envelope.extract 16384 x = HFH2Envelope.Packet h pl rest -> observe who app Remote h pl w = Some u ->
    passes who app u rest v z -> passes who app w x v z.
(** The frames that arrive with [y] begin here. *)
Definition frames_from k (y x : bytes) := if k_magic k then k_rest k ++ y = magic ++ x else x = k_rest k ++ y.
Definition stopped who app k y w :=
  match w with
  | NotHttp2 => k_magic k = true /\ (forall z, k_rest k ++ y <> magic ++ z) /\ forall z, (k_rest k ++ y) ++ z <> magic
  | BadFrame f => exists x v z, frames_from k y x /\ passes who app (k_watch k) x v z /\ HFH2Envelope.extract 16384 z = HFH2Envelope.Error f
  | _ => exists x v z h pl rest, frames_from k y x /\ passes who app (k_watch k) x v z /\ HFH2Envelope.extract 16384 z = HFH2Envelope.Packet h pl rest /\
      observe who app Remote h pl v = None /\ refusal who app h pl v = Some w end.

Lemma extract_shorter x h pl rest : HFH2Envelope.extract 16384%Z x = HFH2Envelope.Packet h pl rest -> length rest < length x.
Proof.
  destruct x as [|a [|b [|c [|t [|f [|i [|j [|k [|l x]]]]]]]]]; try discriminate. cbn [HFH2Envelope.extract].
  destruct (HFH2Envelope.check _ _); [discriminate|]. cbv zeta. destruct (Nat.ltb _ _); [discriminate|]. intros [= _ _ <-]. rewrite length_skipn. match goal with |- ?a - ?b < _ => generalize b end. intros n. cbn [length]. lia.
Qed.
Lemma expect_other p : forall x e, expect false p x = HFH2Control.Failed e -> (forall z, x <> p ++ z) /\ forall z, x ++ z <> p.
Proof.
  induction p as [|a p IH]; intros x e; cbn [expect]; [discriminate|]. destruct x as [|b x]; [discriminate|]. destruct (byte_eqb a b) eqn:E.
  - intros H. destruct (IH _ _ H) as [A B]. split; intros z Z; cbn [app] in Z; injection Z as _ Z; [exact (A _ Z)|exact (B _ Z)].
  - intros _. split; intros z Z; cbn [app] in Z; injection Z as Z _; subst b; rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in E; discriminate.
Qed.
Lemma frames_exact who app fuel : forall x w, length x < fuel ->
  match why_frames fuel who app x w with
  | None => hear_frames fuel who app x w <> None
  | Some r => hear_frames fuel who app x w = None /\ exists v z, passes who app w x v z /\
      ((exists f, r = BadFrame f /\ HFH2Envelope.extract 16384 z = HFH2Envelope.Error f) \/
       exists h pl rest, HFH2Envelope.extract 16384 z = HFH2Envelope.Packet h pl rest /\ observe who app Remote h pl v = None /\ refusal who app h pl v = Some r) end.
Proof.
  induction fuel as [|n IH]; intros x w L; [lia|]. cbn [why_frames hear_frames]. destruct (HFH2Envelope.extract _ _) as [|f|h pl rest] eqn:E; [discriminate| |].
  - split; [reflexivity|]. exists w,x. split; [constructor|]. left. eauto.
  - destruct (observe _ _ _ _ _ _) as [v|] eqn:O.
    + pose proof (extract_shorter _ _ _ _ E) as Lr. assert (Lr' : length rest < n) by lia. specialize (IH rest v Lr').
      destruct (why_frames _ _ _ _ _); [|exact IH]. destruct IH as (A & u & z & P & D). split; [exact A|]. exists u,z. split; [|exact D]. econstructor; eauto.
    + destruct (refusal _ _ _ _ _) as [r|] eqn:R; [|exfalso; apply (proj1 (refusal_exact _ _ _ _ _) R); exact O].
      split; [reflexivity|]. exists w,x. split; [constructor|]. right. exists h,pl,rest. auto.
Qed.
Lemma refusal_kind who app h pl w r : refusal who app h pl w = Some r -> r = Inner Disagree \/ exists c, r = Refused c.
Proof.
  unfold refusal. intros E. repeat match type of E with context [match ?x with _ => _ end] => destruct x; try discriminate end; injection E as <-; eauto.
Qed.
Lemma hear_exact who app y k :
  match why_hear who app y k with
  | None => hear who app y k <> None
  | Some r => hear who app y k = None /\ stopped who app k y r end.
Proof.
  unfold why_hear, hear. cbv zeta.
  assert (G : forall z, frames_from k y z -> match why_frames (S (length z)) who app z (k_watch k) with
    | None => match hear_frames (S (length z)) who app z (k_watch k) with Some (w,r) => Some (Link w (k_heard k ++ y) false r (k_said k) (k_left k)) | None => None end <> None
    | Some r => match hear_frames (S (length z)) who app z (k_watch k) with Some (w,r) => Some (Link w (k_heard k ++ y) false r (k_said k) (k_left k)) | None => None end = None /\ stopped who app k y r end).
  { intros z F. pose proof (frames_exact who app (S (length z)) z (k_watch k) (Nat.lt_succ_diag_r _)) as X. destruct (why_frames _ _ _ _ _) as [r|].
    - destruct X as (-> & v & u & P & [(f & -> & D)|(h & pl & rest & D1 & D2 & D3)]); (split; [reflexivity|]).
      + exists z,v,u. auto.
      + assert (S : exists x v z h pl rest, frames_from k y x /\ passes who app (k_watch k) x v z /\ HFH2Envelope.extract 16384 z = HFH2Envelope.Packet h pl rest /\
          observe who app Remote h pl v = None /\ refusal who app h pl v = Some r) by (exists z,v,u,h,pl,rest; auto).
        destruct (refusal_kind _ _ _ _ _ _ D3) as [->|(c & ->)]; exact S.
    - destruct (hear_frames _ _ _ _ _) as [[w r]|]; [discriminate|contradiction]. }
  unfold frames_from in G. destruct (k_magic k) eqn:M; [|now apply G]. destruct (expect _ _ _) as [|e|[] z] eqn:P; [discriminate| |].
  - split; [reflexivity|]. destruct (expect_other _ _ _ P) as [A B]. cbn. auto.
  - apply expect_exact in P. exact (G _ P).
Qed.

(** ** What the program does not offer *)
Definition clean {A B : Type} (r : A * list B * option errcode) := match r with (_,[],None) => true | _ => false end.
Definition crowd r jobs limit gs := clean (conn_run H2State.p_strict r limit (h2_start r jobs) gs).
Definition why_scan r jobs x : option why2 :=
  match h2_prefix r x with
  | None => Some (Inner Disagree)
  | Some y =>
    match frames h2_limit y with
    | WOk fs =>
      match find (fun f => negb (h2_supported f)) fs with
      | Some f => Some (Feature f)
      | None => if h2_first fs then
          match scan H2Frame.no_max CNone fs with
          | (gs,[],None) =>
              if crowd r jobs 32 gs then if clean (flow_run fp_tight (flow0 fp_tight) gs) then None else Some (Inner Disagree)
              else if crowd r jobs 256 gs then Some Crowded else Some (Inner Disagree)
          | _ => Some (Inner Disagree) end
          else Some (Inner Disagree) end
    | _ => Some (Inner Disagree) end
  end.
Definition small (s : settings) := negb (Z.leb 16384 (s_window s) && Z.leb 4096 (s_table s)).
(** The peer's settings after the frames [fs]. *)
Fixpoint settings_after (s : settings) (fs : list frame) : option settings :=
  match fs with [] => Some s | f :: l =>
    if f_type f =? FT_SETTINGS then match fst (recv_settings s f) with SOk t => settings_after t l | _ => None end else settings_after s l end.
Fixpoint why_acks (s : settings) (fs : list frame) : option why2 :=
  match fs with [] => None | f :: l =>
    match (if f_type f =? FT_SETTINGS then fst (recv_settings s f) else SOk s) with
    | SOk t => if small t then Some SmallPeer else why_acks t l
    | _ => Some (Inner Disagree) end end.
Definition why_receive {A} r jobs (acceptor : nat -> list field * list bytes * list field -> option A) x : option why2 :=
  match h2_scan r jobs x with
  | None => why_scan r jobs x
  | Some fs =>
    match why_acks s_default fs with Some w => Some w | None =>
    match glue true fs with
    | GOk us => match h2_decoded us with
      | Some hs =>
          match find (fun i => match h2_parse acceptor us hs i with None => true | _ => false end) (h2_ends us) with
          | Some i => match r, h2_message us hs i with RServer, None => Some (Inner Disagree) | _,_ => Some (Unserved i) end
          | None => None end
      | None => Some (Inner Disagree) end
    | _ => Some (Inner Disagree) end end end.
Definition total (qs : list (nat * h2req)) := length (flat_map (fun p => snd (h2_result (snd p))) qs).
Definition why_react who jobs x : option why2 :=
  match who with
  | Server => match h2_receive RServer [] h2_req x with
      | None => why_receive RServer [] h2_req x
      | Some (_,qs) => if total qs <=? 65535 then
          match find (fun p => negb (h2_origin (snd p))) qs with
          | Some (i,_) => Some (Elsewhere i)
          | None => match h2_map h2_reply qs with Some _ => None | None => Some (Inner Unwritten) end end
          else Some Heavy end
  | Client => match h2_receive RClient jobs (h2_rsp jobs) x with
      | None => why_receive RClient jobs (h2_rsp jobs) x
      | Some (_,rs) => match h2_map h2_report rs with Some _ => None | None => Some (Inner Disagree) end end end.
(** What the names of [why_receive] stand for: a frame of a kind or on a
    stream number that is not handled, settings below the declared minimum,
    more streams than 32 where 256 would do, a message that [acceptor]
    does not take. *)
Definition lacking {A} r jobs (acceptor : nat -> list field * list bytes * list field -> option A) x w : Prop :=
  match w with
  | Feature f => exists y fs, h2_prefix r x = Some y /\ frames h2_limit y = WOk fs /\ In f fs /\
      (f_type f = FT_PUSH_PROMISE \/ f_type f = FT_RST_STREAM \/ 255 < f_sid f)
  | SmallPeer => exists gs l f q s, h2_scan r jobs x = Some gs /\ gs = l ++ f :: q /\ settings_after s_default (l ++ [f]) = Some s /\
      (s_window s < 16384 \/ s_table s < 4096)%Z
  | Crowded => exists y fs gs, h2_prefix r x = Some y /\ frames h2_limit y = WOk fs /\ scan H2Frame.no_max CNone fs = (gs,[],None) /\
      crowd r jobs 32 gs = false /\ crowd r jobs 256 gs = true
  | Unserved i => exists gs us hs, h2_scan r jobs x = Some gs /\ glue true gs = GOk us /\ h2_decoded us = Some hs /\ In i (h2_ends us) /\
      match h2_message us hs i with Some h => acceptor i h = None | None => r = RClient end
  | Inner Disagree => h2_receive r jobs acceptor x = None
  | _ => False end.
Definition beyond who jobs x w : Prop :=
  match w with
  | Heavy => who = Server /\ exists ack qs, h2_receive RServer [] h2_req x = Some (ack,qs) /\ 65535 < total qs
  | Elsewhere i => who = Server /\ exists ack qs q, h2_receive RServer [] h2_req x = Some (ack,qs) /\ In (i,q) qs /\ h2_origin q = false
  | Inner Unwritten => who = Server /\ exists ack qs, h2_receive RServer [] h2_req x = Some (ack,qs) /\ h2_map h2_reply qs = None
  | Inner Disagree => react who jobs x = None
  | _ => match who with Client => lacking RClient jobs (h2_rsp jobs) x w | Server => lacking RServer [] h2_req x w end end.

Lemma find_exact {A} (p : A -> bool) l : find p l = None <-> forallb (fun x => negb (p x)) l = true.
Proof. induction l as [|a l IH]; [split; reflexivity|]. cbn. destruct (p a); cbn; [split; discriminate|exact IH]. Qed.
Lemma map_exact {A B : Type} (f : A -> option B) l : h2_map f l = None <-> find (fun x => match f x with None => true | _ => false end) l <> None.
Proof.
  induction l as [|a l IH]; cbn; [decide_none|]. destruct (f a); [|split; [discriminate|reflexivity]].
  destruct (h2_map f l); [|split; [intros _; now apply IH|reflexivity]]. split; [discriminate|]. intros H. now apply IH in H.
Qed.
Lemma scan_exact r jobs x : why_scan r jobs x = None <-> h2_scan r jobs x <> None.
Proof.
  unfold why_scan, h2_scan. destruct (h2_prefix r x) as [y|]; [|decide_none]. destruct (frames _ y) as [fs| |]; try (decide_none).
  destruct (find _ fs) as [f|] eqn:F.
  - assert (E : forallb h2_supported fs = false).
    { destruct (forallb h2_supported fs) eqn:E; [|reflexivity]. apply find_some in F as [I N]. rewrite forallb_forall in E. rewrite (E _ I) in N. discriminate. }
    rewrite E, andb_false_r. decide_none.
  - apply find_exact in F. assert (E : forallb h2_supported fs = true) by (rewrite <- F; clear; induction fs as [|f fs IH]; [reflexivity|]; cbn; now rewrite IH, negb_involutive).
    rewrite E, andb_true_r. destruct (h2_first fs); [|decide_none].
    destruct (scan _ _ _) as [[gs [|]] [|]]; try (decide_none). unfold crowd.
    destruct (conn_run _ _ 32 _ _) as [[c [|]] [|]]; cbn [clean]; try (destruct (clean _); split; [discriminate|congruence|discriminate|congruence]).
    destruct (flow_run _ _ _) as [[u [|]] [|]]; cbn [clean]; decide_none.
Qed.
Lemma acks_exact : forall fs s, why_acks s fs = None <-> h2_acks s fs <> None.
Proof.
  induction fs as [|f fs IH]; intros s; [split; [discriminate|reflexivity]|]. cbn [why_acks h2_acks]. destruct (f_type f =? FT_SETTINGS).
  - destruct (recv_settings s f) as [v a]. cbn [fst]. destruct v as [t|e]; [|decide_none]. unfold small. destruct (_ && _); cbn [negb]; [|decide_none].
    rewrite IH. destruct (h2_acks t fs); decide_none.
  - unfold small. destruct (_ && _); cbn [negb]; [|decide_none]. rewrite IH. destruct (h2_acks s fs); decide_none.
Qed.
Lemma receive_exact {A} r jobs (acc : nat -> _ -> option A) x : why_receive r jobs acc x = None <-> h2_receive r jobs acc x <> None.
Proof.
  unfold why_receive, h2_receive. destruct (h2_scan r jobs x) as [fs|] eqn:S.
  2: { rewrite scan_exact, S. decide_none. }
  pose proof (acks_exact fs s_default) as K. destruct (why_acks _ _).
  { destruct (h2_acks _ _); [|decide_none]. exfalso. assert (X : Some w = None) by (apply K; discriminate). discriminate. }
  destruct (h2_acks _ _); [|exfalso; now apply (proj1 K eq_refl)]. destruct (glue true fs) as [us| |]; [|decide_none..].
  destruct (h2_decoded us) as [hs|]; [|decide_none].
  pose proof (map_exact (h2_parse acc us hs) (h2_ends us)) as M. destruct (h2_map _ _).
  - destruct (find _ _) as [i|]; [|split; [discriminate|reflexivity]]. exfalso. assert (X : Some l = None) by (apply M; discriminate). discriminate.
  - destruct (find _ _) as [i|]; [|exfalso; now apply (proj1 M eq_refl)]. destruct r; [|destruct (h2_message us hs i)]; decide_none.
Qed.
Lemma react_exact who jobs x : why_react who jobs x = None <-> react who jobs x <> None.
Proof.
  unfold why_react, react, h2_serve, h2_read. destruct who.
  - destruct (h2_receive _ _ _ _) as [[a rs]|] eqn:R; [|rewrite receive_exact, R; decide_none]. destruct (h2_map _ _); decide_none.
  - destruct (h2_receive _ _ _ _) as [[a qs]|] eqn:R; [|rewrite receive_exact, R; decide_none]. fold (total qs). destruct (total qs <=? 65535); [|decide_none].
    destruct (find _ qs) as [[i q]|] eqn:F; [|destruct (h2_map _ _); decide_none].
    apply find_some in F as [I N]. cbn [snd] in N. apply negb_true_iff in N.
    assert (M : h2_map h2_reply qs = None).
    { apply map_exact. intros F. apply (find_none _ _ F) in I. unfold h2_reply in I. destruct (h2_result q). rewrite N in I. discriminate. }
    rewrite M. decide_none.
Qed.

Lemma acks_small : forall fs s, why_acks s fs = Some SmallPeer -> exists l f r t, fs = l ++ f :: r /\ settings_after s (l ++ [f]) = Some t /\ (s_window t < 16384 \/ s_table t < 4096)%Z.
Proof.
  induction fs as [|f fs IH]; intros s E; [discriminate|]. cbn [why_acks] in E.
  destruct (if f_type f =? FT_SETTINGS then fst (recv_settings s f) else SOk s) as [t|] eqn:R; [|discriminate].
  assert (A : forall l, settings_after s (f :: l) = settings_after t l).
  { intros l. cbn [settings_after]. destruct (f_type f =? FT_SETTINGS); [now rewrite R|now injection R as ->]. }
  destruct (small t) eqn:T.
  - exists [],f,fs,t. split; [reflexivity|]. split; [cbn [app]; now rewrite A|]. unfold small in T. apply negb_true_iff, andb_false_iff in T as [T|T]; apply Z.leb_gt in T; auto.
  - destruct (IH _ E) as (l & g & r & u & -> & B & C). exists (f :: l),g,r,u. split; [reflexivity|]. split; [cbn [app]; now rewrite A|exact C].
Qed.
Lemma acks_kind : forall fs s w, why_acks s fs = Some w -> w = SmallPeer \/ w = Inner Disagree.
Proof.
  induction fs as [|f fs IH]; intros s w E; [discriminate|]. cbn [why_acks] in E. destruct (if f_type f =? FT_SETTINGS then fst (recv_settings s f) else SOk s); [|injection E as <-; auto].
  destruct (small _); [injection E as <-; auto|eauto].
Qed.
Lemma scan_lacking {A} r jobs (acc : nat -> _ -> option A) x w : h2_scan r jobs x = None -> why_scan r jobs x = Some w -> lacking r jobs acc x w.
Proof.
  intros N. assert (D : lacking r jobs acc x (Inner Disagree)) by (cbn; unfold h2_receive; now rewrite N).
  unfold why_scan. destruct (h2_prefix r x) as [y|] eqn:P; [|now intros [= <-]]. destruct (frames _ y) as [fs| |] eqn:F; try (now intros [= <-]).
  destruct (find _ fs) as [f|] eqn:G.
  - intros [= <-]. apply find_some in G as [I G]. exists y,fs. repeat (split; [assumption|]). unfold h2_supported in G. rewrite negb_andb, negb_involutive in G.
    apply orb_true_iff in G as [G|G]; [apply orb_true_iff in G as [G|G]; apply Nat.eqb_eq in G; auto|]. apply negb_true_iff, Nat.leb_gt in G. auto.
  - destruct (h2_first fs); [|now intros [= <-]]. destruct (scan _ _ _) as [[gs [|]] [|]] eqn:S; try (now intros [= <-]).
    destruct (crowd _ _ 32 _) eqn:C; [destruct (clean _); [discriminate|now intros [= <-]]|]. destruct (crowd _ _ 256 _) eqn:C'; [|now intros [= <-]].
    intros [= <-]. exists y,fs,gs. auto.
Qed.
Lemma receive_lacking {A} r jobs (acc : nat -> _ -> option A) x w : why_receive r jobs acc x = Some w -> lacking r jobs acc x w.
Proof.
  intros E. assert (D : lacking r jobs acc x (Inner Disagree)).
  { cbn. destruct (h2_receive r jobs acc x) eqn:R; [|reflexivity]. assert (X : why_receive r jobs acc x = None) by (apply receive_exact; congruence). congruence. }
  unfold why_receive in E. destruct (h2_scan r jobs x) as [fs|] eqn:S; [|now apply scan_lacking].
  destruct (why_acks _ _) as [v|] eqn:K.
  - injection E as <-. destruct (acks_kind _ _ _ K) as [->| ->]; [|exact D]. destruct (acks_small _ _ K) as (l & f & q & t & A1 & A2 & A3). exists fs,l,f,q,t. auto.
  - destruct (glue true fs) as [us| |] eqn:G; [|now injection E as <-..]. destruct (h2_decoded us) as [hs|] eqn:H; [|now injection E as <-].
    destruct (find _ _) as [i|] eqn:F; [|discriminate]. apply find_some in F as [I F]. unfold h2_parse in F.
    destruct (h2_message us hs i) as [h|] eqn:M.
    + assert (U : w = Unserved i) by (destruct r; congruence). subst w. exists fs,us,hs. repeat (split; [assumption|]). rewrite M. now destruct (acc i h).
    + destruct r; injection E as <-; [|exact D]. exists fs,us,hs. repeat (split; [assumption|]). now rewrite M.
Qed.
Lemma react_beyond who jobs x w : why_react who jobs x = Some w -> beyond who jobs x w.
Proof.
  intros E. assert (D : beyond who jobs x (Inner Disagree)).
  { cbn. destruct (react who jobs x) eqn:R; [|reflexivity]. assert (X : why_react who jobs x = None) by (apply react_exact; congruence). congruence. }
  assert (L : match who with Client => lacking RClient jobs (h2_rsp jobs) x w | Server => lacking RServer [] h2_req x w end -> beyond who jobs x w).
  { intros H. destruct w as [| | | | | | | | |[]]; try exact D; try exact H; destruct who; destruct H. }
  unfold why_react in E. destruct who.
  - destruct (h2_receive _ _ _ _) as [[a rs]|] eqn:R; [destruct (h2_map _ _); [discriminate|now injection E as <-]|]. apply L. now apply receive_lacking.
  - destruct (h2_receive _ _ _ _) as [[a qs]|] eqn:R; [|apply L; now apply receive_lacking]. destruct (total qs <=? 65535) eqn:T.
    + destruct (find _ qs) as [[i q]|] eqn:F.
      * injection E as <-. apply find_some in F as [I N]. apply negb_true_iff in N. split; [reflexivity|]. exists a,qs,q. auto.
      * destruct (h2_map h2_reply qs) eqn:M; [discriminate|]. injection E as <-. split; [reflexivity|]. exists a,qs. auto.
    + injection E as <-. apply Nat.leb_gt in T. split; [reflexivity|]. exists a,qs. auto.
Qed.

(** ** One step *)
Definition why_step m y : option why2 :=
  let who := m_who m in
  match why_hear who (judge who) y (m_link m) with Some w => Some w | None =>
  match hear who (judge who) y (m_link m) with None => Some (Inner Disagree) | Some k =>
  match why_react who (m_jobs m) (k_heard k) with Some w => Some w | None =>
  match react who (m_jobs m) (k_heard k) with None => Some (Inner Disagree) | Some (c,p,rs) =>
  match strip (m_ctl m) c, strip (m_pay m) p with
  | Some c', Some p' =>
      match say who (judge who) (c' ++ p') k with None => Some (Inner Unsafe) | Some k' =>
      if calm k' && match who with Client => local_heads k' =? local_heads (m_link m) | Server => true end then
        match rs with
        | Some out => if all_told (w_snap (k_watch k')) (w_seen (k_watch k')) (numbered 1 (m_jobs m)) out then None else Some (Inner Unmatched)
        | None => None end
      else Some (Inner Restless) end
  | _,_ => Some (Inner OffScript) end end end end end.
(** What the names stand for that concern the output. *)
Definition mishap m k w : Prop :=
  exists c p rs, react (m_who m) (m_jobs m) (k_heard k) = Some (c,p,rs) /\
  match w with
  | Inner OffScript => strip (m_ctl m) c = None \/ strip (m_pay m) p = None
  | _ => exists c' p', strip (m_ctl m) c = Some c' /\ strip (m_pay m) p = Some p' /\
      match w with
      | Inner Unsafe => say (m_who m) (judge (m_who m)) (c' ++ p') k = None
      | Inner Restless => exists k', say (m_who m) (judge (m_who m)) (c' ++ p') k = Some k' /\ (calm k' = false \/ (m_who m = Client /\ local_heads k' <> local_heads (m_link m)))
      | Inner Unmatched => exists k' out, say (m_who m) (judge (m_who m)) (c' ++ p') k = Some k' /\ rs = Some out /\
          all_told (w_snap (k_watch k')) (w_seen (k_watch k')) (numbered 1 (m_jobs m)) out = false
      | _ => False end end.
(** The step ends in the branch named [w], and what the name stands for
    holds of the octets: of the frames up to the one refused, or of
    everything received once the audit has taken it all. *)
Definition ground2 m (y : bytes) w : Prop :=
  why_step m y = Some w /\
  (stopped (m_who m) (judge (m_who m)) (m_link m) y w \/
   exists k, hear (m_who m) (judge (m_who m)) y (m_link m) = Some k /\ (beyond (m_who m) (m_jobs m) (k_heard k) w \/ mishap m k w)).

Theorem why_exact m y : why_step m y = None <-> mux_step m y <> None.
Proof.
  unfold why_step, mux_step. pose proof (hear_exact (m_who m) (judge (m_who m)) y (m_link m)) as H. cbv zeta. destruct (why_hear _ _ _ _).
  { destruct H as [-> _]. decide_none. }
  destruct (hear _ _ _ _) as [k|]; [|contradiction]. pose proof (react_exact (m_who m) (m_jobs m) (k_heard k)) as R. destruct (why_react _ _ _).
  { destruct (react _ _ _) as [q|]; [|decide_none]. exfalso. assert (X : Some w = None) by (apply R; discriminate). discriminate. }
  destruct (react _ _ _) as [[[c p] rs]|]; [|exfalso; now apply (proj1 R eq_refl)].
  destruct (strip (m_ctl m) c); [|decide_none]. destruct (strip (m_pay m) p); [|decide_none].
  destruct (say _ _ _ _); [|decide_none]. destruct (_ && _); [|decide_none].
  destruct rs; [|split; [discriminate|reflexivity]]. destruct (all_told _ _ _ _); decide_none.
Qed.
(** Every step that fails has a ground, and only one. *)
Theorem step_grounded m y : mux_step m y = None -> exists w, ground2 m y w.
Proof.
  intros E. destruct (why_step m y) as [w|] eqn:W; [|exfalso; now apply (proj1 (why_exact m y) W)]. exists w. split; [exact W|].
  unfold why_step in W. cbv zeta in W. pose proof (hear_exact (m_who m) (judge (m_who m)) y (m_link m)) as H. destruct (why_hear _ _ _ _).
  { injection W as <-. left. exact (proj2 H). }
  right. destruct (hear _ _ _ _) as [k|]; [|contradiction]. exists k. split; [reflexivity|].
  destruct (why_react _ _ _) eqn:Y; [injection W as <-; left; now apply react_beyond|]. right.
  destruct (react _ _ _) as [[[c p] rs]|] eqn:R; [|exfalso; now apply (proj1 (react_exact _ _ _) Y)]. exists c,p,rs. split; [exact R|].
  destruct (strip (m_ctl m) c) as [c'|] eqn:C; [|injection W as <-; auto]. destruct (strip (m_pay m) p) as [p'|] eqn:P; [|injection W as <-; auto].
  destruct (say _ _ _ _) as [k'|] eqn:S; [|injection W as <-; exists c',p'; auto]. destruct (_ && _) eqn:Q.
  - destruct rs as [out|]; [|discriminate]. destruct (all_told _ _ _ _) eqn:T; [discriminate|]. injection W as <-. exists c',p'. repeat (split; [reflexivity|]). exists k',out. auto.
  - injection W as <-. exists c',p'. repeat (split; [reflexivity|]). exists k'. split; [exact S|]. apply andb_false_iff in Q as [Q|Q]; [now left|]. right. destruct (m_who m); [|discriminate]. split; [reflexivity|now apply Nat.eqb_neq].
Qed.
Theorem one_ground m y v w : ground2 m y v -> ground2 m y w -> v = w.
Proof. intros [A _] [B _]. congruence. Qed.
(** On input that is taken and after which the connection goes on, no
    ground can be given, of any kind. *)
Theorem goes_on m y n : mux_step m y = Some n -> forall w, ~ ground2 m y w.
Proof. intros E w [W _]. assert (X : why_step m y = None) by (apply why_exact; congruence). congruence. Qed.

(** The server that has sent its settings, and the first step on what this
    program's own client sends for one GET: there is no ground. Then the
    same with one thing changed that is not offered. *)
Definition ready : option mux := option_map (fun m => mux_did m (H2Wrote (length (k_left (m_link m))))) mux_server.
Definition first_step (y : bytes) : option (option why2) := option_map (fun m => why_step m y) ready.
Definition get_a : bytes := match mux_client [(HFUri.B "GET",HFUri.B "a",HFUri.B "/",[])] with Some m => k_left (m_link m) | None => [] end.
Example ordinary : get_a <> [] /\ first_step get_a = Some None /\ first_step (firstn 30 get_a) = Some None.
Proof. vm_compute. repeat split. discriminate. Qed.
Definition hello_with (pl : bytes) := magic ++ h2_wire (mkFrame FT_SETTINGS 0 0 pl).
Example not_http2 : first_step (HFUri.B "GET / HTTP/1.1") = Some (Some NotHttp2).
Proof. vm_compute. reflexivity. Qed.
Example small_window : first_step (hello_with [x00;x04;x00;x00;x00;x64]) = Some (Some SmallPeer).
Proof. vm_compute. reflexivity. Qed.
Example a_reset : first_step (get_a ++ h2_wire (mkFrame FT_RST_STREAM 0 1 [x00;x00;x00;x08])) = Some (Some (Refused Unhandled)).
Proof. vm_compute. reflexivity. Qed.
Definition far := let fs := hencode [] (h2_fields (HFUri.B "GET",HFUri.B "a",HFUri.B "/",[])) in
  [x00;x00;blen (length fs);x01;x05;x00;x00;x01;x01] ++ fs.
Example far_stream : match first_step (hello_with [] ++ far) with Some (Some (Feature f)) => f_sid f = 257 | _ => False end.
Proof. vm_compute. reflexivity. Qed.

(** What the run has at the moment it gives up: octets with a ground,
    or the end of the connection while the client waits for its answers;
    and that is the last thing in the run. *)
Theorem gives_up m0 t m : opened m0 -> runs m0 t m -> m_phase m = Failed ->
  exists t1 m1 a, t = t1 ++ [a] /\ runs m0 t1 m1 /\ m_phase m1 = Live /\
    ((exists y w, a = Inn y /\ ground2 m1 y w) \/ (a = End /\ m_who m1 = Client)).
Proof.
  intros O R. induction R as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N]; intros F.
  - exfalso. destruct O as [O|(js & O)]; [unfold mux_server in O; destruct (say _ _ _ _); [|discriminate]; injection O as <-; discriminate|].
    unfold mux_client in O. destruct (h2_open _); [|discriminate]; destruct (strip _ _); [|discriminate]. destruct (say _ _ _ _); [|discriminate]. destruct (aims _ _); [|discriminate]. injection O as <-. discriminate.
  - exfalso. unfold mux_next in N. unfold mux_did in F. destruct (m_phase m) eqn:P; [discriminate F|discriminate F|discriminate N].
  - unfold mux_next in N. unfold mux_did in F. destruct (m_phase m) eqn:P; [|destruct (k_left _); [destruct (m_show m)|]; discriminate|discriminate].
    destruct (k_left (m_link m)); [|discriminate]. destruct (mux_step m y) as [v|] eqn:S.
    + destruct (step_facts _ _ _ S) as [(_ & _ & Nf) _ _ _ _ _ _]. contradiction.
    + exists t,m,(Inn y). split; [reflexivity|]. split; [exact R|]. split; [exact P|]. left. destruct (step_grounded _ _ S) as (w & W). eauto.
  - unfold mux_next in N. unfold mux_did in F. destruct (m_phase m) eqn:P; [|destruct (k_left _); [destruct (m_show m)|]; discriminate|discriminate].
    destruct (m_who m) eqn:W; [|discriminate]. exists t,m,End. auto 10.
  - exfalso. unfold mux_next in N. cbn [mux_shown m_phase] in F. rewrite F in N. discriminate.
Qed.

(** The events of a run fix its state, so a run ends for one reason. *)
Lemma runs_last m0 t m : runs m0 t m -> (t = [] /\ m = m0) \/ exists u v a, t = u ++ [a] /\ runs m0 u v /\
  match a with
  | Out x => exists w n, mux_next v = H2Write w /\ n <= length w /\ x = firstn n w /\ m = mux_did v (H2Wrote n)
  | Inn y => m = mux_did v (H2Came y) | End => m = mux_did v H2Gone | Show _ => m = mux_shown v end.
Proof. destruct 1 as [|t m w n R N L|t m y R N|t m R N|t m rs R N]; [now left|right; eexists _,_,_; split; [reflexivity|]; split; [exact R|]; cbn; eauto 10..]. Qed.
Theorem runs_same m0 t m : runs m0 t m -> forall n, runs m0 t n -> m = n.
Proof.
  revert m. induction t as [|a t IH] using rev_ind; intros m R n V; apply runs_last in R as [[E ->]|(u & v & b & E & R & A)]; apply runs_last in V as [[F ->]|(u' & v' & b' & F & R' & A')];
    try reflexivity; try (now apply app_cons_not_nil in E); try (now apply app_cons_not_nil in F); try (symmetry in E; now apply app_cons_not_nil in E); try (symmetry in F; now apply app_cons_not_nil in F).
  apply app_inj_tail in E as [<- <-], F as [<- <-]. pose proof (IH _ R _ R') as <-. destruct a as [x|y| |rs]; try congruence.
  destruct A as (w & k & N & L & X & ->), A' as (w' & k' & N' & L' & X' & ->). rewrite N in N'. injection N' as <-.
  rewrite X in X'. apply (f_equal (@length byte)) in X'. rewrite !length_firstn, !Nat.min_l in X' by assumption. now subst.
Qed.
