(** An HTTP/2 endpoint as a controller. It orders the socket operations
    and decides everything else; what it releases for writing has passed
    [observe]. *)
From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From Stdlib Require String.
From FvHttp Require Import Bytes Spec H2Msg HFUri HFH2Fields HFH2Frames HFH2Message HFH2Push HFH2Control HFH2State HFH2AuditSession
  RefH2 RefH2Message RefH2Watch RefAim.
From FvHttp Require HFH2Envelope HFTranslateTarget.
From FvHttp Require Import H2Enc.
Import ListNotations String.StringSyntax.

(** ** Frames on the wire *)
Fixpoint hear_frames fuel who app (x : bytes) w : option (watch * bytes) :=
  match fuel with
  | 0 => None
  | S n =>
      match HFH2Envelope.extract 16384 x with
      | HFH2Envelope.Incomplete => Some (w,x)
      | HFH2Envelope.Error _ => None
      | HFH2Envelope.Packet h pl rest => match observe who app Remote h pl w with Some v => hear_frames n who app rest v | None => None end
      end
  end.
(** A sender leaves undefined flags and the reserved bit unset. *)
Definition tidy (x : bytes) :=
  match x with
  | _::_::_::ty::fl::i::_ => (Z.land (u8 fl) (HFH2Envelope.mask (u8 ty)) =? u8 fl)%Z && (u8 i <? 128)%Z
  | _ => false end.
Fixpoint say_frames fuel who app (x : bytes) w : option watch :=
  match x, fuel with
  | [], _ => Some w
  | _, 0 => None
  | _, S n =>
      match HFH2Envelope.extract 16384 x with
      | HFH2Envelope.Packet h pl rest => if tidy x then match observe who app Local h pl w with Some v => say_frames n who app rest v | None => None end else None
      | _ => None end
  end.

Inductive carried : bytes -> list (HFH2Envelope.header * bytes) -> bytes -> Prop :=
| Ca_none x : carried x [] x
| Ca_next x h pl rest ps y : HFH2Envelope.extract 16384 x = HFH2Envelope.Packet h pl rest -> carried rest ps y -> carried x ((h,pl) :: ps) y.
Definition side d (l : list packet) := flat_map (fun p => let '(e,h,pl) := p in
  match d,e with Local,Local | Remote,Remote => [(h,pl)] | _,_ => [] end) l.
Lemma side_app d a b : side d (a ++ b) = side d a ++ side d b.
Proof. apply flat_map_app. Qed.

Lemma extract_more x y h pl rest : HFH2Envelope.extract 16384 x = HFH2Envelope.Packet h pl rest -> HFH2Envelope.extract 16384 (x ++ y) = HFH2Envelope.Packet h pl (rest ++ y).
Proof.
  destruct x as [|a [|b [|c [|t [|f [|i [|j [|k [|l x]]]]]]]]]; try discriminate. cbn [app HFH2Envelope.extract].
  destruct (HFH2Envelope.check _ _); [discriminate|]. cbv zeta. rewrite length_app. set (n := Z.to_nat _).
  destruct (Nat.ltb (length x) n) eqn:L; [discriminate|]. apply Nat.ltb_ge in L.
  assert (L' : Nat.ltb (length x + length y) n = false) by (apply Nat.ltb_ge; lia). rewrite L'. intros [= <- <- <-].
  rewrite firstn_app, skipn_app. replace (n - length x) with 0 by lia. cbn [firstn skipn]. now rewrite app_nil_r.
Qed.
Lemma carried_more x ps r y : carried x ps r -> carried (x ++ y) ps (r ++ y).
Proof. induction 1; [constructor|]. eapply Ca_next; [apply extract_more; eassumption|assumption]. Qed.
Lemma carried_app x ps r qs s : carried x ps r -> carried r qs s -> carried x (ps ++ qs) s.
Proof. induction 1; intros C; [exact C|]. econstructor; eauto. Qed.

Lemma heard_frames who app fuel : forall x w v r, hear_frames fuel who app x w = Some (v,r) -> forall l, Kept who app l w ->
  exists ps, carried x ps r /\ Kept who app (l ++ map (fun p => (Remote,fst p,snd p)) ps) v.
Proof.
  induction fuel as [|n IH]; intros x w v r H l K; cbn [hear_frames] in H; [discriminate|].
  destruct (HFH2Envelope.extract _ _) as [| |h pl rest] eqn:X; [|discriminate|].
  - injection H as <- <-. exists []. split; [constructor|]. cbn. now rewrite app_nil_r.
  - destruct (observe _ _ _ _ _ _) as [u|] eqn:O; [|discriminate]. apply observed in O.
    destruct (IH _ _ _ _ H _ (K_step _ _ _ _ _ _ _ _ K O)) as (ps & C & K').
    exists ((h,pl) :: ps). split; [econstructor; eauto|]. rewrite <- app_assoc in K'. exact K'.
Qed.
Lemma said_frames who app fuel : forall x w v, say_frames fuel who app x w = Some v -> forall l, Kept who app l w ->
  exists ps, carried x ps [] /\ Kept who app (l ++ map (fun p => (Local,fst p,snd p)) ps) v.
Proof.
  induction fuel as [|n IH]; intros x w v H l K; destruct x as [|b x]; cbn [say_frames] in H; try discriminate.
  1,2: injection H as <-; exists []; split; [constructor|cbn; now rewrite app_nil_r].
  destruct (HFH2Envelope.extract _ _) as [| |h pl rest] eqn:X; try discriminate. destruct (tidy _); [|discriminate].
  destruct (observe _ _ _ _ _ _) as [u|] eqn:O; [|discriminate]. apply observed in O.
  destruct (IH _ _ _ H _ (K_step _ _ _ _ _ _ _ _ K O)) as (ps & C & K').
  exists ((h,pl) :: ps). split; [econstructor; eauto|]. rewrite <- app_assoc in K'. exact K'.
Qed.

(** ** One connection *)
Record link := Link {
  k_watch : watch;
  k_heard : bytes;   (* everything received *)
  k_magic : bool;    (* the client's fixed preface is still expected *)
  k_rest : bytes;    (* received, not yet a whole frame *)
  k_said : bytes;    (* everything released for writing *)
  k_left : bytes     (* released, not yet written *)
}.
Definition hear who app (y : bytes) k : option link :=
  let x := k_rest k ++ y in
  let all := k_heard k ++ y in
  let go z := match hear_frames (S (length z)) who app z (k_watch k) with
              | Some (w,r) => Some (Link w all false r (k_said k) (k_left k)) | None => None end in
  if k_magic k then
    match expect false magic x with
    | Wait => Some (Link (k_watch k) all true x (k_said k) (k_left k))
    | Failed _ => None
    | Read _ z => go z end
  else go x.
Definition say who app (y : bytes) k : option link :=
  match say_frames (length y) who app y (k_watch k) with
  | Some w => Some (Link w (k_heard k) (k_magic k) (k_rest k) (k_said k ++ y) (k_left k ++ y))
  | None => None end.
Definition calm k := match w_due (k_watch k) with [] => true | _ => false end.

(** The octets of both directions are the frames of one kept log. *)
Record linked who app k : Prop := {
  li_log : exists l, Kept who app l (k_watch k) /\
    (exists x, k_said k = prefix who ++ x /\ carried x (side Local l) []) /\
    (if k_magic k then who = Server /\ k_rest k = k_heard k /\ side Remote l = []
     else exists x, k_heard k = prefix (other who) ++ x /\ carried x (side Remote l) (k_rest k)) }.

Lemma side_same d ps : side d (map (fun p => (d,fst p,snd p)) ps) = ps.
Proof. induction ps as [|[h pl] ps IH]; [reflexivity|]. unfold side in *. cbn [map flat_map fst snd]. rewrite IH. now destruct d. Qed.
Lemma side_other d e ps : d <> e -> side d (map (fun p => (e,fst p,snd p)) ps) = [].
Proof. intros N. induction ps as [|[h pl] ps IH]; [reflexivity|]. unfold side in *. cbn [map flat_map fst snd]. rewrite IH. now destruct d, e. Qed.

Theorem hear_linked who app y k k' : linked who app k -> hear who app y k = Some k' ->
  linked who app k' /\ k_heard k' = k_heard k ++ y /\ k_said k' = k_said k /\ k_left k' = k_left k.
Proof.
  intros [(l & K & S & H)] E. unfold hear in E.
  assert (G : forall z, match hear_frames (Datatypes.S (length z)) who app z (k_watch k) with
              | Some (w,r) => Some (Link w (k_heard k ++ y) false r (k_said k) (k_left k)) | None => None end = Some k' ->
    (exists x ps, k_heard k ++ y = prefix (other who) ++ x /\ carried x ps z /\ ps = side Remote l) ->
    linked who app k' /\ k_heard k' = k_heard k ++ y /\ k_said k' = k_said k /\ k_left k' = k_left k).
  { clear E. intros z F (x & ps & X & C & ->). destruct (hear_frames _ _ _ _ _) as [[w r]|] eqn:Q; [|discriminate]. injection F as <-.
    destruct (heard_frames _ _ _ _ _ _ _ Q _ K) as (qs & C' & K'). split; [|auto]. constructor. eexists. split; [exact K'|].
    cbn [k_said k_magic k_heard k_rest]. rewrite !side_app, side_same, side_other by discriminate. rewrite app_nil_r.
    split; [exact S|]. exists x. split; [exact X|]. eapply carried_app; eauto. }
  destruct (k_magic k) eqn:M.
  - destruct H as (-> & R & N). rewrite R in E. destruct (expect _ _ _) as [|e|[] z] eqn:P; [|discriminate|].
    + injection E as <-. split; [|auto]. constructor. exists l. cbn. repeat split; auto.
    + apply G in E; [exact E|]. apply expect_exact in P. exists z, []. rewrite N. repeat split; [exact P|constructor].
  - destruct H as (x & X & C). apply G in E; [exact E|]. exists (x ++ y), (side Remote l).
    split; [now rewrite X, app_assoc|]. split; [now apply carried_more|reflexivity].
Qed.
Theorem say_linked who app y k k' : linked who app k -> say who app y k = Some k' ->
  linked who app k' /\ k_heard k' = k_heard k /\ k_said k' = k_said k ++ y /\ k_left k' = k_left k ++ y.
Proof.
  intros [(l & K & (x & X & C) & H)] E. unfold say in E.
  destruct (say_frames _ _ _ _ _) as [w|] eqn:Q; [|discriminate]. injection E as <-. split; [|auto].
  destruct (said_frames _ _ _ _ _ _ Q _ K) as (qs & C' & K'). constructor. eexists. split; [exact K'|].
  cbn [k_said k_magic k_heard k_rest]. rewrite !side_app, side_same, side_other by discriminate. rewrite app_nil_r.
  split; [|exact H]. exists (x ++ y). split; [now rewrite X, app_assoc|].
  eapply carried_app; [|exact C']. exact (carried_more _ _ _ y C).
Qed.

(** ** The controller *)
Inductive order := H2Write (w : bytes) | H2Read | H2Report (rs : list (nat * nat * bytes)) | H2Finished | H2Broken.
Inductive outcome := H2Wrote (n : nat) | H2Came (y : bytes) | H2Gone.
Inductive phase := Live | Done | Failed.
Record mux := Mux {
  m_who : endpoint; m_jobs : list h2_job; m_link : link;
  m_ctl : bytes; m_pay : bytes;            (* cumulative output already released *)
  m_show : list (nat * nat * bytes); m_phase : phase }.

(** What the origin has to answer, as a function of the decoded request. *)
Definition serves (m b : bytes) (st : nat) (c : bytes) :=
  let '(s,d) := h2_result (mkH2Req m [] None [] [] b []) in (decimal_value s =? st) && bytes_eqb c d.
Definition judge who : bytes -> bytes -> nat -> bytes -> bool :=
  match who with Client => fun _ _ _ _ => true | Server => serves end.

Definition strip (p x : bytes) := if bytes_eqb p (firstn (length p) x) then Some (skipn (length p) x) else None.
Definition gather (jobs : list h2_job) (rs : list (nat * nat * bytes)) :=
  h2_map (fun ij => option_map (fun r => (fst ij, snd (fst r), snd r)) (find (fun r => fst (fst r) =? fst ij) rs)) (numbered 1 jobs).
Definition react who jobs x : option (bytes * bytes * option (list (nat * nat * bytes))) :=
  match who with
  | Server => option_map (fun p => (fst p, snd p, None)) (h2_serve x)
  | Client => option_map (fun p => (fst p, [], gather jobs (snd p))) (h2_read jobs x) end.

(** Each answer shown to the user is the one the audited exchange has, on
    the stream that carried the request it answers. *)
Definition told s os (ij : nat * h2_job) (r : nat * nat * bytes) :=
  let '(i,(m,a,p,b)) := ij in let '(j,st,c) := r in
  let rq := request_of Client i os in let rp := reply_of Client i os in
  let has n v := match only (field_values n (head_fields rq)) with Some u => bytes_eqb u v | None => false end in
  (j =? i) && shut (streams s) i && negb (is_nil_list rq) && has (HFUri.B ":method") m && has (HFUri.B ":authority") a && has (HFUri.B ":path") p && bytes_eqb (body rq) b &&
  match only (field_values (HFUri.B ":status") (head_fields rp)) with Some d => decimal_value d =? st | None => false end && bytes_eqb (body rp) c.
Fixpoint all_told s os js rs :=
  match js, rs with
  | [], [] => true
  | j :: js, r :: rs => told s os j r && all_told s os js rs
  | _,_ => false end.

Definition local_heads (k : link) := length (half Local (w_seen (k_watch k))).
Definition fail m := (Mux (m_who m) (m_jobs m) (m_link m) (m_ctl m) (m_pay m) [] Failed).
Definition mux_step m y : option mux :=
  let who := m_who m in
  match hear who (judge who) y (m_link m) with
  | None => None
  | Some k =>
    match react who (m_jobs m) (k_heard k) with
    | None => None
    | Some (c,p,rs) =>
      match strip (m_ctl m) c, strip (m_pay m) p with
      | Some c', Some p' =>
        match say who (judge who) (c' ++ p') k with
        | None => None
        | Some k' =>
          if calm k' && match who with Client => local_heads k' =? local_heads (m_link m) | Server => true end then
            match rs with
            | Some out => if all_told (w_snap (k_watch k')) (w_seen (k_watch k')) (numbered 1 (m_jobs m)) out
                          then Some (Mux who (m_jobs m) k' c p out Done) else None
            | None => Some (Mux who (m_jobs m) k' c p [] Live) end
          else None
        end
      | _,_ => None end
    end
  end.
Definition mux_did m (o : outcome) : mux :=
  match m_phase m, o with
  | Failed, _ => m
  | ph, H2Wrote n =>
      let k := m_link m in
      Mux (m_who m) (m_jobs m) (Link (k_watch k) (k_heard k) (k_magic k) (k_rest k) (k_said k) (skipn n (k_left k))) (m_ctl m) (m_pay m) (m_show m) ph
  | Live, H2Came y => match k_left (m_link m), mux_step m y with [], Some n => n | _,_ => fail m end
  | Live, H2Gone => match m_who m with
                  | Server => Mux (m_who m) (m_jobs m) (m_link m) (m_ctl m) (m_pay m) [] Done
                  | Client => fail m end
  | Done, _ => m
  end.
Definition mux_next m : order :=
  match m_phase m, k_left (m_link m) with
  | Failed, _ => H2Broken
  | _, (_ :: _) as w => H2Write w
  | Live, [] => H2Read
  | Done, [] => match m_show m with [] => H2Finished | rs => H2Report rs end
  end.
(** The report is shown once. *)
Definition mux_shown m := Mux (m_who m) (m_jobs m) (m_link m) (m_ctl m) (m_pay m) [] (m_phase m).

Definition blank_link who (magic : bool) := Link watch0 [] magic [] (prefix who) (prefix who).
Definition mux_server : option mux :=
  option_map (fun k => Mux Server [] k [] [] [] Live) (say Server (judge Server) empty_settings (blank_link Server true)).
(** The requests as they are released for writing, read back: each is for
    the target of its job, and there are no others. *)
Definition aims jobs os :=
  forallb (fun ij => let '(i,(m,a,p,_)) := ij in aimed m http_s a p (head_fields (request_of Client i os))) (numbered 1 jobs) &&
  forallb (fun e => existsb (fun ij => fst ij =? fst e) (numbered 1 jobs)) (half Local os).
Definition mux_client jobs : option mux :=
  match h2_open jobs with
  | Some x => match strip magic x with
      | Some w => match say Client (judge Client) w (blank_link Client false) with
          | Some k => if aims jobs (w_seen (k_watch k)) then Some (Mux Client jobs k [] [] [] Live) else None
          | None => None end
      | None => None end
  | None => None end.

(** ** Runs *)
Inductive act := Out (w : bytes) | Inn (y : bytes) | End | Show (rs : list (nat * nat * bytes)).
Inductive runs m0 : list act -> mux -> Prop :=
| R_open : runs m0 [] m0
| R_write t m w n : runs m0 t m -> mux_next m = H2Write w -> n <= length w -> runs m0 (t ++ [Out (firstn n w)]) (mux_did m (H2Wrote n))
| R_read t m y : runs m0 t m -> mux_next m = H2Read -> runs m0 (t ++ [Inn y]) (mux_did m (H2Came y))
| R_gone t m : runs m0 t m -> mux_next m = H2Read -> runs m0 (t ++ [End]) (mux_did m H2Gone)
| R_show t m rs : runs m0 t m -> mux_next m = H2Report rs -> runs m0 (t ++ [Show rs]) (mux_shown m).
Definition opened m := mux_server = Some m \/ exists jobs, mux_client jobs = Some m.
Definition wrote (t : list act) := flat_map (fun a => match a with Out w => w | _ => [] end) t.
Definition came (t : list act) := flat_map (fun a => match a with Inn y => y | _ => [] end) t.

Record held t m : Prop := {
  he_link : linked (m_who m) (judge (m_who m)) (m_link m);
  he_out : wrote t ++ k_left (m_link m) = k_said (m_link m);
  he_in : m_phase m <> Failed -> came t = k_heard (m_link m) }.

Lemma strip_ok p x r : strip p x = Some r -> x = p ++ r.
Proof.
  unfold strip. destruct (bytes_eqb _ _) eqn:E; [|discriminate]. apply bytes_eqb_eq in E. intros [= <-].
  rewrite E at 1. symmetry. apply firstn_skipn.
Qed.
Lemma blank_server app : linked Server app (blank_link Server true).
Proof. constructor. exists []. split; [constructor|]. split; [exists []; split; [reflexivity|constructor]|]. cbn. auto. Qed.
Lemma blank_client app : linked Client app (blank_link Client false).
Proof. constructor. exists []. split; [constructor|]. split; exists []; (split; [reflexivity|constructor]). Qed.
Lemma opened_held m : opened m -> held [] m.
Proof.
  intros [E|(jobs & E)].
  - unfold mux_server in E. destruct (say _ _ _ _) as [k|] eqn:S; [|discriminate]. injection E as <-.
    destruct (say_linked _ _ _ _ _ (blank_server _) S)
      as (L & H & A & B). constructor; cbn [m_who m_link m_phase]; [exact L| |].
    + rewrite A, B. reflexivity.
    + intros _. now rewrite H.
  - unfold mux_client in E. destruct (h2_open jobs) as [x|]; [|discriminate]. destruct (strip magic x) as [w|]; [|discriminate].
    destruct (say _ _ _ _) as [k|] eqn:S; [|discriminate]. destruct (aims _ _); [|discriminate]. injection E as <-.
    destruct (say_linked _ _ _ _ _ (blank_client _) S)
      as (L & H & A & B). constructor; cbn [m_who m_link m_phase]; [exact L| |].
    + rewrite A, B. reflexivity.
    + intros _. now rewrite H.
Qed.

(** What one successful reading step established. *)
Record stepped m y m' : Prop := {
  st_role : m_who m' = m_who m /\ m_jobs m' = m_jobs m /\ m_phase m' <> Failed;
  st_link : linked (m_who m) (judge (m_who m)) (m_link m) -> linked (m_who m) (judge (m_who m)) (m_link m');
  st_heard : k_heard (m_link m') = k_heard (m_link m) ++ y;
  st_said : exists u, k_said (m_link m') = k_said (m_link m) ++ u /\ k_left (m_link m') = k_left (m_link m) ++ u;
  st_calm : w_due (k_watch (m_link m')) = [];
  st_quiet : m_who m = Client -> local_heads (m_link m') = local_heads (m_link m);
  st_react : exists rs, react (m_who m) (m_jobs m) (k_heard (m_link m')) = Some (m_ctl m', m_pay m', rs) /\
    match m_phase m' with
    | Done => rs = Some (m_show m') /\
        all_told (w_snap (k_watch (m_link m'))) (w_seen (k_watch (m_link m'))) (numbered 1 (m_jobs m)) (m_show m') = true
    | _ => rs = None /\ m_show m' = [] end }.
Lemma say_fields who app y k k' : say who app y k = Some k' -> k_heard k' = k_heard k /\ k_said k' = k_said k ++ y /\ k_left k' = k_left k ++ y.
Proof. unfold say. destruct (say_frames _ _ _ _ _); [|discriminate]. intros [= <-]. auto. Qed.
Lemma hear_fields who app y k k' : hear who app y k = Some k' -> k_heard k' = k_heard k ++ y /\ k_said k' = k_said k /\ k_left k' = k_left k.
Proof.
  unfold hear. assert (G : forall z, match hear_frames (Datatypes.S (length z)) who app z (k_watch k) with
              | Some (w,r) => Some (Link w (k_heard k ++ y) false r (k_said k) (k_left k)) | None => None end = Some k' ->
     k_heard k' = k_heard k ++ y /\ k_said k' = k_said k /\ k_left k' = k_left k).
  { intros z. destruct (hear_frames _ _ _ _ _) as [[w r]|]; [|discriminate]. intros [= <-]. auto. }
  destruct (k_magic k); [|apply G]. destruct (expect _ _ _) as [| |[] z]; [intros [= <-]; auto|discriminate|apply G].
Qed.
Theorem step_facts m y m' : mux_step m y = Some m' -> stepped m y m'.
Proof.
  unfold mux_step. destruct (hear _ _ _ _) as [k|] eqn:H; [|discriminate].
  destruct (react _ _ _) as [[[c p] rs]|] eqn:R; [|discriminate].
  destruct (strip (m_ctl m) c) as [c'|]; [|discriminate]. destruct (strip (m_pay m) p) as [p'|]; [|discriminate].
  destruct (say _ _ _ _) as [k'|] eqn:S; [|discriminate]. destruct (_ && _) eqn:Q; [|discriminate]. intros E.
  apply andb_true_iff in Q as [Q1 Q2].
  destruct (hear_fields _ _ _ _ _ H) as (A1 & A2 & A3). destruct (say_fields _ _ _ _ _ S) as (B1 & B2 & B3).
  assert (P : exists out ph, m' = Mux (m_who m) (m_jobs m) k' c p out ph /\ ph <> Failed /\
    match ph with Done => rs = Some out /\ all_told (w_snap (k_watch k')) (w_seen (k_watch k')) (numbered 1 (m_jobs m)) out = true
      | _ => rs = None /\ out = [] end).
  { destruct rs as [out|].
    - destruct (all_told _ _ _ _) eqn:T; [|discriminate]. injection E as <-. exists out, Done. repeat split; auto. discriminate.
    - injection E as <-. exists [], Live. repeat split; auto. discriminate. }
  destruct P as (out & ph & -> & P1 & P2). constructor; cbn [m_who m_jobs m_phase m_link m_ctl m_pay m_show].
  - auto.
  - intros L. exact (proj1 (say_linked _ _ _ _ _ (proj1 (hear_linked _ _ _ _ _ L H)) S)).
  - now rewrite B1, A1.
  - exists (c' ++ p'). now rewrite B2, B3, A2, A3.
  - unfold calm in Q1. now destruct (w_due _).
  - intros W. rewrite W in Q2. now apply Nat.eqb_eq in Q2.
  - exists rs. rewrite B1. auto.
Qed.
Lemma did_role m o : m_who (mux_did m o) = m_who m /\ m_jobs (mux_did m o) = m_jobs m.
Proof.
  unfold mux_did. destruct (m_phase m), o; auto.
  - destruct (k_left _); [|auto]. destruct (mux_step m y) as [n|] eqn:E; [|auto]. destruct (step_facts _ _ _ E) as [(A & B & _)]. auto.
  - destruct (m_who m) eqn:W; cbn; auto.
Qed.

Theorem runs_held m0 t m : opened m0 -> runs m0 t m -> held t m.
Proof.
  intros O. induction 1 as [|t m w n R IH N L|t m y R IH N|t m R IH N|t m rs R IH N]; [now apply opened_held|..].
  all: destruct IH as [K A B]; unfold mux_next in N; unfold wrote, came in *.
  - assert (E : k_left (m_link m) = w /\ m_phase m <> Failed) by (destruct (m_phase m), (k_left (m_link m)); try discriminate; try (destruct (m_show m); discriminate); injection N as <-; split; auto; discriminate).
    destruct E as [E P].
    assert (F : mux_did m (H2Wrote n) = Mux (m_who m) (m_jobs m) (Link (k_watch (m_link m)) (k_heard (m_link m)) (k_magic (m_link m)) (k_rest (m_link m)) (k_said (m_link m)) (skipn n (k_left (m_link m)))) (m_ctl m) (m_pay m) (m_show m) (m_phase m)).
    { unfold mux_did. destruct (m_phase m); [reflexivity|reflexivity|contradiction]. }
    rewrite F. constructor; cbn [m_who m_link m_phase k_left k_said k_heard].
    + destruct K as [(l & K1 & K2)]. constructor. exists l. exact (conj K1 K2).
    + unfold wrote, came; rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, <- app_assoc, E, firstn_skipn. now rewrite <- E.
    + intros _. unfold wrote, came; rewrite flat_map_app. cbn [flat_map]. now rewrite app_nil_r, B.
  - destruct (m_phase m) eqn:P; [|destruct (k_left _); [destruct (m_show m)|]; discriminate|discriminate].
    destruct (k_left (m_link m)) eqn:E; [|discriminate]. unfold mux_did. rewrite P, E.
    destruct (mux_step m y) as [v|] eqn:S.
    + destruct (step_facts _ _ _ S) as [(W & J & F) L H (u & D1 & D2) _ _ _]. constructor.
      * rewrite W. auto.
      * unfold wrote, came; rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, D1, D2, E, <- A. now rewrite app_nil_r.
      * intros _. unfold wrote, came; rewrite flat_map_app. cbn [flat_map]. rewrite app_nil_r, H, B by discriminate. reflexivity.
    + constructor; cbn [fail m_who m_link m_phase]; [exact K| |congruence].
      unfold wrote, came; rewrite flat_map_app. cbn [flat_map]. now rewrite app_nil_r, E.
  - destruct (m_phase m) eqn:P; [|destruct (k_left _); [destruct (m_show m)|]; discriminate|discriminate].
    destruct (k_left (m_link m)) eqn:E; [|discriminate]. unfold mux_did. rewrite P.
    destruct (m_who m) eqn:W; constructor; cbn [fail m_who m_link m_phase]; rewrite ?W; auto; try congruence;
      unfold wrote, came; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r; [now rewrite E|now rewrite E|]. intros _. apply B. congruence.
  - constructor; cbn [mux_shown m_who m_link m_phase]; [exact K| |]; unfold wrote, came; rewrite flat_map_app; cbn [flat_map]; rewrite app_nil_r; auto.
Qed.

