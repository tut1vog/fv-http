(** RFC 9112 §§2.2, 5.1, 5.2. Request receiver, outside message/http. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Exec Sound Complete
  Response HFContext HFServerRead HFSeq HFIngressRun HFIngressDecision HFIngressReview HFIngressChecked.
Import ListNotations.

(** Locate the first header octet, using exactly the receiver's
    request-line and leading-empty-line rules. *)
Fixpoint start p fuel x : option (reqline * bytes) :=
  match fuel with
  | 0 => None
  | S f =>
      match pline p PStart x with
      | LOk [] y => if skip_leading_empty p then start p f y else None
      | LOk c y => option_map (fun r => (r,y)) (reqline_exec p c)
      | _ => None
      end
  end.

Lemma start_ok p x rl y f : length x < f ->
  (start p f x = Some (rl,y) <-> ReqStart p x rl y).
Proof.
  intros L. split.
  - revert x L. induction f; intros x L; [lia|].
    cbn [start]. destruct (pline p PStart x) as [c z| |] eqn:E; try discriminate.
    destruct c as [|b c].
    + destruct (skip_leading_empty p) eqn:S; [|discriminate].
      intros H. eapply RS_skip; [exact S|exact E|]. apply IHf; [|exact H].
      unfold pline in E. pose proof (line_length _ _ _ _ _ E). lia.
    + destruct (reqline_exec p _) eqn:R; [|discriminate].
      intros H. inversion H; subst. eapply RS_line; [eassumption|now apply reqline_exec_sound].
  - intros H. revert f L. induction H as [x z rl y S E H IH|x c z rl E R];
      intros [|f] L; try lia; cbn [start]; rewrite E.
    + rewrite S. apply IH. unfold pline in E. pose proof (line_length _ _ _ _ _ E). lia.
    + pose proof (ReqLine_nonempty _ _ _ R). destruct c; [contradiction|].
      rewrite (reqline_exec_complete _ _ _ R). reflexivity.
Qed.

Inductive event :=
| Fresh (name raw : bytes)
| Continuation (line : bytes)
| ColonGap.

(** A continuation can only follow a named field. Leading whitespace
    lines are either skipped whole or stop recognition. Neither the
    body nor a partial final line is examined as a field. *)
Fixpoint scan (p : Profile) fuel (pending : bool) x : list event :=
  match fuel with
  | 0 => []
  | S f =>
      match pline p PFields x with
      | LOk (b::c) y =>
          if is_sp_htab b then
            if pending then Continuation (b::c) :: scan p f true y
            else if consume_ws_lines p then scan p f false y else []
          else
            match split_first COLON (b::c) with
            | Some (n,r) =>
                if ws_name_ok n then [ColonGap]
                else if matchb field_name n then Fresh n r :: scan p f true y else []
            | None => []
            end
      | _ => []
      end
  end.

Definition events p x :=
  match start p (S (length x)) x with
  | Some ((_,_,(1,_)), y) => scan p (S (length y)) false y
  | _ => []
  end.

Lemma gap_test n w : matches field_name n -> w <> [] ->
  forallb is_sp_htab w = true -> ws_name_ok (n ++ w) = true.
Proof.
  intros M N W. unfold ws_name_ok.
  rewrite (rtrim_app_ws _ _ (alpha_ok_sound _ _ _ token_not_sp_htab M) W).
  rewrite skipn_app, skipn_all, Nat.sub_diag. cbn [skipn app].
  apply matchb_spec in M. rewrite M, W, (proj2 (bytes_eqb_eq _ _) eq_refl).
  destruct w; [contradiction|reflexivity].
Qed.

Lemma gap_here p f h x y n w r :
  pline p PFields x = LOk (n ++ w ++ COLON :: r) y ->
  matches field_name n -> w <> [] -> forallb is_sp_htab w = true ->
  scan p (S f) h x = [ColonGap].
Proof.
  intros E M N W. cbn [scan]. rewrite E.
  pose proof (alpha_ok_sound _ _ _ token_not_sp_htab M) as A.
  pose proof (alpha_ok_sound _ _ _ token_not_colon M) as C.
  destruct n as [|b n]; [exfalso; eapply not_nullable_nonempty; [exact token_nn|exact M|reflexivity]|].
  inversion A as [|? ? B _]; subst. unfold not_sp_htab in B. apply negb_true_iff in B.
  cbn [app]. rewrite B.
  replace (b :: n ++ w ++ COLON :: r) with (((b::n) ++ w) ++ COLON :: r)
    by (cbn; now rewrite app_assoc).
  rewrite split_first_app.
  - now rewrite (gap_test _ _ M N W).
  - intro I. apply in_app_or in I as [I|I].
    + eapply Forall_forall in C; [|exact I]. unfold not_colon in C.
      rewrite (proj2 (byte_eqb_eq _ _) eq_refl) in C. discriminate.
    + eapply forallb_forall in W; [|exact I]. discriminate.
Qed.

(** A path through earlier recognized lines. Stops at an empty line,
    a bad name or a gap, regardless of any following octets. *)
Inductive reaches (p : Profile) : bool -> bytes -> bool -> bytes -> Prop :=
| Here h x : reaches p h x h x
| Skip x b c y h z :
    pline p PFields x = LOk (b::c) y -> is_sp_htab b = true ->
    consume_ws_lines p = true -> reaches p false y h z -> reaches p false x h z
| Named i x b c n r y h z :
    pline p PFields x = LOk (b::c) y -> is_sp_htab b = false ->
    split_first COLON (b::c) = Some (n,r) -> ws_name_ok n = false ->
    matches field_name n -> reaches p true y h z -> reaches p i x h z
| Fold x b c y h z :
    pline p PFields x = LOk (b::c) y -> is_sp_htab b = true ->
    reaches p true y h z -> reaches p true x h z.

Lemma through p i x h z a : reaches p i x h z ->
  (forall f, In a (scan p (S f) h z)) ->
  forall fuel, length x < fuel -> In a (scan p fuel i x).
Proof.
  intros R. induction R as [|x b c y h z E B W R IH|i x b c n r y h z E B D G M R IH|
    x b c y h z E B R IH]; intros A [|f] L; try lia; [apply A| | |];
    cbn [scan]; rewrite E,B; unfold pline in E; pose proof (line_length _ _ _ _ _ E).
  - rewrite W. apply IH; auto; lia.
  - apply matchb_spec in M. rewrite D,G,M. right. apply IH; auto; lia.
  - right. apply IH; auto; lia.
Qed.

Lemma recorded p x m t v y h z a :
  ReqStart p x (m,t,(1,v)) y -> reaches p false y h z ->
  (forall f, In a (scan p (S f) h z)) -> In a (events p x).
Proof.
  intros R T A. unfold events. rewrite (proj2 (start_ok _ _ _ _ _ (Nat.lt_succ_diag_r _)) R).
  apply (through _ _ _ _ _ _ T A). lia.
Qed.

(** Replay into raw field values, most recent field first. No field
    interpretation or forwarding takes place during this operation.
    Like Spec.F_obs_fold each step chooses its own positive SP count. *)
Inductive replay : list field -> list event -> list field -> Prop :=
| Done acc : replay acc [] acc
| Add acc n r es out : replay ((n,r)::acc) es out ->
    replay acc (Fresh n r::es) out
| Join acc n r c k es out :
    replay ((n,rtrim r ++ repeat SP (S k) ++ ltrim c)::acc) es out ->
    replay ((n,r)::acc) (Continuation c::es) out.

Lemma replay_clean acc es out : replay acc es out -> ~ In ColonGap es.
Proof. induction 1; cbn; intuition discriminate. Qed.

Definition folded es := exists c, In (Continuation c) es.
Definition fields_of p (out : list field) :=
  map (fun nr => (fst nr, trim (fvalue p PFields (snd nr)))) (rev out).

(** A prefix result includes the raw unfolded lines on the replacement
    path. On a successful folded read the same values must be used.
    With no diagnosed issue the original decision is preserved. *)
Definition lines_checked p declines lim lv e x v :=
  let es := events p x in
  ((In ColonGap es \/ folded es) /\ v = SRefuse (Some 400)) \/
  (~ In ColonGap es /\ checked p declines lim lv e x v /\
   (folded es -> unfold_obs_fold_fields p = true /\
    exists out, replay [] es out /\
      forall q rest close, v = SRead q rest close -> req_fields q = fields_of p out)).

Theorem gap_priority p declines lim lv e x v m t minor y h z n w r tail :
  ReqStart p x (m,t,(1,minor)) y -> reaches p false y h z ->
  pline p PFields z = LOk (n ++ w ++ COLON :: r) tail ->
  matches field_name n -> w <> [] -> forallb is_sp_htab w = true ->
  lines_checked p declines lim lv e x v -> v = SRefuse (Some 400).
Proof.
  intros R T E M N W [[_ V]|[G _]]; [exact V|].
  exfalso. apply G. eapply recorded; [exact R|exact T|].
  intro f. rewrite (gap_here _ _ _ _ _ _ _ _ E M N W). now left.
Qed.

Theorem fold_choices p declines lim lv e x v m t minor y z b c tail :
  ReqStart p x (m,t,(1,minor)) y -> reaches p false y true z ->
  pline p PFields z = LOk (b::c) tail -> is_sp_htab b = true ->
  lines_checked p declines lim lv e x v ->
  v = SRefuse (Some 400) \/
  (unfold_obs_fold_fields p = true /\ exists out, replay [] (events p x) out /\
    forall q rest close, v = SRead q rest close -> req_fields q = fields_of p out).
Proof.
  intros R T E B [[_ V]|[_ [_ F]]]; [now left|].
  right. apply F. exists (b::c). eapply recorded; [exact R|exact T|].
  intro f. cbn [scan]. rewrite E,B. now left.
Qed.

Lemma issue_dec es : (In ColonGap es \/ folded es) \/
  (~ In ColonGap es /\ ~ folded es).
Proof.
  unfold folded. induction es as [|[n r|c|] es IH]; cbn.
  - right. split; [tauto|intros [? H]; contradiction].
  - destruct IH as [[G|[b F]]|[G F]].
    + left. left. auto.
    + left. right. exists b. auto.
    + right. split; [intuition discriminate|].
      intros [b [H|H]]; [discriminate|apply F; eauto].
  - left. right. exists c. auto.
  - left. left. auto.
Qed.

Theorem lines_total p declines lim lv e x :
  exists v, lines_checked p declines lim lv e x v.
Proof.
  destruct (issue_dec (events p x)) as [I|[G F]].
  - exists (SRefuse (Some 400)). now left.
  - destruct (HFIngressChecked.total p declines lim lv e x) as [v C].
    exists v. right. split; [exact G|]. split; [exact C|]. contradiction.
Qed.

Theorem unchanged p declines lim lv e x v :
  ~ In ColonGap (events p x) -> ~ folded (events p x) ->
  (lines_checked p declines lim lv e x v <-> checked p declines lim lv e x v).
Proof. unfold lines_checked. tauto. Qed.

(** Conversely each diagnosis has a source line on a reachable path. *)
Definition source p h x a :=
  match a with
  | ColonGap => exists n w r y,
      pline p PFields x = LOk (n ++ w ++ COLON :: r) y /\
      matches field_name n /\ w <> [] /\ forallb is_sp_htab w = true
  | Continuation line => exists b c y,
      h = true /\ line = b::c /\ pline p PFields x = LOk line y /\ is_sp_htab b = true
  | Fresh n r => exists y,
      pline p PFields x = LOk (n ++ COLON::r) y /\ matches field_name n
  end.

Lemma scan_source p f i x a :
  In a (scan p f i x) ->
  exists h z, reaches p i x h z /\ source p h z a.
Proof.
  revert i x. induction f as [|f IH]; intros i x; cbn [scan]; [contradiction|].
  destruct (pline p PFields x) as [[|b c] y| |] eqn:E; try contradiction.
  destruct (is_sp_htab b) eqn:B.
  - destruct i.
    + intros [<-|I].
      * exists true,x. split; [constructor|]. cbn [source]. eauto 8.
      * destruct (IH _ _ I) as (h&z&R&S). exists h,z. split; [eapply Fold; eauto|exact S].
    + destruct (consume_ws_lines p) eqn:W; [|contradiction].
      intro I. destruct (IH _ _ I) as (h&z&R&S). exists h,z. split; [eapply Skip; eauto|exact S].
  - destruct (split_first COLON (b::c)) as [[n r]|] eqn:D; [|contradiction].
    destruct (ws_name_ok n) eqn:G.
    + intros [<-|[]]. exists i,x. split; [constructor|]. cbn [source].
      unfold ws_name_ok in G. rewrite !andb_true_iff in G. destruct G as [[[M N] W] A].
      apply bytes_eqb_eq in A. apply split_first_spec in D.
      exists (rtrim n),(skipn (length (rtrim n)) n),r,y.
      rewrite D, <- A, <- app_assoc in E. split; [exact E|].
      split; [now apply matchb_spec|]. split; [|exact W].
      destruct (skipn _ _); [discriminate|congruence].
    + destruct (matchb field_name n) eqn:M; [|contradiction]. apply matchb_spec in M.
      intros [<-|I].
      * exists i,x. split; [constructor|]. cbn [source].
        apply split_first_spec in D. rewrite D in E. eauto.
      * destruct (IH _ _ I) as (h&z&R&S). exists h,z. split; [eapply Named; eauto|exact S].
Qed.

Theorem event_source p x a : In a (events p x) ->
  exists m t minor y h z, ReqStart p x (m,t,(1,minor)) y /\
    reaches p false y h z /\ source p h z a.
Proof.
  unfold events. destruct (start p _ x) as [[[[m t] [v minor]] y]|] eqn:R; [|contradiction].
  destruct v as [|[|v]]; try contradiction. intros I.
  destruct (scan_source _ _ _ _ _ I) as (h&z&T&S).
  exists m,t,minor,y,h,z. split; [|auto].
  apply (start_ok _ _ _ _ _ (Nat.lt_succ_diag_r _)). exact R.
Qed.
