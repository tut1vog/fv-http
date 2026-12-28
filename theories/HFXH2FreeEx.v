(** * HF-X-V: ends that conform, and ends that do not (file HFXH2FreeEx)

    - [skipped]: a server drops a frame of a stream that is over for it,
      and does not decode the field block.  A later request is then read,
      with no error anywhere, as one that the client never made.  The
      client conforms, and the server does not: that is the duty of
      RFC 9113 §4.3 and §5.1, to decode what is dropped;
    - [too_early], [too_late]: a table size applied at another moment
      than at the acknowledgement makes a refusal of what was said rightly,
      and no other meaning;
    - [own_limits]: both ends conform, the reader refuses a string that is
      longer than it takes, and has nothing else than what was said;
    - [told_truly]: that refusal has the reason it gives, and no other;
    - [own_ways]: two ends of which one takes more than the other, and
      which read the same frame alike;
    - [last_goes_up]: GOAWAYs of which the last stream goes up: the second
      cannot be read, so [HFXH2Accept.Descends] is needed. *)

From Stdlib Require Import List Bool Arith NArith ZArith Lia.
From FvHttp Require Import Bytes Spec HFUri HFH2Push HFH2Control HFH2State HFH2EnvelopeSignals HFXH2Unit HFXH2Wire HFXH2Same HFXH2Free HFXH2Tables HFXH2Accept HFXH2Into HFXH2Refuse HFXH2Ex.
From FvHttp Require HFH2Frames HFH2Envelope HFHpack HFHpackWire.
From Stdlib Require Ascii String.
Import ListNotations String.StringSyntax.
Local Open Scope nat_scope.
Local Abbreviation length := List.length.
Local Abbreviation Free := HFHpack.arbitrary.

Set Default Goal Selector "!".

(** ** Steps, computed *)
Definition istep1 (s : ist) (e : iev) : option ist :=
  match e with
  | ISay w txt x => if i_says s w then Some (Ist (at_end (i_txt s) w (i_txt s w ++ txt)) (i_put s) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s)) else None
  | IWrite w m => if i_says s w && (0 <? m) && (i_put s w + m <=? length (i_txt s w)) then Some (Ist (i_txt s) (at_end (i_put s) w (i_put s w + m)) (i_come s) (i_took s) (i_says s) (i_hears s) (i_net s)) else None
  | IArrive w m => if i_hears s (other w) && i_net s (other w) && (0 <? m) && (i_come s w + m <=? i_put s w) then Some (Ist (i_txt s) (i_put s) (at_end (i_come s) w (i_come s w + m)) (i_took s) (i_says s) (i_hears s) (i_net s)) else None
  | IRead w txt x kept => if i_hears s w && (i_took s w + length txt <=? i_come s (other w)) && bytes_eqb (firstn (length txt) (skipn (i_took s w) (i_txt s (other w)))) txt
                          then Some (Ist (i_txt s) (i_put s) (i_come s) (at_end (i_took s) w (i_took s w + length txt)) (i_says s) (i_hears s) (i_net s)) else None
  | IRefuse w why => if i_hears s w then Some (Ist (i_txt s) (i_put s) (i_come s) (i_took s) (i_says s) (at_end (i_hears s) w false) (i_net s)) else None
  | _ => None end.
Lemma istep1_step s e s' : istep1 s e = Some s' -> IStep s e s'.
Proof.
  destruct e as [w txt x|w m|w m|w txt x kept|w why|w|w c|w]; cbn [istep1]; try discriminate.
  - destruct (i_says s w) eqn:P; [|discriminate]. intros [= <-]. constructor. exact P.
  - destruct (_ && _) eqn:C; [|discriminate]. intros [= <-]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C M]. constructor; [exact C|apply Nat.ltb_lt; exact M|apply Nat.leb_le; exact L].
  - destruct (_ && _) eqn:C; [|discriminate]. intros [= <-]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C M]. apply andb_true_iff in C as [C N]. constructor; [exact C|exact N|apply Nat.ltb_lt; exact M|apply Nat.leb_le; exact L].
  - destruct (_ && _) eqn:C; [|discriminate]. intros [= <-]. apply andb_true_iff in C as [C L]. apply andb_true_iff in C as [C M]. constructor; [exact C|apply Nat.leb_le; exact M|apply bytes_eqb_eq; exact L].
  - destruct (i_hears s w) eqn:P; [|discriminate]. intros [= <-]. constructor. exact P.
Qed.
Fixpoint idrive (s : ist) (t : list iev) : option ist := match t with [] => Some s | e :: t => match istep1 s e with Some s1 => idrive s1 t | None => None end end.
Lemma idrive_runs t : forall t0 s s', IRun t0 s -> idrive s t = Some s' -> IRun (t0 ++ t) s'.
Proof.
  induction t as [|e t IH]; intros t0 s s' R D; cbn [idrive] in D; [injection D as <-; rewrite app_nil_r; exact R|]. destruct (istep1 s e) as [s1|] eqn:E; [|discriminate D].
  change (t0 ++ e :: t) with (t0 ++ [e] ++ t). rewrite app_assoc. refine (IH _ _ _ _ D). econstructor; [exact R|exact (istep1_step _ _ _ E)].
Qed.
(** The frames [l], each with a size to apply, for one decoder. *)
Fixpoint takes_ pol (c : dec) (l : list (bytes * option N)) : option (list frame_rec * dec) :=
  match l with
  | [] => Some ([], c)
  | (b, k) :: l =>
      match piece_from b with
      | None => None
      | Some p => match understand pol p k c with None => None | Some (c1, x) => match takes_ pol c1 l with Some (r, d) => Some ((p, k, x) :: r, d) | None => None end end end end.
Lemma takes_follow pol l : forall r0 c r d, Decodes pol r0 c -> Forall (framed HFXH2Ex.top) (map piece_of r0) -> takes_ pol c l = Some (r, d) -> Decodes pol (r0 ++ r) d /\ Forall (framed HFXH2Ex.top) (map piece_of (r0 ++ r)).
Proof.
  induction l as [|[b k] l IH]; intros r0 c r d D F E; cbn [takes_] in E; [injection E as <- <-; rewrite app_nil_r; auto|].
  unfold piece_from in E. destruct (HFH2Envelope.extract HFXH2Ex.top b) as [| |h pl [|? ?]] eqn:X; try discriminate. destruct (understand _ _ _ _) as [[c1 x]|] eqn:U; [|discriminate]. destruct (takes_ _ _ _) as [[r1 d1]|] eqn:T; [|discriminate]. injection E as <- <-.
  change (r0 ++ (?a :: r1)) with (r0 ++ [a] ++ r1). rewrite app_assoc. refine (IH _ _ _ _ _ _ T); [econstructor; eassumption|]. rewrite map_app. apply Forall_app. split; [exact F|]. constructor; [exact X|constructor].
Qed.
Definition means pol l : list (bytes * meaning) := match takes_ pol dec0 l with Some (r, _) => map (fun r => (pc_text (piece_of r), snd r)) r | None => [] end.
Definition ok pol l : bool := match takes_ pol dec0 l with Some _ => true | None => false end.
Lemma means_follow pol l : ok pol l = true -> exists r c, Follows_ pol HFXH2Ex.top r (means pol l) c.
Proof.
  unfold ok, means. destruct (takes_ _ _ _) as [[r d]|] eqn:T; [|discriminate]. intros _. destruct (takes_follow _ _ [] _ _ _ (De_none _) (Forall_nil _) T) as [D F]. exists r, d. constructor; [reflexivity|exact F|exact D].
Qed.
Definition send_ (l : list (bytes * meaning)) : list iev := map (fun r => ISay Client (fst r) (snd r)) l ++ let n := 24 + length (flat_map fst l) in [IWrite Client n; IArrive Client n].

(** ** A block dropped without being decoded *)
Definition f1 := head_ 1 5 (get_ ++ auth (B "a")).
Definition f2 := head_ 3 5 (get_ ++ auth (B "b")).
Definition f3 := head_ 5 5 (get_ ++ first_).
Definition meant := means lim [(f1, None); (f2, None); (f3, None)].
(** The decoder that never saw the second. *)
Definition behind := means lim [(f1, None); (f3, None)].
Definition mean_at (l : list (bytes * meaning)) n : meaning := match nth_error l n with Some r => snd r | None => None end.
Definition misled := send_ meant ++ [IRead Server f1 (mean_at behind 0) true; IRead Server f2 None true; IRead Server f3 (mean_at behind 1) true].
Definition asks who_ := Some (5, Msg (HFH2Frames.Fields (HFH2Frames.Headers true) [(B ":method", B "GET"); (B ":path", B "/"); (B ":scheme", B "http"); (B ":authority", who_)])).
(** The client asked "b" on stream 5; the server has it that "a" was
    asked.  Each of its frames was read by HF's rules but the second. *)
Theorem skipped : exists s, IRun misled s /\ SenderConforms Client misled /\ ok lim [(f1, None); (f3, None)] = true /\
  mean_at (isaid Client misled) 2 = asks (B "b") /\ mean_at (iread Server misled) 2 = asks (B "a") /\ octets (iread Server misled) = octets (isaid Client misled) /\ ~ Consistent Server misled /\ ~ ReceiverConforms Server misled.
Proof.
  destruct (idrive ist0 misled) as [s|] eqn:D; [|vm_compute in D; discriminate D]. pose proof (idrive_runs _ [] _ _ IR_here D) as R. cbn [app] in R. exists s. split; [exact R|].
  assert (C : SenderConforms Client misled).
  { destruct (means_follow lim [(f1, None); (f2, None); (f3, None)] ltac:(vm_compute; reflexivity)) as (r & c & F). exists lim, HFXH2Ex.top, r, c. assert (E : isaid Client misled = meant) by (vm_compute; reflexivity). rewrite E. exact F. }
  assert (N : ~ Consistent Server misled).
  { intros H. unfold Consistent in H. apply (f_equal (fun l => mean_at l 2)) in H. vm_compute in H. discriminate H. }
  split; [exact C|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|]. split; [exact N|]. intros V. exact (N (consistent _ _ Server R C V)).
Qed.

(** ** The size applied at another moment *)
Definition ack_ := frame_ 4 1 0 [].
Definition at_ (l : list (bytes * option N)) : dec := match takes_ Free dec0 l with Some (_, c) => c | None => dec0 end.
(** With no entry allowed, a block has to begin by saying so. *)
Definition none_ : option N := Some 0%N.
Definition takes_it (b : bytes) (c : dec) : bool := match piece_from b with Some p => match understand Free p None c with Some _ => true | None => false end | None => false end.
(** The reader has said that the table is to be empty, and holds the
    writer to it before the acknowledgement. *)
Theorem too_early : ok Free [(f1, None); (ack_, none_)] = true /\ takes_it f1 (at_ []) = true /\ takes_it f1 (at_ [(ack_, none_)]) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.
(** The reader has said that the table may be larger, and has not yet
    applied that at the acknowledgement. *)
Definition wide_ : option N := Some 8192%N.
Definition f4 := head_ 1 5 (map HFXH2Ex.o [63; 225; 63] ++ get_).
Theorem too_late : takes_it f4 (at_ [(ack_, wide_)]) = true /\ takes_it f4 (at_ [(ack_, None)]) = false.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** Limits of the reader's own *)
Definition small : HFHpack.policy := let b := HFHpackWire.Bound (Some 65536%N) (Some 8) in let v := HFHpackWire.Bound (Some 1%N) (Some 8) in HFHpack.Policy b b v b.
Definition f5 := head_ 1 5 (get_ ++ auth (B "example")).
Definition stopped := send_ (means lim [(f5, None)]) ++ [IRefuse Server TooMuch].
Theorem own_limits : (exists s, IRun stopped s /\ i_hears s Server = false) /\ SenderConforms Client stopped /\ ReceiverConforms Server stopped /\ Consistent Server stopped /\
  match piece_from f5 with Some p => only_limits small p None dec0 | None => False end.
Proof.
  split; [|split; [|split; [|split]]].
  - destruct (idrive ist0 stopped) as [s|] eqn:D; [|vm_compute in D; discriminate D]. exists s. split; [exact (idrive_runs _ [] _ _ IR_here D)|]. assert (E : option_map (fun s => i_hears s Server) (idrive ist0 stopped) = Some false) by (vm_compute; reflexivity). rewrite D in E. injection E as E. exact E.
  - destruct (means_follow lim [(f5, None)] ltac:(vm_compute; reflexivity)) as (r & c & F). exists lim, HFXH2Ex.top, r, c. assert (E : isaid Client stopped = means lim [(f5, None)]) by (vm_compute; reflexivity). rewrite E. exact F.
  - exists small, HFXH2Ex.top, [], dec0. constructor; [reflexivity|constructor|constructor].
  - reflexivity.
  - vm_compute. split; [reflexivity|discriminate].
Qed.

(** That refusal has the reason it gives; another reason, which [IRun]
    would let it write down as well, it has not. *)
Definition fresh := Loc peer0 dec0 dec0.
Lemma does_nothing pol limit who t : Forall (fun e => by_ who e = false) t -> Behaves pol limit who t fresh.
Proof. induction t as [|e t IH] using rev_ind; intros F; [constructor|]. apply Forall_app in F as [F1 F2]. inversion F2; subst. apply Be_else; auto. Qed.
Definition reading s y := Justified small HFXH2Ex.top Server fresh (due Server [] []) (waiting s Server) y.
Theorem told_truly : exists s, IRun (send_ (means lim [(f5, None)])) s /\ Behaves small HFXH2Ex.top Server (send_ (means lim [(f5, None)])) fresh /\ reading s TooMuch /\ ~ reading s NoFields /\ ~ reading s NoStream /\ ~ reading s NoFrame.
Proof.
  destruct (idrive ist0 (send_ (means lim [(f5, None)]))) as [s|] eqn:D; [|vm_compute in D; discriminate D]. exists s. split; [exact (idrive_runs _ [] _ _ IR_here D)|].
  assert (E : option_map (fun s => waiting s Server) (idrive ist0 (send_ (means lim [(f5, None)]))) = Some f5) by (vm_compute; reflexivity). rewrite D in E. injection E as E.
  assert (J : reading s TooMuch).
  { unfold reading. rewrite E. destruct (piece_from f5) as [p|] eqn:P; [|vm_compute in P; discriminate P]. vm_compute in P. injection P as <-. eapply Ju_limits with (pc := Piece _ _ f5); [vm_compute; reflexivity|]. vm_compute. split; [reflexivity|discriminate]. }
  split; [|split; [exact J|]].
  - apply does_nothing. repeat constructor.
  - unfold reading in *. repeat split; intros J'; pose proof (one_reason _ _ _ _ _ _ _ _ (due_head _ _ _) J J') as X; discriminate X.
Qed.
(** Two ends with other limits, and the same reading. *)
Definition own_way := send_ (means lim [(f1, None)]) ++ [IRead Server f1 (mean_at (means small [(f1, None)]) 0) true].
Theorem own_ways : (exists s, IRun own_way s) /\ SenderConforms Client own_way /\ ReceiverConforms Server own_way /\ mean_at (iread Server own_way) 0 = mean_at (isaid Client own_way) 0 /\ mean_at (isaid Client own_way) 0 <> None /\
  ok lim [(f5, None)] = true /\ ok small [(f5, None)] = false.
Proof.
  split; [|split; [|split; [|repeat split; try (vm_compute; reflexivity)]]].
  - destruct (idrive ist0 own_way) as [s|] eqn:D; [|vm_compute in D; discriminate D]. exists s. exact (idrive_runs _ [] _ _ IR_here D).
  - destruct (means_follow lim [(f1, None)] ltac:(vm_compute; reflexivity)) as (r & c & F). exists lim, HFXH2Ex.top, r, c. assert (E : isaid Client own_way = means lim [(f1, None)]) by (vm_compute; reflexivity). rewrite E. exact F.
  - destruct (means_follow small [(f1, None)] ltac:(vm_compute; reflexivity)) as (r & c & F). exists small, HFXH2Ex.top, r, c. assert (E : iread Server own_way = means small [(f1, None)]) by (vm_compute; reflexivity). rewrite E. exact F.
  - vm_compute. discriminate.
Qed.

(** ** The last stream goes up *)
Definition says_last n := Bye (Notice n 0 []).
Theorem last_goes_up : exists t s, URun t s /\ p_hears (u_end s Client) = true /\ nth_error (u_said s Server) (u_read s Client) = Some (0, says_last 3) /\ ~ Descends (u_said s Server) /\
  forall k s', ~ UStep s (URead Client (u_read s Client) 0 (says_last 3) k) s'.
Proof.
  eexists; eexists. split; [eapply (UR_step _ _ (URead Client 0 0 (says_last 1) true)); [eapply (UR_step _ _ (USay Server 1 0 (says_last 3))); [eapply (UR_step [] _ (USay Server 0 0 (says_last 1))); [constructor|]|]|]|].
  - apply (US_bye ust0 Server). reflexivity.
  - refine (US_bye _ Server _ _). reflexivity.
  - refine (US_told _ Client (Notice 1 0 []) _ _ _); [reflexivity|reflexivity|cbn; lia].
  - split; [reflexivity|]. split; [reflexivity|]. split.
    + intros D. specialize (D [(0, says_last 1)] (Notice 3 0 []) [] eq_refl). cbn in D. lia.
    + intros k s' S. inversion S as [| |w j x t P N (op & Q & _)|w j x P N V L|w g P N L| |]; subst; [discriminate Q|destruct L as [[_ L]|L]; discriminate L|cbn in L; lia].
Qed.
