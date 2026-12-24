(** * HF-II-E, language lookup (HF87; RFC 9110 §12.5.4, RFC 4647 §3.4)

    Filtering tells of each tag whether it is wanted; lookup takes one
    out of those that are there.

    - [subtags], [truncations]: a range, and what is left of it as it is
      cut down from the end;
    - [Looks]: the outcome for a priority list and the tags there are; a
      relation, for two tags may differ in case only;
    - [look]: the algorithm, and the proof that it is right;
    - [Priority]: the priority list of an Accept-Language field;
    - [by_lookup]: a server that chooses among its representations so, as
      a ranking for [HFNegotiate.choose]. *)

From Stdlib Require Import List Bool Arith Lia Permutation Sorted.
From FvHttp Require Import Bytes Abnf Grammar Spec SpRun Response H1Ser RSer Conditional Range Cache Origin Server Proxy ClientReq SenderRules
  HFContext HFStatus HFMethod HFUri HFVia HFSyntax HFField HFMultipart HFMedia HFRepr HFValidator HFAuth HFRequestFields HFAccept HFVary HFNegotiate.
From Stdlib Require String.
Import ListNotations String.StringSyntax.

(** ** Cutting a range down *)
Fixpoint split_at (sep : byte) (w : bytes) : list bytes :=
  match w with
  | [] => [[]]
  | b :: r => if byte_eqb b sep then [] :: split_at sep r else match split_at sep r with h :: t => (b :: h) :: t | [] => [[b]] end
  end.
(** Tags and ranges are compared without case. *)
Definition subtags (w : bytes) : list bytes := split_at x2d (lower w).
Definition singleton (s : bytes) : bool := length s =? 1.
(** All beginnings, the longest first. *)
Fixpoint shorter_rev (l : list bytes) : list (list bytes) := match l with [] => [] | _ :: r => match r with [] => [] | _ => rev r :: shorter_rev r end end.
(** A singleton goes together with the subtag after it, so nothing that
    was cut ends in one. *)
Definition truncations (r : bytes) : list (list bytes) := let l := subtags r in l :: filter (fun p => negb (singleton (last p []))) (shorter_rev (rev l)).
Example rfc_truncations : truncations (B "zh-Hant-CN-x-private1-private2") =
  [[B "zh"; B "hant"; B "cn"; B "x"; B "private1"; B "private2"]; [B "zh"; B "hant"; B "cn"; B "x"; B "private1"]; [B "zh"; B "hant"; B "cn"]; [B "zh"; B "hant"]; [B "zh"]].
Proof. vm_compute. reflexivity. Qed.

(** ** The outcome *)
Definition Tried (av : list bytes) (c : list bytes) (t : bytes) : Prop := In t av /\ subtags t = c.
(** The first of [cs] for which there is a tag. *)
Definition Found (av : list bytes) (cs : list (list bytes)) (t : bytes) : Prop :=
  exists pre c post, cs = pre ++ c :: post /\ Tried av c t /\ forall c' u, In c' pre -> ~ Tried av c' u.
(** None: nothing was found, and the default is due, which RFC 4647
    leaves to the protocol, and RFC 9110 to the server.  A default range
    (§3.4.1) is one more at the end of the list.  "*" is passed over; when
    nothing follows it that is the default as well. *)
Inductive Looks (av : list bytes) : list bytes -> option bytes -> Prop :=
| LK_end : Looks av [] None
| LK_star rs o : Looks av rs o -> Looks av (star :: rs) o
| LK_found r rs t : r <> star -> Found av (truncations r) t -> Looks av (r :: rs) (Some t)
| LK_next r rs o : r <> star -> (forall t, ~ Found av (truncations r) t) -> Looks av rs o -> Looks av (r :: rs) o.

Definition tag_is (c : list bytes) (t : bytes) : bool := eql (subtags t) c.
Fixpoint first_found (av : list bytes) (cs : list (list bytes)) : option bytes :=
  match cs with [] => None | c :: r => match find (tag_is c) av with Some t => Some t | None => first_found av r end end.
Fixpoint look (av : list bytes) (rs : list bytes) : option bytes :=
  match rs with [] => None | r :: l => if bytes_eqb r star then look av l else match first_found av (truncations r) with Some t => Some t | None => look av l end end.
Lemma first_found_ok av cs : match first_found av cs with Some t => Found av cs t | None => forall t, ~ Found av cs t end.
Proof.
  induction cs as [|c cs IH]; cbn [first_found]; [intros t (pre & c & post & E & _); destruct pre; discriminate E|].
  destruct (find (tag_is c) av) as [t|] eqn:F.
  - apply find_some in F as [I E]. apply eql_iff in E. exists [], c, cs. split; [reflexivity|]. split; [split; assumption|intros c' u []].
  - assert (N : forall u, ~ Tried av c u) by (intros u [I E]; pose proof (find_none _ _ F u I) as X; unfold tag_is in X; rewrite (proj2 (eql_iff _ _) E) in X; discriminate X).
    destruct (first_found av cs) as [t|].
    + destruct IH as (pre & c0 & post & -> & T & B0). exists (c :: pre), c0, post. split; [reflexivity|]. split; [exact T|]. intros c' u [<-|I]; [apply N|exact (B0 c' u I)].
    + intros t (pre & c0 & post & E & T & B0). destruct pre as [|c1 pre]; injection E as -> E; [exact (N t T)|]. subst cs. apply (IH t). exists pre, c0, post. split; [reflexivity|]. split; [exact T|]. intros c' u I. apply B0. right. exact I.
Qed.
Theorem look_ok av rs : Looks av rs (look av rs).
Proof.
  induction rs as [|r rs IH]; cbn [look]; [constructor|]. destruct (bytes_eqb r star) eqn:E; [apply bytes_eqb_eq in E; subst r; constructor; exact IH|].
  assert (N : r <> star) by (intros ->; discriminate E). pose proof (first_found_ok av (truncations r)) as H. destruct (first_found av (truncations r)); [apply LK_found|apply LK_next]; assumption.
Qed.
Lemma found_one av cs t u : Found av cs t -> Found av cs u -> subtags t = subtags u.
Proof.
  intros (p1 & c1 & q1 & E1 & T1 & B1) (p2 & c2 & q2 & E2 & T2 & B2). subst cs. revert p2 E2 B2. induction p1 as [|x p1 IH]; intros p2 E2 B2.
  - destruct p2 as [|y p2]; injection E2 as E2 E3; [destruct T1, T2; congruence|]. subst y. destruct (B2 c1 t (or_introl eq_refl) T1).
  - destruct p2 as [|y p2]; injection E2 as E2 E3; [subst x; destruct (B1 c2 u (or_introl eq_refl) T2)|]. apply (IH (fun c' w I => B1 c' w (or_intror I)) p2 E3). intros c' w I. apply B2. right. exact I.
Qed.
(** There is one outcome, up to case. *)
Theorem looks_one av rs o o' : Looks av rs o -> Looks av rs o' -> option_map subtags o = option_map subtags o'.
Proof.
  intros H. revert o'. induction H as [|rs o H IH|r rs t N F|r rs o N F H IH]; intros o' H'; inversion H'; subst; try congruence; auto; cbn.
  - f_equal. eapply found_one; eassumption.
  - exfalso. match goal with X : forall t, ~ Found _ _ t |- _ => exact (X _ F) end.
  - exfalso. eapply F. eassumption.
Qed.
(** What is found is there, and is the range or a beginning of it. *)
Theorem looks_from av rs t : Looks av rs (Some t) -> In t av /\ exists r, In r rs /\ r <> star /\ In (subtags t) (truncations r).
Proof.
  intros H. remember (Some t) as o eqn:E. induction H as [|rs o H IH|r rs u N F|r rs o N F H IH]; [discriminate E| | |].
  - destruct (IH E) as (I & r & J & X). split; [exact I|]. exists r. split; [right; exact J|exact X].
  - injection E as ->. destruct F as (pre & c & post & E & [I S0] & _). split; [exact I|]. exists r. split; [left; reflexivity|]. split; [exact N|]. rewrite E, S0. apply in_app_iff. right. left. reflexivity.
  - destruct (IH E) as (I & r' & J & X). split; [exact I|]. exists r'. split; [right; exact J|exact X].
Qed.
(** "de-ch" finds "de" or "de-CH", never "de-CH-1996"; the longer of two
    that are there; the next range only after all cuts of the first; and
    the singletons. *)
Example rfc_lookup : map (fun av => look av [B "zh-Hant-CN"]) [[B "zh"; B "zh-Hant"]; [B "zh"; B "zh-Hant-CN-x-a"]; [B "ja"]] = [Some (B "zh-Hant"); Some (B "zh"); None] /\
  look [B "zh"; B "fr"] [B "fr-FR"; B "zh-Hant"] = Some (B "fr") /\ look [B "de-CH-1996"] [B "de-ch"] = None /\ look [B "de"; B "DE-ch"] [B "de-CH"] = Some (B "DE-ch") /\
  look [B "en"; B "fr"] [star; B "fr"] = Some (B "fr") /\ look [B "en"] [star] = None /\ look [B "en-x"] [B "en-x-foo"] = None /\ look [B "ja"] ([B "fr-FR"; B "zh-Hant"] ++ [B "ja-JP"]) = Some (B "ja").
Proof. vm_compute. repeat split. Qed.

(** ** The priority list of a field

    The ranges by weight, the greatest first; of equal ones the order is
    open.  A range of weight 0 is no wish but a refusal (RFC 9110 §12.4.2):
    it is not looked for, and a tag it refuses is not taken, even as a cut
    of a longer range (HF-Q52). *)
Definition Priority (l : prefs) (rs : list bytes) : Prop :=
  exists l', Permutation (filter (fun x => negb (snd x =? 0)) l) l' /\ StronglySorted (fun a b => snd b <= snd a) l' /\ rs = map fst l'.
Definition refused (l : prefs) (t : bytes) : bool := existsb (fun x => rs_match basic (fst x) t) l && (language_weight basic l t =? 0).
Definition LookupFor (l : prefs) (av : list bytes) (o : option bytes) : Prop := exists rs, Priority l rs /\ Looks (filter (fun t => negb (refused l t)) av) rs o.
Fixpoint put (x : bytes * nat) (l : prefs) : prefs := match l with [] => [x] | y :: r => if snd y <=? snd x then x :: l else y :: put x r end.
Definition by_priority (l : prefs) : prefs := fold_right put [] (filter (fun x => negb (snd x =? 0)) l).
Lemma put_perm x l : Permutation (x :: l) (put x l).
Proof. induction l as [|y l IH]; cbn [put]; [reflexivity|]. destruct (_ <=? _); [reflexivity|]. rewrite perm_swap. constructor. exact IH. Qed.
Lemma put_sorted x l : StronglySorted (fun a b : bytes * nat => snd b <= snd a) l -> StronglySorted (fun a b => snd b <= snd a) (put x l).
Proof.
  induction l as [|y l IH]; intros H; cbn [put]; [repeat constructor|]. inversion H as [|y' l' H1 H2]; subst. destruct (Nat.leb_spec (snd y) (snd x)) as [L|L].
  - constructor; [exact H|]. constructor; [exact L|]. eapply Forall_impl; [|exact H2]. intros z Z. cbn beta in Z. lia.
  - constructor; [exact (IH H1)|]. eapply Permutation_Forall; [apply put_perm|]. constructor; [lia|exact H2].
Qed.
Theorem by_priority_ok l : Priority l (map fst (by_priority l)).
Proof.
  exists (by_priority l). split; [|split; [|reflexivity]]; unfold by_priority; induction (filter _ l) as [|x k IH]; cbn [fold_right]; [constructor| |constructor|].
  - rewrite <- put_perm. constructor. exact IH.
  - apply put_sorted. exact IH.
Qed.
Definition lookup (l : prefs) (av : list bytes) : option bytes := look (filter (fun t => negb (refused l t)) av) (map fst (by_priority l)).
Theorem lookup_ok l av : LookupFor l av (lookup l av).
Proof. exists (map fst (by_priority l)). split; [apply by_priority_ok|apply look_ok]. Qed.
(** It never gives a tag that is refused. *)
Theorem lookup_not_refused l av t : LookupFor l av (Some t) -> In t av /\ refused l t = false.
Proof. intros (rs & _ & H). apply looks_from in H as [I _]. apply filter_In in I as [I R]. split; [exact I|apply negb_true_iff; exact R]. Qed.
Example lookup_weights : lookup (read_prefs [B "da;q=0.5, en-gb;q=0.8, en;q=0.7"]) [B "da"; B "en"] = Some (B "en") /\ lookup (read_prefs [B "en-GB, en;q=0, fr;q=0.1"]) [B "en"; B "fr"] = Some (B "fr") /\
  lookup (read_prefs [B "zh-Hant-CN"]) [B "zh"; B "zh-Hant"] = Some (B "zh-Hant") /\ map (language_weight basic (read_prefs [B "zh-Hant-CN"])) [B "zh"; B "zh-Hant"] = [0; 0].
Proof. vm_compute. repeat split. Qed.

(** ** A server that uses it

    Lookup gives no weights, so to [HFNegotiate.Negotiates] the language
    is no field that is heeded: it ranks what the other fields leave.
    §12.5.4 has the choice of the scheme with the server, and §12.4.1 that
    a default is sent when nothing is found. *)
Definition languages_of (av : list variant) : list bytes := flat_map (fun v => ab_langs (vr_about v)) av.
Definition looked (p : wishes) (av : list variant) : option bytes := match ws_language p with Some l => lookup l (languages_of av) | None => None end.
Definition in_language (o : option bytes) (v : variant) : bool := match o with Some t => existsb (fun u => eql (subtags u) (subtags t)) (ab_langs (vr_about v)) | None => false end.
Definition by_lookup (av : list variant) (p : wishes) (v : variant) : nat := if in_language (looked p av) v then 1 else 0.
Definition choose_lookup (R : scheme_of_ranges) (strict : bool) (ds : list dim) (p : wishes) (av : list variant) : selection := choose R strict (by_lookup av) ds p av.
Theorem choose_lookup_ok R strict ds p av : RangesOk R -> Negotiates R Should ds p av (choose_lookup R strict ds p av).
Proof. intros K. apply choose_ok. exact K. Qed.
(** If a representation in the language that was found suits in the other
    fields, one in that language is sent. *)
Theorem lookup_sent R strict ds p av v u : choose_lookup R strict ds p av = Chosen v -> In u av -> (forall d, In d ds -> fitb R p d (vr_about u) = true) -> plain_due R p av = false ->
  in_language (looked p av) u = true -> in_language (looked p av) v = true.
Proof.
  intros H I F P L. destruct (choose_best R strict (by_lookup av) ds p av v u H I F P) as (Q & _). unfold by_lookup in Q. rewrite L in Q. destruct (in_language (looked p av) v); [reflexivity|lia].
Qed.
