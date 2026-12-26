(** RFC 7541 §§6.2.3, 7.1.3 and RFC 9204 §7.1.3.
    Keep labels attached to occurrences during hop-by-hop removal. *)
From Stdlib Require Import List Bool.
From FvHttp Require Import Bytes Spec H1Ser HFH3Fields HFTranslateFields
  HFHpack HFQpackSection.
Import ListNotations.

Definition tagged := (field * bool)%type.
Definition secret mode := match mode with Never => true | _ => false end.
Definition htag (m : marked) : tagged := (fst m,secret (snd m)).
Definition hfields r := map htag (fields r).
Definition qfields ls (fs : list field) : list tagged :=
  combine fs (map never_index ls).
Definition values (xs : list tagged) := map fst xs.
Definition clean (x : tagged) : tagged :=
  ((lower (fst (fst x)),snd (fst x)),snd x).
Definition select local opts (xs : list tagged) :=
  map clean (filter (fun x => keep local opts (lower (fst (fst x)))) xs).
Definition relay local xs := select local (conn_options (values xs)) xs.

Theorem h_values r : values (hfields r) = plain r.
Proof. unfold values,hfields,plain. rewrite map_map. reflexivity. Qed.

Lemma q_values t b ls fs :
  Forall2 (fun l f => materialize t b l = Some f) ls fs ->
  values (qfields ls fs) = fs.
Proof. induction 1; [reflexivity|]. cbn in *. now f_equal. Qed.

Theorem decoded_values t p s fs : decode_section t p s = Decoded fs ->
  values (qfields (lines s) fs) = fs.
Proof. intros H. eapply q_values. exact (proj2 (proj2 (decode_valid _ _ _ _ H))). Qed.

Lemma projected local opts xs :
  values (select local opts xs) =
  encode_names (filter (fun f => keep local opts (lower (fst f))) (values xs)).
Proof.
  induction xs as [|[[k v] n] xs IH]; [reflexivity|].
  unfold select,values,encode_names in *. cbn [filter map fst].
  destruct (keep local opts (lower k)); [|exact IH].
  cbn [map]. now f_equal.
Qed.

Theorem same_projection local xs :
  values (relay local xs) = converted local (values xs).
Proof. apply projected. Qed.

Definition safe (x y : tagged) := fst x = fst y /\ (snd x = true -> snd y = true).
Definition covers local xs ys := Forall2 safe (relay local xs) ys.

Theorem complete local xs ys : covers local xs ys ->
  values ys = converted local (values xs).
Proof.
  rewrite <- same_projection. unfold covers. induction 1; [reflexivity|].
  destruct H as [E _]. unfold values in *; cbn [map]. now rewrite E, IHForall2.
Qed.

Lemma occurrence xs ys : Forall2 safe xs ys -> forall i x,
  nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ safe x y.
Proof.
  induction 1 as [|x y xs ys S _ IH]; intros [|i] a E; try discriminate.
  - injection E as <-. exists y. auto.
  - exact (IH _ _ E).
Qed.

Lemma at_q ls fs i x : nth_error (qfields ls fs) i = Some x ->
  exists l, nth_error ls i = Some l /\ never_index l = snd x.
Proof.
  revert ls fs. induction i; intros [|l ls] [|f fs] E; try discriminate.
  - injection E as <-. exists l. auto.
  - exact (IHi _ _ E).
Qed.

Theorem to_qpack local xs ls fs i f :
  covers local xs (qfields ls fs) ->
  nth_error (relay local xs) i = Some (f,true) ->
  exists l, nth_error ls i = Some l /\ never_index l = true.
Proof.
  intros C I. destruct (occurrence _ _ C _ _ I) as (y & J & _ & Y).
  destruct (at_q _ _ _ _ J) as (l & L & N).
  exists l. split; [exact L|rewrite N; auto].
Qed.

Theorem to_hpack local xs r i f :
  covers local xs (hfields r) ->
  nth_error (relay local xs) i = Some (f,true) ->
  nth_error (fields r) i = Some (f,Never).
Proof.
  intros C I. destruct (occurrence _ _ C _ _ I) as (y & J & E & Y).
  unfold hfields in J. rewrite nth_error_map in J.
  destruct (nth_error (fields r) i) as [[g rep]|]; [|discriminate].
  injection J as <-. cbn in E,Y. subst g. specialize (Y eq_refl).
  destruct rep; try discriminate. reflexivity.
Qed.

Definition literal_for (x : tagged) := Literal (snd x) (fst x).
Definition literals xs := map literal_for xs.
Lemma literal_values xs :
  qfields (literals xs) (values xs) = xs.
Proof.
  induction xs as [|[f b] xs IH]; [reflexivity|].
  change ((f,b)::qfields (literals xs) (values xs) = (f,b)::xs). now rewrite IH.
Qed.
Theorem can_copy local xs t b :
  let ys := relay local xs in
  expand t b (literals ys) = Some (converted local (values xs)) /\
  covers local xs (qfields (literals ys) (values ys)).
Proof.
  cbn zeta. rewrite literal_values,<-same_projection. unfold covers.
  induction (relay local xs) as [|[f n] zs [A C]]; [split; constructor|].
  split.
  - change (match expand t b (literals zs) with
            | Some fs => Some (f::fs) | None => None end = Some (f::values zs)).
    rewrite A. reflexivity.
  - constructor; [split; auto|assumption].
Qed.

(** Identical octets do not erase the label of the second occurrence. *)
Definition duplicate : field := ([x78],[x76]).
Definition both := [(duplicate,false);(duplicate,true)].
Example not_interchangeable : ~ covers (fun _ => false) both (rev both).
Proof.
  intros H. change (Forall2 safe both (rev both)) in H.
  inversion H as [|a b l r _ T]; subst.
  inversion T as [|x y u v [_ F] _]; subst. discriminate (F eq_refl).
Qed.
