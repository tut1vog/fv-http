(** * The request target, from the pointers of ngx_http_parse_request_line

    Independent of C, CompCert, VST and of the reference reader of fv-http:
    this file knows only [SpecRequestLine], the model the VST proof of the
    function is about.

    nginx does not keep the request target as one string.  It keeps
    pointers into the request line: [schema_start], [host_start],
    [host_end], [uri_start], [uri_end].  [r->unparsed_uri] is
    [uri_start .. uri_end), which is less than the target when the target
    has a scheme: for [http://a/p] it is [/p], and for [http://a] it is one
    of the two slashes after the scheme.

    - [Span m f a e]: the target is the bytes [a .. e) of the buffer, read
      off the pointers in [m]; one constructor per form.
    - [TargetP s t]: the function returned NGX_OK on [s] and [t] is that
      interval.
    - [thist]: a ghost, the input history: the bytes the function consumed
      while its state was one of a target ([in_tgt]).  No code reads it.
    - [target_hist]: the interval of the pointers holds exactly that
      history; [target_delimited]: it is a maximal run without space, CR
      and LF, with a space before it and one of the three after it.
    - [target_uri]: what [uri_start .. uri_end) is of it, form by form.
    - [target_caller]: the pointers the caller holds when the function
      returns NGX_OK give the same bytes in the caller's buffer, however
      the line was split into reads and moved between buffers. *)

From Stdlib Require Import String ZArith List Bool Lia.
From NginxFV Require Import SpecRequestLine SpecProcessLine SpecProcessLineMove.
From NginxFV Require SpecLineCaller.
Import ListNotations.
Open Scope Z_scope.

(** ** The program side *)

Inductive form := FOrigin | FAbsPath | FAbsBare | FAuthority.

(** [FAbsPath]: an absolute target with a path or a query; [FAbsBare]: one
    that ends after the authority: then the function points [uri_start] at
    the second slash of ["://"], before [host_end].  [FAuthority]: the
    target of CONNECT, where [uri_start] is the slash of ["HTTP/"]. *)
Inductive Span (m : st) : form -> Z -> Z -> Prop :=
  | SpOrigin a e : s_method m <> M_CONNECT -> s_ss m = PNull -> s_us m = PAt a -> s_ue m = PAt e ->
      Span m FOrigin a e
  | SpAbsPath a z e : s_method m <> M_CONNECT -> s_ss m = PAt a -> s_he m = PAt z -> s_us m = PAt z ->
      s_ue m = PAt e -> Span m FAbsPath a e
  | SpAbsBare a u z : s_method m <> M_CONNECT -> s_ss m = PAt a -> s_he m = PAt z -> s_us m = PAt u -> u < z ->
      Span m FAbsBare a z
  | SpAuthority a z : s_method m = M_CONNECT -> s_hs m = PAt a -> s_he m = PAt z -> Span m FAuthority a z.

Lemma span_det m f a e f' a' e' : Span m f a e -> Span m f' a' e' -> f = f' /\ a = a' /\ e = e'.
Proof. intros H H'. destruct H; destruct H'; repeat split; try congruence; exfalso; assert (z = u) by congruence; lia || (assert (u = z0) by congruence; lia). Qed.

Definition isb (c : Z) : Prop := 0 <= c <= 255.

(** The target of form [f] that a call on [s] leaves in the pointers. *)
Definition TargetF (f : form) (s t : list Z) : Prop :=
  Forall isb s /\ r_rc (parse s 0 fresh) = NGX_OK /\
  exists a e, Span (r_st (parse s 0 fresh)) f a e /\ t = seg s a e.

Definition TargetP (s t : list Z) : Prop := exists f, TargetF f s t.

Theorem target_det s t t' : TargetP s t -> TargetP s t' -> t = t'.
Proof.
  intros (f & _ & _ & a & e & H & ->) (f' & _ & _ & a' & e' & H' & ->).
  destruct (span_det _ _ _ _ _ _ _ H H') as (_ & -> & ->). reflexivity.
Qed.

(** ** The input history *)

Definition in_tgt (q : sst) : bool :=
  match q with
  | QSchema | QSchemaSl | QSchemaSlSl | QHostStart | QHost | QHostEnd | QIpLit | QPortStart | QPort
  | QAfterSlash | QCheckUri | QUri => true
  | _ => false
  end.

(** [run] with the ghost: a byte is recorded when the function goes on in
    a state of the target. *)
Fixpoint thist (bs : list Z) (k : Z) (l : list Z) (s : st) (g : list Z) : list Z :=
  match l with
  | [] => g
  | c :: l' =>
      match step bs k s c with
      | RCont s' => thist bs (k + 1) l' s' (if in_tgt (s_q s') then g ++ [c] else g)
      | _ => g
      end
  end.

Definition target_history (s : list Z) : list Z := thist s 0 s fresh [].

(** ** The invariant *)

Definition nosep (c : Z) : Prop := c <> 32 /\ c <> 13 /\ c <> 10.
Definition sep (c : Z) : Prop := c = 32 \/ c = 13 \/ c = 10.

Lemma skipn_nth_cons (l : list Z) n : (n < length l)%nat -> skipn n l = nth n l 0 :: skipn (S n) l.
Proof. revert n. induction l as [|x l IH]; intros [|n] H; cbn in *; try lia; [reflexivity|]. apply IH. lia. Qed.

Lemma usual_nosep c : isb c -> is_usual c = true -> nosep c.
Proof.
  intros H U. rewrite usual_spec in U by exact H. unfold unusual in U. unfold nosep. zb. lia.
Qed.

Section Inv.
  Variable bs : list Z.
  Local Abbreviation B k := (nth (Z.to_nat k) bs 0).

  (** A space before offset [k]. *)
  Definition spb (k : Z) : Prop := 1 <= k /\ B (k - 1) = 32.

  Definition Sg (a k : Z) (g : list Z) : Prop := spb a /\ a <= k <= blen bs /\ g = seg bs a k /\ Forall nosep g.

  Definition NoPtr (s : st) : Prop :=
    s_ss s = PNull /\ s_se s = PNull /\ s_hs s = PNull /\ s_he s = PNull /\ s_us s = PNull /\ s_ue s = PNull.

  (** [host_end] is where the authority ends. *)
  Definition AuthI (k : Z) (s : st) (g : list Z) : Prop :=
    s_he s = PNull /\
    ((s_method s = M_CONNECT /\ exists a, s_hs s = PAt a /\ a < k /\ Sg a k g) \/
     (s_method s <> M_CONNECT /\ exists a e, s_ss s = PAt a /\ s_se s = PAt e /\ a < e /\ e + 2 < k /\ B (e + 1) = 47 /\ Sg a k g)).

  Definition PathI (k : Z) (s : st) (g : list Z) : Prop :=
    s_method s <> M_CONNECT /\ exists a u, s_us s = PAt u /\ Sg a k g /\ a <= u < k /\
      ((s_ss s = PNull /\ u = a /\ B u = 47) \/ (s_ss s = PAt a /\ s_he s = PAt u /\ a < u /\ (B u = 47 \/ B u = 63))).

  (** What each form says of the bytes, and where the URI is. *)
  Definition FormI (s : st) (f : form) (a e : Z) : Prop :=
    match f with
    | FOrigin => B a = 47
    | FAbsPath => exists z, s_us s = PAt z /\ s_ue s = PAt e /\ a < z < e /\ (B z = 47 \/ B z = 63)
    | FAbsBare => exists u, s_us s = PAt u /\ s_ue s = PAt (u + 1) /\ a < u /\ u + 1 < e /\ B u = 47
    | FAuthority => True
    end.

  Definition EndI (s : st) (g : list Z) : Prop :=
    exists f a e, Span s f a e /\ Sg a e g /\ a < e < blen bs /\ sep (B e) /\ FormI s f a e.

  Definition Inv (k : Z) (s : st) (g : list Z) : Prop :=
    match s_q s with
    | QStart | QMethod => g = [] /\ NoPtr s /\ s_method s = M_UNKNOWN
    | QSpUri => g = [] /\ NoPtr s /\ s_method s <> M_CONNECT /\ spb k
    | QSpHost => g = [] /\ NoPtr s /\ s_method s = M_CONNECT /\ spb k
    | QSchema => s_method s <> M_CONNECT /\ s_he s = PNull /\ exists a, s_ss s = PAt a /\ a < k /\ Sg a k g
    | QSchemaSl => s_method s <> M_CONNECT /\ s_he s = PNull /\
        exists a, s_ss s = PAt a /\ s_se s = PAt (k - 1) /\ a < k - 1 /\ Sg a k g
    | QSchemaSlSl => s_method s <> M_CONNECT /\ s_he s = PNull /\
        exists a, s_ss s = PAt a /\ s_se s = PAt (k - 2) /\ a < k - 2 /\ B (k - 1) = 47 /\ Sg a k g
    | QHostStart => s_method s <> M_CONNECT /\ s_he s = PNull /\
        exists a, s_ss s = PAt a /\ s_se s = PAt (k - 3) /\ a < k - 3 /\ B (k - 2) = 47 /\ Sg a k g
    | QHost | QHostEnd | QIpLit | QPortStart | QPort => AuthI k s g
    | QAfterSlash | QCheckUri | QUri => PathI k s g
    | _ => EndI s g
    end.

  (** *** Moving the facts along *)

  Hypothesis Hbs : Forall isb bs.

  Lemma sg_snoc a k g c : Sg a k g -> k < blen bs -> c = B k -> nosep c -> Sg a (k + 1) (g ++ [c]).
  Proof.
    intros (P & R & -> & N) L -> Nc. pose proof (proj1 P) as A.
    split; [exact P|]. split; [lia|]. split.
    - rewrite (SpecLineCaller.seg_split bs a k (k + 1)) by lia. f_equal. unfold seg.
      replace (Z.to_nat (k + 1 - k)) with 1%nat by lia. unfold blen in L.
      rewrite (skipn_nth_cons bs (Z.to_nat k)) by lia. reflexivity.
    - apply Forall_app. split; [exact N|]. constructor; [exact Nc|constructor].
  Qed.

  Lemma sg_one k c : spb k -> k < blen bs -> c = B k -> nosep c -> Sg k (k + 1) [c].
  Proof.
    intros P L E N. apply (sg_snoc k k [] c); try assumption.
    split; [exact P|]. split; [lia|]. split; [|constructor].
    unfold seg. rewrite Z.sub_diag. reflexivity.
  Qed.

  Lemma spb_next k c : 0 <= k -> c = B k -> c = 32 -> spb (k + 1).
  Proof. intros H E E'. split; [lia|]. replace (k + 1 - 1) with k by lia. congruence. Qed.

  Lemma endi_keep s s' g : EndI s g -> s_method s' = s_method s -> s_ss s' = s_ss s -> s_hs s' = s_hs s ->
    s_he s' = s_he s -> s_us s' = s_us s -> s_ue s' = s_ue s -> EndI s' g.
  Proof.
    intros (f & a & e & Sp & SG & R & Se & F) E1 E2 E3 E4 E5 E6. exists f, a, e.
    split; [destruct Sp; [eapply SpOrigin|eapply SpAbsPath|eapply SpAbsBare|eapply SpAuthority]; rewrite ?E1, ?E2, ?E3, ?E4, ?E5, ?E6; eassumption|].
    split; [exact SG|]. split; [exact R|]. split; [exact Se|].
    destruct f; cbn [FormI] in *; rewrite ?E5, ?E6; exact F.
  Qed.

  (** CONNECT: [uri_start] and [uri_end] are overwritten at ["HTTP/"]. *)
  Lemma endi_connect s s' g : EndI s g -> s_method s = M_CONNECT -> s_method s' = s_method s ->
    s_hs s' = s_hs s -> s_he s' = s_he s -> EndI s' g.
  Proof.
    intros (f & a & e & Sp & SG & R & Se & F) M E1 E3 E4. destruct Sp as [| | |a z M' Ha Hz]; try contradiction.
    exists FAuthority, a, z. split; [apply SpAuthority; congruence|]. auto.
  Qed.

  Lemma pathi_snoc k s s' g c : PathI k s g -> k < blen bs -> c = B k -> nosep c -> s_method s' = s_method s ->
    s_ss s' = s_ss s -> s_he s' = s_he s -> s_us s' = s_us s -> PathI (k + 1) s' (g ++ [c]).
  Proof.
    intros (M & a & u & U & SG & R & H) L E N E1 E2 E3 E4. split; [congruence|].
    exists a, u. rewrite E2, E3, E4. split; [exact U|]. split; [apply sg_snoc; assumption|]. split; [lia|exact H].
  Qed.

  Lemma pathi_origin k s' c : spb k -> k < blen bs -> c = B k -> c = 47 -> s_method s' <> M_CONNECT ->
    s_ss s' = PNull -> s_us s' = PAt k -> PathI (k + 1) s' [c].
  Proof.
    intros P L E C M E1 E2. split; [exact M|]. exists k, k. split; [exact E2|].
    split; [apply sg_one; try assumption; unfold nosep; lia|]. split; [lia|]. left. repeat split; congruence.
  Qed.

  Lemma pathi_end k s s' g : PathI k s g -> k < blen bs -> sep (B k) -> s_method s' = s_method s ->
    s_ss s' = s_ss s -> s_he s' = s_he s -> s_us s' = s_us s -> s_ue s' = PAt k -> EndI s' g.
  Proof.
    intros (M & a & u & U & SG & R & H) L Se E1 E2 E3 E4 E5.
    destruct H as [(H1 & -> & H2)|(H1 & H2 & H3 & H4)].
    - exists FOrigin, a, k. split; [apply SpOrigin; congruence|]. split; [exact SG|]. split; [lia|]. split; [exact Se|exact H2].
    - exists FAbsPath, a, k. split; [apply (SpAbsPath _ a u k); congruence|]. split; [exact SG|]. split; [lia|]. split; [exact Se|].
      exists u. repeat split; try congruence; try lia; exact H4.
  Qed.

  Lemma auth_snoc k s s' g c : AuthI k s g -> k < blen bs -> c = B k -> nosep c -> s_method s' = s_method s ->
    s_ss s' = s_ss s -> s_se s' = s_se s -> s_hs s' = s_hs s -> s_he s' = s_he s -> AuthI (k + 1) s' (g ++ [c]).
  Proof.
    intros (He & H) L E N E1 E2 E3 E4 E5. split; [congruence|]. rewrite E1, E2, E3, E4.
    destruct H as [(M & a & Ha & R & SG)|(M & a & e & Ha & He' & R & R' & Be & SG)].
    - left. split; [exact M|]. exists a. split; [exact Ha|]. split; [lia|]. apply sg_snoc; assumption.
    - right. split; [exact M|]. exists a, e. repeat (split; [first [assumption|lia]|]). apply sg_snoc; assumption.
  Qed.

  Lemma auth_connect k s' c : spb k -> k < blen bs -> c = B k -> nosep c -> s_method s' = M_CONNECT ->
    s_hs s' = PAt k -> s_he s' = PNull -> AuthI (k + 1) s' [c].
  Proof.
    intros P L E N M H1 H2. split; [exact H2|]. left. split; [exact M|]. exists k. split; [exact H1|]. split; [lia|].
    apply sg_one; assumption.
  Qed.

  Lemma auth_path k s s' g c : AuthI k s g -> k < blen bs -> c = B k -> (c = 47 \/ c = 63) -> s_method s <> M_CONNECT ->
    s_method s' = s_method s -> s_ss s' = s_ss s -> s_he s' = PAt k -> s_us s' = PAt k -> PathI (k + 1) s' (g ++ [c]).
  Proof.
    intros (He & H) L E C M E1 E2 E3 E4. destruct H as [(M' & _)|(_ & a & e & Ha & He' & R & R' & Be & SG)]; [contradiction|].
    split; [congruence|]. exists a, k. split; [exact E4|]. split; [apply sg_snoc; try assumption; unfold nosep; lia|]. split; [lia|].
    right. split; [congruence|]. split; [exact E3|]. split; [lia|]. rewrite <- E. exact C.
  Qed.

  Lemma auth_bare k s s' g : AuthI k s g -> k < blen bs -> B k = 32 -> s_method s <> M_CONNECT ->
    s_method s' = s_method s -> s_ss s' = s_ss s -> s_he s' = PAt k -> s_us s' = padd (s_se s) 1 -> s_ue s' = padd (s_se s) 2 ->
    EndI s' g.
  Proof.
    intros (He & H) L C M E1 E2 E3 E4 E5. destruct H as [(M' & _)|(_ & a & e & Ha & He' & R & R' & Be & SG)]; [contradiction|].
    rewrite He' in E4, E5. cbn [padd] in E4, E5.
    exists FAbsBare, a, k. split; [apply (SpAbsBare _ a (e + 1) k); try congruence; lia|]. split; [exact SG|]. split; [lia|].
    split; [left; exact C|]. exists (e + 1). split; [exact E4|]. split; [rewrite E5; f_equal; lia|]. repeat split; try lia; exact Be.
  Qed.

  Lemma auth_authority k s s' g : AuthI k s g -> k < blen bs -> B k = 32 -> s_method s = M_CONNECT ->
    s_method s' = s_method s -> s_hs s' = s_hs s -> s_he s' = PAt k -> EndI s' g.
  Proof.
    intros (He & H) L C M E1 E2 E3. destruct H as [(_ & a & Ha & R & SG)|(M' & _)]; [|contradiction].
    exists FAuthority, a, k. split; [apply SpAuthority; congruence|]. split; [exact SG|]. split; [lia|]. split; [left; exact C|exact Logic.I].
  Qed.

  (** [sw_host_start] after ["://"]: the authority so far is empty. *)
  Lemma auth_enter k s s' g : s_method s <> M_CONNECT -> s_he s = PNull ->
    (exists a, s_ss s = PAt a /\ s_se s = PAt (k - 3) /\ a < k - 3 /\ B (k - 2) = 47 /\ Sg a k g) ->
    s_method s' = s_method s -> s_ss s' = s_ss s -> s_se s' = s_se s -> s_he s' = s_he s -> AuthI k s' g.
  Proof.
    intros M He (a & Ha & Hs & R & Be & SG) E1 E2 E3 E4. split; [congruence|]. right. split; [congruence|].
    exists a, (k - 3). split; [congruence|]. split; [congruence|]. split; [lia|]. split; [lia|].
    split; [replace (k - 3 + 1) with (k - 2) by lia; exact Be|exact SG].
  Qed.

  Local Ltac nsep :=
    first [ solve [eapply usual_nosep; eassumption]
          | solve [unfold nosep; unfold is_alpha, is_upper, is_digit, is_ctl in *; zb; lia] ].

  Lemma step_inv k s g c : 0 <= k < blen bs -> c = B k -> Inv k s g ->
    match step bs k s c with
    | RCont s' => Inv (k + 1) s' (if in_tgt (s_q s') then g ++ [c] else g)
    | RDone s' => EndI s' g
    | RErr _ _ => True
    end.
  Proof.
    intros Hk Hc I.
    assert (Cb : isb c). { subst c. rewrite Forall_forall in Hbs. apply Hbs, nth_In. unfold blen in Hk. lia. }
    unfold Inv in I.
    assert (AH : s_q s = QHostStart -> AuthI k (set_hs s (PAt k)) g).
    { intros Q. rewrite Q in I. destruct I as (M & He & H). apply (auth_enter k s); auto. }
    destruct (s_q s) eqn:Q.
    all: unfold step; rewrite Q; unfold port_start, port, uri_end, host_start, host, host_end, after_host.
    all: repeat match goal with
         | |- context [match method_of ?x with _ => _ end] => let E := fresh "E" in destruct (method_of x) eqn:E
         | |- context [if ?b then _ else _] =>
             match b with in_tgt _ => fail 1 | _ => let E := fresh "E" in destruct b eqn:E end
         end; try exact Logic.I.
    all: unfold Inv; st_simpl; rewrite ?Q; cbn [in_tgt].
    all: try (specialize (AH eq_refl)).
    all: try solve [eapply endi_keep; [eassumption|st_simpl; reflexivity..]].
    all: try solve [eapply pathi_snoc; [eassumption|lia|assumption|nsep|st_simpl; reflexivity..]].
    all: try solve [eapply pathi_end; [eassumption|lia|unfold sep; rewrite <- Hc; zb; lia|st_simpl; reflexivity..]].
    all: try solve [eapply auth_snoc; [eassumption|lia|assumption|nsep|st_simpl; reflexivity..]].
    all: try solve [eapply auth_path; [eassumption|lia|assumption|zb; lia|st_simpl; zb; assumption|st_simpl; reflexivity..]].
    all: try solve [eapply auth_bare; [eassumption|lia|rewrite <- Hc; zb; assumption|st_simpl; zb; assumption|st_simpl; reflexivity..]].
    all: try solve [eapply auth_authority; [eassumption|lia|rewrite <- Hc; zb; assumption|st_simpl; zb; assumption|st_simpl; reflexivity..]].
    all: try solve [eapply endi_connect; [eassumption|st_simpl; zb; assumption|st_simpl; reflexivity..]].
    all: repeat match goal with H : exists _, _ |- _ => destruct H | H : _ /\ _ |- _ => destruct H end; try subst g; zb.
    all: try contradiction.
    all: repeat match goal with |- _ /\ _ => split end; try reflexivity; try assumption.
    all: try solve [eapply spb_next; [|eassumption|]; lia].
    all: try match goal with H : NoPtr _ |- _ => destruct H as (P1 & P2 & P3 & P4 & P5 & P6) end.
    all: try congruence; cbn [app].
    all: try solve [match goal with H : s_method _ = M_UNKNOWN |- _ => rewrite H; discriminate end].
    all: try solve [eapply pathi_origin; [eassumption|lia|assumption|assumption|st_simpl; assumption|st_simpl; assumption|st_simpl; reflexivity]].
    all: try solve [eapply auth_connect; [eassumption|lia|assumption|nsep|st_simpl; assumption|st_simpl; reflexivity|st_simpl; assumption]].
    1: exists k; split; [reflexivity|]; split; [lia|]; apply sg_one; [assumption|lia|assumption|nsep].
    all: match goal with H : s_ss _ = PAt ?a |- _ => exists a end; split; [assumption|].
    all: repeat match goal with
         | |- _ < _ /\ _ => split; [lia|]
         | |- (_ = PAt _) /\ _ => split; [first [f_equal; lia|etransitivity; [eassumption|f_equal; lia]]|]
         | |- nth _ bs 0 = 47 /\ _ => split; [match goal with |- nth (Z.to_nat ?z) bs 0 = _ =>
               first [replace z with k by lia; congruence|replace z with (k - 1) by lia; assumption] end|]
         end.
    all: apply sg_snoc; [assumption|lia|assumption|nsep].
  Qed.

  (** *** The whole call *)

  Lemma run_inv l : forall k s g, 0 <= k -> l = skipn (Z.to_nat k) bs -> k <= blen bs -> Inv k s g ->
    match run bs k l s with
    | ODone _ s' => EndI s' (thist bs k l s g)
    | _ => True
    end.
  Proof.
    induction l as [|c l IH]; intros k s g Hk El Lk I; cbn [run thist]; [exact Logic.I|].
    assert (L : k < blen bs).
    { destruct (Z.eq_dec k (blen bs)) as [->|N]; [|lia]. unfold blen in El. rewrite Nat2Z.id, skipn_all in El. discriminate. }
    rewrite (skipn_nth_cons bs (Z.to_nat k)) in El by (unfold blen in L; lia). injection El as Ec El.
    pose proof (step_inv k s g c (conj Hk L) Ec I) as I'. destruct (step bs k s c) as [s'|s'|rc s']; [|exact I'|exact Logic.I].
    apply IH; [lia| |lia|exact I']. replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia. exact El.
  Qed.
End Inv.

(** ** What NGX_OK says about the pointers *)

Lemma parse_done s p0 s0 : r_rc (parse s p0 s0) = NGX_OK ->
  exists k m, run s p0 (skipn (Z.to_nat p0) s) s0 = ODone k m /\
    forall f a e, Span m f a e -> Span (r_st (parse s p0 s0)) f a e /\
      s_us (r_st (parse s p0 s0)) = s_us m /\ s_ue (r_st (parse s p0 s0)) = s_ue m.
Proof.
  unfold parse.
  destruct (run s p0 (skipn (Z.to_nat p0) s) s0) as [k m|k m|rc m] eqn:E; intros H.
  - discriminate H.
  - exists k, m. split; [reflexivity|]. intros f a e Sp. cbn [finish r_st].
    split; [|destruct (s_re m); split; reflexivity].
    destruct Sp; [eapply SpOrigin|eapply SpAbsPath|eapply SpAbsBare|eapply SpAuthority]; destruct (s_re m); st_simpl; eassumption.
  - exfalso. apply run_err_rc in E. cbn [finish r_rc] in H. unfold NGX_OK in H. lia.
Qed.

(** For a line that starts at any offset, with any [request_start] left
    by the bytes skipped before it. *)
Lemma end_at s p0 x : Forall isb s -> 0 <= p0 <= blen s -> r_rc (parse s p0 (fresh_rs x)) = NGX_OK ->
  EndI s (r_st (parse s p0 (fresh_rs x))) (thist s p0 (skipn (Z.to_nat p0) s) (fresh_rs x) []).
Proof.
  intros Hs Hp H. destruct (parse_done s p0 _ H) as (k & m & E & K).
  assert (I0 : Inv s p0 (fresh_rs x) []) by (cbn; repeat split; reflexivity).
  pose proof (run_inv s Hs _ p0 (fresh_rs x) [] ltac:(lia) eq_refl ltac:(lia) I0) as R.
  rewrite E in R. destruct R as (f & a & e & Sp & SG & B & Se & F).
  destruct (K f a e Sp) as (Sp' & U1 & U2). exists f, a, e. split; [exact Sp'|]. split; [exact SG|]. split; [exact B|].
  split; [exact Se|]. destruct f; cbn [FormI] in *; rewrite ?U1, ?U2; exact F.
Qed.

Theorem target_end s : Forall isb s -> r_rc (parse s 0 fresh) = NGX_OK ->
  EndI s (r_st (parse s 0 fresh)) (target_history s).
Proof. intros Hs H. exact (end_at s 0 PNull Hs ltac:(unfold blen; lia) H). Qed.

(** Every accepted line has a target. *)
Theorem target_total s : Forall isb s -> r_rc (parse s 0 fresh) = NGX_OK -> TargetP s (target_history s).
Proof.
  intros Hs H. destruct (target_end s Hs H) as (f & a & e & Sp & (_ & _ & E & _) & _).
  exists f. split; [exact Hs|]. split; [exact H|]. exists a, e. split; assumption.
Qed.

(** The interval of the pointers is the input history. *)
Theorem target_hist s t : TargetP s t -> t = target_history s.
Proof. intros T. pose proof T as (f & Hs & H & _). exact (target_det s _ _ T (target_total s Hs H)). Qed.

(** A maximal run without separators: [t] is what stands between the
    space(s) after the method and the next space, CR or LF. *)
Theorem target_delimited s t : TargetP s t ->
  exists p c r, s = p ++ [32] ++ t ++ c :: r /\ t <> [] /\ Forall nosep t /\ sep c.
Proof.
  intros T. pose proof T as (f0 & Hs & H & _). rewrite (target_hist s t T).
  destruct (target_end s Hs H) as (f & a & e & _ & ((A1 & A2) & A3 & E & N) & L & Se & _).
  remember (target_history s) as g eqn:Eg. clear Eg T t f0 H.
  exists (firstn (Z.to_nat (a - 1)) s), (nth (Z.to_nat e) s 0), (skipn (S (Z.to_nat e)) s).
  unfold blen in *. split; [|split; [|split; [exact N|exact Se]]].
  - rewrite <- (firstn_skipn (Z.to_nat (a - 1)) s) at 1. f_equal.
    rewrite skipn_nth_cons by lia. rewrite A2. cbn [app]. f_equal.
    replace (S (Z.to_nat (a - 1))) with (Z.to_nat a) by lia.
    rewrite <- (skipn_nth_cons s (Z.to_nat e)) by lia. rewrite E. unfold seg.
    rewrite <- (firstn_skipn (Z.to_nat (e - a)) (skipn (Z.to_nat a) s)) at 1. f_equal.
    rewrite skipn_skipn. f_equal. lia.
  - intros ->. symmetry in E. apply (f_equal (@length Z)) in E. unfold seg in E.
    rewrite length_firstn, length_skipn in E. cbn in E. lia.
Qed.

(** ** [uri_start .. uri_end) in the target *)

(** The bytes nginx stores as [r->unparsed_uri]. *)
Definition uri_bytes (s : list Z) (m : st) : list Z :=
  match s_us m, s_ue m with PAt u, PAt e => seg s u e | _, _ => [] end.

(** Origin-form: the URI is the target, which begins with a slash.
    Absolute-form with a path or query: a proper suffix, from the first
    slash or question mark after the authority on.  Without one: the URI
    is a slash and stands inside the target, which does not end there. *)
Theorem target_uri f s t : TargetF f s t ->
  let u := uri_bytes s (r_st (parse s 0 fresh)) in
  match f with
  | FOrigin => u = t /\ exists r, t = 47 :: r
  | FAbsPath => exists p b r, t = p ++ u /\ p <> [] /\ u = b :: r /\ (b = 47 \/ b = 63)
  | FAbsBare => u = [47] /\ exists p q, t = p ++ u ++ q /\ p <> [] /\ q <> []
  | FAuthority => True
  end.
Proof.
  intros (Hs & H & a & e & Sp & ->). cbv zeta.
  destruct (target_end s Hs H) as (f' & a' & e' & Sp' & ((A0 & _) & A & _) & L & _ & F).
  destruct (span_det _ _ _ _ _ _ _ Sp Sp') as (<- & <- & <-). unfold blen in *.
  assert (SL : forall i j, 0 <= i < j -> j <= Z.of_nat (length s) -> seg s i j = nth (Z.to_nat i) s 0 :: seg s (i + 1) j).
  { intros i j I J. unfold seg. rewrite (skipn_nth_cons s (Z.to_nat i)) by lia.
    replace (Z.to_nat (j - i)) with (S (Z.to_nat (j - (i + 1)))) by lia. cbn [firstn]. do 3 f_equal. lia. }
  assert (NE : forall i j, 0 <= i < j -> j <= Z.of_nat (length s) -> seg s i j <> []) by (intros i j I J; rewrite SL by assumption; discriminate).
  unfold uri_bytes. destruct f; cbn [FormI] in F.
  - inversion Sp as [a0 e0 M S1 U1 U2| | |]; subst. rewrite U1, U2. split; [reflexivity|]. rewrite SL, F by lia. eauto.
  - destruct F as (z & -> & -> & R & B). exists (seg s a z), (nth (Z.to_nat z) s 0), (seg s (z + 1) e).
    split; [apply SpecLineCaller.seg_split; lia|]. split; [apply NE; lia|]. split; [apply SL; lia|exact B].
  - destruct F as (u & -> & -> & R1 & R2 & B).
    assert (U : seg s u (u + 1) = [47]) by (rewrite SL, B by lia; unfold seg; rewrite Z.sub_diag; reflexivity).
    split; [exact U|]. exists (seg s a u), (seg s (u + 1) e). split; [|split; apply NE; lia].
    rewrite <- (SpecLineCaller.seg_split s u (u + 1) e) by lia. apply SpecLineCaller.seg_split; lia.
  - exact Logic.I.
Qed.

(** ** The caller's pointers (M13) *)

(** The interval in the caller's buffer, from the fields the last call
    left there. *)
Definition TargetC (c : SpecLineCaller.cfg) (t : list Z) : Prop :=
  let r := parse (SpecLineCaller.cbuf c) (SpecLineCaller.c_pos c) (SpecLineCaller.c_m c) in
  Forall isb (SpecLineCaller.c_w c) /\ r_rc r = NGX_OK /\
  exists f a e, Span (r_st r) f a e /\ t = seg (SpecLineCaller.cbuf c) a e.

Lemma pshift_inv d p z : pshift d p = PAt z -> p = PAt (z + d).
Proof. destruct p; cbn [pshift]; intros H; try discriminate. injection H as <-. f_equal. lia. Qed.

Lemma span_shift d m f a e : Span (shift d m) f a e -> Span m f (a + d) (e + d).
Proof.
  intros H. inversion H as [a0 e0 M S1 U1 U2|a0 z e0 M S1 H1 U1 U2|a0 u z M S1 H1 U1 L|a0 z M H1 H2]; subst;
    cbn [shift s_method s_ss s_hs s_he s_us s_ue] in *;
    repeat match goal with H : pshift _ _ = PAt _ |- _ => apply pshift_inv in H end.
  - apply SpOrigin; try assumption. destruct (s_ss m); [discriminate|reflexivity|discriminate].
  - eapply SpAbsPath; eassumption.
  - eapply SpAbsBare; try eassumption. lia.
  - eapply SpAuthority; eassumption.
Qed.

(** However the line was read and the buffer emptied or moved: the
    caller's pointers give, in its buffer, the target of one call on the
    whole stream. *)
Theorem target_caller w c t : SpecLineCaller.LStar (SpecLineCaller.Cfg w 0 0 PNull 0 fresh) c ->
  TargetC c t -> TargetP (SpecLineCaller.c_w c) t.
Proof.
  intros St (Hs & Hr & f & a & e & Sp & ->).
  assert (Z0 : 0 <= 0 <= blen w) by (unfold blen; lia).
  assert (Na : r_rc (parse (SpecLineCaller.cbuf c) (SpecLineCaller.c_pos c) (SpecLineCaller.c_m c)) <> NGX_AGAIN) by (rewrite Hr; discriminate).
  destruct (SpecLineCaller.line_caller 0 w c Z0 St Na) as (R1 & _).
  pose proof Sp as Sp0.
  rewrite (SpecLineCaller.line_caller_state 0 w c Z0 St Na) in Sp. apply span_shift in Sp.
  pose proof (SpecLineCaller.inv_star 0 _ _ (SpecLineCaller.inv_init 0 w Z0) St) as I.
  pose proof (proj1 I) as D.
  assert (OK : r_rc (parse (SpecLineCaller.c_w c) 0 fresh) = NGX_OK) by congruence.
  exists f. split; [exact Hs|]. split; [exact OK|]. exists (a + SpecLineCaller.c_d c), (e + SpecLineCaller.c_d c).
  split; [exact Sp|]. unfold SpecLineCaller.cbuf.
  rewrite (Z.add_comm a), (Z.add_comm e). apply SpecLineCaller.seg_skipn; [lia|].
  (* the interval is inside the buffer *)
  pose proof (SpecLineCaller.line_buffer 0 c I) as LB. rewrite LB in Hr, Sp0. destruct I as (_ & (P0 & Pb & _) & _).
  assert (Hb : Forall isb (SpecLineCaller.cbuf c)).
  { unfold SpecLineCaller.cbuf. rewrite <- (firstn_skipn (Z.to_nat (SpecLineCaller.c_d c)) (SpecLineCaller.c_w c)) in Hs.
    apply Forall_app in Hs. exact (proj2 Hs). }
  destruct (end_at _ _ _ Hb (conj (proj1 P0) (Z.le_trans _ _ _ (proj2 P0) Pb)) Hr) as (f' & a' & e' & Sp' & ((A0 & _) & A & _) & _).
  destruct (span_det _ _ _ _ _ _ _ Sp0 Sp') as (_ & Ea & _). lia.
Qed.

(** ** Which targets the function takes *)

(** The byte after the method and its spaces decides: a slash or a letter,
    or a host for CONNECT.  So the asterisk-form ([OPTIONS *]) is refused. *)
Example star_refused : r_rc (parse (str "OPTIONS * HTTP/1.1" ++ [13; 10]) 0 fresh) = INVALID_REQUEST.
Proof. vm_compute. reflexivity. Qed.

Example star_connect_refused : r_rc (parse (str "CONNECT * HTTP/1.1" ++ [13; 10]) 0 fresh) = INVALID_REQUEST.
Proof. vm_compute. reflexivity. Qed.

Theorem no_star f s : TargetF f s [42] -> f = FAuthority.
Proof.
  intros TF. pose proof (target_uri f s [42] TF) as U. cbv zeta in U. destruct f.
  - destruct U as (_ & r & E). discriminate E.
  - destruct U as (p & b & r & E & Np & Eu & _). rewrite Eu in E. destruct p as [|x [|y p]]; [contradiction|discriminate E|discriminate E].
  - destruct U as (Eu & p & q & E & Np & _). rewrite Eu in E. destruct p as [|x [|y p]]; [contradiction|discriminate E|discriminate E].
  - reflexivity.
Qed.

(** The intervals are not empty notions: one accepted line per form. *)
Definition line (x : string) : list Z := str x ++ [13; 10].
Lemma all_isb s : forallb (fun c => (0 <=? c) && (c <=? 255)) s = true -> Forall isb s.
Proof. intros H. apply Forall_forall. intros c Hc. rewrite forallb_forall in H. specialize (H c Hc). unfold isb. lia. Qed.

Local Ltac ex a e C := split; [apply all_isb; vm_compute; reflexivity|split; [vm_compute; reflexivity|
  exists a, e; split; [eapply C; vm_compute; first [reflexivity|discriminate]|vm_compute; reflexivity]]].

Example ex_origin : TargetF FOrigin (line "GET /p?q HTTP/1.1") (str "/p?q").
Proof. ex 4 8 SpOrigin. Qed.
Example ex_abs_path : TargetF FAbsPath (line "GET http://a:80/p HTTP/1.1") (str "http://a:80/p").
Proof. ex 4 17 SpAbsPath. Qed.
Example ex_abs_query : TargetF FAbsPath (line "GET http://a?q HTTP/1.1") (str "http://a?q").
Proof. ex 4 14 SpAbsPath. Qed.
Example ex_abs_bare : TargetF FAbsBare (line "GET http://a HTTP/1.1") (str "http://a").
Proof. ex 4 12 SpAbsBare. Qed.
Example ex_authority : TargetF FAuthority (line "CONNECT a:443 HTTP/1.1") (str "a:443").
Proof. ex 8 13 SpAuthority. Qed.
Example ex_http09 : TargetF FOrigin (line "GET /p") (str "/p").
Proof. ex 4 6 SpOrigin. Qed.

(** Absolute-form: the URI is not the target. *)
Example ex_uri_differs :
  uri_bytes (line "GET http://a/p HTTP/1.1") (r_st (parse (line "GET http://a/p HTTP/1.1") 0 fresh)) = str "/p" /\
  TargetP (line "GET http://a/p HTTP/1.1") (str "http://a/p").
Proof. split; [vm_compute; reflexivity|]. exists FAbsPath. ex 4 14 SpAbsPath. Qed.
