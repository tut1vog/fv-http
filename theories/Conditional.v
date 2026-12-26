(** * Validators and conditional requests (RFC 9110 §5.6.7, §8.8, §13)

    - HTTP-date (§5.6.7): [http_date now u] reads the three formats a
      recipient MUST accept (IMF-fixdate, rfc850-date, asctime-date) into
      seconds since 0000-01-01T00:00:00Z in the proleptic Gregorian
      calendar, so that dates before 1970 are read too (§5.6.7 sets no
      lower bound); Unix time is this minus [unix_offset].  For rfc850-date the two-digit
      year is resolved against the recipient's clock [now] with the
      50-year rule ([rfc850_year_window]).
    - Entity tags (§8.8.3): [etag_list u] reads "*" or a list of
      entity-tags, quote-aware (an opaque-tag may contain "," and "\").
      Strong and weak comparison (§8.8.3.2).
    - Preconditions (§13.1, §13.2): [eval_pre] evaluates If-Match,
      If-Unmodified-Since, If-None-Match, If-Modified-Since and If-Range
      in the order of §13.2.2, giving [PProceed honor_range],
      [PNotModified] (304) or [PFailed] (412).  The "MUST ignore" rules
      are theorems: each ignored field can be removed without changing
      the outcome. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
Import ListNotations.

(** ** Digits and fixed tokens *)

Definition dig (b : byte) : option nat :=
  let n := bnat b in if (48 <=? n) && (n <=? 57) then Some (n - 48) else None.

Fixpoint read_num (k : nat) (u : bytes) : option (nat * bytes) :=
  match k with
  | 0 => Some (0, u)
  | S k' =>
      match u with
      | b :: u' =>
          match dig b, read_num k' u' with
          | Some d, Some (n, r) => Some (d * 10 ^ k' + n, r)
          | _, _ => None
          end
      | [] => None
      end
  end.

Fixpoint read_lit (l u : bytes) : option bytes :=
  match l with
  | [] => Some u
  | c :: l' => match u with b :: u' => if byte_eqb b c then read_lit l' u' else None | [] => None end
  end.

Definition bytes_of (s : list nat) : bytes := map (fun n => match Byte.of_nat n with Some b => b | None => x30 end) s.

(** Month names, Jan = 1. *)
Definition months : list bytes :=
  map bytes_of
    [[74;97;110]; [70;101;98]; [77;97;114]; [65;112;114]; [77;97;121]; [74;117;110];
     [74;117;108]; [65;117;103]; [83;101;112]; [79;99;116]; [78;111;118]; [68;101;99]].

Fixpoint read_month_from (k : nat) (ms : list bytes) (u : bytes) : option (nat * bytes) :=
  match ms with
  | [] => None
  | m :: ms' => match read_lit m u with Some r => Some (k, r) | None => read_month_from (S k) ms' u end
  end.

Definition read_month (u : bytes) : option (nat * bytes) := read_month_from 1 months u.

(** day-name = Mon..Sun; day-name-l = Monday..Sunday. *)
Definition day_names : list bytes :=
  map bytes_of [[77;111;110]; [84;117;101]; [87;101;100]; [84;104;117]; [70;114;105]; [83;97;116]; [83;117;110]].
Definition day_names_l : list bytes :=
  map bytes_of
    [[77;111;110;100;97;121]; [84;117;101;115;100;97;121]; [87;101;100;110;101;115;100;97;121];
     [84;104;117;114;115;100;97;121]; [70;114;105;100;97;121]; [83;97;116;117;114;100;97;121];
     [83;117;110;100;97;121]].

Fixpoint read_one_of (ls : list bytes) (u : bytes) : option bytes :=
  match ls with
  | [] => None
  | l :: ls' => match read_lit l u with Some r => Some r | None => read_one_of ls' u end
  end.

Definition s_GMT : bytes := bytes_of [71; 77; 84].

(** ** Civil time *)

Definition leap (y : nat) : bool := (y mod 4 =? 0) && (negb (y mod 100 =? 0) || (y mod 400 =? 0)).

Definition month_days (y m : nat) : nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if leap y then 29 else 28
  | _ => 0
  end.

Fixpoint days_before_year (y : nat) : nat :=
  match y with 0 => 0 | S y' => days_before_year y' + (if leap y' then 366 else 365) end.

Fixpoint days_before_month (y m : nat) : nat :=
  match m with 0 | 1 => 0 | S m' => days_before_month y m' + month_days y m' end.

(** Days from 0000-01-01 (proleptic Gregorian) to 1970-01-01. *)
Definition epoch_days : nat := days_before_year 1970.

(** Seconds from 0000-01-01 to 1970-01-01: 719528 days. *)
Definition unix_offset : nat := epoch_days * 86400.

Record civil := mkCivil { c_year : nat; c_month : nat; c_day : nat; c_hour : nat; c_min : nat; c_sec : nat }.

Definition civil_ok (c : civil) : bool :=
  (c_year c <=? 9999) && (1 <=? c_month c) && (c_month c <=? 12) &&
  (1 <=? c_day c) && (c_day c <=? month_days (c_year c) (c_month c)) &&
  (c_hour c <=? 23) && (c_min c <=? 59) && (c_sec c <=? 60).

Definition to_seconds (c : civil) : nat :=
  let d := days_before_year (c_year c) + days_before_month (c_year c) (c_month c) + (c_day c - 1) in
  d * 86400 + c_hour c * 3600 + c_min c * 60 + c_sec c.

(** ** The three formats *)

(** time-of-day = hour ":" minute ":" second *)
Definition read_time (u : bytes) : option (nat * nat * nat * bytes) :=
  match read_num 2 u with
  | Some (h, r1) =>
      match read_lit [x3a] r1 with
      | Some r2 =>
          match read_num 2 r2 with
          | Some (mi, r3) =>
              match read_lit [x3a] r3 with
              | Some r4 => match read_num 2 r4 with Some (s, r5) => Some (h, mi, s, r5) | None => None end
              | None => None
              end
          | None => None
          end
      | None => None
      end
  | None => None
  end.

Definition finish (c : civil) (rest : bytes) : option civil :=
  match rest with [] => if civil_ok c then Some c else None | _ => None end.

(** IMF-fixdate = day-name "," SP date1 SP time-of-day SP GMT,
    date1 = day SP month SP year. *)
Definition imf_fixdate (u : bytes) : option civil :=
  match read_one_of day_names u with
  | Some r0 =>
  match read_lit [COMMA; SP] r0 with
  | Some r1 =>
  match read_num 2 r1 with
  | Some (d, r2) =>
  match read_lit [SP] r2 with
  | Some r3 =>
  match read_month r3 with
  | Some (m, r4) =>
  match read_lit [SP] r4 with
  | Some r5 =>
  match read_num 4 r5 with
  | Some (y, r6) =>
  match read_lit [SP] r6 with
  | Some r7 =>
  match read_time r7 with
  | Some (h, mi, s, r8) =>
  match read_lit (SP :: s_GMT) r8 with
  | Some r9 => finish (mkCivil y m d h mi s) r9
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end.

(** RFC 9110 §5.6.7: a two-digit year more than 50 years in the future
    means the most recent past year with the same last two digits. *)
Definition rfc850_year (now_year yy : nat) : nat :=
  let c := now_year / 100 * 100 + yy in
  if now_year + 50 <? c then c - 100 else if c + 50 <? now_year then c + 100 else c.

(** rfc850-date = day-name-l "," SP date2 SP time-of-day SP GMT,
    date2 = day "-" month "-" 2DIGIT. *)
Definition rfc850_date (now_year : nat) (u : bytes) : option civil :=
  match read_one_of day_names_l u with
  | Some r0 =>
  match read_lit [COMMA; SP] r0 with
  | Some r1 =>
  match read_num 2 r1 with
  | Some (d, r2) =>
  match read_lit [x2d] r2 with
  | Some r3 =>
  match read_month r3 with
  | Some (m, r4) =>
  match read_lit [x2d] r4 with
  | Some r5 =>
  match read_num 2 r5 with
  | Some (yy, r6) =>
  match read_lit [SP] r6 with
  | Some r7 =>
  match read_time r7 with
  | Some (h, mi, s, r8) =>
  match read_lit (SP :: s_GMT) r8 with
  | Some r9 => finish (mkCivil (rfc850_year now_year yy) m d h mi s) r9
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end.

(** asctime-date = day-name SP date3 SP time-of-day SP year,
    date3 = month SP ( 2DIGIT / ( SP DIGIT ) ). *)
Definition read_day3 (u : bytes) : option (nat * bytes) :=
  match u with
  | b :: r => if byte_eqb b SP then read_num 1 r else read_num 2 u
  | [] => None
  end.

Definition asctime_date (u : bytes) : option civil :=
  match read_one_of day_names u with
  | Some r0 =>
  match read_lit [SP] r0 with
  | Some r1 =>
  match read_month r1 with
  | Some (m, r2) =>
  match read_lit [SP] r2 with
  | Some r3 =>
  match read_day3 r3 with
  | Some (d, r4) =>
  match read_lit [SP] r4 with
  | Some r5 =>
  match read_time r5 with
  | Some (h, mi, s, r6) =>
  match read_lit [SP] r6 with
  | Some r7 =>
  match read_num 4 r7 with
  | Some (y, r8) => finish (mkCivil y m d h mi s) r8
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end
  | None => None end.

Definition http_date_civil (now_year : nat) (u : bytes) : option civil :=
  match imf_fixdate u with
  | Some c => Some c
  | None => match rfc850_date now_year u with Some c => Some c | None => asctime_date u end
  end.

Definition http_date (now_year : nat) (u : bytes) : option nat :=
  option_map to_seconds (http_date_civil now_year u).

Theorem rfc850_year_window now yy : yy < 100 -> 100 <= now ->
  let y := rfc850_year now yy in y mod 100 = yy /\ y <= now + 50 /\ now < y + 100.
Proof.
  intros Hyy Hn. unfold rfc850_year. cbv zeta.
  pose proof (Nat.div_mod_eq now 100). pose proof (Nat.mod_upper_bound now 100 ltac:(lia)).
  set (c := now / 100 * 100 + yy).
  assert (Hc : c mod 100 = yy).
  { unfold c. rewrite Nat.add_comm, Nat.Div0.mod_add. apply Nat.mod_small. exact Hyy. }
  assert (now / 100 >= 1) by (apply Nat.div_le_lower_bound; lia).
  destruct (now + 50 <? c) eqn:E1; [apply Nat.ltb_lt in E1|apply Nat.ltb_ge in E1].
  - repeat split; try lia.
    replace (c - 100) with ((now / 100 - 1) * 100 + yy) by (unfold c; nia).
    rewrite Nat.add_comm, Nat.Div0.mod_add. apply Nat.mod_small. exact Hyy.
  - destruct (c + 50 <? now) eqn:E2; [apply Nat.ltb_lt in E2|apply Nat.ltb_ge in E2].
    + repeat split; try lia.
      replace (c + 100) with ((now / 100 + 1) * 100 + yy) by (unfold c; nia).
      rewrite Nat.add_comm, Nat.Div0.mod_add. apply Nat.mod_small. exact Hyy.
    + repeat split; lia.
Qed.

(** The 50-year rule as the RFC states it: the year is never more than
    50 years after the recipient's year. *)
Corollary rfc850_not_far_future now yy : yy < 100 -> 100 <= now -> rfc850_year now yy <= now + 50.
Proof. intros H1 H2. apply (rfc850_year_window now yy H1 H2). Qed.

(** ** Entity tags *)

Record etag := mkEtag { weak : bool; opaque : bytes }.

(** etagc = %x21 / %x23-7E / obs-text *)
Definition etagc (b : byte) : bool := let n := bnat b in (n =? 33) || ((35 <=? n) && (n <=? 126)) || (128 <=? n).

Fixpoint read_opaque (fuel : nat) (u : bytes) : option (bytes * bytes) :=
  match fuel with
  | 0 => None
  | S f =>
      match u with
      | [] => None
      | b :: r =>
          if byte_eqb b x22 then Some ([], r)
          else if etagc b then
            match read_opaque f r with Some (o, r') => Some (b :: o, r') | None => None end
          else None
      end
  end.

Definition read_etag (u : bytes) : option (etag * bytes) :=
  let '(w, u1) := match read_lit [x57; x2f] u with Some r => (true, r) | None => (false, u) end in
  match read_lit [x22] u1 with
  | Some u2 => match read_opaque (S (length u2)) u2 with Some (o, r) => Some (mkEtag w o, r) | None => None end
  | None => None
  end.

Fixpoint skip_ows_commas (u : bytes) : bytes :=
  match u with b :: r => if is_sp_htab b || byte_eqb b COMMA then skip_ows_commas r else u | [] => [] end.

Fixpoint skip_ows (u : bytes) : bytes :=
  match u with b :: r => if is_sp_htab b then skip_ows r else u | [] => [] end.

(** #entity-tag, empty elements allowed (RFC 9110 §5.6.1.2). *)
Fixpoint read_tags (fuel : nat) (u : bytes) : option (list etag) :=
  match fuel with
  | 0 => None
  | S f =>
      match skip_ows_commas u with
      | [] => Some []
      | u1 =>
          match read_etag u1 with
          | Some (e, r) =>
              match skip_ows r with
              | [] => Some [e]
              | b :: r' => if byte_eqb b COMMA then option_map (cons e) (read_tags f r') else None
              end
          | None => None
          end
      end
  end.

(** "*" is [Some None]; a list is [Some (Some l)]; an invalid value is [None]. *)
Definition etag_list (vals : list bytes) : option (option (list etag)) :=
  let u := concat (map (fun v => v ++ [COMMA]) vals) in
  match skip_ows u with
  | b :: r => if byte_eqb b x2a && (* The final comma is a parser sentinel. No other
                 comma belongs to the standalone wildcard alternative. *)
              match skip_ows r with [c] => byte_eqb c COMMA | _ => false end
              then Some None
              else option_map Some (read_tags (S (length u)) u)
  | [] => Some (Some [])
  end.

Definition strong_cmp (a b : etag) : bool := negb (weak a) && negb (weak b) && bytes_eqb (opaque a) (opaque b).
Definition weak_cmp (a b : etag) : bool := bytes_eqb (opaque a) (opaque b).

Lemma strong_weak a b : strong_cmp a b = true -> weak_cmp a b = true.
Proof. unfold strong_cmp, weak_cmp. rewrite !andb_true_iff. tauto. Qed.

Lemma strong_not_weak a b : weak a = true -> strong_cmp a b = false.
Proof. unfold strong_cmp. intros ->. reflexivity. Qed.

Lemma weak_cmp_refl a : weak_cmp a a = true.
Proof. unfold weak_cmp. apply bytes_eqb_eq. reflexivity. Qed.

Lemma weak_cmp_sym a b : weak_cmp a b = weak_cmp b a.
Proof.
  unfold weak_cmp. destruct (bytes_eqb (opaque a) (opaque b)) eqn:E.
  - apply bytes_eqb_eq in E. rewrite E. symmetry. apply bytes_eqb_eq. reflexivity.
  - destruct (bytes_eqb (opaque b) (opaque a)) eqn:F; [|reflexivity].
    apply bytes_eqb_eq in F. rewrite F in E. rewrite (proj2 (bytes_eqb_eq _ _) eq_refl) in E. discriminate.
Qed.

(** ** The selected representation *)

(** [r_lm]: the date the date conditions are compared with, normally
    Last-Modified; [r_lm_strong]: it is a Last-Modified that is a strong
    validator (§8.8.2.2), which only If-Range asks for (§13.1.5). *)
Record rep := mkRep { r_exists : bool; r_etag : option etag; r_lm : option nat; r_lm_strong : bool }.

(** ** Parsed preconditions.  [None]: the field is absent or invalid and
    so ignored.  A date field must have exactly one member. *)
Record conds := mkConds {
  c_im : option (option (list etag));   (* If-Match *)
  c_ius : option nat;                   (* If-Unmodified-Since *)
  c_inm : option (option (list etag));  (* If-None-Match *)
  c_ims : option nat;                   (* If-Modified-Since *)
  c_ir : option (option (etag + nat));  (* If-Range; [Some None] if invalid *)
  c_range : bool;                       (* a Range field is present *)
}.

Inductive pre := PProceed (honor_range : bool) | PNotModified | PFailed.

Definition s_GET : bytes := [x47; x45; x54].
Definition s_HEAD_c : bytes := [x48; x45; x41; x44].

Definition get_or_head (m : bytes) : bool := bytes_eqb m s_GET || bytes_eqb m s_HEAD_c.

Definition match_any (cmp : etag -> etag -> bool) (r : rep) (l : option (list etag)) : bool :=
  match l with
  | None => r_exists r
  | Some l => match r_etag r with Some e => existsb (cmp e) l | None => false end
  end.

(** §13.1.5: If-Range is true when the entity-tag matches strongly, or the
    date is a strong validator and equals Last-Modified exactly. *)
Definition if_range_true (r : rep) (v : etag + nat) : bool :=
  match v with
  | inl e => match r_etag r with Some e' => strong_cmp e e' | None => false end
  | inr d => match r_lm r with Some lm => r_lm_strong r && (lm =? d) | None => false end
  end.

(** RFC 9110 §13.2.2, steps 1 to 6. *)
Definition step5 (m : bytes) (r : rep) (c : conds) : pre :=
  if bytes_eqb m s_GET && c_range c then
    match c_ir c with
    | Some (Some v) => PProceed (if_range_true r v)
    | Some None => PProceed false
    | None => PProceed true
    end
  else PProceed false.

Definition ims_step (m : bytes) (r : rep) (ims : option nat) (k : pre) : pre :=
  match ims, r_lm r with
  | Some d, Some lm => if get_or_head m && (lm <=? d) then PNotModified else k
  | _, _ => k
  end.

Definition step34 (m : bytes) (r : rep) (c : conds) : pre :=
  match c_inm c with
  | Some l => if match_any weak_cmp r l then (if get_or_head m then PNotModified else PFailed) else step5 m r c
  | None => ims_step m r (c_ims c) (step5 m r c)
  end.

Definition ius_step (r : rep) (ius : option nat) (k : pre) : pre :=
  match ius, r_lm r with
  | Some d, Some lm => if d <? lm then PFailed else k
  | _, _ => k
  end.

Definition eval_pre (m : bytes) (r : rep) (c : conds) : pre :=
  match c_im c with
  | Some l => if match_any strong_cmp r l then step34 m r c else PFailed
  | None => ius_step r (c_ius c) (step34 m r c)
  end.

Definition with_ius (c : conds) d := mkConds (c_im c) d (c_inm c) (c_ims c) (c_ir c) (c_range c).
Definition with_ims (c : conds) d := mkConds (c_im c) (c_ius c) (c_inm c) d (c_ir c) (c_range c).

Lemma step5_ims m r c d : step5 m r (with_ims c d) = step5 m r c.
Proof. reflexivity. Qed.
Lemma step5_ius m r c d : step5 m r (with_ius c d) = step5 m r c.
Proof. reflexivity. Qed.

(** ** The "MUST ignore" rules *)

(** §13.1.4: If-Unmodified-Since is ignored when If-Match is present. *)
Theorem ius_ignored_with_im m r c d :
  c_im c <> None -> eval_pre m r c = eval_pre m r (with_ius c d).
Proof. destruct c as [[im|] ius inm ims ir rg]; [reflexivity|cbn; congruence]. Qed.

(** §13.1.3: If-Modified-Since is ignored when If-None-Match is present. *)
Theorem ims_ignored_with_inm m r c d :
  c_inm c <> None -> eval_pre m r c = eval_pre m r (with_ims c d).
Proof. destruct c as [im ius [inm|] ims ir rg]; [reflexivity|cbn; congruence]. Qed.

Lemma ims_step_not_get m r o k : get_or_head m = false -> ims_step m r o k = k.
Proof. intros H. unfold ims_step. destruct o, (r_lm r); rewrite ?H; reflexivity. Qed.

(** §13.1.3: ... and when the method is neither GET nor HEAD. *)
Theorem ims_ignored_unless_get m r c d :
  get_or_head m = false -> eval_pre m r c = eval_pre m r (with_ims c d).
Proof.
  intros Hm. assert (E : step34 m r c = step34 m r (with_ims c d)).
  { unfold step34. cbn [with_ims c_inm c_ims]. rewrite step5_ims, !ims_step_not_get by exact Hm. reflexivity. }
  unfold eval_pre. rewrite E. reflexivity.
Qed.

(** §13.1.3, §13.1.4: a date condition is ignored when the resource has no
    modification date. *)
Theorem dates_ignored_without_lm m r c d1 d2 :
  r_lm r = None ->
  eval_pre m r c = eval_pre m r (mkConds (c_im c) d1 (c_inm c) d2 (c_ir c) (c_range c)).
Proof.
  intros H. destruct c as [im ius inm ims ir rg]. unfold eval_pre, step34, ius_step, ims_step, step5. cbn.
  rewrite H. destruct ius, d1, ims, d2; reflexivity.
Qed.

(** §13.1.5: If-Range is ignored without Range. *)
Theorem ir_ignored_without_range m r c v :
  c_range c = false ->
  eval_pre m r c = eval_pre m r (mkConds (c_im c) (c_ius c) (c_inm c) (c_ims c) v false).
Proof.
  intros H. destruct c as [im ius inm ims ir rg]. cbn in H. subst rg.
  unfold eval_pre, step34, step5. cbn. rewrite andb_false_r. reflexivity.
Qed.

(** §13.1.2: a 304 only for GET and HEAD; otherwise a false If-None-Match
    gives 412. *)
Lemma step5_not_304 m r c : step5 m r c <> PNotModified.
Proof. unfold step5. destruct (bytes_eqb m s_GET && c_range c); [destruct (c_ir c) as [[]|]|]; discriminate. Qed.

Theorem not_modified_only_get m r c : eval_pre m r c = PNotModified -> get_or_head m = true.
Proof.
  destruct (get_or_head m) eqn:G; [reflexivity|]. intros H. exfalso.
  assert (S34 : step34 m r c <> PNotModified).
  { unfold step34. destruct (c_inm c) as [l|].
    - destruct (match_any weak_cmp r l); [rewrite G; discriminate|apply step5_not_304].
    - rewrite ims_step_not_get by exact G. apply step5_not_304. }
  unfold eval_pre in H. destruct (c_im c) as [l|].
  - destruct (match_any strong_cmp r l); [exact (S34 H)|discriminate].
  - unfold ius_step in H. destruct (c_ius c), (r_lm r); try exact (S34 H).
    destruct (n <? n0); [discriminate|exact (S34 H)].
Qed.

(** §13.1.1: when If-Match does not match, the method is not performed. *)
Theorem im_false_fails m r c l :
  c_im c = Some l -> match_any strong_cmp r l = false -> eval_pre m r c = PFailed.
Proof. intros H1 H2. unfold eval_pre. rewrite H1, H2. reflexivity. Qed.

(** §13.1.1: If-Match uses the strong comparison, so a weak tag never
    satisfies it. *)
Theorem im_weak_never r l : (forall e, r_etag r = Some e -> weak e = true) ->
  l <> None -> match_any strong_cmp r l = false.
Proof.
  intros H Hl. destruct l as [l|]; [|congruence]. simpl. destruct (r_etag r) as [e|] eqn:E; [|reflexivity].
  pose proof (H e eq_refl) as W. clear Hl. induction l as [|x l IH]; [reflexivity|].
  simpl. rewrite (strong_not_weak e x W). exact IH.
Qed.

(** ** From the request's fields *)

Definition s_if_match : bytes := bytes_of [105;102;45;109;97;116;99;104].
Definition s_if_none_match : bytes := bytes_of [105;102;45;110;111;110;101;45;109;97;116;99;104].
Definition s_if_modified_since : bytes :=
  bytes_of [105;102;45;109;111;100;105;102;105;101;100;45;115;105;110;99;101].
Definition s_if_unmodified_since : bytes :=
  bytes_of [105;102;45;117;110;109;111;100;105;102;105;101;100;45;115;105;110;99;101].
Definition s_if_range : bytes := bytes_of [105;102;45;114;97;110;103;101].
Definition s_range : bytes := bytes_of [114;97;110;103;101].

(** An If-Match that is present but not a valid list matches no current
    representation (§13.1.1): it is read as the empty list, not as absent. *)
Definition im_field (fs : list field) : option (option (list etag)) :=
  match field_values s_if_match fs with
  | [] => None
  | vs => match etag_list vs with None => Some (Some []) | x => x end
  end.

(** An If-None-Match that is present but not a valid list matches nothing,
    so the condition is true (§13.1.2), and the field is still present, so
    If-Modified-Since is ignored (§13.1.3). *)
Definition inm_field (fs : list field) : option (option (list etag)) :=
  match field_values s_if_none_match fs with
  | [] => None
  | vs => match etag_list vs with None => Some (Some []) | x => x end
  end.

(** A date field with anything but exactly one valid HTTP-date is ignored
    (§13.1.3, §13.1.4). *)
Definition date_field (now_year : nat) (nm : bytes) (fs : list field) : option nat :=
  match field_values nm fs with [v] => http_date now_year v | _ => None end.

(** An If-Range that is present but neither one entity tag nor one
    HTTP-date cannot be true (§13.1.5): the full representation is sent. *)
Definition if_range_field (now_year : nat) (fs : list field) : option (option (etag + nat)) :=
  match field_values s_if_range fs with
  | [] => None
  | [v] =>
      match read_etag v with
      | Some (e, []) => Some (Some (inl e))
      | _ => Some (option_map inr (http_date now_year v))
      end
  | _ => Some None
  end.

Definition parse_conds (now_year : nat) (fs : list field) : conds :=
  mkConds (im_field fs) (date_field now_year s_if_unmodified_since fs)
          (inm_field fs) (date_field now_year s_if_modified_since fs)
          (if_range_field now_year fs) (negb (is_nil_list (field_values s_range fs))).

Definition s_TRACE_c : bytes := [x54; x52; x41; x43; x45].
Definition s_OPTIONS_c : bytes := [x4f; x50; x54; x49; x4f; x4e; x53].
Definition s_CONNECT_c : bytes := [x43; x4f; x4e; x4e; x45; x43; x54].

(** §13.2.1: preconditions are evaluated only by an origin server or a
    cache ([evaluates]), only when the response without them would be 2xx
    or 412 ([base_ok]), and never for CONNECT, OPTIONS or TRACE.  Where they
    are not evaluated Range is not applied either: the method is not GET,
    or the response is not a 200 (§14.2), or another server decides.  A
    base response that is a 2xx other than 200 is told apart where the
    response is made ([AuditFixes.range_answer]). *)
Definition precondition (evaluates base_ok : bool) (now_year : nat) (m : bytes) (fs : list field)
  (r : rep) : pre :=
  if evaluates && base_ok &&
     negb (bytes_eqb m s_CONNECT_c || bytes_eqb m s_OPTIONS_c || bytes_eqb m s_TRACE_c)
  then eval_pre m r (parse_conds now_year fs)
  else PProceed false.

Theorem preconditions_not_for_connect evaluates base_ok now m fs r :
  bytes_eqb m s_CONNECT_c = true \/ bytes_eqb m s_OPTIONS_c = true \/ bytes_eqb m s_TRACE_c = true ->
  exists b, precondition evaluates base_ok now m fs r = PProceed b.
Proof.
  intros H. unfold precondition.
  replace (negb (bytes_eqb m s_CONNECT_c || bytes_eqb m s_OPTIONS_c || bytes_eqb m s_TRACE_c)) with false
    by (destruct H as [H|[H|H]]; rewrite H; rewrite ?orb_true_r; reflexivity).
  rewrite andb_false_r. eexists. reflexivity.
Qed.

(** §13.1.1: an invalid If-Match is not ignored: the method is not
    performed. *)
Theorem im_invalid_fails now m fs r :
  field_values s_if_match fs <> [] -> etag_list (field_values s_if_match fs) = None ->
  eval_pre m r (parse_conds now fs) = PFailed.
Proof.
  intros Hn He. unfold parse_conds, eval_pre, im_field. cbn [c_im].
  destruct (field_values s_if_match fs) as [|v vs]; [congruence|]. rewrite He.
  cbn. destruct (r_etag r); reflexivity.
Qed.

(** §13.1.3: an If-None-Match on the request, valid or not, has
    If-Modified-Since ignored. *)
Theorem ims_ignored_with_inm_field now m fs r d :
  field_values s_if_none_match fs <> [] ->
  eval_pre m r (parse_conds now fs) = eval_pre m r (with_ims (parse_conds now fs) d).
Proof.
  intros H. apply ims_ignored_with_inm. unfold parse_conds, inm_field. cbn [c_inm].
  destruct (field_values s_if_none_match fs) as [|v vs]; [congruence|]. destruct (etag_list (v :: vs)); discriminate.
Qed.

(** §13.1.5: a date that is not a strong validator never satisfies If-Range. *)
Theorem ir_weak_date_false r d : r_lm_strong r = false -> if_range_true r (inr d) = false.
Proof. intros H. cbn. rewrite H. destruct (r_lm r); reflexivity. Qed.

(** §13.2.1, §14.2: a response that is not 2xx or 412 is not turned into a
    partial one. *)
Theorem no_range_without_base evaluates now m fs r : precondition evaluates false now m fs r = PProceed false.
Proof. unfold precondition. rewrite andb_false_r. reflexivity. Qed.

(** §13.1.5: an If-Range that is not valid never lets the range through. *)
Theorem ir_invalid_full r c :
  c_ir c = Some None -> step5 s_GET r c = PProceed false.
Proof. intros H. unfold step5. rewrite H. destruct (bytes_eqb s_GET s_GET && c_range c); reflexivity. Qed.

