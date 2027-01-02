(** * DELTA-O96 (file NgxReturn): the origin with "return 200", as a role

    What [NgxFileRole] is for the server that serves files, for the one whose
    handler is "return 200": [NgxServe.run_in Returns], with a record of the
    responses, a mode, and the steps of [NgxHand], by which a response is
    handed on in pieces while the earlier ones are written.

    - [return_role], [return_fits]: the role, and that it is fit for
      [DMCommon.Service], so for any number of connections and any proxy;
    - [returns_there], [returns_back]: with each response given at once it is
      [NgxServe.run_in Returns], so an origin of [NgxChunk.body_run];
    - [return_text]: what was written is a front part of what was handed on;
      [return_record]: each response begins with the head that was chosen;
      [return_once], [return_up], [return_discards], [return_still]: as for
      the files;
    - [planned_return]: if the pieces of each response are its text, the
      execution is one of [NgxServe.run_in Returns], with what is still to be
      handed on filled in.

    The composition with the proxy (implementations/pair/) has the older origin
    [NgxChunk.body_step], not this one.  No axiom. *)
From Stdlib Require Import ZArith List Bool Arith Lia.
From FvHttp Require Import Bytes RSer.
From FvNgxBridge Require Import IVNgxCaller IVNgxCallerRun.
From DMCommon Require Import MsgText Facts Compose Service.
From DMNginx Require Import NgxSide NgxFacts NgxOrigin NgxRefuse NgxEnds NgxChunk NgxBodies NgxServe NgxFileRun NgxHand.
From DMNginx Require NgxFileRole.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Set Default Goal Selector "!".

(** [Chosen]: the handler's response, or an error of the body or of nginx
    itself; [Caller]: refused before a handler had it; [Interim]: the 100. *)
Inductive entry := Chosen (r : resp) | Caller | Interim.
Definition ret_st : Type := role_of entry.
Definition ret0 : ret_st := Role s0 Live [].

Section RETURN.
Variable cd : code.
Definition ret_codes (c : nat) : Prop := In c (codes_of Returns).
Inductive Noted (T : resp -> bytes -> out_ev -> Prop) (I : out_ev -> Prop) (x : out_ev) : entry -> Prop :=
| NoChosen m r : e_final x = true -> ret_codes (r_code r) -> T r m x -> Noted T I x (Chosen r)
| NoCaller : e_final x = true -> Noted T I x Caller
| NoInterim : e_final x = false -> I x -> Noted T I x Interim.
Definition Said (r : resp) (m : bytes) (x : out_ev) : Prop := e_text x = resp_text m r.
Definition Headed (r : resp) (_ : bytes) (x : out_ev) : Prop := starts (resp_head r) (e_text x).
Inductive ret_whole : ret_st -> ret_st -> Prop :=
| RtQuiet s s' L : serves_in Returns cd s s' -> s_resp s' = s_resp s -> ret_whole (Role s Live L) (Role s' Live L)
| RtGives s s' L x y : serves_in Returns cd s s' -> s_resp s' = s_resp s ++ [x] -> Noted Said (fun x => e_text x = s100) x y -> ret_whole (Role s Live L) (Role s' Live (L ++ [y]))
| RtShut s L : s_shut s = false -> ret_whole (Role s Mute L) (Role (shut_of s) Mute L).
Inductive ret_picks (o : obj) (m : bytes) (r : resp) : entry -> mode -> Prop :=
| PkReturn : r_keep r = o_keep o -> Fits_error (o_c o) r -> ret_codes (r_code r) -> ret_picks o m r (Chosen r) Live.
Definition ret_step : ret_st -> ret_st -> Prop := handed cd entry ret_whole ret_picks Interim.
Definition return_role : origin := Origin ret_st (fun x => x = ret0) ret_step (Port (fun x => covers_down (f_st x)) (fun x => s_wire (f_st x))).
Local Abbreviation rrun := (or_run return_role).
Local Abbreviation wrun := (run_of entry ret_whole).

(** ** Each response at once: [NgxServe] *)
Theorem returns_there s : run_in Returns cd s -> exists L, wrun (Role s Live L).
Proof.
  induction 1 as [|s s' _ (L & IH) S]; [exists []; constructor|]. pose proof S as (B & V). destruct (made_at _ _ _ B) as [E|(x & E & _ & W)]; [exists L; exact (RoS _ _ _ _ IH (RtQuiet _ _ _ S E))|].
  enough (N : exists y, Noted Said (fun x => e_text x = s100) x y) by (destruct N as (y & N); eexists; exact (RoS _ _ _ _ IH (RtGives _ _ _ _ _ S E N))). destruct (e_final x) eqn:F.
  - destruct W as [(o & Eo & H)|La]; [|exists Caller; exact (NoCaller _ _ _ F)]. destruct (sv_answer _ _ _ V _ _ Eo H E F) as (_ & m & r & T & C). exists (Chosen r). exact (NoChosen _ _ _ m r F C T).
  - exists Interim. refine (NoInterim _ _ _ F _). exact (NgxFileRole.interim_text _ _ _ _ B E F).
Qed.
Theorem returns_back x : wrun x -> f_mode x = Live /\ run_in Returns cd (f_st x).
Proof. induction 1 as [|x y _ (M & IH) S]; [split; [reflexivity|constructor]|]. destruct S; cbn [f_st f_mode] in *; try discriminate M; (split; [reflexivity|]); exact (SvRS _ _ _ _ IH H). Qed.

(** ** Kinds of steps *)
Lemma whole_cases x y : ret_whole x y -> body_step cd (f_st x) (f_st y).
Proof. intros S. destruct S as [s s' L (B & _) _|s s' L x y (B & _) _ _|s L Sh]; cbn [f_st]; auto. exact (proj1 (side_serves cd _ _ (shut_side cd _ Sh) eq_refl eq_refl)). Qed.
Lemma ret_cases x y : ret_step x y -> body_step cd (f_st x) (f_st y) \/ hand cd (f_st x) (f_st y).
Proof. intros S. destruct (handed_cases _ _ _ _ _ _ _ S) as [O|H]; [left; exact (whole_cases _ _ O)|auto]. Qed.
Lemma ret_client x y : ret_step x y -> client cd (f_st x) (f_st y).
Proof. intros S. destruct (ret_cases _ _ S) as [B|H]; [exact (NgxChunk.body_client _ _ _ B)|exact (hand_client _ _ _ H)]. Qed.
Theorem return_client x : rrun x -> client_run cd (f_st x).
Proof. induction 1 as [o ->|a b _ IH S]; [constructor|exact (KRS _ _ _ IH (ret_client _ _ S))]. Qed.
Lemma ret_onward x y : ret_step x y -> Onward (f_st x) (f_st y).
Proof. intros S. destruct (ret_cases _ _ S) as [B|H]; [exact (body_onward _ _ _ B)|exact (hand_onward _ _ _ H)]. Qed.
Lemma body_keeps_text s s' : body_step cd s s' -> Text s -> Text s'.
Proof.
  intros [[So|La|x0 y0 _ _ _ _ _ ->] _|C] IH; [|exact (last_text _ _ _ La IH)|exact IH|exact (chunk_text _ _ _ C IH)]. destruct (origin_base _ _ _ So) as [Sd|(h & b0 & u & A)]; [exact (side_text _ _ _ Sd IH)|exact (answer_text _ _ _ _ _ A IH)].
Qed.
Theorem return_text x : rrun x -> texts (s_resp (f_st x)) = s_wire (f_st x) ++ waits (f_st x).
Proof.
  intros R. enough (Text (f_st x)) by apply H. induction R as [o ->|a b _ IH S]; [exact text0|]. destruct (ret_cases _ _ S) as [B|H]; [exact (body_keeps_text _ _ B IH)|exact (hand_text _ _ _ H IH)].
Qed.
Theorem return_once x : rrun x -> Once (f_st x).
Proof. induction 1 as [o ->|a b _ IH S]; [split; [constructor|intros n []|discriminate]|]. destruct (ret_cases _ _ S) as [B|H]; [exact (once_step _ _ _ B IH)|exact (hand_once _ _ _ H IH)]. Qed.
Theorem return_up x y i : ret_step x y -> rank (reading_of (f_st x) i) <= rank (reading_of (f_st y) i).
Proof. intros S. destruct (ret_cases _ _ S) as [B|H]; [exact (reading_up _ _ _ i B)|rewrite (proj1 (hand_reading _ _ _ i H)); lia]. Qed.
Theorem return_discards x n h a b : rrun x -> In (Took n h a b) (s_octs (f_st x)) -> h = Discarded.
Proof.
  intros R. enough (D : Dflt (f_st x)) by exact (de_took _ D n h a b). induction R as [o ->|u v _ IH S]; [exact dflt0|]. destruct (handed_cases _ _ _ _ _ _ _ S) as [O|H]; [|exact (hand_dflt _ _ _ H IH)].
  destruct O as [s s' L V _|s s' L x0 y V _ _|s L Sh]; [exact (dflt_step _ _ _ _ V IH)|exact (dflt_step _ _ _ _ V IH)|exact (dflt_step _ _ _ _ (side_serves cd _ _ (shut_side cd _ Sh) eq_refl eq_refl) IH)].
Qed.

(** ** The record *)
Definition Right_entry : out_ev -> entry -> Prop := Noted Headed (fun x => e_text x = s100 \/ (e_upto x = Cut /\ exists z, s100 = e_text x ++ z)).
Theorem return_record x : rrun x -> Forall2 Right_entry (s_resp (f_st x)) (f_log x).
Proof.
  induction 1 as [o ->|a b _ IH S]; [constructor|]. destruct S as [a b S|s s' L h b o m r w md A _ P St|s s' md L x u M _|s s' L P _]; cbn [f_st f_log] in *.
  - destruct S as [s s' L _ E|s s' L x y _ E N|s L _]; cbn [f_st f_log] in *; [rewrite E; exact IH| |exact IH]. rewrite E. apply Forall2_app; [exact IH|]. constructor; [|constructor].
    destruct N as [m r F C T|F|F T]; [|exact (NoCaller _ _ _ F)|exact (NoInterim _ _ _ F (or_introl T))]. apply (NoChosen _ _ _ m r F C). unfold Headed. rewrite T, resp_parts. eexists. reflexivity.
  - destruct P as [_ _ C]. destruct A. subst a. cbn [s_resp] in *. apply Forall2_app; [exact IH|]. constructor; [|constructor]. apply (NoChosen _ _ _ m r); [reflexivity|exact C|exact St].
  - destruct M as [c lf b0 kp bg at0 tb nx out g w t k ls E F n y _]. cbn [s_resp] in *. apply Forall2_app_inv_l in IH as (l1 & l2 & O1 & O2 & ->). apply Forall2_app; [exact O1|]. inversion O2 as [|e w1 l l' X Nil]; subst. inversion Nil; subst. constructor; [|constructor].
    destruct X as [m r F0 C T|F0|F0 T]; [apply (NoChosen _ _ _ m r); [reflexivity|exact C|exact (starts_app _ _ _ T)]|apply NoCaller; reflexivity|discriminate F0].
  - destruct P as [o nx out g w k ls E F x y Ho So _ Sp _ _]. cbn [s_resp] in *. apply Forall2_app; [exact IH|]. constructor; [|constructor]. apply NoInterim; [reflexivity|]. right. split; [reflexivity|]. exists y. exact Sp.
Qed.
(** Behind a write that failed: nothing but the end. *)
Theorem return_still x y : ret_step x y -> f_mode x = Mute -> f_mode y = Mute /\ f_log y = f_log x /\ s_wire (f_st y) = s_wire (f_st x) /\ s_resp (f_st y) = s_resp (f_st x) /\ s_got (f_st y) = s_got (f_st x) /\ s_lives (f_st y) = s_lives (f_st x).
Proof. intros S Mu. destruct S as [a b S|s s' L h b o m r w md A _ P _|s s' md L a u M N|s s' L P _]; cbn [f_mode] in Mu; try discriminate Mu; [|contradiction]. destruct S; cbn [f_mode] in Mu; try discriminate Mu. auto 10. Qed.

(** ** For a connection, and for many *)
Theorem return_fed : Fed return_role.
Proof.
  split; [split|].
  - intros x y S. exact (on_wire _ _ (ret_onward _ _ S)).
  - intros x c d ((z & E) & L). split; [exists (z ++ octz d); unfold octz in *; rewrite map_app, E; symmetry; apply app_assoc|rewrite length_app; lia].
  - intros x ->. split; [exists []; reflexivity|cbn; lia].
  - intros x y c S. exact (NgxFileRole.client_back cd _ _ _ (ret_client _ _ S)).
Qed.
Definition return_service : service := Service return_role fact (fun x => ngx_says (cd_mem cd) (f_st x)).
Theorem return_fits : Fit_service return_service.
Proof. split; [exact return_fed|]. intros x y f S. exact (onward_grows _ _ _ _ (ret_onward _ _ S)). Qed.

(** ** When the pieces are the text of the response *)
Lemma ret_steps s md L y z v : ret_whole (Role s md L) y -> Filled z s v -> exists v', ret_whole (Role v md L) (Role v' (f_mode y) (f_log y)) /\ Filled z (f_st y) v'.
Proof.
  intros S F. inversion S as [s1 s' L1 V E|s1 s' L1 x w V E N|s1 L1 Sh]; subst; cbn [f_st f_mode f_log].
  - destruct (serves_filled _ _ _ _ _ _ V F) as (v' & V' & F' & R & _). exists v'. split; [exact (RtQuiet _ _ _ V' (R E))|exact F'].
  - destruct (serves_filled _ _ _ _ _ _ V F) as (v' & V' & F' & _ & [Q|(-> & ->)]); [rewrite Q in E; destruct (no_add _ _ E)|]. exists s'. split; [exact S|exact F'].
  - exists (shut_of v). destruct (filled_same _ _ _ F) as (_ & _ & _ & Fs & _). split; [apply RtShut; congruence|exact (NgxFileRole.filled_shut _ _ _ Sh F)].
Qed.
Lemma ret_gives s s' L h b o m r w md : answer h b false s s' -> Ready s o m r -> ret_picks o m r w md -> h ++ b = resp_text m r -> ret_whole (Role s Live L) (Role s' md (L ++ [w])).
Proof.
  intros A R P T. destruct P as [K Fe C]. pose proof (gives_serves cd _ _ _ _ _ _ _ _ A R K Fe C T) as V. destruct A. subst a. eapply RtGives; [exact V|reflexivity|]. apply (NoChosen _ _ _ m r); [reflexivity|exact C|exact T].
Qed.
Theorem planned_return x z : planned entry ret_whole ret_picks x z -> rrun x /\ exists v, Filled z (f_st x) v /\ run_in Returns cd v.
Proof.
  intros P. split.
  - pose proof (planned_handed cd _ _ _ Interim _ _ P) as R. clear P. induction R as [|a b _ IH S]; [exact (OrInit return_role _ eq_refl)|exact (OrNext return_role _ _ IH S)].
  - destruct (planned_old _ _ _ ret_steps ret_gives _ _ P) as (v & F & R). exists v. split; [exact F|exact (proj2 (returns_back _ R))].
Qed.
Theorem return_planned s : run_in Returns cd s -> exists L z, planned entry ret_whole ret_picks (Role s Live L) z.
Proof. intros R. destruct (returns_there _ R) as (L & W). exists L. exact (old_planned _ _ _ _ W). Qed.
End RETURN.
