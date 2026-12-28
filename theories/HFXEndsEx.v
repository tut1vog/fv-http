(** * HF-X-III: endings, as executions (file HFXEndsEx)

    - [unread_closed]: a request is sent whole and arrives; the server
      closes without having read it, and the client sees that end.  It is
      [Unread], and is never read;
    - [read_closed]: the same octets, and the server had read it when it
      closed: [Answerless].  [same_client]: the client's state is the same
      in both, so it can not know which it was;
    - [undecided]: before the server closes both are open: the one
      execution goes on to the reading, and the other to its being
      impossible;
    - [loss_alone]: the client sees a loss while the server's side goes
      on: the ending seen is no fact about the server, which writes a whole
      response after it that never arrives;
    - [early_closed]: the server answers on the header section alone, gives
      the content up and closes.  The request is answered and never read:
      so "answered" does not have "read" before it, and both are final;
    - [sent_after_all]: an intermediary has a request in hand, and its
      client is gone for good.  It sends the request on all the same: that
      nobody waits does not make it impossible. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec SpRun Exec Response RRole H1Ser RSer HFUri HFOctets HFGiven HFServerRead HFClientRead HFAssoc HFDuplex HFDuplexEx HFPersist HFSeq HFLimits HFContext HFServerConn HFClientConn HFConn HFMulti
  HFMultiEx HFExpectEx HFExpectConnEx HFXRun HFXEvents HFXInst HFXProxy HFXHops HFXPairEx HFXOctets HFXOctetsEx HFXEnds HFXFate.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope.

Set Default Goal Selector "!".

Definition sent_a : list xev := [XcStart 0 qa ga 0; XcWrite ga; XsArrive ga].
Definition xa := mkQinst 0 qa ga 0.
Definition take_a := XsTake 0 (Took qa) 0 (length ga) Reading false.
Definition closes : list xev := [XsShut; XsGone; XcEnd EFin].

Ltac ends := step XsShut; [plain; [discriminate|exact (fin_same _ _ _ _)|exact I]|]; step XsGone; [plain; [reflexivity|exact (fin_same _ _ _ _)|exact I]|].
Ltac fin_ := step (XcEnd EFin); [plain; [split; [reflexivity|discriminate]| |exact I]; intros _ _; split; [right; reflexivity|vm_compute; reflexivity]|].
Ltac here := match goal with R : XRun _ _ _ ?b |- _ => exists b; split; [exact R|] end.
Ltac begin := assert (R : XRun cl2 origin2 [] jfresh) by apply XR_here; unfold jfresh, cfresh, sfresh in R; step (XcStart 0 qa ga 0); [side|]; step (XcWrite ga); [side|].

Lemma sent_run : exists b, XRun cl2 origin2 sent_a b.
Proof. begin. step (XsArrive ga); [side|]. match goal with R : XRun _ _ _ ?b |- _ => exists b; exact R end. Qed.
Lemma unread_run : exists b, XRun cl2 origin2 (sent_a ++ closes) b /\ s_write (snd b) = WGone /\ fst b = mkCconn [] [] EFin [qa] [qa] [] ga [] MSend.
Proof. begin. step (XsArrive ga); [side|]. ends. fin_. here. split; vm_compute; reflexivity. Qed.
Lemma read_run : exists b, XRun cl2 origin2 (sent_a ++ take_a :: closes) b /\ s_write (snd b) = WGone /\ fst b = mkCconn [] [] EFin [qa] [qa] [] ga [] MSend.
Proof. begin. step (XsArrive ga); [side|]. step (XsTake 0 (Took qa) 0 (length ga) Reading false); [side|]. ends. fin_. here. split; vm_compute; reflexivity. Qed.
Lemma whole_a t : WrittenWhole ToServer (sent_a ++ t) (IReq xa).
Proof. split; [left; reflexivity|]. unfold outs. rewrite flat_map_app, length_app. assert (E : length (flat_map (put ToServer) sent_a) = mi_end (IReq xa)) by (vm_compute; reflexivity). rewrite E. lia. Qed.

Theorem unread_closed : exists b, XRun cl2 origin2 (sent_a ++ closes) b /\ Unread cl2 origin2 (sent_a ++ closes) xa /\ ArrivedWhole ToServer (sent_a ++ closes) (IReq xa) /\
  Never cl2 origin2 (sent_a ++ closes) (fun u => Taken u 0) /\ c_end (fst b) = EFin.
Proof.
  destruct unread_run as (b & R & W & K). exists b. split; [exact R|]. assert (O : Over (Reads ToServer) b) by (right; rewrite W; discriminate). assert (N : ~ Taken (sent_a ++ closes) 0) by (intros []).
  split; [split; [apply whole_a|exact N|eauto]|]. split; [split; [left; reflexivity|vm_compute; lia]|]. split; [exact (never_taken _ _ _ _ R _ O N)|]. rewrite K. reflexivity.
Qed.
Theorem read_closed : exists b, XRun cl2 origin2 (sent_a ++ take_a :: closes) b /\ Answerless cl2 origin2 (sent_a ++ take_a :: closes) 0 /\
  Never cl2 origin2 (sent_a ++ take_a :: closes) (fun u => Answered u 0).
Proof.
  destruct read_run as (b & R & W & _). exists b. split; [exact R|]. assert (O : Over Generates b) by (cbn; rewrite W; discriminate). assert (N : ~ Answered (sent_a ++ take_a :: closes) 0) by (intros (g & [] & _)).
  split; [split; [exists qa, 0, (length ga); left; reflexivity|exact N|eauto]|exact (never_answered _ _ _ _ R _ O N)].
Qed.
Theorem same_client : exists b b', XRun cl2 origin2 (sent_a ++ closes) b /\ XRun cl2 origin2 (sent_a ++ take_a :: closes) b' /\ fst b = fst b' /\ ~ Taken (sent_a ++ closes) 0 /\ Taken (sent_a ++ take_a :: closes) 0.
Proof.
  destruct unread_run as (b & R & _ & K), read_run as (b' & R' & _ & K'). exists b, b'. split; [exact R|]. split; [exact R'|]. split; [congruence|]. split; [intros []|left; reflexivity].
Qed.
Theorem undecided : Open cl2 origin2 sent_a (fun u => Taken u 0) /\ exists t b, XRun cl2 origin2 (sent_a ++ t) b /\ Never cl2 origin2 (sent_a ++ t) (fun u => Taken u 0).
Proof.
  split.
  - split; [intros []|]. destruct read_run as (b & R & _). exists (take_a :: closes), b. split; [exact R|left; reflexivity].
  - destruct unread_closed as (b & R & _ & _ & N & _). exists closes, b. auto.
Qed.

(** ** A loss at one end *)
Definition loss : list xev := sent_a ++ [XcEnd ELost].
Definition later : list xev := [take_a; XsAnswer 0 [x0] false; XsWrite ok3].
Theorem loss_alone : exists b b', XRun cl2 origin2 loss b /\ c_end (fst b) = ELost /\ s_write (snd b) = WOpen /\ XRun cl2 origin2 (loss ++ later) b' /\
  WrittenWhole ToClient (loss ++ later) (IRsp x0) /\ Never cl2 origin2 (loss ++ later) (fun u => ArrivedWhole ToClient u (IRsp x0)).
Proof.
  begin. step (XsArrive ga); [side|]. step (XcEnd ELost); [match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_end c d k s _ _) end; yes|].
  match goal with R : XRun _ _ _ ?b |- _ => exists b; pose proof R as R0 end.
  step (XsTake 0 (Took qa) 0 (length ga) Reading false); [side|]. step (XsAnswer 0 [x0] false); [match goal with |- XStep ?c ?d (?k, ?s) _ _ => refine (x_answer c d k s qa ok3_r ok3 _ _ _ _ _ _ ok3_text _ _ _) end; yes|]. step (XsWrite ok3); [side|].
  match goal with R : XRun _ _ (_ ++ _) ?b, R0 : XRun _ _ _ ?b0 |- _ => exists b; split; [exact R0|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact R|];
    assert (G : Generated ToClient (loss ++ later) (IRsp x0)) by (left; reflexivity); split; [split; [exact G|vm_compute; lia]|];
    refine (proj1 (never_arrived _ _ _ b R ToClient _ G _ _)); [left; discriminate|intros [_ L]; vm_compute in L; lia] end.
Qed.

(** ** Answered on the header section, and closed *)
Theorem early_closed : exists t b, XRun cl2 oe t b /\ snd b = d7 /\ Answered t 0 /\ ~ Taken t 0 /\ Never cl2 oe t (fun u => Taken u 0) /\
  exists g, gens t = [g] /\ ri_rsp g = ok3_r /\ WrittenWhole ToClient t (IRsp g).
Proof.
  assert (C0 : forall a, Begins [] a) by (intros a; exists a; reflexivity).
  assert (B : forall s, firstn (length (s_all s)) (c_out ke2) = s_all s -> Begins (s_all s) (c_out ke2)) by (intros s; apply begins_firstn').
  assert (J1 : JRun cl2 oe jfresh (ke2, e2)).
  { apply (JR_step _ _ _ (ke2, e1)); [exact ke2_e1|]. apply J_server; [exact (W_pass oe e1 (Bodying q_e) hd_e eq_refl (R1_head _ _ _ q_e hd_e ltac:(rewrite <- (app_nil_r hd_e); exact (head_of_e []))))|apply B; vm_compute; reflexivity|apply fin_same]. }
  assert (J : JRun cl2 oe jfresh (ke2, d7)).
  { apply (JR_step _ _ _ (ke2, d6)); [apply (JR_step _ _ _ (ke2, d5)); [apply (JR_step _ _ _ (ke2, f4)); [apply (JR_step _ _ _ (ke2, f3)); [apply (JR_step _ _ _ (ke2, e2)); [exact J1|]|]|]|]|];
      (apply J_server; [|apply B; vm_compute; reflexivity|apply fin_same]).
    - exact (early_f3 oe).
    - exact (W_write oe f3 ok3 [] (eq_sym (app_nil_r _)) (or_introl eq_refl)).
    - exact (W_pass oe f4 Halted hd_e eq_refl (R1_drop _ _ _ q_e hd_e)).
    - exact (W_shut oe d5 ltac:(discriminate)).
    - exact (W_gone oe d6 eq_refl). }
  destruct (xlift _ _ _ J) as (t & R). exists t, (ke2, d7). split; [exact R|]. split; [reflexivity|].
  assert (N : ~ Taken t 0) by (destruct (takes_log _ _ _ _ _ R) as (E & _); unfold Taken; destruct (takes t); [intros []|discriminate E]).
  destruct (proj2 (gens_place _ _ _ _ _ R) 0 _ 0 ok3_r eq_refl eq_refl) as (g & _ & Ig & Gg & _ & Rg).
  pose proof (gens_count _ _ _ _ R) as L. change (length (concat (vgroups (snd (ke2, d7))))) with 1 in L. destruct (gens t) as [|g0 [|? ?]] eqn:Eg; try discriminate L. destruct Ig as [->|[]].
  split; [exists g; rewrite Eg; split; [left; reflexivity|split; [exact Gg|rewrite Rg; reflexivity]]|]. split; [exact N|]. split; [refine (never_taken _ _ _ _ R _ _ N); right; discriminate|].
  exists g. split; [reflexivity|]. split; [exact Rg|]. assert (G : Generated ToClient t (IRsp g)) by (unfold Generated, mades; cbn [made]; assert (X : In g (gens t)) by (rewrite Eg; left; reflexivity); apply in_flat_map in X as (e & Ie & X); apply in_flat_map; exists e; split; [exact Ie|apply in_map; exact X]).
  split; [exact G|]. destruct (mades_tile ToClient _ _ _ _ R) as (T & Tx). cbn [to_go snd s_left d7] in Tx. rewrite app_nil_r in Tx. destruct (gens_layout _ _ _ _ _ R) as (Ts & _). rewrite <- Tx.
  unfold Generated, mades in G. cbn [made] in *.
  assert (Em : mades ToClient t = [IRsp g]).
  { unfold mades. cbn [made]. transitivity (map IRsp (gens t)); [|rewrite Eg; reflexivity]. unfold gens. clear. induction t as [|e t IH]; [reflexivity|]. cbn [flat_map]. rewrite map_app, IH. reflexivity. }
  rewrite Em in T |- *. cbn. rewrite app_nil_r. destruct T as (A & _). unfold mi_end. cbn in *. lia.
Qed.

(** ** The client gone, the request still to be sent *)
Local Abbreviation F := (h1_front cl2 px).
Definition gone_client : list (pev F) :=
  [@PDown F (XcStart 0 qa ga 0); @PDown F (XcWrite ga); @PDown F (XsArrive ga); @PDown F (XsTake 0 (Took qa) 0 (length ga) Reading false); @PHold F 0 (Whole qa); @POpen F; @PDown F XcClose].
Definition send_on : pev F := @PSend F 0 (XcStart 0 qa ga 0) (Some 0).
Lemma gone_run : exists s, PRun copier cx origin2 jfresh gone_client s /\ c_mode (fst (p_dn s)) = MClosed /\ exists s', PRun copier cx origin2 jfresh (gone_client ++ [send_on]) s'.
Proof.
  start copier. down (XcStart 0 qa ga 0). down (XcWrite ga). down (XsArrive ga). down (XsTake 0 (Took qa) 0 (length ga) Reading false). hold 0 (Whole qa). openst. down XcClose.
  match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; split; [exact R|]; split; [reflexivity|] end.
  sendst constr:(0) (XcStart 0 qa ga 0) (mkQinst 0 qa ga 0) (Some 0). match goal with R : PRun _ _ _ _ _ ?s |- _ => exists s; exact R end.
Qed.
Theorem sent_after_all : exists s s', PRun copier cx origin2 jfresh gone_client s /\ Never cl2 px (down_ev gone_client) (fun u => Received u 0) /\ sends gone_client = [] /\
  PRun copier cx origin2 jfresh (gone_client ++ [send_on]) s' /\ SentFor cl2 px (gone_client ++ [send_on]) 0 0 0.
Proof.
  destruct gone_run as (s & R & M & s' & R'). exists s, s'. split; [exact R|]. split; [refine (never_received _ _ _ _ (h1_down _ _ _ _ _ _ _ R) 0 (or_introl M) _); intros (y & [] & _)|].
  split; [reflexivity|]. split; [exact R'|]. exists (mkSending 0 (mkQinst 0 qa ga 0) (Some 0)), 0, (Whole qa). split; [left; reflexivity|]. repeat (split; [reflexivity|]). reflexivity.
Qed.
