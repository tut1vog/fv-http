(** * SD-2.0-X-A: what the register rests on, as fixed types

    As [UBaseline21] does for the violations of HCC-X v0.1: each theorem
    that evidence/sd2-xa/units.json names for a verdict has its statement
    here in full, and is given for it.  A theorem that is weakened, or
    gets another premise, no longer has this type, and the build fails.

    A statement also says less if a word in it does.  So the mechanisms
    ([d_*]) are written out, and with them the clauses of
    [TRCommon.Core].  Not written out are [TRHop.Wire] and the events of
    HF-X: with fewer facts the violations could not be proved, with more
    the verdicts that the core holds could not.

    The file is frozen: its hash is in the register, and
    scripts/check-sd2-xa.py checks it. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response RRole HFUri HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx HFXH2Wire HFXH2Front HFXH2Ex HFXH2PairEx QARead QARecv QAPair TRBook TRCommon TRHop TRHistMech TRHistOut TRHistEx TRHistH2 TRHistView TRHistPart.
From FvHttp Require HFXProxy.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The words *)
Example d_core {E L : Type} (P : @fact E L -> Prop) : Core P <->
  (forall c d, P (Says c) -> P (Says d) -> c_line c = c_line d /\ Nat.max (c_from c) (c_from d) < Nat.min (c_to c) (c_to d) ->
     (forall x y, c_who c = Some x -> c_who d = Some y -> x = y) /\ c_from c = c_from d /\ c_last c = c_last d /\ (c_ext c = Whole -> c_to d <= c_to c /\ c_ext d <> Broken) /\ (c_ext d = Whole -> c_to c <= c_to d /\ c_ext c <> Broken)) /\
  (forall m q c d x y, P (Answers m q) -> P (Says c) -> P (Says d) -> (c_line c, c_from c) = m -> (c_line d, c_from d) = q -> c_from c < c_to c -> c_from d < c_to d -> c_who c = Some x -> c_who d = Some y -> x = y) /\
  (forall m q r q', P (Answers m q) -> P (Relays m r) -> P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q) /\
  (forall m c, P (Stray m) -> P (Says c) -> (c_line c, c_from c) = m -> c_from c < c_to c -> c_who c = None) /\
  (forall m r c d, P (Relays m r) -> P (Says c) -> P (Says d) -> (c_line c, c_from c) = m -> (c_line d, c_from d) = r -> c_from c < c_to c -> c_from d < c_to d -> c_last c = true -> c_last d = true) /\
  (forall c d x, P (Says c) -> P (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> c_from c < c_to c -> c_from d < c_to d -> c_last c = true -> c_from d <= c_from c) /\
  (forall m b b', P (Exits m b) -> P (Exits m b') -> b = b').
Proof. split; [intros [A B C D F G H]; exact (conj A (conj B (conj C (conj D (conj F (conj G H))))))|intros (A & B & C & D & F & G & H); constructor; assumption]. Qed.
Example d_taken t y z : Taken_to t y z = (In y (begun t) /\ exists i q m due, In (XsTake i (Took q) (qi_at y) z m due) t). Proof. reflexivity. Qed.
Example d_past y : past y = qi_at y + len (qi_text y). Proof. reflexivity. Qed.
Example d_next t z : Next_at t z = (exists i en z' m due, In (XsTake i en z z' m due) t /\ z < z'). Proof. reflexivity. Qed.
Example d_head_only t y z : Head_only t y z <-> Taken_to t y z /\ (exists rest, (exists rl fs, Head strict (qi_text y) rl fs rest) /\ rest <> [] /\ z + len rest = past y) /\ Next_at t z.
Proof. split; [intros [A B C]; exact (conj A (conj B C))|intros (A & B & C); constructor; assumption]. Qed.
Example d_inside t : M_inside t = (exists y z, Taken_to t y z /\ qi_at y < z < past y /\ Next_at t z). Proof. reflexivity. Qed.
Example d_beyond t : M_beyond t = (exists y y' z, Taken_to t y z /\ qi_text y <> [] /\ In y' (begun t) /\ qi_at y' = past y /\ past y < z). Proof. reflexivity. Qed.
Example d_length_unread t : M_length_unread t = (exists y z, field_values s_content_length (req_fields (qi_req y)) <> [] /\ field_values s_transfer_encoding (req_fields (qi_req y)) = [] /\ Head_only t y z). Proof. reflexivity. Qed.
Example d_pause t : M_pause t = (exists y z t1 t2 i q m due, field_values s_content_length (req_fields (qi_req y)) <> [] /\ Head_only t y z /\ t = t1 ++ XsTake i (Took q) (qi_at y) z m due :: t2 /\ len (outs ToServer t1) = z /\ past y <= len (outs ToServer t)). Proof. reflexivity. Qed.
Example d_radix t : M_radix t = (exists y z v rest, field_values s_content_length (req_fields (qi_req y)) = [B "0" ++ v] /\ field_values s_transfer_encoding (req_fields (qi_req y)) = [] /\ (exists rl fs, Head strict (qi_text y) rl fs rest) /\ len rest = decimal_value (B "0" ++ v) /\
  Taken_to t y z /\ z + len rest = past y + fold_left (fun acc b => acc * 8 + (bnat b - 48)) (B "0" ++ v) 0 /\ fold_left (fun acc b => acc * 8 + (bnat b - 48)) (B "0" ++ v) 0 < len rest /\ Next_at t z). Proof. reflexivity. Qed.
Example d_over_read t i r a g : Over_read t i r a g = (exists z fin m, In (XcRead i r a z fin m) t /\ In g (gens t) /\ a < ri_at g < z /\ ri_at g < Nat.min (ri_at g + len (ri_text g)) (len (outs ToClient t))). Proof. reflexivity. Qed.
Example d_head_length t : M_head_length t = (exists i r g g', (exists y, nth_error (begun t) i = Some y /\ req_method (qi_req y) = s_HEAD) /\ In g (gens t) /\ field_values s_content_length (rsp_fields (ri_rsp g)) <> [] /\ Over_read t i r (ri_at g) g'). Proof. reflexivity. Qed.
Example d_interim_open t : M_interim_open t = (exists i r g g', In g (gens t) /\ rsp_status (ri_rsp g) = 100 /\ field_values s_content_length (rsp_fields (ri_rsp g)) = [] /\ Over_read t i r (ri_at g) g'). Proof. reflexivity. Qed.
Example d_read_past t : M_over_read t = (exists i r g g', In g (gens t) /\ ri_at g + len (ri_text g) <= ri_at g' /\ Over_read t i r (ri_at g) g'). Proof. reflexivity. Qed.
Example d_second_inside t : M_second_inside t = (exists g z i r z' fin m, (exists i r fin m, In g (gens t) /\ In (XcRead i r (ri_at g) z fin m) t /\ ri_at g < z < Nat.min (ri_at g + len (ri_text g)) (len (outs ToClient t))) /\ In (XcRead i r z z' fin m) t /\ z < z' <= ri_at g + len (ri_text g)). Proof. reflexivity. Qed.
Example d_waits t b : M_waits t b = (exists y i q, In y (begun t) /\ field_values s_content_length (req_fields (qi_req y)) = [] /\ field_values s_transfer_encoding (req_fields (qi_req y)) = [] /\ In (XsHead i q) t /\ s_mode (snd b) = Bodying q /\
  (exists v, field_values s_content_length (req_fields q) = [v] /\ 0 < decimal_value v) /\ spos (snd b) = qi_at y /\ past y = len (s_all (snd b)) /\ gens t = []). Proof. reflexivity. Qed.
Example d_view t0 t : M_view t0 t = (exists f, (forall i q, req_method (f i q) = req_method q) /\
  t = map (fun e => match e with XsTake i (Took q) a z m due => XsTake i (Took (f i q)) a z m due | XsHead i q => XsHead i (f i q) | XsDrop i q => XsDrop i (f i q) | _ => e end) t0). Proof. reflexivity. Qed.

Example d_others {E L : Type} (P : @fact E L -> Prop) : Others P = (
  (forall m q c d x y, P (Answers m q) -> P (Says c) -> P (Says d) -> (c_line c, c_from c) = m -> (c_line d, c_from d) = q -> c_from c < c_to c -> c_from d < c_to d -> c_who c = Some x -> c_who d = Some y -> x = y) /\
  (forall m q r q', P (Answers m q) -> P (Relays m r) -> P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q) /\
  (forall m c, P (Stray m) -> P (Says c) -> (c_line c, c_from c) = m -> c_from c < c_to c -> c_who c = None) /\
  (forall m r c d, P (Relays m r) -> P (Says c) -> P (Says d) -> (c_line c, c_from c) = m -> (c_line d, c_from d) = r -> c_from c < c_to c -> c_from d < c_to d -> c_last c = true -> c_last d = true) /\
  (forall c d x, P (Says c) -> P (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> c_from c < c_to c -> c_from d < c_to d -> c_last c = true -> c_from d <= c_from c) /\
  (forall m b b', P (Exits m b) -> P (Exits m b') -> b = b')). Proof. reflexivity. Qed.
Example d_five {E L : Type} (P : @fact E L -> Prop) : Others P <-> P_answer P /\ Five P. Proof. reflexivity. Qed.
Example d_only_line t : Only_line t = (~ P_line (Wire t) /\ Others (Wire t)). Proof. reflexivity. Qed.

(** ** In every execution *)
Example l_core_parts {E L : Type} (P : @fact E L -> Prop) : Core P <-> P_line P /\ Others P. Proof. exact (TRHistPart.core_parts P). Qed.
Example l_links_all h r c d t b : RRun h r c d t b -> Links t b. Proof. exact (rrun_links h r c d t b). Qed.
Example l_inside t b : Links t b -> M_inside t -> ~ Core (Wire t). Proof. exact (TRHistMech.inside t b). Qed.
Example l_beyond t b : Links t b -> M_beyond t -> ~ Core (Wire t). Proof. exact (TRHistMech.beyond t b). Qed.
Example l_length_unread t b : Links t b -> M_length_unread t -> ~ Core (Wire t). Proof. exact (TRHistMech.length_unread t b). Qed.
Example l_pause t b : Links t b -> M_pause t -> ~ Core (Wire t). Proof. exact (TRHistMech.pause t b). Qed.
Example l_radix t b : Links t b -> M_radix t -> ~ Core (Wire t). Proof. exact (TRHistMech.radix t b). Qed.
Example l_head_length t : M_head_length t -> ~ Core (Wire t). Proof. exact (TRHistMech.head_length t). Qed.
Example l_interim_open t : M_interim_open t -> ~ Core (Wire t). Proof. exact (TRHistMech.interim_open t). Qed.
Example l_read_past t : M_over_read t -> ~ Core (Wire t). Proof. exact (TRHistMech.read_past t). Qed.
Example l_second_inside t : M_second_inside t -> ~ Core (Wire t). Proof. exact (TRHistMech.second_inside t). Qed.
Example l_h2_zero_always (F : HFXProxy.front) dn h r cu su G d0 t s c : Joint (F := F) dn (RStep h r cu su) G cu su d0 t s -> M_length_unread (HFXProxy.up_ev c t) -> ~ Core (Wire (HFXProxy.up_ev c t)).
Proof. exact (TRHistH2.h2_zero_always F dn h r cu su G d0 t s c). Qed.
Example l_view_sound t0 t : M_view t0 t -> (Core (Wire t) <-> Core (Wire t0)). Proof. exact (TRHistView.view_sound t0 t). Qed.

(** ** Reached *)
Example l_unread : (exists b, RRun as_get no_content cl2 px unread b) /\ M_length_unread unread /\ M_inside unread. Proof. exact (conj TRHistEx.unread_run (conj TRHistEx.unread_is TRHistEx.unread_inside)). Qed.
Example l_beyond_run : (exists b, RRun (kstd cl2) all_in cl2 px beyond_ b) /\ M_beyond beyond_. Proof. exact (conj TRHistEx.beyond_run TRHistEx.beyond_is). Qed.
Example l_pause_run : (exists b, RRun as_get no_content cl2 px pause_ b) /\ M_pause pause_. Proof. exact (conj TRHistEx.pause_run TRHistEx.pause_is). Qed.
Example l_radix_run : (exists b, RRun as_get base8 cl2 px radix_ b) /\ M_radix radix_. Proof. exact (conj TRHistEx.radix_run TRHistEx.radix_is). Qed.
Example l_head_run : (exists b, RRun as_get (std px) cl2 px head_ b) /\ M_head_length head_. Proof. exact (conj TRHistEx.head_run TRHistEx.head_is). Qed.
Example l_interim_run : (exists b, RRun to_the_end (std px) cl2 px interim_ b) /\ M_interim_open interim_. Proof. exact (conj TRHistEx.interim_run TRHistEx.interim_is). Qed.
Example l_over_run : (exists b, RRun three_more (std px) cl2 px over_ b) /\ M_over_read over_. Proof. exact (conj TRHistEx.over_run TRHistEx.over_is). Qed.
Example l_split_run : (exists b, RRun no_rsp_content (std px) cl2 px split_ b) /\ M_second_inside split_. Proof. exact (conj TRHistEx.split_run TRHistEx.split_is). Qed.
Example l_only_line : Only_line unread /\ Only_line pause_ /\ Only_line radix_ /\ Only_line beyond_ /\ Only_line head_ /\ Only_line interim_ /\ Only_line over_ /\ Only_line split_. Proof. exact TRHistPart.only_line. Qed.
Example l_queue : (exists b, RRun (kstd cl2) no_content cl2 px queue_ b) /\ ~ P_line (Wire queue_) /\ ~ P_answer (Wire queue_) /\ Five (Wire queue_). Proof. exact (conj TRHistPart.queue_run (conj TRHistPart.queue_line (conj TRHistPart.queue_answer TRHistPart.queue_five))). Qed.
Example l_view_run q : req_method q = B "GET" -> (exists b, RRun (kstd cl2) (reads_as q) cl2 px (view_ q) b) /\ Core (Wire (view_ q)). Proof. intros G. exact (conj (TRHistEx.view_run q G) (TRHistEx.view_core q G)). Qed.
Example l_waits : (exists b, RRun (kstd cl2) sees_length cl2 px waits_ b /\ M_waits waits_ b) /\ Core (Wire waits_). Proof. exact (conj TRHistEx.waits_run TRHistEx.waits_core). Qed.
Example l_h2_zero : exists (t : list (HFXProxy.pev (h2_front lim top))) s, Joint (F := (h2_front lim top)) (HFXProxy.f_step (h2_front lim top)) (RStep as_get no_content cx px) length_told cx px hst0 t s /\ HFXProxy.up_ev 0 t = unread /\ M_length_unread (HFXProxy.up_ev 0 t) /\ ~ Core (Wire (HFXProxy.up_ev 0 t)).
Proof. destruct TRHistH2.h2_zero as (t & s & A & _ & B & C & D). exact (ex_intro _ t (ex_intro _ s (conj A (conj B (conj C D))))). Qed.
