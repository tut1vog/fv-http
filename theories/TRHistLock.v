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
From FvHttp Require Import Bytes Abnf Grammar Facts Spec Response RRole HFUri HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFMultiEx HFExpectConnEx HFXRun HFXInst HFXOctets HFXPairEx HFH2Control HFXH2Unit HFXH2Wire HFXH2Front HFXH2Ex HFXH2PairEx QARead QARecv QAPair TRBook TRCommon TRHop TRHistMech TRHistOut TRHistEx TRHistH2 TRHistView TRHistPart HXWrite TRHistAny TRHistAnyEx TRHistAnyH2 TRDesync HXReply HXPledge HXOrder HXOrderEx TRHistOrder TRHistDesync TRHistRsp TRNeed RSer.
From FvHttp Require HFXProxy HFExpectConnEx HFSwitchEx TRVia2 TRConn3 TRPledge TRGate TRLife TRRelock TRHistSame TRHistCover TRTwice TRMade TRUnits TRUnits2 TRUnits3 TRFreeTwo TRFreeRun TRConn3 TRExact3 TRHistMade TRFive TRFiveVia TRFiveDomain TRBreachPair TRFreePair TRDesyncPair TRBack HFXBack HFXH3End.
From Stdlib Require String.
Import ListNotations String.StringSyntax. Local Open Scope string_scope. Local Open Scope list_scope. Local Open Scope nat_scope.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** The words *)
Example d_core {E L : Type} (P : @fact E L -> Prop) : Core P <->
  (forall c d, P (Says c) -> P (Says d) -> c_line c = c_line d /\ Nat.max (c_from c) (c_from d) < Nat.min (c_to c) (c_to d) ->
     (forall x y, c_who c = Some x -> c_who d = Some y -> x = y) /\ c_from c = c_from d /\ c_last c = c_last d /\ (c_ext c = Whole -> c_to d <= c_to c /\ c_ext d <> Broken) /\ (c_ext d = Whole -> c_to c <= c_to d /\ c_ext c <> Broken)) /\
  (forall m q c d x y, P (Answers m q) -> P (Says c) -> P (Says d) -> (c_line c, c_from c) = m -> (c_line d, c_from d) = q -> c_from c < c_to c -> c_from d < c_to d -> c_who c = Some x -> c_who d = Some y -> x = y) /\
  (forall m q r, P (Answers m q) -> P (Relays m r) -> ~ P (Stray r) /\ forall q', P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q) /\
  (forall m c, P (Stray m) -> P (Says c) -> (c_line c, c_from c) = m -> c_from c < c_to c -> c_who c = None) /\
  (forall m b b', P (Exits m b) -> P (Exits m b') -> b = b').
Proof. split; [intros [A B C D F]; exact (conj A (conj B (conj C (conj D F))))|intros (A & B & C & D & F); constructor; assumption]. Qed.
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
  (forall m q r, P (Answers m q) -> P (Relays m r) -> ~ P (Stray r) /\ forall q', P (Answers r q') -> ~ P (Own q') /\ forall q0, P (Relays q' q0) -> q0 = q) /\
  (forall m c, P (Stray m) -> P (Says c) -> (c_line c, c_from c) = m -> c_from c < c_to c -> c_who c = None) /\
  (forall m b b', P (Exits m b) -> P (Exits m b') -> b = b')). Proof. reflexivity. Qed.
Example d_five {E L : Type} (P : @fact E L -> Prop) : Others P <-> P_answer P /\ Five P. Proof. reflexivity. Qed.
Example d_only_answer t : Only_answer t <-> ~ P_answer (Sourced t) /\ P_line (Sourced t) /\ P_cross (Sourced t) /\ P_stray (Sourced t) /\ P_out (Sourced t). Proof. reflexivity. Qed.
Example d_sourced t f : Sourced t f <-> (of_source f = false /\ Wire (wire t) f) \/ (exists g j k, Made t g (Some j) /\ nth_error (takes (wire t)) j = Some k /\ f = Answers (false, ri_at g) (true, tk_from k)) \/ (exists g, Made t g None /\ f = Stray (false, ri_at g)) \/
  (exists g cl f0 t1 t2, t = t1 ++ OEv (HEarly g cl f0) :: t2 /\ nth_error (takes (wire t)) (ri_group g) = None /\ f = Answers (false, ri_at g) (true, bk_pos (book_of (wire t1)))).
Proof. split; [intros [f0 A B|g j k A B|g A|g cl f0 t1 t2 A B]; eauto 12|intros [[A B]|[(g & j & k & A & B & ->)|[(g & A & ->)|(g & cl & f0 & t1 & t2 & A & B & ->)]]]; [exact (S_wire _ _ A B)|exact (S_for _ _ _ _ A B)|exact (S_none _ _ A)|exact (S_early _ _ _ _ _ _ A B)]]. Qed.
Example d_only_line t : Only_line t = (~ P_line (Wire t) /\ Others (Wire t)). Proof. reflexivity. Qed.

(** The ways to read, and the mechanisms whose messages break the rules. *)
Example d_by_length x r : By_length x r = (exists p rl fs v b, Head p x rl fs (b ++ r) /\ In v (field_values s_content_length fs) /\ len b = decimal_value v). Proof. reflexivity. Qed.
Example d_by_pieces ln tr x r : By_pieces ln tr x r = (exists p rl fs y, Head p x rl fs y /\ field_values s_transfer_encoding fs <> [] /\ Pieces ln tr y r). Proof. reflexivity. Qed.
Example d_pieces (ln : bytes -> nat -> bytes -> Prop) (tr : bytes -> bytes -> Prop) x r : Pieces ln tr x r <-> (exists y, ln x 0 y /\ tr y r) \/ exists n d y, ln x n (d ++ [CR; LF] ++ y) /\ 0 < n /\ len d = n /\ Pieces ln tr y r.
Proof. split; [intros [? ? ? A B|? ? ? ? ? A B C D]; [left|right]; eauto 8|intros [(y & A & B)|(n & d & y & A & B & C & D)]; [exact (Pc_last _ _ _ _ _ A B)|exact (Pc_more _ _ _ _ _ _ _ A B C D)]]. Qed.
Example d_by_head x r : By_head x r = (exists p rl fs, Head p x rl fs r). Proof. reflexivity. Qed.
Example d_as_sent x r : As_sent x r = (r = []). Proof. reflexivity. Qed.
Example d_two_ends t y (A B : bytes -> bytes -> Prop) : Two_ends t y A B = (A (qi_text y) [] /\ exists z r, Taken_to t y z /\ B (firstn (z - qi_at y) (skipn (qi_at y) (outs ToServer t)) ++ r) r /\ qi_text y <> [] /\ qi_at y < z /\ z <> past y). Proof. reflexivity. Qed.
Example d_cl_te t : M_cl_te t = (exists y ln tr, field_values s_content_length (req_fields (qi_req y)) <> [] /\ field_values s_transfer_encoding (req_fields (qi_req y)) <> [] /\ Two_ends t y By_length (By_pieces ln tr)). Proof. reflexivity. Qed.
Example d_te_cl t : M_te_cl t = (exists y ln tr B, field_values s_transfer_encoding (req_fields (qi_req y)) <> [] /\ (B = By_length \/ B = By_head) /\ Two_ends t y (By_pieces ln tr) B). Proof. reflexivity. Qed.
Example d_te_te t : M_te_te t = (exists y ln tr ln' tr', field_values s_transfer_encoding (req_fields (qi_req y)) <> [] /\ Two_ends t y (By_pieces ln tr) (By_pieces ln' tr')). Proof. reflexivity. Qed.
Example d_header t : M_header t = (exists y, Two_ends t y (fun x r => blank x = Some r) By_head). Proof. reflexivity. Qed.
Example d_length_short t : M_length_short t = (exists y, field_values s_content_length (req_fields (qi_req y)) <> [] /\ Two_ends t y As_sent By_length /\ exists z, Taken_to t y z /\ z < past y). Proof. reflexivity. Qed.
Example d_pieces_unmeant t : M_pieces_unmeant t = (exists y ln tr, field_values s_transfer_encoding (req_fields (qi_req y)) <> [] /\ Two_ends t y As_sent (By_pieces ln tr)). Proof. reflexivity. Qed.
Example d_length_long t : M_length_long t = (exists y y' z, field_values s_content_length (req_fields (qi_req y)) <> [] /\ Two_ends t y As_sent By_length /\ Taken_to t y z /\ In y' (begun t) /\ qi_at y' = past y /\ past y < z). Proof. reflexivity. Qed.
Example d_early t : M_early t = (exists y y' z t1 t2 g cl, req_body (qi_req y) = [] /\ field_values s_content_length (req_fields (qi_req y)) <> [] /\ Two_ends t y As_sent By_length /\ Taken_to t y z /\
  t = t1 ++ t2 /\ In y (begun t1) /\ In (XsEarly g cl) t1 /\ In y' (begun t2) /\ qi_at y' = past y /\ past y < z). Proof. reflexivity. Qed.
Example d_two_in_one t : M_two_in_one t = (exists y u1 u2 q1 q2 i j m m' due due' c1 c2, In y (begun t) /\ qi_text y = u1 ++ u2 /\ ReqOctets strict u1 q1 c1 /\ ReqOctets strict u2 q2 c2 /\
  In (XsTake i (Took q1) (qi_at y) (qi_at y + len u1) m due) t /\ In (XsTake j (Took q2) (qi_at y + len u1) (past y) m' due') t). Proof. reflexivity. Qed.

(** ** In every execution *)
Example l_two_ends w h r c d t b y A B : WRun w h r c d t b -> Two_ends t y A B -> ~ Core (Wire t). Proof. exact (TRHistAny.two_ends w h r c d t b y A B). Qed.
Example l_cl_te w h r c d t b : WRun w h r c d t b -> M_cl_te t -> ~ Core (Wire t). Proof. exact (TRHistAny.cl_te w h r c d t b). Qed.
Example l_te_cl w h r c d t b : WRun w h r c d t b -> M_te_cl t -> ~ Core (Wire t). Proof. exact (TRHistAny.te_cl w h r c d t b). Qed.
Example l_te_te w h r c d t b : WRun w h r c d t b -> M_te_te t -> ~ Core (Wire t). Proof. exact (TRHistAny.te_te w h r c d t b). Qed.
Example l_header w h r c d t b : WRun w h r c d t b -> M_header t -> ~ Core (Wire t). Proof. exact (TRHistAny.header w h r c d t b). Qed.
Example l_length_short w h r c d t b : WRun w h r c d t b -> M_length_short t -> ~ Core (Wire t). Proof. exact (TRHistAny.length_short w h r c d t b). Qed.
Example l_pieces_unmeant w h r c d t b : WRun w h r c d t b -> M_pieces_unmeant t -> ~ Core (Wire t). Proof. exact (TRHistAny.pieces_unmeant w h r c d t b). Qed.
Example l_length_long w h r c d t b : WRun w h r c d t b -> M_length_long t -> ~ Core (Wire t). Proof. exact (TRHistAny.length_long w h r c d t b). Qed.
Example l_early w h r c d t b : WRun w h r c d t b -> M_early t -> ~ Core (Wire t). Proof. exact (TRHistAny.early w h r c d t b). Qed.
Example l_two_in_one w h r c d t b : WRun w h r c d t b -> M_two_in_one t -> ~ Core (Wire t). Proof. exact (TRHistAny.two_in_one w h r c d t b). Qed.
Example l_credited t g j i k y : Made t g (Some j) -> Credited t g i -> ri_text g <> [] -> i <> j -> nth_error (takes (wire t)) j = Some k -> nth_error (begun (wire t)) j = Some y -> qi_text y <> [] -> qi_at y = tk_from k -> ~ Core (Sourced t). Proof. exact (TRHistOrder.credited t g j i k y). Qed.
Example l_credited_d t g j i k y : Made t g (Some j) -> Credited t g i -> ri_text g <> [] -> i <> j -> nth_error (takes (wire t)) j = Some k -> nth_error (begun (wire t)) j = Some y -> qi_at y = tk_from k -> D_attribution (deeds_s t). Proof. exact (TRHistOrder.credited_d t g j i k y). Qed.
Example l_unframed t : M_unframed t -> ~ Core (Wire t). Proof. exact (TRHistRsp.unframed t). Qed.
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

(** The same mechanisms, and the definition of a desync, which does not
    know the core. *)
Example l_two_ends_d w h r c d t b y A B : WRun w h r c d t b -> Two_ends t y A B -> Desync (deeds1 t). Proof. exact (TRHistDesync.two_ends_d w h r c d t b y A B). Qed.
Example l_cl_te_d w h r c d t b : WRun w h r c d t b -> M_cl_te t -> Desync (deeds1 t). Proof. exact (TRHistDesync.cl_te_d w h r c d t b). Qed.
Example l_te_cl_d w h r c d t b : WRun w h r c d t b -> M_te_cl t -> Desync (deeds1 t). Proof. exact (TRHistDesync.te_cl_d w h r c d t b). Qed.
Example l_te_te_d w h r c d t b : WRun w h r c d t b -> M_te_te t -> Desync (deeds1 t). Proof. exact (TRHistDesync.te_te_d w h r c d t b). Qed.
Example l_header_d w h r c d t b : WRun w h r c d t b -> M_header t -> Desync (deeds1 t). Proof. exact (TRHistDesync.header_d w h r c d t b). Qed.
Example l_length_short_d w h r c d t b : WRun w h r c d t b -> M_length_short t -> Desync (deeds1 t). Proof. exact (TRHistDesync.length_short_d w h r c d t b). Qed.
Example l_pieces_unmeant_d w h r c d t b : WRun w h r c d t b -> M_pieces_unmeant t -> Desync (deeds1 t). Proof. exact (TRHistDesync.pieces_unmeant_d w h r c d t b). Qed.
Example l_length_long_d w h r c d t b : WRun w h r c d t b -> M_length_long t -> Desync (deeds1 t). Proof. exact (TRHistDesync.length_long_d w h r c d t b). Qed.
Example l_early_d w h r c d t b : WRun w h r c d t b -> M_early t -> Desync (deeds1 t). Proof. exact (TRHistDesync.early_d w h r c d t b). Qed.
Example l_two_in_one_d w h r c d t b : WRun w h r c d t b -> M_two_in_one t -> Desync (deeds1 t). Proof. exact (TRHistDesync.two_in_one_d w h r c d t b). Qed.
Example l_inside_d t b : Links t b -> M_inside t -> Desync (deeds1 t). Proof. exact (TRHistDesync.inside_d t b). Qed.
Example l_beyond_d t b : Links t b -> M_beyond t -> Desync (deeds1 t). Proof. exact (TRHistDesync.beyond_d t b). Qed.
Example l_length_unread_d t b : Links t b -> M_length_unread t -> Desync (deeds1 t). Proof. exact (TRHistDesync.length_unread_d t b). Qed.
Example l_pause_d t b : Links t b -> M_pause t -> Desync (deeds1 t). Proof. exact (TRHistDesync.pause_d t b). Qed.
Example l_radix_d t b : Links t b -> M_radix t -> Desync (deeds1 t). Proof. exact (TRHistDesync.radix_d t b). Qed.
Example l_head_length_d t : M_head_length t -> Desync (deeds1 t). Proof. exact (TRHistDesync.head_length_d t). Qed.
Example l_interim_open_d t : M_interim_open t -> Desync (deeds1 t). Proof. exact (TRHistDesync.interim_open_d t). Qed.
Example l_read_past_d t : M_over_read t -> Desync (deeds1 t). Proof. exact (TRHistDesync.read_past_d t). Qed.
Example l_second_inside_d t : M_second_inside t -> Desync (deeds1 t). Proof. exact (TRHistDesync.second_inside_d t). Qed.
Example l_unframed_d t : M_unframed t -> Desync (deeds1 t). Proof. exact (TRHistRsp.unframed_d t). Qed.
Example l_h2_zero_always_d (F : HFXProxy.front) dn h r cu su G d0 t s c : Joint (F := F) dn (RStep h r cu su) G cu su d0 t s -> M_length_unread (HFXProxy.up_ev c t) -> Desync (deeds1 (HFXProxy.up_ev c t)).
Proof. intros R M. destruct (TRHistH2.joint_links F dn h r cu su G d0 t s c R) as (b & L). exact (TRHistDesync.length_unread_d _ _ L M). Qed.
Example l_view_sound_d t0 t : M_view t0 t -> (Desync (deeds1 t) <-> Desync (deeds1 t0)). Proof. exact (TRHistDesync.view_d t0 t). Qed.
Example l_view_run_d q : ~ Desync (deeds1 (view_ q)). Proof. exact (TRHistDesync.view_fine q). Qed.
Example l_waits_d : ~ Desync (deeds1 waits_). Proof. exact TRHistDesync.waits_fine. Qed.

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
(** Reached with any rule for writing. *)
Example l_only_line_any : Only_line cl_te_ /\ Only_line te_cl_ /\ Only_line te_te_ /\ Only_line header_ /\ Only_line two_one /\ Only_line short_ /\ Only_line unmeant_ /\ Only_line long_ /\ Only_line early_. Proof. exact TRHistAnyH2.only_line_any. Qed.
Example l_cl_te_run : (exists b, WRun as_is (kstd cl2) chunk_first cl2 px cl_te_ b) /\ M_cl_te cl_te_. Proof. exact (conj TRHistAnyEx.cl_te_run TRHistAnyEx.cl_te_is). Qed.
Example l_te_cl_run : (exists b, WRun in_pieces (kstd cl2) length_first cl2 px te_cl_ b) /\ M_te_cl te_cl_. Proof. exact (conj TRHistAnyEx.te_cl_run TRHistAnyEx.te_cl_is). Qed.
Example l_te_te_run : (exists b, WRun strictly (kstd cl2) trailer_drop cl2 px te_te_ b) /\ M_te_te te_te_. Proof. exact (conj TRHistAnyEx.te_te_run TRHistAnyEx.te_te_is). Qed.
Example l_header_run : (exists b, WRun as_is (kstd cl2) lf_ends cl2 px header_ b) /\ M_header header_. Proof. exact (conj TRHistAnyEx.header_run TRHistAnyEx.header_is). Qed.
Example l_early_run : (exists b, WRun as_is (kstd cl2) length_later cl2 px early_ b) /\ M_early early_. Proof. exact (conj TRHistAnyEx.early_run TRHistAnyEx.early_is). Qed.
Example l_two_run : (exists b, WRun as_is (kstd cl2) (std px) cl2 px two_one b) /\ M_two_in_one two_one. Proof. exact (conj TRHistAnyEx.two_run TRHistAnyEx.two_is). Qed.
Example l_h2_length : exists (t : list (HFXProxy.pev (h2_front lim top))) s, Written (h2_front lim top) (HFXProxy.f_step (h2_front lim top)) as_is (kstd cx) length_first cx px hst0 copies t s /\ HFXProxy.up_ev 0 t = short_ /\ M_length_short (HFXProxy.up_ev 0 t) /\ ~ Core (Wire (HFXProxy.up_ev 0 t)).
Proof. destruct TRHistAnyH2.wrong_length as (t & s & A & _ & _ & B & C & D). exact (ex_intro _ t (ex_intro _ s (conj A (conj B (conj C D))))). Qed.
Example l_h2_coding : exists (t : list (HFXProxy.pev (h2_front lim top))) s, Written (h2_front lim top) (HFXProxy.f_step (h2_front lim top)) as_is (kstd cx) chunk_first cx px hst0 copies t s /\ HFXProxy.up_ev 0 t = unmeant_ /\ M_pieces_unmeant (HFXProxy.up_ev 0 t) /\ ~ Core (Wire (HFXProxy.up_ev 0 t)).
Proof. destruct TRHistAnyH2.wrong_coding as (t & s & A & _ & _ & B & C & D). exact (ex_intro _ t (ex_intro _ s (conj A (conj B (conj C D))))). Qed.
Example l_h2_long : exists (t : list (HFXProxy.pev (h2_front lim top))) s, Written (h2_front lim top) (HFXProxy.f_step (h2_front lim top)) as_is (kstd cx) length_first cx px hst0 copies t s /\ HFXProxy.up_ev 0 t = long_ /\ M_length_long (HFXProxy.up_ev 0 t) /\ ~ Core (Wire (HFXProxy.up_ev 0 t)).
Proof. destruct TRHistAnyH2.too_long as (t & s & A & _ & _ & B & C & D). exact (ex_intro _ t (ex_intro _ s (conj A (conj B (conj C D))))). Qed.
Example l_h2_split : exists (t : list (HFXProxy.pev (h2_front lim top))) s, Written (h2_front lim top) (HFXProxy.f_step (h2_front lim top)) as_is (kstd cx) (std px) cx px hst0 copies t s /\ HFXProxy.up_ev 0 t = two_one /\ M_two_in_one (HFXProxy.up_ev 0 t) /\ ~ Core (Wire (HFXProxy.up_ev 0 t)).
Proof. destruct TRHistAnyH2.line_in_path as (t & s & A & _ & _ & B & C & D). exact (ex_intro _ t (ex_intro _ s (conj A (conj B (conj C D))))). Qed.
Example l_order_run : (exists x, ORun hstd (ghf cl2 origin2) each_once cl2 origin2 crossed_half x) /\ (exists x, ORun hstd (ghf cl2 origin2) each_once cl2 origin2 crossed x) /\ (exists x, ORun hstd (ghf cl2 origin2) each_once cl2 origin2 alike_half x) /\ (exists x, ORun hstd (ghf cl2 origin2) each_once cl2 origin2 alike x).
Proof. exact (conj HXOrderEx.crossed_half_run (conj HXOrderEx.crossed_run (conj HXOrderEx.alike_half_run HXOrderEx.alike_run))). Qed.
Example l_only_answer : Only_answer crossed_half /\ Only_answer crossed /\ Only_answer alike_half /\ Only_answer alike. Proof. exact TRHistOrder.answer_alone. Qed.
Example l_order_d : Desync (deeds_s crossed_half) /\ Desync (deeds_s crossed) /\ Desync (deeds_s alike_half) /\ Desync (deeds_s alike).
Proof. destruct TRHistOrder.order_desync as ((_ & A & _) & (_ & B & _) & (_ & C & _) & (_ & D & _)). exact (conj A (conj B (conj C D))). Qed.
Example l_turn : Core (Sourced straight) /\ Core (Sourced ahead) /\ ~ Desync (deeds_s straight) /\ ~ Desync (deeds_s ahead).
Proof. exact (conj (proj1 TRHistOrder.turn_core) (conj (proj1 (proj2 TRHistOrder.turn_core)) (conj (proj1 TRHistOrder.order_fine) (proj1 (proj2 TRHistOrder.order_fine))))). Qed.
Example l_place_blind : Core (Wire (wire crossed_half)) /\ Core (Wire (wire crossed)) /\ Core (Wire (wire alike_half)) /\ Core (Wire (wire alike)). Proof. exact TRHistOrder.place_blind. Qed.
Example l_source_kept hd g o c d t x r j : ORun hd g o c d t x -> Made t r (Some j) -> exists q, Sourced t (Answers (false, ri_at r) q). Proof. exact (TRHistOrder.source_kept hd g o c d t x r (Some j)). Qed.
Example l_no_judge (J : list hev -> cconn * sconn -> Prop) : ~ forall o t x, ORun hstd (ghf cl2 origin2) o cl2 origin2 t x -> (J (HXOrder.plain t) (o_two x) <-> Desync (deeds_s t)). Proof. exact (TRHistOrder.no_judge J). Qed.
Example l_unframed_run : ((exists b, GRun (gw (kstd cl2)) cl2 origin2 zero_ b) /\ M_unframed zero_) /\ ((exists b, GRun (gw stays) cl2 origin2 coded_ b) /\ M_unframed coded_ /\ field_values s_content_length (rsp_fields f1) <> [] /\ field_values s_transfer_encoding (rsp_fields f1) <> []).
Proof. exact (conj (conj TRHistRsp.zero_run TRHistRsp.zero_is) (conj TRHistRsp.coded_run TRHistRsp.coded_is)). Qed.
Example l_only_line_rsp : Only_line zero_ /\ Only_line coded_. Proof. exact TRHistRsp.only_line_rsp. Qed.
Example l_next_d : D_consumption (deeds1 zero_) /\ D_consumption (deeds1 coded_). Proof. exact TRHistRsp.taken_for_next. Qed.
Example l_no_judge_once (J : list hev -> cconn * sconn -> Prop) : ~ forall t x, ORun hstd (ghf cl2 origin2) each_once cl2 origin2 t x -> (J (HXOrder.plain t) (o_two x) <-> Desync (deeds_s t)). Proof. exact (TRHistOrder.no_judge_once J). Qed.
(** What no past desync needs, and [Life], which is not of the core. *)
Example d_only_stray t : Only_stray t <-> ~ P_stray (Wire t) /\ P_line (Wire t) /\ P_answer (Wire t) /\ P_cross (Wire t) /\ P_out (Wire t). Proof. reflexivity. Qed.
Example d_only_out t : Only_out t <-> ~ P_out (Wire t) /\ P_line (Wire t) /\ P_answer (Wire t) /\ P_cross (Wire t) /\ P_stray (Wire t). Proof. reflexivity. Qed.
Example l_stray : (exists b, XRun cl2 origin_idle stray_ b) /\ Only_stray stray_ /\ Desync (deeds1 stray_). Proof. exact (conj stray_run (conj stray_only stray_desync)). Qed.
Example l_out : (exists b, GRun loose cl2 HFSwitchEx.origin_up out_ b) /\ Only_out out_ /\ Desync (deeds1 out_). Proof. exact (conj out_run (conj out_only out_desync)). Qed.
Example d_core_parts {E L : Type} (P : @fact E L -> Prop) : (Core P <-> P_line P /\ P_answer P /\ P_cross P /\ P_stray P /\ P_out P) /\ (Core_six P <-> Core P /\ P_life P). Proof. exact (conj (TRLife.less_is P) (iff_refl _)). Qed.
Example d_life {E L : Type} (P : @fact E L -> Prop) : P_life P <-> (
  (forall c d x, P (Says c) -> P (Says d) -> c_who c = Some x -> c_who d = Some x -> c_line c = c_line d -> c_from c < c_to c -> c_from d < c_to d -> c_last c = true -> c_from d <= c_from c)). Proof. reflexivity. Qed.
Example l_life_1 hd g o c d t x : ORun hd g o c d t x -> (Core_six (Wire (wire t)) <-> Core (Wire (wire t))) /\ (Core_six (Sourced t) <-> Core (Sourced t)). Proof. exact (TRLife.less_order hd g o c d t x). Qed.
Example l_life_2 t : Core_six (TRVia2.Conn2 t) <-> Core (TRVia2.Conn2 t). Proof. exact (TRLife.less2 t). Qed.
Example l_life_3 t : TRLife.Read_some t -> (Core_six (TRConn3.Conn3 t) <-> Core (TRConn3.Conn3 t)). Proof. exact (TRLife.less3 t). Qed.
Example l_life_twice : Core TRLife.twice /\ ~ P_life TRLife.twice. Proof. exact TRLife.twice_life. Qed.
(** The witnesses with what the server is bound to, under any rule. *)
Example l_relock r cc sc : (forall t, Only_line t -> ~ P_line (TRPledge.Wire_ r cc sc t) /\ Others (TRPledge.Wire_ r cc sc t)) /\
  (TRRelock.Only_answer_ r cc sc crossed_half /\ TRRelock.Only_answer_ r cc sc crossed /\ TRRelock.Only_answer_ r cc sc alike_half /\ TRRelock.Only_answer_ r cc sc alike) /\
  (~ P_stray (TRPledge.Wire_ r cc sc stray_) /\ P_line (TRPledge.Wire_ r cc sc stray_) /\ P_answer (TRPledge.Wire_ r cc sc stray_) /\ P_cross (TRPledge.Wire_ r cc sc stray_) /\ P_out (TRPledge.Wire_ r cc sc stray_)) /\
  (~ P_out (TRPledge.Wire_ r cc sc out_) /\ P_line (TRPledge.Wire_ r cc sc out_) /\ P_answer (TRPledge.Wire_ r cc sc out_) /\ P_cross (TRPledge.Wire_ r cc sc out_) /\ P_stray (TRPledge.Wire_ r cc sc out_)).
Proof. exact (conj (TRRelock.relock_line r cc sc) (conj (TRRelock.relock_answer r cc sc) (conj (TRRelock.relock_stray r cc sc) (TRRelock.relock_out r cc sc)))). Qed.
(** The same octets, read as they were meant. *)
Example d_fine t : TRHistSame.Fine t <-> Core (Wire t) /\ ~ Desync (deeds1 t) /\ forall r cc sc, Core (TRPledge.Wire_ r cc sc t). Proof. reflexivity. Qed.
Example l_same : let t1 := TRHistSame.whole_ q1 (bare q1) u1 in let t2 := TRHistSame.whole_ q2 (bare q2) u2 in let t4 := TRHistSame.whole_ q4 (bare q4) u4 in let t7 := TRHistSame.whole_ q7 q7' u7 in
  ((exists b, WRun as_is (kstd cl2) length_first cl2 px t1 b) /\ TRHistSame.Fine t1) /\ ((exists b, WRun in_pieces (kstd cl2) chunk_first cl2 px t2 b) /\ TRHistSame.Fine t2) /\
  ((exists b, WRun strictly (kstd cl2) TRHistSame.trailer_both cl2 px t4 b) /\ TRHistSame.Fine t4) /\ ((exists b, WRun as_is (kstd cl2) TRHistSame.blank_ends cl2 px t7 b) /\ TRHistSame.Fine t7).
Proof. exact (conj TRHistSame.same_length (conj TRHistSame.same_pieces (conj TRHistSame.same_trailer TRHistSame.same_head))). Qed.
Example l_same_client : let sent := filter TRHistSame.by_client in sent (TRHistSame.whole_ q1 (bare q1) u1) = sent cl_te_ /\ sent (TRHistSame.whole_ q2 (bare q2) u2) = sent te_cl_ /\ sent (TRHistSame.whole_ q4 (bare q4) u4) = sent te_te_ /\ sent (TRHistSame.whole_ q7 q7' u7) = sent header_.
Proof. exact TRHistSame.same_client. Qed.
Example d_good w c r t : TRHistCover.Good w c r t <-> (exists b, WRun w (kstd c) r c px t b) /\ TRHistSame.Fine t /\ forall r' cc sc, ~ Desync (TRPledge.deeds_ r' cc sc t). Proof. reflexivity. Qed.
Example l_cover : let whole := TRHistSame.whole_ in let ser := TRHistCover.by_ser in
  (TRHistCover.Good as_is cl2 ser (whole q9 q9 u9) /\ TRHistCover.Good as_is cx ser (whole q9 q9 u9)) /\ TRHistCover.Good as_is cx ser (whole q19 q19 u19) /\ TRHistCover.Good as_is cx ser (whole q20 q20 u20) /\
  TRHistCover.Good as_is cx ser TRHistCover.two_meant /\ TRHistCover.Good as_is cl2 lf_ends TRHistCover.late_.
Proof. exact (conj TRHistCover.meant_split (conj TRHistCover.meant_short (conj TRHistCover.meant_pieces (conj TRHistCover.meant_long TRHistCover.late_answer)))). Qed.
Example l_cover_client : let sent := TRHistCover.clients in let whole := TRHistSame.whole_ in
  sent (whole q9 q9 u9) = sent two_one /\ sent (whole q19 q19 u19) = sent short_ /\ sent (whole q20 q20 u20) = sent unmeant_ /\ sent TRHistCover.two_meant = sent long_ /\ sent TRHistCover.late_ = sent early_.
Proof. exact TRHistCover.same_side. Qed.
Example l_five {L : Type} (P : @fact nat L -> Prop) (D : deed L -> Prop) : TRTwice.Backed P D -> Core P -> ~ Desync D. Proof. exact (TRTwice.five_enough P D). Qed.
Example l_twice : TRTwice.Backed TRLife.twice TRTwice.twice_deeds /\ Core TRLife.twice /\ ~ P_life TRLife.twice /\ ~ Desync TRTwice.twice_deeds. Proof. exact (conj TRTwice.twice_backed TRTwice.twice_calm). Qed.
(** ** On the settled source, the pledges, and the units that were in no message *)
Example l_made g c d : let bad t := (exists x, ORun hstd (ghf cl2 origin2) each_once cl2 origin2 t x) /\ Desync (TRMade.deeds_o g c d t) /\ ~ P_answer (TRMade.Sourced_ g c d t) /\ P_line (TRMade.Sourced_ g c d t) /\
  P_cross (TRMade.Sourced_ g c d t) /\ P_stray (TRMade.Sourced_ g c d t) /\ P_out (TRMade.Sourced_ g c d t) in bad crossed_half /\ bad crossed /\ bad alike_half /\ bad alike.
Proof. exact (TRHistMade.made_alone g c d). Qed.
Example l_made_fine g c d : let good t := Core (TRMade.Sourced_ g c d t) /\ ~ Desync (TRMade.deeds_o g c d t) in good straight /\ good ahead /\ good alike_own. Proof. exact (TRHistMade.made_fine g c d). Qed.
Example l_units hd g o c d t x : TRMade.Plain_ g -> ORun hd g o c d t x -> (TRUnits.Desync_u (TRMade.deeds_o g c d t) (fun l p (_ : nat) => TRHistMade.Taken (deeds_s t) l p) (TRHistMade.Nowhere (deeds_s t)) <-> Desync (TRMade.deeds_o g c d t)). Proof. exact (TRHistMade.order_u_same hd g o c d t x). Qed.
Example l_five1 hd g o c d t x : TRMade.Plain_ g -> ORun hd g o c d t x -> (Core (TRMade.Sourced_ g c d t) <-> ~ TRUnits.Desync_u (TRMade.deeds_o g c d t) (fun l p (_ : nat) => TRHistMade.Taken (deeds_s t) l p) (TRHistMade.Nowhere (deeds_s t))). Proof. exact (TRFive.five1 hd g o c d t x). Qed.
Example l_five2 t : Core (TRUnits2.Src2 t) <-> ~ TRUnits2.Desync2 t. Proof. exact (TRFive.five2 t). Qed.
Example l_five3 t s : HFXH3End.CRun t s -> TRExact3.Full_frames t -> TRExact3.One_way t -> TRExact3.Done_then t -> (Core (TRUnits3.Src3 t) <-> ~ TRUnits3.Desync3 t). Proof. exact (TRFive.five3 t s). Qed.
Example l_six1 hd g o c d t x : ORun hd g o c d t x -> (Core_six (TRMade.Sourced_ g c d t) <-> Core (TRMade.Sourced_ g c d t)). Proof. exact (TRFive.six1 hd g o c d t x). Qed.
Example l_six2 t : (Core_six (TRFreeRun.Free t) <-> Core (TRFreeRun.Free t)) /\ (Core_six (TRUnits2.Src2 t) <-> Core (TRUnits2.Src2 t)). Proof. exact (TRFive.six2 t). Qed.
Example l_six3 t : TRLife.Read_some t -> (Core_six (TRUnits3.Src3 t) <-> Core (TRUnits3.Src3 t)). Proof. exact (TRFive.six3 t). Qed.
Example l_six_nine rd ru cd sd cu su Sd Md Td Su Fit vd vu (G : HFXBack.plan (TRDesyncPair.dw_F (TRFreePair.down_any rd cd sd Sd Md Td Fit vd)) (TRDesyncPair.uw_B (TRFreePair.up_any ru cu su Su vu))) t s :
  let Dn := TRFreePair.down_any rd cd sd Sd Md Td Fit vd in let Up := TRFreePair.up_any ru cu su Su vu in let N := TRFreePair.nine_facts rd ru cd sd cu su Sd Md Td Su Fit vd vu t in
  HFXBack.BRun G (TRDesyncPair.dw_0 Dn) t s -> TRFiveVia.reads_down rd cd sd Sd Md Td Fit vd (HFXBack.downs_b t) -> (forall c, TRFiveVia.reads_up ru cu su Su vu (HFXBack.ups_b c t)) ->
  (Core_six (TRDesyncPair.facts_all Dn Up t) <-> Core (TRDesyncPair.facts_all Dn Up t)) /\ (Core_six N <-> Core N). Proof. exact (TRFiveVia.six_nine rd ru cd sd cu su Sd Md Td Su Fit vd vu G t s). Qed.
(** ** The five in one domain, on the settled facts and deeds *)
Example d_holds {E L : Type} (k : TRFiveDomain.clause) (P : @fact E L -> Prop) : TRFiveDomain.holds k P = match k with TRFiveDomain.Line => P_line P | TRFiveDomain.Answer => P_answer P | TRFiveDomain.Cross => P_cross P | TRFiveDomain.Stray_ => P_stray P | TRFiveDomain.Out_ => P_out P end. Proof. now destruct k. Qed.
Example d_domain : TRFiveDomain.gone = mkRules strictly (std origin_idle) (kstd cx) (passes origin_idle) lstd /\ forall t, TRFiveDomain.Exec t <-> exists G s, HFXBack.BRun G (TRDesyncPair.dw_0 TRFiveDomain.front_) t s. Proof. split; reflexivity. Qed.
Example l_domain t : TRFiveDomain.Exec t -> (Core (TRDesyncPair.facts_all TRFiveDomain.front_ TRFiveDomain.behind t) <-> ~ Desync (TRBreachPair.told_all TRFiveDomain.front_ TRFiveDomain.behind t)).
Proof. intros X. rewrite <- TRFiveDomain.holds_all. exact (TRFiveDomain.told_exact t X). Qed.
Example l_needed k : exists t, TRFiveDomain.Exec t /\ Desync (TRBreachPair.told_all TRFiveDomain.front_ TRFiveDomain.behind t) /\
  ~ TRFiveDomain.holds k (TRDesyncPair.facts_all TRFiveDomain.front_ TRFiveDomain.behind t) /\ forall j, j <> k -> TRFiveDomain.holds j (TRDesyncPair.facts_all TRFiveDomain.front_ TRFiveDomain.behind t). Proof. exact (TRFiveDomain.each_needed k). Qed.
