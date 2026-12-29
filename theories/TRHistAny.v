(** * SD-2.0-X-A, continued: past mechanisms whose messages break the rules

    [TRHistOut] shows that HF-X has no execution for a mechanism that
    begins with a request against RFC 9112.  With [HXWrite.wrule] such a
    request can be written.  So nine mechanisms that had only their
    skeleton in [TRHistMech] are stated here with their octets.

    A way to read ([way]) says of a text what is behind the message at its
    beginning.  It is the reader's own: nothing is asked of it that the
    RFC asks.
    - [By_length], [By_pieces], [By_head], [To_blank], [As_sent]: by the
      length, by chunks (with any reading of a chunk line and of the
      trailer section), the header section alone, up to the first empty
      line, all that the writer has framed otherwise;
    - [Two_ends t y A B]: [y] is one request to its writer, by [A]; the
      server took one from the same place, by [B], and stopped elsewhere;
    - [M_cl_te] (PH-01), [M_te_cl] (PH-02), [M_te_te] (PH-04), [M_header]
      (PH-07), [M_two_in_one] (PH-09, PH-23), [M_length_short] (PH-19),
      [M_pieces_unmeant] (PH-20), [M_length_long] (PH-22),
      [M_early] (PH-06).
    None of these names [TRCommon.Core].

    - [two_ends], [two_in_one]: in every execution, with any rules on both
      sides, each of them breaks the core. *)
From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Facts Spec HFOctets HFServerRead HFSeq HFServerConn HFClientConn HFConn HFXRun HFXInst HFXOctets QARead QARecv TRBook TRCommon TRHop HXWrite HXWriteEx TRHistMech.
Import ListNotations.
Set Default Goal Selector "!".
Local Abbreviation len := List.length.

(** ** Where a message ends, to one who reads it *)
Definition way := bytes -> bytes -> Prop.
Definition crlf_ : bytes := [CR; LF].
(** [ln x n r]: [x] begins with the line of a chunk of [n] octets. *)
Definition liner := bytes -> nat -> bytes -> Prop.
Inductive Pieces (ln : liner) (tr : way) : way :=
| Pc_last x r r' : ln x 0 r -> tr r r' -> Pieces ln tr x r'
| Pc_more x n d r r' : ln x n (d ++ crlf_ ++ r) -> 0 < n -> len d = n -> Pieces ln tr r r' -> Pieces ln tr x r'.
Definition By_length : way := fun x r => exists p rl fs v b, Head p x rl fs (b ++ r) /\ In v (field_values s_content_length fs) /\ len b = decimal_value v.
Definition By_pieces (ln : liner) (tr : way) : way := fun x r => exists p rl fs y, Head p x rl fs y /\ field_values s_transfer_encoding fs <> [] /\ Pieces ln tr y r.
Definition By_head : way := fun x r => exists p rl fs, Head p x rl fs r.
Fixpoint blank (x : bytes) : option bytes :=
  match x with [] => None | _ :: y => if bytes_eqb (firstn 4 x) (crlf_ ++ crlf_) then Some (skipn 4 x) else blank y end.
Definition To_blank : way := fun x r => blank x = Some r.
Definition As_sent : way := fun x r => r = [].

(** ** The mechanisms *)
(** What the client has written from the beginning of [y] on. *)
Definition from_ (t : list xev) (y : qinst) : bytes := skipn (qi_at y) (outs ToServer t).
Definition Two_ends (t : list xev) (y : qinst) (A B : way) : Prop :=
  A (qi_text y) [] /\ exists z r, Taken_to t y z /\ B (firstn (z - qi_at y) (from_ t y) ++ r) r /\ qi_text y <> [] /\ qi_at y < z /\ z <> past y.
Definition M_cl_te (t : list xev) : Prop := exists y ln tr, lengths (qi_req y) <> [] /\ coded (qi_req y) <> [] /\ Two_ends t y By_length (By_pieces ln tr).
Definition M_te_cl (t : list xev) : Prop := exists y ln tr B, coded (qi_req y) <> [] /\ (B = By_length \/ B = By_head) /\ Two_ends t y (By_pieces ln tr) B.
Definition M_te_te (t : list xev) : Prop := exists y ln tr ln' tr', coded (qi_req y) <> [] /\ Two_ends t y (By_pieces ln tr) (By_pieces ln' tr').
Definition M_header (t : list xev) : Prop := exists y, Two_ends t y To_blank By_head.
Definition M_length_short (t : list xev) : Prop := exists y, lengths (qi_req y) <> [] /\ Two_ends t y As_sent By_length /\ exists z, Taken_to t y z /\ z < past y.
Definition M_pieces_unmeant (t : list xev) : Prop := exists y ln tr, coded (qi_req y) <> [] /\ Two_ends t y As_sent (By_pieces ln tr).
(** The server goes on into the request behind it. *)
Definition M_length_long (t : list xev) : Prop := exists y y' z, lengths (qi_req y) <> [] /\ Two_ends t y As_sent By_length /\ Taken_to t y z /\ In y' (begun t) /\ qi_at y' = past y /\ past y < z.
(** PH-06: the client has a request without content, which says a length;
    the server answers before the content, and only then the next request
    is begun, which it takes for that content. *)
Definition M_early (t : list xev) : Prop := exists y y' z t1 t2 g cl, req_body (qi_req y) = [] /\ lengths (qi_req y) <> [] /\ Two_ends t y As_sent By_length /\ Taken_to t y z /\
  t = t1 ++ t2 /\ In y (begun t1) /\ In (XsEarly g cl) t1 /\ In y' (begun t2) /\ qi_at y' = past y /\ past y < z.
(** One request to the client is two whole ones to the server. *)
Definition M_two_in_one (t : list xev) : Prop := exists y u1 u2 q1 q2 i j m m' due due' c1 c2, In y (begun t) /\ qi_text y = u1 ++ u2 /\ ReqOctets strict u1 q1 c1 /\ ReqOctets strict u2 q2 c2 /\
  In (XsTake i (Took q1) (qi_at y) (qi_at y + len u1) m due) t /\ In (XsTake j (Took q2) (qi_at y + len u1) (past y) m' due') t.

(** ** Each breaks the core, whatever the rules are *)
Section Any.
Variables (w : wrule) (h : krule) (r : rule) (c : ccfg) (d : scfg).
Local Abbreviation run := (WRun w h r c d).
Theorem two_ends t b y A B : run t b -> Two_ends t y A B -> ~ Core (Wire t).
Proof. intros R (_ & z & x & (Iy & i & q & m & due & Ie) & _ & Nt & L & Nz). exact (take_apart _ _ _ _ _ _ _ _ _ _ _ _ _ R Iy Ie L Nt Nz). Qed.
Theorem cl_te t b : run t b -> M_cl_te t -> ~ Core (Wire t).
Proof. intros R (y & ln & tr & _ & _ & H). exact (two_ends _ _ _ _ _ R H). Qed.
Theorem te_cl t b : run t b -> M_te_cl t -> ~ Core (Wire t).
Proof. intros R (y & ln & tr & B & _ & _ & H). exact (two_ends _ _ _ _ _ R H). Qed.
Theorem te_te t b : run t b -> M_te_te t -> ~ Core (Wire t).
Proof. intros R (y & ln & tr & ln' & tr' & _ & H). exact (two_ends _ _ _ _ _ R H). Qed.
Theorem header t b : run t b -> M_header t -> ~ Core (Wire t).
Proof. intros R (y & H). exact (two_ends _ _ _ _ _ R H). Qed.
Theorem length_short t b : run t b -> M_length_short t -> ~ Core (Wire t).
Proof. intros R (y & _ & H & _). exact (two_ends _ _ _ _ _ R H). Qed.
Theorem pieces_unmeant t b : run t b -> M_pieces_unmeant t -> ~ Core (Wire t).
Proof. intros R (y & ln & tr & _ & H). exact (two_ends _ _ _ _ _ R H). Qed.
Theorem length_long t b : run t b -> M_length_long t -> ~ Core (Wire t).
Proof. intros R (y & y' & z & _ & H & _). exact (two_ends _ _ _ _ _ R H). Qed.
Theorem early t b : run t b -> M_early t -> ~ Core (Wire t).
Proof. intros R (y & y' & z & t1 & t2 & g & cl & _ & _ & H & _). exact (two_ends _ _ _ _ _ R H). Qed.
Lemma octets_some p u q cl : ReqOctets p u q cl -> 0 < len u.
Proof. intros (N & _). destruct u; [now destruct N|cbn; lia]. Qed.
Theorem two_in_one t b : run t b -> M_two_in_one t -> ~ Core (Wire t).
Proof.
  intros R (y & u1 & u2 & q1 & q2 & i & j & m & m' & due & due' & c1 & c2 & Iy & E & U1 & U2 & T & _). pose proof (octets_some _ _ _ _ U1) as L1. pose proof (octets_some _ _ _ _ U2) as L2.
  refine (take_apart _ _ _ _ _ _ _ _ _ _ _ _ _ R Iy T _ _ _); [lia|rewrite E; destruct u1; [cbn in L1; lia|discriminate]|rewrite E, length_app; lia].
Qed.
End Any.
