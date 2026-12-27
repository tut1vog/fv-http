(** A bounded, prior-knowledge HTTP/2 connection. The TCP driver supplies
    cumulative input. Replay gives the HPACK decoder a single table in
    connection order even when streams finish out of order. *)
From Stdlib Require Import List Bool Arith Lia ZArith Strings.String.
From FvHttp Require Abnf Grammar HFResource.
From FvHttp Require Import Bytes Spec H2Wire H2Frame H2State H2Flow H2Settings
  H2Send H2Msg H2Enc H2Resp Hpack.
Import ListNotations.
Local Abbreviation length := List.length.
Local Abbreviation B := list_byte_of_string.
Local Open Scope nat_scope.

Definition h2_limit n := n <=? H2Frame.no_max.
Definition h2_wire f := fr (f_type f) (f_flags f) (f_sid f) (f_payload f).
Definition h2_hello := emit_preface RServer [].
Definition h2_job := (bytes * bytes * bytes * bytes)%type.
Definition h2_data (b : bytes) := match b with [] => [] | _ => [b] end.
Definition h2_head sid fs (b : bytes) :=
  mkFrame FT_HEADERS (match b with [] => 5 | _ => 4 end) sid (hencode [] fs).
Definition h2_tail sid (b : bytes) :=
  match b with [] => [] | _ => [mkFrame FT_DATA FL_END_STREAM sid b] end.
Definition h2_block sid fs b := h2_head sid fs b :: h2_tail sid b.
Definition h2_write r fs :=
  let w := flat_map h2_wire fs in
  if send_run_ok (ss0 r) StOpen CNone fs then
    match frames h2_limit w with
    | WOk gs => if frames_eqb fs gs then Some w else None
    | _ => None
    end
  else None.
Definition h2_emit sid fs b :=
  if forallb short fs then h2_write RServer (h2_block sid fs b) else None.

Fixpoint numbered (sid : nat) (jobs : list h2_job) :=
  match jobs with [] => [] | j :: js => (sid,j) :: numbered (sid+2) js end.
Definition h2_fields (j : h2_job) :=
  let '(m,a,p,_) := j in emit_request m http_s a p [].
Definition h2_site a :=
  let v := HFResource.parse_auth a in
  Abnf.matchb Grammar.authority a && negb (bytes_eqb (HFResource.a_host v) []) &&
  match HFResource.a_user v with None => true | Some _ => false end.
Definition h2_origin q := bytes_eqb (q_scheme q) http_s &&
  match q_authority q with Some a => h2_site a | None => false end.
Definition h2_allowed (j : h2_job) :=
  let '(m,a,p,b) := j in
  emit_ok m http_s a p [] (h2_data b) && forallb short (h2_fields j) &&
  (path_ok_for m p && h2_site a &&
   (bytes_eqb m (B "POST") || ((bytes_eqb m get_m || bytes_eqb m head_method) && (length b =? 0)))).
Definition h2_jobs (jobs : list h2_job) :=
  let js := numbered 1 jobs in
  map (fun '(i,j) => h2_head i (h2_fields j) (snd j)) js ++
  flat_map (fun '(i,j) => h2_tail i (snd j)) (rev js).
Definition h2_open (jobs : list h2_job) :=
  if (1 <=? length jobs) && (length jobs <=? 32) &&
    (length (flat_map (@snd _ bytes) jobs) <=? 65535) && forallb h2_allowed jobs
  then option_map (fun w => emit_preface RClient [] ++ w) (h2_write RClient (h2_jobs jobs))
  else None.

(** Cut immediately before the last incomplete frame or continuation
    sequence. Bad sizes and continuation order terminate the connection. *)
Fixpoint h2_cut fuel cs (used safe : nat) (x : bytes) : option nat :=
  match fuel,x with
  | S n, a::b::c::t::f::i::j::k::l::rest =>
    let len := be24 a b c in
    if h2_limit len then
      match H2Wire.take len rest with
      | None => Some safe
      | Some (pl,y) =>
        let frm := mkFrame (bnat t) (bnat f) (be31 i j k l) pl in
        match cont_step cs frm with
        | None => None
        | Some next => let pos := used + (9+len) in
          h2_cut n next pos (match next with CNone => pos | _ => safe end) y
        end
      end
    else None
  | _,_ => Some safe
  end.
Definition h2_incoming r x :=
  match r with RClient => Some x | RServer =>
    match H2Wire.take (length preface) x with
    | None => if bytes_eqb (firstn (length x) preface) x then Some [] else None
    | Some (p,y) => if bytes_eqb p preface then Some y else None
    end end.
Definition h2_prefix r x :=
  match h2_incoming r x with
  | Some y => option_map (fun n => firstn n y) (h2_cut (S (length y)) CNone 0 0 y)
  | None => None end.
Definition h2_first fs :=
  match fs with [] => true | f::_ =>
    (f_type f =? FT_SETTINGS) && negb (has_flag (f_flags f) FL_ACK) end.
Definition h2_start r (jobs : list h2_job) :=
  match r with RServer => conn0
  | RClient => mkConn (map (fun j => (fst j,StHCLocal)) (numbered 1 jobs)) 0 (length jobs) false end.
Definition h2_supported f :=
  negb ((f_type f =? FT_PUSH_PROMISE) || (f_type f =? FT_RST_STREAM)) &&
  (f_sid f <=? 255).
Definition h2_scan r jobs x :=
  match h2_prefix r x with
  | None => None
  | Some y =>
    match frames h2_limit y with
    | WOk fs => if h2_first fs && forallb h2_supported fs then
      match scan H2Frame.no_max CNone fs with
      | (gs,[],None) =>
        match conn_run H2State.p_strict r 32 (h2_start r jobs) gs,
          flow_run fp_tight (flow0 fp_tight) gs with
        | (_,[],None),(_,[],None) => Some gs
        | _,_ => None end
      | _ => None end
      else None
    | _ => None end
  end.
Definition h2_ctrl_bytes (f : option frame) :=
  match f with None => [] | Some a => h2_wire a end.
Fixpoint h2_acks (s : settings) (fs : list frame) : option bytes :=
  match fs with [] => Some [] | f::rest =>
    let '(v,a) := if f_type f =? FT_SETTINGS then recv_settings s f
      else (SOk s, if f_type f =? FT_PING then ping_reaction f else None) in
    match v with
    | SOk s' =>
      if (Z.leb 16384 (s_window s') && Z.leb 4096 (s_table s')) then
        option_map (fun w => h2_ctrl_bytes a ++ w) (h2_acks s' rest)
      else None
    | _ => None end
  end.
Definition h2_control r x :=
  match h2_prefix r x with
  | Some y => match frames h2_limit y with
    | WOk fs => match scan H2Frame.no_max CNone fs with
      | (gs,[],None) => h2_acks s_default gs | _ => None end
    | _ => None end
  | None => None end.

Definition h2_blocks (us : list unit_) :=
  flat_map (fun u => match u with UBlock b => [b] | _ => [] end) us.
Definition h2_ends (us : list unit_) :=
  flat_map (fun u => match u with
    | UBlock b => if b_end_stream b then [b_sid b] else []
    | UData s _ true => [s] | _ => [] end) us.
Definition h2_decoded (us : list unit_) :=
  let bs := h2_blocks us in
  match run_st p_std (hstate0 p_std) (map b_raw bs) with
  | Some (hs,_) => Some (combine (map b_sid bs) hs)
  | None => None end.
Definition h2_message us (hs : list (nat * list field)) i :=
  let fields := map snd (filter (fun h => fst h =? i) hs) in
  match assemble i us,fields with
  | AOk m,[head] => match m_trailer m with
    | None => Some (head,m_data m,[]) | _ => None end
  | AOk m,[head;tr] => match m_trailer m with
    | Some _ => Some (head,m_data m,tr) | _ => None end
  | _,_ => None end.
Definition h2_req (_ : nat) h :=
  let '(fs,d,tr) := h in
  match H2Msg.accept mp_strictest fs d tr with
  | Some q => if path_ok_for (q_method q) (q_path q) && negb (is_connect fs)
              then Some q else None
  | None => None end.
Definition h2_rsp (jobs : list h2_job) i h :=
  let '(fs,d,tr) := h in
  match find (fun p => fst p =? i) (numbered 1 jobs) with
  | Some (_, (m,_,_,_)) =>
    match accept_resp mp_strictest m fs d tr with
    | Some r => match status_code (p_status r) with
      | Some n => if informational n then None else Some r
      | None => None end
    | None => None end
  | None => None end.
Fixpoint h2_map {A B' : Type} (f : A -> option B') (xs : list A) :=
  match xs with [] => Some [] | x::rest =>
    match f x,h2_map f rest with
    | Some y,Some ys => Some (y::ys) | _,_ => None end end.
Definition h2_parse {A} (acceptor : nat -> list field * list bytes * list field -> option A) us hs i :=
  match h2_message us hs i with
  | Some h => option_map (fun a => (i,a)) (acceptor i h)
  | None => None end.
Definition h2_receive {A} r jobs (acceptor : nat -> list field * list bytes * list field -> option A) x :=
  match h2_scan r jobs x with
  | Some fs => match h2_acks s_default fs,glue true fs with
    | Some ack,GOk us => match h2_decoded us with
      | Some hs => option_map (fun l => (ack,l)) (h2_map (h2_parse acceptor us hs) (h2_ends us))
      | None => None end
    | _,_ => None end
  | None => None end.
Definition h2_requests x := option_map snd (h2_receive RServer [] h2_req x).
Definition h2_responses jobs x := option_map snd (h2_receive RClient jobs (h2_rsp jobs) x).
Definition h2_result q :=
  if bytes_eqb (q_method q) (B "POST") then (n200,q_body q)
  else if bytes_eqb (q_method q) get_m then (n200,B "REF")
  else if bytes_eqb (q_method q) head_method then (n200,[])
  else (B "501",[]).
Definition h2_reply (j : nat * h2req) :=
  let '(i,q) := j in let '(st,b) := h2_result q in
  if h2_origin q then
  let fs := [st_ st] in
  match accept_resp mp_strictest (q_method q) fs (h2_data b) [] with
  | Some _ => h2_emit i fs b | None => None end else None.
Definition h2_serve x :=
  match h2_receive RServer [] h2_req x with
  | Some (ack,qs) =>
    if length (flat_map (fun p => snd (h2_result (snd p))) qs) <=? 65535 then
      option_map (fun ws => (ack,List.concat ws)) (h2_map h2_reply qs)
    else None
  | None => None end.
Definition h2_report (p : nat * h2resp) :=
  option_map (fun n => (fst p,n,p_body (snd p))) (status_code (p_status (snd p))).
Definition h2_read jobs x :=
  match h2_receive RClient jobs (h2_rsp jobs) x with
  | Some (ack,rs) => option_map (fun out => (ack,out)) (h2_map h2_report rs)
  | None => None end.
