(** * The executable layer: [spec p], a deterministic parser for one
    request under a fixed profile [p].  Extracted to OCaml for testing. *)

From Stdlib Require Import List Bool Arith Lia.
From FvHttp Require Import Bytes Abnf Grammar Spec.
Import ListNotations.

Inductive res (A : Type) :=
| Ok (a : A) (rest : bytes)
| Err (status : nat)
| More
| OutOfFuel.
Arguments Ok {A}. Arguments Err {A}. Arguments More {A}. Arguments OutOfFuel {A}.

Definition res_map {A B} (f : A -> B) (r : res A) : res B :=
  match r with
  | Ok a x => Ok (f a) x
  | Err s => Err s
  | More => More
  | OutOfFuel => OutOfFuel
  end.

(** A field name followed by whitespace before the colon (RFC 9112 §5.1). *)
Definition ws_name_ok (n : bytes) : bool :=
  let n0 := rtrim n in
  let w := skipn (length n0) n in
  matchb field_name n0 && negb (is_nil w) && forallb is_sp_htab w && bytes_eqb (n0 ++ w) n.

Fixpoint fields_loop (p : Profile) (pos : Pos) (fuel : nat) (cur : option (bytes * bytes))
         (first : bool) (x : bytes) : res (list field) :=
  match fuel with
  | 0 => OutOfFuel
  | S fuel' =>
      match pline p pos x with
      | LMore => if name_dead x then Err 400 else More
      | LBad => Err 400
      | LOk [] x1 =>
          match flush p pos cur with Some o => Ok o x1 | None => Err 400 end
      | LOk (b :: c) x1 =>
          if is_sp_htab b then
            match cur with
            | None =>
                if first && consume_ws_lines p then fields_loop p pos fuel' None true x1
                else Err 400
            | Some (n, r) =>
                if unfold_obs_fold p pos
                then fields_loop p pos fuel' (Some (n, rtrim r ++ [SP] ++ ltrim (b :: c))) false x1
                else Err 400
            end
          else
            match split_first COLON (b :: c) with
            | Some (n, r) =>
                if matchb field_name n then
                  match flush p pos cur with
                  | Some o =>
                      res_map (fun fs => o ++ fs) (fields_loop p pos fuel' (Some (n, r)) false x1)
                  | None => Err 400
                  end
                else if ws_colon_at p pos && ws_name_ok n then
                  match flush p pos cur with
                  | Some o =>
                      res_map (fun fs => o ++ fs) (fields_loop p pos fuel' (Some (rtrim n, r)) false x1)
                  | None => Err 400
                  end
                else Err 400
            | None => Err 400
            end
      end
  end.

Definition not_lws (b : byte) : bool := negb (is_lenient_ws b).

Definition reqline_exec (p : Profile) (c : bytes) : option reqline :=
  let (w0, r0) := span is_lenient_ws c in
  let (m, r1) := span not_lws r0 in
  let (w1, r2) := span is_lenient_ws r1 in
  let (t, r3) := span not_lws r2 in
  let (w2, r4) := span is_lenient_ws r3 in
  let (v, r5) := span not_lws r4 in
  let (w3, r6) := span is_lenient_ws r5 in
  if is_nil r6 && matchb method_r m && matchb request_target t && matchb HTTP_version v
     && matchb (RPlus lenient_ws) w1 && matchb (RPlus lenient_ws) w2
     && (lenient_request_line p
         || (is_nil w0 && bytes_eqb w1 [SP] && bytes_eqb w2 [SP] && is_nil w3))
  then Some (m, t, version_of v) else None.

Fixpoint head_loop (p : Profile) (fuel : nat) (x : bytes) : res (reqline * list field) :=
  match fuel with
  | 0 => OutOfFuel
  | S fuel' =>
      match pline p PStart x with
      | LMore => if start_dead x then Err 400 else More
      | LBad => Err 400
      | LOk [] x1 => if skip_leading_empty p then head_loop p fuel' x1 else Err 400
      | LOk c x1 =>
          match reqline_exec p c with
          | Some rl => res_map (fun fs => (rl, fs)) (fields_loop p PFields fuel' None true x1)
          | None => Err 400
          end
      end
  end.

Fixpoint chunk_loop (p : Profile) (fuel : nat) (x : bytes) : res (bytes * list field) :=
  match fuel with
  | 0 => OutOfFuel
  | S fuel' =>
      match line false (bare_cr_chunk p) x with
      | LMore => if chunk_line_dead x then Err 400 else More
      | LBad => Err 400
      | LOk c x1 =>
          let (hs, ext) := span is_hexdig c in
          if negb (matchb chunk_size hs && matchb chunk_ext ext) then Err 400
          else if hex_value hs =? 0 then
            if matchb zeros hs
            then res_map (fun tr => ([], tr)) (fields_loop p PTrailer fuel' None false x1)
            else Err 400
          else
            let n := hex_value hs in
            if length x1 <? n + 2 then
              if (n <? length x1) && negb (byte_eqb (nth n x1 x00) CR) then Err 400 else More
            else match skipn n x1 with
                 | b1 :: b2 :: x2 =>
                     if byte_eqb b1 CR && byte_eqb b2 LF
                     then res_map (fun '(d, tr) => (firstn n x1 ++ d, tr)) (chunk_loop p fuel' x2)
                     else Err 400
                 | _ => More
                 end
      end
  end.

Fixpoint bytes_list_eqb (l1 l2 : list bytes) : bool :=
  match l1, l2 with
  | [], [] => true
  | u :: l1', v :: l2' => bytes_eqb u v && bytes_list_eqb l1' l2'
  | _, _ => false
  end.

Definition body_exec (p : Profile) (fuel minor : nat) (fs : list field) (x : bytes)
  : res (bytes * list field * bool) :=
  let te := field_values s_transfer_encoding fs in
  let cl := field_values s_content_length fs in
  match te with
  | _ :: _ =>
      let els := list_elems te in
      if is_nil_list els then Err 400
      else if negb (forallb (matchb transfer_coding) els) then Err 400
      else if negb (bytes_eqb (last (map coding_name els) []) s_chunked) then Err 400
      else if negb (is_nil_list cl) && negb (te_with_cl p) then Err 400
      else if (minor =? 0) && negb (te_in_http10 p) then Err 400
      else if negb (bytes_list_eqb (map coding_name els) [s_chunked]) && negb (other_codings p)
      then Err 501
      else if has_semi (last els []) && negb (chunked_params p) then Err 400
      else if existsb comp_param els && negb (comp_params p) then Err 400
      else res_map (fun '(b, tr) => (b, tr, negb (is_nil_list cl) || (minor =? 0)))
                   (chunk_loop p fuel x)
  | [] =>
      match cl with
      | [] => Ok ([], [], false) x
      | _ :: _ =>
          let els := cl_elems cl in
          if is_nil_list els then Err 400
          else if negb (forallb (matchb content_length) els) then Err 400
          else
            let n := decimal_value (hd [] els) in
            if negb (forallb (fun e => decimal_value e =? n) els) then Err 400
            else if (1 <? length (cl_pieces cl)) && negb (cl_duplicates p) then Err 400
            else if length x <? n then More
            else Ok (firstn n x, [], false) (skipn n x)
      end
  end.

(** [body_exec]'s checks on the header section, reading nothing. *)
Definition framing_exec (p : Profile) (minor : nat) (fs : list field) (x : bytes)
  : res (bytes * list field * bool) :=
  let te := field_values s_transfer_encoding fs in
  let cl := field_values s_content_length fs in
  match te with
  | _ :: _ =>
      let els := list_elems te in
      if is_nil_list els then Err 400
      else if negb (forallb (matchb transfer_coding) els) then Err 400
      else if negb (bytes_eqb (last (map coding_name els) []) s_chunked) then Err 400
      else if negb (is_nil_list cl) && negb (te_with_cl p) then Err 400
      else if (minor =? 0) && negb (te_in_http10 p) then Err 400
      else if negb (bytes_list_eqb (map coding_name els) [s_chunked]) && negb (other_codings p)
      then Err 501
      else if has_semi (last els []) && negb (chunked_params p) then Err 400
      else if existsb comp_param els && negb (comp_params p) then Err 400
      else Ok ([], [], negb (is_nil_list cl) || (minor =? 0)) x
  | [] =>
      match cl with
      | [] => Ok ([], [], false) x
      | _ :: _ =>
          let els := cl_elems cl in
          if is_nil_list els then Err 400
          else if negb (forallb (matchb content_length) els) then Err 400
          else
            let n := decimal_value (hd [] els) in
            if negb (forallb (fun e => decimal_value e =? n) els) then Err 400
            else if (1 <? length (cl_pieces cl)) && negb (cl_duplicates p) then Err 400
            else Ok ([], [], false) x
      end
  end.

Definition req_body_exec (p : Profile) (fuel : nat) (m : bytes) (minor : nat) (fs : list field)
  (x : bytes) : res (bytes * list field * bool) :=
  if bytes_eqb m s_CONNECT then framing_exec p minor fs x else body_exec p fuel minor fs x.

Definition exec_core (p : Profile) (fuel : nat) (x : bytes) : res (request * bool) :=
  match head_loop p fuel x with
  | Ok ((m, t, (maj, minor)), fs) x1 =>
      if negb (maj =? 1) then Err 505
      else if negb (target_ok p m t) then Err 400
      else if negb (host_ok minor fs) then Err 400
      else if negb (conn_noctl fs) then Err 400
      else res_map (fun '(body, tr, forced) =>
                      (mkRequest m t (maj, minor) fs body tr, forced || negb (persistent minor fs)))
                   (req_body_exec p fuel m minor fs x1)
  | Err s => Err s
  | More => More
  | OutOfFuel => OutOfFuel
  end.

(** ** Checks before the header section ends (validation V6)

    [fields_pre] follows [fields_loop] over the complete field lines at
    the front of the input and returns the fields flushed so far (the
    pending one is not); [head_pre] adds the request-line.  [early] rejects
    as soon as these already decide the outcome: a major version other
    than 1 (505), or a bad request-target, Host or Connection (400). *)
Fixpoint fields_pre (p : Profile) (pos : Pos) (fuel : nat) (cur : option (bytes * bytes))
         (first : bool) (x : bytes) : list field :=
  match fuel with
  | 0 => []
  | S fuel' =>
      match pline p pos x with
      | LOk (b :: c) x1 =>
          if is_sp_htab b then
            match cur with
            | None =>
                if first && consume_ws_lines p then fields_pre p pos fuel' None true x1 else []
            | Some (n, r) =>
                if unfold_obs_fold p pos
                then fields_pre p pos fuel' (Some (n, rtrim r ++ [SP] ++ ltrim (b :: c))) false x1
                else []
            end
          else
            match split_first COLON (b :: c) with
            | Some (n, r) =>
                if matchb field_name n then
                  match flush p pos cur with
                  | Some o => o ++ fields_pre p pos fuel' (Some (n, r)) false x1
                  | None => []
                  end
                else if ws_colon_at p pos && ws_name_ok n then
                  match flush p pos cur with
                  | Some o => o ++ fields_pre p pos fuel' (Some (rtrim n, r)) false x1
                  | None => []
                  end
                else []
            | None => []
            end
      | _ => []
      end
  end.

Fixpoint head_pre (p : Profile) (fuel : nat) (x : bytes) : option (reqline * list field) :=
  match fuel with
  | 0 => None
  | S fuel' =>
      match pline p PStart x with
      | LOk [] x1 => if skip_leading_empty p then head_pre p fuel' x1 else None
      | LOk c x1 =>
          match reqline_exec p c with
          | Some rl => Some (rl, fields_pre p PFields fuel' None true x1)
          | None => None
          end
      | _ => None
      end
  end.

Definition early (p : Profile) (fuel : nat) (x : bytes) : option nat :=
  match head_pre p fuel x with
  | Some ((m, t, (maj, minor)), fs) =>
      if negb (maj =? 1) then Some 505
      else if negb (target_ok p m t) || host_bad fs || negb (conn_noctl fs) then Some 400
      else None
  | None => None
  end.

Definition exec_fuel (p : Profile) (fuel : nat) (x : bytes) : res (request * bool) :=
  match early p fuel x with
  | Some s => Err s
  | None => exec_core p fuel x
  end.

Definition spec (p : Profile) (x : bytes) : outcome :=
  match exec_fuel p (S (length x)) x with
  | Ok (r, close) rest => OAccept r rest close
  | Err s => OReject s
  | More => ONeedMore
  | OutOfFuel => ONeedMore
  end.
