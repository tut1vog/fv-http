(** * The three facts on one bit, for [NgxClose] and [HapClose] (IV632)

    Each program has one bit for a response and its connection.  The names
    of the fields say which use of it is kept; [as_read] is the source.
    What the bit is in each program is written there. *)
Record crules := CRules { c_head : bool; c_down : bool; c_use : bool }.
Definition as_read : crules := CRules true true true.
