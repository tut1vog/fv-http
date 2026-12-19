(** Stand-in for CompCert 3.18's x86_64/Archi.v: only [ptr64], the one
    definition lib/Integers.v uses (for [Ptrofs]), with the value and the
    opacity of the x86_64 file.  The rest of that file needs Flocq and
    declares [Parameter win64]; [Int64] and [Byte], which the nginx models
    in implementations/nginx/model/ use, do not depend on this file at all. *)
Definition ptr64 := true.
Global Opaque ptr64.
