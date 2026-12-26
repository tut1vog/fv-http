(** RFC 7541 Appendix C. Each sequence uses one compression context. *)
From Stdlib Require Import List NArith.
From FvHttp Require Import Bytes Spec HpackTables HFHpackWire HFHpackTable HFHpack.
Import ListNotations.

Fixpoint blocks c (xs : list bytes) : option (list (list field)) :=
  match xs with
  | [] => Some []
  | x :: tail =>
      match decode arbitrary c x with
      | None => None
      | Some (d,fs) => option_map (cons fs) (blocks d tail)
      end
  end.

Example forms :
  map (fun x => blocks initial [x]) [v_c21_bytes;v_c22_bytes;v_c23_bytes;v_c24_bytes] =
  map (fun fs => Some [fs]) [v_c21_fields;v_c22_fields;v_c23_fields;v_c24_fields].
Proof. vm_compute. reflexivity. Qed.

Example requests :
  blocks initial [v_c31_bytes;v_c32_bytes;v_c33_bytes] =
  Some [v_c31_fields;v_c32_fields;v_c33_fields].
Proof. vm_compute. reflexivity. Qed.

Example compressed_requests :
  blocks initial [v_c41_bytes;v_c42_bytes;v_c43_bytes] =
  Some [v_c41_fields;v_c42_fields;v_c43_fields].
Proof. vm_compute. reflexivity. Qed.

Definition small := Context (Table 256 []) 256 256.
Definition c51 :=
  [x48;x03;x33;x30;x32;x58;x07;x70;x72;x69;x76;x61;x74;x65;
   x61;x1d;x4d;x6f;x6e;x2c;x20;x32;x31;x20;x4f;x63;x74;x20;
   x32;x30;x31;x33;x20;x32;x30;x3a;x31;x33;x3a;x32;x31;x20;
   x47;x4d;x54;x6e;x17;x68;x74;x74;x70;x73;x3a;x2f;x2f;x77;
   x77;x77;x2e;x65;x78;x61;x6d;x70;x6c;x65;x2e;x63;x6f;x6d].
Definition c52 :=
  [x48;x03;x33;x30;x37;xc1;xc0;xbf].
Definition c53 :=
  [x88;xc1;x61;x1d;x4d;x6f;x6e;x2c;x20;x32;x31;x20;x4f;x63;
   x74;x20;x32;x30;x31;x33;x20;x32;x30;x3a;x31;x33;x3a;x32;
   x32;x20;x47;x4d;x54;xc0;x5a;x04;x67;x7a;x69;x70;x77;x38;
   x66;x6f;x6f;x3d;x41;x53;x44;x4a;x4b;x48;x51;x4b;x42;x5a;
   x58;x4f;x51;x57;x45;x4f;x50;x49;x55;x41;x58;x51;x57;x45;
   x4f;x49;x55;x3b;x20;x6d;x61;x78;x2d;x61;x67;x65;x3d;x33;
   x36;x30;x30;x3b;x20;x76;x65;x72;x73;x69;x6f;x6e;x3d;x31].
Definition c61 :=
  [x48;x82;x64;x02;x58;x85;xae;xc3;x77;x1a;x4b;x61;x96;xd0;
   x7a;xbe;x94;x10;x54;xd4;x44;xa8;x20;x05;x95;x04;x0b;x81;
   x66;xe0;x82;xa6;x2d;x1b;xff;x6e;x91;x9d;x29;xad;x17;x18;
   x63;xc7;x8f;x0b;x97;xc8;xe9;xae;x82;xae;x43;xd3].
Definition expected1 :=
 [([x3a;x73;x74;x61;x74;x75;x73],
   [x33;x30;x32]);
  ([x63;x61;x63;x68;x65;x2d;x63;x6f;x6e;x74;x72;x6f;x6c],
   [x70;x72;x69;x76;x61;x74;x65]);
  ([x64;x61;x74;x65],
   [x4d;x6f;x6e;x2c;x20;x32;x31;x20;x4f;x63;x74;x20;x32;x30;
   x31;x33;x20;x32;x30;x3a;x31;x33;x3a;x32;x31;x20;x47;x4d;
   x54]);
  ([x6c;x6f;x63;x61;x74;x69;x6f;x6e],
   [x68;x74;x74;x70;x73;x3a;x2f;x2f;x77;x77;x77;x2e;x65;x78;
   x61;x6d;x70;x6c;x65;x2e;x63;x6f;x6d])].
Definition c62 :=
  [x48;x83;x64;x0e;xff;xc1;xc0;xbf].
Definition expected2 :=
 [([x3a;x73;x74;x61;x74;x75;x73],
   [x33;x30;x37]);
  ([x63;x61;x63;x68;x65;x2d;x63;x6f;x6e;x74;x72;x6f;x6c],
   [x70;x72;x69;x76;x61;x74;x65]);
  ([x64;x61;x74;x65],
   [x4d;x6f;x6e;x2c;x20;x32;x31;x20;x4f;x63;x74;x20;x32;x30;
   x31;x33;x20;x32;x30;x3a;x31;x33;x3a;x32;x31;x20;x47;x4d;
   x54]);
  ([x6c;x6f;x63;x61;x74;x69;x6f;x6e],
   [x68;x74;x74;x70;x73;x3a;x2f;x2f;x77;x77;x77;x2e;x65;x78;
   x61;x6d;x70;x6c;x65;x2e;x63;x6f;x6d])].
Definition c63 :=
  [x88;xc1;x61;x96;xd0;x7a;xbe;x94;x10;x54;xd4;x44;xa8;x20;
   x05;x95;x04;x0b;x81;x66;xe0;x84;xa6;x2d;x1b;xff;xc0;x5a;
   x83;x9b;xd9;xab;x77;xad;x94;xe7;x82;x1d;xd7;xf2;xe6;xc7;
   xb3;x35;xdf;xdf;xcd;x5b;x39;x60;xd5;xaf;x27;x08;x7f;x36;
   x72;xc1;xab;x27;x0f;xb5;x29;x1f;x95;x87;x31;x60;x65;xc0;
   x03;xed;x4e;xe5;xb1;x06;x3d;x50;x07].
Definition expected3 :=
 [([x3a;x73;x74;x61;x74;x75;x73],
   [x32;x30;x30]);
  ([x63;x61;x63;x68;x65;x2d;x63;x6f;x6e;x74;x72;x6f;x6c],
   [x70;x72;x69;x76;x61;x74;x65]);
  ([x64;x61;x74;x65],
   [x4d;x6f;x6e;x2c;x20;x32;x31;x20;x4f;x63;x74;x20;x32;x30;
   x31;x33;x20;x32;x30;x3a;x31;x33;x3a;x32;x32;x20;x47;x4d;
   x54]);
  ([x6c;x6f;x63;x61;x74;x69;x6f;x6e],
   [x68;x74;x74;x70;x73;x3a;x2f;x2f;x77;x77;x77;x2e;x65;x78;
   x61;x6d;x70;x6c;x65;x2e;x63;x6f;x6d]);
  ([x63;x6f;x6e;x74;x65;x6e;x74;x2d;x65;x6e;x63;x6f;x64;x69;
   x6e;x67],
   [x67;x7a;x69;x70]);
  ([x73;x65;x74;x2d;x63;x6f;x6f;x6b;x69;x65],
   [x66;x6f;x6f;x3d;x41;x53;x44;x4a;x4b;x48;x51;x4b;x42;x5a;
   x58;x4f;x51;x57;x45;x4f;x50;x49;x55;x41;x58;x51;x57;x45;
   x4f;x49;x55;x3b;x20;x6d;x61;x78;x2d;x61;x67;x65;x3d;x33;
   x36;x30;x30;x3b;x20;x76;x65;x72;x73;x69;x6f;x6e;x3d;x31])].

Example responses :
  blocks small [c51;c52;c53] = Some [expected1;expected2;expected3].
Proof. vm_compute. reflexivity. Qed.
Example compressed_responses :
  blocks small [c61;c62;c63] = Some [expected1;expected2;expected3].
Proof. vm_compute. reflexivity. Qed.

Example invalid_blocks :
  map (receive arbitrary initial)
    [[x80];[xbe];[x82;x20];[x3f;xe2;x1f];[x40];[x01;x02;x41]] = repeat None 6.
Proof. vm_compute. reflexivity. Qed.
Example shrink_recover :
  let c := acknowledge (acknowledge initial 0) 4096 in
  receive arbitrary c [x82] = None /\
  receive arbitrary c [x21;x82] = None /\
  receive arbitrary c [x20;x3f;xe1;x1f] = Some (Done empty [0%N;4096%N] []).
Proof. vm_compute. repeat split. Qed.
Example never_occurrence :
  option_map (fun r => map snd (fields r)) (receive arbitrary initial v_c23_bytes)
    = Some [Never].
Proof. vm_compute. reflexivity. Qed.
