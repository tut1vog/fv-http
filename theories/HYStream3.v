(** Reconstruct the two-stream SD observation of XH3 from one execution.
    The projection below is for the fixed schedule 0,4 in and 4,0 out. *)
From Stdlib Require Import List.
From FvHttp Require Import Bytes Spec HFH3Fields HFH3Frames HFH3Examples
 HFH3Control HFH3ControlWire HFQpackSection HFQpackDecode HFXH3Free
 HXMade3 HFYLocal HYDirect3.
From FvHttp Require XStream XH3.
Import ListNotations.

Definition getblock := [x00;x00;xd1;xd7;x50;x01;x61;x51;x02;x2f;x2f].
Definition ansblock := [x00;x00;xd9;x54;x01;x32].
Definition transfer w r i txt f fs :=
  [Net (XSay w i txt (UFrame f) fs); Net (XArrive w i (length txt));
   Net (XRead r i txt (UFrame f))].
Definition deliver_at w i b fs :=
  match section_of i b with
  | Some s => [Net (XDec w (Deliver s fs None) 0)]
  | None => [] end.
Definition query_at i :=
  transfer AtClient AtServer i ([x01;x0b] ++ getblock) (FHeaders getblock) (Some query)
  ++ deliver_at AtServer i getblock query ++ [Net (XFin AtClient i);Pass i].
Definition response_at src i x y :=
  Choose (ForRequest src) 200 answer [[x];[y]] (ApplyTo i).
Definition emit_at n i src x y :=
  [Make i (response_at src i x y);
   Write n i ([x01;x06] ++ ansblock) (FHeaders ansblock) (Some answer);
   Write n i (dt x) (FData [x]) None; Write n i (dt y) (FData [y]) None;
   Net (XFin AtServer i); Net (XArrive AtServer i 14);
   Net (XRead AtClient i ([x01;x06] ++ ansblock) (UFrame (FHeaders ansblock)))]
  ++ deliver_at AtClient i ansblock answer ++
  [Net (XRead AtClient i (dt x) (UFrame (FData [x])));
   Net (XRead AtClient i (dt y) (UFrame (FData [y])))].
Definition pair j := query_at 0 ++ query_at 4 ++
  emit_at 0 4 4 x63 x64 ++ emit_at 1 0 j x61 x62.
Definition serve j : policy := fun _ _ i =>
  if Nat.eqb i 4 then response_at 4 i x63 x64 else response_at j i x61 x62.

Definition observe i (p : bytes * unit3) :=
  match snd p with
  | UFrame (FHeaders b) => match unpack i b with
    | Some fs => Headers fs | None => InvalidPlacement end
  | UFrame (FData b) => Data b
  | _ => InvalidPlacement end.
Definition lane f (w : side) t i := (i,map (observe i) (f w i (events t))).
Definition project t := XStream.XObs
  (map (lane said AtClient t) [0;4]) (map (lane heard AtServer t) [0;4])
  (map (lane said AtServer t) [4;0]) (map (lane heard AtClient t) [4;0]) [].

Lemma streams_run j : j = 0 \/ j = 4 -> run (serve j) fixed (pair j).
Proof.
  intros H. split; [destruct H as [->| ->]; transport_run|].
  intros a i d b E.
  change ([Arrived 0 13; Read 0 ([x01;x0b] ++ getblock); DecodedHead 0 query; Handed 0;
           Arrived 4 13; Read 4 ([x01;x0b] ++ getblock); DecodedHead 4 query; Handed 4;
           Decided 4 (response_at 4 4 x63 x64); Decided 0 (response_at j 0 x61 x62)]
          = a ++ Decided i d :: b) in E.
  do 8 (destruct a as [|? a]; [discriminate|injection E as _ E]).
  destruct a as [|? a]; [now injection E as <- <- _|injection E as _ E].
  destruct a as [|? a]; [now injection E as <- <- _|injection E as _ E].
  destruct a; discriminate.
Qed.
Lemma streams_play j : plays (events (pair j)).
Proof. check_plays (events (pair j)). Qed.
Theorem same_extraction :
  run (serve 0) fixed (pair 0) /\ run (serve 4) fixed (pair 4) /\
  project (pair 0) = project (pair 4) /\
  project (pair 0) = XH3.xh3 [(4,XH3.rs4);(0,XH3.rs0)] /\
  XStream.XSafe eq XH3.full (project (pair 0)) /\
  XStream.XSafe eq XH3.full (project (pair 4)) /\
  Source_of (erase (pair 0)) 0 0 (Some 0) /\
  Source_of (erase (pair 4)) 0 0 (Some 4).
Proof.
  split; [apply streams_run; auto|]. split; [apply streams_run; auto|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [exact XH3.h3_safe|]. split; [exact XH3.h3_safe|].
  split; [let t := constr:(erase (pair 0)) in
    exists 1; split; [exists (firstn 21 t), ([x01;x06] ++ ansblock),
      (UFrame (FHeaders ansblock)), (Some answer), (skipn 22 t); split; reflexivity|reflexivity]
    |let t := constr:(erase (pair 4)) in
    exists 1; split; [exists (firstn 21 t), ([x01;x06] ++ ansblock),
      (UFrame (FHeaders ansblock)), (Some answer), (skipn 22 t); split; reflexivity|reflexivity]].
Qed.
