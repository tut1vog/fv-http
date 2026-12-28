(** * SD-II-VI, F314 (file UFinalK): what each kind of final conflict gives

    [UFinalI.FConf] is the disjunction of four kinds; they need not
    exclude each other.  What each one gives, stated without HCC-X where
    an independent statement exists:

    - attribution ([FConfA]): [DupRelay] is a real double delivery of one
      upstream response, the two-hop [Orphan] a request no client asked
      for, on a faithful observation ([attr_dup], [attr_orphan],
      [UErr2]); [DMis] is exactly SD-TR's misdelivery in its domain
      ([attr_mis], [TRBegun.mis_exactly]).  [Assoc] has no independent
      reading yet: an open part of the attribution kind;
    - transformation ([FConfT]): [ConvQ] is a real forwarding whose written
      request is not a conversion of the read one ([trans_convq],
      [UErr2.convq_err]); a length conflict is a relayed Content-Length
      that is not the length of what the proxy wrote, in its context
      ([UConvR3.cl_judge]); [ConvR] under V-C13 has no independent reading:
      it is judged by the conversion rules [UConvR4.fwd1r3] themselves, an
      open part of the transformation kind (the user's table: "消息转换 仍需
      明确覆盖范围");
    - one hop ([FConfH]): a one-hop conflict of v0.2 on one hop, read per
      clause by [UErr] and [UErr3];
    - boundary ([FConfB]): [UFinalB.wrong_end_viol],
      [UFinalB.unstarted_viol], [UFinalB.misread_conf]: SD-TR's
      [BoundaryOK] (through [TRBoundHcc]). *)
From FvHttp Require Import XOne XTwo.
From FvHttp Require UErr2 UFinalI UObsD UObsC UV02T TRSettle TRBegun.

Set Default Goal Selector "!".

Local Notation cut f := (UObsD.od_cut (UObsC.oc_obs (UFinalI.of_c f))).

Theorem attr_dup f p : UErr2.FaithfulP UV02T.J21q (cut f) p -> DupRelay UV02T.J21q (cut f) -> UErr2.EDupRelay p.
Proof. exact (UErr2.duprelay_err UV02T.J21q (cut f) p). Qed.
Theorem attr_orphan f p : UErr2.FaithfulP UV02T.J21q (cut f) p -> Orphan UV02T.J21q (cut f) -> UErr2.EUnasked p.
Proof. exact (UErr2.orphan2_err UV02T.J21q (cut f) p). Qed.
Theorem attr_mis jobs e : TRSettle.Dom jobs e -> (UObsD.DMis (TRBegun.new_view e) <-> ~ TRSettle.ok e).
Proof. intros D. symmetry. exact (TRBegun.mis_exactly jobs e D). Qed.
Theorem trans_convq f p gB : UErr2.Physical p -> UErr2.FaithfulP UV02T.J21q (cut f) p -> UErr.Faithful (rqs (ob UV02T.J21q (cut f))) gB ->
  ConvQ UV02T.J21q (cut f) -> UErr2.EBadConv UV02T.J21q (cut f) p gB.
Proof. exact (UErr2.convq_err UV02T.J21q (cut f) p gB). Qed.
