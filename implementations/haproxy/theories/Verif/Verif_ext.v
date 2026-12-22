(** [h1_parse_chunk_ext] refines the model [HapChunk.xscan]. *)
Require Import VST.floyd.proofauto.
Require Import FvHap.Clight.hap_chunk_nogoto.
Require Import FvHap.Verif.Specs.
Require Import FvHap.Verif.Classes.
Require Import FvHap.Verif.Lib.
Require Import FvHap.Verif.ExtLemmas.
Require Import FvHap.Verif.Tac.
Require HapFV.HapOct HapFV.HapChunk FvHap.Model.ExtFlow.
Import HapFV.HapChunk FvHap.Model.ExtFlow.
Definition Gprog : funspecs := ltac:(with_library prog [h1_parse_chunk_ext_spec]).


Definition top_ok (R0 : xsres) (l : list byte) (j bws quote : Z) : Prop :=
  if quote =? 0 then R0 = xscan (XTop (bws =? 1)) (W l j)
  else R0 = XErr /\ HapFV.HapChunk.xq_ok (tob (Znth j l)) = false.

Lemma body_ext : semax_body Vprog Gprog f_h1_parse_chunk_ext h1_parse_chunk_ext_spec.
Proof.
  start_function.
  change (tobs (sublist i (Zlength l) l)) with (W l i).
  forward. forward. forward.
  forward_loop (EX j : Z, EX bws : Z, EX quote : Z,
     PROP (i <= j < Zlength l; bws = 0 \/ bws = 1; quote = 0 \/ quote = 1; top_ok (xscan (XTop false) (W l i)) l j bws quote)
     LOCAL (temp _quote (Vint (Int.repr quote)); temp _equal (Vint (Int.repr 0)); temp _bws (Vint (Int.repr bws));
            temp _end (offset_val (Zlength l) p); temp _ridx (Vlong (Int64.repr (j - Zlength l))); gvars gv)
     SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
  { Exists i 0 0. entailer!. }
  Intros j bws quote.
  forward. load_end.
  forward_if.
  { (* CR *)
    assert (Hc : tob (Znth j l) = HapFV.HapOct.oCR) by (apply tob_is; [exact H5|]; simpl; lia).
    forward_if (PROP () LOCAL (temp _t'1 (Vint (Int.repr bws)); temp _quote (Vint (Int.repr quote));
                 temp _ridx (Vlong (Int64.repr (j - Zlength l)))) SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
    { forward. entailer!. flag01. reflexivity. }
    { forward. entailer!. flag01. reflexivity. }
    forward_if (PROP () LOCAL (temp _t'2 (Vint (Int.repr (if andb (bws =? 0) (quote =? 0) then 0 else 1)));
                 temp _ridx (Vlong (Int64.repr (j - Zlength l))))
                SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
    { forward. entailer!. flag01. reflexivity. }
    { forward. entailer!. flag01. zo; reflexivity. }
    forward_if.
    { (* bws || equal || quote *)
      fwd_neg. Exists (Zlength l - j). entailer!.
      change (tobs (sublist i (Zlength l) l)) with (W l i).
      split; [|simpl; f_equal; rewrite Int64.neg_repr; f_equal; lia].
      unfold top_ok in H4. rewrite (W_cons l j) in H4 by lia. rewrite Hc in H4.
      zo; simpl in *; try discriminate; first [rewrite H4 | destruct H4 as [-> _]]; simpl; lia. }
    { forward. Exists (j - Zlength l). entailer!.
      change (tobs (sublist i (Zlength l) l)) with (W l i).
      unfold top_ok in H4. rewrite (W_cons l j) in H4 by lia. rewrite Hc in H4.
      zo; simpl in *; try discriminate.
      rewrite H4. simpl. rewrite Zlength_W by lia. lia. }
  }
  load_end.
  forward_if.
  { (* ';' *)
    assert (Hs : tob (Znth j l) = Corelib.Init.Byte.x3b) by (apply tob_is; [assumption|]; simpl; lia).
    assert (quote = 0) by (unfold top_ok in H4; zo; simpl in H4; try reflexivity; rewrite Hs in H4; destruct H4; discriminate).
    subst quote.
    assert (HR : xscan (XTop false) (W l i) = xscan XSemi (W l (j + 1))).
    { unfold top_ok in H4. rewrite (W_cons l j) in H4 by lia. rewrite Hs in H4.
      zo; simpl in H4; try (destruct H4; discriminate); exact H4. }
    clear H4.
    forward. forward. incr_ridx.
    forward.
    forward_loop (EX k : Z, EX bw : Z,
      PROP (j + 1 <= k < Zlength l; xscan (XTop false) (W l i) = xscan XSemi (W l k))
      LOCAL (temp _bws (Vint (Int.repr bw)); temp _ridx (Vlong (Int64.repr (k - Zlength l)));
             temp _token (Vint (Int.repr 0)); temp _backslash (Vint (Int.repr 0));
             temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0));
             temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
    break: (EX k : Z, EX bw : Z,
      PROP (j + 1 <= k < Zlength l; xscan (XTop false) (W l i) = xscan XSemi (W l k); spht (Znth k l) = false)
      LOCAL (temp _ridx (Vlong (Int64.repr (k - Zlength l)));
             temp _token (Vint (Int.repr 0)); temp _backslash (Vint (Int.repr 0));
             temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0));
             temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
    { Exists (j + 1) 0. entailer!. }
    { Intros k bw. load_end. load_cls (Znth k l). forward_if.
    {flags. forward.
    assert (HR1 : xscan (XTop false) (W l i) = xscan XSemi (W l (k + 1))).
    { step_R escan_semi_sp. }
    incr_ridx. try forward. Exists (k + 1) 1. entailer!. }
    { forward. flags. Exists k bw. entailer!. }
  }
  clear HR. Intros k bw.
  (* token *)
  forward.
  forward_loop (EX k1 : Z, EX tk : Z,
      PROP (k <= k1 < Zlength l; tk = 0 \/ tk = 1;
            if tk =? 0 then k1 = k /\ spht (Znth k1 l) = false /\ xscan (XTop false) (W l i) = xscan XSemi (W l k1)
            else xscan (XTop false) (W l i) = xscan XName (W l k1))
      LOCAL (temp _token (Vint (Int.repr tk)); temp _ridx (Vlong (Int64.repr (k1 - Zlength l)));
             temp _backslash (Vint (Int.repr 0)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
    break: (EX k1 : Z, EX tk : Z,
      PROP (k <= k1 < Zlength l; tk = 0 \/ tk = 1; tok (Znth k1 l) = false;
            if tk =? 0 then k1 = k /\ spht (Znth k1 l) = false /\ xscan (XTop false) (W l i) = xscan XSemi (W l k1)
            else xscan (XTop false) (W l i) = xscan XName (W l k1))
      LOCAL (temp _token (Vint (Int.repr tk)); temp _ridx (Vlong (Int64.repr (k1 - Zlength l)));
             temp _backslash (Vint (Int.repr 0)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
  { Exists k 0. entailer!. simpl. auto. }
  { Intros k1 tk. load_end. load_cls (Znth k1 l). forward_if.
    {flags. forward.
    assert (HR1 : xscan (XTop false) (W l i) = xscan XName (W l (k1 + 1))).
    { zo' tk; subst; [step_R escan_semi_tok | step_R escan_name_tok]. }
    incr_ridx. try forward. Exists (k1 + 1) 1. entailer!. }
    { forward. flags. Exists k1 tk. entailer!. } }
  Intros k1 tk.
  forward_if.
  { (* empty name *)
    fwd_neg. Exists (Zlength l - k1). entailer!.
    change (tobs (sublist i (Zlength l) l)) with (W l i).
    split; [|simpl; f_equal; rewrite Int64.neg_repr; f_equal; lia].
    flag01. ifs. subst. err_R escan_semi_bad. }
  flag01. ifs.
  (* BWS before '=' *)
  forward.
  forward_loop (EX k2 : Z, EX bw : Z,
      PROP (k1 <= k2 < Zlength l; bw = 0 \/ bw = 1;
            if bw =? 0 then tok (Znth k2 l) = false /\ xscan (XTop false) (W l i) = xscan XName (W l k2)
            else xscan (XTop false) (W l i) = xscan XNameB (W l k2))
      LOCAL (temp _bws (Vint (Int.repr bw)); temp _token (Vint (Int.repr 1)); temp _ridx (Vlong (Int64.repr (k2 - Zlength l)));
             temp _backslash (Vint (Int.repr 0)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
    break: (EX k2 : Z, EX bw : Z,
      PROP (k1 <= k2 < Zlength l; bw = 0 \/ bw = 1; spht (Znth k2 l) = false;
            if bw =? 0 then tok (Znth k2 l) = false /\ xscan (XTop false) (W l i) = xscan XName (W l k2)
            else xscan (XTop false) (W l i) = xscan XNameB (W l k2))
      LOCAL (temp _bws (Vint (Int.repr bw)); temp _token (Vint (Int.repr 1)); temp _ridx (Vlong (Int64.repr (k2 - Zlength l)));
             temp _backslash (Vint (Int.repr 0)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
  { Exists k1 0. entailer!. simpl. auto. }
  { Intros k2 bw2. load_end. load_cls (Znth k2 l). forward_if.
    {flags. forward.
    assert (HR1 : xscan (XTop false) (W l i) = xscan XNameB (W l (k2 + 1))).
    { zo' bw2; [step_R escan_name_sp | step_R escan_nameb_sp]. }
    incr_ridx. try forward. Exists (k2 + 1) 1. entailer!. }
    { forward. flags. Exists k2 bw2. entailer!. } }
  Intros k2 bw2.
  load_end. forward_if.
  { (* not '=': back to the loop head *)
    forward. bytes_in. Exists k2 bw2 0. entailer!. unfold top_ok. ifs.
    zo' bw2; [cont_R escan_name_top | cont_R escan_nameb_top]. }
  bytes_in.
  assert (HR1 : xscan (XTop false) (W l i) = xscan XEq (W l (k2 + 1))).
  { zo' bw2; step_c. }
  incr_ridx.
  forward. forward.
  (* BWS after '=' *)
  forward_loop (EX k3 : Z, EX bw3 : Z,
      PROP (k2 + 1 <= k3 < Zlength l; xscan (XTop false) (W l i) = xscan XEq (W l k3))
      LOCAL (temp _bws (Vint (Int.repr bw3)); temp _ridx (Vlong (Int64.repr (k3 - Zlength l)));
             temp _backslash (Vint (Int.repr 0)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 1)); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
    break: (EX k3 : Z, EX bw3 : Z,
      PROP (k2 + 1 <= k3 < Zlength l; xscan (XTop false) (W l i) = xscan XEq (W l k3); spht (Znth k3 l) = false)
      LOCAL (temp _bws (Vint (Int.repr bw3)); temp _ridx (Vlong (Int64.repr (k3 - Zlength l)));
             temp _backslash (Vint (Int.repr 0)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 1)); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
  { Exists (k2 + 1) 0. entailer!. }
  { Intros k3 bw3. load_end. load_cls (Znth k3 l). forward_if.
    { flags. forward.
      assert (HR2 : xscan (XTop false) (W l i) = xscan XEq (W l (k3 + 1))) by step_R escan_eq_sp.
      incr_ridx. try forward. Exists (k3 + 1) 1. entailer!. }
    { forward. flags. Exists k3 bw3. entailer!. } }
  Intros k3 bw3. load_end. load_cls (Znth k3 l). forward_if.
  { (* token value *)
    flags.
    assert (HR2 : xscan (XTop false) (W l i) = xscan XVal (W l (k3 + 1))) by step_R escan_eq_tok.
    forward. forward. forward. forward.
    forward_loop (EX k4 : Z,
        PROP (k3 <= k4 < Zlength l; xscan (XTop false) (W l i) = xscan XVal (W l (k4 + 1)))
        LOCAL (temp _ridx (Vlong (Int64.repr (k4 - Zlength l))); temp _bws (Vint (Int.repr 0));
               temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
        SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
      continue: (EX k4 : Z,
        PROP (k3 < k4 < Zlength l; xscan (XTop false) (W l i) = xscan XVal (W l k4))
        LOCAL (temp _ridx (Vlong (Int64.repr (k4 - Zlength l))); temp _bws (Vint (Int.repr 0));
               temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
        SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
      break: (EX k4 : Z,
        PROP (k3 < k4 < Zlength l; xscan (XTop false) (W l i) = xscan XVal (W l k4); tok (Znth k4 l) = false)
        LOCAL (temp _ridx (Vlong (Int64.repr (k4 - Zlength l))); temp _bws (Vint (Int.repr 0));
               temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
        SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
    { Exists k3. entailer!. }
    { Intros k4. incr_ridx. try forward. Exists (k4 + 1). entailer!. }
    { Intros k4. load_end. load_cls (Znth k4 l). forward_if.
      { flags. assert (HR3 : xscan (XTop false) (W l i) = xscan XVal (W l (k4 + 1))) by step_R escan_val_tok.
        try forward. Exists k4. entailer!. }
      { forward. flags. Exists k4. entailer!. } }
    Intros k4. forward. forward.
    Exists k4 0 0. entailer!. unfold top_ok. ifs. cont_R escan_val_top. }
  (* quoted string *)
  flags. load_end. forward_if.
  { fwd_neg. bytes_in. Exists (Zlength l - k3). entailer!.
    change (tobs (sublist i (Zlength l) l)) with (W l i).
    split; [err_R escan_eq_bad | simpl; f_equal; rewrite Int64.neg_repr; f_equal; lia]. }
  bytes_in.
  assert (HR2 : xscan (XTop false) (W l i) = xscan (XQuo false) (W l (k3 + 1))) by step_c.
  incr_ridx. forward. forward.
  forward_loop (EX k6 : Z, EX bs : Z,
      PROP (k3 + 1 <= k6 < Zlength l; bs = 0 \/ bs = 1; xscan (XTop false) (W l i) = xscan (XQuo (bs =? 1)) (W l k6))
      LOCAL (temp _backslash (Vint (Int.repr bs)); temp _quote (Vint (Int.repr 1)); temp _equal (Vint (Int.repr 1)); temp _bws (Vint (Int.repr 0)); temp _ridx (Vlong (Int64.repr (k6 - Zlength l))); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
    break: (EX k6 : Z, EX q : Z,
      PROP (i <= k6 < Zlength l; q = 0 \/ q = 1; top_ok (xscan (XTop false) (W l i)) l k6 0 q)
      LOCAL (temp _quote (Vint (Int.repr q)); temp _equal (Vint (Int.repr 1)); temp _bws (Vint (Int.repr 0));
             temp _ridx (Vlong (Int64.repr (k6 - Zlength l))); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
  { Exists (k3 + 1) 0. entailer!. }
  { Intros k6 bs. load_end. load_cls (Znth k6 l).
    forward_if (PROP ()
      LOCAL (temp _t'12 (Vint (Int.repr (if xq_ok (tob (Znth k6 l)) then 1 else 0)));
             temp _backslash (Vint (Int.repr bs)); temp _quote (Vint (Int.repr 1)); temp _equal (Vint (Int.repr 1)); temp _bws (Vint (Int.repr 0)); temp _ridx (Vlong (Int64.repr (k6 - Zlength l))); temp _end (offset_val (Zlength l) p); gvars gv)
      SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
    { forward. entailer!. flags. rewrite qok_not_ctl by assumption. reflexivity. }
    { flags. load_end. load_cls (Znth k6 l). forward. entailer!.
      rewrite land8, qok_ctl by assumption. destruct (spht (Znth k6 l)); reflexivity. }
    forward_if.
    { destruct (xq_ok (tob (Znth k6 l))) eqn:Q; [|contradiction].
      forward_if (EX nb : Z, PROP (nb = 0 \/ nb = 1; xscan (XTop false) (W l i) = xscan (XQuo (nb =? 1)) (W l (k6 + 1)))
        LOCAL (temp _backslash (Vint (Int.repr nb)); temp _quote (Vint (Int.repr 1)); temp _equal (Vint (Int.repr 1)); temp _bws (Vint (Int.repr 0)); temp _ridx (Vlong (Int64.repr (k6 - Zlength l))); temp _end (offset_val (Zlength l) p); gvars gv) SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
      { forward. Exists 0. entailer!. flag01. ifs. step_R escan_quo_esc. }
      { flag01. ifs. load_end. forward_if.
        { bytes_in. forward.
          assert (HRq : xscan (XTop false) (W l i) = xscan (XTop false) (W l (k6 + 1))) by step_c.
          incr_ridx. forward. Exists (k6 + 1) 0. entailer!; unfold top_ok; ifs; assumption. }
        bytes_in.
        forward_if (PROP ()
          LOCAL (temp _t'14 (Vint (Int.repr (if HapFV.HapOct.oct_eqb (tob (Znth k6 l)) Corelib.Init.Byte.x5c then 1 else 0)));
                 temp _backslash (Vint (Int.repr 0)); temp _quote (Vint (Int.repr 1)); temp _equal (Vint (Int.repr 1)); temp _bws (Vint (Int.repr 0)); temp _ridx (Vlong (Int64.repr (k6 - Zlength l))); temp _end (offset_val (Zlength l) p); gvars gv) SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
        { load_end. forward. entailer!. rewrite Int_eq_byte_ascii by lia. rewrite tob_eqb. simpl. destruct (_ =? 92); reflexivity. }
        { discriminate. }
        forward_if.
        { forward. Exists 1. entailer!. bflag. apply HapFV.HapOct.oct_eqb_eq in Eb. ifs. step_c. }
        { forward. Exists 0. entailer!. bflag. ifs. step_R escan_quo_other. } }
      Intros nb. incr_ridx. try forward. Exists (k6 + 1) nb. entailer!. }
    { forward. Exists k6 1. entailer!. bflag. unfold top_ok. ifs. split; [|assumption]. zo' bs; quo_bad. } }
  Intros k6 q. forward. forward. Exists k6 0 q. entailer!. }
  (* not ';' *)
  load_end. load_cls (Znth j l). forward_if.
  { (* blanks before ';' *)
    flags. forward.
    assert (quote = 0).
    { unfold top_ok in H4. zo' quote; [reflexivity|].
      rewrite spht_q_ok in * by (unfold spht in *; assumption). discriminate. }
    subst quote. unfold top_ok in H4. ifs.
    assert (HR : xscan (XTop false) (W l i) = xscan (XTop true) (W l (j + 1))).
    { rewrite H4, (W_cons l j) by lia. apply escan_top_sp. unfold spht in *. assumption. }
    clear H4.
    forward_loop (EX k : Z,
        PROP (j <= k < Zlength l; xscan (XTop false) (W l i) = xscan (XTop true) (W l (k + 1)))
        LOCAL (temp _ridx (Vlong (Int64.repr (k - Zlength l))); temp _bws (Vint (Int.repr 1)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
        SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
      continue: (EX k : Z,
        PROP (j < k < Zlength l; xscan (XTop false) (W l i) = xscan (XTop true) (W l k))
        LOCAL (temp _ridx (Vlong (Int64.repr (k - Zlength l))); temp _bws (Vint (Int.repr 1)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
        SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv))
      break: (EX k : Z,
        PROP (j < k < Zlength l; xscan (XTop false) (W l i) = xscan (XTop true) (W l k))
        LOCAL (temp _ridx (Vlong (Int64.repr (k - Zlength l))); temp _bws (Vint (Int.repr 1)); temp _quote (Vint (Int.repr 0)); temp _equal (Vint (Int.repr 0)); temp _end (offset_val (Zlength l) p); gvars gv)
        SEP (data_at sh (tarray tschar (Zlength l)) (map Vbyte l) p; classes sht gv)).
    { Exists j. entailer!. }
    { Intros k. incr_ridx. try forward. Exists (k + 1). entailer!. }
    { Intros k. load_end. load_cls (Znth k l). forward_if.
      { flags. assert (HR3 : xscan (XTop false) (W l i) = xscan (XTop true) (W l (k + 1))) by step_R escan_top_sp.
        try forward. Exists k. entailer!. }
      { forward. Exists k. entailer!. } }
    Intros k. Exists k 1 0. entailer!. }
  (* anything else *)
  flags. fwd_neg. bytes_in. Exists (Zlength l - j). entailer!.
  change (tobs (sublist i (Zlength l) l)) with (W l i).
  split; [|simpl; f_equal; rewrite Int64.neg_repr; f_equal; lia].
  unfold top_ok in H4. zo' quote.
  - rewrite H4, (W_cons l j) by lia. rewrite escan_top_bad by (unfold spht in *; assumption). simpl. lia.
  - rewrite H4. simpl. lia.
Qed.
