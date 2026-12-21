#!/usr/bin/env python3
"""PS-II-F05: PS-II freeze of the core definitions and the core statements.

Same mechanism as scripts/il-freeze.py: the core definitions (DEFS) and
every PS definition they mention, followed transitively, are printed by
Rocq (`Print`, `Set Printing All`), and the core theorems (THMS, the
index in docs/ps-ii.md) are printed by `Check` -- the statement only,
never the proof.  Each text is written to docs/ps-ii-freeze.txt with its
SHA-256.  `--check` regenerates the texts and fails if any differs.
Proofs, comments, auxiliary lemmas and new files do not affect the
check, so PS-III can add results without touching PS-II.

PS-III-F07 adds a second, independent set (`--set iii`): the PS-III core
definitions and statements (docs/ps-iii.md), written to
docs/ps-iii-freeze.txt.  The PS-II set and its file are unchanged.

PS-IV-FINAL-10 adds a third, independent set (`--set iv`): the PS-IV core
definitions and statements (docs/ps-iv.md), written to
docs/ps-iv-freeze.txt.  The PS-II and PS-III sets are unchanged.

Run inside `nix develop` after building theories/PS*.v.  Usage:
  scripts/ps-freeze.py [--set ii|iii|iv]         print the manifest
  scripts/ps-freeze.py [--set ii|iii|iv] --write regenerate the frozen file (a
                                                 deliberate, documented unfreeze)
  scripts/ps-freeze.py [--set ii|iii|iv] --check compare with the frozen manifest
"""
import hashlib, pathlib, re, subprocess, sys, tempfile

root = pathlib.Path(__file__).resolve().parent.parent
args = sys.argv[1:]
SET = "ii"
if args[:1] == ["--set"]:
    SET, args = args[1], args[2:]
if SET not in ("ii", "iii", "iv"):
    sys.exit("error: --set ii, --set iii or --set iv")
D_II = {
    "PSDefs": "AcceptDiff BoundaryAmb SemDiff StreamIncomparable CoAcceptUnique Below",
    "PSH1": "h1 Covered",
    "PSConform": "strength level role oblig binds Conforms SysConf Sat Incl Down Antitone2 Intrinsic Conditional ImplSafe",
    "PSH1Conform": "RfcReader ProfileReader xbeh ob82 ob100 obgen xobls XSafe",
    "PSAdequacy": "nreq NHolds SysConfJ tstatus lift TRel Unrep Box Dia",
    "PSH1Adequacy": "xctx xu xpi n82 R82 o82u xoblsU Triggered c_nr NoReuse n100",
    "PSRealize": "rsys osys Img ObsEqW BoxW DiaW ConstW UnrepW Split BoxNE Finer AdmRobust",
}
T_II = {
    "PSDefs": "below_common_coaccept coaccept_unique_join coaccept_stream_comparable stream_eq_not_coaccept",
    "PSH1": "h1_below_lenient h1_coaccept_unique ps1_conditional_framing ps1_ambiguity_needs_uncovered cl0_reader_not_covered h1_coaccept_te_cl",
    "PSConform": "model_transfer under_no_transfer down_transfer2 intrinsic_conditional conditional_not_intrinsic impl_from_conditional intrinsic_level level_not_intrinsic coagree_not_transitive",
    "PSH1Conform": "rfc_reader_covered lenient_not_rfc_reader h1_intrinsic_framing rfc_reject_breaks_model_property ngx_not_covered hap_not_covered expect_intrinsic_full expect_not_intrinsic_must expect_conditional_must expect_sender_not_enough",
    "PSAdequacy": "drop_trig_stronger drop_exc_stronger sysconfj_between should_robust_iff_must trel_unique trel_cases unrep_no_exact unrep_true_weak unrep_false_strong box_greatest dia_least exact_transfer weak_transfer strong_gap_transfer strong_witness_transfer strong_no_transfer incomp_no_transfer weak_witness_no_transfer sysconf_mono",
    "PSH1Adequacy": "r82_unrep ob82_box ob82_strong expect_full_not_intrinsic_rfc82 expect_conditional_triggered expect_conditional_noreuse noreuse_weaker noreuse_not_from_rfc82 sender_not_enough_rfc82 ob100_alphabet skip_nocontent must_framing_if_bridge must_framing_if_covered bridge_needed allowed_rejects_ungrammatical rfc_reader_should_choice",
    "PSRealize": "expressible_iff const_box_expresses unrepw_iff_split unrepw_not_expressible box_vacuous dia_empty box_dia_img box_split_excl notdia_split_excl box_notdia_excl trichotomy_dec factor_finer const_finer unrepw_coarser const_restrict unrepw_enlarge coarser_loses restrict_gains dia_guarantee box_witness guarantee_restrict witness_restrict_lost adm_robust_full adm_robust_must",
    "PSH1Realize": "r82_unrep_w r82_const_quiet r82_const_triggered ob82_boxw boxw_ob82 expect_rfc82_not_intrinsic_w expect_intrinsic_triggered_w",
}
D_III = {
    "PSCompose": "PrefixR hop Integ Keeps KeepsOn PolicyPres Outputs run FrontContract",
    "PSH1Chain": "view wire relay_t relay run_http RwOk RwPres HopCertified InterfaceOK",
    "PSH1Field": "fproj fwire fkind fk_rel VKeeps fval svals frelay fhop FCertified FIfaceOK FContract FRel tcomp FChainOK RContract E2E WH HostSeen rw_hfwd rw_hset",
    "PSH1Defense": "Preserve Establish NonVac Dependent Established Inherits Dn rw_hk GOk HopsOk gcomp",
    "PSWlp": "WLP Enabled WP Total dwlp rchain wlps",
    "PSStream": "StreamPre spre SSuff Decomp DecompOn FieldExpr",
}
T_III = {
    "PSCompose": "integ_policy integ_policy_on keeps_iff_all_hops keepson_not_keeps integ_not_policy integ_comp integ_comp_needs_outputs outputs_comp integ_chain policy_chain contract_compose contract_needs_class contract_needs_keeps",
    "PSH1Compose": "integ_iff_nosmuggle integ_of_compose validation_each_safe_integ host_policy_scope",
    "PSH1Chain": "relay_integ relay_outputs http_two_hop http_chain_integrity http_chain_policy rw_ngx_ok rw_hap_ok chain_nonempty rwok_independent rwpres_independent",
    "PSH1Field": "field_view_integ host_not_view_expressible exact_keeps norm_keeps rewrite_keeps_iff free_keeps_iff fk_comp_free frelay_integ fchain_integ http_field_chain field_policy hfwd_ok hset_ok host_policy_hfwd host_chain_nonempty",
    "PSH1Defense": "preserve_keepson establish_preserve establish_iff_preserve_true preserve_as_domain inherits_not_established preserve_vacuous exact_inherits normalize_establish const_independent const_not_inherits free_not_inherits free_refine field_preserve field_establish hk_ok host_ngx_preserve host_ngx_establish fwd_depends mixed_last_config mixed_chain_nonempty",
    "PSWlp": "preserve_iff_wlp establish_iff_wlp wlp_greatest weakest_unique wlp_anti_T wlp_comp wlp_rchain wlp_disabled wp_comp_strict empty_hop_policy wlp_norm_strict wlp_host_chain inherits_wlp box_wlp contract_stronger_than_impl",
    "PSStream": "policypres_iff_streampre spre_greatest spre_unique policypres_iff_forall_spre integ_streampre decomp_iff decomp_on_iff decomp_needs_nil decomp_needs_app streampre_map complete_iff streampre_prefix_iff prefix_not_decomp prefix_not_necessary host_stream_pre host_stream_complete host_stream_instances method_not_field_expr",
}
D_IV = {
    "PSCross": "pclass layer verdict guarantee Holds CoAgree CrossAgree AllAcc NonEmpty Sub h1_read cobs_h1 pos_h1 h2_read h3_read cobs_h2 RealH1 RealH2 RealS",
    "PSFrame": "OnlyRejects h2_frames_read h2_units_read h2_stream_read h2_scan_read h3_frames_read h3_scan_base h2_full h3_full",
    "PSSplit": "H3Piece H3Split RealF",
    "PSIdent": "AtLeastOnce CompleteRecv ExactlyOnce",
    "PSTrans": "TGuar TReal rd_h1 DomH2 RelH2 RealH3 fwd_src trans_hop FwdW",
}
T_IV = {
    "PSCross": "coagree_map sub_coagree sub_allacc sub_nonempty sub_cross h1_cobs_coagree h1_pos_coagree h2_id_coagree h2_cobs_coagree h2_length h3_sub_h2 h3_id_coagree h3_length h3_h2_cross downgrade_cobs factor_expressible h1_boundary_unrep h2_stream_unrep h2_authority_unrep common_instance h3_not_above_h2_delivery",
    "PSFrame": "const_coagree only_rejects_coagree h1_below_lenient h1_rest_coagree h2_frames_only_rejects h2_frames_coagree h2_units_coagree h2_stream_coagree h2_scan_coagree h2_frames_consumed h2_frames_declared h3_scan_end_free h3_frames_only_rejects h3_frames_coagree h3_frames_consumed h2_full_coagree h3_full_coagree h2_demo_ok h3_demo_ok",
    "PSSplit": "h3_split_exists h3_split_exact h3_split_unique h3_bytes_coagree h3_width_unrep",
    "PSIdent": "msafe_exact_footprint msafe_exactly_once msafe_not_delivery msafe_not_complete once_complete_not_msafe h1_ident_k3 h1_ident h2_ident h2_claim_is_sid h3_ident_obs h2_reach_ident h3_reach_ident h1_ident_nonempty h2_ident_nonempty h3_ident_nonempty",
    "PSTrans": "tguar_conj tguar_dom h2_h1_guar h2_h1_real h2_h1_content h3_h1_guar target_origin_verbatim target_checked_vchar target_absolute_differs sp_path_contract h1_host_single h2_h1_host fwd_src_sound fwd_src_sorted h2_h1_positional trans_hop_integ trans_hop_complete trans_then h2_h1_nonempty",
    "PSClaims": "h3_h1_nonempty frames_not_content",
}
if SET == "ii":
    FROZEN, D, T, NAME, DOC, TITLE = root / "docs" / "ps-ii-freeze.txt", D_II, T_II, "PS-II", "docs/ps-ii.md", "PS-II — Frozen (PS-II-F05)"
    FLAG = ""
elif SET == "iii":
    FROZEN, D, T, NAME, DOC, TITLE = root / "docs" / "ps-iii-freeze.txt", D_III, T_III, "PS-III", "docs/ps-iii.md", "PS-III — Frozen (PS-III-F07)"
    FLAG = " --set iii"
else:
    FROZEN, D, T, NAME, DOC, TITLE = root / "docs" / "ps-iv-freeze.txt", D_IV, T_IV, "PS-IV", "docs/ps-iv.md", "PS-IV — Frozen (PS-IV-FINAL-10)"
    FLAG = " --set iv"
DEFS = [(m + "." + n, "core definition") for m, ns in D.items() for n in ns.split()]
THMS = [m + "." + n for m, ns in T.items() for n in ns.split()]
FOLLOW = re.compile(r"^PS[A-Za-z0-9]*\.")
QNAME = re.compile(r"(?<![\w'.])((?:[A-Z][A-Za-z0-9_']*\.)+[A-Za-z_][A-Za-z0-9_']*)")
mods = sorted(p.stem for p in (root / "theories").glob("PS*.v"))


def run(cmds):
    with tempfile.TemporaryDirectory() as d:
        f = pathlib.Path(d) / "Freeze.v"
        f.write_text("From FvHttp Require " + " ".join(mods) + ".\n"
                     "Set Printing All.\nSet Printing Width 1000000.\nSet Printing Depth 100000000.\n"
                     + "".join(f"{c}\nCheck (I : True).\n" for c in cmds))
        r = subprocess.run(["rocq", "c", "-R", "_build/default/theories", "FvHttp", str(f)],
                           cwd=root, capture_output=True, text=True)
        if r.returncode != 0:
            sys.stderr.write(r.stdout + r.stderr)
            sys.exit(2)
    chunks = re.split(r"^I : True\n\s*: True\n", r.stdout, flags=re.M)
    if len(chunks) != len(cmds) + 1:
        sys.exit(f"error: {len(chunks) - 1} outputs for {len(cmds)} commands")
    return [" ".join(c.split("\nArguments")[0].split()) for c in chunks[:-1]]


texts = {}
for k, t in zip(THMS, run([f"Check @{k}." for k in THMS])):
    texts[k] = t
todo = {d for d, _ in DEFS} | {q for t in texts.values() for q in QNAME.findall(t) if FOLLOW.match(q)}
todo -= set(texts)
while todo:
    keys = sorted(todo)
    got = dict(zip(keys, run([f"Print {k}." for k in keys])))
    texts.update(got)
    todo = {q for t in got.values() for q in QNAME.findall(t) if FOLLOW.match(q)} - set(texts)

tags = dict(DEFS)
out = [f"# {TITLE}: core definitions and core statements",
       f"# Generated by scripts/ps-freeze.py{FLAG} --write; do not edit.  Checked by scripts/check-ps.sh.",
       f"# Summary: {DOC}.  Proofs are not frozen; statements are.",
       f"# {len(DEFS)} core definitions, {len(THMS)} core statements ({DOC}), "
       f"{len(texts)} texts in their closure.", ""]
for k in sorted(texts):
    kind = "statement" if k in THMS else ("core: " + tags[k] if k in tags else "closure")
    out.append(f"## {k}  [{kind}]")
    out.append("sha256 " + hashlib.sha256(texts[k].encode()).hexdigest())
    out.append(texts[k])
    out.append("")
gen = "\n".join(out)

if args == ["--check"]:
    old = FROZEN.read_text() if FROZEN.exists() else ""
    if old != gen:
        a = dict(re.findall(r"^## (\S+).*\nsha256 (\S+)", old, re.M))
        b = dict(re.findall(r"^## (\S+).*\nsha256 (\S+)", gen, re.M))
        for k in sorted(set(a) | set(b)):
            if a.get(k) != b.get(k):
                sys.stderr.write(f"error: {NAME} frozen text changed: {k}\n")
        if a == b:
            sys.stderr.write(f"error: {FROZEN} differs from the regenerated manifest (header or order)\n")
        sys.stderr.write(f"{NAME} is frozen: revert the change, or regenerate with scripts/ps-freeze.py{FLAG} --write "
                         "as a deliberate, documented unfreeze.\n")
        sys.exit(1)
    print(f"ps-freeze{FLAG}: {len(texts)} frozen texts unchanged ({len(DEFS)} core definitions, {len(THMS)} statements)")
elif args == ["--write"]:
    FROZEN.write_text(gen)
    print(f"wrote {FROZEN}: {len(texts)} texts")
else:
    sys.stdout.write(gen)
