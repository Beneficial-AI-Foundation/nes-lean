# Conventions for changes to nes-lean

- Layout: SRC/LEAN is the Lake project with CODE (implementation), SPEC (statements) and PROOF
  (proofs). CODE imports neither SPEC nor PROOF; SPEC imports CODE only. Module names start with
  their folder (`CODE.Nes.*`, `SPEC.NesSpec.*`, `PROOF.NesProofs.*`; no `srcDir`), because
  VeriLib's atomizer looks for every module at its module path.
- Every guarantee is `def <name> : Prop` in SPEC with a `/--PRIMARY SPEC` or `/--SECONDARY SPEC`
  English description, and exactly one `theorem <name> : NesSpec.<name>` in PROOF
  (`NesProofs.<name>`, in PROOF/NesProofs/Specs/). It may restate the theorem that proves it
  (`:= @Nes.….<theorem>`); SRC/TOOLS/SpecGraph.lean follows that restatement.
- PRIMARY = a root of the spec dependency graph (no other spec's proof uses it; isolated specs too):
  SRC/LEAN/SPEC/NesSpec/SPECS_FOR_HUMANS/<PrivacyAndSecurity|Stability|Correctness>/<Group>.lean.
  The three folders are the three categories "Privacy & Security", Stability and Correctness.
  SECONDARY = used by another spec's proof: SRC/LEAN/SPEC/NesSpec/SECONDARY_SPECS/<Group>.lean.
  Regenerate the graph (SRC/TOOLS/SpecGraph.lean) after changing proofs, and reclassify.
- Definitions used only to state specs live in SRC/LEAN/SPEC/NesSpec/Model/.
- Each category folder has a README saying what is proved and what is not (open obligations).
- specs.csv at the repository root lists every PRIMARY spec (Folder, Topic, plain-language
  description, Lean name), ordered Privacy & Security, Stability, Correctness. The docstrings and
  specs.csv say the same thing. Regenerate it whenever specs change.
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no sorry/admit; only the axioms propext, Classical.choice, Quot.sound.
  Theorems whose proofs use `bv_decide` (which adds a `_native.bv_decide.ax_*` axiom) are not
  specs; they are listed in SPEC/NesSpec/SPECS_FOR_HUMANS/Correctness/README.md until reproved.
- SRC/LEAN/SPEC/Challenge.lean and SPEC/Challenge/ are what a VeriApps certificate claims: every
  PRIMARY spec, generated. After regenerating specs.csv run `python3 SRC/TOOLS/make_challenge.py`.
- Regenerate specs.csv with `python3 SRC/TOOLS/make_specs_csv.py > specs.csv` and the graph with
  `lake env lean --run ../TOOLS/SpecGraph.lean > SPEC/dependencies.json` and
  `python3 ../TOOLS/spec_graph_md.py SPEC/dependencies.json > SPEC/DEPENDENCIES.md` (in SRC/LEAN).
- veriapps-build.toml builds offline from pinned [[source]] files only; no URLs, no downloads.
- No game ROMs in the repository or in a release, ever. Test ROMs are fetched into the
  gitignored SRC/LEAN/testdata by SRC/scripts/fetch-testdata.sh.
- SRC/GUI is a second Lake package: the LeanNES window on lean-gtk (GUI_PLAN.md). Its modules
  are `GUI.*` and `GUITest.*`, with the executables' root modules in SRC/GUI/apps. It requires
  SRC/LEAN and lean-gtk by path. SRC/LEAN requires nothing, and CODE, SPEC and PROOF never
  import `GUI.*`. Nothing in SRC/GUI is a spec in specs.csv or a module of the certificate.
  Build and test it in SRC/GUI with `lake build` and `lake exe gui-tests`.
- lean-gtk is not in the repository: SRC/scripts/fetch-lean-gtk.sh puts it at one pinned commit
  into the gitignored deps/lean-gtk. It is never edited from here.
- SRC/NATIVE holds the C of the released Tcl/Tk app (window.c, window.tcl) and the sound output
  (audio.c, audio.h: no Tcl, Tk or Lean header). The lean-gtk app does not link it: its sound is
  lean-gtk's (SRC/GUI/GUI/Sound.lean). The macOS release is
  the lean-gtk app; on Linux and Windows the Tcl/Tk app stays the release until the gate of
  GUI_PLAN.md section 5 holds there. A new lean-gtk pin changes SRC/scripts/fetch-lean-gtk.sh,
  veriapps-build.toml and SRC/packaging/macos/release.sh together.
