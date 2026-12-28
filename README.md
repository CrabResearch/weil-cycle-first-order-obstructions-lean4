# weil-cycle-first-order-obstructions-lean4

Lean 4 (`v4.34.1`) formalization for *Incidence relations and first-order obstructions for Weil cycles* (Concept DOI `10.5281/zenodo.25709364`).

- **Toolchain**: `leanprover/lean4:v4.34.1`
- **Dependencies**: `mathlib` (`d13f23b723b8a846827a245b89c10fc7d3f11612`), `CrabResearch/hodge-cycles-shared-lean4` (`140f7a5df806b6453377e95ed0406ebf7a92ba36`), `CrabResearch/cm-orbit-small-hodge-lean4` (`f2d66377a215e6b622de2a73302532b13c8af992`).
- **Verify root**: `WeilObstructions.VerifyRoot`
- **Audited endpoints** (`WeilObstructions/AxiomAudit.lean`):
  - `Proofs.WeilObstructions.WO_ASM.paperF_exact_seq_and_scaling`
  - `Proofs.WeilObstructions.WO_ASM.paperF_shear_and_radical_syzygy`
  - `Proofs.WeilObstructions.WO_ASM.paperF_theorem_4_1_balance`
  - `Proofs.WeilObstructions.WO_ASM.paperF_theorem_6_1_and_weil_example`
  - `Proofs.WeilObstructions.WO_ASM.paperF_main`
- **Permitted axioms**: strictly `[propext, Classical.choice, Quot.sound]`.
