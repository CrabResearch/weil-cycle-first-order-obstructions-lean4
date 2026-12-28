import Proofs.WeilObstructions.WO_G2_ObstructionAndCurves

/-!
# Incidence relations and first-order obstructions for Weil cycles

The import brings together WO_A1–WO_A4 and WO_G1–WO_G2. The exact sequence
and positive enlargement use Gaussian planes of dimension `n = a + 1`.
The two eightfold examples distinguish failure of balance on the original
graph directions (§5) from failure of an embedded lift despite balance (§6).

* WO_G1 works in the invariant Dolbeault/current boundary model. The
  comparison of sheaf cohomology with currents on `E^m` is outside this model.
* WO_G2 excludes the analytic comparison data `FlatCharts`. Extracting these
  charts from a scheme lift, extension across codimension two and the smooth
  periodic trivialization on the curve are outside the model. Flatness for
  lifted regular sequences is local. Existence of a global relative theta
  divisor is a separate geometric input.
-/

noncomputable section

namespace Proofs.WeilObstructions.WO_ASM

open Function (Injective Surjective Periodic)
open Proofs.Shared.SH_G2 (hermitianPairing thetaClass weilRe)
open Proofs.CMDegrees.CM_G4a (π_W)
open scoped Classical ComplexConjugate

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096

/-! ## Theorem 3.1 and the positive enlargement in §4 -/

section Scaling
open WO_A1 WO_A2

/-- The direct sums have finite support. The integral solution records the
new directions, positive multiplicities and a linear edge assignment.
The realization uses distinct translates with no triple divisor and class
`u[Z] + v θ^(m-n)` for a positive integer `u` and a nonnegative rational `v`. -/
structure ExactSequenceAndScaling : Prop where
  vertex : ∀ {m a} (P : Plane m a), BP P = normalSpace P
  edge : ∀ {m a} {P Q : Plane m a} (h : Adjacent P Q),
    BPQ P Q = flagLine (adjacentFlag P Q h) ∧ Module.finrank ℂ (BPQ P Q) = 1
  extension : ∀ {m a} {l : Family m a}, a + 3 ≤ m → Compatible l →
    2 ≤ rankDropCodim m (a+2) ∧ 2 ≤ rankDropCodim m a ∧
    ∃! f : Module.Dual ℂ (B m a), ∀ P, ∀ z ∈ BP P, f z = l P z
  exactSequence : ∀ m n : ℕ, 2 ≤ n → n ≤ m - 2 →
    LinearMap.ker (total m (n-1)) = LinearMap.range (boundary m (n-1)) ∧
    Surjective (total m (n-1))
  transfers : ∀ {m a}, a + 3 ≤ m → ∀ z : Vertices m a, total m a z = 0 →
    ∃ t : Edges m a, boundary m a t = z
  orthogonal : ∀ {m a} (P : Plane m a), ∃ b : KBasis m, Orthogonal b ∧ ∃ s, coordPlane b s = P
  projectors : ∀ {m} {b : KBasis m}, Orthogonal b → ∀ a : ℕ,
    ∑ s : Idx m (a+1), action m _ (projector (coordPlane b s)) = LinearMap.id
  integral : ∀ {m a : ℕ} {D : Type} [AddCommGroup D] [Module ℂ D] [FiniteDimensional ℂ D],
    a + 3 ≤ m → ∀ (s : Finset (Plane m a)) (w : Plane m a → ℚ), (∀ P ∈ s, 0 < w P) →
    ∀ μ : D →ₗ[ℂ] (V m →₀ ℂ), Hodge s w μ → Nonempty (IntegralSolution s w μ)
  torsion : ∀ {m a : ℕ} {I : Type} [Fintype I] (P : I → Plane m a), a + 3 ≤ m →
    Injective P → ∀ w : I → ℕ, (∀ i, 0 < w i) →
    ∃ N R : ℕ, 0 < N ∧ 0 < R ∧ Squarefree N ∧ R = N ^ (2 * (m - (a+2))) ∧
      ∃ x : Params m w R, Uniform P w R N x ∧ Reduced P x ∧ NoTripleDivisor P x
  realization : ∀ m n : ℕ, 2 ≤ n → n ≤ m - 2 →
    ∀ (s : Finset (Plane m (n-1))) (w : Plane m (n-1) → ℚ), (∀ P ∈ s, 0 < w P) →
    ∀ D : Submodule ℂ (Tangent m), (∀ A : D, A.val.IsSymm) →
    Hodge s w ((polarized m).comp D.subtype) →
    Nonempty (Realization s w ((polarized m).comp D.subtype)) ∧
      ∀ (A : D) i j, matrixEntry i j (polarized m A.val) = A.val i j

/-- Exactness for conjugate flags, followed by Gram–Schmidt enlargement,
clearing denominators and the squarefree torsion construction. -/
theorem paperF_exact_seq_and_scaling : ExactSequenceAndScaling where
  vertex := WO_A1.BP_normalSpace
  edge := WO_A1.BPQ_flagLine
  extension := WO_A1.codimension_two_frame_extension
  exactSequence := WO_A1.theorem_3_1_exact_sequence
  transfers := WO_A1.finite_edge_solution
  orthogonal := WO_A2.gram_schmidt
  projectors := WO_A2.projector_resolution
  integral := WO_A2.theorem_4_1_gram_schmidt_edges
  torsion := WO_A2.reduced_translates
  realization := WO_A2.theorem_4_1_subspace

end Scaling

/-! ## Proposition 5.1 and the local equations of §6 -/

section Local
open scoped Matrix
open WO_A3 WO_A4
open WO_G2 (first relabel pull direction)

/-- The missing entry at the large shear is tested with `E43`. The
coordinate union uses a different split direction, written in the graph
ordering by `relabel`. On the central fibre the syzygy gives vanishing
on branches R and Q. Constancy on D is a hypothesis of the residue step. -/
structure ShearAndRadicalSyzygy : Prop where
  weights : numerators *ᵥ WO_A3.weights = 128 • ![1,16,36,16,1]
  shear : (∀ A B, InCycle A → InCycle B → WO_A3.Path A B) ∧
    Zmatrix = hermitianPairing 4 (thetaClass 4 + (1/8 : ℚ) • weilRe 4) ∧
    π_W 4 (thetaClass 4 + (1/8 : ℚ) • weilRe 4) ≠ 0 ∧
    InCycle T2 ∧ normal T2 E43 2 3 = 1 ∧ (∀ m : ℝ, 0 < m → ¬ BalancedAtT2 m)
  decomposition : ∀ (k : Type) [Field k] (l : List Block),
    rowIdeal k l = ⨅ a : Block → Col, ⨅ _ : Picks l a, face k (l.map a).toFinset
  radical : ∀ {E : Type} (k : Type) [Field k] {c : Table E}, DistinctColumns c →
    ∀ {z}, z ∈ locus c → Complete k (rows c z)
  localRelation : ∀ {k B A : Type} [Field k] [CommRing B] [CommRing A]
    [Algebra (DualNumber k) B] [Module.Flat (DualNumber k) B] (π : B →+* A),
    π (epsB k B) = 0 → ∀ {X₁ X₃ X₄ F G : B},
    X₁ * X₃ = epsB k B * F → X₁ * X₄ = epsB k B * G → π X₄ * π F = π X₃ * π G
  coefficients : ∀ {k B : Type} [Field k] [CommRing B] [Algebra (DualNumber k) B]
    [Module.Flat (DualNumber k) B] (π : B →+* Fibre k), RingHom.ker π = Ideal.span {epsB k B} →
    ∀ {X₁ X₃ X₄ : B}, π X₁ = red k (x₁ k) → π X₃ = red k (x₃ k) → π X₄ = red k (x₄ k) →
    ∃ (F G : B) (f g : WO_A4.Poly k), X₁ * X₃ = epsB k B * F ∧ X₁ * X₄ = epsB k B * G ∧
      π F = red k f ∧ π G = red k g ∧ red k (x₄ k) * red k f = red k (x₃ k) * red k g ∧
      f ∈ face k R ∧ WO_A4.restrict k Finset.univ f = 0
  syzygy : ∀ {k : Type} [Field k] (F G : WO_A4.Poly k),
    red k (x₄ k) * red k F = red k (x₃ k) * red k G ↔ F ∈ face k R ∧ G ∈ face k Q
  residue : ∀ {k : Type} [Field k] {F G : WO_A4.Poly k},
    red k (x₄ k) * red k F = red k (x₃ k) * red k G →
    ∀ {a : k}, F - MvPolynomial.C a ∈ face k D →
    a = 0 ∧ F ∈ face k D ∧ ∃ H, F - x₁ k * H ∈ face k P
  divisors : ∀ {E : Type} [Zero E] (u : Layout E) (a : Assignment),
    ((∃ z, OnD z ∧ z ∈ branch u.d a) ∧ (cuts a).card ≤ 1) ↔ ∃ i ∈ freeD, a = yAssign i
  poles : ∀ {E : Type} [Zero E] {u : Layout E} {v : Point E}, u.General v →
    (u.special : Set E) = (insert 0 (insert (u.c 1 0) (insert (u.c 2 0) {u.c 3 0})) : Set E) ∧
    u.special.card = 4 ∧ ∀ t, curve v t ∈ branch u.c pAssign ∧ curve v t ∉ locus u.d ∧
      ((∃ a, a ≠ pAssign ∧ curve v t ∈ branch u.c a) ↔ t ∈ u.special) ∧
      (t ≠ 0 → factors u.c (curve v t) 0 = {2})
  splitDirection : ∀ (k : Type) [Field k], (∀ i j, mu k i j = mu k j i) ∧
    (∀ i j, mu k i j ≠ 0 → (i ∈ firstHalf ↔ j ∉ firstHalf)) ∧
    mu k 2 0 = 1 ∧ mu k 2 0 ≠ 0
  permutation : first.image relabel = firstHalf ∧
    (∀ i, relabel i ∈ firstHalf ↔ i ∈ first) ∧ (∀ i, relabel (relabel i) = i) ∧
    pull direction = Matrix.single 0 4 1 + Matrix.single 4 0 1

/-- The connected graph example and the local constraints on a lift of
the coordinate arrays, with the two coordinate orders reconciled. -/
theorem paperF_shear_and_radical_syzygy : ShearAndRadicalSyzygy where
  weights := WO_A3.weighted_table
  shear := WO_A3.proposition_5_1
  decomposition := WO_A4.rowIdeal_decomposition
  radical := WO_A4.radical_regular_sequence
  localRelation := WO_A4.local_syzygy_eq
  coefficients := WO_A4.flat_lift_coefficients
  syzygy := WO_A4.syzygy_iff
  residue := WO_A4.residue_zero
  divisors := WO_A4.Layout.y_divisors
  poles := WO_A4.pole_locus_combinatorics
  splitDirection := WO_A4.split_direction
  permutation := WO_G2.perm_reconcile_wo_a4

end Local

/-! ## Lemma 2.1 and Theorem 4.1 -/

section Balance
open WO_A1 WO_A2 WO_G1
open WO_G2 (WeilBalance readClass support mult split)

/-- In the invariant Dolbeault/current model the two boundary images
span the flag line with opposite signs. Theorem 4.1 takes the weighted
normal equation (1) as input. The eightfold specialization also exposes
the Hodge condition in the form used to construct W. -/
structure GeometricBalanceResult : Prop where
  boundaryTest : ∀ {m a} {P Q : Plane m a} (F : Adapted P Q) (χ : Cutoff) (z : B m a),
    (∀ η : Module.Dual ℂ (B m a), η z = tubeTest F χ η) ↔ z = jDelta F χ
  pairing : ∀ {m a} {P Q : Plane m a}, Adjacent P Q → ∀ (F : Adapted P Q) (χ ψ : Cutoff),
    (∀ η : Module.Dual ℂ (B m a), η (jDelta F χ) = (2 * Real.pi * Complex.I) * density F.x *
      evalHigh η (cf F.x) (full F.q F.p F.x)) ∧
    jDelta F.flip ψ = -jDelta F χ ∧
    jDelta F χ ∈ BPQ P Q ∧ jDelta F χ ≠ 0 ∧ jDelta F.flip ψ ∈ BPQ P Q ∧
    jDelta F.flip ψ ≠ 0 ∧ Submodule.span ℂ {jDelta F χ} = BPQ P Q ∧
    Submodule.span ℂ {jDelta F.flip ψ} = BPQ P Q
  geometric : ∀ m n : ℕ, 2 ≤ n → n ≤ m - 2 →
    ∀ (s : Finset (Plane m (n-1))) (w : Plane m (n-1) → ℚ), (∀ P ∈ s, 0 < w P) →
    ∀ D : Submodule ℂ (Tangent m), (∀ A : D, A.val.IsSymm) →
    (∀ A : D, ∑ P ∈ s, (w P : ℂ) • jNormal P A.val = 0) → Nonempty (GeometricBalance s w D)
  normalBalance : ∀ {m a} {s : Finset (Plane m a)} {w : Plane m a → ℚ}
    {D : Submodule ℂ (Tangent m)} (G : GeometricBalance s w D) (i : G.union.base.planes)
    (c : Copies G.union.base.count G.union.R i) (d : D) (k : Fin (a+1)),
    ∑ e ∈ fixedEdges G.union.base.planes,
      (complexSpan i.val.val).mkQ (normalParts G.union.base G.union.x i c d e k) =
        -(complexSpan i.val.val).mkQ (normalLift (chosen i.val) d.val k)
  eightfold : ∀ (s : Finset (Plane 8 3)) (w : Plane 8 3 → ℚ), (∀ P ∈ s, 0 < w P) →
    ∀ D : Submodule ℂ (Tangent 8), (∀ A : D, A.val.IsSymm) →
    Hodge s w ((polarized 8).comp D.subtype) → Nonempty (GeometricBalance s w D)
  shearClass : readClass (cycleClass support mult) = WO_A3.Zmatrix
  positive : ∀ P ∈ support, 0 < mult P
  shearHodge : Hodge support mult ((polarized 8).comp split.subtype)
  auxiliary : Nonempty WeilBalance

/-- The graph average in the exterior model is precisely the matrix of
Proposition 5.1. The finite enlargement balances all split directions
simultaneously. No connectivity assertion is made for W. -/
theorem paperF_theorem_4_1_balance : GeometricBalanceResult where
  boundaryTest := WO_G1.identify_boundary
  pairing := WO_G1.lemma_2_1_dolbeault_stokes_pairing
  geometric m n hn hm s w hw D hs h := WO_G1.theorem_4_1_geometric_balance m n hn hm s w hw D hs
    ((WO_G1.hodge_iff_normal_equation s w D hs).mpr h)
  normalBalance := WO_G1.GeometricBalance.normal_balance
  eightfold := WO_G1.theorem_4_1_geometric_balance_8_4
  shearClass := by
    rw [WO_G2.class_shear, WO_G2.read_action]
    exact Matrix.ext WO_G2.shear_entry
  positive := WO_G2.mult_pos
  shearHodge := WO_G2.shear_hodge
  auxiliary := WO_G2.exists_W

end Balance

/-! ## Theorem 6.1 -/

section Obstruction
open WO_A2 (Cover fundamental thetaPower)
open WO_G2

/-- No coordinate component is a copy of the translated configuration.
This excludes coincident components while allowing intersection. -/
theorem component_ne_copy {L : Layout} {G : WeilBalance} {t : Cover 8} {v : Pt}
    (h : Placement L G t v) : ∀ n b, componentSet L n ≠ copySet G t b :=
  fun n b e => h.distinct n (by rw [e, translated_copies]; exact Set.subset_iUnion _ b)

/-- Relabeling the columns permutes the injective row assignments.
Thus `arrayClass = thetaPower 8 3` is invariant under `relabel` when
pairing the §6 arrays with G in the graph coordinates of §5. -/
theorem array_class_relabel :
    (∑ a : Label, fundamental (plane (free (a.trans relabel.toEmbedding)))) = thetaPower 8 3 := by
  let rename : Label → Label := fun a => a.trans relabel.toEmbedding
  have h : Function.Involutive rename :=
    fun a => Function.Embedding.ext fun r => perm_reconcile_wo_a4.2.2.1 (a r)
  let e : Equiv.Perm Label := ⟨rename, rename, h, h⟩
  exact (Equiv.sum_comp e (fun a => fundamental (plane (free a)))).trans array_class

/-- The coordinate union has class 2θ⁴ and is divisorially connected.
The enlarged example uses one layout for both `FlatCharts` tests,
before and after adding a translate of W. The nonzero Weil projection
is for the enlarged representative. The obstruction concerns the ideal
of this union and does not exclude other representatives. -/
structure ObstructionAndWeilExample : Prop where
  coordinate : ∃ L : Layout, CoordinateExample L ∧ pull direction ∈ split ∧
    direction 2 0 = 1 ∧ ¬ Nonempty (FlatCharts L ∅)
  enlarged : ∃ (L : Layout) (G : WeilBalance) (t : Cover 8) (v : Pt),
    CoordinateExample L ∧ Placement L G t v ∧
    translated G t = (⋃ b, copySet G t b) ∧ Injective (copySet G t) ∧
    (∀ n b, componentSet L n ≠ copySet G t b) ∧ CombinedBalance L G ∧
    readClass (enlargedClass G) = hermitianPairing 4 (representative G) ∧
    π_W 4 (representative G) ≠ 0 ∧ pull direction ∈ split ∧ direction 2 0 = 1 ∧
    ¬ Nonempty (FlatCharts L ∅) ∧ ¬ Nonempty (FlatCharts L (translated G t))
  arrayClassInvariant : arrayClass = thetaPower 8 3 ∧
    (∑ a : Label, fundamental (plane (free (a.trans relabel.toEmbedding)))) = thetaPower 8 3
  surviving : ∀ G : WeilBalance,
    readClass (enlargedClass G) = hermitianPairing 4 (representative G) ∧
    π_W 4 (representative G) ≠ 0
  flatQuotient : ∀ {B : Type} [CommRing B] [Algebra Base B] [Module.Flat Base B]
    (π : B →+* WO_G2.Poly), Surjective π → RingHom.ker π = Ideal.span {WO_A4.epsB ℂ B} →
    ∀ l : List B, RingTheory.Sequence.IsRegular WO_G2.Poly (l.map π) →
      Module.Flat Base (B ⧸ Ideal.ofList l)
  liouville : ∀ {f : E → ℂ} {p : E}, SimplePole f p → ∀ x y : E, f x = f y
  sections : ∀ {L : Layout} {f : Pt → ℂ}, Sections L f → ∀ v : Pt, good L v → f v = f 0
  stokes : ∀ (u : ℂ → ℂ) (c : ℂ), Periodic u 1 → Periodic u Complex.I →
    DifferentiableOn ℂ (fun z => u z - c * conj z) square → c = 0

/-- Theorem 6.1 in the analytic chart comparison model. The local
flatness criterion applies to each constituent separately. The periodic
calculations detect the obstruction for the union in the split direction. -/
theorem paperF_theorem_6_1_and_weil_example : ObstructionAndWeilExample where
  coordinate := WO_G2.theorem_6_1_flat_lift_obstruction
  enlarged := by
    obtain ⟨L, G, t, v, hL, h, copies, inj, bal, cls, nz, hs, obstruction⟩ :=
      WO_G2.weil_example_W_obstructed
    exact ⟨L, G, t, v, hL, h, copies, inj, component_ne_copy h, bal, cls, nz, hs, rfl,
      no_flat_charts (fun _ _ => id) h.general (fun _ => id), obstruction⟩
  arrayClassInvariant := ⟨WO_G2.array_class, array_class_relabel⟩
  surviving := WO_G2.surviving_Weil
  flatQuotient := fun π surj ker => WO_G2.flat_regular π surj ker
  liouville := WO_G2.periodic_liouville
  sections := WO_G2.h0_E3
  stokes := WO_G2.periodic_stokes

end Obstruction

/-- Paper F. The flag sequence and scaling are algebraic. Balance uses
the invariant boundary model, and the obstruction excludes `FlatCharts`
for the specific unions in §6. -/
theorem paperF_main :
    ExactSequenceAndScaling ∧ ShearAndRadicalSyzygy ∧
    GeometricBalanceResult ∧ ObstructionAndWeilExample :=
  ⟨paperF_exact_seq_and_scaling, paperF_shear_and_radical_syzygy,
    paperF_theorem_4_1_balance, paperF_theorem_6_1_and_weil_example⟩

end Proofs.WeilObstructions.WO_ASM
