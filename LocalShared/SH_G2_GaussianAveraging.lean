import Proofs.CMDegrees.CM_G4a_OrbitBounds
import Proofs.CMDegrees.CM_G3_StabilizerSupport
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.GroupTheory.Perm.Fin

/-!
# Graphs on the split Gaussian power

Rows of a graph matrix refer to the second factor. We use increasing coordinate
wedges with the first factor first, and Hermitian forms linear in the first slot.
Thus the upper pure entry of a graph is the conjugate of its determinant.

* `graph_wedge_pairing` and `graph_exterior_vector_minors` fix the sign.
* `cauchy_binet_minors` is coefficientwise, `graph_norm_sq_degree` is the total.
* `weight_eq_iff` separates characters. Translation proves the vanishing for
  any finite matrix representation containing the determinant-one phases.
* `complexify_weilRe` and `complexify_weilIm` fix the rational normalization.
  `split_class_projection` and `split_matrix_apply` give the projection and
  Hermitian matrix of the three-term class. The classes `thetaClass`, `weilRe`,
  `weilIm`, `dualDiagClass` and the projector `π_W` use CM_G4a's uniform
  `W1 n` coordinates, the image of product coordinates under `CM_G4a.marking n`.
  The determinant in `hermitianPairing_det` uses the ordered product basis.
  We do not use `CM_G4a.productProjector` or `CM_G4b.productMarking`.
-/

open scoped Matrix ComplexConjugate Classical
open Finset Matrix exteriorPower Polynomial
open Specs.SplitUnitaryDomain Proofs.CMDegrees.CM_G4a

noncomputable section
namespace Proofs.Shared.SH_G2

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n k : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev SubsetIdx (n : ℕ) := Finset (Fin n)

/-- Increasing row and column orders. The empty minor is one. -/
def minorVec (T : Sq n) (S R : SubsetIdx n) : ℂ :=
  if h : S.card = R.card then
    (T.submatrix (S.orderEmbOfFin h) (R.orderEmbOfFin rfl)).det
  else 0

lemma minorVec_eq (T : Sq n) {S R : SubsetIdx n} (hs : S.card = k) (hr : R.card = k) :
    minorVec T S R = (T.submatrix (S.orderEmbOfFin hs) (R.orderEmbOfFin hr)).det := by
  cases hr
  unfold minorVec
  rw [dite_eq_left hs]

/-- Cauchy–Binet for a rectangular pair, by expansion in the exterior basis. -/
theorem rectangular_cauchy_binet (A : Matrix (Fin k) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin k) ℂ) :
    (A * B).det = ∑ s : Set.powersetCard (Fin n) k,
      (A.submatrix id (s.val.orderEmbOfFin s.prop)).det *
      (B.submatrix (s.val.orderEmbOfFin s.prop) id).det := by
  let b := Pi.basisFun ℂ (Fin n)
  let v := fun j : Fin k => fun i : Fin n => B i j
  let f : Fin k → Module.Dual ℂ (Fin n → ℂ) :=
    fun j => (LinearMap.proj j).comp A.mulVecLin
  let L := alternatingMapToDual ℂ (Fin n → ℂ) k f
  have h : (A * B).det = L (ιMulti ℂ k v) := by
    rw [show L = alternatingMapToDual ℂ _ _ f from rfl, alternatingMapToDual_apply_ιMulti,
      ← det_transpose]
    rfl
  rw [h, ← (b.exteriorPower k).sum_repr (ιMulti ℂ k v), map_sum]
  refine sum_congr rfl fun s _ => ?_
  let e := s.val.orderEmbOfFin s.prop
  have h₁ : (b.exteriorPower k).repr (ιMulti ℂ k v) s = (B.submatrix e id).det := by
    rw [basis_repr_apply, ιMultiDual_apply_ιMulti, ← det_transpose (B.submatrix e id)]
    congr 1
  have h₂ : L (b.exteriorPower k s) = (A.submatrix id e).det := by
    rw [basis_apply, ιMulti_family, show L = alternatingMapToDual ℂ _ _ f from rfl,
      alternatingMapToDual_apply_ιMulti, ← det_transpose]
    congr 1
    ext i j : 1
    simp [b, f, e, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rw [map_smul, h₁, h₂, smul_eq_mul, mul_comm]

/-- A fixed principal Gram minor sums over all row selections. -/
theorem gram_principal_minor (T : Sq n) (R : SubsetIdx n) :
    ((Tᴴ * T).submatrix (Subtype.val : R → Fin n) Subtype.val).det =
      ∑ S ∈ univ.powersetCard R.card, (↑(‖minorVec T S R‖ ^ 2) : ℂ) := by
  let e := R.orderEmbOfFin rfl
  let B := T.submatrix id e
  rw [← det_submatrix_equiv_self (R.orderIsoOfFin rfl).toEquiv]
  change (Bᴴ * B).det = _
  rw [rectangular_cauchy_binet]
  refine sum_bij (fun s _ => s.val) (fun s _ => mem_powersetCard.mpr
    ⟨subset_univ _, s.prop⟩) (fun _ _ _ _ h => Subtype.ext h)
    (fun S h => ⟨⟨S, (mem_powersetCard.mp h).2⟩, mem_univ _, rfl⟩) ?_
  intro s _
  rw [minorVec_eq T s.prop (rfl : R.card = R.card)]
  let M := T.submatrix (s.val.orderEmbOfFin s.prop) e
  change Mᴴ.det * M.det = ↑(‖M.det‖ ^ 2)
  rw [det_conjTranspose, Complex.star_def, mul_comm, Complex.mul_conj,
    Complex.sq_norm]

/-- The degree-k sum of squared minors, including degrees larger than n. -/
theorem cauchy_binet_minors (T : Sq n) (k : ℕ) :
    (det (1 + (X : ℂ[X]) • (Tᴴ * T).map C)).coeff k =
      ↑(∑ R ∈ univ.powersetCard k, ∑ S ∈ univ.powersetCard k, ‖minorVec T S R‖ ^ 2) := by
  rw [coeff_det_one_add_X_smul_eq_sum_minors, Complex.ofReal_sum]
  refine sum_congr rfl fun R hR => ?_
  rw [gram_principal_minor, (mem_powersetCard.mp hR).2, Complex.ofReal_sum]

/-! ## The Plücker coordinates of the graph -/

private lemma split_card (I : SubsetIdx n) : I.card + Iᶜ.card = n := by
  simp

def concatIdx (I : SubsetIdx n) : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (split_card I))

def splitCols (I : SubsetIdx n) : Fin I.card ⊕ Fin Iᶜ.card ≃ Fin n :=
  (Equiv.sumCongr (I.orderIsoOfFin rfl).toEquiv
    ((Iᶜ.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight (fun _ => mem_compl)))).trans (Equiv.sumCompl (· ∈ I))

def shuffle (I : SubsetIdx n) : Equiv.Perm (Fin n) :=
  (concatIdx I).symm.trans (splitCols I)

def shuffleSign (I : SubsetIdx n) : ℂ := ((Equiv.Perm.sign (shuffle I) : ℤ) : ℂ)

lemma shuffleSign_cases (I : SubsetIdx n) : shuffleSign I = 1 ∨ shuffleSign I = -1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (shuffle I)) with h | h <;>
    simp [shuffleSign, h]

/-- Pullback of the selected rows of the stacked matrix [1; T] in wedge order. -/
def graphPullback (T : Sq n) (I J : SubsetIdx n) (h : I.card + J.card = n) : Sq n :=
  let hj : J.card = Iᶜ.card := by have := split_card I; omega
  (fromRows ((1 : Sq n).submatrix (I.orderEmbOfFin rfl) id)
    (T.submatrix (J.orderEmbOfFin hj) id)).submatrix (concatIdx I).symm id

/-- The coefficient of the pullback of dz_I ∧ dw_J, extended by zero outside degree n. -/
def graphEntry (T : Sq n) (I J : SubsetIdx n) : ℂ :=
  shuffleSign I * minorVec T J Iᶜ

lemma graphEntry_zero (T : Sq n) {I J : SubsetIdx n} (h : I.card + J.card ≠ n) :
    graphEntry T I J = 0 := by
  have h' : J.card ≠ Iᶜ.card := by have := split_card I; omega
  simp [graphEntry, minorVec, h']

theorem graph_exterior_vector_minors (T : Sq n) (I J : SubsetIdx n)
    (h : I.card + J.card = n) :
    (graphPullback T I J h).det = graphEntry T I J := by
  have hj : J.card = Iᶜ.card := by have := split_card I; omega
  let e := concatIdx I
  let A := graphPullback T I J h
  let B := T.submatrix (J.orderEmbOfFin hj) (I.orderEmbOfFin rfl)
  let D := T.submatrix (J.orderEmbOfFin hj) (Iᶜ.orderEmbOfFin rfl)
  have hb : (A.submatrix id (shuffle I)).submatrix e e = fromBlocks 1 0 B D := by
    have he (x) : shuffle I (e x) = splitCols I x := by
      change splitCols I (e.symm (e x)) = _
      rw [e.symm_apply_apply]
    ext (i | i) (j | j) : 1 <;>
      simp only [submatrix_apply, he, id_eq, A, graphPullback, show concatIdx I = e from rfl,
        Equiv.symm_apply_apply]
    · change (1 : Sq n) (I.orderEmbOfFin rfl i) (I.orderEmbOfFin rfl j) =
        (1 : Matrix (Fin I.card) _ ℂ) i j
      simp [one_apply]
    · change (1 : Sq n) (I.orderEmbOfFin rfl i) (Iᶜ.orderEmbOfFin rfl j) = 0
      apply one_apply_ne
      intro h'
      exact (mem_compl.mp (Iᶜ.orderEmbOfFin_mem rfl j)) (h' ▸ I.orderEmbOfFin_mem rfl i)
    · rfl
    · rfl
  have hd := congrArg Matrix.det hb
  rw [det_submatrix_equiv_self, det_permute', det_fromBlocks_zero₁₂, det_one, one_mul] at hd
  change shuffleSign I * A.det = D.det at hd
  rw [graphEntry, minorVec_eq T hj rfl]
  change A.det = shuffleSign I * D.det
  rw [← hd]
  rcases shuffleSign_cases I with hs | hs <;> simp [hs]

/-- Increasing holomorphic coordinate covectors on the ambient product,
with all dz slots preceding the dw slots. -/
def selectedForms (I J : SubsetIdx n) (h : I.card + J.card = n) :
    Fin n → Module.Dual ℂ (Fin n ⊕ Fin n → ℂ) :=
  let hj : J.card = Iᶜ.card := by have := split_card I; omega
  fun r => Sum.elim
    (fun i => LinearMap.proj (.inl (I.orderEmbOfFin rfl i)))
    (fun j => LinearMap.proj (.inr (J.orderEmbOfFin hj j)))
    ((concatIdx I).symm r)

def graphFrame (T : Sq n) (j : Fin n) : Fin n ⊕ Fin n → ℂ :=
  Sum.elim (fun i => (1 : Sq n) i j) (fun i => T i j)

/-- The determinant formula as an actual exterior-power pairing. -/
theorem graph_wedge_pairing (T : Sq n) (I J : SubsetIdx n) (h : I.card + J.card = n) :
    pairingDual ℂ _ n (ιMulti ℂ n (selectedForms I J h)) (ιMulti ℂ n (graphFrame T)) =
      graphEntry T I J := by
  rw [pairingDual_ιMulti_ιMulti, ← graph_exterior_vector_minors T I J h, ← det_transpose]
  congr 1
  ext i j : 1
  obtain ⟨r, rfl⟩ := (concatIdx I).surjective i
  cases r <;> simp [selectedForms, graphFrame, graphPullback]
  rfl

lemma norm_graphEntry (T : Sq n) (I J : SubsetIdx n) :
    ‖graphEntry T I J‖ = ‖minorVec T J Iᶜ‖ := by
  rcases shuffleSign_cases I with hs | hs <;> simp [graphEntry, hs]

private lemma all_principal (M : Sq n) :
    (1 + M).det = ∑ R : SubsetIdx n,
      (M.submatrix (Subtype.val : R → Fin n) Subtype.val).det := by
  rw [add_comm]
  change detRowAlternating (M.row + (1 : Sq n).row) = _
  rw [AlternatingMap.map_add_univ]
  exact sum_congr rfl fun s _ => det_piecewise_one_eq_submatrix_det M s

/-- Total squared graph norm. The ambient sums are zero-extended. -/
theorem graph_norm_sq_eq_det (T : Sq n) :
    (∑ I : SubsetIdx n, ∑ J : SubsetIdx n, ‖graphEntry T I J‖ ^ 2) =
      (1 + Tᴴ * T).det.re := by
  rw [all_principal, Complex.re_sum]
  let c : SubsetIdx n ≃ SubsetIdx n := ⟨Compl.compl, Compl.compl, compl_compl, compl_compl⟩
  refine Fintype.sum_equiv c _ _ fun I => ?_
  rw [gram_principal_minor, Complex.re_sum]
  simp only [c, Equiv.coe_fn_mk, Complex.ofReal_re, norm_graphEntry]
  symm
  refine sum_subset (subset_univ _) fun J _ hj => ?_
  have h : J.card ≠ Iᶜ.card := fun he => hj (mem_powersetCard.mpr ⟨subset_univ _, he⟩)
  simp [minorVec, h]

/-- The degree-n summation convention with no zero padding. -/
theorem graph_norm_sq_degree (T : Sq n) :
    (∑ p ∈ (univ : Finset (SubsetIdx n × SubsetIdx n)).filter
        (fun p => p.1.card + p.2.card = n), ‖graphEntry T p.1 p.2‖ ^ 2) =
      (1 + Tᴴ * T).det.re := by
  rw [sum_subset (filter_subset _ _) (by
    intro p hp h
    have he : p.1.card + p.2.card ≠ n := fun e => h (mem_filter.mpr ⟨hp, e⟩)
    simp [graphEntry_zero T he]), Fintype.sum_prod_type]
  exact graph_norm_sq_eq_det T

/-! ## Singular-value bounds, with rigidity -/

private def eigen (T : Sq n) := (isHermitian_conjTranspose_mul_self T).eigenvalues

private lemma eigen_nn (T : Sq n) (j : Fin n) : 0 ≤ eigen T j :=
  eigenvalues_conjTranspose_mul_self_nonneg T j

private lemma gram_prod (T : Sq n) : ∏ j, eigen T j = ‖T.det‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, Complex.sq_norm, ← Complex.mul_conj, mul_comm,
    ← Complex.star_def, ← det_conjTranspose, ← det_mul]
  exact (isHermitian_conjTranspose_mul_self T).det_eq_prod_eigenvalues.symm

private lemma gram_shift_prod (T : Sq n) :
    (1 + Tᴴ * T).det = ↑(∏ j, (1 + eigen T j)) := by
  let U := (isHermitian_conjTranspose_mul_self T).eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℂ (Sq n) U
  let D := diagonal (fun j => (eigen T j : ℂ))
  have hs : 1 + Tᴴ * T = F (1 + D) := by
    rw [map_add, map_one]
    exact congrArg (1 + ·) (isHermitian_conjTranspose_mul_self T).spectral_theorem
  rw [hs, show F (1 + D) = U.val * (1 + D) * star U.val from rfl, det_mul_comm,
    ← mul_assoc, U.property.1, one_mul]
  unfold D
  rw [← diagonal_one, diagonal_add, det_diagonal, Complex.ofReal_prod]
  simp

theorem det_one_add_gram_pos (T : Sq n) : 0 < (1 + Tᴴ * T).det.re := by
  rw [gram_shift_prod, Complex.ofReal_re]
  exact prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (eigen_nn T i)

theorem graph_norm_sq_pos (T : Sq n) :
    0 < ∑ I : SubsetIdx n, ∑ J : SubsetIdx n, ‖graphEntry T I J‖ ^ 2 := by
  rw [graph_norm_sq_eq_det]
  exact det_one_add_gram_pos T

private lemma twice_prod (T : Sq n) :
    2 ^ n * ‖T.det‖ = ∏ i, 2 * Real.sqrt (eigen T i) := by
  rw [prod_mul_distrib, ← Real.sqrt_prod _ (fun i _ => eigen_nn T i), gram_prod,
    Real.sqrt_sq (norm_nonneg _)]
  simp

private lemma factor_le (T : Sq n) (i : Fin n) :
    2 * Real.sqrt (eigen T i) ≤ 1 + eigen T i := by
  nlinarith [sq_nonneg (Real.sqrt (eigen T i) - 1), Real.sq_sqrt (eigen_nn T i)]

theorem det_one_add_gram_ge_two_pow (T : Sq n) :
    2 ^ n * ‖T.det‖ ≤ (1 + Tᴴ * T).det.re := by
  rw [twice_prod, gram_shift_prod, Complex.ofReal_re]
  exact prod_le_prod₀ (fun i _ => by positivity) fun i _ => factor_le T i

theorem det_one_add_gram_eq_iff (T : Sq n) :
    2 ^ n * ‖T.det‖ = (1 + Tᴴ * T).det.re ↔ T ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  constructor
  · intro he
    have hT : T.det ≠ 0 := by
      intro hz
      rw [hz, norm_zero, mul_zero] at he
      exact (det_one_add_gram_pos T).ne he
    rw [twice_prod, gram_shift_prod, Complex.ofReal_re] at he
    have hp (i : Fin n) : 0 < eigen T i := by
      refine lt_of_le_of_ne (eigen_nn T i) fun h => ?_
      have hz := prod_eq_zero (mem_univ i) (f := eigen T) h.symm
      rw [gram_prod] at hz
      exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hT)) hz
    have h1 (i : Fin n) : eigen T i = 1 := by
      have hi : 2 * Real.sqrt (eigen T i) = 1 + eigen T i := by
        by_contra h
        exact (ne_of_lt (prod_lt_prod₀
          (fun j _ => mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr (hp j)))
          (fun j _ => factor_le T j) ⟨i, mem_univ _, lt_of_le_of_ne (factor_le T i) h⟩)) he
      have hsq := Real.sq_sqrt (eigen_nn T i)
      nlinarith [sq_nonneg (eigen T i - 1), congrArg (fun z : ℝ => z ^ 2) hi]
    have hd : diagonal (RCLike.ofReal ∘ (isHermitian_conjTranspose_mul_self T).eigenvalues)
        = (1 : Sq n) := by
      change diagonal (fun j => (eigen T j : ℂ)) = _
      simp [h1]
    exact (isHermitian_conjTranspose_mul_self T).spectral_theorem.trans (by rw [hd, map_one])
  · intro h
    have he : ‖T.det‖ ^ 2 = 1 := by
      apply Complex.ofReal_injective
      rw [← gram_prod, Complex.ofReal_prod, Complex.ofReal_one]
      exact (isHermitian_conjTranspose_mul_self T).det_eq_prod_eigenvalues.symm.trans
        (by rw [h, det_one])
    rw [h, show ‖T.det‖ = 1 by nlinarith [norm_nonneg T.det], mul_one,
      show (1 : Sq n) + 1 = (2 : ℂ) • (1 : Sq n) by rw [two_smul], det_smul]
    simp only [det_one, mul_one, Fintype.card_fin]
    exact (congrArg Complex.re (show (2 : ℂ) ^ n = ↑((2 : ℝ) ^ n) by simp)).symm

/-- The determinant-modulus-one case, in graph coordinates. -/
theorem unit_det_graph_norm (T : Sq n) (h : ‖T.det‖ = 1) :
    2 ^ n ≤ (∑ I : SubsetIdx n, ∑ J : SubsetIdx n, ‖graphEntry T I J‖ ^ 2) ∧
    (2 ^ n = (∑ I : SubsetIdx n, ∑ J : SubsetIdx n, ‖graphEntry T I J‖ ^ 2) ↔
      Tᴴ * T = 1) := by
  rw [graph_norm_sq_eq_det]
  have he := det_one_add_gram_eq_iff T
  rw [h, mul_one, mem_unitaryGroup_iff', star_eq_conjTranspose] at he
  exact ⟨by simpa [h] using det_one_add_gram_ge_two_pow T, he⟩

theorem diagonal_graph_degree (n : ℕ) :
    frameDegree (diagonalFrame n) =
      (∑ I : SubsetIdx n, ∑ J : SubsetIdx n, ‖graphEntry (1 : Sq n) I J‖ ^ 2) *
        n.factorial := by
  rw [frameDegree_diagonalFrame, graph_norm_sq_eq_det]
  have he := (det_one_add_gram_eq_iff (1 : Sq n)).mpr (by simp)
  simpa using congrArg (· * (n.factorial : ℝ)) he

/-! ## Fourth roots and the determinant-one diagonal torus -/

abbrev Mu4 := ↥(rootsOfUnity 4 ℂ)

def phase : Mu4 →* ℂ := (Units.coeHom ℂ).comp (rootsOfUnity 4 ℂ).subtype

theorem mu4_cases (u : Mu4) :
    phase u = 1 ∨ phase u = Complex.I ∨ phase u = -1 ∨ phase u = -Complex.I := by
  have h : phase u ^ 4 = 1 := (mem_rootsOfUnity' 4 u.val).mp u.property
  obtain ⟨k, hk, he⟩ := Complex.isPrimitiveRoot_I.eq_pow_of_pow_eq_one h
  interval_cases k <;> simp_all [pow_succ, Complex.I_mul_I]

lemma phase_conj (u : Mu4) : phase u * conj (phase u) = 1 := by
  rcases mu4_cases u with h | h | h | h <;> simp [h]

def mu4Equiv : Multiplicative (ZMod 4) ≃* Mu4 := by
  let h := Complex.isPrimitiveRoot_I.isUnit_unit (by decide)
  exact (h.zmodEquivZPowers.toMultiplicative).trans
    (MulEquiv.subgroupCongr h.zpowers_eq)

def diagonalTorus (n : ℕ) : Subgroup (Fin n → Mu4) where
  carrier := {d | ∏ i, d i = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ∏ i, a i * b i = 1
    rw [prod_mul_distrib, show ∏ i, a i = 1 from ha, show ∏ i, b i = 1 from hb, mul_one]
  inv_mem' := by
    intro a ha
    change ∏ i, (a i)⁻¹ = 1
    rw [prod_inv_distrib, show ∏ i, a i = 1 from ha, inv_one]

abbrev Torus (n : ℕ) := ↥(diagonalTorus n)

noncomputable instance torusFintype (n : ℕ) : Fintype (Torus n) := Fintype.ofFinite _

/-- The omitted phase is forced by the determinant. -/
def torusEquiv (m : ℕ) : Torus (m + 1) ≃* (Fin m → Multiplicative (ZMod 4)) where
  toFun d i := mu4Equiv.symm (d.val i.succ)
  invFun a := ⟨Fin.cons (∏ i, mu4Equiv (a i))⁻¹ (fun i => mu4Equiv (a i)), by
    change ∏ i, Fin.cons _ _ i = (1 : Mu4)
    rw [Fin.prod_univ_succ]
    simp⟩
  left_inv d := by
    apply Subtype.ext
    funext i
    have h : ∏ i, d.val i = 1 := d.property
    rw [Fin.prod_univ_succ] at h
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [eq_inv_of_mul_eq_one_left h]
    · simp
  right_inv a := by funext i; simp
  map_mul' a b := by funext i; simp

theorem torus_card (m : ℕ) : Fintype.card (Torus (m + 1)) = 4 ^ m := by
  rw [Fintype.card_congr (torusEquiv m).toEquiv]
  simp [ZMod.card]

def diagRep (n : ℕ) : Torus n →* Sq n where
  toFun d := diagonal fun i => phase (d.val i)
  map_one' := by simp
  map_mul' a b := by simp [diagonal_mul_diagonal]

lemma diagRep_det (d : Torus n) : (diagRep n d).det = 1 := by
  change (diagonal fun i => phase (d.val i)).det = _
  rw [det_diagonal, ← map_prod, show ∏ i, d.val i = 1 from d.property, map_one]

def weight (d : Torus n) (S : SubsetIdx n) := phase (∏ i ∈ S, d.val i)

lemma weight_conj (d : Torus n) (S : SubsetIdx n) :
    weight d S * conj (weight d S) = 1 := phase_conj _

lemma weight_compl (d : Torus n) (I : SubsetIdx n) :
    weight d⁻¹ Iᶜ = weight d I := by
  have h : (∏ i ∈ I, d.val i) * ∏ i ∈ Iᶜ, d.val i = 1 :=
    (prod_mul_prod_compl I d.val).trans d.property
  change phase (∏ i ∈ Iᶜ, (d.val i)⁻¹) = _
  rw [prod_inv_distrib, ← eq_inv_of_mul_eq_one_left h]
  rfl

private lemma ordered_prod (S : SubsetIdx n) (hs : S.card = k) (d : Torus n) :
    ∏ i, phase (d.val (S.orderEmbOfFin hs i)) = weight d S := by
  rw [weight, map_prod]
  conv_rhs => rw [← S.image_orderEmbOfFin_univ hs, prod_image (S.orderEmbOfFin hs).injective.injOn]

lemma minorVec_diag (T : Sq n) (g h : Torus n) (S R : SubsetIdx n) :
    minorVec (diagRep n g * T * diagRep n h) S R =
      weight g S * weight h R * minorVec T S R := by
  by_cases e : S.card = R.card
  · let a := S.orderEmbOfFin e
    let b := R.orderEmbOfFin rfl
    let M := T.submatrix a b
    let N := Matrix.of fun i j => phase (h.val (b j)) * M i j
    have he : (diagRep n g * T * diagRep n h).submatrix a b =
        Matrix.of fun i j => phase (g.val (a i)) * N i j := by
      ext i j : 1
      simp [diagRep, N, M]
      ring
    rw [minorVec_eq _ e rfl, minorVec_eq T e rfl, he, det_mul_column,
      show N.det = _ from det_mul_row (fun j => phase (h.val (b j))) M,
      ordered_prod S e, ordered_prod R rfl, mul_assoc]
  · simp [minorVec, e]

/-- In g T h⁻¹ the J rows contribute g, and the complementary columns
contribute h⁻¹, or equivalently the I character of h. -/
theorem graphEntry_diag (T : Sq n) (g h : Torus n) (I J : SubsetIdx n) :
    graphEntry (diagRep n g * T * diagRep n h⁻¹) I J =
      weight g J * weight h I * graphEntry T I J := by
  rw [graphEntry, minorVec_diag, weight_compl, graphEntry]
  ring

/-- A row permutation with fourth-root multipliers, specified by its action on
all matrices (taking B = 1 recovers its entries). -/
def IsMonomial (A : Sq n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Mu4),
    ∀ (B : Sq n) i j, (A * B) i j = phase (d i) * B (σ i) j

theorem isMonomial_iff (A : Sq n) : IsMonomial A ↔
    ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Mu4),
      ∀ i j, A i j = if σ i = j then phase (d i) else 0 := by
  constructor
  · rintro ⟨σ, d, h⟩
    exact ⟨σ, d, fun i j => by simpa [one_apply] using h 1 i j⟩
  · rintro ⟨σ, d, h⟩
    exact ⟨σ, d, fun B i j => by simp [Matrix.mul_apply, h, ite_mul]⟩

/-- The actual matrix group Mon_n(μ₄) ∩ SL_n. -/
def monomialSL (n : ℕ) : Subgroup (Sq n)ˣ where
  carrier := {A | A.val.det = 1 ∧ IsMonomial A.val}
  one_mem' := ⟨det_one, Equiv.refl _, fun _ => 1, by intros; simp⟩
  mul_mem' := by
    rintro A B ⟨ha, σ, d, hd⟩ ⟨hb, τ, e, he⟩
    refine ⟨by simp [det_mul, ha, hb], σ.trans τ, fun i => d i * e (σ i), ?_⟩
    intro X i j
    rw [Units.val_mul, mul_assoc, hd, he, map_mul, mul_assoc]
    rfl
  inv_mem' := by
    rintro A ⟨ha, σ, d, hd⟩
    refine ⟨?_, σ.symm, fun i => (d (σ.symm i))⁻¹, ?_⟩
    · have he := congrArg det A.val_inv
      rw [det_mul, ha, one_mul, det_one] at he
      exact he
    · intro X i j
      have he := hd (A.inv * X) (σ.symm i) j
      rw [← mul_assoc, A.val_inv, one_mul, σ.apply_symm_apply] at he
      change (A.inv * X) i j = _
      rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

abbrev MonSL (n : ℕ) := ↥(monomialSL n)

noncomputable instance monFintype (n : ℕ) : Fintype (MonSL n) := by
  let f (A : MonSL n) := (A.property.2.choose, A.property.2.choose_spec.choose)
  have hf : Function.Injective f := by
    intro A B h
    have ha := A.property.2.choose_spec.choose_spec
    have hb := B.property.2.choose_spec.choose_spec
    apply Subtype.ext
    apply Units.ext
    ext i j : 1
    have hv := (ha 1 i j).trans (by
      change phase ((f A).2 i) * (1 : Sq n) ((f A).1 i) j = (B.val.val * 1) i j
      rw [h]
      exact (hb 1 i j).symm)
    simpa using hv
  letI : Fintype Mu4 := Fintype.ofFinite _
  exact Fintype.ofInjective f hf

def monRep (n : ℕ) : MonSL n →* Sq n := (Units.coeHom _).comp (monomialSL n).subtype

theorem diag_in_monomial (d : Torus n) : ∃ g : MonSL n, monRep n g = diagRep n d := by
  let U : (Sq n)ˣ := ⟨diagRep n d, diagRep n d⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
  have hm : U ∈ monomialSL n := by
    refine ⟨diagRep_det d, Equiv.refl _, d.val, ?_⟩
    intro B i j
    exact diagonal_mul _ B i j
  exact ⟨⟨U, hm⟩, rfl⟩

/-! ## Character orthogonality -/

private def testPhase (i j : Fin n) : Torus n :=
  let u := Complex.isPrimitiveRoot_I.toRootsOfUnity
  ⟨fun a => (if a = i then u else 1) * (if a = j then u⁻¹ else 1), by
    change (∏ a : Fin n, (if a = i then u else 1) * (if a = j then u⁻¹ else 1)) = 1
    rw [prod_mul_distrib]
    simp⟩

private lemma test_weight (i j : Fin n) (S : SubsetIdx n) :
    weight (testPhase i j) S =
      (if i ∈ S then Complex.I else 1) * (if j ∈ S then -Complex.I else 1) := by
  let u := Complex.isPrimitiveRoot_I.toRootsOfUnity
  have hu : phase u = Complex.I := rfl
  have hv : phase u⁻¹ = -Complex.I := by
    have hx : phase u * phase u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [hu] at hx
    exact mul_left_cancel₀ Complex.I_ne_zero (hx.trans (by simp))
  change phase (∏ a ∈ S, (if a = i then u else 1) * (if a = j then u⁻¹ else 1)) = _
  rw [prod_mul_distrib, prod_ite_eq' S i (fun _ => u), prod_ite_eq' S j (fun _ => u⁻¹),
    map_mul]
  simp [apply_ite phase, hu, hv]

private lemma extreme_of_weight_eq {A B : SubsetIdx n}
    (h : ∀ d : Torus n, weight d A = weight d B) (hAB : ¬ A ⊆ B) :
    A = univ ∧ B = ∅ := by
  obtain ⟨i, hi, hi'⟩ := not_subset.mp hAB
  have hall (j : Fin n) : j ∈ A ∧ j ∉ B := by
    have he := h (testPhase i j)
    rw [test_weight, test_weight, ite_eq_left hi, ite_eq_right hi'] at he
    by_cases ha : j ∈ A <;> by_cases hb : j ∈ B <;>
      (try norm_num [ha, hb, Complex.ext_iff] at he)
    simp [ha, hb]
  exact ⟨eq_univ_of_forall fun j => (hall j).1, eq_empty_iff_forall_notMem.mpr
    fun j => (hall j).2⟩

theorem weight_eq_iff (A B : SubsetIdx n) :
    (∀ d : Torus n, weight d A = weight d B) ↔
      A = B ∨ (A = univ ∧ B = ∅) ∨ (A = ∅ ∧ B = univ) := by
  constructor
  · intro h
    by_cases hab : A ⊆ B
    · by_cases hba : B ⊆ A
      · exact Or.inl (Subset.antisymm hab hba)
      · exact Or.inr (Or.inr (extreme_of_weight_eq (fun d => (h d).symm) hba).symm)
    · exact Or.inr (Or.inl (extreme_of_weight_eq h hab))
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) d <;>
      simp [weight, show ∏ i, d.val i = 1 from d.property]

/-- The support allowed by the two independent phase actions. -/
def Survives (I J I' J' : SubsetIdx n) : Prop :=
  (I = I' ∧ J = J') ∨ (I = univ ∧ J = ∅ ∧ I' = ∅ ∧ J' = univ) ∨
    (I = ∅ ∧ J = univ ∧ I' = univ ∧ J' = ∅)

private lemma compatible_indices {I J I' J' : SubsetIdx n}
    (h : I.card + J.card = n) (h' : I'.card + J'.card = n)
    (hi : ∀ d : Torus n, weight d I = weight d I')
    (hj : ∀ d : Torus n, weight d J = weight d J') :
    Survives I J I' J' := by
  have ends {A B : SubsetIdx n} (he : A.card + B.card = n) :
      (A = univ → B = ∅) ∧ (A = ∅ → B = univ) := by
    constructor
    · rintro rfl; simpa using he
    · rintro rfl
      exact eq_univ_of_card _ (by simpa using he)
  rcases (weight_eq_iff I I').mp hi with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rcases (weight_eq_iff J J').mp hj with rfl | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr ⟨(ends (add_comm _ _ |>.trans h)).1 ha, ha,
        (ends (add_comm _ _ |>.trans h')).2 hb, hb⟩)
    · exact Or.inr (Or.inl ⟨(ends (add_comm _ _ |>.trans h)).2 ha, ha,
        (ends (add_comm _ _ |>.trans h')).1 hb, hb⟩)
  · exact Or.inr (Or.inl ⟨ha, (ends h).1 ha, hb, (ends h').2 hb⟩)
  · exact Or.inr (Or.inr ⟨ha, (ends h).2 ha, hb, (ends h').1 hb⟩)

section Average
variable {H : Type} [Group H] [Fintype H]

/-- Average of the Hermitian outer product over two independent group elements. -/
def graphAverage (ρ : H →* Sq n) (T : Sq n) (I J I' J' : SubsetIdx n) : ℂ :=
  (Fintype.card (H × H) : ℂ)⁻¹ * ∑ p : H × H,
    let U := ρ p.1 * T * (ρ p.2)⁻¹
    graphEntry U I J * conj (graphEntry U I' J')

omit [Fintype H] in
private lemma rep_inv (ρ : H →* Sq n) (a : H) : (ρ a)⁻¹ = ρ a⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])

private lemma average_translate (ρ : H →* Sq n)
    (inc : ∀ d : Torus n, ∃ g, ρ g = diagRep n d)
    (T : Sq n) (I J I' J' : SubsetIdx n) (g h : Torus n) :
    graphAverage ρ T I J I' J' =
      (weight g J * weight h I * conj (weight g J' * weight h I')) *
        graphAverage ρ T I J I' J' := by
  obtain ⟨a, ha⟩ := inc g
  obtain ⟨b, hb⟩ := inc h
  unfold graphAverage
  rw [← mul_assoc, mul_comm _ ((Fintype.card (H × H) : ℂ)⁻¹), mul_assoc]
  congr 1
  rw [mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (a, b)) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.coe_mulLeft, Prod.mk_mul_mk]
  rw [map_mul ρ a x, map_mul ρ b y, ha, hb, Matrix.mul_inv_rev, rep_inv (diagRep n) h,
    show diagRep n g * ρ x * T * ((ρ y)⁻¹ * diagRep n h⁻¹) =
      diagRep n g * (ρ x * T * (ρ y)⁻¹) * diagRep n h⁻¹ by simp only [mul_assoc],
    graphEntry_diag, graphEntry_diag]
  simp only [map_mul]
  ring

private lemma equal_weight {z w a : ℂ} (hw : w * conj w = 1) (ha : a ≠ 0)
    (he : a = z * conj w * a) : z = w := by
  have he' : z * conj w = 1 := mul_right_cancel₀ ha (he.symm.trans (one_mul a).symm)
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hw) (he'.trans hw.symm)

theorem averaging_of_diagonal_subgroup (ρ : H →* Sq n)
    (inc : ∀ d : Torus n, ∃ g, ρ g = diagRep n d)
    (T : Sq n) (I J I' J' : SubsetIdx n) (hs : ¬ Survives I J I' J') :
    graphAverage ρ T I J I' J' = 0 := by
  by_cases h : I.card + J.card = n
  · by_cases h' : I'.card + J'.card = n
    · by_contra hn
      apply hs
      have one (S : SubsetIdx n) : weight 1 S = 1 := by simp [weight]
      refine compatible_indices h h' (fun d => equal_weight (weight_conj d I') hn ?_)
        (fun d => equal_weight (weight_conj d J') hn ?_)
      · simpa only [one, one_mul] using average_translate ρ inc T I J I' J' 1 d
      · simpa only [one, mul_one] using average_translate ρ inc T I J I' J' d 1
    · simp [graphAverage, graphEntry_zero _ h']
  · simp [graphAverage, graphEntry_zero _ h]

end Average

theorem diagonal_mu4_averaging (T : Sq n) (I J I' J' : SubsetIdx n)
    (hs : ¬ Survives I J I' J') : graphAverage (diagRep n) T I J I' J' = 0 :=
  averaging_of_diagonal_subgroup _ (fun d => ⟨d, rfl⟩) T I J I' J' hs

theorem monomial_sl_mu4_averaging (T : Sq n) (I J I' J' : SubsetIdx n)
    (hs : ¬ Survives I J I' J') : graphAverage (monRep n) T I J I' J' = 0 :=
  averaging_of_diagonal_subgroup _ diag_in_monomial T I J I' J' hs

theorem averaging_three (T : Sq 3) (I J I' J' : SubsetIdx 3) (hs : ¬ Survives I J I' J') :
    graphAverage (diagRep 3) T I J I' J' = 0 ∧ graphAverage (monRep 3) T I J I' J' = 0 :=
  ⟨diagonal_mu4_averaging T I J I' J' hs, monomial_sl_mu4_averaging T I J I' J' hs⟩

theorem averaging_four (T : Sq 4) (I J I' J' : SubsetIdx 4) (hs : ¬ Survives I J I' J') :
    graphAverage (diagRep 4) T I J I' J' = 0 ∧ graphAverage (monRep 4) T I J I' J' = 0 :=
  ⟨diagonal_mu4_averaging T I J I' J' hs, monomial_sl_mu4_averaging T I J I' J' hs⟩

/-! ## The two pure graph coordinates -/

private lemma sign_end (S : SubsetIdx n) (hs : S = univ ∨ S = ∅) :
    shuffleSign S = 1 := by
  have h : shuffle S = 1 := by
    apply Equiv.ext
    intro i
    obtain ⟨x, rfl⟩ := (concatIdx S).surjective i
    change splitCols S ((concatIdx S).symm (concatIdx S x)) = concatIdx S x
    rw [Equiv.symm_apply_apply]
    cases x with
    | inl i =>
      change S.orderEmbOfFin rfl i = _
      have hu : S = univ := hs.resolve_right (by
        intro h; have := i.isLt; simp [h] at this)
      exact (congrFun (orderEmbOfFin_unique (s := S) rfl
        (f := fun j => concatIdx S (.inl j)) (fun _ => by simp [hu])
        (by intro a b hab; exact hab)) i).symm
    | inr i =>
      change Sᶜ.orderEmbOfFin rfl i = _
      have he : S = ∅ := hs.resolve_left (by
        intro h; have := i.isLt; simp [h] at this)
      exact (congrFun (orderEmbOfFin_unique (s := Sᶜ) rfl
        (f := fun j => concatIdx S (.inr j)) (fun _ => by simp [he])
        (by
          intro a b hab
          change (concatIdx S (.inr a)).val < (concatIdx S (.inr b)).val
          simpa [concatIdx] using (show a.val < b.val from hab))) i).symm
  simp [shuffleSign, h]

@[simp] lemma graphEntry_alpha (T : Sq n) : graphEntry T univ ∅ = 1 := by
  rw [graphEntry, sign_end _ (Or.inl rfl), compl_univ, one_mul,
    minorVec_eq T (card_empty) (card_empty), det_fin_zero]

@[simp] lemma graphEntry_beta (T : Sq n) : graphEntry T ∅ univ = T.det := by
  have hc : (univ : SubsetIdx n).card = n := by simp
  have he : ⇑((univ : SubsetIdx n).orderEmbOfFin hc) = id :=
    (orderEmbOfFin_unique hc (fun _ => mem_univ _) strictMono_id).symm
  rw [graphEntry, sign_end _ (Or.inr rfl), compl_empty, one_mul, minorVec_eq T hc hc, he]
  rfl

theorem average_pure_pair {H : Type} [Group H] [Fintype H] (ρ : H →* Sq n)
    (hρ : ∀ a, (ρ a).det = 1) (T : Sq n) :
    graphAverage ρ T univ ∅ ∅ univ = conj T.det ∧
    graphAverage ρ T ∅ univ univ ∅ = T.det := by
  simp [graphAverage, det_mul, rep_inv, hρ, nsmul_eq_mul, ← mul_assoc]

theorem average_monomial_ends (T : Sq n) :
    graphAverage (monRep n) T univ ∅ ∅ univ = conj T.det ∧
    graphAverage (monRep n) T ∅ univ univ ∅ = T.det :=
  average_pure_pair _ (fun g => g.property.1) T

theorem average_diagonal_ends (T : Sq n) :
    graphAverage (diagRep n) T univ ∅ ∅ univ = conj T.det ∧
    graphAverage (diagRep n) T ∅ univ univ ∅ = T.det :=
  average_pure_pair _ diagRep_det T

/-! ## Rational Weil coordinates in the split marking

In the uniform Gaussian marking, the first real axis in each coordinate is dx
and its image under iAct is dy on X and -dy on Y. Thus the product of
dx + i (iAct dx) is α ∧ β̄. We construct its real and imaginary parts over
ℚ using the rational projector, and verify the two complexification formulas.
-/

open HodgeBlocks
open scoped TensorProduct

/-- In product coordinates the split i action is conjugated to the uniform
one by the CM marking. -/
def splitI (n : ℕ) := (marking n).comp ((iAct n).comp (marking n))

theorem splitI_apply (v : W1 n) (j : Fin n) :
    splitI n v (idxEquiv n (.inl j)) = iAct n v (idxEquiv n (.inl j)) ∧
    splitI n v (idxEquiv n (.inr j)) = -(iAct n v (idxEquiv n (.inr j))) := by
  simp [splitI, marking, iAct]

def axisFrame (n : ℕ) (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) : W1 n :=
  Pi.single i (if i ∈ S then (0, 1) else (1, 0))

def axisWedge (n : ℕ) (S : Finset (Fin (2 * n))) : Middle n :=
  ιMulti ℚ (2 * n) (axisFrame n S)

def realAxis (n : ℕ) (i : Fin (2 * n)) : VC n :=
  (1 : ℂ) ⊗ₜ[ℚ] axisFrame n ∅ i

def dzSplit (n : ℕ) (i : Fin (2 * n)) : VC n :=
  realAxis n i + Complex.I • J n (realAxis n i)

def dbarSplit (n : ℕ) (i : Fin (2 * n)) : VC n :=
  realAxis n i - Complex.I • J n (realAxis n i)

def weilW (n : ℕ) : MiddleC n := ιMulti ℂ (2 * n) (dzSplit n)
def weilWbar (n : ℕ) : MiddleC n := ιMulti ℂ (2 * n) (dbarSplit n)

private lemma J_sq_axis (i : Fin (2 * n)) :
    J n (J n (realAxis n i)) = -realAxis n i := by
  have hv (v : W1 n) : iAct n (iAct n v) = -v := by funext j; ext <;> simp [iAct]
  rw [realAxis, Proofs.CMDegrees.CM_G4a.J, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hv,
    TensorProduct.tmul_neg]

lemma split_eigen (i : Fin (2 * n)) :
    dbarSplit n i ∈ Vplus n ∧ dzSplit n i ∈ Vminus n := by
  constructor
  · rw [Vplus, Module.End.mem_eigenspace_iff, dbarSplit, map_sub, map_smul, J_sq_axis,
      smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]
    abel
  · rw [Vminus, Module.End.mem_eigenspace_iff, dzSplit, map_add, map_smul, J_sq_axis,
      neg_smul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, smul_neg]
    abel

theorem split_top_lines (n : ℕ) :
    weilW n ∈ topLine (Vminus n) ∧ weilWbar n ∈ topLine (Vplus n) := by
  constructor
  · refine ⟨ιMulti ℂ (2 * n) (fun i => ⟨dzSplit n i, (split_eigen i).2⟩), ?_⟩
    rw [exteriorPower.map_apply_ιMulti]; rfl
  · refine ⟨ιMulti ℂ (2 * n) (fun i => ⟨dbarSplit n i, (split_eigen i).1⟩), ?_⟩
    rw [exteriorPower.map_apply_ιMulti]; rfl

private lemma project_split_sum (hn : 2 ≤ n) (u v : Fin (2 * n) → VC n)
    (hu : ∀ i, u i ∈ Vplus n) (hv : ∀ i, v i ∈ Vminus n) :
    π_C n (ιMulti ℂ (2 * n) (u + v)) = ιMulti ℂ (2 * n) u + ιMulti ℂ (2 * n) v := by
  have hne : (univ : Finset (Fin (2 * n))) ≠ ∅ := by
    intro he
    have := congrArg Finset.card he
    simp at this
    omega
  have hp : ιMulti ℂ (2 * n) u ∈ weilPlaneC n := by
    apply Submodule.mem_sup_left
    refine ⟨ιMulti ℂ (2 * n) (fun i => ⟨u i, hu i⟩), ?_⟩
    rw [exteriorPower.map_apply_ιMulti]; rfl
  have hm : ιMulti ℂ (2 * n) v ∈ weilPlaneC n := by
    apply Submodule.mem_sup_right
    refine ⟨ιMulti ℂ (2 * n) (fun i => ⟨v i, hv i⟩), ?_⟩
    rw [exteriorPower.map_apply_ιMulti]; rfl
  rw [AlternatingMap.map_add_univ, map_sum]
  rw [← sum_subset (s₁ := {univ, ∅}) (subset_univ _) (by
    intro s _ hs
    simp only [mem_insert, mem_singleton, not_or] at hs
    apply LinearMap.mem_ker.mp
    apply π_C_slots_zero s (nonempty_iff_ne_empty.mpr hs.2) hs.1
    refine Submodule.subset_span ⟨_, ?_, ?_, rfl⟩
    · intro i hi; simpa [Finset.piecewise, hi] using hu i
    · intro i hi; simpa [Finset.piecewise, hi] using hv i)]
  rw [sum_pair hne]
  simpa using congrArg₂ (· + ·) (π_C_fixes hn hp) (π_C_fixes hn hm)

def projectedAxis (n : ℕ) (S : Finset (Fin (2 * n))) : Middle n :=
  ((2 : ℚ) ^ (2 * n) / 2) • π_W n (axisWedge n S)

private lemma axis_split (S : Finset (Fin (2 * n))) (i : Fin (2 * n)) :
    (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] axisFrame n S i) =
      (if i ∈ S then Complex.I else 1) • dbarSplit n i +
      (if i ∈ S then -Complex.I else 1) • dzSplit n i := by
  by_cases hi : i ∈ S
  · have hf : axisFrame n S i = iAct n (axisFrame n ∅ i) := by
      funext j
      by_cases h : j = i <;> ext <;> simp [axisFrame, iAct, hi, h]
    rw [hf, ite_eq_left hi, ite_eq_left hi,
      show (1 : ℂ) ⊗ₜ[ℚ] iAct n (axisFrame n ∅ i) = J n (realAxis n i) from
        (LinearMap.baseChange_tmul ..).symm,
      dbarSplit, dzSplit, neg_smul, smul_add, smul_sub, smul_smul, Complex.I_mul_I,
      neg_one_smul, two_smul]
    abel
  · have hf : axisFrame n S i = axisFrame n ∅ i := by simp [axisFrame, hi]
    rw [hf, ite_eq_right hi, ite_eq_right hi, one_smul, one_smul, dzSplit, dbarSplit,
      two_smul]
    unfold realAxis
    abel

theorem complexify_projectedAxis (hn : 2 ≤ n) (S : Finset (Fin (2 * n))) :
    (2 : ℂ) • complexifyWedge (2 * n) (projectedAxis n S) =
      Complex.I ^ S.card • weilWbar n + (-Complex.I) ^ S.card • weilW n := by
  let a (i : Fin (2 * n)) := if i ∈ S then Complex.I else 1
  let b (i : Fin (2 * n)) := if i ∈ S then -Complex.I else 1
  let u := fun i => a i • dbarSplit n i
  let v := fun i => b i • dzSplit n i
  have hu (i) : u i ∈ Vplus n := Submodule.smul_mem _ _ (split_eigen i).1
  have hv (i) : v i ∈ Vminus n := Submodule.smul_mem _ _ (split_eigen i).2
  have hvv : (fun i => (2 : ℂ) • ((1 : ℂ) ⊗ₜ[ℚ] axisFrame n S i)) = u + v :=
    funext (axis_split S)
  have he := project_split_sum hn u v hu hv
  rw [← hvv, AlternatingMap.map_smul_univ] at he
  unfold u v at he
  rw [AlternatingMap.map_smul_univ, AlternatingMap.map_smul_univ] at he
  rw [projectedAxis, map_smul, ← IsScalarTower.algebraMap_smul ℂ ((2 : ℚ) ^ (2 * n) / 2),
    eq_ratCast, Rat.cast_div,
    Rat.cast_pow, Rat.cast_ofNat, smul_smul, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0),
    complexify_π_W, axisWedge, complexifyWedge_ιMulti]
  simpa [a, b, prod_ite_mem, weilWbar, weilW] using he

private def firstSlot (n : ℕ) : Finset (Fin (2 * n)) := univ.filter (fun i => i.val = 0)

private lemma firstSlot_card (hn : 2 ≤ n) : (firstSlot n).card = 1 := by
  have he : firstSlot n = {⟨0, by omega⟩} := by
    ext i
    simp [firstSlot, Fin.ext_iff]
  rw [he, card_singleton]

def weilRe (n : ℕ) : Middle n := projectedAxis n ∅
def weilIm (n : ℕ) : Middle n := projectedAxis n (firstSlot n)

theorem complexify_weilRe (hn : 2 ≤ n) :
    (2 : ℂ) • complexifyWedge (2 * n) (weilRe n) = weilWbar n + weilW n := by
  simpa [weilRe] using complexify_projectedAxis hn ∅

theorem complexify_weilIm (hn : 2 ≤ n) :
    (2 : ℂ) • complexifyWedge (2 * n) (weilIm n) =
      Complex.I • (weilWbar n - weilW n) := by
  rw [weilIm, complexify_projectedAxis hn, firstSlot_card hn, pow_one, pow_one,
    smul_sub, sub_eq_add_neg, ← neg_smul]

/-- The pure determinant evaluates a real axis at 1 and a Gaussian imaginary axis at i. -/
theorem pureEval_axis (S : Finset (Fin (2 * n))) :
    pureEval n (axisWedge n S) = Complex.I ^ S.card := by
  rw [axisWedge, pureEval_apply]
  have he : (Matrix.of fun r c => coord (axisFrame n S c r)) =
      diagonal (fun i => if i ∈ S then Complex.I else 1) := by
    ext i j : 1
    by_cases h : i = j
    · subst j; by_cases h' : i ∈ S <;> simp [axisFrame, coord, h']
    · simp [axisFrame, coord, Pi.single_apply, h]
  rw [he, det_diagonal, prod_ite_mem, univ_inter, prod_const]

def weilScale (n : ℕ) : ℂ := 2 ^ (2 * n) / 2

lemma pureEval_projectedAxis (hn : 2 ≤ n) (S : Finset (Fin (2 * n))) :
    pureEval n (projectedAxis n S) = weilScale n * Complex.I ^ S.card := by
  rw [projectedAxis, map_smul, pureEval_project hn, pureEval_axis, Algebra.smul_def]
  simp [weilScale]

theorem pureEval_weil (hn : 2 ≤ n) (a b : ℚ) :
    pureEval n (a • weilRe n + b • weilIm n) =
      weilScale n * ((a : ℂ) + b * Complex.I) := by
  rw [map_add, map_smul, map_smul, weilRe, weilIm, pureEval_projectedAxis hn,
    pureEval_projectedAxis hn, firstSlot_card hn, card_empty, pow_zero, pow_one,
    Algebra.smul_def, Algebra.smul_def, eq_ratCast, eq_ratCast]
  ring

theorem weil_independent (hn : 2 ≤ n) :
    LinearIndependent ℚ ![weilRe n, weilIm n] := by
  apply LinearIndependent.pair_iff.mpr
  intro a b h
  have he := pureEval_weil hn a b
  rw [h, map_zero] at he
  have hz : weilScale n ≠ 0 := by
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by norm_num)
  have h0 := (mul_eq_zero.mp he.symm).resolve_left hz
  simpa [Complex.ext_iff] using h0

theorem weil_span (hn : 2 ≤ n) :
    Submodule.span ℚ ({weilRe n, weilIm n} : Set (Middle n)) = weilPlane n := by
  have hm (S) : projectedAxis n S ∈ weilPlane n :=
    Submodule.smul_mem _ _ (π_W_mem hn _)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ (rfl | h)
    · exact hm ∅
    · rw [Set.mem_singleton_iff] at h
      subst h
      exact hm (firstSlot n)
  · have he : Set.range ![weilRe n, weilIm n] = {weilRe n, weilIm n} := Matrix.range_cons_cons_empty _ _ _
    rw [← he, finrank_span_eq_card (weil_independent hn), Fintype.card_fin,
      ← π_W_range hn, π_W_rank hn]

/-! ## Normalized Hermitian pairing on coordinate n-forms

A basis element of the divided polarization uses n whole coordinate pairs.
The remaining pairs give its two arguments in the normalized pairing. Index
the sum by those remaining coordinates. The two pure tests use α and β.
-/

abbrev HolIdx (n : ℕ) := ↥(Set.powersetCard (Fin (2 * n)) n)
abbrev HermMat (n : ℕ) := Matrix (HolIdx n) (HolIdx n) ℂ

def wedgeIdx (I J : SubsetIdx n) (h : I.card + J.card = n) : HolIdx n :=
  ⟨(I.disjSum J).map (idxEquiv n).toEmbedding, by simpa using h⟩

lemma wedgeIdx_eq {I J I' J' : SubsetIdx n} (h : I.card + J.card = n)
    (h' : I'.card + J'.card = n) :
    wedgeIdx I J h = wedgeIdx I' J' h' ↔ I = I' ∧ J = J' := by
  simp only [wedgeIdx, Subtype.mk.injEq, Finset.map_inj, disjSum_inj]

def alphaIdx (n : ℕ) : HolIdx n := wedgeIdx univ ∅ (by simp)
def betaIdx (n : ℕ) : HolIdx n := wedgeIdx ∅ univ (by simp)

lemma alpha_ne_beta (hn : 2 ≤ n) : alphaIdx n ≠ betaIdx n := by
  intro e
  have h := (wedgeIdx_eq _ _).mp e
  have hc := congrArg Finset.card h.1
  simp at hc
  omega

/-- Coordinate determinant pairing on the standard exterior basis. -/
def coordinatePair (s t : HolIdx n) : ℂ :=
  ιMultiDual ℂ n (Pi.basisFun ℂ (Fin (2 * n))) s
    (ιMulti_family ℂ n (Pi.basisFun ℂ (Fin (2 * n))) t)

lemma coordinatePair_eq (s t : HolIdx n) : coordinatePair s t = if s = t then 1 else 0 := by
  by_cases h : s = t
  · subst t; exact (ιMultiDual_apply_diag _ _ _ _).trans (by simp)
  · rw [ite_eq_right h]
    exact ιMultiDual_apply_nondiag _ _ _ _ _ h

/-- Write the product polarization divided power in the rational exterior
algebra. Each summand uses the whole coordinate pairs outside k. The
marking changes dy to -dy on the second factor. -/
def productPairFrame (k : HolIdx n) (r : Fin (2 * n)) : W1 n :=
  let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm 2 n) r)
  let i := k.valᶜ.orderEmbOfFin (show k.valᶜ.card = n by
    rw [card_compl, Fintype.card_fin, k.prop]; omega) p.1
  marking n (Pi.single i (if p.2 = 0 then (1, 0) else (0, 1)))

def thetaClass (n : ℕ) : Middle n :=
  ∑ k : HolIdx n, ιMulti ℚ (2 * n) (productPairFrame k)

theorem theta_projection (hn : 2 ≤ n) : π_W n (thetaClass n) = 0 := by
  rw [thetaClass, map_sum]
  apply sum_eq_zero
  intro k _
  rw [projection_zero_iff hn, pureEval_apply]
  obtain ⟨i, hi⟩ := card_pos.mp (k.prop.symm ▸ (show 0 < n by omega) : 0 < k.val.card)
  apply det_eq_zero_of_row_eq_zero i
  intro j
  have ha : k.valᶜ.card = n := by rw [card_compl, Fintype.card_fin, k.prop]; omega
  have hs (a : Fin n) : i ≠ k.valᶜ.orderEmbOfFin ha a := fun e =>
    mem_compl.mp (k.valᶜ.orderEmbOfFin_mem ha a) (e ▸ hi)
  simp only [productPairFrame, Matrix.of_apply, marking, LinearMap.coe_mk, AddHom.coe_mk]
  cases (idxEquiv n).symm i <;> simp [coord, hs]

/-- Slots are ordered in consecutive real and imaginary pairs. -/
def pairSlot (n : ℕ) : Fin (2 * n) ≃ Fin n × Fin 2 :=
  (finCongr (Nat.mul_comm 2 n)).trans finProdFinEquiv.symm

def pairIndex (k : HolIdx n) : Fin n ↪o Fin (2 * n) :=
  k.valᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, k.prop]; omega)

/-- The increasing order on the holomorphic coordinates of a test. -/
def holIndex (k : HolIdx n) : Fin n ↪o Fin (2 * n) := k.val.orderEmbOfFin k.prop

private def twoRows (m : ℕ) : Fin m ⊕ Fin m ≃ Fin m × Fin 2 where
  toFun := Sum.elim (fun i => (i, 0)) (fun i => (i, 1))
  invFun p := if p.2 = 0 then .inl p.1 else .inr p.1
  left_inv i := by cases i <;> simp
  right_inv := by
    rintro ⟨i, j⟩
    fin_cases j <;> rfl

/-- From all real followed by all imaginary axes to consecutive pairs. -/
private def weave (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  ((idxEquiv m).symm.trans (twoRows m)).trans (pairSlot m).symm

private lemma weave_left (i : Fin n) :
    (weave n (idxEquiv n (.inl i))).val = 2 * i.val := by
  simp [weave, twoRows, pairSlot]

private lemma weave_right (i : Fin n) :
    (weave n (idxEquiv n (.inr i))).val = 1 + 2 * i.val := by
  simp [weave, twoRows, pairSlot]

private def weaveSign (m : ℕ) : ℂ := ((Equiv.Perm.sign (weave m) : ℤ) : ℂ)

/-- The real axis i crosses precisely the imaginary axes j < i. -/
private lemma weave_sign_prod (m : ℕ) :
    weaveSign m = ∏ i : Fin m, (-1 : ℂ) ^ i.val := by
  let f (i j : Fin (2 * m)) : ℤˣ :=
    if i < j then (if weave m i < weave m j then 1 else -1) else 1
  have H : Equiv.Perm.sign (weave m) = ∏ i, ∏ j, f i j := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
    refine prod_congr rfl fun i _ => ?_
    simp only [f, ← prod_filter, show univ.filter (i < ·) = Ioi i by ext; simp]
  have g (i : Fin (2 * m)) : ∏ j, f i j =
      (∏ j : Fin m, f i (idxEquiv m (.inl j))) *
      ∏ j : Fin m, f i (idxEquiv m (.inr j)) := by
    rw [← (idxEquiv m).prod_comp (f i), Fintype.prod_sum_type]
  have h (i j : Fin m) :
      f (idxEquiv m (.inl i)) (idxEquiv m (.inr j)) = if j < i then -1 else 1 := by
    simp only [f, Fin.lt_def, weave_left, weave_right]
    change (if i.val < m + j.val then _ else _) = _
    split_ifs <;> first | rfl | omega
  have h' (i j : Fin m) :
      f (idxEquiv m (.inl i)) (idxEquiv m (.inl j)) = 1 ∧
      f (idxEquiv m (.inr i)) (idxEquiv m (.inl j)) = 1 ∧
      f (idxEquiv m (.inr i)) (idxEquiv m (.inr j)) = 1 := by
    simp only [f, Fin.lt_def, weave_left, weave_right]
    simp only [idxEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.val_castAdd, Fin.val_natAdd]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | rfl | omega
  have l (i : Fin m) : ∏ j, f (idxEquiv m (.inl i)) j = (-1) ^ i.val := by
    rw [g]
    simp only [fun j => (h' i j).1, prod_const_one, one_mul, h, ← prod_filter,
      show univ.filter (· < i) = Iio i by ext; simp, prod_const, Fin.card_Iio]
  have r (i : Fin m) : ∏ j, f (idxEquiv m (.inr i)) j = 1 := by
    rw [g]
    simp [fun j => (h' i j).2.1, fun j => (h' i j).2.2]
  rw [weaveSign, H, ← (idxEquiv m).prod_comp (fun i => ∏ j, f i j), Fintype.prod_sum_type]
  simp [l, r, Units.coe_prod]

private lemma weave_phase (m : ℕ) :
    Complex.I ^ (m * m) * weaveSign m = Complex.I ^ m := by
  rw [weave_sign_prod]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc, show (m + 1) * (m + 1) = m * m + 2 * m + 1 by ring,
      pow_succ, pow_add, pow_mul Complex.I 2 m, Complex.I_sq, pow_succ]
    simp only [Fin.val_castSucc, Fin.val_last]
    have hs : ((-1 : ℂ) ^ m) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [← ih]
    linear_combination Complex.I ^ (m * m) * Complex.I *
      (∏ i : Fin m, (-1 : ℂ) ^ i.val) * hs

private lemma weave_even (m : ℕ) : weaveSign (2 * m) = (-1) ^ m := by
  have h := weave_phase (2 * m)
  rw [show 2 * m * (2 * m) = 4 * (m * m) by ring, pow_mul,
    show Complex.I ^ 4 = 1 by norm_num [pow_succ, Complex.I_mul_I],
    one_pow, one_mul, pow_mul, Complex.I_sq] at h
  exact h

abbrev Axes (m : ℕ) := Fin m ⊕ Fin m

/-- Uniform Gaussian axes, grouped by real and imaginary coordinate.
The orientation comparison with the interleaved product basis is proved below. -/
def uniformRead (n : ℕ) : VC n →ₗ[ℂ] (Axes (2 * n) → ℂ) :=
  LinearMap.liftBaseChange ℂ {
    toFun := fun v => Sum.elim (fun i => ((v i).1 : ℂ)) (fun i => ((v i).2 : ℂ))
    map_add' := by intros; ext (i | i) : 1 <;> simp
    map_smul' := by intros; ext (i | i) : 1 <;> simp [Algebra.smul_def] }

@[simp] private lemma read_tmul (v : W1 n) :
    uniformRead n ((1 : ℂ) ⊗ₜ[ℚ] v) =
      Sum.elim (fun i => ((v i).1 : ℂ)) (fun i => ((v i).2 : ℂ)) := by
  rw [uniformRead, LinearMap.liftBaseChange_one_tmul]; rfl

/-- Freeze the last half of a top-degree alternating form. -/
private def freeze {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (F : V [⋀^Axes m]→ₗ[ℂ] ℂ) (u : Fin m → V) : V [⋀^Fin m]→ₗ[ℂ] ℂ where
  toFun v := F (Sum.elim v u)
  map_update_add' := by intros; simp only [Sum.elim_update_left, F.map_update_add]
  map_update_smul' := by intros; simp only [Sum.elim_update_left, F.map_update_smul]
  map_eq_zero_of_eq' := by
    intro v i j he hne
    exact F.map_eq_zero_of_eq _ (i := .inl i) (j := .inl j) he (by simpa)

/-- Integration of a middle wedge followed by the ordered frame u. -/
def wedgeVolume (u : Fin (2 * n) → VC n) : MiddleC n →ₗ[ℂ] ℂ :=
  alternatingMapLinearEquiv (freeze (detRowAlternating.compLinearMap (uniformRead n)) u)

def volumeMatrix (v u : Fin (2 * n) → VC n) : Matrix (Axes (2 * n)) (Axes (2 * n)) ℂ :=
  Matrix.of fun i => uniformRead n (Sum.elim v u i)

theorem wedgeVolume_ιMulti (v u : Fin (2 * n) → VC n) :
    wedgeVolume u (ιMulti ℂ _ v) = (volumeMatrix v u).det := by
  rw [wedgeVolume, alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private def side (i : Fin (2 * n)) : ℂ :=
  Sum.elim (fun _ => 1) (fun _ => -1) ((idxEquiv n).symm i)

/-- The product dy coordinate is reversed on Y, as in the marking. -/
def productRead (v : VC n) (p : Fin (2 * n) × Fin 2) : ℂ :=
  if p.2 = 0 then uniformRead n v (.inl p.1) else side p.1 * uniformRead n v (.inr p.1)

theorem productRead_marking (v : W1 n) (p : Fin (2 * n) × Fin 2) :
    productRead ((1 : ℂ) ⊗ₜ[ℚ] v) p =
      if p.2 = 0 then ((marking n v p.1).1 : ℂ) else ((marking n v p.1).2 : ℂ) := by
  simp only [productRead, read_tmul, Sum.elim_inl, Sum.elim_inr, side, marking,
    LinearMap.coe_mk, AddHom.coe_mk]
  cases (idxEquiv n).symm p.1 <;> simp

def axisPairs (m : ℕ) := (idxEquiv m).trans (pairSlot m)

/-- In the product basis dx₁, dy₁, …, dx₂ₙ, dy₂ₙ. The weave sign and
the n reversals of dy on Y cancel. -/
theorem wedgeVolume_product (v u : Fin (2 * n) → VC n) :
    wedgeVolume u (ιMulti ℂ _ v) =
      (Matrix.of fun i j : Axes (2 * n) =>
        productRead (Sum.elim v u i) (axisPairs (2 * n) j)).det := by
  let e := idxEquiv (2 * n)
  let p := (e.trans (weave (2 * n))).trans e.symm
  let d : Axes (2 * n) → ℂ := Sum.elim (fun _ => 1) side
  let M := Matrix.of fun i j : Axes (2 * n) =>
    productRead (Sum.elim v u i) (axisPairs (2 * n) j)
  have hd : ∏ j, d j = (-1) ^ n := by
    rw [Fintype.prod_sum_type]
    simp only [d, Sum.elim_inl, Sum.elim_inr, prod_const_one, one_mul]
    rw [← (idxEquiv n).prod_comp side, Fintype.prod_sum_type]
    simp [side]
  have hp (j) : axisPairs (2 * n) (p j) = twoRows (2 * n) j := by
    simp [axisPairs, p, e, weave]
  have hM : M.submatrix id p =
      Matrix.of fun i j => d j * volumeMatrix v u i j := by
    ext i (j | j) : 1 <;>
      simp [M, hp, d, productRead, twoRows, volumeMatrix]
  have h := congrArg Matrix.det hM
  rw [det_permute', Equiv.Perm.sign_trans_trans_symm, det_mul_row, hd] at h
  change weaveSign (2 * n) * M.det = _ at h
  rw [weave_even] at h
  rw [wedgeVolume_ιMulti]
  exact (mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0)) h).symm

/-- Product dz and its conjugate, written in uniform Gaussian coordinates. -/
def holForm (n : ℕ) (i : Fin (2 * n)) : VC n :=
  Sum.elim (fun _ => dzSplit n i) (fun _ => dbarSplit n i) ((idxEquiv n).symm i)

def antiholForm (n : ℕ) (i : Fin (2 * n)) : VC n :=
  Sum.elim (fun _ => dbarSplit n i) (fun _ => dzSplit n i) ((idxEquiv n).symm i)

def testFrame (s t : HolIdx n) (i : Fin (2 * n)) : VC n :=
  Sum.elim (holForm n ∘ holIndex s) (antiholForm n ∘ holIndex t) ((idxEquiv n).symm i)

def normalizer (n : ℕ) : ℂ := Complex.I ^ (n * n) / 2 ^ n

/-- The normalized intersection matrix on the entire rational middle exterior
power. Rows index dz_s and columns index dbar_t, linear in the first test. -/
def hermitianPairing (n : ℕ) : Middle n →ₗ[ℚ] HermMat n where
  toFun x := Matrix.of fun s t => normalizer n *
    wedgeVolume (testFrame s t) (complexifyWedge (2 * n) x)
  map_add' := by intros; ext s t : 1; simp [mul_add]
  map_smul' c x := by
    ext s t : 1
    simp only [Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply, map_smul,
      LinearMap.map_smul_of_tower, mul_smul_comm]

theorem hermitianPairing_apply (x : Middle n) (s t : HolIdx n) :
    hermitianPairing n x s t =
      normalizer n * wedgeVolume (testFrame s t) (complexifyWedge (2 * n) x) := rfl

/-- The 4n by 4n determinant in consecutive product pairs, on rational generators. -/
theorem hermitianPairing_det (v : Fin (2 * n) → W1 n) (s t : HolIdx n) :
    hermitianPairing n (ιMulti ℚ (2 * n) v) s t = Complex.I ^ (n * n) / 2 ^ n *
      (Matrix.of fun i j : Axes (2 * n) =>
        productRead (Sum.elim (fun a => (1 : ℂ) ⊗ₜ[ℚ] v a) (testFrame s t) i)
          (axisPairs (2 * n) j)).det := by
  rw [hermitianPairing_apply, complexifyWedge_ιMulti, wedgeVolume_product, normalizer]

private lemma read_split (i : Fin (2 * n)) (j : Axes (2 * n)) :
    uniformRead n (dzSplit n i) j =
      Sum.elim (fun k => if k = i then (1 : ℂ) else 0)
        (fun k => if k = i then Complex.I else 0) j ∧
    uniformRead n (dbarSplit n i) j =
      Sum.elim (fun k => if k = i then (1 : ℂ) else 0)
        (fun k => if k = i then -Complex.I else 0) j := by
  simp only [dzSplit, dbarSplit, map_add, map_sub, map_smul, realAxis,
    Proofs.CMDegrees.CM_G4a.J, LinearMap.baseChange_tmul, read_tmul]
  cases j with
  | inl k | inr k => by_cases h : k = i <;> simp [axisFrame, iAct, Pi.single_apply, h]

private lemma read_test (i : Fin (2 * n)) (p : Fin (2 * n) × Fin 2) :
    productRead (holForm n i) p =
      (if p.1 = i then if p.2 = 0 then 1 else Complex.I else 0) ∧
    productRead (antiholForm n i) p =
      (if p.1 = i then if p.2 = 0 then 1 else -Complex.I else 0) := by
  by_cases h : p.1 = i
  · simp only [productRead, holForm, antiholForm, h, side]
    cases (idxEquiv n).symm i <;> simp [fun j => (read_split i j).1, fun j => (read_split i j).2]
  · simp only [productRead, holForm, antiholForm]
    cases (idxEquiv n).symm i <;>
      simp [fun j => (read_split i j).1, fun j => (read_split i j).2, h]

def exchange (n : ℕ) : Equiv.Perm (Fin (2 * n)) :=
  let e := (idxEquiv n).symm.trans (twoRows n)
  (e.trans (Equiv.prodCongrRight (fun _ => Equiv.swap (0 : Fin 2) 1))).trans e.symm

private lemma exchange_sign (n : ℕ) :
    Equiv.Perm.sign (exchange n) = (-1) ^ n := by
  unfold exchange
  rw [Equiv.Perm.sign_trans_trans_symm, Equiv.Perm.sign_prodCongrRight]
  simp

private lemma read_conj (i : Fin (2 * n)) (j : Axes (2 * n)) :
    conj (uniformRead n (holForm n i) j) = uniformRead n (antiholForm n i) j ∧
    conj (uniformRead n (antiholForm n i) j) = uniformRead n (holForm n i) j := by
  unfold holForm antiholForm
  cases (idxEquiv n).symm i <;> cases j <;>
    simp [fun k => (read_split i k).1, fun k => (read_split i k).2, apply_ite (conj : ℂ → ℂ)]

private lemma test_conj (s t : HolIdx n) (i : Fin (2 * n)) (j : Axes (2 * n)) :
    conj (uniformRead n (testFrame t s i) j) =
      uniformRead n (testFrame s t (exchange n i)) j := by
  obtain ⟨i, rfl⟩ := (idxEquiv n).surjective i
  cases i with
  | inl i =>
    have h : exchange n (idxEquiv n (.inl i)) = idxEquiv n (.inr i) := by
      simp [exchange, twoRows]
    rw [h]
    simpa [testFrame] using (read_conj (holIndex t i) j).1
  | inr i =>
    have h : exchange n (idxEquiv n (.inr i)) = idxEquiv n (.inl i) := by
      simp [exchange, twoRows]
    rw [h]
    simpa [testFrame] using (read_conj (holIndex s i) j).2

private lemma volume_conj (v : Fin (2 * n) → W1 n) (s t : HolIdx n) :
    conj (wedgeVolume (testFrame t s) (complexifyWedge _ (ιMulti ℚ _ v))) =
      (-1) ^ n * wedgeVolume (testFrame s t) (complexifyWedge _ (ιMulti ℚ _ v)) := by
  let w := fun i => (1 : ℂ) ⊗ₜ[ℚ] v i
  let p := Equiv.sumCongr (Equiv.refl (Fin (2 * n))) (exchange n)
  have he : (volumeMatrix w (testFrame t s))ᴴᵀ =
      (volumeMatrix w (testFrame s t)).submatrix p id := by
    ext (i | i) j : 1
    · cases j <;> simp [volumeMatrix, w, p]
    · simpa [volumeMatrix, p, Complex.star_def] using test_conj s t i j
  rw [complexifyWedge_ιMulti, wedgeVolume_ιMulti, wedgeVolume_ιMulti,
    ← Complex.star_def, ← det_conjTranspose, ← det_transpose (_ᴴ), he,
    det_permute, Equiv.Perm.sign_sumCongr, exchange_sign]
  simp [w]

private lemma normalizer_conj (n : ℕ) : conj (normalizer n) * (-1) ^ n = normalizer n := by
  have h : (-1 : ℂ) ^ (n * n) = (-1) ^ n := by
    rcases Nat.even_or_odd n with he | ho
    · rw [(he.mul_right n).neg_one_pow, he.neg_one_pow]
    · rw [(ho.mul ho).neg_one_pow, ho.neg_one_pow]
  have hs : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  rw [normalizer, map_div₀, map_pow, map_pow, Complex.conj_I, map_ofNat,
    neg_eq_neg_one_mul Complex.I, mul_pow, h, div_mul_eq_mul_div, mul_right_comm,
    ← sq, hs, one_mul]

/-- Conjugation exchanges the two test blocks, including on non-Hodge classes. -/
theorem hermitianPairing_isHermitian (x : Middle n) : (hermitianPairing n x).IsHermitian := by
  have hx : x ∈ Submodule.span ℚ (Set.range (ιMulti ℚ (2 * n) (M := W1 n))) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    apply Matrix.IsHermitian.ext
    intro s t
    rw [Complex.star_def, hermitianPairing_apply, hermitianPairing_apply, map_mul,
      volume_conj, ← mul_assoc, normalizer_conj]
  | zero => rw [map_zero]; exact Matrix.isHermitian_zero
  | add y z _ _ hy hz => rw [map_add]; exact hy.add hz
  | smul c y _ hy =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul ℂ c, eq_ratCast]
    exact hy.smul (by simp [IsSelfAdjoint])

/-! ### Coordinate classes and the divided polarization -/

private def pairOrder (k : HolIdx n) : Equiv.Perm (Fin (2 * n)) :=
  (idxEquiv n).symm.trans ((Equiv.sumComm _ _).trans
    ((Equiv.sumCongr (k.val.orderIsoOfFin k.prop).toEquiv
      ((k.valᶜ.orderIsoOfFin (show k.valᶜ.card = n by
        rw [card_compl, Fintype.card_fin, k.prop]; omega)).toEquiv.trans
        (Equiv.subtypeEquivRight (fun _ => mem_compl)))).trans (Equiv.sumCompl (· ∈ k.val))))

private def pairPerm (k : HolIdx n) : Equiv.Perm (Axes (2 * n)) :=
  let e := axisPairs (2 * n)
  (e.trans (Equiv.prodCongrLeft fun _ => pairOrder k)).trans e.symm

private lemma pairPerm_sign (k : HolIdx n) : Equiv.Perm.sign (pairPerm k) = 1 := by
  unfold pairPerm
  rw [Equiv.Perm.sign_trans_trans_symm, Equiv.Perm.sign_prodCongrLeft, prod_const,
    card_univ, Fintype.card_fin]
  rcases Int.units_eq_one_or (Equiv.Perm.sign (pairOrder k)) with h | h <;> simp [h]

private lemma pairPerm_apply (k : HolIdx n) (j : Fin (2 * n)) :
    axisPairs (2 * n) (pairPerm k (.inl j)) =
      (pairIndex k (pairSlot n j).1, (pairSlot n j).2) ∧
    axisPairs (2 * n) (pairPerm k (.inr j)) =
      (holIndex k (pairSlot n j).1, (pairSlot n j).2) := by
  have hl : axisPairs (2 * n) (.inl j) =
      (idxEquiv n (.inl (pairSlot n j).1), (pairSlot n j).2) := by
    obtain ⟨⟨a,b⟩, rfl⟩ := (pairSlot n).symm.surjective j
    simp only [Equiv.apply_symm_apply, axisPairs, Equiv.trans_apply]
    apply (pairSlot (2 * n)).eq_symm_apply.mp
    apply Fin.ext
    rfl
  have hr : axisPairs (2 * n) (.inr j) =
      (idxEquiv n (.inr (pairSlot n j).1), (pairSlot n j).2) := by
    obtain ⟨⟨a,b⟩, rfl⟩ := (pairSlot n).symm.surjective j
    simp only [Equiv.apply_symm_apply, axisPairs, Equiv.trans_apply]
    apply (pairSlot (2 * n)).eq_symm_apply.mp
    apply Fin.ext
    change 2 * n + (b.val + 2 * a.val) = b.val + 2 * (n + a.val)
    omega
  have ep (i) : axisPairs (2 * n) (pairPerm k i) =
      (pairOrder k (axisPairs (2 * n) i).1, (axisPairs (2 * n) i).2) := by
    simp only [pairPerm, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  rw [ep, ep, hl, hr]
  simp only [pairOrder, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

private lemma pair_read (k : HolIdx n) (i : Fin (2 * n)) (p : Fin (2 * n) × Fin 2) :
    productRead ((1 : ℂ) ⊗ₜ[ℚ] productPairFrame k i) p =
      if p.1 = pairIndex k (pairSlot n i).1 ∧ p.2 = (pairSlot n i).2 then 1 else 0 := by
  rw [productRead_marking]
  let q := pairSlot n i
  let v : W1 n := Pi.single (pairIndex k q.1) (if q.2 = 0 then (1, 0) else (0, 1))
  change (if p.2 = 0 then ((marking n (marking n v) p.1).1 : ℂ)
    else ((marking n (marking n v) p.1).2 : ℂ)) = if p.1 = pairIndex k q.1 ∧ p.2 = q.2 then 1 else 0
  rw [marking_involutive n v]
  have hf (z : Fin 2) : z = 0 ∨ z = 1 := by omega
  rcases hf p.2 with hp | hp <;> rcases hf q.2 with hq | hq <;>
    by_cases he : p.1 = pairIndex k q.1 <;> simp [v, he, hp, hq]

private def testMinor (k s t : HolIdx n) : Sq (2 * n) :=
  Matrix.of fun i j => productRead (testFrame s t i) (holIndex k (pairSlot n j).1, (pairSlot n j).2)

private lemma coord_volume (k s t : HolIdx n) :
    wedgeVolume (testFrame s t) (complexifyWedge _ (ιMulti ℚ _ (productPairFrame k))) =
      (testMinor k s t).det := by
  let v := fun i => (1 : ℂ) ⊗ₜ[ℚ] productPairFrame k i
  let M := Matrix.of fun i j : Axes (2 * n) =>
    productRead (Sum.elim v (testFrame s t) i) (axisPairs (2 * n) j)
  let B : Sq (2 * n) := Matrix.of fun i j => M (.inr i) (pairPerm k (.inl j))
  have e : M.submatrix id (pairPerm k) = fromBlocks 1 0 B (testMinor k s t) := by
    ext (i | i) (j | j) : 1
    · simp only [M, v, submatrix_apply, id_eq, Matrix.of_apply, Sum.elim_inl,
        (pairPerm_apply k j).1, pair_read, fromBlocks_apply₁₁, one_apply,
        (pairIndex k).injective.eq_iff, ← Prod.ext_iff, (pairSlot n).injective.eq_iff, eq_comm]
    · have hn : holIndex k (pairSlot n j).1 ≠ pairIndex k (pairSlot n i).1 := by
        intro h
        have hm : pairIndex k (pairSlot n i).1 ∈ k.valᶜ := orderEmbOfFin_mem _ _ _
        rw [← h] at hm
        exact mem_compl.mp hm (orderEmbOfFin_mem _ _ _)
      simp [M, v, (pairPerm_apply k j).2, pair_read, hn]
    · rfl
    · simp [M, (pairPerm_apply k j).2, testMinor]
  have he := congrArg Matrix.det e
  rw [det_permute', pairPerm_sign, det_fromBlocks_zero₁₂, det_one, one_mul] at he
  rw [complexifyWedge_ιMulti, wedgeVolume_product]
  simpa only [Units.val_one, Int.cast_one, one_mul] using he

private lemma outside_index {s k : HolIdx n} (h : s ≠ k) :
    ∃ i, ∀ j, holIndex k j ≠ holIndex s i := by
  obtain ⟨a, ha, hk⟩ := (Set.powersetCard.exists_mem_notMem_iff_ne s k).mp h
  have he : a ∈ Set.range (holIndex s) := by
    have hc : s.val.card = n := s.prop
    change a ∈ Set.range (s.val.orderEmbOfFin hc)
    rw [range_orderEmbOfFin]; exact ha
  obtain ⟨i, rfl⟩ := he
  exact ⟨i, fun j e => hk (e ▸ (show holIndex k j ∈ k.val from orderEmbOfFin_mem _ _ _))⟩

private lemma testMinor_zero (k s t : HolIdx n) (h : ¬ (k = s ∧ k = t)) :
    (testMinor k s t).det = 0 := by
  by_cases hs : s = k
  · obtain ⟨i, hi⟩ := outside_index (show t ≠ k from fun e => h ⟨hs.symm, e.symm⟩)
    apply det_eq_zero_of_row_eq_zero (idxEquiv n (.inr i))
    intro j
    simp [testMinor, testFrame, fun p => (read_test (holIndex t i) p).2, hi]
  · obtain ⟨i, hi⟩ := outside_index hs
    apply det_eq_zero_of_row_eq_zero (idxEquiv n (.inl i))
    intro j
    simp [testMinor, testFrame, fun p => (read_test (holIndex s i) p).1, hi]

private lemma testMinor_diag (k : HolIdx n) :
    weaveSign n * (testMinor k k k).det = (-2 * Complex.I) ^ n := by
  let B := Complex.I • (1 : Sq n)
  have e : ((testMinor k k k).submatrix id (weave n)).submatrix (idxEquiv n) (idxEquiv n) =
      fromBlocks 1 B 1 (-B) := by
    have hw (j) : pairSlot n (weave n (idxEquiv n j)) = twoRows n j := by simp [weave]
    ext (i | i) (j | j) : 1 <;>
      simp only [submatrix_apply, id_eq, testMinor, Matrix.of_apply, hw, testFrame,
        Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply] <;>
      simp [fun p => (read_test (holIndex k i) p).1, fun p => (read_test (holIndex k i) p).2,
        twoRows, B, one_apply, eq_comm]
    split <;> simp
  have hd := congrArg Matrix.det e
  rw [det_submatrix_equiv_self, det_permute', det_fromBlocks_one₁₁, one_mul,
    show -B - B = (-2 * Complex.I) • (1 : Sq n) by
      rw [mul_smul, neg_smul, two_smul]; unfold B; abel,
    det_smul, Fintype.card_fin, det_one, mul_one] at hd
  exact hd

private lemma normalized_testMinor (k : HolIdx n) :
    normalizer n * (testMinor k k k).det = 1 := by
  have hs : weaveSign n * weaveSign n = 1 := by
    unfold weaveSign
    rcases Int.units_eq_one_or (Equiv.Perm.sign (weave n)) with h | h <;> simp [h]
  calc
    _ = Complex.I ^ n * (weaveSign n * (testMinor k k k).det) / 2 ^ n := by
      rw [← weave_phase, mul_assoc, ← mul_assoc (weaveSign n), hs, one_mul, normalizer,
        div_mul_eq_mul_div]
    _ = 1 := by
      rw [testMinor_diag, ← mul_pow, show Complex.I * (-2 * Complex.I) = 2 by
        linear_combination -2 * Complex.I_sq, div_self (pow_ne_zero _ (by norm_num : (2 : ℂ) ≠ 0))]

/-- Each individual coordinate n-fold contributes its own matrix unit. -/
theorem hermitianPairing_productPairFrame (k : HolIdx n) :
    hermitianPairing n (ιMulti ℚ (2 * n) (productPairFrame k)) = Matrix.single k k 1 := by
  ext s t : 1
  rw [hermitianPairing_apply, coord_volume, Matrix.single_apply]
  split
  next h =>
    obtain ⟨rfl, rfl⟩ := h
    exact normalized_testMinor k
  next h => rw [testMinor_zero _ _ _ h, mul_zero]

theorem theta_divided_matrix (n : ℕ) : hermitianPairing n (thetaClass n) = 1 := by
  rw [thetaClass, map_sum]
  ext s t : 1
  simp only [hermitianPairing_productPairFrame, Matrix.sum_apply, Matrix.single_apply,
    ite_and, sum_ite_eq', mem_univ, ite_true, one_apply]

def pairDual (k : HolIdx n) (r : Fin (2 * n)) : Module.Dual ℚ (W1 n) :=
  let p := pairSlot n r
  let f : Module.Dual ℚ (ℚ × ℚ) :=
    if p.2 = 0 then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ
  f.comp ((LinearMap.proj (pairIndex k p.1)).comp (marking n))

def pairTest (k : HolIdx n) : Module.Dual ℚ (Middle n) :=
  alternatingMapToDual ℚ (W1 n) (2 * n) (pairDual k)

theorem productRead_pairDual (k : HolIdx n) (j : Fin (2 * n)) (v : W1 n) :
    productRead ((1 : ℂ) ⊗ₜ[ℚ] v) (pairIndex k (pairSlot n j).1, (pairSlot n j).2) =
      (pairDual k j v : ℂ) := by
  rw [productRead_marking]
  by_cases h : (pairSlot n j).2 = 0 <;> simp [pairDual, h]

private lemma test_complement_zero (k : HolIdx n) (i j : Fin (2 * n)) :
    productRead (testFrame k k i) (pairIndex k (pairSlot n j).1, (pairSlot n j).2) = 0 := by
  have h (a : Fin n) : pairIndex k (pairSlot n j).1 ≠ holIndex k a := by
    intro e
    have hm : pairIndex k (pairSlot n j).1 ∈ k.valᶜ := orderEmbOfFin_mem _ _ _
    rw [e] at hm
    exact mem_compl.mp hm (orderEmbOfFin_mem _ _ _)
  obtain ⟨i, rfl⟩ := (idxEquiv n).surjective i
  cases i <;> simp [testFrame, fun a p => (read_test a p).1, fun a p => (read_test a p).2, h]

/-- On every rational class the real coordinate test reads exactly one
diagonal entry. Distinct tests need not agree. -/
theorem hermitianPairing_diag (x : Middle n) (k : HolIdx n) :
    hermitianPairing n x k k = (pairTest k x : ℂ) := by
  have hx : x ∈ Submodule.span ℚ (Set.range (ιMulti ℚ (2 * n) (M := W1 n))) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz]
  | smul c y _ hy => simp [hy, Algebra.smul_def]
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    let w := fun i => (1 : ℂ) ⊗ₜ[ℚ] v i
    let M := Matrix.of fun i j : Axes (2 * n) =>
      productRead (Sum.elim w (testFrame k k) i) (axisPairs (2 * n) j)
    let A := Matrix.of fun i j => pairDual k j (v i)
    let B : Sq (2 * n) := Matrix.of fun i j => M (.inl i) (pairPerm k (.inr j))
    have e : M.submatrix id (pairPerm k) =
        fromBlocks ((algebraMap ℚ ℂ).mapMatrix A) B 0 (testMinor k k k) := by
      ext (i | i) (j | j) : 1
      · simp [M, w, A, (pairPerm_apply k j).1, productRead_pairDual]
      · rfl
      · simp [M, (pairPerm_apply k j).1, test_complement_zero]
      · simp [M, (pairPerm_apply k j).2, testMinor]
    have hd := congrArg Matrix.det e
    rw [det_permute', pairPerm_sign, det_fromBlocks_zero₂₁, ← RingHom.map_det,
      Units.val_one, Int.cast_one, one_mul, eq_ratCast] at hd
    rw [hermitianPairing_det, pairTest, alternatingMapToDual_apply_ιMulti]
    change normalizer n * M.det = (A.det : ℂ)
    rw [hd, mul_left_comm, normalized_testMinor, mul_one]

theorem pairTest_theta (k : HolIdx n) : pairTest k (thetaClass n) = 1 := by
  apply Rat.cast_injective (α := ℂ)
  rw [← hermitianPairing_diag, theta_divided_matrix, Matrix.one_apply_eq, Rat.cast_one]

/-! ### The two pure tests and the Gaussian period -/

private lemma hol_alpha (i : Fin n) : holIndex (alphaIdx n) i = idxEquiv n (.inl i) := by
  have h : (fun j : Fin n => idxEquiv n (.inl j)) = ⇑(holIndex (alphaIdx n)) := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      exact mem_map.mpr ⟨.inl j, by simp, rfl⟩
    · intro a b hab
      exact hab
  exact (congrFun h i).symm

private lemma hol_beta (i : Fin n) : holIndex (betaIdx n) i = idxEquiv n (.inr i) := by
  have h : (fun j : Fin n => idxEquiv n (.inr j)) = ⇑(holIndex (betaIdx n)) := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      exact mem_map.mpr ⟨.inr j, by simp, rfl⟩
    · intro a b hab
      exact Nat.add_lt_add_left hab n
  exact (congrFun h i).symm

theorem testFrame_alpha_beta (n : ℕ) : testFrame (alphaIdx n) (betaIdx n) = dzSplit n := by
  funext i
  obtain ⟨i, rfl⟩ := (idxEquiv n).surjective i
  cases i <;> simp [testFrame, hol_alpha, hol_beta, holForm, antiholForm]

/-- The reverse test lists Y before X, so conjugation exchanges two n-blocks. -/
theorem testFrame_beta_alpha (n : ℕ) :
    testFrame (betaIdx n) (alphaIdx n) = dbarSplit n ∘ exchange n := by
  funext i
  obtain ⟨i, rfl⟩ := (idxEquiv n).surjective i
  cases i <;> simp [testFrame, hol_alpha, hol_beta, holForm, antiholForm, exchange, twoRows]

private lemma volume_repeat (v u : Fin (2 * n) → VC n) (i j : Fin (2 * n)) (he : u i = v j) :
    wedgeVolume u (ιMulti ℂ _ v) = 0 := by
  rw [wedgeVolume_ιMulti]
  apply det_zero_of_row_eq (show (Sum.inr i : Axes (2 * n)) ≠ .inl j by simp)
  funext k
  simp [volumeMatrix, he]

private lemma outside_alpha {s : HolIdx n} (h : s ≠ alphaIdx n) :
    ∃ i j, holIndex s i = idxEquiv n (.inr j) := by
  obtain ⟨i, hi⟩ := outside_index h
  obtain ⟨j, hj⟩ := (idxEquiv n).surjective (holIndex s i)
  cases j with
  | inl j => exact (hi j ((hol_alpha j).trans hj)).elim
  | inr j => exact ⟨i, j, hj.symm⟩

private lemma outside_beta {s : HolIdx n} (h : s ≠ betaIdx n) :
    ∃ i j, holIndex s i = idxEquiv n (.inl j) := by
  obtain ⟨i, hi⟩ := outside_index h
  obtain ⟨j, hj⟩ := (idxEquiv n).surjective (holIndex s i)
  cases j with
  | inr j => exact (hi j ((hol_beta j).trans hj)).elim
  | inl j => exact ⟨i, j, hj.symm⟩

theorem weilWbar_mixed (s t : HolIdx n) (h : ¬ (s = alphaIdx n ∧ t = betaIdx n)) :
    wedgeVolume (testFrame s t) (weilWbar n) = 0 := by
  by_cases hs : s = alphaIdx n
  · obtain ⟨i, j, hj⟩ := outside_beta (show t ≠ betaIdx n from fun e => h ⟨hs, e⟩)
    apply volume_repeat _ _ (idxEquiv n (.inr i)) (idxEquiv n (.inl j))
    simp [testFrame, hj, antiholForm]
  · obtain ⟨i, j, hj⟩ := outside_alpha hs
    apply volume_repeat _ _ (idxEquiv n (.inl i)) (idxEquiv n (.inr j))
    simp [testFrame, hj, holForm]

theorem weilW_mixed (s t : HolIdx n) (h : ¬ (s = betaIdx n ∧ t = alphaIdx n)) :
    wedgeVolume (testFrame s t) (weilW n) = 0 := by
  by_cases hs : s = betaIdx n
  · obtain ⟨i, j, hj⟩ := outside_alpha (show t ≠ alphaIdx n from fun e => h ⟨hs, e⟩)
    apply volume_repeat _ _ (idxEquiv n (.inr i)) (idxEquiv n (.inr j))
    simp [testFrame, hj, antiholForm]
  · obtain ⟨i, j, hj⟩ := outside_beta hs
    apply volume_repeat _ _ (idxEquiv n (.inl i)) (idxEquiv n (.inl j))
    simp [testFrame, hj, holForm]

/-- With W first, the block determinant is det(-2i Id). -/
theorem weilW_wedge_conj (n : ℕ) :
    wedgeVolume (dbarSplit n) (weilW n) = (-1) ^ n * 4 ^ n := by
  let B := Complex.I • (1 : Sq (2 * n))
  have e : volumeMatrix (dzSplit n) (dbarSplit n) = fromBlocks 1 B 1 (-B) := by
    ext (i | i) (j | j) : 1 <;>
      simp [volumeMatrix, B, fun k => (read_split i k).1, fun k => (read_split i k).2,
        one_apply, eq_comm]
    split <;> simp
  rw [weilW, wedgeVolume_ιMulti, e, det_fromBlocks_one₁₁, one_mul,
    show -B - B = (-2 * Complex.I) • (1 : Sq (2 * n)) by
      rw [mul_smul, neg_smul, two_smul]; unfold B; abel,
    det_smul, det_one, mul_one, Fintype.card_fin, pow_mul, ← mul_pow,
    show (-2 * Complex.I) ^ 2 = -1 * 4 by linear_combination 4 * Complex.I_sq]

/-- The period is extracted from the integral, before substituting its value. -/
def periodFactor (n : ℕ) : ℂ :=
  normalizer n * wedgeVolume (dbarSplit n) (weilW n) / 4 ^ n

theorem periodFactor_eq (n : ℕ) :
    periodFactor n = Complex.I ^ (n * n) * (-1) ^ n / 2 ^ n := by
  rw [periodFactor, weilW_wedge_conj, ← mul_assoc, mul_div_cancel_right₀ _
    (pow_ne_zero _ (by norm_num : (4 : ℂ) ≠ 0)), normalizer, div_mul_eq_mul_div]

private lemma periodFactor_ne_zero (n : ℕ) : periodFactor n ≠ 0 := by
  rw [periodFactor_eq]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero)
    (pow_ne_zero _ (by norm_num))) (pow_ne_zero _ (by norm_num))

/-- Multiplying the imaginary columns by -i gives lower blocks [1,1].
The Schur complement now reads off the uniform Gaussian coordinates. -/
private lemma volume_dz_rational (v : Fin (2 * n) → W1 n) :
    wedgeVolume (dzSplit n) (complexifyWedge _ (ιMulti ℚ _ v)) =
      (-1) ^ n * pureEval n (ιMulti ℚ _ v) := by
  let A : Sq (2 * n) := Matrix.of fun i j => ((v i j).1 : ℂ)
  let B : Sq (2 * n) := Matrix.of fun i j => -Complex.I * ((v i j).2 : ℂ)
  let d : Axes (2 * n) → ℂ := Sum.elim (fun _ => 1) (fun _ => -Complex.I)
  let M := volumeMatrix (fun i => (1 : ℂ) ⊗ₜ[ℚ] v i) (dzSplit n)
  have hd : ∏ j, d j = (-1) ^ n := by
    rw [Fintype.prod_sum_type]
    simp [d, pow_mul, Complex.I_sq]
  have he : (Matrix.of fun i j => d j * M i j) = fromBlocks A B 1 1 := by
    ext (i | i) (j | j) : 1 <;> by_cases hij : i = j <;>
      simp [M, volumeMatrix, d, A, B, fun k l => (read_split k l).1, hij, one_apply, eq_comm]
  have h := congrArg Matrix.det he
  rw [det_mul_row, hd, det_fromBlocks_one₂₂, Matrix.mul_one] at h
  have hab : A - B = (Matrix.of fun r c => coord (v c r))ᵀ := by
    ext i j : 1
    simp [A, B, coord, mul_comm]
  rw [hab, det_transpose, ← pureEval_apply] at h
  rw [complexifyWedge_ιMulti, wedgeVolume_ιMulti, ← h, ← mul_assoc, ← sq,
    ← pow_mul, Nat.mul_comm n 2, pow_mul]
  norm_num [M]

/-- The upper pure entry of the full intersection matrix, without any projection. -/
theorem hermitianPairing_upper (x : Middle n) :
    hermitianPairing n x (alphaIdx n) (betaIdx n) = periodFactor n * pureEval n x := by
  have hx : x ∈ Submodule.span ℚ (Set.range (ιMulti ℚ (2 * n) (M := W1 n))) := by
    rw [ιMulti_span]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    rw [hermitianPairing_apply, testFrame_alpha_beta, volume_dz_rational,
      periodFactor_eq, normalizer, ← mul_assoc, div_mul_eq_mul_div]
  | zero => simp
  | add y z _ _ hy hz => simp [hy, hz, mul_add]
  | smul c y _ hy => simp [hy]

/-- The pure upper entry detects precisely the Weil projection on all classes. -/
theorem hermitianPairing_upper_zero_iff (hn : 2 ≤ n) (x : Middle n) :
    hermitianPairing n x (alphaIdx n) (betaIdx n) = 0 ↔ π_W n x = 0 := by
  rw [hermitianPairing_upper, projection_zero_iff hn, mul_eq_zero]
  simp [periodFactor_ne_zero]

theorem dual_diagonal_weil_matrix_ne_zero (hn : 2 ≤ n) :
    hermitianPairing n (dualDiagClass n) ≠ 0 := by
  intro he
  apply dual_diagonal_detects hn
  rw [← hermitianPairing_upper_zero_iff hn, he, Matrix.zero_apply]

/-! ### Evaluation on the rational three-dimensional subspace -/

def pureBlock (n : ℕ) (u : ℂ) : HermMat n :=
  Matrix.of fun s t =>
    u * coordinatePair (alphaIdx n) s * conj (coordinatePair (betaIdx n) t) +
    conj u * coordinatePair (betaIdx n) s * conj (coordinatePair (alphaIdx n) t)

lemma pureBlock_apply (u : ℂ) (s t : HolIdx n) :
    pureBlock n u s t =
      (if s = alphaIdx n ∧ t = betaIdx n then u else 0) +
      (if s = betaIdx n ∧ t = alphaIdx n then conj u else 0) := by
  have aux (z : ℂ) (a b : HolIdx n) :
      z * coordinatePair a s * conj (coordinatePair b t) =
        if s = a ∧ t = b then z else 0 := by
    by_cases h : s = a <;> by_cases k : t = b <;>
      simp [coordinatePair_eq, h, k, eq_comm]
  exact congrArg₂ (· + ·) (aux u _ _) (aux (conj u) _ _)

lemma pureBlock_hermitian (n : ℕ) (u : ℂ) : (pureBlock n u).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro s t
  simp only [Complex.star_def, pureBlock, Matrix.of_apply, map_add, map_mul,
    Complex.conj_conj]
  ring

def upperWeil (n : ℕ) (a b : ℚ) : ℂ :=
  periodFactor n * (weilScale n * ((a : ℂ) + b * Complex.I))

theorem upperWeil_eq (hn : 1 ≤ n) (a b : ℚ) :
    upperWeil n a b =
      Complex.I ^ (n * n) * (-1) ^ n * 2 ^ (n - 1) * ((a : ℂ) + b * Complex.I) := by
  have e : (2 : ℂ) ^ (2 * n) = 2 ^ n * 2 ^ (n - 1) * 2 := by
    rw [← pow_add, ← pow_succ, show n + (n - 1) + 1 = 2 * n by omega]
  rw [upperWeil, periodFactor_eq, weilScale, e, mul_div_cancel_right₀ _ (by norm_num : (2 : ℂ) ≠ 0)]
  field_simp

theorem upperWeil_three (a b : ℚ) :
    upperWeil 3 a b = -4 * Complex.I * ((a : ℂ) + b * Complex.I) := by
  norm_num [upperWeil, periodFactor_eq, weilScale, pow_succ, Complex.I_mul_I]
  ring

theorem upperWeil_four (a b : ℚ) :
    upperWeil 4 a b = 8 * ((a : ℂ) + b * Complex.I) := by
  norm_num [upperWeil, periodFactor_eq, weilScale, pow_succ, Complex.I_mul_I]
  ring

private lemma weil_mixed_zero (hn : 2 ≤ n) (a b : ℚ) (s t : HolIdx n)
    (hu : ¬ (s = alphaIdx n ∧ t = betaIdx n)) (hl : ¬ (s = betaIdx n ∧ t = alphaIdx n)) :
    hermitianPairing n (a • weilRe n + b • weilIm n) s t = 0 := by
  let F := wedgeVolume (testFrame s t)
  have h₁ := congrArg F (complexify_weilRe hn)
  have h₂ := congrArg F (complexify_weilIm hn)
  have hw : F (weilW n) = 0 := weilW_mixed s t hl
  have hb : F (weilWbar n) = 0 := weilWbar_mixed s t hu
  simp only [map_smul, map_add, map_sub, hw, hb, add_zero, sub_zero, mul_zero,
    smul_eq_mul, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h₁ h₂
  rw [hermitianPairing_apply]
  change normalizer n * F _ = _
  simp only [map_add, map_smul, LinearMap.map_smul_of_tower, h₁, h₂, smul_zero, add_zero, mul_zero]

theorem hermitianPairing_weil (hn : 2 ≤ n) (a b : ℚ) :
    hermitianPairing n (a • weilRe n + b • weilIm n) = pureBlock n (upperWeil n a b) := by
  have hu : hermitianPairing n (a • weilRe n + b • weilIm n) (alphaIdx n) (betaIdx n) =
      upperWeil n a b := by rw [hermitianPairing_upper, pureEval_weil hn]; rfl
  ext s t : 1
  rw [pureBlock_apply]
  by_cases h : s = alphaIdx n ∧ t = betaIdx n
  · obtain ⟨rfl, rfl⟩ := h
    simp [hu, alpha_ne_beta hn]
  by_cases h' : s = betaIdx n ∧ t = alphaIdx n
  · obtain ⟨rfl, rfl⟩ := h'
    rw [ite_eq_right h, zero_add, ite_eq_left ⟨rfl, rfl⟩]
    have e := congrArg (fun M : HermMat n => M (betaIdx n) (alphaIdx n))
      (hermitianPairing_isHermitian (a • weilRe n + b • weilIm n))
    simpa only [conjTranspose_apply, Complex.star_def, hu] using e.symm
  rw [ite_eq_right h, ite_eq_right h', zero_add, weil_mixed_zero hn a b s t h h']

theorem splitMatrix_class (hn : 2 ≤ n) (r a b : ℚ) :
    hermitianPairing n (r • thetaClass n + (a • weilRe n + b • weilIm n)) =
      (r : ℂ) • (1 : HermMat n) + pureBlock n (upperWeil n a b) := by
  rw [map_add, map_smul, theta_divided_matrix, hermitianPairing_weil hn,
    ← IsScalarTower.algebraMap_smul ℂ r, eq_ratCast]

theorem split_gaussian_weil_class (hn : 2 ≤ n) (r a b : ℚ) :
    hermitianPairing n (thetaClass n) = 1 ∧
    hermitianPairing n (r • thetaClass n + (a • weilRe n + b • weilIm n)) =
      (r : ℂ) • (1 : HermMat n) + pureBlock n (upperWeil n a b) ∧
    Submodule.span ℚ ({weilRe n, weilIm n} : Set (Middle n)) = weilPlane n ∧
    LinearMap.range (π_W n) = weilPlane n ∧
    π_W n (a • weilRe n + b • weilIm n) = a • weilRe n + b • weilIm n := by
  refine ⟨theta_divided_matrix n, splitMatrix_class hn r a b, weil_span hn, π_W_range hn,
    π_W_fixes hn ?_⟩
  rw [← weil_span hn, Submodule.mem_span_pair]
  exact ⟨a, b, rfl⟩

theorem split_matrix_apply (hn : 2 ≤ n) (r a b : ℚ) (s t : HolIdx n) :
    hermitianPairing n (r • thetaClass n + (a • weilRe n + b • weilIm n)) s t =
      (if s = t then (r : ℂ) else 0) +
      ((if s = alphaIdx n ∧ t = betaIdx n then upperWeil n a b else 0) +
      (if s = betaIdx n ∧ t = alphaIdx n then conj (upperWeil n a b) else 0)) := by
  rw [splitMatrix_class hn, Matrix.add_apply, pureBlock_apply]
  simp [one_apply]

theorem split_class_projection (hn : 2 ≤ n) (r a b : ℚ) :
    π_W n (r • thetaClass n + (a • weilRe n + b • weilIm n)) =
      a • weilRe n + b • weilIm n := by
  rw [map_add, map_smul, theta_projection hn, smul_zero, zero_add]
  exact (split_gaussian_weil_class hn r a b).2.2.2.2

/-- Equality of the upper entries is exactly equality of the Weil projections. -/
theorem hermitianPairing_upper_eq_iff (hn : 2 ≤ n) (x y : Middle n) :
    hermitianPairing n x (alphaIdx n) (betaIdx n) =
      hermitianPairing n y (alphaIdx n) (betaIdx n) ↔ π_W n x = π_W n y := by
  simpa only [map_sub, Matrix.sub_apply, sub_eq_zero] using
    hermitianPairing_upper_zero_iff hn (x - y)

/-- On the projected classes the full matrices detect equality of projections. -/
theorem hermitianPairing_project_eq_iff (hn : 2 ≤ n) (x y : Middle n) :
    hermitianPairing n (π_W n x) = hermitianPairing n (π_W n y) ↔ π_W n x = π_W n y := by
  refine ⟨fun he => ?_, congrArg (hermitianPairing n)⟩
  have h := (hermitianPairing_upper_eq_iff hn (π_W n x) (π_W n y)).mp (by rw [he])
  rwa [π_W_fixes hn (π_W_mem hn x), π_W_fixes hn (π_W_mem hn y)] at h

def splitSubspace (n : ℕ) : Submodule ℚ (Middle n) :=
  Submodule.span ℚ {thetaClass n} ⊔ weilPlane n

private lemma split_repr (hn : 2 ≤ n) {x : Middle n} (hx : x ∈ splitSubspace n) :
    ∃ r a b : ℚ, r • thetaClass n + (a • weilRe n + b • weilIm n) = x := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  rw [← weil_span hn, Submodule.mem_span_pair] at hv
  obtain ⟨a, b, rfl⟩ := hv
  exact ⟨r, a, b, rfl⟩

/-- The diagonal reads r and the pure upper entry detects the remaining class. -/
theorem weilMatrix_eq_iff (hn : 2 ≤ n) {x y : Middle n}
    (hx : x ∈ splitSubspace n) (hy : y ∈ splitSubspace n) :
    hermitianPairing n x = hermitianPairing n y ↔ x = y := by
  refine ⟨fun he => ?_, congrArg (hermitianPairing n)⟩
  have hp := (hermitianPairing_upper_eq_iff hn x y).mp (by rw [he])
  obtain ⟨r, a, b, rfl⟩ := split_repr hn hx
  obtain ⟨q, c, d, rfl⟩ := split_repr hn hy
  rw [split_class_projection hn, split_class_projection hn] at hp
  have hd := congrArg (fun M : HermMat n => M (alphaIdx n) (alphaIdx n)) he
  have hr : r = q := by simpa [split_matrix_apply hn, alpha_ne_beta hn] using hd
  rw [hp, hr]

theorem hermitianPairing_injective (hn : 2 ≤ n) :
    Function.Injective ((hermitianPairing n).domRestrict (splitSubspace n)) := by
  intro x y he
  exact Subtype.ext ((weilMatrix_eq_iff hn x.prop y.prop).mp he)

/-- The exceptional entries of the monomial average agree with the two
coordinates of the indicated rational Weil class when their upper entries agree. -/
theorem average_weil_offdiag (hn : 2 ≤ n) (T : Sq n) (a b : ℚ)
    (h : conj T.det = upperWeil n a b) (I J I' J' : SubsetIdx n)
    (h₁ : I.card + J.card = n) (h₂ : I'.card + J'.card = n)
    (hne : ¬ (I = I' ∧ J = J')) :
    graphAverage (monRep n) T I J I' J' =
      hermitianPairing n (a • weilRe n + b • weilIm n) (wedgeIdx I J h₁) (wedgeIdx I' J' h₂) := by
  rw [hermitianPairing_weil hn, pureBlock_apply, ← h]
  simp only [alphaIdx, betaIdx, wedgeIdx_eq]
  by_cases hs : Survives I J I' J'
  · rcases hs with he | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact (hne he).elim
    · have hu : (univ : SubsetIdx n) ≠ ∅ := fun e => alpha_ne_beta hn
        ((wedgeIdx_eq _ _).mpr ⟨e, e.symm⟩)
      simp [hu, Ne.symm hu, (average_monomial_ends T).1]
    · have hu : (univ : SubsetIdx n) ≠ ∅ := fun e => alpha_ne_beta hn
        ((wedgeIdx_eq _ _).mpr ⟨e, e.symm⟩)
      simp [hu, Ne.symm hu, (average_monomial_ends T).2]
  · rw [monomial_sl_mu4_averaging T I J I' J' hs]
    simp only [Survives, not_or] at hs
    simp only [and_assoc, ite_eq_right hs.2.1, ite_eq_right hs.2.2, add_zero]

end Proofs.Shared.SH_G2
