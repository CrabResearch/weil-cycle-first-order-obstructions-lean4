import Proofs.Shared.SH_G2_GaussianAveraging

/-!
# Paper F, Proposition 5.1

The four graph orbits on the split eightfold. Matrix indices in Lean start at zero.
The degree of a graph minor in the pullback convention of SH_G2 is the number
of second-factor rows, or equivalently the number of omitted first-factor columns.
-/

open scoped Matrix ComplexConjugate Classical
open Finset Matrix Polynomial Proofs.Shared.SH_G2

noncomputable section
namespace Proofs.WeilObstructions.WO_A3

set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {n k : ℕ}

/-! ## Monomial transport of minors -/

private lemma phase_norm (d : Mu4) : ‖phase d‖ = 1 := by
  rcases mu4_cases d with h | h | h | h <;> simp [h]

private lemma phase_inv (d : Mu4) : phase d⁻¹ = conj (phase d) := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (phase_conj d))
  rw [← map_mul, mul_inv_cancel, map_one, phase_conj]

private def minus : Mu4 := Complex.isPrimitiveRoot_I.toRootsOfUnity ^ 2

private lemma minus_val : phase minus = -1 := by
  rw [minus, map_pow]
  exact Complex.I_sq

private def rows (σ : Equiv.Perm (Fin n)) (d : Fin n → Mu4) : Sq n :=
  Matrix.of fun i j => if σ i = j then phase (d i) else 0

private lemma rows_det (σ : Equiv.Perm (Fin n)) (d : Fin n → Mu4) :
    (rows σ d).det = (∏ i, phase (d i)) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  have e : rows σ d = Matrix.of fun i j =>
      phase (d i) * ((1 : Sq n).submatrix σ id) i j := by
    ext i j : 1
    simp [rows, one_apply]
  rw [e, det_mul_column, det_permute, det_one, mul_one]

private lemma lift_rows (σ : Equiv.Perm (Fin n)) (d : Fin n → Mu4)
    (h : (rows σ d).det = 1) : ∃ g : MonSL n, monRep n g = rows σ d := by
  obtain ⟨a, ha⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (h.symm ▸ isUnit_one : IsUnit (rows σ d).det)
  refine ⟨⟨a, ?_⟩, ha⟩
  change (a.val.det = 1 ∧ IsMonomial a.val)
  rw [ha]
  exact ⟨h, (isMonomial_iff _).mpr ⟨σ, d, fun _ _ => rfl⟩⟩

private lemma lift_perm [NeZero n] (σ : Equiv.Perm (Fin n)) :
    ∃ (g : MonSL n) (d : Fin n → Mu4), monRep n g = rows σ d := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · obtain ⟨g, hg⟩ := lift_rows σ (fun _ => 1) (by simp [rows_det, h])
    exact ⟨g, _, hg⟩
  · let d : Fin n → Mu4 := fun i => if i = 0 then minus else 1
    obtain ⟨g, hg⟩ := lift_rows σ d (by
      simp [rows_det, d, apply_ite phase, minus_val, h])
    exact ⟨g, d, hg⟩

private lemma row_form (g : MonSL n) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Mu4), monRep n g = rows σ d := by
  obtain ⟨σ, d, h⟩ := (isMonomial_iff (monRep n g)).mp g.property.2
  exact ⟨σ, d, Matrix.ext fun i j => h i j⟩

private lemma rows_mul (σ : Equiv.Perm (Fin n)) (d : Fin n → Mu4) (T : Sq n)
    (i j : Fin n) : (rows σ d * T) i j = phase (d i) * T (σ i) j := by
  simp [Matrix.mul_apply, rows, ite_mul]

private lemma unitary_mon (g : MonSL n) : monRep n g * (monRep n g)ᴴ = 1 := by
  obtain ⟨σ, d, h⟩ := row_form g
  rw [h]
  ext i j : 1
  rw [rows_mul, conjTranspose_apply, Complex.star_def, one_apply]
  by_cases hij : i = j
  · subst j
    simp [rows, phase_conj]
  · simp [rows, hij, Ne.symm hij]

private lemma inv_mon (g : MonSL n) : (monRep n g)⁻¹ = (monRep n g)ᴴ :=
  Matrix.inv_eq_right_inv (unitary_mon g)

def act (g h : MonSL n) (T : Sq n) := monRep n g * T * (monRep n h)⁻¹

private lemma act_mul (a b g h : MonSL n) (T : Sq n) :
    act (a * g) (b * h) T = act a b (act g h T) := by
  simp only [act, map_mul, Matrix.mul_inv_rev, mul_assoc]

private lemma act_apply {g h : MonSL n} {σ τ : Equiv.Perm (Fin n)}
    {d e : Fin n → Mu4} (hg : monRep n g = rows σ d) (hh : monRep n h = rows τ e)
    (T : Sq n) (i j : Fin n) :
    act g h T i j = phase (d i) * (conj (phase (e j)) * T (σ i) (τ j)) := by
  rw [act, inv_mon, hg, hh, mul_assoc, rows_mul]
  simp [Matrix.mul_apply, rows, apply_ite (conj : ℂ →+* ℂ), mul_ite, mul_comm]

def gramPoly (T : Sq n) : ℂ[X] := det (1 + (X : ℂ[X]) • (Tᴴ * T).map C)

private lemma gram_act (g h : MonSL n) (T : Sq n) :
    gramPoly (act g h T) = gramPoly T := by
  have hu : (monRep n g)ᴴ * monRep n g = 1 := mul_eq_one_comm.mp (unitary_mon g)
  have hv : (monRep n h)ᴴ * monRep n h = 1 := mul_eq_one_comm.mp (unitary_mon h)
  have e : (act g h T)ᴴ * act g h T = monRep n h * (Tᴴ * T * (monRep n h)ᴴ) := by
    simp only [act, inv_mon, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]
    rw [← mul_assoc (monRep n g)ᴴ, hu, one_mul]
  let F : Sq n →+* Matrix (Fin n) (Fin n) ℂ[X] := C.mapMatrix
  unfold gramPoly
  rw [e]
  change det (1 + X • F _) = det (1 + X • F (Tᴴ * T))
  rw [map_mul, ← Matrix.mul_smul, det_one_add_mul_comm, Matrix.smul_mul, ← map_mul,
    mul_assoc (Tᴴ * T), hv, mul_one]

/-- Extend the increasing matching of two selections by matching their complements. -/
private lemma match_rows (A B : SubsetIdx n) (ha : A.card = k) (hb : B.card = k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, σ (A.orderEmbOfFin ha i) = B.orderEmbOfFin hb i := by
  let f (S : SubsetIdx n) (hs : S.card = k) : Fin k ⊕ Fin (n-k) ≃ Fin n :=
    (Equiv.sumCongr (S.orderIsoOfFin hs).toEquiv
      ((Sᶜ.orderIsoOfFin (show Sᶜ.card = n-k by rw [card_compl, Fintype.card_fin, hs])).toEquiv.trans
        (Equiv.subtypeEquivRight (fun _ => mem_compl)))).trans (Equiv.sumCompl (· ∈ S))
  refine ⟨(f A ha).symm.trans (f B hb), fun i => ?_⟩
  change f B hb ((f A ha).symm (f A ha (.inl i))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private lemma norm_minor_match [NeZero n] (S R S' R' : SubsetIdx n)
    (hs : S.card = k) (hr : R.card = k) (hs' : S'.card = k) (hr' : R'.card = k) :
    ∃ g h : MonSL n, ∀ T : Sq n, ‖minorVec (act g h T) S R‖ = ‖minorVec T S' R'‖ := by
  obtain ⟨σ, hσ⟩ := match_rows S S' hs hs'
  obtain ⟨τ, hτ⟩ := match_rows R R' hr hr'
  obtain ⟨g, d, hg⟩ := lift_perm σ
  obtain ⟨h, e, hh⟩ := lift_perm τ
  refine ⟨g, h, fun T => ?_⟩
  let M := T.submatrix (S'.orderEmbOfFin hs') (R'.orderEmbOfFin hr')
  let N := Matrix.of fun i j => conj (phase (e (R.orderEmbOfFin hr j))) * M i j
  have he : (act g h T).submatrix (S.orderEmbOfFin hs) (R.orderEmbOfFin hr) =
      Matrix.of fun i j => phase (d (S.orderEmbOfFin hs i)) * N i j := by
    ext i j : 1
    simp only [submatrix_apply, act_apply hg hh, hσ, hτ, N, M, Matrix.of_apply]
  rw [minorVec_eq _ hs hr, minorVec_eq _ hs' hr', he, det_mul_column,
    show N.det = _ from det_mul_row (fun j => conj (phase (e (R.orderEmbOfFin hr j)))) M]
  simp [norm_prod, phase_norm, M]

private def meanMinor (T : Sq n) (S R : SubsetIdx n) : ℂ :=
  (Fintype.card (MonSL n × MonSL n) : ℂ)⁻¹ * ∑ p : MonSL n × MonSL n,
    (↑(‖minorVec (act p.1 p.2 T) S R‖ ^ 2) : ℂ)

private lemma mean_eq [NeZero n] (T : Sq n) (S R S' R' : SubsetIdx n)
    (hs : S.card = k) (hr : R.card = k) (hs' : S'.card = k) (hr' : R'.card = k) :
    meanMinor T S R = meanMinor T S' R' := by
  obtain ⟨g, h, he⟩ := norm_minor_match S R S' R' hs hr hs' hr'
  unfold meanMinor
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft (g, h)) _ _ ?_
  rintro ⟨a, b⟩
  dsimp only [Equiv.coe_mulLeft, Prod.mk_mul_mk]
  rw [act_mul, he]

private lemma sum_mean (T : Sq n) (k : ℕ) :
    (∑ R ∈ univ.powersetCard k, ∑ S ∈ univ.powersetCard k, meanMinor T S R) =
      (gramPoly T).coeff k := by
  let P := (univ : SubsetIdx n).powersetCard k
  simp only [meanMinor, ← mul_sum]
  rw [show (∑ R ∈ P, ∑ S ∈ P, ∑ p : MonSL n × MonSL n,
        (↑(‖minorVec (act p.1 p.2 T) S R‖ ^ 2) : ℂ)) =
      ∑ p : MonSL n × MonSL n, (gramPoly T).coeff k by
        simp_rw [sum_comm (s := P) (t := (univ : Finset (MonSL n × MonSL n)))]
        refine sum_congr rfl fun p _ => ?_
        rw [← gram_act p.1 p.2 T, gramPoly, cauchy_binet_minors]
        simp only [Complex.ofReal_sum, P]]
  simp [nsmul_eq_mul, ← mul_assoc]

/-- The two independent determinant-corrected permutations equalize every
diagonal of a given bidegree. This applies to arbitrary complex matrices. -/
theorem diagonal_average [NeZero n] (T : Sq n) (I J : SubsetIdx n)
    (h : I.card + J.card = n) :
    graphAverage (monRep n) T I J I J =
      (gramPoly T).coeff J.card / (n.choose J.card : ℂ)^2 := by
  have hr : Iᶜ.card = J.card := by rw [card_compl, Fintype.card_fin]; omega
  have he : graphAverage (monRep n) T I J I J = meanMinor T J Iᶜ := by
    simp only [graphAverage, meanMinor, Complex.mul_conj, ← Complex.sq_norm, norm_graphEntry, act]
  have hd : (n.choose J.card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show J.card ≤ n by omega)).ne'
  rw [he, eq_div_iff (pow_ne_zero _ hd), ← sum_mean]
  symm
  let P := (univ : SubsetIdx n).powersetCard J.card
  calc
    _ = ∑ _R ∈ P, ∑ _S ∈ P, meanMinor T J Iᶜ := by
      refine sum_congr rfl fun R hR => sum_congr rfl fun S hS => ?_
      exact mean_eq T S R J Iᶜ (mem_powersetCard.mp hS).2 (mem_powersetCard.mp hR).2 rfl hr
    _ = _ := by simp [P, card_powersetCard, nsmul_eq_mul]; ring

/-! ## The four columns of the Cauchy–Binet calculation -/

abbrev Idx := Fin 4
abbrev Mat := Sq 4

def shear (a b : ℕ) : Mat := 1 + single 0 1 (a : ℂ) + single 2 3 (b : ℂ)

def T0 : Mat := 1
def T1 : Mat := 1 + single 0 1 2
def T2 : Mat := 1 + single 0 1 8
def T3 : Mat := 1 + single 0 1 2 + single 2 3 2

def T : Fin 4 → Mat := ![T0, T1, T2, T3]

def weights : Fin 4 → ℕ := ![47, 16, 17, 48]

def numerators : Matrix (Fin 5) (Fin 4) ℕ :=
  !![1, 1, 1, 1; 4, 8, 68, 12; 6, 14, 134, 38; 4, 8, 68, 12; 1, 1, 1, 1]

private lemma det_blocks {R : Type} [CommRing R] (A : Matrix Idx Idx R)
    (h₀ : A 2 0 = 0) (h₁ : A 2 1 = 0) (h₂ : A 3 0 = 0) (h₃ : A 3 1 = 0) :
    A.det = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (A 2 2 * A 3 3 - A 2 3 * A 3 2) := by
  let e : Fin 2 ⊕ Fin 2 ≃ Idx := finSumFinEquiv
  have he : A.submatrix e e = fromBlocks
      !![A 0 0, A 0 1; A 1 0, A 1 1] !![A 0 2, A 0 3; A 1 2, A 1 3]
      0 !![A 2 2, A 2 3; A 3 2, A 3 3] := by
    ext (i | i) (j | j) : 1 <;> fin_cases i <;> fin_cases j <;>
      first | rfl | exact h₀ | exact h₁ | exact h₂ | exact h₃
  rw [← det_submatrix_equiv_self e, he, det_fromBlocks_zero₂₁, det_fin_two, det_fin_two]
  rfl

private lemma shear_det (a b : ℕ) : (shear a b).det = 1 := by
  apply (det_blocks _ ?_ ?_ ?_ ?_).trans <;> norm_num [shear, single_apply, one_apply]

theorem shear_gram (a b : ℕ) :
    gramPoly (shear a b) =
      ((1 + X)^2 + C (a : ℂ)^2 * X) * ((1 + X)^2 + C (b : ℂ)^2 * X) := by
  unfold gramPoly
  refine (det_blocks _ ?_ ?_ ?_ ?_).trans ?_ <;>
    norm_num [shear, single_apply, one_apply, Matrix.mul_apply, Fin.sum_univ_succ,
      Complex.star_def]
  ring

private lemma reps (o : Fin 4) :
    T o = shear (![0,2,8,2] o) (![0,0,0,2] o) := by
  fin_cases o <;> norm_num [T, T0, T1, T2, T3, shear]

theorem det_T (o : Fin 4) : (T o).det = 1 := by rw [reps, shear_det]

private lemma poly_T (o : Fin 4) :
    gramPoly (T o) = 1 + C (numerators 1 o : ℂ) * X^1 +
      C (numerators 2 o : ℂ) * X^2 + C (numerators 3 o : ℂ) * X^3 + X^4 := by
  rw [reps, shear_gram]
  fin_cases o <;> norm_num [numerators, map_ofNat] <;> ring

theorem gram_coeff (o : Fin 4) (k : Fin 5) :
    (gramPoly (T o)).coeff k.val = (numerators k o : ℂ) := by
  rw [poly_T]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_one]
  fin_cases k <;> norm_num [numerators] <;> fin_cases o <;> norm_num

theorem cauchy_binet_table (o : Fin 4) (k : Fin 5) :
    (∑ R ∈ univ.powersetCard k.val, ∑ S ∈ univ.powersetCard k.val,
      ‖minorVec (T o) S R‖ ^ 2) = (numerators k o : ℝ) := by
  have h := gram_coeff o k
  rw [gramPoly, cauchy_binet_minors] at h
  exact_mod_cast h

theorem weighted_table : numerators *ᵥ weights = 128 • ![1,16,36,16,1] := by
  funext k
  fin_cases k <;> decide

theorem orbit_diagonal (o : Fin 4) (I J : SubsetIdx 4) (h : I.card + J.card = 4) :
    graphAverage (monRep 4) (T o) I J I J =
      (numerators ⟨J.card, by omega⟩ o : ℂ) / (Nat.choose 4 J.card : ℂ)^2 := by
  rw [diagonal_average _ _ _ h, gram_coeff o ⟨J.card, by omega⟩]

/-- The table is palindromic, so indexing by the z degree as in the paper
gives the same coefficient as the complementary SH_G2 minor convention. -/
theorem orbit_diagonal_z (o : Fin 4) (I J : SubsetIdx 4) (h : I.card + J.card = 4) :
    graphAverage (monRep 4) (T o) I J I J =
      (numerators ⟨I.card, by omega⟩ o : ℂ) / (Nat.choose 4 I.card : ℂ)^2 := by
  have hp : ∀ a b : Fin 5, a.val + b.val = 4 → ∀ p, numerators a p = numerators b p := by
    intro a b
    fin_cases a <;> fin_cases b <;> norm_num [numerators]
  have hc : Nat.choose 4 J.card = Nat.choose 4 I.card := by
    rw [show J.card = 4 - I.card by omega, Nat.choose_symm (by omega)]
  rw [orbit_diagonal o I J h, hc, hp ⟨I.card, by omega⟩ ⟨J.card, by omega⟩ h o]

/-! ## The cycle and its Hermitian class -/

/-- Evaluate the rational cycle on a function of graph matrices. Each of the
four weights multiplies the uniform average on a pair of monomial groups. -/
def Zstar (F : Mat → ℂ) : ℂ :=
  (∑ o, (weights o : ℂ) * ((Fintype.card (MonSL 4 × MonSL 4) : ℂ)⁻¹ *
    ∑ p : MonSL 4 × MonSL 4, F (act p.1 p.2 (T o)))) / 128

def InCycle (S : Mat) : Prop := ∃ (o : Fin 4) (g h : MonSL 4), S = act g h (T o)

theorem positive_weights (o : Fin 4) : 0 < weights o := by fin_cases o <;> decide

def Zentry (I J I' J' : SubsetIdx 4) : ℂ :=
  Zstar fun S => graphEntry S I J * conj (graphEntry S I' J')

theorem Zentry_eq (I J I' J' : SubsetIdx 4) :
    Zentry I J I' J' =
      (∑ o, (weights o : ℂ) * graphAverage (monRep 4) (T o) I J I' J') / 128 := rfl

theorem Zstar_mixed (I J I' J' : SubsetIdx 4) (hs : ¬ Survives I J I' J') :
    Zentry I J I' J' = 0 := by
  simp [Zentry_eq, fun o => (averaging_four (T o) I J I' J' hs).2]

theorem Zstar_ends :
    Zentry univ ∅ ∅ univ = 1 ∧ Zentry ∅ univ univ ∅ = 1 := by
  norm_num [Zentry_eq, fun o => (average_monomial_ends (T o)).1,
    fun o => (average_monomial_ends (T o)).2, det_T, Fin.sum_univ_succ, weights]

private lemma weighted_coeff (k : Fin 5) :
    (∑ o, (weights o : ℂ) * ((numerators k o : ℂ) / (Nat.choose 4 k.val : ℂ)^2)) / 128 = 1 := by
  have hw : ∑ o, weights o * numerators k o = 128 * (Nat.choose 4 k.val)^2 := by
    rw [show (∑ o, weights o * numerators k o) = (numerators *ᵥ weights) k from
      sum_congr rfl (fun _ _ => mul_comm _ _), weighted_table]
    fin_cases k <;> decide
  have hn : (Nat.choose 4 k.val : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (show k.val ≤ 4 by omega)).ne'
  have hw' := congrArg (Nat.cast : ℕ → ℂ) hw
  push_cast at hw'
  simp_rw [← mul_div_assoc, ← Finset.sum_div, hw']
  field_simp

theorem Zstar_diagonal (I J : SubsetIdx 4) (h : I.card + J.card = 4) :
    Zentry I J I J = 1 := by
  rw [Zentry_eq]
  simp_rw [fun o => orbit_diagonal o I J h]
  exact weighted_coeff ⟨J.card, by omega⟩

private lemma undo_map {α β : Type} (e : α ≃ β) (s : Finset α) :
    (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
  ext i
  simp

private def splitSet (s : HolIdx 4) : Finset (Idx ⊕ Idx) :=
  s.val.map (Specs.SplitUnitaryDomain.idxEquiv 4).symm.toEmbedding

private lemma all_wedges (s : HolIdx 4) :
    ∃ (I J : SubsetIdx 4) (h : I.card + J.card = 4), s = wedgeIdx I J h := by
  refine ⟨(splitSet s).toLeft, (splitSet s).toRight, ?_, ?_⟩
  · rw [card_toLeft_add_card_toRight, splitSet, card_map, s.prop]
  · apply Subtype.ext
    simp [wedgeIdx, toLeft_disjSum_toRight, splitSet]
    exact (undo_map (Specs.SplitUnitaryDomain.idxEquiv 4).symm _).symm

def Zmatrix : HermMat 4 := Matrix.of fun s t =>
  Zentry (splitSet s).toLeft (splitSet s).toRight (splitSet t).toLeft (splitSet t).toRight

theorem Zmatrix_apply (I J I' J' : SubsetIdx 4) (h : I.card + J.card = 4)
    (h' : I'.card + J'.card = 4) :
    Zmatrix (wedgeIdx I J h) (wedgeIdx I' J' h') = Zentry I J I' J' := by
  simp [Zmatrix, splitSet, wedgeIdx, undo_map]

theorem Zstar_matrix : Zmatrix = 1 + pureBlock 4 1 := by
  ext s t : 1
  obtain ⟨I, J, h, rfl⟩ := all_wedges s
  obtain ⟨I', J', h', rfl⟩ := all_wedges t
  rw [Zmatrix_apply, Matrix.add_apply, one_apply, pureBlock_apply]
  by_cases he : I = I' ∧ J = J'
  · obtain ⟨rfl, rfl⟩ := he
    have hne := alpha_ne_beta (show 2 ≤ 4 by decide)
    rw [Zstar_diagonal I J h, ite_eq_left rfl, ite_eq_right (fun e => hne (e.1.symm.trans e.2)),
      ite_eq_right (fun e => hne (e.2.symm.trans e.1)), add_zero, add_zero]
  rw [ite_eq_right (mt (wedgeIdx_eq h h').mp he), zero_add]
  simp only [alphaIdx, betaIdx, wedgeIdx_eq]
  have hu : (univ : SubsetIdx 4) ≠ ∅ := by decide
  by_cases hs : Survives I J I' J'
  · rcases hs with e | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
    · exact (he e).elim
    · simp [Zstar_ends.1, hu]
    · simp [Zstar_ends.2, Ne.symm hu]
  rw [Zstar_mixed _ _ _ _ hs]
  simp only [Survives, not_or] at hs
  simp only [and_assoc, ite_eq_right hs.2.1, ite_eq_right hs.2.2, add_zero]

theorem Zstar_class :
    Zmatrix = hermitianPairing 4 (thetaClass 4 + (1/8 : ℚ) • weilRe 4) := by
  have e := splitMatrix_class (show 2 ≤ 4 by decide) 1 (1/8) 0
  rw [upperWeil_four] at e
  norm_num at e
  rw [map_add, map_smul]
  exact Zstar_matrix.trans e.symm

theorem Zstar_Weil_ne_zero : (1/8 : ℚ) • weilRe 4 ≠ 0 := by
  intro he
  have eq := Zstar_class
  rw [he, add_zero, theta_divided_matrix] at eq
  have hv := congrArg (fun M : HermMat 4 => M (alphaIdx 4) (betaIdx 4)) eq
  rw [one_apply, ite_eq_right (alpha_ne_beta (by decide)), alphaIdx, betaIdx,
    Zmatrix_apply, Zstar_ends.1] at hv
  exact one_ne_zero hv

/-! ## Rank one and the size-eight congruence -/

open scoped Matrix.Norms.L2Operator
open Proofs.CMDegrees.CM_G1a (GI)

def minor2 (A : Mat) (i j k l : Idx) : ℂ := A i k * A j l - A i l * A j k

theorem rank_one_factor {A : Mat} (hr : A.rank ≤ 1) :
    ∃ u v : Idx → ℂ, A = vecMulVec u v := by
  rw [rank_eq_finrank_span_cols] at hr
  obtain ⟨u, hu⟩ := finrank_le_one_iff.mp hr
  have col (j : Idx) : ∃ c : ℂ, c • u.val = A.col j := by
    obtain ⟨c, hc⟩ := hu ⟨A.col j, Submodule.subset_span (Set.mem_range_self j)⟩
    exact ⟨c, congrArg Subtype.val hc⟩
  choose v hv using col
  refine ⟨u.val, v, ?_⟩
  ext i j : 1
  exact (congrFun (hv j) i).symm.trans (mul_comm _ _)

theorem rank_le_one_iff (A : Mat) :
    A.rank ≤ 1 ↔ ∀ i j k l, minor2 A i j k l = 0 := by
  constructor
  · intro h
    obtain ⟨u, v, rfl⟩ := rank_one_factor h
    intro i j k l
    simp only [minor2, vecMulVec_apply]
    ring
  · intro h
    by_cases hz : ∀ i j, A i j = 0
    · rw [show A = 0 from Matrix.ext hz, Matrix.rank_zero]
      decide
    push Not at hz
    obtain ⟨i, j, hij⟩ := hz
    have he : A = vecMulVec (fun a => A a j) (fun b => A i b / A i j) := by
      ext a b : 1
      rw [vecMulVec_apply, ← mul_div_assoc, eq_div_iff hij]
      exact sub_eq_zero.mp (h a i b j)
    rw [he]
    exact rank_vecMulVec_le _ _

theorem norm_mon_sub_one (g : MonSL 4) : ‖monRep 4 g - 1‖ ≤ 2 := by
  have hu : monRep 4 g ∈ unitary Mat :=
    ⟨mul_eq_one_comm.mp (unitary_mon g), unitary_mon g⟩
  refine (norm_sub_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary hu, norm_one]
  norm_num

private lemma column_two (A : Mat) (ha : ‖A‖ ≤ 2) (i j k : Idx) (hij : i ≠ j) :
    ‖A i k‖^2 + ‖A j k‖^2 ≤ 4 := by
  let x : EuclideanSpace ℂ Idx := EuclideanSpace.single k 1
  have hx : ‖x‖ = 1 := by simp [x]
  have he : A *ᵥ x.ofLp = A.col k := by
    change A *ᵥ Pi.single k 1 = _
    rw [mulVec_single, MulOpposite.op_one, one_smul]
  have hm := Matrix.l2_opNorm_mulVec A x
  rw [hx, mul_one, he] at hm
  have hs := pow_le_pow_left₀ (norm_nonneg _) (hm.trans ha) 2
  rw [EuclideanSpace.norm_sq_eq] at hs
  have hsub : ∑ a ∈ ({i,j} : Finset Idx), ‖A a k‖^2 ≤ ∑ a, ‖A a k‖^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
  rw [sum_pair hij] at hsub
  exact hsub.trans (by norm_num at hs; exact hs)

theorem minor2_bound (A : Mat) (ha : ‖A‖ ≤ 2) (i j k l : Idx) :
    ‖minor2 A i j k l‖ ≤ 4 := by
  by_cases he : i = j
  · subst j
    simp [minor2, mul_comm]
  unfold minor2
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  nlinarith [column_two A ha i j k he, column_two A ha i j l he,
    sq_nonneg (‖A i k‖ - ‖A j l‖), sq_nonneg (‖A i l‖ - ‖A j k‖)]

private lemma phase_GI (d : Mu4) : phase d ∈ GI := by
  have hi : Complex.I ∈ GI := ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
  rcases mu4_cases d with h | h | h | h <;> rw [h]
  · exact GI.one_mem
  · exact hi
  · exact GI.neg_mem GI.one_mem
  · exact GI.neg_mem hi

private lemma mon_GI (g : MonSL 4) (i j : Idx) : monRep 4 g i j ∈ GI := by
  obtain ⟨σ, d, he⟩ := row_form g
  rw [he, rows, Matrix.of_apply]
  split
  · exact phase_GI _
  · exact GI.zero_mem

private lemma small_GI {z : ℂ} (hz : z ∈ GI) (h : ‖z‖ < 1) : z = 0 := by
  have small (r : ℝ) (hr : ∃ a : ℤ, r = a) (hb : |r| < 1) : r = 0 := by
    obtain ⟨a, rfl⟩ := hr
    have ha : |a| < 1 := by exact_mod_cast hb
    have := abs_lt.mp ha
    simp [show a = 0 by omega]
  change Specs.SplitUnitaryDomain.isGaussianInt z at hz
  exact Complex.ext (small _ hz.1 ((Complex.abs_re_le_norm z).trans_lt h))
    (small _ hz.2 ((Complex.abs_im_le_norm z).trans_lt h))

/-- The small-minor argument needs both the metric and the arithmetic hypotheses. -/
theorem rank_le_one_of_eight (A : Mat) (ha : ‖A‖ ≤ 2)
    (hd : ∀ i j k l, ∃ z ∈ GI, minor2 A i j k l = 8 * z) : A.rank ≤ 1 := by
  apply (rank_le_one_iff A).mpr
  intro i j k l
  obtain ⟨z, hz, he⟩ := hd i j k l
  have hb := minor2_bound A ha i j k l
  rw [he, norm_mul] at hb
  norm_num at hb
  rw [he, small_GI hz (by linarith), mul_zero]

private lemma divisible_minor {A B : Mat}
    (ha : ∀ i j, A i j ∈ GI) (hb : ∀ i j, B i j ∈ GI)
    (hr : (A + (8 : ℂ) • B).rank ≤ 1) (i j k l : Idx) :
    ∃ z ∈ GI, minor2 A i j k l = 8 * z := by
  have h := (rank_le_one_iff _).mp hr i j k l
  simp only [minor2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h
  refine ⟨(A i l * B j k + B i l * A j k + 8 * B i l * B j k) -
    (A i k * B j l + B i k * A j l + 8 * B i k * B j l), ?_, ?_⟩
  · have h8 : (8 : ℂ) ∈ GI := ⟨⟨8, by norm_num⟩, ⟨0, by norm_num⟩⟩
    exact GI.sub_mem
      (GI.add_mem (GI.add_mem (GI.mul_mem (ha _ _) (hb _ _)) (GI.mul_mem (hb _ _) (ha _ _)))
        (GI.mul_mem (GI.mul_mem h8 (hb _ _)) (hb _ _)))
      (GI.add_mem (GI.add_mem (GI.mul_mem (ha _ _) (hb _ _)) (GI.mul_mem (hb _ _) (ha _ _)))
        (GI.mul_mem (GI.mul_mem h8 (hb _ _)) (hb _ _)))
  · unfold minor2
    linear_combination h

private lemma det_rank_one (u v : Idx → ℂ) :
    (1 + vecMulVec u v).det = 1 + ∑ i, u i * v i := by
  let A : Matrix Idx (Fin 1) ℂ := Matrix.of fun i _ => u i
  let B : Matrix (Fin 1) Idx ℂ := Matrix.of fun _ j => v j
  have he : vecMulVec u v = A * B := by
    ext i j : 1
    simp [Matrix.mul_apply, A, B, vecMulVec_apply]
  rw [he, det_one_add_mul_comm, det_fin_one]
  simp [Matrix.mul_apply, B, A, mul_comm]

/-- A determinant-one monomial unitary cannot be a nontrivial rank-one
perturbation of the identity. The determinant lemma forces trace four. -/
theorem mon_eq_one (g : MonSL 4) (hr : (monRep 4 g - 1).rank ≤ 1) : monRep 4 g = 1 := by
  obtain ⟨u, v, he⟩ := rank_one_factor hr
  have hd : (monRep 4 g).det = 1 := g.property.1
  have hs : ∑ i, ((monRep 4 g - 1) i i).re = 0 := by
    have hd' : (1 + vecMulVec u v).det = 1 := by rw [← he, add_comm, sub_add_cancel, hd]
    rw [det_rank_one, add_eq_left] at hd'
    rw [← Complex.re_sum, he]
    simp only [vecMulVec_apply, hd', Complex.zero_re]
  obtain ⟨σ, d, h⟩ := row_form g
  rw [h] at hs ⊢
  have hn (i : Idx) (_ : i ∈ univ) : ((rows σ d - 1) i i).re ≤ 0 := by
    by_cases hi : σ i = i <;> rcases mu4_cases (d i) with a | a | a | a <;>
      norm_num [rows, hi, a]
  ext i j : 1
  have hi := (sum_eq_zero_iff_of_nonpos hn).mp hs i (mem_univ _)
  by_cases hi' : σ i = i
  · have hv : phase (d i) = 1 := by
      rcases mu4_cases (d i) with a | a | a | a
      · exact a
      all_goals norm_num [rows, hi', a] at hi
    simp [rows, hi', hv, one_apply]
  · simp [rows, hi'] at hi

private lemma act_one (g h : MonSL 4) : act g h 1 = monRep 4 (g * h⁻¹) := by
  have he : (monRep 4 h)⁻¹ = monRep 4 h⁻¹ :=
    Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])
  rw [act, mul_one, he, map_mul]

private lemma act_unit {g h : MonSL 4} {σ τ : Equiv.Perm Idx} {d e : Idx → Mu4}
    (hg : monRep 4 g = rows σ d) (hh : monRep 4 h = rows τ e)
    (a b : Idx) (s : ℂ) :
    act g h (1 + single a b s) = monRep 4 (g * h⁻¹) +
      s • single (σ.symm a) (τ.symm b) (phase (d (σ.symm a) * (e (τ.symm b))⁻¹)) := by
  rw [← act_one]
  ext i j : 1
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, act_apply hg hh,
    single_apply, Equiv.symm_apply_eq, map_mul, phase_inv]
  by_cases hi : a = σ i
  · by_cases hj : b = τ j
    · subst a b
      simp only [Equiv.symm_apply_apply, ite_true, and_self]
      ring
    · simp [hj]
  · simp [hi]

theorem large_orbit_form (g h : MonSL 4) :
    ∃ (a b : Idx) (v : Mu4), act g h T2 =
      monRep 4 (g * h⁻¹) + (8 : ℂ) • single a b (phase v) := by
  obtain ⟨σ, d, hg⟩ := row_form g
  obtain ⟨τ, e, hh⟩ := row_form h
  exact ⟨_, _, _, act_unit hg hh 0 1 8⟩

private lemma single_GI {z : ℂ} (hz : z ∈ GI) (a b i j : Idx) :
    (single a b z : Mat) i j ∈ GI := by
  rw [single_apply]
  split
  · exact hz
  · exact GI.zero_mem

theorem large_orbit_rank (g h : MonSL 4) (hr : (act g h T2 - T2).rank ≤ 1) :
    (monRep 4 (g * h⁻¹) - 1).rank ≤ 1 := by
  obtain ⟨a, b, v, he⟩ := large_orbit_form g h
  let B : Mat := single a b (phase v) - single 0 1 1
  have hd : act g h T2 - T2 = (monRep 4 (g * h⁻¹) - 1) + (8 : ℂ) • B := by
    rw [he, T2]
    have hs : (8 : ℂ) • (single 0 1 1 : Mat) = single 0 1 8 := by
      ext i j : 1
      simp [single_apply]
    unfold B
    rw [smul_sub, hs]
    abel
  rw [hd] at hr
  apply rank_le_one_of_eight _ (norm_mon_sub_one _)
  refine divisible_minor ?_ ?_ hr
  · intro i j
    rw [Matrix.sub_apply]
    apply GI.sub_mem (mon_GI _ _ _)
    rw [one_apply]
    split
    · exact GI.one_mem
    · exact GI.zero_mem
  · exact fun i j => GI.sub_mem (single_GI (phase_GI v) a b i j) (single_GI GI.one_mem 0 1 i j)

theorem large_orbit_missing (g h : MonSL 4) (hr : (act g h T2 - T2).rank ≤ 1) :
    act g h T2 2 3 = 0 := by
  obtain ⟨a, b, v, he⟩ := large_orbit_form g h
  rw [mon_eq_one _ (large_orbit_rank g h hr)] at he
  have hz := (rank_le_one_iff _).mp hr 0 2 1 3
  rw [he] at hz ⊢
  by_cases hab : a = 2 ∧ b = 3
  · obtain ⟨rfl, rfl⟩ := hab
    norm_num [minor2, T2, single_apply, one_apply] at hz ⊢
    exact hz
  · norm_num [single_apply, one_apply, hab]

private lemma norm_act (g h : MonSL 4) (A : Mat) (i j : Idx) :
    ∃ a b, ‖act g h A i j‖ = ‖A a b‖ := by
  obtain ⟨σ, d, hg⟩ := row_form g
  obtain ⟨τ, e, hh⟩ := row_form h
  exact ⟨σ i, τ j, by simp [act_apply hg hh, phase_norm]⟩

theorem other_entries (o : Fin 4) (ho : o ≠ 2) (g h : MonSL 4) (i j : Idx) :
    ‖act g h (T o) i j‖ ≤ 2 ∧ (act g h (T o) i j ≠ 0 → 1 ≤ ‖act g h (T o) i j‖) := by
  obtain ⟨a,b,he⟩ := norm_act g h (T o) i j
  rw [← norm_ne_zero_iff, he]
  fin_cases o
  · simp [T, T0, one_apply]
    split <;> norm_num
    assumption
  · by_cases h : (0 : Idx) = a ∧ (1 : Idx) = b
    · obtain ⟨rfl, rfl⟩ := h
      norm_num [T, T1, one_apply, single_apply]
    · norm_num [T, T1, one_apply, single_apply, h]
      split <;> norm_num
      assumption
  · exact (ho rfl).elim
  · by_cases h : (0 : Idx) = a ∧ (1 : Idx) = b
    · obtain ⟨rfl, rfl⟩ := h
      norm_num [T, T3, one_apply, single_apply]
    by_cases h' : (2 : Idx) = a ∧ (3 : Idx) = b
    · obtain ⟨rfl, rfl⟩ := h'
      norm_num [T, T3, one_apply, single_apply]
    · norm_num [T, T3, one_apply, single_apply, h, h']
      split <;> norm_num
      assumption

/-- The two products from rows 1,3 and columns 2,4 in the paper.
These estimates apply to the other three orbits when the 34 entry is nonzero. -/
theorem shear_bounds {S : Mat} (ho : ∃ (o : Fin 4) (g h : MonSL 4), o ≠ 2 ∧ S = act g h (T o))
    (hne : S 2 3 ≠ 0) :
    6 ≤ ‖(S - T2) 0 1 * (S - T2) 2 3‖ ∧ ‖(S - T2) 0 3 * (S - T2) 2 1‖ ≤ 4 := by
  obtain ⟨o, g, h, ho, rfl⟩ := ho
  have hb := other_entries o ho g h
  have h12 : 6 ≤ ‖act g h (T o) 0 1 - 8‖ := by
    have ha := norm_sub_norm_le (8 : ℂ) (act g h (T o) 0 1)
    rw [norm_sub_rev] at ha
    norm_num at ha
    linarith [(hb 0 1).1]
  norm_num [T2, single_apply, one_apply, norm_mul]
  constructor
  · exact (show (6 : ℝ) ≤ 6 * 1 by norm_num).trans
      (mul_le_mul h12 ((hb 2 3).2 hne) zero_le_one (norm_nonneg _))
  · exact (mul_le_mul (hb 0 3).1 (hb 2 1).1 (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem neighbor_missing {S : Mat} (hS : InCycle S) (hr : (S - T2).rank ≤ 1) : S 2 3 = 0 := by
  obtain ⟨o, g, h, rfl⟩ := hS
  by_cases ho : o = 2
  · subst o
    exact large_orbit_missing g h hr
  by_contra hn
  have hb := shear_bounds ⟨o, g, h, ho, rfl⟩ hn
  have he := sub_eq_zero.mp ((rank_le_one_iff _).mp hr 0 2 1 3)
  rw [he] at hb
  linarith [hb.1, hb.2]

/-! ## The normal equation at the large shear -/

def boundary (u ℓ : Idx → ℂ) : Mat := vecMulVec u (fun j => conj (ℓ j))

theorem boundary_missing {S : Mat} (hS : InCycle S) {u ℓ : Idx → ℂ}
    (he : S - T2 = vecMulVec u ℓ) : boundary u ℓ 2 3 = 0 := by
  have hr : (S - T2).rank ≤ 1 := he.symm ▸ rank_vecMulVec_le u ℓ
  have h := congrArg (fun A : Mat => A 2 3) he
  norm_num [neighbor_missing hS hr, T2, single_apply, one_apply] at h
  simpa [boundary, vecMulVec_apply] using h.symm

def normal (A M : Mat) : Mat := Mᵀ - A * M * A.map conj

def E43 : Mat := single 3 2 1

theorem obstruction_E43 : normal T2 E43 2 3 = 1 := by
  norm_num [normal, E43, T2, Matrix.mul_apply, Fin.sum_univ_succ, single_apply, one_apply]

/-- Even independently chosen coefficients for repeated incident divisors
cannot balance the equation at this vertex, for any nonzero weight. -/
theorem nonbalance {ι : Type} (s : Finset ι) (S : ι → Mat) (u ℓ : ι → Idx → ℂ)
    (hS : ∀ i ∈ s, InCycle (S i)) (he : ∀ i ∈ s, S i - T2 = vecMulVec (u i) (ℓ i))
    (c : ι → ℂ) (m : ℂ) (hm : m ≠ 0) :
    (∑ i ∈ s, c i • boundary (u i) (ℓ i)) ≠ (-m) • normal T2 E43 := by
  intro h
  have hz := congrArg (fun A : Mat => A 2 3) h
  change (∑ i ∈ s, c i • boundary (u i) (ℓ i)) 2 3 = _ at hz
  rw [Matrix.sum_apply, sum_eq_zero (fun i hi => by
    rw [Matrix.smul_apply, boundary_missing (hS i hi) (he i hi), smul_zero])] at hz
  simp [obstruction_E43, hm] at hz

theorem T2_mem : InCycle T2 := ⟨2, 1, 1, by change T2 = act 1 1 T2; simp [act]⟩

/-! ## Connectivity of the graph directions -/

/-- Paths stay in the support. Each step changes the graph by rank exactly one. -/
def Adjacent (A B : Mat) : Prop := InCycle A ∧ InCycle B ∧ (B - A).rank = 1

abbrev Path (A B : Mat) := Relation.ReflTransGen Adjacent A B

private lemma rank_zero_iff (A : Mat) : A.rank = 0 ↔ A = 0 := by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, ← Matrix.toLin'_apply']
  exact Matrix.toLin'.map_eq_zero_iff

private lemma flip_rank {A B : Mat} (h : (B - A).rank ≤ 1) : (A - B).rank ≤ 1 := by
  apply (rank_le_one_iff _).mpr
  intro i j k l
  rw [← neg_sub]
  simpa only [minor2, Matrix.neg_apply, neg_mul_neg] using (rank_le_one_iff _).mp h i j k l

private lemma link {A B : Mat} (ha : InCycle A) (hb : InCycle B) (h : (B - A).rank ≤ 1) :
    Path A B := by
  by_cases he : B = A
  · subst B
    exact .refl
  have hn : (B - A).rank ≠ 0 := mt (rank_zero_iff _).mp (mt sub_eq_zero.mp he)
  exact .single ⟨ha, hb, by omega⟩

private lemma reverse_path {A B : Mat} (p : Path A B) : Path B A := by
  induction p with
  | refl => exact .refl
  | tail p h ih => exact (link h.2.1 h.1 (flip_rank h.2.2.le)).trans ih

private lemma in_act (g h : MonSL 4) {A : Mat} (ha : InCycle A) : InCycle (act g h A) := by
  obtain ⟨o, a, b, rfl⟩ := ha
  exact ⟨o, g*a, h*b, (act_mul _ _ _ _ _).symm⟩

private lemma translate (g h : MonSL 4) {A B : Mat} (p : Path A B) :
    Path (act g h A) (act g h B) := by
  induction p with
  | refl => exact .refl
  | @tail b c p e ih =>
    apply ih.trans
    apply link (in_act g h e.1) (in_act g h e.2.1)
    rw [act, act, ← sub_mul, ← mul_sub]
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans e.2.2.le)

private lemma rep_mem (o : Fin 4) : InCycle (T o) := ⟨o, 1, 1, by simp [act]⟩

private lemma one_mem : InCycle 1 := rep_mem 0

private lemma mon_mem (g : MonSL 4) : InCycle (monRep 4 g) :=
  ⟨0, g, 1, by change monRep 4 g = act g 1 1; simp [act]⟩

private lemma single_rank (i j : Idx) (z : ℂ) : (single i j z : Mat).rank ≤ 1 := by
  have he : (single i j z : Mat) =
      vecMulVec (fun a => if i = a then z else 0) (fun b => if j = b then 1 else 0) := by
    ext a b : 1
    by_cases hi : i = a <;> by_cases hj : j = b <;> simp [vecMulVec_apply, hi, hj]
  rw [he]
  exact rank_vecMulVec_le _ _

theorem representative_paths (o : Fin 4) : Path 1 (T o) := by
  have p : Path 1 T1 := link one_mem (rep_mem 1) (by
    rw [T1, add_sub_cancel_left]
    exact single_rank _ _ _)
  fin_cases o
  · exact .refl
  · exact p
  · apply p.trans
    apply link (rep_mem 1) (rep_mem 2)
    change (T2 - T1).rank ≤ 1
    have he : T2 - T1 = single 0 1 6 := by
      ext i j : 1
      simp only [T2, T1, Matrix.sub_apply, Matrix.add_apply, single_apply]
      split <;> ring
    rw [he]
    exact single_rank _ _ _
  · apply p.trans
    apply link (rep_mem 1) (rep_mem 3)
    change (T3 - T1).rank ≤ 1
    rw [T3, T1, add_sub_cancel_left]
    exact single_rank _ _ _

private lemma two_positions (i j : Idx) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm Idx, σ i = 0 ∧ σ j = 1 := by
  let e := Equiv.swap i (0 : Idx)
  have he : e i = 0 := Equiv.swap_apply_left _ _
  have hn : 0 ≠ e j := he ▸ e.injective.ne hij
  exact ⟨e.trans (Equiv.swap (e j) 1), by
    rw [Equiv.trans_apply, he, Equiv.swap_apply_of_ne_of_ne hn (by decide)],
    Equiv.swap_apply_left _ _⟩

/-- A spare coordinate pays for the determinant sign, without changing the
prescribed relative phase at the two positions. -/
theorem small_shear_mem (i j : Idx) (hij : i ≠ j) (u : Mu4) :
    InCycle (1 + single i j (2 * phase u)) := by
  obtain ⟨σ, hi, hj⟩ := two_positions i j hij
  obtain ⟨k, hki, hkj⟩ := (show ∀ a b : Idx, ∃ k : Idx, k ≠ a ∧ k ≠ b by decide) i j
  obtain ⟨v, hv⟩ : ∃ v : Mu4, phase v * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
    · exact ⟨1, by simp [e]⟩
    · exact ⟨minus, by simp [e, minus_val]⟩
  let d : Idx → Mu4 := fun a =>
    (if a = i then u else 1) * (if a = k then u⁻¹ * v else 1)
  have hd : (rows σ d).det = 1 := by
    rw [rows_det, ← map_prod]
    have hp : ∏ x, d x = v := by
      unfold d
      rw [prod_mul_distrib]
      simp
    rwa [hp]
  obtain ⟨g, hg⟩ := lift_rows σ d hd
  refine ⟨1, g, g, ?_⟩
  change _ = act g g (1 + single 0 1 2)
  rw [act_unit hg hg, σ.symm_apply_eq.mpr hi.symm, σ.symm_apply_eq.mpr hj.symm]
  simp [d, Ne.symm hij, Ne.symm hki, Ne.symm hkj, smul_single]

private def twist (i j : Idx) (u : Mu4) (a : Idx) : Mu4 :=
  (if a = i then u else 1) * (if a = j then minus * u⁻¹ else 1)

private def exchange (i j : Idx) (u : Mu4) : Mat := rows (Equiv.swap i j) (twist i j u)

private lemma exchange_lift (i j : Idx) (hij : i ≠ j) (u : Mu4) :
    ∃ g : MonSL 4, monRep 4 g = exchange i j u := by
  apply lift_rows
  rw [rows_det, Equiv.Perm.sign_swap hij, ← map_prod]
  have hp : ∏ x, twist i j u x = minus := by
    unfold twist
    rw [prod_mul_distrib]
    simp [mul_left_comm u minus]
  simp [hp, minus_val]

private lemma exchange_difference (i j : Idx) (hij : i ≠ j) (u : Mu4) :
    (1 + single i j (2 * phase u) - exchange i j u).rank ≤ 1 := by
  let v : Idx → ℂ := fun a => if a = i then 1 else if a = j then phase u⁻¹ else 0
  let w : Idx → ℂ := fun b => if b = i then 1 else if b = j then phase u else 0
  have he : 1 + single i j (2 * phase u) - exchange i j u = vecMulVec v w := by
    ext a b : 1
    by_cases ai : a = i
    · subst a
      by_cases bi : b = i
      · subst b
        simp [v, w, exchange, rows, Ne.symm hij, one_apply, vecMulVec_apply]
      by_cases bj : b = j
      · subst b
        simp [v, w, exchange, rows, hij, Ne.symm hij, one_apply, twist,
          vecMulVec_apply]
        ring
      simp [v, w, exchange, rows, Ne.symm bi, Ne.symm bj, bi, bj, one_apply,
        vecMulVec_apply]
    by_cases aj : a = j
    · subst a
      by_cases bi : b = i
      · subst b
        simp [v, w, exchange, rows, hij, Ne.symm hij, one_apply, twist,
          minus_val, vecMulVec_apply]
      by_cases bj : b = j
      · subst b
        simp [v, w, exchange, rows, hij, Ne.symm hij, one_apply,
          vecMulVec_apply, left_ne_zero_of_mul_eq_one (phase_conj u)]
      simp [v, w, exchange, rows, Ne.symm bi, Ne.symm bj, bi, bj, hij, Ne.symm hij,
        one_apply, vecMulVec_apply]
    simp [v, exchange, rows, twist, Equiv.swap_apply_of_ne_of_ne ai aj, ai, aj,
      Ne.symm ai, one_apply, vecMulVec_apply]
  rw [he]
  exact rank_vecMulVec_le _ _

theorem exchange_path (i j : Idx) (hij : i ≠ j) (u : Mu4) : Path 1 (exchange i j u) := by
  obtain ⟨g, hg⟩ := exchange_lift i j hij u
  have he : InCycle (exchange i j u) := hg ▸ mon_mem g
  have hs := small_shear_mem i j hij u
  exact (link one_mem hs (by rw [add_sub_cancel_left]; exact single_rank _ _ _)).trans
    (link hs he (flip_rank (exchange_difference i j hij u)))

/-- Left multiplication by a phase exchange moves row j to row i,
and it leaves all other rows outside this pair unchanged. -/
private lemma pivot (g : MonSL 4) (i j : Idx) (hij : i ≠ j) (u : Mu4) :
    ∃ g' : MonSL 4, Path (monRep 4 g) (monRep 4 g') ∧
      (∀ b, monRep 4 g' i b = phase u * monRep 4 g j b) ∧
      ∀ a, a ≠ i → a ≠ j → ∀ b, monRep 4 g' a b = monRep 4 g a b := by
  obtain ⟨e, he⟩ := exchange_lift i j hij u
  refine ⟨e * g, ?_, ?_, ?_⟩
  · have ht := translate 1 g⁻¹ (exchange_path i j hij u)
    have hinv : (monRep 4 g⁻¹)⁻¹ = monRep 4 g :=
      Matrix.inv_eq_right_inv (by rw [← map_mul, inv_mul_cancel, map_one])
    simpa only [act, map_one, one_mul, hinv, map_mul, he] using ht
  · intro b
    rw [map_mul, he, exchange, rows_mul]
    simp [twist, hij]
  · intro a ai aj b
    rw [map_mul, he, exchange, rows_mul, Equiv.swap_apply_of_ne_of_ne ai aj]
    simp [twist, ai, aj]

private def FixedOutside (g : MonSL 4) (s : Finset Idx) : Prop :=
  ∀ a ∉ s, ∀ b, monRep 4 g a b = (1 : Mat) a b

private lemma fix_pivot (g : MonSL 4) (i : Idx) (s : Finset Idx)
    (hfix : FixedOutside g (insert i s)) (j : Idx) (hj : j ∈ s) (hij : i ≠ j)
    (u : Mu4) (hp : ∀ b, monRep 4 g j b = phase u * (1 : Mat) i b) :
    ∃ g' : MonSL 4, Path (monRep 4 g) (monRep 4 g') ∧ FixedOutside g' s := by
  obtain ⟨g', p, hi, ho⟩ := pivot g i j hij u⁻¹
  refine ⟨g', p, fun a ha b => ?_⟩
  by_cases e : a = i
  · subst a
    rw [hi, hp, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  · rw [ho a e (fun h => ha (h.symm ▸ hj)), hfix a (by simp [e, ha])]

private lemma all_mon_paths (s : Finset Idx) (g : MonSL 4) (hfix : FixedOutside g s) :
    Path 1 (monRep 4 g) := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    have he : monRep 4 g = 1 := Matrix.ext fun a b => hfix a (notMem_empty _) b
    rw [he]
  | @insert i s his ih =>
    by_cases hs : s = ∅
    · subst s
      have hrow (a : Idx) (ha : a ≠ i) (b : Idx) : (monRep 4 g - 1) a b = 0 := by
        rw [Matrix.sub_apply, hfix a (by simp [ha]), sub_self]
      have hr : (monRep 4 g - 1).rank ≤ 1 := by
        apply (rank_le_one_iff _).mpr
        intro a b c d
        by_cases ai : a = i
        · by_cases bi : b = i
          · rw [ai, bi]
            simp [minor2, mul_comm]
          · simp [minor2, hrow b bi]
        · simp [minor2, hrow a ai]
      rw [mon_eq_one g hr]
    obtain ⟨σ, d, hg⟩ := row_form g
    let j := σ.symm i
    have hp (b : Idx) : monRep 4 g j b = phase (d j) * (1 : Mat) i b := by
      simp [hg, rows, j, one_apply]
    suffices h : ∃ g' : MonSL 4, Path (monRep 4 g) (monRep 4 g') ∧ FixedOutside g' s by
      obtain ⟨g', p, hf⟩ := h
      exact (ih g' hf).trans (reverse_path p)
    by_cases hij : i = j
    · obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.mpr hs
      have hki : k ≠ i := fun e => his (e ▸ hk)
      obtain ⟨g₁, p, hrow, ho⟩ := pivot g k i hki 1
      have hf : FixedOutside g₁ (insert i s) := by
        intro a ha b
        have hak : a ≠ k := fun e => ha (e.symm ▸ mem_insert_of_mem hk)
        have hai : a ≠ i := fun e => ha (e.symm ▸ mem_insert_self _ _)
        rw [ho a hak hai, hfix a ha]
      have hp' (b : Idx) : monRep 4 g₁ k b = phase (d j) * (1 : Mat) i b := by
        rw [hrow, map_one, one_mul]
        exact (congrArg (fun a => monRep 4 g a b) hij).trans (hp b)
      obtain ⟨g₂, q, hf₂⟩ := fix_pivot g₁ i s hf k hk hki.symm (d j) hp'
      exact ⟨g₂, p.trans q, hf₂⟩
    · have hj : j ∈ s := by
        by_contra hn
        have e := hp i
        rw [hfix j (by simp [Ne.symm hij, hn]), one_apply_ne (Ne.symm hij), one_apply_eq, mul_one] at e
        exact (left_ne_zero_of_mul_eq_one (phase_conj _)) e.symm
      exact fix_pivot g i s hfix j hj hij (d j) hp

theorem monomial_paths (g : MonSL 4) : Path 1 (monRep 4 g) :=
  all_mon_paths univ g (by intro a ha; exact (ha (mem_univ _)).elim)

theorem orbit_path {A : Mat} (ha : InCycle A) : Path 1 A := by
  obtain ⟨o, g, h, rfl⟩ := ha
  have p := translate g h (representative_paths o)
  rw [act_one] at p
  exact (monomial_paths _).trans p

theorem divisorially_connected {A B : Mat} (ha : InCycle A) (hb : InCycle B) : Path A B :=
  (reverse_path (orbit_path ha)).trans (orbit_path hb)

/-! ## Proposition 5.1 -/

/-- All points in the support really are Gaussian integral graph matrices
of determinant one. -/
theorem support_integral_det {S : Mat} (hs : InCycle S) :
    (∀ i j, S i j ∈ GI) ∧ S.det = 1 := by
  obtain ⟨o, g, h, rfl⟩ := hs
  constructor
  · obtain ⟨σ, d, hg⟩ := row_form g
    obtain ⟨τ, e, hh⟩ := row_form h
    intro i j
    rw [act_apply hg hh, ← phase_inv, reps, shear]
    apply GI.mul_mem (phase_GI _)
    apply GI.mul_mem (phase_GI _)
    have hn (a : ℕ) : (a : ℂ) ∈ GI := ⟨⟨a, by simp⟩, ⟨0, by simp⟩⟩
    rw [Matrix.add_apply, Matrix.add_apply]
    refine GI.add_mem (GI.add_mem ?_ (single_GI (hn _) _ _ _ _)) (single_GI (hn _) _ _ _ _)
    rw [one_apply]
    split
    · exact GI.one_mem
    · exact GI.zero_mem
  · have hd (a : MonSL 4) : (monRep 4 a).det = 1 := a.property.1
    simp [act, inv_mon, det_mul, det_T, hd]

/-- The first Gram coefficient already separates the four orbits. -/
theorem distinct_orbits {o p : Fin 4} (g h a b : MonSL 4)
    (he : act g h (T o) = act a b (T p)) : o = p := by
  have e := congrArg gramPoly he
  rw [gram_act, gram_act] at e
  have ec : (numerators 1 o : ℂ) = (numerators 1 p : ℂ) := by
    rw [← gram_coeff o 1, ← gram_coeff p 1, e]
  exact (show ∀ i j, numerators 1 i = numerators 1 j → i = j by decide) o p (by exact_mod_cast ec)

theorem Zstar_mass : Zstar (fun _ => 1) = 1 := by
  simpa only [Zentry, graphEntry_alpha, map_one, mul_one] using
    Zstar_diagonal univ ∅ (by simp)

/-- In the z-coordinate chart the common graph is the kernel of B − A. -/
def commonZ (A B : Mat) := LinearMap.ker (B - A).mulVecLin

theorem mem_commonZ (A B : Mat) (z : Idx → ℂ) : z ∈ commonZ A B ↔ B *ᵥ z = A *ᵥ z := by
  change (B - A) *ᵥ z = 0 ↔ _
  rw [Matrix.sub_mulVec, sub_eq_zero]

theorem adjacent_iff (A B : Mat) (ha : InCycle A) (hb : InCycle B) :
    Adjacent A B ↔ Module.finrank ℂ (commonZ A B) = 3 := by
  have h : (B - A).rank + Module.finrank ℂ (commonZ A B) = 4 := by
    rw [Matrix.rank, commonZ, LinearMap.finrank_range_add_finrank_ker]
    simp
  simp only [Adjacent, ha, hb, true_and]
  omega

/-- Apply the split tangent to the conjugate graph and take the quotient
by the target graph via (z,w) ↦ w − Az. -/
theorem normal_apply (A M : Mat) (x : Idx → ℂ) :
    (normal A M) *ᵥ x = Mᵀ *ᵥ x - A *ᵥ (M *ᵥ ((A.map conj) *ᵥ x)) := by
  rw [normal, Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- A symmetric off-diagonal split tangent with upper-right block E₄₃. -/
theorem split_E43_symmetric :
    (fromBlocks (0 : Mat) E43 E43ᵀ (0 : Mat)).IsSymm := by
  change (fromBlocks (0 : Mat) E43 E43ᵀ (0 : Mat))ᵀ = _
  simp [Matrix.fromBlocks_transpose]

open Proofs.CMDegrees.CM_G4a (π_W)

theorem Zstar_projection :
    π_W 4 (thetaClass 4 + (1/8 : ℚ) • weilRe 4) = (1/8 : ℚ) • weilRe 4 := by
  have he := split_class_projection (show 2 ≤ 4 by decide) 1 (1/8) 0
  rw [one_smul, zero_smul, add_zero] at he
  exact he

/-- A local balance would have to use a finite family of adjacent directions,
with arbitrary repeated directions, factorizations and complex coefficients. -/
def BalancedAtT2 (m : ℝ) : Prop :=
  ∃ (r : ℕ) (S : Fin r → Mat) (u ℓ : Fin r → Idx → ℂ) (c : Fin r → ℂ),
    (∀ i, Adjacent T2 (S i)) ∧ (∀ i, S i - T2 = vecMulVec (u i) (ℓ i)) ∧
    (∑ i, c i • boundary (u i) (ℓ i)) = (-(m : ℂ)) • normal T2 E43

theorem no_positive_balance (m : ℝ) (hm : 0 < m) : ¬ BalancedAtT2 m := by
  rintro ⟨r, S, u, ℓ, c, hs, he, hb⟩
  exact nonbalance univ S u ℓ (fun i _ => (hs i).2.1) (fun i _ => he i) c m
    (by exact_mod_cast hm.ne') hb

/-- Paper F, Proposition 5.1 in graph coordinates on the split eightfold.
The normalized polarizing class is θ⁴/4! and the two pure entries are both one. -/
theorem proposition_5_1 :
    (∀ A B, InCycle A → InCycle B → Path A B) ∧
    Zmatrix = hermitianPairing 4 (thetaClass 4 + (1/8 : ℚ) • weilRe 4) ∧
    π_W 4 (thetaClass 4 + (1/8 : ℚ) • weilRe 4) ≠ 0 ∧
    InCycle T2 ∧ normal T2 E43 2 3 = 1 ∧
    (∀ m : ℝ, 0 < m → ¬ BalancedAtT2 m) :=
  ⟨fun _ _ => divisorially_connected, Zstar_class, by rw [Zstar_projection]; exact Zstar_Weil_ne_zero,
    T2_mem, obstruction_E43, no_positive_balance⟩

end Proofs.WeilObstructions.WO_A3
