import Proofs.WeilObstructions.WO_A2_GramSchmidtScaling

/-!
# Paper F, §§2 and 4. Invariant boundary pairings and reduced translates

Here n = a+1. We use the Gaussian period lattice and the exterior
homology model of WO_A1 and WO_A2.

* `mass_covol` and `mass_frame` compare the full lattice with arbitrary
  denominator-cleared frames. The graph formula is for integral graphs.
* `dbar_pole` and `tube_stokes` evaluate the transverse cutoff integral.
  `delta` is its invariant representative, with fundamental densities
  for the branch and one component of the divisor. `identify_boundary`
  states precisely the single-branch test for identifying an independently
  constructed image. The comparison of sheaf cohomology with currents
  on a complex torus is outside this invariant model.
* `jNormal_in_frame`, `jDelta_normal` and `jMap_zero_iff` compare the
  two frame choices and detect equality modulo the tangent plane.
* `GeometricBalance.normal_balance` gives the equation in the normal
  quotient on each copy, using the same fixed edge set in every direction.
-/

noncomputable section
open scoped TensorProduct ComplexConjugate Classical Matrix
open Module Function Finset

namespace Proofs.WeilObstructions.WO_G1
open Proofs.WeilObstructions.WO_A1 Proofs.WeilObstructions.WO_A2

set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

variable {m a n : ℕ}

/-! ### The lattice, including nonorthogonal frames

The real Gram matrix is that of the ordinary Euclidean metric on ℂᵐ.
The columns of a complex frame and their multiples by i form a real
frame. We compare their integral span to the *whole* lattice on P. -/

local instance : Module.Finite ℚ K := Module.Finite.of_basis gaussianBasis

abbrev RI (n : ℕ) := Σ _ : Fin n, Fin 2

def pairCols (X : Frame m n) (u : RI n) : V m :=
  if u.2 = 0 then X u.1 else J • X u.1

def lattice (X : Frame m n) (D : ℕ) : Submodule ℤ (V m) :=
  Submodule.span ℤ (Set.range fun u => D • pairCols X u)

def idx (P : Plane m a) (X : Frame m (a+1)) (D : ℕ) : ℕ :=
  Nat.card (perPlane P ⧸ (lattice X D).submoduleOf (perPlane P))

lemma chosen_lattice (P : Plane m a) (D : ℕ) :
    lattice (chosen P) D = columnLattice P D := by
  unfold lattice columnLattice
  congr 1
  ext v
  constructor
  · rintro ⟨⟨i,k⟩,rfl⟩
    fin_cases k
    · exact ⟨(false,i),rfl⟩
    · exact ⟨(true,i),rfl⟩
  · rintro ⟨⟨b,i⟩,rfl⟩
    cases b
    · exact ⟨⟨i,0⟩,rfl⟩
    · exact ⟨⟨i,1⟩,rfl⟩

lemma lattice_rank (P : Plane m a) {X : Frame m (a+1)} (sp : frameSpan X = P.val)
    {D : ℕ} (hd : 0 < D) (h : lattice X D ≤ perPlane P) :
    finrank ℤ (lattice X D) = Fintype.card (RI (a+1)) ∧
    finrank ℤ (perPlane P) = Fintype.card (RI (a+1)) := by
  let L := lattice X D
  let A := Submodule.span ℚ (L : Set (V m))
  have gen (u) : pairCols X u ∈ A := by
    have e := A.smul_mem (D : ℚ)⁻¹ (Submodule.subset_span
      (show D • pairCols X u ∈ L from Submodule.subset_span ⟨u,rfl⟩))
    rwa [← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ (Nat.cast_ne_zero.mpr hd.ne')] at e
  have all (v : V m) (hv : v ∈ P.val) : v ∈ A ∧ J • v ∈ A := by
    rw [← sp] at hv
    induction hv using Submodule.span_induction with
    | mem v h =>
      obtain ⟨i,rfl⟩ := h
      exact ⟨gen ⟨i,0⟩,gen ⟨i,1⟩⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add];exact ⟨A.add_mem hx.1 hy.1,A.add_mem hx.2 hy.2⟩
    | smul c x _ hx =>
      have aux (r : K) : r • x ∈ A := by
        obtain ⟨u,v,rfl⟩ := gaussian_parts r
        rw [add_smul,mul_smul,Rat.cast_smul_eq_qsmul,Rat.cast_smul_eq_qsmul]
        exact A.add_mem (A.smul_mem _ hx.1) (A.smul_mem _ hx.2)
      exact ⟨aux _,by rw [smul_smul]; exact aux _⟩
  have eq (S : Submodule ℤ (V m)) (hS : L ≤ S) (hp : S ≤ perPlane P) :
      Submodule.span ℚ (S : Set (V m)) = P.val.restrictScalars ℚ :=
    le_antisymm (Submodule.span_le.mpr fun _ hv => (hp hv).2)
      (fun v hv => Submodule.span_mono hS (all v hv).1)
  have card : finrank ℚ (P.val.restrictScalars ℚ) = Fintype.card (RI (a+1)) := by
    change finrank ℚ P.val = _
    rw [← finrank_mul_finrank ℚ K,degreeK,P.property]
    simp [RI,mul_comm]
  have : Module.Finite ℤ (perPlane P) := Module.Finite.iff_fg.mpr ((periods m).fg.of_le inf_le_left)
  have : Module.Finite ℤ (lattice X D) := Module.Finite.iff_fg.mpr
    ((periods m).fg.of_le (h.trans inf_le_left))
  rw [← Submodule.finrank_span_eq_finrank ℚ (lattice X D),
    ← Submodule.finrank_span_eq_finrank ℚ (perPlane P), eq _ le_rfl h, eq _ h le_rfl, card]
  exact ⟨rfl,rfl⟩

def gram (X : Frame m n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of (fun i j => ι₁ (herm (X i) (X j)))

def euclidean {ι : Type} (Y : ι → V m) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => (ι₁ (herm (Y i) (Y j))).re)

def rb (n : ℕ) : Basis (RI n) ℝ (Fin n → ℂ) :=
  Pi.basis (fun _ : Fin n => Complex.basisOneI)

lemma herm_scale (c d : K) (x y : V m) :
    herm (c • x) (d • y) = bar c * d * herm x y := by
  simp only [herm_apply,Pi.smul_apply,smul_eq_mul,map_mul,Finset.mul_sum]
  apply sum_congr rfl
  intros; ring

lemma real_gram (X : Frame m n) :
    euclidean (pairCols X) = LinearMap.toMatrix (rb n) (rb n)
      ((gram X).toLin'.restrictScalars ℝ) := by
  ext ⟨i,s⟩ ⟨j,t⟩
  rw [LinearMap.toMatrix_apply, LinearMap.restrictScalars_apply, Matrix.toLin'_apply,
    rb, Pi.basis_apply, Matrix.mulVec_single]
  change (ι₁ (herm (pairCols X ⟨i,s⟩) (pairCols X ⟨j,t⟩))).re =
    Complex.basisOneI.repr (gram X i j * Complex.basisOneI t) s
  rw [Complex.coe_basisOneI_repr, Complex.coe_basisOneI]
  have he (u : RI n) : pairCols X u = (if u.2 = 0 then (1 : K) else J) • X u.1 := by
    simp [pairCols,ite_smul]
  rw [he,he,herm_scale]
  fin_cases s <;> fin_cases t <;> simp [gram]

lemma real_gram_det (X : Frame m n) :
    (euclidean (pairCols X)).det = ‖(gram X).det‖ ^ 2 := by
  rw [real_gram, LinearMap.det_toMatrix, LinearMap.det_restrictScalars,
    LinearMap.det_toLin', Algebra.norm_complex_eq]
  exact Complex.normSq_eq_norm_sq _

lemma gram_scale (X : Frame m n) (D : ℕ) :
    (euclidean (fun u => D • pairCols X u)).det =
      ((D : ℝ) ^ (2 * n) * ‖(gram X).det‖) ^ 2 := by
  have e : euclidean (fun u => D • pairCols X u) = ((D : ℝ) ^ 2) • euclidean (pairCols X) := by
    ext i j
    simp only [euclidean,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,
      ← Nat.cast_smul_eq_nsmul K,herm_scale,map_natCast,map_mul]
    simp [pow_two]
  rw [e,Matrix.det_smul,real_gram_det]
  rw [mul_pow,← pow_mul,← pow_mul]
  simp [RI,mul_comm]

def eprod (x y : V m) := (ι₁ (herm x y)).re

lemma eprod_comm (x y : V m) : eprod x y = eprod y x := by
  unfold eprod
  rw [← herm_sym x y]
  rfl

lemma eprod_sum {ι : Type} [Fintype ι] (v : V m) (z : ι → ℤ) (X : ι → V m) :
    eprod v (∑ i, z i • X i) = ∑ i, (z i : ℝ) * eprod v (X i) := by
  simp only [eprod,map_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_zsmul,map_zsmul, zsmul_eq_mul]
  simp

lemma euclidean_change {ι : Type} [Fintype ι] [DecidableEq ι] (T : Submodule ℤ (V m))
    (b : Basis ι ℤ T) (Y : ι → T) :
    (euclidean (T.subtype ∘ Y)).det =
      (b.det Y : ℝ) ^ 2 * (euclidean (T.subtype ∘ b)).det := by
  let M := (Int.castRingHom ℝ).mapMatrix (b.toMatrix Y)
  have repr (j) : T.subtype (Y j) = ∑ i, (b.repr (Y j)) i • T.subtype (b i) := by
    simpa only [map_sum,map_zsmul] using congrArg T.subtype (b.sum_repr (Y j)).symm
  have e : euclidean (T.subtype ∘ Y) = Mᵀ * euclidean (T.subtype ∘ b) * M := by
    ext i j
    change eprod (T.subtype (Y i)) (T.subtype (Y j)) = _
    rw [repr j,eprod_sum,Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    rw [eprod_comm,repr i,eprod_sum,Matrix.mul_apply,mul_comm]
    apply congrArg (· * ((b.repr (Y j) k : ℤ) : ℝ))
    refine sum_congr rfl fun l _ => ?_
    rw [eprod_comm]
    rfl
  rw [e,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]
  have hm : M.det = (b.det Y : ℝ) := by
    unfold M; rw [Basis.det_apply,← RingHom.map_det];rfl
  rw [hm]; ring

def covol {ι : Type} [Fintype ι] [DecidableEq ι] (T : Submodule ℤ (V m))
    (b : Basis ι ℤ T) : ℝ := Real.sqrt (euclidean (T.subtype ∘ b)).det

lemma index_covol (P : Plane m a) {X : Frame m (a+1)} (sp : frameSpan X = P.val)
    {D : ℕ} (hd : 0 < D) (h : lattice X D ≤ perPlane P)
    (b : Basis (RI (a+1)) ℤ (perPlane P)) :
    0 < idx P X D ∧
      covol (perPlane P) b = ‖(gram X).det‖ * (D : ℝ) ^ (2 * (a+1)) / idx P X D := by
  let L := lattice X D
  let T := perPlane P
  have : Module.Finite ℤ T := Module.Finite.iff_fg.mpr ((periods m).fg.of_le inf_le_left)
  have : Module.Finite ℤ L := Module.Finite.iff_fg.mpr ((periods m).fg.of_le (h.trans inf_le_left))
  obtain ⟨hl,ht⟩ := lattice_rank P sp hd h
  have hr : finrank ℤ (L.submoduleOf T) = finrank ℤ T := by
    rw [(Submodule.submoduleOfEquivOfLe h).finrank_eq]; exact hl.trans ht.symm
  have : Finite (T ⧸ L.submoduleOf T) := Submodule.finiteQuotientOfFreeOfRankEq _ hr
  have hi : 0 < idx P X D := Nat.card_pos (α := T ⧸ L.submoduleOf T)
  let Y := fun u => D • pairCols X u
  have li : LinearIndependent ℤ Y := linearIndependent_iff_card_eq_finrank_span.mpr hl.symm
  let bL : Basis (RI (a+1)) ℤ (L.submoduleOf T) :=
    (Basis.span li).map (Submodule.submoduleOfEquivOfLe h).symm
  let U : RI (a+1) → T := Subtype.val ∘ bL
  have eq : T.subtype ∘ U = Y := by
    funext i
    change (((bL i).val).val) = Y i
    simp only [bL]
    exact congrArg Subtype.val (Basis.span_apply li i)
  have hdet : (b.det U).natAbs = idx P X D := Submodule.natAbs_det_basis_change b _ bL
  have e := euclidean_change T b U
  rw [eq] at e
  have e' : ((idx P X D : ℝ) * covol T b) = (D : ℝ) ^ (2 * (a+1)) * ‖(gram X).det‖ := by
    rw [← hdet,Nat.cast_natAbs,Int.cast_abs,← Real.sqrt_sq_eq_abs,covol,
      ← Real.sqrt_mul (sq_nonneg _),← e,gram_scale,Real.sqrt_sq (by positivity)]
  exact ⟨hi,(eq_div_iff (by exact_mod_cast hi.ne' : (idx P X D : ℝ) ≠ 0)).mpr
    (by rw [mul_comm, e',mul_comm])⟩

lemma period_basis (P : Plane m a) : Nonempty (Basis (RI (a+1)) ℤ (perPlane P)) := by
  have : Module.Finite ℤ (perPlane P) := Module.Finite.iff_fg.mpr ((periods m).fg.of_le inf_le_left)
  obtain ⟨d,hd,h⟩ := integral_columns P
  rw [← chosen_lattice] at h
  have hr := (lattice_rank P (chosen_facts P).1 hd h).2
  exact ⟨(finBasisOfFinrankEq ℤ _ hr).reindex (Fintype.equivFin _).symm⟩

lemma chosen_gram (P : Plane m a) : (gram (chosen P)).det = (volume (chosen P) : ℂ) := by
  have ort : ∀ i j, i ≠ j → herm (chosen P i) (chosen P j) = 0 :=
    fun i j h => (gram_schmidt P).choose_spec.1 _ _
      ((cols (gram_schmidt P).choose_spec.2.choose).injective.ne h)
  have e := congrArg ι₁ (diagonal_det ort)
  rw [RingHom.map_det,map_ratCast] at e
  rw [← Matrix.det_transpose]; exact e

theorem mass_covol (P : Plane m a) (b : Basis (RI (a+1)) ℤ (perPlane P)) :
    (mass P : ℝ) = covol (perPlane P) b := by
  have h : lattice (chosen P) (denom P) ≤ perPlane P := by
    rw [chosen_lattice];exact (integral_columns P).choose_spec.2
  rw [(index_covol P (chosen_facts P).1 (integral_columns P).choose_spec.1 h b).2,
    chosen_gram,← Complex.ofReal_ratCast,Complex.norm_of_nonneg (by
      exact_mod_cast (volume_pos (chosen_facts P).2.1).le),idx,chosen_lattice,mass]
  push_cast
  rfl

open scoped ComplexOrder in
lemma gram_nonneg (X : Frame m n) : 0 ≤ (gram X).det := by
  let M := Matrix.of fun i j => ι₁ (X j i)
  have eq : gram X = Mᴴ * M := by
    ext i j
    simp only [gram,Matrix.of_apply,herm_apply,map_sum,map_mul,Matrix.mul_apply,
      Matrix.conjTranspose_apply,M]
    rfl
  rw [eq]
  exact (Matrix.posSemidef_conjTranspose_mul_self M).det_nonneg

theorem mass_frame (P : Plane m a) (X : Frame m (a+1)) (sp : frameSpan X = P.val)
    (D : ℕ) (hd : 0 < D) (h : lattice X D ≤ perPlane P) :
    0 < idx P X D ∧ (mass P : ℂ) =
      (gram X).det * (D : ℂ) ^ (2 * (a+1)) / idx P X D := by
  obtain ⟨b⟩ := period_basis P
  obtain ⟨hi,e⟩ := index_covol P sp hd h b
  have eq := congrArg Complex.ofReal ((mass_covol P b).trans e)
  push_cast at eq
  rw [← Complex.eq_coe_norm_of_nonneg (gram_nonneg X)] at eq
  exact ⟨hi,eq⟩

/-! ### Split integral frames -/

lemma gaussianBasis_apply (i : Fin 2) : gaussianBasis i = ![1,J] i := by
  unfold gaussianBasis
  rw [Basis.mk_apply]

lemma integral_smul {T : Submodule ℤ (V m)} {x : V m} (h : x ∈ T) (hj : J • x ∈ T)
    {c : K} (hc : c ∈ elliptic.L) : c • x ∈ T := by
  change c ∈ Submodule.span ℤ (Set.range gaussianBasis) at hc
  induction hc using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨i,rfl⟩ := ht
    rw [gaussianBasis_apply]
    fin_cases i
    · simpa using h
    · exact hj
  | zero => simp
  | add x y _ _ a b => rw [add_smul];exact T.add_mem a b
  | smul r x _ a => rw [smul_assoc];exact T.smul_mem _ a

lemma period_entry {x : V m} (h : x ∈ (periods m).L) (i : Fin m) : x i ∈ elliptic.L := by
  change x ∈ Submodule.span ℤ (Set.range (Pi.basis fun _ : Fin m => gaussianBasis)) at h
  induction h using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨j,rfl⟩ := ht
    rw [Pi.basis_apply,Pi.single_apply]
    split
    · exact Submodule.subset_span ⟨_,rfl⟩
    · exact Submodule.zero_mem _
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul r x _ a => exact Submodule.smul_mem _ r a

lemma axis_period (i : Fin m) : axisK i ∈ (periods m).L ∧ J • axisK i ∈ (periods m).L := by
  have h (j : Fin 2) : Pi.single i (gaussianBasis j) ∈ (periods m).L := by
    change _ ∈ Submodule.span ℤ (Set.range (Pi.basis fun _ : Fin m => gaussianBasis))
    exact Submodule.subset_span ⟨⟨i,j⟩,Pi.basis_apply _ _⟩
  simp only [gaussianBasis_apply] at h
  refine ⟨h 0,?_⟩
  have he : J • axisK i = Pi.single i J := by
    funext k
    by_cases hk : k = i <;> simp [axisK,hk]
  rw [he];exact h 1

lemma axis_sum (x : V m) : ∑ i, x i • axisK i = x := by
  funext k
  simp [Finset.sum_apply,axisK,Pi.single_apply]

lemma period_of_entries {x : V m} (h : ∀ i, x i ∈ elliptic.L) : x ∈ (periods m).L := by
  rw [← axis_sum x]
  exact Submodule.sum_mem _ fun i _ =>
    integral_smul (axis_period i).1 (axis_period i).2 (h i)

lemma period_J {x : V m} (h : x ∈ (periods m).L) : J • x ∈ (periods m).L := by
  rw [← axis_sum x, Finset.smul_sum]
  apply Submodule.sum_mem
  intro i _
  rw [smul_comm]
  apply integral_smul (axis_period i).2 _ (period_entry h i)
  rw [smul_smul,J_sq,neg_one_smul]
  exact Submodule.neg_mem _ (axis_period i).1

def Pivot (X : Frame m n) (r : Fin n → Fin m) :=
  ∀ i j, X i (r j) = if i = j then 1 else 0

lemma Pivot.li {X : Frame m n} {r : Fin n → Fin m} (h : Pivot X r) :
    LinearIndependent K X := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  unfold Pivot at h
  simpa [Finset.sum_apply,h,mul_ite] using congrFun hc (r j)

lemma Pivot.saturated {X : Frame m (a+1)} {r : Fin (a+1) → Fin m} (h : Pivot X r)
    (P : Plane m a) (sp : frameSpan X = P.val) (per : ∀ i, X i ∈ (periods m).L) :
    lattice X 1 = perPlane P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,k⟩,rfl⟩
    have hi : X i ∈ P.val := by rw [← sp];exact Submodule.subset_span ⟨i,rfl⟩
    simp only [one_smul,pairCols]
    split
    · exact ⟨per i,hi⟩
    · exact ⟨period_J (per i),P.val.smul_mem _ hi⟩
  · intro x hx
    have hp : x ∈ frameSpan X := by rw [sp];exact hx.2
    have repr : ∑ i, x (r i) • X i = x := by
      clear hx
      unfold Pivot at h
      induction hp using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j,rfl⟩ := hy
        simp [h,ite_smul]
      | zero => simp
      | add x y _ _ a b => simp only [Pi.add_apply,add_smul,sum_add_distrib,a,b]
      | smul c x _ a => simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,a]
    rw [← repr]
    apply Submodule.sum_mem
    intro i _
    have gen (k) : pairCols X ⟨i,k⟩ ∈ lattice X 1 :=
      Submodule.subset_span ⟨⟨i,k⟩,one_smul _ _⟩
    exact integral_smul (gen 0) (gen 1) (period_entry hx.1 _)

lemma mass_split {X : Frame m (a+1)} {r : Fin (a+1) → Fin m} (h : Pivot X r)
    (P : Plane m a) (sp : frameSpan X = P.val) (per : ∀ i, X i ∈ (periods m).L) :
    (mass P : ℂ) = (gram X).det := by
  have hs := h.saturated P sp per
  have hi : idx P X 1 = 1 := by
    rw [idx,hs,Submodule.submoduleOf_self]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩
  simpa [hi] using (mass_frame P X sp 1 (by decide) hs.le).2

theorem mass_coordinate (s : Idx m (a+1)) :
    mass (coordPlane (Pi.basisFun K (Fin m)) s) = 1 := by
  let X := (Pi.basisFun K (Fin m)) ∘ cols s
  have hp : Pivot X (cols s) := by
    intro i j
    simp [X,Pi.basisFun_apply,Pi.single_apply,(cols s).injective.eq_iff,eq_comm]
  have he : gram X = 1 := by
    ext i j
    simp [gram,herm_apply,X,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,
      (cols s).injective.eq_iff,eq_comm]
  have eq := mass_split hp (coordPlane (Pi.basisFun K (Fin m)) s) rfl
    (fun i => by simpa [X,Pi.basisFun_apply,axisK] using (axis_period (cols s i)).1)
  rw [he,Matrix.det_one] at eq
  exact_mod_cast eq

def graphFrame (T : Matrix (Fin n) (Fin n) K) : Frame (n+n) n :=
  fun j => Fin.append (axisK j) (T.col j)

lemma graph_pivot (T : Matrix (Fin n) (Fin n) K) : Pivot (graphFrame T) (Fin.castAdd n) := by
  intro i j
  simp [graphFrame,axisK,Pi.single_apply,eq_comm]

def graphPlane (T : Matrix (Fin (a+1)) (Fin (a+1)) K) : Plane ((a+1)+(a+1)) a :=
  ⟨frameSpan (graphFrame T),by
    rw [frameSpan,finrank_span_eq_card (graph_pivot T).li,Fintype.card_fin]⟩

lemma gram_graph (T : Matrix (Fin n) (Fin n) K) :
    gram (graphFrame T) = 1 + (ι₁.mapMatrix T)ᴴ * ι₁.mapMatrix T := by
  ext i j
  rw [gram,Matrix.of_apply,herm_apply,Fin.sum_univ_add,map_add,Matrix.add_apply]
  congr 1
  · simp [graphFrame,axisK,Pi.single_apply,Matrix.one_apply,eq_comm]
  · simp only [graphFrame,Fin.append_right,Matrix.col_apply,map_sum,map_mul,
      Matrix.mul_apply,Matrix.conjTranspose_apply]
    rfl

theorem mass_graph (T : Matrix (Fin (a+1)) (Fin (a+1)) K)
    (ht : ∀ i j, T i j ∈ elliptic.L) :
    (mass (graphPlane T) : ℂ) = (1 + (ι₁.mapMatrix T)ᴴ * ι₁.mapMatrix T).det := by
  rw [← gram_graph]
  apply mass_split (graph_pivot T) _ rfl
  intro j
  apply period_of_entries
  intro i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · simpa [graphFrame] using period_entry (axis_period j).1 k
  · rw [graphFrame,Fin.append_right];exact ht k j

/-- For an arbitrary denominator, divide the scaled Gram determinant
by the lattice index. For a graph the unit-index formula requires integral entries. -/
theorem mass_invariant_and_graph_volume (m a : ℕ) :
    (∀ (P : Plane m a) (b : Basis (RI (a+1)) ℤ (perPlane P)), (mass P : ℝ) = covol (perPlane P) b) ∧
    (∀ (P : Plane m a) (X : Frame m (a+1)), frameSpan X = P.val →
      ∀ D : ℕ, 0 < D → lattice X D ≤ perPlane P → 0 < idx P X D ∧
        (mass P : ℂ) = (gram X).det * (D : ℂ) ^ (2 * (a+1)) / idx P X D) ∧
    (∀ s : Idx m (a+1), mass (coordPlane (Pi.basisFun K (Fin m)) s) = 1) ∧
    (∀ T : Matrix (Fin (a+1)) (Fin (a+1)) K, (∀ i j, T i j ∈ elliptic.L) →
      (mass (graphPlane T) : ℂ) = (1 + (ι₁.mapMatrix T)ᴴ * ι₁.mapMatrix T).det) :=
  ⟨mass_covol,mass_frame,mass_coordinate,mass_graph⟩

/-! ### Normal restriction and exterior replacement

In each summand the omitted column is brought to the front. Thus the
permutation already contributes the alternating sign. The first slot
is extended to arbitrary complex vectors by coordinates. -/

def slot (q : V m) (x : Frame m a) : Cover m →ₗ[ℂ] B m a where
  toFun v := ∑ i, v i • flagTensor (axisK i) q x
  map_add' := by intros;simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' := by intros;simp only [Pi.smul_apply,smul_eq_mul,mul_smul,
    Finset.smul_sum,RingHom.id_apply]

lemma slot_embed (p q : V m) (x : Frame m a) :
    slot q x (embed p) = flagTensor p q x := by
  symm
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro l
  rw [map_sub,sub_eq_zero]
  let A := evalHigh l (cf x)
  have aux (u : V m) : l (flagTensor u q x) = A (update (full 0 q x) 0 u) := by
    rw [full,Fin.update_cons_zero];rfl
  change l _ = l (∑ i, ι₁ (p i) • flagTensor (axisK i) q x)
  rw [map_sum,aux]
  conv_lhs => rw [← axis_sum p]
  rw [AlternatingMap.map_update_sum]
  exact sum_congr rfl fun i _ => by
    rw [AlternatingMap.map_update_smul,map_smul,aux,smul_eq_mul,iota_smul]

lemma slot_tangent {P : Plane m a} {q : V m} {x : Frame m a} (hq : q ∈ P.val)
    (hx : Inside x P) {v : Cover m} (hv : v ∈ complexSpan P.val) :
    slot q x v = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨p,hp,rfl⟩ := h
    rw [slot_embed]
    by_contra nz
    have hl := finrank_span_eq_card (tensor_independent nz)
    have sub : frameSpan (full p q x) ≤ P.val := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      have hg := full_mem_sup (P := P) (Q := P) hq hp hx i
      rw [sup_idem] at hg
      exact hg
    have le := Submodule.finrank_mono sub
    rw [frameSpan,hl,Fintype.card_fin,P.property] at le
    omega
  | zero => exact map_zero _
  | add x y _ _ h k => rw [map_add,h,k,add_zero]
  | smul c x _ h => rw [map_smul,h,smul_zero]

def replace (X : Frame m (a+1)) (c : ℂ) (F : Fin (a+1) → Cover m) : B m a :=
  c • ∑ k, slot (X k) (k.removeNth X) (F k)

lemma replace_mod_plane {P : Plane m a} {X : Frame m (a+1)} (hx : ∀ k, X k ∈ P.val)
    (c : ℂ) {F G : Fin (a+1) → Cover m}
    (h : ∀ k, (complexSpan P.val).mkQ (F k) = (complexSpan P.val).mkQ (G k)) :
    replace X c F = replace X c G := by
  unfold replace
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← sub_eq_zero,← map_sub]
  apply slot_tangent (hx k) (fun i => hx (k.succAbove i))
  rw [← Submodule.Quotient.mk_eq_zero]
  exact (map_sub (complexSpan P.val).mkQ _ _).trans (sub_eq_zero.mpr (h k))

def normalLift (X : Frame m n) (A : Tangent m) (k : Fin n) : Cover m :=
  fun i => ∑ j, A i j * ι₂ (X k j)

def jNormal (P : Plane m a) (A : Tangent m) : B m a :=
  replace (chosen P) ((mass P : ℂ) / volume (chosen P)) (normalLift (chosen P) A)

def entries (u : V m →₀ ℂ) : Tangent m := Matrix.of fun i j => matrixEntry i j u

lemma single_lift (X : Frame m n) (v : V m) (b : ℂ) (k : Fin n) :
    normalLift X (entries (Finsupp.single v b)) k =
      (b * ι₁ (herm (X k) v)) • embed v := by
  funext i
  simp only [normalLift,entries,Matrix.of_apply,matrixEntry,Finsupp.linearCombination_single,
    Pi.smul_apply,smul_eq_mul,herm_apply,map_sum,map_mul,iota_bar,embed,Finset.mul_sum,
    Finset.sum_mul]
  apply sum_congr rfl
  intros;ring

lemma obstruction_entries (P : Plane m a) (u : V m →₀ ℂ) :
    obstruction P u = insertB P (jNormal P (entries u)) := by
  induction u using Finsupp.induction_linear with
  | zero =>
    simp [jNormal,replace,normalLift,entries,slot]
  | add f g hf hg =>
    have add (k) : normalLift (chosen P) (entries (f+g)) k =
        normalLift (chosen P) (entries f) k + normalLift (chosen P) (entries g) k := by
      funext i
      simp [normalLift,entries,add_mul,sum_add_distrib]
    rw [map_add,hf,hg]
    simp only [jNormal,replace,add,map_add,sum_add_distrib,smul_add]
  | single v b =>
    rw [obstruction,LinearMap.smul_apply,Finsupp.linearCombination_single,liftNormal,
      projector,vary_unit]
    simp only [jNormal,replace,single_lift,map_smul,slot_embed,map_inv₀,map_ratCast,
      div_eq_mul_inv,Finset.smul_sum,map_sum,smul_smul]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    ring

lemma at_obstruction (P : Plane m a) (u : V m →₀ ℂ) :
    atVertex P (obstruction P u) = jNormal P (entries u) := by
  have mem : jNormal P (entries u) ∈ BP P := by
    have col (i) : chosen P i ∈ P.val := by
      rw [← (chosen_facts P).1];exact Submodule.subset_span ⟨i,rfl⟩
    unfold jNormal replace
    apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun k _ => ?_
    simp only [slot,LinearMap.coe_mk,AddHom.coe_mk]
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (flagTensor_mem _ (col k) (fun j => col (k.succAbove j)))
  rw [obstruction_entries,insertB_mem P mem]
  change (atPlane P _ P).val = _
  rw [atPlane,DirectSum.lof_eq_of,DirectSum.of_eq_same]

/-- Matrix entries act on the conjugate of the frame before passing to
the normal quotient. Both the direct sum and its nonzero slot are specified. -/
theorem obstruction_polarized_expansion (P : Plane m a) (A : Tangent m) (hA : A.IsSymm) :
    obstruction P (polarized m A) = insertB P (jNormal P A) ∧
    atVertex P (obstruction P (polarized m A)) =
      ((mass P : ℂ) / volume (chosen P)) •
        ∑ k : Fin (a+1), ∑ i : Fin m, (∑ j, A i j * ι₂ (chosen P k j)) •
          flagTensor (axisK i) (chosen P k) (k.removeNth (chosen P)) := by
  have he : entries (polarized m A) = A := Matrix.ext (polarized_entry A hA)
  constructor
  · rw [obstruction_entries,he]
  · rw [at_obstruction,he];rfl

/-! ### The transverse Dolbeault integral

Use squared radius t and angle θ on the annulus 1 ≤ t ≤ 2.
The sign fixes the order of dz and d̄z. Only the restriction of the
cutoff to the annulus is used. No residue identity is a field of Cutoff. -/

structure Cutoff where
  f : ℝ → ℝ
  df : ℝ → ℝ
  deriv : ∀ t, HasDerivAt f (df t) t
  cont : Continuous df
  inner : f 1 = 1
  outer : f 2 = 0

def cubic : Cutoff where
  f t := 1 - 3 * (t-1)^2 + 2 * (t-1)^3
  df t := 6 * (t-1)^2 - 6 * (t-1)
  deriv t := by
    convert (((((hasDerivAt_id' t).sub_const 1).pow 2).const_mul 3).const_sub 1).add
      ((((hasDerivAt_id' t).sub_const 1).pow 3).const_mul 2) using 1
    ring
  cont := by fun_prop
  inner := by norm_num
  outer := by norm_num

open Complex in
def pole (χ : Cutoff) (x y : ℝ) : ℂ := (χ.f (x^2 + y^2) : ℂ) / (x + y * I)

open Complex in
def dbarPole (χ : Cutoff) (x y : ℝ) : ℂ :=
  (deriv (fun u => pole χ u y) x + I * deriv (pole χ x) y) / 2

open Complex in
theorem dbar_pole (χ : Cutoff) (x y : ℝ) (h : (x : ℂ) + y * I ≠ 0) :
    dbarPole χ x y = χ.df (x^2 + y^2) := by
  have dx := ((χ.deriv (x^2+y^2)).comp x (((hasDerivAt_id' x).pow 2).add_const (y^2))).ofReal_comp
  have dy := ((χ.deriv (x^2+y^2)).comp y (((hasDerivAt_id' y).pow 2).const_add (x^2))).ofReal_comp
  have px := dx.fun_div ((hasDerivAt_id' x).ofReal_comp.add_const ((y : ℂ)*I)) h
  have py := dy.fun_div (((hasDerivAt_id' y).ofReal_comp.mul_const I).const_add (x : ℂ)) h
  simp only [Function.comp_apply, Pi.pow_apply] at px py
  unfold dbarPole pole
  rw [px.deriv, py.deriv]
  simp only [Complex.ofReal_mul,Complex.ofReal_natCast,
    Complex.ofReal_one,one_mul,mul_one]
  field_simp
  ring_nf
  simp [Complex.I_sq]

/- The polar integral of −∂̄(χ/z) d̄z ∧ dz, including the Jacobian
r dr = dt/2 in the variable t = r². -/
open Complex in
def tubeIntegral (χ : Cutoff) : ℂ :=
  -I * ∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    dbarPole χ (Real.sqrt t * Real.cos θ) (Real.sqrt t * Real.sin θ)

open Complex in
theorem tube_stokes (χ : Cutoff) :
    tubeIntegral χ = 2 * Real.pi * I := by
  have radial (t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) 2) (θ : ℝ) :
      dbarPole χ (Real.sqrt t * Real.cos θ) (Real.sqrt t * Real.sin θ) = χ.df t := by
    have pos : 0 < t := by rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht; linarith [ht.1]
    have eq : (Real.sqrt t * Real.cos θ)^2 + (Real.sqrt t * Real.sin θ)^2 = t := by
      rw [mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,Real.sq_sqrt pos.le]
    rw [dbar_pole,eq]
    intro hz
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.mul_I_re,Complex.mul_I_im,Complex.zero_re,Complex.zero_im,neg_zero,add_zero,
      zero_add] at h1 h2
    rw [h1,h2] at eq
    nlinarith
  have he : (∫ t in (1 : ℝ)..2, ∫ θ in (0 : ℝ)..(2 * Real.pi),
      dbarPole χ (Real.sqrt t * Real.cos θ) (Real.sqrt t * Real.sin θ)) =
      ∫ t in (1 : ℝ)..2, (2 * Real.pi : ℂ) * (χ.df t : ℂ) := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [radial t ht,intervalIntegral.integral_const,sub_zero,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_ofNat]
  rw [tubeIntegral,he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (χ.deriv t).ofReal_comp)
      ((Complex.continuous_ofReal.comp χ.cont).intervalIntegrable _ _), χ.outer,χ.inner]
  simp
  ring

open Complex in
theorem transverse_residue (χ : Cutoff) (r : ℝ) (hr : 0 < r) :
    tubeIntegral χ = (∮ z in C(0,r), (z - 0)⁻¹) ∧ tubeIntegral χ ≠ 0 := by
  rw [tube_stokes,circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
  exact ⟨rfl,Complex.two_pi_I_ne_zero⟩

/-! ### The boundary in invariant coordinates

For X a basis of the tangent space the fundamental vector is
density(X) times X ∧ X̄. The same density for the common frame is
used on both branches, including when their intersection is disconnected. -/

lemma gram_ne (P : Plane m a) (X : Frame m (a+1)) (sp : frameSpan X = P.val) :
    (gram X).det ≠ 0 := by
  obtain ⟨D,hD,h⟩ := simultaneous (P := fun u d => d • pairCols X u ∈ (periods m).L)
    (fun u => (periods m).clear _) (fun _ _ e he => by rw [mul_smul];exact (periods m).L.nsmul_mem he e)
  have sub : lattice X D ≤ perPlane P := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    have hx : X u.1 ∈ P.val := by rw [← sp];exact Submodule.subset_span ⟨_,rfl⟩
    exact ⟨h u,P.val.nsmul_mem (by unfold pairCols; split; exact hx; exact P.val.smul_mem _ hx) D⟩
  intro e
  have hz := (mass_frame P X sp D hD sub).2
  rw [e,zero_mul,zero_div] at hz
  exact (Rat.cast_ne_zero.mpr (mass_pos P).ne') hz

def density : {n : ℕ} → Frame m n → ℂ
  | 0, _ => 1
  | n+1, X => if h : finrank K (frameSpan X) = n+1 then
      (mass (⟨frameSpan X,h⟩ : Plane m n) : ℂ) / (gram X).det else 0

lemma density_of_span (P : Plane m a) {X : Frame m (a+1)} (sp : frameSpan X = P.val) :
    density X = (mass P : ℂ) / (gram X).det := by
  have h : finrank K (frameSpan X) = a+1 := by rw [sp,P.property]
  rw [density,dite_eq_left h,show (⟨frameSpan X,h⟩ : Plane m a) = P from Subtype.ext sp]

lemma density_ne {X : Frame m n} (li : LinearIndependent K X) : density X ≠ 0 := by
  cases n with
  | zero => exact one_ne_zero
  | succ a =>
    let P : Plane m a := ⟨frameSpan X,by rw [frameSpan,finrank_span_eq_card li,Fintype.card_fin]⟩
    rw [density_of_span P rfl]
    exact div_ne_zero (Rat.cast_ne_zero.mpr (mass_pos P).ne') (gram_ne P X rfl)

structure Adapted (P Q : Plane m a) where
  p : V m
  q : V m
  x : Frame m a
  hp : p ∈ P.val
  hq : q ∈ Q.val
  left : Inside x P
  right : Inside x Q
  indep : LinearIndependent K (full q p x)

variable {P Q : Plane m a}

def chooseFrame (h : Adjacent P Q) : Adapted P Q :=
  Classical.choice (by
    obtain ⟨q,p,x,hp,hq,hx,hy,li⟩ := adapted_frame h
    exact ⟨⟨p,q,x,hp,hq,hx,hy,li⟩⟩)

lemma Adapted.common (F : Adapted P Q) : LinearIndependent K F.x := by
  simpa only [full,Fin.tail_cons] using tail_independent (tail_independent F.indep)

lemma Adapted.spans (F : Adapted P Q) (h : Adjacent P Q) :
    frameSpan F.x = P.val ⊓ Q.val :=
  span_of_frame h (fun i => ⟨F.left i,F.right i⟩) F.common

lemma Adapted.nonzero (F : Adapted P Q) : flagTensor F.q F.p F.x ≠ 0 :=
  raw_ne_zero F.indep (cf_independent F.common)

def Adapted.flip (F : Adapted P Q) : Adapted Q P where
  p := F.q
  q := F.p
  x := F.x
  hp := F.hq
  hq := F.hp
  left := F.right
  right := F.left
  indep := tensor_independent (by rw [flagTensor_swap F.q]; exact neg_ne_zero.mpr F.nonzero)

def Adapted.frame (F : Adapted P Q) : Frame m (a+1) := Fin.cons F.p F.x

lemma Adapted.frame_li (F : Adapted P Q) : LinearIndependent K F.frame := by
  simpa only [Adapted.frame,full,Fin.tail_cons] using tail_independent F.indep

lemma Adapted.frame_span (F : Adapted P Q) : frameSpan F.frame = P.val := by
  apply span_of_frame P.property _ F.frame_li
  intro i
  exact span_inside F.hp F.left (Submodule.subset_span ⟨i,rfl⟩)

/-- In the transverse coordinate, the invariant normal representative
is the integrated cutoff derivative divided by the branch density.
Its other components vanish. Quotienting by P is justified by
`replace_mod_plane`. -/
def delta (F : Adapted P Q) (χ : Cutoff) : Fin (a+1) → Cover m :=
  Pi.single 0 ((tubeIntegral χ * density F.x / density F.frame) • embed F.q)

def jDelta (F : Adapted P Q) (χ : Cutoff) : B m a :=
  replace F.frame (density F.frame) (delta F χ)

lemma jDelta_eq (F : Adapted P Q) (χ : Cutoff) :
    jDelta F χ = (tubeIntegral χ * density F.x) • flagTensor F.q F.p F.x := by
  rw [jDelta,replace,sum_eq_single 0]
  · rw [delta,Pi.single_eq_same,map_smul,slot_embed,smul_smul,
      mul_div_cancel₀ _ (density_ne F.frame_li)]
    simp [Adapted.frame]
  · intro k _ hk
    rw [delta,Pi.single_eq_of_ne hk,map_zero]
  · simp

/-- The test functional only uses the common lattice and the two
contractions, in that order. It contains no relation between boundaries. -/
def tubeTest (F : Adapted P Q) (χ : Cutoff) (η : Dual ℂ (B m a)) : ℂ :=
  tubeIntegral χ * density F.x * evalHigh η (cf F.x) (full F.q F.p F.x)

lemma test_jDelta (F : Adapted P Q) (χ : Cutoff) (η : Dual ℂ (B m a)) :
    η (jDelta F χ) = tubeTest F χ η := by
  rw [jDelta_eq,map_smul];rfl

/-- Interface for a separate analytic realization of the connecting
homomorphism. A single-branch pairing identifies its image uniquely.
No analytic cohomology or current comparison is postulated here. -/
theorem identify_boundary (F : Adapted P Q) (χ : Cutoff) (z : B m a) :
    (∀ η : Dual ℂ (B m a), η z = tubeTest F χ η) ↔ z = jDelta F χ := by
  constructor
  · intro h
    rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℂ]
    intro η
    rw [map_sub,h,test_jDelta,sub_self]
  · rintro rfl;exact test_jDelta F χ

lemma span_edge {z : B m a} (adj : Adjacent P Q) (hz : z ∈ BPQ P Q) (ne : z ≠ 0) :
    Submodule.span ℂ {z} = BPQ P Q := by
  apply Submodule.eq_of_le_of_finrank_le
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)
  · rw [finrank_span_singleton ne,(BPQ_flagLine adj).2]

/-- Lemma 2.1 in the invariant Dolbeault model. The cutoffs on the two
sides can even be different. Both boundary images span the same line. -/
theorem lemma_2_1_dolbeault_stokes_pairing (adj : Adjacent P Q) (F : Adapted P Q)
    (χ ψ : Cutoff) :
    (∀ η : Dual ℂ (B m a), η (jDelta F χ) = (2 * Real.pi * Complex.I) * density F.x *
      evalHigh η (cf F.x) (full F.q F.p F.x)) ∧
    jDelta F.flip ψ = -jDelta F χ ∧
    jDelta F χ ∈ BPQ P Q ∧ jDelta F χ ≠ 0 ∧ jDelta F.flip ψ ∈ BPQ P Q ∧
    jDelta F.flip ψ ≠ 0 ∧ Submodule.span ℂ {jDelta F χ} = BPQ P Q ∧
    Submodule.span ℂ {jDelta F.flip ψ} = BPQ P Q := by
  have opp : jDelta F.flip ψ = -jDelta F χ := by
    rw [jDelta_eq,jDelta_eq,tube_stokes,tube_stokes]
    simp only [Adapted.flip,flagTensor_swap F.q F.p,smul_neg]
  have mem : jDelta F χ ∈ BPQ P Q := by
    rw [jDelta_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨F.q,F.p,F.x,F.hp,F.hq,F.left,F.right,rfl⟩)
  have nz : jDelta F χ ≠ 0 := by
    rw [jDelta_eq,tube_stokes]
    exact smul_ne_zero (mul_ne_zero Complex.two_pi_I_ne_zero (density_ne F.common)) F.nonzero
  have mem' : jDelta F.flip ψ ∈ BPQ P Q := opp.symm ▸ (BPQ P Q).neg_mem mem
  have nz' : jDelta F.flip ψ ≠ 0 := by rw [opp];exact neg_ne_zero.mpr nz
  exact ⟨fun η => by rw [test_jDelta,tubeTest,tube_stokes],opp,mem,nz,mem',nz',
    span_edge adj mem nz,span_edge adj mem' nz'⟩

/-! ### The same exterior map in every frame

To compare the normal obstruction with a pole in an adapted frame,
allow a nonsymmetric ambient matrix as well. The contraction and
insertion can then be made in different coordinate directions. -/

lemma dvol_projector (P : Plane m a) (X : Frame m (a+1)) (sp : frameSpan X = P.val) :
    dvol X = tr m _ (dvol X) • projector P := by
  have hx (i) : X i ∈ frameSpan (chosen P) := by
    rw [(chosen_facts P).1,← sp];exact Submodule.subset_span ⟨i,rfl⟩
  obtain ⟨c,hc⟩ := wedge_multiple (chosen P) X hx
  obtain ⟨d,hd⟩ := wedge_multiple (cf (chosen P)) (cf X) (fun i => cv_mem_span (hx i))
  have mul : dvol X = (c*d*(volume (chosen P) : K)) • projector P := by
    unfold projector unitVol dvol
    rw [← hc,← hd,TensorProduct.smul_tmul_smul,smul_smul,
      mul_inv_cancel_right₀ (Rat.cast_ne_zero.mpr (volume_pos (chosen_facts P).2.1).ne')]
  rw [mul,map_smul,(chosen_facts P).2.2,smul_eq_mul,mul_one]

lemma trace_gram (X : Frame m n) : ι₁ (tr m n (dvol X)) = (gram X).det := by
  change ι₁ (wedgePair m n (exteriorPower.ιMulti K n (cf X))
    (exteriorPower.ιMulti K n X)) = _
  rw [wedgePair_apply,RingHom.map_det,← Matrix.det_transpose (gram X)]
  rfl

def elementary (a : ℕ) (i j : Fin m) : Homology m (a+1) →ₗ[K] B m a :=
  (TensorProduct.mk K ℂ _ 1).comp
    (TensorProduct.map (addColumn a (axisK i)) (contract a (axisK j)))

lemma elementary_frame (i j : Fin m) (X : Frame m (a+1)) :
    elementary a i j (dvol X) = ∑ k : Fin (a+1),
      ι₂ (X k j) • flagTensor (axisK i) (X k) (k.removeNth X) := by
  let A := (exteriorPower.ιMulti K (a+2) (M := V m)).curryLeft (axisK i)
  have hd (x : V m) : dot m (axisK j) (cv x) = bar (x j) := by
    simp [dot_apply,axisK,Pi.single_apply,cv]
  change (1 : ℂ) ⊗ₜ[K] (TensorProduct.map (addColumn a (axisK i))
    (contract a (axisK j)) (dvol X)) = _
  rw [dvol,TensorProduct.map_tmul,contract,addColumn,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.alternatizeUncurryFin_apply,TensorProduct.tmul_sum,TensorProduct.tmul_sum]
  apply sum_congr rfl
  intro k _
  have sign : (-1 : ℤ) ^ k.val • A X = A (Fin.cons (X k) (k.removeNth X)) := by
    simpa only [Fin.insertNth_self_removeNth,Matrix.vecCons] using
      A.neg_one_pow_smul_map_insertNth k (X k) (k.removeNth X)
  change (1 : ℂ) ⊗ₜ[K] (A X ⊗ₜ[K] ((-1 : ℤ) ^ k.val •
    (dot m (axisK j) (cv (X k)) • exteriorPower.ιMulti K a (cf (k.removeNth X))))) = _
  rw [hd,TensorProduct.tmul_smul,TensorProduct.smul_tmul',sign,TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul,iota_smul,mul_one,flagTensor,raw,TensorProduct.smul_tmul',
    smul_eq_mul,mul_one]
  rfl

lemma replace_elementary (X : Frame m (a+1)) (A : Tangent m) (c : ℂ) :
    replace X c (normalLift X A) =
      ∑ i, ∑ j, A i j • (c • elementary a i j (dvol X)) := by
  simp only [replace,normalLift,slot,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_smul,
    elementary_frame,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [mul_smul,smul_comm c]

lemma replace_intrinsic (P : Plane m a) (X : Frame m (a+1)) (sp : frameSpan X = P.val)
    (A : Tangent m) :
    replace X (density X) (normalLift X A) =
      ∑ i, ∑ j, A i j • ((mass P : ℂ) • elementary a i j (projector P)) := by
  rw [replace_elementary,density_of_span P sp]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [dvol_projector P X sp,map_smul]
  change A i j • (((mass P : ℂ) / (gram X).det) •
    (ι₁ (tr m _ (dvol X)) • elementary a i j (projector P))) = _
  rw [trace_gram,smul_smul ((mass P : ℂ) / (gram X).det),div_mul_cancel₀ _ (gram_ne P X sp)]

theorem jNormal_in_frame (P : Plane m a) (X : Frame m (a+1))
    (sp : frameSpan X = P.val) (A : Tangent m) :
    jNormal P A = replace X (density X) (normalLift X A) := by
  have he := replace_intrinsic P (chosen P) (chosen_facts P).1 A
  rw [density_of_span P (chosen_facts P).1,chosen_gram] at he
  rw [replace_intrinsic P X sp A]
  exact he

/-- The computed boundary is also a restriction followed by normal
projection, with exactly the same j as in the matrix expansion. -/
theorem jDelta_normal (F : Adapted P Q) (χ : Cutoff) :
    ∃ A : Tangent m, normalLift F.frame A = delta F χ ∧ jNormal P A = jDelta F χ := by
  obtain ⟨s,hs⟩ := frame_duals (cf_independent F.frame_li)
  let v := (tubeIntegral χ * density F.x / density F.frame) • embed F.q
  let A : Tangent m := Matrix.of (fun i j => v i * ι₁ (s 0 (axisK j)))
  have hv : normalLift F.frame A = delta F χ := by
    funext k i
    have he : s 0 (cf F.frame k) = if k = 0 then 1 else 0 := by
      simpa [Matrix.one_apply] using congrFun (congrFun hs k) 0
    have eval : ∑ j, ι₁ (s 0 (axisK j)) * ι₂ (F.frame k j) =
        ι₁ (s 0 (cf F.frame k)) := by
      conv_rhs => rw [← axis_sum (cf F.frame k),map_sum,map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul,smul_eq_mul,map_mul,mul_comm]
      rfl
    change ∑ j, v i * ι₁ (s 0 (axisK j)) * ι₂ (F.frame k j) = (Pi.single 0 v : Fin (a+1) → Cover m) k i
    simp only [mul_assoc,← Finset.mul_sum,eval,he,Pi.single_apply]
    split <;> simp
  exact ⟨A,hv,by rw [jNormal_in_frame P F.frame F.frame_span,hv];rfl⟩

/-! ### Detection of the normal quotient

A test with the k-th conjugate dual omitted kills every summand except
k. In the holomorphic factor we can then test any form annihilating P.
This proves cancellation in the normal quotient itself. -/

def jMap (P : Plane m a) : (Fin (a+1) → Cover m) →ₗ[ℂ] B m a where
  toFun := replace (chosen P) ((mass P : ℂ) / volume (chosen P))
  map_add' := by intros;simp only [replace,Pi.add_apply,map_add,sum_add_distrib,smul_add]
  map_smul' := by
    intro c F
    simp only [replace,Pi.smul_apply,map_smul,← Finset.smul_sum,RingHom.id_apply]
    rw [smul_comm]

lemma detect_normal {v : Cover m}
    (h : ∀ f : Dual K (V m), P.val ≤ LinearMap.ker f →
      ∑ i, v i * ι₁ (f (axisK i)) = 0) : v ∈ complexSpan P.val := by
  let L := P.val.subtype.comp P.val.subtype.leftInverse
  have fix (u : P.val) : L u.val = u.val :=
    congrArg P.val.subtype (LinearMap.leftInverse_apply_of_inj P.val.ker_subtype u)
  have e : v = ∑ i, v i • embed (L (axisK i)) := by
    funext k
    let f : Dual K (V m) := LinearMap.proj k - (LinearMap.proj k).comp L
    have kill : P.val ≤ LinearMap.ker f := by
      intro u hu
      change u k - L u k = 0
      exact sub_eq_zero.mpr (congrFun (fix ⟨u,hu⟩).symm k)
    have eh := h f kill
    change ∑ i, v i * ι₁ (axisK i k - L (axisK i) k) = 0 at eh
    simp only [map_sub,mul_sub,sum_sub_distrib,sub_eq_zero] at eh
    have one : ∑ i, v i * ι₁ (axisK i k) = v k := by
      simp [axisK,Pi.single_apply]
    rw [one] at eh
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,embed] using eh
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨L (axisK i),(P.val.subtype.leftInverse (axisK i)).property,rfl⟩)

lemma column_test (X : Frame m (a+1)) (li : LinearIndependent K X) (k : Fin (a+1))
    (f : Dual K (V m)) (hf : ∀ i, f (X i) = 0) :
    ∃ η : Dual ℂ (B m a), ∀ l (u : V m),
      η (flagTensor u (X l) (l.removeNth X)) = if l = k then ι₁ (f u) else 0 := by
  let Y : Frame m (a+1) := Fin.cons (X k) (k.removeNth X)
  let σ : Fin (a+1) → Fin (a+1) := Fin.cons k k.succAbove
  have inj : Injective σ := by
    apply Finite.injective_iff_surjective.mpr
    intro l
    by_cases h : l = k
    · exact ⟨0,by simp [σ,h]⟩
    obtain ⟨r,hr⟩ := Fin.exists_succAbove_eq h
    exact ⟨r.succ,by simp [σ,hr]⟩
  have hy : Y = X ∘ σ := by
    funext i
    exact Fin.cases (by simp [Y,σ]) (fun j => by simp [Y,σ,Fin.removeNth]) i
  obtain ⟨s,hs⟩ := frame_duals (show LinearIndependent K Y from hy.symm ▸ li.comp σ inj)
  obtain ⟨t,ht⟩ := frame_duals (cf_independent li)
  have ht' (i j) : t j (cv (X i)) = if i = j then 1 else 0 := by
    simpa only [Matrix.of_apply,Matrix.one_apply,cf,comp_apply] using congrFun (congrFun ht i) j
  let S : Fin (a+2) → Dual K (V m) := Fin.cons f s
  refine ⟨tensorTest S (k.removeNth t),fun l u => ?_⟩
  rw [flagTensor,tensorTest_raw]
  by_cases hl : l = k
  · subst l
    let M := Matrix.of (fun i j => S j (full u (X k) (k.removeNth X) i))
    have high : M.det = f u := by
      have lower : M.submatrix (Fin.succAbove 0) Fin.succ = 1 := by
        rw [Fin.succAbove_zero]
        apply Matrix.ext
        intro i j
        simpa only [M,Matrix.submatrix_apply,Matrix.of_apply,full,S,Fin.cons_succ,Y] using
          congrFun (congrFun hs i) j
      rw [Matrix.det_succ_column_zero,sum_eq_single 0]
      · rw [lower,Matrix.det_one];simp [M,S,full]
      · intro i _ hi
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq hi
        have hz : M (Fin.succAbove 0 j) 0 = 0 := by
          change f (Y j) = 0
          rw [hy];exact hf _
        rw [hz,mul_zero,zero_mul]
      · simp
    have low : (Matrix.of fun i j => k.removeNth t j (cf (k.removeNth X) i)) = 1 := by
      ext i j
      simp [cf,Fin.removeNth,ht',Matrix.one_apply,Fin.succAbove_right_injective.eq_iff]
    rw [high,low,Matrix.det_one,mul_one,ite_eq_left rfl]
  · obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq (Ne.symm hl)
    have zero : (Matrix.of fun i j => k.removeNth t j (cf (l.removeNth X) i)).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero i
      intro j
      change t (k.succAbove j) (cv (X (l.succAbove i))) = 0
      rw [hi,ht',ite_eq_right (Fin.ne_succAbove _ _)]
    rw [zero,mul_zero,map_zero,ite_eq_right hl]

theorem jMap_zero_iff (P : Plane m a) (F : Fin (a+1) → Cover m) :
    jMap P F = 0 ↔ ∀ k, (complexSpan P.val).mkQ (F k) = 0 := by
  have col (k) : chosen P k ∈ P.val := by
    rw [← (chosen_facts P).1];exact Submodule.subset_span ⟨k,rfl⟩
  constructor
  · intro hz k
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    apply detect_normal
    intro f hf
    obtain ⟨η,hη⟩ := column_test (chosen P) (chosen_facts P).2.1 k f
      (fun i => LinearMap.mem_ker.mp (hf (col i)))
    have ne : (mass P : ℂ) / volume (chosen P) ≠ 0 :=
      div_ne_zero (Rat.cast_ne_zero.mpr (mass_pos P).ne')
        (Rat.cast_ne_zero.mpr (volume_pos (chosen_facts P).2.1).ne')
    have eq := congrArg η hz
    change η (((mass P : ℂ) / volume (chosen P)) • ∑ l, ∑ i, F l i •
      flagTensor (axisK i) (chosen P l) (l.removeNth (chosen P))) = η 0 at eq
    simp only [map_smul,map_sum,hη,
      smul_eq_mul,mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,
      ite_true,map_zero] at eq
    exact (mul_eq_zero.mp eq).resolve_left ne
  · intro hz
    have h := replace_mod_plane col ((mass P : ℂ) / volume (chosen P)) (F := F)
      (G := 0) (fun k => by rw [hz,Pi.zero_apply,map_zero])
    exact h.trans (map_zero (jMap P))

/-! ### Orient once, then take a linear scalar coordinate on each line -/

def edgeFrame (e : Edge m a) := chooseFrame e.adj

lemma edgeFacts (e : Edge m a) :
    jDelta (edgeFrame e).flip cubic = -jDelta (edgeFrame e) cubic ∧
    jDelta (edgeFrame e) cubic ∈ BPQ e.src e.dst ∧ jDelta (edgeFrame e) cubic ≠ 0 := by
  obtain ⟨_,o,h,k,_⟩ := lemma_2_1_dolbeault_stokes_pairing e.adj (edgeFrame e) cubic cubic
  exact ⟨o,h,k⟩

def generator (e : Edge m a) : BPQ e.src e.dst := ⟨_,(edgeFacts e).2.1⟩

lemma generator_ne (e : Edge m a) : generator e ≠ 0 :=
  fun h => (edgeFacts e).2.2 (congrArg Subtype.val h)

def lineCoord (e : Edge m a) : Dual ℂ (BPQ e.src e.dst) :=
  (edge_coefficient e (generator e) (generator_ne e)).choose

theorem lineCoord_spec (e : Edge m a) (z : BPQ e.src e.dst) :
    lineCoord e z • jDelta (edgeFrame e) cubic = z.val ∧
    lineCoord e z • jDelta (edgeFrame e).flip cubic = -z.val := by
  have h := (edge_coefficient e (generator e) (generator_ne e)).choose_spec z
  have h' : lineCoord e z • jDelta (edgeFrame e) cubic = z.val := congrArg Subtype.val h
  exact ⟨h',by rw [(edgeFacts e).1,smul_neg,h']⟩

def bothEnds (e : Edge m a) : Vertices m a :=
  insertB e.src (jDelta (edgeFrame e) cubic) +
  insertB e.dst (jDelta (edgeFrame e).flip cubic)

lemma bothEnds_eq (e : Edge m a) : bothEnds e = side e (generator e) := by
  rw [bothEnds,(edgeFacts e).1,map_neg,← sub_eq_add_neg,
    insertB_mem _ (BPQ_left _ _ (edgeFacts e).2.1),insertB_mem _ (BPQ_right _ _ (edgeFacts e).2.1)]
  rfl

theorem transfer_scalar (e : Edge m a) (z : BPQ e.src e.dst) :
    lineCoord e z • bothEnds e = side e z := by
  rw [bothEnds_eq,← map_smul]
  exact congrArg (side e) ((edge_coefficient e (generator e) (generator_ne e)).choose_spec z)

def internal (s : Finset (Plane m a)) : Set (Edge m a) :=
  {e | e.src ∈ s ∧ e.dst ∈ s}

lemma internal_finite (s : Finset (Plane m a)) : (internal s).Finite := by
  refine Set.Finite.of_injOn (f := fun e : Edge m a => (e.src,e.dst))
    (t := (s : Set (Plane m a)) ×ˢ (s : Set (Plane m a))) (fun _ h => h) ?_
    (s.finite_toSet.prod s.finite_toSet)
  rintro ⟨p,q,h,o⟩ _ ⟨u,v,k,r⟩ _ he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rfl

def fixedEdges (s : Finset (Plane m a)) : Finset (Edge m a) := (internal_finite s).toFinset

lemma mem_fixedEdges {e : Edge m a} {s : Finset (Plane m a)} :
    e ∈ fixedEdges s ↔ e.src ∈ s ∧ e.dst ∈ s := Set.Finite.mem_toFinset _

section Weights
variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {s : Finset (Plane m a)} {w : Plane m a → ℚ} {μ : D →ₗ[ℂ] (V m →₀ ℂ)}
  (C : IntegralSolution s w μ)

def edgeMap (e : Edge m a) : D →ₗ[ℂ] BPQ e.src e.dst :=
  (DirectSum.component ℂ _ (fun e : Edge m a => ↥(BPQ e.src e.dst)) e).comp C.edge

def scalePair (e : Edge m a) : ℂ := ((C.mult e.src : ℂ) * C.mult e.dst)⁻¹

/-- One linear map per edge, independent of the tangent argument and of
the copies. Only the component carrying this coefficient varies. -/
def pairCoeff (e : Edge m a) : D →ₗ[ℂ] ℂ :=
  scalePair C e • (lineCoord e).comp (edgeMap C e)

lemma pairCoeff_eq (e : Edge m a) (d : D) :
    pairCoeff C e d = scalePair C e * lineCoord e (C.edge d e) := rfl

theorem pairCoeff_both (e : Edge m a) (d : D) :
    pairCoeff C e d • jDelta (edgeFrame e) cubic = scalePair C e • (C.edge d e).val ∧
    pairCoeff C e d • jDelta (edgeFrame e).flip cubic = -(scalePair C e • (C.edge d e).val) := by
  obtain ⟨h,k⟩ := lineCoord_spec e (C.edge d e)
  rw [pairCoeff_eq,mul_smul,mul_smul,h,k,smul_neg]
  exact ⟨rfl,rfl⟩

lemma pair_transfer (e : Edge m a) (d : D) :
    pairCoeff C e d • bothEnds e = scalePair C e • side e (C.edge d e) := by
  rw [pairCoeff_eq,mul_smul,transfer_scalar]

end Weights

/-! ### A component in the actual quotient torus

An intersection is the image of the simultaneous incidence locus in
the cover. Choose from that locus as a set, so reversing the arguments
selects exactly the same component. -/

def inc (m : ℕ) : V m →+ Cover m where
  toFun := embed
  map_zero' := by funext i;simp [embed]
  map_add' := by intros;funext i;simp [embed]

def deck (m : ℕ) := (periods m).L.toAddSubgroup.map (inc m)
abbrev Torus (m : ℕ) := Cover m ⧸ deck m
def project (m : ℕ) : Cover m → Torus m := QuotientAddGroup.mk

def locus (P Q : Plane m a) (x y : V m) : Set (Cover m) :=
  {z | OnBranch P.val x z ∧ OnBranch Q.val y z}

def component (S : Set (Cover m)) (h : S.Nonempty) : Set (Torus m) :=
  connectedComponentIn (project m '' S) (project m h.choose)

lemma component_spec (S : Set (Cover m)) (h : S.Nonempty) :
    IsConnected (component S h) ∧ component S h ⊆ project m '' S ∧
    project m h.choose ∈ component S h := by
  have mem : project m h.choose ∈ project m '' S := ⟨_,h.choose_spec,rfl⟩
  exact ⟨isConnected_connectedComponentIn_iff.mpr mem,connectedComponentIn_subset _ _,
    mem_connectedComponentIn mem⟩

lemma on_translate {W : Space m} {x : V m} {z t : Cover m} (h : OnBranch W x z)
    (ht : t ∈ complexSpan W) : OnBranch W x (z+t) := by
  obtain ⟨l,hl,hz⟩ := h
  exact ⟨l,hl,by rw [show z+t-embed x-embed l = z-embed x-embed l+t by abel]
                 exact Submodule.add_mem _ hz ht⟩

lemma component_contains {x y : V m} (h : (locus P Q x y).Nonempty)
    {t : Cover m} (ht : t ∈ complexSpan (P.val ⊓ Q.val)) :
    project m (h.choose + t) ∈ component (locus P Q x y) h := by
  let U := complexSpan (P.val ⊓ Q.val)
  let f : U → Torus m := fun v => project m (h.choose + v.val)
  have hc : Continuous f := by
    have hp : Continuous (project m) := continuous_quot_mk
    exact hp.comp (continuous_const.add continuous_subtype_val)
  have sub : Set.range f ⊆ project m '' locus P Q x y := by
    rintro _ ⟨v,rfl⟩
    have hv := v.property
    change v.val ∈ complexSpan (P.val ⊓ Q.val) at hv
    rw [span_inf] at hv
    exact ⟨h.choose+v.val,⟨on_translate h.choose_spec.1 hv.1,on_translate h.choose_spec.2 hv.2⟩,rfl⟩
  have mem : project m h.choose ∈ Set.range f := ⟨0,by simp [f]⟩
  exact (isPreconnected_range hc).subset_connectedComponentIn mem sub ⟨⟨t,ht⟩,rfl⟩

lemma component_swap {x y : V m} (h : (locus P Q x y).Nonempty)
    (k : (locus Q P y x).Nonempty) : component (locus P Q x y) h = component (locus Q P y x) k := by
  have eq : locus P Q x y = locus Q P y x := Set.ext fun _ => and_comm
  congr 1

structure PlacedPart (m : ℕ) (D : Type) [AddCommGroup D] [Module ℂ D] where
  place : Set (Torus m)
  coeff : D →ₗ[ℂ] ℂ

section Copies
variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {s : Finset (Plane m a)} {w : Plane m a → ℚ} {μ : D →ₗ[ℂ] (V m →₀ ℂ)}
  (C : IntegralSolution s w μ) {R N : ℕ} (x : Params m C.count R)

def assigned (e : Edge m a) {i j : C.planes} {c : Copies C.count R i}
    {l : Copies C.count R j} (h : Neighbour C.index x i j c l) : PlacedPart m D :=
  ⟨component (locus i.val j.val (x i c) (x j l)) h, pairCoeff C e⟩

theorem assigned_spec (e : Edge m a) {i j : C.planes} {c : Copies C.count R i}
    {l : Copies C.count R j} (h : Neighbour C.index x i j c l) :
    IsConnected (assigned C x e h).place ∧
    (assigned C x e h).place ⊆ project m '' locus i.val j.val (x i c) (x j l) ∧
    (assigned C x e h).coeff = pairCoeff C e ∧
    ∀ k : Neighbour C.index x j i l c, assigned C x e h = assigned C x e k := by
  have hk := component_spec (locus i.val j.val (x i c) (x j l)) h
  refine ⟨hk.1,hk.2.1,rfl,fun k => ?_⟩
  unfold assigned
  rw [component_swap (P := i.val) (Q := j.val) (x := x i c) (y := x j l) h k]

def otherEnd (i : C.planes) (e : Edge m a) : C.planes :=
  if h : e.src ∈ C.planes ∧ e.dst ∈ C.planes then
    if i.val = e.src then ⟨e.dst,h.2⟩ else ⟨e.src,h.1⟩
  else i

def principalTerm (i : C.planes) (c : Copies C.count R i) (d : D) (e : Edge m a) : B m a :=
  if i.val = e.src ∨ i.val = e.dst then
    ∑ l : {l // Neighbour C.index x i (otherEnd C i e) c l},
      (assigned C x e l.property).coeff d • atVertex i.val (bothEnds e)
  else 0

lemma endpoint_facts (i : C.planes) {e : Edge m a} (he : e ∈ fixedEdges C.planes)
    (hi : i.val = e.src ∨ i.val = e.dst) :
    Adjacent (C.index i) (C.index (otherEnd C i e)) ∧
    scalePair C e = ((C.count i : ℂ) * C.count (otherEnd C i e))⁻¹ := by
  have h := mem_fixedEdges.mp he
  by_cases hs : i.val = e.src
  · simp only [otherEnd,dite_eq_left h,hs,ite_true,IntegralSolution.index,
      IntegralSolution.count,scalePair]
    exact ⟨e.adj,trivial⟩
  have hd := hi.resolve_left hs
  have hne : e.dst ≠ e.src := hd ▸ hs
  have rev : Adjacent e.dst e.src := by unfold Adjacent;rw [inf_comm];exact e.adj
  simp only [otherEnd,dite_eq_left h,hd,hne,ite_false,IntegralSolution.index,
    IntegralSolution.count,scalePair]
  exact ⟨rev,by rw [mul_comm]⟩

lemma principalTerm_eq (hx : Uniform C.index C.count R N x) (i : C.planes)
    (c : Copies C.count R i) (d : D) {e : Edge m a} (he : e ∈ fixedEdges C.planes) :
    principalTerm C x i c d e = (C.count i : ℂ)⁻¹ • atVertex i.val (side e (C.edge d e)) := by
  unfold principalTerm
  split_ifs with hi
  · obtain ⟨adj,hs⟩ := endpoint_facts C i he hi
    have pos (j : C.planes) : 0 < C.count j := C.positive _ j.property
    have eq : pairCoeff C e d • atVertex i.val (bothEnds e) =
        ((C.count i : ℂ) * C.count (otherEnd C i e))⁻¹ • atVertex i.val (side e (C.edge d e)) := by
      rw [← map_smul,pair_transfer,map_smul,hs]
    simp only [assigned,eq]
    exact copy_sum C.index hx pos adj c _
  · obtain ⟨hs,hd⟩ := not_or.mp hi
    simp only [side,LinearMap.coe_mk,AddHom.coe_mk,map_sub,at_other hs,at_other hd,
      sub_zero,smul_zero]

/-- Enlarge each support to exactly the same finite index set for
every d. Missing edges contribute zero even if their copies meet. -/
theorem fixed_balance (hx : Uniform C.index C.count R N x) (i : C.planes)
    (c : Copies C.count R i) (d : D) :
    ∑ e ∈ fixedEdges C.planes, principalTerm C x i c d e =
      -atVertex i.val (obstruction i.val (μ d)) := by
  have sub : (C.edge d).support ⊆ fixedEdges C.planes :=
    fun e he => mem_fixedEdges.mpr (C.supported d e (DFinsupp.mem_support_iff.mp he))
  rw [← balance_per_copy C hx i c d,← sum_subset sub]
  · rw [← sum_coe_sort (C.edge d).support (principalTerm C x i c d)]
    exact sum_congr rfl fun e _ =>
      (principalTerm_eq C x hx i c d (sub e.property)).trans (copyTerm_eq C hx i c d e).symm
  · intro e he h
    have hz : C.edge d e = 0 := by
      by_contra hn
      exact h (DFinsupp.mem_support_iff.mpr hn)
    rw [principalTerm_eq C x hx i c d he,hz,map_zero,map_zero,smul_zero]

end Copies

/-- Transport a transverse representative to the chosen invariant
frame. Its class modulo the tangent space is independent of the
extension in `jDelta_normal`, by `jMap_zero_iff`. -/
def normalPole (F : Adapted P Q) : Fin (a+1) → Cover m :=
  normalLift (chosen P) (jDelta_normal F cubic).choose

lemma normalPole_eq (F : Adapted P Q) : jMap P (normalPole F) = jDelta F cubic :=
  (jDelta_normal F cubic).choose_spec.2

def poleAt (P : Plane m a) (e : Edge m a) : Fin (a+1) → Cover m :=
  (if P = e.src then normalPole (edgeFrame e) else 0) +
  (if P = e.dst then normalPole (edgeFrame e).flip else 0)

lemma pole_insert (R : Plane m a) (F : Adapted P Q) :
    jMap R (if R = P then normalPole F else 0) = atVertex R (insertB P (jDelta F cubic)) := by
  have mem : jDelta F cubic ∈ BP P := by
    rw [jDelta_eq]
    exact Submodule.smul_mem _ _ (flagTensor_mem _ F.hp F.left)
  rw [insertB_mem P mem]
  split_ifs with h
  · subst R
    rw [normalPole_eq]
    change _ = (atPlane P _ P).val
    rw [atPlane,DirectSum.lof_eq_of,DirectSum.of_eq_same]
  · rw [map_zero,at_other h]

lemma poleAt_eq (P : Plane m a) (e : Edge m a) :
    jMap P (poleAt P e) = atVertex P (bothEnds e) := by
  rw [poleAt,map_add,pole_insert,pole_insert,bothEnds,map_add]

section NormalCopies
variable {D : Type} [AddCommGroup D] [Module ℂ D]
  {s : Finset (Plane m a)} {w : Plane m a → ℚ} {μ : D →ₗ[ℂ] (V m →₀ ℂ)}
  (C : IntegralSolution s w μ) {R : ℕ} (x : Params m C.count R)

def normalParts (i : C.planes) (c : Copies C.count R i) (d : D) (e : Edge m a) :
    Fin (a+1) → Cover m :=
  if i.val = e.src ∨ i.val = e.dst then
    ∑ l : {l // Neighbour C.index x i (otherEnd C i e) c l},
      (assigned C x e l.property).coeff d • poleAt i.val e
  else 0

lemma normalParts_eq (i : C.planes) (c : Copies C.count R i) (d : D) (e : Edge m a) :
    jMap i.val (normalParts C x i c d e) = principalTerm C x i c d e := by
  unfold normalParts principalTerm
  split_ifs <;> simp only [map_sum,map_smul,poleAt_eq,map_zero]

end NormalCopies

/-! ### Assembly and the two dimensions used in the paper -/

def ComplexTripleBound {I : Type} (P : I → Plane m a) {w : I → ℕ} {R : ℕ}
    (x : Params m w R) : Prop :=
  ∀ c d e : Branch w R, c ≠ d → c ≠ e → d ≠ e →
    (∃ z, OnBranch (P c.1).val (x c.1 c.2) z ∧ OnBranch (P d.1).val (x d.1 d.2) z ∧
      OnBranch (P e.1).val (x e.1 e.2) z) →
    finrank ℂ (complexSpan (P c.1).val ⊓ complexSpan (P d.1).val ⊓
      complexSpan (P e.1).val : Submodule ℂ (Cover m)) < a

/-- `union` retains the class equation, the two coefficient bounds,
all original directions, reducedness, and the uniform-fibre witnesses.
The two terms on an incident pair are attached to one component and
have one common complex-linear coefficient. -/
structure GeometricBalance (s : Finset (Plane m a)) (w : Plane m a → ℚ)
    (D : Submodule ℂ (Tangent m)) where
  union : Realization s w ((polarized m).comp D.subtype)
  triple : ComplexTripleBound union.base.index union.x
  paired : ∀ (e : Edge m a) (i j : union.base.planes), i.val = e.src → j.val = e.dst →
    ∀ (c : Copies union.base.count union.R i) (l : Copies union.base.count union.R j)
      (h : Neighbour union.base.index union.x i j c l),
      IsConnected (assigned union.base union.x e h).place ∧
      (assigned union.base union.x e h).place ⊆ project m '' locus i.val j.val (union.x i c) (union.x j l) ∧
      (∀ k : Neighbour union.base.index union.x j i l c,
        assigned union.base union.x e h = assigned union.base union.x e k) ∧
      ∀ d : D,
        (assigned union.base union.x e h).coeff d • jDelta (edgeFrame e) cubic =
          scalePair union.base e • (union.base.edge d e).val ∧
        (assigned union.base union.x e h).coeff d • jDelta (edgeFrame e).flip cubic =
          -(scalePair union.base e • (union.base.edge d e).val)
  balance : ∀ i c (d : D),
    ∑ e ∈ fixedEdges union.base.planes, principalTerm union.base union.x i c d e =
      -jNormal i.val d.val

/-- Unit-weight balance in Hom(P̄,V/P), evaluated on each conjugate
basis vector. No injectivity hypothesis on the exterior map is needed. -/
theorem GeometricBalance.normal_balance {s : Finset (Plane m a)} {w : Plane m a → ℚ}
    {D : Submodule ℂ (Tangent m)} (G : GeometricBalance s w D) (i : G.union.base.planes)
    (c : Copies G.union.base.count G.union.R i) (d : D) (k : Fin (a+1)) :
    ∑ e ∈ fixedEdges G.union.base.planes,
      (complexSpan i.val.val).mkQ (normalParts G.union.base G.union.x i c d e k) =
        -(complexSpan i.val.val).mkQ (normalLift (chosen i.val) d.val k) := by
  have e : jMap i.val ((∑ e ∈ fixedEdges G.union.base.planes,
      normalParts G.union.base G.union.x i c d e) + normalLift (chosen i.val) d.val) = 0 := by
    simp only [map_add,map_sum,normalParts_eq,G.balance]
    exact neg_add_cancel _
  have h := (jMap_zero_iff _ _).mp e k
  rw [Pi.add_apply,Finset.sum_apply,map_add,map_sum] at h
  exact eq_neg_of_add_eq_zero_left h

theorem geometric_of_realization {s : Finset (Plane m a)} {w : Plane m a → ℚ}
    {D : Submodule ℂ (Tangent m)} (hs : ∀ A : D, A.val.IsSymm)
    (U : Realization s w ((polarized m).comp D.subtype)) :
    Nonempty (GeometricBalance s w D) := by
  refine ⟨⟨U,no_complex_triple U.no_triples,?_,?_⟩⟩
  · intro e i j _ _ c l h
    obtain ⟨hc,sub,_,swap⟩ := assigned_spec U.base U.x e h
    exact ⟨hc,sub,swap,pairCoeff_both U.base e⟩
  · intro i c d
    rw [fixed_balance U.base U.x U.uniform,LinearMap.comp_apply,Submodule.subtype_apply]
    exact congrArg Neg.neg (obstruction_polarized_expansion i.val d.val (hs d)).2

/-- Theorem 4.1 for any polarized tangent subspace satisfying (1). -/
theorem theorem_4_1_geometric_balance (m n : ℕ) (hn : 2 ≤ n) (hm : n ≤ m-2)
    (s : Finset (Plane m (n-1))) (w : Plane m (n-1) → ℚ) (hw : ∀ P ∈ s, 0 < w P)
    (D : Submodule ℂ (Tangent m)) (hs : ∀ A : D, A.val.IsSymm)
    (h : Hodge s w ((polarized m).comp D.subtype)) :
    Nonempty (GeometricBalance s w D) := by
  obtain ⟨U⟩ := (theorem_4_1_subspace m n hn hm s w hw D hs h).1
  exact geometric_of_realization hs U

theorem theorem_4_1_geometric_balance_4_2 (s : Finset (Plane 4 1)) (w : Plane 4 1 → ℚ)
    (hw : ∀ P ∈ s, 0 < w P) (D : Submodule ℂ (Tangent 4)) (hs : ∀ A : D, A.val.IsSymm)
    (h : Hodge s w ((polarized 4).comp D.subtype)) :
    Nonempty (GeometricBalance s w D) := by
  obtain ⟨U⟩ := theorem_4_1_4_2 s w hw D hs h
  exact geometric_of_realization hs U

theorem theorem_4_1_geometric_balance_8_4 (s : Finset (Plane 8 3)) (w : Plane 8 3 → ℚ)
    (hw : ∀ P ∈ s, 0 < w P) (D : Submodule ℂ (Tangent 8)) (hs : ∀ A : D, A.val.IsSymm)
    (h : Hodge s w ((polarized 8).comp D.subtype)) :
    Nonempty (GeometricBalance s w D) :=
  theorem_4_1_geometric_balance 8 4 (by decide) (by decide) s w hw D hs h

theorem hodge_iff_normal_equation (s : Finset (Plane m a)) (w : Plane m a → ℚ)
    (D : Submodule ℂ (Tangent m)) (hs : ∀ A : D, A.val.IsSymm) :
    Hodge s w ((polarized m).comp D.subtype) ↔
      ∀ A : D, ∑ P ∈ s, (w P : ℂ) • jNormal P A.val = 0 := by
  unfold Hodge
  apply forall_congr'
  intro A
  have he (P : Plane m a) : total m a (obstruction P (polarized m A.val)) = jNormal P A.val := by
    have eq : total m a (obstruction P (polarized m A.val)) =
        atVertex P (obstruction P (polarized m A.val)) := by
      obtain ⟨z,hz,_⟩ := obstruction_at P (polarized m A.val)
      rw [hz,total_atPlane]
      change z.val = (atPlane P z P).val
      rw [atPlane,DirectSum.lof_eq_of,DirectSum.of_eq_same]
    exact eq.trans (obstruction_polarized_expansion P A.val (hs A)).2
  simp only [LinearMap.comp_apply,Submodule.subtype_apply,normalList_apply,map_sum,map_smul,he]

end Proofs.WeilObstructions.WO_G1
