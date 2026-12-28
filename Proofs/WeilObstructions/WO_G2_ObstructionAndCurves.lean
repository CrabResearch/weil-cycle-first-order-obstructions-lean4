import Proofs.WeilObstructions.WO_A3_ShearExample
import Proofs.WeilObstructions.WO_A4_RadicalSyzygy
import Proofs.WeilObstructions.WO_G1_DolbeaultBalance

/-!
# Paper F, §6. The obstruction on the elliptic curve

Coordinates in the equations are those of §6. The homology of the graph
configuration uses the order of §5. All indices here start at zero.

* `FlatCharts` lists the local comparison data needed from an embedded
  lift. The theorems exclude such data. Passage from a scheme lift to
  analytic charts, including extension across codimension two and the
  smooth periodic trivialization on the curve, is outside this model.
* `h0_E3` and `periodic_stokes` prove the needed statements on sections
  and primitives on the Gaussian torus. `Origin.zero` uses flatness at
  the triple point. `flat_regular` handles each constituent separately.
* `CoordinateExample` records the arrays, class, incidence graph and
  paired principal parts. `shear_tensor` identifies the §5 average in
  the homology model. `place_W` and `surviving_Weil` treat the translated
  configuration and the projection of the enlarged class.
-/

noncomputable section

namespace Proofs.WeilObstructions.WO_G2

open Proofs.WeilObstructions WO_A1 WO_A2 WO_G1
open scoped Classical ComplexConjugate TensorProduct Interval
open Finset Function
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 160000

abbrev Col := Fin 8
abbrev Row := Fin 4

def relabel : Equiv.Perm Col := Equiv.swap 2 4
def first : Finset Col := {0,1,2,3}

def direction : Tangent 8 := Matrix.of (WO_A4.mu ℂ)
def pull (A : Tangent 8) : Tangent 8 := A.submatrix relabel relabel

/-- The transposition (3 5) in one-based notation. In graph coordinates
the obstructing change has the matrix unit E₁₁ in the upper right block. -/
theorem perm_reconcile_wo_a4 :
    first.image relabel = WO_A4.firstHalf ∧
    (∀ i, relabel i ∈ WO_A4.firstHalf ↔ i ∈ first) ∧
    (∀ i, relabel (relabel i) = i) ∧
    pull direction = Matrix.single 0 4 1 + Matrix.single 4 0 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  ext i j
  have he : ∀ i j : Col,
      ((relabel i = 0 ∧ relabel j = 2) ∨ (relabel i = 2 ∧ relabel j = 0)) ↔
        ((0 = i ∧ 4 = j) ∨ (4 = i ∧ 0 = j)) := by decide
  simp only [pull, Matrix.submatrix_apply, direction, Matrix.of_apply, WO_A4.mu, he,
    Matrix.add_apply, Matrix.single_apply]
  split_ifs <;> grind

def split : Submodule ℂ (Tangent 8) where
  carrier := {A | A.IsSymm ∧ ∀ i j, (i ∈ first ↔ j ∈ first) → A i j = 0}
  zero_mem' := ⟨by simp [Matrix.IsSymm], fun _ _ _ => rfl⟩
  add_mem' := by
    rintro A B ⟨ha, h⟩ ⟨hb, k⟩
    exact ⟨ha.add hb, fun i j e => by rw [Matrix.add_apply, h i j e, k i j e, add_zero]⟩
  smul_mem' := by
    rintro c A ⟨ha, h⟩
    exact ⟨ha.smul c, fun i j e => by rw [Matrix.smul_apply, h i j e, smul_zero]⟩

theorem direction_split : pull direction ∈ split := by
  obtain ⟨hs,hz,_⟩ := WO_A4.split_direction ℂ
  refine ⟨Matrix.ext fun i j => hs _ _, fun i j h => ?_⟩
  by_contra ne
  have he := hz (relabel i) (relabel j) ne
  simp only [perm_reconcile_wo_a4.2.1] at he
  tauto

/-! ### Two period computations on the Gaussian square -/

open Complex MeasureTheory
abbrev periodsE := Submodule.span ℤ (Set.range Complex.basisOneI)
abbrev E := ℂ ⧸ periodsE
def pr : ℂ →+ E := periodsE.mkQ.toAddMonoidHom

lemma pr_one : pr 1 = 0 := by
  apply (Submodule.Quotient.mk_eq_zero periodsE).mpr
  exact Submodule.subset_span ⟨0, by simp⟩

lemma pr_I : pr I = 0 := by
  apply (Submodule.Quotient.mk_eq_zero periodsE).mpr
  exact Submodule.subset_span ⟨1, by simp⟩

instance : Infinite E := by
  refine ⟨fun h => not_countable (α := ℝ) ?_⟩
  refine @Function.Injective.countable ℝ ℂ ?_ _ Complex.ofReal_injective
  have : Countable periodsE := inferInstance
  exact Countable.of_equiv (E × periodsE)
    (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := periodsE.toAddSubgroup)).symm

def lo : ℝ := -1 / 2
def hi : ℝ := 1 / 2
def square : Set ℂ := [[lo, hi]] ×ℂ [[lo, hi]]

/-- Opposite side differences, with the orientation of dz. -/
theorem square_stokes (g : ℂ → ℂ) (hg : DifferentiableOn ℂ g square) :
    (∫ t : ℝ in lo..hi, g (t + lo * I) - g (t + hi * I)) +
    I * (∫ t : ℝ in lo..hi, g (hi + t * I) - g (lo + t * I)) = 0 := by
  have h (a : ℝ) (ha : a ∈ Set.uIcc lo hi) :
      IntervalIntegrable (fun t : ℝ => g (t + a * I)) volume lo hi ∧
      IntervalIntegrable (fun t : ℝ => g (a + t * I)) volume lo hi := by
    constructor
    · refine (hg.continuousOn.comp (by fun_prop : Continuous (fun t : ℝ =>
        (t : ℂ) + a * I)).continuousOn ?_).intervalIntegrable
      intro t ht
      exact ⟨by simpa using ht, by simpa using ha⟩
    · refine (hg.continuousOn.comp (by fun_prop : Continuous (fun t : ℝ =>
        (a : ℂ) + t * I)).continuousOn ?_).intervalIntegrable
      intro t ht
      exact ⟨by simpa using ha, by simpa using ht⟩
  obtain ⟨bl,ll⟩ := h lo Set.left_mem_uIcc
  obtain ⟨bt,lr⟩ := h hi Set.right_mem_uIcc
  rw [intervalIntegral.integral_sub bl bt, intervalIntegral.integral_sub lr ll, mul_sub,
    ← add_sub_assoc]
  exact integral_boundary_rect_eq_zero_of_differentiableOn g ⟨lo,lo⟩ ⟨hi,hi⟩ hg

def kernelE (t : ℝ) : ℝ := 1 / (t^2 + 1/4)

lemma kernel_pos : 0 < ∫ t in lo..hi, kernelE t := by
  have hp (t : ℝ) : 0 < t^2 + 1/4 := by positivity
  refine intervalIntegral.integral_pos (by norm_num [lo, hi]) ?_
    (fun t _ => (one_div_pos.mpr (hp t)).le) ⟨0, by norm_num [lo,hi], one_div_pos.mpr (hp 0)⟩
  exact (continuous_const.div (by fun_prop) (fun t => (hp t).ne')).continuousOn

lemma reciprocal_edges (t : ℝ) (r : ℂ) :
    r / (t + hi * I) - r / (t + lo * I) = (-I * r) * kernelE t ∧
    r / (lo + t * I) - r / (hi + t * I) = -r * kernelE t := by
  have ha : (t : ℂ) + hi * I ≠ 0 := fun h => by
    have := congrArg im h
    norm_num [hi] at this
  have hb : (t : ℂ) + lo * I ≠ 0 := fun h => by
    have := congrArg im h
    norm_num [lo] at this
  have hc : (lo : ℂ) + t * I ≠ 0 := fun h => by
    have := congrArg re h
    norm_num [lo] at this
  have hd : (hi : ℂ) + t * I ≠ 0 := fun h => by
    have := congrArg re h
    norm_num [hi] at this
  have e : (kernelE t : ℂ) = 1 / ((t : ℂ)^2 + 1/4) := by simp [kernelE]
  have hn : (t : ℂ)^2 + 1/4 ≠ 0 := by
    have h := ofReal_ne_zero.mpr (show t^2 + 1/4 ≠ 0 by positivity)
    push_cast at h
    exact h
  rw [e]
  constructor
  · rw [div_sub_div _ _ ha hb, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero ha hb) hn]
    norm_num [hi,lo]
    ring_nf
    simp
    ring
  · rw [div_sub_div _ _ hc hd, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero hc hd) hn]
    norm_num [hi,lo]
    ring_nf
    simp

/-- The regular part on a square centred at the allowed pole. Values
at the pole use the finite part, with division by zero interpreted as zero. -/
structure SimplePole (f : E → ℂ) (p : E) : Prop where
  off : ∀ z, pr z ≠ p → DifferentiableAt ℂ (f ∘ pr) z
  laurent : ∀ a, pr a = p → ∃ r : ℂ, ∀ z ∈ square,
    DifferentiableAt ℂ (fun w => f (pr (w + a)) - r / w) z

lemma periodic_residue {f : E → ℂ} {a r : ℂ}
    (h : DifferentiableOn ℂ (fun w => f (pr (w + a)) - r / w) square) :
    r = 0 := by
  have st := square_stokes _ h
  have hor (t : ℝ) : pr (t + hi * I + a) = pr (t + lo * I + a) := by
    rw [show (t : ℂ) + hi * I + a = t + lo * I + a + I by norm_num [lo,hi]; ring,
      map_add, pr_I, add_zero]
  have vert (t : ℝ) : pr (hi + t * I + a) = pr (lo + t * I + a) := by
    rw [show (hi : ℂ) + t * I + a = lo + t * I + a + 1 by norm_num [lo,hi]; ring,
      map_add, pr_one, add_zero]
  simp only [hor,vert,sub_sub_sub_cancel_left, (reciprocal_edges _ r).1,
    (reciprocal_edges _ r).2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal] at st
  have hn : (↑(∫ t in lo..hi, kernelE t) : ℂ) ≠ 0 := ofReal_ne_zero.mpr kernel_pos.ne'
  apply (mul_eq_zero.mp (show r * (↑(∫ t in lo..hi, kernelE t) : ℂ) = 0 from ?_)).resolve_right hn
  apply (mul_eq_zero.mp (show (-2 * I) * (r * (↑(∫ t in lo..hi, kernelE t) : ℂ)) = 0 from
    by linear_combination st)).resolve_left (by simp)

theorem periodic_liouville {f : E → ℂ} {p : E} (h : SimplePole f p) (x y : E) :
    f x = f y := by
  have hd : Differentiable ℂ (f ∘ pr) := by
    intro z
    by_cases he : pr z = p
    · obtain ⟨r,hr⟩ := h.laurent z he
      have er := periodic_residue (fun w hw => (hr w hw).differentiableWithinAt)
      have h0 := hr 0 (by norm_num [square, Complex.mem_reProdIm, Set.mem_uIcc, hi,lo])
      rw [er] at h0
      simp only [zero_div, sub_zero] at h0
      have e : DifferentiableAt ℂ (fun w => f (pr (w + z))) (z - z) := by rwa [sub_self]
      simpa [Function.comp_def] using e.comp (f := fun w => w - z) z ((differentiableAt_id (𝕜 := ℂ)).sub_const z)
    exact h.off z he
  have hc := IsZLattice.isCompact_range_of_periodic periodsE _ hd.continuous
    (fun z w hw => by simp [Function.comp, map_add, show pr w = 0 from
      (Submodule.Quotient.mk_eq_zero periodsE).mpr hw])
  obtain ⟨x,rfl⟩ := (show Surjective pr from Submodule.Quotient.mk_surjective _) x
  obtain ⟨y,rfl⟩ := (show Surjective pr from Submodule.Quotient.mk_surjective _) y
  exact hd.apply_eq_apply_of_bounded hc.isBounded x y

/-- A periodic primitive of c d̄z would have holomorphic part u - c z̄.
Its jumps on the two pairs of edges have the same oriented integral. -/
theorem periodic_stokes (u : ℂ → ℂ) (c : ℂ) (h₁ : Periodic u 1) (h₂ : Periodic u I)
    (h : DifferentiableOn ℂ (fun z => u z - c * conj z) square) : c = 0 := by
  have hs := square_stokes _ h
  have top (t : ℝ) : (t : ℂ) + hi * I = t + lo * I + I := by norm_num [hi,lo]; ring
  have right (t : ℝ) : (hi : ℂ) + t * I = lo + t * I + 1 := by norm_num [hi,lo]; ring
  have eh (t : ℝ) :
      u (t + lo * I) - c * conj (t + lo * I) -
      (u (t + hi * I) - c * conj (t + hi * I)) = -c * I := by
    rw [top,h₂,map_add _ _ I,conj_I]; ring
  have ev (t : ℝ) :
      u (hi + t * I) - c * conj (hi + t * I) -
      (u (lo + t * I) - c * conj (lo + t * I)) = -c := by
    rw [right,h₁,map_add,map_one]; ring
  simp only [eh,ev,intervalIntegral.integral_const, show hi - lo = 1 by norm_num [lo,hi],
    one_smul] at hs
  exact (mul_eq_zero.mp (show c * (-2 * I) = 0 by linear_combination hs)).resolve_right (by simp)

/-! ### The exterior product of three degree-one point bundles

Represent a meromorphic section by its values off the three allowed
divisors. No hypothesis on its values on the divisors is needed. -/

abbrev Pt := WO_A4.Point E
abbrev Layout := WO_A4.Layout E
def good (L : Layout) (v : Pt) : Prop :=
  WO_A4.OnD v ∧ ∀ i ∈ WO_A4.freeD, v i ≠ L.c 0 i

def Sections (L : Layout) (f : Pt → ℂ) : Prop :=
  ∀ v, good L v → ∀ i ∈ WO_A4.freeD,
    ∃ g : E → ℂ, SimplePole g (L.c 0 i) ∧
      ∀ t, t ≠ L.c 0 i → f (update v i t) = g t

theorem h0_E3 {L : Layout} {f : Pt → ℂ} (hf : Sections L f)
    (v : Pt) (hv : good L v) : f v = f 0 := by
  have hn := L.divisor_separation.2
  suffices ∀ s : Finset Col, ∀ w : Pt, good L w → (∀ i, i ∉ s → w i = 0) →
      f w = f 0 from this WO_A4.freeD v hv hv.1
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro w _ hw
    rw [show w = 0 from funext fun i => hw i (by simp)]
  | @insert i s hi ih =>
    intro w hw hws
    by_cases h : i ∈ WO_A4.freeD
    · have hn' := (hn i h).1.symm
      obtain ⟨g,hg,e⟩ := hf w hw i h
      have hg' : good L (update w i 0) := by
        constructor
        · intro j hj
          rw [update_of_ne (show j ≠ i from fun e => hj (e ▸ h))]
          exact hw.1 j hj
        · intro j hj
          by_cases he : j = i
          · subst j; simpa using hn'
          rw [update_of_ne he]; exact hw.2 j hj
      have a := e (w i) (hw.2 i h)
      rw [update_eq_self] at a
      rw [a,periodic_liouville hg _ 0,← e 0 hn']
      apply ih _ hg'
      intro j hj
      by_cases he : j = i
      · simp [he]
      rw [update_of_ne he]; exact hws j (by simp [he,hj])
    · apply ih w hw
      intro j hj
      by_cases he : j = i
      · subst j; exact hw.1 _ h
      exact hws j (by simp [he,hj])

/-- Divisors where a first-row factor can contribute, and the separate
Y-divisors where the product already vanishes on the whole branch. -/
structure DivisorCharts (L : Layout) : Prop where
  factors : ∀ z : Pt, WO_A4.OnD z →
    WO_A4.factors L.c z 0 = {0,2} ∪ L.extra z
  simple : ∀ z : Pt, WO_A4.OnD z → ∀ i, L.extra z = {i} →
    i ∈ WO_A4.freeD ∧ WO_A4.equation ℂ (WO_A4.factors L.c z 0) =
      WO_A4.x₁ ℂ * WO_A4.x₃ ℂ * MvPolynomial.X i
  vanishes : ∀ a, (∃ z, WO_A4.OnD z ∧ z ∈ WO_A4.branch L.d a) →
    (WO_A4.cuts a).card ≤ 1 → ∀ z ∈ WO_A4.branch L.d a, z 0 = 0 ∧ z 2 = 0

lemma divisor_charts (L : Layout) : DivisorCharts L := by
  refine ⟨fun _ hz => L.divisor_factors hz, fun _ hz _ hi => L.simple_factor ℂ hz hi, ?_⟩
  intro a ha hc
  obtain ⟨i,_,rfl⟩ := (L.y_divisors a).mp ⟨ha,hc⟩
  exact fun _ hz => L.y_vanishing hz

structure CurveCharts (L : Layout) (v : Pt) (W : Set Pt) : Prop where
  onP : ∀ t, WO_A4.curve v t ∈ WO_A4.branch L.c WO_A4.pAssign
  away : ∀ t, WO_A4.curve v t ∉ WO_A4.locus L.d ∪ W
  atD : WO_A4.x₁ ℂ * WO_A4.x₃ ℂ ∈ WO_A4.rowIdeal ℂ (WO_A4.rows L.c (WO_A4.curve v 0))
  offD : ∀ t, t ≠ 0 → WO_A4.x₃ ℂ ∈ WO_A4.rowIdeal ℂ (WO_A4.rows L.c (WO_A4.curve v t))

lemma curve_charts {L : Layout} {v : Pt} (hv : L.General v) {W : Set Pt}
    (hW : ∀ t, WO_A4.curve v t ∉ W) : CurveCharts L v W := by
  have hc := (WO_A4.pole_locus_combinatorics hv).2.2
  exact ⟨fun t => (hc t).1, fun t => not_or.mpr ⟨(hc t).2.1,hW t⟩,
    (WO_A4.curve_equations ℂ hv).1,(WO_A4.curve_equations ℂ hv).2⟩

lemma curve_good {L : Layout} {v : Pt} (hv : L.General v) : good L (WO_A4.curve v 0) := by
  constructor
  · intro i hi
    simp [WO_A4.curve,hi]
  · intro i hi
    have he : i ≠ 0 := fun e => (by decide : (0 : Col) ∉ WO_A4.freeD) (e ▸ hi)
    simpa [WO_A4.curve,he,hi] using (hv i hi 0).1

/-- The two local normal charts on the curve in a smooth periodic
trivialization. The numerator of the possible 1/z term is the actual
restriction at the intersection. No exactness of a cohomology class
and no vanishing of this numerator are part of the data. -/
structure CurveMotion (c r : ℂ) where
  u : ℂ → ℂ
  realPeriod : Periodic u 1
  imagPeriod : Periodic u I
  regularPart : DifferentiableOn ℂ (fun z => u z - c * conj z - r / z) square

theorem curve_contradiction (L : Layout) (W : Set Pt)
    (v : Pt) (hv : L.General v) (hW : ∀ t, WO_A4.curve v t ∉ W)
    (f : Pt → ℂ) (hf : Sections L f) (hz : f 0 = 0)
    (motion : CurveCharts L v W → CurveMotion (direction 2 0) (f (WO_A4.curve v 0))) :
    False := by
  have e := (h0_E3 hf _ (curve_good hv)).trans hz
  have m := motion (curve_charts hv hW)
  rw [e] at m
  have hd := m.regularPart
  simp only [zero_div,sub_zero] at hd
  exact (WO_A4.split_direction ℂ).2.2.2
    (periodic_stokes m.u _ m.realPeriod m.imagPeriod hd)

/-! ### Comparison data for an embedded deformation

The polynomial model of WO_A4 and the first jet on R are alternatives.
The latter works with a local analytic algebra, without identifying a
stalk with a polynomial ring. The jet parameter is distinct from the
base parameter. In both cases flatness is required of the lifted ring.
-/

abbrev Poly := WO_A4.Poly ℂ

def agrees (L : Layout) (f : Pt → ℂ) (p : Poly) : Prop :=
  ∃ s : Col → Set ℂ, (∀ i, (s i).Infinite) ∧ ∀ x ∈ Set.pi Set.univ s,
    good L (WO_A4.curve (pr ∘ x) 0) ∧
    MvPolynomial.eval x (WO_A4.restrict ℂ WO_A4.D p) = f (WO_A4.curve (pr ∘ x) 0)

theorem propagate {L : Layout} {f : Pt → ℂ} (hf : Sections L f)
    {p q : Poly} (ha : agrees L f p)
    (h : WO_A4.red ℂ (WO_A4.x₄ ℂ) * WO_A4.red ℂ p =
         WO_A4.red ℂ (WO_A4.x₃ ℂ) * WO_A4.red ℂ q) :
    f 0 = 0 ∧ p ∈ WO_A4.face ℂ WO_A4.D ∧
    ∃ H, p - WO_A4.x₁ ℂ * H ∈ WO_A4.face ℂ WO_A4.P := by
  apply WO_A4.residue_zero h
  obtain ⟨s,hs,e⟩ := ha
  rw [WO_A4.face_eq_ker, RingHom.mem_ker, map_sub, sub_eq_zero]
  apply MvPolynomial.funext_set s hs
  intro x hx
  rw [(e x hx).2,h0_E3 hf _ (e x hx).1]
  simp [WO_A4.restrict]

open DualNumber TrivSqZeroExt in
/-- Local equations and restriction maps at the origin. In the second
presentation ρ is restriction to the tangent vector ∂₄ on R. -/
inductive Origin (L : Layout) (f : Pt → ℂ) : Prop where
  | polynomial {B : Type} [CommRing B] [Algebra (DualNumber ℂ) B]
      [Module.Flat (DualNumber ℂ) B]
      (π : B →+* WO_A4.Fibre ℂ)
      (kernel : RingHom.ker π = Ideal.span {WO_A4.epsB ℂ B})
      (x y z : B) (hx : π x = WO_A4.red ℂ (WO_A4.x₁ ℂ))
      (hy : π y = WO_A4.red ℂ (WO_A4.x₃ ℂ)) (hz : π z = WO_A4.red ℂ (WO_A4.x₄ ℂ))
      (matchD : ∀ F p, x * y = WO_A4.epsB ℂ B * F → π F = WO_A4.red ℂ p → agrees L f p)
  | jet {B : Type} [CommRing B] [Algebra (DualNumber ℂ) B]
      [Module.Flat (DualNumber ℂ) B] (ρ : B →+* DualNumber ℂ)
      (reduction : ρ (WO_A4.epsB ℂ B) = 0)
      (x y z F G : B) (hy : ρ y = 0) (hz : ρ z = ε)
      (hf : x * y = WO_A4.epsB ℂ B * F) (hg : x * z = WO_A4.epsB ℂ B * G)
      (matchD : fst (ρ F) = f 0)

open DualNumber TrivSqZeroExt in
theorem Origin.zero {L : Layout} {f : Pt → ℂ} (o : Origin L f) (hf : Sections L f) :
    f 0 = 0 := by
  cases o with
  | polynomial π ker x y z hx hy hz agree =>
    obtain ⟨F,_,p,q,e,_,ep,_,sy,_⟩ := WO_A4.flat_lift_coefficients π ker hx hy hz
    exact (propagate hf (agree F p e ep) (q := q) sy).1
  | jet ρ red x y z F G hy hz hxy hxz agree =>
    have e := WO_A4.local_syzygy_eq ρ red hxy hxz
    rw [hy,hz,zero_mul] at e
    rw [← agree]
    simpa only [DualNumber.snd_mul, fst_eps, snd_eps, zero_mul, one_mul, zero_add, snd_zero]
      using congrArg snd e

/-- Local-to-global data to be extracted from a scheme/analytic lift.
The comparison of lifted germs with Laurent charts and the choice of
periodic smooth trivialization are explicit here. The conditions concern
one coefficient and the jumps of its local corrections, without any
balance, cohomology vanishing, or obstruction premise. -/
structure FlatCharts (L : Layout) (W : Set Pt) where
  coeff : Pt → ℂ
  origin : (∀ z, WO_A4.OnD z → z ∉ W) → Origin L coeff
  onD : (∀ z, WO_A4.OnD z → z ∉ W) → DivisorCharts L → Sections L coeff
  onCurve : ∀ v, L.General v → CurveCharts L v W →
    CurveMotion (direction 2 0) (coeff (WO_A4.curve v 0))

theorem no_flat_charts {L : Layout} {W : Set Pt}
    (hd : ∀ z, WO_A4.OnD z → z ∉ W) {v : Pt} (hv : L.General v)
    (hw : ∀ t, WO_A4.curve v t ∉ W) : ¬ Nonempty (FlatCharts L W) := by
  rintro ⟨lift⟩
  have hf := lift.onD hd (divisor_charts L)
  exact curve_contradiction L W v hv hw _ hf ((lift.origin hd).zero hf) (lift.onCurve v hv)

/-! ### Unit-weight coordinate branches -/

abbrev Ix := Idx 8 4
abbrev Coord := Plane 8 3
abbrev axes : KBasis 8 := Pi.basisFun K Col
def plane (s : Ix) : Coord := coordPlane axes s
def frame (s : Ix) : Frame 8 4 := axes ∘ cols s

lemma axes_orth : Orthogonal axes := by
  intro i j h
  simp [axes,Pi.basisFun_apply,herm_apply,Pi.single_apply,Ne.symm h]

lemma axis_eq (i : Col) : axes i = axisK i := Pi.basisFun_apply _ _ _

lemma density_axes {n : ℕ} (i : Fin (n+1) → Col) (hi : Injective i) :
    density (axes ∘ i) = 1 := by
  let s : Idx 8 (n+1) := ⟨univ.image i, by
    rw [Set.powersetCard.mem_iff,card_image_of_injective _ hi,card_univ,Fintype.card_fin]⟩
  have sp : frameSpan (axes ∘ i) = (coordPlane axes s).val := by
    rw [coord_span,frameSpan,Set.range_comp]
    simp [s]
  have hg : gram (axes ∘ i) = 1 := by
    ext j k
    simp [gram,axes,herm_apply,Pi.basisFun_apply,Pi.single_apply,Matrix.one_apply,
      hi.eq_iff,eq_comm]
  rw [density_of_span _ sp,mass_coordinate,hg,Matrix.det_one,Rat.cast_one,div_one]

lemma coord_density (s : Ix) : density (frame s) = 1 :=
  density_axes _ (cols s).injective

lemma coord_class :
    ∑ s : Ix, fundamental (plane s) = (LinearMap.id : WO_A2.Class 8 3) := by
  simp only [plane, fundamental, mass_coordinate, Rat.cast_one, one_smul]
  exact projector_resolution axes_orth 3

lemma frame_normal (s : Ix) (A : Tangent 8) (k : Row) (j : Col) :
    normalLift (frame s) A k j = A j (cols s k) := by
  simp [normalLift,frame,axes,Pi.basisFun_apply,Pi.single_apply]

lemma axis_inside (s : Ix) (j : Col) (hj : j ∈ s.val) : axisK j ∈ (plane s).val := by
  rw [plane,coord_span,← axis_eq]
  exact Submodule.subset_span ⟨j,hj,rfl⟩

def kappa := tubeIntegral cubic
lemma kappa_ne : kappa ≠ 0 := (transverse_residue cubic 1 one_pos).2

def scalar (A : Tangent 8) (i j : Col) : ℂ := -A j i / kappa

theorem coordinate_balance (s : Ix) (A : Tangent 8) :
    (∑ k : Row, ∑ j ∈ s.valᶜ, scalar A (cols s k) j •
      (kappa • flagTensor (axisK j) (frame s k) (k.removeNth (frame s)))) =
      -jNormal (plane s) A := by
  rw [jNormal_in_frame (plane s) (frame s) rfl,replace,coord_density,one_smul,
    ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  change _ = -(∑ j : Col, normalLift (frame s) A k j •
    flagTensor (axisK j) (frame s k) (k.removeNth (frame s)))
  rw [← Finset.sum_neg_distrib]
  refine (sum_congr rfl (g := fun j => -(normalLift (frame s) A k j •
    flagTensor (axisK j) (frame s k) (k.removeNth (frame s)))) ?_).trans
    (sum_subset (subset_univ _) ?_)
  · intro j _
    rw [scalar,smul_smul,div_mul_cancel₀ _ kappa_ne,neg_smul,frame_normal]
  · intro j _ hj
    have hm (l : Row) : frame s l ∈ (plane s).val := Submodule.subset_span ⟨l,rfl⟩
    have hz : embed (axisK j) ∈ complexSpan (plane s).val :=
      Submodule.subset_span ⟨_,axis_inside s j (by simpa using hj),rfl⟩
    rw [← slot_embed,slot_tangent (x := k.removeNth (frame s)) (hm k) (fun i => hm (k.succAbove i)) hz,smul_zero,neg_zero]

/-- Conversely the chosen pole in an adapted coordinate frame realizes
precisely the invariant boundary used in the balance. -/
theorem coordinate_pole {P Q : Coord} (F : Adapted P Q)
    (h : density F.x = 1) (h' : density F.frame = 1) :
    ∃ A, normalLift F.frame A = Pi.single 0 (kappa • embed F.q) ∧
      jNormal P A = kappa • flagTensor F.q F.p F.x ∧
      jDelta F.flip cubic = -(jNormal P A) := by
  obtain ⟨A,ha,hb⟩ := jDelta_normal F cubic
  refine ⟨A,by simpa [delta,h,h',kappa] using ha,?_,?_⟩
  · rw [hb,jDelta_eq,h,mul_one]; rfl
  · rw [hb,jDelta_eq,jDelta_eq]
    simp only [Adapted.flip,flagTensor_swap F.p F.q,smul_neg,neg_neg]

/-! ### Transport the actual four-orbit average into WO_G1

The two tensor factors use the same exterior basis. The second factor is
conjugated. In particular the mixed terms at the pure ends are retained. -/

open Proofs.Shared.SH_G2 (HolIdx MonSL wedgeIdx graphEntry graphPullback concatIdx
  alphaIdx betaIdx thetaClass weilRe hermitianPairing)

open Proofs.CMDegrees.CM_G1a (GI)
open exteriorPower

abbrev wb := axes.exteriorPower 4
abbrev homBasis := wb.tensorProduct wb
abbrev H := Homology 8 4

def tensor (P : Coord) : H := (mass P : K) • projector P
def changeOfType (A : Tangent 8) : H →ₗ[K] B 8 3 :=
  ∑ i, ∑ j, A i j • elementary 3 i j

lemma tensor_normal (P : Coord) (A : Tangent 8) :
    changeOfType A (tensor P) = jNormal P A := by
  rw [jNormal_in_frame P _ (chosen_facts P).1,replace_intrinsic P _ (chosen_facts P).1]
  simp only [changeOfType,LinearMap.sum_apply,LinearMap.smul_apply,tensor,map_smul]
  simp only [Rat.cast_smul_eq_qsmul K,Rat.cast_smul_eq_qsmul ℂ,Finset.smul_sum,
    smul_comm (mass P)]

lemma homogeneous (P : Coord) (X : Frame 8 4) (sp : frameSpan X = P.val)
    (h : (mass P : ℂ) = (gram X).det) : tensor P = dvol X := by
  have e : (mass P : K) = tr 8 4 (dvol X) := by
    apply ι₁.injective
    rw [map_ratCast, trace_gram, h]
  exact (congrArg (· • projector P) e).trans (dvol_projector P X sp).symm

lemma tensor_plane (s : Ix) : tensor (plane s) = homBasis (s,s) := by
  have hg : gram (frame s) = 1 := by
    ext i j
    simp [frame,axes,gram,herm_apply,Pi.basisFun_apply,Pi.single_apply,
      Matrix.one_apply,(cols s).injective.eq_iff,eq_comm]
  have hc : cf (frame s) = frame s := by
    funext i j
    simp [cf,cv,frame,axes,Pi.basisFun_apply,Pi.single_apply]
  rw [homogeneous (plane s) (frame s) rfl (by rw [plane,mass_coordinate,hg,Matrix.det_one,
      Rat.cast_one]),dvol,hc,Module.Basis.tensorProduct_apply,coord_wedge]
  rfl

def diagonalH : H := ∑ s : Ix, homBasis (s,s)

lemma variation_theta (A : Tangent 8) (hs : A.IsSymm) : changeOfType A diagonalH = 0 := by
  obtain ⟨x,_,hx⟩ := block_obstruction axes_orth (a := 3) (by decide) (polarized 8 A)
  have h := LinearMap.congr_fun (total_boundary 8 3) x
  rw [LinearMap.comp_apply,hx,map_sum,LinearMap.zero_apply] at h
  have he (P : Coord) :
      total 8 3 (obstruction P (polarized 8 A)) = jNormal P A := by
    obtain ⟨z,hz,_⟩ := obstruction_at P (polarized 8 A)
    have ht : atVertex P (obstruction P (polarized 8 A)) = jNormal P A :=
      (obstruction_polarized_expansion P A hs).2
    rw [hz,total_atPlane,← ht,hz]
    change z.val = (atPlane P z P).val
    rw [atPlane,DirectSum.lof_eq_of,DirectSum.of_eq_same]
  simp only [weight,mass_coordinate,inv_one,Rat.cast_one,one_smul,he] at h
  simp only [diagonalH,map_sum,← tensor_plane,tensor_normal]
  exact h

lemma mixed_zero (s t : Ix) (A : Tangent 8)
    (hs : ∀ i j, j ∈ t.val → i ∉ s.val → A i j = 0) :
    changeOfType A (homBasis (s,t)) = 0 := by
  rw [Module.Basis.tensorProduct_apply,coord_wedge,coord_wedge]
  simp only [changeOfType,LinearMap.sum_apply,LinearMap.smul_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  change A i j • ((1 : ℂ) ⊗ₜ[K] (TensorProduct.map (addColumn 3 (axisK i))
    (contract 3 (axisK j)) (ιMulti K 4 (frame s) ⊗ₜ[K] ιMulti K 4 (frame t)))) = 0
  rw [TensorProduct.map_tmul]
  by_cases h : i ∈ s.val
  · obtain ⟨k,hk⟩ := (show i ∈ Set.range (cols s) by rw [range_cols]; exact h)
    have he : addColumn 3 (axisK i) (ιMulti K 4 (frame s)) = 0 := by
      rw [addColumn,alternatingMapLinearEquiv_apply_ιMulti]
      change ιMulti K 5 (Fin.cons (axisK i) (frame s)) = 0
      exact AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := k.succ)
        (by simp [frame,hk,axisK]) (Fin.succ_ne_zero k |>.symm)
    rw [he,TensorProduct.zero_tmul,TensorProduct.tmul_zero,smul_zero]
  by_cases hj : j ∈ t.val
  · rw [hs i j hj h,zero_smul]
  have he : contract 3 (axisK j) (ιMulti K 4 (frame t)) = 0 := by
    rw [contract,alternatingMapLinearEquiv_apply_ιMulti,
      AlternatingMap.alternatizeUncurryFin_apply]
    refine sum_eq_zero fun k _ => ?_
    have hn : cols t k ≠ j := fun e => hj (e ▸ t.val.orderEmbOfFin_mem t.prop k)
    simp [frame,axes,dot_apply,axisK,Pi.basisFun_apply,Pi.single_apply,hn]
  rw [he,TensorProduct.tmul_zero,TensorProduct.tmul_zero,smul_zero]

def shearH : H := diagonalH + (homBasis (alphaIdx 4,betaIdx 4) +
  homBasis (betaIdx 4,alphaIdx 4))

theorem shear_variation (A : split) : changeOfType A.val shearH = 0 := by
  have l : (alphaIdx 4).val = first := by decide
  have r : (betaIdx 4).val = firstᶜ := by decide
  rw [shearH,map_add,map_add,variation_theta _ A.property.1,
    mixed_zero _ _ _ (by
      intro i j hj hi
      rw [l] at hi
      rw [r,mem_compl] at hj
      exact A.property.2 _ _ (iff_of_false hi hj)),
    mixed_zero _ _ _ (by
      intro i j hj hi
      rw [l] at hj
      rw [r,mem_compl,not_not] at hi
      exact A.property.2 _ _ (iff_of_true hi hj)),add_zero,add_zero]

lemma gaussian_integral (z : ℂ) (hz : z ∈ GI) : ∃ a : K, a ∈ elliptic.L ∧ ι₁ a = z := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hz
  have hi (i) : gaussianBasis i ∈ elliptic.L := Submodule.subset_span ⟨i,rfl⟩
  refine ⟨_,elliptic.L.add_mem (elliptic.L.smul_mem u (hi 0)) (elliptic.L.smul_mem v (hi 1)),?_⟩
  rw [map_add,map_zsmul,map_zsmul,gaussianBasis_apply,gaussianBasis_apply]
  exact Complex.ext (by simp [hu]) (by simp [hv])

abbrev Orbit := Row × (MonSL 4 × MonSL 4)
def mat (o : Orbit) := WO_A3.act o.2.1 o.2.2 (WO_A3.T o.1)
lemma integral_entry (o : Orbit) (i j : Row) :
    ∃ a : K, a ∈ elliptic.L ∧ ι₁ a = mat o i j :=
  gaussian_integral _ ((WO_A3.support_integral_det
    (show WO_A3.InCycle (mat o) from ⟨o.1,o.2.1,o.2.2,rfl⟩)).1 i j)

def integralMat (o : Orbit) : Matrix Row Row K := Matrix.of fun i j => (integral_entry o i j).choose
def graph (o : Orbit) : Coord := graphPlane (integralMat o)
lemma integral_map (o : Orbit) : ι₁.mapMatrix (integralMat o) = mat o :=
  Matrix.ext fun i j => (integral_entry o i j).choose_spec.2

lemma tensor_graph (o : Orbit) : tensor (graph o) = dvol (graphFrame (integralMat o)) := by
  apply homogeneous _ _ rfl
  rw [gram_graph]
  exact mass_graph _ fun i j => (integral_entry o i j).choose_spec.1

lemma decompose (s : Ix) :
    ∃ (U V : Finset Row) (h : U.card + V.card = 4), s = wedgeIdx U V h := by
  let e := Specs.SplitUnitaryDomain.idxEquiv 4
  let t := s.val.map e.symm.toEmbedding
  refine ⟨t.toLeft,t.toRight,?_,?_⟩
  · rw [card_toLeft_add_card_toRight]
    simp only [t,card_map]
    exact s.prop
  · apply Subtype.ext
    simp only [wedgeIdx,toLeft_disjSum_toRight]
    ext i
    simp [t,e]

/-- The order on selected rows really is increasing. This fixes both
Plücker signs, including the relative sign of the two pure rows. -/
lemma selected_rows (U V : Finset Row) (h : U.card + V.card = 4)
    (hv : V.card = Uᶜ.card) :
    (fun i => Sum.elim (fun j => Fin.castAdd 4 (U.orderEmbOfFin rfl j))
      (fun j => Fin.natAdd 4 (V.orderEmbOfFin hv j)) ((concatIdx U).symm i)) =
        ⇑(cols (wedgeIdx U V h)) := by
  apply orderEmbOfFin_unique
  · intro i
    obtain ⟨x,rfl⟩ := (concatIdx U).surjective i
    rw [Equiv.symm_apply_apply]
    cases x with
    | inl j =>
      exact mem_map.mpr ⟨Sum.inl _,mem_disjSum.mpr (.inl ⟨_, U.orderEmbOfFin_mem rfl j,rfl⟩),rfl⟩
    | inr j =>
      exact mem_map.mpr ⟨Sum.inr _,mem_disjSum.mpr (.inr ⟨_, V.orderEmbOfFin_mem hv j,rfl⟩),rfl⟩
  · intro i j
    obtain ⟨x,rfl⟩ := (concatIdx U).surjective i
    obtain ⟨y,rfl⟩ := (concatIdx U).surjective j
    simp only [Equiv.symm_apply_apply]
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        change a.val < b.val → (U.orderEmbOfFin rfl a).val < (U.orderEmbOfFin rfl b).val
        exact fun he => (U.orderEmbOfFin rfl).strictMono he
      | inr b =>
        intro _
        change (U.orderEmbOfFin rfl a).val < 4 + (V.orderEmbOfFin hv b).val
        omega
    | inr a =>
      cases y with
      | inl b =>
        change U.card + a.val < b.val → _
        omega
      | inr b =>
        change U.card + a.val < U.card + b.val →
          4 + (V.orderEmbOfFin hv a).val < 4 + (V.orderEmbOfFin hv b).val
        exact fun he => Nat.add_lt_add_left ((V.orderEmbOfFin hv).strictMono
          (Nat.lt_of_add_lt_add_left he)) _

lemma graph_minor (o : Orbit) (U V : Finset Row) (h : U.card + V.card = 4) :
    ι₁ (wb.repr (ιMulti K 4 (graphFrame (integralMat o))) (wedgeIdx U V h)) =
      graphEntry (mat o) U V := by
  have hv : V.card = Uᶜ.card := by
    have he : U.card + Uᶜ.card = 4 := by simp
    omega
  rw [wb,basis_repr_apply,ιMultiDual_apply_ιMulti,RingHom.map_det,
    ← Proofs.Shared.SH_G2.graph_exterior_vector_minors _ _ _ h,← Matrix.det_transpose]
  congr 1
  ext i j
  obtain ⟨r,rfl⟩ := (concatIdx U).surjective i
  have he := congrFun (selected_rows U V h hv) (concatIdx U r)
  rw [Equiv.symm_apply_apply] at he
  rw [Matrix.transpose_apply,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,
    Set.powersetCard.ofFinEmbEquiv_symm_apply]
  change ι₁ (graphFrame (integralMat o) j (cols (wedgeIdx U V h) (concatIdx U r))) = _
  rw [← he]
  cases r with
  | inl l => simp [graphFrame,graphPullback,axisK,Pi.single_apply,Matrix.one_apply]
  | inr l =>
    simp only [Sum.elim_inr,graphFrame,Fin.append_right,Matrix.col_apply]
    rw [show ∀ i j, ι₁ (integralMat o i j) = mat o i j from
      fun i j => (integral_entry o i j).choose_spec.2]
    simp [graphPullback]

lemma conjugate_minor (X : Frame 8 4) (s : Ix) :
    ι₁ (wb.repr (ιMulti K 4 (cf X)) s) = conj (ι₁ (wb.repr (ιMulti K 4 X) s)) := by
  rw [wb,basis_repr_apply,ιMultiDual_apply_ιMulti,basis_repr_apply,ιMultiDual_apply_ιMulti,
    RingHom.map_det,RingHom.map_det,RingHom.map_det]
  congr 1

def coeff (o : Orbit) : ℚ :=
  (WO_A3.weights o.1 : ℚ) / Fintype.card (MonSL 4 × MonSL 4) / 128

def support : Finset Coord := univ.image graph
def mult (P : Coord) : ℚ := ∑ o : Orbit with graph o = P, coeff o

theorem mult_pos (P : Coord) (hp : P ∈ support) : 0 < mult P := by
  obtain ⟨o,_,rfl⟩ := mem_image.mp hp
  apply sum_pos
  · intro i _
    have hp := WO_A3.positive_weights i.1
    have hc := Fintype.card_pos (α := MonSL 4 × MonSL 4)
    unfold coeff
    positivity
  · exact ⟨o,by simp⟩

lemma zstar_sum (f : WO_A3.Mat → ℂ) :
    ∑ o : Orbit, (coeff o : ℂ) * f (mat o) = WO_A3.Zstar f := by
  rw [Fintype.sum_prod_type,WO_A3.Zstar,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [mat,coeff,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat,Finset.mul_sum,Finset.sum_div]
  refine sum_congr rfl fun p _ => ?_
  ring

lemma entry_tensor (o : Orbit) (U V W X : Finset Row)
    (h : U.card + V.card = 4) (k : W.card + X.card = 4) :
    ι₁ (homBasis.repr (tensor (graph o)) (wedgeIdx U V h,wedgeIdx W X k)) =
      graphEntry (mat o) U V * conj (graphEntry (mat o) W X) := by
  rw [tensor_graph,dvol,Module.Basis.tensorProduct_repr_tmul_apply,smul_eq_mul,map_mul,
    conjugate_minor,graph_minor,graph_minor,mul_comm]

def readH (v : H) : Proofs.Shared.SH_G2.HermMat 4 :=
  Matrix.of fun s t => ι₁ (homBasis.repr v (s,t))

lemma diag_entry (s t : Ix) :
    homBasis.repr diagonalH (s,t) = if s = t then 1 else 0 := by
  simp only [diagonalH,map_sum,Finsupp.finsetSum_apply,Module.Basis.repr_self,
    Finsupp.single_apply,Prod.mk.injEq]
  by_cases e : s = t
  · subst t; simp
  · have he (i : Ix) : ¬(i = s ∧ i = t) := fun h => e (h.1.symm.trans h.2)
    simp [he,e]

lemma shear_entry (s t : Ix) : readH shearH s t = WO_A3.Zmatrix s t := by
  rw [WO_A3.Zstar_matrix,Matrix.add_apply,Matrix.one_apply,Proofs.Shared.SH_G2.pureBlock_apply]
  simp only [readH,Matrix.of_apply,shearH,map_add,Finsupp.add_apply,diag_entry,
    Module.Basis.repr_self,Finsupp.single_apply,Prod.mk.injEq,apply_ite (ι₁),map_one,map_zero]
  simp [eq_comm]

theorem shear_tensor : ∑ P ∈ support, (mult P : K) • tensor P = shearH := by
  have e : ∑ P ∈ support, (mult P : K) • tensor P =
      ∑ o : Orbit, (coeff o : K) • tensor (graph o) := by
    apply sum_image'
    intro o _
    rw [mult,Rat.cast_sum,Finset.sum_smul]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2]
  rw [e]
  apply homBasis.ext_elem
  rintro ⟨s,t⟩
  apply ι₁.injective
  change _ = readH shearH s t
  rw [shear_entry]
  obtain ⟨U,V,h,rfl⟩ := decompose s
  obtain ⟨W,X,k,rfl⟩ := decompose t
  rw [WO_A3.Zmatrix_apply]
  simp only [map_sum,Finsupp.finsetSum_apply,map_smul,Finsupp.smul_apply,smul_eq_mul,
    map_mul,map_ratCast,entry_tensor]
  exact zstar_sum (fun S => graphEntry S U V * conj (graphEntry S W X))

theorem shear_hodge : Hodge support mult ((polarized 8).comp split.subtype) := by
  apply (hodge_iff_normal_equation support mult split (fun A => A.property.1)).mpr
  intro A
  have e := shear_variation A
  rw [← shear_tensor,map_sum] at e
  refine Eq.trans (sum_congr rfl ?_) e
  intro P _
  rw [map_smul,tensor_normal,Rat.cast_smul_eq_qsmul,Rat.cast_smul_eq_qsmul]

abbrev WeilBalance := GeometricBalance support mult split

theorem exists_W : Nonempty WeilBalance :=
  theorem_4_1_geometric_balance_8_4 _ _ mult_pos _ (fun A => A.property.1) shear_hodge

/-! ### Geometry of the two arrays -/

abbrev Label := Row ↪ Col
def used (a : Label) : Finset Col := univ.image a
def free (a : Label) : Ix := ⟨(used a)ᶜ, by
  rw [Set.powersetCard.mem_iff,card_compl,used,card_image_of_injective _ a.injective,
    card_univ,Fintype.card_fin,Fintype.card_fin]⟩

lemma mem_used (a : Label) (i : Col) : i ∈ used a ↔ ∃ r, a r = i := by simp [used]
lemma occupied (a : Label) (r : Row) : a r ∈ used a := (mem_used ..).mpr ⟨_,rfl⟩
lemma free_iff (a : Label) (i : Col) : i ∈ (free a).val ↔ i ∉ used a := mem_compl

def move (a : Label) (r : Row) (i : Col) (hi : i ∉ used a) : Label :=
  ⟨update a r i,by
    intro j k
    have hn (l) : a l ≠ i := fun e => hi ((mem_used ..).mpr ⟨l,e⟩)
    by_cases h : j = r <;> by_cases g : k = r <;>
      simp [h,g,update_of_ne,hn,Ne.symm (hn _),a.injective.eq_iff]⟩

def Step (a b : Label) : Prop := ∃ (r : Row) (i : Col) (hi : i ∉ used a), b = move a r i hi

lemma move_at (a : Label) (r : Row) (i : Col) (hi : i ∉ used a) :
    move a r i hi r = i := update_self ..

lemma move_other (a : Label) (r : Row) (i : Col) (hi : i ∉ used a)
    (k : Row) (h : k ≠ r) : move a r i hi k = a k := update_of_ne h ..

lemma move_back (a : Label) (r : Row) (i : Col) (hi : i ∉ used a) :
    ∃ h : a r ∉ used (move a r i hi), move (move a r i hi) r (a r) h = a := by
  have hn : a r ∉ used (move a r i hi) := by
    rw [mem_used]
    rintro ⟨k,hk⟩
    by_cases h : k = r
    · subst k; rw [move_at] at hk; exact hi (hk.symm ▸ occupied a r)
    rw [move_other _ _ _ _ _ h] at hk
    exact h (a.injective hk)
  refine ⟨hn, Embedding.ext fun j => ?_⟩
  by_cases he : j = r
  · subst j; exact move_at ..
  rw [move_other _ _ _ _ _ he,move_other _ _ _ _ _ he]

lemma place_row (a b : Label) (r : Row) :
    ∃ c, Relation.ReflTransGen Step a c ∧ c r = b r ∧
      ∀ k, a k = b k → c k = b k := by
  by_cases he : a r = b r
  · exact ⟨a,.refl,he,fun _ h => h⟩
  suffices ∃ d, Relation.ReflTransGen Step a d ∧ b r ∉ used d ∧
      ∀ k, a k = b k → d k = b k by
    obtain ⟨d,h,hb,hk⟩ := this
    refine ⟨move d r (b r) hb,h.tail ⟨r,b r,hb,rfl⟩,move_at ..,fun k e => ?_⟩
    rw [move_other _ _ _ _ _ (show k ≠ r by rintro rfl; contradiction)]
    exact hk k e
  by_cases h : b r ∈ used a
  · obtain ⟨k,hk⟩ := (mem_used ..).mp h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (free a).val.card by rw [(free a).prop]; decide)
    have hn := (free_iff ..).mp hi
    refine ⟨move a k i hn,.single ⟨k,i,hn,rfl⟩,hk ▸ (move_back a k i hn).choose,?_⟩
    intro l hl
    have hne : l ≠ k := by
      rintro rfl
      have e := b.injective (hl.symm.trans hk)
      exact he (e ▸ hl)
    rw [move_other _ _ _ _ _ hne,hl]
  exact ⟨a,.refl,h,fun _ e => e⟩

theorem connected_labels (a b : Label) : Relation.ReflTransGen Step a b := by
  have aux (s : Finset Row) :
      ∃ c, Relation.ReflTransGen Step a c ∧ ∀ r ∈ s, c r = b r := by
    induction s using Finset.induction_on with
    | empty => exact ⟨a,.refl,by simp⟩
    | @insert r s _ ih =>
      obtain ⟨c,h,e⟩ := ih
      obtain ⟨d,g,k,t⟩ := place_row c b r
      exact ⟨d,h.trans g,fun i hi => (mem_insert.mp hi).elim
        (fun eq => eq.symm ▸ k) (fun hi => t i (e i hi))⟩
  obtain ⟨c,h,e⟩ := aux univ
  rwa [← (show c = b from Embedding.ext fun i => e i (mem_univ _))]

def pointOn (T : WO_A4.Table E) (a : Label) : Pt :=
  fun i => if h : ∃ r, a r = i then T h.choose i else 0

lemma pointOn_spec (T : WO_A4.Table E) (a : Label) :
    pointOn T a ∈ WO_A4.branch T a := by
  intro r
  have h : ∃ k, a k = a r := ⟨r,rfl⟩
  rw [pointOn,dite_eq_left h,a.injective h.choose_spec]

lemma meet_move (T : WO_A4.Table E) (a : Label) (r : Row) (i : Col) (hi : i ∉ used a) :
    (used a ∪ used (move a r i hi)).card = 5 ∧
    (WO_A4.branch T a ∩ WO_A4.branch T (move a r i hi)).Nonempty := by
  have h : used a ∪ used (move a r i hi) = insert i (used a) := by
    ext j
    rw [mem_union,mem_insert,mem_used (move ..)]
    constructor
    · rintro (h | ⟨k,rfl⟩)
      · exact .inr h
      by_cases e : k = r
      · subst k; exact .inl (move_at ..)
      rw [move_other _ _ _ _ _ e]; exact .inr (occupied a _)
    · rintro (rfl | h)
      · exact .inr ⟨r,move_at ..⟩
      exact .inl h
  rw [h,card_insert_of_notMem hi,used,card_image_of_injective _ a.injective,
    card_univ,Fintype.card_fin]
  have e (k) : update (pointOn T a) i (T r i) (a k) = T k (a k) := by
    rw [update_of_ne (show a k ≠ i from fun h => hi (h ▸ occupied a k))]
    exact pointOn_spec T a k
  refine ⟨rfl,_,e,?_⟩
  intro k
  by_cases he : k = r
  · subst k; rw [move_at,update_self]
  rw [move_other _ _ _ _ _ he]; exact e k

lemma label_count (s : Ix) : (univ.filter (fun a : Label => free a = s)).card = 24 := by
  let F := ↥(s.valᶜ : Finset Col)
  have hc : Fintype.card F = 4 := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,show s.val.card = 4 from s.prop]
  let e : Row ≃ F := (Fintype.equivFinOfCardEq hc).symm
  let g : (Row ≃ F) → Label := fun p => p.toEmbedding.trans (Embedding.subtype _)
  have hg (p : Row ≃ F) : free (g p) = s := by
    apply Subtype.ext
    change (used (g p))ᶜ = s.val
    suffices used (g p) = s.valᶜ by rw [this,compl_compl]
    ext i
    rw [mem_used]
    constructor
    · rintro ⟨r,rfl⟩
      exact (p r).property
    · intro hi
      obtain ⟨r,hr⟩ := p.surjective ⟨i,hi⟩
      exact ⟨r,congrArg Subtype.val hr⟩
  have he : univ.filter (fun a : Label => free a = s) = univ.image g := by
    ext a
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro ha
      have hm (r : Row) : a r ∈ s.valᶜ := by
        rw [← ha,mem_compl,free_iff,not_not]; exact occupied a r
      let p : Row → F := fun r => ⟨_,hm r⟩
      have hb : Bijective p := (Fintype.bijective_iff_injective_and_card p).mpr
        ⟨fun _ _ h => a.injective (congrArg Subtype.val h),by rw [hc,Fintype.card_fin]⟩
      exact ⟨Equiv.ofBijective p hb,Embedding.ext fun _ => rfl⟩
    · rintro ⟨p,rfl⟩; exact hg p
  have inj : Injective g := fun p q h =>
    Equiv.ext fun r => Subtype.ext (congrArg (fun a : Label => a r) h)
  rw [he,card_image_of_injective _ inj,card_univ,Fintype.card_equiv e]
  rfl

lemma array_sum {N : Type} [AddCommMonoid N] (f : Ix → N) :
    ∑ a : Label, f (free a) = 24 • ∑ i : Ix, f i := by
  rw [← sum_fiberwise univ free,Finset.smul_sum]
  refine sum_congr rfl fun s _ => ?_
  calc
    _ = ∑ _a ∈ univ.filter (fun a => free a = s), f s :=
      sum_congr rfl fun a ha => congrArg f (mem_filter.mp ha).2
    _ = _ := by rw [sum_const,label_count]

def arrayClass := ∑ a : Label, fundamental (plane (free a))
lemma array_class : arrayClass = thetaPower 8 3 := by
  rw [arrayClass,array_sum (fun s => fundamental (plane s)),coord_class,
    thetaPower,← Nat.cast_smul_eq_nsmul K]
  rfl

lemma own_distinct {T : WO_A4.Table E} (hT : WO_A4.DistinctColumns T) (a b : Label)
    (h : WO_A4.branch T a = WO_A4.branch T b) : a = b := by
  apply Embedding.ext
  intro r
  by_cases he : b r ∈ used a
  · obtain ⟨k,hk⟩ := (mem_used ..).mp he
    have ha := pointOn_spec T a
    have hb : pointOn T a ∈ WO_A4.branch T b := h ▸ ha
    have eq := ha k
    rw [hk,hb r] at eq
    exact (congrArg a (hT (b r) eq)).trans hk
  obtain ⟨v,hv⟩ := exists_ne (T r (b r))
  have hm : update (pointOn T a) (b r) v ∈ WO_A4.branch T a := by
    intro k
    rw [update_of_ne (show a k ≠ b r from fun e => he (e ▸ occupied a k))]
    exact pointOn_spec T a k
  rw [h] at hm
  exact (hv (by simpa using hm r)).elim

abbrev Node := Bool × Label
def table (L : Layout) (g : Bool) := if g then L.d else L.c
def componentSet (L : Layout) (n : Node) := WO_A4.branch (table L n.1) n.2
def Incident (L : Layout) (a b : Node) : Prop :=
  (used a.2 ∪ used b.2).card = 5 ∧ (componentSet L a ∩ componentSet L b).Nonempty

lemma node_injective (L : Layout) : Injective (componentSet L) := by
  rintro ⟨g,a⟩ ⟨h,b⟩ he
  cases g <;> cases h
  · exact Prod.ext rfl (own_distinct L.c_distinct _ _ he)
  · exact (L.branches_ne _ _ b.injective he).elim
  · exact (L.branches_ne _ _ a.injective he.symm).elim
  · exact Prod.ext rfl (own_distinct L.d_distinct _ _ he)

theorem connected_union (L : Layout) (a b : Node) : Relation.ReflTransGen (Incident L) a b := by
  have same (g : Bool) (i j : Label) : Relation.ReflTransGen (Incident L) (g,i) (g,j) := by
    induction connected_labels i j with
    | refl => exact .refl
    | @tail l k _ edge ih =>
      obtain ⟨r,i,h,rfl⟩ := edge
      exact ih.tail (meet_move (table L g) l r i h)
  obtain ⟨ha,hb,_,hc,hd⟩ := WO_A4.connecting_pair L
  let i : Label := ⟨_,ha⟩
  let j : Label := ⟨_,hb⟩
  have edge : Incident L (false,i) (true,j) := ⟨hc,hd⟩
  have rev : Incident L (true,j) (false,i) := by
    unfold Incident
    rw [union_comm,Set.inter_comm]; exact edge
  obtain ⟨g,a⟩ := a
  obtain ⟨k,b⟩ := b
  cases g <;> cases k
  · exact same _ _ _
  · exact ((same _ _ _).tail edge).trans (same _ _ _)
  · exact ((same _ _ _).tail rev).trans (same _ _ _)
  · exact same _ _ _

/-! ### A single general translation

Choose the general curve before translating. For every branch of W
exclude all translations meeting D, this curve, or a marked point on
any of the coordinate components. In the cover these exclusions are
countably many proper closed affine subspaces of dimensions at most 7.
This avoids needing a degree bound on a finite fibre over P. -/

def display (x : Cover 8) : Pt := fun i => pr (x (relabel i))

abbrev Copy (G : WeilBalance) := Branch G.union.base.count G.union.R
def tangent (G : WeilBalance) (b : Copy G) := complexSpan b.1.val.val
def basePoint (G : WeilBalance) (b : Copy G) : Cover 8 := embed (G.union.x b.1 b.2)

def translated (G : WeilBalance) (t : Cover 8) : Set Pt :=
  {p | ∃ (b : Copy G) (x : Cover 8), x ∈ tangent G b ∧
    p = display (t + basePoint G b + x)}

/-- Equality in E⁸, after the permutation, detects exactly the lattice
used for the copies in WO_G1. -/
lemma lift_period {z : ℂ} (hz : z ∈ periodsE) :
    ∃ a : K, a ∈ elliptic.L ∧ ι₁ a = z := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    refine ⟨gaussianBasis i,Submodule.subset_span ⟨i,rfl⟩,?_⟩
    rw [gaussianBasis_apply]
    fin_cases i <;> simp
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero ι₁⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    exact ⟨a+b,elliptic.L.add_mem ha hb,map_add ι₁ _ _⟩
  | smul n _ _ hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    exact ⟨n • a,elliptic.L.smul_mem _ ha,map_zsmul ι₁ _ _⟩

lemma display_eq {x y : Cover 8} (h : display x = display y) :
    ∃ l ∈ (periods 8).L, x - y = embed l := by
  have hz (i : Col) : x i - y i ∈ periodsE := by
    apply (Submodule.Quotient.eq periodsE).mp
    change pr (x i) = pr (y i)
    simpa only [display,perm_reconcile_wo_a4.2.2.1] using congrFun h (relabel i)
  choose l hl he using fun i => lift_period (hz i)
  exact ⟨l, period_of_entries hl, funext fun i => (he i).symm⟩

def copySet (G : WeilBalance) (t : Cover 8) (b : Copy G) : Set Pt :=
  {p | ∃ x ∈ tangent G b, p = display (t + basePoint G b + x)}

lemma translated_copies (G : WeilBalance) (t : Cover 8) :
    translated G t = ⋃ b, copySet G t b := by
  ext p
  simp [translated,copySet]

/-- A line in one copy contained in a second copy has direction in the
second tangent space. Two different parameters must use the same deck
translation, since the deck group is countable. -/
lemma tangent_inclusion (G : WeilBalance) (t : Cover 8) (b c : Copy G)
    (h : copySet G t b ⊆ copySet G t c) : tangent G b ≤ tangent G c := by
  intro x hx
  have hline (r : ℝ) : ∃ l : Col → ↥periodsE, ∃ y ∈ tangent G c,
      basePoint G b + (r : ℂ) • x - (basePoint G c + y) = fun i => (l i).val := by
    obtain ⟨y,hy,e⟩ := h (show display (t + basePoint G b + (r : ℂ) • x) ∈ copySet G t b
      from ⟨_,(tangent G b).smul_mem _ hx,rfl⟩)
    let w := basePoint G b + (r : ℂ) • x - (basePoint G c + y)
    have hw (i : Col) : w i ∈ periodsE := by
      apply (Submodule.Quotient.mk_eq_zero periodsE).mp
      change pr (w i) = 0
      have eq := congrFun e (relabel i)
      simp only [display,perm_reconcile_wo_a4.2.2.1,Pi.add_apply,map_add] at eq
      simp only [w,Pi.sub_apply,Pi.add_apply,map_sub,map_add]
      rw [add_assoc,add_assoc] at eq
      exact sub_eq_zero.mpr (add_left_cancel eq)
    exact ⟨fun i => ⟨w i,hw i⟩,y,hy,rfl⟩
  choose l y hy e using hline
  have : Countable periodsE := inferInstance
  have hn : ¬ Injective l := fun h => not_countable (α := ℝ) h.countable
  unfold Injective at hn
  push Not at hn
  obtain ⟨r,s,he,hne⟩ := hn
  have eq := e r
  rw [he,← e s] at eq
  have hm : ((r : ℂ) - s) • x ∈ tangent G c := by
    have heq : (r : ℂ) • x - (s : ℂ) • x = y r - y s := by
      calc
        _ = (basePoint G b + (r : ℂ) • x - (basePoint G c + y r)) -
          (basePoint G b + (s : ℂ) • x - (basePoint G c + y s)) + (y r - y s) := by abel
        _ = _ := by rw [eq,sub_self,zero_add]
    rw [sub_smul,heq]
    exact (tangent G c).sub_mem (hy r) (hy s)
  have hs := (tangent G c).smul_mem ((r : ℂ) - s)⁻¹ hm
  rwa [inv_smul_smul₀ (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))] at hs

theorem copies_distinct (G : WeilBalance) (t : Cover 8) : Injective (copySet G t) := by
  intro b c h
  have hs := tangent_inclusion G t b c h.le
  unfold tangent at hs
  have eq : b.1.val = c.1.val := by
    have hf : Module.finrank K (b.1.val.val ⊓ c.1.val.val : Space 8) = 4 := by
      rw [← span_rank,span_inf,inf_eq_left.mpr hs,span_rank,b.1.val.property]
    have h₁ := Submodule.eq_of_le_of_finrank_le
      (show b.1.val.val ⊓ c.1.val.val ≤ b.1.val.val from inf_le_left)
      (by rw [hf,b.1.val.property])
    have h₂ := Submodule.eq_of_le_of_finrank_le
      (show b.1.val.val ⊓ c.1.val.val ≤ c.1.val.val from inf_le_right)
      (by rw [hf,c.1.val.property])
    exact Subtype.ext (h₁.symm.trans h₂)
  by_contra ne
  apply G.union.reduced b c ne eq
  obtain ⟨y,hy,he⟩ := h.le (show display (t + basePoint G b + 0) ∈ copySet G t b from
    ⟨0,Submodule.zero_mem _,rfl⟩)
  obtain ⟨l,hl,he⟩ := display_eq he
  refine ⟨basePoint G b,⟨0,Submodule.zero_mem _,?_⟩,l,hl,?_⟩
  · rw [show embed (0 : V 8) = 0 from map_zero (inc 8)]
    simp [basePoint]
  · change basePoint G b - basePoint G c - embed l ∈ tangent G c
    rw [← he, show basePoint G b - basePoint G c -
      (t + basePoint G b + 0 - (t + basePoint G c + y)) = y by abel]
    exact hy

abbrev Target := Option (Option Node)
def mask : Target → Finset Col
  | none => WO_A4.freeD
  | some none => {0}
  | some (some _) => ∅

def anchor (L : Layout) (v : Pt) : Target → Pt
  | none => 0
  | some none => WO_A4.curve v 0
  | some (some n) => pointOn (table L n.1) n.2

def targetSpace (k : Target) : Submodule ℂ (Cover 8) :=
  Pi.spanSubset ℂ (↑((mask k).image relabel) : Set Col)

lemma small_space (k : Target) : Module.finrank ℂ (targetSpace k) ≤ 3 := by
  rw [targetSpace,Pi.dim_spanSubset,Set.ncard_coe_finset,card_image_of_injective _ relabel.injective]
  rcases k with _ | (_ | n) <;> simp [mask,WO_A4.freeD]

lemma avoid_affine {ι : Type} [Countable ι] (U : ι → Submodule ℂ (Cover 8))
    (a : ι → Cover 8) (h : ∀ i, U i ≠ ⊤) :
    ∃ t : Cover 8, ∀ i, t - a i ∉ U i := by
  let F (i : ι) := (fun t => t - a i) ⁻¹' (U i : Set (Cover 8))
  have cl (i) : IsClosed (F i) := (U i).closed_of_finiteDimensional.preimage
    (continuous_id.sub continuous_const)
  by_contra! he
  have cover : ⋃ i, F i = Set.univ := Set.eq_univ_of_forall fun t => by
    obtain ⟨i,hi⟩ := he t
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨i,t,ht⟩ := nonempty_interior_of_iUnion_of_closed cl cover
  have ho : IsOpenMap (fun x : Cover 8 => x - a i) := (Homeomorph.subRight (a i)).isOpenMap
  exact h i ((U i).eq_top_of_nonempty_interior'
    ⟨_,ho.interior_preimage_subset_preimage_interior ht⟩)

lemma separate (G : WeilBalance) (L : Layout) (v : Pt) :
    ∃ t, ∀ k (p : Pt), (∀ i, i ∉ mask k → p i = anchor L v k i) → p ∉ translated G t := by
  have hs : Surjective pr := Submodule.Quotient.mk_surjective _
  choose lift hl using hs
  let y (k : Target) (j : Col) := lift (anchor L v k (relabel j))
  let Λ := Col → ↥periodsE
  let Jx := Copy G × Target × Λ
  let U (u : Jx) := tangent G u.1 ⊔ targetSpace u.2.1
  let a (u : Jx) : Cover 8 := y u.2.1 + (fun i => (u.2.2 i).val) - basePoint G u.1
  have proper (u : Jx) : U u ≠ ⊤ := by
    have e := Submodule.finrank_sup_add_finrank_inf_eq (tangent G u.1) (targetSpace u.2.1)
    have hd : Module.finrank ℂ (tangent G u.1) = 4 := (span_rank _).trans u.1.1.val.property
    have hd' := small_space u.2.1
    intro he
    change tangent G u.1 ⊔ targetSpace u.2.1 = ⊤ at he
    rw [he,finrank_top,Module.finrank_pi,Fintype.card_fin] at e
    omega
  have : Countable periodsE := inferInstance
  obtain ⟨t,ht⟩ := avoid_affine U a proper
  refine ⟨t,?_⟩
  rintro k _ eq ⟨b,x,hx,rfl⟩
  let z := t + basePoint G b + x
  let w : Cover 8 := fun j => if relabel j ∈ mask k then 0 else z j - y k j
  have hw (j) : w j ∈ periodsE := by
    simp only [w]
    split_ifs with hj
    · exact Submodule.zero_mem _
    apply (Submodule.Quotient.mk_eq_zero periodsE).mp
    change pr (z j - y k j) = 0
    rw [map_sub,sub_eq_zero,show pr (y k j) = anchor L v k (relabel j) from hl _]
    simpa only [display,perm_reconcile_wo_a4.2.2.1] using eq (relabel j) hj
  have diff : z - y k - w ∈ targetSpace k := by
    apply Pi.mem_spanSubset_iff.mpr
    intro i hi
    have hn : relabel i ∉ mask k := fun h =>
      hi (mem_image.mpr ⟨_,h,perm_reconcile_wo_a4.2.2.1 i⟩)
    simp [w,hn]
  apply ht (b,k,fun j => ⟨w j,hw j⟩)
  refine Submodule.mem_sup.mpr ⟨-x,(tangent G b).neg_mem hx,_,diff,?_⟩
  change -x + (z - y k - w) = t - (y k + w - basePoint G b)
  dsimp only [z]; abel

structure Placement (L : Layout) (G : WeilBalance) (t : Cover 8) (v : Pt) : Prop where
  avoidsD : ∀ z, WO_A4.OnD z → z ∉ translated G t
  general : L.General v
  avoidsCurve : ∀ u, WO_A4.curve v u ∉ translated G t
  distinct : ∀ n, ¬ componentSet L n ⊆ translated G t

theorem place_W (G : WeilBalance) (L : Layout) : ∃ t v, Placement L G t v := by
  obtain ⟨v,hv,_⟩ := L.exists_general_avoiding ∅
  obtain ⟨t,h⟩ := separate G L v
  refine ⟨t,v,fun z hz => h none z hz,hv,fun u => h (some none) _ ?_,?_⟩
  · intro i hi
    have hn : i ≠ 0 := by simpa [mask] using hi
    simp [anchor,WO_A4.curve,hn]
  · intro n hn
    exact h (some (some n)) _ (fun _ _ => rfl) (hn (pointOn_spec _ _))

/-! ### The class of the enlarged representative -/

def readClass (F : WO_A2.Class 8 3) : Proofs.Shared.SH_G2.HermMat 4 :=
  Matrix.of fun s t => ι₁ (wb.repr (F (wb t)) s)

lemma action_tensor (P : Coord) : action 8 4 (tensor P) = fundamental P := by
  rw [tensor,map_smul]; rfl

lemma on_diagonal (s t : Ix) :
    action 8 4 (homBasis (s,s)) (wb t) = if s = t then wb t else 0 := by
  rw [← tensor_plane,action_tensor,plane,fundamental,mass_coordinate,Rat.cast_one,one_smul]
  exact coord_on_basis axes_orth s t

lemma on_pair (s t u : Ix) :
    action 8 4 (homBasis (s,t)) (wb u) = if t = u then wb s else 0 := by
  have e := on_diagonal t u
  rw [Module.Basis.tensorProduct_apply] at e ⊢
  change wedgePair 8 4 (wb t) (wb u) • wb t = _ at e
  change wedgePair 8 4 (wb t) (wb u) • wb s = _
  have he := congrArg (fun x => wb.repr x t) e
  by_cases eq : t = u
  · subst u
    simp only [ite_true,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,
      Finsupp.single_eq_same,smul_eq_mul,mul_one] at he
    rw [he,one_smul,ite_eq_left rfl]
  · simp only [ite_eq_right eq,map_smul,Finsupp.smul_apply,Module.Basis.repr_self,
      Finsupp.single_eq_same,smul_eq_mul,mul_one,map_zero,Finsupp.zero_apply] at he
    rw [he,zero_smul,ite_eq_right eq]

theorem read_action (v : H) : readClass (action 8 4 v) = readH v := by
  ext s t
  change ι₁ (wb.repr (action 8 4 v (wb t)) s) = ι₁ (homBasis.repr v (s,t))
  apply congrArg ι₁
  rw [← homBasis.sum_repr v]
  simp only [map_sum,LinearMap.sum_apply,Finsupp.finsetSum_apply]
  refine sum_congr rfl fun ⟨i,j⟩ _ => ?_
  rw [map_smul,LinearMap.smul_apply,on_pair,map_smul,map_smul,
    Finsupp.smul_apply,Finsupp.smul_apply]
  by_cases h : j = t
  · subst j
    simp
  · simp [h]

lemma class_shear : cycleClass support mult = action 8 4 shearH := by
  rw [← shear_tensor,cycleClass,map_sum]
  simp only [map_smul,action_tensor]

lemma theta_tensor : thetaPower 8 3 = action 8 4 ((24 : K) • diagonalH) := by
  rw [map_smul,diagonalH,map_sum]
  simp only [← tensor_plane,action_tensor,coord_class]
  norm_num [thetaPower,Nat.factorial]

def enlargedClass (G : WeilBalance) : WO_A2.Class 8 3 :=
  arrayClass + arrayClass +
    (∑ i : G.union.base.planes, ∑ _c : Copies G.union.base.count G.union.R i, fundamental i.val)

def copiesOfZ (G : WeilBalance) : ℚ := (G.union.R * G.union.base.u : ℕ)
def polarPart (G : WeilBalance) : ℚ := 24 * (2 + G.union.R * G.union.base.v)

def representative (G : WeilBalance) :=
  (polarPart G) • thetaClass 4 + copiesOfZ G • (thetaClass 4 + (1/8 : ℚ) • weilRe 4)

open Proofs.CMDegrees.CM_G4a (π_W) in
theorem surviving_Weil (G : WeilBalance) :
    readClass (enlargedClass G) = hermitianPairing 4 (representative G) ∧
    π_W 4 (representative G) ≠ 0 := by
  have h : enlargedClass G = action 8 4
      ((polarPart G : K) • diagonalH + (copiesOfZ G : K) • shearH) := by
    rw [enlargedClass,G.union.class_eq,array_class,theta_tensor,class_shear,
      map_add,map_smul,map_smul,map_smul]
    unfold polarPart copiesOfZ
    push_cast
    module
  constructor
  · rw [h,read_action,representative,map_add,map_smul,map_smul,← WO_A3.Zstar_class,
      Proofs.Shared.SH_G2.theta_divided_matrix]
    ext s t
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,← shear_entry]
    simp only [readH,Matrix.of_apply,map_add,map_smul,Finsupp.add_apply,Finsupp.smul_apply,
      smul_eq_mul,map_mul,map_ratCast,diag_entry,Matrix.one_apply,
      ← Rat.cast_smul_eq_qsmul ℂ]
    split <;> simp
  · rw [representative,map_add,map_smul,map_smul,Proofs.Shared.SH_G2.theta_projection (by decide),
      smul_zero,zero_add,WO_A3.Zstar_projection]
    exact smul_ne_zero (show copiesOfZ G ≠ 0 from Nat.cast_ne_zero.mpr G.union.positive.ne') WO_A3.Zstar_Weil_ne_zero

/-! ### Why lifting the individual regular sequences works

We work over the dual numbers. For the local flatness test, relations
with a unit coefficient have a unit pivot. Otherwise every coefficient
is a multiple of ε and one nonzero coefficient generates (ε). -/

section Flat
open DualNumber TrivSqZeroExt
abbrev Base := DualNumber ℂ

theorem flat_of_eps {M : Type} [AddCommGroup M] [Module Base M]
    (hex : ∀ z : M, (ε : Base) • z = 0 → ∃ y, z = (ε : Base) • y) :
    Module.Flat Base M := by
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x hx
  have ident (i : Fin n) : (∑ j, (if i = j then (1 : Base) else 0) • x j) = x i := by
    rw [sum_eq_single i]
    · rw [ite_eq_left rfl,one_smul]
    · intro j _ hj
      rw [ite_eq_right hj.symm]
      exact zero_smul Base (x j)
    · simp
  by_cases h : ∀ i, f i = 0
  · refine ⟨n,fun i j => if i = j then 1 else 0,x,?_,?_⟩
    · intro i; exact (ident i).symm
    · intro j; simp [h]
  have pivot : ∃ (k : Fin n) (c d : Base) (g : Fin n → Base),
      f k * c = d ∧ (∀ i, f i = d * g i) ∧
      ∀ z : M, d • z = 0 → ∃ (b : Base) (y : M), d * b = 0 ∧ z = b • y := by
    by_cases hu : ∃ k, IsUnit (f k)
    · obtain ⟨k,u,hu⟩ := hu
      refine ⟨k,↑u⁻¹,1,f,by rw [← hu]; simp,fun i => (one_mul _).symm,?_⟩
      intro z hz
      exact ⟨0,0,mul_zero _,by simpa using hz⟩
    push Not at hu h
    obtain ⟨k,hk⟩ := h
    have ef (i) : fst (f i) = 0 := by
      simpa [TrivSqZeroExt.isUnit_iff_isUnit_fst] using hu i
    have es : snd (f k) ≠ 0 := fun e => hk (TrivSqZeroExt.ext (ef k) e)
    refine ⟨k,inl (snd (f k))⁻¹,ε,fun i => inl (snd (f i)),?_,?_,?_⟩
    · apply TrivSqZeroExt.ext <;> simp [ef,es]
    · intro i; apply TrivSqZeroExt.ext <;> simp [ef]
    · intro z hz
      obtain ⟨y,hy⟩ := hex z hz
      exact ⟨ε,y,by rw [← sq,eps_pow_two],hy⟩
  obtain ⟨k,c,d,g,hk,hg,hd⟩ := pivot
  have hz : d • (∑ i, g i • x i) = 0 := by
    rw [Finset.smul_sum]
    simp only [← mul_smul,← hg]
    exact hx
  obtain ⟨b,y,hb,hy⟩ := hd _ hz
  refine ⟨n+1,fun i => Fin.cons (if i = k then c * b else 0)
    (fun j => (if i = j then 1 else 0) - if i = k then c * g j else 0),
    Fin.cons y x,?_,?_⟩
  · intro i
    rw [Fin.sum_univ_succ]
    by_cases e : i = k
    · subst i
      simp only [Fin.cons_zero,Fin.cons_succ,ite_true,sub_smul,sum_sub_distrib,ident,mul_smul]
      have hy' := congrArg (fun m : M => c • m) hy
      simp only [Finset.smul_sum] at hy'
      rw [hy']
      abel
    simp only [Fin.cons_zero,Fin.cons_succ,ite_eq_right e,sub_zero,ident]
    exact (zero_add _).symm.trans (congrArg (· + x i) (zero_smul Base y).symm)
  · intro j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp [mul_ite,← mul_assoc,hk,hb]
    simp [mul_sub,mul_ite,sum_sub_distrib,← mul_assoc,hk,← hg]

variable {B : Type} [CommRing B] [Algebra Base B]
  (π : B →+* Poly) (surj : Surjective π)
  (ker : RingHom.ker π = Ideal.span {WO_A4.epsB ℂ B})

include surj ker in
lemma lift_mem (J : Ideal B) (x : B) (hx : π x ∈ J.map π) :
    ∃ t, x - WO_A4.epsB ℂ B * t ∈ J := by
  obtain ⟨j,hj,e⟩ := (Ideal.mem_map_iff_of_surjective π surj).mp hx
  have he : x - j ∈ RingHom.ker π := by rw [RingHom.mem_ker,map_sub,e,sub_self]
  rw [ker,Ideal.mem_span_singleton] at he
  obtain ⟨t,ht⟩ := he
  exact ⟨t,by rw [← ht,sub_sub_cancel]; exact hj⟩

include surj ker in
theorem flat_regular [Module.Flat Base B] (l : List B)
    (hr : RingTheory.Sequence.IsRegular Poly (l.map π)) :
    Module.Flat Base (B ⧸ Ideal.ofList l) := by
  have e : π (WO_A4.epsB ℂ B) = 0 := by
    rw [← RingHom.mem_ker,ker]; exact Ideal.subset_span rfl
  have reg (n : ℕ) (hn : n ≤ l.length) (x : B)
      (hx : WO_A4.epsB ℂ B * x ∈ Ideal.ofList (l.take n)) :
      π x ∈ (Ideal.ofList (l.take n)).map π := by
    induction n generalizing x with
    | zero =>
      simp only [List.take_zero,Ideal.ofList_nil,Submodule.mem_bot] at hx
      rw [WO_A4.flat_cancel π e hx]
      exact Ideal.zero_mem _
    | succ n ih =>
      have hn' : n < l.length := hn
      let J := Ideal.ofList (l.take n)
      let a := l[n]
      have step : Ideal.ofList (l.take (n+1)) = J ⊔ Ideal.span {a} := by
        rw [List.take_succ_eq_append_getElem hn',Ideal.ofList_append,Ideal.ofList_singleton]
      rw [step] at hx ⊢
      obtain ⟨z,hz,w,hw,he⟩ := Submodule.mem_sup.mp hx
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hw
      have hb : π b ∈ J.map π := by
        have r := hr.regular_mod_prev n (by simpa using hn')
        rw [List.getElem_map,← List.map_take,Ideal.smul_eq_mul,Ideal.mul_top,
          isSMulRegular_quotient_iff_mem_of_smul_mem] at r
        rw [show J = Ideal.ofList (l.take n) from rfl, Ideal.map_ofList]
        apply r
        have he' : π (a*b) = -π z := by
          apply eq_neg_of_add_eq_zero_right
          rw [← map_add,he,map_mul,e,zero_mul]
        rw [smul_eq_mul,← map_mul,he',← Ideal.map_ofList]
        exact Submodule.neg_mem _ (Ideal.mem_map_of_mem π hz)
      obtain ⟨t,ht⟩ := lift_mem π surj ker J b hb
      have hx' : WO_A4.epsB ℂ B * (x - a * t) ∈ J := by
        rw [show WO_A4.epsB ℂ B * (x - a*t) = z + a * (b - WO_A4.epsB ℂ B * t)
          by linear_combination -he]
        exact J.add_mem hz (J.mul_mem_left _ ht)
      have hy := Ideal.map_mono (show J ≤ J ⊔ Ideal.span {a} from le_sup_left)
        (f := π) (ih hn'.le _ hx')
      have hy' : a*t ∈ J ⊔ Ideal.span {a} :=
        (show Ideal.span {a} ≤ J ⊔ Ideal.span {a} from le_sup_right)
          (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))
      have hm := Ideal.add_mem _ hy (Ideal.mem_map_of_mem π hy')
      rwa [← map_add,sub_add_cancel] at hm
  apply flat_of_eps
  intro z hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  have hx : WO_A4.epsB ℂ B * x ∈ Ideal.ofList l := by
    change Ideal.Quotient.mk (Ideal.ofList l) ((ε : Base) • x) = 0 at hz
    rw [Algebra.smul_def,Ideal.Quotient.eq_zero_iff_mem] at hz
    exact hz
  have hm := reg l.length le_rfl x (by simpa using hx)
  rw [List.take_length] at hm
  obtain ⟨t,ht⟩ := lift_mem π surj ker _ _ hm
  refine ⟨Ideal.Quotient.mk _ t,?_⟩
  apply Ideal.Quotient.eq.mpr
  change x - (ε : Base) • t ∈ Ideal.ofList l
  rw [Algebra.smul_def]
  exact ht

end Flat

/-! ### Realization of each coordinate summand by the indicated move -/

lemma coord_inj (a : Label) (k : Row) :
    Injective (Fin.cons (cols (free a) k) (k.removeNth (cols (free a))) : Row → Col) := by
  apply Fin.cons_injective_of_injective
  · rintro ⟨l,h⟩
    exact (Fin.succAbove_ne k l) ((cols (free a)).injective h)
  exact (cols (free a)).injective.comp Fin.succAbove_right_injective

lemma cons_axes {n : ℕ} (i : Col) (f : Fin n → Col) :
    (Fin.cons (axisK i) (axes ∘ f) : Frame 8 (n+1)) =
      axes ∘ (Fin.cons i f : Fin (n+1) → Col) := by
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp [axisK,axes,Pi.basisFun_apply]

theorem incidence_pole (a : Label) (k : Row) (j : Col) (hj : j ∈ (free a).valᶜ) :
    ∃ (r : Row) (hi : cols (free a) k ∉ used a)
      (F : Adapted (plane (free a)) (plane (free (move a r (cols (free a) k) hi)))),
      a r = j ∧ F.p = frame (free a) k ∧ F.q = axisK j ∧
      F.x = k.removeNth (frame (free a)) ∧
      jDelta F cubic = kappa • flagTensor (axisK j) (frame (free a) k)
        (k.removeNth (frame (free a))) ∧ jDelta F.flip cubic = -jDelta F cubic := by
  rw [mem_compl,free_iff,not_not,mem_used] at hj
  obtain ⟨r,rfl⟩ := hj
  let s := free a
  let i := cols s k
  let d := k.removeNth (⇑(cols s))
  have hfree (l : Row) : cols s l ∉ used a := (free_iff ..).mp (s.val.orderEmbOfFin_mem s.prop l)
  have hi := hfree k
  let b := move a r i hi
  have hq : a r ∉ used b := (move_back a r i hi).choose
  have hx (l : Fin 3) : d l ∉ used b := by
    rw [mem_used]
    rintro ⟨u,hu⟩
    by_cases he : u = r
    · subst u
      rw [show b = move a r i hi from rfl,move_at] at hu
      exact (Fin.succAbove_ne k l) ((cols s).injective hu.symm)
    rw [show b = move a r i hi from rfl,move_other _ _ _ _ _ he] at hu
    exact hfree (k.succAbove l) ((mem_used ..).mpr ⟨u,hu⟩)
  have he : Injective (Fin.cons (a r) (Fin.cons i d) : Fin 5 → Col) := by
    apply Fin.cons_injective_of_injective _ (coord_inj a k)
    rintro ⟨l,e⟩
    revert e
    refine Fin.cases ?_ (fun m => ?_) l
    · intro e
      exact hfree k ((mem_used ..).mpr ⟨r,e.symm⟩)
    · intro e
      exact hfree (k.succAbove m) ((mem_used ..).mpr ⟨r,e.symm⟩)
  let F : Adapted (plane s) (plane (free b)) :=
    { p := axisK i
      q := axisK (a r)
      x := axes ∘ d
      hp := axis_inside s i (s.val.orderEmbOfFin_mem s.prop k)
      hq := axis_inside _ _ ((free_iff ..).mpr hq)
      left := fun l => by
        rw [Function.comp_apply,axis_eq]
        exact axis_inside _ _ (s.val.orderEmbOfFin_mem s.prop (k.succAbove l))
      right := fun l => by
        rw [Function.comp_apply,axis_eq]
        exact axis_inside _ _ ((free_iff ..).mpr (hx l))
      indep := by
        rw [full,cons_axes,cons_axes]
        exact axes.linearIndependent.comp _ he }
  have hd : density F.x = 1 := density_axes d
    ((cols s).injective.comp Fin.succAbove_right_injective)
  have hd' : density F.frame = 1 := by
    change density (Fin.cons (axisK i) (axes ∘ d) : Frame 8 4) = 1
    rw [cons_axes]; exact density_axes _ (coord_inj a k)
  obtain ⟨A,_,ha,hb⟩ := coordinate_pole F hd hd'
  have hf : jDelta F cubic = kappa • flagTensor F.q F.p F.x := by
    rw [jDelta_eq,hd,mul_one]; rfl
  refine ⟨r,hi,F,rfl,(axis_eq i).symm,rfl,rfl,?_,by rw [hb,ha,hf]⟩
  rw [hf]
  change kappa • flagTensor _ (axisK i) _ = kappa • flagTensor _ (axes i) _
  rw [axis_eq]
  rfl

/-! ### Theorem 6.1 -/

def pFree : Ix := ⟨WO_A4.Pᶜ, by rw [Set.powersetCard.mem_iff]; decide⟩

/-- In the quotient by P the third component survives, and its value
on the conjugate tangent to the chosen curve is exactly μ₃₁. -/
theorem restricted_normal :
    (∀ x ∈ complexSpan (plane pFree).val, x 2 = 0) ∧
    ∃ k, cols pFree k = 0 ∧ normalLift (frame pFree) direction k 2 = 1 := by
  constructor
  · have hx : (plane pFree).val ≤ Pi.spanSubset K pFree.val := by
      rw [plane,coord_span]; exact le_rfl
    intro x h
    induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z,hz,rfl⟩ := hy
      rw [embed,Pi.mem_spanSubset_iff.mp (hx hz) 2 (by decide),map_zero]
    | zero => rfl
    | add x y _ _ a b => rw [Pi.add_apply,a,b,add_zero]
    | smul c x _ a => rw [Pi.smul_apply,a,smul_zero]
  · obtain ⟨k,hk⟩ := (show (0 : Col) ∈ Set.range (cols pFree) by
      rw [range_cols]; exact (by decide : (0 : Col) ∈ pFree.val))
    exact ⟨k,hk,by rw [frame_normal,hk]; rfl⟩

/-- Any lifted list of these four local equations in a flat ambient
chart is flat after taking its quotient. The existence of *compatible*
relative theta equations on a geometric family is separate. -/
def LiftsIndividually (L : Layout) : Prop :=
  ∀ g z, z ∈ WO_A4.locus (table L g) →
    ∀ (B : Type) [CommRing B] [Algebra Base B] [Module.Flat Base B]
      (π : B →+* Poly), Surjective π → RingHom.ker π = Ideal.span {WO_A4.epsB ℂ B} →
      let l := (WO_A4.rows (table L g) z).map (WO_A4.equation ℂ)
      (∃ l' : List B, l'.map π = l) ∧
      ∀ l' : List B, l'.map π = l → Module.Flat Base (B ⧸ Ideal.ofList l')

lemma individual (L : Layout) : LiftsIndividually L := by
  intro g z hz B _ _ _ π surj ker l
  have hd : WO_A4.DistinctColumns (table L g) := by
    cases g
    · exact L.c_distinct
    · exact L.d_distinct
  constructor
  · choose f hf using surj
    exact ⟨l.map f,by simp [List.map_map,show (⇑π ∘ f) = id from funext hf]⟩
  · intro l' he
    apply flat_regular π surj ker
    rw [he]
    exact (WO_A4.radical_regular_sequence ℂ hd hz).regular

def BalancedArrays (L : Layout) (A : Tangent 8) : Prop :=
  (∀ i j, scalar A i j = scalar A j i) ∧
  (∀ (n : Node) (k : Row) (j : Col), j ∈ (free n.2).valᶜ →
    ∃ (r : Row) (hi : cols (free n.2) k ∉ used n.2)
      (F : Adapted (plane (free n.2)) (plane (free (move n.2 r (cols (free n.2) k) hi)))),
      n.2 r = j ∧ Incident L n (n.1,move n.2 r (cols (free n.2) k) hi) ∧
      jDelta F cubic = kappa • flagTensor (axisK j) (frame (free n.2) k)
        (k.removeNth (frame (free n.2))) ∧ jDelta F.flip cubic = -jDelta F cubic) ∧
  ∀ n : Node, let s := free n.2
    (∑ k : Row, ∑ j ∈ s.valᶜ, scalar A (cols s k) j •
      (kappa • flagTensor (axisK j) (frame s k) (k.removeNth (frame s)))) = -jNormal (plane s) A

theorem balanced_arrays (L : Layout) (A : Tangent 8) (h : A.IsSymm) : BalancedArrays L A := by
  refine ⟨fun i j => ?_,?_,fun n => coordinate_balance (free n.2) A⟩
  · rw [scalar,scalar,show A j i = A i j from congrFun (congrFun h i) j]
  · intro n k j hj
    obtain ⟨r,hi,F,hj,_,_,_,hf,hop⟩ := incidence_pole n.2 k j hj
    exact ⟨r,hi,F,hj,meet_move _ _ _ _ hi,hf,hop⟩

structure CoordinateExample (L : Layout) : Prop where
  branches : ∀ g z, z ∈ WO_A4.locus (table L g) ↔
    ∃ a : Label, z ∈ componentSet L (g,a)
  complete : ∀ g z, z ∈ WO_A4.locus (table L g) →
    WO_A4.Complete ℂ (WO_A4.rows (table L g) z)
  reduced : ∀ z, (WO_A4.rowIdeal ℂ (WO_A4.rows L.c z) ⊓
    WO_A4.rowIdeal ℂ (WO_A4.rows L.d z)).IsRadical
  distinct : Injective (componentSet L)
  connected : ∀ a b, Relation.ReflTransGen (Incident L) a b
  class_eq : arrayClass + arrayClass = (2 : K) • thetaPower 8 3
  separate_lifts : LiftsIndividually L
  balance : ∀ A : Tangent 8, A.IsSymm → BalancedArrays L A
  normal : (∀ x ∈ complexSpan (plane pFree).val, x 2 = 0) ∧
    ∃ k, cols pFree k = 0 ∧ normalLift (frame pFree) direction k 2 = 1

lemma coordinates (L : Layout) : CoordinateExample L := by
  have hd (g) : WO_A4.DistinctColumns (table L g) := by
    cases g
    · exact L.c_distinct
    · exact L.d_distinct
  refine ⟨?_,fun g _ hz => WO_A4.radical_regular_sequence ℂ (hd g) hz,
    fun _ => (WO_A4.rowIdeal_radical ℂ _).inf (WO_A4.rowIdeal_radical ℂ _),
    node_injective L,connected_union L,by rw [array_class,two_smul],individual L,balanced_arrays L,
    restricted_normal⟩
  intro g z
  rw [WO_A4.locus_eq_branches (hd g)]
  exact ⟨fun ⟨a,h,ha⟩ => ⟨⟨a,h⟩,ha⟩,fun ⟨a,h⟩ => ⟨a,a.injective,h⟩⟩

/-- Both families use their own boundary terms. The coefficient of any
additional cross-family contact is zero. A split tangent is pulled back
through the same involution as the points of the graph configuration. -/
def CombinedBalance (L : Layout) (G : WeilBalance) : Prop :=
  ∀ A : split, BalancedArrays L (pull A.val) ∧
    ∀ i c, ∑ e ∈ fixedEdges G.union.base.planes,
      principalTerm G.union.base G.union.x i c A e = -jNormal i.val A.val

lemma combined_balance (L : Layout) (G : WeilBalance) : CombinedBalance L G := by
  intro A
  have h : (pull A.val).IsSymm := Matrix.ext fun i j =>
    congrFun (congrFun A.property.1 (relabel i)) (relabel j)
  exact ⟨balanced_arrays L _ h,fun i c => G.balance i c A⟩

/-- The coordinate example, including connectivity by actual intersections
and the failure of the flat lift test for the split direction. -/
theorem theorem_6_1_flat_lift_obstruction :
    ∃ L : Layout, CoordinateExample L ∧ pull direction ∈ split ∧
      direction 2 0 = 1 ∧ ¬ Nonempty (FlatCharts L ∅) := by
  obtain ⟨L⟩ := WO_A4.layout_exists E
  obtain ⟨v,hv,_⟩ := L.exists_general_avoiding ∅
  exact ⟨L,coordinates L,direction_split,rfl,
    no_flat_charts (fun _ _ => id) hv (fun _ => id)⟩

open Proofs.CMDegrees.CM_G4a (π_W) in
/-- W denotes the auxiliary balanced configuration. The obstructed ideal
is that of X ∪ Y ∪ (t + W). No connectivity for this larger configuration,
or obstruction for the class of W alone, follows from the curve argument. -/
theorem weil_example_W_obstructed :
    ∃ (L : Layout) (G : WeilBalance) (t : Cover 8) (v : Pt),
      CoordinateExample L ∧ Placement L G t v ∧
      translated G t = (⋃ b, copySet G t b) ∧ Injective (copySet G t) ∧ CombinedBalance L G ∧
      readClass (enlargedClass G) = hermitianPairing 4 (representative G) ∧
      π_W 4 (representative G) ≠ 0 ∧ pull direction ∈ split ∧
      ¬ Nonempty (FlatCharts L (translated G t)) := by
  obtain ⟨L,hL,hs,_,_⟩ := theorem_6_1_flat_lift_obstruction
  obtain ⟨G⟩ := exists_W
  obtain ⟨t,v,h⟩ := place_W G L
  exact ⟨L,G,t,v,hL,h,translated_copies G t,copies_distinct G t,combined_balance L G,
    (surviving_Weil G).1,(surviving_Weil G).2,
    hs,no_flat_charts h.avoidsD h.general h.avoidsCurve⟩

end Proofs.WeilObstructions.WO_G2
