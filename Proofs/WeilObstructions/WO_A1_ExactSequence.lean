import Mathlib

/-!
# The conjugate flag sequence (Paper F, Theorem 3.1)

We work on frames over the Gaussian rationals. Exterior powers are taken on
the rational model, with a single extension of scalars to the complex numbers.
The two unshared columns come first. The common columns occur in both factors.

* `Plane m a` has dimension n = a+1. `BP_normalSpace` identifies the adapted
  generators with (det P ∧ V) ⊗ ⋀ᵃ P̄. `BPQ_flagLine` identifies the overlap
  with det(P+Q) ⊗ det(conj(P∩Q)) and proves that it has dimension one.
* `boundary` uses one orientation per edge. `total` adds the vertex entries.
  `finite_edge_solution` is the elementwise form used in §4.
* `theorem_3_1_exact_sequence` gives the kernel equality and surjectivity.

The extension argument uses the full space of frames from the start. Fix
the other shared columns and one transverse column. Write F(u,p) for the
incidence value as a function of a shared column u and the remaining
transverse column p. It is additive in p and conjugate affine along u + Kp.
Applying the latter rule with p+h and p-h shows that the second difference
in u is invariant under translation by h. This implies the fifth difference
equation and, by homogeneity, the parallelogram identity. Polarization using
i then gives independent linear and conjugate-linear slots. The shear rule
and simultaneous permutations give alternation in each frame separately.
This constructs the extension on the rank-drop loci as well. No continuity
or regularity of a family of vertex functionals is assumed.
-/

noncomputable section
open scoped TensorProduct ComplexConjugate Classical
open Module Function Finset

namespace Proofs.WeilObstructions.WO_A1

set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096

/-- The rational model in §1. -/
def gaussian : Subfield ℂ where
  carrier := {z | (∃ r : ℚ, z.re = r) ∧ (∃ s : ℚ, z.im = s)}
  zero_mem' := ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  one_mem' := ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
  neg_mem' := by
    rintro z ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨⟨-r, by simp [hr]⟩, ⟨-s, by simp [hs]⟩⟩
  add_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a+c, by simp [ha,hc]⟩, ⟨b+d, by simp [hb,hd]⟩⟩
  mul_mem' := by
    rintro z w ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ⟨⟨c, hc⟩, ⟨d, hd⟩⟩
    exact ⟨⟨a*c-b*d, by simp [ha,hb,hc,hd]⟩, ⟨a*d+b*c, by simp [ha,hb,hc,hd]⟩⟩
  inv_mem' := by
    rintro z ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a/(a*a+b*b), by simp [Complex.inv_re, Complex.normSq_apply, ha,hb]⟩,
      ⟨-b/(a*a+b*b), by simp [Complex.inv_im, Complex.normSq_apply, ha,hb]⟩⟩

abbrev K := ↥gaussian
abbrev V (m : ℕ) := Fin m → K
abbrev Frame (m a : ℕ) := Fin a → V m
def ι₁ : K →+* ℂ := gaussian.subtype
def ι₂ : K →+* ℂ := (starRingEnd ℂ).comp ι₁
def J : K := ⟨Complex.I, ⟨0, by simp⟩, ⟨1, by simp⟩⟩
@[simp] lemma iota_J : ι₁ J = Complex.I := rfl
@[simp] lemma iotaBar_J : ι₂ J = -Complex.I := Complex.conj_I
lemma J_sq : J * J = -1 := ι₁.injective (by simp)
lemma iota_smul (c : K) (z : ℂ) : c • z = ι₁ c * z := rfl

def bar : K →+* K :=
  (ι₂.codRestrict gaussian (by
    rintro ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨⟨a, ha⟩, ⟨-b, by change (conj z).im = _; simp [hb]⟩⟩))

@[simp] lemma iota_bar (c : K) : ι₁ (bar c) = ι₂ c := rfl
@[simp] lemma bar_bar (c : K) : bar (bar c) = c := by
  apply ι₁.injective
  exact star_star (ι₁ c)

lemma gaussian_parts (c : K) : ∃ r s : ℚ, c = r + (s : K) * J := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := c.property
  refine ⟨r,s,ι₁.injective ?_⟩
  have hc : ι₁ c = (r : ℂ) + (s : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa [ι₁] using hr
    · simpa [ι₁] using hs
  simp [hc]

variable {m a : ℕ}

/-- The forward difference in an arbitrary rational frame direction. -/
def diff {W : Type*} [Add W] (h : W) (f : W → ℂ) (x : W) := f (x+h) - f x

section Difference
variable {W : Type*} [AddCommGroup W]

/-- On a full frame the two specializations of the middle column to
`p+h` and `p-h` give a short version of the polynomial-dependence argument.
The centered second difference in `h` is constant along that line. -/
theorem frame_difference (F : W → W → ℂ)
    (lin : ∀ x p q, F x (p+q) = F x p + F x q)
    (pencil : ∀ x p, F (x+p) p + F (x-p) p = 2 * F x p)
    (x p h : W) :
    F (x+h+h) p + F x p - 2 * F (x+h) p =
    F (x+h) p + F (x-h) p - 2 * F x p := by
  have sub : ∀ z, F z (p-h) = F z p - F z h := by
    intro z
    rw [eq_sub_iff_add_eq, ← lin, sub_add_cancel]
  have mixed (z : W) :
      2 * (F (z+h) p + F (z-h) p - 2 * F z p) =
      F (z+p-h) h - F (z+p+h) h + F (z-p+h) h - F (z-p-h) h := by
    have hp := pencil z (p+h)
    have hn := pencil z (p-h)
    simp only [lin, sub, ← add_assoc, sub_add_eq_sub_sub,
      show z + (p-h) = z+p-h by abel, show z - (p-h) = z-p+h by abel] at hp hn
    have e := pencil (z+h) p
    have d := pencil (z-h) p
    rw [show z+h+p = z+p+h by abel, show z+h-p = z-p+h by abel] at e
    rw [show z-h+p = z+p-h by abel, show z-h-p = z-p-h by abel] at d
    linear_combination hp + hn - e - d
  have e := mixed (x+h)
  rw [show x+h+p = x+p+h by abel, show x+h-p = x-p+h by abel, add_sub_cancel_right,
    add_sub_cancel_right, add_sub_cancel_right] at e
  have t (z : W) := pencil (z+h) h
  simp only [add_sub_cancel_right] at t
  linear_combination (e - mixed x - t (x+p) - pencil (x+p) h +
    t (x-p) + pencil (x-p) h) / 2

theorem fifth_forward_difference (F : W → W → ℂ)
    (lin : ∀ x p q, F x (p+q) = F x p + F x q)
    (pencil : ∀ x p, F (x+p) p + F (x-p) p = 2 * F x p)
    (p h : W) : (diff h)^[5] (fun x => F x p) = 0 := by
  have h3 : (diff h)^[3] (fun x => F x p) = 0 := by
    funext z
    change diff h (diff h (diff h (fun x => F x p))) z = 0
    have e := frame_difference F lin pencil (z+h) p h
    rw [add_sub_cancel_right] at e
    unfold diff
    linear_combination e
  rw [show 5 = 2 + 3 from rfl, Function.iterate_add_apply, h3]
  funext z
  change diff h (diff h (0 : W → ℂ)) z = 0
  simp [diff]

/-- Homogeneity on a shared column removes the extraneous degrees. -/
theorem frame_parallelogram (F : W → W → ℂ)
    (lin : ∀ x p q, F x (p+q) = F x p + F x q)
    (pencil : ∀ x p, F (x+p) p + F (x-p) p = 2 * F x p)
    (even : ∀ x p, F (-x) p = F x p)
    (dbl : ∀ x p, F (x+x) p = 4 * F x p)
    (x y p : W) : F (x+y) p + F (x-y) p = 2 * F x p + 2 * F y p := by
  have twice (u v : W) :
      F (u+v+v) p + F (u-v-v) p =
      4 * (F (u+v) p + F (u-v) p) - 6 * F u p := by
    have e := frame_difference F lin pencil (u-v) p v
    rw [sub_add_cancel] at e
    linear_combination frame_difference F lin pencil u p v - e
  have A := twice y x
  have B := twice (x+x) y
  rw [show y+x+x = x+x+y by abel, show y-x-x = -(x+x-y) by abel, even,
    add_comm y x, show y-x = -(x-y) by abel, even] at A
  rw [show x+x+y+y = (x+y)+(x+y) by abel, show x+x-y-y = (x-y)+(x-y) by abel,
    dbl, dbl, dbl] at B
  linear_combination (B + 4 * A) / (-12)
end Difference


/-! ## Polarization over the two embeddings -/

def Lin (σ : K →+* ℂ) (f : V m → ℂ) : Prop :=
  (∀ x y, f (x+y) = f x + f y) ∧ (∀ c : K, ∀ x, f (c • x) = σ c * f x)

lemma lin_of_J {σ : K →+* ℂ} {f : V m → ℂ}
    (add : ∀ x y, f (x+y) = f x + f y) (hj : ∀ x, f (J • x) = σ J * f x) :
    Lin σ f := by
  have rat (c : ℚ) (v : V m) : f ((c : K) • v) = (c : ℂ) * f v := by
    let F : V m →+ ℂ := ⟨⟨f, by simpa using (add 0 0).symm⟩, add⟩
    rw [Rat.cast_smul_eq_qsmul K]
    exact (map_rat_smul F c v).trans (by rw [← Rat.cast_smul_eq_qsmul ℂ]; rfl)
  refine ⟨add, fun c v => ?_⟩
  obtain ⟨r,s,rfl⟩ := gaussian_parts c
  rw [add_smul, mul_smul, add, rat, rat, hj, map_add, map_mul, map_ratCast, map_ratCast]
  ring

structure Quad (f : V m → ℂ) : Prop where
  para : ∀ x y, f (x+y) + f (x-y) = 2 * f x + 2 * f y
  phase : ∀ x, f (J • x) = f x

def crossTerm (f : V m → ℂ) (x y : V m) := f (x+y) - f (x-y)
def polar (f : V m → ℂ) (x y : V m) :=
  (crossTerm f x y - Complex.I * crossTerm f (J • x) y) / 4

namespace Quad
variable {f : V m → ℂ} (h : Quad f)
include h

lemma at_zero : f 0 = 0 := by
  have e := h.para 0 0
  simp only [add_zero, sub_zero] at e
  linear_combination e / (-2)

lemma even (x : V m) : f (-x) = f x := by
  simpa [smul_smul, J_sq] using (h.phase (J • x)).trans (h.phase x)

lemma symm (x y : V m) : crossTerm f x y = crossTerm f y x := by
  unfold crossTerm
  rw [add_comm, ← neg_sub y x, h.even]

lemma add_left (x y z : V m) :
    crossTerm f (x+y) z = crossTerm f x z + crossTerm f y z := by
  have aux (u v : V m) :
      crossTerm f (u+v) z + crossTerm f (u-v) z = 2 * crossTerm f u z := by
    unfold crossTerm
    rw [show u+v+z = u+z+v by abel, show u+v-z = u-z+v by abel,
      show u-v+z = u+z-v by abel, show u-v-z = u-z-v by abel]
    linear_combination h.para (u+z) v - h.para (u-z) v
  have e := aux y x
  have neg (u : V m) : crossTerm f (-u) z = -crossTerm f u z := by
    unfold crossTerm
    rw [show -u+z = -(u-z) by abel, show -u-z = -(u+z) by abel, h.even, h.even]
    ring
  rw [add_comm y x, ← neg_sub x y, neg] at e
  linear_combination (aux x y + e) / 2

lemma add_right (x y z : V m) :
    crossTerm f x (y+z) = crossTerm f x y + crossTerm f x z := by
  rw [h.symm, h.add_left, h.symm y, h.symm z]

lemma phase_left (x y : V m) : crossTerm f (J • x) y = -crossTerm f x (J • y) := by
  unfold crossTerm
  rw [← h.phase (x+J • y), ← h.phase (x-J • y), smul_add, smul_sub,
    smul_smul, J_sq, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

lemma diag (x : V m) : polar f x x = f x := by
  have e := h.phase_left x x
  rw [h.symm x] at e
  have ez : crossTerm f (J • x) x = 0 := by linear_combination e / 2
  rw [polar, ez, crossTerm, sub_self, h.at_zero]
  have p := h.para x x
  rw [sub_self, h.at_zero] at p
  linear_combination p / 4

lemma left (y : V m) : Lin ι₁ (fun x => polar f x y) := by
  apply lin_of_J
  · intro x z
    simp only [polar, smul_add, h.add_left]
    ring
  · intro x
    have e : crossTerm f (-x) y = -crossTerm f x y := by
      unfold crossTerm
      rw [show -x+y = -(x-y) by abel, show -x-y = -(x+y) by abel, h.even, h.even]
      ring
    simp only [polar, smul_smul, J_sq, neg_one_smul, e, iota_J]
    linear_combination (crossTerm f (J • x) y / 4) * Complex.I_sq

lemma right (x : V m) : Lin ι₂ (polar f x) := by
  apply lin_of_J
  · intro y z
    simp only [polar, h.add_right]
    ring
  · intro y
    have e : crossTerm f (J • x) (J • y) = crossTerm f x y := by
      unfold crossTerm
      rw [← smul_add, ← smul_sub, h.phase, h.phase]
    rw [polar, polar, e, h.phase_left x y, iotaBar_J]
    linear_combination (crossTerm f x (J • y) / 4) * Complex.I_sq
end Quad

/-- A conjugate bilinear function is determined by its diagonal. -/
lemma diagonal_zero (F : V m → V m → ℂ)
    (l : ∀ y, Lin ι₁ (fun x => F x y)) (r : ∀ x, Lin ι₂ (F x))
    (d : ∀ x, F x x = 0) (x y : V m) : F x y = 0 := by
  unfold Lin at l
  dsimp only at l
  have h (z : V m) : F x z + F z x = 0 := by
    have e := d (x+z)
    rw [(r _).1, (l x).1, (l z).1, d, d] at e
    linear_combination e
  have e := h (J • y)
  rw [(r _).2, (l x).2, iota_J, iotaBar_J] at e
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (Complex.I * h y - e) / 2


/-! ## Separating the paired columns

Polarize one shared column at a time. The induction keeps a quadratic
diagonal in every column which is still paired.
-/
abbrev PairFn (m a : ℕ) := Frame m a → Frame m a → ℂ

def SeparateAt (G : PairFn m a) (i : Fin a) : Prop :=
  ∀ x y, Lin ι₁ (fun u => G (update x i u) y) ∧ Lin ι₂ (fun u => G x (update y i u))

def Separate (G : PairFn m a) := ∀ i, SeparateAt G i

private def step (G : PairFn m a) (i : Fin a) : PairFn m a :=
  fun x y => polar (fun u => G (update x i u) (update y i u)) (x i) (y i)

private lemma lin_polar {σ : K →+* ℂ} (F : V m → V m → ℂ)
    (h : ∀ z, Lin σ (fun u => F u z)) (x y : V m) :
    Lin σ (fun u => polar (F u) x y) := by
  simp only [Lin] at h
  constructor
  · intro u v
    simp only [polar, crossTerm, fun z => (h z).1 u v]
    ring
  · intro c u
    simp only [polar, crossTerm, fun z => (h z).2 c u]
    ring

private lemma quad_polar (F : V m → V m → ℂ)
    (h : ∀ z, Quad (fun u => F u z)) (x y : V m) :
    Quad (fun u => polar (F u) x y) := by
  constructor
  · intro u v
    simp only [polar, crossTerm]
    have eq (z : V m) : F (u+v) z + F (u-v) z = 2 * F u z + 2 * F v z := (h z).para u v
    linear_combination (eq (x+y) - eq (x-y) -
      Complex.I * eq (J • x + y) + Complex.I * eq (J • x - y)) / 4
  · intro u
    have eq (z : V m) : F (J • u) z = F u z := (h z).phase u
    simp only [polar, crossTerm, eq]

theorem separate_frames (f : Frame m a → ℂ)
    (hf : ∀ x i, Quad (fun u => f (update x i u))) :
    ∃ G : PairFn m a, Separate G ∧ ∀ x, G x x = f x := by
  suffices aux : ∀ s : Finset (Fin a), ∃ G : PairFn m a,
      (∀ i ∈ s, SeparateAt G i) ∧ (∀ x, G x x = f x) ∧
      ∀ i ∉ s, ∀ x y, Quad (fun u => G (update x i u) (update y i u)) by
    obtain ⟨G,h,d,_⟩ := aux univ
    exact ⟨G,fun i => h i (mem_univ i),d⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun x _ => f x, by simp, fun _ => rfl, fun i _ x _ => hf x i⟩
  | @insert i s hi ih =>
    obtain ⟨G, hs, hd, hq⟩ := ih
    refine ⟨step G i, ?_, ?_, ?_⟩
    · intro j hj x y
      rcases mem_insert.mp hj with rfl | hj
      · simp only [step, update_self, update_idem]
        exact ⟨(hq _ hi x y).left _, (hq _ hi x y).right _⟩
      · have hji : j ≠ i := by rintro rfl; contradiction
        simp only [step, update_of_ne hji.symm, update_comm hji]
        constructor
        · exact lin_polar (fun u z => G (update (update x i z) j u) (update y i z))
            (fun z => (hs j hj _ _).1) _ _
        · exact lin_polar (fun u z => G (update x i z) (update (update y i z) j u))
            (fun z => (hs j hj _ _).2) _ _
    · intro x
      unfold step
      rw [(hq i hi x x).diag]
      simp only [update_eq_self, hd]
    · intro j hj x y
      have hji : j ≠ i := fun e => hj (mem_insert.mpr (Or.inl e))
      have hjs : j ∉ s := fun e => hj (mem_insert_of_mem e)
      simp only [step, update_of_ne hji.symm, update_comm hji]
      exact quad_polar
        (fun u z => G (update (update x i z) j u) (update (update y i z) j u))
        (fun z => hq j hjs _ _) _ _

/-- Diagonal uniqueness also works with a prescribed set of free slots. -/
lemma Separate.zero_on {G : PairFn m a} (h : Separate G)
    (s : Finset (Fin a)) (D : Frame m a → Frame m a → Prop)
    (stable : ∀ i ∈ s, ∀ x y, D x y → ∀ u, D (update x i u) (update y i u))
    (d : ∀ x y, D x y → (∀ i ∈ s, x i = y i) → G x y = 0)
    (x y : Frame m a) (hd : D x y) : G x y = 0 := by
  induction s using Finset.induction_on generalizing x y with
  | empty => exact d x y hd (by simp)
  | @insert i s hi ih =>
    apply ih (fun j hj => stable j (mem_insert_of_mem hj)) _ x y hd
    intro u v huv agree
    have e := diagonal_zero (fun z w => G (update u i z) (update v i w))
      (fun w => (h i u (update v i w)).1) (fun z => (h i (update u i z) v).2)
      (fun z => d _ _ (stable i (mem_insert_self _ _) _ _ huv z) (by
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · simp
        · have ne : j ≠ i := by rintro rfl; contradiction
          simpa only [update_of_ne ne] using agree j hj)) (u i) (v i)
    simpa only [update_eq_self] using e

lemma Separate.zero {G : PairFn m a} (h : Separate G) (d : ∀ x, G x x = 0)
    (x y : Frame m a) : G x y = 0 := by
  apply h.zero_on univ (fun _ _ => True) (by simp) _ x y trivial
  intro u v _ huv
  rw [show v = u from funext fun i => (huv i (mem_univ i)).symm, d]

lemma Lin.add {σ : K →+* ℂ} {f g : V m → ℂ} (h : Lin σ f) (k : Lin σ g) :
    Lin σ (fun x => f x + g x) := by
  constructor
  · intro x y; simp only [h.1, k.1]; ring
  · intro c x; simp only [h.2, k.2]; ring

lemma Lin.scale {σ : K →+* ℂ} {f : V m → ℂ} (h : Lin σ f) (c : ℂ) :
    Lin σ (fun x => c * f x) := by
  constructor
  · intro x y; simp only [h.1]; ring
  · intro b x; simp only [h.2]; ring

lemma Separate.add {F G : PairFn m a} (h : Separate F) (k : Separate G) :
    Separate (fun x y => F x y + G x y) :=
  fun i x y => ⟨(h i x y).1.add (k i x y).1, (h i x y).2.add (k i x y).2⟩

lemma Separate.scale {F : PairFn m a} (h : Separate F) (c : ℂ) :
    Separate (fun x y => c * F x y) :=
  fun i x y => ⟨(h i x y).1.scale c, (h i x y).2.scale c⟩

lemma Separate.ext {F G : PairFn m a} (h : Separate F) (k : Separate G)
    (d : ∀ x, F x x = G x x) : F = G := by
  funext x y
  have e := (h.add (k.scale (-1))).zero (by simp [d]) x y
  simpa [sub_eq_add_neg, ← sub_eq_zero] using e

lemma Separate.reindex {F : PairFn m a} (h : Separate F) (e : Equiv.Perm (Fin a)) :
    Separate (fun x y => F (x ∘ e) (y ∘ e)) := by
  have E (x : Frame m a) (i : Fin a) (u : V m) :
      update x i u ∘ e = update (x ∘ e) (e.symm i) u := by
    funext j
    simp [Function.update_apply, Equiv.eq_symm_apply]
  intro i x y
  simp only [E]
  exact h _ _ _


/-! ## Exterior coordinates and the two finite-support maps

We use `a = n - 1`, so the holomorphic rank is `a+2`. The multilinear
generators below use actual rational frames. Dependent frames contribute zero.
-/

abbrev Wedge (m r : ℕ) := ↥(⋀[K]^r (V m))
abbrev B (m a : ℕ) := ℂ ⊗[K] (Wedge m (a+2) ⊗[K] Wedge m a)
abbrev Plane (m a : ℕ) := {P : Submodule K (V m) // finrank K P = a+1}

def Adjacent (P Q : Plane m a) : Prop := finrank K (P.val ⊓ Q.val : Submodule K (V m)) = a

structure Flag (m a : ℕ) where
  L : Submodule K (V m)
  H : Submodule K (V m)
  inc : L ≤ H
  low : finrank K L = a
  high : finrank K H = a+2

def adjacentFlag (P Q : Plane m a) (h : Adjacent P Q) : Flag m a where
  L := P.val ⊓ Q.val
  H := P.val ⊔ Q.val
  inc := inf_le_left.trans le_sup_left
  low := h
  high := by
    have d := Submodule.finrank_sup_add_finrank_inf_eq P.val Q.val
    rw [P.property, Q.property, show finrank K ↥(P.val ⊓ Q.val) = a from h] at d
    omega

def cv (v : V m) : V m := fun j => bar (v j)
def cf (x : Frame m a) : Frame m a := cv ∘ x
@[simp] lemma cv_cv (v : V m) : cv (cv v) = v := by ext j; simp [cv]
@[simp] lemma cf_cf (x : Frame m a) : cf (cf x) = x := by funext i; exact cv_cv _
lemma cv_add (u v : V m) : cv (u+v) = cv u + cv v := by funext j; simp [cv]
lemma cv_smul (c : K) (u : V m) : cv (c • u) = bar c • cv u := by
  funext j; simp [cv]
lemma cf_update (x : Frame m a) (i : Fin a) (u : V m) :
    cf (update x i u) = update (cf x) i (cv u) := by
  funext j
  by_cases h : j = i <;> simp [cf, h]

def full (p q : V m) (x : Frame m a) : Frame m (a+2) :=
  Fin.cons p (Fin.cons q x)

def raw (X : Frame m (a+2)) (Y : Frame m a) : B m a :=
  (1 : ℂ) ⊗ₜ[K] (exteriorPower.ιMulti K (a+2) X ⊗ₜ[K] exteriorPower.ιMulti K a Y)

def flagTensor (p q : V m) (x : Frame m a) : B m a := raw (full p q x) (cf x)

lemma swap_full (p q : V m) (x : Frame m a) :
    full p q x ∘ Equiv.swap 0 (Fin.succ (0 : Fin (a+1))) = full q p x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [full]
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [full]
  · simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_ne_zero, ↓reduceIte,
      Fin.succ_inj, full, Fin.cons_succ]

lemma flagTensor_swap (p q : V m) (x : Frame m a) :
    flagTensor q p x = -flagTensor p q x := by
  unfold flagTensor raw
  rw [← swap_full p q, AlternatingMap.map_swap _ _ (by simp)]
  exact TensorProduct.tmul_neg (R := K) (1 : ℂ) (exteriorPower.ιMulti K (a+2) (full p q x) ⊗ₜ[K] exteriorPower.ιMulti K a (cf x))

def Inside (x : Frame m a) (P : Plane m a) := ∀ i, x i ∈ P.val

/-- Omitting one column of a frame of P in the conjugate factor gives
the usual generators of (det P ∧ V) ⊗ ⋀ᵃ P̄. -/
def BP (P : Plane m a) : Submodule ℂ (B m a) :=
  Submodule.span ℂ {z | ∃ (p q : V m) (x : Frame m a),
    q ∈ P.val ∧ Inside x P ∧ z = flagTensor p q x}

/-- In adapted frames the two transverse columns and the common columns
represent det(P+Q) ⊗ det(conj(P∩Q)). -/
def BPQ (P Q : Plane m a) : Submodule ℂ (B m a) :=
  Submodule.span ℂ {z | ∃ (p q : V m) (x : Frame m a),
    q ∈ P.val ∧ p ∈ Q.val ∧ Inside x P ∧ Inside x Q ∧ z = flagTensor p q x}

lemma flagTensor_mem {P : Plane m a} {q : V m} {x : Frame m a}
    (p : V m) (hq : q ∈ P.val) (hx : Inside x P) : flagTensor p q x ∈ BP P :=
  Submodule.subset_span ⟨p,q,x,hq,hx,rfl⟩

lemma BPQ_left (P Q : Plane m a) : BPQ P Q ≤ BP P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,x,hq,_,hx,_,rfl⟩
  exact flagTensor_mem p hq hx

lemma BPQ_flip (P Q : Plane m a) : BPQ P Q ≤ BPQ Q P := by
  apply Submodule.span_le.mpr
  rintro _ ⟨p,q,x,hq,hp,hx,hy,rfl⟩
  rw [← neg_neg (flagTensor p q x), ← flagTensor_swap]
  exact (BPQ Q P).neg_mem (Submodule.subset_span ⟨q,p,x,hp,hq,hy,hx,rfl⟩)

lemma BPQ_right (P Q : Plane m a) : BPQ P Q ≤ BP Q :=
  (BPQ_flip P Q).trans (BPQ_left Q P)

/-- A fixed well-order chooses one orientation of every unordered pair. -/
structure Edge (m a : ℕ) where
  src : Plane m a
  dst : Plane m a
  adj : Adjacent src dst
  orient : WellOrderingRel src dst

abbrev Vertices (m a : ℕ) := DirectSum (Plane m a) (fun P => ↥(BP P))
abbrev Edges (m a : ℕ) := DirectSum (Edge m a) (fun e => ↥(BPQ e.src e.dst))

def atPlane (P : Plane m a) : BP P →ₗ[ℂ] Vertices m a :=
  DirectSum.lof ℂ _ (fun P : Plane m a => ↥(BP P)) P

def total (m a : ℕ) : Vertices m a →ₗ[ℂ] B m a :=
  DirectSum.toModule ℂ _ _ fun P : Plane m a => (BP P).subtype

def side (e : Edge m a) : BPQ e.src e.dst →ₗ[ℂ] Vertices m a where
  toFun z := atPlane e.src ⟨z.val, BPQ_left _ _ z.property⟩ -
    atPlane e.dst ⟨z.val, BPQ_right _ _ z.property⟩
  map_add' := by
    intro x y
    simp only [← Submodule.inclusion_apply, map_add]
    abel
  map_smul' := by
    intro c x
    simp only [← Submodule.inclusion_apply, map_smul, RingHom.id_apply, smul_sub]

def boundary (m a : ℕ) : Edges m a →ₗ[ℂ] Vertices m a :=
  DirectSum.toModule ℂ _ _ side

@[simp] lemma total_atPlane (P : Plane m a) (z : BP P) :
    total m a (atPlane P z) = z.val := by simp only [total, atPlane, DirectSum.toModule_lof, Submodule.subtype_apply]

@[simp] lemma boundary_single (e : Edge m a) (z : BPQ e.src e.dst) :
    boundary m a (DirectSum.lof ℂ _ (fun e : Edge m a => ↥(BPQ e.src e.dst)) e z) =
    side e z := by simp only [boundary, DirectSum.toModule_lof]

lemma total_boundary (m a : ℕ) : (total m a).comp (boundary m a) = 0 := by
  apply DirectSum.linearMap_ext
  intro e
  apply LinearMap.ext
  intro z
  simp [side]


/-- All decomposables in the independent upper and lower frames. -/
def evalFrame (l : Dual ℂ (B m a)) (p q : V m) (x y : Frame m a) : ℂ :=
  l (raw (full p q x) (cf y))

def evalHigh (l : Dual ℂ (B m a)) (Y : Frame m a) :
    V m [⋀^Fin (a+2)]→ₗ[K] ℂ :=
  (((TensorProduct.curry ((LinearMap.liftBaseChangeEquiv ℂ).symm l)).flip
    (exteriorPower.ιMulti K a Y))).compAlternatingMap (exteriorPower.ιMulti K (a+2))

def evalLow (l : Dual ℂ (B m a)) (X : Frame m (a+2)) :
    V m [⋀^Fin a]→ₗ[K] ℂ :=
  ((TensorProduct.curry ((LinearMap.liftBaseChangeEquiv ℂ).symm l))
    (exteriorPower.ιMulti K (a+2) X)).compAlternatingMap (exteriorPower.ιMulti K a)

lemma evalHigh_apply (l : Dual ℂ (B m a)) (X : Frame m (a+2)) (Y : Frame m a) :
    evalHigh l Y X = l (raw X Y) := rfl

lemma evalLow_apply (l : Dual ℂ (B m a)) (X : Frame m (a+2)) (Y : Frame m a) :
    evalLow l X Y = l (raw X Y) := rfl

lemma evalFrame_sep (l : Dual ℂ (B m a)) (p q : V m) : Separate (evalFrame l p q) := by
  intro i x y
  constructor
  · change Lin ι₁ (fun u => evalHigh l (cf y) (full p q (update x i u)))
    simp only [full, Fin.cons_update]
    exact ⟨fun u v => AlternatingMap.map_update_add _ _ _ u v,
      fun c u => (AlternatingMap.map_update_smul _ _ _ c u).trans (iota_smul _ _)⟩
  · change Lin ι₂ (fun u => evalLow l (full p q x) (cf (update y i u)))
    simp only [cf_update]
    constructor
    · intro u v
      simp only [cv_add, AlternatingMap.map_update_add]
    · intro c u
      simp only [cv_smul, AlternatingMap.map_update_smul, iota_smul, iota_bar]

lemma evalFrame_first (l : Dual ℂ (B m a)) (q : V m) (x y : Frame m a) :
    Lin ι₁ (fun p => evalFrame l p q x y) := by
  let A := evalHigh l (cf y)
  have e (p : V m) : evalFrame l p q x y =
      A (update (full 0 q x) 0 p) := by rw [full, Fin.update_cons_zero]; rfl
  constructor
  · intro u v; simp only [e, AlternatingMap.map_update_add]
  · intro c u; simp only [e, AlternatingMap.map_update_smul, iota_smul]

lemma evalFrame_shear (l : Dual ℂ (B m a)) (p q : V m) (x : Frame m a)
    (i : Fin a) (u : V m) (c : K) :
    evalFrame l p q (update x i (u+c • q)) (update x i (u+c • q)) =
    evalFrame l p q (update x i u) (update x i u) +
    ι₂ c * evalFrame l p q (update x i u) (update x i q) := by
  have zero (y : Frame m a) : evalFrame l p q (update x i q) y = 0 := by
    change evalHigh l (cf y) (full p q (update x i q)) = 0
    apply AlternatingMap.map_eq_zero_of_eq _ _ (i := i.succ.succ) (j := (0 : Fin (a+1)).succ)
    · simp only [full, Fin.cons_succ, Fin.cons_zero, update_self]
    · exact fun e => Fin.succ_ne_zero i (Fin.succ_injective _ e)
  have left (y : Frame m a) :
      evalFrame l p q (update x i (u+c • q)) y = evalFrame l p q (update x i u) y := by
    obtain ⟨⟨ha,hs⟩,_⟩ := evalFrame_sep l p q i x y
    simp only at ha hs
    rw [ha, hs, zero, mul_zero, add_zero]
  obtain ⟨_,⟨ha,hs⟩⟩ := evalFrame_sep l p q i (update x i u) x
  simp only at ha hs
  rw [left, ha, hs]


/-! ## Incidence and evaluation in an intermediate plane -/

lemma extend_dimension (U : Submodule K (V m)) (r : ℕ)
    (lo : finrank K U ≤ r) (hi : r ≤ m) :
    ∃ P : Submodule K (V m), U ≤ P ∧ finrank K P = r := by
  induction r, lo using Nat.le_induction with
  | base => exact ⟨U, le_rfl, rfl⟩
  | succ r _ ih =>
    obtain ⟨P, hP, d⟩ := ih (by omega)
    obtain ⟨v, hv⟩ := P.exists_of_finrank_lt (by rw [d, finrank_pi, Fintype.card_fin]; omega)
    have hn : v ∉ P := by simpa using hv 1 one_ne_zero
    exact ⟨_, hP.trans le_sup_left, (Submodule.finrank_sup_span_singleton hn).trans (by rw [d])⟩

lemma plane_exists (h : a+1 ≤ m) (q : V m) (x : Frame m a) :
    ∃ P : Plane m a, q ∈ P.val ∧ Inside x P := by
  let w : Frame m (a+1) := Fin.cons q x
  have d : finrank K (Submodule.span K (Set.range w)) ≤ a+1 := by
    have e := finrank_range_le_card (R := K) w
    rw [Fintype.card_fin] at e
    exact e
  obtain ⟨U,hu,du⟩ := extend_dimension _ _ d h
  refine ⟨⟨U,du⟩,hu (Submodule.subset_span ⟨0,?_⟩),fun i => hu (Submodule.subset_span ⟨i.succ,?_⟩)⟩
  · simp [w]
  · simp [w]

def through (h : a+1 ≤ m) (q : V m) (x : Frame m a) : Plane m a :=
  (plane_exists h q x).choose
lemma through_spec (h : a+1 ≤ m) (q : V m) (x : Frame m a) :
    q ∈ (through h q x).val ∧ Inside x (through h q x) :=
  (plane_exists h q x).choose_spec

lemma span_inside {P : Plane m a} {q : V m} {x : Frame m a}
    (hq : q ∈ P.val) (hx : Inside x P) :
    Submodule.span K (Set.range (Fin.cons q x : Frame m (a+1))) ≤ P.val := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · exact hq
  · exact hx j

lemma tensor_independent {p q : V m} {x : Frame m a} (h : flagTensor p q x ≠ 0) :
    LinearIndependent K (full p q x) := by
  by_contra he
  apply h
  unfold flagTensor raw
  rw [AlternatingMap.map_linearDependent _ _ he]
  simp

lemma tail_independent {r : ℕ} {x : Frame m (r+1)} (h : LinearIndependent K x) :
    LinearIndependent K (Fin.tail x) := h.comp Fin.succ (Fin.succ_injective _)

lemma plane_unique {P Q : Plane m a} {p q : V m} {x : Frame m a}
    (h : flagTensor p q x ≠ 0) (hu : q ∈ P.val) (hx : Inside x P)
    (hv : q ∈ Q.val) (hy : Inside x Q) : P = Q := by
  have li : LinearIndependent K (Fin.cons q x : Frame m (a+1)) :=
    by simpa only [full, Fin.tail_cons] using tail_independent (tensor_independent h)
  have hd := finrank_span_eq_card li
  rw [Fintype.card_fin] at hd
  apply Subtype.ext
  exact (Submodule.eq_of_le_of_finrank_le (span_inside hu hx) (by rw [hd, P.property])).symm.trans
    (Submodule.eq_of_le_of_finrank_le (span_inside hv hy) (by rw [hd, Q.property]))

lemma adjacent_of_common {P Q : Plane m a} {x : Frame m a}
    (hne : P ≠ Q) (li : LinearIndependent K x) (hx : Inside x P) (hy : Inside x Q) :
    Adjacent P Q := by
  let U := P.val ⊓ Q.val
  have low : Submodule.span K (Set.range x) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨hx i,hy i⟩
  have hu := Submodule.finrank_mono low
  rw [finrank_span_eq_card li, Fintype.card_fin] at hu
  change finrank K U = a
  by_contra h
  have p : U = P.val := Submodule.eq_of_le_of_finrank_le inf_le_left (by rw [P.property]; omega)
  have q : U = Q.val := Submodule.eq_of_le_of_finrank_le inf_le_right (by rw [Q.property]; omega)
  exact hne (Subtype.ext (p.symm.trans q))

abbrev Family (m a : ℕ) := Plane m a → Dual ℂ (B m a)
def Compatible (l : Family m a) : Prop :=
  ∀ P Q, Adjacent P Q → ∀ z ∈ BPQ P Q, l P z = l Q z

def incidence (h : a+1 ≤ m) (l : Family m a) (p q : V m) (x : Frame m a) : ℂ :=
  l (through h q x) (flagTensor p q x)

variable {h : a+1 ≤ m} {l : Family m a}

lemma incidence_at (h : a+1 ≤ m) (l : Family m a) (p : V m)
    {q : V m} {x : Frame m a} {P : Plane m a} (hq : q ∈ P.val) (hx : Inside x P) :
    incidence h l p q x = l P (flagTensor p q x) := by
  by_cases e : flagTensor p q x = 0
  · simp [incidence, e]
  obtain ⟨hu,hv⟩ := through_spec h q x
  rw [incidence, plane_unique e hu hv hq hx]

lemma incidence_swap (h : a+1 ≤ m) (hl : Compatible l) (p q : V m) (x : Frame m a) :
    incidence h l q p x = -incidence h l p q x := by
  unfold incidence
  rw [flagTensor_swap, map_neg]
  by_cases e : flagTensor p q x = 0
  · simp [e]
  by_cases he : through h q x = through h p x
  · rw [he]
  obtain ⟨hq,hx⟩ := through_spec h q x
  obtain ⟨hp,hy⟩ := through_spec h p x
  have li : LinearIndependent K x := by
    simpa only [full, Fin.tail_cons] using tail_independent (tail_independent (tensor_independent e))
  rw [hl _ _ (adjacent_of_common he li hx hy) _ (Submodule.subset_span ⟨p,q,x,hq,hp,hx,hy,rfl⟩)]

lemma incidence_first (h : a+1 ≤ m) (l : Family m a) (q : V m) (x : Frame m a) :
    Lin ι₁ (fun p => incidence h l p q x) := evalFrame_first _ q x x

lemma swap_shared (p q : V m) (x : Frame m a) (i j : Fin a) :
    full p q (x ∘ Equiv.swap i j) = full p q x ∘ Equiv.swap i.succ.succ j.succ.succ := by
  funext k
  have n0 {n : ℕ} (v : Fin n) : (0 : Fin (n+1)) ≠ v.succ := Ne.symm (Fin.succ_ne_zero v)
  refine Fin.cases ?_ (fun r => ?_) k
  · simp only [Function.comp_apply, Equiv.swap_apply_def, n0, ↓reduceIte, full, Fin.cons_zero]
  refine Fin.cases ?_ (fun t => ?_) r
  · simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_inj, n0,
      ↓reduceIte, full, Fin.cons_succ, Fin.cons_zero]
  · simp only [Function.comp_apply, Equiv.swap_apply_def, Fin.succ_inj, full, Fin.cons_succ]
    split_ifs <;> rfl

lemma incidence_perm (h : a+1 ≤ m) (l : Family m a)
    (p q : V m) (x : Frame m a) {i j : Fin a} (ne : i ≠ j) :
    incidence h l p q (x ∘ Equiv.swap i j) = incidence h l p q x := by
  obtain ⟨hq,hx⟩ := through_spec h q x
  rw [incidence_at h l p hq (show Inside (x ∘ Equiv.swap i j) (through h q x) from
    fun k => hx _)]
  have e := swap_shared p q x i j
  simp only [incidence, flagTensor, raw, e, show cf (x ∘ Equiv.swap i j) =
    cf x ∘ Equiv.swap i j from rfl, AlternatingMap.map_swap _ _ ne,
    AlternatingMap.map_swap _ _ (show i.succ.succ ≠ j.succ.succ by simpa using ne)]
  rw [TensorProduct.tmul_neg]
  congr 2
  exact neg_neg (exteriorPower.ιMulti K (a+2) (full p q x) ⊗ₜ[K] exteriorPower.ιMulti K a (cf x))

lemma incidence_shear (h : a+1 ≤ m) (l : Family m a)
    (p q : V m) (x : Frame m a) (i : Fin a) (u : V m) :
    ∃ z : ℂ, ∀ c : K,
    incidence h l p q (update x i (u+c • q)) = incidence h l p q (update x i u) + ι₂ c * z := by
  let P := through h q (update x i u)
  obtain ⟨hq,hx⟩ := through_spec h q (update x i u)
  refine ⟨evalFrame (l P) p q (update x i u) (update x i q),fun c => ?_⟩
  have hv : Inside (update x i (u+c • q)) P := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [update_self]
      exact P.val.add_mem (by simpa using hx i) (P.val.smul_mem c hq)
    · simpa only [update_of_ne hj] using hx j
  rw [incidence_at h l p hq hv, incidence_at h l p hq hx]
  exact evalFrame_shear (l P) p q x i u c

lemma incidence_scale (h : a+1 ≤ m) (l : Family m a)
    (p q : V m) (x : Frame m a) (i : Fin a) (u : V m) (c : K) :
    incidence h l p q (update x i (c • u)) =
    ι₁ c * (ι₂ c * incidence h l p q (update x i u)) := by
  let P := through h q (update x i u)
  obtain ⟨hq,hx⟩ := through_spec h q (update x i u)
  have hv : Inside (update x i (c • u)) P := by
    intro j
    by_cases hj : j = i
    · subst j
      rw [update_self]
      exact P.val.smul_mem c (by simpa using hx i)
    · simpa only [update_of_ne hj] using hx j
  rw [incidence_at h l p hq hv, incidence_at h l p hq hx]
  have l₁ := (evalFrame_sep (l P) p q i x (update x i (c • u))).1.2 c u
  have l₂ := (evalFrame_sep (l P) p q i (update x i u) x).2.2 c u
  exact l₁.trans (congrArg (ι₁ c * ·) l₂)

lemma incidence_pencil (h : a+1 ≤ m) (l : Family m a)
    (p : V m) (x : Frame m a) (i : Fin a) (u q : V m) :
    incidence h l p q (update x i (u+q)) + incidence h l p q (update x i (u-q)) =
      2 * incidence h l p q (update x i u) := by
  obtain ⟨z,hz⟩ := incidence_shear h l p q x i u
  have hp := hz 1
  have hn := hz (-1)
  simp only [one_smul, neg_one_smul, map_neg, map_one, ← sub_eq_add_neg] at hp hn
  rw [hp,hn]
  ring

lemma incidence_second (h : a+1 ≤ m) (hl : Compatible l) (p : V m)
    (x : Frame m a) : Lin ι₁ (fun q => incidence h l p q x) := by
  have eq : (fun q => incidence h l p q x) = fun q => -1 * incidence h l q p x := by
    funext q; rw [incidence_swap h hl q p, neg_one_mul]
  rw [eq]
  exact (incidence_first h l p x).scale _

theorem incidence_fifth_difference (h : a+1 ≤ m) (hl : Compatible l)
    (p q : V m) (x : Frame m a) (i : Fin a) (w : V m) :
    (diff w)^[5] (fun u => incidence h l p q (update x i u)) = 0 :=
  fifth_forward_difference (fun u v => incidence h l p v (update x i u))
    (fun u => (incidence_second h hl p (update x i u)).1) (incidence_pencil h l p x i) q w

lemma incidence_quad (h : a+1 ≤ m) (hl : Compatible l)
    (p q : V m) (x : Frame m a) (i : Fin a) :
    Quad (fun u => incidence h l p q (update x i u)) := by
  constructor
  · intro u v
    refine frame_parallelogram (fun z r => incidence h l p r (update x i z))
      (fun z => (incidence_second h hl p _).1) (incidence_pencil h l p x i) ?_ ?_ u v q
    · intro z r
      simpa using incidence_scale h l p r x i z (-1)
    · intro z r
      simpa [map_ofNat, two_smul, show (4 : ℂ) = 2 * 2 by norm_num, mul_assoc] using
        incidence_scale h l p r x i z 2
  · intro u
    have e := incidence_scale h l p q x i u J
    rw [iota_J, iotaBar_J, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul] at e
    exact e


/-! ## The separated form is alternating in both frames -/

lemma diagonal_shear_zero (F : V m → V m → ℂ)
    (left : ∀ y, Lin ι₁ (fun x => F x y)) (right : ∀ x, Lin ι₂ (F x))
    (q u : V m) (z : ℂ)
    (d : ∀ c : K, F (u+c • q) (u+c • q) = F u u + ι₂ c * z) : F q u = 0 := by
  simp only [Lin] at left right
  have e (c : K) := d c
  simp only [fun x => (right x).1, fun x => (right x).2,
    fun y => (left y).1, fun y => (left y).2] at e
  have hp := e 1
  have hn := e (-1)
  have hi := e J
  simp only [map_one, map_neg, iota_J, iotaBar_J] at hp hn hi
  have hq : F q q = 0 := by linear_combination (hp + hn) / 2
  rw [hq] at hi hp
  apply mul_left_cancel₀ Complex.I_ne_zero
  linear_combination (hi + Complex.I * hp) / 2

structure Polarized (h : a+1 ≤ m) (l : Family m a) where
  g : V m → V m → PairFn m a
  sep : ∀ p q, Separate (g p q)
  diag : ∀ p q x, g p q x x = incidence h l p q x
  compat : Compatible l

def polarize (h : a+1 ≤ m) (hl : Compatible l) : Polarized h l where
  g p q := (separate_frames _ (incidence_quad h hl p q)).choose
  sep p q := (separate_frames _ (incidence_quad h hl p q)).choose_spec.1
  diag p q := (separate_frames _ (incidence_quad h hl p q)).choose_spec.2
  compat := hl

namespace Polarized
variable (A : Polarized h l)

lemma first (q : V m) (x y : Frame m a) : Lin ι₁ (fun p => A.g p q x y) := by
  constructor
  · intro p r
    have e := (A.sep (p+r) q).ext ((A.sep p q).add (A.sep r q)) (by
      intro u; simp only [A.diag]; exact (incidence_first h l q u).1 p r)
    exact congrFun (congrFun e x) y
  · intro c p
    have e := (A.sep (c • p) q).ext ((A.sep p q).scale (ι₁ c)) (by
      intro u; simp only [A.diag]; exact (incidence_first h l q u).2 c p)
    exact congrFun (congrFun e x) y

lemma swap (p q : V m) (x y : Frame m a) : A.g q p x y = -A.g p q x y := by
  have e := ((A.sep q p).add (A.sep p q)).zero (by
    intro u; simp only [A.diag, incidence_swap h A.compat p q, neg_add_cancel]) x y
  exact eq_neg_of_add_eq_zero_left e

lemma second (p : V m) (x y : Frame m a) : Lin ι₁ (fun q => A.g p q x y) := by
  have eq : (fun q => A.g p q x y) = fun q => -1 * A.g q p x y := by
    funext q; rw [A.swap q p, neg_one_mul]
  rw [eq]
  exact (A.first p x y).scale _

lemma repeat_second (p q : V m) (x y : Frame m a) (i : Fin a) (e : x i = q) :
    A.g p q x y = 0 := by
  apply (A.sep p q).zero_on (univ.erase i) (fun u _ => u i = q) _ _ x y e
  · intro j hj u v hu z
    rw [update_of_ne (mem_erase.mp hj).1.symm, hu]
  · intro u v hu agree
    have eu : update v i q = u := by
      funext j
      by_cases he : j = i
      · subst j; rw [update_self, hu]
      · rw [update_of_ne he, agree j (mem_erase.mpr ⟨he,mem_univ _⟩)]
    obtain ⟨z,hz⟩ := incidence_shear h l p q v i (v i)
    have E := diagonal_shear_zero (fun r t => A.g p q (update v i r) (update v i t))
      (fun t => (A.sep p q i v (update v i t)).1)
      (fun r => (A.sep p q i (update v i r) v).2)
      q (v i) z (by intro c; simp only [A.diag]; exact hz c)
    simpa only [eu, update_eq_self] using E

lemma perm (p q : V m) (x y : Frame m a) {i j : Fin a} (ne : i ≠ j) :
    A.g p q (x ∘ Equiv.swap i j) (y ∘ Equiv.swap i j) = A.g p q x y := by
  have e := ((A.sep p q).reindex (Equiv.swap i j)).ext (A.sep p q) (by
    intro u; simp only [A.diag, incidence_perm h l p q u ne])
  exact congrFun (congrFun e x) y

end Polarized

private theorem alt_of_head {r : ℕ}
    (M : MultilinearMap K (fun _ : Fin (r+1) => V m) ℂ)
    (head : ∀ X j, j ≠ 0 → X 0 = X j → M X = 0)
    (X : Frame m (r+1)) (i j : Fin (r+1)) (eq : X i = X j) (ne : i ≠ j) : M X = 0 := by
  by_cases hi : i = 0
  · subst i; exact head X j ne.symm eq
  by_cases hj : j = 0
  · subst j; exact head X i ne eq.symm
  have z (u : V m) : M (update (update X 0 u) j u) = 0 :=
    head _ j hj (by rw [update_self,update_of_ne (Ne.symm hj),update_self])
  have E := z (X 0 + X j)
  rw [M.map_update_add, update_comm (Ne.symm hj), update_comm (Ne.symm hj),
      M.map_update_add, M.map_update_add] at E
  have flip (u : V m) : M (update (update X j u) 0 u) = 0 := by
    rw [update_comm hj, z]
  have cross : M (update (update X j (X 0)) 0 (X j)) = 0 :=
    head _ i hi (by rw [update_self,update_of_ne hi,update_of_ne ne,eq])
  rw [flip, cross, flip, update_eq_self, update_eq_self] at E
  simpa using E

lemma full_tail (X : Frame m (a+2)) :
    full (X 0) (Fin.tail X 0) (Fin.tail (Fin.tail X)) = X := by
  unfold full
  rw [Fin.cons_self_tail, Fin.cons_self_tail]

lemma full_update_first (p q u : V m) (x : Frame m a) :
    update (full p q x) 0 u = full u q x := Fin.update_cons_zero _ _ _

lemma full_update_second (p q u : V m) (x : Frame m a) :
    update (full p q x) (Fin.succ (0 : Fin (a+1))) u = full p u x := by
  simp only [full, ← Fin.cons_update, Fin.update_cons_zero]

lemma full_update_shared (p q u : V m) (x : Frame m a) (i : Fin a) :
    update (full p q x) i.succ.succ u = full p q (update x i u) := by
  simp only [full, Fin.cons_update]

namespace Polarized
variable (A : Polarized h l)

def value (X : Frame m (a+2)) (y : Frame m a) : ℂ :=
  A.g (X 0) (Fin.tail X 0) (Fin.tail (Fin.tail X)) y

@[simp] lemma value_full (p q : V m) (x y : Frame m a) :
    A.value (full p q x) y = A.g p q x y := by
  simp only [value, full, Fin.cons_zero, Fin.tail_cons]

lemma linear_slot (X : Frame m (a+2)) (y : Frame m a) (i : Fin (a+2)) :
    Lin ι₁ (fun u => A.value (update X i u) y) := by
  obtain ⟨p,q,x,rfl⟩ : ∃ p q x, full p q x = X := ⟨_,_,_,full_tail X⟩
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [full_update_first, value_full]
    exact A.first q x y
  refine Fin.cases ?_ (fun k => ?_) j
  · simp only [full_update_second, value_full]
    exact A.second p x y
  · simp only [full_update_shared, value_full]
    exact (A.sep p q k x y).1

private def finD (r : ℕ) : DecidableEq (Fin r) := inferInstance

def multi (y : Frame m a) : MultilinearMap K (fun _ : Fin (a+2) => V m) ℂ where
  toFun X := A.value X y
  map_update_add' := by
    intro D X i u v
    have e : D = finD _ := Subsingleton.elim _ _
    subst D
    exact (A.linear_slot X y i).1 u v
  map_update_smul' := by
    intro D X i c u
    have e : D = finD _ := Subsingleton.elim _ _
    subst D
    exact (A.linear_slot X y i).2 c u

def high (y : Frame m a) : V m [⋀^Fin (a+2)]→ₗ[K] ℂ where
  toMultilinearMap := A.multi y
  map_eq_zero_of_eq' := by
    apply alt_of_head (A.multi y)
    intro X j hj eq
    obtain ⟨p,q,x,rfl⟩ : ∃ p q x, full p q x = X := ⟨_,_,_,full_tail X⟩
    change A.value (full p q x) y = 0
    rw [A.value_full]
    revert hj eq
    refine Fin.cases (by simp) (fun k => ?_) j
    refine Fin.cases ?_ (fun t => ?_) k
    · intro _ eq
      change p = q at eq
      subst q
      linear_combination A.swap p p x y / 2
    · intro _ eq
      change p = x t at eq
      rw [A.swap, A.repeat_second q p x y t eq.symm, neg_zero]

lemma low_zero (X : Frame m (a+2)) (y : Frame m a)
    (i j : Fin a) (eq : y i = y j) (ne : i ≠ j) : A.value X y = 0 := by
  obtain ⟨p,q,x,rfl⟩ : ∃ p q x, full p q x = X := ⟨_,_,_,full_tail X⟩
  have hy : y ∘ Equiv.swap i j = y := by
    funext k
    by_cases hi : k = i
    · subst k; simp [eq]
    by_cases hj : k = j
    · subst k; simp [eq]
    simp [Equiv.swap_apply_def, hi,hj]
  have ep := A.perm p q x y ne
  rw [hy] at ep
  have es := (A.high y).map_swap (full p q x)
    (show i.succ.succ ≠ j.succ.succ by simpa using ne)
  rw [← swap_shared] at es
  change A.value (full p q (x ∘ Equiv.swap i j)) y = -A.value (full p q x) y at es
  rw [A.value_full, A.value_full, ep] at es
  rw [A.value_full]
  linear_combination es / 2

lemma lower_slot (X : Frame m (a+2)) (y : Frame m a) (i : Fin a) :
    Lin ι₁ (fun u => A.value X (cf (update y i u))) := by
  have L : Lin ι₂ (fun u => A.value X (update (cf y) i u)) :=
    (A.sep _ _ i _ _).2
  have eb (c : K) : ι₂ (bar c) = ι₁ c := by rw [← iota_bar, bar_bar]
  simp only [Lin] at L ⊢
  constructor
  · intro u v
    simp only [cf_update, cv_add, L.1]
  · intro c u
    simp only [cf_update, cv_smul, L.2, eb]

def row (y : Frame m a) : (Wedge m (a+2) →ₗ[K] ℂ) := exteriorPower.alternatingMapLinearEquiv (A.high (cf y))

lemma row_apply (y : Frame m a) (X : Frame m (a+2)) :
    A.row y (exteriorPower.ιMulti K _ X) = A.value X (cf y) := by
  rw [row, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

def low : V m [⋀^Fin a]→ₗ[K] (Wedge m (a+2) →ₗ[K] ℂ) where
  toFun := A.row
  map_update_add' := by
    intro D y i u v
    have e : D = finD _ := Subsingleton.elim _ _
    subst D
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ _)
    intro X
    simp only [LinearMap.add_apply, A.row_apply]
    exact (A.lower_slot X y i).1 u v
  map_update_smul' := by
    intro D y i c u
    have e : D = finD _ := Subsingleton.elim _ _
    subst D
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ _)
    intro X
    simp only [LinearMap.smul_apply, A.row_apply, iota_smul]
    exact (A.lower_slot X y i).2 c u
  map_eq_zero_of_eq' := by
    intro y i j eq ne
    apply LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ _)
    intro X
    rw [LinearMap.zero_apply, A.row_apply]
    exact A.low_zero X _ i j (congrArg cv eq) ne

/-- The extension is a polynomial on *all* pairs of frames, represented by
an alternating form in each frame. -/
def functional : Dual ℂ (B m a) :=
  LinearMap.liftBaseChange ℂ
    (TensorProduct.lift (exteriorPower.alternatingMapLinearEquiv A.low).flip)

lemma functional_raw (X : Frame m (a+2)) (Y : Frame m a) :
    A.functional (raw X Y) = A.value X (cf Y) := by
  rw [functional, raw, LinearMap.liftBaseChange_tmul, one_smul, TensorProduct.lift.tmul,
    LinearMap.flip_apply, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact A.row_apply Y X

lemma functional_flag (p q : V m) (x : Frame m a) :
    A.functional (flagTensor p q x) = incidence h l p q x := by
  rw [flagTensor, A.functional_raw, cf_cf, value_full, A.diag]

lemma functional_atPlane (P : Plane m a) (z : B m a) (hz : z ∈ BP P) :
    A.functional z = l P z := by
  have le : BP P ≤ LinearMap.ker (A.functional - l P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,q,x,hq,hx,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero,
      A.functional_flag, incidence_at h l p hq hx]
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (le hz))

end Polarized

/-- Independent decomposable frames span the scalar-extended tensor product. -/
lemma raw_ext (f g : Dual ℂ (B m a))
    (eq : ∀ X Y, f (raw X Y) = g (raw X Y)) : f = g := by
  apply (LinearMap.liftBaseChangeEquiv ℂ).symm.injective
  apply TensorProduct.ext
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ _)
  intro X
  apply LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ _)
  intro Y
  exact eq X Y

/-- The conjugate diagonal of incident frames already determines the form. -/
lemma flag_ext (f g : Dual ℂ (B m a))
    (eq : ∀ p q x, f (flagTensor p q x) = g (flagTensor p q x)) : f = g := by
  apply raw_ext
  intro X Y
  obtain ⟨p,q,x,rfl⟩ : ∃ p q x, full p q x = X := ⟨_,_,_,full_tail X⟩
  have e := (evalFrame_sep f p q).ext (evalFrame_sep g p q) (eq p q)
  have E := congrFun (congrFun e x) (cf Y)
  simpa only [evalFrame, cf_cf] using E

def rankDropCodim (m r : ℕ) := m - r + 1

/-- Frame extension in the codimension ≥ 2 range of §3. Instead of
removing a denominator, polarization constructs the extension everywhere,
including the rank-drop loci. Its values are alternating multilinear in the
two independent matrices, and it recovers *every* prescribed local value. -/
theorem codimension_two_frame_extension (hm : a+3 ≤ m) (hl : Compatible l) :
    2 ≤ rankDropCodim m (a+2) ∧ 2 ≤ rankDropCodim m a ∧
    ∃! f : Dual ℂ (B m a), ∀ P, ∀ z ∈ BP P, f z = l P z := by
  have ha : a+1 ≤ m := by omega
  refine ⟨by unfold rankDropCodim; omega, by unfold rankDropCodim; omega,
    (polarize ha hl).functional, (polarize ha hl).functional_atPlane, ?_⟩
  intro g hg
  apply flag_ext
  intro p q x
  obtain ⟨P,hq,hx⟩ := plane_exists ha q x
  exact (hg P _ (flagTensor_mem p hq hx)).trans
    ((polarize ha hl).functional_atPlane P _ (flagTensor_mem p hq hx)).symm

theorem total_surjective (ha : a+1 ≤ m) : Surjective (total m a) := by
  intro z
  change z ∈ LinearMap.range (total m a)
  by_contra hz
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hz
  have f0 : f = 0 := by
    apply flag_ext
    intro p q x
    obtain ⟨P,hq,hx⟩ := plane_exists ha q x
    exact LinearMap.mem_ker.mp (hker ⟨atPlane P ⟨_,flagTensor_mem p hq hx⟩, total_atPlane _ _⟩)
  exact hf (by rw [f0,LinearMap.zero_apply])

/-! ## Algebraic duality, with no finiteness assumption on the index set -/

theorem dual_descent (hm : a+3 ≤ m) (t : Dual ℂ (Vertices m a))
    (ht : LinearMap.range (boundary m a) ≤ LinearMap.ker t) :
    ∃ f : Dual ℂ (B m a), t = f.comp (total m a) := by
  choose l hl using (fun P : Plane m a => LinearMap.exists_extend (t.comp (atPlane P)))
  have loc (P : Plane m a) (z : BP P) : l P z.val = t (atPlane P z) :=
    LinearMap.congr_fun (hl P) z
  have onEdge (e : Edge m a) (z : BPQ e.src e.dst) : l e.src z.val = l e.dst z.val := by
    have hz : side e z ∈ LinearMap.range (boundary m a) := ⟨_,boundary_single e z⟩
    have E := LinearMap.mem_ker.mp (ht hz)
    change t (atPlane e.src ⟨z.val,BPQ_left _ _ z.property⟩ -
      atPlane e.dst ⟨z.val,BPQ_right _ _ z.property⟩) = 0 at E
    rw [map_sub, ← loc, ← loc, sub_eq_zero] at E
    exact E
  have compatible : Compatible l := by
    intro P Q hPQ z hz
    rcases trichotomous_of WellOrderingRel P Q with e | e | e
    · exact onEdge ⟨P,Q,hPQ,e⟩ ⟨z,hz⟩
    · rw [e]
    · have hQP : Adjacent Q P := by unfold Adjacent; rw [inf_comm]; exact hPQ
      exact (onEdge ⟨Q,P,hQP,e⟩ ⟨z,BPQ_flip _ _ hz⟩).symm
  obtain ⟨f,hf,_⟩ := (codimension_two_frame_extension hm compatible).2.2
  refine ⟨f,DirectSum.linearMap_ext ℂ fun P => ?_⟩
  apply LinearMap.ext
  intro z
  change t (atPlane P z) = f (total m a (atPlane P z))
  rw [total_atPlane, hf P _ z.property, loc]

theorem ker_total_eq_range_boundary (hm : a+3 ≤ m) :
    LinearMap.ker (total m a) = LinearMap.range (boundary m a) := by
  apply le_antisymm
  · intro z hz
    by_contra hn
    obtain ⟨t,ht,hk⟩ := Submodule.exists_le_ker_of_notMem
      (K := ℂ) (V := Vertices m a) (p := LinearMap.range (boundary m a)) (v := z) hn
    obtain ⟨f,rfl⟩ := dual_descent hm t hk
    exact ht (by rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hz, map_zero])
  · rintro _ ⟨z,rfl⟩
    exact LinearMap.mem_ker.mpr (LinearMap.congr_fun (total_boundary m a) z)

/-- Paper F, Theorem 3.1. With a = n − 1, the adjacent-pair line goes to
the two vertex spaces with opposite signs. The sum has kernel precisely
this image, and maps onto the (n + 1, n − 1) exterior tensor space.
Both source and middle term are algebraic direct sums. -/
theorem theorem_3_1_exact_sequence (m n : ℕ) (hn : 2 ≤ n) (hm : n ≤ m - 2) :
    LinearMap.ker (total m (n-1)) = LinearMap.range (boundary m (n-1)) ∧
    Surjective (total m (n-1)) :=
  ⟨ker_total_eq_range_boundary (by omega), total_surjective (by omega)⟩

theorem exact_sequence_4_2 :
    LinearMap.ker (total 4 1) = LinearMap.range (boundary 4 1) ∧ Surjective (total 4 1) :=
  theorem_3_1_exact_sequence 4 2 (by decide) (by decide)

/-! ## The block chart and the rank-drop loci -/

namespace FlagChart
variable {r : ℕ} (b : Basis (Fin a ⊕ Fin 2 ⊕ Fin r) K (V m))
    (X : Matrix (Fin 2) (Fin a) K) (Y : Matrix (Fin r) (Fin 2) K)
    (Z : Matrix (Fin r) (Fin a) K)

/-- First block of columns, with blocks I, X, Z from top to bottom. -/
def lower : Frame m a := fun i =>
  b (.inl i) + (∑ j, X j i • b (.inr (.inl j))) + ∑ k, Z k i • b (.inr (.inr k))

/-- Second block, with blocks 0, I, Y. -/
def middle (j : Fin 2) : V m := b (.inr (.inl j)) + ∑ k, Y k j • b (.inr (.inr k))

def upper : Frame m (a+2) := full (middle b Y 0) (middle b Y 1) (lower b X Z)

lemma lower_coord (i j : Fin a) :
    b.coord (.inl i) (lower b X Z j) = if j = i then 1 else 0 := by
  simp [lower, map_sum, Basis.coord_apply, Finsupp.single_apply]

lemma middle_coord (i j : Fin 2) :
    b.coord (.inr (.inl i)) (middle b Y j) = if j = i then 1 else 0 := by
  simp [middle, map_sum, Basis.coord_apply, Finsupp.single_apply]

lemma middle_top (i : Fin a) (j : Fin 2) :
    b.coord (.inl i) (middle b Y j) = 0 := by
  simp [middle, map_sum, Basis.coord_apply]

theorem upper_independent : LinearIndependent K (upper b X Y Z) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  simp only [upper, full, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hc
  have h (i : Fin a) : c i.succ.succ = 0 := by
    have e := congrArg (b.coord (.inl i)) hc
    simp only [map_add, map_smul, map_sum, middle_top, lower_coord, map_zero] at e
    simpa using e
  simp only [h, zero_smul, sum_const_zero, add_zero] at hc
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · have e := congrArg (b.coord (.inr (.inl 0))) hc
    simp only [map_add, map_smul, middle_coord, map_zero] at e
    simpa using e
  refine Fin.cases ?_ h j
  have e := congrArg (b.coord (.inr (.inl 1))) hc
  simp only [map_add, map_smul, middle_coord, map_zero] at e
  simpa using e

def flag : Flag m a where
  L := Submodule.span K (Set.range (lower b X Z))
  H := Submodule.span K (Set.range (upper b X Y Z))
  inc := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨i.succ.succ,rfl⟩
  low := by
    have li : LinearIndependent K (lower b X Z) := by
      simpa only [upper, full, Fin.tail_cons] using
        tail_independent (tail_independent (upper_independent b X Y Z))
    rw [finrank_span_eq_card li,Fintype.card_fin]
  high := by rw [finrank_span_eq_card (upper_independent b X Y Z),Fintype.card_fin]

/-- Restrict the full-frame equation to a bottom-block variation. -/
theorem bottom_difference (h : a+1 ≤ m) (hl : Compatible l) (i : Fin a)
    (k : Fin r) (t : K) :
    (diff (t • b (.inr (.inr k))))^[5]
      (fun u => incidence h l (middle b Y 0) (middle b Y 1) (update (lower b X Z) i u)) = 0 :=
  incidence_fifth_difference h hl _ _ _ _ _

end FlagChart

/-- One chart of the rank-drop locus. Delete column i, then specify
the r coefficients expressing it in the remaining r columns. -/
def dependentChart {r : ℕ} (i : Fin (r+1)) (U : Frame m r) (c : Fin r → K) :
    Frame m (r+1) := i.insertNth (∑ j, c j • U j) U

lemma rank_drop_iff {r : ℕ} (X : Frame m (r+1)) :
    ¬ LinearIndependent K X ↔ ∃ i U c, X = dependentChart i U c := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    push Not
    rintro ⟨c,hc,i,hi⟩
    rw [Fin.sum_univ_succAbove _ i] at hc
    refine ⟨i, X ∘ i.succAbove, fun j => -(c i)⁻¹ * c (i.succAbove j), ?_⟩
    have eq : (∑ j, (-(c i)⁻¹ * c (i.succAbove j)) • X (i.succAbove j)) = X i := by
      simp only [mul_smul, ← Finset.smul_sum]
      rw [eq_neg_of_add_eq_zero_right hc, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hi]
    unfold dependentChart
    simp only [Function.comp_apply, eq]
    exact (Fin.insertNth_self_removeNth i X).symm
  · rintro ⟨i,U,c,rfl⟩ h
    let d : Fin (r+1) → K := i.insertNth (-1) c
    have e : ∑ j, d j • dependentChart i U c j = 0 := by
      rw [Fin.sum_univ_succAbove _ i]
      simp [d, dependentChart]
    have h0 := Fintype.linearIndependent_iff.mp h d e i
    simp [d] at h0

lemma dependentChart_injective {r : ℕ} (i : Fin (r+1)) (U : Frame m r)
    (li : LinearIndependent K U) : Injective (dependentChart i U) := by
  intro c d eq
  have e := congrFun eq i
  simp only [dependentChart, Fin.insertNth_apply_same] at e
  have ez : ∑ j, (c j - d j) • U j = 0 := by
    simp only [sub_smul, sum_sub_distrib, e, sub_self]
  exact funext fun j => sub_eq_zero.mp (Fintype.linearIndependent_iff.mp li _ ez j)

/-- The parameter space of each rank-drop chart loses m − r coordinates,
at least two for frames of length r+1 strictly smaller than m. -/
theorem rank_drop_parameter_count {r : ℕ} (hr : r+2 ≤ m) :
    finrank K (Frame m r × (Fin r → K)) + rankDropCodim m (r+1) =
      finrank K (Frame m (r+1)) ∧ 2 ≤ rankDropCodim m (r+1) := by
  simp only [Frame, V, finrank_prod, finrank_pi_fintype, Fintype.card_fin,
    finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, rankDropCodim]
  constructor
  · rw [Nat.add_mul, one_mul]
    omega
  · omega

theorem raw_rank_drop (X : Frame m (a+2)) (Y : Frame m a)
    (bad : ¬LinearIndependent K X ∨ ¬LinearIndependent K Y) : raw X Y = 0 := by
  unfold raw
  rcases bad with hx | hy
  · rw [AlternatingMap.map_linearDependent _ _ hx]
    simp
  · rw [AlternatingMap.map_linearDependent _ _ hy]
    simp

/-! ## Coordinates and an explicit edge in dimension four -/

theorem ambient_dimension (m a : ℕ) :
    finrank ℂ (B m a) = m.choose (a+2) * m.choose a := by
  unfold B Wedge V
  rw [finrank_baseChange, finrank_tensorProduct, exteriorPower.finrank_eq,
    exteriorPower.finrank_eq, finrank_pi, Fintype.card_fin]

theorem dimension_4_2 : finrank ℂ (B 4 1) = 16 := by
  rw [ambient_dimension]
  decide

/-- A pair of covolumes testing the contravariant and conjugate slots. -/
def tensorTest (s : Fin (a+2) → Dual K (V m)) (t : Fin a → Dual K (V m)) :
    Dual ℂ (B m a) :=
  LinearMap.liftBaseChange ℂ ((Algebra.linearMap K ℂ).comp ((LinearMap.mul' K K).comp
    (TensorProduct.map (exteriorPower.alternatingMapToDual K _ _ s)
      (exteriorPower.alternatingMapToDual K _ _ t))))

theorem tensorTest_raw (s : Fin (a+2) → Dual K (V m)) (t : Fin a → Dual K (V m))
    (X : Frame m (a+2)) (Y : Frame m a) :
    tensorTest s t (raw X Y) =
    ι₁ ((Matrix.of fun i j => s j (X i)).det * (Matrix.of fun i j => t j (Y i)).det) := by
  simp only [tensorTest, raw, LinearMap.liftBaseChange_tmul, one_smul,
    LinearMap.comp_apply, TensorProduct.map_tmul, exteriorPower.alternatingMapToDual_apply_ιMulti]
  rfl

def axis (i : Fin 4) : V 4 := Pi.single i 1
def shared42 : Frame 4 1 := fun _ => axis 2
def tensor42 : B 4 1 := flagTensor (axis 0) (axis 1) shared42
def P42 : Plane 4 1 := through (by decide) (axis 1) shared42
def Q42 : Plane 4 1 := through (by decide) (axis 0) shared42

lemma tensor42_ne_zero : tensor42 ≠ 0 := by
  let s : Fin 3 → Dual K (V 4) := fun j => LinearMap.proj j.castSucc
  let t : Fin 1 → Dual K (V 4) := fun _ => LinearMap.proj 2
  have es : (Matrix.of fun i j => s j (full (axis 0) (axis 1) shared42 i)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [s, axis] <;> rfl
  have et : (Matrix.of fun i j => t j (cf shared42 i)) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [t, cf, cv, shared42, axis]
  have test : tensorTest s t tensor42 = 1 := by
    rw [tensor42, flagTensor, tensorTest_raw, es, et, Matrix.det_one, Matrix.det_one, one_mul, map_one]
  intro h0
  rw [h0,map_zero] at test
  exact zero_ne_one test

theorem edge_of_nonzero {p q : V m} {x : Frame m a} {P Q : Plane m a}
    (nz : flagTensor p q x ≠ 0) (hq : q ∈ P.val) (hx : Inside x P)
    (hp : p ∈ Q.val) (hy : Inside x Q) :
    Adjacent P Q ∧ flagTensor p q x ∈ BPQ P Q := by
  have li := tensor_independent nz
  refine ⟨adjacent_of_common ?_ ?_ hx hy, Submodule.subset_span ⟨p,q,x,hq,hp,hx,hy,rfl⟩⟩
  · rintro rfl
    have le : Submodule.span K (Set.range (full p q x)) ≤ P.val := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hp
      refine Fin.cases ?_ (fun k => ?_) j
      · exact hq
      · exact hx k
    have d := Submodule.finrank_mono le
    rw [P.property, finrank_span_eq_card li, Fintype.card_fin] at d
    omega
  · simpa only [full, Fin.tail_cons] using tail_independent (tail_independent li)

/-- P = ⟨e₁,e₂⟩ and Q = ⟨e₀,e₂⟩ share the line ⟨e₂⟩. -/
theorem witness_4_2 : Adjacent P42 Q42 ∧ tensor42 ∈ BPQ P42 Q42 ∧ tensor42 ≠ 0 := by
  obtain ⟨hq,hx⟩ := through_spec (m := 4) (a := 1) (by decide) (axis 1) shared42
  obtain ⟨hp,hy⟩ := through_spec (m := 4) (a := 1) (by decide) (axis 0) shared42
  obtain ⟨he,ht⟩ := edge_of_nonzero (P := P42) (Q := Q42) (x := shared42)
    (p := axis 0) (q := axis 1) tensor42_ne_zero hq hx hp hy
  exact ⟨he,ht,tensor42_ne_zero⟩

/-! ## Change of frame and the intrinsic edge line -/

def frameSpan {r : ℕ} (X : Frame m r) := Submodule.span K (Set.range X)

lemma wedge_multiple {r : ℕ} (X Y : Frame m r) (hy : ∀ i, Y i ∈ frameSpan X) :
    ∃ c : K, c • exteriorPower.ιMulti K r X = exteriorPower.ιMulti K r Y := by
  apply Submodule.mem_span_singleton.mp
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let b := Pi.basisFun K (Fin r)
  let D := b.constr K X
  have hD : LinearMap.range D = frameSpan X := b.constr_range K
  have hm (i : Fin r) : Y i ∈ LinearMap.range D := by rw [hD]; exact hy i
  choose Z hZ using (fun i => show ∃ z, D z = Y i from hm i)
  let A := (f.compAlternatingMap (exteriorPower.ιMulti K r)).compLinearMap D
  have zero : A = 0 := by
    apply (AlternatingMap.map_basis_eq_zero_iff b A).mp
    change f (exteriorPower.ιMulti K r (D ∘ b)) = 0
    have e : D ∘ b = X := funext fun i => b.constr_basis K X i
    rw [e]
    exact LinearMap.mem_ker.mp (hker (Submodule.subset_span (Set.mem_singleton _)))
  have e : D ∘ Z = Y := funext hZ
  apply hf
  rw [← e]
  change A Z = 0
  rw [zero]
  rfl

lemma cv_mem_span {r : ℕ} {X : Frame m r} {v : V m} (hv : v ∈ frameSpan X) :
    cv v ∈ frameSpan (cf X) := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,rfl⟩ := h
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero =>
    rw [show cv (0 : V m) = 0 by funext j; simp [cv]]
    exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [cv_add]; exact Submodule.add_mem _ hu hv
  | smul c u _ hu => rw [cv_smul]; exact Submodule.smul_mem _ _ hu

lemma raw_multiple (X U : Frame m (a+2)) (Y W : Frame m a)
    (hu : ∀ i, U i ∈ frameSpan X) (hw : ∀ i, W i ∈ frameSpan Y) :
    raw U (cf W) ∈ Submodule.span ℂ {raw X (cf Y)} := by
  obtain ⟨c,hc⟩ := wedge_multiple X U hu
  obtain ⟨d,hd⟩ := wedge_multiple (cf Y) (cf W) (fun i => cv_mem_span (hw i))
  apply Submodule.mem_span_singleton.mpr
  refine ⟨ι₁ (c*d), ?_⟩
  unfold raw
  rw [← hc, ← hd, TensorProduct.smul_tmul_smul, ← TensorProduct.smul_tmul,
    TensorProduct.smul_tmul', iota_smul, smul_eq_mul, mul_one]

/-- The intrinsic line of the flag, without choosing transverse vectors. -/
def flagLine (F : Flag m a) : Submodule ℂ (B m a) :=
  Submodule.span ℂ {z | ∃ (X : Frame m (a+2)) (Y : Frame m a),
    (∀ i, X i ∈ F.H) ∧ (∀ i, Y i ∈ F.L) ∧ z = raw X (cf Y)}

lemma frame_duals {r : ℕ} {X : Frame m r} (li : LinearIndependent K X) :
    ∃ s : Fin r → Dual K (V m), (Matrix.of fun i j => s j (X i)) = 1 := by
  let b := Basis.span li
  choose s hs using (fun i => (b.coord i).exists_extend)
  refine ⟨s,?_⟩
  ext i j
  have e := LinearMap.congr_fun (hs j) (b i)
  have ex : (b i).val = X i := by simp [b,Basis.span_apply]
  rw [LinearMap.comp_apply, Submodule.subtype_apply, ex] at e
  rw [Matrix.of_apply, e, Basis.coord_apply, Basis.repr_self_apply, Matrix.one_apply]

lemma raw_ne_zero {X : Frame m (a+2)} {Y : Frame m a} (hx : LinearIndependent K X)
    (hy : LinearIndependent K Y) : raw X Y ≠ 0 := by
  obtain ⟨s,hs⟩ := frame_duals hx
  obtain ⟨t,ht⟩ := frame_duals hy
  intro hn
  have e := tensorTest_raw s t X Y
  rw [hn, map_zero, hs, ht, Matrix.det_one, Matrix.det_one, one_mul, map_one] at e
  exact zero_ne_one e

lemma cf_independent {r : ℕ} {X : Frame m r} (li : LinearIndependent K X) :
    LinearIndependent K (cf X) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have ez : ∑ j, bar (c j) • X j = 0 := by
    funext k
    have e := congrArg bar (congrFun hc k)
    simpa [Finset.sum_apply, cf, cv] using e
  exact bar.injective (by rw [map_zero]; exact Fintype.linearIndependent_iff.mp li _ ez i)

lemma span_of_frame {r : ℕ} {U : Submodule K (V m)} {X : Frame m r}
    (hu : finrank K U = r) (hx : ∀ i, X i ∈ U) (li : LinearIndependent K X) : frameSpan X = U := by
  apply Submodule.eq_of_le_of_finrank_le
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hx i
  · rw [hu, frameSpan, finrank_span_eq_card li, Fintype.card_fin]

lemma exists_outside {U W : Submodule K (V m)} (h : finrank K U < finrank K W) :
    ∃ p ∈ W, p ∉ U := by
  by_contra! hn
  exact h.not_ge (Submodule.finrank_mono (show W ≤ U from fun p hp => hn p hp))

lemma adapted_frame {P Q : Plane m a} (adj : Adjacent P Q) :
    ∃ (p q : V m) (x : Frame m a), q ∈ P.val ∧ p ∈ Q.val ∧ Inside x P ∧ Inside x Q ∧
      LinearIndependent K (full p q x) := by
  let L := P.val ⊓ Q.val
  have dl : finrank K L = a := adj
  let b := finBasisOfFinrankEq K L dl
  let x : Frame m a := L.subtype ∘ b
  have li : LinearIndependent K x := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have hx (i : Fin a) : x i ∈ L := (b i).property
  have hxP : Inside x P := fun i => (hx i).1
  have hxQ : Inside x Q := fun i => (hx i).2
  obtain ⟨q,hq,hqn⟩ := exists_outside (U := L) (W := P.val) (by rw [dl,P.property]; omega)
  obtain ⟨p,hp,hpn⟩ := exists_outside (U := L) (W := Q.val) (by rw [dl,Q.property]; omega)
  refine ⟨p,q,x,hq,hp,hxP,hxQ,linearIndependent_finCons.mpr
    ⟨linearIndependent_finCons.mpr ⟨li,?_⟩,fun he => hpn ⟨span_inside hq hxP he,hp⟩⟩⟩
  exact fun hq' => hqn ((span_of_frame dl hx li) ▸ (show q ∈ frameSpan x from hq'))

lemma full_mem_sup {P Q : Plane m a} {p q : V m} {x : Frame m a} (hq : q ∈ P.val)
    (hp : p ∈ Q.val) (hx : Inside x P) : ∀ i, full p q x i ∈ P.val ⊔ Q.val := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Submodule.mem_sup_right hp
  refine Fin.cases ?_ (fun k => ?_) j
  · exact Submodule.mem_sup_left hq
  · exact Submodule.mem_sup_left (hx k)

theorem BPQ_flagLine {P Q : Plane m a} (adj : Adjacent P Q) :
    BPQ P Q = flagLine (adjacentFlag P Q adj) ∧ finrank ℂ (BPQ P Q) = 1 := by
  let F := adjacentFlag P Q adj
  obtain ⟨p,q,x,hq,hp,hx,hy,li⟩ := adapted_frame adj
  have lx : LinearIndependent K x := by
    simpa only [full, Fin.tail_cons] using tail_independent (tail_independent li)
  have high := span_of_frame F.high (full_mem_sup hq hp hx) li
  have low := span_of_frame F.low (X := x) (fun i => ⟨hx i,hy i⟩) lx
  have upper : BPQ P Q ≤ flagLine F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,w,hv,hu,hw,hw',rfl⟩
    exact Submodule.subset_span ⟨full u v w,w,full_mem_sup hv hu hw,fun i => ⟨hw i,hw' i⟩,rfl⟩
  have mid : flagLine F ≤ Submodule.span ℂ {flagTensor p q x} := by
    apply Submodule.span_le.mpr
    rintro _ ⟨U,W,hU,hW,rfl⟩
    exact raw_multiple (full p q x) U x W (by rw [high]; exact hU) (by rw [low]; exact hW)
  have lower : Submodule.span ℂ {flagTensor p q x} ≤ BPQ P Q :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨p,q,x,hq,hp,hx,hy,rfl⟩))
  refine ⟨le_antisymm upper (mid.trans lower),?_⟩
  rw [le_antisymm (upper.trans mid) lower]
  exact finrank_span_singleton (raw_ne_zero li (cf_independent lx))

/-- The vertex space in independent frames. The a+1 columns of the
holomorphic determinant of P and the a columns of the conjugate exterior
power can be chosen independently. -/
def normalSpace (P : Plane m a) : Submodule ℂ (B m a) :=
  Submodule.span ℂ {z | ∃ (p : V m) (U : Frame m (a+1)) (Y : Frame m a),
    (∀ j, U j ∈ P.val) ∧ Inside Y P ∧ z = raw (Fin.cons p U) (cf Y)}

/-- The flags through P span the entire normal tensor space of §2. -/
theorem BP_normalSpace (P : Plane m a) : BP P = normalSpace P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,q,x,hq,hx,rfl⟩
    refine Submodule.subset_span ⟨p,Fin.cons q x,x,?_,hx,rfl⟩
    intro i
    exact Fin.cases hq (fun j => hx j) i
  · apply Submodule.span_le.mpr
    rintro _ ⟨p,U,Y,hU,hY,rfl⟩
    by_cases li : LinearIndependent K Y
    · obtain ⟨q,hq,hqn⟩ := exists_outside (U := frameSpan Y) (W := P.val) (by
        rw [frameSpan,finrank_span_eq_card li,Fintype.card_fin,P.property]; omega)
      have eq : frameSpan (Fin.cons q Y : Frame m (a+1)) = P.val :=
        span_of_frame P.property (fun j => Fin.cases hq (fun i => hY i) j)
          (linearIndependent_finCons.mpr ⟨li,hqn⟩)
      have sub : P.val ≤ frameSpan (full p q Y) := by
        rw [← eq]
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        exact Submodule.subset_span ⟨i.succ,rfl⟩
      have mem : ∀ j, (Fin.cons p U : Frame m (a+2)) j ∈ frameSpan (full p q Y) := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · exact Submodule.subset_span ⟨0,rfl⟩
        · exact sub (hU i)
      have le : Submodule.span ℂ {flagTensor p q Y} ≤ BP P :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (flagTensor_mem p hq hY))
      exact le (raw_multiple _ _ Y Y mem (fun i => Submodule.subset_span ⟨i,rfl⟩))
    · have dep : ¬ LinearIndependent K (cf Y) := fun h => li (by simpa using cf_independent h)
      rw [raw_rank_drop _ _ (Or.inr dep)]
      exact Submodule.zero_mem _

/-- Finite transfers for a given list of normal tensors. The edge list
may involve vertices outside the support of the original list. -/
theorem finite_edge_solution (hm : a+3 ≤ m) (z : Vertices m a)
    (hz : total m a z = 0) : ∃ t : Edges m a, boundary m a t = z := by
  change z ∈ LinearMap.range (boundary m a)
  rw [← ker_total_eq_range_boundary hm]
  exact LinearMap.mem_ker.mpr hz

end Proofs.WeilObstructions.WO_A1
