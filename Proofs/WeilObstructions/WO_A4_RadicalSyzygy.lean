import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.VecNotation

/-!
# Weil cycles and first-order obstructions, Theorem 6.1

Rows and columns use zero-based indices. The names x₁, ..., x₈ and P, Q, R, D
use the paper's numbering. The entries of the arrays are points of E.
The polynomial ring describes the local additive parameters at a point.
We omit the nonvanishing factors, which are units in the local ring.

* `radical_regular_sequence` and `rowIdeal_decomposition` treat all points.
* `flat_lift_coefficients` and `syzygy_iff` give the local constraint.
* `Layout.y_divisors` and `pole_locus_combinatorics` control the possible poles.
* `residue_zero` takes constancy on D as input from the global sections
  calculation. The cohomology of E and the translated Weil cycle belong to WO-G2.
-/

noncomputable section

namespace Proofs.WeilObstructions.WO_A4

open MvPolynomial

abbrev Row := Fin 4
abbrev Col := Fin 8
abbrev Poly (K : Type*) [CommSemiring K] := MvPolynomial Col K
abbrev Block := Finset Col

section Monomials

variable (K : Type*) [Field K]

def equation (b : Block) : Poly K := ∏ i ∈ b, X i

def rowIdeal (L : List Block) : Ideal (Poly K) := Ideal.ofList (L.map (equation K))

def face (s : Block) : Ideal (Poly K) := Ideal.span (X '' (s : Set Col))

/-- Restriction to the plane on which exactly the parameters in s are fixed. -/
def restrict (s : Block) : Poly K →+* Poly K :=
  eval₂Hom C (fun i => if i ∈ s then 0 else X i)

@[simp] theorem restrict_X (s : Block) (i : Col) :
    restrict K s (X i) = if i ∈ s then 0 else X i := by simp [restrict]

theorem face_eq_ker (s : Block) : face K s = RingHom.ker (restrict K s) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact RingHom.mem_ker.mpr (by simp [show i ∈ s from hi])
  · let q := Ideal.Quotient.mk (face K s)
    have e : q.comp (restrict K s) = q := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [restrict]
      · intro i
        rw [RingHom.comp_apply, restrict_X]
        split
        next hi =>
          rw [map_zero]
          exact (Ideal.Quotient.eq_zero_iff_mem.mpr
            (show (X i : Poly K) ∈ face K s from Ideal.subset_span ⟨i, hi, rfl⟩)).symm
        next => rfl
    intro p hp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q p = 0
    rw [← e, RingHom.comp_apply, RingHom.mem_ker.mp hp, map_zero]

theorem face_prime (s : Block) : (face K s).IsPrime := by
  rw [face_eq_ker]
  exact RingHom.ker_isPrime _

private def expVec (b : Block) : Col →₀ ℕ := Finsupp.indicator b (fun _ _ => 1)

private theorem equation_eq (b : Block) : equation K b = monomial (expVec b) 1 := by
  simpa [equation, expVec] using
    (prod_X_pow (R := K) (fun _ : Col => 1) b)

/-- Each term must contain all the factors of some row. -/
theorem mem_rowIdeal (L : List Block) (p : Poly K) :
    p ∈ rowIdeal K L ↔ ∀ m ∈ p.support, ∃ b ∈ L, ∀ i ∈ b, m i ≠ 0 := by
  have eq : {p : Poly K | p ∈ L.map (equation K)} =
      (fun m => monomial m (1 : K)) '' (expVec '' {b | b ∈ L}) := by
    ext p
    simp [Set.image_image, equation_eq]
  unfold rowIdeal Ideal.ofList
  rw [eq, mem_ideal_span_monomial_image]
  refine forall₂_congr fun m _ => ?_
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, h⟩
    refine ⟨b, hb, fun i hi => Nat.one_le_iff_ne_zero.mp ?_⟩
    simpa [expVec, Finsupp.indicator_of_mem hi] using h i
  · rintro ⟨b, hb, h⟩
    refine ⟨_, ⟨b, hb, rfl⟩, fun i => ?_⟩
    by_cases hi : i ∈ b
    · simpa [expVec, Finsupp.indicator_of_mem hi] using Nat.one_le_iff_ne_zero.mpr (h i hi)
    · simp [expVec, Finsupp.indicator_of_notMem hi]

/-- A choice of one coordinate in each row. -/
def Picks (L : List Block) (a : Block → Col) : Prop := ∀ b ∈ L, a b ∈ b

theorem rowIdeal_decomposition (L : List Block) :
    rowIdeal K L = ⨅ a : Block → Col, ⨅ _ : Picks L a, face K (L.map a).toFinset := by
  ext p
  simp only [mem_rowIdeal, Submodule.mem_iInf, face, mem_ideal_span_X_image]
  constructor
  · intro h a ha m hm
    obtain ⟨b, hb, h⟩ := h m hm
    exact ⟨a b, List.mem_toFinset.mpr (List.mem_map_of_mem hb), h _ (ha b hb)⟩
  · intro h m hm
    by_contra! bad
    have ex : ∀ b : Block, ∃ i : Col, b ∈ L → i ∈ b ∧ m i = 0 := by
      intro b
      by_cases hb : b ∈ L
      · obtain ⟨i, hi⟩ := bad b hb
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun h => (hb h).elim⟩
    choose a ha using ex
    obtain ⟨i, hi, hn⟩ := h a (fun b hb => (ha b hb).1) m hm
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact hn (ha b hb).2

theorem rowIdeal_radical (L : List Block) : (rowIdeal K L).IsRadical := by
  rw [rowIdeal_decomposition]
  intro x hx
  obtain ⟨n, hn⟩ := hx
  simp only [Submodule.mem_iInf] at hn ⊢
  exact fun a ha => (face_prime K _).mem_of_pow_mem n (hn a ha)

/-- In a reduced quotient an associated prime cannot be embedded.
If p is the radical of (I : x), then x ∉ p, so every prime between I
and p already contains (I : x). -/
theorem no_embedded {A : Type*} [CommRing A] {I p : Ideal A} (hr : I.IsRadical)
    (hp : IsAssociatedPrime p (A ⧸ I)) : I.IsMinimalPrime p := by
  obtain ⟨prime, y, he⟩ := hp
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  have mem (a : A) : a ∈ p ↔ ∃ n : ℕ, a ^ n * x ∈ I := by
    rw [he, Ideal.mem_radical_iff]
    refine exists_congr fun n => ?_
    rw [Submodule.mem_colon_singleton, Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
      ← map_mul, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
  have hx : x ∉ p := by
    intro h
    obtain ⟨n, hn⟩ := (mem x).mp h
    have hI := hr (show x ∈ I.radical from ⟨n+1, by rwa [pow_succ]⟩)
    exact prime.ne_top ((Ideal.eq_top_iff_one p).mpr ((mem 1).mpr ⟨0, by simpa using hI⟩))
  refine ⟨⟨prime, fun a ha => (mem a).mpr ⟨1, by simpa using I.mul_mem_right x ha⟩⟩, ?_⟩
  rintro q ⟨hq, hIq⟩ hqp a ha
  obtain ⟨n, hn⟩ := (mem a).mp ha
  exact hq.mem_of_pow_mem n ((hq.mem_or_mem (hIq hn)).resolve_right (fun h => hx (hqp h)))

theorem cancel_equation {L : List Block} {b : Block}
    (hd : ∀ t ∈ L, Disjoint t b) (p : Poly K) (h : equation K b * p ∈ rowIdeal K L) :
    p ∈ rowIdeal K L := by
  rw [mem_rowIdeal]
  intro m hm
  rw [equation_eq, mem_rowIdeal] at h
  obtain ⟨t, ht, htm⟩ := h (expVec b + m)
    (by rw [mem_support_iff, coeff_monomial_mul, one_mul]; exact mem_support_iff.mp hm)
  refine ⟨t, ht, fun i hi => ?_⟩
  have hn := Finset.disjoint_left.mp (hd t ht) hi
  simpa [expVec, Finsupp.indicator_of_notMem hn] using htm i hi

theorem regular_rows (L : List Block) (hn : ∀ b ∈ L, b.Nonempty)
    (hd : L.Pairwise Disjoint) :
    RingTheory.Sequence.IsRegular (Poly K) (L.map (equation K)) := by
  constructor
  · constructor
    intro i hi
    rw [List.length_map] at hi
    rw [List.getElem_map, ← List.map_take, Ideal.smul_eq_mul, Ideal.mul_top,
      isSMulRegular_quotient_iff_mem_of_smul_mem]
    apply cancel_equation
    intro t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.length_take] at hj
    rw [List.getElem_take]
    exact List.pairwise_iff_getElem.mp hd j i (by omega) hi (by omega)
  · rw [Ideal.smul_eq_mul, Ideal.mul_top]
    intro h
    have h1 : 1 ∈ rowIdeal K L := h.le (show (1 : Poly K) ∈ (⊤ : Ideal (Poly K)) by trivial)
    obtain ⟨b, hb, he⟩ := (mem_rowIdeal K L 1).mp h1 0 (by simp)
    obtain ⟨i, hi⟩ := hn b hb
    exact he i hi rfl

end Monomials

section Arrays

abbrev Table (E : Type*) := Row → Col → E
abbrev Point (E : Type*) := Col → E
abbrev Assignment := Row → Col

variable {E : Type*}

/-- The intersection of the four unions of eight translated coordinate divisors. -/
def locus (c : Table E) : Set (Point E) := {z | ∀ r, ∃ j, z j = c r j}

def branch (c : Table E) (a : Assignment) : Set (Point E) :=
  {z | ∀ r, z (a r) = c r (a r)}

def DistinctColumns (c : Table E) : Prop := ∀ j, Function.Injective (fun r => c r j)

theorem assignment_injective {c : Table E} (hc : DistinctColumns c)
    {z : Point E} {a : Assignment} (h : z ∈ branch c a) : Function.Injective a := by
  intro r s he
  apply hc (a r)
  exact (h r).symm.trans (by rw [he]; exact h s)

theorem locus_eq_branches {c : Table E} (hc : DistinctColumns c) (z : Point E) :
    z ∈ locus c ↔ ∃ a : Assignment, Function.Injective a ∧ z ∈ branch c a := by
  constructor
  · intro h
    choose a ha using (show ∀ r, ∃ j, z j = c r j from h)
    exact ⟨a, assignment_injective hc (a := a) (z := z) ha, ha⟩
  · rintro ⟨a, _, ha⟩ r
    exact ⟨a r, ha r⟩

open Classical in
def factors (c : Table E) (z : Point E) (r : Row) : Block :=
  Finset.univ.filter (fun j => z j = c r j)

@[simp] theorem mem_factors (c : Table E) (z : Point E) (r : Row) (j : Col) :
    j ∈ factors c z r ↔ z j = c r j := by
  classical
  simp [factors]

def rows (c : Table E) (z : Point E) : List Block := List.ofFn (factors c z)

variable (K : Type*) [Field K]

/-- Regularity of the displayed generators and the precise scheme-theoretic
consequences, for use with the regular sequence criterion for lifting. -/
structure Complete (L : List Block) : Prop where
  regular : RingTheory.Sequence.IsRegular (Poly K) (L.map (equation K))
  radical : (rowIdeal K L).IsRadical
  minimal : ∀ p : Ideal (Poly K), IsAssociatedPrime p (Poly K ⧸ rowIdeal K L) →
    (rowIdeal K L).IsMinimalPrime p

theorem complete_of_disjoint (L : List Block) (hn : ∀ b ∈ L, b.Nonempty)
    (hd : L.Pairwise Disjoint) : Complete K L :=
  ⟨regular_rows K L hn hd, rowIdeal_radical K L, fun _ => no_embedded (rowIdeal_radical K L)⟩

theorem radical_regular_sequence {c : Table E} (hc : DistinctColumns c)
    {z : Point E} (hz : z ∈ locus c) : Complete K (rows c z) := by
  apply complete_of_disjoint
  · intro b hb
    obtain ⟨r, rfl⟩ := List.mem_ofFn.mp hb
    obtain ⟨i, hi⟩ := hz r
    exact ⟨i, (mem_factors ..).mpr hi⟩
  · rw [rows, List.pairwise_iff_getElem]
    simp only [List.length_ofFn, List.getElem_ofFn]
    intro i j hi hj hij
    apply Finset.disjoint_left.mpr
    intro k h₁ h₂
    have he := hc k (((mem_factors ..).mp h₁).symm.trans ((mem_factors ..).mp h₂))
    exact (Nat.ne_of_lt hij) (congrArg Fin.val he)

/-- Intersection of any planes, with the repeated fixed coordinates removed. -/
def coordinates (s : Block) : List Block := s.toList.map (fun i => {i})

theorem coordinate_intersection (s : Block) :
    Complete K (coordinates s) ∧ rowIdeal K (coordinates s) = face K s := by
  constructor
  · apply complete_of_disjoint
    · simp [coordinates]
    · rw [coordinates, List.pairwise_map]
      simpa [List.Nodup, Function.onFun] using s.nodup_toList
  · ext p
    simp [mem_rowIdeal, coordinates, face, mem_ideal_span_X_image]

theorem face_union (s t : Block) : face K (s ∪ t) = face K s ⊔ face K t := by
  simp only [face, Finset.coe_union, Set.image_union, Ideal.span_union]

theorem pair_intersection (s t : Block) :
    Complete K (coordinates (s ∪ t)) ∧
      rowIdeal K (coordinates (s ∪ t)) = face K s ⊔ face K t := by
  rw [← face_union]
  exact coordinate_intersection K _

theorem triple_intersection (s t u : Block) :
    Complete K (coordinates (s ∪ t ∪ u)) ∧
      rowIdeal K (coordinates (s ∪ t ∪ u)) = face K s ⊔ face K t ⊔ face K u := by
  rw [← face_union, ← face_union]
  exact coordinate_intersection K _

end Arrays

/-- A supply of distinct point labels. Labels 0 and 1 are the origin and the
shared nonzero value c₃₂ = d₃₂. Only labels 0 through 65 enter the arrays. -/
structure Layout (E : Type*) [Zero E] where
  point : ℕ ↪ E
  base : point 0 = 0

theorem layout_exists (E : Type*) [Zero E] [Infinite E] : Nonempty (Layout E) := by
  classical
  let f := Infinite.natEmbedding E
  exact ⟨⟨f.trans (Equiv.swap (f 0) 0).toEmbedding, Equiv.swap_apply_left _ _⟩⟩

def cCode (r : Row) (j : Col) : ℕ :=
  if (r, j) ∈ ({(0,0), (0,2), (1,3), (2,4), (3,7)} : Finset (Row × Col)) then 0
  else if (r, j) = (2,1) then 1 else 2 + 8 * r.val + j.val

def dCode (r : Row) (j : Col) : ℕ :=
  if (r, j) ∈ ({(0,0), (1,1), (2,2), (3,7)} : Finset (Row × Col)) then 0
  else if (r, j) = (2,1) then 1 else 34 + 8 * r.val + j.val

/-- Sets of **fixed** parameters. Complements give the lists of free coordinates
1267, 2367, 4567, and 267, respectively. -/
def P : Block := {2,3,4,7}
def Q : Block := {0,3,4,7}
def R : Block := {0,1,2,7}
def D : Block := P ∪ Q
def freeD : Block := {1,5,6}

def pAssign : Assignment := ![2,3,4,7]
def qAssign : Assignment := ![0,3,4,7]
def rAssign : Assignment := ![0,1,2,7]

def xRows : List Block := [{0,2}, {3}, {4}, {7}]
def yRows : List Block := [{0}, {1}, {2}, {7}]

namespace Layout

variable {E : Type*} [Zero E] (u : Layout E)

def c : Table E := fun r j => u.point (cCode r j)
def d : Table E := fun r j => u.point (dCode r j)

@[simp] theorem c_zero (r : Row) (j : Col) : u.c r j = 0 ↔ cCode r j = 0 := by
  exact (congrArg (u.c r j = ·) u.base.symm).to_iff.trans u.point.injective.eq_iff

@[simp] theorem d_zero (r : Row) (j : Col) : u.d r j = 0 ↔ dCode r j = 0 := by
  exact (congrArg (u.d r j = ·) u.base.symm).to_iff.trans u.point.injective.eq_iff

set_option maxRecDepth 4000 in
theorem c_distinct : DistinctColumns u.c := by
  intro j r s he
  exact (show ∀ j : Col, ∀ r s : Row, cCode r j = cCode s j → r = s by decide)
    j r s (u.point.injective he)

set_option maxRecDepth 4000 in
theorem d_distinct : DistinctColumns u.d := by
  intro j r s he
  exact (show ∀ j : Col, ∀ r s : Row, dCode r j = dCode s j → r = s by decide)
    j r s (u.point.injective he)

/-- Outside the two reserved values all entries are globally distinct,
including across different rows, columns and tables. -/
theorem fresh_entries (b b' : Bool) (r s : Row) (i j : Col)
    (hne : (if b then u.c r i else u.d r i) ≠ 0)
    (hshared : (if b then u.c r i else u.d r i) ≠ u.point 1)
    (he : (if b then u.c r i else u.d r i) = (if b' then u.c s j else u.d s j)) :
    b = b' ∧ r = s ∧ i = j := by
  have hn : (if b then cCode r i else dCode r i) ≠ 0 := by
    cases b <;> simpa using hne
  have hs : (if b then cCode r i else dCode r i) ≠ 1 := by
    cases b <;> simpa [c, d, u.point.injective.eq_iff] using hshared
  have eq : (if b then cCode r i else dCode r i) =
      (if b' then cCode s j else dCode s j) := by
    cases b <;> cases b' <;> exact u.point.injective he
  have code (t : Bool) (a : Row) (k : Col)
      (h : 1 < (if t then cCode a k else dCode a k)) :
      (if t then cCode a k else dCode a k) = (if t then 2 else 34) + 8 * a.val + k.val := by
    cases t <;> simp only [Bool.false_eq_true, ↓reduceIte, cCode, dCode] at h ⊢ <;>
      split_ifs at * <;> omega
  have hg : 1 < (if b then cCode r i else dCode r i) := by omega
  have hg' := hg
  rw [eq] at hg'
  rw [code _ _ _ hg, code _ _ _ hg'] at eq
  have hb : b = b' := by
    cases b <;> cases b' <;> simp at eq ⊢ <;> omega
  subst b'
  have hr : r = s := by
    rcases lt_trichotomy r.val s.val with h | h | h
    · omega
    · exact Fin.ext h
    · omega
  subst s
  exact ⟨rfl, rfl, Fin.ext (Nat.add_left_cancel eq)⟩

theorem common_value : u.c 2 1 = u.d 2 1 ∧ u.c 2 1 ≠ 0 :=
  ⟨rfl, fun h => (by decide : cCode 2 1 ≠ 0) ((u.c_zero ..).mp h)⟩

set_option maxRecDepth 4000 in
theorem cross_match (r s : Row) (j : Col) :
    u.c r j = u.d s j ↔ (r = 0 ∧ s = 2 ∧ j = 2) ∨ r = s ∧
      ((r = 0 ∧ j = 0) ∨ (r = 2 ∧ j = 1) ∨ (r = 3 ∧ j = 7)) := by
  unfold c d
  rw [u.point.injective.eq_iff]
  exact (show ∀ r s : Row, ∀ j : Col, cCode r j = dCode s j ↔ (r = 0 ∧ s = 2 ∧ j = 2) ∨ r = s ∧
    ((r = 0 ∧ j = 0) ∨ (r = 2 ∧ j = 1) ∨ (r = 3 ∧ j = 7)) by decide) r s j

/-- The row-two assignment in X has no identical fixed coordinate in Y. -/
theorem no_coincidence (a b : Assignment) :
    ¬ ∀ r, ∃ s, a r = b s ∧ u.c r (a r) = u.d s (b s) := by
  intro h
  obtain ⟨s, he, hval⟩ := h 1
  rw [← he, cross_match] at hval
  simp at hval

theorem both_complete (K : Type*) [Field K] {z w : Point E}
    (hz : z ∈ locus u.c) (hw : w ∈ locus u.d) :
    Complete K (rows u.c z) ∧ Complete K (rows u.d w) :=
  ⟨radical_regular_sequence K u.c_distinct hz, radical_regular_sequence K u.d_distinct hw⟩

theorem origin_rows : rows u.c 0 = xRows ∧ rows u.d 0 = yRows := by
  have hc : factors u.c 0 = fun r => Finset.univ.filter (fun j => cCode r j = 0) := by
    ext r j
    simp [@eq_comm E 0]
  have hd : factors u.d 0 = fun r => Finset.univ.filter (fun j => dCode r j = 0) := by
    ext r j
    simp [@eq_comm E 0]
  rw [rows, rows, hc, hd]
  decide

end Layout

namespace Layout

variable {E : Type*} [Zero E] (u : Layout E)

/-- Exactly two X-assignments and one Y-assignment pass through zero. -/
theorem through_origin (a : Assignment) :
    (0 ∈ branch u.c a ↔ a = pAssign ∨ a = qAssign) ∧
    (0 ∈ branch u.d a ↔ a = rAssign) := by
  have hc : 0 ∈ branch u.c a ↔ ∀ r, cCode r (a r) = 0 := by
    simp [branch, @eq_comm E 0]
  have hd : 0 ∈ branch u.d a ↔ ∀ r, dCode r (a r) = 0 := by
    simp [branch, @eq_comm E 0]
  rw [hc, hd]
  constructor
  · constructor
    · intro h
      have hh : ∀ r : Row, ∀ j : Col, r ≠ 0 → cCode r j = 0 →
          j = pAssign r ∧ j = qAssign r := by decide
      rcases (show ∀ j : Col, cCode 0 j = 0 → j = 2 ∨ j = 0 by decide) _ (h 0) with h0 | h0
      · left
        exact funext fun r => if he : r = 0 then by rw [he]; exact h0 else (hh r _ he (h r)).1
      · right
        exact funext fun r => if he : r = 0 then by rw [he]; exact h0 else (hh r _ he (h r)).2
    · rintro (rfl | rfl) <;> decide
  · constructor
    · intro h
      exact funext fun r =>
        (show ∀ r : Row, ∀ j : Col, dCode r j = 0 → j = rAssign r by decide) r _ (h r)
    · rintro rfl
      decide

/-- Different groups really give different subsets, even though they meet. -/
theorem branches_ne (a b : Assignment) (hb : Function.Injective b) :
    branch u.c a ≠ branch u.d b := by
  classical
  let value := u.c 1 (a 1)
  let z := Function.extend b (fun s => u.d s (b s))
    (fun _ => if value = 0 then u.point 1 else 0)
  have hz : z ∈ branch u.d b := fun s => hb.extend_apply _ _ s
  intro e
  rw [← e] at hz
  have he := hz 1
  by_cases h : ∃ s, b s = a 1
  · obtain ⟨s, hs⟩ := h
    rw [← hs, show z (b s) = u.d s (b s) from hb.extend_apply _ _ s] at he
    have hm := (u.cross_match 1 s (b s)).mp he.symm
    simp at hm
  · have hne : u.point 1 ≠ 0 :=
      fun h0 => (by decide : (1 : ℕ) ≠ 0) (u.point.injective (h0.trans u.base.symm))
    change z (a 1) = value at he
    simp only [z, Function.extend, dite_eq_right h] at he
    split at he
    · exact hne (he.trans (by assumption))
    · exact (by assumption : value ≠ 0) he.symm

end Layout

section Origin

variable (K : Type*) [Field K]

abbrev x₁ : Poly K := X 0
abbrev x₂ : Poly K := X 1
abbrev x₃ : Poly K := X 2
abbrev x₄ : Poly K := X 3
abbrev x₅ : Poly K := X 4
abbrev x₆ : Poly K := X 5
abbrev x₇ : Poly K := X 6
abbrev x₈ : Poly K := X 7

theorem local_equations :
    xRows.map (equation K) = [x₁ K * x₃ K, x₄ K, x₅ K, x₈ K] ∧
    yRows.map (equation K) = [x₁ K, x₂ K, x₃ K, x₈ K] := by
  simp [xRows, yRows, equation, x₁, x₂, x₃, x₄, x₅, x₈]

theorem origin_branches :
    rowIdeal K xRows = face K P ⊓ face K Q ∧ rowIdeal K yRows = face K R := by
  constructor
  · ext p
    simp only [Submodule.mem_inf, face, mem_ideal_span_X_image, ← forall_and, mem_rowIdeal]
    refine forall₂_congr fun m _ => ?_
    simp [xRows, P, Q]
    tauto
  · ext p
    simp only [mem_rowIdeal, face, mem_ideal_span_X_image]
    simp [yRows, R]

def centre : Ideal (Poly K) := rowIdeal K xRows ⊓ rowIdeal K yRows

theorem centre_eq : centre K = (face K P ⊓ face K Q) ⊓ face K R := by
  rw [centre, (origin_branches K).1, (origin_branches K).2]

theorem centre_reduced :
    (centre K).IsRadical ∧ ∀ p : Ideal (Poly K),
      IsAssociatedPrime p (Poly K ⧸ centre K) → (centre K).IsMinimalPrime p := by
  have hr : (centre K).IsRadical := (rowIdeal_radical K xRows).inf (rowIdeal_radical K yRows)
  exact ⟨hr, fun _ => no_embedded hr⟩

/-- Sums of these squarefree monomial ideals are still squarefree, even
when the concatenated list contains repetitions. -/
theorem mixed_intersection (L M : List Block) :
    rowIdeal K L ⊔ rowIdeal K M = rowIdeal K (L ++ M) ∧
    (rowIdeal K L ⊔ rowIdeal K M).IsRadical := by
  have h : rowIdeal K L ⊔ rowIdeal K M = rowIdeal K (L ++ M) := by
    unfold rowIdeal Ideal.ofList
    rw [← Ideal.span_union, List.map_append]
    congr 1
    ext
    simp
  exact ⟨h, h.symm ▸ rowIdeal_radical K (L ++ M)⟩

theorem origin_intersection :
    rowIdeal K xRows ⊔ rowIdeal K yRows = face K (D ∪ R) ∧
      Complete K (coordinates (D ∪ R)) := by
  refine ⟨?_, (coordinate_intersection K _).1⟩
  rw [(mixed_intersection K _ _).1]
  ext p
  simp only [mem_rowIdeal, face, mem_ideal_span_X_image]
  refine forall₂_congr fun m _ => ?_
  simp [xRows, yRows, D, R, P, Q]
  tauto

/-- f = x₁x₃ and g = x₁x₄ vanish on the entire centre. -/
theorem centre_relations :
    x₁ K * x₃ K ∈ centre K ∧ x₁ K * x₄ K ∈ centre K := by
  rw [centre_eq]
  simp [Submodule.mem_inf, face_eq_ker, RingHom.mem_ker, x₁, x₃, x₄, P, Q, R]

end Origin

/-- The eight equations of the two systems at the origin are not a regular
sequence as concatenated. Both contain x₈. The reduced list of six fixed
coordinates in `origin_intersection` is regular. -/
theorem repeated_equations (K : Type*) [Field K] :
    ¬ RingTheory.Sequence.IsRegular (Poly K) ((xRows ++ yRows).map (equation K)) := by
  intro h
  have hr := h.regular_mod_prev 7 (by simp [xRows, yRows])
  rw [List.getElem_map, ← List.map_take, Ideal.smul_eq_mul, Ideal.mul_top,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at hr
  have hm : (1 : Poly K) ∈ rowIdeal K ((xRows ++ yRows).take 7) := by
    apply hr
    rw [smul_eq_mul, mul_one]
    apply Ideal.subset_span
    exact List.mem_map_of_mem (show (xRows ++ yRows)[7] ∈ (xRows ++ yRows).take 7 by decide)
  obtain ⟨b, hb, he⟩ := (mem_rowIdeal K _ _).mp hm 0 (by simp)
  have hn : ∀ b ∈ (xRows ++ yRows).take 7, b.Nonempty := by
    simp [xRows, yRows]
  obtain ⟨i, hi⟩ := hn b hb
  exact he i hi rfl

/-- A cross-group edge. The components fix five columns in total, and
agree on the three overlapping columns. -/
theorem connecting_pair {E : Type*} [Zero E] (u : Layout E) :
    let a : Assignment := ![0,3,1,7]
    let b : Assignment := ![0,4,1,7]
    Function.Injective a ∧ Function.Injective b ∧
    (Finset.univ.image a ∩ Finset.univ.image b).card = 3 ∧
    (Finset.univ.image a ∪ Finset.univ.image b).card = 5 ∧
    (branch u.c a ∩ branch u.d b).Nonempty := by
  dsimp only
  refine ⟨?_, ?_, by decide, by decide, ?_⟩
  · unfold Function.Injective
    decide
  · unfold Function.Injective
    decide
  · refine ⟨![u.c 0 0, u.c 2 1, 0, u.c 1 3, u.d 1 4, 0, 0, u.c 3 7], ?_, ?_⟩
    · intro r; fin_cases r <;> rfl
    · intro r; fin_cases r <;> rfl

section FirstOrder

open DualNumber TrivSqZeroExt

variable {K B A : Type*} [Field K] [CommRing B] [CommRing A]
    [Algebra (DualNumber K) B] [Module.Flat (DualNumber K) B]

def epsB (K B : Type*) [Field K] [CommRing B] [Algebra (DualNumber K) B] : B :=
  algebraMap (DualNumber K) B ε

/-- The one-term relation εz = 0 in a flat algebra is a sum of relations
already present over the dual numbers. Hence z reduces to zero. -/
theorem flat_cancel (π : B →+* A) (hπ : π (epsB K B) = 0)
    {z : B} (hz : epsB K B * z = 0) : π z = 0 := by
  have rel : ∑ _ : Unit, (ε : DualNumber K) • z = 0 := by
    simpa [Algebra.smul_def, epsB] using hz
  obtain ⟨_, a, y, he, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := fun _ : Unit => (ε : DualNumber K)) (x := fun _ => z) rel
  have e₀ : z = ∑ j, a () j • y j := he ()
  rw [e₀, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  have hj : (ε : DualNumber K) * a () j = 0 := by simpa using ha j
  have hf : fst (a () j) = 0 := by
    simpa only [DualNumber.snd_mul, fst_eps, snd_eps, zero_mul, one_mul, zero_add, snd_zero]
      using congrArg snd hj
  have e : a () j = ε * inl (snd (a () j)) := by
    apply TrivSqZeroExt.ext
    · simp [hf]
    · simp
  rw [Algebra.smul_def, e, map_mul, map_mul, map_mul]
  change π (epsB K B) * _ * _ = 0
  rw [hπ, zero_mul, zero_mul]

theorem coefficient_unique (π : B →+* A) (hπ : π (epsB K B) = 0)
    {F F' : B} (he : epsB K B * F = epsB K B * F') : π F = π F' := by
  rw [← sub_eq_zero, ← map_sub]
  exact flat_cancel π hπ (by rw [mul_sub, he, sub_self])

/-- No cancellation by a nilpotent in the lifted ring. Flatness gives the
equality of the two reductions on the central fibre. -/
theorem local_syzygy_eq (π : B →+* A) (hπ : π (epsB K B) = 0)
    {X₁ X₃ X₄ F G : B} (hf : X₁ * X₃ = epsB K B * F) (hg : X₁ * X₄ = epsB K B * G) :
    π X₄ * π F = π X₃ * π G := by
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  apply flat_cancel π hπ
  rw [mul_sub, mul_left_comm _ X₄, mul_left_comm _ X₃, ← hf, ← hg]
  ring

/-- Change of the two coordinate lifts contributes the two linear terms.
The quadratic term is zero because ε² = 0. -/
theorem change_lifts (π : B →+* A) (hπ : π (epsB K B) = 0)
    {X₁ X₃ F F' : B} (v w : B) (hf : X₁ * X₃ = epsB K B * F)
    (hf' : (X₁ + epsB K B * v) * (X₃ + epsB K B * w) = epsB K B * F') :
    π F' = π F + π X₃ * π v + π X₁ * π w := by
  rw [← map_mul, ← map_mul, ← map_add, ← map_add]
  apply coefficient_unique π hπ
  have he : epsB K B ^ 2 = 0 := by rw [epsB, ← map_pow, eps_pow_two, map_zero]
  rw [← hf']
  calc
    _ = X₁ * X₃ + epsB K B * (X₃ * v + X₁ * w) + epsB K B ^ 2 * (v*w) := by ring
    _ = _ := by rw [hf, he]; ring

end FirstOrder

section Syzygy

variable {K : Type*} [Field K]

abbrev Fibre (K : Type*) [Field K] := Poly K ⧸ centre K
abbrev red (K : Type*) [Field K] : Poly K →+* Fibre K := Ideal.Quotient.mk (centre K)

/-- In the *ambient* polynomial ring the elementary syzygy has a unique multiplier. -/
theorem ambient_syzygy {F G : Poly K} (h : x₄ K * F = x₃ K * G) :
    ∃! H, F = x₃ K * H ∧ G = x₄ K * H := by
  have hd : x₃ K ∣ x₄ K * F := ⟨G, h⟩
  have hF : x₃ K ∣ F :=
    ((show Prime (x₃ K) from X_prime).dvd_or_dvd hd).resolve_left (by simp [x₃, x₄])
  obtain ⟨H, rfl⟩ := hF
  rw [mul_left_comm] at h
  exact ⟨H, ⟨rfl, (mul_left_cancel₀ (X_ne_zero _) h).symm⟩,
    fun H' h' => (mul_left_cancel₀ (X_ne_zero _) h'.1).symm⟩

/-- On the centre the equation is vacuous on P and gives the two
vanishings on Q and R. This is an equivalence, including the converse. -/
theorem syzygy_iff (F G : Poly K) :
    red K (x₄ K) * red K F = red K (x₃ K) * red K G ↔
      F ∈ face K R ∧ G ∈ face K Q := by
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, red,
    Ideal.Quotient.eq_zero_iff_mem, centre_eq]
  simp [Submodule.mem_inf, face_eq_ker, RingHom.mem_ker, x₃, x₄, P, Q, R,
    X_ne_zero, and_comm]

/-- Global divisibility by x₃ and x₄ would be false on this reducible fibre.
For example take F = x₂ and G = x₁. -/
theorem fibre_counterexample (K : Type*) [Field K] :
    red K (x₄ K) * red K (x₂ K) = red K (x₃ K) * red K (x₁ K) ∧
      ¬ red K (x₃ K) ∣ red K (x₂ K) ∧ ¬ red K (x₄ K) ∣ red K (x₁ K) := by
  refine ⟨(syzygy_iff ..).mpr ?_, ?_, ?_⟩
  · simp [face_eq_ker, RingHom.mem_ker, R, Q, x₂, x₁]
  · rintro ⟨H, h⟩
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective H
    have hm := Ideal.Quotient.eq.mp (show red K (x₂ K) = red K (x₃ K * H) by
      rw [map_mul]; exact h)
    rw [centre_eq] at hm
    have hp : x₂ K - x₃ K * H ∈ face K P := hm.1.1
    simp [face_eq_ker, RingHom.mem_ker, P, x₂, x₃, X_ne_zero] at hp
  · rintro ⟨H, h⟩
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective H
    have hm := Ideal.Quotient.eq.mp (show red K (x₁ K) = red K (x₄ K * H) by
      rw [map_mul]; exact h)
    rw [centre_eq] at hm
    have hp : x₁ K - x₄ K * H ∈ face K P := hm.1.1
    simp [face_eq_ker, RingHom.mem_ker, P, x₁, x₄, X_ne_zero] at hp

theorem at_origin {F G : Poly K}
    (h : red K (x₄ K) * red K F = red K (x₃ K) * red K G) :
    F ∈ face K R ∧ restrict K Finset.univ F = 0 := by
  have hr := ((syzygy_iff F G).mp h).1
  refine ⟨hr, ?_⟩
  have hle : face K R ≤ face K Finset.univ :=
    Ideal.span_mono (Set.image_mono (by simp))
  have hz := hle hr
  rwa [face_eq_ker, RingHom.mem_ker] at hz

theorem regular_on_P_iff (F : Poly K) :
    F ∈ face K D ↔ ∃ H, F - x₁ K * H ∈ face K P := by
  have eq : D = P ∪ {0} := by decide
  rw [eq, face_union]
  have e : face K {0} = Ideal.span {x₁ K} := by simp [face, x₁]
  rw [e, Submodule.mem_sup]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton.mp hq
    exact ⟨H, by simpa using hp⟩
  · rintro ⟨H, h⟩
    exact ⟨_, h, _, Ideal.mem_span_singleton.mpr (dvd_mul_right _ H), sub_add_cancel ..⟩

/-- Input for the global sections argument. Once F is constant on D, its
value at zero kills the potential x₁-pole of the third normal correction. -/
theorem residue_zero {F G : Poly K}
    (h : red K (x₄ K) * red K F = red K (x₃ K) * red K G)
    {a : K} (hconst : F - C a ∈ face K D) :
    a = 0 ∧ F ∈ face K D ∧ ∃ H, F - x₁ K * H ∈ face K P := by
  have hle : face K D ≤ face K Finset.univ :=
    Ideal.span_mono (Set.image_mono (by simp))
  have hz := hle hconst
  rw [face_eq_ker, RingHom.mem_ker, map_sub, (at_origin h).2, zero_sub, neg_eq_zero] at hz
  have ha : a = 0 := by simpa [restrict] using hz
  rw [ha, map_zero, sub_zero] at hconst
  exact ⟨ha, hconst, (regular_on_P_iff F).mp hconst⟩

end Syzygy

section Lift

open DualNumber

variable {K B : Type*} [Field K] [CommRing B]
    [Algebra (DualNumber K) B] [Module.Flat (DualNumber K) B]

/-- A coefficient obtained from the equation tf on a larger chart agrees
with t times the coefficient of f wherever both are defined. -/
theorem scaled_coefficient {A : Type*} [CommRing A] (π : B →+* A)
    (hπ : π (epsB K B) = 0) {t f F H : B}
    (hf : f = epsB K B * F) (ht : t * f = epsB K B * H) :
    π H = π t * π F := by
  rw [← map_mul]
  apply coefficient_unique π hπ
  rw [← ht, hf, mul_left_comm]

/-- Starting just with the central reduction and lifted parameters, obtain
the two coefficients, their syzygy, and vanishing on the third branch.
Representatives in the polynomial ring need not be unique. -/
theorem flat_lift_coefficients (π : B →+* Fibre K)
    (hker : RingHom.ker π = Ideal.span {epsB K B})
    {X₁ X₃ X₄ : B} (h₁ : π X₁ = red K (x₁ K))
    (h₃ : π X₃ = red K (x₃ K)) (h₄ : π X₄ = red K (x₄ K)) :
    ∃ (F G : B) (f g : Poly K),
      X₁ * X₃ = epsB K B * F ∧ X₁ * X₄ = epsB K B * G ∧
      π F = red K f ∧ π G = red K g ∧
      red K (x₄ K) * red K f = red K (x₃ K) * red K g ∧
      f ∈ face K R ∧ restrict K Finset.univ f = 0 := by
  have hπ : π (epsB K B) = 0 := by
    rw [← RingHom.mem_ker, hker]
    exact Ideal.subset_span (Set.mem_singleton _)
  have div (b : B) (h : π b = 0) : epsB K B ∣ b := by
    rwa [← Ideal.mem_span_singleton, ← hker, RingHom.mem_ker]
  obtain ⟨F, hf⟩ := div (X₁ * X₃) (by
    rw [map_mul, h₁, h₃, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (centre_relations K).1)
  obtain ⟨G, hg⟩ := div (X₁ * X₄) (by
    rw [map_mul, h₁, h₄, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (centre_relations K).2)
  obtain ⟨f, ef⟩ := Ideal.Quotient.mk_surjective (π F)
  obtain ⟨g, eg⟩ := Ideal.Quotient.mk_surjective (π G)
  have he := local_syzygy_eq π hπ hf hg
  rw [h₄, h₃, ← ef, ← eg] at he
  exact ⟨F, G, f, g, hf, hg, ef.symm, eg.symm, he, at_origin he⟩

/-- The residue map on the P-chart. Nonzero principal part is incompatible
with a syzygy whose coefficient restricts to a constant on D. -/
theorem residue_obstruction {F G : Poly K}
    (h : red K (x₄ K) * red K F = red K (x₃ K) * red K G)
    (hc : ∃ a : K, F - C a ∈ face K D)
    (hpole : ∀ H, F - x₁ K * H ∉ face K P) : False := by
  obtain ⟨_, ha⟩ := hc
  obtain ⟨H, hH⟩ := (residue_zero h ha).2.2
  exact hpole H hH

end Lift

section Divisor

variable {E : Type*} [Zero E]

def OnD (z : Point E) : Prop := ∀ j, j ∉ freeD → z j = 0

/-- At a nonempty intersection these are exactly the parameters imposed on D. -/
def cuts (a : Assignment) : Block := (Finset.univ.image a) ∩ freeD

def yAssign (i : Col) : Assignment := ![0,i,2,7]

theorem divisor_coordinates :
    D = freeDᶜ ∧ freeD.card = 3 ∧ P.card = 4 ∧ Q.card = 4 ∧ R.card = 4 ∧
    (P ∪ R).card = 6 ∧ (Q ∪ R).card = 6 ∧ (D ∪ R).card = 6 := by decide

namespace Layout

variable (u : Layout E) {z : Point E}

open Classical in
/-- The extra factors of the first row, including the higher-codimension
strata where several of the three possible extra factors vanish. -/
def extra (z : Point E) : Block := freeD.filter (fun i => z i = u.c 0 i)

theorem divisor_factors (hz : OnD z) :
    factors u.c z 0 = {0,2} ∪ u.extra z := by
  classical
  ext j
  by_cases hj : j ∈ freeD
  · have h : j ≠ 0 ∧ j ≠ 2 :=
      (show ∀ j ∈ freeD, j ≠ 0 ∧ j ≠ 2 by decide) j hj
    simp [extra, hj, h.1, h.2]
  · simp only [mem_factors, hz j hj, @eq_comm E 0, c_zero]
    have h : cCode 0 j = 0 ↔ j = 0 ∨ j = 2 :=
      (show ∀ j : Col, cCode 0 j = 0 ↔ j = 0 ∨ j = 2 by decide) j
    simp [extra, hj, h]

theorem simple_factor (K : Type*) [Field K] (hz : OnD z) {i : Col}
    (hi : u.extra z = {i}) :
    i ∈ freeD ∧ equation K (factors u.c z 0) = x₁ K * x₃ K * X i := by
  classical
  have h : i ∈ freeD := (Finset.mem_filter.mp (show i ∈ u.extra z by simp [hi])).1
  have hd : Disjoint ({0,2} : Block) {i} :=
    (show ∀ i ∈ freeD, Disjoint ({0,2} : Block) {i} by decide) i h
  refine ⟨h, ?_⟩
  rw [divisor_factors u hz, hi, equation, Finset.prod_union hd]
  simp [x₁, x₃]

/-- A Y branch meeting D and fixing at most one of its free coordinates
must have assignments (1,i,3,8), in the paper's numbering. -/
theorem y_divisor_only (hz : OnD z) {a : Assignment} (ha : z ∈ branch u.d a)
    (hd : (cuts a).card ≤ 1) : a 1 ∈ freeD ∧ a = yAssign (a 1) := by
  have fixed (r : Row) (hr : a r ∉ freeD) : dCode r (a r) = 0 :=
    (u.d_zero ..).mp ((ha r).symm.trans (hz _ hr))
  have h1 : a 1 ∈ freeD := by
    by_contra hn
    exact (show ∀ j : Col, j ∉ freeD → dCode 1 j ≠ 0 by decide) _ hn (fixed 1 hn)
  have mem (r : Row) (h : a r ∈ freeD) : a r ∈ cuts a :=
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ _, rfl⟩, h⟩
  have other (r : Row) (hr : r ≠ 1) : a r ∉ freeD := fun h =>
    hr (assignment_injective u.d_distinct ha (Finset.card_le_one.mp hd _ (mem r h) _ (mem 1 h1)))
  refine ⟨h1, funext fun r => ?_⟩
  by_cases he : r = 1
  · subst r; rfl
  exact (show ∀ r : Row, ∀ j i : Col, r ≠ 1 → dCode r j = 0 → j = yAssign i r
    by decide) r _ _ he (fixed r (other r he))

theorem y_divisor_section (hz : OnD z) (i : Col) :
    z ∈ branch u.d (yAssign i) ↔ z i = u.d 1 i := by
  constructor
  · exact fun h => h 1
  · intro h r
    fin_cases r
    · exact (hz 0 (by decide)).trans ((u.d_zero 0 0).mpr rfl).symm
    · exact h
    · exact (hz 2 (by decide)).trans ((u.d_zero 2 2).mpr rfl).symm
    · exact (hz 7 (by decide)).trans ((u.d_zero 3 7).mpr rfl).symm

theorem y_divisors (a : Assignment) :
    ((∃ z, OnD z ∧ z ∈ branch u.d a) ∧ (cuts a).card ≤ 1) ↔
      ∃ i ∈ freeD, a = yAssign i := by
  constructor
  · rintro ⟨⟨z, hz, ha⟩, hd⟩
    exact ⟨a 1, u.y_divisor_only hz ha hd⟩
  · rintro ⟨i, hi, rfl⟩
    let z : Point E := fun j => if j = i then u.d 1 i else 0
    have hz : OnD z := by
      intro j hj
      have hj' : j ≠ i := fun h => hj (h.symm ▸ hi)
      simp [z, hj']
    refine ⟨⟨z, hz, (u.y_divisor_section hz i).mpr (by simp [z])⟩, ?_⟩
    exact (show ∀ i ∈ freeD, (cuts (yAssign i)).card ≤ 1 by decide) i hi

/-- f vanishes on the whole Y branch, not merely on its intersection with D. -/
theorem y_vanishing {i : Col} (h : z ∈ branch u.d (yAssign i)) :
    z 0 = 0 ∧ z 2 = 0 :=
  ⟨(h 0).trans ((u.d_zero 0 0).mpr rfl), (h 2).trans ((u.d_zero 2 2).mpr rfl)⟩

theorem divisor_separation :
    (freeD.image yAssign).card = 3 ∧
      ∀ i ∈ freeD, u.c 0 i ≠ 0 ∧ u.c 0 i ≠ u.d 1 i := by
  refine ⟨?_, fun i hi => ⟨?_, fun h => ?_⟩⟩
  · rw [Finset.card_image_of_injective _ (show Function.Injective yAssign from
      fun _ _ h => congrFun h 1)]
    decide
  · rw [Ne, c_zero]
    exact (show ∀ i ∈ freeD, cCode 0 i ≠ 0 by decide) i hi
  · simp [cross_match] at h

end Layout
end Divisor

section Curve

variable {E : Type*} [Zero E]

/-- The elliptic curve on P obtained by fixing the three coordinates of D. -/
def curve (v : Point E) (t : E) : Point E :=
  fun j => if j = 0 then t else if j ∈ freeD then v j else 0

def replaceRow (s : Row) : Assignment := fun r => if r = s then 0 else pAssign r

namespace Layout

variable (u : Layout E)

def General (v : Point E) : Prop :=
  ∀ j ∈ freeD, ∀ r, v j ≠ u.c r j ∧ v j ≠ u.d r j

/-- Even an extra finite set of points on P can be avoided, as needed for W. -/
theorem exists_general_avoiding (bad : Finset (Point E)) :
    ∃ v, u.General v ∧ ∀ t, curve v t ∉ bad := by
  classical
  let banned := ((Finset.univ : Finset (Row × Col)).image fun p => u.c p.1 p.2) ∪
    ((Finset.univ : Finset (Row × Col)).image fun p => u.d p.1 p.2) ∪
    (bad.image fun z => z 1)
  let _ : Infinite E := Infinite.of_injective u.point u.point.injective
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset banned
  refine ⟨fun _ => a, ?_, ?_⟩
  · intro j _ r
    constructor
    · intro h
      exact ha (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(r,j), Finset.mem_univ _, h.symm⟩)))
    · intro h
      exact ha (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(r,j), Finset.mem_univ _, h.symm⟩)))
  · intro t ht
    exact ha (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, ht, by simp [curve, freeD]⟩))

variable {u} {v : Point E}

theorem curve_c_match (hv : u.General v) (t : E) (r : Row) (j : Col) :
    curve v t j = u.c r j ↔ (j = 0 ∧ t = u.c r 0) ∨ j = pAssign r := by
  have hp : ∀ r, pAssign r ≠ 0 ∧ pAssign r ∉ freeD := by decide
  by_cases hj : j = 0
  · subst j
    simp [curve, Ne.symm (hp r).1]
  by_cases hj' : j ∈ freeD
  · have hne : j ≠ pAssign r := fun h => (hp r).2 (h ▸ hj')
    simp [curve, hj, hj', (hv j hj' r).1, hne]
  · simp [curve, hj, hj', @eq_comm E 0]
    exact (show ∀ r : Row, ∀ j : Col, j ≠ 0 → j ∉ freeD →
      (cCode r j = 0 ↔ j = pAssign r) by decide) r j hj hj'

theorem curve_in_P (hv : u.General v) (t : E) : curve v t ∈ branch u.c pAssign :=
  fun r => (curve_c_match hv t r _).mpr (.inr rfl)

theorem curve_avoids_Y (hv : u.General v) (t : E) : curve v t ∉ locus u.d := by
  have forced (r : Row) (hr : r = 0 ∨ r = 1) (j : Col)
      (he : curve v t j = u.d r j) : j = 0 := by
    by_contra hj
    by_cases hj' : j ∈ freeD
    · exact (hv j hj' r).2 (by simpa [curve, hj, hj'] using he)
    · have hd : dCode r j = 0 := (u.d_zero ..).mp (by simpa [curve, hj, hj'] using he.symm)
      exact (show ∀ r : Row, ∀ j : Col, r = 0 ∨ r = 1 → j ≠ 0 → j ∉ freeD →
        dCode r j ≠ 0 by decide) r j hr hj hj' hd
  intro h
  obtain ⟨a, ha, he⟩ := (locus_eq_branches u.d_distinct _).mp h
  exact (by decide : (0 : Row) ≠ 1) (ha ((forced 0 (.inl rfl) _ (he 0)).trans
    (forced 1 (.inr rfl) _ (he 1)).symm))

/-- All the other X-branches on the curve, including which row moved.
At each of the four special points precisely one other branch occurs. -/
theorem other_branch_iff (hv : u.General v) (t : E) (a : Assignment) :
    (a ≠ pAssign ∧ curve v t ∈ branch u.c a) ↔
      ∃ r, t = u.c r 0 ∧ a = replaceRow r := by
  constructor
  · rintro ⟨hne, ha⟩
    obtain ⟨s, hs⟩ := Function.ne_iff.mp hne
    obtain ⟨hs0, ht⟩ := ((curve_c_match hv t s _).mp (ha s)).resolve_right hs
    refine ⟨s, ht, funext fun r => ?_⟩
    by_cases he : r = s
    · subst r
      simpa [replaceRow] using hs0
    rw [replaceRow, ite_eq_right he]
    exact ((curve_c_match hv t r _).mp (ha r)).resolve_left fun h =>
      he (u.c_distinct 0 (h.2.symm.trans ht))
  · rintro ⟨s, rfl, rfl⟩
    refine ⟨fun h => ?_, fun r => (curve_c_match hv _ _ _).mpr ?_⟩
    · have he := congrFun h s
      exact (show ∀ s : Row, pAssign s ≠ 0 by decide) s (by simpa [replaceRow] using he.symm)
    · by_cases hrs : r = s
      · subst r
        simp [replaceRow]
      · exact .inr (by simp [replaceRow, hrs])

theorem third_parameter (hv : u.General v) {t : E} (ht : t ≠ 0) :
    factors u.c (curve v t) 0 = {2} := by
  have h0 : u.c 0 0 = 0 := (u.c_zero ..).mpr rfl
  ext j
  simp [curve_c_match hv, h0, ht, pAssign]

open Classical in
def special (u : Layout E) : Finset E := Finset.univ.image (fun r => u.c r 0)

end Layout

open Layout in
theorem pole_locus_combinatorics {u : Layout E} {v : Point E} (hv : u.General v) :
    (u.special : Set E) = (insert 0 (insert (u.c 1 0) (insert (u.c 2 0) {u.c 3 0})) : Set E) ∧
    u.special.card = 4 ∧
    ∀ t, curve v t ∈ branch u.c pAssign ∧ curve v t ∉ locus u.d ∧
      ((∃ a, a ≠ pAssign ∧ curve v t ∈ branch u.c a) ↔ t ∈ u.special) ∧
      (t ≠ 0 → factors u.c (curve v t) 0 = {2}) := by
  classical
  have h0 : u.c 0 0 = 0 := (u.c_zero ..).mpr rfl
  refine ⟨?_, ?_, fun t => ⟨curve_in_P hv t, curve_avoids_Y hv t, ?_, third_parameter hv⟩⟩
  · ext t
    simp [special, Fin.exists_fin_succ, h0, eq_comm]
  · rw [special, Finset.card_image_of_injective _ (u.c_distinct 0)]
    decide
  · simp only [special, Finset.mem_image, Finset.mem_univ, true_and, other_branch_iff hv]
    constructor
    · rintro ⟨_, r, hr, _⟩
      exact ⟨r, hr.symm⟩
    · rintro ⟨r, hr⟩
      exact ⟨_, r, hr.symm, rfl⟩

end Curve

theorem change_lifts_on_D {K B A : Type*} [Field K] [CommRing B] [CommRing A]
    [Algebra (DualNumber K) B] [Module.Flat (DualNumber K) B]
    (π : B →+* A) (hπ : π (epsB K B) = 0)
    {X₁ X₃ F F' : B} (h₁ : π X₁ = 0) (h₃ : π X₃ = 0)
    (v w : B) (hf : X₁ * X₃ = epsB K B * F)
    (hf' : (X₁ + epsB K B * v) * (X₃ + epsB K B * w) = epsB K B * F') :
    π F' = π F := by
  rw [change_lifts π hπ v w hf hf', h₁, h₃, zero_mul, zero_mul, add_zero, add_zero]

/-- On the punctured curve the third coordinate itself is an equation.
At zero on that curve the first row has the two factors x₁ and x₃. -/
theorem curve_equations (K : Type*) [Field K] {E : Type*} [Zero E]
    {u : Layout E} {v : Point E} (hv : u.General v) :
    x₁ K * x₃ K ∈ rowIdeal K (rows u.c (curve v 0)) ∧
    ∀ t : E, t ≠ 0 → x₃ K ∈ rowIdeal K (rows u.c (curve v t)) := by
  have h (t : E) : equation K (factors u.c (curve v t) 0) ∈
      rowIdeal K (rows u.c (curve v t)) :=
    Ideal.subset_span (List.mem_map_of_mem (List.mem_ofFn.mpr ⟨0, rfl⟩))
  constructor
  · have he : factors u.c (curve v 0) 0 = {0,2} := by
      ext i
      simp [Layout.curve_c_match hv, pAssign, @eq_comm E 0, cCode]
    simpa [he, equation, x₁, x₃] using h 0
  · intro t ht
    simpa [Layout.third_parameter hv ht, equation, x₃] using h t

/-- The polarized direction used for the restriction to the curve. -/
def mu (K : Type*) [Zero K] [One K] (i j : Col) : K :=
  if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0

def firstHalf : Block := {0,1,3,4}

theorem split_direction (K : Type*) [Field K] :
    (∀ i j, mu K i j = mu K j i) ∧
    (∀ i j, mu K i j ≠ 0 → (i ∈ firstHalf ↔ j ∉ firstHalf)) ∧
    mu K 2 0 = 1 ∧ mu K 2 0 ≠ 0 := by
  refine ⟨?_, ?_, rfl, one_ne_zero⟩
  · intro i j
    simp [mu, and_comm, or_comm]
  · intro i j h
    unfold mu at h
    split at h
    next h' => rcases h' with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    next => exact (h rfl).elim

end Proofs.WeilObstructions.WO_A4
